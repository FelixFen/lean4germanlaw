import GermanLegalLean.Statutes.BGB.PaymentFrameworkExit
import GermanLegalLean.Statutes.BGB.PaymentFrameworkChangeCases

namespace GermanLegalLean.BGB.PaymentFrameworkExitCases

open PaymentFrameworkExit
open PaymentFrameworkProtection (Application)
open PaymentFrameworkChangeCases (statutory readablePaper change silence cancellation)
open PaymentServiceAgreementsCases (date dateEvent asOf scope framework conclusion unsettled)
open PaymentInformationRoles (Presentation)

private def userTerms : UserTerms := .noAgreedPeriod .yes
private def userBasis : ExitBasis := .user userTerms statutory statutory
private def userExit : Exit := ⟨scope,"Nutzerkündigung U76",.user,scope.user,scope.serviceProvider,
  dateEvent "Zugang der Kündigung U76" (date 2026 12 9),.found (date 2026 12 9),.yes,.unknown⟩
private def knownMonth : UserPeriod := ⟨scope,"Nutzerkündigungsfrist Nr. 98",conclusion.event,.months 1,.yes⟩
private def longMonth : UserPeriod := {knownMonth with duration := .months 2}
private def periodContract : CalendarNoticePeriod := ⟨scope,userExit.id,knownMonth.clause,userExit.delivered.event.name,
  userExit.delivered.event.atTime,.found (date 2027 1 10),.yes⟩
private def agreedOneMonth : UserTerms := .agreed knownMonth periodContract .unknown
private def dueAfterInvalidation : UserTerms := .agreed longMonth periodContract .yes

private def power : ProviderAuthority := ⟨scope,.forAnIndefiniteTerm,conclusion.event,.yes⟩
private def scheduled : Exit := ⟨scope,"Anbieterkündigung A90",.provider,scope.serviceProvider,scope.user,
  dateEvent "Kündigung geht dem Nutzer tatsächlich zu" (date 2026 10 8 36000),.found (date 2026 12 9),.yes,.unknown⟩
private def short : Exit := {scheduled with contractualEnd := .found (date 2026 12 8 86399)}
private def monthEnd : Exit := {scheduled with
  delivered := dateEvent "Anbieterkündigung geht am 31. Juli zu" (date 2026 7 31 36000)
  contractualEnd := .found (date 2026 10 1)}
private def invalidForm : Presentation := {readablePaper with medium := .accessible .yes}
private def datedAuthority : ProviderAuthority := {power with
  consent := (dateEvent conclusion.event.name (date 2026 7 2 36000)).event}
private def datedToReceipt : ProviderAuthority := {power with
  consent := (dateEvent scheduled.delivered.event.name (date 2026 10 7 36000)).event}
private def separateAuthority : ProviderAuthority := {power with
  consent := (dateEvent "Kündigungsbefugnis nachträglich vereinbart" (date 2026 7 2 36000)).event}
private def dueAfterAsOf : Exit := {userExit with contractualEnd := .found (date 2026 12 17)}

private def regular : RegularCharge := ⟨scope,userExit.id,"Vertragsentgelt Dezember",.found 1600,
  .found (date 2026 12 1),.found (date 2026 12 17),.yes,.yes,.exactPerEqualTick .yes⟩
private def advance : Prepayment := ⟨scope,regular.id,dateEvent "Vorausbezahlung der gesamten 16 Euro" (date 2026 12 1),
  .yes,.yes,.allRegularCharges (.found 1600),.unknown⟩
private def partialAdvance := {advance with coverage := .partiallyAssigned (.found 1100) (.found 320) .yes}
private def mismatchedAdvance := {advance with coverage := .partiallyAssigned (.found 1100) (.found 850) .yes}
private def lateAdvance := {advance with paid := dateEvent "Nach dem Vertragsende geleistet" (date 2026 12 9 36000)}
private def sameMarkAdvance := {advance with paid := userExit.delivered}
private def contradictoryAdvance := {advance with
  paid := {advance.paid with event := {advance.paid.event with name := userExit.delivered.event.name}}}
private def fractional := {regular with wholePeriodCents := .found 1601}
private def assignedRounded := {fractional with split := .legallyAssigned 801 .yes}

private def yearsTerm : ExitFee := ⟨scope,"Kündigungsgebühr eines Rahmenvertrags im ersten Monat",
  conclusion.event,.yes,.yes⟩

private def hadSpecialExit : Exit := {
  userExit with
  id := "Sonderkündigung nach § 675g Abs. 2"
  delivered := cancellation.reached
  contractualEnd := cancellation.reached.localTime}
private def specialBasis : ExitBasis := .changeResponse change silence cancellation statutory
private def specialCharge : RegularCharge := {regular with
  exitId := hadSpecialExit.id
  id := "Rahmenentgelt Oktober"
  periodBegins := .found (date 2026 10 2 36000)
  periodEnds := .found (date 2026 10 18 36000)}

set_option maxRecDepth 18000
set_option maxHeartbeats 64000000

theorem user_termination_distinguishes_no_period_valid_month_and_invalid_longer_period :
    (userExit.byUser framework userTerms statutory statutory).established ∧
    (userExit.byUser framework agreedOneMonth statutory statutory).established false ∧
    ({userExit with contractualEnd := .found (date 2027 1 10)}.byUser framework
      agreedOneMonth statutory statutory).established ∧
    (longMonth.ineffective framework statutory).established ∧
    (knownMonth.ineffective framework statutory).established false ∧
    (userExit.byUser framework dueAfterInvalidation statutory statutory).established ∧
    unsettled (userExit.byUser framework .unknown statutory statutory) := by decide +kernel

theorem provider_exit_requires_indefinite_contract_authority_real_calendar_two_months_and_form :
    (scheduled.byProvider framework power readablePaper statutory statutory statutory).established ∧
    (short.byProvider framework power readablePaper statutory statutory statutory).established false ∧
    (monthEnd.byProvider framework power readablePaper statutory statutory statutory).established ∧
    (scheduled.byProvider framework separateAuthority readablePaper statutory statutory statutory).established ∧
    unsettled (scheduled.byProvider framework datedAuthority readablePaper statutory statutory statutory) ∧
    unsettled (scheduled.byProvider framework datedToReceipt readablePaper statutory statutory statutory) ∧
    (scheduled.byProvider framework {power with duration := .fixed} readablePaper
      statutory statutory statutory).established false ∧
    (scheduled.byProvider framework {power with contractIncludesProviderOrdinaryTerminationPower := .no}
      readablePaper statutory statutory statutory).established false ∧
    (scheduled.byProvider framework power invalidForm statutory statutory statutory).established false := by decide +kernel

theorem period_charges_and_prepayment_require_actual_termination_and_complete_amount_attribution :
    (regular.beforeEnd userExit framework userBasis statutory).2 = some 800 ∧
    (advance.refundAfterEnd regular userExit framework userBasis statutory).2 = some 800 ∧
    (partialAdvance.refundAfterEnd regular userExit framework userBasis statutory).2 = some 320 ∧
    (mismatchedAdvance.refundAfterEnd regular userExit framework userBasis statutory).2 = none ∧
    (lateAdvance.refundAfterEnd regular userExit framework userBasis statutory).1.established false ∧
    unsettled (sameMarkAdvance.refundAfterEnd regular userExit framework userBasis statutory).1 ∧
    unsettled (contradictoryAdvance.refundAfterEnd regular userExit framework userBasis statutory).1 ∧
    (regular.beforeEnd dueAfterAsOf framework userBasis statutory).2 = none ∧
    (fractional.beforeEnd userExit framework userBasis statutory).2 = none ∧
    (assignedRounded.beforeEnd userExit framework userBasis statutory).2 = some 801 := by decide +kernel

theorem genuine_special_termination_reuses_the_charge_and_end_rules :
    (hadSpecialExit.alreadyEnded specialBasis framework).established ∧
    (specialCharge.beforeEnd hadSpecialExit framework specialBasis statutory).2 = some 800 ∧
    (specialCharge.beforeEnd hadSpecialExit framework
      (.changeResponse change silence {cancellation with scope.component := "Unzugehörige Kündigung"} statutory)
      statutory).2 = none :=
  by decide +kernel

theorem prohibition_of_termination_fees_does_not_depend_on_the_contracts_age :
    (yearsTerm.prohibited framework statutory).established ∧
    ({yearsTerm with feeChargedForTerminationAsSuch := .no}.prohibited framework statutory).established false :=
  by decide +kernel

private def finding (id : String) (sources : List String) (item outcome : String) (g : Guard) :
    Branch String := ⟨id,sources,item,outcome,g,none⟩
private def demo (id summary : String) (findings : List (Branch String)) : PackageCase :=
  ⟨id,summary,findings,asOf.tick?,[],[]⟩

def cases : List PackageCase := [
  demo "675h-NUTZERFRIST" "Der Vertragsrahmen ist festgestellt. Keine Frist, ein wirksam vereinbarter Monat und eine unwirksame längere Frist werden unterschieden." [
    finding "ohne-frist" [userSource] userExit.id "Nutzerkündigung ohne vereinbarte Frist ist zu ihrem rechtlich bestimmten Termin wirksam"
      (userExit.byUser framework userTerms statutory statutory),
    finding "ein-monat" [userSource] userExit.id "Dieselbe Kündigung wahrt den tatsächlich vereinbarten Monat beim sofortigen Ende"
      (userExit.byUser framework agreedOneMonth statutory statutory),
    finding "ueber-monat" [capSource] longMonth.clause "Vereinbarte zweimonatige Nutzerfrist ist unwirksam"
      (longMonth.ineffective framework statutory),
    finding "nach-unwirksamkeit" [userSource,capSource] userExit.id "Kündigung gilt bei unwirksamer langer Frist und fehlender anderweitiger wirksamer Frist"
      (userExit.byUser framework dueAfterInvalidation statutory statutory)],
  demo "675h-ANBIETERFRIST-UND-FORM" "Der Anbieter kündigt einen unbefristeten Rahmen mit vereinbartem Kündigungsrecht. Zugang, Mindestfrist und dauerhafte Form sind konkret belegt." [
    finding "rechtzeitig-formgerecht" [providerSource,minimumSource,formSource] scheduled.id "Kündigung wahrt Befugnis, zweimonatige Frist und Form"
      (scheduled.byProvider framework power readablePaper statutory statutory statutory),
    finding "sekunde-zufrueh" [minimumSource] short.id "Rechtliches Ende eine Sekunde vor Ablauf der Frist hält diese ein"
      (short.byProvider framework power readablePaper statutory statutory statutory),
    finding "letzter-kalendertag" [minimumSource] monthEnd.id "Fehlender 31. im letzten Monat ist nach den Kalenderregeln berücksichtigt"
      (monthEnd.byProvider framework power readablePaper statutory statutory statutory),
    finding "befristet" [providerSource] scheduled.id "Dieselbe ordentliche Anbieterkündigung ist beim befristeten Vertrag möglich"
      (scheduled.byProvider framework {power with duration := .fixed} readablePaper statutory statutory statutory),
    finding "befugnis-widerspruch" [providerSource] scheduled.id "Anbieterkündigungsbefugnis ist trotz widersprüchlichem Vertragsabschlussdatum eindeutig vereinbart"
      (scheduled.byProvider framework datedAuthority readablePaper statutory statutory statutory),
    finding "formmangel" [formSource] scheduled.id "Flüchtige Anzeige erfüllt die für die Anbieterkündigung erforderliche Form"
      (scheduled.byProvider framework power invalidForm statutory statutory statutory)],
  demo "675h-ANTEIL-UND-VORAUSZAHLUNG" "Der Vertrag endet genau zur Hälfte des Gebührenzeitraums. Vorauszahlung des ganzen Entgelts und rechtlich genau zugeordnete Teilvorauszahlung werden unterschieden." [
    finding "anteil" [apportionSource] regular.id "Zeitlich bis zur Beendigung zugeordneter Teil der regelmäßigen Gebühr ist festgestellt"
      (regular.beforeEnd userExit framework userBasis statutory).1,
    finding "voraus" [refundSource] regular.id "Belegter Vorauszahlungsbetrag für die Zeit nach Vertragsende ist zu erstatten"
      (advance.refundAfterEnd regular userExit framework userBasis statutory).1,
    finding "teil-voraus" [refundSource] regular.id "Der belegte Teilbetrag der konkreten Vorauszahlung ist zu erstatten"
      (partialAdvance.refundAfterEnd regular userExit framework userBasis statutory).1,
    finding "zeit-noch-nicht-erreicht" [apportionSource] regular.id "Das zum späteren Vertragsende benötigte Entgelt ist schon auf Grundlage der Beendigung abrechenbar"
      (regular.beforeEnd dueAfterAsOf framework userBasis statutory).1,
    finding "rundung-offen" [apportionSource] regular.id "Bruchteile eines Cent ergeben bei offener Rundung einen feststehenden Anteil"
      (fractional.beforeEnd userExit framework userBasis statutory).1,
    finding "streitige-zeitmarke" [refundSource] regular.id "Für dasselbe Ereignis belegte widersprüchliche Zeitmarken tragen eine Erstattung"
      (contradictoryAdvance.refundAfterEnd regular userExit framework userBasis statutory).1],
  demo "675h-FOLGE-NACH-AENDERUNGSKUENDIGUNG" "Der Nutzer übt § 675g Abs. 2 aus. Für den dann tatsächlich beendeten Rahmen wird die regelmäßige Gebühr zeitbezogen aufgeteilt." [
    finding "sonderkuendigung" [apportionSource] specialCharge.id "Die genau zugeordnete Sonderkündigung trägt die anteilige Abrechnung"
      (specialCharge.beforeEnd hadSpecialExit framework specialBasis statutory).1],
  demo "675h-KEIN-ENTGELT-FUER-KUENDIGUNG" "Ein Rahmenvertrag sieht eine Gebühr allein für die Bearbeitung der Kündigung in der Anfangszeit vor." [
    finding "kuendigungsgebuehr" [noFeeSource] yearsTerm.id "Eine Gebühr für die Kündigung als solche darf nicht vereinbart werden"
      (yearsTerm.prohibited framework statutory),
    finding "eigene-leistung" [noFeeSource] yearsTerm.id "Nachweislich anderen Leistungen zugehöriges Entgelt wird von dieser besonderen Verbotsnorm ebenfalls erfasst"
      ({yearsTerm with feeChargedForTerminationAsSuch := .no}.prohibited framework statutory)]]

def package : Package := ⟨"payment-framework-termination","Kündigung und Entgeltanteile beim Zahlungsdiensterahmen nach § 675h BGB",cases⟩

end GermanLegalLean.BGB.PaymentFrameworkExitCases
