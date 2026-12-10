import GermanLegalLean.Statutes.BGB.PaymentFrameworkChange
import GermanLegalLean.Statutes.BGB.PaymentServiceAgreementsCases

namespace GermanLegalLean.BGB.PaymentFrameworkChangeCases

open PaymentFrameworkChange
open PaymentFrameworkProtection (Application Departure)
open PaymentServiceAgreementsCases (date dateEvent asOf scope framework conclusion unsettled)
open PaymentServiceAgreements (DatedEvent)
open PaymentInformationRoles (Presentation)
open PaymentTermsMandatory (Clause)

def statutory : Application := .ordinary .yes
def readablePaper : Presentation := ⟨.officialInEeaStateOfOffer .yes,.paper,.yes,.yes⟩
def proposedEffect := date 2026 10 15 36000
def change : Offer := ⟨scope,"G-560 Tarifänderung",scope.serviceProvider,scope.user,
  dateEvent "Änderungsangebot G-560 bei Nutzer" (date 2026 8 15 36000),.found proposedEffect,
  .standardPresentation readablePaper,statutory,.yes,.unknown⟩
def window : LeadTime := ⟨scope,change.id,.found proposedEffect,.found (date 2026 8 15 36000),.yes⟩
def lateChange : Offer := {change with communicated := dateEvent "Späteres alternatives Angebot" (date 2026 8 16 36000)}
def silence : SilenceAgreement := ⟨scope,change.id,conclusion.event,.yes,.yes,.unknown,.individuallyAgreed .yes⟩
def warning : Warnings := ⟨scope,change.id,change.communicated.event,.yes,.yes,.yes⟩
def warningCondition : WarningCondition := .requiredAsValidityCondition warning statutory
def noRejections : ReplyFile := ⟨scope,change.id,[],.found proposedEffect,.yes⟩
def rejected : Refusal := ⟨scope,change.id,scope.user,scope.serviceProvider,
  dateEvent "Zugang eines Widerspruchs zur Änderung" (date 2026 10 14 36000),.yes,.unknown⟩
def cancellation : SpecialCancellation := ⟨scope,change.id,scope.user,scope.serviceProvider,
  dateEvent "Zugang der fristlosen Kündigung wegen Tarifänderung" (date 2026 10 10 36000),.yes,.yes,.unknown⟩

private def missingOtherWarning : Warnings := {warning with usersAttentionDrawnToCostFreeImmediateTermination := .no}
private def standardTerms : SilenceAgreement := {silence with
  validity := .standardTerm "Klausel offen für sämtliche Leistungs- und Entgeltänderungen" .yes .no}
private def permanentDisplay : Offer := {change with
  form := .standardPresentation {readablePaper with medium := .accessible .yes}}
private def qualifyingSmallInstrument : Offer := {change with form := .smallInstrumentException "Instrument D-72" .yes .yes}
private def lateRejection : Refusal := {rejected with
  reached := dateEvent "Hinweis zur selben Zeitmarke wie vorgeschlagene Wirksamkeit" proposedEffect}
private def lateRejectionWithSameName : Refusal := {lateRejection with
  reached := dateEvent rejected.reached.event.name (date 2026 10 16 36000)}
private def falseEarlyRejection : Refusal := {rejected with
  reached := {rejected.reached with event := {rejected.reached.event with established := .no}}}

private def rate : RateAgreement := ⟨scope,"Sollzins R-98",conclusion.event,
  .interest "Z-55" "Öffentliches Register" .yes .yes,.yes,.yes,.no,.yes⟩
private def prematureRate : RateAgreement := {rate with
  agreed := (dateEvent "Ein gesonderter Vorschlag vor dem Rahmenabschluss" (date 2026 6 27 36000)).event}
private def registerFx : RateAgreement := {rate with
  item := "Umrechnung R-66"
  reference := .exchangePublic "W-71" "Öffentliche Quelle W" .yes}
private def providedFx : RateAgreement := {registerFx with reference := .exchangeProvided "W-71" .yes}
private def adjustment : RateAdjustment := ⟨scope,rate.item,"Z-55",
  (dateEvent "Referenzwert ändert sich" (date 2026 11 1 36000)).event,.yes,.unknown⟩
private def miscalculating : RateAgreement := {rate with disadvantageFromTheCalculationForThisUser := .yes}

private def businessClause : Clause := ⟨scope,"Rahmenfrage unabhängig von Einzelzahlung","Abbedingung des Warnhinweises für Unternehmer",
  ⟨.payment675 'g',some 2,some 3,.yes⟩,.excludingThisNormInWholeOrPart,
  (dateEvent "Konkret vereinbarte Unternehmerklausel" (date 2026 7 22 36000)).event,
  .given .no,.yes,.yes,.lawfullyAssessed .yes⟩
private def clauseContext : PaymentInformationTerritory.Context := ⟨framework.contract,businessClause.payment,asOf,.yes,
  .directlyAssigned .yes,.noExcludingContext .yes,.formed⟩
private def lawForBusinessWarning : Application :=
  .possibleDeparture ⟨businessClause,clauseContext,.noOtherAfterReview .yes,change.id,.yes⟩

set_option maxRecDepth 18000
set_option maxHeartbeats 53000000

theorem two_month_boundary_and_durable_classification_remain_separate :
    (change.admissible framework window).established ∧
    (lateChange.admissible framework window).established false ∧
    (permanentDisplay.admissible framework window).established false ∧
    (qualifyingSmallInstrument.admissible framework window).established ∧
    ({lateChange with form := qualifyingSmallInstrument.form}.admissible framework window).established false ∧
    unsettled (change.admissible framework {window with latestLawfulOffer := .unknown}) := by decide +kernel

theorem silence_uses_the_valid_clause_and_an_event_complete_reply_file :
    (deemedConsent change framework window silence warningCondition noRejections statutory).established ∧
    (deemedConsent change framework window silence warningCondition {noRejections with refusals := [rejected]} statutory).established false ∧
    (deemedConsent change framework window silence warningCondition {noRejections with refusals := [lateRejection]} statutory).established ∧
    (deemedConsent change framework window standardTerms warningCondition noRejections statutory).established false ∧
    (deemedConsent change framework window silence warningCondition
      {noRejections with refusals := [falseEarlyRejection,lateRejectionWithSameName]} statutory).established ∧
    unsettled (deemedConsent change framework window silence warningCondition
      {noRejections with refusals := [rejected,lateRejectionWithSameName]} statutory) ∧
    unsettled (deemedConsent change framework window silence warningCondition {noRejections with completeThrough := .unknown} statutory) :=
  by decide +kernel

theorem notice_of_both_safeguards_and_cost_free_exit_can_be_examined_separately :
    (warning.duty silence change framework statutory).established ∧
    (missingOtherWarning.duty silence change framework statutory).established ∧
    (warning.delivered silence change framework statutory).established ∧
    (missingOtherWarning.delivered silence change framework statutory).established false ∧
    (cancellation.immediatelyEndsFramework change silence framework statutory).established ∧
    ({cancellation with reached := dateEvent "Kündigung erst zum Änderungstermin" proposedEffect}
      |>.immediatelyEndsFramework change silence framework statutory).established false ∧
    (warning.duty silence change framework lawForBusinessWarning).established false ∧
    (cancellation.immediatelyEndsFramework change silence framework lawForBusinessWarning).established := by decide +kernel

theorem silence_does_not_amend_the_lawfully_terminated_framework :
    (effectiveAmendmentBySilence change framework window silence warningCondition noRejections statutory
      (.lawfullyContinues scope change.id (.found proposedEffect) .yes)).established ∧
    (effectiveAmendmentBySilence change framework window silence warningCondition noRejections statutory
      (.specialCancellation cancellation statutory)).established false ∧
    unsettled (effectiveAmendmentBySilence change framework window silence warningCondition noRejections statutory .unknown) :=
  by decide +kernel

theorem immediate_rate_changes_rely_on_exactly_the_agreed_verifiable_reference :
    (rate.definesAgreedReference framework).established ∧
    (registerFx.definesAgreedReference framework).established ∧
    (providedFx.definesAgreedReference framework).established ∧
    (adjustment.immediateWithoutPriorNotice rate framework statutory statutory).established ∧
    (adjustment.immediateWithoutPriorNotice prematureRate framework statutory statutory).established false ∧
    ({adjustment with actualReferenceValueUsed := "Abweichender aktueller Zins"}
      |>.immediateWithoutPriorNotice rate framework statutory statutory).established false ∧
    (miscalculating.prohibitedCalculation framework statutory).established ∧
    (adjustment.immediateWithoutPriorNotice miscalculating framework statutory statutory).established false :=
  by decide +kernel

private def branch (id : String) (sources : List String) (item effect : String) (g : Guard) :
    Branch String := ⟨id,sources,item,effect,g,none⟩
private def exampleCase (id summary : String) (findings : List (Branch String)) : PackageCase :=
  ⟨id,summary,findings,asOf.tick?,[],[]⟩

def cases : List PackageCase := [
  exampleCase "675g-ZWEI-MONATE-UND-FORM" "Ein Bankangebot ist am belegten Ende der Zweimonatsgrenze tatsächlich zugegangen. Papier und ein lediglich flüchtiges Anzeigefenster werden verglichen." [
    branch "rechtzeitig-und-formgerecht" [offerSource] change.id "Angebot erfüllt Frist und Form"
      (change.admissible framework window),
    branch "spaeter-zugang" [offerSource] change.id "Angebot nach dem rechtlich bestimmten Stichtag erfüllt die gesetzliche Frist"
      (lateChange.admissible framework window),
    branch "fluechtig" [offerSource] change.id "Nur flüchtig einsehbarer Text erfüllt die formale Anforderung"
      (permanentDisplay.admissible framework window),
    branch "kleinbetragsinstrument" [offerSource] change.id "Das rechtzeitige Angebot besteht trotz besonderer Vereinbarung zum konkret qualifizierten Kleinbetragsinstrument"
      (qualifyingSmallInstrument.admissible framework window)],
  exampleCase "675g-SCHWEIGEN-UND-ABLEHNUNG" "Ein tatsächlich einschlägiger Änderungsmechanismus trifft auf abgeschlossene oder unvollständige Antwortakten. Die Inhaltskontrolle einer anderen, umfassenden AGB-Klausel fiel negativ aus." [
    branch "rechtlich-still" [silenceSource] change.id "Zustimmung gilt nach Fristablauf bei qualifizierter Abrede und geschlossener widerspruchsfreier Akte als erteilt"
      (deemedConsent change framework window silence warningCondition noRejections statutory),
    branch "rahmen-beendet" [silenceSource,cancellationSource] change.id "Schweigen bewirkt noch eine Änderung des Rahmens, der zuvor durch Sonderkündigung bereits beendet ist"
      (effectiveAmendmentBySilence change framework window silence warningCondition noRejections statutory
        (.specialCancellation cancellation statutory)),
    branch "rahmen-besteht" [silenceSource] change.id "Zustimmungsfiktion wirkt als Änderung in dem am vorgesehenen Zeitpunkt noch bestehenden Rahmen"
      (effectiveAmendmentBySilence change framework window silence warningCondition noRejections statutory
        (.lawfullyContinues scope change.id (.found proposedEffect) .yes)),
    branch "ablehnung-vorher" [silenceSource] change.id "Zustimmungsfiktion trägt trotz rechtzeitig zugegangener Ablehnung"
      (deemedConsent change framework window silence warningCondition {noRejections with refusals := [rejected]} statutory),
    branch "fehlende-akte" [silenceSource] change.id "Zustimmungsfiktion ist trotz ungeklärter Antwortakte belegt"
      (deemedConsent change framework window silence warningCondition {noRejections with completeThrough := .unknown} statutory),
    branch "widerspruechliche-zeiten" [silenceSource] change.id "Dieselbe Ablehnungskennung mit zwei positiv festgestellten Zeiten trägt eine sichere Folgerung"
      (deemedConsent change framework window silence warningCondition
        {noRejections with refusals := [rejected,lateRejectionWithSameName]} statutory),
    branch "unwirksame-agb" [silenceSource] change.id "Zustimmungsfiktion greift trotz negativ geprüfter Inhaltskontrolle der Klausel"
      (deemedConsent change framework window standardTerms warningCondition noRejections statutory)],
  exampleCase "675g-HINWEIS-UND-FRISTLOSE-KUENDIGUNG" "Bei tatsächlich vereinbarter Zustimmungsfiktion sind beide Hinweise erforderlich. Kündigung geht vor dem Änderungstermin zu." [
    branch "hinweis" [warningsSource] change.id "Mit dem Angebot genannte Folgen des Schweigens und Kündigungsrechte erfüllen die Hinweispflicht"
      (warning.delivered silence change framework statutory),
    branch "hinweispflicht" [warningsSource] change.id "Fehlender Hinweis auf die kostenfreie Kündigung lässt die Pflicht, darauf hinzuweisen, bestehen"
      (missingOtherWarning.duty silence change framework statutory),
    branch "hinweis-unvollstaendig" [warningsSource] change.id "Hinweispflicht ist auch ohne Aufklärung über die kostenfreie fristlose Kündigung erfüllt"
      (missingOtherWarning.delivered silence change framework statutory),
    branch "fristlose-kuendigung" [cancellationSource] change.id "Rechtzeitig zugegangene Kündigung beendet den Rahmenvertrag ohne Frist und ohne Kündigungsentgelt"
      (cancellation.immediatelyEndsFramework change silence framework statutory),
    branch "abbedingung" [warningsSource] change.id "Die Hinweispflicht bleibt im nachgewiesen und ausschließlich dafür abbedungenen Unternehmerfall bestehen"
      (warning.duty silence change framework lawForBusinessWarning)],
  exampleCase "675g-REFERENZZINS-UND-WECHSELKURS" "Zinssatz beruht auf öffentlicher prüfbarer Quelle und Kurs auf einer öffentlichen beziehungsweise vom Anbieter zugänglich gemachten Quelle." [
    branch "zins" [interestSource] rate.item "Der beiderseits überprüfbare öffentliche Referenzzins ist vereinbart und rechtlich geeignet"
      (rate.definesAgreedReference framework),
    branch "wechsel-oeffentlich" [exchangeSource] registerFx.item "Öffentlich zugänglicher, vertraglich bezeichneter Referenzwechselkurs ist geeignet"
      (registerFx.definesAgreedReference framework),
    branch "wechsel-durch-anbieter" [exchangeSource] providedFx.item "Der Dienstleister macht den vertraglich vereinbarten Wechselkurs zugänglich"
      (providedFx.definesAgreedReference framework),
    branch "unmittelbar" [indexSource] adjustment.item "Abrede und genau zugeordnete Referenzänderung wirken ohne vorherige Unterrichtung"
      (adjustment.immediateWithoutPriorNotice rate framework statutory statutory),
    branch "benachteiligend" [calculationSource] miscalculating.item "Gesondert belegte Benachteiligung durch die vereinbarte Methode ist untersagt"
      (miscalculating.prohibitedCalculation framework statutory)]]

def package : Package := ⟨"payment-framework-amendment","Änderungen von Zahlungsdiensterahmenverträgen nach § 675g BGB",cases⟩

end GermanLegalLean.BGB.PaymentFrameworkChangeCases
