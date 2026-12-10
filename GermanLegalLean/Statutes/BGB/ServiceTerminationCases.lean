import GermanLegalLean.Statutes.BGB.EmploymentNoticePeriods

namespace GermanLegalLean.BGB.ServiceTerminationCases

open AvoidanceGrounds (Moment Observation)
open ServiceContracts (ServiceRef)
open Obligations (Datum)
open ServiceContractDuration ServiceNoticePeriods EmploymentNoticePeriods
open Std.Time

private def finding (id text : String) (r : Review) (sources : List String) (g : Guard)
    (time : Option Tick := none) : Branch String :=
  ⟨"service-termination-" ++ id,sources,r.agreement.ref.subject,text,g,if g.established then time else none⟩

private def plainEnd (r : Review) (e : FixedEnd) : Branch String :=
  finding "ordinary-fixed-term-expires" "Die rechtlich festgelegte Dienstzeit ist abgelaufen." r [endSource]
    (e.ordinaryExpiry r) e.firstAfterTerm.tick?

private def employmentExpiry (r : Review) (term : FixedEmploymentExpiry) : List (Branch String) :=
  [finding "fixed-employment-rules-apply" "Für den befristeten Arbeitsvertrag gilt das Teilzeit- und Befristungsgesetz."
    r [fixedEmploymentSource] ((Duration.defined term.fixedTerm).fixedEmploymentRegime r),
   finding "established-end-under-fixed-term-law" "Das durch die spezialgesetzlichen Belege bestimmte Ende ist eingetreten."
    r [fixedEmploymentSource] (term.occurred r) term.firstAfterLegalEnd.tick?]

private def mayGiveOrdinaryNotice (r : Review) (n : Notice) (term : ServiceContractDuration.Duration) : Branch String :=
  finding "indefinite-contract-ordinary-termination-route" "Bei festgestellter unbestimmter Dauer ist eine Kündigung nach Maßgabe der §§ 621–623 zu prüfen."
    r [ordinarySource] (n.ordinaryAvailability r term)

private def nonEmployment (x : NonEmploymentReview) : List (Branch String) :=
  let row (id source label : String) (g : Guard) := finding id label x.relationship [source] g x.calendar.proposedFirstAfter.tick?
  [row "daily-next-day" dailySource "Die bei Tagesvergütung relevante Grenze nach Zugang ist erreicht." x.daily,
   row "weekly-first-workday" weeklySource "Zugang lag spätestens am ersten Werktag der Woche für den einschlägigen Sonnabend." x.weekly,
   row "monthly-fifteenth" monthlySource "Die Kündigung ist spätestens am 15. für den Schluss des Kalendermonats zugegangen." x.monthly,
   row "quarterly-six-weeks" quarterSource "Die Kündigung wahrt für den Quartalsschluss sechs Wochen." x.quarterEnd,
   row "not-by-time-freely" freelySource "Bei der geprüften Vergütungsform und einem bestätigten Nebenverhältnis ist der Termin frei." x.independentOfPeriods,
   row "not-by-time-but-principal" mainLivelihoodSource "Beim geprüften Hauptdienstverhältnis ist die Zweiwochenfrist gewahrt." x.twoWeeks]

private def employmentTiming (x : StatutoryNotice) : List (Branch String) :=
  [finding "statutory-standard-four-weeks" "Die Grundfrist von vier Wochen zum 15. oder zum Monatsende ist gewahrt."
    x.employment [regularSource] x.regular x.calendar.proposedFirstAfter.tick?,
   finding "agreed-trial-fortnight" "Die Zweiwochenfrist innerhalb der rechtlich berücksichtigten Probezeit ist gewahrt."
    x.employment [probationSource] x.duringProbation x.calendar.proposedFirstAfter.tick?] ++
  SeniorityBand.all.map fun b => finding (s!"statutory-seniority-band-{b.minimum}")
    s!"Bei mindestens {b.minimum} Beschäftigungsjahren wahrt die Arbeitgeberkündigung in dieser Stufe {b.months} Monat(e) zum Monatsende."
    x.employment [b.source] (x.forSeniority b) x.calendar.proposedFirstAfter.tick?

private def tariffTiming (x : StatutoryNotice) (t : TariffReview) : List (Branch String) :=
  [finding "normative-tariff-deviation" "Der bezeichnete Tarifvertrag enthält eine abweichende und hier kraft Tarifrechts geltende Regel."
      x.employment [tariffSource] (t.bindsByTariff x),
   finding "nonbound-parties-agreed-to-applicable-tariff" "Die Parteien haben im Geltungsbereich wirksam die bezeichnete Tarifregel vereinbart."
      x.employment [adoptionSource] (t.adopted x),
   finding "tariff-schedule-allows-date" "Der Kündigungstermin genügt der als einschlägig nachgewiesenen Tarifregel."
      x.employment [tariffSource,adoptionSource] (t.timing x) x.calendar.proposedFirstAfter.tick?]

private def individualTiming (x : StatutoryNotice) (p : IndividualAgreement) : List (Branch String) :=
  [finding "temporary-assistance-exception" "Die Einzelfallvoraussetzungen der Aushilferegel sind festgestellt."
      x.employment [temporarySource] (p.temporaryAllows x),
   finding "small-employer-four-week-exception" "Der Kleinbetriebsvorbehalt und die Mindestfrist von vier Wochen sind im konkreten Fall belegt."
      x.employment [smallSource] (p.smallAllows x),
   finding "statutory-roster-count"
      ((p.staff.bind (·.quarters x)).elim "Die gewichtete Beschäftigtenzahl bleibt offen."
        (fun n => s!"Die festgestellte übliche Beschäftigtenzahl beträgt {n} Viertelstellen."))
      x.employment [countsSource]
      (match p.staff with | some staff => staff.report x countsSource | none => gap countsSource "Vollständiger Beschäftigtenstamm"),
   finding "shorter-individual-schedule" "Die bezeichnete einzelvertragliche Abweichung und der Termin erfüllen die geprüfte Ausnahme."
      x.employment [limitedSource] (p.shorter x) x.calendar.proposedFirstAfter.tick?,
   finding "longer-individual-schedule" "Die längere vereinbarte Frist ist im geprüften Umfang zulässig und gewahrt."
      x.employment [longerSource] (p.longer x) x.calendar.proposedFirstAfter.tick?,
   finding "worker-notice-asymmetry-bar" "Eine für dieselbe Kündigungssituation längere Arbeitnehmerfrist ist nach § 622 Abs. 6 ausgeschlossen."
      x.employment [noAsymmetrySource] (p.employeeAsymmetry x)]

private def writing (x : EmploymentFormReview) : List (Branch String) :=
  [finding "employment-ending-in-written-form" "Die Erklärung erfüllt die für diese Beendigung erforderliche Schriftform."
      x.relationship [writingSource] x.writingObserved,
   finding "electronic-replacement-statutorily-excluded" "Die elektronische Form ist für diese Beendigung gesetzlich ausgeschlossen."
      x.relationship [electronicSource] x.electronicExcluded]

private def longContract (x : FiveYearReview) (r : Review) (n : Notice) (received endAfter : Moment) : List (Branch String) :=
  [finding "long-service-five-year-power" "Nach fünf Jahren kann die dienstverpflichtete Person das erfasste langjährige Dienstverhältnis kündigen."
      r [longSource] (x.afterFiveYears r n received),
   finding "long-service-six-month-notice" "Die besondere Kündigung wahrt die Sechsmonatsfrist zum geprüften Ende."
      r [sixMonthsSource] (x.permitsEnd r n received endAfter) endAfter.tick?]

namespace Examples

private def day (year : Year.Offset) (month : Month.Ordinal) (date : Day.Ordinal) (sec : Fin 86400 := 0) : Moment :=
  ⟨PlainDate.ofYearMonthDayClip year month date,sec⟩
private def current (month : Month.Ordinal) (date : Day.Ordinal) (sec : Fin 86400 := 0) := day 2028 month date sec
private def previous := day 2021 12 15
private def ref : ServiceRef := ⟨"Dienstvertrag R93","Paula","Vereinsbank","Lagerleitung"⟩
private def asOf := current 12 30
private def context (kind : RelationshipKind) : Review :=
  ⟨⟨ref,asOf,.occurred previous,.yes,.yes,.yes⟩,kind⟩
private def service := context (.otherService .yes)
private def job := context (.employment .yes)
private def noticeId := "Kündigung N93"
private def paper : Form.Facts := {declarations := .single {actualDocument := .yes,handwrittenNameSignature := .yes}}
private def signedRelease : Form.Facts := {
  declarations := .bilateral {actualDocument := .yes,handwrittenNameSignature := .yes}
    {actualDocument := .yes,handwrittenNameSignature := .yes}
  samePaperDocument := .yes
}
private def qualifiedElectronic : Form.Facts := {
  declarations := .single {
    actualDocument := .no,certifiedPaperSignature := .no,certifiedPaperMark := .no,actualElectronicDocument := .yes,
    addedName := .yes,ownQualifiedSignature := .yes,certifiedQualifiedSignature := .no,
    certifiedHandwrittenElectronicSignature := .no,certifiedHandwrittenElectronicMark := .no}
  jointNotarialRecording := .no
  judicialSettlement := .no
}
private def makeNotice (time : Moment) (employer : Bool := false) : Notice :=
  let sender := if employer then ref.recipient else ref.provider
  let recipient := if employer then ref.provider else ref.recipient
  ⟨ref,noticeId,sender,recipient,.occurred time,some (.assessed
    ⟨noticeId,recipient,Stamp.known (time.tick?.getD 0),.yes⟩),.termination,paper,.yes⟩
private def closing (received ending : Moment) : ClosingDayReview := ⟨ref,noticeId,received,ending⟩
private def noTime := Duration.indefinite .yes .yes .yes
private def fixed : FixedEnd := ⟨ref,.agreedTime,.yes,current 4 1⟩
private def fixedEmployment : FixedEmploymentExpiry := ⟨fixed,current 4 1,.yes,.yes⟩
private def purposeEmployment : FixedEmploymentExpiry :=
  ⟨{fixed with basis := .natureOrPurpose},current 4 15,.yes,.yes⟩
private def earlyService := {service with agreement := {service.agreement with asOf := current 3 21}}

private def ordinary (pay : PayPeriod) (received ending : Moment) (week : Option WorkingWeek := none) : NonEmploymentReview :=
  ⟨service,makeNotice received,closing received ending,pay,.yes,week⟩
private def week : WorkingWeek := ⟨ref,"Synthetischer Prüfungsort",.yes,
  [⟨(current 3 13).day,"Synthetischer Prüfungsort",.yes⟩,⟨(current 3 14).day,"Synthetischer Prüfungsort",.no⟩]⟩
private def daily := ordinary .daily (current 3 3) (current 3 5)
private def dailyEarly := ordinary .daily (current 3 3) (current 3 4)
private def weekly := ordinary .weekly (current 3 14 82799) (current 3 19) (some week)
private def weeklyLate := ordinary .weekly (current 3 15) (current 3 19) (some week)
private def monthly := ordinary .monthly (current 3 15 86399) (current 4 1)
private def monthlyLate := ordinary .monthly (current 3 16) (current 4 1)
private def quarterly := ordinary .quarterlyOrLonger (current 2 18) (current 4 1)
private def quarterlyLate := ordinary .quarterlyOrLonger (current 2 19) (current 4 1)
private def free := ordinary (.notByTimePeriod .no) (current 3 3 60000) (current 3 3 60001)
private def principal := ordinary (.notByTimePeriod .yes) (current 3 3) (current 3 18)
private def principalEarly := ordinary (.notByTimePeriod .yes) (current 3 3) (current 3 17)
private def formal : EmploymentFormReview := ⟨job,makeNotice (current 3 3)⟩
private def formalRelease : EmploymentFormReview := {
  formal with
  ending := {
    formal.ending with
    id := "Aufhebungsvertrag A93"
    form := .mutualAgreement
    documents := signedRelease
  }
}

private def employment (received ending : Moment) (fromEmployer : Bool := false)
    (years : Datum Nat := .unknown) : StatutoryNotice :=
  ⟨job,makeNotice received fromEmployer,closing received ending,.noAgreement .yes,
    some ⟨ref,noticeId,ref.recipient,received,years,.yes⟩,.yes⟩
private def general := employment (current 3 3) (current 4 1)
private def regularTooEarly := employment (current 3 4) (current 4 1)
private def longest : TrialPeriod := ⟨ref,current 1 1,current 10 1,.dayStart,.yes,.yes⟩
private def trialGood := {employment (current 6 30) (current 7 15) with probation := .trial longest}
private def trialTooLate := {employment (current 7 1) (current 7 16) with probation := .trial longest}
private def senior (b : SeniorityBand) (years : Nat) : StatutoryNotice :=
  let monthOfEnding := (current 1 31).day.addMonthsClip (Month.Offset.ofNat b.months)
  let ending : Moment := ⟨(monthLast monthOfEnding).addDays 1,0⟩
  employment (current 1 31) ending true (.found years)
private def tariff : TariffReview :=
  ⟨ref,"Tarifvertrag K93",⟨.weeks 1,.anyDay⟩,.yes,.yes,.yes,.yes,.yes,.no⟩
private def adoptedTariff : TariffReview := {
  tariff with
  ruleAppliesNormativelyForBothParties := .no
  employeeBound := .no
  employerBound := .no
  applicationAgreedBetweenTheseParties := .yes
}
private def faster := employment (current 3 5) (current 3 13) true (.found 1)
private def smallStaff : EmployerSize :=
  let full : List StaffEntry := (List.range 19).map (fun i => ⟨s!"Vollzeit {i}",.worker 14400⟩)
  let part : List StaffEntry := [⟨"Teilzeit links",.worker 1200⟩,⟨"Teilzeit rechts",.worker 1200⟩,⟨"Ausbildung",.training⟩]
  ⟨ref,full ++ part,.yes⟩
private def largerStaff := {smallStaff with ordinaryRoster := smallStaff.ordinaryRoster ++
  [StaffEntry.mk "Weitere Kraft" (.worker 1201)]}
private def temporary : IndividualAgreement :=
  ⟨ref,"Aushilfe P93",⟨.weeks 1,.anyDay⟩,.yes,.yes,.no,.no,.no,some ⟨ref,.yes,.no⟩,none⟩
private def small : IndividualAgreement :=
  ⟨ref,"Mindestfrist P94",⟨.weeks 4,.anyDay⟩,.yes,.yes,.yes,.no,.no,none,some smallStaff⟩
private def noFifteenth := employment (current 3 5) (current 4 3) true (.found 1)
private def longer : IndividualAgreement :=
  ⟨ref,"Verlängerte Frist P95",⟨.weeks 6,.anyDay⟩,.yes,.no,.yes,.yes,.no,none,none⟩
private def sixWeeks := employment (current 3 5) (current 4 17)

private def lasting : FiveYearReview := ⟨ref,day 2023 1 1,.dayStart,.yes,.forLifetime "Rebecca" .yes,.yes,.yes⟩
private def leave := makeNotice (current 1 1)
private def continuation : ContinuationFacts := ⟨ref,current 4 1,.yes,.occurred (current 4 2),.yes,
  ref.recipient,.occurred (current 4 2),.yes,.yes⟩
private def protest : ContinuationProtest := ⟨ref,ref.recipient,ref.provider,.occurred (current 4 3),
  current 4 1,.yes,.yes⟩

private def digitalRef : ServiceRef := ⟨"Digitaldienst S93","Speicher AG","Farah","Cloudspeicher D93"⟩
private def digitalReview : Review := ⟨{service.agreement with ref := digitalRef},.otherService .yes⟩
private def digitalUnit : DigitalProductScope.UnitRef := ⟨digitalRef.agreement,digitalRef.service,"Speicherbereitstellung",none⟩
private def digitalCase : DigitalProductScope.Facts := {
  context := {
    contract := {
      id := digitalRef.agreement
      customer := digitalRef.recipient
      business := digitalRef.provider
      atTime := previous.tick?.getD 0
      concluded := .yes
      otherwiseEffective := .yes
      customerStatus := .given .yes
      businessStatus := .given .yes
      normApplicable := .yes
    }
    asOf := asOf.tick?.getD 0
    product := {
      id := digitalRef.service
      kind := .service {enablesStorage := .yes}
      objectOfPromisedSupplyByTrader := .yes
      developedToConsumersSpecifications := .no
      carrier := .noPhysicalCarrier
    }
    price := .monetary
    data := ⟨.no,.no,.no,.no⟩
    transition := .contractFrom2022
    exceptions := {
      telecommunications := .notTelecom
      treatmentUnder630a := .no
      gambling := {gamblingService := .no}
      financialService := .no
      software := {provisionOfSoftware := .no}
      publicEvent := {toThePublic := .no}
      informationWithinReferencedIwg := .no
    }
    bundle := ⟨.no,[],.yes⟩
    linked := .independent
  }
  duty := {ref := digitalUnit,specificallyOwed := .yes,timing := .agreed ⟨(current 2 1).tick?,.yes,.yes⟩}
  delivery := ⟨[],asOf.tick?,.yes⟩
  nonSupply := {
    refusal := ⟨some ⟨⟨"Konkrete Bereitstellungsverweigerung",(current 2 2).tick?.getD 0,.yes⟩,digitalUnit,.yes⟩,.yes⟩
  }
  limitation := ⟨.no,.no,.no⟩
}
private def digital : DigitalEndingReview := ⟨digitalRef,.nonProvision digitalCase,.yes,.yes⟩
private def pureContent : DigitalEndingReview := {digital with route := .nonProvision {digitalCase with
  context := {digitalCase.context with product := {digitalCase.context.product with kind := .content ⟨.yes,.yes⟩}}}}
private def isOpen (g : Guard) : Bool := !g.established && !g.established false

set_option maxHeartbeats 20000000
set_option maxRecDepth 8192

theorem elapsed_period_indefinite_notice_and_special_regimes_are_distinct :
    (fixed.ordinaryExpiry service).established = true ∧
    (fixed.ordinaryExpiry earlyService).established false = true ∧ (fixed.ordinaryExpiry job).established false = true ∧
    (fixedEmployment.occurred job).established = true ∧
  ({fixedEmployment with firstAfterLegalEnd := current 4 15}.occurred job).established false = true ∧
  (purposeEmployment.occurred job).established = true ∧
    (fixedEmployment.occurred service).established false = true ∧
    (monthly.termination.ordinaryAvailability service noTime).established = true ∧
    (monthly.termination.ordinaryAvailability service (.defined fixed)).established false = true := by decide

theorem digital_service_requires_binding_to_the_actual_consumer_contract :
    (digital.right digitalReview).established = true ∧
    (pureContent.right digitalReview).established false = true ∧ isOpen (digital.right service) = true := by decide

theorem all_nonemployment_periods_have_effective_and_ineffective_witnesses :
    daily.daily.established = true ∧ dailyEarly.daily.established false = true ∧
    weekly.weekly.established = true ∧ weeklyLate.weekly.established false = true ∧
    monthly.monthly.established = true ∧ monthlyLate.monthly.established false = true ∧
    quarterly.quarterEnd.established = true ∧ quarterlyLate.quarterEnd.established false = true ∧
    free.allowed.established = true ∧ principal.twoWeeks.established = true ∧
    principalEarly.twoWeeks.established false = true ∧ isOpen {weekly with workingWeek := none}.weekly = true := by decide

theorem every_employer_threshold_is_reached_separately :
    SeniorityBand.all.all (fun band => (senior band band.minimum).forSeniority band |>.established) = true ∧
    SeniorityBand.all.all (fun band => (senior band (band.minimum - 1)).forSeniority band |>.established false) = true := by decide

theorem four_week_and_probation_boundaries_are_distinct :
    general.regular.established = true ∧ regularTooEarly.regular.established false = true ∧
    trialGood.duringProbation.established = true ∧ trialTooLate.duringProbation.established false = true ∧
    (senior .two 2).regular.established false = true := by decide

theorem tariff_application_and_adoption_are_separate_grounds :
    (tariff.timing faster).established = true ∧ (tariff.adopted faster).established false = true ∧
    (adoptedTariff.adopted faster).established = true ∧
    ({adoptedTariff with employmentWithinTerritorialAndPersonalScope := .no}.timing faster).established false = true := by decide

theorem individual_exception_counts_workforce_and_detects_asymmetry :
    smallStaff.quarters noFifteenth = some 80 ∧ largerStaff.quarters noFifteenth = some 83 ∧
    StaffRole.quarters (.worker 1800) = some 3 ∧ StaffRole.quarters (.worker 1801) = some 4 ∧
    (small.shorter noFifteenth).established = true ∧
    ({small with staff := some largerStaff,temporary := some ⟨ref,.no,.no⟩}.shorter noFifteenth).established false = true ∧
    (temporary.shorter faster).established = true ∧
    ({temporary with temporary := some ⟨ref,.yes,.yes⟩}.shorter faster).established false = true ∧
  (small.shorter (employment (current 3 5) (current 4 3) true (.found 8))).established false = true ∧
  isOpen ({small with schedule := ⟨.weeks 3,.anyDay⟩}.smallAllows noFifteenth) = true ∧
    (longer.longer sixWeeks).established = true ∧
    ({longer with employeePeriodIsLongerForSameSituation := .yes}.longer sixWeeks).established false = true := by decide

theorem writing_cannot_be_substituted_by_qualified_electronic_signature :
    formal.writingObserved.established = true ∧ formal.electronicExcluded.established = true ∧
    formalRelease.writingObserved.established = true ∧ formalRelease.electronicExcluded.established = true ∧
    ({formal with ending := {formal.ending with documents := qualifiedElectronic}}.writingObserved).established false = true ∧
    ({formal with relationship := service}.electronicExcluded).established false = true := by decide

theorem special_long_duration_route_and_actual_continuation :
    (lasting.permitsEnd service leave (current 1 1) (current 7 2)).established = true ∧
    (lasting.permitsEnd service leave (current 1 1) (current 7 1)).established false = true ∧
    ({lasting with commitment := .fixedEnd (current 1 1) .yes}.afterFiveYears service leave (current 1 1)).established false = true ∧
  ({lasting with commitment := .fixedEnd (current 2 1) .yes}.afterFiveYears service
    (makeNotice (current 2 2)) (current 2 2)).established false = true ∧
    (continuation.indefinitelyContinues service (.noneAfterFullReview .yes)).established = true ∧
    (continuation.indefinitelyContinues service (.recorded protest .yes)).established false = true ∧
    isOpen (continuation.indefinitelyContinues service (.recorded {protest with legallyPromptAndEffective := .no} .no)) = true := by decide

private def demo (id description : String) (r : Review) (results : List (Branch String)) : PackageCase :=
  ⟨"service-termination-" ++ id,description,results,r.agreement.asOf.tick?,[],[]⟩

private def nonWorkDemo (id text : String) (x : NonEmploymentReview) : PackageCase :=
  demo id text x.relationship (nonEmployment x)

private def continuedDemo (id text : String) (p : ProtestReview) : PackageCase :=
  demo id text service [finding "fixed-service-continued-indefinitely" "Das wissentlich fortgesetzte Dienstverhältnis gilt im geprüften Fall als auf unbestimmte Zeit verlängert."
    service [extensionSource] (continuation.indefinitelyContinues service p) (continuation.continuedAt.when?.bind Moment.tick?)]

private def digitalDemo (id text : String) (d : DigitalEndingReview) (r : Review) : PackageCase :=
  demo id text r [finding "digital-services-special-termination" "Bei dem konkreten Verbrauchervertrag ist ein zusätzlicher Weg der Vertragsbeendigung nach den Vorschriften zu digitalen Produkten belegt."
    r [digitalSource] (d.right r)]

def cases : List PackageCase :=
  [demo "fixed-term-elapsed" "Die beim Dienstvertrag rechtlich vereinbarte Dauer ist überschritten." service [plainEnd service fixed],
   demo "fixed-term-pending" "Die vereinbarte Dauer läuft beim Prüfzeitpunkt fort." earlyService [plainEnd earlyService fixed],
   demo "indefinite-contract" "Eine Dauer ist weder vereinbart noch aus Natur oder Zweck der Dienste bestimmbar."
      service [mayGiveOrdinaryNotice service monthly.termination noTime],
   demo "fixed-contract-ordinary-route-blocked" "Die Zeitdauer steht fest." service
      [mayGiveOrdinaryNotice service monthly.termination (.defined fixed)],
   demo "fixed-employment-special-regime" "Der Arbeitsvertrag ist wirksam kalendermäßig befristet. Die ermittelte Zeitgrenze stimmt mit der vereinbarten Grenze überein."
      job (employmentExpiry job fixedEmployment),
   demo "fixed-employment-mismatched-calendar-end" "Bei unverändert gültiger kalendermäßiger Befristung liegt das behauptete Ende zwei Wochen nach der vereinbarten Zeitgrenze."
      job (employmentExpiry job {fixedEmployment with firstAfterLegalEnd := current 4 15}),
   demo "purpose-employment-later-effective-end" "Der Zweck ist am Eingangstag erreicht. Nach dem belegten Spezialrecht tritt das Ende erst mit ausreichendem zeitlichem Abstand ein."
      job (employmentExpiry job purposeEmployment),
   demo "civil-service-no-fixed-employment-law" "Die befristeten Dienste bilden ein sonstiges Dienstverhältnis."
      service (employmentExpiry service fixedEmployment),
   digitalDemo "consumer-digital-storage-not-provided" "Der bezahlte digitale Speicher wird nicht bereitgestellt. Die Leistungsverweigerung ist belegt." digital digitalReview,
   digitalDemo "same-digital-file-only-content" "Die gleiche Akte betrifft lediglich digitalen Inhalt." pureContent digitalReview,
   digitalDemo "digital-file-misaligned" "Der Digitaldienstbefund gehört zu einem anderen bezeichneten Dienstvertrag." digital service,
   nonWorkDemo "daily-allowed" "Bei Tagesvergütung ist frühestens der Ablauf des Folgetags möglich." daily,
   nonWorkDemo "daily-too-soon" "Der gewünschte Endtermin fällt noch auf den Zugangstag." dailyEarly,
   nonWorkDemo "weekly-monday-holiday-tuesday" "In der synthetischen örtlichen Kalenderakte ist der Montag Feiertag. Die Kündigung geht Dienstag zu." weekly,
   nonWorkDemo "weekly-late" "Die Kündigung in derselben Kalenderwoche geht erst am Mittwoch zu." weeklyLate,
   nonWorkDemo "weekly-holiday-unknown" "Der örtlich einschlägige Werktagskalender ist unbekannt." {weekly with workingWeek := none},
   nonWorkDemo "monthly-fifteenth-allowed" "Die Kündigung zum Ende März geht am 15. März zu." monthly,
   nonWorkDemo "monthly-sixteenth-late" "Die Kündigung zum Ende März geht am 16. März zu." monthlyLate,
   nonWorkDemo "quarter-six-weeks" "Der 18. Februar und der Quartalsschluss 31. März im Schaltjahr halten den nötigen Abstand." quarterly,
   nonWorkDemo "quarter-one-day-late" "Der Zugang am 19. Februar macht die Frist bis zum Quartalsschluss um einen Tag zu kurz." quarterlyLate,
   nonWorkDemo "not-periodic-secondary" "Die Vergütung ist nicht zeitabschnittsbezogen und die Dienste beanspruchen nicht hauptsächlich die Erwerbstätigkeit." free,
   nonWorkDemo "not-periodic-principal-valid" "Die Dienste beanspruchen hauptsächlich die Erwerbstätigkeit. Die Zweiwochenfrist ist gewahrt." principal,
   nonWorkDemo "not-periodic-principal-too-soon" "Bei dem Hauptdienstverhältnis liegt nur ein Tag zu wenig zwischen Zugang und Ende." principalEarly,
   demo "employment-regular-date" "Vier Wochen und der richtige Endtag sind belegt." job (employmentTiming general),
   demo "employment-below-four-weeks" "Der Zugang verkürzt die Regelkündigungsfrist um einen Tag." job (employmentTiming regularTooEarly),
   demo "probation-last-day-of-six-months" "Die Probezeit ist für neun Monate vereinbart. Der Zugang liegt noch im sechsten Monat." job (employmentTiming trialGood),
   demo "probation-day-after-maximum" "Beim Zugang ist die gesetzliche Sechsmonatsgrenze bereits erreicht." job (employmentTiming trialTooLate),
   demo "normative-tariff" "Diese abweichende Tarifregel gilt kraft Tarifrechts." job (tariffTiming faster tariff),
   demo "tariff-adopted-by-unbound-parties" "Beide ungebundenen Parteien vereinbaren den im Geltungsbereich einschlägigen Tarif." job (tariffTiming faster adoptedTariff),
   demo "tariff-outside-scope" "Die verbindliche Geltung außerhalb des Tarifbereichs ist verneint."
      job (tariffTiming faster {adoptedTariff with employmentWithinTerritorialAndPersonalScope := .no}),
   demo "shorter-for-temporary-assistance" "Eine vorübergehende Aushilfe wird nicht über drei Monate hinaus fortgesetzt." job (individualTiming faster temporary),
   demo "temporary-assistance-continued" "Das Aushilfsarbeitsverhältnis wird über drei Monate hinaus fortgesetzt."
      job (individualTiming faster {temporary with temporary := some ⟨ref,.yes,.yes⟩}),
   demo "quarters-equal-twenty-workers" "Die gewichtete übliche Beschäftigtenzahl beträgt genau 20. Der abweichende Termin wahrt vier Wochen."
      job (individualTiming noFifteenth small),
   demo "quarters-above-twenty-workers" "Eine weitere Kraft mit mehr als 20 Wochenstunden führt zu mehr als 20 gewichteten Beschäftigten."
      job (individualTiming noFifteenth {small with staff := some largerStaff,temporary := some ⟨ref,.no,.no⟩}),
   demo "small-employer-does-not-shorten-seniority-period" "Der Betrieb erreicht gewichtet genau zwanzig Beschäftigte. Der Arbeitgeber kündigt bei acht Jahren Betriebszugehörigkeit mit einer kürzeren einzelvertraglichen Frist."
      job (individualTiming (employment (current 3 5) (current 4 3) true (.found 8)) small),
   demo "clause-three-weeks-and-file-four-weeks" "Der Vertragsplan nennt drei Wochen. Derselbe Aktenbefund behauptet zugleich vier Wochen als Mindestfrist."
      job (individualTiming noFifteenth {small with schedule := ⟨.weeks 3,.anyDay⟩}),
   demo "longer-individual-agreement" "Die für beide Seiten vereinbarte längere Frist wird gewahrt."
      job (individualTiming sixWeeks longer),
   demo "worker-asymmetry" "Die Klausel belastet die kündigende Arbeitnehmerseite mit einer längeren Frist."
      job (individualTiming sixWeeks {longer with employeePeriodIsLongerForSameSituation := .yes}),
   demo "original-signed-termination" "Die einseitige Kündigung liegt handschriftlich unterschrieben vor." job (writing formal),
   demo "bilateral-signed-release" "Beide Parteien unterschreiben den Aufhebungsvertrag eigenhändig auf derselben Urkunde."
      job (writing formalRelease),
   demo "electronic-employment-termination" "Die Kündigung ist allein als qualifiziert elektronisch signierte Erklärung dokumentiert."
      job (writing {formal with ending := {formal.ending with documents := qualifiedElectronic}}),
   demo "long-service-life-six-months" "Ein auf Lebenszeit vereinbartes Dienstverhältnis. Der Dienstverpflichtete kündigt nach Ablauf von fünf Jahren mit sechs Monaten Abstand."
      service (longContract lasting service leave (current 1 1) (current 7 2)),
   demo "long-service-six-months-too-short" "Die gleiche Kündigung soll einen Tag vor Ablauf der Sechsmonatsfrist enden."
      service (longContract lasting service leave (current 1 1) (current 7 1)),
   demo "long-service-notice-after-final-date" "Die nach mehr als fünf Jahren fest auslaufende Dienstzeit ist bei Zugang schon beendet."
      service (longContract {lasting with commitment := .fixedEnd (current 2 1) .yes} service
        (makeNotice (current 2 2)) (current 2 2) (current 8 4)),
   continuedDemo "continuation-no-timely-protest" "Der Dienst wird nach Ablauf mit Wissen der anderen Partei fortgesetzt. Die vollständige Akte weist keinen Widerspruch aus."
      (.noneAfterFullReview .yes),
   continuedDemo "continuation-timely-protest" "Gegen die konkrete Fortsetzung ist wirksam und unverzüglich widersprochen worden." (.recorded protest .yes),
   continuedDemo "continuation-protest-history-open" "Der rechtzeitige Widerspruch bleibt ohne vollständige Akte offen." .unknown] ++
  (SeniorityBand.all.flatMap fun band =>
      let n := band.minimum
      [demo (s!"seniority-{n}-reached") s!"Der Arbeitgeber kündigt bei genau {n} anrechenbaren Jahren zu dem hier vorgesehenen Monatsende."
        job (employmentTiming (senior band n)),
       demo (s!"seniority-{n}-not-reached") s!"Beim Arbeitgeberzugang liegt genau ein Jahr weniger als die Schwelle von {n} Jahren vor."
        job (employmentTiming (senior band (n - 1)))])

end Examples

def package : Package :=
  ⟨"service-termination","Dauer, Kündigung, Form und Fortsetzung des Dienstverhältnisses (§§ 620–625 BGB)",Examples.cases⟩

end GermanLegalLean.BGB.ServiceTerminationCases
