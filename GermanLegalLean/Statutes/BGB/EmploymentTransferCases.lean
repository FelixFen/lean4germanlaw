import GermanLegalLean.Statutes.BGB.EmploymentTransferNotice

namespace GermanLegalLean.BGB.EmploymentTransferCases

open EmploymentTransfer EmploymentTransferNotice
open ServiceContracts (ServiceRef)
open AvoidanceGrounds (Moment Observation)
open LeaseNoticeEvidence (Access)
open Std.Time
open Std.Internal (Rat mkRat)

private def record (id outcome : String) (r : Review) (sources : List String) (g : Guard)
    (atTime : Option Tick := none) : Branch String :=
  ⟨"employment-transfer-" ++ id,sources,r.employee.contract.subject,outcome,g,if g.established then atTime else none⟩

private def successionFindings (r : Review) : List (Branch String) :=
  let time := r.transfer.effective.when?.bind Moment.tick?
  [record "transfer-trigger" "Der gesetzliche Grundtatbestand des Eintritts des neuen Betriebsinhabers ist für dieses Arbeitsverhältnis erfüllt."
    r [successionSource] r.successionBasis time,
   record "incoming-employer-enters-this-relationship" s!"{r.transfer.ref.incoming} tritt in die Rechte und Pflichten des betroffenen Arbeitsverhältnisses ein."
    r [successionSource] r.succeeds time]

private def collectiveFindings (c : CollectiveTerm) (r : Review) (change : Change) (year : YearWindow)
    (later : CurrentNormReview) : List (Branch String) :=
  let proposed := change.action.when?.bind Moment.tick?
  [record "former-collective-terms-incorporated" "Die festgestellte kollektivrechtliche Regelung wird Bestandteil des übergehenden Arbeitsverhältnisses."
    r [collectiveSource] (c.incorporated r later) (r.transfer.effective.when?.bind Moment.tick?),
   record "other-collective-rule-qualifies-for-exception" "Die andere einschlägige Kollektivregel beim neuen Inhaber trägt die Ausnahme von Satz 2."
    r [newNormSource] (later.exempts c r),
   record "adverse-change-before-year-excluded" "Die nachteilige Änderung der übernommenen Bedingung ist vor Jahresablauf durch § 613a Abs. 1 Satz 2 gesperrt."
    r [protectedSource] (change.earlyChangeBar c r year later) proposed,
   record "lapsed-collective-norm-exception" "Der Wegfall der früheren Kollektivregel trägt die Ausnahme zur vorzeitigen Änderung."
    r [lapseSource] (change.earlyByLapse c r year later) proposed,
   record "alternative-tariff-agreement-exception" "Die Vereinbarung eines anderen einschlägigen Tarifvertrags trägt die Ausnahme bei fehlender beiderseitiger Tarifbindung."
    r [accordSource] (change.earlyByTariffAgreement c r year later) proposed]

private def debtFindings (d : ExistingDebt) (r : Review) (w : YearWindow) (e : FormerEntityOutcome)
    (period : AssessmentPeriod) : List (Branch String) :=
  let portion := d.proportionalAmount r w e period
  let timelyDue := strictlyBefore r.transfer.effective d.maturity d.fellDueAfterTransferAtCommonTime
      proRataSource "Die betreffende Verpflichtung ist erst nach dem Betriebsübergang fällig"
  [record "former-employer-liable-jointly" "Der bisherige Arbeitgeber haftet für die bestimmte Verpflichtung im jeweils einschlägigen Umfang als Gesamtschuldner."
    r [liableSource] (d.joint r w e),
   record "former-employer-proportionate-share"
    (match portion with
     | some cents => s!"Der aus dem Bemessungszeitraum ermittelte Haftungsanteil des früheren Arbeitgebers beträgt exakt {cents} Cent."
     | none => "Der Haftungsanteil des früheren Arbeitgebers ist anhand des Bemessungszeitraums und des Betrags zu bestimmen.")
    r [proRataSource] (.all [d.joint r w e,timelyDue,
      if portion.isSome then .top else .fact "Betrag und Beleg des rechtlich einschlägigen Bemessungszeitraums" .unknown [proRataSource]]),
   record "former-entity-extinguished-by-conversion" "Der bisherige Rechtsträger ist durch eine erfasste Umwandlung erloschen. Die Haftung nach § 613a Abs. 2 ist im Fall ausgeschlossen."
    r [dissolvedSource] (e.excludes r)]

private def dismissalFindings (d : Dismissal) (r : Review) : List (Branch String) :=
  let time := d.declared.when?.bind Moment.tick?
  [record "dismissal-because-of-transfer-ineffective" "Die konkret bezeichnete Kündigung ist unwirksam, weil sie wegen dieses Betriebsübergangs ausgesprochen ist."
    r [terminationSource] (d.ineffectiveBecauseOfTransfer r) time,
   record "dismissal-independent-grounds" "Der konkret festgestellte andere Kündigungsgrund bleibt eigenständig zu beurteilen."
    r [independentReasonSource] (d.independentGroundRemains r) time]

private def informationFindings (i : Information) (c : NoticeContext) (r : Review) : List (Branch String) :=
  let arrival := (i.accessed c informationSource).2
  [record "information-duty-before-transfer" "Der bisherige Arbeitgeber oder der neue Inhaber muss die betroffene Person vor dem Übergang in Textform unterrichten."
    r [informationSource] (c.affected informationSource),
   record "information-text-form-before-transfer" "Die vollständige Unterrichtung in Textform ist vor dem Betriebsübergang nachgewiesen."
    r [informationSource] (i.completedBeforeTransfer c r) arrival,
   record "information-states-actual-or-planned-time" "Die festgestellte Unterrichtung nennt den tatsächlichen oder beabsichtigten Übergangszeitpunkt."
    r [timingSource] (i.timing c) arrival,
   record "information-identifies-the-reason" "Der konkrete Grund des Übergangs wurde mitgeteilt."
    r [reasonsSource] (i.reasons c) arrival,
   record "information-describes-employment-consequences" "Die rechtlichen, wirtschaftlichen und sozialen Folgen wurden mitgeteilt."
    r [effectsSource] (i.consequences c) arrival,
   record "information-describes-envisaged-measures" "Die vorgesehenen Maßnahmen für die Arbeitnehmer wurden mitgeteilt."
    r [measuresSource] (i.measures c) arrival]

private def objectionFindings (o : Objection) (c : NoticeContext) (i : Information) (clock : ObjectionClock)
    (r : Review) : List (Branch String) :=
  let arrival := (o.receipt c).2
  [record "written-objection-in-time" "Der schriftliche Widerspruch ist innerhalb des anhand der Unterrichtung bestimmten Monats zugegangen."
    r [objectionSource] (o.inMonthlyWindow c i clock) arrival,
   record "objection-to-proper-employer" "Der Widerspruch ist an einen der gesetzlich zugelassenen Arbeitgeber gerichtet."
    r [recipientSource] (.all [o.directedToEither c,(o.receipt c).1]) arrival]

namespace Examples

private def day (year : Year.Offset) (m : Month.Ordinal) (d : Day.Ordinal) (sec : Fin 86400 := 0) : Moment :=
  ⟨PlainDate.ofYearMonthDayClip year m d,sec⟩
private def sampleTime (m : Month.Ordinal) (d : Day.Ordinal) (sec : Fin 86400 := 0) : Moment := day 2027 m d sec
private def transferred := sampleTime 4 1
private def original : TransferRef := ⟨"Übergang U20","Werkstattabteilung W20","Alma GmbH","Neuer Werkstattbetrieb"⟩
private def contract : ServiceRef := ⟨"Arbeitsvertrag Y20","Tessa",original.previous,"Einsatz in der Werkzeugwartung"⟩
private def reviewAt (whenAt : Moment) : Review :=
  ⟨⟨original,whenAt,.occurred transferred,.part,.yes,.yes⟩,
   ⟨original,contract,transferred,.yes,.yes,.yes⟩,.documented ⟨original,contract,whenAt,.no⟩⟩
private def r := reviewAt (sampleTime 6 15)
private def endedWithoutTransfer := {r with transfer := {r.transfer with
  transferredUnit := .other
  differentHolderAcquiresThisUnitByLegalTransaction := .no}}
private def beforeProof : Review := {r with objection := .unknown}
private def wrongUnit := {r with employee := {r.employee with assignedToTheTransferredUnit := .no}}
private def window : YearWindow := ⟨original,transferred,.event,.yes⟩
private def term : CollectiveTerm := ⟨original,contract,"Werkstattzuschlag",⟨"Betriebsvereinbarung B20",.worksAgreement,.yes⟩,.yes⟩
private def noRule : CurrentNormReview := .noneApplies .yes
private def otherRule : CurrentNormReview := .otherAtIncoming ⟨original,contract,term.subject,⟨"Tarifvertrag N2",.tariffAgreement,.yes⟩,.yes⟩
private def costlyChange : Change := ⟨original,contract,term.subject,.occurred (sampleTime 4 16),.unknown,.yes,.yes,.no,.no,.no⟩
private def laterReview := reviewAt (day 2028 4 3)
private def afterYear := {costlyChange with
  action := .occurred (day 2028 4 2)
  previousCollectiveRuleStillApplies := .no}
private def alternativeTariff := {costlyChange with
  noMutualTariffCoverage := .yes
  agreedOtherTariffCoversTheCase := .yes
  partiesAgreedToApplyThatTariff := .yes}
private def originalDebtor : FormerEntityOutcome := .continuing .yes
private def dissolved : FormerEntityOutcome := .extinguishedByTransformation .yes .yes
private def debt : ExistingDebt := ⟨original,contract,"Überstundenanspruch W4",.occurred (sampleTime 3 29),.found (sampleTime 4 7),.unknown,.unknown,.yes,.found 61000⟩
private def period : AssessmentPeriod := ⟨original,contract,debt.id,sampleTime 3 1,sampleTime 5 1,.yes⟩
private def dismissal : Dismissal := ⟨original,contract,"Kündigung K20",original.previous,contract.provider,
  .occurred (sampleTime 3 24),.yes,.yes,.unknown⟩
private def c : NoticeContext := ⟨original,contract,r.transfer.asOf,.yes,.yes,.yes⟩
private def textForm : Form.DeclarationFacts := {
  readable := .yes
  declarantNamed := .yes
  declarationOnMedium := .yes
  personallyAddressed := .yes
  sufficientlyAccessibleRetention := .yes
  unchangedReproduction := .yes
}
private def receipt (id person : String) (time : Moment) : Access :=
  .assessed ⟨id,person,Stamp.known (time.tick?.getD 0),.yes⟩
private def correct : Information :=
  ⟨original,contract,"Informationsbrief I68",original.incoming,contract.provider,textForm,
   some (receipt "Informationsbrief I68" contract.provider (sampleTime 3 1)),.yes,.yes,.yes,.yes,.yes,.yes,.yes,.yes,.unknown⟩
private def form : Form.Facts := {declarations := .single {actualDocument := .yes,handwrittenNameSignature := .yes}}
private def clock : ObjectionClock := ⟨original,contract,correct.id,(sampleTime 3 1).day,"Erklärungsort W",.yes,
  [⟨(sampleTime 4 1).day,"Erklärungsort W",.no⟩]⟩
private def objected : Objection := ⟨original,contract,"Widerspruch W68",contract.provider,original.previous,form,
  some (receipt "Widerspruch W68" original.previous (sampleTime 4 1 80000)),.yes,.unknown⟩
private def afterDay : Objection := {objected with access := some (receipt objected.id original.previous (sampleTime 4 2))}
private def toNew : Objection := {objected with recipient := original.incoming,access := some (receipt objected.id original.incoming (sampleTime 4 1 80000))}
private def defective := {correct with disclosesSocialConsequences := .unknown}
private def rejectedContents := {correct with
  disclosesKnownOrPlannedTransferTime := .no
  disclosesReasonForThisTransfer := .no
  disclosesAllEnvisagedMeasures := .no}
private def lateInformation := {correct with access := some (receipt correct.id contract.provider (sampleTime 4 1 18000))}
private def weekendClock : ObjectionClock := {clock with calendarDayOfInformationReceipt := (sampleTime 4 1).day,holidays :=
  [⟨(sampleTime 5 3).day,clock.place,.no⟩]}
private def openBy (g : Guard) : Bool := !g.established && !g.established false

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

theorem the_transfer_and_the_collective_rule_require_the_specific_job_and_date :
  r.succeeds.established = true ∧ wrongUnit.succeeds.established false = true ∧
  (term.incorporated r noRule).established = true ∧ (term.incorporated r otherRule).established false = true ∧
  (otherRule.exempts term r).established = true ∧ (costlyChange.earlyChangeBar term r window noRule).established = true ∧
  ({costlyChange with previousCollectiveRuleStillApplies := .no}.earlyByLapse term r window noRule).established = true ∧
  ({costlyChange with previousCollectiveRuleStillApplies := .no}.earlyChangeBar term r window noRule).established false = true ∧
  (alternativeTariff.earlyByTariffAgreement term r window noRule).established = true ∧
  (afterYear.earlyByLapse term laterReview window noRule).established false = true ∧
  (afterYear.earlyChangeBar term laterReview window noRule).established false = true := by decide

theorem joint_liability_uses_the_debt_creation_deadline_and_elapsed_assessment_period :
  (debt.joint r window originalDebtor).established = true ∧
  debt.proportionalAmount r window originalDebtor period = some (mkRat 31000 1) ∧
  (debt.joint r window dissolved).established false = true ∧
  ({debt with incurred := .occurred (sampleTime 4 2)}.joint r window originalDebtor).established false = true ∧
  ({debt with dueAt := .found (day 2028 4 2)}.joint r window originalDebtor).established false = true := by decide

theorem transfer_related_dismissal_is_distinct_from_separate_grounds :
  (dismissal.ineffectiveBecauseOfTransfer r).established = true ∧
  (dismissal.independentGroundRemains r).established false = true ∧
  ({dismissal with becauseOfThisTransfer := .no,independentReasonActuallyInvoked := .yes}.independentGroundRemains r).established = true ∧
  openBy ({dismissal with becauseOfThisTransfer := .unknown}.ineffectiveBecauseOfTransfer r) = true := by decide

theorem information_and_the_objection_period_depend_on_content_receipt_and_calendar :
  (correct.completedBeforeTransfer c r).established = true ∧
  (lateInformation.completedBeforeTransfer c r).established false = true ∧
  (correct.contentsComplete c).established = true ∧
  (correct.completedBeforeTransfer c endedWithoutTransfer).established false = true ∧
  (defective.consequences c).established = false ∧ openBy (defective.startsClock c) = true ∧
  (rejectedContents.timing c).established false = true ∧ (rejectedContents.reasons c).established false = true ∧
  (rejectedContents.measures c).established false = true ∧ (rejectedContents.startsClock c).established false = true ∧
  clock.firstLateTick correct c = (sampleTime 4 2).tick? ∧
  weekendClock.firstLateTick lateInformation c = (sampleTime 5 4).tick? ∧
  (objected.inMonthlyWindow c correct clock).established = true ∧
  (afterDay.inMonthlyWindow c correct clock).established false = true ∧
  (toNew.inMonthlyWindow c correct clock).established = true ∧
  ({objected with recipient := "Unbeteiligter Betrieb"}.inMonthlyWindow c correct clock).established false = true := by decide

theorem an_established_objection_displaces_succession_and_flags_a_contrary_file :
  openBy beforeProof.succeeds = true ∧ beforeProof.successionBasis.established = true ∧
  (withVerifiedObjection beforeProof c correct clock objected).succeeds.established false = true ∧
  (withVerifiedObjection beforeProof c correct clock objected).successionBasis.established = true ∧
  openBy (withVerifiedObjection r c correct clock objected).succeeds = true ∧
  (withVerifiedObjection r c correct clock objected).succeeds.gaps.any (·.evidence == .disputed) = true := by decide

private def demo (id description : String) (findings : List (Branch String))
    (asOf : Moment := r.transfer.asOf) : PackageCase :=
  ⟨"employment-transfer-" ++ id,description,findings,asOf.tick?,[],[]⟩

def cases : List PackageCase := [
  demo "same-workplace-existing-employment" "Der bezeichnete Betriebsteil geht durch Rechtsgeschäft über. Das Arbeitsverhältnis gehört zum Stichtag zu diesem Teil. Eine vollständige Prüfung ergibt keinen wirksamen Widerspruch."
    (successionFindings r),
  demo "employment-assigned-elsewhere" "Die Person ist im selben Unternehmen einer anderen Einheit zugeordnet." (successionFindings wrongUnit),
  demo "collective-benefit-protected" "Der Werkstattzuschlag aus der alten Betriebsvereinbarung soll vor dem Jahrestag nachteilig geändert werden."
    (collectiveFindings term r costlyChange window noRule),
  demo "collective-rule-at-successor" "Beim neuen Inhaber gilt eine andere Kollektivregel über genau den Zuschlag."
    (collectiveFindings term r costlyChange window otherRule),
  demo "collective-expiry" "Die bisherige Betriebsvereinbarung gilt bei der Änderung nicht mehr."
    (collectiveFindings term r {costlyChange with previousCollectiveRuleStillApplies := .no} window noRule),
  demo "qualified-other-tariff-agreement" "Bei festgestellter fehlender beiderseitiger Tarifbindung ist die Anwendung eines anderen einschlägigen Tarifvertrags vereinbart."
    (collectiveFindings term r alternativeTariff window noRule),
  demo "collective-change-after-protection" "Die Änderung erfolgt am ersten Tag nach Fristablauf. Der Wegfall der alten Betriebsvereinbarung wird als Befund aufgenommen. Die Frage einer Ausnahme innerhalb der Frist stellt sich außerhalb ihres Zeitraums nicht."
    (collectiveFindings term laterReview afterYear window noRule) laterReview.transfer.asOf,
  demo "pre-existing-debt-and-allocated-share" "Eine Verpflichtung von 610 Euro entsteht vor Übergang. Von 61 Bemessungstagen vergingen am Übergangsstichtag 31. Die Fälligkeit liegt nach Übergang innerhalb eines Jahres."
    (debtFindings debt r window originalDebtor period),
  demo "previous-entity-extinct" "Der erfasste bisherige Rechtsträger ist durch Umwandlung erloschen."
    (debtFindings debt r window dissolved period),
  demo "not-a-debt-before-transfer" "Die Verpflichtung ist nach dem Betriebsübergang entstanden."
    (debtFindings {debt with incurred := .occurred (sampleTime 4 2)} r window originalDebtor period),
  demo "dismissal-triggered-by-transfer" "Der bisherige Arbeitgeber erklärt die Kündigung gerade wegen des Betriebsübergangs."
    (dismissalFindings dismissal r),
  demo "dismissal-other-identified-reason" "Ein unabhängiger Kündigungsgrund ist im konkreten Fall bezeichnet."
    (dismissalFindings {dismissal with becauseOfThisTransfer := .no,independentReasonActuallyInvoked := .yes} r),
  demo "timely-complete-written-information" "Ein Arbeitgeber informiert vorab in Textform vollständig über den Zeitpunkt, Grund, Folgen und vorgesehene Maßnahmen."
    (informationFindings correct c r),
  demo "plan-without-actual-legal-transfer" "Der Brief über den damals beabsichtigten Vorgang war vollständig. Der später durchgeführte Vorgang ist rechtlich kein Betriebsübergang."
    (informationFindings correct c endedWithoutTransfer),
  demo "unknown-social-effects" "Offen bleibt, ob die rechtlich einschlägigen sozialen Folgen mitgeteilt wurden."
    (informationFindings defective c r ++ objectionFindings objected c defective clock r),
  demo "missing-required-timing-reason-and-measures" "Der Brief wahrt die Textform, enthält nachweislich aber weder Zeitpunkt, Grund noch eine Mitteilung zu den vorgesehenen Maßnahmen."
    (informationFindings rejectedContents c r ++ objectionFindings objected c rejectedContents clock r),
  demo "written-objection-last-day" "Der eigenhändig unterschriebene Widerspruch geht dem bisherigen Arbeitgeber am letzten Tag zu."
    (objectionFindings objected c correct clock r ++ successionFindings (withVerifiedObjection beforeProof c correct clock objected)),
  demo "one-day-late-and-incoming-recipient" "Die Prüfung vergleicht den Eingang am letzten Fristtag beim neuen Inhaber und einen Eingang nach Fristablauf beim früheren Arbeitgeber."
    (objectionFindings toNew c correct clock r ++ [record "written-objection-first-late-day" "Der Widerspruch des Gegenfalls ist vor Ablauf der bestimmten Frist zu prüfen."
      r [objectionSource] (afterDay.inMonthlyWindow c correct clock)]),
  demo "late-notice-and-shifted-end" "Die vollständige Auskunft geht am Tag des Betriebsübergangs danach zu. Die Wirksamkeit als Fristbeginn ist rechtlich bestätigt. Der Monatsablauf am Samstag verschiebt sich auf den belegten Montag."
    (informationFindings lateInformation c r ++ objectionFindings {objected with access := some (receipt objected.id original.previous (sampleTime 5 3 80000))}
      c lateInformation weekendClock r),
  demo "contrary-objection-records" "Eine wirksame Widerspruchserklärung steht einer gegenteiligen, demselben Vertrag zugeordneten Feststellung gegenüber."
    (successionFindings (withVerifiedObjection r c correct clock objected))]

end Examples

def package : Package := ⟨"employment-transfer", "Betriebsübergang, Haftung, Unterrichtung und Widerspruch nach § 613a BGB", Examples.cases⟩

end GermanLegalLean.BGB.EmploymentTransferCases
