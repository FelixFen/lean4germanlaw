import GermanLegalLean.Statutes.BGB.AdultCareJudicialOversight

namespace GermanLegalLean.BGB.AdultCareUrgentIntervention

open AdultCareAppointment
open AdultCareDutiesAndWishes
open AdultCareApprovalProcedure (CaseFile before)
open AdultCareDepositBlocking (verifiedAt verifiedEvent)
open AdultCareTransactionApprovals (fact gap report)
open KinshipAndParentage (Event)

abbrev groundsId := "bgb.1867.1.urgent-reasons-to-believe-appointment-requirements-met"
abbrev notAppointedId := "bgb.1867.1.caretaker-cannot-yet-be-appointed"
abbrev preventedId := "bgb.1867.1.caretaker-prevented-from-performing"
abbrev measureId := "bgb.1867.1.court-takes-urgently-necessary-measures"

structure EmergencySubject where
  caseRef : CaseRef
  court : String
  area : Area
  measure : String
  eligibleCourtForThisEmergency : Evidence := .unknown
  deriving Repr

def EmergencySubject.identified (r : EmergencySubject) (src : String) : Guard := .all [r.caseRef.identified,
  r.area.identified src, .check "Gericht und konkrete vorläufige Maßnahme sind bezeichnet" (!r.court.isEmpty && !r.measure.isEmpty),
  fact src "Das bezeichnete Betreuungsgericht ist für diese Eilmaßnahme zuständig" r.eligibleCourtForThisEmergency]

structure UrgentIndications where
  caseRef : CaseRef
  area : Area
  measure : String
  indicatorsOfLegalInabilityFromIllnessOrDisability : Evidence := .unknown
  indicatorsForAgeAndNecessaryScope : Evidence := .unknown
  indicatorsForProceduralPath : Evidence := .unknown
  freeWillIsNoLegalBarOnPresentAssessment : Evidence := .unknown
  qualityOfUrgentEvidence : Evidence := .unknown
  deriving Repr

def UrgentIndications.establish (r : UrgentIndications) (s : EmergencySubject) : Guard :=
  if r.caseRef != s.caseRef || r.area != s.area || r.measure != s.measure then
    gap groundsId "Die Eilprüfung zur Betreuerbestellung betrifft genau den Zeitpunkt, Aufgabenkreis und die Person dieser Maßnahme"
  else .all [
    fact groundsId "Ernsthafte Gründe sprechen für krankheits- oder behinderungsbedingtes rechtliches Unvermögen im betroffenen Bereich"
      r.indicatorsOfLegalInabilityFromIllnessOrDisability,
    fact groundsId "Rechtlich maßgebliches Alter, Fehlen ausreichender anderer Hilfen und erforderlicher Aufgabenkreis sind in der Eilprüfung hinreichend belegt"
      r.indicatorsForAgeAndNecessaryScope,
    fact groundsId "Der einschlägige Verfahrensweg für die Bestellung ist nach der Eilprüfung tragfähig" r.indicatorsForProceduralPath,
    fact groundsId "Nach dem dringenden Befund steht der Bestellung freier entgegenstehender Wille nicht entgegen" r.freeWillIsNoLegalBarOnPresentAssessment,
    fact groundsId "Die konkreten Befunde erreichen im geprüften Umfang die Schwelle dringender Gründe zur Bestellung"
      r.qualityOfUrgentEvidence]

inductive GroundsForAppointment where
  | established (review : Eligibility)
  | urgentIndications (review : UrgentIndications)
  | unknown | disputed
  deriving Repr

def GroundsForAppointment.sufficient (r : GroundsForAppointment) (s : EmergencySubject) : Guard :=
  match r with
  | .established q =>
    if q.need.context == s.caseRef && q.need.area == s.area && q.court == s.court then q.appointAdult
    else gap groundsId "Ein eigenständig formal geprüfter Bestellungsgrund wurde demselben Eilanlass zugeordnet"
  | .urgentIndications q => q.establish s
  | .unknown => gap groundsId "Dringende Gründe für die Annahme des konkreten Bestellungsgrundes sind geprüft"
  | .disputed => fact groundsId "Dringende Gründe für die Bestellung im konkreten Umfang sind streitig" .disputed

structure UnavailableAppointment where
  context : CaseRef
  area : Area
  measure : String
  noCompetentCaretakerYet : Evidence := .unknown
  couldNotAppointInTime : Evidence := .unknown
  deriving Repr

def UnavailableAppointment.needed (r : UnavailableAppointment) (s : EmergencySubject) : Guard :=
  if r.context != s.caseRef || r.area != s.area || r.measure != s.measure then
    gap notAppointedId "Fehlende rechtzeitige Bestellung betrifft die bezeichnete Person, Maßnahme und den Eilzeitpunkt"
  else .all [fact notAppointedId "Im konkret betroffenen Bereich ist noch kein zuständiger Betreuer wirksam bestellt" r.noCompetentCaretakerYet,
    fact notAppointedId "Bis zur zur Vermeidung von Nachteilen gebotenen Maßnahme konnte kein zuständiger Betreuer bestellt werden" r.couldNotAppointInTime]

structure PreventedCaretaker where
  assignedMatter : Matter
  reasonOfPrevention : String
  preventedFromThisAct : Evidence := .unknown
  deriving Repr

def PreventedCaretaker.needed (r : PreventedCaretaker) (s : EmergencySubject) : Guard :=
  let m := r.assignedMatter
  if m.context != s.caseRef || m.area != s.area || m.question != s.measure || m.office.order.court != s.court then
    gap preventedId "Verhinderung des zuständigen Betreuers betrifft den konkret zugewiesenen ausstehenden Vorgang am Eilzeitpunkt"
  else .all [m.covered preventedId,
    .check "Der Verhinderungsgrund des zuständigen Betreuers ist bezeichnet" !r.reasonOfPrevention.isEmpty,
    fact preventedId "Der zuständige Betreuer kann seine Pflicht bei dieser konkreten Maßnahme zur gebotenen Zeit nicht erfüllen" r.preventedFromThisAct]

inductive AppointmentObstacle where
  | unavailable (record : UnavailableAppointment)
  | prevented (record : PreventedCaretaker)
  | neither (reviewedNoObstacle : Evidence)
  | unknown | disputed
  deriving Repr

def AppointmentObstacle.find (r : AppointmentObstacle) (s : EmergencySubject) (src : String) : Guard :=
  match r with
  | .unavailable q => if src == notAppointedId then q.needed s else .bottom
  | .prevented q => if src == preventedId then q.needed s else .bottom
  | .neither .yes => .bottom
  | .neither .disputed | .disputed => fact src "Konkretes Hindernis im Aufgabenbereich ist streitig" .disputed
  | _ => gap src "Fehlende rechtzeitige Bestellung oder Verhinderung des zuständigen Betreuers ist festgestellt"

structure EmergencyWillAssessment where
  context : CaseRef
  measure : String
  applicableWishOrPresumedWillTakenIntoAccount : Evidence := .unknown
  scopedLegalLimitsApplied : Evidence := .unknown
  deriving Repr

def EmergencyWillAssessment.qualifies (r : EmergencyWillAssessment) (s : EmergencySubject) : Guard :=
  if r.context != s.caseRef || r.measure != s.measure then
    gap AdultCareJudicialOversight.wishesId "Die Prüfung der Wünsche oder des mutmaßlichen Willens betrifft dieselbe Maßnahme am Eilzeitpunkt"
  else .all [
    fact AdultCareJudicialOversight.wishesId "Der einschlägige Wunsch oder mutmaßliche Wille ist für die Eilmaßnahme berücksichtigt"
      r.applicableWishOrPresumedWillTakenIntoAccount,
    fact AdultCareJudicialOversight.wishesId "Die rechtlichen Anforderungen des § 1821 Absätze 2 bis 4 wurden auf genau diese Eilmaßnahme angewandt"
      r.scopedLegalLimitsApplied]

structure IndependentCourtNeed where
  caseRef : CaseRef
  court : String
  area : Area
  aLawfulCourtMeasureCanPreventThisHarmInTime : Evidence := .unknown
  helpWithoutCourtCanPreventThisHarmInTime : Evidence := .unknown
  deriving Repr

def IndependentCourtNeed.establish (r : IndependentCourtNeed) (s : EmergencySubject) : Guard :=
  if r.caseRef != s.caseRef || r.court != s.court || r.area != s.area then
    gap measureId "Der eigenständige Befund zum gerichtlichen Handlungsbedarf betrifft denselben Eilfall"
  else .all [
    fact measureId "Eine rechtlich zulässige gerichtliche Maßnahme kann den Nachteil im geprüften Umfang rechtzeitig abwenden"
      r.aLawfulCourtMeasureCanPreventThisHarmInTime,
    .deny (fact measureId "Ohne die gerichtliche Maßnahme steht rechtzeitig wirksame Hilfe für diesen Eilanlass zur Verfügung"
      r.helpWithoutCourtCanPreventThisHarmInTime)]

structure EmergencyReview where
  subject : EmergencySubject
  reasons : GroundsForAppointment
  obstacle : AppointmentObstacle
  delayCausesDisadvantageForThisPerson : Evidence := .unknown
  thisMeasureUrgentlyRequired : Evidence := .unknown
  anotherTimelySubstituteAvailable : Evidence := .unknown
  willAssessment : Option EmergencyWillAssessment := none
  judicialAct : CaseFile CaseEvent := .unknown
  independentCourtNeed : Option IndependentCourtNeed := none
  deriving Repr

def EmergencyReview.appointmentSupported (r : EmergencyReview) : Guard := .all [r.subject.identified groundsId,
  r.reasons.sufficient r.subject]

def EmergencyReview.pendingAppointment (r : EmergencyReview) : Guard := .all [r.subject.identified notAppointedId,
  r.obstacle.find r.subject notAppointedId]

def EmergencyReview.caretakerPrevented (r : EmergencyReview) : Guard := .all [r.subject.identified preventedId,
  r.obstacle.find r.subject preventedId]

def EmergencyReview.emergencyBasis (r : EmergencyReview) : Guard := .all [r.appointmentSupported,
  .any [r.pendingAppointment,r.caretakerPrevented],
  fact measureId "Ein Aufschub würde im konkret geprüften Umfang einen Nachteil für den Betreuten verursachen" r.delayCausesDisadvantageForThisPerson]

def EmergencyReview.willConsidered (r : EmergencyReview) : Guard := .all [r.subject.identified measureId,
  r.willAssessment.map (·.qualifies r.subject) |>.getD
    (gap AdultCareJudicialOversight.wishesId "Beurteilung der dringlichen Maßnahme nach § 1821 Absätze 2 bis 4 liegt vor")]

def EmergencyReview.owed (r : EmergencyReview) : Guard := .all [r.emergencyBasis,
  fact measureId "Gerade diese Maßnahme ist zur Abwendung des drohenden Nachteils dringend erforderlich" r.thisMeasureUrgentlyRequired,
  .deny (fact measureId "Eine rechtzeitig mögliche andere Handlung beseitigt die dringende Notwendigkeit dieser gerichtlichen Maßnahme"
    r.anotherTimelySubstituteAvailable),
  r.willConsidered]

def EmergencyReview.interventionOwed (r : EmergencyReview) : Guard := .any [r.owed, .all [r.emergencyBasis,
  r.independentCourtNeed.map (·.establish r.subject) |>.getD
    (gap measureId "Der gerichtliche Handlungsbedarf kann unabhängig von der bezeichneten Einzelmaßnahme festgestellt werden")]]

def EmergencyReview.legallySupportedInThisScope (r : EmergencyReview) : Guard := r.owed

def EmergencyReview.taken (r : EmergencyReview) : Guard := .all [r.legallySupportedInThisScope,
  r.judicialAct.check measureId "Gericht hat die genau erfasste einstweilige Maßnahme getroffen" fun e => .all [
    (verifiedEvent e).forSubject r.subject.caseRef r.subject.court r.subject.measure measureId
      "Die gerichtliche Vornahme dieser Maßnahme ist dokumentiert" r.subject.caseRef.asOf,
    match verifiedAt e with
    | some t => .check "Der Eilbefund betrifft genau den Zeitpunkt der gerichtlichen Maßnahme" (t == r.subject.caseRef.asOf)
    | none => gap measureId "Zeitpunkt und rechtliche Zuordnung der Maßnahme sind festgestellt"]]

def EmergencyReview.findings (r : EmergencyReview) : List (Branch String) :=
  let emit := report "adult-care-urgent-intervention" r.subject.measure
  let emergency := report "adult-care-urgent-intervention" (r.subject.caseRef.person ++ " · " ++ r.subject.area.description)
  [emit "grounds-for-appointment" [groundsId] "Der Befund trägt die Annahme der Bestellungsgründe im bezeichneten Eilfall." r.appointmentSupported none,
   emit "appointment-unavailable" [notAppointedId] "Ein zuständiger Betreuer konnte vor der dringend nötigen Maßnahme noch nicht bestellt werden." r.pendingAppointment none,
   emit "existing-caretaker-prevented" [preventedId] "Der für diese Angelegenheit bestellte Betreuer ist bei der erforderlichen Handlung verhindert." r.caretakerPrevented none,
   emergency "emergency-intervention-owed" [measureId] "Im bezeichneten Eilfall muss das Gericht mit einer rechtlich zulässigen Maßnahme tätig werden." r.interventionOwed none,
   emit "emergency-measure-owed" [measureId,AdultCareJudicialOversight.wishesId] "Die konkret bezeichnete Maßnahme ist nach Prüfung der berücksichtigten Wünsche und ihrer gesetzlichen Grenzen dringend erforderlich und vom Gericht zu treffen." r.owed none,
   emit "measure-compatible-with-will-standard" [AdultCareJudicialOversight.wishesId] "Die gerichtliche Prüfung der Wünsche und ihrer gesetzlichen Grenzen ist für die konkrete Maßnahme belegt." r.willConsidered none,
   emit "necessary-emergency-measure-taken" [measureId] "Das Gericht hat die im bezeichneten Umfang dringend erforderliche Maßnahme zum geprüften Zeitpunkt getroffen." r.taken (r.judicialAct.data?.bind verifiedAt)]

namespace Examples

private def ctx : CaseRef := ⟨"AG See XVII 712","Ina Vogel",90⟩
private def court := "Betreuungsgericht See"
private def keeper := "Livia Falke"
private def area : Area := .ordinary "Sicherung verwalteter Vermögenspositionen"
private def e (ref actor recipient subject : String) (t : Tick) : CaseEvent :=
  ⟨ctx.docket,ctx.person,ref,actor,recipient,subject,Event.known t,.yes⟩
private def subject : EmergencySubject := ⟨ctx,court,area,"Eilsicherung E32",.yes⟩
private def reasons : UrgentIndications := ⟨ctx,area,subject.measure,.yes,.yes,.yes,.yes,.yes⟩
private def unavailable : UnavailableAppointment := ⟨ctx,area,subject.measure,.yes,.yes⟩
private def will := EmergencyWillAssessment.mk ctx subject.measure .yes .yes
private def early : EmergencyReview := ⟨subject,.urgentIndications reasons,.unavailable unavailable,.yes,.yes,.no,some will,
  .documented (e "E32 rechtzeitig erlassen" court "Betreuungsakte" subject.measure ctx.asOf) .yes,none⟩
private def noUrgentReasons := {early with reasons := .urgentIndications {reasons with qualityOfUrgentEvidence := .no}}
private def anotherOption : EmergencyReview := {early with anotherTimelySubstituteAvailable := .yes}
private def appointPossible : EmergencyReview := {early with obstacle := .unavailable {unavailable with couldNotAppointInTime := .no}}
private def delayNotPrejudicial : EmergencyReview := {early with delayCausesDisadvantageForThisPerson := .no}
private def noWillProof : EmergencyReview := {early with willAssessment := none}
private def unlawfullyChosen : EmergencyReview := {early with
  willAssessment := some {will with applicableWishOrPresumedWillTakenIntoAccount := .no,scopedLegalLimitsApplied := .no},
  independentCourtNeed := some ⟨ctx,court,area,.yes,.no⟩}
private def earlierAct : EmergencyReview := {early with
  judicialAct := .documented (e "E32 ältere Akte" court "Betreuungsakte" subject.measure 85) .yes}
private def office : Scope.Facts :=
  let o : CourtOrder := {
    context := ctx,court,holder := keeper,reference := "Bestellung B12",
    issued := e "Erlass B12" court "Akte" "Bestellung B12" 9,appointsThisHolderInThisCase := .yes,
    notice := .ordinary (e "Bekanntgabe B12" court keeper "Bestellung B12" 11) }
  {order := o,assignments := [⟨area,.yes,.no⟩],completeAssignmentList := .yes,
    effectBasis := .ordinary ⟨{ctx with asOf := 9},court,o.reference,o.issued.eventId,some 62,.yes⟩,
    stillOperativeInThisCase := .yes}
private def blocked : PreventedCaretaker := ⟨⟨office,area,subject.measure,"",.yes⟩,"Akute Nichterreichbarkeit",.yes⟩
private def existing : EmergencyReview := {early with obstacle := .prevented blocked}
private def foreign : EmergencyReview := {early with obstacle := .prevented {blocked with
  assignedMatter := {blocked.assignedMatter with question := "Andere Sicherungsmaßnahme"}}}
private def officeCapable : EmergencyReview := {early with obstacle := .prevented {blocked with preventedFromThisAct := .no}}

private def yes (g : Guard) : Prop := g.established = true
private def no (g : Guard) : Prop := g.established false = true
private def openBy (g : Guard) : Prop := g.established = false ∧ g.established false = false
private instance (g : Guard) : Decidable (yes g) := inferInstanceAs (Decidable (g.established = true))
private instance (g : Guard) : Decidable (no g) := inferInstanceAs (Decidable (g.established false = true))
private instance (g : Guard) : Decidable (openBy g) := inferInstanceAs (Decidable (g.established = false ∧ g.established false = false))

theorem urgency_requires_both_appointment_reason_and_one_concrete_obstacle :
  yes early.appointmentSupported ∧ yes early.pendingAppointment ∧ no early.caretakerPrevented ∧
  yes existing.caretakerPrevented ∧ no existing.pendingAppointment ∧ yes existing.owed ∧
  no noUrgentReasons.owed ∧ no appointPossible.owed ∧ no officeCapable.owed ∧ openBy foreign.owed := by decide

theorem necessary_court_measure_remains_distinct_from_will_assessment_and_actual_taken_measure :
  yes early.owed ∧ yes early.interventionOwed ∧ yes early.taken ∧ no anotherOption.owed ∧
  no delayNotPrejudicial.owed ∧ openBy noWillProof.owed ∧ openBy noWillProof.interventionOwed ∧ openBy noWillProof.taken ∧
  yes unlawfullyChosen.interventionOwed ∧ no unlawfullyChosen.owed ∧ no unlawfullyChosen.taken ∧
  yes earlierAct.owed ∧ no earlierAct.taken := by decide

private def row (id text : String) (r : EmergencyReview) : PackageCase :=
  ⟨"BETREUUNGSEILE-" ++ id,text,r.findings,some ctx.asOf,[],[]⟩

def cases : List PackageCase := [
  row "NO-CAREGIVER-YET" "Die Bestellung kann vor Eintritt des drohenden Nachteils nicht erfolgen. Das Gericht hat die beurteilte Eilmaßnahme nach Berücksichtigung der Wünsche getroffen." early,
  row "EXISTING-CAREGIVER-PREVENTED" "Der zuständige Betreuer ist bei dem konkreten notwendigen Schritt akut verhindert." existing,
  row "APPOINTMENT-STILL-POSSIBLE" "Ein geeigneter Betreuer kann im Fall noch rechtzeitig bestellt werden." appointPossible,
  row "CAREGIVER-CAN-ACT" "Der zuständige Betreuer kann die konkrete Handlung rechtzeitig vornehmen." officeCapable,
  row "OTHER-MATTER-ONLY" "Der festgestellte Verhinderungsgrund betrifft eine andere Angelegenheit." foreign,
  row "INSUFFICIENT-URGENT-REASONS" "Die gesetzlich erforderliche Schwelle dringender Gründe für eine Betreuerbestellung ist ausdrücklich verneint." noUrgentReasons,
  row "OTHER-TIMELY-MEASURE" "Eine rechtzeitig mögliche andere Maßnahme beseitigt den drohenden Nachteil im selben Umfang." anotherOption,
  row "DELAY-CAUSES-NO-DISADVANTAGE" "Die rechtliche Fallbeurteilung ergibt, dass Zuwarten keinen Nachteil auslöst." delayNotPrejudicial,
  row "WISHES-ASSESSMENT-OPEN" "Der Eilanlass ist bestätigt. Eine Würdigung der Wünsche für die konkrete Maßnahme ist offen." noWillProof,
  row "LAWFUL-INTERVENTION-REQUIRED-DESPITE-IMPROPER-CHOICE" "Ein rechtmäßiges gerichtliches Einschreiten ist weiterhin dringend erforderlich. Die bezeichnete Einzelmaßnahme missachtet die gebotene Berücksichtigung der Wünsche." unlawfullyChosen,
  row "MEASURE-RECORDED-AT-ANOTHER-TIME" "Das Gericht ist zur Eilmaßnahme verpflichtet. Der einzige Handlungsauszug weist die Maßnahme an einem anderen Zeitpunkt aus." earlierAct]

end Examples

def package : Package := ⟨"adult-care-urgent-intervention", "Einstweilige Maßnahmen des Betreuungsgerichts nach § 1867 BGB", Examples.cases⟩

end GermanLegalLean.BGB.AdultCareUrgentIntervention
