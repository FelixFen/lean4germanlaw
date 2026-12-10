import GermanLegalLean.Statutes.BGB.ServiceContracts
import GermanLegalLean.Statutes.BGB.Deadlines

namespace GermanLegalLean.BGB.ServiceIllnessCare

open AvoidanceGrounds (Moment Observation)
open ServiceContracts (ServiceRef ServiceAgreement)

abbrev careSource := "bgb.617.1.1.required-board-and-medical-care-up-to-six-weeks"
abbrev hospitalSource := "bgb.617.1.2.care-by-admission-to-medical-institution"
abbrev creditSource := "bgb.617.1.3.cost-credit-against-remuneration-owed-during-illness"
abbrev illnessDismissalSource := "bgb.617.1.4.disregard-qualifying-dismissal-for-this-illness"
abbrev coverageSource := "bgb.617.2.1.no-duty-if-insurance-or-public-care-provides-both"

def fact (src label : String) (e : Evidence) : Guard := .fact label e [src]

def gap (src label : String) : Guard := fact src label .unknown

def earlier (a b : Moment) : Bool := a.noLaterThan b && !b.noLaterThan a

def sameMoment (a b : Moment) : Bool := a.noLaterThan b && b.noLaterThan a

def compareDates (a b : Observation) (relation : Moment → Moment → Bool) (src label : String) : Guard :=
  match a,b with
  | .occurred x,.occurred y => .check label (relation x y)
  | .disputed,_ | _,.disputed => fact src label .disputed
  | .absent,_ | _,.absent => fact src label .no
  | _,_ => gap src label

def checkedEvent (a : ServiceAgreement) (event : Observation) (src label : String) : Guard := .all [
  event.seen a.asOf label [src],
  compareDates a.concluded event Moment.noLaterThan src "Vorgang betrifft den bezeichneten Dienstvertrag seit Abschluss"]

structure HouseholdReview where
  ref : ServiceRef
  atTime : Observation
  admittedToHouseholdOfRecipient : Evidence := .unknown
  deriving Repr

def HouseholdReview.applies (h : HouseholdReview) (a : ServiceAgreement) (whenAt : Observation) (src : String) : Guard :=
  a.inCase h.ref src (.all [
    compareDates h.atTime whenAt sameMoment src "Haushaltsbefund betrifft denselben rechtlich maßgeblichen Zeitpunkt",
    fact src "Die dienstverpflichtete Person ist in die häusliche Gemeinschaft des Dienstberechtigten aufgenommen"
      h.admittedToHouseholdOfRecipient])

inductive ActivityExtent where
  | all | principal | secondary | unknown | disputed
  deriving Repr

def ActivityExtent.qualifies : ActivityExtent → Guard
  | .all | .principal => .top
  | .secondary => fact careSource "Der Dienst beansprucht die Erwerbstätigkeit vollständig oder hauptsächlich" .no
  | .unknown => gap careSource "Umfang der Inanspruchnahme der Erwerbstätigkeit durch dieses Dienstverhältnis"
  | .disputed => fact careSource "Umfang der Inanspruchnahme der Erwerbstätigkeit ist streitig" .disputed

inductive SixWeekBasis where
  | startsAtDayBeginning (legallyApplicable : Evidence)
  | illnessAsTriggeringEvent (legallyApplicable : Evidence)
  | unknown | disputed
  deriving Repr

def SixWeekBasis.openAt (b : SixWeekBasis) (onset : Observation) (atTime : Moment) : Guard :=
  let bounded := fun basis =>
    match onset.when? with
    | some start =>
      match (Deadlines.evaluate .statute (.period start.day basis (.weeks 6) .other)).firstAfter? with
      | some boundary => .check s!"Der geprüfte Tag liegt vor dem ersten Tag nach Ablauf von sechs Wochen am {Deadlines.dateText boundary}"
          ((compare atTime.day boundary).isLT)
      | none => gap careSource "Die kalendarisch bestimmte Grenze der Sechswochenfrist ist bekannt"
    | none => gap careSource "Der maßgebliche Beginn der konkreten Erkrankung ist bestimmt"
  match b with
  | .startsAtDayBeginning explained => .all [
    fact careSource "Der Beginn eines Tages ist für die Berechnung der sechs Wochen rechtlich maßgeblich" explained,
    (match onset.when? with
     | some start => .check "Der als Fristbeginn bezeichnete Zeitpunkt ist Tagesbeginn" (start.second == 0)
     | none => gap careSource "Maßgeblicher Tagesbeginn für die Fristberechnung"),
    bounded .dayStart]
  | .illnessAsTriggeringEvent explained => .all [
    fact careSource "Das Erkrankungsereignis ist der rechtlich maßgebliche Auslöser der Frist" explained,
    bounded .event]
  | .unknown => gap careSource "Rechtliche kalendarische Berechnungsbasis der sechs Wochen"
  | .disputed => fact careSource "Rechtliche kalendarische Berechnungsbasis ist streitig" .disputed

structure IllnessKey where
  ref : ServiceRef
  episode : String
  deriving Repr, BEq

structure DismissalReview where
  key : IllnessKey
  byPerson : String
  toPerson : String
  notice : Observation
  effectiveEnd : Moment
  validNoticeUnder626 : Evidence := .unknown
  becauseOfThisIllness : Evidence := .unknown
  deriving Repr

def DismissalReview.excludesEnd (n : DismissalReview) (a : ServiceAgreement) (key : IllnessKey)
    (onset : Observation) (endAt : Moment) : Guard :=
  if n.key != key || !sameMoment n.effectiveEnd endAt then
    gap illnessDismissalSource "Kündigungsbefund betrifft genau diese Erkrankung und das konkrete Ende dieses Dienstvertrags"
  else a.inCase key.ref illnessDismissalSource (.all [
    .check "Dienstberechtigter kündigt gegenüber der dienstverpflichteten Person"
      (n.byPerson == a.ref.recipient && n.toPerson == a.ref.provider),
    checkedEvent a n.notice illnessDismissalSource "Konkret zugegangene Kündigungserklärung",
    compareDates onset n.notice Moment.noLaterThan illnessDismissalSource "Kündigung bezieht sich auf die eingetretene Erkrankung",
    compareDates n.notice (.occurred endAt) Moment.noLaterThan illnessDismissalSource "Kündigung führte zu dem bezeichneten rechtlichen Ende",
    fact illnessDismissalSource "Gerade diese Kündigung ist nach § 626 wirksam" n.validNoticeUnder626,
    fact illnessDismissalSource "Der Dienstberechtigte kündigte wegen gerade dieser Erkrankung" n.becauseOfThisIllness])

inductive OtherEnd where
  | noOtherBeforeAssessment (afterExaminingOtherGrounds : Evidence)
  | at (time : Moment) (effectiveIndependentlyOfTheNotice : Evidence)
  | unknown | disputed
  deriving Repr

def OtherEnd.permits (e : OtherEnd) (atTime : Moment) : Guard :=
  match e with
  | .noOtherBeforeAssessment checked =>
    fact illnessDismissalSource "Ein weiteres wirksames Dienstende beim geprüften Zeitpunkt ist ausgeschlossen" checked
  | .at t verified => .all [fact illnessDismissalSource "Weiteres rechtlich bestimmtes Ende wirkt unabhängig von dieser Kündigung" verified,
      .check "Der geprüfte Zeitpunkt liegt vor dem weiteren wirksamen Ende" (earlier atTime t)]
  | .unknown => gap illnessDismissalSource "Ein anderes wirksames Ende nach Außerachtlassung der Kündigung ist geprüft"
  | .disputed => fact illnessDismissalSource "Ein anderes wirksames Ende ist streitig" .disputed

inductive EndReason where
  | otherEffectiveEnd | dismissal626 (notice : DismissalReview) (otherEnd : OtherEnd)
  | unknown | disputed
  deriving Repr

inductive ServiceEnd where
  | ongoing (atRelevantTime : Evidence)
  | ended (firstTimeAfterService : Moment) (sameServiceAndLegalEnd : Evidence) (cause : EndReason)
  | unknown | disputed
  deriving Repr

def ServiceEnd.illnessException (e : ServiceEnd) (a : ServiceAgreement) (key : IllnessKey)
    (onset : Observation) : Guard :=
  match e with
  | .ended endAt proved (.dismissal626 notice _) => .all [
      fact illnessDismissalSource "Das bezeichnete rechtliche Ende betrifft dieses Dienstverhältnis" proved,
      notice.excludesEnd a key onset endAt]
  | .ended _ _ .disputed | .disputed => fact illnessDismissalSource "Rechtlicher Beendigungsgrund ist streitig" .disputed
  | .ended _ _ .unknown | .unknown => gap illnessDismissalSource "Rechtlicher Beendigungsgrund für die Fortwirkung der Krankenfürsorge"
  | _ => .bottom

def ServiceEnd.permits (e : ServiceEnd) (a : ServiceAgreement) (key : IllnessKey)
    (onset : Observation) (time : Moment) : Guard :=
  match e with
  | .ongoing confirmed => fact careSource "Das Dienstverhältnis läuft beim geprüften Zeitpunkt rechtlich fort" confirmed
  | .ended t verified reason => .all [
    fact careSource "Das bezeichnete rechtliche Ende betrifft dieses Dienstverhältnis" verified,
    compareDates onset (.occurred t) earlier careSource "Die Erkrankung trat während laufenden Dienstverhältnisses ein",
    if earlier time t then .top
    else match reason with
    | .dismissal626 _ other => .all [e.illnessException a key onset,other.permits time]
    | .otherEffectiveEnd => fact careSource "Das Dienstverhältnis dauert zum geprüften Zeitpunkt fort" .no
    | .unknown => gap illnessDismissalSource "Gesetzliche Ausnahme für eine Kündigung gerade wegen der Erkrankung"
    | .disputed => fact illnessDismissalSource "Grund für das rechtliche Dienstende ist streitig" .disputed]
  | .unknown => gap careSource "Rechtlich einschlägiges Dienstende für diese Erkrankung"
  | .disputed => fact careSource "Rechtlich einschlägiges Dienstende ist streitig" .disputed

inductive CoverageRoute where
  | insurance | publicMedicalCare | jointlyAssessed
  deriving Repr

inductive CareCoverage where
  | documented (key : IllnessKey) (atTime : Moment) (route : CoverageRoute) (provider : String)
      (boardCovered : Evidence) (treatmentCovered : Evidence)
  | completeReview (key : IllnessKey) (atTime : Moment) (boardSecured : Evidence) (treatmentSecured : Evidence)
      (allInsuranceAndPublicCareExamined : Evidence)
  | absentAfterExamination (key : IllnessKey) (atTime : Moment) (comprehensiveReview : Evidence)
  | unknown | disputed
  deriving Repr

def CareCoverage.excludes (c : CareCoverage) (key : IllnessKey) (wanted : Moment) : Guard :=
  let matched := fun (k : IllnessKey) (t : Moment) => k == key && sameMoment t wanted
  match c with
  | .documented k t kind name board medical =>
    if !(matched k t) then gap coverageSource "Vorsorge betrifft diese Erkrankung und den geprüften Tag"
    else if name.isEmpty then gap coverageSource "Der konkrete Träger der dokumentierten Vorsorge ist bestimmt"
    else
      let label := match kind with
        | .insurance => "Versicherung"
        | .publicMedicalCare => "Einrichtung der öffentlichen Krankenpflege"
        | .jointlyAssessed => "Rechtlich zusammen beurteilte Versicherungs- und öffentliche Krankenpflegeleistungen"
      if board == .yes && medical == .yes then .all [
        fact coverageSource (label ++ " umfasst die erforderliche Verpflegung") board,
        fact coverageSource (label ++ " umfasst die erforderliche ärztliche Behandlung") medical]
      else if board == .disputed || medical == .disputed then
        fact coverageSource "Deckung durch die dokumentierte Vorsorge ist streitig" .disputed
      else gap coverageSource "Bei lückenhafter dokumentierter Einzelvorsorge ist die Versicherungs- und öffentliche Krankenpflege für beide Leistungen vollständig zu prüfen"
  | .completeReview k t board medical complete =>
    if !(matched k t) then gap coverageSource "Gesamte Vorsorgeprüfung betrifft genau diese Erkrankung und den geprüften Tag"
    else match complete with
    | .yes => .all [
      fact coverageSource "Versicherungen und öffentliche Krankenpflege sind für beide Leistungen vollständig geprüft" complete,
      fact coverageSource "Die umfassend geprüfte Vorsorge umfasst die erforderliche Verpflegung" board,
      fact coverageSource "Die umfassend geprüfte Vorsorge umfasst die erforderliche ärztliche Behandlung" medical]
    | .disputed => fact coverageSource "Vollständigkeit der Vorsorgeprüfung ist streitig" .disputed
    | _ => gap coverageSource "Vollständige Prüfung möglicher Versicherungsleistungen und öffentlicher Krankenpflege"
  | .absentAfterExamination k t .yes =>
    if matched k t then fact coverageSource "Eine beide Leistungen umfassende Vorsorge besteht" .no
    else gap coverageSource "Geprüfte Vorsorgelage betrifft dieselbe Erkrankung und denselben Zeitpunkt"
  | .absentAfterExamination k t .disputed =>
    if matched k t then fact coverageSource "Einschlägige Vorsorge ist streitig" .disputed
    else gap coverageSource "Geprüfte Vorsorgelage betrifft dieselbe Erkrankung und denselben Zeitpunkt"
  | .unknown | .absentAfterExamination .. => gap coverageSource "Versicherungs- und öffentliche Krankenpflege für beide Leistungen"
  | .disputed => fact coverageSource "Einschlägige Vorsorge ist streitig" .disputed

structure IllnessCare where
  agreement : ServiceAgreement
  illness : IllnessKey
  beganService : Observation
  onset : Observation
  needAt : Moment
  household : HouseholdReview
  permanentService : Evidence := .unknown
  extent : ActivityExtent := .unknown
  intendedCause : Evidence := .unknown
  causeByGrossNegligence : Evidence := .unknown
  boardNeeded : Evidence := .unknown
  medicalCareNeeded : Evidence := .unknown
  window : SixWeekBasis := .unknown
  serviceEnd : ServiceEnd := .unknown
  coverage : CareCoverage := .unknown
  deriving Repr

def IllnessCare.base (c : IllnessCare) : Guard :=
  let a := c.agreement
  .all [a.inCase c.illness.ref careSource (.check "Erkrankung ist konkret bezeichnet" !c.illness.episode.isEmpty),
    checkedEvent a c.beganService careSource "Dienstverhältnis hat begonnen",
    checkedEvent a c.onset careSource "Diese Erkrankung ist eingetreten",
    compareDates c.beganService c.onset Moment.noLaterThan careSource "Erkrankung trat seit Dienstbeginn ein",
    compareDates c.onset (.occurred c.needAt) Moment.noLaterThan careSource "Der konkrete Fürsorgebedarf liegt seit Erkrankung vor",
    .check "Geprüfter Bedarf liegt bis zum Bewertungszeitpunkt vor" (c.needAt.noLaterThan a.asOf),
    c.household.applies a c.onset careSource,
    fact careSource "Das bezeichnete Dienstverhältnis ist ein dauerndes Dienstverhältnis" c.permanentService,c.extent.qualifies,
    .deny (.any [fact careSource "Die dienstverpflichtete Person hat diese Erkrankung vorsätzlich herbeigeführt" c.intendedCause,
      fact careSource "Die dienstverpflichtete Person hat diese Erkrankung grob fahrlässig herbeigeführt" c.causeByGrossNegligence]),
    c.window.openAt c.onset c.needAt,c.serviceEnd.permits a c.illness c.onset c.needAt]

def IllnessCare.owed (c : IllnessCare) (forBoard : Bool) : Guard := .all [c.base,
  .deny (c.coverage.excludes c.illness c.needAt),
  if forBoard then fact careSource "Verpflegung ist für den konkreten Krankheitsbedarf erforderlich" c.boardNeeded
  else fact careSource "Ärztliche Behandlung ist für den konkreten Krankheitsbedarf erforderlich" c.medicalCareNeeded]

structure HospitalAdmission where
  key : IllnessKey
  patient : String
  location : String
  admitting : Observation
  legallyMedicalInstitution : Evidence := .unknown
  suppliesNecessaryBoardAndTreatment : Evidence := .unknown
  deriving Repr

def HospitalAdmission.provides (h : HospitalAdmission) (c : IllnessCare) : Guard :=
  if h.key != c.illness then gap hospitalSource "Aufnahme betrifft genau diese Erkrankung"
  else .all [.any [c.owed true,c.owed false],
    .check "Krankenanstalt und aufgenommene dienstverpflichtete Person sind bezeichnet"
      (!h.location.isEmpty && h.patient == c.agreement.ref.provider),
    h.admitting.seen c.agreement.asOf "Tatsächliche Aufnahme in der bezeichneten Einrichtung" [hospitalSource],
    compareDates c.onset h.admitting Moment.noLaterThan hospitalSource "Aufnahme gehört zeitlich zur konkret geprüften Erkrankung",
    compareDates h.admitting (.occurred c.needAt) Moment.noLaterThan hospitalSource "Aufnahme ist am geprüften Fürsorgetag erfolgt",
    fact hospitalSource "Die Einrichtung ist rechtlich als Krankenanstalt eingeordnet" h.legallyMedicalInstitution,
    fact hospitalSource "Aufnahme deckt die für den geprüften Zeitpunkt erforderliche Verpflegung und Behandlung"
      h.suppliesNecessaryBoardAndTreatment]

structure CareCostCredit where
  illness : IllnessKey
  payer : String
  billId : String
  endOfCostPeriod : Moment
  incurredCents : Nat
  remunerationDueCents : Nat
  careCostForTheAssessedIllnessPeriod : Evidence := .unknown
  remunerationLegallyOwedForTheSameIllnessPeriod : Evidence := .unknown
  deriving Repr

def CareCostCredit.amount (p : CareCostCredit) : Nat := min p.incurredCents p.remunerationDueCents

def CareCostCredit.permitted (p : CareCostCredit) (c : IllnessCare) : Guard :=
  if p.illness != c.illness || !sameMoment p.endOfCostPeriod c.needAt then
    gap creditSource "Kosten und Vergütung sind genau diesem Dienstvertrag, dieser Erkrankung und dem geprüften Zeitabschnitt zuzuordnen"
  else .all [.any [c.owed true,c.owed false],
    .check "Beleg über Kosten des Dienstberechtigten ist identifiziert" (!p.billId.isEmpty && p.payer == c.agreement.ref.recipient),
    fact creditSource "Kosten der geschuldeten Krankenfürsorge sind für genau diesen Krankheitszeitraum angefallen"
      p.careCostForTheAssessedIllnessPeriod,
    fact creditSource "Vergütung ist für denselben Krankheitszeitraum rechtlich geschuldet" p.remunerationLegallyOwedForTheSameIllnessPeriod,
    .check "Anrechenbarer Betrag ist auf Kosten und geschuldete Vergütung begrenzt" (p.amount > 0)]

def illnessFindings (c : IllnessCare) (h : HospitalAdmission) (p : CareCostCredit) : List (Branch String) :=
  let subject := c.agreement.ref.subject ++ " · " ++ c.illness.episode
  let emit := fun id label refs guard => Branch.mk ("service-illness-" ++ id) refs subject label guard
    (if guard.established then c.needAt.tick? else none)
  let credit := p.permitted c
  [emit "board-owed" "Der Dienstberechtigte schuldet die erforderliche Verpflegung für den geprüften Tag." [careSource] (c.owed true),
   emit "medical-treatment-owed" "Der Dienstberechtigte schuldet die erforderliche ärztliche Behandlung für den geprüften Tag." [careSource] (c.owed false),
   emit "other-coverage" "Die einschlägige Versicherung oder öffentliche Krankenpflege deckt die erforderlichen Leistungen."
     [coverageSource] (c.agreement.inCase c.illness.ref coverageSource (c.coverage.excludes c.illness c.needAt)),
   emit "dismissal-exception" "Die wirksame Kündigung des Dienstberechtigten wegen dieser Erkrankung bleibt bei der Dauer außer Betracht."
     [illnessDismissalSource] (c.serviceEnd.illnessException c.agreement c.illness c.onset),
   emit "admission" "Die Aufnahme in der Krankenanstalt erfüllt die geprüfte Krankenfürsorge." [hospitalSource] (h.provides c),
   emit "cost-credit" (if credit.established then s!"Der Dienstberechtigte kann bis zu {p.amount} Cent auf die geschuldete Vergütung anrechnen."
      else "Kosten der Krankenfürsorge sind im geprüften Umfang auf die geschuldete Vergütung anrechenbar.") [creditSource] credit]

namespace Examples

open Std.Time

def day (m : Month.Ordinal) (d : Day.Ordinal) : Moment := ⟨PlainDate.ofYearMonthDayClip 2027 m d,0⟩
def ref : ServiceRef := ⟨"Dienstvertrag D23","Nuri","Ronja","Hausbetreuung"⟩
def contract : ServiceAgreement := ⟨ref,day 3 20,.occurred (day 1 2),.yes,.yes,.yes⟩
def household : HouseholdReview := ⟨ref,.occurred (day 1 4),.yes⟩
private def key : IllnessKey := ⟨ref,"Erkrankung E9"⟩
private def c : IllnessCare := ⟨contract,key,.occurred (day 1 3),.occurred (day 1 4),day 1 20,household,
  .yes,.principal,.no,.no,.yes,.yes,.startsAtDayBeginning .yes,.ongoing .yes,
  .absentAfterExamination key (day 1 20) .yes⟩
private def reviewedAt (m : Month.Ordinal) (d : Day.Ordinal) :=
  {c with needAt := day m d, coverage := .absentAfterExamination key (day m d) .yes}
private def h : HospitalAdmission := ⟨key,ref.provider,"Klinik M",.occurred (day 1 7),.yes,.yes⟩
private def costs : CareCostCredit := ⟨key,ref.recipient,"R-15",c.needAt,40000,25000,.yes,.yes⟩
private def notice : DismissalReview := ⟨key,ref.recipient,ref.provider,.occurred (day 1 10),day 1 11,.yes,.yes⟩
private def illnessEnd := {c with serviceEnd := .ended (day 1 11) .yes (.dismissal626 notice (.noOtherBeforeAssessment .yes))}
private def otherEnd := {c with serviceEnd := .ended (day 1 11) .yes .otherEffectiveEnd}
private def insured := {c with coverage := .documented key c.needAt .insurance "Kasse" .yes .yes}
private def public := {c with coverage := .documented key c.needAt .publicMedicalCare "Öffentliche Versorgung" .yes .yes}
private def partialCoverage := {c with coverage := .documented key c.needAt .publicMedicalCare "Öffentliche Versorgung" .yes .no}
private def confirmedPartial := {c with coverage := .completeReview key c.needAt .yes .no .yes}
private def openBy (g : Guard) : Bool := !g.established && !g.established false

set_option maxHeartbeats 12500000
set_option maxRecDepth 8192

theorem care_requires_contract_household_and_no_intent_or_gross_negligence :
    (c.owed true).established = true ∧ (c.owed false).established = true ∧
    ({c with extent := .all}.owed true).established = true ∧
    ({c with extent := .secondary}.owed true).established false = true ∧
    ({c with household := {household with admittedToHouseholdOfRecipient := .no}}.owed true).established false = true ∧
    ({c with intendedCause := .yes}.owed true).established false = true ∧
    ({c with causeByGrossNegligence := .yes}.owed false).established false = true ∧
    openBy ({c with causeByGrossNegligence := .unknown}.owed true) = true := by decide

theorem six_weeks_use_calendar_basis_and_a_distinct_dismissal_ground :
    ((reviewedAt 2 14).owed true).established = true ∧
    ((reviewedAt 2 15).owed true).established false = true ∧
    ({reviewedAt 2 15 with window := .illnessAsTriggeringEvent .yes}.owed true).established = true ∧
    ({reviewedAt 2 16 with window := .illnessAsTriggeringEvent .yes}.owed true).established false = true ∧
    openBy ({reviewedAt 2 15 with window := .unknown}.owed true) = true ∧
    (illnessEnd.owed true).established = true ∧ (otherEnd.owed true).established false = true ∧
    ({c with serviceEnd := .ended (day 1 11) .yes (.dismissal626 {notice with becauseOfThisIllness := .no} (.noOtherBeforeAssessment .yes))}.owed true).established false = true ∧
    ({c with serviceEnd := .ended (day 1 11) .yes (.dismissal626 notice (.at (day 1 15) .yes))}.owed true).established false = true := by decide

theorem care_requires_no_provider_of_both_and_uses_verified_hospital_and_costs :
    (insured.owed true).established false = true ∧ (public.owed false).established false = true ∧
    openBy (partialCoverage.owed false) = true ∧
    openBy (partialCoverage.coverage.excludes key c.needAt) = true ∧
    (confirmedPartial.coverage.excludes key c.needAt).established false = true ∧
    (confirmedPartial.owed false).established = true ∧
    openBy ({c with coverage := .unknown}.owed false) = true ∧
    (h.provides c).established = true ∧
    ({h with patient := "Fremde Person"}.provides c).established false = true ∧
    (costs.permitted c).established = true ∧ costs.amount = 25000 ∧
    openBy ({costs with endOfCostPeriod := day 1 21}.permitted c) = true ∧
    ({costs with remunerationLegallyOwedForTheSameIllnessPeriod := .no}.permitted c).established false = true := by decide

private def row (id desc : String) (v : IllnessCare) (admission : HospitalAdmission := h)
    (claim : CareCostCredit := costs) : PackageCase :=
  ⟨"SI-" ++ id,desc,illnessFindings v admission claim,contract.asOf.tick?,[],[]⟩

def cases : List PackageCase := [
  row "PFLEGE-KOSTEN" "Erforderliche Verpflegung und ärztliche Behandlung sind in der Klinik erbracht. Kosten und geschuldete Vergütung desselben Zeitraums sind festgestellt." c,
  row "FEHLENDE-VERGUETUNG" "Die Kosten sind angefallen. Für den geprüften Krankheitszeitraum besteht kein Vergütungsanspruch." c h {costs with remunerationLegallyOwedForTheSameIllnessPeriod := .no},
  row "ANDERER-PATIENT" "Der Aufnahmebeleg betrifft eine andere Person als den Dienstverpflichteten." c {h with patient := "Fremde Person"},
  row "SECHS-WOCHEN-LETZTER-TAG" "Bei rechtlich bestätigtem Tagesbeginn liegt der Fürsorgebedarf am letzten kalendarischen Tag." (reviewedAt 2 14),
  row "SECHS-WOCHEN-ABGELAUFEN" "Bei derselben kalendarischen Grundlage ist die Sechswochendauer abgelaufen." (reviewedAt 2 15),
  row "KALENDERBASIS-OFFEN" "Der rechtlich maßgebliche Ausgangspunkt der Wochenberechnung ist ungeklärt." {reviewedAt 2 15 with window := .unknown},
  row "626-WEGEN-ERKRANKUNG" "Die Dienstberechtigte hat wegen genau dieser Erkrankung nach § 626 wirksam gekündigt. Ein selbständiger Beendigungsgrund ist ausgeschlossen." illnessEnd,
  row "ANDERES-DIENSTENDE" "Der Dienstvertrag ist aus einem anderen Rechtsgrund wirksam beendet." otherEnd,
  row "626-UND-ANDERES-ENDE" "Neben der krankheitsbedingten Kündigung ist ein weiteres wirksames Dienstende festgestellt."
    {c with serviceEnd := .ended (day 1 11) .yes (.dismissal626 notice (.at (day 1 15) .yes))},
  row "VERSICHERUNG" "Eine Versicherung deckt für den geprüften Tag Verpflegung und ärztliche Behandlung." insured,
  row "OEFFENTLICHE-PFLEGE" "Die öffentliche Krankenpflege sorgt für beide Leistungen." public,
  row "OEFFENTLICHE-PFLEGE-TEILWEISE" "Ein geprüfter Träger gewährt Verpflegung und übernimmt keine ärztliche Behandlung. Die Deckung durch weitere Träger bleibt offen."
    partialCoverage,
  row "GESAMTPRUEFUNG-NUR-VERPFLEGUNG" "Nach vollständiger Prüfung der Versicherungen und öffentlichen Krankenpflege ist nur die Verpflegung abgesichert."
    confirmedPartial,
  row "VERSORGUNG-OFFEN" "Die Akte lässt offen, ob beide Leistungen durch eine Versicherung oder öffentliche Krankenpflege gesichert sind." {c with coverage := .unknown},
  row "GROB-FAHRLAESSIG" "Die dienstverpflichtete Person hat diese Erkrankung nach rechtlicher Prüfung grob fahrlässig herbeigeführt." {c with causeByGrossNegligence := .yes}
]

end Examples

def package : Package := ⟨"service-illness-care","Krankenfürsorge im Dienstverhältnis nach § 617 BGB",Examples.cases⟩

end GermanLegalLean.BGB.ServiceIllnessCare
