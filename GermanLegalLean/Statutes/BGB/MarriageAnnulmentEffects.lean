import GermanLegalLean.Statutes.BGB.MarriageAnnulmentGrounds

namespace GermanLegalLean.BGB.MarriageAnnulmentEffects

open MarriageImpediments (Case Key)
open MarriageAnnulmentExclusions (Ground GroundReview)
open MarriageAnnulmentGrounds (JudicialApplication AnnulmentOrder)
open AvoidanceGrounds (Moment Observation)

abbrev limitedSource := "bgb.1318.1.1.only-specified-divorce-consequences-apply"
abbrev individualMaintenanceSource := "bgb.1318.2.1.1.maintenance-for-unaware-or-wronged-spouse"
abbrev mutualMaintenanceSource := "bgb.1318.2.1.2.maintenance-for-both-aware-spouses"
abbrev thirdMaintenanceSource := "bgb.1318.2.1.2.no-impairment-of-earlier-partners-maintenance"
abbrev childSource := "bgb.1318.2.2.maintenance-for-care-of-common-child"
abbrev propertySource := "bgb.1318.3.1.property-and-pension-subject-to-gross-unfairness"
abbrev housingSource := "bgb.1318.4.1.family-home-and-household-effects"
abbrev housingFactorsSource := "bgb.1318.4.1.special-regard-to-wedding-circumstances"
abbrev housingThirdInterestSource := "bgb.1318.4.1.special-regard-to-earlier-partner"
abbrev successionSource := "bgb.1318.5.1.spousal-inheritance-excluded-for-knowledge-of-listed-grounds"

private def fact (src label : String) (value : Evidence) : Guard := .fact label value [src]
private def gap (src label : String) : Guard := fact src label .unknown

private def emit (id subject outcome : String) (sources : List String) (test : Guard)
    (time : Option Tick := none) : Branch String :=
  ⟨id,sources,subject,outcome,test,if test.established then time else none⟩

structure FinalAnnulment where
  marriage : Case
  application : JudicialApplication
  order : AnnulmentOrder
  deriving Repr

def FinalAnnulment.effective (f : FinalAnnulment) : Guard := f.order.dissolves f.marriage f.application

def FinalAnnulment.effectiveAt (f : FinalAnnulment) : Option Tick :=
  if f.effective.established then f.order.final.time else none

inductive EffectSubject where
  | maintenance | property | pension | familyHome | householdEffects | other | unknown | disputed
  deriving Repr

def EffectSubject.listed : EffectSubject → Guard
  | .maintenance | .property | .pension | .familyHome | .householdEffects => .top
  | .other => .bottom
  | .unknown => gap limitedSource "Die beantragte Rechtsfolge ist einer Vorschrift über die Folgen der Eheaufhebung zugeordnet"
  | .disputed => fact limitedSource "Einordnung der beantragten Rechtsfolge ist streitig" .disputed

def listedEffectRule (f : FinalAnnulment) (kind : EffectSubject) : Branch String :=
  emit "annulment-divorce-rules-only-for-the-specified-effect" f.marriage.key.marriage
    "Die geprüfte Rechtsfolge fällt unter eine der in § 1318 ausdrücklich genannten Verweisungen auf Scheidungsrecht."
    [limitedSource] (.all [f.effective,kind.listed]) f.effectiveAt

structure EffectGround where
  assessment : GroundReview
  order : String
  docket : String
  concerningTheGroundOfThisOrderOrAnEstablishedCorrespondence : Evidence := .unknown
  deriving Repr

def EffectGround.bound (g : EffectGround) (f : FinalAnnulment) (src : String) : Guard :=
  if g.assessment.marriage.key == f.marriage.key && g.assessment.marriage.atTime == f.marriage.atTime &&
      g.order == f.order.order && g.docket == f.order.docket then .all [g.assessment.scope [src],
    fact src "Dieser Grund ist der rechtskräftigen Aufhebung und der konkreten Folge unmittelbar oder kraft entsprechender Anwendung zugeordnet"
      g.concerningTheGroundOfThisOrderOrAnEstablishedCorrespondence]
  else gap src "Zuordnung des Aufhebungsgrunds zu genau der Entscheidung und Ehe ist festgestellt"

structure WeddingKnowledge where
  marriage : Key
  ground : String
  person : String
  checkedAt : Tick
  knewAnnulabilityForThisGround : Evidence := .unknown
  deriving Repr

def WeddingKnowledge.concerning (k : WeddingKnowledge) (r : GroundReview) (who src : String) : Guard :=
  if k.marriage == r.marriage.key && k.ground == r.id && k.person == who &&
      k.checkedAt == r.marriage.atTime && r.marriage.key.contains who then
    fact src "Diese Person kannte bei der Eheschließung die Aufhebbarkeit aus dem bezeichneten Grund" k.knewAnnulabilityForThisGround
  else gap src "Kenntnisbefund betrifft genau die Person, den Grund und den Zeitpunkt der Eheschließung"

structure EffectRequest where
  marriage : Key
  order : String
  id : String
  person : String
  extent : String
  deriving Repr

def EffectRequest.bound (r : EffectRequest) (f : FinalAnnulment) (src : String) : Guard := .all [
  f.effective,
  .check "Konkretes Begehren, sein Umfang und der daran beteiligte Ehegatte gehören zu dieser Eheaufhebung"
    (r.marriage == f.marriage.key && r.order == f.order.order && !r.id.isEmpty &&
      f.marriage.key.contains r.person && !r.extent.isEmpty),
  fact src "Für die konkrete Rechtsfolge wird die abschließende Zuordnung des § 1318 geprüft" .yes]

structure EarlierParty where
  marriage : Key
  order : String
  ground : String
  union : String
  member : String
  third : String
  concernsTheRelevantConflictingUnion : Evidence := .unknown
  deriving Repr

def EarlierParty.bound (a : EarlierParty) (f : FinalAnnulment) (g : EffectGround) (src : String) : Guard :=
  if a.marriage == f.marriage.key && a.order == f.order.order && a.ground == g.assessment.id then .all [
    .check "Frühere Verbindung, ihr Mitglied und die dritte Person sind konkret benannt"
      (!a.union.isEmpty && a.union != f.marriage.key.marriage && f.marriage.key.contains a.member &&
        !a.third.isEmpty && !f.marriage.key.contains a.third),
    fact src "Die benannte Person gehört zur rechtlich erheblichen früheren Ehe oder Lebenspartnerschaft"
      a.concernsTheRelevantConflictingUnion]
  else gap src "Die dritte Person ist demselben Aufhebungsgrund und derselben Entscheidung zugeordnet"

structure EarlierPartyAssessment where
  earlier : EarlierParty
  request : String
  extent : String
  assessment : Evidence := .unknown
  deriving Repr

def EarlierPartyAssessment.assessed (a : EarlierPartyAssessment) (f : FinalAnnulment) (g : EffectGround)
    (r : EffectRequest) (source question : String) : Guard :=
  if a.request == r.id && a.extent == r.extent then .all [a.earlier.bound f g source,
    fact source question a.assessment]
  else gap source "Befund zur dritten Person betrifft genau das Begehren und seinen geprüften Umfang"

private def forPriorUnion (g : EffectGround) (src label : String) (gard : Guard) : Guard :=
  match g.assessment.kind with
  | .priorUnion => gard
  | .unknown => gap src label
  | .disputed => fact src label .disputed
  | _ => .top

inductive WrongdoingActor where
  | otherSpouse
  | thirdParty (person : String) (otherSpouseKnewOfThisAct : Evidence)
  | unknown | disputed
  deriving Repr

structure WrongdoingReview where
  marriage : Key
  ground : String
  personAffected : String
  act : String
  actor : WrongdoingActor
  refersToTheActualGroundForThisSpouse : Evidence := .unknown
  deriving Repr

def WrongdoingReview.forMaintenance (w : WrongdoingReview) (g : GroundReview) (r : EffectRequest) : Guard :=
  let src := individualMaintenanceSource
  if w.marriage == r.marriage && w.ground == g.id && w.personAffected == r.person then .all [
    g.concernsAffected r.person [src],
    .check "Täuschung oder Drohung ist konkret bezeichnet" !w.act.isEmpty,
    fact src "Der Vorgang betrifft die für diesen Ehegatten festgestellte Täuschung oder Drohung bei dieser Eheaufhebung"
      w.refersToTheActualGroundForThisSpouse,
    match w.actor with
    | .otherSpouse => .top
    | .thirdParty actor knowledge => .all [
      .check "Dritte Person als Täterin der Täuschung oder Drohung ist von den Ehegatten verschieden"
        (!actor.isEmpty && !r.marriage.contains actor),
      fact src "Der andere Ehegatte wusste von gerade dieser Täuschung oder Drohung"
        knowledge]
    | .unknown => gap src "Rolle des anderen Ehegatten bei Täuschung oder Drohung ist festgestellt"
    | .disputed => fact src "Rolle des anderen Ehegatten bei Täuschung oder Drohung ist streitig" .disputed]
  else gap src "Täuschung oder Drohung ist dem bezeichneten Ehegatten und Grund zugeordnet"

structure ChildCareReview where
  request : String
  marriage : Key
  claimant : String
  child : String
  commonChildOfTheseSpouses : Evidence := .unknown
  maintenanceBecauseOfThisChildsCareOrUpbringing : Evidence := .unknown
  refusalWouldBeGrosslyUnfairToChild : Evidence := .unknown
  deriving Repr

def ChildCareReview.extraApplication (d : ChildCareReview) (f : FinalAnnulment) (r : EffectRequest) : Guard := .all [
  r.bound f childSource,
  .check "Kindesbezogener Anspruch, Kind und betreuender Ehegatte sind der Eheaufhebung zugeordnet"
    (d.request == r.id && d.marriage == r.marriage && d.claimant == r.person && !d.child.isEmpty &&
      !r.marriage.contains d.child),
  fact childSource "Das bezeichnete Kind ist ein gemeinschaftliches Kind dieser Ehegatten" d.commonChildOfTheseSpouses,
  fact childSource "Der geprüfte Unterhalt betrifft Pflege oder Erziehung dieses Kindes"
    d.maintenanceBecauseOfThisChildsCareOrUpbringing,
  fact childSource "Eine Versagung wäre im Hinblick auf die Belange dieses Kindes grob unbillig"
    d.refusalWouldBeGrosslyUnfairToChild]

structure MaintenanceReview where
  request : EffectRequest
  ground : EffectGround
  claimantKnowledge : Option WeddingKnowledge := none
  otherSpouseKnowledge : Option WeddingKnowledge := none
  wrongdoing : Option WrongdoingReview := none
  competingMaintenance : Option EarlierPartyAssessment := none
  childCare : Option ChildCareReview := none
  deriving Repr

private def lackOfKnowledgeGrounds : List Ground :=
  [.minorFromSixteen,.incapacity,.priorUnion,.prohibitedKinship,.personalForm,.unconsciousOrTransientDisturbance,.unawareOfWedding]

private def bothKnowledgeGrounds : List Ground := [.priorUnion,.prohibitedKinship,.personalForm]

private def knowledge (e : Option WeddingKnowledge) (g : GroundReview) (person src : String) : Guard :=
  match e with
  | some k => k.concerning g person src
  | none => gap src "Kenntnis dieses Ehegatten bei der Eheschließung ist geprüft"

def MaintenanceReview.individual (m : MaintenanceReview) (f : FinalAnnulment) : Guard :=
  let src := individualMaintenanceSource
  let g := m.ground.assessment
  .all [m.request.bound f src,m.ground.bound f src,.any [
    .all [g.matches lackOfKnowledgeGrounds [src],.deny (knowledge m.claimantKnowledge g m.request.person src)],
    .all [g.matches [.fraud,.threat] [src],match m.wrongdoing with
      | some w => w.forMaintenance g m.request
      | none => gap src "Mitwirkung oder Kenntnis des anderen Ehegatten bei Täuschung oder Drohung ist festgestellt"]]]

def MaintenanceReview.impairment (m : MaintenanceReview) (f : FinalAnnulment) : Guard :=
  match m.competingMaintenance with
  | some a => a.assessed f m.ground m.request thirdMaintenanceSource
      "Der geprüfte Unterhaltsumfang würde einen entsprechenden Unterhaltsanspruch der dritten Person beeinträchtigen"
  | none => gap thirdMaintenanceSource "Beeinträchtigung des entsprechenden Unterhaltsanspruchs der dritten Person ist geprüft"

def MaintenanceReview.bothAware (m : MaintenanceReview) (f : FinalAnnulment) : Guard :=
  let src := mutualMaintenanceSource
  let g := m.ground.assessment
  let who := m.request.person
  let other := if who == f.marriage.key.first then f.marriage.key.second else f.marriage.key.first
  .all [m.request.bound f src,m.ground.bound f src,g.matches bothKnowledgeGrounds [src],
    knowledge m.claimantKnowledge g who src,knowledge m.otherSpouseKnowledge g other src]

def MaintenanceReview.mutual (m : MaintenanceReview) (f : FinalAnnulment) : Guard := .all [m.bothAware f,
  forPriorUnion m.ground thirdMaintenanceSource "Aufhebungsgrund für die Rücksicht auf den Unterhaltsanspruch Dritter"
    (.deny (m.impairment f))]

def MaintenanceReview.rules (m : MaintenanceReview) (f : FinalAnnulment) : List (Branch String) := [
  emit "annulment-maintenance-for-unaware-or-wronged-spouse" m.request.id
    "Die §§ 1569 bis 1586b sind zugunsten dieses Ehegatten auf den geprüften Unterhalt entsprechend anzuwenden."
    [individualMaintenanceSource] (m.individual f) f.effectiveAt,
  emit "annulment-maintenance-for-both-aware-spouses" m.request.id
    "Beide Ehegatten kannten die Aufhebbarkeit. Die Unterhaltsregeln sind auf den geprüften Umfang entsprechend anzuwenden."
    [mutualMaintenanceSource] (m.mutual f) f.effectiveAt,
  emit "annulment-no-maintenance-to-the-extent-it-impairs-the-earlier-partner" m.request.id
    "Der entsprechend geschützte Unterhaltsanspruch der dritten Person schließt diesen beantragten Umfang aus."
    [thirdMaintenanceSource] (.all [m.bothAware f,m.ground.assessment.matches [.priorUnion] [thirdMaintenanceSource],m.impairment f]) f.effectiveAt,
  emit "annulment-maintenance-for-care-of-common-child" m.request.id
    "Die Vorschriften zum Betreuungsunterhalt sind für das gemeinsame Kind wegen grober Unbilligkeit einer Versagung entsprechend anzuwenden."
    [childSource] (match m.childCare with
      | some child => child.extraApplication f m.request
      | none => gap childSource "Pflege oder Erziehung eines gemeinschaftlichen Kindes und dessen Belange sind geprüft") f.effectiveAt]

inductive PropertyMatter where
  | matrimonialProperty | pensionAdjustment
  deriving Repr

structure PropertyReview where
  request : EffectRequest
  ground : EffectGround
  matter : PropertyMatter
  grossUnfairnessInViewOfWeddingCircumstances : Evidence := .unknown
  interestsOfThird : Option EarlierPartyAssessment := none
  deriving Repr

def PropertyReview.applies (p : PropertyReview) (f : FinalAnnulment) : Guard :=
  let src := propertySource
  let wedding := fact src "Entsprechende Anwendung wäre im Hinblick auf die Umstände bei der Eheschließung grob unbillig"
    p.grossUnfairnessInViewOfWeddingCircumstances
  let third := match p.interestsOfThird with
    | some e => e.assessed f p.ground p.request src
        "Entsprechende Anwendung wäre im Hinblick auf die Belange der dritten Person grob unbillig"
    | none => gap src "Grobe Unbilligkeit im Hinblick auf die Belange der dritten Person ist geprüft"
  .all [p.request.bound f src,p.ground.bound f src,.deny wedding,
    forPriorUnion p.ground src "Aufhebungsgrund zur Bedeutung der Belange der dritten Person" (.deny third)]

def PropertyReview.rule (p : PropertyReview) (f : FinalAnnulment) : Branch String :=
  let refs := match p.matter with | .matrimonialProperty => "Die §§ 1363 bis 1390" | .pensionAdjustment => "§ 1587 und das dort bezeichnete Versorgungsausgleichsrecht"
  emit "annulment-matrimonial-property-or-pension-rules-apply" p.request.id
    s!"{refs} finden im geprüften Umfang entsprechende Anwendung."
    [propertySource] (p.applies f) f.effectiveAt

inductive HousingMatter where
  | familyHome | householdEffects
  deriving Repr

structure HousingReview where
  request : EffectRequest
  ground : EffectGround
  matter : HousingMatter
  gaveSpecialRegardToWeddingCircumstances : Evidence := .unknown
  accountedForThird : Option EarlierPartyAssessment := none
  deriving Repr

def HousingReview.weddingConsiderationOwed (h : HousingReview) (f : FinalAnnulment) : Guard :=
  h.request.bound f housingFactorsSource

def HousingReview.earlierPartysConsiderationOwed (h : HousingReview) (f : FinalAnnulment) : Guard :=
  let src := housingThirdInterestSource
  .all [h.weddingConsiderationOwed f,h.ground.bound f src,
    match h.ground.assessment.kind with
    | .priorUnion => .top
    | .unknown => gap src "Ein Verstoß gegen § 1306 ist als zugeordneter Aufhebungsgrund geprüft"
    | .disputed => fact src "Ein Verstoß gegen § 1306 ist als zugeordneter Aufhebungsgrund streitig" .disputed
    | _ => .bottom]

def HousingReview.considerationMet (h : HousingReview) (f : FinalAnnulment) : Guard :=
  let src := housingThirdInterestSource
  let third := match h.accountedForThird with
    | some a => a.assessed f h.ground h.request src "Bei der Entscheidung wurden die Belange der dritten Person besonders berücksichtigt"
    | none => gap src "Besondere Berücksichtigung der Belange der dritten Person ist festgestellt"
  .all [h.weddingConsiderationOwed f,h.ground.bound f src,
    fact housingFactorsSource "Bei der Entscheidung wurden die Umstände der Eheschließung besonders berücksichtigt" h.gaveSpecialRegardToWeddingCircumstances,
    forPriorUnion h.ground src "Aufhebungsgrund für die Prüfung der Belange der dritten Person" third]

def HousingReview.rules (h : HousingReview) (f : FinalAnnulment) : List (Branch String) :=
  let rule := match h.matter with | .familyHome => "§ 1568a" | .householdEffects => "§ 1568b"
  [emit "annulment-rules-on-the-family-home-and-household-effects-apply" h.request.id
    s!"{rule} ist für diesen Gegenstand der Eheaufhebung entsprechend anzuwenden."
    [housingSource] (h.request.bound f housingSource) f.effectiveAt,
   emit "annulment-housing-decision-gave-special-regard-to-the-relevant-factors" h.request.id
    "Bei der Entscheidung wurden die Umstände der Eheschließung und die im konkreten Fall erheblichen Belange besonders berücksichtigt."
    [housingFactorsSource,housingThirdInterestSource] (h.considerationMet f) f.effectiveAt,
   emit "annulment-housing-decision-owes-special-regard-to-wedding-circumstances" h.request.id
    "Bei der Entscheidung über die Ehewohnung oder Haushaltsgegenstände sind die Umstände der Eheschließung besonders zu berücksichtigen."
    [housingFactorsSource] (h.weddingConsiderationOwed f) f.effectiveAt,
   emit "annulment-housing-decision-owes-special-regard-to-earlier-party" h.request.id
    "Wegen des einschlägigen Verstoßes gegen § 1306 sind dabei die Belange der betroffenen dritten Person besonders zu berücksichtigen."
    [housingThirdInterestSource] (h.earlierPartysConsiderationOwed f) f.effectiveAt]

structure SuccessionReview where
  ground : GroundReview
  estate : String
  deceased : String
  survivor : String
  death : Observation
  asOf : Moment
  weddingKnowledge : WeddingKnowledge
  marriageStillExistedWhenSuccessionOpened : Evidence := .unknown
  groundRelevantForThisInheritance : Evidence := .unknown
  deriving Repr

def SuccessionReview.exclusion (s : SuccessionReview) : Guard :=
  let src := successionSource
  let r := s.ground
  let k := r.marriage.key
  .all [r.initiallyMet [.incapacity,.priorUnion,.prohibitedKinship,.personalForm,.unconsciousOrTransientDisturbance] [src],
    .check "Erblasser und überlebender Ehegatte sind dieselben beiden Personen dieser Eheschließung"
      (!s.estate.isEmpty && s.deceased != s.survivor && k.contains s.deceased && k.contains s.survivor),
    s.death.seen s.asOf "Der bezeichnete Erbfall ist eingetreten" [src],
    (match s.death.when?.bind Moment.tick? with
    | some t => if t == r.marriage.atTime then
        gap src "Zeitliche Reihenfolge von Eheschließung und Erbfall bei gleicher Zeitmarke ist festgestellt"
      else .check "Erbfall ist der Ehe zeitlich nachgeordnet" (r.marriage.atTime < t)
    | none => gap src "Erbfallzeitpunkt ist der Eheschließung zugeordnet"),
    fact src "Die Ehe bestand in diesem konkreten Erbfall bis zum Tod" s.marriageStillExistedWhenSuccessionOpened,
    fact src "Der geprüfte Aufhebungsgrund ist für den gesetzlichen Ausschluss in diesem Erbfall rechtlich erheblich"
      s.groundRelevantForThisInheritance,
    s.weddingKnowledge.concerning r s.survivor src]

def SuccessionReview.rule (s : SuccessionReview) : Branch String :=
  emit "annulment-no-statutory-spousal-inheritance-on-known-qualifying-ground" s.estate
    s!"§ 1931 findet zugunsten von {s.survivor} wegen der Kenntnis des gesetzlichen Aufhebungsgrunds keine Anwendung."
    [successionSource] s.exclusion (s.death.when?.bind Moment.tick?)

namespace Examples

open Std.Time
open KinshipAndParentage (Event)

private def day (month : Month.Ordinal) (d : Day.Ordinal) : Moment := ⟨PlainDate.ofYearMonthDayClip 2028 month d,0⟩
private def tick (month : Month.Ordinal) (d : Day.Ordinal) : Tick := (day month d).tick?.getD 0
private def key : Key := ⟨"Ehe E82","Kira","Cem"⟩
private def c : Case := ⟨key,tick 3 7,tick 11 26,.yes,.yes⟩
private def application : JudicialApplication :=
  ⟨key,"Verfahren K26","Familiengericht Süd","Antrag K2",key.first,Event.known (tick 6 14),.yes⟩
private def order : AnnulmentOrder :=
  ⟨key,application.docket,application.court,application.id,"Beschluss X11",.annulsMarriage,
    Event.known (tick 7 13),Event.known (tick 8 9),.yes,.yes⟩
private def operative : FinalAnnulment := ⟨c,application,order⟩
private def assessed (kind : Ground) : GroundReview := ⟨c,"Grund B9",kind,key.first,.yes,.yes⟩
private def reason (kind : Ground) : EffectGround := ⟨assessed kind,order.order,order.docket,.yes⟩
private def request : EffectRequest := ⟨key,order.order,"Begehren U19",key.first,"Teilbetrag für März"⟩
private def knows (who : String) (e : Evidence) : WeddingKnowledge := ⟨key,(reason .priorUnion).assessment.id,who,c.atTime,e⟩
private def earlier : EarlierParty := ⟨key,order.order,(reason .priorUnion).assessment.id,"Ehe Z21",key.second,"Aylin",.yes⟩
private def earlierReview (e : Evidence) : EarlierPartyAssessment := ⟨earlier,request.id,request.extent,e⟩
private def childCare : ChildCareReview := ⟨request.id,key,request.person,"Linus",.yes,.yes,.yes⟩
private def fraud : WrongdoingReview :=
  ⟨key,(reason .fraud).assessment.id,key.first,"Täuschung F14",.thirdParty "Fremde Person" .yes,.yes⟩

private def unaware : MaintenanceReview := {request,ground := reason .priorUnion,claimantKnowledge := some (knows key.first .no)}
private def aware : MaintenanceReview := {
  unaware with
  claimantKnowledge := some (knows key.first .yes)
  otherSpouseKnowledge := some (knows key.second .yes)
  competingMaintenance := some (earlierReview .no) }
private def property : PropertyReview := ⟨request,reason .priorUnion,.pensionAdjustment,.no,some (earlierReview .no)⟩
private def housing : HousingReview := ⟨request,reason .priorUnion,.familyHome,.yes,some (earlierReview .yes)⟩
private def succession : SuccessionReview :=
  ⟨assessed .incapacity,"Nachlass N1",key.second,key.first,.occurred (day 7 10),day 7 16,knows key.first .yes,.yes,.yes⟩

private def openFinding (g : Guard) : Bool := !g.established && !g.established false

set_option maxHeartbeats 4500000
set_option maxRecDepth 7500

theorem only_the_listed_divorce_rules_are_referred_to_by_a_final_annulment :
    (listedEffectRule operative .property).guard.established &&
    (listedEffectRule operative .householdEffects).guard.established &&
    (listedEffectRule operative .other).guard.established false &&
    (listedEffectRule {operative with order.direction := .divorce} .maintenance).guard.established false &&
    openFinding (listedEffectRule {operative with order.finalityOfThisExactOrder := .unknown} .pension).guard := by decide

theorem unaware_or_wronged_spouse_requires_the_relevant_knowledge_or_the_exact_wrongdoing :
    let wronged := {unaware with ground := reason .fraud,wrongdoing := some fraud,claimantKnowledge := none}
    (unaware.individual operative).established &&
    openFinding ({unaware with claimantKnowledge := some {knows key.first .no with checkedAt := c.atTime + 1}}.individual operative) &&
    (wronged.individual operative).established &&
    ({wronged with wrongdoing := some {fraud with actor := .thirdParty "Fremde Person" .no}}.individual operative).established false &&
    ({wronged with wrongdoing := some {fraud with actor := .otherSpouse}}.individual operative).established &&
    openFinding ({wronged with ground.docket := "Anderes Verfahren"}.individual operative) := by decide

theorem mutual_knowledge_requires_the_two_spouses_and_respects_the_competing_claim_in_extent :
    (aware.mutual operative).established && (aware.individual operative).established false &&
    ({aware with competingMaintenance := some (earlierReview .yes)}.mutual operative).established false &&
    openFinding ({aware with competingMaintenance := some {earlierReview .no with extent := "anderer Teilbetrag"}}.mutual operative) &&
    openFinding ({aware with otherSpouseKnowledge := some (knows key.first .yes)}.mutual operative) &&
    ({aware with ground := reason .prohibitedKinship,competingMaintenance := none}.mutual operative).established := by decide

theorem gross_unfairness_to_the_common_child_is_a_distinct_maintenance_route :
    (childCare.extraApplication operative request).established &&
    ({childCare with commonChildOfTheseSpouses := .no}.extraApplication operative request).established false &&
    ({childCare with maintenanceBecauseOfThisChildsCareOrUpbringing := .no}.extraApplication operative request).established false &&
    openFinding ({childCare with refusalWouldBeGrosslyUnfairToChild := .unknown}.extraApplication operative request) := by decide

theorem gross_unfairness_limits_property_and_pension_and_housing_uses_special_consideration :
    (property.applies operative).established &&
    ({property with grossUnfairnessInViewOfWeddingCircumstances := .yes}.applies operative).established false &&
    ({property with interestsOfThird := some (earlierReview .yes)}.applies operative).established false &&
    openFinding ({property with interestsOfThird := none}.applies operative) &&
    ({property with ground := reason .fraud,interestsOfThird := none}.applies operative).established &&
    (housing.considerationMet operative).established &&
    ({housing with gaveSpecialRegardToWeddingCircumstances := .no}.considerationMet operative).established false &&
    openFinding ({housing with accountedForThird := none}.considerationMet operative) := by decide

theorem housing_duties_survive_their_breach_and_the_third_party_duty_depends_on_the_ground :
    let ignored := {housing with gaveSpecialRegardToWeddingCircumstances := .no,accountedForThird := none}
    (ignored.weddingConsiderationOwed operative).established &&
    (ignored.earlierPartysConsiderationOwed operative).established &&
    (ignored.considerationMet operative).established false &&
    ({ignored with ground := reason .fraud}.weddingConsiderationOwed operative).established &&
    ({ignored with ground := reason .fraud}.earlierPartysConsiderationOwed operative).established false := by decide

theorem statutory_spousal_succession_excludes_only_the_listed_known_grounds :
    succession.exclusion.established &&
    {succession with ground := assessed .minorFromSixteen}.exclusion.established false &&
    {succession with ground := assessed .unawareOfWedding}.exclusion.established false &&
    {succession with weddingKnowledge := knows key.first .no}.exclusion.established false &&
    openFinding {succession with weddingKnowledge := knows key.second .yes}.exclusion &&
    {succession with marriageStillExistedWhenSuccessionOpened := .no}.exclusion.established false := by decide

private def demo (id description : String) (rows : List (Branch String)) : PackageCase :=
  ⟨"MAF-" ++ id,description,rows,some c.asOf,[],[]⟩

def cases : List PackageCase := [
  demo "SPECIFIED-EFFECT" "Ein rechtskräftiger Aufhebungsbeschluss liegt vor. Geprüft wird das gesetzlich erfasste Güterrecht."
    [listedEffectRule operative .property],
  demo "OTHER-DIVORCE-EFFECT" "Nach rechtskräftiger Eheaufhebung wird eine weitere Scheidungsfolge außerhalb der gesetzlichen Verweisungen geltend gemacht."
    [listedEffectRule operative .other],
  demo "UNAWARE-SPOUSE" "Der Ehegatte kannte die Aufhebbarkeit aufgrund der früheren Ehe des anderen bei der Eheschließung nicht."
    (unaware.rules operative),
  demo "SPOUSE-WRONGED-WITH-KNOWLEDGE" "Eine dritte Person täuscht einen Ehegatten mit Wissen des anderen Ehegatten. Die Täuschung ist der Aufhebungsentscheidung zugeordnet."
    ({unaware with ground := reason .fraud,wrongdoing := some fraud}.rules operative),
  demo "BOTH-AWARE-WITHOUT-IMPAIRMENT" "Beide Ehegatten kannten den Verstoß gegen § 1306. Der geprüfte Unterhaltsumfang lässt den Anspruch der früheren Ehegattin unberührt."
    (aware.rules operative),
  demo "MAINTENANCE-IMPAIRMENT-OF-EARLIER-PARTNER" "Bei beiderseitiger Kenntnis würde der beantragte Teilbetrag einen entsprechenden Unterhaltsanspruch der früheren Ehegattin beeinträchtigen."
    ({aware with competingMaintenance := some (earlierReview .yes)}.rules operative),
  demo "COMMON-CHILD-CARE" "Die geltend gemachte Leistung betrifft die Betreuung eines gemeinsamen Kindes. Ihre Versagung wäre für dieses Kind grob unbillig."
    ({aware with childCare := some childCare}.rules operative),
  demo "PENSION-ADJUSTMENT" "Grobe Unbilligkeit wird für den Versorgungsausgleich verneint."
    [property.rule operative],
  demo "MATRIMONIAL-PROPERTY-GROSS-UNFAIRNESS" "Der Güterrechtsanwendung stehen im bezeichneten Umfang die Umstände bei der Eheschließung entgegen."
    [{property with matter := .matrimonialProperty,grossUnfairnessInViewOfWeddingCircumstances := .yes}.rule operative],
  demo "HOUSEHOLD-FACTORS" "Bei der Entscheidung über Familienwohnung und Haushalt wurden die Trauungsumstände und die Belange der früheren Ehegattin berücksichtigt."
    (housing.rules operative),
  demo "HOUSEHOLD-EFFECTS" "Für die Haushaltsgegenstände wird die entsprechende Anwendung der Scheidungsregel geprüft."
    ({housing with matter := .householdEffects}.rules operative),
  demo "HOUSEHOLD-DUTIES-DESPITE-OMISSION" "Die Trauungsumstände wurden tatsächlich übergangen. Der Umfang der Berücksichtigung der früheren Ehegattin ist offen. Beide gesetzlichen Prüfpflichten gelten."
    ({housing with gaveSpecialRegardToWeddingCircumstances := .no,accountedForThird := none}.rules operative),
  demo "SPOUSAL-INHERITANCE-EXCLUSION" "Der überlebende Ehegatte kannte bei der Hochzeit die Aufhebbarkeit wegen Geschäftsunfähigkeit. Dieser Grund ist für den Erbfall einschlägig."
    [succession.rule],
  demo "EARLIER-IGNORANCE-DOES-NOT-EXCLUDE-INHERITANCE" "Der Erbfall betrifft den andern Ehegatten. Kenntnis der Aufhebbarkeit bei der Hochzeit ist widerlegt."
    [{succession with weddingKnowledge := knows key.first .no}.rule]]

end Examples

end GermanLegalLean.BGB.MarriageAnnulmentEffects
