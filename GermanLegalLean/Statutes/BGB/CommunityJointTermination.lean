import GermanLegalLean.Statutes.BGB.CommunityJointManagement
import GermanLegalLean.Statutes.BGB.CommunityTerminationPowers
import GermanLegalLean.Statutes.BGB.CommunityTerminationEffects

namespace GermanLegalLean.BGB.CommunityJointTermination

open FamilySupport CommunityJointManagement MarriageContractEffects
open CommunityTerminationPowers (MaintenanceThreat AcquisitionThreat)
open CommunityTerminationEffects (JudicialTermination EndKnowledge PreviousEntry ExternalEndReview)
open AdultCareDutiesAndWishes (Matter)
open KinshipAndParentage (Event)

abbrev requestSource := "bgb.1469.1.either-spouse-may-petition-for-termination"
abbrev unilateralSource := "bgb.1469.1.1.1.future-rights-endangered-by-unilateral-joint-management-acts"
abbrev refusalSource := "bgb.1469.1.1.2.persistent-unjustified-refusal-to-cooperate"
abbrev maintenanceSource := "bgb.1469.1.1.3.future-family-maintenance-endangered-after-breach"
abbrev acquisitionSource := "bgb.1469.1.1.4.individually-allocated-debts-and-threatened-future-acquisition"
abbrev careSource := "bgb.1469.1.1.5.carer-scope-covers-other-spouses-community-right"
abbrev finalSource := "bgb.1470.1.1.community-ends-upon-final-judicial-decision"
abbrev separationSource := "bgb.1470.1.1.separation-of-property-for-the-future"
abbrev thirdSource := "bgb.1470.2.1.termination-effective-against-third-only-per-1412"

inductive CooperationRequired where
  | by1450 (jointReview : JointActionReview) (noIndividualPowerApplies : Evidence)
  | separatelyReviewed (actMayOnlyBeUndertakenJointly : Evidence)
  | unknown | disputed
  deriving Repr

structure ManagementActThreat where
  application : String
  action : String
  actor : String
  affected : String
  right : String
  undertaken : Event
  managementAtUndertaking : JointManagement
  cooperation : CooperationRequired
  actByOtherWithoutApplicantsParticipation : Evidence := .unknown
  substantialDangerToThisFutureRight : Evidence := .unknown
  deriving Repr

def ManagementActThreat.requiresCooperation (r : ManagementActThreat) : Guard :=
  let source := unilateralSource
  match r.cooperation with
  | .by1450 review noException =>
    let ref := r.managementAtUndertaking.community
    let c := review.management.community
    if review.id != r.action || c.marriage != ref.marriage || c.agreement.contract.id != ref.agreement.contract.id ||
        c.agreement.begins.time != ref.agreement.begins.time || c.reviewedAt != ref.reviewedAt then
      gap source "Gemeinschaftliche Grundbefugnis nach § 1450 ist diesem Verwaltungsvorgang zugeordnet"
    else .all [review.jointPower,
      fact source "Keine für diesen Verwaltungsvorgang geltende Einzelbefugnis schließt das Erfordernis gemeinsamer Mitwirkung aus" noException,
      if r.actByOtherWithoutApplicantsParticipation == .yes && review.actedTogether.established then
        fact source "Gemeinsame Vornahme und zugleich fehlende Mitwirkung sind für dieselbe Handlung widersprüchlich belegt" .disputed
      else .top]
  | .separatelyReviewed exact => fact source "Die Verwaltungshandlung durfte nach Prüfung aller einschlägigen Befugnisse nur gemeinschaftlich vorgenommen werden" exact
  | .unknown => gap source "Erforderlichkeit gemeinschaftlicher Vornahme für diesen Verwaltungsvorgang ist geprüft"
  | .disputed => fact source "Ausschließlich gemeinschaftliche Befugnis für diesen Vorgang ist streitig" .disputed

def ManagementActThreat.supports (r : ManagementActThreat) (g : JointManagement) (application applicant other : String) : Guard :=
  let source := unilateralSource
  .all [
    .check "Antrag, handelnder Ehegatte und künftiges Recht des Antragstellers sind bezeichnet"
      (r.application == application && !r.action.isEmpty && !r.right.isEmpty && r.affected == applicant && r.actor == other),
    r.undertaken.byCutoff source "Der bezeichnete Verwaltungsvorgang ist bis zur Prüfung vorgenommen worden" g.community.reviewedAt,
    g.authorityAt r.undertaken r.managementAtUndertaking source,
    r.requiresCooperation,
    fact source "Der andere Ehegatte hat die konkrete Verwaltungshandlung rechtlich ohne Mitwirkung des Antragstellers vorgenommen"
      r.actByOtherWithoutApplicantsParticipation,
    fact source "Gerade die Handlung ohne notwendige Mitwirkung kann dieses künftige Recht des Antragstellers erheblich gefährden"
      r.substantialDangerToThisFutureRight]

structure PersistentRefusal where
  application : String
  person : String
  administration : String
  refusedAt : Event
  managementAtRefusal : JointManagement
  cooperationRequiredForProperAdministration : Evidence := .unknown
  persistentlyDeclinesCooperation : Evidence := .unknown
  withoutSufficientReason : Evidence := .unknown
  deriving Repr

def PersistentRefusal.supports (r : PersistentRefusal) (g : JointManagement) (application other : String) : Guard :=
  let source := refusalSource
  .all [
    .check "Antrag, anderer Ehegatte und konkret betroffener Verwaltungsvorgang sind bezeichnet"
      (r.application == application && r.person == other && !r.administration.isEmpty),
    r.refusedAt.byCutoff source "Zeitpunkt der den Antrag tragenden Weigerung ist eingeordnet" g.community.reviewedAt,
    g.authorityAt r.refusedAt r.managementAtRefusal source,
    fact source "Die Mitwirkung des anderen Ehegatten war für die ordnungsmäßige Verwaltung des Gesamtguts erforderlich"
      r.cooperationRequiredForProperAdministration,
    fact source "Der andere Ehegatte verweigert die Mitwirkung an der bezeichneten ordnungsmäßigen Verwaltung beharrlich"
      r.persistentlyDeclinesCooperation,
    fact source "Ein ausreichender Grund für die konkret fortgesetzte Weigerung fehlt" r.withoutSufficientReason]

def AcquisitionThreat.supportsJointPetition (r : AcquisitionThreat) (g : JointManagement)
    (application applicant other : String) : Guard := .all [
  r.baseFor g.community application acquisitionSource,
  .check "Die ursächlichen Verbindlichkeiten entstanden in der Person des anderen Ehegatten" (r.debtor == other),
  (if r.acquiring == applicant then .top
   else if r.acquiring == other then
     fact acquisitionSource "Der spätere Erwerb des anderen Ehegatten fällt nach der gesonderten rechtlichen Prüfung in die Reichweite dieses Antrags"
       r.otherSpousesAcquisitionQualifiesForThisPetition
   else .check "Der konkret gefährdete spätere Erwerb betrifft einen der beiden Ehegatten" false),
  fact acquisitionSource "Die zur Überschuldung führenden Verbindlichkeiten fallen im Innenverhältnis dem anderen Ehegatten zur Last"
    r.chargedToDebtorBetweenSpouses]

structure CoveredRight where
  application : String
  right : String
  matter : Matter
  rightArisesFromExactlyThisCommunity : Evidence := .unknown
  assignedCareConcernsExerciseOfExactlyThisRight : Evidence := .unknown
  deriving Repr

def CoveredRight.supports (r : CoveredRight) (g : JointManagement) (application other : String) : Guard :=
  let source := careSource
  if r.application != application || r.matter.context.person != other ||
      r.matter.context.asOf != g.community.reviewedAt || r.right.isEmpty || r.matter.question != r.right then
    gap source "Betreuerbestellung, zugeordnetes Recht und dessen Wahrnehmung betreffen diesen Antrag und den anderen Ehegatten"
  else .all [r.matter.covered source,
    fact source "Das konkret bezeichnete Recht des anderen Ehegatten ergibt sich aus dieser Gütergemeinschaft"
      r.rightArisesFromExactlyThisCommunity,
    fact source "Die Wahrnehmung genau dieses Rechts wird vom gerichtlich zugewiesenen Aufgabenkreis des Betreuers erfasst"
      r.assignedCareConcernsExerciseOfExactlyThisRight]

structure PetitionReview where
  management : JointManagement
  application : String
  applicant : String
  other : String
  unilateral : Option ManagementActThreat := none
  persistent : Option PersistentRefusal := none
  familySupport : Option MaintenanceThreat := none
  acquisition : Option AcquisitionThreat := none
  care : Option CoveredRight := none
  deriving Repr

def PetitionReview.bound (r : PetitionReview) (source : String) : Guard := .all [
  r.management.authority source,
  .check "Der zugeordnete Aufhebungsantrag betrifft Antragsteller und anderen Ehegatten"
    (!r.application.isEmpty && r.applicant != r.other &&
      r.management.community.marriage.contains r.applicant && r.management.community.marriage.contains r.other)]

def PetitionReview.unilateralGround (r : PetitionReview) : Guard := .all [
  r.bound unilateralSource,match r.unilateral with
  | some threat => threat.supports r.management r.application r.applicant r.other
  | none => gap unilateralSource "Erhebliche künftige Gefährdung durch eine nur gemeinsam zulässige Verwaltungshandlung ist geprüft"]

def PetitionReview.refusalGround (r : PetitionReview) : Guard := .all [
  r.bound refusalSource,match r.persistent with
  | some refusal => refusal.supports r.management r.application r.other
  | none => gap refusalSource "Beharrliche Weigerung der konkret erforderlichen Mitwirkung ohne ausreichenden Grund ist geprüft"]

def PetitionReview.maintenanceGround (r : PetitionReview) : Guard := .all [
  r.bound maintenanceSource,match r.familySupport with
  | some threat => threat.supportsFor r.management.community r.other r.application maintenanceSource
      "den anderen Ehegatten" "Der andere Ehegatte"
  | none => gap maintenanceSource "Verletzung der konkreten Unterhaltspflicht und erhebliche künftige Gefährdung sind geprüft"]

def PetitionReview.acquisitionGround (r : PetitionReview) : Guard := .all [
  r.bound acquisitionSource,match r.acquisition with
  | some threat => AcquisitionThreat.supportsJointPetition threat r.management r.application r.applicant r.other
  | none => gap acquisitionSource "Überschuldung, maßgebliche Innenverbindlichkeiten und erheblich gefährdeter späterer Erwerb sind geprüft"]

def PetitionReview.careGround (r : PetitionReview) : Guard := .all [
  r.bound careSource,match r.care with
  | some appointed => appointed.supports r.management r.application r.other
  | none => gap careSource "Betreuerbestellung und Aufgabenkreis sind für das konkrete Recht des anderen Ehegatten geprüft"]

def PetitionReview.mayFile (r : PetitionReview) : Guard :=
  .any [r.unilateralGround,r.refusalGround,r.maintenanceGround,r.acquisitionGround,r.careGround]

def PetitionReview.rules (r : PetitionReview) : List (Branch String) :=
  let subject := r.application ++ " / " ++ r.applicant ++ " / " ++ r.other
  let time := some r.management.community.reviewedAt
  let finding (id source outcome : String) (test : Guard) := emit id subject outcome [source] test time
  [finding "ehegatte-kann-aufhebung-der-gemeinschaftlich-verwalteten-guetergemeinschaft-beantragen" requestSource
    "Der bezeichnete Ehegatte kann die Aufhebung aufgrund des belegten Antragsgrundes beantragen." r.mayFile,
   finding "aufhebungsgrund-einzelhandeln-bei-erforderlicher-gemeinsamer-verwaltung" unilateralSource
    "Die ohne notwendige Mitwirkung ausgeführte Verwaltungshandlung kann künftige Rechte des Antragstellers erheblich gefährden."
    r.unilateralGround,
   finding "aufhebungsgrund-beharrliche-weigerung-der-notwendigen-mitwirkung" refusalSource
    "Der andere Ehegatte verweigert die notwendige Mitwirkung an der ordnungsmäßigen Verwaltung beharrlich und ohne ausreichenden Grund."
    r.refusalGround,
   finding "aufhebungsgrund-konkret-gefaehrdeter-kuenftiger-familienunterhalt" maintenanceSource
    "Die Verletzung der Beitragspflicht und die erhebliche Gefährdung des künftigen Familienunterhalts tragen den Antrag."
    r.maintenanceGround,
   finding "aufhebungsgrund-ueberschuldung-aus-verbindlichkeiten-des-anderen" acquisitionSource
    (match r.acquisition with
    | some data =>
      s!"Der Fehlbetrag beträgt {data.balance.shortfall} Cent. Die im Innenverhältnis dem anderen Ehegatten zur Last fallenden Verbindlichkeiten gefährden nach der Fallbeurteilung den zugeordneten späteren Erwerb erheblich."
    | none => "Der Antrag setzt in dieser Alternative eine nachgewiesene erhebliche Gefährdung des späteren Erwerbs infolge der konkret zugeordneten Überschuldung voraus.")
    r.acquisitionGround,
   finding "aufhebungsgrund-aufgabenkreis-erfasst-recht-des-anderen-aus-guetergemeinschaft" careSource
    "Ein zugeordnetes Recht des anderen Ehegatten aus der Gütergemeinschaft fällt bei seiner Wahrnehmung in den bezeichneten Aufgabenkreis des Betreuers."
    r.careGround]

structure JointTermination where
  management : JointManagement
  decision : JudicialTermination
  isJudicialTerminationOfThisJointAdministration : Evidence := .unknown
  deriving Repr

def JointTermination.scope (r : JointTermination) (source : String) : Guard :=
  let c := r.management.community
  let preceding := r.decision.precedingCommunity
  .all [r.management.authority source,
    if preceding.marriage == c.marriage && preceding.agreement.contract.id == c.agreement.contract.id &&
        preceding.agreement.begins.time == c.agreement.begins.time && preceding.reviewedAt == c.reviewedAt then
      fact source "Die gerichtliche Aufhebungsentscheidung betrifft genau die bezeichnete Gütergemeinschaft im Verfahren nach § 1469"
        r.isJudicialTerminationOfThisJointAdministration
    else gap source "Die gerichtliche Entscheidung ist genau der gemeinschaftlich verwalteten Gütergemeinschaft zugeordnet"]

def JointTermination.closesBy (r : JointTermination) (assessment : Tick) : Guard :=
  .all [r.scope finalSource,r.decision.endsByFor assessment finalSource]

def JointTermination.rules (r : JointTermination) (assessment : Tick) : List (Branch String) :=
  let subject := r.management.community.agreement.contract.id ++ " / " ++ r.decision.docket ++ " / " ++ r.decision.order
  let start := r.decision.becameFinal.time
  [emit "gemeinsam-verwaltete-guetergemeinschaft-endet-ab-rechtskraft-der-aufhebung" subject
    "Die bezeichnete Gütergemeinschaft ist ab Eintritt der Rechtskraft der gerichtlichen Entscheidung aufgehoben."
    [finalSource] (r.closesBy assessment) start,
   emit "guetertrennung-ab-rechtskraft-der-aufhebung-nach-1469" subject
    "Ab Eintritt der Rechtskraft der bezeichneten Aufhebung gilt für die Zukunft Gütertrennung."
    [separationSource] (r.closesBy assessment) start]

structure ThirdReview where
  termination : JointTermination
  spouse : String
  third : String
  target : ProtectedSituation
  assessment : Tick
  preciseLegalEffectAgainstThisParty : Evidence := .unknown
  knowledge : Option EndKnowledge := none
  register : PreviousEntry := .unknown
  deriving Repr

def ThirdReview.review (r : ThirdReview) : ExternalEndReview :=
  ⟨r.termination.decision,r.spouse,r.third,r.target,r.assessment,r.preciseLegalEffectAgainstThisParty,
    r.knowledge,r.register⟩

def ThirdReview.effective (r : ThirdReview) : Guard :=
  .all [r.termination.scope thirdSource,r.review.appliesFor finalSource thirdSource]

def ThirdReview.rule (r : ThirdReview) : Branch String :=
  emit "gerichtliche-aufhebung-nach-1469-wirkt-gegenueber-diesem-dritten"
    (r.termination.decision.order ++ " / " ++ r.target.id ++ " / " ++ r.third)
    "Die Aufhebung wirkt bei dem konkret bezeichneten Drittvorgang nach den geprüften Voraussetzungen des § 1412."
    [thirdSource] r.effective r.target.start.time

end GermanLegalLean.BGB.CommunityJointTermination
