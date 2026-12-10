import GermanLegalLean.Statutes.BGB.CommunitySoleManagement
import GermanLegalLean.Statutes.BGB.CommunityConsentProcedure

namespace GermanLegalLean.BGB.CommunitySoleApproval

open FamilySupport CommunityAssetHoldings CommunitySoleManagement
open MarriageImpediments (Key)
open KinshipAndParentage (Event)
open MaritalPropertyAdministration (ProtectedTransaction)
open MaritalPropertyApproval (Notice Demand DemandHistory)

inductive PriorConsent where
  | given (permission : PriorAssent)
  | expresslyMissing (noPriorConsentEstablished : Evidence)
  | unknown | disputed
  deriving Repr

def PriorConsent.present (p : PriorConsent) (t : Transaction) (source : String) : Guard :=
  match p with
  | .given evidence =>
    if evidence.marriage == t.management.community.marriage && evidence.transaction == t.id && evidence.author == t.management.other then
      evidence.covers t source
    else gap source "Frühere Einwilligung ist demselben Geschäft und demselben Ehegatten zugeordnet"
  | .expresslyMissing .yes => fact source "Die konkret erforderliche vorherige Einwilligung lag vor" .no
  | .expresslyMissing .disputed | .disputed => fact source "Die Einwilligung in dieses Rechtsgeschäft ist streitig" .disputed
  | _ => gap source "Das Vorliegen der konkret erforderlichen Einwilligung wurde geprüft"

structure ContractReview where
  transaction : Transaction
  outsideParty : String
  assessment : Tick
  contractEstablished : Evidence := .unknown
  priorPermission : PriorConsent
  demand : DemandHistory
  knowledge : Option ThirdKnowledge := none
  file : List Change := []
  allLegallyRelevantEventsKnown : Evidence := .unknown
  deriving Repr

/-- These fields are used by the existing notice and request checks. The substantive
    consent condition remains the separate evidence from the community transaction. -/
def ContractReview.communicationKey (r : ContractReview) : ProtectedTransaction :=
  let t := r.transaction
  ⟨t.management.community.marriage,t.id,t.management.manager,t.management.other,r.outsideParty,t.target,
    t.management.community.reviewedAt,.undertake,.outside,.unknown⟩

def ContractReview.procedure (r : ContractReview) : CommunityConsentProcedure.Process :=
  ⟨r.communicationKey,.all [r.transaction.requiresConsent,.deny (r.priorPermission.present r.transaction bindingSource)],
    (fun _ => r.transaction.forCourt),r.assessment,r.transaction.management.community.agreement.contract.asOf,
    r.contractEstablished,r.demand,r.knowledge,r.file,r.allLegallyRelevantEventsKnown,{}⟩

def ContractReview.scopedFile (r : ContractReview) : List Change :=
  r.procedure.scopedFile

def ContractReview.scopedDemand (r : ContractReview) : DemandHistory :=
  r.procedure.scopedDemand

def ContractReview.sequence (r : ContractReview) : Guard :=
  r.procedure.sequence

def ContractReview.initial (r : ContractReview) : Guard :=
  r.procedure.initial

def ContractReview.requestAt (r : ContractReview) (eligible : Guard) (atTime : Tick) : Guard :=
  r.procedure.requestAt eligible atTime

def ContractReview.expired (r : ContractReview) (eligible : Guard) (atTime : Tick) : Guard :=
  r.procedure.expired eligible atTime

def ContractReview.knowledgeGuard (r : ContractReview) : Guard :=
  r.procedure.knowledgeGuard

def ContractReview.changeGuard (r : ContractReview) (canDemand : Guard) (e : Change) (time : Tick) : Guard :=
  r.procedure.changeGuard canDemand e time

def ContractReview.requestInvalidates (r : ContractReview) (canDemand : Guard) (e : Change) (time : Tick) : Guard :=
  r.procedure.requestInvalidates canDemand e time

def ContractReview.live (r : ContractReview) (canDemand : Guard) (record : Resolution) (time : Tick) : Guard :=
  r.procedure.live canDemand record time

def ContractReview.unresolvedThrough (r : ContractReview) (canDemand : Guard) (prior : List Resolution) (time : Tick) : Guard :=
  r.procedure.unresolvedThrough canDemand prior time

def ContractReview.qualifiesToDemand (r : ContractReview) : Guard :=
  r.procedure.qualifiesToDemand

def ContractReview.replay (r : ContractReview) : List Resolution :=
  r.procedure.replay

def ContractReview.pending (r : ContractReview) : Guard :=
  r.procedure.pending

def ContractReview.deemedRefused (r : ContractReview) : Guard :=
  r.procedure.deemedRefused

def ContractReview.rules (r : ContractReview) : List (Branch String) :=
  r.procedure.rules

def SubstituteOrder.bound (o : SubstituteOrder) (r : ContractReview) (atTime : Tick) : Guard :=
  r.procedure.bindsOrder o atTime

structure UnilateralReview where
  transaction : Transaction
  priorPermission : PriorConsent
  actuallyAnOperativeUnilateralAct : Evidence := .unknown
  deriving Repr

def UnilateralReview.invalid (r : UnilateralReview) : Guard := .all [
  r.transaction.requiresConsent,.deny (r.priorPermission.present r.transaction unilateralSource),
  fact unilateralSource "Das konkret vorgenommene Geschäft ist rechtlich einseitig" r.actuallyAnOperativeUnilateralAct]

def UnilateralReview.rule (r : UnilateralReview) : Branch String :=
  emit "einseitiges-gesamtgutsgeschaeft-ohne-einwilligung-unwirksam" r.transaction.id
    "Das einseitige Gesamtgutsgeschäft ohne die erforderliche Einwilligung ist unwirksam."
    [unilateralSource] r.invalid (some r.transaction.management.community.reviewedAt)

structure JudicialAssertion where
  transaction : Transaction
  disposition : Classification
  claimant : String
  defendant : String
  action : String
  asOf : Tick
  priorPermission : PriorConsent
  actuallyDisposedOfPreciselyThisRight : Evidence := .unknown
  noLaterApprovalThroughAssessment : Evidence := .unknown
  defendantLinkedToDisputedRight : Evidence := .unknown
  deriving Repr

def JudicialAssertion.allowed (r : JudicialAssertion) : Guard :=
  let c := r.transaction.management
  .all [r.transaction.requiresConsent,Classification.inSamePool r.disposition c.community,
    (match r.transaction.stage with
    | .disposition => .top
    | .performance _ legallyDisposes =>
      fact assertSource "Die Erfüllung beinhaltet die bezeichnete Verfügung" legallyDisposes
    | .undertaking =>
      if r.actuallyDisposedOfPreciselyThisRight == .yes then
        fact assertSource "Zuordnung einer bloßen Verpflichtung widerspricht dem Befund einer vorgenommenen Verfügung" .disputed
      else .bottom),
    .check "Geltendmachung betrifft das Recht des Gesamtguts und den anderen Ehegatten gegen den konkreten Dritten"
      (r.transaction.target == r.disposition.asset.id && r.claimant == c.other &&
        !c.community.marriage.contains r.defendant && !r.defendant.isEmpty && !r.action.isEmpty &&
        c.community.reviewedAt ≤ r.asOf && r.asOf ≤ c.community.agreement.contract.asOf),
    fact assertSource "Der Verwalter hat gerade über dieses zum Gesamtgut gehörende Recht verfügt"
      r.actuallyDisposedOfPreciselyThisRight,
    .deny (r.priorPermission.present r.transaction assertSource),
    fact assertSource "Der Akte zufolge wurde die Verfügung bis zur Prüfung auch nicht nachträglich genehmigt"
      r.noLaterApprovalThroughAssessment,
    fact assertSource "Das zugeordnete Gesamtgutsrecht und der Tatsachenvorgang, der den bezeichneten Dritten betrifft, sind identifiziert"
      r.defendantLinkedToDisputedRight]

def JudicialAssertion.rules (r : JudicialAssertion) : List (Branch String) :=
  let subject := r.transaction.id ++ " / " ++ r.action ++ " / " ++ r.defendant
  [emit "anderer-ehegatte-kann-gesamtgutsrecht-gegen-dritten-geltend-machen" subject
    "Der andere Ehegatte kann das zugeordnete Recht aus dem Gesamtgut gegen den Dritten gerichtlich geltend machen."
    [assertSource] r.allowed (some r.asOf),
   emit "verwalter-muss-am-gesamtgutsstreit-nicht-mitwirken" subject
    "Die bezeichnete gerichtliche Geltendmachung setzt die Mitwirkung des Gesamtgutsverwalters nicht voraus."
    [independentAssertionSource] r.allowed (some r.asOf)]

end GermanLegalLean.BGB.CommunitySoleApproval
