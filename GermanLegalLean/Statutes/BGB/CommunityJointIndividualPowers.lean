import GermanLegalLean.Statutes.BGB.CommunityJointManagement
import GermanLegalLean.Statutes.BGB.CommunitySoleExceptionalPowers
import GermanLegalLean.Statutes.BGB.CommunitySpousesIndividualRights

namespace GermanLegalLean.BGB.CommunityJointIndividualPowers

open FamilySupport CommunityAssetHoldings CommunitySoleManagement CommunityJointManagement
open CommunitySoleExceptionalPowers (EmergencySubject)
open CommunitySpousesIndividualRights (PersonalMatter SuccessionAsset SuccessionChoice)
open MaritalPropertyAdministration (Prevention)
open KinshipAndParentage (Event)

abbrev urgentActSource := "bgb.1454.1.other-spouse-may-conduct-urgent-transaction"
abbrev ownNameSource := "bgb.1454.1.emergency-act-in-ones-own-name"
abbrev bothNamesSource := "bgb.1454.1.emergency-act-in-the-name-of-both-spouses"
abbrev urgentSuitSource := "bgb.1454.2.corresponding-emergency-conduct-of-litigation"
abbrev individualSource := "bgb.1455.1.each-spouse-may-act-without-other-spouses-cooperation-for-listed-matters"
abbrev successionSource := "bgb.1455.1.1.accept-or-renounce-own-inheritance-or-legacy"
abbrev compulsorySource := "bgb.1455.1.2.waive-own-compulsory-share"
abbrev accruedGainsSource := "bgb.1455.1.2.waive-own-accrued-gains-settlement"
abbrev ownInventorySource := "bgb.1455.1.3.prepare-inventory-for-own-inheritance"
abbrev otherInventorySource := "bgb.1455.1.3.prepare-inventory-for-other-spouses-inheritance"
abbrev privateInventorySource := "bgb.1455.1.3.no-independent-inventory-of-other-spouses-reserved-or-separate-inheritance"
abbrev offerSource := "bgb.1455.1.4.reject-offer-made-to-acting-spouse"
abbrev giftSource := "bgb.1455.1.4.reject-gift-offered-to-acting-spouse"
abbrev otherTransactionSource := "bgb.1455.1.5.transact-with-the-other-spouse-on-pool-matter"
abbrev otherLitigationSource := "bgb.1455.1.6.assert-pool-right-against-other-spouse"
abbrev continuationSource := "bgb.1455.1.7.continue-litigation-pending-at-entry"
abbrev thirdLitigationSource := "bgb.1455.1.8.assert-pool-right-against-third-after-other-spouses-unauthorized-disposition"
abbrev enforcementSource := "bgb.1455.1.9.assert-objection-to-enforcement-into-pool"
abbrev conservationSource := "bgb.1455.1.10.take-necessary-urgent-conservation-measures"

structure EmergencyParticipation where
  management : JointManagement
  actor : String
  impeded : String
  business : EmergencySubject
  prevention : Prevention
  impedimentCausedInabilityToParticipate : Evidence := .unknown
  precisePoolConcern : Evidence := .unknown
  delayCreatesDanger : Evidence := .unknown
  deriving Repr

def EmergencyParticipation.source (r : EmergencyParticipation) : String :=
  match r.business with | .transaction _ => urgentActSource | .lawsuit _ => urgentSuitSource

def EmergencyParticipation.allowed (r : EmergencyParticipation) : Guard :=
  let mates := r.management.community.marriage
  let source := r.source
  .all [r.management.authority source,
    .check "Verhinderter, handelnder Ehegatte und der konkrete Vorgang sind bezeichnet"
      (mates.contains r.impeded && mates.contains r.actor && r.actor != r.impeded && !r.business.id.isEmpty),
    fact source "Krankheit oder Abwesenheit ist dem verhinderten Ehegatten beim Vorgang zugeordnet" r.prevention.qualifies,
    fact source "Dieser Umstand verhindert gerade die Mitwirkung an der bezeichneten Handlung"
      r.impedimentCausedInabilityToParticipate,
    fact source "Rechtsgeschäft oder Streit betrifft genau dieses Gesamtgut" r.precisePoolConcern,
    fact source "Mit dem Aufschub dieser Handlung ist Gefahr verbunden" r.delayCreatesDanger]

def EmergencyParticipation.rules (r : EmergencyParticipation) : List (Branch String) :=
  let label := r.business.id ++ " / " ++ r.actor ++ " / " ++ r.impeded
  let clock := some r.management.community.reviewedAt
  let applies := r.allowed
  [emit "notbefugnis-bei-gemeinschaftlicher-verwaltung" label
    "Der andere Ehegatte kann den konkret bezeichneten Gegenstand der Notverwaltung allein wahrnehmen." [r.source] applies clock,
   emit "alleinige-notverwaltung-im-eigenen-namen" label
    "Der andere Ehegatte kann bei diesem Vorgang der Notverwaltung im eigenen Namen handeln." [ownNameSource] applies clock,
   emit "alleinige-notverwaltung-im-namen-beider-ehegatten" label
    "Der andere Ehegatte kann bei diesem Vorgang der Notverwaltung im Namen beider Ehegatten handeln." [bothNamesSource] applies clock]

inductive EstateStatus where
  | assigned (assessedSuccession : String) (evidence : Classification) (coversPreciselyThisInheritance : Evidence)
  | notPrivate (completedReview : Evidence)
  | unknown | disputed
  deriving Repr

def EstateStatus.privateToOther (s : EstateStatus) (inheritance : PersonalMatter) (m : JointManagement) : Guard :=
  match s with
  | .assigned succession f covers =>
    if succession == inheritance.id && f.asset.spouse == inheritance.holder &&
        f.community.agreement.contract.id == m.community.agreement.contract.id &&
        f.community.marriage == m.community.marriage && f.community.reviewedAt == m.community.reviewedAt then
      match covers with
      | .yes => .all [f.asset.current f.community privateInventorySource,.any [f.special,f.reserved]]
      | .disputed => fact privateInventorySource "Reichweite der Vermögenszuordnung für die Erbschaft ist streitig" .disputed
      | _ => gap privateInventorySource "Die Vermögenszuordnung deckt die bezeichnete Erbschaft als solche ab"
    else gap privateInventorySource "Güterrechtliche Einordnung erfasst gerade die Erbschaft des anderen Ehegatten"
  | .notPrivate .yes => .bottom
  | .notPrivate .disputed | .disputed => fact privateInventorySource "Zuordnung der Erbschaft zu Vorbehalts- oder Sondergut ist streitig" .disputed
  | _ => gap privateInventorySource "Zuordnung der Erbschaft des anderen Ehegatten zum Vorbehalts- oder Sondergut ist geprüft"

structure ContinuedSuit where
  docket : String
  party : String
  pending : Event
  remainsSameSuitInThisProceduralRole : Evidence := .unknown
  alreadyPendingAtBeginningWithinSameTick : Evidence := .unknown
  deriving Repr

def ContinuedSuit.eligible (r : ContinuedSuit) (m : JointManagement) (actor : String) : Guard :=
  let source := continuationSource
  .all [.check "Derselbe Ehegatte und der fortgesetzte Rechtsstreit sind zugeordnet" (!r.docket.isEmpty && r.party == actor),
    r.pending.byCutoff source "Der konkrete Rechtsstreit ist anhängig geworden" m.community.reviewedAt,
    (match r.pending.time,m.community.agreement.begins.time with
    | some pending,some began =>
      if pending == began then fact source "Anhängigkeit war innerhalb derselben Zeitmarke bei Eintritt bereits gegeben"
        r.alreadyPendingAtBeginningWithinSameTick
      else .check "Anhängigkeit ging dem Eintritt in die Gütergemeinschaft voraus" (pending < began)
    | _,_ => gap source "Anhängigkeit und Eintritt der konkret bezeichneten Gütergemeinschaft sind zeitlich zugeordnet"),
    fact source "Es handelt sich weiterhin um denselben Rechtsstreit in der bezeichneten Verfahrensrolle"
      r.remainsSameSuitInThisProceduralRole]

structure ClaimedJointRight where
  right : Classification
  defendant : String
  judicialAction : String
  exactRightClaimedAgainstThisParty : Evidence := .unknown
  deriving Repr

def ClaimedJointRight.bound (r : ClaimedJointRight) (m : JointManagement) (source : String) : Guard := .all [
  Classification.inSamePool r.right m.community,
  .check "Gegner und beabsichtigte gerichtliche Geltendmachung sind bezeichnet" (!r.defendant.isEmpty && !r.judicialAction.isEmpty),
  fact source "Die konkret geprüfte gerichtliche Geltendmachung betrifft dieses Gesamtgutsrecht und diesen Gegner"
    r.exactRightClaimedAgainstThisParty]

structure UnapprovedDisposition where
  atAct : JointManagement
  id : String
  right : String
  disposer : String
  lackedNecessaryConsentOf : String
  occurred : Event
  exactlyThisJointRightWasDisposedOf : Evidence := .unknown
  requiredPriorConsentWasAbsent : Evidence := .unknown
  noEffectiveApprovalThroughReview : Evidence := .unknown
  deriving Repr

def UnapprovedDisposition.links (u : UnapprovedDisposition) (q : ClaimedJointRight)
    (now : JointManagement) (actor : String) : Guard :=
  let source := thirdLitigationSource
  .all [now.authorityAt u.occurred u.atAct source,
    .check "Historische Verfügung betrifft das Recht, das gegen diesen Dritten geltend gemacht werden soll"
      (!u.id.isEmpty && u.right == q.right.asset.id &&
        now.community.marriage.contains u.disposer && u.disposer != actor && u.lackedNecessaryConsentOf == actor),
    u.occurred.byCutoff source "Die zugeordnete Verfügung des anderen Ehegatten ist erfolgt" now.community.reviewedAt,
    fact source "Das bezeichnete Recht war Gegenstand gerade dieser Verfügung" u.exactlyThisJointRightWasDisposedOf,
    fact source "Bei Vornahme fehlte die notwendige Einwilligung des jetzt gerichtlich vorgehenden Ehegatten"
      u.requiredPriorConsentWasAbsent,
    fact source "Bis zur Bewertung liegt nach späteren Erklärungen keine wirksame Genehmigung vor"
      u.noEffectiveApprovalThroughReview]

inductive IndividualAffair where
  | succession (kind : SuccessionAsset) (choice : SuccessionChoice) (inheritance : PersonalMatter)
  | waiveCompulsoryShare (claim : PersonalMatter)
  | waiveAccruedGains (claim : PersonalMatter)
  | ownInventory (inheritance : PersonalMatter)
  | otherInventory (inheritance : PersonalMatter) (status : EstateStatus)
  | rejectOffer (offer : PersonalMatter)
  | rejectGift (offer : PersonalMatter)
  | transactWithOther (other : String) (concernsPool : Evidence)
  | sueOther (claim : ClaimedJointRight)
  | continueSuit (litigation : ContinuedSuit)
  | sueThird (claim : ClaimedJointRight) (history : UnapprovedDisposition)
  | opposeEnforcement (docket : String) (enforcementAffectsPool : Evidence) (objectionRightExists : Evidence)
  | conserve (measure : String) (neededToPreservePool : Evidence) (delayCreatesDanger : Evidence)
  deriving Repr

def IndividualAffair.source : IndividualAffair → String
  | .succession .. => successionSource
  | .waiveCompulsoryShare _ => compulsorySource
  | .waiveAccruedGains _ => accruedGainsSource
  | .ownInventory _ => ownInventorySource
  | .otherInventory .. => otherInventorySource
  | .rejectOffer _ => offerSource
  | .rejectGift _ => giftSource
  | .transactWithOther .. => otherTransactionSource
  | .sueOther _ => otherLitigationSource
  | .continueSuit _ => continuationSource
  | .sueThird .. => thirdLitigationSource
  | .opposeEnforcement .. => enforcementSource
  | .conserve .. => conservationSource

def IndividualAffair.description : IndividualAffair → String
  | .succession .inheritance choice _ => choice.description ++ " der eigenen Erbschaft"
  | .succession .legacy choice _ => choice.description ++ " des eigenen Vermächtnisses"
  | .waiveCompulsoryShare _ => "Verzicht auf den eigenen Pflichtteil"
  | .waiveAccruedGains _ => "Verzicht auf den eigenen Zugewinnausgleich"
  | .ownInventory _ => "Inventarerrichtung für die eigene Erbschaft"
  | .otherInventory .. => "Inventarerrichtung für die Erbschaft des anderen Ehegatten"
  | .rejectOffer _ => "Ablehnung des an den Ehegatten gerichteten Vertragsangebots"
  | .rejectGift _ => "Ablehnung der dem Ehegatten angebotenen Schenkung"
  | .transactWithOther .. => "Rechtsgeschäft in einer Gesamtgutsangelegenheit gegenüber dem anderen Ehegatten"
  | .sueOther _ => "gerichtliche Geltendmachung eines Gesamtgutsrechts gegen den anderen Ehegatten"
  | .continueSuit _ => "Fortsetzung eines bei Eintritt bereits anhängigen Rechtsstreits"
  | .sueThird .. => "gerichtliche Geltendmachung des Gesamtgutsrechts gegen den Dritten nach der Verfügung ohne Zustimmung"
  | .opposeEnforcement .. => "gerichtliche Geltendmachung eines Widerspruchsrechts gegen die Vollstreckung in das Gesamtgut"
  | .conserve .. => "erforderliche und dringliche Sicherung zur Erhaltung des Gesamtguts"

structure IndividualReview where
  management : JointManagement
  actor : String
  id : String
  affair : IndividualAffair
  typeOfActLegallyConfirmed : Evidence := .unknown
  deriving Repr

def IndividualReview.baseline (r : IndividualReview) : Guard :=
  let m := r.management.community.marriage
  let source := r.affair.source
  .all [r.management.authority source,
    .check "Vorgang und einer der beiden Ehegatten sind bezeichnet" (!r.id.isEmpty && m.contains r.actor),
    fact source "Der beabsichtigte Vorgang entspricht dem konkret angegebenen rechtlichen Typ" r.typeOfActLegallyConfirmed]

def IndividualReview.isOther (r : IndividualReview) (name : String) : Bool :=
  r.management.community.marriage.contains name && name != r.actor

def IndividualReview.fitted (r : IndividualReview) : Guard :=
  let g := r.management
  let source := r.affair.source
  let now := g.community.reviewedAt
  match r.affair with
  | .succession _ _ p | .waiveCompulsoryShare p | .waiveAccruedGains p | .ownInventory p | .rejectOffer p | .rejectGift p =>
    p.existsFor r.actor source now
  | .otherInventory p status => .all [
    .check "Es geht um eine Erbschaft des anderen Ehegatten" (r.isOther p.holder),
    p.existsFor p.holder source now,.deny (status.privateToOther p g)]
  | .transactWithOther other poolRelated => .all [
    .check "Das Rechtsgeschäft wird gegenüber dem anderen Ehegatten vorgenommen" (r.isOther other),
    fact source "Das Geschäft betrifft das bezeichnete Gesamtgut" poolRelated]
  | .sueOther lawsuit => .all [lawsuit.bound g source,
    .check "Gerichtliche Geltendmachung richtet sich gegen den anderen Ehegatten" (r.isOther lawsuit.defendant)]
  | .continueSuit suit => suit.eligible g r.actor
  | .sueThird lawsuit h => .all [
    .check "Die gerichtliche Geltendmachung richtet sich gegen eine dritte Person"
      (!lawsuit.defendant.isEmpty && !g.community.marriage.contains lawsuit.defendant),
    lawsuit.bound g source,h.links lawsuit g r.actor]
  | .opposeEnforcement docket concerns objection => .all [
    .check "Vollstreckungsvorgang ist bestimmt" !docket.isEmpty,
    fact source "Gerade dieser Vollstreckungsvorgang betrifft das Gesamtgut" concerns,
    fact source "Das gerichtlich geltend zu machende konkrete Widerspruchsrecht ist nach Vollstreckungsrecht geprüft" objection]
  | .conserve measure necessary urgent => .all [
    .check "Die konkrete Erhaltungsmaßnahme ist bezeichnet" !measure.isEmpty,
    fact source "Die Maßnahme ist zur Erhaltung des Gesamtguts erforderlich" necessary,
    fact source "Mit ihrem Aufschub ist Gefahr verbunden" urgent]

def IndividualReview.allowed (r : IndividualReview) : Guard := .all [r.baseline,r.fitted]

def IndividualReview.rules (r : IndividualReview) : List (Branch String) :=
  let label := r.id ++ " / " ++ r.actor
  let time := some r.management.community.reviewedAt
  let own := emit "einzelhandlung-ohne-mitwirkung-des-anderen-ehegatten" label
    ("Der Ehegatte kann den bezeichneten Vorgang ohne Mitwirkung des anderen Ehegatten vornehmen. Der Befund betrifft „"
      ++ r.affair.description ++ "“.") [individualSource,r.affair.source] r.allowed time
  match r.affair with
  | .otherInventory p status =>
    [own,emit "privater-nachlass-des-anderen-von-inventarbefugnis-ausgenommen" label
      "Der vorgegebene Inventarvorgang ist aufgrund der Zugehörigkeit der Erbschaft zum Vorbehalts- oder Sondergut des anderen Ehegatten ausgenommen."
      [privateInventorySource] (.all [r.baseline,.check "Betroffen ist die Erbschaft des anderen Ehegatten" (r.isOther p.holder),
        p.existsFor p.holder privateInventorySource r.management.community.reviewedAt,status.privateToOther p r.management]) time]
  | _ => [own]

end GermanLegalLean.BGB.CommunityJointIndividualPowers
