import GermanLegalLean.Statutes.BGB.PartnershipLiquidationBasis
import GermanLegalLean.Statutes.BGB.PartnershipMemberContributions

namespace GermanLegalLean.BGB.PartnershipInternalScope

open PartnershipFormationAndSeat (Company Ref RegisterReview)
open PartnershipLiquidationBasis (MemberAt)
open PartnershipMemberContributions (ChapterProvision)
open PaidBusinessManagement (fact gap chronology)
open PerformanceBreach (Occurrence)

abbrev noAssetsSource := "bgb.740.1.1.internal-partnership-cannot-have-own-assets"
abbrev contractsSource := "bgb.740.2.1.section-708-applies-between-members"
abbrev contributionsSource := "bgb.740.2.1.section-709-applies-between-members"
abbrev contributionIncreaseSource := "bgb.740.2.1.section-710-applies-between-members"
abbrev interestsSource := "bgb.740.2.1.section-711-applies-between-members"
abbrev limitedRightsSource := "bgb.740.2.1.section-711a-applies-between-members"
abbrev changesSource := "bgb.740.2.1.section-712-applies-between-members"
abbrev resolutionsSource := "bgb.740.2.1.section-714-applies-between-members"
abbrev managementSource := "bgb.740.2.1.section-715-applies-between-members"
abbrev emergenciesSource := "bgb.740.2.1.section-715a-applies-between-members"
abbrev reimbursementSource := "bgb.740.2.1.section-716-applies-between-members"
abbrev informationSource := "bgb.740.2.1.section-717-paragraph-1-applies-between-members"
abbrev annualBalanceSource := "bgb.740.2.1.section-718-applies-between-members"

structure InternalContext where
  ref : Ref
  reviewedAt : Tick
  registration : RegisterReview
  thisIsStillPreciselyAnInternalAssociation : Evidence := .unknown
  applicableCurrentBgbVersion : Evidence := .unknown
  deriving Repr

def InternalContext.applies (i : InternalContext) (c : Company) (atTime : Tick) (source : String) : Guard :=
  if i.ref != c.formation.ref || i.reviewedAt != atTime then gap source "Innenvereinbarung oder Rechtsstand gehört nicht derselben Gesellschaft im konkret geprüften Zeitraum an"
  else
    let internal := c.internalOnly atTime
    let registered := i.registration.activeAt c.formation .society atTime source
    if registered.established && internal.established then
      fact source "Der vorgelegte Nachweis ausschließlicher Innenform kollidiert mit der für diese Gesellschaft wirksamen Eintragung" .disputed
    else .all [internal,.deny registered,
      fact source "Die Gesellschaft ordnet im konkret geprüften Sachverhalt weiterhin nur das Rechtsverhältnis zwischen den Gesellschaftern"
        i.thisIsStillPreciselyAnInternalAssociation,
      fact source "Die gepinnte geltende Fassung ist auf diesen Innenvorgang anwendbar" i.applicableCurrentBgbVersion]

def InternalContext.lacksOwnAssets (i : InternalContext) (c : Company) : Guard := i.applies c i.reviewedAt noAssetsSource

inductive Holding where
  | claimedCompanyOwnership
  | fractional (parties : List String) (legallyEstablishedFractionalEntitlement : Evidence)
  | trusteeship (trustee : String) (beneficiaries : List String) (trusteesTitleAndAgreementEstablished : Evidence)
  | individual (person : String) (legallyEstablishedExclusiveOwnership : Evidence)
  | unknown | disputed
  deriving Repr

structure AssetAssignment where
  context : InternalContext
  subject : String
  recorded : Occurrence
  holder : Holding
  deriving Repr

def AssetAssignment.qualifiesAsOwnCompanyAsset (a : AssetAssignment) (c : Company) : Guard :=
  let legalForm := a.context.lacksOwnAssets c
  if legalForm.established false then gap noAssetsSource "Die rechtliche Vermögenszuordnung außerhalb der Innengesellschaft bleibt eine eigene Prüfung"
  else .all [
    .check "Individuell geprüfter Gegenstand ist bestimmt" (!a.subject.isEmpty && !a.recorded.name.isEmpty),
    a.recorded.observed a.context.reviewedAt "Sachverhalt zu diesem konkret bezeichneten Gegenstand ist tatsächlich festgestellt" [noAssetsSource],
    chronology noAssetsSource [c.formation.founded,a.recorded],.deny legalForm]

def AssetAssignment.withPrivateOwner (a : AssetAssignment) (c : Company) (person : String) : Guard := .all [
  a.context.lacksOwnAssets c,
  .check "Konkreter Gegenstand und gefragte Person sind eindeutig bestimmt" (!a.subject.isEmpty && !a.recorded.name.isEmpty && !person.isEmpty),
  a.recorded.observed a.context.reviewedAt "Konkreter Gegenstand und der Beleg seiner privaten Zuordnung sind tatsächlich erfasst" [noAssetsSource],
  chronology noAssetsSource [c.formation.founded,a.recorded],
  match a.holder with
  | .fractional members legal => .all [
    .check "Behaupteter Inhaber des Bruchteils gehört zum individuell bestimmten Inhaberkreis" (members.contains person),
    fact noAssetsSource "An genau diesem Gegenstand sind solche rechtlich bestätigten Bruchteilsrechte tatsächlich festgestellt" legal]
  | .trusteeship trustee beneficiaries legal => .all [
    .check "Der private Inhaber ist die konkret bestimmte treuhänderisch handelnde Person"
      (trustee == person && !beneficiaries.isEmpty),
    fact noAssetsSource "Private Inhaberschaft sowie rechtlich wirksames Treuhandverhältnis sind für diesen Gegenstand bewiesen" legal]
  | .individual owner legal => .all [
    .check "Die gesuchte Person ist für diesen Gegenstand als privater Inhaber bezeichnet" (owner == person),
    fact noAssetsSource "Private Inhaberschaft ist für diesen Gegenstand bewiesen" legal]
  | .claimedCompanyOwnership | .unknown => gap noAssetsSource "Private Zuordnung ist für genau diesen Gegenstand noch festzustellen"
  | .disputed => fact noAssetsSource "Private Zuordnung dieses Gegenstands ist streitig" .disputed]

def internalReferenceSource : ChapterProvision → Option String
  | .section708 => some contractsSource | .section709 => some contributionsSource | .section710 => some contributionIncreaseSource
  | .section711 => some interestsSource | .section711a => some limitedRightsSource | .section712 => some changesSource
  | .section714 => some resolutionsSource | .section715 => some managementSource | .section715a => some emergenciesSource
  | .section716 => some reimbursementSource | .section717Paragraph1 => some informationSource | .section718 => some annualBalanceSource
  | .section712a | .section713 | .section715b | .section717Remaining => none

structure InternalRelationship where
  context : InternalContext
  entitled : MemberAt
  otherParticipant : MemberAt
  question : String
  concernsOnlyTheirInternalRelationship : Evidence := .unknown
  deriving Repr

def InternalRelationship.corresponding (r : InternalRelationship) (c : Company) (q : ChapterProvision) : Guard :=
  match internalReferenceSource q with
  | none => .check "Die begehrte Vorschrift ist durch § 740 Absatz 2 für dieses Innenverhältnis nicht aufgenommen" false
  | some source => .all [
    r.context.applies c r.context.reviewedAt source,
    r.entitled.atMarker c r.context.reviewedAt source,r.otherParticipant.atMarker c r.context.reviewedAt source,
    .check "Rechtlich betroffene Gesellschafter und abgegrenzte Innenfrage sind einzeln bezeichnet"
      (!r.question.isEmpty && r.entitled.person != r.otherParticipant.person),
    fact source "Die Frage betrifft genau die Rechtsbeziehungen dieser Gesellschafter untereinander" r.concernsOnlyTheirInternalRelationship]

end GermanLegalLean.BGB.PartnershipInternalScope
