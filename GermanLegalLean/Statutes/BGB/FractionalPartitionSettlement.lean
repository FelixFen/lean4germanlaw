import GermanLegalLean.Statutes.BGB.FractionalPartitionDistribution

namespace GermanLegalLean.BGB.FractionalPartitionSettlement

open FractionalCommunity FractionalPartitionDemand FractionalPartitionDistribution
open FractionalCommunityTransactions (CommunityCharge)
open OwnershipProtectionAndCoownership (ShareRegistryEntry ShareSuccession SuccessionKind)
open PerformanceBreach (Occurrence Record)
open Obligations (Datum)
open Std.Internal (Rat mkRat)
open SuretyAgreement (fact gap)

abbrev commonDebtSource := "bgb.755.1.1.joint_charge_debt_may_be_satisfied_out_of_the_common_property"
abbrev coveringDebtSource := "bgb.755.1.1.joint_debt_incurred_to_pay_a_common_charge_may_be_satisfied_out_of_common_property"
abbrev successorShareSource := "bgb.755.2.1.claim_may_also_be_raised_against_particular_successors"
abbrev saleForDebtSource := "bgb.755.3.1.sell_under_753_only_as_far_as_needed_to_satisfy_the_debt"
abbrev individualDebtSource := "bgb.756.1.member_claim_against_member_is_satisfied_out_of_the_debtors_share"
abbrev referredEffectsSource := "bgb.756.2.section_755_2_and_3_apply_to_a_members_debt"
abbrev allocationWarrantySource := "bgb.757.1.each_other_participant_warrants_as_seller_according_to_their_share"

structure PartitionProceeding where
  key : CommunityKey
  id : String
  began : Occurrence
  reviewedAt : Tick
  proceedingBelongsToThisPartition : Evidence := .unknown
  deriving Repr

def PartitionProceeding.isEngaged (case : PartitionProceeding) (community : Community)
    (regime : StatutoryReview) (source : String) : Guard := .all [
  regime.fractionalRegime community .dissolution,
  .check "Aufhebungsverfahren betrifft genau die Gemeinschaft zum Stichtag"
    (case.key == community.key && case.reviewedAt == community.asOf && !case.id.isEmpty && !case.began.name.isEmpty),
  case.began.observed case.reviewedAt "Aufhebung der konkreten Gemeinschaft ist in Gang gesetzt" [source],
  fact source "Die Prüfungsfrage stellt sich im Zuge dieser Aufhebung der Gemeinschaft"
    case.proceedingBelongsToThisPartition]

structure OutstandingDebt where
  id : String
  onBehalfOf : String
  existsInThisSettlement : Evidence := .unknown
  asOf : Tick
  balance : Datum Nat
  currency : String
  deriving Repr

def OutstandingDebt.present (debt : OutstandingDebt) (case : PartitionProceeding) (source : String) : Guard := .all [
  .check "Forderung, Gläubiger und der für die Aufhebung festgestellte Forderungsstand sind bezeichnet"
    (!debt.id.isEmpty && !debt.onBehalfOf.isEmpty && debt.asOf == case.reviewedAt),
  fact source "Dieselbe festgestellte Schuld besteht für diese Aufhebung"
    (match debt.balance, debt.existsInThisSettlement with
    | .found 0, .yes => .disputed
    | _, evidence => evidence)]

def OutstandingDebt.withBalance (debt : OutstandingDebt) (source : String) (next : Nat → Guard) : Guard := .all [
  .check "Währung der offenen Schuld ist bezeichnet" !debt.currency.isEmpty,
  debt.balance.checked "Für diese Forderung nach festgestellten Zahlungen und sonstigen Erfüllungsvorgängen verbleibender Betrag" [source]
    (fun balance => .all [.check "Offener Betrag ist größer als null" (0 < balance), next balance])]

inductive JointDebtBasis where
  | directCharge (sameDebtAsCharge : Evidence)
  | financing (agreement : Occurrence) (incurredToDischargeThisCharge : Evidence)
  | outside | unknown | disputed
  deriving Repr

structure JointSettlement where
  proceeding : PartitionProceeding
  outstanding : OutstandingDebt
  originalJointDebtors : Community
  incurred : Occurrence
  jointLiabilityOfOriginalParticipants : Evidence := .unknown
  charge : CommunityCharge
  chargeSnapshot : Community
  expenseRegime : StatutoryReview
  basis : JointDebtBasis
  deriving Repr

def JointSettlement.chargeRoute (record : JointSettlement) : Guard := .all [
  .check "Last oder gemeinschaftlicher Aufwand gehört zu diesem Aufhebungsverfahren"
    (record.charge.key == record.proceeding.key && record.charge.reviewedAt ≤ record.proceeding.reviewedAt),
  .any (record.chargeSnapshot.members.map (record.charge.participantObligation record.chargeSnapshot record.expenseRegime)),
  match record.basis with
  | .directCharge same => fact commonDebtSource "Gesamtschuld ist genau die nach § 748 aufzuteilende Schuld" same
  | .financing entered use => .all [
    .check "Gesonderte Finanzierungsabrede ist genau der Begründung dieser Schuld zugeordnet"
      (!entered.name.isEmpty && entered.name == record.incurred.name && entered.atTime == record.incurred.atTime),
    entered.observed record.proceeding.reviewedAt "Zur Erfüllung des konkreten Aufwands eingegangene Verbindlichkeit" [coveringDebtSource],
    fact coveringDebtSource "Gesamtschuld wurde gerade zur Erfüllung der zugeordneten Verbindlichkeit aus § 748 eingegangen" use]
  | .outside => .bottom
  | .unknown => gap commonDebtSource "Zusammenhang der Gesamtschuld mit genau der zugeordneten gesetzlichen Kostenpflicht"
  | .disputed => fact commonDebtSource "Zusammenhang der Gesamtschuld mit der gesetzlichen Kostenpflicht ist streitig" .disputed]

def JointSettlement.mayRequireSatisfaction (record : JointSettlement) (request : MemberDemand)
    (community : Community) (regime : StatutoryReview) : Guard := .all [
  record.proceeding.isEngaged community regime commonDebtSource,
  request.scope community regime,
  record.outstanding.present record.proceeding commonDebtSource,
  .check "Die ursprüngliche Schuld ist den Beteiligten derselben Gemeinschaft bei ihrer Begründung zugeordnet"
    (record.originalJointDebtors.key == community.key && record.originalJointDebtors.asOf == record.incurred.atTime &&
      !record.incurred.name.isEmpty),
  record.originalJointDebtors.formed commonDebtSource,
  record.incurred.observed community.asOf "Begründung der konkret geprüften Gesamtschuld" [commonDebtSource],
  fact commonDebtSource "Die ursprünglichen Beteiligten haften für genau diese Verbindlichkeit als Gesamtschuldner"
    record.jointLiabilityOfOriginalParticipants,
  record.chargeRoute]

structure SeparateSettlement where
  proceeding : PartitionProceeding
  outstanding : OutstandingDebt
  participantDebtor : String
  outstandingAgainstThatParticipant : Evidence := .unknown
  claimBasedOnThisCommunity : Evidence := .unknown
  debtorAvailablePart : Datum Nat
  deriving Repr

def SeparateSettlement.claim (record : SeparateSettlement) (request : MemberDemand)
    (community : Community) (regime : StatutoryReview) : Guard := .all [
  record.proceeding.isEngaged community regime individualDebtSource,
  request.scope community regime,
  record.outstanding.present record.proceeding individualDebtSource,
  .check "Konkret festgestellter Gläubiger ist ein anderer Teilhaber als der Schuldner"
    (record.outstanding.onBehalfOf == request.participant && request.participant != record.participantDebtor),
  fact individualDebtSource "Die ausgewiesene Forderung richtet sich tatsächlich gegen diesen Teilhaber"
    record.outstandingAgainstThatParticipant,
  fact individualDebtSource "Die konkret zu berichtigende Forderung gründet sich auf diese Gemeinschaft"
    record.claimBasedOnThisCommunity]

def SeparateSettlement.mayRequireSatisfaction (record : SeparateSettlement) (request : MemberDemand)
    (community : Community) (regime : StatutoryReview) : Guard := .all [
  record.claim request community regime,community.membership record.participantDebtor individualDebtSource]

def SeparateSettlement.appliedFromTheDebtorsPart (record : SeparateSettlement) (request : MemberDemand)
    (community : Community) (regime : StatutoryReview) (next : Nat → Guard) : Guard := .all [
  record.mayRequireSatisfaction request community regime,
  record.outstanding.withBalance individualDebtSource fun owed =>
    record.debtorAvailablePart.checked "Wert des dem Schuldner nach den einschlägigen Vorabpositionen zufallenden Teils"
      [individualDebtSource] (fun available => next (min owed available))]

inductive PartitionDebtKind where
  | jointDebt | participantDebt
  deriving BEq, Repr

structure SuccessorDebtRegister where
  succession : ShareSuccession
  claim : String
  claimant : String
  kind : PartitionDebtKind
  registry : Record ShareRegistryEntry
  deriving Repr

inductive DebtSuccessorKind where
  | nonLand (section1010DoesNotApply : Evidence)
  | registeredLand (register : SuccessorDebtRegister)
  | unknown | disputed
  deriving Repr

structure SettlementSuccessor where
  previous : Community
  current : Community
  originalHolder : String
  successor : String
  affectedShare : String
  reached : Occurrence
  succession : SuccessionKind
  exactShareAcquired : Evidence := .unknown
  property : DebtSuccessorKind
  deriving Repr

def SettlementSuccessor.scope (f : SettlementSuccessor) (claim : String) (claimant : String) (kind : PartitionDebtKind)
    (prior current : StatutoryReview) (source : String) : Guard := .all [
  prior.fractionalRegime f.previous .dissolution, current.fractionalRegime f.current .dissolution,
  .check "Abrechnungsanspruch wird gegen die konkrete Sondernachfolgerin derselben Gemeinschaft verfolgt"
    (f.previous.key == f.current.key && !claim.isEmpty && !f.affectedShare.isEmpty && !f.reached.name.isEmpty &&
      f.originalHolder != f.successor && claimant != f.originalHolder && claimant != f.successor && f.previous.asOf < f.reached.atTime),
  f.previous.membership f.originalHolder source,
  f.current.membership f.successor source,
  f.previous.identifiedShare f.originalHolder f.affectedShare source,
  f.current.identifiedShare f.successor f.affectedShare source,
  f.reached.observed f.current.asOf "Konkreter Rechtsübergang am betroffenen Anteil" [source],
  fact source "Die konkrete Rechtsnachfolge betrifft genau den bezeichneten Anteil" f.exactShareAcquired,
  fact source "Es handelt sich um Sondernachfolge" f.succession.isParticular,
  match f.property with
  | .nonLand excluded => .all [
    fact source "Ein Grundbucherfordernis nach § 1010 Abs. 2 erfasst diesen Anteilsübergang nicht" excluded,
    match f.previous.title with
    | .jointlyHeldRight _ => .top
    | .coownership former => .deny (former.thing.isKind .land source)]
  | .registeredLand file => .all [
    (match f.previous.title, f.current.title with
      | .coownership old, .coownership new => .all [old.thing.isKind .land source,new.thing.isKind .land source]
      | _, _ => gap source "Grundstücksmiteigentum von Vorgänger und Sondernachfolger ist zuzuordnen"),
    .check "Grundbuchakte gehört zur selben Forderung und Sondernachfolge in genau diesem Anteil"
      (file.claim == claim && file.claimant == claimant && file.succession.parcel == f.current.key.subject &&
        file.succession.share == f.affectedShare && file.succession.predecessor == f.originalHolder &&
        file.succession.successor == f.successor && file.succession.transfer.name == f.reached.name &&
        file.succession.transfer.atTime == f.reached.atTime && file.succession.reviewTime == f.current.asOf &&
        file.succession.previous.asOf == f.previous.asOf && file.kind == kind),
    file.succession.scope source,
    file.succession.registeredAt file.registry (.partitionClaim claim) f.current.asOf OwnershipProtectionAndCoownership.successorDebtsSource]
  | .unknown => gap source "Grundstücksbezug und gegebenenfalls Grundbucheintragung des konkreten Anspruchs"
  | .disputed => fact source "Grundbucherfordernis des Anspruchs ist streitig" .disputed]

def JointSettlement.againstSuccessor (record : JointSettlement) (f : SettlementSuccessor) (request : MemberDemand)
    (prior current : StatutoryReview) : Guard := .all [
  record.mayRequireSatisfaction request f.current current,
  f.scope record.outstanding.id request.participant .jointDebt prior current successorShareSource]

def SeparateSettlement.againstSuccessor (record : SeparateSettlement) (f : SettlementSuccessor) (request : MemberDemand)
    (prior current : StatutoryReview) : Guard := .all [
  record.claim request f.current current,
  .check "Die gemeinschaftsbezogene Forderung betraf den tatsächlichen Vorgänger"
    (record.participantDebtor == f.originalHolder),
  f.scope record.outstanding.id request.participant .participantDebt prior current referredEffectsSource]

structure DebtSaleNeed where
  proceedingId : String
  debtId : String
  community : CommunityKey
  atTime : Tick
  fundsAlreadyAvailable : Datum Nat
  currency : String
  cashAndOtherMeansReviewed : Evidence := .unknown
  reviewedSaleExtentMatchesShortfall : Evidence := .unknown
  basis : SaleBasis
  procedure : SaleProcedure
  deriving Repr

def DebtSaleNeed.underSection753 (need : DebtSaleNeed) (proceeding : PartitionProceeding) (debt : OutstandingDebt)
    (source : String) (next : Nat → Guard) : Guard := .all [
  .check "Veräußerungsgrund, Schuld, Aufhebung und gegenwärtig verfügbares Vermögen gehören zusammen"
    (need.proceedingId == proceeding.id && need.debtId == debt.id && need.community == proceeding.key &&
      need.basis.sale.key == proceeding.key && need.basis.sale.atTime == proceeding.reviewedAt &&
      need.atTime == proceeding.reviewedAt && need.currency == debt.currency && !need.currency.isEmpty),
  fact source "Die ohne Verkauf verfügbaren Mittel für genau diese Berichtigung sind vollständig geprüft"
    need.cashAndOtherMeansReviewed,
  fact source "Die in dieser Akte benannte Veräußerung ist auf den zur Berichtigung erforderlichen Umfang beschränkt"
    need.reviewedSaleExtentMatchesShortfall,
  need.basis.sale.procedureFor need.procedure need.basis.communityAtDecision need.basis.regimeAtDecision,
  debt.withBalance source fun outstanding =>
    need.fundsAlreadyAvailable.checked "Für diese Verbindlichkeit ohne Verkauf verfügbare Mittel" [source] fun covered =>
      .all [.check "Der erforderliche Verkaufsumfang ist positiv, weil verfügbare Mittel unter der Restschuld liegen"
          (covered < outstanding), next (outstanding - covered)]]

def JointSettlement.requiresSale (record : JointSettlement) (need : DebtSaleNeed) (request : MemberDemand)
    (community : Community) (regime : StatutoryReview) (next : Nat → Guard) : Guard := .all [
  record.mayRequireSatisfaction request community regime,
  need.underSection753 record.proceeding record.outstanding saleForDebtSource next]

structure DebtorsShareSale where
  need : DebtSaleNeed
  debtor : String
  proceedsAllocatedToThisDebtorsPart : Evidence := .unknown
  deriving Repr

def SeparateSettlement.requiresSale (record : SeparateSettlement) (sale : DebtorsShareSale) (request : MemberDemand)
    (community : Community) (regime : StatutoryReview) (next : Nat → Guard) : Guard := .all [
  record.mayRequireSatisfaction request community regime,
  .check "Verwertung und Berichtigung betreffen denselben Schuldnerteil" (sale.debtor == record.participantDebtor),
  fact referredEffectsSource "Dieser Gegenstand oder der vorgesehene Erlösteil kann diesem Schuldnerteil für die Berichtigung rechtlich zugerechnet werden"
    sale.proceedsAllocatedToThisDebtorsPart,
  record.debtorAvailablePart.checked "Zur Berichtigung rechtlich verfügbarer Teil des Schuldners" [referredEffectsSource] fun cap =>
    record.outstanding.withBalance individualDebtSource fun owed =>
      let boundedDebt := {record.outstanding with balance := .found (min cap owed)}
      sale.need.underSection753 record.proceeding boundedDebt referredEffectsSource next]

inductive AllocationDefect where
  | defectOfTitle (legallyDetermined : Evidence)
  | physicalDefect (legallyDetermined : Evidence)
  | noDefect (legallyDetermined : Evidence)
  | unknown | disputed
  deriving Repr

def AllocationDefect.qualifies (defect : AllocationDefect) : Guard :=
  match defect with
  | .defectOfTitle e => fact allocationWarrantySource "Der zugeteilte Gegenstand hat den konkret bezeichneten Rechtsmangel" e
  | .physicalDefect e => fact allocationWarrantySource "Der zugeteilte Gegenstand hat den konkret bezeichneten Sachmangel" e
  | .noDefect e => fact allocationWarrantySource "Ein einschlägiger Sach- oder Rechtsmangel ist festgestellt" (uncertainCompleteness e)
  | .unknown => gap allocationWarrantySource "Konkreter Sach- oder Rechtsmangel des zugeteilten Gegenstands"
  | .disputed => fact allocationWarrantySource "Mangel des zugeteilten Gegenstands ist streitig" .disputed

structure AllocatedObject where
  proceeding : PartitionProceeding
  asset : String
  recipient : String
  allocated : Occurrence
  actuallyAllocatedUnderThisPartition : Evidence := .unknown
  defectId : String
  defect : AllocationDefect
  shareDate : Datum Tick
  deriving Repr

def AllocatedObject.warrantsAsSeller (record : AllocatedObject) (other : String) (atAllocation : Community)
    (regime : StatutoryReview) : Guard := .all [
  record.proceeding.isEngaged atAllocation regime allocationWarrantySource,
  .check "Zuteilung, einzelner Gegenstand, Empfänger und konkreter Mangel sind bestimmt"
    (!record.asset.isEmpty && !record.defectId.isEmpty && !record.allocated.name.isEmpty && other != record.recipient &&
      record.proceeding.began.atTime ≤ record.allocated.atTime && record.allocated.atTime == atAllocation.asOf),
  record.allocated.observed atAllocation.asOf "Zuteilung gerade dieses Gegenstands an den anderen Teilhaber" [allocationWarrantySource],
  atAllocation.membership record.recipient allocationWarrantySource,
  atAllocation.membership other allocationWarrantySource,
  fact allocationWarrantySource "Der bezeichnete Gegenstand ist bei der Aufhebung dieser Gemeinschaft zugeteilt worden"
    record.actuallyAllocatedUnderThisPartition,
  record.defect.qualifies]

def AllocatedObject.warrantyRatio (record : AllocatedObject) (other : String) (atAllocation shareSnapshot : Community)
    (regime allocationRegime : StatutoryReview) (ratios : ShareReview) (next : Rat → Guard) : Guard := .all [
  record.warrantsAsSeller other atAllocation regime,
  record.shareDate.checked "Rechtlich maßgeblicher Zeitpunkt der Gewährleistungsquote" [allocationWarrantySource] fun date =>
    .all [.check "Anteile sind für dieselbe Gemeinschaft am maßgeblichen Zeitpunkt belegt"
        (date == shareSnapshot.asOf && shareSnapshot.key == atAllocation.key),
      (ratios.apportioned shareSnapshot allocationRegime other).checked "Individuelle Quote der Gewährleistung" [allocationWarrantySource] next]]

end GermanLegalLean.BGB.FractionalPartitionSettlement
