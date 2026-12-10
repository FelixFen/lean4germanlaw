import GermanLegalLean.Statutes.BGB.RelativePriority
import GermanLegalLean.Statutes.BGB.PostDivorceRanking

namespace GermanLegalLean.BGB.RelativeSpouseRanking

open FamilySupport RelativeSupport
open RelativePriority (FamilyClaim PursuitObstacle Payment Assertion)
open PostDivorceRanking (Rank Relation)
open KinshipAndParentage (Event)

abbrev spouseSource := "bgb.1608.1.1.current-spouse-priority-before-the-claimants-relatives"
abbrev relativeSource := "bgb.1608.1.2.relative-priority-to-extent-spouse-cannot-pay-without-own-risk"
abbrev pursuitSource := "bgb.1608.1.3.corresponding-replacement-for-domestic-pursuit-obstacle"
abbrev transitionSource := "bgb.1608.1.3.corresponding-transfer-in-the-scope-of-actual-replacement-payment"
abbrev detrimentSource := "bgb.1608.1.3.corresponding-ban-on-detrimental-enforcement"
abbrev partnershipSource := "bgb.1608.1.4.current-registered-partner-treated-as-spouse"
abbrev rankingSource := "bgb.1609.1.priority-among-several-maintenance-creditors-where-debtor-cannot-pay-all"
abbrev rank1Source := "bgb.1609.1.1.minors-and-legally-equivalent-adult-children"
abbrev rank2Source := "bgb.1609.1.2.parents-with-care-maintenance-or-spouses-with-long-marriage"
abbrev rank2FactorsSource := "bgb.1609.1.2.consider-disadvantages-under-1578b-when-assessing-long-marriage"
abbrev rank3Source := "bgb.1609.1.3.other-current-and-former-spouses"
abbrev rank4Source := "bgb.1609.1.4.other-children"
abbrev rank5Source := "bgb.1609.1.5.grandchildren-and-further-descendants"
abbrev rank6Source := "bgb.1609.1.6.parents"
abbrev rank7Source := "bgb.1609.1.7.further-ascendants-nearer-degrees-first"

inductive UnionKind where
  | marriage | registeredPartnership
  deriving Repr, BEq

structure PresentUnion where
  review : Review
  kind : UnionKind
  union : MarriageImpediments.Key
  formed : Event
  legallyQualifiedAndStillExistsAtTheClaimedTime : Evidence := .unknown
  deriving Repr

def PresentUnion.scope (s : PresentUnion) : Guard := .all [
  s.review.bound spouseSource,
  .check "Die konkret bestehende Ehe oder Lebenspartnerschaft bindet beide Parteien des vorrangigen Unterhalts"
    (!s.union.marriage.isEmpty && s.union.contains s.review.key.creditor && s.union.contains s.review.key.debtor &&
      s.union.first != s.union.second),
  s.formed.byCutoff spouseSource "Die bezeichnete Verbindung war beim beanspruchten Unterhalt geschlossen" s.review.claimedAt,
  fact (if s.kind == .marriage then spouseSource else partnershipSource)
    "Die konkret bezeichnete Ehe oder gesetzlich zulässige Lebenspartnerschaft besteht zum maßgeblichen Unterhaltszeitpunkt"
    s.legallyQualifiedAndStillExistsAtTheClaimedTime]

structure SpousePriority where
  spousal : PresentUnion
  family : FamilyClaim
  spousalCapacity : CapacityReview
  confirmsSomeSpousalCapacityForThisShare : Evidence := .unknown
  confirmsSomeSpousalIncapacityForThisShare : Evidence := .unknown
  relativeAbleAndDutyForTheCorrespondingPortion : Evidence := .unknown
  oldAndNewObligationConcernTheSameNeedPart : Evidence := .unknown
  spouseOrPartnerHasAnOrdinaryStatutoryDutyForThisNeedPart : Evidence := .unknown
  deriving Repr

def SpousePriority.scope (s : SpousePriority) (source : String) : Guard :=
  let a := s.spousal.review
  let b := s.family.review
  if a.key.creditor != b.key.creditor || a.key.portion != b.key.portion || a.claimedAt != b.claimedAt ||
      a.key.debtor == b.key.debtor then
    gap source "Familien- und Partnerpflicht betreffen genau dieselbe bedürftige Person, Anspruchsposition und Zeit"
  else .all [s.spousal.scope,s.family.need.needy s.family.kinship b,
    fact source "Der bei dieser Priorität geprüfte Unterhaltspfad betrifft denselben rechtlich zu beurteilenden Bedarfsteil"
      s.oldAndNewObligationConcernTheSameNeedPart,
    fact source "Das konkrete eheliche oder partnerschaftliche Verhältnis begründet für diesen Bedarfsteil eine gesetzliche Unterhaltspflicht"
      s.spouseOrPartnerHasAnOrdinaryStatutoryDutyForThisNeedPart]

def SpousePriority.amounts (s : SpousePriority) : Option (Nat × Nat) := do
  let value ← s.family.need.shortfall s.family.kinship s.family.review
  let (found,available) := s.spousalCapacity.room s.spousal.review
  if found.established then some (min available value,value - available) else none

def SpousePriority.somePortion (s : SpousePriority) (isSpousal : Bool) : Guard :=
  let (source,external) := if isSpousal then (spouseSource,s.confirmsSomeSpousalCapacityForThisShare)
    else (relativeSource,s.confirmsSomeSpousalIncapacityForThisShare)
  let verbal := fact source "Ein positiver Teil ist im konkreten Leistungsumfang der entsprechenden gesetzlichen Vorrangrichtung zugeordnet" external
  .all [s.scope source,
    match s.amounts with
    | some n =>
      let shares := if isSpousal then n.1 else n.2
      if external == .disputed || (external == .yes && shares == 0) || (external == .no && 0 < shares) then
        fact source "Betragsakte und rechtliche Beurteilung ergeben für dieselbe Rangrichtung unterschiedliche Befunde" .disputed
      else .check s!"Die entsprechende Rangrichtung betrifft einen positiven Umfang von {shares} Cent" (0 < shares)
    | none => verbal]

def SpousePriority.relativeFirst (s : SpousePriority) : Guard := .all [s.somePortion false,
  fact relativeSource "Der konkrete Verwandte ist für diesen Umfang anderweitig leistungsfähig und gesetzlich unterhaltspflichtig"
    s.relativeAbleAndDutyForTheCorrespondingPortion]

def SpousePriority.replacement (s : SpousePriority) (o : PursuitObstacle) : Guard := .all [
  s.somePortion true,o.material s.spousal.review pursuitSource,
  fact pursuitSource "Der hier nachrangig betroffene Verwandte ist in genau diesem Ersatzumfang im Inland leistungsfähig und verpflichtet"
    s.relativeAbleAndDutyForTheCorrespondingPortion]

def SpousePriority.transfers (s : SpousePriority) (o : PursuitObstacle) (p : Payment) : Guard :=
  if p.person != s.family.review.key.debtor then gap transitionSource "Der tatsächlich Leistende ist der konkret ersatzpflichtige Verwandte"
  else .all [s.replacement o,p.forReview s.spousal.review transitionSource]

def SpousePriority.transferCents (s : SpousePriority) (o : PursuitObstacle) (p : Payment) : Option Nat := do
  if !(s.transfers o p).established then none else
    let n ← p.amountPaid
    let amount ← n.optional s.spousal.review transitionSource "Rechtlich dem Anspruch zugeordneter Betrag der Ersatzleistung"
    let original ← o.originalCents s.spousal.review transitionSource
    let ceiling := match s.amounts with | some portions => min original portions.1 | none => original
    some (min amount ceiling)

def SpousePriority.rules (s : SpousePriority) (o : Option PursuitObstacle := none) (p : Option Payment := none)
    (assertion : Option Assertion := none) : List (Branch String) :=
  let q := s.spousal.review.key.portion
  let t := some s.spousal.review.claimedAt
  let partner := if s.spousal.kind == .registeredPartnership then [partnershipSource] else []
  [emit "current-spouse-or-registered-partner-first-for-available-portion" q
    "Der Ehegatte oder rechtlich gleichgestellte Lebenspartner haftet im konkret tragbaren Umfang vor dem Verwandten."
    ([spouseSource] ++ partner) (s.somePortion true) t,
   emit "relative-first-for-unavailable-portion-of-spouse-capacity" q
    "Der Verwandte haftet im konkret nachgewiesenen Umfang fehlender Leistungsfähigkeit des Ehegatten oder Lebenspartners vorrangig."
    ([relativeSource] ++ partner) s.relativeFirst t] ++
  o.toList.flatMap (fun obstacle =>
    [emit "relative-replacement-for-obstructed-spousal-maintenance" q
      "Der gesetzlich zugeordnete Verwandte muss in diesem belegten Umfang wegen des inländischen Rechtsverfolgungshindernisses Ersatzunterhalt leisten."
      ([pursuitSource] ++ partner) (s.replacement obstacle) t] ++
    p.toList.flatMap (fun payment =>
      let transfer := s.transfers obstacle payment
      [emit "spousal-support-transferred-by-an-actual-relative-replacement-payment" q
        (match s.transferCents obstacle payment with
         | some amount => s!"Der Unterhaltsanspruch geht durch die belegte Leistung im Umfang von {amount} Cent auf den Verwandten über."
         | none => "Der Anspruchsübergang auf den Verwandten ist im Umfang der tatsächlichen zugeordneten Ersatzleistung zu prüfen.")
        ([transitionSource,pursuitSource] ++ partner) transfer payment.payment.time] ++
      assertion.toList.map (fun act =>
        emit "transferred-spousal-maintenance-not-asserted-to-the-recipients-detriment" q
          "Bei dieser Geltendmachung des übergegangenen Anspruchs bleibt das Benachteiligungsverbot gewahrt."
          ([detrimentSource,transitionSource] ++ partner)
          (.all [transfer,act.allowedAt payment s.spousal.review detrimentSource]) act.assertedAt.time)))

def statutoryRankSource : Rank → String
  | .priorityChild => rank1Source
  | .caregiverOrLongMarriage => rank2Source
  | .otherSpouse => rank3Source
  | .otherChild => rank4Source
  | .descendant => rank5Source
  | .parent => rank6Source
  | .ascendant _ => rank7Source

structure Candidate where
  claim : AtClaim
  relation : Relation
  concreteStatutorySupportRightForThisCreditorAndPart : Evidence := .unknown
  deriving Repr

def Candidate.visibleAt (a : Candidate) (r : Review) : Bool :=
  a.claim.key.debtor == r.key.debtor && a.claim.atTime == r.claimedAt &&
    !a.claim.key.creditor.isEmpty && a.claim.key.creditor != r.key.debtor &&
    !a.claim.key.caseId.isEmpty && !a.claim.key.portion.isEmpty

def Candidate.entitled (a : Candidate) (r : Review) : Guard :=
  if !a.visibleAt r then gap rankingSource "Die einzelne gesetzliche Anspruchsposition ist derselben verpflichteten Person und Leistungszeit zugeordnet"
  else fact rankingSource "Die betreffende Person ist kraft ihrer konkreten rechtlich nachgewiesenen Anspruchsposition unterhaltsberechtigt"
    a.concreteStatutorySupportRightForThisCreditorAndPart

structure RankingAmounts where
  totalAmountLegallyOwedToTheNecessaryGroup : Measured
  availableForThisComparableGroup : Measured
  deriving Repr

structure Ranking where
  context : AtClaim
  candidates : List Candidate
  enumerationOfRelevantRightsOfThisDebtorComplete : Evidence := .unknown
  statutoryInabilityToPayAllInThisGroup : Evidence := .unknown
  amounts : Option RankingAmounts := none
  deriving Repr

def Ranking.casesOf (a : Ranking) (r : Review) (person : String) : List Candidate :=
  a.candidates.filter (fun child => child.visibleAt r && child.claim.key.creditor == person)

def Ranking.sameClaimEntitlement (a : Ranking) (r : Review) (c : Candidate) : Guard :=
  let evidence := (a.casesOf r c.claim.key.creditor).filter (·.claim == c.claim)
  if evidence.any (fun f => f.concreteStatutorySupportRightForThisCreditorAndPart == .disputed) ||
      (evidence.any (fun f => (f.entitled r).established) && evidence.any (fun f => (f.entitled r).established false)) then
    fact rankingSource "Die Akten enthalten widersprechende rechtliche Feststellungen zum selben Unterhaltsanspruch" .disputed
  else c.entitled r

def Ranking.persons (a : Ranking) (r : Review) : List String :=
  ((a.candidates.filter (·.visibleAt r)).map (·.claim.key.creditor)).eraseDups

def Ranking.entitled (a : Ranking) (r : Review) (person : String) : Guard :=
  let coverage := match a.enumerationOfRelevantRightsOfThisDebtorComplete with
    | .yes => .check "Die für diese Person relevanten Ansprüche sind vollständig erfasst" false
    | .disputed => fact rankingSource "Vollständigkeit der Liste der Unterhaltsansprüche ist streitig" .disputed
    | _ => gap rankingSource "Weitere Unterhaltspositionen derselben Person können einschlägig sein"
  .any (((a.casesOf r person).map (a.sameClaimEntitlement r)) ++ [coverage])

def Ranking.lacking (a : Ranking) (r : Review) : Guard :=
  let verbal := fact rankingSource "Der konkret verpflichtete Schuldner kann nicht allen rechtlich zugeordneten Berechtigten Unterhalt gewähren"
    a.statutoryInabilityToPayAllInThisGroup
  match a.amounts with
  | some amounts =>
    let need := amounts.totalAmountLegallyOwedToTheNecessaryGroup.optional r rankingSource "Gesamter konkret geschuldeter Unterhalt der verglichenen Gruppe"
    let available := amounts.availableForThisComparableGroup.optional r rankingSource "Rechtlich verfügbare Mittel zur Deckung dieser gleichzeitigen Gruppe"
    match need,available with
    | some required,some has =>
      let insufficient := has < required
      if a.statutoryInabilityToPayAllInThisGroup == .disputed ||
          (a.statutoryInabilityToPayAllInThisGroup == .yes && !insufficient) ||
          (a.statutoryInabilityToPayAllInThisGroup == .no && insufficient) then
        fact rankingSource "Gesamtbedarf und festgestellte Leistungsfähigkeit widersprechen der sonstigen Einordnung derselben Unterhaltsgruppe" .disputed
      else .check "Die verfügbaren Mittel decken den rechtlich bestätigten Bedarf aller betroffenen Berechtigten gemeinsam nicht"
        insufficient
    | _,_ => verbal
  | none => verbal

def Ranking.multiple (a : Ranking) (r : Review) : Guard :=
  let persons := a.persons r
  let known := persons.filter (fun p => (a.entitled r p).established)
  if 2 ≤ known.length then .top
  else if persons.any (fun p => (a.entitled r p).gaps.any (·.evidence == .disputed)) then
    fact rankingSource "Die für mindestens zwei Berechtigte benötigten Feststellungen sind teilweise streitig" .disputed
  else if a.enumerationOfRelevantRightsOfThisDebtorComplete == .yes &&
      persons.all (fun p => (a.entitled r p).established || (a.entitled r p).established false) then
    .check "Mindestens zwei verschiedene konkrete Unterhaltsberechtigte müssen vorliegen" false
  else gap rankingSource "Mindestens zwei unterschiedliche konkret unterhaltsberechtigte Personen sind noch nicht abschließend festgestellt"

def Ranking.applies (a : Ranking) (r : Review) : Guard :=
  if !a.context.matches r then gap rankingSource "Der Rangvergleich gehört zum konkret bezeichneten Schuldner und Zeitpunkt"
  else .all [r.bound rankingSource,a.multiple r,a.lacking r]

def Ranking.rankFor (a : Ranking) (r : Review) (person : String) : Guard × Option Rank :=
  let base := Guard.all [a.applies r,a.entitled r person]
  let eligible := (a.casesOf r person).filter (fun f => (a.sameClaimEntitlement r f).established)
  let allRoutes := eligible.flatMap (fun f => f.relation.routes)
  let supported := allRoutes.filter (fun route => route.2.established)
  let unsettled := eligible.any (fun f => match f.relation with | .disputed => true | _ => false) ||
    allRoutes.any (fun route => route.2.gaps.any (·.evidence == .disputed))
  if unsettled then (.all [base,
      fact rankingSource "Die Beziehungsmerkmale für die konkrete gesetzliche Rangstufe sind widersprüchlich oder ausdrücklich streitig" .disputed],none)
  else
    match (supported.map (·.1)).eraseDups with
    | [] => (.all [base,.any ((allRoutes.map (·.2)) ++
        [gap rankingSource "Für diesen Berechtigten ist der konkrete Rang nach den gesetzlichen Merkmalen bestimmt"])],none)
    | [tier] =>
      let derivation := Guard.all [base,.any ((supported.filter (·.1 == tier)).map (·.2))]
      (derivation,if derivation.established then some tier else none)
    | _ => (.all [base,fact rankingSource "Für dieselbe Person sind gleichzeitig widersprechende Rangmerkmale belegt" .disputed],none)

def Ranking.precedes (a : Ranking) (r : Review) (first second : String) : Guard :=
  let (one,firstRank) := a.rankFor r first
  let (two,target) := a.rankFor r second
  .all [one,two,
    match firstRank,target with
    | some x,some y => .check "Der erste Berechtigte hat den gesetzlich vorrangigen Rang" (first != second && x.precedes y)
    | _,_ => gap rankingSource "Beide Rangstufen des konkret verglichenen Paars stehen fest"]

def Ranking.rules (a : Ranking) (r : Review) (comparison : Option (String × String) := none) : List (Branch String) :=
  let time := some r.claimedAt
  [emit "priority-statutory-rank-among-maintenance-recipients" r.key.debtor
    "Wegen gleichzeitig mehrerer Berechtigter und nicht ausreichender Leistungsfähigkeit ist die Rangfolge des § 1609 einschlägig."
    [rankingSource] (a.applies r) time] ++
  (a.persons r).map (fun person =>
    let (checked,rank) := a.rankFor r person
    let anchors := match rank with
      | some .caregiverOrLongMarriage => [rankingSource,rank2Source,rank2FactorsSource]
      | some tier => [rankingSource,statutoryRankSource tier]
      | none => [rankingSource]
    let msg := match rank with
      | some tier => s!"Die rechtlich zugeordnete Rangnummer dieser berechtigten Person ist {tier.number}."
      | none => "Die Rangzuordnung dieser Person wird im konkreten Unterhaltsvergleich geprüft."
    emit "specific-ranked-maintenance-creditor" person msg anchors checked time) ++
  comparison.toList.map (fun (first,second) =>
    let includesFurtherAscendants := match (a.rankFor r first).2,(a.rankFor r second).2 with
      | some (.ascendant _),some (.ascendant _) => true
      | _,_ => false
    emit "ranked-creditor-precedes-another" (first ++ " / " ++ second)
      (first ++ " geht im konkret geprüften Rangvergleich " ++ second ++ " vor.")
      (if includesFurtherAscendants then [rankingSource,rank7Source] else [rankingSource])
      (a.precedes r first second) time)

end GermanLegalLean.BGB.RelativeSpouseRanking
