import GermanLegalLean.Statutes.BGB.OwnershipProtectionAndCoownership
import GermanLegalLean.Statutes.BGB.PaidBusinessManagement
import GermanLegalLean.Statutes.BGB.SuretyAgreement
import GermanLegalLean.Statutes.BGB.CaseEvidence

namespace GermanLegalLean.BGB.FractionalCommunity

open Std.Internal (Rat mkRat)
open OwnershipProtectionAndCoownership (FractionalOwnership)
open Obligations (Datum)
open PerformanceBreach (Occurrence)
open SuretyAgreement (fact gap)

abbrev applicationSource := "bgb.741.1.rules_apply_to_jointly_held_rights_subject_to_other_statutory_rules"
abbrev equalSource := "bgb.742.1.equal_shares_apply_in_doubt"
abbrev fruitsSource := "bgb.743.1.1.fruits_are_apportioned_according_to_each_share"
abbrev compatibleUseSource := "bgb.743.2.1.individual_use_may_not_impair_other_participants_use"

structure CommunityKey where
  right : String
  subject : String
  deriving BEq, Repr

inductive CommunityTitle where
  | jointlyHeldRight (titleEstablished : Evidence)
  | coownership (ownership : FractionalOwnership)
  deriving Repr

structure Community where
  key : CommunityKey
  asOf : Tick
  members : List String
  title : CommunityTitle
  rosterComplete : Evidence := .unknown
  deriving Repr

def Community.membership (community : Community) (member source : String) : Guard :=
  fact source ("Anteil an der Gemeinschaft am maßgeblichen Zeitpunkt für " ++ member)
    (if member.isEmpty then .disputed
     else if community.members.contains member then .yes
     else match community.rosterComplete with
     | .yes => .no | .disputed => .disputed | _ => .unknown)

def Community.identifiedShare (community : Community) (member share source : String) : Guard :=
  match community.title with
  | .jointlyHeldRight _ => .top
  | .coownership ownership =>
    let records := ownership.owners.filter (·.id == share)
    let otherHolders := records.any fun record => record.person != member && record.known
    let thisHolder := records.foldl (fun evidence record =>
      if record.person == member then CaseEvidence.merge evidence record.legallyHeldAtSnapshot else evidence) .unknown
    if thisHolder == .disputed || (thisHolder == .yes && otherHolders) then
      fact source "Inhaberschaft des konkret bezeichneten Anteils ist widersprüchlich belegt" .disputed
    else if otherHolders then
      .deny (fact source "Der bezeichnete Anteil steht im geprüften Zeitpunkt einem anderen Inhaber zu" .yes)
    else if thisHolder == .no then
      fact source "Der bezeichnete Anteil steht dieser Person am Stichtag zu" .no
    else ownership.shareGuard member share source

def Community.formed (community : Community) (source : String) : Guard :=
  .all [
    .check "Gemeinschaftliches Recht, Gegenstand und mindestens zwei verschiedene Teilhaber sind bezeichnet"
      (!community.key.right.isEmpty && !community.key.subject.isEmpty &&
        !(community.members.any String.isEmpty) && 2 ≤ community.members.length &&
        community.members.length == community.members.eraseDups.length),
    match community.title with
    | .jointlyHeldRight proof => fact source "Das konkrete Recht besteht gemeinschaftlich für die bezeichneten Teilhaber" proof
    | .coownership file => .all [file.scope,
        .check "Die nachgewiesenen Miteigentümer betreffen dieselbe Sache und denselben Bewertungsstichtag"
          (file.thing.id == community.key.subject && file.asOf == community.asOf &&
            file.members.length == community.members.length && community.members.all file.members.contains)]]

inductive CommunityIssue where
  | shareSize | fruits | personalUse | management | succession | disposal | expenses | dissolution
  deriving BEq, Repr

structure StatutoryReview where
  key : CommunityKey
  atTime : Tick
  issue : CommunityIssue
  substitutingStatutoryRuleApplies : Evidence := .unknown
  legalProvision : String := ""
  deriving Repr

def StatutoryReview.fractionalRegime (review : StatutoryReview) (community : Community) (issue : CommunityIssue) : Guard :=
  if review.key != community.key || review.atTime != community.asOf || review.issue != issue then
    gap applicationSource "Teilhaberegel genau zur maßgeblichen Verwaltungs-, Nutzungs- oder Anteilsfrage"
  else .all [community.formed applicationSource,
    if review.substitutingStatutoryRuleApplies == .yes && review.legalProvision.isEmpty then
      gap applicationSource "Konkret bezeichnete anderweitige gesetzliche Regelung"
    else .deny (fact applicationSource "Eine anderweitige gesetzliche Regelung verdrängt die geprüfte Teilhaberegel in dieser Frage"
      review.substitutingStatutoryRuleApplies)]

structure RecordedShare where
  member : String
  proportion : Rat
  deriving Repr

inductive ShareAllocation where
  | specified (shares : List RecordedShare) (establishedInLaw : Evidence) (fullAllocation : Evidence)
  | equalInDoubt (expresslyNoDeterminateDifferentAllocation : Evidence)
  | unknown | disputed
  deriving Repr

structure ShareReview where
  key : CommunityKey
  atTime : Tick
  determination : ShareAllocation
  deriving Repr

def ShareReview.equality (review : ShareReview) (community : Community) (regime : StatutoryReview) : Guard :=
  if review.key != community.key || review.atTime != community.asOf then
    gap equalSource "Beurteilung der Anteile genau der bezeichneten Gemeinschaft am Stichtag"
  else .all [regime.fractionalRegime community .shareSize,
    match review.determination with
    | .equalInDoubt proof => fact equalSource "Nach der konkreten Anteilsprüfung steht keine abweichende Aufteilung fest" proof
    | .specified _ _ _ => .bottom
    | .unknown => gap equalSource "Anteilshöhe und Voraussetzungen der gesetzlichen Zweifelsregel"
    | .disputed => fact equalSource "Maßgebliche Anteilsverteilung ist streitig" .disputed]

private def ShareReview.knownAllocation (community : Community) (shares : List RecordedShare) (member : String)
    (complete : Evidence) : Datum Rat :=
  let names := shares.map (·.member)
  let total := shares.foldl (fun sum share => sum + share.proportion) (0 : Rat)
  let unquantifiedMembers := names.length < community.members.length
  if names.length != names.eraseDups.length || !(names.all community.members.contains) ||
      total > 1 || !(shares.all (fun share => 0 < share.proportion)) || complete == .disputed ||
      (unquantifiedMembers && total == 1) ||
      (!unquantifiedMembers && community.rosterComplete == .yes && total != 1) ||
      (complete == .yes && (unquantifiedMembers || total != 1)) then .disputed
  else match shares.find? (·.member == member) with
  | some share => .found share.proportion
  | none => .unknown

def ShareReview.apportioned (review : ShareReview) (community : Community) (regime : StatutoryReview)
    (member : String) : Datum Rat :=
  if review.key != community.key || review.atTime != community.asOf ||
      !(regime.fractionalRegime community .shareSize).established ||
      !(community.members.contains member) then .unknown
  else match review.determination with
  | .unknown => .unknown
  | .disputed => .disputed
  | .equalInDoubt clear =>
    if clear == .disputed || community.rosterComplete == .disputed then .disputed
    else if clear == .yes && community.rosterComplete == .yes then .found (mkRat 1 community.members.length)
    else .unknown
  | .specified shares legal complete =>
    if legal == .disputed then .disputed
    else if legal == .yes then ShareReview.knownAllocation community shares member complete else .unknown

structure CommonFruit where
  key : CommunityKey
  grossValue : Datum Nat
  currency : String
  arose : Occurrence
  reviewedAt : Tick
  legallyRelevantAllocationTime : Datum Tick
  fruitOfExactlyThisCommonObject : Evidence := .unknown
  deriving Repr

def CommonFruit.entitled (fruit : CommonFruit) (community : Community) (regime : StatutoryReview)
    (member : String) : Guard :=
  .all [regime.fractionalRegime community .fruits,
    .check "Die Frucht gehört zur geprüften Gemeinschaft" (fruit.key == community.key),
    community.membership member fruitsSource,
    match fruit.legallyRelevantAllocationTime with
    | .found t => .check "Anteile sind zum rechtlich erheblichen Verteilungszeitpunkt belegt"
        (t == community.asOf && t ≤ fruit.reviewedAt)
    | .unknown => gap fruitsSource "Für diese Frucht rechtlich maßgeblicher Zeitpunkt der Anteilsberechtigung"
    | .disputed => fact fruitsSource "Maßgeblicher Zeitpunkt der Fruchtberechtigung ist streitig" .disputed,
    .check "Die festgestellte Entstehung der konkreten Frucht ist bezeichnet" !fruit.arose.name.isEmpty,
    fruit.arose.observed fruit.reviewedAt "Festgestellte Entstehung einer Frucht aus dem gemeinschaftlichen Recht" [fruitsSource],
    fact fruitsSource "Die erlangte Frucht gehört sachlich zum konkret bezeichneten gemeinschaftlichen Gegenstand"
      fruit.fruitOfExactlyThisCommonObject]

def CommonFruit.amount (fruit : CommonFruit) (community : Community) (regime allocationRegime : StatutoryReview)
    (ratios : ShareReview) (member : String) : Datum Rat :=
  if !(fruit.entitled community regime member).established || fruit.currency.isEmpty then .unknown
  else match fruit.grossValue,ratios.apportioned community allocationRegime member with
  | .found value,.found proportion => .found (mkRat value 1 * proportion)
  | .disputed,_ | _,.disputed => .disputed
  | _,_ => .unknown

structure ContemporaneousUse where
  key : CommunityKey
  member : String
  use : String
  examinedAt : Tick
  interferesWithOtherParticipantsUse : Evidence := .unknown
  deriving Repr

def ContemporaneousUse.permitted (use : ContemporaneousUse) (community : Community) (regime : StatutoryReview) : Guard :=
  if use.key != community.key || use.examinedAt != community.asOf then
    gap compatibleUseSource "Gebrauch des konkreten Gegenstands gerade im geprüften Zeitabschnitt"
  else .all [regime.fractionalRegime community .personalUse,
    .check "Der konkrete Gebrauch ist bezeichnet" !use.use.isEmpty,
    community.membership use.member compatibleUseSource,
    .deny (fact compatibleUseSource "Die konkrete Nutzung beeinträchtigt den Mitgebrauch anderer Teilhaber"
      use.interferesWithOtherParticipantsUse)]

end GermanLegalLean.BGB.FractionalCommunity
