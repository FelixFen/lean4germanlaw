import GermanLegalLean.Statutes.BGB.PostDivorceCare

namespace GermanLegalLean.BGB.PostDivorceRanking

open FamilySupport
open PostDivorceCare (Review)

abbrev rankingSource := "bgb.1582.1.apply-section-1609-for-post-divorce-maintenance-priority"
abbrev priorityChildrenSource := "bgb.1582.1.first-rank-of-minor-and-privileged-adult-children"
abbrev caregivingSource := "bgb.1582.1.second-rank-of-caregiving-parents-and-spouses-of-long-marriage"
abbrev spousalSource := "bgb.1582.1.third-rank-of-other-spouses-and-former-spouses"
abbrev otherChildrenSource := "bgb.1582.1.fourth-rank-of-other-children"
abbrev descendantsSource := "bgb.1582.1.fifth-rank-of-grandchildren-and-further-descendants"
abbrev parentsSource := "bgb.1582.1.sixth-rank-of-parents"
abbrev ascendantsSource := "bgb.1582.1.seventh-rank-of-further-ascendants-ordered-by-proximity"

inductive Rank where
  | priorityChild | caregiverOrLongMarriage | otherSpouse | otherChild | descendant | parent
  | ascendant (degree : Nat)
  deriving BEq, DecidableEq, Repr

def Rank.number : Rank → Nat
  | .priorityChild => 1
  | .caregiverOrLongMarriage => 2
  | .otherSpouse => 3
  | .otherChild => 4
  | .descendant => 5
  | .parent => 6
  | .ascendant _ => 7

def Rank.source : Rank → String
  | .priorityChild => priorityChildrenSource
  | .caregiverOrLongMarriage => caregivingSource
  | .otherSpouse => spousalSource
  | .otherChild => otherChildrenSource
  | .descendant => descendantsSource
  | .parent => parentsSource
  | .ascendant _ => ascendantsSource

def Rank.precedes (a b : Rank) : Bool :=
  if a.number != b.number then a.number < b.number
  else match a,b with
  | .ascendant first,.ascendant second => first < second
  | _,_ => false

def Rank.equalPriority (a b : Rank) : Bool := a == b

structure PrivilegedAge where
  attainedYears : Nat
  legallyCalculatedForThisIndividualAtThisDate : Evidence := .unknown
  unmarried : Evidence := .unknown
  livesInTheHouseholdOfAtLeastOneParent : Evidence := .unknown
  isInGeneralSchoolEducation : Evidence := .unknown
  deriving Repr

def PrivilegedAge.qualifies (a : PrivilegedAge) : Guard :=
  if a.legallyCalculatedForThisIndividualAtThisDate != .yes then
    fact priorityChildrenSource "Vollendete Lebensjahre sind bei dieser Person zum betreffenden Datum rechtlich festgestellt"
      (if a.legallyCalculatedForThisIndividualAtThisDate == .disputed then .disputed else .unknown)
  else .all [
    fact priorityChildrenSource "Vollendetes Lebensalter wurde rechtlich bestimmt" .yes,
    .any [
      .check "Das Kind ist minderjährig" (a.attainedYears < 18),
      .all [.check "Das volljährige Kind hat das 21. Lebensjahr noch nicht vollendet" (18 ≤ a.attainedYears && a.attainedYears < 21),
        fact priorityChildrenSource "Das volljährige Kind ist unverheiratet" a.unmarried,
        fact priorityChildrenSource "Das volljährige Kind lebt im Haushalt bei wenigstens einem Elternteil"
          a.livesInTheHouseholdOfAtLeastOneParent,
        fact priorityChildrenSource "Das volljährige Kind befindet sich in allgemeiner Schulausbildung"
          a.isInGeneralSchoolEducation]]]

structure CaregivingParent where
  relevantChild : String
  parentOfThisChild : Evidence := .unknown
  entitledDueToThisChildsCare : Evidence := .unknown
  wouldBeSoEntitledIfDivorced : Evidence := .unknown
  deriving Repr

def CaregivingParent.qualifies (p : CaregivingParent) : Guard := .all [
  (if p.relevantChild.isEmpty then gap caregivingSource "Das Kind, dessen Betreuung rechtlich maßgeblich ist, ist bezeichnet" else .top),
  fact caregivingSource "Die betreffende berechtigte Person ist Elternteil des konkret betreuten Kindes" p.parentOfThisChild,
  .any [
    fact caregivingSource "Dieser Elternteil ist wegen der Betreuung des Kindes unterhaltsberechtigt" p.entitledDueToThisChildsCare,
    fact caregivingSource "Dieser Elternteil wäre wegen der Betreuung des Kindes bei einer Scheidung unterhaltsberechtigt"
      p.wouldBeSoEntitledIfDivorced]]

structure LongMarriage where
  marriage : String
  lossOfOwnMaintenanceCapacityTakenIntoAccount : Evidence := .unknown
  childcareHouseholdAndEmploymentTakenIntoAccount : Evidence := .unknown
  durationLegallyLong : Evidence := .unknown
  deriving Repr

def LongMarriage.qualifies (a : LongMarriage) : Guard := .all [
  (if a.marriage.isEmpty then gap caregivingSource "Die konkret hinsichtlich ihrer Dauer geprüfte Ehe ist bezeichnet" else .top),
  fact caregivingSource "Die nach § 1578b Absatz 1 Satz 2 maßgeblichen Auswirkungen ehebedingter Nachteile wurden bei der Dauer berücksichtigt"
    (if a.lossOfOwnMaintenanceCapacityTakenIntoAccount == .no then .unknown else a.lossOfOwnMaintenanceCapacityTakenIntoAccount),
  fact caregivingSource "Betreuung, Haushaltsführung und Erwerb wurden als mögliche Wirkungen der Ehe nach § 1578b Absatz 1 Satz 3 berücksichtigt"
    (if a.childcareHouseholdAndEmploymentTakenIntoAccount == .no then .unknown else a.childcareHouseholdAndEmploymentTakenIntoAccount),
  fact caregivingSource "Die geprüfte Ehe ist unter den konkret erhobenen Umständen rechtlich von langer Dauer"
    (if a.lossOfOwnMaintenanceCapacityTakenIntoAccount == .yes && a.childcareHouseholdAndEmploymentTakenIntoAccount == .yes
      then a.durationLegallyLong else .unknown)]

structure SpousePriority where
  marriage : String
  former : Bool
  statusWithThisDebtorLegallyEstablished : Evidence := .unknown
  care : List CaregivingParent := []
  allRemainingCareBasedGroundsReviewed : Evidence := .unknown
  duration : LongMarriage
  deriving Repr

def SpousePriority.careGround (s : SpousePriority) (item : CaregivingParent) : Guard :=
  let results := (s.care.filter (·.relevantChild == item.relevantChild)).map CaregivingParent.qualifies
  if results.any (·.established) && results.any (·.established false) then
    fact caregivingSource "Gegenläufige Beurteilungen betreffen denselben Anspruch wegen der Betreuung desselben Kindes" .disputed
  else item.qualifies

def SpousePriority.secondRank (s : SpousePriority) : Guard :=
  .any ((s.care.map s.careGround) ++ [
    fact caregivingSource "Unterhaltsberechtigung aus einer anderen maßgeblichen Kinderbetreuung bleibt möglich"
      (absentEvidence s.allRemainingCareBasedGroundsReviewed),
    if s.duration.marriage == s.marriage then s.duration.qualifies
    else gap caregivingSource "Die geprüfte lange Ehedauer gehört genau zu dieser Ehe mit dem Verpflichteten"])

inductive Relation where
  | child (relationshipLegallyEstablished : Evidence) (age : PrivilegedAge)
  | spouse (particular : SpousePriority)
  | parentCare (particular : CaregivingParent)
  | furtherDescendant (degree : Nat) (relationshipLegallyEstablished : Evidence)
  | ascendant (degree : Nat) (relationshipLegallyEstablished : Evidence)
  | unknown | disputed
  deriving Repr

def Relation.routes : Relation → List (Rank × Guard)
  | .child childOf age =>
    let base := fact priorityChildrenSource "Das Kind ist rechtlich Kind des konkret bezeichneten Unterhaltsverpflichteten" childOf
    [(.priorityChild,.all [base,age.qualifies]),(.otherChild,.all [base,.deny age.qualifies])]
  | .spouse p =>
    let base := Guard.all [
      (if p.marriage.isEmpty then gap spousalSource "Die konkrete Ehe mit dem Unterhaltsverpflichteten ist bezeichnet" else .top),
      fact spousalSource "Die Person ist oder war aus der konkret zugeordneten Ehe mit genau diesem Unterhaltsverpflichteten verheiratet"
        p.statusWithThisDebtorLegallyEstablished]
    [(.caregiverOrLongMarriage,.all [base,p.secondRank]),(.otherSpouse,.all [base,.deny p.secondRank])]
  | .parentCare p => [(.caregiverOrLongMarriage,p.qualifies)]
  | .furtherDescendant degree related => [(.descendant,.all [
    .check "Die Person ist in mindestens zweitem Grad absteigend verwandt" (2 ≤ degree),
    fact descendantsSource "Das konkrete Verwandtschaftsverhältnis in absteigender Linie ist rechtlich bestätigt" related])]
  | .ascendant degree related =>
    if degree == 1 then [(.parent,fact parentsSource "Die Person ist rechtlich Elternteil des Verpflichteten" related)]
    else [(.ascendant degree,.all [
      .check "Es besteht ein rechtlich maßgeblicher Grad über das Elternverhältnis hinaus in aufsteigender Linie" (2 ≤ degree),
      fact ascendantsSource "Das konkrete Verwandtschaftsverhältnis in aufsteigender Linie ist rechtlich bestätigt" related])]
  | .unknown => []
  | .disputed => []

structure Candidate where
  person : String
  debtor : String
  assessedAt : Tick
  legallyEntitledToMaintenanceFromThisDebtorAtThisTime : Evidence := .unknown
  relation : Relation
  deriving Repr

def Candidate.bound (a : Candidate) (r : Review) : Guard :=
  if a.debtor != r.key.debtor || a.assessedAt != r.claimedAt then
    gap rankingSource "Anspruchsgrund, Schuldner und Unterhaltszeitpunkt gehören zum selben Rangvergleich"
  else .all [
    (if a.person.isEmpty then gap rankingSource "Unterhaltsberechtigte Person ist konkret bezeichnet" else .top),
    .check "Berechtigter und konkret verpflichtete Person sind verschieden" (a.person != a.debtor),
    fact rankingSource "Ein konkreter Unterhaltsanspruch dieser Person gegenüber demselben Verpflichteten ist zum selben Zeitpunkt nachgewiesen"
      a.legallyEntitledToMaintenanceFromThisDebtorAtThisTime]

def Candidate.assessedRank (a : Candidate) (r : Review) : Option Rank :=
  if !(a.bound r).established then none
  else (a.relation.routes.find? (fun (_,test) => test.established)).map (·.1)

def Candidate.isTargetFormerSpouse (a : Candidate) (r : Review) : Bool :=
  a.person == r.key.creditor && (a.bound r).established &&
  match a.relation with
  | .spouse p => p.former && p.marriage == r.key.marriage.marriage && p.statusWithThisDebtorLegallyEstablished == .yes
  | _ => false

structure Ranking where
  candidates : List Candidate
  allCompetingClaimantsReviewed : Evidence := .unknown
  unableToProvideTheAggregateOfTheseCurrentClaimsLegallyEstablished : Evidence := .unknown
  deriving Repr

def Ranking.belonging (f : Ranking) (r : Review) : List Candidate :=
  f.candidates.filter (fun a => a.debtor == r.key.debtor && a.assessedAt == r.claimedAt)

def Ranking.entitlement (f : Ranking) (person : String) (r : Review) : Guard :=
  let items := (f.belonging r).filter (·.person == person)
  let current := items.map (·.legallyEntitledToMaintenanceFromThisDebtorAtThisTime)
  if current.contains .disputed || (current.contains .yes && current.contains .no) then
    fact rankingSource "Unterhaltsberechtigung derselben Person gegenüber diesem Zahlungsverpflichteten ist streitig" .disputed
  else if items.isEmpty then gap rankingSource "Anspruchsberechtigung der konkret bezeichneten Person ist geklärt"
  else .any (items.map (·.bound r))

def Ranking.applies (f : Ranking) (r : Review) : Guard := .all [r.scope rankingSource,
  f.entitlement r.key.creditor r,
  (if (f.belonging r).any (·.isTargetFormerSpouse r) then .top
   else gap rankingSource "Der hier untersuchte unterhaltsberechtigte geschiedene Ehegatte ist in der Rangliste zugeordnet"),
  (let claims := ((f.belonging r).map (·.person)).eraseDups |>.map (f.entitlement · r)
   let known := claims.filter (·.established)
   if 2 ≤ known.length then .all (known ++ [.check "Mindestens zwei verschiedene gleichzeitig gegenüber demselben Schuldner Berechtigte sind belegt" true])
   else if claims.any (fun g => g.gaps.any (·.evidence == .disputed)) then
     fact rankingSource "Die im Mangelfall miteinander konkurrierenden Anspruchsberechtigungen sind streitig" .disputed
   else if f.allCompetingClaimantsReviewed == .yes && claims.all (fun g => g.established || g.established false) then
     .check "Mehrere anspruchsberechtigte Personen sind festgestellt" false
   else fact rankingSource "Weitere berechtigte Personen und ihre Ansprüche sind noch zu ermitteln"
     (if f.allCompetingClaimantsReviewed == .disputed then .disputed else .unknown)),
  fact rankingSource "Der konkret Verpflichtete kann die gleichzeitig geprüften gesetzlichen Ansprüche nicht alle vollständig erfüllen"
    f.unableToProvideTheAggregateOfTheseCurrentClaimsLegallyEstablished]

def Ranking.findRank (f : Ranking) (person : String) (r : Review) : Guard × Option Rank :=
  let forPerson := (f.belonging r).filter (·.person == person)
  let ranks := (forPerson.filterMap (·.assessedRank r)).eraseDups
  let eligibility := f.entitlement person r
  if !eligibility.established then (eligibility,none)
  else if forPerson.any (fun a => match a.relation with | .disputed => true | _ => false) then
    (fact rankingSource "Die rechtliche Beziehung derselben berechtigten Person ist streitig" .disputed,none)
  else match ranks with
  | [] => (gap rankingSource "Der einschlägige gesetzliche Rang der im konkreten Fall berechtigten Person bleibt offen",none)
  | [rank] =>
    let unqualified := forPerson.any (fun a =>
      !(a.bound r).established false && (a.assessedRank r).isNone)
    if unqualified && rank != .priorityChild then
      (gap rankingSource "Abweichend geprüfte Angaben zur Person lassen einen anderen gesetzlichen Rang möglich",none)
    else
      let witnesses := forPerson.filter (fun a => a.assessedRank r == some rank)
      let support := witnesses.map fun a =>
        Guard.all [a.bound r,.any ((a.relation.routes.filter (·.1 == rank)).map (·.2))]
      (.any support,some rank)
  | _ => (fact rankingSource "Mehrere kraft widersprechender Angaben gestützte Ränge betreffen dieselbe Person" .disputed,none)

def Ranking.precedence (f : Ranking) (a b : String) (r : Review) : Guard := .all [
  f.applies r,
  .check "Verglichen werden zwei unterschiedliche Personen der konkreten Unterhaltsbeziehung"
    (a != b && (a == r.key.creditor || b == r.key.creditor)),
  match f.findRank a r, f.findRank b r with
  | (g,some ra),(h,some rb) => .all [g,h,
    .check s!"Gesetzlicher Rang {ra.number} steht im konkreten Vergleich vor Rang {rb.number}" (ra.precedes rb)]
  | (g,_),(h,_) => .all [g,h]]

def Ranking.samePriority (f : Ranking) (a b : String) (r : Review) : Guard := .all [
  f.applies r,
  .check "Verglichen werden zwei verschiedene Personen einschließlich des geschiedenen Ehegatten"
    (a != b && (a == r.key.creditor || b == r.key.creditor)),
  match f.findRank a r,f.findRank b r with
  | (g,some ra),(h,some rb) => .all [g,h,.check "Für beide Personen bestimmt das Gesetz denselben Rang im konkreten Vergleich"
      (ra.equalPriority rb)]
  | (g,_),(h,_) => .all [g,h]]

def Ranking.rules (f : Ranking) (r : Review) : List (Branch String) :=
  let former := r.key.creditor
  let day := some r.claimedAt
  let records := (f.belonging r).map (·.person) |>.eraseDups
  (records.map (fun p =>
    let (g,value) := f.findRank p r
    let report := match value with
      | some rank => s!"{p} hat in dieser Unterhaltsrangfolge Rang {rank.number}."
      | none => s!"Der gesetzliche Rang von {p} ist bestimmt."
    let specified := match value with
      | some rank => [rankingSource,rank.source]
      | none => [rankingSource]
    emit "post-divorce-creditor-priority-tier" p report specified (.all [f.applies r,g]) day)) ++
  ((records.filter (· != former)).flatMap fun p =>
    [emit "post-divorce-competitor-has-priority-over-former-spouse" p
        s!"Der Anspruch von {p} steht im Vergleich vor dem Anspruch der geschiedenen Eheperson."
        [rankingSource] (f.precedence p former r) day,
     emit "post-divorce-former-spouse-has-priority-over-competitor" p
        s!"Der Anspruch der geschiedenen Eheperson steht im Vergleich vor dem Anspruch von {p}."
        [rankingSource] (f.precedence former p r) day,
     emit "post-divorce-former-spouse-and-competitor-have-equal-priority" p
        s!"Der Anspruch der geschiedenen Eheperson und der Anspruch von {p} haben im Vergleich denselben gesetzlichen Rang."
        [rankingSource] (f.samePriority former p r) day])

end GermanLegalLean.BGB.PostDivorceRanking
