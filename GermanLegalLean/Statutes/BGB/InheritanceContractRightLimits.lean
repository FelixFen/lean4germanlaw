import GermanLegalLean.Statutes.BGB.InheritanceContractChallengePeriod

namespace GermanLegalLean.BGB.InheritanceContractRightLimits

open InheritanceContractChallenge (Confirmation strictlyAfter)
open InheritanceContractChallengePeriod (Window)
open InheritanceContractDispositions (ReviewedContract)
open JointTestamentForms (Originator)
open PerformanceBreach (Occurrence)

abbrev successorSource := "bgb.2285.1.no-third-party-avoidance-after-testators-right-expired-at-inheritance"
abbrev dispositionSource := "bgb.2286.1.inheritance-contract-does-not-restrict-lifetime-disposition"

private def fact (source label : String) (e : Evidence) : Guard := .fact label e [source]
private def gap (source label : String) : Guard := fact source label .unknown
private def emit (id subject outcome source : String) (guard : Guard) (t : Option Tick := none) : Branch String :=
  ⟨id,[source],subject,outcome,guard,if guard.established then t else none⟩

structure ThirdPartyChallenge where
  agreement : ReviewedContract
  disposition : InheritanceContractDispositions.Disposition
  review : TestamentaryAvoidance.Matter
  proposedGround : TestamentaryAvoidance.Grounds.Kind
  challenger : TestamentaryAvoidance.Standing.Facts
  grantorsDeath : Occurrence
  correspondingStandingAndGroundProperlyScoped : Evidence := .unknown
  deriving Repr

def ThirdPartyChallenge.subject (r : ThirdPartyChallenge) : String :=
  r.disposition.contract ++ " · " ++ r.disposition.clause ++ " · " ++ r.challenger.person

def ThirdPartyChallenge.qualifiedBy2080 (r : ThirdPartyChallenge) : Guard :=
  let g := r.review.gift
  let c := r.agreement.document
  .all [r.disposition.contractual r.agreement successorSource,
    .check "Urkunde, Erblasser, bezeichnete Klausel, Erbfall und maßgeblicher Rechtsstand sind in beiden Prüfungen identisch"
      (g.will.id == c.id && g.will.review.caseId == c.caseId && g.will.testator == r.disposition.declarant &&
        g.will.review.asOf == c.asOf && g.will.executed.time == some c.concluded.atTime &&
        g.clause == r.disposition.clause && g.deathAt == r.grantorsDeath.atTime && !r.grantorsDeath.name.isEmpty),
    r.grantorsDeath.observed c.asOf "Tatsächlicher Erbfall des konkret verpflichteten Erblassers" [successorSource],
    fact successorSource "Die konkrete Anfechtung eines Dritten ist für diesen Teil des Erbvertrags nach §§ 2078–2080 entsprechend eingeordnet"
      r.correspondingStandingAndGroundProperlyScoped,
    if r.grantorsDeath.name == c.concluded.name && r.grantorsDeath.established == .yes && c.concluded.established == .yes then
      fact successorSource "Der positiv belegte Tod und der positiv belegte Vertragsabschluss tragen dieselbe Ereigniskennung" .disputed
    else if r.grantorsDeath.atTime == c.concluded.atTime then
      gap successorSource "Reihenfolge zwischen Vertragsschluss und Tod an derselben Zeitmarke"
    else r.challenger.eligible r.review r.proposedGround]

def ThirdPartyChallenge.sameLifetimeMatter (r : ThirdPartyChallenge) (m : InheritanceContractChallenge.Matter) : Guard :=
  let original := r.agreement.document
  let supplied := m.agreement.document
  .check "Das Anfechtungsrecht des Erblassers bezieht sich auf denselben Vertrag und denselben Anfechtungsgrund in diesem Umfang"
    (original.id == supplied.id && original.caseId == supplied.caseId && supplied.asOf ≤ original.asOf &&
      original.concluded.atTime == supplied.concluded.atTime && m.testator == r.disposition.declarant &&
      m.disposition.clause == r.disposition.clause && m.groundId == r.review.groundId && m.affectedPart == r.review.part)

private def relatedGround (g : TestamentaryAvoidance.Grounds.Kind)
    (lifetime : InheritanceContractChallenge.Ground) : Guard :=
  let source := successorSource
  match g,lifetime with
  | .error a,.error b => .check "Irrtumsart ist in beiden Anfechtungsakten dieselbe" (match a.kind,b.kind with
      | .content,.content | .unmeantDeclaration,.unmeantDeclaration => true
      | _,_ => false)
  | .motive a,.motive b => .check "Irrtum betrifft denselben Umstand" (!a.circumstance.isEmpty && a.circumstance == b.circumstance)
  | .threat a,.threat b => .check "Auslöser betrifft dieselbe Drohung" (!a.act.isEmpty && a.act == b.act)
  | .omission a,.omission b => .check "Übergehung betrifft dieselbe Person" (!a.protectedHeir.isEmpty && a.protectedHeir == b.protectedHeir)
  | .disputed,_ | _,.disputed => fact source "Zuordnung des Anfechtungsgrundes zwischen den beiden Verfahren ist streitig" .disputed
  | .unclear,_ | _,.unknown => gap source "Gleichartiger Anfechtungsgrund im erbrechtlichen und lebzeitigen Verfahren ist geprüft"
  | _,_ => .bottom

inductive ExtinctionAtOpening where
  | personallyConfirmed (confirmation : Confirmation)
  | periodExpired (window : Window) (noFurtherExpiryProtectionAtOpening : Evidence)
  | separatelyAdjudicated (reason : String) (scopeInThisInheritanceEstablished : Evidence) (extinct : Evidence)
  | unknown | disputed
  deriving Repr

def ExtinctionAtOpening.expired (absence : ExtinctionAtOpening) (r : ThirdPartyChallenge) : Guard :=
  let source := successorSource
  match absence with
  | .personallyConfirmed confirmed => .all [r.sameLifetimeMatter confirmed.matter,confirmed.permitted,
      .check "Persönliche Bestätigung und Tod sind als verschiedene rechtliche Ereignisse bezeichnet"
        (confirmed.act.name != r.grantorsDeath.name),
      strictlyAfter r.grantorsDeath.atTime confirmed.act.atTime source]
  | .periodExpired w independentlyComplete =>
    let (bound,cutoff) := w.calendarBoundary
    .all [r.sameLifetimeMatter w.attempt.matter,relatedGround r.proposedGround w.ground,bound,
      .check "Die Fristenakte wurde mit dem Erbfall als rechtlichem Bezugspunkt ermittelt"
        (w.attempt.matter.asOf == r.grantorsDeath.atTime),
      if independentlyComplete == .yes && w.timelyAttempt.established then
        fact source "Eine ausgeführte rechtzeitige Anfechtung widerspricht dem behaupteten Erlöschen des Rechts allein durch Fristablauf" .disputed
      else fact source "Die Akte schließt einen weiteren Ablaufaufschub und eine rechtzeitige wirksame Ausübung desselben Anfechtungsrechts aus"
        independentlyComplete,
      match cutoff with
      | some firstAfter => .check "Der erste Zeitpunkt nach dem gesetzlichen Fristende liegt beim oder vor dem Erbfall"
          (firstAfter ≤ r.grantorsDeath.atTime)
      | none => gap source "Kalendarische Grenze für das Anfechtungsrecht des Erblassers ist zum festgestellten Erbfall bestimmt"]
  | .separatelyAdjudicated reason matched conclusion => .all [
      .check "Grund des ergänzend rechtlich geprüften Befundes ist bezeichnet" !reason.isEmpty,
      fact source "Der ergänzende Rechtsbefund betrifft genau das Anfechtungsrecht des Erblassers bei diesem Erbfall" matched,
      fact source "Genau dieses Anfechtungsrecht war zur Zeit des tatsächlichen Erbfalls erloschen" conclusion]
  | .unknown => gap source "Fortbestand des Anfechtungsrechts des Erblassers beim Erbfall ist geklärt"
  | .disputed => fact source "Fortbestand des Anfechtungsrechts des Erblassers beim Erbfall ist streitig" .disputed

def ExtinctionAtOpening.continued (status : ExtinctionAtOpening) : Guard :=
  match status with
  | .separatelyAdjudicated reason matched conclusion => .all [
      .check "Grund des ergänzend rechtlich geprüften Befundes ist bezeichnet" !reason.isEmpty,
      fact successorSource "Der ergänzende Rechtsbefund betrifft genau das Anfechtungsrecht des Erblassers bei diesem Erbfall" matched,
      .deny (fact successorSource "Genau dieses Anfechtungsrecht war zur Zeit des tatsächlichen Erbfalls erloschen" conclusion)]
  | _ => gap successorSource "Ein ausdrücklich geprüfter Befund zum Fortbestand einschließlich weiterer Erlöschensgründe liegt vor"

def ThirdPartyChallenge.barred (r : ThirdPartyChallenge) (status : ExtinctionAtOpening) : Guard :=
  .all [r.qualifiedBy2080,status.expired r]

def ThirdPartyChallenge.findings (r : ThirdPartyChallenge) (status : ExtinctionAtOpening) : List (Branch String) :=
  let t := some r.grantorsDeath.atTime
  [emit "2285-the-challenger-meets-the-referenced-standing-requirements" r.subject
      "Die nach §§ 2078–2080 geprüften Voraussetzungen der bezeichneten Person und ihres konkreten Grundes sind erfüllt."
      successorSource r.qualifiedBy2080 t,
   emit "2285-third-party-challenge-barred-by-extinction-of-the-testators-right" r.subject
      "Das Anfechtungsrecht des Erblassers war beim Erbfall erloschen. Das schließt die Anfechtung dieses Dritten nach § 2285 aus."
      successorSource (r.barred status) t,
   emit "2285-the-specific-loss-of-standing-is-excluded-at-this-inheritance" r.subject
      "Bei der konkret geprüften Anfechtung greift die Sperre wegen Erlöschens des Rechts des Erblassers beim Erbfall nicht ein."
      successorSource (.all [r.qualifiedBy2080,status.continued]) t]

inductive Nature where
  | transferOfAsset | encumbrance | otherwise (operativeDispositionBetweenLivingPersons : Evidence)
  | testamentaryDisposition | merelyDescribesAnAsset | unknown | disputed
  deriving Repr

def Nature.betweenLiving : Nature → Guard
  | .transferOfAsset | .encumbrance => .top
  | .otherwise e => fact dispositionSource "Das konkret bezeichnete Rechtsgeschäft ist eine Verfügung unter Lebenden" e
  | .testamentaryDisposition | .merelyDescribesAnAsset => .bottom
  | .unknown => gap dispositionSource "Art des Rechtsgeschäfts als lebzeitige Verfügung ist eingeordnet"
  | .disputed => fact dispositionSource "Einordnung als lebzeitige Verfügung ist streitig" .disputed

structure LifetimeTransaction where
  agreement : ReviewedContract
  asTestator : Originator
  actor : String
  recipient : String
  asset : String
  act : Occurrence
  nature : Nature
  assetBelongsToGrantorsPropertyAtRelevantTime : Evidence := .unknown
  actingWhileAlive : Evidence := .unknown
  deriving Repr

def LifetimeTransaction.freedom (r : LifetimeTransaction) : Guard :=
  let c := r.agreement.document
  let p := r.agreement.party r.asTestator
  .all [r.agreement.qualifies dispositionSource,p.testatorRole dispositionSource,
    .check "Erblasser, Vermögensgegenstand, Verkehrsgeschäft und Vertragspartner sind identifiziert"
      (r.actor == p.person && !r.recipient.isEmpty && !r.asset.isEmpty && !r.act.name.isEmpty && r.act.name != c.concluded.name),
    r.act.observed c.asOf "Bewertete lebzeitige Verfügung über diesen Vermögensgegenstand" [dispositionSource],
    strictlyAfter r.act.atTime c.concluded.atTime dispositionSource,
    fact dispositionSource "Gegenstand gehörte im maßgeblichen Zeitpunkt zum Vermögen des bezeichneten Erblassers"
      r.assetBelongsToGrantorsPropertyAtRelevantTime,
    fact dispositionSource "Die Person handelte bei der konkret verzeichneten Vermögensverfügung zu Lebzeiten" r.actingWhileAlive,
    r.nature.betweenLiving]

def LifetimeTransaction.finding (r : LifetimeTransaction) : Branch String :=
  emit "2286-lifetime-disposition-power-retained-despite-this-contract" (r.agreement.document.id ++ " · " ++ r.asset)
    "Der Erbvertrag beschränkt das Recht des Erblassers zu dieser Verfügung unter Lebenden nicht. Weitere Wirksamkeitsvoraussetzungen und spätere Beeinträchtigungsansprüche sind gesondert zu prüfen."
    dispositionSource r.freedom (some r.act.atTime)

namespace Examples

open InheritanceContractChallenge.Examples (syntheticAttempt errorGround)
open AvoidanceGrounds (Moment)
open Deadlines (Date)

private def issue := syntheticAttempt 15 70 72 110
private def successor (a : InheritanceContractChallenge.Attempt) (death : Tick) : ThirdPartyChallenge :=
  let c := a.matter.agreement.document
  let name := a.matter.testator
  let eval : TestamentaryDesignations.Evaluation := ⟨c.caseId,"Anfechtung nach Eintritt des Erbfalls",c.asOf,.yes⟩
  let inst : TestamentaryDesignations.Will := ⟨eval,c.id,name,InheritanceAcceptance.Observed.at c.concluded.atTime⟩
  let g : TestamentaryDesignations.Gift := ⟨inst,a.matter.disposition.clause,"Nachlass der Erblasserin",death,.yes,.yes,.unknown,.unknown⟩
  let m : TestamentaryAvoidance.Matter := ⟨g,a.matter.groundId,a.matter.affectedPart,.yes⟩
  let person : TestamentaryAvoidance.Standing.Facts :=
    ⟨"Lina Braun",c.id,g.clause,m.part,m.groundId,.yes,.notLimitedToOnePerson .yes⟩
  ⟨a.matter.agreement,a.matter.disposition,m,.error ⟨.content,.yes,.yes,.yes⟩,person,⟨"Todesurkunde H1",death,.yes⟩,.yes⟩
private def afterDeath := successor issue 95
private def confirmation : Confirmation := ⟨issue.matter,issue.matter.testator,⟨"Persönliche Bestätigung H39",83,.yes⟩,
  .yes,{issue.capacityOfTestator with atConclusion := 83},.yes,.yes⟩
private def active : ExtinctionAtOpening := .separatelyAdjudicated "Beim Erbfall fortbestehendes eigenes Recht" .yes .no
private def date (year : Std.Time.Year.Offset) (month : Std.Time.Month.Ordinal) (day : Std.Time.Day.Ordinal) : Date :=
  Std.Time.PlainDate.ofYearMonthDayClip year month day
private def atNoon (day : Date) : Moment := ⟨day,43200⟩
private def time (day : Date) : Tick := (atNoon day).tick?.getD 0
private def deathDate := date 2027 1 26
private def yearAccount : Window :=
  let candidate := syntheticAttempt (time (date 2020 2 7)) (time (date 2026 11 2))
    (time (date 2026 11 3)) (time deathDate)
  let noChallenge := {candidate with issued.established := .no,receipt.established := .no}
  {attempt := noChallenge,ground := errorGround,
    trigger := ⟨noChallenge.id,noChallenge.matter.groundId,"Erste nachgewiesene Kenntnis",.relevantKnowledge,
      .occurred (atNoon (date 2026 1 12)),.yes⟩,
    assessment := atNoon deathDate,capacityProtection := .noProtection .yes,
    completeHistoryThroughAssessment := .yes,legallyNormalizedWholeDays := .yes,place := some "Büren",
    reviewOfApplicablePlace := .yes,holidays := [⟨date 2027 1 12,"Büren",.no⟩]}
private def periodAfterDeath := successor yearAccount.attempt (time deathDate)
private def lifetime : LifetimeTransaction := ⟨issue.matter.agreement,.first,issue.matter.testator,"Noah Beck",
  "Uhr aus eigenem Vermögen",⟨"Übergabe U17",77,.yes⟩,.transferOfAsset,.yes,.yes⟩
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 24000
set_option maxHeartbeats 55000000

theorem the_loss_of_the_testators_right_bars_only_the_qualified_third_party_for_the_same_ground :
    afterDeath.qualifiedBy2080.established && (afterDeath.barred (.personallyConfirmed confirmation)).established &&
    (afterDeath.barred active).established false && openGuard (afterDeath.barred .unknown) &&
    ({afterDeath with challenger.immediatelyBenefitsFromRemovingThisPart := .no}.barred (.personallyConfirmed confirmation)).established false &&
    (afterDeath.barred (.personallyConfirmed {confirmation with matter.groundId := "Anderer Anlass"})).established false &&
    openGuard (ExtinctionAtOpening.personallyConfirmed {confirmation with matter.groundId := "Anderer Anlass"}).continued := by decide

theorem the_calendar_bar_is_checked_at_the_death_and_for_the_same_kind_of_avoidance :
    periodAfterDeath.qualifiedBy2080.established && (periodAfterDeath.barred (.periodExpired yearAccount .yes)).established &&
    openGuard (periodAfterDeath.barred (.periodExpired yearAccount .unknown)) &&
    (periodAfterDeath.barred (.periodExpired {yearAccount with attempt.matter.groundId := "Anderer Anfechtungsgrund"} .yes)).established false := by decide

theorem the_restriction_question_accepts_the_concrete_lifetime_disposition_and_distinguishes_its_scope :
    lifetime.freedom.established &&
    ({lifetime with nature := .testamentaryDisposition}.freedom).established false &&
    ({lifetime with actingWhileAlive := .no}.freedom).established false &&
    openGuard ({lifetime with assetBelongsToGrantorsPropertyAtRelevantTime := .unknown}.freedom) := by decide

private def row (id description : String) (results : List (Branch String)) (asOf : Tick := 110) : PackageCase :=
  ⟨"ICR-" ++ id,description,results,some asOf,[],[]⟩

def cases : List PackageCase := [
  row "PERSONALLY-CONFIRMED" "Eine nach § 2080 unmittelbar begünstigte Person möchte nach dem Erbfall anfechten. Die Erblasserin hatte die wirksam anfechtbare Verfügung persönlich bestätigt."
    (afterDeath.findings (.personallyConfirmed confirmation)),
  row "PERIOD-EXPIRED-AT-DEATH" "Die wirksame Jahresfrist endete am 12. Januar 2027, der Erbfall trat am 26. Januar ein."
    (periodAfterDeath.findings (.periodExpired yearAccount .yes)) yearAccount.attempt.matter.asOf,
  row "STILL-ACTIVE" "Für den Erbfall ist festgestellt, dass das Anfechtungsrecht der Erblasserin noch bestand."
    (afterDeath.findings active),
  row "TESTATORS-RIGHT-OPEN" "Anfechtungsgrund und eigene Berechtigung sind belegt. Ob das Recht der Erblasserin beim Erbfall erloschen war, bleibt offen."
    (afterDeath.findings .unknown),
  row "OTHER-GROUND-CONFIRMED" "Eine Bestätigung betrifft ausdrücklich einen anderen Anfechtungsgrund."
    (afterDeath.findings (.personallyConfirmed {confirmation with matter.groundId := "Andere Erklärung"})),
  row "LIFETIME-OWN-ASSET" "Nach dem Erbvertrag überträgt die Erblasserin zu Lebzeiten ihre eigene Uhr an einen Dritten."
    [lifetime.finding],
  row "TESTAMENTARY-CLAUSE" "Die bezeichnete Erklärung ist eine Verfügung von Todes wegen."
    [({lifetime with nature := .testamentaryDisposition}).finding],
  row "OWNERSHIP-OPEN" "Die Vermögenszuordnung der übertragenen Uhr zur Erblasserin ist offen."
    [({lifetime with assetBelongsToGrantorsPropertyAtRelevantTime := .unknown}).finding]]

end Examples

def package : Package := ⟨"inheritance-contract-right-limits",
  "Anfechtung eines Dritten und lebzeitige Verfügung nach §§ 2285 und 2286 BGB",Examples.cases⟩

end GermanLegalLean.BGB.InheritanceContractRightLimits
