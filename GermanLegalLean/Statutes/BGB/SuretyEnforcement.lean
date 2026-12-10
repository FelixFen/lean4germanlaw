import GermanLegalLean.Statutes.BGB.SuretyScopeAndDefences

namespace GermanLegalLean.BGB.SuretyEnforcement

open SuretyAgreement
open SuretyScopeAndDefences (Review LiabilityLedger)
open PerformanceBreach (Occurrence)
open Obligations (Datum)

abbrev benefitSource := "bgb.771.1.additional-defence-until-unsuccessful-execution-against-debtor"
abbrev suspensionSource := "bgb.771.2.assertion-suspends-limitation-until-unsuccessful-execution"
abbrev placesSource := "bgb.772.1.1.execution-against-movables-at-the-statutory-places"
abbrev assetsSource := "bgb.772.2.1.collect-from-the-debtors-movable-secured-asset"
abbrev dualAssetSource := "bgb.772.2.2.asset-securing-another-claim-must-cover-both"
abbrev waiverSource := "bgb.773.1.1.1.waiver-including-surety-liable-as-principal-debtor"
abbrev moveSource := "bgb.773.1.1.2.substantially-harder-collection-after-debtor-relocates"
abbrev insolventSource := "bgb.773.1.1.3.open-insolvency-proceedings-exclude-the-defence"
abbrev futileSource := "bgb.773.1.1.4.expected-futility-excludes-the-defence"
abbrev reserveSource := "bgb.773.2.1.defence-remains-for-recoverable-secured-movables"
abbrev reserveCoverageSource := "bgb.773.2.1.section-772-two-second-sentence-applies"

inductive Location where
  | found (place : String) (legallyAssignedAtApplicableTime : Evidence)
  | absent (completeAbsenceFinding : Evidence)
  | unknown | disputed
  deriving Repr

def Location.list (l : Location) : Guard × Option (List String) := match l with
  | .found place assigned =>
    let g := Guard.all [.check "Ort ist bezeichnet" !place.isEmpty,
      fact placesSource "Ort ist rechtlich der konkreten Schuldnerposition und dem maßgeblichen Zeitraum zugeordnet" assigned]
    (g,if g.established then some [place] else none)
  | .absent .yes => (.top,some [])
  | .disputed | .absent .disputed => (fact placesSource "Maßgeblicher Ort des Schuldners ist streitig" .disputed,none)
  | _ => (gap placesSource "Rechtlich maßgeblicher Ort oder dessen belegtes Ausbleiben",none)

structure Locations where
  key : PrincipalKey
  evaluatedAt : Tick
  residence : Location
  business : Location
  stay : Location
  deriving Repr

def Locations.required (a : Locations) (r : Review) (asOf : Tick) : Guard × Option (List String) :=
  let (dwelling,places) := a.residence.list
  let (enterprise,more) := a.business.list
  let found := do
    let first ← places
    let extra ← more
    return (first ++ extra).eraseDups
  let (location,entries) := match found with
    | some [] =>
      let (checked,located) := a.stay.list
      let known := if located.any (!·.isEmpty) then .top
        else gap placesSource "Mangels Wohnsitz und Niederlassung ist der Aufenthaltsort zu bestimmen"
      (.all [checked,known],located)
    | some considered => (.top,some considered)
    | none => (gap placesSource "Alle gesetzlich maßgeblichen Orte für die Vollstreckung in bewegliche Sachen",none)
  let g := Guard.all [.check "Ortsfeststellungen gehören zu diesem Hauptschuldner und Prüfzeitpunkt"
    (a.key == r.key.forDebt && a.evaluatedAt == asOf),dwelling,enterprise,location]
  (g,if g.established then entries else none)

inductive ProtectionRight where
  | pledge | retention | other | unknown | disputed
  deriving Repr

def ProtectionRight.qualifies (r : ProtectionRight) : Guard := match r with
  | .pledge | .retention => .top
  | .other => .bottom
  | .unknown => gap assetsSource "Pfand- oder Zurückbehaltungsrecht des konkreten Gläubigers"
  | .disputed => fact assetsSource "Recht des Gläubigers an der beweglichen Sache ist streitig" .disputed

inductive AdditionalClaim where
  | noneSecured (proved : Evidence)
  | secured (claim : PrincipalKey) (outstanding : Datum Nat) (sameSecurityLegallyApplies : Evidence)
  | unknown | disputed
  deriving Repr

structure MovableSecurity where
  key : PrincipalKey
  owner : String
  asset : String
  right : ProtectionRight
  subjectToRightAt : Tick
  debtorsMovableObject : Evidence := .unknown
  creditorLegallyHoldsRightInThisSecurityForThisDebt : Evidence := .unknown
  rightCanBeRealised : Evidence := .unknown
  principalCents : Datum Nat := .unknown
  realisableValueCents : Datum Nat := .unknown
  other : AdditionalClaim := .unknown
  deriving Repr

def MovableSecurity.held (a : MovableSecurity) (r : Review) (asOf : Tick) : Guard :=
  if a.key != r.key.forDebt || a.owner != r.key.forDebt.debtor || a.asset.isEmpty || a.subjectToRightAt != asOf then
    gap assetsSource "Diese bewegliche Sicherheit ist der Hauptschuld, dem Schuldner und dem Prüfzeitpunkt zuzuordnen"
  else .all [
    a.right.qualifies,
    fact assetsSource "Die bezeichnete Sache ist beweglich und gehört rechtlich dem Hauptschuldner" a.debtorsMovableObject,
    fact assetsSource "Der Gläubiger hat daran das bezeichnete Recht für genau diese Hauptforderung"
      a.creditorLegallyHoldsRightInThisSecurityForThisDebt]

def MovableSecurity.coversBoth (a : MovableSecurity) : Guard := match a.other with
  | .noneSecured verified => fact dualAssetSource "Nach vollständiger Prüfung sichert diese Sache keine weitere Forderung" verified
  | .secured key outstanding applies => .all [
    .check "Die zusätzlich gesicherte Forderung ist wirklich eine andere Forderung desselben Gläubigers"
      (key.identified && key.obligation != a.key.obligation && key.creditor == a.key.creditor),
    fact dualAssetSource "Die andere Forderung wird gerade durch dasselbe Recht an dieser Sache gesichert" applies,
    a.principalCents.checked "Rechtlich offener Betrag der Hauptforderung" [dualAssetSource] (fun principal =>
      outstanding.checked "Offener Betrag der zusätzlich gesicherten Forderung" [dualAssetSource] (fun extra =>
        a.realisableValueCents.checked "Maßgeblicher Sachwert in Cent" [dualAssetSource] (fun value =>
          .check "Der Sachwert deckt beide Forderungen zusammen" (principal + extra ≤ value))))]
  | .unknown => gap dualAssetSource "Ob und mit welchem Betrag dasselbe Recht eine weitere Forderung sichert"
  | .disputed => fact dualAssetSource "Die weitere Sicherung ist streitig" .disputed

def MovableSecurity.pursue (a : MovableSecurity) (r : Review) (asOf : Tick) : Guard :=
  .all [a.held r asOf,a.coversBoth]

def MovableSecurity.recoverable (a : MovableSecurity) (r : Review) (asOf : Tick) : Guard × Option Nat :=
  let g := Guard.all [a.pursue r asOf,
    fact reserveSource "Der Gläubiger kann sich rechtlich aus gerade dieser Sicherheit befriedigen" a.rightCanBeRealised,
    a.principalCents.checked "Gesicherter Teil der offenen Hauptforderung in Cent" [reserveSource]
      (fun principal => .check "Die gesicherte Hauptforderung ist positiv" (0 < principal)),
    a.realisableValueCents.checked "Für diese Rechtsverfolgung realisierbarer Wert" [reserveSource]
      (fun value => .check "Ein positiver Betrag kann realisiert werden" (0 < value))]
  (g,if g.established then do
      let principal ← a.principalCents.value?
      let value ← a.realisableValueCents.value?
      return min principal value
    else if g.established false then some 0 else none)

inductive Target where
  | movablePropertyAt (place : String)
  | securedItem (asset : String)
  | separatelyEstablishedNonMonetary
  deriving BEq, Repr

structure Attempt where
  debt : PrincipalKey
  target : Target
  attempt : Occurrence
  wasApplicableEnforcementAgainstPrincipalDebtor : Evidence := .unknown
  actuallyFailedForThisOutstandingDebt : Evidence := .unknown
  deriving Repr

structure ExecutionLog where
  entries : List Attempt := []
  completeForConcreteTargetsByReview : Evidence := .unknown
  deriving Repr

def Attempt.matches (a : Attempt) (r : Review) (target : Target) (asOf : Tick) : Guard :=
  if a.debt != r.key.forDebt || a.target != target then
    gap benefitSource "Ein zugeordneter Vollstreckungsversuch gegen genau diesen Hauptschuldner"
  else .all [
    a.attempt.observed asOf "Belegter Vollstreckungs- oder Verwertungsversuch" [benefitSource],
    fact benefitSource "Die konkrete Handlung war nach den einschlägigen Regeln ein einschlägiger Vollstreckungsversuch"
      a.wasApplicableEnforcementAgainstPrincipalDebtor,
    fact benefitSource "Der Versuch blieb gerade für den nun geltend gemachten offenen Hauptforderungsrest ohne Erfolg"
      a.actuallyFailedForThisOutstandingDebt]

private def inconsistentEvidence (first second : Evidence) : Bool :=
  (first == .yes && second == .no) || (first == .no && second == .yes) ||
    first == .disputed || second == .disputed

def Attempt.conflicts (a other : Attempt) : Bool :=
  a.attempt.name == other.attempt.name &&
    (inconsistentEvidence a.attempt.established other.attempt.established ||
     (a.attempt.established == .yes && other.attempt.established == .yes && a.attempt.atTime != other.attempt.atTime) ||
     inconsistentEvidence a.wasApplicableEnforcementAgainstPrincipalDebtor other.wasApplicableEnforcementAgainstPrincipalDebtor ||
     inconsistentEvidence a.actuallyFailedForThisOutstandingDebt other.actuallyFailedForThisOutstandingDebt)

def ExecutionLog.failedAt (l : ExecutionLog) (r : Review) (target : Target) (asOf : Tick) : Guard :=
  let matching := l.entries.filter (fun e => e.debt == r.key.forDebt && e.target == target)
  let candidates := matching.filter (·.attempt.atTime ≤ asOf)
  let relevant := candidates.map fun e =>
    if matching.any e.conflicts then
      fact benefitSource "Akten über denselben Vollstreckungsversuch widersprechen sich" .disputed
    else e.matches r target asOf
  let unobserved := fact benefitSource "Ein weiterer gesetzlich maßgeblicher erfolgloser Versuch liegt nach der vollständigen Akte vor"
      (absentEvidence l.completeForConcreteTargetsByReview)
  .any (unobserved :: relevant)

structure SecurityFile where
  assets : List MovableSecurity := []
  completeAtReview : Evidence := .unknown
  collectiblePartsDoNotOverlap : Evidence := .unknown
  deriving Repr

def SecurityFile.complete (s : SecurityFile) (source : String) : Guard :=
  let ids := s.assets.map (·.asset)
  .all [
    fact source "Alle einschlägigen beweglichen Sicherheiten sind in der Akte berücksichtigt" s.completeAtReview,
    if ids.length == ids.eraseDups.length then .top else fact source "Dieselbe Sicherheit ist mehrfach zugeordnet" .disputed]

def SecurityFile.attempted (s : SecurityFile) (l : ExecutionLog) (r : Review) (asOf : Tick) : Guard :=
  .all (s.complete assetsSource :: s.assets.map (fun asset =>
    .any [.deny (asset.pursue r asOf),l.failedAt r (.securedItem asset.asset) asOf]))

def SecurityFile.reserve (s : SecurityFile) (r : Review) (l : LiabilityLedger) (asOf : Tick) : Guard × Option Nat :=
  let (covered,liability) := l.amount r asOf
  let amounts := s.assets.mapM (fun asset => (asset.recoverable r asOf).2)
  let portion := do
    let maximum ← liability
    let possible ← amounts
    return min maximum possible.sum
  let g := Guard.all [
    s.complete reserveSource,covered,
    fact reserveSource "Sicherheiten und verbürgte Teilforderungen überschneiden sich nur im rechtlich festgestellten Umfang"
      s.collectiblePartsDoNotOverlap,
    match portion with
    | some value => .check "Ein positiver Teilbetrag ist weiter durch Vollstreckung in die gesicherte Sache erreichbar" (0 < value)
    | none => gap reserveSource "Realisierbarer Betrag aus den genau bezeichneten Sicherheiten"]
  (g,if g.established then portion else none)

inductive DebtPerformance where
  | money (legallyAssigned : Evidence) (locations : Locations)
  | nonMoney (legallyAssigned : Evidence)
  | unknown | disputed
  deriving Repr

def DebtPerformance.failed (form : DebtPerformance) (log : ExecutionLog) (security : SecurityFile)
    (r : Review) (asOf : Tick) : Guard :=
  let atPlaces := match form with
    | .money classified locations =>
      let (checked,places) := locations.required r asOf
      .all [fact placesSource "Die verbürgte Hauptforderung ist als Geldforderung eingeordnet" classified,checked,
        match places with
        | some places => .all (places.map (fun place => log.failedAt r (.movablePropertyAt place) asOf))
        | none => gap placesSource "Erfolgloser Versuch an den rechtlich vorgeschriebenen Orten"]
    | .nonMoney classified => .all [
      fact benefitSource "Der konkrete Vollstreckungsweg für die nicht in Geld bestehende Verpflichtung ist zugewiesen" classified,
      log.failedAt r .separatelyEstablishedNonMonetary asOf]
    | .unknown => gap benefitSource "Art des der Forderung entsprechenden Vollstreckungswegs"
    | .disputed => fact benefitSource "Art der Hauptforderung und Vollstreckungsweg sind streitig" .disputed
  .all [atPlaces,security.attempted log r asOf]

inductive Waiver where
  | waived (key : SuretyKey) (made : Occurrence) (effectiveForThisDefence : Evidence)
  | principalDebtorClause (key : SuretyKey) (agreed : Occurrence) (selfDebtorCapacityEffective : Evidence)
  | absent (completeForThisDefence : Evidence)
  | unknown | disputed
  deriving Repr

def Waiver.bars (w : Waiver) (r : Review) (asOf : Tick) : Guard := match w with
  | .waived key made effective | .principalDebtorClause key made effective =>
    if key != r.key then gap waiverSource "Verzicht oder Selbstschuldnerklausel in genau dieser Bürgschaft"
    else .all [made.observed asOf "Verzicht auf die Einrede der Vorausklage" [waiverSource],
      fact waiverSource "Der Verzicht einschließlich einer etwaigen Selbstschuldnerklausel erfasst wirksam diese Einrede" effective]
  | .absent complete =>
    fact waiverSource "Verzicht oder Selbstschuldnerklausel liegt in der vollständigen Akte vor" (absentEvidence complete)
  | .unknown => gap waiverSource "Verzicht des Bürgen einschließlich Selbstschuldnerklausel"
  | .disputed => fact waiverSource "Verzicht auf die Einrede ist streitig" .disputed

inductive KindOfMove where
  | residence | businessEstablishment | stay
  deriving Repr

inductive ChangeOfLocation where
  | moved (key : PrincipalKey) (kind : KindOfMove) (oldPlace newPlace : String) (actualChange : Occurrence)
      (substantiallyHindersRecovery : Evidence) (afterUndertakingAtSameTime : Evidence := .unknown)
  | absentOrNotSubstantial (completeAssessment : Evidence)
  | unknown | disputed
  deriving Repr

def ChangeOfLocation.bars (m : ChangeOfLocation) (r : Review) (asOf : Tick) : Guard := match m with
  | .moved key _ origin destination change hardship order =>
    if key != r.key.forDebt then gap moveSource "Ortswechsel des tatsächlichen Hauptschuldners dieser Forderung"
    else .all [.check "Zwei verschiedene Orte der gesetzlichen Kategorie sind festgestellt"
      (!origin.isEmpty && !destination.isEmpty && origin != destination),
      change.observed asOf "Tatsächlicher Ortswechsel des bezeichneten Hauptschuldners" [moveSource],
      followedBy r.undertaking.accepted change order moveSource,
      fact moveSource "Die konkrete Rechtsverfolgung wird wesentlich durch genau diesen Ortswechsel erschwert" hardship]
  | .absentOrNotSubstantial complete =>
    fact moveSource "Gesetzlich erheblicher Ortswechsel liegt nach der vollständigen Prüfung vor" (absentEvidence complete)
  | .unknown => gap moveSource "Ortswechsel und tatsächliche Auswirkungen auf diese Rechtsverfolgung"
  | .disputed => fact moveSource "Erheblicher Ortswechsel des Hauptschuldners ist streitig" .disputed

inductive InsolvencyStatus where
  | opened (debtor caseId : String) (trigger : Occurrence) (appliesAtReview : Evidence)
  | noneOperative (proved : Evidence)
  | unknown | disputed
  deriving Repr

def InsolvencyStatus.bars (i : InsolvencyStatus) (r : Review) (asOf : Tick) : Guard := match i with
  | .opened debtor caseId opening applies =>
    if debtor != r.key.forDebt.debtor || caseId.isEmpty then
      gap insolventSource "Eröffnetes Insolvenzverfahren über das Vermögen des konkreten Hauptschuldners"
    else .all [opening.observed asOf "Eröffnung des zugeordneten Insolvenzverfahrens" [insolventSource],
      fact insolventSource "Die eröffnete Insolvenz ist für die konkrete Einrede zum Prüfpunkt rechtlich maßgeblich" applies]
  | .noneOperative proved =>
    fact insolventSource "Maßgebliches offenes Insolvenzverfahren ist für diesen Hauptschuldner festgestellt" (absentEvidence proved)
  | .unknown => gap insolventSource "Belegte Eröffnung des Insolvenzverfahrens über den Hauptschuldner"
  | .disputed => fact insolventSource "Insolvenzeröffnung ist streitig" .disputed

structure EnforcementProspect where
  debt : PrincipalKey
  assessedAt : Tick
  expectedNotToSatisfyThisCreditor : Evidence := .unknown
  deriving Repr

def EnforcementProspect.bars (p : EnforcementProspect) (r : Review) (asOf : Tick) : Guard :=
  if p.debt != r.key.forDebt || p.assessedAt != asOf then gap futileSource "Prognose der Rechtsverfolgung genau dieser Forderung zu diesem Zeitpunkt"
  else fact futileSource "Die Vollstreckung in das Vermögen des Hauptschuldners wird den Gläubiger voraussichtlich nicht befriedigen"
      p.expectedNotToSatisfyThisCreditor

structure BenefitFacts where
  review : Review
  liability : LiabilityLedger
  asOf : Tick
  performance : DebtPerformance
  execution : ExecutionLog
  security : SecurityFile
  waiver : Waiver := .unknown
  relocation : ChangeOfLocation := .unknown
  insolvency : InsolvencyStatus := .unknown
  prospects : EnforcementProspect
  deriving Repr

def BenefitFacts.unsuccessful (b : BenefitFacts) : Guard :=
  b.performance.failed b.execution b.security b.review b.asOf

def BenefitFacts.strongExclusion (b : BenefitFacts) : Guard := .any [
  b.waiver.bars b.review b.asOf,b.relocation.bars b.review b.asOf,
  b.review.commercial.commercialFor b.review.key benefitSource]

def BenefitFacts.insolvencyOrFutility (b : BenefitFacts) : Guard :=
  .any [b.insolvency.bars b.review b.asOf,b.prospects.bars b.review b.asOf]

def BenefitFacts.fullDefence (b : BenefitFacts) : Guard := .all [
  b.liability.base b.review b.asOf,.deny b.unsuccessful,.deny b.strongExclusion,.deny b.insolvencyOrFutility]

def BenefitFacts.retainedDefence (b : BenefitFacts) : Guard × Option Nat :=
  let (held,n) := b.security.reserve b.review b.liability b.asOf
  let g := Guard.all [
    b.liability.base b.review b.asOf,.deny b.strongExclusion,b.insolvencyOrFutility,.deny b.unsuccessful,held]
  (g,if g.established then n else none)

def BenefitFacts.persists (b : BenefitFacts) : Guard :=
  .any [b.fullDefence,b.retainedDefence.1]

structure RaisedBenefit where
  key : SuretyKey
  act : Occurrence
  directedToTheCreditor : Evidence := .unknown
  legallyRaisedForTheExactClaim : Evidence := .unknown
  situationAtAssertion : BenefitFacts
  deriving Repr

def RaisedBenefit.start (a : RaisedBenefit) (now : BenefitFacts) : Guard := .all [
  .check "Dieselbe Einrede betrifft denselben Bürgen und dieselbe Schuld in beiden Zeitpunkten"
    (a.key == now.review.key && a.key == a.situationAtAssertion.review.key &&
      a.situationAtAssertion.asOf == a.act.atTime),
  a.act.observed now.asOf "Tatsächliche Erhebung der Einrede der Vorausklage" [suspensionSource],
  fact suspensionSource "Erhebung ist dem Gläubiger als maßgeblichem Adressaten zugeordnet" a.directedToTheCreditor,
  fact suspensionSource "Die Einrede ist für die konkret bezeichnete Forderung rechtlich erhoben"
    a.legallyRaisedForTheExactClaim,
  a.situationAtAssertion.persists]

def RaisedBenefit.suspendsAt (a : RaisedBenefit) (now : BenefitFacts) : Guard := .all [
  a.start now,.deny now.unsuccessful]

end GermanLegalLean.BGB.SuretyEnforcement
