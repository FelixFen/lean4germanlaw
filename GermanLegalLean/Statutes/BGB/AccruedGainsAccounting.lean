import GermanLegalLean.Statutes.BGB.AccruedGainsValuation

namespace GermanLegalLean.BGB.AccruedGainsAccounting

open FamilySupport AccruedGainsValuation
open KinshipAndParentage (Event)

abbrev gainSource := "bgb.1373.1.gain-is-positive-excess-of-ending-over-opening-assets"
abbrev openingNetSource := "bgb.1374.1.1.net-assets-at-entry"
abbrev acquisitionAdditionSource := "bgb.1374.2.1.privileged-net-acquisitions-added"
abbrev incomeExceptionSource := "bgb.1374.2.1.portions-regarded-as-income-are-excluded"
abbrev openingDebtSource := "bgb.1374.3.1.opening-debts-deducted-beyond-assets"
abbrev closingNetSource := "bgb.1375.1.1.net-assets-at-closing"
abbrev closingDebtSource := "bgb.1375.1.2.closing-debts-deducted-beyond-assets"
abbrev lossGiftSource := "bgb.1375.2.1.1.add-nonobligatory-gratuitous-transfer-loss"
abbrev lossWasteSource := "bgb.1375.2.1.2.add-wasted-assets"
abbrev lossIntentSource := "bgb.1375.2.1.3.add-loss-intended-to-disadvantage-other-spouse"
abbrev burdenSource := "bgb.1375.2.2.spouse-explains-and-proves-basis-for-fall-from-separation-disclosure"
abbrev longAgoSource := "bgb.1375.3.1.loss-at-least-ten-years-old-is-not-added"
abbrev lossConsentSource := "bgb.1375.3.1.consented-gift-or-waste-is-not-added"

inductive PositionKind where
  | asset (basis : AssetValue)
  | debt (basis : Amount)
  deriving Repr

structure Position where
  scope : Scope
  id : String
  kind : PositionKind
  attributedInThisAccountingPosition : Evidence := .unknown
  deriving Repr

def Position.membership (p : Position) (s : Schedule) (r : ReferencePoint) : Guard := .all [
  .check "Vermögensposition ist bezeichnet und betrifft diese Eheperson und denselben Berechnungsfall"
    (p.scope == s.scope && !p.id.isEmpty),
  fact r.source "Diese Position ist dem Ehegatten in der geprüften Bestandsaufnahme rechtlich zugeordnet"
    p.attributedInThisAccountingPosition]

def Position.measured (p : Position) (s : Schedule) (r : ReferencePoint) : Guard := .all [
  p.membership s r,
  match p.kind with
  | .asset v => v.guard s p.id r
  | .debt amount => amount.bound s r]

def Position.signedValue (p : Position) (s : Schedule) (r : ReferencePoint) : Option Int := do
  if !(p.membership s r).established then none else
    match p.kind with
    | .asset v => return Int.ofNat (← v.value s p.id r)
    | .debt a =>
      if (a.bound s r).established then return -(Int.ofNat (← a.amount)) else none

def Position.subject (p : Position) : String :=
  p.scope.marriage.marriage ++ " / " ++ p.scope.person ++ " / " ++ p.id

def Position.rules (p : Position) (s : Schedule) (r : ReferencePoint) : List (Branch String) :=
  let value := match p.signedValue s r with
    | some number => s!"Der festgestellte Beitrag dieser Position zur Berechnung beträgt {number} {s.scope.comparisonUnit}."
    | none => "Bewertungszeit und erforderlicher Bewertungsbeleg dieser Position werden geprüft."
  let cited := match p.kind with
    | .asset _ => [r.source]
    | .debt _ => [r.source,debtValueSource]
  let base := emit ("stichtagsbezogene-bewertung-" ++ p.id) p.subject value cited (p.measured s r) (r.mark s)
  match p.kind with
  | .asset valuation => base :: (valuation.farmRules s p.id r).map (fun row =>
      {row with guard := .all [p.membership s r,row.guard]})
  | .debt _ => [base]

structure Ledger where
  scope : Scope
  id : String
  positions : List Position
  complete : Evidence := .unknown
  deriving Repr

def Ledger.identified (l : Ledger) (s : Schedule) (source : String) : Guard := .all [
  .check "Das Verzeichnis ist für den konkreten Ehegatten und dieselbe Rechnung bezeichnet"
    (l.scope == s.scope && !l.id.isEmpty),
  fact source "Der Bestand ist für den maßgeblichen Stichtag vollständig festgestellt" l.complete,
  if (l.positions.map (·.id)).Nodup then .top
  else fact source "Das Bestandsverzeichnis enthält dieselbe Vermögensposition mehrfach" .disputed]

def Ledger.measured (l : Ledger) (s : Schedule) (r : ReferencePoint) : Guard :=
  .all ([l.identified s r.source,r.guard s ((r.mark s).getD 0)] ++
    l.positions.map (·.measured s r))

def Ledger.total (l : Ledger) (s : Schedule) (r : ReferencePoint) : Option Int := do
  if (l.measured s r).established then
    return (← l.positions.mapM (·.signedValue s r)).sum
  else none

inductive AcquisitionGround where
  | onDeath | prospectiveInheritance | gift | endowment | outside
  deriving Repr

def AcquisitionGround.established (g : AcquisitionGround) (evidence : Evidence) : Guard :=
  match g with
  | .outside => fact acquisitionAdditionSource "Ein gesetzlich privilegierter Zuerwerb liegt vor" .no
  | .onDeath => fact acquisitionAdditionSource "Vermögen wurde von Todes wegen erworben" evidence
  | .prospectiveInheritance =>
    fact acquisitionAdditionSource "Vermögen wurde mit Rücksicht auf ein zukünftiges Erbrecht erworben" evidence
  | .gift => fact acquisitionAdditionSource "Vermögen wurde durch Schenkung erworben" evidence
  | .endowment => fact acquisitionAdditionSource "Vermögen wurde als Ausstattung erworben" evidence

structure AcquisitionPosition where
  position : Position
  attributedToIncome : Evidence := .unknown
  deriving Repr

def AcquisitionPosition.outsideIncome (p : AcquisitionPosition) : Guard :=
  .deny (fact incomeExceptionSource "Die konkret bezeichnete Vermögensposition ist nach ihren Umständen den Einkünften zuzurechnen"
    p.attributedToIncome)

def AcquisitionPosition.value (p : AcquisitionPosition) (s : Schedule) (acquiredAt : Tick) : Option Int :=
  let r := ReferencePoint.privilegedAcquisition acquiredAt
  if !(p.position.membership s r).established then none
  else if p.outsideIncome.established false then some 0
  else if p.outsideIncome.established then p.position.signedValue s r
  else none

structure PrivilegedAcquisition where
  scope : Scope
  id : String
  acquiredAt : Tick
  ground : AcquisitionGround
  legallyAcquiredOnThisGround : Evidence := .unknown
  acquiredWhileThisRegimeGoverned : Evidence := .unknown
  parts : List AcquisitionPosition := []
  complete : Evidence := .unknown
  deriving Repr

def PrivilegedAcquisition.withinAccountingPeriod (a : PrivilegedAcquisition) (s : Schedule) : Guard :=
  let source := acquisitionAdditionSource
  let actualEnd := match s.termination.ended.time with
    | some endedAt =>
      if (s.termination.equalizationApplies s.regime).established then
        .check "Zuerwerb liegt bis zur feststehenden tatsächlichen Beendigung dieses Güterstands" (a.acquiredAt ≤ endedAt)
      else Guard.top
    | none => .top
  let earlierCutoff := match s.cutoff with
    | .divorceProceeding proposed applicability | .earlyApplication proposed applicability =>
      if a.acquiredAt ≤ proposed then .top
      else match applicability with
      | .yes =>
        if (s.finish source).established then
          .check "Zuerwerb liegt bis zum rechtlich maßgeblichen früheren Berechnungsstichtag" (a.acquiredAt ≤ proposed)
        else gap source "Die Vorverlagerung des Berechnungsstichtags ist für diese Rechnung belegt"
      | .no => .top
      | .unknown => gap source "Der angegebene frühere Berechnungsstichtag ist für diesen Fall anwendbar"
      | .disputed => fact source "Maßgeblichkeit des angegebenen früheren Berechnungsstichtags ist streitig" .disputed
    | .termination .yes => .top
    | .termination .disputed | .disputed =>
      fact source "Der für den Zuerwerb maßgebliche Berechnungsstichtag ist streitig" .disputed
    | .termination _ | .unknown =>
      gap source "Eine mögliche Vorverlagerung vor den Zuerwerb oder der maßgebliche Endstichtag ist rechtlich geklärt"
  .all [actualEnd,earlierCutoff]

def PrivilegedAcquisition.qualifies (a : PrivilegedAcquisition) (s : Schedule) : Guard := .all [
  s.start acquisitionAdditionSource,
  .check "Zuerwerb gehört zu demselben Ehegatten und folgt zeitlich auf den Eintritt in den Güterstand"
    (a.scope == s.scope && !a.id.isEmpty && s.entryAt < a.acquiredAt && a.acquiredAt ≤ s.regime.marriage.asOf),
  a.withinAccountingPeriod s,
  fact acquisitionAdditionSource "Der Zuerwerb liegt in der Zeit, in der dieser Güterstand rechtlich bestand"
    a.acquiredWhileThisRegimeGoverned,
  a.ground.established a.legallyAcquiredOnThisGround]

def PrivilegedAcquisition.review (a : PrivilegedAcquisition) (s : Schedule) : Guard :=
  let r := ReferencePoint.privilegedAcquisition a.acquiredAt
  .all ([a.qualifies s,
    fact acquisitionAdditionSource "Die Vermögenspositionen und zugehörigen Verbindlichkeiten des Zuerwerbs sind vollständig" a.complete,
    if (a.parts.map (·.position.id)).Nodup then .top
    else fact acquisitionAdditionSource "Dem Zuerwerb wird dieselbe Position mehrfach zugeordnet" .disputed] ++
    a.parts.map (fun p =>
      .all [p.position.membership s r,.any [.deny p.outsideIncome,.all [p.outsideIncome,p.position.measured s r]]]))

def PrivilegedAcquisition.contribution (a : PrivilegedAcquisition) (s : Schedule) : Option Int := do
  if (a.qualifies s).established false then some 0
  else if (a.review s).established then return (← a.parts.mapM (·.value s a.acquiredAt)).sum
  else none

def PrivilegedAcquisition.rules (a : PrivilegedAcquisition) (s : Schedule) : List (Branch String) :=
  let source := acquisitionAdditionSource
  let r := ReferencePoint.privilegedAcquisition a.acquiredAt
  let label := match a.contribution s with
    | some number => s!"In der Anfangsrechnung berücksichtigt der Zuerwerb nach Abzug der zugehörigen Schulden {number} {s.scope.comparisonUnit}."
    | none => "Grund und Betrag der Hinzurechnung zum Anfangsvermögen werden geprüft."
  [emit ("hinzurechnung-zum-anfangsvermoegen-" ++ a.id) a.id label [source] (a.review s) (some a.acquiredAt)] ++
  a.parts.flatMap (fun p =>
    emit ("einkunft-aus-zuerwerb-ausgeschlossen-" ++ p.position.id) p.position.subject
      "Diese den Einkünften zugerechnete Position bleibt bei der Hinzurechnung zum Anfangsvermögen außer Ansatz."
      [incomeExceptionSource] (.all [a.qualifies s,p.position.membership s r,.deny p.outsideIncome]) (some a.acquiredAt) ::
    ((p.position.rules s r).map (fun row => { row with
      guard := .all [row.guard,a.qualifies s,p.outsideIncome] })))

structure LossConduct where
  unremuneratedGift : Evidence := .unknown
  compliedWithMoralDuty : Evidence := .unknown
  compliedWithDecency : Evidence := .unknown
  squanderedAssets : Evidence := .unknown
  intendedDisadvantage : Evidence := .unknown
  otherSpouseConsentedToThisGift : Evidence := .unknown
  otherSpouseConsentedToThisWaste : Evidence := .unknown
  deriving Repr

def LossConduct.gift (c : LossConduct) : Guard := .all [
  fact lossGiftSource "Die konkrete Vermögensminderung wurde durch eine unentgeltliche Zuwendung verursacht" c.unremuneratedGift,
  .deny (fact lossGiftSource "Die Zuwendung erfüllte eine sittliche Pflicht" c.compliedWithMoralDuty),
  .deny (fact lossGiftSource "Die Zuwendung nahm eine auf den Anstand gebotene Rücksicht" c.compliedWithDecency)]

def LossConduct.waste (c : LossConduct) : Guard :=
  fact lossWasteSource "Die konkret bezeichnete Vermögensminderung beruht auf Verschwendung" c.squanderedAssets

def LossConduct.intent (c : LossConduct) : Guard :=
  fact lossIntentSource "Gerade die zugeordnete Handlung wurde in der Absicht vorgenommen, den anderen Ehegatten zu benachteiligen"
    c.intendedDisadvantage

def LossConduct.giftConsent (c : LossConduct) : Guard :=
  fact lossConsentSource "Der andere Ehegatte war mit dieser konkreten unentgeltlichen Zuwendung einverstanden"
    c.otherSpouseConsentedToThisGift

def LossConduct.wasteConsent (c : LossConduct) : Guard :=
  fact lossConsentSource "Der andere Ehegatte war mit dieser konkreten Verschwendung einverstanden"
    c.otherSpouseConsentedToThisWaste

structure TenYearsReview where
  scope : Scope
  terminationFile : String
  referenceAt : Tick
  latestQualifyingLoss : Tick
  legallyDeterminedInclusiveTenYearBoundary : Evidence := .unknown
  deriving Repr

def TenYearsReview.excludes (t : TenYearsReview) (s : Schedule) (lossAt : Tick) : Guard :=
  if t.scope != s.scope || t.terminationFile != s.termination.docket ||
      s.closingAt != some t.referenceAt || t.referenceAt ≤ t.latestQualifyingLoss then
    gap longAgoSource "Der Zehnjahresstichtag ist dem maßgeblichen Berechnungsende zugeordnet"
  else
    let boundary := match t.legallyDeterminedInclusiveTenYearBoundary with
      | .yes => fact longAgoSource "Die kalenderrechtliche Zehnjahresgrenze ist einschließlich ihrer Randzeit bestimmt" .yes
      | .disputed => fact longAgoSource "Die kalenderrechtliche Zehnjahresgrenze ist streitig" .disputed
      | _ => gap longAgoSource "Die kalenderrechtliche Zehnjahresgrenze ist ermittelt"
    .all [boundary,.check "Die Minderung trat mindestens zehn Jahre vor dem maßgeblichen Stichtag ein"
      (lossAt ≤ t.latestQualifyingLoss)]

structure LossReview where
  scope : Scope
  id : String
  actionAt : Tick
  occurredAt : Tick
  provenDepletionByThisAction : Evidence := .unknown
  conduct : LossConduct
  loss : Amount
  amountMeasuresDepletionByThisAction : Evidence := .unknown
  tenYears : Option TenYearsReview := none
  deriving Repr

def LossReview.bound (l : LossReview) (s : Schedule) (source : String) : Guard := .all [
  s.finish source,
  .check "Handlung und Vermögensminderung sind dem geprüften Ehegatten und der Zugewinngemeinschaft zugeordnet"
    (l.scope == s.scope && !l.id.isEmpty),
  (match s.closingAt with
  | some closingAt => .check "Der Ehegatte handelte nach Eintritt. Die dadurch eingetretene Minderung liegt bis zum maßgeblichen Berechnungsstichtag."
      (s.entryAt < l.actionAt && l.actionAt ≤ l.occurredAt && l.occurredAt ≤ closingAt)
  | none => gap source "Eintritt und Endstichtag des Güterstands sind der Vermögensminderung zeitlich zugeordnet"),
  fact source "Das Endvermögen wurde durch diese konkrete Handlung vermindert" l.provenDepletionByThisAction]

def LossReview.excludedByAge (l : LossReview) (s : Schedule) : Guard :=
  match l.tenYears with
  | some t => t.excludes s l.occurredAt
  | none => gap longAgoSource "Ein Zehnjahresbefund für diesen Fall liegt vor"

def LossReview.measured (l : LossReview) (s : Schedule) : Guard := .all [
  l.loss.bound s (.depletion l.occurredAt),
  fact lossValueSource "Der Bewertungsbetrag beziffert genau die durch diese Handlung eingetretene Minderung"
    l.amountMeasuresDepletionByThisAction]

def LossReview.added (l : LossReview) (s : Schedule) : Guard := .all [
  l.bound s lossValueSource,
  .deny (l.excludedByAge s),
  .any [
    .all [l.conduct.gift,.deny l.conduct.giftConsent],
    .all [l.conduct.waste,.deny l.conduct.wasteConsent],
    l.conduct.intent]]

def LossReview.contribution (l : LossReview) (s : Schedule) : Option Nat :=
  if (l.added s).established false then some 0
  else if (Guard.all [l.added s,l.measured s]).established then l.loss.amount
  else none

def LossReview.rules (l : LossReview) (s : Schedule) : List (Branch String) :=
  let amount := match l.contribution s with
    | some n => s!"Die nachgewiesene Vermögensminderung erhöht das Endvermögen um {n} {s.scope.comparisonUnit}."
    | none => "Eine Hinzurechnung hängt von der rechtlichen Einordnung und dem Wert der Vermögensminderung ab."
  let result := fun id label sources guard => emit (id ++ "-" ++ l.id) l.id label sources guard (some l.occurredAt)
  let base := l.bound s lossValueSource
  let age := l.excludedByAge s
  let amountGuard := l.measured s
  let valueAdded := Guard.all [base,.deny age,amountGuard]
  [result "wert-der-vermoegensminderung" amount [lossValueSource] (.all [l.added s,amountGuard]),
   result "hinzurechnung-wegen-unentgeltlicher-zuwendung" "Die bezifferte Vermögensminderung ist wegen der unentgeltlichen Zuwendung hinzuzurechnen."
     [lossGiftSource] (.all [valueAdded,l.conduct.gift,.deny l.conduct.giftConsent]),
   result "hinzurechnung-wegen-verschwendung" "Die bezifferte Vermögensminderung ist wegen der Verschwendung hinzuzurechnen."
     [lossWasteSource] (.all [valueAdded,l.conduct.waste,.deny l.conduct.wasteConsent]),
   result "hinzurechnung-wegen-benachteiligungsabsicht" "Die bezifferte Vermögensminderung ist wegen der Benachteiligungsabsicht hinzuzurechnen."
     [lossIntentSource] (.all [valueAdded,l.conduct.intent]),
   result "keine-hinzurechnung-zehnjahresgrenze" "Die Vermögensminderung liegt mindestens zehn Jahre vor dem maßgeblichen Stichtag."
     [longAgoSource] (.all [base,age,.any [l.conduct.gift,l.conduct.waste,l.conduct.intent]]),
   result "keine-hinzurechnung-einverstaendnis" "Das Einverständnis des anderen Ehegatten nimmt die konkret bezeichnete Zuwendung oder Verschwendung von der Hinzurechnung aus."
     [lossConsentSource] (.all [base,
       .any [.all [l.conduct.gift,l.conduct.giftConsent],.all [l.conduct.waste,l.conduct.wasteConsent]]])]

structure SeparationDisclosure where
  scope : Scope
  record : String
  separatedAt : Tick
  disclosure : Event
  reportedNet : Option Int := none
  legallyRelevantDisclosureByThisSpouseAtSeparation : Evidence := .unknown
  comparableToTheClosingAccount : Evidence := .unknown
  deriving Repr

def SeparationDisclosure.burden (d : SeparationDisclosure) (s : Schedule) (l : Ledger) : Guard := .all [
  s.finish burdenSource,l.measured s .closing,
  .check "Auskunft betrifft denselben Ehegatten und ist als Auskunft zum Trennungszeitpunkt bezeichnet"
    (d.scope == s.scope && !d.record.isEmpty),
  d.disclosure.byCutoff burdenSource "Die Auskunft ist bis zum Prüfzeitpunkt erteilt worden" s.regime.marriage.asOf,
  (match d.disclosure.time,s.closingAt with
  | some statementAt,some closingAt =>
    .check "Der Gegenstand der Auskunft liegt beim Trennungszeitpunkt innerhalb des Güterstands"
      (s.entryAt ≤ d.separatedAt && d.separatedAt ≤ closingAt && d.separatedAt ≤ statementAt)
  | _,_ => gap burdenSource "Trennungszeit, Auskunft und maßgeblicher Endstichtag sind zeitlich zugeordnet"),
  fact burdenSource "Die Auskunft wurde gerade von diesem Ehegatten über sein Vermögen im Trennungszeitpunkt erteilt"
    d.legallyRelevantDisclosureByThisSpouseAtSeparation,
  fact burdenSource "Die in der Auskunft genannte Summe steht auf der für den Vergleich notwendigen Grundlage"
    d.comparableToTheClosingAccount,
  match l.total s .closing,d.reportedNet with
  | some ending,some reported =>
    .check s!"Endvermögen aus dem Bestand ({ending}) ist geringer als in der Auskunft genanntes Vermögen ({reported})"
      (ending < reported)
  | _,_ => gap burdenSource "Vermögen bei Trennung und bei Endstichtag liegen als vergleichbare Beträge vor"]

def SeparationDisclosure.rule (d : SeparationDisclosure) (s : Schedule) (l : Ledger) : Branch String :=
  emit "darlegungs-und-beweislast-fuer-vermoegensrueckgang" d.record
    "Dieser Ehegatte muss darlegen und beweisen, dass der Vermögensrückgang gegenüber seiner Auskunft zum Trennungszeitpunkt auf keiner der in Absatz 2 Satz 1 bezeichneten Handlungen beruht."
    [burdenSource] (d.burden s l) s.closingAt

structure GainFile where
  schedule : Schedule
  opening : Ledger
  acquire : List PrivilegedAcquisition := []
  acquireComplete : Evidence := .unknown
  closing : Ledger
  loss : List LossReview := []
  lossFileComplete : Evidence := .unknown
  disclosed : Option SeparationDisclosure := none
  deriving Repr

private def namedAsset (position : Position) (person : Scope) (id : String) : Bool :=
  match position.kind with
  | .asset _ => position.scope == person && position.id == id
  | .debt _ => false

private def holdingEvidence (present absent : Guard) : Evidence :=
  if present.established then .yes else
  if absent.established then .no else .unknown

private def combineEvidence (reported supported : Evidence) : Evidence :=
  if reported == .disputed || supported == .disputed ||
      (reported == .yes && supported == .no) || (reported == .no && supported == .yes) then .disputed
  else if supported == .unknown then reported else supported

def GainFile.openingHolding (g : GainFile) (p : Position) : Evidence :=
  let s := g.schedule
  let fromStart := g.opening.positions.filter (namedAsset · s.scope p.id)
  let fromLater := g.acquire.flatMap (fun a =>
    let point := ReferencePoint.privilegedAcquisition a.acquiredAt
    (a.parts.filter (fun part => namedAsset part.position s.scope p.id)).map (fun part =>
      .all [a.qualifies s,part.position.membership s point,part.outsideIncome]))
  let present := Guard.any ((fromStart.map (·.membership s .entry)) ++ fromLater)
  let absent := Guard.all [g.opening.identified s openingNetSource,
    fact acquisitionAdditionSource "Der Bestand privilegierter Zuerwerbe ist vollständig erschlossen" g.acquireComplete,
    .deny present]
  holdingEvidence present absent

def GainFile.closingHolding (g : GainFile) (p : Position) : Evidence :=
  let s := g.schedule
  let fromClosing := g.closing.positions.filter (namedAsset · s.scope p.id)
  let present := Guard.any (fromClosing.map (·.membership s .closing))
  let absent := Guard.all [g.closing.identified s closingNetSource,.deny present]
  holdingEvidence present absent

private def chooseExpected (first second : ExpectedOperation) (owner : String) : ExpectedOperation :=
  let a := first.supports owner
  let b := second.supports owner
  if (a.established && b.established false) || (b.established && a.established false) ||
      a.gaps.any (·.evidence == .disputed) || b.gaps.any (·.evidence == .disputed) then .disputed
  else if a.established || a.established false then first
  else if b.established || b.established false then second
  else .unknown

private def ExpectedOperation.merge (first second : ExpectedOperation) (owner : String) : ExpectedOperation :=
  match first,second with
  | .byOwner continues resumes,.byOwner continuesOther resumesOther =>
    .byOwner (combineEvidence continues continuesOther) (combineEvidence resumes resumesOther)
  | .byDescendant who kin continues resumes,.byDescendant other kinOther continuesOther resumesOther =>
    if who == other then
      .byDescendant who (combineEvidence kin kinOther) (combineEvidence continues continuesOther) (combineEvidence resumes resumesOther)
    else chooseExpected first second owner
  | _,_ => chooseExpected first second owner

private def FarmReview.merge (a b : FarmReview) : FarmReview := {
  a with
  isAgriculturalOrForestryEnterprise := combineEvidence a.isAgriculturalOrForestryEnterprise b.isAgriculturalOrForestryEnterprise
  enterpriseTracedToOpeningAssets := combineEvidence a.enterpriseTracedToOpeningAssets b.enterpriseTracedToOpeningAssets
  enterpriseTracedToClosingAssets := combineEvidence a.enterpriseTracedToClosingAssets b.enterpriseTracedToClosingAssets
  ownerIsSubjectToClaimUnder1378_1 :=
    if a.claim == b.claim then combineEvidence a.ownerIsSubjectToClaimUnder1378_1 b.ownerIsSubjectToClaimUnder1378_1
    else .disputed
  operation := ExpectedOperation.merge a.operation b.operation a.scope.person
}

private def farmAssignedTo (r : FarmReview) (s : Schedule) (p : Position) : Bool :=
  r.scope == s.scope && r.enterprise == p.id && !r.claim.isEmpty

private def GainFile.qualificationsFor (g : GainFile) (p : Position) : List FarmReview :=
  let s := g.schedule
  let later := g.acquire.flatMap (fun a =>
    if (a.qualifies s).established false then []
    else (a.parts.filter (fun part => !part.outsideIncome.established false)).map (·.position))
  let records := g.opening.positions ++ later ++ g.closing.positions
  records.filterMap (fun other => do
    if !(namedAsset other s.scope p.id) || other.attributedInThisAccountingPosition == .no then none else
      match other.kind with
      | .asset value =>
        let review ← value.farmReview
        if farmAssignedTo review s p then some review else none
      | .debt _ => none)

private def GainFile.sharedFarmReview (g : GainFile) (p : Position) : Option FarmReview :=
  match g.qualificationsFor p with
  | [] => none
  | first :: rest =>
    let qualification := rest.foldl FarmReview.merge first
    some {qualification with
      enterpriseTracedToOpeningAssets := combineEvidence qualification.enterpriseTracedToOpeningAssets (g.openingHolding p)
      enterpriseTracedToClosingAssets := combineEvidence qualification.enterpriseTracedToClosingAssets (g.closingHolding p)}

def GainFile.checkedPosition (g : GainFile) (p : Position) : Position :=
  match p.kind with
  | .asset value =>
    let shared := g.sharedFarmReview p
    let amended := match value with
      | .ordinary ordinary =>
        match shared with
        | some f => AssetValue.enterpriseWithoutYield f ordinary
        | none => value
      | .enterprise original ordinary derivedYield =>
        if farmAssignedTo original g.schedule p then .enterprise (shared.getD original) ordinary derivedYield
        else .enterpriseWithoutYield (shared.getD original) ordinary
      | .enterpriseWithoutYield original ordinary =>
        .enterpriseWithoutYield (shared.getD original) ordinary
    {p with kind := .asset amended}
  | .debt _ => p

def GainFile.checkedOpening (g : GainFile) : Ledger :=
  {g.opening with positions := g.opening.positions.map g.checkedPosition}

def GainFile.checkedAcquisitions (g : GainFile) : List PrivilegedAcquisition :=
  g.acquire.map (fun a =>
    {a with parts := a.parts.map (fun p => {p with position := g.checkedPosition p.position})})

def GainFile.checkedClosing (g : GainFile) : Ledger :=
  {g.closing with positions := g.closing.positions.map g.checkedPosition}

def GainFile.openingContributions (g : GainFile) : Guard := .all [
  fact acquisitionAdditionSource "Die Zahl der unter diesem Güterstand zu prüfenden Zuerwerbe ist vollständig ermittelt" g.acquireComplete,
  if (g.acquire.map (·.id)).Nodup then .top
  else fact acquisitionAdditionSource "Derselbe Zuerwerb ist mehr als einmal erfasst" .disputed,
  .all (g.checkedAcquisitions.map (fun a => .any [.deny (a.qualifies g.schedule),a.review g.schedule]))]

def GainFile.closingContributions (g : GainFile) : Guard := .all [
  fact lossValueSource "Die für diese Rechnung maßgeblichen Vermögensminderungen sind vollständig zugeordnet" g.lossFileComplete,
  if (g.loss.map (·.id)).Nodup then .top
  else fact lossValueSource "Dieselbe Vermögensminderung ist mehrfach erfasst" .disputed,
  .all (g.loss.map (fun l => .any [.deny (l.added g.schedule),.all [l.added g.schedule,l.measured g.schedule]]))]

def GainFile.openingBalance (g : GainFile) : Option Int := do
  let ordinary ← g.checkedOpening.total g.schedule .entry
  if g.openingContributions.established then
    let added ← g.checkedAcquisitions.mapM (·.contribution g.schedule)
    return ordinary + added.sum
  else none

def GainFile.closingBalance (g : GainFile) : Option Int := do
  let actual ← g.checkedClosing.total g.schedule .closing
  if g.closingContributions.established then
    let added ← g.loss.mapM (·.contribution g.schedule)
    return actual + Int.ofNat added.sum
  else none

def gainFrom (opening closing : Int) : Nat := (closing - opening).toNat

theorem gain_zero_iff_closing_does_not_exceed_opening (opening closing : Int) :
    gainFrom opening closing = 0 ↔ closing ≤ opening := by
  unfold gainFrom
  constructor
  · intro zero
    apply Int.le_of_sub_nonpos
    cases difference : closing - opening with
    | ofNat n =>
      rw [difference] at zero
      change n = 0 at zero
      rw [zero]
      exact Int.le_refl _
    | negSucc n => exact Int.negSucc_le_zero n
  · intro h
    exact Int.toNat_of_nonpos (Int.sub_nonpos_of_le h)

def GainFile.gain (g : GainFile) : Option Nat := do
  let opening ← g.openingBalance
  let closing ← g.closingBalance
  return gainFrom opening closing

private def quantified (label : String) (value : Option Int) (unit : String) : String :=
  match value with
  | some n => s!"{label} beträgt {n} {unit}."
  | none => s!"Der Betrag für {label} bleibt bei der derzeitigen Beleglage offen."

def GainFile.rules (g : GainFile) : List (Branch String) :=
  let s := g.schedule
  let person := s.scope.marriage.marriage ++ " / " ++ s.scope.person
  let begin := g.checkedOpening
  let finish := g.checkedClosing
  let started := begin.measured s .entry
  let ended := finish.measured s .closing
  let openingKnown := Guard.all [started,g.openingContributions]
  let closingKnown := Guard.all [ended,g.closingContributions]
  let opening := begin.total s .entry
  let closing := finish.total s .closing
  let debtCheck := fun (book : Ledger) (r : ReferencePoint) measured =>
    let debts := book.positions.filter (fun p => match p.kind with | .debt _ => true | _ => false)
    let deducted := debts.all (fun p => match p.kind with
      | .debt amount => p.signedValue s r == amount.amount.map (fun n => -(Int.ofNat n))
      | .asset _ => false)
    Guard.all [measured,.check "Im Verzeichnis stehen konkrete Verbindlichkeiten" !debts.isEmpty,
      .check "Der Rechnungsposten zieht jede zugeordnete Verbindlichkeit in voller Höhe ab" deducted]
  [emit "nettovermögen-beim-eintritt" person
    (quantified "Das Vermögen abzüglich der Schulden im Eintrittszeitpunkt" opening s.scope.comparisonUnit)
    [openingNetSource] started (some s.entryAt),
   emit "anfangsschulden-auch-ueber-vermoegen-hinaus" person
    "Bei der Ermittlung des Anfangsvermögens werden die Verbindlichkeiten vollständig abgezogen."
    [openingDebtSource] (debtCheck begin .entry started) (some s.entryAt),
   emit "anfangsvermoegen-mit-zuerwerben" person
    (quantified "Das Anfangsvermögen einschließlich der privilegierten Nettoerwerbe" g.openingBalance s.scope.comparisonUnit)
    [openingNetSource] openingKnown (some s.entryAt),
   emit "nettovermögen-am-endstichtag" person
    (quantified "Das Vermögen abzüglich der Schulden vor Hinzurechnungen am Endstichtag" closing s.scope.comparisonUnit)
    [closingNetSource] ended s.closingAt,
   emit "endschulden-auch-ueber-vermoegen-hinaus" person
    "Bei der Ermittlung des Endvermögens werden die Verbindlichkeiten vollständig abgezogen."
    [closingDebtSource] (debtCheck finish .closing ended) s.closingAt,
   emit "endvermoegen-mit-hinzurechnungen" person
    (quantified "Das Endvermögen einschließlich der maßgeblichen Vermögensminderungen" g.closingBalance s.scope.comparisonUnit)
    [closingNetSource] closingKnown s.closingAt,
   emit "betrag-des-zugewinns" person (quantified "Der Zugewinn" (g.gain.map Int.ofNat) s.scope.comparisonUnit)
    [gainSource] (.all [openingKnown,closingKnown]) s.closingAt] ++
  begin.positions.flatMap (·.rules s .entry) ++
  g.checkedAcquisitions.flatMap (·.rules s) ++
  finish.positions.flatMap (·.rules s .closing) ++
  g.loss.flatMap (·.rules s) ++
  (g.disclosed.toList.map (·.rule s finish))

end GermanLegalLean.BGB.AccruedGainsAccounting
