import GermanLegalLean.Statutes.BGB.EstateInventory

namespace GermanLegalLean.BGB.EstateInventoryAndDefenses

open InheritanceAcceptance (Observed)
open EstateInterimAdministration (Estate ProbateCourt AcceptanceState)
open EstateLiabilities (Party Claim AccessToRestriction)
open EstateInventory (Matter Filing Clock)

private def jointNoticeId := "bgb.2008.1.1.deadline-also-determined-for-spouse"
private def jointExpiryId := "bgb.2008.1.2.spouse-deadline-protects-heir"
private def spouseInventoryId := "bgb.2008.1.3.spouse-inventory-benefits-heir"
private def afterCommunityId := "bgb.2008.2.1.rules-after-community-ended"
private def presumptionId := "bgb.2009.1.relative-presumption-of-estate-assets"
private def inspectionId := "bgb.2010.1.inspect-inventory-on-credible-interest"
private def fiscalNoDeadlineId := "bgb.2011.1.statutory-fiscus-no-inventory-deadline"
private def fiscalInformationId := "bgb.2011.2.statutory-fiscus-owes-information"
private def curatorNoDeadlineId := "bgb.2012.1.1.curator-no-inventory-deadline"
private def curatorInformationId := "bgb.2012.1.2.curator-owes-information"
private def curatorNoWaiverId := "bgb.2012.1.3.curator-cannot-waive-restriction"
private def administratorId := "bgb.2012.2.1.corresponding-rules-for-administrator"
private def generalUnrestrictedId := "bgb.2013.1.1.general-unrestricted-liability-effects"
private def preservationId := "bgb.2013.1.2.earlier-restriction-preserved"
private def individualUnrestrictedId := "bgb.2013.2.1.individual-creditor-effect-only"
private def threeMonthsId := "bgb.2014.1.three-month-defense-ends-on-inventory"
private def summonsDefenseId := "bgb.2015.1.1.defense-during-creditor-summons"
private def summonsFinalityId := "bgb.2015.3.1.finality-ends-summons"
private def unrestrictedExceptionId := "bgb.2016.1.1.no-suspensive-defense-if-unrestricted"
private def securedExceptionId := "bgb.2016.2.1.secured-creditor-exclusion-except-later-seizure"
private def curatorStartId := "bgb.2017.1.earlier-curator-appointment-starts-periods"
private def priorExpiryId := "bgb.1994.1.2.unrestricted-liability-on-expiry"
private def priorMisconductId := "bgb.2005.1.1.intentional-material-omission-or-false-debt"
private def priorInformationId := "bgb.2005.1.2.refusal-or-intentional-substantial-delay"

private def branch (id subject outcome : String) (sources : List String) (guard : Guard)
    (time : Option Tick := none) : Branch String := ⟨id, sources, subject, outcome, guard, time⟩

private def packageCase (c : Estate) (findings : List (Branch String))
    (issues : List String := []) : PackageCase :=
  let premises := (findings.flatMap (·.guard.premises)).eraseDups
  let issues := issues ++ if premises.any (·.evidence == .disputed) then
    ["Mindestens eine Fallprämisse ist widersprüchlich belegt."] else []
  ⟨c.id, c.description, findings, some c.asOf, premises, issues⟩

private def earlier (label : String) (a b : Option Tick) (refs : List String) : Guard := match a, b with
  | some earlier, some later => if earlier == later then .fact (label ++ ": Reihenfolge bei gleicher Zeitmarke offen") .unknown refs
    else .check s!"{label}: t={earlier} liegt vor t={later}" (earlier < later)
  | _, _ => .fact (label ++ ": beide Zeitpunkte belegt") .unknown refs

private def openEvidence (label : String) (evidence : Evidence) (refs : List String) : Guard :=
  .fact label (if evidence == .disputed then .disputed else .unknown) refs

structure DebtScope where
  context : Estate
  heir : Party
  claim : Claim
  share : String
  deriving Repr

def DebtScope.checked (f : DebtScope) (t : Tick) (refs : List String) : Guard := .all [
  f.context.contextAt t, f.heir.qualified f.context refs, f.claim.qualified f.context f.heir refs,
  .check "Berührter Erbteil und Forderungsausschnitt bezeichnet" (!f.share.isEmpty)]

def DebtScope.sameMatter (f : DebtScope) (m : Matter) : Bool :=
  f.context.estate == m.context.estate && f.context.decedent == m.context.decedent &&
    f.context.fallAt == m.context.fallAt && f.context.asOf == m.context.asOf &&
    f.heir.heir == m.heir.heir && f.share == m.share

namespace CommunityProperty

inductive Continuity where
  | ongoing (verified : Evidence)
  | ended (termination : Observed) (assetsStillInCommunity : Evidence)
  | unsettled
  deriving Repr

inductive Management where
  | heirAlone | spouseAlone | joint | unsettled
  deriving BEq, Repr

def Management.bySpouse : Management → Guard
  | .spouseAlone | .joint => .top
  | .heirAlone => .bottom
  | .unsettled => .fact "Anderer Ehegatte allein oder gemeinschaftlich zur Verwaltung berufen" .unknown [jointNoticeId]

structure SecondOrder where
  originalOrder : String
  estate : String
  share : String
  spouse : String
  court : String
  determinedAgainstSpouse : Observed := {}
  validAsAgainstSpouse : Evidence := .unknown
  spouseDeadline : Option Tick := none
  legallyDeterminedDeadline : Evidence := .unknown
  deriving Repr

structure SpouseInventory where
  book : String
  estate : String
  share : String
  spouse : String
  court : String
  submitted : Observed := {}
  legallyErected : Evidence := .unknown
  deriving Repr

structure Facts where
  timeline : EstateInventory.Timeline.Facts
  spouse : String
  qualifiedSpousalRelationship : Evidence := .unknown
  inheritanceIsCommunityProperty : Evidence := .unknown
  continuity : Continuity := .unsettled
  management : Management := .unsettled
  addressedToSpouse : Option SecondOrder := none
  spouseInventory : Option SpouseInventory := none
  deriving Repr

def Facts.common (f : Facts) : Guard :=
  let m := f.timeline.matter
  .all [m.scope m.context.asOf [jointNoticeId, spouseInventoryId],
    .check "Zwei verschiedene Ehegatten und derselbe Erbteil sind bezeichnet"
      (!f.spouse.isEmpty && f.spouse != m.heir.heir),
    .fact "Gütergemeinschaft zwischen den beiden bezeichneten Personen rechtlich festgestellt"
      f.qualifiedSpousalRelationship [jointNoticeId, afterCommunityId],
    .fact "Gerade diese Erbschaft gehört zum maßgeblichen Gesamtgut"
      f.inheritanceIsCommunityProperty [jointNoticeId, afterCommunityId],
    match f.continuity with
    | .ongoing verified => .fact "Gütergemeinschaft besteht im geprüften Zeitraum" verified [jointNoticeId]
    | .ended t remains => .all [t.byTime "Gütergemeinschaft ist beendet" m.context.asOf [afterCommunityId],
      .fact "Erbschaft ist weiterhin dem betroffenen Gesamtgut zugeordnet" remains [afterCommunityId]]
    | .unsettled => .fact "Fortbestand oder Beendigung der maßgeblichen Gütergemeinschaft geprüft" .unknown [afterCommunityId]]

def Facts.validSecondAddress (f : Facts) (s : SecondOrder) : Guard :=
  let m := f.timeline.matter
  .all [f.common,
    .check "Auch der andere Ehegatte ist in genau diesem Beschluss über genau diesen Erbteil adressiert"
      (s.originalOrder == f.timeline.decision.id && s.estate == m.context.estate && s.share == m.share &&
        s.spouse == f.spouse && s.court == m.court.id),
    m.context.observe s.determinedAgainstSpouse "Inventarfrist wurde auch diesem Ehegatten gegenüber bestimmt"
      m.context.asOf [jointNoticeId],
    .fact "Fristbestimmung gegenüber dem anderen Ehegatten ist rechtlich wirksam"
      s.validAsAgainstSpouse [jointNoticeId]]

def Facts.effectiveOrder (f : Facts) : Guard := .all [f.common, f.timeline.validOrder,
  .any [.deny f.management.bySpouse,
    match f.addressedToSpouse with
    | some s => f.validSecondAddress s
    | none => .fact "Erforderliche zusätzliche Fristbestimmung gegenüber anderem Ehegatten belegt" .unknown [jointNoticeId]]]

def Facts.spouseBoundary (f : Facts) : Option Tick := do
  let s ← f.addressedToSpouse
  let fromTime ← s.determinedAgainstSpouse.time
  let cut ← s.spouseDeadline
  if (f.validSecondAddress s).established && s.legallyDeterminedDeadline == .yes && fromTime < cut then some cut else none

def Facts.combinedBoundary (f : Facts) : Option Tick := do
  if !f.effectiveOrder.established then none else
  let own ← f.timeline.finalEnd
  if f.management.bySpouse.established false then some own
  else if f.management.bySpouse.established then
    let other ← f.spouseBoundary
    some (max own other)
  else none

theorem Facts.combinedBoundary_no_earlier (f : Facts) (own other : Tick)
    (order : f.effectiveOrder.established = true)
    (manages : f.management.bySpouse.established = true)
    (notRefuted : f.management.bySpouse.established false = false)
    (ownEnd : f.timeline.finalEnd = some own) (otherEnd : f.spouseBoundary = some other) :
    f.combinedBoundary = some (max own other) ∧ own ≤ max own other ∧ other ≤ max own other := by
  refine ⟨?_, Nat.le_max_left _ _, Nat.le_max_right _ _⟩
  simp [Facts.combinedBoundary, order, manages, notRefuted, ownEnd, otherEnd]

def Facts.effectiveAt (f : Facts) : Option Tick := do
  if !f.effectiveOrder.established then none else
  let own ← f.timeline.decision.served.time
  if f.management.bySpouse.established false then some own else
  let other ← f.addressedToSpouse
  let service ← other.determinedAgainstSpouse.time
  if f.management.bySpouse.established then some (max own service)
  else if service ≤ own then some own else none

def Facts.benefitsHeir (f : Facts) (i : SpouseInventory) : Guard :=
  let m := f.timeline.matter
  .all [f.common,
    .check "Inventar ist vom anderen Ehegatten für diesen Nachlass und Erbteil eingereicht"
      (!i.book.isEmpty && i.estate == m.context.estate && i.share == m.share &&
        i.spouse == f.spouse && i.court == m.court.id),
    m.context.observe i.submitted "Der andere Ehegatte hat das Inventar eingereicht" m.context.asOf [spouseInventoryId],
    .fact "Inventarerrichtung durch den anderen Ehegatten ist rechtlich wirksam"
      i.legallyErected [spouseInventoryId]]

def Facts.findings (f : Facts) : List (Branch String) :=
  let m := f.timeline.matter
  let period := f.combinedBoundary
  [branch "inventory-order-must-address-managing-spouse" f.spouse
    "Die wirksame Fristbestimmung muss auch gegenüber dem anderen Ehegatten erfolgen, wenn dieser das Gesamtgut allein oder gemeinschaftlich verwaltet."
    [jointNoticeId] (.all [f.common, f.management.bySpouse]),
   branch "community-inventory-order-effective" m.share
    "Die Vorschriften über die zusätzliche Adressierung lassen die im Übrigen wirksame Inventarfristbestimmung zu."
    [jointNoticeId] f.effectiveOrder f.effectiveAt,
   branch "community-inventory-period-combined-end" m.share
    "Die Frist des erbenden Ehegatten endet frühestens mit der für den anderen Ehegatten maßgeblichen Inventarfrist."
    [jointExpiryId] (.all [f.effectiveOrder, f.management.bySpouse,
      match period with
      | some t => .fact s!"Gemeinsame Ablaufgrenze für den betroffenen Umfang bei t={t} belegt" .yes [jointExpiryId]
      | none => .fact "Rechtlich bestimmte Ablaufgrenze des anderen Ehegatten festgestellt" .unknown [jointExpiryId]]) period,
   branch "inventory-rules-survive-community-end" m.share
    "Die Vorschriften zur Inventarfrist und Inventarerrichtung gelten auch nach der Beendigung der Gütergemeinschaft."
    [afterCommunityId] (.all [f.common, match f.continuity with
      | .ended _ _ => .top | .ongoing _ => .bottom
      | .unsettled => .fact "Beendigung der Gütergemeinschaft festgestellt" .unknown [afterCommunityId]])] ++
  f.spouseInventory.elim [] (fun i => [branch "spouse-inventory-benefits-heir" m.share
    "Das wirksam vom anderen Ehegatten errichtete Inventar kommt dem erbenden Ehegatten zustatten."
    [spouseInventoryId] (f.benefitsHeir i) i.submitted.time])

def Facts.toPackageCase (f : Facts) : PackageCase := packageCase f.timeline.matter.context f.findings
  ["Zugehörigkeit zum Gesamtgut, gegebenenfalls fortbestehendes Gesamtgut nach Beendigung, Verwaltungsbefugnis, doppelte Adressierung und rechtlich errechnete Fristen sind getrennt. Die Berechnung verwendet die Rechtsbeurteilung der gerichtlichen Fristen."]

end CommunityProperty

namespace InventoryEffect

structure Record where
  qualifiedInventory : EstateInventory.Inventory.Facts
  fileHistoryClosed : Evidence := .unknown
  noDeadlineAppliesAtFiling : Evidence := .unknown
  community : Option CommunityProperty.Facts := none
  noSpecialCommunity : Evidence := .unknown
  deriving Repr

def Record.sameScope (r : Record) (s : DebtScope) : Guard := .check
  "Inventarakte und Forderung betreffen denselben Erblasser, Erben, Nachlass, Erbteil und Bewertungszeitpunkt"
  (s.sameMatter r.qualifiedInventory.timeline.matter)

def Record.communityLink (r : Record) (f : CommunityProperty.Facts) : Guard :=
  let m := r.qualifiedInventory.timeline.matter
  let other := f.timeline.matter
  .check "Gemeinschafts- und Inventarakte betreffen den identischen Erbteil, Beschluss und Bewertungszeitpunkt"
    (m.context.estate == other.context.estate && m.context.decedent == other.context.decedent &&
      m.context.fallAt == other.context.fallAt && m.context.asOf == other.context.asOf &&
      m.heir.heir == other.heir.heir && m.share == other.share &&
      r.qualifiedInventory.timeline.decision.id == f.timeline.decision.id)

def Record.spouseErection (r : Record) (f : CommunityProperty.Facts) (i : CommunityProperty.SpouseInventory) : Guard :=
  .all [r.communityLink f, f.benefitsHeir i,
    r.qualifiedInventory.book.correctSubject r.qualifiedInventory.timeline.matter,
    .check "Die Akte bezeichnet dasselbe Inventar" (i.book == r.qualifiedInventory.book.id)]

def Record.inTime (r : Record) (receipt : Option Tick) (refs : List String) : Guard := match r.community with
  | none => .all [.fact "Für die Fristberechnung greift keine besondere Gütergemeinschaft nach § 2008 ein"
      r.noSpecialCommunity refs, r.qualifiedInventory.inTime receipt refs]
  | some f => .all [r.communityLink f, f.effectiveOrder,
    match receipt, f.combinedBoundary with
    | some t, some stop => .all [
      (if r.qualifiedInventory.restoration.isNone && r.qualifiedInventory.restorationHistoryClosed == .yes
       then .top else openEvidence "Maßgebliche erneute Fristbestimmung nach § 1996 für die Gemeinschaft geklärt"
         r.qualifiedInventory.restorationHistoryClosed refs),
      .check s!"Eingang bei t={t} liegt vor gemeinsamer Ablaufgrenze t={stop}" (t < stop),
      .deny (f.timeline.separation.invalidates f.timeline.matter f.timeline.decision.setAt.time t)]
    | _, _ => .fact "Zeit der Einreichung und kombinierte Ablaufgrenze nach § 2008 sind geklärt" .unknown refs]

/-- Tatsächliche rechtlich beachtliche Errichtung. Der fristwahrende Antrag
    auf amtliche Aufnahme allein ist bewusst kein Ereignis für diese Relation. -/
def Record.erectedBy (r : Record) (t : Tick) : Guard :=
  let inv := r.qualifiedInventory
  let m := inv.timeline.matter
  let remaining := if r.fileHistoryClosed == .yes then Guard.bottom
      else openEvidence "Gerichtsakte zur tatsächlichen Inventarerrichtung bis zur Bezugszeit vollständig"
        r.fileHistoryClosed [threeMonthsId, presumptionId]
  .any [remaining,
    inv.direct.elim .bottom (fun d => .all [d.valid m inv.book,
      m.context.observe d.deed.received "Wirksame Einreichung des Inventars bis zur Bezugszeit" t [threeMonthsId]]),
    inv.official.elim .bottom (fun o => o.fileByNotary.elim .bottom (fun deed => .all [o.submitted m inv.book deed,
      m.context.observe deed.received "Amtliches Inventar bis zur Bezugszeit beim Gericht eingereicht" t [threeMonthsId]])),
    inv.adopt.elim .bottom (fun a => .all [a.valid m inv.book, r.inTime a.declaration.received.time [presumptionId],
      m.context.observe a.declaration.received "Inventar gilt bis zur Bezugszeit als vom Erben eingereicht" t [threeMonthsId]]),
    r.community.elim .bottom (fun f => f.spouseInventory.elim .bottom (fun i => .all [r.spouseErection f i,
      m.context.observe i.submitted "Inventar durch Ehegatten bis zur Bezugszeit errichtet" t [spouseInventoryId]]))]

def Record.timelyErection (r : Record) : Guard :=
  let inv := r.qualifiedInventory
  let m := inv.timeline.matter
  let timely receipt := Guard.any [r.inTime receipt [presumptionId],
    .fact "Zum Zeitpunkt der konkreten Einreichung lief keine für diese Errichtung maßgebliche Inventarfrist"
      r.noDeadlineAppliesAtFiling [presumptionId]]
  let further := if r.fileHistoryClosed == .yes then Guard.bottom
    else openEvidence "Wirksam und rechtzeitig errichtetes Inventar in den Akten vollständig geprüft"
      r.fileHistoryClosed [presumptionId]
  .any [further,
    inv.direct.elim .bottom (fun d => .all [d.valid m inv.book, timely d.deed.received.time]),
    inv.official.elim .bottom (fun o => o.fileByNotary.elim .bottom (fun deed => .all [o.submitted m inv.book deed,
      .any [timely deed.received.time, r.inTime o.application.received.time [presumptionId]]])),
    inv.adopt.elim .bottom (fun a => .all [a.valid m inv.book, r.inTime a.declaration.received.time [presumptionId]]),
    r.community.elim .bottom (fun f => f.spouseInventory.elim .bottom (fun i =>
      .all [r.spouseErection f i, timely i.submitted.time]))]

def Record.expiryInCommunity (r : Record) : Guard :=
  let refs := [jointExpiryId, priorExpiryId]
  let inv := r.qualifiedInventory
  let m := inv.timeline.matter
  let possible := if inv.docketCompleteThroughDeadline == .yes then Guard.bottom
    else openEvidence "Gerichtsakte zu weiteren fristwahrenden Handlungen bis zur gemeinsamen Ablaufgrenze vollständig"
      inv.docketCompleteThroughDeadline refs
  match r.community with
  | none => .fact "Betroffenes Gesamtgut und kombinierte Ablaufgrenze sind festgestellt" .unknown refs
  | some f => .all [r.communityLink f, f.effectiveOrder,
    (if inv.restoration.isNone && inv.restorationHistoryClosed == .yes then .top else
      openEvidence "Erneute Fristbestimmung nach § 1996 für die Gemeinschaft geklärt" inv.restorationHistoryClosed refs),
    (match f.combinedBoundary with
     | some t => .all [.check "Die für beide Ehegatten rechtlich maßgebliche Frist ist zum Bewertungszeitpunkt abgelaufen"
         (t ≤ m.context.asOf), .deny (f.timeline.separation.invalidates m f.timeline.decision.setAt.time t)]
     | none => .fact "Wirksame kombinierte Ablaufgrenze wurde erreicht" .unknown refs),
    .deny (.any [r.timelyErection, possible,
      inv.official.elim .bottom (fun o => .all [o.request m inv.book.id, r.inTime o.application.received.time refs])])]

structure Inspection where
  applicant : String
  file : Filing
  legalInterestMadeCredible : Evidence := .unknown
  allowed : Observed := {}
  lawfullyAllowed : Evidence := .unknown
  deriving Repr

structure Facts where
  inventory : Record
  scope : DebtScope
  inspection : Option Inspection := none
  deriving Repr

def Facts.findings (f : Facts) : List (Branch String) :=
  let inv := f.inventory.qualifiedInventory
  let m := inv.timeline.matter
  let c := m.context
  [branch "inventory-presumption-limited-to-estate-creditor" f.scope.claim.subject
    "Zwischen dem Erben und diesem Nachlassgläubiger wird aufgrund rechtzeitiger Inventarerrichtung vermutet, dass am Erbfall keine weiteren Nachlassgegenstände vorhanden waren."
    [presumptionId] (.all [f.scope.checked c.asOf [presumptionId], f.inventory.sameScope f.scope,
      f.inventory.timelyErection])] ++
  f.inspection.elim [] (fun i =>
    let allowed := Guard.all [i.file.valid m c.asOf i.applicant inv.book.id "Antrag auf Einsicht in dieses Inventar ging ein"
        [inspectionId], f.inventory.erectedBy c.asOf,
      .fact "Der Antragsteller hat ein eigenes rechtliches Interesse glaubhaft gemacht"
        i.legalInterestMadeCredible [inspectionId]]
    [branch "inventory-inspection-must-be-granted" inv.book.id
      "Das Nachlassgericht muss der bezeichneten Person Einsicht in dieses Inventar gestatten."
      [inspectionId] allowed,
     branch "inventory-inspection-permission-observed" i.applicant
      "Die gerichtliche Gestattung der Einsicht ist belegt."
      [inspectionId] (.all [allowed, c.observe i.allowed "Gericht hat die Einsicht gestattet" c.asOf [inspectionId],
        earlier "Antrag vor der Gestattung der Einsicht" i.file.received.time i.allowed.time [inspectionId],
        .fact "Gestattung bezieht sich rechtlich wirksam auf dieses Inventar" i.lawfullyAllowed [inspectionId]]) i.allowed.time])

def Facts.toPackageCase (f : Facts) : PackageCase := packageCase f.inventory.qualifiedInventory.timeline.matter.context f.findings
  ["Die Vermutung ist auf Nachlassgegenstände am Erbfall im Verhältnis zwischen Erben und Nachlassgläubigern bezogen. Zur Einsicht benötigt auch ein Dritter ein glaubhaft gemachtes rechtliches Interesse."]

end InventoryEffect
inductive CuratorBasis where
  | security1960 | claim1961 | another | unsettled
  deriving BEq, Repr

structure CuratorStatus where
  person : String
  estate : String
  basis : CuratorBasis
  appointed : Observed := {}
  lawfullyInOffice : Evidence := .unknown
  forAdministration : Evidence := .unknown
  deriving Repr

def CuratorStatus.qualified (s : CuratorStatus) (c : Estate) (t : Tick) (refs : List String) : Guard := .all [
  c.contextAt t,
  .check "Bestellung zum Nachlasspfleger betrifft denselben Nachlass und eine bestimmte Person"
    (!s.person.isEmpty && s.estate == c.estate),
  (match s.basis with
   | .security1960 | .claim1961 => .top
   | .another => .bottom
   | .unsettled => .fact "Bestellungsgrund des Nachlasspflegers belegt" .unknown refs),
  c.observe s.appointed "Der Nachlasspfleger war zum maßgeblichen Zeitpunkt bestellt" t refs,
  .fact "Die Bestellung ist rechtlich wirksam und im geprüften Zeitraum einschlägig" s.lawfullyInOffice refs]

namespace Office

inductive Subject where
  | fiscal (party : String) (isStatutoryHeir : Evidence)
  | curator (status : CuratorStatus)
  | administrator (status : EstateAdministrationConclusion.Administrator) (order : EstateAdministration.Procedure)
  deriving Repr

def Subject.person : Subject → String
  | .fiscal name _ => name
  | .curator s => s.person
  | .administrator s _ => s.person

def Subject.isAdministrator : Subject → Bool
  | .administrator _ _ => true
  | _ => false

def Subject.applicable (s : Subject) (c : Estate) (heir : Party) (t : Tick) : Guard := match s with
  | .fiscal party verified => .all [c.contextAt t,
    .check "Bezeichneter Fiskus wird hier als Erbe dieses Nachlasses betrachtet" (!party.isEmpty && party == heir.heir),
    .fact "Fiskus ist materiell gesetzlicher Erbe dieses Nachlasses" verified [fiscalNoDeadlineId, fiscalInformationId]]
  | .curator keeper => CuratorStatus.qualified keeper c t [curatorNoDeadlineId, curatorInformationId, curatorNoWaiverId]
  | .administrator office order => office.qualified order c t [administratorId]

structure Answer where
  respondent : String
  creditor : String
  estate : String
  sent : Observed := {}
  adequateInventoryInformation : Evidence := .unknown
  deriving Repr

structure Waiver where
  actor : String
  estate : String
  declared : Observed := {}
  contentsWaiveRestriction : Evidence := .unknown
  deriving Repr

structure Facts where
  scope : DebtScope
  holder : Subject
  answer : Option Answer := none
  waiver : Option Waiver := none
  deriving Repr

def Facts.findings (f : Facts) : List (Branch String) :=
  let c := f.scope.context
  let person := f.holder.person
  let applicable := f.holder.applicable c f.scope.heir c.asOf
  let (barSource, dutySource, waiverBarApplies) := match f.holder with
    | .fiscal _ _ => (fiscalNoDeadlineId, fiscalInformationId, false)
    | .curator _ => (curatorNoDeadlineId, curatorInformationId, true)
    | .administrator _ _ => (administratorId, administratorId, true)
  let duty := Guard.all [applicable, f.scope.checked c.asOf [dutySource]]
  [branch "inventory-deadline-barred-for-special-holder" person
    "Der bezeichneten Person darf in dieser Rechtsstellung keine Inventarfrist bestimmt werden."
    [barSource] applicable,
   branch "special-holder-owes-estate-information" f.scope.claim.debt.claimant
    "In dieser Rechtsstellung besteht gegenüber diesem Nachlassgläubiger die Pflicht zur Auskunft über den Nachlassbestand."
    [dutySource] duty] ++
  (if f.holder.isAdministrator then [branch "curator-rules-correspond-to-administrator" person
      "Die Vorschriften über Fristsperre, Auskunft und fehlende Verzichtsbefugnis gelten entsprechend für den Nachlassverwalter."
      [administratorId, curatorNoDeadlineId, curatorInformationId, curatorNoWaiverId] applicable] else []) ++
  f.answer.elim [] (fun a => [branch "estate-information-actually-provided" a.creditor
    "Rechtlich ausreichende Nachlassinformation an den bezeichneten Nachlassgläubiger ist belegt."
    [dutySource] (.all [duty,
      .check "Auskunft stammt vom Verpflichteten und betrifft diesen Nachlass und denselben Gläubiger"
        (a.respondent == person && a.creditor == f.scope.claim.debt.claimant && a.estate == c.estate),
      c.observe a.sent "Nachlassauskunft wurde dem Gläubiger erteilt" c.asOf [dutySource],
      .fact "Auskunft erfasst den geschuldeten Nachlassbestand" a.adequateInventoryInformation [dutySource]]) a.sent.time]) ++
  (if waiverBarApplies then
    let source := if f.holder.isAdministrator then administratorId else curatorNoWaiverId
    [branch "special-holder-cannot-waive-heir-protection" person
      "Die Person kann in dieser Stellung nicht auf die Beschränkung der Erbenhaftung verzichten."
      [source] applicable] ++ f.waiver.elim [] (fun w => [branch "asserted-waiver-misses-required-authority" person
      "Der erklärte Verzicht ist in dieser Stellung mangels Befugnis ohne Wirkung auf die Beschränkung der Erbenhaftung."
      [source] (.all [
        .check "Verzichtserklärung stammt vom bestellten Inhaber und betrifft diesen Nachlass"
          (w.actor == person && w.estate == c.estate),
        c.observe w.declared "Erklärung über den Verzicht wurde tatsächlich abgegeben" c.asOf [source],
        .fact "Inhalt der Erklärung bezieht sich auf den Verzicht auf die Haftungsbeschränkung"
          w.contentsWaiveRestriction [source],
        match w.declared.time with
        | some t => f.holder.applicable c f.scope.heir t
        | none => .fact "Amtsstellung zum Zeitpunkt der Erklärung geprüft" .unknown [source]]) w.declared.time])
    else [])

def Facts.toPackageCase (f : Facts) : PackageCase := packageCase f.scope.context f.findings
  ["Fiskus als gesetzlicher Erbe, nach §§ 1960 oder 1961 bestellter Pfleger und Nachlassverwalter sind getrennte Rollen. Eine tatsächliche Auskunft sowie die Abgabe eines Verzichts sind eigenständige Ereignisse."]

end Office

namespace Unrestricted

inductive InventoryCause where
  | omittedAsset | fictitiousDebt | withheldInformation
  deriving Repr

inductive Cause where
  | missedInventoryDeadline (inventory : EstateInventory.Inventory.Facts)
  | missedCommunityDeadline (record : InventoryEffect.Record)
  | inventoryMisconduct (review : EstateInventory.Misconduct.Facts) (cause : InventoryCause)
  | otherEstablished (description : String) (occurred : Observed) (legalEffect : Evidence)
  deriving Repr

def Cause.misconduct (m : EstateInventory.Misconduct.Facts) (kind : InventoryCause) : Guard × Option Tick :=
  match kind with
  | .omittedAsset => m.omission.elim (.fact "Bezeichneter erheblicher Inventarmangel ist belegt" .unknown [priorMisconductId], none)
      (fun a => (m.intentionalOmission a, a.causedByHeir.time))
  | .fictitiousDebt => m.falseDebt.elim (.fact "Bezeichnete unrichtige Nachlassverbindlichkeit ist belegt" .unknown [priorMisconductId], none)
      (fun d => (m.deliberateFalseDebt d, d.causedByHeir.time))
  | .withheldInformation => m.informationMisconduct.elim (.fact "Bezeichneter Auskunftstatbestand ist belegt" .unknown [priorInformationId], none)
      (fun e => (m.withheldInformation e, e.action.time))

def Cause.assess (cause : Cause) (s : DebtScope) : Guard × Option Tick := match cause with
  | .missedInventoryDeadline inv =>
    (.all [.check "Fristversäumung betrifft denselben Erbteil" (s.sameMatter inv.timeline.matter), inv.liabilityOnExpiry],
      inv.definitiveDeadline)
  | .missedCommunityDeadline record =>
    (.all [record.sameScope s, record.expiryInCommunity], record.community.bind (·.combinedBoundary))
  | .inventoryMisconduct facts kind =>
    let (guard, t) := Cause.misconduct facts kind
    (.all [.check "Inventarverhalten betrifft denselben Erbteil" (s.sameMatter facts.inventory.timeline.matter), guard], t)
  | .otherEstablished description occurred effect =>
    (.all [.check "Rechtsgrund der allgemeinen unbeschränkten Haftung ist bezeichnet" (!description.isEmpty),
      s.context.observe occurred "Eintritt des bezeichneten Haftungsgrunds ist belegt" s.context.asOf [generalUnrestrictedId],
      .fact "Für denselben Erbteil tritt aus diesem Rechtsgrund allgemeine unbeschränkte Haftung ein"
        effect [generalUnrestrictedId]], occurred.time)

def Cause.restorable : Cause → Bool
  | .missedInventoryDeadline _ | .missedCommunityDeadline _ | .inventoryMisconduct _ _ => true
  | .otherEstablished _ _ _ => false

inductive General where
  | established (cause : Cause)
  | noGeneral (verified : Evidence)
  | unsettled (evidence : Evidence := .unknown)
  deriving Repr

def General.holds (g : General) (s : DebtScope) : Guard := match g with
  | .established cause =>
    let guard := (cause.assess s).1
    if guard.established then guard else .all [
      .fact "Der bezeichnete Rechtsgrund für allgemeine unbeschränkte Haftung ist insgesamt geklärt"
        (if guard.premises.any (·.evidence == .disputed) then .disputed else .unknown) [generalUnrestrictedId]]
  | .noGeneral .yes => .fact "Allgemeine unbeschränkte Haftung für den bezeichneten Erbteil besteht" .no [generalUnrestrictedId]
  | .noGeneral e | .unsettled e => openEvidence "Allgemeine unbeschränkte Haftung für den Erbteil geklärt"
      e [generalUnrestrictedId]

def General.time (g : General) (s : DebtScope) : Option Tick := match g with
  | .established cause => (cause.assess s).2
  | _ => none

inductive Individual where
  | oath (facts : EstateInventory.Assurance.Facts)
  | established (result : Evidence)
  deriving Repr

def Individual.holds (i : Individual) (s : DebtScope) : Guard := match i with
  | .established result => .fact "Unbeschränkte Haftung gerade gegenüber diesem Gläubiger festgestellt" result [individualUnrestrictedId]
  | .oath facts => .all [
    .check "Verfahren wegen eidesstattlicher Versicherung betrifft diesen Erbteil und genau diesen Antragsteller"
      (s.sameMatter facts.matter && facts.creditor.debt.claimant == s.claim.debt.claimant),
    .any [facts.refusalSanction, facts.absenceSanction]]

structure Liability where
  general : General
  individual : Individual
  deriving Repr

def Liability.unrestricted (f : Liability) (s : DebtScope) : Guard :=
  .any [f.general.holds s, f.individual.holds s]

inductive ProtectedRoute where
  | exclusion1973 | lateness1974
  deriving BEq, Repr

structure PreviousRestriction where
  route : ProtectedRoute
  share : String
  appliedAt : Tick
  old : EstateLiabilities.Settlement.Facts
  hadAlreadyTakenEffect : Evidence := .unknown
  deriving Repr

def PreviousRestriction.qualified (p : PreviousRestriction) (s : DebtScope) : Guard :=
  let t := p.old.late.summons
  let c := s.context
  .all [
    .check "Die frühere Beschränkung betraf diesen Gläubiger, dieselbe Forderung und denselben Haftungsausschnitt"
      (t.context.estate == c.estate && t.context.decedent == c.decedent && t.context.fallAt == c.fallAt &&
       t.context.asOf == p.appliedAt && t.heir.heir == s.heir.heir && p.share == s.share &&
       t.claim.debt.id == s.claim.debt.id && t.claim.debt.claimant == s.claim.debt.claimant &&
       t.claim.extent == s.claim.extent && t.claim.reach == s.claim.reach),
    c.contextAt p.appliedAt,
    (match p.route with
     | .exclusion1973 => p.old.restrictionByExclusion p.appliedAt
     | .lateness1974 => p.old.late.equivalentBy p.appliedAt),
    .fact "Die Beschränkung war für diesen Haftungsausschnitt bereits rechtlich eingetreten"
      p.hadAlreadyTakenEffect [preservationId]]

structure Facts where
  scope : DebtScope
  liability : Liability
  prior : Option PreviousRestriction := none
  checkedNoPriorRestriction : Evidence := .unknown
  deriving Repr

def Facts.preserved (f : Facts) (p : PreviousRestriction) : Guard := .all [
  f.scope.checked f.scope.context.asOf [preservationId], p.qualified f.scope,
  match f.liability.general with
  | .established cause => .all [
    .check "Spätere Haftungsfolge stammt aus § 1994 Abs. 1 Satz 2 oder § 2005 Abs. 1" cause.restorable,
    (cause.assess f.scope).1,
    earlier "Eingetretene Beschränkung vor der späteren Inventarsanktion" (some p.appliedAt) (cause.assess f.scope).2 [preservationId]]
  | .noGeneral .yes => .bottom
  | _ => .fact "Späterer gesetzlich erfasster Grund der unbeschränkten Haftung festgestellt" .unknown [preservationId]]

private def determination (guard : Guard) : Evidence :=
  if guard.established then .yes else if guard.established false then .no
  else if guard.premises.any (·.evidence == .disputed) then .disputed else .unknown

def Facts.access (f : Facts) : AccessToRestriction :=
  let preservedFor route := match f.prior with
    | some p => if p.route == route then determination (f.preserved p) else
        if f.checkedNoPriorRestriction == .yes then .no else .unknown
    | none => if f.checkedNoPriorRestriction == .yes then .no else .unknown
  ⟨determination (f.liability.general.holds f.scope), determination (f.liability.individual.holds f.scope),
    preservedFor .exclusion1973, preservedFor .lateness1974⟩

def Facts.findings (f : Facts) : List (Branch String) :=
  let c := f.scope.context
  let unrestricted := Guard.all [f.scope.checked c.asOf [generalUnrestrictedId], f.liability.general.holds f.scope]
  let individual := Guard.all [f.scope.checked c.asOf [individualUnrestrictedId], f.liability.individual.holds f.scope,
    .deny (f.liability.general.holds f.scope)]
  let t := f.liability.general.time f.scope
  [branch "ordinary-bounded-liability-rules-excluded" f.scope.share
    "Bei allgemeiner unbeschränkter Haftung finden §§ 1973–1975, 1977–1980 und 1989–1992 grundsätzlich keine Anwendung. Ob eine frühere Beschränkung aus §§ 1973 oder 1974 erhalten bleibt, ist gesondert zu prüfen."
    [generalUnrestrictedId] unrestricted t,
   branch "heir-may-not-petition-for-administration-if-generally-unrestricted" f.scope.share
    "Der allgemein unbeschränkt haftende Erbe darf Nachlassverwaltung nicht beantragen."
    [generalUnrestrictedId] unrestricted t,
   branch "individual-unrestricted-liability-keeps-specified-powers" f.scope.claim.subject
    "Unbeschränkte Haftung nur gegenüber diesem Gläubiger sperrt für sich weder §§ 1977–1980 noch das Antragsrecht des Erben auf Nachlassverwaltung."
    [individualUnrestrictedId] individual] ++
  f.prior.elim [] (fun p => [branch "earlier-exclusion-or-lateness-restriction-preserved" f.scope.claim.subject
    "Die früher eingetretene Beschränkung nach § 1973 oder § 1974 bleibt gegenüber dem bezeichneten Gläubiger trotz späterer Inventarsanktion erhalten."
    [preservationId] (f.preserved p) t])

def Facts.toPackageCase (f : Facts) : PackageCase := packageCase f.scope.context f.findings
  ["Allgemeine und einzelne Gläubiger betreffende unbeschränkte Haftung sowie bereits eingetretene Beschränkung betreffen verschiedene Prüfungen. Die Schnittstelle übernimmt konkrete, zeitlich gebundene Befunde aus Inventar- und Haftungsmodellen."]

end Unrestricted

namespace DefensivePeriod

structure StartFacts where
  acceptance : AcceptanceState
  curator : Option CuratorStatus := none
  firstEligibleAppointment : Evidence := .unknown
  noEarlierAdministrationCurator : Evidence := .unknown
  deriving Repr

def StartFacts.specialStart (f : StartFacts) (c : Estate) (s : CuratorStatus) : Guard := .all [
  .fact "Der Nachlasspfleger ist zur Verwaltung des Nachlasses bestellt"
    s.forAdministration [curatorStartId],
  .fact "Das bezeichnete Ereignis ist die erste einschlägige Bestellung"
    f.firstEligibleAppointment [curatorStartId],
  match s.appointed.time with
  | some t => .all [s.qualified c t [curatorStartId], f.acceptance.pending c t]
  | none => .fact "Zeit der Bestellung vor Annahme ist festgestellt" .unknown [curatorStartId]]

def StartFacts.ordinaryStart (f : StartFacts) (c : Estate) : Option Tick := do
  match f.acceptance with
  | .first t .yes =>
    if f.noEarlierAdministrationCurator == .yes && c.fallAt ≤ t && t ≤ c.asOf then some t else none
  | _ => none

/-- Die Kalenderbelege müssen zu diesem Anlass passen. Die frühere
    Verwaltungsbestellung ersetzt den Annahmetag für beide Fristen. -/
def StartFacts.start (f : StartFacts) (c : Estate) : Option Tick :=
  match f.curator with
  | some s =>
    let candidate := f.specialStart c s
    if candidate.established then
      if f.noEarlierAdministrationCurator == .yes || f.noEarlierAdministrationCurator == .disputed then none
      else s.appointed.time
    else if candidate.established false then f.ordinaryStart c else none
  | none => f.ordinaryStart c

def StartFacts.source (f : StartFacts) (c : Estate) (refs : List String) : Guard :=
  match f.start c with
  | some t => .fact s!"Maßgeblicher Beginn der gesetzlichen Frist bei t={t} belegt" .yes refs
  | none =>
    let contradicted := f.curator.any (fun s =>
      (f.specialStart c s).established && f.noEarlierAdministrationCurator == .yes)
    let disputes := f.curator.any (fun s => (f.specialStart c s).premises.any (·.evidence == .disputed))
    let disputedAcceptance := match f.acceptance with
      | .disputed | .first _ .disputed | .noneThrough _ .disputed => true
      | _ => false
    openEvidence "Wirksame Annahme oder frühere erstmalige Bestellung zur Nachlassverwaltung geklärt"
      (if contradicted || disputes || disputedAcceptance || f.noEarlierAdministrationCurator == .disputed
        then .disputed else .unknown) refs

def StartFacts.beforeBoundary (f : StartFacts) (c : Estate) (clock : Clock) (point : Option Tick)
    (label : String) (refs : List String) : Guard := .all [f.source c refs,
  match f.start c with
  | none => .fact (label ++ ": korrespondierender Fristbeginn offen") .unknown refs
  | some start => .all [clock.explained start label refs,
    match point, clock.boundary start with
    | some t, some stop => .check s!"{label}: t={t} ab t={start} und vor Ablaufgrenze t={stop}" (start ≤ t && t < stop)
    | _, _ => .fact (label ++ ": Bezugszeit und Ablaufgrenze belegt") .unknown refs]]

def StartFacts.afterAcceptance (f : StartFacts) (c : Estate) (filingTime : Option Tick) : Guard :=
  let refs := [summonsDefenseId]
  match f.acceptance, filingTime with
  | .first t .yes, some filed => .all [c.contextAt t,
    earlier "Der Antrag des Erben folgt der ersten wirksamen Annahme" (some t) (some filed) refs]
  | _, some filed => .deny (f.acceptance.pending c filed)
  | _, none => .fact "Zeit der Antragstellung im Verhältnis zur Annahme festgestellt" .unknown refs

inductive Acquisition where
  | enforcement | arrestExecution | interimOrder | another | unsettled
  deriving BEq, Repr

structure AcquiredInterest where
  right : EstateLiabilities.Summons.Interest
  method : Acquisition
  acquired : Observed := {}
  deriving Repr

def AcquiredInterest.disregarded (a : AcquiredInterest) (c : Estate) : Guard := .all [
  (match a.method with
   | .enforcement | .arrestExecution => .top
   | .interimOrder => .check "Die einstweilige Verfügung betrifft eine Vormerkung" (a.right.kind == .priorityNotice)
   | .another => .bottom
   | .unsettled => .fact "Erwerbsweg der Sicherheit oder Vormerkung festgestellt" .unknown [securedExceptionId]),
  a.acquired.byTime "Sicherheit oder Vormerkung wirksam erlangt" c.asOf [securedExceptionId],
  match a.acquired.time with
  | some t => if t == c.fallAt then
      .fact "Reihenfolge von Erbfall und Erlangung bei gleicher Zeitmarke offen" .unknown [securedExceptionId]
    else .check "Maßgebliches Recht wurde erst nach Eintritt des Erbfalls erworben" (c.fallAt < t)
  | none => .fact "Zeitpunkt der Erlangung im Verhältnis zum Erbfall ist geklärt" .unknown [securedExceptionId]]

def AcquiredInterest.bars (a : AcquiredInterest) (s : DebtScope) : Guard := .all [
  a.right.protects s.claim,
  (match a.acquired.time with
   | some t => .check "Der belegte Rechtserwerb lag bereits vor oder bei der Bewertung" (t ≤ s.context.asOf)
   | none => .top),
  (if a.acquired.occurred == .no || a.acquired.occurred == .disputed then
     .fact "Nachweis der Sicherheit und ihrer Erlangung widersprechen einander" .disputed [securedExceptionId]
    else .top),
  .deny (a.disregarded s.context)]

structure InterestHistory where
  entries : List AcquiredInterest := []
  closedForExtent : Evidence := .unknown
  deriving Repr

def InterestHistory.bars (h : InterestHistory) (s : DebtScope) : Guard := match s.claim.reach with
  | .general => .bottom
  | .concerning _ _ =>
    let extra := if h.closedForExtent == .yes then Guard.bottom else
      openEvidence "Weitere für den Ausschnitt maßgebliche Sicherungen oder Aussonderungsrechte geprüft"
        h.closedForExtent [securedExceptionId]
    .any (extra :: h.entries.map (·.bars s))

inductive ConclusionKind where
  | exclusionOrder | refusalToIssueExclusionOrder
  deriving BEq, Repr

structure Conclusion where
  kind : ConclusionKind
  issued : Observed := {}
  final : Observed := {}
  sameProceedingAndValid : Evidence := .unknown
  deriving Repr

inductive EndState where
  | pendingThrough (coveredUntil : Tick) (verified : Evidence)
  | decision (order : Conclusion)
  | endedOtherwise (event : Observed) (certified : Evidence)
  | unsettled
  deriving Repr

inductive SummonsApplicant where
  | heir
  | administeringCurator (curator : CuratorStatus)
  deriving Repr

def SummonsApplicant.person (a : SummonsApplicant) (m : Matter) : String := match a with
  | .heir => m.heir.heir
  | .administeringCurator p => p.person

def SummonsApplicant.qualifiedAtFiling (a : SummonsApplicant) (m : Matter) (t : Option Tick) : Guard :=
  match a, t with
  | .heir, _ => .top
  | .administeringCurator p, some t => .all [p.qualified m.context t [summonsDefenseId],
    .fact "Nachlasspfleger war bei Antragstellung zur Verwaltung des Nachlasses befugt"
      p.forAdministration [summonsDefenseId]]
  | .administeringCurator _, none => .fact "Verwaltungsbefugnis des Pflegers im Antragszeitpunkt ist geklärt"
      .unknown [summonsDefenseId]

structure CreditorSummons where
  application : Filing
  admitted : Observed := {}
  legallyAdmitted : Evidence := .unknown
  endState : EndState := .unsettled
  applicant : SummonsApplicant := .heir
  attributedToHeirFor2015 : Evidence := .unknown
  deriving Repr

def CreditorSummons.admission (s : CreditorSummons) (m : Matter) : Guard := .all [
  s.application.valid m m.context.asOf (s.applicant.person m) "Aufgebot der Nachlassgläubiger"
     "Antrag auf Einleitung genau dieses Aufgebotsverfahrens wurde beim Nachlassgericht gestellt" [summonsDefenseId],
  s.applicant.qualifiedAtFiling m s.application.received.time,
  m.context.observe s.admitted "Antrag auf Einleitung des Aufgebotsverfahrens wurde zugelassen"
    m.context.asOf [summonsDefenseId],
  earlier "Antrag vor Zulassung" s.application.received.time s.admitted.time [summonsDefenseId],
  .fact "Antrag ist für den Nachlass verfahrenswirksam zugelassen" s.legallyAdmitted [summonsDefenseId]]

def CreditorSummons.finalDecision (s : CreditorSummons) (m : Matter) (o : Conclusion) : Guard := .all [
  s.admission m,
  m.context.observe o.issued "Ausschließungsbeschluss oder Zurückweisung des Antrags auf seinen Erlass ist ergangen"
    m.context.asOf [summonsFinalityId],
  earlier "Gerichtliche Zulassung vor der Abschlussentscheidung" s.admitted.time o.issued.time [summonsFinalityId],
  .fact "Abschlussentscheidung gehört zum zugelassenen Aufgebot und ist verfahrensrechtlich einschlägig"
    o.sameProceedingAndValid [summonsFinalityId],
  m.context.observe o.final "Dieser Beschluss ist bis zur Bewertungszeit rechtskräftig" m.context.asOf [summonsFinalityId],
  earlier "Abschlussentscheidung vor Eintritt der Rechtskraft" o.issued.time o.final.time [summonsFinalityId]]

def CreditorSummons.openProceeding (s : CreditorSummons) (m : Matter) : Guard :=
  let c := m.context
  match s.endState with
  | .pendingThrough untilTime v => .all [
    .fact "Aufgebot ist bis zum belegten Zeitpunkt anhängig und auf keinem Weg beendet" v [summonsDefenseId],
    if c.asOf ≤ untilTime then .top else
      .fact "Verfahrensstand nach dem Ende des bekannten Dossiers offen" .unknown [summonsDefenseId]]
  | .decision o => if o.sameProceedingAndValid != .yes || o.issued.occurred != .yes then
      openEvidence "Maßgeblicher Stand des Aufgebotsverfahrens nach Prüfung der behaupteten Entscheidung"
        (if o.sameProceedingAndValid == .disputed || o.issued.occurred == .disputed then .disputed else .unknown)
        [summonsFinalityId]
    else .all [
    .fact "Zugehörige Entscheidung mit ihrem Erlasszeitpunkt ist belegt" o.issued.occurred [summonsFinalityId],
    earlier "Gerichtliche Zulassung vor der Abschlussentscheidung" s.admitted.time o.issued.time [summonsFinalityId],
    .fact "Entscheidung gehört zum selben Aufgebot; für diesen Verlauf ist ihr Rechtskraftstand maßgeblich"
      o.sameProceedingAndValid [summonsFinalityId],
    .deny (c.observe o.final "Entscheidung ist bis zur Bewertung rechtskräftig" c.asOf [summonsFinalityId]),
    match o.final.time with
    | some t => earlier "Erlass gefolgt von Rechtskraft" o.issued.time (some t) [summonsFinalityId]
    | none => .top]
  | .endedOtherwise event verified => if verified != .yes then
      openEvidence "Maßgeblicher Stand des Aufgebotsverfahrens nach Prüfung des anderweitigen Beendigungsgrundes"
        verified [summonsDefenseId]
    else .all [
    .fact "Anderweitige Beendigung ist als einschlägiger Abschluss dieses Verfahrens geprüft" verified [summonsDefenseId],
    earlier "Zulassung liegt vor anderweitiger Beendigung" s.admitted.time event.time [summonsDefenseId],
    .deny (c.observe event "Ein anderer rechtlich geprüfter Beendigungsgrund ist bis zur Bewertung eingetreten"
      c.asOf [summonsDefenseId])]
  | .unsettled => .fact "Fortgang oder Ende des Aufgebotsverfahrens rechtlich festgestellt" .unknown [summonsDefenseId]

structure Facts where
  scope : DebtScope
  inventory : InventoryEffect.Record
  startFacts : StartFacts
  months : Clock := {}
  year : Clock := {}
  liability : Unrestricted.Liability
  security : InterestHistory := {}
  summons : Option CreditorSummons := none
  noSummons : Evidence := .unknown
  deriving Repr

def Facts.openAgainst (f : Facts) (refs : List String) : Guard := .all [
  f.scope.checked f.scope.context.asOf refs,
  .deny (f.liability.unrestricted f.scope),
  .deny (f.security.bars f.scope)]

def Facts.applicantForDefense (f : Facts) (s : CreditorSummons) : Guard := match s.applicant with
  | .heir => f.startFacts.afterAcceptance f.scope.context s.application.received.time
  | .administeringCurator _ => .fact
      "Der Pflegerantrag wird dem bezeichneten Erben gerade für seine Einrede nach § 2015 rechtlich zugerechnet"
      s.attributedToHeirFor2015 [summonsDefenseId]

def Facts.threeMonthDefense (f : Facts) : Guard :=
  let c := f.scope.context
  .all [f.openAgainst [threeMonthsId, unrestrictedExceptionId, securedExceptionId],
    f.inventory.sameScope f.scope,
    f.startFacts.beforeBoundary c f.months (some c.asOf) "Rechtlich berechnete Dreimonatsfrist" [threeMonthsId],
    .deny (f.inventory.erectedBy c.asOf)]

def Facts.summonsDefense (f : Facts) : Guard :=
  let c := f.scope.context
  let m := f.inventory.qualifiedInventory.timeline.matter
  .all [f.openAgainst [summonsDefenseId, unrestrictedExceptionId, securedExceptionId], f.inventory.sameScope f.scope,
    match f.summons with
    | none => if f.noSummons == .yes then .bottom else
        openEvidence "Wirksam zugelassener Antrag auf Einleitung des Aufgebotsverfahrens vorhanden"
          f.noSummons [summonsDefenseId]
    | some s => .all [s.admission m,
        f.applicantForDefense s,
        f.startFacts.beforeBoundary c f.year s.application.received.time
          "Rechtlich berechnete Jahresfrist für die Antragstellung" [summonsDefenseId],
        s.openProceeding m]]

def Facts.findings (f : Facts) : List (Branch String) :=
  let c := f.scope.context
  let target := f.scope.claim.subject
  let m := f.inventory.qualifiedInventory.timeline.matter
  [branch "three-month-payment-defense" target
    "Der Erbe kann die Berichtigung dieser Nachlassverbindlichkeit innerhalb der Dreimonatsfrist und bis zur Inventarerrichtung verweigern."
    [threeMonthsId] f.threeMonthDefense,
   branch "creditor-summons-payment-defense" target
    "Der Erbe kann auf rechtzeitig gestellten und zugelassenen Antrag die Berichtigung dieser Nachlassverbindlichkeit bis zur Beendigung des Aufgebots verweigern."
    [summonsDefenseId] f.summonsDefense,
   branch "unrestricted-liability-bars-both-payment-defenses" target
    "Unbeschränkte Haftung gegenüber diesem Nachlassgläubiger schließt beide aufschiebenden Zahlungseinreden aus."
    [unrestrictedExceptionId] (.all [f.scope.checked c.asOf [unrestrictedExceptionId], f.liability.unrestricted f.scope]),
   branch "protected-creditor-claim-bars-both-payment-defenses" target
    "Für diesen geschützten gegenstandsbezogenen Anspruchsausschnitt nach § 1971 sind beide Einreden ausgeschlossen."
    [securedExceptionId] (.all [f.scope.checked c.asOf [securedExceptionId], f.security.bars f.scope])] ++
  (f.security.entries.map fun a => branch "late-coercively-acquired-protection-disregarded" a.right.asset
    "Die nach dem Erbfall auf dem gesetzlich bezeichneten Weg erlangte Position bleibt bei dieser Ausnahme außer Betracht."
    [securedExceptionId] (.all [f.scope.checked c.asOf [securedExceptionId], a.right.protects f.scope.claim,
      a.disregarded c]) a.acquired.time) ++
  (f.summons.elim [] fun s => [branch "creditor-summons-application-admitted" s.application.id
      "Das zuständige Gericht hat den Antrag der konkret bezeichneten antragsberechtigten Person zugelassen. Die Wirkung für die Einrede des Erben wird gesondert beurteilt."
      [summonsDefenseId] (.all [f.inventory.sameScope f.scope, s.admission m,
        match s.applicant with
        | .heir => f.startFacts.afterAcceptance c s.application.received.time
        | .administeringCurator _ => .top]) s.admitted.time] ++ match s.endState with
    | .decision o => [branch "creditor-summons-ended-on-finality" s.application.id
        (match o.kind with
         | .exclusionOrder => "Das Aufgebotsverfahren endet mit Rechtskraft des Ausschließungsbeschlusses."
         | .refusalToIssueExclusionOrder => "Das Aufgebotsverfahren endet mit Rechtskraft der Zurückweisung des Antrags auf Erlass des Ausschließungsbeschlusses.")
        [summonsFinalityId] (.all [f.inventory.sameScope f.scope, s.finalDecision m o]) o.final.time]
    | _ => []) ++
  (f.startFacts.curator.elim [] fun p => [branch "earlier-administration-curator-starts-periods" p.person
    "Die vor der ersten Annahme erfolgte Bestellung eines Nachlasspflegers zur Nachlassverwaltung setzt Dreimonatsfrist und Jahresfrist in Gang."
    [curatorStartId] (.all [f.startFacts.specialStart c p,
      match f.startFacts.noEarlierAdministrationCurator with
      | .yes | .disputed => .fact "Dossier zur früheren Verwaltungsbestellung ist widersprüchlich" .disputed [curatorStartId]
      | _ => .top]) p.appointed.time])

def Facts.toPackageCase (f : Facts) : PackageCase := packageCase f.scope.context f.findings
  ["§§ 2014 und 2015 liefern selbständige aufschiebende Einreden. Sie werden je erfasstem Anspruchsausschnitt bewertet. Fristgrenzen, wirksame Verfahrenszulassung und Rechtskraft sind rechtlich geprüfte Eingaben."]

end DefensivePeriod

namespace Examples

private def ctx (id description : String) (asOf : Tick := 100) : Estate :=
  ⟨id, description, "E", "Nachlass N", 3, asOf, .yes, .yes⟩

private def heir : Party := ⟨"H", .yes⟩
private def court : ProbateCourt := ⟨"Nachlassgericht Z", .yes⟩
private def claim : Claim := ⟨⟨"F", "Nachlass N", "H", "G", .decedent, .yes⟩, "Ausgleich F", .general, .yes⟩
private def scope (c : Estate) (debt : Claim := claim) : DebtScope := ⟨c, heir, debt, "Erbteil A"⟩
private def matter (c : Estate) : Matter := ⟨c, heir, court, "Erbteil A", .heir, .yes⟩
private def file (id person subject : String) (time : Tick) : Filing :=
  ⟨id, "Nachlass N", "Erbteil A", court.id, person, subject, .at time, .yes⟩

private def decision : EstateInventory.Timeline.Decision := {
  id := "Beschluss B"
  request := "Antrag A"
  estate := "Nachlass N"
  share := "Erbteil A"
  debtor := "H"
  court := court.id
  setAt := .at 9
  served := .at 12
  serviceValid := .yes
  otherValidity := .yes
  duration := .oneToThreeMonths
  clock := ⟨some 12, some 40, .yes⟩
  protection := ⟨.noEffect .yes, .noDeathThrough 100 .yes⟩ }

private def timeline (c : Estate) : EstateInventory.Timeline.Facts := {
  matter := matter c
  request := ⟨file "Antrag A" "G" "F" 8, "G", "F", .yes, .yes⟩
  decision
  acceptance := .first 10 .yes
  separation := .noneThrough 100 .yes
  extensionHistoryClosed := .yes }

private def book : EstateInventory.Inventory.Book := ⟨"Inventar X", "Nachlass N", "Erbteil A", 3,
  [⟨"Grundstück X", .asset, .yes, .yes, .yes, .yes⟩], .yes, .yes⟩

private def inv (c : Estate) : EstateInventory.Inventory.Facts := {
  timeline := timeline c
  book
  restorationHistoryClosed := .yes
  docketCompleteThroughDeadline := .yes }

private def submitted (t : Tick) : EstateInventory.Inventory.DirectFiling :=
  ⟨file "Einreichung" "H" book.id t, ⟨"Urkundsperson U", book.id, .official, .at 14, .yes⟩⟩

private def record (c : Estate) (direct : Option EstateInventory.Inventory.DirectFiling := none) : InventoryEffect.Record := {
  qualifiedInventory := { inv c with direct }
  fileHistoryClosed := .yes
  noDeadlineAppliesAtFiling := .no
  noSpecialCommunity := .yes }

private def otherOrder : CommunityProperty.SecondOrder :=
  ⟨decision.id, "Nachlass N", "Erbteil A", "S", court.id, .at 16, .yes, some 55, .yes⟩

private def community (id description : String) : CommunityProperty.Facts := {
  timeline := timeline (ctx id description)
  spouse := "S"
  qualifiedSpousalRelationship := .yes
  inheritanceIsCommunityProperty := .yes
  continuity := .ongoing .yes
  management := .joint
  addressedToSpouse := some otherOrder }

private def bothAddressed := community "E2008-managing-spouse-addressed"
  "H und S verwalten das Gesamtgut gemeinsam. Der Beschluss ist gegenüber H bei t=12 und S bei t=16 wirksam bestimmt. H hätte allein die Ablaufgrenze t=40, bei S liegt sie bei t=55."
private def spouseNotAddressed : CommunityProperty.Facts := {
  community "E2008-missing-second-address" "Der mitverwaltende andere Ehegatte hat nach belegter Akte keine wirksame Fristbestimmung erhalten." with
  addressedToSpouse := some { otherOrder with determinedAgainstSpouse := .absent } }
private def spouseManagementOpen : CommunityProperty.Facts := {
  community "E2008-management-and-address-unknown" "Ob der andere Ehegatte verwaltet und eine eigene Fristbestimmung erhalten hat, ist offen." with
  management := .unsettled
  addressedToSpouse := none }
private def bothAddressedManagementOpen : CommunityProperty.Facts := {
  community "E2008-effective-order-at-unsettled-time" "H und S wurden wirksam adressiert, H zuerst. Ob S verwaltet und seine spätere Adressierung für den Wirksamkeitsbeginn erforderlich war, ist ungeklärt." with
  management := .unsettled }
private def heirManagesAlone : CommunityProperty.Facts := {
  community "E2008-heir-manages-alone" "H verwaltet das Gesamtgut allein. Dafür ist keine Fristbestimmung gegenüber S erforderlich." with
  management := .heirAlone
  addressedToSpouse := none }
private def spouseErected : CommunityProperty.Facts := {
  community "E2008-community-ended-spouse-erects-inventory"
    "Die Gütergemeinschaft endete bei t=25. Die Erbschaft ist weiterhin dem betroffenen Gesamtgut zugeordnet. S errichtet das Inventar bei t=49 rechtlich wirksam." with
  continuity := .ended (.at 25) .yes
  spouseInventory := some ⟨book.id, "Nachlass N", "Erbteil A", "S", court.id, .at 49, .yes⟩ }

private def inference (id description : String) (direct : Option EstateInventory.Inventory.DirectFiling) : InventoryEffect.Facts :=
  let c := ctx id description
  ⟨record c direct, scope c, none⟩

private def timely := inference "E2009-timely-filed-relative-presumption"
  "H hat das Inventar bei t=23 wirksam eingereicht. Es geht um die bei Erbfall vorhandenen Gegenstände gegenüber Nachlassgläubiger G." (some (submitted 23))
private def tardy := inference "E2009-late-inventory" "Das rechtlich beachtliche, erst bei t=50 eingereichte Inventar wahrt die Frist t=40 nicht." (some (submitted 50))
private def notary : EstateInventory.Inventory.OfficialRecording := {
  application := file "Amtliche Aufnahme beantragt" "H" book.id 20
  commissioned := .at 43
  commissionedBy := court.id
  notary := "Notar N"
  courtCommissionValid := .yes
  recorded := .at 50
  actuallyRecordedThisBook := .yes
  fileByNotary := some (file "Einreichung des amtlichen Inventars" "Notar N" book.id 60) }
private def onlyApplication : InventoryEffect.Facts :=
  let base := inference "E2009-only-application-is-no-inventory" "Der Antrag wahrt die Frist. Die vollständige Akte belegt, dass das amtliche Inventar bis zur Bewertung nicht eingereicht wurde." none
  { base with inventory := { base.inventory with qualifiedInventory := { base.inventory.qualifiedInventory with
      official := some { notary with fileByNotary := none } } } }
private def laterNotarialInventory : InventoryEffect.Facts :=
  let base := inference "E2009-official-inventory-after-timely-application" "Der frühe Antrag ist belegt. Notar N reicht dasselbe amtliche Inventar bei t=60 nach Ablauf der normalen Frist bei t=40 ein." none
  { base with inventory := { base.inventory with qualifiedInventory := { base.inventory.qualifiedInventory with official := some notary } } }
private def spouseCountsInPresumption : InventoryEffect.Facts :=
  let c := { spouseErected.timeline.matter.context with id := "E2009-spouse-timely-in-combined-period" }
  ⟨{ (record c) with community := some spouseErected, noSpecialCommunity := .no }, scope c, none⟩
private def interestInspection (id description : String) (interest : Evidence) : InventoryEffect.Facts :=
  let base := inference id description (some (submitted 22))
  { base with inspection := some ⟨"N", file "Einsicht beantragt" "N" book.id 27, interest, .at 31, .yes⟩ }
private def inspectionCredible := interestInspection "E2010-third-party-credible-interest"
  "N ist kein Nachlassgläubiger. N hat ein rechtliches Interesse glaubhaft gemacht, und das Nachlassgericht hat die Einsicht bei t=31 gestattet." .yes
private def inspectionUnknown := interestInspection "E2010-legal-interest-open"
  "Inventar und Antrag sind belegt. Ob N ein rechtliches Interesse glaubhaft gemacht hat, ist ungeklärt." .unknown

private def curator : CuratorStatus := ⟨"P", "Nachlass N", .security1960, .at 7, .yes, .yes⟩
private def officeCase (id description : String) (subject : Office.Subject) (c : Estate := ctx id description) : Office.Facts :=
  ⟨scope c, subject, none, none⟩
private def fiscal (id description : String) (statutory : Evidence) : Office.Facts :=
  let s := { (scope (ctx id description)) with
    heir := ⟨"Land L", .yes⟩
    claim := { claim with debt := { claim.debt with obligor := "Land L" } } }
  ⟨s, .fiscal "Land L" statutory, some ⟨"Land L", "G", "Nachlass N", .at 50, .yes⟩, none⟩
private def legalFiscus := fiscal "E2011-fiscus-as-statutory-heir"
  "Land L ist gesetzlicher Erbe und hat G bei t=50 vollständige Bestandsauskunft erteilt." .yes
private def namedByTestament := fiscal "E2011-fiscus-named-by-will"
  "Land L ist in der betrachteten Stellung allein durch Testament als Erbe berufen." .no
private def curatorWithWaiver : Office.Facts := {
  officeCase "E2012-curator-appointment-and-waiver" "Der bestellte Nachlasspfleger gibt G Bestandsauskunft und erklärt einen Verzicht auf die Haftungsbeschränkung." (.curator curator) with
  answer := some ⟨"P", "G", "Nachlass N", .at 60, .yes⟩
  waiver := some ⟨"P", "Nachlass N", .at 62, .yes⟩ }
private def noCurator := officeCase "E2012-curator-appointment-open"
  "P wird als Pfleger bezeichnet. Eine wirksame Bestellung ist ungeklärt." (.curator { curator with lawfullyInOffice := .unknown })
private def procedure : EstateAdministration.Procedure :=
  ⟨⟨"Verwaltung angeordnet", "Nachlass N", .administration, .at 24, .yes, .yes, .yes⟩, .yes⟩
private def appointedAdministrator : EstateAdministrationConclusion.Administrator :=
  ⟨"V", "Nachlass N", procedure.event.id, .at 25, .yes⟩
private def administrator : Office.Facts := {
  officeCase "E2012-appointed-administrator" "Das Gericht ordnet Nachlassverwaltung an und bestellt V. V erklärt, er verzichte auf die Haftungsbeschränkung." (.administrator appointedAdministrator procedure) with
  waiver := some ⟨"V", "Nachlass N", .at 45, .yes⟩ }

private def limited : Unrestricted.Liability := ⟨.noGeneral .yes, .established .no⟩
private def general : Unrestricted.Liability := ⟨.established (.otherEstablished "Geprüfter allgemeiner Haftungsgrund" (.at 50) .yes), .established .no⟩
private def individual : Unrestricted.Liability := ⟨.noGeneral .yes, .established .yes⟩
private def generalBars := Unrestricted.Facts.mk (scope (ctx "E2013-general-unrestricted"
  "Allgemeine unbeschränkte Haftung trat für diesen Erbteil bei t=50 ein.")) general none .yes
private def individualKeeps := Unrestricted.Facts.mk (scope (ctx "E2013-individual-unrestricted"
  "Unbeschränkte Haftung besteht gegenüber G. Eine allgemeine unbeschränkte Haftung ist nach geprüfter Akte ausgeschlossen.")) individual none .yes
private def oldSettlement (applied : Tick) : EstateLiabilities.Settlement.Facts :=
  let c := ctx "fruehere-bewertung" "Frühere Bewertung derselben Forderung" applied
  let s : EstateLiabilities.Summons.Facts := ⟨c, heir, claim,
    ⟨"Aufgebot 1", c.estate, .at 7, .yes⟩, {}, none⟩
  { late := {
      summons := s
      assertion := ⟨"G", "F", "H", claim.extent, .at 13, .yes⟩
      access := ⟨.no, .no, .no, .no⟩ }
    exclusion := some ⟨"Aufgebot 1", "F", claim.extent, .at 15, .yes⟩ }
private def saved (id description : String) (applied : Tick) : Unrestricted.Facts :=
  let c := ctx id description
  ⟨scope c, ⟨.established (.missedInventoryDeadline (inv c)), .established .no⟩,
    some ⟨.exclusion1973, "Erbteil A", applied, oldSettlement applied, .yes⟩, .yes⟩
private def priorKept := saved "E2013-earlier-restriction-before-inventory-expiry"
  "Die Beschränkung ist zu t=25 wirksam eingetreten. Die später versäumte Inventarfrist endet bei t=40." 25
private def restrictionTooLate := saved "E2013-restriction-after-inventory-expiry"
  "Die behauptete Beschränkung soll erst zu t=51 eingetreten sein. Die versäumte Inventarfrist endete schon bei t=40." 51
private def priorLatenessKept : Unrestricted.Facts :=
  let base := saved "E2013-late-creditor-protection-preserved"
    "G hat die Forderung erstmals nach Ablauf der Fünfjahreszeit geltend gemacht. Weder frühere Kenntnis noch Anmeldung ist festgestellt. Die entsprechende Beschränkung trat vor Versäumung der Inventarfrist ein." 30
  let original := oldSettlement 30
  let late : EstateLiabilities.Late.Facts := { original.late with
    assertion := { original.late.assertion with made := .at 28 }
    anchor := .ordinaryDeath .yes
    clock := ⟨some 3, some 25, .yes⟩
    knowledge := .noneThrough 30 .yes
    registration := .noneThrough 30 .yes }
  { base with prior := some ⟨.lateness1974, "Erbteil A", 30, { original with late, exclusion := none }, .yes⟩ }

private def jointExpiry (id description : String) (t : Tick) : Unrestricted.Facts :=
  let c := ctx id description t
  let joint := { bothAddressed with timeline := timeline c }
  ⟨scope c, ⟨.established (.missedCommunityDeadline { (record c) with community := some joint }), .established .no⟩, none, .yes⟩
private def beforeJointEnd := jointExpiry "E2013-early-own-deadline-not-joint-expiry"
  "Hätte für H allein die Frist bei t=40 geendet, verhindert die Frist des mitverwaltenden S bis t=55 die Annahme der Säumnis. Bei t=47 wurde kein Inventar errichtet und kein fristwahrender Antrag gestellt." 47
private def afterJointEnd := jointExpiry "E2013-no-preserving-action-at-joint-expiry"
  "Bei t=63 sind beide Fristen abgelaufen. Ein fristwahrender Vorgang liegt nach der vollständigen Akte auch bis zum Ende der späteren Frist bei t=55 nicht vor." 63
private def jointDeadlineOpenApplication : InventoryEffect.Record :=
  let c := ctx "E2013-joint-expiry-application-docket-open"
    "Nach Ablauf beider Fristen ist keine tatsächliche Errichtung festgestellt. Ob rechtzeitig ein Antrag auf amtliche Aufnahme gestellt wurde, ist ungeklärt." 63
  { (record c) with
      community := some { bothAddressed with timeline := timeline c }
      qualifiedInventory := { inv c with docketCompleteThroughDeadline := .no } }
private def noConfirmedJointSanction : Unrestricted.Facts :=
  let c := jointDeadlineOpenApplication.qualifiedInventory.timeline.matter.context
  ⟨scope c, ⟨.established (.missedCommunityDeadline jointDeadlineOpenApplication), .established .no⟩, none, .yes⟩

private def defensive (id description : String) (time : Tick) : DefensivePeriod.Facts :=
  let c := ctx id description time
  { scope := scope c
    inventory := record c
    startFacts := ⟨.first 10 .yes, none, .unknown, .yes⟩
    months := ⟨some 10, some 38, .yes⟩
    year := ⟨some 10, some 80, .yes⟩
    liability := limited
    noSummons := .yes }
private def waiting := defensive "E2014-before-period-and-without-inventory"
  "H nahm bei t=10 an. Der rechtlich bestimmte erste Zeitpunkt nach drei Monaten ist t=38. Nach vollständiger Akte hat H bis t=30 kein Inventar errichtet." 30
private def inventoryStops : DefensivePeriod.Facts := {
  defensive "E2014-inventory-terminates-payment-defense"
    "H hat das Inventar bei t=22 innerhalb der laufenden Dreimonatsfrist errichtet. Bewertet wird bei t=30." 30 with
  inventory := record (ctx "E2014-inventory-terminates-payment-defense" "Wirksames Inventar" 30) (some (submitted 22)) }
private def applicationNotEnough : DefensivePeriod.Facts := {
  defensive "E2014-application-does-not-end-defense" "H hat bei t=20 die amtliche Aufnahme beantragt. Ein Inventar liegt nach vollständiger Akte bei t=30 noch nicht vor." 30 with
  inventory := { (record (ctx "E2014-application-does-not-end-defense" "Amtliche Aufnahme beantragt" 30)) with
    qualifiedInventory := { inv (ctx "E2014-application-does-not-end-defense" "Amtliche Aufnahme beantragt" 30) with
      official := some { notary with fileByNotary := none } } } }
private def inventoryUnknown : DefensivePeriod.Facts := {
  defensive "E2014-inventory-erection-unresolved" "Bei sonst feststehender Dreimonatsfrist ist die Inventarakte zur Zeit t=30 unvollständig." 30 with
  inventory := { (record (ctx "E2014-inventory-erection-unresolved" "Unvollständige Akte" 30)) with fileHistoryClosed := .unknown } }
private def elapsed := defensive "E2014-at-first-post-deadline-tick"
  "Bei t=38 ist die rechtlich berechnete Dreimonatsfrist bereits abgelaufen. Ein Inventar wurde nicht errichtet." 38

private def petition (submittedAt : Tick := 30) (admittedAt : Tick := 35) : DefensivePeriod.CreditorSummons := {
  application := file "Aufgebotsantrag A" "H" "Aufgebot der Nachlassgläubiger" submittedAt
  admitted := .at admittedAt
  legallyAdmitted := .yes
  endState := .pendingThrough 100 .yes }
private def duringSummons (id description : String) (time : Tick) : DefensivePeriod.Facts := {
  defensive id description time with summons := some (petition 30 35), noSummons := .no }
private def afterYear := duringSummons "E2015-timely-admitted-petition-effect-after-year"
  "Der Antrag wurde bei t=30 innerhalb des rechtlich bis t=80 laufenden Antragsjahres gestellt und bei t=35 zugelassen. Bei t=90 läuft das Aufgebot weiter." 90
private def pastApplicationDeadline : DefensivePeriod.Facts := {
  duringSummons "E2015-petition-after-application-year" "Das zuständige Gericht hat einen tatsächlich erst bei t=82 eingegangenen Antrag zugelassen. Die Jahresfrist aus § 2015 war schon bei t=80 abgelaufen." 90 with
  summons := some (petition 82 85) }
private def notAdmitted : DefensivePeriod.Facts := {
  duringSummons "E2015-admission-missing" "Der Antrag ging rechtzeitig ein, ist nachweislich aber noch nicht zugelassen." 60 with
  summons := some { (petition 30 35) with admitted := .absent } }
private def withDecision (id description : String) (time : Tick) (kind : DefensivePeriod.ConclusionKind) (final : Observed) : DefensivePeriod.Facts := {
  duringSummons id description time with
  summons := some { (petition 30 35) with endState := .decision ⟨kind, .at 52, final, .yes⟩ } }
private def issuedNotFinal := withDecision "E2015-exclusion-order-issued-not-final"
  "Ein Ausschließungsbeschluss erging bei t=52. Bei t=60 ist er nachweisbar noch nicht rechtskräftig." 60 .exclusionOrder .absent
private def finalClosure := withDecision "E2015-refusal-of-exclusion-final"
  "Der Antrag auf Erlass des Ausschließungsbeschlusses ist seit t=52 abgewiesen. Rechtskraft ist bei t=65 eingetreten. Bewertung bei t=70." 70 .refusalToIssueExclusionOrder (.at 65)
private def finalityUnclear := withDecision "E2015-finality-unsettled"
  "Der Ausschließungsbeschluss erging bei t=52. Es fehlt ein Nachweis zum Rechtskraftstand bei t=60." 60 .exclusionOrder {}

private def unlimitedBoth : DefensivePeriod.Facts := {
  duringSummons "E2016-unlimited-to-this-creditor" "Der Erbe haftet gegenüber G unbeschränkt. Das wirksam zugelassene Aufgebot läuft, und auch die Dreimonatsfrist ist bei t=36 noch offen." 36 with
  liability := individual }
private def assetInterest (kind : EstateLiabilities.Summons.InterestKind) : EstateLiabilities.Summons.Interest :=
  ⟨"F", "G", "Grundstück X", kind, .yes⟩
private def securityCase (id description : String) (kind : EstateLiabilities.Summons.InterestKind)
    (method : DefensivePeriod.Acquisition) (atTime : Tick) (reach : EstateLiabilities.Reach) : DefensivePeriod.Facts :=
  let f := duringSummons id description 36
  { f with scope := { f.scope with claim := { claim with reach } }, security := ⟨[⟨assetInterest kind, method, .at atTime⟩], .yes⟩ }
private def pledgeBefore := securityCase "E2016-secured-extent-before-death"
  "G verlangt Befriedigung aus dem konkreten Grundstück. Das wirksam durch Vollstreckung erlangte Recht bestand vor Erbfall bei t=3 schon bei t=2."
  .immovableExecution .enforcement 2 (.concerning "Grundstück X" .satisfaction)
private def levyAfter := securityCase "E2016-levy-after-death-disregarded"
  "G verlangt Befriedigung aus dem konkreten Grundstück. Das ansonsten einschlägige Recht wurde erst nach Erbfall bei t=21 durch Vollstreckung erlangt."
  .immovableExecution .enforcement 21 (.concerning "Grundstück X" .satisfaction)
private def interimAfter := securityCase "E2016-priority-notice-after-death-interim-order"
  "Die gegenstandsbezogene Vormerkung wurde nach Erbfall bei t=21 durch einstweilige Verfügung erlangt."
  .priorityNotice .interimOrder 21 (.concerning "Grundstück X" .preservedRight)
private def voluntaryAfter := securityCase "E2016-voluntary-priority-notice-remains"
  "Die gegenstandsbezogen beanspruchte, nach Erbfall wirksam erlangte Vormerkung beruht auf einer Bewilligung."
  .priorityNotice .another 21 (.concerning "Grundstück X" .preservedRight)
private def unsecuredRemainder := securityCase "E2016-unsecured-remainder-preserved"
  "Ein Pfandrecht besteht am Grundstück X. Hier wird nur der nicht gegenstandsbezogene Rest derselben Forderung geprüft."
  .pledge .another 2 .general
private def acquisitionOrderUnknown := securityCase "E2016-acquisition-at-same-time-as-death"
  "Der Arrestvollzug und der Erbfall tragen denselben Zeitstempel. Eine belegte Reihenfolge fehlt."
  .immovableExecution .arrestExecution 3 (.concerning "Grundstück X" .satisfaction)

private def earlierCurator (id description : String) (appointment : CuratorStatus) : DefensivePeriod.Facts := {
  duringSummons id description 36 with
  startFacts := ⟨.first 10 .yes, some appointment, .yes, .no⟩
  months := ⟨some 7, some 33, .yes⟩
  year := ⟨some 7, some 74, .yes⟩ }
private def earlyCurator := earlierCurator "E2017-earlier-curator-for-administration"
  "Ein zur Verwaltung bestellter Pfleger nahm das Amt erstmals bei t=7 rechtlich wirksam auf. Erst bei t=10 nahm H an. Beide Fristen werden zu t=7 verankert." curator
private def onlySecurityCurator : DefensivePeriod.Facts := {
  earlierCurator "E2017-security-only-does-not-start-periods" "Vor der Annahme war ein Pfleger nur für eine Einzelmaßnahme zur Sicherung bestellt. Ein früherer zur Verwaltung bestellter Pfleger ist nachweislich ausgeschlossen."
    { curator with forAdministration := .no } with
  startFacts := ⟨.first 10 .yes, some { curator with forAdministration := .no }, .yes, .yes⟩
  months := ⟨some 10, some 38, .yes⟩
  year := ⟨some 10, some 80, .yes⟩ }
private def appointmentUncertain := earlierCurator "E2017-administration-purpose-unsettled"
  "Die vor der ersten Annahme liegende Bestellung ist belegt. Ob sie zur Verwaltung erfolgte, ist ungeklärt." { curator with forAdministration := .unknown }
private def earlyCuratorChangesYear : DefensivePeriod.Facts := {
  earlierCurator "E2017-earlier-curator-changes-application-year"
    "Die erste Bestellung zur Verwaltung erfolgte bei t=7. Der dadurch rechtlich bei t=74 endende Jahreszeitraum war bei Antragstellung t=77 abgelaufen. Maßgebliche Bewertung bei t=90." curator with
  scope := scope (ctx "E2017-earlier-curator-changes-application-year"
    "Antrag nach der durch Bestellung ausgelösten Jahresfrist." 90)
  inventory := record (ctx "E2017-earlier-curator-changes-application-year" "Vollständige Inventarakte" 90)
  summons := some (petition 77 81) }
private def submittedBeforeAcceptance : DefensivePeriod.Facts := {
  earlierCurator "E2017-own-petition-before-acceptance" "Ein Pfleger ist bei t=7 zur Verwaltung bestellt. H stellt bei t=9 im eigenen Namen den Antrag. Erst bei t=10 nimmt H die Erbschaft an." curator with
  summons := some (petition 9 14) }
private def curatorPetition (id description : String) (attribution : Evidence)
    (ending : DefensivePeriod.EndState := .pendingThrough 60 .yes) : DefensivePeriod.Facts := {
  earlierCurator id description curator with
  summons := some { (petition 9 12) with
    application := file "Pflegerantrag" "P" "Aufgebot der Nachlassgläubiger" 9
    applicant := .administeringCurator curator
    attributedToHeirFor2015 := attribution
    endState := ending } }
private def earlierCuratorPetition := curatorPetition "E2015-curator-petition-before-acceptance"
  "Verwaltungsberechtigter Pfleger P beantragte das Aufgebot bei t=9 vor Annahme bei t=10. Zugelassen wurde bei t=12. Die Zurechnung für die Einrede des H ist offen." .unknown
private def attributedCuratorPetition := curatorPetition "E2015-curator-petition-expressly-attributed"
  "Der Pflegerantrag vor Annahme wurde wirksam zugelassen. Für diesen Fall ist zusätzlich seine rechtliche Zurechnung für die Einrede des H ausdrücklich vorgegeben." .yes
private def finalCuratorPetition := curatorPetition "E2015-curator-petition-final-decision"
  "Der vor Annahme gestellte Pflegerantrag wurde bei t=12 zugelassen. Ausschließungsbeschluss bei t=22, Rechtskraft bei t=32. Die Zurechnung für die persönliche Einrede bleibt offen."
  .unknown (.decision ⟨.exclusionOrder, .at 22, .at 32, .yes⟩)

def cases : List PackageCase :=
  [bothAddressed, spouseNotAddressed, spouseManagementOpen, bothAddressedManagementOpen, heirManagesAlone, spouseErected].map CommunityProperty.Facts.toPackageCase ++
  [timely, tardy, onlyApplication, laterNotarialInventory, spouseCountsInPresumption, inspectionCredible, inspectionUnknown].map InventoryEffect.Facts.toPackageCase ++
  [legalFiscus, namedByTestament, curatorWithWaiver, noCurator, administrator].map Office.Facts.toPackageCase ++
  [generalBars, individualKeeps, priorKept, restrictionTooLate, priorLatenessKept, beforeJointEnd, afterJointEnd,
    noConfirmedJointSanction].map Unrestricted.Facts.toPackageCase ++
  [waiting, inventoryStops, applicationNotEnough, inventoryUnknown, elapsed, afterYear, pastApplicationDeadline, notAdmitted,
    issuedNotFinal, finalClosure, finalityUnclear, unlimitedBoth, pledgeBefore, levyAfter, interimAfter, voluntaryAfter,
    unsecuredRemainder, acquisitionOrderUnknown, earlyCurator, onlySecurityCurator, appointmentUncertain,
    earlyCuratorChangesYear, submittedBeforeAcceptance, earlierCuratorPetition, attributedCuratorPetition,
    finalCuratorPetition].map DefensivePeriod.Facts.toPackageCase

end Examples

private def supported (findings : List (Branch String)) (id : String) : Bool :=
  findings.any (fun b => b.id == id && b.guard.established)

private def refuted (findings : List (Branch String)) (id : String) : Bool :=
  findings.any (fun b => b.id == id && b.guard.established false)

private def openBy (findings : List (Branch String)) (id : String) : Bool :=
  findings.any (fun b => b.id == id && !b.guard.established && !b.guard.established false)

private def supportedAt (findings : List (Branch String)) (id : String) (t : Tick) : Bool :=
  findings.any (fun b => b.id == id && b.supported && b.eventAt == some t)

open Examples in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem communityChecked :
  supported bothAddressed.findings "inventory-order-must-address-managing-spouse" = true ∧
  supportedAt bothAddressed.findings "community-inventory-order-effective" 16 = true ∧
  bothAddressed.combinedBoundary = some 55 ∧
  refuted spouseNotAddressed.findings "community-inventory-order-effective" = true ∧
  openBy spouseManagementOpen.findings "community-inventory-order-effective" = true ∧
  supported bothAddressedManagementOpen.findings "community-inventory-order-effective" = true ∧
  bothAddressedManagementOpen.effectiveAt = none ∧
  heirManagesAlone.combinedBoundary = some 40 ∧
  supported spouseErected.findings "inventory-rules-survive-community-end" = true ∧
  supportedAt spouseErected.findings "spouse-inventory-benefits-heir" 49 = true := by decide

open Examples in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem inventoryEffectChecked :
  supported timely.findings "inventory-presumption-limited-to-estate-creditor" = true ∧
  refuted tardy.findings "inventory-presumption-limited-to-estate-creditor" = true ∧
  refuted onlyApplication.findings "inventory-presumption-limited-to-estate-creditor" = true ∧
  supported laterNotarialInventory.findings "inventory-presumption-limited-to-estate-creditor" = true ∧
  supported spouseCountsInPresumption.findings "inventory-presumption-limited-to-estate-creditor" = true ∧
  supported inspectionCredible.findings "inventory-inspection-must-be-granted" = true ∧
  supportedAt inspectionCredible.findings "inventory-inspection-permission-observed" 31 = true ∧
  openBy inspectionUnknown.findings "inventory-inspection-must-be-granted" = true := by decide

open Examples in
set_option maxRecDepth 8192 in
theorem officeChecked :
  supported legalFiscus.findings "inventory-deadline-barred-for-special-holder" = true ∧
  supported legalFiscus.findings "special-holder-owes-estate-information" = true ∧
  supportedAt legalFiscus.findings "estate-information-actually-provided" 50 = true ∧
  refuted namedByTestament.findings "inventory-deadline-barred-for-special-holder" = true ∧
  supported curatorWithWaiver.findings "inventory-deadline-barred-for-special-holder" = true ∧
  supported curatorWithWaiver.findings "special-holder-owes-estate-information" = true ∧
  supportedAt curatorWithWaiver.findings "asserted-waiver-misses-required-authority" 62 = true ∧
  openBy noCurator.findings "inventory-deadline-barred-for-special-holder" = true ∧
  supported administrator.findings "curator-rules-correspond-to-administrator" = true ∧
  supportedAt administrator.findings "asserted-waiver-misses-required-authority" 45 = true := by decide

open Examples in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem liabilityScopeChecked :
  supported generalBars.findings "ordinary-bounded-liability-rules-excluded" = true ∧
  supported generalBars.findings "heir-may-not-petition-for-administration-if-generally-unrestricted" = true ∧
  refuted individualKeeps.findings "ordinary-bounded-liability-rules-excluded" = true ∧
  supported individualKeeps.findings "individual-unrestricted-liability-keeps-specified-powers" = true ∧
  supportedAt priorKept.findings "earlier-exclusion-or-lateness-restriction-preserved" 40 = true ∧
  priorKept.access.preserved1973 = .yes ∧
  refuted restrictionTooLate.findings "earlier-exclusion-or-lateness-restriction-preserved" = true ∧
  supportedAt priorLatenessKept.findings "earlier-exclusion-or-lateness-restriction-preserved" 40 = true ∧
  priorLatenessKept.access.preserved1974 = .yes ∧
  openBy beforeJointEnd.findings "ordinary-bounded-liability-rules-excluded" = true ∧
  supportedAt afterJointEnd.findings "ordinary-bounded-liability-rules-excluded" 55 = true ∧
  jointDeadlineOpenApplication.expiryInCommunity.established = false ∧
  jointDeadlineOpenApplication.expiryInCommunity.established false = false ∧
  ({ jointDeadlineOpenApplication with qualifiedInventory := { jointDeadlineOpenApplication.qualifiedInventory with
       official := some { notary with fileByNotary := none } } } : InventoryEffect.Record).expiryInCommunity.established false = true := by decide

open Examples in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem defensesChecked :
  supported waiting.findings "three-month-payment-defense" = true ∧
  refuted inventoryStops.findings "three-month-payment-defense" = true ∧
  supported applicationNotEnough.findings "three-month-payment-defense" = true ∧
  openBy inventoryUnknown.findings "three-month-payment-defense" = true ∧
  refuted elapsed.findings "three-month-payment-defense" = true ∧
  supported afterYear.findings "creditor-summons-payment-defense" = true ∧
  refuted pastApplicationDeadline.findings "creditor-summons-payment-defense" = true ∧
  refuted notAdmitted.findings "creditor-summons-payment-defense" = true ∧
  supported issuedNotFinal.findings "creditor-summons-payment-defense" = true ∧
  refuted finalClosure.findings "creditor-summons-payment-defense" = true ∧
  supportedAt finalClosure.findings "creditor-summons-ended-on-finality" 65 = true ∧
  openBy finalityUnclear.findings "creditor-summons-payment-defense" = true := by decide

open Examples in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem scopeExceptionsChecked :
  supported unlimitedBoth.findings "unrestricted-liability-bars-both-payment-defenses" = true ∧
  refuted unlimitedBoth.findings "three-month-payment-defense" = true ∧
  refuted unlimitedBoth.findings "creditor-summons-payment-defense" = true ∧
  supported pledgeBefore.findings "protected-creditor-claim-bars-both-payment-defenses" = true ∧
  refuted pledgeBefore.findings "three-month-payment-defense" = true ∧
  refuted pledgeBefore.findings "creditor-summons-payment-defense" = true ∧
  supported levyAfter.findings "late-coercively-acquired-protection-disregarded" = true ∧
  supported levyAfter.findings "three-month-payment-defense" = true ∧
  supported levyAfter.findings "creditor-summons-payment-defense" = true ∧
  supported interimAfter.findings "late-coercively-acquired-protection-disregarded" = true ∧
  supported interimAfter.findings "creditor-summons-payment-defense" = true ∧
  supported voluntaryAfter.findings "protected-creditor-claim-bars-both-payment-defenses" = true ∧
  supported unsecuredRemainder.findings "three-month-payment-defense" = true ∧
  openBy acquisitionOrderUnknown.findings "three-month-payment-defense" = true := by decide

open Examples in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem commencementChecked :
  supportedAt earlyCurator.findings "earlier-administration-curator-starts-periods" 7 = true ∧
  earlyCurator.startFacts.start earlyCurator.scope.context = some 7 ∧
  refuted earlyCurator.findings "three-month-payment-defense" = true ∧
  supported earlyCurator.findings "creditor-summons-payment-defense" = true ∧
  refuted onlySecurityCurator.findings "earlier-administration-curator-starts-periods" = true ∧
  supported onlySecurityCurator.findings "three-month-payment-defense" = true ∧
  openBy appointmentUncertain.findings "earlier-administration-curator-starts-periods" = true ∧
  openBy appointmentUncertain.findings "creditor-summons-payment-defense" = true ∧
  refuted earlyCuratorChangesYear.findings "creditor-summons-payment-defense" = true ∧
  refuted submittedBeforeAcceptance.findings "creditor-summons-payment-defense" = true ∧
  supportedAt earlierCuratorPetition.findings "creditor-summons-application-admitted" 12 = true ∧
  openBy earlierCuratorPetition.findings "creditor-summons-payment-defense" = true ∧
  supported attributedCuratorPetition.findings "creditor-summons-payment-defense" = true ∧
  supportedAt finalCuratorPetition.findings "creditor-summons-ended-on-finality" 32 = true := by decide

def package : Package :=
  ⟨"estate-inventory-and-defenses", "BGB §§ 2008–2017 – Inventarwirkungen, besondere Rollen und aufschiebende Einreden", Examples.cases⟩

end GermanLegalLean.BGB.EstateInventoryAndDefenses
