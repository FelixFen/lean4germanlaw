import GermanLegalLean.Statutes.BGB.EstateCommunity

namespace GermanLegalLean.BGB.EstatePartition

open EstateCommunity (Community Fraction)
open EstateInterimAdministration (Estate)
open InheritanceAcceptance (Observed)
open EstateInventory (Clock)
open EstateLiabilities (Debt)

private def demandId := "bgb.2042.1.1.right-to-demand-partition"
private def referencesId := "bgb.2042.2.1.common-property-application"
private def birthId := "bgb.2043.1.1.uncertain-shares-pending-birth"
private def adoptionId := "bgb.2043.2.1.uncertain-shares-pending-other-decisions"
private def dispositionId := "bgb.2044.1.1.testamentary-restriction"
private def analogousId := "bgb.2044.1.2.analogous-restriction-rules"
private def ordinaryLimitId := "bgb.2044.2.1.thirty-year-limit"
private def conditionalLimitId := "bgb.2044.2.2.qualified-events-may-determine-end"
private def legalPersonLimitId := "bgb.2044.2.3.legal-person-thirty-year-cap"
private def postponedId := "bgb.2045.1.creditor-process-postponement"
private def promptlyId := "bgb.2045.2.prompt-initiation-after-demand"
private def debtsId := "bgb.2046.1.1.settle-common-estate-debts-first"
private def reserveId := "bgb.2046.1.2.reserve-unmatured-or-disputed-debt"
private def allottedDebtId := "bgb.2046.2.1.payment-from-burdened-shares"
private def realizationId := "bgb.2046.3.1.realize-assets-as-needed"
private def residueId := "bgb.2047.1.1.divide-net-residue-by-inheritance-quotas"
private def documentsId := "bgb.2047.2.1.retain-specified-documents-in-common"
private def instructionsId := "bgb.2048.1.testamentary-partition-instructions"
private def discretionId := "bgb.2048.2.third-party-equitable-determination"
private def grosslyUnfairId := "bgb.2048.3.manifest-unfairness-and-judgment"
private def farmPresumptionId := "bgb.2049.1.1.farm-takeover-valued-by-earnings-in-doubt"
private def farmBasisId := "bgb.2049.2.1.sustainable-earnings-measure"
private def advancementsId := "bgb.2050.1.1.advancement-credited-unless-contrary-direction"
private def excessId := "bgb.2050.2.1.income-subsidies-and-vocational-cost-excess"
private def otherGiftId := "bgb.2050.3.1.other-gifts-only-on-timely-direction"

private def importantId := "bgb.749.2.1.partition-despite-agreed-exclusion"
private def noticeWaiverId := "bgb.749.2.2.partition-without-notice-on-important-ground"
private def voidId := "bgb.749.3.1.invalid-contrary-partition-restriction"
private def deathId := "bgb.750.1.partition-restriction-after-participant-death"
private def successorId := "bgb.751.1.partition-restriction-for-special-successors"
private def attachmentId := "bgb.751.2.attaching-creditor-with-enforceable-title"
private def naturalId := "bgb.752.1.natural-division-reference"
private def lotsId := "bgb.752.2.lots-for-equal-portions-reference"
private def saleId := "bgb.753.1.1.sale-and-distribution-reference"
private def internalSaleId := "bgb.753.1.2.auction-among-participants-reference"
private def repeatId := "bgb.753.2.1.repeat-sale-and-costs-reference"
private def collectId := "bgb.754.1.collection-instead-of-selling-receivable-reference"
private def collectionDemandId := "bgb.754.2.common-collection-demand-reference"
private def jointDebtId := "bgb.755.1.1.pay-participants-joint-obligation-reference"
private def successorDebtId := "bgb.755.2.1.payment-claim-against-special-successor-reference"
private def jointDebtSaleId := "bgb.755.3.1.sale-for-joint-obligation-reference"
private def personalDebtId := "bgb.756.1.settle-participant-debt-from-debtor-portion-reference"
private def personalDebtExtensionsId := "bgb.756.2.successor-and-sale-reference"
private def warrantyId := "bgb.757.1.proportional-partition-warranty-reference"
private def prescriptionId := "bgb.758.1.partition-claim-not-limited"
private def registryId := "bgb.1010.1.1.registered-share-terms"
private def designationId := "bgb.1624.1.1.advancement-qualification-reference"
private def procedureId := "bgb.1970.1.creditor-summons-for-partition-reference"
private def publicCallId := "bgb.2061.1.1.six-month-creditor-notice-for-partition-reference"
private def publicationId := "bgb.2061.2.1.dual-publication-for-partition-reference"
private def publicationStartId := "bgb.2061.2.2.last-publication-start-for-partition-reference"

private def result (id subject outcome : String) (refs : List String) (g : Guard)
    (atTime : Option Tick := none) : Branch String := ⟨id, refs, subject, outcome, g, atTime⟩

private def fact (label : String) (e : Evidence) (refs : List String) : Guard := .fact label e refs

private def earlier (label : String) (a b : Option Tick) (refs : List String) : Guard :=
  match a, b with
  | some start, some finish => if start == finish then
      fact (label ++ ". Reihenfolge bei gleicher Zeitmarke offen.") .unknown refs
    else .check s!"{label}, t={start} < t={finish}" (start < finish)
  | _, _ => fact (label ++ ". Zugeordnete Zeitpunkte sind festgestellt.") .unknown refs

private def unresolved (label : String) (e : Evidence) (refs : List String) : Guard :=
  fact label (if e == .disputed then .disputed else .unknown) refs

inductive Scope where
  | entireEstate
  | asset (id : String)
  deriving BEq, Repr

def Scope.subject : Scope → String
  | .entireEstate => "Nachlass im Ganzen"
  | .asset id => id

def Scope.overlaps : Scope → Scope → Bool
  | .entireEstate, _ | _, .entireEstate => true
  | .asset a, .asset b => a == b

structure Matter where
  community : Community
  scope : Scope
  applicant : String
  legallyIdentifiedScope : Evidence := .unknown
  canActAsCoheirForThisMatter : Evidence := .unknown
  deriving Repr

def Matter.context (m : Matter) : Estate := m.community.context

def Matter.identifiedAt (m : Matter) (t : Tick) (refs : List String) : Guard := .all [
  m.context.contextAt t, .check "Der konkret geprüfte Nachlassumfang ist bezeichnet" !m.scope.subject.isEmpty,
  fact "Geprüfter Gegenstand ist dem Nachlass und dem rechtlich geprüften Teilungsumfang zugeordnet"
    m.legallyIdentifiedScope refs]

def Matter.live (m : Matter) (t : Tick) (refs : List String) : Guard := .all [
  m.identifiedAt t refs, m.community.active t]

def Matter.claimant (m : Matter) (t : Tick) (refs : List String) : Guard := .all [
  m.live t refs, m.community.memberAt m.applicant t refs,
  fact "Die bezeichnete Person ist für dieses Verlangen in der geprüften Rolle als Miterbe berechtigt"
    m.canActAsCoheirForThisMatter refs]

def Matter.toCase (m : Matter) (findings : List (Branch String)) (limits : List String) : PackageCase :=
  let premises := (findings.flatMap (·.guard.premises)).eraseDups
  ⟨m.context.id, m.context.description, findings, some m.context.asOf, premises, limits⟩

structure Review (α : Type) where
  records : List α := []
  through : Option Tick := none
  exhaustive : Evidence := .unknown
  deriving Repr

def Review.someGround (r : Review α) (test : α → Guard) (t : Tick) (label : String)
    (refs : List String) : Guard :=
  .any (r.records.map test ++
    [if r.exhaustive == .yes && r.through.any (t ≤ ·) then Guard.bottom else unresolved label r.exhaustive refs])

inductive Phase where
  | pendingThrough (untilTime : Tick) (verified : Evidence)
  | ended (event : Observed) (legallyConclusive : Evidence)
  | unsettled
  deriving Repr

def Phase.pendingAt (p : Phase) (after : Option Tick) (t : Tick) (label : String) (refs : List String) : Guard :=
  match p with
  | .pendingThrough last .yes => if t ≤ last then fact label .yes refs else fact label .unknown refs
  | .pendingThrough _ v => unresolved label v refs
  | .ended e .yes =>
    if e.occurred == .yes then match e.time with
      | some atTime => .all [earlier "Rechtlich erhebliche Beendigung liegt nach Beginn" after e.time refs,
          .check s!"{label}, Bewertungszeit t={t}, Beendigung bei t={atTime}" (t < atTime)]
      | none => fact label .unknown refs
    else unresolved label e.occurred refs
  | .ended _ v => unresolved label v refs
  | .unsettled => fact label .unknown refs

inductive UncertainHeirs where
  | expectedBirth | adoptionApplication | adoptionAnnulment | foundationRecognition | other
  deriving BEq, Repr

structure PendingShares where
  id : String
  estate : String
  scope : Scope
  cause : UncertainHeirs
  determinedAsPossibleGround : Observed := {}
  statutorySituationVerified : Evidence := .unknown
  stillUncertainBecauseOfGround : Phase := .unsettled
  deriving Repr

def PendingShares.idFor (p : PendingShares) : String :=
  if p.cause == .expectedBirth then birthId else adoptionId

def PendingShares.applies (p : PendingShares) (m : Matter) (t : Tick) : Guard :=
  let refs := [p.idFor]
  .all [m.live t refs,
    .check "Bezeichneter Hinderungsgrund betrifft diesen Nachlass und die angefragten Erbteile"
      (!p.id.isEmpty && !p.scope.subject.isEmpty && p.estate == m.context.estate && p.scope.overlaps m.scope),
    .check "Fall gehört zu den gesetzlich bezeichneten Gründen" (p.cause != .other),
    m.context.observe p.determinedAsPossibleGround "Bedeutung des Verfahrens oder der erwarteten Geburt ist festgestellt" t refs,
    fact (match p.cause with
      | .expectedBirth => "Zu erwartende Geburt gerade eines möglichen Miterben ist rechtlich belegt"
      | .adoptionApplication => "Die Entscheidung über den Antrag auf Annahme als Kind ist für die Erbteile erheblich"
      | .adoptionAnnulment => "Die Entscheidung über die Aufhebung des Annahmeverhältnisses ist für die Erbteile erheblich"
      | .foundationRecognition => "Die Anerkennung einer gerade vom Erblasser errichteten Stiftung als rechtsfähig ist erheblich"
      | .other => "Außerhalb des gesetzlichen Grundes") p.statutorySituationVerified refs,
    p.stillUncertainBecauseOfGround.pendingAt p.determinedAsPossibleGround.time t
      "Genau wegen dieses Grundes sind die angefragten Erbteile noch unbestimmt" refs]

def PendingShares.finding (p : PendingShares) (m : Matter) : Branch String :=
  result "partition-suspended-until-shares-known" p.id
    "Solange die Erbteile aus diesem gesetzlichen Grund unbestimmt sind, ist die Auseinandersetzung im betroffenen Umfang ausgeschlossen."
    [p.idFor] (p.applies m m.context.asOf)

namespace Restraint

inductive Origin where
  | agreement | testamentary
  deriving BEq, Repr

inductive Mode where
  | unlimitedExclusion | fixedExclusion | noticeRequired
  deriving BEq, Repr

inductive SpecialEnd where
  | ordinary
  | person (coheir : String) (naturalPerson : Evidence) (qualifiedDesignation : Evidence) (phase : Phase)
  | succession (appointment : String) (qualifiedDesignation : Evidence) (phase : Phase)
  | legacy (appointment : String) (qualifiedDesignation : Evidence) (phase : Phase)
  | unsettled
  deriving Repr

structure VitalEnd where
  person : String
  death : Observed
  wasParticipantThen : Evidence := .unknown
  contraryContinuation : Evidence := .unknown
  deriving Repr

structure Notice where
  receipt : Observed
  legallyEffectiveForThisRestriction : Evidence := .unknown
  requiredPeriod : Clock := {}
  deriving Repr

structure Term where
  id : String
  estate : String
  scope : Scope
  origin : Origin
  mode : Mode
  begins : Observed := {}
  lawfullyMadeAndAttributed : Evidence := .unknown
  conflictsWithMandatoryRight : Evidence := .unknown
  ordinaryContractualEnd : Phase := .unsettled
  estateThirtyYears : Clock := {}
  endBySpecialEvent : SpecialEnd := .unsettled
  possibleEarlierDeath : Review VitalEnd := {}
  notice : Option Notice := none
  noEffectiveNotice : Evidence := .unknown
  deriving Repr

def Term.inScope (r : Term) (m : Matter) (t : Tick) : Guard := .all [
  m.live t [dispositionId, referencesId],
  .check "Diese Regelung betrifft den geprüften Teilungsumfang desselben Nachlasses"
    (!r.id.isEmpty && !r.scope.subject.isEmpty && r.estate == m.context.estate && r.scope.overlaps m.scope),
  m.context.observe r.begins "Rechtlicher Beginn der bezeichneten Ausschluss- oder Fristenregelung ist festgestellt"
    t [dispositionId, referencesId],
  fact "Die gewählte letztwillige Verfügung oder Vereinbarung wurde wirksam errichtet und betrifft diese Auseinandersetzung"
    r.lawfullyMadeAndAttributed [dispositionId, referencesId]]

def Term.withinThirty (r : Term) (m : Matter) (t : Tick) : Guard :=
  let start := m.context.fallAt
  let refs := [ordinaryLimitId]
  .all [r.estateThirtyYears.explained start "Rechtlich berechnete Dreißigjahresgrenze ab Erbfall" refs,
    match r.estateThirtyYears.boundary start with
    | some stop => .check "Bewertung liegt vor der ersten Zeitmarke nach Ablauf von dreißig Jahren" (t < stop)
    | none => fact "Stichtag für Ablauf der Dreißigjahresgrenze festgestellt" .unknown refs]

def Term.eventLimit (r : Term) (m : Matter) (t : Tick) : Guard :=
  let refs := [conditionalLimitId, legalPersonLimitId]
  match r.endBySpecialEvent with
  | .ordinary => r.withinThirty m t
  | .person coheir natural named phase => .all [
      .check "Person des bezeichneten Miterben ist identifiziert" !coheir.isEmpty,
      fact "Letztwilliger Endtatbestand ist ein bestimmtes Ereignis in der Person gerade eines Miterben" named refs,
      phase.pendingAt r.begins.time t "Das bezeichnete Ereignis ist noch nicht eingetreten" refs,
      .any [fact "Bezeichneter Miterbe ist eine natürliche Person" natural refs, r.withinThirty m t]]
  | .succession instrument named phase => .all [
      .check "Vom Erblasser angeordnete Nacherbfolge ist identifiziert" !instrument.isEmpty,
      fact "Die Verfügung knüpft rechtlich gerade an den Eintritt der angeordneten Nacherbfolge an" named refs,
      phase.pendingAt r.begins.time t "Angeordnete Nacherbfolge ist noch nicht eingetreten" refs]
  | .legacy instrument named phase => .all [
      .check "Vom Erblasser angeordnetes Vermächtnis ist identifiziert" !instrument.isEmpty,
      fact "Die Verfügung knüpft rechtlich gerade an den Anfall dieses Vermächtnisses an" named refs,
      phase.pendingAt r.begins.time t "Das bezeichnete Vermächtnis ist noch nicht angefallen" refs]
  | .unsettled => fact "Letztwillig gewählte Dauer und mögliche besondere Ereignisanordnung sind geklärt" .unknown refs

def VitalEnd.terminates (d : VitalEnd) (r : Term) (m : Matter) (t : Tick) : Guard := .all [
  .check "Befund betrifft den zeitlich begrenzten Ausschluss und einen bezeichneten Beteiligten"
    (r.mode == .fixedExclusion && !d.person.isEmpty),
  m.context.observe d.death "Tod gerade dieses Beteiligten ist festgestellt" t [deathId],
  earlier "Tod liegt nach Beginn der befristeten Regelung" r.begins.time d.death.time [deathId],
  fact "Verstorbene Person war im maßgeblichen Zeitpunkt Teilhaber" d.wasParticipantThen [deathId],
  .deny (fact "Fortsetzung des Ausschlusses trotz Todesfalls ist nach individueller Auslegung bestimmt"
    d.contraryContinuation [deathId])]

def Term.deathEnded (r : Term) (m : Matter) (t : Tick) : Guard :=
  if r.mode == .fixedExclusion then r.possibleEarlierDeath.someGround (·.terminates r m t) t
    "Einschlägiger Tod eines Teilhabers samt Regelungsauslegung abschließend geprüft" [deathId]
  else .bottom

private def Term.unrecordedNotice (r : Term) : Guard :=
  if r.noEffectiveNotice == .yes then
    fact "Für diese Bindung liegt im vollständig geprüften Zeitraum eine weitere wirksame Kündigung vor" .no [dispositionId]
  else
    unresolved "Anderer qualifizierter Kündigungszugang und Ablauf seiner Frist sind aufgeklärt"
      r.noEffectiveNotice [dispositionId]

def Term.noticeSatisfied (r : Term) (m : Matter) (t : Tick) : Guard := match r.notice with
  | some n =>
    let filing := Guard.all [m.context.observe n.receipt "Wirksame Kündigung der Teilungsbindung ging zu" t [dispositionId],
      fact "Diese Kündigung gehört zur betrachteten Regelung und zum maßgeblichen Gegenüber"
        n.legallyEffectiveForThisRestriction [dispositionId]]
    if filing.established then .all [filing,
      match n.receipt.time with
      | some start => .all [n.requiredPeriod.explained start "Rechtlich berechnete Kündigungsfrist" [dispositionId],
          match n.requiredPeriod.boundary start with
          | some stop => .check "Kündigungsfrist ist abgelaufen" (stop ≤ t)
          | none => fact "Wirksamkeitszeit nach der Kündigungsfrist ist bestimmt" .unknown [dispositionId]]
      | none => fact "Rechtlicher Beginn der Kündigungsfrist bekannt" .unknown [dispositionId]]
    else .any [filing, r.unrecordedNotice]
  | none => r.unrecordedNotice

def Term.validRestriction (r : Term) (m : Matter) (t : Tick) : Guard := .all [
  r.inScope m t,
  .deny (fact "Regelung verstößt im geprüften Umfang gegen das zwingende Teilungsverlangen aus wichtigem Grund"
    r.conflictsWithMandatoryRight [voidId]),
  (match r.origin with | .agreement => .top | .testamentary => r.eventLimit m t),
  r.ordinaryContractualEnd.pendingAt r.begins.time t "Regelung hat ihren sonstigen rechtlich vorgesehenen Endpunkt noch nicht erreicht"
    [referencesId, analogousId],
  .deny (r.deathEnded m t),
  if r.mode == .noticeRequired then .deny (r.noticeSatisfied m t) else .top]

def Term.impedes (r : Term) (m : Matter) (t : Tick) (important : Evidence) : Guard := .all [
  r.validRestriction m t, .deny (fact "Ein wichtiger Grund erlaubt dieses Teilungsverlangen trotz der Regelung"
    important [importantId, noticeWaiverId])]

def Term.findings (r : Term) (m : Matter) (important : Evidence) : List (Branch String) :=
  let t := m.context.asOf
  let basis := if r.origin == .testamentary then dispositionId else referencesId
  [result "partition-restriction-created" r.id
    "Die bezeichnete Regelung betrifft den gesetzlichen Anwendungsbereich einer Teilungsbindung. Ihre Wirkung folgt aus der weiteren Prüfung."
    [basis] (r.inScope m t) r.begins.time,
   result "mandatory-partition-right-invalidates-contrary-restriction" r.id
    "Die dem zwingenden Teilungsverlangen zuwiderlaufende Bindung ist im geprüften Umfang unwirksam."
    [voidId, analogousId] (.all [r.inScope m t, fact "Die Bindung verstößt gegen das zwingende Teilungsrecht"
        r.conflictsWithMandatoryRight [voidId]]),
   result "partition-restriction-presently-bars-demand" r.id
    "Die Bindung hindert ein gewöhnliches Teilungsverlangen im geprüften Umfang zum Bewertungszeitpunkt."
    [basis, importantId, noticeWaiverId] (r.impedes m t important),
   result "important-ground-overcomes-selected-restriction" r.id
    "Ein wichtiger Grund erlaubt das Teilungsverlangen gegenüber dieser Bindung, bei Kündigungsfrist auch ohne deren Einhaltung."
    [importantId, noticeWaiverId] (.all [r.validRestriction m t,
      fact "Wichtiger Grund betrifft gerade diese Teilung" important [importantId]]),
   result "fixed-partition-restriction-ended-at-participant-death" r.id
    "Die befristete Teilungsbindung endet im geprüften Zweifelsfall mit dem Tod des bezeichneten Beteiligten."
    [deathId, analogousId] (.all [r.inScope m t, r.deathEnded m t])] ++
  (if r.origin == .agreement then [] else
    [result "testamentary-restriction-still-within-legal-duration" r.id
      "Der gesetzlich zulässige Zeitrahmen der gewählten letztwilligen Teilungsbindung ist noch offen für ihre Wirkung."
      [ordinaryLimitId, conditionalLimitId, legalPersonLimitId] (.all [r.inScope m t, r.eventLimit m t]),
     result "testamentary-restriction-ended-under-legal-duration-rule" r.id
      "Die gesetzliche Zeitwirkung der konkret gewählten letztwilligen Teilungsbindung ist beendet."
      [ordinaryLimitId, conditionalLimitId, legalPersonLimitId] (.all [r.inScope m t, .deny (r.eventLimit m t)])])

structure SpecialSuccession where
  term : Term
  successor : String
  followedShare : String
  successionAt : Observed := {}
  sameShareAndGenuineSpecialSuccession : Evidence := .unknown
  realtyRuleApplies : Evidence := .unknown
  registryEntry : Observed := {}
  registeredAsBurdenOfThisShare : Evidence := .unknown
  deriving Repr

def SpecialSuccession.binds (f : SpecialSuccession) (m : Matter) (t : Tick) : Guard :=
  let refs := [successorId, registryId, analogousId]
  let land := fact "Für diese Drittwirkung ist § 1010 Abs. 1 anwendbar" f.realtyRuleApplies refs
  .all [f.term.validRestriction m t,
    .check "Sondernachfolger und nachgefolgter Anteil sind bestimmt" (!f.successor.isEmpty && !f.followedShare.isEmpty),
    m.context.observe f.successionAt "Sondernachfolge in den betroffenen Anteil ist rechtlich eingetreten" t refs,
    earlier "Die geprüfte Bindung bestand vor der Sondernachfolge" f.term.begins.time f.successionAt.time refs,
    fact "Es handelt sich um die einschlägige Sondernachfolge in genau den belasteten Anteil"
      f.sameShareAndGenuineSpecialSuccession refs,
    .any [.deny land,
      .all [land, fact "Regelung ist als Belastung genau dieses Anteils im Grundbuch eingetragen"
        f.registeredAsBurdenOfThisShare refs,
        match f.successionAt.time with
        | some atTime => m.context.observe f.registryEntry "Eintragung bestand bei der Sondernachfolge" atTime refs
        | none => fact "Zeitlicher Bezug der Eintragung zum Erwerb geklärt" .unknown refs]]]

structure Attachment where
  term : Term
  creditor : String
  shareHolder : String
  effected : Observed
  attachedTheRelevantShare : Evidence := .unknown
  notMerelyProvisionallyEnforceable : Evidence := .unknown
  deriving Repr

def Attachment.overcomes (f : Attachment) (m : Matter) (t : Tick) : Guard := .all [
  f.term.validRestriction m t,
  .check "Gläubiger und betroffener Miterbe sind bezeichnet" (!f.creditor.isEmpty && !f.shareHolder.isEmpty),
  m.context.observe f.effected "Pfändung gerade dieses Teilhaberanteils wurde erwirkt" t [attachmentId],
  fact "Der Gläubiger hat aufgrund seines Titels diesen Anteil gepfändet" f.attachedTheRelevantShare [attachmentId],
  fact "Schuldtitel ist nicht bloß vorläufig vollstreckbar" f.notMerelyProvisionallyEnforceable [attachmentId]]

def SpecialSuccession.finding (f : SpecialSuccession) (m : Matter) : Branch String :=
  result "partition-restriction-binds-special-successor" f.successor
    "Die Bindung wirkt im geprüften Umfang für und gegen den Sondernachfolger. Soweit § 1010 Abs. 1 einschlägig ist, stützt die Eintragung die Wirkung bei Erwerb."
    [successorId, registryId, analogousId] (f.binds m m.context.asOf) f.successionAt.time

def Attachment.finding (f : Attachment) (m : Matter) : Branch String :=
  result "creditor-may-demand-partition-despite-selected-restriction" f.creditor
    "Der pfändende Gläubiger kann sich gegenüber dieser konkreten Teilungsbindung auf den qualifizierten Titel stützen."
    [attachmentId, analogousId] (f.overcomes m m.context.asOf) f.effected.time

end Restraint

namespace CreditorDelay

structure DualPublication where
  federalGazette : Observed := {}
  courtGazette : Observed := {}
  publicationsBelongToThisCall : Evidence := .unknown
  sixMonths : Clock := {}
  deriving Repr

def DualPublication.last (d : DualPublication) : Option Tick := do
  let a ← d.federalGazette.time
  let b ← d.courtGazette.time
  some (max a b)

def DualPublication.pending (d : DualPublication) (m : Matter) (issued : Option Tick) (t : Tick) : Guard :=
  let refs := [publicCallId, publicationId, publicationStartId]
  if !(d.last.any (· ≤ t)) || d.federalGazette.occurred != .yes || d.courtGazette.occurred != .yes then
    unresolved "Wirkung des Aufschubs vor abgeschlossener Doppelveröffentlichung ist für diese Aufforderung geklärt"
      (if d.federalGazette.occurred == .disputed || d.courtGazette.occurred == .disputed then .disputed else .unknown) refs
  else .all [m.context.observe d.federalGazette "Veröffentlichung im Bundesanzeiger ist festgestellt" t refs,
    m.context.observe d.courtGazette "Veröffentlichung im maßgeblichen Blatt des Nachlassgerichts ist festgestellt" t refs,
    earlier "Erlass der Aufforderung ging der Einrückung im Bundesanzeiger voraus" issued d.federalGazette.time refs,
    earlier "Erlass der Aufforderung ging der Einrückung im gerichtlichen Bekanntmachungsblatt voraus"
      issued d.courtGazette.time refs,
    fact "Beide Einrückungen veröffentlichen dieselbe rechtlich wirksame öffentliche Aufforderung"
      d.publicationsBelongToThisCall refs,
    match d.last with
    | some start => .all [d.sixMonths.explained start "Rechtlich berechnete Sechsmonatsfrist ab letzter Einrückung" refs,
        match d.sixMonths.boundary start with
        | some stop => .check "Bewertung liegt vor dem ersten Zeitpunkt nach Ende der Anmeldungsfrist" (t < stop)
        | none => fact "Ende der Frist ab der letzten Einrückung ist festgestellt" .unknown refs]
    | none => fact "Einrückungsdaten für den rechtlich maßgeblichen Fristbeginn sind festgestellt" .unknown refs]

inductive Procedure where
  | judicial (endState : Phase)
  | publicCall (publications : DualPublication)
  deriving Repr

structure Motion where
  id : String
  estate : String
  scope : Scope
  requestingCoheir : String
  request : Observed := {}
  requestAsAuthorizedCoheir : Evidence := .unknown
  track : Procedure
  initiation : Observed := {}
  rightProceedingOrCall : Evidence := .unknown
  promptlyAfterRequest : Evidence := .unknown
  deriving Repr

def Motion.related (r : Motion) (m : Matter) (t : Tick) : Guard := .all [
  m.live t [postponedId], .check "Aufschubverlangen gehört zur konkreten Teilungsfrage desselben Nachlasses"
    (!r.id.isEmpty && !r.scope.subject.isEmpty && !r.requestingCoheir.isEmpty && r.estate == m.context.estate && r.scope.overlaps m.scope),
  m.context.observe r.request "Miterbe hat den Aufschub verlangt" t [postponedId],
  match r.request.time with
  | some atTime => .all [m.community.memberAt r.requestingCoheir atTime [postponedId],
      fact "Berechtigung dieses Miterben für das bezeichnete Aufschubverlangen ist rechtlich belegt"
        r.requestAsAuthorizedCoheir [postponedId]]
  | none => fact "Zugehörigkeit des Anspruchstellers im Zeitpunkt des Verlangens ist geprüft" .unknown [postponedId]]

def Motion.timelyInitiation (r : Motion) (m : Matter) (t : Tick) : Guard :=
  let refs := [postponedId, promptlyId]
  let action := m.context.observe r.initiation (match r.track with
      | .judicial _ => "Antrag auf Einleitung wurde gestellt"
      | .publicCall _ => "Die öffentliche Aufforderung wurde erlassen") t refs
  let proper := fact "Einleitung betrifft ein zulässiges Aufgebot nach § 1970 oder die gesetzlich korrekte Aufforderung nach § 2061"
      r.rightProceedingOrCall refs
  if action.established false && !r.initiation.time.any (· ≤ t) then .all [proper,
    .any [action, fact "Eine rechtzeitig nachholbare Einleitung ist zu diesem Zeitpunkt noch zu beurteilen"
      (match r.promptlyAfterRequest with | .no => .no | .disputed => .disputed | _ => .unknown) refs]]
  else .all [action, proper,
    match r.initiation.time, r.request.time with
    | some started, some demanded => if started < demanded then .top else if demanded < started then
        fact "Die damals noch fehlende Einleitung erfolgte für dieses Verlangen unverzüglich" r.promptlyAfterRequest refs
      else if r.promptlyAfterRequest == .yes then .top else
        unresolved "Reihenfolge der Einleitung und des Verlangens bei gleicher Zeitmarke ist geklärt"
          r.promptlyAfterRequest refs
    | _, _ => fact "Für die Unverzüglichkeit maßgebliche Reihenfolge ist festgestellt" .unknown refs]

def Motion.applies (r : Motion) (m : Matter) (t : Tick) : Guard := .all [
  r.related m t, r.timelyInitiation m t,
  match r.track with
  | .judicial status => status.pendingAt r.initiation.time t "Zulässiges Aufgebotsverfahren ist noch nicht beendet"
      [postponedId, procedureId]
  | .publicCall publications => publications.pending m r.initiation.time t]

def Motion.findings (r : Motion) (m : Matter) : List (Branch String) :=
  let t := m.context.asOf
  let route := match r.track with | .judicial _ => [procedureId] | .publicCall _ => [publicCallId, publicationId, publicationStartId]
  [result "partition-postponement-initiated-in-time" r.id
    "Das einschlägige Verfahren war schon eingeleitet oder die erst auf das Verlangen folgende Einleitung erfolgte unverzüglich."
    ([postponedId, promptlyId] ++ route) (.all [r.related m t, r.timelyInitiation m t]) r.initiation.time,
   result "partition-delayed-for-creditor-procedure" r.id
    "Diese Auseinandersetzung ist auf das Verlangen bis zur Beendigung des Aufgebots oder bis zum Ablauf der Anmeldungsfrist aufzuschieben."
    (postponedId :: route) (r.applies m t)]

end CreditorDelay

structure Demand where
  matter : Matter
  uncertainShares : Review PendingShares := {}
  restrictions : Review Restraint.Term := {}
  creditorPostponements : Review CreditorDelay.Motion := {}
  importantGround : Evidence := .unknown
  deriving Repr

def Demand.support (d : Demand) : Guard :=
  let m := d.matter
  let t := m.context.asOf
  .all [m.claimant t [demandId],
    .deny (d.uncertainShares.someGround (·.applies m t) t "Gesetzlicher Aufschub wegen unbestimmter Erbteile ist geprüft" [birthId, adoptionId]),
    .deny (d.restrictions.someGround (·.impedes m t d.importantGround) t "Einschlägige Teilungsbindungen sind abschließend geprüft" [dispositionId]),
    .deny (d.creditorPostponements.someGround (·.applies m t) t "Ausstehende Gläubigerverfahren mit wirksamem Aufschubverlangen sind geprüft" [postponedId])]

def Demand.findings (d : Demand) : List (Branch String) :=
  let m := d.matter
  [result "coheir-can-demand-partition" m.applicant
    "Der Miterbe kann die Auseinandersetzung im bezeichneten Umfang verlangen."
    [demandId] d.support,
   result "partition-demand-not-subject-to-limitation" m.applicant
    "Der Auseinandersetzungsanspruch im geprüften Umfang unterliegt nicht der Verjährung."
    [referencesId, prescriptionId] (m.claimant m.context.asOf [referencesId, prescriptionId])] ++
  d.uncertainShares.records.map (·.finding m) ++
  d.restrictions.records.flatMap (·.findings m d.importantGround) ++
  d.creditorPostponements.records.flatMap (·.findings m)

def Demand.toCase (d : Demand) : PackageCase := d.matter.toCase d.findings [
  "Geprüft sind die Gründe, die das Teilungsverlangen im bezeichneten Umfang betreffen. Das erstmalige Verlangen bewirkt keine Durchführung. Eine unvollständige Prüfung möglicher Hinderungsgründe lässt das Verlangen offen.",
  "Eine Teilungsbindung richtet sich nach dem konkret geprüften Umfang. Wichtiger Grund, Unverzüglichkeit und rechtlich errechnete Fristen sind Fallbefunde. Eine Ausnahme gegenüber der Bindung beseitigt einen selbständigen gesetzlichen Aufschub nicht."]

namespace PartitionMethods

inductive ObjectKind where
  | property | movable | receivable | unknown
  deriving BEq, Repr

inductive SaleOutcome where
  | succeeded | failed | unknown | disputed
  deriving BEq, Repr

structure SaleAttempt where
  object : String
  occurred : Observed
  properAttempt : Evidence := .unknown
  outcome : SaleOutcome := .unknown
  deriving Repr

structure Repetition where
  requestedBy : String
  requested : Observed
  attempt : SaleAttempt
  repeatOfThisAttempt : Evidence := .unknown
  deriving Repr

structure MethodFacts where
  matter : Matter
  object : String
  kind : ObjectKind
  belongsToSelectedPartition : Evidence := .unknown
  sameKindPartsWithoutLostValueAndInQuotas : Evidence := .unknown
  equalPartsInSelectedGroup : Evidence := .unknown
  thirdPartyDispositionForbidden : Evidence := .unknown
  claimCanBeCollected : Evidence := .unknown
  firstSale : Option SaleAttempt := none
  repetition : Option Repetition := none
  deriving Repr

def MethodFacts.base (f : MethodFacts) : Guard :=
  let m := f.matter
  .all [m.live m.context.asOf [referencesId], .check "Teilungsgegenstand ist bezeichnet und liegt im gewählten Umfang"
      (!f.object.isEmpty && m.scope.overlaps (.asset f.object)),
    fact "Gegenstand gehört zum Nachlass und in die konkret zulässige Auseinandersetzung"
      f.belongsToSelectedPartition [referencesId]]

def MethodFacts.realDivision (f : MethodFacts) : Guard :=
  fact "Gegenstände lassen sich ohne Wertminderung in gleichartige, den Anteilen entsprechende Teile zerlegen"
    f.sameKindPartsWithoutLostValueAndInQuotas [naturalId]

def MethodFacts.collectionOpposed (f : MethodFacts) : Guard := match f.kind with
  | .receivable => fact "Die gemeinschaftliche Forderung kann eingezogen werden" f.claimCanBeCollected [collectId]
  | .unknown => fact "Ist der Gegenstand eine einziehbare Gemeinschaftsforderung?" .unknown [collectId]
  | _ => .bottom

def MethodFacts.sale (f : MethodFacts) : Guard := .all [f.base, .deny f.realDivision, .deny f.collectionOpposed]

def MethodFacts.failed (f : MethodFacts) (a : SaleAttempt) : Guard :=
  let c := f.matter.context
  .all [.check "Der Verkaufsversuch betrifft denselben Gegenstand" (a.object == f.object),
    c.observe a.occurred "Der bezeichnete Verkaufsversuch ist belegt" c.asOf [repeatId],
    fact "Es handelt sich um den zur Teilung gehörigen ordnungsgemäßen Verkaufsversuch" a.properAttempt [repeatId],
    fact "Der Versuch blieb erfolglos" (match a.outcome with
      | .failed => .yes | .succeeded => .no | .unknown => .unknown | .disputed => .disputed) [repeatId]]

def MethodFacts.findings (f : MethodFacts) : List (Branch String) :=
  let m := f.matter
  let t := m.context.asOf
  let noThird := fact "Veräußerung an Dritte ist in diesem Umfang unstatthaft" f.thirdPartyDispositionForbidden [internalSaleId]
  let publicSale := Guard.all [f.sale, .deny noThird]
  let initialFailure := f.firstSale.elim (fact "Ein qualifizierter erster Verkaufsversuch blieb erfolglos" .unknown [repeatId]) (f.failed ·)
  [result "partition-by-kind-division" f.object
    "Die Auseinandersetzung erfolgt durch Aufteilung in Natur im bezeichneten Umfang."
    [referencesId, naturalId] (.all [f.base, f.realDivision]),
   result "equal-portions-assigned-by-lot" f.object "Die gleichen Teile werden durch das Los verteilt."
    [lotsId] (.all [f.base, f.realDivision, fact "Für diese Zuteilung sind die Teile gleich" f.equalPartsInSelectedGroup [lotsId]]),
   result "partition-realized-through-sale" f.object
    "Der Gegenstand ist nach der einschlägigen Verkaufsart zu verwerten und der Erlös zu teilen."
    [saleId, collectId] f.sale,
   result "partition-sale-by-pledge-sale-procedure" f.object
    "Mangels zulässiger Teilung in Natur erfolgt der Verkauf nach den Vorschriften über den Pfandverkauf."
    [saleId] (.all [publicSale, .check "Gegenstand ist kein Grundstück und ist rechtlich typisiert"
      (f.kind == .movable || f.kind == .receivable)]),
   result "partition-sale-by-land-auction" f.object
    "Das Grundstück ist im Verfahren der Zwangsversteigerung zu verwerten."
    [saleId] (.all [publicSale, .check "Gegenstand ist ein Grundstück" (f.kind == .property)]),
   result "partition-auction-among-participants-only" f.object
    "Bei unstatthafter Veräußerung an Dritte bleibt die Versteigerung unter den Beteiligten."
    [internalSaleId] (.all [f.sale, noThird]),
   result "collectible-common-claim-cannot-be-sold-for-partition" f.object
    "Die einziehbare Gemeinschaftsforderung darf in diesem Teilungsweg nicht verkauft werden."
    [collectId] (.all [f.base, f.collectionOpposed]),
   result "coheir-may-demand-common-collection" f.object
    "Der Miterbe kann Einziehung der Forderung für die Gemeinschaft verlangen."
    [collectionDemandId] (.all [f.base, m.claimant t [collectionDemandId], f.collectionOpposed]),
   result "coheir-may-request-repetition-of-failed-sale" f.object
    "Der Miterbe kann die Wiederholung des erfolglosen Verkaufsversuchs verlangen."
    [repeatId] (.all [f.sale, initialFailure, m.claimant t [repeatId]])] ++
  f.repetition.elim [] (fun r => [result "coheir-bears-expense-of-unsuccessful-repeated-sale" r.requestedBy
    "Wer den wiederholten Verkaufsversuch verlangt hat, trägt bei seinem Misserfolg die Kosten."
    [repeatId] (.all [f.sale, initialFailure,
      m.context.observe r.requested "Diese Person verlangte die Wiederholung" t [repeatId],
      match r.requested.time with
      | some atTime => m.community.memberAt r.requestedBy atTime [repeatId]
      | none => fact "Berechtigter im Zeitpunkt des Wiederholungsverlangens festgestellt" .unknown [repeatId],
      earlier "Erster Misserfolg ging dem Wiederholungsverlangen voraus" (f.firstSale.bind (·.occurred.time)) r.requested.time [repeatId],
      earlier "Verlangen leitete den Wiederholungsversuch ein" r.requested.time r.attempt.occurred.time [repeatId],
      fact "Es handelt sich um genau die Wiederholung dieses Verkaufsversuchs" r.repeatOfThisAttempt [repeatId],
      f.failed r.attempt]) r.attempt.occurred.time])

def MethodFacts.toCase (f : MethodFacts) : PackageCase := f.matter.toCase f.findings [
  "Verfahren des Pfandverkaufs und der Zwangsversteigerung werden als Rechtswege bezeichnet. Ihre Durchführung und die tatsächliche Zuteilung sind eigene Verfahrensfragen."]

inductive DebtReference where
  | participantsJointly (allAreJointDebtors : Evidence) (shareBurdenOrFinancingIsVerified : Evidence)
  | againstParticipant (creditor debtor : String) (origin : Observed) (aroseFromCommunity : Evidence)
  deriving Repr

structure PartitionDebt where
  matter : Matter
  debt : String
  verifiedConnection : Evidence := .unknown
  basis : DebtReference
  specialSuccessor : Option String := none
  sameBurdenAndOpposableToSuccessor : Evidence := .unknown
  saleRequiredForPayment : Evidence := .unknown
  deriving Repr

def PartitionDebt.base (f : PartitionDebt) : Guard :=
  let m := f.matter
  let t := m.context.asOf
  .all [m.claimant t [referencesId], .check "Konkrete Schuld für diese Auseinandersetzung bezeichnet" !f.debt.isEmpty,
    fact "Bestand, Schuldner und Umfang der Schuld sind für die Auseinandersetzung festgestellt"
      f.verifiedConnection [referencesId],
    match f.basis with
    | .participantsJointly joint shares => Guard.all [
        fact "Die Beteiligten haften für diese Schuld als Gesamtschuldner" joint [jointDebtId],
        fact "Sie trägt eine nach § 748 anzusetzende Anteilsbelastung oder ist zu deren Erfüllung eingegangen"
          shares [jointDebtId]]
    | .againstParticipant creditor debtor origin arose => Guard.all [
        .check "Der Antragsteller erhebt eine eigene Forderung gegen einen anderen Beteiligten"
          (m.applicant == creditor && creditor != debtor && !debtor.isEmpty),
        m.context.observe origin "Entstehung der konkreten Forderung gegen den Teilhaber ist festgestellt" t [personalDebtId],
        match origin.time with
        | some occurred => m.community.memberAt debtor occurred [personalDebtId]
        | none => fact "Teilhaberstatus des ursprünglichen Schuldners bei Anspruchsentstehung geprüft" .unknown [personalDebtId],
        fact "Die Forderung gründet gerade auf dieser Gemeinschaft" arose [personalDebtId]]]

def PartitionDebt.findings (f : PartitionDebt) : List (Branch String) :=
  let own := match f.basis with | .participantsJointly .. => false | .againstParticipant .. => true
  let refs := if own then [personalDebtId, personalDebtExtensionsId] else [jointDebtId, successorDebtId, jointDebtSaleId]
  [result (if own then "partition-debtor-portion-pays-internal-claim" else "joint-obligation-paid-from-common-property") f.debt
    (if own then "Die Forderung darf aus dem Anteil des bezeichneten Schuldners berichtigt werden."
      else "Der Beteiligte kann die Berichtigung der Gesamtschuld aus dem gemeinschaftlichen Gegenstand verlangen.")
    (referencesId :: refs) f.base,
   result "sale-required-for-corresponding-partition-debt" f.debt
    "Soweit der Verkauf zur Berichtigung dieser Schuld nötig ist, ist der Verkaufsweg nach § 753 maßgeblich."
    (saleId :: refs) (.all [f.base, fact "Verkauf gerade zur Berichtigung dieser Schuld erforderlich" f.saleRequiredForPayment refs])] ++
  f.specialSuccessor.elim [] (fun receiver => [result "partition-debt-enforceable-against-special-successor" receiver
    "Der Berichtigungsanspruch kann im geprüften Umfang gegen den bezeichneten Sondernachfolger geltend gemacht werden."
    refs (.all [f.base, .check "Sondernachfolger bezeichnet" !receiver.isEmpty,
      fact "Sondernachfolge, relevanter Anteil, Anspruchsbezug und zusätzliche Drittwirkungsvoraussetzungen rechtlich geprüft"
        f.sameBurdenAndOpposableToSuccessor refs])])

inductive Defect where
  | defectiveTitle | defectiveThing | none | unknown | disputed
  deriving BEq, Repr

structure AllocatedItem where
  matter : Matter
  object : String
  allocatedTo : String
  liableParty : String
  allocated : Observed
  validPartitionAllocation : Evidence := .unknown
  liablePartyWasOtherParticipant : Evidence := .unknown
  proportion : Option Fraction := none
  proportionVerified : Evidence := .unknown
  defect : Defect := .unknown
  deriving Repr

def AllocatedItem.warranty (f : AllocatedItem) : Guard :=
  let refs := [referencesId, warrantyId]
  let m := f.matter
  let t := m.context.asOf
  .all [m.identifiedAt t refs,
    .check "Gegenstand, Empfänger und verschiedener weiterer Beteiligter sind eindeutig bezeichnet"
      (!f.object.isEmpty && !f.allocatedTo.isEmpty && !f.liableParty.isEmpty && f.allocatedTo != f.liableParty),
    .check "Zuteilung betrifft den ausgewählten Teilungsumfang" (m.scope.overlaps (.asset f.object)),
    m.context.observe f.allocated "Zuteilung des gemeinschaftlichen Gegenstandes ist erfolgt" t refs,
    fact "Zuteilung schließt genau diesen Gegenstand und diese Beteiligten bei der Auseinandersetzung ein" f.validPartitionAllocation refs,
    fact "Der bezeichnete Gewährleistungspflichtige gehörte zum übrigen Teilnehmerkreis" f.liablePartyWasOtherParticipant refs,
    fact "Sachmangel oder Rechtsmangel des zugeteilten Gegenstands ist qualifiziert belegt" (match f.defect with
      | .defectiveTitle | .defectiveThing => .yes | .none => .no | .unknown => .unknown | .disputed => .disputed) refs,
    fact "Der Anteil dieses Beteiligten im relevanten Gewährleistungsverhältnis ist rechtlich festgestellt" f.proportionVerified refs,
    match f.proportion with
    | some share => .check "Gewährleistungsquote ist positiv und höchstens eins" share.wellFormed
    | none => fact "Anteil des Beteiligten ist beziffert" .unknown refs]

def AllocatedItem.finding (f : AllocatedItem) : Branch String :=
  result "partition-warranty-like-seller-for-the-participant-share" f.liableParty
    s!"Wegen des Mangels gilt für diesen Beteiligten die Gewährleistung wie für einen Verkäufer zur Quote {(f.proportion.map Fraction.describe).getD "offen"}."
    [warrantyId] f.warranty f.allocated.time

end PartitionMethods

namespace Settlement

inductive Burden where
  | estatePool | allottedOnly (people : List String) | unknown | disputed
  deriving Repr

structure Facts where
  matter : Matter
  debt : Debt
  internalBurden : Burden := .unknown
  internalBurdenCertified : Evidence := .unknown
  matured : Evidence := .unknown
  disputedOnMerits : Evidence := .unknown
  necessaryReserve : Option Nat := none
  reserveMeasuredForThisDebt : Evidence := .unknown
  realizingAssetsNecessary : Evidence := .unknown
  deriving Repr

def Facts.base (f : Facts) : Guard := .all [
  f.matter.live f.matter.context.asOf [debtsId],
  .check "Nachlassforderung hat konkrete Identität, Nachlass und Gläubiger"
    (!f.debt.id.isEmpty && f.debt.estate == f.matter.context.estate && !f.debt.claimant.isEmpty),
  f.debt.origin.isEstateLiability]

def Facts.common (f : Facts) : Guard := .all [
  fact "Interne Belastungszuordnung für diese Nachlassverbindlichkeit ist belegt" f.internalBurdenCertified [debtsId, allottedDebtId],
  fact "Diese Nachlassverbindlichkeit ist aus dem gemeinschaftlichen Vermögen zu tragen" (match f.internalBurden with
    | .estatePool => .yes | .allottedOnly _ => .no | .unknown => .unknown | .disputed => .disputed) [debtsId]]

def Facts.reserveRequired (f : Facts) : Guard := .all [f.base, f.common,
  .any [.all [fact "Diese Verbindlichkeit besteht" f.debt.established [debtsId],
      .deny (fact "Verbindlichkeit ist bereits fällig" f.matured [reserveId])],
    fact "Diese Nachlassforderung ist in der Auseinandersetzung rechtlich erheblich streitig" f.disputedOnMerits [reserveId]]]

def Facts.allocatedBurden (f : Facts) : Guard := match f.internalBurden with
  | .allottedOnly people =>
    let m := f.matter
    let t := m.context.asOf
    .all [m.claimant t [allottedDebtId], f.base,
      fact "Antragsteller ist Teil des genau bezeichneten Kreises, dem diese Verbindlichkeit zur Last fällt"
        f.internalBurdenCertified [allottedDebtId],
      .check "Kreis umfasst den Antragsteller und ist eindeutig bezeichnet"
        (!people.isEmpty && people.contains m.applicant && people.eraseDups.length == people.length),
      .all (people.map (fun person => m.community.memberAt person t [allottedDebtId])),
      fact "Bestand dieser Nachlassschuld ist belegt" f.debt.established [debtsId]]
  | .estatePool => .bottom
  | .unknown | .disputed => fact "Die Nachlassverbindlichkeit belastet nur bezeichnete Miterben"
      (match f.internalBurden with | .disputed => .disputed | _ => .unknown) [allottedDebtId]

def Facts.findings (f : Facts) : List (Branch String) :=
  let confirmed := fact "Diese Nachlassverbindlichkeit ist im betrachteten Umfang materiell bestätigt" f.debt.established [debtsId]
  let payable := Guard.all [f.base, f.common, confirmed, fact "Die Verbindlichkeit ist fällig" f.matured [debtsId],
    .deny (fact "Die Forderung ist rechtlich erheblich streitig" f.disputedOnMerits [reserveId])]
  [result "pay-common-estate-debt-before-partition" f.debt.id
    "Die feststehende, fällige gemeinsame Nachlassverbindlichkeit ist vor der Überschussverteilung zu berichtigen."
    [debtsId] payable,
   result "reserve-needed-for-unmatured-or-disputed-estate-debt" f.debt.id
    "Für diese noch nicht fällige oder streitige Nachlassverbindlichkeit ist das zur Berichtigung Erforderliche zurückzubehalten."
    [reserveId] f.reserveRequired,
   result "specific-reservation-amount-identified" f.debt.id
    s!"Die fallbezogen nachgewiesene Rückstellung beträgt {(f.necessaryReserve.map toString).getD "offen"} in der verwendeten Einheit."
    [reserveId] (.all [f.reserveRequired,
      fact "Ein anhand der Akte bezifferter Rückstellungsbetrag liegt vor"
        (if f.necessaryReserve.isSome then .yes else .unknown) [reserveId],
      fact "Der Betrag ist für die mögliche Berichtigung genau dieser Forderung rechtlich festgestellt"
        f.reserveMeasuredForThisDebt [reserveId]]),
   result "burdened-coheirs-may-demand-payment-only-from-their-allocations" f.debt.id
    "Die belasteten Miterben können interne Berichtigung dieser Schuld ausschließlich aus ihrem Auseinandersetzungserwerb verlangen."
    [allottedDebtId] f.allocatedBurden,
   result "turn-estate-assets-into-money-as-needed-to-pay" f.debt.id
    "Zur Berichtigung ist der geprüfte Nachlass im erforderlichen Umfang in Geld umzusetzen."
    [realizationId] (.all [.any [payable, f.allocatedBurden],
      fact "Realisierung von Nachlassbestand im geprüften Umfang ist zur Berichtigung erforderlich"
        f.realizingAssetsNecessary [realizationId]])]

structure BookedAmount where
  debt : String
  amount : Nat
  settledOrProperlyReserved : Evidence := .unknown
  deriving Repr

structure Ledger where
  matter : Matter
  grossBeforeBookings : Option Nat := none
  allCommonDebtsAddressed : Evidence := .unknown
  valuationsComparableAndNoDoubleAccounting : Evidence := .unknown
  entries : List BookedAmount := []
  deriving Repr

def Ledger.total (f : Ledger) : Nat := f.entries.foldl (fun acc e => acc + e.amount) 0

def Ledger.readiness (f : Ledger) : Guard :=
  let m := f.matter
  let refs := [residueId, debtsId, reserveId]
  .all [m.live m.context.asOf refs,
    fact "Für die Teilungsverteilung sind alle gemeinsamen Schulden berichtigt oder erforderlichenfalls gedeckt"
      f.allCommonDebtsAddressed refs,
    fact "Bruttowert und Buchungen sind in derselben Einheit erfasst und enthalten keine Doppelzählung"
      f.valuationsComparableAndNoDoubleAccounting refs,
    .check "Buchungsliste enthält jeden bezeichneten Forderungsumfang höchstens einmal"
      ((f.entries.map BookedAmount.debt).eraseDups.length == f.entries.length && f.entries.all (!·.debt.isEmpty)),
    .all (f.entries.map (fun e => fact s!"Für {e.debt} sind {e.amount} wirksam berichtigt oder sachgerecht zurückbehalten"
      e.settledOrProperlyReserved refs)),
    match f.grossBeforeBookings with
    | some gross => .check "Belegte Belastungen übersteigen den angesetzten Bruttowert nicht" (f.total ≤ gross)
    | none => fact "Bruttowert der teilbaren Masse vor erfassten Buchungen ist bekannt" .unknown refs]

def Ledger.residue (f : Ledger) : Option Nat := if f.readiness.established then f.grossBeforeBookings.map (· - f.total) else none

def Ledger.quota (f : Ledger) : Option Fraction :=
  let m := f.matter
  let t := m.context.asOf
  let active := m.community.members.filter (·.activeAt t)
  if !(m.community.membersKnownAt t [residueId]).established then none else do
    let statutoryShares ← active.mapM (fun member => do
      let share ← member.share
      if member.shareQualified == .yes && share.wellFormed then some (member.person, share) else none)
    let sum := statutoryShares.foldl (fun acc (_, share) => Fraction.add acc share) (⟨0, 1⟩ : Fraction)
    if sum.numerator == sum.denominator then (statutoryShares.find? (·.1 == m.applicant)).map (·.2) else none

def Ledger.distribution (f : Ledger) : Option Fraction := do
  let net ← f.residue
  let share ← f.quota
  if (f.matter.claimant f.matter.context.asOf [residueId]).established then
    some ⟨net * share.numerator, share.denominator⟩ else none

def Ledger.finding (f : Ledger) : Branch String :=
  let m := f.matter
  result "net-estate-surplus-distributed-in-inheritance-quota" m.applicant
    s!"Der nach Schuldenberichtigung und erforderlicher Deckung verbleibende Überschuss gebührt im Erbteilsverhältnis. Geprüfter Anteil am Rechenbetrag: {(f.distribution.map Fraction.describe).getD "offen"}."
    [residueId] (.all [f.readiness, m.claimant m.context.asOf [residueId],
      fact "Kreis und Quoten der betroffenen Miterben sind vollständig und addieren sich zu eins"
        (if f.quota.isSome then .yes else .unknown) [residueId]])

inductive WritingContent where
  | decedentPersonal | theirFamily | entireEstate | other | unknown | disputed
  deriving Repr

structure Writing where
  matter : Matter
  document : String
  content : WritingContent
  actualDocumentAndLegalReference : Evidence := .unknown
  deriving Repr

def Writing.finding (f : Writing) : Branch String :=
  result "covered-estate-documents-remain-in-common" f.document
    "Das gesetzlich bezeichnete Schriftstück verbleibt bei der Auseinandersetzung gemeinschaftlich."
    [documentsId] (.all [f.matter.identifiedAt f.matter.context.asOf [documentsId],
      .check "Schriftstück ist konkret bezeichnet" !f.document.isEmpty,
      fact "Schriftstück und zugeordneter Inhalt in dieser Auseinandersetzung sind rechtlich bestätigt"
        f.actualDocumentAndLegalReference [documentsId],
      fact "Inhalt betrifft persönliche Verhältnisse des Erblassers, seine Familie oder den ganzen Nachlass" (match f.content with
        | .decedentPersonal | .theirFamily | .entireEstate => .yes | .other => .no
        | .unknown => .unknown | .disputed => .disputed) [documentsId]])

end Settlement

namespace Instructions

structure ThirdDetermination where
  designated : String
  decisionMaker : String
  decision : Observed := {}
  equitableDiscretionWasDelegated : Evidence := .unknown
  personIsQualifiedThirdParty : Evidence := .unknown
  actuallyDeterminesSelectedScope : Evidence := .unknown
  manifestlyUnfair : Evidence := .unknown
  judicialDecision : Observed := {}
  judgmentForSameScope : Evidence := .unknown
  deriving Repr

structure Facts where
  matter : Matter
  instrument : String
  instructionsInEffectiveLastWill : Evidence := .unknown
  appliesToThisDivision : Evidence := .unknown
  third : Option ThirdDetermination := none
  deriving Repr

def Facts.base (f : Facts) : Guard := .all [f.matter.identifiedAt f.matter.context.asOf [instructionsId],
  .check "Letztwillige Verfügung mit dieser Anordnung ist bezeichnet" !f.instrument.isEmpty,
  fact "Erblasser hat die bezeichnete Aufteilungsanordnung wirksam letztwillig getroffen"
    f.instructionsInEffectiveLastWill [instructionsId],
  fact "Anordnung gilt in gerade dieser Auseinandersetzung und dem konkret betrachteten Umfang"
    f.appliesToThisDivision [instructionsId]]

def Facts.delegated (f : Facts) (d : ThirdDetermination) : Guard := .all [f.base,
  .check "Bezeichneter Dritter ist identifiziert" !d.designated.isEmpty,
  fact "Entscheidung ist in diesem Umfang einem dazu bezeichneten Dritten nach billigem Ermessen übertragen"
    d.equitableDiscretionWasDelegated [discretionId],
  fact "Bezeichnete Person ist für diese Entscheidung als Dritter qualifiziert" d.personIsQualifiedThirdParty [discretionId]]

def Facts.findings (f : Facts) : List (Branch String) :=
  let m := f.matter
  [result "testator-instructions-for-this-division" m.scope.subject
    "Der Erblasser hat für die konkrete Auseinandersetzung eine wirksame Teilungsanordnung getroffen."
    [instructionsId] f.base] ++ f.third.elim [] (fun d =>
    let qualifies := f.delegated d
    let made := Guard.all [qualifies,
      .check "Entscheidung stammt vom benannten Dritten" (d.decisionMaker == d.designated),
      m.context.observe d.decision "Der beauftragte Dritte hat eine Bestimmung getroffen" m.context.asOf [discretionId],
      fact "Bestimmung beruht auf derselben Anordnung und betrifft diese Aufteilung" d.actuallyDeterminesSelectedScope [discretionId]]
    let unfair := fact "Gerade diese Bestimmung ist offenbar unbillig" d.manifestlyUnfair [grosslyUnfairId]
    [result "third-party-may-determine-partition-equitably" d.designated
      "Die Teilung kann nach billigem Ermessen des benannten Dritten bestimmt werden."
      [discretionId] qualifies,
     result "third-party-partition-ruling-binds-coheirs" m.scope.subject
      "Die geprüfte Drittbestimmung ist für die Erben verbindlich."
      [discretionId, grosslyUnfairId] (.all [made, .deny unfair]) d.decision.time,
     result "manifestly-unfair-determination-replaced-through-judgment" m.scope.subject
      "Die offenbar unbillige Drittbestimmung bindet die Erben nicht. Die Bestimmung erfolgt durch Urteil."
      [grosslyUnfairId] (.all [made, unfair]) d.decision.time,
     result "court-judgment-determines-same-division" m.scope.subject
      "Das einschlägige Urteil über die Bestimmung der Auseinandersetzung ist belegt."
      [grosslyUnfairId] (.all [made, unfair,
        m.context.observe d.judicialDecision "Gerichtliche Bestimmung für den bezeichneten Umfang liegt vor" m.context.asOf [grosslyUnfairId],
        earlier "Drittbestimmung ging dem ersetzenden Urteil voraus" d.decision.time d.judicialDecision.time [grosslyUnfairId],
        fact "Urteil ist für diese Bestimmung und deren Wirkung rechtlich erfasst" d.judgmentForSameScope [grosslyUnfairId]])
      d.judicialDecision.time])

inductive FarmIntent where
  | genuineDoubt | earningsExpresslyChosen | differentValuationDecisive | unknown | disputed
  deriving BEq, Repr

structure FarmTakeover where
  matter : Matter
  farm : String
  beneficiary : String
  belongsToEstateAsLandgut : Evidence := .unknown
  rightToTakeOverGrantedByTestator : Evidence := .unknown
  intent : FarmIntent := .unknown
  sustainableNetUnderPriorUse : Option Int := none
  orderlyOperationAndSustainableNetVerified : Evidence := .unknown
  appraisedEarningsValue : Option Nat := none
  appraisalBasedOnQualifiedSustainableNet : Evidence := .unknown
  deriving Repr

def FarmTakeover.qualifies (f : FarmTakeover) : Guard :=
  let refs := [farmPresumptionId]
  let m := f.matter
  .all [m.identifiedAt m.context.asOf refs,
    .check "Landgut und übernahmeberechtigter Miterbe bezeichnet" (!f.farm.isEmpty && !f.beneficiary.isEmpty),
    .check "Das Landgut gehört zum konkret geprüften Teilungsumfang" (m.scope.overlaps (.asset f.farm)),
    m.community.memberAt f.beneficiary m.context.asOf refs,
    fact "Gerade dieser Gegenstand ist ein zum Nachlass gehörendes Landgut" f.belongsToEstateAsLandgut refs,
    fact "Der Erblasser hat diesem Miterben das Übernahmerecht eingeräumt" f.rightToTakeOverGrantedByTestator refs]

def FarmTakeover.inDoubt (f : FarmTakeover) : Guard := .all [f.qualifies,
  fact "Nach Auslegung bleibt ein rechtlich relevanter Zweifel hinsichtlich des Wertansatzes" (match f.intent with
    | .genuineDoubt => .yes | .earningsExpresslyChosen | .differentValuationDecisive => .no
    | .unknown => .unknown | .disputed => .disputed) [farmPresumptionId]]

def FarmTakeover.findings (f : FarmTakeover) : List (Branch String) :=
  let refs := [farmPresumptionId, farmBasisId]
  let useEarnings := Guard.any [f.inDoubt, .all [f.qualifies,
    fact "Erblasser hat diesen Wertansatz ausdrücklich bestimmt" (match f.intent with
      | .earningsExpresslyChosen => .yes | .unknown => .unknown | .disputed => .disputed | _ => .no) refs]]
  [result "farm-takeover-presumed-at-earnings-value" f.farm
    "Für die Übernahme des Nachlasslandguts ist im geprüften Zweifelsfall der Ertragswert anzusetzen."
    [farmPresumptionId] f.inDoubt,
   result "farm-earnings-based-on-sustainable-operating-profit" f.farm
    "Der Ertragswert richtet sich nach dem nachhaltig erzielbaren Reinertrag bei bisheriger wirtschaftlicher Bestimmung und ordnungsmäßiger Bewirtschaftung."
    [farmBasisId] useEarnings,
   result "farm-earnings-value-supported-by-verified-appraisal" f.farm
    s!"Geprüfter Reinertrag: {(f.sustainableNetUnderPriorUse.map toString).getD "offen"}. Darauf bezogener Ertragswert: {(f.appraisedEarningsValue.map toString).getD "offen"}."
    [farmBasisId] (.all [useEarnings,
      fact "Nachhaltiger Reinertrag bei ordnungsmäßiger bisheriger Bewirtschaftung wurde beziffert"
        (if f.sustainableNetUnderPriorUse.isSome then f.orderlyOperationAndSustainableNetVerified else .unknown) refs,
      fact "Der bezifferte Ertragswert wurde fachlich anhand gerade dieser Ertragsgrundlage festgestellt"
        (if f.appraisedEarningsValue.isSome then f.appraisalBasedOnQualifiedSustainableNet else .unknown) refs])]

end Instructions

namespace Advancement

inductive Kind where
  | advancement | subsidyForIncome | preparationForVocation | otherGift | unknown | disputed
  deriving BEq, Repr

inductive Provision where
  | requireEqualization | excludeEqualization
  deriving BEq, Repr

structure Direction where
  provision : Provision
  expressed : Observed
  legallyPartOfThisGrant : Evidence := .unknown
  deriving Repr

structure Facts where
  matter : Matter
  gift : String
  grantor : String
  recipient : String
  actuallyGranted : Observed := {}
  legallyQualifiedKind : Kind := .unknown
  recipientStatutoryDescendantHeir : Evidence := .unknown
  applicantStatutoryDescendantHeir : Evidence := .unknown
  exactTransferAndBasic2050Scope : Evidence := .unknown
  directionHistory : Review Direction := {}
  totalAmount : Option Nat := none
  appropriateMeasure : Option Nat := none
  comparativeInputsReliablyEstablished : Evidence := .unknown
  deriving Repr

def Facts.scope (f : Facts) : Guard :=
  let m := f.matter
  let t := m.context.asOf
  let refs := [advancementsId, excessId, otherGiftId]
  .all [m.claimant t refs, m.community.memberAt f.recipient t refs,
    .check "Zuwendung stammt vom Erblasser und betrifft einen anderen bezeichneten Beteiligten"
      (!f.gift.isEmpty && f.grantor == m.context.decedent && f.recipient != m.applicant),
    f.actuallyGranted.byTime "Zuwendung wurde zu Lebzeiten des Erblassers bewirkt" t refs,
    earlier "Zuwendung ging dem Erbfall voraus" f.actuallyGranted.time (some m.context.fallAt) refs,
    fact "Empfänger gelangt als Abkömmling und gesetzlicher Erbe zur Erbfolge" f.recipientStatutoryDescendantHeir refs,
    fact "Vergleichender Miterbe gelangt als Abkömmling und gesetzlicher Erbe zur Erbfolge" f.applicantStatutoryDescendantHeir refs,
    fact "Zuwendung und Rechtsbeziehungen sind im bezeichneten Grundfall des § 2050 geklärt"
      f.exactTransferAndBasic2050Scope refs]

def Facts.directionRecord (f : Facts) (p : Provision) (refs : List String) : Guard :=
  let c := f.matter.context
  f.directionHistory.someGround (fun d => .all [
    .check "Anordnung hat die bei diesem Zweig erforderliche Richtung" (d.provision == p),
    match f.actuallyGranted.time with
    | some grantAt => d.expressed.byTime "Bezeichnete Bestimmung wurde spätestens bei der Zuwendung erklärt" grantAt refs
    | none => fact "Zeitlicher Bezug zu genau dieser Zuwendung ist festgestellt" .unknown refs,
    fact "Anordnung gehörte rechtlich zu dieser Zuwendung und wirkt im geprüften Ausgleichungsumfang"
      d.legallyPartOfThisGrant refs]) (f.actuallyGranted.time.getD c.asOf)
    "Vollständige Akte über bei dieser Zuwendung geltende Ausgleichungsanordnungen ist belegt" refs

def Facts.direction (f : Facts) (p : Provision) (refs : List String) : Guard :=
  let chosen := f.directionRecord p refs
  let contrary := f.directionRecord (if p == .requireEqualization then .excludeEqualization else .requireEqualization) refs
  if chosen.established && contrary.established then .all [chosen, contrary,
    fact "Bei derselben Zuwendung sind sowohl Anordnung als auch Ausschluss derselben Ausgleichung belegt" .disputed refs]
  else chosen

def Facts.typeMatches (f : Facts) (test : Kind → Bool) (refs : List String) : Guard :=
  fact "Die konkrete Zuwendung ist rechtlich dem geprüften gesetzlichen Zuwendungstyp zugeordnet"
    (match f.legallyQualifiedKind with
      | .unknown => .unknown | .disputed => .disputed | kind => if test kind then .yes else .no) refs

def Facts.excess (f : Facts) : Option Nat := do
  let paid ← f.totalAmount
  let appropriate ← f.appropriateMeasure
  if f.comparativeInputsReliablyEstablished == .yes then some (paid - appropriate) else none

def Facts.findings (f : Facts) : List (Branch String) :=
  let basic := f.scope
  let asAdvance := f.typeMatches (· == .advancement) [advancementsId, designationId]
  let excessiveKind := f.typeMatches (fun k => k == .subsidyForIncome || k == .preparationForVocation) [excessId]
  let exempt := f.direction .excludeEqualization [advancementsId]
  let ordered := f.direction .requireEqualization [otherGiftId]
  [result "advancement-subject-to-equalization" f.gift
    "Die Ausstattung aus dem Vermögen des Erblassers ist zwischen den bezeichneten gesetzlichen Abkömmlingserben auszugleichen."
    [advancementsId, designationId] (.all [basic, asAdvance, .deny exempt]),
   result "protected-advancement-excluded-by-contemporaneous-direction" f.gift
    "Die einschlägige Anordnung bei der Zuwendung schließt die gesetzliche Ausgleichung dieser Ausstattung im geprüften Umfang aus."
    [advancementsId] (.all [basic, asAdvance, exempt]),
   result "income-or-vocation-benefit-excess-subject-to-equalization" f.gift
    s!"Der über das den Vermögensverhältnissen des Erblassers entsprechende Maß hinausgehende Betrag ist auszugleichen. Bezifferter Mehrbetrag: {(f.excess.map toString).getD "offen"}."
    [excessId] (.all [basic, excessiveKind,
      match f.excess with
      | some a => .check "Ein nach den Vermögensverhältnissen ermittelter Mehrbetrag ist entstanden" (0 < a)
      | none => unresolved "Zuwendungsbetrag und angemessenes Maß in vergleichbarer Einheit sind rechtlich festgestellt"
          f.comparativeInputsReliablyEstablished [excessId]]),
   result "other-inter-vivos-gift-equalized-if-ordered-at-grant" f.gift
    "Für die andere Zuwendung unter Lebenden ist Ausgleichung aufgrund der bei der Zuwendung geltenden Anordnung geschuldet."
    [otherGiftId] (.all [basic, f.typeMatches (· == .otherGift) [otherGiftId], ordered])]

def Facts.toCase (f : Facts) : PackageCase := f.matter.toCase f.findings [
  "Erlangt ein Erbe seine Abkömmlingsstellung erst später, fällt ein anderer Abkömmling weg oder beruht sein Erbteil auf gewillkürter Berufung, sind §§ 2051–2054 gesondert zu prüfen. Dieses Paket entscheidet den Grund und gesetzlichen Umfang nach § 2050. Anrechnung, gesonderter Wertstichtag und Behandlung des Mehrempfangs folgen aus §§ 2055–2056.",
  "Ausstattung nach § 1624 und Angemessenheit nach den Vermögensverhältnissen sind bezogene Rechtsprämissen. Das Paket berechnet eine Differenz zwischen nachgewiesenen Vergleichsbeträgen."]

end Advancement

namespace Examples

private def matter (id description : String) (t : Tick := 160) : Matter := {
  community := {
    context := ⟨id, description, "Erblasser P", "Nachlass P", 100, t, .yes, .yes⟩
    members := [⟨"Anna", .yes, 100, 400, .yes, .no, some ⟨1, 2⟩, .yes⟩,
      ⟨"Bela", .yes, 100, 400, .yes, .no, some ⟨1, 3⟩, .yes⟩,
      ⟨"Caro", .yes, 100, 400, .yes, .no, some ⟨1, 6⟩, .yes⟩]
    rosterCompleteForFall := .yes
    rosterCompleteForCheckedWindow := .yes
    division := .undividedThrough 400 .yes }
  scope := .entireEstate
  applicant := "Anna"
  legallyIdentifiedScope := .yes
  canActAsCoheirForThisMatter := .yes }

private def closed (records : List α := []) : Review α := ⟨records, some 400, .yes⟩

private def ordinaryDemand (id description : String) (t : Tick := 160) : Demand :=
  ⟨matter id description t, closed [], closed [], closed [], .no⟩

private def eligibleDemand := ordinaryDemand "E2042-unimpeded-partition-demand"
  "Anna verlangt die Auseinandersetzung der noch ungeteilten Erbengemeinschaft. Die Prüfung aller drei möglichen Sperren ist abgeschlossen."
private def incompleteDemand : Demand := {
  ordinaryDemand "E2042-incomplete-review-makes-demand-open"
    "Nur die Rollen und die bisher ungeteilte Rechtslage stehen fest. Der Bestand möglicher Teilungshindernisse ist ungeklärt." with
  restrictions := {} }

private def pendingShares (cause : UncertainHeirs) (phase : Phase := .pendingThrough 190 .yes) : PendingShares :=
  ⟨"Anteilsabhängiger Vorgang", "Nachlass P", .entireEstate, cause, .at 101, .yes, phase⟩
private def pregnancy : Demand := {
  ordinaryDemand "E2043-uncertainty-caused-by-expected-coheir-birth"
    "Die Geburt eines möglichen Miterben steht bevor. Deshalb sind gerade die Erbteile der übrigen Erben noch unbestimmt." with
  uncertainShares := closed [pendingShares .expectedBirth] }
private def resolvedShares : Demand := {
  ordinaryDemand "E2043-no-postponement-after-resolution-of-share-uncertainty"
    "Die Geburt bei t=140 hebt nach rechtlicher Prüfung die Unbestimmtheit auf." with
  uncertainShares := closed [pendingShares .expectedBirth (.ended (.at 140) .yes)] }
private def pendingDecision (id description : String) (cause : UncertainHeirs) : Demand := {
  ordinaryDemand id description with uncertainShares := closed [pendingShares cause] }
private def adoption := pendingDecision "E2043-pending-relevant-child-adoption"
  "Ein Antrag auf Annahme als Kind ist anhängig. Die verfahrensabhängige Erbquote bleibt offen." .adoptionApplication
private def annulment := pendingDecision "E2043-pending-relevant-annulment-of-adoption"
  "Eine für die Erbquote erhebliche Aufhebung eines Annahmeverhältnisses ist noch nicht entschieden." .adoptionAnnulment
private def foundation := pendingDecision "E2043-pending-recognition-of-testators-foundation"
  "Die noch ausstehende Anerkennung der vom Erblasser errichteten Stiftung macht die Quote der Miterben unbestimmt." .foundationRecognition

private def term : Restraint.Term := {
  id := "Letztwillige Bindung", estate := "Nachlass P", scope := .entireEstate,
  origin := .testamentary, mode := .unlimitedExclusion, begins := .at 100,
  lawfullyMadeAndAttributed := .yes, conflictsWithMandatoryRight := .no,
  ordinaryContractualEnd := .pendingThrough 400 .yes, estateThirtyYears := ⟨some 100, some 200, .yes⟩,
  endBySpecialEvent := .ordinary, possibleEarlierDeath := closed [] }
private def restrained (id description : String) (r : Restraint.Term) (t : Tick := 160) (i : Evidence := .no) : Demand := {
  ordinaryDemand id description t with restrictions := closed [r], importantGround := i }
private def ordinaryTestament := restrained "E2044-valid-ordinary-testamentary-restraint"
  "Der Erblasser hat die ganze Auseinandersetzung ausgeschlossen. Die Dreißigjahresfrist läuft, ein wichtiger Grund fehlt." term
private def ordinaryExpired := restrained "E2044-ordinary-restraint-at-first-mark-after-thirty-years"
  "Der gesetzlich errechnete erste Zeitpunkt nach Ende der Dreißigjahresgrenze ist t=200. Die Verfügung enthält kein besonderes Endereignis." term 200
private def personalEnd : Restraint.Term := { term with
  endBySpecialEvent := .person "Bela" .yes .yes (.ended (.at 260) .yes) }
private def naturalPerson := restrained "E2044-natural-coheir-event-survives-thirty-years"
  "Die an ein bestimmtes Ereignis in Belas Person geknüpfte Bindung gilt nach t=200 fort. Der Erbfall und die natürliche Person sind belegt." personalEnd 231
private def laterEvent := restrained "E2044-natural-coheir-event-ended"
  "Das ausdrücklich festgelegte Ereignis in Person eines Miterben tritt bei t=260 ein." personalEnd 260
private def legalPerson := restrained "E2044-legal-person-event-does-not-extend-statutory-limit"
  "Die geprüfte Ereignisanordnung betrifft die juristische Person Bela. Der Dreißigjahreszeitraum ist beendet, das Ereignis noch ausstehend."
  ({ term with endBySpecialEvent := .person "Bela" .no .yes (.pendingThrough 310 .yes) }) 231
private def remainder := restrained "E2044-ordered-remainder-succession-extends-restraint"
  "Der Erblasser bestimmt wirksam den Eintritt der angeordneten Nacherbfolge als Ende der Bindung. Dieser steht nach dem gewöhnlichen Fristende aus."
  ({ term with endBySpecialEvent := .succession "Nacherbfolge P" .yes (.pendingThrough 280 .yes) }) 231
private def legacy := restrained "E2044-testamentary-legacy-onset-ends-restraint"
  "Das ausdrücklich als Endereignis gewählte Vermächtnis fällt bei t=235 an. Die testamentarische Bindung ist dann beendet."
  ({ term with endBySpecialEvent := .legacy "Vermächtnis V" .yes (.ended (.at 235) .yes) }) 235
private def voidBinding := restrained "E2044-contrary-binding-invalid-in-selected-scope"
  "Die belegte Teilungsbindung schließt die Teilung auch für einen wichtigen Grund zwingend aus. Im geprüften Umfang verstößt sie gegen § 749 Abs. 3."
  ({ term with conflictsWithMandatoryRight := .yes })
private def noticeTerm : Restraint.Term := { term with mode := .noticeRequired, noEffectiveNotice := .yes }
private def importantGround := restrained "E2044-important-ground-overrides-unexpired-notice-period"
  "Für die Teilung ist eine Kündigungsfrist vorgeschrieben und noch keine wirksame Kündigung festgestellt. Ein wichtiger Grund ist positiv belegt."
  noticeTerm 160 .yes
private def unrelatedItem : Demand := {
  restrained "E2044-restraint-on-different-estate-item"
    "Nur das Feld ist von einer wirksamen Bindung umfasst. Die isolierte Auseinandersetzung über das Wohnhaus ist rechtlich zulässig."
    ({ term with scope := .asset "Feld" }) with
  matter := { (matter "E2044-restraint-on-different-estate-item"
    "Der ausgewählte Teilungsumfang Wohnhaus ist vom nur für das Feld geltenden Ausschluss nicht erfasst.") with scope := .asset "Wohnhaus" } }
private def participantDied := restrained "E2044-participant-death-ends-limited-agreement-in-doubt"
  "Der für eine bestimmte Zeit vereinbarte Ausschluss ist im geprüften Zweifelsfall mit dem Tod der damaligen Teilnehmerin Dora erloschen."
  ({ term with
    origin := .agreement, mode := .fixedExclusion, possibleEarlierDeath := closed [⟨"Dora", .at 140, .yes, .no⟩] })

private def successor : Restraint.SpecialSuccession := {
  term, successor := "Nino", followedShare := "Anteil B", successionAt := .at 145,
  sameShareAndGenuineSpecialSuccession := .yes, realtyRuleApplies := .yes,
  registryEntry := .at 133, registeredAsBurdenOfThisShare := .yes }
private def earlyEntry := (matter "E2044-registered-restriction-binds-special-successor"
  "Die rechtsgeprüfte Belastung genau des erworbenen Anteils steht seit t=133 im Grundbuch. Sondernachfolge bei t=145.").toCase
    [successor.finding (matter "E2044-registered-restriction-binds-special-successor" "Rechtlich einschlägige Grundbucheintragung!")] []
private def laterRegistry := (matter "E2044-late-registration-does-not-prove-initial-binding"
  "Erwerb des Anteils t=145 und identische Grundbucheintragung erst t=150. Zu prüfen ist die Wirkung beim Erwerb.").toCase
    [({ successor with registryEntry := .at 150 } : Restraint.SpecialSuccession).finding
      (matter "E2044-late-registration-does-not-prove-initial-binding" "Eintragung später")] []
private def garnishment : Restraint.Attachment := ⟨term, "G", "Bela", .at 145, .yes, .yes⟩
private def enforceableTitle := (matter "E2044-creditor-with-final-enforceable-garnishment"
  "G erwirkt die Pfändung von Belas Anteil. Der Titel ist für den geprüften Ausnahmepfad nicht nur vorläufig vollstreckbar.").toCase
    [garnishment.finding (matter "E2044-creditor-with-final-enforceable-garnishment" "Geprüfter Titel")] []
private def provisionalTitle := (matter "E2044-provisional-title-does-not-justify-creditor-bypass"
  "G hat eine Pfändung auf Grundlage eines nur vorläufig vollstreckbaren Titels erwirkt.").toCase
    [({ garnishment with notMerelyProvisionallyEnforceable := .no } : Restraint.Attachment).finding
      (matter "E2044-provisional-title-does-not-justify-creditor-bypass" "Vorläufiger Titel")] []

private def motion : CreditorDelay.Motion := {
  id := "Antrag A", estate := "Nachlass P", scope := .entireEstate, requestingCoheir := "Bela",
  request := .at 140, requestAsAuthorizedCoheir := .yes, track := .judicial (.ended (.at 174) .yes),
  initiation := .at 145, rightProceedingOrCall := .yes, promptlyAfterRequest := .yes }
private def withMotion (id description : String) (p : CreditorDelay.Motion) (t : Tick := 160) : Demand := {
  ordinaryDemand id description t with creditorPostponements := closed [p] }
private def promptMotion := withMotion "E2045-request-followed-by-prompt-judicial-initiation"
  "Bela verlangt bei t=140 Aufschub. Der zugehörige Antrag bei t=145 ist als unverzüglich qualifiziert. Das Verfahren ist noch nicht beendet." motion
private def lateMotion := withMotion "E2045-tardy-initiation-does-not-defer"
  "Der erst folgende Antrag ist ausdrücklich nicht unverzüglich gestellt. Andere Hindernisse liegen nach abgeschlossener Prüfung nicht vor."
  { motion with promptlyAfterRequest := .no }
private def awaitingMotion := withMotion "E2045-still-possible-prompt-initiation-open"
  "Das Verlangen ist gestellt; die rechtzeitige Nachholung der Einleitung ist noch nicht geklärt."
  { motion with
    initiation := .absent, promptlyAfterRequest := .unknown,
    track := .judicial (.pendingThrough 160 .yes) }
private def finishedMotion := withMotion "E2045-judicial-completion-removes-postponement"
  "Die wirksam und unverzüglich eingeleitete gerichtliche Aufgebotssache ist bei t=174 beendet." motion 174
private def publicMotion : CreditorDelay.Motion := { motion with
  initiation := .at 124, track := .publicCall ⟨.at 132, .at 135, .yes, ⟨some 135, some 190, .yes⟩⟩ }
private def inPublicTime := withMotion "E2045-public-call-window-from-last-publication"
  "Beide vorgeschriebenen Veröffentlichungen sind vorhanden. Die letzte erfolgte bei t=135. Die gesetzliche Anmeldefrist endet zum rechtlich vorgegebenen Zeitpunkt." publicMotion
private def afterPublicTime := withMotion "E2045-public-call-registration-period-elapsed"
  "Bei t=190 ist die anhand der letzten Einrückung rechtsgeprüfte Sechsmonatsgrenze überschritten." publicMotion 190
private def publicationBeforeIssuance := withMotion "E2045-first-publication-precedes-issuance"
  "Veröffentlichung im Bundesanzeiger t=145, Erlass der zugeordneten Aufforderung erst bei t=148, zweite Einrückung t=150."
  { publicMotion with
    initiation := .at 148,
    track := .publicCall ⟨.at 145, .at 150, .yes, ⟨some 150, some 200, .yes⟩⟩ }
private def independentPostponement : Demand := { importantGround with
  matter := matter "E2045-statutory-postponement-survives-important-ground-for-restraint"
    "Ein wichtiger Grund beseitigt die Kündigungsfrist der testamentarischen Bindung. Eine selbständige §-2045-Sperre besteht aus offenem Aufgebot.",
  creditorPostponements := closed [motion] }

private def methods (id description : String) (k : PartitionMethods.ObjectKind) : PartitionMethods.MethodFacts := {
  matter := matter id description, object := "Gemeinschaftsgegenstand", kind := k,
  belongsToSelectedPartition := .yes, sameKindPartsWithoutLostValueAndInQuotas := .no,
  equalPartsInSelectedGroup := .no, thirdPartyDispositionForbidden := .no, claimCanBeCollected := .no }
private def inKind : PartitionMethods.MethodFacts := {
  methods "E2042-division-in-kind-and-allocation-by-lot"
    "Die Teile sind gleichartig, wertwahrend und den Anteilen entsprechend. Mehrere gleichwertige Stücke sollen durch Los zugeordnet werden." .movable with
  sameKindPartsWithoutLostValueAndInQuotas := .yes, equalPartsInSelectedGroup := .yes }
private def auction := methods "E2042-indivisible-realty-auction"
  "Das nicht wertwahrend teilbare Grundstück darf an Dritte veräußert werden." .property
private def insideAuction : PartitionMethods.MethodFacts := { methods "E2042-sale-to-outsiders-prohibited"
    "Die Sache lässt sich nicht in Natur teilen. Der Verkauf an Dritte ist unstatthaft." .movable with
  thirdPartyDispositionForbidden := .yes }
private def canCollect : PartitionMethods.MethodFacts := { methods "E2042-collectible-estate-claim-not-an-auction-object"
    "Eine gemeinschaftliche Forderung kann eingezogen werden." .receivable with claimCanBeCollected := .yes }
private def cannotCollect := methods "E2042-uncollectible-estate-claim-may-be-realized"
  "Eine gemeinschaftliche Forderung kann noch nicht eingezogen werden. Teilung in Natur ist ausgeschlossen." .receivable
private def repeatSale : PartitionMethods.MethodFacts := {
  methods "E2042-failed-repeat-sale-at-requesters-cost"
    "Erster Verkaufsversuch t=130, Verlangen der Wiederholung t=136, erfolgloser weiterer Versuch t=144." .movable with
  firstSale := some ⟨"Gemeinschaftsgegenstand", .at 130, .yes, .failed⟩,
  repetition := some ⟨"Anna", .at 136, ⟨"Gemeinschaftsgegenstand", .at 144, .yes, .failed⟩, .yes⟩ }
private def jointObligation : PartitionMethods.PartitionDebt := {
  matter := matter "E2042-participants-joint-debt-cured-from-pool"
    "Die Beteiligten haben gemeinsam eine Nachlassreparatur finanziert. Geprüft sind Gesamtschuld, anteilige Verpflichtung und Bindung des Sondernachfolgers Nino.",
  debt := "Fremdfinanzierung der Reparatur", verifiedConnection := .yes, basis := .participantsJointly .yes .yes,
  specialSuccessor := some "Nino", sameBurdenAndOpposableToSuccessor := .yes,
  saleRequiredForPayment := .yes }
private def internalObligation : PartitionMethods.PartitionDebt := {
  matter := matter "E2042-community-obligation-charged-to-one-participant-share"
    "Annas verifizierte Forderung aus der Gemeinschaft gegen Bela entstand bei t=130. § 756 wird einschließlich Sondernachfolge geprüft.",
  debt := "Forderung aus der Gemeinschaft", verifiedConnection := .yes, basis := .againstParticipant "Anna" "Bela" (.at 130) .yes,
  specialSuccessor := some "Nino", sameBurdenAndOpposableToSuccessor := .yes, saleRequiredForPayment := .no }
private def warranted : PartitionMethods.AllocatedItem := {
  matter := matter "E2042-defective-allocated-item-sale-like-warranty"
    "Anna wurde der gemeinschaftliche Gegenstand bei der Teilung zugeteilt. Der Rechtsmangel und Belas Gewährleistungsquote sind belegt.",
  object := "Zugewiesener Gegenstand", allocatedTo := "Anna", liableParty := "Bela", allocated := .at 154,
  validPartitionAllocation := .yes, liablePartyWasOtherParticipant := .yes, proportion := some ⟨1, 3⟩,
  proportionVerified := .yes, defect := .defectiveTitle }

private def estateDebt : Debt := ⟨"Forderung Q", "Nachlass P", "Anna", "Gläubiger G", .decedent, .yes⟩
private def settlement (id description : String) : Settlement.Facts := {
  matter := matter id description, debt := estateDebt, internalBurden := .estatePool, internalBurdenCertified := .yes,
  matured := .yes, disputedOnMerits := .no, realizingAssetsNecessary := .yes }
private def currentDebt := settlement "E2046-pay-mature-common-estate-debt-first"
  "Die gemeinsame Schuld ist fällig, besteht sicher und kann nur durch erforderliche Verwertung berichtigt werden."
private def unmatured : Settlement.Facts := { settlement "E2046-reserve-for-valid-unmatured-debt"
    "Die gemeinsame Schuld ist positiv belegt und noch nicht fällig. Die notwendige Rückstellung beträgt 32." with
  matured := .no, necessaryReserve := some 32, reserveMeasuredForThisDebt := .yes }
private def contested : Settlement.Facts := { settlement "E2046-disputed-debt-reserve-without-conceded-liability"
    "Die Nachlassforderung ist in der Teilung streitig. Ihr materieller Bestand und der Rückstellungsbetrag stehen noch nicht fest." with
  debt := { estateDebt with established := .unknown }, disputedOnMerits := .yes }
private def subGroupDebt : Settlement.Facts := { settlement "E2046-internal-debt-only-from-burdened-shares"
    "Die rechtlich feststehende Nachlassschuld ist im Innenverhältnis nur von Anna und Bela zu tragen." with
  internalBurden := .allottedOnly ["Anna", "Bela"] }
private def clearLedger : Settlement.Ledger := {
  matter := matter "E2047-net-residue-allocated-by-ratios"
    "Die vergleichbare Ausgangsbewertung beträgt 120. Feststehende Berichtigung und Rückstellung von 18 und 12 sind erfasst. Anna hat Quote 1/2.",
  grossBeforeBookings := some 120, allCommonDebtsAddressed := .yes, valuationsComparableAndNoDoubleAccounting := .yes,
  entries := [⟨"Gezahlte Schuld", 18, .yes⟩, ⟨"Rückgestellte Schuld", 12, .yes⟩] }
private def incompleteLedger : Settlement.Ledger := { clearLedger with
  matter := matter "E2047-net-residue-open-under-unverified-debt-coverage"
    "Bruttowert und einzelne Buchungen sind bekannt. Weitere Schuldpositionen können noch bestehen.",
  allCommonDebtsAddressed := .unknown }
private def documents (id description : String) (content : Settlement.WritingContent) : Settlement.Writing :=
  ⟨matter id description, "Urkunde Z", content, .yes⟩
private def familyWriting := documents "E2047-family-document-remains-in-common"
  "Das ausgewählte Schriftstück betrifft die Familienverhältnisse des Erblassers." .theirFamily
private def outsideWriting := documents "E2047-writing-unrelated-to-statutory-subject"
  "Das ausgewählte Schriftstück betrifft keinen der gesetzlich genannten Gründe. Die Zuordnung zu § 2047 Abs. 2 wird geprüft." .other

private def directions (id description : String) (unfairness : Evidence) (ruling : Observed) : Instructions.Facts := {
  matter := matter id description, instrument := "Testament P", instructionsInEffectiveLastWill := .yes, appliesToThisDivision := .yes,
  third := some ⟨"Dritte Person X", "Dritte Person X", .at 130, .yes, .yes, .yes, unfairness, ruling, .yes⟩ }
private def fair := directions "E2048-third-persons-determination-binds"
  "Der bezeichnete Dritte hat eine für diese Teilung maßgebliche Bestimmung getroffen. Offensichtliche Unbilligkeit ist ausdrücklich verneint." .no .absent
private def unfair := directions "E2048-manifest-unfairness-requires-substitute-judgment"
  "Die Bestimmung des bezeichneten Dritten ist offensichtlich unbillig. Das zugehörige Urteil folgt später wirksam." .yes (.at 150)
private def fairnessOpen := directions "E2048-fairness-of-third-persons-determination-open"
  "Der Dritte hat tatsächlich entschieden. Die Beurteilung einer möglichen offenbaren Unbilligkeit ist offen." .unknown .absent
private def farm (id description : String) (i : Instructions.FarmIntent) : Instructions.FarmTakeover := {
  matter := matter id description, farm := "Landgut L", beneficiary := "Bela", belongsToEstateAsLandgut := .yes,
  rightToTakeOverGrantedByTestator := .yes, intent := i, sustainableNetUnderPriorUse := some 16,
  orderlyOperationAndSustainableNetVerified := .yes, appraisedEarningsValue := some 208, appraisalBasedOnQualifiedSustainableNet := .yes }
private def farmInDoubt := farm "E2049-qualified-valuation-doubt-leads-to-earnings"
  "Bela darf das verifizierte Landgut übernehmen. Ein rechtlich festgestellter Zweifel am Wertansatz ist geblieben. Reinertrag und Gutachten sind belegt." .genuineDoubt
private def alternativeValuation := farm "E2049-contrary-testamentary-valuation-is-determined"
  "Der Testamentsinhalt ordnet für die Übernahme eindeutig einen anderen Wertansatz an." .differentValuationDecisive
private def uncertainValuation := farm "E2049-incomplete-testament-review-is-not-the-statutory-doubt"
  "Die Auslegung des Testaments steht noch aus. Ob ein verbleibender Zweifel im Sinn des § 2049 vorliegt, ist offen." .unknown
private def anotherObject : Instructions.FarmTakeover := {
  farmInDoubt with
  matter := { (matter "E2049-selected-partition-does-not-include-qualified-landgut"
    "Die geprüfte isolierte Teilung betrifft nur die Wohnung W. Das gesonderte Landgut L des Nachlasses hätte einen eigenen Übernahme- und Bewertungsfall.") with
    scope := .asset "Wohnung W" } }

private def gift (id description : String) (kind : Advancement.Kind) : Advancement.Facts := {
  matter := matter id description, gift := "Zuwendung Z", grantor := "Erblasser P", recipient := "Bela",
  actuallyGranted := .at 49, legallyQualifiedKind := kind, recipientStatutoryDescendantHeir := .yes,
  applicantStatutoryDescendantHeir := .yes, exactTransferAndBasic2050Scope := .yes,
  directionHistory := closed [], totalAmount := some 73, appropriateMeasure := some 29,
  comparativeInputsReliablyEstablished := .yes }
private def advance := gift "E2050-standard-advancement-between-statutory-descendants"
  "Bela erhielt bei t=49 rechtlich bestätigte Ausstattung aus dem Vermögen des Erblassers. Beide Beteiligten sind gesetzliche Abkömmlingserben." .advancement
private def exemptAdvance : Advancement.Facts := { gift "E2050-advancement-excluded-by-contemporaneous-direction"
    "Die bei der Ausstattung wirksam getroffene Anordnung schließt die Ausgleichung ausdrücklich aus." .advancement with
  directionHistory := closed [⟨.excludeEqualization, .at 49, .yes⟩] }
private def income := gift "E2050-income-subsidy-excess-only"
  "Der als Einkünfte gedachte Zuschuss beträgt 73. Das den Vermögensverhältnissen angemessene Maß beträgt rechtlich geprüft 29." .subsidyForIncome
private def vocationalNoExcess : Advancement.Facts := { gift "E2050-vocational-cost-at-appropriate-level"
    "Die Ausgaben für Vorbildung liegen nach positiv geprüften Beträgen genau auf dem angemessenen Maß." .preparationForVocation with
  totalAmount := some 29 }
private def openExcess : Advancement.Facts := { gift "E2050-open-measure-leaves-comparison-open"
    "Vorbildungsaufwand und Betrag stehen fest, die rechtliche Einordnung des angemessenen Maßes steht aus." .preparationForVocation with
  comparativeInputsReliablyEstablished := .unknown }
private def timelyOrder : Advancement.Facts := { gift "E2050-other-gift-with-contemporaneous-order"
    "Eine andere lebzeitige Zuwendung wurde mit einer verbindlichen Ausgleichungsanordnung überlassen." .otherGift with
  directionHistory := closed [⟨.requireEqualization, .at 49, .yes⟩] }
private def lateOrder : Advancement.Facts := { gift "E2050-other-gift-with-only-later-order"
    "Die vollständige Akte belegt nur eine erst später ausgesprochene Ausgleichungsanordnung für diese sonstige Zuwendung." .otherGift with
  directionHistory := closed [⟨.requireEqualization, .at 52, .yes⟩] }
private def conflictingOrder : Advancement.Facts := { gift "E2050-contradictory-contemporaneous-orders"
    "Die qualitative Einordnung als Ausstattung steht fest. Für dieselbe Zuwendung sind entgegengesetzte Anordnungen belegt." .advancement with
  directionHistory := closed [⟨.requireEqualization, .at 49, .yes⟩, ⟨.excludeEqualization, .at 49, .yes⟩] }
private def beneficiaryNotStatutory : Advancement.Facts := { gift "E2050-applicant-outside-statutory-descendant-scope"
    "Anna ist zwar Miterbin, im Sachverhalt aber keine gesetzliche Abkömmlingserbin." .advancement with
  applicantStatutoryDescendantHeir := .no }

def cases : List PackageCase :=
  [eligibleDemand, incompleteDemand, pregnancy, resolvedShares, adoption, annulment, foundation,
    ordinaryTestament, ordinaryExpired, naturalPerson, laterEvent, legalPerson, remainder, legacy,
    voidBinding, importantGround, unrelatedItem, participantDied, promptMotion, lateMotion, awaitingMotion,
    finishedMotion, inPublicTime, afterPublicTime, publicationBeforeIssuance, independentPostponement].map Demand.toCase ++
  [earlyEntry, laterRegistry, enforceableTitle, provisionalTitle] ++
  [inKind, auction, insideAuction, canCollect, cannotCollect, repeatSale].map PartitionMethods.MethodFacts.toCase ++
  [jointObligation, internalObligation].map (fun f => f.matter.toCase f.findings []) ++
  [warranted.matter.toCase [warranted.finding] ["Die Haftung wie ein Verkäufer stellt keinen einzelnen kaufrechtlichen Rechtsbehelf fest."]] ++
  [currentDebt, unmatured, contested, subGroupDebt].map (fun f => f.matter.toCase f.findings []) ++
  [clearLedger, incompleteLedger].map (fun f => f.matter.toCase [f.finding] []) ++
  [familyWriting, outsideWriting].map (fun f => f.matter.toCase [f.finding] []) ++
  [fair, unfair, fairnessOpen].map (fun f => f.matter.toCase f.findings []) ++
  [farmInDoubt, alternativeValuation, uncertainValuation, anotherObject].map (fun f => f.matter.toCase f.findings []) ++
  [advance, exemptAdvance, income, vocationalNoExcess, openExcess, timelyOrder, lateOrder, conflictingOrder,
    beneficiaryNotStatutory].map Advancement.Facts.toCase

end Examples

private def supports (rules : List (Branch String)) (id : String) : Bool :=
  rules.any (fun b => b.id == id && b.guard.established)
private def refutes (rules : List (Branch String)) (id : String) : Bool :=
  rules.any (fun b => b.id == id && b.guard.established false)
private def openBy (rules : List (Branch String)) (id : String) : Bool :=
  rules.any (fun b => b.id == id && !b.guard.established && !b.guard.established false)

open Examples in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem partitionDemandAndPendingSharesChecked :
    supports eligibleDemand.findings "coheir-can-demand-partition" = true ∧
    openBy incompleteDemand.findings "coheir-can-demand-partition" = true ∧
    refutes pregnancy.findings "coheir-can-demand-partition" = true ∧
    supports pregnancy.findings "partition-demand-not-subject-to-limitation" = true ∧
    supports resolvedShares.findings "coheir-can-demand-partition" = true ∧
    supports adoption.findings "partition-suspended-until-shares-known" = true ∧
    supports annulment.findings "partition-suspended-until-shares-known" = true ∧
    supports foundation.findings "partition-suspended-until-shares-known" = true := by decide

open Examples in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem testamentaryRestraintAndOverrideChecked :
    refutes ordinaryTestament.findings "coheir-can-demand-partition" = true ∧
    supports ordinaryExpired.findings "coheir-can-demand-partition" = true ∧
    supports naturalPerson.findings "testamentary-restriction-still-within-legal-duration" = true ∧
    supports laterEvent.findings "coheir-can-demand-partition" = true ∧
    supports legalPerson.findings "testamentary-restriction-ended-under-legal-duration-rule" = true ∧
    refutes remainder.findings "coheir-can-demand-partition" = true ∧
    supports legacy.findings "coheir-can-demand-partition" = true ∧
    supports voidBinding.findings "mandatory-partition-right-invalidates-contrary-restriction" = true ∧
    supports importantGround.findings "important-ground-overcomes-selected-restriction" = true ∧
    supports importantGround.findings "coheir-can-demand-partition" = true ∧
    supports unrelatedItem.findings "coheir-can-demand-partition" = true ∧
    supports participantDied.findings "fixed-partition-restriction-ended-at-participant-death" = true ∧
    supports earlyEntry.findings "partition-restriction-binds-special-successor" = true ∧
    refutes laterRegistry.findings "partition-restriction-binds-special-successor" = true ∧
    supports enforceableTitle.findings "creditor-may-demand-partition-despite-selected-restriction" = true ∧
    refutes provisionalTitle.findings "creditor-may-demand-partition-despite-selected-restriction" = true := by decide

open Examples in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem creditorPostponementsChecked :
    supports promptMotion.findings "partition-delayed-for-creditor-procedure" = true ∧
    supports lateMotion.findings "coheir-can-demand-partition" = true ∧
    openBy awaitingMotion.findings "coheir-can-demand-partition" = true ∧
    supports finishedMotion.findings "coheir-can-demand-partition" = true ∧
    supports inPublicTime.findings "partition-delayed-for-creditor-procedure" = true ∧
    supports afterPublicTime.findings "coheir-can-demand-partition" = true ∧
    refutes publicationBeforeIssuance.findings "partition-delayed-for-creditor-procedure" = true ∧
    supports independentPostponement.findings "important-ground-overcomes-selected-restriction" = true ∧
    refutes independentPostponement.findings "coheir-can-demand-partition" = true := by decide

open Examples in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem partitionMethodsChecked :
    supports inKind.findings "equal-portions-assigned-by-lot" = true ∧
    refutes inKind.findings "partition-realized-through-sale" = true ∧
    supports auction.findings "partition-sale-by-land-auction" = true ∧
    supports insideAuction.findings "partition-auction-among-participants-only" = true ∧
    refutes insideAuction.findings "partition-sale-by-pledge-sale-procedure" = true ∧
    supports canCollect.findings "coheir-may-demand-common-collection" = true ∧
    refutes canCollect.findings "partition-realized-through-sale" = true ∧
    supports cannotCollect.findings "partition-sale-by-pledge-sale-procedure" = true ∧
    supports repeatSale.findings "coheir-bears-expense-of-unsuccessful-repeated-sale" = true ∧
    supports jointObligation.findings "joint-obligation-paid-from-common-property" = true ∧
    supports jointObligation.findings "partition-debt-enforceable-against-special-successor" = true ∧
    supports jointObligation.findings "sale-required-for-corresponding-partition-debt" = true ∧
    supports internalObligation.findings "partition-debtor-portion-pays-internal-claim" = true ∧
    supports internalObligation.findings "partition-debt-enforceable-against-special-successor" = true ∧
    warranted.finding.supported = true := by decide

open Examples in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1650000 in
theorem debtAndSurplusChecked :
    supports currentDebt.findings "pay-common-estate-debt-before-partition" = true ∧
    supports currentDebt.findings "turn-estate-assets-into-money-as-needed-to-pay" = true ∧
    supports unmatured.findings "specific-reservation-amount-identified" = true ∧
    supports contested.findings "reserve-needed-for-unmatured-or-disputed-estate-debt" = true ∧
    openBy contested.findings "specific-reservation-amount-identified" = true ∧
    refutes contested.findings "pay-common-estate-debt-before-partition" = true ∧
    supports subGroupDebt.findings "burdened-coheirs-may-demand-payment-only-from-their-allocations" = true ∧
    refutes subGroupDebt.findings "pay-common-estate-debt-before-partition" = true ∧
    clearLedger.distribution = some ⟨90, 2⟩ ∧ incompleteLedger.distribution = none ∧
    familyWriting.finding.supported = true ∧ outsideWriting.finding.guard.established false = true := by decide

open Examples in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem divisionInstructionsAndFarmValuationChecked :
    supports fair.findings "third-party-partition-ruling-binds-coheirs" = true ∧
    refutes unfair.findings "third-party-partition-ruling-binds-coheirs" = true ∧
    supports unfair.findings "court-judgment-determines-same-division" = true ∧
    openBy fairnessOpen.findings "third-party-partition-ruling-binds-coheirs" = true ∧
    supports farmInDoubt.findings "farm-earnings-value-supported-by-verified-appraisal" = true ∧
    refutes alternativeValuation.findings "farm-takeover-presumed-at-earnings-value" = true ∧
    refutes anotherObject.findings "farm-takeover-presumed-at-earnings-value" = true ∧
    openBy uncertainValuation.findings "farm-takeover-presumed-at-earnings-value" = true := by decide

open Examples in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem lifetimeAdvancementsChecked :
    supports advance.findings "advancement-subject-to-equalization" = true ∧
    refutes exemptAdvance.findings "advancement-subject-to-equalization" = true ∧
    supports exemptAdvance.findings "protected-advancement-excluded-by-contemporaneous-direction" = true ∧
    income.excess = some 44 ∧
    supports income.findings "income-or-vocation-benefit-excess-subject-to-equalization" = true ∧
    refutes vocationalNoExcess.findings "income-or-vocation-benefit-excess-subject-to-equalization" = true ∧
    openBy openExcess.findings "income-or-vocation-benefit-excess-subject-to-equalization" = true ∧
    supports timelyOrder.findings "other-inter-vivos-gift-equalized-if-ordered-at-grant" = true ∧
    refutes lateOrder.findings "other-inter-vivos-gift-equalized-if-ordered-at-grant" = true ∧
    openBy conflictingOrder.findings "advancement-subject-to-equalization" = true ∧
    refutes beneficiaryNotStatutory.findings "advancement-subject-to-equalization" = true := by decide

def package : Package :=
  ⟨"estate-partition", "BGB §§ 2042–2050 – Auseinandersetzung und Grund der Ausgleichung", Examples.cases⟩

end GermanLegalLean.BGB.EstatePartition
