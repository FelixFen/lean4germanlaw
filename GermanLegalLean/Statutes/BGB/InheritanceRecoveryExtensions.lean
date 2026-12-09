import GermanLegalLean.Statutes.BGB.InheritanceRecovery

namespace GermanLegalLean.BGB.InheritanceRecoveryExtensions

open InheritanceAcceptance (Observed)
open EstateInterimAdministration (Estate)
open EstateLiabilities (Party)
open EstateInventory (Clock)
open InheritanceRecovery (Recovery PossessionOrigin Asset)

private def householdInformationId := "bgb.2028.1.1.household-members-information-on-demand"
private def householdOathId := "bgb.2028.2.1.affidavit-on-reason-to-doubt-diligence"
private def householdReferencesId := "bgb.2028.3.1.applicable-oath-limits-change-and-costs"
private def individualLiabilityId := "bgb.2029.1.inheritance-recovery-rules-for-individual-object-claims-reference"
private def contractualAcquirerId := "bgb.2030.1.contractual-acquirer-equated-to-estate-possessor"
private def declaredDeadId := "bgb.2031.1.1.recovery-after-surviving-assumed-death"
private def minimumYearId := "bgb.2031.1.2.minimum-year-from-actual-knowledge"
private def wrongfulAssumptionId := "bgb.2031.2.1.corresponding-recovery-after-wrongful-assumption"
private def trivialId := "bgb.259.3.1.household-oath-triviality-reference"
private def adjustmentId := "bgb.261.1.1.household-oath-adjustment-reference"
private def costsId := "bgb.261.2.1.household-oath-costs-reference"

private def branch (id subject outcome : String) (sources : List String) (guard : Guard)
    (time : Option Tick := none) : Branch String := ⟨id, sources, subject, outcome, guard, time⟩

private def packageCase (id description : String) (asOf : Tick) (findings : List (Branch String))
    (issues : List String) : PackageCase :=
  let premises := (findings.flatMap (·.guard.premises)).eraseDups
  let issues := issues ++ if premises.any (·.evidence == .disputed) then ["Mindestens eine Fallprämisse ist widersprüchlich."] else []
  ⟨id, description, findings, some asOf, premises, issues⟩

private def ordering (label : String) (a b : Option Tick) (exclusive : Bool) (refs : List String) : Guard :=
  match a, b with
  | some a, some b => if exclusive && a == b then .fact (label ++ ": Reihenfolge bei gleicher Zeitmarke offen") .unknown refs
    else .check s!"{label}, t={a} {if exclusive then "<" else "≤"} t={b}" (if exclusive then a < b else a ≤ b)
  | _, _ => .fact (label ++ ": Zeitpunkte belegt") .unknown refs

private def openEvidence (label : String) (e : Evidence) (refs : List String) : Guard :=
  .fact label (if e == .disputed then .disputed else .unknown) refs

namespace Household

structure Communication where
  sender : String
  recipient : String
  estate : String
  event : Observed := {}
  legallyIssuedInThisScope : Evidence := .unknown
  deriving Repr

def Communication.valid (a : Communication) (m : Estate) (sender recipient : String) (t : Tick)
    (label : String) (refs : List String) : Guard := .all [
  .check "Bezeichneter Vorgang betrifft den richtigen Nachlass, Absender und Empfänger"
    (a.estate == m.estate && a.sender == sender && a.recipient == recipient),
  m.observe a.event label t refs,
  .fact "Vorgang erfolgte im rechtlich bestimmten Umfang" a.legallyIssuedInThisScope refs]

structure Answer where
  communication : Communication
  addressesOwnEstateBusiness : Evidence := .unknown
  addressesKnownWhereabouts : Evidence := .unknown
  deriving Repr

structure DiligenceConcern where
  specificGround : String
  groundsForDoubt : Evidence := .unknown
  deriving Repr

structure OathDemand where
  communication : Communication
  concern : DiligenceConcern
  minorImportance : Evidence := .unknown
  deriving Repr

structure Adjustment where
  pronounced : Observed := {}
  competentCourt : Evidence := .unknown
  adaptedForThisOathAndCircumstances : Evidence := .unknown
  deriving Repr

inductive Wording where
  | standard (matchesRequiredContent : Evidence)
  | adjusted (sameOrderedWording : Evidence)
  | unresolved
  deriving Repr

structure Affidavit where
  declaredBy : String
  estate : String
  taken : Observed := {}
  onRecordUnderOath : Evidence := .unknown
  wording : Wording := .unresolved
  costsOfTaking : Option Nat := none
  costsOtherwiseQualified : Evidence := .unknown
  deriving Repr

structure Facts where
  context : Estate
  heir : Party
  householdMember : String
  domesticCommunityAtDeath : Evidence := .unknown
  informationDemand : Communication
  answer : Option Answer := none
  oathDemand : Option OathDemand := none
  courtAdjustment : Option Adjustment := none
  affidavit : Option Affidavit := none
  deriving Repr

def Facts.household (f : Facts) : Guard := .all [
  f.context.contextAt f.context.asOf, f.heir.qualified f.context [householdInformationId],
  .check "Auskunftspflichtiger Hausgenosse und erfragender Erbe sind identifiziert"
    (!f.householdMember.isEmpty && f.householdMember != f.heir.heir && f.householdMember != f.context.decedent),
  .fact "Hausgenosse lebte gerade beim Erbfall mit dem Erblasser in häuslicher Gemeinschaft"
    f.domesticCommunityAtDeath [householdInformationId]]

def Facts.informationDue (f : Facts) : Guard := .all [f.household,
  f.informationDemand.valid f.context f.heir.heir f.householdMember f.context.asOf
    "Der bezeichnete Erbe hat von diesem Hausgenossen Auskunft verlangt" [householdInformationId]]

def Facts.answerObserved (f : Facts) (answer : Answer) : Guard := .all [f.informationDue,
  answer.communication.valid f.context f.householdMember f.heir.heir f.context.asOf
    "Hausgenosse hat dem Erben die hier geprüfte Auskunft erteilt" [householdInformationId],
  ordering "Antwort folgt auf das Auskunftsverlangen" f.informationDemand.event.time
    answer.communication.event.time true [householdInformationId]]

def Facts.oathConcern (f : Facts) (a : Answer) (d : OathDemand) : Guard :=
  let refs := [householdOathId]
  .all [f.answerObserved a,
    .check "Es ist ein konkreter Grund für Zweifel an der Sorgfalt der Antwort angegeben" !d.concern.specificGround.isEmpty,
    .fact "Der angegebene Grund trägt die Annahme fehlender erforderlicher Sorgfalt gerade für diese Auskunft"
      d.concern.groundsForDoubt refs,
    d.communication.valid f.context f.heir.heir f.householdMember f.context.asOf
      "Der Erbe hat die eidesstattliche Versicherung zu genau dieser Auskunft verlangt" refs,
    ordering "Das Verlangen nach Versicherung folgt auf die erteilte Auskunft"
      a.communication.event.time d.communication.event.time true refs]

def Facts.oathRequired (f : Facts) : Guard :=
  match f.answer, f.oathDemand with
  | some a, some d => .all [f.oathConcern a d,
    .deny (.fact "Angelegenheit ist von geringer Bedeutung" d.minorImportance [householdReferencesId, trivialId])]
  | _, _ => .fact "Erteilte Auskunft und gesondertes Verlangen nach eidesstattlicher Versicherung sind festgestellt"
    .unknown [householdOathId]

def Facts.adjustmentValid (f : Facts) (a : Adjustment) : Guard := .all [
  f.oathRequired,
  f.context.observe a.pronounced "Gericht hat die Änderung der eidesstattlichen Versicherung tatsächlich beschlossen"
    f.context.asOf [adjustmentId],
  .fact "Zuständiges Gericht und Wirksamkeit des Beschlusses festgestellt" a.competentCourt [adjustmentId],
  .fact "Beschluss bezieht sich auf diese Versicherung und ist den Umständen gemäß"
    a.adaptedForThisOathAndCircumstances [adjustmentId],
  ordering "Gerichtliche Anpassung ist nach dem konkreten Verlangen erfolgt"
    (f.oathDemand.bind (·.communication.event.time)) a.pronounced.time false [adjustmentId]]

def Facts.affidavitTaken (f : Facts) (a : Affidavit) : Guard :=
  let refs := [householdOathId, householdReferencesId]
  .all [f.oathRequired,
    .check "Die Versicherung betrifft genau diesen Nachlass und Auskunftspflichtigen"
      (a.declaredBy == f.householdMember && a.estate == f.context.estate),
    f.context.observe a.taken "Versicherung wurde tatsächlich abgenommen" f.context.asOf refs,
    .fact "Erklärung erfolgte zu Protokoll an Eides statt" a.onRecordUnderOath refs,
    ordering "Versicherung folgt auf das maßgebliche Verlangen"
      (f.oathDemand.bind (·.communication.event.time)) a.taken.time true refs,
    match a.wording with
    | .standard v => .all [
      .fact "Angaben sind nach bestem Wissen so vollständig versichert, wie der Verpflichtete dazu imstande ist" v refs,
      match f.courtAdjustment with
      | none => .top
      | some o => .deny (.all [f.adjustmentValid o,
          ordering "Eine bindende geänderte Fassung lag schon vor der Abnahme vor"
            o.pronounced.time a.taken.time false [adjustmentId]])]
    | .adjusted v => .all [
      .fact "Abgenommene Erklärung stimmt mit der maßgeblichen geänderten Fassung überein" v [adjustmentId],
      match f.courtAdjustment with
      | some o => .all [f.adjustmentValid o, ordering "Abnahme folgt auf wirksame Änderung"
          o.pronounced.time a.taken.time false [adjustmentId]]
      | none => .fact "Gerichtliche Änderung dieser Versicherung festgestellt" .unknown [adjustmentId]]
    | .unresolved => .fact "Inhaltliche Fassung der abgenommenen Erklärung festgestellt" .unknown refs]

def Facts.findings (f : Facts) : List (Branch String) :=
  let refs := [householdOathId]
  [branch "household-member-owes-information-on-demand" f.householdMember
    "Der Hausgenosse schuldet dem Erben auf Verlangen Auskunft über seine Nachlassgeschäfte und über den ihm bekannten Verbleib von Erbschaftsgegenständen."
    [householdInformationId] f.informationDue f.informationDemand.event.time,
   branch "household-affidavit-required" f.householdMember
    "Der Hausgenosse schuldet wegen der begründeten Sorgfaltszweifel auf gesondertes Verlangen die eidesstattliche Versicherung über die nach bestem Wissen erreichbare Vollständigkeit."
    refs f.oathRequired (f.oathDemand.bind (·.communication.event.time)),
   branch "court-may-adjust-household-affidavit" f.householdMember
    "Das Gericht kann die geschuldete Versicherung den Umständen entsprechend ändern."
    [householdReferencesId, adjustmentId] f.oathRequired] ++
    (match f.answer with
    | some a => [branch "household-scope-of-information-covered" f.householdMember
        "Der Hausgenosse hat über seine Nachlassgeschäfte und den ihm bekannten Verbleib Auskunft erteilt."
        [householdInformationId] (.all [f.answerObserved a,
          .fact "Antwort umfasst eigene Nachlassgeschäfte im verlangten Umfang" a.addressesOwnEstateBusiness [householdInformationId],
          .fact "Antwort umfasst den dem Auskunftspflichtigen bekannten Verbleib" a.addressesKnownWhereabouts [householdInformationId]])
        a.communication.event.time] ++
      f.oathDemand.elim [] (fun d => [branch "minor-matter-exempts-from-household-affidavit" f.householdMember
        "Für diese Angelegenheit geringer Bedeutung besteht trotz des sonst gegebenen Versicherungstatbestands keine Pflicht zur eidesstattlichen Versicherung."
        [householdReferencesId, trivialId] (.all [f.oathConcern a d,
          .fact "Angelegenheit ist von geringer Bedeutung" d.minorImportance [trivialId]])])
    | none => []) ++
    f.courtAdjustment.elim [] (fun a => [branch "court-adjustment-of-household-affidavit-observed" f.householdMember
      "Das Gericht hat die Versicherung im abgegrenzten Umfang wirksam geändert."
      [householdReferencesId, adjustmentId] (f.adjustmentValid a) a.pronounced.time]) ++
    f.affidavit.elim [] (fun a => [
      branch "household-affidavit-taken" f.householdMember
        "Die eidesstattliche Versicherung zu dieser Auskunft ist in der maßgeblichen Fassung abgenommen."
        [householdOathId, householdReferencesId] (f.affidavitTaken a) a.taken.time,
      branch "requesting-heir-bears-affidavit-taking-costs" f.heir.heir
        "Der Erbe, der die Abgabe verlangt hat, trägt die bestätigten Kosten dieser Abnahme."
        [householdReferencesId, costsId] (.all [f.affidavitTaken a,
          .fact "Geltend gemachte Kosten betreffen die Abnahme gerade der verlangten Versicherung"
            a.costsOtherwiseQualified [costsId],
          match a.costsOfTaking with
          | some n => .check "Es sind konkrete positive Kosten angefallen" (0 < n)
          | none => .fact "Abnahmekosten sind beziffert" .unknown [costsId]]) a.taken.time])

def Facts.toPackageCase (f : Facts) : PackageCase :=
  packageCase f.context.id f.context.description f.context.asOf f.findings
    ["Haushaltsgemeinschaft zur Zeit des Erbfalls, eigene Geschäfte, bekannter Verbleib und der Grund für Sorgfaltszweifel sind gesonderte Rechts- und Tatsachenbefunde. Gerichtliche Änderung und die tatsächliche Abnahme der Versicherung sind getrennte Ereignisse."]

end Household

namespace Individual

inductive Basis where
  | ownership (position : OwnershipClaims.Context) (assessment : OwnershipClaims.Recovery)
  | priorPossession (examinedUnder1007 : Evidence)
  | contractualRestitution (independentlyEstablished : Evidence)
  | restitutionOfIndividualEnrichment (independentlyEstablished : Evidence)
  | wholeInheritanceRecovery
  | unsettled
  deriving Repr

structure Claim where
  id : String
  estate : String
  item : String
  claimant : String
  opponent : String
  basis : Basis
  deriving Repr

def Claim.applies (f : Claim) (r : Recovery) : Guard :=
  let m := r.matter
  let c := m.context
  .all [r.scope c.asOf,
    .check "Einzelanspruch und Erbschaftsanspruch bezeichnen dieselben Parteien, denselben Nachlass und denselben einzelnen Gegenstand"
      (!f.id.isEmpty && f.id != m.recovery && f.estate == c.estate && f.item == r.item.id &&
        f.claimant == m.heir.heir && f.opponent == m.possessor),
    match f.basis with
    | .ownership p judgment => .all [
      .check "Eigentümer-Besitzer-Prüfung betrifft denselben Gegenstand, dieselben Parteien und dieselbe Zeit"
        (p.thing.id == r.item.id && p.owner == f.claimant && p.possessor == f.opponent && p.asOf.tick? == some c.asOf),
      .any (((OwnershipClaims.recoveryRules p judgment).filter fun b =>
        match b.outcome with | .deliveryToOwner | .deliveryToIntermediary _ => true | _ => false).map Branch.guard)]
    | .priorPossession v => .fact "Eigenständiger Anspruch auf diesen Gegenstand aus früherem Besitz nach § 1007 ist geprüft"
        v [individualLiabilityId]
    | .contractualRestitution v => .fact "Eigenständiger vertraglicher Rückgabeanspruch für diesen Gegenstand ist geprüft"
        v [individualLiabilityId]
    | .restitutionOfIndividualEnrichment v => .fact "Eigenständiger Bereicherungsanspruch für diesen Gegenstand ist geprüft"
        v [individualLiabilityId]
    | .wholeInheritanceRecovery => .fact "Geltend gemachter Anspruch ist ein eigenständiger Einzelanspruch"
        .no [individualLiabilityId]
    | .unsettled => .fact "Eigener Anspruch des Erben in Ansehung dieses Gegenstands festgestellt" .unknown [individualLiabilityId]]

structure ExpenseReview where
  review : InheritanceRecovery.Expenses.Review
  procedure : Option InheritanceRecovery.Expenses.Procedure := none
  realization : Option InheritanceRecovery.Expenses.Realization := none
  deriving Repr

structure Facts where
  recovery : Recovery
  claim : Claim
  history : InheritanceRecovery.Heightened.History := {}
  harm : Option InheritanceRecovery.Heightened.Harm := none
  drawn : Option InheritanceRecovery.UseRecord := none
  omitted : Option InheritanceRecovery.Heightened.OmittedUse := none
  expenses : Option ExpenseReview := none
  deriving Repr

def Facts.relatedHistory (f : Facts) : InheritanceRecovery.Heightened.History :=
  { f.history with associatedPendency := some ⟨f.claim.id, f.claim.applies f.recovery⟩ }

def sameRecovery (a b : Recovery) : Bool :=
  let m := a.matter
  let n := b.matter
  m.context.decedent == n.context.decedent && m.context.estate == n.context.estate &&
    m.context.fallAt == n.context.fallAt && m.context.asOf == n.context.asOf &&
    m.possessor == n.possessor && m.heir.heir == n.heir.heir && m.recovery == n.recovery &&
    a.item.id == b.item.id && a.since == b.since && a.entry.obtained.time == b.entry.obtained.time

def Facts.findings (f : Facts) : List (Branch String) :=
  let r := f.recovery
  let scope := f.claim.applies r
  let h := f.relatedHistory
  let route := fun (b : Branch String) => {
    b with
    id := "individual-claim-" ++ b.id
    subject := f.claim.id ++ " · " ++ b.subject
    sources := (individualLiabilityId :: b.sources).eraseDups
    guard := .all [scope, b.guard] }
  [branch "individual-claim-follows-estate-possessor-liability" f.claim.id
    "Auf die Haftung des Erbschaftsbesitzers gegenüber diesem eigenständig begründeten Einzelanspruch findet der Maßstab des Erbschaftsanspruchs Anwendung."
    [individualLiabilityId] scope] ++
    (f.harm.elim [] (·.findings r h) ++ InheritanceRecovery.Heightened.usesFindings r h f.drawn f.omitted).map route ++
    (f.expenses.elim [] fun e =>
      let checked := Guard.check "Verwendungen betreffen denselben Erbschaftsbesitz und betroffenen Einzelgegenstand"
        (sameRecovery r e.review.recovery)
      let review := { e.review with recovery := r, history := h }
      (review.findings ++ e.procedure.elim [] (·.findings review e.realization)).map (fun b =>
        route { b with guard := .all [checked, b.guard] }))

def Facts.toPackageCase (f : Facts) : PackageCase :=
  let c := f.recovery.matter.context
  packageCase c.id c.description c.asOf f.findings
    ["§ 2029 setzt den Einzelanspruch eigenständig voraus. Eigentumsherausgabe wird über §§ 985–986 geprüft. Für die Haftungsfolge werden derselbe Erbschaftsbesitz, derselbe Gegenstand und gegebenenfalls Rechtshängigkeit eben dieses Anspruchs oder des Erbschaftsanspruchs zugeordnet."]

end Individual

namespace ContractualAcquirer

inductive TransferScope where
  | entireInheritance
  | singleAsset
  | unresolved
  deriving Repr

structure Transfer where
  buyer : String
  seller : String
  estate : String
  scope : TransferScope := .unresolved
  contract : Observed := {}
  legallySufficientContract : Evidence := .unknown
  acquired : Observed := {}
  acquisitionResultsFromThisContract : Evidence := .unknown
  deriving Repr

structure RecoveredAsset where
  asset : Asset
  obtainedByBuyerAsPartOfInheritance : Observed := {}
  inclusionAndProvenanceVerified : Evidence := .unknown
  ability : InheritanceRecovery.Ability := .unsettled
  deriving Repr

structure Facts where
  matter : InheritanceRecovery.Matter
  sellerOrigin : PossessionOrigin
  transfer : Transfer
  property : Option RecoveredAsset := none
  deriving Repr

def Facts.equated (f : Facts) : Guard :=
  let m := f.matter
  let c := m.context
  let s := f.transfer
  let refs := [contractualAcquirerId]
  .all [.check "Vertrag wird zwischen dem Erbschaftsbesitzer und einem bezeichneten, vom Erben verschiedenen Erwerber geprüft"
      (!s.buyer.isEmpty && s.buyer != s.seller && s.buyer != m.heir.heir &&
        s.seller == m.possessor && s.estate == c.estate),
    (match s.scope with
     | .entireInheritance => .top
     | .singleAsset => .bottom
     | .unresolved => .fact "Gegenstand des Vertrags war die Erbschaft und kein isolierter Gegenstand" .unknown refs),
    c.observe s.contract "Vertrag mit dem bisherigen Erbschaftsbesitzer ist geschlossen" c.asOf refs,
    .fact "Der Vertrag ist im Recht der Erbschaftsveräußerung formwirksam und im Übrigen einschlägig"
      s.legallySufficientContract refs,
    c.observe s.acquired "Der Käufer hat die Erbschaft vertraglich erworben" c.asOf refs,
    ordering "Vertragsschluss spätestens beim vollzogenen Erwerb" s.contract.time s.acquired.time false refs,
    .fact "Es handelt sich um den tatsächlichen Erwerb durch gerade diesen Vertrag"
      s.acquisitionResultsFromThisContract refs,
    match s.acquired.time with
    | some t => f.sellerOrigin.holder m t
    | none => .fact "Stellung des Veräußerers als Erbschaftsbesitzer beim Vertragserwerb festgestellt" .unknown refs]

def Facts.itemTraced (f : Facts) (p : RecoveredAsset) : Guard :=
  let c := f.matter.context
  let refs := [contractualAcquirerId]
  .all [f.equated, p.asset.checked f.matter refs,
    c.observe p.obtainedByBuyerAsPartOfInheritance
      "Der Erwerber hat diesen Gegenstand als Teil der Erbschaft erlangt" c.asOf refs,
    ordering "Gegenstand wurde frühestens mit dem Erwerb der Erbschaft erlangt"
      f.transfer.acquired.time p.obtainedByBuyerAsPartOfInheritance.time false refs,
    .fact "Der einzelne Gegenstand gehört zum vertraglichen Erwerb und stammt im Rechtssinne aus der geprüften Erbschaft"
      p.inclusionAndProvenanceVerified refs]

def Facts.findings (f : Facts) : List (Branch String) :=
  let refs := [contractualAcquirerId]
  let m := f.matter
  [branch "contractual-acquirer-equated-to-estate-possessor" f.transfer.buyer
    "Der vertragliche Erwerber der Erbschaft steht im Verhältnis zu diesem Erben einem Erbschaftsbesitzer gleich."
    refs f.equated f.transfer.acquired.time] ++
    f.property.elim [] (fun p =>
      let material := f.itemTraced p
      let holder := { m with possessor := f.transfer.buyer }
      [branch "contractual-acquirer-owes-item-in-kind" p.asset.id
        "Gegenüber dem Erben ist die noch mögliche Herausgabe dieses tatsächlich mit der Erbschaft erlangten Gegenstands geschuldet."
        (refs ++ ["bgb.2018.1.recover-what-was-obtained-as-apparent-heir"])
        (.all [material, p.ability.inKind holder]),
       branch "contractual-acquirer-restitution-by-enrichment" p.asset.id
        "Ist der gleichgestellte Erwerber zur Rückgabe außerstande, bestimmt sich der Anspruch für diesen Gegenstand nach dem Bereicherungsmaßstab."
        (refs ++ ["bgb.2021.1.enrichment-if-return-impossible"]) (.all [material, p.ability.impossible holder,
          match p.ability with
          | .cannotReturn loss _ => ordering "Hindernis trat ab Erlangung dieses Gegenstands ein"
              p.obtainedByBuyerAsPartOfInheritance.time loss.time false refs
          | _ => .top])])

def Facts.toPackageCase (f : Facts) : PackageCase :=
  let c := f.matter.context
  packageCase c.id c.description c.asOf f.findings
    ["Die Gleichstellung wirkt im Verhältnis zum wirklichen Erben. Der Vertrag, sein tatsächlicher Erwerbsvollzug und die Zuordnung eines konkreten Gegenstands sind jeweils festgestellt. Formen und dingliche Erwerbsvoraussetzungen bleiben rechtsgeprüfte Eingaben."]

end ContractualAcquirer

namespace ReturnedPerson

structure Context where
  id : String
  description : String
  person : String
  property : String
  assumedDeathAt : Tick
  asOf : Tick
  applicableText : Evidence := .unknown
  deriving Repr

def Context.checked (c : Context) : Guard := .all [
  .check "Person, ihr vermeintlicher Nachlass und zeitlicher Bezug sind bezeichnet"
    (!c.person.isEmpty && !c.property.isEmpty && c.assumedDeathAt ≤ c.asOf),
  .fact "Zeitlich anwendbare BGB-Fassung ist für den konkreten Fall geprüft" c.applicableText [declaredDeadId, wrongfulAssumptionId]]

inductive OrderKind where
  | declarationOfDeath | determinationOfTimeOfDeath
  deriving Repr

structure Order where
  kind : OrderKind
  proceeding : String
  person : String
  declaredDateOfDeath : Tick
  decisionIssued : Observed := {}
  decisionEffective : Observed := {}
  validUnderVerschG : Evidence := .unknown
  deriving Repr

def Order.valid (s : Order) (c : Context) : Guard :=
  let refs := [declaredDeadId]
  .all [.check "Verschollenheitsbeschluss betrifft diese Person und den im Fall angenommenen Todeszeitpunkt"
      (!s.proceeding.isEmpty && s.person == c.person && s.declaredDateOfDeath == c.assumedDeathAt),
    s.decisionIssued.byTime "Einschlägiger Verschollenheitsbeschluss wurde erlassen" c.asOf refs,
    s.decisionEffective.byTime "Dieser Beschluss ist wirksam geworden" c.asOf refs,
    ordering "Wirksamkeit des Beschlusses tritt ab Erlass ein" s.decisionIssued.time s.decisionEffective.time false refs,
    .fact (match s.kind with
      | .declarationOfDeath => "Nach Verschollenheitsrecht erhebliche und wirksame Todeserklärung ist geprüft"
      | .determinationOfTimeOfDeath => "Nach Verschollenheitsrecht erhebliche und wirksame Feststellung von Tod und Todeszeit ist geprüft")
      s.validUnderVerschG refs]

structure MistakenAssumption where
  identifier : String
  person : String
  supposedDeathAt : Tick
  assumed : Observed := {}
  wrongnessVerified : Evidence := .unknown
  neitherFormalDecisionApplies : Evidence := .unknown
  deriving Repr

def MistakenAssumption.valid (s : MistakenAssumption) (c : Context) : Guard :=
  let refs := [wrongfulAssumptionId]
  .all [.check "Fehlannahme betrifft diese Person und den hier als Tod behandelten Zeitpunkt"
      (!s.identifier.isEmpty && s.person == c.person && s.supposedDeathAt == c.assumedDeathAt),
    s.assumed.byTime "Der Tod wurde tatsächlich angenommen" c.asOf refs,
    ordering "Die Annahme behandelt einen schon erreichten Zeitpunkt als Tod"
      (some c.assumedDeathAt) s.assumed.time false refs,
    .fact "Den Tod anzunehmen war in diesem Fall nachweislich unzutreffend" s.wrongnessVerified refs,
    .fact "Todeserklärung und gerichtliche Todeszeitfeststellung fehlen in dieser Konstellation nachweislich"
      s.neitherFormalDecisionApplies refs]

inductive Source where
  | formal (order : Order)
  | wrongful (assumption : MistakenAssumption)
  | unsettled
  deriving Repr

def Source.applies (s : Source) (c : Context) : Guard := match s with
  | .formal o => o.valid c
  | .wrongful o => o.valid c
  | .unsettled => .fact "Grundlage und Art der Annahme des Todes sind rechtlich festgestellt" .unknown [declaredDeadId, wrongfulAssumptionId]

def Source.key : Source → String
  | .formal o => o.proceeding
  | .wrongful o => o.identifier
  | .unsettled => ""

def Source.presentSince : Source → Option Tick
  | .formal o => o.decisionIssued.time
  | .wrongful o => o.assumed.time
  | .unsettled => none

def Source.ids : Source → List String
  | .formal _ => [declaredDeadId]
  | .wrongful _ => [wrongfulAssumptionId, declaredDeadId]
  | .unsettled => [declaredDeadId, wrongfulAssumptionId]

structure RetainedProperty where
  possessor : String
  object : String
  contextProperty : String
  obtained : Observed := {}
  belongsToReturnedPerson : Evidence := .unknown
  obtainedAsPartOfApparentEstate : Evidence := .unknown
  deriving Repr

inductive Knowledge where
  | learned (basis : String) (start : Observed) (actualKnowledge : Evidence)
  | noneThrough (through : Tick) (confirmed : Evidence)
  | unsettled
  | disputed
  deriving Repr

structure Facts where
  context : Context
  source : Source
  survivedAt : Observed := {}
  livingAtAssessment : Evidence := .unknown
  retained : RetainedProperty
  ability : InheritanceRecovery.Ability := .unsettled
  balance : Option InheritanceRecovery.EnrichmentBalance := none
  knowledge : Knowledge := .unsettled
  knowledgeYear : Clock := {}
  ordinaryLimitationEnd : Option Tick := none
  ordinaryLimitationEndChecked : Evidence := .unknown
  deriving Repr

def Facts.personalRecovery (f : Facts) : Guard :=
  let c := f.context
  let refs := f.source.ids
  .all [c.checked, f.source.applies c,
    .any [.all [f.survivedAt.byTime "Fortleben genau dieser Person zu einem späteren Zeitpunkt belegt" c.asOf refs,
      ordering "Die Person hat den als Tod behandelten Zeitpunkt tatsächlich überlebt"
        (some c.assumedDeathAt) f.survivedAt.time true refs],
      .all [.fact "Die Person lebt im geprüften Bewertungszeitpunkt noch" f.livingAtAssessment refs,
        ordering "Das belegte aktuelle Leben liegt nach dem als Tod behandelten Zeitpunkt"
          (some c.assumedDeathAt) (some c.asOf) true refs]],
    .check "Erfasst sind der bezeichnete Vermögensgegenstand und eine andere Person als Gegner"
      (!f.retained.possessor.isEmpty && f.retained.possessor != c.person &&
        !f.retained.object.isEmpty && f.retained.contextProperty == c.property),
    f.retained.obtained.byTime "Anspruchsgegner hat im geprüften Ausschnitt Vermögen tatsächlich erlangt"
      c.asOf refs,
    ordering "Der bezeichnete Gegenstand wurde bei oder nach dem vermeintlichen Erbfall erlangt"
      (some c.assumedDeathAt) f.retained.obtained.time false refs,
    .fact "Gegenstand ist dem Vermögen der zurückkehrenden Person rechtlich zugeordnet"
      f.retained.belongsToReturnedPerson refs,
    .fact "Der Gegner hat den Gegenstand als Teil dieses vermeintlichen Nachlasses erlangt"
      f.retained.obtainedAsPartOfApparentEstate refs]

def Facts.abilityGuard (f : Facts) (forInKind : Bool) : Guard :=
  let refs := f.source.ids
  match f.ability with
  | .canReturn v => if forInKind then
      .fact "Konkrete Herausgabe ist noch möglich und steht aus" v refs
    else if v == .yes then .bottom else openEvidence "Herausgabefähigkeit ist geklärt" v refs
  | .cannotReturn event v =>
    let impossible := Guard.all [
      event.byTime "Der Gegner ist bezogen auf diesen Gegenstand zur Herausgabe außerstande" f.context.asOf refs,
      .fact "Ausfall der konkreten Rückgabe ist tatsächlich festgestellt" v refs,
      ordering "Unmöglichkeit der Rückgabe entstand frühestens bei Erlangung dieses Gegenstands"
        f.retained.obtained.time event.time false refs]
    if forInKind then .all [.deny impossible, .fact "Weiterer Befund zur aktuellen Herausgabefähigkeit" .unknown refs]
    else impossible
  | .unsettled => .fact "Konkrete Herausgabefähigkeit ist geklärt" .unknown refs
  | .disputed => .fact "Konkrete Herausgabefähigkeit ist widersprüchlich festgestellt" .disputed refs

def Facts.live (f : Facts) : Guard :=
  .fact "Die Person lebt im geprüften Bewertungszeitpunkt noch" f.livingAtAssessment [minimumYearId]

def Facts.firstKnowledgeEstablished (f : Facts) (basis : String) (event : Observed) (v : Evidence) : Guard :=
  let refs := minimumYearId :: f.source.ids
  if basis != f.source.key || basis.isEmpty then
    .fact "Kenntnisnachweis betrifft genau die wirksame Entscheidung oder die für diesen Fall relevante falsche Annahme" .disputed refs
  else if v != .yes || event.occurred != .yes then
    openEvidence "Erste tatsächliche Kenntnis genau dieser Entscheidung oder Fehlannahme geklärt"
      (if v == .disputed || event.occurred == .disputed then .disputed else .unknown) refs
  else .all [event.byTime "Maßgebliche erste tatsächliche Kenntnis ist festgestellt"
      (max f.context.asOf (event.time.getD f.context.asOf)) refs,
    ordering "Kenntnis kann sich frühestens auf den erlassenen Beschluss oder die erfolgte Annahme beziehen"
      f.source.presentSince event.time false refs]

def Facts.learned (f : Facts) (basis : String) (event : Observed) (v : Evidence) : Guard := .all [
  f.firstKnowledgeEstablished basis event v,
  event.byTime "Maßgebliche erste tatsächliche Kenntnis ist bis zur Bewertung erlangt" f.context.asOf [minimumYearId]]

def Facts.protectedByYear (f : Facts) : Guard :=
  let r := [minimumYearId]
  .all [f.personalRecovery, f.live,
    match f.knowledge with
    | .learned basis event v => .all [f.firstKnowledgeEstablished basis event v,
      match event.time with
      | some t => if f.context.asOf < t then
        .fact "Die erste tatsächliche Kenntnis liegt noch nach dem Bewertungszeitpunkt" .yes r
        else .all [f.knowledgeYear.explained t "Rechtlich berechneter Ablauf eines Jahres ab Kenntnis" r,
        match f.knowledgeYear.boundary t with
        | some e => .check "Die rechtlich bestimmte Jahresgrenze liegt nach der Bewertung" (f.context.asOf < e)
        | none => .fact "Rechtlich berechnete Jahresgrenze ist belegt" .unknown r]
      | none => .fact "Anlass für die Berechnung des Mindestjahres festgestellt" .unknown r]
    | .noneThrough untilTime v => .all [
      (if f.context.asOf ≤ untilTime then .top else .fact "Spätere Kenntnis nach Ende des Aktenzeitraums ist offen" .unknown r),
      (if v == .yes then .fact "Das Fehlen tatsächlicher Kenntnis bis zur Bewertung wurde ausdrücklich festgestellt" .yes r
       else openEvidence "Kenntnisgeschichte bis zur Bewertung geklärt" v r)]
    | .unsettled => .fact "Tatsächliche Kenntniszeit ist ungeklärt" .unknown r
    | .disputed => .fact "Kenntniszeit ist widersprüchlich festgestellt" .disputed r]

def Facts.earliestLimitationEnd (f : Facts) : Option Tick := do
  let generalEnd ← f.ordinaryLimitationEnd
  match f.knowledge with
  | .learned key t .yes =>
    let fromTime ← t.time
    let floor ← f.knowledgeYear.boundary fromTime
    if f.personalRecovery.established && f.live.established && f.ordinaryLimitationEndChecked == .yes &&
      (f.learned key t .yes).established then some (max generalEnd floor) else none
  | _ => none

def Facts.findings (f : Facts) : List (Branch String) :=
  let c := f.context
  let refs := f.source.ids
  let base := f.personalRecovery
  let special := minimumYearId :: refs
  let deadline := f.earliestLimitationEnd
  [branch "survivor-has-recovery-under-inheritance-rules" f.retained.object
    "Der Anspruch dieser Person auf Rückgabe ihres Vermögens ist nach den Vorschriften über den Erbschaftsanspruch entstanden."
    refs base,
   branch "survivor-recovery-in-kind-outstanding" f.retained.object
    "Die Herausgabe des konkreten Gegenstands an diese Person ist rechtlich geschuldet und möglich."
    refs (.all [base, f.live, f.abilityGuard true]),
   branch "survivor-recovery-by-enrichment" f.retained.object
    "Soweit konkrete Herausgabe unmöglich geworden ist, bestimmt sich der Anspruch nach dem Bereicherungsmaßstab des Erbschaftsanspruchs."
    (refs ++ ["bgb.2021.1.enrichment-if-return-impossible"]) (.all [base, f.live, f.abilityGuard false]),
   branch "survivor-limitation-not-completed-because-of-minimum-year" c.person
    "Solange die Person lebt, kann ihr Anspruch zu diesem Zeitpunkt wegen des kenntnisabhängigen Mindestjahres noch nicht verjährt sein."
    special f.protectedByYear,
   branch "survivor-combined-earliest-limitation-end-if-still-living" c.person
    (match deadline with
     | some t => s!"Bei fortdauerndem Leben ist die geprüfte frühestmögliche Grenze aus allgemeiner Frist und Mindestjahr t={t}."
     | none => "Die kombinierte Verjährungsgrenze ist ohne passenden Kenntnis-, Frist- und Lebensbefund offen.")
    special (.all [base, f.live,
      match deadline with
      | some _ => .top
      | none => .fact "Anlass und Ablauf beider Fristen sind rechtlich passend belegt" .unknown special]) deadline] ++
    f.balance.elim [] (fun b => [
      branch "survivor-ordinary-enrichment-value" f.retained.object
        (match b.cappedValue with
         | some n => s!"Der Wertersatz im geprüften gewöhnlichen Bereicherungspfad umfasst {n} Rechnungseinheiten."
         | none => "Der Betrag des Wertersatzes ist im geprüften Pfad offen.")
        (refs ++ ["bgb.2021.1.enrichment-if-return-impossible"])
        (.all [base, f.live, f.abilityGuard false,
          .check "Saldo betrifft gerade diesen Vermögensgegenstand" (b.objectId == f.retained.object),
          .fact "Objektiver Wert und verbliebene Bereicherung sind rechtlich ermittelt" b.amountsLegallyVerified refs,
          .fact "Reduzierung auf den verbleibenden Betrag ist im gewöhnlichen Pfad eröffnet" b.ordinaryReductionAvailable refs,
          if b.cappedValue.isSome then .top else .fact "Beträge sind vollständig beziffert" .unknown refs])])

def Facts.toPackageCase (f : Facts) : PackageCase :=
  let c := f.context
  packageCase c.id c.description c.asOf f.findings
    ["Angenommener Todeszeitpunkt, Wirksamkeit eines etwaigen Verschollenheitsbeschlusses, belegtes Überleben und tatsächliche Kenntnis sind getrennt. Das Mindestjahr wird bei fortdauerndem Leben berücksichtigt. Eine spätere Geltendmachung durch Erben der zurückgekehrten Person und Aufhebung des Verschollenheitsbeschlusses sind Anschlussfragen."]

end ReturnedPerson

namespace Examples

private def ctx (id description : String) : Estate := ⟨id, description, "E", "Nachlass N", 3, 100, .yes, .yes⟩
private def heir : Party := ⟨"H", .yes⟩
private def asset : Asset := ⟨"Sache S", "Nachlass N", .thing ⟨"Sache S", .movable⟩⟩
private def holder : String := "B"
private def comm (sender recipient : String) (event : Tick) : Household.Communication :=
  ⟨sender, recipient, "Nachlass N", .at event, .yes⟩
private def demand := comm "H" "B" 7
private def answered : Household.Answer := ⟨comm "B" "H" 17, .yes, .yes⟩
private def oathDemand : Household.OathDemand := ⟨comm "H" "B" 25,
  ⟨"Ein gesondert belegter Nachlassvorgang fehlt in der Auskunft.", .yes⟩, .no⟩
private def household (id description : String) : Household.Facts :=
  ⟨ctx id description, heir, holder, .yes, demand, some answered, none, none, none⟩

private def due := household "E2028-household-information-demand"
  "B lebte beim Erbfall mit E in häuslicher Gemeinschaft. Auf Hs Verlangen bei t=7 gibt B bei t=17 Auskunft über seine Nachlassgeschäfte und ihm bekannte Verbleibe."
private def movedOut : Household.Facts := {
  household "E2028-left-household-before-death" "B gehörte beim Erbfall nachweislich nicht mehr zum Haushalt, obwohl er vorher dort lebte." with
  domesticCommunityAtDeath := .no }
private def wrongRecipient : Household.Facts := {
  household "E2028-demand-not-addressed-to-housemate" "Der Hausgenosse B ist identifiziert, aber das einzige Auskunftsverlangen war an C adressiert." with
  informationDemand := comm "H" "C" 7 }
private def adjustedOath : Household.Facts := {
  household "E2028-oath-ordered-adjusted-and-taken"
    "Nach der Auskunft wird eine relevante Lücke konkret belegt. H verlangt bei t=25 eine Versicherung. Das Gericht passt den Wortlaut bei t=35 an und nimmt sie bei t=42 mit belegten Kosten ab." with
  oathDemand := some oathDemand
  courtAdjustment := some ⟨.at 35, .yes, .yes⟩
  affidavit := some ⟨holder, "Nachlass N", .at 42, .yes, .adjusted .yes, some 17, .yes⟩ }
private def minor : Household.Facts := {
  household "E2028-minor-matter-no-affidavit" "H verlangt nach Auskunft und konkretem Zweifel eine Versicherung. Es handelt sich rechtlich um eine Angelegenheit geringer Bedeutung." with
  oathDemand := some { oathDemand with minorImportance := .yes } }
private def mereDissatisfaction : Household.Facts := {
  household "E2028-unsubstantiated-assurance-demand" "H ist mit einer Antwort unzufrieden. Ob ausreichende Gründe für Zweifel an der Sorgfalt bestehen, ist ungeklärt." with
  oathDemand := some { oathDemand with concern := ⟨"Allgemeine Zweifel ohne geklärte Grundlage", .unknown⟩ } }
private def onlyDemanded : Household.Facts := {
  household "E2028-no-billed-costs-without-taking-oath" "H verlangt zulässig die Versicherung. Vor der Abnahme wird eine Kostenzahlung als schon geschuldet angefragt." with
  oathDemand := some oathDemand
  affidavit := some ⟨holder, "Nachlass N", .absent, .yes, .standard .yes, some 17, .yes⟩ }

private def ownerMoment : AvoidanceGrounds.Moment := ⟨Std.Time.PlainDate.ofYearMonthDayClip 1970 1 1, 100⟩
private def thing : Possession.Thing := ⟨asset.id, .movable⟩
private def resolvedOwner : OwnershipClaims.Context := ⟨thing, "H", "B", ownerMoment, .yes⟩
private def ownership (owns : Evidence) : OwnershipClaims.Recovery := {
  status := ⟨resolvedOwner.position, .occurred ownerMoment, owns, .yes, .yes⟩
  directRightAgainstOwner := .no
  mediation := .none
  assignment := .none
  allRelevantDefensesAssessed := .yes }
private def relationship (id description : String) : Recovery :=
  ⟨⟨ctx id description, heir, holder, "Erbschaftsanspruch E", .yes⟩,
    ⟨asset, holder, .at 9, .yes, .yes, .yes⟩, .original⟩
private def governed (id description : String) (claimLitigated : String) (atTime : Tick) (owns : Evidence := .yes) : Individual.Facts := {
  recovery := relationship id description
  claim := ⟨"Einzelanspruch §985", "Nachlass N", asset.id, "H", holder, .ownership resolvedOwner (ownership owns)⟩
  history := {
    litigation := some ⟨claimLitigated, holder, "Nachlass N", .at atTime, .yes⟩
    pendencyDossierComplete := .yes
    initialBadFaith := .no
    knowledgeDossierComplete := .yes }
  harm := some ⟨"Sachschaden S", asset.id, .at 30, .deterioration, .yes, .yes, .no⟩ }
private def individualPending := governed "E2029-individual-claim-pending-before-loss"
  "H hat einen eigenständig tragenden Eigentumsherausgabeanspruch. Dieser ist seit t=20 gegen B rechtshängig. Bei t=30 beschädigt B den Gegenstand schuldhaft." "Einzelanspruch §985" 20
private def generalPending := governed "E2029-general-recovery-pending-before-loss"
  "Der Eigentumsherausgabeanspruch des H ist belegt. Der Erbschaftsanspruch wurde bei t=20 rechtshängig, der Schaden trat bei t=30 ein." "Erbschaftsanspruch E" 20
private def wrongClaim := governed "E2029-unrelated-claim-does-not-increase-liability"
  "H ist Eigentümer und kann herausverlangen. Rechtshängig wurde nach vollständiger Akte nur eine andere Forderung gegenüber B." "Anderer Anspruch" 20
private def tooLate := governed "E2029-individual-claim-pending-only-after-loss"
  "Der eigene Herausgabeanspruch wurde tatsächlich rechtshängig, allerdings erst nach dem bei t=30 eingetretenen Schaden." "Einzelanspruch §985" 40
private def titleUnclear := governed "E2029-ownership-claim-unresolved"
  "Die Erbschaftsbesitzerstellung ist nachgewiesen. Ob H auch Eigentümer der Sache ist und den Einzelanspruch hat, ist ungeklärt." "Einzelanspruch §985" 20 .unknown
private def disguisedWholeClaim : Individual.Facts :=
  let base := governed "E2029-whole-claim-cannot-be-relabelled"
    "Der geltend gemachte Anspruch stützt sich unmittelbar allein auf § 2018. Die Partei nennt ihn gleichwohl Einzelanspruch zum Gegenstand." "Einzelanspruch §985" 20
  { base with claim := { base.claim with basis := .wholeInheritanceRecovery } }
private def specificExpense : Individual.Facts :=
  let f := governed "E2029-necessary-expense-after-individual-pendency"
    "Nach Rechtshängigkeit des einzelnen Anspruchs tätigt B bei t=25 notwendige Aufwendungen. Der Ersatz ist nach dem strengeren Maßstab rechtlich belegt." "Einzelanspruch §985" 20
  { f with expenses := some ⟨{
      recovery := f.recovery
      history := {}
      payment := ⟨"P1", "Nachlass N", holder, .at 25, some 35, .yes, .onSpecificThing asset.id⟩
      costCanBeAllocatedToThisRestitution := .yes
      afterTightening := .necessary .yes
      heightenedOutstandingAmount := some 35
      heightenedAmountVerified := .yes }, none, none⟩ }

private def acquisition (id description : String) : ContractualAcquirer.Facts := {
  matter := (relationship id description).matter
  sellerOrigin := (relationship id description).entry
  transfer := ⟨"K", holder, "Nachlass N", .entireInheritance, .at 20, .yes, .at 25, .yes⟩
  property := some ⟨asset, .at 25, .yes, .canReturn .yes⟩ }
private def buyer := acquisition "E2030-contractual-acquirer-must-restore-retained-item"
  "Der Erbschaftsbesitzer B veräußert die Erbschaft an K. Der geprüfte Erwerb ist bei t=25 vollzogen und die bezeichnete Sache gehört zum Erwerb."
private def itemSale : ContractualAcquirer.Facts := {
  acquisition "E2030-sale-of-isolated-item" "B und K schließen lediglich den Vertrag über die einzelne Sache, keinen Erwerb der Erbschaft." with
  transfer := { buyer.transfer with scope := .singleAsset } }
private def notYetAcquired : ContractualAcquirer.Facts := {
  acquisition "E2030-contract-without-completed-acquisition"
    "Der Vertrag ist belegt. Dass die Erbschaft gerade durch diesen Vertrag tatsächlich erworben ist, liegt ausdrücklich nicht vor." with
  transfer := { buyer.transfer with acquired := .absent, acquisitionResultsFromThisContract := .no } }
private def buyerConsumed : ContractualAcquirer.Facts := {
  acquisition "E2030-enrichment-when-original-item-destroyed" "K erwirbt die Erbschaft vom Erbschaftsbesitzer. Die konkret erlangte Sache ist bei t=50 untergegangen." with
  property := some ⟨asset, .at 25, .yes, .cannotReturn (.at 50) .yes⟩ }

private def presumed (id description : String) (time : Tick := 90) : ReturnedPerson.Context :=
  ⟨id, description, "L", "Vermeintlicher Nachlass L", 3, time, .yes⟩
private def order (kind : ReturnedPerson.OrderKind := .declarationOfDeath) : ReturnedPerson.Order :=
  ⟨kind, "Verschollenheitssache V", "L", 3, .at 13, .at 20, .yes⟩
private def survivor (id description : String) (time : Tick := 90) : ReturnedPerson.Facts := {
  context := presumed id description time
  source := .formal (order .declarationOfDeath)
  survivedAt := .at 25
  livingAtAssessment := .yes
  retained := ⟨"Q", "Sache Z", "Vermeintlicher Nachlass L", .at 23, .yes, .yes⟩
  ability := .canReturn .yes
  knowledge := .learned "Verschollenheitssache V" (.at 42) .yes
  knowledgeYear := ⟨some 42, some 140, .yes⟩
  ordinaryLimitationEnd := some 80
  ordinaryLimitationEndChecked := .yes }
private def afterDeclaration := survivor "E2031-survivor-of-declared-death"
  "L ist für tot erklärt worden. L hat den angenommenen Todeszeitpunkt nachweislich überlebt und lebt bei Bewertung. Tatsächliche Kenntnis der Todeserklärung erlangte L bei t=42."
private def afterDetermination : ReturnedPerson.Facts := {
  survivor "E2031-survivor-of-determined-time-of-death"
    "Das Gericht stellte die Todeszeit nach Verschollenheitsrecht fest. L hat gerade diesen Zeitpunkt überlebt. Das Vermögen wurde nach dem vermeintlichen Erbfall übernommen." with
  source := .formal (order .determinationOfTimeOfDeath) }
private def informal : ReturnedPerson.Facts := {
  survivor "E2031-wrongly-assumed-death-without-order"
    "Dritte nahmen den Tod von L mit Unrecht an. Es gibt weder Todeserklärung noch Todeszeitfeststellung. L erlangte bei t=40 erstmals tatsächliche Kenntnis dieser Annahme." with
  source := .wrongful ⟨"Fehlannahme F", "L", 3, .at 14, .yes, .yes⟩
  knowledge := .learned "Fehlannahme F" (.at 40) .yes
  knowledgeYear := ⟨some 40, some 132, .yes⟩ }
private def noKnowledge : ReturnedPerson.Facts := {
  survivor "E2031-living-person-no-actual-knowledge-yet"
    "L lebt. Vollständig geprüfte Information belegt, dass L den Verschollenheitsbeschluss noch nicht kennt." with
  knowledge := .noneThrough 90 .yes
  knowledgeYear := {} }
private def noProofOfSurvival : ReturnedPerson.Facts := {
  survivor "E2031-survival-after-assumed-time-open"
    "Es liegt ein wirksamer Verschollenheitsbeschluss vor. Ob L den darin angenommenen Zeitpunkt überlebt hat, ist nicht geklärt." with
  survivedAt := {}
  livingAtAssessment := .unknown }
private def aliveAtAssessment : ReturnedPerson.Facts := {
  survivor "E2031-current-life-proves-survival"
    "Es gibt keinen gesonderten historischen Lebendnachweis. L lebt bei Bewertung nach dem angenommenen Todeszeitpunkt nachweislich und hat vom Beschluss Kenntnis." with
  survivedAt := {} }
private def yearAlreadyElapsed := survivor "E2031-year-floor-elapsed"
  "Das geltend gemachte Mindestjahr ab positiver Kenntnis ist bei t=140 abgelaufen. L lebt bei Bewertung t=145." 145
private def diedLater : ReturnedPerson.Facts := {
  survivor "E2031-life-ended-before-evaluation"
    "L hat den angenommenen Todeszeitpunkt überlebt, ist aber vor der Bewertung inzwischen tatsächlich verstorben. Ein späterer Anspruch von Rechtsnachfolgern wird in diesem Fall nicht vorausgesetzt." with
  livingAtAssessment := .no }
private def receivedLaterDestroyed : ReturnedPerson.Facts := {
  survivor "E2031-recovery-if-original-asset-no-longer-returnable"
    "L ist lebend zurückgekehrt. Der aus dem vermeintlichen Nachlass erlangte Gegenstand ging nach Erlangung unter. Im gewöhnlichen Bereicherungspfad bleiben von 80 noch 24 Einheiten." with
  ability := .cannotReturn (.at 50) .yes
  balance := some ⟨"Sache Z", some 80, some 24, .yes, .yes, .no⟩ }

def cases : List PackageCase :=
  [due, movedOut, wrongRecipient, adjustedOath, minor, mereDissatisfaction, onlyDemanded].map Household.Facts.toPackageCase ++
  [individualPending, generalPending, wrongClaim, tooLate, titleUnclear, disguisedWholeClaim, specificExpense].map Individual.Facts.toPackageCase ++
  [buyer, itemSale, notYetAcquired, buyerConsumed].map ContractualAcquirer.Facts.toPackageCase ++
  [afterDeclaration, afterDetermination, informal, noKnowledge, noProofOfSurvival, aliveAtAssessment, yearAlreadyElapsed,
    diedLater, receivedLaterDestroyed].map ReturnedPerson.Facts.toPackageCase

end Examples

private def supports (rules : List (Branch String)) (id : String) : Bool :=
  rules.any (fun b => b.id == id && b.guard.established)

private def supportsAt (rules : List (Branch String)) (id : String) (t : Tick) : Bool :=
  rules.any (fun b => b.id == id && b.guard.established && b.eventAt == some t)

private def refutes (rules : List (Branch String)) (id : String) : Bool :=
  rules.any (fun b => b.id == id && b.guard.established false)

private def openBy (rules : List (Branch String)) (id : String) : Bool :=
  rules.any (fun b => b.id == id && !b.guard.established && !b.guard.established false)

open Examples in
set_option maxRecDepth 8192 in
theorem householdChecked :
    supportsAt due.findings "household-member-owes-information-on-demand" 7 = true ∧
    supportsAt due.findings "household-scope-of-information-covered" 17 = true ∧
    refutes movedOut.findings "household-member-owes-information-on-demand" = true ∧
    refutes wrongRecipient.findings "household-member-owes-information-on-demand" = true ∧
    supportsAt adjustedOath.findings "household-affidavit-required" 25 = true ∧
    supportsAt adjustedOath.findings "court-adjustment-of-household-affidavit-observed" 35 = true ∧
    supportsAt adjustedOath.findings "household-affidavit-taken" 42 = true ∧
    supportsAt adjustedOath.findings "requesting-heir-bears-affidavit-taking-costs" 42 = true ∧
    refutes minor.findings "household-affidavit-required" = true ∧
    supports minor.findings "minor-matter-exempts-from-household-affidavit" = true ∧
    openBy mereDissatisfaction.findings "household-affidavit-required" = true ∧
    refutes onlyDemanded.findings "requesting-heir-bears-affidavit-taking-costs" = true := by decide

open Examples in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
theorem individualLiabilityChecked :
    supports individualPending.findings "individual-claim-follows-estate-possessor-liability" = true ∧
    supportsAt individualPending.findings "individual-claim-heightened-property-damage-pendency" 30 = true ∧
    supportsAt generalPending.findings "individual-claim-heightened-property-damage-pendency" 30 = true ∧
    refutes wrongClaim.findings "individual-claim-heightened-property-damage-pendency" = true ∧
    refutes tooLate.findings "individual-claim-heightened-property-damage-pendency" = true ∧
    openBy titleUnclear.findings "individual-claim-follows-estate-possessor-liability" = true ∧
    refutes disguisedWholeClaim.findings "individual-claim-follows-estate-possessor-liability" = true ∧
    supportsAt specificExpense.findings "individual-claim-expense-reimbursable-under-heightened-owner-standard" 25 = true := by decide

open Examples in
set_option maxRecDepth 8192 in
theorem acquisitionChecked :
    supportsAt buyer.findings "contractual-acquirer-equated-to-estate-possessor" 25 = true ∧
    supports buyer.findings "contractual-acquirer-owes-item-in-kind" = true ∧
    refutes itemSale.findings "contractual-acquirer-equated-to-estate-possessor" = true ∧
    refutes notYetAcquired.findings "contractual-acquirer-equated-to-estate-possessor" = true ∧
    supports buyerConsumed.findings "contractual-acquirer-restitution-by-enrichment" = true ∧
    refutes buyerConsumed.findings "contractual-acquirer-owes-item-in-kind" = true := by decide

open Examples in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem returnedPersonChecked :
    supports afterDeclaration.findings "survivor-has-recovery-under-inheritance-rules" = true ∧
    supports afterDetermination.findings "survivor-has-recovery-under-inheritance-rules" = true ∧
    supports informal.findings "survivor-recovery-in-kind-outstanding" = true ∧
    supports informal.findings "survivor-limitation-not-completed-because-of-minimum-year" = true ∧
    afterDeclaration.earliestLimitationEnd = some 140 ∧
    supports noKnowledge.findings "survivor-limitation-not-completed-because-of-minimum-year" = true ∧
    openBy noProofOfSurvival.findings "survivor-has-recovery-under-inheritance-rules" = true ∧
    supports aliveAtAssessment.findings "survivor-has-recovery-under-inheritance-rules" = true ∧
    supports aliveAtAssessment.findings "survivor-limitation-not-completed-because-of-minimum-year" = true ∧
    refutes yearAlreadyElapsed.findings "survivor-limitation-not-completed-because-of-minimum-year" = true ∧
    supports diedLater.findings "survivor-has-recovery-under-inheritance-rules" = true ∧
    refutes diedLater.findings "survivor-recovery-in-kind-outstanding" = true ∧
    refutes diedLater.findings "survivor-limitation-not-completed-because-of-minimum-year" = true ∧
    supports receivedLaterDestroyed.findings "survivor-ordinary-enrichment-value" = true := by decide

def package : Package :=
  ⟨"inheritance-recovery-extensions", "BGB §§ 2028–2031 – Ergänzende Auskunfts-, Haftungs- und Herausgaberegeln", Examples.cases⟩

end GermanLegalLean.BGB.InheritanceRecoveryExtensions
