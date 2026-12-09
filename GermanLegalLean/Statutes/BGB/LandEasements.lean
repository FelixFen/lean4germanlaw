import GermanLegalLean.Statutes.BGB.Possession

namespace GermanLegalLean.BGB.LandEasements

open AvoidanceGrounds (Moment Observation)

def useSource := "bgb.1018.1.limited-use"
def prohibitionSource := "bgb.1018.1.prohibit-certain-actions"
def restrictedOwnerRightSource := "bgb.1018.1.exclude-property-right"
def benefitSource := "bgb.1019.1.benefit-for-dominant-land"
def maximumSource := "bgb.1019.2.limit-content-to-benefit"
def carefulSource := "bgb.1020.1.careful-exercise"
def holderMaintenanceSource := "bgb.1020.2.maintenance-of-held-facility"
def ownerAgreedSource := "bgb.1021.1.1.owner-maintenance-arrangement"
def beneficiaryAgreedSource := "bgb.1021.1.2.beneficiary-maintenance-for-co-use"
def realBurdenSource := "bgb.1021.2.1.corresponding-real-burden-rules"
def supportStructureSource := "bgb.1022.1.maintain-supporting-structure"
def structureRealBurdenSource := "bgb.1022.2.corresponding-real-burden-rules"
def relocationSource := "bgb.1023.1.1.relocate-to-equally-suitable-site"
def relocationCostSource := "bgb.1023.1.1.owner-pays-and-advances"
def specifiedSiteSource := "bgb.1023.1.2.specified-sites-remain-eligible"
def nonwaivableSource := "bgb.1023.2.1.legal-transaction-cannot-bar-relocation"
def equalRankingSource := "bgb.1024.1.equitable-common-use"
def dominantContinuesSource := "bgb.1025.1.dominant-parts-continue"
def dominantDoubtSource := "bgb.1025.1.no-more-burden-in-doubt"
def oneBenefitedSource := "bgb.1025.2.only-benefited-part-retains"
def servientDivisionSource := "bgb.1026.1.release-of-parts-outside-exercise-area"
def impairmentSource := "bgb.1027.1.corresponding-1004-remedies"
def limitationSource := "bgb.1028.1.1.removal-claim-subject-to-limitation"
def extinctSource := "bgb.1028.1.2.extinction-to-incompatible-extent"
def noRelianceSource := "bgb.1028.2.1.no-public-faith-under-892"
def protectionSource := "bgb.1029.1.possessory-protection-after-recent-exercise"

structure Slice where
  right : String
  extent : String
  deriving BEq, Repr

def Slice.label (s : Slice) : String := s.right ++ ": " ++ s.extent

structure Scope where
  slice : Slice
  dominant : Possession.Thing
  servient : Possession.Thing
  beneficiary : String
  servientOwner : String
  asOf : Moment
  applicable : Evidence := .unknown
  titleForQuestion : Evidence := .unknown
  beneficiaryOwnsDominant : Evidence := .unknown
  ownerOwnsServient : Evidence := .unknown
  deriving Repr

private def Scope.land (s : Scope) (refs : List String) : Guard := .all [
  s.dominant.identified, s.servient.identified,
  .check "Herrschendes und dienendes Grundstück sind verschieden" (s.dominant.id != s.servient.id),
  s.dominant.isKind .land useSource, s.servient.isKind .land useSource,
  .check "Dienstbarkeit und gegenständlicher Ausschnitt sind bezeichnet"
    (!s.slice.right.isEmpty && !s.slice.extent.isEmpty),
  .fact "Zeitlicher und sachlicher Anwendungsbereich ist für diese Frage festgestellt" s.applicable refs]

private def Scope.title (s : Scope) (refs : List String) : Guard := .all [s.land refs,
  .fact "Grunddienstbarkeit besteht im maßgeblichen Ausgangszustand mit dem geprüften Inhalt"
    s.titleForQuestion refs]

private def Scope.beneficiaryRole (s : Scope) (refs : List String) : Guard := .all [
  .check "Berechtigter der Grunddienstbarkeit ist bezeichnet" !s.beneficiary.isEmpty,
  .fact s!"{s.beneficiary} ist im maßgeblichen Zeitpunkt Eigentümer des herrschenden Grundstücks"
    s.beneficiaryOwnsDominant refs]

private def Scope.ownerRole (s : Scope) (refs : List String) : Guard := .all [
  .check "Eigentümer des dienenden Grundstücks ist bezeichnet" !s.servientOwner.isEmpty,
  .fact s!"{s.servientOwner} ist im maßgeblichen Zeitpunkt Eigentümer des dienenden Grundstücks"
    s.ownerOwnsServient refs]

private def branch (s : Scope) (id : String) (refs : List String) (effect : α) (guard : Guard)
    (event : Observation := .unknown) (subject : String := s.slice.label) : Branch α :=
  ⟨id, refs, subject, effect, guard, event.when?.bind Moment.tick?⟩

private def strictlyBefore (a b : Moment) : Bool := a.noLaterThan b && !b.noLaterThan a

private def ordered (earlier later : Observation) (strict : Bool) (refs : List String) : Guard :=
  let label := if strict then "Vorgang geht dem Bezugsvorgang zeitlich voraus" else
    "Vorgang liegt spätestens beim Bezugsvorgang vor"
  match earlier, later with
  | .occurred first, .occurred second =>
    if strict && first.noLaterThan second && second.noLaterThan first then .fact label .unknown refs
    else .check label (first.noLaterThan second)
  | .disputed, _ | _, .disputed => .fact label .disputed refs
  | .absent, _ | _, .absent => .fact label .no refs
  | _, _ => .fact label .unknown refs

private def complete (status : Evidence) (label : String) (refs : List String) : Guard :=
  .fact label (match status with | .no => .unknown | other => other) refs

inductive Content where
  | useInSpecifiedRespects (description : String) (specifiedAndLimited : Evidence)
  | prohibitSpecifiedActions (description : String) (definedServientActions : Evidence)
  | excludeExerciseOfRight (description : String) (fromServientOwnershipAgainstDominant : Evidence)
  | outside | unknown | disputed
  deriving Repr

def Content.typeGuard : Content → List String × String × Guard
  | .useInSpecifiedRespects name status => ([useSource], s!"Dingliches Benutzungsrecht für {name}",
      .all [.check "Benutzung ist konkret bezeichnet" !name.isEmpty,
        .fact "Das Recht beschränkt sich auf einzelne Benutzungsbeziehungen" status [useSource]])
  | .prohibitSpecifiedActions name status => ([prohibitionSource], s!"Dingliches Verbot für {name}",
      .all [.check "Untersagte Handlung ist konkret bezeichnet" !name.isEmpty,
        .fact "Verbot betrifft bestimmte Handlungen auf dem dienenden Grundstück" status [prohibitionSource]])
  | .excludeExerciseOfRight name status => ([restrictedOwnerRightSource], s!"Ausschluss der Ausübung von {name}",
      .all [.check "Das auszuschließende Recht ist konkret bezeichnet" !name.isEmpty,
        .fact "Das Recht folgt aus dem Eigentum am dienenden Grundstück gegenüber dem herrschenden"
          status [restrictedOwnerRightSource]])
  | .outside => ([useSource, prohibitionSource, restrictedOwnerRightSource], "Geprüfter Inhalt", .bottom)
  | .unknown => ([useSource, prohibitionSource, restrictedOwnerRightSource], "Geprüfter Inhalt",
      .fact "Inhaltstyp und Reichweite der Belastung" .unknown)
  | .disputed => ([useSource, prohibitionSource, restrictedOwnerRightSource], "Geprüfter Inhalt",
      .fact "Inhaltstyp und Reichweite der Belastung" .disputed)

structure Delimitation where
  proposed : Content
  attachesToDominantOwnership : Evidence := .unknown
  benefitToUseOfLand : Evidence := .unknown
  staysWithinBenefit : Evidence := .unknown
  deriving Repr

def contentRules (s : Scope) (d : Delimitation) : List (Branch String) :=
  let (types, label, content) := d.proposed.typeGuard
  let statutoryType := Guard.all [s.land types, content,
    .fact "Begünstigt ist der jeweilige Eigentümer des anderen Grundstücks"
      d.attachesToDominantOwnership types]
  let benefit := Guard.fact "Belastung bietet der Benutzung des herrschenden Grundstücks einen Vorteil"
    d.benefitToUseOfLand [benefitSource]
  let extent := Guard.fact "Inhalt bleibt innerhalb des durch diesen Vorteil begründeten Maßes"
    d.staysWithinBenefit [maximumSource]
  [branch s "1018-statutory-content-type" types
      s!"{label} ist seiner Art nach als Grunddienstbarkeit zugunsten des jeweiligen Eigentümers möglich."
      statutoryType,
   branch s "1019-benefits-dominant-land" [benefitSource]
      "Die Belastung dient der Benutzung des herrschenden Grundstücks." (.all [statutoryType, benefit]),
   branch s "1019-no-land-use-benefit" [benefitSource]
      "Die Belastung scheitert am fehlenden Vorteil für die Benutzung des herrschenden Grundstücks."
      (.all [statutoryType, .deny benefit]),
   branch s "1019-content-within-limit" [benefitSource, maximumSource]
      "Der bezeichnete Inhalt liegt im gesetzlich zulässigen Maß des Grundstücksvorteils."
      (.all [statutoryType, benefit, extent]),
   branch s "1019-content-exceeds-limit" [maximumSource]
      "Der über den festgestellten Vorteil hinausgehende Teil ist als Inhalt der Dienstbarkeit ausgeschlossen."
      (.all [statutoryType, benefit, .deny extent])]

structure Exercise where
  byPerson : String
  atTime : Observation := .unknown
  withinThisRight : Evidence := .unknown
  deriving Repr

structure Facility where
  id : String
  onParcel : String
  belongsToExercise : Evidence := .unknown
  heldByBeneficiary : Evidence := .unknown
  beneficiaryInterestRequires : Evidence := .unknown
  ownerInterestRequires : Evidence := .unknown
  deriving Repr

private def Facility.guard (s : Scope) (f : Facility) (refs : List String) : Guard := .all [
  .check "Anlage ist konkret bezeichnet und liegt auf dem dienenden Grundstück"
    (!f.id.isEmpty && f.onParcel == s.servient.id),
  .fact "Anlage gehört zur Ausübung genau dieser Grunddienstbarkeit" f.belongsToExercise refs]

def exerciseRules (s : Scope) (e : Exercise) (f : Facility) : List (Branch String) :=
  let protect := [carefulSource]
  let maintain := [holderMaintenanceSource]
  [branch s "1020-careful-exercise" protect
      s!"{s.beneficiary} muss das Interesse von {s.servientOwner} bei dieser Ausübung tunlichst schonen."
      (.all [s.title protect, s.beneficiaryRole protect, s.ownerRole protect,
        .check "Die Ausübung ist dem bezeichneten Berechtigten zugeordnet" (e.byPerson == s.beneficiary),
        e.atTime.seen s.asOf "Ausübung am maßgeblichen Zeitpunkt" protect,
        .fact "Tätigkeit ist Ausübung dieser Dienstbarkeit" e.withinThisRight protect]) e.atTime,
   branch s "1020-holder-maintains" maintain
      s!"{s.beneficiary} hat die gehaltene Anlage {f.id} im erforderlichen Umfang in ordnungsmäßigem Zustand zu erhalten."
      (.all [s.title maintain, s.beneficiaryRole maintain, s.ownerRole maintain, f.guard s maintain,
        .fact "Der Berechtigte hält diese Anlage zur Dienstbarkeitsausübung" f.heldByBeneficiary maintain,
        .fact "Interesse des Eigentümers erfordert die untersuchte Instandhaltung"
          f.ownerInterestRequires maintain]) (subject := f.id)]

structure MaintenanceTerms where
  facility : Facility
  ownerCoUse : Evidence := .unknown
  workNeededForCoUse : Evidence := .unknown
  ownerMustMaintainUnderValidTerm : Evidence := .unknown
  beneficiaryMustMaintainUnderValidTerm : Evidence := .unknown
  deriving Repr

def agreedMaintenanceRules (s : Scope) (m : MaintenanceTerms) : List (Branch String) :=
  let owner := [ownerAgreedSource]
  let beneficiary := [beneficiaryAgreedSource]
  let position (refs : List String) := Guard.all [s.title refs, s.beneficiaryRole refs,
    s.ownerRole refs, m.facility.guard s refs]
  let coUse := Guard.fact "Eigentümer hat ein Recht zur Mitbenutzung dieser Anlage" m.ownerCoUse beneficiary
  let ownerDuty := Guard.all [position owner,
    .fact "Der zugeordnete Rechtstitel bestimmt wirksam eine Unterhaltungspflicht des Eigentümers"
      m.ownerMustMaintainUnderValidTerm owner,
    .fact "Interesse des Berechtigten erfordert diese konkrete Unterhaltung"
      m.facility.beneficiaryInterestRequires owner]
  let beneficiaryDuty := Guard.all [position beneficiary, coUse,
    .fact "Der zugeordnete Rechtstitel bestimmt wirksam eine Unterhaltungspflicht des Berechtigten"
      m.beneficiaryMustMaintainUnderValidTerm beneficiary,
    .fact "Die konkrete Unterhaltung ist für das Mitbenutzungsrecht des Eigentümers erforderlich"
      m.workNeededForCoUse beneficiary]
  let name := m.facility.id
  [branch s "1021-allowed-owner-term" owner
      "Die Unterhaltung der Anlage durch den Eigentümer kann im erforderlichen Interesse des Berechtigten bestimmt werden."
      (position owner) (subject := name),
   branch s "1021-allowed-beneficiary-term" beneficiary
      "Die Unterhaltung durch den Berechtigten kann im erforderlichen Umfang für die Mitbenutzung bestimmt werden."
      (.all [position beneficiary, coUse]) (subject := name),
   branch s "1021-agreed-owner-duty" owner s!"{s.servientOwner} schuldet die bezeichnete Unterhaltung aufgrund der wirksamen Bestimmung."
      ownerDuty (subject := name),
   branch s "1021-agreed-beneficiary-duty" beneficiary s!"{s.beneficiary} schuldet die bezeichnete Unterhaltung für die Mitbenutzung."
      beneficiaryDuty (subject := name),
   branch s "1021-owner-duty-real-burden" [ownerAgreedSource, realBurdenSource]
      "Auf die so bestimmte Unterhaltungspflicht des Eigentümers sind die Reallastvorschriften entsprechend anzuwenden."
      ownerDuty (subject := name),
   branch s "1021-beneficiary-duty-real-burden" [beneficiaryAgreedSource, realBurdenSource]
      "Auf die so bestimmte Unterhaltungspflicht des Berechtigten sind die Reallastvorschriften entsprechend anzuwenden."
      beneficiaryDuty (subject := name)]

structure StructuralSupport where
  underlying : Facility
  supported : String
  rightToMaintainBuildingOnOther : Evidence := .unknown
  otherEffectiveArrangement : Evidence := .unknown
  deriving Repr

def structuralMaintenanceRules (s : Scope) (f : StructuralSupport) : List (Branch String) :=
  let refs := [supportStructureSource]
  let base := Guard.all [s.title refs, s.beneficiaryRole refs, s.ownerRole refs,
    f.underlying.guard s refs,
    .check "Tragende und auf ihr gehaltene Anlage sind konkret bezeichnet und verschieden"
      (!f.supported.isEmpty && f.underlying.id != f.supported),
    .fact "Die Dienstbarkeit berechtigt gerade zum Halten einer baulichen Anlage auf der anderen baulichen Anlage"
      f.rightToMaintainBuildingOnOther refs]
  let other := Guard.fact "Für diese Unterhaltung gilt eine wirksame anderweitige Bestimmung"
    f.otherEffectiveArrangement refs
  let duty := Guard.all [base, .deny other,
    .fact "Das Interesse des Berechtigten verlangt die konkrete Unterhaltung der tragenden Anlage"
      f.underlying.beneficiaryInterestRequires refs]
  [branch s "1022-owner-maintains-support" refs
      s!"{s.servientOwner} hat seine tragende Anlage {f.underlying.id} im festgestellten Umfang zu unterhalten."
      duty (subject := f.underlying.id),
   branch s "1022-other-arrangement" refs
      "Die rechtlich festgestellte andere Bestimmung geht der gesetzlichen Standardpflicht vor."
      (.all [base, other]) (subject := f.underlying.id),
   branch s "1022-support-real-burden" [supportStructureSource, structureRealBurdenSource, realBurdenSource]
      "Die Vorschriften über Reallasten gelten entsprechend für diese gesetzliche Unterhaltungspflicht."
      duty (subject := f.underlying.id)]

structure Relocation where
  formerPlace : String
  otherPlace : String
  exerciseConfinedToPart : Evidence := .unknown
  otherEquallySuitableForBeneficiary : Evidence := .unknown
  formerEspeciallyBurdensomeForOwner : Evidence := .unknown
  placeOriginallySetByTransaction : Evidence := .unknown
  purportedContractualRestriction : Evidence := .unknown
  deriving Repr

def relocationRules (s : Scope) (r : Relocation) : List (Branch String) :=
  let refs := [relocationSource]
  let status := Guard.all [s.title refs, s.ownerRole refs, s.beneficiaryRole refs]
  let entitlement := Guard.all [status,
    .check "Bisherige und alternative Stelle auf dem dienenden Grundstück sind verschieden und bezeichnet"
      (!r.formerPlace.isEmpty && !r.otherPlace.isEmpty && r.formerPlace != r.otherPlace),
    .fact "Jeweilige Ausübung beschränkt sich auf einen Teil des dienenden Grundstücks"
      r.exerciseConfinedToPart refs,
    .fact "Alternative Stelle auf diesem Grundstück ist für den Berechtigten ebenso geeignet"
      r.otherEquallySuitableForBeneficiary refs,
    .fact "Bisherige Stelle ist für den Eigentümer besonders beschwerlich" r.formerEspeciallyBurdensomeForOwner refs]
  [branch s "1023-demand-relocation" refs
      s!"{s.servientOwner} darf Verlegung von {r.formerPlace} nach {r.otherPlace} verlangen." entitlement,
   branch s "1023-owner-costs-and-advance" [relocationCostSource]
      s!"{s.servientOwner} muss die Kosten dieser Verlegung tragen und vorschießen." entitlement,
   branch s "1023-applies-to-agreed-site" [relocationSource, specifiedSiteSource]
      "Der Anspruch auf Verlegung greift bei dieser rechtsgeschäftlich bestimmten bisherigen Stelle."
      (.all [entitlement, .fact "Bisherige Stelle ist rechtsgeschäftlich bestimmt"
        r.placeOriginallySetByTransaction [specifiedSiteSource]]),
   branch s "1023-transaction-cannot-bar-right" [nonwaivableSource]
      "Eine rechtsgeschäftliche Sperre oder Beschränkung des gesetzlichen Verlegungsrechts greift insoweit nicht."
      (.all [status, .fact "Geprüfte Klausel soll genau dieses Verlegungsrecht ausschließen oder beschränken"
        r.purportedContractualRestriction [nonwaivableSource]])]

inductive ConcurrentRightType where
  | easement | otherRightOfUse | outside | unknown | disputed
  deriving Repr

inductive Ranking where
  | same | different | unknown | disputed
  deriving Repr

structure ConcurrentUse where
  otherRight : String
  otherHolder : String
  otherParcel : String
  kind : ConcurrentRightType
  rightInForce : Evidence := .unknown
  cannotFullyCoexist : Evidence := .unknown
  ranking : Ranking := .unknown
  requester : String
  deriving Repr

def sharedUseRule (s : Scope) (c : ConcurrentUse) : Branch String :=
  let refs := [equalRankingSource]
  let role := match c.kind with
    | .easement | .otherRightOfUse => .yes | .outside => .no | .unknown => .unknown | .disputed => .disputed
  let rank := match c.ranking with
    | .same => .yes | .different => .no | .unknown => .unknown | .disputed => .disputed
  branch s "1024-demand-equitable-use-arrangement" refs
    s!"{c.requester} kann eine den Interessen aller Berechtigten nach billigem Ermessen entsprechende Regelung verlangen."
    (.all [s.title refs, s.beneficiaryRole refs,
      .check "Anderes Recht besteht auf demselben dienenden Grundstück und ist unterscheidbar"
        (c.otherParcel == s.servient.id && !c.otherRight.isEmpty && c.otherRight != s.slice.right),
      .fact "Das andere Recht ist eine Grunddienstbarkeit oder ein sonstiges Nutzungsrecht" role refs,
      .fact "Der bezeichnete Inhaber des anderen Rechts ist dazu berechtigt" c.rightInForce refs,
      .check "Anspruchsteller ist einer der Berechtigten"
        (!c.otherHolder.isEmpty && (c.requester == s.beneficiary || c.requester == c.otherHolder)),
      .fact "Beide Rechte können nebeneinander nicht oder nicht vollständig ausgeübt werden" c.cannotFullyCoexist refs,
      .fact "Die konkurrierenden Rechte haben gleichen Rang" rank refs])

structure ParcelPart where
  land : Possession.Thing
  advantageFromEasement : Evidence := .unknown
  whollyOutsideExerciseArea : Evidence := .unknown
  deriving Repr

structure Division where
  divided : String
  atTime : Observation := .unknown
  legallyEffective : Evidence := .unknown
  parts : List ParcelPart
  partsRecordedCompletely : Evidence := .unknown
  deriving Repr

private def Division.valid (s : Scope) (d : Division) (expected : Possession.Thing) (refs : List String) : Guard :=
  let keys := d.parts.map (·.land.id)
  .all [s.title refs, .check "Teilung betrifft das für diese Frage bezeichnete Grundstück" (d.divided == expected.id),
    d.atTime.seen s.asOf "Teilung des bezeichneten Grundstücks" refs,
    .fact "Rechtlich wirksame Grundstücksteilung ist eingetreten" d.legallyEffective refs,
    .check "Die Teilgrundstücke sind voneinander und vom Ausgangsgrundstück unterscheidbar"
      (decide keys.Nodup && !(keys.contains d.divided)),
    Guard.all (d.parts.map fun p => .all [p.land.identified, p.land.isKind .land useSource])]

private def advantage (p : ParcelPart) (refs : List String) : Guard :=
  .fact s!"Dieser Grunddienstbarkeit kommt ein Vorteil für die Benutzung von {p.land.id} zu"
    p.advantageFromEasement refs

structure ExerciseAfterDivision where
  meaningRemainsDoubtful : Evidence := .unknown
  moreBurdensomeForServientOwner : Evidence := .unknown
  deriving Repr

def dominantDivisionRules (s : Scope) (d : Division) (e : ExerciseAfterDivision) : List (Branch String) :=
  let refs := [dominantContinuesSource, oneBenefitedSource]
  let base := d.valid s s.dominant refs
  let testedAll := complete d.partsRecordedCompletely "Sämtliche wirksam entstandenen Teilgrundstücke sind erfasst" refs
  let uniqueAdvantage (q : ParcelPart) := Guard.all [testedAll, advantage q refs,
    Guard.all ((d.parts.filter fun p => p.land.id != q.land.id).map fun p => .deny (advantage p refs))]
  let doubtSource := [dominantDoubtSource]
  let doubt := Guard.fact "Ausübungsinhalt bleibt nach der maßgeblichen Auslegung im Zweifel"
    e.meaningRemainsDoubtful doubtSource
  let burden := Guard.fact "Geprüfte Ausübungsweise belastet den Eigentümer stärker als vor der Teilung"
    e.moreBurdensomeForServientOwner doubtSource
  d.parts.flatMap fun p =>
    let subject := s.slice.label ++ " für " ++ p.land.id
    let onlyAnother := Guard.any ((d.parts.filter fun q => p.land.id != q.land.id).map uniqueAdvantage)
    let remaining := Guard.all [base, .any [advantage p refs,
      .all [.deny onlyAnother, .fact "Fortbestand bei fehlendem oder offenem Vorteil dieses Teils ist gesondert zu beurteilen"
        .unknown refs]]]
    let doubtLimit := Guard.all [remaining, s.ownerRole doubtSource, doubt]
    [branch s "1025-continues-for-dominant-part" [dominantContinuesSource]
        s!"Die Dienstbarkeit besteht zugunsten des bezeichneten Teilgrundstücks {p.land.id} fort."
        remaining d.atTime subject,
     branch s "1025-other-sole-benefited-part-extinguishes" [oneBenefitedSource]
        s!"Die Dienstbarkeit erlischt für {p.land.id}, weil nur ein anderer Teil von ihr profitiert."
        (.all [base, onlyAnother]) d.atTime subject,
     branch s "1025-doubt-limits-exercise" doubtSource
        "Im Zweifel ist die Ausübung nur ohne erhöhte Belastung des Eigentümers zulässig."
        doubtLimit d.atTime subject,
     branch s "1025-proposed-use-exceeds-doubt-limit" doubtSource
        "Die stärker belastende bezeichnete Ausübungsweise überschreitet die gesetzliche Zweifelsgrenze."
        (.all [doubtLimit, burden]) d.atTime subject]

def servientDivisionRules (s : Scope) (d : Division) (confined : Evidence) : List (Branch String) :=
  let refs := [servientDivisionSource]
  let base := Guard.all [d.valid s s.servient refs,
    .fact "Die Ausübung ist auf einen bestimmten Teil des dienenden Grundstücks beschränkt" confined refs]
  d.parts.map fun p => branch s "1026-part-freed" refs
      s!"{p.land.id} wird frei, weil es vollständig außerhalb des Bereichs der Ausübung liegt."
      (.all [base, .fact "Das ganze Teilgrundstück liegt außerhalb des Ausübungsbereichs"
        p.whollyOutsideExerciseArea refs]) d.atTime (s.slice.label ++ " auf " ++ p.land.id)

structure Interference where
  slice : Slice
  actor : String
  event : Observation := .unknown
  legallyImpairingThisRight : Evidence := .unknown
  actorResponsible : Evidence := .unknown
  interferencePersists : Evidence := .unknown
  furtherInterferenceFeared : Evidence := .unknown
  tolerationDuty : Evidence := .unknown
  deriving Repr

private def Interference.base (s : Scope) (i : Interference) (refs : List String) : Guard := .all [
  s.title refs, s.beneficiaryRole refs,
  .check "Beeinträchtigung betrifft diesen Rechtsumfang und einen konkret bezeichneten Störer"
    (s.slice == i.slice && !i.actor.isEmpty && i.actor != s.beneficiary),
  i.event.seen s.asOf "Beeinträchtigung der Grunddienstbarkeit" refs,
  .fact "Die bezeichnete Handlung beeinträchtigt die Ausübung genau dieser Dienstbarkeit"
    i.legallyImpairingThisRight refs,
  .fact "Anspruchsgegner ist Störer für diese Beeinträchtigung" i.actorResponsible refs]

def impairmentRules (s : Scope) (i : Interference) : List (Branch String) :=
  let refs := [impairmentSource]
  let base := i.base s refs
  let tolerate := Guard.fact "Berechtigter muss die konkrete Einwirkung dulden" i.tolerationDuty refs
  [branch s "1027-removal" refs
      s!"{s.beneficiary} kann vom Störer {i.actor} die Beseitigung der fortdauernden Beeinträchtigung verlangen."
      (.all [base, .deny tolerate,
        .fact "Die Beeinträchtigung dauert fort und ist beseitigungsfähig" i.interferencePersists refs]) i.event,
   branch s "1027-injunction" refs
      s!"{s.beneficiary} kann von {i.actor} die Unterlassung weiterer zu besorgender Beeinträchtigungen verlangen."
      (.all [base, .deny tolerate,
        .fact "Weitere Beeinträchtigungen sind zu besorgen" i.furtherInterferenceFeared refs]) i.event,
   branch s "1027-toleration-bars-1004" refs
      "Die festgestellte Duldungspflicht schließt die entsprechenden Rechte aus § 1004 für diese Einwirkung aus."
      (.all [base, tolerate]) i.event]

structure RemovalClaim where
  id : String
  scope : Slice
  creditor : String
  debtor : String
  deriving BEq, Repr

structure StructureLimitation where
  interference : Interference
  structureName : String
  siteParcel : String
  constructed : Observation := .unknown
  qualifiesAsStructure : Evidence := .unknown
  causedInterferenceAndRemovalClaim : Evidence := .unknown
  claim : RemovalClaim
  limitationOccurred : Observation := .unknown
  limitationFor : RemovalClaim
  legalLimitationEstablished : Evidence := .unknown
  scopeExamined : Slice
  scopeWithinPreexistingRight : Evidence := .unknown
  continuedExistenceContradictsScope : Evidence := .unknown
  deriving Repr

def structureLimitationRules (s : Scope) (f : StructureLimitation) : List (Branch String) :=
  let refs := [limitationSource]
  let expiryRefs := [limitationSource, extinctSource]
  let claimant := f.interference
  let base := Guard.all [claimant.base s refs,
    .check "Anlage bezeichnet und auf dem dienenden Grundstück errichtet"
      (!f.structureName.isEmpty && f.siteParcel == s.servient.id),
    f.constructed.seen s.asOf "Errichtung der bezeichneten Anlage" refs,
    ordered f.constructed claimant.event false refs,
    .fact "Der Gegenstand ist als Anlage im Sinne dieser Vorschrift eingeordnet" f.qualifiesAsStructure refs,
    .check "Der Beseitigungsanspruch betrifft Umfang und Beteiligte der Beeinträchtigung"
      (!f.claim.id.isEmpty && f.claim.scope == s.slice && f.claim.creditor == s.beneficiary && f.claim.debtor == claimant.actor),
    .deny (.fact "Für die durch die Anlage verursachte Beeinträchtigung besteht eine Duldungspflicht"
      claimant.tolerationDuty refs),
    .fact "Alle Voraussetzungen des Beseitigungsanspruchs infolge der Errichtung dieser Anlage sind festgestellt"
      f.causedInterferenceAndRemovalClaim refs]
  let limitation := Guard.all [base,
    .check "Festgestellte Verjährung betrifft denselben Beseitigungsanspruch" (f.limitationFor == f.claim),
    f.limitationOccurred.seen s.asOf "Eintritt der Verjährung des konkreten Beseitigungsanspruchs" expiryRefs,
    ordered claimant.event f.limitationOccurred true expiryRefs,
    .fact "Verjährung ist einschließlich der einschlägigen Zeitregeln festgestellt"
      f.legalLimitationEstablished expiryRefs]
  let extent := Guard.all [limitation,
    .check "Geprüfter Erlöschensausschnitt gehört zur selben Dienstbarkeit und ist konkret bezeichnet"
      (f.scopeExamined.right == s.slice.right && !f.scopeExamined.extent.isEmpty),
    .fact "Der bewertete Ausschnitt gehört zum bisherigen Inhalt der konkreten Dienstbarkeit"
      f.scopeWithinPreexistingRight expiryRefs]
  let incompatible := Guard.fact "Fortbestand der Anlage steht mit genau diesem Ausschnitt der Dienstbarkeit in Widerspruch"
    f.continuedExistenceContradictsScope expiryRefs
  let extinct := Guard.all [extent, incompatible]
  [branch s "1028-removal-claim-limit-able" refs
      "Der Beseitigungsanspruch wegen dieser Anlage unterliegt auch bei eingetragener Dienstbarkeit der Verjährung."
      base claimant.event f.claim.id,
   branch s "1028-extinguishes-incompatible-scope" expiryRefs
      "Mit der Verjährung erlischt die Dienstbarkeit im nachgewiesenen unvereinbaren Ausschnitt."
      extinct f.limitationOccurred f.scopeExamined.label,
   branch s "1028-compatible-scope-unaffected" [extinctSource]
      "Der Ausschnitt liegt außerhalb des durch diese Verjährung bewirkten Erlöschens."
      (.all [extent, .deny incompatible]) f.limitationOccurred f.scopeExamined.label,
   branch s "1028-no-public-faith-for-extinction" [noRelianceSource]
      "Für dieses Erlöschen greift § 892 BGB über den öffentlichen Glauben des Grundbuchs nicht."
      extinct f.limitationOccurred f.scopeExamined.label]

inductive PriorYearWindow where
  | established (disturbance : Moment) (lowerBoundary : Moment) (includeBoundary : Bool)
  | unknown | disputed
  deriving Repr

structure ExerciseRecord where
  relatedScope : Slice
  whenExercised : Observation := .unknown
  legallyRelevantExercise : Evidence := .unknown
  deriving Repr

structure PossessoryDisturbance where
  scope : Slice
  holder : String
  dominantParcelInRegister : String
  incident : Observation := .unknown
  registeredAtIncidentForDominantOwner : Evidence := .unknown
  holderPossessedDominantAtIncident : Evidence := .unknown
  exerciseInterferedWith : Evidence := .unknown
  precedingYear : PriorYearWindow := .unknown
  relevantExercises : List ExerciseRecord := []
  exerciseRecordsComplete : Evidence := .unknown
  deriving Repr

private def exactSameMoment (earlier later : Moment) : Bool :=
  earlier.noLaterThan later && later.noLaterThan earlier

private def ExerciseRecord.guard (s : Scope) (p : PossessoryDisturbance) (r : ExerciseRecord) : Guard :=
  let refs := [protectionSource]
  let window := match p.precedingYear, p.incident, r.whenExercised with
    | .disputed, _, _ | _, .disputed, _ | _, _, .disputed => .fact "Zeitgrenze oder Ausübung streitig" .disputed refs
    | .established scopedIncident lower included, .occurred actualIncident, .occurred exercise => .all [
        .check "Rechtlich bestimmte Jahresgrenze gehört zur bezeichneten Störung"
          (exactSameMoment scopedIncident actualIncident && strictlyBefore lower actualIncident),
        .fact s!"Rechtlich bestimmte Untergrenze am {lower.display} mit Einschluss {included}" .yes refs,
        .check "Ausübung liegt im rechtlich bestimmten letzten Jahr und vor der Störung"
          ((if included then lower.noLaterThan exercise else strictlyBefore lower exercise) &&
            strictlyBefore exercise actualIncident)]
    | _, _, .absent => .fact "Vorgegebener Ausübungsvorgang fand statt" .no refs
    | _, _, _ => .fact "Zeitliche Einordnung der Ausübung in das rechtlich bestimmte letzte Jahr" .unknown refs
  .all [.check "Ausgeübt wurde derselbe Rechtsumfang, in dem die Störung vorliegt" (r.relatedScope == p.scope),
    .fact "Der Vorgang ist eine rechtlich zugeordnete Ausübung des betroffenen Rechtsumfangs"
      r.legallyRelevantExercise refs,
    r.whenExercised.seen s.asOf "Ausübung der eingetragenen Grunddienstbarkeit" refs, window]

def possessoryScope (s : Scope) (p : PossessoryDisturbance) : Guard :=
  let refs := [protectionSource]
  let missing := Guard.all [
    .deny (.fact "Maßgebliche Ausübungsakte sind vollständig erfasst" p.exerciseRecordsComplete refs),
    .fact "Weitere Ausübung im maßgeblichen Vorjahr ist zu klären" .unknown refs]
  .all [s.land refs, s.beneficiaryRole refs,
    .check "Grundbucheintragung und Störung sind derselben Dienstbarkeit und dem herrschenden Grundstück zugeordnet"
      (p.scope == s.slice && p.dominantParcelInRegister == s.dominant.id),
    .check "Schutzsuchender Besitzer ist bezeichnet" !p.holder.isEmpty,
    p.incident.seen s.asOf "Störung der Rechtsausübung" refs,
    .fact "Grundbucheintrag begünstigte den Eigentümer des herrschenden Grundstücks im Störungszeitpunkt"
      p.registeredAtIncidentForDominantOwner refs,
    .fact "Betroffene Person besaß im Störungszeitpunkt das herrschende Grundstück"
      p.holderPossessedDominantAtIncident refs,
    .fact "Die Störung betrifft die Ausübung des bezeichneten Rechtsumfangs" p.exerciseInterferedWith refs,
    .any (missing :: p.relevantExercises.map (ExerciseRecord.guard s p))]

structure PossessoryBridge where
  scope : Slice
  adaptedForThisInterference : Evidence := .unknown
  facts : Possession.ExtinctionFacts
  deriving Repr

def possessoryRules (s : Scope) (p : PossessoryDisturbance)
    (bridge : Option PossessoryBridge := none) : List (Branch String) :=
  let refs := [protectionSource]
  let base := possessoryScope s p
  let gate := branch s "1029-corresponding-possession-protection" refs
    s!"Auf die Störung der Rechtsausübung von {p.holder} sind die Besitzschutzvorschriften entsprechend anzuwenden."
    base p.incident
  match bridge with
  | none => [gate]
  | some continuation =>
    let incident := { continuation.facts.protection.incident with asOf := s.asOf }
    let facts := { continuation.facts with protection := { continuation.facts.protection with incident := incident } }
    let sameEvent := Guard.fact "Anschlussakte betrifft den konkreten Störungszeitpunkt" (match p.incident, incident.event with
      | .occurred a, .occurred b => if exactSameMoment a b then .yes else .no
      | .disputed, _ | _, .disputed => .disputed | _, _ => .unknown) refs
    let remedy := facts.remedy
    let adapted := Guard.all [base, sameEvent,
      .check "Besitzschutzakte gehört zu demselben Ausschnitt, Grundstück und Besitzer"
        (continuation.scope == p.scope && incident.thing.id == s.dominant.id && incident.holder == p.holder),
      .fact "Merkmale der Besitzschutzakte sind rechtlich auf die Störung der Rechtsausübung übertragen"
        continuation.adaptedForThisInterference refs,
      match remedy with | .removal | .injunction => .top
                        | .restitution => .fact "Entsprechende Besitzwiedereinräumung ist hier gesondert zu prüfen" .unknown refs]
    let origin := Possession.remedyOriginRule facts.protection remedy
    let remaining := Possession.persistingClaimRule facts
    let lapse := Possession.extByYearRule facts
    let judgment := Possession.extByJudgmentRule facts
    [gate, branch s "1029-analogous-possessory-remedy-origin" refs
      s!"Die entsprechend geprüften Grundvoraussetzungen für {remedy.label} liegen vor."
      (.all [adapted, origin.guard]) p.incident,
     branch s "1029-analogous-possessory-remedy-persists" refs
      s!"Der entsprechend geprüfte Besitzschutzanspruch auf {remedy.label} besteht in der Fallakte fort."
      (.all [adapted, remaining.guard]),
     branch s "1029-analogous-possessory-remedy-lapses" refs
      "Dieser entsprechend begründete Besitzschutzanspruch erlischt mit Jahresablauf ohne fristwahrende Klage."
      (.all [adapted, lapse.guard]),
     branch s "1029-analogous-possessory-remedy-lapses-by-judgment" refs
      "Das rechtskräftige Urteil zum entsprechenden Besitzstand lässt diesen Besitzschutzanspruch erlöschen."
      (.all [adapted, judgment.guard])]

private def has (branches : List (Branch α)) (id : String) : Bool :=
  branches.any fun b => b.id == id && b.supported

private def openBy (branches : List (Branch α)) (id : String) : Bool :=
  branches.any fun b => b.id == id && !b.supported && !(Guard.deny b.guard).established

private def hasFor (branches : List (Branch α)) (id subject : String) : Bool :=
  branches.any fun b => b.id == id && b.subject == subject && b.supported

private def day (year : Std.Time.Year.Offset) (month : Std.Time.Month.Ordinal)
    (ordinal : Std.Time.Day.Ordinal) : Moment :=
  ⟨Std.Time.PlainDate.ofYearMonthDayClip year month ordinal, 0⟩

private def jan := day 2026 1 4
private def feb := day 2026 2 4
private def wallBuilt := day 2022 6 4
private def ordinaryLimitationEnd := day 2026 1 1
private def beforeLimitation := day 2025 12 31
private def review := day 2026 4 5
private def scope : Scope :=
  ⟨⟨"GD-1", "Wegstrecke im Hof"⟩, ⟨"G 117", .land⟩, ⟨"G 119", .land⟩,
    "Ada", "Bora", review, .yes, .yes, .yes, .yes⟩

private def pathUse : Delimitation := ⟨.useInSpecifiedRespects "Zugang zum Betriebshof" .yes, .yes, .yes, .yes⟩
private def buildingBar : Delimitation := { pathUse with proposed := .prohibitSpecifiedActions "Bebauung des Grenzstreifens" .yes }
private def ownershipBar : Delimitation := { pathUse with
  proposed := .excludeExerciseOfRight "Bezeichnetes Eigentümerrecht gegenüber G 117" .yes }
private def exercise : Exercise := ⟨scope.beneficiary, .occurred jan, .yes⟩
private def driveway : Facility := ⟨"Hofzufahrt Z", scope.servient.id, .yes, .yes, .yes, .yes⟩
private def ownerTerms : MaintenanceTerms := ⟨driveway, .no, .no, .yes, .no⟩
private def coUseTerms : MaintenanceTerms := ⟨driveway, .yes, .yes, .no, .yes⟩
private def support : StructuralSupport :=
  ⟨{ driveway with id := "Tragende Halle H" }, "Baulicher Steg S", .yes, .no⟩
private def relocation : Relocation := ⟨"Westlicher Hofstreifen", "Ostseite desselben Hofs", .yes, .yes, .yes, .yes, .yes⟩
private def sharedUse : ConcurrentUse :=
  ⟨"Nutzungsrecht N", "Chi", scope.servient.id, .otherRightOfUse, .yes, .yes, .same, "Chi"⟩

private def firstPart : ParcelPart := ⟨⟨"G 117a", .land⟩, .yes, .unknown⟩
private def secondPart : ParcelPart := ⟨⟨"G 117b", .land⟩, .no, .unknown⟩
private def splitDominant : Division := ⟨scope.dominant.id, .occurred feb, .yes, [firstPart, secondPart], .yes⟩
private def splitBothBenefit : Division := { splitDominant with
  parts := [firstPart, { secondPart with advantageFromEasement := .yes }] }
private def splitAdvantageOpen : Division := { splitDominant with
  parts := [firstPart, { secondPart with advantageFromEasement := .unknown }] }
private def splitMixedMultiple : Division := { splitBothBenefit with
  parts := splitBothBenefit.parts ++ [{ secondPart with land := ⟨"G 117c", .land⟩ }] }
private def carTraffic : ExerciseAfterDivision := ⟨.yes, .yes⟩

private def insidePart : ParcelPart := ⟨⟨"G 119a", .land⟩, .unknown, .no⟩
private def outsidePart : ParcelPart := ⟨⟨"G 119b", .land⟩, .unknown, .yes⟩
private def splitServient : Division :=
  ⟨scope.servient.id, .occurred feb, .yes, [insidePart, outsidePart], .yes⟩

private def wall : Interference := ⟨scope.slice, "Dara", .occurred jan, .yes, .yes, .yes, .no, .no⟩
private def wallClaim : RemovalClaim := ⟨"Beseitigungsanspruch W", scope.slice, scope.beneficiary, wall.actor⟩
private def construction : StructureLimitation :=
  ⟨{ wall with event := .occurred wallBuilt }, "Mauer W", scope.servient.id, .occurred wallBuilt, .yes, .yes, wallClaim,
    .occurred ordinaryLimitationEnd, wallClaim, .yes, ⟨scope.slice.right, "Östliche Engstelle"⟩, .yes, .yes⟩

private def oldYearStart : Moment := day 2025 2 4
private def beforeYear : Moment := day 2025 2 3
private def priorUse : ExerciseRecord := ⟨scope.slice, .occurred jan, .yes⟩
private def interrupt : PossessoryDisturbance :=
  ⟨scope.slice, "Elif", scope.dominant.id, .occurred feb, .yes, .yes, .yes,
    .established feb oldYearStart true, [priorUse], .yes⟩
private def possessoryIncident : Possession.Interference :=
  ⟨scope.dominant, "Elif", "Dara", scope.asOf, .occurred feb, .disturbance, .yes, .no, .no, .no⟩
private def expiredSuitFacts : Possession.ExtinctionFacts := {
  protection := {
    incident := possessoryIncident
    disturbancePersists := .yes
    ownPriorPossession := { defectRelation := .anotherPerson, faultyAgainstThisPerson := .no } }
  remedy := .removal
  claim := "Possessorischer Anspruch E"
  annualEnd := .determined (day 2027 2 4).day .yes
  suitsHistoryComplete := .yes
  judgmentsHistoryComplete := .yes }
private def bridge : PossessoryBridge := ⟨scope.slice, .yes, expiredSuitFacts⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem contentTypesAndAdvantageLimitsChecked :
    has (contentRules scope pathUse) "1018-statutory-content-type" = true ∧
    has (contentRules scope buildingBar) "1018-statutory-content-type" = true ∧
    has (contentRules scope ownershipBar) "1018-statutory-content-type" = true ∧
    has (contentRules scope { pathUse with benefitToUseOfLand := .no }) "1019-no-land-use-benefit" = true ∧
    has (contentRules scope { pathUse with benefitToUseOfLand := .no }) "1019-content-within-limit" = false ∧
    has (contentRules scope { pathUse with staysWithinBenefit := .no }) "1019-content-exceeds-limit" = true ∧
    openBy (contentRules scope { pathUse with benefitToUseOfLand := .unknown }) "1019-content-within-limit" = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem exerciseAndMaintenanceHaveSeparatePersonsAndScope :
    has (exerciseRules scope exercise driveway) "1020-careful-exercise" = true ∧
    has (exerciseRules scope exercise driveway) "1020-holder-maintains" = true ∧
    openBy (exerciseRules scope exercise { driveway with ownerInterestRequires := .unknown }) "1020-holder-maintains" = true ∧
    has (agreedMaintenanceRules scope ownerTerms) "1021-owner-duty-real-burden" = true ∧
    has (agreedMaintenanceRules scope coUseTerms) "1021-beneficiary-duty-real-burden" = true ∧
    has (agreedMaintenanceRules scope { coUseTerms with ownerCoUse := .no }) "1021-agreed-beneficiary-duty" = false ∧
    has (structuralMaintenanceRules scope support) "1022-support-real-burden" = true ∧
    has (structuralMaintenanceRules scope { support with otherEffectiveArrangement := .yes }) "1022-other-arrangement" = true ∧
    has (structuralMaintenanceRules scope { support with otherEffectiveArrangement := .yes }) "1022-owner-maintains-support" = false := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem relocationAndConcurrentRightsRequireTheirOwnFacts :
    has (relocationRules scope relocation) "1023-applies-to-agreed-site" = true ∧
    has (relocationRules scope relocation) "1023-owner-costs-and-advance" = true ∧
    has (relocationRules scope relocation) "1023-transaction-cannot-bar-right" = true ∧
    has (relocationRules scope { relocation with otherEquallySuitableForBeneficiary := .no }) "1023-demand-relocation" = false ∧
    (sharedUseRule scope sharedUse).supported = true ∧
    (sharedUseRule scope { sharedUse with ranking := .different }).supported = false ∧
    (sharedUseRule scope { sharedUse with requester := "Unbeteiligte" }).supported = false := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem subdivisionsPreserveOrReleaseTheirOwnParcels :
    hasFor (dominantDivisionRules scope splitDominant carTraffic) "1025-continues-for-dominant-part"
      (scope.slice.label ++ " für " ++ firstPart.land.id) = true ∧
    hasFor (dominantDivisionRules scope splitDominant carTraffic) "1025-other-sole-benefited-part-extinguishes"
      (scope.slice.label ++ " für " ++ secondPart.land.id) = true ∧
    hasFor (dominantDivisionRules scope splitDominant carTraffic) "1025-continues-for-dominant-part"
      (scope.slice.label ++ " für " ++ secondPart.land.id) = false ∧
    openBy (dominantDivisionRules scope splitAdvantageOpen carTraffic) "1025-other-sole-benefited-part-extinguishes" = true ∧
    has (dominantDivisionRules scope splitBothBenefit carTraffic) "1025-proposed-use-exceeds-doubt-limit" = true ∧
    hasFor (servientDivisionRules scope splitServient .yes) "1026-part-freed"
      (scope.slice.label ++ " auf " ++ outsidePart.land.id) = true ∧
    hasFor (servientDivisionRules scope splitServient .yes) "1026-part-freed"
      (scope.slice.label ++ " auf " ++ insidePart.land.id) = false := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem correspondingRemovalAndInjunctionRemainDifferent :
    has (impairmentRules scope wall) "1027-removal" = true ∧
    has (impairmentRules scope wall) "1027-injunction" = false ∧
    has (impairmentRules scope { wall with interferencePersists := .no, furtherInterferenceFeared := .yes })
      "1027-injunction" = true ∧
    has (impairmentRules scope { wall with tolerationDuty := .yes }) "1027-toleration-bars-1004" = true ∧
    has (impairmentRules scope { wall with tolerationDuty := .yes }) "1027-removal" = false := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem extinctionNeedsSpecificLimitationAndIncompatibleScope :
    has (structureLimitationRules scope construction) "1028-removal-claim-limit-able" = true ∧
    has (structureLimitationRules scope construction) "1028-extinguishes-incompatible-scope" = true ∧
    has (structureLimitationRules scope construction) "1028-no-public-faith-for-extinction" = true ∧
    has (structureLimitationRules { scope with asOf := beforeLimitation } construction) "1028-extinguishes-incompatible-scope" = false ∧
    has (structureLimitationRules scope { construction with limitationFor := { wallClaim with id := "Anspruch X" } })
      "1028-extinguishes-incompatible-scope" = false ∧
    has (structureLimitationRules scope { construction with
      scopeExamined := ⟨scope.slice.right, "Freie Weststrecke"⟩, continuedExistenceContradictsScope := .no })
      "1028-compatible-scope-unaffected" = true ∧
    has (structureLimitationRules scope { construction with
      scopeExamined := ⟨scope.slice.right, "Freie Weststrecke"⟩, continuedExistenceContradictsScope := .no })
      "1028-no-public-faith-for-extinction" = false := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem possessoryProtectionNeedsRegisteredRightAndMatchingPastExercise :
    has (possessoryRules scope interrupt) "1029-corresponding-possession-protection" = true ∧
    has (possessoryRules scope { interrupt with dominantParcelInRegister := "Anderes Grundstück" })
      "1029-corresponding-possession-protection" = false ∧
    has (possessoryRules scope { interrupt with registeredAtIncidentForDominantOwner := .no })
      "1029-corresponding-possession-protection" = false ∧
    has (possessoryRules scope { interrupt with relevantExercises := [{ priorUse with whenExercised := .occurred beforeYear }] })
      "1029-corresponding-possession-protection" = false ∧
    has (possessoryRules scope { interrupt with relevantExercises := [{ priorUse with whenExercised := .occurred oldYearStart }] })
      "1029-corresponding-possession-protection" = true ∧
    openBy (possessoryRules scope { interrupt with relevantExercises := [], exerciseRecordsComplete := .no })
      "1029-corresponding-possession-protection" = true ∧
    has (possessoryRules scope interrupt bridge) "1029-analogous-possessory-remedy-persists" = true ∧
    has (possessoryRules { scope with asOf := day 2027 2 5 } interrupt bridge)
      "1029-analogous-possessory-remedy-lapses" = true ∧
    has (possessoryRules scope interrupt (some { bridge with adaptedForThisInterference := .no }))
      "1029-analogous-possessory-remedy-persists" = false := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem onePastExerciseSufficesEvenWithIncompleteSurvey (completeness : Evidence) :
    (possessoryScope scope { interrupt with exerciseRecordsComplete := completeness }).established = true := by
  cases completeness <;> decide

private def demo (id description : String) (s : Scope) (findings : List (Branch String))
    (premises : List Premise := []) (issues : List String := []) : PackageCase :=
  { id, description, findings, asOf := s.asOf.tick?, premises, issues }

private def wallRegistered : Premise :=
  ⟨"Die Grunddienstbarkeit wurde vor der Errichtung der Mauer im Grundbuch eingetragen", .yes, .casePremise, [limitationSource]⟩

private def recentUseOnly : Interference := { wall with interferencePersists := .no, furtherInterferenceFeared := .yes }

private def westernConstructionScope : StructureLimitation := { construction with
  scopeExamined := ⟨scope.slice.right, "Freie Weststrecke"⟩, continuedExistenceContradictsScope := .no }

def package : Package where
  id := "land-easements"
  title := "Grunddienstbarkeiten nach §§ 1018–1029 BGB"
  cases := [
    demo "D-1018-LIMITED-USE" "Ein beschränktes Benutzungsrecht am Nachbargrundstück ist einem anderen Grundstück zugeordnet." scope
      (contentRules scope pathUse),
    demo "D-1018-BUILDING-PROHIBITION" "Bezeichnete Bebauung auf dem dienenden Grundstück soll dinglich untersagt werden." scope
      (contentRules scope buildingBar),
    demo "D-1018-OWNER-RIGHT" "Die Belastung betrifft die Ausübung genau eines aus dem Eigentum am dienenden Grundstück gegenüber dem anderen Grundstück folgenden Rechts." scope
      (contentRules scope ownershipBar),
    demo "D-1018-PERSONAL" "Aus der geprüften Bestimmung soll allein eine bestimmte Person unabhängig vom jeweiligen Grundstückseigentum berechtigt sein." scope
      (contentRules scope { pathUse with attachesToDominantOwnership := .no }),
    demo "D-1019-NO-LAND-BENEFIT" "Die bezeichnete Belastung bietet für die Benutzung des herrschenden Grundstücks keinen Vorteil." scope
      (contentRules scope { pathUse with benefitToUseOfLand := .no }),
    demo "D-1019-OVERBROAD" "Der Grundstücksvorteil ist belegt. Ein Teil der begehrten Belastung reicht darüber hinaus." scope
      (contentRules scope { pathUse with staysWithinBenefit := .no }),
    demo "D-1019-OPEN" "Die Benutzungsart ist bestimmt. Ob sie der Grundstücksnutzung einen Vorteil bringt, bedarf weiterer Feststellungen." scope
      (contentRules scope { pathUse with benefitToUseOfLand := .unknown }),
    demo "D-1020-USE-AND-MAINTENANCE" "Ada übt die Dienstbarkeit aus und hält die für Bora instandhaltungsbedürftige Zufahrt." scope
      (exerciseRules scope exercise driveway),
    demo "D-1020-MAINTENANCE-OPEN" "Die Anlage wird vom Berechtigten gehalten. Der erforderliche Umfang aus Eigentümerinteresse ist offen." scope
      (exerciseRules scope exercise { driveway with ownerInterestRequires := .unknown }),
    demo "D-1021-AGREED-OWNER-DUTY" "Der gesetzliche Umfang und eine wirksame Unterhaltungspflicht der Eigentümerin des dienenden Grundstücks stehen fest." scope
      (agreedMaintenanceRules scope ownerTerms),
    demo "D-1021-AGREED-CO-USER" "Eine wirksame Bestimmung verpflichtet den Berechtigten zur für das Mitbenutzungsrecht der Eigentümerin erforderlichen Unterhaltung." scope
      (agreedMaintenanceRules scope coUseTerms),
    demo "D-1021-NO-CO-USE-RIGHT" "Tatsächliche Mitnutzung ist beschrieben. Ein Recht zur Mitbenutzung ist ausdrücklich ausgeschlossen." scope
      (agreedMaintenanceRules scope { coUseTerms with ownerCoUse := .no }),
    demo "D-1022-STRUCTURAL-SUPPORT" "Ein Steg darf auf der Halle des dienenden Grundstücks gehalten werden. Das Erhaltungsinteresse ist belegt und die Parteien haben keine andere wirksame Bestimmung getroffen." scope
      (structuralMaintenanceRules scope support),
    demo "D-1022-OTHER-ARRANGEMENT" "Für die Unterhaltung der tragenden Halle gilt eine wirksame anderweitige Bestimmung." scope
      (structuralMaintenanceRules scope { support with otherEffectiveArrangement := .yes }),
    demo "D-1023-AGREED-PATH-RELOCATION" "Der vertraglich bestimmte alte Weg ist für die Eigentümerin besonders beschwerlich. Der andere Weg ist gleich geeignet. Eine Klausel soll jede Verlegung sperren." scope
      (relocationRules scope relocation),
    demo "D-1023-LESS-SUITABLE" "Die vorgeschlagene Stelle ist für den Berechtigten weniger geeignet." scope
      (relocationRules scope { relocation with otherEquallySuitableForBeneficiary := .no }),
    demo "D-1023-SITE-OPEN" "Ob der alternative Weg ebenso geeignet ist, bleibt offen." scope
      (relocationRules scope { relocation with otherEquallySuitableForBeneficiary := .unknown }),
    demo "D-1024-OTHER-USER-EQUAL-RANK" "Chi kann das gleichrangige Nutzungsrecht neben der Dienstbarkeit nicht vollständig ausüben." scope
      [sharedUseRule scope sharedUse],
    demo "D-1024-HOLDER-EQUAL-RANK" "Ada verlangt von der anderen Seite bei derselben konkreten Kollision eine Regelung. Dort besteht eine weitere Grunddienstbarkeit." scope
      [sharedUseRule scope { sharedUse with kind := .easement, requester := "Ada" }],
    demo "D-1024-DIFFERENT-RANK" "Das andere Nutzungsrecht hat einen festgestellten anderen Rang." scope
      [sharedUseRule scope { sharedUse with ranking := .different }],
    demo "D-1024-COMPATIBLE-USE" "Gleichrangige Rechte können auf demselben Grundstück vollständig nebeneinander ausgeübt werden." scope
      [sharedUseRule scope { sharedUse with cannotFullyCoexist := .no }],
    demo "D-1025-ONE-BENEFITED" "Das herrschende Grundstück wird geteilt. Nur G 117a erhält durch die Wegdienstbarkeit weiter einen Vorteil." scope
      (dominantDivisionRules scope splitDominant carTraffic),
    demo "D-1025-TWO-BENEFITED" "Beide Teile behalten einen Vorteil. Der zulässige Ausübungsinhalt bleibt zweifelhaft. Die geprüfte Fahrweise erhöht die Belastung." scope
      (dominantDivisionRules scope splitBothBenefit carTraffic),
    demo "D-1025-ADVANTAGE-OPEN" "G 117a empfängt nach der Teilung einen Vorteil. Der Vorteil für G 117b ist offen." scope
      (dominantDivisionRules scope splitAdvantageOpen carTraffic),
    demo "D-1025-MIXED-MULTIPLE" "Bei drei Teilen der herrschenden Fläche haben zwei einen Vorteil. Ob der dritte ohne eigenen Vorteil ausscheidet, ist im Zusammenspiel von §§ 1019 und 1025 gesondert zu beurteilen." scope
      (dominantDivisionRules scope splitMixedMultiple carTraffic) []
      ["§ 1025 Satz 2 wird hier für den belegten Vorteil genau eines Teils ausgewertet."],
    demo "D-1025-TERMS-CLEAR" "Die Ausübung ist anhand des konkreten Rechtsinhalts hinreichend bestimmt." scope
      (dominantDivisionRules scope splitBothBenefit { carTraffic with meaningRemainsDoubtful := .no }),
    demo "D-1026-OUTSIDE-AND-INSIDE" "Bei Teilung des dienenden Grundstücks liegt G 119b vollständig außerhalb der Ausübungsfläche. G 119a berührt sie." scope
      (servientDivisionRules scope splitServient .yes),
    demo "D-1026-EXERCISE-AREA-OPEN" "Die Lage von G 119b zur Ausübungsfläche ist offen." scope
      (servientDivisionRules scope { splitServient with
        parts := [insidePart, { outsidePart with whollyOutsideExerciseArea := .unknown }] } .yes),
    demo "D-1027-CONTINUING-IMPAIRMENT" "Eine Mauer beeinträchtigt die Dienstbarkeit fortdauernd und beseitigungsfähig. Weitere Störungen sind ausdrücklich ausgeschlossen." scope
      (impairmentRules scope wall),
    demo "D-1027-FURTHER-IMPAIRMENT" "Das konkret störende Hindernis ist entfernt. Weitere gleichartige Störungen sind zu besorgen." scope
      (impairmentRules scope recentUseOnly),
    demo "D-1027-MUST-TOLERATE" "Für die konkrete fortdauernde Beeinträchtigung ist eine Duldungspflicht belegt." scope
      (impairmentRules scope { wall with tolerationDuty := .yes }),
    demo "D-1028-REGISTERED-PART-EXPIRES" "Die Mauer entstand 2022. Die Verjährung des konkreten Beseitigungsanspruchs ist zum Jahreswechsel 2026 festgestellt. Nur der Bestand in der östlichen Engstelle widerspricht dem Recht." scope
      (structureLimitationRules scope construction) [wallRegistered],
    demo "D-1028-OTHER-PART" "Dieselbe Anlage widerspricht dem bisherigen Inhalt auf der freien Weststrecke nicht." scope
      (structureLimitationRules scope westernConstructionScope) [wallRegistered],
    demo "D-1028-BEFORE-LIMITATION" "Die Mauer und der Beseitigungsanspruch stehen fest. Der Prüfzeitpunkt liegt vor dem Eintritt der Verjährung." { scope with asOf := beforeLimitation }
      (structureLimitationRules { scope with asOf := beforeLimitation } construction) [wallRegistered],
    demo "D-1028-WRONG-CLAIM-LIMITATION" "Die festgestellte Verjährung betrifft einen anderen Anspruch." scope
      (structureLimitationRules scope { construction with limitationFor := { wallClaim with id := "Anspruch X" } }) [wallRegistered],
    demo "D-1028-NO-STRUCTURE" "Der störende Gegenstand ist als bloß vorübergehendes Hindernis außerhalb dieses Anlagentatbestands eingeordnet." scope
      (structureLimitationRules scope { construction with qualifiesAsStructure := .no }),
    demo "D-1029-SINGLE-USE-BEFORE" "Elif besitzt das herrschende Grundstück. Eingetragen ist die Dienstbarkeit für Ada als Eigentümerin. Die erfasste Wegstrecke wurde einmal im letzten Jahr vor der Störung ausgeübt." scope
      (possessoryRules scope interrupt (some bridge)),
    demo "D-1029-REGISTER-BY-PARCEL" "Die Eintragung bezeichnet das herrschende Grundstück. Sie begünstigt den jeweiligen Eigentümer ohne persönliche Namensangabe. Elif besitzt das Grundstück und hat die bezeichnete Wegstrecke im letzten Jahr ausgeübt." scope
      (possessoryRules scope interrupt),
    demo "D-1029-WRONG-DOMINANT-PARCEL" "Die urkundliche Zuordnung im Grundbuch betrifft ein anderes herrschendes Grundstück." scope
      (possessoryRules scope { interrupt with dominantParcelInRegister := "Anderes Grundstück" }),
    demo "D-1029-TOO-OLD" "Die Akte ist vollständig. Die einzige Ausübung liegt vor der rechtlich bestimmten Vorjahresgrenze." scope
      (possessoryRules scope { interrupt with relevantExercises := [{ priorUse with whenExercised := .occurred beforeYear }] }),
    demo "D-1029-EXACT-BOUNDARY" "Die frühere Ausübung liegt auf der ausdrücklich als eingeschlossen festgestellten Vorjahresgrenze." scope
      (possessoryRules scope { interrupt with relevantExercises := [{ priorUse with whenExercised := .occurred oldYearStart }] }),
    demo "D-1029-NO-ENTRY" "Die passende Ausübung und Störung stehen fest. Die Eintragung im Grundbuch fehlt ausdrücklich." scope
      (possessoryRules scope { interrupt with registeredAtIncidentForDominantOwner := .no }),
    demo "D-1029-WRONG-SCOPE" "Der einzige frühere Ausübungsvorgang betrifft einen anderen Rechtsumfang desselben Eintrags." scope
      (possessoryRules scope { interrupt with relevantExercises := [{ priorUse with relatedScope := ⟨scope.slice.right, "Anderer Weg"⟩ }] }),
    demo "D-1029-INCOMPLETE-HISTORY" "Die Akte enthält keine frühere Ausübung und ist ausdrücklich unvollständig." scope
      (possessoryRules scope { interrupt with relevantExercises := [], exerciseRecordsComplete := .no }),
    demo "D-1029-ANALOGY-OPEN" "Die Voraussetzungen der Verweisung sind erfüllt. Die rechtliche Übertragung auf die konkreten Anspruchsmerkmale wird noch beurteilt." scope
      (possessoryRules scope interrupt (some { bridge with adaptedForThisInterference := .unknown })),
    demo "D-1029-POSSESSORY-CLAIM-EXPIRED" "Die Vorjahresausübung trägt die Anspruchsgrundlage. Bei späterer Bewertung ist die eigene Klagefrist des Besitzschutzanspruchs ohne Klage abgelaufen." { scope with asOf := day 2027 2 5 }
      (possessoryRules { scope with asOf := day 2027 2 5 } interrupt (some bridge))]

end GermanLegalLean.BGB.LandEasements
