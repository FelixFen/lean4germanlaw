import GermanLegalLean.Statutes.BGB.Package
import Std.Internal.Rat

namespace GermanLegalLean.BGB.IntestateSuccession

open Std.Internal (Rat mkRat)

private def universalId := "bgb.1922.1.1.universal-succession"
private def coheirId := "bgb.1922.2.1.coheir-share"
private def livingId := "bgb.1923.1.1.alive-at-death"
private def conceivedId := "bgb.1923.2.1.conceived-before-death"
private def firstId := "bgb.1924.1.1.descendants"
private def representationId := "bgb.1924.2.1.living-descendant-representation"
private def substitutionId := "bgb.1924.3.1.substitution-by-stem"
private def equalChildrenId := "bgb.1924.4.1.equal-child-stems"
private def secondId := "bgb.1925.1.1.parents-and-descendants"
private def bothParentsId := "bgb.1925.2.1.living-parents"
private def parentSubstitutionId := "bgb.1925.3.1.parent-substitution"
private def soleParentId := "bgb.1925.3.2.sole-surviving-parent"
private def adoptionId := "bgb.1925.4.1.adoption-exclusion"
private def thirdId := "bgb.1926.1.1.grandparents-and-descendants"
private def allGrandparentsId := "bgb.1926.2.1.all-grandparents-alive"
private def grandparentSubstitutionId := "bgb.1926.3.1.grandparent-substitution"
private def grandparentPartnerId := "bgb.1926.3.2.same-grandparent-pair"
private def otherGrandparentPairId := "bgb.1926.4.1.other-grandparent-pair"
private def referenceFirstId := "bgb.1926.5.1.first-order-rules"
private def multipleStemsId := "bgb.1927.1.multiple-stems"
private def separateSharesId := "bgb.1927.2.separate-shares"
private def fourthId := "bgb.1928.1.1.great-grandparents"
private def livingGreatId := "bgb.1928.2.1.living-great-grandparents"
private def nearestFourthId := "bgb.1928.3.1.nearest-degree"
private def laterId := "bgb.1929.1.1.further-ancestors"
private def referenceFourthId := "bgb.1929.2.1.fourth-order-rules"
private def earlierOrderId := "bgb.1930.1.earlier-order-precedence"
private def spouseBaseId := "bgb.1931.1.1.spousal-share"
private def spouseMixedId := "bgb.1931.1.2.grandparent-descendant-share"
private def spouseWholeId := "bgb.1931.2.1.spouse-alone"
private def spouseAdjustmentId := "bgb.1931.3.1.community-gains-undisturbed"
private def separationId := "bgb.1931.4.1.separation-and-equal-shares"
private def householdDefaultId := "bgb.1932.1.1.advance-second-order-grandparents"
private def householdNeededId := "bgb.1932.1.2.advance-first-order-need"
private def legacyId := "bgb.1932.2.1.advance-legacy-rules"
private def divorceId := "bgb.1933.1.divorce-exclusion"
private def annulmentId := "bgb.1933.2.annulment-exclusion"
private def supportId := "bgb.1933.3.maintenance"

private def foundationRefs := [universalId, livingId, conceivedId]
private def firstRefs := [firstId, representationId, substitutionId, equalChildrenId]
private def secondRefs := [secondId, bothParentsId, parentSubstitutionId, soleParentId, adoptionId]
private def thirdRefs := [thirdId, allGrandparentsId, grandparentSubstitutionId,
  grandparentPartnerId, otherGrandparentPairId, referenceFirstId]
private def fourthRefs := [fourthId, livingGreatId, nearestFourthId]
private def laterRefs := [laterId, referenceFourthId, livingGreatId, nearestFourthId]
private def spouseRefs := [spouseBaseId, spouseMixedId, spouseWholeId, spouseAdjustmentId, separationId,
  divorceId, annulmentId]

structure Context where
  id : String
  description : String
  decedent : String
  estate : String
  fallAt : Tick
  asOf : Tick
  applicableText : Evidence := .unknown
  deathEstablished : Evidence := .unknown
  intestacyApplies : Evidence := .unknown
  deriving Repr

def Context.death (c : Context) : Guard := .all [
  .fact "Zeitliche Anwendbarkeit der ausgewerteten BGB-Fassung" c.applicableText,
  .check "Erblasser und Nachlass sind bezeichnet" (!c.decedent.isEmpty && !c.estate.isEmpty),
  .check s!"Erbfall t={c.fallAt} liegt bis zum Bewertungszeitpunkt t={c.asOf}" (c.fallAt ≤ c.asOf),
  .fact s!"Tod des Erblassers {c.decedent} bei t={c.fallAt}" c.deathEstablished [universalId]]

def Context.legal (c : Context) : Guard := .all [c.death,
  .fact "Gesetzliche Erbfolge ist für den ausgewählten Nachlass einschlägig" c.intestacyApplies]

def Context.branch (c : Context) (id subject outcome : String) (refs : List String) (g : Guard)
    (intestate : Bool := true) : Branch String :=
  ⟨id, refs, subject, outcome, .all [if intestate then c.legal else c.death, g], some c.fallAt⟩

inductive LifeStatus where
  | living | predeceased | notYetBorn | unknown | disputed
  deriving BEq, DecidableEq, Repr

structure VitalFacts where
  atFall : LifeStatus := .unknown
  conceivedAt : Option Tick := none
  conceivedEstablished : Evidence := .unknown
  laterLiveBirthAt : Option Tick := none
  laterLiveBirthEstablished : Evidence := .unknown
  deriving Repr

structure Person where
  id : String
  life : VitalFacts
  deriving Repr

def Person.status (p : Person) (kind : LifeStatus) : Guard :=
  let value := match p.life.atFall with
    | .unknown => .unknown
    | .disputed => .disputed
    | actual => if actual == kind then .yes else .no
  .fact s!"{p.id} beim Erbfall: {reprStr kind}" value [livingId, conceivedId]

def Person.conceived (p : Person) (c : Context) : Guard := .all [p.status .notYetBorn,
  .fact s!"Zeugung von {p.id} festgestellt" p.life.conceivedEstablished [conceivedId],
  match p.life.conceivedAt with
  | some t => .check s!"Zeugung bei t={t} bis zum Erbfall t={c.fallAt}" (t ≤ c.fallAt)
  | none => .fact s!"Zeugungszeit von {p.id} bis zum Erbfall bestimmt" .unknown [conceivedId]]

def Person.laterBirth (p : Person) (c : Context) : Guard :=
  let time := match p.life.laterLiveBirthAt with
    | some t =>
      if c.asOf < t then .fact s!"Spätere Lebendgeburt von {p.id} zum Bezugspunkt noch nicht bestätigt" .unknown [conceivedId]
      else .check s!"Lebendgeburt von {p.id} t={t} nach Erbfall" (c.fallAt < t)
    | none => .fact s!"Zeitpunkt der späteren Lebendgeburt von {p.id} festgestellt" .unknown [conceivedId]
  .all [.fact s!"Lebendgeburt nach dem Erbfall für {p.id} belegt" p.life.laterLiveBirthEstablished [conceivedId], time]

def Person.birthFiction (p : Person) (c : Context) : Guard := .all [p.conceived c, p.laterBirth c]

def Person.capable (p : Person) (c : Context) : Guard := .any [p.status .living, p.birthFiction c]

def Person.findings (p : Person) (c : Context) : List (Branch String) :=
  [c.branch ("alive-at-fall-" ++ p.id) p.id "Beim Erbfall lebende Person erfüllt die Erbfähigkeitsvoraussetzung."
    [livingId] (p.status .living) false,
   c.branch ("birth-fiction-" ++ p.id) p.id
    s!"Beim Erbfall bereits gezeugt und später lebend geboren ({p.life.laterLiveBirthAt}). Die Person gilt beim Erbfall als bereits geboren."
    [conceivedId] (p.birthFiction c) false]

/-- Kanten stehen für rechtlich belegte Familienbeziehungen. Mehrfach vorkommende
    Personen verweisen auf dieselben Vitaldaten im kanonischen Personenbestand. -/
inductive Tree where
  | line (id : String) (legalBranch : Evidence) (childrenClosed : Evidence) (children : List Tree)
  deriving Repr

def Tree.id : Tree → String
  | .line id _ _ _ => id

structure Share where
  person : String
  stem : List String
  quota : Rat
  deriving Repr, DecidableEq

def Share.scale (factor : Rat) (s : Share) : Share := { s with quota := factor * s.quota }

def Share.root (s : Share) : Bool := s.stem.length == 1

def shareSum (shares : List Share) : Rat := shares.foldl (fun sum h => sum + h.quota) 0

structure Step where
  id : String
  subject : String
  description : String
  refs : List String
  deriving Repr

structure Pool where
  shares : Option (List Share)
  occupied : Bool
  gaps : List Premise := []
  trace : List Step := []
  deriving Repr

def Pool.empty : Pool := ⟨some [], false, [], []⟩

def Pool.single (person : String) (stem : List String) : Pool :=
  ⟨some [⟨person, stem, 1⟩], true, [], []⟩

def Pool.openInput (label : String) (evidence : Evidence) (refs : List String) (occupied : Bool := false) : Pool :=
  ⟨none, occupied, [⟨label, evidence, .casePremise, refs⟩], []⟩

def Pool.completeEmpty (p : Pool) : Bool := p.shares.any List.isEmpty

def Pool.withStep (p : Pool) (step : Step) : Pool := { p with trace := p.trace ++ [step] }

def Pool.split (closed : Evidence) (label : String) (refs : List String) (branches : List Pool) : Pool :=
  let occupied := branches.any (·.occupied)
  let trace := branches.flatMap (·.trace)
  let gaps := branches.flatMap (·.gaps)
  if closed != .yes then ⟨none, occupied, ⟨label, closed, .casePremise, refs⟩ :: gaps, trace⟩
  else if branches.any (·.shares.isNone) then ⟨none, occupied, gaps, trace⟩
  else
    let live := (branches.filterMap (·.shares)).filter (!·.isEmpty)
    let quota := mkRat 1 live.length
    ⟨some (live.flatMap (·.map (Share.scale quota))), occupied, gaps, trace⟩

structure Descendants where
  roots : List Tree := []
  rootsClosed : Evidence := .unknown
  deriving Repr

structure ParentLines where
  pair : Option (Tree × Tree) := none
  legalParentRolesComplete : Evidence := .unknown
  noEligibleSecondOrder : Evidence := .unknown
  deriving Repr

structure GrandparentLines where
  pairs : Option ((Tree × Tree) × (Tree × Tree)) := none
  legalPairRolesComplete : Evidence := .unknown
  noEligibleThirdOrder : Evidence := .unknown
  noLivingGrandparent : Evidence := .unknown
  deriving Repr

structure DistantCandidate where
  id : String
  legalRelationship : Evidence := .unknown
  closestDegree : Option Nat := none
  degreeEstablished : Evidence := .unknown
  deriving Repr

structure DistantOrder where
  generation : Nat
  ancestors : List DistantCandidate := []
  ancestorsClosed : Evidence := .unknown
  descendants : List DistantCandidate := []
  descendantsClosed : Evidence := .unknown
  deriving Repr

structure Family where
  people : List Person := []
  legalRelationshipsReviewed : Evidence := .unknown
  descendants : Descendants := {}
  parents : ParentLines := {}
  grandparents : GrandparentLines := {}
  distant : List DistantOrder := []
  deriving Repr

def Family.person (f : Family) (id : String) : Option Person := f.people.find? (·.id == id)

private def uniqueIds (ids : List String) : Bool := ids.all (!·.isEmpty) && ids.eraseDups.length == ids.length

structure ForestContext where
  context : Context
  family : Family
  order : Nat
  deriving Repr

def ForestContext.refs (s : ForestContext) : List String :=
  if s.order == 1 then firstRefs else if s.order == 2 then secondRefs else thirdRefs

mutual

/-- Rekursion über die eingegebene endliche Baumstruktur und ihre Kinderliste. -/
def ForestContext.tree (s : ForestContext) (node : Tree) (ancestors : List String) : Pool :=
  match node with
  | .line id legal closed children =>
    let refs := s.refs
    let stem := ancestors ++ [id]
    let path := String.intercalate "-" stem
    let invalid := id.isEmpty || id == s.context.decedent || ancestors.contains id || !uniqueIds (children.map Tree.id)
    if invalid then .openInput s!"Eindeutiger und kreisfreier Familienpfad {path}" .disputed refs
    else if legal == .no then .empty
    else if legal != .yes then .openInput s!"Rechtlich einschlägiger Familienpfad {path}" legal refs
    else match s.family.person id with
    | none => .openInput s!"Person und Lebensstatus zu {id} im Stamm {path} belegt" .unknown refs
    | some p =>
      let capable := p.capable s.context
      if capable.established then
        let chosen := Pool.single id stem
        if children.isEmpty then chosen
        else chosen.withStep ⟨"representation-" ++ path, id,
          "Die erbfähige Person besetzt diesen Zweig. Weitere Personen treten über sie in diesem Stamm nicht ein.",
          representationId :: refs⟩
      else if (p.status .predeceased).established then
        let entered := Pool.split (closed) s!"Nachkommen im vorverstorbenen Stamm {path} vollständig erfasst"
          refs (s.trees children stem)
        if entered.occupied then entered.withStep ⟨"substitution-" ++ path, id,
          "Nachkommen treten im bezeichneten Stamm an die Stelle der vorverstorbenen Person.",
          substitutionId :: refs⟩ else entered
      else if capable.established false && children.isEmpty && closed == .yes then .empty
      else ⟨none, false, capable.gaps, []⟩
termination_by structural node

def ForestContext.trees (s : ForestContext) (nodes : List Tree) (ancestors : List String) : List Pool :=
  match nodes with
  | [] => []
  | root :: more => s.tree root ancestors :: s.trees more ancestors
termination_by structural nodes

end

def ForestContext.first (s : ForestContext) : Pool :=
  let group := s.family.descendants
  if uniqueIds (group.roots.map Tree.id) then
    Pool.split group.rootsClosed "Rechtlich einschlägige Kinderstämme vollständig erfasst" firstRefs
      (group.roots.map (s.tree · []))
  else Pool.openInput "Unterschiedliche eindeutige Kinderstämme" .disputed firstRefs

def ForestContext.second (s : ForestContext) : Pool :=
  let group := s.family.parents
  match group.pair with
  | none => if group.noEligibleSecondOrder == .yes then .empty else
    .openInput "Elternstämme der zweiten Ordnung bestimmt" group.noEligibleSecondOrder secondRefs
  | some (left, right) =>
    if !uniqueIds [left.id, right.id] then .openInput "Zwei eindeutig bezeichnete Elterneinträge" .disputed secondRefs
    else
      let a := s.tree left []
      let b := s.tree right []
      let named := Pool.split group.legalParentRolesComplete "Rechtliche Elternstämme vollständig geprüft" secondRefs [a, b]
      if a.occupied && b.occupied &&
          a.shares.any (·.all Share.root) && b.shares.any (·.all Share.root) then
        named.withStep ⟨"living-parents", s.context.estate, "Beide Eltern erben innerhalb der zweiten Ordnung zu gleichen Teilen.", [bothParentsId]⟩
      else if (a.completeEmpty && b.shares.any (fun h => h.any Share.root)) ||
          (b.completeEmpty && a.shares.any (fun h => h.any Share.root)) then
        named.withStep ⟨"sole-parent", s.context.estate,
          "Der überlebende Elternteil erhält den gesamten Anteil der zweiten Ordnung, weil der andere Stamm leer ist.", [soleParentId]⟩
      else named

def ForestContext.grandparentPair (s : ForestContext) (pair : Tree × Tree) : Pool :=
  let left := s.tree pair.1 []
  let right := s.tree pair.2 []
  let allocated := Pool.split .yes "Beide Seiten des Großelternpaars betrachtet" thirdRefs [left, right]
  if (left.completeEmpty && right.occupied) || (right.completeEmpty && left.occupied) then
    allocated.withStep ⟨s!"same-pair-{pair.1.id}-{pair.2.id}", s.context.estate,
      "Leerer Stamm fällt dem anderen Teil dieses Großelternpaars oder dessen Abkömmlingen zu.", [grandparentPartnerId]⟩
  else allocated

def ForestContext.third (s : ForestContext) : Pool :=
  let group := s.family.grandparents
  match group.pairs with
  | none => if group.noEligibleThirdOrder == .yes then .empty else
    .openInput "Großelternpaare der dritten Ordnung bestimmt" group.noEligibleThirdOrder thirdRefs
  | some ((a, b), (d, e)) =>
    if !uniqueIds [a.id, b.id, d.id, e.id] then .openInput "Vier eindeutig bezeichnete Großelterneinträge" .disputed thirdRefs
    else
      let left := s.grandparentPair (a, b)
      let right := s.grandparentPair (d, e)
      let allocated := Pool.split group.legalPairRolesComplete "Beide rechtlichen Großelternpaare vollständig geprüft"
        thirdRefs [left, right]
      if allocated.shares.any (fun h => h.length == 4 && h.all Share.root) then
        allocated.withStep ⟨"living-grandparents", s.context.estate,
          "Die vier lebenden Großeltern teilen den Anteil der dritten Ordnung gleich.", [allGrandparentsId]⟩
      else if (left.completeEmpty && right.occupied) || (right.completeEmpty && left.occupied) then
        allocated.withStep ⟨"other-grandparent-pair", s.context.estate,
          "Mangels Personen im ersten Großelternpaar fallen die Anteile dem anderen Paar oder seinen Abkömmlingen zu.", [otherGrandparentPairId]⟩
      else allocated

def ForestContext.direct (s : ForestContext) (candidate : DistantCandidate) : Pool :=
  let refs := if s.order == 4 then fourthRefs else laterRefs
  if candidate.id == s.context.decedent || candidate.id.isEmpty then
    .openInput "Fernverwandte Person eindeutig bezeichnet" .disputed refs
  else if candidate.legalRelationship == .no then .empty
  else if candidate.legalRelationship != .yes then
    .openInput s!"Rechtliche Familienzugehörigkeit von {candidate.id} in Ordnung {s.order}"
      candidate.legalRelationship refs
  else match s.family.person candidate.id with
  | none => .openInput s!"Lebensstatus von {candidate.id} in Ordnung {s.order}" .unknown refs
  | some p =>
    let capable := p.capable s.context
    if capable.established then .single p.id [p.id]
    else if capable.established false then .empty
    else ⟨none, false, capable.gaps, []⟩

def ForestContext.distant (s : ForestContext) (input : DistantOrder) : Pool :=
  let refs := if s.order == 4 then fourthRefs else laterRefs
  if !uniqueIds (input.ancestors.map (·.id)) || !uniqueIds (input.descendants.map (·.id)) then
    .openInput s!"Jede fernere Person ist in Ordnung {s.order} pro Gruppe einmal eingeordnet" .disputed refs
  else
    let ancestors := Pool.split input.ancestorsClosed "Voreltern dieser Ordnung vollständig erfasst"
      refs (input.ancestors.map s.direct)
    if ancestors.occupied then ancestors.withStep ⟨s!"living-ancestors-{s.order}", s.context.estate,
      "Lebende Voreltern dieser Ordnung gehen ihren Abkömmlingen vor und teilen untereinander zu gleichen Teilen.", refs⟩
    else
      let results := input.descendants.map s.direct
      let descendants := Pool.split input.descendantsClosed "Abkömmlinge dieser Voreltern vollständig erfasst" refs results
      if !ancestors.completeEmpty || descendants.shares.isNone then
        ⟨none, descendants.occupied, ancestors.gaps ++ descendants.gaps, []⟩
      else
        let eligible := (input.descendants.zip results).filter (·.2.occupied) |>.map (·.1)
        let grades := eligible.filterMap fun d =>
          if d.degreeEstablished == .yes then d.closestDegree.map (d.id, ·) else none
        if grades.length != eligible.length || grades.any (·.2 == 0) then
          .openInput "Rechtlich maßgeblicher positiver Verwandtschaftsgrad aller geeigneten Abkömmlinge belegt"
            .unknown refs descendants.occupied
        else match (grades.map (·.2)).min? with
          | none => .empty
          | some nearest =>
            let equalBest := (grades.filter (·.2 == nearest)).map (fun (id, _) => Pool.single id [id])
            let allocated := Pool.split .yes "Nächster Verwandtschaftsgrad aus vollständiger Kandidatenmenge" refs equalBest
            allocated.withStep ⟨s!"nearest-degree-{s.order}", s.context.estate,
              s!"Nur die dem Grad {nearest} nach nächsten Abkömmlinge dieser Ordnung sind in gleichen Teilen berufen.", refs⟩

def Family.ordinalPools (f : Family) (c : Context) : List (Nat × Pool) :=
  let firstThree := [(1, (ForestContext.mk c f 1).first), (2, (ForestContext.mk c f 2).second),
    (3, (ForestContext.mk c f 3).third)]
  if f.distant.zipIdx.all (fun (d, i) => d.generation == i + 4) then
    firstThree ++ f.distant.map (fun d => (d.generation, (ForestContext.mk c f d.generation).distant d))
  else firstThree ++ [(4, .openInput "Fernordnungen in lückenloser Folge ab der vierten Ordnung erfasst" .disputed laterRefs)]

inductive Selection where
  | chosen (order : Nat) (pool : Pool)
  | earlierNotExcluded (order : Nat) (gaps : List Premise)
  | noCandidateInListedOrders
  deriving Repr

def selectOrder : List (Nat × Pool) → Selection
  | [] => .noCandidateInListedOrders
  | (order, pool) :: rest =>
    if pool.occupied then .chosen order pool
    else if pool.completeEmpty then selectOrder rest
    else .earlierNotExcluded order pool.gaps

def Selection.order : Selection → Option Nat
  | .chosen order _ => some order
  | _ => none

def Selection.pool : Selection → Option Pool
  | .chosen _ pool => some pool
  | _ => none

def orderRefs (order : Nat) : List String :=
  if order == 1 then firstRefs else if order == 2 then secondRefs else if order == 3 then thirdRefs
  else if order == 4 then fourthRefs else laterRefs

def Family.reviewed (f : Family) : Guard := .all [
  .check "Kanonischer Personenbestand enthält eindeutige nichtleere Identitäten" (uniqueIds (f.people.map (·.id))),
  .fact "Gesetzlich maßgebliche Familienbeziehungen einschließlich bekannter Adoptionsfolgen für den Fall geprüft"
    f.legalRelationshipsReviewed [firstId, secondId, thirdId, adoptionId]]

def rootPresent (f : Family) (root : Tree) : Guard := match root with
  | .line id legal _ _ => .all [.fact s!"Rechtlich einschlägiger Großelternstamm {id}" legal [thirdId],
    match f.person id with
    | some p => p.status .living
    | none => .fact s!"Lebensstatus des Großelternteils {id} belegt" .unknown [thirdId]]

def Family.livingGrandparent (f : Family) : Guard :=
  let g := f.grandparents
  let absent := Guard.deny (.fact "Keine lebenden Großeltern festgestellt" g.noLivingGrandparent [spouseWholeId])
  match g.pairs with
  | none =>
    if g.noEligibleThirdOrder == .yes then .bottom else absent
  | some ((a, b), (d, e)) =>
    let omitted := Guard.all [.deny (.fact "Rechtliche Großelternpositionen vollständig belegt" g.legalPairRolesComplete [thirdId]),
      .fact "Weiterer lebender Großelternteil" .unknown [thirdId]]
    .any (omitted :: [a, b, d, e].map (rootPresent f))

structure AdoptionExclusion where
  candidate : String
  relatedAdoptedPerson : String
  excludedStem : List String := []
  relevantSection1756Situation : Evidence := .unknown
  relationAsDescribed : Evidence := .unknown
  deriving Repr

def AdoptionExclusion.rule (input : AdoptionExclusion) (c : Context) : Branch String :=
  c.branch ("adoption-second-order-" ++ input.candidate) input.candidate
    "In dieser Verwandtschaftsbeziehung besteht nach § 1925 Abs. 4 kein Erbrecht zweiter Ordnung."
    [adoptionId] (.all [
      .check "Geprüfte Personen der besonderen Adoptionsbeziehung bezeichnet"
        (!input.candidate.isEmpty && !input.relatedAdoptedPerson.isEmpty && input.candidate != input.relatedAdoptedPerson),
      .fact "Belegter Fall des § 1756" input.relevantSection1756Situation [adoptionId],
      .fact "Angenommenes Kind und bezeichnete Abkömmlinge des leiblichen oder anderen Elternteils stehen sich gegenüber"
        input.relationAsDescribed [adoptionId]])

inductive Adjustment where
  | noneEstablished | finalSpouseShare (share : Rat) | openResult | disputed
  deriving Repr

structure Spouse where
  id : String
  existingMarriageAtFall : Evidence := .unknown
  divorceRequirements : Evidence := .unknown
  decedentAppliedForDivorce : Evidence := .unknown
  decedentConsentedToDivorce : Evidence := .unknown
  decedentEntitledToAnnulment : Evidence := .unknown
  decedentAppliedForAnnulment : Evidence := .unknown
  separationOfProperty : Evidence := .unknown
  adjustmentUnder1371 : Adjustment := .openResult
  maintenanceRequirements : Evidence := .unknown
  deriving Repr

def Spouse.divorce (s : Spouse) : Guard := .all [
  .fact "Voraussetzungen für die Scheidung beim Erbfall gegeben" s.divorceRequirements [divorceId],
  .any [.fact "Erblasser hat Scheidung beim Erbfall beantragt" s.decedentAppliedForDivorce [divorceId],
    .fact "Erblasser hat der Scheidung beim Erbfall zugestimmt" s.decedentConsentedToDivorce [divorceId]]]

def Spouse.annulment (s : Spouse) : Guard := .all [
  .fact "Erblasser war beim Erbfall zum Antrag auf Eheaufhebung berechtigt" s.decedentEntitledToAnnulment [annulmentId],
  .fact "Erblasser hat den Aufhebungsantrag gestellt" s.decedentAppliedForAnnulment [annulmentId]]

def Spouse.excluded (s : Spouse) : Guard := .any [s.divorce, s.annulment]

def Spouse.surviving (s : Spouse) (f : Family) : Guard := .all [
  .fact "Ehe mit dem Erblasser bestand beim Erbfall" s.existingMarriageAtFall spouseRefs,
  match f.person s.id with
  | some p => p.status .living
  | none => .fact "Überleben der bezeichneten Eheperson beim Erbfall festgestellt" .unknown spouseRefs]

def Spouse.entitled (s : Spouse) (f : Family) : Guard := .all [s.surviving f, .deny s.excluded]

def Spouse.exclusionRules (s : Spouse) (f : Family) (c : Context) : List (Branch String) :=
  [c.branch "spouse-excluded-divorce" s.id "Scheidungsvoraussetzungen und Verfahrenshandlung schließen Erbrecht und Voraus aus."
    [divorceId] (.all [s.surviving f, s.divorce]) false,
   c.branch "spouse-excluded-annulment" s.id "Aufhebungsberechtigung und Aufhebungsantrag schließen Erbrecht und Voraus aus."
    [annulmentId] (.all [s.surviving f, s.annulment]) false,
   c.branch "maintenance-after-exclusion" s.id "In dieser Ausschlusslage richten sich Unterhaltsrechte nach §§ 1569 bis 1586b BGB."
    [supportId, divorceId, annulmentId] (.all [s.surviving f, s.excluded]) false,
   c.branch "maintenance-requirements-assessed" s.id "Für diesen Ausschlussfall sind die Voraussetzungen des Unterhalts gesondert positiv festgestellt."
    [supportId] (.all [s.surviving f, s.excluded,
      .fact "Anwendbare Unterhaltsvoraussetzungen aus §§ 1569 bis 1586b rechtlich festgestellt" s.maintenanceRequirements [supportId]]) false]

inductive Companion where
  | first | second | grandparents | none
  deriving BEq, DecidableEq, Repr

structure SpouseBase where
  quota : Rat
  others : Option (List Share)
  companion : Companion
  refs : List String
  deriving Repr

structure HouseholdItem where
  id : String
  inEstate : Evidence := .unknown
  matrimonialHousehold : Evidence := .unknown
  landAccessory : Evidence := .unknown
  weddingGift : Evidence := .unknown
  neededForAppropriateHousehold : Evidence := .unknown
  deriving Repr

structure Facts where
  context : Context
  family : Family
  spouse : Option Spouse := none
  spouseHistoryClosed : Evidence := .unknown
  household : List HouseholdItem := []
  adoptions : List AdoptionExclusion := []
  deriving Repr

def Facts.spouseEntitled (f : Facts) : Guard := match f.spouse with
  | some s => s.entitled f.family
  | none => .fact "Überlebende erbende Eheperson vorhanden"
    (if f.spouseHistoryClosed == .yes then .no else if f.spouseHistoryClosed == .disputed then .disputed else .unknown)
    spouseRefs

private def childStemCount (pool : Pool) : Option Nat :=
  pool.shares.map (fun shares => (shares.filterMap (·.stem.head?)).eraseDups.length)

def Spouse.firstBase (s : Spouse) (pool : Pool) : Option SpouseBase :=
  let separation := s.separationOfProperty
  let ordinary : SpouseBase := ⟨mkRat 1 4, pool.shares, .first, [spouseBaseId]⟩
  if separation == .no then some ordinary
  else match childStemCount pool with
  | none => none
  | some count =>
    if count == 1 || count == 2 then
      if separation == .yes then some ⟨mkRat 1 (count + 1), pool.shares, .first, [separationId, substitutionId]⟩
      else none
    else if 2 < count then some ordinary else none

def Facts.spouseBase (f : Facts) (s : Spouse) (selection : Selection) (ordinal : List (Nat × Pool)) : Option SpouseBase :=
  match selection with
  | .chosen 1 pool => s.firstBase pool
  | .chosen 2 pool => some ⟨mkRat 1 2, pool.shares, .second, [spouseBaseId]⟩
  | _ =>
    let noPrior := (ordinal.take 2).all (·.2.completeEmpty)
    if !noPrior then none
    else if (f.family.livingGrandparent).established false then
      some ⟨1, some [], .none, [spouseWholeId]⟩
    else if (f.family.livingGrandparent).established then
      match selection with
      | .chosen 3 pool => do
        let shares ← pool.shares
        let living := shares.filter Share.root
        let represented := shares.filter (!·.root)
        let half := mkRat 1 2
        let quota := half + half * shareSum represented
        let refs := if represented.isEmpty then [spouseBaseId] else [spouseBaseId, spouseMixedId]
        if living.isEmpty then none else some ⟨quota, some living, .grandparents, refs⟩
      | _ => none
    else none

def Spouse.adjustedQuota (s : Spouse) (base : SpouseBase) : Option Rat :=
  match s.adjustmentUnder1371 with
  | .noneEstablished => some base.quota
  | .finalSpouseShare share =>
    if share < base.quota || 1 < share then none else some share
  | .openResult | .disputed => none

def Facts.adoptionFits (f : Facts) (selection : Selection) : Bool :=
  match selection with
  | .chosen 2 pool => pool.shares.all fun shares => f.adoptions.all fun a =>
    !(shares.any fun share => share.person == a.candidate &&
      (a.excludedStem.isEmpty || a.excludedStem == share.stem)) ||
      (a.rule f.context).guard.established false
  | _ => true

def Facts.rawShares (f : Facts) (selection : Selection) (ordinal : List (Nat × Pool)) : Option (List Share) :=
  if !f.family.reviewed.established || !f.context.legal.established || !f.adoptionFits selection then none
  else if f.spouseEntitled.established false then
    selection.pool.bind (·.shares)
  else if f.spouseEntitled.established then do
    let spouse ← f.spouse
    let base ← f.spouseBase spouse selection ordinal
    let quota ← spouse.adjustedQuota base
    let own := Share.mk spouse.id [] quota
    if quota == 1 then some [own]
    else
      let other ← base.others
      if other.isEmpty then none
      else some (own :: other.map (Share.scale ((1 - quota) / shareSum other)))
  else none

def verifiedShares (candidate : List Share) : Option (List Share) :=
  if shareSum candidate = 1 ∧ candidate.all (fun s => 0 < s.quota) = true then some candidate else none

theorem verifiedShares_sum_one (candidate result : List Share)
    (h : verifiedShares candidate = some result) : shareSum result = 1 := by
  unfold verifiedShares at h
  split at h
  · rename_i valid
    cases h
    exact valid.1
  · contradiction

def Facts.shares (f : Facts) : Option (List Share) :=
  let ordinal := f.family.ordinalPools f.context
  (f.rawShares (selectOrder ordinal) ordinal).bind verifiedShares

theorem Facts.shares_sum_one (f : Facts) (result : List Share) (h : f.shares = some result) :
    shareSum result = 1 := by
  simp only [shares, Option.bind_eq_some] at h
  obtain ⟨candidate, _, verified⟩ := h
  exact verifiedShares_sum_one candidate result verified

def Facts.orderRules (f : Facts) (selection : Selection) (ordinal : List (Nat × Pool)) : List (Branch String) :=
  match selection with
  | .chosen order pool =>
    let c := f.context
    let scope := f.family.reviewed
    let description := if pool.shares.isSome then
      s!"Verwandte der Ordnung {order} sind im geprüften Familienbestand die vorrangige Verwandtengruppe."
      else s!"Ein geeigneter Verwandter der Ordnung {order} ist belegt. Die vollständige Verteilung innerhalb der Ordnung bleibt offen."
    let relativeOrder := c.branch "nearest-existing-order" c.estate description
      (earlierOrderId :: orderRefs order) scope
    let traces := pool.trace.zipIdx.map fun (step, index) =>
      c.branch (step.id ++ s!"-{index}") step.subject step.description step.refs scope
    let lower := ordinal.filterMap fun (num, other) =>
      if order < num && other.occupied then some (c.branch s!"later-order-excluded-{num}" c.estate
        s!"Verwandtschaft der Ordnung {num} vermittelt für diesen Erbfall keinen Ruf aus dieser Ordnung. Ordnung {order} geht vor."
        [earlierOrderId] scope)
      else none
    relativeOrder :: traces ++ lower
  | .earlierNotExcluded order _ =>
    [f.context.branch "prior-order-not-ruled-out" f.context.estate
      s!"Ob Verwandte der Ordnung {order} berufen sind, ist offen. Eine fernere Ordnung kann noch nicht bestimmt werden."
      [earlierOrderId] (.all [f.family.reviewed,
        .fact s!"Vollständiger Ausschluss der Verwandten in Ordnung {order}" .unknown [earlierOrderId]])]
  | .noCandidateInListedOrders =>
    [f.context.branch "no-candidate-in-listed-orders" f.context.estate
      "In den vollständig aufgeführten Ordnungen sind keine geeigneten Verwandten festgestellt. Weitere Ordnungen bleiben offen."
      [earlierOrderId] f.family.reviewed]

def Facts.spouseRules (f : Facts) (selection : Selection) (ordinal : List (Nat × Pool)) : List (Branch String) :=
  match f.spouse with
  | none => []
  | some spouse =>
    let scope := Guard.all [f.family.reviewed, f.spouseEntitled]
    let base := match f.spouseBase spouse selection ordinal with
      | none => []
      | some b => [f.context.branch "spouse-base-share" spouse.id
          s!"Gesetzliche Ausgangsquote des Ehegatten: {b.quota}. Etwaige Auswirkung von § 1371 wird gesondert beurteilt."
          b.refs scope]
    let refs := [spouseAdjustmentId]
    let adjudicated := match spouse.adjustmentUnder1371 with
      | .noneEstablished => .yes
      | .finalSpouseShare _ => .yes
      | .openResult => .unknown
      | .disputed => .disputed
    spouse.exclusionRules f.family f.context ++ base ++ [
      f.context.branch "matrimonial-adjustment-interface" spouse.id
        "Die gesondert festgestellte Auswirkung des § 1371 ist in der Quotenrechnung berücksichtigt."
        refs (.all [scope, .fact "§ 1371-Auswirkung für diese Erbfolge rechtlich festgestellt" adjudicated refs])]

def HouseholdItem.category (item : HouseholdItem) : Guard :=
  let refs := [householdDefaultId, householdNeededId]
  .all [.fact s!"{item.id} gehört zum Nachlass" item.inEstate refs,
    .any [.all [.fact s!"{item.id} gehört zum ehelichen Haushalt" item.matrimonialHousehold refs,
      .deny (.fact s!"{item.id} ist Zubehör eines Grundstücks" item.landAccessory refs)],
      .fact s!"{item.id} ist ein Hochzeitsgeschenk" item.weddingGift refs]]

def Facts.advanceRules (f : Facts) (spouse : Spouse) (selection : Selection) (ordinal : List (Nat × Pool))
    (shares : Option (List Share)) (item : HouseholdItem) : List (Branch String) :=
  let base := f.spouseBase spouse selection ordinal
  let coheirs : Guard := match shares with
    | none => .fact "Ehegatte und übrige Personen als Miterben festgestellt" .unknown [householdDefaultId, householdNeededId]
    | some allocated => .check "Ehegatte und mindestens ein Verwandter sind Miterben"
      (allocated.any (·.person == spouse.id) && allocated.any (·.person != spouse.id))
  let within := Guard.all [f.family.reviewed, f.spouseEntitled, coheirs, item.category,
    .check "Gegenstand des Voraus bezeichnet" (!item.id.isEmpty)]
  let withSecondOrGrandparents := Guard.fact "Ehegatte erbt neben der zweiten Ordnung oder Großeltern"
    (match base with
      | some b => if b.companion == .second || b.companion == .grandparents then .yes else .no
      | none => .unknown) [householdDefaultId]
  let withFirst := Guard.fact "Ehegatte erbt neben der ersten Ordnung"
    (match base with | some b => if b.companion == .first then .yes else .no | none => .unknown)
    [householdNeededId]
  let need := Guard.fact s!"Ehegatte benötigt {item.id} zur Führung eines angemessenen Haushalts"
    item.neededForAppropriateHousehold [householdNeededId]
  let general := Guard.all [within, withSecondOrGrandparents]
  let onlyNeeded := Guard.all [within, withFirst, need]
  [f.context.branch ("household-advance-general-" ++ item.id) item.id
      "Der bezeichnete Gegenstand gebührt dem überlebenden Ehegatten als Voraus neben dem Erbteil."
      [householdDefaultId] general,
   f.context.branch ("household-advance-need-" ++ item.id) item.id
      "Der benötigte Gegenstand gebührt dem überlebenden Ehegatten neben Verwandten erster Ordnung als Voraus."
      [householdNeededId] onlyNeeded,
   f.context.branch ("advance-legacy-law-" ++ item.id) item.id
      "Auf den Voraus finden die Vorschriften für Vermächtnisse Anwendung."
      [legacyId] (.any [general, onlyNeeded])]

def Facts.shareRules (f : Facts) (selection : Selection) (shares : List Share) : List (Branch String) :=
  let c := f.context
  let heirs := (shares.map (·.person)).eraseDups
  let refs := foundationRefs ++ (selection.order.toList.flatMap orderRefs) ++ spouseRefs
  let received := shares.zipIdx.map fun (share, index) =>
    let path := if share.stem.isEmpty then "Ehegattenquote" else String.intercalate " → " share.stem
    c.branch s!"heir-share-{index}" share.person
      s!"Erbquote {share.quota} des Nachlasses {c.estate} aus {path}." refs
      (.check "Erbquote aus vollständigem, ausgeglichenem Quotenplan" true)
  let coheirs := if 1 < heirs.length then shares.zipIdx.map fun (share, index) =>
    c.branch s!"coheir-share-{index}" share.person
      s!"Auf diesen Anteil {share.quota} eines Miterben finden die Vorschriften über die Erbschaft Anwendung."
      [coheirId] (.check "Mehrere verschiedene Erben mit geprüftem Quotenplan" true)
    else []
  let multiple := match selection.order with
    | some order =>
      if order ≤ 3 then heirs.filterMap fun person =>
        let stems := (shares.filter (fun h => h.person == person && !h.stem.isEmpty)).map (·.stem)
        if 1 < stems.eraseDups.length then some (c.branch ("multiple-stems-" ++ person) person
          s!"Die Person erhält aus {stems.eraseDups.length} getrennten Stämmen je einen besonderen Erbteil."
          [multipleStemsId, separateSharesId] (.check "Verschiedene Stämme in derselben Ordnung mit positiven Erbteilen" true))
        else none
      else []
    | none => []
  received ++ coheirs ++ multiple

def Facts.findings (f : Facts) : List (Branch String) :=
  let c := f.context
  let ordinal := f.family.ordinalPools c
  let selection := selectOrder ordinal
  let shares := (f.rawShares selection ordinal).bind verifiedShares
  [c.branch "estate-as-whole" c.estate
    "Mit dem Tod geht der Nachlass als Ganzes auf die Erben über. Die Personen und Anteile werden gesondert ermittelt."
    [universalId] .top false] ++
  f.family.people.flatMap (fun p => p.findings c) ++
  f.adoptions.map (·.rule c) ++ f.orderRules selection ordinal ++ f.spouseRules selection ordinal ++
  shares.elim [] (f.shareRules selection) ++
  f.spouse.elim [] (fun spouse => f.household.flatMap (f.advanceRules spouse selection ordinal shares))

mutual

def Tree.collectPremises (refs : List String) (root : Tree) : List Premise := match root with
  | .line id legal complete children =>
    [⟨s!"Rechtlich einschlägiger Familienpfad zu {id}", legal, .casePremise, refs⟩,
     ⟨s!"Nachkommen im Zweig {id} vollständig erfasst", complete, .casePremise, refs⟩] ++
      Tree.collectForestPremises refs children
termination_by structural root

def Tree.collectForestPremises (refs : List String) (roots : List Tree) : List Premise :=
  match roots with
  | [] => []
  | first :: remaining => Tree.collectPremises refs first ++ Tree.collectForestPremises refs remaining
termination_by structural roots

end

def Tree.premises (root : Tree) (refs : List String) : List Premise := Tree.collectPremises refs root

def Family.premises (f : Family) : List Premise :=
  f.reviewed.premises ++
  [⟨"Kinderstämme vollständig erfasst", f.descendants.rootsClosed, .casePremise, firstRefs⟩,
   ⟨"Elternpositionen vollständig belegt", f.parents.legalParentRolesComplete, .casePremise, secondRefs⟩,
   ⟨"Keine geeigneten Verwandten der zweiten Ordnung", f.parents.noEligibleSecondOrder, .casePremise, secondRefs⟩,
   ⟨"Großelternpaare vollständig belegt", f.grandparents.legalPairRolesComplete, .casePremise, thirdRefs⟩,
   ⟨"Keine geeigneten Verwandten der dritten Ordnung", f.grandparents.noEligibleThirdOrder, .casePremise, thirdRefs⟩] ++
  f.descendants.roots.flatMap (·.premises firstRefs) ++
  f.parents.pair.elim [] (fun (a, b) => a.premises secondRefs ++ b.premises secondRefs) ++
  f.grandparents.pairs.elim [] (fun ((a, b), (d, e)) => [a,b,d,e].flatMap (·.premises thirdRefs)) ++
  f.distant.flatMap (fun group =>
    let refs := orderRefs group.generation
    [⟨s!"Voreltern der Ordnung {group.generation} vollständig erfasst", group.ancestorsClosed, .casePremise, refs⟩,
     ⟨s!"Abkömmlinge der Ordnung {group.generation} vollständig erfasst", group.descendantsClosed, .casePremise, refs⟩] ++
      (group.ancestors ++ group.descendants).flatMap (fun p => [
        ⟨s!"Rechtlich einschlägige Familienbeziehung von {p.id}", p.legalRelationship, .casePremise, refs⟩,
        ⟨s!"Verwandtschaftsgrad {p.closestDegree} von {p.id} rechtlich ermittelt", p.degreeEstablished, .casePremise, refs⟩]))

def Facts.toPackageCase (f : Facts) : PackageCase :=
  let c := f.context
  let findings := f.findings
  let selection := selectOrder (f.family.ordinalPools c)
  let gaps := match selection with
    | .earlierNotExcluded _ gaps => gaps
    | .chosen _ pool => pool.gaps
    | .noCandidateInListedOrders => []
  let premises := ((findings.flatMap fun b => b.guard.premises) ++ f.family.premises ++ gaps ++
    f.spouseEntitled.premises).eraseDups
  let issues := (if f.shares.isNone then ["Die endgültige Erbenverteilung bleibt in diesem Modell offen."] else []) ++
    (if f.shares.isNone then gaps.map (·.label) else []) ++
    (if f.adoptionFits selection then [] else ["Ein behaupteter Elternstamm berührt eine ausgeschlossene oder offene Adoptionsbeziehung."]) ++
    (if premises.any (fun p => p.evidence == .disputed) then ["Familien- oder Ereignisangaben sind widersprüchlich belegt."] else [])
  ⟨c.id, c.description, findings, some c.asOf, premises, issues⟩

namespace Examples

private def ctx (id description : String) : Context := ⟨id, description, "E", "Nachlass N", 10, 20, .yes, .yes, .yes⟩

private def alive (id : String) : Person := ⟨id, { atFall := .living }⟩
private def died (id : String) : Person := ⟨id, { atFall := .predeceased }⟩
private def stem (id : String) (children : List Tree := []) : Tree := .line id .yes .yes children

private def emptyFamily : Family := {
  legalRelationshipsReviewed := .yes
  descendants := ⟨[], .yes⟩
  parents := { noEligibleSecondOrder := .yes }
  grandparents := { noEligibleThirdOrder := .yes } }

private def descendantFamily : Family := { emptyFamily with
  people := [alive "K1", died "K2", alive "G1", alive "G2", alive "G3", alive "M", alive "V"]
  descendants := ⟨[stem "K1" [stem "G1"], stem "K2" [stem "G2", stem "G3"]], .yes⟩
  parents := ⟨some (stem "M", stem "V"), .yes, .unknown⟩ }

private def descendants : Facts := {
  context := ctx "E1924-stems" "K1 lebt und schließt sein Kind G1 in seinem Stamm aus. K2 ist vorverstorben. G2 und G3 treten in K2s Stamm ein."
  family := descendantFamily
  spouseHistoryClosed := .yes }

private def unknownChildStem : Facts := { descendants with
  context := ctx "E1924-open-family" "Mindestens ein Kind ist belegt. Ob weitere Kinderstämme bestehen, ist ungeklärt."
  family := { descendantFamily with descendants := { descendantFamily.descendants with rootsClosed := .unknown } } }

private def earlierOrderUnknown : Facts := { descendants with
  context := ctx "E1930-prior-open" "Die Eltern leben. Ob der Erblasser Abkömmlinge hatte, bleibt offen."
  family := { descendantFamily with descendants := ⟨[], .unknown⟩ } }

private def conceived : Person := ⟨"F", ⟨.notYetBorn, some 6, .yes, some 14, .yes⟩⟩

private def fetus : Facts := { descendants with
  context := ctx "E1923-live-birth" "F war bei t=10 bereits gezeugt und wurde bei t=14 lebend geboren. Mit Kind K1 kommen zwei Kinder in Betracht."
  family := { emptyFamily with
    people := [alive "K1", conceived]
    descendants := ⟨[stem "K1", stem "F"], .yes⟩ } }

private def fetusOpen : Facts := { fetus with
  context := { (ctx "E1923-birth-not-yet" "Beim Bewertungszeitpunkt t=12 liegt noch keine Lebendgeburt von F vor.") with asOf := 12 } }

private def notConceivedAtDeath : Facts := { fetus with
  context := ctx "E1923-conceived-after" "F wurde erst nach dem Erbfall gezeugt. K1 lebt beim Erbfall."
  family := { fetus.family with people := [alive "K1", { conceived with life := { conceived.life with conceivedAt := some 11 } }] } }

private def bothParents : Facts := { descendants with
  context := ctx "E1925-parents" "Keine Abkömmlinge. Beide Eltern M und V leben."
  family := { emptyFamily with
    people := [alive "M", alive "V"]
    parents := ⟨some (stem "M", stem "V"), .yes, .unknown⟩ } }

private def soleParent : Facts := { bothParents with
  context := ctx "E1925-sole-parent" "V ist vorverstorben und hat keine geeigneten Abkömmlinge. M lebt."
  family := { bothParents.family with people := [alive "M", died "V"] } }

private def parentSubstitution : Facts := { soleParent with
  context := ctx "E1925-replacement" "V ist vorverstorben und seine zwei lebenden Abkömmlinge H1 und H2 treten ein. M lebt."
  family := { soleParent.family with
    people := [alive "M", died "V", alive "H1", alive "H2"]
    parents := ⟨some (stem "M", stem "V" [stem "H1", stem "H2"]), .yes, .unknown⟩ } }

private def adoptedExcluded : Facts := { soleParent with
  context := ctx "E1925-adoption" "Der in der §-1756-Beziehung ausgeschlossene H1 ist im rechtlich geprüften väterlichen Pfad als ausgeschlossen erfasst."
  family := { soleParent.family with
    people := [alive "M", died "V", alive "H1"]
    parents := ⟨some (stem "M", stem "V" [.line "H1" .no .yes []]), .yes, .unknown⟩ }
  adoptions := [{
    candidate := "H1"
    relatedAdoptedPerson := "E"
    excludedStem := ["V", "H1"]
    relevantSection1756Situation := .yes
    relationAsDescribed := .yes }] }

private def adoptionConflict : Facts := { adoptedExcluded with
  context := ctx "E1925-adoption-conflict" "Der als ausgeschlossen befundete rechtliche Pfad wird widersprüchlich gleichzeitig als einschlägig geführt."
  family := { adoptedExcluded.family with parents := ⟨some (stem "M", stem "V" [stem "H1"]), .yes, .unknown⟩ } }

private def multipleStems : Facts := { soleParent with
  context := ctx "E1927-double-stem" "Beide Eltern vorverstorben. Vollgeschwister B gehört beiden Elternstämmen an. H gehört nur zum Stamm V."
  family := { emptyFamily with
    people := [died "M", died "V", alive "B", alive "H"]
    parents := ⟨some (stem "M" [stem "B"], stem "V" [stem "B", stem "H"]), .yes, .unknown⟩ } }

private def allGrandparents : Facts := { descendants with
  context := ctx "E1926-grandparents" "Keine Personen der ersten und zweiten Ordnung. Vier lebende Großeltern in den beiden rechtlich belegten Paaren."
  family := { emptyFamily with
    people := [alive "A", alive "B", alive "C", alive "D"]
    grandparents := { pairs := some ((stem "A", stem "B"), (stem "C", stem "D")), legalPairRolesComplete := .yes } } }

private def otherGrandparentPair : Facts := { allGrandparents with
  context := ctx "E1926-redistribution" "Beide Großelternpaare sind vorverstorben. Nur Großelternteil B hinterlässt mit U einen berücksichtigungsfähigen Abkömmling."
  family := { allGrandparents.family with
    people := [died "A", died "B", died "C", died "D", alive "U"]
    grandparents := {
      pairs := some ((stem "A", stem "B" [stem "U"]), (stem "C", stem "D"))
      legalPairRolesComplete := .yes } } }

private def candidate (id : String) (grade : Nat) : DistantCandidate := ⟨id, .yes, some grade, .yes⟩

private def greatLiving : Facts := { descendants with
  context := ctx "E1928-living-ancestors" "Zwei lebende Urgroßeltern und ein Abkömmling aus der vierten Ordnung sind erfasst."
  family := { emptyFamily with
    people := [alive "A", alive "B", alive "U"]
    distant := [⟨4, [candidate "A" 3, candidate "B" 3], .yes, [candidate "U" 4], .yes⟩] } }

private def greatNearest : Facts := { greatLiving with
  context := ctx "E1928-nearest" "Die erfassten Urgroßeltern sind verstorben. Abkömmlinge U und W haben Grad 4, ein weiterer Grad 5."
  family := { emptyFamily with
    people := [died "A", died "B", alive "U", alive "W", alive "X"]
    distant := [⟨4, [candidate "A" 3, candidate "B" 3], .yes,
      [candidate "U" 4, candidate "W" 4, candidate "X" 5], .yes⟩] } }

private def furtherNearest : Facts := { greatNearest with
  context := ctx "E1929-nearest" "Die vierte Ordnung ist leer. Unter den Abkömmlingen der vorverstorbenen Voreltern fünfter Ordnung entscheidet der Grad."
  family := { greatNearest.family with distant := [⟨4, [], .yes, [], .yes⟩,
    ⟨5, [candidate "A" 4, candidate "B" 4], .yes, [candidate "U" 5, candidate "W" 6], .yes⟩] } }

private def unknownDegree : Facts := { greatNearest with
  context := ctx "E1928-degree-open" "Erbfähige Abkömmlinge sind festgestellt. Der rechtlich relevante Grad einer Person ist offen."
  family := { greatNearest.family with distant := [⟨4, [candidate "A" 3, candidate "B" 3], .yes,
    [candidate "U" 4, { id := "W", legalRelationship := .yes }], .yes⟩] } }

private def spouse : Spouse := {
  id := "S", existingMarriageAtFall := .yes, divorceRequirements := .no, decedentEntitledToAnnulment := .no,
  separationOfProperty := .no, adjustmentUnder1371 := .noneEstablished }

private def spouseFirst : Facts := { descendants with
  context := ctx "E1931-one-quarter" "Überlebende Eheperson S erbt neben der ersten Ordnung. Gütertrennung und weitere Quotenänderung sind ausgeschlossen."
  family := { descendants.family with people := alive "S" :: descendants.family.people }
  spouse := some spouse }

private def spouseSecond : Facts := { bothParents with
  context := ctx "E1931-one-half" "Überlebende Eheperson S lebt bei Erbfall und erbt neben beiden Eltern."
  family := { bothParents.family with people := alive "S" :: bothParents.family.people }
  spouse := some spouse }

private def mixedGrandparents : Facts := { allGrandparents with
  context := ctx "E1931-mixed-grandparents" "Großelternteil A lebt. Bei B tritt U ein. Das andere Paar ist vorverstorben und ohne Abkömmlinge. S ist überlebende Eheperson."
  family := { allGrandparents.family with
    people := [alive "S", alive "A", died "B", died "C", died "D", alive "U"]
    grandparents := {
      pairs := some ((stem "A", stem "B" [stem "U"]), (stem "C", stem "D"))
      legalPairRolesComplete := .yes } }
  spouse := some spouse }

private def soleSpouse : Facts := { otherGrandparentPair with
  context := ctx "E1931-sole" "S überlebt. Weder frühere Ordnungen noch lebende Großeltern sind vorhanden. U ist lediglich ein Großelternabkömmling."
  family := { otherGrandparentPair.family with people := alive "S" :: otherGrandparentPair.family.people }
  spouse := some spouse }

private def separateProperty : Facts := { spouseFirst with
  context := ctx "E1931-separation" "Gütertrennung. S erbt neben K1 und dem Stamm K2. G2 und G3 treten für K2 ein."
  spouse := some { spouse with separationOfProperty := .yes } }

private def assessedAdjustment : Facts := { spouseFirst with
  context := ctx "E1931-external-adjustment" "Die familienrechtliche Auswirkung auf S ist extern geprüft. Die Endquote von S beträgt danach 1/2."
  spouse := some { spouse with adjustmentUnder1371 := .finalSpouseShare (mkRat 1 2) } }

private def adjustmentPending : Facts := { spouseFirst with
  context := ctx "E1931-adjustment-open" "Die Ausgangsquote von S ist unabhängig festgestellt. Die Beurteilung zu § 1371 steht aus."
  spouse := some { spouse with adjustmentUnder1371 := .openResult } }

private def gift (id : String) (needed : Evidence) : HouseholdItem := ⟨id, .yes, .no, .no, .yes, needed⟩
private def item (id : String) (needed : Evidence) : HouseholdItem := ⟨id, .yes, .yes, .no, .no, needed⟩
private def accessory : HouseholdItem := ⟨"Zubehoer", .yes, .yes, .yes, .no, .yes⟩

private def advanceSecond : Facts := { spouseSecond with
  context := ctx "E1932-second" "S erbt neben Verwandten zweiter Ordnung. Haushaltsschrank und Hochzeitsgeschenk sind Nachlassgegenstände. Ein Grundstückszubehör ist ebenfalls erfasst."
  household := [item "Schrank" .no, gift "Geschenk" .unknown, accessory] }

private def advanceFirst : Facts := { spouseFirst with
  context := ctx "E1932-first" "S erbt neben Kindern. Schrank ist für einen angemessenen Haushalt nötig, Geschenk nicht. Beim Tisch ist der Bedarf ungeklärt."
  household := [item "Schrank" .yes, gift "Geschenk" .no, item "Tisch" .unknown] }

private def advanceGrandparent : Facts := { mixedGrandparents with
  context := ctx "E1932-grandparent" "S erbt neben dem lebenden Großelternteil A. Schrank gehört zum ehelichen Haushalt und zum Nachlass."
  household := [item "Schrank" .unknown] }

private def advanceSole : Facts := { soleSpouse with
  context := ctx "E1932-sole" "S erbt allein. Der Schrank ist Teil des Nachlasses."
  household := [item "Schrank" .yes] }

private def divorceExclusion : Facts := { spouseFirst with
  context := ctx "E1933-divorce" "Scheidungsvoraussetzungen beim Erbfall und Zustimmung des Erblassers zur Scheidung sind belegt."
  spouse := some { spouse with
    divorceRequirements := .yes
    decedentAppliedForDivorce := .no
    decedentConsentedToDivorce := .yes }
  household := [item "Schrank" .yes] }

private def annulmentExclusion : Facts := { spouseSecond with
  context := ctx "E1933-annulment" "Der Erblasser war zur Eheaufhebung berechtigt und hatte den Antrag gestellt. Die Unterhaltsvoraussetzungen wurden gesondert positiv festgestellt."
  spouse := some { spouse with
    decedentEntitledToAnnulment := .yes
    decedentAppliedForAnnulment := .yes
    maintenanceRequirements := .yes } }

private def uncertainDivorce : Facts := { spouseFirst with
  context := ctx "E1933-divorce-open" "Die Voraussetzungen der Scheidung beim Erbfall sind belegt. Antrag des Erblassers und seine Zustimmung sind noch nicht geklärt."
  spouse := some { spouse with divorceRequirements := .yes } }

private def noRelative : Facts := { descendants with
  context := ctx "E1930-no-fiction" "Die eingefügten Familiengruppen sind leer. Es wird kein Erbe aus fehlenden Angaben über fernere Personen abgeleitet."
  family := emptyFamily }

private def cases : List Facts := [descendants, unknownChildStem, earlierOrderUnknown, fetus, fetusOpen,
  notConceivedAtDeath, bothParents, soleParent, parentSubstitution, adoptedExcluded, adoptionConflict,
  multipleStems, allGrandparents, otherGrandparentPair, greatLiving, greatNearest, furtherNearest,
  unknownDegree, spouseFirst, spouseSecond, mixedGrandparents, soleSpouse, separateProperty, assessedAdjustment,
  adjustmentPending, advanceSecond, advanceFirst, advanceGrandparent, advanceSole, divorceExclusion,
  annulmentExclusion, uncertainDivorce, noRelative]

end Examples

private def sharesFor (f : Facts) (person : String) : Option Rat :=
  f.shares.map (fun allocated => shareSum (allocated.filter (·.person == person)))

private def namedShares (f : Facts) (person : String) : Option (List Rat) :=
  f.shares.map (fun allocated => (allocated.filter (·.person == person)).map (·.quota))

private def supported (f : Facts) (id : String) : Bool :=
  f.findings.any (fun branch => branch.id == id && branch.supported)

private def refuted (f : Facts) (id : String) : Bool :=
  f.findings.any (fun branch => branch.id == id && branch.guard.established false)

private def unresolved (f : Facts) (id : String) : Bool :=
  f.findings.any (fun branch => branch.id == id && !branch.supported && !branch.guard.established false)

open Examples in
theorem universalAndCapacityChecked :
    supported descendants "estate-as-whole" = true ∧ supported descendants "coheir-share-0" = true ∧
    supported fetus "birth-fiction-F" = true ∧ sharesFor fetus "F" = some (mkRat 1 2) ∧
    unresolved fetusOpen "birth-fiction-F" = true ∧ fetusOpen.shares = none ∧
    refuted notConceivedAtDeath "birth-fiction-F" = true ∧ sharesFor notConceivedAtDeath "K1" = some 1 := by decide

open Examples in
theorem firstOrderChecked :
    sharesFor descendants "K1" = some (mkRat 1 2) ∧ sharesFor descendants "G1" = some 0 ∧
    sharesFor descendants "G2" = some (mkRat 1 4) ∧ sharesFor descendants "G3" = some (mkRat 1 4) ∧
    supported descendants "later-order-excluded-2" = true ∧
    supported unknownChildStem "nearest-existing-order" = true ∧ unknownChildStem.shares = none ∧
    unresolved earlierOrderUnknown "prior-order-not-ruled-out" = true ∧ earlierOrderUnknown.shares = none ∧
    supported noRelative "no-candidate-in-listed-orders" = true ∧ noRelative.shares = none := by decide

open Examples in
theorem secondOrderChecked :
    sharesFor bothParents "M" = some (mkRat 1 2) ∧ sharesFor bothParents "V" = some (mkRat 1 2) ∧
    sharesFor soleParent "M" = some 1 ∧ sharesFor parentSubstitution "H1" = some (mkRat 1 4) ∧
    sharesFor parentSubstitution "H2" = some (mkRat 1 4) ∧
    supported adoptedExcluded "adoption-second-order-H1" = true ∧
    sharesFor adoptedExcluded "M" = some 1 ∧ adoptionConflict.shares = none := by decide

open Examples in
theorem thirdOrderChecked :
    sharesFor allGrandparents "A" = some (mkRat 1 4) ∧ sharesFor allGrandparents "D" = some (mkRat 1 4) ∧
    sharesFor otherGrandparentPair "U" = some 1 ∧
    sharesFor mixedGrandparents "A" = some (mkRat 1 4) ∧ sharesFor mixedGrandparents "U" = some 0 := by decide

open Examples in
theorem multipleStemsChecked :
    namedShares multipleStems "B" = some [mkRat 1 2, mkRat 1 4] ∧
    sharesFor multipleStems "B" = some (mkRat 3 4) ∧
    sharesFor multipleStems "H" = some (mkRat 1 4) ∧
    supported multipleStems "multiple-stems-B" = true := by decide

open Examples in
theorem distantOrdersChecked :
    sharesFor greatLiving "A" = some (mkRat 1 2) ∧ sharesFor greatLiving "B" = some (mkRat 1 2) ∧
    sharesFor greatLiving "U" = some 0 ∧
    sharesFor greatNearest "U" = some (mkRat 1 2) ∧ sharesFor greatNearest "X" = some 0 ∧
    sharesFor furtherNearest "U" = some 1 ∧ sharesFor furtherNearest "W" = some 0 ∧
    unknownDegree.shares = none := by decide

open Examples in
theorem spousalSharesChecked :
    sharesFor spouseFirst "S" = some (mkRat 1 4) ∧ sharesFor spouseSecond "S" = some (mkRat 1 2) ∧
    sharesFor mixedGrandparents "S" = some (mkRat 3 4) ∧ sharesFor soleSpouse "S" = some 1 ∧
    sharesFor soleSpouse "U" = some 0 ∧ sharesFor separateProperty "S" = some (mkRat 1 3) ∧
    sharesFor separateProperty "K1" = some (mkRat 1 3) ∧ sharesFor separateProperty "G2" = some (mkRat 1 6) ∧
    sharesFor assessedAdjustment "S" = some (mkRat 1 2) ∧
    adjustmentPending.shares = none ∧ supported adjustmentPending "spouse-base-share" = true := by decide

open Examples in
theorem advanceChecked :
    supported advanceSecond "household-advance-general-Schrank" = true ∧
    supported advanceSecond "household-advance-general-Geschenk" = true ∧
    refuted advanceSecond "household-advance-general-Zubehoer" = true ∧
    supported advanceFirst "household-advance-need-Schrank" = true ∧
    refuted advanceFirst "household-advance-need-Geschenk" = true ∧
    unresolved advanceFirst "household-advance-need-Tisch" = true ∧
    supported advanceGrandparent "household-advance-general-Schrank" = true ∧
    supported advanceGrandparent "advance-legacy-law-Schrank" = true ∧
    refuted advanceSole "household-advance-general-Schrank" = true := by decide

open Examples in
theorem spouseExclusionChecked :
    supported divorceExclusion "spouse-excluded-divorce" = true ∧ sharesFor divorceExclusion "S" = some 0 ∧
    refuted divorceExclusion "household-advance-need-Schrank" = true ∧
    supported annulmentExclusion "spouse-excluded-annulment" = true ∧
    supported annulmentExclusion "maintenance-after-exclusion" = true ∧
    supported annulmentExclusion "maintenance-requirements-assessed" = true ∧
    uncertainDivorce.shares = none := by decide

def package : Package := ⟨"intestate-succession", "Gesetzliche Erbfolge, Erbfähigkeit und Ehegattenerbrecht",
  Examples.cases.map Facts.toPackageCase⟩

end GermanLegalLean.BGB.IntestateSuccession
