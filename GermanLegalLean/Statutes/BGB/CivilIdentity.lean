import GermanLegalLean.Statutes.BGB.PerformanceBreach

namespace GermanLegalLean.BGB.CivilIdentity

open PerformanceBreach (Occurrence Record)

abbrev birthSource := "bgb.1.1.capacity-at-completed-birth"
abbrev settlementSource := "bgb.7.1.1.settlement"
abbrev severalSource := "bgb.7.2.1.concurrent-residences"
abbrev abandonSource := "bgb.7.3.1.abandonment"
abbrev representativeSource := "bgb.8.1.representative-will"
abbrev stationSource := "bgb.9.1.1.current-station"
abbrev lastStationSource := "bgb.9.1.2.last-domestic-station"
abbrev soldierExceptionSource := "bgb.9.2.1.exceptions"
abbrev parentResidenceSource := "bgb.11.1.parent-residence"
abbrev excludedParentSource := "bgb.11.1.parent-personal-custody-exception"
abbrev otherGuardianSource := "bgb.11.2.other-care-holder"
abbrev retentionSource := "bgb.11.3.valid-termination"
abbrev contestSource := "bgb.12.1.name-dispute"
abbrev useSource := "bgb.12.1.unauthorized-same-name-use"
abbrev injunctionSource := "bgb.12.2.injunction"
abbrev consumerSource := "bgb.13.1.consumer"
abbrev businessSource := "bgb.14.1.1.business-actor"
abbrev partnershipSource := "bgb.14.2.1.legally-capable-partnership"

inductive Effect where
  | legalCapacityBegins | residenceEstablished | residenceAbandoned | concurrentResidences
  | representationPreventsChange | residenceAtStation | soldierRuleExcluded
  | sharesResidence | excludedParentResidence | keepsResidence
  | mayDemandRemoval | maySueForInjunction | consumer | businessActor | partnershipCapacity
  deriving BEq, Repr

def Effect.text : Effect → String
  | .legalCapacityBegins => "Die Rechtsfähigkeit der bezeichneten Person beginnt mit der vollendeten Lebendgeburt."
  | .residenceEstablished => "Am bezeichneten Ort wird ein Wohnsitz begründet."
  | .residenceAbandoned => "Der bezeichnete Wohnsitz ist aufgehoben."
  | .concurrentResidences => "Die jeweils festgestellten Wohnsitze bestehen gleichzeitig."
  | .representationPreventsChange => "Der für die bezeichnete Wohnsitzänderung erforderliche Wille des gesetzlichen Vertreters fehlt."
  | .residenceAtStation => "Der bezeichnete Standort gilt als Wohnsitz nach § 9 Abs. 1."
  | .soldierRuleExcluded => "§ 9 Abs. 1 findet auf den bezeichneten Soldaten in dieser Lage keine Anwendung."
  | .sharesResidence => "Das minderjährige Kind teilt den bezeichneten Wohnsitz der sorgeberechtigten Person."
  | .excludedParentResidence => "Die gemeinsame Elternschaft allein vermittelt diesen Wohnsitz nicht, weil das Recht zur Personensorge fehlt."
  | .keepsResidence => "Das Kind behält den bezeichneten Wohnsitz bis zu dessen rechtsgültiger Aufhebung."
  | .mayDemandRemoval => "Gegen die bezeichnete Person kann Beseitigung der Namensbeeinträchtigung verlangt werden."
  | .maySueForInjunction => "Wegen drohender weiterer Namensbeeinträchtigungen kann im bezeichneten Umfang auf Unterlassung geklagt werden."
  | .consumer => "Die natürliche Person handelt bei diesem Rechtsgeschäft als Verbraucher."
  | .businessActor => "Der bezeichnete Beteiligte handelt bei diesem Rechtsgeschäft als Unternehmer."
  | .partnershipCapacity => "Die bezeichnete Personengesellschaft ist im Sinne des § 14 Abs. 2 rechtsfähig."

structure BirthFacts where
  person : String
  asOf : Tick
  completedBirth : Record Occurrence := {}
  bornAlive : Evidence := .unknown
  deriving Repr

def birthRule (f : BirthFacts) : Branch Effect :=
  ⟨"civil-capacity-upon-birth", [birthSource], f.person, .legalCapacityBegins, .all [
    .check "Bezeichneter Mensch ist identifiziert" (!f.person.isEmpty),
    f.completedBirth.guard "Vollendung der Geburt" [birthSource]
      (·.observed f.asOf "Vollendung der Geburt der bezeichneten Person" [birthSource]),
    .fact "Lebendgeburt ist festgestellt" f.bornAlive [birthSource]],
    f.completedBirth.selected.map (·.atTime)⟩

inductive ResidenceChange where
  | establish | endResidence
  deriving BEq, Repr

inductive CapacityState where
  | full | limited | none | unknown | disputed
  deriving Repr

def CapacityState.needsRepresentative : CapacityState → Evidence
  | .full => .no | .limited | .none => .yes | .unknown => .unknown | .disputed => .disputed

structure ResidenceFacts where
  person : String
  place : String
  asOf : Tick
  change : ResidenceChange
  event : Occurrence
  permanentSettlement : Evidence := .unknown
  dissolution : Evidence := .unknown
  intentToAbandon : Evidence := .unknown
  heldResidenceBeforeChange : Evidence := .unknown
  capacityAtChange : CapacityState := .unknown
  competentRepresentativeWantsThisChange : Evidence := .unknown
  deriving Repr

def residenceRules (f : ResidenceFacts) : List (Branch Effect) :=
  let subject := s!"{f.person} am Ort {f.place}"
  let (source, id, effect, facts) := match f.change with
    | .establish => (settlementSource, "residence-permanently-settled", Effect.residenceEstablished,
        Guard.fact "Ständige Niederlassung am bezeichneten Ort" f.permanentSettlement [settlementSource])
    | .endResidence => (abandonSource, "residence-dissolved-with-intent", .residenceAbandoned, .all [
        .fact "Bisheriger Wohnsitz an diesem Ort" f.heldResidenceBeforeChange [abandonSource],
        .fact "Tatsächliche Aufhebung der Niederlassung" f.dissolution [abandonSource],
        .fact "Wille zur Aufgabe dieser Niederlassung" f.intentToAbandon [abandonSource]])
  let scope := Guard.all [
    .check "Person und Ort sind identifiziert" (!f.person.isEmpty && !f.place.isEmpty),
    f.event.observed f.asOf "Tatsächliche Wohnsitzänderung" [source], facts]
  let required := Guard.fact "Die Person ist beim bezeichneten Vorgang geschäftsunfähig oder beschränkt geschäftsfähig"
    f.capacityAtChange.needsRepresentative [representativeSource]
  let authorized := Guard.fact "Der zuständige gesetzliche Vertreter will gerade diese Änderung"
    f.competentRepresentativeWantsThisChange [representativeSource]
  [⟨id, [source], subject, effect, .all [scope, .any [.deny required, .all [required, authorized]]], some f.event.atTime⟩,
   ⟨"representative-will-required-and-missing", [representativeSource], subject, .representationPreventsChange,
     .all [scope, required, .deny authorized], some f.event.atTime⟩]

structure Located where
  place : String
  atTime : Tick
  established : Evidence := .unknown
  deriving Repr

def Located.isCurrent (place : Located) (reference : Tick) (label source : String) : Guard := .all [
  .check s!"{label}: Ort {place.place} vorhanden und Sachstand t={place.atTime} entspricht t={reference}"
    (!place.place.isEmpty && place.atTime == reference),
  .fact label place.established [source]]

def concurrentResidenceRule (person : String) (asOf : Tick) (places : List Located) : Branch Effect :=
  let distinctPairs := places.flatMap fun a => places.map fun b => .all [
    Guard.check "Zwei verschiedene Wohnsitzorte" (a.place != b.place),
    a.isCurrent asOf "Erster Wohnsitz am selben Bewertungszeitpunkt" severalSource,
    b.isCurrent asOf "Zweiter Wohnsitz am selben Bewertungszeitpunkt" severalSource]
  ⟨"residences-can-coexist", [severalSource], person, .concurrentResidences,
    .all [.check "Person identifiziert" (!person.isEmpty), .any distinctPairs], some asOf⟩

structure SoldierFacts where
  person : String
  asOf : Tick
  soldier : Evidence := .unknown
  onlyCompulsoryService : Evidence := .unknown
  canEstablishIndependently : Evidence := .unknown
  station : Record Located := {}
  hasDomesticStation : Evidence := .unknown
  lastDomesticStation : Record Located := {}
  deriving Repr

def soldierRules (f : SoldierFacts) : List (Branch Effect) :=
  let applicable := Guard.all [
    .check "Bezeichneter Soldat ist identifiziert" (!f.person.isEmpty),
    .fact "Soldateneigenschaft am Bewertungszeitpunkt" f.soldier [stationSource]]
  let exception := Guard.any [
    .fact "Wehrdienst allein aufgrund Wehrpflicht" f.onlyCompulsoryService [soldierExceptionSource],
    .deny (.fact "Kann selbstständig einen Wohnsitz begründen" f.canEstablishIndependently [soldierExceptionSource])]
  let domestic := Guard.fact "Ein aktueller Standort im Inland besteht" f.hasDomesticStation [lastStationSource]
  let first := f.station.guard "Aktueller Inlandsstandort" [stationSource]
    (·.isCurrent f.asOf "Aktueller Standort im Inland" stationSource)
  let noDomestic := Guard.all [.deny domestic,
    .check "Die Akte enthält keinen widersprechenden belegten aktuellen Inlandsstandort" (!first.established)]
  let last := f.lastDomesticStation.guard "Letzter Inlandsstandort" [lastStationSource] fun place => .all [
    .check "Letzter Inlandsstandort lag vor dem aktuellen Sachstand" (!place.place.isEmpty && place.atTime ≤ f.asOf),
    .fact s!"{place.place} ist letzter Standort im Inland" place.established [lastStationSource]]
  let subject := fun (record : Record Located) => f.person ++ (record.selected.map (" am Ort " ++ ·.place)).getD ""
  [⟨"soldier-current-station-residence", [stationSource], subject f.station, .residenceAtStation,
     .all [applicable, .deny exception, domestic, first], none⟩,
   ⟨"soldier-last-domestic-station-residence", [lastStationSource], subject f.lastDomesticStation, .residenceAtStation,
     .all [applicable, .deny exception, noDomestic, last], none⟩,
   ⟨"soldier-station-rules-exception", [soldierExceptionSource], f.person, .soldierRuleExcluded,
     .all [applicable, exception], none⟩]

structure CareResidence where
  caregiver : String
  residence : Located
  isParent : Evidence := .unknown
  rightOfPersonalCustody : Evidence := .unknown
  deriving Repr

structure ChildFacts where
  child : String
  asOf : Tick
  minor : Evidence := .unknown
  potentialShared : List CareResidence := []
  allParentsLackRightOfPersonalCustody : Evidence := .unknown
  previouslyShared : Option Located := none
  laterValidTerminationOfThisResidence : Record Occurrence := {}
  deriving Repr

def childRules (f : ChildFacts) : List (Branch Effect) :=
  let name := Guard.check "Bezeichnetes Kind identifiziert" (!f.child.isEmpty)
  let minor := Guard.fact "Bezeichnete Person ist minderjährig" f.minor [parentResidenceSource, otherGuardianSource]
  let contradictsAbsenceOfParentalCustody := f.potentialShared.any fun entry =>
    entry.isParent == .yes && entry.rightOfPersonalCustody == .yes
  let careFindings := f.potentialShared.flatMap fun entry =>
    let facts := Guard.all [name, minor,
      .check "Bezeichnete sorgeberechtigte Person ist vom Kind verschieden"
        (!entry.caregiver.isEmpty && entry.caregiver != f.child),
      entry.residence.isCurrent f.asOf s!"Wohnsitz der Person {entry.caregiver}" parentResidenceSource]
    let parent := Guard.fact "Die Person ist ein Elternteil" entry.isParent [parentResidenceSource]
    let care := Guard.fact "Recht zur Personensorge für dieses Kind" entry.rightOfPersonalCustody [excludedParentSource]
    let subject := s!"{f.child} am Ort {entry.residence.place} ({entry.caregiver})"
    [Branch.mk ("child-shares-parent-residence-" ++ entry.caregiver) [parentResidenceSource] subject
      .sharesResidence (.all [facts, parent, care]) (some f.asOf),
     ⟨"child-no-derived-parent-residence-" ++ entry.caregiver, [excludedParentSource], subject, .excludedParentResidence,
      .all [facts, parent, .deny care], some f.asOf⟩,
     ⟨"child-shares-other-caregiver-residence-" ++ entry.caregiver, [otherGuardianSource], subject, .sharesResidence,
      .all [facts, .deny parent, care,
        .fact "Keinem Elternteil steht das Recht zur Personensorge zu" f.allParentsLackRightOfPersonalCustody [otherGuardianSource],
        .check "Die Akte enthält keine ausdrücklich widersprechende Elternfeststellung"
          !contradictsAbsenceOfParentalCustody], some f.asOf⟩]
  careFindings ++ f.previouslyShared.toList.map fun old =>
    let ceased := f.laterValidTerminationOfThisResidence.guard "Rechtsgültige Aufhebung gerade dieses Wohnsitzes"
      [retentionSource] fun event => .all [
        event.observed f.asOf "Rechtsgültige Aufhebung gerade dieses Wohnsitzes" [retentionSource],
        .check "Aufhebung liegt nach der maßgeblichen Wohnsitzbegründung" (old.atTime < event.atTime)]
    ⟨"child-existing-residence-retained", [retentionSource], s!"{f.child} am Ort {old.place}", .keepsResidence,
      .all [name, .check "Bereits begründeter Wohnsitz liegt zeitlich vor oder bei der Bewertung"
          (!old.place.isEmpty && old.atTime ≤ f.asOf),
        .fact "Der Wohnsitz wurde für dieses Kind vorher rechtsgültig begründet" old.established [retentionSource],
        .deny ceased], none⟩

structure NameFacts where
  claimant : String
  other : String
  name : String
  entitled : Evidence := .unknown
  disputesEntitlement : Evidence := .unknown
  otherUsesSameName : Evidence := .unknown
  otherUnauthorized : Evidence := .unknown
  injuryToInterest : Evidence := .unknown
  furtherImpairmentLikely : Evidence := .unknown
  deriving Repr

def nameRules (f : NameFacts) : List (Branch Effect) :=
  let scope := Guard.all [
    .check "Name und zwei verschiedene Beteiligte sind identifiziert"
      (!f.claimant.isEmpty && !f.other.isEmpty && !f.name.isEmpty && f.claimant != f.other),
    .fact "Berechtigung zur Führung gerade dieses Namens" f.entitled [contestSource, useSource]]
  let dispute := Guard.fact "Die bezeichnete Person bestreitet diese Berechtigung" f.disputesEntitlement [contestSource]
  let misuse := Guard.all [
    .fact "Der andere führt denselben Namen" f.otherUsesSameName [useSource],
    .fact "Die Führung durch den anderen ist unbefugt" f.otherUnauthorized [useSource],
    .fact "Gerade dieser Gebrauch verletzt das Interesse des Berechtigten" f.injuryToInterest [useSource]]
  let subject := s!"{f.claimant} gegenüber {f.other} hinsichtlich {f.name}"
  [⟨"name-removal-for-dispute", [contestSource], subject, .mayDemandRemoval, .all [scope, dispute], none⟩,
   ⟨"name-removal-for-unauthorized-use", [useSource], subject, .mayDemandRemoval, .all [scope, misuse], none⟩,
   ⟨"name-injunction-further-impairment", [injunctionSource], subject, .maySueForInjunction,
     .all [scope, .any [dispute, misuse], .fact "Weitere Beeinträchtigungen sind zu besorgen"
       f.furtherImpairmentLikely [injunctionSource]], none⟩]

inductive Participant where
  | naturalPerson | juridicalPerson | association | other | unknown | disputed
  deriving Repr

structure TransactionFacts where
  party : String
  asOf : Tick
  act : Occurrence
  participant : Participant := .unknown
  predominantlyOutsideBusinessAndIndependentOccupation : Evidence := .unknown
  actedInBusinessOrIndependentOccupation : Evidence := .unknown
  canAcquireRights : Evidence := .unknown
  canIncurObligations : Evidence := .unknown
  deriving Repr

def TransactionFacts.kindMatches (f : TransactionFacts) (label : String) (test : Participant → Bool)
    (source : String) : Guard := .fact label (match f.participant with
  | .unknown => .unknown | .disputed => .disputed
  | kind => if test kind then .yes else .no) [source]

def statusRules (f : TransactionFacts) : List (Branch Effect) :=
  let named := Guard.check "Handelnde Person und Geschäft eindeutig benannt" (!f.party.isEmpty && !f.act.name.isEmpty)
  let acted := Guard.all [named, f.act.observed f.asOf "Abschluss des bezeichneten Rechtsgeschäfts" [consumerSource, businessSource]]
  let natural := f.kindMatches "Handelnde Person ist eine natürliche Person" (fun | .naturalPerson => true | _ => false) consumerSource
  let association := f.kindMatches "Handelnder Verband ist eine Personengesellschaft" (fun | .association => true | _ => false) partnershipSource
  let capacity := Guard.all [association,
    .fact "Gesellschaft ist fähig, Rechte zu erwerben" f.canAcquireRights [partnershipSource],
    .fact "Gesellschaft ist fähig, Verbindlichkeiten einzugehen" f.canIncurObligations [partnershipSource]]
  let organization := f.kindMatches "Handelnde Person ist eine juristische Person" (fun | .juridicalPerson => true | _ => false) businessSource
  let subject := s!"{f.party} beim Geschäft {f.act.name}"
  [⟨"consumer-primarily-private-purpose", [consumerSource], subject, .consumer, .all [acted, natural,
     .fact "Geschäftszwecke fallen überwiegend weder unter Gewerbe noch unter selbstständige berufliche Tätigkeit"
       f.predominantlyOutsideBusinessAndIndependentOccupation [consumerSource]], some f.act.atTime⟩,
   ⟨"business-actor-in-transaction", [businessSource], subject, .businessActor,
     .all [acted, .any [natural, organization, capacity],
       .fact "Beteiligter handelt bei gerade diesem Geschäft in Ausübung seiner gewerblichen oder selbstständigen beruflichen Tätigkeit"
         f.actedInBusinessOrIndependentOccupation [businessSource]], some f.act.atTime⟩,
   ⟨"association-can-acquire-rights-and-obligations", [partnershipSource], f.party, .partnershipCapacity,
     .all [.check "Personengesellschaft ist identifiziert" (!f.party.isEmpty), capacity], none⟩]


private def taken (label : String) (time : Tick) : Occurrence := ⟨label, time, .yes⟩
private def only (value : α) : Record α := ⟨some value, .yes⟩
private def emptyDiary : Record α := { closed := .yes }

def demoBirth : BirthFacts := {
  person := "Kind K", asOf := 20, completedBirth := only (taken "Lebendgeburt" 12), bornAlive := .yes }

def demoSettlement : ResidenceFacts := {
  person := "Person P", place := "Ort A", asOf := 20, change := .establish,
  event := taken "Niederlassung" 12, permanentSettlement := .yes, capacityAtChange := .full }

def demoMove : ResidenceFacts := { demoSettlement with
  change := .endResidence, event := taken "Aufhebung der Niederlassung" 17,
  heldResidenceBeforeChange := .yes, dissolution := .yes, intentToAbandon := .yes }

def demoPlaces : List Located := [⟨"Ort A", 20, .yes⟩, ⟨"Ort B", 20, .yes⟩]

def demoSoldier : SoldierFacts := {
  person := "Soldat S", asOf := 20, soldier := .yes, onlyCompulsoryService := .no, canEstablishIndependently := .yes,
  station := only ⟨"Aktueller Inlandsstandort", 20, .yes⟩, hasDomesticStation := .yes,
  lastDomesticStation := only ⟨"Letzter Inlandsstandort", 11, .yes⟩ }

def careAt (person place : String) (parent care : Evidence) : CareResidence :=
  ⟨person, ⟨place, 20, .yes⟩, parent, care⟩

def demoChild : ChildFacts := {
  child := "Kind K", asOf := 20, minor := .yes,
  potentialShared := [careAt "Mitte" "Ort A" .yes .yes, careAt "Falk" "Ort B" .yes .no],
  allParentsLackRightOfPersonalCustody := .no, previouslyShared := some ⟨"Ort C", 4, .yes⟩,
  laterValidTerminationOfThisResidence := emptyDiary }

def demoGuardian : ChildFacts := { demoChild with
  allParentsLackRightOfPersonalCustody := .yes,
  potentialShared := [careAt "Mitte" "Ort A" .yes .no, careAt "Georg" "Ort D" .no .yes] }

def demoName : NameFacts := {
  claimant := "Person P", other := "Person Q", name := "Falk", entitled := .yes, disputesEntitlement := .yes,
  otherUsesSameName := .no, otherUnauthorized := .no, injuryToInterest := .no, furtherImpairmentLikely := .no }

def demoMisuse : NameFacts := { demoName with
  disputesEntitlement := .no, otherUsesSameName := .yes,
  otherUnauthorized := .yes, injuryToInterest := .yes, furtherImpairmentLikely := .yes }

def demoPrivate : TransactionFacts := {
  party := "Person P", asOf := 20, act := taken "Bestellung K" 14, participant := .naturalPerson,
  predominantlyOutsideBusinessAndIndependentOccupation := .yes, actedInBusinessOrIndependentOccupation := .no }

def demoProfessional : TransactionFacts := { demoPrivate with
  act := taken "Betriebsgeschäft H" 16,
  predominantlyOutsideBusinessAndIndependentOccupation := .no, actedInBusinessOrIndependentOccupation := .yes }

def demoAssociation : TransactionFacts := { demoProfessional with
  party := "Gesellschaft V", participant := .association,
  canAcquireRights := .yes, canIncurObligations := .yes }

def has (rules : List (Branch Effect)) (effect : Effect) : Bool :=
  (supportedBranches rules).any (·.outcome == effect)

def held (rules : List (Branch Effect)) (id : String) : Bool :=
  (supportedBranches rules).any (·.id == id)

theorem capacityDependsOnCompletedLiveBirth :
    (birthRule demoBirth).supported = true ∧
    (birthRule demoBirth).eventAt = some 12 ∧
    (birthRule { demoBirth with asOf := 11 }).supported = false ∧
    (birthRule { demoBirth with bornAlive := .no }).supported = false ∧
    (birthRule { demoBirth with bornAlive := .unknown }).supported = false := by decide

theorem settlementAndDissolutionRequireDifferentFacts :
    has (residenceRules demoSettlement) .residenceEstablished = true ∧
    has (residenceRules { demoSettlement with permanentSettlement := .no }) .residenceEstablished = false ∧
    has (residenceRules demoMove) .residenceAbandoned = true ∧
    has (residenceRules { demoMove with intentToAbandon := .no }) .residenceAbandoned = false ∧
    has (residenceRules { demoMove with dissolution := .no }) .residenceAbandoned = false := by decide

theorem severalResidencesOnlyAtSameReferenceTime :
    (concurrentResidenceRule "P" 20 demoPlaces).supported = true ∧
    (concurrentResidenceRule "P" 19 demoPlaces).supported = false ∧
    (concurrentResidenceRule "P" 20 [⟨"Ort A", 20, .yes⟩, ⟨"Ort A", 20, .yes⟩]).supported = false := by decide

theorem representativeWillControlsBothDirections :
    let withoutWill := { demoSettlement with capacityAtChange := .limited, competentRepresentativeWantsThisChange := .no }
    let allowedToEnd := { demoMove with capacityAtChange := .none, competentRepresentativeWantsThisChange := .yes }
    has (residenceRules withoutWill) .residenceEstablished = false ∧
    has (residenceRules withoutWill) .representationPreventsChange = true ∧
    has (residenceRules allowedToEnd) .residenceAbandoned = true ∧
    has (residenceRules { allowedToEnd with competentRepresentativeWantsThisChange := .no }) .residenceAbandoned = false ∧
    has (residenceRules { allowedToEnd with competentRepresentativeWantsThisChange := .no }) .representationPreventsChange = true ∧
    has (residenceRules { allowedToEnd with competentRepresentativeWantsThisChange := .unknown }) .representationPreventsChange = false := by decide

theorem soldierDefaultAndTwoExceptions :
    held (soldierRules demoSoldier) "soldier-current-station-residence" = true ∧
    held (soldierRules { demoSoldier with hasDomesticStation := .no, station := emptyDiary })
      "soldier-last-domestic-station-residence" = true ∧
    held (soldierRules { demoSoldier with hasDomesticStation := .no }) "soldier-last-domestic-station-residence" = false ∧
    held (soldierRules demoSoldier) "soldier-last-domestic-station-residence" = false ∧
    has (soldierRules { demoSoldier with hasDomesticStation := .unknown }) .residenceAtStation = false ∧
    has (soldierRules { demoSoldier with onlyCompulsoryService := .yes }) .soldierRuleExcluded = true ∧
    has (soldierRules { demoSoldier with canEstablishIndependently := .no }) .soldierRuleExcluded = true ∧
    has (soldierRules { demoSoldier with canEstablishIndependently := .no }) .residenceAtStation = false := by decide

theorem childResidenceFollowsRelevantPersonalCustody :
    held (childRules demoChild) "child-shares-parent-residence-Mitte" = true ∧
    held (childRules demoChild) "child-shares-parent-residence-Falk" = false ∧
    held (childRules demoChild) "child-no-derived-parent-residence-Falk" = true ∧
    held (childRules demoGuardian) "child-shares-other-caregiver-residence-Georg" = true ∧
    held (childRules { demoGuardian with allParentsLackRightOfPersonalCustody := .unknown })
      "child-shares-other-caregiver-residence-Georg" = false ∧
    has (childRules { demoChild with minor := .no }) .sharesResidence = false := by decide

theorem childKeepsSpecificResidenceUntilValidTermination :
    has (childRules demoChild) .keepsResidence = true ∧
    has (childRules { demoChild with laterValidTerminationOfThisResidence := only (taken "Rechtsgültige Aufhebung" 18) })
      .keepsResidence = false ∧
    has (childRules { demoChild with laterValidTerminationOfThisResidence := only (taken "Spätere Rechtsgültige Aufhebung" 21) })
      .keepsResidence = true ∧
    has (childRules { demoChild with laterValidTerminationOfThisResidence := {} }) .keepsResidence = false := by decide

theorem nameRemediesUseTwoSeparatePaths :
    held (nameRules demoName) "name-removal-for-dispute" = true ∧
    held (nameRules demoMisuse) "name-removal-for-dispute" = false ∧
    held (nameRules demoMisuse) "name-removal-for-unauthorized-use" = true ∧
    has (nameRules { demoMisuse with otherUnauthorized := .no }) .mayDemandRemoval = false ∧
    has (nameRules demoName) .maySueForInjunction = false ∧
    has (nameRules demoMisuse) .maySueForInjunction = true := by decide

theorem legalRoleDependsOnTheSpecificTransaction :
    has (statusRules demoPrivate) .consumer = true ∧
    has (statusRules demoPrivate) .businessActor = false ∧
    has (statusRules demoProfessional) .consumer = false ∧
    has (statusRules demoProfessional) .businessActor = true ∧
    has (statusRules { demoPrivate with predominantlyOutsideBusinessAndIndependentOccupation := .unknown }) .consumer = false ∧
    has (statusRules { demoPrivate with participant := .juridicalPerson }) .consumer = false ∧
    has (statusRules { demoProfessional with participant := .juridicalPerson }) .businessActor = true := by decide

theorem partnershipNeedsRightsAndLiabilities :
    has (statusRules demoAssociation) .partnershipCapacity = true ∧
    has (statusRules demoAssociation) .businessActor = true ∧
    has (statusRules { demoAssociation with canIncurObligations := .no }) .partnershipCapacity = false ∧
    has (statusRules { demoAssociation with canAcquireRights := .unknown }) .businessActor = false := by decide

private def demoCase (id description : String) (branches : List (Branch Effect)) (now : Tick := 20) : PackageCase := {
  id := s!"ci-{id}", description, findings := branches.map (Branch.map Effect.text), asOf := some now }

def statusCase (id description : String) (facts : TransactionFacts) : PackageCase :=
  let findings := statusRules facts
  let observed := demoCase id description findings facts.asOf
  if has findings .consumer && has findings .businessActor then
    { observed with issues := ["Die Fallprämissen stützen beide Rollen für dasselbe Geschäft. Ihre Vereinbarkeit im konkreten Rechtskontext bleibt offen."] }
  else observed

def package : Package := {
  id := "civil-identity", title := "Rechtsfähigkeit, Wohnsitz, Name und Beteiligtenrollen",
  cases :=
    [demoCase "birth" "Die Lebendgeburt wurde zu t=12 vollendet." [birthRule demoBirth],
     demoCase "birth-future" "Bei Bewertung zu t=11 ist die Geburt noch nicht vollendet." [birthRule { demoBirth with asOf := 11 }] 11,
     demoCase "birth-open" "Die Vollendung ist dokumentiert, die Lebendgeburt ist offen." [birthRule { demoBirth with bornAlive := .unknown }],
     demoCase "two-residences" "Zwei Wohnsitze derselben Person sind zum selben Zeitpunkt festgestellt."
       [concurrentResidenceRule "Person P" 20 demoPlaces],
     demoCase "persistence" "Die Person hebt die Niederlassung tatsächlich auf, hat aber keinen Aufgabewillen."
       (residenceRules { demoMove with intentToAbandon := .no }),
     demoCase "established" "Ständige Niederlassung einer voll geschäftsfähigen Person." (residenceRules demoSettlement),
     demoCase "ended" "Bestehender Wohnsitz, Aufhebung der Niederlassung und Aufgabewille." (residenceRules demoMove),
     demoCase "limited-one" "Der gesetzliche Vertreter will die Wohnsitzbegründung der beschränkt geschäftsfähigen Person nicht."
       (residenceRules { demoSettlement with capacityAtChange := .limited, competentRepresentativeWantsThisChange := .no }),
     demoCase "incapacity-end" "Der gesetzliche Vertreter will die Aufhebung des Wohnsitzes der geschäftsunfähigen Person."
       (residenceRules { demoMove with capacityAtChange := .none, competentRepresentativeWantsThisChange := .yes }),
     demoCase "soldier-domestic" "Soldat mit aktuellem Inlandsstandort außerhalb der Ausnahmen." (soldierRules demoSoldier),
     demoCase "soldier-last" "Aktuell kein Inlandsstandort, der letzte Inlandsstandort ist bekannt."
       (soldierRules { demoSoldier with hasDomesticStation := .no, station := emptyDiary }),
     demoCase "soldier-draft" "Dienst nur aufgrund der Wehrpflicht." (soldierRules { demoSoldier with onlyCompulsoryService := .yes }),
     demoCase "soldier-incapacity" "Selbstständige Wohnsitzbegründung ist ausgeschlossen."
       (soldierRules { demoSoldier with canEstablishIndependently := .no }),
     demoCase "child-parent" "Nur ein Elternteil hat das Recht zur Personensorge. Ein früherer Wohnsitz bleibt bis zu seiner gültigen Aufhebung."
       (childRules demoChild),
     demoCase "guardian" "Kein Elternteil ist personenbezogen sorgeberechtigt. Eine bezeichnete andere Person hat dieses Recht."
       (childRules demoGuardian),
     demoCase "guardian-open" "Personensorge Dritter belegt, Fehlen der Personensorge aller Eltern offen."
       (childRules { demoGuardian with allParentsLackRightOfPersonalCustody := .unknown }),
     demoCase "child-terminated" "Der frühere Wohnsitz wurde zu t=18 rechtsgültig aufgehoben."
       (childRules { demoChild with laterValidTerminationOfThisResidence := only (taken "Rechtsgültige Aufhebung" 18) }),
     demoCase "name-disputed" "Die Gegenseite bestreitet die Berechtigung an einem Namen." (nameRules demoName),
     demoCase "name-misuse" "Unbefugter gleicher Name verletzt das Interesse des Berechtigten. Weitere Beeinträchtigungen sind zu besorgen."
       (nameRules demoMisuse),
     statusCase "private" "Geschäft einer natürlichen Person überwiegend für private Zwecke." demoPrivate,
     statusCase "private-open" "Die Gewichtung privater und geschäftlicher Zwecke ist offen."
       { demoPrivate with predominantlyOutsideBusinessAndIndependentOccupation := .unknown },
     statusCase "mixed-equally" "Gleichgewicht privater und beruflicher Zwecke. Die Voraussetzungen einer Unternehmereinordnung werden gesondert beurteilt."
       { demoPrivate with
         predominantlyOutsideBusinessAndIndependentOccupation := .no
         actedInBusinessOrIndependentOccupation := .unknown },
     statusCase "qualification-review" "Zwei juristische Einordnungen der konkreten Handlung sind positiv vorgegeben."
       { demoPrivate with actedInBusinessOrIndependentOccupation := .yes },
     statusCase "business" "Dieselbe natürliche Person handelt bei einem anderen konkreten Geschäft gewerblich." demoProfessional,
     statusCase "juridical" "Eine juristische Person führt ein bestimmtes betriebliches Geschäft durch."
       { demoProfessional with participant := .juridicalPerson },
     statusCase "partnership" "Die Personengesellschaft ist zu Erwerb von Rechten und Eingehen von Verbindlichkeiten fähig."
       demoAssociation,
     statusCase "partnership-open" "Die Fähigkeit zum Eingehen von Verbindlichkeiten ist offen."
       { demoAssociation with canIncurObligations := .unknown }] }

end GermanLegalLean.BGB.CivilIdentity
