import GermanLegalLean.Statutes.BGB.AvoidanceGrounds
import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.HGB.ShippingPersons

open BGB (Branch Package PackageCase)
open BGB.AvoidanceGrounds (Moment)

abbrev reederSource := "hgb.476.1.owner-operating-ship-for-seafaring-is-reeder"
abbrev ausruesterSource := "hgb.477.1.1.operator-of-foreign-ship-for-seafaring-is-ausruester"
abbrev ausruesterThirdSource := "hgb.477.2.1.ausruester-is-treated-as-reeder-towards-third-parties"
abbrev disclosureSource := "hgb.477.3.1.owner-may-invoke-ausruester-only-after-prompt-disclosure"
abbrev crewSource := "hgb.478.1.crew-consists-of-captain-officers-and-persons-under-captains-orders"
abbrev captainSource := "hgb.479.1.1.captain-may-conclude-transactions-ordinary-to-ship-operation"
abbrev freightSource := "hgb.479.1.2.captain-authority-covers-freight-contracts-and-bills-of-lading"
abbrev restrictionSource := "hgb.479.1.3.restriction-binds-third-party-only-if-known-or-knowable"
abbrev logEntrySource := "hgb.479.2.1.captain-must-enter-voyage-accidents-in-the-logbook"
abbrev logMeansSource := "hgb.479.2.2.entry-describes-means-used-to-avert-or-reduce-harm"
abbrev logCopySource := "hgb.479.2.3.affected-persons-may-demand-certified-copy-of-entries"
abbrev crewLiabilitySource := "hgb.480.1.1.reeder-is-also-liable-for-crew-and-pilot"
abbrev cargoLiabilitySource := "hgb.480.1.2.reeder-liable-to-cargo-interests-only-as-carrier"

private def branch (subject : String) (t : Option Tick) (id source outcome : String) (g : Guard) : Branch String :=
  ⟨id, [source], subject, outcome, g, if g.established then t else none⟩

/-! ### §§ 476, 477: Reeder und Ausrüster -/

structure Voyage where
  ship : String
  owner : String
  operator : String
  atTime : Moment
  operatedForSeafaring : Evidence := .unknown
  operatorIsOwner : Evidence := .unknown
  claimantIsThird : Evidence := .unknown
  claimedAsReeder : Evidence := .unknown
  promptDisclosure : Evidence := .unknown
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Voyage.scope (v : Voyage) (source : String) : Guard := .all [
  .check "Schiff, Eigentümer und Betreiber sind bezeichnet"
    (!v.ship.isEmpty && !v.owner.isEmpty && !v.operator.isEmpty),
  .fact "Der ausgewiesene HGB-Stand gilt für den geprüften Zeitpunkt" v.pinnedVersionApplies [source],
  .fact "Das Schiff wird zum Erwerb durch Seefahrt betrieben" v.operatedForSeafaring [source]]

def Voyage.reeder (v : Voyage) : Guard := .all [
  v.scope reederSource,
  .fact "Der Betreiber ist der Eigentümer des Schiffes" v.operatorIsOwner [reederSource]]

def Voyage.ausruester (v : Voyage) : Guard := .all [
  v.scope ausruesterSource,
  .deny (.fact "Der Betreiber ist der Eigentümer des Schiffes" v.operatorIsOwner [ausruesterSource])]

def Voyage.ausruesterTreatedAsReeder (v : Voyage) : Guard := .all [
  v.ausruester,
  .fact "Der Anspruchsteller ist ein Dritter" v.claimantIsThird [ausruesterThirdSource]]

/-- Im Verhältnis zu Dritten gilt als Reeder, wer es ist oder als Ausrüster so angesehen wird. -/
def Voyage.reederTowardsThirds (v : Voyage) : Guard := .any [v.reeder, v.ausruesterTreatedAsReeder]

def Voyage.ownerMayInvokeAusruester (v : Voyage) : Guard := .all [
  v.ausruester,
  .fact "Der Eigentümer wird von einem Dritten als Reeder in Anspruch genommen" v.claimedAsReeder [disclosureSource],
  .fact "Name und Anschrift des Ausrüsters wurden unverzüglich nach Geltendmachung mitgeteilt"
    v.promptDisclosure [disclosureSource]]

def Voyage.findings (v : Voyage) : List (Branch String) :=
  let b := branch (v.owner ++ " · " ++ v.ship) v.atTime.tick?
  [b "owner-is-reeder" reederSource "Der Betreiber ist Reeder nach § 476 HGB" v.reeder,
   b "operator-is-ausruester" ausruesterSource "Der Betreiber ist Ausrüster nach § 477 Abs. 1 HGB" v.ausruester,
   b "ausruester-treated-as-reeder" ausruesterThirdSource
     "Der Ausrüster wird im Verhältnis zu diesem Dritten als Reeder angesehen" v.ausruesterTreatedAsReeder,
   b "owner-may-invoke-ausruester" disclosureSource
     "Der Eigentümer kann dem Dritten den Ausrüster entgegenhalten" v.ownerMayInvokeAusruester]

/-! ### § 478: Schiffsbesatzung -/

structure Member where
  person : String
  ship : String
  atTime : Moment
  namedPosition : Evidence := .unknown
  inShipOperation : Evidence := .unknown
  employedByReederOrAusruester : Evidence := .unknown
  leasedFromThirdParty : Evidence := .unknown
  underCaptainsOrders : Evidence := .unknown
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Member.crew (m : Member) : Guard := .all [
  .check "Person und Schiff sind bezeichnet" (!m.person.isEmpty && !m.ship.isEmpty),
  .fact "Der ausgewiesene HGB-Stand gilt für den geprüften Zeitpunkt" m.pinnedVersionApplies [crewSource],
  .any [
    .fact "Die Person ist Kapitän, Schiffsoffizier oder Schiffsmann dieses Schiffes" m.namedPosition [crewSource],
    .all [
      .fact "Die Person ist im Rahmen des Schiffsbetriebs tätig" m.inShipOperation [crewSource],
      .any [
        .fact "Der Reeder oder Ausrüster hat die Person angestellt" m.employedByReederOrAusruester [crewSource],
        .fact "Ein Dritter hat die Person dem Reeder oder Ausrüster überlassen" m.leasedFromThirdParty [crewSource]],
      .fact "Die Person untersteht den Anordnungen des Kapitäns" m.underCaptainsOrders [crewSource]]]]

def Member.findings (m : Member) : List (Branch String) :=
  [branch (m.person ++ " · " ++ m.ship) m.atTime.tick? "crew-member" crewSource
    "Die Person gehört zur Schiffsbesatzung nach § 478 HGB" m.crew]

/-! ### § 479 Abs. 1: Befugnisse des Kapitäns -/

structure CaptainAct where
  captain : String
  reeder : String
  atTime : Moment
  isCaptain : Evidence := .unknown
  ordinaryToShipOperation : Evidence := .unknown
  freightContractOrBill : Evidence := .unknown
  restrictionExists : Evidence := .unknown
  thirdKnewRestriction : Evidence := .unknown
  thirdShouldHaveKnown : Evidence := .unknown
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def CaptainAct.scope (a : CaptainAct) (source : String) : Guard := .all [
  .check "Kapitän und Reeder sind bezeichnet" (!a.captain.isEmpty && !a.reeder.isEmpty),
  .fact "Der ausgewiesene HGB-Stand gilt für den geprüften Zeitpunkt" a.pinnedVersionApplies [source],
  .fact "Der Handelnde ist Kapitän des Schiffes" a.isCaptain [source]]

def CaptainAct.ordinaryAuthority (a : CaptainAct) : Guard := .all [
  a.scope captainSource,
  .fact "Das Geschäft bringt der Betrieb des Schiffes gewöhnlich mit sich" a.ordinaryToShipOperation [captainSource]]

def CaptainAct.freightAuthority (a : CaptainAct) : Guard := .all [
  a.scope freightSource,
  .fact "Es handelt sich um einen Frachtvertrag oder die Ausstellung eines Konnossements"
    a.freightContractOrBill [freightSource]]

def CaptainAct.restrictionBindsThird (a : CaptainAct) : Guard := .all [
  a.scope restrictionSource,
  .fact "Die Befugnis des Kapitäns ist beschränkt" a.restrictionExists [restrictionSource],
  .any [
    .fact "Der Dritte kannte die Beschränkung" a.thirdKnewRestriction [restrictionSource],
    .fact "Der Dritte musste die Beschränkung kennen" a.thirdShouldHaveKnown [restrictionSource]]]

def CaptainAct.findings (a : CaptainAct) : List (Branch String) :=
  let b := branch (a.captain ++ " für " ++ a.reeder) a.atTime.tick?
  [b "captain-authority-ordinary" captainSource
     "Der Kapitän ist für den Reeder zu diesem gewöhnlichen Geschäft befugt" a.ordinaryAuthority,
   b "captain-authority-freight" freightSource
     "Die Befugnis des Kapitäns erstreckt sich auf diesen Fracht- oder Konnossementsvorgang" a.freightAuthority,
   b "restriction-binds-third" restrictionSource
     "Der Dritte muss die Beschränkung der Befugnis gegen sich gelten lassen" a.restrictionBindsThird]

/-! ### § 479 Abs. 2: Tagebuch -/

structure Accident where
  captain : String
  ship : String
  atTime : Moment
  logbookRequired : Evidence := .unknown
  duringVoyage : Evidence := .unknown
  /-- Betrifft Schiff, Personen oder Ladung oder kann sonst einen Vermögensnachteil zur Folge haben. -/
  relevantHarm : Evidence := .unknown
  /-- Die verlangende Person ist durch den Unfall betroffen. -/
  requesterAffected : Evidence := .unknown
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Accident.entryDuty (u : Accident) : Guard := .all [
  .check "Kapitän und Schiff sind bezeichnet" (!u.captain.isEmpty && !u.ship.isEmpty),
  .fact "Der ausgewiesene HGB-Stand gilt für den geprüften Zeitpunkt" u.pinnedVersionApplies [logEntrySource],
  .fact "Auf dem Schiff ist ein Tagebuch zu führen" u.logbookRequired [logEntrySource],
  .fact "Der Unfall ereignet sich während der Reise" u.duringVoyage [logEntrySource],
  .fact "Der Unfall betrifft Schiff, Personen oder Ladung oder kann einen Vermögensnachteil zur Folge haben"
    u.relevantHarm [logEntrySource]]

def Accident.copyClaim (u : Accident) : Guard := .all [
  u.entryDuty,
  .fact "Die verlangende Person ist durch den Unfall betroffen" u.requesterAffected [logCopySource]]

def Accident.findings (u : Accident) : List (Branch String) :=
  let b := branch (u.captain ++ " · " ++ u.ship) u.atTime.tick?
  [b "logbook-entry" logEntrySource
     "Der Kapitän hat den Unfall in das Tagebuch einzutragen" u.entryDuty,
   b "logbook-means" logMeansSource
     "Die Eintragung beschreibt die Mittel zur Abwendung oder Verringerung der Nachteile" u.entryDuty,
   b "logbook-copy" logCopySource
     "Der Betroffene kann eine beglaubigte Abschrift der Eintragungen zum Unfall verlangen" u.copyClaim]

/-! ### § 480: Verantwortlichkeit des Reeders -/

structure Liability where
  voyage : Voyage
  tortfeasor : Member
  pilotOnBoard : Evidence := .unknown
  actedInDuty : Evidence := .unknown
  liableInDamages : Evidence := .unknown
  cargoDamageClaim : Evidence := .unknown
  deriving Repr

def Liability.reederLiable (l : Liability) : Guard := .all [
  l.voyage.reederTowardsThirds,
  .any [l.tortfeasor.crew, .fact "Der Schädiger ist ein an Bord tätiger Lotse" l.pilotOnBoard [crewLiabilitySource]],
  .fact "Der Schaden entstand in Ausübung der Tätigkeit" l.actedInDuty [crewLiabilitySource],
  .fact "Der Schädiger ist dem Dritten schadensersatzpflichtig" l.liableInDamages [crewLiabilitySource],
  .fact "Der Anspruchsteller ist ein Dritter" l.voyage.claimantIsThird [crewLiabilitySource]]

def Liability.liableAsCarrierOnly (l : Liability) : Guard := .all [
  l.reederLiable,
  .fact "Der Anspruch betrifft Verlust oder Beschädigung von Gut, das mit dem Schiff befördert wird, und steht einem Ladungsbeteiligten zu"
    l.cargoDamageClaim [cargoLiabilitySource]]

def Liability.findings (l : Liability) : List (Branch String) :=
  let b := branch (l.voyage.owner ++ " · " ++ l.voyage.ship) l.tortfeasor.atTime.tick?
  [b "reeder-liable-for-crew" crewLiabilitySource
     "Der Reeder haftet neben dem Schädiger für den Schaden" l.reederLiable,
   b "reeder-liable-as-carrier-only" cargoLiabilitySource
     "Der Reeder haftet dem Ladungsbeteiligten nur wie ein Verfrachter (§ 509 HGB entsprechend)" l.liableAsCarrierOnly]

namespace Examples

def evaluation : Moment := ⟨date("2026-12-10"),0⟩

def ownerOperated : Voyage :=
  { ship := "MS Nordwind", owner := "Hanse Reederei GmbH", operator := "Hanse Reederei GmbH", atTime := evaluation,
    operatedForSeafaring := .yes, operatorIsOwner := .yes, claimantIsThird := .yes, claimedAsReeder := .yes,
    promptDisclosure := .no, pinnedVersionApplies := .yes }

def chartered : Voyage :=
  { ownerOperated with operator := "Küstenfracht KG", operatorIsOwner := .no, promptDisclosure := .yes }

def crewman : Member :=
  { person := "Jonas Brandt", ship := "MS Nordwind", atTime := evaluation, namedPosition := .no,
    inShipOperation := .yes, employedByReederOrAusruester := .yes, leasedFromThirdParty := .no,
    underCaptainsOrders := .yes, pinnedVersionApplies := .yes }

def ordinaryAct : CaptainAct :=
  { captain := "Kapitän Lorenz", reeder := "Hanse Reederei GmbH", atTime := evaluation, isCaptain := .yes,
    ordinaryToShipOperation := .yes, freightContractOrBill := .no, restrictionExists := .no,
    thirdKnewRestriction := .no, thirdShouldHaveKnown := .no, pinnedVersionApplies := .yes }

def crewTort : Liability :=
  { voyage := ownerOperated, tortfeasor := crewman, pilotOnBoard := .no, actedInDuty := .yes,
    liableInDamages := .yes, cargoDamageClaim := .no }

theorem owner_and_operating_charterer_are_distinguished :
    ownerOperated.reeder.established ∧ ownerOperated.ausruester.established false ∧
    chartered.ausruester.established ∧ chartered.reeder.established false ∧
    chartered.ausruesterTreatedAsReeder.established ∧ chartered.reederTowardsThirds.established ∧
    ({ chartered with claimantIsThird := .no } : Voyage).ausruesterTreatedAsReeder.established false ∧
    ({ ownerOperated with operatedForSeafaring := .no } : Voyage).reeder.established false ∧
    ({ chartered with operatedForSeafaring := .no } : Voyage).ausruester.established false := by decide

theorem owner_may_invoke_ausruester_only_after_prompt_disclosure :
    chartered.ownerMayInvokeAusruester.established ∧
    ({ chartered with promptDisclosure := .no } : Voyage).ownerMayInvokeAusruester.established false ∧
    !({ chartered with promptDisclosure := .unknown } : Voyage).ownerMayInvokeAusruester.established ∧
    !({ chartered with promptDisclosure := .unknown } : Voyage).ownerMayInvokeAusruester.established false ∧
    ownerOperated.ownerMayInvokeAusruester.established false := by decide

theorem crew_covers_named_positions_and_persons_under_the_captains_orders :
    crewman.crew.established ∧
    ({ crewman with namedPosition := .yes, underCaptainsOrders := .no } : Member).crew.established ∧
    ({ crewman with employedByReederOrAusruester := .no, leasedFromThirdParty := .yes } : Member).crew.established ∧
    ({ crewman with underCaptainsOrders := .no } : Member).crew.established false ∧
    ({ crewman with inShipOperation := .no } : Member).crew.established false ∧
    !({ crewman with employedByReederOrAusruester := .unknown } : Member).crew.established ∧
    !({ crewman with employedByReederOrAusruester := .unknown } : Member).crew.established false := by decide

def collision : Accident :=
  { captain := "Kapitän Lorenz", ship := "MS Hanse", atTime := evaluation, logbookRequired := .yes,
    duringVoyage := .yes, relevantHarm := .yes, requesterAffected := .yes, pinnedVersionApplies := .yes }

theorem logbook_entry_needs_a_logbook_duty_and_copies_go_only_to_the_affected :
    collision.entryDuty.established ∧ collision.copyClaim.established ∧
    ({ collision with logbookRequired := .no } : Accident).entryDuty.established false ∧
    ({ collision with requesterAffected := .no } : Accident).copyClaim.established false := by decide

theorem captain_authority_is_limited_by_restrictions_known_to_the_third_party :
    ordinaryAct.ordinaryAuthority.established ∧ ordinaryAct.freightAuthority.established false ∧
    ({ ordinaryAct with ordinaryToShipOperation := .no, freightContractOrBill := .yes } : CaptainAct).freightAuthority.established ∧
    ({ ordinaryAct with isCaptain := .no } : CaptainAct).ordinaryAuthority.established false ∧
    ({ ordinaryAct with restrictionExists := .yes, thirdShouldHaveKnown := .yes } : CaptainAct).restrictionBindsThird.established ∧
    ({ ordinaryAct with restrictionExists := .yes } : CaptainAct).restrictionBindsThird.established false := by decide

theorem reeder_is_liable_for_crew_and_pilot_but_towards_cargo_only_as_carrier :
    crewTort.reederLiable.established ∧ crewTort.liableAsCarrierOnly.established false ∧
    ({ crewTort with cargoDamageClaim := .yes } : Liability).liableAsCarrierOnly.established ∧
    ({ crewTort with tortfeasor := { crewman with namedPosition := .no, inShipOperation := .no }, pilotOnBoard := .yes } : Liability).reederLiable.established ∧
    ({ crewTort with actedInDuty := .no } : Liability).reederLiable.established false ∧
    ({ crewTort with voyage := chartered } : Liability).reederLiable.established := by decide

private def voyageCase (id description : String) (v : Voyage) : PackageCase :=
  ⟨"hgb-shipping-" ++ id, description, v.findings, v.atTime.tick?, [],
    ["Geprüft sind nur die Voraussetzungen der §§ 476 und 477. Der Eigentumsnachweis und die Betreibereigenschaft folgen aus den eingegebenen Belegen."]⟩

private def memberCase (id description : String) (m : Member) : PackageCase :=
  ⟨"hgb-shipping-" ++ id, description, m.findings, m.atTime.tick?, [],
    ["Geprüft ist allein die Zugehörigkeit zur Schiffsbesatzung nach § 478. Arbeits- und Heuerrecht bleiben außer Betracht."]⟩

private def captainCase (id description : String) (a : CaptainAct) : PackageCase :=
  ⟨"hgb-shipping-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Geprüft ist die Vertretungsbefugnis nach § 479 Abs. 1. Die bürgerlich-rechtliche Wirksamkeit des Geschäfts bleibt außer Betracht."]⟩

private def accidentCase (id description : String) (u : Accident) : PackageCase :=
  ⟨"hgb-shipping-" ++ id, description, u.findings, u.atTime.tick?, [],
    ["Geprüft ist die Eintragungspflicht nach § 479 Abs. 2. Ob ein Tagebuch zu führen ist, folgt aus anderen Vorschriften und wird als Beleg eingegeben."]⟩

private def liabilityCase (id description : String) (l : Liability) : PackageCase :=
  ⟨"hgb-shipping-" ++ id, description, l.findings, l.tortfeasor.atTime.tick?, [],
    ["Geprüft ist die Zurechnung nach § 480. Die Schadensersatzpflicht des Schädigers wird als Beleg eingegeben, nicht hergeleitet; § 509 wird nicht ausgewertet."]⟩

def cases : List PackageCase := [
  voyageCase "owner-operates" "Der Eigentümer betreibt sein Schiff selbst zum Erwerb durch Seefahrt." ownerOperated,
  voyageCase "charterer-operates-and-names-itself"
    "Ein Nichteigentümer betreibt das Schiff; der Eigentümer nennt dem Dritten Namen und Anschrift unverzüglich." chartered,
  voyageCase "charterer-operates-no-disclosure"
    "Ein Nichteigentümer betreibt das Schiff; der Eigentümer hat den Ausrüster nicht genannt."
    { chartered with promptDisclosure := .no },
  voyageCase "disclosure-open"
    "Ein Nichteigentümer betreibt das Schiff; ob der Eigentümer den Ausrüster unverzüglich genannt hat, ist offen."
    { chartered with promptDisclosure := .unknown },
  voyageCase "claimant-is-not-a-third-party"
    "Der Anspruch steht nicht einem Dritten, sondern dem Eigentümer selbst gegen den Betreiber zu."
    { chartered with claimantIsThird := .no },
  voyageCase "no-seafaring" "Das Schiff wird nicht zum Erwerb durch Seefahrt betrieben."
    { ownerOperated with operatedForSeafaring := .no },
  memberCase "crew-employed-under-orders" "Ein beim Reeder angestelltes Besatzungsmitglied untersteht dem Kapitän." crewman,
  memberCase "crew-captain" "Der Kapitän gehört als benannte Funktion zur Besatzung."
    { crewman with namedPosition := .yes, employedByReederOrAusruester := .unknown, underCaptainsOrders := .unknown },
  memberCase "crew-leased" "Ein von einem Dritten überlassener Matrose arbeitet unter den Anordnungen des Kapitäns."
    { crewman with employedByReederOrAusruester := .no, leasedFromThirdParty := .yes },
  memberCase "crew-independent-contractor" "Ein Werftmitarbeiter an Bord arbeitet nicht unter den Anordnungen des Kapitäns."
    { crewman with underCaptainsOrders := .no, employedByReederOrAusruester := .no },
  memberCase "crew-employer-open" "Ob die Person angestellt oder überlassen ist, bleibt offen."
    { crewman with employedByReederOrAusruester := .unknown },
  captainCase "captain-ordinary-transaction" "Der Kapitän bestellt Bunkeröl, ein gewöhnliches Geschäft des Schiffsbetriebs."
    ordinaryAct,
  captainCase "captain-freight-contract" "Der Kapitän schließt einen Frachtvertrag, der nicht zum gewöhnlichen Betrieb zählt."
    { ordinaryAct with ordinaryToShipOperation := .no, freightContractOrBill := .yes },
  captainCase "captain-restriction-known" "Die Befugnis ist beschränkt; der Dritte kannte die Beschränkung."
    { ordinaryAct with restrictionExists := .yes, thirdKnewRestriction := .yes },
  captainCase "captain-restriction-unknown-to-third" "Die Befugnis ist beschränkt; der Dritte kannte sie nicht und musste sie nicht kennen."
    { ordinaryAct with restrictionExists := .yes },
  captainCase "captain-restriction-open" "Die Befugnis ist beschränkt; ob der Dritte sie kennen musste, ist offen."
    { ordinaryAct with restrictionExists := .yes, thirdKnewRestriction := .no, thirdShouldHaveKnown := .unknown },
  captainCase "captain-not-the-captain" "Der Handelnde ist nicht Kapitän des Schiffes."
    { ordinaryAct with isCaptain := .no },
  accidentCase "logbook-collision" "Das Schiff kollidiert auf der Reise mit einer Kaimauer; die geschädigte Hafengesellschaft verlangt eine beglaubigte Abschrift."
    collision,
  accidentCase "logbook-not-required" "Für das Schiff ist kein Tagebuch zu führen."
    { collision with logbookRequired := .no },
  accidentCase "logbook-in-port" "Der Unfall ereignet sich während der Liegezeit außerhalb der Reise."
    { collision with duringVoyage := .no },
  accidentCase "logbook-not-affected" "Ein unbeteiligter Journalist verlangt eine Abschrift der Eintragung."
    { collision with requesterAffected := .no },
  liabilityCase "liability-crew-member" "Ein Besatzungsmitglied schädigt einen Dritten in Ausübung seiner Tätigkeit." crewTort,
  liabilityCase "liability-cargo-claim" "Ein Besatzungsmitglied beschädigt Ladung; der Ladungsbeteiligte nimmt den Reeder in Anspruch."
    { crewTort with cargoDamageClaim := .yes },
  liabilityCase "liability-pilot" "Ein an Bord tätiger Lotse schädigt einen Dritten."
    { crewTort with tortfeasor := { crewman with namedPosition := .no, inShipOperation := .no }, pilotOnBoard := .yes },
  liabilityCase "liability-outside-duty" "Das Besatzungsmitglied handelte nicht in Ausübung seiner Tätigkeit."
    { crewTort with actedInDuty := .no },
  liabilityCase "liability-ausruester-towards-third" "Ein Ausrüster betreibt das Schiff; der Dritte nimmt den Ausrüster als Reeder in Anspruch."
    { crewTort with voyage := chartered },
  liabilityCase "liability-damages-open" "Ob das Besatzungsmitglied dem Dritten schadensersatzpflichtig ist, bleibt offen."
    { crewTort with liableInDamages := .unknown }
]

end Examples

def package : Package := ⟨"shipping-persons","Personen der Schifffahrt nach §§ 476–480 HGB",Examples.cases⟩

end GermanLegalLean.HGB.ShippingPersons
