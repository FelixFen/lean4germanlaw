import GermanLegalLean.Statutes.BGB.AvoidanceGrounds
import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.HGB.MaritimeLiabilityLimitation

open BGB (Branch Package PackageCase)
open BGB.AvoidanceGrounds (Moment)

abbrev conventionSource := "hgb.611.1.1.sea-claims-limitable-under-llmc"
abbrev bunkerSource := "hgb.611.1.2.bunker-oil-pollution-limitable-under-llmc"
abbrev oilSource := "hgb.611.2.1.clc-1992-liability-limitable-under-llmc"
abbrev analogousSource := "hgb.611.3.1.pollution-outside-clc-limitable-by-analogy"
abbrev separateSource := "hgb.611.3.2.pollution-and-other-claims-have-separate-maximum-amounts"
abbrev employmentSource := "hgb.611.4.1.employment-claims-under-domestic-law-not-limitable"
abbrev costsSource := "hgb.611.4.2.legal-costs-not-limitable"
abbrev supplementSource := "hgb.611.5.1.sections-612-to-617-supplement-the-conventions"
abbrev raisingSource := "hgb.612.1.1.1.wreck-raising-costs-have-separate-maximum"
abbrev cargoSource := "hgb.612.1.1.2.cargo-removal-costs-have-separate-maximum"
abbrev contractualSource := "hgb.612.1.2.contractual-remuneration-not-limitable"
abbrev wreckCapSource := "hgb.612.2.1.wreck-maximum-follows-article-6-1-b"
abbrev wreckGroupSource := "hgb.612.2.2.wreck-maximum-covers-all-wreck-claims-of-same-group"
abbrev wreckExclusiveSource := "hgb.612.2.3.wreck-maximum-exclusively-for-wreck-claims"
abbrev smallShipScopeSource := "hgb.613.1.1.ships-up-to-250-tons"
abbrev smallShipCapSource := "hgb.613.1.2.half-of-the-2000-ton-maximum"
abbrev harbourSource := "hgb.614.1.1.harbour-and-waterway-damage-ranks-before-other-property-claims"
abbrev personalSource := "hgb.614.1.2.personal-injury-claims-keep-article-6-2"
abbrev pilotPropertySource := "hgb.615.1.1.pilot-property-maximum-capped-at-2000-tons"
abbrev pilotPassengerSource := "hgb.615.2.1.pilot-passenger-maximum-capped-at-twelve-passengers"
abbrev pilotFundSource := "hgb.615.3.1.pilot-fund-follows-article-11"
abbrev pilotArt11Source := "hgb.615.3.2.article-11-3-not-applied-above-the-caps"
abbrev pilotOffBoardSource := "hgb.615.4.1.pilot-not-on-board-has-separate-exclusive-maximum"
abbrev lossSource := "hgb.616.1.1.1.entity-cannot-limit-after-conduct-of-representative"
abbrev representativeSource := "hgb.616.1.1.2.damage-from-organ-member-or-authorised-partner"
abbrev art4Source := "hgb.616.1.1.3.conduct-excludes-limitation-under-article-4"
abbrev correspondentSource := "hgb.616.1.2.co-owner-loses-limitation-for-conduct-of-managing-owner"
abbrev partnerSource := "hgb.616.2.1.partner-may-limit-personal-liability"
abbrev fundRegimeSource := "hgb.617.1.1.fund-governed-by-distribution-ordinance"
abbrev withoutFundSource := "hgb.617.2.1.limitation-invocable-without-fund"
abbrev zpoSource := "hgb.617.2.2.section-305a-zpo-unaffected"

private def branch (subject : String) (t : Option Tick) (id : String) (sources : List String) (outcome : String)
    (g : Guard) : Branch String :=
  ⟨id, sources, subject, outcome, g, if g.established then t else none⟩

/-! ### § 611: Übereinkommen über die Haftungsbeschränkung -/

inductive ClaimKind where
  | seaClaim | bunkerOil | oilPollution1992 | pollutionOutsideCLC | employment | legalCosts | other
  deriving BEq, DecidableEq, Repr

structure Limitation where
  debtor : String
  atTime : Moment
  kind : ClaimKind
  /-- Berechtigte Person im Sinne des Artikels 1 des Haftungsbeschränkungsübereinkommens. -/
  entitledPerson : Evidence := .unknown
  /-- Das Haftungsübereinkommen von 1992 ist auf den Anspruch anzuwenden. -/
  clc1992Applies : Evidence := .unknown
  /-- Der Dienstvertrag im Sinne des Artikels 3 Buchstabe e unterliegt inländischem Recht. -/
  domesticServiceContract : Evidence := .unknown
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Limitation.scope (a : Limitation) (source : String) : Guard := .all [
  .check "Der Schuldner ist bezeichnet" (!a.debtor.isEmpty),
  .fact "Der ausgewiesene HGB-Stand gilt für den geprüften Zeitpunkt" a.pinnedVersionApplies [source]]

def Limitation.convention (a : Limitation) : Guard := .all [
  a.scope conventionSource,
  .check "Es handelt sich um eine Seeforderung" (a.kind == .seaClaim),
  .fact "Der Schuldner ist eine nach Artikel 1 des Übereinkommens berechtigte Person" a.entitledPerson [conventionSource]]

def Limitation.bunker (a : Limitation) : Guard := .all [
  a.scope bunkerSource,
  .check "Es geht um Bunkerölverschmutzungsschäden" (a.kind == .bunkerOil),
  .fact "Der Schuldner ist eine nach Artikel 1 des Übereinkommens berechtigte Person" a.entitledPerson [bunkerSource]]

def Limitation.oil (a : Limitation) : Guard := .all [
  a.scope oilSource,
  .check "Es geht um die Haftung nach dem Haftungsübereinkommen von 1992" (a.kind == .oilPollution1992),
  .fact "Das Haftungsübereinkommen von 1992 ist anzuwenden" a.clc1992Applies [oilSource]]

def Limitation.analogous (a : Limitation) : Guard := .all [
  a.scope analogousSource,
  .check "Es geht um Verschmutzungsschäden im Sinne von Artikel I Nummer 6 des Haftungsübereinkommens von 1992" (a.kind == .pollutionOutsideCLC),
  .deny (.fact "Das Haftungsübereinkommen von 1992 ist anzuwenden" a.clc1992Applies [analogousSource]),
  .fact "Der Schuldner ist eine nach Artikel 1 des Übereinkommens berechtigte Person" a.entitledPerson [analogousSource]]

def Limitation.employmentExcluded (a : Limitation) : Guard := .all [
  a.scope employmentSource,
  .check "Es geht um Ansprüche im Sinne von Artikel 3 Buchstabe e" (a.kind == .employment),
  .fact "Der Dienstvertrag unterliegt inländischem Recht" a.domesticServiceContract [employmentSource]]

def Limitation.costsExcluded (a : Limitation) : Guard := .all [
  a.scope costsSource,
  .check "Es geht um Kosten der Rechtsverfolgung" (a.kind == .legalCosts)]

def Limitation.limitable (a : Limitation) : Guard := .all [
  .any [a.convention, a.bunker, a.oil, a.analogous],
  .deny (.any [a.employmentExcluded, a.costsExcluded])]

/-- Die §§ 612 bis 617 gelten ergänzend, soweit die Haftung nach den Übereinkommen beschränkt werden kann. -/
def Limitation.supplement (a : Limitation) : Guard := .all [a.scope supplementSource, a.limitable]

def Limitation.findings (a : Limitation) : List (Branch String) :=
  let b := branch a.debtor a.atTime.tick?
  [b "convention" [conventionSource]
     "Die Haftung für Seeforderungen kann nach dem Haftungsbeschränkungsübereinkommen beschränkt werden" a.convention,
   b "bunker" [bunkerSource]
     "Die Haftung für Bunkerölverschmutzungsschäden kann nach dem Haftungsbeschränkungsübereinkommen beschränkt werden" a.bunker,
   b "oil" [oilSource]
     "Die Haftung nach dem Haftungsübereinkommen von 1992 kann nach dem Haftungsbeschränkungsübereinkommen beschränkt werden" a.oil,
   b "analogous" [analogousSource]
     "Die Haftung für Verschmutzungsschäden außerhalb des Haftungsübereinkommens von 1992 kann entsprechend beschränkt werden" a.analogous,
   b "employment" [employmentSource]
     "Die Haftung für Ansprüche aus Dienstverträgen inländischen Rechts kann nicht beschränkt werden" a.employmentExcluded,
   b "costs" [costsSource]
     "Die Haftung für Kosten der Rechtsverfolgung kann nicht beschränkt werden" a.costsExcluded,
   b "supplement" [supplementSource]
     "Die §§ 612 bis 617 gelten ergänzend zu den Übereinkommen" a.supplement]

/-- Ein Ereignis mit Verschmutzungsansprüchen außerhalb des Übereinkommens von 1992 und sonstigen beschränkbaren Ansprüchen. -/
structure Mixed where
  debtor : String
  atTime : Moment
  /-- Für die Verschmutzungsansprüche verteilter Betrag. -/
  pollutionAllocated : Nat
  /-- Für die sonstigen Ansprüche verteilter Betrag. -/
  otherAllocated : Nat
  /-- Höchstbetrag des Übereinkommens für die Verschmutzungsansprüche (Eingabe). -/
  pollutionCap : Nat
  /-- Höchstbetrag des Übereinkommens für die sonstigen Ansprüche (Eingabe). -/
  otherCap : Nat
  sameEvent : Evidence := .unknown
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Mixed.separate (a : Mixed) : Guard := .all [
  .check "Der Schuldner ist bezeichnet" (!a.debtor.isEmpty),
  .fact "Der ausgewiesene HGB-Stand gilt für den geprüften Zeitpunkt" a.pinnedVersionApplies [separateSource],
  .fact "Beide Anspruchsgruppen sind aus demselben Ereignis entstanden" a.sameEvent [separateSource],
  .check "Die Verschmutzungsansprüche bleiben innerhalb ihres eigenen Höchstbetrags" (a.pollutionAllocated ≤ a.pollutionCap),
  .check "Die sonstigen Ansprüche bleiben innerhalb ihres eigenen Höchstbetrags" (a.otherAllocated ≤ a.otherCap)]

def Mixed.findings (a : Mixed) : List (Branch String) :=
  [branch a.debtor a.atTime.tick? "separate" [separateSource]
     "Die Höchstbeträge gelten gesondert für die Verschmutzungsansprüche und für die übrigen Ansprüche" a.separate]

/-! ### § 612: Ansprüche aus Wrackbeseitigung -/

inductive WreckKind where
  | raising | cargoRemoval | other
  deriving BEq, DecidableEq, Repr

structure Wreck where
  debtor : String
  atTime : Moment
  kind : WreckKind
  /-- Der Anspruch betrifft ein mit dem Haftpflichtigen vertraglich vereinbartes Entgelt. -/
  contractualFee : Evidence := .unknown
  sameEventAndGroup : Evidence := .unknown
  /-- Höchstbetrag nach Artikel 6 Absatz 1 Buchstabe b des Übereinkommens (Eingabe). -/
  art6Cap : Nat
  /-- Angesetzter gesonderter Höchstbetrag für Wrackansprüche. -/
  wreckCap : Nat
  wreckPaid : Nat := 0
  /-- Aus dem Wrack-Höchstbetrag auf andere Ansprüche verteilter Betrag. -/
  otherPaid : Nat := 0
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Wreck.scope (a : Wreck) (source : String) : Guard := .all [
  .check "Der Schuldner ist bezeichnet" (!a.debtor.isEmpty),
  .fact "Der ausgewiesene HGB-Stand gilt für den geprüften Zeitpunkt" a.pinnedVersionApplies [source]]

def Wreck.raising (a : Wreck) : Guard := .all [
  a.scope raisingSource,
  .check "Es geht um die Kosten der Hebung, Beseitigung oder Unschädlichmachung des Schiffes" (a.kind == .raising)]

def Wreck.cargo (a : Wreck) : Guard := .all [
  a.scope cargoSource,
  .check "Es geht um die Kosten der Beseitigung oder Unschädlichmachung der Ladung" (a.kind == .cargoRemoval)]

def Wreck.separateCap (a : Wreck) : Guard := .any [a.raising, a.cargo]

def Wreck.contractualExcluded (a : Wreck) : Guard := .all [
  .any [a.raising, a.cargo], a.scope contractualSource,
  .fact "Der Anspruch betrifft ein vertraglich vereinbartes Entgelt" a.contractualFee [contractualSource]]

def Wreck.limitable (a : Wreck) : Guard := .all [
  a.separateCap, a.scope contractualSource,
  .deny (.fact "Der Anspruch betrifft ein vertraglich vereinbartes Entgelt" a.contractualFee [contractualSource])]

def Wreck.capFollowsConvention (a : Wreck) : Guard := .all [
  a.scope wreckCapSource,
  .check "Der Höchstbetrag ist der nach Artikel 6 Absatz 1 Buchstabe b errechnete" (a.wreckCap == a.art6Cap)]

def Wreck.groupCap (a : Wreck) : Guard := .all [
  a.scope wreckGroupSource,
  .fact "Die Ansprüche stammen aus demselben Ereignis und richten sich gegen denselben Personenkreis" a.sameEventAndGroup [wreckGroupSource],
  .check "Die Wrackansprüche bleiben insgesamt innerhalb des Höchstbetrags" (a.wreckPaid ≤ a.wreckCap)]

def Wreck.exclusive (a : Wreck) : Guard := .all [
  a.scope wreckExclusiveSource,
  .check "Aus dem Höchstbetrag wird kein anderer Anspruch befriedigt" (a.otherPaid == 0)]

def Wreck.findings (a : Wreck) : List (Branch String) :=
  let b := branch a.debtor a.atTime.tick?
  [b "raising" [raisingSource]
     "Für die Kosten der Hebung oder Beseitigung des Schiffes gilt ein gesonderter Haftungshöchstbetrag" a.raising,
   b "cargo" [cargoSource]
     "Für die Kosten der Beseitigung der Ladung gilt ein gesonderter Haftungshöchstbetrag" a.cargo,
   b "limitable" [contractualSource]
     "Der Wrackanspruch unterliegt der Haftungsbeschränkung" a.limitable,
   b "contractual" [contractualSource]
     "Der Wrackanspruch unterliegt nicht der Haftungsbeschränkung, soweit er ein vertraglich vereinbartes Entgelt betrifft" a.contractualExcluded,
   b "cap" [wreckCapSource]
     "Der Höchstbetrag errechnet sich nach Artikel 6 Absatz 1 Buchstabe b des Übereinkommens" a.capFollowsConvention,
   b "group" [wreckGroupSource]
     "Der Höchstbetrag gilt für alle Wrackansprüche aus demselben Ereignis gegen denselben Personenkreis" a.groupCap,
   b "exclusive" [wreckExclusiveSource]
     "Der Höchstbetrag steht ausschließlich für Wrackansprüche zur Verfügung" a.exclusive]

/-! ### §§ 613 und 614: kleine Schiffe, Häfen und Wasserstraßen -/

structure SmallShip where
  owner : String
  atTime : Moment
  tonnage : Nat
  /-- Höchstbetrag nach Artikel 6 Absatz 1 Buchstabe b für ein Schiff von 2 000 Tonnen (Eingabe). -/
  cap2000 : Nat
  /-- Angesetzter Höchstbetrag für das Schiff. -/
  appliedCap : Nat
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def SmallShip.scope (a : SmallShip) (source : String) : Guard := .all [
  .check "Der Eigentümer ist bezeichnet" (!a.owner.isEmpty),
  .fact "Der ausgewiesene HGB-Stand gilt für den geprüften Zeitpunkt" a.pinnedVersionApplies [source]]

def SmallShip.small (a : SmallShip) : Guard := .all [
  a.scope smallShipScopeSource,
  .check "Der Raumgehalt beträgt höchstens 250 Tonnen" (a.tonnage ≤ 250)]

def SmallShip.half (a : SmallShip) : Guard := .all [
  a.small, a.scope smallShipCapSource,
  .check "Der angesetzte Betrag ist die Hälfte des Betrags für 2 000 Tonnen" (a.appliedCap == a.cap2000 / 2)]

def SmallShip.findings (a : SmallShip) : List (Branch String) :=
  let b := branch a.owner a.atTime.tick?
  [b "small" [smallShipScopeSource]
     "Das Schiff fällt unter die Sonderregel für Schiffe bis zu 250 Tonnen" a.small,
   b "half" [smallShipCapSource]
     "Der Haftungshöchstbetrag beträgt die Hälfte des Betrags für ein Schiff von 2 000 Tonnen" a.half]

inductive Cls where
  | personal | harbour | otherProperty
  deriving BEq, DecidableEq, Repr

structure Rank where
  claimant : String
  atTime : Moment
  higher : Cls
  lower : Cls
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Rank.scope (a : Rank) (source : String) : Guard := .all [
  .check "Der Gläubiger ist bezeichnet" (!a.claimant.isEmpty),
  .fact "Der ausgewiesene HGB-Stand gilt für den geprüften Zeitpunkt" a.pinnedVersionApplies [source]]

def Rank.harbourFirst (a : Rank) : Guard := .all [
  a.scope harbourSource,
  .check "Vorrangig ist ein Anspruch wegen Beschädigung von Hafenanlagen, Wasserstraßen oder Navigationshilfen" (a.higher == .harbour),
  .check "Nachrangig ist ein sonstiger Anspruch nach Artikel 6 Absatz 1 Buchstabe b" (a.lower == .otherProperty)]

def Rank.personalReserved (a : Rank) : Guard := .all [
  a.scope personalSource,
  .check "Der Vorrang betrifft keinen Anspruch wegen Tod oder Körperverletzung" (a.lower != .personal && a.higher != .personal)]

def Rank.findings (a : Rank) : List (Branch String) :=
  let b := branch a.claimant a.atTime.tick?
  [b "harbour" [harbourSource]
     "Der Anspruch wegen Beschädigung von Hafenanlagen und Wasserstraßen geht den sonstigen Ansprüchen vor" a.harbourFirst,
   b "personal" [personalSource]
     "Das Recht der Ansprüche wegen Tod oder Körperverletzung nach Artikel 6 Absatz 2 bleibt unberührt" a.personalReserved]

/-! ### § 615: Lotse -/

inductive PilotClaim where
  | property | passenger | other
  deriving BEq, DecidableEq, Repr

structure Pilot where
  pilot : String
  atTime : Moment
  claim : PilotClaim
  onBoard : Evidence := .unknown
  tonnage : Nat
  /-- Nach dem Schiffszeugnis zulässige Zahl der Fahrgäste. -/
  passengers : Nat
  /-- Der Berechnung des Haftungshöchstbetrags zugrunde gelegte Größe (Tonnen oder Fahrgäste). -/
  basisUsed : Nat
  /-- Ein Fonds in Höhe der errechneten Beträge wurde nach Artikel 11 errichtet. -/
  fundRaised : Evidence := .unknown
  /-- Der Anspruch ist einer des Artikels 2 des Übereinkommens. -/
  article2Claim : Evidence := .unknown
  /-- Aus dem gesonderten Höchstbetrag auf andere Ansprüche verteilter Betrag. -/
  othersPaid : Nat := 0
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Pilot.scope (a : Pilot) (source : String) : Guard := .all [
  .check "Der Lotse ist bezeichnet" (!a.pilot.isEmpty),
  .fact "Der ausgewiesene HGB-Stand gilt für den geprüften Zeitpunkt" a.pinnedVersionApplies [source]]

def Pilot.basis (a : Pilot) : Option Nat :=
  match a.claim with
  | .property => some (min a.tonnage 2000)
  | .passenger => some (min a.passengers 12)
  | .other => none

def Pilot.exceeded (a : Pilot) : Bool :=
  (a.claim == .property && a.tonnage > 2000) || (a.claim == .passenger && a.passengers > 12)

def Pilot.propertyBasis (a : Pilot) : Guard := .all [
  a.scope pilotPropertySource,
  .fact "Der Lotse ist an Bord des gelotsten Schiffes tätig" a.onBoard [pilotPropertySource],
  .check "Es geht um Ansprüche nach Artikel 6 Absatz 1" (a.claim == .property),
  .check "Zugrunde gelegt sind höchstens 2 000 Tonnen" (a.basis == some a.basisUsed)]

def Pilot.passengerBasis (a : Pilot) : Guard := .all [
  a.scope pilotPassengerSource,
  .fact "Der Lotse ist an Bord des gelotsten Schiffes tätig" a.onBoard [pilotPassengerSource],
  .check "Es geht um Ansprüche nach Artikel 7 Absatz 1" (a.claim == .passenger),
  .check "Zugrunde gelegt sind höchstens zwölf Fahrgäste" (a.basis == some a.basisUsed)]

def Pilot.fund (a : Pilot) : Guard := .all [
  a.scope pilotFundSource,
  .fact "Der Lotse ist an Bord des gelotsten Schiffes tätig" a.onBoard [pilotFundSource],
  .check "Der Anspruch ist ein Eigentums- oder Fahrgastanspruch" (a.claim != .other),
  .fact "Ein Fonds in Höhe der errechneten Beträge ist nach Artikel 11 errichtet" a.fundRaised [pilotFundSource]]

def Pilot.article11Disapplied (a : Pilot) : Guard := .all [
  a.scope pilotArt11Source,
  .fact "Der Lotse ist an Bord des gelotsten Schiffes tätig" a.onBoard [pilotArt11Source],
  .check "Der Raumgehalt übersteigt 2 000 Tonnen oder das Schiff darf mehr als zwölf Fahrgäste befördern" a.exceeded]

def Pilot.offBoard (a : Pilot) : Guard := .all [
  a.scope pilotOffBoardSource,
  .deny (.fact "Der Lotse ist an Bord des gelotsten Schiffes tätig" a.onBoard [pilotOffBoardSource]),
  .fact "Es geht um Ansprüche im Sinne des Artikels 2 des Übereinkommens" a.article2Claim [pilotOffBoardSource],
  .check "Der Höchstbetrag ist nach Absatz 1 oder 2 errechnet" (a.basis == some a.basisUsed),
  .check "Aus dem Höchstbetrag wird kein anderer Anspruch befriedigt" (a.othersPaid == 0)]

def Pilot.findings (a : Pilot) : List (Branch String) :=
  let b := branch a.pilot a.atTime.tick?
  [b "property" [pilotPropertySource]
     "Der Lotse haftet höchstens nach einem Raumgehalt von 2 000 Tonnen" a.propertyBasis,
   b "passenger" [pilotPassengerSource]
     "Der Lotse haftet höchstens nach zwölf Fahrgästen" a.passengerBasis,
   b "fund" [pilotFundSource]
     "Errichtung, Verteilung und Wirkungen des Fonds richten sich nach Artikel 11" a.fund,
   b "article11" [pilotArt11Source]
     "Artikel 11 Absatz 3 des Übereinkommens ist nicht anzuwenden" a.article11Disapplied,
   b "off-board" [pilotOffBoardSource]
     "Der Lotse außerhalb des Schiffes kann seine Haftung mit gesondertem, ihm vorbehaltenem Höchstbetrag beschränken" a.offBoard]

/-! ### § 616: Wegfall der Haftungsbeschränkung -/

inductive DebtorKind where
  | legalPerson | partnership | coOwner | other
  deriving BEq, DecidableEq, Repr

structure Debtor where
  name : String
  atTime : Moment
  kind : DebtorKind
  /-- Schaden geht auf Handlung oder Unterlassung eines Organmitglieds oder vertretungsberechtigten Gesellschafters zurück. -/
  representativeAct : Evidence := .unknown
  /-- Diese Handlung schließt die Beschränkung nach Artikel 4 beziehungsweise Artikel V Absatz 2 aus. -/
  article4Conduct : Evidence := .unknown
  /-- Schaden geht auf Handlung oder Unterlassung des Korrespondentreeders zurück. -/
  correspondentAct : Evidence := .unknown
  /-- Der in Anspruch genommene Gesellschafter beruft sich auf die Beschränkung seiner persönlichen Haftung. -/
  partnerInvokes : Evidence := .unknown
  /-- Die Gesellschaft kann ihre Haftung für denselben Anspruch beschränken. -/
  companyMayLimit : Evidence := .unknown
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Debtor.scope (a : Debtor) (source : String) : Guard := .all [
  .check "Der Schuldner ist bezeichnet" (!a.name.isEmpty),
  .fact "Der ausgewiesene HGB-Stand gilt für den geprüften Zeitpunkt" a.pinnedVersionApplies [source]]

def Debtor.entity (a : Debtor) : Bool := a.kind == .legalPerson || a.kind == .partnership

def Debtor.attribution (a : Debtor) : Guard := .all [
  a.scope representativeSource,
  .check "Der Schuldner ist eine juristische Person oder eine Personenhandelsgesellschaft" a.entity,
  .fact "Der Schaden geht auf Handlung oder Unterlassung eines Vertretungsberechtigten zurück" a.representativeAct [representativeSource]]

def Debtor.conduct (a : Debtor) : Guard := .all [
  a.scope art4Source,
  .fact "Die Handlung schließt die Beschränkung nach Artikel 4 des Übereinkommens aus" a.article4Conduct [art4Source]]

def Debtor.entityLoses (a : Debtor) : Guard := .all [a.scope lossSource, a.attribution, a.conduct]

def Debtor.coOwnerLoses (a : Debtor) : Guard := .all [
  a.scope correspondentSource,
  .check "Der Schuldner ist ein Mitreeder" (a.kind == .coOwner),
  .fact "Der Schaden geht auf Handlung oder Unterlassung des Korrespondentreeders zurück" a.correspondentAct [correspondentSource],
  a.conduct]

def Debtor.partnerMayLimit (a : Debtor) : Guard := .all [
  a.scope partnerSource,
  .check "Der Schuldner ist eine Personenhandelsgesellschaft" (a.kind == .partnership),
  .fact "Der Gesellschafter beruft sich auf die Beschränkung seiner persönlichen Haftung" a.partnerInvokes [partnerSource],
  .fact "Die Gesellschaft kann ihre Haftung für denselben Anspruch beschränken" a.companyMayLimit [partnerSource]]

def Debtor.findings (a : Debtor) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "entity-loses" [lossSource]
     "Der Schuldner kann seine Haftung nicht beschränken" a.entityLoses,
   b "attribution" [representativeSource]
     "Der Schaden ist einem Vertretungsberechtigten zuzurechnen" a.attribution,
   b "conduct" [art4Source]
     "Die Handlung schließt die Haftungsbeschränkung nach Artikel 4 aus" a.conduct,
   b "co-owner" [correspondentSource]
     "Der Mitreeder kann seine Haftung nicht beschränken" a.coOwnerLoses,
   b "partner" [partnerSource]
     "Der Gesellschafter kann seine persönliche Haftung beschränken" a.partnerMayLimit]

/-! ### § 617: Verfahren -/

inductive FundKind where
  | llmcArticle11 | clcArticleV3 | other
  deriving BEq, DecidableEq, Repr

inductive Regime where
  | distributionOrdinance | other
  deriving BEq, DecidableEq, Repr

structure Procedure where
  debtor : String
  atTime : Moment
  fundKind : FundKind
  regime : Regime
  limitationInvoked : Evidence := .unknown
  fundEstablished : Evidence := .unknown
  zpo305aApplies : Evidence := .unknown
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Procedure.scope (a : Procedure) (source : String) : Guard := .all [
  .check "Der Schuldner ist bezeichnet" (!a.debtor.isEmpty),
  .fact "Der ausgewiesene HGB-Stand gilt für den geprüften Zeitpunkt" a.pinnedVersionApplies [source]]

def Procedure.fundRegime (a : Procedure) : Guard := .all [
  a.scope fundRegimeSource,
  .check "Es geht um einen Fonds nach Artikel 11 des Übereinkommens oder Artikel V Absatz 3 des Übereinkommens von 1992" (a.fundKind != .other),
  .check "Die Schifffahrtsrechtliche Verteilungsordnung regelt das Verfahren" (a.regime == .distributionOrdinance)]

/-- Ob ein Fonds errichtet ist, wird nach Absatz 2 Satz 1 bewusst nicht geprüft. -/
def Procedure.withoutFund (a : Procedure) : Guard := .all [
  a.scope withoutFundSource,
  .fact "Die Haftungsbeschränkung wird nach dem Übereinkommen geltend gemacht" a.limitationInvoked [withoutFundSource]]

def Procedure.zpoReserved (a : Procedure) : Guard := .all [
  a.scope zpoSource,
  .fact "§ 305a der Zivilprozessordnung ist einschlägig" a.zpo305aApplies [zpoSource]]

def Procedure.findings (a : Procedure) : List (Branch String) :=
  let b := branch a.debtor a.atTime.tick?
  [b "regime" [fundRegimeSource]
     "Errichtung und Verteilung des Fonds bestimmen sich nach der Schifffahrtsrechtlichen Verteilungsordnung" a.fundRegime,
   b "without-fund" [withoutFundSource]
     "Die Haftungsbeschränkung kann auch ohne errichteten Fonds geltend gemacht werden" a.withoutFund,
   b "zpo" [zpoSource]
     "§ 305a der Zivilprozessordnung bleibt unberührt" a.zpoReserved]

namespace Examples

def evaluation : Moment := ⟨date("2026-12-10"), 0⟩

def limitation : Limitation :=
  { debtor := "Hanse Reederei GmbH", atTime := evaluation, kind := .seaClaim, entitledPerson := .yes,
    clc1992Applies := .no, domesticServiceContract := .unknown, pinnedVersionApplies := .yes }

theorem limitation_follows_the_conventions_but_not_for_excluded_claims :
    limitation.convention.established ∧ limitation.limitable.established ∧ limitation.supplement.established ∧
    ({ limitation with entitledPerson := .no } : Limitation).convention.established false ∧
    !({ limitation with entitledPerson := .unknown } : Limitation).limitable.established ∧
    ({ limitation with kind := .bunkerOil } : Limitation).bunker.established ∧
    ({ limitation with kind := .oilPollution1992, clc1992Applies := .yes } : Limitation).oil.established ∧
    ({ limitation with kind := .pollutionOutsideCLC } : Limitation).analogous.established ∧
    ({ limitation with kind := .pollutionOutsideCLC, clc1992Applies := .yes } : Limitation).analogous.established false ∧
    ({ limitation with kind := .employment, domesticServiceContract := .yes } : Limitation).employmentExcluded.established ∧
    ({ limitation with kind := .employment, domesticServiceContract := .yes } : Limitation).limitable.established false ∧
    ({ limitation with kind := .employment, domesticServiceContract := .no } : Limitation).employmentExcluded.established false ∧
    ({ limitation with kind := .legalCosts } : Limitation).costsExcluded.established ∧
    ({ limitation with kind := .legalCosts } : Limitation).supplement.established false := by decide +kernel

def mixed : Mixed :=
  { debtor := "Hanse Reederei GmbH", atTime := evaluation, pollutionAllocated := 400, otherAllocated := 900,
    pollutionCap := 500, otherCap := 1000, sameEvent := .yes, pinnedVersionApplies := .yes }

theorem pollution_and_other_claims_keep_their_own_maximum_amounts :
    mixed.separate.established ∧
    ({ mixed with pollutionAllocated := 501 } : Mixed).separate.established false ∧
    ({ mixed with otherAllocated := 1001 } : Mixed).separate.established false ∧
    ({ mixed with pollutionAllocated := 500, otherAllocated := 1000 } : Mixed).separate.established ∧
    !({ mixed with sameEvent := .unknown } : Mixed).separate.established := by decide +kernel

def wreck : Wreck :=
  { debtor := "Hanse Reederei GmbH", atTime := evaluation, kind := .raising, contractualFee := .no,
    sameEventAndGroup := .yes, art6Cap := 800, wreckCap := 800, wreckPaid := 700, pinnedVersionApplies := .yes }

theorem wreck_claims_have_a_separate_exclusive_maximum_unless_contractual :
    wreck.raising.established ∧ wreck.limitable.established ∧ wreck.capFollowsConvention.established ∧
    wreck.groupCap.established ∧ wreck.exclusive.established ∧ wreck.contractualExcluded.established false ∧
    ({ wreck with kind := .cargoRemoval } : Wreck).cargo.established ∧
    ({ wreck with kind := .other } : Wreck).separateCap.established false ∧
    ({ wreck with contractualFee := .yes } : Wreck).contractualExcluded.established ∧
    ({ wreck with contractualFee := .yes } : Wreck).limitable.established false ∧
    ({ wreck with wreckCap := 801 } : Wreck).capFollowsConvention.established false ∧
    ({ wreck with wreckPaid := 801 } : Wreck).groupCap.established false ∧
    ({ wreck with otherPaid := 1 } : Wreck).exclusive.established false := by decide +kernel

def smallShip : SmallShip :=
  { owner := "Küstenschifffahrt Kiel KG", atTime := evaluation, tonnage := 250, cap2000 := 1000, appliedCap := 500,
    pinnedVersionApplies := .yes }

def rank : Rank :=
  { claimant := "Hafenbetrieb Cuxhaven", atTime := evaluation, higher := .harbour, lower := .otherProperty,
    pinnedVersionApplies := .yes }

theorem small_ships_get_half_the_cap_and_harbour_claims_rank_first :
    smallShip.small.established ∧ smallShip.half.established ∧
    ({ smallShip with tonnage := 251 } : SmallShip).small.established false ∧
    ({ smallShip with appliedCap := 1000 } : SmallShip).half.established false ∧
    ({ smallShip with tonnage := 100, appliedCap := 500 } : SmallShip).half.established ∧
    rank.harbourFirst.established ∧ rank.personalReserved.established ∧
    ({ rank with higher := .otherProperty, lower := .harbour } : Rank).harbourFirst.established false ∧
    ({ rank with lower := .personal } : Rank).harbourFirst.established false ∧
    ({ rank with lower := .personal } : Rank).personalReserved.established false := by decide +kernel

def pilot : Pilot :=
  { pilot := "Lotse Meyer", atTime := evaluation, claim := .property, onBoard := .yes, tonnage := 5000,
    passengers := 20, basisUsed := 2000, fundRaised := .yes, article2Claim := .yes, pinnedVersionApplies := .yes }

theorem pilot_is_capped_at_2000_tons_and_twelve_passengers :
    pilot.propertyBasis.established ∧ pilot.article11Disapplied.established ∧ pilot.fund.established ∧
    ({ pilot with tonnage := 1500, basisUsed := 1500 } : Pilot).propertyBasis.established ∧
    ({ pilot with tonnage := 1500, basisUsed := 1500 } : Pilot).article11Disapplied.established false ∧
    ({ pilot with basisUsed := 5000 } : Pilot).propertyBasis.established false ∧
    ({ pilot with claim := .passenger, basisUsed := 12 } : Pilot).passengerBasis.established ∧
    ({ pilot with claim := .passenger, basisUsed := 12 } : Pilot).article11Disapplied.established ∧
    ({ pilot with claim := .passenger, passengers := 10, basisUsed := 10 } : Pilot).article11Disapplied.established false ∧
    ({ pilot with onBoard := .no } : Pilot).propertyBasis.established false ∧
    ({ pilot with onBoard := .no } : Pilot).offBoard.established ∧
    ({ pilot with onBoard := .no, othersPaid := 1 } : Pilot).offBoard.established false ∧
    ({ pilot with claim := .other } : Pilot).fund.established false ∧
    pilot.offBoard.established false := by decide +kernel

def debtor : Debtor :=
  { name := "Hanse Reederei GmbH", atTime := evaluation, kind := .legalPerson, representativeAct := .yes,
    article4Conduct := .yes, correspondentAct := .unknown, partnerInvokes := .unknown, companyMayLimit := .unknown,
    pinnedVersionApplies := .yes }

theorem limitation_is_lost_only_through_conduct_of_a_representative :
    debtor.entityLoses.established ∧ debtor.attribution.established ∧ debtor.conduct.established ∧
    ({ debtor with representativeAct := .no } : Debtor).entityLoses.established false ∧
    ({ debtor with article4Conduct := .no } : Debtor).entityLoses.established false ∧
    !({ debtor with article4Conduct := .unknown } : Debtor).entityLoses.established ∧
    ({ debtor with kind := .other } : Debtor).entityLoses.established false ∧
    ({ debtor with kind := .coOwner, representativeAct := .unknown, correspondentAct := .yes } : Debtor).coOwnerLoses.established ∧
    ({ debtor with kind := .coOwner, correspondentAct := .no } : Debtor).coOwnerLoses.established false ∧
    ({ debtor with kind := .partnership, partnerInvokes := .yes, companyMayLimit := .yes } : Debtor).partnerMayLimit.established ∧
    ({ debtor with kind := .partnership, partnerInvokes := .yes, companyMayLimit := .no } : Debtor).partnerMayLimit.established false := by
  decide +kernel

def procedure : Procedure :=
  { debtor := "Hanse Reederei GmbH", atTime := evaluation, fundKind := .llmcArticle11, regime := .distributionOrdinance,
    limitationInvoked := .yes, fundEstablished := .no, zpo305aApplies := .yes, pinnedVersionApplies := .yes }

theorem limitation_can_be_invoked_without_a_fund :
    procedure.fundRegime.established ∧ procedure.withoutFund.established ∧ procedure.zpoReserved.established ∧
    ({ procedure with fundEstablished := .yes } : Procedure).withoutFund.established ∧
    ({ procedure with fundEstablished := .unknown } : Procedure).withoutFund.established ∧
    ({ procedure with limitationInvoked := .no } : Procedure).withoutFund.established false ∧
    ({ procedure with fundKind := .other } : Procedure).fundRegime.established false ∧
    ({ procedure with regime := .other } : Procedure).fundRegime.established false ∧
    ({ procedure with zpo305aApplies := .no } : Procedure).zpoReserved.established false := by decide +kernel

private def limitationCase (id description : String) (a : Limitation) : PackageCase :=
  ⟨"hgb-maritime-liability-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Geprüft ist, ob die Haftung nach § 611 beschränkt werden kann. Die Eigenschaft als berechtigte Person nach Artikel 1, die Anwendbarkeit des Übereinkommens von 1992 und das auf den Dienstvertrag anzuwendende Recht werden als Belege eingegeben; die Beträge des Übereinkommens bleiben außer Betracht."]⟩

private def mixedCase (id description : String) (a : Mixed) : PackageCase :=
  ⟨"hgb-maritime-liability-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Die Höchstbeträge des Übereinkommens und die verteilten Beträge werden als Eingaben (Platzhalter in Rechnungseinheiten) verwendet."]⟩

private def wreckCase (id description : String) (a : Wreck) : PackageCase :=
  ⟨"hgb-maritime-liability-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Der Höchstbetrag nach Artikel 6 Absatz 1 Buchstabe b wird als Eingabe verwendet und nicht berechnet; Artikel 6 Absatz 2 und 3 bleiben nach § 612 Absatz 2 Satz 3 außer Betracht."]⟩

private def smallCase (id description : String) (a : SmallShip) : PackageCase :=
  ⟨"hgb-maritime-liability-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Der Höchstbetrag für 2 000 Tonnen wird als Eingabe verwendet; die Hälfte wird ganzzahlig abgerundet."]⟩

private def rankCase (id description : String) (a : Rank) : PackageCase :=
  ⟨"hgb-maritime-liability-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Geprüft ist allein der Rang der Anspruchsklassen nach § 614; die Verteilung der Beträge bleibt offen."]⟩

private def pilotCase (id description : String) (a : Pilot) : PackageCase :=
  ⟨"hgb-maritime-liability-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Raumgehalt und Fahrgastzahl nach dem Schiffszeugnis werden als Eingaben verwendet; die Beträge nach Artikel 6 und 7 werden nicht berechnet."]⟩

private def debtorCase (id description : String) (a : Debtor) : PackageCase :=
  ⟨"hgb-maritime-liability-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Ob die Handlung die Beschränkung nach Artikel 4 ausschließt (Absicht oder Leichtfertigkeit mit Bewusstsein) und wer vertretungsberechtigt ist, wird als Beleg eingegeben."]⟩

private def procedureCase (id description : String) (a : Procedure) : PackageCase :=
  ⟨"hgb-maritime-liability-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Geprüft ist allein, ob die Haftungsbeschränkung ohne Fonds geltend gemacht werden kann und welche Regeln das Fondsverfahren bestimmen; die Verteilungsordnung selbst wird nicht modelliert."]⟩

def cases : List PackageCase := [
  limitationCase "sea-claim" "Der Reeder beruft sich auf die Haftungsbeschränkung für eine Seeforderung." limitation,
  limitationCase "bunker-oil" "Es geht um Bunkerölverschmutzungsschäden." { limitation with kind := .bunkerOil },
  limitationCase "oil-liability-1992" "Der Anspruch beruht auf dem Haftungsübereinkommen von 1992."
    { limitation with kind := .oilPollution1992, clc1992Applies := .yes },
  limitationCase "pollution-by-analogy" "Es geht um Verschmutzungsschäden, auf die das Übereinkommen von 1992 nicht anzuwenden ist."
    { limitation with kind := .pollutionOutsideCLC },
  limitationCase "employment-domestic" "Ein Besatzungsmitglied macht Ansprüche aus einem Dienstvertrag inländischen Rechts geltend."
    { limitation with kind := .employment, domesticServiceContract := .yes },
  limitationCase "legal-costs" "Verlangt werden die Kosten der Rechtsverfolgung."
    { limitation with kind := .legalCosts },
  limitationCase "not-entitled" "Der Schuldner ist keine nach Artikel 1 berechtigte Person."
    { limitation with entitledPerson := .no },
  mixedCase "separate-caps" "Aus einem Ereignis entstehen Verschmutzungsansprüche und sonstige Ansprüche; jede Gruppe bleibt in ihrem Höchstbetrag." mixed,
  mixedCase "pollution-over-cap" "Die Verschmutzungsansprüche greifen auf den Höchstbetrag der übrigen Ansprüche zu."
    { mixed with pollutionAllocated := 600, otherAllocated := 700 },
  wreckCase "wreck-raising" "Verlangt werden die Kosten der Hebung des gesunkenen Schiffes." wreck,
  wreckCase "cargo-removal" "Verlangt werden die Kosten der Beseitigung der Ladung." { wreck with kind := .cargoRemoval },
  wreckCase "contractual-fee" "Der Anspruch betrifft ein mit dem Haftpflichtigen vertraglich vereinbartes Entgelt."
    { wreck with contractualFee := .yes },
  wreckCase "wreck-fund-shared" "Aus dem Wrack-Höchstbetrag wurden auch andere Ansprüche befriedigt."
    { wreck with otherPaid := 100 },
  smallCase "small-ship" "Ein Küstenschiff mit 250 Tonnen erhält die Hälfte des Höchstbetrags." smallShip,
  smallCase "ship-just-over-250" "Das Schiff hat 251 Tonnen."
    { smallShip with tonnage := 251 },
  rankCase "harbour-first" "Ein Hafenbetrieb verlangt Ersatz für die Beschädigung einer Kaianlage." rank,
  rankCase "personal-injury" "Der Vorrang soll gegenüber einem Anspruch wegen Körperverletzung gelten."
    { rank with lower := .personal },
  pilotCase "pilot-large-ship" "Der an Bord tätige Lotse haftet für Schäden an einem Schiff mit 5 000 Tonnen." pilot,
  pilotCase "pilot-passengers" "Der Lotse haftet für Personenschäden; das Schiff darf 20 Fahrgäste befördern."
    { pilot with claim := .passenger, basisUsed := 12 },
  pilotCase "pilot-small-ship" "Der Lotse lotst ein Schiff mit 1 500 Tonnen."
    { pilot with tonnage := 1500, basisUsed := 1500 },
  pilotCase "pilot-off-board" "Ein Lotse berät von Land aus; sein Höchstbetrag steht nur den Ansprüchen gegen ihn zur Verfügung."
    { pilot with onBoard := .no },
  debtorCase "company-organ" "Ein Geschäftsführer der Reederei-GmbH handelt mit Schädigungsabsicht." debtor,
  debtorCase "no-representative" "Der Schaden geht auf einen einfachen Mitarbeiter zurück."
    { debtor with representativeAct := .no },
  debtorCase "no-article-4-conduct" "Das Verhalten des Vertretungsberechtigten ist nicht qualifiziert."
    { debtor with article4Conduct := .no },
  debtorCase "co-owner-correspondent" "Der Korrespondentreeder verursacht den Schaden qualifiziert; ein Mitreeder wird in Anspruch genommen."
    { debtor with kind := .coOwner, representativeAct := .unknown, correspondentAct := .yes },
  debtorCase "partner-personal" "Ein Gesellschafter einer Reederei-KG beruft sich auf die Beschränkung seiner persönlichen Haftung."
    { debtor with kind := .partnership, partnerInvokes := .yes, companyMayLimit := .yes },
  procedureCase "no-fund" "Die Haftungsbeschränkung wird ohne errichteten Fonds geltend gemacht." procedure,
  procedureCase "fund-established" "Ein Fonds ist errichtet." { procedure with fundEstablished := .yes },
  procedureCase "not-invoked" "Der Schuldner beruft sich nicht auf die Haftungsbeschränkung."
    { procedure with limitationInvoked := .no }
]

end Examples

def package : Package :=
  ⟨"maritime-liability-limitation", "Allgemeine Haftungsbeschränkung im Seehandel nach §§ 611–617 HGB", Examples.cases⟩

end GermanLegalLean.HGB.MaritimeLiabilityLimitation
