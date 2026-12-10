import GermanLegalLean.Statutes.BGB.TestamentaryLegacyObjectExtent

namespace GermanLegalLean.BGB.TestamentaryLegacyShips

open TestamentaryLegacyAllocation (Legacy Scope)
open TestamentaryLegacyAllocation.Burden (RoleAt)
open TestamentaryLegacyObjectExtent (Reading)
open TestamentaryLegacyObjectExtent.MortgageSatisfaction
  (AmountKey Caps DebtBasis Link Outstanding Priority ThirdRecovery)
open MortgageEstablishmentAndScope (Money)
open Std.Internal (Rat mkRat)

abbrev ownId := "bgb.2168a.1.testators-own-ship-hypothec"
abbrev dutyId := "bgb.2168a.1.satisfaction-of-secured-creditor"
abbrev valuationId := "bgb.2168a.1.valuation-at-craft-title-transfer"
abbrev rankId := "bgb.2168a.1.deduct-senior-craft-burdens"
abbrev thirdId := "bgb.2168a.1.effect-of-third-party-satisfaction"
abbrev maximumId := "bgb.2168a.1.maximum-ship-hypothec-excluded"
abbrev groupId := "bgb.2168a.1.share-of-common-ship-hypothec"
abbrev groupValueId := "bgb.2168a.1.ranked-valuation-of-all-group-members"

private def ownRefs := [ownId, TestamentaryLegacyObjectExtent.ownChargeId]
private def dutyRefs := [dutyId, TestamentaryLegacyObjectExtent.satisfactionId]
private def timeRefs := [valuationId, TestamentaryLegacyObjectExtent.transferValueId]
private def rankRefs := [rankId, TestamentaryLegacyObjectExtent.seniorDeductionId]
private def thirdRefs := [thirdId, TestamentaryLegacyObjectExtent.thirdRecoveryId]
private def maxRefs := [maximumId, TestamentaryLegacyObjectExtent.maximumId]
private def groupRefs := [groupId, groupValueId, TestamentaryLegacyObjectExtent.jointLimitId,
  TestamentaryLegacyObjectExtent.jointValuationId]

private def missing (label : String) (refs : List String) : Guard := .fact label .unknown refs
private def contested (label : String) (refs : List String) : Guard := .fact label .disputed refs
private def linked (same : Bool) (label : String) (refs : List String) : Guard :=
  if same then .top else missing label refs

private def datedComparison (label : String) (holds : Bool) (refs : List String) : Guard :=
  .atom ⟨label, if holds then .yes else .no, .comparison, refs⟩

private def supportedCompleteness (label : String) (e : Evidence) (refs : List String) : Guard :=
  .fact label (if e == .no then .unknown else e) refs

private def distinct (names : List String) : Bool :=
  names.all (!·.isEmpty) && names.eraseDups.length == names.length

inductive RegisterKind where
  | sea | inland | construction | outsideScope | foreign | unknown | disputed
  deriving BEq, Repr

structure CraftKey where
  craft : String
  registerCourt : String
  entry : String
  kind : RegisterKind
  deriving BEq, Repr

structure RegistrationAt where
  key : CraftKey
  time : Tick
  lawfulCurrentEntry : Evidence := .unknown
  deriving Repr

def RegistrationAt.registered (r : RegistrationAt) (time : Tick) (refs : List String) : Guard :=
  match r.key.kind with
  | .outsideScope => .fact "Für das Objekt ist eine einschlägige Registereintragung rechtlich ausgeschlossen" .no refs
  | .foreign => missing "Anwendbares Register- und Sachenrecht bei ausländischer Eintragung erfordert gesonderte Prüfung" refs
  | .unknown => missing "Einschlägige Schiffsregisterart und Eintragung sind festgestellt" refs
  | .disputed => contested "Relevante deutsche Registereintragung oder Registerart ist streitig" refs
  | .sea | .inland | .construction => .all [
    linked (r.time == time) s!"Die Registerprüfung betrifft den maßgeblichen Zeitpunkt t={time}" refs,
    linked (!r.key.craft.isEmpty && !r.key.registerCourt.isEmpty && !r.key.entry.isEmpty)
      "Schiff oder Schiffsbauwerk, deutsches Registergericht und Eintragung sind bezeichnet" refs,
    .fact "Die zum Objekt passende Eintragung im deutschen See-, Binnen- oder Schiffsbauwerksregister besteht im geprüften Zeitpunkt"
      r.lawfulCurrentEntry refs]

structure SecurityKey where
  craft : CraftKey
  mortgage : String
  debt : String
  creditor : String
  debtor : String
  deriving BEq, Repr

structure SecurityAt where
  key : SecurityKey
  time : Tick
  liveShipHypothec : Evidence := .unknown
  securesIdentifiedDebt : Evidence := .unknown
  deriving Repr

def SecurityAt.live (s : SecurityAt) (refs : List String) : Guard := .all [
  linked (!s.key.mortgage.isEmpty && !s.key.creditor.isEmpty)
    "Schiffshypothek und rechtlicher Gläubiger sind bezeichnet" refs,
  .fact s!"Die bezeichnete Schiffshypothek belastet genau das zugeordnete Objekt wirksam bei t={s.time}"
    s.liveShipHypothec refs]

def SecurityAt.secures (s : SecurityAt) (refs : List String) : Guard := .all [s.live refs,
  linked (!s.key.debt.isEmpty && !s.key.debtor.isEmpty) "Gesicherte Schuld und ihr Schuldner sind bezeichnet" refs,
  .fact s!"Diese Schiffshypothek sichert bei t={s.time} gerade die bezeichnete Schuld"
    s.securesIdentifiedDebt refs]

structure Opening where
  legacy : Legacy
  registration : RegistrationAt
  security : SecurityAt
  belongsToEstate : Evidence := .unknown
  deriving Repr

def Opening.scope (o : Opening) : Scope := o.legacy.scope

def Opening.link (o : Opening) : Link :=
  ⟨o.scope.key, o.security.key.mortgage, o.security.key.debt, o.security.key.creditor, o.security.key.debtor⟩

def Opening.craft (o : Opening) : CraftKey := o.registration.key

def Opening.qualified (o : Opening) (refs : List String) : Guard := .all [
  o.legacy.guard refs,
  linked (o.scope.key.benefit == o.craft.craft && o.security.key.craft == o.craft &&
      o.security.time == o.scope.key.fall)
    "Register, Vermächtnis und Hypothekenakte betreffen denselben Gegenstand im Erbfall" refs,
  o.registration.registered o.scope.key.fall refs,
  o.security.live refs]

structure OwnHypothec where
  opening : Opening
  actualRightHeldByTestator : Evidence
  reading : Reading
  deriving Repr

def OwnHypothec.review (f : OwnHypothec) : Guard := .all [f.opening.qualified ownRefs,
  .check "Die Person des Hypothekeninhabers ist mit der des Erblassers identisch"
    (f.opening.security.key.creditor == f.opening.scope.key.testator),
  .fact "Dem Erblasser steht die Schiffshypothek beim Erbfall rechtlich zu. Eine Registervermutung wird hier nicht ungeprüft übernommen"
    f.actualRightHeldByTestator ownRefs]

def OwnHypothec.included (f : OwnHypothec) : Guard :=
  .all [f.review, f.reading.circumstances f.opening.scope f.opening.link.mortgage ownRefs]

def OwnHypothec.excluded (f : OwnHypothec) : Guard :=
  .all [f.review, .deny (f.reading.circumstances f.opening.scope f.opening.link.mortgage ownRefs)]

inductive HypothecForm where
  | maximum (legallyDetermined : Evidence)
  | ordinary (legallyDetermined : Evidence)
  | unknown | disputed
  deriving Repr

structure Event where
  id : String
  time : Tick
  establishedAtTime : Evidence := .unknown
  deriving Repr

def Event.recorded (e : Event) (label : String) (refs : List String) : Guard := .all [
  linked (!e.id.isEmpty) "Der konkrete Vorgang ist bezeichnet" refs,
  .fact s!"{label} bei t={e.time} ist belegt" e.establishedAtTime refs]

private def coherentEvents (a b : Event) (mayBeSameAct : Bool) (refs : List String) : Guard :=
  if a.establishedAtTime == .yes && b.establishedAtTime == .yes && !a.id.isEmpty && a.id == b.id &&
      (!mayBeSameAct || a.time != b.time) then
    contested s!"Vorgangskennung {a.id} trägt unvereinbare Zeiten oder Handlungsrollen" refs
  else .top

structure TitleEntry where
  craft : CraftKey
  recipient : String
  entryAct : Event
  legallyEnteredTitleForThisTransfer : Evidence := .unknown
  deriving Repr

structure Title where
  security : SecurityKey
  recipient : String
  effect : Event
  agreement : Event
  legallyEffectiveAgreementForThisTransfer : Evidence := .unknown
  fulfilsLegacy : Evidence := .unknown
  entry : Option TitleEntry := none
  deriving Repr

def Title.registeredAcquisition (t : Title) : Guard :=
  match t.entry with
  | none => missing "Eintragung des Eigentumsübergangs in genau das Binnen- oder Schiffsbauwerksregister" timeRefs
  | some r => .all [
    linked (r.craft == t.security.craft && r.recipient == t.recipient)
      "Registereintragung betrifft denselben Gegenstand und denselben Eigentumserwerber" timeRefs,
    r.entryAct.recorded "Eintragung des Eigentumsübergangs" timeRefs,
    .fact "Gerade dieser Eigentumsübergang ist rechtlich wirksam im einschlägigen Register vollzogen"
      r.legallyEnteredTitleForThisTransfer timeRefs,
    coherentEvents t.agreement r.entryAct false timeRefs,
    coherentEvents t.effect r.entryAct true timeRefs,
    datedComparison "Das Eigentum geht erst mit dem Zusammentreffen wirksamer Einigung und Eintragung über"
      (t.effect.time == max t.agreement.time r.entryAct.time) timeRefs]

def Title.acquired (t : Title) (o : Opening) (legatee : String) : Guard := .all [
  o.qualified timeRefs,
  linked (t.security == o.security.key && t.recipient == legatee && !legatee.isEmpty)
    "Eigentumsübergang betrifft dieselbe Sache, Hypothek, Schuld und den bezeichneten Vermächtnisnehmer" timeRefs,
  t.effect.recorded "Eigentumsübergang" timeRefs,
  t.agreement.recorded "Dingliche Einigung" timeRefs,
  .fact "Die konkret bezeichnete dingliche Einigung ist für diesen Erwerb wirksam"
    t.legallyEffectiveAgreementForThisTransfer timeRefs,
  .fact "Eigentum ging in Erfüllung dieses Vermächtnisses über" t.fulfilsLegacy timeRefs,
  datedComparison "Der geprüfte Vollzug liegt zwischen Erbfall und Bewertung"
    (o.scope.key.fall ≤ t.effect.time && t.effect.time ≤ o.scope.asOf) timeRefs,
  coherentEvents t.effect t.agreement true timeRefs,
  match o.craft.kind with
  | .sea => datedComparison "Beim Seeschiff bestimmt die wirksame Einigung den Vollzugszeitpunkt"
      (t.effect.time == t.agreement.time) timeRefs
  | .inland | .construction => t.registeredAcquisition
  | .outsideScope => .bottom
  | .foreign => missing "Der rechtliche Eigentumserwerb bei ausländischer Registrierung ist hier nicht geprüft" timeRefs
  | .unknown => missing "Maßgeblicher gesetzlicher Übertragungsweg des registrierten Objekts" timeRefs
  | .disputed => contested "Gesetzlicher Übertragungsweg des registrierten Objekts ist streitig" timeRefs]

structure Premises where
  opening : Opening
  heir : String
  legatee : String
  heirRole : RoleAt
  legateeRole : RoleAt
  form : HypothecForm
  basis : DebtBasis
  reading : Reading
  title : Option Title := none
  deriving Repr

def Premises.maximum (p : Premises) : Guard :=
  match p.form with
  | .maximum e => supportedCompleteness "Diese Schiffshypothek ist rechtlich als Höchstbetragshypothek bestimmt" e maxRefs
  | .ordinary e => .deny (supportedCompleteness "Diese Schiffshypothek ist rechtlich als andere als eine Höchstbetragshypothek bestimmt" e maxRefs)
  | .unknown => missing "Rechtliche Einordnung dieser Schiffshypothek nach SchRG § 75" maxRefs
  | .disputed => contested "Rechtliche Einordnung als Schiffshypothek mit Höchstbetrag ist streitig" maxRefs

def Premises.estateCollateral (p : Premises) (refs : List String) : Guard := .all [
  p.opening.qualified refs,
  .fact "Der vermachte Gegenstand gehört beim Erbfall zum Nachlass" p.opening.belongsToEstate refs]

def Premises.estateSecurity (p : Premises) (refs : List String) : Guard :=
  .all [p.estateCollateral refs, p.opening.security.secures refs]

def Premises.debtBasis (p : Premises) : Guard :=
  let testator := p.opening.scope.key.testator
  match p.basis with
  | .owedByTestator e => .all [
    .check "Schuldner ist der Erblasser" (p.opening.link.debtor == testator),
    .fact "Es besteht die konkret bezeichnete eigene Schuld des Erblassers" e dutyRefs]
  | .testatorOwesSatisfactionTowardDebtor e => .all [
    .check "Die gesicherte Schuld ist die Schuld einer vom Erblasser verschiedenen Person" (p.opening.link.debtor != testator),
    .fact "Der Erblasser schuldet diesem Schuldner die Berichtigung genau der gesicherten Schuld" e dutyRefs]
  | .other e => .deny (supportedCompleteness "Beide gesetzlich benannten Bezüge der Schuld zum Erblasser sind ausgeschlossen" e dutyRefs)
  | .unknown => missing "Eigene Schuld oder Pflicht zur Berichtigung gegenüber dem Schuldner" dutyRefs
  | .disputed => contested "Bezug dieser Schuld zum Erblasser ist streitig" dutyRefs

def Premises.defaultBasis (p : Premises) : Guard :=
  let s := p.opening.scope
  let roleTime := (p.title.map (fun (t : Title) => t.effect.time)).getD s.asOf
  .all [p.estateSecurity dutyRefs, .deny p.maximum, p.debtBasis,
    .check "Das geprüfte Innenverhältnis hat einen bezeichneten Erben und einen davon verschiedenen Vermächtnisnehmer"
      (distinct [p.heir, p.legatee]),
    p.heirRole.isRole s p.heir roleTime .heir dutyRefs,
    p.legateeRole.isRole s p.legatee roleTime .legatee dutyRefs,
    p.reading.defaultDirection s .satisfyMortgage p.opening.link.mortgage dutyRefs]

def Premises.acquired (p : Premises) : Guard :=
  match p.title with
  | some title => title.acquired p.opening p.legatee
  | none => missing "Eigentumserwerb des bezeichneten Vermächtnisnehmers zu einer bestimmten Zeit" timeRefs

def Premises.amountKey (p : Premises) : Option AmountKey :=
  p.title.map fun title => ⟨p.opening.link, title.effect.id, title.effect.time⟩

def Premises.snapshot (p : Premises) (k : AmountKey) (refs : List String) : Guard :=
  linked (p.amountKey == some k)
    "Betrags- oder Wertakte betrifft den für dieses Vermächtnis belegten Eigentumsübergang und dieselbe Forderung" refs

structure ValueKey where
  acquisition : AmountKey
  craft : CraftKey
  relativeTo : String
  deriving BEq, Repr

structure Ranking where
  valuation : ValueKey
  burden : String
  rank : Priority
  legallyAssessedPositionAtTransfer : Evidence := .unknown
  deduction : Option Money := none
  assessedDeduction : Evidence := .unknown
  deriving Repr

structure Valuation where
  key : ValueKey
  gross : Money
  valueAssessedAtAcquisition : Evidence := .unknown
  ranking : List Ranking := []
  inventoryOfSeniorBurdensComplete : Evidence := .unknown
  deriving Repr

def Ranking.qualified (r : Ranking) (v : Valuation) : Guard := .all [
  linked (r.valuation == v.key) "Rangbewertung betrifft genau diese Last am Gegenstand gegenüber derselben Schiffshypothek und beim Eigentumsübergang" rankRefs,
  .check "Die rangmäßig beurteilte Last ist ein gesondert bezeichnetes Recht"
    (!r.burden.isEmpty && r.burden != v.key.relativeTo),
  .fact "Bestand der Belastung und ihr konkreter Rang zur Zeit des Eigentumsübergangs sind rechtlich beurteilt"
    r.legallyAssessedPositionAtTransfer rankRefs,
  match r.rank with
  | .senior => .all [
    .fact "Der Abzugsbetrag der konkret vorrangigen Belastung ist für denselben Zeitpunkt festgestellt" r.assessedDeduction rankRefs,
    match r.deduction with
    | some amount => .check "Rangabzug verwendet dieselbe Rechnungseinheit wie der Wert" (amount.currencyUnit == v.gross.currencyUnit)
    | none => missing "Betrag des für diese vorrangige Belastung anzusetzenden Abzugs" rankRefs]
  | .sameOrJunior => .top
  | .unknown => missing "Relativer Vorrang, Gleichrang oder Nachrang ist bestimmt" rankRefs
  | .disputed => contested "Relativer Rang dieser Belastung ist streitig" rankRefs]

def Valuation.seniorSum (v : Valuation) : Nat :=
  v.ranking.foldl (fun total r => if r.rank == .senior then total + (r.deduction.map (·.units)).getD 0 else total) 0

def Valuation.net (v : Valuation) : Nat := v.gross.units - v.seniorSum

def Valuation.review (v : Valuation) (p : Premises) (debt : Outstanding)
    (craft : CraftKey) (relativeTo : String) : Guard := .all [
  p.snapshot v.key.acquisition (timeRefs ++ rankRefs),
  linked (v.key.craft == craft && v.key.relativeTo == relativeTo && !relativeTo.isEmpty)
    "Wertakte betrifft genau den belasteten Gegenstand und den Rangbezug zur maßgeblichen Hypothekenposition" rankRefs,
  .check "Der Wert und die Forderung sind in derselben bezeichneten Rechnungseinheit bestimmt"
    (!v.gross.currencyUnit.isEmpty && v.gross.currencyUnit == debt.amount.currencyUnit),
  .fact "Wert des bezeichneten Gegenstands zur Zeit des Eigentumsübergangs ist rechtlich ermittelt"
    v.valueAssessedAtAcquisition timeRefs,
  supportedCompleteness "Inventar aller in diesem Zeitpunkt vorrangigen Belastungen ist vollständig"
    v.inventoryOfSeniorBurdensComplete rankRefs,
  if distinct (v.ranking.map (·.burden)) then .top else contested "Ranginventar enthält fehlende oder mehrfach geführte Identitäten" rankRefs,
  .all (v.ranking.map (·.qualified v))]

structure GroupMember where
  registrationAtOpening : RegistrationAt
  groupHypothecPosition : String
  value : Valuation
  partOfSameEstate : Evidence := .unknown
  securesThisDebtInSameGroupAtOpeningAndTransfer : Evidence := .unknown
  deriving Repr

structure Group where
  id : String
  key : AmountKey
  members : List GroupMember
  allCollateralPositionsAreListed : Evidence := .unknown
  reading : Reading
  deriving Repr

def Group.selected (g : Group) (craft : CraftKey) : Option GroupMember :=
  g.members.find? (·.registrationAtOpening.key == craft)

def Group.total (g : Group) : Nat :=
  g.members.foldl (fun sum entry => sum + entry.value.net) 0

def Group.review (g : Group) (p : Premises) (debt : Outstanding) : Guard :=
  let selected := p.opening.craft
  .all [p.snapshot g.key groupRefs,
    .check "Gesamtschiffshypothek ist bezeichnet und belastet mehrere verschiedene Objekte" (!g.id.isEmpty && g.members.length ≥ 2),
    supportedCompleteness "Sämtliche von dieser Gesamtschiffshypothek erfassten Positionen sind für den Vergleich erfasst"
      g.allCollateralPositionsAreListed groupRefs,
    if distinct (g.members.map (·.registrationAtOpening.key.craft)) then .top
    else contested "Ein Objekt der Gesamtschiffshypothek wird mehrfach oder ohne Identität gewertet" groupRefs,
    if (g.members.map fun m => (m.registrationAtOpening.key.registerCourt,
        m.registrationAtOpening.key.kind, m.registrationAtOpening.key.entry)).eraseDups.length == g.members.length
    then .top else contested "Mehrere angebliche Objekte benutzen dieselbe Registerposition" groupRefs,
    match g.selected selected with
    | some m => linked (m.groupHypothecPosition == p.opening.link.mortgage)
        "Die Wertakte des vermachten Gegenstands verwendet seine genau zugeordnete Hypothekenposition" groupRefs
    | none => missing "Der vermachte Gegenstand ist in genau der maßgeblichen Gesamtschiffshypothek enthalten" groupRefs,
    .all (g.members.map fun m => .all [
      m.registrationAtOpening.registered p.opening.scope.key.fall groupRefs,
      supportedCompleteness "Dieser vollständig bezeichnete Gegenstand gehört beim Erbfall zu demselben Nachlass"
        m.partOfSameEstate groupRefs,
      .fact "Diese konkrete Registerposition trägt dieselbe Gesamtschiffshypothek für dieselbe Schuld beim Erbfall und bei der Wertbestimmung"
        m.securesThisDebtInSameGroupAtOpeningAndTransfer groupRefs,
      m.value.review p debt m.registrationAtOpening.key m.groupHypothecPosition,
      if m.value.seniorSum ≤ m.value.gross.units then .top
      else missing "Ein negativer ungekürzter Einzelwert erfordert eine weitere Auslegung der Verhältnisrechnung" groupRefs]),
    if 0 < g.total then .top else missing "Die bereinigten Werte lassen eine positive Summe für den Vergleich bilden" groupRefs,
    g.reading.defaultDirection p.opening.scope .groupShare g.id groupRefs]

def Group.cap (g : Group) (craft : CraftKey) (debt : Outstanding) : Option Rat := do
  let selected ← g.selected craft
  if 0 < g.total then
    some (mkRat (Int.ofNat debt.amount.units) 1 * mkRat (Int.ofNat selected.value.net) g.total)
  else none

inductive Collateral where
  | single (key : AmountKey) (checkedNoOtherEstateCraft : Evidence)
  | joint (group : Group)
  | unknown | disputed
  deriving Repr

structure Review where
  premises : Premises
  outstanding : Option Outstanding := none
  securityAtAcquisition : Option SecurityAt := none
  individualValuation : Option Valuation := none
  recovery : ThirdRecovery := .unknown
  recoveryReading : Option Reading := none
  collateral : Collateral := .unknown
  deriving Repr

def Review.debtAtTitle (r : Review) (d : Outstanding) : Guard :=
  let p := r.premises
  .all [p.snapshot d.key dutyRefs,
    .check "Die Rechnungseinheit der gesicherten Forderung ist bezeichnet" !d.amount.currencyUnit.isEmpty,
    .fact "Der beim Eigentumsübergang noch gesicherte Forderungsbetrag ist festgestellt" d.claimInThisAmount dutyRefs,
    match r.securityAtAcquisition with
    | none => missing "Fortbestand dieser Schiffshypothek und konkret gesicherten Forderung beim Eigentumsübergang" dutyRefs
    | some security => .all [
      linked (security.key == p.opening.security.key && security.time == d.key.atTime)
        "Spätere Hypothekenakte betrifft genau dieselbe Position und denselben Eigentumsübergang" dutyRefs,
      security.secures dutyRefs]]

def Review.recoveryQualified (r : Review) (d : Outstanding) : Guard :=
  let p := r.premises
  let s := p.opening.scope
  match r.recovery with
  | .noneAfterReview k when e => .all [p.snapshot k thirdRefs,
    linked (when == s.asOf) "Vollständigkeitsprüfung einer Drittpflicht gehört zu genau dieser Bewertung" thirdRefs,
    supportedCompleteness "Eine einschlägige Berichtigungspflicht gegenüber dem Erblasser ist für diese Schuld ausgeschlossen" e thirdRefs]
  | .obligated f => .all [p.snapshot f.key thirdRefs,
    linked (f.assessedAt == s.asOf && f.heir == p.heir)
      "Dritter, gesicherte Schuld, Erbe und rechtliche Bewertung sind derselben Akte zugeordnet" thirdRefs,
    .check "Die zur Berichtigung verpflichtete dritte Person ist vom Erblasser und Erben verschieden"
      (distinct [f.thirdParty, s.key.testator, p.heir]),
    .fact "Der konkret bezeichnete Dritte war dem Erblasser gegenüber zur Berichtigung dieser Schuld verpflichtet"
      f.obligationTowardTestator thirdRefs,
    match r.recoveryReading with
    | some reading => reading.defaultDirection s .thirdRecovery f.thirdParty thirdRefs
    | none => missing "Auslegung der vermachten Leistung für diese Drittberichtigung" thirdRefs,
    .fact "Berichtigung, die der Erbe vom bezeichneten Dritten erlangen kann, ist rechtlich bestimmt"
      f.collectibleAmountLegallyAssessed thirdRefs,
    match f.collectibleByHeir with
    | some amount => .check "Erlangbarer Betrag betrifft dieselbe Werteinheit und liegt innerhalb der Schuld"
        (amount.currencyUnit == d.amount.currencyUnit && amount.units ≤ d.amount.units)
    | none => missing "Festgestellter Betrag der rechtlich erlangbaren Berichtigung einschließlich eines möglichen Nullbetrags" thirdRefs]
  | .unknown => missing "Etwaige Pflicht eines Dritten zur Berichtigung und ihre tatsächliche Durchsetzbarkeit" thirdRefs
  | .disputed => contested "Drittpflicht oder rechtlich erlangbare Berichtigung ist streitig" thirdRefs

def Review.groupTargetValuation (r : Review) : Option Valuation :=
  let o := r.premises.opening
  match r.collateral with
  | .joint g => do
    let selected ← g.selected o.craft
    if selected.groupHypothecPosition == o.link.mortgage then some selected.value else none
  | _ => none

def Review.valuationGuard (r : Review) (d : Outstanding) (v : Option Valuation) : Guard :=
  match v with
  | some value => value.review r.premises d r.premises.opening.craft r.premises.opening.link.mortgage
  | none => missing "Vollständige Wert- und Rangakte für den vermachten Gegenstand" (timeRefs ++ rankRefs)

def Review.targetValuesCoherent (r : Review) (d : Outstanding) : Guard :=
  match r.groupTargetValuation, r.individualValuation with
  | some g, some i =>
    if (r.valuationGuard d (some g)).established && (r.valuationGuard d (some i)).established &&
        (g.gross.units != i.gross.units || g.seniorSum != i.seniorSum) then
      contested "Gruppenakte und Einzelakte bestätigen verschiedene Werte oder Rangabzüge für dieselbe Sache zum selben Zeitpunkt" rankRefs
    else .top
  | _, _ => .top

def Review.targetValueQualified (r : Review) (d : Outstanding) : Guard :=
  let individual := r.valuationGuard d r.individualValuation
  match r.collateral with
  | .joint _ => .all [r.targetValuesCoherent d, .any [r.valuationGuard d r.groupTargetValuation, individual]]
  | _ => individual

def Review.provedTargetValuation (r : Review) (d : Outstanding) : Option Valuation :=
  if !(r.targetValueQualified d).established then none
  else if (r.valuationGuard d r.groupTargetValuation).established then r.groupTargetValuation
  else r.individualValuation

def Premises.singleCollateral (p : Premises) (k : AmountKey) (complete : Evidence) : Guard := .all [
  p.snapshot k groupRefs,
  supportedCompleteness "Kein weiteres Nachlassobjekt ist mit derselben Schiffshypothek belastet" complete groupRefs]

def Review.valueQualified (r : Review) (d : Outstanding) : Guard :=
  let p := r.premises
  match r.collateral with
  | .single k complete => .all [p.singleCollateral k complete, r.targetValueQualified d]
  | .joint group => .all [group.review p d, r.targetValuesCoherent d]
  | .unknown => missing "Weitere Gegenstände derselben Schiffshypothek und zugehörige Wertakte" groupRefs
  | .disputed => contested "Umfang der für die verhältnismäßige Deckung relevanten Gruppe ist streitig" groupRefs

def Review.amountContext (r : Review) (d : Outstanding) : Guard := .all [
  r.premises.defaultBasis, r.premises.acquired, r.debtAtTitle d, r.recoveryQualified d, r.valueQualified d]

def Review.caps (r : Review) : Option Caps := do
  let d ← r.outstanding
  if !(r.amountContext d).established then none else
    let residual := r.recovery.residual d
    match r.collateral with
    | .single _ _ =>
      let v ← r.individualValuation
      pure ⟨d.amount.units, v.net, residual, none⟩
    | .joint group =>
      let member ← group.selected r.premises.opening.craft
      let limit ← group.cap r.premises.opening.craft d
      pure ⟨d.amount.units, member.value.net, residual, some limit⟩
    | .unknown | .disputed => none

def Review.amount (r : Review) : Option Rat := r.caps.map Caps.amount

theorem Review.caps_have_semantic_witness (r : Review) (caps : Caps) (computed : r.caps = some caps) :
    ∃ debt, r.outstanding = some debt ∧ (r.amountContext debt).Holds true := by
  cases recorded : r.outstanding with
  | none => simp [Review.caps, recorded] at computed
  | some debt =>
    refine ⟨debt, rfl, (Guard.established_iff _ _).mp ?_⟩
    cases checked : (r.amountContext debt).established with
    | false => simp [Review.caps, recorded, checked] at computed
    | true => rfl

def Review.independentlyZero (r : Review) (d : Outstanding) : Guard :=
  let p := r.premises
  .all [p.defaultBasis, p.acquired, r.debtAtTitle d,
    .any [.check "Die gesicherte Forderung hat keinen offenen Betrag" (d.amount.units == 0),
      .all [r.recoveryQualified d,
        .check "Aus dieser Schuld bleibt nach erlangbarer Drittberichtigung kein Betrag offen" (r.recovery.residual d == 0)],
      .all [r.targetValueQualified d,
        match r.provedTargetValuation d with
        | some v => .check "Der rechnerische Deckungswert des vermachten Gegenstands beträgt null" (v.net == 0)
        | none => missing "Geprüfter Deckungswert des vermachten Gegenstands" rankRefs]]]

private def emit (id subject outcome : String) (refs : List String) (g : Guard)
    (time : Option Tick := none) : Branch String :=
  ⟨id, refs, subject, outcome, g, if g.established then time else none⟩

def OwnHypothec.findings (f : OwnHypothec) : List (Branch String) :=
  let title := f.opening.scope.subject ++ " · " ++ f.opening.link.mortgage
  [emit "2168a-testators-hypothec-included" title
      "Die Umstände ergeben, dass gerade diese testatoreigene Schiffshypothek mitvermacht ist."
      ownRefs f.included (some f.opening.scope.key.fall),
    emit "2168a-testators-hypothec-excluded" title
      "Die Umstände ergeben, dass gerade diese testatoreigene Schiffshypothek vom Vermächtnis nicht erfasst ist."
      ownRefs f.excluded (some f.opening.scope.key.fall)]

def Review.findings (r : Review) : List (Branch String) :=
  let p := r.premises
  let key := p.opening.link
  let subject := p.opening.scope.subject ++ " · " ++ p.legatee ++ " · " ++ p.heir ++ " · " ++ key.debt
  let time := (p.amountKey.map (·.atTime))
  let titleCheck := Guard.all [p.defaultBasis, p.acquired]
  let valueCheck := match r.outstanding with
    | some d => .all [titleCheck, r.debtAtTitle d, r.targetValueQualified d]
    | none => missing "Einheit und Betrag der genau bezeichneten gesicherten Schuld" (dutyRefs ++ rankRefs)
  let thirdCheck := match r.recovery, r.outstanding with
    | .obligated _, some d => .all [p.defaultBasis, p.acquired, r.debtAtTitle d, r.recoveryQualified d]
    | .noneAfterReview _ _ _, some d => .deny (r.recoveryQualified d)
    | _, _ => missing "Bestätigte Berichtigungspflicht und rechtlich erlangbarer Betrag" thirdRefs
  let groupCheck := match r.collateral, r.outstanding with
    | .joint _, some d => .all [titleCheck, r.debtAtTitle d, r.valueQualified d]
    | .single k complete, _ => .deny (p.singleCollateral k complete)
    | _, _ => missing "Geltende Gesamtschiffshypothek und vollständige Wertreihe" groupRefs
  let amountRefs := (dutyRefs ++ timeRefs ++ rankRefs ++ thirdRefs ++ groupRefs ++ maxRefs).eraseDups
  let amountGuard := match r.outstanding with
    | some d => r.amountContext d
    | none => .all [p.defaultBasis, p.acquired, missing "Betrag und Zustand der gesicherten Forderung beim Eigentumsübergang" dutyRefs]
  let independentlyZero := match r.outstanding with
    | some debt => r.independentlyZero debt
    | none => missing "Bekannter Nullbetrag aus einer genau zugeordneten, eigenständig belegten Obergrenze" dutyRefs
  let amount := r.amount
  let amountPositive := match amount with
    | some v => .check "Die errechnete Obergrenze ist positiv" (0 < v)
    | none => missing "Positive Obergrenze für die konkrete Zahlung" dutyRefs
  let amountText := match amount, r.outstanding with
    | some v, some d =>
      if 0 < v then s!"{p.legatee} schuldet {p.heir} die rechtzeitige Befriedigung von {key.creditor} bis {v} {d.amount.currencyUnit}."
      else "Die errechnete Obergrenze trägt keine positive Befriedigungspflicht."
    | _, _ => "Die gesetzliche Befriedigungspflicht in diesem Innenverhältnis wird anhand des konkreten Eigentumsübergangs und der Schuld geprüft."
  let rankedNet := if valueCheck.established then
      (r.outstanding.bind r.provedTargetValuation).map Valuation.net else none
  let amountOfThirdRecoveryBound := if thirdCheck.established then r.outstanding else none
  let provedGroup := if groupCheck.established then r.collateral else .unknown
  [emit "2168a-ship-hypothec-maximum-excluded" subject
      "Für die bezeichnete Höchstbetragsschiffshypothek gilt der gesetzliche Pflicht- und Berechnungsweg aus §§ 2166, 2167 BGB nicht."
      maxRefs (.all [p.estateCollateral maxRefs, p.maximum]) (some p.opening.scope.key.fall),
    emit "2168a-actual-title-determines-value-time" subject
      (match if titleCheck.established then time else none with
       | some t => s!"Maßgeblicher Zeitpunkt für die Wertrechnung ist der Eigentumsübergang bei t={t}."
       | none => "Der maßgebliche Eigentumsübergang ist zu ermitteln.")
      timeRefs titleCheck time,
    emit "2168a-value-after-senior-burdens" subject
      (match rankedNet, r.outstanding with
       | some v, some d => s!"Der aus der geprüften Rangakte bereinigte Wert beträgt {v} {d.amount.currencyUnit}."
       | _, _ => "Die Bewertung berücksichtigt die genau zugeordneten vorrangigen Lasten.")
      rankRefs valueCheck time,
    emit "2168a-third-party-recovery-sets-a-limit" subject
      (match amountOfThirdRecoveryBound with
       | some d => s!"Die wegen der erlangbaren Drittleistung verbleibende Obergrenze beträgt {r.recovery.residual d} {d.amount.currencyUnit}."
       | none => "Die erlangbare Drittleistung begrenzt die Pflicht zur Befriedigung.")
      thirdRefs thirdCheck time,
    emit "2168a-shared-hypothec-uses-proportional-limit" subject
      (match provedGroup, r.outstanding with
       | .joint g, some d => match g.cap p.opening.craft d with
         | some cap => s!"Die Verhältnisrechnung begrenzt die Pflicht auf {cap} {d.amount.currencyUnit}. Die Summe der rangbereinigten Werte beträgt {g.total} {d.amount.currencyUnit}."
         | none => "Die individuelle Deckungsquote der vollständigen gemeinsamen Hypothekenposition wird ermittelt."
       | _, _ => "Die Rechtsfolge der Gesamtschiffshypothek wird nach den Verhältniswerten geprüft.")
      groupRefs groupCheck time,
    emit "2168a-legatee-must-satisfy-creditor-within-the-limit" subject amountText amountRefs
      (if independentlyZero.established then .deny independentlyZero else .all [amountGuard, amountPositive]) time,
    emit "2168a-calculated-limit-zero" subject
      "Eine belegte Obergrenze schließt einen positiven Umfang der geprüften Befriedigungspflicht aus."
      amountRefs (.any [independentlyZero, .all [amountGuard, .deny amountPositive]]) time]

end GermanLegalLean.BGB.TestamentaryLegacyShips
