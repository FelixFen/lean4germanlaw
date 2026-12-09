import GermanLegalLean.Statutes.BGB.PerformanceBreach

namespace GermanLegalLean.BGB.SecurityPerformance

open PerformanceBreach (Occurrence)

abbrev cashSource := "bgb.232.1.1.cash-deposit"
abbrev paperSource := "bgb.232.1.1.paper-deposit"
abbrev bookSource := "bgb.232.1.1.pledged-book-claim"
abbrev movableSource := "bgb.232.1.1.pledged-movable"
abbrev shipSource := "bgb.232.1.1.registered-ship-mortgage"
abbrev domesticMortgageSource := "bgb.232.1.1.domestic-land-mortgage"
abbrev pledgeMortgageSource := "bgb.232.1.1.pledged-mortgage-claim"
abbrev pledgeLandChargeSource := "bgb.232.1.1.pledged-land-or-annuity-charge"
abbrev lastResortSource := "bgb.232.2.1.surety-only-if-otherwise-unavailable"
abbrev depositedLienSource := "bgb.233.1.pledge-on-deposited-object"
abbrev repaymentLienSource := "bgb.233.1.pledge-on-return-claim"
abbrev eligiblePaperSource := "bgb.234.1.1.eligible-paper"
abbrev paperSlipsSource := "bgb.234.2.1.deposit-associated-slips"
abbrev paperCapSource := "bgb.234.3.1.paper-market-value-cap"
abbrev exchangeSource := "bgb.235.1.exchange-of-valid-deposit"
abbrev bookCapSource := "bgb.236.1.book-claim-market-value-cap"
abbrev movableCapSource := "bgb.237.1.appraised-movable-value-cap"
abbrev movableRefusalSource := "bgb.237.2.right-to-reject-risky-movable"
abbrev realSuitabilitySource := "bgb.238.1.1.real-charge-regulatory-eligibility"
abbrev securityMortgageBarSource := "bgb.238.2.1.security-mortgage-claim-ineligible"
abbrev suretyCapacitySource := "bgb.239.1.1.surety-capacity-and-domestic-venue"
abbrev suretyWaiverSource := "bgb.239.2.1.waiver-of-prior-action-defense"
abbrev replacementSource := "bgb.240.1.supplement-or-replacement"
abbrev ministrySource := "bgb.240a.1.1.justice-ministry-authorized"
abbrev paperMandateSource := "bgb.240a.1.1.1.securities"
abbrev realMandateSource := "bgb.240a.1.1.1.real-rights"
abbrev investmentMandateSource := "bgb.240a.1.1.2.investment-references"
abbrev realizationSource := "bgb.240a.2.1.required-creditor-realization"

private def premise (source label : String) (value : Evidence) : Guard := .fact label value [source]

private def named (source label name : String) : Guard :=
  if name.isEmpty then premise source (label ++ " ist konkret bezeichnet") .unknown
  else premise source (label ++ " · " ++ name) .yes

private def finding (id : String) (sources : List String) (subject outcome : String) (guard : Guard)
    (time : Option Tick := none) : Branch String := ⟨id, sources, subject, outcome, guard, time⟩

structure Duty where
  id : String
  giver : String
  beneficiary : String
  asOf : Tick
  amountCent : Option Nat := none
  legallyRequired : Evidence := .unknown
  deriving Repr

def Duty.scope (f : Duty) (source : String) : Guard := .all [
  named source "Sicherheitsverlangen" f.id, named source "Sicherungsgeber" f.giver,
  named source "Sicherungsberechtigter" f.beneficiary,
  .check "Sicherungsgeber und Sicherungsberechtigter sind verschiedene Personen" (f.giver != f.beneficiary),
  premise source "Sicherheitsleistung ist für diesen bezeichneten Anspruch rechtlich geschuldet" f.legallyRequired]

inductive InvestmentProvision where
  | usufructCapital1079 | pledgedClaim1288 | priorHeir2119
  deriving BEq, Repr

def InvestmentProvision.description : InvestmentProvision → String
  | .usufructCapital1079 => "§ 1079 BGB"
  | .pledgedClaim1288 => "§ 1288 Absatz 1 BGB"
  | .priorHeir2119 => "§ 2119 BGB"

inductive RegulationSubject where
  | paperCategory | realCollateral | investment (provision : InvestmentProvision)
  | outside | unknown | disputed
  deriving BEq, Repr

structure RegulatoryEvidence where
  instrument : String
  item : String
  subject : RegulationSubject
  atTime : Tick
  inForceAndApplicable : Evidence := .unknown
  criteriaMet : Evidence := .unknown
  deriving Repr

def RegulatoryEvidence.scope (f : RegulatoryEvidence) (subject : RegulationSubject) (item : String)
    (time : Tick) (source : String) : Guard :=
  if item.isEmpty || f.instrument.isEmpty || f.item != item || f.subject != subject || f.atTime != time then
    premise source "Vorgelegte Verordnungsakte ist nicht nach Gegenstand, Regelungsbereich und Zeitpunkt zugeordnet" .unknown
  else
    match f.inForceAndApplicable with
    | .yes => .all [named source "Für diesen Fall einschlägige geltende Rechtsverordnung" f.instrument,
        premise source "Die konkreten Anforderungen der bezeichneten Verordnungsregel sind erfüllt" f.criteriaMet]
    | .no => premise source "Die bezeichnete Verordnung ist hier nicht einschlägig. Eine passende Verordnungsbeurteilung fehlt" .unknown
    | .unknown => premise source "Geltung und Einschlägigkeit der bezeichneten Verordnung sind ungeklärt" .unknown
    | .disputed => premise source "Geltung oder Einschlägigkeit der bezeichneten Verordnung sind streitig" .disputed

private def regulation (f : Option RegulatoryEvidence) (kind : RegulationSubject) (item : String)
    (time : Tick) (source : String) : Guard :=
  match f with
  | some evidence => evidence.scope kind item time source
  | none => premise source "Verordnung, Anwendbarkeit und Einzelfallbewertung sind noch zu erschließen" .unknown

inductive PaperKind where
  | bearer | order (blankEndorsed : Evidence) | outside | unknown | disputed
  deriving Repr

structure Paper where
  id : String
  kind : PaperKind
  marketValueCent : Option Nat := none
  marketValueVerified : Evidence := .unknown
  criteria : Option RegulatoryEvidence := none
  deriving Repr

def Paper.eligibility (f : Paper) (time : Tick) : Guard := .all [
  named eligiblePaperSource "Wertpapier" f.id,
  premise eligiblePaperSource "Inhaberpapier oder Orderpapier mit Blankoindossament" (match f.kind with
    | .bearer => .yes | .order e => e | .outside => .no | .unknown => .unknown | .disputed => .disputed),
  premise eligiblePaperSource "Ein Kurswert ist für dieses Papier nachgewiesen" f.marketValueVerified,
  regulation f.criteria .paperCategory f.id time eligiblePaperSource]

inductive DepositObject where
  | cash (amountCent : Option Nat) (amountVerified : Evidence)
  | papers (paper : Paper) (allRequiredSlipsDeposited : Evidence)
  deriving Repr

inductive DestinationOfTitle where
  | unchanged
  | fiscus (recipient : String) (transfer : Occurrence) (transferred : Evidence)
  | designatedDepositInstitution (institution : String) (transfer : Occurrence) (legallyDesignated transferred : Evidence)
  | outside | unknown | disputed
  deriving Repr

structure Deposit where
  object : String
  placed : Occurrence
  concernsThisSecurity : Evidence := .unknown
  kind : DepositObject
  title : DestinationOfTitle := .unknown
  restitutionClaim : String := ""
  claimBelongsToThisDeposit : Evidence := .unknown
  deriving Repr

def Deposit.identified (f : Deposit) (d : Duty) (source : String) : Guard := .all [
  named source "Hinterlegter Gegenstand" f.object,
  f.placed.observed d.asOf "Hinterlegung ist tatsächlich erfolgt" [source],
  premise source "Hinterlegung ist rechtlich wirksam und gerade dieser Sicherheit zugeordnet" f.concernsThisSecurity]

def Deposit.transferToQualifiedEntity (f : Deposit) (d : Duty) : Guard × Option Tick :=
  let source := repaymentLienSource
  let transferGuard (transfer : Occurrence) := Guard.all [
    transfer.observed d.asOf "Eigentumsübergang am Hinterlegungsgegenstand" [source],
    .check "Eigentumsübergang erfolgt frühestens bei der Hinterlegung" (f.placed.atTime ≤ transfer.atTime)]
  match f.title with
  | .fiscus name transfer moved => (.all [named source "Fiskus" name, transferGuard transfer,
      premise source "Eigentum am hinterlegten Gegenstand ist auf diesen Fiskus übergegangen" moved], some transfer.atTime)
  | .designatedDepositInstitution institution transfer designated moved => (.all [
      named source "Hinterlegungsstelle" institution, transferGuard transfer,
      premise source "Anstalt ist rechtlich als Hinterlegungsstelle bestimmt" designated,
      premise source "Eigentum am hinterlegten Gegenstand ist auf diese Anstalt übergegangen" moved], some transfer.atTime)
  | .unchanged | .outside => (.bottom, none)
  | .unknown => (premise source "Bezeichneter Eigentumsübergang bei dieser Hinterlegung" .unknown, none)
  | .disputed => (premise source "Eigentumsübergang bei dieser Hinterlegung ist streitig" .disputed, none)

inductive BookLedger where
  | federal | state (land : String) | outside | unknown | disputed
  deriving Repr

inductive ShipRegister where
  | germanShip | germanShipConstruction | outside | unknown | disputed
  deriving Repr

inductive RealKind where
  | createLandMortgage
  | pledgeMortgageClaim (securedBySecurityMortgage : Evidence)
  | pledgeLandCharge
  | pledgeAnnuityCharge
  deriving Repr

structure Completion where
  item : String
  act : Occurrence
  assignedToThisSecurity : Evidence := .unknown
  legallyEffective : Evidence := .unknown
  deriving Repr

def Completion.scope (c : Completion) (f : Duty) (source : String) : Guard := .all [
  named source "Sicherungsgegenstand" c.item,
  c.act.observed f.asOf "Bezeichneter Sicherungsakt wurde vorgenommen" [source],
  premise source "Akt und Gegenstand sind genau diesem Sicherungsverhältnis zugeordnet" c.assignedToThisSecurity,
  premise source "Bestellung, Verpfändung oder Stellung wurde nach den sonst anwendbaren Vorschriften bewirkt" c.legallyEffective]

structure BookPledge where
  completion : Completion
  ledger : BookLedger
  creditorMayDemandPaperOnDeletion : Evidence := .unknown
  deliverablePaperValueCent : Option Nat := none
  deliverablePaperValueVerified : Evidence := .unknown
  deriving Repr

structure MovablePledge where
  completion : Completion
  isMovable : Evidence := .unknown
  appraisedValueCent : Option Nat := none
  appraisalVerified : Evidence := .unknown
  perishable : Evidence := .unknown
  specialStorageDifficulty : Evidence := .unknown
  legitimatelyRejected : Evidence := .unknown
  deriving Repr

structure ShipMortgage where
  completion : Completion
  shipOrConstruction : Evidence := .unknown
  register : ShipRegister
  amountCent : Option Nat := none
  amountVerified : Evidence := .unknown
  deriving Repr

structure RealCollateral where
  completion : Completion
  kind : RealKind
  parcel : String
  domesticParcel : Evidence := .unknown
  legalLinkToParcel : Evidence := .unknown
  securedAmountCent : Option Nat := none
  securedAmountVerified : Evidence := .unknown
  criteria : Option RegulatoryEvidence := none
  deriving Repr

structure Surety where
  completion : Completion
  surety : String
  ordinaryMethodsUnavailableForThisExtent : Evidence := .unknown
  adequateAssets : Evidence := .unknown
  generalVenueInGermany : Evidence := .unknown
  declarationIncludesPriorActionWaiver : Evidence := .unknown
  amountCent : Option Nat := none
  amountVerified : Evidence := .unknown
  deriving Repr

inductive Medium where
  | deposit (facts : Deposit)
  | bookPledge (facts : BookPledge)
  | movablePledge (facts : MovablePledge)
  | shipMortgage (facts : ShipMortgage)
  | realCollateral (facts : RealCollateral)
  | surety (facts : Surety)
  deriving Repr

structure Valuation where
  valueCent : Option Nat
  verified : Evidence
  numerator : Nat := 1
  denominator : Nat := 1
  deriving Repr

def Valuation.suffices (v : Valuation) (f : Duty) (source : String) : Guard := .all [
  premise source "Der für diese Sicherungsart maßgebliche Wert ist rechtlich festgestellt" v.verified,
  match v.valueCent, f.amountCent with
  | some value, some required => .check
      s!"Gesicherter Betrag {required} Cent liegt innerhalb des Werts {value} Cent × {v.numerator}/{v.denominator}"
      (0 < required && 0 < v.denominator && required * v.denominator ≤ value * v.numerator)
  | _, _ => premise source "Zu deckender Betrag und anzurechnender Wert sind beziffert" .unknown]

structure MediumAssessment where
  source : String
  subject : String
  accepted : Guard
  valuation : Valuation
  eventAt : Tick

def RealCollateral.source (c : RealCollateral) : String := match c.kind with
  | .createLandMortgage => domesticMortgageSource
  | .pledgeMortgageClaim _ => pledgeMortgageSource
  | .pledgeLandCharge | .pledgeAnnuityCharge => pledgeLandChargeSource

/-- Die Anlagevoraussetzungen für einen vorhandenen dinglich gesicherten Anspruch
    betreffen dessen Eignung als Sicherungsmittel. Die Neuerrichtung einer Hypothek
    bleibt als eigener Weg nach § 232 Absatz 1 sichtbar. -/
def RealCollateral.regulatoryCriteria (c : RealCollateral) : Guard :=
  regulation c.criteria .realCollateral c.completion.item c.completion.act.atTime realSuitabilitySource

def RealCollateral.eligibility (c : RealCollateral) : Guard := match c.kind with
  | .createLandMortgage => .top
  | .pledgeMortgageClaim special => .all [
      .deny (premise securityMortgageBarSource "Für die verpfändete Forderung besteht eine Sicherungshypothek" special),
      c.regulatoryCriteria]
  | .pledgeLandCharge | .pledgeAnnuityCharge => c.regulatoryCriteria

def MovablePledge.rejectionGround (f : MovablePledge) : Guard := .any [
  premise movableRefusalSource "Der Verderb gerade dieser Sache ist zu besorgen" f.perishable,
  premise movableRefusalSource "Aufbewahrung gerade dieser Sache ist mit besonderen Schwierigkeiten verbunden" f.specialStorageDifficulty]

def Surety.capacity (f : Surety) : Guard := .all [
  named suretyCapacitySource "Bürge" f.surety,
  premise suretyCapacitySource "Vermögen des Bürgen ist der zu leistenden Sicherheit angemessen" f.adequateAssets,
  premise suretyCapacitySource "Allgemeiner Gerichtsstand des Bürgen liegt im Inland" f.generalVenueInGermany]

def Surety.waiver (f : Surety) : Guard :=
  premise suretyWaiverSource "Bürgschaftserklärung enthält den Verzicht auf die Einrede der Vorausklage"
    f.declarationIncludesPriorActionWaiver

def Medium.assessment (m : Medium) (d : Duty) : MediumAssessment := match m with
  | .deposit f => match f.kind with
    | .cash value verified => ⟨cashSource, f.object, f.identified d cashSource, ⟨value, verified, 1, 1⟩, f.placed.atTime⟩
    | .papers p slips => ⟨paperSource, f.object, .all [f.identified d paperSource, p.eligibility f.placed.atTime,
        .check "Wertpapierbeurteilung gehört genau zum hinterlegten Papier" (p.id == f.object),
        premise paperSlipsSource "Alle erforderlichen Zins-, Renten-, Gewinnanteil- und Erneuerungsscheine sind mit hinterlegt" slips],
      ⟨p.marketValueCent, p.marketValueVerified, 3, 4⟩, f.placed.atTime⟩
  | .bookPledge f => ⟨bookSource, f.completion.item, .all [f.completion.scope d bookSource,
      match f.ledger with
      | .federal => .top | .state land => named bookSource "Landesschuldbuch des Landes" land
      | .outside => .bottom
      | .unknown => premise bookSource "Eintragung in das Bundes- oder Landesschuldbuch" .unknown
      | .disputed => premise bookSource "Maßgebliches Schuldbuch ist streitig" .disputed,
      premise bookCapSource "Bei Löschung der Forderung kann der Gläubiger diese Wertpapiere verlangen"
        f.creditorMayDemandPaperOnDeletion],
    ⟨f.deliverablePaperValueCent, f.deliverablePaperValueVerified, 3, 4⟩, f.completion.act.atTime⟩
  | .movablePledge f => ⟨movableSource, f.completion.item, .all [f.completion.scope d movableSource,
      premise movableSource "Verpfändete Sache ist beweglich" f.isMovable,
      .deny (premise movableRefusalSource "Die Sache ist aufgrund eines bestehenden Ablehnungsgrundes wirksam zurückgewiesen"
        f.legitimatelyRejected)], ⟨f.appraisedValueCent, f.appraisalVerified, 2, 3⟩, f.completion.act.atTime⟩
  | .shipMortgage f => ⟨shipSource, f.completion.item, .all [f.completion.scope d shipSource,
      premise shipSource "Gegenstand ist ein Schiff oder Schiffsbauwerk" f.shipOrConstruction,
      premise shipSource "Gegenstand ist in einem deutschen Schiffsregister oder Schiffsbauregister eingetragen" (match f.register with
        | .germanShip | .germanShipConstruction => .yes | .outside => .no | .unknown => .unknown | .disputed => .disputed)],
    ⟨f.amountCent, f.amountVerified, 1, 1⟩, f.completion.act.atTime⟩
  | .realCollateral f =>
    let source := f.source
    ⟨source, f.completion.item, .all [f.completion.scope d source, named source "Belastetes Grundstück" f.parcel,
      premise source "Das bezeichnete Grundstück liegt im Inland" f.domesticParcel,
      premise source "Das dingliche Recht oder die Forderung ist genau diesem Grundstück zugeordnet" f.legalLinkToParcel,
      f.eligibility], ⟨f.securedAmountCent, f.securedAmountVerified, 1, 1⟩, f.completion.act.atTime⟩
  | .surety f => ⟨lastResortSource, f.surety, .all [f.completion.scope d lastResortSource, f.capacity,
      .check "Bürge ist vom Hauptschuldner und vom Sicherungsberechtigten verschieden" (f.surety != d.giver && f.surety != d.beneficiary),
      premise lastResortSource "Für diesen Sicherungsumfang kann keine Art des § 232 Absatz 1 geleistet werden"
        f.ordinaryMethodsUnavailableForThisExtent,
      f.waiver], ⟨f.amountCent, f.amountVerified, 1, 1⟩, f.completion.act.atTime⟩

def securityRules (d : Duty) (m : Medium) : List (Branch String) :=
  let a := m.assessment d
  let source := a.source
  let scope := d.scope source
  let valuationSource := match m with
    | .deposit f => match f.kind with | .cash .. => cashSource | .papers .. => paperCapSource
    | .bookPledge _ => bookCapSource
    | .movablePledge _ => movableCapSource
    | _ => source
  let accepted := Guard.all [scope, a.accepted]
  [finding "method-accepted-for-security" [source] a.subject
      "Der bezeichnete Sicherungsakt erfüllt die sachlichen Voraussetzungen dieser Sicherungsart. Die Deckungshöhe wird gesondert beurteilt."
      accepted (some a.eventAt),
   finding "amount-of-security-covered" [source, valuationSource] a.subject
      "Die bezeichnete Sicherheitsleistung deckt den geprüften Betrag innerhalb des gesetzlichen Umfangs."
      (.all [accepted, a.valuation.suffices d valuationSource]) (some a.eventAt)] ++
  match m with
  | .deposit f => match f.kind with
    | .cash .. => []
    | .papers p slips => [
      finding "paper-qualifies-for-security" [eligiblePaperSource, paperMandateSource] p.id
        "Das bezeichnete Papier ist für die Sicherheitsleistung geeignet."
        (.all [scope, .check "Eignung wird im angegebenen Bewertungszeitraum geprüft" (f.placed.atTime ≤ d.asOf),
          p.eligibility f.placed.atTime]) (some a.eventAt),
      finding "related-slips-accompany-paper" [paperSlipsSource] p.id
        "Alle erforderlichen zugehörigen Scheine sind mit dem Papier hinterlegt."
        (.all [scope, f.identified d paperSource,
          .check "Scheinbeleg gehört zu genau dem hinterlegten Papier" (p.id == f.object),
          premise paperSlipsSource "Alle rechtlich mit zu hinterlegenden Scheine sind erfasst" slips]) (some a.eventAt)]
  | .movablePledge f => [
      finding "risky-movable-may-be-rejected" [movableRefusalSource] f.completion.item
        "Die konkret bezeichnete Sache kann wegen Verderbsgefahr oder besonderer Aufbewahrungsschwierigkeiten zurückgewiesen werden."
        (.all [scope, premise movableSource "Bezeichneter Gegenstand ist beweglich" f.isMovable,
          named movableRefusalSource "Sache" f.completion.item, f.rejectionGround])]
  | .realCollateral f =>
    let regulatoryFinding := finding "pledged-land-right-meets-regulatory-conditions" [realSuitabilitySource] a.subject
      "Das bezeichnete Recht erfüllt die für seine Eignung erforderlichen Verordnungsbedingungen. Weitere Voraussetzungen bleiben gesondert."
      (.all [scope, .check "Eignung wird im angegebenen Bewertungszeitraum geprüft" (a.eventAt ≤ d.asOf),
        f.regulatoryCriteria]) (some a.eventAt)
    match f.kind with
    | .pledgeMortgageClaim special => [regulatoryFinding,
      finding "security-mortgage-claim-is-ineligible" [securityMortgageBarSource] a.subject
        "Diese Forderung, für die eine Sicherungshypothek besteht, ist zur Sicherheitsleistung ausgeschlossen."
        (.all [scope, named securityMortgageBarSource "Forderung" f.completion.item,
          premise securityMortgageBarSource "Für diese Forderung besteht eine Sicherungshypothek" special])]
    | .pledgeLandCharge | .pledgeAnnuityCharge => [regulatoryFinding]
    | .createLandMortgage => []
  | .surety f => [
    finding "surety-has-adequate-assets-and-domestic-venue" [suretyCapacitySource] f.surety
      "Der bezeichnete Bürge ist nach Vermögen und allgemeinem Gerichtsstand tauglich."
      (.all [scope, f.capacity]),
    finding "surety-declaration-waives-prior-action-defense" [suretyWaiverSource] f.surety
      "Die bezeichnete Bürgschaftserklärung enthält den erforderlichen Verzicht auf die Einrede der Vorausklage."
      (.all [scope, f.completion.scope d lastResortSource, f.waiver]) (some a.eventAt)]
  | _ => []

def depositEffects (d : Duty) (f : Deposit) : List (Branch String) :=
  let source := depositedLienSource
  let (transfer, atTime) := f.transferToQualifiedEntity d
  let asset := Guard.all [d.scope source, f.identified d source,
    match f.kind with
    | .cash .. => .top
    | .papers p _ => .check "Pfandwirkung betrifft genau die unverändert bezeichneten Wertpapiere" (p.id == f.object)]
  [finding "pledge-on-deposited-object-arises" [depositedLienSource] f.object
      "Mit der wirksamen Hinterlegung erwirbt der Berechtigte das gesetzliche Pfandrecht am bezeichneten Hinterlegungsgegenstand."
      asset (some f.placed.atTime),
   finding "pledge-on-return-claim-arises-on-title-transfer" [repaymentLienSource] f.restitutionClaim
      "Beim bezeichneten Eigentumsübergang besteht die gesetzliche Pfandwirkung an der Rückerstattungsforderung."
      (.all [asset, transfer,
        named repaymentLienSource "Rückerstattungsforderung" f.restitutionClaim,
        premise repaymentLienSource "Rückerstattungsforderung gehört zu genau diesem Hinterlegungsgegenstand"
          f.claimBelongsToThisDeposit]) atTime]

inductive SubstituteDeposit where
  | cash | paper (facts : Paper) | other | unknown | disputed
  deriving Repr

structure Exchange where
  duty : Duty
  existing : Deposit
  proposed : SubstituteDeposit
  requested : Occurrence
  existingDepositStillSecurity : Evidence := .unknown
  deriving Repr

def exchangeRules (f : Exchange) : List (Branch String) :=
  let source := exchangeSource
  let previous := f.existing
  let actual := f.requested.atTime
  let valid := (Medium.deposit previous).assessment f.duty
  let scope := Guard.all [f.duty.scope source, valid.accepted,
    f.requested.observed f.duty.asOf "Bezeichnetes Umtauschverlangen" [source],
    .check "Umtausch wird frühestens bei der Hinterlegung verlangt" (previous.placed.atTime ≤ actual),
    premise source "Gerade diese Hinterlegung besteht beim Verlangen noch als bewirkte Sicherheit"
      f.existingDepositStillSecurity]
  match previous.kind, f.proposed with
  | .cash .., .paper p => [finding "cash-can-be-exchanged-for-qualified-paper" [source, eligiblePaperSource] previous.object
      "§ 235 gestattet den Wechsel von hinterlegtem Geld zu dieser geeigneten Papierart. Deckung und Vollzug der Ersatzleistung sind gesondert zu prüfen."
      (.all [scope, p.eligibility actual]) (some actual)]
  | .papers _ _, .paper p => [finding "paper-can-be-exchanged-for-other-qualified-paper" [source, eligiblePaperSource] previous.object
      "§ 235 gestattet den Wechsel von hinterlegten Papieren zu diesen anderen geeigneten Papieren. Deckung und Vollzug der Ersatzleistung sind gesondert zu prüfen."
      (.all [scope, .check "Das Ersatzpapier ist vom bereits hinterlegten Papier verschieden" (p.id != previous.object),
        p.eligibility actual]) (some actual)]
  | .papers _ _, .cash => [finding "paper-can-be-exchanged-for-cash" [source] previous.object
      "§ 235 gestattet den Wechsel von hinterlegten Wertpapieren zu Geld. Deckung und Vollzug der Ersatzleistung sind gesondert zu prüfen."
      scope (some actual)]
  | _, option => [finding "exchange-permitted-for-proposed-replacement" [source] previous.object
      "Eine Berechtigung zum konkret vorgeschlagenen Umtausch ist zu prüfen."
      (.all [scope, match option with
        | .unknown => premise source "Art der Ersatzhinterlegung ist unbekannt" .unknown
        | .disputed => premise source "Art der Ersatzhinterlegung ist streitig" .disputed
        | _ => .bottom]) (some actual)]

structure Deficiency where
  duty : Duty
  existing : Medium
  deterioration : Occurrence
  originalRequiredCent : Option Nat := none
  securityRemainsIdentified : Evidence := .unknown
  hasBecomeInsufficient : Evidence := .unknown
  attributableToBeneficiaryFault : Evidence := .unknown
  deriving Repr

def deficiencyRule (f : Deficiency) : Branch String :=
  let source := replacementSource
  let p := f.existing.assessment f.duty
  let originalDuty := { f.duty with amountCent := f.originalRequiredCent }
  finding "security-must-be-supplemented-or-replaced" [source] p.subject
    "Die unzureichend gewordene Sicherheit ist zu ergänzen oder anderweitig zu leisten."
    (.all [f.duty.scope source, p.accepted, p.valuation.suffices originalDuty p.source,
      f.deterioration.observed f.duty.asOf "Unzureichendwerden dieser Sicherheit" [source],
      .check "Unzureichendwerden folgt auf Bewirkung der bezeichneten Sicherheit" (p.eventAt < f.deterioration.atTime),
      premise source "Unterdeckung betrifft die damals geleistete Sicherheit für genau diesen Anspruch" f.securityRemainsIdentified,
      premise source "Die damals ausreichende Sicherheit ist im geprüften Umfang unzureichend geworden" f.hasBecomeInsufficient,
      .deny (premise source "Berechtigter hat das Unzureichendwerden verschuldet" f.attributableToBeneficiaryFault)])
    (some f.deterioration.atTime)

structure RegulatoryProposal where
  id : String
  subject : RegulationSubject
  justiceMinistry : Evidence := .unknown
  realizationOnNonpaymentPreserved : Evidence := .unknown
  deriving Repr

def regulatoryRules (f : RegulatoryProposal) : List (Branch String) :=
  let identity := named ministrySource "Verordnungsfrage" f.id
  let securityKind (kind : RegulationSubject) (source : String) := match f.subject with
    | .unknown => premise source "Sicherungsmittel als Regelungsgegenstand festgestellt" .unknown
    | .disputed => premise source "Regelungsgegenstand ist streitig" .disputed
    | actual => .check "Bezeichneter Regelungsgegenstand gehört zu dieser gesetzlichen Sicherungsart" (actual == kind)
  let papers := securityKind .paperCategory paperMandateSource
  let real := securityKind .realCollateral realMandateSource
  let securityScope := Guard.any [papers, real]
  let investmentScope := match f.subject with
    | .investment provision => named investmentMandateSource "Gesetzlicher Anlagenbezug" provision.description
    | .unknown => premise investmentMandateSource "Gesetzlicher Anlagenbezug ist bestimmt" .unknown
    | .disputed => premise investmentMandateSource "Gesetzlicher Anlagenbezug ist streitig" .disputed
    | _ => .bottom
  let ministry := premise ministrySource "Vorhaben wird vom ermächtigten Bundesministerium der Justiz wahrgenommen" f.justiceMinistry
  [finding "ministry-may-regulate-without-bundesrat-assent" [ministrySource]
    f.id "Das Bundesministerium der Justiz ist für diesen gesetzlich bezeichneten Verordnungsgegenstand ohne Zustimmung des Bundesrates ermächtigt."
    (.all [identity, ministry, .any [securityScope, investmentScope]]),
   finding "ministry-may-define-eligible-securities" [paperMandateSource] f.id
    "Die Ermächtigung erfasst die Bestimmung geeigneter Gattungen der Inhaber- und Orderpapiere."
    (.all [identity, ministry, papers]),
   finding "ministry-may-define-eligible-real-collateral" [realMandateSource] f.id
    "Die Ermächtigung erfasst Voraussetzungen für die Eignung von Hypothekenforderungen, Grundschulden und Rentenschulden."
    (.all [identity, ministry, real]),
   finding "ministry-may-define-qualified-investment-criteria" [investmentMandateSource] f.id
    "Die Ermächtigung erfasst Anlagevoraussetzungen für den bezeichneten gesetzlichen Anlagenfall."
    (.all [identity, ministry, investmentScope]),
   finding "security-regulation-must-preserve-creditor-realization" [realizationSource] f.id
    "Bei einer Festlegung zu Sicherungsmitteln muss die Verwertung die Befriedigung des Gläubigers bei Unvermögen oder sonstiger fehlender Leistungsbereitschaft gewährleisten."
    (.all [identity, ministry, securityScope]),
   finding "proposed-security-criteria-meet-realization-safeguard" [realizationSource] f.id
    "Die einschlägige Verwertbarkeit wurde für diese vorgeschlagenen Sicherungsregeln rechtlich bestätigt."
    (.all [identity, ministry, securityScope,
      premise realizationSource "Verwertung deckt die geschützte Schuld auch bei Unvermögen oder anderer fehlender Leistungsbereitschaft"
        f.realizationOnNonpaymentPreserved])]

namespace Examples

private def dated (label : String) (time : Tick) : Occurrence := ⟨label, time, .yes⟩

private def duty : Duty := ⟨"Sicherheit für Anspruch K", "Lea", "Murat", 35, some 7500, .yes⟩

private def completion (item : String) : Completion := ⟨item, dated "Bezeichneter Sicherungsakt" 12, .yes, .yes⟩

private def syntheticRegulation (subject : RegulationSubject) (item : String) (time : Tick) : RegulatoryEvidence :=
  ⟨"Synthetische Verordnungsprämisse nur für diese Fallakte", item, subject, time, .yes, .yes⟩

private def paper : Paper := {
  id := "Wertpapier P", kind := .order .yes, marketValueCent := some 10000, marketValueVerified := .yes,
  criteria := some (syntheticRegulation .paperCategory "Wertpapier P" 12) }

private def cash : Deposit := {
  object := "Bargeldbetrag G", placed := dated "Geld wirksam hinterlegt" 12, concernsThisSecurity := .yes,
  kind := .cash (some 10000) .yes, title := .unchanged }

private def heldPapers : Deposit := { cash with object := paper.id, kind := .papers paper .yes }

private def movedToFiscus : Deposit := { cash with
  title := .fiscus "Fiskus F" (dated "Eigentum geht an Fiskus über" 18) .yes
  restitutionClaim := "Rückerstattungsanspruch G"
  claimBelongsToThisDeposit := .yes }

private def movedToOffice : Deposit := { movedToFiscus with
  title := .designatedDepositInstitution "Öffentliche Hinterlegungsanstalt A" (dated "Eigentum geht an Anstalt über" 17) .yes .yes }

private def book : BookPledge := ⟨completion "Bundesschuldbuchforderung B", .federal, .yes, some 10000, .yes⟩

private def movable : MovablePledge := ⟨completion "Getriebe M", .yes, some 12000, .yes, .no, .no, .no⟩

private def ship : ShipMortgage := ⟨completion "Schiffsbauwerk S", .yes, .germanShipConstruction, some 8200, .yes⟩

private def landMortgage : RealCollateral :=
  ⟨completion "Hypothekenbestellung H", .createLandMortgage, "Grundstück X", .yes, .yes, some 10000, .yes, none⟩

private def mortgageClaim : RealCollateral := {
  landMortgage with
  completion := completion "Hypothekenforderung F"
  kind := .pledgeMortgageClaim .no
  criteria := some (syntheticRegulation .realCollateral "Hypothekenforderung F" 12) }

private def landCharge : RealCollateral := { mortgageClaim with
  completion := completion "Grundschuld U"
  kind := .pledgeLandCharge
  criteria := some (syntheticRegulation .realCollateral "Grundschuld U" 12) }

private def annuityCharge : RealCollateral := { landCharge with
  completion := completion "Rentenschuld R"
  kind := .pledgeAnnuityCharge
  criteria := some (syntheticRegulation .realCollateral "Rentenschuld R" 12) }

private def surety : Surety := ⟨completion "Wirksame Bürgschaft C", "Noah", .yes, .yes, .yes, .yes, some 10000, .yes⟩

private def replacementPaper : Paper := { paper with
  id := "Anderes Wertpapier P2"
  criteria := some (syntheticRegulation .paperCategory "Anderes Wertpapier P2" 22) }

private def exchange : Exchange := ⟨duty, heldPapers, .cash, dated "Umtausch wird verlangt" 22, .yes⟩

private def deficiency : Deficiency := ⟨{ duty with amountCent := some 12000 }, .deposit cash,
  dated "Verschlechterung der Sicherheitsdeckung" 25, some 7500, .yes, .yes, .no⟩

private def proposal : RegulatoryProposal := ⟨"Geprüfter Regelungsentwurf", .paperCategory, .yes, .yes⟩

private def status (branches : List (Branch String)) (key : String) : Option Evidence :=
  (branches.find? fun b => b.id == key).map fun b =>
    if b.supported then .yes else if b.guard.established false then .no else .unknown

private def sufficient := "amount-of-security-covered"
private def admitted := "method-accepted-for-security"

set_option maxRecDepth 8192

theorem differentMeansUseExactLegalValuations :
    status (securityRules duty (.deposit cash)) sufficient = some .yes ∧
    status (securityRules duty (.deposit heldPapers)) sufficient = some .yes ∧
    status (securityRules { duty with amountCent := some 7501 } (.deposit heldPapers)) sufficient = some .no ∧
    status (securityRules duty (.bookPledge book)) sufficient = some .yes ∧
    status (securityRules { duty with amountCent := some 7501 } (.bookPledge book)) sufficient = some .no ∧
    status (securityRules { duty with amountCent := some 8000 } (.movablePledge movable)) sufficient = some .yes ∧
    status (securityRules { duty with amountCent := some 8001 } (.movablePledge movable)) sufficient = some .no := by decide

theorem securitiesNeedQualifiedPapersAndAttachedSlips :
    status (securityRules duty (.deposit { heldPapers with kind := .papers { paper with criteria := none } .yes }))
      sufficient = some .unknown ∧
    status (securityRules duty (.deposit { heldPapers with kind := .papers { paper with kind := .order .no } .yes }))
      admitted = some .no ∧
    status (securityRules duty (.deposit { heldPapers with kind := .papers paper .no })) admitted = some .no ∧
    status (securityRules duty (.deposit { heldPapers with kind := .papers { paper with
      criteria := some (syntheticRegulation .paperCategory paper.id 13) } .yes }))
      "paper-qualifies-for-security" = some .unknown ∧
    status (securityRules duty (.deposit { heldPapers with kind := .papers { paper with
      criteria := some { syntheticRegulation .paperCategory paper.id 12 with inForceAndApplicable := .no } } .yes }))
      "paper-qualifies-for-security" = some .unknown ∧
    status (securityRules duty (.deposit { heldPapers with kind := .papers { paper with
      criteria := some { syntheticRegulation .paperCategory paper.id 12 with criteriaMet := .no } } .yes }))
      "paper-qualifies-for-security" = some .no := by decide

theorem registersAndQualifiedLandRightsAreSeparate :
    status (securityRules duty (.bookPledge { book with ledger := .outside })) admitted = some .no ∧
    status (securityRules duty (.shipMortgage ship)) sufficient = some .yes ∧
    status (securityRules duty (.shipMortgage { ship with register := .outside })) admitted = some .no ∧
    status (securityRules duty (.realCollateral landMortgage)) sufficient = some .yes ∧
    status (securityRules duty (.realCollateral { landMortgage with domesticParcel := .no })) admitted = some .no ∧
    status (securityRules duty (.realCollateral mortgageClaim)) sufficient = some .yes ∧
    status (securityRules duty (.realCollateral { mortgageClaim with kind := .pledgeMortgageClaim .yes })) admitted = some .no ∧
    status (securityRules duty (.realCollateral { landCharge with criteria := none })) admitted = some .unknown ∧
    status (securityRules duty (.realCollateral annuityCharge)) sufficient = some .yes := by decide

theorem rejectionAndLastResortAreIndependentOfAppraisal :
    status (securityRules duty (.movablePledge { movable with perishable := .yes }))
      "risky-movable-may-be-rejected" = some .yes ∧
    status (securityRules duty (.movablePledge { movable with perishable := .yes })) admitted = some .yes ∧
    status (securityRules duty (.movablePledge { movable with perishable := .yes, legitimatelyRejected := .yes })) admitted = some .no ∧
    status (securityRules duty (.surety surety)) sufficient = some .yes ∧
    status (securityRules duty (.surety { surety with ordinaryMethodsUnavailableForThisExtent := .no })) admitted = some .no ∧
    status (securityRules duty (.surety { surety with ordinaryMethodsUnavailableForThisExtent := .unknown })) admitted = some .unknown ∧
    status (securityRules duty (.surety { surety with generalVenueInGermany := .no })) admitted = some .no ∧
    status (securityRules duty (.surety { surety with declarationIncludesPriorActionWaiver := .no })) admitted = some .no := by decide

theorem depositedAssetAndRepaymentClaimHaveSeparateTriggers :
    ((depositEffects duty movedToFiscus).find? fun r => r.id == "pledge-on-deposited-object-arises" && r.supported).bind (·.eventAt) = some 12 ∧
    ((depositEffects duty movedToFiscus).find? fun r => r.id == "pledge-on-return-claim-arises-on-title-transfer" && r.supported).bind (·.eventAt) = some 18 ∧
    status (depositEffects { duty with asOf := 17 } movedToFiscus) "pledge-on-deposited-object-arises" = some .yes ∧
    status (depositEffects { duty with asOf := 17 } movedToFiscus) "pledge-on-return-claim-arises-on-title-transfer" = some .no ∧
    status (depositEffects duty movedToOffice) "pledge-on-return-claim-arises-on-title-transfer" = some .yes ∧
    status (depositEffects duty { movedToOffice with claimBelongsToThisDeposit := .no })
      "pledge-on-return-claim-arises-on-title-transfer" = some .no := by decide

theorem exchangesDependOnPreviouslyDepositedAndProposedObjects :
    status (exchangeRules exchange) "paper-can-be-exchanged-for-cash" = some .yes ∧
    status (exchangeRules { exchange with proposed := .paper replacementPaper })
      "paper-can-be-exchanged-for-other-qualified-paper" = some .yes ∧
    status (exchangeRules { exchange with proposed := .paper { replacementPaper with id := paper.id } })
      "paper-can-be-exchanged-for-other-qualified-paper" = some .no ∧
    status (exchangeRules { exchange with existing := cash, proposed := .paper replacementPaper })
      "cash-can-be-exchanged-for-qualified-paper" = some .yes ∧
    status (exchangeRules { exchange with existing := cash, proposed := .paper { replacementPaper with criteria := none } })
      "cash-can-be-exchanged-for-qualified-paper" = some .unknown := by decide

theorem laterInsufficiencyDoesNotRecalculateOriginalDuty :
    (deficiencyRule deficiency).supported = true ∧
    (deficiencyRule { deficiency with attributableToBeneficiaryFault := .yes }).guard.established false = true ∧
    (deficiencyRule { deficiency with attributableToBeneficiaryFault := .unknown }).supported = false ∧
    (deficiencyRule { deficiency with attributableToBeneficiaryFault := .unknown }).guard.established false = false ∧
    (deficiencyRule { deficiency with originalRequiredCent := some 12000 }).guard.established false = true ∧
    (deficiencyRule { deficiency with deterioration := dated "Andere Zeit" 11 }).guard.established false = true := by decide

theorem delegationAndRealizationSafeguardHaveDifferentScopes :
    status (regulatoryRules proposal) "ministry-may-regulate-without-bundesrat-assent" = some .yes ∧
    status (regulatoryRules proposal) "ministry-may-define-eligible-securities" = some .yes ∧
    status (regulatoryRules proposal) "ministry-may-define-eligible-real-collateral" = some .no ∧
    status (regulatoryRules { proposal with subject := .realCollateral })
      "ministry-may-define-eligible-real-collateral" = some .yes ∧
    status (regulatoryRules proposal) "security-regulation-must-preserve-creditor-realization" = some .yes ∧
    status (regulatoryRules { proposal with realizationOnNonpaymentPreserved := .no })
      "proposed-security-criteria-meet-realization-safeguard" = some .no ∧
    status (regulatoryRules { proposal with subject := .investment .pledgedClaim1288 })
      "ministry-may-define-qualified-investment-criteria" = some .yes ∧
    status (regulatoryRules { proposal with subject := .investment .priorHeir2119 })
      "security-regulation-must-preserve-creditor-realization" = some .no := by decide

private def sample (id description : String) (branches : List (Branch String)) : PackageCase :=
  ⟨id, description, branches, some 35, [], []⟩

def cases : List PackageCase := [
  sample "ss-cash" "10.000 Cent sind für eine Pflicht über 7.500 Cent wirksam hinterlegt." (securityRules duty (.deposit cash) ++ depositEffects duty cash),
  sample "ss-fiscus" "Bargeld ist ab t=12 hinterlegt. Bei t=18 geht das Eigentum auf den Fiskus über." (depositEffects duty movedToFiscus),
  sample "ss-deposit-office" "Bei t=17 erwirbt die rechtlich als Hinterlegungsstelle bezeichnete Anstalt das Eigentum." (depositEffects duty movedToOffice),
  sample "ss-return-claim-other" "Der vorgelegte Rückerstattungsanspruch betrifft nicht dieses hinterlegte Geld."
    (depositEffects duty { movedToOffice with claimBelongsToThisDeposit := .no }),
  sample "ss-paper" "Orderpapier mit Blankoindossament, passenden Scheinen und synthetisch belegter Verordnungseignung."
    (securityRules duty (.deposit heldPapers)),
  sample "ss-paper-short" "Bei 10.000 Cent Kurswert liegt die Sicherheit um einen Cent über der zulässigen Deckung."
    (securityRules { duty with amountCent := some 7501 } (.deposit heldPapers)),
  sample "ss-paper-no-regulation-assessment" "Für das Orderpapier fehlt die rechtlich zugeordnete Verordnungsbeurteilung."
    (securityRules duty (.deposit { heldPapers with kind := .papers { paper with criteria := none } .yes })),
  sample "ss-paper-other-regulatory-record" "Die eingereichte Verordnungsbeurteilung bezieht sich auf ein anderes Wertpapier. Die Beurteilung dieses Papiers bleibt offen."
    (securityRules duty (.deposit { heldPapers with kind := .papers { paper with
      criteria := some (syntheticRegulation .paperCategory "Anderes Papier" 12) } .yes })),
  sample "ss-paper-regulatory-criteria-negative" "Die für dieses Papier geltende Verordnung ist synthetisch vorgegeben. Das Papier gehört nach dem Fallbefund nicht zu den bezeichneten Gattungen."
    (securityRules duty (.deposit { heldPapers with kind := .papers { paper with
      criteria := some { syntheticRegulation .paperCategory paper.id 12 with criteriaMet := .no } } .yes })),
  sample "ss-paper-slips-absent" "Ein erforderlicher zugehöriger Schein ist nicht mit hinterlegt."
    (securityRules duty (.deposit { heldPapers with kind := .papers paper .no })),
  sample "ss-paper-no-blank-endorsement" "Das Orderpapier trägt nachweislich kein Blankoindossament."
    (securityRules duty (.deposit { heldPapers with kind := .papers { paper with kind := .order .no } .yes })),
  sample "ss-book" "Aus der Löschung der Bundesbuchforderung wäre das bezeichnete Papier mit Kurswert 10.000 Cent herauszugeben."
    (securityRules duty (.bookPledge book)),
  sample "ss-book-open-price" "Die mögliche Aushändigung ist rechtlich festgestellt, die Höhe des maßgeblichen Kurswerts fehlt."
    (securityRules duty (.bookPledge { book with deliverablePaperValueCent := none })),
  sample "ss-movable" "Eine bewegliche Sache mit 12.000 Cent Schätzwert deckt 8.000 Cent."
    (securityRules { duty with amountCent := some 8000 } (.movablePledge movable)),
  sample "ss-movable-risk" "Die Sache ist verderblich. Eine wirksame Zurückweisung ist für diesen Fall ausdrücklich ausgeschlossen."
    (securityRules duty (.movablePledge { movable with perishable := .yes })),
  sample "ss-movable-rejected" "Die Aufbewahrung ist besonders schwierig. Der Empfänger hat die Sache deshalb rechtlich wirksam zurückgewiesen."
    (securityRules duty (.movablePledge { movable with specialStorageDifficulty := .yes, legitimatelyRejected := .yes })),
  sample "ss-ship" "Das Schiffsbauwerk ist im deutschen Schiffsbauregister eingetragen."
    (securityRules duty (.shipMortgage ship)),
  sample "ss-ship-foreign" "Das Schiffsbauwerk ist in keinem deutschen Schiffsregister oder Schiffsbauregister eingetragen."
    (securityRules duty (.shipMortgage { ship with register := .outside })),
  sample "ss-land-mortgage" "Die neue Hypothek am bezeichneten inländischen Grundstück wurde wirksam bestellt."
    (securityRules duty (.realCollateral landMortgage)),
  sample "ss-pledged-mortgage-claim" "Eine bestehende Hypothekenforderung mit synthetisch bestätigter Eignung wird wirksam verpfändet."
    (securityRules duty (.realCollateral mortgageClaim)),
  sample "ss-security-mortgage" "Für die zur Verpfändung angebotene Forderung besteht eine Sicherungshypothek."
    (securityRules duty (.realCollateral { mortgageClaim with kind := .pledgeMortgageClaim .yes })),
  sample "ss-land-charge" "Die verpfändete Grundschuld wurde nach der synthetisch angegebenen Verordnung als geeignet eingestuft."
    (securityRules duty (.realCollateral landCharge)),
  sample "ss-annuity-charge" "Die verpfändete Rentenschuld ist der im Fall als einschlägig angenommenen Verordnungsregel zugeordnet."
    (securityRules duty (.realCollateral annuityCharge)),
  sample "ss-annuity-charge-open" "Für die verpfändete Rentenschuld liegt die dafür erforderliche Verordnungsbeurteilung nicht vor."
    (securityRules duty (.realCollateral { annuityCharge with criteria := none })),
  sample "ss-surety" "Keine Sicherungsart aus § 232 Abs. 1 ist für diesen Umfang verfügbar. Vermögen, Gerichtsstand und Erklärungsinhalt des Bürgen sind belegt."
    (securityRules duty (.surety surety)),
  sample "ss-surety-priority-open" "Ob eine vorrangige Sicherungsart zur Verfügung steht, ist ungeklärt."
    (securityRules duty (.surety { surety with ordinaryMethodsUnavailableForThisExtent := .unknown })),
  sample "ss-surety-without-waiver" "Die Bürgschaft enthält keinen Verzicht auf die Einrede der Vorausklage."
    (securityRules duty (.surety { surety with declarationIncludesPriorActionWaiver := .no })),
  sample "ss-exchange-cash-paper" "Das hinterlegte Geld soll gegen ein als geeignet beurteiltes Wertpapier getauscht werden."
    (exchangeRules { exchange with existing := cash, proposed := .paper replacementPaper }),
  sample "ss-exchange-paper-paper" "Das hinterlegte Papier soll gegen ein anderes geeignetes Papier getauscht werden."
    (exchangeRules { exchange with proposed := .paper replacementPaper }),
  sample "ss-exchange-paper-cash" "Das hinterlegte Wertpapier soll gegen Geld getauscht werden." (exchangeRules exchange),
  sample "ss-exchange-unproven-paper" "Beim Ersatzpapier fehlt die einschlägige Verordnungsbeurteilung."
    (exchangeRules { exchange with proposed := .paper { replacementPaper with criteria := none } }),
  sample "ss-supplement" "Eine ursprünglich ausreichende Sicherheit ist ohne Verschulden des Berechtigten unzureichend geworden."
    [deficiencyRule deficiency],
  sample "ss-supplement-fault" "Das Unzureichendwerden wurde vom Sicherungsberechtigten verschuldet."
    [deficiencyRule { deficiency with attributableToBeneficiaryFault := .yes }],
  sample "ss-regulate-paper" "Synthetischer Regelungsentwurf zu geeigneten Wertpapiergattungen mit rechtlich bestätigter Verwertbarkeit."
    (regulatoryRules proposal),
  sample "ss-regulate-unsecured" "Beim synthetischen Regelungsentwurf kann der Gläubiger aus der vorgesehenen Verwertung nicht befriedigt werden."
    (regulatoryRules { proposal with subject := .realCollateral, realizationOnNonpaymentPreserved := .no }),
  sample "ss-regulate-1079" "Die Regelungsfrage betrifft die Anlegung des eingezogenen Kapitals nach § 1079."
    (regulatoryRules { proposal with subject := .investment .usufructCapital1079 }),
  sample "ss-regulate-1288" "Die Regelungsfrage betrifft die Anlage des eingezogenen Geldes nach § 1288 Abs. 1."
    (regulatoryRules { proposal with subject := .investment .pledgedClaim1288 }),
  sample "ss-regulate-2119" "Die Regelungsfrage betrifft die Daueranlage nach § 2119."
    (regulatoryRules { proposal with subject := .investment .priorHeir2119 })]

end Examples

def package : Package := ⟨"security-performance", "Sicherheitsleistung (§§ 232–240a BGB)", Examples.cases⟩

end GermanLegalLean.BGB.SecurityPerformance
