import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.GmbHG.FormationAndCapital

open BGB (Branch Package PackageCase)

abbrev purposeSource := "gmbh.1.1.allowed-purpose-and-founder"
abbrev notarialFormSource := "gmbh.2.1.1.notarial-form"
abbrev allSignSource := "gmbh.2.1.2.all-shareholders-sign"
abbrev simplifiedLimitsSource := "gmbh.2.1a.1.simplified-shareholder-and-director-limits"
abbrev musterSource := "gmbh.2.1a.2.musterprotokoll-to-be-used"
abbrev noDeviationSource := "gmbh.2.1a.3.no-deviating-provisions"
abbrev proxySource := "gmbh.2.2.1.proxy-requires-notarial-power"
abbrev firmSeatContractSource := "gmbh.3.1.1.no1.firm-and-seat-in-contract"
abbrev purposeContractSource := "gmbh.3.1.1.no2.enterprise-purpose-in-contract"
abbrev capitalContractSource := "gmbh.3.1.1.no3.capital-amount-in-contract"
abbrev sharesContractSource := "gmbh.3.1.1.no4.shares-and-nominals-in-contract"
abbrev firmDesignationSource := "gmbh.4.1.gmbh-firm-designation-required"
abbrev seatSource := "gmbh.4a.1.inland-seat-determined-by-contract"
abbrev minimumCapitalSource := "gmbh.5.1.1.minimum-capital-25000"
abbrev sumNominalsSource := "gmbh.5.3.2.sum-of-nominals-equals-capital"
abbrev inKindFixedSource := "gmbh.5.4.1.in-kind-object-and-nominal-fixed"
abbrev ugFirmSource := "gmbh.5a.1.1.ug-firm-designation-below-minimum"
abbrev ugFullyPaidSource := "gmbh.5a.2.1.ug-registration-only-when-fully-paid"
abbrev ugNoInKindSource := "gmbh.5a.2.2.ug-in-kind-contributions-excluded"
abbrev ugReserveSource := "gmbh.5a.3.1.ug-statutory-reserve-one-quarter"
abbrev quarterPaidSource := "gmbh.7.2.1.one-quarter-of-each-cash-share"
abbrev halfMinimumSource := "gmbh.7.2.2.half-of-minimum-capital-reached"
abbrev inKindEffectedSource := "gmbh.7.3.1.in-kind-effected-before-registration-free-disposal"
abbrev notYetRegisteredSource := "gmbh.11.1.1.company-does-not-exist-before-registration"
abbrev preRegistrationLiabilitySource := "gmbh.11.2.1.personally-jointly-liable-before-registration"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]

/-- Fallinput zur Gründung und zur Anmeldung (§§ 1–5a, 7, 11 GmbHG).
    Geldbeträge sind Nat-Eurobeträge; unbestimmte Rechtsbegriffe gehen als
    `Evidence` ein. `cashNominals` und `cashPaid` sind aufeinander abgestimmt. -/
structure Facts where
  company : String := "Gesellschaft"
  founderCount : Nat := 1
  shareholderCount : Nat := 2
  directorCount : Nat := 1
  lawfulPurpose : Evidence := .unknown
  notarialForm : Evidence := .unknown
  allSigned : Evidence := .unknown
  proxyUsed : Bool := false
  proxyPowerNotarial : Evidence := .unknown
  simplifiedProcedure : Bool := false
  musterProtocolUsed : Evidence := .unknown
  noDeviatingProvisions : Evidence := .unknown
  firmAndSeatInContract : Evidence := .unknown
  enterprisePurposeInContract : Evidence := .unknown
  capitalAmountInContract : Evidence := .unknown
  sharesAndNominalsInContract : Evidence := .unknown
  gmbhFirmDesignation : Evidence := .unknown
  inlandSeatDeterminedByContract : Evidence := .unknown
  stammkapital : Nat := 25000
  nominals : List Nat := [12500, 12500]
  cashNominals : List Nat := [12500, 12500]
  cashPaid : List Nat := [6250, 6250]
  inKindNominalTotal : Nat := 0
  hasInKind : Bool := false
  inKindFixedInContract : Evidence := .unknown
  ugFirmDesignation : Evidence := .unknown
  surplusAfterLossCarryforward : Nat := 0
  reserveSetAside : Nat := 0
  inKindEffectedFreeDisposal : Evidence := .unknown
  notYetRegistered : Evidence := .unknown
  actedBeforeRegistration : Evidence := .unknown
  deriving Repr

/-- § 1: erlaubter Zweck und mindestens eine Gründerperson. -/
def Facts.lawfulFounders (f : Facts) : Guard := .all [
  .check "Mindestens eine Gründerperson" (1 <= f.founderCount),
  fact purposeSource "Der Zweck ist gesetzlich zulässig" f.lawfulPurpose]

/-- § 2 Abs. 1 und Abs. 2 Satz 1: notarielle Form, Unterzeichnung aller
    Gesellschafter, Bevollmächtigte nur mit notarieller Vollmacht. -/
def Facts.contractForm (f : Facts) : Guard := .all [
  fact notarialFormSource "Der Gesellschaftsvertrag ist notariell beurkundet" f.notarialForm,
  fact allSignSource "Der Gesellschaftsvertrag ist von sämtlichen Gesellschaftern unterzeichnet" f.allSigned,
  .any [
    .check "Kein Bevollmächtigter unterzeichnet" (!f.proxyUsed),
    fact proxySource "Die Vollmacht ist notariell errichtet oder beglaubigt" f.proxyPowerNotarial]]

/-- § 2 Abs. 1a: vereinfachtes Verfahren mit höchstens drei Gesellschaftern und
    einem Geschäftsführer, Musterprotokoll, keine abweichenden Bestimmungen. -/
def Facts.simplifiedFormation (f : Facts) : Guard := .all [
  .check "Höchstens drei Gesellschafter und ein Geschäftsführer" (f.shareholderCount <= 3 && f.directorCount <= 1),
  .check "Das vereinfachte Verfahren wird gewählt" f.simplifiedProcedure,
  fact musterSource "Das Musterprotokoll nach Anlage 1 wird verwendet" f.musterProtocolUsed,
  fact noDeviationSource "Keine vom Gesetz abweichenden Bestimmungen" f.noDeviatingProvisions]

/-- § 3 Abs. 1 Nr. 1–4: Pflichtinhalt des Gesellschaftsvertrags. -/
def Facts.mandatoryContent (f : Facts) : Guard := .all [
  fact firmSeatContractSource "Firma und Sitz stehen im Gesellschaftsvertrag" f.firmAndSeatInContract,
  fact purposeContractSource "Der Gegenstand des Unternehmens steht im Gesellschaftsvertrag" f.enterprisePurposeInContract,
  fact capitalContractSource "Der Betrag des Stammkapitals steht im Gesellschaftsvertrag" f.capitalAmountInContract,
  fact sharesContractSource "Zahl und Nennbeträge der Geschäftsanteile stehen im Gesellschaftsvertrag" f.sharesAndNominalsInContract]

/-- §§ 4, 4a: Firma mit Bezeichnung oder Abkürzung, Sitz im Inland nach Vertrag. -/
def Facts.firmAndSeat (f : Facts) : Guard := .all [
  fact firmDesignationSource "Die Firma enthält die Bezeichnung oder eine verständliche Abkürzung" f.gmbhFirmDesignation,
  fact seatSource "Der Sitz ist ein Ort im Inland nach Bestimmung des Gesellschaftsvertrags" f.inlandSeatDeterminedByContract]

/-- § 5 Abs. 1 und Abs. 3 Satz 2: Mindeststammkapital und Übereinstimmung der
    Nennbetragssumme mit dem Stammkapital (volle Euro durch die Nat-Darstellung). -/
def Facts.capitalStructure (f : Facts) : Guard := .all [
  .check "Das Stammkapital beträgt mindestens 25000 Euro" (25000 <= f.stammkapital),
  .check "Die Summe der Nennbeträge stimmt mit dem Stammkapital überein" (f.nominals.sum == f.stammkapital),
  .check "Alle Nennbeträge sind positiv" (f.nominals.all fun n => 0 < n)]

/-- § 5 Abs. 4 Satz 1: Gegenstand und Nennbetrag der Sacheinlage im Vertrag. -/
def Facts.inKindFixed (f : Facts) : Guard := .any [
  .check "Keine Sacheinlagen sind vereinbart" (!f.hasInKind),
  fact inKindFixedSource "Gegenstand und Nennbetrag der Sacheinlage sind im Vertrag festgesetzt" f.inKindFixedInContract]

/-- § 5a Abs. 1–3: Unternehmergesellschaft unterhalb des Mindestkapitals mit
    UG-Firma, voller Einzahlung, Ausschluss von Sacheinlagen und Viertel-Rücklage. -/
def Facts.ugFormation (f : Facts) : Guard := .all [
  .check "Das Stammkapital unterschreitet das Mindeststammkapital" (f.stammkapital < 25000),
  fact ugFirmSource "Die Firma führt die Bezeichnung Unternehmergesellschaft oder UG (haftungsbeschränkt)" f.ugFirmDesignation,
  .check "Das Stammkapital ist in voller Höhe eingezahlt" (f.cashPaid.sum == f.stammkapital),
  .check "Sacheinlagen sind ausgeschlossen" (!f.hasInKind),
  .check "Die gesetzliche Rücklage beträgt ein Viertel des geminderten Überschusses" (f.surplusAfterLossCarryforward <= 4 * f.reserveSetAside)]

/-- § 7 Abs. 2: ein Viertel je Bargeschäftsanteil und Hälfte des
    Mindeststammkapitals aus Geldeinlagen zuzüglich Sacheinlagenennbeträge. -/
def Facts.registrationPayments (f : Facts) : Guard := .all [
  .check "Zahl der Geldeinlagen entspricht den Bargeschäftsanteilen" (f.cashNominals.length == f.cashPaid.length),
  .check "Auf jeden Bargeschäftsanteil ist ein Viertel eingezahlt" ((f.cashNominals.zip f.cashPaid).all fun p => p.1 <= 4 * p.2),
  .check "Die Hälfte des Mindeststammkapitals ist erreicht" (12500 <= f.cashPaid.sum + f.inKindNominalTotal)]

/-- § 7 Abs. 3 Satz 1: Sacheinlagen vor der Anmeldung zur freien Verfügung. -/
def Facts.inKindEffected (f : Facts) : Guard := .any [
  .check "Keine Sacheinlagen sind zu leisten" (!f.hasInKind),
  fact inKindEffectedSource "Die Sacheinlagen stehen endgültig zur freien Verfügung der Geschäftsführer" f.inKindEffectedFreeDisposal]

/-- § 11 Abs. 1: vor der Eintragung besteht die Gesellschaft als solche nicht. -/
def Facts.beforeRegistrationExistence (f : Facts) : Guard :=
  fact notYetRegisteredSource "Die Gesellschaft ist noch nicht in das Handelsregister des Sitzes eingetragen" f.notYetRegistered

/-- § 11 Abs. 2: Handeln im Namen der Gesellschaft vor der Eintragung. -/
def Facts.preRegistrationLiability (f : Facts) : Guard :=
  fact preRegistrationLiabilitySource "Vor der Eintragung wurde im Namen der Gesellschaft gehandelt" f.actedBeforeRegistration

/-- Fallbefunde zu §§ 1–5a, 7, 11 GmbHG. -/
def Facts.findings (f : Facts) : List (Branch String) := [
  ⟨"gmbh-form-1-lawful-purpose", [purposeSource], f.company,
    "Die Gesellschaft kann zu einem gesetzlich zulässigen Zweck durch eine oder mehrere Personen errichtet werden.",
    f.lawfulFounders, none⟩,
  ⟨"gmbh-form-2-contract-form", [notarialFormSource, allSignSource, proxySource], f.company,
    "Der Gesellschaftsvertrag bedarf notarieller Form und ist von sämtlichen Gesellschaftern zu unterzeichnen; Bevollmächtigte nur mit notarieller Vollmacht.",
    f.contractForm, none⟩,
  ⟨"gmbh-form-2-simplified", [simplifiedLimitsSource, musterSource, noDeviationSource], f.company,
    "Die Gesellschaft kann im vereinfachten Verfahren mit Musterprotokoll und ohne abweichende Bestimmungen gegründet werden.",
    f.simplifiedFormation, none⟩,
  ⟨"gmbh-form-3-mandatory-content", [firmSeatContractSource, purposeContractSource, capitalContractSource, sharesContractSource], f.company,
    "Der Gesellschaftsvertrag enthält Firma und Sitz, Unternehmensgegenstand, Stammkapitalbetrag sowie Zahl und Nennbeträge der Geschäftsanteile.",
    f.mandatoryContent, none⟩,
  ⟨"gmbh-form-4-firm-and-seat", [firmDesignationSource, seatSource], f.company,
    "Die Firma enthält die Bezeichnung Gesellschaft mit beschränkter Haftung oder eine verständliche Abkürzung; Sitz ist der vertraglich bestimmte Ort im Inland.",
    f.firmAndSeat, none⟩,
  ⟨"gmbh-form-5-capital", [minimumCapitalSource, sumNominalsSource], f.company,
    "Das Stammkapital beträgt mindestens 25000 Euro und die Summe der Nennbeträge stimmt mit ihm überein.",
    f.capitalStructure, none⟩,
  ⟨"gmbh-form-5-in-kind-fixed", [inKindFixedSource], f.company,
    "Gegenstand der Sacheinlage und zugehöriger Nennbetrag sind im Gesellschaftsvertrag festgesetzt (oder keine Sacheinlage vereinbart).",
    f.inKindFixed, none⟩,
  ⟨"gmbh-form-5a-ug", [ugFirmSource, ugFullyPaidSource, ugNoInKindSource, ugReserveSource], f.company,
    "Die Unternehmergesellschaft unterhalb des Mindestkapitals führt die UG-Firma, ist voll eingezahlt, ohne Sacheinlagen und bildet die Viertel-Rücklage.",
    f.ugFormation, none⟩,
  ⟨"gmbh-form-7-registration-payments", [quarterPaidSource, halfMinimumSource], f.company,
    "Die Anmeldung ist zulässig, weil je Bargeschäftsanteil ein Viertel eingezahlt ist und insgesamt die Hälfte des Mindeststammkapitals erreicht ist.",
    f.registrationPayments, none⟩,
  ⟨"gmbh-form-7-in-kind-effected", [inKindEffectedSource], f.company,
    "Die Sacheinlagen sind vor der Anmeldung so bewirkt, dass sie endgültig zur freien Verfügung der Geschäftsführer stehen (oder keine Sacheinlage geschuldet ist).",
    f.inKindEffected, none⟩,
  ⟨"gmbh-form-11-not-yet-existent", [notYetRegisteredSource], f.company,
    "Vor der Eintragung in das Handelsregister besteht die Gesellschaft mit beschränkter Haftung als solche nicht.",
    f.beforeRegistrationExistence, none⟩,
  ⟨"gmbh-form-11-liability", [preRegistrationLiabilitySource], f.company,
    "Wer vor der Eintragung im Namen der Gesellschaft handelt, haftet persönlich und solidarisch.",
    f.preRegistrationLiability, none⟩]

namespace Examples

def standard : Facts := {
  company := "Muster GmbH"
  founderCount := 2
  shareholderCount := 2
  directorCount := 1
  lawfulPurpose := .yes
  notarialForm := .yes
  allSigned := .yes
  proxyUsed := false
  proxyPowerNotarial := .no
  simplifiedProcedure := false
  musterProtocolUsed := .no
  noDeviatingProvisions := .no
  firmAndSeatInContract := .yes
  enterprisePurposeInContract := .yes
  capitalAmountInContract := .yes
  sharesAndNominalsInContract := .yes
  gmbhFirmDesignation := .yes
  inlandSeatDeterminedByContract := .yes
  stammkapital := 25000
  nominals := [12500, 12500]
  cashNominals := [12500, 12500]
  cashPaid := [6250, 6250]
  inKindNominalTotal := 0
  hasInKind := false
  inKindFixedInContract := .no
  ugFirmDesignation := .no
  surplusAfterLossCarryforward := 0
  reserveSetAside := 0
  inKindEffectedFreeDisposal := .no
  notYetRegistered := .yes
  actedBeforeRegistration := .no }

def belowMinimumNoUg : Facts := { standard with stammkapital := 10000, nominals := [10000], cashNominals := [10000], cashPaid := [10000], ugFirmDesignation := .no }

def ugFullyPaid : Facts := { standard with stammkapital := 1000, nominals := [1000], cashNominals := [1000], cashPaid := [1000], founderCount := 1, shareholderCount := 1, ugFirmDesignation := .yes, gmbhFirmDesignation := .no, surplusAfterLossCarryforward := 4000, reserveSetAside := 1000 }

def simplifiedEligible : Facts := { standard with simplifiedProcedure := true, musterProtocolUsed := .yes, noDeviatingProvisions := .yes }

def simplifiedTooMany : Facts := { simplifiedEligible with shareholderCount := 4 }

def inKindFormation : Facts := { standard with hasInKind := true, inKindFixedInContract := .yes, inKindEffectedFreeDisposal := .yes, cashNominals := [12500], cashPaid := [3125], inKindNominalTotal := 12500 }

def preRegistrationActing : Facts := { standard with actedBeforeRegistration := .yes }

def openForm : Facts := { standard with notarialForm := .unknown, enterprisePurposeInContract := .unknown }

theorem standardFormationMeetsCoreRequirements :
    standard.lawfulFounders.established ∧ standard.contractForm.established ∧
    standard.mandatoryContent.established ∧ standard.firmAndSeat.established ∧
    standard.capitalStructure.established ∧ standard.registrationPayments.established ∧
    standard.inKindFixed.established ∧ standard.inKindEffected.established ∧
    standard.beforeRegistrationExistence.established ∧
    standard.ugFormation.established = false ∧
    standard.preRegistrationLiability.established = false := by decide

theorem belowMinimumRequiresUgDesignation :
    belowMinimumNoUg.ugFormation.established = false ∧
    belowMinimumNoUg.capitalStructure.established = false ∧
    ugFullyPaid.ugFormation.established ∧
    ({ ugFullyPaid with reserveSetAside := 999 }).ugFormation.established = false ∧
    ({ ugFullyPaid with hasInKind := true }).ugFormation.established = false := by decide

theorem simplifiedProcedureLimits :
    simplifiedEligible.simplifiedFormation.established ∧
    simplifiedTooMany.simplifiedFormation.established = false ∧
    ({ simplifiedEligible with musterProtocolUsed := .unknown }).simplifiedFormation.established = false ∧
    ({ simplifiedEligible with musterProtocolUsed := .unknown }).simplifiedFormation.established false = false ∧
    ({ simplifiedEligible with noDeviatingProvisions := .no }).simplifiedFormation.established = false := by decide

theorem registrationPaymentThresholds :
    standard.registrationPayments.established ∧
    ({ standard with cashPaid := [3124, 6250] }).registrationPayments.established = false ∧
    ({ standard with cashPaid := [6250, 6249] }).registrationPayments.established = false ∧
    inKindFormation.registrationPayments.established ∧
    inKindFormation.inKindFixed.established ∧ inKindFormation.inKindEffected.established := by decide

theorem preRegistrationStateAndLiability :
    standard.beforeRegistrationExistence.established ∧
    preRegistrationActing.preRegistrationLiability.established ∧
    ({ standard with notYetRegistered := .no }).beforeRegistrationExistence.established = false ∧
    openForm.contractForm.established = false ∧
    openForm.contractForm.established false = false ∧
    openForm.mandatoryContent.established = false := by decide

private def demo (id description : String) (facts : Facts) : PackageCase :=
  ⟨"gmbh-form-" ++ id, description, facts.findings, none, [],
    ["Unbestimmte Rechtsbegriffe sind als festgestellte Evidence-Prämissen gegeben; Geldbeträge sind synthetische Nat-Eurobeträge."]⟩

def cases : List PackageCase := [
  demo "standard-exactly-25000" "Zwei Gründer errichten eine GmbH mit genau 25000 Euro Stammkapital und gezahlter Hälfte vor der Eintragung."
    standard,
  demo "below-minimum-no-ug" "Die Gesellschaft bleibt mit 10000 Euro unter dem Mindeststammkapital und führt keine UG-Firma."
    belowMinimumNoUg,
  demo "ug-fully-paid" "Eine Unternehmergesellschaft mit 1000 Euro ist voll eingezahlt, ohne Sacheinlagen und mit Viertel-Rücklage."
    ugFullyPaid,
  demo "simplified-eligible" "Zwei Gesellschafter und ein Geschäftsführer gründen im vereinfachten Verfahren mit Musterprotokoll."
    simplifiedEligible,
  demo "simplified-four-shareholders" "Vier Gesellschafter überschreiten die Grenze des vereinfachten Verfahrens."
    simplifiedTooMany,
  demo "in-kind-formation" "Eine Sacheinlage ist im Vertrag festgesetzt und steht zur freien Verfügung; die Bareinlage erreicht mit ihr die Hälfte."
    inKindFormation,
  demo "pre-registration-acting" "Vor der Eintragung wird bereits im Namen der Gesellschaft gehandelt."
    preRegistrationActing,
  demo "form-unknown-open" "Ob notarielle Form und Unternehmensgegenstand im Vertrag festgestellt sind, bleibt offen."
    openForm
]

end Examples

def package : Package :=
  ⟨"formation-and-capital", "Gründung, Gesellschaftsvertrag, Firma, Stammkapital, Unternehmergesellschaft und Anmeldung nach §§ 1–5a, 7, 11 GmbHG", Examples.cases⟩

end GermanLegalLean.GmbHG.FormationAndCapital
