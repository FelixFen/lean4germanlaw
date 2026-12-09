import GermanLegalLean.Statutes.BGB.StandardTermsStrictReview

namespace GermanLegalLean.BGB.StandardTermsScope

abbrev traderSource := "bgb.310.1.1.entrepreneur-counterpart"
abbrev corporationSource := "bgb.310.1.1.public-law-corporation"
abbrev specialFundSource := "bgb.310.1.1.public-law-fund"
abbrev indirectSource := "bgb.310.1.2.indirect-review"
abbrev customSource := "bgb.310.1.2.trade-customs"
abbrev vobSource := "bgb.310.1.3.complete-vob-b"
abbrev financeSource := "bgb.310.1a.1.financial-exception"
abbrev sameBusinessSource := "bgb.310.1a.1.1.same-financial-business"
abbrev largeBusinessSource := "bgb.310.1a.1.2.large-financial-business"
abbrev bankSource := "bgb.310.1a.2.1.banking"
abbrev serviceSource := "bgb.310.1a.2.2.financial-services"
abbrev investmentSource := "bgb.310.1a.2.3.investment-services"
abbrev investmentAncillarySource := "bgb.310.1a.2.3.ancillary-investment-services"
abbrev paymentSource := "bgb.310.1a.2.4.payment-services"
abbrev capitalManagementSource := "bgb.310.1a.2.5.capital-management"
abbrev exchangeSource := "bgb.310.1a.2.6.exchange"
abbrev exchangeOperatorSource := "bgb.310.1a.2.6.exchange-operator"
abbrev largeSource := "bgb.310.1a.3.two-criteria-two-years"
abbrev employeesSource := "bgb.310.1a.3.1.employees"
abbrev revenueSource := "bgb.310.1a.3.2.revenue"
abbrev assetsSource := "bgb.310.1a.3.3.total-assets"
abbrev institutionSource := "bgb.310.1a.4.institutional-exception"
abbrev federalBankSource := "bgb.310.1a.4.1.bundesbank"
abbrev developmentBankSource := "bgb.310.1a.4.2.kfw"
abbrev publicDebtSource := "bgb.310.1a.4.3.debt-management"
abbrev resolutionSource := "bgb.310.1a.4.4.resolution-authority"
abbrev worldBankSource := "bgb.310.1a.4.5.world-bank"
abbrev imfSource := "bgb.310.1a.4.5.imf"
abbrev ecbSource := "bgb.310.1a.4.5.ecb"
abbrev eeaSource := "bgb.310.1a.4.5.eea-national-central-bank"
abbrev ukSource := "bgb.310.1a.4.5.uk-national-central-bank"
abbrev eibSource := "bgb.310.1a.4.5.eib"
abbrev comparableSource := "bgb.310.1a.4.5.comparable-institution"
abbrev utilitySource := "bgb.310.2.1.supply-conditions"
abbrev wastewaterSource := "bgb.310.2.2.wastewater"
abbrev consumerSource := "bgb.310.3.consumer-contract"
abbrev attributionSource := "bgb.310.3.1.attributed-to-entrepreneur"
abbrev introductionSource := "bgb.310.3.1.introduced-by-consumer"
abbrev onceInterpretationSource := "bgb.310.3.2.single-use-interpretation"
abbrev onceConsequencesSource := "bgb.310.3.2.single-use-consequences"
abbrev onceReviewSource := "bgb.310.3.2.single-use-review"
abbrev onceConflictLawSource := "bgb.310.3.2.single-use-conflict-law"
abbrev circumstancesSource := "bgb.310.3.3.contract-circumstances"
abbrev inheritanceSource := "bgb.310.4.1.inheritance"
abbrev familySource := "bgb.310.4.1.family"
abbrev companySource := "bgb.310.4.1.company"
abbrev wageAgreementSource := "bgb.310.4.1.collective-wage-agreement"
abbrev worksAgreementSource := "bgb.310.4.1.works-agreement"
abbrev serviceAgreementSource := "bgb.310.4.1.service-agreement"
abbrev labourSource := "bgb.310.4.2.employment-particularities"
abbrev labourInclusionSource := "bgb.310.4.2.employment-incorporation"
abbrev benchmarkSource := "bgb.310.4.3.collective-benchmark"

inductive Role where
  | entrepreneur | consumer | other | unknown | disputed
  deriving BEq, Repr

inductive PublicStatus where
  | corporation | specialFund | neither | unknown | disputed
  deriving BEq, Repr

inductive Institution where
  | bundesbank | kfw | publicDebt | resolutionAuthority | worldBank | imf | ecb
  | eeaNationalCentralBank | ukNationalCentralBank | eib | comparable
  | other | unknown | disputed
  deriving BEq, Repr

def Institution.source : Institution → Option String
  | .bundesbank => some federalBankSource | .kfw => some developmentBankSource
  | .publicDebt => some publicDebtSource | .resolutionAuthority => some resolutionSource
  | .worldBank => some worldBankSource | .imf => some imfSource | .ecb => some ecbSource
  | .eeaNationalCentralBank => some eeaSource | .ukNationalCentralBank => some ukSource
  | .eib => some eibSource | .comparable => some comparableSource
  | .other | .unknown | .disputed => none

def Institution.label : Institution → String
  | .bundesbank => "Deutsche Bundesbank" | .kfw => "Kreditanstalt für Wiederaufbau"
  | .publicDebt => "Stelle der öffentlichen Schuldenverwaltung nach § 2 Abs. 1 Nr. 3a KWG"
  | .resolutionAuthority => "auf Grundlage der §§ 8a und 8b StFG errichtete Abwicklungsanstalt"
  | .worldBank => "Weltbank" | .imf => "Internationaler Währungsfonds"
  | .ecb => "Europäische Zentralbank" | .eeaNationalCentralBank => "nationale Zentralbank eines EWR-Mitgliedstaats"
  | .ukNationalCentralBank => "nationale Zentralbank des Vereinigten Königreichs Großbritannien und Nordirland"
  | .eib => "Europäische Investitionsbank" | .comparable => "vergleichbare internationale Finanzorganisation"
  | .other => "keine der genannten Stellen" | .unknown => "Zuordnung der Stelle offen"
  | .disputed => "Zuordnung der Stelle widersprüchlich"

structure Party where
  role : Role := .unknown
  publicStatus : PublicStatus := .unknown
  institution : Institution := .unknown
  deriving Repr

private def chosen (unknown disputed selected : Bool) : Evidence :=
  if unknown then .unknown else if disputed then .disputed else if selected then .yes else .no

def Party.isRole (party : Party) (expected : Role) (subject : String) (sources : List String) : Guard :=
  let label := if expected == .entrepreneur then "Unternehmer im konkreten Vertrag (§ 14 BGB)"
    else "Verbraucher im konkreten Vertrag (§ 13 BGB)"
  .fact (subject ++ " ist " ++ label)
    (chosen (party.role == .unknown) (party.role == .disputed) (party.role == expected)) sources

def Party.isPublic (party : Party) (expected : PublicStatus) (subject label source : String) : Guard :=
  let value := if party.role == .consumer then .no else
    chosen (party.publicStatus == .unknown) (party.publicStatus == .disputed) (party.publicStatus == expected)
  .fact (subject ++ " ist " ++ label) value [source]

def Party.coherent (party : Party) (name : String) : Guard :=
  let public := [.corporation, .specialFund].contains party.publicStatus || party.institution.source.isSome
  .fact ("Für " ++ name ++ " sind Verbrauchereigenschaft als natürliche Person und öffentliche Stellung zusammen vereinbar")
    (if party.role == .consumer && public then .disputed else .yes) [consumerSource]

inductive Area where
  | ordinary | employment | inheritance | family | company
  | wageAgreement | worksAgreement | serviceAgreement | unknown | disputed
  deriving BEq, Repr

def Area.label : Area → String
  | .ordinary => "sonstiger Vertrag" | .employment => "Arbeitsvertrag"
  | .inheritance => "Vertrag auf dem Gebiet des Erbrechts" | .family => "Vertrag auf dem Gebiet des Familienrechts"
  | .company => "Vertrag auf dem Gebiet des Gesellschaftsrechts" | .wageAgreement => "Tarifvertrag"
  | .worksAgreement => "Betriebsvereinbarung" | .serviceAgreement => "Dienstvereinbarung"
  | .unknown => "Vertragstyp offen" | .disputed => "Vertragstyp widersprüchlich"

def Area.exclusions : List (Area × String) := [
  (.inheritance, inheritanceSource), (.family, familySource), (.company, companySource),
  (.wageAgreement, wageAgreementSource), (.worksAgreement, worksAgreementSource),
  (.serviceAgreement, serviceAgreementSource)]

def Area.is (area expected : Area) (sources : List String) : Guard :=
  .fact ("Der Vertrag ist eingeordnet als " ++ expected.label)
    (chosen (area == .unknown) (area == .disputed) (area == expected)) sources

structure VOB where
  individualClauseOfVOBB : Evidence := .unknown
  currentAtConclusion : Evidence := .unknown
  includedEntirely : Evidence := .unknown
  noSubstantiveDeviation : Evidence := .unknown
  deriving Repr

def VOB.qualifies (facts : VOB) : Guard := .all [
  .fact "Prüfung betrifft die Inhaltskontrolle einer einzelnen Bestimmung der VOB/B"
    facts.individualClauseOfVOBB [vobSource],
  .fact "Zum Zeitpunkt des Vertragsschlusses geltende Fassung der VOB/B bestimmt und vereinbart"
    facts.currentAtConclusion [vobSource],
  .fact "VOB/B insgesamt rechtlich einbezogen" facts.includedEntirely [vobSource],
  .fact "Keine inhaltliche Abweichung im vereinbarten Gesamtregelwerk"
    facts.noSubstantiveDeviation [vobSource]]

inductive FinanceKind where
  | banking | financialServices | investment | ancillaryInvestment | payment
  | capitalManagement20_2 | capitalManagement20_3 | exchange | exchangeOperator
  | outside | unknown | disputed
  deriving BEq, Repr

def FinanceKind.source : FinanceKind → Option String
  | .banking => some bankSource | .financialServices => some serviceSource
  | .investment => some investmentSource | .ancillaryInvestment => some investmentAncillarySource
  | .payment => some paymentSource
  | .capitalManagement20_2 | .capitalManagement20_3 => some capitalManagementSource
  | .exchange => some exchangeSource | .exchangeOperator => some exchangeOperatorSource
  | .outside | .unknown | .disputed => none

def FinanceKind.label : FinanceKind → String
  | .banking => "Bankgeschäft (§ 1 Abs. 1 S. 2 KWG)"
  | .financialServices => "Finanzdienstleistung (§ 1 Abs. 1a S. 2 KWG)"
  | .investment => "Wertpapierdienstleistung (§ 2 Abs. 2 WpIG)"
  | .ancillaryInvestment => "Wertpapiernebendienstleistung (§ 2 Abs. 3 WpIG)"
  | .payment => "Zahlungsdienst (§ 1 Abs. 1 S. 2 ZAG)"
  | .capitalManagement20_2 => "Geschäft einer Kapitalverwaltungsgesellschaft nach § 20 Abs. 2 KAGB"
  | .capitalManagement20_3 => "Geschäft einer Kapitalverwaltungsgesellschaft nach § 20 Abs. 3 KAGB"
  | .exchange => "Geschäft einer Börse (§ 2 Abs. 1 BörsG)"
  | .exchangeOperator => "Geschäft eines Börsenträgers (§ 2 Abs. 1 BörsG)"
  | .outside => "außerhalb des Katalogs" | .unknown => "Geschäftstyp offen" | .disputed => "Geschäftstyp widersprüchlich"

/-- Bereits nach den bezeichneten HGB-Größen ermittelte Daten. Bei der Beschäftigtenzahl
    ist der gegebenenfalls gebrochene Jahresdurchschnitt exakt in Vierteln angegeben. -/
structure YearMetrics where
  year : Nat
  averageEmployeesInQuarters : Option Nat := none
  revenueInCents : Option Nat := none
  balanceSheetInCents : Option Nat := none
  deriving Repr

structure Size where
  earlier : Option YearMetrics := none
  later : Option YearMetrics := none
  deriving Repr

inductive Metric where
  | employees | revenue | balanceSheet
  deriving BEq, Repr

def Metric.source : Metric → String
  | .employees => employeesSource | .revenue => revenueSource | .balanceSheet => assetsSource

def Metric.label : Metric → String
  | .employees => "Jahresdurchschnitt mindestens 250 Beschäftigte (§ 267 Abs. 5 HGB)"
  | .revenue => "Umsatzerlöse über 50 Mio. EUR"
  | .balanceSheet => "Bilanzsumme über 43 Mio. EUR (§ 267 Abs. 4a HGB)"

def Metric.amount (metric : Metric) (data : YearMetrics) : Option Nat :=
  match metric with
  | .employees => data.averageEmployeesInQuarters
  | .revenue => data.revenueInCents
  | .balanceSheet => data.balanceSheetInCents

def Metric.meets (metric : Metric) (value : Nat) : Bool :=
  match metric with
  | .employees => 1000 ≤ value | .revenue => 5_000_000_000 < value | .balanceSheet => 4_300_000_000 < value

def Metric.unit : Metric → String
  | .employees => "Viertel einer Person im Jahresdurchschnitt"
  | .revenue | .balanceSheet => "Eurocent"

def Metric.atYear (metric : Metric) (party : String) (conclusion : Option Nat) (distance : Nat)
    (data : Option YearMetrics) : Guard :=
  let label := s!"{metric.label} bei {party} im {distance}. vorangehenden Kalenderjahr"
  match conclusion, data with
  | some year, some observed =>
    let dated := s!"{label} (Vertragsschlussjahr {year}, Datenjahr {observed.year})"
    if observed.year + distance = year then
      match metric.amount observed with
      | some amount => .atom ⟨s!"{dated} mit Messwert {amount} {metric.unit}",
          if metric.meets amount then .yes else .no, .comparison, [metric.source]⟩
      | none => .fact (dated ++ " mit offenem Messwert") .unknown [metric.source]
    else .fact (dated ++ " mit fehlendem Datenjahr") .unknown [metric.source]
  | _, _ => .fact (label ++ " bei offenem Vertragsschlussjahr oder fehlenden Daten") .unknown [metric.source]

def Size.overBoth (size : Size) (party : String) (year : Option Nat) (metric : Metric) : Guard := .all [
  metric.atYear party year 2 size.earlier, metric.atYear party year 1 size.later]

/-- Das festgelegte Wortlautprofil verlangt dieselben zwei Merkmale jeweils in beiden Vorjahren.
    Die Entwurfsbegründung bestätigt diese Lesart (BT-Drs. 20/8292, S. 91). -/
def Size.large (size : Size) (party : String) (year : Option Nat) : Guard :=
  let employees := size.overBoth party year .employees
  let revenue := size.overBoth party year .revenue
  let assets := size.overBoth party year .balanceSheet
  .any [.all [employees, revenue], .all [employees, assets], .all [revenue, assets]]

structure FinancialParty where
  providesCharacteristicPerformance : Evidence := .unknown
  provisionLawfulAndCommercial : Evidence := .unknown
  canProvideSameKindAtSeatOrBranch : Evidence := .unknown
  canProvideListedKindAtSeatOrBranch : Evidence := .unknown
  permittedPublicFunction : Evidence := .unknown
  size : Size := {}
  deriving Repr

structure Finance where
  kind : FinanceKind := .unknown
  conclusionYear : Option Nat := none
  user : FinancialParty := {}
  counterpart : FinancialParty := {}
  deriving Repr

def Finance.listed (facts : Finance) : Guard :=
  .fact ("Prüfung des gesetzlichen Geschäftskatalogs für " ++ facts.kind.label)
    (chosen (facts.kind == .unknown) (facts.kind == .disputed) facts.kind.source.isSome)
    (financeSource :: facts.kind.source.toList)

structure FinanceSide where
  id : String
  party : Party
  activity : FinancialParty
  deriving Repr

def FinanceSide.provides (side : FinanceSide) : Guard := .fact
  (side.id ++ " erbringt nach der Vertragsanordnung die charakteristische Finanzleistung")
  side.activity.providesCharacteristicPerformance [financeSource]

def FinanceSide.provider (side : FinanceSide) : Guard := .all [side.provides,
  side.party.isRole .entrepreneur side.id [financeSource],
  .fact (side.id ++ " tätigt dieses Geschäft rechtmäßig und gewerbsmäßig")
    side.activity.provisionLawfulAndCommercial [financeSource]]

def FinanceSide.sameCustomer (side : FinanceSide) : Guard := .all [
  side.party.isRole .entrepreneur side.id [sameBusinessSource],
  .fact (side.id ++ " darf solche Geschäfte am Ort seines Sitzes oder einer Niederlassung selbst rechtmäßig gewerbsmäßig erbringen")
    side.activity.canProvideSameKindAtSeatOrBranch [sameBusinessSource]]

def FinanceSide.largeCustomer (side : FinanceSide) (year : Option Nat) : Guard := .all [
  side.party.isRole .entrepreneur side.id [largeBusinessSource, largeSource],
  side.activity.size.large side.id year,
  .fact (side.id ++ " darf am Ort seines Sitzes oder einer Niederlassung ein Kataloggeschäft rechtmäßig gewerbsmäßig erbringen")
    side.activity.canProvideListedKindAtSeatOrBranch [largeBusinessSource]]

def FinanceSide.publicFunction (side : FinanceSide) : Guard := .all [
  .fact (side.id ++ " gehört zu den besonders genannten Stellen als " ++ side.party.institution.label)
    (if side.party.role == .consumer then .no else
      chosen (side.party.institution == .unknown) (side.party.institution == .disputed)
        side.party.institution.source.isSome) (institutionSource :: side.party.institution.source.toList),
  .fact (side.id ++ " darf das konkrete Geschäft als Anbieter oder Kunde in seinem Aufgabenbereich wahrnehmen")
    side.activity.permittedPublicFunction [institutionSource]]

def FinanceSide.publicProvider (side : FinanceSide) : Guard := .all [side.provides, side.publicFunction]

inductive UtilityKind where
  | electricity | gas | districtHeat | water | wastewater | outside | unknown | disputed
  deriving BEq, Repr

def UtilityKind.label : UtilityKind → String
  | .electricity => "Elektrizitätsversorgung" | .gas => "Gasversorgung" | .districtHeat => "Fernwärmeversorgung"
  | .water => "Wasserversorgung" | .wastewater => "Abwasserentsorgung"
  | .outside => "keine der aufgeführten Versorgungsarten" | .unknown => "Versorgungsart offen"
  | .disputed => "Versorgungsart widersprüchlich"

structure Utility where
  kind : UtilityKind := .unknown
  qualifiesAsProvider : Evidence := .unknown
  servesSpecialCustomerFromNetwork : Evidence := .unknown
  noAdverseDivergenceInPart : Evidence := .unknown
  deriving Repr

def Utility.route (facts : Utility) (sewage : Bool) : Guard :=
  let sources := if sewage then [wastewaterSource, utilitySource] else [utilitySource]
  let category := if sewage then facts.kind == .wastewater else
    [.electricity, .gas, .districtHeat, .water].contains facts.kind
  let special := if sewage then "Strukturell entsprechender Abwasservertrag für Sonderabnehmer und Entsorgung über das Netz"
    else "Vertrag über Versorgung eines Sonderabnehmers aus dem Versorgungsnetz"
  .all [
    .fact ("Prüfung der gesetzlichen Versorgungsarten für " ++ facts.kind.label)
      (chosen (facts.kind == .unknown) (facts.kind == .disputed) category) sources,
    .fact "Einordnung als Versorgungsunternehmen oder entsprechender Entsorger" facts.qualifiesAsProvider sources,
    .fact special facts.servesSpecialCustomerFromNetwork sources,
    .fact "Im geprüften Umfang keine für den Abnehmer nachteilige Abweichung von den vergleichbaren Tarifkundenverordnungen"
      facts.noAdverseDivergenceInPart sources]

structure ConsumerTerms where
  introducedByConsumer : Evidence := .unknown
  intendedOnlyOnce : Evidence := .unknown
  noInfluenceBecausePrepared : Evidence := .unknown
  deriving Repr

structure ReviewAssessment where
  tradeCustomsConsidered : Evidence := .unknown
  formationCircumstancesConsidered : Evidence := .unknown
  employmentSpecificsConsidered : Evidence := .unknown
  deriving Repr

inductive CollectiveBenchmark where
  | wageAgreement | worksAgreement | serviceAgreement | other | unknown | disputed
  deriving BEq, Repr

structure Benchmark where
  kind : CollectiveBenchmark := .unknown
  citation : String := ""
  relatesToTheControlledClause : Evidence := .unknown
  deriving Repr

def Benchmark.qualifies (facts : Benchmark) : Guard := .all [
  .fact "Rechtsmaßstab ist ein Tarifvertrag, eine Betriebs- oder Dienstvereinbarung"
    (chosen (facts.kind == .unknown) (facts.kind == .disputed)
      ([.wageAgreement, .worksAgreement, .serviceAgreement].contains facts.kind)) [benchmarkSource],
  .fact "Konkrete Kollektivregelung, Fassung und Bezug zum geprüften Klauselumfang rechtlich zugeordnet"
    facts.relatesToTheControlledClause [benchmarkSource],
  .fact "Fundstelle des Kollektivmaßstabs bezeichnet" (if facts.citation.isEmpty then .unknown else .yes) [benchmarkSource]]

structure Facts where
  terms : StandardTerms.Facts
  area : Area := .unknown
  user : Party := {}
  counterpart : Party := {}
  vob : VOB := {}
  finance : Finance := {}
  utility : Utility := {}
  consumerTerms : ConsumerTerms := {}
  assessment : ReviewAssessment := {}
  benchmark : Benchmark := {}
  deriving Repr

inductive Channel where
  | entireSection | regularInclusion | specialInclusion | section307 | directPayment308 | directOther308 | direct309
  deriving BEq, Repr

def Channel.id : Channel → String
  | .entireSection => "section" | .regularInclusion => "regular-inclusion" | .specialInclusion => "special-inclusion"
  | .section307 => "section-307" | .directPayment308 => "direct-308-payment"
  | .directOther308 => "direct-308-other" | .direct309 => "direct-309"

def Channel.label : Channel → String
  | .entireSection => "Abschnitt über Allgemeine Geschäftsbedingungen"
  | .regularInclusion => "§ 305 Abs. 2 und 3" | .specialInclusion => "§ 305a"
  | .section307 => "§ 307" | .directPayment308 => "§ 308 Nr. 1a und 1b unmittelbar"
  | .directOther308 => "§ 308 Nr. 1 und 2 bis 9 unmittelbar" | .direct309 => "§ 309 unmittelbar"

def Channel.all : List Channel := [.entireSection, .regularInclusion, .specialInclusion, .section307,
  .directPayment308, .directOther308, .direct309]

def Facts.base (facts : Facts) : Guard :=
  let contract := facts.terms.contract
  let term := facts.terms.term
  .all [
    .fact "Ausgewertete BGB-Fassung am Vertragsschluss zeitlich anwendbar" facts.terms.scope.normApplicable,
    .check "Vertrag, Parteien, Klausel und Fassung eindeutig bezeichnet"
      (!contract.id.isEmpty && !contract.termsUser.isEmpty && !contract.counterpart.isEmpty &&
        contract.termsUser != contract.counterpart && !term.id.isEmpty && !term.version.isEmpty),
    observedTime "Vertragsschluss" contract.conclusionAt facts.terms.asOf,
    facts.user.coherent contract.termsUser, facts.counterpart.coherent contract.counterpart]

def Facts.excludedArea (facts : Facts) : Guard :=
  .any (Area.exclusions.map fun (area, source) => facts.area.is area [source])

def Facts.employment (facts : Facts) : Guard := facts.area.is .employment [labourSource, labourInclusionSource]

def Facts.traderCounterpart (facts : Facts) : Guard :=
  facts.counterpart.isRole .entrepreneur facts.terms.contract.counterpart [traderSource]

def Facts.publicCorporationCounterpart (facts : Facts) : Guard := facts.counterpart.isPublic .corporation
  facts.terms.contract.counterpart "juristische Person des öffentlichen Rechts" corporationSource

def Facts.publicFundCounterpart (facts : Facts) : Guard := facts.counterpart.isPublic .specialFund
  facts.terms.contract.counterpart "öffentlich-rechtliches Sondervermögen" specialFundSource

def Facts.commercialCounterpart (facts : Facts) : Guard :=
  .any [facts.traderCounterpart, facts.publicCorporationCounterpart, facts.publicFundCounterpart]

def Facts.vobException (facts : Facts) : Guard := .all [facts.commercialCounterpart, facts.vob.qualifies]

def Facts.financeUser (facts : Facts) : FinanceSide := ⟨facts.terms.contract.termsUser, facts.user, facts.finance.user⟩

def Facts.financeCounterpart (facts : Facts) : FinanceSide :=
  ⟨facts.terms.contract.counterpart, facts.counterpart, facts.finance.counterpart⟩

def Facts.sameFinance (facts : Facts) : Guard :=
  let user := facts.financeUser
  let counterpart := facts.financeCounterpart
  .all [facts.finance.listed, .any [.all [user.provider, counterpart.sameCustomer],
    .all [counterpart.provider, user.sameCustomer]]]

def Facts.largeFinance (facts : Facts) : Guard :=
  let user := facts.financeUser
  let counterpart := facts.financeCounterpart
  let year := facts.finance.conclusionYear
  .all [facts.finance.listed, .any [.all [user.provider, counterpart.largeCustomer year],
    .all [counterpart.provider, user.largeCustomer year]]]

def Facts.institutionAsProvider (facts : Facts) (provider recipient : FinanceSide) : Guard := .all [
  facts.finance.listed, provider.publicProvider,
  .any [recipient.sameCustomer, recipient.largeCustomer facts.finance.conclusionYear, recipient.publicFunction]]

def Facts.institutionAsCustomer (facts : Facts) (provider recipient : FinanceSide) : Guard :=
  .all [facts.finance.listed, provider.provider, recipient.publicFunction]

def Facts.institutionFinance (facts : Facts) : Guard :=
  let user := facts.financeUser
  let counterpart := facts.financeCounterpart
  .any [facts.institutionAsProvider user counterpart, facts.institutionAsProvider counterpart user,
    facts.institutionAsCustomer user counterpart, facts.institutionAsCustomer counterpart user]

def Facts.financeException (facts : Facts) : Guard :=
  .any [facts.sameFinance, facts.largeFinance, facts.institutionFinance]

def Facts.utilityException (facts : Facts) : Guard := .any [facts.utility.route false, facts.utility.route true]

def Facts.exclusion (facts : Facts) (channel : Channel) : Guard :=
  let specific := match channel with
    | .entireSection | .specialInclusion => []
    | .regularInclusion => [facts.commercialCounterpart, facts.employment]
    | .section307 => [facts.vobException, facts.financeException]
    | .directPayment308 => [facts.vobException, facts.financeException, facts.utilityException]
    | .directOther308 | .direct309 => [facts.commercialCounterpart, facts.utilityException]
  .any (facts.excludedArea :: specific)

def Facts.channel (facts : Facts) (channel : Channel) : Guard := .all [facts.base, .deny (facts.exclusion channel)]

def Facts.userEntrepreneur (facts : Facts) : Guard :=
  facts.user.isRole .entrepreneur facts.terms.contract.termsUser [consumerSource]

def Facts.userConsumer (facts : Facts) : Guard :=
  facts.user.isRole .consumer facts.terms.contract.termsUser [consumerSource]

def Facts.consumerContract (facts : Facts) : Guard := .any [
  .all [facts.userEntrepreneur, facts.counterpart.isRole .consumer facts.terms.contract.counterpart [consumerSource]],
  .all [facts.userConsumer, facts.counterpart.isRole .entrepreneur facts.terms.contract.counterpart [consumerSource]]]

def Facts.introduction (facts : Facts) : Guard :=
  .fact "Verbraucher hat die Bedingung in den Vertrag eingeführt"
    facts.consumerTerms.introducedByConsumer [introductionSource]

def Facts.attribution (facts : Facts) : Guard := .all [
  facts.consumerContract, .deny facts.introduction,
  .fact "Vertragsbedingung" facts.terms.term.contractualTerm [attributionSource],
  .fact "Vorformuliert" facts.terms.term.preparedInAdvance [attributionSource],
  .fact "Für eine Vielzahl von Verträgen vorgesehen" facts.terms.term.intendedForMultipleContracts [attributionSource],
  .deny facts.terms.term.negotiation]

def Facts.attributedToSelectedUser (facts : Facts) : Guard :=
  let legallyAttributed : Guard := .all [facts.channel .entireSection, facts.attribution]
  let factualTender : Guard := .fact "Ausgewählter Verwender hat die Klausel tatsächlich gestellt"
    facts.terms.term.suppliedByUserAtConclusion [attributionSource]
  .any [.all [legallyAttributed, facts.userEntrepreneur],
    .all [factualTender, .deny (.all [legallyAttributed, facts.userConsumer])]]

def Facts.oneUsePlan (facts : Facts) : Evidence :=
  match facts.consumerTerms.intendedOnlyOnce, facts.terms.term.intendedForMultipleContracts with
  | .yes, .yes | .yes, .disputed | .disputed, _ => .disputed
  | .unknown, .yes => .no
  | once, _ => once

def Facts.noConsumerInfluence (facts : Facts) : Evidence :=
  match facts.consumerTerms.noInfluenceBecausePrepared, facts.terms.term.negotiatedInDetail with
  | .yes, .yes | .yes, .disputed => .disputed
  | unavailable, _ => unavailable

def Facts.singleUse (facts : Facts) : Guard := .all [
  facts.consumerContract,
  .fact "Vertragsbedingung" facts.terms.term.contractualTerm [onceInterpretationSource],
  .fact "Vorformulierte Bedingung" facts.terms.term.preparedInAdvance [onceInterpretationSource],
  .fact "Bedingung nur zur einmaligen Verwendung bestimmt" facts.oneUsePlan [onceInterpretationSource],
  .fact "Verbraucher konnte auf den geprüften Inhalt gerade wegen der Vorformulierung keinen Einfluss nehmen"
    facts.noConsumerInfluence [onceInterpretationSource]]

private def evidence (guard : Guard) : Evidence :=
  if guard.established then .yes else if guard.established false then .no
  else if guard.gaps.any (·.evidence == .disputed) then .disputed else .unknown

def Facts.withSectionScope (facts : Facts) : StandardTerms.Facts :=
  let old := facts.terms
  let multiple := match facts.oneUsePlan with
    | .yes => .no | .disputed => .disputed | _ => old.term.intendedForMultipleContracts
  let negotiation := if facts.consumerContract.established && facts.oneUsePlan == .yes then
    match facts.noConsumerInfluence with
    | .yes => .no | .disputed => .disputed | _ => old.term.negotiatedInDetail
    else old.term.negotiatedInDetail
  { old with
    term := { old.term with
      suppliedByUserAtConclusion := evidence facts.attributedToSelectedUser
      intendedForMultipleContracts := multiple
      negotiatedInDetail := negotiation }
    scope := { old.scope with
      sectionApplicable := evidence (facts.channel .entireSection)
      regularInclusionApplicable := evidence (facts.channel .regularInclusion)
      specialInclusionApplicable := evidence (facts.channel .specialInclusion)
      singleUseConsumerProtection := evidence (.all [facts.channel .entireSection, facts.singleUse]) } }

def Facts.reasons (facts : Facts) : List StandardTermsReview.ScopeReason :=
  let choices : List (Guard × StandardTermsReview.ScopeReason) := [
    (facts.consumerContract, .consumer), (facts.singleUse, .singleUseConsumer),
    (facts.traderCounterpart, .commercial), (facts.publicCorporationCounterpart, .publicParty),
    (facts.publicFundCounterpart, .publicParty), (facts.vobException, .completeVOB),
    (facts.financeException, .qualifiedFinancial), (facts.utilityException, .utilityException),
    (facts.employment, .employment), (facts.excludedArea, .excludedArea)]
  let supported := (choices.filterMap fun (guard, reason) => if guard.established then some reason else none)
  if supported.isEmpty && (facts.channel .entireSection).established then [.ordinary] else supported

def Facts.reviewScope (facts : Facts) : StandardTermsReview.Scope310 :=
  ⟨facts.reasons, evidence (facts.channel .section307), evidence (facts.channel .directPayment308),
    evidence (facts.channel .directOther308)⟩

def Facts.strictScope (facts : Facts) : StandardTermsStrictReview.Applicability309 :=
  ⟨facts.reasons, evidence (facts.channel .direct309)⟩

def Facts.customReview (facts : Facts) : Guard := .fact
  "Im Handelsverkehr geltende Gewohnheiten und Gebräuche im konkreten §-307-Befund angemessen berücksichtigt"
  facts.assessment.tradeCustomsConsidered [customSource]

def Facts.circumstancesReview (facts : Facts) : Guard := .fact
  "Vertragsschluss begleitende Umstände im konkreten §-307-Befund berücksichtigt"
  facts.assessment.formationCircumstancesConsidered [circumstancesSource]

def Facts.labourReview (facts : Facts) : Guard := .fact
  "Im Arbeitsrecht geltende Besonderheiten im konkreten Befund angemessen berücksichtigt"
  facts.assessment.employmentSpecificsConsidered [labourSource]

def Facts.employmentAssessment (facts : Facts) : Guard := .any [.deny facts.employment, facts.labourReview]

def Facts.section307Assessment (facts : Facts) : Guard := .all [facts.employmentAssessment,
  .any [.deny facts.commercialCounterpart, facts.customReview],
  .any [.deny facts.consumerContract, facts.circumstancesReview]]

private def assessedEvidence (channel : Guard) (assessment : Guard) : Evidence :=
  if channel.established then
    match evidence assessment with
    | .yes => .yes | .disputed => .disputed | _ => .unknown
  else evidence channel

private def samePortion : StandardTerms.Portion → StandardTerms.Portion → Bool
  | .entireClause, .entireClause => true
  | .part left leftBasis, .part right rightBasis => left == right && leftBasis == rightBasis
  | _, _ => false

def Facts.matches (facts : Facts) (terms : StandardTerms.Facts) : Bool :=
  let original := facts.terms
  original.asOf == terms.asOf && original.contract.id == terms.contract.id &&
    original.contract.termsUser == terms.contract.termsUser && original.contract.counterpart == terms.contract.counterpart &&
    original.contract.conclusionAt == terms.contract.conclusionAt && original.term.id == terms.term.id &&
    original.term.version == terms.term.version && samePortion original.term.portion terms.term.portion

def Facts.withReviewScope (facts : Facts) (review : StandardTermsReview.Facts) : Option StandardTermsReview.Facts :=
  if facts.matches review.terms then
    let bound := { facts with terms := review.terms }
    some { review with
      terms := bound.withSectionScope
      userIsConsumer := evidence bound.userConsumer
      scope310 := ⟨bound.reasons, assessedEvidence (bound.channel .section307) bound.section307Assessment,
        assessedEvidence (bound.channel .directPayment308) bound.employmentAssessment,
        assessedEvidence (bound.channel .directOther308) bound.employmentAssessment⟩ }
  else none

def Facts.withStrictScope (facts : Facts) (review : StandardTermsStrictReview.Facts) :
    Option StandardTermsStrictReview.Facts := do
  let priorReview ← facts.withReviewScope review.priorReview
  let bound := { facts with terms := review.priorReview.terms }
  return { review with priorReview, scope309 :=
    ⟨bound.reasons, assessedEvidence (bound.channel .direct309) bound.employmentAssessment⟩ }

inductive AssessmentNeed where
  | tradeCustoms | formationCircumstances | employmentSpecifics
  deriving Repr

def AssessmentNeed.label : AssessmentNeed → String
  | .tradeCustoms => "einschlägige Gewohnheiten und Gebräuche im Handelsverkehr (§ 310 Abs. 1 Satz 2)"
  | .formationCircumstances => "den Vertragsschluss begleitende Umstände (§ 310 Abs. 3 Nr. 3)"
  | .employmentSpecifics => "Besonderheiten des Arbeitsrechts (§ 310 Abs. 4 Satz 2)"

inductive Effect where
  | channel (kind : Channel) (available : Bool)
  | regime (description : String)
  | mustConsider (criterion : AssessmentNeed)
  | isLarge (party : String)
  | sizeCriterion (party : String) (metric : Metric)
  | legalAttribution (entrepreneur : String)
  | oneUseReach (rule : String)
  | collectiveBenchmark (citation : String)
  deriving Repr

def Effect.render : Effect → String
  | .channel kind true => kind.label ++ " im geprüften Umfang durch § 310 nicht gesperrt"
  | .channel kind false => kind.label ++ " im geprüften Umfang durch § 310 gesperrt"
  | .regime description => description
  | .mustConsider criterion => "Bei der weiteren Prüfung zu berücksichtigen sind " ++ criterion.label
  | .isLarge party => party ++ " gilt für § 310 Abs. 1a Satz 1 Nr. 2 als großer Unternehmer"
  | .sizeCriterion party metric => s!"Größenmerkmal für {party} in beiden Vorjahren erfüllt ({metric.label})"
  | .legalAttribution entrepreneur => "Die AGB gelten als von " ++ entrepreneur ++ " gestellt (§ 310 Abs. 3 Nr. 1)"
  | .oneUseReach rule => s!"Einmalige Vorformulierung hindert die Anwendung von {rule} unter den belegten Voraussetzungen nicht (§ 310 Abs. 3 Nr. 2)"
  | .collectiveBenchmark citation => citation ++ " steht einer Rechtsvorschrift als Maßstab nach § 307 Abs. 3 gleich"

def Facts.branch (facts : Facts) (id : String) (sources : List String) (effect : Effect) (condition : Guard) :
    Branch Effect :=
  ⟨id, sources, facts.terms.contract.id ++ " / " ++ facts.terms.term.subject, effect,
    .all [facts.base, condition], some facts.terms.contract.conclusionAt⟩

def Channel.sources (kind : Channel) : List String :=
  let relevant := match kind with
    | .entireSection | .specialInclusion => []
    | .regularInclusion => [traderSource, corporationSource, specialFundSource, labourInclusionSource]
    | .section307 => [vobSource, financeSource]
    | .directPayment308 => [vobSource, financeSource, utilitySource, wastewaterSource]
    | .directOther308 | .direct309 => [traderSource, corporationSource, specialFundSource, utilitySource, wastewaterSource]
  Area.exclusions.map Prod.snd ++ relevant

def Facts.channelRules (facts : Facts) : List (Branch Effect) := Channel.all.flatMap fun kind =>
  [facts.branch (kind.id ++ "-available") kind.sources (.channel kind true) (.deny (facts.exclusion kind)),
   facts.branch (kind.id ++ "-excluded") kind.sources (.channel kind false) (facts.exclusion kind)]

def Facts.areaRules (facts : Facts) : List (Branch Effect) :=
  (Area.exclusions.map fun (area, source) =>
    facts.branch ("excluded-area-" ++ source) [source]
      (.regime ("Abschnitt ausgeschlossen für " ++ area.label)) (facts.area.is area [source])) ++
  [facts.branch "employment" [labourSource] (.mustConsider .employmentSpecifics) facts.employment,
   facts.branch "employment-excludes-regular-incorporation" [labourInclusionSource]
     (.channel .regularInclusion false) facts.employment,
   facts.branch "collective-legal-benchmark" [benchmarkSource]
     (.collectiveBenchmark facts.benchmark.citation) facts.benchmark.qualifies]

def Facts.commercialRules (facts : Facts) : List (Branch Effect) :=
  let inSection : Guard := .deny facts.excludedArea
  let listed : List (String × String × String × Guard) := [
    ("trader-counterpart", traderSource, "Unternehmer", facts.traderCounterpart),
    ("public-law-corporation-counterpart", corporationSource, "juristische Person des öffentlichen Rechts",
      facts.publicCorporationCounterpart),
    ("public-law-fund-counterpart", specialFundSource, "öffentlich-rechtliches Sondervermögen",
      facts.publicFundCounterpart)]
  (listed.map fun (id, source, partyKind, opponent) => facts.branch id [source]
    (.regime (s!"Verwendung gegenüber {partyKind} sperrt unmittelbar § 305 Abs. 2 und 3, § 308 Nr. 1 und 2 bis 9 sowie § 309"))
    (.all [inSection, opponent])) ++
  [facts.branch "indirect-307" [indirectSource]
    (.regime "§ 307 Abs. 1 und 2 kann auch bei den in § 308 Nr. 1 und 2 bis 9 und § 309 genannten Klauseltypen zur Unwirksamkeit führen")
    (.all [facts.channel .section307, facts.commercialCounterpart]),
   facts.branch "trade-customs-in-307" [customSource] (.mustConsider .tradeCustoms)
     (.all [facts.channel .section307, facts.commercialCounterpart]),
   facts.branch "complete-vob-b" [vobSource]
     (.regime "Einzelinhaltskontrolle nach § 307 Abs. 1 und 2 und § 308 Nr. 1a und 1b wegen vollständig und unverändert einbezogener VOB/B gesperrt")
     (.all [inSection, facts.vobException])]

def Facts.sizeRules (facts : Facts) (side : FinanceSide) (sideId : String) : List (Branch Effect) :=
  let size := side.activity.size
  let year := facts.finance.conclusionYear
  let trader := side.party.isRole .entrepreneur side.id [largeSource]
  let applies : Guard := .all [.deny facts.excludedArea, facts.finance.listed, trader]
  facts.branch ("large-entrepreneur-" ++ sideId) [largeSource]
    (.isLarge side.id) (.all [applies, size.large side.id year]) ::
  [Metric.employees, .revenue, .balanceSheet].map fun metric =>
    facts.branch ("size-" ++ metric.source ++ "-" ++ sideId) [metric.source]
      (.sizeCriterion side.id metric) (.all [applies, size.overBoth side.id year metric])

def Facts.institutionRules (facts : Facts) (side other : FinanceSide) (sideId : String) : List (Branch Effect) :=
  let sources := financeSource :: institutionSource :: side.party.institution.source.toList
  let title := side.party.institution.label
  let inSection : Guard := .deny facts.excludedArea
  [facts.branch ("institution-provider-" ++ sideId) sources
    (.regime ("Finanzbereichsausnahme für § 307 und § 308 Nr. 1a und 1b durch " ++ title ++ " als Leistungserbringer"))
      (.all [inSection, facts.institutionAsProvider side other]),
   facts.branch ("institution-customer-" ++ sideId) sources
    (.regime ("Finanzbereichsausnahme für § 307 und § 308 Nr. 1a und 1b durch " ++ title ++ " auf Kundenseite"))
      (.all [inSection, facts.institutionAsCustomer other side])]

def Facts.financeRules (facts : Facts) : List (Branch Effect) :=
  let inSection : Guard := .deny facts.excludedArea
  let user := facts.financeUser
  let counterpart := facts.financeCounterpart
  [facts.branch "financial-kind" (financeSource :: facts.finance.kind.source.toList)
     (.regime (facts.finance.kind.label ++ " ist ein Geschäft nach § 310 Abs. 1a Satz 2")) (.all [inSection, facts.finance.listed]),
   facts.branch "same-financial-business" [financeSource, sameBusinessSource]
     (.regime "Finanzbereichsausnahme für § 307 und § 308 Nr. 1a und 1b bei befugtem Erbringen derselben Geschäftsart")
     (.all [inSection, facts.sameFinance]),
   facts.branch "large-financial-business" [financeSource, largeBusinessSource]
     (.regime "Finanzbereichsausnahme für § 307 und § 308 Nr. 1a und 1b bei einem großen Unternehmer mit Erbringungsbefugnis für ein Kataloggeschäft")
     (.all [inSection, facts.largeFinance])] ++
  facts.sizeRules user "user" ++ facts.sizeRules counterpart "counterpart" ++
  facts.institutionRules user counterpart "user" ++ facts.institutionRules counterpart user "counterpart"

def Facts.utilityRules (facts : Facts) : List (Branch Effect) :=
  let inSection : Guard := .deny facts.excludedArea
  [facts.branch "special-utility-customer" [utilitySource]
     (.regime ("Ausnahme von §§ 308 und 309 bei " ++ facts.utility.kind.label ++ " im geprüften Umfang"))
     (.all [inSection, facts.utility.route false]),
   facts.branch "wastewater-corresponding-application" [wastewaterSource, utilitySource]
     (.regime "Entsprechende Ausnahme von §§ 308 und 309 bei Abwasserentsorgung im geprüften Umfang")
     (.all [inSection, facts.utility.route true])]

def Facts.consumerRules (facts : Facts) : List (Branch Effect) :=
  let inSection : Guard := .deny facts.excludedArea
  let reach : List (String × String × Guard) := [
    ("§ 305c Abs. 2", onceInterpretationSource, facts.channel .entireSection),
    ("§ 306", onceConsequencesSource, facts.channel .entireSection),
    ("§ 307", onceReviewSource, facts.channel .section307),
    ("§ 308 Nr. 1a und 1b", onceReviewSource, facts.channel .directPayment308),
    ("§ 308 Nr. 1 und 2 bis 9", onceReviewSource, facts.channel .directOther308),
    ("§ 309", onceReviewSource, facts.channel .direct309),
    ("Art. 46b EGBGB", onceConflictLawSource, facts.channel .entireSection)]
  [facts.branch "consumer-contract" [consumerSource]
     (.regime "Unternehmer und Verbraucher haben in den bezeichneten Vertragsrollen einen Verbrauchervertrag geschlossen")
     (.all [inSection, facts.consumerContract]),
   facts.branch "attribution-to-user" [attributionSource, introductionSource]
     (.legalAttribution facts.terms.contract.termsUser) (.all [inSection, facts.attribution, facts.userEntrepreneur]),
   facts.branch "attribution-to-counterpart" [attributionSource, introductionSource]
     (.legalAttribution facts.terms.contract.counterpart) (.all [inSection, facts.attribution, facts.userConsumer]),
   facts.branch "own-consumer-introduction" [introductionSource]
     (.regime "Einführen durch den Verbraucher sperrt die gesetzliche Zurechnung des Stellens zum Unternehmer")
     (.all [inSection, facts.consumerContract, facts.introduction]),
   facts.branch "formation-circumstances-in-307" [circumstancesSource] (.mustConsider .formationCircumstances)
     (.all [facts.channel .section307, facts.consumerContract])] ++
  reach.mapIdx (fun index (label, source, channel) =>
    facts.branch ("single-use-" ++ toString (index + 1)) [source] (.oneUseReach label) (.all [channel, facts.singleUse]))

def Facts.rules (facts : Facts) : List (Branch Effect) :=
  facts.channelRules ++ facts.areaRules ++ facts.commercialRules ++ facts.financeRules ++
    facts.utilityRules ++ facts.consumerRules

def Facts.hasFinding (facts : Facts) (id : String) : Bool :=
  facts.rules.any fun rule => rule.id == id && rule.supported

def Facts.openFinding (facts : Facts) (id : String) : Bool :=
  facts.rules.any fun rule => rule.id == id && !rule.supported && !rule.guard.established false

theorem direct_309_semantics (facts : Facts) :
    (facts.channel .direct309).established = true ↔ facts.base.Holds true ∧
      facts.excludedArea.Holds false ∧ facts.commercialCounterpart.Holds false ∧ facts.utilityException.Holds false :=
  Guard.established_iff _ _

theorem scope_307_semantics (facts : Facts) :
    (facts.channel .section307).established = true ↔ facts.base.Holds true ∧
      facts.excludedArea.Holds false ∧ facts.vobException.Holds false ∧ facts.financeException.Holds false :=
  Guard.established_iff _ _

theorem two_same_metrics_in_both_years (size : Size) (subject : String) (year : Option Nat) :
    (size.large subject year).established = true ↔
      ((size.overBoth subject year .employees).Holds true ∧ (size.overBoth subject year .revenue).Holds true) ∨
      ((size.overBoth subject year .employees).Holds true ∧ (size.overBoth subject year .balanceSheet).Holds true) ∨
      ((size.overBoth subject year .revenue).Holds true ∧ (size.overBoth subject year .balanceSheet).Holds true) :=
  Guard.established_iff _ _

namespace Examples

def trader : Party := ⟨.entrepreneur, .neither, .other⟩
def consumer : Party := ⟨.consumer, .neither, .other⟩

def base : Facts := {
  terms := { StandardTermsReview.Examples.cleanerTerms with scope := { normApplicable := .yes } }
  area := .ordinary
  user := trader
  counterpart := consumer
  vob := ⟨.no, .no, .no, .no⟩
  finance := { kind := .outside }
  utility := { kind := .outside }
  consumerTerms := ⟨.no, .no, .no⟩
  assessment := ⟨.yes, .yes, .yes⟩
  benchmark := { kind := .other } }

def commercial : Facts := { base with
  counterpart := trader
  terms := { base.terms with externalEntry := StandardTerms.Examples.externalAccepted.externalEntry } }

def publicCorporation : Facts := { commercial with counterpart := ⟨.other, .corporation, .other⟩ }
def publicFund : Facts := { commercial with counterpart := ⟨.other, .specialFund, .other⟩ }

def exactVOB : Facts := { commercial with vob := ⟨.yes, .yes, .yes, .yes⟩ }
def alternativeVOB (tests : VOB) : Facts := { commercial with vob := tests }

def provider : FinancialParty := ⟨.yes, .yes, .no, .no, .no, {}⟩
def sameRecipient : FinancialParty := ⟨.no, .no, .yes, .yes, .no, {}⟩
def differentRecipient : FinancialParty := { sameRecipient with canProvideSameKindAtSeatOrBranch := .no }

def sameFinance (kind : FinanceKind) : Facts := { commercial with
  finance := ⟨kind, some 2026, provider, sameRecipient⟩ }

def rolesReversed : Facts := { commercial with finance := ⟨.banking, some 2026, sameRecipient, provider⟩ }

def metrics (year : Nat) : YearMetrics := ⟨year, some 1000, some 5_000_000_001, some 4_300_000_001⟩

def sizeOf (employees turnover assets : Nat) : Size :=
  ⟨some ⟨2024, some employees, some turnover, some assets⟩,
   some ⟨2025, some employees, some turnover, some assets⟩⟩

def largeFinance (size : Size) : Facts := { commercial with
  finance := ⟨.banking, some 2026, provider, { differentRecipient with size }⟩ }

def largeAll : Facts := largeFinance (sizeOf 1000 5_000_000_001 4_300_000_001)
def exactEmployee : Facts := largeFinance (sizeOf 1000 5_000_000_001 4_300_000_000)
def belowEmployee : Facts := largeFinance (sizeOf 999 5_000_000_001 4_300_000_000)
def exactRevenue : Facts := largeFinance (sizeOf 1000 5_000_000_000 4_300_000_000)
def aboveAssets : Facts := largeFinance (sizeOf 1000 5_000_000_000 4_300_000_001)
def missingYear : Facts := largeFinance ⟨some (metrics 2023), some (metrics 2025)⟩
def splitMetrics : Facts := largeFinance
  ⟨some { (metrics 2024) with balanceSheetInCents := some 4_300_000_000 },
   some { (metrics 2025) with averageEmployeesInQuarters := some 999 }⟩

def institutionalParty (institution : Institution) : Party := ⟨.other, .unknown, institution⟩

def institutionalParticipant (providing : Evidence) : FinancialParty :=
  ⟨providing, .no, .no, .no, .yes, {}⟩

def institutionCustomer (institution : Institution) : Facts := { commercial with
  counterpart := institutionalParty institution
  finance := ⟨.banking, some 2026, provider, institutionalParticipant .no⟩ }

def institutionProvider : Facts := { commercial with
  user := institutionalParty .bundesbank
  finance := ⟨.banking, some 2026, institutionalParticipant .yes, sameRecipient⟩ }

def institutionUserAsCustomer : Facts := { commercial with
  user := institutionalParty .kfw
  finance := ⟨.banking, some 2026, institutionalParticipant .no, provider⟩ }

def institutionPair : Facts := { institutionProvider with
  counterpart := institutionalParty .ecb
  finance := { institutionProvider.finance with counterpart := institutionalParticipant .no } }

def institutionUnqualifiedPartner : Facts := { institutionProvider with
  counterpart := consumer
  finance := { institutionProvider.finance with counterpart := differentRecipient } }

def institutionOutside : Facts := { institutionProvider with
  finance := { institutionProvider.finance with kind := .outside } }

def utilities (kind : UtilityKind) (notAdverse : Evidence) : Facts := { base with
  utility := ⟨kind, .yes, .yes, notAdverse⟩ }

def attributed : Facts := { base with terms := { base.terms with
  term := { base.terms.term with suppliedByUserAtConclusion := .unknown } } }

def introduction (introduced : Evidence) : Facts := { attributed with
  consumerTerms := { attributed.consumerTerms with introducedByConsumer := introduced } }

def consumerIsSelectedUser : Facts := { attributed with user := consumer, counterpart := trader }

def single (noInfluence : Evidence) : Facts := { base with
  terms := { base.terms with
    term := { base.terms.term with intendedForMultipleContracts := .no }
    externalEntry := StandardTerms.Examples.oneUseConsumer.externalEntry }
  consumerTerms := ⟨.no, .yes, noInfluence⟩ }

def singlePlanDisputed : Facts := { (single .yes) with terms := base.terms }

def atArea (value : Area) : Facts := { base with area := value }

def employment : Facts := { base with area := .employment, terms := commercial.terms }

def withBenchmark (kind : CollectiveBenchmark) (related : Evidence) : Facts := { base with
  benchmark := ⟨kind, "Synthetische Kollektivregelung, Fassung 1, Abschnitt A", related⟩ }

def reviewFor (facts : Facts) : StandardTermsReview.Facts := { StandardTermsReview.Examples.unfair with
  terms := facts.terms }

def strictReviewFor (facts : Facts) : StandardTermsStrictReview.Facts :=
  { (StandardTermsStrictReview.Examples.price .below .no) with priorReview := reviewFor facts }

def splitPiece (facts : Facts) (separable : Evidence) : Facts := { facts with
  terms := { facts.terms with term := { facts.terms.term with portion := .part "Fristteil" separable } } }

end Examples

open Examples

theorem commercial_channels_separate :
    (commercial.channel .regularInclusion).established false = true ∧
    (commercial.channel .section307).established = true ∧
    (commercial.channel .directPayment308).established = true ∧
    (commercial.channel .directOther308).established false = true ∧
    (commercial.channel .direct309).established false = true := by decide

theorem public_counterparts_separately_grounded :
    publicCorporation.hasFinding "public-law-corporation-counterpart" = true ∧
    publicFund.hasFinding "public-law-fund-counterpart" = true ∧
    (base.channel .direct309).established = true := by decide

theorem full_vob_blocks_only_designated_review :
    (exactVOB.channel .entireSection).established = true ∧
    exactVOB.hasFinding "complete-vob-b" = true ∧
    (exactVOB.channel .section307).established false = true ∧
    (exactVOB.channel .directPayment308).established false = true ∧
    ((alternativeVOB ⟨.yes, .yes, .yes, .no⟩).channel .section307).established = true ∧
    (alternativeVOB ⟨.yes, .unknown, .yes, .yes⟩).openFinding "section-307-available" = true := by decide

theorem qualified_finance_routes_separate :
    (sameFinance .ancillaryInvestment).hasFinding "same-financial-business" = true ∧
    rolesReversed.hasFinding "same-financial-business" = true ∧
    largeAll.hasFinding "large-financial-business" = true ∧
    (largeAll.channel .directOther308).established false = true ∧
    ((sameFinance .outside).channel .section307).established = true := by decide

theorem all_financial_kinds_have_source_witnesses :
    ([FinanceKind.banking, .financialServices, .investment, .ancillaryInvestment, .payment,
      .capitalManagement20_2, .capitalManagement20_3, .exchange, .exchangeOperator].all
      fun kind => (sameFinance kind).hasFinding "financial-kind") = true := by decide

theorem thresholds_years_and_missing_values :
    exactEmployee.largeFinance.established = true ∧
    belowEmployee.largeFinance.established false = true ∧
    exactRevenue.largeFinance.established false = true ∧
    aboveAssets.largeFinance.established = true ∧
    splitMetrics.largeFinance.established false = true ∧
    missingYear.openFinding "large-financial-business" = true := by decide

theorem institutional_routes_in_both_contract_roles :
    institutionProvider.hasFinding "institution-provider-user" = true ∧
    institutionUserAsCustomer.hasFinding "institution-customer-user" = true ∧
    institutionPair.hasFinding "institution-provider-user" = true ∧
    institutionUnqualifiedPartner.institutionFinance.established false = true ∧
    institutionOutside.financeException.established false = true := by decide

theorem all_named_institution_routes_have_source_witnesses :
    ([Institution.bundesbank, .kfw, .publicDebt, .resolutionAuthority, .worldBank, .imf,
      .ecb, .eeaNationalCentralBank, .ukNationalCentralBank, .eib, .comparable].all
      fun kind => (institutionCustomer kind).hasFinding "institution-customer-counterpart") = true := by decide

theorem utility_keeps_307_and_does_not_replace_tariff_comparison :
    ((utilities .electricity .yes).channel .section307).established = true ∧
    ((utilities .electricity .yes).channel .directPayment308).established false = true ∧
    ((utilities .wastewater .yes).channel .directOther308).established false = true ∧
    ((utilities .water .yes).channel .direct309).established false = true ∧
    ((utilities .gas .no).channel .direct309).established = true ∧
    (utilities .districtHeat .unknown).openFinding "direct-309-available" = true := by decide

theorem consumer_attribution_is_directional_and_defeasible :
    attributed.withSectionScope.term.suppliedByUserAtConclusion = .yes ∧
    (introduction .yes).withSectionScope.term.suppliedByUserAtConclusion = .unknown ∧
    (introduction .unknown).openFinding "attribution-to-user" = true ∧
    consumerIsSelectedUser.hasFinding "attribution-to-counterpart" = true := by decide

theorem single_use_only_extends_designated_rules :
    ((single .yes).withSectionScope.protectedFor .interpretation).established = true ∧
    ((single .yes).withSectionScope.protectedFor .surprise).established false = true ∧
    (single .yes).hasFinding "single-use-7" = true ∧
    (single .no).hasFinding "single-use-1" = false ∧
    (single .unknown).openFinding "single-use-1" = true ∧
    singlePlanDisputed.openFinding "single-use-1" = true := by decide

theorem employment_distinguishes_section_and_incorporation :
    (employment.channel .entireSection).established = true ∧
    (employment.channel .regularInclusion).established false = true ∧
    employment.hasFinding "employment" = true := by decide

theorem excluded_areas_distinct_from_collective_benchmark :
    (Area.exclusions.all fun (value, _) => ((atArea value).channel .entireSection).established false) = true ∧
    (withBenchmark .wageAgreement .yes).hasFinding "collective-legal-benchmark" = true ∧
    (withBenchmark .worksAgreement .yes).hasFinding "collective-legal-benchmark" = true ∧
    (withBenchmark .serviceAgreement .yes).hasFinding "collective-legal-benchmark" = true := by decide

theorem valuation_requirements_delay_the_adapter :
    let noCustom : Facts := { commercial with assessment := { commercial.assessment with tradeCustomsConsidered := .no } }
    let noCircumstances : Facts := { base with assessment := { base.assessment with formationCircumstancesConsidered := .no } }
    let labourOpen : Facts := { employment with assessment := { employment.assessment with employmentSpecificsConsidered := .unknown } }
    (noCustom.withReviewScope (reviewFor noCustom)).any (fun review => review.scope310.section307 == .unknown) = true ∧
    (noCircumstances.withReviewScope (reviewFor noCircumstances)).any
      (fun review => review.scope310.section307 == .unknown) = true ∧
    (labourOpen.withStrictScope (strictReviewFor labourOpen)).any
      (fun review => review.scope309.directlyApplicable == .unknown) = true := by decide

theorem linked_307_still_works_while_direct_309_is_blocked :
    (commercial.withStrictScope (strictReviewFor commercial)).any (fun review =>
      review.priorReview.hasFinding "307-unfair-disadvantage" && !review.anyInvalidity) = true ∧
    (base.withStrictScope (strictReviewFor base)).any (·.anyInvalidity) = true ∧
    (exactVOB.withStrictScope (strictReviewFor exactVOB)).any (fun review =>
      !review.priorReview.anyInvalidity && !review.anyInvalidity) = true := by decide

theorem adapter_rejects_conflicting_portion_evidence :
    ((splitPiece base .yes).withReviewScope (reviewFor (splitPiece base .no))).isNone = true := by decide

theorem adapter_preserves_the_review_record :
    let original := reviewFor base
    let reviewed := { original with terms := { original.terms with contract := {
      original.terms.contract with establishedApartFromTerms := .no } } }
    (base.withReviewScope reviewed).any
      (fun result => result.terms.contract.establishedApartFromTerms == .no) = true := by decide

private def exampleCase (id description : String) (facts : Facts) (link : Bool := false)
    (issues : List String := []) : PackageCase :=
  let edges := if link then
    ((facts.withStrictScope (strictReviewFor facts)).map fun review =>
      (review.priorReview.rules.map (·.map StandardTermsReview.Effect.render)) ++
        (review.rules.map (·.map StandardTermsStrictReview.Effect.render))).getD [] else []
  ⟨id, description, facts.rules.map (·.map Effect.render) ++ edges, some facts.terms.asOf, [], issues⟩

private def financialCases : List PackageCase :=
  ([ ("banking", FinanceKind.banking), ("financial-services", .financialServices), ("investment", .investment),
    ("ancillary", .ancillaryInvestment), ("payment", .payment), ("capital-2", .capitalManagement20_2),
    ("capital-3", .capitalManagement20_3), ("exchange", .exchange), ("exchange-operator", .exchangeOperator)
  ] : List (String × FinanceKind)).map fun (id, kind) => exampleCase ("S310-finance-" ++ id)
    (kind.label ++ ". Vertragstypische Leistung durch einen zur gewerbsmäßigen Tätigkeit befugten Unternehmer. Gegenpartei kann Geschäfte derselben Art am Standort rechtmäßig gewerbsmäßig erbringen.")
    (sameFinance kind)

private def institutionalCases : List PackageCase :=
  ([ ("bundesbank", Institution.bundesbank), ("kfw", .kfw), ("public-debt", .publicDebt),
    ("resolution", .resolutionAuthority), ("world-bank", .worldBank), ("imf", .imf), ("ecb", .ecb),
    ("eea-bank", .eeaNationalCentralBank), ("uk-bank", .ukNationalCentralBank),
    ("eib", .eib), ("comparable", .comparable) ] : List (String × Institution)).map fun (id, institution) =>
    exampleCase ("S310-institution-" ++ id)
      (institution.label ++ " als Kunde eines qualifizierten Erbringers. Konkrete Finanztransaktion liegt nach der Fallfeststellung im zulässigen Aufgabenbereich.")
      (institutionCustomer institution)

private def utilityCases : List PackageCase :=
  ([ ("electricity", UtilityKind.electricity), ("gas", .gas), ("heat", .districtHeat), ("water", .water),
    ("wastewater", .wastewater) ] : List (String × UtilityKind)).map fun (id, kind) => exampleCase ("S310-utility-" ++ id)
    (kind.label ++ ". Netzvertrag mit Sonderabnehmer und rechtlich festgestellter fehlender Nachteilsabweichung im geprüften Teil.")
    (utilities kind .yes)

private def areaCases : List PackageCase := Area.exclusions.map fun (area, source) =>
  exampleCase ("S310-" ++ source) (area.label ++ ". Unmittelbarer Anwendungsbereich des AGB-Abschnitts.") (atArea area)

def package : Package := ⟨"standard-terms-scope", "§ 310 BGB – Anwendungsbereich der AGB-Vorschriften",
  [exampleCase "S310-consumer" "Unternehmer als Verwender und Verbraucher als Gegenpartei. Verbund mit § 307 und § 309." base true,
   exampleCase "S310-commercial" "Unternehmer als Gegenpartei. Gesonderte Einbeziehung und Würdigung von Handelsbräuchen belegt." commercial true,
   exampleCase "S310-commercial-customs-open" "Materielle §-307-Prüfung bei Unternehmern. Würdigung der Handelsbräuche ist noch nicht festgestellt."
     { commercial with assessment := { commercial.assessment with tradeCustomsConsidered := .unknown } } true,
   exampleCase "S310-public-corporation" "Allgemeine Geschäftsbedingung gegenüber einer juristischen Person des öffentlichen Rechts." publicCorporation,
   exampleCase "S310-public-fund" "Allgemeine Geschäftsbedingung gegenüber einem öffentlich-rechtlichen Sondervermögen." publicFund,
   exampleCase "S310-vob-complete" "Einzelbestimmung der vollständig und unverändert einbezogenen, bei Vertragsschluss geltenden VOB/B im Unternehmerverkehr." exactVOB true,
   exampleCase "S310-vob-changed" "Eine inhaltliche Abweichung vom Gesamtregelwerk der VOB/B ist festgestellt."
     (alternativeVOB ⟨.yes, .yes, .yes, .no⟩),
   exampleCase "S310-vob-incomplete" "Die VOB/B ist nur in Teilen einbezogen." (alternativeVOB ⟨.yes, .yes, .no, .yes⟩),
   exampleCase "S310-vob-other-term" "Inhaltskontrolle einer anderen Vertragsbestimmung bei im Übrigen vollständiger VOB/B."
     (alternativeVOB ⟨.no, .yes, .yes, .yes⟩),
   exampleCase "S310-vob-version-open" "Maßgebliche Fassung der VOB/B am Vertragsschluss ist offen."
     (alternativeVOB ⟨.yes, .unknown, .yes, .yes⟩),
   exampleCase "S310-finance-roles-reversed" "Der AGB-Empfänger erbringt die vertragstypische Leistung. Der Verwender könnte sie für diese Geschäftsart ebenfalls rechtmäßig gewerbsmäßig erbringen." rolesReversed,
   exampleCase "S310-finance-outside" "Eine an sich zulässige Geschäftstätigkeit betrifft keinen Gegenstand des § 310 Abs. 1a Satz 2." (sameFinance .outside),
   exampleCase "S310-finance-not-lawful" "Die gewerbsmäßige Erbringung des Bankgeschäfts ist für den Leistungserbringer rechtswidrig."
     { (sameFinance .banking) with finance := { (sameFinance .banking).finance with
       user := { provider with provisionLawfulAndCommercial := .no } } },
   exampleCase "S310-finance-large-all" "Vertragsschluss 2026. Gegenpartei im Jahr 2024 und 2025 jeweils 250 Beschäftigte, 50.000.000,01 EUR Umsatzerlöse und 43.000.000,01 EUR Bilanzsumme. Erbringung eines anderen Kataloggeschäfts ist zulässig." largeAll,
   exampleCase "S310-finance-250" "Genau 250 Beschäftigte und über 50 Mio. EUR Umsatz in beiden Vorjahren. Genau 43 Mio. EUR Bilanzsumme." exactEmployee,
   exampleCase "S310-finance-below-250" "Nur 249,75 Beschäftigte im Jahresdurchschnitt. Umsatz jeweils knapp über der Schwelle, Bilanzsumme jeweils genau 43 Mio. EUR." belowEmployee,
   exampleCase "S310-finance-50-million" "250 Beschäftigte und genau 50 Mio. EUR Umsatz sowie genau 43 Mio. EUR Bilanzsumme in beiden Vorjahren." exactRevenue,
   exampleCase "S310-finance-assets-above" "250 Beschäftigte, genau 50 Mio. EUR Umsatz und knapp über 43 Mio. EUR Bilanzsumme in beiden Vorjahren." aboveAssets,
   exampleCase "S310-finance-different-criteria" "Zwei Merkmale im Jahr 2024 und zwei im Jahr 2025, nur eines der Merkmale in beiden Jahren." splitMetrics,
   exampleCase "S310-finance-year-missing" "Vertragsschluss 2026. Daten aus 2023 und 2025 belegt, das gesetzlich maßgebliche Vorjahr 2024 bleibt offen." missingYear,
   exampleCase "S310-finance-capability-open" "Finanzgeschäft und Großunternehmereigenschaft belegt. Zuständiger Sitz oder Niederlassung und Befugnis zum Erbringen eines Kataloggeschäfts offen."
     { largeAll with finance := { largeAll.finance with counterpart := { largeAll.finance.counterpart with
       canProvideListedKindAtSeatOrBranch := .unknown } } },
   exampleCase "S310-institution-provider" "Bundesbank als Erbringer im Aufgabenbereich. Gegenpartei darf dieselbe Finanzleistung rechtmäßig gewerbsmäßig erbringen." institutionProvider,
   exampleCase "S310-institution-user-customer" "KfW als AGB-Verwender und Kunde, der Empfänger als Finanzleistungserbringer." institutionUserAsCustomer,
   exampleCase "S310-institution-pair" "Bundesbank und EZB schließen ein zulässiges Bankgeschäft im jeweiligen Aufgabenbereich." institutionPair,
   exampleCase "S310-institution-no-peer" "Bundesbank als Leistungserbringerin. Der nicht qualifizierte private Kunde fällt in keinen der Tatbestände des Absatzes 1a." institutionUnqualifiedPartner,
   exampleCase "S310-institution-public-task-open" "Befugnis zur konkreten Finanztransaktion innerhalb der öffentlichen Aufgaben ist noch offen."
     { institutionProvider with finance := { institutionProvider.finance with user := {
       institutionProvider.finance.user with permittedPublicFunction := .unknown } } },
   exampleCase "S310-utility-adverse" "Die Gasversorgung des Sonderabnehmers weicht im geprüften Teil nachteilig von der Vergleichsverordnung ab." (utilities .gas .no),
   exampleCase "S310-utility-adverse-open" "Ob die verlangte Fernwärmeklausel dem Sonderabnehmer ungünstiger ist, bleibt offen." (utilities .districtHeat .unknown),
   exampleCase "S310-utility-tariff-customer" "Wasserversorgung eines Tarifkunden, keine Versorgung eines Sonderabnehmers."
     { base with utility := ⟨.water, .yes, .no, .yes⟩ },
   exampleCase "S310-attribution" "AGB zum Vertrag, nicht durch den Verbraucher eingeführt. Tatsächlicher Zeitpunkt oder Urheber des Stellens offen." attributed,
   exampleCase "S310-attribution-other-side" "Der ausgewählte Verwender ist Verbraucher. Gesetzliche Zurechnung des Stellens zur anderen Vertragspartei bei belegter Rückausnahmefreiheit." consumerIsSelectedUser,
   exampleCase "S310-consumer-introduced" "Die Vertragsbedingungen wurden vom Verbraucher eingeführt." (introduction .yes),
   exampleCase "S310-consumer-introduction-open" "Ob der Verbraucher die Mehrfachbedingungen eingeführt hat, bleibt offen." (introduction .unknown),
   exampleCase "S310-consumer-introduction-disputed" "Belege zum Einführen durch den Verbraucher widersprechen sich." (introduction .disputed),
   exampleCase "S310-single-use" "Nur einmalig geplante, vorformulierte Bedingung. Der Verbraucher konnte gerade deshalb keinen Einfluss nehmen." (single .yes) true,
   exampleCase "S310-single-use-influence" "Verbraucher konnte auf die Einmalbedingung Einfluss nehmen." (single .no),
   exampleCase "S310-single-use-influence-open" "Einmalige Vorformulierung steht fest. Fehlende Einflussmöglichkeit wegen Vorformulierung ist offen." (single .unknown),
   exampleCase "S310-single-use-plan-disputed" "Der konkrete Verwendungsplan ist zugleich als einmalig und als Mehrfachgebrauch erfasst." singlePlanDisputed,
   exampleCase "S310-consumer-circumstances-open" "Eine §-307-Wertung im Verbrauchervertrag liegt vor, ihre Würdigung der Abschlussumstände ist offen."
     { base with assessment := { base.assessment with formationCircumstancesConsidered := .unknown } } true,
   exampleCase "S310-employment" "Arbeitsvertrag. AGB werden über einen gesondert beurteilten Einbeziehungsweg geprüft. Arbeitsrechtliche Besonderheiten sind gewürdigt." employment true,
   exampleCase "S310-employment-open" "Arbeitsvertrag. Die angemessene Würdigung der arbeitsrechtlichen Besonderheiten ist offen."
     { employment with assessment := { employment.assessment with employmentSpecificsConsidered := .unknown } } true,
   exampleCase "S310-benchmark-wage" "Ein eindeutig festgestellter Tarifvertrag als Vergleichsmaßstab für eine andere Vertragsklausel." (withBenchmark .wageAgreement .yes),
   exampleCase "S310-benchmark-works" "Eine eindeutig festgestellte Betriebsvereinbarung als Vergleichsmaßstab für eine andere Vertragsklausel." (withBenchmark .worksAgreement .yes),
   exampleCase "S310-benchmark-service" "Eine eindeutig festgestellte Dienstvereinbarung als Vergleichsmaßstab für eine andere Vertragsklausel." (withBenchmark .serviceAgreement .yes),
   exampleCase "S310-benchmark-open" "Bezug der Kollektivvereinbarung zur konkret geprüften Klausel bleibt offen." (withBenchmark .wageAgreement .unknown),
   exampleCase "S310-time-before-conclusion" "Der bezeichnete Vertragsschluss liegt nach dem Bewertungszeitpunkt."
     { base with terms := { base.terms with asOf := 9 } },
   exampleCase "S310-area-open" "Eingrenzung des Vertrags auf einen nach § 310 Abs. 4 ausgeschlossenen Sachbereich bleibt offen." (atArea .unknown)] ++
  financialCases ++ institutionalCases ++ utilityCases ++ areaCases⟩

end GermanLegalLean.BGB.StandardTermsScope
