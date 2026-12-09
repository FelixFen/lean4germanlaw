import GermanLegalLean.Statutes.BGB.ConsumerLoanPrecontractInformation

namespace GermanLegalLean.BGB.ConsumerLoanTying

open AvoidanceGrounds (Moment Observation)
open ConsumerLoanScope (Assessment)
open ConsumerLoanPrecontractInformation (observedConclusion)
open LoanObligations (LoanRef)

abbrev prohibitionSource := "bgb.492a.1.1.no-tied-acquisition-of-financial-products"
abbrev standaloneSource := "bgb.492a.1.2.standalone-availability-even-on-different-terms"
abbrev invalidLinkedSource := "bgb.492a.2.1.invalidity-of-prohibited-linked-transaction"
abbrev unaffectedLoanSource := "bgb.492a.2.1.loan-validity-is-unaffected-by-this-invalidity"
abbrev mortgageActorsSource := "bgb.492b.1.borrower-and-family-for-mortgage-credit"
abbrev mortgageAccountSource := "bgb.492b.1.1.mortgage-payment-or-savings-account"
abbrev mortgageRepaySource := "bgb.492b.1.1a.mortgage-account-serves-repayment"
abbrev mortgageFundSource := "bgb.492b.1.1b.mortgage-account-funds-grant"
abbrev mortgageSecuritySource := "bgb.492b.1.1c.mortgage-account-secures-default"
abbrev investmentSource := "bgb.492b.1.2.investment-or-private-pension-product"
abbrev retirementSource := "bgb.492b.1.2a.primarily-contractual-retirement-income"
abbrev investmentPurposeSource := "bgb.492b.1.2b.additional-security-or-capital-accumulation"
abbrev sharedValueSource := "bgb.492b.1.3.shared-value-credit-with-capital-based-on-repayment-date-value"
abbrev generalAccountSource := "bgb.492b.1a.general-loan-borrowers-account-only"
abbrev generalRepaySource := "bgb.492b.1a.1.general-account-serves-repayment"
abbrev generalFundSource := "bgb.492b.1a.2.general-account-funds-grant"
abbrev generalSecuritySource := "bgb.492b.1a.3.general-account-secures-default"
abbrev insuranceSource := "bgb.492b.2.relevant-insurance-with-freedom-to-choose-provider"
abbrev authorizationSource := "bgb.492b.3.actual-supervisory-approval-for-product-and-coupling"

private def fact (src label : String) (evidence : Evidence) : Guard := .fact label evidence [src]

inductive Acquirer where
  | borrower (person : String)
  | family (person : String) (qualifiesAsFamily : Evidence)
  | borrowerAndFamily (borrower : String) (other : String) (otherQualifies : Evidence)
  | otherThird (person : String) | unknown | disputed
  deriving Repr

def Acquirer.specified (a : Acquirer) (l : LoanRef) : Guard :=
  let src := prohibitionSource
  match a with
  | .borrower p => .check "Erwerber ist der konkret bezeichnete Darlehensnehmer" (p == l.borrower)
  | .family p _ | .otherThird p => .check "Dritter Erwerber ist bezeichnet und vom Darlehensnehmer verschieden"
      (!p.isEmpty && p != l.borrower && p != l.lender)
  | .borrowerAndFamily p q _ => .check "Darlehensnehmer und weiterer fest bestimmter Erwerber handeln gemeinsam"
      (p == l.borrower && !q.isEmpty && q != l.borrower && q != l.lender)
  | .unknown => fact src "Zum Erwerb verpflichtete Person" .unknown
  | .disputed => fact src "Zum Erwerb verpflichtete Person" .disputed

def Acquirer.mortgageActors (a : Acquirer) (l : LoanRef) : Guard :=
  let src := mortgageActorsSource
  .all [a.specified l, fact src "Zum Geschäft wird nur der Darlehensnehmer, ein Familienangehöriger oder werden beide gemeinsam verpflichtet"
    (match a with
      | .borrower _ => .yes | .family _ e | .borrowerAndFamily _ _ e => e
      | .otherThird _ => .no | .unknown => .unknown | .disputed => .disputed)]

def Acquirer.borrowerOnly (a : Acquirer) (l : LoanRef) (src : String) : Guard := .all [a.specified l,
  fact src "Die Bedingung trifft nur den konkreten Darlehensnehmer" (match a with
    | .borrower _ => .yes | .unknown => .unknown | .disputed => .disputed | _ => .no)]

def Acquirer.parties : Acquirer → Option (List String)
  | .borrower p | .family p _ | .otherThird p => some [p]
  | .borrowerAndFamily p q _ => some [p, q]
  | .unknown | .disputed => none

inductive AccountType where
  | payment | savings | other | unknown | disputed
  deriving Repr

inductive AccountAction where
  | openAccount | maintain | other | unknown | disputed
  deriving Repr

inductive CapitalPurpose where
  | repayOrService | enableFunding | additionalSecurityOnDefault | other | unknown | disputed
  deriving BEq, Repr

def CapitalPurpose.label : CapitalPurpose → String
  | .repayOrService => "Darlehen zurückzahlen oder bedienen"
  | .enableFunding => "für die Gewährung erforderliche Mittel bereitstellen"
  | .additionalSecurityOnDefault => "zusätzliche Sicherheit im Zahlungsausfall stellen"
  | .other => "anderer Zweck" | .unknown => "ungeklärter Zweck" | .disputed => "streitiger Zweck"

def CapitalPurpose.matching (p specific : CapitalPurpose) (src : String) : Guard :=
  fact src ("Nachgewiesener Zweck ist, das bezeichnete " ++ specific.label)
    (match p with | .unknown => .unknown | .disputed => .disputed | _ => if p == specific then .yes else .no)

def CapitalPurpose.statutory (p : CapitalPurpose) (src : String) : Guard :=
  .any [p.matching .repayOrService src, p.matching .enableFunding src, p.matching .additionalSecurityOnDefault src]

structure AccountTerms where
  kind : AccountType
  operation : AccountAction
  purpose : CapitalPurpose
  solelyAccumulationOfCapitalForThisPurpose : Evidence := .unknown
  intendedForThisLoan : Evidence := .unknown
  separatelyQualifiesAsRetirementInvestment : Evidence := .unknown
  deriving Repr

def AccountTerms.guard (a : AccountTerms) (mortgage : Bool) : Guard :=
  let src := if mortgage then mortgageAccountSource else generalAccountSource
  .all [fact src "Konkretes Produkt ist ein Zahlungs- oder Sparkonto" (match a.kind with
      | .payment | .savings => .yes | .other => .no | .unknown => .unknown | .disputed => .disputed),
    fact src "Das Konto soll eröffnet oder geführt werden" (match a.operation with
      | .openAccount | .maintain => .yes | .other => .no | .unknown => .unknown | .disputed => .disputed),
    fact src "Einziger Vertragszweck des Kontos ist Kapitalansammlung für diesen Zweck"
      a.solelyAccumulationOfCapitalForThisPurpose,
    fact src "Kapitalbindung betrifft gerade das bezeichnete Darlehen" a.intendedForThisLoan,
    (if mortgage then .deny (fact retirementSource
      "Sondertatbestand für vorrangig der Altersvorsorge dienendes Anlage- oder Rentenprodukt ist einschlägiger"
      a.separatelyQualifiesAsRetirementInvestment) else .top),
    a.purpose.statutory src]

inductive InvestmentType where
  | investment | privatePension | other | unknown | disputed
  deriving Repr

inductive InvestmentAction where
  | acquire | retain | other | unknown | disputed
  deriving Repr

structure RetirementTerms where
  kind : InvestmentType
  action : InvestmentAction
  purpose : CapitalPurpose
  primarilyProvidesRetirementIncomeByLawfulTerms : Evidence := .unknown
  productIsActuallyBoundToThisLoanPurpose : Evidence := .unknown
  deriving Repr

def RetirementTerms.classification (i : RetirementTerms) : Guard :=
  .all [fact investmentSource "Konkretes Produkt ist ein Anlageprodukt oder privates Rentenprodukt"
      (match i.kind with | .investment | .privatePension => .yes | .other => .no | .unknown => .unknown | .disputed => .disputed),
    fact retirementSource "Erkennbare vertragliche Hauptbestimmung ist das Ruhestandseinkommen"
      i.primarilyProvidesRetirementIncomeByLawfulTerms]

def RetirementTerms.guard (i : RetirementTerms) : Guard :=
  .all [i.classification,
    fact investmentSource "Produkt wird erworben oder behalten" (match i.action with
      | .acquire | .retain => .yes | .other => .no | .unknown => .unknown | .disputed => .disputed),
    fact investmentPurposeSource "Die gebildeten Mittel oder die zusätzliche Sicherheit sind gerade diesem Darlehen rechtlich zugeordnet"
      i.productIsActuallyBoundToThisLoanPurpose,
    i.purpose.statutory investmentPurposeSource]

structure SharedValueTerms where
  loanContract : String
  valuationProperty : String
  actuallyRequiresAnotherLoan : Evidence := .unknown
  legallyFixedPercentageOfPropertyValue : Evidence := .unknown
  usesValueAtRepaymentsOfCapital : Evidence := .unknown
  deriving Repr

def SharedValueTerms.guard (v : SharedValueTerms) (l : LoanRef) : Guard := .all [
  .check "Weiterer Kreditvertrag und Bewertungsimmobilie sind bezeichnet"
    (!v.loanContract.isEmpty && v.loanContract != l.loan && !v.valuationProperty.isEmpty),
  fact sharedValueSource "Es soll ein weiterer Darlehensvertrag abgeschlossen werden" v.actuallyRequiresAnotherLoan,
  fact sharedValueSource "Zurückzuzahlendes Kapital beruht auf vertraglich festgelegtem Prozentsatz des Immobilienwerts"
    v.legallyFixedPercentageOfPropertyValue,
  fact sharedValueSource "Gerade der Immobilienwert zum Zeitpunkt der Kapitalrückzahlung ist maßgeblich"
    v.usesValueAtRepaymentsOfCapital]

structure InsuranceTerms where
  relevantRisk : String
  insuredRiskIsRelevantToThisMortgage : Evidence := .unknown
  borrowerCanChooseOtherProviderWithEquivalentCover : Evidence := .unknown
  deriving Repr

def InsuranceTerms.guard (i : InsuranceTerms) : Guard := .all [
  .check "Das durch die Versicherung abgedeckte konkrete Risiko ist bezeichnet" (!i.relevantRisk.isEmpty),
  fact insuranceSource "Versicherung ist wegen des Darlehensrückzahlungsrisikos oder des Werts seiner Sicherheit einschlägig"
    i.insuredRiskIsRelevantToThisMortgage,
  fact insuranceSource "Darlehensnehmer kann die einschlägige Versicherung mit gleichwertiger Leistung bei einem anderen Anbieter abschließen"
    i.borrowerCanChooseOtherProviderWithEquivalentCover]

inductive ProductKind where
  | account (terms : AccountTerms)
  | accountWithRetirement (terms : AccountTerms) (retirement : RetirementTerms)
  | retirement (terms : RetirementTerms)
  | sharedValue (terms : SharedValueTerms)
  | insurance (terms : InsuranceTerms)
  | otherFinancial | outsideFinance | unknown | disputed
  deriving Repr

/-- Nr. 2 kann aus dem gleichen Produktprofil folgen. Der Beleg eines
    Altersvorsorgekontos allein entscheidet noch nichts über dessen Zweckbindung. -/
def AccountTerms.consistentWithRetirement (a : AccountTerms) (i : RetirementTerms) : Guard :=
  if a.separatelyQualifiesAsRetirementInvestment == .no && i.classification.established then
    fact retirementSource "Kontoeinordnung und vertragliches Altersvorsorgeprofil widersprechen sich" .disputed
  else .top

def ProductKind.financial (p : ProductKind) : Guard :=
  fact prohibitionSource "Bezeichnete weitere Leistung ist ein Finanzprodukt oder eine Finanzdienstleistung"
    (match p with | .outsideFinance => .no | .unknown => .unknown | .disputed => .disputed | _ => .yes)

structure RequiredProduct where
  id : String
  kind : ProductKind
  acquirer : Acquirer
  coveredAdditionalFinanceAcquisition : Evidence := .unknown
  deriving Repr

structure StandaloneOffer where
  reference : LoanRef
  lender : String
  id : String
  offeredAt : Observation
  availableToThisBorrowerForThisLoan : Evidence := .unknown
  independentlyAvailableWithoutFurtherAcquisition : Evidence := .unknown
  holdsAtTheAssessedTime : Evidence := .unknown
  deriving Repr

structure Link where
  loan : ConsumerLoanScope.Facts
  condition : String
  imposedAt : Observation
  product : RequiredProduct
  legallyAttributedToThisLender : Evidence := .unknown
  purchaseRequiredInTheLinkedProposal : Evidence := .unknown
  standaloneOffer : Assessment StandaloneOffer := .unknown
  deriving Repr

def Link.subject (l : Link) : String :=
  s!"{l.loan.context.subject}, Finanzprodukt oder Finanzdienstleistung {l.product.id}"

private def earlierOrEqual (first second : Observation) (src label : String) : Guard :=
  match first.when?, second.when? with
  | some a, some b => .check label (a.noLaterThan b)
  | _, _ => fact src label .unknown

def Link.modernEvent (l : Link) : Guard :=
  let src := prohibitionSource
  match l.imposedAt with
  | .occurred t => .check "Geprüfte Kopplungsbedingung wurde ab dem 20. November 2026 auferlegt"
      (ConsumerLoanScope.reformCutoff.noLaterThan t)
  | .absent => fact src "Auferlegen der Kopplungsbedingung in der maßgeblichen Fassung" .no
  | .unknown => fact src "Zeitpunkt des Auferlegens der Kopplungsbedingung" .unknown
  | .disputed => fact src "Zeitpunkt des Auferlegens der Kopplungsbedingung" .disputed

def Link.base (l : Link) : Guard := .all [
  l.loan.withinScope .bgb492a,
  .check "Bedingung und vom Darlehen unterscheidbares Zusatzprodukt sind bezeichnet"
    (!l.condition.isEmpty && !l.product.id.isEmpty && l.product.id != l.loan.context.reference.loan),
  l.imposedAt.seen l.loan.context.asOf "Festgestellte Finanzierungsofferte oder Abschlussbedingung" [prohibitionSource],
  l.modernEvent,
  (match l.loan.context.stage with
    | .concluded => earlierOrEqual l.imposedAt (observedConclusion l.loan.context) prohibitionSource
        "Bedingung wurde spätestens beim bezeichneten Darlehensabschluss auferlegt"
    | _ => .top),
  fact prohibitionSource "Festgestellte Bedingung ist dem bezeichneten Darlehensgeber rechtlich zuzuordnen"
    l.legallyAttributedToThisLender,
  l.product.acquirer.specified l.loan.context.reference,
  l.product.kind.financial,
  fact prohibitionSource "Das bezeichnete finanzielle Zusatzgeschäft stellt hier einen einzubeziehenden Erwerb oder Bindungsvorgang dar"
    l.product.coveredAdditionalFinanceAcquisition]

def StandaloneOffer.guard (o : StandaloneOffer) (l : Link) : Guard :=
  let c := l.loan.context
  let src := standaloneSource
  c.sameLoan o.reference src "Eigenständiges Kreditangebot" (.all [
    .check "Eigenständiges Angebot desselben Darlehensgebers ist bezeichnet"
      (!o.id.isEmpty && o.lender == c.reference.lender),
    o.offeredAt.seen c.asOf "Beleg einer konkreten Abschlussbereitschaft" [src],
    earlierOrEqual o.offeredAt l.imposedAt src "Eigenständige Abschlussmöglichkeit bestand spätestens zum geprüften Zeitpunkt",
    fact src "Abschlussmöglichkeit gilt genau für diesen Darlehensnehmer und dasselbe Darlehensvorhaben"
      o.availableToThisBorrowerForThisLoan,
    fact src "Abschluss bleibt tatsächlich möglich, ohne dass Darlehensnehmer oder Dritte das zusätzliche Produkt erwerben müssen"
      o.independentlyAvailableWithoutFurtherAcquisition,
    fact src "Eigenständige Abschlussmöglichkeit bestand am geprüften Zeitpunkt fort" o.holdsAtTheAssessedTime])

def Link.hasStandalone (l : Link) : Guard :=
  l.standaloneOffer.guard standaloneSource "Eigenständiger Kreditabschluss ohne den zusätzlichen Finanzprodukterwerb" (·.guard l)

def Link.tied (l : Link) : Guard := .all [l.base,
  fact prohibitionSource "Das konkret gekoppelte Angebot macht den Darlehensabschluss vom bezeichneten Erwerb abhängig"
    l.purchaseRequiredInTheLinkedProposal,
  .deny l.hasStandalone]

def Link.mortgageFinancing (l : Link) : Guard := .all [l.loan.withinScope .bgb492b, l.loan.immovable]

def Link.mortgageFamily (l : Link) : Guard := .all [l.mortgageFinancing,
  l.product.acquirer.mortgageActors l.loan.context.reference]

def Link.generalBorrower (l : Link) : Guard := .all [l.loan.withinScope .bgb492b, l.loan.general,
  l.product.acquirer.borrowerOnly l.loan.context.reference generalAccountSource]

def Link.accountEligibility (l : Link) (mortgage : Bool) : Guard :=
  let src := if mortgage then mortgageAccountSource else generalAccountSource
  let applicable := if mortgage then l.mortgageFamily else l.generalBorrower
  match l.product.kind with
  | .account terms => .all [applicable, terms.guard mortgage]
  | .accountWithRetirement terms retirement => .all [
      applicable, terms.consistentWithRetirement retirement, terms.guard mortgage,
      if mortgage then .deny retirement.classification else .top]
  | .unknown => .all [applicable, fact src "Kontotyp, Kontooperation und Zweckbindung" .unknown]
  | .disputed => .all [applicable, fact src "Kontotyp, Kontooperation und Zweckbindung" .disputed]
  | _ => .bottom

def Link.investmentEligibility (l : Link) : Guard :=
  match l.product.kind with
  | .retirement terms => .all [l.mortgageFamily, terms.guard]
  | .account terms =>
    let e := match terms.separatelyQualifiesAsRetirementInvestment with
      | .no => .no | .disputed => .disputed | _ => .unknown
    .all [l.mortgageFamily, fact investmentSource
      "Die Voraussetzungen des Altersvorsorgeprodukts in Kontenform nach Nummer 2 sind gesondert festzustellen" e]
  | .accountWithRetirement terms retirement => .all [l.mortgageFamily,
      terms.consistentWithRetirement retirement, retirement.guard]
  | .unknown => .all [l.mortgageFamily, fact investmentSource "Altersvorsorgeanlage mit einschlägiger Zweckbindung" .unknown]
  | .disputed => .all [l.mortgageFamily, fact investmentSource "Altersvorsorgeanlage mit einschlägiger Zweckbindung" .disputed]
  | _ => .bottom

def Link.sharedValueEligibility (l : Link) : Guard :=
  match l.product.kind with
  | .sharedValue terms => .all [l.mortgageFamily, terms.guard l.loan.context.reference]
  | .unknown => .all [l.mortgageFamily, fact sharedValueSource "Darlehen mit Wertbeteiligung" .unknown]
  | .disputed => .all [l.mortgageFamily, fact sharedValueSource "Darlehen mit Wertbeteiligung" .disputed]
  | _ => .bottom

def Link.insuranceEligibility (l : Link) : Guard :=
  let applicable := Guard.all [l.mortgageFinancing, l.product.acquirer.borrowerOnly l.loan.context.reference insuranceSource]
  match l.product.kind with
  | .insurance terms => .all [applicable, terms.guard]
  | .unknown => .all [applicable, fact insuranceSource "Einschlägige Versicherung und freie Wahl des Anbieters" .unknown]
  | .disputed => .all [applicable, fact insuranceSource "Einschlägige Versicherung und freie Wahl des Anbieters" .disputed]
  | _ => .bottom

inductive ProductCoverage where
  | exact (product : String)
  | category (registeredCategory : String) (activeProduct : String) (inThatCategory : Evidence)
  | unknown | disputed
  deriving Repr

def ProductCoverage.guard (p : ProductCoverage) (required : String) : Guard :=
  let src := authorizationSource
  match p with
  | .exact id => .check "Genehmigung erfasst dasselbe konkrete Finanzprodukt" (id == required)
  | .category className id e => .all [
      .check "Behördlich bezeichnete Kategorie und konkret einzuordnendes Produkt sind bestimmt"
        (!className.isEmpty && id == required),
      fact src "Dieses Finanzprodukt gehört rechtlich zur genehmigten Kategorie" e]
  | .unknown => fact src "Zuordnung des Zusatzprodukts zur Genehmigung oder Produktkategorie" .unknown
  | .disputed => fact src "Zuordnung des Zusatzprodukts zur Genehmigung oder Produktkategorie" .disputed

structure SupervisoryApproval where
  reference : LoanRef
  lender : String
  office : String
  decision : String
  product : ProductCoverage
  condition : String
  validFrom : Observation
  issuedForThisLenderByCompetentAuthority : Evidence := .unknown
  approvesProductAndThisMortgageTie : Evidence := .unknown
  effectiveForThisCaseAtCondition : Evidence := .unknown
  specificApprovalUnderKwg18aEightA : Evidence := .unknown
  deriving Repr

def SupervisoryApproval.guard (a : SupervisoryApproval) (l : Link) : Guard :=
  let c := l.loan.context
  let src := authorizationSource
  c.sameLoan a.reference src "Aufsichtsgenehmigung" (.all [
    .check "Behörde und Genehmigungsbescheid sind bezeichnet"
      (!a.office.isEmpty && !a.decision.isEmpty && a.lender == c.reference.lender),
    a.product.guard l.product.id,
    .check "Genehmigung umfasst dieselbe Kopplungsbedingung" (a.condition == l.condition),
    a.validFrom.seen c.asOf "Wirksamwerden der konkret bezeichneten Genehmigung" [src],
    earlierOrEqual a.validFrom l.imposedAt src "Aufsichtsgenehmigung war spätestens beim konkret untersuchten Kopplungsvorgang wirksam",
    fact src "Gerade diese Aufsichtsbehörde ist für den Darlehensgeber zuständig" a.issuedForThisLenderByCompetentAuthority,
    fact src "Bescheid genehmigt sowohl das Produkt als auch seine konkrete Kopplung mit dem Immobiliardarlehen"
      a.approvesProductAndThisMortgageTie,
    fact src "Bescheid galt im konkreten Umfang am maßgeblichen Zeitpunkt" a.effectiveForThisCaseAtCondition,
    fact src "Aufsichtsgenehmigung ist als solche nach § 18a Abs. 8a KWG rechtlich eingeordnet"
      a.specificApprovalUnderKwg18aEightA])

structure TyingCase where
  link : Link
  approval : PerformanceBreach.Record SupervisoryApproval := {}
  deriving Repr

def TyingCase.authorized (c : TyingCase) : Guard := .all [
  c.approval.guard "Weitere diese Kopplung umfassende konkrete Aufsichtsgenehmigung" [authorizationSource] (·.guard c.link),
  c.link.mortgageFinancing]

def TyingCase.hasException (c : TyingCase) : Guard := .any [
  c.link.accountEligibility true,
  c.link.accountEligibility false,
  c.link.investmentEligibility,
  c.link.sharedValueEligibility,
  c.link.insuranceEligibility,
  c.authorized]

def TyingCase.prohibited (c : TyingCase) : Guard := .all [c.link.tied, .deny c.hasException]

private def branch (id : String) (sources : List String) (l : Link) (outcome : String) (guard : Guard) : Branch String :=
  ⟨"consumer-loan-tying-" ++ id, sources, l.subject, outcome, guard,
    if guard.established then l.imposedAt.when?.bind Moment.tick? else none⟩

def optionalBundleRule (l : Link) : Branch String :=
  branch "loan-available-alone" [standaloneSource] l
    "Der Kredit ist für denselben Darlehensnehmer eigenständig verfügbar. Auch bei abweichenden Konditionen des Pakets liegt für dieses zusätzliche Finanzgeschäft kein Kopplungsgeschäft vor."
    (.all [l.base, l.hasStandalone])

def couplingProhibitedRule (c : TyingCase) : Branch String :=
  branch "linked-acquisition-prohibited" [prohibitionSource] c.link
    "Der Darlehensgeber darf den Darlehensabschluss in diesem Fall nicht vom Erwerb des konkret bezeichneten weiteren Finanzprodukts oder der Finanzdienstleistung abhängig machen."
    c.prohibited

private def accountPurposeSource (mortgage : Bool) (p : CapitalPurpose) : String :=
  if mortgage then match p with
    | .repayOrService => mortgageRepaySource | .enableFunding => mortgageFundSource
    | .additionalSecurityOnDefault => mortgageSecuritySource | _ => mortgageAccountSource
  else match p with
    | .repayOrService => generalRepaySource | .enableFunding => generalFundSource
    | .additionalSecurityOnDefault => generalSecuritySource | _ => generalAccountSource

def accountExceptionRule (l : Link) (mortgage : Bool) (p : CapitalPurpose) : Branch String :=
  let src := if mortgage then mortgageAccountSource else generalAccountSource
  let purposeSrc := accountPurposeSource mortgage p
  let party := if mortgage then [mortgageActorsSource] else []
  branch ("exception-payment-or-savings-account-" ++ src ++ "-" ++ p.label) ([src] ++ party ++ [purposeSrc]).eraseDups l
    ("Die Kopplung mit diesem ausschließlich für die Kapitalansammlung bestimmten Zahlungs- oder Sparkonto ist zulässig. Gesetzlicher Zweck ist, das bezeichnete " ++ p.label ++ ".")
    (.all [l.tied, l.accountEligibility mortgage, match l.product.kind with
      | .account terms | .accountWithRetirement terms _ => terms.purpose.matching p purposeSrc
      | .unknown => fact src "Gesetzlicher Zweck des Kontos" .unknown
      | .disputed => fact src "Gesetzlicher Zweck des Kontos" .disputed
      | _ => .bottom])

def retirementExceptionRule (l : Link) : Branch String :=
  branch "exception-retirement-investment" [mortgageActorsSource, investmentSource, retirementSource, investmentPurposeSource] l
    "Das rechtlich zur Altersvorsorge bestimmte Anlage- oder private Rentenprodukt darf wegen seines konkreten Finanzierungs- oder Sicherungsbezugs mit diesem Immobiliardarlehen gekoppelt werden."
    (.all [l.tied, l.investmentEligibility])

def sharedValueExceptionRule (l : Link) : Branch String :=
  branch "exception-shared-property-value-credit" [mortgageActorsSource, sharedValueSource] l
    "Das weitere Darlehen mit Wertbeteiligung darf gekoppelt werden. Seine Kapitalrückzahlung richtet sich nach dem vertraglichen Anteil des Immobilienwerts bei Rückzahlung."
    (.all [l.tied, l.sharedValueEligibility])

def relatedInsuranceExceptionRule (l : Link) : Branch String :=
  branch "exception-related-insurance-with-free-provider-choice" [insuranceSource] l
    "Die Koppelung mit der einschlägigen Versicherung ist zulässig, weil der Darlehensnehmer den Anbieter einer gleichwertigen Absicherung frei wählen kann."
    (.all [l.tied, l.insuranceEligibility])

def supervisoryExceptionRule (c : TyingCase) : Branch String :=
  branch "exception-explicit-supervisory-approval" [authorizationSource] c.link
    "Die zuständige Aufsicht hat für denselben Darlehensgeber, genau dieses Finanzprodukt und seine Kopplung mit dem Immobiliardarlehen eine einschlägige wirksame Genehmigung erteilt."
    (.all [c.link.tied, c.authorized])

structure LinkedDeal where
  reference : LoanRef
  id : String
  financeProduct : String
  couplingCondition : String
  acquirer : Acquirer
  provider : String
  concluded : Observation
  actuallyConcludedBecauseOfThisForbiddenTie : Evidence := .unknown
  deriving Repr

def LinkedDeal.guard (d : LinkedDeal) (l : Link) : Guard :=
  let src := invalidLinkedSource
  l.loan.context.sameLoan d.reference src "Verbundenes Finanzgeschäft" (.all [
    .check "Das Rechtsgeschäft betrifft dasselbe Produkt und dieselbe Kopplungsbedingung"
      (!d.id.isEmpty && d.id != l.loan.context.reference.loan && d.financeProduct == l.product.id &&
        d.couplingCondition == l.condition && !d.provider.isEmpty),
    (match d.acquirer.parties, l.product.acquirer.parties with
      | some actually, some required => .check "Dieselben Personen sind Erwerber unter der Bedingung und im erworbenen Zusatzgeschäft"
          (actually == required)
      | _, _ => fact src "Personenzuordnung des gekoppelten Geschäfts" .unknown),
    d.concluded.seen l.loan.context.asOf "Ein gesondertes gekoppeltes Finanzgeschäft ist tatsächlich abgeschlossen" [src],
    earlierOrEqual l.imposedAt d.concluded src "Gekoppeltes Geschäft wurde beim oder nach dem Auferlegen dieser Bedingung geschlossen",
    fact src "Konkretes Finanzgeschäft ist in dem maßgeblichen Umfang infolge der Kopplung mit dem Darlehen abgeschlossen"
      d.actuallyConcludedBecauseOfThisForbiddenTie])

def linkedTransactionInvalidRule (c : TyingCase) (d : LinkedDeal) : Branch String :=
  let b := branch "separate-transaction-void-in-exact-prohibited-scope" [invalidLinkedSource] c.link
    "Das konkret gekoppelte Finanzgeschäft ist im belegten Umfang der unzulässigen Kopplung nach § 492a Abs. 2 nichtig."
    (.all [c.prohibited, d.guard c.link])
  { b with
    subject := s!"Verbundenes Finanzgeschäft {d.id} zu {c.link.loan.context.subject}"
    eventAt := if b.supported then d.concluded.when?.bind Moment.tick? else none }

def loanUnaffectedByLinkedInvalidityRule (c : TyingCase) (d : LinkedDeal) : Branch String :=
  let b := branch "linked-invalidity-does-not-determine-loan-validity" [unaffectedLoanSource] c.link
    "Die Nichtigkeit dieses gekoppelten Geschäfts lässt den bezeichneten Verbraucherdarlehensvertrag nach § 492a Abs. 2 in seiner Wirksamkeitsfrage unberührt."
    (.all [c.link.loan.context.formed, (linkedTransactionInvalidRule c d).guard])
  let eventAt := do
    let concluded ← (observedConclusion c.link.loan.context).when?
    let linked ← d.concluded.when?
    (if concluded.noLaterThan linked then linked else concluded).tick?
  { b with subject := c.link.loan.context.subject, eventAt := if b.supported then eventAt else none }

private def dated (year : Std.Time.Year.Offset) (month : Std.Time.Month.Ordinal)
    (day : Std.Time.Day.Ordinal) : Moment := ⟨Std.Time.PlainDate.ofYearMonthDayClip year month day, 0⟩

private def day := dated 2026 12
private def ref : LoanRef := ⟨"Verbraucherdarlehen 492K", "Unternehmerische Darlehensgeberin G", "Darlehensnehmer R"⟩
private def ctx : ConsumerLoanScope.Context := ⟨ref, day 6, day 21, .concluded, .given .yes, .given .yes, .yes, .yes, .yes⟩
private def general : ConsumerLoanScope.Facts := ⟨ctx, .yes, .absent .yes, .absent .yes, .absent .yes, .absent .yes,
  .absent .yes, .absent .yes, ⟨none, .yes⟩, .absent .yes⟩
private def mortgage : ConsumerLoanScope.Facts := { general with
  security := .recorded ⟨ref, "Bezeichnetes Grundpfandrecht H", .groundLien, .yes⟩ }
private def rescheduled : ConsumerLoanScope.Facts := { general with
  repaymentAdjustments := .recorded ⟨ref, { ref with loan := "Ursprungsvertrag U492" },
    .occurred (dated 2024 7 11), .occurred (dated 2026 11 2), ["Zugeordneter neuer Zahlungsplan"], .replace, .yes, .yes, .yes, .yes⟩ }
private def actor : Acquirer := .borrower ref.borrower
private def familyMember : Acquirer := .family "Vater V" .yes
private def service : RequiredProduct := ⟨"Finanzdienstleistung A", .otherFinancial, actor, .yes⟩
private def mandatory : Link := ⟨general, "Kreditbedingung C", .occurred (day 4), service, .yes, .yes, .absent .yes⟩
private def independentOffer : StandaloneOffer := ⟨ref, ref.lender, "Eigenkredit zu anderem Zinssatz", .occurred (day 3), .yes, .yes, .yes⟩
private def offeredSeparately : Link := { mandatory with standaloneOffer := .recorded independentOffer }
private def separatelyClosed : LinkedDeal := ⟨ref, "Gesondertes erworbenes Finanzgeschäft S", service.id, mandatory.condition,
  actor, "Dritter Finanzdienstleister", .occurred (day 5), .yes⟩
private def caseOf (l : Link) : TyingCase := ⟨l, ⟨none, .yes⟩⟩
private def requiring (f : ConsumerLoanScope.Facts) (product : String) (p : ProductKind) (a : Acquirer := actor) : Link :=
  { mandatory with loan := f, product := ⟨product, p, a, .yes⟩ }
private def account (purpose : CapitalPurpose) : AccountTerms := ⟨.savings, .maintain, purpose, .yes, .yes, .no⟩
private def familySavings (purpose : CapitalPurpose) : Link :=
  requiring mortgage "Bezeichnetes Familiensparkonto" (.account (account purpose)) familyMember
private def borrowerSavings (purpose : CapitalPurpose) : Link :=
  requiring general "Bezeichnetes Sparkonto des Darlehensnehmers" (.account (account purpose))
private def retirement : RetirementTerms := ⟨.privatePension, .retain, .additionalSecurityOnDefault, .yes, .yes⟩
private def relatingRetirement : Link := requiring mortgage "Bezeichnete private Altersrente" (.retirement retirement) familyMember
private def retirementAccountTerms : AccountTerms :=
  { (account .repayOrService) with separatelyQualifiesAsRetirementInvestment := .yes }
private def incompleteRetirementAccount : Link :=
  requiring mortgage "Bezeichnetes Altersvorsorgekonto" (.account retirementAccountTerms) familyMember
private def fullRetirementAccount : Link :=
  requiring mortgage "Bezeichnetes Altersvorsorgekonto" (.accountWithRetirement retirementAccountTerms retirement) familyMember
private def share : SharedValueTerms := ⟨"Zweites Darlehen R", "Gebäude G", .yes, .yes, .yes⟩
private def relatingShare : Link := requiring mortgage "Zweites Darlehen R" (.sharedValue share)
private def ins : InsuranceTerms := ⟨"Kreditausfallrisiko des konkreten Darlehens", .yes, .yes⟩
private def relatingInsurance : Link := requiring mortgage "Zugeordnete Kreditausfallversicherung" (.insurance ins)
private def supervisedLink := requiring mortgage "Neuartige Finanzleistung K" .otherFinancial
private def approval : SupervisoryApproval := ⟨ref, ref.lender, "Zuständige Aufsichtsbehörde A", "Bescheid 1", .exact supervisedLink.product.id,
  supervisedLink.condition, .occurred (day 2), .yes, .yes, .yes, .yes⟩
private def supervised : TyingCase := ⟨supervisedLink, ⟨some approval, .yes⟩⟩
private def unfinishedLoan : ConsumerLoanScope.Facts := { general with context := { ctx with stage := .proposed } }
private def old : Link := { mandatory with
  loan := { general with context := { ctx with atTime := dated 2026 11 19 } }
  imposedAt := .occurred (dated 2026 11 18) }
private def isOpen (b : Branch String) : Bool := !b.supported && !(b.guard.established false)

set_option maxHeartbeats 6200000 in
set_option maxRecDepth 8192 in
theorem standaloneAvailabilityCompulsoryLinkAndSeparateInvalidityRemainDistinct :
    (optionalBundleRule offeredSeparately).supported = true ∧
    (couplingProhibitedRule (caseOf offeredSeparately)).guard.established false = true ∧
    (couplingProhibitedRule (caseOf mandatory)).supported = true ∧
    (linkedTransactionInvalidRule (caseOf mandatory) separatelyClosed).eventAt = (day 5).tick? ∧
    (loanUnaffectedByLinkedInvalidityRule (caseOf mandatory) separatelyClosed).eventAt = (day 6).tick? ∧
    (linkedTransactionInvalidRule (caseOf mandatory) { separatelyClosed with acquirer := familyMember }).guard.established false = true ∧
    (linkedTransactionInvalidRule (caseOf mandatory) { separatelyClosed with concluded := .occurred (day 2) }).guard.established false = true ∧
    isOpen (couplingProhibitedRule (caseOf { mandatory with standaloneOffer := .unknown })) = true ∧
    (couplingProhibitedRule (caseOf { mandatory with loan := unfinishedLoan })).supported = true ∧
    (couplingProhibitedRule (caseOf { mandatory with loan := rescheduled })).guard.established false = true ∧
    (couplingProhibitedRule (caseOf old)).guard.established false = true := by
  repeat' apply And.intro
  all_goals decide

set_option maxHeartbeats 4400000 in
set_option maxRecDepth 8192 in
theorem eventDateAndContractVersionStayIndependentInTyingControl :
    (couplingProhibitedRule (caseOf { mandatory with imposedAt := .occurred (dated 2026 11 19) })).guard.established false = true ∧
    (couplingProhibitedRule (caseOf { mandatory with imposedAt := .occurred (dated 2026 11 20) })).supported = true ∧
    isOpen (couplingProhibitedRule (caseOf { mandatory with imposedAt := .disputed })) = true := by decide

set_option maxHeartbeats 7400000 in
set_option maxRecDepth 8192 in
theorem accountExceptionsUseTheCorrectActorsAndTheThreeExclusivePurposes :
    ([.repayOrService, .enableFunding, .additionalSecurityOnDefault].all
      (fun p => (accountExceptionRule (familySavings p) true p).supported)) = true ∧
    ([.repayOrService, .enableFunding, .additionalSecurityOnDefault].all
      (fun p => (accountExceptionRule (borrowerSavings p) false p).supported)) = true ∧
    (couplingProhibitedRule (caseOf (familySavings .repayOrService))).guard.established false = true ∧
    (couplingProhibitedRule (caseOf (requiring general "Familiensparkonto" (.account (account .repayOrService)) familyMember))).supported = true ∧
    (accountExceptionRule (requiring mortgage "Konten anderer Personen" (.account (account .repayOrService)) (.otherThird "Fremde Person"))
      true .repayOrService).guard.established false = true ∧
    (accountExceptionRule (requiring mortgage "Anderer Kontozweck" (.account { (account .repayOrService) with
      solelyAccumulationOfCapitalForThisPurpose := .no })) true .repayOrService).guard.established false = true ∧
    (accountExceptionRule (requiring mortgage "Anlage in Kontenform" (.account { (account .repayOrService) with
      separatelyQualifiesAsRetirementInvestment := .yes })) true .repayOrService).guard.established false = true := by decide

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem otherMortgageExceptionsRequireTheirOwnProductCharacteristics :
    (retirementExceptionRule relatingRetirement).supported = true ∧
    (retirementExceptionRule (requiring mortgage "Nicht als Altersvorsorge bestimmtes Anlageprodukt" (.retirement { retirement with
      primarilyProvidesRetirementIncomeByLawfulTerms := .no }))).guard.established false = true ∧
    (sharedValueExceptionRule relatingShare).supported = true ∧
    (sharedValueExceptionRule (requiring mortgage "Kredit mit früherem Bewertungsstichtag" (.sharedValue { share with
      usesValueAtRepaymentsOfCapital := .no }))).guard.established false = true ∧
    (relatedInsuranceExceptionRule relatingInsurance).supported = true ∧
    (relatedInsuranceExceptionRule (requiring mortgage "Ausschließliche Versicherervorgabe" (.insurance { ins with
      borrowerCanChooseOtherProviderWithEquivalentCover := .no }))).guard.established false = true ∧
    (relatedInsuranceExceptionRule (requiring mortgage "Versicherungsauflage an einen Dritten" (.insurance ins) familyMember)).guard.established false = true ∧
    isOpen (relatedInsuranceExceptionRule (requiring mortgage "Anbieterwahl ist offen" (.insurance { ins with
      borrowerCanChooseOtherProviderWithEquivalentCover := .unknown }))) = true := by decide

set_option maxHeartbeats 4700000 in
set_option maxRecDepth 8192 in
theorem pensionAccountsNeedSeparateProofOfTheRetirementException :
    (accountExceptionRule incompleteRetirementAccount true .repayOrService).guard.established false = true ∧
    isOpen (retirementExceptionRule incompleteRetirementAccount) = true ∧
    isOpen (couplingProhibitedRule (caseOf incompleteRetirementAccount)) = true ∧
    isOpen (couplingProhibitedRule (caseOf (requiring mortgage "Ungeklärtes Konto" (.account
      { retirementAccountTerms with separatelyQualifiesAsRetirementInvestment := .unknown }) familyMember))) = true ∧
    (retirementExceptionRule fullRetirementAccount).supported = true ∧
    (couplingProhibitedRule (caseOf fullRetirementAccount)).guard.established false = true := by decide

set_option maxHeartbeats 6100000 in
set_option maxRecDepth 8192 in
theorem supervisionMustHaveApprovedThisProviderProductAndTieAtTheRelevantTime :
    (supervisoryExceptionRule supervised).supported = true ∧
    (couplingProhibitedRule supervised).guard.established false = true ∧
    (supervisoryExceptionRule { supervised with approval := ⟨some { approval with
      product := .category "Genehmigte Kategorie" supervisedLink.product.id .yes }, .yes⟩ }).supported = true ∧
    (supervisoryExceptionRule { supervised with approval := ⟨some { approval with
      office := "", issuedForThisLenderByCompetentAuthority := .no }, .yes⟩ }).guard.established false = true ∧
    (supervisoryExceptionRule { supervised with approval := ⟨some { approval with
      validFrom := .occurred (day 5) }, .yes⟩ }).guard.established false = true ∧
    (supervisoryExceptionRule { supervised with approval := ⟨some { approval with
      condition := "Vollständig andere Kopplungsbedingung" }, .yes⟩ }).guard.established false = true ∧
    isOpen (couplingProhibitedRule { supervised with approval := {} }) = true := by decide

private def demo (id description : String) (l : Link) (findings : List (Branch String))
    (issues : List String := []) : PackageCase :=
  ⟨"VK-" ++ id, description, findings, l.loan.context.evaluationMark, [], issues⟩

def package : Package := {
  id := "consumer-loan-tying"
  title := "Kopplung von Verbraucherdarlehen und Finanzprodukten (§§ 492a–492b BGB)"
  cases := [
    demo "KREDIT-EIGENSTAENDIG-ZU-ANDEREN-KONDITIONEN" "Für denselben Darlehensnehmer steht der eigenständige Kredit rechtlich und tatsächlich zu anderen Konditionen offen. Ein Paket bleibt wählbar."
      offeredSeparately [optionalBundleRule offeredSeparately, couplingProhibitedRule (caseOf offeredSeparately)],
    demo "NUR-ZUSATZGESCHAEFT-NICHTIG" "Das Darlehen hängt vom zusätzlichen Finanzgeschäft ab. Eine Ausnahme fehlt nach vollständiger Prüfung. Das tatsächlich gekoppelte Zusatzgeschäft und das Darlehen sind an unterschiedlichen Tagen abgeschlossen."
      mandatory [couplingProhibitedRule (caseOf mandatory), linkedTransactionInvalidRule (caseOf mandatory) separatelyClosed,
        loanUnaffectedByLinkedInvalidityRule (caseOf mandatory) separatelyClosed],
    let incomplete := { mandatory with standaloneOffer := .unknown }
    demo "EIGENSTAENDIGES-ANGEBOT-OFFEN" "Die Paketbedingung ist festgestellt. Ob für denselben Darlehensnehmer auch ein eigenständiges Angebot vorliegt, ist ungeklärt."
      incomplete [optionalBundleRule incomplete, couplingProhibitedRule (caseOf incomplete)],
    demo "ZUSATZGESCHAEFT-ANDERER-ERWERBER" "Die Kopplungsbedingung ist unzulässig. Das tatsächlich bezeichnete Zusatzgeschäft wurde jedoch von einer anderen Person erworben."
      mandatory [linkedTransactionInvalidRule (caseOf mandatory) { separatelyClosed with acquirer := familyMember }],
    let l := familySavings .repayOrService
    demo "IMMOBILIENDARLEHEN-FAMILIENKONTO-RUECKZAHLUNG" "Der Familienangehörige führt das Sparkonto ausschließlich zur Kapitalansammlung, um dasselbe Immobiliar-Verbraucherdarlehen zu bedienen."
      l [accountExceptionRule l true .repayOrService, couplingProhibitedRule (caseOf l)],
    let l := familySavings .enableFunding
    demo "IMMOBILIENDARLEHEN-FAMILIENKONTO-GEWAEHRUNG" "Das Sparkonto des zugeordneten Familienangehörigen dient ausschließlich der Ansammlung der für die Gewährung benötigten Mittel."
      l [accountExceptionRule l true .enableFunding],
    let l := familySavings .additionalSecurityOnDefault
    demo "IMMOBILIENDARLEHEN-FAMILIENKONTO-AUSFALLSICHERHEIT" "Das Sparkonto des zugeordneten Familienangehörigen dient der Kapitalbildung allein als zusätzliche Kreditsicherheit im Ausfall."
      l [accountExceptionRule l true .additionalSecurityOnDefault],
    let l := requiring general "Zahlungskonto des Darlehensnehmers" (.account { (account .repayOrService) with
      kind := .payment, operation := .openAccount })
    demo "ALLGEMEINES-DARLEHEN-KONTO-RUECKZAHLUNG" "Beim Allgemein-Verbraucherdarlehen eröffnet der Darlehensnehmer das ausschließlich zur Rückzahlung bestimmte Zahlungskonto."
      l [accountExceptionRule l false .repayOrService],
    let l := borrowerSavings .enableFunding
    demo "ALLGEMEINES-DARLEHEN-KONTO-GEWAEHRUNG" "Die gebildeten Mittel des bezeichneten Darlehensnehmerkontos sollen ausschließlich die Gewährung dieses Kredits ermöglichen."
      l [accountExceptionRule l false .enableFunding],
    let l := borrowerSavings .additionalSecurityOnDefault
    demo "ALLGEMEINES-DARLEHEN-KONTO-AUSFALLSICHERHEIT" "Das Konto des Darlehensnehmers dient ausschließlich der Ansammlung zusätzlicher Sicherheit im Ausfall."
      l [accountExceptionRule l false .additionalSecurityOnDefault],
    let l := requiring general "Familiensparkonto" (.account (account .repayOrService)) familyMember
    demo "ALLGEMEINES-DARLEHEN-FAMILIENANGEHOERIGER-AUSGESCHLOSSEN" "Das ansonsten passende Konto gehört dem Familienangehörigen. Beim Allgemein-Verbraucherdarlehen ist diese Erwerberseite nicht erfasst."
      l [accountExceptionRule l false .repayOrService, couplingProhibitedRule (caseOf l)],
    let l := requiring mortgage "Konto hat zwei Zwecke" (.account { (account .repayOrService) with
      solelyAccumulationOfCapitalForThisPurpose := .no })
    demo "KONTO-ZUSAETZLICH-FUER-ALLTAGSZAHLUNGEN" "Der Vertrag erlaubt neben der Kapitalansammlung für dieses Darlehen eigene alltägliche Zahlungsvorgänge."
      l [accountExceptionRule l true .repayOrService, couplingProhibitedRule (caseOf l)],
    demo "VERTRAGLICHE-ALTERSVORSORGE-ALS-KREDITSICHERHEIT" "Die private Rente dient nach außen erkennbar vorrangig dem Ruhestandseinkommen und ist als zusätzliche Sicherheit für das konkrete Immobiliardarlehen gebunden."
      relatingRetirement [retirementExceptionRule relatingRetirement],
    demo "ALTERSVORSORGEKONTO-DETAILVORAUSSETZUNGEN-OFFEN" "Das Konto ist als besonderes Altersvorsorgeprodukt bezeichnet. Die für diesen Produkttyp erforderlichen Belege fehlen."
      incompleteRetirementAccount [accountExceptionRule incompleteRetirementAccount true .repayOrService,
        retirementExceptionRule incompleteRetirementAccount, couplingProhibitedRule (caseOf incompleteRetirementAccount)],
    demo "ALTERSVORSORGEKONTO-MIT-DETAILBELEGEN" "Für dasselbe Altersvorsorgekonto sind die Altersvorsorgebestimmung und seine besondere Zweckbindung als Kreditsicherheit getrennt belegt."
      fullRetirementAccount [retirementExceptionRule fullRetirementAccount, couplingProhibitedRule (caseOf fullRetirementAccount)],
    let l := requiring mortgage "Nur subjektiv als Altersvorsorge gedachte Anlage" (.retirement { retirement with
      primarilyProvidesRetirementIncomeByLawfulTerms := .no })
    demo "PRIVATE-ABSICHT-OHNE-ALTERSVORSORGEZWECK" "Der Käufer plant die Nutzung als Altersvorsorge, die Vertragsbedingungen sehen jedoch keine entsprechende Hauptzweckbindung vor."
      l [retirementExceptionRule l, couplingProhibitedRule (caseOf l)],
    demo "DARLEHEN-MIT-WERTBETEILIGUNG-BEI-RUECKZAHLUNG" "Ein weiterer Darlehensvertrag berechnet das zurückzuzahlende Kapital als festen Prozentsatz des Immobilienwerts bei Kapitalrückzahlung."
      relatingShare [sharedValueExceptionRule relatingShare],
    let l := requiring mortgage "Bestehende Bewertung am anderen Tag" (.sharedValue { share with usesValueAtRepaymentsOfCapital := .no })
    demo "ANTEIL-AN-IMMOBILIENWERT-ZU-ANDEREM-STICHTAG" "Das weitere Darlehen benutzt ausdrücklich einen anderen Bewertungszeitpunkt als die Rückzahlung des Kapitals."
      l [sharedValueExceptionRule l, couplingProhibitedRule (caseOf l)],
    demo "VERSICHERUNG-ANBIETER-FREI-WAEHLBAR" "Die mit dem Immobilienkredit verbundene Ausfallversicherung kann der Darlehensnehmer bei einem anderen Anbieter mit gleichwertigem Schutz abschließen."
      relatingInsurance [relatedInsuranceExceptionRule relatingInsurance],
    let l := requiring mortgage "Versicherung mit festgeschriebenem Anbieter" (.insurance { ins with
      borrowerCanChooseOtherProviderWithEquivalentCover := .no })
    demo "VERSICHERUNG-ANBIETER-VORGESCHRIEBEN" "Die Kreditausfallversicherung ist einschlägig, ein anderer Versicherungsanbieter darf jedoch ausdrücklich nicht gewählt werden."
      l [relatedInsuranceExceptionRule l, couplingProhibitedRule (caseOf l)],
    demo "GUELTIGE-KONKRETE-AUFSICHTSGENEHMIGUNG" "Die zuständige Behörde hat genau dieses Produkt und seine Kopplung mit dem bezeichneten Immobiliardarlehen zugelassen. Der Bescheid ist zum maßgeblichen Zeitpunkt wirksam."
      supervised.link [supervisoryExceptionRule supervised, couplingProhibitedRule supervised],
    let c : TyingCase := { supervised with approval := ⟨some { approval with validFrom := .occurred (day 5) }, .yes⟩ }
    demo "AUFSICHTSGENEHMIGUNG-ERST-NACH-BEDINGUNG" "Die Bedingung wurde bereits am vierten Tag auferlegt. Der Bescheid wurde erst an Tag fünf wirksam."
      c.link [supervisoryExceptionRule c, couplingProhibitedRule c],
    let c : TyingCase := { supervised with approval := {} }
    demo "AUFSICHTSAKTE-OFFEN" "Eine konkret passende Genehmigung oder deren Fehlen ist in der Akte offen."
      c.link [supervisoryExceptionRule c, couplingProhibitedRule c],
    let l := { mandatory with loan := rescheduled }
    demo "UMSCHULDUNG-NACH-491-ABSATZ-FUENF" "Die geprüfte Umschuldung erfüllt alle Voraussetzungen des § 491 Abs. 5. Die §§ 492a und 492b sind insoweit ausgenommen."
      l [couplingProhibitedRule (caseOf l)],
    demo "ALTVERTRAG-AUSSERHALB-NEUER-REGELN" "Das konkret betrachtete Darlehen besteht seit dem 19. November 2026. Die Kopplung erfolgte zuvor."
      old [couplingProhibitedRule (caseOf old)] ["Materielle Voraussetzungen und weitere Wirkungen des hier fortgeltenden Altrechts sind gesondert zu prüfen."],
    let l := { mandatory with imposedAt := .occurred (dated 2026 11 19) }
    demo "KOPPLUNGSBEDINGUNG-VOR-REFORMSTICHTAG" "Die geprüfte Kopplungsbedingung wurde vor dem 20. November 2026 auferlegt. Der Darlehensvertrag datiert später."
      l [couplingProhibitedRule (caseOf l)],
    let l := { mandatory with imposedAt := .occurred (dated 2026 11 20) }
    demo "KOPPLUNGSBEDINGUNG-AM-REFORMSTICHTAG" "Die geprüfte Kopplungsbedingung wurde am 20. November 2026 auferlegt."
      l [couplingProhibitedRule (caseOf l)]]
}

end GermanLegalLean.BGB.ConsumerLoanTying
