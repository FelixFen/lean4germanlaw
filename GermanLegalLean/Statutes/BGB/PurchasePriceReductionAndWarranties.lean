import GermanLegalLean.Statutes.BGB.PurchaseCureAndDeadlines

namespace GermanLegalLean.BGB.PurchasePriceReductionAndWarranties

open AvoidanceGrounds (Moment)
open PerformanceBreach (Occurrence Record)
open PurchaseObligationsAndLegalDefects (Sale)
open PurchaseDefectRemediesAndLimitation
  (DefectCase WithdrawalConditions BuyerLimitationEffect DatedOccurrence StatutoryScope sameSale)
open PurchaseCureAndDeadlines (Matter)

abbrev reductionSource := "bgb.441.1.1.reduction-by-declaration"
abbrev minorSource := "bgb.441.1.2.no-minor-breach-exclusion"
abbrev jointSource := "bgb.441.2.1.all-participants"
abbrev ratioSource := "bgb.441.3.1.proportional-price-at-conclusion"
abbrev estimateSource := "bgb.441.3.2.necessary-estimate"
abbrev repaymentSource := "bgb.441.4.1.refund-excess-payment"
abbrev repaymentBenefitsSource := "bgb.441.4.2.corresponding-restitution-and-benefits"
abbrev actualKnowledgeSource := "bgb.442.1.1.actual-knowledge-at-conclusion"
abbrev negligenceSource := "bgb.442.1.2.grossly-negligent-ignorance"
abbrev knowledgeExceptionSource := "bgb.442.1.2.fraud-or-condition-guarantee-exception"
abbrev registrySource := "bgb.442.2.1.remove-known-registered-right"
abbrev guaranteeDefinitionSource := "bgb.443.1.1.additional-guarantee-definition"
abbrev guaranteeClaimSource := "bgb.443.1.1.rights-against-guarantor"
abbrev durabilitySource := "bgb.443.2.1.durability-presumption"
abbrev exclusionSource := "bgb.444.1.seller-cannot-rely-on-exclusion"
abbrev consumerClauseSource := "bgb.476.1.1.consumer-reduction-and-guarantee-agreements"

private def branch (id : String) (sources : List String) (subject outcome : String)
    (guard : Guard) (t : Option Tick := none) : Branch String :=
  ⟨"purchase-warranties-" ++ id, sources, subject, outcome, guard, if guard.established then t else none⟩

private def matterMatches (m : Matter) (d : DefectCase) : Guard :=
  .check "Beleg umfasst denselben Kauf, dieselbe Sache und denselben konkreten zeitbezogenen Mangel"
    (m == Matter.from d)

private def assessedEvent (e : Occurrence) (begins through : Tick) (label source : String) : Guard := .all [
  .check s!"Benanntes Ereignis {e.name} gehört in den geprüften zeitlichen Ausschnitt" (!e.name.isEmpty && begins ≤ e.atTime),
  e.observed through label [source]]

structure Parties where
  buyers : List String
  sellers : List String
  participantsComplete : Evidence := .unknown
  deriving Repr

def Parties.scope (p : Parties) (sale : Sale) : Guard := .all [
  .check "Alle erfassten Personen sind bezeichnet. Käufer- und Verkäuferseite sind disjunkt"
    (p.buyers.contains sale.buyer && p.sellers.contains sale.seller &&
      p.buyers.length == p.buyers.eraseDups.length && p.sellers.length == p.sellers.eraseDups.length &&
      (p.buyers ++ p.sellers).all (fun id => !id.isEmpty) && p.buyers.all (fun buyer => !p.sellers.contains buyer)),
  .fact "Käufer- und Verkäuferseite sind für genau diesen Kauf und Minderungsvorgang vollständig erfasst"
    p.participantsComplete [jointSource]]

structure ReductionDeclaration where
  matter : Matter
  actionId : String
  attributableToBuyer : String
  receivedBySeller : String
  received : Occurrence
  legallyQualifying : Evidence := .unknown
  deriving Repr

def ReductionDeclaration.scope (t : ReductionDeclaration) (d : DefectCase) (action buyer seller : String)
    (reviewAt : Tick) : Guard := .all [
  matterMatches t.matter d,
  .check "Erklärung betrifft diese Minderung und das geprüfte Käufer-Verkäufer-Paar"
    (t.actionId == action && t.attributableToBuyer == buyer && t.receivedBySeller == seller),
  assessedEvent t.received d.statutory.sale.conclusion.atTime reviewAt "Zugang der zugeordneten Minderungserklärung" jointSource,
  .fact "Erklärung und Zugang sind den genannten Beteiligten rechtlich zurechenbar"
    t.legallyQualifying [jointSource]]

inductive ReductionLimitation where
  | lawfullyUnobstructed (legalAssessment : Evidence)
  | reviewed (decision : BuyerLimitationEffect)
  | unknown | disputed
  deriving Repr

def ReductionLimitation.scope (a : ReductionLimitation) (d : DefectCase) (action : String) (when : DatedOccurrence) : Guard :=
  let src := reductionSource
  match a with
  | .lawfullyUnobstructed e => .fact "Eine Sperre nach § 438 Abs. 5 in Verbindung mit § 218 ist für diese konkrete Minderung rechtlich ausgeschlossen" e [src]
  | .reviewed f => .all [
      .check "Gesonderte Prüfung des § 438 Abs. 5 betrifft denselben Kauf, Mangel und Erklärungsvorgang zum selben Zeitpunkt"
        (sameSale d.statutory.sale f.defect.statutory.sale && f.defect.defect == d.defect && f.defect.kind == d.kind &&
          f.defect.reference == d.reference && f.declaration.kind == .reduction && f.declaration.id == action &&
          f.declaration.declaration.occurrence.atTime == when.occurrence.atTime),
      f.declaration.scope f.defect true,
      .deny (f.barred true)]
  | .unknown => .fact "§ 438 Abs. 5 und § 218 im genauen Umfang der erklärten Minderung" .unknown [src]
  | .disputed => .fact "§ 438 Abs. 5 und § 218 im genauen Umfang der erklärten Minderung" .disputed [src]

structure Reduction where
  conditions : WithdrawalConditions
  parties : Parties
  actionId : String
  effectiveAt : DatedOccurrence
  declarations : List ReductionDeclaration
  declarationsComplete : Evidence := .unknown
  legalConclusionOfJointExercise : Evidence := .unknown
  limitation : ReductionLimitation := .unknown
  deriving Repr

def Reduction.defect (f : Reduction) : DefectCase := f.conditions.context.defect

def Reduction.allReceivedAt (f : Reduction) (time : Tick) : Guard :=
  let rest := Guard.fact "Weitere rechtlich zugeordnete Minderungserklärung im geprüften Zeitraum"
    (absentEvidence f.declarationsComplete) [jointSource]
  .all (f.parties.buyers.flatMap fun buyer => f.parties.sellers.map fun seller =>
    .any ((f.declarations.map fun d => d.scope f.defect f.actionId buyer seller time) ++ [rest]))

def Reduction.declarationGuard (f : Reduction) : Guard :=
  let time := f.effectiveAt.occurrence.atTime
  .all [f.defect.idGuard reductionSource, f.parties.scope f.defect.statutory.sale,
    f.effectiveAt.scope f.defect.statutory.sale.asOf "Zeitpunkt, in dem alle erforderlichen Minderungserklärungen vorliegen" reductionSource,
    .fact "Rechtlich zugeordneter Zeitpunkt der vollständigen Minderungserklärung und rechtlicher Vollzug festgestellt"
      f.legalConclusionOfJointExercise [reductionSource],
    .check "Die bezeichnete Erklärung betrifft einen eigenständigen Minderungsvorgang nach dem Kauf"
      (!f.actionId.isEmpty && f.defect.statutory.sale.conclusion.atTime ≤ time),
    f.allReceivedAt time, if time == 0 then .top else .deny (f.allReceivedAt (time - 1))]

def Reduction.scope (f : Reduction) : Guard := .all [
  f.declarationGuard, f.conditions.conditions true f.effectiveAt.occurrence.atTime,
  f.limitation.scope f.defect f.actionId f.effectiveAt]

def reductionExerciseRule (f : Reduction) : Branch String :=
  branch "effect-of-declared-reduction" [reductionSource] f.defect.subject
    "Der Kaufpreis ist aufgrund der im geprüften Umfang wirksam ausgeübten Minderung herabzusetzen. Der konkrete Betrag wird gesondert ermittelt."
    f.scope (some f.effectiveAt.occurrence.atTime)

def minorDefectReductionRule (f : Reduction) : Branch String :=
  branch "insignificance-does-not-bar-reduction" [minorSource] f.defect.subject
    "Trotz der rechtlich festgestellten Unerheblichkeit trägt der geprüfte Minderungsweg nach § 441 Abs. 1 Satz 2."
    (.all [f.scope, .deny (.fact "Pflichtverletzung ist im konkret bezeichneten Umfang erheblich" f.conditions.materialBreach [minorSource])])

def jointReductionRule (f : Reduction) : Branch String :=
  branch "reduction-declared-by-and-against-all-participants" [jointSource] f.defect.subject
    "Für diesen Minderungsvorgang ist eine rechtlich zugeordnete Erklärung aller erfassten Käufer gegenüber allen erfassten Verkäufern belegt."
    (.all [f.declarationGuard,
      .check "Auf der Käufer- oder Verkäuferseite sind mehrere Personen beteiligt"
        (f.parties.buyers.length > 1 || f.parties.sellers.length > 1)]) (some f.effectiveAt.occurrence.atTime)

inductive ValuationBasis where
  | direct (legallyDetermined : Evidence)
  | estimated (necessary methodConfirmed : Evidence)
  | unknown | disputed
  deriving Repr

structure PriceValuation where
  matter : Matter
  actionId : String
  reference : Tick
  contractPrice : Nat
  soundValue : Nat
  actualValue : Nat
  currencyUnit : String
  bases : ValuationBasis := .unknown
  priceLegallyEstablished : Evidence := .unknown
  deriving Repr

def PriceValuation.basisGuard (v : PriceValuation) : Guard :=
  match v.bases with
  | .direct e => .fact "Die beiden Werte sind am maßgeblichen Zeitpunkt unmittelbar ermittelt" e [ratioSource]
  | .estimated necessary confirmed => .all [
      .fact "Schätzung zur Bestimmung der Werte ist nach § 441 Abs. 3 Satz 2 erforderlich" necessary [estimateSource],
      .fact "Die rechtlich zulässige Schätzung bezieht sich auf beide Werte zur Zeit des Vertragsschlusses" confirmed [estimateSource]]
  | .unknown => .fact "Rechtlich bestimmte Werte im mangelfreien und im tatsächlichen Zustand" .unknown [ratioSource]
  | .disputed => .fact "Maßgebliche Werte sind streitig" .disputed [ratioSource]

def PriceValuation.scope (v : PriceValuation) (f : Reduction) : Guard := .all [
  matterMatches v.matter f.defect,
  .check "Werte betreffen diese Minderung und den Zeitpunkt des Vertragsschlusses"
    (v.actionId == f.actionId && v.reference == f.defect.statutory.sale.conclusion.atTime),
  .check "Werte und belegter Kaufpreis werden in derselben bezeichneten Rechnungseinheit bewertet" !v.currencyUnit.isEmpty,
  .fact "Vereinbarter Preis des konkret bezeichneten Kaufs ist im geprüften Umfang bestimmt" v.priceLegallyEstablished [ratioSource],
  v.basisGuard,
  if v.soundValue == 0 then .fact "Bei einem mangelfreien Referenzwert von null ist die Verhältnisberechnung offen" .unknown [ratioSource]
  else .check "Berechneter herabgesetzter Preis überschreitet nicht den vereinbarten Kaufpreis" (v.actualValue ≤ v.soundValue)]

def PriceValuation.reducedNumerator (v : PriceValuation) : Nat := v.contractPrice * v.actualValue

private def exactAmount (num den : Nat) (unit : String) : String :=
  if den == 0 then s!"offener Betrag ({unit})"
  else if num % den == 0 then s!"{num / den} {unit}"
  else s!"{num}/{den} {unit}"

def proportionalPriceRule (f : Reduction) (v : PriceValuation) : Branch String :=
  branch "proportionate-reduced-purchase-price" [ratioSource] f.defect.subject
    s!"Der geminderte Kaufpreis beträgt im Modell exakt {exactAmount v.reducedNumerator v.soundValue v.currencyUnit}."
    (.all [f.scope, v.scope f]) (some f.effectiveAt.occurrence.atTime)

def priceEstimateRule (f : Reduction) (v : PriceValuation) : Branch String :=
  branch "necessary-estimate-for-reduced-price" [estimateSource] f.defect.subject
    "Die Werte für die konkret zugeordnete Minderungsberechnung wurden aufgrund rechtlich festgestellter Erforderlichkeit geschätzt."
    (.all [f.scope, v.scope f, match v.bases with | .estimated _ _ => .top | _ => .bottom])

structure PricePayment where
  matter : Matter
  buyer : String
  seller : String
  occurrence : Occurrence
  minorUnits : Nat
  currencyUnit : String
  creditedToThisPrice : Evidence := .unknown
  deriving Repr

def PricePayment.scope (p : PricePayment) (v : PriceValuation) (f : Reduction) : Guard := .all [
  matterMatches p.matter f.defect,
  .check "Zahlung betrifft beteiligte Parteien und dieselbe Kaufpreiswährung"
    (f.parties.buyers.contains p.buyer && f.parties.sellers.contains p.seller && p.currencyUnit == v.currencyUnit),
  assessedEvent p.occurrence f.defect.statutory.sale.conclusion.atTime f.defect.statutory.sale.asOf "Tatsächliche Kaufpreiszahlung" repaymentSource,
  .fact "Diese Zahlung wurde auf den konkret bezeichneten Kaufpreis geleistet und angerechnet" p.creditedToThisPrice [repaymentSource]]

structure Payments where
  entries : List PricePayment
  completeForThisPrice : Evidence := .unknown
  legalAttributionOfTotal : Evidence := .unknown
  deriving Repr

def Payments.gross (p : Payments) : Nat := (p.entries.map (·.minorUnits)).sum

def Payments.receivedThrough (p : Payments) (time : Tick) : Nat :=
  ((p.entries.filter fun e => e.occurrence.atTime ≤ time).map (·.minorUnits)).sum

def Payments.lastAt (p : Payments) (minimum : Tick) : Tick :=
  p.entries.foldl (fun last e => max last e.occurrence.atTime) minimum

def Payments.guard (p : Payments) (v : PriceValuation) (f : Reduction) : Guard :=
  let keys := p.entries.map (·.occurrence.name)
  .all [.check "Jeder Preiszahlungsvorgang wird nur einmal gezählt" (keys.length == keys.eraseDups.length),
    .all (p.entries.map (·.scope v f)),
    .fact "Die Zahlungen auf den konkret betroffenen Kaufpreis sind bis zum Bewertungszeitpunkt vollständig erfasst"
      p.completeForThisPrice [repaymentSource],
    .fact "Mehrpersonenverhältnis und Tilgungszuordnung erlauben den geprüften Erstattungsumfang zwischen den bezeichneten Vertragsseiten"
      p.legalAttributionOfTotal [repaymentSource]]

structure Repayment where
  reduction : Reduction
  valuation : PriceValuation
  payments : Payments
  deriving Repr

def Repayment.excess (f : Repayment) : Nat :=
  f.payments.gross * f.valuation.soundValue - f.valuation.reducedNumerator

def Repayment.guard (f : Repayment) : Guard := .all [
  f.reduction.scope, f.valuation.scope f.reduction, f.payments.guard f.valuation f.reduction,
  .check "Tatsächlich auf den Preis gezahlter Betrag übersteigt den geminderten Kaufpreis" (f.excess > 0)]

def repaymentOfExcessRule (f : Repayment) : Branch String :=
  branch "refund-of-actually-overpaid-purchase-price" [repaymentSource] f.reduction.defect.subject
    s!"Der Verkäufer schuldet die Rückgewähr des konkret gezahlten Mehrbetrags von {exactAmount f.excess f.valuation.soundValue f.valuation.currencyUnit}."
    f.guard (some (f.payments.lastAt f.reduction.effectiveAt.occurrence.atTime))

inductive BenefitKind where
  | drawn | leftUndrawn (possible applicableCareWasBreached : Evidence)
  deriving Repr

structure RepaymentBenefit where
  matter : Matter
  actionId : String
  provider : String
  beneficiary : String
  occurred : Occurrence
  kind : BenefitKind
  amountMinorUnits : Nat
  benefitFromOnlyThisExcess : Evidence := .unknown
  amountLegallyDetermined : Evidence := .unknown
  deriving Repr

def repaymentBenefitRule (f : Repayment) (b : RepaymentBenefit) : Branch String :=
  let src := repaymentBenefitsSource
  let value := s!"{b.amountMinorUnits} {f.valuation.currencyUnit}"
  let purpose := match b.kind with
    | .drawn => s!"Der Verkäufer schuldet die Herausgabe der aus dem konkret rückzugewährenden Mehrbetrag gezogenen Nutzungen im Wert von {value}."
    | .leftUndrawn _ _ => s!"Der Verkäufer schuldet Wertersatz von {value} für die im konkret geprüften Rahmen pflichtwidrig nicht gezogenen Nutzungen des Mehrbetrags."
  branch "corresponding-price-overpayment-benefit" [src] f.reduction.defect.subject purpose
    (.all [f.guard, matterMatches b.matter f.reduction.defect,
      .check "Nutzungsbefund betrifft diese bestimmte Minderung und die zugeordneten Rückgewährparteien"
        (b.actionId == f.reduction.actionId && f.reduction.parties.sellers.contains b.provider &&
          f.reduction.parties.buyers.contains b.beneficiary),
      assessedEvent b.occurred f.reduction.defect.statutory.sale.conclusion.atTime
        f.reduction.defect.statutory.sale.asOf "Zeitlich zugeordneter Nutzungsbefund" src,
      .check "Bei konkreter Nutzung lag bereits ein gezahlter Mehrbetrag vor"
        (f.payments.receivedThrough b.occurred.atTime * f.valuation.soundValue > f.valuation.reducedNumerator),
      .fact "Nutzung gehört gerade zum konkret rückzugewährenden Mehrbetrag und zu dessen rechtlich maßgeblichem Zeitraum" b.benefitFromOnlyThisExcess [src],
      .fact "Umfang und rechtliche Berücksichtigung der konkreten Nutzungen sind festgestellt" b.amountLegallyDetermined [src],
      match b.kind with
      | .drawn => .top
      | .leftUndrawn possible care => .all [
        .fact "Nutzung wäre dem Schuldner im maßgeblichen Zeitraum möglich gewesen" possible [src],
        .fact "Schuldner hat den nach § 347 Abs. 1 im konkreten Fall anwendbaren Sorgfaltsmaßstab verletzt" care [src]]]) (some b.occurred.atTime)

inductive SellerConductKind where
  | concealment | conditionGuarantee
  deriving BEq, Repr

def SellerConductKind.label : SellerConductKind → String
  | .concealment => "arglistiges Verschweigen"
  | .conditionGuarantee => "Übernahme einer Beschaffenheitsgarantie"

structure SellerConduct where
  matter : Matter
  seller : String
  kind : SellerConductKind
  act : Occurrence
  legallyEstablishedForThisDefect : Evidence := .unknown
  deriving Repr

def SellerConduct.scope (s : SellerConduct) (d : DefectCase) (kind : SellerConductKind) (source : String) : Guard := .all [
  matterMatches s.matter d,
  .check "Beurteilung betrifft den Verkäufer dieses Kaufs und den geprüften Ausnahmetatbestand"
    (s.seller == d.statutory.sale.seller && s.kind == kind && !s.act.name.isEmpty),
  s.act.observed d.statutory.sale.asOf s.kind.label [source],
  .fact s!"{s.kind.label} ist für gerade diesen Mangel als gesetzlich einschlägig beurteilt"
    s.legallyEstablishedForThisDefect [source]]

structure SellerConductFile where
  concealment : Record SellerConduct := {}
  conditionGuarantee : Record SellerConduct := {}
  deriving Repr

def SellerConductFile.exception (s : SellerConductFile) (d : DefectCase) (source : String) : Guard := .any [
  s.concealment.guard "Arglistiges Verschweigen des konkreten Mangels durch den Verkäufer" [source]
    (fun c => c.scope d .concealment source),
  s.conditionGuarantee.guard "Garantie dieses Verkäufers für gerade die betroffene Beschaffenheit" [source]
    (fun c => c.scope d .conditionGuarantee source)]

structure BuyerKnowledge where
  defect : DefectCase
  matter : Matter
  buyer : String
  examinedAt : Tick
  actuallyKnew : Evidence := .unknown
  remainedUnawareThroughGrossNegligence : Evidence := .unknown
  sellerConduct : SellerConductFile := {}
  deriving Repr

def BuyerKnowledge.scope (f : BuyerKnowledge) (source : String) : Guard := .all [
  f.defect.defectGuard source, f.defect.statutory.setting false source, matterMatches f.matter f.defect,
  .check "Kenntnisbeleg betrifft den maßgeblichen Käufer und den Zeitpunkt seines Vertragsschlusses"
    (f.buyer == f.defect.statutory.sale.buyer && f.examinedAt == f.defect.statutory.sale.conclusion.atTime)]

def BuyerKnowledge.established (f : BuyerKnowledge) (source : String) : Guard :=
  let conflict := f.actuallyKnew == .yes && f.remainedUnawareThroughGrossNegligence == .yes
  .fact "Käufer kannte gerade diesen Mangel beim Vertragsschluss"
    (if conflict then .disputed else f.actuallyKnew) [source]

def BuyerKnowledge.grosslyUnaware (f : BuyerKnowledge) (source : String) : Guard :=
  let conflict := f.actuallyKnew == .yes && f.remainedUnawareThroughGrossNegligence == .yes
  .fact "Der konkrete Mangel blieb dem Käufer gerade infolge grober Fahrlässigkeit beim Vertragsschluss unbekannt"
    (if conflict then .disputed else f.remainedUnawareThroughGrossNegligence) [source]

def actualKnowledgeBarRule (f : BuyerKnowledge) : Branch String :=
  branch "known-at-contract-conclusion-excludes-defect-rights" [actualKnowledgeSource] f.defect.subject
    "Die Rechte wegen des konkret bekannten Mangels sind im geprüften Anwendungsbereich nach § 442 Abs. 1 Satz 1 ausgeschlossen."
    (.all [f.scope actualKnowledgeSource, f.established actualKnowledgeSource])

def grossNegligenceBarRule (f : BuyerKnowledge) : Branch String :=
  let src := negligenceSource
  branch "grossly-negligent-ignorance-excludes-defect-rights" [src] f.defect.subject
    "Wegen grob fahrlässiger Unkenntnis kann der Käufer die konkret geprüften Mängelrechte nach § 442 Abs. 1 Satz 2 nicht geltend machen."
    (.all [f.scope src, f.grosslyUnaware src, .deny (f.sellerConduct.exception f.defect knowledgeExceptionSource)])

def grossNegligenceExceptionRule (f : BuyerKnowledge) : Branch String :=
  let src := knowledgeExceptionSource
  branch "fraud-or-guarantee-removes-gross-negligence-bar" [src] f.defect.subject
    "Arglistiges Verschweigen oder Verkäufergarantie überwindet im genau betroffenen Umfang die Sperre wegen grob fahrlässiger Unkenntnis. Die Anspruchsvoraussetzungen bleiben gesondert prüfbar."
    (.all [f.scope src, f.grosslyUnaware src, f.sellerConduct.exception f.defect src])

def consumerKnowledgeRulesInapplicableRule (d : DefectCase) : Branch String :=
  let src := actualKnowledgeSource
  branch "consumer-knowledge-does-not-activate-section-442" [src] d.subject
    "Für den konkret zugeordneten Verbrauchsgüterkauf ist § 442 nach § 475 Abs. 3 Satz 2 nicht anzuwenden."
    (.all [d.defectGuard src, d.statutory.setting true src])

structure RegisteredRight where
  defect : DefectCase
  matter : Matter
  right : String
  estate : String
  entryConfirmed : Evidence := .unknown
  legallyRelevantRemoval : Evidence := .unknown
  deriving Repr

def removeRegisteredRightRule (f : RegisteredRight) : Branch String :=
  let src := registrySource
  branch "seller-must-remove-registered-right-despite-knowledge" [src] (f.defect.subject ++ ", " ++ f.right)
    "Der Verkäufer hat das konkret zugeordnete im Grundbuch eingetragene Recht zu beseitigen. Die Kenntnis des Käufers beseitigt diese Pflicht aus § 442 Abs. 2 nicht."
    (.all [f.defect.idGuard src, f.defect.statutory.setting false src, matterMatches f.matter f.defect,
      .check "Grundbuchrecht und Grundstück sind identifizierbar und dem Rechtsmangel zugeordnet"
        (f.defect.kind == .legal && !f.right.isEmpty && f.right == f.defect.defect &&
          !f.estate.isEmpty && f.estate == f.defect.statutory.sale.thing),
      .fact "Dieses Grundbuchrecht ist tatsächlich in dem bezeichneten Grundbuch eingetragen" f.entryConfirmed [src],
      .fact "§ 442 Abs. 2 begründet für das konkret eingetragene Recht die geprüfte Beseitigungspflicht"
        f.legallyRelevantRemoval [src]])

inductive GuaranteeIssuerKind where
  | seller | manufacturer | thirdParty
  deriving BEq, Repr

inductive GuaranteeForm where
  | declaration | relevantAdvertising
  deriving Repr

def GuaranteeForm.label : GuaranteeForm → String
  | .declaration => "Erklärung" | .relevantAdvertising => "einschlägige Werbung"

inductive GuaranteeRequirement where
  | quality (described : String)
  | otherThanAbsenceOfDefects (described : String)
  deriving BEq, Repr

def GuaranteeRequirement.description : GuaranteeRequirement → String
  | .quality s | .otherThanAbsenceOfDefects s => s

inductive GuaranteePromise where
  | refund | exchange | repair | service | other (description : String)
  deriving BEq, Repr

def GuaranteePromise.label : GuaranteePromise → String
  | .refund => "Kaufpreis erstatten" | .exchange => "Sache austauschen" | .repair => "nachbessern"
  | .service => "garantierte Dienstleistung erbringen" | .other s => s

structure Guarantee where
  statutory : StatutoryScope
  id : String
  issuer : String
  issuerKind : GuaranteeIssuerKind
  form : GuaranteeForm
  available : Occurrence
  requirement : GuaranteeRequirement
  undertaking : GuaranteePromise
  actingAsNamedIssuer : Evidence := .unknown
  undertakingInAdditionToStatute : Evidence := .unknown
  deriving Repr

def Guarantee.scope (g : Guarantee) (source : String) : Guard :=
  let sale := g.statutory.sale
  .all [sale.scope source,
    match g.statutory.edition with
    | .current => .fact "Zugeordneter Kauf gehört zur geprüften Fassung des § 443" .yes [source]
    | .before2022 | .from2022BeforeRepairAct => .fact "Garantie ist in der gesonderten früheren Fassung zu prüfen" .no [source]
    | .unknown => .fact "Für die Garantie einschlägige Fassung beim Kaufabschluss" .unknown [source]
    | .disputed => .fact "Für die Garantie einschlägige Fassung beim Kaufabschluss" .disputed [source],
    .check "Garantiegeber, Zusage, beschriebene Anforderung und zugesagte Leistung sind bezeichnet"
      (!g.id.isEmpty && !g.issuer.isEmpty && g.issuer != sale.buyer && !g.available.name.isEmpty &&
        !g.requirement.description.isEmpty && !g.undertaking.label.isEmpty && (g.issuerKind != .seller || g.issuer == sale.seller)),
    g.available.observed sale.conclusion.atTime ("Verfügbarkeit der " ++ g.form.label) [source],
    .fact "Erklärung oder einschlägige Werbung ist dem konkret bezeichneten Garantiegeber zurechenbar"
      g.actingAsNamedIssuer [source],
    .fact "Diese zusätzliche Verpflichtung wurde im bezeichneten Umfang zusätzlich zur gesetzlichen Mängelhaftung übernommen"
      g.undertakingInAdditionToStatute [source]]

def guaranteeDefinitionRule (g : Guarantee) : Branch String :=
  branch "separate-additional-guarantee" [guaranteeDefinitionSource] (g.statutory.sale.subject ++ ", " ++ g.id)
    s!"{g.issuer} hat die zusätzliche Garantie für {g.requirement.description} mit der Leistung {g.undertaking.label} übernommen."
    (g.scope guaranteeDefinitionSource)

structure GuaranteeCase where
  guaranteeId : String
  sale : String
  thing : String
  claimant : String
  invokedAgainst : String
  requirement : GuaranteeRequirement
  event : Occurrence
  triggerAndOtherTermsLegallyMet : Evidence := .unknown
  deriving Repr

def GuaranteeCase.scope (r : GuaranteeCase) (g : Guarantee) (source : String) : Guard := .all [
  .check "Garantiefall gehört zur konkreten Zusage, Kaufsache, den richtigen Beteiligten und der beschriebenen Anforderung"
    (r.guaranteeId == g.id && r.sale == g.statutory.sale.id && r.thing == g.statutory.sale.thing &&
      r.claimant == g.statutory.sale.buyer && r.invokedAgainst == g.issuer && r.requirement == g.requirement),
  assessedEvent r.event g.statutory.sale.conclusion.atTime g.statutory.sale.asOf "Konkretes Auftreten eines Garantieereignisses" source]

def guaranteeClaimRule (g : Guarantee) (r : GuaranteeCase) : Branch String :=
  let src := guaranteeClaimSource
  branch "buyer-has-agreed-guarantee-right-against-issuer" [src] (g.statutory.sale.subject ++ ", " ++ g.id)
    s!"Für den bezeichneten Garantiefall kann der Käufer von {g.issuer} die zugesagte Leistung verlangen ({g.undertaking.label}). Gesetzliche Ansprüche werden gesondert ausgewertet."
    (.all [g.scope src, r.scope g src,
      .fact "Das konkrete Ereignis erfüllt Auslöser und weitere rechtliche Bedingungen dieser Garantie" r.triggerAndOtherTermsLegallyMet [src]])
    (some r.event.atTime)

structure DurabilityCase where
  protection : Guarantee
  facts : GuaranteeCase
  begins : Tick
  lastsThrough : Tick
  periodLegallyDetermined : Evidence := .unknown
  specificallyProtectsContinuedQuality : Evidence := .unknown
  materialDefectAppeared : Evidence := .unknown
  rebuttedByThisConcreteMatter : Evidence := .unknown
  deriving Repr

def DurabilityCase.scope (f : DurabilityCase) : Guard :=
  let src := durabilitySource
  .all [f.protection.scope src, f.facts.scope f.protection src,
    .check "Haltbarkeitszusage betrifft eine konkret beschriebene Beschaffenheit"
      (match f.protection.requirement with | .quality _ => true | .otherThanAbsenceOfDefects _ => false),
    .fact "Garantiedauer und ihre Grenzzeitpunkte sind für diese Zusage rechtlich festgestellt"
      f.periodLegallyDetermined [src],
    if f.periodLegallyDetermined == .yes then
      .check "Sachmangel zeigt sich innerhalb der rechtlich bestimmten Geltungszeit"
        (f.begins ≤ f.facts.event.atTime && f.facts.event.atTime ≤ f.lastsThrough) else .top,
    .fact "Die Sache sollte gerade die konkret bezeichnete Beschaffenheit für diese Dauer behalten"
      f.specificallyProtectsContinuedQuality [src],
    .fact "Konkreter Sachmangel ist für diese Sache innerhalb der bezeichneten Geltung aufgetreten"
      f.materialDefectAppeared [src]]

def durabilityPresumptionRule (f : DurabilityCase) : Branch String :=
  let src := durabilitySource
  branch "manifestation-triggers-durability-presumption" [src] (f.protection.statutory.sale.subject ++ ", " ++ f.protection.id)
    "Ein Sachmangel während der konkret belegten Haltbarkeitsgarantie löst die gesetzliche Vermutung für Rechte aus genau dieser Garantie aus."
    f.scope (some f.facts.event.atTime)

def durabilityPresumptionOperatesRule (f : DurabilityCase) : Branch String :=
  let src := durabilitySource
  branch "durability-presumption-supports-guarantee-case" [src] (f.protection.statutory.sale.subject ++ ", " ++ f.protection.id)
    "Die Vermutung trägt den geprüften Garantiefall, solange der rechtlich zugeordnete Gegenbeweis ausdrücklich ausgeschlossen ist."
    (.all [f.scope, .deny (.fact "Ein Gegenbeweis widerlegt die Vermutung für genau diesen Garantiefall"
      f.rebuttedByThisConcreteMatter [src])]) (some f.facts.event.atTime)

def durabilityRebuttalRule (f : DurabilityCase) : Branch String :=
  let src := durabilitySource
  branch "durability-presumption-is-rebutted" [src] (f.protection.statutory.sale.subject ++ ", " ++ f.protection.id)
    "Ein rechtlich zugeordneter Gegenbeweis entkräftet die gesetzliche Vermutung für diesen Garantiefall."
    (.all [f.scope, .fact "Gegenbeweis für diesen konkreten Garantiefall" f.rebuttedByThisConcreteMatter [src]])

inductive DefectClauseEffect where
  | excludes | limits
  deriving Repr

structure DefectClause where
  matter : Matter
  id : String
  seller : String
  effect : DefectClauseEffect
  extent : String
  agreement : Occurrence
  agreedForThisSpecificExtent : Evidence := .unknown
  deriving Repr

def DefectClause.scope (f : DefectClause) (d : DefectCase) (source : String) : Guard := .all [
  matterMatches f.matter d,
  .check "Verkäufer, Ausschluss- oder Begrenzungsabrede und gesondert geprüfter Umfang sind bezeichnet"
    (f.seller == d.statutory.sale.seller && !f.id.isEmpty && !f.extent.isEmpty && !f.agreement.name.isEmpty),
  f.agreement.observed d.statutory.sale.asOf (match f.effect with | .excludes => "Ausschlussabrede" | .limits => "Beschränkungsabrede") [source],
  .fact "Die vereinbarte Klausel schließt Mängelrechte in dem bezeichneten Umfang aus oder beschränkt sie"
    f.agreedForThisSpecificExtent [source]]

def clauseRelianceBarRule (d : DefectCase) (f : DefectClause) (s : SellerConductFile) : Branch String :=
  let src := exclusionSource
  branch "seller-cannot-rely-on-specific-defect-exclusion" [src] (d.subject ++ ", " ++ f.id ++ ", " ++ f.extent)
    "Der Verkäufer kann sich in genau diesem Umfang wegen arglistigen Verschweigens oder wegen der übernommenen Beschaffenheitsgarantie nicht auf den geprüften Ausschluss oder die Beschränkung berufen."
    (.all [d.defectGuard src, f.scope d src, s.exception d src])

inductive ConsumerClauseTarget where
  | reduction | guarantee | damages
  deriving BEq, Repr

inductive ConsumerDefectNoticeHistory where
  | confirmedNoNoticeBefore (through : Tick) (complete : Evidence)
  | firstQualifiedNotice (received : Occurrence) (receivedByThisSeller : Evidence)
  | unknown | disputed
  deriving Repr

structure ConsumerClauseReview where
  scopeOfStatute : StatutoryScope
  saleId : String
  thing : String
  subjectOfClause : String
  consumer : String
  trader : String
  conclusionOfAgreement : Occurrence
  target : ConsumerClauseTarget
  noticeHistory : ConsumerDefectNoticeHistory := .unknown
  deviationOrEvasionToDisadvantage : Evidence := .unknown
  deriving Repr

def ConsumerClauseReview.beforeNotice (f : ConsumerClauseReview) : Guard :=
  let src := consumerClauseSource
  let when := f.conclusionOfAgreement.atTime
  match f.noticeHistory with
  | .confirmedNoNoticeBefore through complete => .all [
      .check "Geprüfter Beleg für fehlende Mitteilung erfasst den Abschluss der Abrede"
        (when ≤ through && through ≤ f.scopeOfStatute.sale.asOf),
      .fact "Eine vorrangige einschlägige Mangelmitteilung ist für diesen Zeitraum ausgeschlossen" complete [src]]
  | .firstQualifiedNotice e received => .all [
      assessedEvent e f.scopeOfStatute.sale.conclusion.atTime f.scopeOfStatute.sale.asOf "Erste bestätigte Mangelmitteilung" src,
      .fact "Mitteilung betraf denselben Verbraucher, denselben Unternehmer und den Mangel dieser Ware" received [src],
      if e.atTime == when then .fact "Reihenfolge bei derselben Zeitmarke" .unknown [src]
      else .check "Die konkret benachteiligende Abrede lag vor erster Mangelmitteilung" (when < e.atTime)]
  | .unknown => .fact "Erste einschlägige Mangelmitteilung oder negativer Zeitbeleg" .unknown [src]
  | .disputed => .fact "Erste einschlägige Mangelmitteilung oder negativer Zeitbeleg" .disputed [src]

def consumerDepartureBarRule (f : ConsumerClauseReview) : Branch String :=
  let src := consumerClauseSource
  let law := match f.target with | .reduction => "§ 441" | .guarantee => "§ 443" | .damages => "Schadensersatz"
  let sale := f.scopeOfStatute.sale
  branch "consumer-seller-cannot-rely-on-adverse-pre-notice-clause" [src] (sale.subject ++ ", " ++ f.subjectOfClause)
    s!"Nach § 476 kann sich der Unternehmer auf die vor Mangelmitteilung vereinbarte konkrete Abweichung zulasten des Verbrauchers im geprüften Bereich ({law}) nicht berufen."
    (.all [f.scopeOfStatute.current src, f.scopeOfStatute.setting true src,
      .check "Abrede betrifft den konkret bezeichneten Verbraucher, Unternehmer und Kaufgegenstand"
        (sale.id == f.saleId && sale.thing == f.thing && sale.buyer == f.consumer && sale.seller == f.trader &&
          !f.subjectOfClause.isEmpty && !f.conclusionOfAgreement.name.isEmpty),
      .check "In diesem Teilzweig geht es um Minderung oder Garantie, nicht den Schadensersatzvorbehalt nach § 476 Abs. 3"
        (f.target != .damages),
      f.conclusionOfAgreement.observed sale.asOf "Abrede vor Mangelmitteilung" [src],
      f.beforeNotice,
      .fact "Gerade diese Abrede weicht im geprüften Bereich zulasten des Verbrauchers von der Norm ab oder umgeht sie"
        f.deviationOrEvasionToDisadvantage [src]])

private def dated (name : String) (m : Std.Time.Month.Ordinal) (d : Std.Time.Day.Ordinal) : DatedOccurrence :=
  let cal : Moment := ⟨Std.Time.PlainDate.ofYearMonthDayClip 2026 m d, 0⟩
  ⟨⟨name, cal.tick?.getD 0, .yes⟩, cal, .yes⟩

private def bought := dated "Kauf abgeschlossen" 8 1
private def risk := dated "Gefahrübergang" 8 5
private def finalReview := dated "Bewertung" 12 15
private def asOf := finalReview.occurrence.atTime
private def record (event : α) : Record α := ⟨some event, .yes⟩
private def absent : Record α := { closed := .yes }
private def isOpen (b : Branch String) : Bool := !b.supported && !(b.guard.established false)

private def sale : Sale := ⟨"Kauf K", "V1", "B1", "Sache S", bought.occurrence, asOf, .yes, .no⟩
private def ordinaryLaw : StatutoryScope := ⟨sale, some bought, .no, .yes⟩
private def consumerLaw : StatutoryScope := { ordinaryLaw with consumerGoodsRulesApply := .yes }
private def defect : DefectCase := ⟨ordinaryLaw, "Auffällige Fuge M", .material, risk.occurrence.atTime,
  .external ⟨sale.id, sale.thing, "Auffällige Fuge M", risk.occurrence.atTime, .material, .yes⟩⟩
private def consumerDefect : DefectCase := { defect with statutory := consumerLaw }
private def matter := Matter.from defect
private def deadline := dated "Ende der erfolglosen angemessenen Frist" 9 10
private def withdrawal : WithdrawalConditions := ⟨⟨defect, .yes⟩, .yes, .yes, .no, .yes, .no,
  .failedAfterAppropriateDeadline deadline.occurrence .yes⟩
private def expression := dated "Erste vollständig zurechenbare Minderung" 9 12
private def declaration (name buyer seller : String) (d : Std.Time.Day.Ordinal) : ReductionDeclaration :=
  ⟨matter, "Minderung R", buyer, seller, (dated name 9 d).occurrence, .yes⟩
private def singleDeclaration := declaration "B1 gegenüber V1" "B1" "V1" 12
private def reduction : Reduction := ⟨withdrawal, ⟨["B1"], ["V1"], .yes⟩, "Minderung R", expression,
  [singleDeclaration], .yes, .yes, .lawfullyUnobstructed .yes⟩
private def fullJoint : Reduction := { reduction with
  parties := ⟨["B1", "B2"], ["V1", "V2"], .yes⟩
  declarations := [declaration "B1 an V1" "B1" "V1" 11, declaration "B1 an V2" "B1" "V2" 11,
    declaration "B2 an V1" "B2" "V1" 11, declaration "B2 an V2 zuletzt" "B2" "V2" 12] }
private def missingOneOfFour : Reduction := { fullJoint with declarations := fullJoint.declarations.take 3 }
private def underConsumerLawAtDeclaration : PurchaseDefectRemediesAndLimitation.WarrantyContext :=
  ⟨{ consumerDefect with statutory := { consumerLaw with sale := { sale with asOf := expression.occurrence.atTime } } }, .yes⟩
private def attemptedConsumerCure : PurchaseCureAndDeadlines.Attempt := ⟨matter,
  (dated "Tatsächlich versuchte Reparatur desselben Mangels" 9 5).occurrence, .repair, "V1", "B1", .yes, .yes⟩
private def consumerException : PurchaseCureAndDeadlines.ConsumerDeadline := {
  context := underConsumerLawAtDeclaration
  manifestation := record ⟨attemptedConsumerCure, (dated "Nach einem Versuch zeigt sich ein Mangel" 9 7).occurrence, .yes⟩
}
private def consumerReduction : Reduction := { reduction with
  conditions := { withdrawal with
    context := ⟨consumerDefect, .yes⟩
    deadline := PurchaseCureAndDeadlines.consumerDeadlineFor consumerException .withdrawal } }
private def buyerActs : PurchaseDefectRemediesAndLimitation.BuyerAction :=
  ⟨reduction.actionId, sale.id, defect.defect, sale.buyer, sale.seller, expression, .reduction, .yes⟩
private def firstExpired := (dated "Zuordnung der gesetzlichen Ablaufgrenze" 9 9).calendar.day
private def pleads : PurchaseDefectRemediesAndLimitation.LimitationInvocation :=
  ⟨sale.seller, sale.id, "Ursprünglicher Anspruch U", reduction.actionId, (dated "Einrede geltend gemacht" 10 4).occurrence, .yes⟩
private def examinedLimitation : BuyerLimitationEffect := ⟨defect, buyerActs,
  .initialPerformance ⟨"Ursprünglicher Anspruch U", sale.id, sale.thing, defect.defect, firstExpired, .yes⟩,
  .actual .yes, record pleads, .no⟩
private def barredReduction : Reduction := { reduction with limitation := .reviewed examinedLimitation }

private def price : PriceValuation := ⟨matter, reduction.actionId, bought.occurrence.atTime, 100000, 125000,
  100000, "Cent", .direct .yes, .yes⟩
private def paid : PricePayment := ⟨matter, sale.buyer, sale.seller, (dated "Kaufpreiszahlung" 8 7).occurrence,
  95000, "Cent", .yes⟩
private def reimbursement : Repayment := ⟨reduction, price, ⟨[paid], .yes, .yes⟩⟩
private def useReceipt : RepaymentBenefit := ⟨matter, reduction.actionId, sale.seller, sale.buyer,
  (dated "Rechtlich erheblicher Nutzungsvorteil" 10 1).occurrence, .drawn, 123, .yes, .yes⟩
private def unpaidUse : RepaymentBenefit := { useReceipt with kind := .leftUndrawn .yes .yes }

private def warrantyConduct : SellerConduct := ⟨matter, sale.seller, .conditionGuarantee,
  (dated "Beschaffenheitsgarantie übernommen" 8 1).occurrence, .yes⟩
private def concealed : SellerConduct := ⟨matter, sale.seller, .concealment,
  (dated "Konkreten Mangel arglistig verschwiegen" 8 1).occurrence, .yes⟩
private def excludedExceptions : SellerConductFile := ⟨absent, absent⟩
private def fraudEstablished : SellerConductFile := ⟨record concealed, {}⟩
private def guaranteeEstablished : SellerConductFile := ⟨{}, record warrantyConduct⟩
private def known : BuyerKnowledge := ⟨defect, matter, sale.buyer, bought.occurrence.atTime, .yes, .no, excludedExceptions⟩
private def grosslyUnaware : BuyerKnowledge := { known with actuallyKnew := .no, remainedUnawareThroughGrossNegligence := .yes }
private def landSale : Sale := { sale with thing := "Grundstück P", asLand := .yes }
private def registryDefect : DefectCase := { defect with
  statutory := { ordinaryLaw with sale := landSale }
  defect := "Eingetragenes Recht R"
  kind := .legal
  basis := .external ⟨landSale.id, landSale.thing, "Eingetragenes Recht R", risk.occurrence.atTime, .legal, .yes⟩ }
private def registered : RegisteredRight := ⟨registryDefect, Matter.from registryDefect, registryDefect.defect, landSale.thing, .yes, .yes⟩
private def knownRegistered : BuyerKnowledge := { known with defect := registryDefect, matter := Matter.from registryDefect }

private def warranty : Guarantee := ⟨ordinaryLaw, "Garantie G", "Hersteller H", .manufacturer, .relevantAdvertising,
  (dated "Einschlägige Werbeaussage verfügbar" 7 28).occurrence, .quality "Abdichtung", .repair, .yes, .yes⟩
private def failure : GuaranteeCase := ⟨warranty.id, sale.id, sale.thing, sale.buyer, warranty.issuer, warranty.requirement,
  (dated "Undichtigkeit festgestellt" 10 4).occurrence, .yes⟩
private def ongoingGuarantee : DurabilityCase := ⟨warranty, failure, risk.occurrence.atTime,
  (dated "Letzter Tag des Garantieschutzes" 11 30).occurrence.atTime, .yes, .yes, .yes, .no⟩
private def coverageExtra : Guarantee := { warranty with requirement := .otherThanAbsenceOfDefects "Jährlicher Service innerhalb vereinbarter Zeit" }
private def guaranteeRestriction : DefectClause := ⟨matter, "Klausel A", sale.seller, .limits, "Minderung wegen M",
  bought.occurrence, .yes⟩
private def wrongFraud : SellerConductFile := ⟨record { concealed with matter := { matter with defect := "Anderer Mangel" } }, absent⟩
private def consumerClause : ConsumerClauseReview := ⟨consumerLaw, sale.id, sale.thing,
  "Klausel begrenzt gesetzliches Minderungsrecht", sale.buyer, sale.seller, bought.occurrence, .reduction,
  .firstQualifiedNotice (dated "Mangelmitteilung des Verbrauchers" 8 20).occurrence .yes, .yes⟩
private def clauseAgreedAfterNotice : ConsumerClauseReview := { consumerClause with
  conclusionOfAgreement := (dated "Abrede nach Mitteilung" 8 25).occurrence }

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem reductionExerciseHistoryAndConsumerWaiverCases :
    (reductionExerciseRule reduction).eventAt = some expression.occurrence.atTime ∧
    (minorDefectReductionRule reduction).supported = true ∧
    (jointReductionRule fullJoint).supported = true ∧
    (jointReductionRule missingOneOfFour).guard.established false = true ∧
    isOpen (jointReductionRule { missingOneOfFour with declarationsComplete := .unknown }) = true ∧
    (jointReductionRule { fullJoint with effectiveAt := dated "Fälschlich späterer Zugang" 9 13 }).guard.established false = true ∧
    (reductionExerciseRule barredReduction).guard.established false = true ∧
    (reductionExerciseRule consumerReduction).supported = true := by decide

set_option maxHeartbeats 3700000 in
set_option maxRecDepth 8192 in
theorem priceAndActualOverpaymentAreDifferentResults :
    price.reducedNumerator = 80000 * price.soundValue ∧
    (proportionalPriceRule reduction price).supported = true ∧
    (proportionalPriceRule reduction { price with reference := risk.occurrence.atTime }).guard.established false = true ∧
    (priceEstimateRule reduction { price with bases := .estimated .yes .yes }).supported = true ∧
    isOpen (priceEstimateRule reduction { price with bases := .estimated .yes .unknown }) = true ∧
    reimbursement.excess = 15000 * price.soundValue ∧
    (repaymentOfExcessRule reimbursement).supported = true ∧
    (repaymentOfExcessRule { reimbursement with payments := ⟨[], .yes, .yes⟩ }).guard.established false = true ∧
    (repaymentOfExcessRule { reimbursement with payments := ⟨[{ paid with minorUnits := 80000 }], .yes, .yes⟩ }).guard.established false = true ∧
    (repaymentBenefitRule reimbursement useReceipt).supported = true ∧
    (repaymentBenefitRule reimbursement unpaidUse).supported = true ∧
    (repaymentBenefitRule reimbursement { useReceipt with occurred := bought.occurrence }).guard.established false = true := by decide

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 8192 in
theorem knowledgeExceptionsAndKnownRegisteredRightCases :
    (actualKnowledgeBarRule known).supported = true ∧
    (actualKnowledgeBarRule { known with sellerConduct := fraudEstablished }).supported = true ∧
    (actualKnowledgeBarRule { known with examinedAt := risk.occurrence.atTime }).guard.established false = true ∧
    (grossNegligenceBarRule grosslyUnaware).supported = true ∧
    (grossNegligenceBarRule { grosslyUnaware with sellerConduct := fraudEstablished }).guard.established false = true ∧
    (grossNegligenceExceptionRule { grosslyUnaware with sellerConduct := guaranteeEstablished }).supported = true ∧
    isOpen (grossNegligenceBarRule { grosslyUnaware with sellerConduct := {} }) = true ∧
    isOpen (actualKnowledgeBarRule { known with remainedUnawareThroughGrossNegligence := .yes }) = true ∧
    (actualKnowledgeBarRule { known with defect := consumerDefect }).guard.established false = true ∧
    (consumerKnowledgeRulesInapplicableRule consumerDefect).supported = true ∧
    (actualKnowledgeBarRule knownRegistered).supported = true ∧
    (removeRegisteredRightRule registered).supported = true := by decide

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem guaranteeHolderDurabilityAndClauseExceptions :
    (guaranteeClaimRule warranty failure).supported = true ∧
    (guaranteeClaimRule warranty { failure with invokedAgainst := sale.seller }).guard.established false = true ∧
    (guaranteeDefinitionRule coverageExtra).supported = true ∧
    (guaranteeDefinitionRule { warranty with available := risk.occurrence }).guard.established false = true ∧
    (durabilityPresumptionRule ongoingGuarantee).supported = true ∧
    (durabilityPresumptionOperatesRule ongoingGuarantee).supported = true ∧
    (durabilityRebuttalRule { ongoingGuarantee with rebuttedByThisConcreteMatter := .yes }).supported = true ∧
    isOpen (durabilityPresumptionOperatesRule { ongoingGuarantee with rebuttedByThisConcreteMatter := .unknown }) = true ∧
    (durabilityPresumptionRule { ongoingGuarantee with facts := { failure with event := finalReview.occurrence } }).guard.established false = true ∧
    (clauseRelianceBarRule defect guaranteeRestriction fraudEstablished).supported = true ∧
    (clauseRelianceBarRule defect guaranteeRestriction guaranteeEstablished).supported = true ∧
    (clauseRelianceBarRule defect guaranteeRestriction wrongFraud).guard.established false = true ∧
    (consumerDepartureBarRule consumerClause).supported = true ∧
    (consumerDepartureBarRule clauseAgreedAfterNotice).guard.established false = true ∧
    (consumerDepartureBarRule { consumerClause with target := .damages }).guard.established false = true := by decide

private def demo (id description : String) (findings : List (Branch String))
    (issues : List String := []) : PackageCase :=
  ⟨"MG-" ++ id, description, findings, some asOf, [], issues⟩

private def reductionCases : List PackageCase := [
  demo "ERKLAERTE-MINDERUNG" "B1 hat die Minderung gegenüber V1 rechtswirksam ausgeübt. Die gesetzlichen Voraussetzungen werden zur vollständigen Erklärung am 12. September 2026 geprüft."
    [reductionExerciseRule reduction],
  demo "UNERHEBLICHER-MANGEL" "Die Fuge ist rechtlich unerheblich mangelhaft. Die nach Ablauf der erfolglosen Frist zugegangene Minderung wird gesondert vom Rücktritt geprüft."
    [minorDefectReductionRule reduction],
  demo "ALLE-VIER-ERKLAERUNGSBEZIEHUNGEN" "Auf jeder Seite sind zwei Personen beteiligt. Der letzte zugeordnete Zugang ist am 12. September."
    [jointReductionRule fullJoint, reductionExerciseRule fullJoint],
  demo "LETZTE-ERKLAERUNG-FEHLT" "Drei der vier erforderlichen Erklärungsbeziehungen sind belegt. Die geschlossene Fallakte belegt die vierte nicht."
    [jointReductionRule missingOneOfFour],
  demo "LETZTE-ERKLAERUNG-OFFEN" "Drei der vier Erklärungsbeziehungen sind belegt. Ob alle weiteren Erklärungen erfasst sind, bleibt offen."
    [jointReductionRule { missingOneOfFour with declarationsComplete := .unknown }],
  demo "VERSPAETETE-WIRKUNG-FALSCH-ZUGEORDNET" "Obwohl alle nötigen Erklärungen am 12. September belegt sind, wurde der 13. September als erster wirksamer Zeitpunkt angegeben."
    [jointReductionRule { fullJoint with effectiveAt := dated "Fälschlich späterer Zugang" 9 13 }],
  demo "VERJAEHRUNGSEINREDE-438-ABSATZ-5" "Die Fallakte ordnet der Minderung eine wirksam erhobene Einrede über einen bereits verjährten Leistungsanspruch zu."
    [reductionExerciseRule barredReduction],
  demo "VERBRAUCHER-475D-EIN-VERSUCH" "Im Verbrauchsgüterkauf ist der Mangel nach einem tatsächlich unternommenen Reparaturversuch aufgetreten. Die am Erklärungsdatum belegte Fristausnahme verweist auf § 475d."
    [reductionExerciseRule consumerReduction],
  demo "PREIS-VERHAELTNIS-VERTRAGSABSCHLUSS" "Bei Vertragsschluss beträgt der Kaufpreis 100.000 Cent, der mangelfreie Wert 125.000 Cent und der tatsächliche Wert 100.000 Cent."
    [proportionalPriceRule reduction price],
  demo "WERTE-PASSEN-NICHT-ZUM-VERTRAGSTAG" "Die genannten Werte stammen vom späteren Gefahrübergang. Ihre Übertragbarkeit auf den Vertragsschluss ist nicht festgestellt."
    [proportionalPriceRule reduction { price with reference := risk.occurrence.atTime }],
  demo "ERFORDERLICHE-SCHAETZUNG" "Die Wertschätzung ist ausdrücklich erforderlich und rechtlich zum Vertragsschluss zugeordnet."
    [priceEstimateRule reduction { price with bases := .estimated .yes .yes },
      proportionalPriceRule reduction { price with bases := .estimated .yes .yes }],
  demo "SCHAETZUNG-METHODE-OFFEN" "Die Werte müssen geschätzt werden. Ein Beleg für die rechtliche Eignung der eingesetzten Schätzung fehlt."
    [priceEstimateRule reduction { price with bases := .estimated .yes .unknown }],
  demo "MEHRBETRAG-TATSAECHLICH-GEZAHLT" "Bei gemindertem Preis von 80.000 Cent hat der Käufer tatsächlich 95.000 Cent auf den Preis gezahlt."
    [proportionalPriceRule reduction price, repaymentOfExcessRule reimbursement],
  demo "KEINE-ZAHLUNG-GESCHLOSSENE-AKTE" "Die vollständige Akte belegt keine tatsächliche Kaufpreiszahlung. Auswirkungen auf die Kaufpreispflicht bleiben gesondert prüfbar."
    [proportionalPriceRule reduction price, repaymentOfExcessRule { reimbursement with payments := ⟨[], .yes, .yes⟩ }],
  demo "GENAU-GEMINDERTEN-PREIS-GEZAHLT" "Die genau zugeordnete Zahlung entspricht dem geminderten Kaufpreis."
    [repaymentOfExcessRule { reimbursement with payments := ⟨[{ paid with minorUnits := 80000 }], .yes, .yes⟩ }],
  demo "ZAHLUNG-DOPPELT-ERFASST" "Die Fallakte übermittelt denselben tatsächlich ausgeführten Zahlungsvorgang zweimal."
    [repaymentOfExcessRule { reimbursement with payments := ⟨[paid, paid], .yes, .yes⟩ }],
  demo "NUTZUNGEN-AUS-MEHRBETRAG" "Der Verkäufer hat aus gerade dem zugeordneten Mehrbetrag nach Zufluss einen konkret bewerteten Nutzungsvorteil gezogen."
    [repaymentBenefitRule reimbursement useReceipt],
  demo "NICHT-GEZOGENE-NUTZUNGEN" "Eine Nutzung des geleisteten Mehrbetrags wäre möglich gewesen. Die Verletzung des einschlägigen Sorgfaltsmaßstabs für genau diesen Zeitraum ist rechtlich festgestellt."
    [repaymentBenefitRule reimbursement unpaidUse],
  demo "NUTZUNGEN-VOR-ZAHLUNG" "Der benannte Vorteil wird einem Zeitpunkt vor Zufluss des Mehrbetrags zugerechnet."
    [repaymentBenefitRule reimbursement { useReceipt with occurred := bought.occurrence }]]

private def knowledgeCases : List PackageCase := [
  demo "KENNTNIS-BEI-VERTRAGSSCHLUSS" "B1 kannte beim Vertragsschluss gerade den später geltend gemachten Mangel."
    [actualKnowledgeBarRule known],
  demo "KENNTNIS-ERST-SPAETER" "Der einzige Kenntnisbefund gehört zum späteren Gefahrübergang."
    [actualKnowledgeBarRule { known with examinedAt := risk.occurrence.atTime }],
  demo "KENNTNIS-UND-ARGLIST-GETRENNTE-FAELLE" "Käuferkenntnis bei Vertragsschluss und die rechtlich zugeordnete Verkäuferhandlung sind beide für den konkreten Fall belegt. Die Ausnahme zur grob fahrlässigen Unkenntnis ist von tatsächlicher Kenntnis getrennt."
    [actualKnowledgeBarRule { known with sellerConduct := fraudEstablished }],
  demo "GROBE-FAHRLAESSIGKEIT-OHNE-AUSNAHME" "Der Mangel blieb infolge grober Fahrlässigkeit unbekannt. Die vollständige Fallakte schließt Verkäuferarglist und übernommene Beschaffenheitsgarantie in diesem Umfang aus."
    [grossNegligenceBarRule grosslyUnaware],
  demo "GROBE-FAHRLAESSIGKEIT-AUSNAHME-ARGLIST" "Trotz grob fahrlässiger Unkenntnis ist arglistiges Verschweigen des konkreten Mangels durch den Verkäufer rechtlich eingeordnet."
    [grossNegligenceBarRule { grosslyUnaware with sellerConduct := fraudEstablished },
      grossNegligenceExceptionRule { grosslyUnaware with sellerConduct := fraudEstablished }],
  demo "GROBE-FAHRLAESSIGKEIT-AUSNAHME-GARANTIE" "Für die genau betroffene Beschaffenheit hat der Verkäufer eine einschlägige Garantie übernommen."
    [grossNegligenceExceptionRule { grosslyUnaware with sellerConduct := guaranteeEstablished }],
  demo "GROBE-FAHRLAESSIGKEIT-AUSNAHMEN-OFFEN" "Grob fahrlässige Unkenntnis ist festgestellt. Weder Arglist noch Beschaffenheitsgarantie wurden vollständig geprüft."
    [grossNegligenceBarRule { grosslyUnaware with sellerConduct := {} }],
  demo "KENNTNISBELEGE-WIDERSPRECHEN" "Die Akte behauptet tatsächliche Kenntnis und zugleich durch grobe Fahrlässigkeit fortbestehende Unkenntnis des gleichen Mangels beim Vertragsschluss."
    [actualKnowledgeBarRule { known with remainedUnawareThroughGrossNegligence := .yes }],
  demo "VERBRAUCHER-442-NICHT-ANWENDBAR" "Derselbe Kenntnisbefund betrifft einen Verbrauchsgüterkauf, für den § 475 Abs. 3 Satz 2 eingreift."
    [actualKnowledgeBarRule { known with defect := consumerDefect }, consumerKnowledgeRulesInapplicableRule consumerDefect],
  demo "BEKANNTES-GRUNDBUCHRECHT-BESEITIGEN" "Ein konkret eingetragenes Recht am erworbenen Grundstück war dem Käufer bekannt. Der Kauf enthält für das geprüfte Recht rechtlich festgestellt eine Beseitigungspflicht."
    [actualKnowledgeBarRule knownRegistered, removeRegisteredRightRule registered],
  demo "GRUNDBUCHEINTRAG-OFFEN" "Die Zuordnung zum Grundstück ist belegt. Der tatsächliche Registereintrag bleibt offen."
    [removeRegisteredRightRule { registered with entryConfirmed := .unknown }]]

private def guaranteeCases : List PackageCase := [
  demo "HERSTELLERGARANTIE-GEGEN-HERSTELLER" "Die vor Vertragsschluss verfügbare Werbung ordnet die qualifizierte Nachbesserungszusage dem Hersteller zu. Der passende Garantiefall ist belegt."
    [guaranteeDefinitionRule warranty, guaranteeClaimRule warranty failure],
  demo "HERSTELLERGARANTIE-FALSCHER-GEGNER" "Die Herstellergarantie wird versehentlich als Garantieanspruch gegen den Verkäufer geltend gemacht."
    [guaranteeClaimRule warranty { failure with invokedAgainst := sale.seller }],
  demo "GARANTIERTE-ZUSATZANFORDERUNG" "Die Zusage betrifft die vereinbarte jährliche Dienstleistung innerhalb einer bestimmten Zeit. Ihr gesetzlicher Mängelbezug ist kein Tatbestandsmerkmal des geprüften Garantiefalls."
    [guaranteeDefinitionRule coverageExtra, guaranteeClaimRule coverageExtra { failure with requirement := coverageExtra.requirement }],
  demo "GARANTIE-WERBUNG-ERST-SPAETER" "Die einschlägige Werbung war erst nach Vertragsschluss verfügbar."
    [guaranteeDefinitionRule { warranty with available := risk.occurrence }]
    ["Eine eigenständige spätere Zusage wird gesondert rechtlich eingeordnet."],
  demo "HALTBARKEIT-MANGEL-IN-GARANTIEZEIT" "Die konkrete zugesagte Eigenschaft hält innerhalb der rechtlich bestimmten Garantiezeit nicht. Ein rechtlich zugeordneter Gegenbeweis ist ausgeschlossen."
    [durabilityPresumptionRule ongoingGuarantee, durabilityPresumptionOperatesRule ongoingGuarantee],
  demo "HALTBARKEIT-GEGENBEWEIS" "Der während der Garantiezeit festgestellte Sachmangel trägt den Vermutungstatbestand. Ein passender Gegenbeweis ist rechtlich bestätigt."
    [durabilityPresumptionRule { ongoingGuarantee with rebuttedByThisConcreteMatter := .yes },
      durabilityRebuttalRule { ongoingGuarantee with rebuttedByThisConcreteMatter := .yes },
      durabilityPresumptionOperatesRule { ongoingGuarantee with rebuttedByThisConcreteMatter := .yes }],
  demo "HALTBARKEIT-GEGENBEWEIS-OFFEN" "Der Sachmangel zeigt sich innerhalb der Garantie. Die Beweislage für die konkrete Widerlegung ist offen."
    [durabilityPresumptionRule ongoingGuarantee,
      durabilityPresumptionOperatesRule { ongoingGuarantee with rebuttedByThisConcreteMatter := .unknown }],
  demo "HALTBARKEIT-AUSSERHALB-ZEITRAUM" "Der Mangel zeigt sich erst nach Ende der Garantie."
    [durabilityPresumptionRule { ongoingGuarantee with facts := { failure with event := finalReview.occurrence } }],
  demo "KLAUSEL-ARGLIST-GLEICHER-MANGEL" "Der Verkäufer hat den von der Beschränkung erfassten Mangel arglistig verschwiegen."
    [clauseRelianceBarRule defect guaranteeRestriction fraudEstablished],
  demo "KLAUSEL-BESCHAFFENHEITSGARANTIE" "Der Verkäufer hat im geprüften Ausschnitt eine Beschaffenheitsgarantie übernommen. Die Beschränkung würde gerade diese Rechtsfolgen betreffen."
    [clauseRelianceBarRule defect guaranteeRestriction guaranteeEstablished],
  demo "KLAUSEL-ARGLIST-ANDERER-MANGEL" "Der Arglistbeleg gehört zu einem anderen Mangel. Für den geprüften Mangel ist keine einschlägige Garantie übernommen."
    [clauseRelianceBarRule defect guaranteeRestriction wrongFraud],
  demo "KLAUSEL-AUSNAHMEN-OFFEN" "Die konkrete Beschränkung ist zugeordnet. Verkäuferarglist und Garantie sind noch nicht beurteilt."
    [clauseRelianceBarRule defect guaranteeRestriction {}],
  demo "VERBRAUCHER-KLAUSEL-VOR-MANGELMITTEILUNG" "Die konkret benachteiligende Abrede zum Minderungsrecht wurde vor der fallbezogen belegten Mangelmitteilung geschlossen."
    [consumerDepartureBarRule consumerClause],
  demo "VERBRAUCHER-GARANTIEKLAUSEL-VOR-MITTEILUNG" "Eine unmittelbar benachteiligende Abrede betrifft den einschlägigen Garantieanspruch. Sie wurde vor der konkreten Mangelmitteilung geschlossen."
    [consumerDepartureBarRule { consumerClause with target := .guarantee, subjectOfClause := "Garantieschutz vertraglich eingeschränkt" }],
  demo "VERBRAUCHER-KLAUSEL-NACH-MANGELMITTEILUNG" "Die benachteiligende Abrede wurde erst nach der Mangelmitteilung getroffen. Die allgemeine Klauselprüfung bleibt eigenständig."
    [consumerDepartureBarRule clauseAgreedAfterNotice],
  demo "VERBRAUCHER-KLAUSEL-SCHADENSERSATZ" "Die geprüfte Abrede ist ausschließlich eine Schadensersatzbegrenzung. § 476 Abs. 3 und die gesondert einschlägige AGB-Prüfung begrenzen den Prüfweg."
    [consumerDepartureBarRule { consumerClause with target := .damages }]]

def package : Package := {
  id := "purchase-price-reduction-and-warranties"
  title := "Kaufpreisminderung, Kenntnis, Garantie und Haftungsausschluss (§§ 441–444 BGB)"
  cases := reductionCases ++ knowledgeCases ++ guaranteeCases
}

end GermanLegalLean.BGB.PurchasePriceReductionAndWarranties
