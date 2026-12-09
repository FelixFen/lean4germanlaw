import GermanLegalLean.Statutes.BGB.LeaseTermEndAndRenewal
import GermanLegalLean.Statutes.BGB.LeaseUseExpensesAndThirdParty
import GermanLegalLean.Statutes.BGB.MortgageEstablishmentAndScope

namespace GermanLegalLean.BGB.LeaseReturnAndSettlement

open LeaseTermEndAndRenewal (LeaseEndRef LeaseEnding)
open LeaseObligationsAndRentReduction (LeaseRef LeaseContext Interval)
open LeaseUseExpensesAndThirdParty (ActualThirdUse)
open MortgageEstablishmentAndScope (Money)
open PerformanceBreach (Occurrence Record)
open Obligations (Datum)

abbrev tenantReturnSource := "bgb.546.1.1.tenant-must-return-rented-thing-after-lease-ends"
abbrev thirdPartyReturnSource := "bgb.546.2.1.direct-return-from-third-party-in-possession-through-tenant"
abbrev withholdingSource := "bgb.546a.1.1.landlord-can-demand-compensation-for-withholding-period"
abbrev agreedRentSource := "bgb.546a.1.1.compensation-measured-by-agreed-rent"
abbrev localRentSource := "bgb.546a.1.1.compensation-measured-by-customary-rent-for-comparable-things"
abbrev additionalLossSource := "bgb.546a.2.1.additional-damages-remain-available-on-their-own-basis"
abbrev prepaidReturnSource := "bgb.547.1.1.repay-rent-prepaid-for-period-after-end"
abbrev prepaidInterestSource := "bgb.547.1.1.refund-bears-interest-from-receipt"
abbrev enrichmentRefundSource := "bgb.547.1.2.enrichment-refund-if-landlord-not-responsible-for-end"
abbrev forbiddenClauseSource := "bgb.547.2.1.adverse-residential-agreement-ineffective"

private def fact (src label : String) (e : Evidence) : Guard := .fact label e [src]
private def gap (src label : String) : Guard := fact src label .unknown
private def emit (id : String) (sources : List String) (subject outcome : String) (g : Guard)
    (eventAt : Option Tick := none) : Branch String :=
  ⟨id,sources,subject,outcome,g,if g.established then eventAt else none⟩

structure ReturnRef where
  ended : LeaseEndRef
  id : String
  extent : String
  deriving BEq, Repr

structure ReturnReview where
  lease : LeaseContext
  ending : LeaseEnding
  ref : ReturnRef
  asOf : Tick
  contractActuallyObligesThisScopeOfReturn : Evidence := .unknown
  deriving Repr

def ReturnReview.applies (r : ReturnReview) (src : String) : Guard := .all [
  r.ending.final r.lease r.asOf src,
  .check "Rückgabe betrifft gerade diese Mietsache, dieses Mietende und den bezeichneten Umfang"
    (r.ref.ended == r.ending.ref && !r.ref.id.isEmpty && !r.ref.extent.isEmpty),
  fact src "Die Rückgabe dieses mietvertraglich überlassenen Gegenstands ist im bezeichneten Umfang rechtlich zugeordnet"
    r.contractActuallyObligesThisScopeOfReturn]

def ReturnReview.subject (r : ReturnReview) : String := r.lease.key.subject ++ " · " ++ r.ref.extent

structure ReturnPerformance where
  ref : ReturnRef
  actingForTenant : String
  recipient : String
  occurred : Occurrence
  personAccountableOnTenantSide : Evidence := .unknown
  landlordHasLegallyReceivedThisPropertyBack : Evidence := .unknown
  legallySatisfiesExactlyThisScope : Evidence := .unknown
  deriving Repr

def ReturnPerformance.qualifies (p : ReturnPerformance) (r : ReturnReview) (when : Tick) (src : String) : Guard := .all [
  .check "Rückgabe der genau betroffenen Mietsache betrifft diesen Vertrag und Prüfzeitraum"
    (p.ref == r.ref && !p.actingForTenant.isEmpty && !p.recipient.isEmpty && !p.occurred.name.isEmpty &&
      r.lease.formation.atTime ≤ p.occurred.atTime && when ≤ r.asOf),
  p.occurred.observed when "Tatsächliche Rückgabe der konkreten Mietsache" [src],
  fact src "Der konkrete Akt ist der Rückgabepflicht des Mieters zuzuordnen" p.personAccountableOnTenantSide,
  fact src "Der Vermieter hat die Sache selbst oder über den beurteilten Empfangsberechtigten zurückerhalten"
    p.landlordHasLegallyReceivedThisPropertyBack,
  fact src "Der rechtlich beurteilte Rückgabeakt erfüllt gerade diesen Umfang der Rückgabepflicht"
    p.legallySatisfiesExactlyThisScope]

structure ReturnRecord where
  ref : ReturnRef
  auditedThrough : Tick
  actions : Record ReturnPerformance := {}
  deriving Repr

def ReturnRecord.returnedBy (d : ReturnRecord) (r : ReturnReview) (when : Tick) (src : String) : Guard :=
  if d.ref != r.ref || r.asOf < d.auditedThrough then
    gap src "Rückgabeakte gehört genau zu diesem Vertrag, Gegenstand und Bewertungszeitpunkt"
  else
    let other := fact src "Eine weitere einschlägige Rückgabehandlung ist in Betracht zu ziehen"
      (if when ≤ d.auditedThrough then absentEvidence d.actions.closed else .unknown)
    match d.actions.selected with
    | none => other
    | some proof => .any [proof.qualifies r when src,other]

def tenantReturnRules (r : ReturnReview) (dossier : ReturnRecord) : List (Branch String) :=
  let arises := r.applies tenantReturnSource
  let returned := dossier.returnedBy r r.asOf tenantReturnSource
  [emit "546-tenant-return-obligation-arises-after-lease-end" [tenantReturnSource] r.subject
    "Mit der rechtlich festgestellten Beendigung entsteht die Pflicht des Mieters zur Rückgabe der Mietsache im bezeichneten Umfang."
    arises (some r.ending.exclusiveEnd.event.atTime),
   emit "546-as-of-tenant-return-is-still-owed" [tenantReturnSource] r.subject
    "Die konkret bezeichnete Rückgabepflicht ist am Bewertungszeitpunkt noch zu erfüllen."
    (.all [arises,.deny returned]) (some r.asOf),
   emit "546-return-obligation-is-satisfied-by-documented-return" [tenantReturnSource] r.subject
    "Die konkrete Rückgabepflicht ist nach der zeitlich zugeordneten Rückgabe erfüllt."
    (.all [arises,returned]) (dossier.actions.selected.map (·.occurred.atTime))]

inductive ThirdDerivation where
  | assessed (legallyDerivedFromTheTenantsTransfer : Evidence)
  | fromSection540 (transfer : ActualThirdUse)
  deriving Repr

structure ThirdPossession where
  ref : ReturnRef
  thirdUser : String
  receivedUse : Occurrence
  derives : ThirdDerivation := .assessed .unknown
  currentActualPossessionSupportsReturn : Evidence := .unknown
  deriving Repr

def ThirdPossession.demandable (p : ThirdPossession) (r : ReturnReview) : Guard := .all [
  r.applies thirdPartyReturnSource,
  .check "Der Rückgabeanspruch gegen diesen Dritten betrifft dieselbe Mietsache und das geprüfte Mietende"
    (p.ref == r.ref && !p.thirdUser.isEmpty && p.thirdUser != r.lease.key.tenant && p.thirdUser != r.lease.key.landlord &&
      !p.receivedUse.name.isEmpty && r.lease.formation.atTime ≤ p.receivedUse.atTime),
  p.receivedUse.observed r.asOf "Tatsächlich zugeordnete Überlassung des Gebrauchs an den Dritten" [thirdPartyReturnSource],
  (match p.derives with
  | .assessed verified => fact thirdPartyReturnSource "Der Besitz oder die Nutzungsmöglichkeit dieses Dritten wurde gerade vom Mieter abgeleitet" verified
  | .fromSection540 actual => .all [
    .check "Die tatsächlich geprüfte Gebrauchsüberlassung gehört zu diesem Dritten, dieser Sache und dem erfassten Umfang"
      (actual.plan.ref.lease == r.lease.key && actual.plan.ref.user == p.thirdUser && actual.plan.ref.grantedExtent == r.ref.extent &&
        actual.actualGrant.name == p.receivedUse.name && actual.actualGrant.atTime == p.receivedUse.atTime),
    actual.inEffect r.lease p.receivedUse.atTime]),
  fact thirdPartyReturnSource "Die Mietsache kann im geprüften Umfang vom konkret identifizierten Dritten tatsächlich und rechtlich zurückgefordert werden"
    p.currentActualPossessionSupportsReturn]

def thirdReturnRule (p : ThirdPossession) (r : ReturnReview) : Branch String :=
  emit "546-landlord-can-demand-return-from-identified-third-party" [thirdPartyReturnSource] (r.subject ++ " · " ++ p.thirdUser)
    "Nach Beendigung kann der Vermieter die konkret bezeichnete Mietsache auch von diesem rechtlich zugeordneten Dritten zurückfordern."
    (p.demandable r) (some r.asOf)

structure Withholding where
  ref : ReturnRef
  period : Interval
  queriedAt : Tick
  notReturnedForThisScope : Evidence := .unknown
  landlordLegallyWantsBackThisThing : Evidence := .unknown
  legallyQualifiesAsWithholding : Evidence := .unknown
  deriving Repr

def Withholding.during (v : Withholding) (r : ReturnReview) (returned : ReturnRecord) : Guard :=
  let src := withholdingSource
  let fromReturnDossier := Guard.deny (returned.returnedBy r v.queriedAt src)
  let absent := fact src "Genau diese Mietsache ist im geprüften Umfang tatsächlich noch nicht zurückgegeben"
    v.notReturnedForThisScope
  let corroborated :=
    if (fromReturnDossier.established false && absent.established) || (fromReturnDossier.established && absent.established false) ||
        v.notReturnedForThisScope == .disputed || fromReturnDossier.gaps.any (·.evidence == .disputed) then
      fact src "Für Rückgabe und fortdauernde Nichtrückgabe desselben Gegenstands sind zum maßgeblichen Zeitpunkt widersprüchliche Belege erfasst" .disputed
    else if absent.established || absent.established false then absent else fromReturnDossier
  .all [r.applies src,
    .check "Entschädigung betrifft die bezeichnete Mietsache nach dem wirksamen Ende genau dieses Mietverhältnisses"
      (v.ref == r.ref && r.ending.exclusiveEnd.event.atTime ≤ v.period.beginsAt && v.queriedAt ≤ r.asOf),
    v.period.contains v.queriedAt src "Rechtlich eingegrenzter Zeitraum der konkret beurteilten Vorenthaltung",
    corroborated,
    fact src "Die Sache wird dem Vermieter gegen seinen für den Zeitraum einschlägigen Rücknahmewillen vorenthalten"
      v.landlordLegallyWantsBackThisThing,
    fact src "Die unterbliebene Rückgabe ist in dieser Lage rechtlich als Vorenthaltung nach Beendigung beurteilt"
      v.legallyQualifiesAsWithholding]

inductive RentMeasure where
  | promised | locallyCustomary
  deriving BEq, Repr

def RentMeasure.source : RentMeasure → String
  | .promised => agreedRentSource
  | .locallyCustomary => localRentSource

structure RentalAmount where
  ref : ReturnRef
  measure : RentMeasure
  designatedPeriodFrom : Tick
  designatedPeriodUntil : Tick
  amount : Datum Money := .unknown
  legallyRepresentsThisMeasureForThisScope : Evidence := .unknown
  deriving Repr

def RentalAmount.supports (c : RentalAmount) (r : ReturnReview) (v : Withholding) : Guard :=
  let src := c.measure.source
  .all [.check "Bemessung gilt in der beurteilten Einheit und Dauer genau für diesen Umfang der Vorenthaltung"
    (c.ref == r.ref && v.period.beginsAt ≤ c.designatedPeriodFrom && c.designatedPeriodFrom < c.designatedPeriodUntil &&
      (v.period.endsBefore.map fun upper => decide (c.designatedPeriodUntil ≤ upper)).getD true),
    (if c.designatedPeriodUntil ≤ min r.asOf v.period.observedThrough + 1 then .top else
      gap src "Die für diesen Mietbetrag bezifferte Dauer der Vorenthaltung ist noch nicht vollständig beobachtet"),
    c.amount.checked "Rechtlich bestimmter Betrag für den geprüften Zeitraum der Vorenthaltung" [src] fun money =>
      .check "Bezeichnete Bemessung hat einen positiven Betrag in einer benannten Einheit" money.positive,
    fact src (match c.measure with
    | .promised => "Betrag ist für genau diesen Zeitraum und Umfang die rechtlich maßgebliche vereinbarte Miete"
    | .locallyCustomary => "Betrag ist für dieselbe Zeit die rechtlich ermittelte ortsübliche Miete für vergleichbare Sachen")
      c.legallyRepresentsThisMeasureForThisScope]

structure CompensationReview where
  returned : ReturnRecord
  withholding : Withholding
  promised : Option RentalAmount := none
  locallyCustomary : Option RentalAmount := none
  deriving Repr

def CompensationReview.entitled (c : CompensationReview) (r : ReturnReview) : Guard :=
  c.withholding.during r c.returned

def CompensationReview.measureFor (c : CompensationReview) (r : ReturnReview) (measure : RentMeasure) : Guard :=
  let record := match measure with | .promised => c.promised | .locallyCustomary => c.locallyCustomary
  let possessionContinued (value : RentalAmount) :=
    let returned := c.returned.returnedBy r (value.designatedPeriodUntil - 1) measure.source
    if returned.established || returned.gaps.any (·.evidence == .disputed) then
      fact measure.source "Rückgabe und behauptete Vorenthaltungsdauer für den bezifferten Zeitraum widersprechen einander" .disputed
    else .top
  .all [c.entitled r,
    match record with
    | some amount => .all [.check "Der Berechnungsbeleg verwendet den benannten gesetzlichen Maßstab" (amount.measure == measure),
        amount.supports r c.withholding,possessionContinued amount]
    | none => gap measure.source "Konkreter Betrag nach dem für diese Berechnung bezeichneten Maßstab"]

def CompensationReview.findings (c : CompensationReview) (r : ReturnReview) : List (Branch String) :=
  let figure (a : Option RentalAmount) := match a.bind (·.amount.value?) with
    | some money => s!" mit {money.units} {money.currencyUnit}"
    | none => ""
  let time := some c.withholding.queriedAt
  [emit "546a-landlord-has-statutory-withholding-compensation" [withholdingSource] r.subject
    "Für die festgestellte Vorenthaltung kann der Vermieter Entschädigung nach einem der gesetzlichen Mietmaßstäbe verlangen."
    (c.entitled r) time,
   emit "546a-agreed-rent-as-one-measure" [withholdingSource,agreedRentSource] r.subject
    ("Nach dem Maßstab der vereinbarten Miete ist diese Entschädigung" ++ figure c.promised ++ " bestimmt.")
    (c.measureFor r .promised) time,
   emit "546a-local-comparable-rent-as-one-measure" [withholdingSource,localRentSource] r.subject
    ("Nach dem Maßstab der ortsüblichen Miete für vergleichbare Sachen ist dieselbe Entschädigung" ++ figure c.locallyCustomary ++ " bestimmt.")
    (c.measureFor r .locallyCustomary) time]

inductive FurtherDamagesBasis where
  | assessed (requirementsOfIndependentCauseOfActionMet : Evidence)
  | fromSection280 (performance : PerformanceBreach.Facts) (identityOfLossInBothProceedings : Evidence)
  deriving Repr

structure FurtherLoss where
  ref : ReturnRef
  claim : String
  appeared : Occurrence
  legallyAdditionalDamageFromWithholding : Evidence := .unknown
  passesApplicableFurtherLossRestrictions : Evidence := .unknown
  basis : FurtherDamagesBasis := .assessed .unknown
  deriving Repr

def FurtherLoss.independentBasis (d : FurtherLoss) (r : ReturnReview) : Guard :=
  match d.basis with
  | .assessed verified => fact additionalLossSource "Voraussetzungen der gesondert bezeichneten Anspruchsgrundlage für diesen weiteren Schaden sind geprüft" verified
  | .fromSection280 facts same => .all [
    .check "Die Schadensprüfung betrifft genau die konkrete Rückgabepflicht, ihre Parteien und den eingetretenen Schaden"
      (facts.obligation == r.ref.id && facts.creditor == r.lease.key.landlord && facts.debtor == r.lease.key.tenant &&
        facts.loss.observedAt == some d.appeared.atTime && d.appeared.atTime ≤ facts.asOf && facts.asOf ≤ r.asOf),
    fact additionalLossSource "Konkret geprüfte weitere Schadensposition ist in beiden Akten dieselbe" same,
    match facts.damageRules.find? (·.id == "damage-for-delay") with
    | some rule => rule.guard
    | none => gap additionalLossSource "Schadensersatz wegen Verletzung gerade der konkreten Rückgabepflicht"]

def FurtherLoss.recoverable (d : FurtherLoss) (r : ReturnReview) (c : CompensationReview) : Guard := .all [
  c.entitled r,
  .check "Gesonderte Schadensposition ist eindeutig diesem Vertrag und der einschlägigen Vorenthaltung zugeordnet"
    (d.ref == r.ref && !d.claim.isEmpty && !d.appeared.name.isEmpty &&
      c.withholding.period.beginsAt ≤ d.appeared.atTime),
  d.appeared.observed r.asOf "Tatsächlich eingetretener weiterer Schaden aus der Vorenthaltung" [additionalLossSource],
  fact additionalLossSource "Die bezeichnete Vorenthaltung verursacht die konkrete zusätzliche Schadensposition im geltend gemachten Umfang"
    d.legallyAdditionalDamageFromWithholding,
  d.independentBasis r,
  fact additionalLossSource "Einschlägige Schutzregelungen zu weiterem Schaden, insbesondere § 571 bei Wohnraum, sind gesondert geprüft"
    d.passesApplicableFurtherLossRestrictions]

def additionalLossRules (d : FurtherLoss) (r : ReturnReview) (c : CompensationReview) : List (Branch String) :=
  [emit "546a-further-damages-are-not-excluded-by-compensation" [additionalLossSource] r.subject
    "Die Entschädigungsregel lässt die Geltendmachung eines anderweitig begründeten weiteren Schadens zu."
    (c.entitled r) (some c.withholding.queriedAt),
   emit "546a-independent-additional-loss-is-compensable" [additionalLossSource] (r.subject ++ " · " ++ d.claim)
    "Die gesondert belegte zusätzliche Schadensposition kann nach der im Fall beurteilten Rechtsgrundlage geltend gemacht werden."
    (d.recoverable r c) (some d.appeared.atTime)]

structure AdvanceRent where
  ended : LeaseEndRef
  paidPortionId : String
  payer : String
  receiver : String
  received : Occurrence
  originalPayment : Money
  allocatedRefundablePortion : Money
  periodFrom : Tick
  periodUntil : Tick
  legallyReceivedAsPrepaidRentByLandlord : Evidence := .unknown
  legallyAttributedToThisPostEndRentalPeriod : Evidence := .unknown
  deriving Repr

def AdvanceRent.qualifies (p : AdvanceRent) (l : LeaseContext) (ended : LeaseEnding) (asOf : Tick) : Guard := .all [
  ended.final l asOf prepaidReturnSource,
  .check "Vorausentrichtete Miete betrifft genau dieses Mietverhältnis, seinen Mieter und einen Zeitraum nach Beendigung"
    (p.ended == ended.ref && p.payer == l.key.tenant && !p.receiver.isEmpty && !p.paidPortionId.isEmpty &&
      !p.received.name.isEmpty && l.formation.atTime ≤ p.received.atTime && p.received.atTime < p.periodFrom &&
      ended.exclusiveEnd.event.atTime ≤ p.periodFrom && p.periodFrom < p.periodUntil),
  .check "Nur der identifizierte Teil des tatsächlich vorausgezahlten Betrags ist in derselben Zahlungseinheit zugeordnet"
    (p.originalPayment.positive && p.allocatedRefundablePortion.positive &&
      p.originalPayment.currencyUnit == p.allocatedRefundablePortion.currencyUnit &&
      p.allocatedRefundablePortion.units ≤ p.originalPayment.units),
  p.received.observed asOf "Tatsächlicher, dem Vermieter zugeordneter Empfang der Vorauszahlung" [prepaidReturnSource],
  fact prepaidReturnSource "Der Vermieter hat den Betrag als vorausbezahlte Miete aus diesem Vertrag erhalten"
    p.legallyReceivedAsPrepaidRentByLandlord,
  fact prepaidReturnSource "Der aus einem möglicherweise gemischten Betrag abgegrenzte Teil entfällt rechtlich auf den Zeitraum nach Beendigung"
    p.legallyAttributedToThisPostEndRentalPeriod]

structure EndingResponsibility where
  ended : LeaseEndRef
  assessedEndAt : Tick
  landlord : String
  responsibleForThisEnd : Evidence := .unknown
  deriving Repr

def EndingResponsibility.applies (r : EndingResponsibility) (e : LeaseEnding) (l : LeaseContext) : Guard :=
  if r.ended == e.ref && r.landlord == l.key.landlord && r.assessedEndAt == e.exclusiveEnd.event.atTime then
    fact enrichmentRefundSource "Der Vermieter hat die konkret geprüfte Beendigung zu vertreten" r.responsibleForThisEnd
  else gap enrichmentRefundSource "Vertretenmüssen des Vermieters ist für genau diese Beendigung zu beurteilen"

structure EnrichmentAssessment where
  ended : LeaseEndRef
  paidPortion : String
  asOf : Tick
  articleOfRestitution : String
  everythingRelevantCurrentlyRecoverable : Evidence := .unknown
  deriving Repr

def EnrichmentAssessment.recoverable (b : EnrichmentAssessment) (p : AdvanceRent) (asOf : Tick) : Guard :=
  if b.ended == p.ended && b.paidPortion == p.paidPortionId && b.asOf == asOf && !b.articleOfRestitution.isEmpty then
    fact enrichmentRefundSource "Das aus genau der Mietvorauszahlung Erlangte ist im bezeichneten Umfang nach Bereicherungsrecht herauszugeben"
      b.everythingRelevantCurrentlyRecoverable
  else gap enrichmentRefundSource "Bereicherungsrechtlich zu beurteilendes Erlangtes aus genau dieser vorausbezahlten Mietportion"

structure RefundReview where
  lease : LeaseContext
  ending : LeaseEnding
  payment : AdvanceRent
  asOf : Tick
  responsibility : Option EndingResponsibility := none
  enrichment : Option EnrichmentAssessment := none
  otherInterestRateLegallyDetermined : Evidence := .unknown
  deriving Repr

def RefundReview.landlordResponsible (r : RefundReview) : Guard :=
  match r.responsibility with
  | some supplied => supplied.applies r.ending r.lease
  | none => gap enrichmentRefundSource "Rechtliches Vertretenmüssen des Vermieters für die konkret geprüfte Beendigung"

def RefundReview.fullRepayment (r : RefundReview) : Guard := .all [
  r.payment.qualifies r.lease r.ending r.asOf,r.landlordResponsible]

def RefundReview.viaEnrichment (r : RefundReview) : Guard := .all [
  r.payment.qualifies r.lease r.ending r.asOf,.deny r.landlordResponsible]

def RefundReview.enrichmentRecovery (r : RefundReview) : Guard := .all [r.viaEnrichment,
  match r.enrichment with
  | some supplied => supplied.recoverable r.payment r.asOf
  | none => gap enrichmentRefundSource "Nach Bereicherungsrecht herauszugebender Umfang des Erlangten"]

def RefundReview.interest (r : RefundReview) : Branch String :=
  emit "547-interest-on-refund-accrues-from-actual-receipt" [prepaidInterestSource] r.payment.paidPortionId
    "Der Rückzahlungsbetrag ist ab dem tatsächlichen Empfang der konkret zugeordneten Mietvorauszahlung zu verzinsen."
    r.fullRepayment (some r.payment.received.atTime)

def RefundReview.defaultInterest (r : RefundReview) : Branch String :=
  let result := Obligations.defaultInterestRule {
    obligation := ⟨r.payment.paidPortionId,⟨r.lease.key.tenant,r.lease.key.landlord⟩,.yes⟩
    bearsInterestUnderLawOrTransaction := .yes
    differentRateIsDetermined := r.otherInterestRateLegallyDetermined }
  let guard := Guard.all [r.fullRepayment,result.guard]
  {result with
    sources := prepaidInterestSource :: result.sources
    guard := guard
    eventAt := if guard.established then some r.payment.received.atTime else none}

def RefundReview.findings (r : RefundReview) : List (Branch String) :=
  let subject := r.lease.key.subject ++ " · " ++ r.payment.paidPortionId
  let amount := r.payment.allocatedRefundablePortion
  [emit "547-full-repayment-for-period-after-end" [prepaidReturnSource] subject
    s!"Der Vermieter muss die dem Zeitraum nach der Beendigung zugeordnete Vorauszahlung von {amount.units} {amount.currencyUnit} erstatten."
    r.fullRepayment (some r.ending.exclusiveEnd.event.atTime),
   r.interest,r.defaultInterest,
   emit "547-enrichment-rules-govern-refund-of-what-was-obtained" [enrichmentRefundSource] subject
    "Der Vermieter hat diese Beendigung nach der Fallprüfung nicht zu vertreten. Die Rückerstattung richtet sich nach dem Recht der ungerechtfertigten Bereicherung."
    r.viaEnrichment (some r.ending.exclusiveEnd.event.atTime),
   emit "547-recoverable-enrichment-for-designated-payment" [enrichmentRefundSource] subject
    "Für die bezeichnete Mietvorauszahlung ist die Herausgabe des nach Bereicherungsrecht erfassten Erlangten gestützt."
    r.enrichmentRecovery (some r.asOf)]

structure PrepaidClause where
  lease : LeaseRef
  id : String
  version : String
  concluded : Occurrence
  contractClauseActuallyAgreed : Evidence := .unknown
  divergesDetrimentallyFromRefundProtection : Evidence := .unknown
  deriving Repr

def PrepaidClause.ineffective (c : PrepaidClause) (l : LeaseContext) (asOf : Tick) : Guard := .all [
  l.contract asOf forbiddenClauseSource,l.residential forbiddenClauseSource,
  .check "Betroffene Vereinbarung und konkrete Vertragsfassung gehören zu diesem Wohnraummietverhältnis"
    (c.lease == l.key && !c.id.isEmpty && !c.version.isEmpty && !c.concluded.name.isEmpty &&
      l.formation.atTime ≤ c.concluded.atTime),
  c.concluded.observed asOf "Für die konkret geprüfte Klauselfassung maßgeblicher Abschluss" [forbiddenClauseSource],
  fact forbiddenClauseSource "Die konkrete Vertragsbestimmung ist zur Beurteilung als tatsächlich vereinbart bestimmt"
    c.contractClauseActuallyAgreed,
  fact forbiddenClauseSource "Die Vereinbarung weicht gerade von der Rückerstattung nach § 547 zum Nachteil des Mieters ab"
    c.divergesDetrimentallyFromRefundProtection]

def prepaidClauseRule (c : PrepaidClause) (l : LeaseContext) (asOf : Tick) : Branch String :=
  emit "547-adverse-residential-prepayment-clause-ineffective" [forbiddenClauseSource] (l.key.subject ++ " · " ++ c.id ++ " · " ++ c.version)
    "Die konkret geprüfte nachteilige Abweichung vom Recht auf Rückerstattung ist im Wohnraummietverhältnis unwirksam."
    (c.ineffective l asOf) (some c.concluded.atTime)

namespace Examples

open Std.Time
open AvoidanceGrounds (Moment)
open LeaseTermEndAndRenewal (CivilOccurrence)
open LeaseUseExpensesAndThirdParty (ThirdUsePlan)

private def atDate (label : String) (m : Month.Ordinal) (d : Day.Ordinal) : CivilOccurrence :=
  let civil : Moment := ⟨PlainDate.ofYearMonthDayClip 2029 m d,0⟩
  ⟨⟨label,civil.tick?.getD 0,.yes⟩,civil⟩
private def t (m : Month.Ordinal) (d : Day.Ordinal) := (atDate "Datum" m d).event.atTime
private def day (label : String) (m : Month.Ordinal) (d : Day.Ordinal) := (atDate label m d).event
private def key : LeaseRef := ⟨"Mietvertrag G","Gemietetes Atelier","Vermieterin Elena","Mieter Rene"⟩
private def lease : LeaseContext := ⟨key,day "Mietvertrag wirksam geschlossen" 1 5,⟨t 1 9,some (t 4 1),t 4 30,.yes⟩,t 4 30,
  .nonResidentialRooms,.yes,.yes,.yes⟩
private def residential := {lease with kind := LeaseObligationsAndRentReduction.LeaseKind.residential}
private def ending : LeaseEnding := ⟨⟨key,lease.formation.atTime,"Bisheriges Mietende bei Ablauf des März"⟩,
  atDate "Mietverhältnis ist ab 1. April beendet" 4 1,"Festgestelltes Ende der wirksam vereinbarten Mietdauer",.yes,.yes⟩
private def source : ReturnReview := ⟨lease,ending,⟨ending.ref,"Pflicht zur Rückgabe des Ateliers","Gesamte Atelierfläche"⟩,t 4 20,.yes⟩
private def emptyRecord : ReturnRecord := ⟨source.ref,source.asOf,⟨none,.yes⟩⟩
private def noRecord : ReturnRecord := ⟨source.ref,source.asOf,{}⟩
private def act : ReturnPerformance := ⟨source.ref,key.tenant,key.landlord,day "Atelier an Vermieterin zurückgegeben" 4 15,.yes,.yes,.yes⟩
private def actualReturn : ReturnRecord := {emptyRecord with actions := ⟨some act,.yes⟩}
private def completedBeforeReview : ReturnRecord := {emptyRecord with actions := ⟨some {act with occurred := day "Frühere vollständige Rückgabe" 4 5},.yes⟩}
private def usePlan : ThirdUsePlan := ⟨⟨key,"konkret überlassener Gebrauch R","Noura",source.ref.extent⟩,key.tenant,.yes,.yes⟩
private def grantedUse := day "Rene hat Noura das Atelier tatsächlich überlassen" 3 25
private def tenantGrantedUse : ActualThirdUse := ⟨usePlan,grantedUse,⟨t 3 25,some (t 4 1),t 4 30,.yes⟩,.yes⟩
private def occupant : ThirdPossession := ⟨source.ref,usePlan.ref.user,grantedUse,.fromSection540 tenantGrantedUse,.yes⟩
private def withholding : Withholding := ⟨source.ref,⟨t 4 1,some (t 4 15),t 4 20,.yes⟩,t 4 9,.yes,.yes,.yes⟩
private def price (how : RentMeasure) (amount : Nat) : RentalAmount :=
  ⟨source.ref,how,t 4 1,t 4 15,.found ⟨amount,"EUR"⟩,.yes⟩
private def compensation : CompensationReview := ⟨actualReturn,withholding,some (price .promised 650),some (price .locallyCustomary 825)⟩
private def further : FurtherLoss := ⟨source.ref,"Entgangene gesonderte Vermietung der Werkstatt",
  day "Tatsächlich eingetretener weiterer Ausfallschaden" 4 16,.yes,.yes,.assessed .yes⟩
private def appliedDelay : PerformanceBreach.Facts where
  asOf := source.asOf
  obligation := source.ref.id
  creditor := key.landlord
  debtor := key.tenant
  aroseAt := t 4 1
  textApplicable := .yes
  ordinaryRegime := .yes
  obligationExists := .yes
  dutyExists := .yes
  breach := .yes
  breachAt := some (t 4 1)
  attributableBreach := .yes
  due := ⟨some (t 4 1),.yes,.yes⟩
  performance := {fromTime := t 4 1,state := .omitted,outstandingForDefault := .yes}
  impediment := ⟨none,.yes⟩
  loss := {kind := .delay,observedAt := some (t 4 12),harm := .yes,causedByBreach := .yes,delayCausation := .yes}
  delay := {attributableNonperformance := .yes,reminder := ⟨some (day "Für die Rückgabe gemahnt" 4 5),.yes⟩,deviation := ⟨none,.yes⟩}
private def assessedThroughDelay : FurtherLoss := {further with
  appeared := day "Rechtlich eingeordneter Ausfallschaden" 4 12
  basis := .fromSection280 appliedDelay .yes }
private def prepay : AdvanceRent := ⟨ending.ref,"Anteil Vorauszahlung April",key.tenant,key.landlord,
  day "Mietvorauszahlung bei Vermieterin eingegangen" 3 15,⟨1500,"EUR"⟩,⟨800,"EUR"⟩,t 4 1,t 5 1,.yes,.yes⟩
private def responsibility : EndingResponsibility := ⟨ending.ref,t 4 1,key.landlord,.yes⟩
private def refund : RefundReview := ⟨lease,ending,prepay,t 4 20,some responsibility,none,.no⟩
private def enrichment : EnrichmentAssessment := ⟨ending.ref,prepay.paidPortionId,refund.asOf,
  "Tatsächlich erlangter Mietbetrag und konkret geprüfte Herausgabe",.yes⟩
private def different : PrepaidClause := ⟨key,"Ausschluss der Rückerstattung","Klauselfassung B",lease.formation,.yes,.yes⟩
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 9000
set_option maxHeartbeats 1000000

theorem statutoryReturnAndItsFulfilmentRequireDifferentFacts :
    (source.applies tenantReturnSource).established = true ∧
    (actualReturn.returnedBy source (t 4 20) tenantReturnSource).established = true ∧
    (actualReturn.returnedBy source (t 4 9) tenantReturnSource).established false = true ∧
    openGuard (noRecord.returnedBy source (t 4 20) tenantReturnSource) = true ∧
    (({source with ending := {ending with definitiveAfterConsideringContinuation := .no}} : ReturnReview).applies tenantReturnSource).established false = true := by decide

theorem directDemandFromThirdPartyDependsOnActualTenantTransfer :
    (occupant.demandable source).established = true ∧
    (({occupant with thirdUser := "Anderer Dritter"} : ThirdPossession).demandable source).established false = true ∧
    (({occupant with derives := .assessed .no} : ThirdPossession).demandable source).established false = true ∧
    (({occupant with currentActualPossessionSupportsReturn := .no} : ThirdPossession).demandable source).established false = true := by decide

theorem actualWithholdingAndTwoDifferentMeasuresAreSeparate :
    (compensation.entitled source).established = true ∧
    (compensation.measureFor source .promised).established = true ∧ (compensation.measureFor source .locallyCustomary).established = true ∧
    ((compensation.findings source).filter (·.supported)).length = 3 := by decide

theorem pricedWithholdingIsLimitedToAnObservedPeriod :
    let current := {source with asOf := t 4 10}
    let earlierReturn := {actualReturn with actions := ⟨some {act with occurred := day "Rückgabe zwischen Prüfung und beziffertem Ende" 4 12},.yes⟩}
    let withNoKnownEnding := {compensation with withholding := {withholding with period := {withholding.period with endsBefore := none}}}
    (compensation.entitled current).established = true ∧
    openGuard (compensation.measureFor current .promised) = true ∧
    (withNoKnownEnding.measureFor source .promised).established = true ∧
    openGuard (({compensation with returned := earlierReturn} : CompensationReview).measureFor source .promised) = true ∧
    (({compensation with returned := earlierReturn} : CompensationReview).measureFor source .promised).gaps.any (·.evidence == .disputed) = true := by decide

theorem withheldUseNeedsExistingReturnInterestAndDetectsConflictingEvidence :
    (({withholding with landlordLegallyWantsBackThisThing := .no} : Withholding).during source actualReturn).established false = true ∧
    openGuard (withholding.during source completedBeforeReview) = true ∧
    (withholding.during source completedBeforeReview).gaps.any (·.evidence == .disputed) = true ∧
    (withholding.during source noRecord).established = true ∧
    (({withholding with queriedAt := t 4 15} : Withholding).during source actualReturn).established false = true := by decide

theorem independentlyGroundedAdditionalDamageCanSurviveCompensation :
    (further.recoverable source compensation).established = true ∧
    (assessedThroughDelay.recoverable source compensation).established = true ∧
    (({assessedThroughDelay with basis := .fromSection280 {appliedDelay with obligation := "Andere Pflicht"} .yes} : FurtherLoss).recoverable source compensation).established false = true ∧
    (({further with passesApplicableFurtherLossRestrictions := .no} : FurtherLoss).recoverable source compensation).established false = true ∧
    openGuard (({further with basis := .assessed .unknown} : FurtherLoss).recoverable source compensation) = true := by decide

theorem postTerminationRentAndInterestUseTheAllocatedReceipt :
    refund.fullRepayment.established = true ∧ refund.interest.eventAt = some (t 3 15) ∧ refund.defaultInterest.supported = true ∧
    (({refund with payment := {prepay with periodFrom := t 3 20}} : RefundReview).fullRepayment).established false = true ∧
    (({refund with payment := {prepay with allocatedRefundablePortion := ⟨1501,"EUR"⟩}} : RefundReview).fullRepayment).established false = true := by decide

theorem absentResponsibilityChangesTheLegalBasisAndOnlyProvenEnrichmentReturns :
    let innocent := {refund with responsibility := some {responsibility with responsibleForThisEnd := .no},enrichment := some enrichment}
    let openEnrichment := {innocent with enrichment := none}
    innocent.viaEnrichment.established = true ∧ innocent.enrichmentRecovery.established = true ∧ innocent.interest.guard.established false = true ∧
    openGuard openEnrichment.enrichmentRecovery = true ∧
    openGuard ({refund with responsibility := none} : RefundReview).fullRepayment = true := by decide

theorem adversePrepaymentClauseHasTheStatutorilyLimitedResidentialScope :
    (different.ineffective residential refund.asOf).established = true ∧
    (different.ineffective lease refund.asOf).established false = true ∧
    (({different with divergesDetrimentallyFromRefundProtection := .no} : PrepaidClause).ineffective residential refund.asOf).established false = true := by decide

private def demo (id description : String) (asOf : Tick) (rs : List (Branch String)) : PackageCase :=
  ⟨"LS-" ++ id,description,rs,some asOf,[],[]⟩
private def returnCase (id description : String) (r : ReturnReview) (file : ReturnRecord) :=
  demo id description r.asOf (tenantReturnRules r file)
private def compensationCase (id description : String) (c : CompensationReview) := demo id description source.asOf (c.findings source)
private def refundCase (id description : String) (r : RefundReview) := demo id description r.asOf r.findings

def cases : List PackageCase := [
  returnCase "RUECKGABE-NACH-ENDE" "Das Mietverhältnis um das Atelier ist am 1. April endgültig beendet. Die vollständige Akte weist noch keine Rückgabe der Sache aus." source emptyRecord,
  returnCase "RUECKGABE-ERFUELLT" "Rene gibt das Atelier am 15. April vollständig zurück. Bei Bewertung am 20. April ist die gesetzliche Pflicht erfüllt." source actualReturn,
  returnCase "RUECKGABE-FORTSETZUNG-OFFEN" "Das gebuchte Fristende ist erreicht. Ob sich dieses Mietverhältnis rechtlich fortgesetzt hat, bleibt offen." {source with ending := {ending with definitiveAfterConsideringContinuation := .unknown}} emptyRecord,
  demo "DRITTER-RUECKGABE-AUS-GEBRAUCHSUEBERLASSUNG" "Noura besitzt das Atelier nach Mietende aufgrund vorheriger tatsächlicher Überlassung durch Rene. Die § 540-Akte wird für dieselbe konkret überlassene Nutzung herangezogen." source.asOf [thirdReturnRule occupant source],
  demo "DRITTER-RUECKGABE-ANDERE-PERSON" "Die tatsächliche Überlassung durch den Mieter ist nur an Noura belegt. Die angesprochene andere Person ist in dieser Akte nicht dieselbe Dritte." source.asOf [thirdReturnRule {occupant with thirdUser := "Andere Person"} source],
  demo "DRITTER-RUECKGABE-VERMIETER-ALS-UEBERLASSENDER" "Die gerichtlich beurteilte tatsächliche Nutzungsüberlassung stammt allein von der Vermieterin. Der Bezug zum Mieter als Überlassendem ist ausgeschlossen." source.asOf
    [thirdReturnRule {occupant with derives := .assessed .no} source],
  compensationCase "VORENTHALTUNG-ZWEI-MIETMASSSTAEBE" "Das Atelier wird nach Mietende gegen den belegten Rücknahmewillen vorenthalten. Vereinbarte Miete und ortsübliches Vergleichsentgelt für dieselbe Zeit sind rechtlich mit 650 EUR und 825 EUR bestimmt." compensation,
  compensationCase "VORENTHALTUNG-NACH-TATSAECHLICHER-RUECKGABE" "Am ersten Zeitpunkt der vollständig beendeten Vorenthaltung wird die Entschädigung für diesen neuen Zeitpunkt geprüft." {compensation with withholding := {withholding with queriedAt := t 4 15}},
  compensationCase "VORENTHALTUNG-RUECKNAHMEWILLE-VERNEINT" "Die Vermieterin hat nach der Rechtsbeurteilung im konkret geprüften Zeitraum keinen Rücknahmewillen für diese Mietsache." {compensation with withholding := {withholding with landlordLegallyWantsBackThisThing := .no}},
  compensationCase "VORENTHALTUNG-VERGLEICHSWERT-OFFEN" "Vorenthaltung und Betrag der vereinbarten Miete sind nachgewiesen. Welche ortsübliche Miete für vergleichbare Ateliers gilt, bleibt offen." {compensation with locallyCustomary := none},
  demo "VORENTHALTUNG-ZUKUENFTIGER-BETRAGSZEITRAUM" "Am 10. April ist die Vorenthaltung zum Prüfzeitpunkt belegt. Die vorliegenden Beträge reichen bis zum Beginn des 15. April. Dieser volle Zeitraum ist noch nicht beobachtet." (t 4 10)
    (compensation.findings {source with asOf := t 4 10}),
  compensationCase "VORENTHALTUNG-WIDERSPRECHENDE-BELEGE" "Eine frühere vollständige Rückgabe und eine positive fortdauernde Nichtrückgabe sind für denselben Gegenstand am Bewertungszeitpunkt erfasst." {compensation with returned := completedBeforeReview},
  demo "WEITERER-SCHADEN-GESONDERT-BELEGT" "Der Vermieterin entsteht aufgrund der Vorenthaltung eine eigenständig begründete zusätzliche Schadensposition neben der Entschädigung." source.asOf (additionalLossRules further source compensation),
  demo "WEITERER-SCHADEN-AUS-RUECKGABEVERZUG" "Die konkret bezeichnete Rückgabepflicht ist gemahnt und rechtlich im Verzug. Das nachgewiesene Ausbleiben der Leistung verursacht nach bezeichneter § 280- und § 286-Prüfung den zusätzlichen Ausfallschaden." source.asOf
    (additionalLossRules assessedThroughDelay source compensation),
  demo "WEITERER-SCHADEN-GESONDERT-GESPERRT" "Die Vorenthaltung ist belegt. Die eigenständig geprüfte Schutzregel für den geltend gemachten weiteren Schaden sperrt genau diese Schadensposition." source.asOf
    (additionalLossRules {further with passesApplicableFurtherLossRestrictions := .no} source compensation),
  refundCase "VORAUSZAHLUNG-ANTEIL-UND-ZINSEN" "Elena erhält am 15. März einen Vorausbetrag. Von 1.500 EUR entfallen nach der konkret geprüften Zuordnung 800 EUR auf April nach Ende des Vertrags. Die Beendigung hat sie zu vertreten." refund,
  refundCase "VORAUSZAHLUNG-BEREICHERUNGSRECHT" "Elena hat die rechtlich festgestellte Beendigung nicht zu vertreten. Die gesonderte bereicherungsrechtliche Prüfung belegt die Herausgabe im benannten Umfang." {refund with
    responsibility := some {responsibility with responsibleForThisEnd := .no},enrichment := some enrichment},
  refundCase "VORAUSZAHLUNG-BEREICHERUNG-OFFEN" "Elena hat die rechtlich festgestellte Beendigung nicht zu vertreten. Ob und in welchem Umfang das Erlangte nach Bereicherungsrecht herauszugeben ist, bleibt offen." {refund with
    responsibility := some {responsibility with responsibleForThisEnd := .no}},
  refundCase "VORAUSZAHLUNG-VERTRETENMUESSEN-OFFEN" "Die konkret zugeordnete Mietvorauszahlung ist belegt. Ob die Vermieterin die Beendigung zu vertreten hat, bleibt offen." {refund with responsibility := none},
  refundCase "VORAUSZAHLUNG-FREMDER-MIETZEITRAUM" "Der bezeichnete Mietabschnitt beginnt noch vor Beendigung. Der Beleg grenzt bislang keinen rechtlich relevanten späteren Anteil aus." {refund with payment := {prepay with periodFrom := t 3 20}},
  demo "VORAUSZAHLUNG-NACHTEILIGE-WOHNRAUMKLAUSEL" "Ein vertraglicher Ausschluss der Rückerstattung zum Nachteil des Mieters ist bei der konkret zugeordneten Wohnraummiete vereinbart." refund.asOf
    [prepaidClauseRule different residential refund.asOf],
  demo "VORAUSZAHLUNG-GEWERBLICHE-KLAUSEL" "Dieselbe geprüfte Klausel ist hier in einem Gewerberaummietvertrag vereinbart. Ihre Wirksamkeit nach weiteren Vorschriften bleibt eine eigene Frage." refund.asOf
    [prepaidClauseRule different lease refund.asOf] ]

end Examples

def package : Package where
  id := "lease-return-and-settlement"
  title := "Rückgabe, Vorenthaltung und vorausbezahlte Miete nach Mietende"
  cases := Examples.cases

end GermanLegalLean.BGB.LeaseReturnAndSettlement
