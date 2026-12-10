import GermanLegalLean.Statutes.BGB.ContinuedCommunityTestamentaryConsent
import GermanLegalLean.Statutes.BGB.ContinuedCommunityOffsets
import GermanLegalLean.Statutes.BGB.CompulsoryShareBasics

namespace GermanLegalLean.BGB.ContinuedCommunityDescendantExclusion

open FamilySupport ContinuedCommunityEntry ContinuedCommunityAssets ContinuedCommunityTestamentaryConsent
open ContinuedCommunityExclusion (ExclusionRecord)
open ContinuedCommunitySuccession (ContinuedInterest)
open ContinuedCommunityDistribution (Distribution Surplus)
open ContinuedCommunityOffsets (sameContinuation CompensationEffect)
open KinshipAndParentage (Event)
open Std.Internal (Rat mkRat)

abbrev exclusionSource := "bgb.1511.1.1.testamentary-exclusion-of-a-common-descendant-at-first-death"
abbrev specialClaimSource := "bgb.1511.2.1.excluded-descendant-may-demand-counterfactual-compulsory-share-from-continued-pool"
abbrev inheritanceSource := "bgb.1511.2.1.separate-inheritance-rights-are-preserved"
abbrev analogousSource := "bgb.1511.2.2.corresponding-compulsory-share-provisions"
abbrev paymentCreditSource := "bgb.1511.3.1.actual-payment-is-credited-at-division-under-section-1501"
abbrev interiorSource := "bgb.1511.3.2.internal-burden-falls-on-descendants-who-benefit-from-exclusion"

structure TestamentaryMatter where
  continuation : ActiveContinuation
  wholeExclusion : ExclusionRecord
  clause : IndividualClause
  route : TestamentaryRoute
  estateEffectOfExactlyThisClauseOtherwiseVerified : Evidence := .unknown

def TestamentaryMatter.death (r : TestamentaryMatter) : DeathOfSpouse := r.continuation.review.death

def TestamentaryMatter.withContinuation (r : TestamentaryMatter) (source : String) : Guard := .all [
  r.continuation.opened,
  .deny (r.wholeExclusion.effective r.death),
  r.clause.covered r.death source]

def TestamentaryMatter.clauseEffective (r : TestamentaryMatter) (source : String) : Guard := .all [
  r.withContinuation source,r.route.formAndConsent r.clause r.death,
  fact source "Die genau bezeichnete Verfügung ist für diesen Erbfall im Übrigen rechtlich wirksam und trägt gerade die geprüfte Klausel"
    r.estateEffectOfExactlyThisClauseOtherwiseVerified]

structure ExclusionOrder where
  matter : TestamentaryMatter
  descendant : String
  effectivelyRegardsParticipationOfThisDescendant : Evidence := .unknown
  legallyContinuesWithRemainingParticipantsDespiteThisExclusion : Evidence := .unknown

def ExclusionOrder.commonDescendant (r : ExclusionOrder) (source : String) : Guard :=
  let entry := r.matter.continuation.review
  match entry.roster.record r.descendant with
  | some person => .all [person.identified entry.death,
    fact source "Die konkret bezeichnete Person ist rechtlich Abkömmling des zuerst verstorbenen Ehegatten" person.legallyDescendsFromDeceased,
    fact source "Dieselbe Person ist rechtlich Abkömmling des überlebenden Ehegatten" person.legallyDescendsFromSurvivor]
  | none => gap source "Abstammung der in dieser Klausel bezeichneten Person ist in der konkret zugeordneten Familienakte geprüft"

def ExclusionOrder.ordered (r : ExclusionOrder) : Guard := .all [
  r.matter.clauseEffective exclusionSource,
  .check "Die konkrete Klausel ordnet die Ausschließung gerade dieses gemeinsamen Abkömmlings an"
    (r.matter.clause.kind == .excludeDescendant && r.matter.clause.subject == r.descendant),
  r.commonDescendant exclusionSource,
  fact exclusionSource "Bei rechtlicher Auslegung umfasst die konkrete Klausel die Teilnahme gerade dieses Abkömmlings an dieser Fortsetzung"
    r.effectivelyRegardsParticipationOfThisDescendant]

def ExclusionOrder.excludesParticipation (r : ExclusionOrder) : Guard :=
  let entry := r.matter.continuation.review
  .all [r.ordered,
    (match entry.roster.record r.descendant with
     | some person => entry.roster.eligible entry.death person
     | none => gap exclusionSource "Die bezeichnete Person käme ohne die Ausschließung als Teilnehmer in Betracht"),
    fact exclusionSource "Die Gütergemeinschaft wurde mit den verbleibenden Beteiligten trotz dieses konkreten Ausschlusses rechtlich fortgesetzt"
      r.legallyContinuesWithRemainingParticipantsDespiteThisExclusion]

structure HypotheticalShare where
  originalCommunityAgreement : String
  recipient : CompulsoryShareBasics.EligibleClaimant
  quota : CompulsoryShareBasics.QuotaBasis
  valuation : CompulsoryShareBasics.Valuation
  onlyAttributedFormerPoolShareWithoutContinuation : Evidence := .unknown
  otherApplicableCompulsoryShareRulesVerified : Evidence := .unknown
  reviewedQuotaUsesLegallyRelevantMatrimonialRegimeAndSpousalRole : Evidence := .unknown

def HypotheticalShare.bound (r : HypotheticalShare) (o : ExclusionOrder) : Guard :=
  let d := o.matter.death
  let a := r.recipient
  if r.originalCommunityAgreement != d.former.agreement.contract.id || a.beneficiary.id != o.descendant ||
      a.estate.decedent != d.whoDied || a.estate.estate != d.estateId || a.estate.asOf != d.assessedAt || d.died.time != some a.estate.fallAt then
    gap analogousSource "Pflichtteilsberechnung gehört zur bezeichneten Person, zum ursprünglichen Todesfall und zum früheren ehelichen Gesamtgut"
  else .all [
    a.eligible,
    (match a.relation with
     | .descendant .. => .top
     | .unknown => gap analogousSource "Die konkret geprüfte Pflichtteilsberechtigung ist als Abkömmlingsrecht rechtlich zugeordnet"
     | .disputed => fact analogousSource "Die Pflichtteilsstellung in der hypothetischen gesetzlichen Erbfolge ist streitig" .disputed
     | _ => .bottom),
    fact analogousSource "Weitere für diesen hypothetischen Pflichtteil einschlägige Vorschriften sind auf die konkrete Berechnung und Anspruchslage bezogen geprüft"
      r.otherApplicableCompulsoryShareRulesVerified]

def HypotheticalShare.formerRegimePreserved (r : HypotheticalShare) (d : DeathOfSpouse) : Guard :=
  match r.quota with
  | .fromIntestate family _ _ =>
    match family.spouse with
    | some s =>
      if s.id != d.survivor then gap analogousSource "Die Erbquote behandelt Stellung und Ausschlussgründe gerade des überlebenden Ehegatten"
      else if s.separationOfProperty == .yes || s.existingMarriageAtFall == .no then
        fact analogousSource "Die Erbquotenakte behauptet Gütertrennung oder fehlende Ehe entgegen der festgestellten ehelichen Gütergemeinschaft" .disputed
      else .all [
        fact analogousSource "Der hypothetische Erbfall behält die tatsächlich bestehende Ehe bis zum Tod bei" s.existingMarriageAtFall,
        .deny (fact analogousSource "Die staatliche Erbquotenrechnung setzt Gütertrennung voraus" s.separationOfProperty),
        match s.adjustmentUnder1371 with
        | .noneEstablished => .top
        | .finalSpouseShare _ => fact analogousSource "Die Erbquotenakte setzt eine Anpassung nach § 1371 trotz des festgestellten früheren Güterstands voraus" .disputed
        | .openResult => gap analogousSource "Der konkrete hypothetische Erbfall behält den früheren Güterstand ohne Zugewinnausgleich nach § 1371 bei"
        | .disputed => fact analogousSource "Die Berücksichtigung eines Zugewinnausgleichs ist in der Quotenakte streitig" .disputed]
    | none => gap analogousSource "Die Stellung des wirklich überlebenden Ehegatten wird in der hypothetischen Quotenberechnung ausdrücklich beurteilt"
  | .usingGains .. => fact analogousSource "Eine nur auf Zugewinngemeinschaft gestützte Berechnung widerspricht dem festgestellten früheren Güterstand" .disputed
  | .reviewed _ => fact analogousSource "Der externe Quotenbefund behält die aufgelöste eheliche Gütergemeinschaft und die rechtlich relevante Ehegattenstellung bei"
      r.reviewedQuotaUsesLegallyRelevantMatrimonialRegimeAndSpousalRole
  | .unknown => gap analogousSource "Der frühere Güterstand und die Ehegattenstellung sind bei der nachzuweisenden Erbquote berücksichtigt"
  | .disputed => fact analogousSource "Der zur Folge ohne Fortsetzung passende Quotenansatz ist streitig" .disputed

def HypotheticalShare.quantified (r : HypotheticalShare) (o : ExclusionOrder) : Guard := .all [r.bound o,
  r.formerRegimePreserved o.matter.death,r.quota.supported r.recipient,r.valuation.bound r.recipient,
  .check "Der konkret bereitgestellte Geldwert wird in Eurocent geprüft" (r.valuation.currency == "EUR"),
  fact analogousSource "Der bewertete Betrag umfasst nur den ohne Fortsetzung für diesen Pflichtteil maßgeblichen Anteil des früheren ehelichen Gesamtguts"
    r.onlyAttributedFormerPoolShareWithoutContinuation]

structure ExclusionClaim where
  order : ExclusionOrder
  id : String
  calculation : HypotheticalShare

def ExclusionClaim.ground (r : ExclusionClaim) : Guard := .all [
  .check "Der gesonderte Anspruch aus der Fortsetzung ist bezeichnet" !r.id.isEmpty,
  r.order.excludesParticipation,r.calculation.bound r.order]

def ExclusionClaim.cents (r : ExclusionClaim) : Option Rat :=
  if (r.ground.established && (r.calculation.quantified r.order).established) then
    r.calculation.recipient.halfValue r.calculation.quota r.calculation.valuation
  else none

def ExclusionClaim.amountEstablished (r : ExclusionClaim) : Guard := .all [
  r.ground,r.calculation.quantified r.order,
  match r.cents with
  | some c => .check "Der zum konkret belegten Anspruch bezifferte Betrag ist positiv" (0 < c)
  | none => gap analogousSource "Der aus gesetzlichen Quoten und richtigem Wertansatz berechnete Betrag ist ermittelt"]

def ExclusionClaim.rules (r : ExclusionClaim) : List (Branch String) :=
  let d := r.order.matter.death
  let subject := d.estateId ++ " / " ++ r.order.descendant ++ " / " ++ r.id
  [emit "konkrete-ausschliessung-eines-gemeinschaftlichen-abkoemmlings" subject
     "Die wirksame Klausel schließt den bezeichneten gemeinschaftlichen Abkömmling von der Teilnahme an genau dieser Fortsetzung aus."
     [exclusionSource,requiredSource] r.order.excludesParticipation d.died.time,
   emit "anspruchsgrundlage-fuer-zahlung-aus-dem-fortgesetzten-gesamtgut" subject
     "Die besondere Anspruchsgrundlage für eine Zahlung aus dieser fortgesetzten Masse ist dem Grunde nach geprüft."
     [specialClaimSource,analogousSource] r.ground d.died.time,
   emit "hypothetischer-pflichtteilsbetrag-aus-dem-frueheren-ehelichen-gesamtgut" subject
     (r.cents.elim "Quote und zurechenbarer Wert des ursprünglichen ehelichen Gesamtguts bleiben bis zur Bezifferung getrennt zu prüfen."
       (fun value => s!"Der entsprechend ermittelte Pflichtteilsbetrag aus dem zugeordneten früheren Gesamtgut beträgt {value} Cent."))
     [specialClaimSource,analogousSource] r.amountEstablished d.died.time,
   emit "wirkungsbereich-beruehrt-separates-erbrecht-als-solches-nicht" subject
     "Die Ausschließung erfasst die Teilnahme an dieser Fortsetzung. Die erbrechtliche Stellung im Nachlass des verstorbenen Ehegatten wird selbstständig nach den dafür geltenden Vorschriften beurteilt."
     [inheritanceSource] r.order.excludesParticipation d.died.time]

structure ExclusionPayment where
  id : String
  claim : String
  pool : String
  payee : String
  paidAt : Event
  legallyPaidFromTheSpecifiedContinuedPool : Evidence := .unknown
  paidTowardsThisPreciseClaim : Evidence := .unknown
  afterEntryWithinSameTick : Evidence := .unknown
  cents : Nat
  amountLegallyEstablished : Evidence := .unknown
  attributablePartCents : Option Nat := none
  attributionOfThisPartVerified : Evidence := .unknown
  deriving Repr

def ExclusionPayment.performed (p : ExclusionPayment) (r : ExclusionClaim) : Guard :=
  let c := r.order.matter.continuation
  if p.claim != r.id || p.pool != c.continuedPool || p.payee != r.order.descendant then
    gap paymentCreditSource "Der Zahlungsvorgang ist dem ausgeschlossenen Abkömmling, seinem Anspruch und genau dieser Masse zugeordnet"
  else .all [r.ground,
    .check "Der bewirkte Zahlungsvorgang ist als eigener Akt bezeichnet" !p.id.isEmpty,
    c.acquisition p.paidAt p.afterEntryWithinSameTick true paymentCreditSource,
    fact paymentCreditSource "Die Zahlung wurde aus der konkret fortgesetzten Masse bewirkt" p.legallyPaidFromTheSpecifiedContinuedPool,
    fact paymentCreditSource "Die Zahlung wurde auf gerade diesen besonderen Anspruch des ausgeschlossenen Abkömmlings bewirkt"
      p.paidTowardsThisPreciseClaim,
    if p.paidAt.occurred == .yes && p.amountLegallyEstablished == .yes && p.cents == 0 then
      fact paymentCreditSource "Ein positiv bestätigter Zahlungsvorgang und ein nachgewiesener Zahlbetrag von Null widersprechen einander" .disputed
    else .top]

def ExclusionPayment.quantified (p : ExclusionPayment) (r : ExclusionClaim) : Guard := .all [p.performed r,
  fact paymentCreditSource "Der Betrag dieser tatsächlich auf den Anspruch geleisteten Zahlung ist festgestellt" p.amountLegallyEstablished,
  if p.amountLegallyEstablished == .yes then .check "Die bezifferte Zahlung auf diesen Anspruch ist positiv" (0 < p.cents)
  else gap paymentCreditSource "Zahlung durch die konkrete Masse ist der Höhe nach bestimmbar"]

def ExclusionPayment.postingCents (p : ExclusionPayment) : Nat := p.attributablePartCents.getD p.cents

def ExclusionPayment.postable (p : ExclusionPayment) (r : ExclusionClaim) : Guard :=
  let n := p.postingCents
  .all [p.quantified r,
    (match p.attributablePartCents with
     | some _ => fact paymentCreditSource "Der konkret bezeichnete Teilbetrag ist genau diesem Anspruch rechtlich zugeordnet"
         p.attributionOfThisPartVerified
     | none => .top),
    (if p.amountLegallyEstablished == .yes && n > p.cents then
       fact paymentCreditSource "Der angeblich diesem Anspruch zugeordnete Teilbetrag übersteigt die festgestellte Zahlung" .disputed
     else .top),
    (match r.cents with
     | some due =>
       if mkRat (Int.ofNat n) 1 > due then
         fact paymentCreditSource "Der als Anspruchszahlung gebuchte Betrag übersteigt den bezifferten Anspruch. Die Zuordnung der überschießenden Zahlung ist streitig"
           .disputed
       else .top
     | none => .top),
    if p.amountLegallyEstablished == .yes then .check "Ein tatsächlich auf diesen Anspruch gezahlter Teilbetrag ist positiv" (0 < n)
    else gap paymentCreditSource "Die bezifferte Höhe des anzurechnenden Zahlungsanteils ist bestimmt"]

structure CreditAtSettlement where
  claim : ExclusionClaim
  payment : ExclusionPayment
  surplus : Surplus
  paymentAlreadyReducedThisRemainingFundWithoutFurtherCredit : Evidence := .unknown
  paidBeforeAccountingWithinSameTick : Evidence := .unknown
  anotherEffectiveAccountingAgreementDisplacesInclusion : Evidence := .unknown
  anotherEffectiveAccountingAgreementDisplacesDescendantsDeduction : Evidence := .unknown

def CreditAtSettlement.settlementScope (r : CreditAtSettlement) : Guard :=
  let c := r.claim.order.matter.continuation
  let s := r.surplus.ledger.distribution
  if !sameContinuation c s.phase.original then
    gap paymentCreditSource "Die Zahlung und die Auseinandersetzung betreffen denselben ursprünglichen Bestand und dieselbe fortgesetzte Masse"
  else .all [r.payment.performed r.claim,s.pending paymentCreditSource,
    match r.payment.paidAt.time with
    | some paid =>
      if paid == s.point.atTime then fact paymentCreditSource "Die Zahlung erfolgte im selben Tick vor der maßgeblichen Abrechnung"
        r.paidBeforeAccountingWithinSameTick
      else .check "Die tatsächlich bewirkte Zahlung liegt vor ihrer Berücksichtigung bei der Auseinandersetzung" (paid < s.point.atTime)
    | none => gap paymentCreditSource "Zahlung und Zeitpunkt der Auseinandersetzungsrechnung sind zugeordnet"]

structure CreditAmounts where
  correctedFundCents : Nat
  descendantGrossHalfCents : Rat
  descendantNetHalfCents : Rat
  deriving Repr

def CreditAtSettlement.statutoryFor (r : CreditAtSettlement) (effect : CompensationEffect) : Guard := .all [
  r.settlementScope,
  .deny (match effect with
    | .includeInPool => fact paymentCreditSource "Eine rechtlich einschlägige abweichende Vereinbarung verdrängt die Einrechnung genau dieser Zahlung"
        r.anotherEffectiveAccountingAgreementDisplacesInclusion
    | .debitDescendants => fact paymentCreditSource "Eine rechtlich einschlägige abweichende Vereinbarung verdrängt den Abzug genau dieser Zahlung"
        r.anotherEffectiveAccountingAgreementDisplacesDescendantsDeduction)]

def CreditAtSettlement.statutoryAccounting (r : CreditAtSettlement) : Guard :=
  .all [r.statutoryFor .includeInPool,r.statutoryFor .debitDescendants]

def CreditAtSettlement.amounts (r : CreditAtSettlement) : Option CreditAmounts :=
  if r.statutoryAccounting.established && (r.payment.postable r.claim).established && r.surplus.determined.established &&
      r.paymentAlreadyReducedThisRemainingFundWithoutFurtherCredit == .yes then
    let paid := r.payment.postingCents
    let total := r.surplus.halfInHalfCents + paid
    let half := mkRat (Int.ofNat total) 2
    some ⟨total,half,half - mkRat (Int.ofNat paid) 1⟩
  else none

def CreditAtSettlement.rules (r : CreditAtSettlement) : List (Branch String) :=
  let subject := r.payment.id ++ " / " ++ r.surplus.ledger.distribution.subject
  let atTime := some r.surplus.ledger.distribution.point.atTime
  [emit "gesetzliche-einrechnung-der-anspruchszahlung-in-den-gesamtwert" subject
     "Die tatsächlich auf den besonderen Anspruch geleistete Zahlung ist bei der Auseinandersetzung im gesetzlich erfassten Umfang in den Gesamtwert einzurechnen."
     [paymentCreditSource,ContinuedCommunityOffsets.restoresPoolSource] (r.statutoryFor .includeInPool) atTime,
   emit "gesetzlicher-zahlungsabzug-von-der-haelfte-der-abkoemmlinge" subject
     "Die tatsächlich auf den besonderen Anspruch geleistete Zahlung ist bei der Auseinandersetzung im gesetzlich erfassten Umfang auf die Hälfte der Abkömmlinge anzurechnen."
     [paymentCreditSource,ContinuedCommunityOffsets.descendentDebitSource] (r.statutoryFor .debitDescendants) atTime,
   emit "bezahlter-betrag-in-die-rechnung-und-abzug-in-der-abkoemmlingshaelfte" subject
     (r.amounts.elim "Für die bezifferte Rechnung wird der ausgewiesene Restbestand auf ausgeschlossene doppelte Buchungen geprüft."
       (fun a => s!"Rechnerischer Bestand {a.correctedFundCents} Cent. Rechnerische Abkömmlingshälfte vor Belastung {a.descendantGrossHalfCents} Cent. Saldo danach {a.descendantNetHalfCents} Cent."))
     [paymentCreditSource,ContinuedCommunityOffsets.restoresPoolSource,ContinuedCommunityOffsets.descendentDebitSource]
     (.all [r.statutoryAccounting,r.payment.postable r.claim,r.surplus.determined,
       fact paymentCreditSource "Der konkret auf diesen Anspruch gezahlte Betrag hat den festgestellten Restbestand bereits gemindert und wurde noch nicht gesondert angerechnet"
         r.paymentAlreadyReducedThisRemainingFundWithoutFurtherCredit]) atTime]

structure InternalPaymentBurden where
  covered : CreditAtSettlement
  participant : ContinuedInterest
  benefitFromThisExclusion : Evidence := .unknown
  legallyMeasuredPortion : Option Rat := none
  allocationOfThisPaymentAmongAllBeneficiariesVerified : Evidence := .unknown

def InternalPaymentBurden.applies (r : InternalPaymentBurden) : Guard :=
  let c := r.covered.claim.order.matter.continuation
  let s := r.covered.surplus.ledger.distribution
  .all [r.covered.settlementScope,
    .check "Der intern belastete Abkömmling wird von dem ausgeschlossenen Zahlungsempfänger unterschieden"
      (r.participant.person != r.covered.claim.order.descendant),
    r.participant.qualified c s.point.atTime interiorSource,
    fact interiorSource "Gerade diesem fortgesetzt beteiligten Abkömmling kam die konkret geprüfte Ausschließung zugute"
      r.benefitFromThisExclusion]

def InternalPaymentBurden.amount (r : InternalPaymentBurden) : Option Rat := do
  let share ← r.legallyMeasuredPortion
  if r.applies.established && (r.covered.payment.postable r.covered.claim).established &&
      r.allocationOfThisPaymentAmongAllBeneficiariesVerified == .yes && 0 < share && share ≤ 1 then
    some (share * mkRat (Int.ofNat r.covered.payment.postingCents) 1)
  else none

def InternalPaymentBurden.rules (r : InternalPaymentBurden) : List (Branch String) :=
  let subject := r.participant.person ++ " / " ++ r.covered.payment.id
  let atTime := some r.covered.surplus.ledger.distribution.point.atTime
  [emit "innenlast-bei-dem-von-der-ausschliessung-beguenstigten-abkoemmling" subject
     "Im Verhältnis der Abkömmlinge zueinander trägt gerade der von dieser Ausschließung begünstigte Beteiligte die Zahlung im rechtlich zugeordneten Umfang."
     [interiorSource] r.applies atTime,
   emit "bezifferte-innenlast-fuer-dieses-anteilsrecht" subject
     (r.amount.elim "Die vollständige Innenzuordnung des gezahlten Betrags bleibt zur Bezifferung zu prüfen."
      (fun a => s!"Die interne Last des konkret bezeichneten Anteilsrechts beträgt {a} Cent."))
     [interiorSource] (.all [r.applies,r.covered.payment.postable r.covered.claim,
       fact interiorSource "Die rechtliche Aufteilung zwischen allen konkret Begünstigten ist für diese Zahlung gesichert"
         r.allocationOfThisPaymentAmongAllBeneficiariesVerified,
       r.legallyMeasuredPortion.elim (gap interiorSource "Anteil der konkret beteiligten Person an der bezifferten Last ist bekannt")
         (fun a => .check "Anteil an dieser Zahlung liegt über null und höchstens bei eins" (0 < a && a ≤ 1))]) atTime]

end GermanLegalLean.BGB.ContinuedCommunityDescendantExclusion
