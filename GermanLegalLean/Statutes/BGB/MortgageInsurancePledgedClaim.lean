import GermanLegalLean.Statutes.BGB.MortgageAdditionalCollateral
import GermanLegalLean.Statutes.BGB.PledgedClaimPriority
import GermanLegalLean.Statutes.BGB.PledgedClaimProceeds

namespace GermanLegalLean.BGB.MortgageInsurancePledgedClaim

open AvoidanceGrounds (Moment Observation)
open MortgageAdditionalCollateral (InsuranceClaim Event Payment BuildingPayment RestorationPayment)
open MortgageEstablishmentAndScope (Money)
open PledgesOnRightsEstablishment (RightPledgeKey RightPledgeAt)
open PledgedClaimNotice (ClaimRelationship)
open PledgedClaimCollection (Readiness AgreementAssessment Tender CollectionRequest CollectionLimit)
open PledgedClaimProceeds (CreditAllocation InvestmentScope)
open PledgedClaimPriority (CompetingPledge RankFinding)

abbrev source := MortgageAdditionalCollateral.pledgeEffectsOpenSource

private def fact (label : String) (v : Evidence) (refs : List String := [source]) : Guard :=
  .fact label v refs

private def missing (label : String) : Guard := fact label .unknown

private def same (x y : Observation) : Bool := match x,y with
  | .occurred a,.occurred b => a.noLaterThan b && b.noLaterThan a
  | _,_ => false

private def eventMatches (a b : Event) : Bool :=
  !a.id.isEmpty && a.id == b.id && same a.occurred b.occurred

private def chronological (a b : Observation) (label : String) : Guard := match a,b with
  | .occurred earlier,.occurred later => .check label (earlier.noLaterThan later)
  | .disputed,_ | _,.disputed => fact label .disputed
  | .absent,_ | _,.absent => fact label .no
  | _,_ => missing label

private def distinctActs (a b : Event) (label : String) : Guard :=
  if a.legallyEffective == .yes && b.legallyEffective == .yes && a.id == b.id && !a.id.isEmpty then
    fact label .disputed
  else .top

private def outcome (g : Guard) : Evidence :=
  if g.established then .yes
  else if g.established false then .no
  else if g.gaps.any (fun p => p.evidence == Evidence.disputed) then .disputed else .unknown

private def branchGuard (rules : List (Branch String)) (id : String) : Guard :=
  (rules.find? (·.id == id)).elim (missing "Das einschlägige Pfandrechtsergebnis ist zu prüfen") (·.guard)

private def report (id subject text : String) (sources : List String) (guard : Guard) (atTime : Observation) : Branch String :=
  ⟨id,sources.eraseDups,subject,text,guard,if guard.established then atTime.when?.bind Moment.tick? else none⟩

structure RankReview where
  competing : List CompetingPledge := []
  findings : List RankFinding := []
  completeAtTheSamePortion : Evidence := .unknown
  collectionPortionBelongsToThisClaimAndPosition : Evidence := .unknown
  deriving Repr

structure Review where
  insurance : InsuranceClaim
  act : Event
  extent : String
  readiness : Readiness
  rankings : RankReview
  agreements : List AgreementAssessment := []
  insurancePaysMoneyForThisConcreteClaim : Evidence := .unknown
  deriving Repr

def Review.key (r : Review) : RightPledgeKey :=
  let p := r.insurance.position
  let m := p.security.mortgage
  ⟨m.id,p.id,m.securedClaim,r.extent⟩

def Review.active (r : Review) : Guard := .all [
  r.insurance.positionBefore r.act source,
  .check "Geprüfter Anteil der konkret bezeichneten Forderung" !r.extent.isEmpty,
  fact "Der Schaden betrifft gerade die in § 1128 bezeichnete Gebäudeversicherung" (r.insurance.kind.assessed .building),
  distinctActs r.insurance.loss r.act "Schadensereignis und Einziehung oder Zahlung sind mit derselben Ereigniskennung belegt"]

def Review.asPledge (r : Review) : RightPledgeAt :=
  let p := r.insurance.position
  let m := p.security.mortgage
  ⟨⟨r.key,r.act.occurred,m.asOf,.claimForPerformance,p.existsInThisLegalScope,m.normApplicable⟩,
    m.creditor,r.insurance.beganToBeCovered,outcome r.active⟩

def Review.relationship (r : Review) : ClaimRelationship :=
  let p := r.insurance.position
  ⟨r.key,p.creditor,p.debtor,r.act.occurred,p.existsInThisLegalScope⟩

def Review.ordinary (r : Review) : PledgedClaimCollection.Case :=
  ⟨r.asPledge,r.relationship,r.readiness,.monetary r.insurancePaysMoneyForThisConcreteClaim,r.agreements⟩

def Review.priority (r : Review) : PledgedClaimPriority.Case :=
  ⟨r.asPledge,r.relationship,r.extent,r.rankings.collectionPortionBelongsToThisClaimAndPosition,
    r.rankings.competing,r.rankings.completeAtTheSamePortion,r.rankings.findings⟩

def Review.singlePosition (r : Review) : Guard :=
  .all [.deny (branchGuard (PledgedClaimPriority.priorityRules r.priority) "1290-multiple-pledges-on-the-same-collection-portion"),
    fact "Für diese Forderung und den maßgeblichen Anteil ist die Rangakte vollständig geprüft"
      (if r.rankings.completeAtTheSamePortion == .no then .unknown else r.rankings.completeAtTheSamePortion)
      [PledgedClaimPriority.prioritySource]]

def Review.rankForCollection (r : Review) (q : CollectionRequest) : Guard :=
  (PledgedClaimPriority.rankedCollectionRule
    ⟨r.priority,r.ordinary,q,r.rankings.collectionPortionBelongsToThisClaimAndPosition⟩).guard

structure Collection where
  request : CollectionRequest
  claimMayCurrentlyBeEnforcedApartFromMortgageAndPledgeRestrictions : Evidence := .unknown
  deriving Repr

def Collection.applies (c : Collection) (r : Review) : Guard := .all [
  r.active,
  .check "Einziehungsverlangen gehört zu genau diesem rechtlich beurteilten Vorgang" (c.request.id == r.act.id),
  distinctActs r.insurance.position.due r.act "Fälligkeit der Versicherungsforderung und gegenwärtiges Verlangen tragen dieselbe Ereigniskennung",
  r.insurance.position.due.seen r.insurance.position.security.mortgage.asOf
    "Gesondert festgestellte Fälligkeit der konkreten Versicherungsforderung" source,
  chronological r.insurance.position.due.occurred r.act.occurred
    "Die Versicherungsforderung war beim zugeordneten konkreten Einziehungsverlangen bereits fällig",
  fact "Das aktuelle Verlangen betrifft die ohne die besonders zu prüfenden Pfandrechtsfolgen durchsetzbare Versicherungsforderung" c.claimMayCurrentlyBeEnforcedApartFromMortgageAndPledgeRestrictions,
  r.rankForCollection c.request]

def Collection.assignmentInsteadOfPayment (c : Collection) (r : Review) : Guard := .all [
  c.applies r,
  branchGuard (PledgedClaimCollection.collectionRules r.ordinary c.request)
    "1282-assignment-in-lieu-may-be-demanded-in-collectable-extent"]

def Collection.maximum (c : Collection) (r : Review) : Option Money :=
  if (c.applies r).established then c.request.limit.bind (r.ordinary.allowedAmount ·) else none

inductive SpecialPayment where
  | building (facts : BuildingPayment) (approvedPaymentExtent : Money)
  | restoration (facts : RestorationPayment) (restorationPaymentExtent : Money)
  deriving Repr

private def address (p : Tender) (recipient : String) : Guard :=
  match p.recipient with
  | .sole party => .check "Empfänger der tatsächlichen Leistung stimmt mit der versicherten Person überein" (party == recipient)
  | .joint .. => .bottom
  | .unknown => missing "Tatsächlicher Leistungsempfänger der Versicherung"
  | .disputed => fact "Empfänger der Zahlung ist widersprüchlich belegt" .disputed

private def exactInsurance (a b : InsuranceClaim) : Bool :=
  let m := a.position.security.mortgage
  let n := b.position.security.mortgage
  a.position.id == b.position.id && a.position.debtor == b.position.debtor &&
    a.protectedPerson == b.protectedPerson && m.id == n.id && m.creditor == n.creditor &&
    m.securedClaim == n.securedClaim && m.land.id == n.land.id && a.policy == b.policy &&
    a.insuredThing.id == b.insuredThing.id && eventMatches a.loss b.loss

private def sameMoney (first second : Money) : Bool :=
  first.units == second.units && first.currencyUnit == second.currencyUnit && !first.currencyUnit.isEmpty

private def exactAmount (expected seen : Option Money) : Guard :=
  match expected,seen with
  | some first,some second => if sameMoney first second then .top
    else fact "Für dieselbe Zahlung sind verschiedene Beträge oder Einheiten belegt" .disputed
  | _,_ => missing "Die Betragsbelege betreffen den genau gleichen Zahlungsumfang"

private def Review.specialBinding (r : Review) (t : Tender) (i : InsuranceClaim) (p : Payment) (amount : Money) : Guard :=
  if !exactInsurance i r.insurance || !eventMatches p.occasion r.act || p.claim != r.insurance.position.id ||
      p.insurer != r.insurance.position.debtor || p.recipient != r.insurance.protectedPerson then
    missing "Besonderer Zahlungsweg muss genau denselben Versicherer, Zahlungsvorgang und dieselbe aktive Sicherung betreffen"
  else .all [address t p.recipient,exactAmount t.amount (some amount),t.madeAt.seen r.insurance.position.security.mortgage.asOf
      "Der besondere zugeordnete Zahlungsvorgang ist tatsächlich bezeichnet" [source],
    fact "Besondere Zahlung und allgemeine Empfängerprüfung gehören zur selben Forderung"
      (if t.id == r.act.id && t.pledge == r.key && t.debtor == p.insurer && same t.madeAt r.act.occurred then .yes else .unknown)]

def Review.specialPayment (r : Review) (t : Tender) (special : SpecialPayment) : Guard :=
  match special with
  | .building f amount => .all [r.specialBinding t f.insurance f.payment amount,
      (MortgageAdditionalCollateral.buildingPaymentRule {f with insurance := r.insurance}).guard]
  | .restoration f amount => .all [r.specialBinding t f.insurance f.payment amount,
      (MortgageAdditionalCollateral.restorationPaymentRule {f with insurance := r.insurance}).guard]

structure PaymentReview where
  tender : Tender
  limit : Option CollectionLimit := none
  actualPaymentMadeForThisExtent : Evidence := .unknown
  separatelyPermittedEarlyPayment : Evidence := .unknown
  special : List SpecialPayment := []
  specialRoutesForThisPaymentExhaustivelyChecked : Evidence := .unknown
  deriving Repr

def PaymentReview.actual (p : PaymentReview) (r : Review) : Guard :=
  if p.tender.id != r.act.id || p.tender.pledge != r.key || p.tender.debtor != r.insurance.position.debtor then
    missing "Zahlungsempfänger, tatsächlicher Vorgang und genau derselbe Versicherer müssen einander zugeordnet sein"
  else .all [
    (match p.tender.madeAt,r.act.occurred with
     | .occurred a,.occurred b =>
       if same (.occurred a) (.occurred b) then .top
       else fact "Derselbe nachgewiesene Zahlungsvorgang ist mit verschiedenen Zeitpunkten eingetragen" .disputed
     | .disputed,_ | _,.disputed => fact "Zeitpunkt des bestätigten Zahlungsvorgangs ist streitig" .disputed
     | _,_ => missing "Der konkret gleiche Zeitpunkt von Zahlung und Empfängerprüfung ist bestimmt"),
    distinctActs r.insurance.loss r.act "Schadensereignis und Zahlung tragen dieselbe Ereigniskennung",
    distinctActs r.insurance.position.due r.act "Fälligkeit der Versicherungsforderung und Zahlung tragen dieselbe Ereigniskennung",
    (match p.tender.amount with
     | some amount => .check "Bewirkte Zahlung umfasst einen positiven Betrag in einer bezeichneten Einheit"
        (0 < amount.units && !amount.currencyUnit.isEmpty)
     | none => missing "Betrag der tatsächlich bewirkten Versicherungszahlung"),
    fact "Es wurde im angegebenen Umfang tatsächlich bezahlt" p.actualPaymentMadeForThisExtent,
    .any [
      .all [
        r.insurance.position.due.seen r.insurance.position.security.mortgage.asOf
          "Fälligkeit der Versicherungsforderung ist konkret festgestellt" source,
        chronological r.insurance.position.due.occurred r.act.occurred "Leistung erfolgt frühestens bei Fälligkeit der Versicherungsforderung"],
      fact "Eine bei dieser Versicherung auch vor Fälligkeit zulässige Zahlung ist für den konkreten Vorgang belegt"
        p.separatelyPermittedEarlyPayment]]

def PaymentReview.generalJoint (p : PaymentReview) (r : Review) : Guard := .all [
  r.active,p.actual r,r.singlePosition,
  branchGuard (PledgedClaimCollection.preTenderRules r.ordinary p.tender)
    "1281-particular-performance-has-the-required-joint-recipients"]

def PaymentReview.generalSole (p : PaymentReview) (r : Review) : Guard := .all [
  r.active,p.actual r,
  (PledgedClaimCollection.postTenderRule r.ordinary p.tender p.limit).guard,
  r.rankForCollection ⟨r.key,r.act.id,r.asPledge.holder,r.relationship.debtor,r.act.occurred,p.tender.amount,p.limit,
    p.tender.subjectOfThePledgedClaim⟩]

def PaymentReview.hasEffectAgainstMortgage (p : PaymentReview) (r : Review) : Guard :=
  let regular := Guard.any [p.generalJoint r,p.generalSole r]
  let special := match p.tender.recipient with
    | .sole person =>
      if person == r.insurance.protectedPerson then
        let examined := Guard.any (p.special.map (r.specialPayment p.tender))
        if p.specialRoutesForThisPaymentExhaustivelyChecked == .yes || examined.established then examined
        else .any [examined,missing "Ob ein besonderer wirksamer Zahlungsweg an den Versicherten eingreift"]
      else .bottom
    | .joint .. => .bottom
    | .unknown => missing "Der tatsächliche Zahlungsempfänger"
    | .disputed => fact "Empfänger der Zahlung ist widersprüchlich" .disputed
  .all [p.actual r,.any [regular,special]]

def exactPerformance (f : PledgedClaimProceeds.Performance) (p : PaymentReview) (r : Review) : Guard :=
  let phase := match f.route with
    | .section1281 => p.generalJoint r
    | .section1282 _ => p.generalSole r
    | _ => missing "Der tatsächlich vollzogene gesetzliche Zahlungsweg nach § 1281 oder § 1282 ist zugeordnet"
  .all [
    phase,
    (if f.id == r.act.id && f.pledge == r.key && same f.occurred r.act.occurred then .top
      else missing "Vollzogene Zahlung und Folge für den Gegenstand gehören zu demselben Vorgang"),
    exactAmount p.tender.amount f.tender.amount,
    f.qualifies r.ordinary [PledgedClaimProceeds.substitutePledgeSource]]

def substituteRules (r : Review) (p : PaymentReview) (f : PledgedClaimProceeds.Performance) : List (Branch String) :=
  (PledgedClaimProceeds.substitutionRules r.ordinary f).map fun b =>
    let g := Guard.all [exactPerformance f p r,b.guard]
    {b with sources := source :: b.sources, guard := g, eventAt := if g.established then b.eventAt else none}

def creditRule (r : Review) (p : PaymentReview) (f : PledgedClaimProceeds.Performance) (credit : CreditAllocation) : Branch String :=
  let b := PledgedClaimProceeds.creditRule r.ordinary f credit
  let g := Guard.all [exactPerformance f p r,b.guard]
  {b with sources := source :: b.sources, guard := g, eventAt := if g.established then b.eventAt else none}

def investmentRules (r : Review) (p : PaymentReview) (f : PledgedClaimProceeds.Performance) (investment : InvestmentScope) : List (Branch String) :=
  (PledgedClaimProceeds.investmentRules r.ordinary f investment).map fun b =>
    let g := Guard.all [exactPerformance f p r,b.guard]
    {b with sources := source :: b.sources, guard := g, eventAt := if g.established then b.eventAt else none}

structure KnowledgeReview where
  mortgage : String
  claim : String
  debtor : String
  act : Event
  visibleInTheLandRegisterAtThisTime : Evidence := .unknown
  insurerInvokesIgnoranceOfTheIdentifiedMortgage : Evidence := .unknown
  deriving Repr

def KnowledgeReview.ignoranceBar (k : KnowledgeReview) (r : Review) : Guard :=
  let p := r.insurance.position
  let m := p.security.mortgage
  if k.mortgage != m.id || k.claim != p.id || k.debtor != p.debtor || !eventMatches k.act r.act then
    missing "Einwand und Grundbuchkenntnis gehören zur selben Hypothek und zum selben Zahlungsvorgang"
  else .all [r.active,(MortgageAdditionalCollateral.noIgnoranceRule
    ⟨r.insurance,k.mortgage,k.visibleInTheLandRegisterAtThisTime,k.insurerInvokesIgnoranceOfTheIdentifiedMortgage⟩).guard]

def paymentFinding (r : Review) (p : PaymentReview) : Branch String :=
  report "1128-3-discharge-against-the-mortgage-holder" r.insurance.position.id
    "Die konkret bezeichnete Zahlung ist gegenüber dem benannten Hypothekengläubiger auf einem der geprüften gesetzlichen Zahlungswege wirksam."
    [source] (p.hasEffectAgainstMortgage r) r.act.occurred

end GermanLegalLean.BGB.MortgageInsurancePledgedClaim
