import GermanLegalLean.Statutes.BGB.ContinuedCommunityShareOrders
import GermanLegalLean.Statutes.BGB.ContinuedCommunityTestamentaryTakeover

namespace GermanLegalLean.BGB.ContinuedCommunityMandatoryRules

open FamilySupport ContinuedCommunityEntry MarriageContracts MarriageContractEffects CommunityAssetHoldings
open ContinuedCommunityShareOrders (Reduction OriginalShareValue)
open ContinuedCommunityTestamentaryTakeover (Order TakeoverTerm FarmTerm)
open ContinuedCommunityTestamentaryConsent (IndividualClause IndividualConsentRecord TestamentaryRoute requiredSource)
open ContinuedCommunityExclusion (FamilyWill)
open MarriageImpediments (Key)
open Std.Internal (mkRat)
open PerformanceBreach (Occurrence)

abbrev mandatorySource := "bgb.1518.1.contrary-testamentary-or-contractual-arrangements-cannot-be-made"
abbrev preservationSource := "bgb.1518.2.spouses-remain-free-to-revoke-the-continuation-agreement-by-marriage-contract"

structure OtherContract where
  marriage : Key
  id : String
  clause : String
  agreedAt : Occurrence
  identifiedAgreementOfBothSpouses : Evidence := .unknown
  otherApplicableRequirementsSatisfied : Evidence := .unknown

inductive Instrument where
  | testamentary (will : FamilyWill)
  | maritalContract (document : OperativeAgreement) (clause : String)
  | otherContract (document : OtherContract)

def Instrument.identifier : Instrument → String
  | .testamentary w => w.document
  | .maritalContract doc _ => doc.contract.id
  | .otherContract doc => doc.id

def Instrument.provision : Instrument → String
  | .testamentary w => w.clause
  | .maritalContract _ clause => clause
  | .otherContract doc => doc.clause

def Instrument.formed (i : Instrument) (d : DeathOfSpouse) : Guard :=
  match i with
  | .testamentary w => w.formGuard d mandatorySource
  | .maritalContract doc clause =>
    if doc.contract.marriage != d.former.marriage then
      gap mandatorySource "Der konkret geprüfte Vertrag stammt von beiden Ehegatten derselben güterrechtlichen Angelegenheit"
    else .all [doc.applies d.assessedAt mandatorySource,
      .check "Die einzelne vertragliche Anordnung ist in dem konkret bezeichneten Ehevertrag bestimmt" !clause.isEmpty]
  | .otherContract doc =>
    if doc.marriage != d.former.marriage then gap mandatorySource "Die Vertragsparteien sind dieselben Ehegatten der Fortsetzungsfrage"
    else .all [
      .check "Der zwischen beiden Ehegatten vereinbarte konkrete Vertrag und seine geprüfte Klausel sind identifiziert"
        (!doc.id.isEmpty && !doc.clause.isEmpty && !doc.agreedAt.name.isEmpty),
      doc.agreedAt.observed d.assessedAt "Konkrete vertragliche Anordnung der Ehegatten" [mandatorySource],
      fact mandatorySource "Beide Ehegatten haben die konkret bezeichnete Anordnung in dem gesetzten Umfang vertraglich getroffen"
        doc.identifiedAgreementOfBothSpouses,
      fact mandatorySource "Anspruch und Einordnung der vertraglichen Anordnung sind abgesehen vom konkret geprüften Widerspruch rechtlich festgestellt"
        doc.otherApplicableRequirementsSatisfied]

structure LegalQuestion where
  marriage : Key
  originalAgreement : String
  pool : String
  object : String
  issue : String
  operationAt : Tick
  normSet : String
  interpretation : String
  deriving BEq, Repr

inductive ApplicationTime where
  | afterOpening
  | assessedWhileBothLive (community : Community) (enactedCaseProspectivelyIndividuallyAssessed : Evidence)
      (testamentFormOfThisLivingCaseVerified : Evidence)

structure Arrangement where
  former : DeathOfSpouse
  question : LegalQuestion
  instrument : Instrument
  meaningOfPreciselyThisArrangementEstablished : Evidence := .unknown
  applicationTime : ApplicationTime := .afterOpening

def Arrangement.timeScope (r : Arrangement) : Guard :=
  let d := r.former
  match r.applicationTime with
  | .afterOpening => .all [d.mark mandatorySource,r.instrument.formed d]
  | .assessedWhileBothLive c assessed willForm => .all [
    c.active mandatorySource,
    .check "Die lebzeitige Prüfung betrifft die tatsächlich bezeichnete frühere Gütergemeinschaft und den damaligen Prüfzeitpunkt"
      (c.marriage == d.former.marriage && c.agreement.contract.id == d.former.agreement.contract.id && c.reviewedAt == d.assessedAt),
    fact mandatorySource "Die bezeichnete Anordnung wird zu Lebzeiten beider Ehegatten hinsichtlich einer konkret geprüften möglichen späteren Fortsetzung beurteilt"
      assessed,
    (match d.died.occurred,d.died.time with
     | .yes,some died => .check "Die lebzeitige Untersuchung liegt vor dem dokumentierten ersten Todesfall" (d.assessedAt < died)
     | .disputed,_ => fact mandatorySource "Eine bereits durch Tod erfolgte Auflösung der bezeichneten Ehe ist streitig" .disputed
     | _,_ => .top),
    match r.instrument with
    | .testamentary w => .all [w.execution.observed d.assessedAt "Die konkrete Verfügung ist als lebzeitiger Errichtungsakt bezeichnet" [mandatorySource],
      .check "Die lebzeitige testamentarische Anordnung ist einem Ehegatten dieser bestimmten Gütergemeinschaft zugeordnet"
        (c.marriage.contains w.maker && w.marriage == c.marriage && w.agreement == c.agreement.contract.id),
      fact mandatorySource "Die testamentarische Form ist für die konkret bezeichnete lebzeitige Errichtung gesondert geprüft" willForm]
    | selected => selected.formed d]

def Arrangement.scope (r : Arrangement) : Guard := .all [
  r.timeScope,
  .check "Rechtsfrage, Gegenstand, maßgeblicher Anwendungszeitpunkt, Normfassung und Profil gehören zur konkret belegten Anordnung"
    (r.question.marriage == r.former.former.marriage && r.question.originalAgreement == r.former.former.agreement.contract.id &&
      !r.question.pool.isEmpty && !r.question.object.isEmpty && !r.question.issue.isEmpty &&
      r.question.operationAt ≤ r.former.assessedAt && r.question.normSet == "bgb-gii-xml-20261202-215508" &&
      !r.question.interpretation.isEmpty),
  fact mandatorySource "Der geregelte Inhalt ist für genau diese Rechtsfrage und diesen Umfang nach abgeschlossener Auslegung bestimmt"
    r.meaningOfPreciselyThisArrangementEstablished]

structure ComparedRule where
  exactQuestion : LegalQuestion
  instrument : String
  clause : String
  sameLegalEffectAndExtentIsAssessed : Evidence := .unknown
  deriving Repr

def ComparedRule.applies (r : ComparedRule) (a : Arrangement) : Guard :=
  if r.exactQuestion != a.question || r.instrument != a.instrument.identifier || r.clause != a.instrument.provision then
    gap mandatorySource "Die in Bezug genommene Regel und die vertragliche oder letztwillige Anordnung betreffen genau dieselbe Rechtsfrage"
  else fact mandatorySource "Die konkret zugeordnete Vorschrift ist auf diese Anordnung mit diesem Gegenstand und Wirkungsumfang anzuwenden"
    r.sameLegalEffectAndExtentIsAssessed

structure OtherMandatoryRule where
  paragraph : Nat
  sourceId : String
  exactlyDefinedStatutoryConsequence : String
  applicableFromThePinnedNormInThisScope : Evidence := .unknown
  consequencesLegallyIncompatible : Evidence := .unknown
  noPermittedDepartureInThisConcreteScope : Evidence := .unknown
  deriving Repr

/-- Aussagekennungen der gepinnten Normpakete für §§ 1483 bis 1517. -/
def protectedReferences : List (Nat × String) := [
  (1483,"bgb.1483.1.1.spouses-can-provide-for-continued-community"),
  (1483,"bgb.1483.1.2.joint-descendants-called-on-intestacy-participate"),
  (1483,"bgb.1483.1.3.deceased-spouses-community-share-excluded-from-estate"),
  (1483,"bgb.1483.1.3.otherwise-ordinary-inheritance-law-applies"),
  (1483,"bgb.1483.2.1.non-common-descendant-rights-computed-as-without-continuation"),
  (1484,"bgb.1484.1.1.survivor-may-refuse-continuation"),
  (1484,"bgb.1484.2.1.corresponding-refusal-and-avoidance-provisions"),
  (1484,"bgb.1484.2.2.supervisory-court-approval-for-carer"),
  (1484,"bgb.1484.3.1.same-effects-as-1482-on-refusal"),
  (1485,"bgb.1485.1.1.former-pool-continues-except-for-nonparticipating-descendant"),
  (1485,"bgb.1485.1.1.survivor-acquisitions-from-estate-enter-pool"),
  (1485,"bgb.1485.1.1.survivor-later-acquisitions-enter-pool"),
  (1485,"bgb.1485.2.1.common-descendants-own-assets-excluded"),
  (1485,"bgb.1485.3.1.corresponding-communal-title-without-conveyance"),
  (1485,"bgb.1485.3.1.corresponding-cooperation-in-register-correction"),
  (1486,"bgb.1486.1.1.survivor-acquires-reserved-property-under-1418-2-2-3"),
  (1486,"bgb.1486.1.1.survivors-existing-reserved-property-remains-reserved"),
  (1486,"bgb.1486.2.1.survivor-later-special-property"),
  (1486,"bgb.1486.2.1.survivors-existing-special-property-remains-special"),
  (1487,"bgb.1487.1.1.corresponding-rights-and-obligations-in-enumerated-scope"),
  (1487,"bgb.1487.1.1.entitled-descendants-have-other-spouse-role"),
  (1487,"bgb.1487.1.1.surviving-spouse-has-sole-manager-role"),
  (1487,"bgb.1487.2.1.survivors-internal-receivables-and-debts-performed-only-after-end"),
  (1488,"bgb.1488.1.deceased-obligations-in-former-pool-are-continued-pool-liabilities"),
  (1488,"bgb.1488.1.survivors-obligations-are-continued-pool-liabilities"),
  (1489,"bgb.1489.1.1.survivor-personally-liable-for-continued-pool-debts"),
  (1489,"bgb.1489.2.1.corresponding-heir-liability-if-solely-from-continuation"),
  (1489,"bgb.1489.2.1.pool-at-entry-replaces-inheritance-assets"),
  (1489,"bgb.1489.3.1.continuation-does-not-create-descendants-personal-liability"),
  (1490,"bgb.1490.1.participating-descendants-share-not-in-their-estate"),
  (1490,"bgb.1490.2.eligible-descendants-replace-deceased-participant"),
  (1490,"bgb.1490.3.remaining-participating-descendants-acquire-share-by-accretion"),
  (1490,"bgb.1490.3.surviving-spouse-acquires-share-if-no-participating-descendant-remains"),
  (1491,"bgb.1491.1.1.participating-descendant-may-waive-own-share"),
  (1491,"bgb.1491.1.2.court-declaration-in-publicly-certified-form"),
  (1491,"bgb.1491.1.3.probate-court-should-notify-survivor-and-other-participants"),
  (1491,"bgb.1491.2.1.contract-with-survivor-and-all-other-participating-descendants"),
  (1491,"bgb.1491.2.2.waiver-contract-requires-notarial-record"),
  (1491,"bgb.1491.3.1.family-court-approval-when-parental-custody-or-guardianship"),
  (1491,"bgb.1491.3.2.supervisory-court-approval-when-carer-waives"),
  (1491,"bgb.1491.4.1.waiver-has-effects-of-death-without-descendants"),
  (1492,"bgb.1492.1.1.survivor-may-terminate-at-any-time"),
  (1492,"bgb.1492.1.2.publicly-authenticated-declaration-to-responsible-probate-court"),
  (1492,"bgb.1492.1.3.notice-to-entitled-descendants"),
  (1492,"bgb.1492.1.3.notice-to-family-court-when-survivor-is-legal-representative"),
  (1492,"bgb.1492.1.3.notice-to-supervisory-court-when-care-exists"),
  (1492,"bgb.1492.2.1.survivor-and-entitled-descendants-may-contract-to-end"),
  (1492,"bgb.1492.2.2.contract-requires-notarial-form"),
  (1492,"bgb.1492.3.1.directed-supervisory-court-approval-for-carer"),
  (1493,"bgb.1493.1.1.establishment-of-civil-partnership-terminates-continuation"),
  (1493,"bgb.1493.1.1.remarriage-terminates-continuation"),
  (1493,"bgb.1493.2.1.notice-of-intended-remarriage-and-inventory"),
  (1493,"bgb.1493.2.1.terminate-and-bring-about-partition-before-remarriage"),
  (1493,"bgb.1493.2.2.court-may-permit-later-termination-and-partition"),
  (1493,"bgb.1493.2.3.corresponding-application-with-supervisory-court-for-protected-adult"),
  (1493,"bgb.1493.3.1.registry-office-reports-marriage-registration-to-family-court"),
  (1494,"bgb.1494.1.1.death-of-survivor-terminates-continuation"),
  (1494,"bgb.1494.2.1.missing-person-law-effective-death-time-terminates-continuation"),
  (1495,"bgb.1495.1.1.future-rights-endangered-by-incapacity-or-abuse"),
  (1495,"bgb.1495.1.2.maintenance-breach-and-future-material-danger"),
  (1495,"bgb.1495.1.3.management-in-assigned-scope-of-survivors-carer"),
  (1495,"bgb.1495.1.4.actual-or-hypothetical-forfeiture-of-parental-custody"),
  (1495,"bgb.1495.1.entitled-descendant-may-petition-against-survivor"),
  (1496,"bgb.1496.1.judicial-termination-effective-upon-finality"),
  (1496,"bgb.1496.2.termination-applies-to-all-descendants-even-if-one-petitioned"),
  (1497,"bgb.1497.1.1.survivor-and-descendants-settle-pool-after-end"),
  (1497,"bgb.1497.2.1.until-settlement-section-1419"),
  (1497,"bgb.1497.2.1.until-settlement-section-1472"),
  (1497,"bgb.1497.2.1.until-settlement-section-1473"),
  (1498,"bgb.1498.1.1.entitled-descendants-replace-other-spouse"),
  (1498,"bgb.1498.1.1.reference-only-to-section-1477-paragraph-1"),
  (1498,"bgb.1498.1.1.reference-to-section-1475"),
  (1498,"bgb.1498.1.1.reference-to-section-1476"),
  (1498,"bgb.1498.1.1.reference-to-section-1479"),
  (1498,"bgb.1498.1.1.reference-to-section-1480"),
  (1498,"bgb.1498.1.1.reference-to-section-1481-paragraph-1"),
  (1498,"bgb.1498.1.1.reference-to-section-1481-paragraph-3"),
  (1498,"bgb.1498.1.1.survivor-takes-place-of-sole-manager"),
  (1498,"bgb.1498.2.only-survivor-owes-uncredited-reimbursement"),
  (1499,"bgb.1499.1.1.survivors-debts-at-entry-under-former-pool-conditions"),
  (1499,"bgb.1499.1.2.later-debt-allocated-to-survivor-by-hypothetical-previous-regime"),
  (1499,"bgb.1499.1.3.endowment-to-nonparticipating-descendant"),
  (1499,"bgb.1499.1.3.excess-of-endowment-to-participating-descendant"),
  (1499,"bgb.1499.1.exclusively-allocated-to-surviving-spouse-in-settlement"),
  (1500,"bgb.1500.1.1.former-sole-debt-debited-insofar-as-no-heir-coverage"),
  (1500,"bgb.1500.2.1.former-replacement-debited-in-same-way"),
  (1501,"bgb.1501.1.1.pool-paid-waiver-compensation-debited-to-descendant-half"),
  (1501,"bgb.1501.1.1.pool-paid-waiver-compensation-included-in-pool"),
  (1501,"bgb.1501.2.1.survivor-and-remaining-descendants-may-agree-otherwise-before-end"),
  (1501,"bgb.1501.2.2.agreement-also-binds-descendants-who-join-later"),
  (1501,"bgb.1501.2.2.agreement-requires-notarial-record"),
  (1502,"bgb.1502.1.1.surviving-spouse-may-take-whole-pool-or-assets-against-value"),
  (1502,"bgb.1502.1.2.survivors-takeover-right-not-inheritable"),
  (1502,"bgb.1502.2.1.no-survivor-takeover-after-1495-decision"),
  (1502,"bgb.1502.2.2.descendants-may-take-deceased-spouses-qualifying-items-against-value"),
  (1502,"bgb.1502.2.3.descendants-exercise-only-jointly"),
  (1503,"bgb.1503.1.1.descendants-divide-half-by-hypothetical-intestate-quotas-at-actual-end"),
  (1503,"bgb.1503.2.1.equalize-advances-under-descendant-rules"),
  (1503,"bgb.1503.2.1.no-repeat-of-adjustments-in-original-inheritance"),
  (1503,"bgb.1503.3.1.waiver-compensation-borne-by-benefiting-descendants"),
  (1504,"bgb.1504.1.descendants-liable-under-1480-owe-each-other"),
  (1504,"bgb.1504.1.internal-contribution-based-on-actual-pool-shares"),
  (1504,"bgb.1504.2.corresponding-sections-1990-and-1991"),
  (1504,"bgb.1504.2.only-allocated-objects-are-liable"),
  (1505,"bgb.1505.1.actual-end-replaces-opening-of-inheritance"),
  (1505,"bgb.1505.1.compulsory-share-supplement-corresponds-for-entitled-descendant"),
  (1505,"bgb.1505.1.half-of-that-value-is-compulsory-share"),
  (1505,"bgb.1505.1.pools-share-at-end-substitutes-legal-inheritance-share"),
  (1506,"bgb.1506.1.unworthy-common-descendant-is-unworthy-of-share"),
  (1506,"bgb.1506.2.corresponding-unworthiness-procedure-and-effects"),
  (1507,"bgb.1507.1.probate-court-certifies-continuation-on-surviving-spouses-application"),
  (1507,"bgb.1507.2.inheritance-certificate-rules-apply-correspondingly"),
  (1509,"bgb.1509.1.exclusion-of-continuation-by-testament-against-surviving-spouse"),
  (1509,"bgb.1509.2.eligible-and-actually-filed-petition-to-annul-marriage"),
  (1509,"bgb.1509.3.corresponding-application-of-compulsory-share-deprivation"),
  (1510,"bgb.1510.1.excluded-continuation-treats-share-under-section-1482"),
  (1511,"bgb.1511.1.1.testamentary-exclusion-of-a-common-descendant-at-first-death"),
  (1511,"bgb.1511.2.1.excluded-descendant-may-demand-counterfactual-compulsory-share-from-continued-pool"),
  (1511,"bgb.1511.2.1.separate-inheritance-rights-are-preserved"),
  (1511,"bgb.1511.2.2.corresponding-compulsory-share-provisions"),
  (1511,"bgb.1511.3.1.actual-payment-is-credited-at-division-under-section-1501"),
  (1511,"bgb.1511.3.2.internal-burden-falls-on-descendants-who-benefit-from-exclusion"),
  (1512,"bgb.1512.1.testamentary-reduction-of-the-later-share-to-no-less-than-half"),
  (1513,"bgb.1513.1.1.withdrawal-of-share-when-compulsory-share-could-be-withdrawn"),
  (1513,"bgb.1513.1.2.corresponding-application-of-section-2336-second-and-third-paragraphs"),
  (1513,"bgb.1513.2.1.protective-limitation-of-the-share-corresponding-to-section-2338"),
  (1514,"bgb.1514.1.testamentary-gift-to-third-party-from-lawfully-removed-amount"),
  (1515,"bgb.1515.1.1.testamentary-takeover-right-of-a-descendant-on-partition-against-value"),
  (1515,"bgb.1515.2.1.farm-may-be-valued-at-earnings-value-or-a-price-not-below-it"),
  (1515,"bgb.1515.2.2.corresponding-farm-valuation-under-section-2049"),
  (1515,"bgb.1515.3.1.survivor-may-be-granted-the-specific-farm-takeover-right"),
  (1516,"bgb.1516.1.1.other-spouses-consent-required-for-specified-testamentary-clauses"),
  (1516,"bgb.1516.2.1.consent-cannot-be-given-through-a-representative"),
  (1516,"bgb.1516.2.2.consent-declaration-requires-notarial-recording"),
  (1516,"bgb.1516.2.3.consent-is-irrevocable"),
  (1516,"bgb.1516.3.1.spouses-can-make-those-dispositions-in-a-joint-will"),
  (1517,"bgb.1517.1.1.ante-mortem-waiver-of-the-continued-community-share-requires-other-spouses-consent"),
  (1517,"bgb.1517.1.1.rescission-of-that-waiver-also-requires-other-spouses-consent"),
  (1517,"bgb.1517.1.2.corresponding-irrevocability-of-the-other-spouses-consent"),
  (1517,"bgb.1517.1.2.corresponding-notarial-recording-of-the-other-spouses-consent"),
  (1517,"bgb.1517.2.1.corresponding-application-of-inheritance-waiver-rules")]

def OtherMandatoryRule.referenceKnown (r : OtherMandatoryRule) : Bool :=
  protectedReferences.contains (r.paragraph,r.sourceId)

def OtherMandatoryRule.scopedReference (r : OtherMandatoryRule) : Guard :=
  .check "Die konkret zitierte Rechtsfolge gehört zum nachgewiesenen Satz- oder Regelspektrum der betreffenden geltenden Vorschrift"
    (r.referenceKnown && !r.exactlyDefinedStatutoryConsequence.isEmpty)

def OtherMandatoryRule.clashes (r : OtherMandatoryRule) : Guard := .all [
  r.scopedReference,
  fact mandatorySource "Die bezeichnete Rechtsfolge dieser Vorschrift greift im konkret zugeordneten Bereich der gepinnten Fassung"
    r.applicableFromThePinnedNormInThisScope,
  fact mandatorySource "Die Anordnung beansprucht in derselben Frage und demselben Umfang eine rechtlich unvereinbare Wirkung"
    r.consequencesLegallyIncompatible,
  fact mandatorySource "Die einschlägige Vorschrift oder eine konkret eingreifende Ausnahme eröffnet hier keine Abweichung"
    r.noPermittedDepartureInThisConcreteScope]

inductive Disagreement where
  | retainedBelowHalf (assessment : Reduction)
  | farmPriceBelowEarnings (assessment : Order)
  | individualClauseLacksRequiredConsent (clause : IndividualClause) (consent : IndividualConsentRecord)
  | other (finding : OtherMandatoryRule)

def Disagreement.sources : Disagreement → List String
  | .retainedBelowHalf _ => [ContinuedCommunityShareOrders.reductionSource]
  | .farmPriceBelowEarnings _ => [ContinuedCommunityTestamentaryTakeover.farmSource]
  | .individualClauseLacksRequiredConsent .. => [requiredSource]
  | .other entry => if entry.referenceKnown then [entry.sourceId] else []

def Disagreement.test (r : Disagreement) (a : Arrangement) : Guard :=
  match r with
  | .retainedBelowHalf assessment =>
    let s := assessment.target
    let w := s.matter.clause.will
    if a.instrument.identifier != w.document || a.instrument.provision != w.clause ||
        a.question.pool != s.matter.continuation.continuedPool || a.question.object != s.interest.share ||
        a.question.operationAt != s.settlement.point.atTime || a.former.whoDied != s.matter.death.whoDied ||
        a.former.died.time != s.matter.death.died.time then
      gap mandatorySource "Die konkrete Halbgrenze wird für den gleichen Anteilsinhaber, den betroffenen Anteil und dieselbe Abrechnung geprüft"
    else .all [s.scope .reduceShare mandatorySource,
      match assessment.retained with
      | .fraction keep => .check "Die konkret vorgesehene Restquote unterschreitet die gesetzliche Halbgrenze" (keep < mkRat 1 2)
      | .fixedCents keep => .all [assessment.original.checked s mandatorySource,
        match assessment.original.cents s mandatorySource with
        | some original => .check "Die konkret vorgesehene Restauszahlung unterschreitet die gesetzliche Halbgrenze" (keep < original * mkRat 1 2)
        | none => gap mandatorySource "Für den Widerspruch zur Halbgrenze muss der Ausgangsanteil beziffert sein"]
      | .unknown => gap mandatorySource "Die rechtlich beanspruchte Restquote ist zur Prüfung dieses Widerspruchs bestimmt"
      | .disputed => fact mandatorySource "Die angeordnete Restquote ist streitig" .disputed]
  | .farmPriceBelowEarnings assessment =>
    let w := assessment.matter.clause.will
    let d := assessment.matter.death
    if a.instrument.identifier != w.document || a.instrument.provision != w.clause ||
        a.question.pool != assessment.distribution.subject || a.question.object != assessment.object.id ||
        a.question.operationAt != assessment.distribution.point.atTime || a.former.whoDied != d.whoDied || a.former.died.time != d.died.time then
      gap mandatorySource "Der konkrete Wertkonflikt betrifft dieselbe Teilungsmaßnahme am hier bezeichneten Landgut"
    else .all [assessment.scope mandatorySource,assessment.distribution.pending mandatorySource,
      assessment.object.belongs assessment.distribution mandatorySource,
      assessment.recipientQualifiedAt a.question.operationAt mandatorySource,
      match assessment.term with
      | .farm f => .all [f.bound assessment.object assessment.matter.clause.key,
        f.appraised a.question.pool a.question.operationAt,
        match f.term,f.appraisal.earningsValueCents with
        | .expresslyAtSetPrice price,some floor => .check "Der konkret vorgeschriebene Preis unterschreitet den gesetzlichen Ertragswertansatz" (price < floor)
        | .interpretationDisputed,_ => fact mandatorySource "Die vorgeschriebene landwirtschaftliche Bewertung ist streitig" .disputed
        | .interpretationUnknown,_ | .expresslyAtSetPrice _,none => gap mandatorySource "Der vorgeschriebene Preis und der gesetzliche Grenzwert sind ermittelt"
        | _,_ => .bottom]
      | .ordinary _ => .bottom
      | .unknown => gap mandatorySource "Eine konkrete Landgutanordnung und ihr Preis sind zugeordnet"
      | .disputed => fact mandatorySource "Die Zuordnung des Preises für die konkrete Übernahme ist streitig" .disputed]
  | .individualClauseLacksRequiredConsent clause consent =>
    match a.instrument with
    | .testamentary w =>
      if clause.will.document != w.document || clause.will.clause != w.clause || clause.will.maker != w.maker ||
          clause.will.execution.name != w.execution.name || clause.subject != a.question.object then
        gap mandatorySource "Die zum Zustimmungswiderspruch bezeichnete konkrete Einzelfallklausel korrespondiert mit demselben Verfügungsakt"
      else .all [clause.covered a.former requiredSource,
        .deny (consent.sufficient clause a.former)]
    | .maritalContract .. | .otherContract _ => .bottom
  | .other explicit => explicit.clashes

structure Review where
  arrangement : Arrangement
  rule : ComparedRule
  disagreement : Disagreement

def Review.forbidden (r : Review) : Guard := .all [r.arrangement.scope,
  r.rule.applies r.arrangement,r.disagreement.test r.arrangement]

def Review.ruleFor (r : Review) : Branch String :=
  emit "konkret-widersprechende-anordnung-im-geprueften-umfang-unzulaessig"
    (r.arrangement.instrument.identifier ++ " / " ++ r.arrangement.instrument.provision ++ " / " ++ r.arrangement.question.issue)
    "Die konkret bezeichnete testamentarische oder vertragliche Anordnung ist in dem Umfang unzulässig, in dem sie der hier anwendbaren Vorschrift über die Fortsetzung widerspricht."
    (mandatorySource :: r.disagreement.sources) r.forbidden (some r.arrangement.question.operationAt)

structure RevokingAgreement where
  community : Community
  original : ContinuationInstrument
  amendment : OperativeAgreement
  originalInstrumentId : String
  relevantClause : String
  examinedAt : Tick
  specificallyRevokesOriginalContinuationAgreement : Evidence := .unknown
  thePartiesStillMarriedAtTheChange : Evidence := .unknown
  amendmentFollowedOriginalWithinSameTick : Evidence := .unknown
  effectiveBeforeFirstDeathWithinSameTick : Evidence := .unknown
  deriving Repr

def RevokingAgreement.originalAvailable (r : RevokingAgreement) : Guard :=
  let source := preservationSource
  match r.original with
  | .agreed doc scope content =>
    if doc.contract.id != r.originalInstrumentId || doc.contract.marriage != r.community.marriage then
      gap source "Der aufgehobene Vertrag ist der wirksam von denselben Ehegatten vereinbarte Fortsetzungsvertrag"
    else .all [doc.applies r.examinedAt source,
      fact source "Die ursprüngliche Abrede erfasst dieselbe konkrete eheliche Gütergemeinschaft" scope,
      fact source "Der ursprüngliche Vertrag begründet die genau bezeichnete Fortsetzungsabrede für den Todesfall" content,
      match doc.begins.time,r.amendment.contract.signed.time with
      | some original,some signed =>
        if original == signed then fact source "Die neue Aufhebungsabrede wurde innerhalb derselben Marke nach Wirksamwerden der ursprünglichen Abrede geschlossen"
          r.amendmentFollowedOriginalWithinSameTick
        else .check "Die neue Abrede folgt dem Wirksamwerden der tatsächlich bestehenden Fortsetzungsabrede" (original < signed)
      | _,_ => gap source "Wirksamwerden des früheren und Abschluss des die Abrede ändernden Vertrags sind zeitlich zugeordnet"]
  | .none .yes => .bottom
  | .none .disputed | .disputed => fact source "Bestand des konkret bezeichneten Ausgangsvertrags ist streitig" .disputed
  | _ => gap source "Die tatsächlich bestehende ehevertragliche Fortsetzungsabrede wird bestimmt"

def RevokingAgreement.effective (r : RevokingAgreement) : Guard := .all [
  r.originalAvailable,r.amendment.applies r.examinedAt preservationSource,
  .check "Dieselben Ehegatten haben eine neue ehevertragliche Vereinbarung zu der konkret bezeichneten Klausel getroffen"
    (r.amendment.contract.marriage == r.community.marriage && r.amendment.contract.id != r.originalInstrumentId &&
      !r.relevantClause.isEmpty),
  fact preservationSource "Die ehevertragliche Klausel hebt genau die konkret bezeichnete bisherige Fortsetzungsvereinbarung wirksam auf"
    r.specificallyRevokesOriginalContinuationAgreement,
  fact preservationSource "Die bezeichnete Ehe bestand bei der im neuen Ehevertrag bestimmten Aufhebung rechtlich noch"
    r.thePartiesStillMarriedAtTheChange]

def RevokingAgreement.forOpening (r : RevokingAgreement) (d : ContinuationReview) : Guard :=
  let f := d.death
  if r.community.marriage != f.former.marriage || r.community.agreement.contract.id != f.former.agreement.contract.id then
    gap preservationSource "Die ehevertragliche Aufhebung gehört zu dieser früher vereinbarten Fortsetzung und diesem Erbfall"
  else .all [r.effective,f.mark preservationSource,
    (match d.agreement with
     | .agreed doc _ _ =>
       if doc.contract.id == r.originalInstrumentId && doc.begins.time == match r.original with
         | .agreed earlier _ _ => earlier.begins.time
         | _ => none then .top
       else gap preservationSource "Die tatsächlich aufgehobene Vereinbarung ist die Fortsetzungsabrede gerade dieser späteren Erbfallprüfung"
     | _ => gap preservationSource "Der konkret aufgehobene Fortsetzungsvertrag wird im Ausgangssachverhalt bestimmt"),
    match r.amendment.begins.time,f.died.time with
    | some begins,some died =>
      if begins == died then fact preservationSource "Die Aufhebung wurde innerhalb derselben Marke noch vor dem ersten Todesfall wirksam"
        r.effectiveBeforeFirstDeathWithinSameTick
      else .check "Die Änderung der Fortsetzungsvereinbarung wurde vor dem ersten Todesfall wirksam" (begins < died)
    | _,_ => gap preservationSource "Die konkrete Aufhebung wird zeitlich dem erstmaligen Anfall der Fortsetzung zugeordnet"]

def RevokingAgreement.rules (r : RevokingAgreement) (d : Option ContinuationReview := none) : List (Branch String) :=
  let chosen := r.amendment.contract.id ++ " / " ++ r.originalInstrumentId
  [emit "ehevertragliche-fortsetzungsvereinbarung-kann-wirksam-aufgehoben-werden" chosen
     "Die konkret fortsetzende ehevertragliche Vereinbarung wird durch die formwirksame neue Abrede derselben Ehegatten aufgehoben."
     [preservationSource,MarriageContracts.contractualFreedomSource] r.effective r.amendment.begins.time,
   emit "rechtzeitig-aufgehobene-vereinbarung-traegt-diese-fortsetzung-beim-erbfall-nicht" chosen
     "Die Aufhebung wurde vor dem fraglichen Erbfall wirksam. Der frühere Ehevertrag trägt die konkret bezeichnete Fortsetzung für diesen Tod daher nicht mehr."
     [preservationSource,ContinuedCommunityEntry.agreementSource]
     (d.elim (gap preservationSource "Eine konkrete spätere Erbfallprüfung ist hiervon getrennt zugeordnet") r.forOpening)
     (d.bind (·.death.died.time))]

def RevokingAgreement.sameArrangedClause (r : RevokingAgreement) (a : Arrangement) : Guard :=
  match a.instrument with
  | .maritalContract change clause => .all [r.effective,
    .check "Die erhaltene Aufhebungsbefugnis betrifft genau diese Vertragsklausel, ihren Wirksamkeitszeitpunkt und dieselbe frühere Fortsetzungsabrede"
      (change.contract.id == r.amendment.contract.id && change.contract.marriage == r.amendment.contract.marriage &&
        change.begins.time == r.amendment.begins.time && clause == r.relevantClause &&
        a.question.object == r.originalInstrumentId && a.question.originalAgreement == r.community.agreement.contract.id &&
        some a.question.operationAt == r.amendment.begins.time)]
  | _ => .bottom

def Review.forbiddenAfterReservation (r : Review) (lifting : RevokingAgreement) : Guard := .all [
  r.forbidden,.deny (lifting.sameArrangedClause r.arrangement)]

def Review.combinedRule (r : Review) (lifting : RevokingAgreement) : Branch String :=
  emit "massgeblicher-widerspruch-nach-pruefung-der-erhaltenen-aufhebungsbefugnis"
    (r.arrangement.instrument.identifier ++ " / " ++ r.arrangement.instrument.provision)
    "Für den geprüften Regelungsumfang bleibt nach Prüfung der ehevertraglichen Aufhebungsbefugnis ein gesetzlicher Widerspruch bestehen."
    ([mandatorySource,preservationSource] ++ r.disagreement.sources) (r.forbiddenAfterReservation lifting)
    (some r.arrangement.question.operationAt)

end GermanLegalLean.BGB.ContinuedCommunityMandatoryRules
