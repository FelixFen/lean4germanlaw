import GermanLegalLean.Statutes.BGB.PaidBusinessManagement
import GermanLegalLean.Statutes.BGB.Objects

namespace GermanLegalLean.BGB.CustodyAgreements

open PerformanceBreach (Occurrence)
open PaidBusinessManagement (fact gap chronology)
open Obligations (Datum)

abbrev dutySource := "bgb.688.0.1.contractual-duty-to-keep-entrusted-movable"
abbrev feeSource := "bgb.689.0.1.fee-deemed-implied-when-custody-expected-only-for-pay"
abbrev ownCareSource := "bgb.690.0.1.free-custodian-answers-for-usual-care-in-own-affairs"
abbrev thirdDefaultSource := "bgb.691.0.1.no-deposit-with-third-party-in-residual-doubt"
abbrev delegatedFaultSource := "bgb.691.0.2.permitted-third-party-placement-limits-own-fault-to-placement"
abbrev servantSource := "bgb.691.0.3.assistant-fault-attributed-under-section-278"

structure Ref where
  contract : String
  depositor : String
  keeper : String
  object : String
  deriving BEq, Repr

def Ref.identified (r : Ref) : Guard := .check "Verwahrungsgegenstand, Vertrag und beide Vertragspartner sind eindeutig bezeichnet"
  (!r.contract.isEmpty && !r.depositor.isEmpty && !r.keeper.isEmpty && !r.object.isEmpty && r.depositor != r.keeper)

structure Point where
  ref : Ref
  event : Occurrence
  deriving Repr

def sameEvent (a b : Occurrence) : Bool := a.name == b.name && a.atTime == b.atTime

def followsOrCoincides (source label : String) (earlier later : Occurrence) (earlierAtSharedMark : Evidence) : Guard :=
  if earlier.name == later.name && earlier.atTime == later.atTime then .top
  else PaidBusinessManagement.ordered source label earlier later earlierAtSharedMark

def Point.bound (p : Point) (r : Ref) (asOf : Tick) (source label : String) : Guard := .all [
  .check "Beleg gehört zur konkret bezeichneten Verwahrung und ihrem Gegenstand" (p.ref == r && !p.event.name.isEmpty),
  p.event.observed asOf label [source]]

inductive CustodyQuestion where
  | safekeeping | impliedFee | gratuitousCare | defaultThirdCustody | allowedThirdCustody | assistance
  | changeMethod | changeProcedure | expenses | dangerousCondition
  | demandReturn | returnLimitation | demandRetaking | retakingLimitation | returnPlace
  | feeAfterEnd | periodicFee | earlyEndFee
  | fungibility | ownershipTransferLoan | appropriationLoan | loanReturnTime | loanReturnPlace
  deriving BEq, Repr

inductive OtherAnimalRule where
  | noDifferentRule (ruleAssessmentComplete : Evidence)
  | differentRule (citation : String) (applicableToThisIssueAndTime : Evidence)
  | unknown | disputed
  deriving Repr

def OtherAnimalRule.permitsCorrespondingApplication (a : OtherAnimalRule) (source : String) : Guard :=
  let sources := [Objects.analogousSource,source]
  match a with
  | .noDifferentRule checked =>
    if checked == .yes then
      .fact "Für diese Rechtsfrage und den bezeichneten Zeitraum ist keine entgegenstehende Bestimmung einschlägig" checked sources
    else if checked == .disputed then
      .fact "Eine entgegenstehende Bestimmung ist für diese Rechtsfrage streitig" checked sources
    else .fact "Die Prüfung einer für diese Rechtsfrage entgegenstehenden Bestimmung steht aus" .unknown sources
  | .differentRule citation applicable =>
    if citation.isEmpty then .fact "Die angeblich entgegenstehende Bestimmung muss bezeichnet sein" .unknown sources
    else if applicable == .yes then
      .deny (.fact s!"Die andere Bestimmung ({citation}) regelt diese konkrete Frage im geprüften Zeitraum" applicable sources)
    else if applicable == .disputed then
      .fact s!"Die Anwendbarkeit der anderen Bestimmung ({citation}) ist für diese Rechtsfrage streitig" applicable sources
    else .fact "Die Prüfung möglicher anderer Bestimmungen ist mit dieser Einzelbeurteilung noch nicht abgeschlossen" .unknown sources
  | .unknown => .fact "Einschlägige andere Bestimmungen für genau diese Rechtsfrage" .unknown sources
  | .disputed => .fact "Eine andere Bestimmung für genau diese Rechtsfrage ist streitig" .disputed sources

structure AnimalRuleReview where
  ref : Ref
  question : CustodyQuestion
  fromTime : Tick
  throughTime : Tick
  otherRule : OtherAnimalRule := .unknown
  deriving Repr

structure AnimalSubject where
  identifiedAsAnimal : Evidence := .unknown
  belongsToMovableScopeOfCustody : Evidence := .unknown
  reviewedRules : List AnimalRuleReview := []
  deriving Repr

def AnimalSubject.custodySubject (a : AnimalSubject) : Guard := .all [
  .fact "Der konkret bezeichnete Gegenstand ist rechtlich als lebendes Tier festgestellt" a.identifiedAsAnimal [Objects.animalSource],
  .fact "Das Tier fällt in den bei entsprechender Anwendung des § 688 erfassten beweglichen Gegenstandsbereich"
    a.belongsToMovableScopeOfCustody [Objects.analogousSource,dutySource]]

def AnimalSubject.correspondingRule (a : AnimalSubject) (r : Ref) (q : CustodyQuestion) (atTime : Tick)
    (source : String) : Guard :=
  let matching := a.reviewedRules.filter (fun p => p.ref == r && p.question == q && p.fromTime ≤ atTime && atTime ≤ p.throughTime)
  let applicability := match matching with
    | [] => .fact "Geprüfte Anwendung der bezeichneten Sachvorschrift gerade auf diese Tierverwahrung zu diesem Zeitpunkt fehlt"
        .unknown [Objects.analogousSource,source]
    | reviews =>
      let decisions := reviews.map (fun review => review.otherRule.permitsCorrespondingApplication source)
      let support := Guard.any decisions
      let rejection := Guard.any (decisions.map Guard.deny)
      if (support.established && rejection.established) ||
          (support.premises.any fun premise => premise.evidence == .disputed) then
        .fact "Für dieselbe Verwahrung, Rechtsfrage und denselben Zeitpunkt ist die Anwendbarkeit unterschiedlich beurteilt"
          .disputed [Objects.analogousSource,source]
      else if rejection.established then .deny rejection
      else support
  .all [a.custodySubject,applicability]

inductive ObjectKind where
  | ordinaryMovable (established : Evidence)
  | fungibleGoods (established : Evidence)
  | cash (currency : String) (isMoney : Evidence)
  | securities (physicalMovableInstrument : Evidence)
  | animal (subject : AnimalSubject)
  | immovable | unknown | disputed
  deriving Repr

def ObjectKind.movable (k : ObjectKind) : Guard :=
  match k with
  | .ordinaryMovable known | .fungibleGoods known => fact dutySource "Der rechtsgeschäftlich bezeichnete Gegenstand ist eine bewegliche Sache" known
  | .cash denomination known => .all [.check "Währung des körperlichen Geldes ist bestimmt" !denomination.isEmpty,
    fact dutySource "Das vereinbarte körperliche Geld ist sachlich als beweglicher Gegenstand erfasst" known]
  | .securities known => fact dutySource "Das bezeichnete Wertpapier besteht in einer konkret beweglichen Urkunde" known
  | .animal a =>
    if a.identifiedAsAnimal == .yes then
      .deny (.fact "Das konkret als Tier eingeordnete Verwahrungsobjekt ist nach § 90a Satz 1 keine Sache"
        a.identifiedAsAnimal [Objects.animalSource])
    else .fact "Tier- oder Sachqualität des Verwahrungsobjekts bleibt zu bestimmen"
      (if a.identifiedAsAnimal == .disputed then .disputed else .unknown) [Objects.animalSource]
  | .immovable => .check "Der bezeichnete Gegenstand ist eine bewegliche Sache" false
  | .unknown => gap dutySource "Sachenrechtliche Einordnung des konkreten Verwahrungsgegenstands"
  | .disputed => fact dutySource "Beweglichkeit des konkreten Verwahrungsgegenstands ist streitig" .disputed

structure Contract where
  ref : Ref
  concluded : Occurrence
  asOf : Tick
  objectKind : ObjectKind
  effectiveAgreementForSafekeeping : Evidence := .unknown
  pinnedLawApplies : Evidence := .unknown
  deriving Repr

def Contract.correspondingRule (c : Contract) (q : CustodyQuestion) (atTime : Tick) (source : String) : Guard :=
  match c.objectKind with
  | .animal a => a.correspondingRule c.ref q atTime source
  | _ => .top

def Contract.formed (c : Contract) (source : String) : Guard := .all [
  c.ref.identified,
  ({ref := c.ref,event := c.concluded} : Point).bound c.ref c.asOf source "Der bezeichnete Verwahrungsvertrag ist geschlossen",
  (match c.objectKind with
  | .animal a => a.custodySubject
  | _ => c.objectKind.movable),
  fact source "Genau die bezeichnete Aufbewahrung wurde rechtlich wirksam vereinbart" c.effectiveAgreementForSafekeeping,
  fact source "Der gepinnte zivilrechtliche Normenstand ist für dieses Verwahrungsverhältnis einschlägig" c.pinnedLawApplies]

structure Deposit where
  ref : Ref
  handover : Occurrence
  handedBy : String
  receivedBy : String
  handoverLegallyForThisContract : Evidence := .unknown
  originallyPrecedingPossessionWasSettledIntoThisCustody : Evidence := .unknown
  chronologyAtSharedMark : Evidence := .unknown
  legallyHandedForIdentifiedDepositor : Evidence := .unknown
  legallyAcceptedForIdentifiedKeeper : Evidence := .unknown
  deriving Repr

def Deposit.safekeepingOwed (d : Deposit) (c : Contract) : Guard := .all [
  c.formed dutySource,
  c.correspondingRule .safekeeping (max c.concluded.atTime d.handover.atTime) dutySource,
  .check "Akte bezeichnet den identischen Verwahrungsgegenstand und die tatsächlich an der Übergabe beteiligten Personen"
    (d.ref == c.ref && !d.handedBy.isEmpty && !d.receivedBy.isEmpty),
  (if d.handedBy == c.ref.depositor then .top
   else fact dutySource "Die tatsächlich übergebende Person handelte rechtlich wirksam für genau diesen Hinterleger"
    d.legallyHandedForIdentifiedDepositor),
  (if d.receivedBy == c.ref.keeper then .top
   else fact dutySource "Die tatsächlich empfangende Person nahm die Sache rechtlich wirksam für diesen Verwahrer entgegen"
    d.legallyAcceptedForIdentifiedKeeper),
  ({ref := d.ref,event := d.handover} : Point).bound c.ref c.asOf dutySource "Konkrete Übergabe der Sache ist vollzogen",
  chronology dutySource [c.concluded,d.handover],
  (if d.handover.atTime < c.concluded.atTime then
    fact dutySource "Der frühere Sachbesitz wurde dem später wirksam geschlossenen Verwahrungsvertrag gesondert zugeordnet"
      d.originallyPrecedingPossessionWasSettledIntoThisCustody
  else followsOrCoincides dutySource "Belegte Übergabe fällt in die vereinbarte Verwahrung"
      c.concluded d.handover d.chronologyAtSharedMark),
  fact dutySource "Die tatsächliche Übergabe erfolgte rechtlich für dieses Aufbewahrungsverhältnis" d.handoverLegallyForThisContract]

structure CustodyAt where
  action : Point
  stillSubjectToOrdinaryCustody : Evidence := .unknown
  afterHandoverAtSharedMark : Evidence := .unknown
  afterConclusionAtSharedMark : Evidence := .unknown
  deriving Repr

def CustodyAt.during (a : CustodyAt) (c : Contract) (d : Deposit) (source : String) : Guard := .all [
  d.safekeepingOwed c,
  a.action.bound c.ref c.asOf source "Der konkret zu beurteilende Vorgang während der Aufbewahrung ist nachgewiesen",
  chronology source [c.concluded,d.handover,a.action.event],
  followsOrCoincides source "Das konkret beurteilte Handeln betrifft einen bereits geschlossenen Aufbewahrungsvertrag"
    c.concluded a.action.event a.afterConclusionAtSharedMark,
  followsOrCoincides source "Das konkret beurteilte Handeln betrifft die bereits tatsächlich übergebene Sache"
    d.handover a.action.event a.afterHandoverAtSharedMark,
  fact source "Für genau diesen Vorgang besteht die gewöhnliche Aufbewahrungspflicht fort" a.stillSubjectToOrdinaryCustody]

structure FeeReview where
  ref : Ref
  attachedToConclusion : Occurrence
  noExpressFeeOrFreeTerms : Evidence := .unknown
  couldBeExpectedOnlyForFeeInThoseCircumstances : Evidence := .unknown
  deriving Repr

def FeeReview.implied (f : FeeReview) (c : Contract) : Guard := .all [
  c.formed feeSource,
  c.correspondingRule .impliedFee c.concluded.atTime feeSource,
  if f.ref != c.ref || !sameEvent f.attachedToConclusion c.concluded then
    gap feeSource "Vergütungserwartung muss die konkret zustande gekommene Aufbewahrungsvereinbarung betreffen"
  else if f.attachedToConclusion.established == .no && c.concluded.established == .yes then
    fact feeSource "Die Vergütungsakte verneint ausdrücklich den für denselben Vertrag positiv bestimmten Abschlussvorgang" .disputed
  else .all [fact feeSource "Für diese Verwahrung ist keine vorrangige ausdrückliche Vereinbarung über Vergütung oder Unentgeltlichkeit festgestellt"
      f.noExpressFeeOrFreeTerms,
    fact feeSource "Unter den tatsächlich vorliegenden Umständen ist die konkret vereinbarte Aufbewahrung nur für eine Vergütung zu erwarten"
      f.couldBeExpectedOnlyForFeeInThoseCircumstances]]

structure CareReview where
  conduct : CustodyAt
  usedOwnUsualCareForComparableAffair : Evidence := .unknown
  custodyUndertakenWithoutCharge : Evidence := .unknown
  grossNegligenceInThisConduct : Evidence := .unknown
  intentionalMisconduct : Evidence := .unknown
  deriving Repr

def CareReview.ownStandard (r : CareReview) (c : Contract) (d : Deposit) : Guard := .all [
  r.conduct.during c d ownCareSource,
  c.correspondingRule .gratuitousCare r.conduct.action.event.atTime ownCareSource,
  fact ownCareSource "Der Verwahrer übernahm genau diese Aufbewahrung unentgeltlich" r.custodyUndertakenWithoutCharge]

def CareReview.answersForFault (r : CareReview) (c : Contract) (d : Deposit) : Guard := .all [
  r.ownStandard c d,.any [
    .deny (fact ownCareSource "Verwahrer wandte die in seinen eigenen vergleichbaren Angelegenheiten übliche Sorgfalt an"
      r.usedOwnUsualCareForComparableAffair),
    fact PerformanceStandards.ordinaryCareSource "§ 277 lässt die Verantwortlichkeit für grobe Fahrlässigkeit trotz eigenüblicher Sorgfalt bestehen"
      r.grossNegligenceInThisConduct,
    fact PerformanceStandards.faultSource "Vorsätzliche Verletzung der Aufbewahrungspflicht ist konkret festgestellt" r.intentionalMisconduct]]

inductive ThirdRole where | independentCustodian | assisting | unknown | disputed
  deriving BEq, Repr

structure PlacementPermission where
  ref : Ref
  intendedCustodian : String
  grant : Occurrence
  legallyAllowsThisPlacement : Evidence := .unknown
  precedesPlacementAtSharedMark : Evidence := .unknown
  deriving Repr

inductive PermissionReview where
  | legallyGranted (permission : PlacementPermission)
  | residualDoubt (remainsAfterReviewOfThisRelationship : Evidence)
  | explicitlyExcluded (legallyEstablished : Evidence)
  | unknown | disputed
  deriving Repr

structure ThirdPerson where
  custody : CustodyAt
  delegate : String
  role : ThirdRole
  actuallyActedInThatRoleForThisCustody : Evidence := .unknown
  keeperFaultInChoosingOrPlacing : Evidence := .unknown
  assistantFaultInThisPerformance : Evidence := .unknown
  deriving Repr

def ThirdPerson.boundAs (q : ThirdPerson) (c : Contract) (d : Deposit) (expected : ThirdRole) (source : String) : Guard := .all [
  q.custody.during c d source,
  .check "Handelnde dritte Person ist von beiden Parteien dieses konkreten Aufbewahrungsverhältnisses unterschieden"
    (!q.delegate.isEmpty && q.delegate != c.ref.depositor && q.delegate != c.ref.keeper),
  fact source "Dritte Person übernimmt die Sache selbständig oder hilft bei der Aufbewahrung in der genau geprüften Rolle" (match q.role with
    | .independentCustodian | .assisting => if q.role == expected then .yes else .no
    | .unknown => .unknown | .disputed => .disputed)]

def ThirdPerson.placedWithPermission (q : ThirdPerson) (c : Contract) (d : Deposit) (p : PermissionReview) : Guard := .all [
  q.boundAs c d .independentCustodian delegatedFaultSource,
  c.correspondingRule .allowedThirdCustody q.custody.action.event.atTime delegatedFaultSource,
  fact delegatedFaultSource "Die selbständige Drittverwahrung der konkret hinterlegten Sache erfolgte tatsächlich"
    q.actuallyActedInThatRoleForThisCustody,
  match p with
  | .legallyGranted grant =>
    if grant.ref != c.ref || grant.intendedCustodian != q.delegate then
      gap delegatedFaultSource "Gestattung betrifft nicht die konkret nachgewiesene Drittperson und Lagerung"
    else .all [
      ({ref := grant.ref,event := grant.grant} : Point).bound c.ref c.asOf delegatedFaultSource "Konkrete Gestattung der selbständigen Drittverwahrung ist tatsächlich belegt",
      chronology delegatedFaultSource [c.concluded,d.handover,grant.grant,q.custody.action.event],
      followsOrCoincides delegatedFaultSource "Die Gestattung wirkte für genau diese Drittverwahrung bereits bei Übergabe"
        grant.grant q.custody.action.event grant.precedesPlacementAtSharedMark,
      fact delegatedFaultSource "Tatsächlich wirksame Gestattung umfasst die konkret vorgenommene Hinterlegung bei diesem Dritten" grant.legallyAllowsThisPlacement]
  | .residualDoubt known | .explicitlyExcluded known =>
    if known == .yes then .deny (fact thirdDefaultSource "Rechtlich erheblicher Zweifel oder ausdrücklicher Ausschluss dieser Drittverwahrung ist belegt" known)
    else if known == .disputed then fact thirdDefaultSource "Ausschluss dieser Drittverwahrung ist streitig" known
    else gap thirdDefaultSource "Fehlen einer eindeutig nachgewiesenen Gestattung dieser Drittverwahrung"
  | .unknown => gap thirdDefaultSource "Gestattung der Hinterlegung bei genau dieser Drittperson ist ungeklärt"
  | .disputed => fact thirdDefaultSource "Erlaubnis dieser Drittverwahrung ist streitig" .disputed]

def ThirdPerson.defaultBars (q : ThirdPerson) (c : Contract) (d : Deposit) (p : PermissionReview) : Guard := .all [
  q.boundAs c d .independentCustodian thirdDefaultSource,
  c.correspondingRule .defaultThirdCustody q.custody.action.event.atTime thirdDefaultSource,
  match p with
  | .residualDoubt checked => fact thirdDefaultSource "Nach Prüfung verbleibt der rechtlich maßgebliche Zweifel an der Erlaubnis einer selbständigen Drittverwahrung" checked
  | .explicitlyExcluded verified =>
    if verified == .no then gap thirdDefaultSource "Fehlen eines ausdrücklichen Verbots klärt Gestattung und Zweifelsregel nicht"
    else fact thirdDefaultSource "Diese Drittverwahrung ist bereits ausdrücklich ausgeschlossen" verified
  | .legallyGranted _ =>
    let permission := q.placedWithPermission c d p
    if permission.established then .deny permission
    else gap thirdDefaultSource "Aus der fehlenden Anwendbarkeit einer konkret behaupteten Gestattung folgt kein vollständig geprüfter gesetzlicher Zweifelsfall"
  | .unknown => gap thirdDefaultSource "Vertragsinhalt und Beurteilung eines verbliebenen Zweifels über die Befugnis"
  | .disputed => fact thirdDefaultSource "Gestattung oder Ausschluss dieser Drittverwahrung ist streitig" .disputed]

def ThirdPerson.keeperOnlyAnswersForPlacement (q : ThirdPerson) (c : Contract) (d : Deposit) (p : PermissionReview) : Guard :=
  q.placedWithPermission c d p

def ThirdPerson.ownPlacementFault (q : ThirdPerson) (c : Contract) (d : Deposit) (p : PermissionReview) : Guard := .all [
  q.keeperOnlyAnswersForPlacement c d p,
  fact delegatedFaultSource "Gerade bei Auswahl, Einweisung oder konkreter Übergabe an den Dritten trifft den Verwahrer ein eigener Verschuldensvorwurf"
    q.keeperFaultInChoosingOrPlacing]

def ThirdPerson.assistantFaultAttributed (q : ThirdPerson) (c : Contract) (d : Deposit) : Guard :=
  let f : PerformanceStandards.ResponsibilityFacts := {
    debtor := c.ref.keeper
    obligationEstablished := .yes
    otherConduct := some ⟨q.delegate,.usedForPerformance,q.actuallyActedInThatRoleForThisCustody,q.assistantFaultInThisPerformance⟩}
  let rule := (PerformanceStandards.responsibilityRules f).find? (fun branch => branch.id == "attribution-of-fault-of-others")
  .all [q.boundAs c d .assisting servantSource,
    c.correspondingRule .assistance q.custody.action.event.atTime servantSource,
    (rule.map (·.guard)).getD (gap servantSource "Einschlägige Zurechnung genau für diese Hilfsperson nach § 278")]

end GermanLegalLean.BGB.CustodyAgreements
