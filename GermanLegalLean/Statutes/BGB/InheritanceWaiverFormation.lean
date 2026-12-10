import GermanLegalLean.Statutes.BGB.CompulsoryShareBasics
import GermanLegalLean.Statutes.BGB.CompulsoryShareDeprivation
import GermanLegalLean.Statutes.BGB.InheritanceContractFormation
import GermanLegalLean.Statutes.BGB.AdultCarePropertyAndEstateApprovals
import GermanLegalLean.Statutes.BGB.AdultCareApprovalProcedure
import GermanLegalLean.Statutes.BGB.Form

namespace GermanLegalLean.BGB.InheritanceWaiverFormation

open CompulsoryShareBasics (fact gap emit)
open CompulsoryShareDeprivation (strictlyBefore)
open PerformanceBreach (Occurrence)
open InheritanceContractFormation (CapacityAt)
open AdultCarePropertyAndEstateApprovals (SuccessionReview)
open AdultCareAppointment (CaseEvent)
open AdultCareDepositBlocking (verifiedAt verifiedEvent)
open AdultCareApprovalProcedure (communicateId demandId personallyId)

abbrev contractSource := "bgb.2346.1.1.relative-or-spouse-may-contractually-waive-statutory-succession"
abbrev successionSource := "bgb.2346.1.2.waiving-heir-is-treated-as-predeceased-for-statutory-succession"
abbrev shareSource := "bgb.2346.1.2.full-waiver-includes-the-compulsory-share-right"
abbrev onlyShareSource := "bgb.2346.2.1.waiver-may-be-limited-to-the-compulsory-share"
abbrev personalSource := "bgb.2347.1.testator-concludes-the-waiver-personally"
abbrev limitedSource := "bgb.2347.1.limited-testator-needs-no-consent-of-the-legal-representative"
abbrev representedSource := "bgb.2347.2.incapable-testator-may-be-represented-by-the-legal-representative"
abbrev formSource := "bgb.2348.1.inheritance-waiver-contract-requires-notarial-recording"
abbrev courtFormSource := "bgb.127a.1.judicial-settlement-record"
abbrev sequentialFormSource := "bgb.128.1.sequential-notarial-records"
abbrev cancellationSource := "bgb.2351.1.notarial-and-specified-personal-requirements-for-cancellation"
abbrev timeSource := AdultCareApprovalProcedure.ensuingId
abbrev approvalSource := AdultCarePropertyAndEstateApprovals.waiverContractId
abbrev grantApproval := AdultCarePropertyAndEstateApprovals.grantWaiverId

structure Case where
  id : String
  estate : String
  testator : String
  asOf : Tick
  applicableText : Evidence := .unknown
  knownOpening : Option Occurrence := none
  deriving Repr

def Case.bound (c : Case) (source : String) : Guard := .all [
  .check "Das konkrete künftige oder bereits eröffnete Erbschaftsverhältnis ist genau bezeichnet"
    (!c.id.isEmpty && !c.estate.isEmpty && !c.testator.isEmpty),
  fact source "Die ausgewertete BGB-Fassung gilt für das konkret geprüfte Rechtsverhältnis" c.applicableText]

inductive Interest where
  | statutoryInheritance | compulsoryShare
  | heirByWill (instrument clause : String) | legateeByWill (instrument clause : String)
  | benefitForThirdPartyOfInheritanceContract (instrument clause : String)
  | unknown | disputed
  deriving BEq, Repr

def Interest.label : Interest → String
  | .statutoryInheritance => "gesetzliches Erbrecht"
  | .compulsoryShare => "Pflichtteilsrecht"
  | .heirByWill w c => "testamentarische Erbeinsetzung " ++ w ++ " · " ++ c
  | .legateeByWill w c => "testamentarisches Vermächtnis " ++ w ++ " · " ++ c
  | .benefitForThirdPartyOfInheritanceContract w c => "erbvertragliche Zuwendung an einen Dritten " ++ w ++ " · " ++ c
  | _ => "noch zu bestimmender Gegenstand"

inductive TransactionKind where
  | conclude | cancel
  deriving BEq, Repr

structure Key where
  caseId : String
  estate : String
  testator : String
  counterparty : String
  contractId : String
  interest : Interest
  kind : TransactionKind
  act : String
  conclusion : Tick
  deriving BEq, Repr

inductive FamilyRelation where
  | descendant (degree : Nat) (legallyRelated : Evidence)
  | ancestor (degree : Nat) (legallyRelated : Evidence)
  | collateral (degree : Nat) (legallyRelated : Evidence)
  | spouse (marriage : String) (legallyMarriedThen : Evidence)
  | lifePartner (partnership : String) (legallyEquivalentUnderLPartG : Evidence)
  | outside | unknown | disputed
  deriving Repr

def FamilyRelation.eligible (r : FamilyRelation) : Guard := match r with
  | .descendant degree e | .ancestor degree e => .all [
      .check "Der rechtlich bezeichnete Verwandtschaftsgrad in gerader Linie ist positiv" (0 < degree),
      fact contractSource "Die konkrete rechtliche Verwandtschaft zum Erblasser ist festgestellt" e]
  | .collateral degree e => .all [
      .check "Der rechtlich bezeichnete Grad der Seitenverwandtschaft ist mindestens zwei" (2 ≤ degree),
      fact contractSource "Die konkrete Seitenverwandtschaft zum Erblasser ist festgestellt" e]
  | .spouse n e => .all [.check "Die konkrete Ehe mit dem Erblasser ist bezeichnet" !n.isEmpty,
      fact contractSource "Die bezeichnete Ehe besteht bei diesem Vertragsabschluss" e]
  | .lifePartner n e => .all [.check "Die nach LPartG zu berücksichtigende Lebenspartnerschaft ist bezeichnet" !n.isEmpty,
      fact contractSource "Der konkrete Vertrag wird bei bestehender einschlägiger Lebenspartnerschaft nach § 10 Abs. 7 LPartG entsprechend beurteilt" e]
  | .outside => .bottom
  | .unknown => gap contractSource "Rechtlich erhebliche Verwandtschaft, Ehe oder Lebenspartnerschaft ist festgestellt"
  | .disputed => fact contractSource "Die konkrete gesetzlich erhebliche Familienbeziehung ist streitig" .disputed

def FamilyRelation.extendsToDescendants : FamilyRelation → Guard
  | .descendant .. | .collateral .. => .top
  | .ancestor .. | .spouse .. | .lifePartner .. | .outside => .bottom
  | .unknown => gap contractSource "Abkömmlingsstellung oder Seitenverwandtschaft des Verzichtenden ist ermittelt"
  | .disputed => fact contractSource "Stellung des konkret Verzichtenden ist in diesem Fall streitig" .disputed

structure Relationship where
  contract : Key
  relation : FamilyRelation
  deriving Repr

def Relationship.eligible (r : Relationship) (k : Key) : Guard := .all [
  .check "Beurteilte Familienbeziehung gehört genau den Parteien und dem Zeitpunkt dieses Vertrags" (r.contract == k),
  r.relation.eligible]

inductive GeneralConsent where
  | solelyLegalBenefit (thisPartyOnlyGainsLegalAdvantage : Evidence)
  | priorConsent (representative : String) (event : Occurrence) (legallyAssentingToThisDeclaration : Evidence)
  | subsequentApproval (representative : String) (event : Occurrence) (legallyApprovingThisAgreement : Evidence)
  | absentAfterReview | unknown | disputed
  deriving Repr

structure ConsentFor where
  agreement : Key
  party : String
  verdict : GeneralConsent
  deriving Repr

def ConsentFor.valid (s : ConsentFor) (k : Key) (party : String) (declared : Occurrence) (asOf : Tick) (source : String) : Guard := .all [
  .check "Zustimmungsprüfung ist genau der Vertragspartei, der Erklärung und dem beurteilten Zeitpunkt zugeordnet"
    (s.agreement == k && s.party == party),
  match s.verdict with
  | .solelyLegalBenefit e => fact source "Die konkrete Willenserklärung ist für die Partei lediglich rechtlich vorteilhaft" e
  | .priorConsent person e legal => .all [
      .check "Die Einwilligung dieser Person und der zugehörige Vorgang sind bestimmt"
        (!person.isEmpty && person != party && !e.name.isEmpty),
      e.observed asOf "Einwilligung für genau diese Vertragserklärung" [source],
      (if e.name == k.act && e.established == .yes && e.atTime != k.conclusion then
        fact source "Einwilligung und Vertragsschluss tragen dieselbe Ereigniskennung mit verschiedenen Zeiten" .disputed
       else .top),
      strictlyBefore e declared source "Wirksame Einwilligung liegt vor Abgabe der konkreten Erklärung vor",
      fact source "Der berechtigte gesetzliche Vertreter hat für genau dieses Rechtsgeschäft wirksam eingewilligt" legal]
  | .subsequentApproval person e legal => .all [
      .check "Die Genehmigung und der konkret berechtigte Genehmigende sind angegeben" (!person.isEmpty && !e.name.isEmpty),
      e.observed asOf "Genehmigung des konkret bezeichneten Vertrags" [source],
      (if e.name == k.act && e.established == .yes then
        fact source "Vertragsschluss und spätere Genehmigung benutzen dieselbe Ereigniskennung" .disputed
       else if e.atTime == k.conclusion then gap source "Vertragsschluss und späterer Genehmigungsvorgang sind bei gleichem Zeitzeichen geordnet"
       else .check "Die wirksame Genehmigung folgt auf diesen Vertragsschluss" (k.conclusion < e.atTime)),
      fact source "Die gesetzlich zur Genehmigung berechtigte Person hat gerade den bezeichneten Vertrag wirksam genehmigt" legal]
  | .absentAfterReview => .bottom
  | .unknown => gap source "Rechtlicher Vorteil, Einwilligung oder Genehmigung ist für diese konkrete Vertragspartei geklärt"
  | .disputed => fact source "Die für diese Partei maßgebliche Zustimmungslage ist streitig" .disputed]

abbrev AdultContractHistory := AdultCareApprovalProcedure.ContractHistory

inductive CaretakingApproval where
  | previous (history : AdultContractHistory)
  | subsequent (history : AdultContractHistory)
  | unknown | disputed
  deriving Repr

private def afterContract (k : Key) (event : CaseEvent) (src label : String) : Guard :=
  if k.act == event.eventId && (verifiedAt event).isSome then
    fact src "Vertragsschluss und rechtlich nachgelagerter Vorgang tragen dieselbe Ereigniskennung" .disputed
  else AdultCareApprovalProcedure.before src label (some k.conclusion) (verifiedAt event)

private def priorForContract (h : AdultContractHistory) (k : Key) : Guard :=
  let d := h.deal
  if d.actAt == k.conclusion then h.toProcedureHistory.priorApproval
  else h.court.check timeSource "Eine wirksame gerichtliche Zustimmung liegt vor dem vollzogenen Vertragsschluss vor" fun decision =>
    let issued := (verifiedEvent decision.issued).forSubject d.context d.matterAtAct.office.order.court decision.order timeSource
      "Erlass des genau bezeichneten Beschlusses ist festgestellt" d.assessedAt
    if decision.reference != d.reference then gap timeSource "Die vorherige Genehmigung betrifft genau diesen Vertrag"
    else if issued.established && (verifiedAt decision.issued).any (k.conclusion < ·) then .bottom
    else .all [decision.declaredDirection d .approves,decision.effective d timeSource,
      AdultCareApprovalProcedure.before timeSource "Wirksame gerichtliche Zustimmung liegt vor dem konkreten Vertragsschluss"
        decision.effectiveAt (some k.conclusion)]

private def admissibleAfterContract (h : AdultContractHistory) (k : Key) (whenAt : Option Tick) : Guard :=
  let request := h.demand.check demandId "Eine wirksame Aufforderung ist nach diesem Vertragsschluss zugegangen" fun q =>
    .all [q.receivedFor h.deal,
      afterContract k q.received demandId "Aufforderung zur Mitteilung der Genehmigung ist nach dem vollzogenen Vertragsschluss zugegangen"]
  .any [.deny request,
    h.demand.data?.elim .bottom (fun q => .all [request,q.timely h.deal whenAt])]

private def laterForContract (h : AdultContractHistory) (k : Key) : Guard :=
  let decision (direction : AdultCareApprovalProcedure.DecisionDirection) := .all [h.decisionReceived direction,
    h.delivery.data?.elim (gap communicateId "Zeitpunkt der Mitteilung ist belegt") (fun n =>
      afterContract k n.delivered communicateId "Wirksame Beschlussmitteilung folgt auf den konkreten Vertragsschluss")]
  let delivered := h.delivery.data?.bind (verifiedAt ·.delivered)
  let court := Guard.all [decision .approves,admissibleAfterContract h k delivered]
  let personalAt := h.personal.data?.bind (verifiedAt ·.given)
  let own := h.personal.check personallyId "Eine eigene wirksame Genehmigung nach Ende der Betreuung ist festgestellt" fun p => .all [
    afterContract k p.given personallyId "Die eigene Genehmigung wird nach dem konkreten Vertragsschluss erteilt",
    h.ended.check personallyId "Das auf diesen Vertrag bezogene Ende der Betreuung ist bestätigt" (fun e => p.effect e h.deal)]
  let otherEffect := Guard.any [decision .refuses,court]
  let personal := Guard.all [own,admissibleAfterContract h k personalAt,
    .any [.deny otherEffect,.all [otherEffect,AdultCareApprovalProcedure.before personallyId
      "Eigene Genehmigung liegt zeitlich vor wirksam mitgeteilter gerichtlicher Entscheidung" personalAt delivered]]]
  .all [.deny (priorForContract h k),.any [court,personal]]

def CaretakingApproval.forContract (a : CaretakingApproval) (k : Key) (scope : SuccessionReview) (declared : Occurrence)
    (principal counterparty source : String) (asOf : Tick) : Guard :=
  let exact (h : AdultContractHistory) : Guard := .all [
    .check "Betreuungsverfahren, Mitteilung und Vertragsabschluss sind dem gleichen Rechtsgeschäft auf dieser Seite zugeordnet"
      (h.deal.reference.transaction == k.contractId && h.deal.reference.declaration == declared.name &&
        h.deal.context.person == principal && h.deal.reference.recipient == counterparty && h.deal.form == .contract &&
        h.deal.actAt == declared.atTime && h.deal.assessedAt == asOf && h.deal.transaction.id == scope.transaction.id &&
        h.deal.matterAtAct.context == scope.matter.context && h.deal.matterAtAct.question == scope.matter.question &&
        h.deal.matterAtAct.office.order.reference == scope.matter.office.order.reference),
    h.deal.occurred source,
    match h.requirement with
    | .assessed ref .inheritance e => .all [
        .check "Gerichtliche Prüfung der Rechtsgrundlage betrifft genau denselben Antragsgegenstand" (ref == h.deal.reference),
        fact source "Das Genehmigungserfordernis für genau den bezeichneten Vertrag nach § 1851 ist festgestellt" e]
    | .disputed => fact source "Der auf dieses Rechtsgeschäft bezogene Begutachtungsgrund ist streitig" .disputed
    | _ => gap source "Das Erfordernis der Genehmigung nach § 1851 BGB ist für dieses Rechtsgeschäft zugeordnet"]
  match a with
  | .previous h => .all [exact h,priorForContract h k]
  | .subsequent h => .all [exact h,laterForContract h k]
  | .unknown => gap source "Vorherige Genehmigung oder die für den konkreten Vertrag wirksam mitgeteilte spätere Genehmigung ist geprüft"
  | .disputed => fact source "Rechtliche Wirksamkeit des für diesen Vertrag erforderlichen Genehmigungsbeschlusses ist streitig" .disputed

inductive Authority where
  | ordinaryAgent (identity : String) (legallyAuthorizedForTheExactAgreement : Evidence)
  | statutoryRepresentative (identity basis : String) (legallyAuthorizedForTheExactAgreement : Evidence)
      (independentApprovalRequirementsMet : Evidence)
  | caretaker (identity : String) (review : SuccessionReview) (approval : CaretakingApproval)
  | unknown | disputed
  deriving Repr

def Authority.who : Authority → String
  | .ordinaryAgent name _ | .statutoryRepresentative name .. | .caretaker name .. => name
  | _ => ""

def Authority.statutory : Authority → Guard
  | .statutoryRepresentative .. | .caretaker .. => .top
  | .ordinaryAgent .. => .bottom
  | .unknown => gap representedSource "Die rechtlich einschlägige Stellung als gesetzlicher Vertreter ist festgestellt"
  | .disputed => fact representedSource "Gesetzliche Vertreterstellung der konkret handelnden Person ist streitig" .disputed

private def CaretakingApproval.kindFits (s : SuccessionReview) (k : Key) : Guard :=
  match k.interest,k.kind,s.action with
  | .statutoryInheritance,.conclude,.heirWaiverContract .statutoryInheritance .make _
  | .compulsoryShare,.conclude,.heirWaiverContract .compulsoryShare .make _
  | .statutoryInheritance,.cancel,.heirWaiverContract .statutoryInheritance .rescind _
  | .compulsoryShare,.cancel,.heirWaiverContract .compulsoryShare .rescind _ => .top
  | .heirByWill ..,.conclude,.testamentaryGrantWaiver ..
  | .legateeByWill ..,.conclude,.testamentaryGrantWaiver ..
  | .benefitForThirdPartyOfInheritanceContract ..,.conclude,.testamentaryGrantWaiver .. => .top
  | _,_,.unknown => gap approvalSource "Konkreter Genehmigungstatbestand innerhalb der Verzichtsverträge ist bestimmt"
  | _,_,.disputed => fact approvalSource "Art des konkret vertretenen Vertrags ist streitig" .disputed
  | _,_,_ => .bottom

def Authority.permitted (a : Authority) (k : Key) (principal other : String) (declared : Occurrence) (asOf : Tick) (source : String) : Guard :=
  let possible := .check "Der konkret handelnde Vertreter ist als eine von der vertretenen Partei verschiedene Person bezeichnet"
    (!a.who.isEmpty && a.who != principal)
  match a with
  | .ordinaryAgent _ e => .all [possible,
      fact source "Die Vollmacht für genau diese Vertragsseite erfasst die konkret gegebene Erklärung" e]
  | .statutoryRepresentative _ basis e approval => .all [possible,
      .check "Grundlage der für diese Person bestehenden gesetzlichen Vertretungsbefugnis ist bezeichnet" !basis.isEmpty,
      fact source "Diese gesetzliche Vertretungsmacht erfasst gerade den beurteilten Vertrag" e,
      fact source "Andere für diese konkrete gesetzliche Vertretung geltende Zustimmungs- und Genehmigungsvoraussetzungen sind erfüllt" approval]
  | .caretaker name s approved => .all [possible,
      .check "Die nach § 1851 überprüfte Amtshandlung betrifft den konkreten Betreuer, Vertretenen und Vertragsausschnitt"
        (s.matter.context.person == principal && s.matter.context.asOf == declared.atTime &&
         s.matter.office.order.holder == name && s.transaction.id == k.contractId),
      CaretakingApproval.kindFits s k,s.approvalRequired,
      approved.forContract k s declared principal other source asOf]
  | .unknown => gap source "Vertretungsmacht steht für die konkret qualifizierte Vertragsseite fest"
  | .disputed => fact source "Vertretungsmacht oder Betreuungsbezug für die konkrete Vertragserklärung ist streitig" .disputed

inductive Appearance where
  | personal (person : String) (legallyActedPersonally : Evidence)
  | represented (a : Authority)
  | unknown | disputed
  deriving Repr

def Appearance.who : Appearance → String
  | .personal person _ => person
  | .represented a => a.who
  | _ => ""

structure Declaration where
  contract : Key
  party : String
  appearance : Appearance
  event : Occurrence
  capacity : CapacityAt
  otherSubstantiveRequirementsSatisfied : Evidence := .unknown
  consent : Option ConsentFor := none
  deriving Repr

def Declaration.bound (d : Declaration) (k : Key) (asOf : Tick) (src : String) : Guard := .all [
  .check "Die konkrete, selbst oder durch eine Person abgegebene Vertragserklärung ist dieser Partei und diesem vollständigen Vertrag zugeordnet"
    (d.contract == k && !d.party.isEmpty && !d.event.name.isEmpty && d.event.atTime ≤ k.conclusion),
  d.event.observed asOf "Abgabe der konkret bezeichneten Vertragserklärung" [src],
  d.capacity.bound d.appearance.who d.event.atTime src,
  .deny (d.capacity.findings.nullDeclaration d.event.atTime),
  fact src "Die genau bezeichnete Vertragserklärung genügt den übrigen in diesem Fall geprüften Voraussetzungen"
    d.otherSubstantiveRequirementsSatisfied]

def Declaration.generalCapacity (d : Declaration) (k : Key) (asOf : Tick) (src : String) : Guard := .any [
  d.capacity.findings.adult d.event.atTime,
  .all [d.capacity.findings.limited d.event.atTime,
    d.consent.elim (gap src "Die bei beschränkter Geschäftsfähigkeit maßgeblichen besonderen Voraussetzungen sind für diese konkrete Erklärung festgestellt")
      (·.valid k d.appearance.who d.event asOf src)]]

structure TestatorSide where
  declaration : Declaration
  principal : CapacityAt
  deriving Repr

def TestatorSide.personal (s : TestatorSide) (k : Key) (asOf : Tick) : Guard := .all [
  .check "Die konkret bezeichnete Vertragsseite ist die des Erblassers" (s.declaration.party == k.testator),
  s.declaration.bound k asOf personalSource,
  match s.declaration.appearance with
  | .personal a e => .all [
      .check "Die im Vertrag erklärte Handlung stammt vom Erblasser persönlich" (a == k.testator),
      fact personalSource "Der Erblasser hat die Vertragserklärung rechtlich selbst abgegeben" e]
  | .represented _ => .bottom
  | .unknown => gap personalSource "Die persönliche Abgabe auf Seiten des Erblassers ist festgestellt"
  | .disputed => fact personalSource "Die persönliche Abgabe auf dieser Vertragsseite ist streitig" .disputed]

def TestatorSide.exemption (s : TestatorSide) (k : Key) (asOf : Tick) : Guard := .all [
  s.personal k asOf,
  .check "Der konkret geprüfte Vertrag ist die Begründung eines Verzichts" (k.kind == .conclude),
  s.principal.bound k.testator s.declaration.event.atTime limitedSource,
  s.principal.findings.limited s.declaration.event.atTime,
  s.declaration.capacity.findings.limited s.declaration.event.atTime]

def TestatorSide.represented (s : TestatorSide) (k : Key) (asOf : Tick) : Guard := .all [
  .check "Die konkret bezeichnete vertretene Vertragsseite ist die des Erblassers" (s.declaration.party == k.testator),
  s.declaration.bound k asOf representedSource,
  s.principal.bound k.testator s.declaration.event.atTime representedSource,
  s.principal.findings.incapable s.declaration.event.atTime,
  s.declaration.generalCapacity k asOf representedSource,
  match s.declaration.appearance with
  | .represented a => .all [a.statutory,a.permitted k k.testator k.counterparty s.declaration.event asOf representedSource]
  | .personal .. => .bottom
  | .unknown => gap representedSource "Tatsächliche Vertretung durch den konkret dazu befugten gesetzlichen Vertreter ist ermittelt"
  | .disputed => fact representedSource "Die konkrete gesetzliche Vertretung ist streitig" .disputed]

def TestatorSide.valid (s : TestatorSide) (k : Key) (asOf : Tick) : Guard :=
  let when := s.declaration.event.atTime
  let contrary (a b : Guard) := (a.established && b.established false) || (a.established false && b.established)
  let personallyValid : Guard := .all [s.personal k asOf,s.principal.bound k.testator when personalSource,
    .deny (s.principal.findings.nullDeclaration when),
    if k.kind == .conclude then .any [s.exemption k asOf,.all [s.principal.findings.adult when,s.declaration.capacity.findings.adult when]]
    else s.declaration.generalCapacity k asOf cancellationSource]
  match s.declaration.appearance with
  | .personal who _ =>
    if who == k.testator && (s.principal.bound who when personalSource).established &&
        (s.declaration.capacity.bound who when personalSource).established &&
        (contrary (s.principal.findings.adult when) (s.declaration.capacity.findings.adult when) ||
         contrary (s.principal.findings.nullDeclaration when) (s.declaration.capacity.findings.nullDeclaration when)) then
      fact personalSource "Zwei Befunde zur Geschäftsfähigkeit bei derselben persönlichen Vertragserklärung widersprechen einander" .disputed
    else personallyValid
  | .represented _ => s.represented k asOf
  | .unknown => gap personalSource "Persönliche Abgabe oder gesetzliche Vertretung der konkret bezeichneten Testatorenseite ist festgestellt"
  | .disputed => fact personalSource "Erklärung durch den Erblasser selbst oder den gesetzlichen Vertreter ist streitig" .disputed

def Declaration.validCounterparty (d : Declaration) (k : Key) (asOf : Tick) : Guard := .all [
  .check "Der nachweislich erklärende Vertragspartner ist der konkrete Verzichtende" (d.party == k.counterparty),
  d.bound k asOf formSource,d.generalCapacity k asOf formSource,
  match d.appearance with
  | .personal a e => .all [.check "Auf dieser Vertragsseite handelt der Vertragspartner selber" (a == k.counterparty),
      fact formSource "Der Verzichtende gibt diese seine Erklärung tatsächlich selbst ab" e]
  | .represented a => a.permitted k k.counterparty k.testator d.event asOf formSource
  | .unknown => gap formSource "Tatsächlich erklärende Person dieser Vertragsseite ist zugeordnet"
  | .disputed => fact formSource "Persönliches Handeln oder Vertretung des Verzichtenden ist streitig" .disputed]

structure Agreement where
  review : Case
  party : String
  document : String
  interest : Interest
  kind : TransactionKind
  concluding : Occurrence
  testator : TestatorSide
  counterparty : Declaration
  bindingAgreementOfThePartiesOnThisInterest : Evidence := .unknown
  concludedWhilstBothPartiesAlive : Evidence := .unknown
  deriving Repr

def Agreement.key (c : Agreement) : Key := ⟨c.review.id,c.review.estate,c.review.testator,c.party,c.document,c.interest,
  c.kind,c.concluding.name,c.concluding.atTime⟩

def Agreement.bound (c : Agreement) : Guard := .all [c.review.bound contractSource,
  .check "Die bilaterale Urkunde und die beiden voneinander verschiedenen Parteien sind bestimmt"
    (!c.party.isEmpty && c.party != c.review.testator && !c.document.isEmpty && !c.concluding.name.isEmpty),
  c.concluding.observed c.review.asOf "Zustandekommen der konkret bezeichneten vertraglichen Abrede" [contractSource],
  (let first := c.testator.declaration.event
   let second := c.counterparty.event
   let aliased (a b : Occurrence) := !a.name.isEmpty && a.name == b.name &&
     a.established == .yes && b.established == .yes && a.atTime != b.atTime
   if aliased first second || aliased first c.concluding || aliased second c.concluding then
     fact contractSource "Vertragserklärung oder Vertragsschluss tragen dieselbe Ereigniskennung mit verschiedenen Zeiten" .disputed
   else .top),
  (match c.review.knownOpening with
   | some opening => if opening.established == .yes then
       strictlyBefore c.concluding opening contractSource "Vertragsschluss liegt vor dem konkret festgestellten Erbfall"
     else if opening.established == .disputed then fact contractSource "Zeitlicher Bezug des Vertrags zum Erbfall ist streitig" .disputed
     else .top
   | none => .top),
  fact contractSource "Die konkret aufeinander bezogenen Erklärungen ergeben die rechtsgeschäftliche Einigung über genau den bezeichneten Gegenstand"
    c.bindingAgreementOfThePartiesOnThisInterest,
  fact contractSource "Bei Vornahme der tatsächlichen Vereinbarung lebten die beiden konkreten Vertragsparteien"
    c.concludedWhilstBothPartiesAlive]

structure NotarialContract where
  agreement : Key
  notary : String
  records : String
  recordedFirstDeclaration : String
  recordedSecondDeclaration : String
  notarialProcessActuallyRecordedBothDeclarations : Evidence := .unknown
  legallyAppointedForThisRecording : Evidence := .unknown
  requiredPersonsStatementsAndDocumentationPresent : Evidence := .unknown
  readingApprovalAndBothRequiredSignaturesOrLawfulReplacements : Evidence := .unknown
  authorizedNotarySignedTheRecords : Evidence := .unknown
  possibleOtherRequirementsMet : Evidence := .unknown
  deriving Repr

def NotarialContract.applies (r : NotarialContract) (c : Agreement) : Guard := .all [c.bound,
  .check "Die notarielle Aufnahme bezieht sich auf genau diesen Vertrag, beide konkret abgegebenen Erklärungen und eine bezeichnete Niederschrift"
    (r.agreement == c.key && !r.notary.isEmpty && !r.records.isEmpty &&
      c.testator.declaration.contract == c.key && c.counterparty.contract == c.key &&
      r.recordedFirstDeclaration == c.testator.declaration.event.name && r.recordedSecondDeclaration == c.counterparty.event.name &&
      r.notary != c.testator.declaration.appearance.who && r.notary != c.counterparty.appearance.who),
  fact formSource "Die Erklärungen zu genau diesem Vertrag sind tatsächlich notariell beurkundet"
    r.notarialProcessActuallyRecordedBothDeclarations,
  fact formSource "Der für diese konkrete Beurkundung genannte Notar war hierfür rechtlich befugt"
    r.legallyAppointedForThisRecording,
  fact formSource "Die entsprechende Verhandlungsniederschrift enthält die gesetzlich notwendigen Angaben zu den Beteiligten und ihren Erklärungen"
    r.requiredPersonsStatementsAndDocumentationPresent,
  fact formSource "Vorlesen und Genehmigung, Unterschriften beider Beteiligten oder gesetzlich zulässige Ersatzvorgänge sind für diesen Vertrag belegt"
    r.readingApprovalAndBothRequiredSignaturesOrLawfulReplacements,
  fact formSource "Der tatsächlich beurkundende Notar hat die identifizierte Niederschrift rechtswirksam unterschrieben"
    r.authorizedNotarySignedTheRecords,
  fact formSource "Weitere konkret erforderliche notarielle Voraussetzungen sind für diese Beurkundung festgestellt"
    r.possibleOtherRequirementsMet]

structure FormRecord where
  agreement : Key
  record : String
  recordedFirstDeclaration : String
  recordedSecondDeclaration : String
  facts : GermanLegalLean.BGB.Form.Facts
  deriving Repr

def FormRecord.bound (r : FormRecord) (c : Agreement) : Guard := .all [
  c.bound,
  .check "Das namentlich bezeichnete Protokoll oder die zugeordneten Aufnahmen enthalten die beiden Vertragserklärungen dieses Verzichts"
    (r.agreement == c.key && !r.record.isEmpty && r.facts.declarations.isContract &&
      c.testator.declaration.contract == c.key && c.counterparty.contract == c.key &&
      r.recordedFirstDeclaration == c.testator.declaration.event.name && r.recordedSecondDeclaration == c.counterparty.event.name)]

def FormRecord.judicial (r : FormRecord) (c : Agreement) : Guard := .all [r.bound c,
  GermanLegalLean.BGB.Form.courtSettlementSubstitution r.facts]

def FormRecord.sequential (r : FormRecord) (c : Agreement) : Guard := .all [r.bound c,
  (let first := some c.testator.declaration.event.atTime
   let second := some c.counterparty.event.atTime
   .check "Notariell aufgenommener Antrag und notarielle Annahme sind den Zeitpunkten der genau bezeichneten Vertragserklärungen zugeordnet"
     ((r.facts.offerRecordedAt == first && r.facts.acceptanceRecordedAt == second) ||
      (r.facts.offerRecordedAt == second && r.facts.acceptanceRecordedAt == first))),
  GermanLegalLean.BGB.Form.sequentialNotarization r.facts]

inductive Form where
  | notarial (r : NotarialContract)
  | throughJudicialSettlement (r : FormRecord)
  | separateNotarialRecordings (r : FormRecord)
  | documentaryWithoutNotarialAct | unknown | disputed
  deriving Repr

structure Review where
  contract : Agreement
  form : Form
  family : Option Relationship := none
  deriving Repr

def Review.notarial (r : Review) : Guard := match r.form with
  | .notarial rec => rec.applies r.contract
  | .throughJudicialSettlement _ | .separateNotarialRecordings _ => .bottom
  | .documentaryWithoutNotarialAct => .bottom
  | .unknown => gap formSource "Die notarielle Beurkundung beider Erklärungen gerade dieses Vertrags ist bestätigt"
  | .disputed => fact formSource "Notarielle Beurkundung des konkreten Verzichtsvertrags ist streitig" .disputed

def Review.formRequirement (r : Review) : Guard := match r.form with
  | .throughJudicialSettlement rec => rec.judicial r.contract
  | .separateNotarialRecordings rec => rec.sequential r.contract
  | _ => r.notarial

def Review.satisfiesFormAndPartyRequirements (r : Review) : Guard := .all [r.contract.bound,r.formRequirement,
  (let c := r.contract; c.testator.valid c.key c.review.asOf),
  (let c := r.contract; c.counterparty.validCounterparty c.key c.review.asOf)]

def Review.ordinaryWaiver (r : Review) (interest : Interest) : Guard :=
  let c := r.contract
  .all [r.satisfiesFormAndPartyRequirements,
    .check "Der konkrete Vertrag begründet den gesetzlich bezeichneten Verzicht in genau dem geprüften Umfang"
      (c.kind == .conclude && c.interest == interest && (interest == .statutoryInheritance || interest == .compulsoryShare)),
    r.family.elim (gap contractSource "Die hier gesetzlich erhebliche Familienbeziehung zwischen den beiden konkreten Vertragsparteien ist zugeordnet")
      (·.eligible c.key)]

def Review.findings (r : Review) : List (Branch String) :=
  let c := r.contract
  let subject := c.document ++ " · " ++ c.review.testator ++ " · " ++ c.party ++ " · " ++ c.interest.label
  let when := some c.concluding.atTime
  [emit "2346-relatives-or-spouses-may-set-up-this-statutory-waiver-contract" subject
    "Die konkret bezeichneten Parteien haben einen nach Umfang und persönlichen Voraussetzungen geprüften Vertrag über den Verzicht auf das gesetzliche Erbrecht geschlossen."
    contractSource (r.ordinaryWaiver .statutoryInheritance) when,
   emit "2346-waiver-contract-may-be-limited-to-the-compulsory-share" subject
    "Der konkret bezeichnete Vertrag ist auf den Pflichtteil beschränkt. Dafür sind Umfang, Vertragsparteien und gesetzliche Form geprüft."
    onlyShareSource (r.ordinaryWaiver .compulsoryShare) when,
   emit "2347-personal-testator-declaration-in-this-waiver" subject
    "Der Erblasser hat die für diesen Verzicht geprüfte Erklärung persönlich abgegeben."
    personalSource (.all [c.bound,c.testator.personal c.key c.review.asOf]) (some c.testator.declaration.event.atTime),
   emit "2347-limited-testator-exempt-from-representatives-consent" subject
    "Für diesen persönlich abgegebenen Vertragsschluss braucht der beschränkt geschäftsfähige Erblasser keine Zustimmung seines gesetzlichen Vertreters."
    limitedSource (.all [c.bound,c.testator.exemption c.key c.review.asOf]) (some c.testator.declaration.event.atTime),
   emit "2347-incapable-testator-can-use-the-specific-legal-representative" subject
    "Der geschäftsunfähige Erblasser wird für den konkret bezeichneten Vertrag rechtlich durch seinen nachweislich dazu befugten gesetzlichen Vertreter vertreten."
    representedSource (.all [c.bound,c.testator.represented c.key c.review.asOf]) (some c.testator.declaration.event.atTime),
   ⟨"2348-form-requirement-of-this-waiver-contract-is-satisfied",
    [formSource] ++ (match r.form with | .throughJudicialSettlement _ => [courtFormSource] | .separateNotarialRecordings _ => [sequentialFormSource] | _ => []),
    subject,
    (match r.form with
    | .throughJudicialSettlement _ => "Das konkret zugeordnete gerichtliche Vergleichsprotokoll ersetzt die notarielle Form dieses Verzichtsvertrags."
    | .separateNotarialRecordings _ => "Die beiden dem Verzichtsvertrag zugeordneten Erklärungen wurden in gesetzlicher Folge getrennt notariell beurkundet."
    | _ => "Die Formanforderung der notariellen Beurkundung gilt für beide zu genau diesem Verzicht gehörenden Vertragserklärungen."),
    r.formRequirement,when⟩]

namespace Examples

def overview : Case := ⟨"Nachlassanlass E56","Künftig möglicher Nachlass Emil","Emil Link",400,.yes,
  some ⟨"Später belegter Tod DT79",371,.yes⟩⟩
def party := "Karin Link"
def individual (name : String) (time : Tick) (age : Nat) : CapacityAt :=
  ⟨name,time,⟨some age,.no,.no,.no,.no,.no⟩,.yes⟩
def unfit (name : String) (time : Tick) : CapacityAt := ⟨name,time,⟨some 58,.yes,.yes,.no,.no,.no⟩,.yes⟩
def ownDeclaration (k : Key) (name id : String) (time : Tick) (age : Nat) : Declaration :=
  ⟨k,name,.personal name .yes,⟨id,time,.yes⟩,individual name time age,.yes,none⟩
def notarialRecord (c : Agreement) : NotarialContract := ⟨c.key,"Notarin Hanna Neu","Niederschrift N71",
  c.testator.declaration.event.name,c.counterparty.event.name,.yes,.yes,.yes,.yes,.yes,.yes⟩
def agreement (id : String) (interest : Interest) (kind : TransactionKind := .conclude) (age : Nat := 57)
    (atTime : Tick := 131) : Agreement :=
  let k := Key.mk overview.id overview.estate overview.testator party id interest kind (id ++ " · Vertragsschluss") atTime
  let first := ownDeclaration k overview.testator (id ++ " · Erklärung Emil") (atTime - 12) age
  let second := ownDeclaration k party (id ++ " · Erklärung Karin") (atTime - 7) 29
  ⟨overview,party,id,interest,kind,⟨k.act,atTime,.yes⟩,⟨first,first.capacity⟩,second,.yes,.yes⟩
def makeReview (a : Agreement) (r : FamilyRelation := .descendant 1 .yes) : Review :=
  ⟨a,.notarial (notarialRecord a),some ⟨a.key,r⟩⟩
def initial : Review := makeReview (agreement "Verzichtsurkunde V16" .statutoryInheritance)
private def solelyCompulsory : Review := makeReview (agreement "Verzichtsurkunde VK18" .compulsoryShare)
private def minorTestator : Review := makeReview (agreement "Verzichtsurkunde VM21" .statutoryInheritance .conclude 16) (.ancestor 1 .yes)
private def minorCancellation : Review := makeReview (agreement "Aufhebung A17" .statutoryInheritance .cancel 16 250) (.ancestor 1 .yes)
private def laterConsent (r : Review) : Review :=
  let c := r.contract
  let d := r.contract.testator.declaration
  {r with contract.testator.declaration.consent := some ⟨c.key,d.party,
    .subsequentApproval "Gesetzliche Vertreterin H91" ⟨"Wirksame Genehmigung G19",c.concluding.atTime + 7,.yes⟩ .yes⟩}
private def incapacitated : Review :=
  let first := initial.contract.testator.declaration
  let state := unfit first.party first.event.atTime
  {initial with contract.testator := ⟨{first with capacity := state},state⟩}
private def statutoryProxy : Review :=
  let c := initial.contract
  let d := c.testator.declaration
  let representative := "Gesetzlich zuständige Claudia"
  let acting := {
    d with
    appearance := .represented (.statutoryRepresentative representative "Konkrete gesetzliche Vertretungsmacht V20" .yes .yes)
    capacity := individual representative d.event.atTime 48}
  let moved := {c with testator := ⟨acting,unfit d.party d.event.atTime⟩}
  makeReview moved
private def mereAgent : Review :=
  let c := statutoryProxy.contract
  let proxy := "Gesetzlich zuständige Claudia"
  let changed := {c with testator.declaration.appearance := .represented (.ordinaryAgent proxy .yes)}
  makeReview changed
private def temporaryIncapacity : Review :=
  let c := initial.contract
  let first := c.testator.declaration
  let temporarily := {first.capacity with findings.temporaryDisturbance := .yes}
  {initial with contract.testator := ⟨{first with capacity := temporarily},temporarily⟩}
private def contradictoryCapacity : Review :=
  {initial with contract.testator.principal := individual overview.testator initial.contract.testator.declaration.event.atTime 16}
private def noNotary : Review := {initial with form := .documentaryWithoutNotarialAct}
private def courtProtocol : FormRecord := ⟨initial.contract.key,"Gerichtliches Protokoll R44",
  initial.contract.testator.declaration.event.name,initial.contract.counterparty.event.name,
  {declarations := .bilateral {} {},judicialSettlement := .yes,declarationsInProtocol := .yes,protocolMeetsZPO := .yes}⟩
private def judicial : Review := {initial with form := .throughJudicialSettlement courtProtocol}
private def alienProtocol : Review := {initial with form := .throughJudicialSettlement {courtProtocol with
  recordedFirstDeclaration := "Fremde Erklärung"}}
private def sequential : Review :=
  let f : GermanLegalLean.BGB.Form.Facts := {
    declarations := .bilateral {} {}
    recordedOffer := .yes
    recordedAcceptance := .yes
    offerRecordedAt := some initial.contract.testator.declaration.event.atTime
    acceptanceRecordedAt := some initial.contract.counterparty.event.atTime}
  {initial with form := .separateNotarialRecordings {courtProtocol with record := "Getrennte Aufnahmen durch zwei Notare",facts := f}}
private def differentRecord : Review :=
  let evidence := notarialRecord initial.contract
  {initial with form := .notarial {evidence with agreement.interest := .compulsoryShare}}
private def affiliatedLifePartner : Review := makeReview (agreement "Verzichtsurkunde V21" .statutoryInheritance)
  (.lifePartner "Eingetragene Lebenspartnerschaft L14" .yes)
private def deceasedAlready : Review := {initial with contract.review.knownOpening := some ⟨"Nachgewiesener vorzeitiger Tod",51,.yes⟩}
private def consentNotChecked (g : Guard) : Bool := !g.established && !g.established false

set_option maxHeartbeats 70000000
set_option maxRecDepth 18000

theorem statutory_waiver_requires_a_bound_agreement_and_actual_notarial_recording :
    (initial.ordinaryWaiver .statutoryInheritance).established &&
    (solelyCompulsory.ordinaryWaiver .compulsoryShare).established &&
    (solelyCompulsory.ordinaryWaiver .statutoryInheritance).established false &&
    (affiliatedLifePartner.ordinaryWaiver .statutoryInheritance).established &&
    (noNotary.ordinaryWaiver .statutoryInheritance).established false &&
    (judicial.ordinaryWaiver .statutoryInheritance).established &&
    (alienProtocol.ordinaryWaiver .statutoryInheritance).established false &&
    (sequential.ordinaryWaiver .statutoryInheritance).established &&
    (differentRecord.ordinaryWaiver .statutoryInheritance).established false &&
    (deceasedAlready.ordinaryWaiver .statutoryInheritance).established false := by decide +kernel

theorem personal_limited_waiver_and_incapacity_require_different_representative_evidence :
    (minorTestator.contract.testator.exemption minorTestator.contract.key overview.asOf).established &&
    minorTestator.satisfiesFormAndPartyRequirements.established &&
    (incapacitated.ordinaryWaiver .statutoryInheritance).established false &&
    (temporaryIncapacity.ordinaryWaiver .statutoryInheritance).established false &&
    (statutoryProxy.ordinaryWaiver .statutoryInheritance).established &&
    (mereAgent.ordinaryWaiver .statutoryInheritance).established false &&
    contradictoryCapacity.satisfiesFormAndPartyRequirements.gaps.any (·.evidence == .disputed) := by decide +kernel

theorem cancellation_has_a_distinct_general_consent_check_for_the_limited_testator :
    (minorCancellation.contract.testator.exemption minorCancellation.contract.key overview.asOf).established false &&
    consentNotChecked minorCancellation.satisfiesFormAndPartyRequirements &&
    (laterConsent minorCancellation).satisfiesFormAndPartyRequirements.established := by decide +kernel

private def row (id description : String) (r : Review) : PackageCase :=
  ⟨"IWFM-" ++ id,description,r.findings,some r.contract.review.asOf,[],
   ["Die Verzichtsabrede, ihre tatsächlich beurkundeten Erklärungen und die eigene oder gesetzlich vertretene Handlung der Parteien sind für denselben genau bezeichneten Vertrag belegt."]⟩

def cases : List PackageCase := [
  row "TWO-IDENTIFIED-PARTIES-AND-ONE-RECORDED-WAIVER" "Der voll geschäftsfähige Erblasser und die rechtlich bezeichnete Tochter schließen den konkret notariell beurkundeten Erbverzicht." initial,
  row "CONTRACT-LIMITED-TO-COMPULSORY-SHARE" "Die gleich gebundene notarielle Abrede bezieht sich ausdrücklich nur auf das Pflichtteilsrecht der Verzichtenden." solelyCompulsory,
  row "MINOR-TESTATOR-PERSONALLY-WITHOUT-CONSENT" "Der sechzehnjährige Erblasser hat den Verzicht mit seiner Mutter persönlich beim Notar abgeschlossen. Eine allgemeine Zustimmung der Vertreter ist für diesen besonderen Abschluss nicht eingetragen." minorTestator,
  row "PERSONALLY-ACTING-INCAPABLE-TESTATOR" "Der bei Abgabe rechtlich als geschäftsunfähig festgestellte Erblasser erscheint persönlich. Eine gesetzliche Vertretung ist nicht beteiligt." incapacitated,
  row "TEMPORARY-DISTURBANCE-DURING-THE-DECLARATION" "Beim tatsächlich abgegebenen Akt ist ein einschlägiger vorübergehender Zustand festgestellt. Eine Zulassung gesetzlicher Vertretung allein aufgrund dieses Zustands ergibt sich hieraus nicht." temporaryIncapacity,
  row "INCAPABLE-ACTUAL-STATUTORY-REPRESENTATIVE" "Der als geschäftsunfähig festgestellte Erblasser gibt die Erklärung durch die hierfür rechtlich befugte gesetzliche Vertretung ab. Die zusätzlich erforderlichen Genehmigungen sind für dieses Geschäft geprüft." statutoryProxy,
  row "INCAPABLE-BUT-ONLY-ORDINARY-AGENCY" "Die als Stellvertreterin aufgetretene Person beruft sich auf eine Vollmacht. Sie ist für diese Erklärung nach dem konkreten Befund keine gesetzliche Vertreterin." mereAgent,
  row "CAPACITY-RECORDS-CONTRADICT-EACH-OTHER" "Die unterschreibende Person und der Erblasser sind identisch. Die beiden beurteilten Akten nennen für denselben Zeitpunkt einmal Minderjährigkeit und einmal Volljährigkeit." contradictoryCapacity,
  row "PRIVATE-DOCUMENT-NOT-NOTARIZED" "Beide Beteiligten sind sich einig, aber die Vertragserklärungen sind nur privatschriftlich festgehalten." noNotary,
  row "JUDICIAL-SETTLEMENT-SUBSTITUTES-FORM" "Unter den konkreten Beteiligten wurde der bezeichnete Verzicht in einem gerichtlichen Vergleich geschlossen und beide Erklärungen sind im dafür wirksamen Protokoll aufgenommen." judicial,
  row "SEPARATE-ACTUAL-NOTARIAL-RECORDINGS" "Konkreter Antrag und dessen spätere Annahme wurden für denselben Inhalt getrennt notariell aufgenommen." sequential,
  row "NOTARIAL-RECORD-RELATES-TO-ANOTHER-INTEREST" "Die notarielle Urkunde trägt dieselben Personennamen. Sie bezieht sich konkret nur auf einen anderen Vertragsgegenstand." differentRecord,
  row "REGISTERED-LIFE-PARTNERSHIP" "Die nach dem konkreten Befund bestehende Lebenspartnerschaft wird für den Erbverzicht nach dem LPartG entsprechend behandelt." affiliatedLifePartner,
  row "CONTRACT-AFTER-THE-TESTATOR-DIED" "Die in der Akte eingetragene Vereinbarung liegt ausdrücklich nach dem amtlich belegten Tod des Erblassers." deceasedAlready]

end Examples

def package : Package := ⟨"inheritance-waiver-formation","Persönlicher Vertragsschluss, gesetzliche Vertretung und notarielle Form beim Erbverzicht",Examples.cases⟩

end GermanLegalLean.BGB.InheritanceWaiverFormation
