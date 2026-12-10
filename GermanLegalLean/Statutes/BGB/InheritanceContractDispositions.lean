import GermanLegalLean.Statutes.BGB.InheritanceContractFormation
import GermanLegalLean.Statutes.BGB.JointTestamentInterdependence
import GermanLegalLean.Statutes.BGB.TestamentaryLegacyAccretion
import GermanLegalLean.Statutes.BGB.TestamentaryChargeExecution

namespace GermanLegalLean.BGB.InheritanceContractDispositions

open InheritanceContractFormation (Contract Party)
open JointTestamentForms (Originator)
open JointTestamentInterdependence (Kind)
open PerformanceBreach (Occurrence)

abbrev permissionSource := "bgb.2278.1.1.either-contracting-party-can-make-a-contractually-binding-testamentary-disposition"
abbrev allowedKindsSource := "bgb.2278.2.1.only-four-enumerated-kinds-can-be-made-contractually"
abbrev counterpartSource := "bgb.2279.1.1.corresponding-testamentary-rules-for-contractual-benefits-and-charges"
abbrev thirdSource := "bgb.2279.2.1.section-2077-correspondence-also-covers-third-party-beneficiary"

private def fact (source label : String) (e : Evidence) : Guard := .fact label e [source]
private def gap (source label : String) : Guard := fact source label .unknown
private def emit (id subject outcome source : String) (g : Guard) (t : Option Tick := none) : Branch String :=
  ⟨id,[source],subject,outcome,g,if g.established then t else none⟩

inductive ReviewedContract where
  | fromFormation (review : InheritanceContractFormation.Review)
  | legallyAssessed (contract : Contract) (otherwiseMetFormationAndLegalPrerequisites : Evidence)
  deriving Repr

def ReviewedContract.document : ReviewedContract → Contract
  | .fromFormation r => r.contract
  | .legallyAssessed c _ => c

private def hasFormationObstacle (p : Party) (when : Tick) (source : String) : Bool :=
  let actual := p.actorCapacity
  let actor := p.contribution.appearing
  let byDeclaration := (actual.bound actor when source).established && (actual.findings.nullDeclaration when).established
  let byInheritance := (p.testatorRole source).established &&
    ((p.personalTestator.established false) ||
      (p.contribution.appearing == p.person && (actual.bound p.person when source).established &&
        ((actual.findings.adult when).established false || (actual.findings.incapable when).established)))
  byDeclaration || byInheritance

def ReviewedContract.qualifies : ReviewedContract → String → Guard
  | .fromFormation r, _ => r.satisfiesAllCheckedRules
  | .legallyAssessed c proved,source => .all [c.bound source,
    if proved == .yes && (hasFormationObstacle c.first c.concluded.atTime source ||
        hasFormationObstacle c.second c.concluded.atTime source) then
      fact source "Positive Beurteilung des Vertragsschlusses widerspricht einem konkret belegten Hindernis auf einer Vertragsseite" .disputed
    else fact source "Rechtliche Voraussetzungen für die Errichtung des konkreten Erbvertrags außerhalb dieser Inhaltsfrage sind festgestellt" proved]

def ReviewedContract.party (r : ReviewedContract) : Originator → Party
  | .first => r.document.first
  | .second => r.document.second

inductive Mode where
  | contractual (bindingInThisContractualSense : Evidence)
  | unilateral | unknown | disputed
  deriving Repr

def Mode.contractualEffect (m : Mode) (source : String) : Guard :=
  match m with
  | .contractual e => fact source "Die bezeichnete Verfügung ist im vertraglichen Sinne als bindend getroffen" e
  | .unilateral => .bottom
  | .unknown => gap source "Ob die bezeichnete Verfügung vertragsmäßig oder einseitig getroffen ist"
  | .disputed => fact source "Vertragsmäßige Bindung der bezeichneten Verfügung ist streitig" .disputed

structure Disposition where
  contract : String
  clause : String
  author : Originator
  declarant : String
  kind : Kind
  mode : Mode
  belongsToThisContractualPartyAndDocument : Evidence := .unknown
  deriving Repr

def Disposition.appearsIn (d : Disposition) (c : ReviewedContract) (source : String) : Guard := .all [
  c.qualifies source,
  .check "Verfügung, Urheber und Erbvertrag sind genau dieser Seite der gemeinsamen Urkunde zugeordnet"
    (d.contract == c.document.id && !d.clause.isEmpty && d.declarant == (c.party d.author).person),
  fact source "Die konkrete Erklärung ist Bestandteil der betrachteten Urkunde und wurde von der bezeichneten Seite getroffen"
    d.belongsToThisContractualPartyAndDocument]

def Disposition.kindForContract (d : Disposition) : Guard :=
  match d.kind with
  | .heirAppointment | .legacy | .charge | .choiceOfSuccessionLaw => .top
  | .other => .bottom
  | .unknown => gap allowedKindsSource "Die Verfügung ist einer gesetzlich erfassten rechtsgeschäftlichen Art zugeordnet"
  | .disputed => fact allowedKindsSource "Rechtlicher Typ der Verfügung ist streitig" .disputed

def Disposition.contractual (d : Disposition) (c : ReviewedContract) (source : String) : Guard :=
  .all [d.appearsIn c source,
    (c.party d.author).personalTestator,(c.party d.author).eligibleTestator c.document.concluded.atTime,
    d.mode.contractualEffect source,d.kindForContract]

def Disposition.findings (d : Disposition) (c : ReviewedContract) : List (Branch String) :=
  let subject := d.contract ++ " · " ++ d.declarant ++ " · " ++ d.clause
  let stamp := some c.document.concluded.atTime
  [emit "2278-each-side-as-testator-can-make-this-contractual-disposition" subject
     "Diese unmittelbar geprüfte Vertragspartei kann die bezeichnete Verfügung in der ausgewiesenen vertragsmäßigen Art treffen."
     permissionSource (d.contractual c permissionSource) stamp,
   emit "2278-the-specific-disposition-is-of-a-kind-that-can-be-contracted" subject
     "Der Typ der bezeichneten Verfügung gehört zu den vier vom Gesetz für den vertragsmäßigen Weg zugelassenen Arten."
     allowedKindsSource (.all [d.appearsIn c allowedKindsSource,d.kindForContract]) stamp]

inductive ReferenceMatter where
  | legateePredeceases
  | demandPerformanceOfCharge
  | furtherReference (pinpoint : String)
  | other | unknown | disputed
  deriving Repr

def ReferenceMatter.mapped (r : ReferenceMatter) (d : Disposition) : Guard :=
  match r,d.kind with
  | .legateePredeceases,.legacy => .top
  | .demandPerformanceOfCharge,.charge => .top
  | .disputed,_ | _,.disputed => fact counterpartSource "Zuordnung der Bezugsregel zur testamentarischen Anordnungsart ist streitig" .disputed
  | .unknown,_ | _,.unknown => gap counterpartSource "Bezeichnete Bezugsregel und gesetzlich entsprechende Verfügung sind bestimmt"
  | .furtherReference requested,_ => gap counterpartSource s!"Die Bezugsregel {requested} ist für diesen Vertrag mit eigener Semantik zu erschließen"
  | _,_ => .bottom

structure CorrespondingReview where
  agreement : ReviewedContract
  disposition : Disposition
  reference : ReferenceMatter
  adaptingThisRuleToContractualContextIsEstablished : Evidence := .unknown
  deriving Repr

def CorrespondingReview.applies (r : CorrespondingReview) : Guard :=
  .all [r.disposition.contractual r.agreement counterpartSource,
    r.reference.mapped r.disposition,
    fact counterpartSource "Die übrigen Voraussetzungen der konkreten entsprechenden Anwendung auf die bezeichnete vertragsmäßige Regelung sind geprüft"
      r.adaptingThisRuleToContractualContextIsEstablished]

def CorrespondingReview.finding (r : CorrespondingReview) : Branch String :=
  emit "2279-designated-testamentary-rule-applies-by-correspondence" (r.disposition.contract ++ " · " ++ r.disposition.clause)
    "Die einzeln bezeichnete Regel für letztwillige Zuwendungen oder Auflagen wird für diese vertragsmäßige Anordnung entsprechend angewandt."
    counterpartSource r.applies

structure Predecease where
  contract : String
  clause : String
  legatee : String
  theyAreTheLegateeOfThatClause : Evidence := .unknown
  legateesDeath : Occurrence
  testator : String
  testatorsDeath : Occurrence
  deriving Repr

private def sameSeparatedEvent (a b : Occurrence) (source : String) : Guard :=
  if a.name != b.name then .top
  else if a.established == .yes && b.established == .yes then
    fact source "Rechtlich getrennte, positiv belegte Vorgänge tragen widersprüchlich dieselbe Ereigniskennung" .disputed
  else gap source "Beide unterschiedlichen Vorgänge werden eigenständig identifiziert"

private def establishedAfter (event prior : Occurrence) (source : String) : Guard :=
  if event.atTime == prior.atTime then
    gap source "Reihenfolge der getrennten Vorgänge an derselben Zeitmarke"
  else if event.atTime < prior.atTime && event.established == .yes && prior.established == .yes then
    fact source "Der positiv belegte spätere Vorgang ist vor dem ebenfalls belegten Ausgangsereignis datiert" .disputed
  else .check "Der zeitlich gebundene Vorgang folgt auf das belegte Ausgangsereignis" (prior.atTime < event.atTime)

private def Predecease.deathInLegacyLaw (p : Predecease) (c : Contract) : Guard :=
  let review : TestamentaryDesignations.Evaluation := ⟨c.caseId,"Entsprechend geprüftes Vertragsvermächtnis",c.asOf,c.appliesInThisEdition⟩
  let will : TestamentaryDesignations.Will := ⟨review,c.id,p.testator,InheritanceAcceptance.Observed.at c.concluded.atTime⟩
  let gift : TestamentaryDesignations.Gift := ⟨will,p.clause,"Nachlass von " ++ p.testator,p.testatorsDeath.atTime,
    p.testatorsDeath.established,p.theyAreTheLegateeOfThatClause,.unknown,.unknown⟩
  let scope : TestamentaryLegacyAllocation.Scope := ⟨gift,p.clause,"Bezeichnetes Vertragsvermächtnis",p.theyAreTheLegateeOfThatClause⟩
  let death : TestamentaryLegacyAccretion.Life.Death := ⟨scope.key,p.legatee,p.legateesDeath.name,
    ⟨some p.legateesDeath.atTime,p.legateesDeath.established⟩,.unclear⟩
  if p.legateesDeath.established == .yes && p.testatorsDeath.established == .yes then death.predeceased scope
  else gap counterpartSource "Die beiden belegten Todesereignisse sind für die entsprechende Regel zeitlich zugeordnet"

def Predecease.invalidates (p : Predecease) (r : CorrespondingReview) : Guard :=
  let c := r.agreement.document
  let declaration := r.disposition
  .all [r.applies,match r.reference with | .legateePredeceases => .top | _ => .bottom,
    .check "Todesbefunde betreffen den bezeichneten Erblasser und den Bedachten des genau zugeordneten Vermächtnisses"
      (p.contract == c.id && p.clause == declaration.clause && !p.legatee.isEmpty &&
        p.testator == declaration.declarant && p.testator != p.legatee &&
        !p.legateesDeath.name.isEmpty && !p.testatorsDeath.name.isEmpty),
    fact counterpartSource "Die bezeichnete Person ist der Bedachte dieses Vermächtnisses"
      p.theyAreTheLegateeOfThatClause,
    p.legateesDeath.observed c.asOf "Positiv festgestellter Tod des Bedachten" [counterpartSource],
    p.testatorsDeath.observed c.asOf "Positiv festgestellter Tod des Erblassers" [counterpartSource],
    sameSeparatedEvent c.concluded p.testatorsDeath counterpartSource,
    sameSeparatedEvent c.concluded p.legateesDeath counterpartSource,
    sameSeparatedEvent p.testatorsDeath p.legateesDeath counterpartSource,
    establishedAfter p.testatorsDeath c.concluded counterpartSource,
    p.deathInLegacyLaw c]

def Predecease.finding (p : Predecease) (r : CorrespondingReview) : Branch String :=
  emit "2279-the-contractual-legacy-is-ineffective-under-the-corresponding-section-2160"
    (p.contract ++ " · " ++ p.clause ++ " · " ++ p.legatee)
    "Das konkret bezeichnete vertragsmäßige Vermächtnis ist nach der entsprechend angewandten Regel des § 2160 unwirksam, weil der Bedachte vor dem Erblasser verstarb."
    counterpartSource (p.invalidates r) (some p.testatorsDeath.atTime)

structure ChargeEnforcement where
  duty : TestamentaryChargeExecution.Duty
  applicant : TestamentaryChargeExecution.Applicant
  estateAndDutyIdentifiedForThisAgreement : Evidence := .unknown
  deriving Repr

def ChargeEnforcement.mayDemand (e : ChargeEnforcement) (r : CorrespondingReview) : Guard :=
  let key := e.duty.scope.key
  let contract := r.agreement.document
  .all [r.applies,match r.reference with | .demandPerformanceOfCharge => .top | _ => .bottom,
    .check "Auflage, Erblasser, Akte, Urkunde und Erbfall gehören zu genau dieser Vertragsverfügung"
      (key.caseId == contract.caseId && key.will == contract.id && key.testator == r.disposition.declarant &&
        key.clause == r.disposition.clause && e.duty.scope.asOf == contract.asOf && contract.concluded.atTime < key.fall),
    fact counterpartSource "Konkrete Auflage und Nachlass sind für diese Vertragsverfügung rechtswirksam bestimmt"
      e.estateAndDutyIdentifiedForThisAgreement,
    e.applicant.mayDemand e.duty e.applicant.time]

def ChargeEnforcement.finding (e : ChargeEnforcement) (r : CorrespondingReview) : Branch String :=
  emit "2279-the-identified-applicant-may-demand-performance-of-the-contractual-charge"
    (r.agreement.document.id ++ " · " ++ r.disposition.clause ++ " · " ++ e.applicant.person)
    "Die bezeichnete Person darf die Vollziehung gerade dieser vertragsmäßigen Auflage nach entsprechend angewandtem § 2194 verlangen."
    counterpartSource (e.mayDemand r) (some e.applicant.time)

inductive Relationship where
  | spouses (establishedAtExecution : Evidence)
  | registeredLifePartners (establishedAtExecution : Evidence)
  | engaged (establishedAtExecution : Evidence)
  | other | unknown | disputed
  deriving Repr

def Relationship.eligible (relationship : Relationship) : Guard :=
  match relationship with
  | .spouses proved | .registeredLifePartners proved | .engaged proved =>
    fact thirdSource "Die im Errichtungszeitpunkt rechtlich belegte Beziehung besteht zwischen den beiden beteiligten Personen" proved
  | .other => .bottom
  | .unknown => gap thirdSource "Beteiligte sind im Errichtungszeitpunkt Ehegatten, Lebenspartner oder Verlobte"
  | .disputed => fact thirdSource "Rechtlicher Status der beteiligten Personen ist streitig" .disputed

structure ThirdPartyGift where
  agreement : ReviewedContract
  disposition : Disposition
  recipient : String
  relationshipKey : String
  relationship : Relationship
  confersActualGiftOnThird : Evidence := .unknown
  deriving Repr

def ThirdPartyGift.applies2077 (r : ThirdPartyGift) : Guard := .all [
  r.disposition.contractual r.agreement thirdSource,
  match r.disposition.kind with
  | .heirAppointment | .legacy => .top
  | .charge => gap thirdSource "Ob gerade diese Auflage ohne eigenen Leistungsanspruch als Verfügung zugunsten des Dritten von § 2279 Absatz 2 erfasst ist"
  | .choiceOfSuccessionLaw | .other => .bottom
  | .unknown => gap thirdSource "Art der konkret zugeordneten und drittbegünstigenden Verfügung ist geklärt"
  | .disputed => fact thirdSource "Art der drittbegünstigenden Verfügung ist streitig" .disputed,
  r.relationship.eligible,
  .check "Der Bedachte ist eine dritte Person, die von beiden Parteien verschieden ist"
    (!r.recipient.isEmpty && r.recipient != r.agreement.document.first.person &&
      r.recipient != r.agreement.document.second.person && !r.relationshipKey.isEmpty),
  fact thirdSource "Die konkret bezeichnete vertragsmäßige Anordnung begünstigt diesen Dritten"
    r.confersActualGiftOnThird]

inductive Situation where
  | dissolved (ended : Occurrence) (effectiveDissolutionOfThisRelationship : Evidence)
  | divorce (action : Occurrence) (testatorFiledOrConsented : Evidence) (requirementsAtTimeOfDeath : Evidence)
      (actionStillLegallyOperativeAtDeath : Evidence)
  | annulment (action : Occurrence) (testatorFiled : Evidence) (wasAllowedToApplyAtTimeOfDeath : Evidence)
      (actionStillLegallyOperativeAtDeath : Evidence)
  | noneAfterReview | unknown | disputed
  deriving Repr

structure RelationEvidence where
  relation : String
  testator : String
  other : String
  death : Occurrence
  actualDeathOfThisTestator : Evidence := .unknown
  situation : Situation
  deriving Repr

def RelationEvidence.bound (s : RelationEvidence) (r : ThirdPartyGift) : Guard :=
  let c := r.agreement.document
  .all [r.applies2077,
    .check "Die Beziehungs- und Todesbefunde betreffen den konkreten Erblasser und seinen Vertragspartner"
      (s.relation == r.relationshipKey && s.testator == r.disposition.declarant &&
        s.other == (r.agreement.party r.disposition.author.other).person && !s.death.name.isEmpty),
    s.death.observed c.asOf "Tatsächlicher Tod dieses Erblassers" [thirdSource],
    sameSeparatedEvent c.concluded s.death thirdSource,
    establishedAfter s.death c.concluded thirdSource,
    fact thirdSource "Der konkrete Todesfall ist für diese Verfügung festgestellt" s.actualDeathOfThisTestator]

private def preceding (episode death : Occurrence) (c : Contract) : Guard := .all [
  episode.observed c.asOf "Konkretes Beziehungs- oder Verfahrensereignis ist festgestellt" [thirdSource],
  .check "Beziehungsereignis ist für den Erbfall eindeutig bezeichnet" !episode.name.isEmpty,
  sameSeparatedEvent episode c.concluded thirdSource,
  sameSeparatedEvent episode death thirdSource,
  if episode.atTime == death.atTime then gap thirdSource "Reihenfolge vor oder nach dem Tod ist an dieser Zeitmarke geprüft" else
  .check "Das Ereignis ist in der rechtlich maßgeblichen Weise vor dem Tod eingetreten" (episode.atTime < death.atTime)]

def RelationEvidence.event (s : RelationEvidence) : Option Occurrence :=
  match s.situation with
  | .dissolved found _ | .divorce found _ _ _ | .annulment found _ _ _ => some found
  | _ => none

def RelationEvidence.ground (s : RelationEvidence) (r : ThirdPartyGift) : Guard :=
  let agreement := r.agreement.document
  .all [s.bound r,match s.situation,r.relationship with
    | .dissolved ended proved,_ => .all [preceding ended s.death agreement,
        establishedAfter ended agreement.concluded thirdSource,
        fact thirdSource "Die Auflösung genau dieser beurkundeten Beziehung trägt den entsprechenden Tatbestand des § 2077" proved]
    | .divorce action personal whenDied operative,.spouses _ => .all [preceding action s.death agreement,
        fact thirdSource "Der Erblasser hatte in diesem Verfahren die Scheidung beantragt oder ihr zugestimmt" personal,
        fact thirdSource "Die gerichtliche Handlung war zum maßgeblichen Tod rechtlich weiterhin erheblich" operative,
        fact thirdSource "Die rechtlichen Voraussetzungen der Scheidung lagen zum angegebenen Todeszeitpunkt vor" whenDied]
    | .annulment action personal whenDied operative,.spouses _ => .all [preceding action s.death agreement,
        fact thirdSource "Der Erblasser hat die konkret bezeichnete gerichtliche Aufhebung persönlich beantragt" personal,
        fact thirdSource "Der konkret gestellte Antrag war zum maßgeblichen Tod weiterhin rechtlich erheblich" operative,
        fact thirdSource "Der Erblasser durfte im Todeszeitpunkt die gerichtliche Aufhebung beantragen" whenDied]
    | .divorce ..,.registeredLifePartners _ | .annulment ..,.registeredLifePartners _ =>
      gap thirdSource "Gesonderte Einordnung des konkreten rechtlich entsprechenden Lebenspartnerschaftsverfahrens"
    | .unknown,_ => gap thirdSource "Einschlägige Auflösung, Scheidungs- oder Eheaufhebungslage ist geprüft"
    | .disputed,_ => fact thirdSource "Ehe-, Lebenspartnerschafts- oder Verlöbnisauflösung ist für den Vorgang streitig" .disputed
    | _,_ => .bottom]

structure Retention where
  contract : String
  clause : String
  recipient : String
  relationship : String
  event : String
  when : Tick
  wouldStillMakeThisDispositionForThatSituation : Evidence := .unknown
  deriving Repr

def Retention.provedFor (i : Retention) (r : ThirdPartyGift) (s : RelationEvidence) : Guard :=
  match s.event with
  | none => gap thirdSource "Hypothetischer Wille ist dem konkret belegten Beziehungsereignis zugeordnet"
  | some happened =>
    if i.contract == r.agreement.document.id && i.clause == r.disposition.clause && i.recipient == r.recipient &&
      i.relationship == r.relationshipKey && i.event == happened.name && i.when == happened.atTime then
      fact thirdSource "Der Erblasser hätte genau diese Zuwendung auch bei diesem Beziehungsereignis vorgenommen"
        i.wouldStillMakeThisDispositionForThatSituation
    else gap thirdSource "Hypothetischer Wille ist dem konkreten Begünstigten, der Klausel und dem konkret geprüften Beziehungsereignis zugeordnet"

def ThirdPartyGift.findings (r : ThirdPartyGift) (s : RelationEvidence) (intent : Option Retention := none) : List (Branch String) :=
  let subject := r.disposition.contract ++ " · " ++ r.disposition.clause ++ " · " ++ r.recipient
  let atDeath := some s.death.atTime
  let retained := intent.elim (gap thirdSource "Hypothetischer Erblasserwille für den genau bezeichneten Anlass")
    (·.provedFor r s)
  [emit "2279-conditions-for-section-2077-apply-despite-a-third-party-beneficiary" subject
      "Die Prüfung der entsprechenden Tatbestände des § 2077 erstreckt sich auf genau diesen vertragsmäßig bedachten Dritten."
      thirdSource r.applies2077,
   emit "2279-third-party-clause-is-ineffective-for-the-verified-relationship-event" subject
      "Wegen des festgestellten Beziehungstatbestands und des geprüften hypothetischen Willens ist die konkrete Zuwendung an den Dritten unwirksam."
      thirdSource (.all [s.ground r,.deny retained]) atDeath,
   emit "2279-third-party-clause-is-retained-under-the-specific-counterfactual" subject
      "Die entsprechende Anwendung von § 2077 lässt die Zuwendung trotz des Beziehungstatbestands bestehen."
      thirdSource (.all [s.ground r,retained]) atDeath]

namespace Examples

open InheritanceContractFormation (CapacityAt)

private def testator (person : String) : Party :=
  let facts : PersonFacts := ⟨some 43,.no,.no,.no,.no,.no⟩
  ⟨person,.testator,.personally person .yes,.yes,⟨person,180,facts,.yes⟩,.yes,none⟩
private def c : Contract := ⟨"Erbvertrag N91","Vertragssache N91",testator "Ayla Aust",testator "Kira Aust",
  ⟨"Gemeinsame Errichtung Z8",180,.yes⟩,900,.yes,.yes⟩
private def agreement : ReviewedContract := .legallyAssessed c .yes
private def legacy : Disposition := ⟨c.id,"Vermächtnis an Gitta Maas",.first,c.first.person,.legacy,.contractual .yes,.yes⟩
private def appointed : Disposition := ⟨c.id,"Vertragliche Erbeinsetzung",.second,c.second.person,.heirAppointment,.contractual .yes,.yes⟩
private def obligation : Disposition := ⟨c.id,"Auflage zur Archivpflege",.second,c.second.person,.charge,.contractual .yes,.yes⟩
private def choiceOfLaw : Disposition :=
  ⟨c.id,"Wahl des anzuwendenden Erbrechts",.first,c.first.person,.choiceOfSuccessionLaw,.contractual .yes,.yes⟩
private def outside : Disposition := {legacy with clause := "Testamentsvollstreckerernennung",kind := .other}
private def inconsistentFormation : ReviewedContract := .legallyAssessed
  {c with second.actorCapacity.findings := ⟨some 43,.yes,.yes,.no,.no,.no⟩} .yes
private def mappedLegacy : CorrespondingReview := ⟨agreement,legacy,.legateePredeceases,.yes⟩
private def mappedCharge : CorrespondingReview := ⟨agreement,obligation,.demandPerformanceOfCharge,.yes⟩
private def chargeDemand : ChargeEnforcement :=
  let e : TestamentaryDesignations.Evaluation := ⟨c.caseId,"Durchsetzung der Archivpflege",c.asOf,.yes⟩
  let w : TestamentaryDesignations.Will := ⟨e,c.id,obligation.declarant,InheritanceAcceptance.Observed.at c.concluded.atTime⟩
  let g : TestamentaryDesignations.Gift := ⟨w,obligation.clause,"Nachlass der Vertragspartei",650,.yes,.yes,.unknown,.unknown⟩
  let scope : TestamentaryLegacyAllocation.Scope := ⟨g,"Archivpflege","Ganze Leistung",.yes⟩
  let duty : TestamentaryChargeExecution.Duty := ⟨⟨scope,.yes⟩,"Klara Voß","Klara Voß",.yes⟩
  ⟨duty,⟨scope.key,"Anja Hess",670,.heir .yes⟩,.yes⟩
private def beforeDeath : Predecease := ⟨c.id,legacy.clause,"Gitta Maas",.yes,⟨"Tod des Bedachten",543,.yes⟩,
  c.first.person,⟨"Erbfall D9",650,.yes⟩⟩
private def gift : ThirdPartyGift :=
  ⟨agreement,{legacy with clause := "Vermächtnis an Gartenstiftung"},"Gartenstiftung","Beziehung K18",.spouses .yes,.yes⟩
private def dissolution : RelationEvidence := ⟨gift.relationshipKey,c.first.person,c.second.person,
  beforeDeath.testatorsDeath,.yes,.dissolved ⟨"Ende der Ehe",510,.yes⟩ .yes⟩
private def stillWanted : Retention := ⟨c.id,gift.disposition.clause,gift.recipient,gift.relationshipKey,"Ende der Ehe",510,.yes⟩
private def otherwise : Retention := {stillWanted with wouldStillMakeThisDispositionForThatSituation := .no}
private def divorce : RelationEvidence :=
  {dissolution with situation := .divorce ⟨"Scheidungsantrag V31",511,.yes⟩ .yes .yes .yes}
private def endedAt (time : Tick) (identity : String := "Ende der Ehe") : RelationEvidence :=
  {dissolution with situation := .dissolved ⟨identity,time,.yes⟩ .yes}
private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

set_option maxRecDepth 19000
set_option maxHeartbeats 45000000

theorem the_four_disposition_kinds_and_each_qualifying_contract_party_are_distinct :
    (legacy.contractual agreement permissionSource).established &&
    (appointed.contractual agreement permissionSource).established &&
    (obligation.contractual agreement permissionSource).established &&
    (choiceOfLaw.contractual agreement permissionSource).established &&
    (outside.contractual agreement permissionSource).established false &&
    ({legacy with mode := .unilateral}.contractual agreement permissionSource).established false &&
    ({legacy with author := .second}.contractual agreement permissionSource).established false &&
    disputed (legacy.contractual inconsistentFormation permissionSource) := by decide

theorem corresponding_application_follows_the_governed_kind_and_the_actual_predecease :
    mappedLegacy.applies.established && mappedCharge.applies.established &&
    (chargeDemand.mayDemand mappedCharge).established &&
    ({chargeDemand with applicant.role := .performanceBeneficiary}.mayDemand mappedCharge).established false &&
    openGuard ({mappedLegacy with disposition := appointed,reference := .furtherReference "§ 2160 BGB"}.applies) &&
    ({mappedLegacy with disposition := appointed}.applies).established false &&
    ({mappedLegacy with disposition.mode := .unilateral}.applies).established false &&
    (beforeDeath.invalidates mappedLegacy).established &&
    ({beforeDeath with legateesDeath.atTime := 680}.invalidates mappedLegacy).established false &&
    openGuard ({beforeDeath with legateesDeath.established := .unknown}.invalidates mappedLegacy) := by decide

theorem a_third_party_gift_and_the_particular_termination_ground_and_intent_have_separate_checks :
    gift.applies2077.established &&
    ({gift with recipient := c.second.person}.applies2077).established false &&
    ({gift with relationship := .other}.applies2077).established false &&
    ({gift with disposition := choiceOfLaw}.applies2077).established false &&
    (dissolution.ground gift).established && (divorce.ground gift).established &&
    (dissolution.ground {gift with relationship := .engaged .yes}).established &&
    (dissolution.ground {gift with relationship := .registeredLifePartners .yes}).established &&
    (stillWanted.provedFor gift dissolution).established &&
    openGuard (stillWanted.provedFor gift divorce) &&
    (otherwise.provedFor gift dissolution).established false := by decide

theorem demise_dissolution_and_completion_have_separate_consistent_event_identities :
    openGuard ((endedAt c.concluded.atTime).ground gift) &&
    disputed ((endedAt 130).ground gift) &&
    disputed ((endedAt 510 c.concluded.name).ground gift) &&
    openGuard ({dissolution with death.atTime := c.concluded.atTime}.bound gift) &&
    disputed ({dissolution with death.name := c.concluded.name}.bound gift) := by decide

private def row (id description : String) (results : List (Branch String)) : PackageCase :=
  ⟨"ICD-" ++ id,description,results,some c.asOf,[],
    ["Geprüft ist die bezeichnete einzelne Vertragsverfügung in ihrer konkreten Bindungsform."]⟩

def cases : List PackageCase := [
  row "CONTRACTUAL-LEGACY-FIRST" "Eine Erblasserin ordnet ein vertragsmäßiges Vermächtnis an." (legacy.findings agreement),
  row "CONTRACTUAL-HEIR-SECOND" "Auch die andere Vertragspartei trifft als Erblasserin eine zulässige vertragsmäßige Erbeinsetzung."
    (appointed.findings agreement),
  row "CONTRACTUAL-CHARGE" "Die andere Vertragspartei trifft verbindlich eine Auflage."
    (obligation.findings agreement),
  row "CONTRACTUAL-CHOICE-OF-LAW" "Die Wahl des anzuwendenden Erbrechts gehört zu den strukturell zugelassenen Typen."
    (choiceOfLaw.findings agreement),
  row "OTHER-TESTATOR-INCAPACITY-CONTRADICTS-ASSESSMENT" "Ein rechtlich vollständiger Abschluss ist attestiert. Für die zweite als Erblasserin handelnde Partei ist beim selben Abschluss Geschäftsunfähigkeit belegt."
    (legacy.findings inconsistentFormation),
  row "OUTSIDE-CONTRACTUAL-TYPES" "Eine Ernennung zum Testamentsvollstrecker gehört nicht zu den vertragsmäßig zugelassenen Arten."
    (outside.findings agreement),
  row "UNILATERAL-LEGACY" "Das bezeichnete Vermächtnis wurde im Erbvertrag nur als einseitige Verfügung getroffen."
    ({legacy with mode := .unilateral}.findings agreement),
  row "LEGATEE-PREDECEASED" "Der vertragsmäßig Bedachte ist nachweislich vor dem Erblasser gestorben. § 2160 gilt entsprechend."
    [mappedLegacy.finding,beforeDeath.finding mappedLegacy],
  row "LEGATEE-DEATH-UNCERTAIN" "Die Bezugsregel für das Vertragsvermächtnis ist festgestellt. Der Tod des Bedachten bleibt unbewiesen."
    [mappedLegacy.finding,({beforeDeath with legateesDeath.established := .unknown}).finding mappedLegacy],
  row "ANOTHER-RULE-FOR-CHARGE" "Eine ausdrücklich für die tatsächlich angeordnete Auflage einschlägige Bezugsregel wurde geprüft."
    [mappedCharge.finding,chargeDemand.finding mappedCharge],
  row "CHARGE-NO-CLAIM-FOR-BENEFICIARY" "Die konkret bei der Archivpflege begünstigte Person hat keine der in § 2194 bezeichneten Rechtsstellungen."
    [({chargeDemand with applicant.role := .performanceBeneficiary}).finding mappedCharge],
  row "WRONG-REFERENCE-KIND" "Die ausgewählte Regel zum Vorversterben eines Vermächtnisnehmers betrifft die vertragliche Erbeinsetzung nicht."
    [({mappedLegacy with disposition := appointed}).finding],
  row "UNTYPED-REFERENCE-OPEN" "Die Akte bezeichnet § 2160 mit einem Freitext für eine Erbeinsetzung. Für den Freitext ist kein ausführbarer Anschluss belegt."
    [({mappedLegacy with disposition := appointed,reference := .furtherReference "§ 2160 BGB"}).finding],
  row "DISSOLUTION-AFFECTS-THIRD" "Die Ehe der Parteien ist vor dem Erbfall aufgelöst. Die Begünstigung der Gartenstiftung wäre nicht für diesen Fall getroffen worden."
    (gift.findings dissolution (some otherwise)),
  row "THIRD-GIFT-KEPT" "Der festgestellte hypothetische Wille hält gerade die Zuwendung an den Dritten trotz dieser Auflösung aufrecht."
    (gift.findings dissolution (some stillWanted)),
  row "THIRD-GIFT-INTENT-MISBOUND" "Für den Scheidungsantrag liegt allein ein Wille für die spätere tatsächliche Auflösung vor."
    (gift.findings divorce (some stillWanted)),
  row "CHOICE-OF-LAW-ALONE" "Die ausgewählte Verfügung wählt lediglich das Erbrecht und begründet keine ausdrückliche Begünstigung im Sinn der Bezugsregel."
    ({gift with disposition := choiceOfLaw}.findings dissolution),
  row "DISSOLUTION-AT-SAME-TIME" "Abschluss und Auflösung beziehen sich auf dieselbe Zeitmarke. Für die geprüfte Beziehung bleibt die Reihenfolge offen."
    (gift.findings (endedAt c.concluded.atTime) none),
  row "DISSOLUTION-EARLIER-THAN-ESTABLISHED-RELATION" "Die bereits vor Vertragsabschluss aufgelöste Beziehung wird zugleich als bei der Errichtung bestehend belegt."
    (gift.findings (endedAt 130) none),
  row "DISSOLUTION-AND-CONTRACT-SHARE-IDENTITY" "Der konkrete Vertragsschluss und die behauptete Auflösung sind unter derselben Kennung registriert."
    (gift.findings (endedAt 510 c.concluded.name) none),
  row "NOT-A-STATUTORY-RELATION" "Die Parteien leben ohne erfasste rechtliche Beziehung zusammen."
    ({gift with relationship := .other}.findings dissolution)]

end Examples

def package : Package := ⟨"inheritance-contract-dispositions",
  "Vertragsmäßige Verfügungen und entsprechende Anwendung anderer Vorschriften nach §§ 2278–2279 BGB",Examples.cases⟩

end GermanLegalLean.BGB.InheritanceContractDispositions
