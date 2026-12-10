import GermanLegalLean.Statutes.BGB.InheritanceContractChallenge
import GermanLegalLean.Statutes.BGB.Form

namespace GermanLegalLean.BGB.InheritanceContractCancellation

open InheritanceContractChallenge (strictlyAfter)
open InheritanceContractDispositions (ReviewedContract)
open InheritanceContractFormation (Contract Party)
open JointTestamentForms (Originator JointInstrument)
open PerformanceBreach (Occurrence)
open TestamentaryDesignations (Will)

abbrev contractSource := "bgb.2290.1.1.original-parties-can-rescind-entire-contract-or-specific-disposition"
abbrev deathSource := "bgb.2290.1.2.agreed-rescission-excluded-after-death-of-original-party"
abbrev personalSource := "bgb.2290.2.1.testator-must-personally-enter-the-rescission-agreement"
abbrev contractFormSource := "bgb.2290.3.1.rescission-agreement-needs-form-of-section-2276"
abbrev byWillSource := "bgb.2291.1.1.testator-may-cancel-contractual-legacy-charge-or-choice-of-law-by-will"
abbrev consentSource := "bgb.2291.1.2.effectiveness-requires-consent-of-the-other-contracting-party"
abbrev consentFormSource := "bgb.2291.2.1.consent-needs-notarial-recording"
abbrev irrevocableSource := "bgb.2291.2.1.consent-is-irrevocable"
abbrev jointSource := "bgb.2292.1.spouses-or-life-partners-can-rescind-with-a-joint-will"

private def fact (source label : String) (e : Evidence) : Guard := .fact label e [source]
private def gap (source label : String) : Guard := fact source label .unknown
private def emit (id subject outcome source : String) (guard : Guard) (t : Option Tick := none) : Branch String :=
  ⟨id,[source],subject,outcome,guard,if guard.established then t else none⟩

inductive Target where
  | wholeContract (mutualIntentIncludesTheEntireAgreement : Evidence)
  | oneDisposition (disposition : InheritanceContractDispositions.Disposition) (intentRefersToTheExactDisposition : Evidence)
  | unknown | disputed
  deriving Repr

def Target.identified (target : Target) (c : ReviewedContract) : Guard :=
  match target with
  | .wholeContract scope => fact contractSource "Der neue Aufhebungswille erfasst genau den gesamten bezeichneten Erbvertrag" scope
  | .oneDisposition d scope => .all [d.contractual c contractSource,
      fact contractSource "Der neue Aufhebungswille erfasst genau die bezeichnete einzelne vertragsmäßige Verfügung" scope]
  | .unknown => gap contractSource "Aufhebungswille und Umfang in Bezug auf den ursprünglichen Erbvertrag sind bestimmt"
  | .disputed => fact contractSource "Gegenstand oder Reichweite des Aufhebungsvertrags sind streitig" .disputed

def Target.description : Target → String
  | .wholeContract _ => "gesamter Vertrag"
  | .oneDisposition d _ => d.clause
  | _ => "noch offener Umfang"

inductive LifeEvidence where
  | lives (person : String) (atExecution : Tick) (proved : Evidence)
  | death (person : String) (occurred : Occurrence)
  | unknown | disputed
  deriving Repr

def LifeEvidence.isAlive (life : LifeEvidence) (person : String) (original new : Contract) : Guard :=
  match life with
  | .lives key reference e =>
    if key == person && reference == new.concluded.atTime then
      fact deathSource "Die konkret beteiligte Person lebte zum Abschluss des Aufhebungsvertrags" e
    else gap deathSource "Lebensdaten sind der ursprünglichen Vertragspartei zum neuen Abschluss zugeordnet"
  | .death key d =>
    if key != person || d.name.isEmpty then gap deathSource "Todesfall ist der ursprünglichen Vertragspartei zugeordnet"
    else if d.established == .yes && d.atTime ≤ new.asOf then .all [
      d.observed new.asOf "Der Tod dieser ursprünglichen Vertragspartei ist belegt" [deathSource],
      if d.name == new.concluded.name || d.name == original.concluded.name || d.atTime < original.concluded.atTime then
        fact deathSource "Die Belege zur ursprünglichen Vertragspartei widersprechen sich bei Zeitfolge oder Kennung" .disputed
      else strictlyAfter d.atTime new.concluded.atTime deathSource]
    else fact deathSource "Zeitlich zugeordneter Tod der ursprünglichen Vertragspartei ist tatsächlich belegt"
      (if d.established == .disputed then .disputed else .unknown)
  | .unknown => gap deathSource "Leben der ursprünglichen Vertragspartei beim Aufhebungsvertrag ist festgestellt"
  | .disputed => fact deathSource "Der Lebensstatus der konkret beteiligten Partei bei Aufhebung ist streitig" .disputed

structure RescissionAgreement where
  original : ReviewedContract
  newAgreement : InheritanceContractFormation.Review
  target : Target
  firstLife : LifeEvidence := .unknown
  secondLife : LifeEvidence := .unknown
  exactMutualAgreementOnCancellation : Evidence := .unknown
  deriving Repr

def RescissionAgreement.newCorrespondingParty (r : RescissionAgreement) (p : Party) : Party :=
  if p.person == r.newAgreement.contract.first.person then r.newAgreement.contract.first else r.newAgreement.contract.second

def RescissionAgreement.sameParties (r : RescissionAgreement) : Guard :=
  let old := r.original.document
  let new := r.newAgreement.contract
  let a := r.newCorrespondingParty old.first
  let b := r.newCorrespondingParty old.second
  .all [r.original.qualifies contractSource,new.bound contractSource,
    .check "Beide ursprünglichen Parteien sind im neuen Vertrag eindeutig mit ihrer rechtlichen Rolle zugeordnet"
      (old.id != new.id && old.caseId == new.caseId && old.asOf == new.asOf &&
        a.person == old.first.person && b.person == old.second.person && a.role == old.first.role && b.role == old.second.role),
    if old.concluded.name == new.concluded.name && old.concluded.established == .yes && new.concluded.established == .yes then
      fact contractSource "Ursprünglicher Erbvertrag und getrennte Aufhebungsvereinbarung tragen dieselbe Ereigniskennung" .disputed
    else .top,
    strictlyAfter new.concluded.atTime old.concluded.atTime contractSource]

def RescissionAgreement.bothLive (r : RescissionAgreement) : Guard :=
  let old := r.original.document
  let new := r.newAgreement.contract
  let roles := match r.firstLife,r.secondLife with
    | .death first a,.death second b =>
      if first == old.first.person && second == old.second.person && !a.name.isEmpty && a.name == b.name &&
          a.established == .yes && b.established == .yes && a.atTime ≤ new.asOf && b.atTime ≤ new.asOf then
        fact deathSource "Die eigenständigen Todesfälle der beiden Vertragsparteien sind unter derselben Ereigniskennung belegt" .disputed
      else .top
    | _,_ => .top
  if roles.gaps.any (·.evidence == .disputed) then .all [r.sameParties,roles]
  else .all [r.sameParties,r.firstLife.isAlive old.first.person old new,r.secondLife.isAlive old.second.person old new]

def RescissionAgreement.testatorsPersonallyAct (r : RescissionAgreement) : Guard :=
  let testatorSide (p : Party) := match p.role with
    | .testator => (r.newCorrespondingParty p).personalTestator
    | .counterpartyOnly => .top
    | .unknown => gap personalSource "Erblasserrolle und daraus folgende persönliche Mitwirkung sind geprüft"
    | .disputed => fact personalSource "Erblasserrolle in dieser Aufhebung ist streitig" .disputed
  .all [r.sameParties,testatorSide r.original.document.first,testatorSide r.original.document.second]

def RescissionAgreement.satisfies (r : RescissionAgreement) : Guard := .all [
  r.bothLive,r.target.identified r.original,r.testatorsPersonallyAct,r.newAgreement.satisfiesAllCheckedRules,
  fact contractSource "Beide Parteien haben die bezeichnete vertragliche Aufhebung in diesem Umfang rechtlich vereinbart"
    r.exactMutualAgreementOnCancellation]

def RescissionAgreement.findings (r : RescissionAgreement) : List (Branch String) :=
  let subject := r.original.document.id ++ " · " ++ r.target.description
  let happened := some r.newAgreement.contract.concluded.atTime
  [emit "2290-the-original-parties-validly-exercise-contractual-rescission-in-the-identified-scope" subject
    "Die ursprünglichen Vertragsparteien heben den konkret bezeichneten Umfang durch einen wirksamen Vertrag auf."
    contractSource r.satisfies happened,
   emit "2290-the-rescission-is-excluded-because-an-original-party-died-before-it" subject
    "Der für die Aufhebung erforderliche Vertrag zwischen den ursprünglichen lebenden Parteien ist nach dem Tod einer Partei ausgeschlossen."
    deathSource (.all [r.sameParties,.deny r.bothLive]) happened,
   emit "2290-each-affected-testator-personally-participates" subject
    "Jeder beteiligte Erblasser hat den konkreten Aufhebungsvertrag selbst geschlossen."
    personalSource r.testatorsPersonallyAct happened,
   emit "2290-the-rescission-meets-the-referenced-notarial-form" subject
    "Die konkrete Aufhebungsurkunde erfüllt den zugeordneten Formweg des § 2276."
    contractFormSource (.all [r.sameParties,r.newAgreement.form]) happened]

structure TestamentaryCancellation where
  agreement : ReviewedContract
  disposition : InheritanceContractDispositions.Disposition
  newWill : Will
  act : String
  sufficientTestamentForThisCancellation : Evidence := .unknown
  cancellationOfExactlyThisContractualDisposition : Evidence := .unknown
  deriving Repr

def TestamentaryCancellation.authorizedType (t : TestamentaryCancellation) : Guard := .all [
  t.disposition.contractual t.agreement byWillSource,
  match t.disposition.kind with
  | .legacy | .charge | .choiceOfSuccessionLaw => .top
  | .heirAppointment | .other => .bottom
  | .unknown => gap byWillSource "Ob Vermächtnis, Auflage oder Rechtswahl als Aufhebungsgegenstand vorliegt"
  | .disputed => fact byWillSource "Art der konkreten Vertragsverfügung ist streitig" .disputed]

def TestamentaryCancellation.declaration (t : TestamentaryCancellation) : Guard :=
  let c := t.agreement.document
  .all [t.authorizedType,t.newWill.guard [byWillSource],
    .check "Das spätere Testament und der bezeichnete Aufhebungsakt betreffen den Erblasser dieser konkreten Vertragsverfügung"
      (t.newWill.id != c.id && t.newWill.review.caseId == c.caseId && t.newWill.review.asOf == c.asOf &&
        t.newWill.testator == t.disposition.declarant && !t.act.isEmpty && t.act != c.concluded.name),
    (match t.newWill.executed.time with
     | some stamp => strictlyAfter stamp c.concluded.atTime byWillSource
     | none => gap byWillSource "Errichtung des späteren Testaments ist zeitlich zugeordnet"),
    fact byWillSource "Die konkrete testamentarische Erklärung ist im Übrigen rechtlich wirksam errichtet"
      t.sufficientTestamentForThisCancellation,
    fact byWillSource "Die testamentarische Aufhebung benennt gerade die betrachtete Vertragsverfügung"
      t.cancellationOfExactlyThisContractualDisposition]

structure Consent where
  agreement : String
  coveredClause : String
  revokingTestament : String
  actor : String
  given : Occurrence
  form : Form.Facts
  formAlreadyCoveredExactlyThisDeclaration : Evidence := .unknown
  legallySufficientConsentByThatSide : Evidence := .unknown
  legallySufficientIfAtOrBeforeConclusion : Evidence := .unknown
  deriving Repr

def Consent.bound (s : Consent) (t : TestamentaryCancellation) : Guard :=
  let c := t.agreement.document
  .all [t.authorizedType,
    .check "Zustimmung ist der anderen Vertragspartei, der betroffenen Klausel und dem konkreten späteren Testament zugeordnet"
      (s.agreement == c.id && s.coveredClause == t.disposition.clause && s.revokingTestament == t.newWill.id &&
        s.actor == (t.agreement.party t.disposition.author.other).person && !s.given.name.isEmpty),
    if s.given.established == .yes && (s.given.name == c.concluded.name || s.given.name == t.act) then
      fact consentSource "Die Zustimmungserklärung trägt widersprüchlich dieselbe Kennung wie ein anderer belegter Vorgang" .disputed
    else .top,
    s.given.observed c.asOf "Die zugeordnete Zustimmung ist tatsächlich erklärt" [consentSource]]

def Consent.notariallyRecorded (s : Consent) (t : TestamentaryCancellation) : Guard := .all [s.bound t,
  .check "Die notarielle Formprüfung betrifft die einseitige Zustimmungserklärung" !s.form.declarations.isContract,
  fact consentFormSource "Die Beurkundung betrifft gerade die bezeichnete Zustimmungserklärung" s.formAlreadyCoveredExactlyThisDeclaration,
  Form.notarialForm s.form]

def Consent.effective (s : Consent) (t : TestamentaryCancellation) : Guard := .all [
  s.notariallyRecorded t,
  if t.agreement.document.concluded.atTime < s.given.atTime then .top
  else fact consentSource "Die konkrete frühere oder gleichzeitig erteilte Zustimmung ist für den späteren Aufhebungsweg rechtlich eingeordnet"
    s.legallySufficientIfAtOrBeforeConclusion,
  fact consentSource "Genau diese Zustimmung erfüllt die sonstigen Wirksamkeits- und Zugangsvoraussetzungen"
    s.legallySufficientConsentByThatSide]

structure ConsentWithdrawal where
  consent : String
  actor : String
  attempted : Occurrence
  withdrawsThisConsent : Evidence := .unknown
  deriving Repr

def ConsentWithdrawal.barred (w : ConsentWithdrawal) (s : Consent) (t : TestamentaryCancellation) : Guard := .all [
  s.effective t,
  .check "Der Widerrufsversuch betrifft dieselbe abgegebene Zustimmung genau der anderen Vertragspartei"
    (!w.attempted.name.isEmpty && w.attempted.name != s.given.name && w.attempted.name != t.act &&
      w.consent == s.given.name && w.actor == s.actor),
  w.attempted.observed t.agreement.document.asOf "Konkreter Widerrufsversuch ist festgestellt" [irrevocableSource],
  strictlyAfter w.attempted.atTime s.given.atTime irrevocableSource,
  fact irrevocableSource "Die konkrete Erklärung versucht die zugeordnete Zustimmung zu widerrufen" w.withdrawsThisConsent]

def TestamentaryCancellation.effect (t : TestamentaryCancellation) (s : Option Consent) : Guard := .all [t.declaration,
  s.elim (gap consentSource "Formgerechte Zustimmung der anderen Vertragspartei ist festgestellt") (·.effective t)]

def TestamentaryCancellation.findings (t : TestamentaryCancellation) (s : Option Consent) (w : Option ConsentWithdrawal := none) : List (Branch String) :=
  let subject := t.agreement.document.id ++ " · " ++ t.disposition.clause
  [emit "2291-identified-type-can-be-cancelled-by-this-testamentary-declaration" subject
    "Die Testamentserklärung bezeichnet ein vertragsmäßiges Vermächtnis, eine Auflage oder eine Rechtswahl als Aufhebungsgegenstand."
    byWillSource t.declaration t.newWill.executed.time,
   emit "2291-specific-consent-is-notarially-recorded" subject
    "Die konkrete Zustimmung der anderen Vertragspartei erfüllt die erforderliche notarielle Form."
    consentFormSource (s.elim (.all [t.authorizedType,gap consentFormSource "Notariell beurkundete Zustimmung ist zugeordnet"])
      (·.notariallyRecorded t)) (s.map (·.given.atTime)),
   emit "2291-contractual-disposition-cancelled-by-will-with-effective-consent" subject
    "Das Testament hebt die bezeichnete vertragsmäßige Verfügung mit wirksamer Zustimmung der anderen Vertragspartei auf."
    consentSource (t.effect s),
   emit "2291-the-identifiable-effective-consent-is-irrevocable" subject
    "Die konkret zugeordnete wirksame Zustimmung ist unwiderruflich."
    irrevocableSource (s.elim (.all [t.authorizedType,gap irrevocableSource "Wirksame Zustimmung ist dem Sachverhalt zugeordnet"])
      (·.effective t)) (s.map (·.given.atTime)),
   emit "2291-attempted-withdrawal-of-the-specific-consent-is-barred" subject
    "Der festgestellte Widerrufsversuch kann die bereits wirksam erklärte Zustimmung nicht entziehen."
    irrevocableSource (match s,w with
      | some approved,some later => later.barred approved t
      | _,_ => .all [t.authorizedType,gap irrevocableSource "Der spätere Versuch eines Widerrufs dieser Zustimmung ist festgestellt"])
      (w.map (·.attempted.atTime))]

inductive FormerRelationship where
  | spouses (relationshipAtContractExecution : Evidence)
  | registeredLifePartners (relationshipAtContractExecution : Evidence)
  | other | unknown | disputed
  deriving Repr

def FormerRelationship.qualifies : FormerRelationship → Guard
  | .spouses e | .registeredLifePartners e => fact jointSource "Der konkrete Erbvertrag wurde zwischen genau diesen Ehegatten oder Lebenspartnern geschlossen" e
  | .other => .bottom
  | .unknown => gap jointSource "Rechtsbeziehung zwischen beiden Personen beim konkreten Erbvertrag ist eingeordnet"
  | .disputed => fact jointSource "Rechtsbeziehung zwischen den ursprünglichen Vertragsparteien ist streitig" .disputed

inductive JointExecutionReview where
  | handwritten (r : JointTestamentForms.JointHandwritten)
  | emergency (r : JointTestamentForms.JointEmergency)
  | separatelyAssessed (will : String) (legallySufficientFormAndCapacityForBoth : Evidence)
  | unknown | disputed
  deriving Repr

def JointExecutionReview.covers (r : JointExecutionReview) (instrument : JointInstrument) : Guard :=
  let same (other : JointInstrument) := Guard.all [
    instrument.sameSubmission other.first.will instrument.first jointSource,
    instrument.sameSubmission other.second.will instrument.second jointSource,
    .check "Beide Errichtungsnachweise beziehen sich auf dieselbe bezeichnete Beziehung" (other.relation == instrument.relation)]
  match r with
  | .handwritten form => .all [same form.joint,form.sufficient]
  | .emergency form => .all [same form.joint,form.sufficient]
  | .separatelyAssessed name result => .all [
      .check "Der ergänzende Errichtungsbefund gehört zur bezeichneten gemeinschaftlichen Urkunde" (name == instrument.subject),
      fact jointSource "Testierfähigkeit und einschlägige Form beider persönlichen Beiträge sind für diese Urkunde geprüft" result]
  | .unknown => gap jointSource "Testierfähigkeit und Form beider Beiträge zu diesem gemeinschaftlichen Testament sind geklärt"
  | .disputed => fact jointSource "Form oder Testierfähigkeit zur bezeichneten gemeinschaftlichen Errichtung ist streitig" .disputed

structure JointCancellation where
  agreement : ReviewedContract
  originalRelationship : FormerRelationship
  will : JointInstrument
  act : String
  withdrawsThisSameContract : Evidence := .unknown
  separateExecutionReview : JointExecutionReview := .unknown
  deriving Repr

def JointCancellation.applies (j : JointCancellation) : Guard :=
  let c := j.agreement.document
  let a := j.will.first.will
  let b := j.will.second.will
  .all [j.agreement.qualifies jointSource,j.originalRelationship.qualifies,j.will.qualified jointSource,
    j.separateExecutionReview.covers j.will,
    .check "Das spätere persönliche gemeinschaftliche Testament stammt von genau den beiden ursprünglichen Vertragsparteien"
      (((c.first.person == a.testator && c.second.person == b.testator) ||
        (c.second.person == a.testator && c.first.person == b.testator)) && a.id != c.id &&
        a.review.caseId == c.caseId && a.review.asOf == c.asOf && !j.act.isEmpty && j.act != c.concluded.name),
    (match a.executed.time,b.executed.time with
     | some first,some second => strictlyAfter (min first second) c.concluded.atTime jointSource
     | _,_ => gap jointSource "Beide persönlichen Errichtungsbeiträge sind als spätere Erklärungen festgestellt"),
    fact jointSource "Die gemeinsam errichtete und gesetzlich eingeordnete Aufhebungsanordnung bezieht sich gerade auf diesen Erbvertrag"
      j.withdrawsThisSameContract]

def JointCancellation.finding (j : JointCancellation) : Branch String :=
  emit "2292-the-same-spouses-or-life-partners-cancel-the-contract-through-their-joint-will" j.agreement.document.id
    "Die beiden ursprünglichen Parteien haben ihren konkret bezeichneten Erbvertrag durch ihr gemeinschaftliches Testament aufgehoben."
    jointSource j.applies (do let a ← j.will.first.will.executed.time; let b ← j.will.second.will.executed.time; pure (max a b))

namespace Examples

open InheritanceContractChallenge.Examples (syntheticAttempt)
open InheritanceAcceptance (Observed)
open InheritanceContractFormation (CapacityAt NotarialAppearance NotarialRecord)
open TestamentaryDesignations.Execution (Facts)

private def originalCase := (syntheticAttempt 230 270 272 950).matter
private def original : Contract := {originalCase.agreement.document with second.role := .counterpartyOnly}
private def agreement : ReviewedContract := .legallyAssessed original .yes
private def newTime : Tick := 500
private def forms (first second : Party) : InheritanceContractFormation.Review :=
  let c : Contract := ⟨"Aufhebungsvertrag K15",original.caseId,first,second,⟨"Gemeinsame Erklärung K16",newTime,.yes⟩,
    original.asOf,.yes,.yes⟩
  let appearance (p : Party) (event : String) : NotarialAppearance :=
    ⟨p.person,p.contribution.appearing,"Notarsitzung N08",⟨event,newTime,.yes⟩,.no,.no,.direct .yes⟩
  let notarial : NotarialRecord := ⟨c.id,"Notarsitzung N08","Notarin Claudia Treu","Gemeinsame Urkunde K34",
    appearance first "Erstes Erscheinen P3",appearance second "Zweites Erscheinen P4",.yes⟩
  ⟨c,some notarial,none,.yes⟩
private def renew (p : Party) : Party := {p with actorCapacity.atConclusion := newTime}
private def goal : InheritanceContractDispositions.Disposition :=
  {originalCase.disposition with clause := "Vertragsvermächtnis für Pflegedienst V7"}
private def rescission : RescissionAgreement := ⟨agreement,forms (renew original.first) (renew original.second),
  .wholeContract .yes,.lives original.first.person newTime .yes,.lives original.second.person newTime .yes,.yes⟩
private def onlyClause : RescissionAgreement := {rescission with target := .oneDisposition goal .yes}
private def replacement (p : Party) (agent : String) : Party := {
  p with
  contribution := .represented agent .yes
  actorCapacity := ⟨agent,newTime,p.actorCapacity.findings,.yes⟩
  separatelyCheckedPrincipalCapacity := some (renew p).actorCapacity }
private def otherRepresented : RescissionAgreement :=
  {rescission with newAgreement := forms (renew original.first) (replacement original.second "Hella Becker")}
private def testatorRepresented : RescissionAgreement :=
  {rescission with newAgreement := forms (replacement original.first "Klara Ebert") (renew original.second)}
private def afterDeath : RescissionAgreement :=
  {otherRepresented with secondLife := .death original.second.person ⟨"Todesurkunde D3",410,.yes⟩}
private def noForm : RescissionAgreement := {rescission with newAgreement.ordinary := none}
private def will (who : String) (name : String) (stamp : Tick) : Will :=
  ⟨⟨original.caseId,"Aufhebung bereits geschlossener Verträge",original.asOf,.yes⟩,name,who,Observed.at stamp⟩
private def single : TestamentaryCancellation := ⟨agreement,goal,will original.first.person "Späteres Testament T48" 550,
  "Eigenhändige Erklärung T48-7",.yes,.yes⟩
private def approving : Consent := ⟨original.id,goal.clause,single.newWill.id,original.second.person,
  ⟨"Notarielle Zustimmung Z3",605,.yes⟩,{jointNotarialRecording := .yes,judicialSettlement := .no},.yes,.yes,.unknown⟩
private def revokingConsent : ConsentWithdrawal := ⟨approving.given.name,approving.actor,⟨"Widerrufsversuch W57",745,.yes⟩,.yes⟩
private def follow (w : Will) : Facts := ⟨w,.yes,.personal w.testator .yes⟩
private def witnesses : JointInstrument :=
  ⟨follow (will original.first.person "Gemeinschaftliches Aufhebungstestament J15" 550),
   follow (will original.second.person "Gemeinschaftliches Aufhebungstestament J15" 610),
   "Ehe der Vertragsbeteiligten",.spouses .yes,.yes⟩
private def commonWill : JointCancellation :=
  ⟨agreement,.spouses .yes,witnesses,"Errichtung J15",.yes,.separatelyAssessed witnesses.subject .yes⟩
private def partners : JointCancellation := {
  commonWill with
  originalRelationship := .registeredLifePartners .yes
  will.couple := .registeredPartners .yes }
private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

set_option maxRecDepth 22000
set_option maxHeartbeats 54000000

theorem a_notarial_rescission_requires_the_same_living_parties_and_personal_action_of_the_testator :
    rescission.satisfies.established && onlyClause.satisfies.established && otherRepresented.satisfies.established &&
    afterDeath.satisfies.established false && noForm.satisfies.established false &&
    testatorRepresented.testatorsPersonallyAct.established false && testatorRepresented.satisfies.established false &&
    ({rescission with newAgreement.contract.second.person := "Andere Person"}.sameParties).established false &&
    openGuard ({rescission with secondLife := .unknown}.satisfies) &&
    openGuard ({rescission with secondLife := .death original.second.person ⟨"Unbestätigter Todesfall",400,.no⟩}.satisfies) &&
    disputed ({
      rescission with
      firstLife := .death original.first.person ⟨"Doppelte Todeskennung",610,.yes⟩
      secondLife := .death original.second.person ⟨"Doppelte Todeskennung",630,.yes⟩ }.satisfies) := by decide

theorem testamentary_cancellation_requires_its_exact_formal_consent_and_the_consent_remains_binding :
    (single.effect (some approving)).established && (revokingConsent.barred approving single).established &&
    openGuard (single.effect none) &&
    (({single with disposition.kind := .charge}).effect (some approving)).established &&
    (({single with disposition.kind := .choiceOfSuccessionLaw}).effect (some approving)).established &&
    (({single with disposition.kind := .heirAppointment}).effect (some approving)).established false &&
    (single.effect (some {approving with form.jointNotarialRecording := .no})).established false &&
    (single.effect (some {approving with coveredClause := "Andere Klausel"})).established false &&
    openGuard (single.effect (some {approving with given.atTime := original.concluded.atTime})) &&
    (single.effect (some {
      approving with
      given.atTime := original.concluded.atTime
      legallySufficientIfAtOrBeforeConclusion := .yes})).established := by decide

theorem bilateral_testamentary_cancellation_needs_the_same_couple_and_a_later_valid_joint_testament :
    commonWill.applies.established && partners.applies.established &&
    ({commonWill with originalRelationship := .other}.applies).established false &&
    ({commonWill with will.couple := .other}.applies).established false &&
    ({commonWill with will.second.will.testator := "Andere Eheperson"}.applies).established false &&
    ({commonWill with will.first.will.executed := Observed.at 200}.applies).established false &&
    openGuard ({commonWill with separateExecutionReview := .unknown}.applies) := by decide

private def row (id description : String) (results : List (Branch String)) : PackageCase :=
  ⟨"ICX-" ++ id,description,results,some original.asOf,[],
    ["Geprüft werden der bezeichnete Erbvertrag oder die genau benannte einzelne Vertragsverfügung im gesetzlich beschriebenen Aufhebungsweg."]⟩

def cases : List PackageCase := [
  row "WHOLE-CONTRACT" "Genau die beiden noch lebenden ursprünglichen Parteien schließen persönlich einen notariellen Vertrag über die Aufhebung des gesamten Erbvertrags."
    rescission.findings,
  row "ONLY-NAMED-CLAUSE" "Die Aufhebungsvereinbarung erfasst ausschließlich das benannte Vertragsvermächtnis."
    onlyClause.findings,
  row "OTHER-SIDE-AUTHORIZED-PROXY" "Die Erblasserin handelt persönlich. Nur die andere Vertragsseite wird bei wirksamer Vertretungsmacht vertreten."
    otherRepresented.findings,
  row "TESTATOR-PROXY" "Die Erblasserin lässt die Vertragsaufhebung durch eine Vertreterin erklären."
    testatorRepresented.findings,
  row "AFTER-DEATH" "Die ehemalige Vertreterin versucht die gleiche Vertragsaufhebung nach dem festgestellten Tod der vormals vertretenen Vertragspartei."
    afterDeath.findings,
  row "RESCISSION-NOT-NOTARIZED" "Beide leben und wollen die konkrete Aufhebung. Kein einschlägiger gesetzlicher Formweg ist erfüllt."
    noForm.findings,
  row "NOTARIAL-CONSENT-AND-LATER-WITHDRAWAL" "Die andere Vertragspartei stimmt der konkret bezeichneten Aufhebung notariell zu und versucht danach, diese Zustimmung zu widerrufen."
    (single.findings (some approving) (some revokingConsent)),
  row "LEGACY-CONSENT-OPEN" "Das spätere Testament benennt das Vertragsvermächtnis. Die Zustimmung der anderen Vertragspartei ist offen."
    (single.findings none),
  row "CHOICE-OF-LAW-CONSENT" "Mit wirksamer Zustimmung hebt die Erblasserin durch Testament die bezeichnete vertragsmäßige Rechtswahl auf."
    (({single with disposition.kind := .choiceOfSuccessionLaw}).findings (some approving)),
  row "HEIR-APPOINTMENT-OUTSIDE-2291" "Das spätere Testament versucht die Aufhebung der vertragsmäßigen Erbeinsetzung im Weg des § 2291."
    (({single with disposition.kind := .heirAppointment}).findings (some approving)),
  row "CONSENT-FORM-DEFECT" "Die Zustimmung zur Aufhebung des konkret bezeichneten Vermächtnisses wurde ohne gesetzlich erforderliche Beurkundung erklärt."
    (single.findings (some {approving with form.jointNotarialRecording := .no})),
  row "JOINT-WILL-SAME-SPOUSES" "Dieselben Ehegattinnen heben ihren Erbvertrag in einem späteren wirksamen gemeinschaftlichen Testament auf."
    [commonWill.finding],
  row "JOINT-WILL-PARTNERS" "Dieselben beiden eingetragenen Lebenspartner haben den Erbvertrag später gemeinsam testamentarisch aufgehoben."
    [partners.finding],
  row "FORM-OF-JOINT-WILL-OPEN" "Beide Ehegattinnen erklären persönlich zu diesem Erbvertrag. Form und Testierfähigkeit sind noch nicht geklärt."
    [({commonWill with separateExecutionReview := .unknown}).finding],
  row "JOINT-WILL-ORIGINAL-RELATION-ABSENT" "Das gemeinsame Testament ist wirksam, aber beim Abschluss des alten Vertrages lag weder Ehe noch Lebenspartnerschaft der Vertragsparteien vor."
    [({commonWill with originalRelationship := .other}).finding]]

end Examples

def package : Package := ⟨"inheritance-contract-cancellation",
  "Aufhebung des Erbvertrags oder einzelner Vertragsverfügungen nach §§ 2290–2292 BGB",Examples.cases⟩

end GermanLegalLean.BGB.InheritanceContractCancellation
