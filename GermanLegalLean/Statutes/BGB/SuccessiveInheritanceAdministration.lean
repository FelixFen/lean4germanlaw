import GermanLegalLean.Statutes.BGB.SuccessiveInheritanceAssets
import GermanLegalLean.Statutes.BGB.ReimbursementAndRemoval
import GermanLegalLean.Statutes.BGB.Form

namespace GermanLegalLean.BGB.SuccessiveInheritanceAdministration

open InheritanceAcceptance (Observed)
open SuccessiveInheritance (Link Matter)
open SuccessiveInheritanceAssets (Estate Asset AssetKind Consent)

private def debtNoteId := "bgb.2118.1.restricted-entry-on-demand-for-public-book-debt"
private def investmentId := "bgb.2119.1.only-ordinance-compliant-placement-of-long-term-funds"
private def ordinanceId := "bgb.240a.1.1.2.investment-references"
private def consentDutyId := "bgb.2120.1.successor-owes-consent-to-required-disposition"
private def certifyConsentId := "bgb.2120.2.publicly-authenticated-consent-on-demand"
private def consentCostsId := "bgb.2120.3.initial-heir-bears-certification-costs"
private def communicateId := "bgb.2121.1.1.inventory-communication-on-demand"
private def signatureId := "bgb.2121.1.2.dating-and-signature-of-inventory"
private def certifySignatureId := "bgb.2121.1.2.publicly-authenticate-signature-on-demand"
private def participateId := "bgb.2121.2.1.successor-may-participate-in-recording"
private def optionalOfficialId := "bgb.2121.3.1.initial-heir-may-use-competent-official"
private def requiredOfficialId := "bgb.2121.3.1.official-inventory-required-on-demand"
private def inventoryCostsId := "bgb.2121.4.1.costs-of-recording-and-certification-borne-by-estate"
private def expertFirstId := "bgb.2122.1.initial-heir-may-commission-expert-at-own-expense"
private def expertLaterId := "bgb.2122.2.successive-heir-may-commission-expert-at-own-expense"
private def planId := "bgb.2123.1.1.both-heirs-may-demand-forest-management-plan"
private def revisionId := "bgb.2123.1.2.revision-on-substantial-change"
private def planCostsId := "bgb.2123.1.3.management-plan-costs-borne-by-estate"
private def miningId := "bgb.2123.2.1.corresponding-rules-for-mines-and-extraction-facilities"
private def ordinaryCostId := "bgb.2124.1.1.ordinary-preservation-costs-borne-by-initial-heir"
private def extraordinaryEstateId := "bgb.2124.2.1.necessary-other-preservation-expenses-from-estate"
private def extraordinaryOwnId := "bgb.2124.2.2.reimbursement-on-successive-fall-for-own-funds"
private def managementReimbursementId := "bgb.2125.1.1.reimbursement-for-other-expenditure-under-management-rules"
private def removeId := "bgb.2125.2.1.initial-heir-may-remove-installed-fixture"
private def releaseId := "bgb.2136.1.testamentary-exemption-for-specified-limits-reference"
private def surrenderedExpenseId := "bgb.2138.1.2.no-expense-reimbursement-for-exempt-items-reference"
private def mandateCostId := "bgb.670.1.necessary-expenses-reference-for-successive-inheritance"
private def willOverrideId := "bgb.679.1.public-duty-or-support-exception-reference-for-successive-inheritance"
private def authorisedManagementId := "bgb.683.1.interest-and-intent-management-reference-for-successive-inheritance"
private def withoutAuthorisationId := "bgb.684.1.unjust-enrichment-reference-for-successive-inheritance"
private def ratificationId := "bgb.684.2.ratified-management-reference-for-successive-inheritance"
private def gratuitousId := "bgb.685.1.1.no-reimbursement-intent-reference-for-successive-inheritance"

private def fact (label : String) (value : Evidence) (refs : List String) : Guard := .fact label value refs
private def gap (label : String) (refs : List String) (value : Evidence := .unknown) : Guard :=
  fact label (if value == .disputed then .disputed else .unknown) refs
private def before (early late : Option Tick) (label : String) (refs : List String) : Guard :=
  match early, late with
  | some a, some b => if a == b then gap (label ++ " · Reihenfolge an gemeinsamer Zeitmarke ist geklärt") refs
      else .check s!"{label}, t={a} < t={b}" (a < b)
  | _, _ => gap label refs
private def emit (id subject outcome : String) (refs : List String) (guard : Guard)
    (time : Option Tick := none) : Branch String := ⟨id, refs, subject, outcome, guard, if guard.established then time else none⟩

inductive Purpose where
  | bookNote | publiclyCertifyConsent | communicateInventory | certifyInventorySignature | participateInInventory
  | officialInventory | startPlan | revisePlan
  deriving Repr, BEq

inductive Party where
  | initial | successive
  deriving Repr, BEq

def Party.person (p : Party) (e : Estate) := match p with
  | .initial => e.holder
  | .successive => e.position.nominee

def Party.counterpart : Party → Party
  | .initial => .successive
  | .successive => .initial

structure Demand where
  link : Link
  id : String
  purpose : Purpose
  subject : String
  requester : String
  addressee : String
  received : Observed := {}
  qualified : Evidence := .unknown
  deriving Repr

def Demand.proper (file : Option Demand) (e : Estate) (p : Purpose) (subject : String) (actor : Party)
    (atTime : Tick) (refs : List String) : Guard :=
  match file with
  | some r =>
    if r.link == e.matter.link && r.purpose == p && r.subject == subject &&
        r.requester == actor.person e && r.addressee == actor.counterpart.person e then
      .all [.check "Das konkrete Verlangen ist bezeichnet" !r.id.isEmpty,
        e.stage r.received refs,
        r.received.byTime "Das Verlangen ist der richtigen Stelle im maßgeblichen Prüfintervall zugegangen" atTime refs,
        fact "Es handelt sich um das rechtlich wirksame Verlangen im betroffenen sachlichen Umfang" r.qualified refs]
    else gap "Verlangen gehört zu dem bezeichneten Gegenstand, Regelzweig und zu den richtigen Beteiligten" refs
  | none => gap "Ein wirksames Verlangen zu dieser konkreten Frage ist geprüft" refs

inductive ReleaseArea where
  | preexistingPublicDebt | lastingInvestment | managementPlan
  deriving Repr, BEq

structure Release where
  link : Link
  initial : String
  area : ReleaseArea
  subject : String
  atTime : Tick
  established : Evidence := .unknown
  deriving Repr

def Release.within (file : Option Release) (e : Estate) (area : ReleaseArea) (id : String) (t : Tick) : Guard :=
  match file with
  | some r =>
    if r.link == e.matter.link && r.initial == e.holder && r.area == area && r.subject == id && r.atTime == t then
      fact "Befreiung ist für den konkreten Vorerben, die bezeichnete Pflicht und den maßgeblichen Zeitpunkt rechtlich geprüft"
        r.established [releaseId]
    else gap "Befreiungsakte ist dem Vorerben und genau diesem Pflichten- und Zeitbezug zugeordnet" [releaseId] r.established
  | none => gap "Befreiung gerade von der konkret untersuchten Pflicht ist geprüft" [releaseId]

structure Certification where
  link : Link
  document : String
  declarant : String
  event : Observed := {}
  form : Form.Facts := {}
  coversRequiredSignatureOrDeclaration : Evidence := .unknown
  deriving Repr

def Certification.covers (c : Certification) (e : Estate) (id person : String) (atTime : Tick)
    (refs : List String) : Guard :=
  if c.link == e.matter.link && c.document == id && c.declarant == person then
    .all [c.event.byTime "Die für diesen Gegenstand einschlägige Form ist tatsächlich hergestellt" atTime refs,
      .check "Formakte betrifft die bezeichnete einzelne Erklärung" (!c.form.declarations.isContract),
      Form.authenticationForm c.form,
      fact "Formnachweis umfasst die genau bezeichnete Erklärung oder vorgeschriebene Unterzeichnung"
        c.coversRequiredSignatureOrDeclaration refs]
  else gap "Formnachweis gehört zur konkreten Erklärung, unterzeichnenden Person und Nachlassakte" refs

namespace BookDebt

inductive PublicIssuer where
  | federation (id : String) | state (id : String) | other | unclear | disputed
  deriving Repr

structure Notation where
  link : Link
  debt : String
  register : String
  holder : String
  successor : String
  entered : Observed := {}
  effectiveExitRestriction : Evidence := .unknown
  stillEffective : Evidence := .unknown
  deriving Repr

structure Facts where
  estate : Estate
  debt : Asset
  issuer : PublicIssuer
  publicDebtBook : String
  atTime : Tick
  isBookDebtForThisIssuer : Evidence := .unknown
  demand : Option Demand := none
  exemption : Option Release := none
  entry : Option Notation := none
  notationDossierComplete : Evidence := .unknown
  deriving Repr

def Facts.scope (f : Facts) : Guard :=
  let refs := [debtNoteId]
  .all [f.estate.atAct f.atTime refs, f.debt.membership f.estate.matter (some f.atTime) refs,
    .check "Konkretes Schuldbuch ist bezeichnet" !f.publicDebtBook.isEmpty,
    match f.issuer with
    | .federation id | .state id =>
      match f.debt.kind with
      | .claim party => .check "Buchforderung bezeichnet denselben ausstellenden Bund oder dasselbe Land" (!id.isEmpty && party == id)
      | .unclear => gap "Nachlassposition ist eine konkrete Forderung gegen den öffentlichen Aussteller" refs
      | .disputed => fact "Rechtsnatur der konkret bezeichneten Buchposition ist streitig" .disputed refs
      | _ => .bottom
    | .other => .bottom
    | .unclear => gap "Buchschuldner ist als Bund oder bestimmtes Land eingeordnet" refs
    | .disputed => fact "Art und Identität des Buchschuldners sind streitig" .disputed refs,
    fact "Untersucht wird die bestehende Buchforderung im konkret bezeichneten Schuldbuch" f.isBookDebtForThisIssuer refs]

def Facts.obligation (f : Facts) : Guard := .all [f.scope,
  Demand.proper f.demand f.estate .bookNote f.debt.id .successive f.atTime [debtNoteId],
  .deny (Release.within f.exemption f.estate .preexistingPublicDebt f.debt.id f.atTime)]

def Facts.recorded (f : Facts) : Guard :=
  let refs := [debtNoteId]
  match f.entry with
  | some r =>
    if r.link == f.estate.matter.link && r.debt == f.debt.id && r.register == f.publicDebtBook &&
        r.holder == f.estate.holder && r.successor == f.estate.position.nominee then
      .all [f.scope, r.entered.byTime "Der Vermerk wurde im Schuldbuch tatsächlich eingetragen" f.atTime refs,
        fact "Der Vermerk bindet Verfügungen über diese konkrete Forderung an die Zustimmung des richtigen Nacherben"
          r.effectiveExitRestriction refs,
        fact "Die Eintragung ist zum Bewertungszeitpunkt wirksam" r.stillEffective refs]
    else gap "Vermerk und Rechtsposition sind demselben Schuldbuch und denselben Erben zugeordnet" refs
  | none => if f.notationDossierComplete == .yes then .bottom else gap "Der aktuelle Schuldbuchstand ist für diese Forderung vollständig geprüft"
      refs f.notationDossierComplete

def Facts.findings (f : Facts) : List (Branch String) := [
  emit "2118-notation-obligation" f.debt.id
    "Der Vorerbe hat auf das wirksame Verlangen die gesetzliche Zustimmungsbindung im bezeichneten Schuldbuch vermerken zu lassen."
    [debtNoteId] f.obligation (f.demand.bind (·.received.time)),
  emit "2118-binding-notation-still-due" f.debt.id
    "Die nachgewiesene Pflicht zur Eintragung des Vermerks bleibt zu erfüllen."
    [debtNoteId] (.all [f.obligation, .deny f.recorded]) (some f.atTime),
  emit "2118-binding-notation-in-force" f.debt.id
    "Die konkrete Schuldbuchposition ist mit der zugeordneten Zustimmungsbindung wirksam vermerkt."
    [debtNoteId] f.recorded (f.entry.bind (·.entered.time))]

end BookDebt

namespace Investment

structure Ordinance where
  link : Link
  fund : String
  investment : String
  textId : String
  checkedAt : Tick
  applicableOrdinanceFor2119 : Evidence := .unknown
  conforms : Evidence := .unknown
  deriving Repr

structure Facts where
  estate : Estate
  funds : Asset
  decision : String
  consideredAt : Tick
  areMoney : Evidence := .unknown
  properManagementRequiresLastingInvestment : Evidence := .unknown
  release : Option Release := none
  ordinance : Option Ordinance := none
  deriving Repr

def Facts.binding (f : Facts) : Guard :=
  let refs := [investmentId, ordinanceId]
  .all [f.estate.atAct f.consideredAt refs, f.funds.membership f.estate.matter (some f.consideredAt) refs,
    .check "Die einzelne Anlageentscheidung zu diesen Mitteln ist bezeichnet" !f.decision.isEmpty,
    fact "Diese Nachlassmittel sind Geld" f.areMoney refs,
    fact "Nach ordnungsmäßiger Wirtschaft ist gerade dieses Geld dauernd anzulegen"
      f.properManagementRequiresLastingInvestment refs,
    .deny (Release.within f.release f.estate .lastingInvestment f.decision f.consideredAt)]

def Facts.compliance (f : Facts) (positive : Bool) : Guard :=
  let refs := [investmentId, ordinanceId]
  match f.ordinance with
  | some r =>
    if r.link == f.estate.matter.link && r.fund == f.funds.id && r.investment == f.decision &&
        r.checkedAt == f.consideredAt && !r.textId.isEmpty && r.applicableOrdinanceFor2119 == .yes then
      let criteria := fact "Die bezeichnete Anlage entspricht der tatsächlich einschlägigen Verordnung" r.conforms refs
      if positive then criteria else .deny criteria
    else gap "Eine konkret bezeichnete und hier anzuwendende Rechtsverordnung nach § 240a ist für diese Anlage belegt"
      refs r.applicableOrdinanceFor2119
  | none => gap "Erlass, anwendbarer Text und Kriterien einer Rechtsverordnung nach § 240a sind geklärt" refs

def Facts.findings (f : Facts) : List (Branch String) :=
  let refs := [investmentId, ordinanceId]
  [emit "2119-statutory-investment-restriction-applies" f.funds.id
     "Für die Anlage dieser dauernd anzulegenden Geldmittel gilt die Bindung an die nach § 240a einschlägige Rechtsverordnung."
     refs f.binding (some f.consideredAt),
   emit "2119-verified-conformity-with-identified-ordinance" f.funds.id
     "Die konkrete Anlage entspricht innerhalb des § 2119 der ausdrücklich zugeordneten Rechtsverordnung."
     refs (.all [f.binding, f.compliance true]) (some f.consideredAt),
   emit "2119-investment-conflicts-with-identified-ordinance" f.funds.id
     "Die konkrete Anlage verletzt nach belegter Verordnungsprüfung die gesetzliche Anlagebindung."
     refs (.all [f.binding, f.compliance false]) (some f.consideredAt)]

end Investment

namespace RequiredDisposition

inductive Limitation where
  | registeredAssetUnder2113 (established : Evidence)
  | giftUnder2113 (established : Evidence)
  | securedCapitalUnder2114 (established : Evidence)
  | depositedPaperUnder2116 (established : Evidence)
  | securedPaperUnder2117 (established : Evidence)
  | publicBookDebtUnder2118 (established : Evidence)
  | otherLegallyEstablished (source : String) (established : Evidence)
  | abilityEstablished | unclear | disputed
  deriving Repr

def Limitation.checked (r : Limitation) : Guard :=
  let why := "Der Vorerbe kann diese Verfügung gerade im geprüften Ausschnitt nicht mit Wirkung gegen den Nacherben vornehmen"
  let refs := [consentDutyId]
  match r with
  | .registeredAssetUnder2113 known => fact why known ("bgb.2113.1.1.registered-asset-disposition-ineffective-on-successive-fall" :: refs)
  | .giftUnder2113 known => fact why known ("bgb.2113.2.1.gratuitous-disposition-or-gift-promise" :: refs)
  | .securedCapitalUnder2114 known => fact why known ("bgb.2114.2.payment-of-capital-after-presenting-consent" :: refs)
  | .depositedPaperUnder2116 known => fact why known ("bgb.2116.2.1.consent-for-disposal-of-deposited-securities" :: refs)
  | .securedPaperUnder2117 known => fact why known ("bgb.2117.1.restricted-registration-in-initial-heirs-name" :: refs)
  | .publicBookDebtUnder2118 known => fact why known (debtNoteId :: refs)
  | .otherLegallyEstablished source known => .all [.check "Rechtsgrund des Hindernisses ist benannt" !source.isEmpty,
      fact (why ++ " gemäß " ++ source) known refs]
  | .abilityEstablished => .bottom
  | .unclear => gap "Rechtliche Möglichkeit der gerade betrachteten Verfügung gegenüber dem Nacherben ist geprüft" refs
  | .disputed => fact "Rechtswirkung gegenüber dem Nacherben ist umstritten" .disputed refs

inductive ManagementBasis where
  | dischargingEstateLiability (debt : String) (estateLiability : Evidence)
  | otherManagement (purpose : String)
  | unclear | disputed
  deriving Repr

def ManagementBasis.checked (basis : ManagementBasis) : Guard :=
  let refs := [consentDutyId]
  match basis with
  | .dischargingEstateLiability id verified => .all [.check "Konkret zu berichtigende Nachlassverbindlichkeit ist bezeichnet" !id.isEmpty,
      fact "Gerade diese zu berichtigende Verbindlichkeit ist eine Nachlassverbindlichkeit" verified refs]
  | .otherManagement purpose => .check "Konkreter Verwaltungszweck ist bezeichnet" !purpose.isEmpty
  | .unclear => gap "Der Zweck der konkreten Verfügung für die Nachlassverwaltung ist geklärt" refs
  | .disputed => fact "Der Zweck der konkreten Verfügung für die Nachlassverwaltung ist umstritten" .disputed refs

structure DeliveredConsent where
  consent : Consent
  signing : Observed
  receivedBy : String
  deriving Repr

structure Facts where
  estate : Estate
  property : Asset
  disposition : String
  decisionAt : Tick
  basis : ManagementBasis
  neededForProperManagement : Evidence := .unknown
  limitation : Limitation := .unclear
  formDemand : Option Demand := none
  declaration : Option DeliveredConsent := none
  certification : Option Certification := none
  deriving Repr

def Facts.owes (f : Facts) : Guard := .all [
  f.estate.atAct f.decisionAt [consentDutyId], f.property.membership f.estate.matter (some f.decisionAt) [consentDutyId],
  .check "Verfügung über die zugeordnete Nachlassposition ist als einzelner Vorgang bezeichnet" !f.disposition.isEmpty,
  f.basis.checked, fact "Genau diese Verfügung ist im geprüften Umfang zur ordnungsmäßigen Verwaltung erforderlich"
    f.neededForProperManagement [consentDutyId], f.limitation.checked]

def Facts.publicFormOwed (f : Facts) : Guard := .all [f.owes,
  Demand.proper f.formDemand f.estate .publiclyCertifyConsent f.disposition .initial f.decisionAt [certifyConsentId]]

def Facts.certifiedConsent (f : Facts) : Guard :=
  let refs := [certifyConsentId]
  match f.declaration, f.certification with
  | some r, some c => let d := r.consent; .all [
      .check "Erklärte Einwilligung stammt vom zugeordneten Nacherben und betrifft die konkrete Verfügung in dieser Sache"
        (d.link == f.estate.matter.link && d.identifier == f.disposition && d.asset == f.property.id &&
          d.actor == f.estate.position.nominee && r.receivedBy == f.estate.holder),
      r.signing.byTime "Erklärung zum konkreten Umfang ist tatsächlich erstellt" f.decisionAt refs,
      d.event.byTime "Einwilligung liegt dem Berechtigten vor" f.decisionAt refs,
      fact "Einwilligung erfasst die konkrete Verfügung rechtlich" d.qualifiesInThisScope refs,
      fact "Einwilligung besteht im geprüften Umfang fort" d.survivesRevocation refs,
      c.covers f.estate f.disposition d.actor f.decisionAt refs,
      match r.signing.time, c.event.time, d.event.time with
      | some signed, some certified, some delivered =>
        .check "Die konkret unterzeichnete Erklärung ist vor oder bei der belegten Übermittlung öffentlich beglaubigt"
          (signed ≤ certified && certified ≤ delivered)
      | _, _, _ => gap "Erklärung und zugeordneter Formnachweis sind datiert" refs]
  | _, _ => gap "Tatsächlich erklärte Einwilligung und zugehöriger Formnachweis sind gesondert geprüft" refs

def Facts.findings (f : Facts) : List (Branch String) :=
  [emit "2120-successive-heir-owes-consent-for-required-disposition" f.disposition
    "Der Nacherbe schuldet dem Vorerben die Einwilligung zur konkret erforderlichen Verfügung."
    [consentDutyId] f.owes (some f.decisionAt),
   emit "2120-certification-of-consent-owed-on-demand" f.disposition
    "Der Nacherbe muss auf das wirksame Verlangen die zugeordnete Einwilligung in öffentlich beglaubigter Form erklären."
    [certifyConsentId] f.publicFormOwed (f.formDemand.bind (·.received.time)),
   emit "2120-consent-in-required-public-form-proved" f.disposition
    "Zur bezeichneten erforderlichen Verfügung liegen die zugeordnete Einwilligung und die verlangte Form vor."
    [certifyConsentId] (.all [f.publicFormOwed, f.certifiedConsent]) (f.certification.bind (·.event.time)),
   emit "2120-costs-of-required-certification-borne-by-initial-heir" f.disposition
    "Die Kosten der im festgestellten Umfang verlangten Beglaubigung fallen dem Vorerben zur Last."
    [consentCostsId, certifyConsentId] f.publicFormOwed (f.formDemand.bind (·.received.time))]

end RequiredDisposition

namespace Inventory

inductive Recorder where
  | initialHeir
  | authority (name : String) (competent : Evidence)
  | official (name : String) (competent : Evidence)
  | notary (name : String) (competent : Evidence)
  | unclear | disputed
  deriving Repr

def Recorder.qualification (r : Recorder) : Guard := match r with
  | .authority name qualified | .official name qualified | .notary name qualified =>
    .all [.check "Aufnehmende Stelle oder Amtsperson ist bezeichnet" !name.isEmpty,
      fact "Die bezeichnete Behörde, der Beamte oder Notar ist für diese Aufnahme zuständig" qualified [optionalOfficialId, requiredOfficialId]]
  | .initialHeir => .bottom
  | .unclear => gap "Amtliche oder notarielle Aufnahme ist bezüglich der Zuständigkeit geprüft" [requiredOfficialId]
  | .disputed => fact "Art der Aufnahme oder Zuständigkeit der aufnehmenden Stelle ist streitig" .disputed [requiredOfficialId]

structure Record where
  link : Link
  id : String
  recorder : Recorder
  compiled : Observed := {}
  specifiedDayOfRecording : Evidence := .unknown
  completeEstateObjectsAtRecording : Evidence := .unknown
  deriving Repr

structure Signature where
  link : Link
  inventory : String
  signer : String
  signed : Observed := {}
  coversRecordedInventory : Evidence := .unknown
  certification : Option Certification := none
  deriving Repr

structure Communication where
  link : Link
  inventory : String
  sender : String
  receivedBy : String
  received : Observed := {}
  transmittedEnforceableInventory : Evidence := .unknown
  deriving Repr

structure Participation where
  link : Link
  inventory : String
  participant : String
  atRecording : Observed := {}
  properlyInvolved : Evidence := .unknown
  deriving Repr

inductive CostKind where
  | recording | authentication | other | unclear | disputed
  deriving Repr

structure Cost where
  link : Link
  inventory : String
  kind : CostKind
  item : String
  charged : Observed := {}
  legallyAttributable : Evidence := .unknown
  deriving Repr

structure Facts where
  estate : Estate
  inventory : String
  asOf : Tick
  communicationDemand : Option Demand := none
  certificationDemand : Option Demand := none
  participationDemand : Option Demand := none
  officialDemand : Option Demand := none
  draft : Option Record := none
  signature : Option Signature := none
  delivered : Option Communication := none
  participation : Option Participation := none
  expense : Option Cost := none
  deriving Repr

def Facts.scope (f : Facts) (refs : List String) : Guard := .all [f.estate.atAct f.asOf refs,
  .check "Das geforderte Verzeichnis ist für diesen Nachlass konkret bezeichnet" !f.inventory.isEmpty]

def Facts.demand (f : Facts) (record : Option Demand) (purpose : Purpose) (refs : List String) : Guard := .all [
  f.scope refs, Demand.proper record f.estate purpose f.inventory .successive f.asOf refs]

def Facts.prepared (f : Facts) : Guard :=
  let refs := [communicateId]
  match f.draft with
  | some d => .all [.check "Die Aufnahme betrifft dasselbe Nachlassverzeichnis" (d.link == f.estate.matter.link && d.id == f.inventory),
      f.estate.stage d.compiled refs,
      d.compiled.byTime "Das bezeichnete Verzeichnis wurde tatsächlich aufgenommen" f.asOf refs]
  | none => gap "Eine konkrete Aufnahme des Verzeichnisses ist geprüft" refs

def Facts.datedAndSigned (f : Facts) : Guard :=
  let refs := [signatureId]
  match f.draft, f.signature with
  | some d, some s => .all [f.prepared,
      .check "Unterzeichnung stammt vom richtigen Vorerben und erfasst diese Verzeichnisfassung"
        (s.link == f.estate.matter.link && s.inventory == f.inventory && s.signer == f.estate.holder),
      fact "Das Verzeichnis enthält die rechtlich richtige Angabe des Tages seiner Aufnahme" d.specifiedDayOfRecording refs,
      s.signed.byTime "Vorerbe hat das bezeichnete Verzeichnis tatsächlich unterzeichnet" f.asOf refs,
      fact "Die Unterschrift deckt die ausgewiesene Fassung des aufgenommenen Verzeichnisses" s.coversRecordedInventory refs,
      match d.compiled.time, s.signed.time with
      | some atRecording, some signed => .check "Die Unterzeichnung bezieht sich auf die fertige Aufnahme" (atRecording ≤ signed)
      | _, _ => gap "Aufnahme und Unterzeichnung gehören zum genau bezeichneten Dokument" refs]
  | _, _ => gap "Aufnahme, Tagesangabe und Unterzeichnung des Verzeichnisses sind geprüft" refs

def Facts.authenticated (f : Facts) : Guard :=
  let refs := [certifySignatureId]
  match f.signature, f.signature.bind (·.certification) with
  | some s, some c => .all [f.datedAndSigned, c.covers f.estate f.inventory f.estate.holder f.asOf refs,
      match s.signed.time, c.event.time with
      | some signed, some certified => .check "Die Beglaubigung erfasst die bereits hergestellte Unterzeichnung" (signed ≤ certified)
      | _, _ => gap "Unterzeichnung und ihre Beglaubigung gehören zu derselben Aufnahme" refs]
  | _, _ => gap "Öffentliche Beglaubigung der bezeichneten Unterschrift ist geprüft" refs

def Facts.properlyCommunicated (f : Facts) : Guard :=
  let refs := [communicateId, signatureId]
  match f.draft, f.signature, f.delivered with
  | some d, some s, some v => .all [f.datedAndSigned,
      .check "Das konkret bezeichnete Verzeichnis ist vom Vorerben dem richtigen Nacherben mitgeteilt worden"
        (v.link == f.estate.matter.link && v.inventory == f.inventory && v.sender == f.estate.holder && v.receivedBy == f.estate.position.nominee),
      fact "Verzeichnis erfasst den zu diesem Aufnahmezeitpunkt rechtlich maßgeblichen Nachlassbestand"
        d.completeEstateObjectsAtRecording refs,
      v.received.byTime "Das zugeordnete Verzeichnis ist dem Nacherben tatsächlich mitgeteilt worden" f.asOf refs,
      fact "Die Mitteilung enthält das vollständig datierte und unterzeichnete Verzeichnis in dieser Fassung"
        v.transmittedEnforceableInventory refs,
      match s.signed.time, v.received.time with
      | some signing, some received => .check "Die mitgeteilte Fassung war bei der Mitteilung bereits unterzeichnet" (signing ≤ received)
      | _, _ => gap "Unterzeichnung und Mitteilung der Verzeichnisfassung sind im Zeitverlauf zugeordnet" refs]
  | _, _, _ => gap "Mitteilung eines vollständigen zugeordneten Verzeichnisses ist geprüft" refs

def Facts.joined (f : Facts) : Guard :=
  let refs := [participateId]
  match f.draft, f.participation with
  | some d, some p => .all [f.prepared,
      .check "Teilnahme betrifft genau die Aufnahme des Verzeichnisses und den berechtigten Nacherben"
        (p.link == f.estate.matter.link && p.inventory == f.inventory && p.participant == f.estate.position.nominee),
      p.atRecording.byTime "Zuziehung zur Aufnahme ist als tatsächlicher Vorgang festgehalten" f.asOf refs,
      fact "Die dokumentierte Teilnahme betrifft den einschlägigen Aufnahmevorgang in rechtlich ausreichendem Umfang" p.properlyInvolved refs,
      match p.atRecording.time, d.compiled.time with
      | some joined, some finished => .check "Zuziehung erfolgte spätestens beim Ende der Aufnahme" (joined ≤ finished)
      | _, _ => gap "Teilnahme und konkrete Aufnahme sind zeitlich zugeordnet" refs]
  | _, _ => gap "Tatsächliche Zuziehung des Nacherben zur bezeichneten Aufnahme ist geprüft" refs

def Facts.officiallyPrepared (f : Facts) : Guard := .all [f.prepared,
  (f.draft.map (·.recorder.qualification)).getD (gap "Zuständige Stelle der tatsächlich erstellten Aufnahme ist geprüft" [requiredOfficialId])]

def Facts.costBurden (f : Facts) : Guard :=
  let refs := [inventoryCostsId]
  match f.expense with
  | some c => .all [f.scope refs,
      .check "Kostenposition betrifft das konkrete Verzeichnis" (c.link == f.estate.matter.link && c.inventory == f.inventory && !c.item.isEmpty),
      f.estate.stage c.charged refs,
      c.charged.byTime "Konkrete Kosten sind angefallen" f.asOf refs,
      fact "Kosten dieser konkret erbrachten Vorbereitung oder Beglaubigung sind rechtlich zugeordnet" c.legallyAttributable refs,
      match c.kind with
      | .recording => f.prepared
      | .authentication => f.authenticated
      | .other => .bottom
      | .unclear => gap "Art der Kostenposition ist geklärt" refs
      | .disputed => fact "Art der Kostenposition ist umstritten" .disputed refs]
  | none => gap "Angefallene Aufnahme- oder Beglaubigungskosten sind geprüft" refs

def Facts.findings (f : Facts) : List (Branch String) :=
  let original := f.demand f.communicationDemand .communicateInventory [communicateId]
  let certificate := f.demand f.certificationDemand .certifyInventorySignature [certifySignatureId]
  let participant := f.demand f.participationDemand .participateInInventory [participateId]
  let official := f.demand f.officialDemand .officialInventory [requiredOfficialId]
  let time := some f.asOf
  [emit "2121-initial-heir-owes-communication-of-inventory" f.inventory
     "Auf das wirksame Verlangen ist dem Nacherben das Verzeichnis der zum Nachlass gehörenden Gegenstände mitzuteilen."
     [communicateId] original time,
   emit "2121-inventory-must-state-recording-day-and-be-signed" f.inventory
     "Für die zu erstellende oder erstellte Verzeichnisfassung sind der Aufnahmetag und die Unterschrift des Vorerben erforderlich."
     [signatureId] (.all [f.scope [signatureId], .any [original, f.prepared]]) time,
   emit "2121-inventory-contains-date-and-initial-heirs-signature" f.inventory
     "Der Tag der Aufnahme ist für das konkret bezeichnete Verzeichnis angegeben, und der Vorerbe hat es unterzeichnet."
     [signatureId] f.datedAndSigned (f.signature.bind (·.signed.time)),
   emit "2121-inventory-communication-properly-completed" f.inventory
     "Das vollständige datierte und unterzeichnete Verzeichnis wurde der Nacherbin oder dem Nacherben nachweislich mitgeteilt."
     [communicateId, signatureId] f.properlyCommunicated (f.delivered.bind (·.received.time)),
   emit "2121-certify-signature-on-qualified-demand" f.inventory
     "Der Vorerbe muss die Unterzeichnung des bezeichneten Verzeichnisses auf dieses Verlangen öffentlich beglaubigen lassen."
     [certifySignatureId] certificate time,
   emit "2121-public-certification-verified-for-inventory-signature" f.inventory
     "Die tatsächliche öffentliche Beglaubigung erfasst die Unterzeichnung gerade des bezeichneten Verzeichnisses."
     [certifySignatureId] f.authenticated (f.signature.bind fun s => s.certification.bind (·.event.time)),
   emit "2121-successor-can-demand-to-participate-in-recording" f.inventory
     "Auf das wirksame Verlangen ist der Nacherbe bei der zugeordneten Aufnahme zuzuziehen."
     [participateId] participant time,
   emit "2121-successor-actually-involved-in-recording" f.inventory
     "Der bezeichnete Nacherbe wurde nachweisbar bei der Aufnahme dieses Verzeichnisses zugezogen."
     [participateId] f.joined (f.participation.bind (·.atRecording.time)),
   emit "2121-initial-heir-may-seek-recording-by-competent-official" f.inventory
     "Der Vorerbe ist im Grundsatz berechtigt, das Verzeichnis durch eine zuständige Behörde oder einen zuständigen Beamten oder Notar aufnehmen zu lassen."
     [optionalOfficialId] (f.scope [optionalOfficialId]) time,
   emit "2121-competent-official-recording-owed-on-demand" f.inventory
     "Auf das geprüfte Verlangen hat der Vorerbe die Aufnahme durch die zuständige Behörde oder Amtsperson vornehmen zu lassen."
     [requiredOfficialId] official time,
   emit "2121-actual-recording-by-qualified-official" f.inventory
     "Die Aufnahme des konkreten Verzeichnisses ist durch eine zuständige Stelle tatsächlich erfolgt."
     [requiredOfficialId, optionalOfficialId] f.officiallyPrepared (f.draft.bind (·.compiled.time)),
   emit "2121-estate-bears-verified-recording-or-certification-costs" f.inventory
     "Die konkret entstandenen zugeordneten Aufnahme- oder Beglaubigungskosten fallen der Erbschaft zur Last."
     [inventoryCostsId] f.costBurden (f.expense.bind (·.charged.time))]

end Inventory

namespace Expert

structure Assessment where
  link : Link
  subject : String
  commission : String
  inspector : String
  commissioner : String
  act : Observed := {}
  adequateForConditionOfTheseThings : Evidence := .unknown
  thingBeganAsEstateAssetBeforeExamination : Evidence := .unknown
  deriving Repr

structure Facts where
  estate : Estate
  thing : Asset
  commissioning : String
  chosenBy : Party
  atTime : Tick
  objectiveThingStatus : Evidence := .unknown
  assessment : Option Assessment := none
  deriving Repr

def Facts.entitled (f : Facts) : Guard :=
  let refs := [expertFirstId, expertLaterId]
  .all [f.estate.atAct f.atTime refs, f.thing.membership f.estate.matter (some f.atTime) refs,
    .check "Erhebung über den Zustand ist als konkrete Handlung bezeichnet" !f.commissioning.isEmpty,
    fact "Das bezeichnete Nachlassobjekt ist eine Sache, deren Zustand sachverständig festgestellt werden soll" f.objectiveThingStatus refs]

def Facts.assessed (f : Facts) : Guard :=
  let refs := [expertFirstId, expertLaterId]
  match f.assessment with
  | some r => .all [f.entitled,
      .check "Sachverständiger untersucht für den bezeichneten Beteiligten dieselbe Nachlasssache"
        (r.link == f.estate.matter.link && r.subject == f.thing.id && r.commission == f.commissioning &&
          r.commissioner == f.chosenBy.person f.estate && !r.inspector.isEmpty),
      f.estate.stage r.act refs,
      r.act.byTime "Sachverständiger hat den Zustand im rechtlich erheblichen Umfang tatsächlich geprüft" f.atTime refs,
      fact "Die Sache gehörte auch im historischen Zeitpunkt der Untersuchung konkret zum Nachlass"
        r.thingBeganAsEstateAssetBeforeExamination refs,
      fact "Sachkunde und Befund beziehen sich auf den Zustand genau der bezeichneten Sache" r.adequateForConditionOfTheseThings refs]
  | none => gap "Tatsächlich durchgeführte sachverständige Untersuchung ist als eigener Befund geprüft" refs

def Facts.findings (f : Facts) : List (Branch String) :=
  let id := if f.chosenBy == .initial then expertFirstId else expertLaterId
  let person := f.chosenBy.person f.estate
  [emit "2122-own-expense-expert-condition-assessment-available" f.thing.id
    s!"{person} kann den Zustand der bezeichneten Nachlasssache auf eigene Kosten sachverständig feststellen lassen."
    [id] f.entitled (some f.atTime),
   emit "2122-identified-expert-has-actually-assessed-condition" f.thing.id
    "Die sachverständige Untersuchung zur konkret bezeichneten Nachlasssache ist als tatsächlich durchgeführt festgestellt."
    [id] f.assessed (f.assessment.bind (·.act.time))]

end Expert

namespace ManagementPlan

inductive ObjectKind where
  | forest | mine | extractionFacility | other | unclear | disputed
  deriving Repr, BEq

structure Existing where
  link : Link
  object : String
  plan : String
  adopted : Observed := {}
  establishesUseScaleAndEconomicTreatment : Evidence := .unknown
  deriving Repr

structure Change where
  link : Link
  object : String
  plan : String
  arose : Observed := {}
  substantial : Evidence := .unknown
  proposedRevisionCorresponds : Evidence := .unknown
  deriving Repr

structure Costs where
  link : Link
  object : String
  workItem : String
  charged : Observed := {}
  legallyCausedByPlanOrRevision : Evidence := .unknown
  deriving Repr

structure Facts where
  estate : Estate
  property : Asset
  work : String
  kind : ObjectKind
  requestedBy : Party
  asOf : Tick
  objectProperlyClassified : Evidence := .unknown
  planDemand : Option Demand := none
  revisionDemand : Option Demand := none
  release : Option Release := none
  existingPlan : Option Existing := none
  change : Option Change := none
  expense : Option Costs := none
  deriving Repr

def Facts.base (f : Facts) : Guard :=
  let refs := [planId, miningId]
  .all [f.estate.atAct f.asOf refs, f.property.membership f.estate.matter (some f.asOf) refs,
    .check "Bezeichneter Wirtschaftsplangegenstand ist als eigener Vorgang zugeordnet" !f.work.isEmpty,
    fact "Das konkrete Nachlassobjekt ist ein Wald, Bergwerk oder eine Anlage zur Gewinnung von Bodenbestandteilen"
      (match f.kind with
       | .forest | .mine | .extractionFacility => f.objectProperlyClassified
       | .other => .no
       | .unclear => .unknown
       | .disputed => .disputed) refs,
    if f.requestedBy == .successive then
      .deny (Release.within f.release f.estate .managementPlan f.work f.asOf)
    else .top]

def Facts.newDemand (f : Facts) : Guard := .all [f.base,
  Demand.proper f.planDemand f.estate .startPlan f.work f.requestedBy f.asOf [planId]]

def Facts.revision (f : Facts) : Guard :=
  let refs := [revisionId]
  match f.existingPlan, f.change with
  | some p, some v => .all [f.base,
      Demand.proper f.revisionDemand f.estate .revisePlan f.work f.requestedBy f.asOf refs,
      .check "Änderung betrifft genau den bestehenden Wirtschaftsplan des bezeichneten Nachlassobjekts"
        (p.link == f.estate.matter.link && v.link == p.link && p.object == f.property.id && v.object == p.object &&
          !p.plan.isEmpty && p.plan == v.plan),
      p.adopted.byTime "Ein konkreter den Nachlassgegenstand betreffender Wirtschaftsplan war bereits festgestellt" f.asOf refs,
      fact "Vorhandener Plan legt Nutzung und wirtschaftliche Behandlung dieses Objekts fest" p.establishesUseScaleAndEconomicTreatment refs,
      v.arose.byTime "Der behauptete Umstand ist als tatsächliche Veränderung eingetreten" f.asOf refs,
      before p.adopted.time v.arose.time "Erhebliche Veränderung ist nach dem bestehenden Wirtschaftsplan eingetreten" refs,
      before v.arose.time (f.revisionDemand.bind (·.received.time)) "Änderungsverlangen beruht auf einer bereits eingetretenen Veränderung" refs,
      fact "Die Veränderung betrifft wesentliche Grundlagen dieser Bewirtschaftung" v.substantial refs,
      fact "Beanspruchte Planänderung entspricht der konkreten erheblichen Veränderung" v.proposedRevisionCorresponds refs]
  | _, _ => gap "Bestehender Wirtschaftsplan und die dazu behauptete erhebliche Änderung sind geklärt" refs

def Facts.costBurden (f : Facts) : Guard :=
  let refs := [planCostsId]
  match f.expense with
  | some c => .all [f.base,
      .check "Die Kosten betreffen genau die bezeichnete Planaufstellung oder Planänderung"
        (c.link == f.estate.matter.link && c.object == f.property.id && c.workItem == f.work),
      c.charged.byTime "Planungskosten sind für diesen Vorgang tatsächlich entstanden" f.asOf refs,
      fact "Die bei Aufstellung oder Änderung entstandenen Kosten sind der einschlägigen gesetzlichen Planung rechtlich zugeordnet"
        c.legallyCausedByPlanOrRevision refs]
  | none => gap "Entstehung und Zuordnung der Plan- oder Änderungskosten sind geprüft" refs

def Facts.findings (f : Facts) : List (Branch String) :=
  let pid := if f.kind == .mine || f.kind == .extractionFacility then [planId, miningId] else [planId]
  [emit "2123-entitlement-to-seek-plan-setting-use-and-treatment" f.property.id
     "Der konkret bezeichnete Vor- oder Nacherbe kann das Maß der Nutzung und die Art der wirtschaftlichen Behandlung durch einen Wirtschaftsplan feststellen lassen."
     pid f.base (some f.asOf),
   emit "2123-plan-demand-established" f.property.id
     "Der Berechtigte hat die Feststellung der Nutzungs- und Bewirtschaftungsvorgaben für diese Nachlassposition wirksam verlangt."
     pid f.newDemand (f.planDemand.bind (·.received.time)),
   emit "2123-substantial-circumstances-change-carries-corresponding-revision" f.property.id
     "Aufgrund der festgestellten erheblichen Änderung kann der bezeichnete Beteiligte die entsprechende Änderung des zugeordneten Wirtschaftsplans verlangen."
     (revisionId :: pid) f.revision (f.revisionDemand.bind (·.received.time)),
   emit "2123-estate-bears-costs-of-eligible-management-plan-and-revision" f.property.id
     "Die konkret zugeordneten Kosten des gesetzlichen Wirtschaftsplans oder seiner entsprechenden Änderung fallen der Erbschaft zur Last."
     (planCostsId :: pid) f.costBurden (f.expense.bind (·.charged.time))]

end ManagementPlan

namespace Expenditure

inductive Category where
  | ordinaryPreservation (judged : Evidence)
  | furtherPreservation (judged : Evidence) (mayRegardAsNecessary : Evidence)
  | outsidePreservationUnder2124 (judged : Evidence)
  | unclear | disputed
  deriving Repr

inductive Funds where
  | initialHeirsOwn (source : String) (verified : Evidence)
  | fromEstate (source : String) (verified : Evidence)
  | other | unclear | disputed
  deriving Repr

structure Item where
  id : String
  estate : Estate
  property : Asset
  nominationAt : Tick
  expenseItemLegallyIdentified : Evidence := .unknown
  category : Category := .unclear
  funding : Funds := .unclear
  spent : Observed := {}
  incurredForThisProperty : Evidence := .unknown
  deriving Repr

def Item.scope (f : Item) (refs : List String) : Guard := .all [
  f.estate.atAct f.nominationAt refs, f.property.membership f.estate.matter (some f.nominationAt) refs,
  .check "Ausgabe und ausgewiesener Teilumfang sind konkret bezeichnet" !f.id.isEmpty,
  fact "Ausgabe ist dem Vorerben im konkreten Umfang aufgrund seines Handelns an diesem Nachlassobjekt zugeordnet"
    f.expenseItemLegallyIdentified refs]

def Item.ordinary (f : Item) : Guard :=
  let refs := [ordinaryCostId]
  .all [f.scope refs,
    fact "Es handelt sich um gewöhnliche Erhaltungskosten gerade dieses Erbschaftsgegenstands"
      (match f.category with
       | .ordinaryPreservation e => e
       | .furtherPreservation .yes _ | .outsidePreservationUnder2124 .yes => .no
       | .disputed => .disputed | _ => .unknown) refs]

def Item.necessaryFurther (f : Item) : Guard :=
  let refs := [extraordinaryEstateId]
  .all [f.scope refs, match f.category with
    | .furtherPreservation checked necessary => .all [
        fact "Es sind andere als die gewöhnlichen Aufwendungen zur Erhaltung des konkreten Nachlassgegenstands" checked refs,
        fact "Der Vorerbe durfte diese Aufwendungen gemäß den Umständen im vorgesehenen Zeitpunkt für erforderlich halten"
          necessary refs]
    | .ordinaryPreservation .yes | .outsidePreservationUnder2124 .yes => .bottom
    | .disputed => fact "Art der Erhaltungsaufwendung ist streitig" .disputed refs
    | _ => gap "Erhaltungsbezug sowie rechtliche Einschätzung der Erforderlichkeit sind geprüft" refs]

def Item.outside2124 (f : Item) : Guard :=
  let refs := [managementReimbursementId]
  .all [f.scope refs, match f.category with
    | .outsidePreservationUnder2124 verified => fact "Verwendung fällt nach gesonderter Prüfung außerhalb von § 2124" verified refs
    | .ordinaryPreservation .yes | .furtherPreservation .yes .yes => .bottom
    | .disputed => fact "Einordnung der Verwendung unter § 2124 ist streitig" .disputed refs
    | _ => gap "Die Verwendung ist als nicht von § 2124 erfasst rechtlich eingeordnet" refs]

def Item.payment (f : Item) (requiresOwn : Bool) (refs : List String) : Guard := .all [
  f.estate.stage f.spent refs,
  match f.spent.time with
  | some when => .check "Geprüfte Aufwendung wurde frühestens bei der zugeordneten Entscheidung tatsächlich erbracht" (f.nominationAt ≤ when)
  | none => gap "Tatsächliche Aufwendung hat eine zugeordnete Zeitmarke" refs,
  fact "Tatsächlich bewirkte Aufwendung betrifft die bezeichnete Sache und genau den beanspruchten Umfang" f.incurredForThisProperty refs,
  if requiresOwn then match f.funding with
    | .initialHeirsOwn source verified => .all [.check "Eigenvermögen des Vorerben ist konkret zugeordnet" !source.isEmpty,
        fact "Der konkret geltend gemachte Aufwand wurde tatsächlich allein aus dem Eigenvermögen des Vorerben bestritten" verified refs]
    | .fromEstate _ .yes | .other => .bottom
    | .disputed => fact "Finanzierung gerade dieser Aufwendung ist streitig" .disputed refs
    | _ => gap "Eigenvermögen oder ein anderer Finanzierungsweg ist für genau diese Aufwendung geprüft" refs
  else .top]

inductive SurrenderLimit where
  | fullExtent (clauseDoesNotExcludeReimbursement : Evidence)
  | remainsAndMustBeSurrendered (clauseAllowsSurrenderInThisExtent : Evidence)
  | noSurrenderBecauseOf2137 (statutoryCauseEstablished : Evidence)
  | unclear | disputed
  deriving Repr

structure SurrenderEvidence where
  link : Link
  expense : String
  thing : String
  atAssessment : Tick
  atSuccessiveFall : Option Tick
  effect : SurrenderLimit
  deriving Repr

def SurrenderEvidence.permits (record : Option SurrenderEvidence) (f : Item) : Guard :=
  let refs := [surrenderedExpenseId]
  match record with
  | some r =>
    if r.link == f.estate.matter.link && r.expense == f.id && r.thing == f.property.id &&
        r.atAssessment == f.estate.position.asOf && r.atSuccessiveFall.isSome && r.atSuccessiveFall == f.estate.fall then
      match r.effect with
      | .fullExtent checked | .remainsAndMustBeSurrendered checked =>
        fact "Die Ersatzsperre wegen Wegfalls der Herausgabepflicht nach § 2138 Abs. 1 Satz 2 greift gerade für diese Ausgabe nicht"
          checked refs
      | .noSurrenderBecauseOf2137 .yes =>
        .deny (fact "Für diesen Gegenstand greift die Ersatzsperre wegen Wegfalls der Herausgabepflicht nach § 2138 Abs. 1 Satz 2"
          .yes refs)
      | .noSurrenderBecauseOf2137 value => gap "Entfall der Herausgabepflicht nach §§ 2137, 2138 ist für das konkret verwendete Objekt geklärt" refs value
      | .unclear => gap "Auswirkung einer begrenzten Herausgabepflicht auf diese Ausgabe ist geprüft" refs
      | .disputed => fact "Die einschlägige Herausgabebegrenzung ist streitig" .disputed refs
    else gap "Herausgabeprüfung und konkret begehrte Ausgabe haben denselben Gegenstand und Bewertungszeitpunkt" refs
  | none => gap "Verbleib, Herausgabepflicht und Ersatzsperre nach § 2138 sind für diese Ausgabe geklärt" refs

def Item.afterFall (f : Item) (coverage : Option SurrenderEvidence) (refs : List String) : Guard := .all [
  f.estate.operativeFall refs,
  before f.spent.time f.estate.fall "Die tatsächliche Aufwendung liegt vor dem maßgeblichen Nacherbfall" refs,
  SurrenderEvidence.permits coverage f]

structure Preservation where
  item : Item
  surrender : Option SurrenderEvidence := none
  deriving Repr

def Preservation.reimburseOwnFunds (f : Preservation) : Guard := .all [f.item.necessaryFurther,
  f.item.payment true [extraordinaryOwnId], f.item.afterFall f.surrender [extraordinaryOwnId]]

def Preservation.findings (f : Preservation) : List (Branch String) :=
  let c := f.item
  [emit "2124-ordinary-preservation-costs-borne-by-initial-heir" c.id
     "Die gewöhnlichen Erhaltungskosten fallen im Verhältnis zum Nacherben dem Vorerben zur Last."
     [ordinaryCostId] c.ordinary (some c.nominationAt),
   emit "2124-estate-may-fund-reasonably-required-other-preservation-expenses" c.id
     "Der Vorerbe darf diese anderen Erhaltungsaufwendungen aus der Erbschaft bestreiten, soweit er sie den Umständen nach für erforderlich halten durfte."
     [extraordinaryEstateId] c.necessaryFurther (some c.nominationAt),
   emit "2124-successive-heir-reimburses-necessary-preservation-funded-privately" c.id
     "Nach dem belegten Nacherbfall hat der Nacherbe die konkret aus Eigenvermögen bestrittene zulässige Erhaltungsaufwendung zu ersetzen."
     [extraordinaryOwnId, extraordinaryEstateId] f.reimburseOwnFunds c.estate.fall]

structure ApprovalOfManagement where
  link : Link
  expenditure : String
  asset : String
  grantor : String
  delivered : Observed := {}
  legallyAppliesToThisManagement : Evidence := .unknown
  deriving Repr

structure Other where
  item : Item
  surrender : Option SurrenderEvidence := none
  interestOfSuccessor : Evidence := .unknown
  actualOrPresumedWillOfSuccessor : Evidence := .unknown
  specialPublicOrMaintenanceDutyException : Evidence := .unknown
  reimbursingIntent : Evidence := .unknown
  expensesReasonablyNecessaryForThisManagement : Evidence := .unknown
  legallyRetainedEnrichment : Evidence := .unknown
  resultingEnrichmentAmount : Option Nat := none
  approval : Option ApprovalOfManagement := none
  approvalDossierComplete : Evidence := .unknown
  deriving Repr

def Other.qualifies683 (f : Other) : Guard :=
  .any [.all [fact "Übernahme der konkreten Geschäftsführung entspricht dem Interesse des Geschäftsherrn"
      f.interestOfSuccessor [authorisedManagementId],
    fact "Sie entspricht seinem wirklichen oder mutmaßlichen Willen" f.actualOrPresumedWillOfSuccessor [authorisedManagementId]],
    fact "Die konkrete rechtlich erhebliche Pflicht im öffentlichen Interesse oder gesetzliche Unterhaltspflicht konnte sonst nicht rechtzeitig erfüllt werden"
      f.specialPublicOrMaintenanceDutyException [willOverrideId, authorisedManagementId]]

def Other.approved (f : Other) : Guard :=
  let refs := [ratificationId]
  let i := f.item
  match f.approval with
  | some r =>
    if r.link == i.estate.matter.link && r.expenditure == i.id && r.asset == i.property.id && r.grantor == i.estate.position.nominee then
      .all [r.delivered.byTime "Genehmigung der Geschäftsführung ist tatsächlich zugegangen" i.estate.position.asOf refs,
        before i.spent.time r.delivered.time "Genehmigung folgt auf die konkret bezeichnete Verwendung" refs,
        fact "Genehmigung trägt nach den Geschäftsführungsregeln für genau diese Verwendung und Person" r.legallyAppliesToThisManagement refs]
    else gap "Genehmigungsbefund und bezeichnete Verwendung sind sachlich und persönlich zugeordnet" refs
  | none => if f.approvalDossierComplete == .yes then .bottom else
      gap "Ein eigenständiger genehmigter Geschäftsführungsweg ist geprüft" refs f.approvalDossierComplete

def Other.scope (f : Other) : Guard :=
  let refs := [managementReimbursementId]
  .all [f.item.outside2124, f.item.payment true refs, f.item.afterFall f.surrender refs,
    fact "Vorerbe wollte bei der konkreten Geschäftsführung Ersatz der Aufwendungen verlangen" f.reimbursingIntent [gratuitousId]]

def Other.reimbursementOn (f : Other) (grounds : Guard) : Guard := .all [f.scope, grounds,
  fact "Beanspruchte Aufwendungen durfte der Vorerbe für genau diese Geschäftsführung den Umständen nach für erforderlich halten"
    f.expensesReasonablyNecessaryForThisManagement [mandateCostId, authorisedManagementId]]

def Other.reimburse (f : Other) : Guard := f.reimbursementOn (.any [f.qualifies683, f.approved])

def Other.restitution (f : Other) : Guard := .all [f.scope, .deny (.any [f.qualifies683, f.approved]),
  fact "Aus der konkret bezeichneten Geschäftsführung ist nach den Bereicherungsregeln rechtlich herauszugebendes Vorteilsvermögen verblieben"
    f.legallyRetainedEnrichment [withoutAuthorisationId],
  match f.resultingEnrichmentAmount with
  | some amount => .check "Der konkret ermittelte Betrag der verbleibenden Bereicherung ist größer als null" (0 < amount)
  | none => gap "Ausweis der verbleibenden Bereicherung ist für die bezifferte Rechtsfolge geprüft" [withoutAuthorisationId]]

def Other.findings (f : Other) : List (Branch String) :=
  let c := f.item
  [emit "2125-reimbursement-by-management-law-in-given-circumstances" c.id
     "Nach dem Nacherbfall ergibt sich für den Vorerben im geprüften Umfang Aufwendungsersatz nach den Regeln über berechtigte Geschäftsführung ohne Auftrag."
     [managementReimbursementId, mandateCostId, authorisedManagementId, willOverrideId, gratuitousId]
     (f.reimbursementOn f.qualifies683) c.estate.fall,
   emit "2125-reimbursement-by-ratification-of-specific-management" c.id
     "Die konkret genehmigte Geschäftsführung trägt einen Aufwendungsersatzanspruch nach Eintritt der Nacherbfolge. Die Zeitmarke bezeichnet das tatsächliche Genehmigungsereignis."
     [managementReimbursementId, ratificationId, mandateCostId] (f.reimbursementOn f.approved)
     (f.approval.bind (·.delivered.time)),
   emit "2125-restitution-limited-to-identified-benefit-instead-of-full-expenses" c.id
     (match f.resultingEnrichmentAmount with
      | some amount => s!"Die rechtlich festgestellte verbleibende Bereicherung ist im konkret berechneten Umfang {amount} herauszugeben."
      | none => "Die besondere Reichweite einer gesetzlichen Bereicherung ist für diesen Vorgang noch zu ermitteln.")
     [managementReimbursementId, withoutAuthorisationId, gratuitousId] f.restitution c.estate.fall]

end Expenditure

namespace Removal

open ReimbursementAndRemoval (RemovalCase RemovalKey)

structure Fixture where
  link : Link
  property : Asset
  installation : String
  installedBy : String
  installed : Observed := {}
  constitutesFixtureAttachedToProperty : Evidence := .unknown
  deriving Repr

structure Facts where
  estate : Estate
  fixture : Fixture
  right : String
  statusCheckedAt : Tick
  removalRightSurvivesInThisExtent : Evidence := .unknown
  consequences258 : Option RemovalCase := none
  deriving Repr

def Facts.origin (f : Facts) : Guard :=
  let a := f.fixture
  let refs := [removeId]
  .all [f.estate.stage a.installed refs,
    a.property.membership f.estate.matter a.installed.time refs,
    .check "Das Anbringen der Einrichtung betrifft den richtigen Vorerben und diese konkrete Nachlasssache"
      (a.link == f.estate.matter.link && a.installedBy == f.estate.holder && !a.installation.isEmpty &&
        a.installation != a.property.id && !f.right.isEmpty),
    fact "Der Vorerbe hat gerade diese Einrichtung tatsächlich an der Sache angebracht"
      a.constitutesFixtureAttachedToProperty refs]

def Facts.entitled (f : Facts) (t : Tick) : Guard := .all [f.origin,
  .check "Der belegte Umfang des Wegnahmerechts gilt für genau diesen Prüfzeitpunkt" (t ≤ f.estate.position.asOf),
  before f.fixture.installed.time (some t) "Die konkrete Einrichtung wurde vor dem Zeitpunkt der Wegnahmeprüfung angebracht" [removeId],
  if t == f.statusCheckedAt then fact "Wegnahmerecht besteht in genau diesem Umfang zum maßgeblichen Zeitpunkt fort"
    f.removalRightSurvivesInThisExtent [removeId]
  else gap "Fortbestand des konkreten Wegnahmerechts ist zum dafür maßgeblichen Zeitpunkt geprüft" [removeId]]

def Facts.linked258 (f : Facts) (r : RemovalCase) : Guard :=
  let key : RemovalKey := ⟨f.right, f.fixture.property.id, f.fixture.installation, f.estate.holder, f.estate.position.nominee⟩
  .check "Wegnahmerecht, Einrichtung, Hauptsache und Rollen im §-258-Verhältnis sind identisch"
    (r.key == key && r.asOf == f.estate.position.asOf)

def Facts.connected258 (f : Facts) (r : RemovalCase) : List (Branch String) :=
  let findings := RemovalCase.rules { r with ground := .assessed .yes }
  findings.map fun b =>
    let t : Option Tick := if b.id == "restore-previous-state-at-own-expense-after-removal" then
        r.removal.selected.map (·.act.atTime) else some r.asOf
    let review := match t with | some t => f.entitled t | none => gap "Rechtsbestand im Zeitpunkt der Wegnahme ist geprüft" [removeId]
    emit ("2125-258-" ++ b.id) b.subject b.outcome (removeId :: b.sources)
      (.all [f.linked258 r, review, b.guard]) b.eventAt

def Facts.findings (f : Facts) : List (Branch String) :=
  emit "2125-initial-heir-may-remove-installed-fixture" f.fixture.installation
    "Der Vorerbe ist im konkret geprüften Umfang berechtigt, die von ihm an der zugeordneten Nachlasssache angebrachte Einrichtung wegzunehmen."
    [removeId] (f.entitled f.statusCheckedAt) (some f.statusCheckedAt) ::
  f.consequences258.elim [] f.connected258

end Removal

structure Case where
  estate : Estate
  debt : Option BookDebt.Facts := none
  investment : Option Investment.Facts := none
  consent : Option RequiredDisposition.Facts := none
  inventory : Option Inventory.Facts := none
  expert : Option Expert.Facts := none
  plan : Option ManagementPlan.Facts := none
  preservation : Option Expenditure.Preservation := none
  other : Option Expenditure.Other := none
  removal : Option Removal.Facts := none
  deriving Repr

def Case.findings (c : Case) : List (Branch String) :=
  c.debt.elim [] BookDebt.Facts.findings ++ c.investment.elim [] Investment.Facts.findings ++
    c.consent.elim [] RequiredDisposition.Facts.findings ++ c.inventory.elim [] Inventory.Facts.findings ++
    c.expert.elim [] Expert.Facts.findings ++ c.plan.elim [] ManagementPlan.Facts.findings ++
    c.preservation.elim [] Expenditure.Preservation.findings ++ c.other.elim [] Expenditure.Other.findings ++
    c.removal.elim [] Removal.Facts.findings

def Case.toPackageCase (c : Case) : PackageCase :=
  c.estate.matter.gift.will.review.toCase c.findings [
    "Nachlass, Gegenstand, Vor- und Nacherbenstellung, Zeitmarken und untersuchte Ausgabe, Erklärung oder Sicherungsform sind im Fall gebunden.",
    "Der Eintritt der Nacherbfolge ist ein eigenständiges Ereignis. Ein Verlangen, eine Amtshandlung, der Finanzierungsweg und der rechtliche Erfolg aus dem jeweiligen Regelzweig sind gesonderte Befunde.",
    "Ordnungsmäßige Verwaltung, erhebliche Änderung, zuständige Stelle, anwendbare Verordnung, Bereicherung und andere Rechtsvoraussetzungen werden im bezeichneten Umfang ausdrücklich vorgeprüft."]

namespace Examples

private def fixture (id description : String) (fallAt : Option Tick := some 90) : Estate :=
  let m : Matter := ⟨⟨⟨⟨id, description, 170, .yes⟩, "Testament L", "Nora", .at 5⟩,
    "Nacherbenanordnung N", "Nachlass Nora", 25, .yes, .yes, .unknown, .yes⟩, "Hofteil", .yes⟩
  let successor : SuccessiveInheritance.Candidate := ⟨m.link, "Irma", some 25, .natural .yes, .yes, none, .unclear⟩
  let a : SuccessiveInheritance.Arrangement := ⟨m, .named "Elias" m.position .yes, .named successor,
    .leftUnspecified .yes, .other, ⟨.yes, .no, .no, .no⟩⟩
  let timing : SuccessiveInheritance.TimingFacts := {
    legal := { arrangement := a }
    initial := some ⟨m.link, "Elias", .at 25, .yes⟩
    deathOfInitial := fallAt.map fun t => ⟨m.link, "Tod des Vorerben", "Elias", .at t, .yes⟩ }
  let position : SuccessiveInheritanceContinuation.Position := ⟨timing, .deathOfInitial, "Irma"⟩
  let fall : SuccessiveInheritanceContinuation.FallRecord := ⟨position,
    if fallAt.isNone then some ⟨m.link, "Irma", 170, true, .yes⟩ else none⟩
  ⟨⟨fall, ⟨m.link, 25, some 250, .yes⟩, .openRecord, .ruledOut .yes⟩, "Elias", if fallAt.isSome then .yes else .no⟩

private def asset (e : Estate) (id : String) (kind : AssetKind) (first : Tick) : Asset :=
  ⟨e.matter.link, id, "zugeordneter Umfang", kind, some first, .yes⟩
private def demand (e : Estate) (purpose : Purpose) (subject : String) (fromParty : Party) (t : Tick) : Demand :=
  ⟨e.matter.link, s!"Verlangen {t}", purpose, subject, fromParty.person e, fromParty.counterpart.person e, .at t, .yes⟩
private def release (e : Estate) (area : ReleaseArea) (id : String) (t : Tick) (value : Evidence := .no) : Release :=
  ⟨e.matter.link, e.holder, area, id, t, value⟩

private def bookDebt (id description : String) (issuer : BookDebt.PublicIssuer := .state "Land M") : BookDebt.Facts :=
  let e := fixture id description
  let r := asset e "Buchforderung F" (.claim "Land M") 61
  { estate := e
    debt := r
    issuer := issuer
    publicDebtBook := "Schuldbuch M"
    atTime := 61
    isBookDebtForThisIssuer := .yes
    demand := some (demand e .bookNote r.id .successive 38)
    exemption := some (release e .preexistingPublicDebt r.id 61)
    notationDossierComplete := .yes }
private def bookDemand := bookDebt "T2118-request-supports-entry-of-public-book-debt-lock"
  "Die Nachlassakte belegt eine Buchforderung gegen das Land M. Irma verlangt bei t38 den Vermerk zugunsten ihres Zustimmungsrechts. Bis zur Prüfung t61 ist die Eintragung ausgeblieben."
private def otherIssuer := bookDebt "T2118-no-book-debt-against-public-issuer"
  "Irma verlangt für eine Forderung aus der Buchhaltung einer privaten Gesellschaft den Vermerk. Ein öffentliches Schuldbuch ist für diese Forderung ungeeignet." .other
private def bookExempt : BookDebt.Facts :=
  let f := bookDebt "T2118-scope-specific-testamentary-release"
    "Die testamentarische Befreiung gilt nach Fallbeleg genau für die gesetzliche Vermerkpflicht an dieser Buchforderung. Das Verlangen wurde tatsächlich gestellt."
  { f with exemption := some (release f.estate .preexistingPublicDebt f.debt.id 61 .yes) }
private def bookDemandOpen : BookDebt.Facts :=
  let f := bookDebt "T2118-missing-demand-leaves-book-notation-obligation-open"
    "Die zugeordnete Buchforderung gegen Land M besteht. Über Irmas Verlangen für genau diese Forderung liegt keine vollständige Auskunft vor."
  { f with demand := none }
private def bookRecorded (id description : String) (beneficiary : String) : BookDebt.Facts :=
  let f := bookDebt id description
  { f with entry := some ⟨f.estate.matter.link, f.debt.id, f.publicDebtBook, f.estate.holder, beneficiary, .at 55, .yes, .yes⟩ }
private def bookCompleted := bookRecorded "T2118-obligation-and-entry-of-same-book-debt-separated"
  "Das Verlangen stammt von t38. Im richtigen Schuldbuch ist bei t55 tatsächlich die Bindung der Verfügungen über genau diese Forderung an Irmas Zustimmung eingetragen worden." "Irma"
private def bookWrongBeneficiary := bookRecorded "T2118-entry-for-other-beneficiary-does-not-confirm-completion"
  "Der Vermerk t55 nennt einen anderen Berechtigten als Irma. Über die Eintragung dieses erforderlichen Vermerks bleibt die Aussage offen." "Berta"

private def investment (id description : String) (lasting : Evidence := .yes) : Investment.Facts :=
  let e := fixture id description
  let a := asset e "Geld aus dem Nachlass" .movable 61
  ⟨e, a, "Vorschlag Anlage X", 61, .yes, lasting, some (release e .lastingInvestment "Vorschlag Anlage X" 61), none⟩
private def complianceOpen := investment "T2119-unresolved-ordinance-does-not-decide-investment"
  "Der Anlagebedarf ist im konkreten Fall belegt. Für die bezeichnete Anlage sind Erlass und Inhalt einer anwendbaren Rechtsverordnung nicht festgestellt."
private def disposableMoney := investment "T2119-monies-needed-for-current-expenses"
  "Geld aus dem Nachlass ist nach vorgeprüfter ordnungsmäßiger Bewirtschaftung für laufende Ausgaben bestimmt. Eine dauernde Anlage ist gerade nicht erforderlich." .no
private def ordinance (id description : String) (conforms : Evidence) (t : Tick := 61) : Investment.Facts :=
  let f := investment id description
  { f with ordinance := some ⟨f.estate.matter.link, f.funds.id, f.decision, "Synthetische Verordnungsprämisse R", t, .yes, conforms⟩ }
private def conformity := ordinance "T2119-synthetic-verified-conformity"
  "Für diesen rein synthetischen Test wird eine einschlägige Verordnung als Rechtsprämisse und die Übereinstimmung der konkreten Anlage belegt. Eine real geltende Verordnung wird dadurch nicht behauptet." .yes
private def nonconformity := ordinance "T2119-synthetic-verified-nonconformity"
  "Im synthetischen Fall ist die Anwendung einer hypothetischen Verordnung für diesen Gegenstand vorgegeben. Die konkrete Anlage weicht von ihren Kriterien ab." .no
private def misboundOrdinance := ordinance "T2119-timed-regulatory-review-must-cover-current-decision"
  "Der synthetische Verordnungsbefund gilt ausdrücklich nur für eine Prüfung bei t55. Die Anlage bei t61 ist noch nicht geprüft." .yes 55

private def form (respectSignature : Evidence := .yes) : Form.Facts := {
  authenticationChoice := .unrestricted
  declarations := .single {
    actualDocument := .yes
    handwrittenNameSignature := .yes
    certifiedPaperSignature := respectSignature
    certifiedPaperMark := .no
    actualElectronicDocument := .no }
  jointNotarialRecording := .no
  recordedOffer := .no
  recordedAcceptance := .no }

private def required (id description : String) (necessity : Evidence := .yes)
    (limit : RequiredDisposition.Limitation := .registeredAssetUnder2113 .yes) : RequiredDisposition.Facts :=
  let e := fixture id description
  let property := asset e "Grundstück P" (.parcel "Flur P") 61
  { estate := e
    property := property
    disposition := "Dingliche Verfügung V"
    decisionAt := 61
    basis := .dischargingEstateLiability "Zahlungsanspruch K" .yes
    neededForProperManagement := necessity
    limitation := limit }
private def ordinaryNeeded := required "T2120-consent-owed-for-necessary-transaction"
  "Um eine festgestellte Nachlassverbindlichkeit ordnungsmäßig zu berichtigen, ist die konkret bezeichnete Grundstücksverfügung erforderlich. Elias kann sie im geprüften Umfang nicht gegen Irma wirksam vornehmen. Ein Formverlangen ist offen."
private def unnecessary := required "T2120-inconvenient-is-not-necessary-management"
  "Eine Verfügung wäre möglich, diese genau bezeichnete eingeschränkte Verfügung ist für die ordnungsmäßige Bewirtschaftung jedoch nachweislich entbehrlich." .no
private def authorityUnknown := required "T2120-limitation-unknown-leaves-duty-undecided"
  "Die Verfügung ist zur Berichtigung einer Nachlassverbindlichkeit notwendig. Die rechtliche Beschränkung gerade gegenüber Irma steht noch aus." .yes .unclear
private def canAlone := required "T2120-existing-disposition-power-means-no-need-for-consent"
  "Die erforderliche Verfügung könnte Elias nach geprüfter Rechtslage bereits gegenüber Irma wirksam vornehmen." .yes .abilityEstablished
private def consentForm (id description : String) (certAt : Tick) (formProof : Evidence) : RequiredDisposition.Facts :=
  let f := required id description
  let e := f.estate
  let c : Consent := {
    link := e.matter.link
    identifier := f.disposition
    asset := f.property.id
    actor := e.position.nominee
    event := .at 53
    qualifiesInThisScope := .yes
    survivesRevocation := .yes }
  { f with formDemand := some (demand e .publiclyCertifyConsent f.disposition .initial 39)
           declaration := some ⟨c, .at 46, e.holder⟩
           certification := some ⟨e.matter.link, f.disposition, e.position.nominee, .at certAt, form formProof, .yes⟩ }
private def certified := consentForm "T2120-form-demand-obligation-and-actual-public-certification"
  "Elias verlangt öffentliche Beglaubigung bei t39. Irma unterzeichnet bei t46. Die konkrete Unterschrift wird bei t49 beglaubigt und die Erklärung geht Elias bei t53 wirksam zu. Elias trägt die Kosten." 49 .yes
private def prematureCertificate := consentForm "T2120-earlier-certificate-does-not-cover-unsigned-consent"
  "Das Beglaubigungsdatum liegt bei t44 vor der tatsächlich zugeordneten Unterzeichnung t46. Die Pflicht zur Beglaubigung besteht unabhängig von diesem Formnachweis." 44 .yes
private def paperProofOpen := consentForm "T2120-unproven-certification-no-automatic-form-compliance"
  "Erklärung und Verlangen sind belegt. Der Sachverhalt lässt offen, ob die Unterzeichnung notariell beglaubigt ist; andere Formwege sind ausgeschlossen." 49 .unknown

private def inventory (id description : String) (recorder : Inventory.Recorder := .notary "Notarin K" .yes) : Inventory.Facts :=
  let e := fixture id description
  let doc := "Verzeichnis S"
  let c : Certification := ⟨e.matter.link, doc, e.holder, .at 56, form, .yes⟩
  { estate := e
    inventory := doc
    asOf := 71
    communicationDemand := some (demand e .communicateInventory doc .successive 36)
    certificationDemand := some (demand e .certifyInventorySignature doc .successive 37)
    participationDemand := some (demand e .participateInInventory doc .successive 38)
    officialDemand := some (demand e .officialInventory doc .successive 39)
    draft := some ⟨e.matter.link, doc, recorder, .at 49, .yes, .yes⟩
    signature := some ⟨e.matter.link, doc, e.holder, .at 51, .yes, some c⟩
    delivered := some ⟨e.matter.link, doc, e.holder, e.position.nominee, .at 58, .yes⟩
    participation := some ⟨e.matter.link, doc, e.position.nominee, .at 45, .yes⟩
    expense := some ⟨e.matter.link, doc, .authentication, "Notarkosten K", .at 59, .yes⟩ }
private def communicated := inventory "T2121-complete-dated-signed-inventory-with-separated-demands"
  "Zu vier gesonderten wirksamen Verlangen von Irma werden die zuständige Notarin, ihre Aufnahme unter Beteiligung Irmas, Unterschrift und öffentliche Beglaubigung sowie rechtlich vollständige Mitteilung und die zugeordneten Kosten belegt."
private def noOwnSignature : Inventory.Facts :=
  let f := inventory "T2121-notarial-recording-does-not-replace-required-heirs-signature"
    "Die Notarin nimmt das Verzeichnis auf. Niemand weist eine Unterzeichnung des Vorerben aus; die vorgelegte Unterzeichnung stammt ausdrücklich allein von einer anderen Person."
  { f with signature := f.signature.map (fun v => { v with signer := "Rita" }) }
private def unqualifiedRecorder := inventory "T2121-request-for-official-intake-independent-of-unqualified-person"
  "Eine als Amtsperson bezeichnete Person ist für genau diese Aufnahme rechtlich nicht zuständig. Elias folgt einer davon getrennten Verpflichtung zur Aufnahme durch eine zuständige Stelle."
  (.official "Fachbeauftragter F" .no)
private def sameDocumentNoDate : Inventory.Facts :=
  let f := inventory "T2121-no-matching-day-prevents-formal-completion"
    "Obwohl die Aufnahme und das Unterzeichnen belegt sind, fehlt im übermittelten Verzeichnis der Tag seiner Aufnahme ausdrücklich."
  { f with draft := f.draft.map (fun r => { r with specifiedDayOfRecording := .no }) }
private def wrongParticipant : Inventory.Facts :=
  let f := inventory "T2121-third-party-participation-not-attributed-to-nacherbe"
    "Mit der Aufnahmestelle arbeitete tatsächlich eine andere Person zusammen. Eine Vertretung von Irma ist für diesen Vorgang ausgeschlossen."
  { f with participation := f.participation.map (fun p => { p with participant := "Erwin" }) }
private def onlyOwnRequest : Inventory.Facts :=
  let f := inventory "T2121-official-inventory-permitted-without-nacherbes-demand"
    "Elias will das Verzeichnis freiwillig amtlich aufnehmen lassen. Ein Verlangen von Irma ist zum geprüften Zeitpunkt als ausgeblieben belegt."
  { f with officialDemand := f.officialDemand.map (fun r => { r with received := .absent }) }
private def costsOpen : Inventory.Facts :=
  let f := inventory "T2121-unknown-allocated-cost-does-not-discharge-or-preclude-inventory"
    "Das Verzeichnis ist vollständig aufgenommen und mitgeteilt worden. Angaben zu tatsächlich entstandenen und zuzuordnenden Kosten fehlen."
  { f with expense := none }
private def expert (id description : String) (party : Party) (object : Evidence) : Expert.Facts :=
  let e := fixture id description
  let thing := asset e "Nachlassglocke G" .movable 61
  ⟨e, thing, "Zustandsprüfung Z", party, 61, object,
    some ⟨e.matter.link, thing.id, "Zustandsprüfung Z", "Sachverständiger M", party.person e, .at 54, .yes, .yes⟩⟩
private def firstExpert := expert "T2122-initial-heir-expert-inspection-at-own-expense"
  "Elias lässt als Vorerbe den Zustand einer festgestellten Nachlasssache bei t54 sachverständig auf eigene Kosten prüfen." .initial .yes
private def successiveExpert := expert "T2122-successive-heir-has-own-symmetric-expert-right"
  "Irma lässt als Nacherbin den Zustand derselben Art Nachlasssache bei t54 sachverständig auf ihre Kosten feststellen." .successive .yes
private def expertOutside := expert "T2122-no-expert-right-for-listed-incorporeal-position"
  "Das bezeichnete Objekt ist nach dem geprüften Sachverhalt rechtlich keine Sache. Andere Ansprüche auf Begutachtung sind gesondert." .successive .no

private def plan (id description : String) (kind : ManagementPlan.ObjectKind) (party : Party)
    (changed : Tick := 44) (substantial : Evidence := .yes) : ManagementPlan.Facts :=
  let e := fixture id description
  let property := asset e "Bewirtschaftungsobjekt B" (.parcel "Flur H") 71
  let work := "Wirtschaftsplan W"
  { estate := e
    property := property
    work := work
    kind := kind
    requestedBy := party
    asOf := 71
    objectProperlyClassified := .yes
    planDemand := some (demand e .startPlan work party 35)
    revisionDemand := some (demand e .revisePlan work party 53)
    release := some (release e .managementPlan work 71)
    existingPlan := some ⟨e.matter.link, property.id, work, .at 39, .yes⟩
    change := some ⟨e.matter.link, property.id, work, .at changed, substantial, .yes⟩
    expense := some ⟨e.matter.link, property.id, work, .at 65, .yes⟩ }
private def forestPlan := plan "T2123-initial-heir-may-seek-forest-plan-and-revision"
  "Elias verlangt den Wirtschaftsplan für den Nachlasswald. Der Plan wird bei t39 festgestellt. Nach erheblicher Veränderung t44 verlangt Elias bei t53 eine entsprechende Änderung. Planungskosten sind für diesen Vorgang belegt." .forest .initial
private def minePlan := plan "T2123-successive-heir-may-seek-plan-of-estate-mine"
  "Irma macht ihr Verlangen für ein nachweislich zum Nachlass gehörendes Bergwerk geltend. Die Veränderung nach dem Plan ist rechtlich erheblich." .mine .successive
private def extractionPlan := plan "T2123-ordinary-change-does-not-support-revision"
  "Die Gewinnungsanlage gehört dem Nachlass. Die Veränderung erfolgte nach dem Plan, die Erheblichkeit wird ausdrücklich verneint." .extractionFacility .successive 44 .no
private def earlierChange := plan "T2123-change-before-plan-cannot-trigger-revision"
  "Der erhebliche Umstand tritt bei t33 ein und ist damit älter als der Wirtschaftsplan t39. Das Änderungsverlangen bei t53 beruft sich allein auf dieses Ereignis." .forest .initial 33
private def demandPredatesChange := plan "T2123-demand-before-changed-circumstance-lacks-subsequent-basis"
  "Irma verlangt bei t53 die Änderung für das Bergwerk. Die später bekannt gewordene erhebliche Veränderung ist tatsächlich erst bei t59 eingetreten." .mine .successive 59
private def planExempt : ManagementPlan.Facts :=
  let f := plan "T2123-specific-exemption-bars-duty-to-successive-heir"
    "Irma stellt das genaue Planverlangen. Die testamentarische Befreiung des Vorerben nach §§ 2136 und 2137 erfasst gerade diese Verpflichtung." .forest .successive
  { f with release := some (release f.estate .managementPlan f.work 71 .yes) }

private def preservation (id description : String) (classifies : Expenditure.Category)
    (funding : Expenditure.Funds := .initialHeirsOwn "Konto Elias" .yes) (fallAt : Option Tick := some 90)
    (paidAt : Tick := 52) : Expenditure.Preservation :=
  let e := fixture id description fallAt
  let a := asset e "Grundstück P" (.parcel "Flur P") 49
  let i : Expenditure.Item := ⟨"Aufwendung E", e, a, 49, .yes, classifies, funding, .at paidAt, .yes⟩
  ⟨i, some ⟨e.matter.link, i.id, a.id, e.position.asOf, e.fall, .fullExtent .yes⟩⟩

private def ordinaryRepair := preservation "T2124-ordinary-preservation-borne-by-initial-heir"
  "Die laufende Wartung gegen gewöhnlichen Verschleiß bei t49 ist nach rechtlicher Prüfung eine gewöhnliche Erhaltungsausgabe. Elias trägt sie im Innenverhältnis." (.ordinaryPreservation .yes)
private def ownNeeded := preservation "T2124-reasonably-necessary-other-preservation-expense-own-funds-on-fall"
  "Elias muss den mit der Bewirtschaftung unerwartet beschädigten Dachstuhl für das Grundstück sichern und darf dies bei t49 für erforderlich halten. Der Aufwand wird aus eigenen Mitteln bei t52 getragen. Bei t90 tritt der Nacherbfall ein." (.furtherPreservation .yes .yes)
private def estateNeeded := preservation "T2124-estate-funding-excludes-reimbursement-of-own-outlay"
  "Die rechtlich angemessene notwendige Erhaltung wird bei t52 vollständig aus den genau bezeichneten Nachlassmitteln finanziert." (.furtherPreservation .yes .yes) (.fromEstate "Nachlasskonto K" .yes)
private def pendingOwn := preservation "T2124-own-expenditure-earlier-than-still-pending-succession"
  "Eine notwendige Erhaltungsaufwendung ist aus eigenen Mitteln tatsächlich bewirkt. Die Nacherbfolge ist bis zur Bewertung noch nicht eingetreten." (.furtherPreservation .yes .yes) (.initialHeirsOwn "Konto Elias" .yes) none
private def necessaryOpen := preservation "T2124-unsettled-necessity-of-other-preservation"
  "Rechtlich handelt es sich um andere Erhaltungsaufwendungen. Die Fallakte lässt die bei der Entscheidung bestehenden Anhaltspunkte für die Erforderlichkeit offen." (.furtherPreservation .yes .unknown)
private def expenseAfterFall := preservation "T2124-later-payment-not-assumed-first-heir-outlay"
  "Die private Zahlung wurde bei t111 vorgenommen; der Nacherbfall trat bereits bei t90 ein. Ein davor rechtlich bewirkter eigener Aufwand bleibt ungeklärt." (.furtherPreservation .yes .yes) (.initialHeirsOwn "Konto Elias" .yes) (some 90) 111
private def spentOnExemptObject : Expenditure.Preservation :=
  let f := preservation "T2124-2138-expenditure-on-item-excluded-from-surrender"
    "Die begrenzte Herausgabepflicht nach §§ 2137 und 2138 betrifft nach dem Fallbefund genau das Grundstück, für das Elias den Aufwand erbrachte. Der Wegfall der Herausgabepflicht beruht gerade auf jener Beschränkung." (.furtherPreservation .yes .yes)
  { f with surrender := f.surrender.map (fun r => { r with effect := .noSurrenderBecauseOf2137 .yes }) }

private def enhancement (id description : String) : Expenditure.Other :=
  let f := preservation id description (.outsidePreservationUnder2124 .yes)
  { item := f.item
    surrender := f.surrender
    interestOfSuccessor := .yes
    actualOrPresumedWillOfSuccessor := .yes
    specialPublicOrMaintenanceDutyException := .no
    reimbursingIntent := .yes
    expensesReasonablyNecessaryForThisManagement := .yes
    legallyRetainedEnrichment := .yes
    resultingEnrichmentAmount := some 44
    approvalDossierComplete := .yes }
private def suitableManagement := enhancement "T2125-outside-2124-management-in-interest-and-intent"
  "Elias finanziert eine eigenständige Verwendung auf das spätere Nachlassgrundstück außerhalb bloßer Erhaltung. Sie entspricht bei der Übernahme Irmas Interesse und Willen. Ersatzabsicht, angemessene Aufwendungen und Nacherbfall sind gesichert."
private def deliberateGift : Expenditure.Other :=
  let f := enhancement "T2125-no-intent-to-recover-precludes-management-reimbursement"
    "An der Verwendung außerhalb von § 2124 sowie an Interesse und Willen bestehen keine Zweifel. Elias wollte ausdrücklich ohne Ersatzabsicht handeln."
  { f with reimbursingIntent := .no }
private def disputeManagement : Expenditure.Other :=
  let f := enhancement "T2125-open-will-keeps-expense-and-enrichment-routes-open"
    "Interesse und grundsätzlich hypothetische Verwendung sind geprüft, der wirkliche oder mutmaßliche Wille Irmas wurde nicht ermittelt. Eigenständige Genehmigung oder Ausnahme sind ausgeschlossen."
  { f with actualOrPresumedWillOfSuccessor := .unknown }
private def publicManagement : Expenditure.Other :=
  let f := enhancement "T2125-goa-public-interest-obligation-overrides-contrary-will"
    "Irma lehnte die Maßnahme ab. Ohne die konkrete Geschäftsführung wäre nach vorgeprüfter besonderer Zurechnung eine Pflicht im öffentlichen Interesse nicht rechtzeitig erfüllt worden."
  { f with actualOrPresumedWillOfSuccessor := .no, specialPublicOrMaintenanceDutyException := .yes }
private def retainedBenefit : Expenditure.Other :=
  let f := enhancement "T2125-unjust-enrichment-bounded-independently-of-expense"
    "Irmas entgegenstehender Wille und Fehlen einer Genehmigung schließen den gewöhnlichen Ersatzweg aus. In der Übergabe ist bei t90 ein nach den eigenen Bereicherungsregeln verbleibender Betrag von 44 Einheiten ermittelt."
  { f with actualOrPresumedWillOfSuccessor := .no }
private def approvedManagement (id description : String) (t : Tick) : Expenditure.Other :=
  let f := enhancement id description
  let i := f.item
  { f with actualOrPresumedWillOfSuccessor := .no
           approval := some ⟨i.estate.matter.link, i.id, i.property.id, i.estate.position.nominee, .at t, .yes⟩ }
private def approvedAfter := approvedManagement "T2125-ratification-of-specific-management-after-act"
  "Die Aufwendung bei t52 entsprach nicht Irmas vorherigem Willen. Irma genehmigt die konkrete Geschäftsführung wirksam bei t100; der Nacherbfall ist seit t90 eingetreten." 100
private def approvalBefore := approvedManagement "T2125-earlier-act-cannot-count-as-subsequent-approval"
  "Für die Maßnahme t52 wird ein angeblich nachträglicher Genehmigungsbefund bei t48 vorgelegt. Befugnis vor Vornahme ist anhand anderer Rechtsgründe zu prüfen." 48

private def removal (id description : String) (rightAt : Tick := 170) (owner : String := "Elias") : Removal.Facts :=
  let e := fixture id description
  let property := asset e "Lagerhaus P" (.parcel "Flur P") 40
  ⟨e, ⟨e.matter.link, property, "Inneneinrichtung I", owner, .at 40, .yes⟩, "Wegnahmerecht W", rightAt, .yes, none⟩

private def asOccurrence (id : String) (t : Tick) : PerformanceBreach.Occurrence := ⟨id, t, .yes⟩
private def removalReview (id description : String) (completed : Bool) (matched : Bool) : Removal.Facts :=
  let f := removal id description (if completed then 122 else 170)
  let k : ReimbursementAndRemoval.RemovalKey := ⟨f.right, f.fixture.property.id,
    if matched then f.fixture.installation else "Fremde Lampe", f.estate.holder, f.estate.position.nominee⟩
  let possession : ReimbursementAndRemoval.RecipientPossession := ⟨k, asOccurrence "Besitzerwerb" 114, .yes, .yes⟩
  let r : ReimbursementAndRemoval.RemovalCase := {
    key := k
    asOf := f.estate.position.asOf
    legalTextApplies := .yes
    obligationToSurrender := .yes
    removal := if completed then ⟨some ⟨k, asOccurrence "Wegnahme vollzogen" 122, .yes, .yes⟩, .yes⟩ else ⟨none, .yes⟩
    possession := ⟨some possession, .yes⟩
    securityId := "Wegnahmeschaden S"
    expectedDamageFromThisRemoval := .yes
    security := ⟨none, .yes⟩ }
  { f with consequences258 := some r }
private def prospectiveRemoval := removalReview "T2125-258-separate-right-permission-and-security-defence"
  "Elias hat die Einrichtung als Vorerbe angebracht. Die Herausgabe des Lagerhauses ist fällig, Irma besitzt es seit t114. Die noch ausstehende Gestattung kann wegen belegten Wegnahmeschadens und fehlender Sicherheit verweigert werden." false true
private def removalCompleted := removalReview "T2125-258-actual-removal-triggers-restoration"
  "Für genau die rechtmäßig bei t122 weggenommene Einrichtung bestand das Wegnahmerecht im konkreten Umfang. Elias schuldet Irma als Herausgabeempfängerin die Wiederherstellung des bisherigen Zustands." true true
private def wrongRemovalObject := removalReview "T2125-258-other-fixture-record-cannot-trigger-restoration"
  "Die vorgelegte §258-Akte betrifft eine andere Einrichtung im Lagerhaus. Aus ihr ergibt sich für die konkret befestigte Inneneinrichtung keine Wiederherstellungspflicht." true false
private def differentInstaller := removal "T2125-no-removal-right-over-item-installed-by-third-person"
  "Die Einrichtung ist im Nachlasslagerhaus vorhanden. Nach den gesicherten Tatsachen befestigte sie eine andere Person an dem Gebäude." 170 "Cleon"

private def allCases : List Case :=
  ([bookDemand, otherIssuer, bookExempt, bookDemandOpen, bookCompleted, bookWrongBeneficiary].map
    fun v => { estate := v.estate, debt := some v }) ++
  ([complianceOpen, disposableMoney, conformity, nonconformity, misboundOrdinance].map fun v => { estate := v.estate, investment := some v }) ++
  ([ordinaryNeeded, unnecessary, authorityUnknown, canAlone, certified, prematureCertificate, paperProofOpen].map
    fun v => { estate := v.estate, consent := some v }) ++
  ([communicated, noOwnSignature, unqualifiedRecorder, sameDocumentNoDate, wrongParticipant, onlyOwnRequest, costsOpen].map
    fun v => { estate := v.estate, inventory := some v }) ++
  ([firstExpert, successiveExpert, expertOutside].map fun v => { estate := v.estate, expert := some v }) ++
  ([forestPlan, minePlan, extractionPlan, earlierChange, demandPredatesChange, planExempt].map fun v => { estate := v.estate, plan := some v }) ++
  ([ordinaryRepair, ownNeeded, estateNeeded, pendingOwn, necessaryOpen, expenseAfterFall, spentOnExemptObject].map
    fun v => { estate := v.item.estate, preservation := some v }) ++
  ([suitableManagement, deliberateGift, disputeManagement, publicManagement, retainedBenefit, approvedAfter, approvalBefore].map
    fun v => { estate := v.item.estate, other := some v }) ++
  ([prospectiveRemoval, removalCompleted, wrongRemovalObject, differentInstaller].map fun v => { estate := v.estate, removal := some v })

private def status (g : Guard) : Evidence := if g.established then .yes else if g.established false then .no else .unknown
private def selected (b : List (Branch String)) (id : String) : Option (Branch String) := b.find? (·.id == id)
private def outcome (b : List (Branch String)) (id : String) : Option Evidence := (selected b id).map (fun r => status r.guard)

/-- A demand, application of the duty, and an effective notation have distinct proofs. -/
theorem public_book_debt_restriction_requires_scope_demand_and_separate_entry :
    ([bookDemand, otherIssuer, bookExempt, bookDemandOpen, bookCompleted, bookWrongBeneficiary].map
      (fun f => status f.obligation) = [.yes, .no, .no, .unknown, .yes, .yes]) ∧
    status bookCompleted.recorded = .yes ∧ status bookWrongBeneficiary.recorded = .unknown ∧
    outcome bookDemand.findings "2118-binding-notation-still-due" = some .yes ∧
    outcome bookCompleted.findings "2118-binding-notation-still-due" = some .no := by decide

/-- A statutory reference is insufficient to evaluate the proposed investment in a real case. -/
theorem investment_assessment_depends_on_a_temporally_bound_ordinance_record :
    ([complianceOpen, disposableMoney, conformity, nonconformity, misboundOrdinance].map
      (fun f => (status f.binding, outcome f.findings "2119-verified-conformity-with-identified-ordinance",
        outcome f.findings "2119-investment-conflicts-with-identified-ordinance")) =
      [(.yes, some .unknown, some .unknown), (.no, some .no, some .no), (.yes, some .yes, some .no),
       (.yes, some .no, some .yes), (.yes, some .unknown, some .unknown)]) := by decide

/-- The debt to consent, statutory authentication on demand, and actual timely documentary form are separate questions. -/
theorem required_management_does_not_replace_consent_and_its_public_form :
    ([ordinaryNeeded, unnecessary, canAlone, authorityUnknown].map (fun f => status f.owes) = [.yes, .no, .no, .unknown]) ∧
    status ordinaryNeeded.publicFormOwed = .unknown ∧
    ([certified, prematureCertificate, paperProofOpen].map (fun f => (status f.publicFormOwed, status f.certifiedConsent)) =
      [(.yes, .yes), (.yes, .no), (.yes, .unknown)]) ∧
    outcome certified.findings "2120-costs-of-required-certification-borne-by-initial-heir" = some .yes := by decide

/-- Date and signature, participation, certification, official recording and costs each have their own guard. -/
theorem inventory_distinguishes_production_form_communication_participation_and_costs :
    status communicated.properlyCommunicated = .yes ∧ status communicated.authenticated = .yes ∧
    status communicated.joined = .yes ∧ status communicated.officiallyPrepared = .yes ∧ status communicated.costBurden = .yes ∧
    status noOwnSignature.properlyCommunicated = .no ∧ status sameDocumentNoDate.datedAndSigned = .no ∧
    status wrongParticipant.joined = .no ∧ status unqualifiedRecorder.officiallyPrepared = .no ∧
    outcome unqualifiedRecorder.findings "2121-competent-official-recording-owed-on-demand" = some .yes ∧
    outcome onlyOwnRequest.findings "2121-competent-official-recording-owed-on-demand" = some .no ∧
    outcome onlyOwnRequest.findings "2121-initial-heir-may-seek-recording-by-competent-official" = some .yes ∧
    status costsOpen.costBurden = .unknown := by decide

/-- Both sides have their own expert-cost route, and a revision needs the change of a qualifying plan. -/
theorem expert_and_plan_are_separate_and_plan_revision_requires_substantial_later_change :
    ([firstExpert, successiveExpert, expertOutside].map (fun f => status f.entitled) = [.yes, .yes, .no]) ∧
    ([forestPlan, minePlan, extractionPlan, earlierChange, demandPredatesChange, planExempt].map
      (fun f => (status f.base, status f.revision)) =
      [(.yes, .yes), (.yes, .yes), (.yes, .no), (.yes, .no), (.yes, .no), (.no, .no)]) ∧
    status forestPlan.costBurden = .yes := by decide

/-- Assigned burden, permitted source, actual private payment and the triggering fall remain independent. -/
theorem preservation_reimbursement_requires_paid_own_funds_and_operative_successive_fall :
    status ordinaryRepair.item.ordinary = .yes ∧ status ordinaryRepair.item.necessaryFurther = .no ∧
    ([ownNeeded, estateNeeded, pendingOwn, necessaryOpen, expenseAfterFall, spentOnExemptObject].map
      (fun f => (status f.item.necessaryFurther, status f.reimburseOwnFunds)) =
      [(.yes, .yes), (.yes, .no), (.yes, .no), (.unknown, .unknown), (.yes, .no), (.yes, .no)]) ∧
    (selected ownNeeded.findings "2124-successive-heir-reimburses-necessary-preservation-funded-privately").bind (·.eventAt) =
      some 90 := by decide

/-- The qualified management routes leave both uncertainty and the alternative benefit scope visible. -/
theorem management_reimbursement_is_distinct_from_enrichment_and_qualified_ratification :
    ([suitableManagement, deliberateGift, disputeManagement, publicManagement, retainedBenefit, approvedAfter, approvalBefore].map
      (fun f => (status f.reimburse, status f.restitution)) =
      [(.yes, .no), (.no, .no), (.unknown, .unknown), (.yes, .no), (.no, .yes), (.yes, .no), (.no, .yes)]) ∧
    (selected approvedAfter.findings "2125-reimbursement-by-ratification-of-specific-management").bind (·.eventAt) =
      some 100 := by decide

/-- The linked law of removal keeps the concrete installation, possession and actually exercised removal distinct. -/
theorem removing_an_installation_applies_section258_only_to_corresponding_right_and_roles :
    status (prospectiveRemoval.entitled 170) = .yes ∧
    outcome prospectiveRemoval.findings "2125-258-possessor-may-refuse-until-removal-damage-secured" = some .yes ∧
    outcome prospectiveRemoval.findings "2125-258-restore-previous-state-at-own-expense-after-removal" = some .no ∧
    outcome removalCompleted.findings "2125-258-restore-previous-state-at-own-expense-after-removal" = some .yes ∧
    outcome wrongRemovalObject.findings "2125-258-restore-previous-state-at-own-expense-after-removal" = some .no ∧
    status (differentInstaller.entitled 170) = .no := by decide

end Examples

def package : Package := ⟨"successive-inheritance-administration",
  "Anlage, Verwaltung und Aufwendungen der Vorerbschaft (§§ 2118–2125 BGB)", Examples.allCases.map Case.toPackageCase⟩

end GermanLegalLean.BGB.SuccessiveInheritanceAdministration
