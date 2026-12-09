import GermanLegalLean.Statutes.BGB.PerformanceBreach

namespace GermanLegalLean.BGB.AccountingAndSwornStatements

open PerformanceBreach (Occurrence Record)

abbrev accountSource := "bgb.259.1.1.ordered-account-of-income-or-expenses"
abbrev vouchersSource := "bgb.259.1.1.customary-vouchers"
abbrev incomeOathSource := "bgb.259.2.1.sworn-completeness-of-income"
abbrev trivialAccountSource := "bgb.259.3.1.account-trivial-matter-excluded"
abbrev inventorySource := "bgb.260.1.1.inventory-for-collection"
abbrev inventoryOathSource := "bgb.260.2.1.sworn-completeness-of-inventory"
abbrev trivialInventorySource := "bgb.260.3.1.account-triviality-applied-to-inventory"
abbrev amendmentSource := "bgb.261.1.1.court-may-change-suitable-statement"
abbrev costsSource := "bgb.261.2.1.taking-costs-borne-by-demanding-party"

private def premise (source label : String) (value : Evidence) : Guard := .fact label value [source]
private def proceduralPremise (label : String) (value : Evidence) : Guard := .fact label value
private def finding (id : String) (sources : List String) (subject outcome : String) (guard : Guard)
    (time : Option Tick := none) : Branch String := ⟨id, sources, subject, outcome, guard, if guard.established then time else none⟩

structure DutyKey where
  duty : String
  obligated : String
  entitled : String
  matter : String
  deriving BEq, Repr

def DutyKey.identified (key : DutyKey) : Guard := .check "Rechtsbeziehung, ihr Gegenstand und ihre unterschiedlichen Beteiligten sind bezeichnet"
  (!key.duty.isEmpty && !key.obligated.isEmpty && !key.entitled.isEmpty && !key.matter.isEmpty && key.obligated != key.entitled)

inductive FinancialScope where
  | income | expenses | both | neither | unknown | disputed
  deriving BEq, Repr

def FinancialScope.includes (s : FinancialScope) (income : Bool) : Evidence := match s with
  | .income => if income then .yes else .no
  | .expenses => if income then .no else .yes
  | .both => .yes | .neither => .no | .unknown => .unknown | .disputed => .disputed

inductive AffidavitTopic where
  | income | inventory | other (legalBasis : String)
  deriving BEq, Repr

def AffidavitTopic.source : AffidavitTopic → String
  | .income => incomeOathSource
  | .inventory => inventoryOathSource
  | .other _ => amendmentSource

structure AffidavitRef where
  key : DutyKey
  theme : AffidavitTopic
  document : String
  deriving BEq, Repr

def AffidavitRef.describe (ref : AffidavitRef) : String := ref.key.duty ++ " · " ++ ref.document

structure DocumentEvent where
  key : DutyKey
  document : String
  byObligated : String
  toEntitled : String
  communicated : Occurrence
  concernsThisMaterialDuty : Evidence := .unknown
  legallyRecognizedAsSubmission : Evidence := .unknown
  orderedOrCompleteInRequiredScope : Evidence := .unknown
  containsAccountOfIncome : Evidence := .unknown
  deriving Repr

def DocumentEvent.submitted (d : DocumentEvent) (key : DutyKey) (document : String) (asOf : Tick) (source : String) : Guard := .all [
  .check "Vorgelegtes Dokument betrifft exakt diesen Gegenstand, den Verpflichteten und den Berechtigten"
    (d.key == key && !document.isEmpty && d.document == document && d.byObligated == key.obligated && d.toEntitled == key.entitled),
  d.communicated.observed asOf "Konkrete Rechnung oder Verzeichnis wurde bis zum Bewertungszeitpunkt dem Berechtigten vorgelegt"
    [source],
  premise source "Die Vorlage bezieht sich rechtlich auf diese konkrete Sachpflicht" d.concernsThisMaterialDuty,
  premise source "Eine konkrete Vorlage ist rechtlich als Rechnungs- oder Verzeichnisversuch einzuordnen"
    d.legallyRecognizedAsSubmission]

structure VoucherCase where
  key : DutyKey
  entry : String
  incomeEntry : Bool
  customaryIssuance : Evidence := .unknown
  sourceTransactionBelongsToAdministration : Evidence := .unknown
  providedToEntitled : Evidence := .unknown
  deriving Repr

structure Accounting where
  key : DutyKey
  asOf : Tick
  legalTextApplies : Evidence := .unknown
  accountableManagement : Evidence := .unknown
  flows : FinancialScope := .unknown
  account : Record DocumentEvent := {}
  vouchers : List VoucherCase := []
  deriving Repr

def Accounting.scope (f : Accounting) (source : String) : Guard := .all [f.key.identified,
  premise source "Gepinnter Normenstand ist in dieser konkreten Rechtsbeziehung anwendbar" f.legalTextApplies,
  premise source "Verpflichtung zur Rechenschaft über die konkret bezeichnete Verwaltung besteht aus eigenständigem Rechtsgrund"
    f.accountableManagement,
  .any [premise source "Verwaltung ist mit Einnahmen verbunden" (f.flows.includes true),
    premise source "Verwaltung ist mit Ausgaben verbunden" (f.flows.includes false)]]

def Accounting.submission (f : Accounting) (document : String) : Guard :=
  f.account.guard "Rechnung mit Angaben zu den Einnahmen" [incomeOathSource] fun a => .all [
    a.submitted f.key document f.asOf incomeOathSource,
    premise incomeOathSource "Der betroffene Teil der vorgelegten Rechnung enthält Angaben zu Einnahmen einschließlich einer ausdrücklich erklärten Null"
      a.containsAccountOfIncome]

def VoucherCase.material (v : VoucherCase) (f : Accounting) : Guard := .all [f.scope vouchersSource,
  .check "Belegfrage betrifft die richtige Verwaltung und eine konkret bezeichnete Buchungsposition"
    (v.key == f.key && !v.entry.isEmpty),
  premise vouchersSource "Insoweit betrifft der Beleg Einnahmen oder Ausgaben dieser Verwaltung" (f.flows.includes v.incomeEntry),
  premise vouchersSource "Geschäftsvorgang gehört zur konkreten Verwaltung" v.sourceTransactionBelongsToAdministration]

def Accounting.rules (f : Accounting) : List (Branch String) := [
  finding "owed-ordered-account-of-relevant-flows" [accountSource] f.key.duty
    (s!"Eine geordnete Rechnung über die festgestellten Einnahmen oder Ausgaben ({repr f.flows}) ist mitzuteilen.")
    (f.scope accountSource),
  finding "ordered-account-submitted" [accountSource] f.key.duty
    "Die geordnete Zusammenstellung ist an den Berechtigten für die geschuldeten Einnahmen oder Ausgaben vorgelegt worden."
    (.all [f.scope accountSource, f.account.guard "Ordnungsgemäße Rechnung" [accountSource] fun a => .all [
      a.submitted f.key a.document f.asOf accountSource,
      premise accountSource "Rechnung enthält die gesetzlich geforderte geordnete Zusammenstellung für den konkreten Umfang"
        a.orderedOrCompleteInRequiredScope]]) (f.account.selected.map (·.communicated.atTime))] ++ f.vouchers.flatMap fun v =>
  let duty := Guard.all [v.material f, premise vouchersSource "Belege werden für genau diese Art von Vorgang gewöhnlich erteilt" v.customaryIssuance]
  [finding "customary-voucher-must-be-presented" [vouchersSource] v.entry
      "Der üblicherweise erteilte Beleg ist für diesen Vorgang dem Berechtigten vorzulegen."
      duty,
   finding "customary-voucher-presented" [vouchersSource] v.entry
      "Die Vorlage des geschuldeten Belegs an den Berechtigten ist belegt."
      (.all [duty, premise vouchersSource "Beleg wurde gerade dem Berechtigten zu dieser Buchungsposition vorgelegt" v.providedToEntitled])]

structure Inventory where
  key : DutyKey
  asOf : Tick
  legalTextApplies : Evidence := .unknown
  legallyQualifyingCollection : Evidence := .unknown
  dutyToSurrenderCollection : Evidence := .unknown
  dutyToDiscloseCollection : Evidence := .unknown
  listRecord : Record DocumentEvent := {}
  deriving Repr

def Inventory.scope (f : Inventory) (source : String) : Guard := .all [f.key.identified,
  premise source "Gepinnter Normenstand ist in dieser konkreten Rechtsbeziehung anwendbar" f.legalTextApplies,
  premise source "Der bezeichnete Gegenstandskreis ist rechtlich ein Inbegriff von Gegenständen" f.legallyQualifyingCollection,
  .any [premise source "Es ist die Herausgabe dieses Inbegriffs geschuldet" f.dutyToSurrenderCollection,
    premise source "Es besteht die Auskunftspflicht über den Bestand dieses Inbegriffs" f.dutyToDiscloseCollection]]

def Inventory.submitted (f : Inventory) (document : String) : Guard :=
  f.listRecord.guard "Verzeichnis für genau den geschuldeten Inbegriff" [inventoryOathSource]
    (fun d => d.submitted f.key document f.asOf inventoryOathSource)

def Inventory.rules (f : Inventory) : List (Branch String) := [
  finding "inventory-list-must-be-presented" [inventorySource] f.key.duty
    "Der Berechtigte kann ein Verzeichnis über den konkret betroffenen Bestand verlangen."
    (f.scope inventorySource),
  finding "inventory-list-has-been-presented" [inventorySource] f.key.duty
    "Das Bestandsverzeichnis für den geschuldeten Inbegriff ist dem Berechtigten vorgelegt worden."
    (.all [f.scope inventorySource, f.listRecord.guard "Vorlage des Bestandsverzeichnisses" [inventorySource] fun a => .all [
      a.submitted f.key a.document f.asOf inventorySource,
      premise inventorySource "Das vorgelegte Verzeichnis deckt den rechtlich geschuldeten Bestand ab"
        a.orderedOrCompleteInRequiredScope]]) (f.listRecord.selected.map (·.communicated.atTime))]

inductive AffidavitBasis where
  | account (f : Accounting)
  | inventory (f : Inventory)
  | distinctCivilDuty (key : DutyKey) (legalGround : String) (legalGroundApplies : Evidence)
  deriving Repr

def AffidavitBasis.material (basis : AffidavitBasis) (ref : AffidavitRef) (asOf : Tick) : Guard :=
  let source := ref.theme.source
  match basis, ref.theme with
  | .account f, .income => .all [f.scope source,
      .check "Einnahmenversicherung ist dieser Rechnungsbeziehung und ihrem Bewertungsstand zugeordnet" (ref.key == f.key && asOf == f.asOf),
      premise source "Die betroffene Verwaltung umfasst Einnahmen" (f.flows.includes true),
      f.submission ref.document]
  | .inventory f, .inventory => .all [f.scope source,
      .check "Bestandsversicherung ist dieser Sachbeziehung und ihrem Bewertungsstand zugeordnet" (ref.key == f.key && asOf == f.asOf),
      f.submitted ref.document]
  | .distinctCivilDuty key ground verified, .other label => .all [key.identified,
      .check "Ein eigenständiger zivilrechtlicher Versicherungsgrund ist diesem Gegenstand zugeordnet"
        (key == ref.key && ground == label && !ground.isEmpty && !ref.document.isEmpty),
      premise source (s!"Bürgerlich-rechtliche Versicherungspflicht für diesen Gegenstand ergibt sich aus {ground}") verified]
  | _, _ => .check "Die Art der begehrten Versicherung entspricht weder der vorgelegten Rechnungs- noch der Verzeichnisakte" false

inductive ReviewTopic where
  | income | expenses | inventory | other | unknown | disputed
  deriving BEq, Repr

def ReviewTopic.bearsOn (topic : ReviewTopic) (subject : AffidavitTopic) : Evidence := match topic, subject with
  | .income, .income | .inventory, .inventory | .other, .other _ => .yes
  | .unknown, _ => .unknown | .disputed, _ => .disputed
  | _, _ => .no

structure CareReview where
  subject : AffidavitRef
  scrutinized : ReviewTopic
  reasonableGroundsToDoubtDueCare : Evidence := .unknown
  deriving Repr

def CareReview.applies (r : CareReview) (ref : AffidavitRef) : Guard := .all [
  .check "Sorgfaltsbefund bezieht sich auf genau die vorgelegte Rechnung oder das betroffene Verzeichnis" (r.subject == ref),
  premise ref.theme.source "Sorgfaltsbefund betrifft den vom Gesetz genannten Inhalt" (r.scrutinized.bearsOn ref.theme),
  premise ref.theme.source "Es gibt einen beurteilten Grund für die Annahme mangelnder Sorgfalt"
    r.reasonableGroundsToDoubtDueCare]

structure Demand where
  subject : AffidavitRef
  byEntitled : String
  toObligated : String
  request : Occurrence
  effectivelyDemandsExactlyThisStatement : Evidence := .unknown
  deriving Repr

def Demand.applies (r : Demand) (ref : AffidavitRef) (asOf : Tick) : Guard := .all [
  .check "Das wirksame Verlangen betrifft genau diese Versicherung und den Berechtigten sowie Verpflichteten"
    (r.subject == ref && r.byEntitled == ref.key.entitled && r.toObligated == ref.key.obligated),
  r.request.observed asOf "Bezeichnetes Verlangen ist rechtlich an den Verpflichteten gerichtet" [ref.theme.source],
  premise ref.theme.source "Erklärung verlangt rechtswirksam die Versicherung zu genau dieser Vorlage"
    r.effectivelyDemandsExactlyThisStatement]

structure AffidavitCase where
  ref : AffidavitRef
  asOf : Tick
  basis : AffidavitBasis
  review : Record CareReview := {}
  matterOfMinorImportance : Evidence := .unknown
  demand : Record Demand := {}
  deriving Repr

def AffidavitCase.demanded (f : AffidavitCase) : Guard :=
  f.demand.guard "Rechtlich einschlägiges Verlangen nach eidesstattlicher Versicherung" [f.ref.theme.source]
    (fun request => request.applies f.ref f.asOf)

def AffidavitCase.questionsCare (f : AffidavitCase) : Guard := match f.ref.theme with
  | .other _ => .top
  | _ => f.review.guard "Anlass für Sorgfaltszweifel zum rechtlich betroffenen Inhalt" [f.ref.theme.source]
      (fun r => r.applies f.ref)

def AffidavitCase.triviality (f : AffidavitCase) : Guard :=
  premise trivialAccountSource "Die konkret bezeichnete Angelegenheit ist von geringer Bedeutung" f.matterOfMinorImportance

def AffidavitCase.statutorilyOwed (f : AffidavitCase) : Guard := .all [f.ref.key.identified,
  f.basis.material f.ref f.asOf, f.questionsCare, f.demanded,
  match f.ref.theme with | .other _ => .top | _ => .deny f.triviality]

def AffidavitCase.rules (f : AffidavitCase) : List (Branch String) :=
  let subject := f.ref.describe
  let source := f.ref.theme.source
  let scope := f.basis.material f.ref f.asOf
  match f.ref.theme with
  | .income => [
    finding "sworn-full-income-due-on-demand" [source] subject
      "Der Verpflichtete muss zu Protokoll an Eides statt versichern, die Einnahmen nach bestem Wissen so vollständig angegeben zu haben, wie ihm möglich war."
      f.statutorilyOwed,
    finding "minor-matter-excludes-income-affidavit" [trivialAccountSource] subject
      "Die gesetzliche Pflicht zur Einnahmenversicherung entfällt wegen geringer Bedeutung der Angelegenheit."
      (.all [scope, f.questionsCare, f.demanded, f.triviality])]
  | .inventory => [
    finding "sworn-full-inventory-due-on-demand" [source] subject
      "Der Verpflichtete muss zu Protokoll an Eides statt versichern, den Bestand nach bestem Wissen so vollständig angegeben zu haben, wie ihm möglich war."
      f.statutorilyOwed,
    finding "minor-matter-excludes-inventory-affidavit-correspondingly" [trivialInventorySource, trivialAccountSource] subject
      "Die gesetzliche Ausnahme für Angelegenheiten von geringer Bedeutung gilt entsprechend für diese Bestandsversicherung."
      (.all [scope, f.questionsCare, f.demanded, f.triviality])]
  | .other _ => []

inductive RecordingMethod where
  | inProtocol (recorded : Evidence)
  | identifiedAttachment (attached : Evidence) (namedAsAttachment : Evidence)
  | unknown | disputed
  deriving Repr

def RecordingMethod.valid (r : RecordingMethod) (source : String) : Guard := match r with
  | .inProtocol e => premise source "Die konkrete Erklärung ist im Protokoll erfasst" e
  | .identifiedAttachment attached named => .all [
      premise source "Erklärung ist in einer tatsächlich beigefügten Schrift aufgenommen" attached,
      premise source "Die beigefügte Schrift ist im Protokoll ausdrücklich als Anlage bezeichnet" named]
  | .unknown => premise source "Aufnahme dieser konkreten Erklärung in das Protokoll ist offen" .unknown
  | .disputed => premise source "Aufnahme dieser konkreten Erklärung in das Protokoll ist streitig" .disputed

structure ProtocolRecord where
  subject : AffidavitRef
  statement : String
  court : String
  recording : Occurrence
  method : RecordingMethod
  deriving Repr

structure SwornAct where
  subject : AffidavitRef
  statement : String
  actor : String
  court : String
  made : Occurrence
  personallyAndLegallyTaken : Evidence := .unknown
  contentsLegallySufficient : Evidence := .unknown
  protocol : ProtocolRecord
  deriving Repr

def SwornAct.completed (a : SwornAct) (ref : AffidavitRef) (asOf : Tick) : Guard :=
  let source := ref.theme.source
  .all [.check "Versicherung und Protokoll betreffen dieselbe Erklärung des Verpflichteten und dieselbe Stelle"
      (a.subject == ref && a.protocol.subject == ref && !a.statement.isEmpty && a.protocol.statement == a.statement &&
        a.actor == ref.key.obligated && !a.court.isEmpty && a.protocol.court == a.court),
    a.made.observed asOf "Bezeichnete eidesstattliche Erklärung wurde abgegeben" [source],
    a.protocol.recording.observed asOf "Erklärung wurde protokolliert oder als Anlage aufgenommen" [source],
    .check "Protokoll erfasst die Erklärung frühestens bei ihrer Abgabe" (a.made.atTime ≤ a.protocol.recording.atTime),
    premise source "Die Versicherung wurde persönlich und in rechtlich beachtlicher Verfahrensweise abgenommen"
      a.personallyAndLegallyTaken,
    premise source "Der Inhalt deckt den geschuldeten oder wirksam gerichtlich geänderten Umfang der Erklärung ab"
      a.contentsLegallySufficient,
    a.protocol.method.valid source]

structure CourtAmendmentOrder where
  subject : AffidavitRef
  candidate : String
  court : String
  adopted : Occurrence
  legallyEffective : Evidence := .unknown
  deriving Repr

structure AmendmentCase where
  affidavit : AffidavitCase
  court : String
  amendment : String
  courtCompetentInThisCase : Evidence := .unknown
  circumstancesWarrantProposedChange : Evidence := .unknown
  order : Record CourtAmendmentOrder := {}
  deriving Repr

def AmendmentCase.mayAmend (f : AmendmentCase) : Guard := .all [f.affidavit.statutorilyOwed,
  .check "Zuständiges Gericht und konkret beurteilte Änderung sind bezeichnet" (!f.court.isEmpty && !f.amendment.isEmpty),
  premise amendmentSource "Gericht ist für die Änderung gerade dieser Versicherung zuständig" f.courtCompetentInThisCase,
  premise amendmentSource "Die konkrete Änderung entspricht den Umständen" f.circumstancesWarrantProposedChange]

def AffidavitBasis.submissionBy (basis : AffidavitBasis) (ref : AffidavitRef) (asOf : Tick) : Guard := match basis with
  | .account f => ({ f with asOf }).submission ref.document
  | .inventory f => ({ f with asOf }).submitted ref.document
  | .distinctCivilDuty .. => .top

def AmendmentCase.effective (f : AmendmentCase) : Guard := .all [f.mayAmend,
  f.order.guard "Rechtswirksam beschlossene Änderung der Versicherung" [amendmentSource] fun o => .all [
    .check "Beschluss betrifft dieselbe Versicherung, das zuständige Gericht und genau diese Änderung"
      (o.subject == f.affidavit.ref && o.court == f.court && o.candidate == f.amendment),
    o.adopted.observed f.affidavit.asOf "Gerichtlicher Änderungsbeschluss ist ergangen" [amendmentSource],
    premise amendmentSource "Beschluss über die konkret bezeichnete Änderung ist wirksam" o.legallyEffective,
    f.affidavit.basis.submissionBy f.affidavit.ref o.adopted.atTime,
    match f.affidavit.demand.selected with
    | none => premise amendmentSource "Zeitlich einschlägiges Verlangen nach dieser Versicherung ist belegt" .unknown
    | some request => .check "Änderungsbeschluss liegt bei oder nach dem zugeordneten Verlangen"
        (request.request.atTime ≤ o.adopted.atTime)]]

def AmendmentCase.rules (f : AmendmentCase) : List (Branch String) := [
  finding "court-may-amend-the-affidavit-as-appropriate" [amendmentSource] f.affidavit.ref.describe
    "Das bezeichnete Gericht kann diese den Umständen entsprechende Änderung beschließen."
    f.mayAmend,
  finding "court-amendment-actually-effective" [amendmentSource] f.affidavit.ref.describe
    "Der wirksame gerichtliche Beschluss über die konkret bezeichnete Änderung ist belegt."
    f.effective (f.order.selected.map (·.adopted.atTime))]

structure TakingCost where
  subject : AffidavitRef
  statement : String
  responsibleAuthority : String
  incurred : Occurrence
  acceptedAsLegallyRelatedTakingCost : Evidence := .unknown
  amountCent : Option Nat := none
  deriving Repr

structure CostCase where
  affidavit : AffidavitCase
  sworn : Record SwornAct := {}
  fees : Record TakingCost := {}
  deriving Repr

def CostCase.taking (f : CostCase) : Guard :=
  f.sworn.guard "Tatsächliche Abnahme der Versicherung zu Protokoll" [costsSource]
    (fun s => .all [s.completed f.affidavit.ref f.affidavit.asOf,
      match f.affidavit.demand.selected with
      | some r => .all [r.applies f.affidavit.ref s.made.atTime,
          f.affidavit.basis.submissionBy f.affidavit.ref s.made.atTime]
      | none => premise costsSource "Die konkrete Abnahme gehört zeitlich zum wirksamen Verlangen" .unknown])

def CostCase.takingCharges (f : CostCase) : Guard := .all [f.taking,
  f.fees.guard "Tatsächlich entstandene Kosten dieser konkreten Abnahme" [costsSource] fun fee => .all [
    .check "Kostenbezug betrifft dieselbe Versicherung" (fee.subject == f.affidavit.ref),
    match f.sworn.selected with
    | some actual => .check "Kostenbeleg betrifft dieselbe Erklärung und Abnahmestelle"
        (fee.statement == actual.statement && fee.responsibleAuthority == actual.court)
    | none => premise costsSource "Zugeordnete tatsächlich abgenommene Erklärung" .unknown,
    fee.incurred.observed f.affidavit.asOf "Kosten sind im Belegstand tatsächlich angefallen" [costsSource],
    premise costsSource "Es handelt sich um rechtlich eingeordnete Kosten der Abnahme dieser Versicherung"
      fee.acceptedAsLegallyRelatedTakingCost]]

def CostCase.rules (f : CostCase) : List (Branch String) :=
  let party := f.affidavit.ref.key.entitled
  let right := f.affidavit.statutorilyOwed
  [finding "requesting-party-bears-costs-of-taking" [costsSource] party
      "Wer diese Versicherung wirksam verlangt, trägt die Kosten ihrer Abnahme."
      right,
   finding "taking-costs-actually-incurred-by-demanding-party" [costsSource] party
      (s!"Belegte Kosten dieser Abnahme, Höhe {(f.fees.selected.bind (·.amountCent)).map (fun n => s!"{n} Cent") |>.getD "offen"}.")
      (.all [right, f.takingCharges]) (f.fees.selected.map (·.incurred.atTime)),
   finding "demanded-affidavit-actually-taken-in-protocol" [f.affidavit.ref.theme.source] f.affidavit.ref.describe
      "Die für diese Rechtsfrage verlangte Versicherung ist tatsächlich zu Protokoll abgenommen."
      (.all [right, f.taking]) (f.sworn.selected.map (·.made.atTime))]

inductive VenueEvidence where
  | court (districtCourt : String) | noLink | unknown | disputed
  deriving Repr

structure VenueFacts where
  debtor : String
  domesticResidence : VenueEvidence := .unknown
  domesticAbode : VenueEvidence := .unknown
  firstInstanceCourtName : String := ""
  districtOfFirstInstanceCourt : VenueEvidence := .unknown
  deriving Repr

private def venueOf (stage : String) (data : VenueEvidence) : Option String × Guard :=
  match data with
  | .court court =>
    if court.isEmpty then (none, proceduralPremise (stage ++ " muss einem Amtsgericht zugeordnet werden") .unknown)
    else (some court, .check s!"Zuständiges Amtsgericht nach § 889 Abs. 1 ZPO · {stage}" true)
  | .noLink => (none, proceduralPremise (stage ++ " fehlt rechtlich") .no)
  | .unknown => (none, proceduralPremise (stage ++ " ist offen") .unknown)
  | .disputed => (none, proceduralPremise (stage ++ " ist streitig") .disputed)

def VenueFacts.executionCourt (f : VenueFacts) (firstInstanceCourt : String) : Option String × Guard :=
  match f.domesticResidence with
  | .noLink => match f.domesticAbode with
    | .noLink =>
      if !firstInstanceCourt.isEmpty && f.firstInstanceCourtName == firstInstanceCourt then
        venueOf "Bezirk des Sitzes des Prozessgerichts im ersten Rechtszug" f.districtOfFirstInstanceCourt
      else (none, proceduralPremise "Sitzbezirk des konkret erstinstanzlich zuständigen Prozessgerichts ist offen" .unknown)
    | stay => venueOf "Inländischer Aufenthaltsort bei fehlendem inländischem Wohnsitz" stay
  | home => venueOf "Inländischer Wohnsitz" home

structure CivilJudgment where
  subject : AffidavitRef
  title : String
  judgment : Occurrence
  firstInstanceCourt : String
  ordersThisCivilAffidavit : Evidence := .unknown
  procedurallyEnforceable : Evidence := .unknown
  deriving Repr

def CivilJudgment.enforceable (t : CivilJudgment) (ref : AffidavitRef) (asOf : Tick) : Guard := .all [
  .check "Titel und Prozessgericht sind für genau diese zivilrechtliche Versicherung bezeichnet"
    (t.subject == ref && !t.title.isEmpty && !t.firstInstanceCourt.isEmpty),
  t.judgment.observed asOf "Tatsächliche gerichtliche Verurteilung" [],
  proceduralPremise "Der Titel verurteilt den konkret Verpflichteten zur Abgabe dieser bürgerlich-rechtlichen Versicherung"
    t.ordersThisCivilAffidavit,
  proceduralPremise "Vollstreckbarkeit, Ausfertigung und erforderliche Zustellungen nach §§ 704, 724, 750 ZPO sind gesondert geprüft"
    t.procedurallyEnforceable]

structure Hearing where
  subject : AffidavitRef
  title : String
  court : String
  setFor : Tick
  effectivelyScheduledForThisDebtor : Evidence := .unknown
  attendanceHearingConcluded : Evidence := .unknown
  personallyAppeared : Evidence := .unknown
  refusedToSwear : Evidence := .unknown
  deriving Repr

structure EnforcementCase where
  subject : AffidavitRef
  asOf : Tick
  judgment : CivilJudgment
  venue : VenueFacts
  hearing : Record Hearing := {}
  deriving Repr

def EnforcementCase.court (f : EnforcementCase) : Option String × Guard :=
  let title := Guard.all [f.subject.key.identified, f.judgment.enforceable f.subject f.asOf]
  if f.venue.debtor != f.subject.key.obligated then
    (none, .all [title, proceduralPremise "Wohnsitz- und Aufenthaltsakte für den konkret Verpflichteten ist offen" .unknown])
  else
    let (district, venue) := f.venue.executionCourt f.judgment.firstInstanceCourt
    (district, .all [title, venue])

def EnforcementCase.referenceToCoerciveProcedure (f : EnforcementCase) : Guard :=
  let (district, authority) := f.court
  .all [authority,
    f.hearing.guard "Säumnis oder Verweigerung im Termin zur bürgerlich-rechtlichen Versicherung" [] fun h => .all [
      .check "Termin gehört zu dieser Versicherung, dem Titel und dem ausgewählten Vollstreckungsgericht"
        (h.subject == f.subject && h.title == f.judgment.title && district == some h.court),
      .check "Der Termin liegt bei oder nach dem Urteil und bis zum Bewertungszeitpunkt"
        (f.judgment.judgment.atTime ≤ h.setFor && h.setFor ≤ f.asOf),
      proceduralPremise "Termin zur Abgabe dieser Versicherung ist wirksam bestimmt und eröffnet"
        h.effectivelyScheduledForThisDebtor,
      .any [.all [proceduralPremise "Termin war bei der Bewertung hinsichtlich des Erscheinens abgeschlossen" h.attendanceHearingConcluded,
        .deny (proceduralPremise "Der Schuldner ist zum maßgeblichen Termin erschienen" h.personallyAppeared)],
        proceduralPremise "Der Schuldner hat im Termin die Abgabe gerade dieser Versicherung verweigert" h.refusedToSwear]]]

def EnforcementCase.rules (f : EnforcementCase) : List (Branch String) := [
  finding "civil-oath-court-under-section-889-zpo" [] f.subject.describe
    (s!"§ 889 Abs. 1 ZPO ordnet die Abnahme aufgrund des vollstreckbaren Titels dem Amtsgericht als Vollstreckungsgericht zu ({f.court.1.getD "offen"}).")
    f.court.2,
  finding "section-889-refers-to-coercive-procedure-only-after-no-show-or-refusal" [] f.subject.describe
    "Nach § 889 Abs. 2 ZPO verfährt das zuständige Vollstreckungsgericht bei belegtem Nichterscheinen oder belegter Weigerung nach § 888 ZPO."
    f.referenceToCoerciveProcedure (f.hearing.selected.map (·.setFor))]

inductive EnforcementTarget where
  | account | inventoryList | surrenderOfThings | unknown | disputed
  deriving Repr

inductive PerformedBy where
  | anotherPerson | onlyObligated | unknown | disputed
  deriving Repr

structure DocumentaryExecution where
  key : DutyKey
  subjectOfTitle : DutyKey
  asOf : Tick
  title : String
  firstInstanceCourt : String
  applyingCourt : String
  actualApplication : Occurrence
  titleCoversThisTargetAndIsEnforceable : Evidence := .unknown
  stillNotPerformed : Evidence := .unknown
  target : EnforcementTarget := .unknown
  canBePerformedBy : PerformedBy := .unknown
  dependsExclusivelyOnDebtorWill : Evidence := .unknown
  judgmentForServicesUnderServiceContract : Evidence := .unknown
  deriving Repr

def DocumentaryExecution.documents (f : DocumentaryExecution) : Guard := .all [f.key.identified,
  .check "Antrag bei Prozessgericht des ersten Rechtszuges betrifft den Titel zu derselben Pflicht"
    (f.key == f.subjectOfTitle && !f.title.isEmpty && !f.firstInstanceCourt.isEmpty && f.firstInstanceCourt == f.applyingCourt),
  f.actualApplication.observed f.asOf "Wirksamer Vollstreckungsantrag im beurteilten Verfahren" [],
  proceduralPremise "Vollstreckbarer Titel erfasst diesen konkreten Gegenstand und diese Personen" f.titleCoversThisTargetAndIsEnforceable,
  proceduralPremise "Die titulierte Handlung war zum maßgeblichen Zeitpunkt noch nicht erbracht" f.stillNotPerformed,
  proceduralPremise "Tituliert ist die Rechnung oder das Bestandsverzeichnis"
    (match f.target with | .account | .inventoryList => .yes | .surrenderOfThings => .no | .unknown => .unknown | .disputed => .disputed)]

def DocumentaryExecution.route (f : DocumentaryExecution) (substitutable : Bool) : Guard := .all [f.documents,
  proceduralPremise "Dritte können die titulierte Handlung im konkreten Fall vornehmen"
    (match f.canBePerformedBy with
     | .anotherPerson => if substitutable then .yes else .no
     | .onlyObligated => if substitutable then .no else .yes
     | .unknown => .unknown
     | .disputed => .disputed),
  if substitutable then .top else .all [
    proceduralPremise "Die persönliche Handlung hängt ausschließlich vom Willen des Schuldners ab" f.dependsExclusivelyOnDebtorWill,
    .deny (proceduralPremise "Die Verurteilung gilt der Leistung von Diensten aus einem Dienstvertrag"
      f.judgmentForServicesUnderServiceContract)]]

def DocumentaryExecution.rules (f : DocumentaryExecution) : List (Branch String) := [
  finding "documentary-execution-substitutable-under-section-887-zpo" [] f.key.duty
    "Für die konkret als vertretbar beurteilte titulierte Handlung ist beim Prozessgericht des ersten Rechtszuges der Verfahrensweg nach § 887 ZPO eröffnet."
    (f.route true),
  finding "documentary-execution-personal-under-section-888-zpo" [] f.key.duty
    "Für die konkret als nicht vertretbar beurteilte titulierte Handlung aus ausschließlichem Willen des Schuldners ist der Verfahrensweg nach § 888 ZPO eröffnet."
    (f.route false)]

inductive StatementActKind where
  | swornAffidavit | statementReferringToAnAffidavit | other | unknown | disputed
  deriving Repr

/-- Handoff to a separate criminal-law assessment, not an attribution of liability. -/
structure CriminalReviewInput where
  subject : AffidavitRef
  statement : String
  occurrence : Occurrence
  declaredBy : String
  receivingOffice : String
  kind : StatementActKind
  givenBeforeCompetentAcceptanceAuthority : Evidence := .unknown
  swornOrActuallyReferringInThisCase : Evidence := .unknown
  relevantFalsehoodEstablished : Evidence := .unknown
  deriving Repr

def CriminalReviewInput.handoff (r : CriminalReviewInput) (f : AffidavitRef) (asOf : Tick) : Guard :=
  .all [f.key.identified,
    .check "Strafrechtlicher Prüfeingang ist genau dieser Erklärung, Person und Empfangsstelle zugeordnet"
      (r.subject == f && !r.statement.isEmpty && r.declaredBy == f.key.obligated && !r.receivingOffice.isEmpty),
    r.occurrence.observed asOf "Die bezeichnete Erklärung wurde tatsächlich abgegeben" [],
    proceduralPremise "Erklärung wurde vor einer zur Abnahme im Sinne des § 156 StGB zuständigen Behörde abgegeben" r.givenBeforeCompetentAcceptanceAuthority,
    proceduralPremise "Tatsächliche Versicherung an Eides statt oder Aussage unter Berufung darauf im konkreten Vorgang"
      (match r.kind with
       | .swornAffidavit | .statementReferringToAnAffidavit => r.swornOrActuallyReferringInThisCase
       | .other => .no | .unknown => .unknown | .disputed => .disputed),
    proceduralPremise "Rechtlich erhebliche tatsächliche Falschheit ist getrennt von bloßen Sorgfaltszweifeln bezeugt"
      r.relevantFalsehoodEstablished]

def CriminalReviewInput.handoffRule (r : CriminalReviewInput) (f : AffidavitRef) (asOf : Tick) : Branch String :=
  finding "factual-handoff-to-separate-assessment-under-section-156-stgb" [] f.describe
    "Für die gesonderte Prüfung des § 156 StGB sind die konkret bezeichnete Erklärung, die Abnahmestelle und der Falschheitsbefund bestimmt."
    (r.handoff f asOf) (some r.occurrence.atTime)

namespace Examples

private def dated (label : String) (when : Tick) : Occurrence := ⟨label, when, .yes⟩
private def someRecord (entry : α) : Record α := ⟨some entry, .yes⟩
private def missing : Record α := { closed := .yes }

def accountKey : DutyKey := ⟨"Verwaltung A", "Iris", "Nora", "Verwaltung von Miete und Betriebskosten"⟩
def inventoryKey : DutyKey := ⟨"Herausgabepflicht H", "Alma", "Boris", "bezeichneter Bestand aus mehreren Stücken"⟩
def incomeRef : AffidavitRef := ⟨accountKey, .income, "Rechnung R"⟩
def inventoryRef : AffidavitRef := ⟨inventoryKey, .inventory, "Verzeichnis V"⟩

def accountDoc : DocumentEvent := ⟨accountKey, incomeRef.document, accountKey.obligated, accountKey.entitled,
  dated "Rechnung wurde dem Berechtigten vorgelegt" 20, .yes, .yes, .yes, .yes⟩
def submittedInventory : DocumentEvent := ⟨inventoryKey, inventoryRef.document, inventoryKey.obligated, inventoryKey.entitled,
  dated "Verzeichnis tatsächlich vorgelegt" 18, .yes, .yes, .no, .no⟩
def customary : VoucherCase := ⟨accountKey, "erschlossener Betriebskostenbeleg", false, .yes, .yes, .no⟩

def account : Accounting := ⟨accountKey, 60, .yes, .yes, .both, someRecord accountDoc, [customary]⟩
def inventory : Inventory := ⟨inventoryKey, 60, .yes, .yes, .yes, .no, someRecord submittedInventory⟩

def reviewFor (ref : AffidavitRef) (theme : ReviewTopic) : CareReview := ⟨ref, theme, .yes⟩
def request (ref : AffidavitRef) : Demand := ⟨ref, ref.key.entitled, ref.key.obligated,
  dated "Versicherung aus derselben Vorlage wirksam verlangt" 34, .yes⟩

def income : AffidavitCase := ⟨incomeRef, 60, .account account, someRecord (reviewFor incomeRef .income),
  .no, someRecord (request incomeRef)⟩
def possessionInventory : AffidavitCase := ⟨inventoryRef, 60, .inventory inventory, someRecord (reviewFor inventoryRef .inventory),
  .no, someRecord (request inventoryRef)⟩

def courtOrder : CourtAmendmentOrder := ⟨incomeRef, "Änderung für abgeschlossenen Zeitraum T", "Amtsgericht Ost",
  dated "Gericht beschließt konkret geeignete Anpassung" 40, .yes⟩
def amendment : AmendmentCase := ⟨income, courtOrder.court, courtOrder.candidate, .yes, .yes, missing⟩

def protocol : ProtocolRecord := ⟨incomeRef, "Versicherung S", "Amtsgericht Ost",
  dated "Aufnahme in bezeichnete und beigefügte Anlage zum Protokoll" 48, .identifiedAttachment .yes .yes⟩
def swore : SwornAct := ⟨incomeRef, protocol.statement, incomeRef.key.obligated, protocol.court,
  dated "Persönliche und rechtswirksame Abgabe der Versicherung" 45, .yes, .yes, protocol⟩
def costs : TakingCost := ⟨incomeRef, protocol.statement, protocol.court,
  dated "Kosten der Abnahme festgesetzt" 53, .yes, some 5200⟩
def charges : CostCase := ⟨income, someRecord swore, someRecord costs⟩

def venues : VenueFacts := ⟨incomeRef.key.obligated, .court "Amtsgericht Ost", .court "Amtsgericht Nord",
  "Landgericht Mitte", .court "Amtsgericht Mitte"⟩
def verdict : CivilJudgment := ⟨incomeRef, "Titel T", dated "Verurteilung wegen genau dieser Zivilversicherung" 36,
  venues.firstInstanceCourtName, .yes, .yes⟩
def hearing : Hearing := ⟨incomeRef, verdict.title, "Amtsgericht Ost", 48, .yes, .yes, .no, .no⟩
def enforcement : EnforcementCase := ⟨incomeRef, 60, verdict, venues, someRecord hearing⟩

def documentExecution : DocumentaryExecution := {
  key := accountKey, subjectOfTitle := accountKey, asOf := 60,
  title := "Titulierte Rechenschaft R", firstInstanceCourt := venues.firstInstanceCourtName,
  applyingCourt := venues.firstInstanceCourtName, actualApplication := dated "Vollstreckungsantrag gestellt" 54,
  titleCoversThisTargetAndIsEnforceable := .yes, stillNotPerformed := .yes, target := .account,
  canBePerformedBy := .anotherPerson, dependsExclusivelyOnDebtorWill := .no, judgmentForServicesUnderServiceContract := .no
}

def criminal : CriminalReviewInput := ⟨incomeRef, "Eidesstattliche Erklärung S", dated "Tatsächliche Aussage vor der zuständigen Stelle" 44,
  incomeRef.key.obligated, protocol.court, .swornAffidavit, .yes, .yes, .yes⟩

def branch (rules : List (Branch String)) (id : String) : Guard :=
  ((rules.find? (·.id == id)).map (·.guard)).getD Guard.bottom

private def unresolved (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

theorem accountingAndCustomaryVouchersHaveTheirOwnPrerequisites :
  (branch account.rules "owed-ordered-account-of-relevant-flows").established ∧
  (branch ({ account with account := missing }).rules "ordered-account-submitted").established false ∧
  (branch ({ account with account := missing }).rules "customary-voucher-must-be-presented").established ∧
  (branch ({ account with vouchers := [{ customary with customaryIssuance := .no }] }).rules
    "customary-voucher-must-be-presented").established false ∧
  (branch ({ account with flows := .expenses }).rules "owed-ordered-account-of-relevant-flows").established ∧
  (branch ({ account with flows := .neither }).rules "owed-ordered-account-of-relevant-flows").established false := by decide

theorem incomeAffidavitRequiresApplicableCareConcernAndAnActualDemand :
  income.statutorilyOwed.established ∧
  ({ income with review := someRecord (reviewFor incomeRef .expenses) }).statutorilyOwed.established false ∧
  unresolved ({ income with review := { selected := some (reviewFor incomeRef .expenses) } }).statutorilyOwed ∧
  ({ income with demand := missing }).statutorilyOwed.established false ∧
  ({ income with basis := .account { account with account := missing } }).statutorilyOwed.established false ∧
  ({ income with demand := someRecord { request incomeRef with toObligated := "Dritte" } }).statutorilyOwed.established false := by decide

theorem inventoryAlternativesAndTrivialityAreIndependentlyChecked :
  (inventory.scope inventorySource).established ∧
  (({ inventory with dutyToSurrenderCollection := .no, dutyToDiscloseCollection := .yes } : Inventory).scope inventorySource).established ∧
  (({ inventory with legallyQualifyingCollection := .no } : Inventory).scope inventorySource).established false ∧
  possessionInventory.statutorilyOwed.established ∧
  (branch ({ possessionInventory with matterOfMinorImportance := .yes }).rules
    "minor-matter-excludes-inventory-affidavit-correspondingly").established ∧
  (branch ({ income with matterOfMinorImportance := .yes }).rules "minor-matter-excludes-income-affidavit").established ∧
  unresolved ({ possessionInventory with matterOfMinorImportance := .unknown }).statutorilyOwed := by decide

theorem amendmentDiscretionAndAnEffectiveMatchedOrderAreSeparate :
  amendment.mayAmend.established ∧ amendment.effective.established false ∧
  ({ amendment with order := someRecord courtOrder }).effective.established ∧
  ({ amendment with order := someRecord { courtOrder with subject := inventoryRef } }).effective.established false ∧
  ({ amendment with order := someRecord { courtOrder with adopted := dated "vor Verlangen und Vorlage" 19 } }).effective.established false ∧
  unresolved ({ amendment with order := someRecord { courtOrder with legallyEffective := .unknown } }).effective := by decide

theorem protocolAttachmentAndActualTakingBoundTheCharge :
  charges.takingCharges.established ∧
  ({ charges with sworn := missing }).takingCharges.established false ∧
  ({ charges with sworn := someRecord { swore with protocol := { protocol with
     method := .identifiedAttachment .yes .no } } }).takingCharges.established false ∧
  ({ charges with fees := someRecord { costs with acceptedAsLegallyRelatedTakingCost := .no } }).takingCharges.established false ∧
  ({ charges with sworn := someRecord { swore with made := dated "Abnahme vor wirksamem Verlangen" 33 } }).takingCharges.established false ∧
  ((charges.rules.find? (·.id == "taking-costs-actually-incurred-by-demanding-party")).map (·.subject)) = some incomeRef.key.entitled := by decide

theorem forumRequiresActualTitleAndTheOrderedResidenceEvidence :
  enforcement.court.1 = some "Amtsgericht Ost" ∧ enforcement.court.2.established ∧
  ({ enforcement with venue := { venues with domesticResidence := .noLink } }).court.1 = some "Amtsgericht Nord" ∧
  ({ enforcement with venue := { venues with domesticResidence := .noLink, domesticAbode := .noLink } }).court.1 = some "Amtsgericht Mitte" ∧
  unresolved ({ enforcement with venue := { venues with domesticResidence := .unknown } }).court.2 ∧
  unresolved ({ enforcement with judgment := { verdict with procedurallyEnforceable := .unknown } }).court.2 ∧
  unresolved ({ enforcement with venue := { venues with debtor := "Fremde Person" } }).court.2 := by decide

theorem coerciveProcedureRequiresTheMatchingMissedOrRefusedHearing :
  enforcement.referenceToCoerciveProcedure.established ∧
  ({ enforcement with hearing := someRecord { hearing with
     personallyAppeared := .yes, refusedToSwear := .yes } }).referenceToCoerciveProcedure.established ∧
  ({ enforcement with hearing := someRecord { hearing with personallyAppeared := .yes } }).referenceToCoerciveProcedure.established false ∧
  ({ enforcement with hearing := someRecord { hearing with court := "Anderes Amtsgericht" } }).referenceToCoerciveProcedure.established false ∧
  ({ enforcement with hearing := someRecord { hearing with setFor := 61 } }).referenceToCoerciveProcedure.established false ∧
  unresolved ({ enforcement with hearing := someRecord { hearing with attendanceHearingConcluded := .unknown } }).referenceToCoerciveProcedure := by decide

theorem documentaryEnforcementUsesLegalClassificationNotTheNameOfTheDocument :
  (documentExecution.route true).established ∧ (documentExecution.route false).established false ∧
  (({ documentExecution with canBePerformedBy := .onlyObligated, dependsExclusivelyOnDebtorWill := .yes }
    : DocumentaryExecution).route false).established ∧
  (({ documentExecution with target := .surrenderOfThings } : DocumentaryExecution).route true).established false ∧
  unresolved (({ documentExecution with canBePerformedBy := .unknown } : DocumentaryExecution).route true) := by decide

theorem criminalReferralRequiresMoreThanCivilDoubts :
  (criminal.handoff incomeRef 60).established ∧
  (({ criminal with kind := .statementReferringToAnAffidavit } : CriminalReviewInput).handoff incomeRef 60).established ∧
  unresolved (({ criminal with relevantFalsehoodEstablished := .unknown } : CriminalReviewInput).handoff incomeRef 60) ∧
  (({ criminal with givenBeforeCompetentAcceptanceAuthority := .no } : CriminalReviewInput).handoff incomeRef 60).established false ∧
  (criminal.handoff incomeRef 43).established false := by decide

private def demo (id description : String) (rules : List (Branch String)) : PackageCase :=
  ⟨"aos-" ++ id, description, rules, some 60, [], []⟩

private def materialCases : List PackageCase := [
  demo "ordered-account" "Die Verwaltung umfasst Einnahmen und Ausgaben. Die geordnete Rechnung ist dem Berechtigten vorgelegt." account.rules,
  demo "only-expenses-are-managed" "Eine rechtlich rechenschaftspflichtige Verwaltung ist allein mit Ausgaben verbunden. Auch diese Ausgaben sind geordnet zusammenzustellen."
    ({ account with flows := .expenses }).rules,
  demo "no-accountable-financial-activity" "Die verwaltete Angelegenheit umfasst weder Einnahmen noch Ausgaben. Die speziellen Anforderungen des § 259 Abs. 1 greifen für sie nicht."
    ({ account with flows := .neither }).rules,
  demo "vouchers-without-presented-account" "Die Rechnung ist noch nicht vorgelegt. Für den bezeichneten Verwaltungsvorgang werden Belege gewöhnlich erteilt."
    ({ account with account := missing }).rules,
  demo "voucher-unusual" "In der konkret beurteilten Kategorie werden Belege nach feststehender Übung nicht erteilt."
    ({ account with vouchers := [{ customary with customaryIssuance := .no }] }).rules,
  demo "voucher-usual-but-not-yet-presented" "Der Beleg ist üblich und geschuldet. Seine tatsächliche Vorlage ist bewusst verneint." account.rules,
  demo "reason-income-and-demand" "Die für Einnahmen abgegebene Rechnung verursacht rechtlich begutachtete Zweifel an sorgfältiger Erhebung. Die Berechtigte verlangt die vollständige Einnahmenversicherung."
    income.rules,
  demo "concern-only-expenses" "Die abgeschlossene Sorgfaltsakte betrifft allein Ausgaben. Es liegt kein beurteilungsrelevanter Grund wegen der Einnahmen vor."
    ({ income with review := someRecord (reviewFor incomeRef .expenses) }).rules,
  demo "expense-concern-open-income-record" "Ausgabenzweifel sind belegt. Zur Sorgfalt der Einnahmen lässt die nicht abgeschlossene Prüfakte weitere Belege offen."
    ({ income with review := { selected := some (reviewFor incomeRef .expenses) } }).rules,
  demo "income-without-request" "Ein Sorgfaltszweifel ist belegt. Nach der abgeschlossenen Akte wurde die Versicherung noch nicht verlangt."
    ({ income with demand := missing }).rules,
  demo "income-no-reported-account" "Zu einer tatsächlich vorgelegten Rechnung ist kein Beleg vorhanden. Der mögliche Sorgfaltszweifel betrifft einen erst erwarteten Bericht."
    ({ income with basis := .account { account with account := missing } }).rules,
  demo "income-trivial-matter" "Die konkrete Angelegenheit ist von geringer Bedeutung. Die übrigen Voraussetzungen der Einnahmenversicherung wären erfüllt."
    ({ income with matterOfMinorImportance := .yes }).rules,
  demo "inventory-surrender" "Der Verpflichtete muss den rechtlich bestimmten Inbegriff herausgeben. Er hat ein inhaltlich unvollständiges Verzeichnis vorgelegt."
    inventory.rules,
  demo "inventory-disclosure" "Eine rechtlich bestätigte Auskunftspflicht über genau diesen Inbegriff besteht auch ohne Herausgabepflicht."
    ({ inventory with dutyToSurrenderCollection := .no, dutyToDiscloseCollection := .yes }).rules,
  demo "inventory-single-item" "Nur ein konkreter einzelner Gegenstand ist herauszugeben. Ein Inbegriff von Gegenständen ist rechtlich ausdrücklich verneint."
    ({ inventory with legallyQualifyingCollection := .no }).rules,
  demo "inventory-concern-and-request" "Beim tatsächlich vorgelegten Verzeichnis wird mit rechtlich bestätigtem Anlass die Sorgfalt bezweifelt. Der Berechtigte hat die Versicherung verlangt."
    possessionInventory.rules,
  demo "inventory-foreign-review" "Eine Sorgfaltsbeurteilung für eine fremde Rechnungsakte beweist für dieses Verzeichnis nichts. Die Akte zum richtigen Gegenstand ist noch offen."
    ({ possessionInventory with review := { selected := some (reviewFor incomeRef .income) } }).rules,
  demo "inventory-minor" "Die geringe Bedeutung dieser konkreten Angelegenheit ist rechtlich festgestellt. Die entsprechende Anwendung von § 259 Abs. 3 ist entscheidend."
    ({ possessionInventory with matterOfMinorImportance := .yes }).rules,
  demo "inventory-minor-unknown" "Eine einschlägige Verzeichnisversicherung wurde verlangt. Die Bedeutung der Angelegenheit ist noch nicht bewertet."
    ({ possessionInventory with matterOfMinorImportance := .unknown }).rules]

private def proceedingsCases : List PackageCase := [
  demo "amendment-allowed" "Ein geeignetes Änderungsmodell ist für dieselbe Versicherung beim zuständigen Gericht belegt. Ein Beschluss liegt noch nicht vor." amendment.rules,
  demo "amendment-actually-ordered" "Die den konkreten Umständen entsprechende Änderung wird durch das zuständige Gericht wirksam beschlossen."
    ({ amendment with order := someRecord courtOrder }).rules,
  demo "amendment-other-statement" "Der ausgewählte richterliche Beschluss betrifft eine andere Versicherung."
    ({ amendment with order := someRecord { courtOrder with subject := inventoryRef } }).rules,
  demo "amendment-premature" "Ein ausgewählter Beschluss ist vor dem tatsächlich vorgelegten Dokument und dem wirksamen Verlangen datiert."
    ({ amendment with order := someRecord { courtOrder with adopted := dated "vor Vorlage und Verlangen" 19 } }).rules,
  demo "taking-costs-checked" "Nora verlangt die Einnahmenversicherung. Die beurkundete Abnahme ist erfolgt und der konkrete Kostenposten ihr zugeordnet."
    charges.rules,
  demo "costs-no-taking-yet" "Die Versicherung wurde verlangt. Es ist aber bislang keine Abnahme erfolgt und der Kostenposten lässt sich keiner tatsächlichen Abnahme zuordnen."
    ({ charges with sworn := missing }).rules,
  demo "costs-not-for-taking" "Der ausgewählte Kostenposten betrifft allgemeine Prozesskosten statt der Kosten dieser Abnahme."
    ({ charges with fees := someRecord { costs with acceptedAsLegallyRelatedTakingCost := .no } }).rules,
  demo "protocol-attachment-not-marked" "Eine Schrift liegt bei. Das Protokoll bezeichnet sie nicht als Anlage der konkreten eidesstattlichen Erklärung."
    ({ charges with sworn := someRecord { swore with protocol := { protocol with method := .identifiedAttachment .yes .no } } }).rules,
  demo "taking-before-demand" "Die ausgewählte Abnahme liegt vor dem zugeordneten wirksamen Verlangen. Ihre Kosten werden der später verlangenden Person im Modell nicht zugewiesen."
    ({ charges with sworn := someRecord { swore with made := dated "Abnahme vor wirksamem Verlangen" 33 } }).rules,
  demo "enforcement-residence" "Für die bürgerlich-rechtliche Versicherung liegt ein vollstreckbarer Titel vor. Inländischer Wohnsitz und abweichender Aufenthalt sind nachgewiesen."
    enforcement.rules,
  demo "enforcement-abode" "Erst nach belegtem Fehlen eines inländischen Wohnsitzes ist der inländische Aufenthaltsort das Anknüpfungsmerkmal."
    ({ enforcement with venue := { venues with domesticResidence := .noLink }, hearing := missing }).rules,
  demo "enforcement-first-instance-fallback" "Inländischer Wohnsitz und Aufenthaltsort fehlen. Der Sitz des richtigen erstinstanzlichen Prozessgerichts gibt den Amtsgerichtsbezirk vor."
    ({ enforcement with venue := { venues with domesticResidence := .noLink, domesticAbode := .noLink }, hearing := missing }).rules,
  demo "enforcement-unknown-residence" "Ein inländischer Aufenthaltsort ist belegt. Das Bestehen eines inländischen Wohnsitzes bleibt offen."
    ({ enforcement with venue := { venues with domesticResidence := .unknown } }).rules,
  demo "enforcement-first-instance-mismatched" "Die Bezirksakte betrifft ein anderes Gericht als das erstinstanzliche Prozessgericht der Verurteilung."
    ({ enforcement with venue := { venues with
      domesticResidence := .noLink
      domesticAbode := .noLink
      firstInstanceCourtName := "Landgericht Süd" } }).rules,
  demo "enforcement-title-open" "Die materielle Pflicht wird geprüft. Ob der Titel vollstreckbar und ordnungsgemäß zugestellt ist, bleibt eine eigene offene Frage."
    (income.rules ++ ({ enforcement with judgment := { verdict with procedurallyEnforceable := .unknown } }).rules),
  demo "enforcement-no-appearance" "Der ordnungsgemäß bestimmte Termin beim zuständigen Amtsgericht ist abgeschlossen. Der Schuldner ist nicht erschienen." enforcement.rules,
  demo "enforcement-refusal" "Der Schuldner ist erschienen und hat gerade die geschuldete Abgabe der Versicherung verweigert."
    ({ enforcement with hearing := someRecord { hearing with personallyAppeared := .yes, refusedToSwear := .yes } }).rules,
  demo "enforcement-attendance-no-refusal" "Der Schuldner erscheint und verweigert die Abgabe insoweit ausdrücklich nicht."
    ({ enforcement with hearing := someRecord { hearing with personallyAppeared := .yes } }).rules,
  demo "enforcement-foreign-hearing" "Der nachgewiesene Termin gehört zu einem anderen Vollstreckungsgericht."
    ({ enforcement with hearing := someRecord { hearing with court := "Anderes Amtsgericht" } }).rules,
  demo "execution-of-document-substitutable" "Die titulierte Rechnung kann im konkreten Fall durch einen Dritten erstellt werden. Ein Antrag beim Prozessgericht des ersten Rechtszuges ist belegt."
    documentExecution.rules,
  demo "execution-of-document-personal" "Die titulierte Handlung kann nur der Schuldner selbst vornehmen. Sie hängt ausschließlich von seinem Willen ab."
    ({ documentExecution with canBePerformedBy := .onlyObligated, dependsExclusivelyOnDebtorWill := .yes }).rules,
  demo "execution-of-surrender-is-separate" "Der Titel betrifft Herausgabe der Sachen. Die Verfahrensbeurteilung für eine Rechnungs- oder Verzeichnisvorlage bleibt getrennt."
    ({ documentExecution with target := .surrenderOfThings }).rules,
  demo "criminal-handoff-qualifying" "Erklärung vor der zuständigen Stelle, konkrete Pflicht und rechtlich einschlägiger Falschheitsbefund sind belegt. Eine eigenständige Prüfung nach StGB ist möglich."
    [criminal.handoffRule incomeRef 60],
  demo "criminal-handoff-only-suspicion" "Die zivilrechtlich beachtlichen Sorgfaltszweifel tragen eine materielle Versicherungspflicht. Zur tatsächlichen Falschheit liegt kein Beleg vor."
    (income.rules ++ [({ criminal with relevantFalsehoodEstablished := .unknown }).handoffRule incomeRef 60])]

def cases : List PackageCase := materialCases ++ proceedingsCases

end Examples

def package : Package := ⟨"accounting-and-sworn-statements",
  "Rechenschaft, Bestandsverzeichnis und eidesstattliche Versicherung (§§ 259–261 BGB)", Examples.cases⟩

end GermanLegalLean.BGB.AccountingAndSwornStatements
