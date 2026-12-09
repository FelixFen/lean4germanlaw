import GermanLegalLean.Statutes.BGB.AssignmentDebtorProtection

namespace GermanLegalLean.BGB.AssignmentNoticeAndCertificate

open AssignmentDebtorProtection (Transfer TransferKey precedes)
open ClaimReleaseAndAssignment (ClaimFrame)
open PerformanceBreach (Occurrence Record)

abbrev noticeSource := "bgb.409.1.1.assignment-notice-opposable-even-without-effective-transfer"
abbrev equivalentSource := "bgb.409.1.2.equivalent-presentation-by-named-acquirer"
abbrev revocationSource := "bgb.409.2.1.notice-revocation-requires-named-acquirer-consent"
abbrev surrenderSource := "bgb.410.1.1.performance-only-against-delivery-of-certificate"
abbrev rejectionSource := "bgb.410.1.2.prompt-rejection-of-notice-or-reminder-without-certificate"
abbrev writtenNoticeSource := "bgb.410.2.1.written-notice-by-former-creditor-excludes-certificate-rules"

private def gap (message : String) (source : String) : Guard := .fact message .unknown [source]

structure Matter where
  claim : ClaimFrame
  assignment : TransferKey
  deriving Repr

def Matter.scope (m : Matter) (src : String) : Guard := .all [
  m.claim.scope src,
  .check "Angezeigter Vorgang und Gläubigerwechsel sind gerade dieser Forderung zugeordnet"
    (m.claim.portion == m.assignment.claim && !m.assignment.id.isEmpty &&
      !m.assignment.fromCreditor.isEmpty && !m.assignment.toCreditor.isEmpty &&
      m.assignment.fromCreditor != m.assignment.toCreditor)]

structure DirectNotice where
  assignment : TransferKey
  id : String
  announcer : String
  debtor : String
  arrived : Occurrence
  formerCreditorCanBeAttributed : Evidence := .unknown
  announcesThisAssignment : Evidence := .unknown
  inLegallyRequiredWrittenForm : Evidence := .unknown
  deriving Repr

def DirectNotice.scope (n : DirectNotice) (m : Matter) (asOf : Tick) (src : String) : Guard :=
  if n.assignment != m.assignment || n.announcer != m.assignment.fromCreditor ||
      n.debtor != m.assignment.debtor then
    gap "Anzeige ist der konkret abgetretenen Forderung und ihren Personen zuzuordnen" src
  else .all [m.scope src,
    .check "Anzeige ist bezeichnet und Prüfzeitpunkt liegt im Fallhorizont" (!n.id.isEmpty && asOf ≤ m.claim.asOf),
    n.arrived.observed asOf "Die konkrete Abtretungsanzeige ging dem Schuldner zu" [src],
    .fact "Die Anzeige ist im früheren Gläubigerverhältnis genau dieser Person rechtlich zuzurechnen"
      n.formerCreditorCanBeAttributed [src],
    .fact "Die Anzeige bezeichnet diese Abtretung und den angegebenen Erwerber" n.announcesThisAssignment [src]]

structure Certificate where
  assignment : TransferKey
  id : String
  issuer : String
  namedAcquirer : String
  issued : Occurrence
  issuedToNamedAcquirer : Evidence := .unknown
  authenticFromFormerForThisAssignment : Evidence := .unknown
  deriving Repr

def Certificate.scope (c : Certificate) (m : Matter) (asOf : Tick) (src : String) : Guard := .all [
  m.scope src,
  .check "Urkunde betrifft dieselbe Forderung und bezeichnet Aussteller und Erwerber"
    (!c.id.isEmpty && c.assignment == m.assignment && c.issuer == m.assignment.fromCreditor &&
      c.namedAcquirer == m.assignment.toCreditor && asOf ≤ m.claim.asOf),
  c.issued.observed asOf "Ausstellen der konkreten Abtretungsurkunde" [src],
  .fact "Der bisherige Gläubiger hat diese Urkunde rechtlich zurechenbar über diese Abtretung ausgestellt"
    c.authenticFromFormerForThisAssignment [src]]

inductive UseOfCertificate where
  | presentation | delivery
  deriving BEq, Repr

structure CertificateUse where
  certificate : Certificate
  usedBy : String
  showsTo : String
  kind : UseOfCertificate
  occurrence : Occurrence
  rightDocumentActuallyUsed : Evidence := .unknown
  deriving Repr

def CertificateUse.scope (u : CertificateUse) (m : Matter) (kind : UseOfCertificate)
    (asOf : Tick) (src : String) : Guard := .all [
  u.certificate.scope m asOf src,
  .check "Der bezeichnete Erwerber verwendet die Urkunde gegenüber dem konkreten Schuldner"
    (u.usedBy == m.assignment.toCreditor && u.showsTo == m.assignment.debtor && u.kind == kind &&
      u.certificate.issued.atTime ≤ u.occurrence.atTime),
  u.occurrence.observed asOf "Tatsächliche Vorlage oder Aushändigung der bezeichneten Urkunde" [src],
  .fact "Im ausgewiesenen Vorgang wurde genau die qualifizierte Urkunde im rechtlichen Sinn vorgelegt oder ausgehändigt"
    u.rightDocumentActuallyUsed [src]]

inductive Mode where
  | direct (record : DirectNotice)
  | equivalent (record : CertificateUse)
  deriving Repr

def Mode.date : Mode → Tick
  | .direct n => n.arrived.atTime
  | .equivalent n => n.occurrence.atTime

def Mode.source : Mode → String
  | .direct _ => noticeSource
  | .equivalent _ => equivalentSource

def Mode.scope (n : Mode) (m : Matter) (t : Tick) : Guard :=
  match n with
  | .direct r => r.scope m t noticeSource
  | .equivalent r => .all [r.scope m .presentation t equivalentSource,
    .fact "Der Aussteller hat gerade dem in der Urkunde genannten neuen Gläubiger die Urkunde ausgestellt"
      r.certificate.issuedToNamedAcquirer [equivalentSource]]

structure AcquirerConsent where
  assignment : TransferKey
  revocation : String
  byAcquirer : String
  received : Occurrence
  legallyCoversThisWithdrawal : Evidence := .unknown
  deriving Repr

structure Withdrawal where
  assignment : TransferKey
  id : String
  byCreditor : String
  toDebtor : String
  arrived : Occurrence
  afterNoticeAtSharedTime : Evidence := .unknown
  effectiveDeclarationApartFromConsent : Evidence := .unknown
  consent : Option AcquirerConsent := none
  deriving Repr

def Withdrawal.consented (r : Withdrawal) (m : Matter) : Guard :=
  match r.consent with
  | some c =>
    if c.assignment == m.assignment && c.revocation == r.id && c.byAcquirer == m.assignment.toCreditor then
      .all [c.received.observed m.claim.asOf "Tatsächlich erklärte oder erteilte Zustimmung zur Rücknahme" [revocationSource],
        .fact "Zustimmung ist für genau die Rücknahme rechtlich wirksam und ihrem zeitlichen Wirkungsbereich zugeordnet"
          c.legallyCoversThisWithdrawal [revocationSource]]
    else gap "Die Zustimmung des in dieser Anzeige genannten neuen Gläubigers zur konkreten Rücknahme ist offen" revocationSource
  | none => gap "Tatsächliche wirksame Zustimmung des benannten Erwerbers ist gesondert geprüft" revocationSource

def Withdrawal.attempt (r : Withdrawal) (n : Mode) (m : Matter) : Guard := .all [
  n.scope m m.claim.asOf,
  .check "Rücknahme betrifft den Aussteller, die angezeigte Abtretung und den betroffenen Schuldner"
    (r.assignment == m.assignment && !r.id.isEmpty && r.byCreditor == m.assignment.fromCreditor &&
      r.toDebtor == m.assignment.debtor),
  r.arrived.observed m.claim.asOf "Rücknahmeerklärung ist dem Schuldner zugegangen" [revocationSource],
  precedes n.date r.arrived.atTime r.afterNoticeAtSharedTime "Die Rücknahme folgt auf die zugeordnete Anzeige" revocationSource,
  .fact "Die Erklärung trägt die zugeordnete Rücknahme bei Vorliegen der gesetzlichen Zustimmung"
    r.effectiveDeclarationApartFromConsent [revocationSource]]

structure NoticeFacts where
  matter : Matter
  notice : Mode
  effectiveTransfer : Evidence := .unknown
  withdrawal : Record Withdrawal := {}
  deriving Repr

def NoticeFacts.announced (f : NoticeFacts) : Guard := f.notice.scope f.matter f.matter.claim.asOf

def NoticeFacts.withdrawn (f : NoticeFacts) : Guard :=
  f.withdrawal.guard "Rechtlich wirksame Rücknahme dieser Abtretungsanzeige" [revocationSource]
    (fun r => .all [r.attempt f.notice f.matter,r.consented f.matter])

def NoticeFacts.opposable (f : NoticeFacts) : Guard := .all [f.announced,.deny f.withdrawn]

private def emit (id text : String) (m : Matter) (sources : List String) (g : Guard)
    (t : Option Tick := none) : Branch String :=
  ⟨id,sources,m.claim.subject,text,g,if g.established then t else none⟩

def NoticeFacts.findings (f : NoticeFacts) : List (Branch String) :=
  [emit "409-assignment-notice-legally-established"
    "Die konkrete Abtretung ist dem Schuldner angezeigt oder durch entsprechende Vorlage bekannt gegeben."
    f.matter [f.notice.source] f.announced (some f.notice.date),
   emit "409-opposability-starts-with-proper-notice"
     "Mit dem gehörigen Anzeigevorgang muss der anzeigende Gläubiger die angezeigte Abtretung dem Schuldner gegenüber gegen sich gelten lassen."
     f.matter [noticeSource,f.notice.source] f.announced (some f.notice.date),
   emit "409-notice-remains-opposable-in-relation-to-debtor"
    "Der anzeigende Gläubiger muss die angezeigte Abtretung im Verhältnis zum Schuldner gegen sich gelten lassen."
    f.matter [noticeSource,f.notice.source,revocationSource] f.opposable (some f.matter.claim.asOf),
   emit "409-notice-remains-opposable-despite-missing-transfer"
    "Der anzeigende Gläubiger muss die Anzeige trotz fehlender wirklicher Abtretung gegen sich gelten lassen."
    f.matter [noticeSource,f.notice.source] (.all [f.opposable,.deny (.fact "Die behauptete Abtretung ist tatsächlich wirksam"
      f.effectiveTransfer [noticeSource])]) (some f.matter.claim.asOf),
   emit "409-withdrawal-with-named-acquirer-consent"
     "Die Rücknahme der Anzeige mit Zustimmung des darin bezeichneten neuen Gläubigers ist im festgestellten Umfang wirksam."
     f.matter [revocationSource] f.withdrawn]

inductive ActKind where
  | termination | reminder
  deriving BEq, Repr

structure CreditorAct where
  assignment : TransferKey
  id : String
  kind : ActKind
  fromCreditor : String
  toDebtor : String
  arrived : Occurrence
  concernsThisDebt : Evidence := .unknown
  deriving Repr

structure Rejection where
  assignment : TransferKey
  act : String
  byDebtor : String
  toCreditor : String
  arrived : Occurrence
  missingCertificateAsReason : Evidence := .unknown
  withoutCulpableDelay : Evidence := .unknown
  correctLegalRejection : Evidence := .unknown
  afterActAtSharedTime : Evidence := .unknown
  deriving Repr

structure WrittenNoticeEvidence where
  notice : DirectNotice
  validFrom : Tick
  validThrough : Tick
  stillEffectiveInThisInterval : Evidence := .unknown
  deriving Repr

structure ProductionForAct where
  use : CertificateUse
  act : String
  legallyCountsAsProductionForThisAct : Evidence := .unknown
  deriving Repr

structure CertificateFacts where
  transfer : Transfer
  atTime : Tick
  writtenNotice : Record WrittenNoticeEvidence := {}
  handing : Record CertificateUse := {}
  production : Record ProductionForAct := {}
  act : Option CreditorAct := none
  rejection : Option Rejection := none
  performanceOtherwiseDue : Evidence := .unknown
  deriving Repr

def CertificateFacts.matter (f : CertificateFacts) : Matter := ⟨f.transfer.frame,f.transfer.key⟩

def CertificateFacts.scope (f : CertificateFacts) (time : Tick) (src : String) : Guard := .all [
  f.transfer.scope src,
  .check "Prüfzeitpunkt liegt frühestens beim Wirksamwerden der Abtretung" (f.transfer.boundary.atTime ≤ time),
  if time ≤ f.transfer.frame.asOf then .top
  else gap "Die Abtretungsakte deckt den späteren Bewertungszeitpunkt ab" src]

def CertificateFacts.written (f : CertificateFacts) (t : Tick) : Guard :=
  f.writtenNotice.guard "Schriftliche Abtretungsanzeige durch den bisherigen Gläubiger" [writtenNoticeSource]
    (fun n =>
      let src := writtenNoticeSource
      let sameTime := n.validFrom ≤ t && t ≤ n.validThrough
      .all [n.notice.scope f.matter t src,
        .fact "Gerade diese dem Schuldner zugegangene Anzeige des bisherigen Gläubigers wahrt die gesetzliche Schriftlichkeit"
          n.notice.inLegallyRequiredWrittenForm [src],
        if sameTime then
          .fact "Fortgeltung der schriftlichen Anzeige ist am maßgeblichen Zeitpunkt nach rechtlicher Prüfung belegt"
            n.stillEffectiveInThisInterval [src]
        else gap "Die fortbestehende Wirkung dieser schriftlichen Anzeige am maßgeblichen Zeitpunkt ist offen" src])

def CertificateFacts.handed (f : CertificateFacts) : Guard :=
  f.handing.guard "Tatsächliche Aushändigung der konkreten qualifizierten Urkunde" [surrenderSource]
    (fun c => c.scope f.matter .delivery f.atTime surrenderSource)

def CertificateFacts.mayRequireDelivery (f : CertificateFacts) : Guard := .all [
  f.scope f.atTime surrenderSource,
  .fact "Leistung an den neuen Gläubiger ist im Übrigen zur Prüfung fällig" f.performanceOtherwiseDue [surrenderSource],
  .deny (f.written f.atTime)]

def CreditorAct.scope (r : CreditorAct) (f : CertificateFacts) : Guard := .all [
  f.scope r.arrived.atTime rejectionSource,
  .check "Kündigung oder Mahnung betrifft diese Abtretung, ihren Erwerber und denselben Schuldner"
    (r.assignment == f.transfer.key && !r.id.isEmpty && r.fromCreditor == f.transfer.key.toCreditor &&
      r.toDebtor == f.transfer.key.debtor),
  r.arrived.observed f.atTime "Konkrete Kündigung oder Mahnung des neuen Gläubigers" [rejectionSource],
  .fact "Der bezeichnete Vorgang wurde rechtlich als Kündigung oder Mahnung dieser Schuld eingeordnet" r.concernsThisDebt [rejectionSource]]

def Rejection.scope (r : Rejection) (acted : CreditorAct) (f : CertificateFacts) : Guard := .all [
  .check "Zurückweisung des Schuldners betrifft exakt die bezeichnete Erklärung des neuen Gläubigers"
    (r.assignment == acted.assignment && r.act == acted.id && r.byDebtor == acted.toDebtor &&
      r.toCreditor == acted.fromCreditor),
  r.arrived.observed f.atTime "Tatsächliche Zurückweisung gegenüber dem neuen Gläubiger" [rejectionSource],
  precedes acted.arrived.atTime r.arrived.atTime r.afterActAtSharedTime
    "Die Zurückweisung folgt auf die konkrete Erklärung" rejectionSource,
  .fact "Schuldner hat die konkrete Zurückweisung mit der fehlenden Urkunde begründet" r.missingCertificateAsReason [rejectionSource],
  .fact "Zurückweisung ist für genau diese Erklärung rechtlich unverzüglich" r.withoutCulpableDelay [rejectionSource],
  .fact "Die Erklärung trägt in der einschlägigen Lage die zugeordnete Zurückweisung" r.correctLegalRejection [rejectionSource]]

def CertificateFacts.withoutProduction (f : CertificateFacts) (r : CreditorAct) : Guard :=
  .deny (f.production.guard "Vorlage einer passenden Urkunde für genau diese Erklärung" [rejectionSource]
    (fun c =>
      if c.act != r.id then gap "Urkundennachweis muss der konkreten Kündigung oder Mahnung zugeordnet sein" rejectionSource
      else .all [c.use.scope f.matter c.use.kind r.arrived.atTime rejectionSource,
        .fact "Die Urkunde wurde gerade für diese Erklärung nach rechtlicher Prüfung ordnungsgemäß vorgelegt"
          c.legallyCountsAsProductionForThisAct [rejectionSource]]))

def CertificateFacts.ineffectiveAct (f : CertificateFacts) : Guard :=
  match f.act, f.rejection with
  | some a, some r => .all [f.scope f.atTime rejectionSource,a.scope f,.deny (f.written a.arrived.atTime),
    f.withoutProduction a,r.scope a f]
  | _, _ => gap "Konkrete Kündigung oder Mahnung und begründete Zurückweisung sind gesondert belegt" rejectionSource

def CertificateFacts.findings (f : CertificateFacts) : List (Branch String) :=
  [emit "410-performance-only-in-exchange-for-certificate"
    "Der Schuldner schuldet die Leistung an den neuen Gläubiger nur gegen Aushändigung der bezeichneten Abtretungsurkunde."
    f.matter [surrenderSource,writtenNoticeSource] f.mayRequireDelivery (some f.atTime),
   emit "410-certificate-remains-to-be-handed"
    "Das Recht, die Leistung bis zur Aushändigung zu verweigern, greift im ausgewiesenen Umfang noch."
    f.matter [surrenderSource,writtenNoticeSource] (.all [f.mayRequireDelivery,.deny f.handed]) (some f.atTime),
   emit "410-act-ineffective-on-prompt-rejection-because-no-certificate"
    "Die Kündigung oder Mahnung des neuen Gläubigers ist wegen fehlender Urkunde und zugeordneter unverzüglicher Zurückweisung unwirksam."
    f.matter [rejectionSource,writtenNoticeSource] f.ineffectiveAct (f.rejection.map (·.arrived.atTime)),
   emit "410-written-notice-excludes-certificate-rules"
    "Die schriftliche Anzeige durch den bisherigen Gläubiger schließt die hier geprüften Pflichten zur Vorlage und Aushändigung aus."
    f.matter [writtenNoticeSource] (.all [f.scope f.atTime writtenNoticeSource,f.written f.atTime]) (some f.atTime)]

namespace Examples

private def seller := "Verkäuferin Zora"
private def successor := "Forderungserwerber Lian"
private def debtor := "Käufer Tilo"
private def event (name : String) (t : Tick) : Occurrence := ⟨name,t,.yes⟩
private def exact {α : Type} (document : α) : Record α := ⟨some document,.yes⟩
private def absent {α : Type} : Record α := ⟨none,.yes⟩

private def claim : ClaimReleaseAndAssignment.PartRef :=
  ⟨⟨"Kaufpreis K","Kaufvertrag vom t12",debtor,seller⟩,.whole⟩
private def frame : ClaimFrame := ⟨claim,112,.yes,.yes⟩
private def agreement : ClaimReleaseAndAssignment.Agreement :=
  ⟨"Abtretung A",seller,successor,claim,event "Abtretung geschlossen" 32,.yes,.yes⟩
private def assignment : ClaimReleaseAndAssignment.Assignment :=
  ⟨frame,agreement,⟨claim,seller,32,.yes⟩,.existing (event "Forderung entstanden" 12) .yes,.none .yes,
    some ⟨claim,successor,seller,32,.no⟩,.ruledOut .yes,absent,absent,.unknown,
    some ⟨claim,agreement.id,32,.ordinaryProperty,.yes⟩⟩
private def actualTransfer : Transfer := .contract assignment (event "Abtretung wirksam" 32)
private def m : Matter := ⟨frame,actualTransfer.key⟩

private def notified : DirectNotice :=
  ⟨m.assignment,"Anzeige AN",seller,debtor,event "Schuldner unterrichtet" 53,.yes,.yes,.no⟩
private def announced : NoticeFacts := ⟨m,.direct notified,.no,absent⟩
private def instrument : Certificate :=
  ⟨m.assignment,"Urkunde U",seller,successor,event "Abtretungsurkunde ausgestellt" 40,.yes,.yes⟩
private def shown : CertificateUse := ⟨instrument,successor,debtor,.presentation,event "Urkunde vorgelegt" 61,.yes⟩
private def equivalent := { announced with notice := .equivalent shown }
private def wrongPresenter := {equivalent with notice := .equivalent {shown with usedBy := "Unbeteiligte R"}}
private def wrongIssue := {equivalent with
  notice := .equivalent {shown with certificate := {instrument with issuedToNamedAcquirer := .no}}}
private def withdrawal : Withdrawal := ⟨m.assignment,"Rücknahme R",seller,debtor,event "Rücknahme zugegangen" 87,
  .unknown,.yes,some ⟨m.assignment,"Rücknahme R",successor,event "Wirksame Zustimmung" 84,.yes⟩⟩
private def revoked := {announced with withdrawal := exact withdrawal}
private def noApproval : Withdrawal := {withdrawal with consent := none}
private def refusedApproval : Withdrawal := {withdrawal with
  consent := some ⟨m.assignment,withdrawal.id,successor,event "Zustimmung ausdrücklich verweigert" 84,.no⟩}

private def act : CreditorAct := ⟨m.assignment,"Mahnung MA",.reminder,successor,debtor,event "Mahnung zugegangen" 74,.yes⟩
private def returned : Rejection := ⟨m.assignment,act.id,debtor,successor,event "Zurückweisung zugegangen" 75,
  .yes,.yes,.yes,.unknown⟩
private def needsCertificate : CertificateFacts :=
  ⟨actualTransfer,105,absent,absent,absent,some act,some returned,.yes⟩
private def written : WrittenNoticeEvidence := ⟨{notified with inLegallyRequiredWrittenForm := .yes},53,112,.yes⟩
private def withWriting := {needsCertificate with writtenNotice := exact written}
private def oralOnly : CertificateFacts := {needsCertificate with
  writtenNotice := exact {written with notice := notified} }
private def shownForAct : ProductionForAct := ⟨{shown with occurrence := act.arrived},act.id,.yes⟩
private def withProof := {needsCertificate with production := exact shownForAct}
private def withDelivery := {needsCertificate with
  handing := exact {shown with kind := .delivery,occurrence := event "Original ausgehändigt" 86} }
private def atSameTime : CertificateFacts := {needsCertificate with
  rejection := some {returned with arrived := event "Gleiche Zeitmarke" act.arrived.atTime} }
private def beyondDossier : CertificateFacts := {needsCertificate with
  atTime := 120
  rejection := some {returned with arrived := event "Schuldner reagiert nach Ende der Fallakte" 118} }

theorem announcementBindsTheNotifyingCreditorIndependentlyOfActualTransfer :
    announced.opposable.established = true ∧
    ({announced with effectiveTransfer := .unknown} : NoticeFacts).opposable.established = true ∧
    equivalent.opposable.established = true ∧ wrongPresenter.opposable.established false = true ∧
    wrongIssue.opposable.established false = true := by decide

theorem revocationRequiresTheConsentOfTheNamedAcquirerForThatWithdrawal :
    revoked.withdrawn.established = true ∧ revoked.opposable.established false = true ∧
    ({announced with withdrawal := exact noApproval} : NoticeFacts).withdrawn.established = false ∧
    ({announced with withdrawal := exact noApproval} : NoticeFacts).opposable.established false = false ∧
    ({announced with withdrawal := exact refusedApproval} : NoticeFacts).opposable.established = true := by decide

theorem deliveryAndTheWrittenNotificationExceptionHaveTheirOwnRequirements :
    needsCertificate.mayRequireDelivery.established = true ∧ needsCertificate.handed.established false = true ∧
    withDelivery.handed.established = true ∧ withProof.handed.established false = true ∧
    withWriting.mayRequireDelivery.established false = true ∧ oralOnly.mayRequireDelivery.established = true := by decide

theorem rejectingAConcreteActRequiresNoProductionAndCorrectPromptReason :
    needsCertificate.ineffectiveAct.established = true ∧
    withProof.ineffectiveAct.established false = true ∧
    withWriting.ineffectiveAct.established false = true ∧
    (({needsCertificate with rejection := some {returned with withoutCulpableDelay := .no}} : CertificateFacts).ineffectiveAct).established false = true ∧
    (({needsCertificate with rejection := some {returned with missingCertificateAsReason := .no}} : CertificateFacts).ineffectiveAct).established false = true ∧
    (({needsCertificate with production := exact {shownForAct with act := "Andere Mahnung"}} : CertificateFacts).ineffectiveAct).established false = false ∧
    atSameTime.ineffectiveAct.established = false ∧
    beyondDossier.ineffectiveAct.established = false ∧ beyondDossier.ineffectiveAct.established false = false := by decide

private def demo (id description : String) (branches : List (Branch String)) : PackageCase :=
  { id := "abtretungsurkunde-" ++ id,description,findings := branches,asOf := some frame.asOf }
private def noticeCase (id description : String) (f : NoticeFacts) :=
  demo id description f.findings
private def certificateCase (id description : String) (f : CertificateFacts) :=
  { (demo id description f.findings) with
    asOf := some f.atTime
    issues := if f.atTime ≤ f.transfer.frame.asOf then [] else
      ["Die bezeichnete Abtretungsakte endet vor dem Bewertungszeitpunkt. Für die spätere Prüfung fehlen fortgeschriebene Belege."] }

def cases : List PackageCase := [
  noticeCase "anzeige-ohne-abtretung" "Zora hat Tilo einen Gläubigerwechsel zugunsten Lians angezeigt. Die bezeichnete Abtretung ist rechtlich ausgeblieben." announced,
  noticeCase "wirksamkeit-der-abtretung-offen" "Zoras mitgeteilte Abtretung ist in ihrer Durchführung offen. Die Anzeige selbst ist gehörig belegt." {announced with effectiveTransfer := .unknown},
  noticeCase "urkunde-vorgelegt" "Zora stellte Lian die auf ihn lautende Urkunde aus. Lian zeigt genau diese Urkunde Tilo." equivalent,
  noticeCase "urkunde-fremde-vorlagestelle" "Die Urkunde wurde nicht vom in ihr genannten Erwerber verwendet." wrongPresenter,
  noticeCase "urkunde-nicht-an-erwerber-ausgestellt" "Lian zeigt eine Urkunde, die Zora ihm nach dem Sachverhalt nicht ausgestellt hat." wrongIssue,
  noticeCase "ruecknahme-mit-zustimmung" "Lian stimmt der konkret bezeichneten Rücknahme zu. Zoras Rücknahmeerklärung geht Tilo zu." revoked,
  noticeCase "ruecknahme-zustimmung-offen" "Zora erklärt die Rücknahme. Die Zustimmung des in der Anzeige benannten Lian ist ungeklärt." {announced with withdrawal := exact noApproval},
  noticeCase "ruecknahme-zustimmung-verweigert" "Der benannte Lian hat einer Rücknahme ausdrücklich nicht zugestimmt." {announced with withdrawal := exact refusedApproval},
  certificateCase "leistung-gegen-aushaendigung" "Die Abtretung ist wirksam. Die vollständig geprüfte Akte schließt schriftliche Anzeige und Aushändigung der Urkunde aus." needsCertificate,
  certificateCase "aushaendigung-erfuellt-bedingung" "Lian händigt Tilo das konkrete Original bei t86 tatsächlich aus." withDelivery,
  certificateCase "schriftliche-anzeige" "Zora hatte die Abtretung zuvor wirksam schriftlich angezeigt." withWriting,
  certificateCase "muendliche-anzeige" "Zora zeigte die Abtretung mündlich an. Schriftlichkeit ist nach dem Fallbeleg ausgeschlossen." oralOnly,
  certificateCase "mahnung-mit-vorlage" "Lian legt Tilo bei der Mahnung die rechtlich passende Urkunde vor. Eine Aushändigung ist ausgeblieben." withProof,
  certificateCase "mahnung-verspaetet-zurueckgewiesen" "Tilo weist die Mahnung wegen der fehlenden Urkunde zurück. Die Zurückweisung ist nach Fallwürdigung verspätet." {needsCertificate with rejection := some {returned with withoutCulpableDelay := .no}},
  certificateCase "kuendigung-unverzueglich-zurueckgewiesen" "Lian kündigt ohne Vorlage einer passenden Urkunde. Tilo weist die genau bezeichnete Kündigung fristgerecht aus diesem Grund zurück." {needsCertificate with act := some {act with kind := .termination}},
  certificateCase "fremde-vorlage-stuetzt-keine-ablehnung" "Die vorgelegte Urkunde ist einer anderen Mahnung zugeordnet. Ob ein qualifizierter Vorlagenachweis für die geprüfte Mahnung besteht, bleibt offen." {needsCertificate with production := exact {shownForAct with act := "Andere Mahnung"}},
  certificateCase "spaetere-zurueckweisung-ausserhalb-der-fallakte"
    "Für die bei t120 bewertete spätere Zurückweisung endet der belegte Verlauf der Abtretungsakte bereits bei t112." beyondDossier,
  certificateCase "geteilte-zeitmarke" "Mahnung und Zurückweisung fallen in dieselbe Zeitmarke. Ihre Reihenfolge ist offen." atSameTime]

end Examples

def package : Package := ⟨"assignment-notice-and-certificate", "Abtretungsanzeige und Abtretungsurkunde", Examples.cases⟩

end GermanLegalLean.BGB.AssignmentNoticeAndCertificate
