import GermanLegalLean.Statutes.BGB.AssociationRegisterChanges
import GermanLegalLean.Statutes.BGB.Form

namespace GermanLegalLean.BGB.AssociationRegisterProcedure

open PerformanceBreach (Occurrence Record)

abbrev headcountSource := "bgb.72.1.written-membership-certificate"
abbrev underThreeSource := "bgb.73.1.withdrawal-on-board-application"
abbrev officialWithdrawalSource := "bgb.73.1.withdrawal-ex-officio-after-three-months"
abbrev registerEndingSource := "bgb.74.1.1.register-ending-or-withdrawal"
abbrev registerVoluntarySource := "bgb.74.2.1.board-files-voluntary-ending"
abbrev dissolutionCopySource := "bgb.74.2.2.copy-of-dissolution-resolution"
abbrev recordOpeningSource := "bgb.75.1.1.record-insolvency-opening"
abbrev recordDenialSource := "bgb.75.1.1.record-final-denial"
abbrev unresolvedReferenceSource := "bgb.75.1.1.dissolution-reference-to-42-2-1"
abbrev historicalReferenceSource := "bgb.75.1.1.historical-referral-to-42-1-1"
abbrev revocationSource := "bgb.75.1.2.1.revoked-opening-order"
abbrev interimAdministrationSource := "bgb.75.1.2.2.interim-administration-and-security"
abbrev ownAdministrationSource := "bgb.75.1.2.3.debtor-administration-and-consent"
abbrev endingProceedingSource := "bgb.75.1.2.4.end-insolvency-proceeding"
abbrev planMonitoringSource := "bgb.75.1.2.5.monitor-insolvency-plan"
abbrev resumeFilingSource := "bgb.75.2.1.board-files-continuation"
abbrev resumeCopySource := "bgb.75.2.2.continuation-resolution-copy"
abbrev liquidatorsEntrySource := "bgb.76.1.1.register-liquidators-and-authority"
abbrev terminalEntrySource := "bgb.76.1.2.register-end-after-liquidation"
abbrev liquidatorInitialFilingSource := "bgb.76.2.1.board-files-liquidators"
abbrev liquidatorExtentSource := "bgb.76.2.2.state-liquidators-authority"
abbrev liquidatorSubsequentFilingSource := "bgb.76.2.3.liquidators-file-changes-and-ending"
abbrev liquidatorResolutionCopySource := "bgb.76.2.4.copy-of-liquidator-appointment"
abbrev liquidatorAuthorityCopySource := "bgb.76.2.4.copy-of-authority-deviation"
abbrev officialLiquidatorSource := "bgb.76.3.1.record-court-appointed-liquidators"
abbrev authenticationSource := "bgb.77.1.1.form-of-register-filings"
abbrev originalOrCopySource := "bgb.77.1.2.filing-original-or-certified-copy"
abbrev videoSource := "bgb.77.2.1.video-authentication-permitted"
abbrev boardFineSource := "bgb.78.1.1.coercive-fine-board"
abbrev liquidatorFineSource := "bgb.78.2.1.coercive-fine-liquidators"

structure MembershipCountRequest where
  association : String
  asOf : Tick
  request : Record Occurrence := {}
  byCompetentCourt : Evidence := .unknown
  certificate : Record Occurrence := {}
  byBoard : Evidence := .unknown
  written : Evidence := .unknown
  identifiesNumberOfMembers : Evidence := .unknown
  deriving Repr

def membershipRequestRules (f : MembershipCountRequest) : List (Branch String) :=
  let scope := Guard.all [.check "Verein identifiziert" (!f.association.isEmpty),
    .fact "Zuständiges Amtsgericht verlangt den Nachweis" f.byCompetentCourt [headcountSource],
    f.request.guard "Amtliches Verlangen zur Mitgliederzahl" [headcountSource]
      (·.observed f.asOf "Verlangen nach Mitgliederbescheinigung" [headcountSource])]
  let submitted := f.certificate.guard "Bescheinigung zur Mitgliederzahl" [headcountSource] fun item => .all [
    item.observed f.asOf "Bescheinigung beim Amtsgericht" [headcountSource],
    f.request.guard "Bezug zum konkreten Verlangen" [headcountSource]
      (·.observed item.atTime "Vorheriges Verlangen" [headcountSource])]
  [⟨"board-must-certify-membership-count", [headcountSource], f.association,
    "Der Vorstand muss die Zahl der Vereinsmitglieder dem Amtsgericht schriftlich bescheinigen.", scope, none⟩,
   ⟨"board-submitted-written-headcount", [headcountSource], f.association,
    "Der Vorstand hat die verlangte schriftliche Bescheinigung über die Mitgliederzahl eingereicht.", .all [scope, submitted,
      .fact "Vom Vorstand abgegeben" f.byBoard [headcountSource], .fact "Schriftlich" f.written [headcountSource],
      .fact "Bescheinigt die Zahl der Vereinsmitglieder" f.identifiesNumberOfMembers [headcountSource]],
    f.certificate.selected.map (·.atTime)⟩]

structure LowMembershipCase where
  association : String
  asOf : Tick
  fellBelowThree : Occurrence
  membersAtAssessment : Option Nat := none
  courtForSeat : Evidence := .unknown
  firstAfterThreeMonths : Option Tick := none
  deadlineLegallyDetermined : Evidence := .unknown
  boardApplication : Record Occurrence := {}
  applicantIsBoard : Evidence := .unknown
  heardBoard : Record Occurrence := {}
  effectiveWithdrawalUnderSection73 : Record Occurrence := {}
  deriving Repr

def lowMembershipRules (f : LowMembershipCase) : List (Branch String) :=
  let s := f.association
  let scope := Guard.all [.check "Verein identifiziert" (!s.isEmpty),
    f.fellBelowThree.observed f.asOf "Absinken der Mitgliederzahl unter drei" [underThreeSource],
    .fact "Amtsgericht ist für diesen Verein zuständig" f.courtForSeat [underThreeSource]]
  let threshold := match f.membersAtAssessment with
    | some count => Guard.check s!"Mitgliederzahl {count} liegt bei der Entscheidung unter drei" (count < 3)
    | none => .fact "Mitgliederzahl bei Prüfung der Entziehung festgestellt" .unknown [underThreeSource]
  let applied (maxTime : Tick) := f.boardApplication.guard "Antrag nach § 73" [underThreeSource] fun motion => .all [
    motion.observed maxTime "Antrag zur Entziehung der Rechtsfähigkeit" [underThreeSource],
    .check "Antrag ab dem Absinken der Mitgliederzahl" (f.fellBelowThree.atTime ≤ motion.atTime),
    .fact "Antrag stammt vom Vorstand" f.applicantIsBoard [underThreeSource]]
  let official := Guard.all [scope, threshold,
    .fact "Ablauf der Dreimonatsfrist ist rechtlich bestimmt" f.deadlineLegallyDetermined [officialWithdrawalSource],
    match f.firstAfterThreeMonths with
    | some first => .all [.check "Dreimonatsfrist beendet" (f.fellBelowThree.atTime < first && first ≤ f.asOf),
        .deny (applied (first - 1))]
    | none => .fact "Erster Zeitpunkt nach der Dreimonatsfrist festgestellt" .unknown [officialWithdrawalSource],
    f.heardBoard.guard "Vorstand angehört" [officialWithdrawalSource] fun hearing => .all [
      hearing.observed f.asOf "Anhörung des Vorstands wegen dieser Entziehung" [officialWithdrawalSource],
      .check "Anhörung im Verfahren nach dem Absinken" (f.fellBelowThree.atTime ≤ hearing.atTime)]]
  [⟨"court-must-withdraw-capacity-on-application", [underThreeSource], s,
    "Das Amtsgericht muss die Rechtsfähigkeit auf den Antrag des Vorstands entziehen.",
    .all [scope, threshold, applied f.asOf], none⟩,
   ⟨"court-must-withdraw-capacity-ex-officio", [officialWithdrawalSource], s,
    "Das Amtsgericht muss die Rechtsfähigkeit nach Fristablauf und Anhörung des Vorstands von Amts wegen entziehen.", official, none⟩,
   ⟨"capacity-withdrawn-under-section-73", [underThreeSource, officialWithdrawalSource], s,
    "Eine wirksame gerichtliche Entziehung der Rechtsfähigkeit nach § 73 ist belegt.",
    .all [scope, f.effectiveWithdrawalUnderSection73.guard "Wirksamer Entziehungsbeschluss" [underThreeSource]
      fun order => .all [order.observed f.asOf "Gerichtliche Entziehung" [underThreeSource],
        .check "Entziehungsbeschluss erging ab Absinken der Mitgliederzahl" (f.fellBelowThree.atTime ≤ order.atTime)]],
    f.effectiveWithdrawalUnderSection73.selected.map (·.atTime)⟩]

inductive EndingBasis where
  | assemblyResolution | expiryOfDuration | capacityWithdrawal | otherDissolution
  deriving BEq, Repr

structure EndingFiling where
  association : String
  asOf : Tick
  basis : EndingBasis
  ending : Occurrence
  boardFiled : Record Occurrence := {}
  copyOfResolutionAttached : Evidence := .unknown
  deriving Repr

def endingFilingRules (f : EndingFiling) : List (Branch String) :=
  let s := f.association
  let scope := Guard.all [.check "Verein identifiziert" (!s.isEmpty),
    f.ending.observed f.asOf "Belegte Auflösung oder Entziehung der Rechtsfähigkeit" [registerEndingSource]]
  let voluntary := Guard.check "Auflösung durch Mitgliederbeschluss oder Ablauf der bestimmten Zeit"
    (f.basis == .assemblyResolution || f.basis == .expiryOfDuration)
  let filed := f.boardFiled.guard "Anmeldung der Auflösung durch den Vorstand" [registerVoluntarySource]
    fun application => .all [application.observed f.asOf "Anmeldung der Auflösung" [registerVoluntarySource],
      .check "Anmeldung betrifft eingetretene Auflösung" (f.ending.atTime ≤ application.atTime)]
  let needsCopy := Guard.all [scope, .check "Auflösungsgrund ist ein Mitgliederbeschluss" (f.basis == .assemblyResolution)]
  [⟨"ending-must-be-entered", [registerEndingSource], s,
    "Die Auflösung oder die Entziehung der Rechtsfähigkeit ist in das Vereinsregister einzutragen.", scope, none⟩,
   ⟨"board-must-file-voluntary-ending", [registerVoluntarySource], s,
    "Der Vorstand muss die bezeichnete Auflösung zur Eintragung anmelden.", .all [scope, voluntary], none⟩,
   ⟨"board-filed-voluntary-ending", [registerVoluntarySource], s,
    "Der Vorstand hat die Auflösung zur Eintragung angemeldet.", .all [scope, voluntary, filed], f.boardFiled.selected.map (·.atTime)⟩,
   ⟨"resolution-copy-required-for-ending-filing", [dissolutionCopySource], s,
    "Aufgrund des Mitgliederbeschlusses muss der Anmeldung eine Abschrift des Auflösungsbeschlusses beigefügt werden.",
    needsCopy, none⟩,
   ⟨"ending-filing-includes-resolution-copy", [dissolutionCopySource], s,
    "Die Anmeldung enthält die Abschrift des Auflösungsbeschlusses.",
    .all [needsCopy, filed, .fact "Einschlägige Abschrift tatsächlich beigefügt" f.copyOfResolutionAttached [dissolutionCopySource]], none⟩]

inductive ProvisionalRestriction where
  | generalProhibition | consentOfAdministrator | none | unknown
  deriving BEq, Repr

inductive InsolvencyEntryKind where
  | opening | finalDenialForLackOfEstate | statedDissolutionReference | revokedOpeningOrder
  | interimAdministrator (restriction : ProvisionalRestriction) | securityMeasureLifted
  | debtorAdministration | debtorAdministrationLifted | specificTransactionsNeedConsent
  | proceedingDiscontinued | proceedingLifted | monitoringPlan | planMonitoringLifted
  deriving Repr

def InsolvencyEntryKind.source : InsolvencyEntryKind → String
  | .opening => recordOpeningSource
  | .finalDenialForLackOfEstate => recordDenialSource
  | .statedDissolutionReference => unresolvedReferenceSource
  | .revokedOpeningOrder => revocationSource
  | .interimAdministrator _ | .securityMeasureLifted => interimAdministrationSource
  | .debtorAdministration | .debtorAdministrationLifted | .specificTransactionsNeedConsent => ownAdministrationSource
  | .proceedingDiscontinued | .proceedingLifted => endingProceedingSource
  | .monitoringPlan | .planMonitoringLifted => planMonitoringSource

structure InsolvencyEntry where
  association : String
  asOf : Tick
  kind : InsolvencyEntryKind
  measure : Occurrence
  concernsSameAssociation : Evidence := .unknown
  deriving Repr

def officialInsolvencyEntryRule (f : InsolvencyEntry) : Branch String :=
  let origin := f.kind.source
  let additional := match f.kind with
    | .interimAdministrator .none => Guard.bottom
    | .interimAdministrator .unknown => .fact "Allgemeines Verfügungsverbot oder Zustimmungsvorbehalt festgestellt"
        .unknown [interimAdministrationSource]
    | .statedDissolutionReference => .fact
        "§ 75 verweist wörtlich auf § 42 Absatz 2 Satz 1. Dort ist eine Insolvenzantragspflicht geregelt. Die Auflösungszuordnung bleibt offen."
        .unknown [unresolvedReferenceSource]
    | _ => .top
  ⟨"insolvency-event-must-be-entered-ex-officio", [origin], f.association,
    s!"Das Ereignis {f.measure.name} ist von Amts wegen in das Vereinsregister einzutragen.",
    .all [.check "Verein identifiziert" (!f.association.isEmpty),
      f.measure.observed f.asOf "Einschlägige gerichtliche Maßnahme" [origin],
      .fact "Maßnahme betrifft diesen Verein" f.concernsSameAssociation [origin], additional], some f.measure.atTime⟩

structure ContinuationFiling where
  association : String
  asOf : Tick
  continuationUnderSection42 : Occurrence
  boardFiling : Record Occurrence := {}
  copyOfContinuationResolution : Evidence := .unknown
  deriving Repr

def continuationFilingRules (f : ContinuationFiling) : List (Branch String) :=
  let s := f.association
  let scope := Guard.all [.check "Verein identifiziert" (!s.isEmpty),
    f.continuationUnderSection42.observed f.asOf "Wirksame Fortsetzung durch Mitgliederbeschluss nach § 42 Absatz 1 Satz 2"
      [resumeFilingSource]]
  [⟨"board-must-file-continuation", [resumeFilingSource], s,
    "Der Vorstand muss die Fortsetzung zur Eintragung anmelden.", scope, none⟩,
   ⟨"continuation-filing-requires-resolution-copy", [resumeCopySource], s,
    "Der Anmeldung der Fortsetzung muss eine Beschlussabschrift beigefügt werden.", scope, none⟩,
   ⟨"continuation-filing-includes-resolution-copy", [resumeCopySource], s,
    "Die Anmeldung des Vorstands enthält die einschlägige Beschlussabschrift.", .all [scope,
      f.boardFiling.guard "Anmeldung der Fortsetzung durch den Vorstand" [resumeFilingSource] fun application => .all [
        application.observed f.asOf "Anmeldung dieser Fortsetzung" [resumeFilingSource],
        .check "Anmeldung liegt ab dem Fortsetzungsbeschluss vor" (f.continuationUnderSection42.atTime ≤ application.atTime)],
      .fact "Abschrift des bezeichneten Fortsetzungsbeschlusses beigefügt" f.copyOfContinuationResolution [resumeCopySource]], none⟩]

inductive InsolvencyReferenceReading where
  | literal | historicalSystematic
  deriving Repr, BEq

structure InsolvencyRegisterDocket where
  insolvency : AssociationDissolution.AssociationInsolvency
  reading : InsolvencyReferenceReading := .literal
  boardFiling : Record Occurrence := {}
  copyOfContinuationResolution : Evidence := .unknown
  deriving Repr

def insolvencyRegisterDocketRules (f : InsolvencyRegisterDocket) : List (Branch String) :=
  let context := f.insolvency
  let s := context.association
  let scope := Guard.check "Verein und sein Insolvenzverfahren sind bezeichnet" !s.isEmpty
  let opening := context.opening.guard "Eröffnung in diesem Insolvenzverfahren" [recordOpeningSource]
    (·.observed context.asOf "Wirksame Eröffnung" [recordOpeningSource])
  let denial := context.finalDenialForLackOfEstate.guard "Rechtskraft der Abweisung in diesem Insolvenzverfahren" [recordDenialSource]
    (·.observed context.asOf "Rechtskräftige Abweisung mangels Masse" [recordDenialSource])
  let consistency := Guard.fact "Akten zu Eröffnung und Abweisung desselben Verfahrens sind vereinbar"
    (if opening.established && denial.established then .disputed else .yes) [recordOpeningSource, recordDenialSource]
  let results := AssociationDissolution.insolvencyRules context
  let dissolutions := results.filter fun finding =>
    finding.id == "opening-dissolves-association" || finding.id == "final-denial-dissolves-association"
  let continuation := Guard.any <| results.filterMap fun finding =>
    if finding.id == "resumption-resolution-effective" || finding.id == "resumed-association-has-capacity"
    then some finding.guard else none
  let openingFound := context.opening.selected.map (·.atTime)
  let denialFound := context.finalDenialForLackOfEstate.selected.map (·.atTime)
  let entryDuties := [
    ⟨"same-docket-opening-must-be-entered", [recordOpeningSource], s,
      "Die in dieser Akte festgestellte Verfahrenseröffnung ist von Amts wegen einzutragen.",
      .all [scope, consistency, opening], openingFound⟩,
    ⟨"same-docket-final-denial-must-be-entered", [recordDenialSource], s,
      "Die rechtskräftige Abweisung mangels Masse aus dieser Akte ist von Amts wegen einzutragen.",
      .all [scope, consistency, denial], denialFound⟩]
  let general := dissolutions.map fun binding =>
    ⟨"section-74-entry-" ++ binding.id, registerEndingSource :: binding.sources, s,
      "Die nach § 42 festgestellte Auflösung des bezeichneten Vereins ist nach § 74 Abs. 1 einzutragen.",
      binding.guard, binding.eventAt⟩
  let specific := match f.reading with
    | .literal => [⟨"literal-dissolution-reference-remains-open", [unresolvedReferenceSource], s,
        "Die amtswegige Eintragung der Auflösung aus der wörtlichen Verweisung bleibt ungeklärt.",
        .all [scope, .fact "§ 42 Absatz 2 Satz 1 regelt die Antragspflicht. Eine Zuordnung zur Auflösung bleibt offen."
          .unknown [unresolvedReferenceSource]], none⟩]
    | .historicalSystematic => dissolutions.map fun binding =>
      ⟨"historical-reading-entry-" ++ binding.id, historicalReferenceSource :: binding.sources, s,
        "Nach der historisch-systematischen Lesart ist die festgestellte Auflösung nach § 42 Abs. 1 Satz 1 zusätzlich von Amts wegen einzutragen.",
        .all [binding.guard, .assumed "Historisch-systematische Lesart von § 75 Abs. 1 Satz 1 anhand BT-Drs. 16/12813 S. 13" true
          [historicalReferenceSource]], binding.eventAt⟩
  let resolution := (context.continuationResolution.map (·.resolution.decision)).getD ⟨"Fortsetzungsbeschluss", 0, .unknown⟩
  let filings := continuationFilingRules ⟨s, context.asOf, resolution, f.boardFiling, f.copyOfContinuationResolution⟩
  entryDuties ++ general ++ specific ++ filings.map fun binding =>
    { binding with guard := .all [continuation, binding.guard] }

inductive LiquidatorRegistrationKind where
  | initial | liquidatorChanged | authorityChanged | ended
  deriving BEq, Repr

inductive LiquidatorAppointmentRoute where
  | boardOffice | memberResolution | court | other | noAppointment | unknown
  deriving BEq, Repr

structure LiquidatorRegistration where
  association : String
  asOf : Tick
  kind : LiquidatorRegistrationKind
  appointmentRoute : LiquidatorAppointmentRoute := .unknown
  event : Occurrence
  aroseDuringLiquidation : Evidence := .unknown
  extentOfAuthorityStated : Evidence := .unknown
  powerDeviatesFromSection48 : Evidence := .unknown
  appointmentResolutionCopy : Evidence := .unknown
  differentPowerInstrumentCopy : Evidence := .unknown
  deriving Repr

def liquidatorFilingRules (f : LiquidatorRegistration) : List (Branch String) :=
  let s := f.association
  let scope := Guard.all [.check "Verein identifiziert" (!s.isEmpty), f.event.observed f.asOf "Liquidationsvorgang" [liquidatorsEntrySource],
    .fact "Vorgang betrifft die Liquidation dieses Vereins" f.aroseDuringLiquidation [liquidatorsEntrySource]]
  let appointment := Guard.check "Erstmalige oder spätere Bestellung eines Liquidators"
    (f.kind == .initial || f.kind == .liquidatorChanged)
  let courtAppointment := Guard.all [appointment, match f.appointmentRoute with
    | .court => .top
    | .unknown => .fact "Gerichtliche Bestellung festgestellt" .unknown [officialLiquidatorSource]
    | _ => .bottom]
  let filingOfAppointee := Guard.all [appointment, .deny courtAppointment, match f.appointmentRoute with
    | .noAppointment => .bottom
    | .unknown => .fact "Neu hinzutretender Liquidator festgestellt" .unknown [liquidatorExtentSource]
    | _ => .top]
  let isInitial := Guard.all [.check "Erstanmeldung der Liquidatoren" (f.kind == .initial), filingOfAppointee]
  let isLater := Guard.all [
    .check "Änderung der Liquidatoren oder Vertretungsmacht beziehungsweise Beendigung"
      (f.kind == .liquidatorChanged || f.kind == .authorityChanged || f.kind == .ended),
    .deny courtAppointment]
  let members := Guard.all [scope, appointment, match f.appointmentRoute with
    | .memberResolution => .top
    | .unknown => .fact "Bestellung durch die Mitgliederversammlung ist festgestellt" .unknown [liquidatorResolutionCopySource]
    | _ => .bottom]
  let varied := Guard.all [scope, .check "Anmeldung erfasst den Umfang dieser Vertretungsmacht" (f.kind != .ended),
    .deny courtAppointment,
    .fact "Die Vertretungsmacht wurde abweichend von § 48 Absatz 3 bestimmt" f.powerDeviatesFromSection48
      [liquidatorAuthorityCopySource]]
  [⟨"liquidators-and-authority-must-be-entered", [liquidatorsEntrySource], s,
    "Liquidatoren und ihre Vertretungsmacht sind in das Vereinsregister einzutragen.",
    .all [scope, .check "Vorgang betrifft Liquidatoren oder Vertretungsmacht" (f.kind != .ended)], none⟩,
   ⟨"end-after-liquidation-must-be-entered", [terminalEntrySource], s,
    "Die Beendigung des Vereins nach der Liquidation ist in das Vereinsregister einzutragen.",
    .all [scope, .check "Beendigung nach Liquidation" (f.kind == .ended)], none⟩,
   ⟨"board-must-file-liquidators", [liquidatorInitialFilingSource], s,
    "Der Vorstand muss die Liquidatoren anmelden.", .all [scope, isInitial], none⟩,
   ⟨"filing-must-state-scope-of-liquidator-authority", [liquidatorExtentSource], s,
    "Bei Anmeldung der Liquidatoren ist der Umfang ihrer Vertretungsmacht anzugeben.", .all [scope, filingOfAppointee], none⟩,
   ⟨"filing-states-scope-of-liquidator-authority", [liquidatorExtentSource], s,
    "In der Anmeldung ist der Umfang der Vertretungsmacht angegeben.", .all [scope, filingOfAppointee,
      .fact "Die Anmeldung gibt den zutreffenden Umfang an" f.extentOfAuthorityStated [liquidatorExtentSource]], none⟩,
   ⟨"liquidators-must-file-change-or-ending", [liquidatorSubsequentFilingSource], s,
    "Die Liquidatoren müssen die bezeichnete Änderung oder die Beendigung zur Eintragung anmelden.",
    .all [scope, isLater], none⟩,
   ⟨"copy-of-member-appointment-required", [liquidatorResolutionCopySource], s,
    "Der Anmeldung der durch die Mitgliederversammlung bestellten Liquidatoren ist eine Abschrift des Beschlusses beizufügen.", members, none⟩,
   ⟨"copy-of-member-appointment-attached", [liquidatorResolutionCopySource], s,
    "Die Abschrift des einschlägigen Bestellungsbeschlusses ist beigefügt.", .all [members,
      .fact "Beschlussabschrift tatsächlich beigefügt" f.appointmentResolutionCopy [liquidatorResolutionCopySource]], none⟩,
   ⟨"copy-of-variation-in-authority-required", [liquidatorAuthorityCopySource], s,
    "Der Anmeldung der abweichenden Vertretungsmacht ist eine Abschrift der Urkunde über die Abweichung beizufügen.", varied, none⟩,
   ⟨"copy-of-variation-in-authority-attached", [liquidatorAuthorityCopySource], s,
    "Der Anmeldung liegt die Abschrift der einschlägigen Urkunde bei.", .all [varied,
      .fact "Abschrift der Urkunde tatsächlich beigefügt" f.differentPowerInstrumentCopy [liquidatorAuthorityCopySource]], none⟩,
   ⟨"court-appointed-liquidators-entered-ex-officio", [officialLiquidatorSource], s,
    "Gerichtlich bestellte Liquidatoren sind von Amts wegen einzutragen.",
    .all [scope, courtAppointment], none⟩]

inductive FilingActor where
  | boardMember | liquidator | other | unknown
  deriving Repr

inductive FilingDocument where
  | original | publiclyCertifiedCopy | uncertifiedCopy | unknown
  deriving Repr

inductive AuthenticationMethod where
  | inPerson | byVideo | anotherLawfulProcedure | unknown
  deriving Repr

structure FilingForm where
  association : String
  document : String
  actor : FilingActor
  authorityForFiling : Evidence := .unknown
  filingToAssociationRegister : Evidence := .unknown
  deliveredToCourt : Evidence := .unknown
  content : GermanLegalLean.BGB.Form.Facts
  method : AuthenticationMethod
  admissibleVideoAuthentication : Evidence := .unknown
  submission : FilingDocument
  deriving Repr

def formRules (f : FilingForm) : List (Branch String) :=
  let s := f.association
  let scope := Guard.all [.check "Verein und konkrete Anmeldung identifiziert" (!s.isEmpty && !f.document.isEmpty),
    .fact "Erklärung ist eine Anmeldung zum Vereinsregister" f.filingToAssociationRegister [authenticationSource]]
  let actor := match f.actor with
    | .boardMember | .liquidator => Guard.fact "Für diese Anmeldung zur Vertretung berechtigt"
        f.authorityForFiling [authenticationSource]
    | .other => Guard.bottom
    | .unknown => .fact "Anmeldende Rolle festgestellt" .unknown [authenticationSource]
  let medium := match f.submission with
    | .original | .publiclyCertifiedCopy => Guard.top
    | .uncertifiedCopy => Guard.bottom
    | .unknown => .fact "Einreichung als Urschrift oder öffentlich beglaubigte Abschrift festgestellt" .unknown [originalOrCopySource]
  let video := match f.method with
    | .byVideo => Guard.all [
        f.content.declarations.every GermanLegalLean.BGB.Form.authenticatedQualifiedElectronic,
        .fact "Beglaubigung entspricht § 40a BeurkG" f.admissibleVideoAuthentication [videoSource]]
    | .inPerson | .anotherLawfulProcedure => Guard.top
    | .unknown => .fact "Verwendetes Beglaubigungsverfahren festgestellt" .unknown [videoSource]
  [⟨"public-authentication-required-for-filing", [authenticationSource], s,
    "Ein für die Anmeldung vertretungsberechtigtes Vorstandsmitglied oder ein solcher Liquidator muss eine öffentlich beglaubigte Erklärung abgeben.",
    scope, none⟩,
   ⟨"video-authentication-legally-permitted", [videoSource], s,
    "Für die Anmeldung ist öffentliche Beglaubigung mittels Videokommunikation nach § 40a BeurkG zulässig.", scope, none⟩,
   ⟨"original-or-certified-copy-submitted", [originalOrCopySource], s,
    "Bei Gericht ist die Urschrift oder eine öffentlich beglaubigte Abschrift eingereicht.",
    .all [scope, medium, .fact "Dokument bei Gericht eingereicht" f.deliveredToCourt [originalOrCopySource]], none⟩,
   ⟨"register-filing-form-requirements-met", [authenticationSource, originalOrCopySource, videoSource], s,
    "Vertretungsrecht, Beglaubigung und Einreichungsform nach § 77 sind für diese Anmeldung belegt.",
    .all [scope, actor, GermanLegalLean.BGB.Form.authenticationForm f.content, video, medium,
      .fact "Dokument bei Gericht eingereicht" f.deliveredToCourt [originalOrCopySource]], none⟩]

inductive EnforcementDuty where
  | boardChange67 | charterChange71 | membershipNumber72 | voluntaryEnding74
  | continuation75 | liquidation76 | other
  deriving BEq, Repr

structure FineCase where
  person : String
  actor : FilingActor
  duty : EnforcementDuty
  appointmentAndDutyApply : Evidence := .unknown
  dutyUnfulfilled : Evidence := .unknown
  courtCompetent : Evidence := .unknown
  proceduralRequirements : Evidence := .unknown
  deriving Repr

def fineRules (f : FineCase) : List (Branch String) :=
  let scope := Guard.all [.check "Verpflichtete Person identifiziert" (!f.person.isEmpty),
    .fact "Einschlägige Stellung der Person und konkrete Pflicht bestehen" f.appointmentAndDutyApply,
    .fact "Die bezeichnete Pflicht wurde noch nicht befolgt" f.dutyUnfulfilled,
    .fact "Amtsgericht zuständig" f.courtCompetent,
    .fact "Verfahrensrechtliche Anforderungen an das gerichtliche Zwangsgeld sind erfüllt" f.proceduralRequirements]
  [⟨"fine-available-for-board-duty", [boardFineSource], f.person,
    "Das Amtsgericht kann zur Durchsetzung der bezeichneten Vorstandspflicht Zwangsgeld festsetzen.", .all [scope,
      .check "Pflicht gehört zur Aufzählung in § 78 Absatz 1" (f.duty != .other),
      match f.actor with | .boardMember => .top | .unknown => .fact "Vorstandsmitglied festgestellt" .unknown | _ => .bottom], none⟩,
   ⟨"fine-available-for-liquidators-duty", [liquidatorFineSource], f.person,
    "Das Amtsgericht kann zur Durchsetzung der bezeichneten Liquidatorenpflicht nach § 76 Zwangsgeld festsetzen.", .all [scope,
      .check "Pflicht des Liquidators nach § 76" (f.duty == .liquidation76),
      match f.actor with | .liquidator => .top | .unknown => .fact "Liquidator festgestellt" .unknown | _ => .bottom], none⟩]

private def actual (event : String) (time : Tick) : Occurrence := ⟨event, time, .yes⟩

private def only (event : α) : Record α := ⟨some event, .yes⟩

private def noneRecorded : Record α := ⟨none, .yes⟩

private def request : MembershipCountRequest := {
  association := "Verein V", asOf := 40, request := only (actual "Verlangen des Amtsgerichts" 12),
  byCompetentCourt := .yes, certificate := only (actual "Schriftliche Mitgliederbescheinigung" 19),
  byBoard := .yes, written := .yes, identifiesNumberOfMembers := .yes }

private def deficit : LowMembershipCase := {
  association := "Verein V", asOf := 40, fellBelowThree := actual "Mitgliederzahl auf zwei vermindert" 10,
  membersAtAssessment := some 2, courtForSeat := .yes, firstAfterThreeMonths := some 25,
  deadlineLegallyDetermined := .yes, boardApplication := noneRecorded, applicantIsBoard := .yes,
  heardBoard := only (actual "Vorstandsanhörung" 28), effectiveWithdrawalUnderSection73 := noneRecorded }

private def ending : EndingFiling := {
  association := "Verein V", asOf := 40, basis := .assemblyResolution,
  ending := actual "Wirksamer Auflösungsbeschluss" 20,
  boardFiled := only (actual "Anmeldung durch den Vorstand" 24), copyOfResolutionAttached := .yes }

private def procedure (kind : InsolvencyEntryKind) (description : String) : InsolvencyEntry := {
  association := "Verein V", asOf := 40, kind, measure := actual description 24, concernsSameAssociation := .yes }

private def officialEvents : List (String × InsolvencyEntryKind × String) :=
  [("opening", .opening, "Eröffnung"), ("denial", .finalDenialForLackOfEstate, "Rechtskräftige Abweisung mangels Masse"),
   ("revoked-opening", .revokedOpeningOrder, "Aufhebung des Eröffnungsbeschlusses"),
   ("interim-ban", .interimAdministrator .generalProhibition, "Vorläufiger Insolvenzverwalter mit Verfügungsverbot"),
   ("interim-consent", .interimAdministrator .consentOfAdministrator, "Vorläufiger Insolvenzverwalter mit Zustimmungsvorbehalt"),
   ("lifted-security", .securityMeasureLifted, "Aufhebung der Sicherungsmaßnahme"),
   ("own-administration", .debtorAdministration, "Anordnung der Eigenverwaltung"),
   ("lifted-own-administration", .debtorAdministrationLifted, "Aufhebung der Eigenverwaltung"),
   ("consent-order", .specificTransactionsNeedConsent, "Zustimmungsvorbehalt für bezeichnete Rechtsgeschäfte"),
   ("discontinued", .proceedingDiscontinued, "Einstellung des Verfahrens"),
   ("lifted", .proceedingLifted, "Aufhebung des Verfahrens"),
   ("plan-monitoring", .monitoringPlan, "Überwachung des Insolvenzplans"),
   ("lifted-monitoring", .planMonitoringLifted, "Aufhebung der Überwachung")]

private def continued : ContinuationFiling := {
  association := "Verein V", asOf := 40, continuationUnderSection42 := actual "Belegter Fortsetzungsbeschluss" 24,
  boardFiling := only (actual "Anmeldung durch den Vorstand" 28), copyOfContinuationResolution := .yes }

private def openedDocket : InsolvencyRegisterDocket := {
  insolvency := {
    association := "Verein Y", asOf := 50, opening := only (actual "Eröffnung" 12),
    finalDenialForLackOfEstate := noneRecorded, charterContinuationWithoutCapacity := .no,
    termination := noneRecorded } }

private def deniedDocket : InsolvencyRegisterDocket := { openedDocket with
  insolvency := { openedDocket.insolvency with
    opening := noneRecorded
    finalDenialForLackOfEstate := only (actual "Rechtskraft der Abweisung mangels Masse" 21) } }

private def continuingWithoutCapacity : InsolvencyRegisterDocket := { openedDocket with
  reading := .historicalSystematic
  insolvency := { openedDocket.insolvency with charterContinuationWithoutCapacity := .yes } }

private def resumedDocket : InsolvencyRegisterDocket := { openedDocket with
  insolvency := { openedDocket.insolvency with
    termination := only (.atDebtorRequest (actual "Einstellung auf Antrag des Schuldners" 25))
    continuationResolution := some {
      resolution := {
        asOf := 45, subject := "Fortsetzung des Vereins Y", body := .members, mode := .inPerson,
        decision := actual "Mitgliederbeschluss über die Fortsetzung" 31, matterInBodyCompetence := .yes }
      concernsAssociationAndMeasure := .yes
      procedure := .otherEffective .yes }
    continuationMajorityMet := .yes }
  boardFiling := only (actual "Anmeldung der Fortsetzung" 36)
  copyOfContinuationResolution := .yes }

private def liquidator : LiquidatorRegistration := {
  association := "Verein V", asOf := 40, kind := .initial, appointmentRoute := .memberResolution,
  event := actual "Mitgliederbestellung" 21,
  aroseDuringLiquidation := .yes, extentOfAuthorityStated := .yes, powerDeviatesFromSection48 := .yes,
  appointmentResolutionCopy := .yes, differentPowerInstrumentCopy := .no }

private def paperForm : Form.Facts := {
  authenticationChoice := .unrestricted, declarations := .single {
    actualDocument := .yes, handwrittenNameSignature := .yes, certifiedPaperSignature := .yes,
    actualElectronicDocument := .no, addedName := .no, ownQualifiedSignature := .no,
    certifiedQualifiedSignature := .no } }

private def electronicForm : Form.Facts := {
  authenticationChoice := .unrestricted, declarations := .single {
    actualElectronicDocument := .yes, addedName := .yes, ownQualifiedSignature := .yes,
    certifiedQualifiedSignature := .yes } }

private def filing : FilingForm := {
  association := "Verein V", document := "Registeranmeldung A", actor := .boardMember,
  authorityForFiling := .yes, filingToAssociationRegister := .yes, deliveredToCourt := .yes,
  content := paperForm, method := .inPerson, submission := .original }

private def byVideo : FilingForm := { filing with
  method := .byVideo, content := electronicForm,
  admissibleVideoAuthentication := .yes, submission := .publiclyCertifiedCopy }

private def fine : FineCase := {
  person := "Ada", actor := .boardMember, duty := .membershipNumber72, appointmentAndDutyApply := .yes,
  dutyUnfulfilled := .yes, courtCompetent := .yes, proceduralRequirements := .yes }

private def status (branch : Branch String) : Evidence :=
  if branch.supported then .yes else if branch.guard.established false then .no else .unknown

private def result (findings : List (Branch String)) (id : String) : Option Evidence :=
  (findings.find? fun b => b.id == id).map status

theorem headcountRequestAndResponseHaveTheirOwnRequirements :
    result (membershipRequestRules request) "board-must-certify-membership-count" = some .yes ∧
    result (membershipRequestRules request) "board-submitted-written-headcount" = some .yes ∧
    result (membershipRequestRules { request with written := .no }) "board-submitted-written-headcount" = some .no ∧
    result (membershipRequestRules { request with certificate := only (actual "Ältere Bescheinigung" 10) })
      "board-submitted-written-headcount" = some .no := by decide

theorem lowMembershipSeparatesMotionAndOfficialHearing :
    result (lowMembershipRules deficit) "court-must-withdraw-capacity-ex-officio" = some .yes ∧
    result (lowMembershipRules { deficit with asOf := 24 }) "court-must-withdraw-capacity-ex-officio" = some .no ∧
    result (lowMembershipRules { deficit with heardBoard := {} }) "court-must-withdraw-capacity-ex-officio" = some .unknown ∧
    result (lowMembershipRules { deficit with boardApplication := {} }) "court-must-withdraw-capacity-ex-officio" = some .unknown ∧
    result (lowMembershipRules { deficit with membersAtAssessment := some 3 }) "court-must-withdraw-capacity-ex-officio" = some .no ∧
    result (lowMembershipRules { deficit with boardApplication := only (actual "Rechtzeitiger Antrag" 22) })
      "court-must-withdraw-capacity-ex-officio" = some .no ∧
    result (lowMembershipRules { deficit with boardApplication := only (actual "Rechtzeitiger Antrag" 22), heardBoard := {} })
      "court-must-withdraw-capacity-on-application" = some .yes := by decide

theorem endingFilingSeparatesThreeGroundsAndTheCopy :
    result (endingFilingRules ending) "ending-filing-includes-resolution-copy" = some .yes ∧
    result (endingFilingRules { ending with basis := .expiryOfDuration }) "board-must-file-voluntary-ending" = some .yes ∧
    result (endingFilingRules { ending with basis := .expiryOfDuration }) "resolution-copy-required-for-ending-filing" = some .no ∧
    result (endingFilingRules { ending with basis := .capacityWithdrawal }) "ending-must-be-entered" = some .yes ∧
    result (endingFilingRules { ending with basis := .capacityWithdrawal }) "board-must-file-voluntary-ending" = some .no := by decide

theorem insolvencyEntryCasesRequireSpecificMeasures :
    (officialEvents.all fun (_, kind, description) => (officialInsolvencyEntryRule (procedure kind description)).supported) = true ∧
    status (officialInsolvencyEntryRule (procedure (.interimAdministrator .none) "Vorläufiger Insolvenzverwalter")) = .no ∧
    status (officialInsolvencyEntryRule (procedure (.interimAdministrator .unknown) "Vorläufiger Insolvenzverwalter")) = .unknown ∧
    status (officialInsolvencyEntryRule (procedure .statedDissolutionReference "Bezeichnete Auflösung")) = .unknown ∧
    result (continuationFilingRules continued) "continuation-filing-includes-resolution-copy" = some .yes ∧
    result (continuationFilingRules { continued with copyOfContinuationResolution := .no })
      "continuation-filing-includes-resolution-copy" = some .no := by decide

theorem literalAndHistoricalDissolutionReadsStaySeparate :
    result (insolvencyRegisterDocketRules openedDocket) "literal-dissolution-reference-remains-open" = some .unknown ∧
    result (insolvencyRegisterDocketRules openedDocket) "section-74-entry-opening-dissolves-association" = some .yes ∧
    result (insolvencyRegisterDocketRules { openedDocket with reading := .historicalSystematic })
      "historical-reading-entry-opening-dissolves-association" = some .yes ∧
    result (insolvencyRegisterDocketRules { deniedDocket with reading := .historicalSystematic })
      "historical-reading-entry-final-denial-dissolves-association" = some .yes ∧
    result (insolvencyRegisterDocketRules continuingWithoutCapacity)
      "historical-reading-entry-opening-dissolves-association" = some .no ∧
    result (insolvencyRegisterDocketRules continuingWithoutCapacity)
      "same-docket-opening-must-be-entered" = some .yes := by decide

theorem continuationFilingUsesThePreviousJudicialExit :
    result (insolvencyRegisterDocketRules resumedDocket) "board-must-file-continuation" = some .yes ∧
    result (insolvencyRegisterDocketRules resumedDocket) "continuation-filing-includes-resolution-copy" = some .yes ∧
    result (insolvencyRegisterDocketRules { resumedDocket with insolvency := { resumedDocket.insolvency with
      termination := only (.atDebtorRequest (actual "Spätere Einstellung" 35)) } })
      "board-must-file-continuation" = some .no ∧
    result (insolvencyRegisterDocketRules { resumedDocket with insolvency := { resumedDocket.insolvency with
      termination := {} } }) "board-must-file-continuation" = some .unknown := by decide

theorem liquidatorFilingDistinguishesAppointmentChangesAndTermination :
    result (liquidatorFilingRules liquidator) "copy-of-member-appointment-attached" = some .yes ∧
    result (liquidatorFilingRules liquidator) "copy-of-variation-in-authority-required" = some .yes ∧
    result (liquidatorFilingRules liquidator) "copy-of-variation-in-authority-attached" = some .no ∧
    result (liquidatorFilingRules { liquidator with appointmentRoute := .court }) "board-must-file-liquidators" = some .no ∧
    result (liquidatorFilingRules { liquidator with appointmentRoute := .court }) "court-appointed-liquidators-entered-ex-officio" = some .yes ∧
    result (liquidatorFilingRules { liquidator with kind := .liquidatorChanged }) "copy-of-member-appointment-attached" = some .yes ∧
    result (liquidatorFilingRules { liquidator with kind := .liquidatorChanged })
      "filing-must-state-scope-of-liquidator-authority" = some .yes ∧
    result (liquidatorFilingRules { liquidator with kind := .liquidatorChanged, appointmentRoute := .noAppointment })
      "filing-must-state-scope-of-liquidator-authority" = some .no ∧
    result (liquidatorFilingRules { liquidator with kind := .liquidatorChanged, appointmentRoute := .court })
      "court-appointed-liquidators-entered-ex-officio" = some .yes ∧
    result (liquidatorFilingRules { liquidator with kind := .liquidatorChanged, appointmentRoute := .court })
      "liquidators-must-file-change-or-ending" = some .no ∧
    result (liquidatorFilingRules { liquidator with kind := .authorityChanged }) "liquidators-must-file-change-or-ending" = some .yes ∧
    result (liquidatorFilingRules { liquidator with kind := .ended }) "end-after-liquidation-must-be-entered" = some .yes := by decide

theorem filingFormRequiresAuthorityAndMatchingAuthentication :
    result (formRules filing) "register-filing-form-requirements-met" = some .yes ∧
    result (formRules byVideo) "register-filing-form-requirements-met" = some .yes ∧
    result (formRules { byVideo with content := paperForm }) "register-filing-form-requirements-met" = some .no ∧
    result (formRules { byVideo with admissibleVideoAuthentication := .unknown })
      "register-filing-form-requirements-met" = some .unknown ∧
    result (formRules { filing with submission := .uncertifiedCopy }) "register-filing-form-requirements-met" = some .no ∧
    result (formRules { filing with actor := .liquidator, authorityForFiling := .no })
      "register-filing-form-requirements-met" = some .no := by decide

theorem fineAppliesOnlyToTheListedDutyAndTheRightRole :
    result (fineRules fine) "fine-available-for-board-duty" = some .yes ∧
    result (fineRules { fine with actor := .liquidator }) "fine-available-for-liquidators-duty" = some .no ∧
    result (fineRules { fine with actor := .liquidator, duty := .liquidation76 }) "fine-available-for-liquidators-duty" = some .yes ∧
    result (fineRules { fine with duty := .other }) "fine-available-for-board-duty" = some .no ∧
    result (fineRules { fine with proceduralRequirements := .unknown }) "fine-available-for-board-duty" = some .unknown := by decide

private def demo (id description : String) (findings : List (Branch String)) (asOf : Tick := 40) : PackageCase :=
  { id := s!"arp-{id}", description, findings, asOf := some asOf }

def package : Package := {
  id := "association-register-procedure", title := "Weitere Registeranmeldungen und Registerverfahren",
  cases := [
    demo "headcount" "Der Vorstand reicht auf ein Verlangen des Amtsgerichts die schriftliche Mitgliederbescheinigung ein." (membershipRequestRules request),
    demo "headcount-oral" "Die Mitgliederzahl wird mitgeteilt. Die Abgabe ist ausdrücklich nicht schriftlich."
      (membershipRequestRules { request with written := .no }),
    demo "withdrawal-official" "Seit dem Absinken auf zwei Mitglieder ist die rechtlich bemessene Dreimonatsfrist verstrichen. Der Vorstand ist angehört."
      (lowMembershipRules deficit),
    demo "withdrawal-before-deadline" "Bei Bewertung vor der rechtlich bestimmten Fristgrenze liegt kein Antrag vor."
      (lowMembershipRules { deficit with asOf := 24 }) 24,
    demo "withdrawal-application" "Der Vorstand hat rechtzeitig die Entziehung beantragt. Die Mitgliederzahl liegt bei zwei."
      (lowMembershipRules { deficit with boardApplication := only (actual "Rechtzeitiger Antrag" 22), heardBoard := {} }),
    demo "withdrawal-application-open" "Die Akte lässt eine fristgerechte Antragstellung offen."
      (lowMembershipRules { deficit with boardApplication := {} }),
    demo "withdrawal-membership-recovered" "Der Verein hat bei Bewertung wieder drei Mitglieder."
      (lowMembershipRules { deficit with membersAtAssessment := some 3 }),
    demo "ending-resolution" "Auflösung durch Mitgliederbeschluss mit dessen Abschrift in der Registeranmeldung." (endingFilingRules ending),
    demo "ending-expiry" "Der Verein ist durch Ablauf der für ihn bestimmten Zeit aufgelöst."
      (endingFilingRules { ending with basis := .expiryOfDuration }),
    demo "ending-after-withdrawal" "Die Rechtsfähigkeit ist entzogen worden."
      (endingFilingRules { ending with basis := .capacityWithdrawal }),
    demo "interim-no-restriction" "Ein vorläufiger Verwalter ist bestellt. Beide zusätzlichen Verfügungsbeschränkungen fehlen ausdrücklich."
      [officialInsolvencyEntryRule (procedure (.interimAdministrator .none) "Vorläufige Verwaltung")],
    demo "interim-restriction-open" "Die Akte lässt offen, ob eine gesetzlich bezeichnete zusätzliche Beschränkung angeordnet ist."
      [officialInsolvencyEntryRule (procedure (.interimAdministrator .unknown) "Vorläufige Verwaltung")],
    demo "insolvency-cross-reference-open" "Die Auflösung ist als Ereignis belegt. Ihre Zuordnung zur in § 75 genannten Regel des § 42 Abs. 2 Satz 1 ist offen."
      [officialInsolvencyEntryRule (procedure .statedDissolutionReference "Bezeichnete Auflösung")],
    demo "docket-literal-reference" "Die Verweisung bleibt wörtlich offen. Eröffnung und Auflösung sind als verschiedene Registergegenstände belegt."
      (insolvencyRegisterDocketRules openedDocket),
    demo "docket-historical-opening" "Die historisch-systematische Lesart bezieht die aus der Verfahrenseröffnung folgende Auflösung ein."
      (insolvencyRegisterDocketRules { openedDocket with reading := .historicalSystematic }),
    demo "docket-historical-denial" "Die historisch-systematische Lesart bezieht die nach Rechtskraft der Abweisung festgestellte Auflösung ein."
      (insolvencyRegisterDocketRules { deniedDocket with reading := .historicalSystematic }),
    demo "docket-historical-continues" "Die Eröffnung ist einzutragen. Der Verein besteht nach einschlägiger Satzung ohne Rechtsfähigkeit fort."
      (insolvencyRegisterDocketRules continuingWithoutCapacity),
    demo "docket-continuation" "Akte derselben Insolvenz mit Eröffnung, qualifizierter Einstellung, anschließender Beschlussfassung und Registeranmeldung."
      (insolvencyRegisterDocketRules resumedDocket),
    demo "docket-continuation-precedes-exit" "Die Mitgliederversammlung beschließt vor der gerichtlichen Einstellung."
      (insolvencyRegisterDocketRules { resumedDocket with insolvency := { resumedDocket.insolvency with
        termination := only (.atDebtorRequest (actual "Spätere Einstellung" 35)) } }),
    demo "continuation" "Eine wirksame Fortsetzung nach § 42 Abs. 1 Satz 2 ist mit Beschlussabschrift angemeldet."
      (continuationFilingRules continued),
    demo "continuation-copy-missing" "Der Fortsetzungsbeschluss ist wirksam. Die Anmeldung enthält die Abschrift nicht."
      (continuationFilingRules { continued with copyOfContinuationResolution := .no }),
    demo "liquidator-initial" "Die von Mitgliedern bestellten Liquidatoren werden für eine abweichende Vertretungsmacht angemeldet. Die Bestellungsabschrift liegt vor."
      (liquidatorFilingRules liquidator),
    demo "liquidator-court" "Gerichtlich bestellte Liquidatoren sind in das Register aufzunehmen."
      (liquidatorFilingRules { liquidator with appointmentRoute := .court }),
    demo "liquidator-replacement-members" "Die Mitglieder wählen während der Liquidation einen Ersatz. Der neue Beschluss liegt als Abschrift vor."
      (liquidatorFilingRules { liquidator with kind := .liquidatorChanged }),
    demo "liquidator-replacement-court" "Das Gericht bestellt während der Liquidation einen Ersatz für einen bisherigen Liquidator."
      (liquidatorFilingRules { liquidator with kind := .liquidatorChanged, appointmentRoute := .court }),
    demo "liquidator-departure" "Ein Liquidator scheidet aus. Die Anmeldung betrifft nur diesen Wechsel ohne neu bestellten Liquidator."
      (liquidatorFilingRules { liquidator with kind := .liquidatorChanged, appointmentRoute := .noAppointment }),
    demo "liquidator-authority-change" "Die Vertretungsmacht der Liquidatoren ändert sich. Die abweichende Urkunde ist beigefügt."
      (liquidatorFilingRules { liquidator with kind := .authorityChanged, differentPowerInstrumentCopy := .yes }),
    demo "liquidation-end" "Die Beendigung des Vereins nach der Liquidation ist festgestellt."
      (liquidatorFilingRules { liquidator with kind := .ended }),
    demo "paper-original" "Eine vertretungsberechtigte Person aus dem Vorstand reicht die öffentlich beglaubigte Erklärung als Urschrift ein."
      (formRules filing),
    demo "certified-copy" "Die Anmeldung ist eine öffentlich beglaubigte Abschrift der nach § 40a BeurkG beglaubigten elektronischen Erklärung."
      (formRules byVideo),
    demo "ordinary-copy-rejected" "Beim Gericht liegt eine unbeglaubigte Abschrift vor."
      (formRules { filing with submission := .uncertifiedCopy }),
    demo "video-condition-open" "Die elektronische Signatur ist beglaubigt. Der Befund zu § 40a BeurkG ist offen."
      (formRules { byVideo with admissibleVideoAuthentication := .unknown }),
    demo "fine-board" "Ein Vorstandsmitglied befolgt ein einschlägiges Verlangen nach § 72 trotz vorliegender Verfahrensvoraussetzungen nicht."
      (fineRules fine),
    demo "fine-liquidator-within-role" "Ein Liquidator befolgt eine eigene Pflicht nach § 76 nicht."
      (fineRules { fine with actor := .liquidator, duty := .liquidation76 }),
    demo "fine-liquidator-other-duty" "Bei einem Liquidator wird allein auf § 72 abgestellt."
      (fineRules { fine with actor := .liquidator })] ++
  officialEvents.map (fun (id, kind, name) => demo s!"insolvency-{id}" s!"Das Ereignis {name} ist für das Verfahren dieses Vereins festgestellt."
    [officialInsolvencyEntryRule (procedure kind name)]) }

end GermanLegalLean.BGB.AssociationRegisterProcedure
