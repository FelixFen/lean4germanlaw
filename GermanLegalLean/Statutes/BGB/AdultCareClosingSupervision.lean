import GermanLegalLean.Statutes.BGB.AdultCareClosingAccounts
import GermanLegalLean.Statutes.BGB.AdultCarePostTermination

namespace GermanLegalLean.BGB.AdultCareClosingSupervision

open AdultCareAppointment
open AdultCareClosingAccounts
open AdultCareTermination (TerminationReview)
open AdultCareJudicialOversight (OfficeKey)
open AdultCareApprovalProcedure (CaseFile before)
open AdultCareDepositBlocking (verifiedAt verifiedEvent)
open AdultCareTransactionApprovals (fact gap report)

abbrev concludingNoticeId := "bgb.1873.1.1.send-concluding-handover-notice"
abbrev postEndActivityId := "bgb.1873.1.2.describe-verified-post-end-activity"
abbrev courtReviewId := "bgb.1873.2.1.review-accounts-substantively-and-arithmetically"
abbrev supplementId := "bgb.1873.2.1.procure-necessary-supplement"
abbrev sendResultId := "bgb.1873.2.2.send-review-result-to-successor"

inductive PostEndBasis where
  | continuation (knowledge : AdultCarePostTermination.Knowledge)
  | urgentDuty (circumstances : AdultCarePostTermination.UrgencyReview)
  | unknown
  | disputed
  deriving Repr

structure PostEndActivity where
  management : AdultCarePostTermination.RecordedManagement
  basis : PostEndBasis
  deriving Repr

private def mutuallyConsistentEnding (a b : TerminationReview) : Guard :=
  let contradict (x y : Guard) :=
    (x.established && y.established false) || (x.established false && y.established)
  if contradict a.byDeath b.byDeath || contradict a.byRevocation b.byRevocation then
    fact postEndActivityId "Die Akten derselben Betreuung widersprechen einander hinsichtlich des maßgeblichen Beendigungsgrundes" .disputed
  else
    match a.endAt,b.endAt with
    | some x,some y => if x == y then .top
      else fact postEndActivityId "Für genau dieses Ende sind widersprüchliche Zeitpunkte dokumentiert" .disputed
    | _,_ => .top

def PostEndActivity.confirmed (a : PostEndActivity) (closing : ClosingReview) : Guard :=
  let r := a.management.review
  let source := postEndActivityId
  match closing.transition,r.ending with
  | .fullEnd endOfOffice,.endOfCare endOfCare =>
    if r.key.care != closing.key.care || r.key.formerOffice != closing.key.former ||
        endOfCare.care.context.asOf != closing.care.context.asOf then
      gap source "Tätigkeit betrifft das vollständige Ende und das konkrete ehemalige Amt"
    else .all [closing.afterDeparture (some r.actionAt) source,
      mutuallyConsistentEnding endOfOffice endOfCare,
      a.management.recorded source,
      match a.basis with
      | .continuation knowledge => r.mayContinue .wholeCareEnds knowledge
      | .urgentDuty circumstances => r.mustHandleUrgent circumstances
      | .unknown => gap source "Die tatsächliche Besorgung beruht auf Befugnis oder Pflicht nach § 1874"
      | .disputed => fact source "Die Zuordnung der Tätigkeit zu § 1874 ist streitig" .disputed]
  | _,_ => .bottom

structure ActivityInventory where
  closing : ClosingKey
  entries : List PostEndActivity
  checkedThrough : Tick
  completeForThisOffice : Evidence := .unknown
  deriving Repr

def ActivityInventory.forCase (a : ActivityInventory) (r : ClosingReview) : Guard :=
  if a.closing != r.key || a.checkedThrough != r.care.context.asOf then
    gap postEndActivityId "Feststellungen zur Fortführung beziehen sich auf das genau bezeichnete frühere Amt und den Aktenstand"
  else r.fullEnd postEndActivityId

private def ActivityInventory.noFurtherUnlisted (a : ActivityInventory) : Guard :=
  .deny (fact postEndActivityId "Es kommt eine noch nicht erfasste Tätigkeit nach § 1874 in Betracht"
    (match a.completeForThisOffice with | .yes => .no | .disputed => .disputed | _ => .unknown))

def ActivityInventory.additionalInformationOwed (a : ActivityInventory) (r : ClosingReview) : Guard :=
  .all [a.forCase r,.any ((a.entries.map (·.confirmed r)) ++ [.deny a.noFurtherUnlisted])]

structure ReportedActivity where
  eventId : String
  affair : String
  factsReportedForThisActivity : Evidence := .unknown
  deriving Repr

structure ConcludingNotice where
  closing : ClosingKey
  document : String
  dispatch : CaseEvent
  dispatchOnBehalfOfResponsibleFormerOffice : Evidence := .unknown
  specifiesWhatHappenedToManagedAssets : Evidence := .unknown
  specifiesWhatHappenedToObtainedDocuments : Evidence := .unknown
  describedActivities : List ReportedActivity := []
  fullContentComparedForTheActivityEntries : Evidence := .unknown
  deriving Repr

def ConcludingNotice.sent (f : ConcludingNotice) (r : ClosingReview) : Guard :=
  let source := concludingNoticeId
  if f.closing != r.key || f.document.isEmpty then
    gap source "Die Schlussmitteilung gehört zum genau bezeichneten beendeten Betreuungsvorgang"
  else .all [r.fullEnd source,
    fact source "Die Übersendung ist der Pflicht aus der vorherigen Bestellung zugeordnet"
      f.dispatchOnBehalfOfResponsibleFormerOffice,
    (verifiedEvent f.dispatch).forSubject r.care.context f.dispatch.actor f.document source
      "Die Übersendung der Schlussmitteilung ist belegt" r.care.context.asOf,
    f.dispatch.forRecipient r.care.court source,
    r.afterDeparture (verifiedAt f.dispatch) source]

def ConcludingNotice.basicContents (f : ConcludingNotice) (r : ClosingReview) : Guard := .all [
  f.sent r,
  fact concludingNoticeId "Mitteilung enthält Angaben zur Herausgabe des gesamten der Verwaltung unterliegenden Vermögens"
    f.specifiesWhatHappenedToManagedAssets,
  fact concludingNoticeId "Mitteilung enthält Angaben zur Herausgabe aller im Rahmen der Betreuung erlangten Unterlagen"
    f.specifiesWhatHappenedToObtainedDocuments]

def ConcludingNotice.describes (f : ConcludingNotice) (a : PostEndActivity) : Guard :=
  let source := postEndActivityId
  .all [before source "Die beschriebene Besorgung ist beim Versand der Schlussmitteilung bereits erfolgt"
      (verifiedAt a.management.event) (verifiedAt f.dispatch) true,
    match f.describedActivities.filter (fun x =>
        x.eventId == a.management.event.eventId && x.affair == a.management.review.affair) with
    | [row] => fact source "Die Schlussmitteilung enthält Angaben genau zu dieser besorgten Angelegenheit"
      row.factsReportedForThisActivity
    | [] =>
      if f.fullContentComparedForTheActivityEntries == .yes then
        .check "Die geprüfte Schlussmitteilung lässt die konkrete Angelegenheit aus" false
      else fact source "Inhalt der Schlussmitteilung zur konkret besorgten Angelegenheit ist noch zu prüfen"
        (if f.fullContentComparedForTheActivityEntries == .disputed then .disputed else .unknown)
    | _ => fact source "Dieselbe konkrete Besorgung ist in der Mitteilung mehrdeutig dargestellt" .disputed]

def ConcludingNotice.activityContents (f : ConcludingNotice) (r : ClosingReview) (a : ActivityInventory) : Guard :=
  .all [f.sent r,a.forCase r,a.noFurtherUnlisted,
    .all (a.entries.map fun entry => .any [.deny (entry.confirmed r),f.describes entry])]

inductive DocumentKind where
  | ordinaryFinalAccount
  | substituteOverview
  deriving BEq, Repr

structure SupervisoryDocument where
  filing : Filing
  kind : DocumentKind
  thisIsTheFinalDocumentForTheChange : Evidence := .unknown
  deriving Repr

def SupervisoryDocument.reviewOwed (f : SupervisoryDocument) (r : ClosingReview) (p : CaseFile ReliefAtDeparture) :
    Guard := .all [r.change courtReviewId,
  f.filing.withCourt r courtReviewId,fact courtReviewId "Die Einreichung ist die für diesen Amtswechsel vorgelegte Abschlussunterlage"
    f.thisIsTheFinalDocumentForTheChange,
  match f.kind with
  | .ordinaryFinalAccount => .top
  | .substituteOverview => r.allowOverviewInstead p]

structure CourtAudit where
  document : SupervisoryDocument
  action : CaseEvent
  substantiveReview : Evidence := .unknown
  arithmeticReview : Evidence := .unknown
  needsSupplement : Evidence := .unknown
  deriving Repr

def CourtAudit.opened (f : CourtAudit) (r : ClosingReview) (p : CaseFile ReliefAtDeparture) (source : String) :
    Guard := .all [f.document.reviewOwed r p,
  (verifiedEvent f.action).forSubject r.care.context r.care.court f.document.filing.document source
    "Das zuständige Betreuungsgericht prüft genau diese Abschlussunterlage" r.care.context.asOf,
  r.afterDeparture (verifiedAt f.action) source,
  before source "Gerichtliches Prüfungsereignis liegt nach Eingang des geprüften Dokuments"
    (verifiedAt f.document.filing.submitted) (verifiedAt f.action)]

def CourtAudit.completed (f : CourtAudit) (r : ClosingReview) (p : CaseFile ReliefAtDeparture) : Guard :=
  .all [f.opened r p courtReviewId,
    fact courtReviewId "Die vorgelegte Abschlussunterlage ist sachlich geprüft" f.substantiveReview,
    fact courtReviewId "Die vorgelegte Abschlussunterlage ist rechnerisch geprüft" f.arithmeticReview]

def CourtAudit.supplementOwed (f : CourtAudit) (r : ClosingReview) (p : CaseFile ReliefAtDeparture) : Guard :=
  .all [f.opened r p supplementId,
    fact supplementId "Aus der Prüfung ergibt sich Ergänzungsbedarf bei genau dieser Unterlage" f.needsSupplement]

structure Supplement where
  closing : ClosingKey
  courtAudit : String
  document : String
  supplemented : CaseEvent
  judicialStepsSecuredTheNecessarySupplement : Evidence := .unknown
  deriving Repr

def Supplement.procured (s : Supplement) (audit : CourtAudit) (r : ClosingReview) (p : CaseFile ReliefAtDeparture) :
    Guard :=
  let source := supplementId
  if s.closing != r.key || s.courtAudit != audit.action.eventId || s.document != audit.document.filing.document then
    gap source "Ergänzung gehört zur selben gerichtlichen Prüfung und zur genau bezeichneten Unterlage"
  else .all [audit.supplementOwed r p,
    (verifiedEvent s.supplemented).forSubject r.care.context s.supplemented.actor s.document source
      "Ergänzung zur bezeichneten Unterlage ist eingegangen" r.care.context.asOf,
    s.supplemented.forRecipient r.care.court source,
    before source "Der Ergänzungseingang folgt dem festgestellten Bedarf bei der Prüfung"
      (verifiedAt audit.action) (verifiedAt s.supplemented),
    fact source "Gericht hat die erforderliche Ergänzung für diese Prüfung herbeigeführt"
      s.judicialStepsSecuredTheNecessarySupplement]

def CourtAudit.resultOwed (f : CourtAudit) (r : ClosingReview) (p : CaseFile ReliefAtDeparture)
    (s : CaseFile Supplement) : Guard :=
  .all [r.change sendResultId,f.completed r p,
    .any [.deny (f.supplementOwed r p),
      s.check sendResultId "Die zur abschließenden Prüfung erforderliche Ergänzung ist eingeholt"
        (·.procured f r p)]]

structure AuditResult where
  closing : ClosingKey
  courtAudit : String
  transmission : CaseEvent
  resultOfThisSubstantiveAndArithmeticReview : Evidence := .unknown
  newGuardianCanReceiveResultInThisOffice : Evidence := .unknown
  resultConsidersTheRequiredSupplement : Evidence := .unknown
  deriving Repr

def AuditResult.sentToSuccessor (x : AuditResult) (audit : CourtAudit) (r : ClosingReview) (p : CaseFile ReliefAtDeparture)
    (s : CaseFile Supplement) : Guard :=
  let source := sendResultId
  if x.closing != r.key || x.courtAudit != audit.action.eventId then
    gap source "Das übersandte Prüfungsergebnis ist der konkreten sachlichen und rechnerischen Prüfung zugeordnet"
  else .all [audit.resultOwed r p s,
    (verifiedEvent x.transmission).forSubject r.care.context r.care.court x.courtAudit source
      "Das Gericht hat das bezeichnete Prüfungsergebnis übersandt" r.care.context.asOf,
    (match r.successor with
    | some next => x.transmission.forRecipient next.order.holder source
    | none => gap source "Der im Amtswechsel wirksam bestellte Empfänger ist bezeichnet"),
    fact source "Die Nachfolgeperson ist bei der Übersendung für dieses Ergebnis empfangsberechtigt"
      x.newGuardianCanReceiveResultInThisOffice,
    before source "Das Ergebnis wird erst beim oder nach Abschluss der zugeordneten Prüfung übersandt"
      (verifiedAt audit.action) (verifiedAt x.transmission) true,
    .any [.deny (audit.supplementOwed r p),
      s.check source "Das endgültige Ergebnis berücksichtigt die erforderliche Ergänzung" fun entry =>
        .all [entry.procured audit r p,
          before source "Die endgültige Übersendung folgt dem Eingang der erforderlichen Ergänzung"
            (verifiedAt entry.supplemented) (verifiedAt x.transmission),
          fact source "Die ausgefertigte Fassung gibt die Prüfung mit der erforderlichen Ergänzung wieder"
            x.resultConsidersTheRequiredSupplement]],
    fact source "Die übermittelte Fassung enthält das Ergebnis genau dieser sachlichen und rechnerischen Prüfung"
      x.resultOfThisSubstantiveAndArithmeticReview]

def ConcludingNotice.findings (f : ConcludingNotice) (r : ClosingReview) (a : ActivityInventory) :
    List (Branch String) :=
  let emit := report "adult-care-closing-supervision" f.document
  [emit "notice-required" [concludingNoticeId]
    "Der Betreuer hat nach vollständiger Beendigung Angaben über die Herausgabe von Vermögen und Unterlagen an das Betreuungsgericht zu übersenden."
    (r.fullEnd concludingNoticeId) r.departureAt,
   emit "notice-with-basic-content-sent" [concludingNoticeId]
    "Die zugeordnete Schlussmitteilung enthält Angaben zur Herausgabe von Vermögen und Unterlagen und ist nach dem Betreuungsende dem zuständigen Gericht übersandt worden."
    (f.basicContents r) (verifiedAt f.dispatch),
   emit "information-on-post-end-activity-required" [postEndActivityId]
    "Die Schlussmitteilung muss auch Angaben zu den nach § 1874 tatsächlich besorgten Angelegenheiten enthalten."
    (a.additionalInformationOwed r) none,
   emit "post-end-activity-covered" [postEndActivityId]
    "Der vollständig geprüfte Befund nach § 1874 ist in der Schlussmitteilung berücksichtigt."
    (f.activityContents r a) (verifiedAt f.dispatch)]

def CourtAudit.findings (f : CourtAudit) (r : ClosingReview) (p : CaseFile ReliefAtDeparture)
    (s : CaseFile Supplement) (x : AuditResult) : List (Branch String) :=
  let emit := report "adult-care-closing-supervision" f.document.filing.document
  [emit "court-review-required" [courtReviewId]
    "Das Betreuungsgericht hat die für den Amtswechsel vorgelegte Abschlussunterlage sachlich und rechnerisch zu prüfen."
    (f.document.reviewOwed r p) (verifiedAt f.document.filing.submitted),
   emit "court-review-completed" [courtReviewId]
    "Die sachliche und rechnerische Prüfung genau dieser Abschlussunterlage ist belegt."
    (f.completed r p) (verifiedAt f.action),
   emit "supplementation-required" [supplementId]
    "Das Gericht muss die bei dieser gerichtlichen Prüfung erforderliche Ergänzung herbeiführen."
    (f.supplementOwed r p) (verifiedAt f.action),
   emit "supplementation-procured" [supplementId]
    "Das Gericht hat die konkret erforderliche Ergänzung dieser Abschlussunterlage herbeigeführt."
    (s.check supplementId "Die zugeordnete Ergänzung ist belegt" (·.procured f r p))
    (s.data?.bind fun item => verifiedAt item.supplemented),
   emit "result-forwarding-required" [sendResultId]
    "Das Ergebnis der abgeschlossenen sachlichen und rechnerischen Prüfung ist dem neuen Betreuer zu übersenden."
    (f.resultOwed r p s) none,
   emit "result-sent-to-successor" [sendResultId]
    "Das Ergebnis genau dieser sachlichen und rechnerischen Prüfung ist der rechtlich bestellten Nachfolgeperson übersandt."
    (x.sentToSuccessor f r p s) (verifiedAt x.transmission)]

namespace Examples

open AdultCareClosingAccounts.Examples

private def notice : ConcludingNotice := ⟨stopped.key,"Schlussmitteilung S11",
  event "Versand Schlussmitteilung" outgoing court "Schlussmitteilung S11" 173,.yes,.yes,.yes,[],.yes⟩
private def careAct : PostEndActivity :=
  let review : AdultCarePostTermination.Review := ⟨.endOfCare revoked,previous,area,
    "Freigabe von hinterlegten Unterlagen B18",126,.yes,.yes⟩
  let management : AdultCarePostTermination.RecordedManagement := ⟨review,
    event "Vorgang F123" outgoing "Botenservice" review.affair 126⟩
  ⟨management,.continuation ⟨review.key,outgoing,.firstAt 145 .yes,.firstAt 142 .yes⟩⟩
private def inventory : ActivityInventory := ⟨stopped.key,[careAct],ctx.asOf,.yes⟩
private def noneFound : ActivityInventory := {inventory with entries := []}
private def described : ReportedActivity :=
  ⟨careAct.management.event.eventId,careAct.management.review.affair,.yes⟩
private def fullNotice : ConcludingNotice := {notice with describedActivities := [described]}

private def audit : CourtAudit := ⟨⟨account.filing,.ordinaryFinalAccount,.yes⟩,
  event "Prüfbericht P85" court "Gerichtsakte" account.filing.document 180,.yes,.yes,.yes⟩
private def supplement : Supplement :=
  ⟨switched.key,audit.action.eventId,account.filing.document,
    event "Ergänzung E14" outgoing court account.filing.document 192,.yes⟩
private def result : AuditResult :=
  ⟨switched.key,audit.action.eventId,event "Versand P91" court incoming audit.action.eventId 208,.yes,.yes,.yes⟩
private def overviewAudit : CourtAudit :=
  let filed := (overview switched).filing
  {audit with
    document := ⟨filed,.substituteOverview,.yes⟩
    action := event "Prüfbericht P89" court "Gerichtsakte" filed.document 180}

private def no (g : Guard) : Bool := g.established false
private def opened (g : Guard) : Bool := !g.established && !g.established false

theorem notice_requires_both_handover_topics_and_correct_dispatch_to_the_court :
    let missingDocs := {notice with specifiesWhatHappenedToObtainedDocuments := .no}
    let wrongCourt := {notice with dispatch := {notice.dispatch with recipient := "Erbrechtliche Abteilung"}}
    let prematurely := {notice with dispatch := event "Vorschneller Versand" outgoing court notice.document 115}
    (notice.basicContents stopped).established ∧ no (missingDocs.basicContents stopped) ∧
    no (wrongCourt.basicContents stopped) ∧ no (prematurely.basicContents stopped) ∧
    no ({notice with closing := switched.key}.basicContents switched) := by decide

theorem only_actual_qualified_management_requires_the_extra_notice_contents :
    let openInventory := {noneFound with completeForThisOffice := .unknown}
    let nonEvent := {careAct with management := {careAct.management with
      event := {careAct.management.event with qualified := .unknown}}}
    let inventedOtherAffair := {notice with describedActivities := [{described with affair := "Fremde Kontoanweisung"}]}
    (inventory.additionalInformationOwed stopped).established ∧
    no (noneFound.additionalInformationOwed stopped) ∧ opened (openInventory.additionalInformationOwed stopped) ∧
    opened ({inventory with entries := [nonEvent]}.additionalInformationOwed stopped) ∧
    (fullNotice.activityContents stopped inventory).established ∧ no (notice.activityContents stopped inventory) ∧
    no (inventedOtherAffair.activityContents stopped inventory) ∧
    (notice.activityContents stopped noneFound).established := by decide

private def urgentActRecordedOnDeath : PostEndActivity :=
  let r := {careAct.management.review with ending := .endOfCare endedByDeath}
  ⟨{careAct.management with review := r},.urgentDuty ⟨r.key,r.actionAt,.yes,.no⟩⟩

theorem two_ending_files_with_the_same_day_can_disagree_about_the_legal_trigger :
    let conflicting := {inventory with entries := [urgentActRecordedOnDeath]}
    (urgentActRecordedOnDeath.confirmed deceased).established ∧
    opened (urgentActRecordedOnDeath.confirmed stopped) ∧
    opened (conflicting.additionalInformationOwed stopped) := by decide

theorem substantive_and_arithmetic_review_are_both_required_only_in_the_change_procedure :
    let arithmeticMissing := {audit with arithmeticReview := .no}
    let substantiveMissing := {audit with substantiveReview := .no}
    let mereFullEnd := {audit with document := ⟨(overview stopped).filing,.substituteOverview,.yes⟩}
    let early := {audit with action := event "Vorzeitiger Prüfbericht" court "Gerichtsakte" account.filing.document 159}
    (audit.document.reviewOwed switched ordinary).established ∧ (audit.completed switched ordinary).established ∧
    (audit.completed switched exempt).established ∧
    no (arithmeticMissing.completed switched ordinary) ∧ no (substantiveMissing.completed switched ordinary) ∧
    no (mereFullEnd.document.reviewOwed stopped ordinary) ∧ no (early.completed switched ordinary) ∧
    (overviewAudit.completed switched exempt).established ∧ no (overviewAudit.completed switched ordinary) := by decide

theorem supplementation_and_transmission_follow_their_own_documented_steps :
    let issueFromFirstSubstantiveReview := {audit with arithmeticReview := .unknown}
    let incompleteSupplement := {supplement with judicialStepsSecuredTheNecessarySupplement := .no}
    let noDeficiency := {audit with needsSupplement := .no}
    let differentAudit := {result with courtAudit := "Fremde Prüfung P99"}
    let wrongPerson := {result with transmission := {result.transmission with recipient := outgoing}}
    let early := {result with transmission := event "Verfrühter Versand" court incoming audit.action.eventId 190}
    let file : CaseFile Supplement := .documented supplement .yes
    (issueFromFirstSubstantiveReview.supplementOwed switched ordinary).established ∧
    (supplement.procured audit switched ordinary).established ∧ no (incompleteSupplement.procured audit switched ordinary) ∧
    no (noDeficiency.supplementOwed switched ordinary) ∧
    (result.sentToSuccessor audit switched ordinary file).established ∧
    (result.sentToSuccessor noDeficiency switched ordinary .absentAfterReview).established ∧
    opened (differentAudit.sentToSuccessor audit switched ordinary file) ∧
    opened ({result with newGuardianCanReceiveResultInThisOffice := .unknown}.sentToSuccessor audit switched ordinary file) ∧
    no (wrongPerson.sentToSuccessor audit switched ordinary file) ∧
    no (early.sentToSuccessor audit switched ordinary file) ∧
    no (result.sentToSuccessor audit switched ordinary .absentAfterReview) ∧
    opened ({result with resultConsidersTheRequiredSupplement := .unknown}.sentToSuccessor audit switched ordinary file) := by decide

private def row (id description : String) (results : List (Branch String)) : PackageCase :=
  ⟨"ABSCHLUSSAUFSICHT-" ++ id,description,results,some ctx.asOf,[],[]⟩

def cases : List PackageCase :=
  let evaluate (f : CourtAudit) (r : ClosingReview := switched) (p : CaseFile ReliefAtDeparture := ordinary)
      (s : Supplement := supplement) (x : AuditResult := result) := f.findings r p (.documented s .yes) x
  [
    row "FULL-END-NOTICE" "Die Mitteilung an das Betreuungsgericht schildert auch, warum einzelne Unterlagen der betroffenen Person noch nicht übergeben werden konnten." (notice.findings stopped noneFound),
    row "NOTICE-OMITS-DOCUMENTS" "Die Mitteilung erwähnt das verwaltete Vermögen, lässt die Herausgabe der Unterlagen jedoch aus."
      ({notice with specifiesWhatHappenedToObtainedDocuments := .no}.findings stopped noneFound),
    row "NOTICE-INCOMPLETE-ACTIVITY-INVENTORY" "Ob nach dem Ende Angelegenheiten nach § 1874 besorgt wurden, ist offen."
      (notice.findings stopped {noneFound with completeForThisOffice := .unknown}),
    row "NOTICE-RECORDS-POST-END-ACTION" "Nach Ende der Betreuung wird eine frühere Angelegenheit vor Kennenmüssen des Endes tatsächlich besorgt und in der Mitteilung erfasst." (fullNotice.findings stopped inventory),
    row "NOTICE-OMITS-POST-END-ACTION" "Die mit vollständigem Aktenbeleg nach § 1874 besorgte Angelegenheit steht nicht in der Mitteilung." (notice.findings stopped inventory),
    row "END-CAUSES-CONTRADICT" "Die Abschlussakte belegt Aufhebung, die Tätigkeitsakte wegen behaupteten Todes eine Eilpflicht. Die Zeitmarken stimmen überein."
      (notice.findings stopped {inventory with entries := [urgentActRecordedOnDeath]}),
    row "AUDIT-REVIEW-AND-SUPPLEMENT" "Das Gericht prüft die beim Amtswechsel eingereichte Schlussrechnung sachlich und rechnerisch, holt die erforderliche Ergänzung ein und übersendet das Ergebnis der Nachfolgeperson." (evaluate audit),
    row "AUDIT-NO-DEFECT" "Die Abschlussunterlage weist keinen festgestellten Ergänzungsbedarf auf." (evaluate {audit with needsSupplement := .no}),
    row "AUDIT-ARITHMETIC-OMITTED" "Die Sachprüfung ergibt eine Lücke. Eine rechnerische Prüfung ist noch nicht erfolgt." (evaluate {audit with arithmeticReview := .no}),
    row "AUDIT-NO-CHANGE" "Die gesamte Betreuung ist beendet. Das Gericht erhält die Vermögensübersicht." (evaluate {audit with document := ⟨(overview stopped).filing,.substituteOverview,.yes⟩} stopped),
    row "AUDIT-STATUTORY-OVERVIEW" "Beim belegten Amtswechsel hat die bisherige Betreuerin die nach § 1859 ausreichende Vermögensübersicht eingereicht." (evaluate overviewAudit switched exempt),
    row "SUPPLEMENT-STILL-ABSENT" "Das Gericht stellt den Ergänzungsbedarf fest. Die nötige Ergänzung ist noch nicht herbeigeführt." (evaluate audit switched ordinary {supplement with judicialStepsSecuredTheNecessarySupplement := .no}),
    row "RESULT-SENT-BEFORE-SUPPLEMENT" "Das angebliche endgültige Ergebnis wird vor Eingang der erforderlichen Ergänzung versandt."
      (evaluate audit switched ordinary supplement {result with transmission := event "Verfrühter Versand" court incoming audit.action.eventId 190}),
    row "RESULT-TO-OUTGOING" "Das Prüfungsergebnis wird der falschen Person übersandt." (evaluate audit switched ordinary supplement {result with transmission := {result.transmission with recipient := outgoing}})
  ]

end Examples

def package : Package := ⟨"adult-care-closing-supervision","Schlussmitteilung und gerichtliche Rechnungsprüfung nach § 1873 BGB",Examples.cases⟩

end GermanLegalLean.BGB.AdultCareClosingSupervision
