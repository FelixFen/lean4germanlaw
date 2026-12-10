import GermanLegalLean.Statutes.BGB.AdultCareJudicialOversight

namespace GermanLegalLean.BGB.AdultCareTermination

open AdultCareAppointment
open AdultCareJudicialOversight (OfficeKey)
open AdultCareApprovalProcedure (CaseFile before)
open AdultCareDepositBlocking (verifiedAt verifiedEvent)
open AdultCareTransactionApprovals (fact gap report)
open KinshipAndParentage (Event)

abbrev replacementAfterDismissalId := "bgb.1869.1.appoint-successor-upon-dismissal"
abbrev replacementAfterDeathId := "bgb.1869.1.appoint-successor-after-caretakers-death"
abbrev terminationByCourtId := "bgb.1870.1.care-ends-on-court-revocation"
abbrev terminationByDeathId := "bgb.1870.1.care-ends-on-death-of-resident"

structure CareKey where
  docket : String
  resident : String
  reference : String
  deriving BEq, Repr

structure CareReview where
  context : CaseRef
  court : String
  reference : String
  careHadTakenEffect : Evidence := .unknown
  deriving Repr

def CareReview.key (r : CareReview) : CareKey := ⟨r.context.docket,r.context.person,r.reference⟩

def CareReview.identified (r : CareReview) (src : String) : Guard := .all [r.context.identified,
  .check "Ein Betreuungsvorgang und das Betreuungsgericht sind bezeichnet" (!r.reference.isEmpty && !r.court.isEmpty),
  fact src "Die im Vorgang bezeichnete Betreuung hat rechtlich zu bestehen begonnen" r.careHadTakenEffect]

inductive DispositionKind where
  | endsCare
  | dismisses (office : OfficeKey)
  | changesScope
  deriving BEq, Repr

structure JudicialChange where
  care : CareKey
  affectedOffice : OfficeKey
  id : String
  disposition : DispositionKind
  issued : CaseEvent
  notice : NoticeMode
  courtCompetentForThisChange : Evidence := .unknown
  operativeForThisDisposition : Evidence := .unknown
  deriving Repr

def JudicialChange.effectAt (j : JudicialChange) : Option Tick := j.notice.record.bind verifiedAt

def JudicialChange.effective (j : JudicialChange) (r : CareReview) (kind : DispositionKind) (src : String) : Guard :=
  if j.care != r.key then gap src "Beschluss und Bekanntgabe gehören zu genau dieser Betreuung"
  else
    let received := fun who (event : CaseEvent) => .all [
      (verifiedEvent event).forSubject r.context r.court j.id src
        "Wirksamkeitsereignis des konkret bezeichneten Beschlusses ist nachgewiesen" r.context.asOf,
      event.forRecipient who src,
      before src "Bekanntgabe oder Übergabe liegt beim oder nach dem Erlass" (verifiedAt j.issued) (verifiedAt event) true]
    .all [r.identified src,
      .check "Der betroffene Betreuer gehört zu diesem Verfahren und der Beschluss hat die geprüfte Rechtswirkung zum Gegenstand"
        (j.affectedOffice.docket == r.context.docket && j.affectedOffice.person == r.context.person &&
          j.affectedOffice.court == r.court && !j.affectedOffice.reference.isEmpty && !j.id.isEmpty &&
          j.affectedOffice.holder != r.context.person && !j.affectedOffice.holder.isEmpty && j.disposition == kind),
      (verifiedEvent j.issued).forSubject r.context r.court j.id src "Der genau bezeichnete Beschluss ist erlassen" r.context.asOf,
      fact src "Das Gericht ist für genau diese Aufhebung oder Änderung zuständig" j.courtCompetentForThisChange,
      fact src "Dieser Beschluss entfaltet nach der verfahrensrechtlichen Prüfung die bezeichnete Wirkung" j.operativeForThisDisposition,
      match j.notice with
      | .ordinary event => received j.affectedOffice.holder event
      | .immediate ordered cannotNotify danger delivery => .all [
        fact src "Sofortige Wirksamkeit desselben Beschlusses ist angeordnet und vermerkt" ordered,
        .any [fact src "Bekanntgabe an den Betreuer war unmöglich" cannotNotify,
          fact src "Für das Sofortverfahren bestand Gefahr im Verzug" danger],
        match delivery with
        | .affectedPerson event => received r.context.person event
        | .proceduralGuardian person appointed event => .all [
          fact src "Adressat ist der Verfahrenspfleger in dieser Betreuungssache" appointed,received person event]
        | .courtOffice office competent event => .all [
          fact src "Übergabe betrifft die zuständige Geschäftsstelle zum gesetzlichen Bekanntgabezweck" competent,received office event]
        | .unknown => gap src "Zugang oder Übergabe für den bezeichneten sofort wirksamen Beschluss"
        | .disputed => fact src "Zugang oder Übergabe im sofort wirksamen Verfahren ist streitig" .disputed]
      | .unknown => gap src "Die Bekanntgabe des bezeichneten Beschlusses und ihr rechtlicher Weg sind nachgewiesen"
      | .disputed => fact src "Bekanntgabe des bezeichneten Beschlusses ist streitig" .disputed]

structure RecordedDeath where
  care : CareKey
  deceased : String
  sourceOfCertification : String
  death : Event := {}
  evidenceFiled : CaseEvent := {}
  establishesDeathOfThisIndividual : Evidence := .unknown
  deriving Repr

def RecordedDeath.whenEstablished (d : RecordedDeath) : Option Tick :=
  if d.death.occurred == .yes && d.establishesDeathOfThisIndividual == .yes then d.death.time else none

def RecordedDeath.verified (d : RecordedDeath) (r : CareReview) (person src : String) : Guard :=
  if d.care != r.key then gap src "Todesnachweis ist genau dem bezeichneten Betreuungsvorgang zugeordnet"
  else if (verifiedAt d.evidenceFiled).any (r.context.asOf < ·) then
    gap src "Der Todesnachweis wird erst nach dem Prüfzeitpunkt aktenkundig. Der Todesfall bleibt für diese Prüfung offen."
  else .all [
    .check "Todesfall gehört zu der genau bezeichneten Person" (d.deceased == person),
    d.death.byCutoff src "Der Tod dieser konkret bezeichneten Person ist eingetreten" r.context.asOf,
    (verifiedEvent d.evidenceFiled).forSubject r.context d.sourceOfCertification person src
      "Der Todesnachweis für die bezeichnete Person ist in dieser Akte dokumentiert" r.context.asOf,
    before src "Der Todesnachweis bezieht sich auf einen spätestens bei der Dokumentation eingetretenen Tod"
      d.whenEstablished (verifiedAt d.evidenceFiled) true,
    fact src "Der vorgelegte Nachweis ist für den Tod genau dieser Person rechtlich belastbar" d.establishesDeathOfThisIndividual]

structure TerminationReview where
  care : CareReview
  courtAction : CaseFile JudicialChange := .unknown
  deathOfResident : CaseFile RecordedDeath := .unknown
  deriving Repr

def TerminationReview.revocationRecorded (r : TerminationReview) : Guard := .all [r.care.identified terminationByCourtId,
  r.courtAction.check terminationByCourtId "Die gesamte Betreuung wurde wirksam aufgehoben"
    (·.effective r.care .endsCare terminationByCourtId)]

def TerminationReview.residentDeathRecorded (r : TerminationReview) : Guard := .all [r.care.identified terminationByDeathId,
  r.deathOfResident.check terminationByDeathId "Die betreute Person ist nachweislich gestorben"
    (·.verified r.care r.care.context.person terminationByDeathId)]

def TerminationReview.ended (r : TerminationReview) : Guard := .any [r.revocationRecorded,r.residentDeathRecorded]

def TerminationReview.revocationTime (r : TerminationReview) : Option Tick :=
  if r.revocationRecorded.established then r.courtAction.data?.bind (·.effectAt) else none

def TerminationReview.residentDeathTime (r : TerminationReview) : Option Tick :=
  if r.residentDeathRecorded.established then r.deathOfResident.data?.bind (·.whenEstablished) else none

def TerminationReview.endAt (r : TerminationReview) : Option Tick :=
  match r.revocationTime,r.residentDeathTime with
  | some a,some b => some (min a b)
  | some a,none => if r.residentDeathRecorded.established false then some a else none
  | none,some b => if r.revocationRecorded.established false then some b else none
  | none,none => none

def TerminationReview.byRevocation (r : TerminationReview) : Guard := .all [r.revocationRecorded,
  .any [.deny r.residentDeathRecorded,
    before terminationByCourtId "Der Aufhebungsbeschluss wurde vor dem belegten Tod der betreuten Person wirksam"
      r.revocationTime r.residentDeathTime]]

def TerminationReview.byDeath (r : TerminationReview) : Guard := .all [r.residentDeathRecorded,
  .any [.deny r.revocationRecorded,
    before terminationByDeathId "Der Tod der betreuten Person trat vor Wirksamwerden des Aufhebungsbeschlusses ein"
      r.residentDeathTime r.revocationTime]]

def TerminationReview.endedBefore (r : TerminationReview) (cutoff : Option Tick) (src : String) : Guard :=
  .any [.all [r.revocationRecorded,
      before src "Die Betreuung war bereits vor diesem Amtsereignis aufgehoben" r.revocationTime cutoff],
    .all [r.residentDeathRecorded,
      before src "Die betreute Person war bereits vor diesem Amtsereignis gestorben" r.residentDeathTime cutoff]]

def TerminationReview.findings (r : TerminationReview) : List (Branch String) :=
  let emit := report "adult-care-termination" r.care.reference
  [emit "care-ended" [terminationByCourtId,terminationByDeathId]
     "Die Betreuung ist bis zum Bewertungszeitpunkt beendet." r.ended r.endAt,
   emit "court-revocation-ended-care" [terminationByCourtId]
     "Die vollständige Aufhebung durch das Betreuungsgericht hat die Betreuung beendet." r.byRevocation r.revocationTime,
   emit "residents-death-ended-care" [terminationByDeathId]
     "Der Tod der betreuten Person hat die Betreuung beendet." r.byDeath r.residentDeathTime]

structure SuccessorReview where
  termination : TerminationReview
  previousOffice : Scope.Facts
  area : Area
  previousOfficeWasHeldUntilDeparture : Evidence := .unknown
  thisAssignedCareRemainsToBeCovered : Evidence := .unknown
  dismissal : CaseFile JudicialChange := .unknown
  deathOfCaretaker : CaseFile RecordedDeath := .unknown
  replacement : CaseFile Scope.Facts := .unknown
  deriving Repr

def SuccessorReview.officeAtDeparture (r : SuccessorReview) (atTime : Option Tick) (src : String) : Guard :=
  let prior := r.previousOffice
  let care := r.termination.care
  if !sameCase prior.order.context care.context || prior.order.court != care.court then
    gap src "Die vorherige Bestellung ist genau derselben Betreuung zugeordnet"
  else .all [prior.active src,prior.assignment r.area src,
    before src "Die frühere Betreuung durch genau diesen Betreuer ist vor dem Ausscheiden belegt"
      (some prior.order.context.asOf) atTime,
    fact src "Die bezeichnete Person führte die einschlägige Bestellung bis zum konkreten Ausscheiden"
      r.previousOfficeWasHeldUntilDeparture]

def SuccessorReview.dismissed (r : SuccessorReview) : Guard :=
  let src := replacementAfterDismissalId
  let office := OfficeKey.of r.previousOffice
  r.dismissal.check src "Der bezeichnete Betreuer ist aus dieser Bestellung wirksam entlassen" fun d => .all [
    d.effective r.termination.care (.dismisses office) src,
    .check "Der Beschluss und seine Bekanntgabe betreffen gerade das bisherige Amt" (d.affectedOffice == office),
    r.officeAtDeparture d.effectAt src]

def SuccessorReview.caretakerDied (r : SuccessorReview) : Guard :=
  let src := replacementAfterDeathId
  r.deathOfCaretaker.check src "Der konkret bestellte bisherige Betreuer ist gestorben" fun d => .all [
    d.verified r.termination.care r.previousOffice.order.holder src,
    r.officeAtDeparture d.whenEstablished src]

def SuccessorReview.officeStillNeeded (r : SuccessorReview) (departure : Option Tick) (src : String) : Guard := .all [
  r.termination.care.identified src,
  .deny (r.termination.endedBefore departure src),
  fact src "Beim Ausscheiden besteht der bezeichnete zugewiesene Aufgabenbereich fort und ist neu zu besetzen"
    r.thisAssignedCareRemainsToBeCovered]

def SuccessorReview.requiredOnDismissal (r : SuccessorReview) : Guard := .all [
  r.dismissed,r.officeStillNeeded (r.dismissal.data?.bind (·.effectAt)) replacementAfterDismissalId]

def SuccessorReview.requiredOnDeath (r : SuccessorReview) : Guard := .all [
  r.caretakerDied,r.officeStillNeeded (r.deathOfCaretaker.data?.bind (·.whenEstablished)) replacementAfterDeathId]

def SuccessorReview.successorAppointed (r : SuccessorReview) : Guard :=
  let src := replacementAfterDismissalId
  r.replacement.check src "Ein neuer Betreuer ist in der genau bezeichneten Nachfolge wirksam bestellt" fun appointed =>
    let care := r.termination.care
    let order := appointed.order
    if !sameCase order.context care.context || order.court != care.court then
      gap src "Der Nachfolgebeschluss betrifft genau denselben Vorgang und die betreute Person"
    else .all [
      .check "Die Nachfolgeperson und die wirksame neue Bestellung sind vom alten Amt verschieden"
        (order.holder != r.previousOffice.order.holder && order.reference != r.previousOffice.order.reference),
      .check "Der Befund über die Nachfolgebestellung liegt spätestens beim Bewertungszeitpunkt"
        (order.context.asOf ≤ care.context.asOf),
      appointed.active src,appointed.assignment r.area src,
      .deny (r.termination.endedBefore appointed.effectTime src),
      .any [
        .all [r.requiredOnDismissal,
          before src "Die Nachfolgebestellung ist mit der Entlassung oder später wirksam"
            (r.dismissal.data?.bind (·.effectAt)) appointed.effectTime true],
        .all [r.requiredOnDeath,
          before replacementAfterDeathId "Die Nachfolgebestellung ist nach dem Tod des bisherigen Betreuers wirksam"
            (r.deathOfCaretaker.data?.bind (·.whenEstablished)) appointed.effectTime]]]

def SuccessorReview.findings (r : SuccessorReview) : List (Branch String) :=
  let emit := report "adult-care-termination" r.previousOffice.order.reference
  [emit "successor-required-on-dismissal" [replacementAfterDismissalId]
     "Mit der nachgewiesenen Entlassung ist für den fortbestehenden Aufgabenbereich ein neuer Betreuer zu bestellen."
     r.requiredOnDismissal (r.dismissal.data?.bind (·.effectAt)),
   emit "successor-required-after-caregivers-death" [replacementAfterDeathId]
     "Nach dem belegten Tod des bisherigen Betreuers ist für den fortbestehenden Aufgabenbereich ein neuer Betreuer zu bestellen."
     r.requiredOnDeath (r.deathOfCaretaker.data?.bind (·.whenEstablished)),
   emit "successor-appointed" [replacementAfterDismissalId,replacementAfterDeathId]
     "Die Nachfolge ist im geprüften fortbestehenden Aufgabenbereich durch eine wirksame neue Bestellung belegt."
     r.successorAppointed (r.replacement.data?.bind (·.effectTime))]

namespace Examples

private def ctx : CaseRef := ⟨"AG Stadt XVII 519","Rico Martens",160⟩
private def court := "Betreuungsgericht Stadt"
private def outgoing := "Lara Vogt"
private def incoming := "Bijan Schulz"
private def area : Area := .ordinary "Konten und laufende Zahlungen"
private def care : CareReview := ⟨ctx,court,"Betreuung N30",.yes⟩

private def event (id actor recipient target : String) (t : Tick) : CaseEvent :=
  ⟨ctx.docket,ctx.person,id,actor,recipient,target,Event.known t,.yes⟩

private def office (who number : String) (issue notice observed : Tick) : Scope.Facts :=
  let c := {ctx with asOf := observed}
  let appointment : CourtOrder := {
    context := c
    court
    reference := number
    holder := who
    issued := event ("Erlass " ++ number) court "Gerichtsakte" number issue
    appointsThisHolderInThisCase := .yes
    notice := .ordinary (event ("Bekanntgabe " ++ number) court who number notice) }
  { order := appointment
    assignments := [⟨area,.yes,.no⟩]
    completeAssignmentList := .yes
    effectBasis := .ordinary ⟨{c with asOf := issue},court,number,appointment.issued.eventId,some 51,.yes⟩
    stillOperativeInThisCase := .yes }

private def previous := office outgoing "Bestellung B22" 10 18 65
private def next := office incoming "Bestellung N23" 86 90 99
private def review : TerminationReview := ⟨care,.absentAfterReview,.absentAfterReview⟩

private def ordered (kind : DispositionKind) (ref : String) (issued served : Tick) : JudicialChange :=
  ⟨care.key,OfficeKey.of previous,ref,kind,event ("Erlass " ++ ref) court "Akte" ref issued,
    .ordinary (event ("Bekanntgabe " ++ ref) court outgoing ref served),.yes,.yes⟩

private def death (person : String) (occurred certified : Tick) : RecordedDeath :=
  ⟨care.key,person,"Standesamt Stadt",Event.known occurred,
    event ("Sterbeurkunde " ++ person) "Standesamt Stadt" "Betreuungsakte" person certified,.yes⟩

private def deathHolder := death outgoing 90 106
private def deathResident := death ctx.person 128 142
private def decisiveDismissal := ordered (.dismisses (OfficeKey.of previous)) "Entlassung B22" 80 90
private def endings := ordered .endsCare "Aufhebung N30" 120 132
private def courtOnlyEnds : TerminationReview := {review with courtAction := .documented endings .yes}
private def deathEnds : TerminationReview := {review with deathOfResident := .documented deathResident .yes}
private def deathBeforeCourt : TerminationReview := {courtOnlyEnds with deathOfResident := .documented deathResident .yes}
private def courtBeforeDeath : TerminationReview := {courtOnlyEnds with deathOfResident := .documented (death ctx.person 145 153) .yes}
private def courtWithOpenDeathEvidence : TerminationReview := {courtOnlyEnds with deathOfResident := .unknown}
private def beforeDeathEvidenceFiled : TerminationReview := {deathBeforeCourt with
  care := {care with context := {ctx with asOf := 137}}}
private def earlyResidentDeath : TerminationReview := {review with
  deathOfResident := .documented (death ctx.person 76 82) .yes}
private def courtRestrictsOnly : TerminationReview := {review with
  courtAction := .documented (ordered .changesScope "Einschränkung N30" 120 132) .yes}
private def wrongNoticeToEnd : TerminationReview := {courtOnlyEnds with
  courtAction := .documented {endings with
    notice := .ordinary (event "Bekanntgabe U an falsche Person" court incoming endings.id 132)} .yes}
private def immediateEnding : TerminationReview := {courtOnlyEnds with
  courtAction := .documented {endings with
    notice := .immediate .yes .yes .no (.affectedPerson (event "Aufhebung sofort bekannt gegeben" court ctx.person endings.id 123))} .yes}

private def dismissed : SuccessorReview :=
  ⟨review,previous,area,.yes,.yes,.documented decisiveDismissal .yes,.absentAfterReview,.absentAfterReview⟩
private def afterCaregiverDeath : SuccessorReview := {dismissed with
  dismissal := .absentAfterReview,deathOfCaretaker := .documented deathHolder .yes}
private def dismissalStillPending : SuccessorReview := {dismissed with dismissal := .documented {decisiveDismissal with
  notice := .ordinary (event "Bekanntgabe erst nach Prüfung" court outgoing decisiveDismissal.id 171)} .yes}
private def appointedAtDismissal : SuccessorReview := {dismissed with replacement := .documented next .yes}
private def appointedAfterDeath : SuccessorReview := {afterCaregiverDeath with
  replacement := .documented (office incoming "Bestellung N23" 96 101 119) .yes}
private def neverAppointed : SuccessorReview := {afterCaregiverDeath with
  previousOffice := {previous with order := {previous.order with appointsThisHolderInThisCase := .no}}}
private def ineffectiveSuccessor : SuccessorReview := {appointedAtDismissal with
  replacement := .documented {next with order := {next.order with appointsThisHolderInThisCase := .no}} .yes}
private def sameTimeAsDeath : SuccessorReview := {afterCaregiverDeath with replacement := .documented next .yes}
private def caretakerDeathFollowedByResidentDeath : SuccessorReview := {afterCaregiverDeath with termination := deathEnds}
private def residentAlreadyDead : SuccessorReview := {afterCaregiverDeath with termination := earlyResidentDeath}
private def onlyCaretakerDied : TerminationReview := {review with deathOfResident := .documented deathHolder .yes}

private def yes (g : Guard) : Prop := g.established = true
private def no (g : Guard) : Prop := g.established false = true
private def openBy (g : Guard) : Prop := g.established = false ∧ g.established false = false
private instance (g : Guard) : Decidable (yes g) := inferInstanceAs (Decidable (g.established = true))
private instance (g : Guard) : Decidable (no g) := inferInstanceAs (Decidable (g.established false = true))
private instance (g : Guard) : Decidable (openBy g) := inferInstanceAs (Decidable (g.established = false ∧ g.established false = false))
set_option maxRecDepth 4096
set_option maxHeartbeats 9000000

theorem departure_creates_a_successor_requirement_while_a_separate_care_continues :
  yes dismissed.requiredOnDismissal ∧ yes afterCaregiverDeath.requiredOnDeath ∧ no onlyCaretakerDied.ended ∧
  no dismissalStillPending.requiredOnDismissal ∧ yes caretakerDeathFollowedByResidentDeath.requiredOnDeath ∧
  no residentAlreadyDead.requiredOnDeath ∧ yes appointedAtDismissal.successorAppointed ∧
  yes appointedAfterDeath.successorAppointed ∧ openBy sameTimeAsDeath.successorAppointed ∧
  no neverAppointed.requiredOnDeath ∧ no ineffectiveSuccessor.successorAppointed := by decide

theorem care_ends_at_effective_full_revocation_or_death_of_the_resident :
  yes courtOnlyEnds.byRevocation ∧ courtOnlyEnds.endAt = some 132 ∧ yes deathEnds.byDeath ∧ deathEnds.endAt = some 128 ∧
  no courtRestrictsOnly.ended ∧ no wrongNoticeToEnd.ended ∧ yes immediateEnding.byRevocation ∧ immediateEnding.endAt = some 123 ∧
  yes deathBeforeCourt.byDeath ∧ no deathBeforeCourt.byRevocation ∧ deathBeforeCourt.endAt = some 128 ∧
  yes courtBeforeDeath.byRevocation ∧ no courtBeforeDeath.byDeath ∧ courtBeforeDeath.endAt = some 132 ∧
  yes courtWithOpenDeathEvidence.ended ∧ courtWithOpenDeathEvidence.endAt = none ∧
  yes beforeDeathEvidenceFiled.ended ∧ openBy beforeDeathEvidenceFiled.residentDeathRecorded ∧
  openBy beforeDeathEvidenceFiled.byRevocation ∧ beforeDeathEvidenceFiled.endAt = none := by decide

private def row (id description : String) (results : List (Branch String)) (asOf : Tick := care.context.asOf) :
    PackageCase :=
  ⟨"BETREUUNGSENDE-" ++ id,description,results,some asOf,[],[]⟩

def cases : List PackageCase := [
  row "DISMISSED-CARETAKER" "Die Entlassung wird mit Bekanntgabe wirksam. Der bisherige Aufgabenkreis bleibt in der Betreuung erforderlich." dismissed.findings,
  row "DISMISSAL-STILL-PENDING" "Der Beschluss zur Entlassung wird erst nach der im Fall geprüften Zeitmarke wirksam bekannt gegeben." dismissalStillPending.findings,
  row "CARETAKER-DIES" "Die bestellte Person stirbt und ihr Aufgabenkreis besteht fort." (afterCaregiverDeath.findings ++ onlyCaretakerDied.findings),
  row "SUCCESSOR-EFFECTIVE-ON-DISMISSAL" "Die neue Bestellung wird wirksam, als der bisherige Betreuer wirksam entlassen wird." appointedAtDismissal.findings,
  row "SUCCESSOR-ORDER-INEFFECTIVE" "Die Nachfolgeperson wurde benannt. Ein wirksamer Bestellungsbeschluss liegt nach vollständiger Prüfung nicht vor."
    ineffectiveSuccessor.findings,
  row "SUCCESSOR-EFFECTIVE-AFTER-CARETAKER-DEATH" "Die neue Bestellung wird einige Zeit nach dem Tod des Betreuers wirksam." appointedAfterDeath.findings,
  row "PREVIOUS-CARETAKER-NEVER-APPOINTED" "Die verstorbene Person war als Betreuer vorgesehen. Ihre wirksame Bestellung ist ausgeschlossen."
    neverAppointed.findings,
  row "SUCCESSOR-AND-DEATH-SAME-TICK" "Der zeitliche Ablauf von Tod des Betreuers und neuer Bestellung ist an derselben Zeitmarke ungeklärt." sameTimeAsDeath.findings,
  row "RESIDENT-DIES-AFTER-CARETAKER" "Der Tod des Betreuers löst die Nachfolgeregel aus. Erst später endet die Betreuung durch den Tod des Betreuten."
    (caretakerDeathFollowedByResidentDeath.findings ++ deathEnds.findings),
  row "RESIDENT-DIES-BEFORE-CARETAKER" "Die Betreuung endet durch den Tod des Betreuten vor dem späteren Tod des früheren Betreuers."
    (residentAlreadyDead.findings ++ earlyResidentDeath.findings),
  row "WHOLE-CARE-REVOKED" "Das Gericht hebt die gesamte Betreuung auf. Der Beschluss wird mit ordnungsgemäßer Bekanntgabe wirksam." courtOnlyEnds.findings,
  row "PARTIAL-CHANGE-ONLY" "Der Gerichtsbeschluss schränkt nur einen Teil des Aufgabenkreises ein." courtRestrictsOnly.findings,
  row "WRONG-NOTICE-RECIPIENT" "Der Aufhebungsbeschluss wird der falschen Person bekannt gegeben. Der einschlägige Bekanntgabeweg ist nach vollständiger Prüfung ausgeschlossen." wrongNoticeToEnd.findings,
  row "IMMEDIATE-EFFECT-NOTICE" "Die gerichtliche vollständige Aufhebung wird mit angeordneter Sofortwirkung dem Betroffenen wirksam bekannt gegeben." immediateEnding.findings,
  row "DEATH-RECORD-LATER-THAN-DEATH" "Die Urkunde wird später aktenkundig. Die Betreuung endet am belegten Todestag." deathEnds.findings,
  row "DEATH-PREVAILS-BEFORE-COURT-NOTICE" "Die betreute Person stirbt nach Erlass des Aufhebungsbeschlusses, bevor dieser durch Bekanntgabe wirksam würde." deathBeforeCourt.findings,
  row "DEATH-CERTIFICATE-AVAILABLE-ONLY-LATER" "Das Ende der Betreuung steht beim Bewertungsstand fest. Die Urkunde zum möglicherweise früheren Tod wird erst danach aktenkundig."
    beforeDeathEvidenceFiled.findings beforeDeathEvidenceFiled.care.context.asOf,
  row "COURT-REVOCATION-PRECEDES-LATER-DEATH" "Der Aufhebungsbeschluss ist bereits wirksam, als die ehemals betreute Person später stirbt." courtBeforeDeath.findings,
  row "END-PROVED-EARLIEST-DATE-OPEN" "Die vollständige gerichtliche Aufhebung ist bewiesen. Ob die Betreuung schon zuvor durch Tod endete, bleibt offen." courtWithOpenDeathEvidence.findings]

end Examples

def package : Package := ⟨"adult-care-termination", "Betreuernachfolge und Ende der Betreuung nach §§ 1869–1870 BGB", Examples.cases⟩

end GermanLegalLean.BGB.AdultCareTermination
