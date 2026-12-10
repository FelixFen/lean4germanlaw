import GermanLegalLean.Statutes.BGB.RewardAllocation

namespace GermanLegalLean.BGB.PrizeContest

open Obligations (Datum)
open PerformanceBreach (Occurrence)
open PublicReward (Announcement Completion RevocationFile)
open RewardAllocation (CandidateGroup LotDraw)
open Std.Internal (Rat)

abbrev deadlineSource := "bgb.661.1.1.submission-period-in-public-announcement"
abbrev judgeSource := "bgb.661.2.1.assessment-by-named-person-or-issuer"
abbrev bindingSource := "bgb.661.2.2.decision-binds-participants"
abbrev equalSource := "bgb.661.3.1.equal-merit-refers-to-section-659-2"
abbrev ownershipSource := "bgb.661.4.1.ownership-transfer-only-if-required-in-announcement"

private def fact (source label : String) (e : Evidence) : Guard := .fact label e [source]
private def gap (source label : String) : Guard := fact source label .unknown

structure Contest where
  announcement : Announcement
  actuallyOffersCompetitivePrize : Evidence := .unknown
  publiclyDesignatesJudge : Datum (Option String)
  announcedTransferOfOwnership : Evidence := .unknown
  deriving Repr

def Contest.valid (c : Contest) (asOf : Tick) : Guard := .all [
  c.announcement.applies asOf,
  fact deadlineSource "Die öffentliche Auslobung stellt einen Preis für eine Bewerbung im Wettbewerb in Aussicht"
    c.actuallyOffersCompetitivePrize,
  c.announcement.latestPerformance.checked "In der öffentlichen Bekanntmachung bestimmte Bewerbungsfrist" [deadlineSource] fun
    | none => fact deadlineSource "Die Bekanntmachung bestimmt eine Bewerbungsfrist" .no
    | some deadline => .all [
      .check "Das bestimmte Bewerbungsende liegt frühestens bei der Bekanntmachung" (c.announcement.published.atTime ≤ deadline),
      fact deadlineSource "Das vorgegebene Fristende gilt nach rechtlicher Prüfung für genau die öffentliche Bewerbung"
        c.announcement.validPeriodAssignedForThisTask]]

def Contest.judge (c : Contest) (person : String) (asOf : Tick) : Guard := .all [
  c.valid asOf,
  c.publiclyDesignatesJudge.checked "Die in der Auslobung als entscheidend bezeichnete Person oder belegtes Fehlen"
    [judgeSource] fun
      | some judge => .check "Es entscheidet genau die in der Auslobung bezeichnete Person"
          (!judge.isEmpty && judge == person)
      | none => .check "Mangels bezeichneter Person entscheidet die auslobende Person" (c.announcement.issuer == person)]

structure Submission where
  contest : String
  person : String
  work : String
  entered : Occurrence
  qualifiesAsSubmissionInThisContest : Evidence := .unknown
  afterAnnouncementAtSharedTime : Evidence := .unknown
  revocations : RevocationFile
  deriving Repr

def Submission.timely (s : Submission) (c : Contest) (asOf : Tick) : Guard := .all [
  c.valid asOf,
  .check "Die Bewerbung gehört zu diesem Wettbewerb und ihr Urheber, Werk und tatsächlicher Eingang sind bezeichnet"
    (s.contest == c.announcement.id && !s.person.isEmpty && !s.work.isEmpty && !s.entered.name.isEmpty),
  s.entered.observed asOf "Rechtlich maßgeblicher tatsächlicher Eingang der Bewerbung" [deadlineSource],
  if s.entered.name == c.announcement.published.name then
    fact deadlineSource "Bewerbung und Bekanntmachung tragen dieselbe Ereigniskennung" .disputed
  else if s.entered.atTime == c.announcement.published.atTime then
    fact deadlineSource "Die Bewerbung folgte bei gleicher Zeitmarke auf die Bekanntmachung" s.afterAnnouncementAtSharedTime
  else .check "Bewerbung erfolgt frühestens nach Bekanntmachung"
    (c.announcement.published.atTime < s.entered.atTime),
  c.announcement.timeSatisfies s.entered.atTime,
  fact deadlineSource "Der bezeichnete Eingang ist rechtlich eine Bewerbung gerade in dieser Preisbewerbung"
    s.qualifiesAsSubmissionInThisContest]

def Submission.eligible (s : Submission) (c : Contest) (asOf : Tick) : Guard :=
  let forRevocation : Completion := {
    announcement := s.contest
    person := s.person
    actOrResult := c.announcement.task.identity
    performed := s.entered }
  .all [s.timely c asOf,.deny (s.revocations.effective c.announcement forRevocation asOf)]

structure Admission where
  submission : Submission
  assessor : String
  decision : Occurrence
  substantiveConformity : Evidence := .unknown
  actualDecisionOnPreciselyThisApplication : Evidence := .unknown
  followsEntryAtSharedTime : Evidence := .unknown
  deriving Repr

def Admission.effective (a : Admission) (c : Contest) (asOf : Tick) : Guard := .all [
  a.submission.eligible c asOf,c.judge a.assessor asOf,
  a.decision.observed asOf "Die zuständige Person hat die Bewerbung beurteilt" [bindingSource],
  if a.decision.name == a.submission.entered.name then
    fact bindingSource "Bewerbung und Beurteilung verwenden dieselbe Ereigniskennung" .disputed
  else if a.decision.atTime == a.submission.entered.atTime then
    fact bindingSource "Entscheidung folgt bei gleicher Zeitmarke auf den Bewerbungseingang" a.followsEntryAtSharedTime
  else .check "Tatsächliche Beurteilung folgt dem Eintritt der Bewerbung"
    (a.submission.entered.atTime < a.decision.atTime),
  .check "Die Entscheidung ist bestimmt" !a.decision.name.isEmpty,
  fact bindingSource "Es liegt eine rechtlich bindende Entscheidung zu gerade dieser Bewerbung vor"
    a.actualDecisionOnPreciselyThisApplication]

def Admission.admitted (a : Admission) (c : Contest) (asOf : Tick) : Guard := .all [
  a.effective c asOf,
  fact judgeSource "Die zuständige Person hat entschieden, dass die Bewerbung der Auslobung entspricht"
    a.substantiveConformity]

def Admission.rejected (a : Admission) (c : Contest) (asOf : Tick) : Guard := .all [
  a.effective c asOf,
  .deny (fact judgeSource "Die zuständige Person hat entschieden, dass die Bewerbung der Auslobung entspricht"
    a.substantiveConformity)]

structure Selection where
  contest : String
  assessor : String
  preferencesMade : Occurrence
  best : List Admission
  allValidApplicationsConsidered : Evidence := .unknown
  actualDecisionOnPreference : Evidence := .unknown
  identicalMeritIfSeveral : Evidence := .unknown
  afterCloseAtSharedTime : Evidence := .unknown
  afterAdmissionAtSharedTime : Evidence := .unknown
  deriving Repr

def Selection.binding (p : Selection) (c : Contest) (asOf : Tick) : Guard := .all [
  c.judge p.assessor asOf,
  .check "Die bindende Auswahl bezieht sich auf die genau bezeichnete Preisbewerbung mit mindestens einer vorzugswürdigen Bewerbung"
    (p.contest == c.announcement.id && !p.preferencesMade.name.isEmpty && !p.best.isEmpty),
  p.preferencesMade.observed asOf "Tatsächlich ergangene Auswahlentscheidung" [bindingSource],
  fact bindingSource "Die zuständige Person hat die Vorzugsentscheidung für diesen Wettbewerb tatsächlich getroffen"
    p.actualDecisionOnPreference,
  fact judgeSource "Alle rechtzeitig eingegangenen und einschlägigen Bewerbungen sind in der Auswahl berücksichtigt"
    p.allValidApplicationsConsidered,
  c.announcement.latestPerformance.checked "Maßgebliches Ende der Bewerbungsfrist" [judgeSource] fun
    | none => .bottom
    | some ends =>
      if ends == p.preferencesMade.atTime then
        fact judgeSource "Auswahlentscheidung folgt bei gleicher Zeitmarke auf das Ende der Bewerbungsfrist"
          p.afterCloseAtSharedTime
      else .check "Auswahlentscheidung folgt auf das Ende der Bewerbungsfrist" (ends < p.preferencesMade.atTime),
  .check "Die bevorzugten Bewerbungen sind über verschiedene Ereigniskennungen eindeutig bezeichnet"
    ((p.best.map (·.submission.entered.name)).Nodup),
  .all (p.best.map fun b => .all [
    b.admitted c asOf,
    if b.decision.name == p.preferencesMade.name && b.decision.atTime == p.preferencesMade.atTime then .top
    else if b.decision.name == p.preferencesMade.name then
      fact bindingSource "Zulassung und Auswahl verwenden dieselbe Ereigniskennung mit verschiedenen Zeiten" .disputed
    else if b.decision.atTime == p.preferencesMade.atTime then
      fact bindingSource "Zulassung liegt bei gleicher Zeitmarke vor der gesonderten Auswahlentscheidung"
        p.afterAdmissionAtSharedTime
    else .check "Berücksichtigte Bewerbung wurde bis zur Auswahlentscheidung wirksam zugelassen"
      (b.decision.atTime < p.preferencesMade.atTime)])]

def Selection.group (p : Selection) (c : Contest) (asOf : Tick) : CandidateGroup :=
  let people := p.best.map (·.submission.person)
  ⟨c.announcement.id,people,p.preferencesMade.atTime,
    .all [p.binding c asOf,
      if people.Nodup then .top else gap equalSource "Mehrere gleich bewertete Bewerbungen derselben Person benötigen eine gesonderte Aufteilungsprüfung"],
    if 1 < people.length then
      fact equalSource "Die zuständige Person hat die konkret ausgewählten Bewerbungen als gleich würdig beurteilt" p.identicalMeritIfSeveral
    else .top⟩

def Selection.fullPrize (p : Selection) (c : Contest) (person : String) (asOf : Tick) : Guard :=
  (p.group c asOf).soleWinner person judgeSource

def Selection.equalShare (p : Selection) (c : Contest) (person : String) (asOf : Tick) : Guard × Option Rat :=
  (p.group c asOf).equalShare person c.announcement.reward c.announcement.requiresOnlyOneRecipient equalSource

def Selection.lotWinner (p : Selection) (c : Contest) (lot : LotDraw) (person : String) (asOf : Tick) : Guard :=
  lot.drawnWinner (p.group c asOf) person c.announcement.reward c.announcement.requiresOnlyOneRecipient asOf equalSource

structure OwnershipDemand where
  contest : String
  claimant : String
  entrant : String
  work : String
  thisSubmittedWorkFallsUnderTheAnnouncedDemand : Evidence := .unknown
  deriving Repr

def OwnershipDemand.mayDemand (d : OwnershipDemand) (c : Contest) (s : Submission) (asOf : Tick) : Guard := .all [
  s.eligible c asOf,
  .check "Das Übertragungsverlangen betrifft an dieser Stelle gerade das eingereichte Werk und seinen Bewerber"
    (d.contest == c.announcement.id && d.claimant == c.announcement.issuer &&
      d.entrant == s.person && d.work == s.work),
  fact ownershipSource "Die Auslobung bestimmt die Übertragung des Eigentums an dem Werk"
    c.announcedTransferOfOwnership,
  fact ownershipSource "Die in der Auslobung konkret getroffene Übertragungsbedingung erfasst jetzt genau dieses eingereichte Werk"
    d.thisSubmittedWorkFallsUnderTheAnnouncedDemand]

end GermanLegalLean.BGB.PrizeContest
