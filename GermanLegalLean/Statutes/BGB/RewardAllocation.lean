import GermanLegalLean.Statutes.BGB.PublicReward

namespace GermanLegalLean.BGB.RewardAllocation

open Std.Internal (Rat mkRat)
open PublicReward (Announcement Completion Reward RevocationFile)
open Obligations (Datum)
open PerformanceBreach (Occurrence)

abbrev firstSource := "bgb.659.1.1.first-completed-independent-performance"
abbrev equalSource := "bgb.659.2.1.equal-shares-for-simultaneous-performance"
abbrev lotSource := "bgb.659.2.2.drawing-of-lots-for-indivisible-award-or-sole-recipient"

private def fact (source label : String) (e : Evidence) : Guard := .fact label e [source]
private def gap (source label : String) : Guard := fact source label .unknown

structure CompletedClaim where
  performance : Completion
  revocations : RevocationFile
  deriving Repr

def CompletedClaim.independentlyEligible (p : CompletedClaim) (a : Announcement) (asOf : Tick) : Guard := .all [
  p.performance.qualifies a p.revocations asOf,
  fact firstSource "Die Person hat die belohnte Handlung eigenständig vorgenommen" p.performance.independentlyPerformed]

structure CompletedFile where
  announcement : String
  entries : List CompletedClaim
  checkedThrough : Datum Tick
  allRelevantIndependentActsRecorded : Evidence := .unknown
  actuallySimultaneousAmongEarliestAtEqualMarks : Evidence := .unknown
  deriving Repr

def CompletedFile.closedThrough (f : CompletedFile) (a : Announcement) (asOf needed : Tick) : Guard := .all [
  .check "Akte über die Vornahmen ist genau der bezeichneten Auslobung zugeordnet" (f.announcement == a.id),
  fact firstSource "Alle bis zum geprüften Zeitpunkt in Betracht kommenden eigenständigen Vornahmen sind geprüft"
    f.allRelevantIndependentActsRecorded,
  f.checkedThrough.checked "Ende der abgeschlossenen Erfassung dieser Vornahmen" [firstSource] fun last =>
    .check "Die vollständige Erfassung reicht bis zum benötigten Zeitpunkt und liegt vor der Bewertung"
      (needed ≤ last && last ≤ asOf)]

private def CompletedFile.uniqueEntries (f : CompletedFile) : Guard :=
  let ids := f.entries.map (·.performance.performed.name)
  if ids.Nodup then .top else fact firstSource "Geprüfte Vornahmen verwenden wiederholt eine Ereigniskennung" .disputed

structure CandidateGroup where
  reference : String
  people : List String
  determinedAt : Tick
  eligibility : Guard
  sameRank : Guard := .top
  deriving Repr

private def CompletedFile.earliestKnown (f : CompletedFile) (a : Announcement) (asOf : Tick) : Option Tick :=
  let eligible := f.entries.filter (fun e => (e.independentlyEligible a asOf).established)
  (eligible.map (·.performance.performed.atTime)).min?

def CompletedFile.earliest (f : CompletedFile) (a : Announcement) (asOf : Tick) : CandidateGroup :=
  match f.earliestKnown a asOf with
  | none =>
    let allExcluded := Guard.all (f.entries.map fun entry => .deny (entry.independentlyEligible a asOf))
    let noCandidate := Guard.all [f.closedThrough a asOf asOf,allExcluded]
    ⟨a.id,[],asOf, .all [a.applies asOf,f.uniqueEntries,
      if noCandidate.established then fact firstSource "Eine berechtigte Vornahme ist in der vollständig geprüften Akte belegt" .no
      else gap firstSource "Mindestens eine eigenständige wirksame Vornahme zur Bestimmung des ersten Zeitpunkts"],.top⟩
  | some first =>
    let people := ((f.entries.filter fun entry =>
      entry.performance.performed.atTime == first && (entry.independentlyEligible a asOf).established).map
        (·.performance.person)).eraseDups
    let readiness := Guard.all (f.entries.map fun entry =>
      let position := entry.performance.performed
      let eligibility := entry.independentlyEligible a asOf
      if eligibility.established || eligibility.established false ||
          (position.established == .yes && first < position.atTime) then .top
      else gap firstSource ("Tatsächliche oder rechtliche Einordnung der möglichen weiteren Vornahme " ++ position.name))
    ⟨a.id,people,first,.all [a.applies asOf,f.uniqueEntries,f.closedThrough a asOf first,readiness],
      if 1 < people.length then
        fact equalSource "Die Vornahmen verschiedener berechtigter Personen waren bei der gleichen Zeitmarke tatsächlich gleichzeitig"
          f.actuallySimultaneousAmongEarliestAtEqualMarks
      else .top⟩

def CandidateGroup.soleWinner (g : CandidateGroup) (person : String) (source : String := firstSource) : Guard :=
  if !g.eligibility.established then g.eligibility
  else .all [g.eligibility,
    if g.people == [person] then .top
    else if !g.people.contains person || g.sameRank.established then
      fact source "Die Person hat die einzige vorrangige Vornahme erbracht" .no
    else gap source "Reihenfolge der für den Vorrang maßgeblichen Vornahmen bei gleicher Zeitmarke"]

def CandidateGroup.includes (g : CandidateGroup) (person source : String) : Guard :=
  if !g.eligibility.established then g.eligibility
  else .all [g.eligibility,g.sameRank,
    .fact "Mehrere als gleichrangig festgestellte Personen sind eindeutig bezeichnet"
      (if 1 < g.people.length && g.people.Nodup && g.people.all (!·.isEmpty) then .yes else .no) [source],
    .check "Die beurteilte Person gehört zu den genau bezeichneten gleichrangigen Personen" (g.people.contains person)]

def CompletedFile.repeated (f : CompletedFile) (a : Announcement) (asOf : Tick) : Guard :=
  let findings := f.entries.map (·.independentlyEligible a asOf)
  let count := (findings.filter (·.established)).length
  .all [a.applies asOf,f.uniqueEntries,
    if 1 < count then fact firstSource "Die ausgelobte Handlung ist mehrfach wirksam und eigenständig vorgenommen" .yes
    else if (f.closedThrough a asOf asOf).established && findings.all (fun g => g.established || g.established false) then
      fact firstSource "Die ausgelobte Handlung ist mehrfach wirksam und eigenständig vorgenommen" .no
    else gap firstSource "Eine mögliche weitere eigenständige Vornahme ist noch nicht abschließend eingeordnet"]

def CompletedFile.priorRecipient (f : CompletedFile) (a : Announcement) (person : String) (asOf : Tick) : Guard :=
  .all [f.repeated a asOf,(f.earliest a asOf).soleWinner person]

def divisionPermitted (reward : Reward) (oneOnly : Evidence) (source : String) : Guard := .all [
  reward.divisibility source,.deny (fact source "Nach der Auslobung ist ausschließlich eine Person zur Belohnung bestimmt" oneOnly)]

def lotRequired (reward : Reward) (oneOnly : Evidence) (source : String) : Guard := .any [
  .deny (reward.divisibility source),fact source "Nach Inhalt der Auslobung kann nur eine Person die Belohnung erhalten" oneOnly]

def CandidateGroup.equalShare (g : CandidateGroup) (person : String) (reward : Reward)
    (oneOnly : Evidence) (source : String) : Guard × Option Rat :=
  let guard := Guard.all [g.includes person source,divisionPermitted reward oneOnly source]
  (guard,if guard.established then some (mkRat 1 g.people.length) else none)

structure LotDraw where
  reference : String
  allActualParticipants : List String
  winner : String
  performed : Occurrence
  validLotForExactlyTheseCandidates : Evidence := .unknown
  followsDeterminationAtSameTime : Evidence := .unknown
  deriving Repr

def LotDraw.drawnWinner (l : LotDraw) (g : CandidateGroup) (person : String) (reward : Reward)
    (oneOnly : Evidence) (asOf : Tick) (source : String) : Guard := .all [
  g.includes person source,lotRequired reward oneOnly source,
  .check "Losverfahren bezieht sich auf denselben Vorgang und schließt genau seine berechtigten Personen ein"
    (l.reference == g.reference && !l.performed.name.isEmpty && l.winner == person &&
      l.allActualParticipants.Nodup && l.allActualParticipants.all g.people.contains &&
      g.people.all l.allActualParticipants.contains),
  l.performed.observed asOf "Die Auslosung ist tatsächlich durchgeführt" [source],
  if l.performed.atTime == g.determinedAt then
    fact source "Die Auslosung folgte bei gleicher Zeitmarke nach Feststellung des Teilnehmerkreises"
      l.followsDeterminationAtSameTime
  else .check "Auslosung folgt der Feststellung des zuständigen Kreises" (g.determinedAt < l.performed.atTime),
  fact source "Das konkret dokumentierte Losverfahren ist rechtlich gültig für diesen Teilnehmerkreis"
    l.validLotForExactlyTheseCandidates]

end GermanLegalLean.BGB.RewardAllocation
