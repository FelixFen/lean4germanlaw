import GermanLegalLean.Statutes.BGB.RewardAllocation

namespace GermanLegalLean.BGB.JointRewardDistribution

open Std.Internal (Rat)
open PublicReward (Announcement Completion RevocationFile)
open RewardAllocation (CandidateGroup LotDraw divisionPermitted lotRequired)
open Obligations (Datum)
open PerformanceBreach (Occurrence)

abbrev equitableSource := "bgb.660.1.1.joint-contributors-share-according-to-equitable-assessment"
abbrev manifestSource := "bgb.660.1.2.manifestly-unfair-distribution-not-binding"
abbrev courtSource := "bgb.660.1.2.court-replaces-manifestly-unfair-distribution"
abbrev refusalSource := "bgb.660.2.1.refusal-pending-the-contributors-dispute"
abbrev depositSource := "bgb.660.2.1.contributor-may-demand-deposit-for-all"
abbrev lotSource := "bgb.660.3.1.drawing-lots-if-indivisible-or-reserved-for-one"

private def fact (source label : String) (e : Evidence) : Guard := .fact label e [source]
private def gap (source label : String) : Guard := fact source label .unknown

structure Contribution where
  announcement : String
  participant : String
  position : String
  event : Occurrence
  causallyContributedToThisExactSuccess : Evidence := .unknown
  deriving Repr

def Contribution.qualifies (p : Contribution) (a : Announcement) (success : Occurrence) (asOf : Tick) : Guard := .all [
  .check "Beitrag gehört zu genau dieser Auslobung und ist für die konkrete Person bezeichnet"
    (p.announcement == a.id && !p.participant.isEmpty && !p.position.isEmpty && !p.event.name.isEmpty),
  p.event.observed asOf "Der Beitrag zum bezeichneten Erfolg wurde tatsächlich geleistet" [equitableSource],
  .check "Beitrag liegt nicht erst nach Herbeiführung des gemeinsamen Erfolgs" (p.event.atTime ≤ success.atTime),
  if p.event.name == success.name && p.event.atTime != success.atTime then
    fact equitableSource "Dasselbe identifizierte Ereignis ist als Beitrag und Erfolg mit verschiedenen Zeitpunkten belegt" .disputed
  else .top,
  fact equitableSource "Die bezeichnete Person wirkte gerade durch diesen Beitrag am bewirkten Erfolg mit"
    p.causallyContributedToThisExactSuccess]

structure JointCase where
  completion : Completion
  revocations : RevocationFile
  contributors : List Contribution
  allAndOnlyRelevantContributors : Evidence := .unknown
  payoutIncludesAllOfThesePeopleAfterAnyPersonalLimit : Evidence := .unknown
  deriving Repr

def JointCase.people (c : JointCase) : List String := c.contributors.map (·.participant)

def JointCase.personalEligibility (c : JointCase) (a : Announcement) (asOf : Tick) : Guard :=
  let revokesFor := fun (person : Contribution) =>
    let individual := {c.completion with person := person.participant}
    c.revocations.notices.any (fun notice => (notice.effectiveAgainst a individual asOf).established)
  match c.contributors.find? revokesFor with
  | some person =>
    fact equitableSource ("Vor dem gemeinsam bewirkten Erfolg wurde ein wirksamer Widerruf für " ++ person.participant ++
      " festgestellt. Die behauptete Berechtigung aller Beitragenden muss damit in Einklang gebracht werden.")
      (match c.payoutIncludesAllOfThesePeopleAfterAnyPersonalLimit with
      | .yes | .disputed => .disputed
      | .no | .unknown => .no)
  | none =>
    fact equitableSource "Alle gezählten Beteiligten sind in diesem Fall unter Einschluss persönlicher Widerrufe anspruchsberechtigt"
      c.payoutIncludesAllOfThesePeopleAfterAnyPersonalLimit

def JointCase.qualifies (c : JointCase) (a : Announcement) (asOf : Tick) : Guard := .all [
  c.completion.qualifies a c.revocations asOf,
  match a.task with
  | .result _ => .top
  | .act _ => fact equitableSource "Gerade ein gemeinsam bewirkter Erfolg ist Gegenstand der Auslobung" .no,
  .check "Beteiligte sind mehrere verschiedene Personen und die Person der Ergebnisakte gehört dazu"
    (1 < c.people.length && c.people.Nodup && c.people.contains c.completion.person),
  fact equitableSource "Alle Beteiligten an genau diesem gemeinsam erzielten Erfolg sind erfasst" c.allAndOnlyRelevantContributors,
  c.personalEligibility a asOf,
  .all (c.contributors.map (fun p => p.qualifies a c.completion.performed asOf))]

def JointCase.group (c : JointCase) (a : Announcement) (asOf : Tick) : CandidateGroup :=
  ⟨a.id,c.people,c.completion.performed.atTime,c.qualifies a asOf,.top⟩

structure Share where
  person : String
  fraction : Rat
  deriving Repr

def sumOfShares (xs : List Share) : Rat := xs.foldl (fun total item => total + item.fraction) 0

def sharesMatch (xs : List Share) (expected : List String) (source : String) : Guard :=
  let persons := xs.map (·.person)
  .all [
    .check "Verteilung umfasst genau die beteiligten Personen ohne doppelte Buchungen"
      (persons.Nodup && persons.all expected.contains && expected.all persons.contains),
    fact source "Anteile sind nicht negativ und schöpfen die gesamte Belohnung genau einmal aus"
      (if xs.all (fun row => decide (0 ≤ row.fraction)) && sumOfShares xs == 1 then .yes else .no)]

structure Allocation where
  announcement : String
  issuer : String
  announcedAllocation : Occurrence
  shares : List Share
  consideredIndividualContributionsEquitably : Evidence := .unknown
  manifestlyInequitable : Evidence := .unknown
  deriving Repr

def Allocation.proposed (p : Allocation) (c : JointCase) (a : Announcement) (asOf : Tick) : Guard := .all [
  c.qualifies a asOf,divisionPermitted a.reward a.requiresOnlyOneRecipient equitableSource,
  .check "Der Auslobende hat für die konkret bezeichnete Auslobung eine eigene Verteilung getroffen"
    (p.announcement == a.id && p.issuer == a.issuer && !p.announcedAllocation.name.isEmpty &&
      p.announcedAllocation.name != c.completion.performed.name),
  p.announcedAllocation.observed asOf "Auslobender hat seine bezeichnete Verteilung vorgenommen" [equitableSource],
  .check "Die Verteilung liegt bei oder nach dem konkret gemeinsam bewirkten Erfolg"
    (c.completion.performed.atTime ≤ p.announcedAllocation.atTime)]

def Allocation.mustAllocateEquitably (c : JointCase) (a : Announcement) (asOf : Tick) : Guard := .all [
  c.qualifies a asOf,divisionPermitted a.reward a.requiresOnlyOneRecipient equitableSource]

def Allocation.binding (p : Allocation) (c : JointCase) (a : Announcement) (asOf : Tick) : Guard := .all [
  p.proposed c a asOf,
  sharesMatch p.shares c.people equitableSource,
  .deny (fact manifestSource "Die Verteilung des Auslobenden ist offenbar unbillig" p.manifestlyInequitable)]

def Allocation.fulfilsEquitableDuty (p : Allocation) (c : JointCase) (a : Announcement) (asOf : Tick) : Guard := .all [
  p.binding c a asOf,
  fact equitableSource "Auslobender hat den konkreten Anteil jedes einzelnen Beitrags nach billigem Ermessen berücksichtigt"
    p.consideredIndividualContributionsEquitably]

def Allocation.nonbindingForManifestInequity (p : Allocation) (c : JointCase) (a : Announcement) (asOf : Tick) : Guard := .all [
  p.proposed c a asOf,
  fact manifestSource "Die Verteilung des Auslobenden ist offenbar unbillig und bindet deshalb nicht" p.manifestlyInequitable]

def Allocation.judicialAllocationNecessary (p : Allocation) (c : JointCase) (a : Announcement) (asOf : Tick) : Guard := .all [
  p.nonbindingForManifestInequity c a asOf,
  fact courtSource "Die offenbar unbillige Verteilung ist durch Urteil zu ersetzen" .yes]

structure Judgment where
  announcement : String
  replacedDistribution : String
  ruling : Occurrence
  shares : List Share
  effectiveJudicialAllocationForThisReward : Evidence := .unknown
  deriving Repr

def Judgment.binding (s : Judgment) (p : Allocation) (c : JointCase) (a : Announcement) (asOf : Tick) : Guard := .all [
  p.judicialAllocationNecessary c a asOf,
  .check "Urteil ersetzt genau die bezeichnete offenbar unbillige Verteilung"
    (s.announcement == a.id && s.replacedDistribution == p.announcedAllocation.name && !s.ruling.name.isEmpty &&
      s.ruling.name != p.announcedAllocation.name),
  s.ruling.observed asOf "Gericht hat die konkrete Verteilung durch Urteil vorgenommen" [courtSource],
  .check "Die gerichtliche Verteilung liegt nach der ursprünglichen Festlegung" (p.announcedAllocation.atTime < s.ruling.atTime),
  fact courtSource "Das Urteil bewirkt die verbindliche Bestimmung der konkreten Belohnungsverteilung"
    s.effectiveJudicialAllocationForThisReward,
  sharesMatch s.shares c.people courtSource]

def Allocation.monetaryShare (p : Allocation) (person : String) (c : JointCase) (a : Announcement) (asOf : Tick) : Option Rat :=
  if !(p.binding c a asOf).established then none else do
    let share ← p.shares.find? (·.person == person)
    a.reward.monetaryFraction share.fraction

def Judgment.monetaryShare (s : Judgment) (person : String) (p : Allocation) (c : JointCase) (a : Announcement)
    (asOf : Tick) : Option Rat :=
  if !(s.binding p c a asOf).established then none else do
    let share ← s.shares.find? (·.person == person)
    a.reward.monetaryFraction share.fraction

structure Dispute where
  announcement : String
  allocation : String
  challenger : String
  challenged : Occurrence
  expresslyDoesNotRecogniseThisAllocationAsBinding : Evidence := .unknown
  settled : Datum (Option Occurrence)
  deriving Repr

def Dispute.pending (d : Dispute) (p : Allocation) (c : JointCase) (a : Announcement) (asOf : Tick) : Guard := .all [
  p.proposed c a asOf,
  .check "Widerspruch eines Beteiligten betrifft genau die konkrete Verteilung derselben Belohnung"
    (d.announcement == a.id && d.allocation == p.announcedAllocation.name && c.people.contains d.challenger &&
      !d.challenged.name.isEmpty && d.challenged.name != p.announcedAllocation.name),
  d.challenged.observed asOf "Beteiligter erkennt die Verteilung nicht als verbindlich an" [refusalSource],
  .check "Geprüfter Widerspruch bezieht sich auf eine bereits erklärte Verteilung"
    (p.announcedAllocation.atTime ≤ d.challenged.atTime),
  fact refusalSource "Person hat gegenüber dem verbindlich behandelten Ergebnis die Anerkennung zurückgewiesen"
    d.expresslyDoesNotRecogniseThisAllocationAsBinding,
  d.settled.checked "Erledigung des Streits unter den beteiligten Personen" [refusalSource] fun
    | none => .top
    | some event =>
      if event.name == d.challenged.name || event.atTime < d.challenged.atTime then
        fact refusalSource "Zurückweisung und Ende desselben Streits sind zeitlich widersprüchlich" .disputed
      else .all [
        fact refusalSource "Zeitpunkt der Erledigung des Streits ist belegt" event.established,
        .check "Der Streit zwischen den Beteiligten war bis zur Bewertung noch nicht ausgetragen" (asOf < event.atTime)]]

def Dispute.mayRefusePerformance (d : Dispute) (p : Allocation) (c : JointCase) (a : Announcement) (asOf : Tick) : Guard :=
  d.pending p c a asOf

def Dispute.mayDemandDeposit (d : Dispute) (person : String) (p : Allocation)
    (c : JointCase) (a : Announcement) (asOf : Tick) : Guard := .all [
  d.pending p c a asOf,
  .check "Hinterlegung zugunsten aller darf von einem der Beteiligten verlangt werden" (c.people.contains person)]

def JointCase.needsLot (c : JointCase) (a : Announcement) (asOf : Tick) : Guard := .all [
  c.qualifies a asOf,lotRequired a.reward a.requiresOnlyOneRecipient lotSource]

def JointCase.lotWinner (c : JointCase) (a : Announcement) (asOf : Tick) (draw : LotDraw) (person : String) : Guard :=
  draw.drawnWinner (c.group a asOf) person a.reward a.requiresOnlyOneRecipient asOf lotSource

end GermanLegalLean.BGB.JointRewardDistribution
