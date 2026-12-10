import GermanLegalLean.Statutes.BGB.PackageTravelRescission

namespace GermanLegalLean.BGB.PackageTravelLodging

open PackageTravelContracts (Trip fact gap)
open PackageTravelChangeEvidence (Booking Schedule)
open PackageTravelRescission (ExtraordinaryCircumstances)
open Obligations (Datum)
open PerformanceBreach (Occurrence)

abbrev lodgingSource := "bgb.651k.4.1.necessary-lodging-for-up-to-three-nights-when-contracted-return-is-impossible"
abbrev limitSource := "bgb.651k.5.1.exceptions-to-the-three-night-limit"
abbrev unionSource := "bgb.651k.5.1.1.directly-applicable-union-duty-for-longer-lodging"
abbrev noticeSource := "bgb.651k.5.1.2.protected-traveller-needs-notified-at-least-forty-eight-hours"
abbrev mobilitySource := "bgb.651k.5.1.2a.reduced-mobility-and-accompanying-persons"
abbrev pregnancySource := "bgb.651k.5.1.2b.pregnant-travellers"
abbrev minorSource := "bgb.651k.5.1.2c.unaccompanied-minors"
abbrev careSource := "bgb.651k.5.1.2d.travellers-needing-particular-medical-assistance"

inductive ReturnDestination where
  | placeOfDeparture (place : String)
  | otherAgreedPlace (place : String) (partiesAgreed : Evidence)
  | unknown | disputed
  deriving Repr

def ReturnDestination.permitted : ReturnDestination → Guard
  | .placeOfDeparture place => .check "Der Ort der Abreise ist konkret benannt" !place.isEmpty
  | .otherAgreedPlace place agreed => .all [
    .check "Der andere Rückbeförderungsort ist benannt" !place.isEmpty,
    fact lodgingSource "Die Parteien haben den bezeichneten anderen Ort vereinbart" agreed]
  | .unknown => gap lodgingSource "Ort der Abreise oder vereinbarter anderer Rückbeförderungsort"
  | .disputed => fact lodgingSource "Ort der geschuldeten Rückbeförderung ist streitig" .disputed

structure ReturnObstacle where
  contract : String
  beneficiary : String
  scheduledReturn : String
  destination : ReturnDestination
  failure : Occurrence
  circumstances : ExtraordinaryCircumstances
  returnWasIncludedInThisContract : Evidence := .unknown
  impossibleBecauseOfThoseCircumstances : Evidence := .unknown
  invokingPartyLegallyRelevantToThisReturn : Evidence := .unknown
  deriving Repr

def ReturnObstacle.qualifies (r : ReturnObstacle) (b : Booking) (t : Trip) : Guard := .all [
  b.applies t,
  .check "Rückbeförderung ist konkret bezeichnet und für denselben Reisenden und Vertrag vorgesehen"
    (r.contract == b.contractId && r.beneficiary == t.traveller && !r.scheduledReturn.isEmpty && !r.failure.name.isEmpty),
  r.destination.permitted,
  fact lodgingSource "Die bezeichnete Rückbeförderung war Gegenstand des Pauschalreisevertrags"
    r.returnWasIncludedInThisContract,
  r.failure.observed t.asOf "Geschuldete Rückbeförderung ist für die bezeichnete Reise unmöglich" [lodgingSource],
  .check "Unvermeidbare Umstände bestehen bei Eintritt des Leistungshindernisses"
    (r.circumstances.circumstance.atTime ≤ r.failure.atTime &&
      r.circumstances.circumstance.name != r.failure.name &&
      (r.circumstances.invokingParty == t.traveller || r.circumstances.invokingParty == b.organiser)),
  fact lodgingSource "Die nach § 651h Abs. 3 Satz 2 beurteilte Partei ist für diese Rückbeförderung rechtlich maßgeblich"
    r.invokingPartyLegallyRelevantToThisReturn,
  r.circumstances.qualify b t r.circumstances.invokingParty,
  fact lodgingSource "Gerade die qualifizierten Umstände machen die geschuldete Rückbeförderung unmöglich"
    r.impossibleBecauseOfThoseCircumstances]

structure NeededLodging where
  contract : String
  returnService : String
  requiredNights : Datum Nat
  necessaryForThisTravellerBecauseOfTheObstacle : Evidence := .unknown
  deriving Repr

def NeededLodging.necessaryFor (n : NeededLodging) (r : ReturnObstacle) (b : Booking) (t : Trip) (night : Nat) : Guard :=
  .all [
    r.qualifies b t,
    .check "Beherbergungsbedarf gehört genau zu demselben Rückbeförderungsvorgang"
      (n.contract == b.contractId && n.returnService == r.scheduledReturn),
    fact lodgingSource "Die bezeichneten Nächte dieser Person sind wegen des qualifizierten Rückbeförderungshindernisses notwendig"
      n.necessaryForThisTravellerBecauseOfTheObstacle,
    n.requiredNights.checked "Anzahl der rechtlich als notwendig festgestellten Übernachtungen" [lodgingSource] fun total =>
      .check "Die konkret geprüfte Nacht liegt im notwendigen Beherbergungszeitraum" (1 ≤ night && night ≤ total)]

inductive UnionDuration where
  | nights (count : Nat)
  | notLimited
  deriving Repr

structure UnionObligation where
  contract : String
  returnService : String
  legalSource : String
  provider : String
  traveller : String
  actualDutyToProvideLodgingOrBearCost : Evidence := .unknown
  directlyApplicableAndAssignedToProviderForThisPerson : Evidence := .unknown
  period : Datum UnionDuration
  deriving Repr

inductive UnionProtection where
  | documented (obligation : UnionObligation) (allOtherLongerDutiesExcluded : Evidence)
  | excluded (noApplicableLongerDutyByTheProvider : Evidence)
  | unknown | disputed
  deriving Repr

def UnionObligation.covers (e : UnionObligation) (r : ReturnObstacle) (b : Booking) (t : Trip) (night : Nat) : Guard :=
  if e.contract != b.contractId || e.returnService != r.scheduledReturn || e.traveller != t.traveller then
    gap unionSource "Unmittelbare Pflicht des Leistungserbringers gehört zu genau dieser Reise, Person und Rückbeförderung"
  else .all [
    .check "Rechtsquelle und Leistungserbringer sind eindeutig bezeichnet" (!e.legalSource.isEmpty && !e.provider.isEmpty),
    fact unionSource "Die konkret bezeichnete unionsrechtliche Vorschrift ist unmittelbar anwendbar und verpflichtet diesen Leistungserbringer gegenüber der Person"
      e.directlyApplicableAndAssignedToProviderForThisPerson,
    fact unionSource "Der Leistungserbringer muss Beherbergung anbieten oder ihre Kosten tragen"
      e.actualDutyToProvideLodgingOrBearCost,
    e.period.checked "Dauer der tatsächlich unmittelbar geltenden Beherbergungspflicht" [unionSource] fun period =>
      match period with
      | .notLimited => fact unionSource "Die festgestellte unionsrechtliche Beherbergungspflicht ist zeitlich nicht begrenzt" .yes
      | .nights count =>
        if count ≤ 3 then fact unionSource "Unionsrecht verpflichtet für länger als drei Nächte" .no
        else if night ≤ count then fact unionSource "Längere unionsrechtliche Beherbergungspflicht umfasst die geprüfte Nacht" .yes
        else .atom ⟨"Reichweite von § 651k Abs. 5 Nr. 1 über eine bereits längere unionsrechtliche Höchstgrenze hinaus ist offen",
          .unknown,.interpretation,[unionSource]⟩]

def UnionProtection.covers (e : UnionProtection) (r : ReturnObstacle) (b : Booking) (t : Trip) (night : Nat) : Guard :=
  match e with
  | .documented duty othersClosed => .any [duty.covers r b t night,
      fact unionSource "Weitere unmittelbar anwendbare längere Pflichten eines Leistungserbringers bestehen"
        (absentEvidence othersClosed)]
  | .excluded noDuty => fact unionSource "Eine länger wirkende unionsrechtliche Beherbergungspflicht des Leistungserbringers ist gegeben"
      (absentEvidence noDuty)
  | .unknown => gap unionSource "Längere unmittelbar anwendbare Beherbergungspflicht des Leistungserbringers"
  | .disputed => fact unionSource "Länger wirkende unionsrechtliche Beherbergungspflicht ist streitig" .disputed

inductive ProtectedGroup where
  | impairedMobility (qualifiesUnderArticleTwoAOfRegulation1107 : Evidence)
  | accompaniesMobilityLimitedPerson (assistedPerson : String) (otherQualifiesUnderArticleTwoA : Evidence)
      (isActualCompanionOfThatPersonOnThisTrip : Evidence)
  | pregnant (pregnancyEstablishedForThisJourney : Evidence)
  | unaccompaniedMinor (completedLegalYears : Datum Nat) (travelsWithoutQualifiedAccompaniment : Evidence)
  | medical (particularCareNeededForThisTrip : Evidence)
  | excluded (allGroupsWereCheckedAndExcluded : Evidence)
  | unknown | disputed
  deriving Repr

def ProtectedGroup.applies (g : ProtectedGroup) (t : Trip) : Guard :=
  match g with
  | .impairedMobility applies =>
    fact mobilitySource "Eingeschränkte Mobilität dieser Person ist nach Art. 2 Buchst. a der Verordnung (EG) Nr. 1107/2006 rechtlich bestätigt"
      applies
  | .accompaniesMobilityLimitedPerson person qualifies accompanies => .all [
    .check "Begleitete Person ist bestimmt und von der Begleitperson verschieden" (!person.isEmpty && person != t.traveller),
    fact mobilitySource "Die begleitete Person fällt unter die bezeichnete unionsrechtliche Definition" qualifies,
    fact mobilitySource "Der Reisende ist die Begleitperson dieser Person auf derselben Reise" accompanies]
  | .pregnant established => fact pregnancySource "Die Reisende ist für diese Reise als schwanger festgestellt" established
  | .unaccompaniedMinor years alone => .all [
    years.checked "Vollendete Lebensjahre sind für den maßgeblichen Zeitpunkt rechtlich festgestellt" [minorSource]
      (fun age => .check "Die Person ist minderjährig" (age < 18)),
    fact minorSource "Der Minderjährige reist unbegleitet" alone]
  | .medical need =>
    fact careSource "Die Person braucht besondere medizinische Betreuung für diese Reise" need
  | .excluded allExcluded => fact noticeSource "Einer der gesetzlichen geschützten Personenkreise trifft zu" (absentEvidence allExcluded)
  | .unknown => gap noticeSource "Reisende Person ist einem der geschützten Personenkreise zugeordnet"
  | .disputed => fact noticeSource "Zugehörigkeit zu einem geschützten Personenkreis ist streitig" .disputed

structure EarlyKnowledge where
  contract : String
  traveller : String
  knownBy : String
  knew : Occurrence
  actuallyInformedAboutThisTravellersSpecialNeeds : Evidence := .unknown
  deriving Repr

def EarlyKnowledge.timely (n : EarlyKnowledge) (b : Booking) (s : Schedule) (t : Trip) : Guard := .all [
  .check "Information über besondere Bedürfnisse betrifft genau diesen Reisevertrag, den Veranstalter und den Reisenden"
    (n.contract == b.contractId && n.traveller == t.traveller && n.knownBy == b.organiser && !n.knew.name.isEmpty),
  n.knew.observed t.asOf "Veranstalter wurde von den besonderen Bedürfnissen in Kenntnis gesetzt" [noticeSource],
  fact noticeSource "Kenntnis umfasst die besonderen Bedürfnisse des konkret geschützten Reisenden"
    n.actuallyInformedAboutThisTravellersSpecialNeeds,
  s.withStart b noticeSource fun begins =>
    .check "Der Veranstalter war mindestens 48 Stunden vor Reisebeginn in Kenntnis gesetzt"
      (n.knew.atTime + 48 * 60 * 60 ≤ begins)]

structure Protection where
  union : UnionProtection
  group : ProtectedGroup
  knowledge : Datum EarlyKnowledge
  allOtherPersonalRoutesExcluded : Evidence := .unknown
  deriving Repr

def Protection.personal (p : Protection) (b : Booking) (s : Schedule) (t : Trip) : Guard := .any [
  .all [p.group.applies t,
    p.knowledge.checked "Mitteilung der besonderen Bedürfnisse an den Veranstalter ist zugeordnet" [noticeSource]
      (fun known => known.timely b s t)],
  fact noticeSource "Ein anderer Schutzgrund mit rechtzeitiger Mitteilung der besonderen Bedürfnisse ist festgestellt"
    (absentEvidence p.allOtherPersonalRoutesExcluded)]

def Protection.exceedsOrdinaryCap (p : Protection) (r : ReturnObstacle) (b : Booking)
    (s : Schedule) (t : Trip) (night : Nat) : Guard :=
  .any [p.union.covers r b t night,p.personal b s t]

def NeededLodging.costBearingOwedFor (n : NeededLodging) (r : ReturnObstacle) (p : Protection) (b : Booking)
    (s : Schedule) (t : Trip) (night : Nat) : Guard := .all [
  n.necessaryFor r b t night,
  if night ≤ 3 then fact lodgingSource "Die erforderliche Nacht liegt innerhalb der Drei-Nächte-Grenze" .yes
  else .all [
    p.exceedsOrdinaryCap r b s t night,
    fact limitSource "Für diese notwendige Nacht greift eine gesetzliche Ausnahme von der Drei-Nächte-Grenze" .yes]]

structure LodgingChoice where
  contract : String
  returnService : String
  actualLodging : String
  comparableToContractualLodging : Evidence := .unknown
  comparableLodgingReasonablyAvailable : Evidence := .unknown
  adequateFallbackIfNoComparableLodging : Evidence := .unknown
  deriving Repr

def LodgingChoice.complies (c : LodgingChoice) (n : NeededLodging) (r : ReturnObstacle) (p : Protection)
    (b : Booking) (s : Schedule) (t : Trip) (night : Nat) : Guard := .all [
  n.costBearingOwedFor r p b s t night,
  .check "Angebotene Unterkunft ist für den bezeichneten Beförderungsausfall konkret zugeordnet"
    (c.contract == b.contractId && c.returnService == r.scheduledReturn && !c.actualLodging.isEmpty),
  .any [
    fact lodgingSource "Unterkunft ist der vertraglich vereinbarten gleichwertig" c.comparableToContractualLodging,
    .all [.deny (fact lodgingSource "Eine gleichwertige Unterkunft war mit zumutbarem Aufwand möglich"
        c.comparableLodgingReasonablyAvailable),
      fact lodgingSource "Ersatzunterkunft ist bei Fehlen einer gleichwertigen Möglichkeit angemessen"
        c.adequateFallbackIfNoComparableLodging]]]

structure LodgingBill where
  contract : String
  returnService : String
  night : Nat
  actualCents : Datum Nat
  reasonableCents : Datum Nat
  costEstablishedForThisNight : Evidence := .unknown
  deriving Repr

def LodgingBill.recoverable (x : LodgingBill) (n : NeededLodging) (r : ReturnObstacle) (p : Protection)
    (b : Booking) (s : Schedule) (t : Trip) : Guard := .all [
  n.costBearingOwedFor r p b s t x.night,
  .check "Abrechnung ist dem konkreten Beherbergungsfall zugeordnet"
    (x.contract == b.contractId && x.returnService == r.scheduledReturn),
  fact lodgingSource "Kosten genau dieser notwendigen Nacht sind tatsächlich entstanden"
    x.costEstablishedForThisNight,
  x.actualCents.checked "Tatsächlich entstandene Kosten in Cent" [lodgingSource] fun actual =>
    x.reasonableCents.checked "Nach dem Vertrag erforderlicher Kostenanteil in Cent" [lodgingSource] fun needed =>
      .check "Es besteht ein tatsächlich angefallener angemessener positiver Kostenbetrag" (0 < min actual needed)]

def LodgingBill.maximumCents (x : LodgingBill) (n : NeededLodging) (r : ReturnObstacle) (p : Protection)
    (b : Booking) (s : Schedule) (t : Trip) : Option Nat := do
  if !(x.recoverable n r p b s t).established then none else
    let actual ← x.actualCents.value?
    let amount ← x.reasonableCents.value?
    return min actual amount

end GermanLegalLean.BGB.PackageTravelLodging
