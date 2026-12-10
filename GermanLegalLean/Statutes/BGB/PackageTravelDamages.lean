import GermanLegalLean.Statutes.BGB.PackageTravelDefectNotification
import GermanLegalLean.Statutes.BGB.PackageTravelRescission

namespace GermanLegalLean.BGB.PackageTravelDamages

open PackageTravelContracts (Trip fact gap)
open PackageTravelChangeEvidence (Booking)
open PackageTravelCure (DefectCase)
open PackageTravelDefectNotification (DefectRef AffectedPart Exclusion currentTravelLawApplies)
open PackageTravelRescission (ExtraordinaryCircumstances)
open Obligations (Datum)
open PerformanceBreach (Occurrence)

abbrev damagesSource := "bgb.651n.1.1.damages-in-addition-to-reduction-or-termination"
abbrev travellerSource := "bgb.651n.1.1.1.defect-attributable-to-traveller-fault"
abbrev thirdPartySource := "bgb.651n.1.1.2.independent-third-party-fault-without-foreseeability-or-avoidability"
abbrev circumstancesSource := "bgb.651n.1.1.3.defect-caused-by-unavoidable-extraordinary-circumstances"
abbrev vacationSource := "bgb.651n.2.1.compensation-for-wasted-vacation-time"
abbrev paymentSource := "bgb.651n.3.1.prompt-performance-of-damages-obligation"

structure ThirdPartyFault where
  defect : DefectRef
  actor : String
  incident : Occurrence
  actorIsSupplier : Evidence := .unknown
  actorOtherwiseParticipatesInThePackageServices : Evidence := .unknown
  culpableCausationOfTheDefectInTheStatutorySense : Evidence := .unknown
  foreseeableToThisOrganiser : Evidence := .unknown
  avoidableByThisOrganiser : Evidence := .unknown
  deriving Repr

def ThirdPartyFault.excludes (f : ThirdPartyFault) (d : DefectCase) (b : Booking) (t : Trip)
    (causalLimit : Tick := t.asOf) : Guard := .all [
  f.defect.bound d b thirdPartySource,
  .check "Akte benennt einen konkreten Dritten und ein beobachtetes Ereignis"
    (!f.actor.isEmpty && f.actor != b.organiser && f.actor != t.traveller && !f.incident.name.isEmpty),
  f.incident.observed t.asOf "Ereignis des konkret bezeichneten Dritten" [thirdPartySource],
  .check "Das Drittereignis liegt spätestens bei Eintritt des geprüften Schadensausschnitts"
    (f.incident.atTime ≤ causalLimit),
  .deny (fact thirdPartySource "Der Dritte ist Leistungserbringer für diesen Pauschalreisevertrag" f.actorIsSupplier),
  .deny (fact thirdPartySource "Der Dritte wirkt sonst an Leistungen aus diesem Pauschalreisevertrag mit"
    f.actorOtherwiseParticipatesInThePackageServices),
  fact thirdPartySource "Der Dritte hat den konkreten Mangel im Sinne des Tatbestands schuldhaft verursacht"
    f.culpableCausationOfTheDefectInTheStatutorySense,
  .any [
    .deny (fact thirdPartySource "Der verursachte Mangel war für den Reiseveranstalter vorhersehbar" f.foreseeableToThisOrganiser),
    .deny (fact thirdPartySource "Der verursachte Mangel war durch den Reiseveranstalter vermeidbar" f.avoidableByThisOrganiser)]]

structure ExtraordinaryCause where
  defect : DefectRef
  circumstance : ExtraordinaryCircumstances
  causedThisSpecificDefectInTheStatutorySense : Evidence := .unknown
  deriving Repr

def ExtraordinaryCause.excludes (x : ExtraordinaryCause) (d : DefectCase) (b : Booking) (t : Trip)
    (causalLimit : Tick := t.asOf) : Guard := .all [
  x.defect.bound d b circumstancesSource,x.circumstance.qualify b t b.organiser,
  .check "Die außergewöhnliche Ursache liegt spätestens beim Eintritt des geprüften Schadensausschnitts"
    (x.circumstance.circumstance.atTime ≤ causalLimit),
  fact circumstancesSource "Die unvermeidbaren außergewöhnlichen Umstände haben den konkreten Reisemangel verursacht"
    x.causedThisSpecificDefectInTheStatutorySense]

structure Grounds where
  defect : DefectRef
  travellerFaultInTheStatutorySense : Evidence := .unknown
  thirdParties : List ThirdPartyFault := []
  thirdPartyFileExhaustive : Evidence := .unknown
  extraordinaryEvents : List ExtraordinaryCause := []
  extraordinaryFileExhaustive : Evidence := .unknown
  deriving Repr

def Grounds.traveller (g : Grounds) (d : DefectCase) (b : Booking) (t : Trip) : Guard := .all [
  currentTravelLawApplies b t travellerSource,g.defect.bound d b travellerSource,
  fact travellerSource "Der konkret betrachtete Reisemangel ist im gesetzlichen Sinne vom Reisenden verschuldet"
    g.travellerFaultInTheStatutorySense]

def Grounds.relevantEvents (g : Grounds) (d : DefectCase) (b : Booking) : List Occurrence :=
  let key := DefectRef.ofCase b d
  (g.thirdParties.filter (·.defect == key)).map (·.incident) ++
    (g.extraordinaryEvents.filter (·.defect == key)).map (·.circumstance.circumstance)

def Grounds.thirdParty (g : Grounds) (d : DefectCase) (b : Booking) (t : Trip)
    (causalLimit : Tick := t.asOf) : Guard :=
  let known := g.thirdParties.filter (·.defect == DefectRef.ofCase b d)
  .all [currentTravelLawApplies b t thirdPartySource,g.defect.bound d b thirdPartySource,
    LinkedOnlineTravel.evidenceTimeline (g.relevantEvents d b) thirdPartySource,
    .any (known.map (·.excludes d b t causalLimit) ++ [
      fact thirdPartySource "Ein weiterer tatbestandlicher Drittausschluss ist für genau diesen Mangel belegt"
        (absentEvidence g.thirdPartyFileExhaustive)])]

def Grounds.extraordinary (g : Grounds) (d : DefectCase) (b : Booking) (t : Trip)
    (causalLimit : Tick := t.asOf) : Guard :=
  let known := g.extraordinaryEvents.filter (·.defect == DefectRef.ofCase b d)
  .all [currentTravelLawApplies b t circumstancesSource,g.defect.bound d b circumstancesSource,
    LinkedOnlineTravel.evidenceTimeline (g.relevantEvents d b) circumstancesSource,
    .any (known.map (·.excludes d b t causalLimit) ++ [
      fact circumstancesSource "Weitere tatbestandliche außergewöhnliche Ursachen sind für diesen Mangel belegt"
        (absentEvidence g.extraordinaryFileExhaustive)])]

def Grounds.excludes (g : Grounds) (d : DefectCase) (b : Booking) (t : Trip)
    (causalLimit : Tick := t.asOf) : Guard :=
  .any [g.traveller d b t,g.thirdParty d b t causalLimit,g.extraordinary d b t causalLimit]

structure AnticipatoryEffect where
  part : AffectedPart
  definitiveEvent : Occurrence
  legalBasis : String
  legallyRelevantDefectAlreadyEstablishedForThisTypeOfLoss : Evidence := .unknown
  deriving Repr

def AnticipatoryEffect.appliesBy (e : AnticipatoryEffect) (p : AffectedPart) (b : Booking) (t : Trip)
    (causalLimit : Tick) (source : String) : Guard := .all [
  if e.part == p then .top else gap source "Rechtliche Vorwirkung ist diesem konkreten Reisemangel und Schadensausschnitt zugeordnet",
  .check "Eine konkrete vorzeitige Entwicklung und ihre rechtliche Grundlage sind bezeichnet"
    (!e.definitiveEvent.name.isEmpty && !e.legalBasis.isEmpty),
  e.definitiveEvent.observed causalLimit "Als endgültig belegte Entwicklung bis zum Eintritt des geprüften Schadensausschnitts" [source],
  b.withConclusion t source fun closing => .all [
    LinkedOnlineTravel.evidenceTimeline [closing,e.definitiveEvent] source,
    .check "Der als rechtswirksame Vorwirkung geprüfte Vorgang liegt bei oder nach Abschluss des Reisevertrags"
      (closing.atTime ≤ e.definitiveEvent.atTime)],
  .check "Maßgeblicher Zeitpunkt liegt bis zur Bewertung der Reise" (causalLimit ≤ t.asOf),
  fact source ("Rechtlich zugeordnete vorzeitige Wirkung des Reisemangels nach " ++ e.legalBasis)
    e.legallyRelevantDefectAlreadyEstablishedForThisTypeOfLoss]

structure Case where
  booking : Booking
  trip : Trip
  defect : DefectCase
  grounds : Grounds
  failureToNotify : Datum Exclusion := .unknown
  anticipatedDefect : Datum (Option AnticipatoryEffect) := .unknown
  deriving Repr

def Case.noticeExclusion (c : Case) (p : AffectedPart) : Guard :=
  c.failureToNotify.checked "Rechtsrelevanter Anzeigen- und Abhilfebefund für diesen Schadensausschnitt"
    [PackageTravelDefectNotification.damagesSource] fun x => x.excludesDamages p c.defect c.booking c.trip

def Case.defectCausalBy (c : Case) (p : AffectedPart) (causalLimit : Tick) (source : String) : Guard := .all [
  currentTravelLawApplies c.booking c.trip source,
  p.bound c.defect c.booking c.trip source,
  .check "Der für diesen Schadensausschnitt maßgebliche Zeitpunkt liegt bei oder nach seinem Beginn und bis zur Bewertung"
    (p.firstAffectedAt ≤ causalLimit && causalLimit ≤ c.trip.asOf),
  c.booking.withConclusion c.trip source fun closing =>
    .check "Der Schadensausschnitt liegt beim oder nach Abschluss des maßgeblichen Reisevertrags"
      (closing.atTime ≤ causalLimit),
  .any [c.defect.established c.booking {c.trip with asOf := causalLimit},
    c.anticipatedDefect.checked "Eine vorzeitige rechtlich erhebliche Vereitelung ist für denselben Schadensausschnitt bewertet" [source] fun
      | none => .bottom
      | some e => e.appliesBy p c.booking c.trip causalLimit source]]

def Case.conditions (c : Case) (p : AffectedPart) (causalLimit : Tick) (source : String) : Guard := .all [
  c.defectCausalBy p causalLimit source,
  .deny (c.grounds.excludes c.defect c.booking c.trip causalLimit),.deny (c.noticeExclusion p)]

structure Loss where
  part : AffectedPart
  injury : Occurrence
  actualLossOfThisTraveller : Evidence := .unknown
  damageLegallyCausedByThisDefect : Evidence := .unknown
  legallyCompensableComponent : Evidence := .unknown
  determinedAmount : Datum Nat := .unknown
  amountDeterminedForExactlyThisLossUnderApplicableRules : Evidence := .unknown
  deriving Repr

def Loss.withoutPrejudice (l : Loss) (c : Case) : Guard :=
  .all [currentTravelLawApplies c.booking c.trip damagesSource,c.defect.established c.booking c.trip,
    l.part.bound c.defect c.booking c.trip damagesSource,
    .fact "Eine Minderung oder Kündigung schließt den gesetzlichen Schadensersatzanspruch nicht bereits als solche aus"
      .yes [damagesSource]]

def Loss.owed (l : Loss) (c : Case) : Guard := .all [
  c.conditions l.part l.injury.atTime damagesSource,
  .check "Eigenständig beobachteter Schaden der Reisenden ist bezeichnet" !l.injury.name.isEmpty,
  l.injury.observed c.trip.asOf "Tatsächlicher Eintritt dieses Schadens" [damagesSource],
  fact damagesSource "Der konkrete Reisende hat diesen Verlust tatsächlich erlitten" l.actualLossOfThisTraveller,
  fact damagesSource "Der Reisemangel ist für diesen konkreten Verlust rechtlich ursächlich"
    l.damageLegallyCausedByThisDefect,
  fact damagesSource "Der betrachtete Schadensposten ist nach den zugeordneten Bewertungsregeln ersatzfähig"
    l.legallyCompensableComponent]

def Loss.amount (l : Loss) (c : Case) : Guard × Option Nat :=
  let g := Guard.all [l.owed c,
    fact damagesSource "Der Betrag ist nach den einschlägigen Regeln für genau diesen Verlust bestimmt"
      l.amountDeterminedForExactlyThisLossUnderApplicableRules,
    l.determinedAmount.checked "Für diesen Schadensausschnitt festgestellter Betrag in Eurocent" [damagesSource] (fun _ => .top)]
  (g,if g.established then l.determinedAmount.value? else none)

structure VacationTime where
  part : AffectedPart
  packageFrustrated : Evidence := .unknown
  packageSignificantlyImpaired : Evidence := .unknown
  exactDefectCausedTheFrustrationOrImpairment : Evidence := .unknown
  vacationTimeWastedDueToTheFrustrationOrImpairment : Evidence := .unknown
  assessedEquitableAmount : Datum Nat := .unknown
  amountIsAppropriateForExactlyThisVacationTime : Evidence := .unknown
  claimId : String
  deriving Repr

def VacationTime.owed (v : VacationTime) (c : Case) : Guard := .all [
  c.conditions v.part v.part.firstAffectedAt vacationSource,
  .check "Der Anspruch auf Entschädigung für nutzlose Urlaubszeit hat eine eigenständige Kennung" !v.claimId.isEmpty,
  .assumed "Das hier ausgewertete Profil behandelt die Urlaubszeitentschädigung als besonderen Anspruchsteil mit den geprüften Ausschlüssen"
    true [vacationSource],
  .any [
    fact vacationSource "Die Pauschalreise ist vereitelt" v.packageFrustrated,
    fact vacationSource "Die Pauschalreise ist rechtlich erheblich beeinträchtigt" v.packageSignificantlyImpaired],
  fact vacationSource "Genau der untersuchte Reisemangel hat diese Vereitelung oder erhebliche Beeinträchtigung verursacht"
    v.exactDefectCausedTheFrustrationOrImpairment,
  fact vacationSource "Die Reisenden haben im konkret bezeichneten Teil infolgedessen Urlaubszeit nutzlos aufgewendet"
    v.vacationTimeWastedDueToTheFrustrationOrImpairment]

def VacationTime.amount (v : VacationTime) (c : Case) : Guard × Option Nat :=
  let g := Guard.all [v.owed c,
    fact vacationSource "Der bezifferte Betrag ist für diesen nutzlosen Urlaubsteil als angemessen beurteilt"
      v.amountIsAppropriateForExactlyThisVacationTime,
    v.assessedEquitableAmount.checked "Angemessene Entschädigung für den bestimmten Urlaubsteil in Eurocent"
      [vacationSource] (fun _ => .top)]
  (g,if g.established then v.assessedEquitableAmount.value? else none)

inductive Claim where
  | loss (item : Loss)
  | vacation (item : VacationTime)
  deriving Repr

inductive ClaimKind where
  | ordinaryLoss | vacationTime
  deriving BEq, Repr

def Claim.kind : Claim → ClaimKind
  | .loss _ => .ordinaryLoss
  | .vacation _ => .vacationTime

def Claim.id : Claim → String
  | .loss l => l.injury.name
  | .vacation v => v.claimId

def Claim.part : Claim → AffectedPart
  | .loss l => l.part
  | .vacation v => v.part

def Claim.owed (c : Case) : Claim → Guard
  | .loss l => l.owed c
  | .vacation v => v.owed c

def Claim.promptlyOwed (c : Case) (a : Claim) : Guard := .all [
  a.owed c,.fact "Bestehenden Schadensersatz muss der Reiseveranstalter unverzüglich leisten" .yes [paymentSource]]

structure PaymentProof where
  part : AffectedPart
  beginningOfPromptDuty : Occurrence
  beginningIsLegallyRelevant : Evidence := .unknown
  legallyAssessedEndOfPromptPeriod : Datum Tick := .unknown
  assessmentOfEndAppliesToThisPayment : Evidence := .unknown
  receipt : Datum (Option Occurrence) := .unknown
  provesPaymentOfThisClaimForTheExactPart : Evidence := .unknown
  claimKind : ClaimKind
  claimId : String
  deriving Repr

def PaymentProof.timely (p : PaymentProof) (a : Claim) (c : Case) : Guard := .all [
  a.promptlyOwed c,
  if p.part == a.part && p.claimKind == a.kind && p.claimId == a.id && !p.claimId.isEmpty then .top
  else gap paymentSource "Zahlungsakte ist der konkreten Anspruchsart, Kennung und genau diesem Schadensersatzteil zugeordnet",
  .check "Der Beginn der unverzüglichen Leistungspflicht ist gekennzeichnet" !p.beginningOfPromptDuty.name.isEmpty,
  p.beginningOfPromptDuty.observed c.trip.asOf "Eröffnung der konkreten Pflicht zur unverzüglichen Leistung" [paymentSource],
  fact paymentSource "Beginn der unverzüglichen Zahlungspflicht ist im konkreten Fall rechtlich festgestellt"
    p.beginningIsLegallyRelevant,
  fact paymentSource "Die ausgewiesene Zeitgrenze setzt den Maßstab unverzüglich für genau diese Leistung um"
    p.assessmentOfEndAppliesToThisPayment,
  p.legallyAssessedEndOfPromptPeriod.checked "Rechtlich geprüfter letzter Zeitpunkt der unverzüglichen Zahlung"
    [paymentSource] fun last =>
      if last < p.beginningOfPromptDuty.atTime then
        fact paymentSource "Die ausgewiesene Zeitgrenze liegt vor dem belegten Beginn der Zahlungspflicht" .disputed
      else
        p.receipt.checked "Vollständig zugeordneter Zahlungsbeleg" [paymentSource] fun entry =>
          match entry with
          | none =>
            if last < c.trip.asOf then
              fact paymentSource "Nach Ende des geprüften Zeitfensters ist die Zahlung vollständig als ausgeblieben belegt" .no
            else gap paymentSource "Ob die bis zum Ende der Frist noch mögliche Leistung erfolgt, ist offen"
          | some payment =>
            .all [
              .check "Tatsächliche Leistung ist mit eigener Kennung ausgewiesen" !payment.name.isEmpty,
              payment.observed c.trip.asOf "Tatsächlicher Empfang der zugeordneten Schadensersatzleistung" [paymentSource],
              fact paymentSource "Zahlung erfüllt den bezeichneten Schadensausschnitt" p.provesPaymentOfThisClaimForTheExactPart,
              LinkedOnlineTravel.evidenceTimeline [p.beginningOfPromptDuty,payment] paymentSource,
              .check "Zugeordnete Zahlung wurde bis zur rechtlich maßgeblichen Zeit bewirkt" (payment.atTime ≤ last)]]

end GermanLegalLean.BGB.PackageTravelDamages
