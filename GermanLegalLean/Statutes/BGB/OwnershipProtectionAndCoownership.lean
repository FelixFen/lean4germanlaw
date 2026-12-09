import GermanLegalLean.Statutes.BGB.LandOwnershipAndImmissions
import GermanLegalLean.Statutes.BGB.Possession

namespace GermanLegalLean.BGB.OwnershipProtectionAndCoownership

open PerformanceBreach (Occurrence Record)

abbrev removalSource := "bgb.1004.1.1.removal"
abbrev preventionSource := "bgb.1004.1.2.injunction"
abbrev toleranceSource := "bgb.1004.2.1.duty-to-tolerate"
abbrev pursuitSource := "bgb.1005.1.owner-pursuit"
abbrev currentPresumptionSource := "bgb.1006.1.1.current-presumption"
abbrev lostPriorExceptionSource := "bgb.1006.1.2.involuntary-loss-exception"
abbrev fungiblePresumptionSource := "bgb.1006.1.2.money-or-bearer-paper"
abbrev formerPresumptionSource := "bgb.1006.2.1.former-presumption"
abbrev indirectSource := "bgb.1006.3.1.indirect-possession"
abbrev badFaithSource := "bgb.1007.1.1.defendant-bad-faith"
abbrev lostRecoverySource := "bgb.1007.2.1.prior-possessor-loss"
abbrev defendantOwnershipSource := "bgb.1007.2.1.defendant-ownership-exception"
abbrev earlierDefendantLossSource := "bgb.1007.2.1.defendant-earlier-loss"
abbrev fungibleRecoverySource := "bgb.1007.2.2.money-or-bearer-exception"
abbrev priorBadFaithSource := "bgb.1007.3.1.prior-possessor-bad-faith"
abbrev abandonmentSource := "bgb.1007.3.1.possession-abandonment"
abbrev analogousDefensesSource := "bgb.1007.3.2.corresponding-986-1003"
abbrev followOnEffectsOpenSource := "bgb.1007.3.2.corresponding-follow-on-effects-open"
abbrev fractionalSource := "bgb.1008.1.fractional-coownership"
abbrev coownerBurdenSource := "bgb.1009.1.1.burden-in-coowner-favor"
abbrev landOverlapSource := "bgb.1009.2.1.overlap-of-land-owners"
abbrev successorTermsSource := "bgb.1010.1.1.registered-share-terms"
abbrev laterTermsEffectOpenSource := "bgb.1010.1.1.later-registration-effect-open"
abbrev successorDebtsSource := "bgb.1010.2.1.registered-partition-claims"
abbrev wholeThingSource := "bgb.1011.1.claim-for-whole-thing"
abbrev jointDeliverySource := "bgb.1011.1.delivery-under-432"

private def finding (id : String) (sources : List String) (subject outcome : String)
    (guard : Guard) (event : Option Tick := none) : Branch String :=
  ⟨id, sources, subject, outcome, guard, if guard.established then event else none⟩

private def seen (event : Occurrence) (time : Tick) (label : String) (sources : List String) : Guard :=
  .all [.check (label ++ " trägt eine konkrete Ereigniskennung") !event.name.isEmpty,
    event.observed time label sources]

inductive ExactUntil where
  | unlimited | through (time : Tick) | unknown | disputed
  deriving Repr

def ExactUntil.covers (u : ExactUntil) (time : Tick) (label : String) (source : String) : Guard :=
  match u with
  | .unlimited => .fact (label ++ " unbefristet") .yes [source]
  | .through terminal => .check s!"{label} reicht bis zur Zeitmarke t={terminal}" (time ≤ terminal)
  | .unknown => .fact (label ++ " zeitlich bestimmt") .unknown [source]
  | .disputed => .fact (label ++ " zeitlich bestimmt") .disputed [source]

structure OwnedThing where
  thing : Possession.Thing
  owner : String
  title : Evidence := .unknown
  deriving Repr

def OwnedThing.scope (p : OwnedThing) (source : String) : Guard := .all [p.thing.identified,
  .check "Eigentümer ist bezeichnet" !p.owner.isEmpty,
  .fact "Die bezeichnete Person ist im maßgeblichen Zeitpunkt Eigentümerin der Sache"
    p.title [source]]

inductive InterferenceMode where
  | otherInterference | deprivation | withholding | unrelated | unknown | disputed
  deriving Repr

def InterferenceMode.otherThanLoss : InterferenceMode → Evidence
  | .otherInterference => .yes
  | .deprivation | .withholding | .unrelated => .no
  | .unknown => .unknown | .disputed => .disputed

inductive Relief where
  | remove | prevent
  deriving BEq, Repr

def Relief.source : Relief → String
  | .remove => removalSource | .prevent => preventionSource

def Relief.label : Relief → String
  | .remove => "Beseitigung" | .prevent => "Unterlassung"

inductive ToleratedRelief where
  | both | only (relief : Relief)
  deriving Repr

def ToleratedRelief.covers : ToleratedRelief → Relief → Bool
  | .both, _ => true | .only actual, examined => actual == examined

inductive ToleranceBasis where
  | evaluated (citation : String) (appliesInThisScope : Evidence)
  | immission (facts : LandOwnershipAndImmissions.Immission) (benefitingPersonLinkedToSource : Evidence)
  deriving Repr

structure Tolerance where
  matter : String
  thing : String
  owner : String
  benefitingPerson : String
  part : String
  flowsTo : ToleratedRelief
  validFrom : Tick
  validThrough : ExactUntil
  basis : ToleranceBasis
  deriving Repr

inductive FutureRisk where
  | further (recognizedRisk : Evidence)
  | initial (separatelyAssessedExtension : Evidence)
  | unknown | disputed
  deriving Repr

def FutureRisk.guard : FutureRisk → Guard
  | .further e => .fact "Weitere Beeinträchtigungen sind nach konkreter rechtlicher Prüfung zu besorgen" e [preventionSource]
  | .initial e => .fact "Vorbeugender Schutz bei Erstbegehungsgefahr ist nach gesonderter rechtlicher Prüfung für diesen Fall eröffnet"
      e [preventionSource]
  | .unknown => .fact "Wiederholungsgefahr im betroffenen Umfang" .unknown [preventionSource]
  | .disputed => .fact "Wiederholungsgefahr im betroffenen Umfang" .disputed [preventionSource]

structure Interference where
  id : String
  property : OwnedThing
  respondent : String
  part : String
  asOf : Tick
  kind : InterferenceMode := .unknown
  attributableAsInterferer : Evidence := .unknown
  currentlyPersists : Evidence := .unknown
  futureRisk : FutureRisk := .unknown
  tolerances : List Tolerance := []
  tolerancesComplete : Evidence := .unknown
  deriving Repr

def Interference.base (f : Interference) (relief : Relief) : Guard := .all [f.property.scope relief.source,
  .check "Einwirkung, betroffener Umfang und anderer Anspruchsgegner sind identifiziert"
    (!f.id.isEmpty && !f.part.isEmpty && !f.respondent.isEmpty && f.respondent != f.property.owner),
  .fact "Eigentum ist anders als durch Entziehung oder Vorenthaltung des Besitzes betroffen"
    f.kind.otherThanLoss [relief.source],
  .fact "Der bezeichnete Gegner ist für die konkrete Einwirkung als Störer verantwortlich"
    f.attributableAsInterferer [relief.source],
  match relief with
  | .remove => .fact "Zu beseitigende Beeinträchtigung dieser Sache besteht im Bewertungszeitpunkt fort"
      f.currentlyPersists [relief.source]
  | .prevent => f.futureRisk.guard]

def Tolerance.applies (t : Tolerance) (f : Interference) (relief : Relief) : Guard := .all [
  .check "Duldung betrifft dieselbe Sache, Einwirkung, Person, Reichweite und Anspruchsart"
    (t.matter == f.id && t.thing == f.property.thing.id && t.owner == f.property.owner &&
      t.benefitingPerson == f.respondent && t.part == f.part && t.flowsTo.covers relief),
  .check "Duldungszeitraum hat begonnen" (t.validFrom ≤ f.asOf),
  t.validThrough.covers f.asOf "Duldung" toleranceSource,
  match t.basis with
  | .evaluated citation applies => .all [.check "Externe Duldungsgrundlage ist bezeichnet" !citation.isEmpty,
      .fact s!"Duldungspflicht aus {citation} ist für diesen Umfang gesondert festgestellt" applies [toleranceSource]]
  | .immission i linked => .all [
      .check "Immissionsprüfung betrifft dieselbe Störung, dasselbe Grundstück, dieselbe Eigentümerin und Zeit"
        (i.id == f.id && i.context.affected.id == f.property.thing.id && i.context.affected.owner == f.property.owner &&
          i.context.asOf == f.asOf),
      f.property.thing.isKind .land toleranceSource,
      .fact "Der konkrete Gegner und die für die Duldung maßgebliche Nutzung sind rechtlich einander zugeordnet"
        linked [toleranceSource],
      .any [i.slightTolerance, i.substantialTolerance]]]

def Interference.tolerance (f : Interference) (relief : Relief) : Guard :=
  let other := Guard.fact "Weitere einschlägige Duldungspflichten für genau diesen Anspruchsumfang"
    (absentEvidence f.tolerancesComplete) [toleranceSource]
  .any (other :: f.tolerances.map (·.applies f relief))

def potentialDefenseRule (f : Interference) (relief : Relief) : Branch String :=
  finding (if relief == .remove then "property-removal-candidate" else "property-injunction-candidate")
    [relief.source] f.property.thing.id
    s!"Der Grundtatbestand für {relief.label} ist im Umfang {f.part} belegt."
    (f.base relief)

def toleranceRule (f : Interference) (relief : Relief) : Branch String :=
  finding (if relief == .remove then "property-removal-barred-by-tolerance" else "property-injunction-barred-by-tolerance")
    [toleranceSource, relief.source] f.property.thing.id
    s!"Die Duldungspflicht schließt {relief.label} im Umfang {f.part} aus."
    (.all [f.base relief, f.tolerance relief])

def interferenceClaimRule (f : Interference) (relief : Relief) : Branch String :=
  finding (if relief == .remove then "property-removal-claim" else "property-injunction-claim")
    [relief.source, toleranceSource] f.property.thing.id
    s!"{f.property.owner} kann gegenüber {f.respondent} {relief.label} im Umfang {f.part} verlangen."
    (.all [f.base relief, .deny (f.tolerance relief)])

structure TakingOnLand where
  observation : Occurrence
  thing : String
  parcel : String
  possessor : String
  legallyEffectiveTaking : Evidence := .unknown
  deriving Repr

structure Pursuit where
  owned : OwnedThing
  parcel : String
  siteHolder : String
  asOf : Tick
  arrival : Occurrence
  belongsToThisLocation : Evidence := .unknown
  otherPossessesLand : Evidence := .unknown
  differentMovableThing : Evidence := .unknown
  taking : Record TakingOnLand := {}
  riskOfDamage : Evidence := .unknown
  securityAlreadyGiven : Evidence := .unknown
  delayDanger : Evidence := .unknown
  deriving Repr

def Pursuit.scope (f : Pursuit) : Guard := .all [f.owned.scope pursuitSource,
  .check "Betroffenes Grundstück und anderer Grundstücksbesitzer sind bestimmt"
    (!f.parcel.isEmpty && f.parcel != f.owned.thing.id && !f.siteHolder.isEmpty && f.siteHolder != f.owned.owner),
  .fact "Grundstück wird im maßgeblichen Zeitpunkt vom bezeichneten anderen Besitzer beherrscht"
    f.otherPossessesLand [pursuitSource],
  .fact "Die zu verfolgende Sache kann als selbständige Sache auf diesem Grundstück gesucht und entfernt werden"
    f.differentMovableThing [pursuitSource],
  seen f.arrival f.asOf "Sache gelangte auf das Grundstück" [pursuitSource],
  .fact "Sache befindet sich im maßgeblichen Zeitpunkt auf genau diesem Grundstück"
    f.belongsToThisLocation [pursuitSource]]

def Pursuit.taken (f : Pursuit) : Guard :=
  f.taking.guard "Sache wurde inzwischen selbst in Besitz genommen" [pursuitSource] fun t => .all [
    seen t.observation f.asOf "Besitzergreifung an der verfolgten Sache" [pursuitSource],
    .check "Besitzergreifung betrifft dieselbe Sache am bezeichneten Grundstück nach ihrem Eintreffen"
      (t.thing == f.owned.thing.id && t.parcel == f.parcel && !t.possessor.isEmpty &&
        f.arrival.atTime ≤ t.observation.atTime),
    .fact "Die Sache ist im Sinne des § 867 Satz 1 inzwischen in Besitz genommen worden"
      t.legallyEffectiveTaking [pursuitSource]]

def ownerPursuitRule (f : Pursuit) : Branch String :=
  finding "property-owner-pursuit" [pursuitSource] f.owned.thing.id
    s!"{f.owned.owner} kann vom Grundstücksbesitzer {f.siteHolder} die Gestattung zur Aufsuchung und Wegschaffung verlangen."
    (.all [f.scope, .deny f.taken])

def Pursuit.securityIssue (f : Pursuit) : Guard := .all [(ownerPursuitRule f).guard,
  .fact "Durch die konkrete Aufsuchung oder Wegschaffung ist ein Schaden zu besorgen"
    f.riskOfDamage [pursuitSource],
  .deny (.fact "Dem Grundstücksbesitzer ist bereits Sicherheit geleistet"
    f.securityAlreadyGiven [pursuitSource])]

def pursuitSecurityRule (f : Pursuit) (danger : Bool) : Branch String :=
  let adverse := Guard.fact "Mit dem Aufschub ist eine Gefahr verbunden" f.delayDanger [pursuitSource]
  finding (if danger then "property-pursuit-delay-danger" else "property-pursuit-security-defense")
    [pursuitSource] f.owned.thing.id
    (if danger then "Der Grundstücksbesitzer darf wegen der mit dem Aufschub verbundenen Gefahr die Gestattung nicht bis zur Sicherheitsleistung verweigern."
      else "Der Grundstücksbesitzer darf die Gestattung vorübergehend bis zur Sicherheitsleistung verweigern.")
    (.all [f.securityIssue, if danger then adverse else .deny adverse])

structure PursuitDamage where
  happened : Occurrence
  thing : String
  parcel : String
  personBearingLoss : String
  parcelHeldByClaimantAtOperation : Evidence := .unknown
  causedByAuthorizedPursuit : Evidence := .unknown
  actualLoss : Evidence := .unknown
  deriving Repr

def pursuitDamagesRule (f : Pursuit) (d : PursuitDamage) : Branch String :=
  finding "property-pursuit-damages" [pursuitSource] f.parcel
    s!"{f.siteHolder} kann Ersatz des festgestellten Schadens aus Aufsuchung oder Wegschaffung verlangen."
    (.all [seen d.happened f.asOf "Schaden aus dem Verfolgungsvorgang" [pursuitSource],
      .check "Schaden ist derselben Sache, demselben Grundstück und Grundstücksbesitzer zeitlich und sachlich zugeordnet"
        (d.thing == f.owned.thing.id && d.parcel == f.parcel && d.personBearingLoss == f.siteHolder &&
          f.arrival.atTime ≤ d.happened.atTime),
      .fact "Die ersatzberechtigte Person war bei der bezeichneten Handlung Grundstücksbesitzer"
        d.parcelHeldByClaimantAtOperation [pursuitSource],
      .fact "Schaden beruht auf der rechtlich zugeordneten Aufsuchung oder Wegschaffung"
        d.causedByAuthorizedPursuit [pursuitSource],
      .fact "Konkreter ersatzfähiger Schaden ist festgestellt" d.actualLoss [pursuitSource]]) (some d.happened.atTime)

inductive ChattelCategory where
  | ordinary | money | bearerPaper | unknown | disputed
  deriving Repr

def ChattelCategory.protected : ChattelCategory → Evidence
  | .money | .bearerPaper => .yes | .ordinary => .no | .unknown => .unknown | .disputed => .disputed

inductive HolderMode where
  | direct (person : String)
  | mediated (immediate indirect : String) (legallyMediated : Evidence)
  | unknown | disputed
  deriving Repr

def HolderMode.matchesHolder (f : HolderMode) (person : String) (presumed : Bool) (source : String) : Guard :=
  match f with
  | .direct n => .check "Bezeichnete Person ist alleiniger unmittelbarer Besitzer im geprüften Besitzverband" (n == person)
  | .mediated immediate indirect legally => .all [
      .check "Unmittelbarer und mittelbarer Besitzer sind bestimmt und verschieden"
        (!immediate.isEmpty && !indirect.isEmpty && immediate != indirect),
      .check "Die bezeichnete Person ist der im Besitzverband für diese Frage maßgebliche Besitzer"
        (if presumed then person == indirect else person == immediate || person == indirect),
      .fact "Der konkrete Besitz besteht in einem rechtlich qualifizierten Besitzmittlungsverhältnis" legally [source]]
  | .unknown => .fact "Besitzer und etwaiges Besitzmittlungsverhältnis" .unknown [source]
  | .disputed => .fact "Besitzer und etwaiges Besitzmittlungsverhältnis" .disputed [source]

inductive PossessionEndMode where
  | stolen | lost | otherInvoluntary | abandoned | endedOtherwise | unknown | disputed
  deriving Repr

def PossessionEndMode.lostInvoluntarily : PossessionEndMode → Evidence
  | .stolen | .lost | .otherInvoluntary => .yes
  | .abandoned | .endedOtherwise => .no | .unknown => .unknown | .disputed => .disputed

def PossessionEndMode.givenUp : PossessionEndMode → Evidence
  | .abandoned => .yes
  | .stolen | .lost | .otherInvoluntary | .endedOtherwise => .no
  | .unknown => .unknown | .disputed => .disputed

structure PossessionEnd where
  occurrence : Occurrence
  phase : String
  thing : String
  attributedTo : String
  mode : PossessionEndMode
  interruptionAttributedInLaw : Evidence := .unknown
  deriving Repr

structure PossessionPhase where
  id : String
  thing : String
  holder : HolderMode
  start : Occurrence
  possessionQualified : Evidence := .unknown
  endRecord : Record PossessionEnd := {}
  deriving Repr

def PossessionPhase.base (f : PossessionPhase) (thing person : String) (asOf : Tick) (presumed : Bool)
    (source : String) : Guard := .all [
  .check "Person, Sache und Besitzphase sind konkret zugeordnet"
    (!person.isEmpty && !thing.isEmpty && !f.id.isEmpty && f.thing == thing),
  seen f.start asOf "Beginn dieser Besitzphase" [source],
  f.holder.matchesHolder person presumed source,
  .fact "Die vorausgesetzte Besitzstellung ist für diesen Besitzabschnitt festgestellt"
    f.possessionQualified [source]]

def PossessionEnd.ofPhase (e : PossessionEnd) (f : PossessionPhase) (time : Tick) (source : String) : Guard :=
  .all [seen e.occurrence time "Ende der Besitzphase" [source],
    .check "Ende betrifft genau diesen Besitzabschnitt derselben Sache und liegt nach seinem Beginn"
      (e.phase == f.id && e.thing == f.thing && f.start.atTime < e.occurrence.atTime)]

def PossessionPhase.endedAt (f : PossessionPhase) (time : Tick) (source : String) : Guard :=
  f.endRecord.guard "Ende dieser Besitzphase" [source] (fun e => e.ofPhase f time source)

def PossessionPhase.currentAt (f : PossessionPhase) (thing person : String) (time : Tick) (presumed : Bool)
    (source : String) : Guard := .all [f.base thing person time presumed source, .deny (f.endedAt time source)]

def PossessionPhase.priorAt (f : PossessionPhase) (thing person : String) (time : Tick) (presumed : Bool)
    (source : String) : Guard := .all [f.base thing person time presumed source, f.endedAt time source]

def PossessionPhase.endForPerson (f : PossessionPhase) (person : String) (time : Tick) (source : String)
    (modeMatches : PossessionEndMode → Evidence) : Guard :=
  f.endRecord.guard "Rechtlich zugeordneter Besitzverlust" [source] fun e => .all [e.ofPhase f time source,
    .check "Besitzverlust ist der konkret geprüften Person zugeordnet" (e.attributedTo == person),
    .fact "Besitzverlust trifft die bezeichnete Person im rechtlich maßgeblichen Sinne"
      e.interruptionAttributedInLaw [source],
    .fact "Bezeichnete Art des Verlusts oder der Aufgabe liegt tatsächlich vor" (modeMatches e.mode) [source]]

structure LostOpposingPossession where
  person : String
  stage : PossessionPhase
  deriving Repr

structure CurrentPossessionPresumption where
  thing : Possession.Thing
  beneficiary : String
  opponent : String
  asOf : Tick
  category : ChattelCategory := .unknown
  current : PossessionPhase
  opponentStage : Record LostOpposingPossession := {}
  deriving Repr

def CurrentPossessionPresumption.base (f : CurrentPossessionPresumption) : Guard := .all [
  f.thing.isKind .movable currentPresumptionSource,
  .check "Vermutungsbegünstigter und die bezeichnete Gegenperson sind verschieden"
    (!f.opponent.isEmpty && f.beneficiary != f.opponent),
  f.current.currentAt f.thing.id f.beneficiary f.asOf true currentPresumptionSource]

def CurrentPossessionPresumption.opponentLost (f : CurrentPossessionPresumption) : Guard :=
  f.opponentStage.guard "Früherer Besitz und Abhandenkommen bei der Gegenperson" [lostPriorExceptionSource] fun h => .all [
    .check "Früherer Besitzer ist genau die Person, der gegenüber die Vermutung geprüft wird"
      (h.person == f.opponent),
    h.stage.priorAt f.thing.id h.person f.asOf false lostPriorExceptionSource,
    h.stage.endForPerson h.person f.asOf lostPriorExceptionSource PossessionEndMode.lostInvoluntarily]

def currentPresumptionRule (f : CurrentPossessionPresumption) : Branch String :=
  let special := Guard.fact "Sache ist Geld oder ein Inhaberpapier" f.category.protected [fungiblePresumptionSource]
  finding "property-current-ownership-presumption" [currentPresumptionSource] f.thing.id
    s!"Zugunsten von {f.beneficiary} wird gegenüber {f.opponent} Eigentum an dieser beweglichen Sache vermutet."
    (.all [f.base, .any [.deny f.opponentLost, special]]) (some f.asOf)

def lostPossessorExceptionRule (f : CurrentPossessionPresumption) (special : Bool) : Branch String :=
  let qualified := Guard.fact "Sache ist Geld oder ein Inhaberpapier" f.category.protected [fungiblePresumptionSource]
  finding (if special then "property-presumption-money-or-bearer" else "property-presumption-lost-former-possession")
    [if special then fungiblePresumptionSource else lostPriorExceptionSource] f.thing.id
    (if special then "Die Eigentumsvermutung bleibt wegen Geldes oder eines Inhaberpapiers gegenüber dem früheren Besitzer anwendbar."
      else "Gegenüber dem früheren Besitzer gilt die aktuelle Eigentumsvermutung wegen des Abhandenkommens nicht.")
    (.all [f.base, f.opponentLost, if special then qualified else .deny qualified])

structure FormerPossessionPresumption where
  thing : Possession.Thing
  beneficiary : String
  phase : PossessionPhase
  asOf : Tick
  referenceTime : Tick
  deriving Repr

def formerPresumptionRule (f : FormerPossessionPresumption) : Branch String :=
  let source := formerPresumptionSource
  finding "property-former-ownership-presumption" [source] f.thing.id
    s!"Während des bezeichneten früheren Besitzabschnitts wird Eigentum von {f.beneficiary} vermutet."
    (.all [f.thing.isKind .movable source, f.phase.priorAt f.thing.id f.beneficiary f.asOf true source,
      f.phase.endRecord.guard "Ende des früheren Besitzes" [source] (fun e => .all [e.ofPhase f.phase f.asOf source,
        .check "Der geprüfte Zeitpunkt liegt innerhalb der Dauer des früheren Besitzes"
          (f.phase.start.atTime ≤ f.referenceTime && f.referenceTime < e.occurrence.atTime)])]) (some f.referenceTime)

def indirectPresumptionRule (f : CurrentPossessionPresumption) : Branch String :=
  let specialHolder := match f.current.holder with
    | .mediated _ _ e => e | .direct _ => .no | .unknown => .unknown | .disputed => .disputed
  finding "property-indirect-ownership-presumption" [indirectSource] f.thing.id
    s!"Im bezeichneten Besitzmittlungsverhältnis wirkt die Eigentumsvermutung für {f.beneficiary} als mittelbaren Besitzer."
    (.all [(currentPresumptionRule f).guard,
      .fact "Ein mittelbarer Besitzverband ist festgestellt" specialHolder [indirectSource]]) (some f.asOf)

def formerIndirectPresumptionRule (f : FormerPossessionPresumption) : Branch String :=
  let specialHolder := match f.phase.holder with
    | .mediated _ _ e => e | .direct _ => .no | .unknown => .unknown | .disputed => .disputed
  finding "property-former-indirect-presumption" [indirectSource, formerPresumptionSource] f.thing.id
    "Die Vermutung für den früheren Besitzabschnitt ordnet die Eigentumsvermutung dem damaligen mittelbaren Besitzer zu."
    (.all [(formerPresumptionRule f).guard,
      .fact "Im früheren Besitzabschnitt bestand ein Besitzmittlungsverhältnis" specialHolder [indirectSource]])
    (some f.referenceTime)

structure PossessionFaithAtStart where
  person : String
  phase : String
  thing : String
  acquisition : Occurrence
  noPossessoryRightKnown : Evidence := .unknown
  lackOfPossessoryRightGrosslyOverlooked : Evidence := .unknown
  deriving Repr

def PossessionFaithAtStart.badFaith (x : PossessionFaithAtStart) (source : String) : Guard := .any [
  .fact "Der Erwerber kannte das fehlende Recht zum Besitz bei Besitzerwerb"
    x.noPossessoryRightKnown [source],
  .fact "Das fehlende Recht zum Besitz blieb dem Erwerber bei Besitzerwerb aus grober Fahrlässigkeit unbekannt"
    x.lackOfPossessoryRightGrosslyOverlooked [source]]

def PossessionFaithAtStart.badFaithAt (x : PossessionFaithAtStart) (f : PossessionPhase) (person : String)
    (asOf : Tick) (source : String) : Guard :=
  let sameAcquisition := x.person == person && x.phase == f.id && x.thing == f.thing &&
    x.acquisition.name == f.start.name && x.acquisition.atTime == f.start.atTime
  if sameAcquisition && !x.acquisition.name.isEmpty && x.acquisition.atTime ≤ asOf && x.acquisition.established == .yes then
    .all [.check s!"Kenntnisbeurteilung betrifft genau diesen Besitzerwerb zu t={f.start.atTime}" sameAcquisition,
      x.badFaith source]
  else
    .fact "Kenntnis oder grob fahrlässige Unkenntnis ist für den konkreten Besitzerwerb derselben Person noch zuzuordnen"
      (if sameAcquisition && x.acquisition.established == .disputed then .disputed else .unknown) [source]

structure FormerPossessorRecovery where
  thing : Possession.Thing
  claimant : String
  respondent : String
  asOf : Tick
  category : ChattelCategory := .unknown
  earlier : PossessionPhase
  current : PossessionPhase
  earlierFaith : PossessionFaithAtStart
  currentFaith : PossessionFaithAtStart
  respondentOwnsNow : Evidence := .unknown
  olderRespondentPhase : Record PossessionPhase := {}
  deriving Repr

def FormerPossessorRecovery.scope (f : FormerPossessorRecovery) (source : String) : Guard := .all [
  f.thing.isKind .movable source,
  .check "Früherer und heutiger Besitzer sind verschiedene bezeichnete Personen"
    (!f.claimant.isEmpty && !f.respondent.isEmpty && f.claimant != f.respondent && f.earlier.id != f.current.id),
  f.earlier.priorAt f.thing.id f.claimant f.asOf false source,
  f.current.currentAt f.thing.id f.respondent f.asOf false source,
  .check "Der frühere Besitz begann vor der laufenden Besitzphase"
    (f.earlier.start.atTime < f.current.start.atTime)]

def FormerPossessorRecovery.priorFaith (f : FormerPossessorRecovery) : Guard :=
  .deny (f.earlierFaith.badFaithAt f.earlier f.claimant f.asOf priorBadFaithSource)

def FormerPossessorRecovery.abandonment (f : FormerPossessorRecovery) : Guard :=
  f.earlier.endForPerson f.claimant f.asOf abandonmentSource PossessionEndMode.givenUp

def FormerPossessorRecovery.currentBadFaith (f : FormerPossessorRecovery) : Guard :=
  f.currentFaith.badFaithAt f.current f.respondent f.asOf badFaithSource

def FormerPossessorRecovery.involuntaryLoss (f : FormerPossessorRecovery) : Guard :=
  f.earlier.endForPerson f.claimant f.asOf lostRecoverySource PossessionEndMode.lostInvoluntarily

def FormerPossessorRecovery.earlierRespondentLoss (f : FormerPossessorRecovery) : Guard :=
  f.olderRespondentPhase.guard "Früherer eigener Besitzverlust des jetzigen Besitzers" [earlierDefendantLossSource] fun p => .all [
    p.base f.thing.id f.respondent f.asOf false earlierDefendantLossSource,
    .check "Der ältere Besitzabschnitt ist weder der Abschnitt des Anspruchstellers noch der heutige Abschnitt"
      (p.id != f.earlier.id && p.id != f.current.id),
    p.endRecord.guard "Dem jetzigen Besitzer früher abhanden gekommen" [earlierDefendantLossSource] (fun e => .all [
      e.ofPhase p f.asOf earlierDefendantLossSource,
      .check "Besitzverlust trifft den heutigen Besitzer und liegt vor dem Beginn der Besitzzeit des Anspruchstellers"
        (e.attributedTo == f.respondent && e.occurrence.atTime < f.earlier.start.atTime),
      .fact "Früherer Besitzverlust ist dem heutigen Besitzer rechtlich zugeordnet"
        e.interruptionAttributedInLaw [earlierDefendantLossSource],
      .fact "Art des früheren Verlusts ist ein Abhandenkommen" e.mode.lostInvoluntarily [earlierDefendantLossSource]])]

def FormerPossessorRecovery.defendantOwnership (f : FormerPossessorRecovery) : Guard :=
  .fact "Der heutige Besitzer ist Eigentümer dieser Sache, unabhängig von einer bloßen Eigentumsvermutung"
    f.respondentOwnsNow [defendantOwnershipSource]

def FormerPossessorRecovery.excludedCategory (f : FormerPossessorRecovery) : Guard :=
  .fact "Die Sache ist Geld oder ein Inhaberpapier" f.category.protected [fungibleRecoverySource]

def possessionRecoveryRule (f : FormerPossessorRecovery) (lossRoute : Bool) : Branch String :=
  let source := if lossRoute then lostRecoverySource else badFaithSource
  let route := if lossRoute then Guard.all [f.involuntaryLoss, .deny f.defendantOwnership,
      .deny f.earlierRespondentLoss, .deny f.excludedCategory]
    else f.currentBadFaith
  finding (if lossRoute then "property-prior-possession-recovery-loss" else "property-prior-possession-recovery-bad-faith")
    [source, priorBadFaithSource, abandonmentSource] f.thing.id
    s!"Der Besitzherausgabeanspruch von {f.claimant} gegen {f.respondent} ist im bezeichneten Zweig dem Grunde nach gestützt."
    (.all [f.scope source, f.priorFaith, .deny f.abandonment, route])

inductive RecoveryBar where
  | respondentOwnership | respondentEarlierLoss | excludedMoneyOrPaper | claimantBadFaith | claimantAbandoned
  deriving Repr

def recoveryBarRule (f : FormerPossessorRecovery) (bar : RecoveryBar) : Branch String :=
  let (code, source, applicable, reason) := match bar with
    | .respondentOwnership => ("defendant-ownership", defendantOwnershipSource,
      Guard.all [f.involuntaryLoss, f.defendantOwnership], "Eigentum des aktuellen Besitzers")
    | .respondentEarlierLoss => ("defendant-earlier-loss", earlierDefendantLossSource,
      Guard.all [f.involuntaryLoss, f.earlierRespondentLoss], "früheres Abhandenkommen beim aktuellen Besitzer")
    | .excludedMoneyOrPaper => ("money-or-paper", fungibleRecoverySource,
      Guard.all [f.involuntaryLoss, f.excludedCategory], "Einordnung als Geld oder Inhaberpapier")
    | .claimantBadFaith => ("claimant-bad-faith", priorBadFaithSource,
      f.earlierFaith.badFaithAt f.earlier f.claimant f.asOf priorBadFaithSource,
      "Bösgläubigkeit des früheren Besitzers beim Besitzerwerb")
    | .claimantAbandoned => ("claimant-abandonment", abandonmentSource, f.abandonment, "Besitzaufgabe des früheren Besitzers")
  finding ("property-prior-possession-bar-" ++ code) [source] f.thing.id
    s!"Der bezeichnete Besitzherausgabezweig ist ausgeschlossen durch {reason}."
    (.all [f.scope source, applicable])

structure CorrespondingDefenses where
  thing : String
  claimant : String
  respondent : String
  assessedAt : Tick
  rightToPossessionUnder986 : Evidence := .unknown
  rightOfRetentionUnder1000 : Evidence := .unknown
  otherwiseEnforceableForRequestedDelivery : Evidence := .unknown
  deriving Repr

def analogousRecoveryRules (f : FormerPossessorRecovery) (d : CorrespondingDefenses) : List (Branch String) :=
  let source := analogousDefensesSource
  let eligible := Guard.any [(possessionRecoveryRule f false).guard, (possessionRecoveryRule f true).guard]
  let applicable := Guard.all [eligible,
    .check "Entsprechende Prüfung erfasst dieselbe Sache, dieselben Parteien und den maßgeblichen Zeitpunkt"
      (d.thing == f.thing.id && d.claimant == f.claimant && d.respondent == f.respondent && d.assessedAt == f.asOf)]
  let right := Guard.fact "Ein entsprechend § 986 erhebliches Recht zum Besitz besteht im geprüften Umfang"
    d.rightToPossessionUnder986 [source]
  let retention := Guard.fact "Ein entsprechend § 1000 ausgeübtes Zurückbehaltungsrecht steht entgegen"
    d.rightOfRetentionUnder1000 [source]
  [finding "property-prior-possession-corresponding-rules" [source] f.thing.id
    "Für den gesetzlich eröffneten Anspruch sind die §§ 986 bis 1003 entsprechend anzuwenden." eligible,
   finding "property-prior-possession-withholding-defense" [source] f.thing.id
    "Das bezeichnete Recht zum Besitz oder Zurückbehaltungsrecht hemmt die geprüfte Herausgabe."
    (.all [applicable, .any [right, retention]]),
   finding "property-prior-possession-recovery-enforceable" [source] f.thing.id
    "Die im Fall geprüfte Herausgabe steht weder unter der Besitzrechts- noch unter der Zurückbehaltungseinrede."
    (.all [applicable, .deny right, .deny retention,
      .fact "Sonstige Voraussetzungen der konkreten Durchsetzung sind entsprechend §§ 986–1003 gesondert beurteilt"
        d.otherwiseEnforceableForRequestedDelivery [source]]),
   finding "property-prior-possession-secondary-effects-open" [followOnEffectsOpenSource] f.thing.id
    "Nutzungs-, Schadens-, Verwendungs- und weitere Folgeregeln des Verweisungsblocks sind im vorliegenden Paket offen."
    (.all [eligible,
      .fact "Einzelfallbezogene Zuordnung der §§ 987–999 und §§ 1001–1003 zur entsprechend geprüften Besitzlage"
        .unknown [followOnEffectsOpenSource]])]

structure OwnershipShare where
  id : String
  person : String
  legallyHeldAtSnapshot : Evidence := .unknown
  deriving Repr

structure FractionalOwnership where
  thing : Possession.Thing
  owners : List OwnershipShare
  asOf : Tick
  fractionalInLaw : Evidence := .unknown
  rosterComplete : Evidence := .unknown
  deriving Repr

def OwnershipShare.known (p : OwnershipShare) : Bool :=
  !p.id.isEmpty && !p.person.isEmpty && p.legallyHeldAtSnapshot == .yes

def FractionalOwnership.members (f : FractionalOwnership) : List String :=
  ((f.owners.filter OwnershipShare.known).map (·.person)).eraseDups

def FractionalOwnership.shareGuard (f : FractionalOwnership) (person share source : String) : Guard :=
  let other := Guard.fact "Weitere Belege zu diesem konkreten Miteigentumsanteil"
    (absentEvidence f.rosterComplete) [source]
  .any (other :: f.owners.map fun a => .all [
    .check "Bezeichneter Anteil und Anteilseigentümer stimmen überein"
      (!share.isEmpty && !person.isEmpty && a.id == share && a.person == person),
    .fact "Person ist bei der Beurteilung als Miteigentümer dieses Anteils festgestellt"
      a.legallyHeldAtSnapshot [source]])

def FractionalOwnership.scope (f : FractionalOwnership) : Guard := .all [f.thing.identified,
  .fact "Eigentum an der konkret bezeichneten Sache ist rechtlich Miteigentum nach Bruchteilen"
    f.fractionalInLaw [fractionalSource],
  .any [.check "Mindestens zwei bezeichnete Personen halten rechtlich festgestellte Bruchteile"
      (2 ≤ f.members.length),
    .fact "Weitere bekannte Miteigentümer sind in den bisherigen Feststellungen noch nicht abschließend erfasst"
      (absentEvidence f.rosterComplete) [fractionalSource]]]

def fractionalRule (f : FractionalOwnership) : Branch String :=
  finding "property-fractional-rules-reference" [fractionalSource] f.thing.id
    "Für das bezeichnete Eigentum an der Sache nach Bruchteilen gelten die §§ 1009–1011."
    f.scope (some f.asOf)

structure FavoringCoowner where
  ownership : FractionalOwnership
  matter : String
  burden : String
  subjectOfBurden : String
  beneficiary : String
  share : String
  otherwiseCapableOfBurden : Evidence := .unknown
  deriving Repr

def burdenInCoownerFavorRule (f : FavoringCoowner) : Branch String :=
  finding "property-fractional-burden-in-coowner-favor" [coownerBurdenSource] f.subjectOfBurden
    s!"Die Stellung von {f.beneficiary} als Miteigentümer schließt die Belastung der gemeinschaftlichen Sache zu dessen Gunsten nicht aus."
    (.all [f.ownership.scope, f.ownership.shareGuard f.beneficiary f.share coownerBurdenSource,
      .check "Belastungsvorgang bezeichnet die gemeinschaftliche Sache insgesamt und ein bestimmtes Recht"
        (f.subjectOfBurden == f.ownership.thing.id && !f.matter.isEmpty && !f.burden.isEmpty),
      .fact "Die Art dieser Belastung ist für die bezeichnete Sache nach dem sonstigen Sachrecht vorgesehen"
        f.otherwiseCapableOfBurden [coownerBurdenSource]])

inductive BurdenDirection where
  | burdensCommon | benefitsCommon
  deriving BEq, Repr

structure CrossParcelBurden where
  ownership : FractionalOwnership
  otherParcel : Possession.Thing
  ownerOfOtherParcel : String
  ownsOtherParcelNow : Evidence := .unknown
  share : String
  burdenId : String
  direction : BurdenDirection
  chargedLand : String
  benefitingLand : String
  forRespectiveOwners : Evidence := .unknown
  deriving Repr

def crossParcelBurdenRule (f : CrossParcelBurden) : Branch String :=
  let source := landOverlapSource
  let (charged, benefiting) := match f.direction with
    | .burdensCommon => (f.ownership.thing.id, f.otherParcel.id)
    | .benefitsCommon => (f.otherParcel.id, f.ownership.thing.id)
  finding (if f.direction == .burdensCommon then "property-common-land-burdened" else "property-common-land-benefiting")
    [source] f.chargedLand "Die sich überschneidenden Eigentümerstellungen schließen diese grundstücksbezogene Belastung nicht aus."
    (.all [f.ownership.scope, f.ownership.thing.isKind .land source, f.otherParcel.isKind .land source,
      f.otherParcel.identified,
      f.ownership.shareGuard f.ownerOfOtherParcel f.share source,
      .fact "Der bezeichnete Miteigentümer ist zugleich Eigentümer des anderen Grundstücks"
        f.ownsOtherParcelNow [source],
      .check "Dienendes und begünstigtes Grundstück sind getrennt und entsprechend der geprüften Richtung zugeordnet"
        (charged != benefiting && f.chargedLand == charged && f.benefitingLand == benefiting && !f.burdenId.isEmpty),
      .fact "Belastung soll gerade zugunsten der jeweiligen Eigentümer des begünstigten Grundstücks wirken"
        f.forRespectiveOwners [source]])

inductive SuccessionKind where
  | particular | universal | other | unknown | disputed
  deriving Repr

def SuccessionKind.isParticular : SuccessionKind → Evidence
  | .particular => .yes | .universal | .other => .no | .unknown => .unknown | .disputed => .disputed

structure ShareSuccession where
  previous : FractionalOwnership
  reviewTime : Tick
  parcel : String
  share : String
  predecessor : String
  successor : String
  transfer : Occurrence
  kind : SuccessionKind
  succeededToThisShare : Evidence := .unknown
  deriving Repr

def ShareSuccession.scope (f : ShareSuccession) (source : String) : Guard := .all [
  f.previous.scope, f.previous.thing.isKind .land source,
  f.previous.shareGuard f.predecessor f.share source,
  .check "Rechtsnachfolge betrifft denselben Grundstücksanteil und getrennte, identifizierte Personen"
    (f.parcel == f.previous.thing.id && !f.successor.isEmpty && f.predecessor != f.successor),
  seen f.transfer f.reviewTime "Erwerb genau dieses Miteigentumsanteils" [source],
  .check "Der als Vorgänger bezeichnete Anteilseigentümer wurde vor dem Anteilsübergang festgestellt"
    (f.previous.asOf < f.transfer.atTime),
  .fact "Rechtsübergang auf die bezeichnete Person betrifft gerade diesen Anteil"
    f.succeededToThisShare [source],
  .fact "Übergang ist Sondernachfolge im Sinne der Vorschrift" f.kind.isParticular [source]]

inductive TermKind where
  | administrationOrUse | exclusionPermanently | exclusionTemporarily | noticePeriod | unrelated | unknown | disputed
  deriving Repr

def TermKind.pertains : TermKind → Evidence
  | .administrationOrUse | .exclusionPermanently | .exclusionTemporarily | .noticePeriod => .yes
  | .unrelated => .no | .unknown => .unknown | .disputed => .disputed

inductive RegistrySubject where
  | shareBurden (term : String)
  | partitionClaim (claim : String)
  deriving BEq, Repr

structure ShareRegistryEntry where
  timestamp : Occurrence
  parcel : String
  share : String
  subject : RegistrySubject
  entryCorrectAndInForceAtTest : Evidence := .unknown
  deriving Repr

def ShareSuccession.registeredAt (f : ShareSuccession) (r : Record ShareRegistryEntry)
    (subject : RegistrySubject) (time : Tick) (source : String) : Guard :=
  r.guard "Passende Eintragung zum jeweiligen Prüfzeitpunkt" [source] fun e => .all [
    seen e.timestamp time "Eintragung vorhanden zum Prüfzeitpunkt" [source],
    .check "Eintragung erfasst dieselbe Regelung oder Forderung am konkret erworbenen Anteil desselben Grundstücks"
      (e.parcel == f.parcel && e.share == f.share && e.subject == subject),
    .fact "Eintragung ist zum Prüfzeitpunkt wirksam und im rechtlich richtigen Umfang vorhanden"
      e.entryCorrectAndInForceAtTest [source]]

structure CoownerTerm where
  succession : ShareSuccession
  occurrence : Occurrence
  property : String
  share : String
  kind : TermKind
  adoptedByRelevantOwners : Evidence := .unknown
  otherwiseOperativeAgainstPredecessor : Evidence := .unknown
  validDuring : ExactUntil := .unknown
  registry : Record ShareRegistryEntry := {}
  deriving Repr

def CoownerTerm.scope (f : CoownerTerm) : Guard :=
  let source := successorTermsSource
  .all [f.succession.scope source,
    seen f.occurrence f.succession.transfer.atTime "Vereinbarung oder Regelung der Miteigentümer" [source],
    .check "Regelung ist für genau dieses Grundstück und den betroffenen Anteil bezeichnet"
      (f.property == f.succession.parcel && f.share == f.succession.share),
    .fact "Die Regelung betrifft Verwaltung, Benutzung, Aufhebungsausschluss oder eine Kündigungsfrist"
      f.kind.pertains [source],
    .fact "Die maßgeblichen Miteigentümer haben diese Regelung rechtlich getroffen"
      f.adoptedByRelevantOwners [source],
    .fact "Die Regelung ist unabhängig von der Grundbucheintragung im geprüften Umfang wirksam"
      f.otherwiseOperativeAgainstPredecessor [source],
    f.validDuring.covers f.succession.transfer.atTime "Wirkungszeit der Regelung" source]

def CoownerTerm.enteredAt (f : CoownerTerm) (time : Tick) (source : String) : Guard := .all [
  f.succession.registeredAt f.registry (.shareBurden f.occurrence.name) time source,
  f.registry.guard "Zeitfolge von Regelung und Eintragung" [source] (fun e =>
    .check "Eintragung stammt aus einer bereits getroffenen Regelung"
      (f.occurrence.atTime ≤ e.timestamp.atTime))]

def successorTermRule (f : CoownerTerm) (registered : Bool) : Branch String :=
  let source := successorTermsSource
  let entered := f.enteredAt f.succession.transfer.atTime source
  finding (if registered then "property-coownership-term-binds-successor" else "property-coownership-term-no-effect-at-transfer")
    [source] f.property
    (if registered then s!"Die bezeichnete Regelung wirkt bei der Sondernachfolge gegen {f.succession.successor}."
      else s!"Mangels einschlägiger Eintragung entfaltet die Regelung nach § 1010 Abs. 1 bei dieser Sondernachfolge keine Wirkung gegen {f.succession.successor}.")
    (.all [f.scope, if registered then entered else .deny entered]) (some f.succession.transfer.atTime)

def laterTermRegistrationRule (f : CoownerTerm) : Branch String :=
  let source := laterTermsEffectOpenSource
  let bound := f.enteredAt f.succession.reviewTime source
  let later := f.registry.guard "Zeitpunkt der späteren Eintragung" [source] (fun e =>
    .check "Die bezeichnete Eintragung ist nach dem Übergang des Anteils erfolgt"
      (f.succession.transfer.atTime < e.timestamp.atTime))
  finding "property-coownership-term-later-effect-open" [source] f.property
    "Die weitere Wirkung der nach dem Anteilsübergang eingetragenen Regelung bleibt offen."
    (.all [f.scope, bound, later,
      .fact "Materielle Wirkung der konkreten nachträglichen Eintragung gegenüber diesem Sondernachfolger"
        .unknown [source]])

inductive PartitionClaimKind where
  | commonDebt (liableAsJointDebtorsForSharedObligation : Evidence)
  | participantDebt (owedByPredecessorOnCommunityBasis : Evidence)
  | outside | unknown | disputed
  deriving Repr

def PartitionClaimKind.legalScope : PartitionClaimKind → Guard
  | .commonDebt e => .fact "Gesamtschuld fällt in den Anwendungsbereich des § 755 Abs. 1"
      e [successorDebtsSource]
  | .participantDebt e => .fact "Forderung gegen den Vorgänger beruht auf der Gemeinschaft im Sinne des § 756"
      e [successorDebtsSource]
  | .outside => .fact "Geprüfter Berichtigungsanspruch nach § 755 oder § 756" .no [successorDebtsSource]
  | .unknown => .fact "Geprüfter Berichtigungsanspruch nach § 755 oder § 756" .unknown [successorDebtsSource]
  | .disputed => .fact "Geprüfter Berichtigungsanspruch nach § 755 oder § 756" .disputed [successorDebtsSource]

structure SuccessorPartitionClaim where
  succession : ShareSuccession
  presentOwners : FractionalOwnership
  claim : String
  claimant : String
  claimantShare : String
  kind : PartitionClaimKind
  presentPartition : Evidence := .unknown
  qualifiedClaimAgainstThisShare : Evidence := .unknown
  registry : Record ShareRegistryEntry := {}
  deriving Repr

def SuccessorPartitionClaim.scope (f : SuccessorPartitionClaim) : Guard :=
  let source := successorDebtsSource
  .all [f.succession.scope source,
    f.presentOwners.scope, f.presentOwners.shareGuard f.claimant f.claimantShare source,
    f.presentOwners.shareGuard f.succession.successor f.succession.share source,
    .check "Die aktuelle Eigentümerbeurteilung betrifft genau dieses Grundstück zum Bewertungszeitpunkt"
      (f.presentOwners.thing.id == f.succession.parcel && f.presentOwners.asOf == f.succession.reviewTime),
    .check "Forderung, anderer Anspruchsteller und betroffener Anteil sind identifiziert"
      (!f.claim.isEmpty && f.claimant != f.succession.predecessor && f.claimant != f.succession.successor),
    f.kind.legalScope,
    .fact "Der Anspruch wird im Zuge der rechtlich maßgeblichen Aufhebung der Gemeinschaft geltend gemacht"
      f.presentPartition [source],
    .fact "Weitere Voraussetzungen des Berichtigungsanspruchs, der betroffene Anteil und die fortbestehende Gläubigerstellung sind festgestellt"
      f.qualifiedClaimAgainstThisShare [source]]

def successorPartitionClaimRule (f : SuccessorPartitionClaim) (registered : Bool) : Branch String :=
  let source := successorDebtsSource
  let entered := f.succession.registeredAt f.registry (.partitionClaim f.claim) f.succession.reviewTime source
  finding (if registered then "property-partition-claim-against-successor" else "property-partition-claim-lacks-registration")
    [source] f.claim
    (if registered then s!"Der bezeichnete Berichtigungsanspruch kann gegen {f.succession.successor} geltend gemacht werden."
      else s!"Für den bezeichneten Berichtigungsanspruch fehlt im Prüfzeitpunkt die nach § 1010 Abs. 2 erforderliche Eintragung.")
    (.all [f.scope, if registered then entered else .deny entered]) (some f.succession.reviewTime)

structure WholeThingClaim where
  ownership : FractionalOwnership
  claimId : String
  claimant : String
  claimantShare : String
  respondent : String
  respondentThirdPartyInThisClaim : Evidence := .unknown
  deriving Repr

def WholeThingClaim.scope (f : WholeThingClaim) (source : String) : Guard := .all [
  f.ownership.scope, f.ownership.shareGuard f.claimant f.claimantShare source,
  .check "Der Gegner ist konkret bezeichnet und keiner der festgestellten Miteigentümer"
    (!f.claimId.isEmpty && !f.respondent.isEmpty && !f.ownership.members.contains f.respondent),
  .fact "Der bezeichnete Gegner ist für diesen Anspruch außenstehender Dritter"
    f.respondentThirdPartyInThisClaim [source]]

structure OtherOwnershipClaim where
  claim : String
  thing : String
  respondent : String
  effectiveAt : Tick
  arisesFromCoownership : Evidence := .unknown
  accruedForWholeThing : Evidence := .unknown
  deriving Repr

inductive NonDeliveryBasis where
  | interference (facts : Interference) (relief : Relief)
  | otherOwnershipClaim (facts : OtherOwnershipClaim)
  deriving Repr

def NonDeliveryBasis.guard (b : NonDeliveryBasis) (f : WholeThingClaim) : Guard :=
  let source := wholeThingSource
  match b with
  | .interference q relief => .all [
      .check "Eigentumsabwehranspruch betrifft dieselbe Sache, denselben Beteiligten und denselben Zeitpunkt"
        (q.property.thing.id == f.ownership.thing.id && q.property.owner == f.claimant &&
          q.respondent == f.respondent && q.asOf == f.ownership.asOf && q.id == f.claimId),
      (interferenceClaimRule q relief).guard]
  | .otherOwnershipClaim q => .all [
      .check "Der geltend gemachte Anspruch betrifft dieselbe Sache und denselben Gegner zum gleichen Zeitpunkt"
        (q.claim == f.claimId && q.thing == f.ownership.thing.id && q.respondent == f.respondent &&
          q.effectiveAt == f.ownership.asOf),
      .fact "Anspruch ist ein aus dem Eigentum abgeleiteter Anspruch außerhalb der Herausgabe"
        q.arisesFromCoownership [source],
      .fact "Der konkret geltend gemachte Anspruch ist für die gemeinschaftliche Sache festgestellt"
        q.accruedForWholeThing [source]]

def wholeThingClaimRule (f : WholeThingClaim) (b : NonDeliveryBasis) : Branch String :=
  finding "property-coowner-claim-for-whole-thing" [wholeThingSource] f.ownership.thing.id
    s!"{f.claimant} kann als einzelner Miteigentümer den bezeichneten Anspruch gegen {f.respondent} für die ganze Sache geltend machen."
    (.all [f.scope wholeThingSource, b.guard f])

inductive DeliveryRequest where
  | toAll (persons : List String)
  | toOne (person : String)
  | depositForAll (persons : List String) (suitableForDeposit : Evidence)
  | toCourtAppointedCustodian (suitableForDeposit : Evidence)
  | toCustodian (person : String) (suitableForDeposit legallyAppointed : Evidence)
  deriving Repr

structure CoownerDelivery where
  common : WholeThingClaim
  request : DeliveryRequest
  underIndivisibleNonSolidaryClaim : Evidence := .unknown
  substantiveDeliveryClaim : Evidence := .unknown
  deriving Repr

def CoownerDelivery.scope (f : CoownerDelivery) : Guard := .all [f.common.scope jointDeliverySource,
  .fact "Der Eigentumsherausgabeanspruch für diese Sache gegen diesen Gegner ist dem Grunde nach gesondert beurteilt"
    f.substantiveDeliveryClaim [jointDeliverySource],
  .fact "Eine unteilbare Leistung an mehrere Gläubiger im Anwendungsbereich des § 432 ist festgestellt"
    f.underIndivisibleNonSolidaryClaim [jointDeliverySource]]

def CoownerDelivery.namesAll (f : CoownerDelivery) (names : List String) : Guard :=
  let source := jointDeliverySource
  let owners := f.common.ownership.members
  .all [.check "Die Leistungsbestimmung bezeichnet alle festgestellten Miteigentümer genau einmal"
      (names.eraseDups.length == names.length && owners.all names.contains),
    .fact "Der vollständige Kreis der Miteigentümer steht für die Leistung fest"
      f.common.ownership.rosterComplete [source],
    if f.common.ownership.rosterComplete == .yes then
      .check "Die vollständige Leistungsbestimmung umfasst keine andere Person" (names.all owners.contains)
    else .top]

def CoownerDelivery.requestGuard (f : CoownerDelivery) : Guard :=
  let source := jointDeliverySource
  match f.request with
  | .toAll names => f.namesAll names
  | .toOne _ => .check "Herausgabe ist an die Miteigentümer gemeinschaftlich gerichtet" false
  | .depositForAll names suitable => .all [f.namesAll names,
      .fact "Diese geschuldete Sache eignet sich zur Hinterlegung" suitable [source]]
  | .toCourtAppointedCustodian suitable =>
    .deny (.fact "Diese geschuldete Sache eignet sich zur Hinterlegung" suitable [source])
  | .toCustodian person suitable appointed => .all [
      .check "Gerichtlicher Verwahrer ist konkret bezeichnet" !person.isEmpty,
      .deny (.fact "Diese geschuldete Sache eignet sich zur Hinterlegung" suitable [source]),
      .fact "Die bezeichnete Person erfüllt die Voraussetzungen der gerichtlichen Verwahrung für alle Gläubiger"
        appointed [source]]

def deliveryUnder432Rule (f : CoownerDelivery) (admissible : Bool) : Branch String :=
  let outcome := match f.request with
    | .toAll _ => "Herausgabe an alle Miteigentümer gemeinschaftlich"
    | .toOne _ => "alleinige Herausgabe an eine Person"
    | .depositForAll _ _ => "Hinterlegung der Sache für alle Miteigentümer"
    | .toCourtAppointedCustodian _ => "Ablieferung an einen gerichtlich zu bestellenden Verwahrer"
    | .toCustodian _ _ _ => "Ablieferung an den gerichtlich bestellten Verwahrer"
  finding (if admissible then "property-coowner-delivery-under-432" else "property-coowner-delivery-misdirected")
    [jointDeliverySource] f.common.ownership.thing.id
    (if admissible then s!"Die beantragte Leistungsrichtung ({outcome}) ist nach § 432 zulässig."
      else s!"Die beantragte Leistungsrichtung ({outcome}) ist nach § 432 ausgeschlossen.")
    (.all [f.scope, if admissible then f.requestGuard else .deny f.requestGuard])

structure DeliveryPersonalFact where
  observed : Occurrence
  creditor : String
  creditorShare : String
  otherCreditor : String
  otherShare : String
  relatesOnlyToThatPerson : Evidence := .unknown
  deriving Repr

def personalFactRule (f : CoownerDelivery) (p : DeliveryPersonalFact) : Branch String :=
  let source := jointDeliverySource
  let owners := f.common.ownership
  finding "property-coowner-personal-fact" [source] f.common.ownership.thing.id
    s!"Die allein bei {p.creditor} eingetretene Tatsache wirkt weder für noch gegen {p.otherCreditor}."
    (.all [f.scope, seen p.observed owners.asOf "Bei einem Berechtigten eingetretene Tatsache" [source],
      owners.shareGuard p.creditor p.creditorShare source,
      owners.shareGuard p.otherCreditor p.otherShare source,
      .check "Die zwei betroffenen Beteiligten sind verschieden" (p.creditor != p.otherCreditor),
      .fact "Die Tatsache betrifft im Rechtssinne allein die bezeichnete Person"
        p.relatesOnlyToThatPerson [source]]) (some p.observed.atTime)

private def event (name : String) (time : Tick) : Occurrence := ⟨name, time, .yes⟩
private def closed (item : α) : Record α := ⟨some item, .yes⟩
private def absent : Record α := { closed := .yes }
private def unproved (b : Branch String) : Bool := !b.supported && !(b.guard.established false)

private def plot : Possession.Thing := ⟨"Grundstück P", .land⟩
private def otherPlot : Possession.Thing := ⟨"Grundstück Q", .land⟩
private def chattel : Possession.Thing := ⟨"bewegliche Sache S", .movable⟩
private def ownerO : OwnedThing := ⟨plot, "A", .yes⟩
private def interference : Interference := ⟨"Störung P", ownerO, "D", "Nordabschnitt", 40, .otherInterference,
  .yes, .yes, .further .yes, [], .yes⟩

private def limitedTolerance : Tolerance := ⟨interference.id, plot.id, "A", "D", interference.part,
  .only .remove, 30, .through 41, .evaluated "konkrete Vereinbarung A/D" .yes⟩

private def toleratedInterference : Interference := { interference with tolerances := [limitedTolerance] }

private def immission : LandOwnershipAndImmissions.Immission := {
  context := ⟨⟨plot.id, ownerO.owner, .yes⟩, otherPlot.id, .yes, interference.asOf⟩
  id := interference.id
  kind := .noise
  transmission := .ordinary
  impairment := .slight
}

private def tolerableNoise : Interference := { interference with
  tolerances := [{ limitedTolerance with basis := .immission immission .yes, flowsTo := .both }] }

private def pursuit : Pursuit := ⟨⟨chattel, "A", .yes⟩, plot.id, "D", 40, event "Ankunft der Sache auf P" 10,
  .yes, .yes, .yes, absent, .yes, .no, .no⟩
private def taken : TakingOnLand := ⟨event "Besitzergreifung" 15, chattel.id, plot.id, "N", .yes⟩
private def damage : PursuitDamage := ⟨event "Schaden am Grundstück bei Wegschaffung" 22,
  chattel.id, plot.id, "D", .yes, .yes, .yes⟩

private def earlierEnd : PossessionEnd := ⟨event "S abhanden gekommen" 15, "Besitz A", chattel.id, "A", .stolen, .yes⟩
private def formerPossession : PossessionPhase := ⟨"Besitz A", chattel.id, .direct "A", event "Erwerb A" 10, .yes, closed earlierEnd⟩
private def currentPossession : PossessionPhase := ⟨"Besitz B", chattel.id, .direct "B", event "Erwerb B" 20, .yes, absent⟩
private def historicalB : PossessionPhase := ⟨"Besitz B zuvor", chattel.id, .direct "B", event "früherer Erwerb B" 3,
  .yes, closed ⟨event "S kommt B früher abhanden" 6, "Besitz B zuvor", chattel.id, "B", .lost, .yes⟩⟩
private def presumption : CurrentPossessionPresumption := ⟨chattel, "B", "A", 40, .ordinary, currentPossession, absent⟩
private def againstFormer : CurrentPossessionPresumption := { presumption with
  opponentStage := closed ⟨"A", formerPossession⟩ }
private def mediated : CurrentPossessionPresumption := { presumption with
  current := { currentPossession with holder := .mediated "C" "B" .yes } }
private def former : FormerPossessionPresumption := ⟨chattel, "A", formerPossession, 40, 13⟩
private def formerIndirect : FormerPossessionPresumption := { former with
  phase := { formerPossession with holder := .mediated "I" "A" .yes } }

private def claimantFaith : PossessionFaithAtStart := ⟨"A", formerPossession.id, chattel.id, formerPossession.start, .no, .no⟩
private def respondentFaith : PossessionFaithAtStart := ⟨"B", currentPossession.id, chattel.id, currentPossession.start, .no, .no⟩
private def recovery : FormerPossessorRecovery := ⟨chattel, "A", "B", 40, .ordinary, formerPossession,
  currentPossession, claimantFaith, respondentFaith, .no, absent⟩
private def badFaithRecovery : FormerPossessorRecovery := { recovery with
  earlier := { formerPossession with endRecord := closed { earlierEnd with mode := .endedOtherwise } },
  currentFaith := { respondentFaith with noPossessoryRightKnown := .yes } }
private def relinquished : FormerPossessorRecovery := { badFaithRecovery with
  earlier := { formerPossession with endRecord := closed { earlierEnd with mode := .abandoned } } }
private def knowledgeLater : FormerPossessorRecovery := { badFaithRecovery with
  currentFaith := { badFaithRecovery.currentFaith with acquisition := event "Spätere Kenntnis B" 31 } }
private def corresponding : CorrespondingDefenses := ⟨chattel.id, "A", "B", 40, .no, .no, .yes⟩

private def bShare : OwnershipShare := ⟨"Anteil 2", "B", .yes⟩
private def shares : List OwnershipShare := [⟨"Anteil 1", "A", .yes⟩, bShare]
private def landOwners : FractionalOwnership := ⟨plot, shares, 40, .yes, .yes⟩
private def equipmentOwners : FractionalOwnership := ⟨chattel, shares, 40, .yes, .yes⟩
private def successorOwners : FractionalOwnership := { landOwners with
  owners := [⟨"Anteil 1", "C", .yes⟩, bShare] }
private def coownerBurden : FavoringCoowner := ⟨landOwners, "Belastungsakte", "Recht R", plot.id, "A", "Anteil 1", .yes⟩
private def crossingBurden : CrossParcelBurden := ⟨landOwners, otherPlot, "A", .yes, "Anteil 1", "Recht X",
  .burdensCommon, plot.id, otherPlot.id, .yes⟩
private def reversedBurden : CrossParcelBurden := { crossingBurden with
  direction := .benefitsCommon, chargedLand := otherPlot.id, benefitingLand := plot.id }

private def succession : ShareSuccession := ⟨{ landOwners with asOf := 11 }, 40, plot.id, "Anteil 1", "A", "C",
  event "Übergang Anteil an C" 20, .particular, .yes⟩
private def term : CoownerTerm := ⟨succession, event "Regelung R" 12, plot.id, succession.share, .administrationOrUse,
  .yes, .yes, .unlimited, closed ⟨event "Belastung des Anteils eingetragen" 16, plot.id, succession.share, .shareBurden "Regelung R", .yes⟩⟩
private def laterTerm : CoownerTerm := { term with
  registry := closed ⟨event "Anteil später belastet" 32, plot.id, succession.share, .shareBurden "Regelung R", .yes⟩ }
private def prematureTermEntry : CoownerTerm := { term with
  registry := closed ⟨event "Frühere Eintragung" 8, plot.id, succession.share, .shareBurden "Regelung R", .yes⟩ }
private def partitionClaim : SuccessorPartitionClaim := ⟨succession, successorOwners, "Anspruch 755", "B", "Anteil 2",
  .commonDebt .yes, .yes, .yes, closed ⟨event "Forderung eingetragen" 32, plot.id, succession.share,
    .partitionClaim "Anspruch 755", .yes⟩⟩
private def participantClaim : SuccessorPartitionClaim := {
  partitionClaim with
  kind := .participantDebt .yes
  claim := "Anspruch 756"
  registry := closed ⟨event "Forderung 756 eingetragen" 32, plot.id, succession.share, .partitionClaim "Anspruch 756", .yes⟩
}

private def commonClaim : WholeThingClaim := ⟨landOwners, interference.id, "A", "Anteil 1", "D", .yes⟩
private def deliveryClaim : WholeThingClaim := ⟨equipmentOwners, "Herausgabe S", "A", "Anteil 1", "D", .yes⟩
private def delivery : CoownerDelivery := ⟨deliveryClaim, .toAll ["B", "A"], .yes, .yes⟩
private def creditorFact : DeliveryPersonalFact := ⟨event "Personenbezogener Umstand" 29, "A", "Anteil 1", "B", "Anteil 2", .yes⟩

theorem claimRequiresNoApplicableTolerance (f : Interference) (relief : Relief)
    (ok : (interferenceClaimRule f relief).supported = true) : (f.tolerance relief).Holds false := by
  have actual := (Branch.supported_iff _).mp ok
  exact actual.2

theorem defenseCases :
    (interferenceClaimRule interference .remove).supported = true ∧
    (interferenceClaimRule interference .prevent).supported = true ∧
    (interferenceClaimRule { interference with kind := .withholding } .remove).guard.established false = true ∧
    (interferenceClaimRule { interference with currentlyPersists := .no } .remove).guard.established false = true ∧
    (interferenceClaimRule { interference with currentlyPersists := .no } .prevent).supported = true ∧
    (potentialDefenseRule toleratedInterference .remove).supported = true ∧
    (toleranceRule toleratedInterference .remove).supported = true ∧
    (interferenceClaimRule toleratedInterference .remove).guard.established false = true ∧
    (interferenceClaimRule toleratedInterference .prevent).supported = true ∧
    (interferenceClaimRule { toleratedInterference with part := "Südabschnitt" } .remove).supported = true ∧
    (interferenceClaimRule { toleratedInterference with asOf := 42 } .remove).supported = true ∧
    (toleranceRule tolerableNoise .prevent).supported = true ∧
    unproved (interferenceClaimRule { interference with tolerancesComplete := .unknown } .remove) = true := by decide

theorem pursuitCases :
    (ownerPursuitRule pursuit).supported = true ∧
    (ownerPursuitRule { pursuit with taking := closed taken }).guard.established false = true ∧
    unproved (ownerPursuitRule { pursuit with taking := {} }) = true ∧
    (pursuitSecurityRule pursuit false).supported = true ∧
    (pursuitSecurityRule { pursuit with delayDanger := .yes } true).supported = true ∧
    (pursuitSecurityRule { pursuit with securityAlreadyGiven := .yes } false).guard.established false = true ∧
    (pursuitDamagesRule pursuit damage).eventAt = some 22 ∧
    unproved (pursuitDamagesRule pursuit { damage with parcelHeldByClaimantAtOperation := .unknown }) = true := by decide

theorem presumptionCases :
    (currentPresumptionRule presumption).eventAt = some 40 ∧
    (currentPresumptionRule againstFormer).guard.established false = true ∧
    (lostPossessorExceptionRule againstFormer false).supported = true ∧
    (lostPossessorExceptionRule { againstFormer with category := .money } true).supported = true ∧
    (currentPresumptionRule { againstFormer with category := .bearerPaper }).supported = true ∧
    (formerPresumptionRule former).eventAt = some 13 ∧
    (formerPresumptionRule { former with referenceTime := 15 }).guard.established false = true ∧
    (indirectPresumptionRule mediated).supported = true ∧
    (currentPresumptionRule { mediated with beneficiary := "C" }).guard.established false = true ∧
    (formerIndirectPresumptionRule formerIndirect).supported = true := by decide

theorem priorRecoveryCases :
    (possessionRecoveryRule badFaithRecovery false).supported = true ∧
    (possessionRecoveryRule badFaithRecovery true).guard.established false = true ∧
    (possessionRecoveryRule recovery true).supported = true ∧
    (possessionRecoveryRule recovery false).guard.established false = true ∧
    unproved (possessionRecoveryRule knowledgeLater false) = true ∧
    (recoveryBarRule { recovery with respondentOwnsNow := .yes } .respondentOwnership).supported = true ∧
    (recoveryBarRule { recovery with olderRespondentPhase := closed historicalB } .respondentEarlierLoss).supported = true ∧
    (possessionRecoveryRule { recovery with olderRespondentPhase := closed historicalB } true).guard.established false = true ∧
    (recoveryBarRule { recovery with category := .money } .excludedMoneyOrPaper).supported = true ∧
    (possessionRecoveryRule { recovery with category := .bearerPaper } true).guard.established false = true ∧
    (possessionRecoveryRule { badFaithRecovery with category := .money } false).supported = true ∧
    (recoveryBarRule relinquished .claimantAbandoned).supported = true ∧
    (possessionRecoveryRule relinquished false).guard.established false = true ∧
    (recoveryBarRule { recovery with earlierFaith := { claimantFaith with noPossessoryRightKnown := .yes } } .claimantBadFaith).supported = true ∧
    (possessionRecoveryRule { recovery with earlierFaith := { claimantFaith with noPossessoryRightKnown := .yes } } true).guard.established false = true ∧
    unproved (possessionRecoveryRule { recovery with respondentOwnsNow := .unknown } true) = true ∧
    ((analogousRecoveryRules recovery corresponding).any (fun rule =>
      rule.id == "property-prior-possession-recovery-enforceable" && rule.supported)) = true ∧
    ((analogousRecoveryRules recovery { corresponding with rightOfRetentionUnder1000 := .yes }).any (fun rule =>
      rule.id == "property-prior-possession-withholding-defense" && rule.supported)) = true ∧
    ((analogousRecoveryRules recovery corresponding).any (fun rule =>
      rule.id == "property-prior-possession-secondary-effects-open" && unproved rule)) = true := by decide

theorem coownershipCases :
    (fractionalRule landOwners).supported = true ∧
    (fractionalRule { landOwners with fractionalInLaw := .no }).guard.established false = true ∧
    (burdenInCoownerFavorRule coownerBurden).supported = true ∧
    (burdenInCoownerFavorRule { coownerBurden with share := "Anteil 5" }).guard.established false = true ∧
    (crossParcelBurdenRule crossingBurden).supported = true ∧
    (crossParcelBurdenRule reversedBurden).supported = true ∧
    (crossParcelBurdenRule { crossingBurden with otherParcel := plot }).guard.established false = true := by decide

theorem successorCases :
    (successorTermRule term true).eventAt = some 20 ∧
    (successorTermRule { term with registry := absent } false).eventAt = some 20 ∧
    unproved (successorTermRule { term with registry := {} } true) = true ∧
    (successorTermRule { term with succession := { succession with kind := .universal } } true).guard.established false = true ∧
    (successorTermRule { term with kind := .exclusionTemporarily, validDuring := .through 19 } true).guard.established false = true ∧
    (successorTermRule prematureTermEntry true).guard.established false = true ∧
    unproved (laterTermRegistrationRule laterTerm) = true ∧
    (successorPartitionClaimRule partitionClaim true).eventAt = some 40 ∧
    (successorPartitionClaimRule participantClaim true).eventAt = some 40 ∧
    (successorPartitionClaimRule { partitionClaim with registry := term.registry } true).guard.established false = true ∧
    (successorPartitionClaimRule { partitionClaim with registry := absent } false).supported = true := by decide

theorem wholeThingCases :
    (wholeThingClaimRule commonClaim (.interference interference .remove)).supported = true ∧
    (wholeThingClaimRule commonClaim (.interference toleratedInterference .remove)).guard.established false = true ∧
    (wholeThingClaimRule { commonClaim with respondent := "B" } (.interference { interference with respondent := "B" } .remove)).guard.established false = true ∧
    (deliveryUnder432Rule delivery true).supported = true ∧
    (deliveryUnder432Rule { delivery with request := .toOne "A" } false).supported = true ∧
    (deliveryUnder432Rule { delivery with request := .depositForAll ["A", "B"] .yes } true).supported = true ∧
    (deliveryUnder432Rule { delivery with request := .toCourtAppointedCustodian .no } true).supported = true ∧
    unproved (deliveryUnder432Rule { delivery with request := .toCourtAppointedCustodian .unknown } true) = true ∧
    (deliveryUnder432Rule { delivery with request := .toCustodian "gerichtlich bestellte Person" .no .yes } true).supported = true ∧
    (personalFactRule delivery creditorFact).eventAt = some 29 := by decide

private def demo (id description : String) (findings : List (Branch String))
    (asOf : Tick := 40) (issues : List String := []) : PackageCase :=
  ⟨"ES-" ++ id, description, findings, some asOf, [], issues⟩

private def interferenceDemo (id description : String) (f : Interference) : PackageCase :=
  demo id description ([Relief.remove, .prevent].flatMap fun relief =>
    [potentialDefenseRule f relief, toleranceRule f relief, interferenceClaimRule f relief]) f.asOf
    ["Jeder Befund betrifft genau einen bezeichneten Einwirkungsabschnitt. Voraussetzungen, Duldung und der verbleibende Anspruch werden für Beseitigung und Unterlassung getrennt geprüft."]

private def defenseExamples : List PackageCase := [
  interferenceDemo "BESEITIGUNG-UND-UNTERLASSUNG" "A ist Eigentümerin. Die zurechenbare Beeinträchtigung dauert fort und weitere Einwirkungen sind konkret zu besorgen. Die vollständige Prüfung schließt eine Duldungspflicht für beide Ansprüche aus." interference,
  interferenceDemo "BEENDIGT-WIEDERHOLUNGSGEFAHR" "Die gegenwärtige Beeinträchtigung wurde beseitigt. Weitere gleichartige Beeinträchtigungen sind konkret zu besorgen."
    { interference with currentlyPersists := .no },
  interferenceDemo "NUR-VORENTHALTUNG" "Der Gegner hält der Eigentümerin den Besitz vor. Eine davon verschiedene Eigentumsbeeinträchtigung ist ausdrücklich ausgeschlossen."
    { interference with kind := .withholding },
  interferenceDemo "DULDUNG-NUR-BESEITIGUNG" "Die festgestellte Verpflichtung zur Duldung betrifft gegenüber D nur den bezeichneten Beseitigungsanspruch für den Nordabschnitt."
    toleratedInterference,
  interferenceDemo "DULDUNG-ANDERER-ABSCHNITT" "Die Duldung ist auf den Nordabschnitt begrenzt. Geprüft wird der separat bezeichnete Südabschnitt."
    { toleratedInterference with part := "Südabschnitt" },
  interferenceDemo "DULDUNG-ANDERE-PERSON" "D profitiert von der einzigen Duldungspflicht. Zur Verantwortung gezogen wird der andere festgestellte Störer X."
    { toleratedInterference with respondent := "X" },
  interferenceDemo "DULDUNG-BEFRISTET" "Die Duldung endete nachweislich mit t=41. Die Beeinträchtigung besteht bei t=42 fort."
    { toleratedInterference with asOf := 42 },
  interferenceDemo "DULDUNG-906" "Das Geräusch aus dem benachbarten Grundstück beeinträchtigt die Nutzung nur unwesentlich. Es ist demselben Gegner und Einwirkungsabschnitt zugeordnet."
    tolerableNoise,
  interferenceDemo "DULDUNG-OFFEN" "Ob eine den konkreten Eingriff deckende Duldungspflicht besteht, ist ungeklärt."
    { interference with tolerancesComplete := .unknown },
  interferenceDemo "ERSTBEGEHUNG-OFFEN" "Eine erste drohende Beeinträchtigung ist bezeichnet. Die rechtliche Reichweite des vorbeugenden Schutzes für diesen Erstfall ist noch nicht festgestellt."
    { interference with currentlyPersists := .no, futureRisk := .initial .unknown }]

private def pursuitDemo (id description : String) (f : Pursuit) (extra : List (Branch String) := []) : PackageCase :=
  demo id description ([ownerPursuitRule f, pursuitSecurityRule f false, pursuitSecurityRule f true] ++ extra) f.asOf
    ["§ 1005 verweist für die Gestattung und deren Grenzen auf § 867. Ein eigener Besitz der Eigentümerin vor dem Eintreffen ist hier keine Fallvoraussetzung."]

private def pursuitExamples : List PackageCase := [
  pursuitDemo "VERFOLGUNG-SICHERHEIT" "Die Sache der A befindet sich auf dem von D besessenen Grundstück. Ein Schaden ist zu besorgen, Sicherheit fehlt, ein Aufschub ist gefahrlos."
    pursuit,
  pursuitDemo "VERFOLGUNG-GEFAHR" "Die Eigentümerin verlangt Aufsuchung und Wegschaffung. Mit einem Aufschub bis zur Sicherheitsleistung ist eine festgestellte Gefahr verbunden."
    { pursuit with delayDanger := .yes },
  pursuitDemo "VERFOLGUNG-SICHERHEIT-GELEISTET" "Der Grundstücksbesitzer hat inzwischen die konkrete Sicherheitsleistung erhalten."
    { pursuit with securityAlreadyGiven := .yes },
  pursuitDemo "VERFOLGUNG-BESITZ-ERGRIFFEN" "N hat die Sache nach ihrer Ankunft auf dem fremdbesessenen Grundstück im rechtlich maßgeblichen Sinne in Besitz genommen."
    { pursuit with taking := closed taken },
  pursuitDemo "VERFOLGUNG-BESITZ-OFFEN" "Ob jemand auf dem Grundstück inzwischen Besitz an der Sache ergriffen hat, ist unbekannt."
    { pursuit with taking := {} },
  let f := { pursuit with belongsToThisLocation := .no }
  pursuitDemo "VERFOLGUNG-SCHADEN" "Im tatsächlichen Verfolgungsvorgang entsteht D bei der Wegschaffung zu t=22 ein festgestellter Schaden am Grundstück. Zum Bewertungszeitpunkt befindet sich die Sache anderswo."
    f [pursuitDamagesRule f damage]]

private def presumptionDemo (id description : String) (f : CurrentPossessionPresumption) : PackageCase :=
  demo id description [currentPresumptionRule f, lostPossessorExceptionRule f false, lostPossessorExceptionRule f true,
    indirectPresumptionRule f] f.asOf
    ["Die Feststellung betrifft eine widerlegbare Eigentumsvermutung gegenüber der bezeichneten Person. Eigentum und Besitz können gesondert beurteilt werden."]

private def presumptionExamples : List PackageCase := [
  presumptionDemo "VERMUTUNG-HEUTIG" "B besitzt die bewegliche Sache. Gegenüber A steht ein abhandengekommener früherer Besitz von A nachweislich nicht im Raum." presumption,
  presumptionDemo "VERMUTUNG-FRUEHERER-VERLUST" "B ist heutiger Besitzer. A hatte die bewegliche Sache früher in Besitz und sie wurde A gestohlen."
    againstFormer,
  presumptionDemo "VERMUTUNG-GELD" "Geld kam dem früheren Besitzer A abhanden. Die Eigentumsvermutung für den heutigen Besitzer B wird gegenüber A geprüft."
    { againstFormer with category := .money },
  presumptionDemo "VERMUTUNG-INHABERPAPIER" "Ein Inhaberpapier ist A abhandengekommen. Die aktuelle Vermutung zugunsten des B wird gegenüber A geprüft."
    { againstFormer with category := .bearerPaper },
  presumptionDemo "VERMUTUNG-GEGENPERSON-OFFEN" "Es ist ungeklärt, ob die bewegliche Sache der Gegenperson als früherem Besitzer abhandengekommen ist."
    { presumption with opponentStage := {} },
  presumptionDemo "VERMUTUNG-MITTELBAR" "C besitzt die Sache unmittelbar für B. B ist der nachgewiesene mittelbare Besitzer."
    mediated,
  presumptionDemo "VERMUTUNG-BESITZMITTLER" "C ist der unmittelbare Besitzmittler für B. Geprüft wird eine eigene Eigentumsvermutung zugunsten des C."
    { mediated with beneficiary := "C" },
  demo "VERMUTUNG-FRUEHER-ZEITRAUM" "A besaß S von t=10 bis zum Abhandenkommen bei t=15. Geprüft wird Eigentum zu t=13 und zum späteren Verlustzeitpunkt."
    [formerPresumptionRule former, formerPresumptionRule { former with referenceTime := 15 }],
  demo "VERMUTUNG-FRUEHER-MITTELBAR" "A war während der früheren Besitzphase mittelbarer Besitzer. Die Beurteilung fragt nach dem Eigentum gerade während dieser Phase."
    [formerPresumptionRule formerIndirect, formerIndirectPresumptionRule formerIndirect]]

private def recoveryDemo (id description : String) (f : FormerPossessorRecovery)
    (d : CorrespondingDefenses := corresponding) : PackageCase :=
  let bars := [RecoveryBar.respondentOwnership, .respondentEarlierLoss, .excludedMoneyOrPaper, .claimantBadFaith, .claimantAbandoned]
  demo id description ([possessionRecoveryRule f false, possessionRecoveryRule f true] ++
    bars.map (recoveryBarRule f) ++ analogousRecoveryRules f d) f.asOf
    ["Die Bösgläubigkeit betrifft das Recht zum Besitz beim jeweiligen Besitzerwerb. Die entsprechende Anwendung der §§ 986–1003 und die konkrete Durchsetzung sind eigene Rechtsfragen."]

private def recoveryExamples : List PackageCase := [
  recoveryDemo "HERAUSGABE-BOESGLAEUBIG" "A war frühere gutgläubige Besitzerin und hat den Besitz nicht aufgegeben. Bei Erwerb wusste B, dass ihm das Besitzrecht fehlt."
    badFaithRecovery,
  recoveryDemo "HERAUSGABE-VERLUST-GUTGLAEUBIG" "Die Sache wurde A gestohlen. B war gutgläubig bei seinem späteren Besitzerwerb und ist nachweislich nicht Eigentümer."
    recovery,
  recoveryDemo "HERAUSGABE-BOESGLAEUBIGKEIT-FALSCHER-ZEITPUNKT" "Der Beleg über die Kenntnis des B weist t=31 aus. Was B beim Besitzerwerb zu t=20 wusste oder grob fahrlässig übersah, bleibt offen."
    knowledgeLater,
  recoveryDemo "HERAUSGABE-GEGNER-EIGENTUEMER" "A verlor den Besitz unfreiwillig. Der heutige gutgläubige B ist nachweislich Eigentümer."
    { recovery with respondentOwnsNow := .yes },
  recoveryDemo "HERAUSGABE-GEGNER-FRUEHERER-VERLUST" "Dieselbe Sache war B schon vor Beginn von As Besitzzeit abhandengekommen."
    { recovery with olderRespondentPhase := closed historicalB },
  recoveryDemo "HERAUSGABE-GEGNER-EIGENTUM-OFFEN" "A verlor den Besitz unfreiwillig. Ob der gutgläubige heutige Besitzer B Eigentümer ist, bleibt offen."
    { recovery with respondentOwnsNow := .unknown },
  recoveryDemo "HERAUSGABE-GELD" "A verlor Geld. Der heutige Besitzer B ist gutgläubig."
    { recovery with category := .money },
  recoveryDemo "HERAUSGABE-INHABERPAPIER" "Ein Inhaberpapier wurde A entwendet. Der heutige Besitzer B ist gutgläubig."
    { recovery with category := .bearerPaper },
  recoveryDemo "HERAUSGABE-GELD-BOESGLAEUBIG" "B erwirbt Besitz an Geld bösgläubig. Geprüft wird deshalb auch der eigenständige Zweig des Abs. 1."
    { badFaithRecovery with category := .money },
  recoveryDemo "HERAUSGABE-BOESGLAEUBIGER-VORBESITZER" "A war bereits bei ihrem früheren Besitzerwerb hinsichtlich des Besitzrechts bösgläubig."
    { recovery with earlierFaith := { claimantFaith with noPossessoryRightKnown := .yes } },
  recoveryDemo "HERAUSGABE-BESITZ-AUFGEGEBEN" "A hat den Besitz freiwillig im Sinne der Vorschrift aufgegeben. Der spätere Besitzer B war bösgläubig."
    relinquished,
  recoveryDemo "HERAUSGABE-BESITZRECHT" "Der Besitzherausgabeanspruch ist dem Grunde nach gestützt. Ein entsprechend § 986 erhebliches Recht zum Besitz steht der Durchführung der Herausgabe entgegen."
    recovery { corresponding with rightToPossessionUnder986 := .yes },
  recoveryDemo "HERAUSGABE-ZURUECKBEHALTUNG" "Der Anspruch ist dem Grunde nach gestützt. Die Voraussetzungen einer § 1000 entsprechenden Zurückbehaltung sind für diesen Sachverhalt festgestellt."
    recovery { corresponding with rightOfRetentionUnder1000 := .yes },
  recoveryDemo "HERAUSGABE-ANSCHLUSS-OFFEN" "Der Anspruch ist dem Grunde nach gestützt. Ob eine entsprechende §-986-Einrede besteht, wurde noch nicht beurteilt."
    recovery { corresponding with rightToPossessionUnder986 := .unknown }]

private def termsDemo (id description : String) (f : CoownerTerm) : PackageCase :=
  demo id description [successorTermRule f true, successorTermRule f false, laterTermRegistrationRule f] f.succession.reviewTime
    ["Geprüft wird die Wirkung bei dem bezeichneten Einzelübergang des konkreten Anteils. Die Wirkung einer erst nach dem Übergang vorgenommenen Eintragung ist eine weitere Frage."]

private def debtDemo (id description : String) (f : SuccessorPartitionClaim) : PackageCase :=
  demo id description [successorPartitionClaimRule f true, successorPartitionClaimRule f false] f.succession.reviewTime
    ["Der Berichtigungsanspruch aus §§ 755 oder 756 ist von der Verwaltungsregel oder einer Beschränkung der Aufhebung des Miteigentums getrennt zugeordnet."]

private def coownershipExamples : List PackageCase := [
  demo "BRUCHTEILE" "A und B sind festgestellte Eigentümer unterschiedlicher Bruchteile an P. A soll durch eine Belastung der gemeinschaftlichen Sache begünstigt werden."
    [fractionalRule landOwners, burdenInCoownerFavorRule coownerBurden],
  demo "BELASTUNG-BEWEGLICHE-SACHE" "Die bewegliche Sache S steht A und B nach Bruchteilen zu. Die sachrechtlich erfasste Belastung soll A begünstigen."
    [fractionalRule equipmentOwners, burdenInCoownerFavorRule { coownerBurden with
      ownership := equipmentOwners
      subjectOfBurden := chattel.id }],
  demo "KEIN-BRUCHTEILSEIGENTUM" "Das gemeinsame Eigentum an P steht A und B nachweislich nicht nach Bruchteilen zu."
    [fractionalRule { landOwners with fractionalInLaw := .no }],
  demo "BELASTUNG-FALSCHER-ANTEIL" "A wird als Begünstigte bezeichnet, die zur Miteigentümerstellung angegebene Anteilnummer passt aber nicht."
    [burdenInCoownerFavorRule { coownerBurden with share := "Anteil 5" }],
  demo "BELASTUNG-GEMEINSAMES-GRUNDSTUECK" "A ist Miteigentümerin an P und Eigentümerin von Q. P soll zugunsten der jeweiligen Eigentümer von Q belastet werden."
    [crossParcelBurdenRule crossingBurden],
  demo "BELASTUNG-ANDERES-GRUNDSTUECK" "Q soll zugunsten der jeweiligen Eigentümer von P belastet werden. Die Eigentümerstellung an Q und ein Anteil an P fallen bei A zusammen."
    [crossParcelBurdenRule reversedBurden],
  demo "BELASTUNG-GLEICHES-GRUNDSTUECK" "Das angeblich andere Grundstück ist tatsächlich dasselbe Grundstück P."
    [crossParcelBurdenRule { crossingBurden with otherParcel := plot }],
  termsDemo "NACHFOLGE-VERWALTUNG" "Die Verwaltungs- und Benutzungsregelung ist vor dem Einzelübergang von Anteil 1 als Belastung gerade dieses Anteils eingetragen." term,
  termsDemo "NACHFOLGE-AUFHEBUNG-DAUERHAFT" "Der für diesen Fall wirksame dauerhafte Aufhebungsausschluss ist für Anteil 1 eingetragen."
    { term with kind := .exclusionPermanently },
  termsDemo "NACHFOLGE-AUFHEBUNG-BEFRISTET" "Der eingetragene Aufhebungsausschluss reicht bis t=23. Der Übergang erfolgt zu t=20."
    { term with kind := .exclusionTemporarily, validDuring := .through 23 },
  termsDemo "NACHFOLGE-AUFHEBUNG-ABGELAUFEN" "Der eingetragene Aufhebungsausschluss war nur bis t=19 wirksam. Der Übergang erfolgt zu t=20."
    { term with kind := .exclusionTemporarily, validDuring := .through 19 },
  termsDemo "NACHFOLGE-KUENDIGUNGSFRIST" "Die wirksam bestimmte Kündigungsfrist ist als Belastung des übergehenden Anteils eingetragen."
    { term with kind := .noticePeriod },
  termsDemo "NACHFOLGE-KEINE-EINTRAGUNG" "A überträgt Anteil 1 auf C. Eine Eintragung der ansonsten wirksamen Regelung fehlt nachweislich."
    { term with registry := absent },
  termsDemo "NACHFOLGE-EINTRAGUNG-OFFEN" "A überträgt Anteil 1 auf C. Ob die Regelung für ihn als Belastung eingetragen ist, ist ungeklärt."
    { term with registry := {} },
  termsDemo "NACHFOLGE-GESAMTRECHTSNACHFOLGE" "C tritt im Wege der Gesamtrechtsnachfolge ein. Eine etwaige Wirkung aus dieser anderen Rechtsgrundlage wird gesondert beurteilt."
    { term with succession := { succession with kind := .universal } },
  termsDemo "NACHFOLGE-EINTRAGUNG-NACH-UEBERGANG" "A überträgt Anteil 1 auf C zu t=20. Die Eintragung der Belastung erfolgt erst zu t=32."
    laterTerm,
  termsDemo "NACHFOLGE-EINTRAGUNG-VOR-REGELUNG" "Eine Eintragung zu t=8 wird der erst zu t=12 getroffenen Regelung zugerechnet. Die belegte Zeitfolge schließt den geprüften Regelungsnachweis aus."
    prematureTermEntry,
  debtDemo "NACHFOLGE-GEMEINSCHAFTSSCHULD" "Bei Aufhebung ist B als Teilhaber Gläubiger aus § 755. Der Anspruch ist zu t=40 für Anteil 1 und den Sondernachfolger C wirksam eingetragen."
    partitionClaim,
  debtDemo "NACHFOLGE-TEILHABERSCHULD" "B hat bei der Aufhebung eine festgestellte gemeinschaftsbezogene Forderung aus § 756 und die hierfür wirksame Eintragung ist belegt."
    participantClaim,
  debtDemo "NACHFOLGE-EINTRAGUNG-ANDERER-GEGENSTAND" "Die vorgelegte Eintragung betrifft eine Regelung der Verwaltung. Ein Eintrag des bezeichneten Berichtigungsanspruchs ist ausdrücklich nicht vorhanden."
    { partitionClaim with registry := term.registry },
  debtDemo "NACHFOLGE-GLAEUBIGER-OFFEN" "Eine Eintragung des Berichtigungsanspruchs ist belegt. Ob B im maßgeblichen Zeitpunkt noch Anspruchsinhaber ist, bleibt offen."
    { partitionClaim with qualifiedClaimAgainstThisShare := .unknown }]

private def deliveryDemo (id description : String) (f : CoownerDelivery) (extra : List (Branch String) := []) : PackageCase :=
  demo id description ([deliveryUnder432Rule f true, deliveryUnder432Rule f false] ++ extra) f.common.ownership.asOf
    ["Geprüft wird der nach § 432 zulässige Leistungsadressat bei festgestelltem Herausgabeanspruch. Tatsächliche Herausgabe und Verwahrung bleiben eigenständig festzustellen."]

private def wholeExamples : List PackageCase := [
  demo "GANZE-SACHE-BESEITIGUNG" "A macht allein den aus dem Miteigentum gestützten Beseitigungsanspruch gegen den außenstehenden Störer D für die gemeinschaftliche Sache geltend."
    [wholeThingClaimRule commonClaim (.interference interference .remove)],
  demo "GANZE-SACHE-DULDUNG" "D ist außenstehender Dritter. Für den geprüften Abschnitt besteht dennoch die bezeichnete Pflicht der A zur Duldung."
    [wholeThingClaimRule commonClaim (.interference toleratedInterference .remove)],
  demo "GANZE-SACHE-GEGEN-MITEIGENTUEMER" "Der in Anspruch genommene B ist selbst Miteigentümer. Eine Anspruchsgrundlage im Innenverhältnis wird gesondert geprüft."
    [wholeThingClaimRule { commonClaim with respondent := "B" } (.interference { interference with respondent := "B" } .remove)],
  deliveryDemo "HERAUSGABE-AN-ALLE" "A verlangt als einzelner Miteigentümer die Herausgabe an A und B gemeinschaftlich." delivery,
  deliveryDemo "HERAUSGABE-AN-EINEN" "A verlangt ausschließlich Herausgabe an sich. Die Fallakte untersucht diesen Wunsch als eigenen Anspruch nach § 1011 in Verbindung mit § 432."
    { delivery with request := .toOne "A" },
  deliveryDemo "HERAUSGABE-GLAEUBIGERKREIS-OFFEN" "A verlangt die Herausgabe auch an C. A und B sind sichere Miteigentümer. Ob C ebenfalls Gläubiger ist, bleibt ungeklärt."
    { delivery with
      common := { deliveryClaim with ownership := { equipmentOwners with rosterComplete := .unknown } }
      request := .toAll ["A", "B", "C"] },
  deliveryDemo "HERAUSGABE-HINTERLEGUNG" "Die Sache ist zur Hinterlegung geeignet. A verlangt die Hinterlegung für beide Miteigentümer."
    { delivery with request := .depositForAll ["A", "B"] .yes },
  deliveryDemo "HERAUSGABE-VERWAHRER" "Die Sache eignet sich nicht zur Hinterlegung. A verlangt Ablieferung an die hierfür gerichtlich bestellte Person."
    { delivery with request := .toCustodian "gerichtlich bestellte Person" .no .yes },
  deliveryDemo "HERAUSGABE-VERWAHRER-NOCH-ZU-BESTELLEN" "Die Sache ist zur Hinterlegung ungeeignet. A verlangt Ablieferung an einen erst gerichtlich zu bestellenden Verwahrer."
    { delivery with request := .toCourtAppointedCustodian .no },
  deliveryDemo "HERAUSGABE-PERSONENBEZOGEN" "Bei A tritt ein Umstand ein, der rechtlich allein seine Person betrifft. Geprüft wird die Wirkung gegenüber B."
    delivery [personalFactRule delivery creditorFact]]

def package : Package := {
  id := "ownership-protection-and-coownership"
  title := "Eigentumsschutz, Vorbesitz und Bruchteilsmiteigentum (§§ 1004–1011 BGB)"
  cases := defenseExamples ++ pursuitExamples ++ presumptionExamples ++ recoveryExamples ++ coownershipExamples ++ wholeExamples
}

end GermanLegalLean.BGB.OwnershipProtectionAndCoownership
