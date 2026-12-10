import GermanLegalLean.Statutes.BGB.PostDivorceAdjustment

namespace GermanLegalLean.BGB.PostDivorceGrossHardship

open FamilySupport
open PostDivorceCare (Review)
open PostDivorceNeed (AmountContext)
open PostDivorceAdjustment (ChildSafeguards)
open KinshipAndParentage (Event)

abbrev mainSource := "bgb.1579.1.deny-reduce-or-limit-maintenance-for-gross-inequity"
abbrev shortSource := "bgb.1579.1.1.short-duration-of-this-marriage-considering-childcare-entitlement"
abbrev newCommunitySource := "bgb.1579.1.2.established-new-partnership-of-creditor"
abbrev offenceSource := "bgb.1579.1.3.felony-or-serious-intentional-misdemeanor-against-obligor-or-close-relative"
abbrev needSource := "bgb.1579.1.4.wanton-creation-of-need-by-creditor"
abbrev financesSource := "bgb.1579.1.5.wanton-disregard-of-serious-property-interests"
abbrev formerDutySource := "bgb.1579.1.6.gross-prolonged-breach-of-family-support-duty-before-separation"
abbrev blameSource := "bgb.1579.1.7.obviously-serious-misconduct-distinctly-attributable-to-creditor"
abbrev comparableSource := "bgb.1579.1.8.other-ground-as-serious-as-an-enumerated-category"

structure ShortMarriage where
  beganAt : Tick
  endedAt : Tick
  periodsOfEntitlementUnder1570Reviewed : Evidence := .unknown
  lengthLegallyShortAfterConsideration : Evidence := .unknown
  deriving Repr

def ShortMarriage.applies (s : ShortMarriage) (r : Review) : Guard :=
  if s.beganAt != r.divorce.marriageBegan || r.ruling.legallyEffectiveFinality.time != some s.endedAt then
    gap shortSource "Die zu beurteilende Dauer gehört genau zur geschiedenen Ehe und deren rechtlich maßgeblichen Zeitgrenzen"
  else .all [
    fact shortSource "Die maßgebliche Zeit eines Betreuungsunterhaltsanspruchs nach § 1570 wurde tatsächlich geprüft und gewürdigt"
      s.periodsOfEntitlementUnder1570Reviewed,
    fact shortSource "Bei Berücksichtigung genau dieser Zeiten wird die Dauer dieser Ehe rechtlich als kurz beurteilt"
      s.lengthLegallyShortAfterConsideration]

structure EstablishedPartnership where
  partner : String
  atTime : Tick
  genuinelyLivesInConsolidatedPartnershipAtReview : Evidence := .unknown
  deriving Repr

def EstablishedPartnership.applies (a : EstablishedPartnership) (r : Review) : Guard :=
  if a.atTime != r.claimedAt || a.partner.isEmpty then
    gap newCommunitySource "Die konkret bezeichnete neue Lebensgemeinschaft besteht genau am maßgeblichen Unterhaltszeitpunkt"
  else .all [
    .check "Der Partner ist eine von den geschiedenen Ehegatten verschiedene Person" (!r.key.marriage.contains a.partner),
    fact newCommunitySource "Der Berechtigte lebt am maßgeblichen Zeitpunkt in dieser rechtlich als verfestigt beurteilten Lebensgemeinschaft"
      a.genuinelyLivesInConsolidatedPartnershipAtReview]

inductive VictimRelation where
  | obligor
  | closeRelative (legallyQualifiesAsCloseRelativeOfObligor : Evidence)
  | other
  | unknown | disputed
  deriving Repr

inductive OffenceKind where
  | felony (legallyClassifiedAsFelony : Evidence)
  | misdemeanor (legallyClassifiedAsMisdemeanor : Evidence) (serious : Evidence) (committedIntentionally : Evidence)
  | other
  | unknown | disputed
  deriving Repr

structure Offence where
  offence : String
  offender : String
  victim : String
  victimRelation : VictimRelation
  classification : OffenceKind
  time : Event
  legallyEstablishedGuiltOfThisCreditorsSpecificAct : Evidence := .unknown
  deriving Repr

def Offence.applies (o : Offence) (r : Review) : Guard := .all [
  .check "Der konkret schuldhafte Täter ist der Unterhaltsberechtigte" (o.offender == r.key.creditor),
  (if o.offence.isEmpty || o.victim.isEmpty then gap offenceSource "Tat und konkret betroffene Opferperson sind bezeichnet" else .top),
  o.time.byCutoff offenceSource "Die konkret beurteilte Straftat ist bis zum Unterhaltsprüfzeitpunkt tatsächlich begangen" r.claimedAt,
  fact offenceSource "Die Schuld des Berechtigten an genau der vorgeworfenen Handlung steht rechtlich fest"
    o.legallyEstablishedGuiltOfThisCreditorsSpecificAct,
  (match o.victimRelation with
   | .obligor => .check "Die konkret geschädigte Person ist der Unterhaltsverpflichtete" (o.victim == r.key.debtor)
   | .closeRelative declared => .all [
     .check "Die Person ist vom Unterhaltsverpflichteten und vom Unterhaltsberechtigten verschieden"
       (o.victim != r.key.debtor && o.victim != r.key.creditor),
     fact offenceSource "Das konkret bezeichnete Opfer ist ein naher Angehöriger des Verpflichteten" declared]
   | .other => .bottom
   | .unknown => gap offenceSource "Beziehung des konkreten Opfers zum Verpflichteten ist geklärt"
   | .disputed => fact offenceSource "Beziehung des konkreten Opfers zum Verpflichteten ist streitig" .disputed),
  match o.classification with
  | .felony declared => fact offenceSource "Die konkrete Handlung ist rechtlich ein Verbrechen" declared
  | .misdemeanor classified serious intentional => .all [
    fact offenceSource "Die konkrete Handlung ist rechtlich ein Vergehen" classified,
    fact offenceSource "Das konkrete Vergehen ist nach dem einschlägigen Maßstab schwer" serious,
    fact offenceSource "Dieses konkret zugeordnete Vergehen ist vorsätzlich begangen" intentional]
  | .other => .bottom
  | .unknown => gap offenceSource "Verbrechen oder schweres vorsätzliches Vergehen sind für die konkrete Handlung geprüft"
  | .disputed => fact offenceSource "Strafrechtliche Einordnung der Handlung ist streitig" .disputed]

structure CreditorAct where
  actor : String
  act : String
  tookPlace : Event
  deriving Repr

def CreditorAct.inCase (a : CreditorAct) (r : Review) (source : String) : Guard := .all [
  .check "Die konkret handelnde Person ist der Unterhaltsberechtigte" (a.actor == r.key.creditor),
  (if a.act.isEmpty then gap source "Konkrete Handlung des Berechtigten ist bezeichnet" else .top),
  a.tookPlace.byCutoff source "Die genau bezeichnete Handlung des Berechtigten ist bis zum Zeitpunkt der Unterhaltsfrage tatsächlich erfolgt" r.claimedAt]

structure SelfCreatedNeed where
  act : CreditorAct
  thisActActuallyCausedTheCurrentNeedForThisPortion : Evidence := .unknown
  creationOfNeedIsLegallyWanton : Evidence := .unknown
  deriving Repr

def SelfCreatedNeed.applies (a : SelfCreatedNeed) (r : Review) : Guard := .all [
  a.act.inCase r needSource,
  fact needSource "Die konkrete Handlung hat die Bedürftigkeit im beanspruchten Umfang verursacht" a.thisActActuallyCausedTheCurrentNeedForThisPortion,
  fact needSource "Der Berechtigte hat diese Bedürftigkeit unter den gesetzlich erfassten Umständen mutwillig herbeigeführt"
    a.creationOfNeedIsLegallyWanton]

structure IgnoredPropertyInterests where
  act : CreditorAct
  affected : String
  interests : String
  actuallySeriousEconomicInterestsOfThisObligor : Evidence := .unknown
  wantonDisregardOfTheseInterests : Evidence := .unknown
  deriving Repr

def IgnoredPropertyInterests.applies (a : IgnoredPropertyInterests) (r : Review) : Guard := .all [
  a.act.inCase r financesSource,
  .check "Die betroffenen Vermögensinteressen sind dem konkreten Verpflichteten zugeordnet" (a.affected == r.key.debtor),
  (if a.interests.isEmpty then gap financesSource "Das konkret betroffene Vermögensinteresse ist bezeichnet" else .top),
  fact financesSource "Die betroffenen wirtschaftlichen Interessen sind im konkreten Fall schwerwiegend"
    a.actuallySeriousEconomicInterestsOfThisObligor,
  fact financesSource "Der Berechtigte hat sich mutwillig über diese konkret zugeordneten Interessen hinweggesetzt"
    a.wantonDisregardOfTheseInterests]

structure EarlierFamilyDutyBreach where
  person : String
  duty : String
  began : Event
  through : Event
  separation : Event
  actualContributionDutyArisesUnderFamilySupportInThisMarriage : Evidence := .unknown
  breachWasGrossThroughoutThisLongerPeriod : Evidence := .unknown
  periodLegallyOfExtendedDuration : Evidence := .unknown
  actualSeparationInThisMarriageIsConfirmed : Evidence := .unknown
  lastBreachBeforeSeparationWhenTheyShareATick : Evidence := .unknown
  deriving Repr

def EarlierFamilyDutyBreach.applies (d : EarlierFamilyDutyBreach) (r : Review) : Guard := .all [
  .check "Der Unterhaltsberechtigte ist in der konkreten früheren Pflichtbeziehung bezeichnet" (d.person == r.key.creditor),
  (if d.duty.isEmpty then gap formerDutySource "Die konkret verletzte Familienunterhaltspflicht ist bezeichnet" else .top),
  d.began.byCutoff formerDutySource "Beginn der behaupteten Pflichtverletzung ist festgestellt" r.claimedAt,
  d.through.byCutoff formerDutySource "Das Ende des konkret geprüften Verletzungszeitraums ist festgestellt" r.claimedAt,
  d.separation.byCutoff formerDutySource "Die für die Vorgeschichte maßgebliche rechtliche Trennung ist tatsächlich belegt" r.claimedAt,
  fact formerDutySource "Der Berechtigte hatte in dieser Ehe und in diesem Zeitraum die konkret bezeichnete Pflicht zum Beitrag zum Familienunterhalt"
    d.actualContributionDutyArisesUnderFamilySupportInThisMarriage,
  fact formerDutySource "Diese konkrete Pflicht wurde in dem geprüften Zeitraum gröblich verletzt" d.breachWasGrossThroughoutThisLongerPeriod,
  fact formerDutySource "Die festgestellte Dauer gilt bei diesem Tatbestand rechtlich als längere Zeit"
    d.periodLegallyOfExtendedDuration,
  fact formerDutySource "Die beschriebene Trennung ist rechtlich die Trennung in genau dieser Ehe"
    d.actualSeparationInThisMarriageIsConfirmed,
  match d.began.time,d.through.time,d.separation.time,r.ruling.legallyEffectiveFinality.time with
  | some start,some last,some separated,some divorceDate => .all [
    .check "Der längere Verletzungszeitraum liegt innerhalb des Bestands derselben Ehe vor ihrer rechtlich bestimmten Trennung"
      (r.divorce.marriageBegan ≤ start && start < last && separated ≤ divorceDate),
    if last == separated then
      fact formerDutySource "Die letzten einschlägigen Pflichtverletzungen lagen innerhalb der gemeinsamen Zeitmarke vor der Trennung"
        d.lastBreachBeforeSeparationWhenTheyShareATick
    else .check "Die relevanten Pflichtverletzungen liegen vor der maßgeblichen Trennung" (last < separated)]
  | _,_,_,_ => gap formerDutySource "Beginn, Ende, Trennung und Rechtskraft sind für die frühere Familienunterhaltspflicht zeitlich zugeordnet"]

structure BlameworthyConduct where
  act : CreditorAct
  affected : String
  manifestlySeriousMisconductEstablished : Evidence := .unknown
  clearlyAttributableToTheCreditor : Evidence := .unknown
  deriving Repr

def BlameworthyConduct.applies (a : BlameworthyConduct) (r : Review) : Guard := .all [
  a.act.inCase r blameSource,
  .check "Das konkrete Fehlverhalten richtet sich gegen den betroffenen Verpflichteten" (a.affected == r.key.debtor),
  fact blameSource "Das konkret bezeichnete Fehlverhalten ist offensichtlich schwerwiegend"
    a.manifestlySeriousMisconductEstablished,
  fact blameSource "Das konkrete Fehlverhalten liegt eindeutig beim Unterhaltsberechtigten"
    a.clearlyAttributableToTheCreditor]

inductive Comparator where
  | shortMarriage | establishedPartnership | offence | creationOfNeed | propertyInterests | formerFamilyDuty | misconduct
  deriving BEq, Repr

def Comparator.source : Comparator → String
  | .shortMarriage => shortSource
  | .establishedPartnership => newCommunitySource
  | .offence => offenceSource
  | .creationOfNeed => needSource
  | .propertyInterests => financesSource
  | .formerFamilyDuty => formerDutySource
  | .misconduct => blameSource

structure ComparableGround where
  particularGround : String
  actuallyOccurred : Event
  comparesTo : Comparator
  comparablySeriousForThisCoverage : Evidence := .unknown
  deriving Repr

def ComparableGround.applies (a : ComparableGround) (r : Review) : Guard := .all [
  (if a.particularGround.isEmpty then gap comparableSource "Der andere konkret geprüfte Grund ist bezeichnet" else .top),
  a.actuallyOccurred.byCutoff comparableSource "Der andere konkret bezeichnete Grund liegt im Prüfzeitraum tatsächlich vor" r.claimedAt,
  fact comparableSource "Der andere Grund wiegt rechtlich ebenso schwer wie der bezeichnete gesetzliche Vergleichstatbestand"
    a.comparablySeriousForThisCoverage]

inductive IssueKind where
  | shortMarriage (history : ShortMarriage)
  | partnership (situation : EstablishedPartnership)
  | offence (conduct : Offence)
  | needCreation (conduct : SelfCreatedNeed)
  | propertyInterests (conduct : IgnoredPropertyInterests)
  | familyContribution (history : EarlierFamilyDutyBreach)
  | misconduct (conduct : BlameworthyConduct)
  | comparable (other : ComparableGround)
  deriving Repr

def IssueKind.source : IssueKind → String
  | .shortMarriage _ => shortSource
  | .partnership _ => newCommunitySource
  | .offence _ => offenceSource
  | .needCreation _ => needSource
  | .propertyInterests _ => financesSource
  | .familyContribution _ => formerDutySource
  | .misconduct _ => blameSource
  | .comparable _ => comparableSource

def IssueKind.applies (i : IssueKind) (r : Review) : Guard :=
  match i with
  | .shortMarriage a => a.applies r
  | .partnership a => a.applies r
  | .offence a => a.applies r
  | .needCreation a => a.applies r
  | .propertyInterests a => a.applies r
  | .familyContribution a => a.applies r
  | .misconduct a => a.applies r
  | .comparable a => a.applies r

structure GroundFinding where
  context : AmountContext
  name : String
  kind : IssueKind
  continuedDutyIsGrosslyInequitablePreciselyBecauseOfThisGround : Evidence := .unknown
  deriving Repr

def GroundFinding.bound (g : GroundFinding) (r : Review) : Guard :=
  if !g.context.equalsCase r || g.name.isEmpty then
    gap g.kind.source "Der konkret bezeichnete Grund gehört zum genau geprüften Unterhaltsteil und Zeitpunkt"
  else g.kind.applies r

def GroundFinding.gross (g : GroundFinding) (r : Review) : Guard := .all [
  g.bound r,
  fact mainSource "Gerade aufgrund dieses gesetzlichen Grundes wäre die Inanspruchnahme des Verpflichteten in diesem Umfang grob unbillig"
    g.continuedDutyIsGrosslyInequitablePreciselyBecauseOfThisGround]

structure ReviewOfGrossHardship where
  context : AmountContext
  existingClaimLegallyEstablishedForThisPortion : Evidence := .unknown
  issues : List GroundFinding := []
  otherCausesCompletelyAssessed : Evidence := .unknown
  deriving Repr

def ReviewOfGrossHardship.assess (s : ReviewOfGrossHardship) (r : Review) (g : GroundFinding) : Guard :=
  let candidates := s.issues.filter fun h => h.context == g.context && h.name == g.name && h.kind.source == g.kind.source
  let results := candidates.map (·.gross r)
  if results.any (·.established) && results.any (·.established false) then
    fact g.kind.source "Entgegenstehende Beurteilungen betreffen denselben Grund und Unterhaltsteil" .disputed
  else g.gross r

def ReviewOfGrossHardship.ground (s : ReviewOfGrossHardship) (r : Review) : Guard :=
  if !s.context.equalsCase r then gap mainSource "Härtegründe gehören zum selben bestehenden gesetzlichen Anspruchsteil und Zeitraum"
  else .all [
    r.scope mainSource,
    fact mainSource "Der konkret beurteilte Unterhaltsanspruch besteht dem Grunde nach" s.existingClaimLegallyEstablishedForThisPortion,
    .any (((s.issues.filter (·.context.equalsCase r)).map (s.assess r)) ++ [
      fact mainSource "Ein weiterer gesetzlich erfasster Grund für die konkret grob unbillige Inanspruchnahme kommt noch in Betracht"
        (absentEvidence s.otherCausesCompletelyAssessed)])]

def ReviewOfGrossHardship.rules (s : ReviewOfGrossHardship) (r : Review) : List (Branch String) :=
  [emit "post-divorce-gross-inequity-of-claim-on-statutory-ground" r.key.portion
      "Ein konkret geprüfter gesetzlicher Grund trägt die grobe Unbilligkeit der Inanspruchnahme. Welche Rechtsfolge unter Wahrung der Kindesbelange greift, bedarf eigener Prüfung."
      [mainSource] (s.ground r) (some r.claimedAt)] ++
  s.issues.map fun g =>
    let sources := match g.kind with
      | .comparable a => [g.kind.source,a.comparesTo.source]
      | _ => [g.kind.source]
    emit "post-divorce-individual-ground-for-gross-inequity" g.name
      "Die Voraussetzungen dieses konkreten gesetzlichen Grundes sind für den geprüften Unterhaltsteil gestützt."
      sources (.all [r.scope mainSource,g.bound r]) (some r.claimedAt)

structure AmountReduction where
  context : AmountContext
  otherwisePayableCents : Nat
  enforceableAfterReductionCents : Nat
  bothValuesLegallyEvaluatedInThisCase : Evidence := .unknown
  deriving Repr

inductive Remedy where
  | deny
  | reduce (amount : Option AmountReduction := none)
  | limitDuration (effectiveEnd : Option Tick := none) (endLegallyDetermined : Evidence := .unknown)
  deriving Repr

structure RemedyAssessment where
  context : AmountContext
  measure : Remedy
  children : ChildSafeguards
  proportionateForThisSpecificExtent : Evidence := .unknown
  legallySelectedForThisCase : Evidence := .unknown
  deriving Repr

def RemedyAssessment.justified (a : RemedyAssessment) (s : ReviewOfGrossHardship) (r : Review) : Guard :=
  if !a.context.equalsCase r then gap mainSource "Die konkrete Rechtsfolge ist genau dem aufgrund grober Unbilligkeit betroffenen Anspruchsteil zugeordnet"
  else .all [s.ground r,a.children.holds r mainSource,
    fact mainSource "Die konkrete Wahl und Reichweite der Rechtsfolge sind gerade aufgrund der festgestellten groben Unbilligkeit gerechtfertigt"
      a.proportionateForThisSpecificExtent]

def RemedyAssessment.effect (a : RemedyAssessment) (s : ReviewOfGrossHardship) (r : Review) : Guard := .all [
  a.justified s r,
  fact mainSource "Diese konkrete Rechtsfolge gilt nach der tatsächlich maßgeblichen rechtlichen Entscheidung für den bezeichneten Umfang"
    a.legallySelectedForThisCase]

def RemedyAssessment.amount (a : RemedyAssessment) (s : ReviewOfGrossHardship) (r : Review) : Guard :=
  match a.measure with
  | .deny => a.effect s r
  | .reduce (some amount) =>
    if !amount.context.equalsCase r then gap mainSource "Die Betragswerte gehören demselben konkret geprüften Anspruchsteil"
    else .all [a.effect s r,
      fact mainSource "Der ohne diese Beschränkung geschuldete und der danach verbleibende Betrag sind konkret rechtlich festgestellt"
        (PostDivorceNeed.trueOrOpen amount.bothValuesLegallyEvaluatedInThisCase),
      if amount.bothValuesLegallyEvaluatedInThisCase == .yes && amount.otherwisePayableCents ≤ amount.enforceableAfterReductionCents then
        fact mainSource "Die bestätigten Beträge widersprechen der konkret ausgewählten Herabsetzung" .disputed
      else .top]
  | .reduce none => .all [a.effect s r,
    gap mainSource "Die Höhe des herabgesetzten Betrags ist für die konkret gewählte Herabsetzung geklärt"]
  | .limitDuration _ _ => .bottom

def RemedyAssessment.resultCents (a : RemedyAssessment) (s : ReviewOfGrossHardship) (r : Review) : Option Nat :=
  if !(a.amount s r).established then none
  else match a.measure with
    | .deny => some 0
    | .reduce amount => amount.map (·.enforceableAfterReductionCents)
    | .limitDuration _ _ => none

def RemedyAssessment.pastEnd (a : RemedyAssessment) (s : ReviewOfGrossHardship) (r : Review) : Guard :=
  match a.measure with
  | .limitDuration (some last) .yes => .all [a.effect s r,
    match r.ruling.legallyEffectiveFinality.time with
    | some first =>
      if last < first then fact mainSource "Das bejahte Befristungsende liegt vor Rechtskraft der Scheidung" .disputed
      else .check "Der geprüfte Anspruchszeitpunkt liegt am oder nach dem konkret befristeten Ende" (last ≤ r.claimedAt)
    | none => gap mainSource "Das wirksame Ende ist der Rechtskraft der geprüften Scheidung zugeordnet"]
  | .limitDuration _ .disputed => fact mainSource "Das gesetzlich qualifizierte Befristungsende ist streitig" .disputed
  | .limitDuration _ _ => gap mainSource "Das Ende der konkret ausgewählten Befristung ist rechtlich bestimmt"
  | _ => .bottom

def RemedyAssessment.rules (a : RemedyAssessment) (s : ReviewOfGrossHardship) (r : Review) : List (Branch String) :=
  let key := r.key.portion
  let t := some r.claimedAt
  let description := match a.measure with
    | .deny => "Wegen der festgestellten groben Unbilligkeit kommt die Versagung im konkret geprüften Umfang in Betracht."
    | .reduce _ => "Wegen der festgestellten groben Unbilligkeit kommt die Herabsetzung im konkret geprüften Umfang in Betracht."
    | .limitDuration _ _ => "Wegen der festgestellten groben Unbilligkeit kommt eine zeitliche Begrenzung im konkret geprüften Umfang in Betracht."
  let after := match a.measure with
    | .limitDuration endMark _ =>
      [emit "post-divorce-gross-hardship-selected-time-limit-lapsed" key
        "Der Anspruchsteil liegt nach der wegen grober Unbilligkeit maßgeblichen Befristung außerhalb seiner Dauer."
        [mainSource] (a.pastEnd s r) endMark]
    | _ =>
      let amount := match a.resultCents s r with
        | some n => s!"Nach der konkret ausgewählten Rechtsfolge bleiben in diesem Anspruchsteil {n} Cent."
        | none => "Der nach der konkret ausgewählten Rechtsfolge verbleibende Betrag steht fest."
      [emit "post-divorce-gross-hardship-selected-amount-effect" key amount [mainSource] (a.amount s r) t]
  emit "post-divorce-gross-hardship-specific-qualified-remedy" key description [mainSource] (a.justified s r) t :: after

def RemedyAssessment.currentCents (a : RemedyAssessment) (s : ReviewOfGrossHardship) (r : Review) : Option Nat :=
  if (a.pastEnd s r).established then some 0 else a.resultCents s r

structure AmountConflict where
  first : RemedyAssessment
  second : RemedyAssessment
  firstCents : Nat
  secondCents : Nat
  deriving Repr

def currentAmountConflicts (inputs : List RemedyAssessment) (s : ReviewOfGrossHardship) (r : Review) : List AmountConflict :=
  let established := inputs.filterMap fun a => (a.currentCents s r).map (a,·)
  established.flatMap fun (first,less) =>
    established.filterMap fun (second,more) =>
      if less < more then some ⟨first,second,less,more⟩ else none

theorem amountConflictRespectsCase (inputs : List RemedyAssessment) (s : ReviewOfGrossHardship) (r : Review)
    (conflict : AmountConflict) (found : conflict ∈ currentAmountConflicts inputs s r) :
    conflict.first.currentCents s r = some conflict.firstCents ∧
    conflict.second.currentCents s r = some conflict.secondCents ∧ conflict.firstCents < conflict.secondCents := by
  unfold currentAmountConflicts at found
  obtain ⟨⟨first,less⟩,firstFound,pair⟩ := List.mem_flatMap.mp found
  obtain ⟨⟨second,more⟩,secondFound,produced⟩ := List.mem_filterMap.mp pair
  have witnessed (a : RemedyAssessment) (n : Nat)
      (fromInput : (a,n) ∈ inputs.filterMap (fun candidate => (candidate.currentCents s r).map (candidate,·))) :
      a.currentCents s r = some n := by
    obtain ⟨candidate,_,proof⟩ := List.mem_filterMap.mp fromInput
    cases h : candidate.currentCents s r with
    | none => simp [h] at proof
    | some amount =>
      simp [h] at proof
      obtain ⟨rfl,rfl⟩ := proof
      exact h
  by_cases compare : less < more
  · have equal : (⟨first,second,less,more⟩ : AmountConflict) = conflict := by
      simpa [compare] using produced
    cases equal
    exact ⟨witnessed first less firstFound,witnessed second more secondFound,compare⟩
  · simp [compare] at produced

def conflictRules (inputs : List RemedyAssessment) (s : ReviewOfGrossHardship) (r : Review) : List (Branch String) :=
  (currentAmountConflicts inputs s r).map fun c =>
    emit "post-divorce-gross-hardship-conflicting-actual-amounts" r.key.portion
      s!"Für diese Rechtsfrage liegen zwei gleichzeitig als wirksam festgestellte Rechtsfolgen mit {c.firstCents} und {c.secondCents} Cent vor."
      [mainSource] (.all [c.first.effect s r,c.second.effect s r]) (some r.claimedAt)

end GermanLegalLean.BGB.PostDivorceGrossHardship
