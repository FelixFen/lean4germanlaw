import GermanLegalLean.Statutes.BGB.MarriageImpediments
import GermanLegalLean.Statutes.BGB.PerformanceStandards
import GermanLegalLean.Statutes.BGB.PerformanceAndSubstitution

namespace GermanLegalLean.BGB.FamilySupport

open MarriageImpediments (Key)
open KinshipAndParentage (Event)
open PerformanceAndSubstitution (Fulfilment throughCreditor)

abbrev ownCareSource := "bgb.1359.1.own-care-standard-for-marital-duties"
abbrev supportDutySource := "bgb.1360.1.appropriate-family-support-through-work-and-assets"
abbrev householdContributionSource := "bgb.1360.2.entrusted-household-usually-fulfils-work-contribution"
abbrev householdCostsSource := "bgb.1360a.1.1.necessary-household-costs"
abbrev personalNeedsSource := "bgb.1360a.1.1.necessary-personal-needs-of-spouses"
abbrev childrenSource := "bgb.1360a.1.1.necessary-needs-of-common-entitled-children"
abbrev formSource := "bgb.1360a.2.1.manner-of-support-appropriate-to-marital-community"
abbrev advanceFundsSource := "bgb.1360a.2.2.provide-necessary-funds-in-advance"
abbrev pastSource := "bgb.1360a.3.1.corresponding-support-for-the-past"
abbrev waiverSource := "bgb.1360a.3.1.corresponding-waiver-and-prepayment"
abbrev expirySource := "bgb.1360a.3.1.corresponding-extinction-and-funeral-costs"
abbrev advanceLitigationSource := "bgb.1360a.4.1.advance-for-personal-litigation"
abbrev advanceDefenseSource := "bgb.1360a.4.2.advance-for-criminal-defense"
abbrev contributionPresumptionSource := "bgb.1360b.1.doubt-presumes-no-intent-to-seek-reimbursement"

def fact (source label : String) (evidence : Evidence) : Guard := .fact label evidence [source]
def gap (source label : String) : Guard := fact source label .unknown

def emit (id subject outcome : String) (sources : List String) (test : Guard)
    (time : Option Tick := none) : Branch String :=
  ⟨id,sources,subject,outcome,test,if test.established then time else none⟩

structure Couple where
  marriage : Key
  atTime : Tick
  asOf : Tick
  marriageExistsAtThisTime : Evidence := .unknown
  pinnedProvisionApplies : Evidence := .unknown
  liveApart : Evidence := .unknown
  deriving Repr

def Couple.bound (c : Couple) (source : String) : Guard := .all [
  .check "Ehe, zwei Ehegatten und Bewertungszeitpunkt sind bestimmt"
    (!c.marriage.marriage.isEmpty && !c.marriage.first.isEmpty && !c.marriage.second.isEmpty &&
      c.marriage.first != c.marriage.second && c.atTime ≤ c.asOf),
  fact source "Die bezeichnete Ehe besteht zum maßgeblichen Zeitpunkt rechtlich" c.marriageExistsAtThisTime,
  fact source "Der gepinnte Wortlaut ist nach der zeitlichen und räumlichen Zuordnung auf diesen Vorgang anwendbar"
    c.pinnedProvisionApplies]

def Couple.between (c : Couple) (first second source : String) : Guard := .all [
  c.bound source,
  .check "Die beiden Personen sind die in dieser Sache betroffenen Ehegatten"
    (c.marriage.contains first && c.marriage.contains second && first != second)]

def Couple.familyCommunity (c : Couple) (source : String) : Guard := .all [
  c.bound source,
  .deny (fact source "Die Ehegatten leben beim beurteilten Vorgang rechtlich getrennt" c.liveApart)]

structure MaritalStandard where
  marriage : Key
  issue : String
  acting : String
  counterpart : String
  atTime : Tick
  dutyArisesFromThisMarriage : Evidence := .unknown
  grossNegligence : Evidence := .unknown
  deriving Repr

def MaritalStandard.ownCare (a : MaritalStandard) (c : Couple) : Guard := .all [
  c.between a.acting a.counterpart ownCareSource,
  .check "Geprüfte Pflicht betrifft diese Ehe und den bezeichneten Zeitpunkt"
    (a.marriage == c.marriage && a.atTime == c.atTime && !a.issue.isEmpty),
  fact ownCareSource "Die geprüfte Verpflichtung ergibt sich unmittelbar aus dem ehelichen Verhältnis"
    a.dutyArisesFromThisMarriage]

def MaritalStandard.grossNegligenceNotExcused (a : MaritalStandard) (c : Couple) : Guard :=
  let source := PerformanceStandards.ordinaryCareSource
  .all [a.ownCare c,fact source "Gerade bei der Erfüllung dieser ehelichen Verpflichtung handelte der Ehegatte grob fahrlässig"
    a.grossNegligence]

def MaritalStandard.rules (a : MaritalStandard) (c : Couple) : List (Branch String) :=
  [emit "marital-duty-uses-usual-own-care-standard" a.issue
    "Der Ehegatte hat gegenüber dem anderen bei Erfüllung dieser ehelichen Pflicht für die in eigenen Angelegenheiten übliche Sorgfalt einzustehen."
    [ownCareSource] (a.ownCare c) (some a.atTime),
   emit "own-care-standard-does-not-excuse-gross-negligence-in-this-marital-duty" a.issue
    "Der Maßstab eigenüblicher Sorgfalt befreit bei der konkreten ehelichen Pflicht nicht von der Haftung wegen grober Fahrlässigkeit."
    [ownCareSource,PerformanceStandards.ordinaryCareSource] (a.grossNegligenceNotExcused c) (some a.atTime)]

def Couple.supportDuty (c : Couple) : Branch String :=
  emit "both-spouses-owe-appropriate-family-support" c.marriage.marriage
    "Die Ehegatten sind einander verpflichtet, durch ihre Arbeit und mit ihrem Vermögen die Familie angemessen zu unterhalten."
    [supportDutySource] (c.familyCommunity supportDutySource) (some c.atTime)

structure Housekeeping where
  marriage : Key
  spouse : String
  household : String
  atTime : Tick
  managementEntrustedToThisSpouse : Evidence := .unknown
  actuallyManagingHousehold : Evidence := .unknown
  circumstancesRequireOtherWorkContribution : Evidence := .unknown
  deriving Repr

def Housekeeping.fulfilsWorkContribution (a : Housekeeping) (c : Couple) : Guard :=
  let source := householdContributionSource
  .all [c.familyCommunity source,
    .check "Haushaltsführung betrifft den zugeordneten Haushalt, den betreffenden Ehegatten und den maßgeblichen Zeitpunkt"
      (a.marriage == c.marriage && a.atTime == c.atTime && c.marriage.contains a.spouse && !a.household.isEmpty),
    fact source "Die Führung dieses Haushalts ist genau diesem Ehegatten überlassen" a.managementEntrustedToThisSpouse,
    fact source "Dieser Ehegatte führt den zugeordneten Haushalt tatsächlich" a.actuallyManagingHousehold,
    .deny (fact source "Im konkreten Fall greifen besondere Umstände ein, die den regelmäßigen Maßstab für den Arbeitsbeitrag verdrängen"
      a.circumstancesRequireOtherWorkContribution)]

def Housekeeping.rule (a : Housekeeping) (c : Couple) : Branch String :=
  emit "entrusted-and-managed-household-fulfils-work-contribution" a.spouse
    "Mit der ihm überlassenen und tatsächlich ausgeübten Haushaltsführung erfüllt der Ehegatte im Regelfall seinen Arbeitsbeitrag zum Familienunterhalt."
    [householdContributionSource] (a.fulfilsWorkContribution c) (some a.atTime)

inductive NeedKind where
  | household (household : String)
  | spouse (person : String)
  | child (person : String) (commonChildEntitledToSupport : Evidence)
  deriving Repr

def NeedKind.source : NeedKind → String
  | .household _ => householdCostsSource
  | .spouse _ => personalNeedsSource
  | .child .. => childrenSource

def NeedKind.legallyCovered (kind : NeedKind) (c : Couple) : Guard :=
  match kind with
  | .household h => .check "Die Kosten gehören einem konkret bezeichneten Familienhaushalt an" !h.isEmpty
  | .spouse p => .check "Die persönlichen Bedürfnisse betreffen einen dieser Ehegatten" (c.marriage.contains p)
  | .child p entitled => .all [
    .check "Das Kind ist von diesen Ehegatten unterschieden und konkret bezeichnet" (!p.isEmpty && !c.marriage.contains p),
    fact childrenSource "Das Kind ist gemeinschaftliches Kind und gesetzlich zum Unterhalt berechtigt" entitled]

structure FamilyNeed where
  marriage : Key
  id : String
  atTime : Tick
  kind : NeedKind
  necessaryInLightOfSpousesCircumstances : Evidence := .unknown
  deriving Repr

def FamilyNeed.included (a : FamilyNeed) (c : Couple) : Guard :=
  let source := a.kind.source
  .all [c.familyCommunity source,
    .check "Bedarf ist dieser Familie und dem maßgeblichen Zeitpunkt zugeordnet"
      (a.marriage == c.marriage && a.atTime == c.atTime && !a.id.isEmpty),
    a.kind.legallyCovered c,
    fact source "Der konkrete Bedarf ist nach den Verhältnissen der Ehegatten erforderlich"
      a.necessaryInLightOfSpousesCircumstances]

def FamilyNeed.rule (a : FamilyNeed) (c : Couple) : Branch String :=
  let subject := match a.kind with
    | .household h => "Kosten des Haushalts " ++ h
    | .spouse p => "persönlicher Bedarf von " ++ p
    | .child p _ => "Lebensbedarf für " ++ p
  emit "specific-family-need-covered-by-family-support" a.id
    s!"Der angemessene Familienunterhalt umfasst den festgestellten Bedarf: {subject}."
    [a.kind.source] (a.included c) (some a.atTime)

structure PerformanceMode where
  marriage : Key
  contributor : String
  description : String
  atTime : Tick
  situationRequiresThisWayOfProvidingSupport : Evidence := .unknown
  deriving Repr

def PerformanceMode.owed (a : PerformanceMode) (c : Couple) : Guard := .all [
  c.familyCommunity formSource,
  .check "Die konkrete Art der Unterhaltsleistung betrifft einen Ehegatten dieser Familie am maßgeblichen Zeitpunkt"
    (a.marriage == c.marriage && a.atTime == c.atTime && c.marriage.contains a.contributor && !a.description.isEmpty),
  fact formSource "Die eheliche Lebensgemeinschaft gebietet nach den konkreten Umständen diese Art der Unterhaltsleistung"
    a.situationRequiresThisWayOfProvidingSupport]

def PerformanceMode.rule (a : PerformanceMode) (c : Couple) : Branch String :=
  emit "family-support-performed-in-required-manner" a.description
    "Der Familienunterhalt ist in der für diese eheliche Lebensgemeinschaft gebotenen Weise zu leisten."
    [formSource] (a.owed c) (some a.atTime)

inductive Settlement where
  | noFullDischarge (establishedForThisObligation : Evidence)
  | direct (performance : Fulfilment) (exactObligationAndExtent : Evidence)
  | unknown | disputed
  deriving Repr

def Settlement.directPerformance (s : Settlement) (identity debtor creditor : String)
    (c : Couple) (source : String) : Guard :=
  let label := "Das Erlöschen für genau diese Verpflichtung und den beurteilten Leistungsumfang ist geklärt"
  match s with
  | .noFullDischarge .yes => fact source label .no
  | .noFullDischarge .disputed | .disputed => fact source label .disputed
  | .noFullDischarge _ | .unknown => gap source label
  | .direct f exact =>
    let k := f.matter.key
    if k.subject == identity && k.debtor == debtor && k.creditor == creditor && f.matter.asOf ≤ c.asOf then
      let fulfilled := f.directRule.guard
      if exact == .yes && fulfilled.established then
        .all [fact throughCreditor "Bewirkte Leistung betrifft genau diese Unterhaltsverpflichtung im vollständigen Umfang" .yes,
          fulfilled,.check "Die Erfüllung liegt spätestens am maßgeblichen Stichtag" (f.performance.actual.atTime ≤ c.atTime)]
      else if exact == .disputed || fulfilled.premises.any (·.evidence == .disputed) then
        fact source "Zuordnung oder Erfüllung der konkret geschuldeten Leistung ist streitig" .disputed
      else gap source label
    else gap source "Der Leistungsbeleg betrifft denselben Anspruch, Umfang und die bezeichneten Ehegatten"

def Settlement.eventAt : Settlement → Option Tick
  | .direct f _ => some f.performance.actual.atTime
  | _ => none

structure AdvancePeriod where
  marriage : Key
  fromSpouse : String
  forSpouse : String
  budget : String
  requestedAt : Tick
  startOfPeriod : Tick
  endOfPeriod : Tick
  fundsNecessaryForFamilySupport : Evidence := .unknown
  periodAppropriateInTheseCircumstances : Evidence := .unknown
  settlement : Settlement := .unknown
  deriving Repr

def AdvancePeriod.owed (a : AdvancePeriod) (c : Couple) : Guard :=
  let source := advanceFundsSource
  .all [c.between a.fromSpouse a.forSpouse source,c.familyCommunity source,
    .check "Mittel betreffen diese Familie und einen nachfolgenden Unterhaltszeitraum"
      (a.marriage == c.marriage && a.requestedAt == c.atTime && !a.budget.isEmpty &&
        a.requestedAt < a.startOfPeriod && a.startOfPeriod ≤ a.endOfPeriod),
    fact source "Die Mittel sind zum gemeinsamen Familienunterhalt im konkret bezeichneten Umfang erforderlich"
      a.fundsNecessaryForFamilySupport,
    fact source "Der Zeitraum ist nach den konkreten Verhältnissen der Ehegatten angemessen" a.periodAppropriateInTheseCircumstances]

def AdvancePeriod.rule (a : AdvancePeriod) (c : Couple) : Branch String :=
  emit "necessary-family-budget-must-be-available-in-advance" a.budget
    "Der Ehegatte hat die zum gemeinsamen Familienunterhalt erforderlichen Mittel für den angemessenen Zeitraum im Voraus zur Verfügung zu stellen."
    [advanceFundsSource] (.all [a.owed c,.deny (a.settlement.directPerformance a.budget a.fromSpouse a.forSpouse c advanceFundsSource)])
    (some a.requestedAt)

def AdvancePeriod.dischargeRule (a : AdvancePeriod) (c : Couple) : Branch String :=
  emit "family-budget-advance-extinguished-by-performance" a.budget
    "Der konkret zugeordnete Anspruch auf Vorschuss ist durch die dem Berechtigten vollständig bewirkte Leistung erloschen."
    [advanceFundsSource,throughCreditor]
    (.all [a.owed c,a.settlement.directPerformance a.budget a.fromSpouse a.forSpouse c advanceFundsSource]) a.settlement.eventAt

inductive SupportReference where
  | past | waiver | expiry
  deriving Repr

def SupportReference.source : SupportReference → String
  | .past => pastSource
  | .waiver => waiverSource
  | .expiry => expirySource

def SupportReference.rule (a : SupportReference) (c : Couple) : Branch String :=
  let (id, outcome) := match a with
  | .past => ("family-support-refers-to-past-support-rules","§ 1613 über Unterhalt für die Vergangenheit und Sonderbedarf findet entsprechende Anwendung.")
  | .waiver => ("family-support-refers-to-waiver-and-prepayment-rules","§ 1614 über Verzicht auf zukünftigen Unterhalt und Vorausleistung findet entsprechende Anwendung.")
  | .expiry => ("family-support-refers-to-extinction-rules","§ 1615 über Erlöschen und Beerdigungskosten findet entsprechende Anwendung.")
  emit id c.marriage.marriage outcome [a.source] (c.familyCommunity a.source) (some c.atTime)

inductive CostsKind where
  | personalLitigation (concernsPersonalAffair : Evidence)
  | criminalDefense (criminalProceedingTargetsClaimant : Evidence)
  deriving Repr

def CostsKind.source : CostsKind → String
  | .personalLitigation _ => advanceLitigationSource
  | .criminalDefense _ => advanceDefenseSource

structure CostsAdvance where
  marriage : Key
  seeker : String
  otherSpouse : String
  proceeding : String
  costsExtent : String
  atTime : Tick
  kind : CostsKind
  seekerUnableToBearCosts : Evidence := .unknown
  equitableToAdvanceCostsInThisExtent : Evidence := .unknown
  settlement : Settlement := .unknown
  deriving Repr

def CostsAdvance.merits (a : CostsAdvance) (c : Couple) : Guard :=
  let source := a.kind.source
  .all [c.between a.seeker a.otherSpouse source,
    .check "Kostenvorschuss betrifft diese Ehe und das konkret bezeichnete Verfahren und seinen Umfang"
      (a.marriage == c.marriage && a.atTime == c.atTime && !a.proceeding.isEmpty && !a.costsExtent.isEmpty),
    fact source (match a.kind with
      | .personalLitigation _ => "Der Rechtsstreit betrifft eine persönliche Angelegenheit des betreffenden Ehegatten"
      | .criminalDefense _ => "Das Strafverfahren, dessen Verteidigungskosten geltend gemacht werden, richtet sich gegen diesen Ehegatten")
      (match a.kind with | .personalLitigation e | .criminalDefense e => e),
    fact source "Der betroffene Ehegatte ist nicht in der Lage, diese Kosten selbst zu tragen" a.seekerUnableToBearCosts,
    fact source "Vorschuss dieser Kosten durch den anderen Ehegatten entspricht im konkret geprüften Umfang der Billigkeit"
      a.equitableToAdvanceCostsInThisExtent]

def CostsAdvance.rule (a : CostsAdvance) (c : Couple) : Branch String :=
  let source := a.kind.source
  emit "spouse-owes-equitable-advance-of-litigation-or-defense-expenses" a.proceeding
    "Der andere Ehegatte schuldet für das konkrete Verfahren einen Kostenvorschuss im geprüften angemessenen Umfang."
    [source] (.all [c.familyCommunity source,a.merits c,
      .deny (a.settlement.directPerformance a.costsExtent a.otherSpouse a.seeker c source)]) (some a.atTime)

def CostsAdvance.dischargeRule (a : CostsAdvance) (c : Couple) : Branch String :=
  let source := a.kind.source
  emit "family-cost-advance-extinguished-by-performance" a.proceeding
    "Der konkret zugeordnete Kostenvorschuss ist durch vollständige bewirkte Leistung erloschen."
    [source,throughCreditor] (.all [c.familyCommunity source,a.merits c,
      a.settlement.directPerformance a.costsExtent a.otherSpouse a.seeker c source]) a.settlement.eventAt

inductive ReimbursementIntent where
  | intended | excluded | doubtAfterReview | unknown | disputed
  deriving Repr

structure ExcessContribution where
  marriage : Key
  fromSpouse : String
  otherSpouse : String
  payment : String
  renderedAt : Event
  contributionActuallyGreaterThanOwed : Evidence := .unknown
  legallyPaidForFamilySupport : Evidence := .unknown
  intent : ReimbursementIntent := .unknown
  circumstancesAtContribution : Option Couple := none
  deriving Repr

private def conflictingEvidence (first second : Evidence) : Bool :=
  first == .disputed || second == .disputed ||
    (first == .yes && second == .no) || (first == .no && second == .yes)

def ExcessContribution.familyContextAtContribution (a : ExcessContribution) (c : Couple) : Guard :=
  let source := contributionPresumptionSource
  match a.renderedAt.time with
  | none => gap source "Ehe und Familienverhältnis sind für den tatsächlichen Leistungstag eingeordnet"
  | some occurred =>
    let before := a.circumstancesAtContribution.orElse (fun _ => if occurred == c.atTime then some c else none)
    match before with
    | some earlier =>
      let sameMarriage := earlier.marriage == a.marriage && earlier.marriage == c.marriage
      let matchTime := earlier.atTime == occurred && earlier.asOf ≤ c.asOf && c.atTime ≤ c.asOf
      if sameMarriage && matchTime && occurred == c.atTime &&
          (conflictingEvidence earlier.liveApart c.liveApart ||
            conflictingEvidence earlier.marriageExistsAtThisTime c.marriageExistsAtThisTime) then
        fact source "Ehebestand oder Getrenntleben sind für dieselbe Ehe zum selben Leistungstag widersprüchlich belegt" .disputed
      else .all [earlier.familyCommunity source,
        .check "Der Familienbefund betrifft dieselbe Ehe und die tatsächliche Leistungszeit" (sameMarriage && matchTime)]
    | none => gap source "Familienverhältnisse am Tag der tatsächlichen Leistung sind bekannt"

def ExcessContribution.presumedNoRecourse (a : ExcessContribution) (c : Couple) : Guard :=
  let source := contributionPresumptionSource
  .all [a.familyContextAtContribution c,
    .check "Tatsächlich erbrachter Beitrag ist dem damaligen Eheverhältnis und seinen Ehegatten zugeordnet"
      (a.marriage == c.marriage && !a.payment.isEmpty && a.marriage.contains a.fromSpouse &&
        a.marriage.contains a.otherSpouse && a.fromSpouse != a.otherSpouse),
    a.renderedAt.byCutoff source "Der überobligationsmäßige Beitrag ist tatsächlich erbracht" c.atTime,
    fact source "Die Leistung dient dem für diesen Fall rechtlich bestimmten Familienunterhalt"
      a.legallyPaidForFamilySupport,
    fact source "Der geleistete Beitrag übersteigt den rechtlich geschuldeten Beitrag" a.contributionActuallyGreaterThanOwed,
    fact source "Nach Prüfung der konkreten Umstände bleibt die Absicht, Ersatz zu verlangen, ungeklärt"
      (match a.intent with
        | .doubtAfterReview => .yes
        | .intended | .excluded => .no
        | .unknown => .unknown
        | .disputed => .disputed)]

def ExcessContribution.rule (a : ExcessContribution) (c : Couple) : Branch String :=
  emit "family-support-overcontribution-presumed-without-recourse-intent" a.payment
    "Es wird für den tatsächlich höheren Beitrag im Zweifel angenommen, dass kein Ersatz vom anderen Ehegatten beabsichtigt war."
    [contributionPresumptionSource] (a.presumedNoRecourse c)
    (some c.atTime)

end GermanLegalLean.BGB.FamilySupport
