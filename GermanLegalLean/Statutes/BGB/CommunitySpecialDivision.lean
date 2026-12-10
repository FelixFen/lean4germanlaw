import GermanLegalLean.Statutes.BGB.CommunityLiquidationBalances
import GermanLegalLean.Statutes.BGB.CommunityJointTermination

namespace GermanLegalLean.BGB.CommunitySpecialDivision

open FamilySupport CommunityLiquidation CommunityLiquidationAssets CommunityLiquidationBalances
open CommunityTerminationEffects (JudicialTermination)
open CommunityAssetHoldings (Community)
open KinshipAndParentage (Event)
open MarriageImpediments (Key)

abbrev refundSource := "bgb.1478.1.1.divorced-spouses-receive-contributions-on-demand"
abbrev shortfallSource := "bgb.1478.1.1.shortfall-proportional-to-contributions"
abbrev initialSource := "bgb.1478.2.1.1.items-owned-when-community-began-count"
abbrev acquisitionSource := "bgb.1478.2.1.2.privileged-acquisitions-count"
abbrev incomeSource := "bgb.1478.2.1.2.acquisition-classified-as-income-excluded"
abbrev deathSource := "bgb.1478.2.1.3.rights-expiring-at-or-conditioned-on-death-count"
abbrev valuationSource := "bgb.1478.3.1.contribution-is-valued-when-brought-in"
abbrev judicialSource := "bgb.1479.1.fiction-of-pendency-at-petition-by-successful-spouse"

structure DivorceDecision where
  spouses : Key
  id : String
  becameOperative : Event
  dissolvesThisMarriage : Evidence := .unknown
  deriving Repr

structure SpouseDemand where
  community : String
  person : String
  made : Event
  preciselyThisRightInvoked : Evidence := .unknown
  remainsOperativeIfOriginallyPremature : Evidence := .unknown
  effectiveWithinSharedTick : Evidence := .unknown
  deriving Repr

def SpouseDemand.bound (r : SpouseDemand) (c : SettlementContext) (source : String) : Guard :=
  .all [.check "Das Verlangen stammt von einem namentlich bezeichneten Ehegatten und betrifft diese Gütergemeinschaft"
      (c.review.marriage.contains r.person && r.community == c.review.agreement.contract.id),
    r.made.byCutoff source "Das konkrete Verlangen ist spätestens zur Prüfung gestellt" c.review.reviewedAt,
    fact source "Der Ehegatte macht gerade das bezeichnete Recht in der Auseinandersetzung geltend"
      r.preciselyThisRightInvoked]

def SpouseDemand.temporalFits (r : SpouseDemand) (trigger : Event) (source : String) : Guard :=
  match trigger.time,r.made.time with
  | some eventAt,some asked =>
    if eventAt < asked then .top
    else if eventAt == asked then
      fact source "Das Verlangen ist innerhalb derselben Zeitmarke für das rechtlich ausgelöste Verfahren wirksam"
        r.effectiveWithinSharedTick
    else fact source "Das vor der gesetzlichen Ausgangswirkung gestellte Verlangen gilt für dieses Verfahren nach ihrem Eintritt fort"
      r.remainsOperativeIfOriginallyPremature
  | _,_ => gap source "Rechtliche Reihenfolge von Ausgangswirkung und Verlangen ist festgestellt"

structure DivorceRestitution where
  plan : SettlementPlan
  divorce : DivorceDecision
  demand : SpouseDemand
  deriving Repr

def DivorceRestitution.applies (r : DivorceRestitution) : Guard :=
  let c := r.plan.context
  let source := refundSource
  .all [
    .check "Es geht um die Regelung beim Ende derselben Ehe vor Abschluss der Auseinandersetzung"
      (r.plan.issue == .specialRuleAfterDivorce && r.divorce.spouses == c.review.marriage && !r.divorce.id.isEmpty),
    r.plan.statutoryProcedure,
    r.divorce.becameOperative.byCutoff source "Die konkrete Scheidung ist im aktuellen ungeteilten Zustand bereits wirksam geworden"
      c.review.reviewedAt,
    fact source "Der bezeichnete Scheidungsbeschluss hat diese Ehe rechtlich aufgelöst" r.divorce.dissolvesThisMarriage,
    (match c.undivided.ended.time,r.divorce.becameOperative.time with
    | some ended,some divorced =>
      if ended ≤ divorced then .top
      else fact source "Die Gütergemeinschaft derselben Ehe ist trotz zeitlich früherer rechtswirksamer Scheidung später erst als beendet belegt"
        .disputed
    | _,_ => gap source "Die wirksame Scheidung ist zeitlich der Beendigung derselben Gütergemeinschaft zugeordnet"),
    r.demand.bound c source,r.demand.temporalFits r.divorce.becameOperative source]

def DivorceRestitution.rule (r : DivorceRestitution) : Branch String :=
  emit "nach-scheidung-werterstattung-des-eingebrachten-an-beide-auf-verlangen"
    r.plan.context.review.agreement.contract.id
    "Auf das zugeordnete Verlangen ist beiden Ehegatten in dieser noch nicht beendeten Auseinandersetzung der Wert ihres Eingebrachten nach den gesetzlichen Regeln zu erstatten."
    [refundSource] r.applies (some r.plan.context.review.reviewedAt)

inductive PrivilegedAcquisition where
  | uponDeath | futureInheritance | gift | endowment
  deriving Repr

inductive DeathDependency where
  | extinguishedAtDeath (spouse : String)
  | arisesDueToDeath (spouse : String)
  deriving Repr

inductive ContributionBasis where
  | actualContribution (broughtInByHolder : Evidence)
  | ownedAtEntry (belongedToHolderAtStart : Evidence)
  | privileged (route : PrivilegedAcquisition) (acquisition : Event)
      (holderAcquiredThroughThisRoute : Evidence) (legallyIncomeUnderCircumstances : Evidence)
  | deathDependent (relation : DeathDependency) (isRightOfThisHolderAndThisDependencyEstablished : Evidence)
  | unknown | disputed
  deriving Repr

def ContributionBasis.source : ContributionBasis → String
  | .actualContribution _ => refundSource
  | .ownedAtEntry _ => initialSource
  | .privileged .. => acquisitionSource
  | .deathDependent .. => deathSource
  | _ => refundSource

structure ValueAtContribution where
  asset : String
  holder : String
  valuedAt : Tick
  amountCents : Nat
  amountEstablishedForThatTime : Evidence := .unknown
  deriving Repr

structure Contribution where
  asset : String
  holder : String
  community : String
  legalContribution : Event
  basis : ContributionBasis
  value : Option ValueAtContribution := none
  deriving Repr

def Contribution.bound (r : Contribution) (c : SettlementContext) : Guard :=
  let source := r.basis.source
  .all [
    .check "Der Gegenstand und sein Inhaber sind dieser konkret zu prüfenden Gütergemeinschaft zugeordnet"
      (!r.asset.isEmpty && c.review.marriage.contains r.holder && r.community == c.review.agreement.contract.id),
    r.legalContribution.byCutoff source "Der für diese Masse rechtlich maßgebliche Zeitpunkt der tatsächlichen oder fingierten Einbringung ist festgestellt"
      c.review.reviewedAt,
    match c.review.agreement.begins.time,c.undivided.ended.time,r.legalContribution.time with
    | some began,some ended,some brought => .all [
      .check "Die rechtliche Einbringung für diese Masse liegt frühestens bei ihrem Beginn" (began ≤ brought),
      if brought == ended then
        match r.basis with
        | .deathDependent .. => .top
        | _ => gap source "Der gewöhnliche Beitrag wurde innerhalb der gemeinsamen Zeitmarke noch vor Beendigung eingebracht"
      else .check "Der rechtliche Einbringungszeitpunkt gehört zur Dauer der bezeichneten Gütergemeinschaft" (brought < ended)]
    | _,_,_ => gap source "Einbringungszeit, Beginn und Ende der konkreten Gütergemeinschaft sind einander zugeordnet"]

def Contribution.privilegedRoute (r : Contribution) (c : SettlementContext) : Guard :=
  match r.basis with
  | .privileged _ acquire qualified _ => .all [
    acquire.byCutoff acquisitionSource "Der konkrete Erwerb durch den bezeichneten Ehegatten ist festgestellt" c.review.reviewedAt,
    (match acquire.time,r.legalContribution.time with
    | some obtained,some entered =>
      .check "Die der Masse zugeordnete rechtliche Einbringung liegt nicht vor dem konkreten Erwerb" (obtained ≤ entered)
    | _,_ => gap acquisitionSource "Erwerbszeitpunkt und rechtlicher Einbringungszeitpunkt sind zugeordnet"),
    fact acquisitionSource "Der Ehegatte erwarb genau diesen Gegenstand aufgrund der ausdrücklich bezeichneten begünstigten Erwerbsart"
      qualified]
  | _ => .bottom

def Contribution.counts (r : Contribution) (c : SettlementContext) : Guard :=
  let source := r.basis.source
  .all [r.bound c,
    match r.basis with
    | .actualContribution proved =>
      fact source "Dieser Ehegatte hat den konkreten Gegenstand tatsächlich in dieselbe Gütergemeinschaft eingebracht" proved
    | .ownedAtEntry held => .all [
      .check "Die Einbringung nach der Anfangszuordnung liegt beim Eintritt der Gütergemeinschaft"
        (c.review.agreement.begins.time == r.legalContribution.time),
      fact source "Der Gegenstand gehörte bei Eintritt gerade diesem Ehegatten" held]
    | .privileged _ _ _ income => .all [r.privilegedRoute c,.deny (fact incomeSource
        "Der konkrete Erwerb ist den Umständen nach rechtlich zu den Einkünften zu rechnen" income)]
    | .deathDependent relation hasRight =>
      let (affected,description) := match relation with
        | .extinguishedAtDeath spouse => (spouse,"Das konkrete Recht erlischt mit dem Tod des bezeichneten Ehegatten")
        | .arisesDueToDeath spouse => (spouse,"Der Erwerb des konkreten Rechts ist durch den Tod des bezeichneten Ehegatten bedingt")
      .all [.check "Das maßgebliche Todesereignis betrifft einen Ehegatten derselben Ehe" (c.review.marriage.contains affected),
        fact source description hasRight]
    | .unknown => gap source "Ein gesetzlich einschlägiger Einbringungsgrund ist für diesen Gegenstand geprüft"
    | .disputed => fact source "Die Einbringungsgrundlage des konkreten Gegenstands ist streitig" .disputed]

def Contribution.excludedAsIncome (r : Contribution) (c : SettlementContext) : Guard :=
  match r.basis with
  | .privileged _ _ _ income => .all [r.bound c,r.privilegedRoute c,
    fact incomeSource "Der konkret zugeordnete Erwerb ist den Umständen nach rechtlich zu den Einkünften zu rechnen" income]
  | _ => .bottom

def Contribution.amount (r : Contribution) : Nat := (r.value.map (·.amountCents)).getD 0

def Contribution.valued (r : Contribution) (c : SettlementContext) : Guard :=
  .all [r.counts c,
    match r.value with
    | some price =>
      if price.asset == r.asset && price.holder == r.holder && r.legalContribution.time == some price.valuedAt then
        amountMeasured valuationSource "Der konkrete Wert zur Zeit der Einbringung ist bestätigt" price.amountEstablishedForThatTime
      else gap valuationSource "Die Wertermittlung betrifft diesen Gegenstand und Ehegatten zum rechtlich maßgeblichen Einbringungszeitpunkt"
    | none => gap valuationSource "Der Wert dieses Gegenstands im maßgeblichen Einbringungszeitpunkt ist festgestellt"]

def Contribution.rules (r : Contribution) (c : SettlementContext) : List (Branch String) :=
  let name := r.asset ++ " / " ++ r.holder
  [emit "gegenstand-wird-als-eingebracht-beruecksichtigt" name
    "Der bezeichnete Gegenstand wird als Beitrag dieses Ehegatten in der gesetzlichen Wertabrechnung berücksichtigt."
    [r.basis.source] (r.counts c) r.legalContribution.time,
   emit "beguenstigter-erwerb-wegen-einkuenften-kein-eingebrachtes" name
    "Der konkret als Einkünfte eingeordnete Erwerb fällt unter die Ausnahme und zählt hier nicht zum Eingebrachten."
    [incomeSource] (r.excludedAsIncome c) r.legalContribution.time,
   emit "massgeblicher-wert-zur-zeit-der-einbringung" name
    (if (r.valued c).established then s!"Der Wert des Beitrags zur Zeit der Einbringung beträgt {r.amount} Cent."
      else "Maßgeblicher Wert des konkret bezeichneten Gegenstands zur Zeit seiner Einbringung.")
    [valuationSource] (r.valued c) r.legalContribution.time]

structure RestitutionAccount where
  restitution : DivorceRestitution
  contributions : List Contribution
  exhaustiveAndDistinct : Evidence := .unknown
  poolAvailableCents : Nat
  poolValueLegallyAvailableAndMeasured : Evidence := .unknown
  deriving Repr

def RestitutionAccount.totalOf (r : RestitutionAccount) (spouse : String) : Nat :=
  let c := r.restitution.plan.context
  (r.contributions.map fun p => if p.holder == spouse && (p.valued c).established then p.amount else 0).sum

def RestitutionAccount.total (r : RestitutionAccount) : Nat :=
  let marriage := r.restitution.plan.context.review.marriage
  r.totalOf marriage.first + r.totalOf marriage.second

def RestitutionAccount.measured (r : RestitutionAccount) : Guard :=
  let c := r.restitution.plan.context
  .all [r.restitution.applies,
    .check "Jeder konkret bezeichnete Beitrag wird nur einmal in die Gesamtrechnung aufgenommen"
      (decide (r.contributions.map (·.asset)).Nodup),
    amountMeasured refundSource "Alle rechtlich relevanten Beitragspositionen sind für beide Ehegatten für diese Masse vollständig abgegrenzt"
      r.exhaustiveAndDistinct,
    .all (r.contributions.map fun p => .any [p.valued c,.deny (p.counts c)]),
    amountMeasured shortfallSource
      "Der für diese gesetzliche Werterstattung verfügbare Gesamtgutswert ist nach rechtlich vorrangigen und gesonderten Positionen bestätigt"
      r.poolValueLegallyAvailableAndMeasured]

def RestitutionAccount.shortfall (r : RestitutionAccount) : Nat := r.total - r.poolAvailableCents
def RestitutionAccount.denominator (r : RestitutionAccount) : Nat := max 1 r.total
def RestitutionAccount.lossNumerator (r : RestitutionAccount) (spouse : String) : Nat :=
  r.shortfall * r.totalOf spouse
def RestitutionAccount.refundNumerator (r : RestitutionAccount) (spouse : String) : Nat :=
  min r.total r.poolAvailableCents * r.totalOf spouse

def RestitutionAccount.rules (r : RestitutionAccount) : List (Branch String) :=
  let c := r.restitution.plan.context
  let marriage := c.review.marriage
  let time := some c.review.reviewedAt
  r.restitution.rule :: ([marriage.first,marriage.second].flatMap fun spouse =>
    [emit "bezifferte-werterstattung-nach-scheidung" (c.review.agreement.contract.id ++ " / " ++ spouse)
      (if r.measured.established then
        s!"Die gesetzliche Werterstattung für {spouse} beträgt exakt {r.refundNumerator spouse}/{r.denominator} Cent."
       else "Die gesetzliche Wertabrechnung betrifft diesen Ehegatten.")
      [refundSource,valuationSource] r.measured time,
     emit "fehlbetrag-nach-verhaeltnis-der-einbringungswerte" (c.review.agreement.contract.id ++ " / " ++ spouse)
      (if r.measured.established then
        s!"Der zu tragende Anteil am Fehlbetrag beträgt exakt {r.lossNumerator spouse}/{r.denominator} Cent."
       else "Ein festgestellter Fehlbetrag wird im Verhältnis der Einbringungswerte auf die Ehegatten verteilt.")
      [shortfallSource] (awaitedAmount r.measured "Der konkret bestätigte Gesamtgutswert deckt die Summe der Beiträge nicht"
        (0 < r.shortfall)) time])

inductive TerminationGround where
  | under1447 | under1448 | under1469 | different
  deriving Repr

def TerminationGround.source : TerminationGround → String
  | .under1469 => CommunityJointTermination.finalSource
  | _ => CommunityTerminationEffects.endSource

structure JudicialBasis where
  order : JudicialTermination
  ground : TerminationGround
  requestOfSuccessfulSpouse : String
  proceedingConfirmedUnderGroundAndRequest : Evidence := .unknown
  deriving Repr

structure TerminationPetition where
  applicant : String
  petition : String
  filed : Event
  docket : String
  court : String
  attributionAfterCourtOrFileTransfer : Evidence := .unknown
  filingPrecededDecisionWithinSameTick : Evidence := .unknown
  procedureOperativeIfFiledBeforeCommunityBegan : Evidence := .unknown
  deriving Repr

structure JudicialCutoff where
  plan : SettlementPlan
  termination : JudicialBasis
  petition : TerminationPetition
  demand : SpouseDemand
  deriving Repr

def JudicialCutoff.endingMatches (r : JudicialCutoff) : Guard :=
  let c := r.plan.context
  let j := r.termination.order
  .all [j.endsByFor c.review.reviewedAt r.termination.ground.source,
    .check "Ehe, Ehevertrag und Beginn identifizieren die konkret durch Urteil aufgehobene Gütergemeinschaft"
      (j.precedingCommunity.marriage == c.review.marriage &&
       j.precedingCommunity.agreement.contract.id == c.review.agreement.contract.id &&
       j.precedingCommunity.agreement.begins.time == c.review.agreement.begins.time),
    match j.becameFinal.time,c.undivided.ended.time with
    | some final,some ended =>
      if final == ended then .top
      else if (j.endsByFor c.review.reviewedAt r.termination.ground.source).established && (c.phase judicialSource).established then
        fact judicialSource "Für dieselbe Gütergemeinschaft sind widersprüchliche Beendigungszeitpunkte belegt" .disputed
      else gap judicialSource "Rechtskraft und Ende der konkreten Gütergemeinschaft sind zeitlich einander zugeordnet"
    | _,_ => gap judicialSource "Rechtskraft und Ende der konkret aufgehobenen Gütergemeinschaft sind zeitlich festgestellt"]

def JudicialCutoff.operativePetition (r : JudicialCutoff) : Guard :=
  let j := r.termination.order
  let p := r.petition
  let c := r.plan.context
  .all [
    .check "Der genau dem gerichtlichen Erfolg zugeordnete Aufhebungsantrag stammt vom diese Regelung verlangenden Ehegatten"
      (!p.petition.isEmpty && !p.court.isEmpty && !p.docket.isEmpty && p.applicant == r.demand.person &&
        p.petition == r.termination.requestOfSuccessfulSpouse),
    (if p.court == j.court && p.docket == j.docket then .top
     else fact judicialSource "Andere Aktennummer oder anderes Gericht ist derselben Antragsentscheidung durch geprüften Verfahrensübergang zugeordnet"
       p.attributionAfterCourtOrFileTransfer),
    fact judicialSource "Die Entscheidung auf diesen Antrag desselben Ehegatten ist auf die konkret bezeichnete Aufhebungsnorm gestützt"
      r.termination.proceedingConfirmedUnderGroundAndRequest,
    p.filed.byCutoff judicialSource "Der einschlägige Aufhebungsantrag ist zum bezeichneten Zeitpunkt tatsächlich gestellt"
      c.review.reviewedAt,
    (match c.review.agreement.begins.time,p.filed.time with
    | some began,some filed =>
      if began ≤ filed then .top
      else fact judicialSource "Der vor dem Eintritt der Gütergemeinschaft gestellte Antrag gilt nach eigener rechtlicher Prüfung für diese Entscheidung fort"
        p.procedureOperativeIfFiledBeforeCommunityBegan
    | _,_ => gap judicialSource "Beginn der Gütergemeinschaft und Stellung des konkreten Aufhebungsantrags sind zugeordnet"),
    match j.issued.time,p.filed.time with
    | some issued,some filed =>
      if filed == issued then
        fact judicialSource "Aufhebungsantrag und Erlass sind innerhalb derselben Zeitmarke rechtlich zutreffend geordnet"
          p.filingPrecededDecisionWithinSameTick
      else .check "Der konkret erfolgreiche Antrag war vor dem Erlass der Aufhebungsentscheidung gestellt" (filed < issued)
    | _,_ => gap judicialSource "Antragstellung und Erlass der Entscheidung sind zeitlich einander zugeordnet"]

def JudicialCutoff.applies (r : JudicialCutoff) : Guard :=
  let c := r.plan.context
  .all [.check "Geprüft wird ein erfolgreiches gerichtliches Aufhebungsverfahren nach §§ 1447, 1448 oder 1469"
      (r.plan.issue == .calculationDateAfterJudicialTermination &&
        match r.termination.ground with | .different => false | _ => true),
    r.plan.statutoryProcedure,r.endingMatches,r.operativePetition,
    r.demand.bound c judicialSource,r.demand.temporalFits r.termination.order.becameFinal judicialSource]

def JudicialCutoff.fictionalPendency (r : JudicialCutoff) : Option Tick :=
  if r.applies.established then r.petition.filed.time else none

def JudicialCutoff.rule (r : JudicialCutoff) : Branch String :=
  emit "auseinandersetzung-wie-ab-antrag-auf-aufhebung-rechtshaengig"
    (r.plan.context.review.agreement.contract.id ++ " / " ++ r.petition.petition)
    "Die Auseinandersetzung wird auf Verlangen des erfolgreichen Ehegatten so berechnet, als wäre der Auseinandersetzungsanspruch bei Stellung dieses Aufhebungsantrags rechtshängig geworden."
    [judicialSource,r.termination.ground.source] r.applies r.fictionalPendency

end GermanLegalLean.BGB.CommunitySpecialDivision
