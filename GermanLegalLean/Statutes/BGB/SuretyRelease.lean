import GermanLegalLean.Statutes.BGB.SuretyEnforcement
import GermanLegalLean.Statutes.BGB.SuretyRecourse

namespace GermanLegalLean.BGB.SuretyRelease

open SuretyAgreement
open SuretyScopeAndDefences (Review LiabilityLedger)
open SuretyEnforcement (ChangeOfLocation)
open PerformanceBreach (Occurrence)
open Obligations (Datum)

abbrev releaseRightSource := "bgb.775.1.1.release-claim-from-mandate-or-business-management-without-mandate"
abbrev wealthSource := "bgb.775.1.1.1.substantially-worsened-financial-position"
abbrev locationSource := "bgb.775.1.1.2.substantially-harder-collection-after-a-later-move"
abbrev defaultSource := "bgb.775.1.1.3.principal-debtor-is-in-default"
abbrev judgmentSource := "bgb.775.1.1.4.creditor-holds-executable-judgment-against-the-surety"
abbrev substituteSource := "bgb.775.2.1.security-may-replace-release-before-principal-debt-falls-due"
abbrev surrenderedSource := "bgb.776.1.release-to-extent-of-lost-recourse-after-creditor-surrenders-security"
abbrev laterSecuritySource := "bgb.776.2.security-may-have-arisen-after-the-suretyship"
abbrev creditOrderSource := "bgb.778.1.liability-as-surety-from-order-to-grant-credit-in-own-name-and-account"

inductive UndertakingReason where
  | mandate (key : SuretyKey) (issuer : String) (order : Occurrence)
      (taskWasToUndertakeThisSuretyship : Evidence)
  | managementWithoutMandate (key : SuretyKey) (forWhom : String)
      (businessManagementOccursForThisUndertaking : Evidence)
      (rightsOfAnAgentOwingToThisUndertaking : Evidence)
  | foreign | unknown | disputed
  deriving Repr

def UndertakingReason.qualifies (m : UndertakingReason) (r : Review) (asOf : Tick) : Guard := match m with
  | .mandate key issuer occurrence task => .all [
    .check "Auftraggeber ist der Hauptschuldner und der Auftrag gehört zu genau dieser Bürgschaft"
      (key == r.key && issuer == r.key.forDebt.debtor),
    occurrence.observed asOf "Auftrag zur Übernahme dieser Bürgschaft" [releaseRightSource],
    .check "Auftrag war spätestens bei Übernahme der Bürgschaft rechtlich wirksam" (occurrence.atTime ≤ r.undertaking.accepted.atTime),
    fact releaseRightSource "Gerade diese Bürgschaft wurde aufgrund dieses konkret erteilten Auftrags übernommen" task]
  | .managementWithoutMandate key owner event agentRights => .all [
    .check "Geschäftsführung und agentenähnlicher Anspruch betreffen denselben Hauptschuldner und dieselbe Bürgschaft"
      (key == r.key && owner == r.key.forDebt.debtor),
    fact releaseRightSource "Das durch die Übernahme erledigte konkrete Geschäft des Hauptschuldners ist belegt" event,
    fact releaseRightSource "Nach §§ 677 ff. stehen dem Bürgen wegen genau dieser Übernahme gesetzliche Rechte eines Beauftragten zu" agentRights]
  | .foreign => .bottom
  | .unknown => gap releaseRightSource "Auftrag des Hauptschuldners oder begründete Rechte aus Geschäftsführung ohne Auftrag"
  | .disputed => fact releaseRightSource "Auftrag oder gesetzliche Rechte sind streitig" .disputed

structure AssetDeterioration where
  debt : PrincipalKey
  deterioration : Occurrence
  financialSituationAtUndertakingChecked : Evidence := .unknown
  materiallyWorsenedForThisDebtor : Evidence := .unknown
  afterUndertakingIfAtSameTime : Evidence := .unknown
  deriving Repr

def AssetDeterioration.qualifies (a : AssetDeterioration) (r : Review) (asOf : Tick) : Guard := .all [
  .check "Vermögenslage betrifft genau den Hauptschuldner der Bürgschaft" (a.debt == r.key.forDebt),
  a.deterioration.observed asOf "Belegte Verschlechterung des Vermögens" [wealthSource],
  followedBy r.undertaking.accepted a.deterioration a.afterUndertakingIfAtSameTime wealthSource,
  fact wealthSource "Ausgangslage des konkreten Hauptschuldners bei Übernahme ist belegt" a.financialSituationAtUndertakingChecked,
  fact wealthSource "Die Verschlechterung ist in der konkret nachgewiesenen Lage wesentlich" a.materiallyWorsenedForThisDebtor]

structure ExecutableJudgment where
  key : SuretyKey
  judgment : Occurrence
  creditor : String
  liableSurety : String
  actualOrderForPerformanceEnforceableAtReview : Evidence := .unknown
  deriving Repr

def ExecutableJudgment.qualifies (j : ExecutableJudgment) (r : Review) (asOf : Tick) : Guard := .all [
  .check "Vollstreckungsurteil betrifft genau diesen Gläubiger, Bürgen und diese Schuld"
    (j.key == r.key && j.creditor == r.key.forDebt.creditor && j.liableSurety == r.key.surety),
  j.judgment.observed asOf "Tatsächliches Urteil über die konkrete Leistungspflicht der Bürgin" [judgmentSource],
  fact judgmentSource "Das Urteil ordnet die konkrete Erfüllung an und ist in der geprüften Hinsicht vollstreckbar"
    j.actualOrderForPerformanceEnforceableAtReview]

inductive ReleaseTrigger where
  | financial (deterioration : AssetDeterioration)
  | relocation (change : ChangeOfLocation)
  | principalDelay (underlying : PerformanceBreach.Facts)
  | judgment (record : ExecutableJudgment)
  | unknown | disputed
  deriving Repr

def ReleaseTrigger.source : ReleaseTrigger → String
  | .financial _ => wealthSource
  | .relocation _ => locationSource
  | .principalDelay _ => defaultSource
  | .judgment _ => judgmentSource
  | _ => releaseRightSource

def ReleaseTrigger.qualifies (t : ReleaseTrigger) (r : Review) (asOf : Tick) : Guard := match t with
  | .financial assets => assets.qualifies r asOf
  | .relocation change => change.bars r asOf
  | .principalDelay principal =>
    if principal.obligation != r.key.forDebt.obligation || principal.creditor != r.key.forDebt.creditor ||
       principal.debtor != r.key.forDebt.debtor || principal.asOf != asOf then
      gap defaultSource "Verzugsprüfung genau der bezeichneten Hauptschuld"
    else .any (PerformanceBreach.triggers.map (fun trigger => principal.defaultBy trigger asOf))
  | .judgment order => order.qualifies r asOf
  | .unknown => gap releaseRightSource "Belegter gesetzlicher Grund, aus dem Befreiung verlangt werden kann"
  | .disputed => fact releaseRightSource "Befreiungsgrund ist streitig" .disputed

def mayDemandRelease (m : UndertakingReason) (conditions : List ReleaseTrigger) (r : Review) (asOf : Tick)
    (continuingExposureUnderThisSuretyship : Evidence) : Guard :=
  .all [r.active asOf,m.qualifies r asOf,
    fact releaseRightSource "Die bezeichnete Bürgschaft begründet noch ein Haftungsrisiko für die konkret verlangte Befreiung"
      continuingExposureUnderThisSuretyship,
    .any (conditions.map (fun t => t.qualifies r asOf))]

def mayProvideSecurity (m : UndertakingReason) (conditions : List ReleaseTrigger) (r : Review) (asOf : Tick)
    (continuingExposureUnderThisSuretyship : Evidence) (principalNotDueAtAssessment : Datum Bool) : Guard := .all [
  mayDemandRelease m conditions r asOf continuingExposureUnderThisSuretyship,
  principalNotDueAtAssessment.checked "Fälligkeit der bezeichneten Hauptverbindlichkeit zum geprüften Zeitpunkt"
    [substituteSource] (fun unmatured => .check "Die Hauptschuld ist derzeit noch nicht fällig" unmatured)]

structure AlternativeSecurity where
  key : SuretyKey
  givenBy : String
  givenTo : String
  actualSecurity : Occurrence
  principalNotDueAtFulfilment : Datum Bool := .unknown
  effectiveToReplaceRelease : Evidence := .unknown
  deriving Repr

def AlternativeSecurity.canSubstitute (s : AlternativeSecurity) (m : UndertakingReason) (conditions : List ReleaseTrigger)
    (r : Review) (asOf : Tick) (continuingExposureUnderThisSuretyship : Evidence) : Guard := .all [
  mayDemandRelease m conditions r asOf continuingExposureUnderThisSuretyship,
  .check "Die tatsächlich angebotene Sicherheit betrifft denselben Hauptschuldner, Bürgen und Befreiungsanspruch"
    (s.key == r.key && s.givenBy == r.key.forDebt.debtor && s.givenTo == r.key.surety),
  s.actualSecurity.observed asOf "Wirksam bereitgestellte Sicherheit" [substituteSource],
  s.principalNotDueAtFulfilment.checked "Die Hauptschuld war bei Sicherheitsleistung rechtlich noch nicht fällig"
    [substituteSource] (fun proof => .check "Hauptschuld war noch nicht fällig" proof),
  fact substituteSource "Die konkrete Sicherheitsleistung ist für genau diese Befreiung wirksam" s.effectiveToReplaceRelease]

inductive LostRightKind where
  | preference | mortgage | shipMortgage | pledge | claimAgainstAnotherSurety
  | other | unknown | disputed
  deriving Repr

def LostRightKind.qualifies (r : LostRightKind) : Guard :=
  match r with
  | .preference | .mortgage | .shipMortgage | .pledge | .claimAgainstAnotherSurety => .top
  | .other => .bottom
  | .unknown => gap surrenderedSource "Art der konkret aufgegebenen Sicherheit"
  | .disputed => fact surrenderedSource "Art der aufgegebenen Sicherheit ist streitig" .disputed

structure SurrenderedRight where
  key : SuretyKey
  secured : PrincipalKey
  right : String
  kind : LostRightKind
  heldBy : String
  began : Occurrence
  abandoned : Occurrence
  legallyAbandonedThisLiveSecurity : Evidence := .unknown
  hypotheticalRecourseBindsThisRightAndPaymentExtent : Evidence := .unknown
  recoverableFromThisRightCents : Datum Nat := .unknown
  givenUpAfterCreationIfAtSameTime : Evidence := .unknown
  givenUpAfterUndertakingIfAtSameTime : Evidence := .unknown
  aroseAfterUndertakingIfAtSameTime : Evidence := .unknown
  deriving Repr

def SurrenderedRight.releasedAmount (s : SurrenderedRight) (l : LiabilityLedger) (r : Review) (asOf : Tick) : Guard × Option Nat :=
  let (liable,amount) := l.amount r asOf
  let g := Guard.all [liable,
    .check "Aufgegebene Sicherheit, Gläubiger und gesicherte Forderung stimmen überein"
      (s.key == r.key && s.secured == r.key.forDebt && s.heldBy == r.key.forDebt.creditor && !s.right.isEmpty),
    s.kind.qualifies,
    s.began.observed asOf "Entstehung genau dieses Sicherungsrechts" [surrenderedSource],
    s.abandoned.observed asOf "Tatsächliche spätere Aufgabe des Sicherungsrechts" [surrenderedSource],
    followedBy s.began s.abandoned s.givenUpAfterCreationIfAtSameTime surrenderedSource,
    followedBy r.undertaking.accepted s.abandoned s.givenUpAfterUndertakingIfAtSameTime surrenderedSource,
    fact surrenderedSource "Bei der belegten Aufgabe hat das bezeichnete Recht für diese Schuld tatsächlich bestanden"
      s.legallyAbandonedThisLiveSecurity,
    fact surrenderedSource "Der hypothetisch aus diesem konkreten Recht nach § 774 erlangbare Ersatz ist dem betroffenen Haftungsteil zugeordnet"
      s.hypotheticalRecourseBindsThisRightAndPaymentExtent,
    s.recoverableFromThisRightCents.checked "Belegter Ersatz aus dem aufgegebenen Recht in Cent" [surrenderedSource]
      (fun n => .check "Ein positiver bislang gedeckter Ersatz ist entfallen" (0 < n))]
  (g,if g.established then do
    let recourse ← s.recoverableFromThisRightCents.value?
    let outstanding ← amount
    return min recourse outstanding
  else none)

def SurrenderedRight.aroseAfterUndertaking (s : SurrenderedRight) (l : LiabilityLedger) (r : Review) (asOf : Tick) : Guard :=
  .all [(s.releasedAmount l r asOf).1,
    followedBy r.undertaking.accepted s.began s.aroseAfterUndertakingIfAtSameTime laterSecuritySource]

inductive CreditKind where
  | loan | financingAid | other | unknown | disputed
  deriving Repr

def CreditKind.eligible (k : CreditKind) : Guard := match k with
  | .loan | .financingAid => .top
  | .other => .bottom
  | .unknown => gap creditOrderSource "Darlehen oder einschlägige Finanzierungshilfe"
  | .disputed => fact creditOrderSource "Rechtliche Art der Finanzierung ist streitig" .disputed

structure CreditOrder where
  key : SuretyKey
  principal : String
  lender : String
  directed : Occurrence
  actuallyCommissionedThisCreditForTheThirdParty : Evidence := .unknown
  lenderActsInOwnName : Evidence := .unknown
  lenderActsOnOwnAccount : Evidence := .unknown
  deriving Repr

structure CreditGrant where
  debt : PrincipalKey
  lender : String
  orderId : String
  granted : Occurrence
  kind : CreditKind
  thisDebtActuallyAroseFromOrderedFunding : Evidence := .unknown
  grantAfterOrderIfAtSameTime : Evidence := .unknown
  deriving Repr

def CreditOrder.statutorySuretyship (o : CreditOrder) (g : CreditGrant) (asOf : Tick) : Guard := .all [
  .check "Auftraggeber, Beauftragter, dritter Empfänger und die entstandene Hauptschuld sind bestimmt"
    (o.key.identified && o.principal == o.key.surety && o.lender == o.key.forDebt.creditor &&
      o.lender == g.lender && o.key.forDebt == g.debt && o.directed.name == g.orderId),
  o.directed.observed asOf "Tatsächlicher Kreditauftrag" [creditOrderSource],
  g.granted.observed asOf "Tatsächlich auftragsgemäß gewährte Finanzierung" [creditOrderSource],
  followedBy o.directed g.granted g.grantAfterOrderIfAtSameTime creditOrderSource,
  g.kind.eligible,
  fact creditOrderSource "Der konkrete Auftrag bezeichnet die Finanzierung an den genau zugeordneten Dritten"
    o.actuallyCommissionedThisCreditForTheThirdParty,
  fact creditOrderSource "Der Beauftragte vergibt sie rechtlich im eigenen Namen" o.lenderActsInOwnName,
  fact creditOrderSource "Der Beauftragte vergibt sie auf eigene Rechnung" o.lenderActsOnOwnAccount,
  fact creditOrderSource "Die konkrete Verbindlichkeit des Dritten ist aus dieser Finanzierung entstanden"
    g.thisDebtActuallyAroseFromOrderedFunding]

end GermanLegalLean.BGB.SuretyRelease
