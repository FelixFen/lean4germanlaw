import GermanLegalLean.Statutes.BGB.MarriageContractEffects
import GermanLegalLean.Statutes.BGB.MaritalPropertyAdministration

namespace GermanLegalLean.BGB.ElectiveAccruedGains

open FamilySupport MarriageContractEffects
open MarriageImpediments (Key)
open KinshipAndParentage (Event)
open MaritalPropertyAdministration (InvalidDispositionClaim TransactionKind)
open MarriageContractEffects (ProtectedSituation)

abbrev agreementSource := "bgb.1519.1.electing-spouses-use-the-specified-german-french-agreement"
abbrev litigationSource := "bgb.1519.2.corresponding-litigation-right-under-section-1368"
abbrev defenseSource := "bgb.1519.3.section-1412-does-not-apply-to-the-elected-regime"

inductive SelectedRegime where
  | germanFrenchElectiveAccruedGains
  | differentMatrimonialRegime | unknown | disputed
  deriving Repr

inductive ElectionPeriod where
  | activeFromThrough (first last : Tick) (theLegallyReviewedSelectionAppliesThroughout : Evidence)
  | knownInactiveAt (time : Tick) (definitivelyNotInForceAtThisTime : Evidence)
  | unknown | disputed
  deriving Repr

def ElectionPeriod.activeAt (p : ElectionPeriod) (atTime : Tick) : Guard :=
  match p with
  | .activeFromThrough first last examined =>
    if first ≤ atTime && atTime ≤ last then fact agreementSource "Dieselbe rechtlich geprüfte Wahl gilt während des konkret bestätigten Zeitraums" examined
    else gap agreementSource "Der geprüfte Zeitpunkt wird von dem belegten Geltungszeitraum dieser konkreten Wahl erfasst"
  | .knownInactiveAt date examined =>
    if date == atTime && examined == .yes then .bottom
    else if date == atTime && examined == .disputed then fact agreementSource "Der Fortbestand der Wahl zu dieser Zeit ist streitig" .disputed
    else gap agreementSource "Der rechtliche Fortbestand der Wahl ist zum untersuchten Zeitpunkt geprüft"
  | .unknown => gap agreementSource "Der Geltungszeitraum des gewählten Güterstands ist zugeordnet geprüft"
  | .disputed => fact agreementSource "Der Geltungszeitraum des gewählten Güterstands ist streitig" .disputed

structure Election where
  contract : OperativeAgreement
  selectingClause : String
  regime : SelectedRegime
  bothLegallySelectedThisTreatyRegimeInTheIdentifiedClause : Evidence := .unknown
  treatyConditionsForThisElectionLegallyReviewed : Evidence := .unknown
  validity : ElectionPeriod := .unknown
  deriving Repr

def Election.elected (r : Election) (atTime : Tick) : Guard := .all [r.contract.applies atTime agreementSource,
  .check "Der Ehevertrag bezeichnet seine konkrete Wahlklausel" !r.selectingClause.isEmpty,
  (match r.regime with
   | .germanFrenchElectiveAccruedGains => .top
   | .differentMatrimonialRegime => .bottom
   | .unknown => gap agreementSource "Die rechtliche Güterstandswahl ist aus dem konkreten Ehevertrag ermittelt"
   | .disputed => fact agreementSource "Die konkrete Güterstandswahl ist streitig" .disputed),
  fact agreementSource "Beide Ehegatten haben in diesem Vertrag gerade den durch das deutsch-französische Abkommen geregelten Wahlgüterstand gewählt"
    r.bothLegallySelectedThisTreatyRegimeInTheIdentifiedClause,
  fact agreementSource "Die für diese konkrete Güterstandswahl gegebenenfalls maßgeblichen Voraussetzungen des Abkommens sind zugeordnet geprüft"
    r.treatyConditionsForThisElectionLegallyReviewed,
  r.validity.activeAt atTime]

structure ActRequiringConsent where
  marriage : Key
  contract : String
  disposition : String
  asset : String
  actingSpouse : String
  otherSpouse : String
  third : String
  kind : MaritalPropertyAdministration.TransactionKind
  performedAt : Event
  examinedAt : Tick
  belongsToTheActingSpousesProperty : Evidence := .unknown
  consentLegallyRequiredForThisActUnderTreaty : Evidence := .unknown
  dispositionLegallyInvalidWhenReviewed : Evidence := .unknown
  sameElectionControlledAtPerformance : Evidence := .unknown
  deriving Repr

def ActRequiringConsent.bound (a : ActRequiringConsent) (r : Election) : Guard :=
  let c := r.contract.contract
  if a.marriage != c.marriage || a.contract != c.id then
    gap litigationSource "Die konkret betroffene Verfügung gehört zum Wahlgüterstand aus genau diesem Ehevertrag"
  else .all [
    .check "Die verfügende und andere Eheperson, die außenstehende Drittperson, das Vermögen und die Verfügung sind konkret bezeichnet"
      (a.marriage.contains a.actingSpouse && a.marriage.contains a.otherSpouse && a.actingSpouse != a.otherSpouse &&
        !a.marriage.contains a.third && !a.third.isEmpty && !a.asset.isEmpty && !a.disposition.isEmpty &&
        (a.kind == .disposition || a.kind == .disposeForExistingObligation)),
    a.performedAt.byCutoff litigationSource "Die konkrete Verfügung wurde bis zur Prüfung tatsächlich vorgenommen" a.examinedAt,
    (match a.performedAt.time with
     | some acted => .all [r.elected acted,
       fact litigationSource "Die in dieser Akte betrachtete Wahl-Zugewinngemeinschaft galt bei Vornahme der Verfügung"
         a.sameElectionControlledAtPerformance]
     | none => gap litigationSource "Vornahme und der für diesen Zeitpunkt tatsächlich geltende Ehegüterstand sind zugeordnet"),
    fact litigationSource "Das konkret betroffene Vermögen gehört rechtlich dem verfügenden Ehegatten" a.belongsToTheActingSpousesProperty,
    fact litigationSource "Die Zustimmung ist für genau diese Verfügung nach dem einschlägigen Abkommensmaßstab rechtlich erforderlich"
      a.consentLegallyRequiredForThisActUnderTreaty]

def ActRequiringConsent.otherSpouseMayAssert (a : ActRequiringConsent) (r : Election) (s : InvalidDispositionClaim) : Guard := .all [
  a.bound r,
  .check "Die Geltendmachung betrifft denselben anderen Ehegatten gegen genau den beteiligten Dritten und die bezeichnete Verfügung"
    (s.marriage == a.marriage && s.affectedAct == a.disposition && s.claimant == a.otherSpouse && s.defendant == a.third && !s.remedy.isEmpty),
  fact litigationSource "Die erforderliche Zustimmung zu genau dieser Verfügung fehlt bei Geltendmachung weiterhin"
    s.requiredConsentStillAbsentWhenJudiciallyAsserted,
  fact litigationSource "Die konkrete Verfügung ist bei der geprüften Geltendmachung rechtlich unwirksam" a.dispositionLegallyInvalidWhenReviewed,
  fact litigationSource "Das konkret bezeichnete Recht des Ehegatten ergibt sich aus der Unwirksamkeit genau dieser Verfügung"
    s.rightsAriseFromInvalidityOfThisDisposition]

structure ThirdEffectQuestion where
  marriage : Key
  agreement : String
  matter : ProtectedSituation
  assessedAt : Tick
  actuallyConcernsThisChosenMatrimonialRegime : Evidence := .unknown
  legallyGoverningTimeInTheSpecificLitigation : Option Tick := none
  theGoverningTimeInThisLitigationIsLegallyAssigned : Evidence := .unknown
  rulingFollowedPendingMatterWithinSameTick : Evidence := .unknown
  finalityFollowedRulingWithinSameTick : Evidence := .unknown
  deriving Repr

private def ordered (earlier later : Event) (within : Evidence) (label : String) : Guard :=
  match earlier.time,later.time with
  | some first,some second =>
    if first == second then fact defenseSource label within
    else if first < second then .top
    else if earlier.occurred == .yes && later.occurred == .yes then
      fact defenseSource ("Die bestätigten Ereignisse widersprechen sich in ihrer Reihenfolge. " ++ label) .disputed
    else gap defenseSource label
  | _,_ => gap defenseSource label

def ThirdEffectQuestion.excludesSection1412 (q : ThirdEffectQuestion) (r : Election) : Guard :=
  let c := r.contract.contract
  if q.marriage != c.marriage || q.agreement != c.id then gap defenseSource "Drittfrage und Wahlgüterstand betreffen denselben Ehevertrag"
  else .all [fact defenseSource "Die konkret bezeichnete Einwendung gegenüber dem Dritten betrifft die Wahl-Zugewinngemeinschaft" q.actuallyConcernsThisChosenMatrimonialRegime,
    .check "Der selbständig zu prüfende Drittvorgang ist konkret bezeichnet" !q.matter.id.isEmpty,
    q.matter.start.byCutoff defenseSource "Der für diesen Drittvorgang geprüfte Zeitpunkt ist dokumentiert" q.assessedAt,
    (match q.matter with
     | .transaction _ acted between => .all [
       fact defenseSource "Das konkret geprüfte Rechtsgeschäft betrifft einen Ehegatten und einen Dritten" between,
       match acted.time with
       | some atTime => r.elected atTime
       | none => gap defenseSource "Der gewählte Güterstand ist dem Zeitpunkt des konkret geprüften Rechtsgeschäfts zugeordnet"]
     | .judgment _ docket pending decided final between => .all [
       .check "Das konkret geprüfte Urteil und Verfahren haben eine bezeichnete Akte" !docket.isEmpty,
       decided.byCutoff defenseSource "Das konkret geprüfte Urteil ist ergangen" q.assessedAt,
       final.byCutoff defenseSource "Das Urteil im konkret geprüften Drittvorgang ist rechtskräftig" q.assessedAt,
       ordered pending decided q.rulingFollowedPendingMatterWithinSameTick "Das Urteil folgte auf den Eintritt der Rechtshängigkeit",
       ordered decided final q.finalityFollowedRulingWithinSameTick "Die Rechtskraft folgte auf das konkret bezeichnete Urteil",
       fact defenseSource "Der Rechtsstreit betraf den konkret bezeichneten Ehegatten und Dritten" between,
       fact defenseSource "Der Zeitpunkt des im Rechtsstreit rechtlich maßgeblichen Wahlgüterstands ist für diese konkrete Frage geklärt"
         q.theGoverningTimeInThisLitigationIsLegallyAssigned,
       match q.legallyGoverningTimeInTheSpecificLitigation with
       | some decided => .all [.check "Der maßgebliche Rechtsstand im konkreten Streit liegt spätestens bei Bewertung" (decided ≤ q.assessedAt),r.elected decided]
       | none => gap defenseSource "Der im konkreten Rechtsstreit rechtlich maßgebliche Zeitpunkt des Güterstands ist bestimmt"])]

def Election.rule (r : Election) (atTime : Tick) : Branch String :=
  emit "wahlgueterstand-verweist-auf-deutsch-franzoesisches-abkommen" r.contract.contract.id
    "Für den wirksam gewählten Güterstand gilt nach dem BGB das bezeichnete deutsch-französische Abkommen vom 4. Februar 2010. Die Voraussetzungen seiner einzelnen Rechtsfolgen sind eigenständig zu prüfen."
    [agreementSource] (r.elected atTime) (some atTime)

def ActRequiringConsent.rule (a : ActRequiringConsent) (r : Election) (c : InvalidDispositionClaim) : Branch String :=
  emit "anderer-ehegatte-kann-recht-aus-unwirksamer-verfuegung-geltend-machen" (a.disposition ++ " / " ++ c.remedy)
    "Der andere Ehegatte kann das konkret aus der Unwirksamkeit folgende Recht gerichtlich gegen den beteiligten Dritten geltend machen."
    [litigationSource,MaritalPropertyAdministration.sueSource] (a.otherSpouseMayAssert r c) (some a.examinedAt)

def ThirdEffectQuestion.rule (q : ThirdEffectQuestion) (r : Election) : Branch String :=
  let legallyRelevant := match q.matter with
    | .transaction .. => q.matter.start.time
    | .judgment .. => q.legallyGoverningTimeInTheSpecificLitigation
  emit "1412-gilt-fuer-diesen-drittvorgang-des-wahlgueterstands-nicht" q.matter.id
    "§ 1412 BGB findet auf den konkret zugeordneten Drittvorgang der Wahl-Zugewinngemeinschaft keine Anwendung. Die tatsächlichen Drittwirkungen sind nach den anwendbaren Vorschriften eigenständig zu beurteilen."
    [defenseSource] (q.excludesSection1412 r) legallyRelevant

end GermanLegalLean.BGB.ElectiveAccruedGains
