import GermanLegalLean.Statutes.BGB.CommunityJointManagement
import GermanLegalLean.Statutes.BGB.CommunityConsentProcedure

namespace GermanLegalLean.BGB.CommunityJointApproval

open FamilySupport CommunityAssetHoldings CommunitySoleManagement CommunityJointManagement
open KinshipAndParentage (Event)
open MaritalPropertyAdministration (ProtectedTransaction PriorPermission)
open MaritalPropertyApproval (DemandHistory)
open CommunitySoleApproval (ThirdKnowledge Change SubstituteOrder)

abbrev bindingSource := "bgb.1453.1.1.corresponding-ratification-of-disposition-contract-under-1366-1"
abbrev requestSource := "bgb.1453.1.1.corresponding-demand-and-deadline-under-1366-3"
abbrev refusalSource := "bgb.1453.1.1.corresponding-ineffectiveness-on-refusal-under-1366-4"
abbrev unilateralSource := "bgb.1453.1.1.corresponding-ineffectiveness-of-unilateral-disposition-under-1367"
abbrev withdrawalSource := "bgb.1453.2.1.third-party-may-withdraw-before-ratification"
abbrev knownPoolSource := "bgb.1453.2.2.false-claim-of-consent-despite-known-community"
abbrev knownAbsenceSource := "bgb.1453.2.2.known-lack-of-consent-bars-withdrawal"

structure Disposition where
  management : JointManagement
  transaction : String
  asset : Classification
  actor : String
  other : String
  occurred : Event
  prior : PriorPermission
  actActuallyDisposesOfPoolAsset : Evidence := .unknown
  consentRequiredAfterExaminingApplicableExceptions : Evidence := .unknown
  deriving Repr

/-- The shared notice and demand checks use the party, act and date fields.
    The requirement for consent comes from this jointly managed disposition. -/
def Disposition.procedureKey (r : Disposition) (third : String) : ProtectedTransaction :=
  ⟨r.management.community.marriage,r.transaction,r.actor,r.other,third,r.asset.asset.id,
    r.management.community.reviewedAt,.disposition,.outside,.unknown⟩

def Disposition.needsApproval (r : Disposition) (source : String) : Guard :=
  let g := r.management.community
  if r.occurred.time.isSome && r.occurred.time != some g.reviewedAt then
    .all [fact source "Die zugeordnete Verfügung wurde vorgenommen" r.occurred.occurred,
      gap source "Verwaltungsform und Vermögenszuordnung sind für den tatsächlichen Zeitpunkt der Verfügung festgestellt"]
  else .all [r.management.authority source,
    Classification.inSamePool r.asset g,
    .check "Beide Ehegatten und eine konkrete Verfügung sind bezeichnet"
      (g.marriage.contains r.actor && g.marriage.contains r.other && r.actor != r.other && !r.transaction.isEmpty),
    r.occurred.byCutoff source "Die zugeordnete Verfügung wurde vorgenommen" g.reviewedAt,
    (match r.occurred.time with
    | some actual => .check "Die gemeinschaftliche Verwaltung ist genau zum Zeitpunkt der Verfügung belegt" (actual == g.reviewedAt)
    | none => gap source "Vornahme der Verfügung ist zeitlich zugeordnet"),
    fact source "Das konkret bezeichnete Rechtsgeschäft verfügt über diesen Gegenstand des Gesamtguts"
      r.actActuallyDisposesOfPoolAsset,
    fact source "Nach Prüfung der einschlägigen Einzelbefugnisse war die Einwilligung des anderen Ehegatten für diese Verfügung erforderlich"
      r.consentRequiredAfterExaminingApplicableExceptions,
    .deny (r.prior.covers (r.procedureKey "") source)]

def Disposition.substitutable (r : Disposition) (application : Option JointCourtPetition) (assessment : Tick) : Guard :=
  match application with
  | some court =>
    let a := court.management.community
    let d := r.management.community
    if a.marriage != d.marriage || a.agreement.contract.id != d.agreement.contract.id ||
        a.agreement.begins.time != d.agreement.begins.time ||
        court.action != r.transaction || court.asking != r.actor || court.other != r.other ||
        assessment < a.reviewedAt then
      gap requestSource "Familiengerichtlicher Antrag und Ersatzbefugnis betreffen genau die zustimmungsbedürftige Verfügung"
    else match court.cause with
    | .poolTransaction _ | .personalTransaction .. => court.replacement
    | .poolLitigation _ => gap requestSource "Das gerichtliche Ersetzungsgesuch erfasst rechtlich genau diese Verfügung"
  | none => gap requestSource "Befugnis des Familiengerichts zur Ersetzung für das konkret bezeichnete Geschäft ist geprüft"

structure CourtTransfer where
  petition : String
  order : String
  referringCourt : String
  decidingCourt : String
  effective : Event
  legallyContinuesTheSameReplacementPetition : Evidence := .unknown
  deriving Repr

def CourtTransfer.applies (transfer : CourtTransfer) (court : JointCourtPetition) (order : SubstituteOrder)
    (issued : Tick) : Guard :=
  if transfer.petition != court.petition || transfer.order != order.order ||
      transfer.referringCourt != court.tribunal || transfer.decidingCourt != order.court then
    gap requestSource "Verweisungsbeleg betrifft diesen Antrag und diesen Beschluss des aufnehmenden Gerichts"
  else .all [
    transfer.effective.byCutoff requestSource "Die Verweisung ist vor Erlass des Ersetzungsbeschlusses rechtlich wirksam geworden" issued,
    (match court.filed.time,transfer.effective.time with
    | some filed,some referred =>
      .check "Die Verweisung folgt auf die Antragstellung" (filed ≤ referred)
    | _,_ => gap requestSource "Der Verweisungszeitpunkt ist zur Antragstellung eingeordnet"),
    fact requestSource "Das entscheidende Familiengericht setzt das konkrete Ersetzungsverfahren nach der Verweisung rechtlich fort"
      transfer.legallyContinuesTheSameReplacementPetition]

def Disposition.courtForOrder (r : Disposition) (application : Option JointCourtPetition)
    (transfer : Option CourtTransfer) (assessment : Tick) (order : SubstituteOrder) : Guard :=
  .all [r.substitutable application assessment,
    match application,order.granted.time with
    | some court,some issued => .all [
      court.filed.byCutoff requestSource "Der zugeordnete Ersetzungsantrag war bei Erlass gestellt" issued,
      (match court.filed.time with
      | some filed =>
        if filed == issued then gap requestSource "Antragstellung ging dem Erlass des Beschlusses nachweislich voraus"
        else .check "Der konkret zugeordnete Antrag wurde vor Erlass gestellt" (filed < issued)
      | none => gap requestSource "Antragstellung ist zeitlich dem gerichtlichen Erlass zugeordnet"),
      (if issued < court.management.community.reviewedAt then
        gap requestSource "Die rechtliche Beurteilung der Ersetzungsbefugnis ist dem Zeitpunkt des Beschlusses zugeordnet"
      else .top),
      if order.court == court.tribunal then .top
      else match transfer with
      | some recorded => recorded.applies court order issued
      | none => gap requestSource "Der Antrag wurde dem abweichenden entscheidenden Gericht in demselben Verfahren wirksam zugeordnet"]
    | _,_ => gap requestSource "Antrag, zuständiges Entscheidungsgericht und Erlass sind konkret zugeordnet"]

def jointSources : CommunityConsentProcedure.Sources := {
  binding := bindingSource,
  request := requestSource,
  refusal := refusalSource,
  withdrawal := withdrawalSource,
  knownPool := knownPoolSource,
  knownAbsence := knownAbsenceSource,
  actor := "Der vertragsschließende Ehegatte",
  contractingActor := "der vertragsschließende Ehegatte",
  contractingRecipient := "dem vertragsschließenden Ehegatten",
  earlierDecisionId := "aufforderung-macht-entscheidung-gegenueber-vertragsschliessendem-ehegatten-unwirksam" }

structure DispositionContract where
  disposition : Disposition
  third : String
  assessment : Tick
  contractEstablished : Evidence := .unknown
  demand : DemandHistory
  knowledge : Option ThirdKnowledge := none
  file : List Change := []
  allLegallyRelevantEventsKnown : Evidence := .unknown
  courtApplication : Option JointCourtPetition := none
  courtTransfer : Option CourtTransfer := none
  deriving Repr

def DispositionContract.procedure (r : DispositionContract) : CommunityConsentProcedure.Process :=
  ⟨r.disposition.procedureKey r.third,r.disposition.needsApproval bindingSource,
    r.disposition.courtForOrder r.courtApplication r.courtTransfer r.assessment,
    r.assessment,r.disposition.management.community.agreement.contract.asOf,r.contractEstablished,
    r.demand,r.knowledge,r.file,r.allLegallyRelevantEventsKnown,jointSources⟩

def DispositionContract.rules (r : DispositionContract) : List (Branch String) := r.procedure.rules

structure UnilateralDisposition where
  disposition : Disposition
  legallyUnilateral : Evidence := .unknown
  deriving Repr

def UnilateralDisposition.invalid (r : UnilateralDisposition) : Guard := .all [
  r.disposition.needsApproval unilateralSource,
  fact unilateralSource "Das vorgenommene Verfügungsgeschäft ist rechtlich einseitig" r.legallyUnilateral]

def UnilateralDisposition.rule (r : UnilateralDisposition) : Branch String :=
  emit "einseitige-verfuegung-bei-gemeinsamer-verwaltung-ohne-einwilligung-unwirksam" r.disposition.transaction
    "Die ohne erforderliche Einwilligung vorgenommene einseitige Verfügung über das Gesamtgut ist unwirksam."
    [unilateralSource] r.invalid r.disposition.occurred.time

end GermanLegalLean.BGB.CommunityJointApproval
