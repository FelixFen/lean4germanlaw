import GermanLegalLean.Statutes.BGB.CommunitySoleManagement
import GermanLegalLean.Statutes.BGB.AdultCareDutiesAndWishes

namespace GermanLegalLean.BGB.CommunityTerminationPowers

open FamilySupport CommunitySoleManagement CommunityAssetHoldings
open AdultCareDutiesAndWishes (Matter)
open KinshipAndParentage (Event)

abbrev nonManagerSource := "bgb.1447.1.non-managing-spouse-may-petition-for-termination"
abbrev inabilitySource := "bgb.1447.1.1.future-rights-endangered-by-managers-inability"
abbrev abuseSource := "bgb.1447.1.1.future-rights-endangered-by-abuse-of-management"
abbrev supportSource := "bgb.1447.1.2.future-family-maintenance-endangered-after-breach"
abbrev lossOfAcquisitionsSource := "bgb.1447.1.3.overindebtedness-endangers-non-managers-future-acquisitions"
abbrev careSource := "bgb.1447.1.4.management-within-managers-carer-scope"
abbrev managerSource := "bgb.1448.1.manager-may-petition-where-overindebtedness-is-attributable-internally-to-other"

inductive ThreatKind where
  | inability | abuse
  deriving Repr

def ThreatKind.source : ThreatKind → String
  | .inability => inabilitySource
  | .abuse => abuseSource

structure ManagementThreat where
  caseId : String
  episode : String
  actor : String
  protectedSpouse : String
  right : String
  kind : ThreatKind
  groundEstablished : Evidence := .unknown
  exposesThisSpousesFutureRightsToSubstantialDanger : Evidence := .unknown
  deriving Repr

def ManagementThreat.supports (r : ManagementThreat) (m : SoleManagement) (petition : String) : Guard :=
  let source := r.kind.source
  .all [
    .check "Verwaltungsvorgang, betroffener Ehegatte und dessen künftiges Recht sind dem bezeichneten Antrag zugeordnet"
      (r.caseId == petition && !r.episode.isEmpty && r.actor == m.manager && r.protectedSpouse == m.other && !r.right.isEmpty),
    fact source (match r.kind with
      | .inability => "Der Ehegatte ist zur Verwaltung dieses Gesamtguts unfähig"
      | .abuse => "Der Ehegatte missbraucht sein Recht zur Verwaltung dieses Gesamtguts") r.groundEstablished,
    fact source "Gerade dieser Grund kann die künftigen Rechte des anderen Ehegatten erheblich gefährden"
      r.exposesThisSpousesFutureRightsToSubstantialDanger]

structure MaintenanceThreat where
  caseId : String
  manager : String
  duty : String
  breach : Event
  establishedFamilySupportDuty : Evidence := .unknown
  managerBreachedExactlyThisDuty : Evidence := .unknown
  substantiallyEndangeredFutureMaintenance : Evidence := .unknown
  deriving Repr

def MaintenanceThreat.supportsFor (r : MaintenanceThreat) (c : Community) (obligor petition source subjectLabel actorLabel : String) : Guard :=
  .all [
    .check ("Antrag und Familienunterhaltspflicht betreffen " ++ subjectLabel)
      (r.caseId == petition && r.manager == obligor && !r.duty.isEmpty),
    fact source (actorLabel ++ " war zur konkreten Leistung des Familienunterhalts verpflichtet") r.establishedFamilySupportDuty,
    r.breach.byCutoff source "Die Verletzung eben dieser Pflicht ist zeitlich eingetreten" c.reviewedAt,
    fact source (actorLabel ++ " hat die bezeichnete Verpflichtung verletzt") r.managerBreachedExactlyThisDuty,
    fact source "Für die Zukunft ist eine erhebliche Gefährdung des Familienunterhalts zu besorgen"
      r.substantiallyEndangeredFutureMaintenance]

def MaintenanceThreat.supports (r : MaintenanceThreat) (m : SoleManagement) (petition : String) : Guard :=
  r.supportsFor m.community m.manager petition supportSource "den bezeichneten Verwalter" "Der Verwalter"

structure PoolBalance where
  agreement : String
  asOf : Tick
  poolAssetsCents : Nat
  poolLiabilitiesCents : Nat
  comparableAndCompleteNetInputs : Evidence := .unknown
  deriving Repr

def PoolBalance.shortfall (b : PoolBalance) : Nat := b.poolLiabilitiesCents - b.poolAssetsCents

def PoolBalance.overindebtedFor (b : PoolBalance) (c : Community) (source : String) : Guard :=
  if b.agreement != c.agreement.contract.id || b.asOf != c.reviewedAt then
    gap source "Vermögensbilanz betrifft das bezeichnete Gesamtgut im Zeitpunkt dieser Prüfung"
  else .all [
    fact source "Aktiva und Verbindlichkeiten des konkret geprüften Gesamtguts sind vollständig und rechtlich vergleichbar erfasst"
      b.comparableAndCompleteNetInputs,
    .check ("Die Bilanz weist einen positiven Fehlbetrag von " ++ toString b.shortfall ++ " Cent aus") (0 < b.shortfall)]

def PoolBalance.overindebted (b : PoolBalance) (m : SoleManagement) (source : String) : Guard :=
  b.overindebtedFor m.community source

structure AcquisitionThreat where
  caseId : String
  balance : PoolBalance
  debtor : String
  causalLiabilityCents : Nat
  prospectiveAcquisition : String
  acquiring : String
  linkedLiabilitiesAnalyzed : Evidence := .unknown
  thatShareMateriallyCausesThisOverindebtedness : Evidence := .unknown
  laterAcquisitionSubstantiallyEndangered : Evidence := .unknown
  chargedToDebtorBetweenSpouses : Evidence := .unknown
  otherSpousesAcquisitionQualifiesForThisPetition : Evidence := .unknown
  deriving Repr

def AcquisitionThreat.baseFor (r : AcquisitionThreat) (c : Community) (petition source : String) : Guard :=
  .all [r.balance.overindebtedFor c source,
    .check "Antrag, zugeordneter späterer Erwerb und Verbindlichkeiten innerhalb der Gesamtgutsbilanz sind bezeichnet"
      (r.caseId == petition && !r.prospectiveAcquisition.isEmpty && !r.acquiring.isEmpty &&
        0 < r.causalLiabilityCents && r.causalLiabilityCents ≤ r.balance.poolLiabilitiesCents),
    fact source "Die bezifferten Verbindlichkeiten entstanden in der Person des bezeichneten Ehegatten und sind Teil der Gesamtgutsbilanz"
      r.linkedLiabilitiesAnalyzed,
    fact source "Gerade diese Verbindlichkeiten verursachen die für den Antrag erhebliche Überschuldung"
      r.thatShareMateriallyCausesThisOverindebtedness,
    fact source "Die Höhe dieser Überschuldung gefährdet den rechtlich zugeordneten späteren Erwerb erheblich"
      r.laterAcquisitionSubstantiallyEndangered]

def AcquisitionThreat.base (r : AcquisitionThreat) (m : SoleManagement) (petition source : String) : Guard :=
  r.baseFor m.community petition source

def AcquisitionThreat.forNonManager (r : AcquisitionThreat) (m : SoleManagement) (petition : String) : Guard :=
  .all [r.base m petition lossOfAcquisitionsSource,
    .check "Verbindlichkeiten des Verwalters gefährden einen späteren Erwerb des anderen Ehegatten"
      (r.debtor == m.manager && r.acquiring == m.other)]

def AcquisitionThreat.forManager (r : AcquisitionThreat) (m : SoleManagement) (petition : String) : Guard :=
  .all [r.base m petition managerSource,
    .check "Die Überschuldung geht auf Verbindlichkeiten des anderen Ehegatten zurück" (r.debtor == m.other),
    (if r.acquiring == m.manager then .top
     else if r.acquiring == m.other then
       fact managerSource "Der Erwerb des anderen Ehegatten ist für diesen Antrag des Verwalters nach gesonderter rechtlicher Beurteilung erheblich"
         r.otherSpousesAcquisitionQualifiesForThisPetition
     else .check "Der gefährdete spätere Erwerb ist einem der Ehegatten zugeordnet" false),
    fact managerSource "Gerade die ursächlichen Verbindlichkeiten fallen im Innenverhältnis dem anderen Ehegatten zur Last"
      r.chargedToDebtorBetweenSpouses]

structure ManagementCare where
  petition : String
  matter : Matter
  administrativeScopeForThisCommunity : Evidence := .unknown
  deriving Repr

def ManagementCare.supports (r : ManagementCare) (m : SoleManagement) (petition : String) : Guard :=
  if r.petition != petition || r.matter.context.person != m.manager ||
      r.matter.context.asOf != m.community.reviewedAt then
    gap careSource "Betreuerbestellung und Aufgabenkreis betreffen den Verwalter zu diesem Antrag und Prüfzeitpunkt"
  else .all [r.matter.covered careSource,
    fact careSource "Die Verwaltung genau dieses Gesamtguts gehört zum gerichtlich zugewiesenen Aufgabenkreis"
      r.administrativeScopeForThisCommunity]

structure PetitionReview where
  management : SoleManagement
  applicant : String
  docket : String
  inability : Option ManagementThreat := none
  abuse : Option ManagementThreat := none
  maintenance : Option MaintenanceThreat := none
  indebtedness : Option AcquisitionThreat := none
  care : Option ManagementCare := none
  deriving Repr

def PetitionReview.qualified (r : PetitionReview) (requiredApplicant source : String) : Guard := .all [
  r.management.authority source,
  .check "Antragsgegenstand und hierzu berechtigter Ehegatte sind bezeichnet"
    (!r.docket.isEmpty && r.applicant == requiredApplicant)]

def PetitionReview.managementDanger (r : PetitionReview) (kind : ThreatKind) : Guard :=
  let selected := match kind with | .inability => r.inability | .abuse => r.abuse
  let source := kind.source
  .all [r.qualified r.management.other source,
    match selected with
    | some g =>
      if g.kind.source == source then g.supports r.management r.docket
      else gap source "Die geprüfte Gefährdung ist dem bezeichneten Verwaltungsgrund zugeordnet"
    | none => gap source "Unfähigkeit oder Missbrauch der Gesamtgutsverwaltung ist zur damit verbundenen Gefahr geprüft"]

def PetitionReview.supportDanger (r : PetitionReview) : Guard := .all [r.qualified r.management.other supportSource,
  match r.maintenance with
  | some g => g.supports r.management r.docket
  | none => gap supportSource "Verletzung der Familienunterhaltspflicht und künftige Gefährdung sind geprüft"]

def PetitionReview.nonManagerAcquisitionDanger (r : PetitionReview) : Guard := .all [
  r.qualified r.management.other lossOfAcquisitionsSource,
  match r.indebtedness with
  | some g => g.forNonManager r.management r.docket
  | none => gap lossOfAcquisitionsSource "Überschuldung, Ursachenschulden und gefährdeter späterer Erwerb sind geprüft"]

def PetitionReview.managerAcquisitionDanger (r : PetitionReview) : Guard := .all [r.qualified r.management.manager managerSource,
  match r.indebtedness with
  | some g => g.forManager r.management r.docket
  | none => gap managerSource "Überschuldung, Innenzuordnung der Verbindlichkeiten und gefährdeter späterer Erwerb sind geprüft"]

def PetitionReview.guardianScope (r : PetitionReview) : Guard := .all [r.qualified r.management.other careSource,
  match r.care with
  | some g => g.supports r.management r.docket
  | none => gap careSource "Wirksame Betreuerbestellung und genau zugewiesene Gesamtgutsverwaltung sind geprüft"]

def PetitionReview.nonManagerMayFile (r : PetitionReview) : Guard := .any [
  r.managementDanger .inability,r.managementDanger .abuse,r.supportDanger,r.nonManagerAcquisitionDanger,r.guardianScope]

def PetitionReview.rules (r : PetitionReview) : List (Branch String) :=
  let subject := r.docket ++ " / " ++ r.applicant ++ " / " ++ r.management.community.agreement.contract.id
  let time := some r.management.community.reviewedAt
  let ground (id source outcome : String) (g : Guard) := emit id subject outcome [source] g time
  [ground "nichtverwaltender-ehegatte-kann-aufhebung-beantragen" nonManagerSource
    "Der nicht verwaltende Ehegatte kann auf einen belegten Grund gestützt die Aufhebung der Gütergemeinschaft beantragen."
    r.nonManagerMayFile,
   ground "aufhebungsgrund-unfaehigkeit-des-verwalters" inabilitySource
    "Die Unfähigkeit dieses Verwalters kann die künftigen Rechte des anderen Ehegatten erheblich gefährden."
    (r.managementDanger .inability),
   ground "aufhebungsgrund-missbrauch-der-verwaltung" abuseSource
    "Der Missbrauch des Verwaltungsrechts kann die künftigen Rechte des anderen Ehegatten erheblich gefährden."
    (r.managementDanger .abuse),
   ground "aufhebungsgrund-gefaehrdung-des-familienunterhalts" supportSource
    "Die verletzte Pflicht und die erhebliche künftige Gefährdung des Familienunterhalts tragen die Antragstellung."
    r.supportDanger,
   ground "nichtverwalter-kann-aufhebung-bei-gefaehrdetem-erwerb-beantragen" lossOfAcquisitionsSource
    "Die durch Verbindlichkeiten des Verwalters verursachte Überschuldung gefährdet einen späteren Erwerb des anderen Ehegatten erheblich."
    r.nonManagerAcquisitionDanger,
   ground "aufhebungsgrund-aufgabenkreis-des-betreuers" careSource
    "Die Gesamtgutsverwaltung fällt in den zugeordneten Aufgabenbereich des Betreuers des verwaltenden Ehegatten."
    r.guardianScope,
   ground "verwalter-kann-aufhebung-bei-ueberschuldung-beantragen" managerSource
    "Der Verwalter kann bei der belegten Überschuldung durch im Innenverhältnis dem anderen Ehegatten zur Last fallende Verbindlichkeiten die Aufhebung beantragen."
    r.managerAcquisitionDanger]

end GermanLegalLean.BGB.CommunityTerminationPowers
