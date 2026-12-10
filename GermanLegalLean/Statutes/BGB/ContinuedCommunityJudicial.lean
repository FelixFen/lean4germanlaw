import GermanLegalLean.Statutes.BGB.ContinuedCommunityEnding

namespace GermanLegalLean.BGB.ContinuedCommunityJudicial

open FamilySupport ContinuedCommunityEntry ContinuedCommunityRefusal ContinuedCommunityAssets
open ContinuedCommunitySuccession ContinuedCommunityEnding
open KinshipAndParentage (Event)

abbrev petitionSource := "bgb.1495.1.entitled-descendant-may-petition-against-survivor"
abbrev mismanagementSource := "bgb.1495.1.1.future-rights-endangered-by-incapacity-or-abuse"
abbrev maintenanceSource := "bgb.1495.1.2.maintenance-breach-and-future-material-danger"
abbrev careSource := "bgb.1495.1.3.management-in-assigned-scope-of-survivors-carer"
abbrev forfeitureSource := "bgb.1495.1.4.actual-or-hypothetical-forfeiture-of-parental-custody"
abbrev legalEndSource := "bgb.1496.1.judicial-termination-effective-upon-finality"
abbrev everyoneSource := "bgb.1496.2.termination-applies-to-all-descendants-even-if-one-petitioned"

structure ManagementRiskForClaimant where
  mass : String
  survivor : String
  affectedChild : String
  assessedAt : Tick
  unableToManageThisPool : Evidence := .unknown
  misusesManagementOfThisPool : Evidence := .unknown
  rightsOfThisChildMayBeSubstantiallyEndangered : Evidence := .unknown
  meaningfulConnectionOfDangerToInabilityOrAbuse : Evidence := .unknown
  deriving Repr

structure MaintenanceRiskForClaimant where
  survivor : String
  entitledChild : String
  duty : String
  assessedAt : Tick
  survivorLegallyOwesThisMaintenance : Evidence := .unknown
  survivorHasViolatedThisDuty : Evidence := .unknown
  seriousDangerToFutureMaintenance : Evidence := .unknown
  deriving Repr

structure CareForSurvivor where
  mass : String
  survivor : String
  caregiver : String
  appointmentId : String
  assessedAt : Tick
  actualAppointmentStillApplies : Evidence := .unknown
  scopeReallyCoversThisPoolsAdministration : Evidence := .unknown
  deriving Repr

inductive ParentRightsCase where
  | actualForfeiture (authorityOrOtherLegalGround : String) (forfeitureInThisLegalRelationshipEstablished : Evidence)
  | hypotheticalForfeiture (survivorActuallyHoldsCustody : Evidence)
      (legalTestOfForfeitureWouldBeMetIfCustodyAttached : Evidence)
  | unknown | disputed
  deriving Repr

structure ParentRightsReview where
  survivor : String
  applicant : String
  assessedAt : Tick
  basis : ParentRightsCase
  deriving Repr

structure PetitionReview where
  context : ActiveContinuation
  applicant : ContinuedInterest
  against : String
  assessmentOfRight : Tick
  thisContinuationLegallyActiveAtAssessment : Evidence := .unknown
  management : Option ManagementRiskForClaimant := none
  maintenance : Option MaintenanceRiskForClaimant := none
  care : Option CareForSurvivor := none
  parental : Option ParentRightsReview := none
  deriving Repr

def PetitionReview.activeForPetition (r : PetitionReview) (source : String) : Guard :=
  let claimed := r.thisContinuationLegallyActiveAtAssessment
  let recorded := r.context.continuedPoolStillExistsAtAssessment
  let condition := "Die konkret bezeichnete fortgesetzte Gütergemeinschaft bestand zur maßgeblichen Prüfung der Antragsbefugnis"
  if r.assessmentOfRight != r.context.review.death.assessedAt then fact source condition claimed
  else if claimed == .unknown then fact source condition recorded
  else if recorded == .disputed || (claimed == .yes && recorded == .no) || (claimed == .no && recorded == .yes) then
    fact source "Für dieselbe Beurteilung der Antragsbefugnis sind Bestand und Nichtbestand dieser Fortsetzung widersprüchlich belegt" .disputed
  else fact source condition claimed

def PetitionReview.qualification (r : PetitionReview) (source : String) : Guard :=
  let c := r.context
  .all [c.opened,
    .check "Aufhebungsrecht wird gegen den für genau diese Fortsetzung bezeichneten Überlebenden geprüft"
      (r.against == c.review.death.survivor && r.against != r.applicant.person),
    r.applicant.qualified c r.assessmentOfRight source,
    (match c.review.death.died.time with
    | some began => .check "Die Antragsbefugnis wird für den Zeitraum der tatsächlich begonnenen Fortsetzung geprüft"
      (began ≤ r.assessmentOfRight && r.assessmentOfRight ≤ c.review.death.assessedAt)
    | none => gap source "Eintritt der Fortsetzung und die Beurteilung der Antragsbefugnis sind zeitlich zugeordnet"),
    r.activeForPetition source]

def PetitionReview.managementCause (r : PetitionReview) : Guard :=
  let source := mismanagementSource
  match r.management with
  | some m =>
    if m.mass != r.context.continuedPool || m.survivor != r.against || m.affectedChild != r.applicant.person ||
        m.assessedAt != r.assessmentOfRight then
      gap source "Die Verwaltung und die Gefahrenprognose betreffen den konkreten Antragsteller und dieselbe fortgesetzte Masse"
    else .all [r.qualification source,
      .any [
        fact source "Der Überlebende ist konkret zur Verwaltung dieses Gesamtguts unfähig" m.unableToManageThisPool,
        fact source "Der Überlebende missbraucht sein konkretes Verwaltungsrecht" m.misusesManagementOfThisPool],
      fact source "Die Rechte gerade dieses Abkömmlings können für die Zukunft erheblich gefährdet werden"
        m.rightsOfThisChildMayBeSubstantiallyEndangered,
      fact source "Die konkrete Gefahrenprognose ist durch die beurteilte Unfähigkeit oder den Missbrauch der Verwaltung bedingt"
        m.meaningfulConnectionOfDangerToInabilityOrAbuse]
  | none => gap source "Verwaltungsmaßnahme und zukünftige Gefährdung dieses Antragstellers sind konkret geprüft"

def PetitionReview.maintenanceCause (r : PetitionReview) : Guard :=
  let source := maintenanceSource
  match r.maintenance with
  | some m =>
    if m.survivor != r.against || m.entitledChild != r.applicant.person || m.assessedAt != r.assessmentOfRight || m.duty.isEmpty then
      gap source "Geprüfte Unterhaltspflicht, Verletzung und Zukunftsgefahr betreffen denselben Abkömmling und Zeitpunkt"
    else .all [r.qualification source,
      fact source "Der Überlebende ist gerade diesem Abkömmling zur Leistung des konkret bezeichneten Unterhalts verpflichtet"
        m.survivorLegallyOwesThisMaintenance,
      fact source "Der Überlebende hat diese konkrete Pflicht bereits verletzt" m.survivorHasViolatedThisDuty,
      fact source "Für die Zukunft ist im zugeordneten Fall eine erhebliche Unterhaltsgefährdung zu besorgen"
        m.seriousDangerToFutureMaintenance]
  | none => gap source "Pflicht, bisherige Verletzung und zukünftige Gefährdung des konkreten Anspruchs sind geprüft"

def PetitionReview.careCause (r : PetitionReview) : Guard :=
  let source := careSource
  match r.care with
  | some record =>
    if record.mass != r.context.continuedPool || record.survivor != r.against ||
        record.assessedAt != r.assessmentOfRight || record.caregiver.isEmpty ||
        record.caregiver == r.against || record.appointmentId.isEmpty then
      gap source "Bestellung und Aufgabenkreis gehören zur Betreuung genau des bezeichneten Überlebenden im maßgeblichen Zeitpunkt"
    else .all [r.qualification source,
      fact source "Die individuell bezeichnete wirksame Betreuerbestellung besteht fort" record.actualAppointmentStillApplies,
      fact source "Der Aufgabenkreis dieses Betreuers betrifft die Verwaltung des konkret fortgesetzten Gesamtguts"
        record.scopeReallyCoversThisPoolsAdministration]
  | none => gap source "Die mögliche Betreuung des Überlebenden und der einschlägige Aufgabenkreis sind geprüft"

def PetitionReview.parentalCause (r : PetitionReview) : Guard :=
  let source := forfeitureSource
  match r.parental with
  | some f =>
    if f.survivor != r.against || f.applicant != r.applicant.person || f.assessedAt != r.assessmentOfRight then
      gap source "Die konkret beurteilte elterliche Sorge betrifft den Überlebenden und genau den antragstellenden Abkömmling"
    else .all [r.qualification source,
      match f.basis with
      | .actualForfeiture authority applied => .all [
        .check "Der konkret zugeordnete Entscheidungs- oder sonstige Rechtsgrund der Verwirkung ist bezeichnet" !authority.isEmpty,
        fact source "Der Überlebende hat die elterliche Sorge für diesen Abkömmling tatsächlich verwirkt" applied]
      | .hypotheticalForfeiture actuallyHeld would => .all [
        .deny (fact source "Der Überlebende hatte für diesen Abkömmling die elterliche Sorge inne" actuallyHeld),
        fact source "Der Überlebende hätte die elterliche Sorge für diesen Abkömmling nach konkret geprüftem Maßstab verwirkt" would]
      | .unknown => gap source "Die tatsächliche oder hypothetische Verwirkung gerade dieses Sorgerechts ist rechtlich geprüft"
      | .disputed => fact source "Die tatsächliche oder hypothetische Verwirkung gerade dieses Sorgerechts ist streitig" .disputed]
  | none => gap source "Die mögliche Verwirkung der elterlichen Sorge für genau den Antragsteller ist geprüft"

def PetitionReview.mayApply (r : PetitionReview) : Guard :=
  .all [r.qualification petitionSource,.any [r.managementCause,r.maintenanceCause,r.careCause,r.parentalCause]]

def PetitionReview.rules (r : PetitionReview) : List (Branch String) :=
  let subject := r.context.continuedPool ++ " / " ++ r.applicant.person ++ " / " ++ r.against
  let time := some r.assessmentOfRight
  [emit "konkret-anteilsberechtigter-kann-gerichtliche-aufhebung-beantragen" subject
    "Der konkret anteilsberechtigte Abkömmling kann wegen eines der belegten gesetzlichen Gründe die Aufhebung gegen den Überlebenden beantragen."
    [petitionSource] r.mayApply time,
   emit "aufhebungsgrund-erhebliche-gefaehrdung-konkreter-rechte-durch-verwaltung" subject
    "Der belegte Verwaltungsmissbrauch oder die Unfähigkeit des Überlebenden kann gerade die Rechte des Antragstellers für die Zukunft erheblich gefährden."
    [mismanagementSource] r.managementCause time,
   emit "aufhebungsgrund-verletzung-mit-erheblicher-zukuenftiger-unterhaltsgefahr" subject
    "Die konkrete Verletzung der Unterhaltspflicht und die erhebliche Gefahr für den künftigen Unterhalt sind nachgewiesen."
    [maintenanceSource] r.maintenanceCause time,
   emit "aufhebungsgrund-betreuung-erfasst-verwaltung-des-gesamtguts" subject
    "Die Verwaltung des konkret zugeordneten fortgesetzten Gesamtguts fällt in den wirksamen Aufgabenkreis des Betreuers des Überlebenden."
    [careSource] r.careCause time,
   emit "aufhebungsgrund-tatsaechliche-oder-hypothetische-verwirkung-sorge" subject
    "Der Überlebende hat die konkret geprüfte elterliche Sorge verwirkt oder hätte sie in der gesetzlich bezeichneten Gegenlage verwirkt."
    [forfeitureSource] r.parentalCause time]

structure ActualPetition where
  application : String
  applicant : String
  respondent : String
  court : String
  docket : String
  filed : Event
  legallySubmittedForThisContinuation : Evidence := .unknown
  entitlementFromOtherAssessmentAlsoHeldAtFiling : Evidence := .unknown
  applicationFollowsEntryWithinSameTick : Evidence := .unknown
  deriving Repr

structure CourtTerminationDecision where
  court : String
  docket : String
  order : String
  applicant : String
  application : String
  issued : Event
  finality : Event
  authorityCompetentToIssueOrder : Evidence := .unknown
  conclusivelyOrderedTerminationUnder1495 : Evidence := .unknown
  exactProceduralLinkDespiteTransfer : Evidence := .unknown
  petitionPrecededIssueWithinSameTick : Evidence := .unknown
  deriving Repr

structure JudicialTerminationReview where
  formal : EndContext
  entitlement : PetitionReview
  filed : ActualPetition
  decision : CourtTerminationDecision
  deriving Repr

def JudicialTerminationReview.sameCase (r : JudicialTerminationReview) : Guard :=
  let observed := r.entitlement.context
  let c := r.formal.c
  let application := r.filed
  let order := r.decision
  let source := legalEndSource
  .all [
    .check "Beschluss, gerichtliches Verfahren, Antrag und konkrete fortgesetzte Gütergemeinschaft sind identifiziert"
      (!application.application.isEmpty && !application.court.isEmpty && !application.docket.isEmpty &&
        !order.court.isEmpty && !order.docket.isEmpty && !order.order.isEmpty &&
        observed.continuedPool == c.continuedPool && observed.review.death.former.marriage == c.review.death.former.marriage &&
        observed.review.death.former.agreement.contract.id == c.review.death.former.agreement.contract.id &&
        observed.review.death.died.time == c.review.death.died.time &&
        observed.review.death.whoDied == c.review.death.whoDied && observed.review.death.survivor == c.review.death.survivor &&
        observed.review.death.estateId == c.review.death.estateId &&
        application.applicant == r.entitlement.applicant.person && application.respondent == r.entitlement.against &&
        application.application == order.application && application.applicant == order.applicant),
    (if application.docket == order.docket && application.court == order.court then .top
     else fact source "Antrag und gerichtliche Entscheidung bilden nach der konkret geprüften Überleitung dasselbe Aufhebungsverfahren"
       order.exactProceduralLinkDespiteTransfer),
    fact source "Der Antrag ist in genau diesem Verfahren rechtlich gestellt und betrifft diese konkrete fortgesetzte Gütergemeinschaft"
      application.legallySubmittedForThisContinuation,
    r.entitlement.qualification source,
    match c.review.death.died.time,application.filed.time with
    | some began,some filed => .all [
      (if began == filed then fact source "Der Antrag folgte innerhalb derselben Zeitmarke auf den Eintritt der Fortsetzung"
         application.applicationFollowsEntryWithinSameTick
       else .check "Die Antragsstellung betrifft die bereits durch den ursprünglichen Todesfall eingetretene Fortsetzung" (began < filed)),
      (if filed == r.entitlement.assessmentOfRight then .top
       else fact source "Die konkret geprüfte Stellung als anteilsberechtigter Abkömmling galt auch bei der zeitlich getrennten Antragsstellung"
         application.entitlementFromOtherAssessmentAlsoHeldAtFiling)]
    | _,_ => gap source "Der tatsächliche Antragszeitpunkt und der Eintritt der Fortsetzung sind zeitlich bestimmt"]

def JudicialTerminationReview.ordered (r : JudicialTerminationReview) : Guard :=
  let d := r.formal.c.review.death
  let source := legalEndSource
  let order := r.decision
  .all [
    r.sameCase,
    r.filed.filed.byCutoff source "Der konkret bezeichnete Antrag wurde gestellt" d.assessedAt,
    order.issued.byCutoff source "Das zuständige Gericht hat den konkret bezeichneten Beschluss erlassen" d.assessedAt,
    fact source "Das Gericht war für genau diese Entscheidung zuständig" order.authorityCompetentToIssueOrder,
    fact source "Der gerichtliche Entscheidungsausspruch hebt diese fortgesetzte Gütergemeinschaft nach § 1495 auf"
      order.conclusivelyOrderedTerminationUnder1495,
    match r.filed.filed.time,order.issued.time with
    | some filed,some issued =>
      if filed == issued then fact source "Der konkret zugeordnete Antrag ging innerhalb derselben Zeitmarke vor dem gerichtlichen Erlass ein"
        order.petitionPrecededIssueWithinSameTick
      else .check "Der rechtlich zugeordnete Antrag lag vor Erlass des konkreten Aufhebungsbeschlusses" (filed < issued)
    | _,_ => gap source "Antragsstellung und Beschlusserlass sind rechtlich und zeitlich zugeordnet"]

def JudicialTerminationReview.ends (r : JudicialTerminationReview) : Guard :=
  let a := r.formal
  let source := legalEndSource
  let order := r.decision
  a.checkedAgainstCurrent (.all [
    r.ordered,a.historical source,
    order.finality.byCutoff source "Die konkret ergangene Aufhebungsentscheidung ist zur Bewertung rechtskräftig"
      a.c.review.death.assessedAt,
    match order.issued.time,order.finality.time,a.effectsAt.time with
    | some issued,some final,some effects =>
      .check "Die Beendigung tritt genau mit der Rechtskraft derselben gerichtlichen Entscheidung ein"
        (issued ≤ final && effects == final)
    | _,_,_ => gap source "Erlass, rechtliche Rechtskraft und genauer Beendigungszeitpunkt sind der Entscheidung zugeordnet"]) source

def JudicialTerminationReview.affects (r : JudicialTerminationReview) (other : ContinuedInterest) : Guard :=
  .all [r.ends,
    match r.formal.effectsAt.time with
    | some final => other.qualified r.formal.c final everyoneSource
    | none => gap everyoneSource "Der einzelne betroffene Abkömmling ist im rechtlich maßgeblichen Aufhebungszeitpunkt bestimmt"]

def JudicialTerminationReview.rules (r : JudicialTerminationReview) (other : ContinuedInterest) : List (Branch String) :=
  let c := r.formal.c
  let subject := c.continuedPool ++ " / " ++ r.decision.order
  let time := r.formal.effectsAt.time
  [emit "beschluss-beendet-fortsetzung-erst-mit-rechtskraft" subject
    "Die gerichtliche Aufhebung der fortgesetzten Gütergemeinschaft tritt zum Zeitpunkt der nachgewiesenen Rechtskraft dieser Entscheidung ein."
    [legalEndSource] r.ends time,
   emit "gerichtliche-aufhebung-gilt-fuer-alle-abkoemmlinge" subject
    "Die wirksame gerichtliche Aufhebung gilt für alle in der konkreten Fortsetzung beteiligten Abkömmlinge, auch wenn nur einer den erfolgreichen Antrag stellte."
    [everyoneSource] r.ends time,
   emit "gerichtliche-aufhebung-erfasst-diesen-weiteren-abkoemmling" (subject ++ " / " ++ other.person)
    "Der konkret bezeichnete weitere anteilsberechtigte Abkömmling ist von dieser Aufhebung erfasst."
    [everyoneSource] (r.affects other) time]

end GermanLegalLean.BGB.ContinuedCommunityJudicial
