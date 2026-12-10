import GermanLegalLean.Statutes.BGB.PartnershipLiquidationBasis

namespace GermanLegalLean.BGB.PartnershipLiquidatorsCourt

open PartnershipFormationAndSeat (Company Ref Location RegisterReview SeatReview)
open PartnershipDissolutionGrounds (GroundEvidence GroundKey)
open PartnershipLiquidationBasis
open PaidBusinessManagement (chronology fact gap ordered)
open PerformanceBreach (Occurrence)
open Obligations (Datum)

abbrev courtAppointSource := "bgb.736a.1.1.court-may-appoint-liquidator-for-good-cause"
abbrev courtRemoveSource := "bgb.736a.1.1.court-may-remove-liquidator-for-good-cause"
abbrev mandatoryCourtSource := "bgb.736a.1.2.contract-cannot-exclude-court-intervention"
abbrev applicantPartnerSource := "bgb.736a.2.1.1.any-partner-may-apply"
abbrev applicantAdminSource := "bgb.736a.2.1.2.appointed-member-insolvency-administrator-may-apply"
abbrev applicantHeirsSource := "bgb.736a.2.1.3.coheirs-common-representative-may-apply"
abbrev applicantCreditorSource := "bgb.736a.2.1.4.private-creditor-who-effected-dissolution-may-apply"
abbrev expensesSource := "bgb.736a.3.1.nonmember-liquidator-may-recover-necessary-expenses"
abbrev paymentSource := "bgb.736a.3.1.nonmember-liquidator-may-claim-payment-for-service"
abbrev feeDeterminationSource := "bgb.736a.3.2.court-sets-expenses-and-payment-if-no-agreement"
abbrev appealSource := "bgb.736a.3.3.remuneration-decision-may-be-appealed"
abbrev legalAppealSource := "bgb.736a.3.3.appeal-on-points-of-law-is-excluded"
abbrev enforcementSource := "bgb.736a.3.4.final-remuneration-decision-enforceable-under-zpo"

def requestSource : OfficeChange → String
  | .appoint => courtAppointSource | .remove => courtRemoveSource

structure CreditorsDissolution where
  cause : GroundKey
  debtorMember : String
  creditor : String
  deriving Repr

def CreditorsDissolution.affectedCreditor (r : CreditorsDissolution) (p : Phase) (person : String) : Guard := .all [
  .check "Privatgläubiger und ehemaliger Schuldner dieser Auflösung sind konkret bestimmt"
    (r.cause == p.key && r.creditor == person && !r.debtorMember.isEmpty && !person.isEmpty),
  match p.dissolution with
  | .additional d => match d.cause with
    | .memberPrivateCreditorTermination member creditor _ => .check "Genau die Kündigung dieses Privatgläubigers ist der wirksame Auflösungsgrund"
        (creditor == person && member == r.debtorMember)
    | _ => .check "Der festgestellte Auflösungsgrund betrifft keine Kündigung dieses Privatgläubigers" false
  | _ => .check "Die tatsächlich geprüfte Auflösung beruht auf einem anderen gesetzlichen Grund" false]

inductive Participant where
  | member (membership : MemberAt)
  | administrator (membership : MemberAt) (role : EstateAuthority)
  | commonHeirsRepresentative (heirs : JointHeirs) (assignment : CommonAppointment)
  | terminatingCreditor (relevant : CreditorsDissolution)
  | unknown | disputed
  deriving Repr

def Participant.clauseSource : Participant → String
  | .member _ => applicantPartnerSource
  | .administrator _ _ => applicantAdminSource
  | .commonHeirsRepresentative _ _ => applicantHeirsSource
  | .terminatingCreditor _ => applicantCreditorSource
  | _ => courtAppointSource

def Participant.qualified (r : Participant) (c : Company) (w : WindingUp) (person : String) (activity : Occurrence)
    (commonAppointmentAlreadyEffectiveAtSharedMarker : Evidence := .unknown) : Guard :=
  match r with
  | .member m => .all [
    .check "Die unmittelbar betroffene Mitgliedschaft gehört genau der beteiligten Person" (m.person == person),
    m.atMarker c activity.atTime applicantPartnerSource]
  | .administrator m a =>
    if a.authorityHolder != person || a.member != m.person || a.control != .administrator then
      gap applicantAdminSource "Verwalterbestellung ist genau der antragstellenden Person und dem betroffenen Gesellschafter zuzuordnen"
    else .all [m.atMarker c activity.atTime applicantAdminSource,a.operatesAt c activity applicantAdminSource,
      chronology applicantAdminSource [w.phase.trigger c,a.opened,a.empowered,activity]]
  | .commonHeirsRepresentative h a => .all [
    .check "Die gemeinsame Bestellung gilt gerade für die auftretende Person und diesen Erbfall"
      (a.representative == person && activity.atTime == w.phase.asOf),
    a.effects h c w,
    chronology applicantHeirsSource [w.phase.trigger c,h.death,a.made,activity],
    (if a.made.atTime == activity.atTime then fact applicantHeirsSource
      "Gemeinsame Bestellung war im tatsächlichen Handlungszeitpunkt bei gleicher Marke wirksam"
        commonAppointmentAlreadyEffectiveAtSharedMarker else .top)]
  | .terminatingCreditor r => r.affectedCreditor w.phase person
  | .unknown => gap courtAppointSource "Im eigenen Recht zum Antrag befugte Person"
  | .disputed => fact courtAppointSource "Rolle der konkret antragstellenden Person ist streitig" .disputed

structure JudicialApplication where
  winding : WindingUp
  act : OfficeChange
  candidate : String
  petition : String
  applicant : String
  standing : Participant
  filed : Occurrence
  court : String
  districtSeat : Location
  seat : SeatReview
  register : RegisterReview
  reallyReceivedAndProcedurallyValid : Evidence := .unknown
  courtCompetentForThisDistrictAndRequest : Evidence := .unknown
  particularImportantReason : String
  importantReasonSupportsThisMeasure : Evidence := .unknown
  commonAppointmentAlreadyEffectiveAtSharedMarker : Evidence := .unknown
  candidateAlreadyHoldsTheReviewedOffice : Evidence := .unknown
  deriving Repr

private def recordedEntryEvent (r : RegisterReview) (c : Company) : List Occurrence := match r with
  | .entered entry => if entry.ref == c.formation.ref && entry.register == .society then [entry.entered] else []
  | _ => []

def JudicialApplication.standingEstablished (r : JudicialApplication) (c : Company) : Guard := .all [
  r.winding.ordinaryLiquidation c,
  .check "Dieses Begehren ist der konkreten Person und Bewertungsmarke zugeordnet"
    (!r.applicant.isEmpty && !r.petition.isEmpty && !r.filed.name.isEmpty && r.filed.atTime == r.winding.phase.asOf),
  r.filed.observed c.formation.asOf "Der auf diese Liquidation bezogene Antrag ist tatsächlich gestellt" [r.standing.clauseSource],
  r.standing.qualified c r.winding r.applicant r.filed r.commonAppointmentAlreadyEffectiveAtSharedMarker]

def JudicialApplication.mayAct (r : JudicialApplication) (c : Company) : Guard :=
  let s := requestSource r.act
  let dates := chronology s ([c.formation.founded,r.winding.phase.trigger c,r.filed] ++
    recordedEntryEvent r.register c ++ recordedEntryEvent r.seat.registration c)
  if !dates.established then dates
  else .all [r.standingEstablished c,
    r.register.activeAt c.formation .society r.filed.atTime s,
    .check "Gericht, konkrete Amtsmaßnahme, betroffene Person und Anlass sind bezeichnet"
      (!r.court.isEmpty && !r.candidate.isEmpty && !r.particularImportantReason.isEmpty),
    r.seat.withSeat c r.filed.atTime (fun seat => .check "Das angerufene Gericht ist dem tatsächlich maßgeblichen Sitz zugeordnet" (seat == r.districtSeat)),
    fact s "Gerade dieses Gericht ist für den Sitzbezirk und für die konkrete Maßnahme zuständig" r.courtCompetentForThisDistrictAndRequest,
    fact s "Bezeichneter Antrag ist bei diesem Gericht wirksam zugegangen und verfahrensrechtlich zulässig" r.reallyReceivedAndProcedurallyValid,
    (match r.act with
    | .appoint => .top
    | .remove => fact s "Die betroffene Person übt das konkret zu entziehende Liquidatorenamt tatsächlich aus"
        r.candidateAlreadyHoldsTheReviewedOffice),
    fact s "Der wichtige Grund rechtfertigt diese ganz konkrete Berufung oder Abberufung" r.importantReasonSupportsThisMeasure]

structure JudicialOrder where
  dissolution : GroundKey
  petition : String
  court : String
  candidate : String
  act : OfficeChange
  orderId : String
  tookEffect : Occurrence
  legallyOperative : Evidence := .unknown
  effectFollowsPetitionAtSharedMarker : Evidence := .unknown
  deriving Repr

def JudicialOrder.effective (o : JudicialOrder) (r : JudicialApplication) (c : Company) (atTime : Tick) : Guard :=
  let s := requestSource o.act
  let dates := chronology s ([c.formation.founded,r.winding.phase.trigger c,r.filed,o.tookEffect] ++
    recordedEntryEvent r.register c ++ recordedEntryEvent r.seat.registration c)
  if !dates.established then dates
  else .all [
    r.mayAct c,
    .check "Die wirksame Entscheidung betrifft exakt den Antrag und die darin bezeichnete Amtsmaßnahme"
      (o.dissolution == r.winding.phase.key && o.petition == r.petition && o.court == r.court && o.candidate == r.candidate &&
        o.act == r.act && !o.orderId.isEmpty && !o.tookEffect.name.isEmpty && atTime ≤ c.formation.asOf),
    o.tookEffect.observed atTime "Die gerichtliche Entscheidung ist im bewerteten Zeitpunkt tatsächlich rechtlich wirksam geworden" [s],
    ordered s "Die gerichtliche Entscheidung folgt auf den konkret zugeordneten Antrag" r.filed o.tookEffect o.effectFollowsPetitionAtSharedMarker,
    fact s "Der individuell bestimmte gerichtliche Ausspruch ist für das Liquidatorenamt rechtlich wirksam" o.legallyOperative]

structure CourtExclusion where
  dissolution : GroundKey
  clause : String
  agreed : Occurrence
  actuallyExcludesThisStatutoryReach : Evidence := .unknown
  deriving Repr

def CourtExclusion.invalid (x : CourtExclusion) (c : Company) (p : Phase) : Guard := .all [
  p.applies c mandatoryCourtSource,
  .check "Ausschließende Klausel betrifft die eindeutig zugeordnete Gesellschaft" (x.dissolution == p.key && !x.clause.isEmpty && !x.agreed.name.isEmpty),
  x.agreed.observed p.asOf "Die bezeichnete Ausschlussklausel ist tatsächlich vereinbart" [mandatoryCourtSource],
  chronology mandatoryCourtSource [c.formation.founded,p.trigger c,x.agreed],
  fact mandatoryCourtSource "Die Klausel soll gerade die gesetzliche gerichtliche Berufung oder Abberufung durch den Berechtigten ausschließen"
    x.actuallyExcludesThisStatutoryReach]

inductive CompensationReading where | wordingAnyNonmember | legislativeCourtAppointment
  deriving Repr

inductive ServiceAppointment where
  | court (request : JudicialApplication) (order : JudicialOrder)
  | privateChoice (winding : WindingUp) (seat : Selection)
  | unknown | disputed
  deriving Repr

inductive RemunerationItem where | expenses | fee
  deriving BEq, Repr

def RemunerationItem.source : RemunerationItem → String
  | .expenses => expensesSource | .fee => paymentSource

structure RemunerationClaim where
  dissolution : GroundKey
  claimant : String
  role : ServiceAppointment
  reviewedAt : Tick
  duringService : MemberAt
  service : Occurrence
  item : RemunerationItem
  position : String
  necessaryOrCompensableUnderThisOffice : Evidence := .unknown
  stillEntitledToPaymentForThisItem : Evidence := .unknown
  officeAlreadyEffectiveAtSharedMarker : Evidence := .unknown
  officeHeldWhenServicePerformed : Evidence := .unknown
  deriving Repr

def RemunerationClaim.withAppointment (r : RemunerationClaim) (c : Company) (reading : CompensationReading) : Guard :=
  let s := r.item.source
  match r.role with
  | .court request order => .all [
    .check "Gerichtliche Berufung gehört exakt zu diesem Amt" (order.dissolution == r.dissolution && order.candidate == r.claimant && order.act == .appoint),
    order.effective request c r.service.atTime,
    chronology s [request.filed,order.tookEffect,r.service],
    (if order.tookEffect.atTime == r.service.atTime then fact s "Die gerichtliche Berufung war bei gemeinsamem Marker schon wirksam"
      r.officeAlreadyEffectiveAtSharedMarker else .top)]
  | .privateChoice winding seat =>
    let privateAppointment := Guard.all [
      .check "Private Berufung ist dem tatsächlich erbrachten Dienst zugeordnet" (seat.dissolution == r.dissolution && seat.person == r.claimant &&
        winding.phase.asOf == r.service.atTime),
      seat.appoints winding c,
      chronology s [winding.phase.trigger c,seat.decided,r.service],
      (if seat.decided.atTime == r.service.atTime then fact s "Die private Berufung war bei gleichem Marker schon wirksam"
        r.officeAlreadyEffectiveAtSharedMarker else .top)]
    match reading with
    | .wordingAnyNonmember => .all [privateAppointment,
      fact s "Die Wortlaut-Lesart erfasst für diese Frage auch wirksam privat berufene Nichtgesellschafter" .yes]
    | .legislativeCourtAppointment => .all [privateAppointment,
      .deny (fact s "Die Lesart nach BT-Drs. 19/27635 S. 185 erfasst hier nur die gerichtliche Berufung" .yes)]
  | .unknown => gap s "Art und Wirksamkeit der konkret ausgeübten Liquidatorenbestellung"
  | .disputed => fact s "Art und Wirksamkeit der konkret ausgeübten Liquidatorenbestellung sind streitig" .disputed

def RemunerationClaim.owed (r : RemunerationClaim) (c : Company) (reading : CompensationReading) : Guard :=
  let s := r.item.source
  let membership := r.duringService.atMarker c r.service.atTime s
  if r.duringService.person != r.claimant || r.duringService.company != c.formation.ref || r.duringService.assessedAt != r.service.atTime then
    gap s "Einzelne Stellung als Liquidator außerhalb der Gesellschaft ist im Leistungszeitpunkt zu prüfen"
  else .all [r.withAppointment c reading,
    .check "Tatsächlicher Aufwand oder Tätigkeit der konkret bezeichneten Person sind zugeordnet"
      (r.dissolution.company == c.formation.ref && !r.claimant.isEmpty && !r.position.isEmpty && !r.service.name.isEmpty && r.reviewedAt ≤ c.formation.asOf),
    r.service.observed r.reviewedAt "Die konkret abgerechnete Tätigkeit oder Aufwendung wurde tatsächlich erbracht" [s],
    .deny membership,
    fact s "Die konkret begründete Liquidatorenstellung bestand während der fraglichen Tätigkeit oder Aufwendung"
      r.officeHeldWhenServicePerformed,
    fact s (match r.item with
      | .expenses => "Genau dieser tatsächlich erbrachte Aufwand war für die konkrete Liquidatorentätigkeit erforderlich"
      | .fee => "Diese tatsächlich erbrachte Tätigkeit fällt rechtlich in den konkret vergütungspflichtigen Tätigkeitsbereich")
        r.necessaryOrCompensableUnderThisOffice,
    fact s "Die aktuell beanspruchte konkrete Position ist noch in dieser Reichweite geschuldet" r.stillEntitledToPaymentForThisItem]

structure FeeDispute where
  dissolution : GroundKey
  claimant : String
  item : RemunerationItem
  invoicePosition : String
  noAgreementOnThisAmount : Evidence := .unknown
  deriving Repr

def FeeDispute.mayBeSetByCourt (d : FeeDispute) (r : RemunerationClaim) (c : Company) (reading : CompensationReading) : Guard := .all [
  r.owed c reading,
  .check "Fehlende Einigung betrifft den inhaltlich genau bezeichneten Anspruch dieses Liquidators"
    (d.dissolution == r.dissolution && d.claimant == r.claimant && d.item == r.item && d.invoicePosition == r.position),
  fact feeDeterminationSource "Die Gesellschaft und dieser Liquidator haben sich über diese konkrete Berechnung nicht geeinigt"
    d.noAgreementOnThisAmount]

structure FeeDecision where
  dissolution : GroundKey
  claimant : String
  item : RemunerationItem
  position : String
  proceeding : String
  issued : Occurrence
  awardedCents : Datum Nat
  actualCourtDetermination : Evidence := .unknown
  finalForThisPosition : Evidence := .unknown
  decisionAfterServiceAtSharedMarker : Evidence := .unknown
  deriving Repr

def FeeDecision.checked (j : FeeDecision) (r : RemunerationClaim) (c : Company) (atTime : Tick) (source : String) : Guard := .all [
  .check "Gerichtliche Entscheidung betrifft die wirkliche Kostenposition des Liquidators"
    (r.dissolution.company == c.formation.ref && j.dissolution == r.dissolution && j.claimant == r.claimant && j.item == r.item && j.position == r.position &&
      !j.proceeding.isEmpty && !j.issued.name.isEmpty && atTime ≤ c.formation.asOf),
  j.issued.observed atTime "Tatsächliche gerichtliche Festsetzung zu dieser Position ist nachgewiesen" [source],
  chronology source [c.formation.founded,r.service,j.issued],
  ordered source "Die verfahrensgegenständliche Entscheidung folgt auf die konkrete Tätigkeit oder Aufwendung"
    r.service j.issued j.decisionAfterServiceAtSharedMarker,
  fact source "Gerichtlich festgesetzt wurden Auslagen oder Vergütung nach § 736a Abs. 3 Satz 2 für genau diesen Anspruch"
    j.actualCourtDetermination]

def FeeDecision.appealable (j : FeeDecision) (r : RemunerationClaim) (c : Company) (atTime : Tick) : Guard :=
  j.checked r c atTime appealSource

def FeeDecision.blocksLegalAppeal (j : FeeDecision) (r : RemunerationClaim) (c : Company) (atTime : Tick) : Guard :=
  j.checked r c atTime legalAppealSource

def FeeDecision.withEnforceableTitle (j : FeeDecision) (r : RemunerationClaim) (c : Company) (atTime : Tick)
    (next : Nat → Guard) : Guard := .all [j.checked r c atTime enforcementSource,
  fact enforcementSource "Die gerichtliche Entscheidung ist für gerade diese Position bereits rechtskräftig" j.finalForThisPosition,
  j.awardedCents.checked "Individuell rechtskräftig festgesetzte und hinreichend bestimmte Geldposition" [enforcementSource] fun cents =>
    .all [.check "Der Titel spricht für diese Position einen positiven Leistungsbetrag zu" (0 < cents),next cents]]

end GermanLegalLean.BGB.PartnershipLiquidatorsCourt
