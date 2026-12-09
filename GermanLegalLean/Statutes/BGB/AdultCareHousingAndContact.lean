import GermanLegalLean.Statutes.BGB.AdultCareDutiesAndWishes
import GermanLegalLean.Statutes.BGB.Capacity

namespace GermanLegalLean.BGB.AdultCareHousingAndContact

open AdultCareAppointment (Area CaseEvent CaseRef ExpressArea sameCase)
open AdultCareDutiesAndWishes
open KinshipAndParentage (Event)

private def relinquishmentId := "bgb.1833.1.1.own-housing-and-respect-for-wishes"
private def dangerId := "bgb.1833.1.2.housing-finance-and-home-care-dangers"
private def intendedNoticeId := "bgb.1833.2.1.notice-of-intended-housing-relinquishment"
private def otherNoticeId := "bgb.1833.2.2.notice-of-anticipated-loss-for-other-reasons"
private def approvalId := "bgb.1833.3.1.approval-for-home-transactions"
private def noticeToEndLeaseId := "bgb.1833.3.1.1.termination-of-lease"
private def leaseSettlementId := "bgb.1833.3.1.2.declaration-to-end-lease-by-agreement"
private def letHousingId := "bgb.1833.3.1.3.letting-occupied-housing"
private def landDispositionId := "bgb.1833.3.1.4.land-disposition-tied-to-relinquishment"
private def procedureId := "bgb.1833.3.2.corresponding-approval-procedure"
private def contactsId := "bgb.1834.1.1.contacts-with-effect-against-third-parties"
private def residenceId := "bgb.1834.2.1.determine-residence-and-demand-return"
private def disputeId := "bgb.1834.3.1.court-decision-on-application"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]
private def gap (source label : String) : Guard := fact source label .unknown
private def completeEvidence (value : Evidence) : Evidence := if value == .no then .unknown else value
private def atClosedRecord (g : Guard) (complete : Evidence) (label : String) : Guard :=
  if g.established || complete == .yes then g
  else .any [g, fact procedureId label (completeEvidence complete)]
private def before (source label : String) (a b : Option Tick) (strict : Bool := true) : Guard :=
  match a, b with
  | some x, some y =>
    if strict && x == y then gap source (label ++ " · Reihenfolge an derselben Zeitmarke")
    else .check label (if strict then x < y else x ≤ y)
  | _, _ => gap source label

private def branch (subject id : String) (sources : List String) (outcome : String) (g : Guard)
    (eventAt : Option Tick := none) : Branch String :=
  ⟨"adult-care-housing-contact-" ++ id, sources, subject, outcome, g, if g.established then eventAt else none⟩

structure HousingRef where
  docket : String
  resident : String
  home : String
  matter : String
  deriving BEq, Repr

def HousingRef.context (f : HousingRef) (time : Tick) : CaseRef := ⟨f.docket, f.resident, time⟩

structure HousingStatus where
  reference : HousingRef
  time : Tick
  independentlyUsedForOwnLiving : Evidence := .unknown
  involvesRelinquishingOwnHousing : Evidence := .unknown
  representativeWouldAct : Evidence := .unknown
  deriving Repr

def HousingStatus.ownUse (f : HousingStatus) (source : String) : Guard := .all [(f.reference.context f.time).identified,
  .check "Wohnraum und konkrete Angelegenheit sind eigenständig bezeichnet" (!f.reference.home.isEmpty && !f.reference.matter.isEmpty),
  fact source "Dieser Wohnraum dient im geprüften Rechtsverhältnis der betreuten Person selbst zum Wohnen" f.independentlyUsedForOwnLiving]

def HousingStatus.exactMatter (f : HousingStatus) (m : Matter) (source : String) : Guard :=
  if m.context == f.reference.context f.time && m.question == f.reference.matter then m.covered source
  else gap source "Amts- und Aufgabenbereichsbeleg gehört zu genau diesem Wohnraum, Vorgang und Zeitpunkt"

structure HousingDanger where
  reference : HousingRef
  time : Tick
  resourcesExhausted : Evidence := .unknown
  housingFinancingImpossible : Evidence := .unknown
  allAmbulatoryServicesConsidered : Evidence := .unknown
  seriousHealthDangerDespiteSupport : Evidence := .unknown
  deriving Repr

def HousingDanger.attached (f : HousingDanger) (s : HousingStatus) : Guard :=
  if f.reference == s.reference && f.time == s.time then s.ownUse dangerId
  else gap dangerId "Gefahrenbewertung ist diesem selbst genutzten Wohnraum und genau dieser Entscheidung zugeordnet"

def HousingDanger.financial (f : HousingDanger) (s : HousingStatus) : Guard := .all [f.attached s,
  fact dangerId "Alle zur Verfügung stehenden Ressourcen des Betreuten wurden ausgeschöpft" f.resourcesExhausted,
  fact dangerId "Finanzierung genau dieses Wohnraums bleibt gleichwohl unmöglich" f.housingFinancingImpossible]

def HousingDanger.health (f : HousingDanger) (s : HousingStatus) : Guard := .all [f.attached s,
  fact dangerId "Alle ambulanten Dienste werden für die häusliche Versorgung umfassend zu Hilfe genommen oder entsprechend prognostisch berücksichtigt"
    f.allAmbulatoryServicesConsidered,
  fact dangerId "Auch dann würde die häusliche Versorgung zu einer erheblichen gesundheitlichen Gefährdung führen"
    f.seriousHealthDangerDespiteSupport]

private def disjoinEvidence (ordinary : Evidence) (housing : Guard) : Evidence :=
  let g := Guard.any [Guard.fact "Anderer konkret festgestellter Gefährdungsgrund" ordinary, housing]
  if g.established then .yes
  else if g.established false then .no
  else if g.gaps.any (·.evidence == .disputed) then .disputed
  else .unknown

inductive RelinquishmentMode where
  | legalRepresentation
  | factualActionByCaretaker (qualifiedForThisMatter : Evidence)
  | supportedOwnAction | independentThirdPartyAction | unknown | disputed
  deriving Repr

structure Relinquishment where
  status : HousingStatus
  will : Wishes.Review
  danger : HousingDanger
  mode : RelinquishmentMode := .unknown
  deriving Repr

def Relinquishment.byCaretaker (f : Relinquishment) : Guard :=
  match f.mode with
  | .legalRepresentation =>
    fact relinquishmentId "Betreuer handelt bei der Wohnraumaufgabe rechtsgeschäftlich stellvertretend" f.status.representativeWouldAct
  | .factualActionByCaretaker belongs =>
    fact relinquishmentId "Der Betreuer gibt den Wohnraum im Aufgabenkreis durch die konkret bezeichnete tatsächliche Handlung auf" belongs
  | .supportedOwnAction | .independentThirdPartyAction =>
    if f.status.representativeWouldAct == .yes then
      fact relinquishmentId "Die Angabe eines fremden Handelnden widerspricht dem belegten Vertreterhandeln zu diesem Vorgang" .disputed
    else fact relinquishmentId "Die konkret bezeichnete Aufgabe des Wohnraums geht vom Betreuer aus" .no
  | .unknown => gap relinquishmentId "Tatsächliche oder rechtsgeschäftliche Handlung des Betreuers zur Wohnraumaufgabe ist geklärt"
  | .disputed => fact relinquishmentId "Zurechnung der Wohnraumaufgabe zum Betreuer ist streitig" .disputed

def Relinquishment.governed (f : Relinquishment) : Guard := .all [f.status.ownUse relinquishmentId,
  f.status.exactMatter f.will.matter relinquishmentId,
  fact relinquishmentId "Geprüfter Vorgang führt zum Verlust selbst genutzten Wohnraums" f.status.involvesRelinquishingOwnHousing,
  f.byCaretaker]

def Relinquishment.wishesForHousing (f : Relinquishment) : Wishes.Review :=
  match f.will.wishes with
  | .declared w =>
    if w.position == .opposesQuestion then { f.will with exceptions := {
      f.will.exceptions with
      substantialRiskToAssets := disjoinEvidence f.will.exceptions.substantialRiskToAssets (f.danger.financial f.status),
      substantialRiskToPerson := disjoinEvidence f.will.exceptions.substantialRiskToPerson (f.danger.health f.status) } }
    else f.will
  | _ => f.will

def Relinquishment.supportedByWill (f : Relinquishment) : Guard := .all [f.governed,
  let will := f.wishesForHousing
  .any [will.followableWishSupports, will.presumedWillSupports]]

def Relinquishment.findings (f : Relinquishment) : List (Branch String) :=
  let home := f.status.reference.home
  [branch home "relinquishment-follows-controlling-will" [relinquishmentId, dangerId]
    "Das konkret geprüfte Handeln des Betreuers zur Wohnraumaufgabe entspricht dem nach § 1821 maßgeblichen Willen."
    f.supportedByWill,
   branch home "financial-threat-to-continuing-housing" [dangerId]
    "Fortsetzung der Selbstnutzung führt zum ausdrücklich bezeichneten finanziellen Gefährdungstatbestand."
    (f.danger.financial f.status),
   branch home "health-threat-to-continuing-housing" [dangerId]
    "Die häusliche Versorgung erfüllt trotz Berücksichtigung der ambulanten Dienste den bezeichneten Gefährdungstatbestand."
    (f.danger.health f.status)]

inductive NoticeReason where
  | intendedByCaretaker (intention : CaseEvent)
  | expectedForOtherReason (assessment : CaseEvent) (legallyExpected : Evidence)
  | unknown | disputed
  deriving Repr

def NoticeReason.source : NoticeReason → String
  | .expectedForOtherReason .. => otherNoticeId
  | _ => intendedNoticeId

def NoticeReason.record : NoticeReason → Option CaseEvent
  | .intendedByCaretaker e | .expectedForOtherReason e _ => some e
  | _ => none

structure HousingNotice where
  status : HousingStatus
  matter : Matter
  court : String
  reason : NoticeReason
  notice : CaseEvent := {}
  reasonsDisclosed : Evidence := .unknown
  residentsViewDisclosed : Evidence := .unknown
  meansOfResponseDisclosed : Evidence := .unknown
  prompt : Evidence := .unknown
  existingApprovalApplicationIncludesSameInformation : Evidence := .unknown
  deriving Repr

def HousingNotice.owed (f : HousingNotice) : Guard :=
  let source := f.reason.source
  let h := f.status
  .all [h.ownUse source, h.exactMatter f.matter source,
    match f.reason with
    | .intendedByCaretaker e => .all [
      f.matter.carerEvent e source "Der Betreuer beabsichtigt genau diese Wohnraumaufgabe",
      fact source "Beabsichtigte eigene Maßnahme führt zur Aufgabe dieses Wohnraums" h.involvesRelinquishingOwnHousing]
    | .expectedForOtherReason e legal => .all [
      f.matter.carerEvent e source "Drohender Verlust aus anderem Rechtsgrund wurde für diesen Wohnraum festgestellt",
      fact source "Aus einem anderen rechtlich eingeordneten Grund ist in diesem Fall mit der Wohnraumaufgabe zu rechnen" legal]
    | .unknown => gap source "Eigene Absicht oder anderweitig erwarteter Wohnraumverlust ist festgestellt"
    | .disputed => fact source "Anlass der Anzeige ist streitig" .disputed]

def HousingNotice.filed (f : HousingNotice) : Guard :=
  let source := f.reason.source
  .all [f.owed,
    f.matter.carerAct f.notice f.court source "Der zugeordnete Vorgang wurde dem zuständigen Betreuungsgericht angezeigt",
    before source "Anzeige liegt frühestens beim bezeichneten Anlass" (f.reason.record.bind (·.event.time)) f.notice.event.time false,
    fact source "Mitteilung ist für genau diesen Anlass rechtlich unverzüglich" f.prompt,
    match f.reason with
    | .intendedByCaretaker _ => .any [
      .all [fact source "Gründe der beabsichtigten Wohnraumaufgabe sind mitgeteilt" f.reasonsDisclosed,
        fact source "Die Sichtweise des Betreuten ist mitgeteilt" f.residentsViewDisclosed],
      fact source "Ein dem Gericht zugegangener Genehmigungsantrag enthält Gründe und Sichtweise zu genau derselben Aufgabe"
        f.existingApprovalApplicationIncludesSameInformation]
    | .expectedForOtherReason .. => fact source "Beabsichtigte Reaktion des Betreuers ist in der Mitteilung dokumentiert" f.meansOfResponseDisclosed
    | _ => .bottom]

def HousingNotice.findings (f : HousingNotice) : List (Branch String) :=
  let source := f.reason.source
  let subject := f.status.reference.home
  [branch subject "notice-to-court-owed" [source] "Die konkret zugeordnete Wohnraumsache ist dem Gericht unverzüglich anzuzeigen."
    f.owed (f.reason.record.bind (·.event.time)),
   branch subject "notice-with-required-contents" [source] "Die Anzeige an das Gericht ist mit den für ihren Anlass erforderlichen Informationen und unverzüglich erfolgt."
    f.filed f.notice.event.time]

inductive DealKind where
  | tenantTerminatesLease
  | declarationToEndLeaseByAgreement
  | letsHousing
  | disposesLandOrLandRight
  | other | unknown | disputed
  deriving BEq, Repr

def DealKind.source : DealKind → String
  | .tenantTerminatesLease => noticeToEndLeaseId
  | .declarationToEndLeaseByAgreement => leaseSettlementId
  | .letsHousing => letHousingId
  | .disposesLandOrLandRight => landDispositionId
  | _ => approvalId

inductive LegalForm where
  | contract | unilateralPrivate | unilateralCourtOrAgency | unknown | disputed
  deriving BEq, Repr

def LegalForm.is (actual expected : LegalForm) : Guard := fact procedureId "Rechtsgeschäft wurde dem konkret geprüften gesetzlichen Verfahrensweg zugeordnet"
  (match actual with | .unknown => .unknown | .disputed => .disputed | x => if x == expected then .yes else .no)

structure DealRef where
  home : HousingRef
  id : String
  declaration : String
  counterparty : String
  time : Tick
  deriving BEq, Repr

structure Deal where
  status : HousingStatus
  matterAtAct : Matter
  reference : DealRef
  kind : DealKind
  legalForm : LegalForm
  performed : CaseEvent := {}
  atAssessment : Tick
  legalClassificationVerified : Evidence := .unknown
  affectsExactlyThisHome : Evidence := .unknown
  disposesOfLandOrLandRightFound : Evidence := .unknown
  deriving Repr

def Deal.courtCase (f : Deal) : CaseRef := f.reference.home.context f.atAssessment

def Deal.requiresApproval (f : Deal) : Guard := .all [f.status.ownUse approvalId,
  f.status.exactMatter f.matterAtAct approvalId,
  .check "Das geprüfte Geschäft gehört genau zu Wohnung, Akte und Zeitpunkt" (f.reference.home == f.status.reference &&
    f.reference.time == f.status.time && f.reference.time ≤ f.atAssessment && !f.reference.id.isEmpty && !f.reference.declaration.isEmpty),
  fact approvalId "Das Geschäft betrifft genau diesen selbst genutzten Wohnraum" f.affectsExactlyThisHome,
  fact approvalId "Der Betreuer handelt in genau diesem Geschäft gesetzlich stellvertretend" f.status.representativeWouldAct,
  fact f.kind.source "Art und Bezug des Geschäfts sind rechtlich eingeordnet" f.legalClassificationVerified,
  match f.kind with
  | .tenantTerminatesLease | .declarationToEndLeaseByAgreement | .letsHousing => .top
  | .disposesLandOrLandRight => .all [fact landDispositionId "Verfügung über Grundstück oder ein zugeordnetes Recht am Grundstück"
      f.disposesOfLandOrLandRightFound,
    fact landDispositionId "Die Verfügung ist mit der Aufgabe genau dieses selbst genutzten Wohnraums verbunden"
      f.status.involvesRelinquishingOwnHousing]
  | .other => .bottom
  | .unknown => gap approvalId "Geschäftsart im Tatbestand der Genehmigungsnorm ist bestimmt"
  | .disputed => fact approvalId "Geschäftsart im Tatbestand der Genehmigungsnorm ist streitig" .disputed]

def Deal.recorded (f : Deal) : Guard := .all [f.requiresApproval,
  f.performed.forSubject f.courtCase f.matterAtAct.office.order.holder f.reference.declaration procedureId
    "Die belegt zugeordnete Erklärung des Betreuers wurde im geprüften Geschäft tatsächlich abgegeben" f.atAssessment,
  .check "Amtsbefund und Abgabezeitpunkt gehören genau zum festgestellten Rechtsgeschäft"
    (f.performed.event.time == some f.reference.time)]

inductive CourtDecisionKind where
  | approves | refuses
  deriving BEq, Repr

structure CourtDecision where
  reference : DealRef
  court : String
  order : String
  kind : CourtDecisionKind
  issued : CaseEvent := {}
  declaredToCarer : CaseEvent := {}
  namedRecipientAtDeclaration : String
  recipientWasAuthorizedAtDeclaration : Evidence := .unknown
  becameFinal : CaseEvent := {}
  deriving Repr

def CourtDecision.operative (f : CourtDecision) (d : Deal) : Guard :=
  if f.reference != d.reference then gap procedureId "Gerichtlicher Beschluss betrifft genau dieses Geschäft und diese Erklärung"
  else .all [
    f.issued.forSubject d.courtCase f.court f.order procedureId "Beschluss über Genehmigung oder Versagung ist erlassen" d.atAssessment,
    f.declaredToCarer.forSubject d.courtCase f.court f.order procedureId "Gericht hat genau diesen Beschluss dem Betreuer gegenüber erklärt" d.atAssessment,
    f.declaredToCarer.forRecipient f.namedRecipientAtDeclaration procedureId,
    fact procedureId "Erklärungsempfänger war bei Erklärung der Gerichtsentscheidung für dieses Geschäft zuständiger Betreuer"
      f.recipientWasAuthorizedAtDeclaration,
    before procedureId "Bekanntgabe liegt bei oder nach Erlass des identischen Beschlusses"
      f.issued.event.time f.declaredToCarer.event.time false,
    f.becameFinal.forSubject d.courtCase f.court f.order procedureId "Rechtskraft desselben Beschlusses ist festgestellt" d.atAssessment,
    before procedureId "Rechtskraft desselben Beschlusses liegt bei oder nach wirksamer Bekanntgabe"
      f.declaredToCarer.event.time f.becameFinal.event.time false]

structure RequestPeriod where
  reference : DealRef
  request : CaseEvent := {}
  receivingCarer : String
  validRequestToThisCareOfTheMatter : Evidence := .unknown
  firstTimeAfterTwoMonths : Option Tick := none
  periodLegallyDetermined : Evidence := .unknown
  deriving Repr

def RequestPeriod.recorded (f : RequestPeriod) (d : Deal) : Guard :=
  if f.reference != d.reference then gap procedureId "Mitteilungsverlangen betrifft genau dieses Geschäft"
  else .all [f.request.forSubject d.courtCase d.reference.counterparty d.reference.id procedureId
      "Aufforderung zur Mitteilung ist für dieses Geschäft zugegangen" d.atAssessment,
    f.request.forRecipient f.receivingCarer procedureId,
    fact procedureId "Aufforderung erreichte in der maßgeblichen Rechtslage den hierfür zuständigen Betreuer" f.validRequestToThisCareOfTheMatter,
    before procedureId "Aufforderung ging nach Abschluss des konkreten Vertrags zu" (some d.reference.time) f.request.event.time]

def RequestPeriod.boundary (f : RequestPeriod) (d : Deal) : Guard := .all [f.recorded d,
  fact procedureId "Erste Zeitmarke nach Ablauf des zweiten Monats ist für diesen Zugang rechtlich bestimmt" f.periodLegallyDetermined,
  before procedureId "Rechtlich bestimmte Fristgrenze liegt nach dem Zugang der Aufforderung" f.request.event.time f.firstTimeAfterTwoMonths]

structure DecisionCommunication where
  reference : DealRef
  order : String
  kind : CourtDecisionKind
  communicated : CaseEvent := {}
  communicatingCarerAuthorized : Evidence := .unknown
  deriving Repr

def DecisionCommunication.received (f : DecisionCommunication) (d : Deal) (o : CourtDecision) : Guard :=
  if f.reference != d.reference || f.order != o.order || f.kind != o.kind then
    gap procedureId "Mitteilung betrifft genau dieses Geschäft, dieselbe Genehmigungsentscheidung und dieselbe Entscheidungsrichtung"
  else .all [o.operative d,
    f.communicated.forSubject d.courtCase f.communicated.actor d.reference.id procedureId
      "Mitteilung der zugeordneten gerichtlichen Entscheidung ist dem anderen Teil zugegangen" d.atAssessment,
    f.communicated.forRecipient d.reference.counterparty procedureId,
    fact procedureId "Mitteilende Person war bei dieser Mitteilung für das Geschäft wirksam als Betreuer zuständig"
      f.communicatingCarerAuthorized,
    before procedureId "Mitteilung liegt bei oder nach Rechtskraft des konkreten Gerichtsbeschlusses"
      o.becameFinal.event.time f.communicated.event.time false]

structure OwnApproval where
  reference : DealRef
  guardianshipEnded : CaseEvent := {}
  legallyEndedForThisMatter : Evidence := .unknown
  approvedPersonally : CaseEvent := {}
  personalApprovalLegallyEffective : Evidence := .unknown
  deriving Repr

def OwnApproval.effective (f : OwnApproval) (d : Deal) : Guard :=
  if f.reference != d.reference then gap procedureId "Eigene Genehmigung und Ende der Betreuung betreffen genau dieses frühere Geschäft"
  else .all [LegalForm.is d.legalForm .contract,
    f.guardianshipEnded.forSubject d.courtCase f.guardianshipEnded.actor d.reference.id procedureId
      "Aufhebung oder Beendigung der Betreuung ist für die Angelegenheit belegt" d.atAssessment,
    fact procedureId "Für das konkrete Geschäft ist Betreuung rechtlich beendet oder aufgehoben" f.legallyEndedForThisMatter,
    f.approvedPersonally.forSubject d.courtCase d.reference.home.resident d.reference.id procedureId
      "Betreuter hat das konkrete frühere Geschäft persönlich genehmigt" d.atAssessment,
    fact procedureId "Die persönliche Erklärung erfüllt die Voraussetzungen der eigenen Genehmigung vor Prüfung des gesetzlichen Fristablaufs"
      f.personalApprovalLegallyEffective,
    before procedureId "Geschäft liegt vor Beendigung der Betreuung" (some d.reference.time) f.guardianshipEnded.event.time,
    before procedureId "Persönliche Genehmigung liegt bei oder nach Beendigung" f.guardianshipEnded.event.time f.approvedPersonally.event.time false]

structure RejectionReview where
  legallySufficientApprovalPresented : Evidence := .unknown
  rejection : CaseEvent := {}
  rejectionBecauseOfMissingPresentation : Evidence := .unknown
  prompt : Evidence := .unknown
  deriving Repr

structure ApprovalHistory where
  deal : Deal
  courtDecision : Option CourtDecision := none
  courtDossierComplete : Evidence := .unknown
  request : Option RequestPeriod := none
  requestDossierComplete : Evidence := .unknown
  communication : Option DecisionCommunication := none
  communicationDossierComplete : Evidence := .unknown
  personallyApproved : Option OwnApproval := none
  personalDossierComplete : Evidence := .unknown
  falselyAssertedApproval : Evidence := .unknown
  counterpartyKnewOfMissingApprovalAtConclusion : Evidence := .unknown
  rejection : Option RejectionReview := none
  rejectionDossierComplete : Evidence := .unknown
  proceedingsStarted : CaseEvent := {}
  proceedingsStillOpen : Evidence := .unknown
  legallyApplicableDeadlineExists : Evidence := .unknown
  deriving Repr

def ApprovalHistory.priorApproval (f : ApprovalHistory) : Guard :=
  match f.courtDecision with
  | some o =>
    if o.reference != f.deal.reference then gap procedureId "Vorherige Genehmigung ist für das genau zugeordnete Geschäft geprüft"
    else atClosedRecord (.all [o.operative f.deal,
      .check "Gerichtliche Entscheidung ist eine Genehmigung" (o.kind == .approves),
      before procedureId "Gerichtliche Genehmigung war vor der konkreten Erklärung wirksam"
        o.becameFinal.event.time (some f.deal.reference.time)]) f.courtDossierComplete
      "Es ist geprüft, ob ein weiterer Beschluss die konkrete Erklärung schon vorher genehmigte"
  | none => fact procedureId "Vorherige gerichtliche Genehmigung liegt vor" (absentEvidence f.courtDossierComplete)

def ApprovalHistory.requestRecorded (f : ApprovalHistory) : Guard :=
  match f.request with
  | some q => q.recorded f.deal
  | none => fact procedureId "Wirksame Aufforderung zur Mitteilung der Gerichtsentscheidung ist zugegangen" (absentEvidence f.requestDossierComplete)

def ApprovalHistory.receiptOfDecision (f : ApprovalHistory) (direction : CourtDecisionKind) : Guard :=
  match f.courtDecision, f.communication with
  | some o, some n => .all [n.received f.deal o, .check "Mitteilung bezieht sich auf die rechtlich geprüfte Entscheidungsrichtung" (n.kind == direction),
    before procedureId "Mitteilung der nachträglichen Entscheidung erfolgte nach Vertragsschluss" (some f.deal.reference.time) n.communicated.event.time]
  | _, _ => fact procedureId "Die passende gerichtliche Entscheidung wurde dem anderen Teil wirksam mitgeteilt"
      (absentEvidence f.communicationDossierComplete)

def ApprovalHistory.ownEffective (f : ApprovalHistory) : Guard :=
  match f.personallyApproved with
  | some personal => personal.effective f.deal
  | none => fact procedureId "Eine nach Beendigung der Betreuung rechtlich wirksame eigene Genehmigung ist erfolgt"
      (absentEvidence f.personalDossierComplete)

def ApprovalHistory.beforeBoundary (f : ApprovalHistory) (whenAt : Option Tick) : Guard :=
  match f.request with
  | some q => .any [
    .all [q.recorded f.deal, before procedureId "Die Genehmigung war schon vor der konkreten Aufforderung wirksam"
      whenAt q.request.event.time],
    .all [q.boundary f.deal,
      match whenAt, q.firstTimeAfterTwoMonths with
      | some atTime, some cutoff => .check "Genehmigung liegt vor der ersten Zeitmarke nach Ablauf der Zweimonatsfrist"
          (atTime < cutoff)
      | _, _ => gap procedureId "Zeit der Genehmigung oder fristgebundener Mitteilung und rechtlich bestimmte Fristgrenze sind festgestellt"]]
  | none => gap procedureId "Mitteilungsaufforderung und rechtlich bestimmte Fristgrenze liegen vor"

def ApprovalHistory.courtApprovedInTime (f : ApprovalHistory) : Guard := .all [f.receiptOfDecision .approves,
  .any [.deny f.requestRecorded,
    f.beforeBoundary (f.communication.bind (·.communicated.event.time))]]

def ApprovalHistory.personalApprovedInTime (f : ApprovalHistory) : Guard :=
  let personalAt := f.personallyApproved.bind (·.approvedPersonally.event.time)
  .all [f.ownEffective, .any [.deny f.requestRecorded, f.beforeBoundary personalAt],
    .any [.deny (f.receiptOfDecision .refuses),
      .all [f.receiptOfDecision .refuses, before procedureId "Wirksame eigene Genehmigung liegt vor mitgeteilter gerichtlicher Versagung"
        personalAt (f.communication.bind (·.communicated.event.time))]]]

def ApprovalHistory.contractAwaited (f : ApprovalHistory) : Guard := .all [f.deal.recorded,
  LegalForm.is f.deal.legalForm .contract, .deny f.priorApproval]

def ApprovalHistory.refusalBySilence (f : ApprovalHistory) : Guard := .all [f.contractAwaited,
  match f.request with
  | some q => .all [q.boundary f.deal, before procedureId "Gesetzliche Mitteilungsfrist ist abgelaufen" q.firstTimeAfterTwoMonths
      (some f.deal.atAssessment) false]
  | none => f.requestRecorded,
  .deny f.courtApprovedInTime, .deny f.personalApprovedInTime]

def ApprovalHistory.contractApproved (f : ApprovalHistory) : Guard := .all [f.contractAwaited,
  .any [f.courtApprovedInTime, f.personalApprovedInTime]]

def ApprovalHistory.contractMayBeRevoked (f : ApprovalHistory) : Guard := .all [f.contractAwaited,
  fact procedureId "Betreuer behauptete gegenüber dem anderen Teil wahrheitswidrig die gerichtliche Genehmigung" f.falselyAssertedApproval,
  .deny (fact procedureId "Der andere Teil kannte das Fehlen der Genehmigung beim Vertragsschluss"
    f.counterpartyKnewOfMissingApprovalAtConclusion),
  .deny f.contractApproved, .deny f.refusalBySilence, .deny (f.receiptOfDecision .refuses)]

def ApprovalHistory.privateUnilateralVoid (f : ApprovalHistory) : Guard := .all [f.deal.recorded,
  LegalForm.is f.deal.legalForm .unilateralPrivate, .deny f.priorApproval]

def ApprovalHistory.rejectedDespiteApproval (f : ApprovalHistory) : Guard := .all [f.deal.recorded,
  LegalForm.is f.deal.legalForm .unilateralPrivate, f.priorApproval,
  match f.rejection with
  | none => fact procedureId "Rechtlich erhebliche Zurückweisung der genehmigten Erklärung liegt vor"
      (absentEvidence f.rejectionDossierComplete)
  | some r => .all [.deny (fact procedureId "Erforderliche Genehmigung wurde dem anderen vorgelegt" r.legallySufficientApprovalPresented),
    r.rejection.forSubject f.deal.courtCase f.deal.reference.counterparty f.deal.reference.declaration procedureId
      "Die andere Seite hat die konkrete Erklärung zurückgewiesen" f.deal.atAssessment,
    r.rejection.forRecipient f.deal.matterAtAct.office.order.holder procedureId,
    before procedureId "Zurückweisung folgt der Abgabe der genau zugeordneten Erklärung"
      (some f.deal.reference.time) r.rejection.event.time,
    fact procedureId "Zurückweisung wurde gerade wegen fehlender Vorlage erklärt" r.rejectionBecauseOfMissingPresentation,
    fact procedureId "Zurückweisung dieser Erklärung erfolgte unverzüglich" r.prompt]]

def ApprovalHistory.privateApprovalSuffices (f : ApprovalHistory) : Guard := .all [f.deal.recorded,
  LegalForm.is f.deal.legalForm .unilateralPrivate, f.priorApproval, .deny f.rejectedDespiteApproval]

def ApprovalHistory.unilateralAuthorityRoute (f : ApprovalHistory) : Guard := .all [f.deal.recorded,
  LegalForm.is f.deal.legalForm .unilateralCourtOrAgency, .deny f.priorApproval]

def ApprovalHistory.subsequentAuthorityDecision (f : ApprovalHistory) (direction : CourtDecisionKind) : Guard := .all [
  f.unilateralAuthorityRoute,
  match f.courtDecision with
  | some o => .all [o.operative f.deal,
    .check "Entscheidung entspricht der im Verfahrenszweig geprüften Richtung" (o.kind == direction),
    before procedureId "Rechtskraft des Genehmigungsbeschlusses ist erst nach genau dieser Erklärung eingetreten"
      (some f.deal.reference.time) o.becameFinal.event.time]
  | none => fact procedureId "Rechtskräftige Entscheidung im zugeordneten Genehmigungsverfahren ist vorhanden"
      (absentEvidence f.courtDossierComplete)]

def ApprovalHistory.authorityDeadlineSuspended (f : ApprovalHistory) : Guard := .all [f.unilateralAuthorityRoute,
  fact procedureId "Für das genau bezeichnete Rechtsgeschäft gibt es eine einschlägige gesetzliche Frist" f.legallyApplicableDeadlineExists,
  f.proceedingsStarted.forSubject f.deal.courtCase f.proceedingsStarted.actor f.deal.reference.id procedureId
    "Genehmigungsverfahren für die konkrete Erklärung ist rechtlich eingeleitet" f.deal.atAssessment,
  before procedureId "Beginn des Genehmigungsverfahrens liegt beim oder nach dem zugeordneten Rechtsgeschäft"
    (some f.deal.reference.time) f.proceedingsStarted.event.time false,
  fact procedureId "Das konkrete Genehmigungsverfahren dauert für die im Fall geprüfte Hemmung an" f.proceedingsStillOpen,
  .deny (.any [f.subsequentAuthorityDecision .approves, f.subsequentAuthorityDecision .refuses])]

def ApprovalHistory.findings (f : ApprovalHistory) : List (Branch String) :=
  let home := f.deal.reference.home.home
  let outcome := fun id text g t => branch home id [procedureId] text g t
  [branch home "approval-required-for-specific-disposition" [approvalId, f.deal.kind.source]
    "Für genau dieses auf den selbst genutzten Wohnraum bezogene Geschäft ist Gerichtsgenehmigung erforderlich."
    f.deal.requiresApproval,
   outcome "court-decision-to-authorized-carer" "Das Gericht hat die rechtskräftige Entscheidung zum bezeichneten Geschäft dem hierfür zuständigen Betreuer gegenüber erklärt."
    (match f.courtDecision with | some d => d.operative f.deal | none => gap procedureId "Gerichtsentscheidung ist im Ausgangsakt belegt")
    (f.courtDecision.bind (·.becameFinal.event.time)),
   outcome "contract-approval-condition" "Der ohne vorherige Genehmigung abgeschlossene Vertrag ist vom gesetzlichen nachträglichen Genehmigungsweg abhängig."
    f.contractAwaited f.deal.performed.event.time,
   outcome "contract-approval-effective" "Die Nachgenehmigung ist dem anderen Teil fristgemäß mitgeteilt oder wirksam persönlich ersetzt worden."
    f.contractApproved none,
   outcome "contract-approval-fictitiously-refused" "Die Genehmigung gilt wegen fehlender fristgerechter Mitteilung der Genehmigung als verweigert."
    f.refusalBySilence (f.request.bind (·.firstTimeAfterTwoMonths)),
   outcome "refusal-communicated-to-other-party" "Die Versagung der Genehmigung ist dem anderen Teil durch den zuständigen Betreuer mitgeteilt."
    (.all [f.contractAwaited, f.receiptOfDecision .refuses]) (f.communication.bind (·.communicated.event.time)),
   outcome "counterparty-may-withdraw" "Bei wahrheitswidriger Behauptung der gerichtlichen Genehmigung ist der andere Teil im geprüften Zeitraum zum Widerruf berechtigt."
    f.contractMayBeRevoked none,
   outcome "unilateral-private-without-prior-consent" "Das private einseitige Geschäft ist wegen fehlender erforderlicher gerichtlicher Vorabgenehmigung unwirksam."
    f.privateUnilateralVoid f.deal.performed.event.time,
   outcome "unilateral-private-rejected-for-no-presentation" "Die private einseitige Erklärung ist wegen unverzüglicher Zurückweisung gerade infolge fehlender Vorlage unwirksam."
    f.rejectedDespiteApproval (f.rejection.bind (·.rejection.event.time)),
   outcome "prior-approval-suffices-for-private-unilateral-act" "Die rechtzeitig genehmigte einseitige Erklärung ist im geprüften Genehmigungsumfang wirksam."
    f.privateApprovalSuffices f.deal.performed.event.time,
   outcome "unilateral-before-authority-without-prior-consent" "Für die Erklärung gegenüber Gericht oder Behörde eröffnet sich der gesetzliche nachträgliche Genehmigungsweg."
    f.unilateralAuthorityRoute f.deal.performed.event.time,
   outcome "unilateral-before-authority-effect-after-finality" "Die Erklärung gegenüber Gericht oder Behörde wird mit Rechtskraft der ihr zugeordneten nachträglichen Genehmigung wirksam."
    (f.subsequentAuthorityDecision .approves) (f.courtDecision.bind (·.becameFinal.event.time)),
   outcome "authority-procedure-statutory-expiry-suspended" "Ablauf der einschlägigen gesetzlichen Frist ist im geprüften Zeitraum des Genehmigungsverfahrens gehemmt."
    f.authorityDeadlineSuspended f.proceedingsStarted.event.time,
   outcome "court-owes-communication-of-final-outcome" "Nach Rechtskraft hat das Betreuungsgericht die Erteilung oder Versagung der Genehmigung der konkret zuständigen Stelle mitzuteilen."
    (.any [f.subsequentAuthorityDecision .approves, f.subsequentAuthorityDecision .refuses]) (f.courtDecision.bind (·.becameFinal.event.time))]

structure ContactReference where
  case : CaseRef
  question : String
  other : String
  deriving BEq, Repr

structure ContactDanger where
  reference : ContactReference
  preventsSubstantialDangerToPerson : Evidence := .unknown
  preventsSubstantialDangerToAssets : Evidence := .unknown
  cannotRecognizeDanger : Evidence := .unknown
  cannotActOnRecognition : Evidence := .unknown
  incapabilityCausedByIllnessOrDisability : Evidence := .unknown
  deriving Repr

def ContactDanger.qualifies (f : ContactDanger) (reference : ContactReference) : Guard :=
  if f.reference != reference then gap contactsId "Gefährdungsprognose bezieht sich auf diese Person und konkrete Umgangsentscheidung"
  else .all [.any [fact contactsId "Ohne die bezeichnete Umgangsentscheidung droht erhebliche konkrete Gefahr für die Person"
        f.preventsSubstantialDangerToPerson,
      fact contactsId "Ohne die bezeichnete Umgangsentscheidung droht erhebliche konkrete Gefahr für das Vermögen"
        f.preventsSubstantialDangerToAssets],
    .any [fact contactsId "Betreuter kann diese Gefahr nicht erkennen" f.cannotRecognizeDanger,
      fact contactsId "Betreuter kann nicht nach Erkenntnis dieser Gefahr handeln" f.cannotActOnRecognition],
    fact contactsId "Diese Unfähigkeit beruht auf Krankheit oder Behinderung" f.incapabilityCausedByIllnessOrDisability]

structure ContactReview where
  reference : ContactReference
  wish : Wishes.Review
  danger : ContactDanger
  concernsSpecificContact : Evidence := .unknown
  deriving Repr

def ContactReview.scope (f : ContactReview) : Guard :=
  let m := f.wish.matter
  if m.context != f.reference.case || m.question != f.reference.question || m.audience != f.reference.other then
    gap contactsId "Aufgabenbereich und konkrete Umgangsfrage sind einschließlich der anderen Person genau zugeordnet"
  else .all [m.covered contactsId,
    .check "Umgangsbestimmung ist dem ausdrücklich angeordneten Bereich nach § 1815 Absatz 2 Nr. 4 zugeordnet"
      (m.area == .express .contacts),
    .check "Andere Person ist bestimmt und von der betreuten Person verschieden"
      (!f.reference.other.isEmpty && f.reference.other != f.reference.case.person),
    fact contactsId "Geprüft wird eine sachlich bestimmte Umgangsentscheidung mit Wirkung für und gegen diese Person"
      f.concernsSpecificContact]

def ContactReview.requested (f : ContactReview) : Guard := .all [f.scope, f.wish.applicableWish,
  match f.wish.wishes with
  | .declared w => w.position.is .supportsQuestion contactsId "Der Betreute wünscht gerade diese Umgangsbestimmung"
  | _ => gap contactsId "Fallbezogener eigener Wunsch zur Umgangsbestimmung ist festgestellt"]

def ContactReview.externalDeterminationAllowed (f : ContactReview) : Guard := .all [f.scope,
  .any [f.requested, f.danger.qualifies f.reference]]

def ContactReview.findings (f : ContactReview) : List (Branch String) :=
  [branch f.reference.question "external-contact-determination" [contactsId]
    "Der Betreuer darf den konkret bezeichneten Umgang mit Wirkung für und gegen die andere Person bestimmen."
    f.externalDeterminationAllowed]

inductive ResidenceKind where
  | domesticOrOtherActuallyAssigned (inExactAssignedOrdinaryArea : Evidence)
  | habitualResidenceAbroad
  | unknown | disputed
  deriving Repr

structure ResidenceReview where
  matter : Matter
  residencePlaceOrIssue : String
  placeKind : ResidenceKind
  affectedThirdParty : String
  residenceForThisPersonLegallyDetermined : Evidence := .unknown
  returnDemandNeeded : Evidence := .unknown
  isSubjectToDistinctLibertyPrerequisites : Evidence := .unknown
  deriving Repr

def ResidenceReview.scope (f : ResidenceReview) : Guard := .all [f.matter.covered residenceId,
  .check "Aufenthaltsort und betroffener Dritter sind eindeutig mit der Aufgabe verknüpft"
    (!f.residencePlaceOrIssue.isEmpty && !f.affectedThirdParty.isEmpty && f.matter.audience == f.affectedThirdParty &&
      f.matter.context.person != f.affectedThirdParty),
  match f.placeKind with
  | .habitualResidenceAbroad => .check "Bestimmung des gewöhnlichen Auslandsaufenthalts ist ausdrücklich angeordnet"
      (f.matter.area == .express .residenceAbroad)
  | .domesticOrOtherActuallyAssigned qualified => .all [
    fact residenceId "Die rechtlich bestimmte Aufenthaltsangelegenheit fällt in den konkret übertragenen Aufenthaltsbestimmungsbereich" qualified,
    match f.matter.area with
    | .ordinary _ => .top
    | .express .residenceAbroad => .bottom
    | .unknown => gap residenceId "Entsprechender allgemeiner Aufenthaltsbestimmungsbereich ist geklärt"
    | _ => .bottom]
  | .unknown => gap residenceId "Rechtliche Kategorie der Aufenthaltsangelegenheit ist bestimmt"
  | .disputed => fact residenceId "Einordnung des Aufenthaltsbereichs ist streitig" .disputed]

def ResidenceReview.mayDetermineAgainstThirdParty (f : ResidenceReview) : Guard := .all [f.scope,
  fact residenceId "Der Aufenthaltsbezug ist für genau diese betreute Person rechtlich bestimmt" f.residenceForThisPersonLegallyDetermined]

def ResidenceReview.mayDemandReturn (f : ResidenceReview) : Guard := .all [f.mayDetermineAgainstThirdParty,
  fact residenceId "Herausgabeverlangen ist im Verhältnis zu genau diesem Dritten erforderlich" f.returnDemandNeeded]

def ResidenceReview.findings (f : ResidenceReview) : List (Branch String) :=
  [branch f.matter.question "residence-determination-against-third-party" [residenceId]
    "Der zugeordnete Aufenthalt kann mit Wirkung für und gegen den konkret betroffenen Dritten bestimmt werden."
    f.mayDetermineAgainstThirdParty,
   branch f.matter.question "return-demand-necessary" [residenceId]
    "Das konkret erforderliche Herausgabeverlangen gegen den zugeordneten Dritten fällt in den Aufgabenbereich."
    f.mayDemandReturn,
   branch f.matter.question "separate-liberty-prerequisites" [residenceId]
    "Für die konkrete Folge sind die gesonderten Voraussetzungen des Rechts der Freiheitsentziehung zu prüfen."
    (.all [f.scope, fact residenceId "Die praktisch beabsichtigte Folge berührt einen eigenen Freiheitsentziehungstatbestand"
      f.isSubjectToDistinctLibertyPrerequisites])]

inductive DisputeKind where
  | contact | residence | returnDemand | different | unknown | disputed
  deriving Repr

structure Dispute where
  case : CaseRef
  dispute : String
  kind : DisputeKind
  court : String
  applicant : String
  request : CaseEvent := {}
  linkedToExactStatutoryMatter : Evidence := .unknown
  applicantLegallyEntitled : Evidence := .unknown
  deriving Repr

def Dispute.courtDecides (f : Dispute) : Guard := .all [f.case.identified,
  .check "Konkrete Streitigkeit, Antragsteller und Gericht sind bestimmt"
    (!f.dispute.isEmpty && !f.applicant.isEmpty && !f.court.isEmpty),
  fact disputeId "Streit betrifft Umgang, Aufenthalt oder Herausgabe im bezeichneten gesetzlichen Umfang"
    (match f.kind with
     | .contact | .residence | .returnDemand => .yes
     | .different => .no | .unknown => .unknown | .disputed => .disputed),
  fact disputeId "Streitigkeit und Antrag sind genau der bezeichneten gesetzlichen Angelegenheit zugeordnet"
    f.linkedToExactStatutoryMatter,
  f.request.forSubject f.case f.applicant f.dispute disputeId "Antrag ist rechtlich gestellt" f.case.asOf,
  f.request.forRecipient f.court disputeId,
  fact disputeId "Antragsteller ist im konkreten Verfahren antragsbefugt" f.applicantLegallyEntitled]

def Dispute.findings (f : Dispute) : List (Branch String) :=
  [branch f.dispute "court-decides-on-application" [disputeId]
    "Über die hinreichend bestimmte Umgangs- oder Aufenthaltsstreitigkeit entscheidet das Betreuungsgericht auf den belegt gestellten Antrag."
    f.courtDecides]

namespace Examples

private def ctx : CaseRef := ⟨"Betreuungsakte H19", "Amin", 150⟩
private def court := "Betreuungsgericht Z"
private def carer := "Ari"
private def landlord := "Bela"
private def household : HousingRef := ⟨ctx.docket, ctx.person, "Wohnung H19", "Aufgabe der Wohnung H19"⟩
private def area : Area := .ordinary "Zugewiesene persönliche Wohnangelegenheit"
private def event (id actor recipient subject : String) (t : Tick) : CaseEvent :=
  ⟨ctx.docket, ctx.person, id, actor, recipient, subject, Event.known t, .yes⟩
private def matter (time : Tick) (task : Area) (subject : String) (target : String := "") : Matter :=
  let c := { ctx with asOf := time }
  let order : AdultCareAppointment.CourtOrder := {
    context := c, court := court, reference := "BESTELLUNG M1", holder := carer,
    issued := event "ERLASS M1" court "Akte" "BESTELLUNG M1" 25, appointsThisHolderInThisCase := .yes,
    notice := .ordinary (event "BEKANNTGABE M1" court carer "BESTELLUNG M1" 33) }
  let office : AdultCareAppointment.Scope.Facts := {
    order := order, assignments := [⟨task, .yes, .yes⟩], completeAssignmentList := .yes,
    effectBasis := .ordinary ⟨{ c with asOf := 25 }, court, order.reference, order.issued.eventId, some 43, .yes⟩,
    stillOperativeInThisCase := .yes }
  ⟨office, task, subject, target, .yes⟩
private def housing : HousingStatus := ⟨household, ctx.asOf, .yes, .yes, .yes⟩
private def homeMatter := matter ctx.asOf area household.matter
private def wished (m : Matter) (direction : Wishes.Direction) : Wishes.Declared :=
  ⟨direction, event "KLARER WUNSCH W4" ctx.person carer m.question 45, .yes, .no⟩
private def safe : Wishes.Exceptions := ⟨.no, .no, .no, .no, .no, .no⟩
private def financial : HousingDanger := ⟨household, ctx.asOf, .yes, .yes, .yes, .no⟩
private def badHealth : HousingDanger := ⟨household, ctx.asOf, .no, .no, .yes, .yes⟩
private def noDanger : HousingDanger := ⟨household, ctx.asOf, .yes, .no, .yes, .no⟩
private def ownChoice : Relinquishment := ⟨housing, ⟨homeMatter, .declared (wished homeMatter .supportsQuestion), safe, none, .no⟩,
  noDanger, .legalRepresentation⟩
private def ownAgency : Relinquishment := { ownChoice with
  status := { housing with representativeWouldAct := .no }, mode := .supportedOwnAction }
private def caretakerFactual : Relinquishment := { ownAgency with mode := .factualActionByCaretaker .yes }
private def presumedWillFound : Wishes.Presumed := ⟨.supportsQuestion, event "MUTMASSLICHER WILLE Q6" carer "Akte" household.matter 120,
  [⟨.personalValues, "Bezeichneter Anhaltspunkt Q6", household.matter, .yes⟩], .yes, .yes, .yes, .yes⟩
private def opposedHousing : Relinquishment := ⟨housing,
  ⟨homeMatter, .declared (wished homeMatter .opposesQuestion), {
    safe with cannotActOnRecognition := .yes, incapabilityCausedByIllnessOrDisability := .yes }, some presumedWillFound, .no⟩,
  financial, .legalRepresentation⟩
private def oppositeButRiskRecognized : Relinquishment := { opposedHousing with will := { opposedHousing.will with exceptions := safe } }
private def healthGround : Relinquishment := { opposedHousing with danger := badHealth }
private def noResourceExhaustion : Relinquishment := { opposedHousing with danger := { financial with resourcesExhausted := .no } }
private def ownIntentionNotice : HousingNotice := ⟨housing, homeMatter, court,
  .intendedByCaretaker (event "ABSICHT W8" carer "Akte" household.matter 106),
  event "ANZEIGE W8" carer court household.matter 109, .yes, .yes, .no, .yes, .no⟩
private def otherReasonNotice : HousingNotice := { ownIntentionNotice with
  reason := .expectedForOtherReason (event "DROHENDER VERLUST W9" carer "Akte" household.matter 112) .yes,
  notice := event "ANZEIGE W9" carer court household.matter 119,
  residentsViewDisclosed := .no, meansOfResponseDisclosed := .yes }
private def incorrectNotice : HousingNotice := { ownIntentionNotice with residentsViewDisclosed := .no }
private def combinedApplication : HousingNotice := { incorrectNotice with existingApprovalApplicationIncludesSameInformation := .yes }
private def deal (kind : DealKind) (form : LegalForm) : Deal :=
  let legal : DealRef := ⟨household, "Wohnraumgeschäft U6", "Erklärung E8", landlord, 62⟩
  ⟨{ housing with time := 62 }, matter 62 area household.matter, legal, kind, form,
    event "ABGABE E8" carer landlord legal.declaration 62, ctx.asOf, .yes, .yes, .yes⟩
private def treaty := deal .declarationToEndLeaseByAgreement .contract
private def termination := deal .tenantTerminatesLease .unilateralPrivate
private def toAuthority := deal .disposesLandOrLandRight .unilateralCourtOrAgency
private def approved (f : Deal) (issuedAt noticeAt finalAt : Tick) : CourtDecision :=
  ⟨f.reference, court, "BESCHLUSS G5", .approves,
    event "ERLASS G5" court "Akte" "BESCHLUSS G5" issuedAt,
    event "ERKLÄRUNG G5" court carer "BESCHLUSS G5" noticeAt, carer, .yes,
    event "RECHTSKRAFT G5" court "Akte" "BESCHLUSS G5" finalAt⟩
private def requested : RequestPeriod := ⟨treaty.reference,
  event "AUFFORDERUNG Y3" landlord carer treaty.reference.id 78, carer, .yes, some 112, .yes⟩
private def pending (f : Deal) : ApprovalHistory := {
  deal := f, courtDossierComplete := .yes, requestDossierComplete := .yes,
  communicationDossierComplete := .yes, personalDossierComplete := .yes, rejectionDossierComplete := .yes }
private def declinedBySilence : ApprovalHistory := { pending treaty with request := some requested }
private def lateCourtApproval : ApprovalHistory := { declinedBySilence with
  courtDecision := some (approved treaty 91 93 98), communication := some ⟨treaty.reference, "BESCHLUSS G5", .approves,
    event "MITTEILUNG N9" carer landlord treaty.reference.id 119, .yes⟩ }
private def timelyCourtApproval : ApprovalHistory := { lateCourtApproval with communication := some ⟨treaty.reference,
  "BESCHLUSS G5", .approves, event "MITTEILUNG N9" carer landlord treaty.reference.id 109, .yes⟩ }
private def exactCutoffCourtApproval : ApprovalHistory := { lateCourtApproval with communication := some ⟨treaty.reference,
  "BESCHLUSS G5", .approves, event "MITTEILUNG N9" carer landlord treaty.reference.id 112, .yes⟩ }
private def ownLateOfficeEnd : ApprovalHistory := { declinedBySilence with
  personallyApproved := some ⟨treaty.reference, event "BETREUUNG ENDE B5" court ctx.person treaty.reference.id 98, .yes,
    event "SELBSTGENEHMIGUNG S7" ctx.person landlord treaty.reference.id 105, .yes⟩ }
private def ownAtCutoff : ApprovalHistory := { ownLateOfficeEnd with
  personallyApproved := ownLateOfficeEnd.personallyApproved.map
    (fun f => { f with approvedPersonally := event "SELBSTGENEHMIGUNG S7" ctx.person landlord treaty.reference.id 112 }) }
private def noRepresentativeDeal : Deal := { termination with status := { termination.status with representativeWouldAct := .no } }
private def wrongNoticeRecipient : ApprovalHistory := { timelyCourtApproval with courtDecision := some {
  approved treaty 91 93 98 with declaredToCarer := event "ERKLÄRUNG G5" court landlord "BESCHLUSS G5" 93 } }
private def falseAssertion : ApprovalHistory := { pending treaty with
  falselyAssertedApproval := .yes, counterpartyKnewOfMissingApprovalAtConclusion := .no }
private def prior : ApprovalHistory := { pending termination with courtDecision := some (approved termination 41 43 49) }
private def rejected : ApprovalHistory := { prior with rejection := some ⟨.no,
  event "ZURÜCKWEISUNG Z14" landlord carer termination.reference.declaration 67, .yes, .yes⟩ }
private def agencyPending : ApprovalHistory := { pending toAuthority with
  proceedingsStarted := event "GENEHMIGUNGSVERFAHREN K2" court "Akte" toAuthority.reference.id 74,
  proceedingsStillOpen := .yes, legallyApplicableDeadlineExists := .yes }
private def agencyGranted : ApprovalHistory := { agencyPending with courtDecision := some (approved toAuthority 90 94 101), proceedingsStillOpen := .no }
private def contacts : ContactReference := ⟨ctx, "Umgangsfrage U2", "Chris"⟩
private def contactMatter := matter ctx.asOf (.express .contacts) contacts.question contacts.other
private def contactWish : ContactReview := ⟨contacts, ⟨contactMatter, .declared (wished contactMatter .supportsQuestion), safe, none, .no⟩,
  ⟨contacts, .no, .no, .no, .no, .no⟩, .yes⟩
private def dangerContact : ContactReview := { contactWish with
  wish := { contactWish.wish with wishes := .declared (wished contactMatter .opposesQuestion) },
  danger := ⟨contacts, .no, .yes, .yes, .no, .yes⟩ }
private def noCausalContact : ContactReview := { dangerContact with danger := { dangerContact.danger with incapabilityCausedByIllnessOrDisability := .no } }
private def dwellingChoice : ResidenceReview :=
  ⟨matter ctx.asOf (.ordinary "Aufenthaltsbestimmung im Inland") "Aufenthaltsangelegenheit A6" "Katja",
    "Bezeichneter Aufenthaltsort A6", .domesticOrOtherActuallyAssigned .yes, "Katja", .yes, .yes, .no⟩
private def moveAbroad : ResidenceReview := { dwellingChoice with placeKind := .habitualResidenceAbroad }
private def dispute : Dispute := ⟨ctx, "Herausgabestreit Z9", .returnDemand, court, "Katja",
  event "ANTRAG K9" "Katja" court "Herausgabestreit Z9" 122, .yes, .yes⟩

private def yes (g : Guard) : Prop := g.established = true
private def no (g : Guard) : Prop := g.established false = true
private def openBy (g : Guard) : Prop := g.established = false ∧ g.established false = false
private instance (g : Guard) : Decidable (yes g) := inferInstanceAs (Decidable (g.established = true))
private instance (g : Guard) : Decidable (no g) := inferInstanceAs (Decidable (g.established false = true))
private instance (g : Guard) : Decidable (openBy g) := inferInstanceAs (Decidable (g.established = false ∧ g.established false = false))

theorem housing_hazards_do_not_replace_the_controlling_will_or_its_other_limits :
  yes ownChoice.supportedByWill ∧ no ownAgency.supportedByWill ∧ yes caretakerFactual.supportedByWill ∧ yes opposedHousing.supportedByWill ∧
  no oppositeButRiskRecognized.supportedByWill ∧ yes healthGround.supportedByWill ∧ no noResourceExhaustion.supportedByWill ∧
  openBy ({ opposedHousing with will := { opposedHousing.will with presumed := none } } : Relinquishment).supportedByWill := by decide

theorem different_notice_reasons_require_different_contents_and_exact_timing :
  yes ownIntentionNotice.filed ∧ yes otherReasonNotice.filed ∧ no incorrectNotice.filed ∧ yes combinedApplication.filed ∧
  no ({ otherReasonNotice with meansOfResponseDisclosed := .no } : HousingNotice).filed ∧
  no ({ ownIntentionNotice with notice := event "ZU FRÜH W8" carer court household.matter 100 } : HousingNotice).filed := by decide

theorem housing_scope_and_transaction_mode_keep_distinct_approval_paths :
  yes treaty.requiresApproval ∧ yes termination.requiresApproval ∧ yes (deal .letsHousing .contract).requiresApproval ∧
  no noRepresentativeDeal.requiresApproval ∧
  yes toAuthority.requiresApproval ∧ no ({ toAuthority with status := { toAuthority.status with involvesRelinquishingOwnHousing := .no } } : Deal).requiresApproval ∧
  no ({ termination with kind := .other } : Deal).requiresApproval ∧
  yes (pending termination).privateUnilateralVoid ∧ yes prior.privateApprovalSuffices ∧
  yes rejected.rejectedDespiteApproval ∧ no rejected.privateApprovalSuffices ∧
  yes agencyPending.authorityDeadlineSuspended ∧ yes (agencyGranted.subsequentAuthorityDecision .approves) ∧ no agencyGranted.authorityDeadlineSuspended := by decide

theorem contract_completion_requires_exact_recipient_and_deadline_or_own_approval :
  yes declinedBySilence.refusalBySilence ∧ yes lateCourtApproval.refusalBySilence ∧ no lateCourtApproval.contractApproved ∧
  yes exactCutoffCourtApproval.refusalBySilence ∧ no exactCutoffCourtApproval.contractApproved ∧
  yes timelyCourtApproval.contractApproved ∧ no timelyCourtApproval.refusalBySilence ∧
  yes ownLateOfficeEnd.contractApproved ∧ no ownLateOfficeEnd.refusalBySilence ∧
  yes ownAtCutoff.refusalBySilence ∧ no ownAtCutoff.contractApproved ∧
  no wrongNoticeRecipient.contractApproved ∧ yes falseAssertion.contractMayBeRevoked ∧
  no ({ falseAssertion with counterpartyKnewOfMissingApprovalAtConclusion := .yes } : ApprovalHistory).contractMayBeRevoked := by decide

theorem contact_dispute_and_residence_depend_on_exact_assignment_and_person :
  yes contactWish.externalDeterminationAllowed ∧ yes dangerContact.externalDeterminationAllowed ∧ no noCausalContact.externalDeterminationAllowed ∧
  yes dwellingChoice.mayDetermineAgainstThirdParty ∧ yes dwellingChoice.mayDemandReturn ∧
  no ({ dwellingChoice with returnDemandNeeded := .no } : ResidenceReview).mayDemandReturn ∧ no moveAbroad.mayDemandReturn ∧
  yes dispute.courtDecides ∧ no ({ dispute with kind := .different } : Dispute).courtDecides ∧
  openBy ({ dispute with request := {} } : Dispute).courtDecides := by decide

private def row (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"WOHNRAUM-UMGANG-" ++ id, description, findings, some ctx.asOf, [], []⟩

def cases : List PackageCase := [
  row "WISHED-HOUSING-RELINQUISHMENT" "Die betreute Person wünscht die konkret beabsichtigte Wohnraumaufgabe. Für die rechtsgeschäftliche Vertretung sind Aufgabenbereich und Voraussetzungen belegt." ownChoice.findings,
  row "OWN-DECLARATION" "Die betreute Person gibt die Erklärung selbst ab. Die Unterstützung der Betreuerin ist keine stellvertretende Wohnraumaufgabe." ownAgency.findings,
  row "FACTUAL-RELINQUISHMENT-BY-CARETAKER" "Die tatsächliche Wohnraumaufgabe durch den zuständigen Betreuer entspricht dem geäußerten Wunsch. Eine stellvertretende rechtsgeschäftliche Erklärung ist ausdrücklich ausgeschlossen."
    (caretakerFactual.findings ++ (pending noRepresentativeDeal).findings),
  row "FINANCIAL-THREAT-AND-PRESUMED-WILL" "Nach ausgeschöpften Ressourcen ist die Finanzierung unmöglich. Die einschlägige Gefahr kann nicht handlungswirksam erkannt werden. Der konkret festgestellte mutmaßliche Wille befürwortet die Wohnraumaufgabe." opposedHousing.findings,
  row "FINANCIAL-THREAT-BUT-DANGER-RECOGNIZED" "Die Finanzierungslage ist erheblich. Die betroffene Person kann die Gefahr erkennen und nach dieser Einsicht handeln." oppositeButRiskRecognized.findings,
  row "HOME-CARE-HEALTH-DANGER" "Auch die vollständige Berücksichtigung ambulanter Dienste lässt nach dem Sachverhalt eine erhebliche gesundheitliche Gefährdung erwarten." healthGround.findings,
  row "RESOURCES-NOT-EXHAUSTED" "Andere verfügbare Ressourcen wurden noch nicht ausgeschöpft." noResourceExhaustion.findings,
  row "INTENTION-NOTICE" "Der Betreuer hat Gründe sowie die Sichtweise des Betreuten mit der unverzüglichen Anzeige des Falles offengelegt." ownIntentionNotice.findings,
  row "INTENTION-NOTICE-WITHOUT-RESIDENTS-VIEW" "Die Sichtweise der betreuten Person wurde in keiner der einschlägigen Mitteilungen an das Gericht angegeben." incorrectNotice.findings,
  row "JOINT-APPLICATION-AND-NOTICE" "Die als Anzeige zu würdigende Mitteilung ist zugleich der Genehmigungsantrag mit Gründen und Sichtweise für denselben Vorgang." combinedApplication.findings,
  row "ANTICIPATED-LOSS-FOR-OTHER-REASONS" "Der Wohnraum geht voraussichtlich infolge eines anderen Rechtsgrundes verloren. Zuständiger Betreuer hat dem Gericht zugleich seine beabsichtigte Reaktion mitgeteilt." otherReasonNotice.findings,
  row "LEASE-TERMINATION-UNILATERAL-WITHOUT-APPROVAL" "Ausdrücklich fehlende Vorabgenehmigung bei privater Kündigung des vom Betreuten selbst genutzten Mietwohnraums." (pending termination).findings,
  row "LEASE-TERMINATION-PRIOR-APPROVAL" "Rechtskräftige Genehmigung lag vor der Kündigung vor. Die Akte enthält nach vollständiger Prüfung keine rechtlich erhebliche Zurückweisung." prior.findings,
  row "REJECTED-FOR-MISSING-PRESENTATION" "Die vorab genehmigte Kündigung wurde wegen fehlender Vorlage der Genehmigung unverzüglich zurückgewiesen." rejected.findings,
  row "AGREEMENT-TO-END-LEASE-COURT-APPROVAL" "Bei der auf die Aufhebung des Mietvertrags gerichteten Abrede wird die nachträgliche Entscheidung der anderen Seite innerhalb der bestimmten Frist mitgeteilt." timelyCourtApproval.findings,
  row "CONTRACT-APPROVAL-NOTIFIED-AFTER-DEADLINE" "Mitteilung der wirksamen Genehmigung erreicht die andere Seite erst nach Ablauf der Zwei-Monats-Frist." lateCourtApproval.findings,
  row "CONTRACT-APPROVAL-ON-FIRST-TICK-AFTER-DEADLINE" "Die andere Seite erhält die Mitteilung genau auf der ersten Zeitmarke nach Ablauf des zweiten Monats. Damit ist der Mitteilungszeitraum überschritten."
    exactCutoffCourtApproval.findings,
  row "PERSONALLY-APPROVED-AFTER-CARE-ENDS" "Für das genau bezeichnete Geschäft ist die Betreuung bei t98 beendet. Die eigene Genehmigung ist bei t105 wirksam und fällt damit vor die rechtlich bestimmte Fristgrenze." ownLateOfficeEnd.findings,
  row "OWN-APPROVAL-ON-FIRST-TICK-AFTER-DEADLINE" "Die eigene Genehmigung nach Ende der Betreuung ist genau auf der ersten Zeitmarke nach Ablauf der Frist erklärt. Damit tritt in diesem geprüften Fristverlauf keine Heilung ein."
    ownAtCutoff.findings,
  row "LATE-APPROVAL-WRONG-COURT-RECIPIENT" "Gericht erklärt seine Entscheidung unmittelbar dem anderen Vertragsteil, ohne gesetzlich qualifizierte Bekanntgabe an den Betreuer." wrongNoticeRecipient.findings,
  row "WITHDRAWAL-RIGHT-AFTER-FALSE-ASSERTION" "Bei Abschluss wurde dem anderen Teil wahrheitswidrig die vorherige Genehmigung behauptet. Die andere Partei kannte ihr Fehlen nicht." falseAssertion.findings,
  row "OCCUPIED-HOUSING-LET" "Der Betreuer vermietet genau die räumlich bestimmte Wohnung, die der Betreute selbst zu Wohnzwecken nutzt." (pending (deal .letsHousing .contract)).findings,
  row "LAND-DISPOSITION-TIED-TO-LOSS" "Das konkrete Grundstücksgeschäft ist mit der Aufgabe selbst genutzten Wohnraums verbunden. Die einseitige Erklärung wurde gegenüber der Behörde abgegeben." agencyPending.findings,
  row "AUTHORITY-RECEIVES-ACT-CURABLE-AFTER-FINALITY" "Die Genehmigung im einschlägigen Verfahren ist bei t101 rechtskräftig geworden." agencyGranted.findings,
  row "PROPERTY-DISPOSITION-WITHOUT-HOUSING-LOSS" "Die nachgewiesene Grundstücksverfügung ist im Fall nicht mit der Aufgabe selbst genutzten Wohnraums verbunden. Weitere vermögensrechtliche Genehmigungsgründe sind gesondert zu prüfen."
    (pending { toAuthority with status := { toAuthority.status with involvesRelinquishingOwnHousing := .no } }).findings,
  row "CONTACT-REQUESTED" "Die bestimmte Umgangsentscheidung mit Wirkung für und gegen den Dritten wird von der betreuten Person gewünscht." contactWish.findings,
  row "CONTACT-DANGER-AND-INABILITY" "Ohne die konkret geprüfte Umgangsentscheidung droht erhebliche Gefahr. Die gesetzlich zuzuordnende Unfähigkeit ist belegt." dangerContact.findings,
  row "CONTACT-IMPAIRMENT-NOT-CAUSAL" "Die gefahrbezogene Einschränkung beruht nach rechtlicher Feststellung nicht auf Krankheit oder Behinderung." noCausalContact.findings,
  row "RESIDENCE-AND-RETURN-DEMAND" "In der zugewiesenen inländischen Aufenthaltsangelegenheit ist ein Herausgabeverlangen gegenüber dem bestimmten Dritten nachweislich erforderlich." dwellingChoice.findings,
  row "FOREIGN-HABITUAL-RESIDENCE-WITHOUT-EXPRESS-ASSIGNMENT" "Der zu entscheidende gewöhnliche Aufenthalt liegt im Ausland. Die besondere gerichtliche Aufgabenzuweisung ist ausgeschlossen." moveAbroad.findings,
  row "COURT-RETURN-DISPUTE-APPLICATION" "Für den genau bezeichneten Herausgabestreit ist ein Antrag beim zuständigen Betreuungsgericht eingegangen." dispute.findings]

end Examples

def package : Package := ⟨"adult-care-housing-and-contact", "Wohnraumschutz, Umgang und Aufenthalt nach §§ 1833–1834 BGB", Examples.cases⟩

end GermanLegalLean.BGB.AdultCareHousingAndContact
