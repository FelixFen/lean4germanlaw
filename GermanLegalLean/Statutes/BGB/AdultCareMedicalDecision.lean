import GermanLegalLean.Statutes.BGB.AdultCarePatientDirectives

namespace GermanLegalLean.BGB.AdultCareMedicalDecision

open AdultCareAppointment (CaseEvent)
open AdultCarePatientDirectives (DecisionKey DecisionRole Direction Review)
open AdultCarePowerOversight
open KinshipAndParentage (Event)

private def indicationId := "bgb.1828.1.1.medical-indication-assessment"
private def discussionId := "bgb.1828.1.2.joint-discussion-of-patient-will"
private def hearingId := "bgb.1828.2.1.opportunity-to-express-views"
private def discussionProxyId := "bgb.1828.3.1.corresponding-application-to-proxy"
private def consentApprovalId := "bgb.1829.1.1.approval-of-risk-bearing-consent"
private def urgencyId := "bgb.1829.1.2.danger-in-postponement"
private def adverseApprovalId := "bgb.1829.2.1.approval-of-withholding-or-withdrawal"
private def grantId := "bgb.1829.3.1.grant-if-in-accordance-with-will"
private def agreementId := "bgb.1829.4.1.concurrence-exception"
private def approvalProxyId := "bgb.1829.5.1.corresponding-application-with-special-power"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]
private def gap (source label : String) : Guard := fact source label .unknown
private def before (source label : String) (a b : Option Tick) (strict : Bool := true) : Guard :=
  match a, b with
  | some x, some y =>
    if strict && x == y then gap source (label ++ " · Reihenfolge an derselben Zeitmarke")
    else .check label (if strict then x < y else x ≤ y)
  | _, _ => gap source label

private def branch (subject id : String) (sources : List String) (outcome : String) (g : Guard)
    (eventAt : Option Tick := none) : Branch String :=
  ⟨"adult-care-medical-" ++ id, sources, subject, outcome, g, if g.established then eventAt else none⟩

structure TreatingPhysician where
  key : DecisionKey
  physician : String
  treatingInThisSituation : Evidence := .unknown
  deriving Repr

def TreatingPhysician.identified (f : TreatingPhysician) (key : DecisionKey) (source : String) : Guard :=
  if f.key != key then gap source "Behandelnder Arzt ist genau dieser Patientensituation und Maßnahme zugeordnet"
  else .all [key.identified,
    .check "Behandelnder Arzt ist eigenständig bezeichnet" (!f.physician.isEmpty && f.physician != key.case.person),
    fact source "Die Person ist in dieser konkreten Situation der behandelnde Arzt" f.treatingInThisSituation]

structure ClinicalAssessment where
  physician : TreatingPhysician
  assessment : CaseEvent := {}
  overallConditionConsidered : Evidence := .unknown
  prognosisConsidered : Evidence := .unknown
  measureIndicated : Evidence := .unknown
  deriving Repr

def ClinicalAssessment.owed (f : ClinicalAssessment) (key : DecisionKey) : Guard :=
  f.physician.identified key indicationId

def ClinicalAssessment.assessed (f : ClinicalAssessment) (key : DecisionKey) : Guard := .all [f.owed key,
  f.assessment.forSubject key.case f.physician.physician key.measure indicationId
    "Der behandelnde Arzt hat genau diese Maßnahme geprüft" key.case.asOf,
  fact indicationId "Gesamtzustand des Patienten wurde bei der Prüfung der Maßnahme berücksichtigt" f.overallConditionConsidered,
  fact indicationId "Prognose wurde bei der Prüfung der Maßnahme berücksichtigt" f.prognosisConsidered]

def ClinicalAssessment.indicated (f : ClinicalAssessment) (key : DecisionKey) : Guard := .all [f.assessed key,
  fact indicationId "Der behandelnde Arzt hat die bezeichnete Maßnahme als medizinisch angezeigt eingeordnet" f.measureIndicated]

structure Discussion where
  patientWill : Review
  clinical : ClinicalAssessment
  discussion : CaseEvent := {}
  willConsideredInThisDiscussion : Evidence := .unknown
  laysGroundForThisDecision : Evidence := .unknown
  deriving Repr

def Discussion.key (f : Discussion) : DecisionKey := f.patientWill.situation.key

def Discussion.required (f : Discussion) : Guard := .all [f.clinical.indicated f.key,
  f.patientWill.situation.applies discussionId]

def Discussion.occurred (f : Discussion) : Guard := .all [f.required,
  match f.patientWill.situation.role.person with
  | some actor => .all [
    f.discussion.forSubject f.key.case f.clinical.physician.physician f.key.measure discussionId
      "Behandelnder Arzt und zuständige Vertretung haben die konkrete Maßnahme erörtert" f.key.case.asOf,
    f.discussion.forRecipient actor discussionId,
    before discussionId "Die Indikationsprüfung liegt bei oder vor der Erörterung" f.clinical.assessment.event.time f.discussion.event.time false,
    fact discussionId "Der Patientenwille für die bezeichnete Entscheidung wurde in dieser Erörterung berücksichtigt" f.willConsideredInThisDiscussion,
    fact discussionId "Die Erörterung liegt der konkreten Entscheidung nach § 1827 zugrunde" f.laysGroundForThisDecision]
  | none => gap discussionId "Zuständige Vertretung für die Erörterung ist festgestellt"]

def Discussion.findings (f : Discussion) : List (Branch String) :=
  let proxy := match f.patientWill.situation.role with | .proxy .. => [discussionProxyId] | _ => []
  [branch f.key.measure "indication-assessment-owed" [indicationId]
    "Der behandelnde Arzt hat die Indikation unter Berücksichtigung von Gesamtzustand und Prognose zu prüfen."
    (f.clinical.owed f.key),
   branch f.key.measure "clinical-assessment-made" [indicationId]
    "Die ärztliche Prüfung von Gesamtzustand und Prognose zur konkreten Maßnahme ist belegt."
    (f.clinical.assessed f.key) f.clinical.assessment.event.time,
   branch f.key.measure "indication-ascertained" [indicationId]
    "Der behandelnde Arzt hat die für diese Maßnahme bejahte Indikation geprüft."
    (f.clinical.indicated f.key) f.clinical.assessment.event.time,
   branch f.key.measure "discussion-owed" (discussionId :: proxy)
    "Behandelnder Arzt und zuständige Vertretung haben diese Maßnahme auf Grundlage des Patientenwillens zu erörtern."
    f.required,
   branch f.key.measure "discussion-provided" (discussionId :: proxy)
    "Die maßgebliche Erörterung mit Berücksichtigung des Patientenwillens ist belegt."
    f.occurred f.discussion.event.time]

inductive WillInquiry where
  | directive | treatmentWish | presumed | unknown | disputed
  deriving Repr

def WillInquiry.relevant (f : WillInquiry) : Guard := fact hearingId
  "Die aktuelle Ermittlung betrifft den Patientenwillen, die Behandlungswünsche oder den mutmaßlichen Willen nach § 1827"
  (match f with | .directive | .treatmentWish | .presumed => .yes | .unknown => .unknown | .disputed => .disputed)

structure Opportunity where
  situation : AdultCarePatientDirectives.Situation
  person : String
  inquiry : WillInquiry
  inquiryId : String
  closeRelative : Evidence := .unknown
  otherTrustedPerson : Evidence := .unknown
  possibleWithoutSubstantialDelay : Evidence := .unknown
  invitation : CaseEvent := {}
  completion : Option CaseEvent := none
  verifiedOngoingAtInvitation : Evidence := .unknown
  deriving Repr

def Opportunity.shouldOffer (f : Opportunity) : Guard := .all [f.situation.applies hearingId, f.inquiry.relevant,
  .check "Willensermittlung und andere Person sind eindeutig bezeichnet"
    (!f.inquiryId.isEmpty && !f.person.isEmpty && f.person != f.situation.key.case.person),
  .any [fact hearingId "Die Person ist ein naher Angehöriger des Betreuten" f.closeRelative,
    fact hearingId "Die Person ist eine andere Vertrauensperson des Betreuten" f.otherTrustedPerson],
  fact hearingId "Äußerungsgelegenheit ist ohne erhebliche Verzögerung möglich" f.possibleWithoutSubstantialDelay]

def Opportunity.timely (f : Opportunity) (actor : String) : Guard :=
  let c := f.situation.key.case
  match f.completion with
  | some endOfInquiry =>
    let bound := endOfInquiry.forSubject c actor f.inquiryId hearingId
      "Der Abschluss gehört genau dieser aktuellen Willensermittlung an" c.asOf
    if bound.established then .all [bound, before hearingId "Gelegenheit liegt vor Abschluss der Willensermittlung"
      f.invitation.event.time endOfInquiry.event.time]
    else if bound.gaps.any (·.evidence == .disputed) then fact hearingId "Abschluss dieser Willensermittlung ist streitig" .disputed
    else gap hearingId "Der Abschluss gehört genau dieser aktuellen Willensermittlung an"
  | none => fact hearingId "Die rechtlich zugeordnete Willensermittlung dauerte bei der Einladung noch an"
      (if f.verifiedOngoingAtInvitation == .no then .unknown else f.verifiedOngoingAtInvitation)

def Opportunity.offered (f : Opportunity) : Guard := .all [f.shouldOffer,
  match f.situation.role.person with
  | some actor => .all [f.invitation.forSubject f.situation.key.case actor f.inquiryId hearingId
      "Gelegenheit zur Äußerung in genau dieser Willensermittlung wurde eingeräumt" f.situation.key.case.asOf,
    f.invitation.forRecipient f.person hearingId, f.timely actor]
  | none => gap hearingId "Zuständige Person für diese Willensermittlung ist bestimmt"]

def Opportunity.findings (f : Opportunity) : List (Branch String) :=
  let proxy := match f.situation.role with | .proxy .. => [discussionProxyId] | _ => []
  [branch f.person "hearing-should-be-offered" (hearingId :: proxy)
    "Der konkret nahestehenden Person soll in dieser Willensermittlung Gelegenheit zur Äußerung gegeben werden."
    f.shouldOffer,
   branch f.person "hearing-opportunity-offered" (hearingId :: proxy)
    "Eine zugeordnete und rechtzeitige Äußerungsgelegenheit wurde angeboten."
    f.offered f.invitation.event.time]

inductive DecisionKind where
  | consent | withholding | withdrawal
  deriving BEq, Repr

def DecisionKind.direction : DecisionKind → Direction
  | .consent => .consent
  | .withholding | .withdrawal => .refuse

def DecisionKind.form : DecisionKind → Form.Decision
  | .consent => .grantConsent1829
  | .withholding => .withholdConsent1829
  | .withdrawal => .revokeConsent1829

def DecisionKind.source : DecisionKind → String
  | .consent => consentApprovalId
  | .withholding | .withdrawal => adverseApprovalId

structure ProposalKey where
  measure : DecisionKey
  kind : DecisionKind
  act : String
  actor : String
  atTime : Option Tick
  deriving BEq, Repr

structure PriorConsent where
  measure : DecisionKey
  consent : CaseEvent := {}
  matchingConsentWasEffective : Evidence := .unknown
  deriving Repr

structure Proposal where
  will : Review
  kind : DecisionKind
  declaration : CaseEvent := {}
  situationAtDeclaration : Option AdultCarePatientDirectives.Situation := none
  decisionLegallyClassified : Evidence := .unknown
  priorConsent : Option PriorConsent := none
  deriving Repr

def Proposal.measure (f : Proposal) : DecisionKey := f.will.situation.key

def Proposal.key (f : Proposal) : ProposalKey :=
  ⟨f.measure, f.kind, f.declaration.eventId, f.declaration.actor, f.declaration.event.time⟩

private def authorityAt (f : Proposal) (situation : AdultCarePatientDirectives.Situation) : Guard :=
  match situation.role with
  | .proxy _ (.special review) _ => .all [
    situation.applies approvalProxyId (some f.kind.direction),
    .check "Besondere gesetzliche Vollmacht erfasst exakt Einwilligung, Nichteinwilligung oder Widerruf, wie hier geprüft"
      (review.exactDecision == f.kind.form)]
  | .proxy _ (.ordinary _) _ => .check "Für die geprüfte Entscheidung nach § 1829 gilt die besondere Vollmachtsanforderung" false
  | .proxy _ .disputed _ => fact approvalProxyId "Besonderer Vollmachtsbefund für diese Erklärung ist streitig" .disputed
  | .proxy _ .unknown _ => gap approvalProxyId "Besonderer Vollmachtsbefund für diese Erklärung ist festgestellt"
  | _ => situation.applies f.kind.source (some f.kind.direction)

def Proposal.authority (f : Proposal) : Guard :=
  let historical := "Befugnis und Einwilligungsunfähigkeit bei genau diesem Entscheidungsvorgang sind zeitbezogen belegt"
  match f.situationAtDeclaration, f.declaration.event.time with
  | some situation, some atTime =>
    let expected := { f.measure with case := { f.measure.case with asOf := atTime } }
    if situation.key != expected || situation.role.person != some f.declaration.actor then gap f.kind.source historical
    else .all [fact f.kind.source historical .yes, authorityAt f situation]
  | _, _ => gap f.kind.source historical

def Proposal.precedingConsent (f : Proposal) : Guard :=
  match f.priorConsent with
  | some prior =>
    if prior.measure != f.measure then gap adverseApprovalId "Frühere Einwilligung betrifft genau die vom Widerruf erfasste Maßnahme"
    else .all [.check "Frühere Einwilligung bezeichnet einen eigenen Vorgang und damaligen Erklärenden"
      (!prior.consent.actor.isEmpty && prior.consent.eventId != f.declaration.eventId),
      prior.consent.forSubject f.measure.case prior.consent.actor f.measure.measure adverseApprovalId
        "Bezeichnete frühere Einwilligung ist für diese Maßnahme belegt" f.measure.case.asOf,
      fact adverseApprovalId "Diese frühere Einwilligung war wirksam und ist der geprüften Widerrufserklärung zugeordnet"
        prior.matchingConsentWasEffective,
      before adverseApprovalId "Einwilligung liegt vor ihrem Widerruf" prior.consent.event.time f.declaration.event.time]
  | none => gap adverseApprovalId "Rechtlich einschlägige frühere Einwilligung ist mit Zeitbezug festgestellt"

def Proposal.recorded (f : Proposal) : Guard := .all [f.authority,
  f.declaration.forSubject f.measure.case f.declaration.actor f.measure.measure f.kind.source
    "Genau diese Entscheidung über die Maßnahme ist als Vorgang belegt" f.measure.case.asOf,
  fact f.kind.source "Die konkrete Willensäußerung ist rechtlich als bezeichnete Entscheidungsart eingeordnet" f.decisionLegallyClassified,
  match f.kind with | .withdrawal => f.precedingConsent | _ => .top]

def Proposal.willSupports (f : Proposal) (direction : Direction) : Guard := .any [
  f.will.directives.governs f.will.situation direction, f.will.fallbackDirection direction]

def Proposal.matchesPatientsWill (f : Proposal) : Guard := f.willSupports f.kind.direction

structure RiskFinding where
  key : ProposalKey
  causalConnectionToProposedCourse : Evidence := .unknown
  groundedRiskOfDeath : Evidence := .unknown
  groundedRiskOfHarm : Evidence := .unknown
  harmSerious : Evidence := .unknown
  harmLasting : Evidence := .unknown
  deriving Repr

def RiskFinding.qualifies (f : RiskFinding) (p : Proposal) : Guard :=
  let source := p.kind.source
  if f.key != p.key then gap source "Gefahrenbefund ist nach Zeitpunkt, Ursache und rechtlicher Entscheidungsart genau zugeordnet"
  else .all [fact source
    (match p.kind with
      | .consent => "Gefahr beruht auf der Durchführung dieser Maßnahme"
      | .withholding => "Gefahr beruht auf dem Unterbleiben dieser Maßnahme"
      | .withdrawal => "Gefahr beruht auf dem Abbruch dieser Maßnahme") f.causalConnectionToProposedCourse,
    .any [fact source "Begründete Gefahr des Todes ist rechtlich festgestellt" f.groundedRiskOfDeath,
      .all [fact source "Begründete Gefahr eines gesundheitlichen Schadens ist rechtlich festgestellt" f.groundedRiskOfHarm,
        fact source "Gesundheitlicher Schaden wäre schwer" f.harmSerious,
        fact source "Gesundheitlicher Schaden wäre länger dauernd" f.harmLasting]]]

structure Agreement where
  key : ProposalKey
  declared : CaseEvent := {}
  concernsWillDeterminedUnder1827 : Evidence := .unknown
  concurrenceContinues : Evidence := .unknown
  deriving Repr

def Agreement.between (f : Agreement) (p : Proposal) (doctor : TreatingPhysician) : Guard :=
  if f.key != p.key then gap agreementId "Einvernehmen gehört genau der Maßnahme, Entscheidungsrichtung und zugeordneten Erklärung an"
  else .all [doctor.identified p.measure agreementId,
    p.will.situation.role.authorized p.measure agreementId (some p.kind.direction),
    (match p.will.situation.role.person with
     | some actor => .check "Das Einvernehmen trifft die im Bewertungszeitpunkt zuständige Person" (actor == p.declaration.actor)
     | none => gap agreementId "Aktuell zuständige Person ist für das konkret behauptete Einvernehmen festgestellt"),
    f.declared.forSubject p.measure.case doctor.physician p.measure.measure agreementId
      "Behandelnder Arzt und zuständige Vertretung haben das konkrete Einvernehmen erklärt" p.measure.case.asOf,
    f.declared.forRecipient p.declaration.actor agreementId,
    fact agreementId "Das Einvernehmen betrifft Übereinstimmung dieser Entscheidung mit dem nach § 1827 festgestellten Willen"
      f.concernsWillDeterminedUnder1827,
    fact agreementId "Das Einvernehmen besteht im bewerteten Zeitpunkt fort" f.concurrenceContinues]

inductive AgreementDossier where
  | present (entry : Agreement)
  | reviewedAbsent (certain : Evidence)
  | unknown | disputed
  deriving Repr

structure ReviewFacts where
  proposal : Proposal
  clinical : ClinicalAssessment
  risk : RiskFinding
  agreement : AgreementDossier := .unknown
  dangerWithDelay : Evidence := .unknown
  deriving Repr

def ReviewFacts.threshold (f : ReviewFacts) : Guard := .all [f.proposal.recorded, f.risk.qualifies f.proposal,
  match f.proposal.kind with
  | .consent => .top
  | .withholding | .withdrawal => f.clinical.indicated f.proposal.measure]

def ReviewFacts.concurrence (f : ReviewFacts) : Guard :=
  let verified := match f.agreement with
    | .present entry => entry.between f.proposal f.clinical.physician
    | .reviewedAbsent .yes => fact agreementId "Einvernehmen über Übereinstimmung mit dem festgestellten Willen ist ausdrücklich ausgeschlossen" .no
    | .reviewedAbsent .disputed | .disputed => fact agreementId "Einvernehmen zwischen den konkret Zuständigen ist streitig" .disputed
    | _ => gap agreementId "Einvernehmen der zuständigen Personen ist für diese Entscheidung geklärt"
  .all [verified, f.proposal.matchesPatientsWill]

def ReviewFacts.needsApproval (f : ReviewFacts) : Guard := .all [f.threshold, .deny f.concurrence]

def ReviewFacts.agreementDispenses (f : ReviewFacts) : Guard := .all [f.threshold, f.concurrence]

def ReviewFacts.mustGrant (f : ReviewFacts) : Guard := .all [f.needsApproval, f.proposal.matchesPatientsWill]

def ReviewFacts.emergencyPermission (f : ReviewFacts) : Guard := .all [f.needsApproval,
  .check "Gefahr-bei-Aufschub-Regel betrifft die Einwilligung in die Maßnahme" (f.proposal.kind == .consent),
  fact urgencyId "Mit dem Aufschub ist nach qualifiziertem Rechtsbefund Gefahr verbunden" f.dangerWithDelay]

structure ApprovalTimeKey where
  proposal : ProposalKey
  orderId : String
  firstNoticeEvent : String
  guardianNoticeEvent : String
  laterReceipt : Tick
  deriving BEq, Repr

structure WaitingPeriod where
  key : ApprovalTimeKey
  firstEffectiveAt : Tick
  legallyDeterminedAsTwoWeeks : Evidence := .unknown
  deriving Repr

inductive Announcement where
  | consentNotice (legalRecipient : String) (notice : CaseEvent) (qualifiesUnderFamFG : Evidence)
  | adverseNotices (noticeRecipient : String) (qualifiedDecisionRepresentativeAtReceipt : Evidence)
      (declarationNotice : CaseEvent) (guardian : String) (proceduralGuardianAppointed : Evidence)
      (guardianNotice : CaseEvent) (waiting : Option WaitingPeriod)
  | unknown | disputed
  deriving Repr

structure ApprovalOrder where
  proposal : ProposalKey
  court : String
  number : String
  ruling : CaseEvent := {}
  approvalActuallyGiven : Evidence := .unknown
  announcement : Announcement := .unknown
  deriving Repr

def ApprovalOrder.issued (f : ApprovalOrder) (p : Proposal) : Guard :=
  if f.proposal != p.key then gap grantId "Gerichtliche Genehmigung ist genau dieser medizinischen Entscheidung zugeordnet"
  else .all [f.ruling.forSubject p.measure.case f.court f.number grantId
    "Der Genehmigungsbeschluss des Betreuungsgerichts ist erlassen" p.measure.case.asOf,
    fact grantId "Die Beschlussformel genehmigt gerade die konkret bezeichnete Erklärung des Betreuers oder Bevollmächtigten"
      f.approvalActuallyGiven]

def ApprovalOrder.validNotice (f : ApprovalOrder) (p : Proposal) (recipient : String) (n : CaseEvent) : Guard := .all [
  n.forSubject p.measure.case f.court f.number grantId "Bekanntgabe dieses konkreten Beschlusses ist belegt" p.measure.case.asOf,
  n.forRecipient recipient grantId,
  before grantId "Bekanntgabe liegt frühestens beim Erlass des Beschlusses" f.ruling.event.time n.event.time false]

def ApprovalOrder.effective (f : ApprovalOrder) (p : Proposal) : Guard := .all [f.issued p,
  match f.announcement with
  | .consentNotice recipient notice legallyQualified => .all [
    .check "Bekanntgabeweg betrifft Genehmigung der Einwilligung nach § 1829 Absatz 1" (p.kind == .consent),
    f.validNotice p recipient notice,
    fact grantId "Dieser Empfänger und diese Bekanntgabe bewirken nach FamFG die Genehmigung der Einwilligung" legallyQualified]
  | .adverseNotices recipient authorizedAtReceipt own guardian guardianAppointed other waiting => .all [
    .check "Bekanntgaben und Wartefrist gehören zur Nichteinwilligung oder zum Widerruf nach § 1829 Absatz 2" (p.kind != .consent),
    f.validNotice p recipient own, f.validNotice p guardian other,
    fact grantId "Der konkrete Bekanntgabeempfänger ist zum Empfangszeitpunkt der zuständige Betreuer oder Bevollmächtigte"
      authorizedAtReceipt,
    .check "Verfahrenspfleger ist eigenständig bezeichnet" (!guardian.isEmpty && guardian != recipient),
    fact grantId "Die weitere Person ist in genau diesem Verfahren als Verfahrenspfleger bestellt" guardianAppointed,
    match own.event.time, other.event.time, waiting with
    | some a, some b, some elapsed =>
      if elapsed.key != ⟨p.key, f.number, own.eventId, other.eventId, max a b⟩ then
        gap grantId "Fristbeleg betrifft den letzten Zugang an die beiden zuständigen Empfänger dieses Beschlusses"
      else .all [fact grantId "Wirkungszeit nach Ablauf von zwei Wochen ab der letzten maßgeblichen Bekanntgabe ist rechtlich bestimmt"
        elapsed.legallyDeterminedAsTwoWeeks,
        before grantId "Wirkungszeit liegt nach beiden Bekanntgaben" (some (max a b)) (some elapsed.firstEffectiveAt),
        .check "Rechtlich bestimmte Wirksamkeit des Beschlusses ist zum Bewertungszeitpunkt eingetreten"
          (elapsed.firstEffectiveAt ≤ p.measure.case.asOf)]
    | _, _, _ => gap grantId "Beide Bekanntgabezeiten und die rechtlich bestimmte Wartefrist sind belegt"]
  | .unknown => gap grantId "Verfahrensrechtlich maßgeblicher Bekanntgabeweg dieses Beschlusses ist festgestellt"
  | .disputed => fact grantId "Bekanntgabeweg dieses Beschlusses ist streitig" .disputed]

def ApprovalOrder.effectTime (f : ApprovalOrder) (p : Proposal) : Option Tick :=
  if (f.effective p).established then
    match f.announcement with
    | .consentNotice _ n _ => n.event.time
    | .adverseNotices _ _ _ _ _ _ somePeriod => somePeriod.map (·.firstEffectiveAt)
    | _ => none
  else none

structure ProceduralReview where
  order : ApprovalOrder
  interviewedPatient : CaseEvent := {}
  expert : String := ""
  obtainedExpertOpinion : CaseEvent := {}
  proceduralGuardianPriorVerified : Evidence := .unknown
  deriving Repr

def ProceduralReview.hardPrerequisites (f : ProceduralReview) (p : Proposal) : Guard := .all [f.order.issued p,
  f.interviewedPatient.forSubject p.measure.case f.order.court f.order.number grantId
    "Betroffener wurde vor Entscheidung persönlich angehört" p.measure.case.asOf,
  f.interviewedPatient.forRecipient p.measure.case.person grantId,
  before grantId "Persönliche Anhörung liegt vor Genehmigung" f.interviewedPatient.event.time f.order.ruling.event.time,
  .check "Sachverständiger ist bezeichnet" !f.expert.isEmpty,
  f.obtainedExpertOpinion.forSubject p.measure.case f.expert f.order.number grantId
    "Sachverständigengutachten für den Beschluss liegt vor" p.measure.case.asOf,
  f.obtainedExpertOpinion.forRecipient f.order.court grantId,
  before grantId "Gutachten liegt vor Genehmigung" f.obtainedExpertOpinion.event.time f.order.ruling.event.time,
  if p.kind == .consent then .top else fact grantId "Ein Verfahrenspfleger war vor der Entscheidung wirksam bestellt"
    f.proceduralGuardianPriorVerified]

def ProceduralReview.findings (f : ProceduralReview) (p : Proposal) : List (Branch String) :=
  [branch p.measure.measure "selected-famfg-prerequisites" [grantId]
    "Die geprüften Voraussetzungen zur persönlichen Anhörung, zum Sachverständigengutachten und gegebenenfalls zum Verfahrenspfleger sind belegt."
    (f.hardPrerequisites p) f.order.ruling.event.time]

def ApprovalOrder.findings (f : ApprovalOrder) (p : Proposal) : List (Branch String) :=
  [branch p.measure.measure "approval-issued" [grantId]
    "Ein gerichtlicher Genehmigungsbeschluss für diese Entscheidung ist erlassen." (f.issued p) f.ruling.event.time,
   branch p.measure.measure "approval-operative" [grantId]
    "Der gerichtliche Genehmigungsbeschluss für diese Entscheidung ist wirksam." (f.effective p) (f.effectTime p)]

def ReviewFacts.findings (f : ReviewFacts) : List (Branch String) :=
  let p := f.proposal
  let subject := p.measure.measure
  let proxy := match p.situationAtDeclaration.map (·.role) with | some (.proxy ..) => [approvalProxyId] | _ => []
  [branch subject "judicial-approval-required" ([p.kind.source, agreementId] ++ proxy)
    "Gerichtliche Genehmigung ist für genau diese Entscheidung erforderlich."
    f.needsApproval p.declaration.event.time,
   branch subject "concurrence-exception" ([p.kind.source, agreementId] ++ proxy)
    "Einvernehmen zum festgestellten Patientenwillen macht die gerichtliche Genehmigung für diese Entscheidung entbehrlich."
    f.agreementDispenses,
   branch subject "court-must-grant" ([grantId, p.kind.source] ++ proxy)
    "Bei der gerichtlichen Prüfung ist die erforderliche Genehmigung nach dem materiellen Maßstab bei Übereinstimmung mit dem festgestellten Patientenwillen zu erteilen."
    f.mustGrant,
   branch subject "danger-in-delay-exception" ([urgencyId] ++ proxy)
    "Gefahr bei Aufschub eröffnet für die konkrete Einwilligung den besonderen Weg vor wirksamer gerichtlicher Genehmigung."
    f.emergencyPermission]

namespace Examples

private def ctx : AdultCareAppointment.CaseRef := ⟨"Betreuungsakte G44", "Imani", 124⟩
private def court := "Betreuungsgericht H"
private def carer := "Jules"
private def doctor := "Behandelnde Ärztin A"
private def measure := "Maßnahme A4"
private def area : AdultCareAppointment.Area := .ordinary "Entscheidung über bezeichnete Gesundheitsangelegenheit"
private def key : DecisionKey := ⟨ctx, measure, "Lebens- und Behandlungssituation G4", .treatment⟩
private def event (name actor recipient subject : String) (time : Tick) : CaseEvent :=
  ⟨ctx.docket, ctx.person, name, actor, recipient, subject, Event.known time, .yes⟩
private def appointment (atTime : Tick) (firstNotice : Tick := 25) : AdultCarePatientDirectives.Situation :=
  let c := { ctx with asOf := atTime }
  let o : AdultCareAppointment.CourtOrder := {
    context := c, court := court, reference := "BESTELLUNG J2", holder := carer,
    issued := event "ERLASS J2" court "Akte" "BESTELLUNG J2" 20, appointsThisHolderInThisCase := .yes,
    notice := .ordinary (event "BEKANNTGABE J2" court carer "BESTELLUNG J2" firstNotice) }
  let scope : AdultCareAppointment.Scope.Facts := {
    order := o, assignments := [⟨area, .yes, .no⟩], completeAssignmentList := .yes,
    effectBasis := .ordinary ⟨{ ctx with asOf := 20 }, court, o.reference, o.issued.eventId, some 38, .yes⟩,
    stillOperativeInThisCase := .yes }
  ⟨{ key with case := c }, .carer ⟨scope, area, measure, "", .yes⟩, .yes, ""⟩
private def current := appointment ctx.asOf
private def wishes (direction : Direction) : Review := ⟨current, ⟨[], .yes⟩,
  .treatmentWish ⟨key, event "WILLENSGESPRÄCH W8" carer "Akte" measure 51, direction, .yes⟩⟩
private def assessment : ClinicalAssessment := ⟨⟨key, doctor, .yes⟩,
  event "INDIKATION IN8" doctor "Akte" measure 40, .yes, .yes, .yes⟩
private def discussion : Discussion := ⟨wishes .consent, assessment,
  event "ERÖRTERUNG ER6" doctor carer measure 53, .yes, .yes⟩
private def capablePatient : Discussion := { discussion with
  patientWill := { discussion.patientWill with situation := { current with unableToConsentNow := .no } } }
private def opportunity : Opportunity := {
  situation := current, person := "Robin", inquiry := .treatmentWish, inquiryId := "WILLENSERMITTLUNG W8",
  closeRelative := .no, otherTrustedPerson := .yes, possibleWithoutSubstantialDelay := .yes,
  invitation := event "ÄUSSERUNGSGELEGENHEIT Ä2" carer "Robin" "WILLENSERMITTLUNG W8" 43,
  completion := some (event "ABSCHLUSS W8" carer "Akte" "WILLENSERMITTLUNG W8" 51) }
private def wrongConclusion : Opportunity := { opportunity with
  completion := some (event "ABSCHLUSS W9" carer "Akte" "ANDERE ERMITTLUNG W9" 36) }
private def delayed : Opportunity := { opportunity with possibleWithoutSubstantialDelay := .no }
private def proposal (kind : DecisionKind) : Proposal := {
  will := wishes kind.direction, kind := kind,
  declaration := event "ENTSCHEIDUNG E6" carer doctor measure 65,
  situationAtDeclaration := some (appointment 65), decisionLegallyClassified := .yes,
  priorConsent := some ⟨key, event "FRÜHERE EINWILLIGUNG E1" "Frühere Betreuerin" doctor measure 56, .yes⟩ }
private def danger (p : Proposal) : RiskFinding := ⟨p.key, .yes, .no, .yes, .yes, .yes⟩
private def assessmentOf (kind : DecisionKind) : ReviewFacts :=
  let p := proposal kind
  ⟨p, assessment, danger p, .reviewedAbsent .yes, .yes⟩
private def consent := assessmentOf .consent
private def withholding := assessmentOf .withholding
private def withdrawal := assessmentOf .withdrawal
private def agreeable (f : ReviewFacts) : ReviewFacts := { f with agreement := .present ⟨f.proposal.key,
  event "EINVERNEHMEN EV7" doctor f.proposal.declaration.actor measure 67, .yes, .yes⟩ }
private def wrongAgreement (f : ReviewFacts) : ReviewFacts := { f with agreement := .present ⟨consent.proposal.key,
  event "EINVERNEHMEN EV7" doctor f.proposal.declaration.actor measure 67, .yes, .yes⟩ }
private def noIndication : ReviewFacts := { withholding with clinical := { assessment with measureIndicated := .no } }
private def transientHarm : ReviewFacts := { consent with risk := { consent.risk with harmLasting := .no } }
private def risksUnknown : ReviewFacts := { consent with risk := { consent.risk with harmLasting := .unknown } }
private def authorityLate : ReviewFacts := { consent with proposal := {
  consent.proposal with situationAtDeclaration := some (appointment 65 71) } }
private def authorityOpen : ReviewFacts := { consent with proposal := {
  consent.proposal with situationAtDeclaration := some (appointment ctx.asOf) } }
private def pProxy := "Arndt"
private def proxyAt (atTime : Tick) (classified : Form.Decision) (written : Evidence) : AdultCarePatientDirectives.Situation :=
  let c := { ctx with asOf := atTime }
  let power : Power := ⟨c, pProxy, "VOLLMACHT V5", event "ERTEILUNG V5" ctx.person pProxy "VOLLMACHT V5" 30, .yes⟩
  let special : Form.Review := ⟨power, classified, measure, .yes, some ⟨power, written, [classified], .yes⟩⟩
  ⟨{ key with case := c }, .proxy power (.special special) .yes, .yes, ""⟩
private def proxyProposal (classified : Form.Decision) (written : Evidence) : Proposal := {
  (proposal .withholding) with
  will := ⟨proxyAt ctx.asOf classified written, ⟨[], .yes⟩,
    .treatmentWish ⟨key, event "WILLENSGESPRÄCH BEV8" pProxy "Akte" measure 51, .refuse, .yes⟩⟩,
  declaration := event "ENTSCHEIDUNG BEV6" pProxy doctor measure 65,
  situationAtDeclaration := some (proxyAt 65 classified written) }
private def proxyReview (classified : Form.Decision) (written : Evidence) : ReviewFacts :=
  let p := proxyProposal classified written
  ⟨p, assessment, danger p, .reviewedAbsent .yes, .no⟩
private def proxyDiscussion : Discussion := { discussion with
  patientWill := (proxyProposal .withholdConsent1829 .yes).will,
  discussion := event "ERÖRTERUNG BV7" doctor pProxy measure 55 }
private def approvalNumber := "BESCHLUSS G4"
private def courtApproval (p : Proposal) (ann : Announcement) : ApprovalOrder := ⟨p.key, court, approvalNumber,
  event "GENEHMIGUNG G4" court "Akte" approvalNumber 78, .yes, ann⟩
private def ordinaryApproval : ApprovalOrder := courtApproval consent.proposal (.consentNotice carer
  (event "BEKANNTGABE G4" court carer approvalNumber 83) .yes)
private def noticeCaretaker := event "BEKANNTGABE G4-B" court carer approvalNumber 85
private def noticeGuardian := event "BEKANNTGABE G4-V" court "Verfahrenspfleger V8" approvalNumber 92
private def waiting : WaitingPeriod := ⟨⟨withholding.proposal.key, approvalNumber,
  noticeCaretaker.eventId, noticeGuardian.eventId, 92⟩, 112, .yes⟩
private def negativeApproval (wait : WaitingPeriod) : ApprovalOrder := courtApproval withholding.proposal
  (.adverseNotices carer .yes noticeCaretaker "Verfahrenspfleger V8" .yes noticeGuardian (some wait))
private def elapsed := negativeApproval waiting
private def unelapsed := negativeApproval { waiting with firstEffectiveAt := 130 }
private def wrongDeadline := negativeApproval { waiting with key := { waiting.key with laterReceipt := 85 } }
private def wrongOrder := courtApproval withholding.proposal (.adverseNotices carer .yes noticeCaretaker "Verfahrenspfleger V8" .yes
  { noticeGuardian with subject := "ANDERER BESCHLUSS" } (some waiting))
private def receiverOpen := courtApproval withholding.proposal (.adverseNotices carer .unknown noticeCaretaker
  "Verfahrenspfleger V8" .yes noticeGuardian (some waiting))
private def procedures : ProceduralReview := ⟨elapsed,
  event "PERSÖNLICHE ANHÖRUNG P2" court ctx.person approvalNumber 71,
  "Sachverständige S6", event "GUTACHTEN S6" "Sachverständige S6" court approvalNumber 75, .yes⟩

private def yes (g : Guard) : Prop := g.established = true
private def no (g : Guard) : Prop := g.established false = true
private def openBy (g : Guard) : Prop := g.established = false ∧ g.established false = false
private instance (g : Guard) : Decidable (yes g) := inferInstanceAs (Decidable (g.established = true))
private instance (g : Guard) : Decidable (no g) := inferInstanceAs (Decidable (g.established false = true))
private instance (g : Guard) : Decidable (openBy g) := inferInstanceAs (Decidable (g.established = false ∧ g.established false = false))

theorem indication_discussion_and_hearing_have_distinct_participants_and_timing :
  yes (assessment.owed key) ∧ yes (assessment.assessed key) ∧ yes discussion.occurred ∧
  yes (capablePatient.clinical.owed capablePatient.key) ∧ no capablePatient.required ∧
  yes proxyDiscussion.occurred ∧ no ({ discussion with discussion := { discussion.discussion with recipient := "Fremde Person" } } : Discussion).occurred ∧
  yes opportunity.shouldOffer ∧ yes opportunity.offered ∧ no delayed.shouldOffer ∧
  yes wrongConclusion.shouldOffer ∧ openBy wrongConclusion.offered ∧
  openBy ({ opportunity with possibleWithoutSubstantialDelay := .unknown } : Opportunity).shouldOffer := by decide

theorem consent_and_adverse_decisions_use_separate_risk_and_urgency_conditions :
  yes consent.needsApproval ∧ yes consent.emergencyPermission ∧ yes withholding.needsApproval ∧
  yes withdrawal.needsApproval ∧ no withholding.emergencyPermission ∧ no withdrawal.emergencyPermission ∧
  no noIndication.needsApproval ∧ no transientHarm.needsApproval ∧ openBy risksUnknown.needsApproval ∧
  no authorityLate.needsApproval ∧ openBy authorityOpen.needsApproval ∧
  openBy ({ withdrawal with proposal := { withdrawal.proposal with priorConsent := none } } : ReviewFacts).needsApproval ∧
  openBy ({ withholding with risk := consent.risk } : ReviewFacts).needsApproval := by decide

theorem concurrence_binds_exact_will_doctor_measure_and_direction :
  yes (agreeable withholding).agreementDispenses ∧ no (agreeable withholding).needsApproval ∧
  openBy (wrongAgreement withholding).agreementDispenses ∧ openBy (wrongAgreement withholding).needsApproval ∧
  yes withholding.mustGrant ∧ no (agreeable withholding).mustGrant ∧
  no ({ withholding with proposal := { withholding.proposal with will := wishes .consent } } : ReviewFacts).mustGrant := by decide

theorem judicial_announcement_period_and_hearing_use_the_correct_procedure :
  yes (ordinaryApproval.effective consent.proposal) ∧ ordinaryApproval.effectTime consent.proposal = some 83 ∧
  yes (elapsed.effective withholding.proposal) ∧ elapsed.effectTime withholding.proposal = some 112 ∧
  yes (unelapsed.issued withholding.proposal) ∧ no (unelapsed.effective withholding.proposal) ∧
  openBy (wrongDeadline.effective withholding.proposal) ∧ no (wrongOrder.effective withholding.proposal) ∧
  openBy (receiverOpen.effective withholding.proposal) ∧
  yes (procedures.hardPrerequisites withholding.proposal) ∧
  no (({ procedures with interviewedPatient := event "ANHÖRUNG P3" court ctx.person approvalNumber 88 } : ProceduralReview).hardPrerequisites withholding.proposal) := by decide

theorem proxy_requires_written_power_covering_this_exact_decision :
  yes (proxyReview .withholdConsent1829 .yes).needsApproval ∧
  no (proxyReview .grantConsent1829 .yes).needsApproval ∧ no (proxyReview .revokeConsent1829 .yes).needsApproval ∧
  no (proxyReview .withholdConsent1829 .no).needsApproval ∧ openBy (proxyReview .withholdConsent1829 .unknown).needsApproval := by decide

private def caseRow (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"MEDIZINENTSCHEIDUNG-" ++ id, description, findings, some ctx.asOf, [], []⟩

def cases : List PackageCase := [
  caseRow "CLINICAL-DISCUSSION" "Die behandelnde Ärztin prüft bei t40 Gesamtzustand und Prognose. Sie erörtert bei t53 die konkrete medizinisch angezeigte Maßnahme unter Berücksichtigung des Patientenwillens."
    discussion.findings,
  caseRow "CAPABLE-PATIENT" "Die ärztliche Prüfung bleibt eigenständig. Der Patient ist für die konkrete Entscheidung nach rechtlicher Einordnung einwilligungsfähig."
    capablePatient.findings,
  caseRow "CLINICAL-DISCUSSION-WITH-PROXY" "Die konkret entscheidungszuständige bevollmächtigte Person führt bei t55 die Erörterung mit der behandelnden Ärztin."
    proxyDiscussion.findings,
  caseRow "RELATIVE-OR-TRUSTED-PERSON-HEARD" "Die Vertrauensperson erhält bei t43 Gelegenheit zur Äußerung in der bei t51 abgeschlossenen Willensermittlung."
    opportunity.findings,
  caseRow "SIGNIFICANT-DELAY-EXCEPTION" "Die Anhörung wäre nur mit erheblicher Verzögerung möglich."
    delayed.findings,
  caseRow "OTHER-WILL-INVESTIGATION" "Der behauptete frühere Abschluss gehört zu einer anderen Willensermittlung. Die rechtzeitige Äußerungsgelegenheit bleibt offen."
    wrongConclusion.findings,
  caseRow "CONSENT-DANGER-DURING-PERFORMANCE" "Die Maßnahme begründet einen qualifizierten Risikobefund. Einvernehmen fehlt. Auch Aufschub ist nach qualifiziertem Befund gefährlich."
    (consent.findings ++ ordinaryApproval.findings consent.proposal),
  caseRow "HARMS-NOT-LASTING" "Schwerer Schaden wird als Gefahr bejaht, ein längeres Andauern ausdrücklich verneint. Eine begründete Todesgefahr liegt nicht vor."
    transientHarm.findings,
  caseRow "RISK-DURATION-OPEN" "Schwere und begründete Gefahr eines Schadens sind festgestellt. Seine Dauer ist für das konkret betrachtete Risiko offen."
    risksUnknown.findings,
  caseRow "HISTORICAL-AUTHORITY-BEFORE-APPOINTMENT" "Die konkrete Entscheidung stammt von t65. Die für diese Erklärung behauptete Bestellung ist erst ab t71 wirksam."
    authorityLate.findings,
  caseRow "HISTORICAL-AUTHORITY-UNPROVEN" "Die vorgelegte Amtsakte enthält allein einen Befund zum späteren Bewertungszeitpunkt."
    authorityOpen.findings,
  caseRow "WITHHOLD-INDICATED-AND-RISK" "Medizinische Indikation und qualifizierte Gefahr gerade durch Unterbleiben liegen vor. Übereinstimmung mit dem rechtlich festgestellten Willen ist belegt."
    (withholding.findings ++ elapsed.findings withholding.proposal ++ procedures.findings withholding.proposal),
  caseRow "WITHDRAW-PREVIOUS-EFFECTIVE-CONSENT" "Bei t65 wird eine wirksam von der früheren zuständigen Betreuerin bei t56 erklärte Einwilligung widerrufen. Gefahr gerade durch Abbruch ist eingeordnet."
    withdrawal.findings,
  caseRow "NO-INDICATION-FOR-ADVERSE-PATH" "Qualifizierter Gefahrenbefund ist vorgelegt. Die medizinische Indikation zur bezeichneten Maßnahme ist verneint."
    noIndication.findings,
  caseRow "CONCURRENCE-REPLACES-APPROVAL" "Die behandelnde Ärztin und der Betreuer sind sich über die Übereinstimmung der konkreten Nichteinwilligung mit dem festgestellten Patientenwillen einig."
    (agreeable withholding).findings,
  caseRow "FOREIGN-CONCURRENCE" "Das belegt erklärte Einvernehmen bezieht sich auf die Einwilligung. Die Akte betrifft aktuell die Nichteinwilligung."
    (wrongAgreement withholding).findings,
  caseRow "COURT-ORDER-ISSUED-WAITING-PERIOD" "Der Beschluss bei t78 wurde t85 und t92 bekannt gegeben. Die ab der letzten Bekanntgabe rechtlich bestimmte Wartefrist läuft am Stichtag t124 noch."
    (unelapsed.findings withholding.proposal),
  caseRow "WRONG-START-FOR-WAITING-PERIOD" "Die Fristbeurteilung verwendet t85, obwohl rechtlich maßgebliche zweite Bekanntgabe erst t92 erfolgte."
    (wrongDeadline.findings withholding.proposal),
  caseRow "PROXY-SPECIAL-WRITTEN-POWER" "Die schriftliche Vollmacht deckt die beurteilte Entscheidung der Nichteinwilligung ausdrücklich, auch am Abgabezeitpunkt."
    (proxyReview .withholdConsent1829 .yes).findings,
  caseRow "PROXY-WRITTEN-POWER-FOR-DIFFERENT-DECLARATION" "Bei Abgabe liegt eine schriftliche Vollmacht allein für den Widerruf vor. Geprüft wird die Nichteinwilligung."
    (proxyReview .revokeConsent1829 .yes).findings]

end Examples

def package : Package := ⟨"adult-care-medical-decision", "Erörterung des Patientenwillens und gerichtliche Genehmigung nach §§ 1828–1829 BGB", Examples.cases⟩

end GermanLegalLean.BGB.AdultCareMedicalDecision
