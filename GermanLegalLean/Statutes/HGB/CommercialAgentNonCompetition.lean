import GermanLegalLean.Statutes.HGB.CommercialAgentStatus

namespace GermanLegalLean.HGB.CommercialAgentNonCompetition

abbrev scopeSource := "hgb.90a.1.1.post-contract-commercial-restraint"
abbrev formSource := "hgb.90a.1.1.written-form-of-agreement"
abbrev documentSource := "hgb.90a.1.1.deliver-signed-copy-with-agreed-terms"
abbrev durationSource := "hgb.90a.1.2.maximum-two-years-after-end"
abbrev marketSource := "hgb.90a.1.2.assigned-district-or-customers"
abbrev matterSource := "hgb.90a.1.2.assigned-business-subjects"
abbrev paymentSource := "hgb.90a.1.3.reasonable-compensation-for-restriction-period"
abbrev waiverSource := "hgb.90a.2.1.written-waiver-before-contract-end"
abbrev releaseSource := "hgb.90a.2.1.release-from-payment-after-six-months"
abbrev dismissalSource := "hgb.90a.3.1.termination-for-other-partys-culpable-conduct"
abbrev renunciationSource := "hgb.90a.3.1.written-renunciation-within-one-month"
abbrev mandatorySource := "hgb.90a.4.1.adverse-deviation-barred"

open BGB.AvoidanceGrounds (Moment Observation)
open BGB.Deadlines (Date Holidays Span periodEnd)

inductive ConclusionContext where
  | duringAgency
  | atOrAfterFormalEnd (essentialTermsAlreadyAgreed : Evidence)
  | unresolved
  deriving Repr

inductive Party where
  | agent | principal
  deriving BEq, Repr

structure Document where
  signer : String
  recipient : String
  containsAgreedTerms : Evidence
  handedOver : Observation
  deriving Repr

structure Declaration where
  party : Party
  written : Evidence
  access : Observation
  deriving Repr

structure TerminationNotice where
  party : Party
  access : Observation
  importantReason : Evidence
  reasonIsCulpableConductOfCounterparty : Evidence
  deriving Repr

structure Review where
  relationship : CommercialAgentStatus.Relationship
  concluded : Observation
  conclusionContext : ConclusionContext
  restrictsCommercialActivityAfterEnd : Evidence
  writtenAgreement : Evidence
  document : Document
  contractEnd : Observation
  testedAt : Moment
  originallyAgreedPeriodCovers : Evidence
  assignedDistrict : Evidence
  assignedGroup : Evidence
  assignedSubjectMatter : Evidence
  agreementCoversTestedActivity : Evidence
  remainingValidity : Evidence
  waiver : Declaration
  termination : TerminationNotice
  renunciation : Declaration
  placeForDeclaration : Option String
  holidays : Holidays
  derogatesFromProtection : Evidence
  disadvantageToAgent : Evidence
  effectiveDerogationUnder92c : Evidence
  deriving Repr

def Review.applies (r : Review) : Guard := .all [
  r.relationship.isCommercialAgent,
  r.concluded.seen r.relationship.assessment.asOf "Die konkrete Wettbewerbsabrede wurde geschlossen" [scopeSource],
  .fact "Die Abrede beschränkt eine gewerbliche Tätigkeit nach Vertragsende" r.restrictsCommercialActivityAfterEnd [scopeSource],
  match r.conclusionContext with
  | .duringAgency => .top
  | .atOrAfterFormalEnd essentials => .fact "Wesentliche Regelungen waren bereits während des Vertretervertrags abgestimmt"
      essentials [scopeSource]
  | .unresolved => .fact "Der Abschlusskontext der Abrede ist offen" .unknown [scopeSource]]

def Review.writtenFormHeld (r : Review) : Guard := .all [
  r.applies,
  .fact "Die Abrede wahrt die gesetzliche Schriftform" r.writtenAgreement [formSource]]

def Review.documentDelivered (r : Review) : Guard := .all [
  r.applies,
  .check "Unternehmer hat die Urkunde unterzeichnet und Vertreter ist Empfänger"
    (r.document.signer == r.relationship.principal &&
     r.document.recipient == r.relationship.operation.business.operator),
  .fact "Die Urkunde enthält die Bestimmungen der konkret geprüften Abrede" r.document.containsAgreedTerms [documentSource],
  r.document.handedOver.seen r.relationship.assessment.asOf "Die Urkunde wurde dem Vertreter ausgehändigt" [documentSource]]

def Review.postContractTime (r : Review) (source : String) : Guard := .all [
  .check "Der geprüfte Zeitpunkt liegt bis zum Stichtag" (r.testedAt.noLaterThan r.relationship.assessment.asOf),
  match r.contractEnd with
  | .occurred ended => .check "Der geprüfte Zeitpunkt liegt nach Vertragsende" (!r.testedAt.noLaterThan ended)
  | .absent => .bottom
  | .unknown => .fact "Das Vertragsende ist offen" .unknown [source]
  | .disputed => .fact "Das Vertragsende ist streitig" .disputed [source]]

def lastDay? (start : Date) (span : Span) : Option Date :=
  (periodEnd start .event span).toOption.map (·.lastDay)

def Review.withinDurationLimit (r : Review) : Guard := .all [
  r.applies, r.postContractTime durationSource,
  match r.contractEnd.when?.bind (fun t => lastDay? t.day (.years 2)) with
  | some day => .check "Höchstdauer von zwei Jahren ist nicht abgelaufen" (r.testedAt.noLaterThan ⟨day,86399⟩)
  | none => .fact "Der kalendarische Endtermin ist ungeklärt" .unknown [durationSource]]

def Review.withinMarket (r : Review) : Guard := .all [
  r.applies,
  .any [.fact "Die untersuchte Tätigkeit betrifft den zugewiesenen Bezirk" r.assignedDistrict [marketSource],
    .fact "Die untersuchte Tätigkeit betrifft den zugewiesenen Kundenkreis" r.assignedGroup [marketSource]]]

def Review.withinSubject (r : Review) : Guard := .all [
  r.applies,
  .fact "Der Gegenstand gehört zum Auftrag des Vertreters für den Unternehmer" r.assignedSubjectMatter [matterSource]]

def Review.unreleasedRestriction (r : Review) : Guard := .all [
  r.writtenFormHeld, r.documentDelivered, r.withinDurationLimit, r.withinMarket, r.withinSubject,
  .fact "Der fragliche Zeitpunkt liegt in der ursprünglich vereinbarten Dauer" r.originallyAgreedPeriodCovers [durationSource],
  .fact "Die Abrede umfasst diese konkrete Tätigkeit" r.agreementCoversTestedActivity [scopeSource],
  .fact "Die Abrede ist im geprüften Umfang nach den übrigen Regeln wirksam" r.remainingValidity [scopeSource]]

def Review.waiverEffective (r : Review) : Guard := .all [
  r.writtenFormHeld, r.documentDelivered,
  .check "Der geprüfte Zeitpunkt liegt bis zum Stichtag" (r.testedAt.noLaterThan r.relationship.assessment.asOf),
  .check "Die Erklärung stammt vom Unternehmer" (r.waiver.party == .principal),
  .fact "Der Verzicht ist schriftlich erklärt" r.waiver.written [waiverSource],
  r.waiver.access.seen r.testedAt "Der Verzicht ist dem Vertreter zugegangen" [waiverSource],
  match r.waiver.access.when?, r.contractEnd with
  | some access, .occurred ended => .check "Der Zugang liegt bis zum Ende des Vertrags" (access.noLaterThan ended)
  | _, .absent => .top
  | _, .disputed => .fact "Das Vertragsende ist streitig" .disputed [waiverSource]
  | _, _ => .fact "Der fristgerechte Zugang des Verzichts ist offen" .unknown [waiverSource]]

def Review.waiverReleasesPayment (r : Review) : Guard := .all [
  r.waiverEffective,
  match r.waiver.access.when?.bind (fun t => lastDay? t.day .halfYear) with
  | some day => .check "Sechs Monate seit Zugang des Verzichts sind abgelaufen" (!r.testedAt.noLaterThan ⟨day,86399⟩)
  | none => .fact "Der Ablauf der sechs Monate ist ungeklärt" .unknown [releaseSource]]

def Review.mayRenounceAfterTermination (r : Review) : Guard := .all [
  r.writtenFormHeld, r.documentDelivered,
  .check "Der geprüfte Zeitpunkt liegt bis zum Stichtag" (r.testedAt.noLaterThan r.relationship.assessment.asOf),
  r.termination.access.seen r.testedAt "Die Kündigung ist der Gegenseite zugegangen" [dismissalSource],
  .fact "Die Kündigung erfolgt aus wichtigem Grund" r.termination.importantReason [dismissalSource],
  .fact "Der wichtige Grund beruht auf schuldhaftem Verhalten der Gegenseite"
    r.termination.reasonIsCulpableConductOfCounterparty [dismissalSource]]

def Review.renunciationDeadline? (r : Review) : Option Date := do
  let notice ← r.termination.access.when?
  (BGB.Deadlines.evaluate .statute (.period notice.day .event (.months 1)
    (.declaration r.placeForDeclaration)) r.holidays).lastDay?

def Review.renunciationEffective (r : Review) : Guard := .all [
  r.mayRenounceAfterTermination,
  .check "Die Lossagung stammt von der kündigenden Partei" (r.renunciation.party == r.termination.party),
  .fact "Die Lossagung wahrt die Schriftform" r.renunciation.written [renunciationSource],
  r.renunciation.access.seen r.testedAt "Die Lossagung ging der Gegenseite zu" [renunciationSource],
  match r.termination.access.when?, r.renunciation.access.when? with
  | some notice, some access => .all [
    .check "Die Erklärung ging ab Zugang der Kündigung zu" (notice.noLaterThan access),
    match lastDay? notice.day (.months 1) with
    | some raw => if access.noLaterThan ⟨raw,86399⟩ then .top else
        match r.renunciationDeadline? with
        | some day => .check "Die Erklärung ging bis zum maßgeblichen Fristende zu" (access.noLaterThan ⟨day,86399⟩)
        | none => .fact "Eine für die Erklärung maßgebliche Fristverlängerung ist offen" .unknown [renunciationSource]
    | none => .fact "Das kalendarische Fristende ist ungeklärt" .unknown [renunciationSource]]
  | _, _ => .fact "Die Reihenfolge der Erklärungen ist ungeklärt" .unknown [renunciationSource]]

def Review.restrictionInForce (r : Review) : Guard :=
  .all [r.unreleasedRestriction,r.waiverEffective.deny,r.renunciationEffective.deny]

def Review.compensationObligation (r : Review) : Guard :=
  .all [r.unreleasedRestriction,r.renunciationEffective.deny,r.waiverReleasesPayment.deny]

def Review.adverseDeviationBarred (r : Review) : Guard := .all [
  r.applies,
  .fact "Die Vereinbarung weicht vom gesetzlichen Schutz des § 90a ab" r.derogatesFromProtection [mandatorySource],
  .fact "Die Abweichung ist für den Handelsvertreter nachteilig" r.disadvantageToAgent [mandatorySource],
  .deny (.fact "Eine zulässige, wirksam vereinbarte Abweichung nach § 92c erfasst die Regelung"
    r.effectiveDerogationUnder92c [mandatorySource])]

end GermanLegalLean.HGB.CommercialAgentNonCompetition
