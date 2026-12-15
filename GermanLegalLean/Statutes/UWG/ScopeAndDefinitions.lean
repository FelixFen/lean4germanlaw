import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.UWG.ScopeAndDefinitions

open BGB (Branch Package PackageCase)

abbrev protectionSource := "uwg.1.1.protection-against-unfair-acts"
abbrev publicInterestSource := "uwg.1.1.2.public-interest-undistorted-competition"
abbrev specialPrecedenceSource := "uwg.1.2.special-rules-take-precedence"
abbrev businessDecisionSource := "uwg.2.1.1.business-decision-definition"
abbrev businessActSource := "uwg.2.1.2.business-act-definition"
abbrev marketParticipantSource := "uwg.2.1.3.market-participant-definition"
abbrev competitorSource := "uwg.2.1.4.competitor-definition"
abbrev consumerSource := "uwg.2.3.4.consumer-definition"

structure Assessment where
  subject : String
  behaviourForEnterprise : Evidence := .unknown
  directlyObjectivelyConnected : Evidence := .unknown
  decisionAboutConcludingPaymentRetainingExercising : Evidence := .unknown
  personIsEntrepreneur : Evidence := .unknown
  inConcreteCompetitiveRelation : Evidence := .unknown
  isConsumerBgb13 : Evidence := .unknown
  isOtherProviderOrDemander : Evidence := .unknown
  specialRuleGovernsAspect : Evidence := .unknown
  deriving Repr

/-- Geschäftliche Handlung (§ 2 Abs. 1 Nr. 2): Verhalten zugunsten eines Unternehmens
    mit unmittelbarem und objektivem Zusammenhang zu Absatz, Bezug oder Vertrag. -/
def Assessment.businessActGuard (a : Assessment) : Guard := .all [
  .check "Die beurteilte Person oder Handlung ist bezeichnet" !a.subject.isEmpty,
  .fact "Verhalten einer Person zugunsten des eigenen oder eines fremden Unternehmens vor, bei oder nach einem Geschäftsabschluss"
    a.behaviourForEnterprise [businessActSource],
  .fact "Das Verhalten hängt mit der Förderung des Absatzes oder des Bezugs von Waren oder Dienstleistungen oder mit dem Abschluss oder der Durchführung eines Vertrags über Waren oder Dienstleistungen unmittelbar und objektiv zusammen"
    a.directlyObjectivelyConnected [businessActSource]]

def Assessment.businessActBranch (a : Assessment) : Branch String :=
  ⟨"uwg-2-business-act", [businessActSource], a.subject,
    "Es liegt eine geschäftliche Handlung im Sinne des § 2 Abs. 1 Nr. 2 UWG vor.",
    a.businessActGuard, none⟩

/-- Geschäftliche Entscheidung (§ 2 Abs. 1 Nr. 1): Entscheidung darüber, ob, wie und
    unter welchen Bedingungen ein Geschäft abgeschlossen, eine Zahlung geleistet,
    eine Ware oder Dienstleistung behalten oder abgegeben oder ein vertragliches
    Recht ausgeübt wird. -/
def Assessment.businessDecisionGuard (a : Assessment) : Guard := .all [
  .check "Die beurteilte Entscheidung ist bezeichnet" !a.subject.isEmpty,
  .fact "Entscheidung eines Verbrauchers oder sonstigen Marktteilnehmers darüber, ob, wie und unter welchen Bedingungen er ein Geschäft abschließen, eine Zahlung leisten, eine Ware oder Dienstleistung behalten oder abgeben oder ein vertragliches Recht im Zusammenhang mit einer Ware oder Dienstleistung ausüben will"
    a.decisionAboutConcludingPaymentRetainingExercising [businessDecisionSource]]

def Assessment.businessDecisionBranch (a : Assessment) : Branch String :=
  ⟨"uwg-2-business-decision", [businessDecisionSource], a.subject,
    "Es liegt eine geschäftliche Entscheidung im Sinne des § 2 Abs. 1 Nr. 1 UWG vor.",
    a.businessDecisionGuard, none⟩

/-- Mitbewerber (§ 2 Abs. 1 Nr. 4): Unternehmer in einem konkreten Wettbewerbsverhältnis. -/
def Assessment.competitorGuard (a : Assessment) : Guard := .all [
  .check "Die beurteilte Person ist bezeichnet" !a.subject.isEmpty,
  .fact "Die Person ist Unternehmer" a.personIsEntrepreneur [competitorSource],
  .fact "Die Person steht mit einem oder mehreren Unternehmern als Anbieter oder Nachfrager von Waren oder Dienstleistungen in einem konkreten Wettbewerbsverhältnis"
    a.inConcreteCompetitiveRelation [competitorSource]]

def Assessment.competitorBranch (a : Assessment) : Branch String :=
  ⟨"uwg-2-competitor", [competitorSource], a.subject,
    "Die Person ist Mitbewerber im Sinne des § 2 Abs. 1 Nr. 4 UWG.",
    a.competitorGuard, none⟩

/-- Verbraucher (§ 2 Abs. 3 Nr. 4): Verbraucher entsprechend § 13 BGB. -/
def Assessment.consumerGuard (a : Assessment) : Guard := .all [
  .check "Die beurteilte Person ist bezeichnet" !a.subject.isEmpty,
  .fact "Die Person ist Verbraucher entsprechend § 13 des Bürgerlichen Gesetzbuchs"
    a.isConsumerBgb13 [consumerSource]]

def Assessment.consumerBranch (a : Assessment) : Branch String :=
  ⟨"uwg-2-consumer", [consumerSource], a.subject,
    "Die Person ist Verbraucher entsprechend § 13 BGB im Sinne des § 2 Abs. 3 Nr. 4 UWG.",
    a.consumerGuard, none⟩

/-- Sonstiger Marktteilnehmer (§ 2 Abs. 1 Nr. 3): weitere Person als Anbieter oder
    Nachfrager von Waren oder Dienstleistungen. -/
def Assessment.otherMarketParticipantGuard (a : Assessment) : Guard := .all [
  .check "Die beurteilte Person ist bezeichnet" !a.subject.isEmpty,
  .fact "Die Person ist als Anbieter oder Nachfrager von Waren oder Dienstleistungen tätig"
    a.isOtherProviderOrDemander [marketParticipantSource]]

def Assessment.marketParticipantGuard (a : Assessment) : Guard :=
  .any [a.competitorGuard, a.consumerGuard, a.otherMarketParticipantGuard]

def Assessment.marketParticipantBranch (a : Assessment) : Branch String :=
  ⟨"uwg-2-market-participant", [marketParticipantSource, competitorSource, consumerSource],
    a.subject,
    "Die Person ist Marktteilnehmer im Sinne des § 2 Abs. 1 Nr. 3 UWG.",
    a.marketParticipantGuard, none⟩

/-- Zweckbestimmung (§ 1 Abs. 1): Schutz der Marktteilnehmer und des öffentlichen
    Interesses an unverfälschtem Wettbewerb; hier an das Vorliegen einer
    geschäftlichen Handlung gebunden. -/
def Assessment.purposeProtectionGuard (a : Assessment) : Guard := .all [
  .check "Die beurteilte Handlung ist bezeichnet" !a.subject.isEmpty,
  a.businessActGuard]

def Assessment.purposeProtectionBranch (a : Assessment) : Branch String :=
  ⟨"uwg-1-purpose-protection", [protectionSource, publicInterestSource, businessActSource],
    a.subject,
    "Das UWG schützt Mitbewerber, Verbraucher und sonstige Marktteilnehmer vor unlauteren geschäftlichen Handlungen und zugleich das Interesse der Allgemeinheit an einem unverfälschten Wettbewerb.",
    a.purposeProtectionGuard, none⟩

/-- Vorrang besonderer Vorschriften (§ 1 Abs. 2). -/
def Assessment.specialPrecedenceGuard (a : Assessment) : Guard := .all [
  .check "Die beurteilte Handlung ist bezeichnet" !a.subject.isEmpty,
  .fact "Eine Vorschrift zur Regelung besonderer Aspekte unlauterer geschäftlicher Handlungen geht bei der Beurteilung den Regelungen dieses Gesetzes vor"
    a.specialRuleGovernsAspect [specialPrecedenceSource]]

def Assessment.specialPrecedenceBranch (a : Assessment) : Branch String :=
  ⟨"uwg-1-special-precedence", [specialPrecedenceSource], a.subject,
    "Vorschriften zur Regelung besonderer Aspekte unlauterer geschäftlicher Handlungen gehen den Regelungen dieses Gesetzes vor.",
    a.specialPrecedenceGuard, none⟩

def Assessment.findings (a : Assessment) : List (Branch String) :=
  [a.businessActBranch, a.businessDecisionBranch, a.competitorBranch, a.consumerBranch,
    a.marketParticipantBranch, a.purposeProtectionBranch, a.specialPrecedenceBranch]

namespace Examples

private def base : Assessment := { subject := "A-GmbH" }

private def businessAct : Assessment :=
  { base with behaviourForEnterprise := .yes, directlyObjectivelyConnected := .yes }

private def businessDecision : Assessment :=
  { base with decisionAboutConcludingPaymentRetainingExercising := .yes }

private def competitor : Assessment :=
  { base with personIsEntrepreneur := .yes, inConcreteCompetitiveRelation := .yes }

private def consumer : Assessment :=
  { base with isConsumerBgb13 := .yes }

private def otherParticipant : Assessment :=
  { base with isOtherProviderOrDemander := .yes }

private def specialPrecedence : Assessment :=
  { base with specialRuleGovernsAspect := .yes }

private def openBranch (branch : Branch String) : Bool :=
  !branch.supported && !branch.guard.established false

theorem businessActCases :
    businessAct.businessActBranch.supported = true ∧
    ({ businessAct with behaviourForEnterprise := .no }).businessActBranch.supported = false ∧
    openBranch ({ businessAct with directlyObjectivelyConnected := .unknown }).businessActBranch = true := by
  decide

theorem businessDecisionCases :
    businessDecision.businessDecisionBranch.supported = true ∧
    ({ businessDecision with decisionAboutConcludingPaymentRetainingExercising := .no }).businessDecisionBranch.supported = false ∧
    openBranch ({ businessDecision with decisionAboutConcludingPaymentRetainingExercising := .unknown }).businessDecisionBranch = true := by
  decide

theorem competitorCases :
    competitor.competitorBranch.supported = true ∧
    ({ competitor with inConcreteCompetitiveRelation := .no }).competitorBranch.supported = false ∧
    openBranch ({ competitor with personIsEntrepreneur := .unknown }).competitorBranch = true := by
  decide

theorem consumerCases :
    consumer.consumerBranch.supported = true ∧
    ({ consumer with isConsumerBgb13 := .no }).consumerBranch.supported = false ∧
    openBranch ({ consumer with isConsumerBgb13 := .unknown }).consumerBranch = true := by
  decide

theorem marketParticipantCases :
    competitor.marketParticipantBranch.supported = true ∧
    consumer.marketParticipantBranch.supported = true ∧
    otherParticipant.marketParticipantBranch.supported = true ∧
    openBranch base.marketParticipantBranch = true := by
  decide

theorem purposeProtectionCases :
    businessAct.purposeProtectionBranch.supported = true ∧
    ({ businessAct with behaviourForEnterprise := .no }).purposeProtectionBranch.supported = false ∧
    openBranch ({ businessAct with directlyObjectivelyConnected := .unknown }).purposeProtectionBranch = true := by
  decide

theorem specialPrecedenceCases :
    specialPrecedence.specialPrecedenceBranch.supported = true ∧
    ({ specialPrecedence with specialRuleGovernsAspect := .no }).specialPrecedenceBranch.supported = false ∧
    openBranch ({ specialPrecedence with specialRuleGovernsAspect := .unknown }).specialPrecedenceBranch = true := by
  decide

private def demo (id description : String) (a : Assessment) : PackageCase :=
  ⟨"uwg-" ++ id, description, a.findings, none, [],
    ["Verhalten, Zusammenhang, Unternehmereigenschaft, Wettbewerbsverhältnis, Verbraucherstatus nach § 13 BGB, Anbieter- oder Nachfragereigenschaft und das Vorliegen einer besonderen Vorschrift sind als Fallprämissen festgestellt oder als offen bezeichnet."]⟩

def cases : List PackageCase := [
  demo "2-business-act-yes" "Das Verhalten der A-GmbH dient dem eigenen Unternehmen und hängt unmittelbar und objektiv mit dem Abschluss eines Vertrags zusammen."
    businessAct,
  demo "2-business-act-no" "Das Verhalten dient nicht dem eigenen oder einem fremden Unternehmen."
    { businessAct with behaviourForEnterprise := .no },
  demo "2-business-act-unknown" "Ob ein unmittelbarer und objektiver Zusammenhang besteht, ist ungeklärt."
    { businessAct with directlyObjectivelyConnected := .unknown },
  demo "2-business-decision-yes" "Die Verbraucherin V entscheidet, ob sie die Ware behalten will."
    { businessDecision with subject := "Entscheidung der Verbraucherin V" },
  demo "2-competitor-yes" "M ist Unternehmer und steht mit einem anderen Unternehmer in einem konkreten Wettbewerbsverhältnis."
    { competitor with subject := "Mitbewerber M" },
  demo "2-consumer-yes" "V ist Verbraucher entsprechend § 13 BGB."
    { consumer with subject := "Verbraucherin V" },
  demo "2-market-participant-other-yes" "A ist als Anbieter von Waren tätig, ohne Mitbewerber oder Verbraucher zu sein."
    { otherParticipant with subject := "Anbieter A" },
  demo "1-purpose-protection-yes" "Die Kampagne der A-GmbH ist eine geschäftliche Handlung; das Gesetz schützt die genannten Marktteilnehmer und das öffentliche Interesse an unverfälschtem Wettbewerb."
    { businessAct with subject := "Kampagne der A-GmbH" },
  demo "1-special-precedence-yes" "Eine Vorschrift über einen besonderen Aspekt unlauterer geschäftlicher Handlungen regelt den Sachverhalt und geht dem UWG vor."
    { specialPrecedence with subject := "Besondere Vorschrift für den Vertrieb" },
  demo "1-special-precedence-no" "Eine Vorschrift zur Regelung besonderer Aspekte liegt nicht vor."
    { specialPrecedence with specialRuleGovernsAspect := .no }
]

end Examples

def package : Package :=
  ⟨"scope-and-definitions", "Zweck, Anwendungsbereich und Begriffsbestimmungen nach §§ 1, 2 UWG", Examples.cases⟩

end GermanLegalLean.UWG.ScopeAndDefinitions
