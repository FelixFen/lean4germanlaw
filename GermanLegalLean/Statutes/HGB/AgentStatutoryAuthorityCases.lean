import GermanLegalLean.Statutes.HGB.AgentStatutoryAuthority
import GermanLegalLean.Statutes.HGB.CommercialAgentStatusCases

namespace GermanLegalLean.HGB.AgentStatutoryAuthority
namespace Examples

def closingAgent := CommercialAgentStatus.Examples.closing
def mediated := CommercialAgentStatus.Examples.regular
def principalBusiness : CommercialBusiness.Assessment :=
  ⟨⟨"WERK","Werk Nord"⟩,closingAgent.assessment.asOf,.yes,.yes,.no,.yes⟩
def closingGrant : CommercialAuthority.Grant :=
  ⟨principalBusiness,.excluded,closingAgent.operation.business.operator,
    .transactionType "Warenverkauf",.representative,.occurred ⟨date("2026-03-01"),0⟩,.yes,.yes,.yes⟩
def sale : CommercialAuthority.Transaction := ⟨"K17","Warenverkauf",.ordinary,[],.yes⟩
def scope : CommercialAuthority.Review :=
  ⟨closingGrant,closingAgent.principal,closingGrant.agent,"Kundin Hartmann",principalBusiness.atTime,sale,none,[]⟩
def field : FieldCommercialAuthority.Review := ⟨scope,.commercialAgent .yes,.yes,sale.id,.yes,.closeContract,[]⟩
def amendmentPower : FieldCommercialAuthority.ExtraPower :=
  ⟨scope.actingFor,scope.agent,.amendContract,some [sale.id],closingGrant.received,.yes⟩
def collectionPower : FieldCommercialAuthority.ExtraPower := { amendmentPower with kind := .collectPayment }
def loanAct : CommercialAuthority.Transaction := ⟨"D3","Darlehen",.borrowing,[],.yes⟩
def loanPower : CommercialAuthority.SpecialGrant :=
  ⟨scope.actingFor,scope.agent,[.borrowing],some [loanAct.id],closingGrant.received,.yes,.yes⟩

def base : Review := ⟨closingAgent,field,.yes,.yes,[]⟩
def unusual : Review := { base with field := { field with authority := { scope with transaction := { sale with customaryForMandate := .no } } } }
def loan : Review := { base with field := { field with authority := { scope with transaction := loanAct } } }
def specialLoan : Review := { loan with field := { loan.field with authority := { loan.field.authority with specialGrant := some loanPower } } }
def noGrant : Review := { base with field := { field with authority := { scope with grant := { closingGrant with conferredByAuthorisedPerson := .no } } } }
def merchant : Review := { base with principalIsNotMerchant := .no, field := { field with authority := { scope with grant := { closingGrant with merchantBasis := .ordinary, operation := { principalBusiness with requiresCommercialOrganisation := .yes } } } } }
def anotherAgent : Review := { base with field := { field with authority := { scope with agent := "Andere Person" } } }
def classificationOpen : Review := { base with principalIsNotMerchant := .unknown }
def amendment : Review := { base with field := { field with act := .amendContract } }
def amendmentGranted : Review := { amendment with field := { amendment.field with extraPowers := [amendmentPower] } }
def collect : Review := { base with field := { field with act := .collectPayment } }
def collectGranted : Review := { collect with field := { collect.field with extraPowers := [collectionPower] } }
def closingDefect : Review := { base with field := { field with act := .receiveDefectNotice } }
def mediator : Review := { closingDefect with relationship := mediated, field := { closingDefect.field with entrustedToClose := .no } }
def withoutGrant : Review := { mediator with field := { mediator.field with authority := noGrant.field.authority } }
def oneOff : Review := { mediator with relationship := CommercialAgentStatus.Examples.oneOff }
def outsideContract : Review := { mediator with actConcernsPrincipalBusiness := .no }
def goods : Review := { mediator with field := { mediator.field with act := .receiveGoodsAtDisposalNotice } }
def goodsRestricted : Review := { goods with passiveRestrictions := [⟨.yes,.yes,.no⟩] }
def equivalent : Review := { mediator with field := { mediator.field with act := .receiveOtherNotice .yes } }
def ordinaryComplaint : Review := { equivalent with field := { mediator.field with act := .receiveOtherNotice .no } }
def statementOpen : Review := { equivalent with field := { mediator.field with act := .receiveOtherNotice .unknown } }
def hiddenLimit : Review := { mediator with passiveRestrictions := [⟨.yes,.no,.no⟩] }
def knownLimit : Review := { mediator with passiveRestrictions := [⟨.yes,.yes,.no⟩] }
def chargeableLimit : Review := { mediator with passiveRestrictions := [⟨.yes,.no,.yes⟩] }
def unrelatedLimit : Review := { mediator with passiveRestrictions := [⟨.no,.yes,.yes⟩] }
def knowledgeOpen : Review := { mediator with passiveRestrictions := [⟨.yes,.unknown,.no⟩] }
def evidence : Review := { mediator with field := { mediator.field with act := .preserveEvidence .yes } }
def evidenceHiddenLimit : Review := { evidence with passiveRestrictions := hiddenLimit.passiveRestrictions }
def evidenceKnownLimit : Review := { evidence with passiveRestrictions := knownLimit.passiveRestrictions }
def noRight : Review := { evidence with field := { evidence.field with act := .preserveEvidence .no } }
def rightOpen : Review := { evidence with field := { evidence.field with act := .preserveEvidence .unknown } }

set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem section_55_for_nonmerchant_principal_cases :
    (base.section55Applies).established ∧
    (unusual.section55Applies).established ∧
    (loan.section55Applies).established ∧
    (amendment.section55Applies).established ∧
    (mediator.section55Applies).established false ∧
    (noGrant.section55Applies).established false ∧
    (merchant.section55Applies).established false ∧
    (anotherAgent.section55Applies).established false ∧
    !((classificationOpen.section55Applies).established || (classificationOpen.section55Applies).established false) := by decide

theorem statutory_reception_even_without_closing_power_cases :
    (mediator.receptionWithoutClosingPower).established ∧
    (withoutGrant.receptionWithoutClosingPower).established ∧
    (closingDefect.receptionWithoutClosingPower).established false ∧
    (oneOff.receptionWithoutClosingPower).established false ∧
    (outsideContract.receptionWithoutClosingPower).established false := by decide

theorem receive_notice_of_defects_cases :
    (mediator.receivesDefectNotice).established ∧
    (closingDefect.receivesDefectNotice).established ∧
    (hiddenLimit.receivesDefectNotice).established ∧
    (knownLimit.receivesDefectNotice).established false ∧
    (chargeableLimit.receivesDefectNotice).established false ∧
    (goods.receivesDefectNotice).established false ∧
    (oneOff.receivesDefectNotice).established false ∧
    !((knowledgeOpen.receivesDefectNotice).established || (knowledgeOpen.receivesDefectNotice).established false) := by decide

theorem receive_goods_placed_at_disposal_notice_cases :
    (goods.receivesGoodsAtDisposal).established ∧
    (goodsRestricted.receivesGoodsAtDisposal).established false ∧
    (mediator.receivesGoodsAtDisposal).established false := by decide

theorem receive_equivalent_defect_related_declarations_cases :
    (equivalent.receivesEquivalentNotice).established ∧
    (ordinaryComplaint.receivesEquivalentNotice).established false ∧
    !((statementOpen.receivesEquivalentNotice).established || (statementOpen.receivesEquivalentNotice).established false) ∧
    (mediator.receivesEquivalentNotice).established false := by decide

theorem assert_principal_rights_to_preserve_evidence_cases :
    (evidence.mayPreserveEvidence).established ∧
    (evidenceHiddenLimit.mayPreserveEvidence).established ∧
    (noRight.mayPreserveEvidence).established false ∧
    (evidenceKnownLimit.mayPreserveEvidence).established false ∧
    (mediator.mayPreserveEvidence).established false ∧
    !((rightOpen.mayPreserveEvidence).established || (rightOpen.mayPreserveEvidence).established false) := by decide

theorem restriction_opposable_if_known_or_chargeable_cases :
    (knownLimit.restrictionOpposable).established ∧
    (chargeableLimit.restrictionOpposable).established ∧
    (evidenceKnownLimit.restrictionOpposable).established ∧
    (hiddenLimit.restrictionOpposable).established false ∧
    (unrelatedLimit.restrictionOpposable).established false ∧
    (mediator.restrictionOpposable).established false ∧
    !((knowledgeOpen.restrictionOpposable).established || (knowledgeOpen.restrictionOpposable).established false) := by decide

theorem extension_uses_ordinary_and_special_scope_and_extra_powers :
    base.mayClose.established ∧ unusual.mayClose.established false ∧
    loan.mayClose.established false ∧ specialLoan.mayClose.established ∧
    amendment.closingPowerInsufficient.established ∧ amendment.mayAmend.established false ∧
    amendmentGranted.mayAmend.established ∧ collect.mayCollect.established false ∧
    collectGranted.mayCollect.established := by decide

private def row (id details : String) (r : Review) : BGB.PackageCase :=
  let a : CompanyRegister.Assessment := r.relationship.assessment
  ⟨"hgb-agent-statutory-authority-" ++ id,details,[
    a.finding "may-close-for-nonmerchant" [extensionSource] "Der Vertreter darf dieses Geschäft für den Nichtkaufmann abschließen" r.mayClose,
    a.finding "closing-power-insufficient-for-amendment" [extensionSource] "Die Abschlussvollmacht reicht für diese Vertragsänderung allein nicht aus" r.closingPowerInsufficient,
    a.finding "may-amend-for-nonmerchant" [extensionSource] "Die Vertragsänderung ist von einer gesonderten Vollmacht gedeckt" r.mayAmend,
    a.finding "may-collect-for-nonmerchant" [extensionSource] "Die Zahlungsannahme ist von einer Inkassovollmacht gedeckt" r.mayCollect,
    a.finding extensionSource [extensionSource] "§ 55 HGB erfasst die Abschlussvollmacht des Handelsvertreters für den Nichtkaufmann" (r.section55Applies),
    a.finding independenceSource [independenceSource] "Die Empfangsermächtigung greift auch beim Vertreter ohne Abschlussvollmacht" (r.receptionWithoutClosingPower),
    a.finding defectSource [defectSource] "Der Vertreter gilt als zur Entgegennahme der Mängelanzeige ermächtigt" (r.receivesDefectNotice),
    a.finding goodsSource [goodsSource] "Der Vertreter kann die Erklärung zur Bereitstellung der Ware entgegennehmen" (r.receivesGoodsAtDisposal),
    a.finding equivalentSource [equivalentSource] "Der Vertreter kann die vergleichbare Erklärung über Rechte aus mangelhafter Leistung entgegennehmen" (r.receivesEquivalentNotice),
    a.finding evidenceSource [evidenceSource] "Der Vertreter kann das festgestellte Beweissicherungsrecht des Unternehmers geltend machen" (r.mayPreserveEvidence),
    a.finding restrictionSource [restrictionSource] "Die Beschränkung der Ermächtigung wirkt gegenüber dem Dritten" (r.restrictionOpposable)],a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "base" "Der Nichtkaufmann erteilt seinem Handelsvertreter Abschlussvollmacht für gewöhnliche Warenverkäufe." base,
  row "unusual" "Der ungewöhnliche Vorgang wird von der artbezogenen Vollmacht nicht gedeckt." unusual,
  row "loan" "Die Abschlussvollmacht allein erstreckt sich nicht auf ein Darlehen." loan,
  row "special-loan" "Das konkrete Darlehen wird durch eine besondere Vollmacht erfasst." specialLoan,
  row "no-grant" "Die behauptete Abschlussvollmacht wurde nicht erteilt." noGrant,
  row "merchant" "Der Unternehmer ist Kaufmann und fällt unmittelbar unter § 55 HGB." merchant,
  row "another-agent" "Der Handelnde ist eine andere Person als der benannte Handelsvertreter." anotherAgent,
  row "classification-open" "Ob der Auftraggeber Kaufmann ist, ist ungeklärt." classificationOpen,
  row "amendment" "Der Vertreter will den abgeschlossenen Kaufvertrag allein aufgrund der Abschlussvollmacht ändern." amendment,
  row "amendment-granted" "Eine besondere Vollmacht erlaubt dem Vertreter die Änderung dieses Vertrags." amendmentGranted,
  row "collect" "Der Handelsvertreter soll den Kaufpreis ohne Inkassovollmacht entgegennehmen." collect,
  row "collect-granted" "Eine wirksame Inkassovollmacht erfasst die Zahlung auf diesen Vertrag." collectGranted,
  row "closing-defect" "Der Abschlussvertreter erhält eine Mängelrüge." closingDefect,
  row "mediator" "Die Kundin meldet den Mangel beim Handelsvertreter, der den Kaufvertrag nur vermittelt hat." mediator,
  row "without-grant" "Der Vertreter hat keine Abschlussvollmacht erhalten und kann die Mängelrüge wirksam entgegennehmen." withoutGrant,
  row "one-off" "Der Empfänger ist ausschließlich durch einen einzelnen Vermittlungsauftrag gebunden." oneOff,
  row "outside-contract" "Die Meldung betrifft das Geschäft eines anderen Unternehmers." outsideContract,
  row "goods" "Der Dritte erklärt, dass er die mangelhafte Ware zur Verfügung stellt." goods,
  row "goods-restricted" "Dem Dritten ist bekannt, dass der Vertreter diese Erklärung nicht entgegennehmen darf." goodsRestricted,
  row "equivalent" "Die Kundin behält mit einer konkreten Erklärung ihre Mängelrechte vor." equivalent,
  row "ordinary-complaint" "Die Kundin äußert allgemeines Missfallen ohne Mängelrechte anzumelden oder vorzubehalten." ordinaryComplaint,
  row "statement-open" "Der genaue Inhalt und damit die Qualität der sonstigen Erklärung stehen noch nicht fest." statementOpen,
  row "hidden-limit" "Die wirksame interne Beschränkung war der Kundin weder bekannt noch erkennbar." hiddenLimit,
  row "known-limit" "Die Kundin kannte die wirksame Beschränkung der Empfangsermächtigung." knownLimit,
  row "chargeable-limit" "Die Kundin musste die Beschränkung der Empfangsermächtigung kennen." chargeableLimit,
  row "unrelated-limit" "Die bekannte Beschränkung betrifft nur eine andere Befugnis." unrelatedLimit,
  row "knowledge-open" "Ob die Kundin die Beschränkung kannte, ist noch ungeklärt." knowledgeOpen,
  row "evidence" "Der lediglich vermittelnde Vertreter macht ein bestehendes Beweissicherungsrecht des Unternehmers geltend." evidence,
  row "evidence-hidden-limit" "Die nur intern mitgeteilte Beschränkung betrifft die Beweissicherung." evidenceHiddenLimit,
  row "evidence-known-limit" "Dem Dritten ist die wirksame Beschränkung der Beweissicherung bekannt." evidenceKnownLimit,
  row "no-right" "Der Unternehmer hat das geltend gemachte Recht zur Beweissicherung nicht." noRight,
  row "right-open" "Das Bestehen des Beweissicherungsrechts des Unternehmers ist ungeklärt." rightOpen
]

end Examples

def package : BGB.Package :=
  ⟨"agent-statutory-authority","Abschluss-, Empfangs- und Beweissicherungsbefugnisse nach § 91 HGB",Examples.cases⟩

end GermanLegalLean.HGB.AgentStatutoryAuthority
