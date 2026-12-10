import GermanLegalLean.Statutes.HGB.FieldCommercialAuthority
import GermanLegalLean.Statutes.HGB.CommercialAuthorityCases

namespace GermanLegalLean.HGB.FieldCommercialAuthority

namespace Examples

def base := CommercialAuthority.Examples.review
def agent : Review := ⟨base,.commercialAgent .yes,.yes,base.transaction.id,.yes,.closeContract,[]⟩
def fieldEmployee : Review := { agent with role := .commercialEmployee .yes .yes }
def insideEmployee : Review := { agent with role := .commercialEmployee .yes .no }
def agentNoClosing : Review := { agent with entrustedToClose := .no }
def roleOpen : Review := { agent with role := .unresolved }
def unusualSale : Review := { agent with authority := CommercialAuthority.Examples.extraordinary }
def amendment : Review := { agent with act := .amendContract }
def paymentPeriod : Review := { agent with act := .extendPaymentPeriod }
def extraAmendment : ExtraPower := ⟨base.actingFor,base.agent,.amendContract,some [agent.contract],base.grant.received,.yes⟩
def authorisedAmendment : Review := { amendment with extraPowers := [extraAmendment] }
def wrongContract : Review := { authorisedAmendment with contract := "Vertrag B" }
def extraExtension : ExtraPower := { extraAmendment with kind := .extendPaymentPeriod }
def authorisedExtension : Review := { paymentPeriod with extraPowers := [extraExtension] }
def collection : Review := { fieldEmployee with act := .collectPayment }
def extraCollection : ExtraPower := { extraAmendment with kind := .collectPayment }
def authorisedCollection : Review := { collection with extraPowers := [extraCollection] }
def expiredCollection : ExtraPower := { extraCollection with grantedAndSubsisting := .no }
def collectionExpired : Review := { collection with extraPowers := [expiredCollection] }
def defect : Review := { agent with act := .receiveDefectNotice }
def goods : Review := { fieldEmployee with act := .receiveGoodsAtDisposalNotice }
def reservation : Review := { agent with act := .receiveOtherNotice .yes }
def unrelatedNotice : Review := { agent with act := .receiveOtherNotice .no }
def someoneElsesContract : Review := { defect with concludedForPrincipal := .no }
def preservation : Review := { agent with act := .preserveEvidence .yes }
def noRight : Review := { preservation with act := .preserveEvidence .no }
def rightOpen : Review := { preservation with act := .preserveEvidence .unknown }

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem section_54_applies_to_agents_and_entrusted_external_employees :
    agent.mayClose.established ∧ fieldEmployee.mayClose.established ∧ insideEmployee.appliesSection54.established false ∧
    agentNoClosing.appliesSection54.established false ∧ unusualSale.appliesSection54.established ∧
    unusualSale.mayClose.established false := by decide

theorem closing_power_does_not_cover_changes_or_post_contract_extension :
    amendment.closingPowerInsufficient.established ∧ amendment.mayAmend.established false ∧
    paymentPeriod.closingPowerInsufficient.established ∧ paymentPeriod.mayAmend.established false ∧
    authorisedAmendment.mayAmend.established ∧ authorisedExtension.mayAmend.established ∧
    wrongContract.mayAmend.established false := by decide

theorem accepting_payment_requires_collection_authority_in_force :
    collection.mayCollect.established false ∧ authorisedCollection.mayCollect.established ∧
    collectionExpired.mayCollect.established false := by decide

theorem statutory_reception_covers_defect_notices_and_reservations :
    defect.mayReceiveNotice.established ∧ goods.mayReceiveNotice.established ∧ reservation.mayReceiveNotice.established ∧
    unrelatedNotice.mayReceiveNotice.established false ∧ someoneElsesContract.mayReceiveNotice.established false := by decide

theorem evidence_preservation_depends_on_existing_right_of_the_principal :
    preservation.mayPreserveEvidence.established ∧ noRight.mayPreserveEvidence.established false ∧
    !(rightOpen.mayPreserveEvidence.established || rightOpen.mayPreserveEvidence.established false) := by decide

private def row (id details : String) (r : Review) : BGB.PackageCase :=
  let a : CompanyRegister.Assessment := ⟨r.authority.actingFor,r.authority.atTime,r.authority.grant.operation.pinnedVersionApplies⟩
  ⟨"hgb-field-commercial-authority-" ++ id,details,[
    a.finding scopeSource [scopeSource] "§ 54 HGB gilt für die bezeichnete Abschlussvollmacht" r.appliesSection54,
    a.finding "may-close" [scopeSource,CommercialAuthority.ordinarySource] "Die Person kann das Geschäft im Namen des Prinzipals abschließen"
      r.mayClose,
    a.finding amendmentSource [amendmentSource] "Die Abschlussvollmacht allein reicht für die nachträgliche Vertragsänderung nicht aus"
      r.closingPowerInsufficient,
    a.finding "separately-authorised-to-amend" [amendmentSource] "Die Person ist gesondert zur Änderung bevollmächtigt" r.mayAmend,
    a.finding paymentSource [paymentSource] "Die Person ist zur Annahme der Zahlung bevollmächtigt" r.mayCollect,
    a.finding noticeSource [noticeSource] "Die Person gilt für diese Erklärung als empfangsbevollmächtigt" r.mayReceiveNotice,
    a.finding evidenceSource [evidenceSource] "Die Person kann das Recht des Prinzipals auf Beweissicherung geltend machen"
      r.mayPreserveEvidence],a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "commercial-agent" "Der Handelsvertreter schließt ein gewöhnliches Geschäft im Namen des Prinzipals ab." agent,
  row "outside-employee" "Der hierzu betraute Handlungsgehilfe schließt das Geschäft außerhalb des Betriebs ab." fieldEmployee,
  row "inside-only-employee" "Der Handlungsgehilfe ist nicht mit Abschlüssen außerhalb des Betriebs betraut." insideEmployee,
  row "mediation-only" "Der Handelsvertreter ist für diesen Vorgang nur mit der Vermittlung betraut." agentNoClosing,
  row "role-open" "Die Stellung der vertretenden Person lässt sich noch nicht feststellen." roleOpen,
  row "unusual-sale" "Der typische Aufgabenbereich des Handelsvertreters erfasst das ungewöhnliche Geschäft nicht." unusualSale,
  row "amendment" "Der Vertreter hat nur Abschlussvollmacht und will einen bereits abgeschlossenen Vertrag ändern." amendment,
  row "deferred-payment" "Der Vertreter will nachträglich ohne besondere Vollmacht Zahlungsaufschub gewähren." paymentPeriod,
  row "authorised-amendment" "Der Prinzipal hat eine gesonderte Vollmacht für die konkrete Vertragsänderung erteilt." authorisedAmendment,
  row "different-contract" "Die vorgelegte Änderungsvollmacht erfasst einen anderen Vertrag." wrongContract,
  row "authorised-deferment" "Die gesonderte Vollmacht erlaubt, für diesen Vertrag nachträglich eine Zahlungsfrist zu gewähren." authorisedExtension,
  row "payment-without-collection-power" "Der Gehilfe soll den Preis ohne Inkassovollmacht entgegennehmen." collection,
  row "payment-with-collection-power" "Der Gehilfe nimmt die Zahlung mit gültiger Inkassovollmacht entgegen." authorisedCollection,
  row "expired-collection-power" "Die ursprünglich erteilte Inkassovollmacht ist erloschen." collectionExpired,
  row "defect-notice" "Der Käufer zeigt dem Handelsvertreter einen Mangel der Ware an." defect,
  row "goods-at-disposal" "Der Käufer erklärt dem Handlungsgehilfen, dass er die mangelhafte Ware zur Verfügung stellt." goods,
  row "reservation-of-rights" "Die Kundin behält mit einer ähnlichen Erklärung ihre Rechte wegen mangelhafter Leistung vor." reservation,
  row "unrelated-notice" "Die Erklärung bezieht sich nicht auf Rechte wegen einer Schlechtleistung." unrelatedNotice,
  row "contract-of-another-principal" "Die Mängelanzeige gilt einem Vertrag eines anderen Unternehmers." someoneElsesContract,
  row "evidence-preservation" "Der Vertreter macht ein bestehendes Recht des Prinzipals auf Beweissicherung geltend." preservation,
  row "no-right-to-preserve-evidence" "Dem Prinzipal steht das geltend gemachte Recht auf Beweissicherung nicht zu." noRight,
  row "evidence-right-open" "Das Recht des Unternehmers auf Beweissicherung ist ungeklärt." rightOpen
]

end Examples

def package : BGB.Package :=
  ⟨"field-commercial-authority","Abschluss, Änderung, Inkasso und Empfang nach § 55 HGB",Examples.cases⟩

end GermanLegalLean.HGB.FieldCommercialAuthority
