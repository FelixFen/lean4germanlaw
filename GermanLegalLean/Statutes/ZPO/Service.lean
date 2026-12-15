import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.ZPO.Service

open BGB (Branch Package PackageCase)

abbrev definitionSource := "zpo.166.1.1.service-is-delivery-in-prescribed-form"
abbrev exOfficioSource := "zpo.166.2.1.documents-to-be-served-ex-officio"
abbrev retroactiveSource := "zpo.167.1.retroactive-effect-if-service-follows-soon"
abbrev statutoryRepSource := "zpo.170.1.1.service-on-statutory-representative-of-incapable"
abbrev incapableDirectSource := "zpo.170.1.2.service-on-incapable-person-itself-ineffective"
abbrev leaderSource := "zpo.170.2.1.service-on-head-of-non-natural-addressee-suffices"
abbrev agentSource := "zpo.171.1.service-on-authorised-agent-same-effect"
abbrev agentPowerSource := "zpo.171.2.agent-must-present-written-power"
abbrev pendingAgentSource := "zpo.172.1.1.service-on-instance-agent-in-pending-case"
abbrev electronicSource := "zpo.173.4.4.electronic-document-deemed-served-on-fourth-day"
abbrev officeSource := "zpo.174.1.service-by-handover-at-office"
abbrev receiptSource := "zpo.176.1.2.return-receipt-proves-registered-service"
abbrev anywhereSource := "zpo.177.1.personal-handover-wherever-addressee-found"
abbrev substituteSource := "zpo.178.1.1.substitute-service-to-adult-family-member-at-home"
abbrev opponentSubstituteSource := "zpo.178.2.1.no-substitute-service-to-opponent"
abbrev refusalSource := "zpo.179.3.deemed-served-on-unjustified-refusal"
abbrev mailboxSource := "zpo.180.2.deemed-served-on-mailbox-deposit"
abbrev depositSource := "zpo.181.1.4.deemed-served-on-deposit-notice"

def electronicDeemedTick (entryTick : Tick) : Tick := entryTick + 4

structure ServiceCase where
  document : String
  addressee : String
  serviceInPrescribedForm : Evidence := .unknown
  servicePrescribedOrOrdered : Evidence := .unknown
  applicationTick : Tick := 0
  serviceTick : Tick := 0
  retroactivePurpose : Evidence := .unknown
  serviceSoonAfterApplication : Evidence := .unknown
  recipientNotProcessCapable : Evidence := .unknown
  servedStatutoryRepresentative : Evidence := .unknown
  servedIncapableDirectly : Evidence := .unknown
  addresseeNotNaturalPerson : Evidence := .unknown
  servedHead : Evidence := .unknown
  servedTransactionalAgent : Evidence := .unknown
  agentPresentedWrittenPower : Evidence := .unknown
  pendingProceeding : Evidence := .unknown
  servedInstanceAgent : Evidence := .unknown
  electronicEntryTick : Tick := 0
  electronicMailboxOpened : Evidence := .unknown
  proofNotOrLaterReceived : Evidence := .unknown
  handedAtOffice : Evidence := .unknown
  returnReceiptPresent : Evidence := .unknown
  handedWhereFound : Evidence := .unknown
  notFoundAtHomeOrBusiness : Evidence := .unknown
  substituteRecipientCategory : Evidence := .unknown
  substituteIsOpponent : Evidence := .unknown
  unjustifiedRefusal : Evidence := .unknown
  substituteDeliveryImpossible : Evidence := .unknown
  mailboxDeposited : Evidence := .unknown
  depositedWithWrittenNotice : Evidence := .unknown
  deriving Repr

def ServiceCase.electronicDeemed (s : ServiceCase) : Tick := electronicDeemedTick s.electronicEntryTick

def ServiceCase.definition (s : ServiceCase) : Guard := .all [
  .check "Dokument und Zustellungsadressat sind bezeichnet" (!s.document.isEmpty && !s.addressee.isEmpty),
  .fact "Das Dokument wird der Person in der gesetzlich bestimmten Form bekannt gegeben" s.serviceInPrescribedForm [definitionSource]]

def ServiceCase.exOfficioService (s : ServiceCase) : Guard := .all [
  .fact "Die Zustellung des Dokuments ist vorgeschrieben oder gerichtlich angeordnet" s.servicePrescribedOrOrdered [exOfficioSource]]

def ServiceCase.retroactiveEffect (s : ServiceCase) : Guard := .all [
  .fact "Durch die Zustellung soll eine Frist gewahrt oder Verjährung neu beginnen beziehungsweise gehemmt werden" s.retroactivePurpose [retroactiveSource],
  .fact "Die Zustellung erfolgt demnächst nach Eingang des Antrags oder der Erklärung" s.serviceSoonAfterApplication [retroactiveSource],
  .check "Eingang nicht nach der Zustellung" (s.applicationTick ≤ s.serviceTick)]

def ServiceCase.toStatutoryRepresentative (s : ServiceCase) : Guard := .all [
  .fact "Der Empfänger ist nicht prozessfähig" s.recipientNotProcessCapable [statutoryRepSource],
  .fact "Die Zustellung erfolgt an den gesetzlichen Vertreter" s.servedStatutoryRepresentative [statutoryRepSource]]

def ServiceCase.toIncapableIneffective (s : ServiceCase) : Guard := .all [
  .fact "Der Empfänger ist nicht prozessfähig" s.recipientNotProcessCapable [incapableDirectSource],
  .fact "Die Zustellung erfolgt unmittelbar an die nicht prozessfähige Person" s.servedIncapableDirectly [incapableDirectSource]]

def ServiceCase.toHead (s : ServiceCase) : Guard := .all [
  .fact "Der Zustellungsadressat ist keine natürliche Person" s.addresseeNotNaturalPerson [leaderSource],
  .fact "Die Zustellung erfolgt an den Leiter" s.servedHead [leaderSource]]

def ServiceCase.toAgent (s : ServiceCase) : Guard := .all [
  .fact "Die Zustellung erfolgt an den rechtsgeschäftlich bestellten Vertreter" s.servedTransactionalAgent [agentSource]]

def ServiceCase.agentPowerPresented (s : ServiceCase) : Guard := .all [
  .fact "Der Vertreter legt eine schriftliche Vollmacht vor" s.agentPresentedWrittenPower [agentPowerSource]]

def ServiceCase.toInstanceAgent (s : ServiceCase) : Guard := .all [
  .fact "Das Verfahren ist anhängig und ein Prozessbevollmächtigter für den Rechtszug ist bestellt" s.pendingProceeding [pendingAgentSource],
  .fact "Die Zustellung erfolgt an diesen Prozessbevollmächtigten" s.servedInstanceAgent [pendingAgentSource]]

def ServiceCase.electronicDeemedServed (s : ServiceCase) : Guard := .all [
  .fact "Das elektronische Dokument geht in dem eröffneten elektronischen Postfach des Empfängers ein" s.electronicMailboxOpened [electronicSource],
  .deny (.fact "Der Empfänger weist nach, dass das Dokument nicht oder später zugegangen ist" s.proofNotOrLaterReceived [electronicSource])]

def ServiceCase.officeHandover (s : ServiceCase) : Guard := .all [
  .fact "Das Schriftstück wird dem Adressaten oder seinem Vertreter an der Amtsstelle ausgehändigt" s.handedAtOffice [officeSource]]

def ServiceCase.registeredPost (s : ServiceCase) : Guard := .all [
  .fact "Ein unterschriebener Rückschein liegt vor" s.returnReceiptPresent [receiptSource]]

def ServiceCase.personalHandover (s : ServiceCase) : Guard := .all [
  .fact "Das Schriftstück wird der Person an einem Ort übergeben, an dem sie angetroffen wird" s.handedWhereFound [anywhereSource]]

def ServiceCase.substituteAtHome (s : ServiceCase) : Guard := .all [
  .fact "Die Person wird in der Wohnung, Geschäftsraum oder Gemeinschaftseinrichtung nicht angetroffen" s.notFoundAtHomeOrBusiness [substituteSource],
  .fact "Die Annahme erfolgt durch einen erwachsenen Familienangehörigen oder eine andere bezeichnete Person" s.substituteRecipientCategory [substituteSource]]

def ServiceCase.substituteOpponentInvalid (s : ServiceCase) : Guard := .all [
  .fact "Die Ersatzperson nimmt als bezeichnete Person an" s.substituteRecipientCategory [opponentSubstituteSource],
  .fact "Die Ersatzperson ist als Gegner am Rechtsstreit beteiligt" s.substituteIsOpponent [opponentSubstituteSource]]

def ServiceCase.refusalDeemed (s : ServiceCase) : Guard := .all [
  .fact "Die Annahme des Schriftstücks wird unberechtigt verweigert" s.unjustifiedRefusal [refusalSource]]

def ServiceCase.mailboxDeemed (s : ServiceCase) : Guard := .all [
  .fact "Ersatzzustellung nach § 178 Abs. 1 Nr. 1 oder 2 ist nicht ausführbar" s.substituteDeliveryImpossible [mailboxSource],
  .fact "Das Schriftstück wird in den geeigneten Briefkasten eingelegt" s.mailboxDeposited [mailboxSource]]

def ServiceCase.depositDeemed (s : ServiceCase) : Guard := .all [
  .fact "Das Schriftstück wird niedergelegt und eine schriftliche Mitteilung wird in der bezeichneten Weise abgegeben" s.depositedWithWrittenNotice [depositSource]]

def ServiceCase.findings (s : ServiceCase) : List (Branch String) := [
  ⟨"service-definition", [definitionSource], s.addressee, "Zustellung als Bekanntgabe in der bestimmten Form", s.definition, none⟩,
  ⟨"service-ex-officio", [exOfficioSource], s.addressee, "Zustellung von Amts wegen", s.exOfficioService, none⟩,
  ⟨"retroactive-effect", [retroactiveSource], s.addressee, "Wirkung bereits mit Eingang von Antrag oder Erklärung", s.retroactiveEffect, some s.applicationTick⟩,
  ⟨"to-statutory-rep", [statutoryRepSource], s.addressee, "Zustellung an den gesetzlichen Vertreter", s.toStatutoryRepresentative, none⟩,
  ⟨"to-incapable-ineffective", [incapableDirectSource], s.addressee, "Unmittelbare Zustellung an die nicht prozessfähige Person ist unwirksam", s.toIncapableIneffective, none⟩,
  ⟨"to-head", [leaderSource], s.addressee, "Zustellung an den Leiter genügt", s.toHead, none⟩,
  ⟨"to-agent", [agentSource], s.addressee, "Zustellung an den Vertreter mit gleicher Wirkung", s.toAgent, none⟩,
  ⟨"agent-power", [agentPowerSource], s.addressee, "Vorlage der schriftlichen Vollmacht durch den Vertreter", s.agentPowerPresented, none⟩,
  ⟨"to-instance-agent", [pendingAgentSource], s.addressee, "Zustellung an den Prozessbevollmächtigten des Rechtszugs", s.toInstanceAgent, none⟩,
  ⟨"electronic-deemed", [electronicSource], s.addressee, s!"Als zugestellt am Tag {s.electronicDeemed} nach Eingang im Postfach", s.electronicDeemedServed, some s.electronicDeemed⟩,
  ⟨"office-handover", [officeSource], s.addressee, "Zustellung durch Aushändigung an der Amtsstelle", s.officeHandover, none⟩,
  ⟨"registered-post", [receiptSource], s.addressee, "Rückschein als Zustellungsnachweis", s.registeredPost, none⟩,
  ⟨"personal-handover", [anywhereSource], s.addressee, "Übergabe an jedem Ort, an dem die Person angetroffen wird", s.personalHandover, none⟩,
  ⟨"substitute-home", [substituteSource], s.addressee, "Ersatzzustellung an erwachsene Familienperson in der Wohnung", s.substituteAtHome, none⟩,
  ⟨"substitute-opponent-invalid", [opponentSubstituteSource], s.addressee, "Ersatzzustellung an den Gegner ist unwirksam", s.substituteOpponentInvalid, none⟩,
  ⟨"refusal-deemed", [refusalSource], s.addressee, "Gilt mit der Annahmeverweigerung als zugestellt", s.refusalDeemed, some s.serviceTick⟩,
  ⟨"mailbox-deemed", [mailboxSource], s.addressee, "Gilt mit der Einlegung in den Briefkasten als zugestellt", s.mailboxDeemed, some s.serviceTick⟩,
  ⟨"deposit-deemed", [depositSource], s.addressee, "Gilt mit Abgabe der schriftlichen Mitteilung nach Niederlegung als zugestellt", s.depositDeemed, some s.serviceTick⟩]

namespace Examples

def baseCase : ServiceCase := { document := "Klage", addressee := "Anna Adressat", serviceInPrescribedForm := .yes, servicePrescribedOrOrdered := .yes, applicationTick := 2, serviceTick := 5, retroactivePurpose := .yes, serviceSoonAfterApplication := .yes, electronicEntryTick := 10, electronicMailboxOpened := .yes, proofNotOrLaterReceived := .no }
def incapableCase : ServiceCase := { baseCase with addressee := "Ben Unfähig", recipientNotProcessCapable := .yes, servedStatutoryRepresentative := .yes }
def incapableDirectCase : ServiceCase := { baseCase with addressee := "Clara Direkt", recipientNotProcessCapable := .yes, servedIncapableDirectly := .yes }
def companyCase : ServiceCase := { baseCase with addressee := "Firma GmbH", addresseeNotNaturalPerson := .yes, servedHead := .yes }
def agentCase : ServiceCase := { baseCase with addressee := "Dora Vertreten", servedTransactionalAgent := .yes, agentPresentedWrittenPower := .yes, pendingProceeding := .yes, servedInstanceAgent := .yes }
def counterCase : ServiceCase := { baseCase with addressee := "Egon Amt", handedAtOffice := .yes, returnReceiptPresent := .yes, handedWhereFound := .yes }
def substituteCase : ServiceCase := { baseCase with addressee := "Fritz Abwesend", notFoundAtHomeOrBusiness := .yes, substituteRecipientCategory := .yes, substituteIsOpponent := .no }
def opponentCase : ServiceCase := { substituteCase with addressee := "Greta Gegnerersatz", substituteIsOpponent := .yes }
def deemedCase : ServiceCase := { baseCase with addressee := "Hans Verweigerer", unjustifiedRefusal := .yes, substituteDeliveryImpossible := .yes, mailboxDeposited := .yes, depositedWithWrittenNotice := .yes }
def electronicLaterCase : ServiceCase := { baseCase with addressee := "Ida Postfach", proofNotOrLaterReceived := .yes }

theorem basicServiceChecked :
    baseCase.definition.established ∧ baseCase.exOfficioService.established ∧ baseCase.retroactiveEffect.established ∧
    incapableCase.toStatutoryRepresentative.established ∧ incapableDirectCase.toIncapableIneffective.established ∧
    companyCase.toHead.established := by decide

theorem representativeServiceChecked :
    agentCase.toAgent.established ∧ agentCase.agentPowerPresented.established ∧ agentCase.toInstanceAgent.established ∧
    counterCase.officeHandover.established ∧ counterCase.registeredPost.established ∧ counterCase.personalHandover.established := by
  decide

theorem substituteAndDeemedChecked :
    substituteCase.substituteAtHome.established ∧ opponentCase.substituteOpponentInvalid.established ∧
    deemedCase.refusalDeemed.established ∧ deemedCase.mailboxDeemed.established ∧ deemedCase.depositDeemed.established ∧
    baseCase.electronicDeemedServed.established ∧ baseCase.electronicDeemed = 14 ∧
    electronicLaterCase.electronicDeemedServed.established = false := by
  decide

private def demo (id description : String) (s : ServiceCase) : PackageCase :=
  ⟨"zpo-" ++ id, description, s.findings, none, [], ["Form, Adressat und Zustellungsvorgang sind als Prämissen festgestellt."]⟩

def cases : List PackageCase := [
  demo "service-base" "Von Amts wegen zuzustellende Klageschrift mit Rückwirkung und elektronischem Postfach." baseCase,
  demo "service-incapable-rep" "Nicht prozessfähiger Empfänger, Zustellung an den gesetzlichen Vertreter." incapableCase,
  demo "service-incapable-direct" "Unmittelbare Zustellung an die nicht prozessfähige Person." incapableDirectCase,
  demo "service-company" "Nichtnatürlicher Adressat und Zustellung an den Leiter." companyCase,
  demo "service-agent" "Zustellung an Vertreter und Prozessbevollmächtigten mit schriftlicher Vollmacht." agentCase,
  demo "service-counter" "Aushändigung an der Amtsstelle, Rückschein und persönliche Übergabe." counterCase,
  demo "service-substitute" "Ersatzzustellung in der Wohnung an erwachsene Familienperson." substituteCase,
  demo "service-opponent" "Ersatzperson ist Gegnerin des Empfängers." opponentCase,
  demo "service-deemed" "Annahmeverweigerung, Briefkasten und Niederlegung mit Mitteilung." deemedCase,
  demo "service-electronic-late-proof" "Nachweis späteren Zugangs durch die Empfängerin." electronicLaterCase
]

end Examples

def package : Package := ⟨"service",
  "Zustellung (§§ 166–195 ZPO, Kernarten und Ersatzformen)", Examples.cases⟩

end GermanLegalLean.ZPO.Service
