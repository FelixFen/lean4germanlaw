import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.UWG.UnreasonableHarassment

open BGB (Branch Package PackageCase)

abbrev generalSource := "uwg.7.1.unreasonable-harassment-inadmissible"
abbrev unwantedSource := "uwg.7.1.2.advertising-despite-recognizable-rejection"
abbrev phoneSource := "uwg.7.2.1.phone-without-consent"
abbrev automaticSource := "uwg.7.2.2.automatic-machine-fax-or-email-without-consent"
abbrev senderSource := "uwg.7.2.3.a.sender-identity-concealed"
abbrev ddgSource := "uwg.7.2.3.b.violation-of-digital-services-act"
abbrev replySource := "uwg.7.2.3.c.no-valid-reply-address"
abbrev emailExceptionSource := "uwg.7.3.email-existing-customer-exception"
abbrev addressObtainedSource := "uwg.7.3.1.address-obtained-in-sale"
abbrev ownSimilarSource := "uwg.7.3.2.own-similar-goods"
abbrev notObjectedSource := "uwg.7.3.3.customer-has-not-objected"
abbrev objectionNoticeSource := "uwg.7.3.4.objection-notice-given"

inductive Channel where
  | phone
  | automaticOrFaxOrEmail
  | message
  | other
  deriving Repr, DecidableEq, BEq

structure Advertising where
  subject : String
  channel : Channel := .other
  recipientIsConsumer : Evidence := .unknown
  recipientIsOtherMarketParticipant : Evidence := .unknown
  hasPriorExpressConsent : Evidence := .unknown
  hasAtLeastPresumedConsent : Evidence := .unknown
  recognizablyUnwanted : Evidence := .unknown
  unreasonableHarassment : Evidence := .unknown
  senderIdentityConcealed : Evidence := .unknown
  violatesDigitalServicesActDuty : Evidence := .unknown
  noValidReplyAddress : Evidence := .unknown
  addressObtainedInSale : Evidence := .unknown
  usesForOwnSimilarGoods : Evidence := .unknown
  customerHasNotObjected : Evidence := .unknown
  objectionNoticeGiven : Evidence := .unknown
  deriving Repr

def Advertising.generalUnreasonable (a : Advertising) : Guard :=
  .fact "Ein Marktteilnehmer wird durch die geschäftliche Handlung in unzumutbarer Weise belästigt"
    a.unreasonableHarassment [generalSource]

def Advertising.unwantedAdvertising (a : Advertising) : Guard :=
  .fact "Es handelt sich um Werbung, obwohl erkennbar ist, dass der angesprochene Marktteilnehmer diese Werbung nicht wünscht"
    a.recognizablyUnwanted [unwantedSource]

def Advertising.phonePerSe (a : Advertising) : Guard := .all [
  .check "Werbung mit einem Telefonanruf" (a.channel == .phone),
  Guard.any [
    .all [
      .fact "Der Anruf erfolgt gegenüber einem Verbraucher" a.recipientIsConsumer [phoneSource],
      .deny (.fact "Der Verbraucher hat vorher ausdrücklich eingewilligt"
        a.hasPriorExpressConsent [phoneSource])],
    .all [
      .fact "Der Anruf erfolgt gegenüber einem sonstigen Marktteilnehmer"
        a.recipientIsOtherMarketParticipant [phoneSource],
      .deny (.fact "Der sonstige Marktteilnehmer hat zumindest mutmaßlich eingewilligt"
        a.hasAtLeastPresumedConsent [phoneSource])]]]

def Advertising.automaticPerSe (a : Advertising) : Guard := .all [
  .check "Werbung unter Verwendung einer automatischen Anrufmaschine, eines Faxgerätes oder elektronischer Post"
    (a.channel == .automaticOrFaxOrEmail),
  .deny (.fact "Eine vorherige ausdrückliche Einwilligung des Adressaten liegt vor"
    a.hasPriorExpressConsent [automaticSource])]

def Advertising.messagePerSe (a : Advertising) : Guard := .all [
  .check "Werbung mit einer Nachricht" (a.channel == .message),
  Guard.any [
    .fact "Bei der Nachricht wird die Identität des Absenders, in dessen Auftrag die Nachricht übermittelt wird, verschleiert oder verheimlicht"
      a.senderIdentityConcealed [senderSource],
    .fact "Bei der Nachricht wird gegen § 6 Absatz 1 des Digitale-Dienste-Gesetzes verstoßen oder der Empfänger wird aufgefordert, eine Website aufzurufen, die gegen diese Vorschrift verstößt"
      a.violatesDigitalServicesActDuty [ddgSource],
    .fact "Bei der Nachricht ist keine gültige Adresse vorhanden, an die der Empfänger eine Aufforderung zur Einstellung solcher Nachrichten richten kann, ohne dass hierfür andere als die Übermittlungskosten nach den Basistarifen entstehen"
      a.noValidReplyAddress [replySource]]]

def Advertising.emailException (a : Advertising) : Guard := .all [
  .check "Werbung unter Verwendung elektronischer Post" (a.channel == .automaticOrFaxOrEmail),
  .fact "Ein Unternehmer hat im Zusammenhang mit dem Verkauf einer Ware oder Dienstleistung von dem Kunden dessen elektronische Postadresse erhalten"
    a.addressObtainedInSale [addressObtainedSource],
  .fact "Der Unternehmer verwendet die Adresse zur Direktwerbung für eigene ähnliche Waren oder Dienstleistungen"
    a.usesForOwnSimilarGoods [ownSimilarSource],
  .fact "Der Kunde hat der Verwendung nicht widersprochen"
    a.customerHasNotObjected [notObjectedSource],
  .fact "Der Kunde wird bei Erhebung der Adresse und bei jeder Verwendung klar und deutlich darauf hingewiesen, dass er der Verwendung jederzeit widersprechen kann, ohne dass hierfür andere als die Übermittlungskosten nach den Basistarifen entstehen"
    a.objectionNoticeGiven [objectionNoticeSource]]

def generalRule (a : Advertising) : Branch String :=
  ⟨"uwg-7-general-unreasonable", [generalSource], a.subject,
    "Die geschäftliche Handlung ist unzulässig", a.generalUnreasonable, none⟩

def unwantedRule (a : Advertising) : Branch String :=
  ⟨"uwg-7-unwanted-advertising", [unwantedSource], a.subject,
    "Dies gilt insbesondere für Werbung, obwohl erkennbar ist, dass der angesprochene Marktteilnehmer diese Werbung nicht wünscht",
    a.unwantedAdvertising, none⟩

def phoneRule (a : Advertising) : Branch String :=
  ⟨"uwg-7-phone-per-se", [phoneSource], a.subject,
    "Unzumutbare Belästigung ist stets anzunehmen (§7 Abs2 Nr1)", a.phonePerSe, none⟩

def automaticRule (a : Advertising) : Branch String :=
  ⟨"uwg-7-automatic-per-se", [automaticSource], a.subject,
    "Unzumutbare Belästigung ist stets anzunehmen (§7 Abs2 Nr2)", a.automaticPerSe, none⟩

def messageRule (a : Advertising) : Branch String :=
  ⟨"uwg-7-message-per-se", [senderSource, ddgSource, replySource], a.subject,
    "Unzumutbare Belästigung ist stets anzunehmen (§7 Abs2 Nr3)", a.messagePerSe, none⟩

def emailExceptionRule (a : Advertising) : Branch String :=
  ⟨"uwg-7-email-exception",
    [emailExceptionSource, addressObtainedSource, ownSimilarSource, notObjectedSource, objectionNoticeSource],
    a.subject,
    "Unzumutbare Belästigung ist bei elektronischer Post nicht anzunehmen (Ausnahme §7 Abs3)",
    a.emailException, none⟩

def Advertising.findings (a : Advertising) : List (Branch String) :=
  [generalRule a, unwantedRule a, phoneRule a, automaticRule a, messageRule a, emailExceptionRule a]

namespace Examples

private def base : Advertising := { subject := "Werbung an M", channel := .other }

private def generalSupported : Advertising := { base with unreasonableHarassment := .yes }

private def generalOpen : Advertising := { base with unreasonableHarassment := .unknown }

private def unwantedSupported : Advertising := { base with recognizablyUnwanted := .yes }

private def phoneConsumer : Advertising := { base with channel := .phone, recipientIsConsumer := .yes, recipientIsOtherMarketParticipant := .no, hasPriorExpressConsent := .no }

private def phoneOther : Advertising := { base with channel := .phone, recipientIsConsumer := .no, recipientIsOtherMarketParticipant := .yes, hasAtLeastPresumedConsent := .no }

private def phoneWithConsent : Advertising := { base with channel := .phone, recipientIsConsumer := .yes, recipientIsOtherMarketParticipant := .no, hasPriorExpressConsent := .yes }

private def automaticSupported : Advertising := { base with channel := .automaticOrFaxOrEmail, hasPriorExpressConsent := .no }

private def messageSender : Advertising := { base with channel := .message, senderIdentityConcealed := .yes, violatesDigitalServicesActDuty := .no, noValidReplyAddress := .no }

private def messageDdg : Advertising := { base with channel := .message, senderIdentityConcealed := .no, violatesDigitalServicesActDuty := .yes, noValidReplyAddress := .no }

private def messageNoReply : Advertising := { base with channel := .message, senderIdentityConcealed := .no, violatesDigitalServicesActDuty := .no, noValidReplyAddress := .yes }

private def emailExceptionSupported : Advertising := { base with channel := .automaticOrFaxOrEmail, hasPriorExpressConsent := .no, addressObtainedInSale := .yes, usesForOwnSimilarGoods := .yes, customerHasNotObjected := .yes, objectionNoticeGiven := .yes }

private def emailExceptionRefuted : Advertising :=
  { emailExceptionSupported with customerHasNotObjected := .no }

private def openBranch (branch : Branch String) : Bool :=
  !branch.supported && !branch.guard.established false

theorem generalUnreasonableCases :
    (generalRule generalSupported).supported = true ∧
    (generalRule { generalSupported with unreasonableHarassment := .no }).supported = false ∧
    (generalRule { generalSupported with unreasonableHarassment := .no }).guard.established false = true ∧
    openBranch (generalRule generalOpen) = true := by decide

theorem unwantedAdvertisingCases :
    (unwantedRule unwantedSupported).supported = true ∧
    (unwantedRule { unwantedSupported with recognizablyUnwanted := .no }).supported = false ∧
    (unwantedRule { unwantedSupported with recognizablyUnwanted := .no }).guard.established false = true ∧
    openBranch (unwantedRule { unwantedSupported with recognizablyUnwanted := .unknown }) = true := by decide

theorem phonePerSeCases :
    (phoneRule phoneConsumer).supported = true ∧
    (phoneRule phoneOther).supported = true ∧
    (phoneRule phoneWithConsent).supported = false ∧
    (phoneRule phoneWithConsent).guard.established false = true ∧
    openBranch (phoneRule { base with channel := .phone }) = true := by decide

theorem automaticPerSeCases :
    (automaticRule automaticSupported).supported = true ∧
    (automaticRule { automaticSupported with hasPriorExpressConsent := .yes }).supported = false ∧
    (automaticRule { automaticSupported with hasPriorExpressConsent := .yes }).guard.established false = true ∧
    openBranch (automaticRule { automaticSupported with hasPriorExpressConsent := .unknown }) = true := by decide

theorem messagePerSeCases :
    (messageRule messageSender).supported = true ∧
    (messageRule messageDdg).supported = true ∧
    (messageRule messageNoReply).supported = true ∧
    (messageRule { base with channel := .message, senderIdentityConcealed := .no, violatesDigitalServicesActDuty := .no, noValidReplyAddress := .no }).supported = false ∧
    (messageRule { base with channel := .message, senderIdentityConcealed := .no, violatesDigitalServicesActDuty := .no, noValidReplyAddress := .no }).guard.established false = true ∧
    openBranch (messageRule { base with channel := .message }) = true := by decide

theorem emailExceptionCases :
    (emailExceptionRule emailExceptionSupported).supported = true ∧
    (emailExceptionRule emailExceptionRefuted).supported = false ∧
    (emailExceptionRule emailExceptionRefuted).guard.established false = true ∧
    openBranch (emailExceptionRule { emailExceptionSupported with objectionNoticeGiven := .unknown }) = true ∧
    (automaticRule emailExceptionSupported).supported = true := by decide

private def demo (id description : String) (a : Advertising) : PackageCase :=
  ⟨"uwg-" ++ id, description, a.findings, none, [],
    ["Die Channelzuordnung und die Einwilligungs-, Widerspruchs- und Hinweisumstände sind festgestellt; Zumutbarkeit und Erkennbarkeit sind als Prämissen angegeben."]⟩

def cases : List PackageCase := [
  demo "7-general-unreasonable" "Ein Marktteilnehmer wird durch die geschäftliche Handlung in unzumutbarer Weise belästigt."
    generalSupported,
  demo "7-general-open" "Ob eine unzumutbare Belästigung vorliegt, ist offen." generalOpen,
  demo "7-unwanted-advertising" "Werbung wird versandt, obwohl erkennbar ist, dass der angesprochene Marktteilnehmer diese Werbung nicht wünscht."
    unwantedSupported,
  demo "7-phone-consumer-no-consent" "Telefonwerbung gegenüber einem Verbraucher ohne vorherige ausdrückliche Einwilligung."
    phoneConsumer,
  demo "7-phone-other-no-presumed-consent" "Telefonwerbung gegenüber einem sonstigen Marktteilnehmer ohne zumindest mutmaßliche Einwilligung."
    phoneOther,
  demo "7-phone-with-consent" "Telefonwerbung gegenüber einem Verbraucher mit vorheriger ausdrücklicher Einwilligung."
    phoneWithConsent,
  demo "7-automatic-without-consent" "Werbung unter Verwendung einer automatischen Anrufmaschine ohne vorherige ausdrückliche Einwilligung des Adressaten."
    automaticSupported,
  demo "7-message-sender-concealed" "Nachrichtenwerbung, bei der die Identität des Absenders verschleiert oder verheimlicht wird."
    messageSender,
  demo "7-message-ddg-violation" "Nachrichtenwerbung, bei der gegen § 6 Abs. 1 DDG verstoßen wird."
    messageDdg,
  demo "7-message-no-valid-reply-address" "Nachrichtenwerbung ohne gültige Adresse zur Aufforderung zur Einstellung solcher Nachrichten."
    messageNoReply,
  demo "7-email-existing-customer-exception" "Werbung unter Verwendung elektronischer Post an einen Bestandskunden; alle Voraussetzungen des § 7 Abs. 3 liegen vor."
    emailExceptionSupported,
  demo "7-email-existing-customer-objected" "Der Kunde hat der Verwendung seiner elektronischen Postadresse widersprochen."
    emailExceptionRefuted
]

end Examples

def package : Package := ⟨"unreasonable-harassment", "Unzumutbare Belästigungen (§ 7 UWG)", Examples.cases⟩

end GermanLegalLean.UWG.UnreasonableHarassment
