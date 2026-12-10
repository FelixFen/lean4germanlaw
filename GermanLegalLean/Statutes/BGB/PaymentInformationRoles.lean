import GermanLegalLean.Statutes.BGB.PaymentInformationTerritory

namespace GermanLegalLean.BGB.PaymentInformationRoles

open PaidBusinessManagement (fact gap chronology ordered)
open PaymentInformationTerritory (InformationTopic)
open PaymentServiceScope (Reference Target)
open PerformanceBreach (Occurrence)
open Obligations (Datum)

abbrev ordinarySource := "bgb.675d.1.1.ordinary-provider-information-under-article-248"
abbrev initiatingSource := "bgb.675d.2.1.payment-initiation-provider-specific-information"
abbrev accountSource := "bgb.675d.2.2.account-information-provider-specific-information"
abbrev agreementSource := "bgb.675d.2.2.agreement-on-form-and-time-of-account-information"
abbrev burdenSource := "bgb.675d.3.1.provider-bears-proof-of-disputed-compliance"

inductive ProviderRole where
  | ordinary | initiating | accountInformation
  deriving BEq, DecidableEq, Repr

def ProviderRole.source : ProviderRole → String
  | .ordinary => ordinarySource
  | .initiating => initiatingSource
  | .accountInformation => accountSource

def ProviderRole.matches (r : ProviderRole) (b : PaymentServiceScope.Basis) : Guard :=
  match b with
  | .paymentService p =>
    match p.services with
    | .initiation => .check "Der konkret abgegrenzte Dienst ist der bezeichnete Zahlungsauslösedienst" (r == .initiating)
    | .accountInformation _ => .check "Der konkret abgegrenzte Dienst ist der bezeichnete Kontoinformationsdienst" (r == .accountInformation)
    | .unknown => gap r.source "Einordnung der konkreten Dienstleisterrolle"
    | .disputed => fact r.source "Einordnung der konkreten Dienstleisterrolle ist streitig" .disputed
    | _ => .check "Zahlungsdienstleister erbringt einen anderen konkret eingeordneten Zahlungsdienst" (r == .ordinary)
  | .electronicMoney _ => .check "Die bezeichnete Aufgabe betrifft einen Vertrag über E-Geld" (r == .ordinary)
  | .unknown => gap r.source "Gegenstand dieses Dienstleisters und Zahlungsdienstvertrags"
  | .disputed => fact r.source "Rechtliche Abgrenzung dieses Dienstleisters ist streitig" .disputed
  | .other => .bottom

inductive FrameworkItem where
  | providerAndRegistry | useOfService | maximumExecutionTime | feesInterestAndRates | communication
  | safeguardsAndLiability | pullRefund | amendmentsAndExit | applicableLawAndForum | complaints
  deriving BEq, DecidableEq, Repr

inductive SingleItem where
  | identification | maximumExecutionTime | costs | conversion | relevantFramework (detail : FrameworkItem)
  deriving BEq, DecidableEq, Repr

inductive Topic where
  | frameworkPrecontract (detail : FrameworkItem)
  | ongoingAccessToTerms
  | beforeExecutionMaximumTime | beforeExecutionCosts
  | afterFrameworkDebit | afterFrameworkReceipt
  | changedProviderDetails | adverseRateChange
  | smallInstrumentBasic | smallInstrumentTransactionReference | smallInstrumentBalanceReview
  | standAlonePrecontract (detail : SingleItem)
  | afterStandAloneOrder | afterStandAloneReceipt
  | initiatingContact
  | initiatingOutcome
  deriving BEq, DecidableEq, Repr

def Topic.geography (t : Topic) : InformationTopic :=
  match t with
  | .frameworkPrecontract .maximumExecutionTime | .standAlonePrecontract (.relevantFramework .maximumExecutionTime) =>
    .precontractFrameworkMaximumTime
  | .beforeExecutionMaximumTime => .beforeExecutionMaximumTime
  | .standAlonePrecontract .maximumExecutionTime => .precontractSingleMaximumTime
  | .frameworkPrecontract .pullRefund | .standAlonePrecontract (.relevantFramework .pullRefund) => .precontractFrameworkPullRefund
  | _ => .rest

def Topic.informedBy (t : Topic) (r : ProviderRole) : Bool :=
  match r,t with
  | .ordinary,.initiatingContact | .ordinary,.initiatingOutcome => false
  | .ordinary,_ => true
  | .initiating,.standAlonePrecontract _ | .initiating,.initiatingContact | .initiating,.initiatingOutcome => true
  | .accountInformation,.frameworkPrecontract _ | .accountInformation,.standAlonePrecontract _ => true
  | _,_ => false

inductive AgreementMode where
  | framework | eventUnderFramework | standAlone | unknown | disputed
  deriving BEq, DecidableEq, Repr

def Topic.applicableMode (t : Topic) (role : ProviderRole) (mode : AgreementMode) : Guard :=
  if role == .accountInformation then .top
  else
    let fits := match t with
      | .frameworkPrecontract _ | .ongoingAccessToTerms | .changedProviderDetails | .adverseRateChange =>
        mode == .framework || mode == .eventUnderFramework
      | .beforeExecutionMaximumTime | .beforeExecutionCosts | .afterFrameworkDebit | .afterFrameworkReceipt =>
        mode == .eventUnderFramework
      | .smallInstrumentBasic | .smallInstrumentTransactionReference | .smallInstrumentBalanceReview => true
      | _ => mode == .standAlone
    match mode with
    | .unknown => gap role.source "Zahlungsdiensterahmenvertrag oder eigenständiger Einzelzahlungsvertrag"
    | .disputed => fact role.source "Zuordnung zu einem Zahlungsdiensterahmenvertrag ist streitig" .disputed
    | _ => .check "Vertrag oder einzelner Zahlungsvorgang gehört zur einschlägigen Formgruppe" fits

inductive UserSide where
  | statutoryParty | payer | payee
  deriving BEq, DecidableEq, Repr

def Topic.side (t : Topic) (r : ProviderRole) (toPayee : Bool) : UserSide :=
  match t with
  | .beforeExecutionMaximumTime | .beforeExecutionCosts | .afterFrameworkDebit | .afterStandAloneOrder | .initiatingContact => .payer
  | .afterFrameworkReceipt | .afterStandAloneReceipt => .payee
  | .initiatingOutcome => if toPayee then .payee else .payer
  | .standAlonePrecontract _ => if r == .initiating then .payer else .statutoryParty
  | _ => .statutoryParty

structure Inquiry where
  ctx : PaymentInformationTerritory.Context
  role : ProviderRole
  mode : AgreementMode
  payer : Datum String := .unknown
  payee : Datum String := .unknown
  isActualProviderForExactlyThisTask : Evidence := .unknown
  deriving Repr

def Inquiry.addresses (q : Inquiry) (side : UserSide) (recipient : String) : Guard :=
  let selected := match side with
    | .statutoryParty => Datum.found q.ctx.contract.ref.user
    | .payer => q.payer
    | .payee => q.payee
  selected.checked "Zahlungsdienstnutzer, Zahler oder Zahlungsempfänger dieser konkreten Information" [q.role.source] fun correct =>
    .check "Information gehört zum tatbestandsmäßig bezeichneten Empfänger" (!correct.isEmpty && recipient == correct)

def Inquiry.initiatingTerritorialScope (q : Inquiry) : Guard :=
  match q.role,q.ctx.territory with
  | .initiating,.transaction t =>
    let src := PaymentInformationTerritory.mixedSource
    let site := Guard.any ((t.sites.filter (fun p => p.role == .initiatingProvider &&
      p.entity == q.ctx.contract.ref.serviceProvider)).map (fun p => p.inRegion t.payment src true) ++ [t.possibleUnlisted src])
    .all [t.bound q.ctx.contract.ref q.ctx.payment src,
      .any [.deny t.mixedProviders,.all [t.mixedProviders,site,
        .assumed "Bei gemischter Beteiligung erfasst die Regel nach dem durch die Gesetzesbegründung getragenen Profil den im EWR belegenen Zahlungsauslösedienstleister" true [src]]]]
  | _,_ => .top

def Inquiry.bound (q : Inquiry) : Guard := .all [
  q.ctx.bound q.role.source,
  q.ctx.subtitleApplies (if q.role == .accountInformation then .accountInformationNotice else .remainingPaymentSubtitle),
  q.role.matches q.ctx.contract.basis,
  q.initiatingTerritorialScope,
  fact q.role.source "Der bezeichnete Dienstleister hat für diesen Vertrag und Gegenstand tatsächlich die geprüfte Rolle"
    q.isActualProviderForExactlyThisTask]

structure Requirement where
  scope : Reference
  identifier : String
  topic : Topic
  addressee : String
  forPayeeWhenApplicable : Bool := false
  triggeredByExactArticle248Condition : Evidence := .unknown
  deriving Repr

def Requirement.owed (r : Requirement) (q : Inquiry) : Guard := .all [
  q.bound,
  .check "Konkrete Informationsanforderung ist dem geprüften Vertragsbestandteil zugeordnet"
    (!r.identifier.isEmpty && r.scope == q.ctx.contract.ref),
  .check "Für den Anbieter gilt die konkrete Unterrichtungspflicht aus dem bezeichneten Bereich des Art. 248 EGBGB"
    (r.topic.informedBy q.role),
  r.topic.applicableMode q.role q.mode,
  q.addresses (r.topic.side q.role r.forPayeeWhenApplicable) r.addressee,
  q.ctx.informationPermittedByTerritory r.topic.geography,
  fact q.role.source "Die weiteren tatbestandlichen Einzelvoraussetzungen dieser Informationsposition nach Art. 248 EGBGB sind festgestellt"
    r.triggeredByExactArticle248Condition]

inductive LanguageBasis where
  | officialInEeaStateOfOffer (lawfullyOfficialThere : Evidence)
  | otherwiseAgreed (agreementWithThisUser : Evidence)
  | unknown | disputed
  deriving Repr

def LanguageBasis.passes (l : LanguageBasis) (src : String) : Guard :=
  match l with
  | .officialInEeaStateOfOffer lawfully => fact src "Information in einer Amtssprache des EWR-Staates des Angebots" lawfully
  | .otherwiseAgreed agreement => fact src "Eine andere konkrete Sprache wurde für diese Unterrichtung vereinbart" agreement
  | .unknown => gap src "Maßgebliche Sprache der Unterrichtung"
  | .disputed => fact src "Vereinbarung oder zulässige Sprache der Unterrichtung ist streitig" .disputed

inductive Medium where
  | paper
  | durable (accessibleToSaveAndReproduce : Evidence)
  | accessible (concretelyEasyToAccess : Evidence)
  | unknown | disputed
  deriving Repr

def Medium.durableOrPaper (m : Medium) (src : String) : Guard :=
  match m with
  | .paper => fact src "Inhalt wurde in Papierform bereitgestellt" .yes
  | .durable retained =>
    fact src "Empfänger kann das konkret bereitgestellte Dokument ausreichend lange speichern und unverändert reproduzieren" retained
  | .accessible _ => fact src "Die konkret bereitgestellte Information besteht in Papierform oder auf dauerhaftem Datenträger" .no
  | .unknown => gap src "Papierform oder hinreichend dauerhafter Datenträger"
  | .disputed => fact src "Form der Unterrichtung ist streitig" .disputed

def Medium.easilyAccessible (m : Medium) (src : String) : Guard :=
  match m with
  | .accessible good => fact src "Information ist in leicht zugänglicher Form bereitgestellt" good
  | _ => m.durableOrPaper src

structure Presentation where
  language : LanguageBasis
  medium : Medium
  inSimpleWords : Evidence := .unknown
  clearAndUnderstandable : Evidence := .unknown
  deriving Repr

def Presentation.generalForm (f : Presentation) (src : String) : Guard := .all [
  f.language.passes src,
  fact src "Information und Vertragsbedingungen sind in einfach verständlichen Worten abgefasst" f.inSimpleWords,
  fact src "Unterrichtung und Vertragsbedingungen sind klar und verständlich" f.clearAndUnderstandable]

inductive TimingKind where
  | precontract | preInitiation | beforeExecution | afterExecution | afterInitiation
  | afterFrameworkConclusion | afterDebitOrOrderAccess | afterOrderAccess | afterChange | accessibleOngoing
  deriving BEq, DecidableEq, Repr

def Topic.defaultTiming : Topic → TimingKind
  | .frameworkPrecontract _ | .standAlonePrecontract _ | .smallInstrumentBasic => .precontract
  | .ongoingAccessToTerms | .smallInstrumentBalanceReview => .accessibleOngoing
  | .initiatingContact => .preInitiation
  | .beforeExecutionMaximumTime | .beforeExecutionCosts => .beforeExecution
  | .initiatingOutcome => .afterInitiation
  | .smallInstrumentTransactionReference | .afterFrameworkReceipt | .afterStandAloneReceipt => .afterExecution
  | .afterFrameworkDebit => .afterDebitOrOrderAccess
  | .afterStandAloneOrder => .afterOrderAccess
  | .changedProviderDetails | .adverseRateChange => .afterChange

def TimingKind.before : TimingKind → Bool
  | .precontract | .preInitiation | .beforeExecution => true
  | _ => false

structure ReferenceEvent where
  scope : Reference
  payment : String
  forRequirement : String
  event : Occurrence
  kind : TimingKind
  legallyTheExactReferenceEvent : Evidence := .unknown
  deriving Repr

def ReferenceEvent.identified (e : ReferenceEvent) (r : Requirement) (q : Inquiry) (src : String) : Guard := .all [
  .check "Rechtlich maßgeblicher Zeitpunkt ist genau der Informationsposition, der Zahlung und deren Gegenstand zugeordnet"
    (e.scope == r.scope && e.payment == q.ctx.payment && e.forRequirement == r.identifier && !e.event.name.isEmpty),
  e.event.observed q.ctx.contract.asOf "Das konkret zugeordnete Ereignis für die Informationsfrist ist festgestellt" [src],
  fact src "Zeitpunkt gilt nach rechtlicher Prüfung für die konkret bezeichnete Unterrichtung"
    e.legallyTheExactReferenceEvent]

def ReferenceEvent.matchesFrameworkConclusion (e : ReferenceEvent) (q : Inquiry) (src : String) : Guard :=
  let actual := q.ctx.contract.concluded
  .all [q.ctx.contract.bound src,
    .check "Fernkommunikations-Nachholung gehört zum tatsächlichen Abschluss genau dieses Rahmenvertrags"
      (e.event.name == actual.name),
    if e.event.name == actual.name && e.event.atTime != actual.atTime then
      fact src "Für denselben Abschluss sind widersprüchliche Zeitpunkte belegt" .disputed
    else .top]

structure AccountAgreement where
  scope : Reference
  requirement : String
  actor : String
  user : String
  agreed : Occurrence
  suppliedMediumIsAgreed : Evidence := .unknown
  availableInTheAgreedTime : Evidence := .unknown
  validlyAgreedThisSpecificFormAndTime : Evidence := .unknown
  atSharedMoment : Evidence := .unknown
  deriving Repr

def AccountAgreement.admissible (a : AccountAgreement) (r : Requirement) (q : Inquiry) : Guard := .all [
  q.bound,
  .check "Form- und Zeitabrede gehört zur konkret betroffenen Kontoauskunft und deren Parteien"
    (q.role == .accountInformation && a.scope == r.scope && a.requirement == r.identifier &&
      a.actor == q.ctx.contract.ref.serviceProvider && a.user == r.addressee && !a.agreed.name.isEmpty),
  a.agreed.observed q.ctx.contract.asOf "Die konkrete Form und der konkrete Zeitpunkt wurden tatsächlich vereinbart" [agreementSource],
  fact agreementSource "Die Vereinbarung ist für genau diese Unterrichtung rechtlich wirksam"
    a.validlyAgreedThisSpecificFormAndTime]

inductive DeliveryPolicy where
  | statutory (ground : ReferenceEvent) (legallyTimely : Evidence) (orderingAtSharedMoment : Evidence)
  | availableOnRequest (relatesToTheConcreteRequest : Evidence)
  | remoteException (ground : ReferenceEvent) (requestAndChannelPreventedPriorDisclosure : Evidence)
      (suppliedPromptly : Evidence) (orderingAtSharedMoment : Evidence)
  | agreedOtherFrameworkMethod (agreementForThisRequirement : Evidence) (timingLawfullyInspected : Evidence)
      (monthlyAndUnchangedWhereRequired : Evidence) (applicableFormMet : Evidence)
  | accountAgreement (terms : AccountAgreement)
  | accountWithoutAgreement (noSpecificAgreementApplies : Evidence) (lawfulFormAndTimingForThisCase : Evidence)
  | unknown | disputed
  deriving Repr

structure Disclosure where
  scope : Reference
  requirement : String
  payment : String
  provider : String
  receiver : String
  provided : Occurrence
  form : Presentation
  policy : DeliveryPolicy
  readyToAccessForThisPerson : Evidence := .unknown
  coversAllMaterialInformationOfThisPosition : Evidence := .unknown
  paperOrDurableRequestedForSinglePayment : Evidence := .unknown
  deriving Repr

def Disclosure.standardMedium (d : Disclosure) (r : Requirement) (q : Inquiry) (src : String) : Guard :=
  if r.topic == .smallInstrumentBalanceReview then d.form.medium.easilyAccessible src
  else if q.role == .initiating || q.mode == .standAlone then
    let requested := fact src "Empfänger verlangte Papierform oder dauerhaften Datenträger für die Einzelzahlung"
      d.paperOrDurableRequestedForSinglePayment
    .any [d.form.medium.durableOrPaper src,
      .all [.deny requested,d.form.medium.easilyAccessible src]]
  else d.form.medium.durableOrPaper src

def Disclosure.ordinarilyTimed (d : Disclosure) (r : Requirement) (q : Inquiry) (e : ReferenceEvent)
    (timely orderAtShared : Evidence) : Guard :=
  let src := q.role.source
  let wanted := r.topic.defaultTiming
  .all [e.identified r q src,
    .check "Ereignis ist als maßgeblicher Fristbeginn oder Fristende für diesen Informationspunkt eingeordnet" (e.kind == wanted),
    chronology src [e.event,d.provided],
    (if wanted.before then ordered src "Die konkrete Unterrichtung erfolgt vor dem maßgeblichen Ereignis" d.provided e.event orderAtShared
     else if e.event.name == d.provided.name && e.event.atTime == d.provided.atTime then
       fact src "Die tatsächliche automatisch verbundene Information ging bei derselben Zeitmarke nach dem einschlägigen Vorgang zu"
         orderAtShared
     else ordered src "Unterrichtung folgt auf das einschlägige Ereignis" e.event d.provided orderAtShared),
    fact src "Der Abstand entspricht der für diese Pflicht maßgeblichen Rechtzeitigkeit oder Unverzüglichkeit" timely,
    d.standardMedium r q src]

def Disclosure.presents (d : Disclosure) (r : Requirement) (q : Inquiry) : Guard :=
  let src := q.role.source
  .all [r.owed q,
    .check "Ergebnis ist der konkreten Frage, Zahlung und beiden Beteiligten zugeordnet"
      (d.scope == r.scope && d.requirement == r.identifier && d.payment == q.ctx.payment &&
        d.provider == q.ctx.contract.ref.serviceProvider && d.receiver == r.addressee && !d.provided.name.isEmpty),
    d.provided.observed q.ctx.contract.asOf "Tatsächliches Bereitstellen oder Übermitteln der bezeichneten Informationen" [src],
    fact src "Konkrete Information ist für den identifizierten Empfänger verfügbar" d.readyToAccessForThisPerson,
    fact src "Mitteilung deckt die konkret geforderte Informationsposition inhaltlich vollständig ab"
      d.coversAllMaterialInformationOfThisPosition,
    match d.policy with
    | .statutory e timely atShared => .all [
      .check "Die gesetzliche Standardform ist diesem gewöhnlichen oder initiierenden Zahlungsdienst zugeordnet"
        (q.role != .accountInformation),
      d.form.generalForm src,d.ordinarilyTimed r q e timely atShared]
    | .availableOnRequest demand => .all [
      .check "Verfügbarkeit betrifft den besonderen Informationszugang während der Laufzeit oder die Kleinbetragsprüfung"
        (r.topic.defaultTiming == .accessibleOngoing),
      fact src "Bereitstellung erfolgt zu genau der einschlägigen Nachfrage oder Kontrollmöglichkeit" demand,
      d.form.generalForm src,d.standardMedium r q src]
    | .remoteException e channel timely atShared => .all [
      .check "Sonderweg betrifft vorausgesetzte vorvertragliche Angaben nach § 4 Abs. 2 oder § 13 Abs. 4 Art. 248 EGBGB"
        (q.role == .ordinary && match r.topic with
          | .frameworkPrecontract _ => e.kind == .afterFrameworkConclusion
          | .standAlonePrecontract _ => e.kind == .afterExecution
          | _ => false),
      e.identified r q src,
      (if e.kind == .afterFrameworkConclusion then e.matchesFrameworkConclusion q src else .top),
      fact src "Der Verbraucher oder andere Zahlungsdienstnutzer verlangte das konkrete Fernkommunikationsmittel, das die vorherige Mitteilung nicht gestattete" channel,
      ordered src "Nachgereichte Information liegt nach dem gesetzlich maßgeblichen Abschluss oder der Zahlungsausführung"
        e.event d.provided atShared,
      fact src "Die Nachholung nach dem einschlägigen Ereignis ist unverzüglich" timely,
      d.form.generalForm src,d.standardMedium r q src]
    | .agreedOtherFrameworkMethod agreement timing monthly formMet => .all [
      .check "Abweichende Methode ist nach Art. 248 § 10 für §§ 7, 8 und 9 Nr. 2 eröffnet"
        (q.role == .ordinary &&
          (r.topic == .afterFrameworkDebit || r.topic == .afterFrameworkReceipt || r.topic == .adverseRateChange)),
      fact src "Genau für die bezeichnete Rahmenvertragsinformation ist eine wirksame abweichende Methode vereinbart" agreement,
      fact src "Vereinbarte Häufigkeit und Zeit sind im konkreten Fall eingehalten" timing,
      (if r.topic == .adverseRateChange then .top else
        fact src "Information erfolgt mindestens monatlich mit unveränderter Möglichkeit zum Aufbewahren und Wiedergeben" monthly),
      d.form.generalForm src,
      fact src "Die vereinbarte Form oder das vereinbarte Verfahren ist im konkreten Fall erfüllt" formMet]
    | .accountAgreement a => .all [
      a.admissible r q,
      ordered agreementSource "Information wird nach der zugehörigen Abrede bereitgestellt" a.agreed d.provided a.atSharedMoment,
      fact agreementSource "Tatsächlich bereitgestellte Form entspricht der Abrede" a.suppliedMediumIsAgreed,
      fact agreementSource "Konkrete Information ist zum vereinbarten Zeitpunkt verfügbar" a.availableInTheAgreedTime]
    | .accountWithoutAgreement absent lawful => .all [
      .check "Sonderweg betrifft einen Kontoinformationsdienst" (q.role == .accountInformation),
      fact agreementSource "Keine spezielle Form- und Zeitabrede greift für die Kontoinformation" absent,
      fact accountSource "Die konkrete Unterrichtung genügt ohne Vereinbarung den rechtlich einschlägigen Form- und Zeitvorgaben" lawful]
    | .unknown => gap src "Form und Rechtzeitigkeit für die konkret geprüfte Informationsposition"
    | .disputed => fact src "Form, Zustellung oder Rechtzeitigkeit sind streitig" .disputed]

structure ProofReview where
  scope : Reference
  requirement : String
  payment : String
  recipient : String
  properInformationDisputed : Evidence := .unknown
  deriving Repr

def ProofReview.burdenOnProvider (p : ProofReview) (r : Requirement) (q : Inquiry) : Guard := .all [
  r.owed q,
  q.ctx.subtitleApplies (if q.role == .accountInformation then .informationBurden else .remainingPaymentSubtitle),
  .check "Beweislastfrage betrifft genau die streitige gesetzliche Unterrichtung dieses Dienstleisters"
    (p.scope == r.scope && p.requirement == r.identifier && p.payment == q.ctx.payment && p.recipient == r.addressee),
  fact burdenSource "Ordnungsgemäße Unterrichtung ist hinsichtlich der konkret bezeichneten Informationsposition streitig"
    p.properInformationDisputed]

inductive ContractChannel where
  | distance | outsideBusinessPremises | neither | unknown | disputed
  deriving Repr

structure OverlapReview where
  scope : Reference
  itemUnderArticle246b : Nat
  channel : ContractChannel
  hasTheConcreteArticle246bDuty : Evidence := .unknown
  deriving Repr

def OverlapReview.paymentInformationReplaces (r : OverlapReview) (q : Inquiry) : Guard := .all [
  q.bound,q.ctx.informationPermittedByTerritory .rest,
  .check "Art. 248 § 1 gehört zum allgemeinen Informationsregime des konkret geprüften Zahlungsdienstes"
    (q.role == .ordinary),
  .check "Konkurrierende Verbraucherinformation gehört zum genau bezeichneten Vertrag und einer Position des Art. 246b § 1 Abs. 1"
    (r.scope == q.ctx.contract.ref && 1 ≤ r.itemUnderArticle246b && r.itemUnderArticle246b ≤ 23),
  fact ordinarySource "Die bezeichnete Position ist nach den sonstigen Voraussetzungen des Art. 246b tatsächlich angezeigt"
    r.hasTheConcreteArticle246bDuty,
  match r.channel with
  | .distance => .check "Beim Fernabsatz entfällt nur die nicht ausdrücklich ausgenommene Pflicht des Art. 246b"
    (!(10 ≤ r.itemUnderArticle246b && r.itemUnderArticle246b ≤ 14) && r.itemUnderArticle246b != 16 &&
      r.itemUnderArticle246b != 23)
  | .outsideBusinessPremises => .check "Beim außerhalb von Geschäftsräumen geschlossenen Vertrag bleibt Nr. 16 bestehen"
      (r.itemUnderArticle246b != 16)
  | .neither => fact ordinarySource "Art. 248 § 1 EGBGB ersetzt einschlägige andere Informationspflichten in diesem Vertrag" .no
  | .unknown => gap ordinarySource "Fernabsatz oder außerhalb von Geschäftsräumen geschlossener Vertrag"
  | .disputed => fact ordinarySource "Vertriebsweg für dieselbe Vertragsinformation ist streitig" .disputed]

end GermanLegalLean.BGB.PaymentInformationRoles
