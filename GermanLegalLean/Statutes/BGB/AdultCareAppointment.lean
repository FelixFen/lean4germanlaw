import GermanLegalLean.Statutes.BGB.KinshipAndParentage

namespace GermanLegalLean.BGB.AdultCareAppointment

open KinshipAndParentage (Event)

private def adultAppointmentId := "bgb.1814.1.1.court-appoints-for-legal-inability"
private def contraryWillId := "bgb.1814.2.1.free-will-bars-appointment"
private def necessityId := "bgb.1814.3.1.appointment-only-when-required"
private def proxyAlternativeId := "bgb.1814.3.2.1.equivalent-representative-bars-appointment"
private def supportAlternativeId := "bgb.1814.3.2.2.adequate-support-bars-appointment"
private def initiationId := "bgb.1814.4.1.request-or-own-motion"
private def physicalOnlyId := "bgb.1814.4.2.physical-only-personal-request-and-exception"
private def prospectiveId := "bgb.1814.5.1.appointment-before-majority-from-seventeen"
private def prospectiveEffectId := "bgb.1814.5.2.appointment-effective-only-from-majority"
private def oneOrMoreTasksId := "bgb.1815.1.1.one-or-more-areas-of-responsibility"
private def exactTasksId := "bgb.1815.1.2.court-specifies-each-area"
private def needForEachTaskId := "bgb.1815.1.3.necessity-in-each-area"
private def confinementId := "bgb.1815.2.1.1.explicit-confinement-area"
private def freedomMeasureId := "bgb.1815.2.1.2.explicit-liberty-restriction-area"
private def residencyAbroadId := "bgb.1815.2.1.3.explicit-residency-abroad-area"
private def contactsId := "bgb.1815.2.1.4.explicit-contact-determination-area"
private def communicationId := "bgb.1815.2.1.5.explicit-telecommunication-area"
private def mailId := "bgb.1815.2.1.6.explicit-post-area"
private def supervisoryAreaId := "bgb.1815.3.1.proxy-oversight-and-additional-third-party-disclosure"
private def suitabilityId := "bgb.1816.1.1.suitability-and-personal-contact"
private def preferenceId := "bgb.1816.2.1.follow-preferred-suitable-person"
private def vetoId := "bgb.1816.2.2.honor-candidate-specific-refusal"
private def earlierWishId := "bgb.1816.2.3.earlier-wishes-unless-no-longer-held"
private def sendDirectiveId := "bgb.1816.2.4.forward-care-directive"
private def fallbackSelectionId := "bgb.1816.3.1.consider-relationships-and-conflicts"
private def volunteerAgreementId := "bgb.1816.4.1.support-agreement-for-unconnected-volunteer"
private def professionalPriorityId := "bgb.1816.5.1.preference-for-suitable-volunteer"
private def workloadId := "bgb.1816.5.2.consider-professional-workload"
private def providerBarId := "bgb.1816.6.1.prohibit-provider-linked-candidates"
private def conflictExceptionId := "bgb.1816.6.2.exception-no-concrete-conflict"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]
private def gap (source label : String) : Guard := fact source label .unknown
private def absent (source label : String) (value : Evidence) : Guard := .deny (fact source label value)

private def same (source label expected actual : String) : Guard :=
  if expected.isEmpty || actual.isEmpty then gap source label else .check label (expected == actual)

private def earlier (source label : String) (a b : Option Tick) (strict : Bool := true) : Guard :=
  match a, b with
  | some x, some y =>
    if strict && x == y then gap source (label ++ " · Reihenfolge bei gleicher Markierung offen")
    else .check label (if strict then x < y else x ≤ y)
  | _, _ => gap source (label ++ " · Zeitpunkt offen")

structure CaseRef where
  docket : String
  person : String
  asOf : Tick
  deriving BEq, Repr

def sameCase (a b : CaseRef) : Bool := a.docket == b.docket && a.person == b.person

def CaseRef.identified (c : CaseRef) : Guard :=
  .check "Verfahren und betroffene Person sind eindeutig bezeichnet" (!c.docket.isEmpty && !c.person.isEmpty)

structure CaseEvent where
  docket : String := ""
  person : String := ""
  eventId : String := ""
  actor : String := ""
  recipient : String := ""
  subject : String := ""
  event : Event := {}
  qualified : Evidence := .unknown
  deriving Repr

def CaseEvent.matches (f : CaseEvent) (c : CaseRef) (source : String) : Guard := .all [c.identified,
  same source "Vorgang gehört zum konkret bezeichneten Verfahren" c.docket f.docket,
  same source "Vorgang betrifft die konkret bezeichnete Person" c.person f.person,
  if f.eventId.isEmpty then gap source "Für den Vorgang ist eine eigene Kennung belegt" else .top]

def CaseEvent.by (f : CaseEvent) (c : CaseRef) (source label : String) (cutoff : Tick) : Guard := .all [
  f.matches c source, f.event.byCutoff source label cutoff,
  fact source "Der bezeichnete Vorgang ist in seiner rechtlichen Bedeutung belegt" f.qualified]

def CaseEvent.forSubject (f : CaseEvent) (c : CaseRef) (actor subject source label : String)
    (cutoff : Tick) : Guard := .all [f.by c source label cutoff,
  same source "Der konkret erwartete Handelnde ist zugeordnet" actor f.actor,
  same source "Der Vorgang betrifft genau den bezeichneten Gegenstand" subject f.subject]

def CaseEvent.forRecipient (f : CaseEvent) (recipient source : String) : Guard :=
  same source "Zugang oder Mitteilung betrifft genau den maßgeblichen Empfänger" recipient f.recipient

private def branch (subject id : String) (sources : List String) (outcome : String) (g : Guard)
    (eventAt : Option Tick := none) : Branch String :=
  ⟨"adult-care-" ++ id, sources, subject, outcome, g, if g.established then eventAt else none⟩

inductive ExpressArea where
  | confinement | libertyRestrictingMeasure | residenceAbroad | contacts | telecommunications | post
  deriving BEq, DecidableEq, Repr

def ExpressArea.source : ExpressArea → String
  | .confinement => confinementId
  | .libertyRestrictingMeasure => freedomMeasureId
  | .residenceAbroad => residencyAbroadId
  | .contacts => contactsId
  | .telecommunications => communicationId
  | .post => mailId

def ExpressArea.description : ExpressArea → String
  | .confinement => "freiheitsentziehende Unterbringung gemäß § 1831 Absatz 1"
  | .libertyRestrictingMeasure => "freiheitsentziehende Maßnahme im Sinne von § 1831 Absatz 4"
  | .residenceAbroad => "Bestimmung des gewöhnlichen Aufenthalts im Ausland"
  | .contacts => "Bestimmung des Umgangs"
  | .telecommunications => "Telekommunikation einschließlich elektronischer Kommunikation"
  | .post => "Entgegennahme, Öffnen und Anhalten der Post"

inductive Area where
  | ordinary (id : String)
  | express (kind : ExpressArea)
  | proxyOversight (power : String)
  | thirdPartyDisclosure (power : String)
  | unknown | disputed
  deriving BEq, DecidableEq, Repr

def Area.description : Area → String
  | .ordinary id => id
  | .express kind => kind.description
  | .proxyOversight power => "Rechte gegenüber Bevollmächtigtem aus " ++ power
  | .thirdPartyDisclosure power => "Auskunft und Rechenschaft gegenüber Dritten in Bezug auf " ++ power
  | .unknown | .disputed => "offener Aufgabenbereich"

def Area.identified (f : Area) (source : String) : Guard :=
  match f with
  | .ordinary id | .proxyOversight id | .thirdPartyDisclosure id =>
    .check "Eigenständiger und eingrenzbarer Aufgabenbereich ist bezeichnet" !id.isEmpty
  | .express _ => .top
  | .unknown => gap source "Konkreter Aufgabenbereich ist eingegrenzt"
  | .disputed => fact source "Sachliche Grenzen des Aufgabenbereichs sind streitig" .disputed

inductive ImmediateNotice where
  | affectedPerson (notice : CaseEvent)
  | proceduralGuardian (guardian : String) (appointedForThisCase : Evidence) (notice : CaseEvent)
  | courtOffice (office : String) (competentForNotice : Evidence) (handoff : CaseEvent)
  | unknown | disputed
  deriving Repr

inductive NoticeMode where
  | ordinary (notice : CaseEvent)
  | immediate (orderIncluded : Evidence) (cannotNotifyAppointee : Evidence) (dangerInDelay : Evidence)
      (delivery : ImmediateNotice)
  | unknown | disputed
  deriving Repr

structure CourtOrder where
  context : CaseRef
  court : String
  reference : String
  holder : String
  issued : CaseEvent := {}
  appointsThisHolderInThisCase : Evidence := .unknown
  notice : NoticeMode := .unknown
  deriving Repr

def NoticeMode.record : NoticeMode → Option CaseEvent
  | .ordinary e | .immediate _ _ _ (.affectedPerson e) => some e
  | .immediate _ _ _ (.proceduralGuardian _ _ e) | .immediate _ _ _ (.courtOffice _ _ e) => some e
  | _ => none

def NoticeMode.eventTime (f : NoticeMode) : Option Tick := f.record.bind (·.event.time)

def CourtOrder.pronounced (f : CourtOrder) (source : String) (beforeAt : Tick) : Guard := .all [f.context.identified,
  .check "Betreuungsgericht, Beschluss und bestellte Person sind eigenständig bezeichnet"
    (!f.court.isEmpty && !f.reference.isEmpty && !f.holder.isEmpty && f.holder != f.context.person),
  .check "Prüfzeit des Beschlusses liegt bis zur Aktenbewertung" (beforeAt ≤ f.context.asOf),
  f.issued.forSubject f.context f.court f.reference source "Bestellungsbeschluss ist erlassen" beforeAt,
  fact source "Beschluss bestellt in dieser Akte genau die bezeichnete Person" f.appointsThisHolderInThisCase]

def CourtOrder.proceduralEffect (f : CourtOrder) (source : String) (atTime : Tick) : Guard :=
  let received := fun who (e : CaseEvent) => .all [
    e.forSubject f.context f.court f.reference source "Bekanntgabe oder Übergabe gerade dieses Beschlusses ist belegt" atTime,
    e.forRecipient who source,
    earlier source "Bekanntgabe, Übergabe oder vermerkte Sofortwirkung liegt bei oder nach Erlass"
      f.issued.event.time e.event.time false]
  .all [f.pronounced source atTime,
    match f.notice with
    | .ordinary notice => received f.holder notice
    | .immediate ordered cannotNotify danger delivery => .all [
      fact source "Für genau diesen Beschluss ist sofortige Wirksamkeit angeordnet und zeitlich vermerkt" ordered,
      .any [fact source "Bekanntgabe an den Betreuer war unmöglich" cannotNotify,
        fact source "Gefahr im Verzug ist verfahrensrechtlich festgestellt" danger],
      match delivery with
      | .affectedPerson notice => received f.context.person notice
      | .proceduralGuardian person appointed notice => .all [
        fact source "Empfänger ist der in diesem Verfahren bestellte Verfahrenspfleger" appointed, received person notice]
      | .courtOffice office competent handoff => .all [
        fact source "Übergabe erfolgt an die Geschäftsstelle zum gesetzlich bestimmten Bekanntgabezweck" competent,
        received office handoff]
      | .unknown => gap source "Empfänger oder wirksame Übergabe im Sofortverfahren sind festgestellt"
      | .disputed => fact source "Empfänger oder Übergabe im Sofortverfahren sind streitig" .disputed]
    | .unknown => gap source "Rechtlich einschlägiger Bekanntgabeweg ist festgestellt"
    | .disputed => fact source "Bekanntgabeweg ist streitig" .disputed]

structure ProviderFacts where
  context : CaseRef
  candidate : String
  provider : String := ""
  providingThisPersonsCare : Evidence := .unknown
  dependentOnProvider : Evidence := .unknown
  closelyRelatedToProvider : Evidence := .unknown
  noConcreteCollision : Evidence := .unknown
  reviewOfAllRelevantProvidersComplete : Evidence := .unknown
  deriving Repr

def ProviderFacts.matches (f : ProviderFacts) (c : CaseRef) (who source : String) : Guard := .all [
  .check "Versorgungsbeziehung ist für dieselbe betroffene Person und denselben Zeitpunkt beurteilt"
    (sameCase f.context c && f.context.asOf == c.asOf),
  same source "Versorgungsbeziehung betrifft genau diese Person" who f.candidate]

def ProviderFacts.linked (f : ProviderFacts) : Guard := .all [
  fact providerBarId "Rechtsträger der Einrichtung oder des Dienstes versorgt die betroffene Person" f.providingThisPersonsCare,
  if f.provider.isEmpty then gap providerBarId "Versorgungsträger ist bezeichnet" else .top,
  .any [fact providerBarId "Die Person ist vom Versorgungsträger abhängig" f.dependentOnProvider,
    fact providerBarId "Die Person steht zum Versorgungsträger in einer anderen engen Beziehung" f.closelyRelatedToProvider]]

def ProviderFacts.exceptionApplies (f : ProviderFacts) : Guard := .all [f.linked,
  fact conflictExceptionId "Im konkreten Einzelfall besteht keine Gefahr einer Interessenkollision" f.noConcreteCollision]

def ProviderFacts.barred (f : ProviderFacts) : Guard := .all [f.linked,
  absent conflictExceptionId "Die konkrete Gefahr einer Interessenkollision ist ausgeschlossen" f.noConcreteCollision]

def ProviderFacts.noBar (f : ProviderFacts) : Guard := .all [
  fact providerBarId "Alle für den konkreten Fall einschlägigen Versorgungsbeziehungen sind geprüft"
    f.reviewOfAllRelevantProvidersComplete,
  .any [.deny f.linked, f.exceptionApplies]]

structure AlternativeProxy where
  context : CaseRef
  area : Area
  proxy : String
  power : String
  legallyEffectiveInThisScope : Evidence := .unknown
  canEquallyHandleTheMatter : Evidence := .unknown
  fallsOutsideDisqualifiedPersonsUnder1816Six : Evidence := .unknown
  deriving Repr

inductive ProxyDossier where
  | specified (proxy : AlternativeProxy) (findingsComplete : Evidence)
  | noEquivalentProxyVerified (finding : Evidence)
  | unknown | disputed
  deriving Repr

structure SupportAlternative where
  context : CaseRef
  area : Area
  canHandleWithNoStatutoryRepresentative : Evidence := .unknown
  findingsComplete : Evidence := .unknown
  deriving Repr

structure Need where
  context : CaseRef
  area : Area
  inabilityToHandleLegally : Evidence := .unknown
  causedByIllnessOrDisability : Evidence := .unknown
  exclusivelyPhysicalCause : Evidence := .unknown
  unableToCommunicateOwnWill : Evidence := .unknown
  freeWillOpposes : Evidence := .unknown
  proxyFile : ProxyDossier := .unknown
  support : Option SupportAlternative := none
  otherwiseNotRequired : Evidence := .unknown
  deriving Repr

def Need.legalInability (f : Need) : Guard := .all [f.context.identified, f.area.identified adultAppointmentId,
  fact adultAppointmentId "Betroffene Person kann den konkreten Aufgabenbereich ganz oder teilweise rechtlich nicht besorgen"
    f.inabilityToHandleLegally,
  fact adultAppointmentId "Die rechtliche Unfähigkeit beruht in diesem Umfang auf einer Krankheit oder Behinderung"
    f.causedByIllnessOrDisability]

def Need.proxySuffices (f : Need) : Guard :=
  match f.proxyFile with
  | .specified p complete =>
    if sameCase f.context p.context && f.context.asOf == p.context.asOf && f.area == p.area then
      let candidate := Guard.all [
        .check "Bevollmächtigter und Vollmacht sind bestimmt" (!p.proxy.isEmpty && !p.power.isEmpty && p.proxy != f.context.person),
        fact proxyAlternativeId "Die Vollmacht ist für die konkrete Angelegenheit wirksam" p.legallyEffectiveInThisScope,
        fact proxyAlternativeId "Der Bevollmächtigte kann die konkrete Angelegenheit gleichermaßen besorgen" p.canEquallyHandleTheMatter,
        fact proxyAlternativeId "Der Bevollmächtigte fällt nach der rechtlichen Beurteilung zu § 1816 Absatz 6 außerhalb des Ausschlusskreises"
          p.fallsOutsideDisqualifiedPersonsUnder1816Six]
      if candidate.established false && complete != .yes then
        if complete == .disputed then fact proxyAlternativeId "Vollständigkeit der Vollmachtserhebung ist streitig" .disputed
        else gap proxyAlternativeId "Andere verfügbare Vollmachten zum selben Aufgabenbereich sind vollständig geprüft"
      else candidate
    else gap proxyAlternativeId "Ein Vollmachtsbefund ist für dieselbe Person, Zeit und denselben Aufgabenbereich erforderlich"
  | .noEquivalentProxyVerified proof => match proof with
    | .yes => fact proxyAlternativeId "Ein gleichwertiger Bevollmächtigter steht nach vollständiger Prüfung für diese Angelegenheit zur Verfügung" .no
    | .no | .unknown => gap proxyAlternativeId "Das Fehlen eines gleichwertigen Bevollmächtigten ist durch vollständige Fallprüfung belegt"
    | .disputed => fact proxyAlternativeId "Das Ergebnis der Erhebung zur Vollmachtslage ist streitig" .disputed
  | .unknown => gap proxyAlternativeId "Vollmachtslage ist für diesen Bereich festgestellt"
  | .disputed => fact proxyAlternativeId "Vollmachtslage ist streitig" .disputed

def Need.supportSuffices (f : Need) : Guard :=
  match f.support with
  | some s =>
    if !(sameCase f.context s.context && f.context.asOf == s.context.asOf && f.area == s.area) then
      gap supportAlternativeId "Unterstützungsbefund betrifft diese Person, Zeit und Angelegenheit"
    else if s.canHandleWithNoStatutoryRepresentative == .no && s.findingsComplete != .yes then
      if s.findingsComplete == .disputed then
        fact supportAlternativeId "Vollständigkeit der Prüfung verfügbarer Hilfen ist streitig" .disputed
      else gap supportAlternativeId "Verfügbare Hilfen sind für diesen Bereich vollständig geprüft"
    else fact supportAlternativeId "Die Angelegenheit kann durch andere Hilfe ohne gesetzlichen Vertreter besorgt werden"
      s.canHandleWithNoStatutoryRepresentative
  | none => gap supportAlternativeId "Andere Hilfen einschließlich sozialrechtlicher Unterstützung sind geprüft"

def Need.required (f : Need) : Guard := .all [f.legalInability,
  .deny f.proxySuffices, .deny f.supportSuffices,
  absent necessityId "Ein anderer rechtlich festgestellter Umstand lässt die Erforderlichkeit im konkreten Umfang entfallen"
    f.otherwiseNotRequired]

def Need.contraryWill (f : Need) : Guard := .all [f.context.identified, f.area.identified contraryWillId,
  fact contraryWillId "Die betroffene Person lehnt die Bestellung in diesem Umfang mit freiem Willen ab" f.freeWillOpposes]

inductive Initiation where
  | personalRequest (application : CaseEvent)
  | ownMotion (opening : CaseEvent)
  | unknown | disputed
  deriving Repr

structure Eligibility where
  need : Need
  court : String
  applicationReference : String
  completedAge : Option Nat := none
  initiation : Initiation := .unknown
  expectedNeedAtMajority : Evidence := .unknown
  preliminaryCourtPathLegallyEstablished : Evidence := .unknown
  appointingAgainstApplicableFreeWill : Evidence := .unknown
  deriving Repr

def Eligibility.ageAtLeast (f : Eligibility) (age : Nat) (source : String) : Guard :=
  match f.completedAge with
  | some observed => .check s!"Vollendetes Lebensalter {observed} beim maßgeblichen Ereignis erreicht die Grenze {age}" (observed ≥ age)
  | none => gap source "Rechtlich bestimmtes vollendetes Lebensalter ist festgestellt"

def Eligibility.physicalRequestOnly (f : Eligibility) : Guard := .all [f.need.legalInability,
  fact physicalOnlyId "Die festgestellte Ursache in diesem Bereich ist ausschließlich körperlich" f.need.exclusivelyPhysicalCause,
  absent physicalOnlyId "Die Person ist zur Äußerung ihres Willens außerstande" f.need.unableToCommunicateOwnWill]

def Eligibility.properInitiation (f : Eligibility) : Guard :=
  let c := f.need.context
  match f.initiation with
  | .personalRequest e => .all [
    e.forSubject c c.person f.applicationReference initiationId "Die betroffene Person hat den eigenen Antrag gestellt" c.asOf,
    e.forRecipient f.court initiationId]
  | .ownMotion e => .all [
    e.forSubject c f.court f.applicationReference initiationId "Das zuständige Gericht hat das Verfahren von Amts wegen eingeleitet" c.asOf,
    .deny f.physicalRequestOnly]
  | .unknown => gap initiationId "Eigener Antrag oder Einleitung von Amts wegen ist festgestellt"
  | .disputed => fact initiationId "Einleitungsweg ist streitig" .disputed

def Eligibility.appointAdult (f : Eligibility) : Guard := .all [f.ageAtLeast 18 adultAppointmentId,
  f.need.required, .deny f.need.contraryWill, f.properInitiation]

def Eligibility.appointProspectively (f : Eligibility) : Guard := .all [f.ageAtLeast 17 prospectiveId,
  .deny (f.ageAtLeast 18 prospectiveId), f.need.context.identified, f.need.area.identified prospectiveId,
  fact prospectiveId "Das Gericht prognostiziert die Erforderlichkeit der Betreuung in diesem Aufgabenbereich bei Volljährigkeit"
    f.expectedNeedAtMajority,
  absent prospectiveId "Die entsprechende Prüfung des freien Willens ergibt eine Sperre für den vorgezogenen Beschluss"
    f.appointingAgainstApplicableFreeWill,
  fact prospectiveId "Die rechtlichen Voraussetzungen des vorgezogenen Verfahrens sind für dieses Kind festgestellt"
    f.preliminaryCourtPathLegallyEstablished]

structure ProspectiveOrder where
  eligibility : Eligibility
  order : CourtOrder
  majority : CaseEvent := {}
  deriving Repr

def ProspectiveOrder.effectAt (f : ProspectiveOrder) : Option Tick :=
  match f.order.notice.eventTime, f.majority.event.time with
  | some notice, some majority => some (max notice majority)
  | _, _ => none

def ProspectiveOrder.effective (f : ProspectiveOrder) : Guard :=
  let c := f.order.context
  let evaluated := f.eligibility.need.context
  .all [f.eligibility.appointProspectively,
    .check "Vorgezogener Beschluss stimmt mit geprüfter Person, Gericht und Prognosezeitpunkt überein"
      (sameCase c evaluated && f.order.court == f.eligibility.court && f.order.issued.event.time == some evaluated.asOf),
    f.order.proceduralEffect prospectiveEffectId c.asOf,
    f.majority.forSubject c c.person f.order.reference prospectiveEffectId "Volljährigkeit der bezeichneten Person ist rechtlich eingetreten" c.asOf,
    earlier prospectiveEffectId "Der vorgezogene Beschluss ist vor dem Eintritt der Volljährigkeit erlassen"
      f.order.issued.event.time f.majority.event.time]

def Eligibility.findings (f : Eligibility) : List (Branch String) :=
  let c := f.need.context
  [branch c.person "adult-appointment-required" [adultAppointmentId] "Das Gericht hat für den bezeichneten Aufgabenbereich einen Betreuer zu bestellen."
    f.appointAdult (some c.asOf),
   branch c.person "free-will-blocks-appointment" [contraryWillId] "Die festgestellte freie Ablehnung sperrt die Betreuung in diesem Umfang."
    (Guard.all [f.ageAtLeast 18 contraryWillId, f.need.contraryWill]) (some c.asOf),
   branch c.person "legal-care-needed-for-area" [necessityId] "Rechtliche Betreuung ist im bezeichneten Umfang erforderlich." f.need.required,
   branch c.person "same-scope-proxy-suffices" [proxyAlternativeId] "Die wirksame und gleichwertige Bevollmächtigung macht die Betreuung in diesem Bereich entbehrlich."
    f.need.proxySuffices,
   branch c.person "support-without-representative-suffices" [supportAlternativeId] "Die konkret verfügbare Hilfe macht die Bestellung eines gesetzlichen Vertreters in diesem Bereich entbehrlich."
    f.need.supportSuffices,
   branch c.person "procedure-properly-initiated" [initiationId] "Ein eigener Antrag oder ein zulässiges Verfahren von Amts wegen ist belegt." f.properInitiation,
   branch c.person "physical-only-own-request-required" [physicalOnlyId] "Wegen der ausschließlich körperlichen Ursache ist ein eigener Antrag erforderlich."
    f.physicalRequestOnly,
   branch c.person "prospective-appointment-permitted" [prospectiveId] "Eine vorgezogene Bestellung ist aufgrund der auf den Eintritt der Volljährigkeit bezogenen Prognose zulässig."
    f.appointProspectively (some c.asOf)]

def ProspectiveOrder.findings (f : ProspectiveOrder) : List (Branch String) :=
  f.eligibility.findings ++ [branch f.order.reference "prospective-order-effective" [prospectiveEffectId]
    "Die vorgezogene Bestellung ist verfahrensrechtlich wirksam geworden, frühestens mit Eintritt der Volljährigkeit."
    f.effective f.effectAt]

structure ControlQualifiers where
  context : CaseRef
  power : String
  proxy : String
  powerStillInForce : Evidence := .unknown
  inabilityToExerciseOwnRights : Evidence := .unknown
  causedByIllnessOrDisability : Evidence := .unknown
  concreteIndications : Evidence := .unknown
  contraryToAgreement : Evidence := .unknown
  contraryToExpressedWill : Evidence := .unknown
  contraryToPresumedWill : Evidence := .unknown
  controlNeeded : Evidence := .unknown
  deriving Repr

def ControlQualifiers.qualifies (f : ControlQualifiers) (source : String) : Guard := .all [f.context.identified,
  .check "Bevollmächtigter und ausgeübte Vollmacht sind unterscheidbar bezeichnet"
    (!f.power.isEmpty && !f.proxy.isEmpty && f.proxy != f.context.person),
  fact source "Die rechtlich wirksame Vollmacht besteht im konkret geprüften Bereich" f.powerStillInForce,
  fact source "Der Vollmachtgeber kann seine Rechte gegenüber genau diesem Bevollmächtigten nicht mehr ausüben"
    f.inabilityToExerciseOwnRights,
  fact source "Das Unvermögen beruht auf einer Krankheit oder Behinderung" f.causedByIllnessOrDisability,
  fact source "Konkrete Anhaltspunkte für die rechtlich bezeichnete Abweichung sind festgestellt" f.concreteIndications,
  .any [fact source "Besorgung entspricht der vereinbarten Wahrnehmung voraussichtlich nicht" f.contraryToAgreement,
    fact source "Besorgung entspricht dem erklärten Willen voraussichtlich nicht" f.contraryToExpressedWill,
    fact source "Besorgung entspricht dem mutmaßlichen Willen voraussichtlich nicht" f.contraryToPresumedWill],
  fact source "Eine Kontrollbetreuung ist in dem konkret geprüften Umfang erforderlich" f.controlNeeded]

namespace Scope

structure AssignedArea where
  area : Area
  specifiedInTheOrder : Evidence := .unknown
  orderedExpresslyForThisMatter : Evidence := .unknown
  deriving Repr

structure AgeAtOrder where
  subject : CaseRef
  court : String
  orderReference : String
  issuanceEvent : String
  completedAge : Option Nat := none
  ageLegallyDetermined : Evidence := .unknown
  deriving Repr

def AgeAtOrder.establishesAdult (f : AgeAtOrder) (order : CourtOrder) (source : String) : Guard :=
  if sameCase f.subject order.context && f.court == order.court && f.orderReference == order.reference &&
    f.issuanceEvent == order.issued.eventId && order.issued.event.time == some f.subject.asOf then
    match f.completedAge, f.ageLegallyDetermined with
    | some age, .yes => .check "Betroffene Person war bei Erlass des Bestellungsbeschlusses volljährig" (18 ≤ age)
    | _, .disputed => fact source "Rechtlich vollendetes Lebensalter bei Erlass ist streitig" .disputed
    | _, _ => gap source "Rechtlich vollendetes Lebensalter bei Erlass liegt vor"
  else gap source "Altersbeleg ist genau diesem Bestellungsbeschluss und seinem Erlasszeitpunkt zugeordnet"

inductive EffectBasis where
  | ordinary (birthStatusAtOrder : AgeAtOrder)
  | prospective (earlier : ProspectiveOrder)
  | unknown | disputed
  deriving Repr

structure Facts where
  order : CourtOrder
  assignments : List AssignedArea
  completeAssignmentList : Evidence := .unknown
  effectBasis : EffectBasis := .unknown
  stillOperativeInThisCase : Evidence := .unknown
  deriving Repr

def Facts.effectBasisEstablished (f : Facts) (source : String) : Guard :=
  match f.effectBasis with
  | .ordinary age => age.establishesAdult f.order source
  | .prospective earlier => .all [
    .check "Sonderweg betrifft genau das vorgezogene Amt, denselben Beschluss und dieselben Wirksamkeitsereignisse"
      (earlier.order.reference == f.order.reference && sameCase earlier.order.context f.order.context &&
        earlier.order.context.asOf == f.order.context.asOf && earlier.order.holder == f.order.holder &&
        earlier.order.court == f.order.court && earlier.order.issued.eventId == f.order.issued.eventId &&
        earlier.order.issued.event.time == f.order.issued.event.time &&
        earlier.order.notice.record.map (·.eventId) == f.order.notice.record.map (·.eventId) &&
        earlier.order.notice.eventTime == f.order.notice.eventTime),
    earlier.effective]
  | .unknown => gap source "Wirksamkeitsweg der betreuungsrechtlichen Bestellung ist festgestellt"
  | .disputed => fact source "Wirksamkeitsweg der betreuungsrechtlichen Bestellung ist streitig" .disputed

def Facts.effectTime (f : Facts) : Option Tick :=
  if (f.order.proceduralEffect exactTasksId f.order.context.asOf).established &&
      (f.effectBasisEstablished exactTasksId).established then
    match f.effectBasis with
    | .ordinary _ => f.order.notice.eventTime
    | .prospective earlier => earlier.effectAt
    | _ => none
  else none

def Facts.active (f : Facts) (source : String) : Guard := .all [
  f.order.proceduralEffect source f.order.context.asOf, f.effectBasisEstablished source,
  fact source "Das Amt besteht im bewerteten Zeitpunkt im bezeichneten Fall" f.stillOperativeInThisCase]

def Facts.areaCount (f : Facts) : Guard := .all [f.order.pronounced oneOrMoreTasksId f.order.context.asOf,
  if f.assignments.isEmpty && f.completeAssignmentList != .yes then
    gap oneOrMoreTasksId "Mindestens ein zugeordneter Aufgabenbereich ist aus dem vollständigen Beschluss ersichtlich"
  else .check "Der Aufgabenkreis enthält mindestens einen Aufgabenbereich" !f.assignments.isEmpty]

def Facts.allAreasSpecified (f : Facts) : Guard := .all [f.areaCount,
  fact exactTasksId "Die Liste der einzelnen im Beschluss bezeichneten Aufgabenbereiche ist vollständig"
    (if f.completeAssignmentList == .no then .unknown else f.completeAssignmentList),
  (let areas := f.assignments.map (·.area)
   if areas.length == areas.eraseDups.length then .top else
     fact exactTasksId "Zuordnungen desselben Aufgabenbereichs sind mehrdeutig" .disputed),
  Guard.all (f.assignments.map fun entry => .all [entry.area.identified exactTasksId,
    fact exactTasksId "Der einzelne Aufgabenbereich ist im gerichtlichen Beschluss genau angeordnet" entry.specifiedInTheOrder])]

def Facts.assignment (f : Facts) (area : Area) (source : String) (expressRequired : Bool := false) : Guard :=
  let exact := f.assignments.filter (fun entry => entry.area == area)
  .all [area.identified source,
    match exact with
    | [] => match f.completeAssignmentList with
      | .yes => .bottom
      | .disputed => fact source "Die gerichtlich angeordneten Aufgabenbereiche sind streitig" .disputed
      | _ => gap source "Die Anordnung gerade dieses Aufgabenbereichs ist aus vollständigen Unterlagen zu prüfen"
    | [entry] => .all [fact source "Gericht ordnet gerade diesen Aufgabenbereich einzeln an" entry.specifiedInTheOrder,
        if expressRequired then fact source "Gericht ordnet gerade diese Entscheidung ausdrücklich als Aufgabenbereich an"
          entry.orderedExpresslyForThisMatter else .top]
    | _ => fact source "Mehrere Einträge bezeichnen denselben Bereich ohne eindeutige Anordnung" .disputed]

def Facts.explicitAuthority (f : Facts) (decision : ExpressArea) : Guard := .all [
  f.active decision.source, f.assignment (.express decision) decision.source true]

structure AreaReview where
  office : Facts
  need : Need
  reviewedArea : Area
  deriving Repr

def AreaReview.requiredWhenOrdered (f : AreaReview) : Guard :=
  let c := f.office.order.context
  .all [f.office.order.pronounced needForEachTaskId c.asOf,
    f.office.assignment f.reviewedArea needForEachTaskId,
    .check "Notwendigkeit ist zur Entscheidung für denselben Aufgabenbereich und dieselbe Person beurteilt"
      (sameCase c f.need.context && f.reviewedArea == f.need.area &&
        f.office.order.issued.event.time == some f.need.context.asOf),
    f.need.required]

structure ControlReview where
  office : Facts
  control : ControlQualifiers
  thirdPartyRightsNeed : Evidence := .unknown
  deriving Repr

def ControlReview.proxyRightsAssigned (f : ControlReview) : Guard :=
  let c := f.office.order.context
  .all [f.office.active supervisoryAreaId, f.control.qualifies supervisoryAreaId,
    .check "Kontrollbefund betrifft dieselbe Person und genau den Anordnungszeitpunkt"
      (sameCase c f.control.context && f.office.order.issued.event.time == some f.control.context.asOf),
    f.office.assignment (.proxyOversight f.control.power) supervisoryAreaId]

def ControlReview.additionalThirdPartyRightsAssigned (f : ControlReview) : Guard := .all [f.proxyRightsAssigned,
  fact supervisoryAreaId "Die zusätzlich zugewiesenen Auskunfts- und Rechenschaftsansprüche gegenüber Dritten sind im konkreten Umfang erforderlich"
    f.thirdPartyRightsNeed,
  f.office.assignment (.thirdPartyDisclosure f.control.power) supervisoryAreaId]

def AreaReview.findings (f : AreaReview) : List (Branch String) :=
  let o := f.office
  [branch o.order.reference "one-or-more-assigned-areas" [oneOrMoreTasksId]
      "Der gerichtlich festgestellte Aufgabenkreis besteht aus mindestens einem konkret bezeichneten Bereich." o.areaCount,
   branch o.order.reference "court-order-specifies-assigned-areas" [exactTasksId]
      "Die vorliegenden Unterlagen belegen die gerichtliche Anordnung jedes einzelnen Aufgabenbereichs." o.allAreasSpecified,
   branch f.reviewedArea.description "specific-assignment-required-when-ordered" [needForEachTaskId]
      "Für den bezeichneten gerichtlichen Aufgabenbereich ist die Erforderlichkeit im Anordnungszeitpunkt geprüft."
      f.requiredWhenOrdered o.order.issued.event.time]

def Facts.expressFinding (f : Facts) (decision : ExpressArea) : Branch String :=
  branch decision.description "explicit-court-authority" [decision.source]
    "Die Entscheidung fällt in einen ausdrücklich gerichtlich angeordneten Aufgabenbereich. Sonstige rechtliche Voraussetzungen sind gesondert."
    (f.explicitAuthority decision) f.effectTime

def ControlReview.findings (f : ControlReview) : List (Branch String) :=
  [branch f.control.power "rights-against-proxy-assigned" [supervisoryAreaId]
    "Die Rechte gegenüber dem Bevollmächtigten wurden dem Kontrollbetreuer unter den für den Anordnungszeitpunkt geprüften Voraussetzungen übertragen."
    f.proxyRightsAssigned f.office.effectTime,
   branch f.control.power "additional-disclosure-and-accounting-assigned" [supervisoryAreaId]
    "Der weitere Aufgabenbereich der Auskunfts- und Rechenschaftsansprüche gegen Dritte ist in Bezug auf dieselbe Vollmacht übertragen."
    f.additionalThirdPartyRightsAssigned f.office.effectTime]

end Scope

namespace Selection

structure Candidate where
  context : CaseRef
  person : String
  area : Area
  legalHandlingTo1821Standard : Evidence := .unknown
  canMaintainNecessaryPersonalContact : Evidence := .unknown
  providers : Option ProviderFacts := none
  deriving Repr

def Candidate.suitable (f : Candidate) : Guard := .all [f.context.identified, f.area.identified suitabilityId,
  .check "Eignung betrifft konkret bezeichnete Person und fremde Angelegenheit" (!f.person.isEmpty && f.person != f.context.person),
  fact suitabilityId "Die Angelegenheit kann im geforderten Umfang nach Maßgabe des § 1821 rechtlich besorgt werden"
    f.legalHandlingTo1821Standard,
  fact suitabilityId "Die Person kann den für diesen Aufgabenbereich erforderlichen persönlichen Kontakt halten"
    f.canMaintainNecessaryPersonalContact]

def Candidate.providerBar (f : Candidate) : Guard :=
  match f.providers with
  | some p => .all [p.matches f.context f.person providerBarId, p.barred]
  | none => gap providerBarId "Rechtlich einschlägige Versorgungsbeziehungen der konkreten Person sind geprüft"

def Candidate.noProviderBar (f : Candidate) : Guard :=
  match f.providers with
  | some p => .all [p.matches f.context f.person providerBarId, p.noBar]
  | none => gap providerBarId "Versorgungsbeziehungen und konkrete Interessengefahr sind geprüft"

def Candidate.providerException (f : Candidate) : Guard :=
  match f.providers with
  | some p => .all [p.matches f.context f.person conflictExceptionId, p.exceptionApplies]
  | none => gap conflictExceptionId "Fallbezogener Ausnahmebefund zur Interessenkollision ist vorhanden"

def Candidate.findings (f : Candidate) : List (Branch String) :=
  [branch f.person "candidate-suitable-in-this-area" [suitabilityId]
    "Die Person ist für den bezeichneten Aufgabenkreis geeignet und kann den erforderlichen persönlichen Kontakt halten." f.suitable,
   branch f.person "provider-conflict-bars-candidate" [providerBarId]
    "Die rechtlich eingeordnete Verbindung zu einem Versorgungsträger sperrt diese Bestellung im konkreten Fall." f.providerBar,
   branch f.person "provider-conflict-exception" [conflictExceptionId]
    "Für die erwiesene Verbindung zum Versorgungsträger ist die konkrete Gefahr einer Interessenkollision ausgeschlossen." f.providerException]

inductive WishDirection where
  | prefer (person : String)
  | rejectCandidate (person : String)
  | rejectAnyAppointment
  | unknown | disputed
  deriving Repr

structure WishRecord where
  candidate : Candidate
  direction : WishDirection
  expressed : CaseEvent := {}
  procedureStarted : CaseEvent := {}
  wishReference : String
  procedureReference : String
  court : String
  visiblyNoLongerMaintainsWish : Evidence := .unknown
  deriving Repr

def WishRecord.expressedForThisCase (f : WishRecord) : Guard :=
  let c := f.candidate.context
  .all [f.expressed.forSubject c c.person f.wishReference earlierWishId
    "Der rechtlich eingeordnete Wunsch wurde von der betroffenen Person geäußert" c.asOf,
    f.procedureStarted.forSubject c f.court f.procedureReference earlierWishId
      "Einleitung dieses konkreten Betreuungsverfahrens ist eingetreten" c.asOf]

def WishRecord.earlierWishContinues (f : WishRecord) : Guard := .all [f.expressedForThisCase,
  earlier earlierWishId "Wunsch wurde vor Einleitung der Betreuungssache erklärt"
    f.expressed.event.time f.procedureStarted.event.time,
  absent earlierWishId "Betroffene Person will erkennbar an diesem Wunsch nicht festhalten" f.visiblyNoLongerMaintainsWish]

def WishRecord.qualifies (f : WishRecord) : Guard := .any [f.earlierWishContinues,
  .all [f.expressedForThisCase, earlier earlierWishId "Wunsch wurde nach Einleitung der Betreuungssache erklärt"
    f.procedureStarted.event.time f.expressed.event.time,
    absent earlierWishId "Betroffene Person hält den im Verfahren geäußerten Wunsch erkennbar nicht mehr aufrecht"
      f.visiblyNoLongerMaintainsWish]]

def WishRecord.prefersThisPerson (f : WishRecord) : Guard := .all [f.qualifies,
  match f.direction with
  | .prefer person => same preferenceId "Wunsch benennt genau die geprüfte Person" f.candidate.person person
  | .unknown => gap preferenceId "Auf diese Person bezogener Bestellungswunsch ist festgestellt"
  | .disputed => fact preferenceId "Auf diese Person bezogener Bestellungswunsch ist streitig" .disputed
  | _ => .bottom]

def WishRecord.preferredIfSuitable (f : WishRecord) : Guard := .all [f.prefersThisPerson, f.candidate.suitable]

def WishRecord.followPreference (f : WishRecord) : Guard := .all [f.preferredIfSuitable, f.candidate.noProviderBar]

def WishRecord.honorRefusal (f : WishRecord) : Guard := .all [f.qualifies,
  match f.direction with
  | .rejectCandidate person => same vetoId "Ablehnung betrifft genau die geprüfte Person" f.candidate.person person
  | .unknown => gap vetoId "Gegen gerade diese Person gerichtete Ablehnung ist festgestellt"
  | .disputed => fact vetoId "Gegen gerade diese Person gerichtete Ablehnung ist streitig" .disputed
  | _ => .bottom]

def WishRecord.findings (f : WishRecord) : List (Branch String) :=
  [branch f.candidate.person "appropriate-preferred-candidate" [preferenceId]
    "Die geeignete Person ist die festgestellte Wunschperson. Gesetzliche Bestellungshindernisse werden im weiteren Auswahlbefund getrennt geprüft."
    f.preferredIfSuitable,
   branch f.candidate.person "follow-suitable-preferred-candidate" [preferenceId, providerBarId, conflictExceptionId]
    "Der Wunsch ist bei der Auswahl zu berücksichtigen. Eignung und die Ausschlussregel für Versorgungsbeziehungen sind für dieselbe Person geprüft."
    f.followPreference,
   branch f.candidate.person "honor-specific-candidate-refusal" [vetoId]
    "Die personenbezogene Ablehnung gerade dieser Person ist bei der Auswahl zu beachten."
    f.honorRefusal,
   branch f.candidate.person "earlier-selection-wish-remains-relevant" [earlierWishId]
    "Der vor Einleitung geäußerte und weiterhin aufrechterhaltene Wunsch bleibt für die Auswahl maßgeblich."
    f.earlierWishContinues]

inductive DocumentKind where
  | directive | authorization | unknown | disputed
  deriving BEq, Repr

structure DocumentHolder where
  context : CaseRef
  holder : String
  court : String
  document : String
  procedureReference : String
  knowledge : CaseEvent := {}
  kind : DocumentKind := .unknown
  possessesDocument : Evidence := .unknown
  representsPersonsLegalDeclaration : Evidence := .unknown
  personWasAdultForProceeding : Evidence := .unknown
  deriving Repr

def DocumentHolder.trigger (f : DocumentHolder) (k : DocumentKind) (source : String) : Guard := .all [
  .check "Dokument, Verfahren, Gericht und innehabende Person sind einzeln bezeichnet"
    (!f.document.isEmpty && !f.procedureReference.isEmpty && !f.court.isEmpty && !f.holder.isEmpty),
  f.knowledge.forSubject f.context f.holder f.procedureReference source
    "Inhaber kennt die Einleitung des Betreuungsverfahrens für diese Person" f.context.asOf,
  fact source "Die betroffene Person ist im Sinne des bezeichneten Verfahrens volljährig" f.personWasAdultForProceeding,
  fact source "Der Inhaber besitzt das konkret bezeichnete Dokument im einschlägigen Zeitpunkt" f.possessesDocument,
  fact source "Das Dokument enthält die persönlich zugeordnete, rechtlich einschlägige Erklärung"
    f.representsPersonsLegalDeclaration,
  fact source "Inhalt des Dokuments entspricht genau dem geprüften gesetzlichen Erklärungstyp"
    (match f.kind with | .unknown => .unknown | .disputed => .disputed | known => if k == known then .yes else .no)]

structure DirectiveReview where
  possession : DocumentHolder
  transfer : CaseEvent := {}
  deriving Repr

def DirectiveReview.transferOwed (f : DirectiveReview) : Guard := f.possession.trigger .directive sendDirectiveId

def DirectiveReview.transferred (f : DirectiveReview) : Guard :=
  let p := f.possession
  .all [f.transferOwed,
    f.transfer.forSubject p.context p.holder p.document sendDirectiveId
      "Das konkret bezeichnete Dokument mit Auswahlwünschen oder Wünschen zur Wahrnehmung ist übermittelt" p.context.asOf,
    f.transfer.forRecipient p.court sendDirectiveId,
    earlier sendDirectiveId "Weitergabe erfolgt bei oder nach Kenntnis vom Verfahren"
      p.knowledge.event.time f.transfer.event.time false]

def DirectiveReview.findings (f : DirectiveReview) : List (Branch String) :=
  let p := f.possession
  [branch p.document "court-must-receive-care-directive" [sendDirectiveId]
    "Der Inhaber hat die konkret vorliegende Betreuungsverfügung dem zuständigen Betreuungsgericht zu übermitteln."
    f.transferOwed p.knowledge.event.time,
   branch p.document "care-directive-sent-to-court" [sendDirectiveId]
    "Die Betreuungsverfügung wurde dem zuständigen Betreuungsgericht übermittelt."
    f.transferred f.transfer.event.time]

structure FallbackSelection where
  candidate : Candidate
  noProposedAppointablePerson : Evidence := .unknown
  proposedPersonUnsuitable : Evidence := .unknown
  consideredFamilyRelations : Evidence := .unknown
  consideredPersonalBonds : Evidence := .unknown
  consideredConflictRisk : Evidence := .unknown
  deriving Repr

def FallbackSelection.mustConsider (f : FallbackSelection) : Guard := .all [f.candidate.context.identified,
  .any [fact fallbackSelectionId "Ein Vorschlag mit einer bestellbaren Person fehlt nach vollständiger Aufklärung"
      f.noProposedAppointablePerson,
    fact fallbackSelectionId "Die vorgeschlagene Person ist für genau diese Betreuung ungeeignet"
      f.proposedPersonUnsuitable]]

def FallbackSelection.factorsConsidered (f : FallbackSelection) : Guard := .all [f.mustConsider,
  fact fallbackSelectionId "Familiäre Beziehungen einschließlich der rechtlich einschlägigen Angehörigen sind berücksichtigt"
    f.consideredFamilyRelations,
  fact fallbackSelectionId "Persönliche Bindungen sind berücksichtigt" f.consideredPersonalBonds,
  fact fallbackSelectionId "Konkrete Gefahr von Interessenkonflikten ist berücksichtigt" f.consideredConflictRisk]

def FallbackSelection.findings (f : FallbackSelection) : List (Branch String) :=
  [branch f.candidate.person "fallback-selection-factors-owed" [fallbackSelectionId]
    "Bei der Auswahl sind familiäre Beziehungen, persönliche Bindungen und die Gefahr von Interessenkonflikten zu berücksichtigen."
    f.mustConsider,
   branch f.candidate.person "fallback-selection-factors-considered" [fallbackSelectionId]
    "Die nach § 1816 Absatz 3 maßgeblichen Auswahlfaktoren wurden im bezeichneten Fall berücksichtigt."
    f.factorsConsidered]

inductive AgreementPartner where
  | association (recognizedForTerritory : Evidence)
  | authority (competent : Evidence) (fallbackUnderBtOGEstablished : Evidence)
  | unknown | disputed
  deriving Repr

structure VolunteerReview where
  candidate : Candidate
  naturalPersonOutsideProfessionalActivity : Evidence := .unknown
  familyRelation : Evidence := .unknown
  personalBond : Evidence := .unknown
  partner : String := ""
  partnerKind : AgreementPartner := .unknown
  agreement : CaseEvent := {}
  supportsAndAccompaniesUnderBtOG : Evidence := .unknown
  otherwiseJustifiedDeparture : Evidence := .unknown
  deriving Repr

def VolunteerReview.agreementNormallyRequired (f : VolunteerReview) : Guard := .all [f.candidate.context.identified,
  fact volunteerAgreementId "Es handelt sich um eine nicht berufsmäßig tätige natürliche Person" f.naturalPersonOutsideProfessionalActivity,
  absent volunteerAgreementId "Es besteht eine familiäre Beziehung" f.familyRelation,
  absent volunteerAgreementId "Es besteht eine persönliche Bindung" f.personalBond]

def VolunteerReview.validAgreement (f : VolunteerReview) : Guard :=
  let c := f.candidate.context
  .all [f.agreement.forSubject c f.candidate.person f.candidate.person volunteerAgreementId
      "Die betreffende ehrenamtliche Person hat die Betreuung begleitende und unterstützende Vereinbarung geschlossen" c.asOf,
    f.agreement.forRecipient f.partner volunteerAgreementId,
    (match f.partnerKind with
    | .association recognized => fact volunteerAgreementId "Der bezeichnete Verein ist nach § 14 BtOG im betroffenen Bereich anerkannt" recognized
    | .authority competent fallback => .all [fact volunteerAgreementId "Die bezeichnete Betreuungsbehörde ist zuständig" competent,
      fact volunteerAgreementId "Die Behördenvereinbarung fällt unter § 5 Absatz 2 Satz 3 BtOG" fallback]
    | .unknown => gap volunteerAgreementId "Der Vertragspartner der Vereinbarung und seine gesetzliche Stellung sind bekannt"
    | .disputed => fact volunteerAgreementId "Der Vertragspartner der Vereinbarung oder seine Stellung sind streitig" .disputed),
    fact volunteerAgreementId "Die Vereinbarung erfüllt die rechtlich geprüften Anforderungen an Begleitung und Unterstützung nach BtOG"
      f.supportsAndAccompaniesUnderBtOG]

def VolunteerReview.sollConditionMet (f : VolunteerReview) : Guard := .all [f.candidate.context.identified,
  fact volunteerAgreementId "Es handelt sich um eine nicht berufsmäßig tätige natürliche Person" f.naturalPersonOutsideProfessionalActivity,
  .any [fact volunteerAgreementId "Es besteht eine familiäre Beziehung" f.familyRelation,
    fact volunteerAgreementId "Es besteht eine persönliche Bindung" f.personalBond, f.validAgreement]]

def VolunteerReview.exceptionallyJustified (f : VolunteerReview) : Guard := .all [f.agreementNormallyRequired,
  fact volunteerAgreementId "Ein abweichender rechtlich zulässiger Ausnahmefall der Sollvorschrift ist begründet festgestellt"
    f.otherwiseJustifiedDeparture]

def VolunteerReview.findings (f : VolunteerReview) : List (Branch String) :=
  [branch f.candidate.person "unconnected-volunteer-usually-needs-agreement" [volunteerAgreementId]
    "Die unverbundene ehrenamtliche Person soll grundsätzlich nur mit einer Begleitungs- und Unterstützungsvereinbarung bestellt werden."
    f.agreementNormallyRequired,
   branch f.candidate.person "ordinary-volunteer-selection-soll-rule-satisfied" [volunteerAgreementId]
    "Die Befunde entsprechen der Sollvorgabe zur Begleitung und Unterstützung der ehrenamtlichen Person."
    f.sollConditionMet,
   branch f.candidate.person "documented-exception-from-volunteer-soll-rule" [volunteerAgreementId]
    "Ein rechtlich begründeter Ausnahmefall von der Sollregel ist für diese ehrenamtliche Person festgestellt."
    f.exceptionallyJustified]

structure ProfessionalReview where
  candidate : Candidate
  professionalUnder19Two : Evidence := .unknown
  suitableVolunteerAvailable : Evidence := .unknown
  caseCount : Option Nat := none
  actualExtentOfCasesEstablished : Evidence := .unknown
  consideredCount : Evidence := .unknown
  consideredExtent : Evidence := .unknown
  otherwiseJustifiedDeparture : Evidence := .unknown
  deriving Repr

def ProfessionalReview.isProfessional (f : ProfessionalReview) : Guard := .all [f.candidate.context.identified,
  .check "Zur Bestellung erwogene berufliche Person ist bestimmt" !f.candidate.person.isEmpty,
  fact professionalPriorityId "Die Person ist beruflicher Betreuer nach § 19 Absatz 2 BtOG" f.professionalUnder19Two]

def ProfessionalReview.selectionPriorityAllows (f : ProfessionalReview) : Guard := .all [f.isProfessional,
  absent professionalPriorityId "Eine geeignete ehrenamtliche Person steht zur Verfügung" f.suitableVolunteerAvailable]

def ProfessionalReview.exceptionallyJustified (f : ProfessionalReview) : Guard := .all [f.isProfessional,
  fact professionalPriorityId "Eine geeignete ehrenamtliche Person steht zur Verfügung" f.suitableVolunteerAvailable,
  fact professionalPriorityId "Ein rechtlich zulässiger Ausnahmefall der Sollvorschrift ist für die konkrete Bestellung begründet"
    f.otherwiseJustifiedDeparture]

def ProfessionalReview.workloadConsidered (f : ProfessionalReview) : Guard := .all [f.isProfessional,
  (match f.caseCount with | some _ => .top | none => gap workloadId "Anzahl bereits zu führender Betreuungen ist bezeichnet"),
  fact workloadId "Umfang der bereits zu führenden Betreuungen ist im geprüften Fall festgestellt" f.actualExtentOfCasesEstablished,
  fact workloadId "Anzahl bisheriger Betreuungen ist bei der konkreten Auswahl berücksichtigt" f.consideredCount,
  fact workloadId "Umfang bisheriger Betreuungen ist bei der konkreten Auswahl berücksichtigt" f.consideredExtent]

def ProfessionalReview.findings (f : ProfessionalReview) : List (Branch String) :=
  [branch f.candidate.person "ordinary-priority-permits-professional-selection" [professionalPriorityId]
    "Die reguläre Auswahlvorgabe lässt die berufliche Person unter dem Gesichtspunkt des fehlenden geeigneten Ehrenamts in Betracht kommen."
    f.selectionPriorityAllows,
   branch f.candidate.person "professional-selection-soll-exception" [professionalPriorityId]
    "Ein rechtlich begründeter Ausnahmefall vom Vorrang einer verfügbaren ehrenamtlichen Person ist festgestellt."
    f.exceptionallyJustified,
   branch f.candidate.person "number-and-extent-of-existing-cares-reviewed" [workloadId]
    "Die konkrete Auswahl berücksichtigt sowohl Anzahl als auch Umfang der schon geführten Betreuungen."
    f.workloadConsidered]

end Selection

namespace Examples
open Selection

private def c : CaseRef := ⟨"Verfahren B82", "Jo", 80⟩
private def court := "Betreuungsgericht B"
private def holder := "Avi"
private def task : Area := .ordinary "Vermögensangelegenheit V31"
private def event (id actor recipient subject : String) (t : Tick) : CaseEvent :=
  ⟨c.docket, c.person, id, actor, recipient, subject, Event.known t, .yes⟩
private def needAt (t : Tick) : Need := {
  context := { c with asOf := t }, area := task, inabilityToHandleLegally := .yes,
  causedByIllnessOrDisability := .yes, exclusivelyPhysicalCause := .no, unableToCommunicateOwnWill := .no,
  freeWillOpposes := .no, proxyFile := .noEquivalentProxyVerified .yes,
  support := some ⟨{ c with asOf := t }, task, .no, .yes⟩, otherwiseNotRequired := .no }
private def need : Need := needAt 34

private def eligibility : Eligibility := {
  need, court, applicationReference := "Einleitung L7", completedAge := some 42,
  initiation := .ownMotion (event "E14" court "Akte" "Einleitung L7" 12) }
private def physical : Eligibility := { eligibility with
  need := { need with exclusivelyPhysicalCause := .yes } }
private def applied : Eligibility := { physical with
  initiation := .personalRequest (event "E13" c.person court "Einleitung L7" 10) }
private def proxy : AlternativeProxy := ⟨need.context, task, "Karo", "Vollmacht K8", .yes, .yes, .yes⟩
private def withProxy : Eligibility := { eligibility with need := { need with proxyFile := .specified proxy .yes } }
private def withHelp : Eligibility := { eligibility with need := { need with
  support := some ⟨need.context, task, .yes, .unknown⟩ } }

private def ord (id : String) (issued served : Tick) : CourtOrder := {
  context := c, court, reference := id, holder, appointsThisHolderInThisCase := .yes,
  issued := event (id ++ "-ERLASS") court "Akte" id issued,
  notice := .ordinary (event (id ++ "-ZUGANG") court holder id served) }
private def ordinary : CourtOrder := ord "Beschluss C81" 34 37
private def prospective : ProspectiveOrder := {
  eligibility := { eligibility with
    completedAge := some 17, expectedNeedAtMajority := .yes, preliminaryCourtPathLegallyEstablished := .yes,
    appointingAgainstApplicableFreeWill := .no },
  order := ord "Vorgezogener Beschluss E24" 34 38,
  majority := event "VOLLJÄHRIGKEIT M1" c.person "Akte" "Vorgezogener Beschluss E24" 49 }
private def lateNotice : ProspectiveOrder := { prospective with order := ord "Vorgezogener Beschluss E24" 34 51 }
private def lateNoPrognosis : ProspectiveOrder := {
  lateNotice with eligibility := { lateNotice.eligibility with expectedNeedAtMajority := .no } }
private def immediate : CourtOrder := { ordinary with
  notice := .immediate .yes .no .yes (.courtOffice "Geschäftsstelle G4" .yes
    (event "ÜBERGABE A77" court "Geschäftsstelle G4" ordinary.reference 36)) }

private def explicitAreas : List ExpressArea :=
  [.confinement, .libertyRestrictingMeasure, .residenceAbroad, .contacts, .telecommunications, .post]
private def ageAt (order : CourtOrder) (time : Tick) (age : Nat) : Scope.AgeAtOrder :=
  ⟨{ c with asOf := time }, court, order.reference, order.issued.eventId, some age, .yes⟩
private def scope : Scope.Facts := {
  order := ordinary, completeAssignmentList := .yes,
  effectBasis := .ordinary (ageAt ordinary 34 42), stillOperativeInThisCase := .yes,
  assignments := ⟨task, .yes, .no⟩ :: explicitAreas.map (fun kind => ⟨.express kind, .yes, .yes⟩) }
private def justGeneral : Scope.Facts := { scope with assignments := [⟨task, .yes, .no⟩] }
private def prospectiveScope : Scope.Facts := { scope with
  order := prospective.order, effectBasis := .prospective prospective }
private def relabeledAsOrdinary : Scope.Facts := { scope with
  order := lateNotice.order, effectBasis := .ordinary (ageAt lateNotice.order 34 17) }
private def areaReview : Scope.AreaReview := ⟨scope, need, task⟩
private def control : ControlQualifiers := {
  context := { c with asOf := 34 }, power := "V-K94", proxy := "Elif", powerStillInForce := .yes,
  inabilityToExerciseOwnRights := .yes, causedByIllnessOrDisability := .yes,
  concreteIndications := .yes, contraryToAgreement := .no, contraryToExpressedWill := .no,
  contraryToPresumedWill := .yes, controlNeeded := .yes }
private def assignedControl : Scope.ControlReview := {
  office := { scope with assignments := [⟨.proxyOversight control.power, .yes, .no⟩,
    ⟨.thirdPartyDisclosure control.power, .yes, .no⟩] }, control, thirdPartyRightsNeed := .yes }
private def onlyThird : Scope.ControlReview := { assignedControl with office := { assignedControl.office with
  assignments := [⟨.thirdPartyDisclosure control.power, .yes, .no⟩] } }

private def provider : ProviderFacts := {
  context := c, candidate := holder, provider := "Pflegedienst D4", providingThisPersonsCare := .yes,
  dependentOnProvider := .yes, closelyRelatedToProvider := .no,
  noConcreteCollision := .no, reviewOfAllRelevantProvidersComplete := .yes }
private def candidate : Candidate := {
  context := c, person := holder, area := task, legalHandlingTo1821Standard := .yes,
  canMaintainNecessaryPersonalContact := .yes,
  providers := some { provider with providingThisPersonsCare := .no } }
private def preferred : WishRecord := {
  candidate, direction := .prefer holder, wishReference := "Wunsch W4", procedureReference := "Verfahrenseinleitung L7", court,
  expressed := event "ÄUSSERUNG A1" c.person "Vertrauensperson" "Wunsch W4" 20,
  procedureStarted := event "ERÖFFNUNG A2" court "Akte" "Verfahrenseinleitung L7" 25,
  visiblyNoLongerMaintainsWish := .no }
private def refuses := { preferred with direction := .rejectCandidate holder }
private def document : DocumentHolder := {
  context := c, holder := "Ana", court, document := "Verfügung D1", procedureReference := preferred.procedureReference,
  knowledge := event "Kenntnis K11" "Ana" "Akte" preferred.procedureReference 31,
  kind := .directive, possessesDocument := .yes, representsPersonsLegalDeclaration := .yes,
  personWasAdultForProceeding := .yes }
private def sent : DirectiveReview := ⟨document, event "ÜBERMITTLUNG A6" document.holder court document.document 35⟩
private def fallback : FallbackSelection := ⟨candidate, .yes, .no, .yes, .yes, .yes⟩
private def associated : VolunteerReview := {
  candidate, naturalPersonOutsideProfessionalActivity := .yes, familyRelation := .no, personalBond := .no,
  partner := "Betreuungsverein V62", partnerKind := .association .yes,
  agreement := event "VEREINBARUNG A3" holder "Betreuungsverein V62" holder 39,
  supportsAndAccompaniesUnderBtOG := .yes, otherwiseJustifiedDeparture := .no }
private def authority : VolunteerReview := { associated with
  partner := "Betreuungsbehörde B49", partnerKind := .authority .yes .yes,
  agreement := event "VEREINBARUNG B3" holder "Betreuungsbehörde B49" holder 39 }
private def professional : ProfessionalReview := ⟨candidate, .yes, .no, some 12, .yes, .yes, .yes, .no⟩
private def conflicted : Candidate := { candidate with providers := some provider }
private def noSpecificConflict : Candidate := { candidate with providers := some { provider with noConcreteCollision := .yes } }
private def laterWithdrawn : WishRecord := { preferred with
  expressed := event "ÄUSSERUNG A9" c.person court preferred.wishReference 28,
  visiblyNoLongerMaintainsWish := .yes }

private def yes (g : Guard) : Prop := g.established true = true
private def no (g : Guard) : Prop := g.established false = true
private def openBy (g : Guard) : Prop := g.established true = false ∧ g.established false = false
private instance (g : Guard) : Decidable (yes g) := inferInstanceAs (Decidable (g.established true = true))
private instance (g : Guard) : Decidable (no g) := inferInstanceAs (Decidable (g.established false = true))
private instance (g : Guard) : Decidable (openBy g) := inferInstanceAs (Decidable (g.established true = false ∧ g.established false = false))

theorem adult_need_checks_equivalent_help_and_the_same_case :
  yes eligibility.appointAdult ∧ no withProxy.appointAdult ∧ yes withProxy.need.proxySuffices ∧
  no withHelp.appointAdult ∧ yes withHelp.need.supportSuffices ∧
  openBy ({ eligibility with need := { need with proxyFile := .unknown } } : Eligibility).appointAdult ∧
  openBy ({ eligibility with need := { need with proxyFile := .noEquivalentProxyVerified .no } } : Eligibility).appointAdult ∧
  openBy ({ eligibility with need := { need with proxyFile := .specified { proxy with legallyEffectiveInThisScope := .no } .no } } : Eligibility).appointAdult ∧
  openBy ({ withProxy with need := { need with proxyFile := .specified { proxy with area := .ordinary "Anderer Bereich" } .yes } } : Eligibility).appointAdult ∧
  yes ({ withProxy with need := { need with proxyFile := .specified { proxy with fallsOutsideDisqualifiedPersonsUnder1816Six := .no } .yes } } : Eligibility).appointAdult ∧
  no ({ eligibility with need := { need with causedByIllnessOrDisability := .no } } : Eligibility).appointAdult ∧
  no ({ eligibility with need := { need with freeWillOpposes := .yes } } : Eligibility).appointAdult := by decide

theorem own_motion_and_the_solely_physical_cause_are_distinct :
  yes eligibility.properInitiation ∧ yes physical.physicalRequestOnly ∧ no physical.properInitiation ∧
  yes applied.appointAdult ∧
  yes ({ physical with need := { physical.need with unableToCommunicateOwnWill := .yes } } : Eligibility).appointAdult ∧
  openBy ({ physical with need := { physical.need with unableToCommunicateOwnWill := .unknown } } : Eligibility).appointAdult ∧
  no ({ applied with initiation := .personalRequest (event "E13" "Dritte Person" court "Einleitung L7" 10) } : Eligibility).appointAdult := by decide

theorem prospective_order_uses_majority_as_well_as_legal_notice :
  yes prospective.eligibility.appointProspectively ∧ no prospective.eligibility.appointAdult ∧ yes prospective.effective ∧
  prospective.effectAt = some 49 ∧ yes lateNotice.effective ∧ lateNotice.effectAt = some 51 ∧
  no ({ prospective.eligibility with completedAge := some 16 } : Eligibility).appointProspectively ∧
  no ({ prospective.eligibility with expectedNeedAtMajority := .no } : Eligibility).appointProspectively ∧
  openBy ({ prospective with majority := {} } : ProspectiveOrder).effective ∧
  no ({ prospective with majority := { prospective.majority with subject := "Anderer Beschluss" } } : ProspectiveOrder).effective ∧
  yes (immediate.proceduralEffect prospectiveEffectId 36) ∧
  no (({ ordinary with notice := .ordinary (event "E99" court "Andere Person" ordinary.reference 37) } : CourtOrder).proceduralEffect prospectiveEffectId 80) := by decide

theorem ordinary_appointment_requires_adulthood_at_the_identified_order :
  no lateNoPrognosis.effective ∧
  no (relabeledAsOrdinary.explicitAuthority .contacts) ∧ relabeledAsOrdinary.effectTime = none ∧
  openBy (({ scope with order := lateNotice.order } : Scope.Facts).explicitAuthority .contacts) ∧
  (scope.expressFinding .contacts).eventAt = some 37 := by decide

theorem each_court_assignment_has_its_own_scope_and_necessity :
  yes scope.allAreasSpecified ∧ yes areaReview.requiredWhenOrdered ∧
  no ({ areaReview with reviewedArea := .express .post } : Scope.AreaReview).requiredWhenOrdered ∧
  no ({ areaReview with need := needAt 32 } : Scope.AreaReview).requiredWhenOrdered ∧
  (explicitAreas.all (fun a => (scope.explicitAuthority a).established)) = true ∧
  (explicitAreas.all (fun a => (justGeneral.explicitAuthority a).established false)) = true ∧
  openBy (({ justGeneral with completeAssignmentList := .no } : Scope.Facts).explicitAuthority .contacts) ∧
  (prospectiveScope.expressFinding .contacts).eventAt = some 49 ∧
  yes assignedControl.proxyRightsAssigned ∧ yes assignedControl.additionalThirdPartyRightsAssigned ∧
  no onlyThird.additionalThirdPartyRightsAssigned ∧
  no ({ assignedControl with control := { control with power := "V-Fremd" } } : Scope.ControlReview).proxyRightsAssigned ∧
  no ({ assignedControl with control := { control with context := c } } : Scope.ControlReview).proxyRightsAssigned ∧
  openBy ({ assignedControl with control := { control with concreteIndications := .unknown } } : Scope.ControlReview).proxyRightsAssigned := by decide

theorem personal_wishes_depend_on_their_direction_and_continuity :
  yes candidate.suitable ∧ yes preferred.followPreference ∧ yes preferred.earlierWishContinues ∧ yes refuses.honorRefusal ∧
  no ({ preferred with visiblyNoLongerMaintainsWish := .yes } : WishRecord).followPreference ∧
  openBy ({ preferred with visiblyNoLongerMaintainsWish := .unknown } : WishRecord).followPreference ∧
  no ({ refuses with direction := .rejectAnyAppointment } : WishRecord).honorRefusal ∧
  no ({ refuses with direction := .rejectCandidate "Fremde Person" } : WishRecord).honorRefusal ∧
  no ({ preferred with candidate := { candidate with canMaintainNecessaryPersonalContact := .no } } : WishRecord).followPreference ∧
  no laterWithdrawn.followPreference ∧
  no ({ laterWithdrawn with direction := .rejectCandidate holder } : WishRecord).honorRefusal ∧
  yes ({ laterWithdrawn with visiblyNoLongerMaintainsWish := .no } : WishRecord).followPreference ∧
  yes ({ preferred with candidate := conflicted } : WishRecord).preferredIfSuitable ∧
  no ({ preferred with candidate := conflicted } : WishRecord).followPreference ∧
  yes ({ preferred with candidate := noSpecificConflict } : WishRecord).followPreference := by decide

theorem document_transmission_does_not_follow_from_possession_alone :
  yes sent.transferOwed ∧ yes sent.transferred ∧
  yes ({ sent with transfer := {} } : DirectiveReview).transferOwed ∧
  openBy ({ sent with transfer := {} } : DirectiveReview).transferred ∧
  no ({ sent with transfer := { sent.transfer with recipient := "Andere Stelle" } } : DirectiveReview).transferred ∧
  no ({ sent with possession := { document with kind := .authorization } } : DirectiveReview).transferOwed ∧
  no ({ sent with transfer := event "T20" document.holder court document.document 26 } : DirectiveReview).transferred := by decide

theorem ordinary_selection_factors_and_statutory_exceptions_are_separate :
  yes fallback.mustConsider ∧ yes fallback.factorsConsidered ∧
  openBy ({ fallback with consideredPersonalBonds := .unknown } : FallbackSelection).factorsConsidered ∧
  yes associated.agreementNormallyRequired ∧ yes associated.sollConditionMet ∧ yes authority.sollConditionMet ∧
  no ({ authority with partnerKind := .authority .yes .no } : VolunteerReview).sollConditionMet ∧
  yes ({ associated with familyRelation := .yes, agreement := {} } : VolunteerReview).sollConditionMet ∧
  yes professional.selectionPriorityAllows ∧ yes professional.workloadConsidered ∧
  no ({ professional with suitableVolunteerAvailable := .yes } : ProfessionalReview).selectionPriorityAllows ∧
  openBy ({ professional with caseCount := none } : ProfessionalReview).workloadConsidered ∧
  yes conflicted.providerBar ∧ no conflicted.providerException ∧
  no noSpecificConflict.providerBar ∧ yes noSpecificConflict.providerException ∧
  openBy ({ conflicted with providers := some { provider with noConcreteCollision := .unknown } } : Candidate).providerBar := by decide

private def caseRow (id description : String) (findings : List (Branch String))
    (issues : List String := []) : PackageCase :=
  ⟨"BETREUERBESTELLUNG-" ++ id, description, findings, some c.asOf, [], issues⟩

def cases : List PackageCase := [
  caseRow "ADULT-NEEDS-APPOINTMENT" "Eine volljährige Person kann V31 krankheits- oder behinderungsbedingt nicht rechtlich besorgen. Die Alternativen sind für V31 geprüft."
    eligibility.findings,
  caseRow "ADULT-FREE-WILL-OPPOSES" "Die Person lehnt die Bestellung für V31 nach dem rechtlich festgestellten freien Willen ab."
    ({ eligibility with need := { need with freeWillOpposes := .yes } } : Eligibility).findings,
  caseRow "SAME-PROXY-SUFFICES" "Festgestellte wirksame Vollmacht erlaubt dem nicht ausgeschlossenen Bevollmächtigten die gleichwertige Besorgung von V31."
    withProxy.findings,
  caseRow "MISMATCHED-PROXY-LEAVES-NEED-OPEN" "Der einzige Vollmachtsbefund behandelt einen anderen Aufgabenbereich."
    ({ withProxy with need := { need with proxyFile := .specified { proxy with area := .ordinary "Andere Angelegenheit" } .yes } } : Eligibility).findings,
  caseRow "MISSING-PROXY-DOSSIER" "Ob eine gleichwertige Vollmacht für V31 besteht, bleibt offen."
    ({ eligibility with need := { need with proxyFile := .unknown } } : Eligibility).findings,
  caseRow "NONREPRESENTATIVE-SUPPORT-SATISFIES" "Andere soziale Hilfe kann die konkrete Angelegenheit ohne Einsetzung eines gesetzlichen Vertreters erledigen."
    withHelp.findings,
  caseRow "PHYSICAL-ONLY-REQUEST-MISSING" "Bei rein körperlicher Ursache kann die Person ihren Willen kundtun. Das Verfahren ist von Amts wegen eingeleitet."
    physical.findings,
  caseRow "PHYSICAL-ONLY-PERSONAL-REQUEST" "Bei rein körperlicher Ursache hat die Person selbst beim Gericht den nachgewiesenen Antrag gestellt."
    applied.findings,
  caseRow "PHYSICAL-ONLY-OWN-MOTION-EXCEPTION" "Bei rein körperlicher Ursache kann die Person nach dem rechtlich eingeordneten Befund ihren Willen nicht kundtun."
    ({ physical with need := { physical.need with unableToCommunicateOwnWill := .yes } } : Eligibility).findings,
  caseRow "PHYSICAL-ONLY-DISCLOSURE-OPEN" "Ob die Person ihren Willen kundtun kann, fehlt im vorliegenden Befund."
    ({ physical with need := { physical.need with unableToCommunicateOwnWill := .unknown } } : Eligibility).findings,
  caseRow "SEVENTEEN-ORDER-AND-MAJORITY" "Die prognostische Bestellung erfolgt mit rechtlich vollendeten 17 Jahren. Die Bekanntgabe t38 und der Eintritt der Volljährigkeit t49 sind getrennt."
    prospective.findings,
  caseRow "SEVENTEEN-ORDER-LATER-NOTICE" "Volljährigkeit t49, rechtlich maßgebliche Bekanntgabe t51."
    lateNotice.findings,
  caseRow "SIXTEEN-NO-PROSPECTIVE-ORDER" "Der Altersbefund beim vorgezogenen Beschluss beträgt 16 Jahre."
    ({ prospective with eligibility := { prospective.eligibility with completedAge := some 16 } } : ProspectiveOrder).findings,
  caseRow "PROSPECTIVE-MAJORITY-OPEN" "Die frühere Eignung zur vorgezogenen Bestellung ist belegt. Der Zeitpunkt der Volljährigkeit fehlt."
    ({ prospective with majority := {} } : ProspectiveOrder).findings,
  caseRow "SCOPES-INDIVIDUALLY-SPECIFIED" "Der Beschluss benennt die Bereiche einzeln. Für V31 ist die Notwendigkeit im richtigen Zeitpunkt geprüft."
    areaReview.findings,
  caseRow "NEED-FOR-DIFFERENT-AREA" "Für die Postangelegenheit wird nur ein Erforderlichkeitsbefund zu V31 vorgelegt."
    ({ areaReview with reviewedArea := .express .post } : Scope.AreaReview).findings,
  caseRow "SIX-EXPRESS-AREAS" "Die Akte belegt für jede der sechs rechtlich besonders bezeichneten Entscheidungen eine ausdrückliche Anordnung."
    (explicitAreas.map scope.expressFinding) ["Materielle Voraussetzungen und weitere Genehmigungen der jeweils betroffenen Einzelmaßnahmen sind gesondert."] ,
  caseRow "GENERAL-SCOPE-DOES-NOT-AUTHORIZE-SIX-DECISIONS" "Der vollständige Beschluss umfasst allein V31 und enthält keine der sechs besonderen Zuständigkeitszuweisungen."
    (explicitAreas.map justGeneral.expressFinding),
  caseRow "MISSING-EXPRESS-SCOPE-OPEN" "Die Erhebung der ausdrücklichen gerichtlichen Zuweisungen ist unvollständig."
    (explicitAreas.map ({ justGeneral with completeAssignmentList := .no } : Scope.Facts).expressFinding),
  caseRow "PROSPECTIVE-EXPRESS-AREA-STARTS-WITH-MAJORITY" "Für den ausdrücklich zugewiesenen Umgang liegt die Bekanntgabe t38 vor. Rechtswirkung tritt mit der Volljährigkeit t49 ein."
    [prospectiveScope.expressFinding .contacts],
  caseRow "ORDINARY-ROUTE-REQUIRES-AGE-AT-ORDER" "Der Erlass erfolgte mit 17 ohne erforderliche Prognose. Auch bei Bekanntgabe nach Volljährigkeit trägt der reguläre Bestellungsweg nicht."
    (lateNoPrognosis.findings ++ [relabeledAsOrdinary.expressFinding .contacts]),
  caseRow "CONTROL-WITH-ADDITIONAL-THIRD-PARTY-DISCLOSURE" "Der Kontrolltatbestand ist für dieselbe Vollmacht festgestellt. Ein eigenständiger weiterer Aufgabenbereich betrifft Auskunft und Rechenschaft Dritter."
    assignedControl.findings,
  caseRow "THIRD-PARTY-CONTROL-NEEDS-ASSIGNED-PROXY-RIGHTS" "Die vollständige Liste enthält den weiteren Bereich gegen Dritte ohne Bereich gegen den Bevollmächtigten."
    onlyThird.findings,
  caseRow "CONTROL-FACTS-OPEN" "Konkrete Anhaltspunkte für die Abweichung vom Willen des Vollmachtgebers fehlen im vorliegenden Befund."
    ({ assignedControl with control := { control with concreteIndications := .unknown } } : Scope.ControlReview).findings,
  caseRow "SUITABLE-PREFERRED-PERSON" "Die Person hält am vor Einleitung erklärten Vorschlag fest. Rechtsbesorgung und persönlicher Kontakt sind für V31 möglich."
    (candidate.findings ++ preferred.findings),
  caseRow "PREFERRED-PERSON-UNSUITABLE" "Die Person kann den für V31 notwendigen persönlichen Kontakt nicht halten."
    (({ candidate with canMaintainNecessaryPersonalContact := .no } : Candidate).findings ++
      ({ preferred with candidate := { candidate with canMaintainNecessaryPersonalContact := .no } } : WishRecord).findings),
  caseRow "EARLIER-WISH-WITHDRAWN" "Es steht fest, dass die Person den früheren konkreten Auswahlwunsch nicht mehr aufrechterhält."
    ({ preferred with visiblyNoLongerMaintainsWish := .yes } : WishRecord).findings,
  caseRow "EARLIER-WISH-CONTINUITY-OPEN" "Die vor Einleitung erklärte Wahl ist belegt. Ob sie fortbesteht, bleibt offen."
    ({ preferred with visiblyNoLongerMaintainsWish := .unknown } : WishRecord).findings,
  caseRow "WISH-WITHDRAWN-AFTER-PROCEDURE-START" "Der Wunsch wurde im Verfahren erklärt und bei der späteren Auswahl erkennbar nicht mehr aufrechterhalten."
    laterWithdrawn.findings,
  caseRow "CANDIDATE-SPECIFIC-REFUSAL" "Die Person widerspricht der Bestellung des konkret bezeichneten Avi."
    refuses.findings,
  caseRow "REJECTION-OF-CARE-AS-SUCH" "Die Erklärung richtet sich gegen die Betreuung als solche."
    ({ refuses with direction := .rejectAnyAppointment } : WishRecord).findings,
  caseRow "EXACT-DIRECTIVE-TRANSMITTED" "Besitz der Verfügung, Kenntnis vom Verfahren und spätere Übermittlung gerade dieses Dokuments sind festgestellt."
    sent.findings,
  caseRow "DIRECTIVE-DELIVERY-OPEN" "Die Vorlagepflicht ist belegt. Ob das Gericht die genau zugeordnete Übermittlung erhalten hat, bleibt offen."
    ({ sent with transfer := {} } : DirectiveReview).findings,
  caseRow "SELECTION-FACTORS-CONSIDERED" "Nach vollständiger Prüfung fehlt ein bestellbarer Vorschlag. Alle drei gesetzlichen Gesichtspunkte sind erwogen."
    fallback.findings,
  caseRow "SELECTION-FACTORS-OPEN" "Bei fehlendem bestellbarem Vorschlag bleibt die Berücksichtigung der persönlichen Bindungen ungeklärt."
    ({ fallback with consideredPersonalBonds := .unknown } : FallbackSelection).findings,
  caseRow "VOLUNTEER-ASSOCIATION-AGREEMENT" "Die unverbundene ehrenamtliche Person hat nachweislich eine einschlägige Vereinbarung mit einem anerkannten Betreuungsverein geschlossen."
    associated.findings,
  caseRow "VOLUNTEER-AUTHORITY-AGREEMENT" "Die zuständige Behörde erfüllt den gesetzlichen Auffangfall bei fehlendem anerkanntem Verein und hat die konkrete Vereinbarung getroffen."
    authority.findings,
  caseRow "VOLUNTEER-WITH-PERSONAL-BOND" "Die rechtlich festgestellte persönliche Bindung trägt die persönliche Ausnahme der Sollvorschrift."
    ({ associated with personalBond := .yes, agreement := {} } : VolunteerReview).findings,
  caseRow "VOLUNTEER-AGREEMENT-OPEN" "Für eine unverbundene ehrenamtliche Person liegt keine Feststellung über eine entsprechende Vereinbarung vor."
    ({ associated with agreement := {} } : VolunteerReview).findings,
  caseRow "PROFESSIONAL-AND-EXISTING-WORKLOAD" "Ein Ehrenamt steht nicht zur Verfügung. Beim beruflichen Betreuer sind Zahl und Umfang der bestehenden Betreuungen berücksichtigt."
    professional.findings,
  caseRow "VOLUNTEER-HAS-ORDINARY-PRIORITY" "Eine geeignete ehrenamtliche Person ist verfügbar. Der Umfang bisheriger Betreuungen der beruflichen Person bleibt ungeklärt."
    ({ professional with suitableVolunteerAvailable := .yes, actualExtentOfCasesEstablished := .unknown } : ProfessionalReview).findings,
  caseRow "CONCRETE-PROVIDER-CONFLICT" "Der Kandidat ist vom Anbieter abhängig, der die Person versorgt. Die konkrete Gefahr ist nicht ausgeschlossen."
    conflicted.findings,
  caseRow "SUITABLE-PREFERENCE-BARRED-BY-PROVIDER-RELATIONSHIP" "Die geeignete Wunschperson ist vom versorgenden Anbieter abhängig. Das konkrete Auswahlhindernis bleibt trotz des Wunsches bestehen."
    (conflicted.findings ++ ({ preferred with candidate := conflicted } : WishRecord).findings),
  caseRow "PROVIDER-EXCEPTION-NO-CONCRETE-DANGER" "Trotz der Verbindung zum Versorgungsträger ist die konkrete Gefahr einer Interessenkollision ausgeschlossen."
    noSpecificConflict.findings,
  caseRow "PROVIDER-RISK-OPEN" "Die Verbindung zum zuständigen Versorgungsträger steht fest. Die konkrete Gefahr bleibt offen."
    ({ conflicted with providers := some { provider with noConcreteCollision := .unknown } } : Candidate).findings]

end Examples

def package : Package := ⟨"adult-care-appointment", "Bestellung und Auswahl rechtlicher Betreuer nach §§ 1814–1816 BGB", Examples.cases⟩

end GermanLegalLean.BGB.AdultCareAppointment
