import GermanLegalLean.Statutes.BGB.AdultCareDutiesAndWishes

namespace GermanLegalLean.BGB.AdultCareAssetManagement

open AdultCareAppointment (Area CaseEvent CaseRef)
open AdultCareDutiesAndWishes
open KinshipAndParentage (Event)

private def separateId := "bgb.1836.1.1.keep-assets-separate"
private def communityId := "bgb.1836.1.2.shared-property-exception"
private def ownUseId := "bgb.1836.2.1.no-use-for-caretaker"
private def agreementId := "bgb.1836.2.2.voluntary-caretaker-agreement"
private def ownNoticeId := "bgb.1836.2.3.notify-actual-use-under-agreement"
private def householdId := "bgb.1836.3.1.household-and-disposal-money-exception"
private def directiveId := "bgb.1837.1.1.apply-donor-or-testator-instruction"
private def liftId := "bgb.1837.2.1.court-may-lift-directive-for-danger"
private def donorConsentId := "bgb.1837.2.2.living-donor-consent-suffices"
private def substituteId := "bgb.1837.2.3.substitute-consent-for-unavailable-donor"
private def wishesId := "bgb.1838.1.1.wishes-in-financial-matters"
private def presumptionId := "bgb.1838.1.2.presumption-for-statutory-standards"
private def departureNoticeId := "bgb.1838.2.1.prompt-notice-of-required-departure"
private def standardsOrderId := "bgb.1838.2.2.court-may-order-statutory-standards"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]
private def gap (source label : String) : Guard := fact source label .unknown
private def same (source label selected actual : String) : Guard :=
  if selected.isEmpty || actual.isEmpty then gap source label else .check label (selected == actual)
private def before (source label : String) (a b : Option Tick) (strict : Bool := true) : Guard :=
  match a, b with
  | some x, some y =>
    if strict && x == y then gap source (label ++ " · Reihenfolge an derselben Zeitmarke")
    else .check label (if strict then x < y else x ≤ y)
  | _, _ => gap source label
private def atDate (source label : String) (a : Option Tick) (b : Tick) : Guard :=
  match a with
  | some t => .check label (t == b)
  | none => gap source label
private def verifiedTime (f : CaseEvent) : Option Tick :=
  if f.event.occurred == .yes && f.qualified == .yes then f.event.time else none
private def withoutUnverifiedTime (f : CaseEvent) : CaseEvent :=
  { f with event := { f.event with time := verifiedTime f } }
private def bindsEvent (f : CaseEvent) (c : CaseRef) (actor subject source : String) : Guard :=
  .all [f.matches c source,
    same source "Vorgang gehört zum konkret bezeichneten Handelnden oder Betroffenen" actor f.actor,
    same source "Vorgang betrifft genau den bezeichneten Gegenstand" subject f.subject]

private def branch (subject id : String) (sources : List String) (outcome : String) (g : Guard)
    (eventAt : Option Tick := none) : Branch String :=
  ⟨"adult-care-asset-management-" ++ id, sources, subject, outcome, g, if g.established then eventAt else none⟩

structure AssetMatter where
  matter : Matter
  asset : String
  assignedManagementIncludesAsset : Evidence := .unknown
  assetBelongsToPerson : Evidence := .unknown
  deriving Repr

def AssetMatter.covered (f : AssetMatter) (source : String) : Guard := .all [f.matter.covered source,
  .check "Die Vermögensposition ist eigenständig bezeichnet" !f.asset.isEmpty,
  fact source "Die konkrete Vermögensposition fällt unter die zugewiesene Verwaltung" f.assignedManagementIncludesAsset,
  fact source "Die konkrete Vermögensposition gehört ganz oder anteilig zum Vermögen der betreuten Person" f.assetBelongsToPerson]

def AssetMatter.matchesReview (f : AssetMatter) (w : Wishes.Review) (source : String) : Guard := .all [
  .check "Willensprüfung gehört zum selben Verfahren, Amt, Aufgabenbereich und Bewertungszeitpunkt"
    (w.matter.context == f.matter.context && w.matter.area == f.matter.area &&
      w.matter.office.order.reference == f.matter.office.order.reference &&
      w.matter.office.order.holder == f.matter.office.order.holder),
  same source "Willensprüfung betrifft genau dieselbe Handlungsfrage" f.matter.question w.matter.question,
  .check "Willensprüfung betrifft denselben Adressaten oder dieselbe Verwendung zugunsten einer Person"
    (w.matter.audience == f.matter.audience)]

def AssetMatter.supportedByWill (f : AssetMatter) (w : Wishes.Review) (source : String) : Guard :=
  let bound := f.matchesReview w source
  if bound.established then .all [bound, .any [w.followableWishSupports, w.presumedWillSupports]]
  else gap source "Ein Willensbefund für genau diese Handlung ist geklärt"

inductive MeasureKind where
  | separateSharedProperty | liftDirective | substituteConsent | applyStandards
  deriving BEq, Repr

structure CourtMeasure where
  kind : MeasureKind
  issued : CaseEvent := {}
  effect : CaseEvent := {}
  effectForOrder : String := ""
  actuallyEffectiveForSubject : Evidence := .unknown
  deriving Repr

def CourtMeasure.by (f : CourtMeasure) (c : CaseRef) (court subject source : String) (kind : MeasureKind) : Guard := .all [
  .check "Die gerichtliche Entscheidung ist der zutreffenden Rechtsfolge zugeordnet" (f.kind == kind),
  (withoutUnverifiedTime f.issued).forSubject c court subject source "Gerichtliche Entscheidung über den konkret bezeichneten Gegenstand ist erlassen" c.asOf,
  (withoutUnverifiedTime f.effect).forSubject c court subject source "Ein hierfür maßgeblicher rechtlicher Wirksamkeitsvorgang ist festgestellt" c.asOf,
  same source "Der Wirksamkeitsvorgang gehört zur konkreten gerichtlichen Anordnung" f.issued.eventId f.effectForOrder,
  before source "Wirksamwerden ist bei oder nach Erlass des konkreten Beschlusses festgestellt"
    (verifiedTime f.issued) (verifiedTime f.effect) false,
  fact source "Der bezeichnete Beschluss ist für diese Frage im vorgesehenen Umfang wirksam" f.actuallyEffectiveForSubject]

inductive MeasureRecord where
  | established (measure : CourtMeasure) | absent (completeInquiry : Evidence) | unknown | disputed
  deriving Repr

def MeasureRecord.effectTime (f : MeasureRecord) : Option Tick :=
  match f with
  | .established m => m.effect.event.time
  | _ => none

def MeasureRecord.by (f : MeasureRecord) (c : CaseRef) (court subject source : String) (kind : MeasureKind) : Guard :=
  match f with
  | .established m => .any [m.by c court subject source kind,
      gap source "Weitere einschlägige gerichtliche Entscheidungen sind ohne vollständigen Befund offen"]
  | .absent .yes => fact source "Die bezeichnete wirksame gerichtliche Anordnung liegt nach vollständiger Prüfung vor" .no
  | .absent .disputed | .disputed => fact source "Bestand der einschlägigen gerichtlichen Anordnung ist streitig" .disputed
  | _ => gap source "Bestand der einschlägigen gerichtlichen Anordnung ist festgestellt"

inductive JointOrigin where
  | alreadyHeldAtAppointment (asAtAppointment : Evidence)
  | acquiredDuringCare (acquired : CaseEvent)
  | notJoint | unknown | disputed
  deriving Repr

structure Separation where
  subject : AssetMatter
  court : String
  jointOrigin : JointOrigin := .unknown
  remainsSharedByTheSameTwoPeople : Evidence := .unknown
  contraryDirection : MeasureRecord := .unknown
  actuallyKeptSeparate : Evidence := .unknown
  deriving Repr

def Separation.propertyShared (f : Separation) : Guard :=
  let m := f.subject.matter
  .all [f.subject.covered communityId,
    fact communityId "Dasselbe Vermögen gehört weiterhin Betreuer und betreuter Person gemeinschaftlich"
      f.remainsSharedByTheSameTwoPeople,
    match f.jointOrigin with
    | .alreadyHeldAtAppointment established =>
      fact communityId "Gemeinschaftliches Vermögen bestand zwischen diesen Personen schon bei wirksamer Bestellung" established
    | .acquiredDuringCare acquired =>
      let linked : Guard := .all [bindsEvent acquired m.context m.context.person f.subject.asset communityId,
        acquired.forRecipient m.office.order.holder communityId]
      if Guard.established linked then .all [
        (withoutUnverifiedTime acquired).forSubject m.context m.context.person f.subject.asset communityId
          "Dieser Vermögenswert kam für Betreuer und Betreuten gemeinschaftlich hinzu" m.context.asOf,
        before communityId "Neues gemeinschaftliches Vermögen kam während der Betreuung hinzu"
          m.office.effectTime (verifiedTime acquired)]
      else gap communityId "Gemeinschaftlicher Erwerb ist diesem Vermögen und diesen beiden Personen genau zugeordnet"
    | .notJoint => fact communityId "Vermögensgegenstand gehört beiden Personen gemeinschaftlich" .no
    | .unknown => gap communityId "Entstehungsgrund des bezeichneten gemeinschaftlichen Vermögens ist festgestellt"
    | .disputed => fact communityId "Entstehungsgrund des gemeinschaftlichen Vermögens ist streitig" .disputed]

def Separation.exceptionApplies (f : Separation) : Guard := .all [f.propertyShared,
  .deny (f.contraryDirection.by f.subject.matter.context f.court f.subject.asset communityId .separateSharedProperty)]

def Separation.dutyApplies (f : Separation) : Guard := .all [f.subject.covered separateId, .deny f.exceptionApplies]

def Separation.compliance (f : Separation) : Guard := .all [f.dutyApplies,
  fact separateId "Der Vermögensgegenstand wird im bezeichneten Umfang getrennt gehalten" f.actuallyKeptSeparate]

def Separation.findings (f : Separation) : List (Branch String) :=
  let asset := f.subject.asset
  [branch asset "keep-persons-assets-separate" [separateId] "Der Betreuer hat die geprüfte Vermögensposition getrennt von seinem Vermögen zu halten." f.dutyApplies,
   branch asset "separate-administration-confirmed" [separateId] "Die tatsächliche getrennte Verwaltung ist für die pflichtige Position belegt." f.compliance,
   branch asset "shared-property-exception" [communityId] "Das bezeichnete gemeinschaftliche Vermögen fällt unter die Ausnahme vom Trennungsgebot." f.exceptionApplies]

inductive HouseholdAsset where
  | furnitureOrOtherHouseholdItem | disposalMoney (neededForThisPersonsExpenses : Evidence)
  | other | unknown | disputed
  deriving Repr

def HouseholdAsset.qualifies (f : HouseholdAsset) : Guard :=
  match f with
  | .furnitureOrOtherHouseholdItem => fact householdId "Die konkrete Sache ist rechtlich als Haushaltsgegenstand bestimmt" .yes
  | .disposalMoney needed => fact householdId "Geld des Betreuten wird für dessen Ausgaben im Sinne des § 1839 benötigt" needed
  | .other => fact householdId "Die konkrete Position ist Haushaltsgegenstand oder Verfügungsgeld nach § 1839" .no
  | .unknown => gap householdId "Die konkrete Position ist Haushaltsgegenstand oder Verfügungsgeld nach § 1839"
  | .disputed => fact householdId "Die Einordnung als Haushaltsgegenstand oder Verfügungsgeld nach § 1839 ist streitig" .disputed

structure UseAgreement where
  reference : String
  affectedAsset : String
  made : CaseEvent := {}
  validAtUseForThisAgreement : Evidence := .unknown
  deriving Repr

inductive AgreementRecord where
  | established (agreement : UseAgreement) | absent (completeInquiry : Evidence) | unknown | disputed
  deriving Repr

structure OwnUse where
  subject : AssetMatter
  observedAt : Tick
  court : String
  useForCaretaker : Evidence := .unknown
  volunteerAtUse : Evidence := .unknown
  agreement : AgreementRecord := .unknown
  currentSharedHousehold : Evidence := .unknown
  formerSharedHousehold : Evidence := .unknown
  householdAsset : HouseholdAsset := .unknown
  wish : Option Wishes.Review := none
  actualUse : CaseEvent := {}
  usedUnderAgreement : Evidence := .unknown
  useAgreementReference : String := ""
  notified : CaseEvent := {}
  notificationForUseEvent : String := ""
  notifiedAgreement : String := ""
  disclosedTerms : Evidence := .unknown
  deriving Repr

def OwnUse.withinScope (f : OwnUse) : Guard := .all [f.subject.covered ownUseId,
  .check "Verwendung zugunsten dieses Betreuers ist spätestens am Beobachtungsstichtag zu beurteilen"
    (f.subject.matter.context.asOf ≤ f.observedAt),
  fact ownUseId "Die konkret bezeichnete Verwendung dient dem Betreuer selbst" f.useForCaretaker]

def OwnUse.exactAgreement (f : OwnUse) : Guard :=
  let m := f.subject.matter
  match f.agreement with
  | .absent .yes => fact agreementId "Eine wirksame Vereinbarung über die konkrete Verwendung liegt vor" .no
  | .absent .disputed | .disputed => fact agreementId "Die konkrete Verwendungsvereinbarung ist streitig" .disputed
  | .established a =>
    let linked : Guard := .all [
      .check "Die Vereinbarung ist eigenständig bezeichnet" !a.reference.isEmpty,
      same agreementId "Die Vereinbarung bezieht sich auf genau die bezeichnete Vermögensposition" f.subject.asset a.affectedAsset,
      bindsEvent a.made m.context m.context.person m.question agreementId,
      a.made.forRecipient m.office.order.holder agreementId]
    if linked.established then .all [linked,
      (withoutUnverifiedTime a.made).forSubject m.context m.context.person m.question agreementId
        "Die Vereinbarung mit der betreuten Person erfasst die konkret bezeichnete Verwendung" m.context.asOf,
      fact agreementId "Vereinbarung der betroffenen Personen ist am Verwendungszeitpunkt hierfür wirksam" a.validAtUseForThisAgreement]
    else gap agreementId "Ein für genau diese Personen und Verwendung bestimmter Vereinbarungsbeleg ist vorgelegt"
  | _ => gap agreementId "Eine wirksame Vereinbarung über genau diese Verwendung ist geprüft"

def OwnUse.volunteerException (f : OwnUse) : Guard := .all [f.withinScope,
  fact agreementId "Der konkrete Betreuer führt das Amt im Verwendungszeitpunkt ehrenamtlich" f.volunteerAtUse,
  f.exactAgreement]

def OwnUse.householdException (f : OwnUse) : Guard := .all [f.withinScope, f.householdAsset.qualifies,
  .any [fact householdId "Betreuer und betreute Person führen einen gemeinsamen Haushalt" f.currentSharedHousehold,
    fact householdId "Betreuer und betreute Person haben einen gemeinsamen Haushalt geführt" f.formerSharedHousehold],
  match f.wish with
  | none => gap householdId "Die Verwendung entspricht dem einschlägigen Wunsch oder mutmaßlichen Willen"
  | some w => f.subject.supportedByWill w householdId]

def OwnUse.prohibited (f : OwnUse) : Guard := .all [f.withinScope, .deny f.volunteerException, .deny f.householdException]

def OwnUse.noticeOwed (f : OwnUse) : Guard :=
  let m := f.subject.matter
  .all [f.volunteerException,
    (withoutUnverifiedTime f.actualUse).forSubject m.context m.office.order.holder m.question ownNoticeId
      "Die konkret bezeichnete Eigennutzung hat tatsächlich stattgefunden" f.observedAt,
    atDate ownNoticeId "Der Tatsachenvorgang liegt am für Amt, Ehrenamt und Vereinbarung geprüften Verwendungszeitpunkt"
      (verifiedTime f.actualUse) m.context.asOf,
    (match f.agreement with
    | .established a => same ownNoticeId "Die Nutzung bezieht sich auf genau die bezeichnete Verwendungsvereinbarung"
      a.reference f.useAgreementReference
    | _ => gap ownNoticeId "Die der tatsächlichen Verwendung zugeordnete Vereinbarung ist bezeichnet"),
    fact ownNoticeId "Bei der konkreten Nutzung machte der Betreuer von der bezeichneten Vereinbarung Gebrauch"
      f.usedUnderAgreement]

def OwnUse.noticeFulfilled (f : OwnUse) : Guard :=
  let m := f.subject.matter
  .all [f.noticeOwed,
    (withoutUnverifiedTime f.notified).forSubject m.context m.office.order.holder m.question ownNoticeId
      "Die Verwendung wurde dem Betreuungsgericht angezeigt" f.observedAt,
    f.notified.forRecipient f.court ownNoticeId,
    same ownNoticeId "Die Anzeige bezieht sich auf genau das festgestellte Verwendungsereignis" f.actualUse.eventId f.notificationForUseEvent,
    (match f.agreement with
    | .established a => same ownNoticeId "Die Anzeige bezeichnet dieselbe Vereinbarung" a.reference f.notifiedAgreement
    | _ => gap ownNoticeId "Die in der Anzeige dargelegte Vereinbarung ist festgestellt"),
    before ownNoticeId "Anzeige liegt bei oder nach der wirklichen Verwendung" (verifiedTime f.actualUse) (verifiedTime f.notified) false,
    fact ownNoticeId "In der Anzeige wird die Vereinbarung dargelegt" f.disclosedTerms]

def OwnUse.findings (f : OwnUse) : List (Branch String) :=
  let q := f.subject.matter.question
  [branch q "own-use-prohibited" [ownUseId] "Die konkret betrachtete Verwendung zugunsten des Betreuers ist nach § 1836 untersagt." f.prohibited,
   branch q "own-use-volunteer-agreement" [agreementId] "Die bezeichnete Vereinbarung mit dem ehrenamtlichen Betreuer nimmt die Verwendung vom Verbot aus." f.volunteerException,
   branch q "own-use-former-or-current-household" [householdId] "Der konkrete Haushaltsbezug und der rechtlich maßgebliche Wille nehmen diese Verwendung vom Verbot aus." f.householdException,
   branch q "notice-of-use-required" [ownNoticeId] "Die unter der Vereinbarung tatsächlich erfolgte Verwendung ist dem Gericht unter Darlegung der Vereinbarung anzuzeigen."
      f.noticeOwed f.actualUse.event.time,
   branch q "use-and-agreement-notified" [ownNoticeId] "Die zugeordnete Anzeige und die Darlegung der Vereinbarung sind belegt."
      f.noticeFulfilled f.notified.event.time]

inductive AcquisitionKind where
  | succession | gratuitousAtDeath | gratuitousDuringLife | other | unknown | disputed
  deriving Repr

inductive InstructionKind where
  | testamentary | attachedToGift | other | unknown | disputed
  deriving Repr

inductive AuthorStatus where
  | alive (established : Evidence) | deceased (death : CaseEvent) | unknown | disputed
  deriving Repr

inductive ConsentRecord where
  | consented (event : CaseEvent) (instruction : String) (legallySufficient : Evidence)
  | refused (event : CaseEvent) (instruction : String)
  | absent (completeInquiry : Evidence) | unknown | disputed
  deriving Repr

structure DirectedManagement where
  subject : AssetMatter
  court : String
  author : String
  instruction : String
  acquisitionKind : AcquisitionKind := .unknown
  acquired : CaseEvent := {}
  legalLinkWithAcquisition : Evidence := .unknown
  instructionKind : InstructionKind := .unknown
  declaration : CaseEvent := {}
  validInstructionAddressesCaretaker : Evidence := .unknown
  authorStatus : AuthorStatus := .unknown
  continuingInstructionEndangersAssets : Evidence := .unknown
  donorResponse : ConsentRecord := .unknown
  donorPermanentlyCannotDeclare : Evidence := .unknown
  donorWhereaboutsPermanentlyUnknown : Evidence := .unknown
  lifted : MeasureRecord := .unknown
  surrogateConsent : MeasureRecord := .unknown
  surrogateForInstruction : String := ""
  deriving Repr

def DirectedManagement.qualifyingInstrument (f : DirectedManagement) : Guard :=
  fact directiveId "Die konkrete Anordnung wurde durch letztwillige Verfügung oder bei der zugehörigen unentgeltlichen Drittzuwendung getroffen"
    (match f.acquisitionKind, f.instructionKind with
      | .succession, .testamentary | .gratuitousAtDeath, .attachedToGift | .gratuitousDuringLife, .attachedToGift => .yes
      | .disputed, _ | _, .disputed => .disputed
      | .unknown, _ | _, .unknown => .unknown
      | _, _ => .no)

def DirectedManagement.acquisitionObserved (f : DirectedManagement) : Guard :=
  let c := f.subject.matter.context
  (withoutUnverifiedTime f.acquired).forSubject c c.person f.subject.asset directiveId
    "Die betreute Person hat die genau bezeichnete Vermögensposition erworben" c.asOf

def DirectedManagement.deathTimelineCompatible (f : DirectedManagement) : Guard :=
  let c := f.subject.matter.context
  match f.acquisitionKind with
  | .succession | .gratuitousAtDeath =>
    if f.acquisitionObserved.established && f.legalLinkWithAcquisition == .yes then
      match f.authorStatus with
      | .alive .yes => fact directiveId "Bereits erfolgter Erwerb auf genau diesen Todesfall widerspricht dem belegten Fortleben des Urhebers" .disputed
      | .alive .disputed | .disputed => fact directiveId "Der Lebensstatus zum belegten Erwerb auf diesen Todesfall ist streitig" .disputed
      | .deceased e =>
        if (bindsEvent e c f.author f.author directiveId).established then
          match verifiedTime e, verifiedTime f.acquired with
          | some death, some acquired =>
            if death ≤ acquired then .top
            else fact directiveId "Belegter Erwerb auf diesen Todesfall liegt vor dem dazu angegebenen Tod" .disputed
          | _, _ => .top
        else .top
      | _ => .top
    else .top
  | _ => .top

def DirectedManagement.instructionApplies (f : DirectedManagement) : Guard :=
  let m := f.subject.matter
  .all [f.subject.covered directiveId,
    .check "Erblasser bzw. Drittzuwendender ist als vom Betreuten verschiedene Person bezeichnet"
      (!f.author.isEmpty && f.author != m.context.person),
    .check "Die inhaltliche Verwaltungsanordnung ist eigenständig bezeichnet" !f.instruction.isEmpty,
    f.qualifyingInstrument,
    (withoutUnverifiedTime f.declaration).forSubject m.context f.author f.instruction directiveId
      "Die bezeichnete Verwaltungsanordnung stammt von diesem Erblasser oder Zuwendenden" m.context.asOf,
    f.acquisitionObserved,
    before directiveId "Verwaltungsanordnung wurde spätestens im Zusammenhang mit dem Erwerb getroffen"
      (verifiedTime f.declaration) (verifiedTime f.acquired) false,
    fact directiveId "Rechtlich einschlägiger Erwerb verknüpft die konkrete Anordnung, Erwerbsgrund und Drittperson"
      f.legalLinkWithAcquisition, f.deathTimelineCompatible,
    fact directiveId "Die wirksame Anordnung betrifft die Verwaltung und richtet sich dafür an den Betreuer"
      f.validInstructionAddressesCaretaker]

def DirectedManagement.livingDonor (f : DirectedManagement) : Guard :=
  let c := f.subject.matter.context
  .all [f.instructionApplies,
    match f.acquisitionKind with
    | .gratuitousDuringLife =>
      match f.authorStatus with
      | .alive e => fact donorConsentId "Der Zuwendende lebt am geprüften Abweichungsstichtag" e
      | .deceased death =>
        let died := (withoutUnverifiedTime death).forSubject c f.author f.author donorConsentId "Tod dieses Zuwendenden ist festgestellt" c.asOf
        if died.established then .deny died else gap donorConsentId "Der Lebensstatus dieses Zuwendenden ist festgestellt"
      | .unknown => gap donorConsentId "Der Zuwendende lebt am geprüften Abweichungsstichtag"
      | .disputed => fact donorConsentId "Der Lebensstatus des Zuwendenden ist streitig" .disputed
    | .gratuitousAtDeath => fact donorConsentId "Der Zuwendende lebt am Prüfzeitpunkt nach dem zugeordneten Erwerb auf seinen Tod" .no
    | .succession | .other => fact donorConsentId "Die hierfür geprüfte Anordnung stammt von einem Zuwendenden" .no
    | .unknown => gap donorConsentId "Die Anordnung stammt von einem Zuwendenden"
    | .disputed => fact donorConsentId "Die Herkunft der Anordnung ist streitig" .disputed]

def DirectedManagement.exactResponse (f : DirectedManagement) (response : CaseEvent) (instruction : String) : Guard :=
  let m := f.subject.matter
  let linked : Guard := .all [same donorConsentId "Antwort bezieht sich auf genau die maßgebliche Verwaltungsanordnung" f.instruction instruction,
    bindsEvent response m.context f.author m.question donorConsentId,
    response.forRecipient m.office.order.holder donorConsentId]
  if Guard.established linked then .all [
      (withoutUnverifiedTime response).forSubject m.context f.author m.question donorConsentId
        "Der bezeichnete Zuwendende hat sich zur konkreten Abweichung rechtswirksam erklärt" m.context.asOf,
      before donorConsentId "Antwort liegt bei oder nach der zugeordneten Verwaltungsanordnung"
        (verifiedTime f.declaration) (verifiedTime response) false]
  else gap donorConsentId "Zu genau dieser Verwaltungsanordnung und Abweichung ist eine Antwort der maßgeblichen Person belegt"

def DirectedManagement.consentingDonor (f : DirectedManagement) : Guard := .all [f.livingDonor,
  match f.donorResponse with
  | .consented e instruction valid =>
    let bound := f.exactResponse e instruction
    if bound.established then
      .all [bound, fact donorConsentId "Zustimmung ist für diesen Zuwendenden, diese Abweichung und diesen Zeitpunkt rechtlich genügend" valid]
    else .any [bound, gap donorConsentId "Der Zustimmungsstand für diesen Vorgang bleibt ohne zugeordneten Antwortbeleg offen"]
  | .refused e instruction =>
    if (f.exactResponse e instruction).established then fact donorConsentId "Zuwendender stimmt der konkreten Abweichung zu" .no
    else gap donorConsentId "Der Zuwendende hat die hier bezeichnete Abweichung nachweislich abgelehnt"
  | .absent .yes => fact donorConsentId "Zuwendender hat der Abweichung nach vollständiger Prüfung zugestimmt" .no
  | .disputed | .absent .disputed => fact donorConsentId "Zustimmung des Zuwendenden ist streitig" .disputed
  | _ => gap donorConsentId "Zustimmung zur bezeichneten Abweichung ist geklärt"]

def DirectedManagement.hasBindingRefusal (f : DirectedManagement) : Guard :=
  match f.donorResponse with
  | .refused e instruction => f.exactResponse e instruction
  | .consented e instruction .yes =>
    if (f.exactResponse e instruction).established then fact donorConsentId "Eine weiterhin bindende Ablehnung der konkreten Abweichung liegt vor" .no
    else gap donorConsentId "Eine bindende Ablehnung der konkreten Abweichung ist geprüft"
  | .absent .yes => fact donorConsentId "Eine bindende Ablehnung der konkreten Abweichung liegt vor" .no
  | .disputed | .absent .disputed => fact donorConsentId "Eine bindende Ablehnung der konkreten Abweichung ist streitig" .disputed
  | _ => gap donorConsentId "Eine bindende Ablehnung der konkreten Abweichung ist geprüft"

def DirectedManagement.danger (f : DirectedManagement) (source : String) : Guard :=
  fact source "Befolgung genau dieser Anordnung würde das Vermögen der betreuten Person erheblich gefährden"
    f.continuingInstructionEndangersAssets

def DirectedManagement.courtMayLift (f : DirectedManagement) : Guard := .all [f.instructionApplies,
  .deny f.livingDonor, f.danger liftId]

def DirectedManagement.courtMaySubstitute (f : DirectedManagement) : Guard := .all [f.livingDonor,
  .deny f.hasBindingRefusal, f.danger substituteId,
  .any [fact substituteId "Zuwendender ist zur Erklärung dauerhaft außerstande" f.donorPermanentlyCannotDeclare,
    fact substituteId "Der Aufenthalt des Zuwendenden ist dauerhaft unbekannt" f.donorWhereaboutsPermanentlyUnknown]]

def DirectedManagement.measureAfterInstruction (f : DirectedManagement) (record : MeasureRecord)
    (subject source : String) (kind : MeasureKind) : Guard :=
  let c := f.subject.matter.context
  match record with
  | .established m => .any [
    .all [m.by c f.court subject source kind,
      before source "Gerichtliche Entscheidung betrifft eine spätestens bei ihrem Erlass getroffene Anordnung"
        (verifiedTime f.declaration) (verifiedTime m.issued) false],
    gap source "Weitere einschlägige gerichtliche Entscheidungen sind ohne vollständigen Befund offen"]
  | other => other.by c f.court subject source kind

def DirectedManagement.courtLifted (f : DirectedManagement) : Guard := .all [f.instructionApplies,
  f.measureAfterInstruction f.lifted f.instruction liftId .liftDirective]

def DirectedManagement.courtSubstituted (f : DirectedManagement) : Guard := .all [f.instructionApplies,
  let review := f.measureAfterInstruction f.surrogateConsent f.subject.matter.question substituteId .substituteConsent
  match f.surrogateConsent with
  | .established _ =>
    if (same substituteId "Die für die Abweichung ersetzte Zustimmung betrifft genau die geprüfte Anordnung"
        f.instruction f.surrogateForInstruction).established then review
    else gap substituteId "Gerichtliche Ersetzung betreffend genau diese Abweichung und Anordnung ist geklärt"
  | _ => review]

def DirectedManagement.mustFollow (f : DirectedManagement) : Guard := .all [f.instructionApplies,
  .deny (.any [f.consentingDonor, f.courtLifted, f.courtSubstituted])]

def DirectedManagement.findings (f : DirectedManagement) : List (Branch String) :=
  let q := f.subject.matter.question
  let consentTime := match f.donorResponse with | .consented e _ _ => e.event.time | _ => none
  [branch f.instruction "instruction-within-scope" [directiveId] "Die konkret bezeichnete Verwaltungsanordnung erfasst die erworbene Vermögensposition." f.instructionApplies,
   branch f.instruction "apply-instruction" [directiveId] "Die zugeordnete Anordnung hat der Betreuer weiter zu beachten." f.mustFollow,
   branch f.instruction "court-may-lift-directive" [liftId] "Das Gericht kann die Anordnung bei erheblicher Gefährdung des Vermögens aufheben." f.courtMayLift,
   branch f.instruction "court-lifted-directive" [liftId] "Die Aufhebung genau dieser Anordnung ist wirksam festgestellt."
     f.courtLifted f.lifted.effectTime,
   branch q "living-donor-consent-suffices" [donorConsentId] "Die wirksame Zustimmung des lebenden Zuwendenden gestattet die bezeichnete Abweichung von seiner Anordnung."
     f.consentingDonor consentTime,
   branch q "court-may-substitute-donor-consent" [substituteId] "Das Gericht kann die Zustimmung für die bezeichnete Abweichung im gesetzlich begrenzten Ausnahmefall ersetzen." f.courtMaySubstitute,
   branch q "court-substituted-donor-consent" [substituteId] "Die gerichtliche Ersetzung der Zustimmung ist für diese Abweichung wirksam festgestellt."
     f.courtSubstituted f.surrogateConsent.effectTime]

inductive AssetStandard where
  | disposalFunds | cashlessPayments | investmentFunds | depositProtection | securitiesCustody
  deriving BEq, Repr

def AssetStandard.citation : AssetStandard → String
  | .disposalFunds => "§ 1839 BGB"
  | .cashlessPayments => "§ 1840 BGB"
  | .investmentFunds => "§ 1841 BGB"
  | .depositProtection => "§ 1842 BGB"
  | .securitiesCustody => "§ 1843 BGB"

structure StandardAssessment where
  standard : AssetStandard
  affectedAct : String
  standardRelevant : Evidence := .unknown
  conformsToStandard : Evidence := .unknown
  sufficientConcreteIndiciaForContraryWill : Evidence := .unknown
  deriving Repr

structure RiskAssessment where
  standard : AssetStandard
  courtReview : CaseEvent := {}
  consideredPreciselyNonApplication : Evidence := .unknown
  conditions : Wishes.Exceptions := {}
  deriving Repr

structure StandardOrder where
  standards : List AssetStandard
  order : CourtMeasure
  expressesApplicationToThisAct : Evidence := .unknown
  deriving Repr

structure FinancialDecision where
  subject : AssetMatter
  observedAt : Tick
  court : String
  standard : StandardAssessment
  will : Wishes.Review
  actualDeparture : CaseEvent := {}
  reported : CaseEvent := {}
  reportedDeparture : String := ""
  presentedWishes : Evidence := .unknown
  withoutCulpableDelay : Evidence := .unknown
  expectedRisk : Option RiskAssessment := none
  standardOrder : Option StandardOrder := none
  deriving Repr

def FinancialDecision.wishesGovern (f : FinancialDecision) : Guard := .all [f.subject.covered wishesId,
  .check "Die Vermögensentscheidung liegt spätestens am Beobachtungsstichtag" (f.subject.matter.context.asOf ≤ f.observedAt)]

def FinancialDecision.standardForAct (f : FinancialDecision) (source : String) : Guard :=
  .all [f.wishesGovern,
    same source "Die konkrete Handlung ist der Prüfung anhand des bezeichneten Grundsatzes zugeordnet"
      f.subject.matter.question f.standard.affectedAct,
    fact source ("Der Grundsatz ist auf diese Entscheidungsfrage bezogen · " ++ f.standard.standard.citation)
      f.standard.standardRelevant]

def FinancialDecision.followsStandard (f : FinancialDecision) (source : String) : Guard :=
  fact source ("Die konkrete Wahrnehmung entspricht dem bezeichneten Grundsatz · " ++ f.standard.standard.citation)
    f.standard.conformsToStandard

def FinancialDecision.contraryIndicia (f : FinancialDecision) : Guard :=
  let declared := fact presumptionId "Hinreichende konkrete Anhaltspunkte für einen hiervon abweichenden mutmaßlichen Willen sind festgestellt"
    f.standard.sufficientConcreteIndiciaForContraryWill
  let individuallyEstablished : Guard := .all [f.subject.matchesReview f.will presumptionId, f.will.establishedPresumedWill,
    match f.will.presumed with
    | some p => p.position.is .opposesQuestion presumptionId "Der festgestellte mutmaßliche Wille lehnt genau die geprüfte Wahrnehmung ab"
    | none => gap presumptionId "Ein mutmaßlicher Wille gegen die konkrete Wahrnehmung ist festgestellt"]
  match f.standard.sufficientConcreteIndiciaForContraryWill with
  | .no =>
    if individuallyEstablished.established then
      fact presumptionId "Verneinte abweichende Anhaltspunkte widersprechen dem belegten entgegenstehenden individuellen Willen" .disputed
    else declared
  | .disputed => declared
  | _ => .any [declared, individuallyEstablished]

def FinancialDecision.presumedCompatible (f : FinancialDecision) : Guard := .all [
  f.standardForAct presumptionId, f.subject.matchesReview f.will presumptionId, f.will.presumedWillInquiryOwed,
  f.followsStandard presumptionId, .deny f.contraryIndicia]

def FinancialDecision.departureUnderWishes (f : FinancialDecision) : Guard := .all [f.standardForAct departureNoticeId,
  .deny (f.followsStandard departureNoticeId), f.subject.supportedByWill f.will departureNoticeId]

def FinancialDecision.noticeOwed (f : FinancialDecision) : Guard :=
  let m := f.subject.matter
  .all [f.departureUnderWishes,
    (withoutUnverifiedTime f.actualDeparture).forSubject m.context m.office.order.holder m.question departureNoticeId
      "Die nach § 1821 gebotene Abweichung wurde bei Wahrnehmung dieser Vermögensangelegenheit tatsächlich umgesetzt" f.observedAt,
    atDate departureNoticeId "Die Abweichung liegt am Zeitpunkt der zugeordneten Amts- und Willensprüfung"
      (verifiedTime f.actualDeparture) m.context.asOf]

def FinancialDecision.noticeFulfilled (f : FinancialDecision) : Guard :=
  let m := f.subject.matter
  .all [f.noticeOwed, (withoutUnverifiedTime f.reported).forSubject m.context m.office.order.holder m.question departureNoticeId
      "Die konkret bezeichnete Abweichung wurde dem Betreuungsgericht angezeigt" f.observedAt,
    f.reported.forRecipient f.court departureNoticeId,
    same departureNoticeId "Anzeige ist genau dieser tatsächlich umgesetzten Abweichung zugeordnet"
      f.actualDeparture.eventId f.reportedDeparture,
    before departureNoticeId "Anzeige liegt bei oder nach der geprüften Vermögenshandlung"
      (verifiedTime f.actualDeparture) (verifiedTime f.reported) false,
    fact departureNoticeId "Anzeige ist nach rechtlichem Befund im konkreten Fall unverzüglich erfolgt" f.withoutCulpableDelay,
    fact departureNoticeId "Anzeige legt die Wünsche der betreuten Person für die betreffende Vermögenshandlung dar" f.presentedWishes]

def FinancialDecision.courtMayOrder (f : FinancialDecision) : Guard :=
  let m := f.subject.matter
  .all [f.standardForAct standardsOrderId,
    match f.expectedRisk with
    | none => gap standardsOrderId "Gefahr bei Nichtanwendung des bestimmten gesetzlichen Grundsatzes ist festgestellt"
    | some r =>
      let conditions := r.conditions
      .all [.check "Gefahrprüfung bezieht sich auf die Nichtanwendung desselben gesetzlichen Grundsatzes"
          (r.standard == f.standard.standard),
        (withoutUnverifiedTime r.courtReview).forSubject m.context f.court m.question standardsOrderId
          "Gerichtliche Gefahrenprüfung betrifft diese konkrete Entscheidung" m.context.asOf,
        fact standardsOrderId "Prognose beurteilt gerade das Ausbleiben der im Fall zu prüfenden normgemäßen Wahrnehmung"
          r.consideredPreciselyNonApplication,
        .any [fact standardsOrderId "Ohne Anwendung droht eine erhebliche Gefahr für die Person" conditions.substantialRiskToPerson,
          fact standardsOrderId "Ohne Anwendung droht eine erhebliche Gefahr für das Vermögen" conditions.substantialRiskToAssets],
        .any [fact standardsOrderId "Die Person kann die konkrete Gefahr nicht erkennen" conditions.cannotRecognizeRisk,
          fact standardsOrderId "Die Person kann nicht nach ihrer Einsicht in diese Gefahr handeln" conditions.cannotActOnRecognition],
        fact standardsOrderId "Die festgestellte Einschränkung beruht auf einer Krankheit oder Behinderung"
          conditions.incapabilityCausedByIllnessOrDisability]]

def FinancialDecision.courtOrdered (f : FinancialDecision) : Guard := .all [f.standardForAct standardsOrderId,
  match f.standardOrder with
  | none => gap standardsOrderId "Ausdrückliche wirksame gerichtliche Anordnung zur bezeichneten Vorschrift ist festgestellt"
  | some order => .all [
    .check "Die ausdrücklich angeordneten Vorschriften umfassen den hier geprüften gesetzlichen Grundsatz"
      (order.standards.contains f.standard.standard),
    fact standardsOrderId "Beschluss ordnet die Anwendung dieser Vorschrift für die betreffende Angelegenheit ausdrücklich an"
      order.expressesApplicationToThisAct,
    order.order.by { f.subject.matter.context with asOf := f.observedAt } f.court f.subject.matter.question standardsOrderId .applyStandards]]

def FinancialDecision.findings (f : FinancialDecision) : List (Branch String) :=
  let q := f.subject.matter.question
  [branch q "financial-affairs-according-to-wishes" [wishesId] "§ 1821 bestimmt die Wahrnehmung der konkret zugewiesenen Vermögensangelegenheit." f.wishesGovern,
   branch q "presumption-of-compatibility-with-will" [presumptionId] "Die gesetzesgemäße Wahrnehmung wird bei diesem Prüfstand als dem mutmaßlichen Willen entsprechend vermutet." f.presumedCompatible,
   branch q "wishes-require-departure" [wishesId, departureNoticeId] "Die für diese Handlung maßgebliche Anwendung des § 1821 verlangt eine Abweichung vom bezeichneten Grundsatz." f.departureUnderWishes,
   branch q "notice-of-departure-required" [departureNoticeId] "Die tatsächlich umgesetzte Abweichung ist unverzüglich unter Darlegung der Wünsche anzuzeigen."
      f.noticeOwed f.actualDeparture.event.time,
   branch q "departure-notified-without-culpable-delay" [departureNoticeId] "Die zugeordnete Anzeige, Darlegung der Wünsche und Unverzüglichkeit sind belegt."
      f.noticeFulfilled f.reported.event.time,
   branch q "court-may-expressly-order-application" [standardsOrderId] "Das Gericht kann die Anwendung des bezeichneten Grundsatzes wegen der festgestellten Gefahr ausdrücklich anordnen."
      f.courtMayOrder,
   branch q "court-ordered-application" [standardsOrderId] "Eine wirksame ausdrückliche gerichtliche Anordnung umfasst die Anwendung dieser Vorschrift für die konkrete Angelegenheit."
      f.courtOrdered (f.standardOrder.bind (·.order.effect.event.time))]

namespace Examples

private def ctx : CaseRef := ⟨"Betreuung T88", "Chris", 70⟩
private def court := "Betreuungsgericht T"
private def carer := "Anouk"
private def area : Area := .ordinary "Vermögenssorge Bereich T88"
private def event (id actor recipient subject : String) (t : Tick) : CaseEvent :=
  ⟨ctx.docket, ctx.person, id, actor, recipient, subject, Event.known t, .yes⟩
private def missingEvent : CaseEvent := { event := { occurred := .no } }

private def matter (question : String) (audience : String := "") : Matter :=
  let o : AdultCareAppointment.CourtOrder := {
    context := ctx, court := court, holder := carer, reference := "BESTELLUNG T1",
    issued := event "ERLASS T1" court "Akte" "BESTELLUNG T1" 20, appointsThisHolderInThisCase := .yes,
    notice := .ordinary (event "BEKANNTGABE T1" court carer "BESTELLUNG T1" 25) }
  let office : AdultCareAppointment.Scope.Facts := {
    order := o, assignments := [⟨area, .yes, .no⟩], completeAssignmentList := .yes,
    effectBasis := .ordinary ⟨{ ctx with asOf := 20 }, court, o.reference, o.issued.eventId, some 62, .yes⟩,
    stillOperativeInThisCase := .yes }
  ⟨office, area, question, audience, .yes⟩

private def measure (kind : MeasureKind) (subject : String) (issued effective : Tick) : CourtMeasure :=
  ⟨kind, event "BESCHLUSS G8" court "Akte" subject issued, event "WIRKSAM G8" court carer subject effective, "BESCHLUSS G8", .yes⟩

private def soleAssets : Separation := ⟨⟨matter "Wertpapierverwaltung T3", "Depot T3", .yes, .yes⟩, court,
  .notJoint, .no, .unknown, .yes⟩
private def jointBefore : Separation := { soleAssets with
  jointOrigin := .alreadyHeldAtAppointment .yes, remainsSharedByTheSameTwoPeople := .yes, contraryDirection := .absent .yes }
private def jointLater : Separation := { jointBefore with
  jointOrigin := .acquiredDuringCare (event "GEMEINSAMER ERWERB T3" ctx.person carer soleAssets.subject.asset 61) }
private def courtOverrides : Separation := { jointLater with
  contraryDirection := .established (measure .separateSharedProperty jointLater.subject.asset 63 65) }

private def safe : Wishes.Exceptions := ⟨.no, .no, .no, .no, .no, .no⟩
private def wish (m : Matter) : Wishes.Review :=
  ⟨m, .declared ⟨.supportsQuestion, event "WUNSCH W4" ctx.person carer m.question 45, .yes, .no⟩, safe, none, .no⟩

private def ownProperty : AssetMatter := ⟨matter "Eigennutzung U1" carer, "Vermögensposition U1", .yes, .yes⟩
private def agreed : UseAgreement := ⟨"VEREINBARUNG U1", ownProperty.asset,
  event "VEREINBARUNG U1" ctx.person carer ownProperty.matter.question 21, .yes⟩
private def paidUse : OwnUse := {
  subject := ownProperty, observedAt := 100, court := court,
  useForCaretaker := .yes, volunteerAtUse := .no, agreement := .established agreed,
  currentSharedHousehold := .no, formerSharedHousehold := .no, householdAsset := .other }
private def agreedUse : OwnUse := { paidUse with
  volunteerAtUse := .yes, usedUnderAgreement := .yes, useAgreementReference := agreed.reference,
  actualUse := event "VERWENDUNG U1" carer "Akte" ownProperty.matter.question 70,
  notified := event "ANZEIGE U1" carer court ownProperty.matter.question 75,
  notificationForUseEvent := "VERWENDUNG U1", notifiedAgreement := agreed.reference, disclosedTerms := .yes }
private def ownUsePlanned : OwnUse := { agreedUse with actualUse := missingEvent }
private def ownUseNoExplanation : OwnUse := { agreedUse with disclosedTerms := .no }
private def ownUseUnknownConsent : OwnUse := { paidUse with volunteerAtUse := .yes, agreement := .unknown }
private def householdUse : OwnUse := { paidUse with
  householdAsset := .furnitureOrOtherHouseholdItem, formerSharedHousehold := .yes,
  agreement := .absent .yes, wish := some (wish ownProperty.matter) }
private def disposalUse : OwnUse := { householdUse with householdAsset := .disposalMoney .yes }
private def householdWithOtherWish : OwnUse := { householdUse with wish := some (wish (matter "Anderweitige Verwendung" carer)) }

private def directedProperty : AssetMatter := ⟨matter "Abweichung X2", "Vermögensposition X2", .yes, .yes⟩
private def gift : DirectedManagement := {
  subject := directedProperty, court := court, author := "Marlene", instruction := "ANORDNUNG X2",
  acquisitionKind := .gratuitousDuringLife, acquired := event "ERWERB X2" ctx.person "Akte" directedProperty.asset 49,
  legalLinkWithAcquisition := .yes, instructionKind := .attachedToGift,
  declaration := event "WEISUNG X2" "Marlene" "Akte" "ANORDNUNG X2" 49,
  validInstructionAddressesCaretaker := .yes, authorStatus := .alive .yes, continuingInstructionEndangersAssets := .yes,
  donorResponse := .absent .yes, donorPermanentlyCannotDeclare := .no, donorWhereaboutsPermanentlyUnknown := .no,
  lifted := .absent .yes, surrogateConsent := .absent .yes }
private def response : CaseEvent := event "ANTWORT X2" gift.author carer directedProperty.matter.question 58
private def consenting : DirectedManagement := { gift with
  continuingInstructionEndangersAssets := .no, donorResponse := .consented response gift.instruction .yes }
private def refusing : DirectedManagement := { gift with donorResponse := .refused response gift.instruction }
private def unavailable : DirectedManagement := { gift with donorWhereaboutsPermanentlyUnknown := .yes }
private def permanentlyUnable : DirectedManagement := { gift with donorPermanentlyCannotDeclare := .yes }
private def substituted : DirectedManagement := { unavailable with
  surrogateConsent := .established (measure .substituteConsent directedProperty.matter.question 61 66), surrogateForInstruction := gift.instruction }
private def estate : DirectedManagement := { gift with
  acquisitionKind := .succession, instructionKind := .testamentary, authorStatus := .unknown,
  declaration := event "VERFÜGUNG VON TODES WEGEN X2" gift.author "Akte" gift.instruction 10 }
private def giftOnDeath : DirectedManagement := { gift with
  acquisitionKind := .gratuitousAtDeath,
  declaration := event "ZUWEISUNG AUF DEN TOD X2" gift.author "Akte" gift.instruction 10,
  authorStatus := .deceased (event "TOD X2" gift.author "Akte" gift.author 49) }
private def estateLifted : DirectedManagement := { estate with
  lifted := .established (measure .liftDirective gift.instruction 61 65) }
private def futureDirective : DirectedManagement := { estate with
  declaration := event "VERFÜGUNG VON TODES WEGEN X2" gift.author "Akte" gift.instruction 44,
  lifted := .established (measure .liftDirective gift.instruction 40 42) }

private def finance : AssetMatter := ⟨matter "Vermögensentscheidung L2", "Finanzmittel L2", .yes, .yes⟩
private def presumptive : FinancialDecision := {
  subject := finance, observedAt := 100, court := court,
  standard := ⟨.investmentFunds, finance.matter.question, .yes, .yes, .no⟩,
  will := ⟨finance.matter, .cannotAscertain .yes, safe, none, .no⟩ }
private def contraryIndicia : FinancialDecision := { presumptive with
  standard := { presumptive.standard with sufficientConcreteIndiciaForContraryWill := .yes } }
private def unclearIndicia : FinancialDecision := { presumptive with
  standard := { presumptive.standard with sufficientConcreteIndiciaForContraryWill := .unknown } }
private def individualContraryWill : Wishes.Presumed := ⟨.opposesQuestion,
  event "INDIVIDUELLER WILLE L2" carer "Akte" finance.matter.question 68,
  [⟨.personalValues, "DOKUMENT L2", finance.matter.question, .yes⟩], .yes, .yes, .yes, .yes⟩
private def conflictingIndicia : FinancialDecision := { presumptive with
  will := { presumptive.will with presumed := some individualContraryWill } }
private def departure : FinancialDecision := { presumptive with
  will := wish finance.matter, standard := { presumptive.standard with conformsToStandard := .no },
  actualDeparture := event "ABWEICHUNG L2" carer "Akte" finance.matter.question 70,
  reported := event "ANZEIGE L2" carer court finance.matter.question 79,
  reportedDeparture := "ABWEICHUNG L2", presentedWishes := .yes, withoutCulpableDelay := .yes }
private def otherwiseAtRisk : RiskAssessment := ⟨.investmentFunds,
  event "GEFAHRENPROGNOSE L2" court "Akte" finance.matter.question 66, .yes, ⟨.no, .yes, .no, .yes, .yes, .no⟩⟩
private def ordered : FinancialDecision := { presumptive with
  expectedRisk := some otherwiseAtRisk,
  standardOrder := some ⟨[.disposalFunds, .investmentFunds], measure .applyStandards finance.matter.question 67 72, .yes⟩ }
private def noDangerQualification : FinancialDecision := { ordered with
  expectedRisk := some { otherwiseAtRisk with conditions := { otherwiseAtRisk.conditions with incapabilityCausedByIllnessOrDisability := .no } },
  standardOrder := none }
private def wrongStandard : FinancialDecision := { ordered with
  expectedRisk := some { otherwiseAtRisk with standard := .depositProtection },
  standardOrder := some ⟨[.depositProtection], measure .applyStandards finance.matter.question 67 72, .yes⟩ }

private def unverifiedAt (e : CaseEvent) (t : Tick) : CaseEvent :=
  { e with event := ⟨.unknown, some t⟩ }
private def awaitingJointAcquisition : Separation := { jointLater with
  jointOrigin := .acquiredDuringCare (unverifiedAt
    (event "GEPLANTER GEMEINSAMER ERWERB" ctx.person carer soleAssets.subject.asset 84) 84) }
private def ownUseNotYetVerified : OwnUse := { agreedUse with actualUse := unverifiedAt agreedUse.actualUse 84 }
private def departureNotYetVerified : FinancialDecision := { departure with actualDeparture := unverifiedAt departure.actualDeparture 84 }
private def riskNotYetVerified : FinancialDecision := { ordered with
  expectedRisk := some { otherwiseAtRisk with courtReview := unverifiedAt otherwiseAtRisk.courtReview 84 } }
private def unrelatedApproval : DirectedManagement := { gift with
  donorResponse := .consented { response with subject := "Andere Abweichung" } gift.instruction .yes }
private def unrelatedInvalidApproval : DirectedManagement := { consenting with
  donorResponse := .consented response "Andere Anordnung" .no }
private def unrelatedReplacement : DirectedManagement := { substituted with surrogateForInstruction := "Fremde Weisung" }
private def unrelatedUseAgreement : OwnUse := { agreedUse with
  agreement := .established { agreed with affectedAsset := "Fremde Position", validAtUseForThisAgreement := .no } }
private def estateAuthorStillLiving : DirectedManagement := { estate with authorStatus := .alive .yes }
private def livingDeathDonor : DirectedManagement := { giftOnDeath with
  authorStatus := .alive .yes, donorResponse := .consented response gift.instruction .yes }

private def yes (g : Guard) : Prop := g.established = true
private def no (g : Guard) : Prop := g.established false = true
private def openBy (g : Guard) : Prop := g.established = false ∧ g.established false = false
private instance (g : Guard) : Decidable (yes g) := inferInstanceAs (Decidable (g.established = true))
private instance (g : Guard) : Decidable (no g) := inferInstanceAs (Decidable (g.established false = true))
private instance (g : Guard) : Decidable (openBy g) := inferInstanceAs (Decidable (g.established = false ∧ g.established false = false))

theorem shared_assets_and_court_override_apply_to_separation_only :
  yes soleAssets.dutyApplies ∧ yes soleAssets.compliance ∧ no soleAssets.exceptionApplies ∧
  yes jointBefore.exceptionApplies ∧ no jointBefore.dutyApplies ∧
  yes jointLater.exceptionApplies ∧ yes courtOverrides.dutyApplies ∧ no courtOverrides.exceptionApplies ∧
  openBy ({ jointLater with contraryDirection := .unknown } : Separation).dutyApplies ∧
  openBy ({ jointLater with contraryDirection := .established (measure .separateSharedProperty "Anderes Depot" 63 65) } : Separation).exceptionApplies ∧
  yes ({ paidUse with subject := { paidUse.subject with asset := jointLater.subject.asset } } : OwnUse).prohibited := by decide

theorem own_use_agreement_and_notice_depend_on_actual_scope_and_act :
  yes paidUse.prohibited ∧ no paidUse.volunteerException ∧ yes agreedUse.volunteerException ∧
  no agreedUse.prohibited ∧ yes agreedUse.noticeOwed ∧ yes agreedUse.noticeFulfilled ∧
  yes ownUsePlanned.volunteerException ∧ no ownUsePlanned.noticeOwed ∧ no ownUseNoExplanation.noticeFulfilled ∧
  openBy ownUseUnknownConsent.prohibited ∧ no ({ agreedUse with useAgreementReference := "Andere Vereinbarung" } : OwnUse).noticeOwed ∧
  no ({ agreedUse with notificationForUseEvent := "Andere Verwendung" } : OwnUse).noticeFulfilled := by decide

theorem household_use_has_a_limited_subject_and_will_exception :
  yes householdUse.householdException ∧ no householdUse.prohibited ∧ no householdUse.noticeOwed ∧
  yes disposalUse.householdException ∧ openBy householdWithOtherWish.householdException ∧
  no ({ disposalUse with householdAsset := .disposalMoney .no } : OwnUse).householdException ∧
  openBy ({ disposalUse with householdAsset := .disposalMoney .unknown } : OwnUse).prohibited := by decide

theorem testaments_and_both_gift_routes_require_the_related_instruction :
  yes gift.instructionApplies ∧ yes gift.mustFollow ∧ yes estate.instructionApplies ∧
  yes giftOnDeath.instructionApplies ∧ yes estate.courtMayLift ∧ yes giftOnDeath.courtMayLift ∧
  no ({ gift with instructionKind := .testamentary } : DirectedManagement).instructionApplies ∧
  openBy ({ gift with legalLinkWithAcquisition := .unknown } : DirectedManagement).instructionApplies ∧
  yes estateLifted.courtLifted ∧ no estateLifted.mustFollow ∧ openBy futureDirective.courtLifted := by decide

theorem living_donor_and_substitution_have_separate_triggers_and_effects :
  yes consenting.consentingDonor ∧ no consenting.courtMayLift ∧ no consenting.mustFollow ∧
  no refusing.consentingDonor ∧ yes refusing.mustFollow ∧ no refusing.courtMayLift ∧
  yes unavailable.courtMaySubstitute ∧ yes unavailable.mustFollow ∧ yes permanentlyUnable.courtMaySubstitute ∧
  no ({ unavailable with continuingInstructionEndangersAssets := .no } : DirectedManagement).courtMaySubstitute ∧
  no ({ unavailable with donorResponse := refusing.donorResponse } : DirectedManagement).courtMaySubstitute ∧
  yes substituted.courtSubstituted ∧ no substituted.mustFollow ∧
  openBy unrelatedReplacement.courtSubstituted ∧ openBy unrelatedReplacement.mustFollow := by decide

theorem deemed_compatibility_and_notice_depend_on_separate_evidence :
  yes presumptive.wishesGovern ∧ yes presumptive.presumedCompatible ∧ no contraryIndicia.presumedCompatible ∧
  openBy unclearIndicia.presumedCompatible ∧ yes conflictingIndicia.will.establishedPresumedWill ∧
  openBy conflictingIndicia.presumedCompatible ∧
  no ({ conflictingIndicia with standard := unclearIndicia.standard } : FinancialDecision).presumedCompatible ∧
  no departure.presumedCompatible ∧
  yes departure.departureUnderWishes ∧ yes departure.noticeOwed ∧ yes departure.noticeFulfilled ∧
  no ({ departure with actualDeparture := missingEvent } : FinancialDecision).noticeOwed ∧
  no ({ departure with withoutCulpableDelay := .no } : FinancialDecision).noticeFulfilled ∧
  no ({ departure with reportedDeparture := "Andere Abweichung" } : FinancialDecision).noticeFulfilled := by decide

theorem order_power_and_actual_application_require_the_specific_standard :
  yes ordered.courtMayOrder ∧ yes ordered.courtOrdered ∧ no noDangerQualification.courtMayOrder ∧
  openBy noDangerQualification.courtOrdered ∧ no wrongStandard.courtMayOrder ∧ no wrongStandard.courtOrdered ∧
  openBy ({ ordered with expectedRisk := none } : FinancialDecision).courtMayOrder ∧
  yes ({ ordered with expectedRisk := none } : FinancialDecision).courtOrdered := by decide

theorem unverified_calendar_marks_do_not_determine_established_events :
  openBy awaitingJointAcquisition.propertyShared ∧ openBy awaitingJointAcquisition.dutyApplies ∧
  openBy ownUseNotYetVerified.noticeOwed ∧ openBy departureNotYetVerified.noticeOwed ∧
  openBy riskNotYetVerified.courtMayOrder ∧ yes riskNotYetVerified.courtOrdered := by decide

theorem unrelated_donor_responses_and_conflicting_death_facts_are_not_negative_evidence :
  yes unrelatedApproval.instructionApplies ∧ openBy unrelatedApproval.consentingDonor ∧ openBy unrelatedApproval.mustFollow ∧
  openBy ({ consenting with donorResponse := .consented response "Andere Anordnung" .yes } : DirectedManagement).mustFollow ∧
  openBy unrelatedInvalidApproval.mustFollow ∧ openBy unrelatedUseAgreement.prohibited ∧
  openBy estateAuthorStillLiving.instructionApplies ∧ openBy livingDeathDonor.instructionApplies ∧
  no livingDeathDonor.consentingDonor ∧ yes estate.instructionApplies ∧ yes giftOnDeath.instructionApplies := by decide

private def row (id description : String) (findings : List (Branch String)) (asOf : Tick := ctx.asOf) : PackageCase :=
  ⟨"VERMOEGENSSORGE-" ++ id, description, findings, some asOf, [], []⟩

def cases : List PackageCase := [
  row "SOLE-ASSET-KEPT-SEPARATE" "Das Depot gehört allein zum Vermögen der betreuten Person. Die getrennte Verwaltung ist festgestellt." soleAssets.findings,
  row "JOINT-ASSET-AT-APPOINTMENT" "Das konkret gemeinschaftliche Depot bestand bei wirksamer Bestellung. Das Gericht hat nach vollständiger Prüfung keine abweichende Anordnung getroffen." jointBefore.findings,
  row "JOINT-ASSET-ACQUIRED-LATER" "Das gemeinsame Depot kam bei t61 nach der wirksamen Bestellung t25 hinzu. Eine abweichende gerichtliche Anordnung fehlt nachweislich." jointLater.findings,
  row "COURT-OVERRIDES-JOINT-ASSET-EXCEPTION" "Die getrennte Verwaltung des gemeinsamen Depots wird mit Wirkung t65 gerichtlich angeordnet." courtOverrides.findings,
  row "COURT-OVERRIDE-OPEN" "Das Depot ist gemeinschaftlich. Ob eine abweichende gerichtliche Anordnung gilt, ist nicht geklärt."
    ({ jointLater with contraryDirection := .unknown } : Separation).findings,
  row "PROFESSIONAL-OWN-USE" "Der berufliche Betreuer will einen dem Betreuten gehörenden sonstigen Vermögensgegenstand für sich nutzen. Eine konkrete Vereinbarung ist belegt." paidUse.findings 100,
  row "VOLUNTEER-AGREED-USE-NOTIFIED" "Die schon vor Bestellung wirksam vereinbarte Eigennutzung durch den ehrenamtlichen Betreuer erfolgt bei t70. Die gerichtliche Anzeige bei t75 legt die Vereinbarung dar." agreedUse.findings 100,
  row "AGREEMENT-BUT-NO-ACTUAL-USE" "Eine wirksame ehrenamtliche Vereinbarung liegt vor. Ihr Gegenstand wurde nachweislich noch nicht zu eigenen Zwecken verwendet." ownUsePlanned.findings 100,
  row "NOTICE-WITHOUT-AGREEMENT-TERMS" "Eigennutzung unter der Vereinbarung und Eingang der Anzeige sind belegt. Die Vereinbarung wird darin nicht dargelegt." ownUseNoExplanation.findings 100,
  row "AGREEMENT-UNKNOWN" "Der Betreuer führt das Amt ehrenamtlich. Eine einschlägige Verwendungsvereinbarung ist noch ungeklärt." ownUseUnknownConsent.findings 100,
  row "FORMER-SHARED-HOUSEHOLD-ITEM" "Ein Gegenstand des früheren gemeinsamen Haushalts soll nach dem belegten einschlägigen Wunsch von der Betreuerin weiter genutzt werden." householdUse.findings 100,
  row "FORMER-SHARED-HOUSEHOLD-DISPOSAL-FUNDS" "Ein früherer gemeinsamer Haushalt und der einschlägige Wille sind belegt. Das konkret bezeichnete Geld wird für Ausgaben der betreuten Person benötigt." disposalUse.findings 100,
  row "HOUSEHOLD-WISH-ABOUT-OTHER-USE" "Der rechtlich beachtliche Wunsch betrifft eine andere Verwendung als die hier betrachtete." householdWithOtherWish.findings 100,
  row "LIFETIME-GIFT-DIRECTIVE-REMAINS" "Die Zuwendung unter Lebenden und die gleichzeitig für die Betreuerin getroffene Anordnung sind belegt. Nachweislich liegt keine Änderung oder Zustimmung vor." gift.findings,
  row "TESTAMENTARY-DIRECTIVE-LIFTED" "Die letztwillig getroffene Weisung gilt für den Erwerb von Todes wegen. Gefahr und wirksame Aufhebung derselben Anordnung sind festgestellt." estateLifted.findings,
  row "GIFT-ON-DEATH-WITH-DIRECTIVE" "Der Zuwendende traf die Verwaltungsanordnung bei einer unentgeltlichen Drittzuwendung auf seinen Todesfall. Die betreute Person erwarb das Vermögen bei t49." giftOnDeath.findings,
  row "DECLARATION-NOT-FOR-THIS-ACQUISITION" "Die zum lebzeitigen Geschenk angeführte Anordnung wurde ausschließlich in einer letztwilligen Verfügung getroffen."
    ({ gift with instructionKind := .testamentary } : DirectedManagement).findings,
  row "LIVING-DONOR-CONSENTS-WITHOUT-DANGER" "Der lebende Zuwendende hat der konkreten Abweichung wirksam zugestimmt. Erhebliche Vermögensgefährdung ist ausgeschlossen." consenting.findings,
  row "LIVING-DONOR-REFUSES" "Der lebende und erreichbare Zuwendende hat dieser Abweichung wirksam widersprochen. Erhebliche Vermögensgefährdung allein trägt die Aufhebung nicht." refusing.findings,
  row "PERMANENTLY-UNKNOWN-WHEREABOUTS" "Der Aufenthaltsort des lebenden Zuwendenden ist dauerhaft unbekannt. Die Befolgung gefährdet das Vermögen erheblich. Ein wirksamer Ersatz liegt noch nicht vor." unavailable.findings,
  row "PERMANENTLY-UNABLE-TO-DECLARE" "Beim lebenden Zuwendenden ist dauerhafte Unfähigkeit zur Abgabe der Erklärung festgestellt. Die Befolgung gefährdet das Vermögen erheblich." permanentlyUnable.findings,
  row "COURT-SUBSTITUTES-CONSENT" "Bei dauerhaft unbekanntem Aufenthalt und erheblicher Gefahr ersetzt das Gericht die Zustimmung für genau diese Abweichung von dieser Anordnung." substituted.findings,
  row "CONFORMITY-PRESUMPTION" "Ein einschlägiger aktueller Wunsch ist nach Ermittlung nicht feststellbar. Die Wahrnehmung entspricht § 1841 und hinreichende konkrete entgegenstehende Anhaltspunkte fehlen." presumptive.findings 100,
  row "CONTRARY-INDICIA-REFUTE-PRESUMPTION" "Für einen abweichenden mutmaßlichen Willen sind hinreichende konkrete Anhaltspunkte festgestellt." contraryIndicia.findings 100,
  row "INDICIA-INQUIRY-INCOMPLETE" "Ob es hinreichende konkrete Anhaltspunkte für einen abweichenden mutmaßlichen Willen gibt, ist unbekannt." unclearIndicia.findings 100,
  row "INDIVIDUAL-WILL-CONTRADICTS-STANDARD-ASSESSMENT" "Ein anhand persönlicher Wertvorstellungen festgestellter entgegenstehender mutmaßlicher Wille kollidiert mit der verneinten Sachverhaltsangabe zu entgegenstehenden Anhaltspunkten." conflictingIndicia.findings 100,
  row "REQUIRED-DEPARTURE-PROPERLY-REPORTED" "Der beachtliche Wunsch verlangt die nachweislich vorgenommene Abweichung von § 1841. Der Betreuer zeigt sie unverzüglich und unter Darlegung des Wunsches an." departure.findings 100,
  row "LATE-DEPARTURE-REPORT" "Die Abweichung wurde vorgenommen und begründet angezeigt. Rechtlich ist ein schuldhaftes Zögern festgestellt."
    ({ departure with withoutCulpableDelay := .no } : FinancialDecision).findings 100,
  row "COURT-ORDERS-CONCRETE-FINANCIAL-STANDARD" "Die Nichtanwendung von § 1841 birgt erhebliche, krankheitsbedingt nicht beherrschbare Gefahr. Das Gericht ordnet gerade § 1841 ausdrücklich an, der Beschluss wirkt ab t72." ordered.findings 100,
  row "DANGER-WITHOUT-IMPAIRMENT-CAUSATION" "Erhebliche Gefahr ist belegt. Die Unfähigkeit, nach Einsicht zu handeln, beruht nachweislich weder auf Krankheit noch auf Behinderung." noDangerQualification.findings 100,
  row "RISK-AND-ORDER-FOR-OTHER-STANDARD" "Prognose und ausdrückliche Anordnung betreffen § 1842. Die geprüfte Vermögenshandlung ist § 1841 zugeordnet." wrongStandard.findings 100,
  row "UNVERIFIED-ADDITIONAL-JOINT-ACQUISITION" "Gemeinschaftliches Eigentum ist in der Akte bezeichnet. Der Termin t84 betrifft einen noch ungeklärten Kapitalerwerb und ist keine festgestellte Erwerbszeit." awaitingJointAcquisition.findings,
  row "UNVERIFIED-TIME-FOR-OWN-USE" "Die Vereinbarung ist wirksam. Die Verwendung ist bei einer bloßen vorgemerkten Zeitmarke t84 noch ungeklärt." ownUseNotYetVerified.findings 100,
  row "UNVERIFIED-TIME-FOR-FINANCIAL-DEPARTURE" "Der beachtliche Wunsch erfordert die Abweichung. Ihre tatsächliche Umsetzung ist trotz eines bloßen Terminvermerks noch ungeklärt." departureNotYetVerified.findings 100,
  row "UNVERIFIED-RISK-REVIEW-DATE" "Das Zeitfeld zur Gefahrenprognose ist ausgefüllt. Der entsprechende Prüfungsvorgang ist noch ungeklärt. Der wirksame Beschluss hat einen eigenen Beleg." riskNotYetVerified.findings 100,
  row "DONOR-CONSENT-FOR-ANOTHER-DEPARTURE" "Der Zuwendende hat sich nur zu einer anderen Abweichung erklärt. Seine Haltung zur hier maßgeblichen Abweichung ist offen." unrelatedApproval.findings,
  row "INVALID-CONSENT-FOR-ANOTHER-DIRECTIVE" "Der erklärte Wirksamkeitsmangel bezieht sich auf eine Zustimmung zu einer anderen Anordnung." unrelatedInvalidApproval.findings,
  row "COURT-SUBSTITUTES-CONSENT-FOR-ANOTHER-DIRECTIVE" "Der Ersetzungsbeschluss betrifft eine andere Verwaltungsanordnung. Ein vollständiger Befund über mögliche Entscheidungen zur geprüften Anordnung fehlt." unrelatedReplacement.findings,
  row "INVALID-AGREEMENT-FOR-ANOTHER-ASSET" "Der aufgeführte Vereinbarungsmangel bezieht sich auf eine andere Vermögensposition. Die Vereinbarung für die hier betroffene Verwendung wurde noch nicht zuverlässig ermittelt." unrelatedUseAgreement.findings 100,
  row "LIVING-TESTATOR-AND-CLAIMED-ACQUISITION" "Der als erfolgt dargestellte Erwerb von Todes wegen betrifft einen Erblasser, der am späteren Stichtag nachweislich noch lebt." estateAuthorStillLiving.findings,
  row "LIVING-DONOR-AND-CLAIMED-ACQUISITION-ON-DEATH" "Erwerb auf den Tod des Zuwendenden ist eingetragen. Sein Fortleben ist am späteren Stichtag ebenfalls belegt." livingDeathDonor.findings]

end Examples

def package : Package := ⟨"adult-care-asset-management", "Vermögenstrennung, Zuwenderanordnungen und Wünsche bei der Vermögensverwaltung nach §§ 1836–1838 BGB", Examples.cases⟩

end GermanLegalLean.BGB.AdultCareAssetManagement
