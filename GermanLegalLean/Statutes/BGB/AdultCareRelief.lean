import GermanLegalLean.Statutes.BGB.AdultCareApprovalProcedure

namespace GermanLegalLean.BGB.AdultCareRelief

open AdultCareAppointment (CaseEvent CaseRef)
open AdultCareDutiesAndWishes
open AdultCareDepositBlocking (BlockingCase BlockingTarget Relief ReliefOrigin ReliefSubject verifiedAt verifiedEvent)
open AdultCareAssetNotices (AlternativeInvestment)
open AdultCareTransactionApprovals (DispositionReview DispositionScope fact gap report)
open AdultCareOtherTransactions (DealAspect OtherDealRef OtherDealReview)
open AdultCareApprovalProcedure (CaseFile before)
open AdultCareLiquidityAndCustody (Funds)
open Obligations (Datum)
open KinshipAndParentage (Event)

abbrev personalId := "bgb.1859.1.1.exempt-caretakers-are-released-from-enumerated-duties"
abbrev blockingId := "bgb.1859.1.1.1.relief-from-blocking-agreements"
abbrev dispositionId := "bgb.1859.1.1.2.relief-from-specified-disposition-restrictions"
abbrev accountingId := "bgb.1859.1.1.3.relief-from-accounting"
abbrev overviewId := "bgb.1859.1.2.annual-asset-overview"
abbrev intervalId := "bgb.1859.1.3.court-may-lengthen-interval-up-to-five-years"
abbrev classId := "bgb.1859.2.1.eligible-caretakers"
abbrev directLineId := "bgb.1859.2.1.1.direct-line-relatives"
abbrev siblingsId := "bgb.1859.2.1.2.siblings"
abbrev marriedId := "bgb.1859.2.1.3.spouses"
abbrev associationId := "bgb.1859.2.1.4.care-association-and-association-caretaker"
abbrev authorityId := "bgb.1859.2.1.5.care-authority-and-authority-caretaker"
abbrev personalOrderId := "bgb.1859.2.2.court-relief-for-others-with-preappointment-written-direction"
abbrev changedWishId := "bgb.1859.2.3.direction-visibly-no-longer-maintained"
abbrev personalWithdrawalId := "bgb.1859.3.1.revoke-relief-when-continuation-is-dangerous"
abbrev smallEstateId := "bgb.1860.1.1.requested-relief-for-assets-up-to-6000-euro"
abbrev grossEstateId := "bgb.1860.1.1.real-estate-and-liabilities-excluded-from-estate-value"
abbrev managementId := "bgb.1860.2.1.requested-relief-for-business-or-special-management"
abbrev activeDepotId := "bgb.1860.3.1.requested-relief-for-frequent-depot-trading-with-expertise"
abbrev dangerId := "bgb.1860.4.1.court-relief-only-if-no-statutory-danger"
abbrev judicialWithdrawalId := "bgb.1860.5.1.revoke-relief-when-its-conditions-cease"

inductive Restriction where
  | ordinaryInvestment | blockInvestment | blockCustody | alternativeInvestment
  | disposeOfRight | disposeOfSecurity | commitToDispose | disposeOfDepositedValuable
  | borrow | bearerIssue | endorsableLiability | assumeDebt | surety | accountToCourt
  deriving BEq, Repr

def Restriction.dispositionRestrictedBy1859 (r : Restriction) : Bool :=
  r == .disposeOfRight || r == .disposeOfSecurity || r == .commitToDispose

def Restriction.isBlocking (r : Restriction) : Bool := r == .blockInvestment || r == .blockCustody

def Restriction.allowed (r : Restriction) : ReliefOrigin → Bool
  | .statutory1859 => r.isBlocking || r.dispositionRestrictedBy1859 || r == .accountToCourt
  | .smallEstate1860 => r == .ordinaryInvestment || r.isBlocking || r == .alternativeInvestment || r.dispositionRestrictedBy1859
  | .managementNecessity1860 => r == .alternativeInvestment || r.dispositionRestrictedBy1859 ||
    r == .borrow || r == .bearerIssue || r == .endorsableLiability || r == .assumeDebt || r == .surety
  | .activeSecuritiesAccount1860 => r == .blockCustody || r == .alternativeInvestment || r.dispositionRestrictedBy1859

def Restriction.personalSource (r : Restriction) : String :=
  if r.isBlocking then blockingId else if r == .accountToCourt then accountingId else dispositionId

structure AppointmentKey where
  docket : String
  person : String
  court : String
  caretaker : String
  appointment : String
  deriving BEq, Repr

def AppointmentKey.of (m : Matter) : AppointmentKey := ⟨m.context.docket, m.context.person, m.office.order.court,
  m.office.order.holder, m.office.order.reference⟩

structure DutyScope where
  kind : Restriction
  asset : String
  measure : String
  portion : String
  deriving BEq, Repr

structure ReliefQuery where
  matter : Matter
  restriction : DutyScope
  deriving Repr

def ReliefQuery.named (f : ReliefQuery) (src : String) : Guard := .all [f.matter.covered src,
  .check "Vermögensposition, Handlung und beurteilte Reichweite sind eigenständig bezeichnet"
    (!f.restriction.asset.isEmpty && !f.restriction.measure.isEmpty && !f.restriction.portion.isEmpty)]

inductive ScopeCoverage where
  | allMeasures (kind : Restriction)
  | thisMatter (scope : DutyScope)
  deriving Repr

def ScopeCoverage.includes (f : ScopeCoverage) (target : DutyScope) : Bool :=
  match f with | .allMeasures kind => kind == target.kind | .thisMatter scope => scope == target

def ScopeCoverage.restriction (f : ScopeCoverage) : Restriction :=
  match f with | .allMeasures kind => kind | .thisMatter scope => scope.kind

structure Withdrawal where
  appointment : AppointmentKey
  origin : ReliefOrigin
  priorOrder : String
  nowRevokedIn : List ScopeCoverage
  issued : CaseEvent := {}
  effective : CaseEvent := {}
  legallyWithdrawn : Evidence := .unknown
  deriving Repr

def originSource : ReliefOrigin → String
  | .statutory1859 => personalId
  | .smallEstate1860 => smallEstateId
  | .managementNecessity1860 => managementId
  | .activeSecuritiesAccount1860 => activeDepotId

def sameOrigin (a b : ReliefOrigin) : Bool := originSource a == originSource b

def Withdrawal.removes (f : Withdrawal) (q : ReliefQuery) (origin : ReliefOrigin) (earlier : String) : Guard :=
  let src := if sameOrigin origin .statutory1859 then personalWithdrawalId else judicialWithdrawalId
  let context := q.matter.context
  if f.appointment != AppointmentKey.of q.matter || !(sameOrigin f.origin origin) || f.priorOrder != earlier then
    gap src "Aufhebung betrifft dieselbe Bestellung und die beurteilte ursprüngliche Befreiung"
  else .all [(verifiedEvent f.issued).forSubject context f.appointment.court earlier src "Die gerichtliche Aufhebung der Befreiung ist belegt" context.asOf,
    (verifiedEvent f.effective).forSubject context f.appointment.court earlier src "Die rechtliche Wirkung der gerichtlichen Aufhebung ist belegt" context.asOf,
    before src "Die rechtliche Wirkung liegt beim oder nach Erlass der zugeordneten Aufhebung" (verifiedAt f.issued) (verifiedAt f.effective) true,
    .check "Der konkret geprüfte Teil der Befreiung wird aufgehoben" (f.nowRevokedIn.any (·.includes q.restriction)),
    fact src "Die Aufhebung ist für genau diese Pflicht rechtlich wirksam" f.legallyWithdrawn]

inductive PersonalCategory where
  | directLine (verifiedRelationship : Evidence)
  | sibling (verifiedRelationship : Evidence)
  | spouse (verifiedRelationship : Evidence)
  | registeredLifePartner (partnershipExists : Evidence) (differentSpecialRule : Evidence)
  | association (guardianStatusEstablished : Evidence)
  | associationCaretaker (guardianStatusEstablished : Evidence)
  | authority (guardianStatusEstablished : Evidence)
  | authorityCaretaker (guardianStatusEstablished : Evidence)
  | outsideListedGroups | unknown | disputed
  deriving Repr

def PersonalCategory.classification (p : PersonalCategory) : String × Guard :=
  match p with
  | .directLine qualifies => (directLineId, fact directLineId "Betreuer und betreute Person sind im Sinne von § 1589 in gerader Linie verwandt" qualifies)
  | .sibling qualifies => (siblingsId, fact siblingsId "Der konkret bestellte Betreuer ist Geschwister der betreuten Person" qualifies)
  | .spouse qualifies => (marriedId, fact marriedId "Die Ehe zwischen dem Betreuer und der betreuten Person besteht" qualifies)
  | .registeredLifePartner partnership special => (marriedId, .all [
    .check "§ 1859 ist am 1. Januar 2023 und damit nach dem in § 21 LPartG bezeichneten 22. Dezember 2018 in Kraft getreten"
      ((20181222 : Nat) < 20230101),
    fact marriedId "Die eingetragene Lebenspartnerschaft zwischen Betreuer und betreuter Person besteht" partnership,
    .deny (fact marriedId "Eine anderweitige Bestimmung schließt die entsprechende Anwendung nach § 21 LPartG hier aus" special)])
  | .association qualifies | .associationCaretaker qualifies => (associationId,
    fact associationId "Die Qualifikation als Betreuungsverein oder Vereinsbetreuer ist für genau diese Bestellung belegt" qualifies)
  | .authority qualifies | .authorityCaretaker qualifies => (authorityId,
    fact authorityId "Die Qualifikation als Betreuungsbehörde oder Behördenbetreuer ist für genau diese Bestellung belegt" qualifies)
  | .outsideListedGroups => (classId, .bottom)
  | .unknown => (classId, gap classId "Zugehörigkeit zu einer gesetzlich befreiten Personengruppe ist geprüft")
  | .disputed => (classId, fact classId "Zugehörigkeit zu einer gesetzlich befreiten Personengruppe ist streitig" .disputed)

structure AutomaticRelief where
  appointment : AppointmentKey
  atAssessment : Tick
  category : PersonalCategory
  withdrawal : CaseFile Withdrawal := .unknown
  deriving Repr

def AutomaticRelief.eligible (f : AutomaticRelief) (m : Matter) : Guard :=
  if f.appointment == AppointmentKey.of m && f.atAssessment == m.context.asOf then
    .all [m.covered classId, f.category.classification.2]
  else gap classId "Befreite Personengruppe wurde für genau den bestellten Betreuer zur maßgeblichen Zeit geprüft"

def AutomaticRelief.withdrawnFor (f : AutomaticRelief) (q : ReliefQuery) : Guard :=
  f.withdrawal.check personalWithdrawalId "Die gesetzliche Befreiung ist im betreffenden Umfang wirksam aufgehoben"
    (·.removes q .statutory1859 q.matter.office.order.reference)

def AutomaticRelief.active (f : AutomaticRelief) (q : ReliefQuery) : Guard := .all [q.named personalId,
  f.eligible q.matter,
  .check "Die Beschränkung gehört zu den Pflichten, von denen § 1859 befreit" (q.restriction.kind.allowed .statutory1859),
  .deny (f.withdrawnFor q)]

structure RiskReview where
  appointment : AppointmentKey
  target : DutyScope
  reviewedAt : Tick
  forThisRelief : Evidence := .unknown
  risk : Wishes.Exceptions := {}
  deriving Repr

def RiskReview.material (f : RiskReview) (q : ReliefQuery) (src : String) : Guard :=
  if f.appointment != AppointmentKey.of q.matter || f.target != q.restriction || f.reviewedAt != q.matter.context.asOf then
    gap src "Gefährdungsprüfung betrifft genau diese Befreiung und ihren Wirkungsumfang"
  else if f.forThisRelief == .disputed then fact src "Die Zuordnung der Gefahr zur Befreiung ist streitig" .disputed
  else if f.forThisRelief != .yes then gap src "Die Gefahr ist gerade für die geprüfte Befreiung oder ihre Fortgeltung beurteilt"
  else .all [fact src "Die Gefahr ist gerade für die geprüfte Befreiung oder ihre Fortgeltung beurteilt" f.forThisRelief,
    .any [fact src "Eine erhebliche Gefährdung der Person ist zu besorgen" f.risk.substantialRiskToPerson,
      fact src "Eine erhebliche Gefährdung des Vermögens ist zu besorgen" f.risk.substantialRiskToAssets],
    .any [fact src "Die betreute Person kann die konkrete Gefahr nicht erkennen" f.risk.cannotRecognizeRisk,
      fact src "Die betreute Person kann nach der Einsicht in diese Gefahr nicht handeln" f.risk.cannotActOnRecognition],
    fact src "Diese Unfähigkeit beruht auf einer Krankheit oder Behinderung" f.risk.incapabilityCausedByIllnessOrDisability]

def AutomaticRelief.mustWithdraw (f : AutomaticRelief) (q : ReliefQuery) (risk : RiskReview) : Guard :=
  .all [f.active q, risk.material q personalWithdrawalId]

structure CourtReliefOrder where
  appointment : AppointmentKey
  id : String
  origin : ReliefOrigin
  covered : List ScopeCoverage
  issued : CaseEvent := {}
  effective : CaseEvent := {}
  legallyOperativeForDefinedMeasures : Evidence := .unknown
  deriving Repr

def CourtReliefOrder.inForce (f : CourtReliefOrder) (q : ReliefQuery) (origin : ReliefOrigin) : Guard :=
  let src := originSource origin
  let c := q.matter.context
  if f.appointment != AppointmentKey.of q.matter || !(sameOrigin f.origin origin) || f.id.isEmpty then
    gap src "Gerichtliche Befreiung ist dem Betreuer, der Bestellung und der Rechtsgrundlage zugeordnet"
  else .all [q.named src,
    .check "Die Beschränkung ist von der gesetzlichen Befreiungsgrundlage erfasst" (q.restriction.kind.allowed origin),
    .check "Der gerichtliche Beschluss erfasst gerade diese Pflicht und ihren geprüften Wirkungsumfang"
      (f.covered.any (·.includes q.restriction)),
    (verifiedEvent f.issued).forSubject c f.appointment.court f.id src "Der genau zugeordnete Beschluss wurde erlassen" c.asOf,
    (verifiedEvent f.effective).forSubject c f.appointment.court f.id src "Das verfahrensrechtlich maßgebliche Wirksamwerden ist festgestellt" c.asOf,
    before src "Das Wirksamwerden liegt beim oder nach Erlass der gerichtlichen Anordnung"
      (verifiedAt f.issued) (verifiedAt f.effective) true,
    fact src "Die gerichtliche Befreiung ist im geprüften Umfang rechtlich wirksam" f.legallyOperativeForDefinedMeasures]

structure WrittenDirection where
  appointment : AppointmentKey
  covered : List ScopeCoverage
  expressed : CaseEvent := {}
  writtenAndValid : Evidence := .unknown
  visiblyNoLongerMaintains : Evidence := .unknown
  deriving Repr

def WrittenDirection.documents (f : WrittenDirection) (q : ReliefQuery) : Guard :=
  let m := q.matter
  if f.appointment != AppointmentKey.of m then gap personalOrderId "Die schriftliche Verfügung bezieht sich auf den bestellten Betreuer"
  else .all [
    (verifiedEvent f.expressed).forSubject m.context m.context.person m.office.order.reference personalOrderId
      "Die betreute Person hat die genau dieser Bestellung zugeordnete Verfügung erklärt" m.context.asOf,
    fact personalOrderId "Die Verfügung wurde rechtlich wirksam in Schriftform erklärt" f.writtenAndValid,
    before personalOrderId "Schriftliche Verfügung liegt vor dem Beginn der rechtlich wirksamen Bestellung"
      (verifiedAt f.expressed) m.office.effectTime,
    .check "Der Wunsch betrifft die geprüfte Beschränkung und ihren Wirkungsumfang" (f.covered.any (·.includes q.restriction))]

def WrittenDirection.abandoned (f : WrittenDirection) : Guard := fact changedWishId
  "Die betreute Person will an dem konkreten Wunsch nach der Befreiung erkennbar nicht festhalten" f.visiblyNoLongerMaintains

structure PersonalCourtRelief where
  category : AutomaticRelief
  direction : WrittenDirection
  decision : CaseFile CourtReliefOrder := .unknown
  withdrawal : CaseFile Withdrawal := .unknown
  deriving Repr

def PersonalCourtRelief.mayOrder (f : PersonalCourtRelief) (q : ReliefQuery) : Guard := .all [q.named personalOrderId,
  .deny (f.category.eligible q.matter),
  .check "Die geprüfte Beschränkung gehört zu § 1859 Absatz 1 Satz 1" (q.restriction.kind.allowed .statutory1859),
  f.direction.documents q, .deny f.direction.abandoned]

def PersonalCourtRelief.active (f : PersonalCourtRelief) (q : ReliefQuery) : Guard :=
  f.decision.check personalOrderId "Gerichtliche Befreiung für genau diesen Betreuer und Umfang ist bestätigt" fun order =>
    .all [order.inForce q .statutory1859,
      .deny (f.withdrawal.check personalWithdrawalId "Die gerichtliche Befreiung ist im betreffenden Umfang wirksam aufgehoben"
        (·.removes q .statutory1859 order.id))]

def PersonalCourtRelief.mustWithdraw (f : PersonalCourtRelief) (q : ReliefQuery) (r : RiskReview) : Guard :=
  .all [f.active q, r.material q personalWithdrawalId]

inductive ValuationClass where
  | countedAsset | realEstate | liability | unknown | disputed
  deriving Repr

structure ValuationPosition where
  item : String
  kind : ValuationClass
  valueCents : Datum Nat := .unknown
  deriving Repr

def ValuationPosition.countedCents (p : ValuationPosition) : Option Nat :=
  match p.kind with
  | .countedAsset => p.valueCents.value?
  | .realEstate | .liability => some 0
  | .unknown | .disputed => none

structure EstateValue where
  appointment : AppointmentKey
  atAssessment : Tick
  items : List ValuationPosition
  inventoryComplete : Evidence := .unknown
  valuesAttributedToThisEstate : Evidence := .unknown
  deriving Repr

def EstateValue.knownSubtotal (f : EstateValue) : Nat := (f.items.filterMap (·.countedCents)).sum

def EstateValue.eligible (f : EstateValue) (q : ReliefQuery) : Guard :=
  if f.appointment != AppointmentKey.of q.matter || f.atAssessment != q.matter.context.asOf then
    gap smallEstateId "Vermögensaufstellung ist derselben betreuten Person und Bewertungszeit zugeordnet"
  else
    let identity := f.items.map (·.item)
    let attributed := fact grossEstateId "Die beurteilten Positionen sind unabhängig der Vermögensaufstellung der betreuten Person zugeordnet"
      f.valuesAttributedToThisEstate
    if identity.any String.isEmpty || identity.eraseDups.length != identity.length then
      fact grossEstateId "Vermögenspositionen sind nicht eindeutig oder doppelt bezeichnet" .disputed
    else if !attributed.established then fact grossEstateId "Die Vermögenswerte sind der betreuten Person zum geprüften Zeitpunkt zugeordnet"
      (if f.valuesAttributedToThisEstate == .disputed then .disputed else .unknown)
    else
      let sub := f.knownSubtotal
      if 600000 < sub then .all [attributed, .check s!"Schon der bekannte Teilwert beträgt {sub} Cent und übersteigt 6000 Euro" false]
      else
        let completeValues := f.items.all (fun position => position.countedCents.isSome)
        .all [attributed, fact grossEstateId "Das anrechenbare Vermögen ist ohne Immobilien oder Abzug von Verbindlichkeiten vollständig ermittelt"
          (match f.inventoryComplete with | .yes => .yes | .disputed => .disputed | _ => .unknown),
          if completeValues then .check s!"Der vollständig bestimmte Wert beträgt {sub} Cent und übersteigt 6000 Euro nicht" (sub ≤ 600000)
          else if f.items.any (fun p => match p.kind, p.valueCents with
            | .disputed, _ | .countedAsset, .disputed => true | _, _ => false) then
              fact grossEstateId "Ein anrechenbarer Vermögensposten ist streitig" .disputed
          else gap grossEstateId "Wert oder Zuordnung eines anrechenbaren Vermögenspostens ist offen"]

structure ManagementBasis where
  appointment : AppointmentKey
  reviewedAt : Tick
  target : DutyScope
  businessOperatedWithAdministration : Evidence := .unknown
  particularManagementNeed : Evidence := .unknown
  scopeRequiredForTheseReasons : Evidence := .unknown
  deriving Repr

def ManagementBasis.qualifies (f : ManagementBasis) (q : ReliefQuery) : Guard :=
  if f.appointment != AppointmentKey.of q.matter || f.reviewedAt != q.matter.context.asOf || f.target != q.restriction then
    gap managementId "Betrieb oder besonderer Vermögensverwaltungsgrund sind auf diese Pflicht und Reichweite bezogen"
  else .all [fact managementId "Der geprüfte Umfang der Befreiung ist für den geltend gemachten Grund einschlägig" f.scopeRequiredForTheseReasons,
    .any [fact managementId "Mit der Vermögensverwaltung ist der Betrieb eines Erwerbsgeschäfts verbunden" f.businessOperatedWithAdministration,
      fact managementId "Besondere Gründe der Vermögensverwaltung erfordern die untersuchte Befreiung" f.particularManagementNeed]]

structure DepotBasis where
  appointment : AppointmentKey
  reviewedAt : Tick
  target : DutyScope
  depot : String
  isResidentsDepotAndRelated : Evidence := .unknown
  frequentTransactionsNeeded : Evidence := .unknown
  sufficientMarketKnowledge : Evidence := .unknown
  sufficientMarketExperience : Evidence := .unknown
  deriving Repr

def DepotBasis.qualifies (f : DepotBasis) (q : ReliefQuery) : Guard :=
  if f.appointment != AppointmentKey.of q.matter || f.reviewedAt != q.matter.context.asOf ||
      f.target != q.restriction || f.depot.isEmpty then
    gap activeDepotId "Depot und Zuschnitt der Befreiung sind auf die geprüfte Handlung bezogen"
  else .all [fact activeDepotId "Das konkret bezeichnete Depot gehört der betreuten Person und betrifft genau diese Befreiung" f.isResidentsDepotAndRelated,
    fact activeDepotId "Das konkrete Depot erfordert häufige Wertpapiergeschäfte" f.frequentTransactionsNeeded,
    fact activeDepotId "Der Betreuer verfügt über hinreichende Kapitalmarktkenntnisse" f.sufficientMarketKnowledge,
    fact activeDepotId "Der Betreuer verfügt über hinreichende Kapitalmarkterfahrung" f.sufficientMarketExperience]

inductive JudicialGround where
  | smallEstate (assessment : EstateValue)
  | management (assessment : ManagementBasis)
  | trading (assessment : DepotBasis)
  deriving Repr

def JudicialGround.origin : JudicialGround → ReliefOrigin
  | .smallEstate _ => .smallEstate1860
  | .management _ => .managementNecessity1860
  | .trading _ => .activeSecuritiesAccount1860

def JudicialGround.qualifies (f : JudicialGround) (q : ReliefQuery) : Guard :=
  match f with | .smallEstate a => a.eligible q | .management a => a.qualifies q | .trading a => a.qualifies q

structure ReliefApplication where
  appointment : AppointmentKey
  id : String
  askedFor : List ScopeCoverage
  received : CaseEvent := {}
  appliesForThisRelief : Evidence := .unknown
  stillMaintained : Evidence := .unknown
  deriving Repr

def ReliefApplication.receivedFor (f : ReliefApplication) (q : ReliefQuery) (src : String) : Guard :=
  if f.appointment != AppointmentKey.of q.matter || f.id.isEmpty then
    gap src "Antrag ist genau der betreuten Person und der Bestellung des Antragstellers zugeordnet"
  else .all [
    (verifiedEvent f.received).forSubject q.matter.context f.appointment.caretaker f.id src
      "Antrag des Betreuers auf die zugeordnete Befreiung ist tatsächlich gestellt" q.matter.context.asOf,
    f.received.forRecipient f.appointment.court src,
    before src "Der Antrag wurde beim oder nach Wirksamwerden der Bestellung gestellt" q.matter.office.effectTime (verifiedAt f.received) true,
    .check "Der Antrag erfasst die konkret geprüfte Pflicht und den bezeichneten Umfang" (f.askedFor.any (·.includes q.restriction)),
    fact src "Die konkrete Verfahrenshandlung ist ein wirksamer Antrag des Betreuers auf Befreiung" f.appliesForThisRelief]

def ReliefApplication.established (f : ReliefApplication) (q : ReliefQuery) (src : String) : Guard := .all [
  f.receivedFor q src, fact src "Der Betreuer hält den noch zu bescheidenden Antrag im maßgeblichen Umfang aufrecht" f.stillMaintained]

structure RequestWithdrawal where
  appointment : AppointmentKey
  initialApplication : String
  reliefDecision : String
  coverage : List ScopeCoverage
  received : CaseEvent := {}
  legallyEffectiveWithdrawal : Evidence := .unknown
  deriving Repr

def RequestWithdrawal.established (f : RequestWithdrawal) (application : ReliefApplication) (order : CourtReliefOrder)
    (q : ReliefQuery) : Guard :=
  if f.appointment != AppointmentKey.of q.matter || f.initialApplication != application.id || f.reliefDecision != order.id then
    gap judicialWithdrawalId "Der Widerruf betrifft den früheren Antrag und die auf ihm beruhende konkrete Befreiung"
  else .all [application.receivedFor q judicialWithdrawalId,
    .check "Der Antragswiderruf erfasst den genau geprüften Teil der Befreiung" (f.coverage.any (·.includes q.restriction)),
    before judicialWithdrawalId "Der ursprüngliche Antrag lag bei Erlass des darauf bezogenen Befreiungsbeschlusses vor"
      (verifiedAt application.received) (verifiedAt order.issued) false,
    (verifiedEvent f.received).forSubject q.matter.context f.appointment.caretaker application.id judicialWithdrawalId
      "Der Betreuer hat den Widerruf des ursprünglichen Antrags erklärt" q.matter.context.asOf,
    f.received.forRecipient f.appointment.court judicialWithdrawalId,
    before judicialWithdrawalId "Der Widerruf ist nach dem Wirksamwerden der darauf beruhenden Befreiung eingegangen"
      (verifiedAt order.effective) (verifiedAt f.received) true,
    fact judicialWithdrawalId "Der zugeordnete Widerruf des Antrags ist rechtlich wirksam" f.legallyEffectiveWithdrawal]

structure JudicialRelief where
  ground : JudicialGround
  application : CaseFile ReliefApplication := .unknown
  danger : Option RiskReview := none
  decision : CaseFile CourtReliefOrder := .unknown
  withdrawal : CaseFile Withdrawal := .unknown
  requestWithdrawal : CaseFile RequestWithdrawal := .unknown
  deriving Repr

def JudicialRelief.dangerFor (f : JudicialRelief) (q : ReliefQuery) : Guard :=
  f.danger.map (·.material q dangerId) |>.getD (gap dangerId "Gefahr nach § 1821 Absatz 3 Nummer 1 ist für die beurteilte Befreiung geprüft")

def JudicialRelief.mayOrder (f : JudicialRelief) (q : ReliefQuery) : Guard :=
  let origin := f.ground.origin
  let src := originSource origin
  .all [q.named src, .check "Die Beschränkung ist von der beantragten Befreiungsgrundlage erfasst" (q.restriction.kind.allowed origin),
    f.application.check src "Ein wirksamer Antrag des Betreuers ist für genau diese Pflicht gestellt" (·.established q src),
    f.ground.qualifies q, .deny (f.dangerFor q)]

def JudicialRelief.active (f : JudicialRelief) (q : ReliefQuery) : Guard :=
  let origin := f.ground.origin
  f.decision.check (originSource origin) "Die gerichtliche Entscheidung über diese Befreiung ist nachgewiesen" fun order => .all [
    order.inForce q origin,
    .deny (f.withdrawal.check judicialWithdrawalId "Die Befreiung ist im betreffenden Umfang wirksam aufgehoben"
      (·.removes q origin order.id))]

def JudicialRelief.requestRevoked (f : JudicialRelief) (q : ReliefQuery) : Guard :=
  f.requestWithdrawal.check judicialWithdrawalId "Der ursprüngliche Befreiungsantrag wurde im geprüften Umfang tatsächlich wirksam widerrufen"
    fun revocation => match f.application.data?, f.decision.data? with
      | some application, some order => revocation.established application order q
      | _, _ => gap judicialWithdrawalId "Der ursprüngliche Antrag und der zugehörige Befreiungsbeschluss sind vorgelegt"

def JudicialRelief.mustWithdraw (f : JudicialRelief) (q : ReliefQuery) : Guard := .all [
  f.active q, .any [.deny (f.ground.qualifies q), f.dangerFor q, f.requestRevoked q]]

structure ReliefDossier where
  automatic : Option AutomaticRelief := none
  personalCourt : Option PersonalCourtRelief := none
  judicial : List JudicialRelief := []
  completeInquiry : Evidence := .unknown
  deriving Repr

def ReliefDossier.bases (f : ReliefDossier) (q : ReliefQuery) : List (ReliefOrigin × Guard) :=
  (f.automatic.toList.map (fun x => (.statutory1859,x.active q))) ++
  (f.personalCourt.toList.map (fun x => (.statutory1859,x.active q))) ++
  f.judicial.map (fun x => (x.ground.origin,x.active q))

def ReliefDossier.applies (f : ReliefDossier) (q : ReliefQuery) : Guard := .all [q.named personalId,
  .any ((f.bases q).map Prod.snd ++ [fact personalId "Eine weitere für genau diese Pflicht wirksame Befreiung kommt in Betracht"
    (match f.completeInquiry with | .yes => .no | .disputed => .disputed | _ => .unknown)])]

def ReliefDossier.certifiedOrigin (f : ReliefDossier) (q : ReliefQuery) : Option ReliefOrigin :=
  if (q.named personalId).established then ((f.bases q).find? (·.2.established)).map Prod.fst else none

def ReliefDossier.result (f : ReliefDossier) (q : ReliefQuery) : Evidence :=
  let scope := q.named personalId
  let found := f.applies q
  if scope.established then
    if found.established then .yes else if found.established false then .no
    else if found.gaps.any (·.evidence == .disputed) then .disputed else .unknown
  else if scope.gaps.any (·.evidence == .disputed) then .disputed else .unknown

def Restriction.reliefSubject : Restriction → Option ReliefSubject
  | .blockInvestment => some .investmentBlock
  | .blockCustody => some .custodyBlock
  | .alternativeInvestment => some .alternativeInvestment
  | _ => none

def ReliefDossier.basisForEstateDuty (f : ReliefDossier) (q : ReliefQuery) : Relief :=
  match q.restriction.kind.reliefSubject with
  | none => .unknown
  | some subject => match f.certifiedOrigin q with
    | some origin => .applicable ⟨origin, subject, q.matter.context, q.matter.office.order.reference,
        q.restriction.asset, q.restriction.measure, .yes⟩
    | none => match f.result q with
    | .no => .noneEstablished .yes
    | .disputed => .disputed
    | _ => .unknown

def ReliefDossier.forBlocking (f : ReliefDossier) (b : BlockingCase) : BlockingCase :=
  let restriction := match b.target with | .cashInvestment _ => Restriction.blockInvestment | _ => .blockCustody
  let asset := b.target.subject
  match b.target.relation with
  | some (arrangement, _) =>
    let query : ReliefQuery := ⟨asset.matter, ⟨restriction, asset.asset, arrangement, "Sperrvereinbarung"⟩⟩
    { b with relief := f.basisForEstateDuty query }
  | none => { b with relief := .unknown }

def ReliefDossier.forAlternativeInvestment (f : ReliefDossier) (a : AlternativeInvestment) : AlternativeInvestment :=
  let asset := a.funds.subject
  let query : ReliefQuery := ⟨asset.matter, ⟨.alternativeInvestment, asset.asset, a.transaction, "anderweitige Anlegung"⟩⟩
  { a with relief := f.basisForEstateDuty query }

def dispositionRestriction (f : DispositionReview) : Option Restriction :=
  match f.scope.mode, f.target with
  | .commitment, .payment _ | .commitment, .securityDeliveryRight ..
  | .commitment, .security _ | .commitment, .depositedValuable _ => some .commitToDispose
  | .disposition, .payment _ | .acceptance, .payment _
  | .disposition, .securityDeliveryRight .. | .acceptance, .securityDeliveryRight .. => some .disposeOfRight
  | .disposition, .security _ | .acceptance, .security _ => some .disposeOfSecurity
  | .disposition, .depositedValuable _ | .acceptance, .depositedValuable _ => some .disposeOfDepositedValuable
  | _, _ => none

def ReliefDossier.forDisposition (f : ReliefDossier) (d : DispositionReview) : DispositionReview :=
  let s := d.scope
  match dispositionRestriction d with
  | none => {d with relief := .unknown}
  | some restriction =>
    let q : ReliefQuery := ⟨s.asset.matter, ⟨restriction, s.asset.asset, s.transaction.id, s.portion⟩⟩
    {d with relief := match f.certifiedOrigin q with
      | some origin => .applicable ⟨origin,s.reference,.yes⟩
      | none => match f.result q with
        | .no => .noneEstablished .yes
        | .disputed => .disputed
        | _ => .unknown }

def otherRestriction : DealAspect → Option Restriction
  | .borrow .. => some .borrow
  | .issueBearerDebtSecurity _ => some .bearerIssue
  | .undertakePaperLiability .. => some .endorsableLiability
  | .assumeDebt .. => some .assumeDebt
  | .giveSurety _ => some .surety
  | _ => none

def ReliefDossier.forOtherTransactions (f : ReliefDossier) (d : OtherDealReview) : OtherDealReview :=
  let verdicts := d.aspects.filterMap fun a => (otherRestriction a).map fun restriction =>
    let q : ReliefQuery := ⟨d.matter,⟨restriction,d.transaction.id,d.transaction.id,"gesamter Teil dieses Tatbestands"⟩⟩
    (a.source,f.result q)
  { d with
    relief := verdicts.map fun (source, derived) => ⟨OtherDealRef.of d.matter d.transaction,source,derived⟩,
    -- Die Befunde enthalten auch die offen gebliebenen Befreiungsfragen der einzelnen Tatbestände.
    reliefReviewComplete := .yes }

def ReliefDossier.ordinaryInvestmentOwed (f : ReliefDossier) (funds : Funds) (measure : String) : Guard :=
  .all [funds.investmentMoney,
    .deny (f.applies ⟨funds.subject.matter, ⟨.ordinaryInvestment,funds.subject.asset,measure,"Anlage des bezeichneten Geldes"⟩⟩)]

inductive OverviewInterval where
  | wholeMonths (months : Nat)
  | otherwiseDetermined (longerThanYear atMostFiveYears : Evidence)
  | unknown | disputed
  deriving Repr

def OverviewInterval.allowed (f : OverviewInterval) : Guard :=
  match f with
  | .wholeMonths n => .check "Der auf volle Monate bestimmte Abstand liegt über zwölf und bei höchstens sechzig Monaten"
      (12 < n && n ≤ 60)
  | .otherwiseDetermined longer upper => .all [
    fact intervalId "Der angeordnete Abstand beträgt rechtlich mehr als ein Jahr" longer,
    fact intervalId "Der angeordnete Abstand beträgt rechtlich höchstens fünf Jahre" upper]
  | .unknown => gap intervalId "Der Abstand zwischen zwei Vermögensübersichten ist rechtlich bestimmt"
  | .disputed => fact intervalId "Der Abstand zwischen zwei Vermögensübersichten ist streitig" .disputed

structure OverviewFrequencyOrder where
  appointment : AppointmentKey
  id : String
  issued : CaseEvent := {}
  effective : CaseEvent := {}
  interval : OverviewInterval := .unknown
  validForThisOverview : Evidence := .unknown
  deriving Repr

def OverviewFrequencyOrder.applicable (f : OverviewFrequencyOrder) (m : Matter) : Guard :=
  if f.appointment != AppointmentKey.of m || f.id.isEmpty then
    gap intervalId "Beschluss zur längeren Frist gehört zu genau dieser Bestellung"
  else .all [(verifiedEvent f.issued).forSubject m.context f.appointment.court f.id intervalId
      "Das Betreuungsgericht hat den Beschluss über den Abstand der Vermögensübersicht erlassen" m.context.asOf,
    (verifiedEvent f.effective).forSubject m.context f.appointment.court f.id intervalId
      "Das Wirksamwerden der zugeordneten Anordnung ist festgestellt" m.context.asOf,
    before intervalId "Die Anordnung ist beim oder nach ihrem Erlass wirksam geworden" (verifiedAt f.issued) (verifiedAt f.effective) true,
    f.interval.allowed,
    fact intervalId "Für diese Vermögensübersicht ist die gerichtliche Anordnung rechtlich wirksam" f.validForThisOverview]

structure OverviewPeriod where
  appointment : AppointmentKey
  id : String
  firstTimeAfterDue : Option Tick
  dueForThisPeriodLegallyDetermined : Evidence := .unknown
  deriving Repr

inductive OverviewSchedule where
  | annual (period : OverviewPeriod) (noLongerPeriodOrdered : Evidence)
  | extended (period : OverviewPeriod) (order : OverviewFrequencyOrder)
  | unknown | disputed
  deriving Repr

def OverviewSchedule.period? : OverviewSchedule → Option OverviewPeriod
  | .annual p _ | .extended p _ => some p
  | _ => none

def OverviewSchedule.applies (f : OverviewSchedule) (m : Matter) : Guard :=
  let validPeriod := fun (p : OverviewPeriod) =>
    if p.appointment != AppointmentKey.of m || p.id.isEmpty then
      gap overviewId "Der Berichtszeitraum gehört genau zur untersuchten Bestellung"
    else if p.firstTimeAfterDue.isNone then gap overviewId "Der letzte Zeitpunkt für die rechtzeitige Vorlage ist bestimmt"
    else fact overviewId "Die Vorlagefrist der Vermögensübersicht ist für diesen Zeitraum rechtlich bestimmt"
      p.dueForThisPeriodLegallyDetermined
  match f with
  | .annual p default => .all [validPeriod p, fact overviewId
      "Für diesen Berichtszeitraum ist die jährliche Vorlage maßgeblich" default]
  | .extended p order => .all [validPeriod p, order.applicable m]
  | .unknown => gap overviewId "Jährlicher oder rechtlich angeordneter längerer Vorlageabstand ist festgestellt"
  | .disputed => fact overviewId "Vorlageabstand der Vermögensübersicht ist streitig" .disputed

structure OverviewFiling where
  appointment : AppointmentKey
  period : String
  received : CaseEvent := {}
  coversAdministeredAssets : Evidence := .unknown
  deriving Repr

def OverviewFiling.matches (f : OverviewFiling) (p : OverviewPeriod) (m : Matter) : Guard :=
  if f.appointment != AppointmentKey.of m || f.period != p.id then
    gap overviewId "Eingereichte Übersicht gehört zu genau diesem Berichtszeitraum und zur Bestellung"
  else .all [
    (verifiedEvent f.received).forSubject m.context f.appointment.caretaker p.id overviewId
      "Der Betreuer hat die genau dem Zeitraum zugeordnete Vermögensübersicht eingereicht" m.context.asOf,
    f.received.forRecipient f.appointment.court overviewId,
    fact overviewId "Die Übersicht erfasst den Bestand des der Verwaltung unterliegenden Vermögens" f.coversAdministeredAssets,
    match verifiedAt f.received, p.firstTimeAfterDue with
    | some received, some cutoff => .check "Die Vermögensübersicht ist vor der ersten ausgeschlossenen Zeitmarke eingereicht" (received < cutoff)
    | _, _ => gap overviewId "Eingang der Übersicht und maßgebliche Vorlagefrist sind festgestellt"]

structure OverviewReview where
  qualifyingBefreiung : ReliefQuery
  docket : ReliefDossier
  schedule : OverviewSchedule
  filing : CaseFile OverviewFiling := .unknown
  deriving Repr

def OverviewReview.hasReliefUnder1859 (f : OverviewReview) : Guard :=
  let q := f.qualifyingBefreiung
  let evaluated := (f.docket.bases q).filter (fun (origin, _) => sameOrigin origin .statutory1859)
  .all [q.named overviewId, .any (evaluated.map Prod.snd ++ [fact overviewId
    "Eine weitere für diese Bestellung und Pflicht geltende Befreiung nach § 1859 ist möglich"
    (match f.docket.completeInquiry with | .yes => .no | .disputed => .disputed | _ => .unknown)])]

def OverviewReview.owed (f : OverviewReview) : Guard := f.hasReliefUnder1859

def OverviewReview.extendedInterval (f : OverviewReview) : Guard := .all [f.owed,
  match f.schedule with
  | .extended _ order => order.applicable f.qualifyingBefreiung.matter
  | .annual .. => .bottom
  | .unknown => gap intervalId "Eine wirksame gerichtliche Anordnung eines längeren Abstands ist belegt"
  | .disputed => fact intervalId "Die Anordnung eines längeren Vorlagerhythmus ist streitig" .disputed]

def OverviewReview.filed (f : OverviewReview) : Guard :=
  let m := f.qualifyingBefreiung.matter
  .all [f.owed, f.schedule.applies m,
    match f.schedule.period? with
    | some period => f.filing.check overviewId "Die fristgerechte Übersicht für genau den geprüften Zeitraum ist bestätigt"
        (·.matches period m)
    | none => gap overviewId "Der konkrete Berichtszeitraum ist festgestellt"]

def OverviewReview.findings (f : OverviewReview) : List (Branch String) :=
  let emit := report "adult-care-relief" f.qualifyingBefreiung.restriction.measure
  [emit "overview-owed" [overviewId] "Der nach § 1859 befreite Betreuer muss dem Betreuungsgericht eine Vermögensübersicht einreichen."
    f.owed none,
   emit "overview-extended-interval" [intervalId,overviewId] "Das Gericht hat für die Vermögensübersicht einen wirksamen längeren Abstand von höchstens fünf Jahren angeordnet."
    f.extendedInterval none,
   emit "overview-in-period" [overviewId,intervalId] "Der Betreuer hat die Vermögensübersicht für den maßgeblichen Zeitraum fristgerecht eingereicht."
    f.filed (f.filing.data?.bind (verifiedAt ·.received))]

structure ReliefReview where
  query : ReliefQuery
  dossier : ReliefDossier
  continuationRisk : Option RiskReview := none
  deriving Repr

def ReliefReview.findings (f : ReliefReview) : List (Branch String) :=
  let q := f.query
  let emit := report "adult-care-relief" q.restriction.measure
  let risk := f.continuationRisk.map (·.material q personalWithdrawalId) |>.getD
    (gap personalWithdrawalId "Die gesetzliche Gefährdung bei Fortgeltung dieser Befreiung ist geprüft")
  let personalFinding := fun active => .all [active, risk]
  let personalScope := q.restriction.kind.personalSource
  [emit "exemption-established" [personalScope] "Die genau zugeordnete Beschränkung ist im geprüften Rahmen von einer Befreiung erfasst."
    (f.dossier.applies q) none] ++
  (f.dossier.automatic.toList.flatMap fun a => [
    emit "qualified-category" [classId,a.category.classification.1] "Der konkret bestellte Betreuer gehört zu der geprüften gesetzlichen Befreiungsgruppe."
      (a.eligible q.matter) none,
    emit "statutory-exemption" [personalId,personalScope] "Die gesetzliche Befreiung dieser Beschränkung ist im geprüften Umfang wirksam."
      (a.active q) none,
    emit "withdraw-personal-relief" [personalWithdrawalId] "Das Betreuungsgericht hat wegen der konkret beurteilten Gefährdung die Befreiung aufzuheben."
      (personalFinding (a.active q)) none]) ++
  (f.dossier.personalCourt.toList.flatMap fun r => [
    emit "written-direction" [personalOrderId] "Das Betreuungsgericht kann der vor der Bestellung schriftlich verfügten Befreiung entsprechen."
      (r.mayOrder q) none,
    emit "abandoned-direction" [changedWishId,personalOrderId] "Der schriftlich bezeugte Wunsch trägt die Anordnung nicht mehr, weil die betreute Person erkennbar nicht an ihm festhält."
      (.all [r.direction.documents q,r.direction.abandoned]) none,
    emit "individual-order-active" [personalId,personalOrderId,personalScope] "Die gerichtliche persönliche Befreiung wirkt für diese Beschränkung."
      (r.active q) none,
    emit "withdraw-court-personal-relief" [personalWithdrawalId] "Die wirksame persönliche Befreiung ist wegen der festgestellten Gefährdung aufzuheben."
      (personalFinding (r.active q)) none]) ++
  (f.dossier.judicial.flatMap fun r =>
    let src := originSource r.ground.origin
    [emit "court-may-exempt" [src,dangerId] "Das Betreuungsgericht kann den Betreuer für die genau erfasste Beschränkung auf seinen Antrag befreien."
      (r.mayOrder q) none,
     emit "court-exemption-active" [src] "Die gerichtliche Befreiung ist für den geprüften Umfang wirksam."
      (r.active q) none,
     emit "danger-prevents-court-order" [dangerId,src] "Bei der konkret festgestellten Gefährdung kann das Gericht die beantragte Befreiung nicht anordnen."
      (.all [q.named dangerId,r.dangerFor q]) none,
     emit "court-must-revoke" [judicialWithdrawalId,src] "Das Gericht hat die wirksame Befreiung wegen entfallener Voraussetzungen aufzuheben."
      (r.mustWithdraw q) none] ++
    (match r.ground with
    | .smallEstate value => [emit "estate-cap" [smallEstateId,grossEstateId]
        "Das anrechenbare Vermögen überschreitet die gesetzliche Wertgrenze von 6000 Euro nicht."
        (value.eligible q) none]
    | _ => []))

namespace Examples
open AdultCareAppointment (Area)
open AdultCareAssetManagement (AssetMatter)
open AdultCareLiquidityAndCustody (Account)
open AdultCareAssetNotices (InvestmentSelection InvestmentRoute)
open AdultCareTransactionApprovals (ReviewedTransaction PaymentClaim)

private def ctx : CaseRef := ⟨"AG Z · XVII 818", "Lina Athan", 96⟩
private def court := "Betreuungsgericht Z"
private def caretaker := "Luca Nguyen"
private def area : Area := .ordinary "Vermögensangelegenheiten"
private def event (id actor recipient subject : String) (time : Tick) : CaseEvent :=
  ⟨ctx.docket, ctx.person, id, actor, recipient, subject, Event.known time, .yes⟩
private def matter (question : String) : Matter :=
  let order : AdultCareAppointment.CourtOrder := {
    context := ctx, court := court, holder := caretaker, reference := "BESTELLUNG Z818",
    issued := event "ERLASS Z818" court "Akte" "BESTELLUNG Z818" 14, appointsThisHolderInThisCase := .yes,
    notice := .ordinary (event "BEKANNTGABE Z818" court caretaker "BESTELLUNG Z818" 20) }
  let office : AdultCareAppointment.Scope.Facts := {
    order := order, assignments := [⟨area, .yes, .no⟩], completeAssignmentList := .yes,
    effectBasis := .ordinary ⟨{ ctx with asOf := 14 }, court, order.reference, order.issued.eventId, some 49, .yes⟩,
    stillOperativeInThisCase := .yes }
  ⟨office, area, question, "", .yes⟩
private def subject := matter "Prüfung der Vermögensposition M61"
private def appointment := AppointmentKey.of subject
private def query (kind : Restriction) (asset measure portion : String) : ReliefQuery := ⟨subject,⟨kind,asset,measure,portion⟩⟩
private def blockQuery := query .blockInvestment "Geld M61" "Anlagekonto M61" "Sperrvereinbarung"
private def disposeQuery := query .disposeOfRight "Zahlungsrecht Z18" "Abtretung Z18" "ganzer Anspruch"
private def valuablesQuery := query .disposeOfDepositedValuable "Hinterlegtes Werk W7" "Veräußerung W7" "ganzes Werk"
private def accountsQuery := query .accountToCourt "Betreutes Vermögen" "Rechnung Jahresperiode Z1" "verwalteter Bestand"
private def investQuery := query .alternativeInvestment "Geld M61" "Kauf Sachwertanlage X1" "anderweitige Anlegung"
private def ordinaryInvestmentQuery := query .ordinaryInvestment "Geld M61" "Anlage G48" "Anlage des bezeichneten Geldes"
private def creditQuery := query .borrow "Kredit K18" "Kredit K18" "gesamter Teil dieses Tatbestands"
private def depotQuery := query .blockCustody "Wertpapier D9" "Depot D9" "Sperrvereinbarung"

private def absent : ReliefDossier := ⟨none,none,[],.yes⟩
private def regular (category : PersonalCategory) : AutomaticRelief := ⟨appointment,ctx.asOf,category,.absentAfterReview⟩
private def law (category : PersonalCategory) : ReliefDossier := { absent with automatic := some (regular category) }
private def sibling := regular (.sibling .yes)
private def statutory := law (.spouse .yes)
private def withdrawalFor (origin : ReliefOrigin) (earlier : String) (scope : DutyScope) : Withdrawal :=
  ⟨appointment,origin,earlier,[.thisMatter scope],event "AUFHEBUNG" court caretaker earlier 72,
    event "AUFHEBUNG WIRKSAM" court caretaker earlier 74,.yes⟩
private def afterWithdrawal : AutomaticRelief := { sibling with
  withdrawal := .documented (withdrawalFor .statutory1859 appointment.appointment blockQuery.restriction) .yes }
private def noDanger (q : ReliefQuery) : RiskReview := ⟨appointment,q.restriction,ctx.asOf,.yes,⟨.no,.no,.unknown,.unknown,.unknown,.unknown⟩⟩
private def actualDanger (q : ReliefQuery) : RiskReview := ⟨appointment,q.restriction,ctx.asOf,.yes,⟨.no,.yes,.yes,.no,.yes,.unknown⟩⟩
private def order (origin : ReliefOrigin) (scope : ScopeCoverage) : CourtReliefOrder :=
  ⟨appointment,"BESCHLUSS B99",origin,[scope],event "ERLASS B99" court caretaker "BESCHLUSS B99" 47,
    event "WIRKSAM B99" court caretaker "BESCHLUSS B99" 52,.yes⟩
private def direction : WrittenDirection := ⟨appointment,[.allMeasures .blockInvestment],
  event "SCHRIFTLICHE VERFÜGUNG" ctx.person "Betreuungsakte" appointment.appointment 10,.yes,.no⟩
private def personalized : PersonalCourtRelief := ⟨regular .outsideListedGroups,direction,
  .documented (order .statutory1859 (.thisMatter blockQuery.restriction)) .yes,.absentAfterReview⟩
private def abandoned : PersonalCourtRelief := { personalized with
  direction := {direction with visiblyNoLongerMaintains := .yes}, decision := .absentAfterReview }
private def directionTooLate : PersonalCourtRelief := { personalized with
  direction := {direction with expressed := {direction.expressed with event := Event.known 25}} }
private def merelyPersonalWish : PersonalCourtRelief := { personalized with decision := .absentAfterReview }

private def estate : EstateValue := ⟨appointment,ctx.asOf,[⟨"Konto",.countedAsset,.found 595000⟩,
  ⟨"Wertstück",.countedAsset,.found 5000⟩,⟨"Haus",.realEstate,.unknown⟩,⟨"Darlehen",.liability,.found 9000000⟩],.yes,.yes⟩
private def wealthy : EstateValue := { estate with items := estate.items ++ [⟨"Weitere Geldforderung",.countedAsset,.found 1⟩] }
private def incomplete : EstateValue := { estate with inventoryComplete := .no }
private def knownEnough : EstateValue := { wealthy with inventoryComplete := .unknown }
private def duplicate : EstateValue := { estate with items := estate.items ++ [⟨"Konto",.countedAsset,.found 595000⟩] }
private def unknownCounted : EstateValue := { estate with items := estate.items ++ [⟨"Kapitalanspruch",.countedAsset,.unknown⟩] }
private def application (q : ReliefQuery) : ReliefApplication := ⟨appointment,"ANTRAG F73",[.thisMatter q.restriction],
  event "ANTRAG ERHALTEN" caretaker court "ANTRAG F73" 42,.yes,.yes⟩
private def judicial (q : ReliefQuery) (basis : JudicialGround) : JudicialRelief := ⟨basis,
  .documented (application q) .yes,some (noDanger q),.documented (order basis.origin (.thisMatter q.restriction)) .yes,
  .absentAfterReview,.absentAfterReview⟩
private def small := judicial investQuery (.smallEstate estate)
private def noApplication : JudicialRelief := { small with application := .absentAfterReview,decision := .absentAfterReview }
private def riskBlocks : JudicialRelief := { small with danger := some (actualDanger investQuery),decision := .absentAfterReview }
private def staleRisk : JudicialRelief := { small with danger := some { (noDanger investQuery) with reviewedAt := 90 } }
private def dangerUnrelated : JudicialRelief := { small with danger := some { (noDanger investQuery) with forThisRelief := .no } }
private def thresholdRose : JudicialRelief := { small with ground := .smallEstate wealthy }
private def incompleteAfterGrant : JudicialRelief := { small with ground := .smallEstate incomplete }
private def afterJudicialWithdrawal : JudicialRelief := { thresholdRose with
  withdrawal := .documented (withdrawalFor .smallEstate1860 "BESCHLUSS B99" investQuery.restriction) .yes }
private def managementBasis : ManagementBasis := ⟨appointment,ctx.asOf,creditQuery.restriction,.yes,.no,.yes⟩
private def management := judicial creditQuery (.management managementBasis)
private def specialManagement : JudicialRelief := { management with ground := .management { managementBasis with
  businessOperatedWithAdministration := .no, particularManagementNeed := .yes } }
private def adjudicatedApplication : JudicialRelief := { management with
  application := .documented { (application creditQuery) with stillMaintained := .no } .yes }
private def applicationWithdrawal : RequestWithdrawal := ⟨appointment,(application creditQuery).id,"BESCHLUSS B99",
  [.thisMatter creditQuery.restriction],event "ANTRAG WIDERRUFEN" caretaker court (application creditQuery).id 70,.yes⟩
private def abandonedApplication : JudicialRelief := { adjudicatedApplication with
  requestWithdrawal := .documented applicationWithdrawal .yes }
private def withdrawalUnknown : JudicialRelief := { adjudicatedApplication with requestWithdrawal := .unknown }
private def withdrawalForeign : JudicialRelief := { adjudicatedApplication with
  requestWithdrawal := .documented {applicationWithdrawal with reliefDecision := "Fremde Entscheidung"} .yes }
private def depotBasis : DepotBasis := ⟨appointment,ctx.asOf,depotQuery.restriction,"Depot D9",.yes,.yes,.yes,.yes⟩
private def depot := judicial depotQuery (.trading depotBasis)
private def inexperienced : JudicialRelief := { depot with ground := .trading { depotBasis with sufficientMarketExperience := .no } }
private def missingDepotKnowledge : JudicialRelief := { depot with ground := .trading { depotBasis with sufficientMarketKnowledge := .unknown } }
private def abandonedTrading : JudicialRelief := { depot with ground := .trading { depotBasis with frequentTransactionsNeeded := .no } }
private def courtDossier (r : JudicialRelief) : ReliefDossier := { absent with judicial := [r] }

private def period : OverviewPeriod := ⟨appointment,"Übersicht Jahr J1",some 98,.yes⟩
private def filed : OverviewFiling := ⟨appointment,period.id,event "ÜBERSICHT J1" caretaker court period.id 81,.yes⟩
private def periodic : OverviewReview := ⟨accountsQuery,statutory,.annual period .yes,.documented filed .yes⟩
private def frequency : OverviewFrequencyOrder := ⟨appointment,"ABSTAND A12",event "BESCHLUSS A12" court caretaker "ABSTAND A12" 45,
  event "WIRKSAM A12" court caretaker "ABSTAND A12" 46,.wholeMonths 60,.yes⟩
private def extended : OverviewReview := { periodic with schedule := .extended period frequency }
private def beyondFive : OverviewReview := { periodic with schedule := .extended period { frequency with interval := .wholeMonths 61 } }
private def unknownSubmission : OverviewReview := { periodic with filing := .unknown }
private def ordinaryCourtNo1859 : OverviewReview := { periodic with docket := courtDossier small }

private def asset : AssetMatter := ⟨subject,"Geld M61",.yes,.yes⟩
private def depositAccount : Account := ⟨"Anlagekonto M61",ctx.person,"Bank E",.investment,.yes,.yes⟩
private def funds : Funds := {
  subject := asset, requiredForResidentExpenses := .no, placement := .account depositAccount,
  actualPlacementOfIdentifiedFunds := .yes, accountInvestmentIsLegallyEstablished := .yes }
private def blocked : BlockingCase := {
  target := .cashInvestment funds,
  origin := .enteredDuringOffice (event "ANLEGUNG M61" caretaker depositAccount.institution depositAccount.reference 37) }
private def alternative : AlternativeInvestment := {
  funds := funds, transaction := investQuery.restriction.measure, selection := .planned .yes,
  route := .otherInvestment "Sachwertanlage X1" .yes }
private def scope : DispositionScope := ⟨⟨subject,disposeQuery.restriction.asset,.yes,.yes⟩,
  ⟨disposeQuery.restriction.measure,.planned .yes,.yes⟩,disposeQuery.restriction.portion,.disposition⟩
private def payment : PaymentClaim := {
  right := disposeQuery.restriction.asset, residentCanDemandPayment := .yes, totalClaimInCents := .found 310000,
  accountCredit := .other, fromInvestment := .no, fromSecuritiesRedemption := .no, benefitOfAssets := .no,
  capitalBenefit := .no, incidentalPayment := .no }
private def disposition : DispositionReview := ⟨scope,.payment payment,.noneEstablished .yes,.unknown⟩
private def otherDeal : OtherDealReview := ⟨subject,⟨creditQuery.restriction.measure,.planned .yes,.yes⟩,
  [.borrow .yes .separateCredit],[],.yes,.unknown⟩
private def withSurety : OtherDealReview := { otherDeal with aspects := otherDeal.aspects ++ [.giveSurety .yes] }
private def ordinarySmall := judicial ordinaryInvestmentQuery (.smallEstate estate)

private def yes (g : Guard) : Prop := g.established = true
private def no (g : Guard) : Prop := g.established false = true
private def openBy (g : Guard) : Prop := g.established = false ∧ g.established false = false
private instance (g : Guard) : Decidable (yes g) := inferInstanceAs (Decidable (g.established = true))
private instance (g : Guard) : Decidable (no g) := inferInstanceAs (Decidable (g.established false = true))
private instance (g : Guard) : Decidable (openBy g) := inferInstanceAs (Decidable (g.established = false ∧ g.established false = false))

theorem listed_roles_and_spousal_correspondence_keep_the_actual_qualified_appointment :
  yes ((regular (.directLine .yes)).eligible subject) ∧ yes (sibling.eligible subject) ∧
  yes ((regular (.association .yes)).eligible subject) ∧ yes ((regular (.associationCaretaker .yes)).eligible subject) ∧
  yes ((regular (.authority .yes)).eligible subject) ∧ yes ((regular (.authorityCaretaker .yes)).eligible subject) ∧
  yes ((regular (.registeredLifePartner .yes .no)).eligible subject) ∧ no ((regular (.registeredLifePartner .yes .yes)).eligible subject) ∧
  openBy ((regular (.registeredLifePartner .yes .unknown)).eligible subject) ∧ no ((regular .outsideListedGroups).eligible subject) := by decide

theorem personal_relief_preserves_written_prior_wish_and_effective_withdrawal :
  yes (personalized.mayOrder blockQuery) ∧ yes (personalized.active blockQuery) ∧
  yes (merelyPersonalWish.mayOrder blockQuery) ∧ no (merelyPersonalWish.active blockQuery) ∧
  no (abandoned.mayOrder blockQuery) ∧ no (directionTooLate.mayOrder blockQuery) ∧
  yes (sibling.mustWithdraw blockQuery (actualDanger blockQuery)) ∧ yes (sibling.active blockQuery) ∧
  no (afterWithdrawal.active blockQuery) ∧ yes (afterWithdrawal.active disposeQuery) := by decide

theorem inventory_threshold_excludes_real_estate_and_liabilities_without_treating_missing_values_as_zero :
  estate.knownSubtotal = 600000 ∧ yes (estate.eligible investQuery) ∧ no (wealthy.eligible investQuery) ∧
  openBy (incomplete.eligible investQuery) ∧ no (knownEnough.eligible investQuery) ∧ openBy (duplicate.eligible investQuery) ∧
  openBy (unknownCounted.eligible investQuery) := by decide

theorem judicial_relief_needs_a_request_and_current_concrete_conditions_for_issuance :
  yes (small.mayOrder investQuery) ∧ no (noApplication.mayOrder investQuery) ∧ no (riskBlocks.mayOrder investQuery) ∧
  openBy (staleRisk.mayOrder investQuery) ∧ openBy (dangerUnrelated.mayOrder investQuery) ∧
  yes (management.mayOrder creditQuery) ∧ yes (specialManagement.mayOrder creditQuery) ∧
  yes (depot.mayOrder depotQuery) ∧ no (inexperienced.mayOrder depotQuery) ∧ openBy (missingDepotKnowledge.mayOrder depotQuery) := by decide

theorem loss_of_conditions_requires_a_decision_before_existing_relief_ends :
  yes (thresholdRose.active investQuery) ∧ yes (thresholdRose.mustWithdraw investQuery) ∧ openBy (incompleteAfterGrant.mustWithdraw investQuery) ∧
  no (afterJudicialWithdrawal.active investQuery) ∧ yes (abandonedTrading.mustWithdraw depotQuery) := by decide

theorem an_adjudicated_request_differs_from_an_effective_withdrawal_of_the_original_request :
  no (adjudicatedApplication.mayOrder creditQuery) ∧ yes (adjudicatedApplication.active creditQuery) ∧
  no (adjudicatedApplication.mustWithdraw creditQuery) ∧ yes (abandonedApplication.requestRevoked creditQuery) ∧
  yes (abandonedApplication.mustWithdraw creditQuery) ∧ openBy (withdrawalUnknown.mustWithdraw creditQuery) ∧
  openBy (withdrawalForeign.mustWithdraw creditQuery) := by decide

theorem exported_relief_preserves_distinct_blocking_investment_and_credit_questions :
  yes (absent.forBlocking blocked).owed ∧ no (statutory.forBlocking blocked).owed ∧
  yes (statutory.forAlternativeInvestment alternative).approvalRequired ∧
  no ((courtDossier small).forAlternativeInvestment alternative).approvalRequired ∧
  yes (absent.forDisposition disposition).approvalRequired ∧ no (statutory.forDisposition disposition).approvalRequired ∧
  no (statutory.applies valuablesQuery) ∧
  yes (absent.forOtherTransactions otherDeal).approvalRequired ∧ no ((courtDossier management).forOtherTransactions otherDeal).approvalRequired ∧
  yes ((courtDossier management).forOtherTransactions withSurety).approvalRequired ∧
  yes (absent.ordinaryInvestmentOwed funds ordinaryInvestmentQuery.restriction.measure) ∧
  no ((courtDossier ordinarySmall).ordinaryInvestmentOwed funds ordinaryInvestmentQuery.restriction.measure) := by decide

theorem overview_has_own_deadline_and_obligation_for_section_1859 :
  yes periodic.owed ∧ yes periodic.filed ∧ yes extended.extendedInterval ∧ yes extended.filed ∧
  no beyondFive.extendedInterval ∧ openBy unknownSubmission.filed ∧ no ordinaryCourtNo1859.owed := by decide

private def row (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"BEFREIUNG-" ++ id,description,findings,some ctx.asOf,[],[]⟩
private def explain (q : ReliefQuery) (f : ReliefDossier) (risk : Option RiskReview := none) : List (Branch String) :=
  (⟨q,f,risk⟩ : ReliefReview).findings

def cases : List PackageCase := [
  row "DIRECT-LINE" "Die bestellte Betreuerin ist Tochter der betreuten Person. Die gesetzliche Befreiung für die Sperrvereinbarung ist geprüft." (explain blockQuery (law (.directLine .yes))),
  row "SIBLING" "Der Betreuer ist ein Geschwisterteil der betreuten Person. Die konkret erfasste Verfügung betrifft ein Recht im Sinne des § 1849 Absatz 1 Satz 1 Nummer 1." (explain disposeQuery (law (.sibling .yes)) ++ ((law (.sibling .yes)).forDisposition disposition).findings),
  row "SPOUSE" "Die betreuende Ehegattin ist für die beurteilte Vermögensangelegenheit bestellt. Die Befreiung von der Sperrvereinbarung wird im bestehenden Modul weiterverarbeitet." (explain blockQuery statutory ++ (statutory.forBlocking blocked).findings),
  row "REGISTERED-LIFE-PARTNER" "Die eingetragene Lebenspartnerschaft besteht. Eine anderweitige Bestimmung für diesen Fall ist nach Prüfung ausgeschlossen." (explain blockQuery (law (.registeredLifePartner .yes .no))),
  row "LIFE-PARTNER-SPECIAL-RULE-OPEN" "Die eingetragene Lebenspartnerschaft ist belegt. Ob eine einschlägige abweichende Bestimmung besteht, ist offen." (explain blockQuery (law (.registeredLifePartner .yes .unknown))),
  row "CARE-ASSOCIATION" "Bestellt ist ein anerkanntes und im Fall als Betreuer zuständiges Vereinsorgan." (explain blockQuery (law (.association .yes))),
  row "ASSOCIATION-CARETAKER" "Die bestellte Person ist rechtlich als Vereinsbetreuer eingeordnet." (explain accountsQuery (law (.associationCaretaker .yes))),
  row "CARE-AUTHORITY" "Die zuständige Betreuungsbehörde ist als Betreuerin bestellt." (explain blockQuery (law (.authority .yes))),
  row "AUTHORITY-CARETAKER" "Der bestellte Betreuer ist Behördenbetreuer in der konkret erfassten Angelegenheit." (explain disposeQuery (law (.authorityCaretaker .yes))),
  row "DEPOSITED-VALUABLE-DISPOSITION-EXCLUDED" "Die gesetzliche Befreiung betrifft die Verfügung über ein Recht oder Wertpapier. Beim konkreten Geschäft ist dagegen ein hinterlegter Wertgegenstand betroffen." (explain valuablesQuery statutory),
  row "PERSONAL-ORDER-WRITTEN" "Der bestellte Betreuer fällt nicht unter die Liste. Eine vor der wirksamen Bestellung schriftlich erklärte Verfügung und ein darauf bezogener wirksamer gerichtlicher Beschluss befreien ihn für die bezeichnete Pflicht." (explain blockQuery {absent with personalCourt := some personalized}),
  row "WRITTEN-WISH-ABANDONED" "Die betreute Person hält erkennbar nicht an ihrem früheren schriftlichen Befreiungswunsch fest." (explain blockQuery {absent with personalCourt := some abandoned}),
  row "DIRECTION-AFTER-APPOINTMENT" "Die schriftliche Verfügung wurde erst nach Wirksamwerden der Bestellung erklärt." (explain blockQuery {absent with personalCourt := some directionTooLate}),
  row "PERSONAL-WISH-WITHOUT-COURT-ORDER" "Der erhebliche schriftliche Wunsch liegt vor. Ein wirksamer Befreiungsbeschluss fehlt." (explain blockQuery {absent with personalCourt := some merelyPersonalWish}),
  row "STATUTORY-RELIEF-MUST-BE-WITHDRAWN" "Die gesetzliche Befreiung besteht fort, obwohl sie wegen einer konkret festgestellten Gefährdung aufzuheben ist." (explain blockQuery (law (.sibling .yes)) (some (actualDanger blockQuery))),
  row "STATUTORY-RELIEF-WITHDRAWN-FOR-ONE-DUTY" "Der wirksame Beschluss hebt die Befreiung für dieselbe Sperrvereinbarung auf. Die Befreiung für die Verfügung über ein Recht besteht fort." (explain blockQuery {absent with automatic := some afterWithdrawal}),
  row "ANNUAL-OVERVIEW" "Die jährliche Übersicht des nach § 1859 befreiten Betreuers geht für genau den berücksichtigten Zeitraum beim zuständigen Gericht ein." periodic.findings,
  row "FIVE-YEAR-OVERVIEW" "Ein wirksamer gerichtlicher Beschluss hat einen Abstand von 60 Monaten bestimmt. Die Vermögensübersicht wird fristgerecht eingereicht." extended.findings,
  row "MORE-THAN-FIVE-YEARS" "Der Beschluss benennt einen Abstand von 61 Monaten." beyondFive.findings,
  row "OVERVIEW-FILING-OPEN" "Die jährliche Vermögensübersicht ist geschuldet. Der Eingang ist ungeklärt." unknownSubmission.findings,
  row "SECTION-1860-WITHOUT-SECTION-1859-STATUS" "Es liegt eine gerichtliche Befreiung nach § 1860 vor. Eine Befreiung nach § 1859 für die geprüfte Angelegenheit besteht nicht." ordinaryCourtNo1859.findings,
  row "ASSETS-EXACTLY-6000" "Zwei berücksichtigte Positionen ergeben genau 6000 Euro. Ein Haus und ein Darlehen werden nicht angerechnet." (explain investQuery (courtDossier small) ++ ((courtDossier small).forAlternativeInvestment alternative).findings),
  row "NO-APPLICATION" "Der Betreuer hat ausdrücklich keinen Befreiungsantrag gestellt." (explain investQuery (courtDossier noApplication)),
  row "ASSETS-OVER-LIMIT" "Ein weiterer Eurocent erhöht das anrechenbare Vermögen über die Grenze. Der bestehende Befreiungsbeschluss ist nun aufzuheben." (explain investQuery (courtDossier thresholdRose)),
  row "ALREADY-OVER-LIMIT-FROM-KNOWN-ASSETS" "Die Liste ist noch nicht abgeschlossen. Allein der bekannte anrechenbare Teilwert liegt über der Wertgrenze." (explain investQuery (courtDossier {small with ground := .smallEstate knownEnough})),
  row "ASSET-LIST-INCOMPLETE" "Die Vermögensliste ist unvollständig. Ob die Grenze überschritten wird, ist offen." (explain investQuery (courtDossier incompleteAfterGrant)),
  row "COUNTED-ASSET-VALUE-UNKNOWN" "Der Wert eines weiteren anrechenbaren Kapitalanspruchs ist ungeklärt." (explain investQuery (courtDossier {small with ground := .smallEstate unknownCounted})),
  row "DUPLICATE-ASSET" "Die Vermögensaufstellung enthält dieselbe Position zweimal." (explain investQuery (courtDossier {small with ground := .smallEstate duplicate})),
  row "RISK-BARS-ORDER" "Eine erhebliche Gefahr für das Vermögen ist zu besorgen, die die betreute Person krankheitsbedingt nicht erkennen kann." (explain investQuery (courtDossier riskBlocks)),
  row "OUTDATED-RISK" "Der Gefährdungsbefund ist einem anderen Bewertungszeitpunkt zugeordnet." (explain investQuery (courtDossier staleRisk)),
  row "UNRELATED-RISK" "Die Gefährdungsprüfung betrifft nach Feststellung eine andere Befreiung." (explain investQuery (courtDossier dangerUnrelated)),
  row "JUDICIAL-RELIEF-WITHDRAWN" "Der Wert liegt über der Grenze. Der darauf bezogene Aufhebungsbeschluss ist wirksam geworden." (explain investQuery (courtDossier afterJudicialWithdrawal)),
  row "PROTECTIVE-PLANNING-OPERATION" "Der konkrete Kredit steht mit dem Betrieb eines Erwerbsgeschäfts in Zusammenhang. Die Befreiung wird in der §-1854-Prüfung angewandt." (explain creditQuery (courtDossier management) ++ ((courtDossier management).forOtherTransactions otherDeal).findings),
  row "PARTICULAR-MANAGEMENT-NECESSITY" "Besondere Gründe der Vermögensverwaltung erfordern den genau geprüften Befreiungsumfang." (explain creditQuery (courtDossier specialManagement)),
  row "CREDIT-RELIEF-DOES-NOT-COVER-SURETY" "Der gerichtliche Beschluss befreit von der Genehmigung der Kreditaufnahme. Die zugleich geprüfte Bürgschaft bleibt genehmigungsbedürftig." ((courtDossier management).forOtherTransactions withSurety).findings,
  row "APPLICATION-WITHDRAWN" "Der Betreuer nimmt den Antrag zurück. Der bestehende Befreiungsbeschluss muss aufgehoben werden." (explain creditQuery (courtDossier abandonedApplication)),
  row "APPLICATION-ALREADY-ADJUDICATED" "Über den Antrag ist bereits entschieden. Ein aufrechterhaltener laufender Antrag ist erledigt. Ein Widerruf wurde nicht erklärt." (explain creditQuery (courtDossier adjudicatedApplication)),
  row "APPLICATION-WITHDRAWAL-OPEN" "Der Antrag ist beschieden. Ob der Betreuer ihn später wirksam widerrufen hat, bleibt offen." (explain creditQuery (courtDossier withdrawalUnknown)),
  row "WITHDRAWAL-OF-DIFFERENT-APPLICATION" "Der dokumentierte Antragswiderruf wurde einer anderen Befreiungsentscheidung zugeordnet." (explain creditQuery (courtDossier withdrawalForeign)),
  row "ACTIVE-DEPOT-WITH-EXPERTISE" "Das konkret zugeordnete Depot erfordert häufige Wertpapiergeschäfte. Kapitalmarktkenntnisse und Erfahrung sind belegt." (explain depotQuery (courtDossier depot)),
  row "DEPOT-EXPERIENCE-ABSENT" "Der Betreuer hat ausreichende Kenntnisse. Ausreichende Erfahrung ist ausdrücklich ausgeschlossen." (explain depotQuery (courtDossier inexperienced)),
  row "DEPOT-EXPERTISE-OPEN" "Die Kenntnisse des Betreuers sind bei dokumentierter Erfahrung noch ungeklärt." (explain depotQuery (courtDossier missingDepotKnowledge)),
  row "DEPOT-NO-NEED-FOR-FREQUENT-TRANSACTIONS" "Häufige Geschäfte sind nicht mehr erforderlich. Die bestehende gerichtliche Befreiung muss aufgehoben werden." (explain depotQuery (courtDossier abandonedTrading))]

end Examples

def package : Package := ⟨"adult-care-relief", "Gesetzliche und gerichtliche Befreiungen nach §§ 1859–1860 BGB", Examples.cases⟩

end GermanLegalLean.BGB.AdultCareRelief
