import GermanLegalLean.Statutes.BGB.AdultCareTransactionApprovals
import GermanLegalLean.Statutes.BGB.AdultCareHousingAndContact

namespace GermanLegalLean.BGB.AdultCarePropertyAndEstateApprovals

open AdultCareAppointment (Area CaseEvent CaseRef)
open AdultCareDepositBlocking (verifiedAt)
open AdultCareDutiesAndWishes (Matter)
open AdultCareTransactionApprovals (ReviewedTransaction fact gap report)
open KinshipAndParentage (Event)

abbrev propertyId := "bgb.1850.1.property-and-vessel-approval"
abbrev landId := "bgb.1850.1.1.disposition-of-land-and-land-rights"
abbrev landClaimId := "bgb.1850.1.2.disposition-of-land-related-claim"
abbrev vesselsId := "bgb.1850.1.3.disposition-of-registered-vessel-or-title-claim"
abbrev giftUnitId := "bgb.1850.1.4.free-acquisition-of-condominium-or-unit"
abbrev promiseId := "bgb.1850.1.5.commitment-to-dispose-or-acquire-free-unit"
abbrev acquireAssetId := "bgb.1850.1.6.commitment-to-paid-asset-acquisition"
abbrev acquireClaimId := "bgb.1850.1.6.commitment-to-paid-transfer-claim-acquisition"
abbrev homePriorityId := "bgb.1833.3.1.4.land-disposition-tied-to-relinquishment"

inductive LandClaimKind where
  | transferLandTitle | createLandRight | transferLandRight | releaseLandRight
  deriving Repr

inductive VesselKind where
  | vessel | vesselUnderConstruction
  deriving Repr

inductive PropertyPosition where
  | land | rightInLand | residentialUnit | nonResidentialUnit
  | claimForLandPerformance (performance : LandClaimKind)
  | vessel (kind : VesselKind) (registered : Evidence)
  | claimForVesselTitle (kind : VesselKind) (registered : Evidence)
  | other | unknown | disputed
  deriving Repr

def PropertyPosition.missingOrOther (f : PropertyPosition) (source : String) : Guard :=
  match f with
  | .unknown => gap source "Gegenstand des Grundstücks- oder Schiffsgeschäfts ist rechtlich bestimmt"
  | .disputed => fact source "Gegenstand des Grundstücks- oder Schiffsgeschäfts ist streitig" .disputed
  | _ => .bottom

def PropertyPosition.landInterest (f : PropertyPosition) (source : String) : Guard :=
  match f with
  | .land | .rightInLand | .residentialUnit | .nonResidentialUnit => .top
  | _ => f.missingOrOther source

def PropertyPosition.landClaim (f : PropertyPosition) : Guard :=
  match f with
  | .claimForLandPerformance _ => .top
  | _ => f.missingOrOther landClaimId

def PropertyPosition.vesselOrTitleClaim (f : PropertyPosition) : Guard :=
  match f with
  | .vessel _ registered | .claimForVesselTitle _ registered =>
    fact vesselsId "Schiff oder Schiffsbauwerk ist im maßgeblichen Register eingetragen" registered
  | _ => f.missingOrOther vesselsId

def PropertyPosition.unit (f : PropertyPosition) : Guard :=
  match f with
  | .residentialUnit | .nonResidentialUnit => .top
  | _ => f.missingOrOther giftUnitId

def PropertyPosition.assetForPaidAcquisition (f : PropertyPosition) : Guard :=
  match f with
  | .vessel _ registered => fact acquireAssetId "Das zu erwerbende Schiff oder Schiffsbauwerk ist eingetragen" registered
  | _ => f.landInterest acquireAssetId

def PropertyPosition.transferClaimForPaidAcquisition (f : PropertyPosition) : Guard :=
  match f with
  | .claimForLandPerformance .transferLandTitle | .claimForLandPerformance .transferLandRight => .top
  | .claimForVesselTitle _ registered => fact acquireClaimId "Der Anspruch lautet auf das Eigentum am eingetragenen Schiff oder Schiffsbauwerk" registered
  | _ => f.missingOrOther acquireClaimId

inductive PropertyAction where
  | disposition
  | acquiresWithoutConsideration (reallyNoConsideration : Evidence)
  | promisesDisposition
  | promisesFreeAcquisition (reallyNoConsideration : Evidence)
  | promisesPaidAcquisition (considerationAgreed : Evidence)
  | other | unknown | disputed
  deriving Repr

inductive HousingPriority where
  | examined (deal : AdultCareHousingAndContact.Deal) (identicalLandAndHomeTransaction : Evidence)
  | absentAfterReview (noOwnHousingPriority : Evidence)
  | unknown | disputed
  deriving Repr

def HousingPriority.consistentExecution (d : AdultCareHousingAndContact.Deal) (t : ReviewedTransaction) : Guard :=
  match t.event with
  | .performed action =>
    let a := action.event
    let h := d.performed
    let sameEvent := !a.eventId.isEmpty && a.eventId == h.eventId &&
      a.docket == h.docket && a.person == h.person && a.actor == h.actor &&
      a.recipient == h.recipient && h.subject == d.reference.declaration
    match verifiedAt a, verifiedAt h with
    | some mainTime, some homeTime =>
      if sameEvent && mainTime != homeTime then
        fact landId "Für dieselbe belegte Verfügung nennen Grundstücksakte und Wohnraumakte verschiedene Vollzugszeitpunkte" .disputed
      else .top
    | _, _ => .top
  | _ => .top

def HousingPriority.applies (f : HousingPriority) (m : Matter) (t : ReviewedTransaction) : Guard :=
  match f with
  | .examined d link =>
    if d.kind == .disposesLandOrLandRight && d.reference.id == t.id && d.atAssessment == m.context.asOf &&
        d.matterAtAct.context == m.context && d.matterAtAct.question == m.question &&
        d.matterAtAct.office.order.reference == m.office.order.reference &&
        d.matterAtAct.office.order.holder == m.office.order.holder && d.matterAtAct.area == m.area && link == .yes then
      .all [fact homePriorityId "Die Wohnraumprüfung betrifft dieselbe Grundstücksverfügung" link,
        d.requiresApproval, consistentExecution d t]
    else fact landId "§ 1833 ist gerade für die betrachtete Grundstücksverfügung geprüft" (if link == .disputed then .disputed else .unknown)
  | .absentAfterReview .yes => fact landId "Die konkrete Verfügung bedarf schon wegen der Aufgabe eigenen Wohnraums einer Genehmigung" .no
  | .absentAfterReview .disputed | .disputed => fact landId "Vorrang des Genehmigungstatbestands für selbst genutzten Wohnraum ist streitig" .disputed
  | _ => gap landId "Vorrang des Genehmigungstatbestands für selbst genutzten Wohnraum ist geprüft"

structure PropertyReview where
  matter : Matter
  transaction : ReviewedTransaction
  position : PropertyPosition
  action : PropertyAction
  housingPriority : HousingPriority := .unknown
  classifiedAssetForThisTransaction : Evidence := .unknown
  deriving Repr

structure ApprovalReason where
  tag : String
  source : String
  description : String
  condition : Guard

private def required (src : String) (guard : Guard) : ApprovalReason :=
  ⟨src, src, "Die konkret bezeichnete Handlung bedarf nach dieser Vorschrift der Genehmigung des Betreuungsgerichts.", guard⟩

def PropertyReview.scope (f : PropertyReview) : Guard := .all [f.transaction.scoped f.matter propertyId,
  fact propertyId "Art und Identität des maßgeblichen Grundstücks, Rechts, Schiffes oder Anspruchs sind für dieses Geschäft qualifiziert"
    f.classifiedAssetForThisTransaction]

def PropertyReview.reasons (f : PropertyReview) : List ApprovalReason :=
  let p := f.position
  match f.action with
  | .disposition =>
    [required landId (.all [p.landInterest landId, .deny (f.housingPriority.applies f.matter f.transaction)]),
     required landClaimId p.landClaim, required vesselsId p.vesselOrTitleClaim]
  | .acquiresWithoutConsideration free => [required giftUnitId (.all [p.unit,
      fact giftUnitId "Der Erwerb von Wohnungs- oder Teileigentum erfolgt unentgeltlich" free])]
  | .promisesDisposition => [required promiseId (.any [p.landInterest promiseId, p.landClaim, p.vesselOrTitleClaim])]
  | .promisesFreeAcquisition free => [required promiseId (.all [p.unit,
      fact promiseId "Die eingegangene Verpflichtung dient dem unentgeltlichen Erwerb von Wohnungs- oder Teileigentum" free])]
  | .promisesPaidAcquisition paid =>
    let fee := fact acquireAssetId "Ein entgeltlicher Erwerb ist Inhalt der Verpflichtung" paid
    [required acquireAssetId (.all [p.assetForPaidAcquisition, fee]),
     required acquireClaimId (.all [p.transferClaimForPaidAcquisition, fee])]
  | .other => [required propertyId .bottom]
  | .unknown => [required propertyId (gap propertyId "Art des Grundstücks- oder Schiffsgeschäfts steht fest")]
  | .disputed => [required propertyId (fact propertyId "Art des Grundstücks- oder Schiffsgeschäfts ist streitig" .disputed)]

def PropertyReview.approvalRequired (f : PropertyReview) : Guard := .all [f.scope, .any (f.reasons.map (·.condition))]

def PropertyReview.priorHousingRequirement (f : PropertyReview) : Guard :=
  match f.action with
  | .disposition => .all [f.scope, f.position.landInterest landId, f.housingPriority.applies f.matter f.transaction]
  | _ => .bottom

def PropertyReview.findings (f : PropertyReview) : List (Branch String) :=
  let emit := report "adult-care-property-approvals" f.transaction.id
  let timing := f.transaction.event.timeFor f.matter
  [emit "required" [propertyId] "Für das konkret bezeichnete Geschäft verlangt § 1850 eine gerichtliche Genehmigung." f.approvalRequired timing] ++
  f.reasons.map (fun reason => emit reason.tag [reason.source] reason.description (.all [f.scope, reason.condition]) timing) ++
  match f.action with
  | .disposition => [emit "housing-priority" [landId, homePriorityId]
      "Für die Verfügung ist wegen der Aufgabe eigenen Wohnraums bereits die Genehmigung nach § 1833 erforderlich." f.priorHousingRequirement timing]
  | _ => []

abbrev inheritanceId := "bgb.1851.1.inheritance-transaction-approval"
abbrev disclaimId := "bgb.1851.1.1.disclaim-inheritance-or-legacy"
abbrev waiveId := "bgb.1851.1.1.waive-assertion-of-legacy-or-compulsory-share"
abbrev settlementId := "bgb.1851.1.1.inheritance-division-agreement"
abbrev commitmentId := "bgb.1851.1.2.commitment-to-dispose-of-inheritance-or-future-share"
abbrev disposeShareId := "bgb.1851.1.3.dispose-of-inheritance-share"
abbrev leaveCommunityId := "bgb.1851.1.3.exit-community-of-heirs-by-agreement"
abbrev challengeId := "bgb.1851.1.4.challenge-inheritance-contract-for-incapable-testator"
abbrev annulId := "bgb.1851.1.5.contractual-annulment-of-inheritance-contract"
abbrev consentId := "bgb.1851.1.6.consent-to-testamentary-annulment"
abbrev jointWillId := "bgb.1851.1.7.annulment-by-joint-will"
abbrev retrievalId := "bgb.1851.1.8.withdraw-contract-from-official-or-notarial-custody"
abbrev waiverContractId := "bgb.1851.1.9.make-or-annul-heir-or-compulsory-share-waiver-contract"
abbrev grantWaiverId := "bgb.1851.1.9.make-testamentary-grant-waiver-contract"

inductive DisclaimerObject where
  | inheritance | legacy
  deriving Repr

inductive AccruedBenefit where
  | legacy | compulsoryShare
  deriving Repr

inductive FutureTransferObject where
  | accruedInheritance | futureStatutoryShare | futureCompulsoryShare
  deriving Repr

inductive RevocationExtent where
  | wholeContract | individualContractualDisposition
  deriving Repr

inductive TestamentaryClause where
  | legacy | charge | choiceOfLaw
  deriving Repr

inductive QualifyingCouple where
  | spouses | registeredLifePartners | other | unknown | disputed
  deriving Repr

inductive CustodyOfContract where
  | publicOffice | notary | privateCustody | unknown | disputed
  deriving Repr

inductive HeirWaiverKind where
  | statutoryInheritance | compulsoryShare
  deriving Repr

inductive AgreementChange where
  | make | rescind
  deriving Repr

inductive SuccessionAction where
  | disclaimer (object : DisclaimerObject) (actuallyAvailable : Evidence)
  | waiverOfAssertion (benefit : AccruedBenefit) (hasAccrued : Evidence)
  | divisionAgreement (partiesAndEstateMatch : Evidence)
  | commitmentToDispose (object : FutureTransferObject) (matchesHereditaryPosition : Evidence)
  | disposeOfShare (shareOfResident : Evidence)
  | exitCommunity (legallyEndsThisMembership : Evidence)
  | challengeContract (residentIsTestator : Evidence) (incapableAtAct : Evidence) (challengeUnder2282 : Evidence)
  | annulByContract (extent : RevocationExtent) (agreementWithTestator : Evidence) (participantsStillAlive : Evidence)
      (personalActionOfTestator : Evidence)
  | consentToAnnulment (clause : TestamentaryClause) (testatorRevokesInWill : Evidence) (residentOtherContractingParty : Evidence)
  | annulByJointWill (couple : QualifyingCouple) (contractBetweenThem : Evidence) (revocationByTheirJointWill : Evidence)
      (caretakerHasPermittedRole : Evidence)
  | withdrawFromCustody (custody : CustodyOfContract) (onlyMortisCausa : Evidence) (allContractingParties : Evidence)
      (testatorActsPersonally : Evidence)
  | heirWaiverContract (kind : HeirWaiverKind) (change : AgreementChange) (contractInScope : Evidence)
  | testamentaryGrantWaiver (agreedWithTestator : Evidence) (grantByWillOrContract : Evidence)
  | other | unknown | disputed
  deriving Repr

def QualifyingCouple.eligible (f : QualifyingCouple) : Guard :=
  match f with
  | .spouses | .registeredLifePartners => .top
  | .other => .bottom
  | .unknown => gap jointWillId "Ehe oder Lebenspartnerschaft der betroffenen Vertragsparteien ist bestimmt"
  | .disputed => fact jointWillId "Ehe oder Lebenspartnerschaft der Vertragsparteien ist streitig" .disputed

def CustodyOfContract.eligible (f : CustodyOfContract) : Guard :=
  match f with
  | .publicOffice | .notary => .top
  | .privateCustody => .bottom
  | .unknown => gap retrievalId "Amtliche oder notarielle Verwahrung ist festgestellt"
  | .disputed => fact retrievalId "Rechtlich erhebliche amtliche oder notarielle Verwahrung ist streitig" .disputed

def SuccessionAction.reason (f : SuccessionAction) : ApprovalReason :=
  match f with
  | .disclaimer _ available => required disclaimId (fact disclaimId "Die konkret ausgeschlagene Erbschaft oder das Vermächtnis ist der betreuten Person eröffnet" available)
  | .waiverOfAssertion _ accrued => required waiveId (fact waiveId "Das Vermächtnis oder der Pflichtteilsanspruch, dessen Geltendmachung aufgegeben wird, ist entstanden" accrued)
  | .divisionAgreement estate => required settlementId (fact settlementId "Der Vertrag betrifft die Auseinandersetzung der genau bezeichneten Erbschaft unter Beteiligung der betreuten Person" estate)
  | .commitmentToDispose _ position => required commitmentId (fact commitmentId "Die Verpflichtung hat gerade die bezeichnete angefallene Erbschaft oder die künftige Rechtsposition der betreuten Person zum Gegenstand" position)
  | .disposeOfShare own => required disposeShareId (fact disposeShareId "Der konkrete Anteil an der Erbschaft steht der betreuten Person zu" own)
  | .exitCommunity ends => required leaveCommunityId (fact leaveCommunityId "Die Vereinbarung führt zum Ausscheiden der betreuten Person aus gerade dieser Erbengemeinschaft" ends)
  | .challengeContract testator incapable contest => required challengeId (.all [
      fact challengeId "Die betreute Person ist Erblasser dieses Erbvertrags" testator,
      fact challengeId "Die betreute Person ist bei der Anfechtung geschäftsunfähig" incapable,
      fact challengeId "Der Betreuer nimmt die zugeordnete Anfechtung gemäß § 2282 Absatz 2 vor" contest])
  | .annulByContract _ withTestator alive personal => required annulId (.all [
      fact annulId "Der Aufhebungsvertrag wird mit dem Erblasser als Partei desselben Erbvertrags geschlossen" withTestator,
      fact annulId "Die Parteien des Erbvertrags leben noch" alive,
      fact annulId "Der Erblasser nimmt den Abschluss des Aufhebungsvertrags persönlich vor" personal])
  | .consentToAnnulment _ will otherParty => required consentId (.all [
      fact consentId "Eine zulässige vertragsmäßige Anordnung soll vom Erblasser testamentarisch aufgehoben werden" will,
      fact consentId "Die betreute Person war der andere Vertragschließende" otherParty])
  | .annulByJointWill couple between joint permitted => required jointWillId (.all [couple.eligible,
      fact jointWillId "Der aufzuhebende Erbvertrag besteht zwischen genau diesen Ehegatten oder Lebenspartnern" between,
      fact jointWillId "Die Aufhebung erfolgt im persönlichen gemeinschaftlichen Testament des Paares" joint,
      fact jointWillId "Die konkrete Beteiligung des Betreuers ist mit der persönlichen Testamentserrichtung vereinbar" permitted])
  | .withdrawFromCustody custody onlyMortis allParties personally => required retrievalId (.all [custody.eligible,
      fact retrievalId "Der Erbvertrag wurde mit dem Erblasser geschlossen und enthält ausschließlich Verfügungen von Todes wegen" onlyMortis,
      fact retrievalId "Die Rückgabe erfolgt an alle noch lebenden Vertragsschließenden gemeinschaftlich" allParties,
      fact retrievalId "Der Erblasser handelt im Sinne von § 2300 Absatz 2 persönlich" personally])
  | .heirWaiverContract _ _ contract => required waiverContractId
      (fact waiverContractId "Der Abschluss oder die Aufhebung betrifft genau einen Erb- oder Pflichtteilsverzichtsvertrag nach §§ 2346, 2351" contract)
  | .testamentaryGrantWaiver agreement grant => required grantWaiverId (.all [
      fact grantWaiverId "Der Zuwendungsverzicht wird durch einen Vertrag mit dem Erblasser erklärt" agreement,
      fact grantWaiverId "Der Verzicht betrifft eine Zuwendung der von § 2352 erfassten Art" grant])
  | .other => required inheritanceId .bottom
  | .unknown => required inheritanceId (gap inheritanceId "Art und Rechtsgegenstand des erbrechtlichen Geschäfts sind festgestellt")
  | .disputed => required inheritanceId (fact inheritanceId "Art des erbrechtlichen Geschäfts ist streitig" .disputed)

structure SuccessionReview where
  matter : Matter
  transaction : ReviewedTransaction
  instrument : String
  action : SuccessionAction
  objectAndTransactionLinked : Evidence := .unknown
  deriving Repr

def SuccessionReview.approvalRequired (f : SuccessionReview) : Guard :=
  let reason := f.action.reason
  .all [f.transaction.scoped f.matter inheritanceId, .check "Erbschaft, Rechtsposition oder erbrechtliche Urkunde sind bezeichnet" !f.instrument.isEmpty,
    fact reason.source "Der beurteilte Gegenstand gehört genau zu dem vom Betreuer vertretenen Geschäft" f.objectAndTransactionLinked,
    reason.condition]

def SuccessionReview.findings (f : SuccessionReview) : List (Branch String) :=
  let reason := f.action.reason
  let sources := if reason.source == inheritanceId then [inheritanceId] else [inheritanceId, reason.source]
  [report "adult-care-estate-approvals" f.transaction.id reason.tag sources reason.description f.approvalRequired
      (f.transaction.event.timeFor f.matter)]

namespace Examples

private def ctx : CaseRef := ⟨"AG M · XVII 321", "Toni Fern", 83⟩
private def court := "Betreuungsgericht M"
private def caretaker := "Leni Kaya"
private def area : Area := .ordinary "Vermögens- und Wohnungsangelegenheiten"
private def event (id actor recipient subject : String) (time : Tick) : CaseEvent :=
  ⟨ctx.docket, ctx.person, id, actor, recipient, subject, Event.known time, .yes⟩
private def matter (question : String) : Matter :=
  let order : AdultCareAppointment.CourtOrder := {
    context := ctx, court := court, holder := caretaker, reference := "BESTELLUNG M321",
    issued := event "ERLASS M321" court "Akte" "BESTELLUNG M321" 12, appointsThisHolderInThisCase := .yes,
    notice := .ordinary (event "BEKANNTGABE M321" court caretaker "BESTELLUNG M321" 17) }
  let office : AdultCareAppointment.Scope.Facts := {
    order := order, assignments := [⟨area, .yes, .no⟩], completeAssignmentList := .yes,
    effectBasis := .ordinary ⟨{ ctx with asOf := 12 }, court, order.reference, order.issued.eventId, some 54, .yes⟩,
    stillOperativeInThisCase := .yes }
  ⟨office, area, question, "", .yes⟩

private def property (id : String) (position : PropertyPosition) (action : PropertyAction) : PropertyReview :=
  ⟨matter id, ⟨id, .planned .yes, .yes⟩, position, action, .absentAfterReview .yes, .yes⟩
private def sale := property "Übereignung Flurstück S5" .land .disposition
private def keepHome : AdultCareHousingAndContact.HousingRef := ⟨ctx.docket, ctx.person, "Wohnung am Markt", sale.matter.question⟩
private def homeDeal : AdultCareHousingAndContact.Deal := {
  status := ⟨keepHome, ctx.asOf, .yes, .yes, .yes⟩,
  matterAtAct := sale.matter, reference := ⟨keepHome, sale.transaction.id, "AUFLASSUNG", "Erwerberin Rita", ctx.asOf⟩,
  kind := .disposesLandOrLandRight, legalForm := .contract, atAssessment := ctx.asOf,
  legalClassificationVerified := .yes, affectsExactlyThisHome := .yes, disposesOfLandOrLandRightFound := .yes }
private def saleEndsHousing := { sale with housingPriority := .examined homeDeal .yes }
private def otherHomeEvidence := { sale with housingPriority := .examined { homeDeal with
  reference := {homeDeal.reference with id := "Verfügung anderes Grundstück"} } .yes }
private def noEndOfHousing := { sale with housingPriority := .examined { homeDeal with
  status := {homeDeal.status with involvesRelinquishingOwnHousing := .no} } .yes }
private def actualDealing := event "VOLLZUG S5" caretaker homeDeal.reference.counterparty sale.matter.question ctx.asOf
private def performedSale : PropertyReview := { sale with
  transaction := { sale.transaction with event := .performed ⟨actualDealing,sale.transaction.id⟩ } }
private def matchingHousingExecution := { performedSale with housingPriority := .examined {homeDeal with
  performed := {actualDealing with subject := homeDeal.reference.declaration}} .yes }
private def conflictingHousingExecution := { performedSale with housingPriority := .examined {homeDeal with
  performed := {actualDealing with subject := homeDeal.reference.declaration, event := Event.known 76}} .yes }
private def housingWithoutSecondExecution := { performedSale with housingPriority := .examined homeDeal .yes }
private def landSecurity := property "Übertragung der Grundschuld R3" .rightInLand .disposition
private def landClaim := property "Abtretung Anspruch auf Aufhebung Grundschuld"
  (.claimForLandPerformance .releaseLandRight) .disposition
private def freeClaim := property "Entgeltlicher Erwerb Anspruch auf Aufhebung Grundschuld"
  (.claimForLandPerformance .releaseLandRight) (.promisesPaidAcquisition .yes)
private def landAcquisitionClaim := property "Entgeltliches Versprechen zum Erwerb des Auflassungsanspruchs"
  (.claimForLandPerformance .transferLandTitle) (.promisesPaidAcquisition .yes)
private def registeredVessel := property "Übereignung registriertes Schiff Z8" (.vessel .vessel .yes) .disposition
private def unregisteredVessel := { registeredVessel with position := .vessel .vessel .no }
private def vesselClaim := property "Abtretung Anspruch auf Schiffsbauwerk K5"
  (.claimForVesselTitle .vesselUnderConstruction .yes) .disposition
private def vesselRegistrationUnknown := { vesselClaim with position := .claimForVesselTitle .vesselUnderConstruction .unknown }
private def promisedVesselClaim := { vesselClaim with action := .promisesPaidAcquisition .yes }
private def giftedUnit := property "Schenkung der Wohnung W13" .residentialUnit (.acquiresWithoutConsideration .yes)
private def giftedUnitPromise := property "Verpflichtung zum unentgeltlichen Erwerb von Teileigentum R15" .nonResidentialUnit (.promisesFreeAcquisition .yes)
private def giftedLand := property "Schenkung einer landwirtschaftlichen Fläche" .land (.acquiresWithoutConsideration .yes)
private def promisedLand := property "Kaufvertrag als Verkäufer des Flurstücks X3" .land .promisesDisposition
private def purchasedLand := property "Kaufvertrag zum Erwerb des Flurstücks G2" .land (.promisesPaidAcquisition .yes)

private def estate (id : String) (action : SuccessionAction) : SuccessionReview :=
  ⟨matter id, ⟨id, .planned .yes, .yes⟩, "Erbakte E71", action, .yes⟩

private def inheritanceDisclaimer := estate "Ausschlagung Erbschaft" (.disclaimer .inheritance .yes)
private def legacyDisclaimer := estate "Ausschlagung Vermächtnis" (.disclaimer .legacy .yes)
private def legacyWaiver := estate "Aufgabe der Geltendmachung Vermächtnis" (.waiverOfAssertion .legacy .yes)
private def accruedCompulsoryShare := estate "Verzicht auf Geltendmachung Pflichtteil" (.waiverOfAssertion .compulsoryShare .yes)
private def uncertainCompulsoryShare := { accruedCompulsoryShare with action := .waiverOfAssertion .compulsoryShare .unknown }
private def divisionAgreement := estate "Vertrag zur Auseinandersetzung der Erbschaft" (.divisionAgreement .yes)
private def accruedTransferCommitment := estate "Verpflichtung Abtretung der angefallenen Erbschaft" (.commitmentToDispose .accruedInheritance .yes)
private def futureInheritance := estate "Verpflichtung zur Übertragung des künftigen gesetzlichen Erbteils" (.commitmentToDispose .futureStatutoryShare .yes)
private def futureCompulsoryShare := estate "Verpflichtung zur Übertragung des künftigen Pflichtteils" (.commitmentToDispose .futureCompulsoryShare .yes)
private def disposeOfShares := estate "Übertragung des Erbanteils" (.disposeOfShare .yes)
private def disposeOfOtherShares := { disposeOfShares with action := .disposeOfShare .no }
private def exit := estate "Ausscheiden aus der Erbengemeinschaft" (.exitCommunity .yes)
private def contest := estate "Anfechtung des Erbvertrags" (.challengeContract .yes .yes .yes)
private def capableContest := { contest with action := .challengeContract .yes .no .yes }
private def unknownCapacity := { contest with action := .challengeContract .yes .unknown .yes }
private def annul := estate "Aufhebungsvertrag für den Erbvertrag" (.annulByContract .wholeContract .yes .yes .yes)
private def annulSelectedPart := estate "Aufhebungsvertrag für einzelne Anordnung" (.annulByContract .individualContractualDisposition .yes .yes .yes)
private def annulInsteadOfTestator := { annul with action := .annulByContract .wholeContract .yes .yes .no }
private def consentToLegacy := estate "Zustimmung zur Aufhebung des Vermächtnisses" (.consentToAnnulment .legacy .yes .yes)
private def consentToCharge := estate "Zustimmung zur Aufhebung der Auflage" (.consentToAnnulment .charge .yes .yes)
private def consentToChoice := estate "Zustimmung zur Aufhebung der Rechtswahl" (.consentToAnnulment .choiceOfLaw .yes .yes)
private def joint := estate "Betreuerbeteiligung bei gemeinschaftlichem Testament" (.annulByJointWill .spouses .yes .yes .yes)
private def jointPartners := { joint with action := .annulByJointWill .registeredLifePartners .yes .yes .yes }
private def jointUnauthorized := { joint with action := .annulByJointWill .spouses .yes .no .no }
private def jointRoleUnconfirmed := { joint with action := .annulByJointWill .spouses .yes .yes .unknown }
private def unqualifiedCouple := { joint with action := .annulByJointWill .other .yes .yes .yes }
private def retrieve := estate "Rücknahme des notariell verwahrten Vertrags" (.withdrawFromCustody .notary .yes .yes .yes)
private def retrievePublic := { retrieve with action := .withdrawFromCustody .publicOffice .yes .yes .yes }
private def retrieveLivingClause := { retrieve with action := .withdrawFromCustody .notary .no .yes .yes }
private def retrieveOneParty := { retrieve with action := .withdrawFromCustody .notary .yes .no .yes }
private def retrievePrivate := { retrieve with action := .withdrawFromCustody .privateCustody .yes .yes .yes }
private def waiveInheritance := estate "Abschluss Erbverzicht" (.heirWaiverContract .statutoryInheritance .make .yes)
private def rescindInheritanceWaiver := estate "Aufhebung Erbverzicht" (.heirWaiverContract .statutoryInheritance .rescind .yes)
private def waiveCompulsoryShare := estate "Abschluss Pflichtteilsverzicht" (.heirWaiverContract .compulsoryShare .make .yes)
private def rescindCompulsoryShareWaiver := estate "Aufhebung Pflichtteilsverzicht" (.heirWaiverContract .compulsoryShare .rescind .yes)
private def waiveGrant := estate "Abschluss Zuwendungsverzicht" (.testamentaryGrantWaiver .yes .yes)
private def waiveWithoutTestator := { waiveGrant with action := .testamentaryGrantWaiver .no .yes }

private def yes (g : Guard) : Prop := g.established = true
private def no (g : Guard) : Prop := g.established false = true
private def openBy (g : Guard) : Prop := g.established = false ∧ g.established false = false
private instance (g : Guard) : Decidable (yes g) := inferInstanceAs (Decidable (g.established = true))
private instance (g : Guard) : Decidable (no g) := inferInstanceAs (Decidable (g.established false = true))
private instance (g : Guard) : Decidable (openBy g) := inferInstanceAs (Decidable (g.established = false ∧ g.established false = false))

theorem own_home_priority_keeps_the_other_approval_requirement_visible :
    yes sale.approvalRequired ∧ no saleEndsHousing.approvalRequired ∧ yes saleEndsHousing.priorHousingRequirement ∧
    openBy otherHomeEvidence.approvalRequired ∧ yes noEndOfHousing.approvalRequired ∧ yes landSecurity.approvalRequired := by decide

theorem inconsistent_execution_times_keep_housing_priority_open :
    yes matchingHousingExecution.priorHousingRequirement ∧ yes housingWithoutSecondExecution.priorHousingRequirement ∧
    openBy conflictingHousingExecution.priorHousingRequirement ∧ openBy conflictingHousingExecution.approvalRequired ∧
    conflictingHousingExecution.priorHousingRequirement.gaps.any (·.evidence == .disputed) = true := by decide

theorem vessel_registration_and_exact_property_claim_are_material :
    yes landClaim.approvalRequired ∧ no freeClaim.approvalRequired ∧ yes landAcquisitionClaim.approvalRequired ∧
    yes registeredVessel.approvalRequired ∧ no unregisteredVessel.approvalRequired ∧ yes vesselClaim.approvalRequired ∧
    openBy vesselRegistrationUnknown.approvalRequired ∧ yes promisedVesselClaim.approvalRequired := by decide

theorem free_unit_and_commitments_keep_distinct_scope :
    yes giftedUnit.approvalRequired ∧ no giftedLand.approvalRequired ∧ yes giftedUnitPromise.approvalRequired ∧
    yes promisedLand.approvalRequired ∧ yes purchasedLand.approvalRequired := by decide

theorem inheritance_rights_depend_on_the_identified_operation_and_position :
    yes inheritanceDisclaimer.approvalRequired ∧ yes legacyDisclaimer.approvalRequired ∧
    yes legacyWaiver.approvalRequired ∧ yes accruedCompulsoryShare.approvalRequired ∧ openBy uncertainCompulsoryShare.approvalRequired ∧
    yes divisionAgreement.approvalRequired ∧ yes accruedTransferCommitment.approvalRequired ∧ yes futureInheritance.approvalRequired ∧
    yes futureCompulsoryShare.approvalRequired ∧ yes disposeOfShares.approvalRequired ∧ no disposeOfOtherShares.approvalRequired ∧ yes exit.approvalRequired := by decide

theorem testamentary_contract_routes_preserve_capacity_personal_roles_and_custody :
    yes contest.approvalRequired ∧ no capableContest.approvalRequired ∧ openBy unknownCapacity.approvalRequired ∧
    yes annul.approvalRequired ∧ yes annulSelectedPart.approvalRequired ∧ no annulInsteadOfTestator.approvalRequired ∧
    yes consentToLegacy.approvalRequired ∧ yes consentToCharge.approvalRequired ∧ yes consentToChoice.approvalRequired ∧
    yes joint.approvalRequired ∧ yes jointPartners.approvalRequired ∧ no jointUnauthorized.approvalRequired ∧
    openBy jointRoleUnconfirmed.approvalRequired ∧ no unqualifiedCouple.approvalRequired ∧ yes retrieve.approvalRequired ∧
    yes retrievePublic.approvalRequired ∧ no retrieveLivingClause.approvalRequired ∧ no retrieveOneParty.approvalRequired ∧ no retrievePrivate.approvalRequired := by decide

theorem statutory_compulsory_share_and_grant_waivers_preserve_distinct_contracts :
    yes waiveInheritance.approvalRequired ∧ yes rescindInheritanceWaiver.approvalRequired ∧
    yes waiveCompulsoryShare.approvalRequired ∧ yes rescindCompulsoryShareWaiver.approvalRequired ∧
    yes waiveGrant.approvalRequired ∧ no waiveWithoutTestator.approvalRequired := by decide

private def row (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"GENEHMIGUNG-SACH-ERBRECHT-" ++ id, description, findings, some ctx.asOf, [], []⟩

def cases : List PackageCase := [
  row "LAND-SALE" "Der Betreuer verfügt über ein Grundstück. Eine Aufgabe selbst genutzten Wohnraums ist ausgeschlossen." sale.findings,
  row "OWN-HOME-PRIORITY" "Genau die Grundstücksverfügung ist mit der Aufgabe der selbst genutzten Wohnung verbunden." saleEndsHousing.findings,
  row "HOUSING-REVIEW-FOR-OTHER-TRANSACTION" "Die Wohnraumprüfung gehört zu einer anderen Grundstücksverfügung." otherHomeEvidence.findings,
  row "OWN-HOME-REMAINS" "Die genutzte Wohnung ist derselben Verfügung zugeordnet. Ihre Aufgabe ist ausdrücklich verneint." noEndOfHousing.findings,
  row "SAME-HOUSING-EXECUTION" "Grundstücksakte und Wohnraumakte belegen dieselbe Verfügung zu demselben Vollzugszeitpunkt." matchingHousingExecution.findings,
  row "CONFLICTING-HOUSING-EXECUTION-TIMES" "Grundstücksakte und Wohnraumakte belegen dieselbe Verfügung. Die Vollzugszeiten widersprechen sich." conflictingHousingExecution.findings,
  row "SINGLE-EXECUTION-RECORD" "Die Grundstücksakte belegt den Vollzug. Die genau zugeordnete Wohnraumprüfung enthält keine zweite Vollzugsfeststellung." housingWithoutSecondExecution.findings,
  row "LAND-SECURITY-TRANSFERRED" "Eine Grundschuld soll übertragen werden." landSecurity.findings,
  row "ASSIGN-RELEASE-CLAIM" "Der Betreuer tritt den Anspruch auf Befreiung eines Grundstücks von einem Recht ab." landClaim.findings,
  row "PAID-ACQUISITION-OF-RELEASE-CLAIM" "Der Vertrag verpflichtet die betreute Person zum entgeltlichen Erwerb eines Anspruchs auf Befreiung eines Grundstücks von einem Recht." freeClaim.findings,
  row "PAID-ACQUISITION-OF-TITLE-CLAIM" "Der Vertrag verpflichtet zum entgeltlichen Erwerb einer Forderung auf Übertragung des Grundstückseigentums." landAcquisitionClaim.findings,
  row "REGISTERED-VESSEL" "Der Betreuer verfügt über ein im Schiffsregister eingetragenes Schiff." registeredVessel.findings,
  row "UNREGISTERED-VESSEL" "Das konkret veräußerte Schiff ist nicht im Schiffsregister eingetragen." unregisteredVessel.findings,
  row "REGISTERED-BUILD-TITLE-CLAIM" "Der Betreuer verfügt über einen Anspruch auf Übertragung des Eigentums an einem eingetragenen Schiffsbauwerk." vesselClaim.findings,
  row "BUILD-REGISTRATION-UNKNOWN" "Die für den Anspruch maßgebliche Registereintragung des Schiffsbauwerks ist offen." vesselRegistrationUnknown.findings,
  row "PROMISE-TO-BUY-BUILD-CLAIM" "Der Betreuer verpflichtet die betreute Person zum entgeltlichen Erwerb des Anspruchs auf ein eingetragenes Schiffsbauwerk." promisedVesselClaim.findings,
  row "FREE-CONDOMINIUM" "Die betreute Person erwirbt Wohnungseigentum unentgeltlich." giftedUnit.findings,
  row "FREE-LAND" "Die betreute Person erwirbt ein gewöhnliches unbebautes Grundstück unentgeltlich." giftedLand.findings,
  row "PROMISE-FREE-UNIT" "Die betreute Person verpflichtet sich zum unentgeltlichen Erwerb von Teileigentum." giftedUnitPromise.findings,
  row "PROMISE-TO-DISPOSE-LAND" "Der Betreuer verpflichtet die betreute Person als Verkäuferin zur Übereignung des Grundstücks." promisedLand.findings,
  row "PAID-LAND-ACQUISITION" "Der Vertrag verpflichtet zum entgeltlichen Grundstückserwerb." purchasedLand.findings,
  row "DISCLAIM-INHERITANCE" "Der Betreuer erklärt die Ausschlagung der Erbschaft der betreuten Person." inheritanceDisclaimer.findings,
  row "DISCLAIM-LEGACY" "Der Betreuer erklärt die Ausschlagung des Vermächtnisses." legacyDisclaimer.findings,
  row "WAIVE-LEGACY-ASSERTION" "Der Betreuer verzichtet auf die Geltendmachung des angefallenen Vermächtnisses." legacyWaiver.findings,
  row "WAIVE-ACCRUED-SHARE-ASSERTION" "Der entstandene Pflichtteilsanspruch soll nicht mehr geltend gemacht werden." accruedCompulsoryShare.findings,
  row "ACCRUAL-OF-SHARE-UNKNOWN" "Ob der Pflichtteilsanspruch bereits entstanden ist, ist offen." uncertainCompulsoryShare.findings,
  row "DIVISION-CONTRACT" "Der Betreuer schließt einen Vertrag zur Auseinandersetzung der betroffenen Erbschaft." divisionAgreement.findings,
  row "COMMITMENT-TO-TRANSFER-ACCRUED-INHERITANCE" "Der Betreuer verpflichtet die betreute Person zur Übertragung einer ihr angefallenen Erbschaft." accruedTransferCommitment.findings,
  row "COMMITMENT-TO-TRANSFER-FUTURE-INHERITANCE" "Der Vertrag verpflichtet die betreute Person zur Verfügung über ihren künftigen gesetzlichen Erbteil." futureInheritance.findings,
  row "COMMITMENT-TO-TRANSFER-FUTURE-COMPULSORY-SHARE" "Der Vertrag verpflichtet die betreute Person zur Verfügung über ihren künftigen Pflichtteil." futureCompulsoryShare.findings,
  row "DISPOSE-OF-OWN-SHARE" "Der Betreuer verfügt über den der betreuten Person zustehenden Erbanteil." disposeOfShares.findings,
  row "DISPOSE-OF-OTHER-SHARE" "Der beurteilte Anteil gehört einer anderen Person." disposeOfOtherShares.findings,
  row "LEAVE-COMMUNITY-OF-HEIRS" "Eine Vereinbarung beendet die Mitgliedschaft der betreuten Person in der Erbengemeinschaft." exit.findings,
  row "CHALLENGE-FOR-INCAPABLE-TESTATOR" "Der Betreuer ficht den Erbvertrag für den zur Anfechtungszeit geschäftsunfähigen Erblasser an." contest.findings,
  row "CAPABLE-TESTATOR" "Die betreute Person ist Erblasser und nach der Fallprüfung geschäftsfähig." capableContest.findings,
  row "CAPACITY-AT-CHALLENGE-UNKNOWN" "Ob der Erblasser bei der Anfechtung geschäftsunfähig war, ist ungeklärt." unknownCapacity.findings,
  row "ANNUL-WHOLE-CONTRACT" "Der Betreuer des anderen Vertragsschließenden schließt mit dem persönlich handelnden Erblasser den Aufhebungsvertrag." annul.findings,
  row "ANNUL-ONE-DISPOSITION" "Der Aufhebungsvertrag betrifft nur eine vertragsmäßige Anordnung." annulSelectedPart.findings,
  row "ANNUL-WITHOUT-TESTATOR-PERSONAL-ACTION" "Die Akte weist den Vertreter des Erblassers als allein handelnd aus." annulInsteadOfTestator.findings,
  row "CONSENT-CONCERNING-LEGACY" "Der Betreuer des anderen Vertragsschließenden stimmt der testamentarischen Aufhebung des vertragsmäßigen Vermächtnisses zu." consentToLegacy.findings,
  row "CONSENT-CONCERNING-CHARGE" "Der Erblasser hebt die vertragsmäßige Auflage durch Testament auf. Der Betreuer des anderen Vertragsschließenden soll zustimmen." consentToCharge.findings,
  row "CONSENT-CONCERNING-CHOICE-OF-LAW" "Die Zustimmung betrifft die Beendigung einer vertragsmäßigen Rechtswahl mittels Testament." consentToChoice.findings,
  row "JOINT-WILL-SPOUSES-CONDITIONAL" "Die Ehegatten errichten das gemeinschaftliche Testament selbst. Die zulässige Beteiligung des Betreuers im konkreten Zusammenhang ist Fallprämisse." joint.findings,
  row "JOINT-WILL-PARTNERS-CONDITIONAL" "Die eingetragenen Lebenspartner errichten die gemeinschaftliche Verfügung selbst. Die konkrete zulässige Beteiligung des Betreuers wird unterstellt." jointPartners.findings,
  row "NO-PERSONAL-JOINT-WILL" "Der Betreuer soll an Stelle der betreuten Person die gemeinschaftliche Verfügung errichten." jointUnauthorized.findings,
  row "JOINT-WILL-ROLE-OPEN" "Die gemeinschaftliche Verfügung ist bezeichnet. Die zulässige konkrete Beteiligung des Betreuers ist ungeklärt." jointRoleUnconfirmed.findings,
  row "JOINT-WILL-UNQUALIFIED-RELATION" "Die beteiligten Personen führen weder eine Ehe noch eine eingetragene Lebenspartnerschaft." unqualifiedCouple.findings,
  row "NOTARIAL-CUSTODY-RETRIEVAL" "Der nur letztwillige Anordnungen enthaltende Vertrag wird aus notarieller Verwahrung gemeinschaftlich zurückgenommen." retrieve.findings,
  row "PUBLIC-CUSTODY-RETRIEVAL" "Der unter denselben Voraussetzungen zurückgenommene Erbvertrag befand sich in amtlicher Verwahrung." retrievePublic.findings,
  row "CONTRACT-HAS-OTHER-PROVISIONS" "Der Vertrag enthält zusätzlich ein unter Lebenden geltendes Abkommen." retrieveLivingClause.findings,
  row "ONLY-ONE-PARTY-WANTS-RETURN" "Nur ein Vertragsschließender verlangt die Rückgabe des verwahrten Erbvertrags." retrieveOneParty.findings,
  row "PRIVATE-CUSTODY" "Der bezeichnete Vertrag befindet sich in privater Verwahrung." retrievePrivate.findings,
  row "MAKE-INHERITANCE-WAIVER" "Der Betreuer schließt einen Vertrag über den Verzicht auf das gesetzliche Erbrecht." waiveInheritance.findings,
  row "RESCIND-INHERITANCE-WAIVER" "Der Betreuer schließt den Aufhebungsvertrag zum Erbverzicht." rescindInheritanceWaiver.findings,
  row "MAKE-COMPULSORY-SHARE-WAIVER" "Der Betreuer schließt einen auf das Pflichtteilsrecht beschränkten Verzichtsvertrag." waiveCompulsoryShare.findings,
  row "RESCIND-COMPULSORY-SHARE-WAIVER" "Der Betreuer hebt einen auf den Pflichtteil beschränkten Verzichtsvertrag auf." rescindCompulsoryShareWaiver.findings,
  row "MAKE-GRANT-WAIVER" "Der Betreuer vereinbart mit dem Erblasser den Verzicht auf die konkret zugewandte Erbeinsetzung oder das Vermächtnis." waiveGrant.findings,
  row "GRANT-WAIVER-WITHOUT-TESTATOR" "Ein Vertrag mit dem Erblasser wurde bei diesem Zuwendungsverzicht ausdrücklich verneint." waiveWithoutTestator.findings]

end Examples

def package : Package := ⟨"adult-care-property-and-estate-approvals", "Genehmigung in Grundstücks-, Schiffs- und Erbsachen nach §§ 1850–1851 BGB", Examples.cases⟩

end GermanLegalLean.BGB.AdultCarePropertyAndEstateApprovals
