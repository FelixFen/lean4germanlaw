import GermanLegalLean.Statutes.BGB.GuardianshipDutiesAndCare

namespace GermanLegalLean.BGB.GuardianshipFosterAndAssets

open GuardianshipAppointment (WardCase CaseAct)
open GuardianshipDutiesAndCare (WardOffice activeOffice MatterAct MatterScope CareField guardianCaresForMatter ApprovalRegime)
open KinshipAndParentage (Event)

private def caregiverInterestsId := "bgb.1796.1.1.caregiver-interests"
private def caregiverViewId := "bgb.1796.1.2.caregiver-view-in-personal-care"
private def fosterCooperationId := "bgb.1796.2.1.corresponding-mutual-cooperation"
private def facilityCareId := "bgb.1796.3.1.1.a.full-day-and-night-residential-care"
private def alternativeHousingId := "bgb.1796.3.1.1.b.care-in-another-housing-form"
private def intensiveCareId := "bgb.1796.3.1.2.intensive-social-educational-care"
private def dailyAuthorityId := "bgb.1797.1.1.daily-decisions-and-representation-of-guardian"
private def fosterEmergencyId := "bgb.1797.1.2.corresponding-emergency-action-and-notice"
private def extendedAuthorityId := "bgb.1797.2.1.corresponding-authority-of-equivalent-caregiver"
private def restrictFosterAuthorityId := "bgb.1797.3.1.guardian-restriction-for-welfare"
private def assetPrinciplesId := "bgb.1798.1.1.ward-welfare-economic-administration-and-autonomy"
private def assetPreservationId := "bgb.1798.1.2.protect-and-preserve-wards-property"
private def referredAssetDutiesId := "bgb.1798.2.1.corresponding-asset-administration-duties"
private def inventoryDateId := "bgb.1798.2.2.inventory-of-assets-at-guardianship-order"
private def inventoryDisclosureId := "bgb.1798.2.3.court-makes-inventory-known-to-ward"
private def noGiftId := "bgb.1798.3.1.no-representative-gift-from-wards-assets"
private def giftExceptionId := "bgb.1798.3.2.moral-obligation-or-decency-gift-exception"
private def generalApprovalId := "bgb.1799.1.1.corresponding-family-court-approval-rules"
private def recurringAgreementId := "bgb.1799.2.1.recurring-contract-lasts-over-one-year-after-majority"
private def insignificantAgreementId := "bgb.1799.2.2.1.low-economic-importance"
private def terminableAgreementId := "bgb.1799.2.2.2.termination-by-nineteenth-birthday-without-disadvantage"
private def presumptiveFamilyCourtGrantId := "bgb.1800.1.1.grant-if-consistent-with-asset-principles"
private def prescribedApprovalProcedureId := "bgb.1800.2.1.corresponding-approval-procedure"
private def substituteAdultApprovalId := "bgb.1800.2.2.adult-wards-own-approval-substitutes"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]
private def absent (source label : String) (value : Evidence) : Guard := .deny (fact source label value)

private def named (source label expected actual : String) : Guard :=
  if expected.isEmpty || actual.isEmpty then fact source (label ++ " · Zuordnung offen") .unknown
  else .check label (expected == actual)

private def sameWardCase (a b : WardCase) : Guard :=
  .check "Betroffenes Kind und rechtlicher Zuordnungsfall stimmen überein" (a.ward == b.ward && a.docket == b.docket)

private def officeMatchesAt (identified historic : WardOffice) (t : Tick) : Bool :=
  historic.case.asOf == t && historic.case.ward == identified.case.ward &&
    historic.case.docket == identified.case.docket && historic.holder.id == identified.holder.id &&
    historic.holder.kind == identified.holder.kind

private def historicalOffice (identified : WardOffice) (historic : Option WardOffice)
    (t : Tick) (source label : String) : Guard :=
  match historic with
  | some past =>
    if officeMatchesAt identified past t then activeOffice past source else fact source label .unknown
  | none => fact source label .unknown

private def ordered (a b : Event) (source label : String) (strict : Bool := true) : Guard :=
  match a.time, b.time with
  | some x, some y =>
    if x > y then fact source (label ++ " · widersprüchliche Reihenfolge") .disputed else
    if strict && x == y then fact source (label ++ " · gleiche Zeitmarke") .unknown else .top
  | _, _ => fact source (label ++ " · Zeitpunkte offen") .unknown

private def distinctEarlier (a : Event) (t : Tick) (source label : String) : Guard :=
  match a.time with
  | some x =>
    if x == t then fact source (label ++ " · gleiche Zeitmarke") .unknown else .check label (x < t)
  | none => fact source (label ++ " · Zeitpunkt offen") .unknown

inductive CaregivingRole where
  | fosterPerson | aroundTheClockFacility | otherHousingForm | intensiveSocialEducationalCare
  | other | unknown | disputed
  deriving BEq, Repr

structure CaregivingFacts where
  office : WardOffice
  caregiver : String := ""
  placement : String := ""
  role : CaregivingRole := .unknown
  caregiverLegallyAssignedToWard : Evidence := .unknown
  caresForWardInThisSetting : Evidence := .unknown
  educatesWardInThisSetting : Evidence := .unknown
  hasTakenOnIntensiveCare : Evidence := .unknown
  wardLivesWithFosterPerson : Evidence := .unknown
  legallyLongerStayWithFosterPerson : Evidence := .unknown
  equivalentLongTermCareRelationship : Evidence := .unknown
  interestsActuallyRespected : Evidence := .unknown
  mutualInformationAndCooperationActuallyPerformed : Evidence := .unknown
  deriving Repr

private def verifiedRelationship (f : CaregivingFacts) (source : String) : Guard :=
  .all [activeOffice f.office source,
    .check "Pflegeperson, Unterbringungsverhältnis, Vormund und Mündel sind bestimmt"
      (!f.caregiver.isEmpty && !f.placement.isEmpty && f.caregiver != f.office.holder.id && f.caregiver != f.office.case.ward),
    fact source "Beteiligter ist für genau dieses Kind dem konkret bezeichneten Pflegeverhältnis rechtlich zugeordnet"
      f.caregiverLegallyAssignedToWard]

private def roleIs (f : CaregivingFacts) (role : CaregivingRole) (source : String) : Guard :=
  fact source "Pflege- oder Betreuungssituation gehört zur bezeichneten gesetzlichen Fallgruppe"
    (match f.role with | .unknown => .unknown | .disputed => .disputed | known => if known == role then .yes else .no)

private def residentialEquivalent (f : CaregivingFacts) (role : CaregivingRole) (source : String) : Guard :=
  .all [verifiedRelationship f source, roleIs f role source,
    fact source "Diese Person betreut den Mündel im bezeichneten Wohnverhältnis" f.caresForWardInThisSetting,
    fact source "Diese Person erzieht den Mündel im bezeichneten Wohnverhältnis" f.educatesWardInThisSetting]

def facilityCaregiverEquivalent (f : CaregivingFacts) : Guard :=
  residentialEquivalent f .aroundTheClockFacility facilityCareId

def otherHousingCaregiverEquivalent (f : CaregivingFacts) : Guard :=
  residentialEquivalent f .otherHousingForm alternativeHousingId

def intensiveCaregiverEquivalent (f : CaregivingFacts) : Guard :=
  .all [verifiedRelationship f intensiveCareId, roleIs f .intensiveSocialEducationalCare intensiveCareId,
    fact intensiveCareId "Person hat die intensive sozialpädagogische Betreuung gerade dieses Mündels übernommen"
      f.hasTakenOnIntensiveCare]

def equivalentCaregiver (f : CaregivingFacts) : Guard :=
  .any [facilityCaregiverEquivalent f, otherHousingCaregiverEquivalent f, intensiveCaregiverEquivalent f]

def actualFosterPerson (f : CaregivingFacts) : Guard :=
  .all [verifiedRelationship f caregiverInterestsId, roleIs f .fosterPerson caregiverInterestsId]

def statutoryCaregiver (f : CaregivingFacts) : Guard :=
  .any [actualFosterPerson f, equivalentCaregiver f]

structure CaregiverDecision where
  care : CaregivingFacts
  matter : MatterScope
  incorporatesCaregiversView : Evidence := .unknown
  deriving Repr

def caregiverViewToBeIncluded (f : CaregiverDecision) : Guard :=
  .all [statutoryCaregiver f.care, sameWardCase f.care.office.case f.matter.office.case,
    named caregiverViewId "Beurteilung betrifft den gleichen Vormund" f.care.office.holder.id f.matter.office.holder.id,
    .check "Beteiligtenpositionen sind im selben Entscheidungszeitpunkt geprüft" (f.care.office.case.asOf == f.matter.office.case.asOf),
    guardianCaresForMatter f.matter,
    fact caregiverViewId "Die bezeichnete Entscheidung gehört zur Personensorge"
      (match f.matter.field with | .personal => .yes | .property => .no | .unknown => .unknown | .disputed => .disputed)]

def caregiverViewWasIncluded (f : CaregiverDecision) : Guard :=
  .all [caregiverViewToBeIncluded f,
    fact caregiverViewId "Auffassung der angehörten Pflegeperson wurde bei der bezeichneten Entscheidung einbezogen"
      f.incorporatesCaregiversView]

def guardianCaregiverCooperation (f : CaregivingFacts) : Guard :=
  statutoryCaregiver f

def longFosterPlacement (f : CaregivingFacts) : Guard :=
  .all [actualFosterPerson f,
    fact dailyAuthorityId "Mündel lebt bei genau dieser Pflegeperson" f.wardLivesWithFosterPerson,
    fact dailyAuthorityId "Das Zusammenleben ist rechtlich als Aufenthalt für längere Zeit festgestellt"
      f.legallyLongerStayWithFosterPerson]

def longEquivalentPlacement (f : CaregivingFacts) : Guard :=
  .all [equivalentCaregiver f,
    fact extendedAuthorityId "Dauer und Betreuungssituation tragen für diesen Mündel die entsprechende Anwendung von Absatz 1"
      f.equivalentLongTermCareRelationship]

inductive FosterPower where
  | dailyDecisionAndRepresentation | emergency | allUnder1797 | unknown | disputed
  deriving BEq, Repr

structure FosterRestriction where
  guardian : String := ""
  recipient : String := ""
  placement : String := ""
  coversMatter : Option String := none
  power : FosterPower := .unknown
  declaration : CaseAct := {}
  effectiveEnd : CaseAct := {}
  necessaryForWardsWelfare : Evidence := .unknown
  excludesWholePowerInScope : Evidence := .unknown
  officeAtDeclaration : Option WardOffice := none
  deriving Repr

structure FosterDecisionFacts where
  care : CaregivingFacts
  matter : String
  dailyLifeMatter : Evidence := .unknown
  restrictions : List FosterRestriction := []
  restrictionHistoryComplete : Evidence := .unknown
  deriving Repr

private def hasCareDecisionBasis (f : FosterDecisionFacts) : Guard :=
  .all [.check "Bezeichnete Angelegenheit betrifft die konkrete Entscheidung" !f.matter.isEmpty,
    .any [longFosterPlacement f.care, longEquivalentPlacement f.care]]

def FosterRestriction.matchesPower (restriction : FosterRestriction) (power : FosterPower) : Guard :=
  fact restrictFosterAuthorityId "Die rechtlich wirksame Erklärung erfasst genau die geprüfte Befugnis"
    (match restriction.power with
    | .allUnder1797 => .yes | .unknown => .unknown | .disputed => .disputed
    | known => if known == power then .yes else .no)

def FosterRestriction.atTime (restriction : FosterRestriction) (f : FosterDecisionFacts) (power : FosterPower)
    (t : Tick) (historicalAction : Bool := false) : Guard :=
  let c := f.care.office.case
  .all [restriction.declaration.by c restrictFosterAuthorityId
      "Die Erklärung gegenüber der Pflegeperson ist im bezeichneten Gegenstand rechtswirksam zugegangen" t,
    named restrictFosterAuthorityId "Erklärung stammt von dem in dieser Sache amtierenden Vormund"
      f.care.office.holder.id restriction.guardian,
    named restrictFosterAuthorityId "Erklärung ist gerade der betroffenen Pflegeperson zugegangen" f.care.caregiver restriction.recipient,
    named restrictFosterAuthorityId "Erklärung ist dem konkret bezeichneten Pflegeverhältnis zugeordnet" f.care.placement restriction.placement,
    match restriction.coversMatter with
    | some subject => named restrictFosterAuthorityId "Erklärung betrifft genau die bestimmte Sorgeangelegenheit" f.matter subject
    | none => fact restrictFosterAuthorityId "Die Erklärung erfasst den gesamten bezeichneten Befugnisbereich"
        restriction.excludesWholePowerInScope,
    restriction.matchesPower power,
    fact restrictFosterAuthorityId "Beschränkung oder Ausschluss ist im geprüften Umfang zum Wohl des Mündels erforderlich"
      restriction.necessaryForWardsWelfare,
    (if historicalAction then distinctEarlier restriction.declaration.event t restrictFosterAuthorityId
      "Einschränkung bestand bereits vor der geprüften Rechtshandlung" else .top),
    .deny (.all [
      restriction.effectiveEnd.by c restrictFosterAuthorityId "Genau diese Einschränkung wurde beendet" t,
      ordered restriction.declaration.event restriction.effectiveEnd.event restrictFosterAuthorityId
        "Wirksame Beendigung liegt nach Beginn genau dieser Einschränkung",
      if historicalAction then distinctEarlier restriction.effectiveEnd.event t restrictFosterAuthorityId
        "Einschränkung war vor der geprüften Rechtshandlung bereits beendet" else .top]),
    match restriction.declaration.event.time with
    | some declaredAt => historicalOffice f.care.office restriction.officeAtDeclaration declaredAt
        restrictFosterAuthorityId "Amtsbeleg zum Zugang genau dieser Einschränkung liegt vor"
    | none => fact restrictFosterAuthorityId "Amtsstellung beim Zugang der Einschränkung ist bestimmt" .unknown]

def fosterPowerRestricted (f : FosterDecisionFacts) (power : FosterPower) (t : Tick)
    (historicalAction : Bool := false) : Guard :=
  .all [hasCareDecisionBasis f,
    .any ((f.restrictions.map fun r => r.atTime f power t historicalAction) ++
      [absent restrictFosterAuthorityId "Für diese Befugnis und dieses Pflegeverhältnis sind weitere Einschränkungen abschließend geprüft"
        f.restrictionHistoryComplete])]

def fosterDailyPower (f : FosterDecisionFacts) : Guard :=
  .all [hasCareDecisionBasis f,
    fact dailyAuthorityId "Die konkrete Frage ist rechtlich als Angelegenheit des täglichen Lebens eingeordnet (ohne feste Geldgrenze)"
      f.dailyLifeMatter,
    .deny (fosterPowerRestricted f .dailyDecisionAndRepresentation f.care.office.case.asOf)]

def equivalentFosterDailyPower (f : FosterDecisionFacts) : Guard :=
  .all [longEquivalentPlacement f.care, fosterDailyPower f]

structure EmergencyFacts where
  decision : FosterDecisionFacts
  actualEmergencyAct : MatterAct := {}
  dangerInDelayAtThatAct : Evidence := .unknown
  neededForWardsWelfare : Evidence := .unknown
  timelyNoticeToGuardian : MatterAct := {}
  noticeActuallyPrompt : Evidence := .unknown
  careAtEmergency : Option CaregivingFacts := none
  officeAtNotice : Option WardOffice := none
  deriving Repr

def emergencyPowerExercised (f : EmergencyFacts) : Guard :=
  let d := f.decision
  .all [f.actualEmergencyAct.by d.care.office.case d.care.caregiver d.matter fosterEmergencyId
      "Pflegeperson hat in der bezeichneten Sache eine Rechtshandlung vorgenommen",
    fact fosterEmergencyId "Bei Ausübung dieser Rechtshandlung lag Gefahr im Verzug vor" f.dangerInDelayAtThatAct,
    fact fosterEmergencyId "Diese Rechtshandlung war zum Wohl des Mündels notwendig" f.neededForWardsWelfare,
    match f.actualEmergencyAct.act.event.time, f.careAtEmergency with
    | some t, some past =>
      if officeMatchesAt d.care.office past.office t && past.caregiver == d.care.caregiver &&
          past.placement == d.care.placement then
        let thenCase := { d with care := past }
        .all [hasCareDecisionBasis thenCase, .deny (fosterPowerRestricted thenCase .emergency t true)]
      else fact fosterEmergencyId "Historischer Amts- und Pflegebeleg gehört zu diesem Kind, Pflegeverhältnis und Handlungszeitpunkt" .unknown
    | _, _ => fact fosterEmergencyId "Amtsstellung und Pflegeverhältnis zum Zeitpunkt der Eilrechtshandlung sind belegt" .unknown]

def emergencyNoticePerformed (f : EmergencyFacts) : Guard :=
  let d := f.decision
  .all [emergencyPowerExercised f,
    f.timelyNoticeToGuardian.by d.care.office.case d.care.office.holder.id d.matter fosterEmergencyId
      "Der Vormund wurde von genau dieser Eilrechtshandlung unterrichtet",
    ordered f.actualEmergencyAct.act.event f.timelyNoticeToGuardian.act.event fosterEmergencyId
      "Unterrichtung erfolgte bei oder nach der Eilrechtshandlung" false,
    match f.timelyNoticeToGuardian.act.event.time with
    | some t => historicalOffice d.care.office f.officeAtNotice t fosterEmergencyId
        "Empfänger amtierte bei der Unterrichtung für denselben Mündel"
    | none => fact fosterEmergencyId "Zeitlich zugeordnete Amtsstellung des Unterrichtungsempfängers ist belegt" .unknown,
    fact fosterEmergencyId "Unterrichtung wurde von der Pflegeperson veranlasst und war rechtlich unverzüglich"
      f.noticeActuallyPrompt]

structure AssetFacts where
  scope : MatterScope
  actedForWardWelfare : Evidence := .unknown
  economicManagementPrinciplesConsidered : Evidence := .unknown
  growingAutonomyNeedsConsidered : Evidence := .unknown
  tookStepsToProtectAndPreserve : Evidence := .unknown
  deriving Repr

def assetScope (f : AssetFacts) (source : String) : Guard :=
  .all [guardianCaresForMatter f.scope, fact source "Bezeichnete Sache gehört zur Vermögenssorge des Vormunds"
    (match f.scope.field with | .property => .yes | .personal => .no | .unknown => .unknown | .disputed => .disputed)]

def assetPrinciplesWereObserved (f : AssetFacts) : Guard :=
  .all [assetScope f assetPrinciplesId,
    fact assetPrinciplesId "Diese Wahrnehmung der Vermögenssorge dient dem Wohl des Mündels" f.actedForWardWelfare,
    fact assetPrinciplesId "Wirtschaftliche Grundsätze wurden bei der Entscheidung berücksichtigt"
      f.economicManagementPrinciplesConsidered,
    fact assetPrinciplesId "Wachsende Bedürfnisse des Mündels nach Selbständigkeit und Verantwortung sind berücksichtigt"
      f.growingAutonomyNeedsConsidered]

def assetProtectionPerformed (f : AssetFacts) : Guard :=
  .all [assetScope f assetPreservationId,
    fact assetPreservationId "Vormund hat die konkreten gebotenen Schritte zum Schutz und Erhalt des Vermögens vorgenommen"
      f.tookStepsToProtectAndPreserve]

structure AssetReference where
  asset : AssetFacts
  paragraph : Nat
  paragraphPart : Option Nat := none
  appliesAccordingly : Evidence := .unknown
  deriving Repr

def correspondingAssetDuty (f : AssetReference) : Guard :=
  .all [assetScope f.asset referredAssetDutiesId,
    (match f.paragraph with
      | 1835 => match f.paragraphPart with
        | some a => .check "Verweisung erfasst § 1835 Absatz 1 bis 5" (1 ≤ a && a ≤ 5)
        | none => fact referredAssetDutiesId "Bei § 1835 ist der einschlägige Absatz bezeichnet" .unknown
      | n => .check "Verweisung erfasst außer § 1835 Absatz 1 bis 5 die §§ 1836, 1837 und 1839 bis 1847"
          (n == 1836 || n == 1837 || (1839 ≤ n && n ≤ 1847))),
    fact referredAssetDutiesId "Tatbestand und entsprechende Anwendung sind für die konkrete Vermögenssache rechtlich bestimmt"
      f.appliesAccordingly]

structure AssetInventory where
  asset : AssetFacts
  id : String := ""
  arrangementId : String := ""
  guardianshipArrangement : CaseAct := {}
  inventoryAt : Option Tick := none
  lodgedInventory : MatterAct := {}
  listsAssetsHeldAtArrangement : Evidence := .unknown
  disclosureScope : String := ""
  disclosureLimitedToThisInventory : Evidence := .unknown
  disclosureConflictsWithWelfare : Evidence := .unknown
  wardDevelopmentAllowsReading : Evidence := .unknown
  disclosure : MatterAct := {}
  deriving Repr

private def confirmedInventory (f : AssetInventory) (source : String) : Guard :=
  let o := f.asset.scope.office
  .all [assetScope f.asset source,
    f.lodgedInventory.by o.case o.holder.id f.id source
      "Nachweis des bezeichneten, vom Vormund vorgelegten Vermögensverzeichnisses ist vorhanden"]

def correctInventoryReference (f : AssetInventory) : Guard :=
  .all [confirmedInventory f inventoryDateId,
    .check "Maßgebliche Anordnung der Vormundschaft ist als eigener Akt bestimmt" !f.arrangementId.isEmpty,
    f.guardianshipArrangement.by f.asset.scope.office.case inventoryDateId
      "Die für die Vermögensaufnahme maßgebliche Anordnung gehört zu dieser Vormundschaft"
      f.asset.scope.office.case.asOf,
    match f.inventoryAt, f.guardianshipArrangement.event.time with
    | some date, some orderDate => .check "Stichtag der Vermögensaufnahme ist der Zeitpunkt der belegten Anordnung" (date == orderDate)
    | _, _ => fact inventoryDateId "Stichtag der Vermögensaufnahme und Anordnungszeit sind rechtlich bestimmt" .unknown,
    fact inventoryDateId "Vermögensverzeichnis erfasst gerade das zur Anordnung vorhandene Vermögen" f.listsAssetsHeldAtArrangement]

def courtOwesInventoryDisclosure (f : AssetInventory) : Guard :=
  .all [confirmedInventory f inventoryDisclosureId,
    .check "Bezeichneter, für diesen Mündel geprüfter Teil des Vermögensverzeichnisses ist bestimmt" !f.disclosureScope.isEmpty,
    fact inventoryDisclosureId "Geprüfter Bekanntgabeumfang gehört zu genau diesem Vermögensverzeichnis"
      f.disclosureLimitedToThisInventory,
    absent inventoryDisclosureId "Kenntnisgabe im konkret bezeichneten Umfang widerspricht dem Wohl des Mündels"
      f.disclosureConflictsWithWelfare,
    fact inventoryDisclosureId "Der Mündel kann diesen Umfang des Vermögensverzeichnisses nach seinem Entwicklungsstand zur Kenntnis nehmen"
      f.wardDevelopmentAllowsReading]

def inventoryDisclosurePerformed (f : AssetInventory) : Guard :=
  let c := f.asset.scope.office.case
  .all [courtOwesInventoryDisclosure f,
    f.disclosure.by c c.ward f.disclosureScope inventoryDisclosureId "Familiengericht hat dem Mündel den bezeichneten Umfang zur Kenntnis gegeben",
    ordered f.lodgedInventory.act.event f.disclosure.act.event inventoryDisclosureId "Kenntnisgabe folgt der Vorlage des Verzeichnisses" false]

structure GiftFacts where
  asset : AssetFacts
  giftId : String := ""
  isThisGiftOnBehalfOfWard : Evidence := .unknown
  fulfilsMoralObligation : Evidence := .unknown
  accordsWithDecency : Evidence := .unknown
  deriving Repr

private def coveredGift (f : GiftFacts) : Guard :=
  .all [assetScope f.asset noGiftId, .check "Die beabsichtigte Schenkung ist eindeutig bezeichnet" !f.giftId.isEmpty,
    fact noGiftId "Vormund handelt im bezeichneten Schenkungsgeschäft als Vertreter des Mündels" f.isThisGiftOnBehalfOfWard]

def giftBarException (f : GiftFacts) : Guard :=
  .all [coveredGift f, .any [fact giftExceptionId "Die Schenkung erfüllt eine für diesen Mündel rechtlich eingeordnete sittliche Pflicht"
    f.fulfilsMoralObligation, fact giftExceptionId "Die Schenkung entspricht einer am Anstand ausgerichteten rechtlich eingeordneten Rücksicht"
    f.accordsWithDecency]]

def giftFromWardAssetsProhibited (f : GiftFacts) : Guard :=
  .all [coveredGift f, .deny (giftBarException f)]

inductive ReferredApprovalGround where
  | alternativeInvestment1848 | relatedRightsAndProperty1849 | landAndVessels1850
  | succession1851 | commerceAndCompanies1852 | recurringContract1853First | businessLease1853Second
  | otherUnder1854 (number : Nat)
  deriving Repr

structure ApprovalReference where
  transaction : String
  ground : ReferredApprovalGround
  legalRequirementsAndExceptionsChecked : Evidence := .unknown
  deriving Repr

inductive RecurringRole where
  | rent | lease | otherRecurringPerformance | other | unknown | disputed
  deriving Repr

inductive DurationAfterMajority where
  | atMostOneYear | longerThanOneYear | unknown | disputed
  deriving Repr

structure RecurringContract where
  role : RecurringRole := .unknown
  durationAfterMajority : DurationAfterMajority := .unknown
  smallEconomicSignificance : Evidence := .unknown
  wardCanTerminateAfterMajority : Evidence := .unknown
  terminatesAtLatestByNineteenthYear : Evidence := .unknown
  terminationWithoutOwnDisadvantage : Evidence := .unknown
  deriving Repr

structure AssetTransaction where
  asset : AssetFacts
  id : String
  actConcernsThisSpecificAssetMatter : Evidence := .unknown
  generalGrounds : List ApprovalReference := []
  generalGroundsChecked : Evidence := .unknown
  recurring : RecurringContract := {}
  deriving Repr

private def identifiedTransaction (f : AssetTransaction) (source : String) : Guard :=
  .all [assetScope f.asset source,
    .check "Bezeichnetes vermögensrechtliches Geschäft ist bestimmt" !f.id.isEmpty,
    fact source "Geschäft betrifft im geprüften Umfang genau die bezeichnete Vermögenssache des Mündels"
      f.actConcernsThisSpecificAssetMatter]

def ApprovalReference.appliesInGuardianship (r : ApprovalReference) (f : AssetTransaction) : Guard :=
  .all [named generalApprovalId "Genehmigungstatbestand betrifft genau dieses Rechtsgeschäft" f.id r.transaction,
    (match r.ground with
      | .recurringContract1853First =>
        .check "Gerade § 1853 Satz 1 Nummer 1 wird bei Vormundschaft durch Absatz 2 ersetzt" false
      | .otherUnder1854 n =>
        .check s!"§ 1854 Nummer {n} gehört zu den Nummern 1 bis 7" (1 ≤ n && n ≤ 7)
      | _ => .top),
    fact generalApprovalId "Entsprechender Genehmigungstatbestand und seine einschlägigen Ausnahmen sind für dieses Geschäft rechtlich geprüft"
      r.legalRequirementsAndExceptionsChecked]

def generalTransactionApprovalRequired (f : AssetTransaction) : Guard :=
  .all [identifiedTransaction f generalApprovalId,
    .any ((f.generalGrounds.map (·.appliesInGuardianship f)) ++
      [absent generalApprovalId "Weitere eigenständige Genehmigungstatbestände dieses Geschäfts sind abschließend geprüft"
        f.generalGroundsChecked])]

def recurringContractBeyondOneYearAfterMajority (f : AssetTransaction) : Guard :=
  .all [identifiedTransaction f recurringAgreementId,
    fact recurringAgreementId "Geschäft ist Miet-, Pacht- oder anderer Vertrag mit wiederkehrenden Pflichten des Mündels"
      (match f.recurring.role with
      | .rent | .lease | .otherRecurringPerformance => .yes | .other => .no | .unknown => .unknown | .disputed => .disputed),
    fact recurringAgreementId "Rechtlich bestimmte Dauer des Vertragsverhältnisses soll mehr als ein Jahr nach Eintritt der Volljährigkeit fortdauern"
      (match f.recurring.durationAfterMajority with
      | .atMostOneYear => .no | .longerThanOneYear => .yes | .unknown => .unknown | .disputed => .disputed)]

def smallRecurringContractException (f : AssetTransaction) : Guard :=
  .all [recurringContractBeyondOneYearAfterMajority f,
    fact insignificantAgreementId "Der bezeichnete Vertrag hat geringe wirtschaftliche Bedeutung für den Mündel"
      f.recurring.smallEconomicSignificance]

def terminableRecurringContractException (f : AssetTransaction) : Guard :=
  .all [recurringContractBeyondOneYearAfterMajority f,
    fact terminableAgreementId "Mündel kann nach Eintritt der Volljährigkeit selbst kündigen" f.recurring.wardCanTerminateAfterMajority,
    fact terminableAgreementId "Rechtlich mögliche Beendigung liegt spätestens am Ablauf des 19. Lebensjahres"
      f.recurring.terminatesAtLatestByNineteenthYear,
    fact terminableAgreementId "Die eigene Kündigung bis zur rechtlichen Zeitgrenze ist ohne eigene Nachteile möglich"
      f.recurring.terminationWithoutOwnDisadvantage]

def recurringContractApprovalRequired (f : AssetTransaction) : Guard :=
  .all [recurringContractBeyondOneYearAfterMajority f,
    .deny (.any [smallRecurringContractException f, terminableRecurringContractException f])]

def assetTransactionApprovalRequired (f : AssetTransaction) : Guard :=
  .any [generalTransactionApprovalRequired f, recurringContractApprovalRequired f]

structure AssetApprovalFacts where
  transaction : AssetTransaction
  contradictsWardsWelfare : Evidence := .unknown
  contradictsEconomicManagement : Evidence := .unknown
  contradictsGrowingAutonomyNeeds : Evidence := .unknown
  contradictsProtectingAndPreservingAssets : Evidence := .unknown
  deriving Repr

def mustApproveAssetTransaction (f : AssetApprovalFacts) : Guard :=
  .all [assetTransactionApprovalRequired f.transaction,
    absent presumptiveFamilyCourtGrantId "Geschäft widerspricht dem Maßstab des Mündelwohls" f.contradictsWardsWelfare,
    absent presumptiveFamilyCourtGrantId "Geschäft widerspricht den Grundsätzen wirtschaftlicher Vermögensverwaltung"
      f.contradictsEconomicManagement,
    absent presumptiveFamilyCourtGrantId "Geschäft widerspricht den wachsenden eigenverantwortlichen Bedürfnissen des Mündels"
      f.contradictsGrowingAutonomyNeeds,
    absent presumptiveFamilyCourtGrantId "Geschäft widerspricht den Schutz- und Erhaltungspflichten für das Mündelvermögen"
      f.contradictsProtectingAndPreservingAssets]

structure AssetApprovalHistory where
  facts : AssetApprovalFacts
  reviewedAt : Tick
  regime : ApprovalRegime := .unknown
  transactionPerformed : MatterAct := {}
  effectiveFamilyCourtGrant : MatterAct := {}
  confirmedCorrespondingApprovalProcedure : Evidence := .unknown
  adulthood : MatterAct := {}
  adultApproval : MatterAct := {}
  adultApprovalLegallyEffectiveForTransaction : Evidence := .unknown
  transactionScopeAtAct : Option MatterScope := none
  adultApprovalInUnilateralProceeding : Evidence := .unknown
  deriving Repr

private def reviewCase (f : AssetApprovalHistory) : WardCase :=
  { f.facts.transaction.asset.scope.office.case with asOf := f.reviewedAt }

private def approvalProcedureRequirements (f : AssetApprovalHistory) : Guard :=
  .all [fact prescribedApprovalProcedureId "Art des Genehmigungsverfahrens gehört zum bezeichneten vermögensrechtlichen Geschäft"
      (match f.regime with
      | .courtStatementToGuardian | .subsequentContract | .unilateralToOther | .unilateralToCourtOrAuthority => .yes
      | .authorizationOfResidenceMove => .no | .unknown => .unknown | .disputed => .disputed),
    fact prescribedApprovalProcedureId "Der einschlägige Verfahrenszweig nach §§ 1855 bis 1856 Absatz 2 sowie §§ 1857 und 1858 ist für dieses Geschäft erfüllt"
      f.confirmedCorrespondingApprovalProcedure]

def correspondingAssetApprovalProcedure (f : AssetApprovalHistory) : Guard :=
  .all [assetTransactionApprovalRequired f.facts.transaction, approvalProcedureRequirements f]

private def approvalRequiredAtActualTransaction (f : AssetApprovalHistory) (source : String) : Guard :=
  let tx := f.facts.transaction
  let reference := tx.asset.scope
  .all [f.transactionPerformed.by (reviewCase f) reference.office.holder.id tx.id source
      "Dieser Vormund nahm das konkret zugeordnete vermögensrechtliche Geschäft vor",
    match f.transactionScopeAtAct, f.transactionPerformed.act.event.time with
    | some past, some t =>
      if officeMatchesAt reference.office past.office t && past.matter == reference.matter then
        assetTransactionApprovalRequired { tx with asset := { tx.asset with scope := past } }
      else fact source "Historischer Amts- und Sorgerechtsbeleg für genau diese Vermögenssache und diesen Zeitpunkt liegt vor" .unknown
    | _, _ => fact source "Amtsstellung und Vermögenssorge gerade bei Vornahme des Geschäfts sind belegt" .unknown]

private def judicialGrantPrecedesAdulthood (f : AssetApprovalHistory) : Guard :=
  let c := reviewCase f
  .all [named substituteAdultApprovalId "Rechtlicher Volljährigkeitsbefund gehört zu diesem Mündel" c.ward f.adulthood.party,
    named substituteAdultApprovalId "Rechtlicher Volljährigkeitsbefund bezieht sich auf dieselbe Person" c.ward f.adulthood.matter,
    f.adulthood.act.matches c substituteAdultApprovalId,
    .any [absent substituteAdultApprovalId "Diese Person ist bis zum Bewertungszeitpunkt volljährig geworden" f.adulthood.act.event.occurred,
      .all [fact substituteAdultApprovalId "Zeitpunkt des Volljährigwerdens dieses Mündels ist rechtlich bestimmt"
          f.adulthood.act.verifiedForMatter,
        fact substituteAdultApprovalId "Datum der Volljährigkeit ist in der Ereignisakte belegt" f.adulthood.act.event.occurred,
        ordered f.effectiveFamilyCourtGrant.act.event f.adulthood.act.event substituteAdultApprovalId
          "Gerichtliche Genehmigung wurde vor Eintritt der Volljährigkeit wirksam"]]]

def familyCourtApprovalBecameEffective (f : AssetApprovalHistory) : Guard :=
  let c := reviewCase f
  let office := f.facts.transaction.asset.scope.office
  let transactionId := f.facts.transaction.id
  .all [approvalProcedureRequirements f,
    judicialGrantPrecedesAdulthood f,
    f.effectiveFamilyCourtGrant.by c office.holder.id transactionId prescribedApprovalProcedureId
      "Rechtlich wirksame gerichtliche Genehmigung gehört zu Amtsträger und genau diesem Rechtsgeschäft",
    match f.regime with
    | .subsequentContract | .unilateralToCourtOrAuthority =>
      .all [approvalRequiredAtActualTransaction f prescribedApprovalProcedureId,
        ordered f.transactionPerformed.act.event f.effectiveFamilyCourtGrant.act.event prescribedApprovalProcedureId
          "Nachträgliche Genehmigung wurde nach dem zugeordneten Geschäft erklärt"]
    | .unilateralToOther =>
      .all [approvalRequiredAtActualTransaction f prescribedApprovalProcedureId,
        ordered f.effectiveFamilyCourtGrant.act.event f.transactionPerformed.act.event prescribedApprovalProcedureId
          "Für den geprüften einseitigen Vorgang war die gerichtliche Genehmigung vorher wirksam"]
    | _ => assetTransactionApprovalRequired f.facts.transaction]

def adultApprovalProcedureAllowsSubstitution (f : AssetApprovalHistory) : Guard :=
  let source := substituteAdultApprovalId
  match f.regime with
  | .subsequentContract => .top
  | .unilateralToOther =>
    .check "Nach § 1858 Absatz 1 setzt die einseitige Erklärung gegenüber einem anderen die erforderliche Genehmigung bei Vornahme voraus" false
  | .unilateralToCourtOrAuthority =>
    fact source "Fortbestehende Genehmigungsfähigkeit und Wirksamkeit der persönlichen Erklärung im konkreten Verfahren vor Gericht oder Behörde sind nach § 1858 Absatz 3 rechtlich geprüft"
      f.adultApprovalInUnilateralProceeding
  | .courtStatementToGuardian =>
    fact source "Die Verfahrensform einer gerichtlichen Erklärung allein lässt die nachträgliche Genehmigungsfähigkeit des Geschäfts offen" .unknown
  | .authorizationOfResidenceMove => .bottom
  | .unknown => fact source "Geschäftsart und einschlägiger Weg einer nachträglichen persönlichen Genehmigung sind bestimmt" .unknown
  | .disputed => fact source "Geschäftsart und Einschlägigkeit einer nachträglichen persönlichen Genehmigung sind streitig" .disputed

def personalApprovalAfterMajoritySubstitutes (f : AssetApprovalHistory) : Guard :=
  let c := reviewCase f
  let transactionId := f.facts.transaction.id
  .all [approvalRequiredAtActualTransaction f substituteAdultApprovalId, adultApprovalProcedureAllowsSubstitution f,
    f.adulthood.by c c.ward c.ward substituteAdultApprovalId "Volljährigkeit des bezeichneten früheren Mündels ist eingetreten",
    ordered f.transactionPerformed.act.event f.adulthood.act.event substituteAdultApprovalId "Vertretergeschäft fand vor Eintritt der Volljährigkeit statt",
    f.adultApproval.by c c.ward transactionId substituteAdultApprovalId "Volljährig Gewordener hat genau diesen früheren Vorgang persönlich genehmigt",
    ordered f.adulthood.act.event f.adultApproval.act.event substituteAdultApprovalId "Eigene Genehmigung erfolgte nach Eintritt der Volljährigkeit",
    fact substituteAdultApprovalId "Eigene Genehmigung des früheren Rechtsgeschäfts ist im konkreten Verfahren rechtlich wirksam"
      f.adultApprovalLegallyEffectiveForTransaction]

private def branch (subject id : String) (sources : List String) (outcome : String) (guard : Guard)
    (eventAt : Option Tick := none) : Branch String := { id, sources, subject, outcome, guard, eventAt }

def caregivingBranches (f : CaregiverDecision) : List (Branch String) :=
  let person := f.care.caregiver
  [branch person "guardian-owes-consideration-of-caregivers-interests" [caregiverInterestsId]
      "Der Vormund hat auf die Belange der Pflegeperson Rücksicht zu nehmen." (statutoryCaregiver f.care),
    branch person "caregivers-interests-considered" [caregiverInterestsId]
      "Der Vormund hat auf die konkret geprüften Belange der Pflegeperson tatsächlich Rücksicht genommen."
      (.all [statutoryCaregiver f.care, fact caregiverInterestsId "Belange wurden berücksichtigt" f.care.interestsActuallyRespected]),
    branch person "guardian-should-include-caregivers-view-in-personal-care" [caregiverViewId]
      "Bei der bezeichneten Personensorgeentscheidung soll der Vormund die Auffassung der Pflegeperson einbeziehen."
      (caregiverViewToBeIncluded f),
    branch person "caregivers-view-actually-included" [caregiverViewId]
      "Die Auffassung der Pflegeperson wurde bei der Personensorgeentscheidung tatsächlich einbezogen." (caregiverViewWasIncluded f),
    branch person "guardian-and-caregiver-owe-mutual-cooperation" [fosterCooperationId]
      "Vormund und Pflegeperson sind im Interesse des Mündels zur gegenseitigen Information und Zusammenarbeit verpflichtet."
      (guardianCaregiverCooperation f.care),
    branch person "guardian-and-caregiver-actually-cooperated" [fosterCooperationId]
      "Gegenseitige Information und Zusammenarbeit sind für die konkrete Angelegenheit belegt."
      (.all [guardianCaregiverCooperation f.care, fact fosterCooperationId "Vormund und Pflegeperson haben im geprüften Umfang tatsächlich zusammengewirkt"
        f.care.mutualInformationAndCooperationActuallyPerformed]),
    branch person "equivalent-caregiver-in-full-time-residential-facility" [facilityCareId]
      "Die Person ist wegen Betreuung und Erziehung in der Einrichtung über Tag und Nacht einer Pflegeperson gleichgestellt."
      (facilityCaregiverEquivalent f.care),
    branch person "equivalent-caregiver-in-other-housing-form" [alternativeHousingId]
      "Die Person ist wegen Betreuung und Erziehung in der bezeichneten sonstigen Wohnform einer Pflegeperson gleichgestellt."
      (otherHousingCaregiverEquivalent f.care),
    branch person "equivalent-intensive-social-educational-carer" [intensiveCareId]
      "Die Person, die die intensive sozialpädagogische Betreuung des Mündels übernommen hat, ist einer Pflegeperson gleichgestellt."
      (intensiveCaregiverEquivalent f.care)]

def fosterPowerBranches (f : FosterDecisionFacts) : List (Branch String) :=
  let c := f.care.office.case
  [branch f.care.caregiver "caregiver-can-decide-daily-matter" [dailyAuthorityId]
      "Die Pflegeperson darf in der konkret bezeichneten Angelegenheit des täglichen Lebens entscheiden." (fosterDailyPower f),
    branch f.care.office.holder.id "caregiver-can-represent-guardian-in-daily-matter" [dailyAuthorityId]
      "In der bezeichneten Angelegenheit des täglichen Lebens kann die Pflegeperson den Vormund vertreten."
      (fosterDailyPower f),
    branch f.care.caregiver "equivalent-caregiver-has-corresponding-daily-power" [extendedAuthorityId]
      "Die gleichgestellte Betreuungsperson hat unter den belegten Voraussetzungen die entsprechende Alltagsbefugnis."
      (equivalentFosterDailyPower f),
    branch f.care.caregiver "guardian-restricted-this-daily-power" [restrictFosterAuthorityId]
      "Die zugeordnete Erklärung des Vormunds schränkt die für diese Alltagsangelegenheit geprüfte Befugnis wirksam ein."
      (fosterPowerRestricted f .dailyDecisionAndRepresentation c.asOf),
    branch f.care.caregiver "guardian-restricted-this-emergency-power" [restrictFosterAuthorityId]
      "Die zugeordnete Erklärung des Vormunds erfasst die im Fall geprüfte entsprechende Eilbefugnis."
      (fosterPowerRestricted f .emergency c.asOf)]

def emergencyBranches (f : EmergencyFacts) : List (Branch String) :=
  [branch f.decision.care.caregiver "caregiver-could-take-necessary-emergency-act" [fosterEmergencyId]
      "Die konkret belegte notwendige Eilrechtshandlung durfte bei Gefahr im Verzug ausgeübt werden. Der Vormund ist unverzüglich zu unterrichten."
      (emergencyPowerExercised f) f.actualEmergencyAct.act.event.time,
    branch f.decision.care.office.holder.id "guardian-was-informed-promptly-about-emergency-act" [fosterEmergencyId]
      "Die Pflegeperson hat die unverzügliche Unterrichtung des Vormunds über die konkrete Eilrechtshandlung veranlasst."
      (emergencyNoticePerformed f) f.timelyNoticeToGuardian.act.event.time]

def assetBranches (f : AssetFacts) (reference : Option AssetReference := none) : List (Branch String) :=
  let subject := f.scope.office.holder.id
  [branch subject "guardian-owes-economic-welfare-oriented-asset-administration" [assetPrinciplesId]
      "Die Vermögenssorge ist zu Wohl und wachsender Selbständigkeit des Mündels nach wirtschaftlichen Verwaltungsgrundsätzen wahrzunehmen."
      (assetScope f assetPrinciplesId),
    branch subject "asset-administration-principles-observed" [assetPrinciplesId]
      "Die drei gesetzlichen Gesichtspunkte wurden im konkreten Vermögenssorgevorgang tatsächlich berücksichtigt."
      (assetPrinciplesWereObserved f),
    branch subject "guardian-owes-protection-and-preservation-of-assets" [assetPreservationId]
      "Der Vormund hat das Vermögen des Mündels zu schützen und zu erhalten." (assetScope f assetPreservationId),
    branch subject "guardian-took-asset-protection-measures" [assetPreservationId]
      "Die Schutz- und Erhaltungspflicht wurde im konkret geprüften Fall erfüllt." (assetProtectionPerformed f)] ++
  (reference.toList.map fun r => branch subject "specified-supplementary-asset-duty-applies" [referredAssetDutiesId]
    s!"§ {r.paragraph} ist im konkret bezeichneten gesetzlichen Verweisungsumfang entsprechend anwendbar."
    (correspondingAssetDuty r))

def inventoryBranches (f : AssetInventory) : List (Branch String) :=
  let ward := f.asset.scope.office.case.ward
  [branch f.id "inventory-covers-holdings-at-order" [inventoryDateId]
      "Das vorgelegte Vermögensverzeichnis erfasst das im Zeitpunkt der Anordnung der Vormundschaft vorhandene Vermögen."
      (correctInventoryReference f) f.inventoryAt,
    branch ward "court-owes-disclosure-of-inventory-to-ward" [inventoryDisclosureId]
      "Das Familiengericht hat dem Mündel den ihm zugänglichen, mit seinem Wohl vereinbaren Umfang des Verzeichnisses zur Kenntnis zu geben."
      (courtOwesInventoryDisclosure f),
    branch ward "court-disclosed-inventory-to-ward" [inventoryDisclosureId]
      "Die gerichtlich veranlasste Kenntnisgabe im bezeichneten Umfang ist belegt."
      (inventoryDisclosurePerformed f) f.disclosure.act.event.time]

def giftBranches (f : GiftFacts) : List (Branch String) :=
  [branch f.giftId "guardian-cannot-make-this-gift-on-behalf-of-ward" [noGiftId]
      "Die bezeichnete Schenkung in Vertretung des Mündels fällt unter das gesetzliche Schenkungsverbot."
      (giftFromWardAssetsProhibited f),
    branch f.giftId "specific-gift-exception-applies" [giftExceptionId]
      "Das Schenkungsverbot ist aufgrund einer belegten sittlichen Pflicht oder Anstandsrücksicht in diesem Fall ausgenommen."
      (giftBarException f)]

def assetApprovalBranches (f : AssetApprovalHistory) : List (Branch String) :=
  let tx := f.facts.transaction
  [branch tx.id "asset-transaction-requires-family-court-approval" [generalApprovalId, recurringAgreementId]
      "Das konkret bezeichnete vermögensrechtliche Geschäft bedarf der familiengerichtlichen Genehmigung."
      (assetTransactionApprovalRequired tx),
    branch tx.id "independent-corresponding-approval-ground-applies" [generalApprovalId]
      "Ein einschlägiger allgemeiner Genehmigungstatbestand der gesetzlichen Verweisung greift für dieses Rechtsgeschäft."
      (generalTransactionApprovalRequired tx),
    branch tx.id "guardianship-periodic-approval-ground-applies" [recurringAgreementId]
      "Der wiederkehrende Vertrag ist nach der besonderen zeitlichen Regel der Vormundschaft genehmigungsbedürftig."
      (recurringContractApprovalRequired tx),
    branch tx.id "minor-economic-importance-exempts-recurring-contract" [insignificantAgreementId]
      "Die geringe wirtschaftliche Bedeutung nimmt den Vertrag von diesem besonderen Genehmigungstatbestand aus."
      (smallRecurringContractException tx),
    branch tx.id "timely-no-disadvantage-termination-exempts-recurring-contract" [terminableAgreementId]
      "Die bestätigte Kündigungsmöglichkeit bis zur gesetzlichen Altersgrenze nimmt den Vertrag von diesem besonderen Genehmigungstatbestand aus."
      (terminableRecurringContractException tx),
    branch tx.id "judge-must-approve-consistent-transaction" [presumptiveFamilyCourtGrantId]
      "Bei der nachgewiesenen Vereinbarkeit mit den Grundsätzen der Vermögenssorge hat das Familiengericht die Genehmigung zu erteilen."
      (mustApproveAssetTransaction f.facts),
    branch tx.id "asset-approval-corresponding-procedure-satisfied" [prescribedApprovalProcedureId]
      "Der einschlägige Verfahrenszweig und seine zugeordneten Voraussetzungen sind in entsprechender Anwendung rechtlich geprüft."
      (correspondingAssetApprovalProcedure f),
    branch tx.id "family-court-approval-became-effective" [prescribedApprovalProcedureId]
      "Die wirksame gerichtliche Genehmigung ist dem genau bezeichneten Geschäft zugeordnet."
      (familyCourtApprovalBecameEffective f) f.effectiveFamilyCourtGrant.act.event.time,
    branch tx.id "adult-approval-takes-the-place-of-court-approval" [substituteAdultApprovalId]
      "Die wirksame eigene Genehmigung des volljährig Gewordenen tritt bei diesem früheren Rechtsgeschäft an die Stelle der gerichtlichen."
      (personalApprovalAfterMajoritySubstitutes f) f.adultApproval.act.event.time]

private def ward : WardCase := ⟨"Fam-P1", "K", 50⟩
private def caseAct (t : Tick) : CaseAct := ⟨ward.docket, ward.ward, Event.known t, .yes⟩
private def noCaseAct : CaseAct := ⟨ward.docket, ward.ward, { occurred := .no }, .no⟩
private def act (who target : String) (t : Tick) : MatterAct := ⟨who, target, caseAct t⟩
private def noAct (who target : String) : MatterAct := ⟨who, target, noCaseAct⟩

private def office : WardOffice :=
  let person : GuardianshipAppointment.Candidate := {
    id := "V", kind := .volunteer, naturalPerson := .yes, actingVoluntarily := .yes }
  { case := ward, holder := person, stillInOffice := .yes, entry := .judicial {
    case := ward, candidate := person, id := "Bestellung-V", kind := .regular,
    pronounced := caseAct 6, legallyIssuedInThisFormAndScope := .yes,
    notificationMode := .announcementToGuardian, notice := caseAct 8, noticeConcernsThisDecision := .yes,
    noticeDecision := "Bestellung-V", noticeRecipient := "V" } }

private def officeRecord (t : Tick) (continued : Evidence := .yes) : WardOffice :=
  { office with case := { ward with asOf := t }, stillInOffice := continued }

private def foster : CaregivingFacts := {
  office, caregiver := "F", placement := "Pflege-1", role := .fosterPerson, caregiverLegallyAssignedToWard := .yes,
  caresForWardInThisSetting := .yes, educatesWardInThisSetting := .yes, wardLivesWithFosterPerson := .yes,
  legallyLongerStayWithFosterPerson := .yes, interestsActuallyRespected := .yes, mutualInformationAndCooperationActuallyPerformed := .yes }

private def institutional : CaregivingFacts := {
  foster with
  role := .aroundTheClockFacility, wardLivesWithFosterPerson := .no,
  legallyLongerStayWithFosterPerson := .no, equivalentLongTermCareRelationship := .yes }

private def personMatter : MatterScope :=
  { office, field := .personal, matter := "Schulalltag", noFurtherCustodianForMatter := .yes }

private def personalCareDecision : CaregiverDecision := ⟨foster, personMatter, .yes⟩

private def daily : FosterDecisionFacts := ⟨foster, "Schulalltag", .yes, [], .yes⟩

private def limitation : FosterRestriction := {
  guardian := "V", recipient := "F", placement := "Pflege-1", coversMatter := some "Schulalltag",
  power := .dailyDecisionAndRepresentation, declaration := caseAct 32, effectiveEnd := noCaseAct,
  necessaryForWardsWelfare := .yes, officeAtDeclaration := some (officeRecord 32) }

private def emergency : EmergencyFacts := {
  decision := { daily with dailyLifeMatter := .no },
  actualEmergencyAct := act "F" "Schulalltag" 25, dangerInDelayAtThatAct := .yes, neededForWardsWelfare := .yes,
  timelyNoticeToGuardian := act "V" "Schulalltag" 26, noticeActuallyPrompt := .yes,
  careAtEmergency := some { foster with office := officeRecord 25 }, officeAtNotice := some (officeRecord 26) }

private def emergencyRestrictionAt (t : Tick) : FosterRestriction :=
  { limitation with power := .emergency, declaration := caseAct t, officeAtDeclaration := some (officeRecord t) }

private def limitedEmergency := emergencyRestrictionAt 24

private def afterFosterOffice : EmergencyFacts :=
  { emergency with
    decision := { emergency.decision with care := {
      foster with office := officeRecord 50 .no, wardLivesWithFosterPerson := .no } } }

private def assetScopeMatter : MatterScope :=
  { office, field := .property, matter := "Vermögen K", noFurtherCustodianForMatter := .yes }

private def assets : AssetFacts := ⟨assetScopeMatter, .yes, .yes, .yes, .yes⟩

private def dutyReference : AssetReference := ⟨assets, 1835, some 5, .yes⟩

private def inventory : AssetInventory := {
  asset := assets, id := "Verzeichnis-1", arrangementId := "Anordnung-1", guardianshipArrangement := caseAct 5,
  inventoryAt := some 5, lodgedInventory := act "V" "Verzeichnis-1" 16, listsAssetsHeldAtArrangement := .yes,
  disclosureScope := "Verzeichnis-1-Teil-A", disclosureLimitedToThisInventory := .yes,
  disclosureConflictsWithWelfare := .no, wardDevelopmentAllowsReading := .yes,
  disclosure := act "K" "Verzeichnis-1-Teil-A" 32 }

private def gift : GiftFacts := ⟨assets, "G-Schenkung", .yes, .no, .no⟩

private def recurring : RecurringContract := ⟨.lease, .longerThanOneYear, .no, .no, .no, .no⟩

private def contract : AssetTransaction := {
  asset := assets, id := "Pacht-1", actConcernsThisSpecificAssetMatter := .yes,
  generalGrounds := [⟨"Pacht-1", .recurringContract1853First, .yes⟩], generalGroundsChecked := .yes, recurring }

private def commercialLease : AssetTransaction := {
  contract with
  generalGrounds := [⟨"Pacht-1", .recurringContract1853First, .yes⟩, ⟨"Pacht-1", .businessLease1853Second, .yes⟩],
  recurring := { recurring with smallEconomicSignificance := .yes } }

private def timelyTermination : RecurringContract := {
  recurring with
  wardCanTerminateAfterMajority := .yes, terminatesAtLatestByNineteenthYear := .yes,
  terminationWithoutOwnDisadvantage := .yes }

private def anotherBusiness : AssetTransaction := {
  contract with
  id := "Anlage-1", generalGrounds := [⟨"Anlage-1", .alternativeInvestment1848, .yes⟩],
  recurring := { role := .other } }

private def assessment : AssetApprovalFacts := ⟨contract, .no, .no, .no, .no⟩

private def history : AssetApprovalHistory := {
  facts := assessment, reviewedAt := 65, regime := .subsequentContract,
  transactionPerformed := act "V" "Pacht-1" 35, effectiveFamilyCourtGrant := act "V" "Pacht-1" 44,
  confirmedCorrespondingApprovalProcedure := .yes, adulthood := act "K" "K" 55,
  adultApproval := noAct "K" "Pacht-1", adultApprovalLegallyEffectiveForTransaction := .no,
  transactionScopeAtAct := some { assetScopeMatter with office := officeRecord 35 } }

private def adult : AssetApprovalHistory := {
  history with
  effectiveFamilyCourtGrant := noAct "V" "Pacht-1", confirmedCorrespondingApprovalProcedure := .unknown,
  adultApproval := act "K" "Pacht-1" 59, adultApprovalLegallyEffectiveForTransaction := .yes }

private def actBeforeAppointment : AssetApprovalHistory :=
  { adult with
    transactionPerformed := act "V" "Pacht-1" 7
    transactionScopeAtAct := some { assetScopeMatter with office := officeRecord 7 .no } }

private def adultAfterUnilateralAct (id : String) (ground : ReferredApprovalGround)
    (regime : ApprovalRegime) (courtOrAuthorityProcedure : Evidence := .unknown) : AssetApprovalHistory :=
  let affected := { contract with
    id
    generalGrounds := [⟨id, ground, .yes⟩]
    recurring := { role := .other } }
  { adult with
    facts := { adult.facts with transaction := affected }
    regime
    transactionPerformed := act "V" id 35
    effectiveFamilyCourtGrant := noAct "V" id
    adultApproval := act "K" id 59
    adultApprovalInUnilateralProceeding := courtOrAuthorityProcedure }

private def privateRelease := adultAfterUnilateralAct "Aufhebung Sicherheit-2" (.otherUnder1854 7) .unilateralToOther

private def successionInCourt (legallyChecked : Evidence) :=
  adultAfterUnilateralAct "Ausschlagung gegenüber Nachlassgericht" .succession1851 .unilateralToCourtOrAuthority legallyChecked

private def yes (g : Guard) : Prop := g.established true = true
private def no (g : Guard) : Prop := g.established false = true
private def openBy (g : Guard) : Prop := g.established true = false ∧ g.established false = false
private instance (g : Guard) : Decidable (yes g) := inferInstanceAs (Decidable (g.established true = true))
private instance (g : Guard) : Decidable (no g) := inferInstanceAs (Decidable (g.established false = true))
private instance (g : Guard) : Decidable (openBy g) :=
  inferInstanceAs (Decidable (g.established true = false ∧ g.established false = false))

theorem caregiver_equivalence_and_cooperation_preserve_role_and_matter :
    yes (statutoryCaregiver foster) ∧ yes (guardianCaregiverCooperation foster) ∧
    yes (facilityCaregiverEquivalent institutional) ∧
    no (facilityCaregiverEquivalent { institutional with educatesWardInThisSetting := .no }) ∧
    yes (otherHousingCaregiverEquivalent { institutional with role := .otherHousingForm }) ∧
    yes (intensiveCaregiverEquivalent { institutional with role := .intensiveSocialEducationalCare, hasTakenOnIntensiveCare := .yes }) ∧
    no (intensiveCaregiverEquivalent { institutional with role := .intensiveSocialEducationalCare, hasTakenOnIntensiveCare := .no }) ∧
    yes (caregiverViewToBeIncluded personalCareDecision) ∧ yes (caregiverViewWasIncluded personalCareDecision) ∧
    no (caregiverViewToBeIncluded { personalCareDecision with matter := assetScopeMatter }) := by decide

theorem daily_power_depends_on_length_equivalence_and_actual_restriction :
    yes (fosterDailyPower daily) ∧
    no (fosterDailyPower { daily with care := { foster with legallyLongerStayWithFosterPerson := .no } }) ∧
    yes (equivalentFosterDailyPower { daily with care := institutional }) ∧
    openBy (fosterDailyPower { daily with restrictionHistoryComplete := .unknown }) ∧
    no (fosterDailyPower { daily with restrictions := [limitation] }) ∧
    yes (fosterDailyPower { daily with restrictions := [{ limitation with coversMatter := some "Andere Frage" }] }) ∧
    yes (fosterDailyPower { daily with restrictions := [{ limitation with recipient := "Andere Person" }] }) ∧
    yes (fosterDailyPower { daily with restrictions := [{ limitation with necessaryForWardsWelfare := .no }] }) ∧
    yes (fosterDailyPower { daily with restrictions := [{ limitation with effectiveEnd := caseAct 45 }] }) := by decide

theorem emergency_and_notice_have_their_own_time_and_kind :
    no (fosterDailyPower emergency.decision) ∧
    yes (emergencyPowerExercised emergency) ∧ yes (emergencyNoticePerformed emergency) ∧
    no (emergencyPowerExercised { emergency with dangerInDelayAtThatAct := .no }) ∧
    yes (emergencyPowerExercised { emergency with noticeActuallyPrompt := .no }) ∧
    no (emergencyNoticePerformed { emergency with noticeActuallyPrompt := .no }) ∧
    no (emergencyPowerExercised { emergency with decision := { emergency.decision with restrictions := [limitedEmergency] } }) ∧
    yes (emergencyPowerExercised { emergency with decision := {
      emergency.decision with restrictions := [emergencyRestrictionAt 30] } }) ∧
    openBy (emergencyPowerExercised { emergency with decision := {
      emergency.decision with restrictions := [emergencyRestrictionAt 25] } }) ∧
    yes (emergencyPowerExercised { emergency with decision := {
      emergency.decision with restrictions := [{ emergencyRestrictionAt 21 with effectiveEnd := caseAct 24 }] } }) := by decide

theorem emergency_and_notice_need_exact_historical_office_evidence :
    yes (emergencyPowerExercised afterFosterOffice) ∧
    yes (emergencyNoticePerformed afterFosterOffice) ∧
    openBy (emergencyPowerExercised { afterFosterOffice with careAtEmergency := none }) ∧
    openBy (emergencyNoticePerformed { afterFosterOffice with officeAtNotice := some (officeRecord 27) }) ∧
    no (emergencyNoticePerformed { afterFosterOffice with officeAtNotice := some (officeRecord 26 .no) }) ∧
    openBy (emergencyPowerExercised { afterFosterOffice with decision := {
      afterFosterOffice.decision with restrictions := [{ limitedEmergency with officeAtDeclaration := none }] } }) := by decide

theorem asset_duties_and_inventory_use_exact_statutory_scopes :
    yes (assetPrinciplesWereObserved assets) ∧ yes (assetProtectionPerformed assets) ∧
    no (assetPrinciplesWereObserved { assets with economicManagementPrinciplesConsidered := .no }) ∧
    yes (correspondingAssetDuty dutyReference) ∧ no (correspondingAssetDuty { dutyReference with paragraphPart := some 6 }) ∧
    yes (correspondingAssetDuty { dutyReference with paragraph := 1841, paragraphPart := none }) ∧
    no (correspondingAssetDuty { dutyReference with paragraph := 1838, paragraphPart := none }) ∧
    yes (correctInventoryReference inventory) ∧ no (correctInventoryReference { inventory with inventoryAt := some 8 }) ∧
    yes (courtOwesInventoryDisclosure { inventory with listsAssetsHeldAtArrangement := .no }) ∧
    yes (inventoryDisclosurePerformed inventory) ∧
    openBy (courtOwesInventoryDisclosure { inventory with wardDevelopmentAllowsReading := .unknown }) ∧
    no (courtOwesInventoryDisclosure { inventory with disclosureConflictsWithWelfare := .yes }) := by decide

theorem gift_prohibition_yields_only_to_covered_exception :
    yes (giftFromWardAssetsProhibited gift) ∧
    yes (giftBarException { gift with fulfilsMoralObligation := .yes }) ∧
    no (giftFromWardAssetsProhibited { gift with fulfilsMoralObligation := .yes }) ∧
    yes (giftBarException { gift with accordsWithDecency := .yes }) ∧
    openBy (giftFromWardAssetsProhibited { gift with accordsWithDecency := .unknown }) ∧
    no (giftFromWardAssetsProhibited { gift with isThisGiftOnBehalfOfWard := .no }) := by decide

theorem general_applicability_and_the_replaced_ground_are_separate :
    yes (generalTransactionApprovalRequired anotherBusiness) ∧
    no (generalTransactionApprovalRequired contract) ∧
    no (generalTransactionApprovalRequired { anotherBusiness with generalGrounds := [⟨"Anlage-2", .alternativeInvestment1848, .yes⟩] }) ∧
    yes (generalTransactionApprovalRequired { anotherBusiness with generalGrounds := [⟨"Anlage-1", .otherUnder1854 7, .yes⟩] }) ∧
    no (generalTransactionApprovalRequired { anotherBusiness with generalGrounds := [⟨"Anlage-1", .otherUnder1854 8, .yes⟩] }) ∧
    yes (smallRecurringContractException commercialLease) ∧
    no (recurringContractApprovalRequired commercialLease) ∧ yes (assetTransactionApprovalRequired commercialLease) := by decide

theorem repeated_performance_requires_actual_post_majority_duration_and_no_exception :
    yes (recurringContractApprovalRequired contract) ∧
    no (assetTransactionApprovalRequired { contract with recurring := { recurring with durationAfterMajority := .atMostOneYear } }) ∧
    yes (smallRecurringContractException { contract with recurring := { recurring with smallEconomicSignificance := .yes } }) ∧
    no (assetTransactionApprovalRequired { contract with recurring := { recurring with smallEconomicSignificance := .yes } }) ∧
    yes (terminableRecurringContractException { contract with recurring := timelyTermination }) ∧
    no (assetTransactionApprovalRequired { contract with recurring := timelyTermination }) ∧
    yes (assetTransactionApprovalRequired { contract with recurring := { timelyTermination with terminationWithoutOwnDisadvantage := .no } }) ∧
    openBy (assetTransactionApprovalRequired { contract with recurring := { timelyTermination with terminationWithoutOwnDisadvantage := .unknown } }) := by decide

theorem entitled_substantive_court_grant_and_actual_adult_approval_are_independent :
    yes (mustApproveAssetTransaction assessment) ∧
    no (mustApproveAssetTransaction { assessment with contradictsEconomicManagement := .yes }) ∧
    openBy (mustApproveAssetTransaction { assessment with contradictsProtectingAndPreservingAssets := .unknown }) ∧
    yes (correspondingAssetApprovalProcedure history) ∧ yes (familyCourtApprovalBecameEffective history) ∧
    yes (familyCourtApprovalBecameEffective { history with facts := { assessment with contradictsGrowingAutonomyNeeds := .unknown } }) ∧
    yes (personalApprovalAfterMajoritySubstitutes adult) ∧
    no (personalApprovalAfterMajoritySubstitutes history) ∧
    no (personalApprovalAfterMajoritySubstitutes { adult with adultApproval := act "K" "Anderer Vertrag" 59 }) ∧
    openBy (personalApprovalAfterMajoritySubstitutes { adult with adultApproval := act "K" "Pacht-1" 55 }) := by decide

theorem approval_checks_the_guardians_authority_at_the_historical_transaction :
    no (personalApprovalAfterMajoritySubstitutes actBeforeAppointment) ∧
    no (familyCourtApprovalBecameEffective { history with
      transactionPerformed := actBeforeAppointment.transactionPerformed,
      transactionScopeAtAct := actBeforeAppointment.transactionScopeAtAct }) ∧
    openBy (personalApprovalAfterMajoritySubstitutes { adult with transactionScopeAtAct := none }) ∧
    openBy (familyCourtApprovalBecameEffective { history with transactionScopeAtAct := none }) ∧
    yes (personalApprovalAfterMajoritySubstitutes { adult with facts := { adult.facts with
      transaction := { contract with asset := { assets with
        scope := { assetScopeMatter with office := officeRecord 65 .no } } } } }) := by decide

theorem adult_approval_distinguishes_contracts_and_both_unilateral_routes :
    yes (personalApprovalAfterMajoritySubstitutes adult) ∧
    yes (assetTransactionApprovalRequired privateRelease.facts.transaction) ∧
    no (familyCourtApprovalBecameEffective privateRelease) ∧
    no (personalApprovalAfterMajoritySubstitutes privateRelease) ∧
    yes (personalApprovalAfterMajoritySubstitutes (successionInCourt .yes)) ∧
    no (personalApprovalAfterMajoritySubstitutes (successionInCourt .no)) ∧
    openBy (personalApprovalAfterMajoritySubstitutes (successionInCourt .unknown)) ∧
    openBy (personalApprovalAfterMajoritySubstitutes { adult with regime := .unknown }) := by decide

private def demo (id description : String) (asOf : Tick) (findings : List (Branch String)) : PackageCase :=
  { id := "VORMUNDVERMOEGEN-" ++ id, description, findings, asOf := some asOf }

def cases : List PackageCase := [
  demo "CARE-RELATIONSHIP" "F ist die Pflegeperson von K. V bezieht Belange und Auffassung von F bei der Personensorge ein. Information und Zusammenarbeit sind belegt." 50
    (caregivingBranches personalCareDecision),
  demo "CARE-COOPERATION-UNPROVEN" "Die Pflegebeziehung zu F ist belegt. Ob beide sich tatsächlich gegenseitig informiert und zusammengearbeitet haben, bleibt offen." 50
    (caregivingBranches { personalCareDecision with care := { foster with mutualInformationAndCooperationActuallyPerformed := .unknown } }),
  demo "CARE-PROPERTY-NOT-PERSONAL" "F ist Pflegeperson für K. Bei der bezeichneten Entscheidung geht es um Vermögenssorge." 50
    (caregivingBranches { personalCareDecision with matter := assetScopeMatter }),
  demo "CARE-FACILITY" "F betreut und erzieht K in einer Einrichtung über Tag und Nacht." 50
    (caregivingBranches { personalCareDecision with care := institutional }),
  demo "CARE-FACILITY-NO-EDUCATION" "F betreut K in der Einrichtung. Die Erziehung übernimmt ausdrücklich eine andere Person." 50
    (caregivingBranches { personalCareDecision with care := { institutional with educatesWardInThisSetting := .no } }),
  demo "CARE-OTHER-HOUSING" "F betreut und erzieht K in der bezeichneten sonstigen Wohnform." 50
    (caregivingBranches { personalCareDecision with care := { institutional with role := .otherHousingForm } }),
  demo "CARE-INTENSIVE" "F hat die intensive sozialpädagogische Betreuung von K übernommen." 50
    (caregivingBranches { personalCareDecision with care := { institutional with
      role := .intensiveSocialEducationalCare, hasTakenOnIntensiveCare := .yes } }),
  demo "DAILY-ORDINARY" "K lebt über längere Zeit bei F. Die bezeichnete Schulfrage ist rechtlich als Angelegenheit des täglichen Lebens eingeordnet." 50
    (fosterPowerBranches daily),
  demo "DAILY-SHORT-STAY" "K lebt bei F, aber nach der rechtlichen Fallbeurteilung ausdrücklich nicht für längere Zeit." 50
    (fosterPowerBranches { daily with care := { foster with legallyLongerStayWithFosterPerson := .no } }),
  demo "DAILY-EQUIVALENT-ROLE" "Die längerfristige Betreuung und Erziehung in der Einrichtung über Tag und Nacht trägt die entsprechende Alltagsbefugnis von F." 50
    (fosterPowerBranches { daily with care := institutional }),
  demo "DAILY-RESTRICTION-UNKNOWN" "Der längere Aufenthalt und die Alltagssache stehen fest. Sonstige wirksame Beschränkungen sind noch nicht abschließend geprüft." 50
    (fosterPowerBranches { daily with restrictionHistoryComplete := .unknown }),
  demo "DAILY-RESTRICTED" "V erklärt gegenüber F t32 eine für K erforderliche Beschränkung der Alltagsbefugnis gerade für die Schulfrage." 50
    (fosterPowerBranches { daily with restrictions := [limitation] }),
  demo "DAILY-RESTRICTION-OTHER-RECIPIENT" "Die erforderliche Erklärung geht allein einer anderen Person zu. Die übrige Akte für F ist vollständig." 50
    (fosterPowerBranches { daily with restrictions := [{ limitation with recipient := "P" }] }),
  demo "DAILY-RESTRICTION-OTHER-MATTER" "Die erforderliche Erklärung gegenüber F erfasst ausdrücklich eine andere Angelegenheit. Weitere Einschränkungen sind ausgeschlossen." 50
    (fosterPowerBranches { daily with restrictions := [{ limitation with coversMatter := some "Andere Frage" }] }),
  demo "DAILY-RESTRICTION-LACKS-WELFARE-GROUND" "Die Erklärung geht F zu, die Einschränkung ist aber nach der konkreten rechtlichen Einordnung für das Wohl des Kindes nicht erforderlich." 50
    (fosterPowerBranches { daily with restrictions := [{ limitation with necessaryForWardsWelfare := .no }] }),
  demo "DAILY-RESTRICTION-ENDED" "Die konkrete t32 zugegangene Einschränkung wurde t45 wirksam beendet." 50
    (fosterPowerBranches { daily with restrictions := [{ limitation with effectiveEnd := caseAct 45 }] }),
  demo "EMERGENCY-NOT-DAILY" "F nimmt t25 bei Gefahr im Verzug eine zum Wohl des Kindes notwendige Rechtshandlung außerhalb der Alltagssorge vor. Sie unterrichtet V t26 unverzüglich." 50
    (fosterPowerBranches emergency.decision ++ emergencyBranches emergency),
  demo "EMERGENCY-NOTICE-OMITTED" "F durfte die notwendige Eilrechtshandlung vornehmen. Die unverzügliche Unterrichtung des Vormunds ist ausdrücklich verneint." 50
    (emergencyBranches { emergency with noticeActuallyPrompt := .no }),
  demo "EMERGENCY-RESTRICTION-BEFORE" "Die Einschränkung erfasst die Eilbefugnis für genau diese Sache und wurde vor der Eilrechtshandlung t25 rechtlich wirksam." 50
    (emergencyBranches { emergency with decision := { emergency.decision with restrictions := [limitedEmergency] } }),
  demo "EMERGENCY-RESTRICTION-LATER" "Die Eilrechtshandlung ist t25 erfolgt. Die zugeordnete Beschränkung wurde erst t30 wirksam." 50
    (emergencyBranches { emergency with decision := { emergency.decision with restrictions := [emergencyRestrictionAt 30] } }),
  demo "EMERGENCY-RESTRICTION-SAME-MARK" "Erklärung und Eilrechtshandlung tragen die gleiche Zeitmarke t25. Ein früherer Zugang der Erklärung bleibt ungeklärt." 50
    (emergencyBranches { emergency with decision := { emergency.decision with restrictions := [emergencyRestrictionAt 25] } }),
  demo "EMERGENCY-FORMER-OFFICE" "F nahm die Eilrechtshandlung t25 vor und unterrichtete V t26. Vormundschaft und Pflegeverhältnis waren zu den jeweiligen Ereignissen belegt und sind t50 beendet." 50
    (emergencyBranches afterFosterOffice),
  demo "EMERGENCY-HISTORICAL-CARE-OPEN" "Die Eilrechtshandlung t25 und Unterrichtung t26 sind dokumentiert. Die Akte zum t50 beendeten Amt enthält keinen Amts- und Pflegebefund für t25." 50
    (emergencyBranches { afterFosterOffice with careAtEmergency := none }),
  demo "EMERGENCY-HISTORICAL-NOTICE-BOUND" "Das Amt von V ist bei der Eilrechtshandlung t25 belegt. Bei der Mitteilung t26 ist V für K nachweislich bereits aus dem Amt." 50
    (emergencyBranches { afterFosterOffice with officeAtNotice := some (officeRecord 26 .no) }),
  demo "ASSETS-SAFEGUARDED" "V berücksichtigt Wohl und wachsende Selbständigkeit von K sowie Grundsätze wirtschaftlicher Verwaltung. Seine konkrete Schutzhandlung ist belegt." 50
    (assetBranches assets (some dutyReference)),
  demo "ASSETS-MANAGEMENT-VIOLATION" "V hat den konkret erforderlichen wirtschaftlichen Maßstab ausdrücklich nicht berücksichtigt. Seine Vermögenssorgepflicht steht fest." 50
    (assetBranches { assets with economicManagementPrinciplesConsidered := .no }),
  demo "ASSETS-REFERENCE-1838" "Geprüft ist, ob der ergänzende Verweis § 1838 BGB einschließt." 50
    (assetBranches assets (some { dutyReference with paragraph := 1838, paragraphPart := none })),
  demo "ASSETS-REFERENCE-1835-SIX" "Geprüft ist allein die Verweisung auf § 1835 Absatz 6. § 1798 Absatz 2 regelt die Kenntnisgabe des Mündels gesondert." 50
    (assetBranches assets (some { dutyReference with paragraphPart := some 6 })),
  demo "INVENTORY-POINT-OF-ARRANGEMENT" "Das Gericht ordnet die Vormundschaft t5 an. Das wirksame Amt folgt t8. Das vorgelegte Verzeichnis erfasst das Vermögen t5 und wird K im gesetzlich geprüften Umfang mitgeteilt." 50
    (inventoryBranches inventory),
  demo "INVENTORY-APPOINTMENT-AS-WRONG-DATE" "Die Vormundschaft ist t5 angeordnet. Das Verzeichnis bildet nur den Vermögensstand bei t8 ab." 50
    (inventoryBranches { inventory with inventoryAt := some 8 }),
  demo "INVENTORY-INCOMPLETE-DISCLOSURE" "V hat ein unvollständiges Vermögensverzeichnis vorgelegt. Die gesetzliche Kenntnisgabe des geprüften Umfangs bleibt bei bejahten Voraussetzungen möglich und geboten." 50
    (inventoryBranches { inventory with listsAssetsHeldAtArrangement := .no }),
  demo "INVENTORY-DEVELOPMENT-OPEN" "V hat das vollständige Verzeichnis vorgelegt. Die altersbezogene Fähigkeit zu seiner Kenntnisnahme bleibt offen." 50
    (inventoryBranches { inventory with wardDevelopmentAllowsReading := .unknown }),
  demo "INVENTORY-WELFARE-BAR" "Der beabsichtigte offenzulegende Umfang widerspricht nach der Fallfeststellung dem Wohl von K." 50
    (inventoryBranches { inventory with disclosureConflictsWithWelfare := .yes }),
  demo "GIFT-PROHIBITED" "V beabsichtigt als Vertreter von K aus dessen Vermögen eine Schenkung. Die beiden Ausnahmen sind ausdrücklich verneint." 50
    (giftBranches gift),
  demo "GIFT-MORAL-DUTY" "V beabsichtigt eine Schenkung im Namen von K. Der rechtliche Befund zur sittlichen Pflicht gerade bei dieser Schenkung ist belegt." 50
    (giftBranches { gift with fulfilsMoralObligation := .yes }),
  demo "GIFT-DECENCY" "Für genau die beabsichtigte Schenkung im Namen von K ist die gesetzlich gemeinte Rücksicht des Anstands bestätigt." 50
    (giftBranches { gift with accordsWithDecency := .yes }),
  demo "GIFT-EXCEPTION-OPEN" "Die Schenkung aus dem Vermögen von K ist bezeichnet. Ob die Anstandsausnahme greift, bleibt offen." 50
    (giftBranches { gift with accordsWithDecency := .unknown }),
  demo "APPROVAL-ALTERNATIVE-ASSET-INVESTMENT" "Der beabsichtigten Anlage ist der Tatbestand aus § 1848 mit geprüften Ausnahmen rechtlich zugeordnet." 65
    (assetApprovalBranches { history with facts := { assessment with transaction := anotherBusiness } }),
  demo "APPROVAL-FOREIGN-TRANSACTION" "Der gesetzliche Genehmigungsbefund zur anderen Anlage gilt innerhalb derselben Akte. Geprüft wird die davon verschiedene Anlage 1." 65
    (assetApprovalBranches { history with facts := { assessment with transaction := { anotherBusiness with generalGrounds :=
      [⟨"Anlage-2", .alternativeInvestment1848, .yes⟩] } } }),
  demo "APPROVAL-1854-NO7" "Der anwendbare Tatbestand § 1854 Nummer 7 ist der konkreten Anlageposition zugeordnet." 65
    (assetApprovalBranches { history with facts := { assessment with transaction := { anotherBusiness with generalGrounds :=
      [⟨"Anlage-1", .otherUnder1854 7, .yes⟩] } } }),
  demo "APPROVAL-1854-NO8" "Geprüft wird allein, ob eine bestätigte Zuordnung zu § 1854 Nummer 8 über § 1799 Absatz 1 einen Genehmigungstatbestand trägt." 65
    (assetApprovalBranches { history with facts := { assessment with transaction := { anotherBusiness with generalGrounds :=
      [⟨"Anlage-1", .otherUnder1854 8, .yes⟩] } } }),
  demo "APPROVAL-RECURRING" "Der Pachtvertrag läuft nach Eintritt der Volljährigkeit länger als ein Jahr. Keine der beiden Ausnahmen greift." 65
    (assetApprovalBranches history),
  demo "APPROVAL-RECURRING-ONE-YEAR" "Der Pachtvertrag läuft bei insgesamt längerer Dauer nach Eintritt der Volljährigkeit nur genau ein Jahr weiter." 65
    (assetApprovalBranches { history with facts := { assessment with transaction := { contract with recurring :=
      { recurring with durationAfterMajority := .atMostOneYear } } } }),
  demo "APPROVAL-RECURRING-LOW-VALUE" "Der länger laufende Vertrag ist rechtlich von geringer wirtschaftlicher Bedeutung für K. Weitere Genehmigungstatbestände sind ausgeschlossen." 65
    (assetApprovalBranches { history with facts := { assessment with transaction := { contract with recurring :=
      { recurring with smallEconomicSignificance := .yes } } } }),
  demo "APPROVAL-COMMERCIAL-LEASE" "Die geringe wirtschaftliche Bedeutung trägt die Ausnahme vom besonderen wiederkehrenden Tatbestand. § 1853 Satz 1 Nummer 2 ist für den Betriebspachtvertrag eigenständig festgestellt." 65
    (assetApprovalBranches { history with facts := { assessment with transaction := commercialLease } }),
  demo "APPROVAL-TERMINABLE-BY-19" "Nach Eintritt der Volljährigkeit kann K den Vertrag ohne eigene Nachteile rechtzeitig spätestens zum Ablauf des 19. Lebensjahres beenden." 65
    (assetApprovalBranches { history with facts := { assessment with transaction := { contract with recurring := timelyTermination } } }),
  demo "APPROVAL-TERMINATION-DISADVANTAGE" "Eine Kündigung bis zur gesetzlichen Altersgrenze ist möglich. Sie geht rechtlich mit eigenen Nachteilen für K einher." 65
    (assetApprovalBranches { history with facts := { assessment with transaction := { contract with recurring :=
      { timelyTermination with terminationWithoutOwnDisadvantage := .no } } } }),
  demo "APPROVAL-TERMINATION-OPEN" "Die rechtlich bestätigt mögliche rechtzeitige Kündigung von K könnte mit eigenen Nachteilen einhergehen. Der Nachteilsbefund bleibt offen." 65
    (assetApprovalBranches { history with facts := { assessment with transaction := { contract with recurring :=
      { timelyTermination with terminationWithoutOwnDisadvantage := .unknown } } } }),
  demo "GRANT-ECONOMIC-CONFLICT" "Das Geschäft widerspricht den Grundsätzen wirtschaftlicher Verwaltung. Ein gerichtlicher Genehmigungsbeschluss ist ausdrücklich nicht erteilt." 65
    (assetApprovalBranches { history with
      facts := { assessment with contradictsEconomicManagement := .yes },
      effectiveFamilyCourtGrant := noAct "V" "Pacht-1", confirmedCorrespondingApprovalProcedure := .no }),
  demo "GRANT-ORDER-AND-SUBSTANCE-SEPARATE" "Die wirksame gerichtliche Genehmigung t44 ist belegt. Die materielle Einordnung der wachsenden Selbständigkeit bleibt davon getrennt offen." 65
    (assetApprovalBranches { history with facts := { assessment with contradictsGrowingAutonomyNeeds := .unknown } }),
  demo "GRANT-ADULT-APPROVAL" "V handelt t35. K wird t55 volljährig und genehmigt dieselbe Angelegenheit t59 persönlich." 65
    (assetApprovalBranches adult),
  demo "GRANT-ADULT-ACT-BEFORE-OFFICE" "V nimmt t7 ein Geschäft vor, das bei bestehendem Amt der Genehmigung bedürfte. Die Bestellung wird t8 wirksam. K wird t55 volljährig und gibt t59 persönlich eine Erklärung zu diesem Geschäft ab." 65
    (assetApprovalBranches actBeforeAppointment),
  demo "GRANT-HISTORICAL-AUTHORITY-OPEN" "Die Akte belegt das Geschäft t35 und die persönliche Erklärung von K bei t59. Ob V bei t35 in der Vermögenssache zuständig war, bleibt offen." 65
    (assetApprovalBranches { adult with transactionScopeAtAct := none }),
  demo "GRANT-PRIVATE-UNILATERAL-ACT" "V erklärt t35 ohne Vorabgenehmigung gegenüber einem anderen die Aufhebung einer Sicherheit für die Forderung von K. Die Fallakte behauptet eine wirksame eigene Genehmigung durch K bei t59." 65
    (assetApprovalBranches privateRelease),
  demo "GRANT-JUDICIAL-UNILATERAL-ACT" "V erklärt t35 die Ausschlagung gegenüber dem Nachlassgericht. Für Ks persönliche Erklärung t59 ist der konkrete Verfahrensweg nach § 1858 Absatz 3 rechtlich geprüft und ihre Wirksamkeit bestätigt." 65
    (assetApprovalBranches (successionInCourt .yes)),
  demo "GRANT-JUDICIAL-UNILATERAL-PROCEDURE-OPEN" "V erklärt t35 die Ausschlagung gegenüber dem Nachlassgericht. Ob Ks persönliche Erklärung t59 im Verfahren der Ausschlagung rechtlich wirksam geworden ist, bleibt offen." 65
    (assetApprovalBranches (successionInCourt .unknown)),
  demo "GRANT-ADULT-SAME-TICK" "Volljährigkeit und die behauptete eigene Genehmigung derselben Angelegenheit tragen beide t55. Die Reihenfolge ist offen." 65
    (assetApprovalBranches { adult with adultApproval := act "K" "Pacht-1" 55 }),
  demo "GRANT-MAJORITY-NO-DECLARATION" "K ist seit t55 volljährig. Es gibt weder eine effektive gerichtliche Genehmigung noch eine eigene Genehmigung von K." 65
    (assetApprovalBranches { adult with adultApproval := noAct "K" "Pacht-1", adultApprovalLegallyEffectiveForTransaction := .no })
]

def package : Package := {
  id := "guardianship-foster-and-assets"
  title := "Pflegepersonen, Vermögenssorge und Genehmigung nach §§ 1796–1800 BGB"
  cases
}

end GermanLegalLean.BGB.GuardianshipFosterAndAssets
