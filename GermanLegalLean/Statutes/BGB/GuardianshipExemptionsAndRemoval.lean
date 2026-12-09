import GermanLegalLean.Statutes.BGB.GuardianshipFosterAndAssets

namespace GermanLegalLean.BGB.GuardianshipExemptionsAndRemoval

open GuardianshipAppointment
  (WardCase CaseAct Appointment Candidate CandidateKind OrderKind orderClass professionalCategory
   associationEmployeeCategory associationInterimCategory youthOfficeCategory volunteerPriority GuardianPriority)
open GuardianshipSelectionAndOfficial (WillStanding RestrictionFacts parentNominationFor disqualificationGroundForBypass)
open GuardianshipDutiesAndCare (WardOffice activeOffice MatterAct)
open KinshipAndParentage (Event)

private def automaticExemptionId := "bgb.1801.1.1.corresponding-statutory-exemptions"
private def discretionaryExemptionId := "bgb.1801.2.1.court-exemption-on-request-without-asset-risk"
private def correspondingExemptionId := "bgb.1801.2.2.corresponding-exemption-grounds-and-scopes"
private def parentExemptionId := "bgb.1801.3.1.parents-exempt-nominated-guardian"
private def assetOverviewId := "bgb.1801.3.2.corresponding-annual-overview-and-longer-interval"
private def withdrawExemptionId := "bgb.1801.4.1.court-withdraws-exemption-on-loss-of-basis-or-risk"
private def adviseId := "bgb.1802.1.1.family-court-supports-and-advises"
private def volunteerInstructionId := "bgb.1802.1.2.corresponding-instruction-of-volunteer"
private def overallOversightId := "bgb.1802.2.1.supervision-of-entire-guardianship"
private def oversightStandardId := "bgb.1802.2.2.guardians-duties-and-ward-rights"
private def correspondingOversightId := "bgb.1802.2.3.corresponding-supervision-and-protective-rules"
private def insuranceId := "bgb.1802.2.4.court-may-require-damage-insurance"
private def hearWardId := "bgb.1803.1.1.personal-hearing-on-indications-of-duty-breach"
private def discussWithWardId := "bgb.1803.1.2.personal-discussion-of-reports-account-and-changes"
private def inviteGuardianId := "bgb.1803.1.2.guardian-may-join-discussion"
private def removalRequiredId := "bgb.1804.1.1.mandatory-removal-grounds"
private def risksInterestsOrWelfareId := "bgb.1804.1.1.1.continuation-would-jeopardize-wards-interests-or-welfare"
private def volunteerReplacementId := "bgb.1804.1.1.2.qualified-volunteer-unless-removal-conflicts-with-welfare"
private def employmentEndedId := "bgb.1804.1.1.3.association-guardian-leaves-employment"
private def disqualificationLearnedId := "bgb.1804.1.1.4.later-known-or-occurring-disqualification"
private def otherImportantReasonId := "bgb.1804.1.1.5.other-important-reason"
private def removalOnRequestId := "bgb.1804.2.1.additional-mandatory-removal-on-request"
private def unreasonableContinuationId := "bgb.1804.2.1.1.later-unreasonableness-and-guardians-request"
private def associationRequestId := "bgb.1804.2.1.2.association-requests-employees-removal"
private def welfareChangeId := "bgb.1804.3.1.regular-removal-on-request-for-welfare"
private def opposingWillAndPriorityId := "bgb.1804.3.2.consider-opposing-will-and-volunteer-priority"
private def applicationByGuardianId := "bgb.1804.3.3.1.incumbent-can-request-removal"
private def applicationBySuccessorId := "bgb.1804.3.3.2.prospective-successor-can-request-removal"
private def applicationByWardId := "bgb.1804.3.3.3.ward-from-fourteen-can-request-removal"
private def applicationByAnotherId := "bgb.1804.3.3.4.person-asserting-wards-legitimate-interest-can-request-removal"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]
private def absent (source label : String) (value : Evidence) : Guard := .deny (fact source label value)

private def named (source label expected actual : String) : Guard :=
  if expected.isEmpty || actual.isEmpty then fact source (label ++ " · Zuordnung offen") .unknown
  else .check label (expected == actual)

private def sameWardCase (a b : WardCase) : Guard :=
  .check "Kind und gerichtlicher Zuordnungsfall stimmen überein" (a.ward == b.ward && a.docket == b.docket)

private def officeAt (f : WardOffice) (t : Tick) : WardOffice :=
  { f with case := { f.case with asOf := t } }

private def ordered (earlier later : Event) (source label : String) (strict : Bool := true) : Guard :=
  match earlier.time, later.time with
  | some a, some b =>
    if a > b then fact source (label ++ " · widersprüchliche Reihenfolge") .disputed else
    if strict && a == b then fact source (label ++ " · gleiche Zeitmarke") .unknown else .top
  | _, _ => fact source (label ++ " · Zeitpunkt offen") .unknown

private def ageAtLeast (years : Option Nat) (least : Nat) (source label : String) : Guard :=
  match years with
  | some age => .check s!"{label} ({age} ≥ {least})" (age ≥ least)
  | none => fact source label .unknown

private def earlierThan (earlier later : Event) (source label : String) : Guard :=
  match earlier.time, later.time with
  | some a, some b =>
    if a == b then fact source (label ++ " · gleiche Zeitmarke") .unknown else .check label (a < b)
  | _, _ => fact source (label ++ " · Zeitpunkte offen") .unknown

inductive AssetRestriction where
  | courtMonitoredInvestment1841 | investmentAccountBlocking1845 | securitiesOrStorageBlocking1845
  | alternativeInvestment1848 | paymentOrDeliveryRight1849 | securities1849 | storedValuable1849
  | obligationToDisposal1849SentenceTwo | accountDuty1865 (paragraph : Nat) | otherApproval1854 (number : Nat)
  | other | unknown | disputed
  deriving BEq, Repr

private def isBlockingRequirement (r : AssetRestriction) : Bool :=
  r == .investmentAccountBlocking1845 || r == .securitiesOrStorageBlocking1845

private def section1849DesignatedLimit (r : AssetRestriction) : Bool :=
  r == .paymentOrDeliveryRight1849 || r == .securities1849 || r == .obligationToDisposal1849SentenceTwo

private def qualifiedRestriction (r : AssetRestriction) (test : AssetRestriction → Bool) (source label : String) : Guard :=
  fact source label (match r with | .unknown => .unknown | .disputed => .disputed | actual => if test actual then .yes else .no)

private def annualAccountsRestriction (r : AssetRestriction) : Bool :=
  match r with | .accountDuty1865 1 => true | _ => false

private def designatedAccountsRules (r : AssetRestriction) : Bool :=
  match r with | .accountDuty1865 n => 1 ≤ n && n ≤ 4 | _ => false

structure ExemptionTarget where
  office : WardOffice
  id : String
  matter : String
  restriction : AssetRestriction
  scopeAndIdentitiesQualified : Evidence := .unknown
  deriving Repr

private def exemptionTarget (f : ExemptionTarget) (source : String) : Guard :=
  .all [activeOffice f.office source,
    .check "Bezeichnete Vermögensbeschränkung oder Pflicht ist auf einen bestimmten Umfang bezogen"
      (!f.id.isEmpty && !f.matter.isEmpty),
    fact source "Diese Vermögenspflicht betrifft in ihrem gesetzlich bezeichneten Umfang genau den jeweiligen Mündel und Vormund"
      f.scopeAndIdentitiesQualified]

def statutoryExemptRole (f : WardOffice) (source : String) : Guard :=
  .all [activeOffice f source,
    .any [youthOfficeCategory f.holder source, associationEmployeeCategory f.holder, associationInterimCategory f.holder]]

def statutoryExemption (f : ExemptionTarget) : Guard :=
  .all [exemptionTarget f automaticExemptionId, statutoryExemptRole f.office automaticExemptionId,
    qualifiedRestriction f.restriction
      (fun r => isBlockingRequirement r || section1849DesignatedLimit r || designatedAccountsRules r)
      automaticExemptionId "Bezeichnete Pflicht fällt genau unter die gesetzliche Befreiung aus § 1859 Absatz 1 Satz 1"]

structure CourtExemptionFacts where
  target : ExemptionTarget
  request : MatterAct := {}
  wardAssetsEndangered : Evidence := .unknown
  amountsWithoutLandAndDebts : Option Nat := none
  amountLegallyCalculatedWithoutLandAndDebts : Evidence := .unknown
  businessOperationsConnected : Evidence := .unknown
  specialManagementReasons : Evidence := .unknown
  portfolioRequiresFrequentTrades : Evidence := .unknown
  sufficientCapitalMarketKnowledge : Evidence := .unknown
  sufficientCapitalMarketExperience : Evidence := .unknown
  actualOrder : MatterAct := {}
  effectiveOrder : MatterAct := {}
  courtGrantedExactRequestedExtent : Evidence := .unknown
  deriving Repr

private def judicialApplicationScope (f : CourtExemptionFacts) : Guard :=
  .all [exemptionTarget f.target discretionaryExemptionId,
    f.request.by f.target.office.case f.target.office.holder.id f.target.id discretionaryExemptionId
      "Der Vormund hat für genau den geprüften Umfang Befreiung beantragt",
    absent discretionaryExemptionId "Eine Gefährdung des Mündelvermögens ist durch die beantragte Befreiung zu besorgen"
      f.wardAssetsEndangered]

def smallEstateUnder1860 (f : CourtExemptionFacts) : Guard :=
  .all [qualifiedRestriction f.target.restriction
      (fun r => r == .courtMonitoredInvestment1841 || isBlockingRequirement r || r == .alternativeInvestment1848 ||
        section1849DesignatedLimit r)
      correspondingExemptionId "Bezeichnete Beschränkung fällt unter § 1860 Absatz 1",
    fact correspondingExemptionId "Bewertungsumfang lässt Immobilien und Verbindlichkeiten außer Betracht"
      f.amountLegallyCalculatedWithoutLandAndDebts,
    match f.amountsWithoutLandAndDebts with
    | some cents => .check s!"Rechtlich bestimmter Vermögenswert überschreitet nicht 6.000 Euro ({cents} Cent)" (cents ≤ 600000)
    | none => fact correspondingExemptionId "Anzusetzender Vermögenswert ist rechtlich bestimmt" .unknown]

def businessOrManagementUnder1860 (f : CourtExemptionFacts) : Guard :=
  let exemptible (r : AssetRestriction) := r == .alternativeInvestment1848 || section1849DesignatedLimit r ||
    match r with | .otherApproval1854 n => 2 ≤ n && n ≤ 5 | _ => false
  .all [qualifiedRestriction f.target.restriction exemptible correspondingExemptionId
      "Bezeichnete Beschränkung fällt unter § 1860 Absatz 2",
    .any [fact correspondingExemptionId "Vermögensverwaltung ist mit dem Betrieb eines Erwerbsgeschäfts verbunden"
        f.businessOperationsConnected,
      fact correspondingExemptionId "Besondere Gründe gerade dieser Vermögensverwaltung erfordern die Befreiung"
        f.specialManagementReasons]]

def frequentTradesUnder1860 (f : CourtExemptionFacts) : Guard :=
  .all [qualifiedRestriction f.target.restriction
      (fun r => r == .securitiesOrStorageBlocking1845 || r == .alternativeInvestment1848 || section1849DesignatedLimit r)
      correspondingExemptionId "Bezeichnete Beschränkung fällt unter § 1860 Absatz 3",
    fact correspondingExemptionId "Das konkrete Depot des Mündels erfordert häufige Wertpapiergeschäfte" f.portfolioRequiresFrequentTrades,
    fact correspondingExemptionId "Der Vormund hat hinreichende Kapitalmarktkenntnis" f.sufficientCapitalMarketKnowledge,
    fact correspondingExemptionId "Der Vormund hat hinreichende Kapitalmarkterfahrung" f.sufficientCapitalMarketExperience]

def courtMayExempt (f : CourtExemptionFacts) : Guard :=
  .all [judicialApplicationScope f,
    .any [smallEstateUnder1860 f, businessOrManagementUnder1860 f, frequentTradesUnder1860 f]]

def courtExemptionEffective (f : CourtExemptionFacts) : Guard :=
  let c := f.target.office.case
  let guardian := f.target.office.holder.id
  .all [exemptionTarget f.target discretionaryExemptionId,
    f.actualOrder.by c guardian f.target.id discretionaryExemptionId "Gerichtlicher Befreiungsbeschluss ist erlassen",
    f.effectiveOrder.by c guardian f.target.id discretionaryExemptionId "Gerichtliche Befreiung wurde im bezeichneten Umfang rechtlich wirksam",
    fact discretionaryExemptionId "Feststehende Wirksamkeit des Beschlusses erfasst genau den beantragten Umfang und diese Beschränkung"
      f.courtGrantedExactRequestedExtent,
    ordered f.actualOrder.act.event f.effectiveOrder.act.event discretionaryExemptionId "Wirksamkeit folgt auf den gerichtlichen Erlass" false]

structure ParentalExemptionFacts where
  target : ExemptionTarget
  nomination : WillStanding
  exemptionDispositionId : String := ""
  grantedByNominatingParent : String := ""
  sameWardAndExactExtensionInOperativeWill : Evidence := .unknown
  deriving Repr

def parentalExemption (f : ParentalExemptionFacts) : Guard :=
  let c := f.target.office.case
  let guardian := f.target.office.holder.id
  .all [exemptionTarget f.target parentExemptionId, sameWardCase c f.nomination.primary.case,
    .check "Vormundschaft und maßgebliche elterliche Benennung sind im selben Zeitpunkt beurteilt"
      (c.asOf == f.nomination.primary.case.asOf),
    parentNominationFor f.nomination guardian,
    .check "Elterliche Befreiungsverfügung ist als eigener Willensinhalt bezeichnet" !f.exemptionDispositionId.isEmpty,
    named parentExemptionId "Befreiung stammt vom nach § 1782 rechtlich geprüften benennenden Elternteil"
      f.nomination.primary.parent f.grantedByNominatingParent,
    fact parentExemptionId "Wirksame letztwillige Befreiung betrifft genau diesen benannten Vormund, denselben Mündel und die bezeichnete Pflicht"
      f.sameWardAndExactExtensionInOperativeWill,
    qualifiedRestriction f.target.restriction
      (fun r => isBlockingRequirement r || r == .alternativeInvestment1848 || section1849DesignatedLimit r ||
        annualAccountsRestriction r)
      parentExemptionId "Bezeichnete Pflicht fällt genau in den elterlichen Befreiungsumfang"]

inductive OverviewBasis where
  | statutory (release : ExemptionTarget)
  | parental (release : ParentalExemptionFacts)
  deriving Repr

def OverviewBasis.target (basis : OverviewBasis) : ExemptionTarget :=
  match basis with | .statutory f => f | .parental f => f.target

private def OverviewBasis.applies (basis : OverviewBasis) : Guard :=
  match basis with | .statutory f => statutoryExemption f | .parental f => parentalExemption f

structure AssetOverview where
  basis : OverviewBasis
  intervalOrder : MatterAct := {}
  legallyFixedIntervalYears : Option Nat := none
  noEffectiveDifferentInterval : Evidence := .unknown
  overviewSubmission : MatterAct := {}
  coversThisWardsAssetInventory : Evidence := .unknown
  deriving Repr

private def overviewSource (f : AssetOverview) : String :=
  match f.basis with | .statutory _ => automaticExemptionId | .parental _ => assetOverviewId

def longerOverviewInterval (f : AssetOverview) : Guard :=
  let source := overviewSource f
  let t := f.basis.target
  .all [f.basis.applies,
    f.intervalOrder.by t.office.case t.office.holder.id t.id source
      "Gericht hat für diesen Vermögensübersichtsvorgang einen abweichenden Zeitraum wirksam festgesetzt",
    match f.legallyFixedIntervalYears with
    | some years => .check s!"Gerichtlich bestimmter Überblickszeitraum ist länger als ein Jahr und höchstens fünf Jahre ({years} Jahre)"
        (1 < years && years ≤ 5)
    | none => fact source "Rechtlich geklärter gerichtlich angeordneter Übersichtszeitraum ist bestimmt" .unknown]

def annualOverviewOwed (f : AssetOverview) : Guard :=
  .all [f.basis.applies, .deny (longerOverviewInterval f),
    fact (overviewSource f) "Wirksame abweichende Festsetzung des Übersichtsintervalls ist abschließend ausgeschlossen"
      f.noEffectiveDifferentInterval]

def overviewActuallySubmitted (f : AssetOverview) : Guard :=
  let t := f.basis.target
  let source := overviewSource f
  .all [f.basis.applies,
    f.overviewSubmission.by t.office.case t.office.holder.id t.id source
      "Die bezeichnete Übersicht ist dem Familiengericht für den geprüften Zeitraum tatsächlich eingereicht worden",
    fact source "Übersicht betrifft den Bestand des vom Vormund verwalteten Vermögens genau dieses Mündels"
      f.coversThisWardsAssetInventory]

structure ExemptionReview where
  target : ExemptionTarget
  wasLawfullyEstablished : MatterAct := {}
  stillEffectiveBeforeReview : Evidence := .unknown
  requirementsNoLongerMet : Evidence := .unknown
  threatenedIfContinued : Evidence := .unknown
  revocationIssued : MatterAct := {}
  revocationEffective : MatterAct := {}
  deriving Repr

def mustWithdrawExemption (f : ExemptionReview) : Guard :=
  let t := f.target
  .all [exemptionTarget t withdrawExemptionId,
    f.wasLawfullyEstablished.by t.office.case t.office.holder.id t.id withdrawExemptionId
      "Die früher rechtmäßig erteilte, nun zu prüfende Befreiung ist belegt",
    fact withdrawExemptionId "Die frühere Befreiung gilt ohne die nun zu prüfende Aufhebung bislang fort"
      f.stillEffectiveBeforeReview,
    .any [fact withdrawExemptionId "Voraussetzungen der Befreiung liegen nicht mehr vor" f.requirementsNoLongerMet,
      fact withdrawExemptionId "Bei Fortgeltung dieser Befreiung ist eine Gefährdung des Mündelvermögens zu besorgen"
        f.threatenedIfContinued]]

def exemptionRevocationEffective (f : ExemptionReview) : Guard :=
  let t := f.target
  let c := t.office.case
  let holder := t.office.holder.id
  .all [exemptionTarget t withdrawExemptionId,
    f.wasLawfullyEstablished.by c holder t.id withdrawExemptionId "Rechtlicher Ursprung dieser Befreiung ist zugeordnet",
    f.revocationIssued.by c holder t.id withdrawExemptionId "Das Gericht widerruft die exakt bezeichnete Befreiung",
    ordered f.wasLawfullyEstablished.act.event f.revocationIssued.act.event withdrawExemptionId
      "Aufhebung erfolgte nach Begründung der genau bezeichneten Befreiung",
    f.revocationEffective.by c holder t.id withdrawExemptionId "Die Aufhebung dieses Befreiungsumfangs ist wirksam geworden",
    ordered f.revocationIssued.act.event f.revocationEffective.act.event withdrawExemptionId
      "Aufhebungswirkung tritt frühestens beim Erlass des Aufhebungsbeschlusses ein" false]

structure InstructionFacts where
  office : WardOffice
  currentlyLedGuardianships : Option Nat := none
  guardianshipsLegallyCountedInLastTwoYears : Option Nat := none
  legallyRelevantCountsConfirmed : Evidence := .unknown
  oralCommitment : MatterAct := {}
  informedAboutDuties : Evidence := .unknown
  directedToSupportAndAdvisoryServices : Evidence := .unknown
  instructedPromptlyAfterAppointment : Evidence := .unknown
  deriving Repr

private def moreThanOne (count : Option Nat) : Guard :=
  match count with
  | some n => .check s!"Rechtlich ermittelte Zahl liegt über einer Vormundschaft ({n})" (1 < n)
  | none => fact volunteerInstructionId "Zahl der Vormundschaften in diesem Zeitraum ist rechtlich bestimmt" .unknown

def experiencedVolunteerExempt (f : InstructionFacts) : Guard :=
  .all [activeOffice f.office volunteerInstructionId,
    GuardianshipAppointment.volunteerCategory f.office.holder,
    fact volunteerInstructionId "Die Zahlen sind für laufende Vormundschaften und den rechtlich bestimmten Zweijahreszeitraum geprüft"
      f.legallyRelevantCountsConfirmed,
    .any [moreThanOne f.currentlyLedGuardianships, moreThanOne f.guardianshipsLegallyCountedInLastTwoYears]]

def courtOwesVolunteerInstruction (f : InstructionFacts) : Guard :=
  .all [activeOffice f.office volunteerInstructionId,
    GuardianshipAppointment.volunteerCategory f.office.holder, .deny (experiencedVolunteerExempt f)]

def volunteerInstructedAndDirected (f : InstructionFacts) : Guard :=
  let c := f.office.case
  .all [courtOwesVolunteerInstruction f,
    f.oralCommitment.by c f.office.holder.id c.ward volunteerInstructionId
      "Gericht hat den Ehrenamtlichen wegen dieser Vormundschaft mündlich verpflichtet",
    match f.oralCommitment.act.event.time with
    | some t => activeOffice (officeAt f.office t) volunteerInstructionId
    | none => fact volunteerInstructionId "Amt im Zeitpunkt der Verpflichtung ist bestätigt" .unknown,
    fact volunteerInstructionId "Gericht hat über die konkreten Aufgaben unterrichtet" f.informedAboutDuties,
    fact volunteerInstructionId "Gericht hat auf Beratungs- und Unterstützungsangebote hingewiesen" f.directedToSupportAndAdvisoryServices,
    fact volunteerInstructionId "Verpflichtung und Unterrichtung erfolgten alsbald nach der Bestellungszeit"
      f.instructedPromptlyAfterAppointment]

structure SupervisionFacts where
  office : WardOffice
  adviceAboutRightsAndDutiesGiven : Evidence := .unknown
  practicalSupportGiven : Evidence := .unknown
  officeDutiesReviewed : Evidence := .unknown
  wardRightsReviewed : Evidence := .unknown
  personalAndAssetCarePrinciplesReviewed : Evidence := .unknown
  deriving Repr

def supervisionPracticedWithStatutoryStandards (f : SupervisionFacts) : Guard :=
  .all [activeOffice f.office oversightStandardId,
    fact oversightStandardId "Pflichten der konkreten Amtsführung sind in die Aufsicht einbezogen" f.officeDutiesReviewed,
    fact oversightStandardId "Rechte dieses Mündels wurden bei der Aufsicht berücksichtigt" f.wardRightsReviewed,
    fact oversightStandardId "Grundsätze und Pflichten der Personen- und Vermögenssorge wurden berücksichtigt"
      f.personalAndAssetCarePrinciplesReviewed]

structure SupervisionReference where
  office : WardOffice
  paragraph : String
  part : Option Nat := none
  relevantChildProtectionOrCourtScopeVerified : Evidence := .unknown
  legalApplicabilityInThisCase : Evidence := .unknown
  deriving Repr

def correspondingSupervisionRule (f : SupervisionReference) : Guard :=
  .all [activeOffice f.office correspondingOversightId,
    (match f.paragraph with
      | "1862" => match f.part with
        | some a => .check "Verweisung erfasst § 1862 Absatz 3 und 4" (a == 3 || a == 4)
        | none => fact correspondingOversightId "Einschlägiger Absatz des § 1862 ist bezeichnet" .unknown
      | n => .check "Verweisung erfasst darüber hinaus §§ 1863 bis 1867, § 1666, § 1666a und § 1696"
        (["1863", "1864", "1865", "1866", "1867", "1666", "1666a", "1696"].contains n)),
    fact correspondingOversightId "Sorgerechtlicher Fall, gerichtlicher Schutz oder landesrechtlicher Aufsichtsumfang sind konkret zugeordnet"
      f.relevantChildProtectionOrCourtScopeVerified,
    fact correspondingOversightId "Einschlägige Vorschrift ist im bezeichneten Fall entsprechend anwendbar"
      f.legalApplicabilityInThisCase]

structure InsuranceFacts where
  office : WardOffice
  insuranceId : String := ""
  insuranceConcernsPossibleDamageCausedByGuardianToWard : Evidence := .unknown
  order : MatterAct := {}
  deriving Repr

def courtMayOrderInsurance (f : InsuranceFacts) : Guard :=
  .all [activeOffice f.office insuranceId,
    .check "Versicherungspflicht für den bezeichneten Schadenstyp ist bestimmt" !f.insuranceId.isEmpty,
    fact insuranceId "Konkrete Versicherung erfasst mögliche Schäden des Mündels durch den Vormund"
      f.insuranceConcernsPossibleDamageCausedByGuardianToWard]

def insuranceOrderIssued (f : InsuranceFacts) : Guard :=
  .all [courtMayOrderInsurance f,
    f.order.by f.office.case f.office.holder.id f.insuranceId insuranceId
      "Familiengericht hat dem Vormund den Abschluss genau dieser Versicherung rechtswirksam aufgegeben"]

structure PersonalHearing where
  office : WardOffice
  appropriateCaseForHearing : Evidence := .unknown
  developmentIndicatesHearing : Evidence := .unknown
  indicationsOfRightsDisregardedOrInadequate : Evidence := .unknown
  indicationsOfOtherGuardiansDutyBreach : Evidence := .unknown
  hearing : MatterAct := {}
  deriving Repr

def wardMustBeHeardPersonally (f : PersonalHearing) : Guard :=
  .all [activeOffice f.office hearWardId,
    fact hearWardId "Fall ist für eine persönliche Anhörung geeignet" f.appropriateCaseForHearing,
    fact hearWardId "Persönliche Anhörung ist nach dem Entwicklungsstand dieses Mündels angezeigt" f.developmentIndicatesHearing,
    .any [fact hearWardId "Anhaltspunkte sprechen für pflichtwidrige fehlende oder ungeeignete Beachtung der Rechte des Mündels"
        f.indicationsOfRightsDisregardedOrInadequate,
      fact hearWardId "Anhaltspunkte sprechen für andere Pflichtwidrigkeiten des Vormunds"
        f.indicationsOfOtherGuardiansDutyBreach]]

def personalHearingHeld (f : PersonalHearing) : Guard :=
  .all [wardMustBeHeardPersonally f,
    f.hearing.by f.office.case f.office.case.ward f.office.case.ward hearWardId
      "Familiengericht hat diesen Mündel persönlich angehört"]

inductive DiscussionTopic where
  | initialReport | annualReport | accounting | majorPersonalChange | majorEconomicChange
  | other | unknown | disputed
  deriving Repr

structure WardDiscussion where
  office : WardOffice
  topicId : String
  topic : DiscussionTopic
  relevantMatterConfirmed : Evidence := .unknown
  caseSuitable : Evidence := .unknown
  developmentallyIndicated : Evidence := .unknown
  assetsAdministeredJustifyAccountingDiscussion : Evidence := .unknown
  actualPersonalDiscussion : MatterAct := {}
  guardianInvited : MatterAct := {}
  deriving Repr

def courtShouldPersonallyDiscussWithWard (f : WardDiscussion) : Guard :=
  .all [activeOffice f.office discussWithWardId,
    .check "Bericht, Rechnungslegung oder Änderung sind eindeutig bezeichnet" !f.topicId.isEmpty,
    fact discussWithWardId "Dieser Bericht oder diese konkrete Änderung betrifft im gesetzlich bezeichneten Umfang genau den Mündel"
      f.relevantMatterConfirmed,
    fact discussWithWardId "Persönliche Besprechung ist in diesem Fall geeignet" f.caseSuitable,
    fact discussWithWardId "Entwicklungsstand des Mündels trägt die persönliche Besprechung" f.developmentallyIndicated,
    match f.topic with
    | .initialReport | .annualReport | .majorPersonalChange | .majorEconomicChange => .top
    | .accounting => fact discussWithWardId "Umfang des zu verwaltenden Vermögens rechtfertigt diese persönliche Besprechung der Rechnungslegung"
        f.assetsAdministeredJustifyAccountingDiscussion
    | .other => .bottom
    | .unknown => fact discussWithWardId "Rechtlich einschlägiger Gegenstand der persönlichen Besprechung ist bestimmt" .unknown
    | .disputed => fact discussWithWardId "Gegenstand der persönlichen Besprechung ist widersprüchlich" .disputed]

def personalDiscussionHeld (f : WardDiscussion) : Guard :=
  .all [courtShouldPersonallyDiscussWithWard f,
    f.actualPersonalDiscussion.by f.office.case f.office.case.ward f.topicId discussWithWardId
      "Gericht besprach genau dieses Thema persönlich mit dem Mündel"]

def guardianMayJoinPersonalDiscussion (f : WardDiscussion) : Guard :=
  courtShouldPersonallyDiscussWithWard f

def guardianWasInvitedToPersonalDiscussion (f : WardDiscussion) : Guard :=
  .all [guardianMayJoinPersonalDiscussion f,
    f.guardianInvited.by f.office.case f.office.holder.id f.topicId inviteGuardianId
      "Das Gericht bezog den bezeichneten Vormund in diese Besprechung ein"]

structure RemovalContext where
  office : WardOffice
  id : String
  legalAppointmentAnchor : CaseAct := {}
  anchorConcernsThisSpecificAppointment : Evidence := .unknown
  deriving Repr

private def removalContext (f : RemovalContext) (source : String) : Guard :=
  .all [activeOffice f.office source,
    .check "Entlassungsverfahren und sein betroffener Vormund sind genau bezeichnet" !f.id.isEmpty]

private def appointmentKnown (f : RemovalContext) (source : String) : Guard :=
  .all [removalContext f source,
    f.legalAppointmentAnchor.by f.office.case source "Maßgeblicher Bestellungszeitpunkt dieses Vormunds ist rechtlich bestimmt" f.office.case.asOf,
    fact source "Der rechtlich maßgebliche Bestellungszeitpunkt gehört genau zur aktuellen Vormundschaft"
      f.anchorConcernsThisSpecificAppointment,
    match f.office.entry with
    | .judicial a =>
      .all [ordered a.pronounced.event f.legalAppointmentAnchor.event source
          "Rechtlich erheblicher Bestellungszeitpunkt kann nicht vor Erlass des Bestellungsbeschlusses liegen" false,
        match f.legalAppointmentAnchor.event.time with
        | some t => activeOffice (officeAt f.office t) source
        | none => fact source "Amtsbeginn zur maßgeblichen Bestellung ist bestimmt" .unknown]
    | _ => .top]

private def originallyRegularAppointmentAs (f : RemovalContext) (accept : Candidate → Guard) (source : String) : Guard :=
  .all [removalContext f source,
    match f.office.entry with
    | .judicial a =>
      .all [.any [orderClass a .regular source "Geprüft ist die endgültige gerichtliche Bestellung",
          orderClass a .prenatal source "Geprüft ist die vorgeburtlich angeordnete endgültige Bestellung"],
        accept a.candidate]
    | .unknown => fact source "Ursprüngliche gerichtliche Bestellung und Bestellungsrolle sind belegt" .unknown
    | .disputed => fact source "Ursprüngliche gerichtliche Bestellung ist widersprüchlich" .disputed
    | _ => .bottom]

private def regularlyAppointedAssociationEmployee (f : RemovalContext) (source : String) : Guard :=
  originallyRegularAppointmentAs f associationEmployeeCategory source

structure MandatoryRemovalFacts where
  context : RemovalContext
  threatensWardsInterest : Evidence := .unknown
  threatensWardsWelfare : Evidence := .unknown
  volunteerPriorityInSameMatter : Option GuardianPriority := none
  removalConflictsWithWelfare : Evidence := .unknown
  endOfAssociationEmployment : MatterAct := {}
  newOrNewlyKnownDisqualification : MatterAct := {}
  disqualification : Option RestrictionFacts := none
  importantOtherReason : Evidence := .unknown
  deriving Repr

def continuationJeopardizesWard (f : MandatoryRemovalFacts) : Guard :=
  .all [removalContext f.context risksInterestsOrWelfareId,
    .any [fact risksInterestsOrWelfareId "Fortführung des Amtes gefährdet das rechtlich beurteilte Interesse des Mündels"
        f.threatensWardsInterest,
      fact risksInterestsOrWelfareId "Fortführung des Amtes gefährdet das rechtlich beurteilte Wohl des Mündels"
        f.threatensWardsWelfare]]

def eligibleVolunteerRequiresRemoval (f : MandatoryRemovalFacts) : Guard :=
  let c := f.context.office.case
  let old := f.context.office.holder.id
  .all [originallyRegularAppointmentAs f.context (fun incumbent =>
      .any [professionalCategory incumbent, associationEmployeeCategory incumbent, youthOfficeCategory incumbent volunteerReplacementId])
      volunteerReplacementId,
    match f.volunteerPriorityInSameMatter with
    | some p =>
      .all [sameWardCase c p.volunteer.case,
        .check "Die andere ehrenamtliche Person wird zu diesem Prüfzeitpunkt betrachtet" (c.asOf == p.volunteer.case.asOf),
        named volunteerReplacementId "Der bisherige gerichtliche Amtsinhaber ist der konkret verglichene Amtsinhaber"
          old p.competing.id,
        volunteerPriority p]
    | none => fact volunteerReplacementId "Eignung und Bereitschaft einer anderen Person zu dieser ehrenamtlichen Vormundschaft sind bestimmt"
        .unknown,
    absent volunteerReplacementId "Entlassung des bisherigen Vormunds widerspricht dem Wohl dieses Mündels"
      f.removalConflictsWithWelfare]

private def originalAssociation (f : RemovalContext) : String :=
  match f.office.entry with
  | .judicial order => order.candidate.associatedOrganization
  | _ => ""

def employeeLeavesAssociation (f : MandatoryRemovalFacts) : Guard :=
  let c := f.context.office.case
  .all [regularlyAppointedAssociationEmployee f.context employmentEndedId,
    appointmentKnown f.context employmentEndedId,
    f.endOfAssociationEmployment.by c f.context.office.holder.id (originalAssociation f.context) employmentEndedId
      "Als Vereinsvormund bestellte Person ist aus dem Arbeitsverhältnis mit genau diesem Verein ausgeschieden",
    earlierThan f.context.legalAppointmentAnchor.event f.endOfAssociationEmployment.act.event employmentEndedId
      "Ausscheiden betrifft die Zeit nach der einschlägigen Bestellung"]

def subsequentDisqualificationRequiresRemoval (f : MandatoryRemovalFacts) : Guard :=
  let c := f.context.office.case
  let holder := f.context.office.holder.id
  .all [appointmentKnown f.context disqualificationLearnedId,
    f.newOrNewlyKnownDisqualification.by c holder f.context.id disqualificationLearnedId
      "Ausschlussrelevante Tatsache ist im bezeichneten Fall neu bekannt geworden oder neu eingetreten",
    earlierThan f.context.legalAppointmentAnchor.event f.newOrNewlyKnownDisqualification.act.event disqualificationLearnedId
      "Ausschlussrelevantes Ereignis folgte der maßgeblichen Bestellung",
    match f.disqualification with
    | some grounds => .all [sameWardCase c grounds.case,
        named disqualificationLearnedId "§-1784-Befund betrifft dieselbe Person" holder grounds.candidate.id,
        .check "Ausschlusslage und Entlassung sind für denselben Zeitpunkt beurteilt" (grounds.case.asOf == c.asOf),
        disqualificationGroundForBypass grounds]
    | none => fact disqualificationLearnedId "Tatsache und Ausschlusswirkung nach § 1784 sind rechtlich festgestellt" .unknown]

def otherImportantReasonRequiresRemoval (f : MandatoryRemovalFacts) : Guard :=
  .all [removalContext f.context otherImportantReasonId,
    fact otherImportantReasonId "Anderer wichtiger Grund betrifft gerade die Entlassung dieses Vormunds"
      f.importantOtherReason]

def mandatoryRemovalUnderFirstParagraph (f : MandatoryRemovalFacts) : Guard :=
  .any [continuationJeopardizesWard f, eligibleVolunteerRequiresRemoval f, employeeLeavesAssociation f,
    subsequentDisqualificationRequiresRemoval f, otherImportantReasonRequiresRemoval f]

structure RequestedRemovalFacts where
  context : RemovalContext
  laterUnreasonableCircumstances : MatterAct := {}
  officeContinuationLegallyUnreasonable : Evidence := .unknown
  guardianRequest : MatterAct := {}
  associationRequest : MatterAct := {}
  deriving Repr

def unreasonableContinuationAndOwnRequest (f : RequestedRemovalFacts) : Guard :=
  let c := f.context.office.case
  let holder := f.context.office.holder.id
  .all [appointmentKnown f.context unreasonableContinuationId,
    f.laterUnreasonableCircumstances.by c holder f.context.id unreasonableContinuationId
      "Umstände zur Zumutbarkeit der Fortführung sind bei diesem Vormund eingetreten",
    earlierThan f.context.legalAppointmentAnchor.event f.laterUnreasonableCircumstances.act.event unreasonableContinuationId
      "Neue Umstände sind erst nach der maßgeblichen Bestellung eingetreten",
    fact unreasonableContinuationId "Durch diese Umstände ist Fortführung des Amtes dieser Person nicht mehr zuzumuten"
      f.officeContinuationLegallyUnreasonable,
    f.guardianRequest.by c holder f.context.id unreasonableContinuationId
      "Vormund hat seine eigene Entlassung in diesem Verfahren beantragt"]

def associationRequestsEmployeeRemoval (f : RequestedRemovalFacts) : Guard :=
  .all [regularlyAppointedAssociationEmployee f.context associationRequestId,
    f.associationRequest.by f.context.office.case (originalAssociation f.context) f.context.id associationRequestId
      "Genau der Verein dieses bestellten Vereinsvormunds hat seine Entlassung beantragt"]

def mandatoryRemovalUnderSecondParagraph (f : RequestedRemovalFacts) : Guard :=
  .any [unreasonableContinuationAndOwnRequest f, associationRequestsEmployeeRemoval f]

inductive RemovalApplicant where
  | incumbent | candidate | ward | thirdPerson | unknown | disputed
  deriving BEq, Repr

structure WelfareRemovalFacts where
  context : RemovalContext
  role : RemovalApplicant := .unknown
  request : MatterAct := {}
  interestedCandidate : String := ""
  newCandidateOffersInWardsInterest : Evidence := .unknown
  completedWardAgeAtApplication : Option Nat := none
  thirdPerson : String := ""
  thirdPersonAssertsLegitimateInterestOfWard : Evidence := .unknown
  changeOfGuardianServesWardsWelfare : Evidence := .unknown
  opposingWillOfWard : Evidence := .unknown
  opposingWillActuallyConsidered : Evidence := .unknown
  priorityOfVolunteerConsideredWhereApplicable : Evidence := .unknown
  deriving Repr

def qualifiedRemovalApplicant (f : WelfareRemovalFacts) (role : RemovalApplicant) : Guard :=
  let c := f.context.office.case
  let apply (applicant : String) (source : String) :=
    f.request.by c applicant f.context.id source "Zugeordneter Antrag auf Entlassung des aktuellen Vormunds für genau diesen Mündel"
  .all [removalContext f.context welfareChangeId,
    fact welfareChangeId "Antrag wurde in der bezeichneten Rolle gestellt"
      (match f.role with | .unknown => .unknown | .disputed => .disputed | known => if known == role then .yes else .no),
    match f.request.act.event.time with
    | some t => activeOffice (officeAt f.context.office t) welfareChangeId
    | none => fact welfareChangeId "Amtsstellung des bisherigen Vormunds bei Antragstellung steht fest" .unknown,
    match role with
    | .incumbent => apply f.context.office.holder.id applicationByGuardianId
    | .candidate => .all [apply f.interestedCandidate applicationBySuccessorId,
        .check "Anbietender ist vom bisherigen Vormund verschieden" (f.interestedCandidate != f.context.office.holder.id),
        fact applicationBySuccessorId "Die Person bietet sich im rechtlich beurteilten Interesse des Mündels als neuer Vormund an"
          f.newCandidateOffersInWardsInterest]
    | .ward => .all [apply c.ward applicationByWardId,
        ageAtLeast f.completedWardAgeAtApplication 14 applicationByWardId
          "Mündel hat beim Antrag das vierzehnte Lebensjahr vollendet"]
    | .thirdPerson => .all [apply f.thirdPerson applicationByAnotherId,
        fact applicationByAnotherId "Diese Person macht ein rechtlich berechtigtes Interesse des Mündels geltend"
          f.thirdPersonAssertsLegitimateInterestOfWard]
    | _ => .bottom]

def relevantPreferencesConsidered (f : WelfareRemovalFacts) : Guard :=
  .all [removalContext f.context opposingWillAndPriorityId,
    .any [absent opposingWillAndPriorityId "Der Mündel hat einen dem Wechsel entgegenstehenden Willen"
        f.opposingWillOfWard,
      fact opposingWillAndPriorityId "Der entgegenstehende Wille wurde bei diesem Wechsel berücksichtigt"
        f.opposingWillActuallyConsidered],
    fact opposingWillAndPriorityId "Vorrang des Ehrenamts ist bei der konkreten Wechselentscheidung rechtlich berücksichtigt"
      f.priorityOfVolunteerConsideredWhereApplicable]

def courtShouldRemoveForWelfareChange (f : WelfareRemovalFacts) : Guard :=
  .all [.any ([RemovalApplicant.incumbent, .candidate, .ward, .thirdPerson].map (qualifiedRemovalApplicant f)),
    relevantPreferencesConsidered f,
    fact welfareChangeId "Wechsel des Vormunds dient dem konkret beurteilten Wohl des Mündels" f.changeOfGuardianServesWardsWelfare]

structure RemovalOrder where
  context : RemovalContext
  reviewedAt : Tick
  pronounced : MatterAct := {}
  effective : MatterAct := {}
  legallyIssuedAndEffectiveForThisOffice : Evidence := .unknown
  priorOfficeAtDecision : Option WardOffice := none
  deriving Repr

def actualRemovalOrderEffective (f : RemovalOrder) : Guard :=
  let c := { f.context.office.case with asOf := f.reviewedAt }
  let holder := f.context.office.holder.id
  .all [f.pronounced.by c holder f.context.id removalRequiredId "Gerichtlicher Entlassungsbeschluss ist erlassen",
    f.effective.by c holder f.context.id removalRequiredId "Genau der Entlassungsbeschluss wurde in diesem Amt wirksam",
    fact removalRequiredId "Beschluss und Wirksamkeit betreffen genau dieses Amt und diese Person"
      f.legallyIssuedAndEffectiveForThisOffice,
    ordered f.pronounced.act.event f.effective.act.event removalRequiredId "Entlassung wirkt frühestens nach Erlass des Beschlusses" false,
    match f.pronounced.act.event.time, f.priorOfficeAtDecision with
    | some t, some prior =>
      if prior.case.ward == c.ward && prior.case.docket == c.docket && prior.case.asOf == t && prior.holder.id == holder then
        activeOffice prior removalRequiredId
      else fact removalRequiredId "Passender Amtsbeleg zum Beschlusszeitpunkt fehlt" .unknown
    | _, _ => fact removalRequiredId "Amtsstellung im Zeitpunkt des Entlassungsbeschlusses ist bestimmt" .unknown]

private def branch (subject id : String) (sources : List String) (outcome : String) (guard : Guard)
    (eventAt : Option Tick := none) : Branch String := { id, sources, subject, outcome, guard, eventAt }

def statutoryExemptionBranches (f : ExemptionTarget) : List (Branch String) :=
  [branch f.id "statutory-exemption-applies-in-exact-scope" [automaticExemptionId]
    "Der bezeichnete Amtsinhaber ist von genau der geprüften Vermögenspflicht gesetzlich befreit." (statutoryExemption f)]

def courtExemptionBranches (f : CourtExemptionFacts) : List (Branch String) :=
  [branch f.target.id "court-has-discretion-to-exempt-on-request" [discretionaryExemptionId]
      "Das Familiengericht kann für genau den beantragten Umfang von der bezeichneten Beschränkung befreien."
      (courtMayExempt f),
    branch f.target.id "small-asset-exemption-route" [correspondingExemptionId]
      "Die Voraussetzungen des in entsprechender Anwendung zulässigen Kleinvermögenszweigs sind für den Antrag belegt."
      (.all [judicialApplicationScope f, smallEstateUnder1860 f]),
    branch f.target.id "business-or-special-management-exemption-route" [correspondingExemptionId]
      "Die Voraussetzungen des entsprechenden Zweigs für Erwerbsgeschäft oder besondere Verwaltungsgründe sind belegt."
      (.all [judicialApplicationScope f, businessOrManagementUnder1860 f]),
    branch f.target.id "frequent-securities-trades-exemption-route" [correspondingExemptionId]
      "Für die konkret beantragte Beschränkung sind die Voraussetzungen des entsprechenden Depotzweigs belegt."
      (.all [judicialApplicationScope f, frequentTradesUnder1860 f]),
    branch f.target.id "court-exemption-is-effective" [discretionaryExemptionId]
      "Die bezeichnete gerichtliche Befreiung ist im bestätigten Umfang wirksam." (courtExemptionEffective f) f.effectiveOrder.act.event.time]

def parentalExemptionBranches (f : ParentalExemptionFacts) : List (Branch String) :=
  [branch f.target.id "nomination-linked-parental-exemption" [parentExemptionId]
    "Der genau benannte Vormund ist durch elterliche Verfügung von der bezeichneten Beschränkung befreit."
    (parentalExemption f) f.nomination.primary.death.act.event.time]

def overviewBranches (f : AssetOverview) : List (Branch String) :=
  let source := overviewSource f
  let subject := f.basis.target.id
  [branch subject "annual-asset-overview-owed" [source]
      "Der befreite Vormund hat jährlich eine Vermögensübersicht vorzulegen." (annualOverviewOwed f),
    branch subject "longer-asset-overview-interval-effective" [source]
      "Ein gerichtlich bestätigtes längeres Übersichtsintervall von höchstens fünf Jahren ist im geprüften Fall maßgeblich."
      (longerOverviewInterval f) f.intervalOrder.act.event.time,
    branch subject "asset-overview-actually-submitted" [source]
      "Die den geprüften Vermögensbestand abdeckende Übersicht ist tatsächlich eingereicht worden."
      (overviewActuallySubmitted f) f.overviewSubmission.act.event.time]

def exemptionReviewBranches (f : ExemptionReview) : List (Branch String) :=
  [branch f.target.id "court-must-revoke-exemption" [withdrawExemptionId]
    "Das Gericht muss die feststehende Befreiung wegen entfallener Voraussetzungen oder bei weiterer Gefährdung aufheben."
    (mustWithdrawExemption f),
   branch f.target.id "court-revocation-of-exemption-became-effective" [withdrawExemptionId]
    "Die genau dem bisherigen Befreiungsumfang zugeordnete gerichtliche Aufhebung ist wirksam geworden."
    (exemptionRevocationEffective f) f.revocationEffective.act.event.time]

def instructionBranches (f : InstructionFacts) : List (Branch String) :=
  [branch f.office.holder.id "court-must-instruct-this-volunteer" [volunteerInstructionId]
      "Das Gericht hat den ehrenamtlichen Vormund entsprechend zu verpflichten, zu unterrichten und auf Angebote hinzuweisen."
      (courtOwesVolunteerInstruction f),
    branch f.office.holder.id "multiple-guardianships-exempt-from-new-instruction" [volunteerInstructionId]
      "Die rechtlich bestätigte Erfahrung trägt die gesetzliche Ausnahme von der jeweiligen anfänglichen Unterrichtung."
      (experiencedVolunteerExempt f),
    branch f.office.holder.id "volunteer's-instruction-performed" [volunteerInstructionId]
      "Verpflichtung, Unterrichtung und Hinweis sind alsbald nach der Zuordnung rechtlich belegt."
      (volunteerInstructedAndDirected f) f.oralCommitment.act.event.time]

def supervisionBranches (f : SupervisionFacts) (reference : Option SupervisionReference := none) : List (Branch String) :=
  let ward := f.office.case.ward
  [branch ward "court-owes-support-and-advice" [adviseId]
      "Das Familiengericht hat den Vormund zu unterstützen und über Rechte und Pflichten zu beraten." (activeOffice f.office adviseId),
    branch ward "court-gave-support-and-advice" [adviseId]
      "Unterstützung und Beratung über Rechte und Pflichten sind konkret belegt."
      (.all [activeOffice f.office adviseId, fact adviseId "Gericht hat zur Aufgabenwahrnehmung unterstützt" f.practicalSupportGiven,
        fact adviseId "Gericht hat über Rechte und Pflichten beraten" f.adviceAboutRightsAndDutiesGiven]),
    branch ward "court-supervises-entire-guardianship" [overallOversightId]
      "Das Familiengericht führt über die gesamte Tätigkeit des bezeichneten Vormunds Aufsicht."
      (activeOffice f.office overallOversightId),
    branch ward "court-must-review-ward-rights-and-guardians-duties" [oversightStandardId]
      "Bei der Aufsicht sind Amtsführungspflichten, Mündelrechte und Personen- sowie Vermögenssorge zu berücksichtigen."
      (activeOffice f.office oversightStandardId),
    branch ward "court-actually-reviewed-relevant-standards" [oversightStandardId]
      "Diese Aufsicht hat die genannten rechtlichen Maßstäbe tatsächlich berücksichtigt."
      (supervisionPracticedWithStatutoryStandards f)] ++
  (reference.toList.map fun r => branch ward "specific-oversight-rule-applies-correspondingly" [correspondingOversightId]
    s!"§ {r.paragraph} ist im bezeichneten gerichtlichen Aufsichts- oder Schutzfall entsprechend anwendbar."
    (correspondingSupervisionRule r))

def insuranceBranches (f : InsuranceFacts) : List (Branch String) :=
  [branch f.insuranceId "court-may-require-specified-insurance" [insuranceId]
    "Das Familiengericht kann den Abschluss der konkret bezeichneten Versicherung gegen mögliche Schäden des Mündels aufgeben."
    (courtMayOrderInsurance f),
  branch f.insuranceId "insurance-order-issued" [insuranceId]
    "Die gerichtliche Verpflichtung zum Abschluss dieser Versicherung ist rechtlich belegt."
    (insuranceOrderIssued f) f.order.act.event.time]

def hearingBranches (f : PersonalHearing) : List (Branch String) :=
  [branch f.office.case.ward "court-must-personally-hear-ward" [hearWardId]
    "Bei belegten Anhaltspunkten und bestätigter Eignung hat das Gericht den Mündel persönlich anzuhören."
    (wardMustBeHeardPersonally f),
   branch f.office.case.ward "required-personal-hearing-was-held" [hearWardId]
    "Die gesetzlich erforderliche persönliche Anhörung dieses Mündels hat stattgefunden."
    (personalHearingHeld f) f.hearing.act.event.time]

def discussionBranches (f : WardDiscussion) : List (Branch String) :=
  [branch f.topicId "court-should-personally-discuss-exact-topic-with-ward" [discussWithWardId]
    "Das Gericht soll die konkret bezeichnete Sache persönlich mit diesem Mündel besprechen."
    (courtShouldPersonallyDiscussWithWard f),
   branch f.topicId "court-personally-discussed-exact-topic-with-ward" [discussWithWardId]
    "Die bezeichnete persönliche Besprechung zwischen Gericht und Mündel hat stattgefunden."
    (personalDiscussionHeld f) f.actualPersonalDiscussion.act.event.time,
   branch f.topicId "guardian-may-be-invited-to-personal-discussion" [inviteGuardianId]
    "Der konkret bezeichnete Vormund kann zu dieser Besprechung hinzugezogen werden."
    (guardianMayJoinPersonalDiscussion f),
   branch f.topicId "guardian-invited-to-personal-discussion" [inviteGuardianId]
    "Die Hinzuziehung des Vormunds zur persönlichen Besprechung ist belegt."
    (guardianWasInvitedToPersonalDiscussion f) f.guardianInvited.act.event.time]

def mandatoryRemovalBranches (f : MandatoryRemovalFacts) : List (Branch String) :=
  let subject := f.context.office.holder.id
  [branch subject "court-must-remove-incumbent-under-first-paragraph" [removalRequiredId]
      "Ein eigenständiger Grund zur zwingenden gerichtlichen Entlassung nach Absatz 1 ist belegt."
      (mandatoryRemovalUnderFirstParagraph f),
    branch subject "continuation-jeopardizes-wards-interests-or-welfare" [risksInterestsOrWelfareId]
      "Die Fortführung des Amtes gefährdet nach rechtlicher Fallwertung Interesse oder Wohl des Mündels." (continuationJeopardizesWard f),
    branch subject "suitable-volunteer-requires-incumbent-removal" [volunteerReplacementId]
      "Für die bezeichnete gerichtliche Amtsgruppe gibt es eine geeignete und bereite ehrenamtliche Person. Die Entlassung widerspricht dem Kindeswohl nicht."
      (eligibleVolunteerRequiresRemoval f),
    branch subject "association-employee-left-relevant-employment" [employmentEndedId]
      "Die als Vereinsvormund bestellte Person ist aus genau dem Arbeitsverhältnis mit ihrem Verein ausgeschieden."
      (employeeLeavesAssociation f) f.endOfAssociationEmployment.act.event.time,
    branch subject "disqualification-arose-or-became-known-after-appointment" [disqualificationLearnedId]
      "Nach der Bestellung entstand oder wurde ein die Bestellung nach § 1784 ausschließender Umstand bekannt."
      (subsequentDisqualificationRequiresRemoval f) f.newOrNewlyKnownDisqualification.act.event.time,
    branch subject "other-important-reason-requires-removal" [otherImportantReasonId]
      "Ein rechtlich bestätigter anderer wichtiger Entlassungsgrund liegt vor." (otherImportantReasonRequiresRemoval f)]

def requestedRemovalBranches (f : RequestedRemovalFacts) : List (Branch String) :=
  let subject := f.context.office.holder.id
  [branch subject "court-must-remove-incumbent-under-second-paragraph" [removalOnRequestId]
      "Die Voraussetzungen eines auf Antrag zwingenden gerichtlichen Entlassungszweigs sind belegt."
      (mandatoryRemovalUnderSecondParagraph f),
    branch subject "unreasonable-continuation-and-own-request" [unreasonableContinuationId]
      "Die neu eingetretenen Umstände machen die Fortführung unzumutbar. Der Vormund hat seine Entlassung beantragt."
      (unreasonableContinuationAndOwnRequest f) f.guardianRequest.act.event.time,
    branch subject "original-association-requested-employees-removal" [associationRequestId]
      "Genau der Verein des bestellten Vereinsvormunds hat die Entlassung beantragt."
      (associationRequestsEmployeeRemoval f) f.associationRequest.act.event.time]

def welfareRemovalBranches (f : WelfareRemovalFacts) : List (Branch String) :=
  let subject := f.context.office.holder.id
  [branch subject "court-should-remove-incumbent-for-welfare-change-on-request" [welfareChangeId]
      "Das Gericht soll den bisherigen Vormund auf den zugeordneten Antrag entlassen, weil der Wechsel dem Wohl des Mündels dient."
      (courtShouldRemoveForWelfareChange f),
    branch subject "wards-opposition-and-volunteer-priority-considered" [opposingWillAndPriorityId]
      "Ein entgegenstehender Wille und der einschlägige Vorrang des Ehrenamts sind in der Wechselentscheidung berücksichtigt."
      (relevantPreferencesConsidered f),
    branch subject "incumbent-submitted-qualified-application" [applicationByGuardianId]
      "Der bisherige Vormund hat einen zugeordneten Antrag gestellt."
      (qualifiedRemovalApplicant f .incumbent) f.request.act.event.time,
    branch subject "candidate-submitted-qualified-application" [applicationBySuccessorId]
      "Eine andere Person bietet sich im rechtlich beurteilten Mündelinteresse als neuer Vormund an und hat den Antrag gestellt."
      (qualifiedRemovalApplicant f .candidate) f.request.act.event.time,
    branch subject "ward-of-fourteen-submitted-qualified-application" [applicationByWardId]
      "Der beim Antrag mindestens vierzehnjährige Mündel hat den Antrag persönlich gestellt."
      (qualifiedRemovalApplicant f .ward) f.request.act.event.time,
    branch subject "third-party-request-on-legitimate-ward-interest" [applicationByAnotherId]
      "Die konkret bezeichnete andere Person macht ein rechtlich berechtigtes Interesse des Mündels mit ihrem Antrag geltend."
      (qualifiedRemovalApplicant f .thirdPerson) f.request.act.event.time]

def effectiveRemovalBranches (f : RemovalOrder) : List (Branch String) :=
  [branch f.context.office.holder.id "separate-judicial-removal-is-effective" [removalRequiredId]
    "Der eigenständige gerichtliche Beschluss zur Entlassung der bezeichneten Person aus diesem Amt ist wirksam geworden."
    (actualRemovalOrderEffective f) f.effective.act.event.time]

private def ward : WardCase := ⟨"Fam-Aufsicht", "K", 80⟩
private def caseAct (t : Tick) : CaseAct := ⟨ward.docket, ward.ward, Event.known t, .yes⟩
private def noCaseAct : CaseAct := ⟨ward.docket, ward.ward, { occurred := .no }, .no⟩
private def act (who target : String) (t : Tick) : MatterAct := ⟨who, target, caseAct t⟩
private def noAct (who target : String) : MatterAct := ⟨who, target, noCaseAct⟩

private def voluntary : Candidate := { id := "V", kind := .volunteer, naturalPerson := .yes, actingVoluntarily := .yes }
private def professional : Candidate := {
  id := "P", kind := .selfEmployed, naturalPerson := .yes, selfEmployedProfessional := .yes }
private def staff : Candidate := {
  id := "M", kind := .associationEmployee, naturalPerson := .yes, associatedOrganization := "Verein W",
  recognizedBySupraLocalYouthAuthority := .yes, isEmployeeOfThisOrganization := .yes, worksExclusivelyOrPartlyAsGuardian := .yes }
private def association : Candidate := {
  id := "Verein W", kind := .recognizedAssociation, recognizedBySupraLocalYouthAuthority := .yes }
private def youth : Candidate := { id := "Jugendamt A", kind := .youthOffice, competentYouthOffice := .yes }

private def office (candidate : Candidate) (kind : OrderKind := .regular) : WardOffice :=
  let orderId := "Bestellung-" ++ candidate.id
  { case := ward, holder := candidate, stillInOffice := .yes, entry := .judicial {
    case := ward, candidate, id := orderId, kind, pronounced := caseAct 12, legallyIssuedInThisFormAndScope := .yes,
    notificationMode := .announcementToGuardian, notice := caseAct 14, noticeDecision := orderId,
    noticeConcernsThisDecision := .yes, noticeRecipient := candidate.id } }

private def baseTarget : ExemptionTarget :=
  ⟨office voluntary, "Befreiung 1", "Anlagevermögen", .alternativeInvestment1848, .yes⟩

private def automatic : ExemptionTarget :=
  { baseTarget with office := office youth, restriction := .accountDuty1865 1 }

private def judicial : CourtExemptionFacts := {
  target := baseTarget, request := act "V" "Befreiung 1" 20, wardAssetsEndangered := .no,
  amountsWithoutLandAndDebts := some 600000, amountLegallyCalculatedWithoutLandAndDebts := .yes,
  businessOperationsConnected := .no, specialManagementReasons := .no, portfolioRequiresFrequentTrades := .no,
  sufficientCapitalMarketKnowledge := .no, sufficientCapitalMarketExperience := .no,
  actualOrder := act "V" "Befreiung 1" 22, effectiveOrder := act "V" "Befreiung 1" 23,
  courtGrantedExactRequestedExtent := .yes }

private def commerceExemption : CourtExemptionFacts := {
  judicial with
  target := { baseTarget with restriction := .otherApproval1854 4 }, amountsWithoutLandAndDebts := some 870000,
  businessOperationsConnected := .yes }

private def portfolioExemption : CourtExemptionFacts := {
  judicial with
  target := { baseTarget with restriction := .securitiesOrStorageBlocking1845 }, amountsWithoutLandAndDebts := some 870000,
  portfolioRequiresFrequentTrades := .yes, sufficientCapitalMarketKnowledge := .yes, sufficientCapitalMarketExperience := .yes }

private def nomination : WillStanding := {
  primary := {
    case := ward, id := "Verfügung S", parent := "A", direction := .nomination, subjects := .individual "V", firstNaturalPerson := .yes,
    declaration := ⟨"A", "Verfügung S", caseAct 5⟩, death := ⟨"A", "A", caseAct 10⟩, childBirth := caseAct 2,
    stageAtDeclaration := .afterBirth, isParentOrWouldBeForThisChild := .yes,
    dispositionValidAndStandingAtDeath := .yes, hadPersonalCustodyAtDeath := .yes, hadPropertyCustodyAtDeath := .yes },
  competingValidContradiction := .no }

private def parental : ParentalExemptionFacts := ⟨baseTarget, nomination, "Befreiungsinhalt S", "A", .yes⟩

private def overview : AssetOverview := {
  basis := .parental parental, intervalOrder := noAct "V" "Befreiung 1",
  noEffectiveDifferentInterval := .yes, overviewSubmission := act "V" "Befreiung 1" 64,
  coversThisWardsAssetInventory := .yes }

private def longOverview : AssetOverview := {
  overview with
  intervalOrder := act "V" "Befreiung 1" 50, legallyFixedIntervalYears := some 5, noEffectiveDifferentInterval := .no }

private def review : ExemptionReview := {
  target := baseTarget, wasLawfullyEstablished := act "V" "Befreiung 1" 23, stillEffectiveBeforeReview := .yes,
  requirementsNoLongerMet := .no, threatenedIfContinued := .yes, revocationIssued := act "V" "Befreiung 1" 60,
  revocationEffective := act "V" "Befreiung 1" 62 }

private def instruction : InstructionFacts := {
  office := office voluntary, currentlyLedGuardianships := some 1, guardianshipsLegallyCountedInLastTwoYears := some 0,
  legallyRelevantCountsConfirmed := .yes, oralCommitment := act "V" "K" 15,
  informedAboutDuties := .yes, directedToSupportAndAdvisoryServices := .yes, instructedPromptlyAfterAppointment := .yes }

private def supervision : SupervisionFacts := ⟨office voluntary, .yes, .yes, .yes, .yes, .yes⟩
private def referral : SupervisionReference := ⟨office voluntary, "1666a", none, .yes, .yes⟩
private def insurance : InsuranceFacts := ⟨office voluntary, "Versicherung V", .yes, act "V" "Versicherung V" 29⟩
private def hearing : PersonalHearing := ⟨office voluntary, .yes, .yes, .yes, .no, act "K" "K" 31⟩
private def discussion : WardDiscussion := ⟨office voluntary, "Bericht B", .annualReport, .yes, .yes, .yes, .no,
  act "K" "Bericht B" 33, act "V" "Bericht B" 33⟩

private def context (holder : Candidate) : RemovalContext :=
  ⟨office holder, "Entlassung D", caseAct 14, .yes⟩

private def priorityCandidate : GuardianshipAppointment.NaturalSuitability := {
  case := ward, candidate := voluntary, requiredKnowledgeAndExperience := .yes, requiredPersonalQualities := .yes,
  suitablePersonalCircumstances := .yes, suitableFinancialCircumstances := .yes, ableToCooperate := .yes,
  willingToCooperate := .yes, enablesWelfareAppropriateGuardianship := .yes, readyForVoluntaryGuardianship := .yes }

private def threat : MandatoryRemovalFacts := {
  context := context professional, threatensWardsInterest := .no, threatensWardsWelfare := .yes,
  volunteerPriorityInSameMatter := some ⟨priorityCandidate, professional, .yes⟩,
  removalConflictsWithWelfare := .no, importantOtherReason := .no }

private def employment : MandatoryRemovalFacts := {
  threat with
  context := context staff, threatensWardsWelfare := .no, volunteerPriorityInSameMatter := none,
  endOfAssociationEmployment := act "M" "Verein W" 33 }

private def laterDisqualification : MandatoryRemovalFacts := {
  threat with
  threatensWardsWelfare := .no, newOrNewlyKnownDisqualification := act "P" "Entlassung D" 35,
  disqualification := some { case := ward, candidate := professional, capacity := .incapable } }

private def ownRequested : RequestedRemovalFacts := {
  context := context professional, laterUnreasonableCircumstances := act "P" "Entlassung D" 36,
  officeContinuationLegallyUnreasonable := .yes, guardianRequest := act "P" "Entlassung D" 40 }

private def requestedByAssociation : RequestedRemovalFacts :=
  { context := context staff, associationRequest := act "Verein W" "Entlassung D" 40 }

private def welfare : WelfareRemovalFacts := {
  context := context professional, role := .ward, request := act "K" "Entlassung D" 44,
  completedWardAgeAtApplication := some 14, changeOfGuardianServesWardsWelfare := .yes,
  opposingWillOfWard := .yes, opposingWillActuallyConsidered := .yes, priorityOfVolunteerConsideredWhereApplicable := .yes }

private def dismissal : RemovalOrder :=
  ⟨context professional, 70, act "P" "Entlassung D" 66, act "P" "Entlassung D" 70, .yes,
    some (officeAt (office professional) 66)⟩

private def yes (g : Guard) : Prop := g.established true = true
private def no (g : Guard) : Prop := g.established false = true
private def openBy (g : Guard) : Prop := g.established true = false ∧ g.established false = false
private instance (g : Guard) : Decidable (yes g) := inferInstanceAs (Decidable (g.established true = true))
private instance (g : Guard) : Decidable (no g) := inferInstanceAs (Decidable (g.established false = true))
private instance (g : Guard) : Decidable (openBy g) :=
  inferInstanceAs (Decidable (g.established true = false ∧ g.established false = false))

theorem statutory_exemption_is_neither_a_general_role_nor_all_asset_requirements :
    yes (statutoryExemption automatic) ∧
    yes (statutoryExemption { automatic with office := office staff }) ∧
    yes (statutoryExemption { automatic with office := office association .interim }) ∧
    no (statutoryExemption { automatic with office := office voluntary }) ∧
    no (statutoryExemption { automatic with restriction := .alternativeInvestment1848 }) ∧
    no (statutoryExemption { automatic with restriction := .storedValuable1849 }) := by decide

theorem court_exemptions_respect_value_threshold_scope_and_risk :
    yes (smallEstateUnder1860 judicial) ∧ yes (courtMayExempt judicial) ∧ yes (courtExemptionEffective judicial) ∧
    no (courtMayExempt { judicial with amountsWithoutLandAndDebts := some 600001 }) ∧
    openBy (courtMayExempt { judicial with amountLegallyCalculatedWithoutLandAndDebts := .unknown }) ∧
    no (courtMayExempt { judicial with wardAssetsEndangered := .yes }) ∧
    yes (businessOrManagementUnder1860 commerceExemption) ∧ yes (courtMayExempt commerceExemption) ∧
    no (courtMayExempt { commerceExemption with target := { baseTarget with restriction := .otherApproval1854 6 } }) ∧
    yes (frequentTradesUnder1860 portfolioExemption) ∧ yes (courtMayExempt portfolioExemption) ∧
    no (courtMayExempt { portfolioExemption with sufficientCapitalMarketExperience := .no }) := by decide

theorem parental_exemption_preserves_decision_scope_overview_and_revocation :
    yes (parentalExemption parental) ∧
    no (parentalExemption { parental with grantedByNominatingParent := "Anderer Elternteil" }) ∧
    no (parentalExemption { parental with target := { baseTarget with restriction := .accountDuty1865 2 } }) ∧
    yes (annualOverviewOwed overview) ∧ yes (overviewActuallySubmitted overview) ∧
    yes (longerOverviewInterval longOverview) ∧ no (annualOverviewOwed longOverview) ∧
    no (longerOverviewInterval { longOverview with legallyFixedIntervalYears := some 6 }) ∧
    yes (mustWithdrawExemption review) ∧ yes (exemptionRevocationEffective review) ∧
    yes (mustWithdrawExemption { review with requirementsNoLongerMet := .yes, threatenedIfContinued := .no }) ∧
    no (exemptionRevocationEffective { review with target := { baseTarget with office := office professional } }) := by decide

theorem oversight_and_volunteer_instruction_require_distinct_facts :
    yes (courtOwesVolunteerInstruction instruction) ∧ yes (volunteerInstructedAndDirected instruction) ∧
    no (volunteerInstructedAndDirected { instruction with oralCommitment := act "V" "K" 13 }) ∧
    yes (experiencedVolunteerExempt { instruction with currentlyLedGuardianships := some 2 }) ∧
    no (courtOwesVolunteerInstruction { instruction with guardianshipsLegallyCountedInLastTwoYears := some 3 }) ∧
    yes (supervisionPracticedWithStatutoryStandards supervision) ∧
    openBy (supervisionPracticedWithStatutoryStandards { supervision with wardRightsReviewed := .unknown }) ∧
    yes (correspondingSupervisionRule referral) ∧ no (correspondingSupervisionRule { referral with paragraph := "1862", part := some 2 }) ∧
    yes (courtMayOrderInsurance insurance) ∧ yes (insuranceOrderIssued insurance) ∧
    no (courtMayOrderInsurance { insurance with insuranceConcernsPossibleDamageCausedByGuardianToWard := .no }) := by decide

theorem hearing_for_indications_and_personal_report_review_follow_different_conditions :
    yes (wardMustBeHeardPersonally hearing) ∧ yes (personalHearingHeld hearing) ∧
    no (wardMustBeHeardPersonally { hearing with indicationsOfRightsDisregardedOrInadequate := .no }) ∧
    openBy (wardMustBeHeardPersonally { hearing with developmentIndicatesHearing := .unknown }) ∧
    yes (courtShouldPersonallyDiscussWithWard discussion) ∧ yes (personalDiscussionHeld discussion) ∧
    yes (guardianMayJoinPersonalDiscussion discussion) ∧ yes (guardianWasInvitedToPersonalDiscussion discussion) ∧
    no (courtShouldPersonallyDiscussWithWard { discussion with topic := .accounting }) ∧
    yes (courtShouldPersonallyDiscussWithWard { discussion with topic := .accounting, assetsAdministeredJustifyAccountingDiscussion := .yes }) ∧
    yes (courtShouldPersonallyDiscussWithWard { discussion with topic := .majorEconomicChange }) := by decide

theorem required_removal_grounds_do_not_conflate_role_and_prior_employment :
    yes (continuationJeopardizesWard threat) ∧ yes (mandatoryRemovalUnderFirstParagraph threat) ∧
    yes (eligibleVolunteerRequiresRemoval threat) ∧
    no (eligibleVolunteerRequiresRemoval { threat with removalConflictsWithWelfare := .yes }) ∧
    yes (employeeLeavesAssociation employment) ∧
    no (employeeLeavesAssociation { employment with endOfAssociationEmployment := act "M" "Anderer Verein" 33 }) ∧
    yes (subsequentDisqualificationRequiresRemoval laterDisqualification) ∧
    no (subsequentDisqualificationRequiresRemoval { laterDisqualification with newOrNewlyKnownDisqualification := act "P" "Entlassung D" 13 }) ∧
    yes (otherImportantReasonRequiresRemoval { threat with importantOtherReason := .yes }) := by decide

theorem mandatory_on_request_is_distinct_from_welfare_change_and_execution :
    yes (unreasonableContinuationAndOwnRequest ownRequested) ∧ yes (mandatoryRemovalUnderSecondParagraph ownRequested) ∧
    no (unreasonableContinuationAndOwnRequest { ownRequested with guardianRequest := noAct "P" "Entlassung D" }) ∧
    yes (associationRequestsEmployeeRemoval requestedByAssociation) ∧
    no (associationRequestsEmployeeRemoval { requestedByAssociation with associationRequest := act "Anderer Verein" "Entlassung D" 40 }) ∧
    yes (courtShouldRemoveForWelfareChange welfare) ∧
    no (courtShouldRemoveForWelfareChange { welfare with completedWardAgeAtApplication := some 13 }) ∧
    no (courtShouldRemoveForWelfareChange { welfare with opposingWillActuallyConsidered := .no }) ∧
    yes (qualifiedRemovalApplicant { welfare with role := .incumbent, request := act "P" "Entlassung D" 44 } .incumbent) ∧
    yes (qualifiedRemovalApplicant { welfare with
      role := .candidate, interestedCandidate := "V", request := act "V" "Entlassung D" 44,
      newCandidateOffersInWardsInterest := .yes } .candidate) ∧
    yes (qualifiedRemovalApplicant { welfare with
      role := .thirdPerson, thirdPerson := "S", request := act "S" "Entlassung D" 44,
      thirdPersonAssertsLegitimateInterestOfWard := .yes } .thirdPerson) ∧
    yes (actualRemovalOrderEffective dismissal) ∧ no (actualRemovalOrderEffective { dismissal with reviewedAt := 69 }) ∧
    yes (actualRemovalOrderEffective { dismissal with context := {
      (context professional) with office := { office professional with stillInOffice := .no } } }) ∧
    openBy (actualRemovalOrderEffective { dismissal with priorOfficeAtDecision := none }) := by decide

private def demo (id description : String) (asOf : Tick) (findings : List (Branch String)) : PackageCase :=
  { id := "VORMUNDAUFSICHT-" ++ id, description, findings, asOf := some asOf }

def cases : List PackageCase := [
  demo "EXEMPT-STATUTORY-OFFICE" "Das Jugendamt ist Vormund. Geprüft ist die Befreiung von der entsprechenden Pflicht zur Rechnungslegung." 80
    (statutoryExemptionBranches automatic),
  demo "EXEMPT-STATUTORY-EMPLOYEE" "Der bestellte Vereinsvormund ist als solcher im Amt. Die bezeichnete Pflicht zur Sperrvereinbarung fällt in den geprüften Regelungsumfang." 80
    (statutoryExemptionBranches { automatic with office := office staff, restriction := .investmentAccountBlocking1845 }),
  demo "EXEMPT-STATUTORY-ASSOCIATION" "Der Vormundschaftsverein selbst ist wirksam vorläufiger Vormund. Geprüft ist der gesetzliche Umfang seiner Entbindung." 80
    (statutoryExemptionBranches { automatic with office := office association .interim }),
  demo "EXEMPT-STATUTORY-VOLUNTEER" "Geprüft ist allein die gesetzliche Befreiung für den ehrenamtlichen Vormund V." 80
    (statutoryExemptionBranches { automatic with office := office voluntary }),
  demo "EXEMPT-STATUTORY-OTHER-RESTRICTION" "Das Jugendamt ist Vormund. Die Befreiung soll auch die Verfügung über einen hinterlegten Wertgegenstand erfassen." 80
    (statutoryExemptionBranches { automatic with restriction := .storedValuable1849 }),
  demo "EXEMPT-COURT-SIX-THOUSAND" "V beantragt die Befreiung. Maßgeblicher Vermögenswert ohne Immobilien und Verbindlichkeiten sind exakt 6.000 Euro. Eine Gefährdung ist ausgeschlossen." 80
    (courtExemptionBranches judicial),
  demo "EXEMPT-COURT-OVER-THRESHOLD" "Der rechtlich bestimmte Wert überschreitet 6.000 Euro um einen Cent. Die Befreiung wird allein mit dem Kleinvermögenszweig begründet." 80
    (courtExemptionBranches { judicial with amountsWithoutLandAndDebts := some 600001, actualOrder := noAct "V" "Befreiung 1" }),
  demo "EXEMPT-COURT-ASSET-VALUATION-OPEN" "Die Zahl ist angegeben, ihre rechtlich richtige Ermittlung ohne Immobilien und Verbindlichkeiten bleibt offen." 80
    (courtExemptionBranches { judicial with amountLegallyCalculatedWithoutLandAndDebts := .unknown, actualOrder := noAct "V" "Befreiung 1" }),
  demo "EXEMPT-COURT-BUSINESS" "V beantragt die auf den Erwerbsbetrieb bezogene Befreiung zu § 1854 Nummer 4. Eine Gefährdung des Vermögens ist nicht zu besorgen." 80
    (courtExemptionBranches commerceExemption),
  demo "EXEMPT-COURT-BUSINESS-OUTSIDE-SCOPE" "Der Erwerbsbetrieb ist belegt. Der Antrag richtet sich auf eine Beschränkung nach § 1854 Nummer 6." 80
    (courtExemptionBranches { commerceExemption with
      target := { baseTarget with restriction := .otherApproval1854 6 },
      actualOrder := noAct "V" "Befreiung 1" }),
  demo "EXEMPT-COURT-PORTFOLIO" "Ein Depot erfordert häufige Wertpapiergeschäfte. Kapitalmarktkenntnis und Erfahrung von V sind belegt. Die konkrete Beschränkung ist zugeordnet." 80
    (courtExemptionBranches portfolioExemption),
  demo "EXEMPT-COURT-PORTFOLIO-NO-EXPERIENCE" "Das Depot erfordert häufige Geschäfte und V verfügt über Kapitalmarktkenntnis. Rechtlich hinreichende Erfahrung ist verneint." 80
    (courtExemptionBranches { portfolioExemption with sufficientCapitalMarketExperience := .no, actualOrder := noAct "V" "Befreiung 1" }),
  demo "EXEMPT-COURT-RISK" "Antrag und Vermögenswert sind belegt. Das Mündelvermögen wäre bei der Befreiung gefährdet." 80
    (courtExemptionBranches { judicial with wardAssetsEndangered := .yes, actualOrder := noAct "V" "Befreiung 1" }),
  demo "EXEMPT-PARENT-NOMINEE" "A hat V rechtlich wirksam benannt und im Testament gerade von der bezeichneten Beschränkung befreit." 80
    (parentalExemptionBranches parental),
  demo "EXEMPT-PARENT-UNRELATED" "Die behauptete Befreiungsverfügung stammt von einem anderen Elternteil als der maßgebliche Benennungsbefund." 80
    (parentalExemptionBranches { parental with grantedByNominatingParent := "Andere Person" }),
  demo "EXEMPT-PARENT-OUTSIDE-ACCOUNTING-PARAGRAPH" "Geprüft wird die Reichweite der elterlichen Befreiung für § 1865 Absatz 2 neben der gesetzlichen Angabe des Absatzes 1." 80
    (parentalExemptionBranches { parental with target := { baseTarget with restriction := .accountDuty1865 2 } }),
  demo "OVERVIEW-ANNUAL" "Die elterliche Befreiung ist belegt. Ein längeres Intervall wurde nicht festgesetzt. V hat die Jahresübersicht eingereicht." 80
    (overviewBranches overview),
  demo "OVERVIEW-FIVE-YEARS" "Das Gericht setzt für den befreiten Vormund im konkreten Umfang ein Intervall von fünf Jahren wirksam fest." 80
    (overviewBranches longOverview),
  demo "OVERVIEW-SIX-YEARS" "Für denselben Umfang wird ein Intervall von sechs Jahren behauptet." 80
    (overviewBranches { longOverview with legallyFixedIntervalYears := some 6 }),
  demo "OVERVIEW-STATUTORY" "Das Jugendamt ist gesetzlich befreit. Seine jährliche Vermögensübersicht bleibt im geprüften Fall geschuldet." 80
    (overviewBranches { overview with basis := .statutory automatic, overviewSubmission := act "Jugendamt A" "Befreiung 1" 64 }),
  demo "REVOCATION-RISK" "Die Befreiung gilt bislang wirksam. Die Fortführung gefährdet nach rechtlicher Beurteilung das Mündelvermögen. Aufhebung t60, Wirkung t62." 80
    (exemptionReviewBranches review),
  demo "REVOCATION-LOST-BASIS" "Die Voraussetzungen einer konkreten früheren Befreiung liegen nicht mehr vor. Eine zusätzliche Gefährdung bei Fortgeltung ist verneint." 80
    (exemptionReviewBranches { review with requirementsNoLongerMet := .yes, threatenedIfContinued := .no }),
  demo "REVOCATION-PREMATURE-EFFECT" "Die zugeordnete gerichtliche Aufhebung ergeht t60. Dieselbe Aufhebung soll laut Eingabe bereits t59 wirksam geworden sein." 80
    (exemptionReviewBranches { review with revocationEffective := act "V" "Befreiung 1" 59 }),
  demo "INSTRUCTION-NEW-VOLUNTEER" "V führt eine Vormundschaft und hat in der rechtlich bestimmten Vorperiode keine geführt. Instruktion, mündliche Verpflichtung und Angebote sind nach der Bestellung belegt." 80
    (instructionBranches instruction),
  demo "INSTRUCTION-EXPERIENCED-IN-PAST" "Die rechtlich bestätigte Zählung ergibt in den letzten zwei Jahren drei Vormundschaften." 80
    (instructionBranches { instruction with guardianshipsLegallyCountedInLastTwoYears := some 3 }),
  demo "INSTRUCTION-BEFORE-APPOINTMENT" "Die angegebene mündliche Verpflichtung liegt t13 vor dem Wirksamwerden der Bestellung t14." 80
    (instructionBranches { instruction with oralCommitment := act "V" "K" 13 }),
  demo "SUPERVISION-RELEVANT-STANDARDS" "Das Gericht berät und unterstützt V. Es berücksichtigt Amtsführung, Rechte und Sorgegrundsätze in der Aufsicht." 80
    (supervisionBranches supervision (some referral)),
  demo "SUPERVISION-OUTSIDE-1862-REFERENCE" "Geprüft ist allein, ob § 1802 Absatz 2 Satz 3 die Anhörungsvorschrift des § 1862 Absatz 2 enthält." 80
    (supervisionBranches supervision (some { referral with paragraph := "1862", part := some 2 })),
  demo "INSURANCE-ORDER" "Die Versicherung erfasst mögliche Schäden von K durch V. Gerichtliche Verpflichtung zu genau dieser Versicherung ist t29 belegt." 80
    (insuranceBranches insurance),
  demo "INSURANCE-FOREIGN-RISK" "Die bezeichnete Versicherung deckt nach Feststellung keine Schäden von K durch V." 80
    (insuranceBranches { insurance with insuranceConcernsPossibleDamageCausedByGuardianToWard := .no }),
  demo "HEARING-INDICATIONS" "In der geeigneten Akte bestehen Anhaltspunkte für pflichtwidrige Missachtung der Rechte von K. Der Entwicklungsstand trägt die persönliche Anhörung." 80
    (hearingBranches hearing),
  demo "HEARING-NO-INDICATIONS" "Eine persönliche Anhörung wäre geeignet. Die bezeichneten Anhaltspunkte für Pflichtwidrigkeiten sind ausdrücklich verneint." 80
    (hearingBranches { hearing with indicationsOfRightsDisregardedOrInadequate := .no, hearing := noAct "K" "K" }),
  demo "HEARING-DEVELOPMENT-OPEN" "Obwohl Anhaltspunkte bestehen, bleibt die entwicklungsbezogene Eignung der Anhörung offen." 80
    (hearingBranches { hearing with developmentIndicatesHearing := .unknown }),
  demo "DISCUSSION-REPORT" "Das Gericht bespricht den eindeutig zugeordneten Jahresbericht persönlich mit K und zieht V hinzu." 80
    (discussionBranches discussion),
  demo "DISCUSSION-ACCOUNTS-SCOPE" "Die konkrete Rechnungslegung gehört zu einem Umfang des verwalteten Vermögens, der das persönliche Gespräch rechtfertigt." 80
    (discussionBranches { discussion with topic := .accounting, assetsAdministeredJustifyAccountingDiscussion := .yes }),
  demo "DISCUSSION-ACCOUNTS-NO-SUFFICIENT-SCOPE" "Der Umfang des verwalteten Vermögens rechtfertigt nach Fallfeststellung keine persönliche Besprechung dieser Rechnungslegung." 80
    (discussionBranches { discussion with topic := .accounting }),
  demo "DISCUSSION-ECONOMIC-CHANGE" "Eine wesentliche wirtschaftliche Veränderung von K ist festgestellt und die persönliche Besprechung nach seinem Entwicklungsstand angezeigt." 80
    (discussionBranches { discussion with topic := .majorEconomicChange }),
  demo "REMOVE-THREAT" "Als Folge der Fortführung des Amtes durch P ist die Gefährdung des Wohls von K rechtlich festgestellt." 80
    (mandatoryRemovalBranches threat),
  demo "REMOVE-VOLUNTEER" "P ist als Berufsvormund bestellt. Die geeignete V ist jetzt bereit, das Amt ehrenamtlich zu führen. Kindeswohl steht der Entlassung nicht entgegen." 80
    (mandatoryRemovalBranches { threat with threatensWardsWelfare := .no }),
  demo "REMOVE-VOLUNTEER-WELFARE-BAR" "Die geeignete V ist bereit. Die Entlassung des bisherigen P würde aber dem Wohl von K widersprechen." 80
    (mandatoryRemovalBranches { threat with threatensWardsWelfare := .no, removalConflictsWithWelfare := .yes }),
  demo "REMOVE-EMPLOYMENT-END" "M wurde als Vereinsvormund bestellt und scheidet nach der Bestellung aus dem Arbeitsverhältnis mit seinem Vormundschaftsverein aus." 80
    (mandatoryRemovalBranches employment),
  demo "REMOVE-EMPLOYMENT-OTHER-ASSOCIATION" "Belegt ist nur ein Ausscheiden aus dem Arbeitsverhältnis mit einem anderen Verein als dem für die Bestellung erforderlichen." 80
    (mandatoryRemovalBranches { employment with endOfAssociationEmployment := act "M" "Anderer Verein" 33 }),
  demo "REMOVE-LATER-DISQUALIFICATION" "Ein Ausschlussgrund nach § 1784 ist für P im Verfahren t35 nach seiner Bestellung bekannt geworden." 80
    (mandatoryRemovalBranches laterDisqualification),
  demo "REMOVE-PRE-APPOINTMENT-DISQUALIFICATION" "Die Ausschlusslage war bereits t13 bekannt. Maßgeblich ist die t14 wirksam gewordene Bestellung." 80
    (mandatoryRemovalBranches { laterDisqualification with newOrNewlyKnownDisqualification := act "P" "Entlassung D" 13 }),
  demo "REMOVE-OTHER-IMPORTANT-REASON" "In der konkreten Akte ist ein anderer wichtiger Grund für die Entlassung rechtlich festgestellt." 80
    (mandatoryRemovalBranches { threat with importantOtherReason := .yes }),
  demo "REMOVE-OWN-REQUEST" "Nach der Bestellung treten t36 Umstände ein, die Fortsetzung unzumutbar machen. P beantragt t40 seine Entlassung." 80
    (requestedRemovalBranches ownRequested),
  demo "REMOVE-OWN-REQUEST-ABSENT" "Die Fortführung ist aufgrund neuer Tatsachen unzumutbar. P hat ausdrücklich keinen eigenen Entlassungsantrag gestellt." 80
    (requestedRemovalBranches { ownRequested with guardianRequest := noAct "P" "Entlassung D" }),
  demo "REMOVE-ASSOCIATION-REQUEST" "Genau der Verein des bestellten Vereinsvormunds M beantragt t40 dessen Entlassung." 80
    (requestedRemovalBranches requestedByAssociation),
  demo "REMOVE-ASSOCIATION-REQUEST-WRONG" "Ein anderer Verein beantragt die Entlassung von M im eigenen Namen." 80
    (requestedRemovalBranches { requestedByAssociation with associationRequest := act "Anderer Verein" "Entlassung D" 40 }),
  demo "WELFARE-REQUEST-GUARDIAN" "P beantragt aus Gründen des Kindeswohls seine Entlassung. Entgegenstehender Wille und Ehrenamtsvorrang werden in der Wechselentscheidung berücksichtigt." 80
    (welfareRemovalBranches { welfare with role := .incumbent, request := act "P" "Entlassung D" 44 }),
  demo "WELFARE-REQUEST-CANDIDATE" "Die neue Interessentin V bietet im Interesse von K die Übernahme des Amtes an und stellt den Entlassungsantrag." 80
    (welfareRemovalBranches { welfare with
      role := .candidate, interestedCandidate := "V", request := act "V" "Entlassung D" 44,
      newCandidateOffersInWardsInterest := .yes }),
  demo "WELFARE-REQUEST-WARD-14" "K stellt mit vierzehn Jahren den Antrag. Ein inzwischen entgegenstehender Wille bei der konkret geprüften Auswahl ist berücksichtigt." 80
    (welfareRemovalBranches welfare),
  demo "WELFARE-REQUEST-WARD-13" "Der Antrag stammt vom dreizehnjährigen K. Ein Antrag anderer Berechtigter wurde nicht gestellt." 80
    (welfareRemovalBranches { welfare with completedWardAgeAtApplication := some 13 }),
  demo "WELFARE-REQUEST-OTHER-PERSON" "S beantragt die Entlassung und macht ein rechtlich berechtigtes Interesse von K geltend." 80
    (welfareRemovalBranches { welfare with
      role := .thirdPerson, thirdPerson := "S", request := act "S" "Entlassung D" 44,
      thirdPersonAssertsLegitimateInterestOfWard := .yes }),
  demo "WELFARE-REQUEST-OPPOSITION-IGNORED" "Der zulässige Entlassungsantrag liegt vor. Ein inzwischen entgegenstehender Wille bleibt in der Wechselbeurteilung ausdrücklich unberücksichtigt." 80
    (welfareRemovalBranches { welfare with opposingWillActuallyConsidered := .no }),
  demo "REMOVE-ORDER-BEFORE-EFFECT" "Der Entlassungsbeschluss ergeht t66. Wirksamkeit ist erst t70 festgestellt." 69
    (effectiveRemovalBranches { dismissal with reviewedAt := 69 }),
  demo "REMOVE-ORDER-EFFECTIVE" "Der konkret zugeordnete gerichtliche Entlassungsbeschluss ergeht t66 und wird t70 wirksam." 70
    (effectiveRemovalBranches dismissal),
  demo "REMOVE-ORDER-HISTORICAL-OFFICE" "Das Amt ist bei der Bewertung beendet. Die vorherige Amtsstellung von P beim Beschluss t66 ist gesondert bestätigt." 80
    (effectiveRemovalBranches { dismissal with reviewedAt := 80, context := {
      (context professional) with office := { office professional with stillInOffice := .no } } }),
  demo "REMOVE-ORDER-PRIOR-OFFICE-OPEN" "Der Beschluss ist bezeichnet. Ein passender historischer Amtsbeleg des betroffenen Vormunds beim Erlass fehlt." 80
    (effectiveRemovalBranches { dismissal with reviewedAt := 80, priorOfficeAtDecision := none })
]

def package : Package := {
  id := "guardianship-exemptions-and-removal"
  title := "Befreiung, gerichtliche Aufsicht und Entlassung des Vormunds nach §§ 1801–1804 BGB"
  cases
}

end GermanLegalLean.BGB.GuardianshipExemptionsAndRemoval
