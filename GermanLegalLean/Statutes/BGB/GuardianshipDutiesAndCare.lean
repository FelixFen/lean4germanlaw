import GermanLegalLean.Statutes.BGB.GuardianshipSelectionAndOfficial
import GermanLegalLean.Statutes.BGB.ParentalCustody

namespace GermanLegalLean.BGB.GuardianshipDutiesAndCare

open GuardianshipAppointment
open GuardianshipSelectionAndOfficial (BirthOfficialFacts ContestOfficialFacts ConfidentialBirthFacts
  namedYouthOfficeAtBirth namedYouthOfficeAtContestFinality namedYouthOfficeAtConfidentialBirth)
open KinshipAndParentage (Event)

private def developmentalRightId := "bgb.1788.1.1.development-and-self-responsibility"
private def safeguardedCareRightId := "bgb.1788.1.2.protected-care-and-education"
private def personalContactRightId := "bgb.1788.1.3.ward-right-to-personal-contact"
private def respectRightId := "bgb.1788.1.4.respect-will-ties-religion-and-culture"
private def participationRightId := "bgb.1788.1.5.developmentally-appropriate-participation"
private def generalCareId := "bgb.1789.1.1.care-right-and-duty"
private def limitedByCustodianId := "bgb.1789.1.2.custodian-exception-and-joint-care"
private def representationId := "bgb.1789.2.1.guardian-representation"
private def correspondingExclusionId := "bgb.1789.2.2.corresponding-representation-bar"
private def removalPowerId := "bgb.1789.2.3.court-may-remove-representation-for-matter"
private def removalInterestId := "bgb.1789.2.4.removal-ordinarily-requires-substantial-conflict"
private def wardDebtId := "bgb.1789.3.1.corresponding-limit-on-represented-ward-debt"
private def independenceId := "bgb.1790.1.1.independence-interests-and-welfare"
private def selfResponsibilityId := "bgb.1790.2.1.consider-and-promote-growing-autonomy"
private def consultAndParticipateId := "bgb.1790.2.2.discuss-and-participate-where-appropriate"
private def seekAgreementId := "bgb.1790.2.2.aim-for-agreement"
private def parentalRelationshipId := "bgb.1790.2.3.consider-parent-relationships-for-welfare"
private def guardianContactId := "bgb.1790.3.1.guardian-entitled-and-obliged-to-contact"
private def usualContactId := "bgb.1790.3.2.monthly-usual-place-unless-case-warrants-change"
private def informationId := "bgb.1790.4.1.information-on-wards-personal-circumstances"
private def moveNoticeId := "bgb.1790.5.1.inform-former-youth-office"
private def moveExceptionId := "bgb.1790.5.2.association-guardian-and-association-excluded"
private def admissionId := "bgb.1791.1.possible-admission-to-guardians-household"
private def mutualSupportId := "bgb.1791.2.reciprocal-assistance-and-consideration"
private def householdServiceId := "bgb.1791.2.corresponding-household-service"
private def jointSpousesId := "bgb.1792.1.1.joint-conduct-by-appointed-spouses"
private def cooperationId := "bgb.1792.2.1.reciprocal-information-and-cooperation"
private def heedGuardianId := "bgb.1792.3.1.additional-custodian-includes-guardians-view"
private def jointFosterId := "bgb.1792.4.1.foster-custodian-and-guardian-decide-by-agreement"
private def jointRepresentationId := "bgb.1792.5.1.joint-representation-receipt-and-emergency"
private def courtDisagreementId := "bgb.1793.1.1.court-resolves-care-disagreement-on-application"
private def jointDisagreementId := "bgb.1793.1.1.1.disagreement-of-joint-guardians"
private def siblingsDisagreementId := "bgb.1793.1.1.2.disagreement-about-matter-shared-by-siblings"
private def custodianDisagreementId := "bgb.1793.1.1.3.disagreement-between-guardian-and-custodian"
private def eligibleApplicantId := "bgb.1793.2.1.guardian-custodian-or-ward-of-fourteen-can-apply"
private def liabilityId := "bgb.1794.1.1.guardian-liable-for-damage-caused-by-breach"
private def noFaultId := "bgb.1794.1.2.no-liability-without-responsibility"
private def correspondingLiabilityId := "bgb.1794.1.3.corresponding-section-1826"
private def ownCareId := "bgb.1794.2.1.own-care-standard-for-voluntary-household"
private def personalScopeId := "bgb.1795.1.1.personal-care-matters-and-ward-rights"
private def continuingCareId := "bgb.1795.1.2.personal-care-responsibility-outside-own-household"
private def correspondingPersonalRulesId := "bgb.1795.1.3.corresponding-personal-care-rules"
private def requiredApprovalId := "bgb.1795.2.1.family-court-approval-required"
private def apprenticeshipId := "bgb.1795.2.1.1.apprenticeship-longer-than-one-year"
private def workContractId := "bgb.1795.2.1.2.employment-personal-performance-longer-than-one-year"
private def foreignResidenceId := "bgb.1795.2.1.3.move-of-habitual-residence-abroad"
private def grantApprovalId := "bgb.1795.3.1.approval-only-with-ward-rights-and-welfare"
private def correspondingApprovalId := "bgb.1795.4.1.corresponding-approval-procedure"
private def adultApprovalId := "bgb.1795.4.2.adult-wards-own-approval-substitutes"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]
private def absent (source label : String) (value : Evidence) : Guard := .deny (fact source label value)

private def named (source label expected actual : String) : Guard :=
  if expected.isEmpty || actual.isEmpty then fact source (label ++ " · Zuordnung offen") .unknown
  else .check label (expected == actual)

private def sameWardCase (a b : WardCase) : Guard :=
  .check "Betroffenes Kind und Fallakte stimmen überein" (a.ward == b.ward && a.docket == b.docket)

private def ageAtLeast (years : Option Nat) (least : Nat) (source label : String) : Guard :=
  match years with
  | some age => .check s!"{label} ({age} ≥ {least})" (age ≥ least)
  | none => fact source label .unknown

private def chronological (a b : Event) (source label : String) (strict : Bool := true) : Guard :=
  match a.time, b.time with
  | some x, some y =>
    if x > y then fact source (label ++ " · widersprüchliche Reihenfolge") .disputed else
    if strict && x == y then fact source (label ++ " · gleiche Zeitmarke") .unknown else .top
  | _, _ => fact source (label ++ " · Zeitpunkte offen") .unknown

inductive OfficeEntry where
  | judicial (order : Appointment)
  | ordinaryBirth (status : BirthOfficialFacts)
  | afterPaternityContest (status : ContestOfficialFacts)
  | confidentialBirth (status : ConfidentialBirthFacts)
  | otherLegallyEstablished (source : String) (act : CaseAct)
  | unknown | disputed
  deriving Repr

structure WardOffice where
  case : WardCase
  holder : Candidate
  entry : OfficeEntry := .unknown
  stillInOffice : Evidence := .unknown
  deriving Repr

def activeOffice (f : WardOffice) (source : String) : Guard :=
  .all [.check "Mündel, Vormund und Akte sind bestimmt"
      (!f.case.ward.isEmpty && !f.case.docket.isEmpty && !f.holder.id.isEmpty && f.case.ward != f.holder.id),
    fact source "Das konkrete Amt besteht zum geprüften Zeitpunkt fort" f.stillInOffice,
    match f.entry with
    | .judicial a => .all [sameWardCase f.case a.case,
        .check "Der handelnde Vormund ist der bestellte Amtsträger"
          (f.holder.id == a.candidate.id && f.holder.kind == a.candidate.kind),
        .any [effectiveDefinitiveAppointment a f.case.asOf, effectiveInterimAppointment a f.case.asOf]]
    | .ordinaryBirth b => .all [sameWardCase f.case b.case,
        .check "Vormund ist das bezeichnete Jugendamt"
          (f.holder.id == b.office.authority.id && f.holder.kind == .youthOffice),
        namedYouthOfficeAtBirth { b with case := f.case }]
    | .afterPaternityContest b => .all [sameWardCase f.case b.case,
        .check "Vormund ist das bei Rechtskraft bezeichnete Jugendamt"
          (f.holder.id == b.office.authority.id && f.holder.kind == .youthOffice),
        namedYouthOfficeAtContestFinality { b with case := f.case }]
    | .confidentialBirth b => .all [sameWardCase f.case b.case,
        .check "Vormund ist das für die vertrauliche Geburt bezeichnete Jugendamt"
          (f.holder.id == b.office.authority.id && f.holder.kind == .youthOffice),
        namedYouthOfficeAtConfidentialBirth { b with case := f.case }]
    | .otherLegallyEstablished legalSource act =>
      .all [.check "Weitere Rechtsgrundlage der Vormundschaft ist ausdrücklich bezeichnet" !legalSource.isEmpty,
        act.by f.case source s!"Amtsbegründender Vorgang nach {legalSource} ist für diesen Vormund und dieses Kind bestätigt" f.case.asOf]
    | .unknown => fact source "Bestellung oder gesetzlicher Amtseintritt ist für diese Person nicht geklärt" .unknown
    | .disputed => fact source "Rechtliche Grundlage des Amts ist widersprüchlich eingegeben" .disputed]

private def officeAt (f : WardOffice) (t : Tick) : WardOffice :=
  { f with case := { f.case with asOf := t } }

structure WardRightsFacts where
  office : WardOffice
  matter : String := ""
  concernsThisWard : Evidence := .unknown
  participationIndicatedByDevelopment : Evidence := .unknown
  deriving Repr

def participationGround (f : WardRightsFacts) (source : String) : Guard :=
  .all [activeOffice f.office source, .check "Angelegenheit des Mündels ist bezeichnet" !f.matter.isEmpty,
    fact source "Angelegenheit betrifft diesen Mündel" f.concernsThisWard,
    fact source "Beteiligung ist nach Entwicklungsstand dieses Mündels in dieser Angelegenheit angezeigt"
      f.participationIndicatedByDevelopment]

structure MatterAct where
  party : String := ""
  matter : String := ""
  act : CaseAct := {}
  deriving Repr

def MatterAct.by (f : MatterAct) (c : WardCase) (party matter source label : String) : Guard :=
  .all [named source "Gerichtlicher oder tatsächlicher Vorgang gehört zur bezeichneten Person" party f.party,
    named source "Vorgang betrifft genau diese Sorgeangelegenheit" matter f.matter,
    f.act.by c source label c.asOf]

inductive CareField where
  | personal | property | unknown | disputed
  deriving BEq, Repr

structure MatterScope where
  office : WardOffice
  matter : String := ""
  field : CareField := .unknown
  delegated : Option CareAppointment := none
  coversMatter : Evidence := .unknown
  delegatedOfficeStillActive : Evidence := .unknown
  noFurtherCustodianForMatter : Evidence := .unknown
  deriving Repr

def coveredMatter (f : MatterScope) (source : String) : Guard :=
  .all [activeOffice f.office source, .check "Konkrete Personen- oder Vermögenssache ist bezeichnet" !f.matter.isEmpty,
    fact source "Die Angelegenheit gehört zur Personen- oder Vermögenssorge"
      (match f.field with | .personal | .property => .yes | .unknown => .unknown | .disputed => .disputed)]

def simultaneousCareAssignment (f : MatterScope) (source : String) : Guard :=
  .all [coveredMatter f source,
    match f.delegated with
    | some d => .all [sameWardCase f.office.case d.case,
        named source "Pflegerbeschluss gehört zu diesem Vormund" f.office.holder.id d.guardian,
        operativeCareAppointment d f.office.case.asOf source,
        fact source "Diese Pflegschaft besteht zum Prüfzeitpunkt noch" f.delegatedOfficeStillActive,
        fact source "Gerade die geprüfte Angelegenheit liegt im sachlichen Pflegeumfang" f.coversMatter]
    | none => absent source "Vollständiger Rechtsbefund schließt einen Pfleger für genau diese Angelegenheit aus"
        f.noFurtherCustodianForMatter]

private def exerciseIs (f : MatterScope) (joint : Bool) (source : String) : Guard :=
  .all [simultaneousCareAssignment f source,
    match (f.delegated.map CareAppointment.exercise : Option ExerciseMode) with
    | some .jointlyWithGuardian => .check "Sorgeangelegenheit ist dem Pfleger gemeinsam mit dem Vormund zugewiesen" joint
    | some .alone => .check "Sorgeangelegenheit ist dem Pfleger zur alleinigen Wahrnehmung zugewiesen" (!joint)
    | some .disputed => fact source "Einzel- oder Gemeinschaftszuständigkeit ist widersprüchlich" .disputed
    | _ => fact source "Einzel- oder Gemeinschaftszuständigkeit des Pflegers ist bestimmt" .unknown]

def soleCustodianExcludesGuardian (f : MatterScope) : Guard :=
  exerciseIs f false limitedByCustodianId

def jointlyRetainedGuardiansCare (f : MatterScope) : Guard :=
  exerciseIs f true limitedByCustodianId

def guardianCaresForMatter (f : MatterScope) : Guard :=
  .all [coveredMatter f generalCareId,
    .any [jointlyRetainedGuardiansCare f, .all [.deny (simultaneousCareAssignment f limitedByCustodianId),
      fact limitedByCustodianId "Weitere Bestellung eines Pflegers für diese Sorgeangelegenheit ist ausgeschlossen"
        f.noFurtherCustodianForMatter]]]

structure RepresentationFacts where
  matter : MatterScope
  actId : String := ""
  exactActConcernsMatter : Evidence := .unknown
  section1824ExcludesExactAct : Evidence := .unknown
  section181ExcludesExactAct : Evidence := .unknown
  conflictWithGuardian : Evidence := .unknown
  conflictWithRepresentedThirdParty : Evidence := .unknown
  conflictWithProtectedRelativeOrSpouse : Evidence := .unknown
  justifiedDepartureFromNoRemoval : Evidence := .unknown
  removalIssued : MatterAct := {}
  removalEffective : MatterAct := {}
  noOtherEffectiveRemoval : Evidence := .unknown
  deriving Repr

private def specificRepresentation (f : RepresentationFacts) (source : String) : Guard :=
  .all [guardianCaresForMatter f.matter, .check "Vertretungsakt ist genau bezeichnet" !f.actId.isEmpty,
    fact source "Geprüfte Vertretung betrifft die bezeichnete Einzelangelegenheit dieses Mündels" f.exactActConcernsMatter]

def excludedViaSection1824 (f : RepresentationFacts) : Guard :=
  .all [specificRepresentation f correspondingExclusionId,
    .any [fact correspondingExclusionId "Ausschluss nach § 1824 Absatz 1 ist nach Gegenstand und Parteien rechtlich festgestellt"
        f.section1824ExcludesExactAct,
      fact correspondingExclusionId "Ein eigenständiger Ausschluss nach § 181 ist festgestellt" f.section181ExcludesExactAct]]

def substantialRepresentationConflict (f : RepresentationFacts) : Guard :=
  .all [specificRepresentation f removalInterestId,
    .any [fact removalInterestId "Interessen des Mündels stehen in erheblichem Gegensatz zum Interesse des Vormunds"
        f.conflictWithGuardian,
      fact removalInterestId "Erheblicher Interessengegensatz betrifft den vom Vormund vertretenen Dritten"
        f.conflictWithRepresentedThirdParty,
      fact removalInterestId "Erheblicher Interessengegensatz betrifft eine Person aus § 1824 Absatz 1 Nummer 1"
        f.conflictWithProtectedRelativeOrSpouse]]

def courtMayWithdrawRepresentation (f : RepresentationFacts) : Guard :=
  .all [specificRepresentation f removalPowerId,
    .any [substantialRepresentationConflict f,
      fact removalInterestId "Ein rechtlich begründeter Ausnahmefall vom Sollmaßstab ist festgestellt"
        f.justifiedDepartureFromNoRemoval]]

def effectiveWithdrawal (f : RepresentationFacts) : Guard :=
  let c := f.matter.office.case
  let guardian := f.matter.office.holder.id
  .all [specificRepresentation f removalPowerId,
    f.removalIssued.by c guardian f.matter.matter removalPowerId "Familiengericht hat die Vertretung wirksam zum Anlass des Beschlusses entzogen",
    f.removalEffective.by c guardian f.matter.matter removalPowerId "Vertretungsentziehung erfasst diese Angelegenheit und ist wirksam",
    chronological f.removalIssued.act.event f.removalEffective.act.event removalPowerId
      "Wirksamkeit der Entziehung liegt frühestens beim Erlass" false]

def guardianRepresentationFor (f : RepresentationFacts) : Guard :=
  .all [specificRepresentation f representationId, .deny (excludedViaSection1824 f),
    .deny (effectiveWithdrawal f),
    fact removalPowerId "Vollständiger Befund schließt weitere wirksame Entziehungen in der Sache aus"
      f.noOtherEffectiveRemoval]

structure WardDebtFacts where
  representation : RepresentationFacts
  debt : String := ""
  legalDebtFromThatExactRepresentativeAct : Evidence := .unknown
  liability : ParentalCustody.LiabilityFacts := {}
  evaluatedAt : Tick
  deriving Repr

def correspondingWardDebtLimit (f : WardDebtFacts) : Guard :=
  .all [guardianRepresentationFor f.representation, .check "Konkrete Verbindlichkeit des Mündels ist bezeichnet" !f.debt.isEmpty,
    fact wardDebtId "Verbindlichkeit ist im Umfang gerade dieses wirksamen Vertreterhandelns für den Mündel begründet"
      f.legalDebtFromThatExactRepresentativeAct,
    ParentalCustody.representedDebt f.liability,
    ParentalCustody.limitedLiability f.liability f.evaluatedAt]

structure DevelopmentFacts where
  rights : WardRightsFacts
  circumstancesOfAutonomyConsidered : Evidence := .unknown
  growingAutonomySupported : Evidence := .unknown
  discussedWithWard : Evidence := .unknown
  wardTookPart : Evidence := .unknown
  soughtAgreement : Evidence := .unknown
  actualAgreement : Evidence := .unknown
  parentRelationshipConsideredForWelfare : Evidence := .unknown
  deriving Repr

def autonomySupported (f : DevelopmentFacts) : Guard :=
  .all [activeOffice f.rights.office selfResponsibilityId,
    fact selfResponsibilityId "Wachsende Fähigkeit und wachsendes Bedürfnis zur Selbständigkeit wurden berücksichtigt"
      f.circumstancesOfAutonomyConsidered,
    fact selfResponsibilityId "Wachsendes selbständiges und verantwortungsbewusstes Handeln wurde gefördert"
      f.growingAutonomySupported]

def discussionAndParticipationFulfilled (f : DevelopmentFacts) : Guard :=
  .all [participationGround f.rights consultAndParticipateId,
    fact consultAndParticipateId "Diese Angelegenheit wurde mit dem Mündel besprochen" f.discussedWithWard,
    fact consultAndParticipateId "Mündel wurde an gerade dieser Entscheidung beteiligt" f.wardTookPart]

def dutyToSeekAgreement (f : DevelopmentFacts) : Guard :=
  participationGround f.rights seekAgreementId

def effortsTowardAgreement (f : DevelopmentFacts) : Guard :=
  .all [dutyToSeekAgreement f, fact seekAgreementId "Vormund hat Einvernehmen zu dieser Angelegenheit angestrebt" f.soughtAgreement]

inductive ContactInterval where
  | monthly | shorter | longer | unknown | disputed
  deriving BEq, Repr

structure ContactFacts where
  office : WardOffice
  recommendedInterval : ContactInterval := .unknown
  usualPlaceDeviationRequired : Evidence := .unknown
  contactActual : MatterAct := {}
  contactWasPersonal : Evidence := .unknown
  deriving Repr

def contactIntervalApplies (f : ContactFacts) (pattern : ContactInterval) : Guard :=
  .all [activeOffice f.office usualContactId,
    fact usualContactId "Besuchsabstand entspricht den festgestellten Anforderungen des Einzelfalls"
      (match f.recommendedInterval with
      | .unknown => .unknown | .disputed => .disputed | actual => if actual == pattern then .yes else .no)]

def usualPlaceApplies (f : ContactFacts) : Guard :=
  .all [activeOffice f.office usualContactId,
    absent usualContactId "Ein anderer Besuchsort ist im Einzelfall geboten" f.usualPlaceDeviationRequired]

def differentPlaceApplies (f : ContactFacts) : Guard :=
  .all [activeOffice f.office usualContactId,
    fact usualContactId "Ein anderer Besuchsort ist im Einzelfall geboten" f.usualPlaceDeviationRequired]

def personalContactRecorded (f : ContactFacts) : Guard :=
  .all [activeOffice f.office guardianContactId,
    f.contactActual.by f.office.case f.office.holder.id f.office.case.ward guardianContactId
      "Persönlicher Kontakt zum Mündel ist als eigener Vorgang belegt",
    fact guardianContactId "Kontakt fand tatsächlich persönlich statt" f.contactWasPersonal]

inductive RequesterClass where
  | closeRelative | trustedPerson | other | unknown | disputed
  deriving Repr

structure InformationRequest where
  office : WardOffice
  requester : String := ""
  requesterClass : RequesterClass := .unknown
  requesterAskedForPersonalCircumstances : MatterAct := {}
  legitimateInterest : Evidence := .unknown
  conflictsWithChildWelfare : Evidence := .unknown
  reasonableForGuardian : Evidence := .unknown
  deriving Repr

def personalInformationOwed (f : InformationRequest) : Guard :=
  .all [activeOffice f.office informationId,
    fact informationId "Auskunftsverlangender ist nahestehender Angehöriger oder sonstige Vertrauensperson"
      (match f.requesterClass with
      | .closeRelative | .trustedPerson => .yes | .other => .no | .unknown => .unknown | .disputed => .disputed),
    f.requesterAskedForPersonalCircumstances.by f.office.case f.requester f.office.case.ward informationId
      "Die bezeichnete Person verlangt Auskunft über persönliche Verhältnisse gerade dieses Mündels",
    fact informationId "Die Person hat am Inhalt ihrer Anfrage ein berechtigtes Interesse" f.legitimateInterest,
    absent informationId "Auskunft in dem geprüften Umfang widerspricht dem Wohl des Mündels" f.conflictsWithChildWelfare,
    fact informationId "Auskunft im bezeichneten Umfang ist dem Vormund zuzumuten" f.reasonableForGuardian]

structure ResidenceOfficeMove where
  office : WardOffice
  oldOffice : String := ""
  newOffice : String := ""
  relocation : CaseAct := {}
  habitualResidenceMovedAcrossOfficeDistricts : Evidence := .unknown
  notice : MatterAct := {}
  deriving Repr

def officeDistrictMove (f : ResidenceOfficeMove) : Guard :=
  .all [activeOffice f.office moveNoticeId,
    .check "Bisher und danach örtlich zuständige Jugendämter sind zwei verschiedene Stellen"
      (!f.oldOffice.isEmpty && !f.newOffice.isEmpty && f.oldOffice != f.newOffice),
    f.relocation.by f.office.case moveNoticeId "Gewöhnlicher Aufenthalt dieses Mündels wurde tatsächlich verlegt"
      f.office.case.asOf,
    match f.relocation.event.time with
    | some t => activeOffice (officeAt f.office t) moveNoticeId
    | none => fact moveNoticeId "Amtsbezug im Zeitpunkt der Aufenthaltsverlegung ist bestätigt" .unknown,
    fact moveNoticeId "Rechtlich erheblicher Aufenthaltswechsel erfasst die Bezirke der beiden bezeichneten Jugendämter"
      f.habitualResidenceMovedAcrossOfficeDistricts]

def associationExemptFromMoveNotice (f : ResidenceOfficeMove) : Guard :=
  .all [officeDistrictMove f,
    .any [associationEmployeeCategory f.office.holder, associationInterimCategory f.office.holder]]

def moveNoticeOwed (f : ResidenceOfficeMove) : Guard :=
  .all [officeDistrictMove f, .deny (associationExemptFromMoveNotice f)]

def moveNoticePerformed (f : ResidenceOfficeMove) : Guard :=
  .all [moveNoticeOwed f,
    f.notice.by f.office.case f.office.holder.id f.oldOffice moveNoticeId
      "Vormund teilte dem Jugendamt des bisherigen gewöhnlichen Aufenthalts den bezeichneten Wechsel mit",
    chronological f.relocation.event f.notice.act.event moveNoticeId "Mitteilung erfolgt bei oder nach der Verlegung" false]

structure HouseholdFacts where
  care : MatterScope
  takesIntoOwnHouseholdForCare : MatterAct := {}
  continuesInHousehold : Evidence := .unknown
  isEducatedOrMaintainedByGuardian : Evidence := .unknown
  serviceWithinAbilitiesAndPosition : Evidence := .unknown
  deriving Repr

def guardianMayAdmitToHousehold (f : HouseholdFacts) : Guard :=
  .all [guardianCaresForMatter f.care, fact admissionId "Aufnahme betrifft die Personensorge"
    (match f.care.field with | .personal => .yes | .property => .no | .unknown => .unknown | .disputed => .disputed)]

def admittedToOwnHousehold (f : HouseholdFacts) : Guard :=
  .all [guardianMayAdmitToHousehold f,
    f.takesIntoOwnHouseholdForCare.by f.care.office.case f.care.office.holder.id f.care.office.case.ward admissionId
      "Vormund hat diesen Mündel zur Pflege und Erziehung in seinen eigenen Haushalt aufgenommen",
    fact mutualSupportId "Mündel gehört dem Haushalt im maßgeblichen Zeitpunkt weiterhin an" f.continuesInHousehold]

def householdServiceDuty (f : HouseholdFacts) : Guard :=
  .all [admittedToOwnHousehold f,
    fact householdServiceId "Mündel wird im Haushalt vom Vormund erzogen oder unterhalten"
      f.isEducatedOrMaintainedByGuardian,
    fact householdServiceId "Beurteilte Haushaltssache entspricht Kräften und Lebensstellung dieses Mündels"
      f.serviceWithinAbilitiesAndPosition]

structure JointSpousesFacts where
  first : WardOffice
  second : WardOffice
  marriageBetweenHolders : Evidence := .unknown
  sameJointAppointmentEffective : Evidence := .unknown
  deriving Repr

def spousesConductJointly (f : JointSpousesFacts) : Guard :=
  .all [activeOffice f.first jointSpousesId, activeOffice f.second jointSpousesId,
    sameWardCase f.first.case f.second.case,
    .check "Beide amtierenden Vormünder sind verschieden und zum selben Zeitpunkt geprüft"
      (f.first.holder.id != f.second.holder.id && f.first.case.asOf == f.second.case.asOf),
    fact jointSpousesId "Beide Amtsinhaber sind miteinander verheiratet" f.marriageBetweenHolders,
    fact jointSpousesId "Diese beiden Ehegatten sind gerade für diesen Mündel gemeinschaftlich bestellt"
      f.sameJointAppointmentEffective]

def guardianCustodianCooperate (f : MatterScope) : Guard :=
  simultaneousCareAssignment f cooperationId

private def assignedAs (f : MatterScope) (kind : CareAppointmentKind) (source : String) : Guard :=
  .all [simultaneousCareAssignment f source,
    match f.delegated with
    | some a => a.kindIs kind source
    | none => fact source "Zuordnung des Pflegers zur gesetzlichen Bestellungsart ist offen" .unknown]

def additionalCustodianMustIncludeView (f : MatterScope) : Guard :=
  assignedAs f .additionalWithVolunteer heedGuardianId

def fosterJointAgreementRequired (f : MatterScope) : Guard :=
  .all [assignedAs f .fosterCarer jointFosterId, exerciseIs f true jointFosterId]

inductive JointTeam where
  | spouses (both : JointSpousesFacts)
  | fosterCare (matter : MatterScope)
  deriving Repr

def JointTeam.basis (team : JointTeam) : Guard :=
  match team with
  | .spouses both => spousesConductJointly both
  | .fosterCare matter => fosterJointAgreementRequired matter

def JointTeam.case (team : JointTeam) : WardCase :=
  match team with
  | .spouses both => both.first.case
  | .fosterCare matter => matter.office.case

def JointTeam.first (team : JointTeam) : String :=
  match team with
  | .spouses both => both.first.holder.id
  | .fosterCare matter => matter.office.holder.id

def JointTeam.second (team : JointTeam) : String :=
  match team with
  | .spouses both => both.second.holder.id
  | .fosterCare matter => matter.delegated.map (·.carer) |>.getD ""

structure JointTransaction where
  team : JointTeam
  matter : String
  representationScopeForTheActConfirmed : Evidence := .unknown
  regularCommonRepresentation : Evidence := .unknown
  wardActToBeReceived : MatterAct := {}
  dangerEmergencyAction : MatterAct := {}
  dangerInDelayAtAct : Evidence := .unknown
  actNecessaryForWelfare : Evidence := .unknown
  emergencyAnswerToOther : MatterAct := {}
  otherInformedPromptly : Evidence := .unknown
  deriving Repr

private def jointTransactionScope (f : JointTransaction) : Guard :=
  .all [f.team.basis, fact jointRepresentationId
    "Beide Beteiligten sind zum einschlägigen Zeitpunkt tatsächlich für den konkreten Vertretungsgegenstand berechtigt"
    f.representationScopeForTheActConfirmed,
    match f.team with
    | .spouses _ => .check "Geschäft betrifft eine bestimmte gemeinsame Angelegenheit" !f.matter.isEmpty
    | .fosterCare s => named jointRepresentationId "Die Vertretung liegt in genau der gemeinschaftlich übertragenen Pflegschaftssache"
        s.matter f.matter]

def commonActionRequired (f : JointTransaction) : Guard :=
  jointTransactionScope f

def commonActionPerformed (f : JointTransaction) : Guard :=
  .all [commonActionRequired f,
    fact jointRepresentationId "Bei diesem aktiven Vertretungsgeschäft haben beide gemeinschaftlich gehandelt"
      f.regularCommonRepresentation]

def oneOfJointTeamSufficesForReceipt (f : JointTransaction) : Guard :=
  .all [jointTransactionScope f,
    .any [f.wardActToBeReceived.by f.team.case f.team.first f.matter jointRepresentationId
        "Die Erklärung gegenüber dem Mündel ging einem der gemeinsam vertretungsberechtigten Beteiligten zu",
      f.wardActToBeReceived.by f.team.case f.team.second f.matter jointRepresentationId
        "Die Erklärung gegenüber dem Mündel ging einem der gemeinsam vertretungsberechtigten Beteiligten zu"]]

def necessaryEmergencyActByOne (f : JointTransaction) : Guard :=
  .all [jointTransactionScope f,
    .any [f.dangerEmergencyAction.by f.team.case f.team.first f.matter jointRepresentationId
        "Erster gemeinschaftlich Berechtigter nahm gerade diese Rechtshandlung vor",
      f.dangerEmergencyAction.by f.team.case f.team.second f.matter jointRepresentationId
        "Zweiter gemeinschaftlich Berechtigter nahm gerade diese Rechtshandlung vor"],
    fact jointRepresentationId "Gefahr im Verzug bei der zugeordneten Rechtshandlung ist festgestellt" f.dangerInDelayAtAct,
    fact jointRepresentationId "Rechtshandlung war zum Wohl des Mündels notwendig" f.actNecessaryForWelfare]

def emergencyNoticeOccurredPromptly (f : JointTransaction) : Guard :=
  let other := if f.dangerEmergencyAction.party == f.team.first then f.team.second else f.team.first
  .all [necessaryEmergencyActByOne f,
    f.emergencyAnswerToOther.by f.team.case other f.matter jointRepresentationId "Der jeweils andere Beteiligte wurde von der Eilrechtshandlung unterrichtet",
    chronological f.dangerEmergencyAction.act.event f.emergencyAnswerToOther.act.event jointRepresentationId
      "Unterrichtung liegt bei oder nach der Eilrechtshandlung" false,
    fact jointRepresentationId "Unterrichtung gerade des anderen Beteiligten ist unverzüglich erfolgt" f.otherInformedPromptly]

inductive DisagreementParties where
  | jointlyAppointed (both : JointSpousesFacts)
  | differentSiblingGuardians (a b : WardOffice) (siblings : Evidence) (matterConcernsBoth : Evidence)
  | guardianAndCustodian (matter : MatterScope)
  deriving Repr

def DisagreementParties.case (people : DisagreementParties) : WardCase :=
  match people with
  | .jointlyAppointed f => f.first.case
  | .differentSiblingGuardians a .. => a.case
  | .guardianAndCustodian f => f.office.case

inductive ApplicationRole where
  | guardian | custodian | ward | other | unknown | disputed
  deriving Repr

structure DisagreementFacts where
  parties : DisagreementParties
  matter : String
  verifiedDifferenceOfViews : Evidence := .unknown
  applicant : ApplicationRole := .unknown
  application : MatterAct := {}
  completedAgeAtApplication : Option Nat := none
  deriving Repr

def disagreementScope (f : DisagreementFacts) : Guard :=
  .all [.check "Streitige Sorgeangelegenheit ist konkret bezeichnet" !f.matter.isEmpty,
    match f.parties with
    | .jointlyAppointed both => spousesConductJointly both
    | .differentSiblingGuardians a b siblings affectsBoth =>
      .all [activeOffice a siblingsDisagreementId, activeOffice b siblingsDisagreementId,
        .check "Verschiedene Geschwister haben verschiedene Vormünder im selben Prüfzeitpunkt"
          (a.case.ward != b.case.ward && a.holder.id != b.holder.id && a.case.asOf == b.case.asOf),
        fact siblingsDisagreementId "Betroffene Kinder sind rechtlich Geschwister" siblings,
        fact siblingsDisagreementId "Die konkret bezeichnete Sorgeangelegenheit betrifft beide Geschwister gemeinsam"
          affectsBoth]
    | .guardianAndCustodian s =>
      .all [named custodianDisagreementId "Der Streit betrifft die zugeordnete Sorgeangelegenheit" s.matter f.matter,
        .any [assignedAs s .additionalWithVolunteer custodianDisagreementId, assignedAs s .fosterCarer custodianDisagreementId]]]

private def partiesAt (f : DisagreementParties) (t : Tick) : DisagreementParties :=
  match f with
  | .jointlyAppointed both => .jointlyAppointed { both with first := officeAt both.first t, second := officeAt both.second t }
  | .differentSiblingGuardians a b siblings common => .differentSiblingGuardians (officeAt a t) (officeAt b t) siblings common
  | .guardianAndCustodian s => .guardianAndCustodian { s with office := officeAt s.office t }

def entitledToRequestDisagreementDecision (f : DisagreementFacts) : Guard :=
  let c := f.parties.case
  let submit (p : String) := f.application.by c p f.matter eligibleApplicantId "Antrag betrifft die angegebene Sorgeangelegenheit"
  .all [disagreementScope f,
    match f.application.act.event.time with
    | some t => disagreementScope { f with parties := partiesAt f.parties t }
    | none => fact eligibleApplicantId "Beteiligungspositionen im Zeitpunkt der Antragstellung sind bestimmt" .unknown,
    match f.applicant with
    | .guardian => match f.parties with
      | .jointlyAppointed both => .any [submit both.first.holder.id, submit both.second.holder.id]
      | .differentSiblingGuardians a b .. => .any [submit a.holder.id, submit b.holder.id]
      | .guardianAndCustodian s => submit s.office.holder.id
    | .custodian => match f.parties with
      | .guardianAndCustodian s => submit (s.delegated.map (·.carer) |>.getD "")
      | _ => .bottom
    | .ward => .all [
        match f.parties with
        | .differentSiblingGuardians a b .. => .any [submit a.case.ward, submit b.case.ward]
        | _ => submit c.ward,
        ageAtLeast f.completedAgeAtApplication 14 eligibleApplicantId "Mündel hat beim Antrag das vierzehnte Lebensjahr vollendet"]
    | .other => .bottom
    | .unknown => fact eligibleApplicantId "Rolle des Antragstellers ist bestimmt" .unknown
    | .disputed => fact eligibleApplicantId "Rolle des Antragstellers ist widersprüchlich" .disputed]

def courtMustDecideDisagreement (f : DisagreementFacts) : Guard :=
  .all [entitledToRequestDisagreementDecision f,
    fact courtDisagreementId "Rechtlich erhebliche Meinungsverschiedenheit besteht zu genau dieser Sorgeangelegenheit"
      f.verifiedDifferenceOfViews]

structure GuardianLiabilityFacts where
  office : WardOffice
  damageId : String := ""
  conduct : MatterAct := {}
  officeAtConduct : Option WardOffice := none
  dutyBreach : Evidence := .unknown
  damageCausedByBreach : Evidence := .unknown
  ordinarilyResponsibleForBreach : Evidence := .unknown
  household : Option HouseholdFacts := none
  ownHouseholdCareExcluded : Evidence := .unknown
  fallsBelowCustomaryOwnCare : Evidence := .unknown
  grossNegligence : Evidence := .unknown
  deriving Repr

private def provedOfficeAtConduct (current : WardOffice) (historical : Option WardOffice)
    (conduct : MatterAct) (source : String) : Guard :=
  let label := "Der Amtsbeleg ist der konkreten Handlung, der Person und der Fallakte im Verhaltenszeitpunkt zugeordnet"
  match historical, conduct.act.event.time with
  | some earlier, some t =>
    if earlier.case.asOf == t && earlier.holder.id == current.holder.id &&
        earlier.case.ward == current.case.ward && earlier.case.docket == current.case.docket then
      .all [fact source label .yes, activeOffice earlier source]
    else fact source (label ++ " · passender Beleg fehlt") .unknown
  | _, _ => fact source (label ++ " · historischer Beleg bleibt offen") .unknown

private def damageFromBreach (f : GuardianLiabilityFacts) : Guard :=
  .all [.check "Schaden dieses Mündels ist eindeutig bezeichnet" !f.damageId.isEmpty,
    f.conduct.by f.office.case f.office.holder.id f.damageId liabilityId
      "Bezeichnetes Verhalten des Vormunds gehört zum Schadensgeschehen und zum damaligen Amt",
    provedOfficeAtConduct f.office f.officeAtConduct f.conduct liabilityId,
    fact liabilityId "Vormund hat die gegenüber diesem Mündel bestehende Pflicht verletzt" f.dutyBreach,
    fact liabilityId "Der bezeichnete Schaden entstand durch genau diese Pflichtverletzung" f.damageCausedByBreach]

def ownCareStandardApplies (f : GuardianLiabilityFacts) : Guard :=
  .all [provedOfficeAtConduct f.office f.officeAtConduct f.conduct ownCareId,
    match f.officeAtConduct with
    | some historical =>
      .all [volunteerCategory historical.holder,
        match f.household with
        | some h =>
          if historical.case.asOf == h.care.office.case.asOf && historical.holder.id == h.care.office.holder.id &&
              historical.case.ward == h.care.office.case.ward && historical.case.docket == h.care.office.case.docket then
            admittedToOwnHousehold h
          else fact ownCareId "Passender Beleg zur damaligen Aufnahme in den eigenen Haushalt fehlt" .unknown
        | none => absent ownCareId "Pflege und Erziehung im eigenen Haushalt sind im Verhaltenszeitpunkt rechtlich ausgeschlossen"
            f.ownHouseholdCareExcluded]
    | none => fact ownCareId "Ehrenamt und Haushaltslage im Verhaltenszeitpunkt sind zu prüfen" .unknown]

def responsibleForBreach (f : GuardianLiabilityFacts) : Guard :=
  if f.grossNegligence == .yes && f.ordinarilyResponsibleForBreach == .no then
    fact noFaultId "Grobe Fahrlässigkeit und fehlendes allgemeines Verschulden sind widersprüchlich eingegeben" .disputed
  else .any [fact ownCareId "Grobe Fahrlässigkeit im Sinne von § 277 ist beim konkreten Verhalten festgestellt" f.grossNegligence,
    .all [ownCareStandardApplies f, fact ownCareId "Pflichtverletzung unterschritt die Sorgfalt in eigenen Angelegenheiten"
      f.fallsBelowCustomaryOwnCare],
    .all [.deny (ownCareStandardApplies f), fact noFaultId "Vormund hat diese konkrete Pflichtverletzung nach allgemeinem Maßstab zu vertreten"
      f.ordinarilyResponsibleForBreach]]

def guardianLiableToWard (f : GuardianLiabilityFacts) : Guard :=
  .all [damageFromBreach f, responsibleForBreach f]

def guardianExemptBecauseNoFault (f : GuardianLiabilityFacts) : Guard :=
  .all [damageFromBreach f, .deny (responsibleForBreach f)]

def guardiansLiableJointly (first second : GuardianLiabilityFacts) : Guard :=
  .all [sameWardCase first.office.case second.office.case,
    .check "Verantwortlichkeit betrifft zwei verschiedene Vormünder für denselben Schaden"
      (first.office.holder.id != second.office.holder.id && first.damageId == second.damageId),
    guardianLiableToWard first, guardianLiableToWard second]

structure AssociationAttribution where
  office : WardOffice
  employeeOrMember : String := ""
  conduct : MatterAct := {}
  officeAtConduct : Option WardOffice := none
  damage : String := ""
  employeeOrMemberOfThisAssociation : Evidence := .unknown
  faultAndDutyBreachCausedThisDamage : Evidence := .unknown
  attributionConfirmedUnder1826 : Evidence := .unknown
  deriving Repr

def associationAttributedLiability (f : AssociationAttribution) : Guard :=
  .all [provedOfficeAtConduct f.office f.officeAtConduct f.conduct correspondingLiabilityId,
    (match f.officeAtConduct with
     | some historical => associationInterimCategory historical.holder
     | none => fact correspondingLiabilityId "Vormundschaftsverein war im Verhaltenszeitpunkt amtierender Vormund" .unknown),
    .check "Beschäftigter oder Mitglied und konkreter Schaden sind bezeichnet"
      (!f.employeeOrMember.isEmpty && !f.damage.isEmpty && f.employeeOrMember != f.office.holder.id),
    f.conduct.by f.office.case f.employeeOrMember f.damage correspondingLiabilityId
      "Konkretes Mitglied oder Beschäftigter des Vormundschaftsvereins verursachte den bezeichneten Schaden",
    fact correspondingLiabilityId "Die Person gehörte gerade diesem Vormundschaftsverein im Verhaltenszeitpunkt an"
      f.employeeOrMemberOfThisAssociation,
    fact correspondingLiabilityId "Schuldhafte Pflichtverletzung der Person verursachte diesen Schaden des Mündels"
      f.faultAndDutyBreachCausedThisDamage,
    fact correspondingLiabilityId "Die tatsächliche Anspruchslage trägt die entsprechende Zurechnung nach § 1826 Absatz 3"
      f.attributionConfirmedUnder1826]

def personalCareScope (f : MatterScope) : Guard :=
  .all [guardianCaresForMatter f, fact personalScopeId "Sorgeangelegenheit gehört zur Personensorge"
    (match f.field with | .personal => .yes | .property => .no | .unknown => .unknown | .disputed => .disputed)]

structure PersonalCareFacts where
  scope : MatterScope
  keptInOwnHousehold : Evidence := .unknown
  wardRightsConsidered : Evidence := .unknown
  personalPromotionAndCareSecured : Evidence := .unknown
  deriving Repr

def rightsRespectedInPersonalCare (f : PersonalCareFacts) : Guard :=
  .all [personalCareScope f.scope,
    fact personalScopeId "Beurteilung der konkreten Personensorge berücksichtigt die Rechte des Mündels aus § 1788"
      f.wardRightsConsidered]

def careDutyBeyondHousehold (f : PersonalCareFacts) : Guard :=
  .all [personalCareScope f.scope,
    absent continuingCareId "Mündel wird im eigenen Haushalt des Vormunds gepflegt und erzogen" f.keptInOwnHousehold]

def personalCareWasSecured (f : PersonalCareFacts) : Guard :=
  .all [personalCareScope f.scope,
    fact continuingCareId "Vormund hat Pflege und Erziehung persönlich gefördert und gewährleistet"
      f.personalPromotionAndCareSecured]

inductive ReferredCareRule where
  | trainingAndOccupation | libertySafeguards | absoluteConsentExclusion | specificConsentScope
  | protectionAndCourtReview | surrender | contactDetermination | litigation | temporaryStay | permanentStay
  deriving BEq, Repr

structure CareReference where
  scope : MatterScope
  rule : ReferredCareRule
  applicableRequirements : Evidence := .unknown
  deriving Repr

def correspondingPersonalCareRule (f : CareReference) : Guard :=
  .all [personalCareScope f.scope,
    .check "Bezeichnete Vorschrift fällt in den Verweisungsbereich bis § 1632 Absatz 4 Satz 1"
      (f.rule != .permanentStay),
    fact correspondingPersonalRulesId "Die konkreten Voraussetzungen der bezeichneten Personensorgeregel sind in entsprechender Anwendung rechtlich geprüft"
      f.applicableRequirements]

inductive DurationAgainstOneYear where
  | shorter | exactlyOneYear | longer | unknown | disputed
  deriving Repr

private def longerThanOneYear (d : DurationAgainstOneYear) (source : String) : Guard :=
  fact source "Rechtlich bestimmte Dauer übersteigt ein Jahr"
    (match d with | .longer => .yes | .shorter | .exactlyOneYear => .no | .unknown => .unknown | .disputed => .disputed)

inductive ApprovalSubject where
  | apprenticeship (term : DurationAgainstOneYear)
  | serviceOrEmployment (personalServicesOwed : Evidence) (term : DurationAgainstOneYear)
  | residenceAbroad (habitualResidenceMoves : Evidence)
  | other | unknown | disputed
  deriving Repr

structure ApprovalFacts where
  care : PersonalCareFacts
  requestId : String
  subject : ApprovalSubject
  exactSubjectBelongsToCareMatter : Evidence := .unknown
  contradictsWardsWelfare : Evidence := .unknown
  deriving Repr

private def approvalScope (f : ApprovalFacts) (source : String) : Guard :=
  .all [personalCareScope f.care.scope,
    .check "Rechtsgeschäft oder Aufenthaltswechsel ist mit eigener Kennung bezeichnet" !f.requestId.isEmpty,
    fact source "Geprüft wird das bezeichnete Rechtsgeschäft oder der konkrete Aufenthaltswechsel dieses Mündels"
      f.exactSubjectBelongsToCareMatter]

def apprenticeshipApprovalRequired (f : ApprovalFacts) : Guard :=
  .all [approvalScope f apprenticeshipId,
    match f.subject with
    | .apprenticeship term => longerThanOneYear term apprenticeshipId
    | .unknown => fact apprenticeshipId "Inhalt des Ausbildungsvertrags ist festgestellt" .unknown
    | .disputed => fact apprenticeshipId "Gegenstand des Vertrags ist widersprüchlich" .disputed
    | _ => .bottom]

def workApprovalRequired (f : ApprovalFacts) : Guard :=
  .all [approvalScope f workContractId,
    match f.subject with
    | .serviceOrEmployment personal term => .all [longerThanOneYear term workContractId,
        fact workContractId "Mündel soll im bezeichneten Dienst- oder Arbeitsverhältnis persönlich verpflichtet werden" personal]
    | .unknown => fact workContractId "Inhalt des Dienst- oder Arbeitsvertrags ist festgestellt" .unknown
    | .disputed => fact workContractId "Gegenstand des Vertrags ist widersprüchlich" .disputed
    | _ => .bottom]

def foreignMoveApprovalRequired (f : ApprovalFacts) : Guard :=
  .all [approvalScope f foreignResidenceId,
    match f.subject with
    | .residenceAbroad move =>
      fact foreignResidenceId "Gewöhnlicher Aufenthalt des Mündels soll konkret ins Ausland wechseln" move
    | .unknown => fact foreignResidenceId "Gegenstand des Aufenthaltswechsels ist bestimmt" .unknown
    | .disputed => fact foreignResidenceId "Gegenstand der Aufenthaltsänderung ist widersprüchlich" .disputed
    | _ => .bottom]

def familyCourtApprovalRequired (f : ApprovalFacts) : Guard :=
  .any [apprenticeshipApprovalRequired f, workApprovalRequired f, foreignMoveApprovalRequired f]

def familyCourtMustGrantApproval (f : ApprovalFacts) : Guard :=
  .all [familyCourtApprovalRequired f, rightsRespectedInPersonalCare f.care,
    absent grantApprovalId "Das konkrete Rechtsgeschäft oder der Aufenthaltswechsel widerspricht dem Wohl dieses Mündels"
      f.contradictsWardsWelfare]

inductive ApprovalRegime where
  | courtStatementToGuardian | subsequentContract | unilateralToOther | unilateralToCourtOrAuthority
  | authorizationOfResidenceMove | unknown | disputed
  deriving Repr

structure ApprovalHistory where
  approval : ApprovalFacts
  asOf : Tick
  regime : ApprovalRegime := .unknown
  underlyingAct : MatterAct := {}
  grant : MatterAct := {}
  correspondingProcedureSatisfied : Evidence := .unknown
  adulthood : MatterAct := {}
  adultApproval : MatterAct := {}
  adultApprovesFormerMatterEffectively : Evidence := .unknown
  scopeAtUnderlyingAct : Option MatterScope := none
  scopeAtGrant : Option MatterScope := none
  ownApprovalOfFormerRelocationAvailable : Evidence := .unknown
  deriving Repr

private def approvalReviewCase (f : ApprovalHistory) : WardCase :=
  { f.approval.care.scope.office.case with asOf := f.asOf }

def personalCareApprovalProcedureMatchesSubject (f : ApprovalHistory) : Guard :=
  let source := correspondingApprovalId
  let judged (isAppropriate : Bool) : Guard :=
    .check "Der festgestellte Verfahrensweg gehört zum Vertragsabschluss oder zum tatsächlichen Aufenthaltswechsel nach § 1795 Absatz 2" isAppropriate
  match f.approval.subject, f.regime with
  | .disputed, _ | _, .disputed => fact source "Gegenstand oder Verfahrensart der Genehmigung ist streitig" .disputed
  | .unknown, _ | _, .unknown => fact source "Gegenstand und Verfahrensart der Genehmigung sind bestimmt" .unknown
  | .apprenticeship _, .courtStatementToGuardian | .apprenticeship _, .subsequentContract
  | .serviceOrEmployment _ _, .courtStatementToGuardian | .serviceOrEmployment _ _, .subsequentContract
  | .residenceAbroad _, .authorizationOfResidenceMove => judged true
  | _, _ => judged false

private def personalCareProcedureRequirements (f : ApprovalHistory) : Guard :=
  .all [personalCareApprovalProcedureMatchesSubject f,
    fact correspondingApprovalId
      "Rechtlich maßgebliche Voraussetzungen des dem konkreten Gegenstand zugeordneten Genehmigungsverfahrens sind festgestellt"
      f.correspondingProcedureSatisfied]

def correspondingApprovalProcedure (f : ApprovalHistory) : Guard :=
  .all [familyCourtApprovalRequired f.approval, personalCareProcedureRequirements f]

private def requiredInHistoricalCare (f : ApprovalHistory) (historical : Option MatterScope)
    (event : MatterAct) (source : String) : Guard :=
  let original := f.approval.care.scope
  let label := "Amt und Personensorge sind mit demselben Mündel, Amtsträger, Antrag, Sorgegegenstand und Ereigniszeitpunkt verbunden"
  match historical, event.act.event.time with
  | some past, some t =>
    if past.office.case.asOf == t && past.office.holder.id == original.office.holder.id &&
        past.office.holder.kind == original.office.holder.kind && past.matter == original.matter &&
        (sameWardCase original.office.case past.office.case).established then
      familyCourtApprovalRequired { f.approval with care := { f.approval.care with scope := past } }
    else fact source label .unknown
  | _, _ => fact source label .unknown

private def grantBeforeMajority (f : ApprovalHistory) : Guard :=
  let c := approvalReviewCase f
  .all [named adultApprovalId "Volljährigkeitsbeleg betrifft dieses Kind" c.ward f.adulthood.party,
    named adultApprovalId "Volljährigkeitsbeleg betrifft die bezeichnete Person" c.ward f.adulthood.matter,
    f.adulthood.act.matches c adultApprovalId,
    .any [absent adultApprovalId "Volljährigkeit bis zum Bewertungszeitpunkt ist eingetreten" f.adulthood.act.event.occurred,
      .all [fact adultApprovalId "Eintritt der Volljährigkeit ist für diesen Mündel rechtlich bestimmt"
          f.adulthood.act.verifiedForMatter,
        fact adultApprovalId "Das Datum der eingetretenen oder danach eintretenden Volljährigkeit ist belegt"
          f.adulthood.act.event.occurred,
        chronological f.grant.act.event f.adulthood.act.event adultApprovalId
          "Gerichtliche Genehmigung wurde vor Eintritt der Volljährigkeit wirksam"]]]

def effectiveFamilyCourtApproval (f : ApprovalHistory) : Guard :=
  let c := approvalReviewCase f
  let guardian := f.approval.care.scope.office.holder.id
  .all [personalCareProcedureRequirements f, grantBeforeMajority f,
    f.grant.by c guardian f.approval.requestId correspondingApprovalId
      "Rechtlich wirksame gerichtliche Genehmigung erfasst genau den bezeichneten Gegenstand und Adressaten",
    requiredInHistoricalCare f f.scopeAtGrant f.grant correspondingApprovalId,
    match f.regime with
    | .subsequentContract =>
      .all [f.underlyingAct.by c guardian f.approval.requestId correspondingApprovalId "Zugeordneter Vertrag ging der nachträglichen Genehmigung voraus",
        requiredInHistoricalCare f f.scopeAtUnderlyingAct f.underlyingAct correspondingApprovalId,
        chronological f.underlyingAct.act.event f.grant.act.event correspondingApprovalId "Nachträglichkeit ist zeitlich belegt"]
    | .courtStatementToGuardian =>
      match f.underlyingAct.act.event.time with
      | some _ =>
        .all [f.underlyingAct.by c guardian f.approval.requestId correspondingApprovalId
            "Der Vertrag gehört zur bezeichneten vorherigen Genehmigung",
          chronological f.grant.act.event f.underlyingAct.act.event correspondingApprovalId
            "Als vorherige Genehmigung geprüfte gerichtliche Erklärung lag vor dem zugeordneten Vertrag"]
      | none => .top
    | _ => .top]

def adultApprovalHasPersonalCareProcedure (f : ApprovalHistory) : Guard :=
  .all [personalCareApprovalProcedureMatchesSubject f,
    match f.regime with
    | .subsequentContract => .top
    | .authorizationOfResidenceMove => fact adultApprovalId
        "Die entsprechende Ersetzung ist für diesen tatsächlich früher vollzogenen Aufenthaltswechsel rechtlich vorgesehen"
        f.ownApprovalOfFormerRelocationAvailable
    | .courtStatementToGuardian => fact adultApprovalId
        "Für das konkrete frühere Vertragsgeschäft ist ein nachträglicher Genehmigungsweg geklärt" .unknown
    | .unknown => fact adultApprovalId "Zulässiger Weg der eigenen Genehmigung ist geklärt" .unknown
    | .disputed => fact adultApprovalId "Zulässigkeit des Wegs der eigenen Genehmigung ist streitig" .disputed
    | _ => .bottom]

def ownAdultApprovalSubstitutesForCourt (f : ApprovalHistory) : Guard :=
  let c := approvalReviewCase f
  let guardian := f.approval.care.scope.office.holder.id
  .all [adultApprovalHasPersonalCareProcedure f,
    f.adulthood.by c c.ward c.ward adultApprovalId "Der bezeichnete frühere Mündel ist jetzt volljährig",
    f.underlyingAct.by c guardian f.approval.requestId adultApprovalId
      "Der frühere genehmigungsbedürftige Vorgang ist dem damaligen Vormund zugeordnet",
    requiredInHistoricalCare f f.scopeAtUnderlyingAct f.underlyingAct adultApprovalId,
    chronological f.underlyingAct.act.event f.adulthood.act.event adultApprovalId
      "Genehmigungsbedürftiger Vorgang ging dem Eintritt der Volljährigkeit voraus",
    f.adultApproval.by c c.ward f.approval.requestId adultApprovalId
      "Der volljährig Gewordene hat gerade den früheren genehmigungsbedürftigen Vorgang persönlich genehmigt",
    chronological f.adulthood.act.event f.adultApproval.act.event adultApprovalId "Eigene Genehmigung folgt dem Eintritt der Volljährigkeit",
    fact adultApprovalId "Persönliche Genehmigung dieses früheren Vorgangs ist in der gegebenen Verfahrenslage rechtlich wirksam"
      f.adultApprovesFormerMatterEffectively]

private def branch (subject id : String) (sources : List String) (outcome : String) (guard : Guard)
    (eventAt : Option Tick := none) : Branch String := { id, sources, subject, outcome, guard, eventAt }

def rightsBranches (f : WardRightsFacts) : List (Branch String) :=
  let ward := f.office.case.ward
  [branch ward "ward-right-development" [developmentalRightId]
      "Der Mündel hat das Recht auf Förderung seiner Entwicklung und Erziehung zur eigenverantwortlichen und gemeinschaftsfähigen Persönlichkeit."
      (activeOffice f.office developmentalRightId),
    branch ward "ward-right-protected-care" [safeguardedCareRightId]
      "Der Mündel hat ein Recht auf Pflege und Erziehung unter Ausschluss der gesetzlich bezeichneten Gewalt, Verletzung und Entwürdigung."
      (activeOffice f.office safeguardedCareRightId),
    branch ward "ward-right-personal-contact" [personalContactRightId]
      "Der Mündel hat das Recht auf persönlichen Kontakt mit dem Vormund." (activeOffice f.office personalContactRightId),
    branch ward "ward-right-respect" [respectRightId]
      "Wille, persönliche Bindungen, religiöses Bekenntnis und kultureller Hintergrund des Mündels sind zu achten."
      (activeOffice f.office respectRightId),
    branch ward "ward-right-developmental-participation" [participationRightId]
      "Der Mündel hat ein Recht auf Beteiligung in der ihn betreffenden und seinem Entwicklungsstand entsprechenden Angelegenheit."
      (participationGround f participationRightId)]

def representationBranches (f : RepresentationFacts) : List (Branch String) :=
  let guardian := f.matter.office.holder.id
  [branch guardian "guardian-care-right-and-duty-for-matter" [generalCareId]
      "Der Vormund hat für die konkrete Personen- oder Vermögenssache Sorgebefugnis und Sorgepflicht." (guardianCaresForMatter f.matter),
    branch guardian "exclusive-custodian-excludes-guardian" [limitedByCustodianId]
      "Die ausschließlich dem Pfleger übertragene Sache ist von der Sorge des Vormunds ausgenommen." (soleCustodianExcludesGuardian f.matter),
    branch guardian "joint-care-retains-guardian-power" [limitedByCustodianId]
      "Bei gemeinsamer Übertragung verbleibt die Sorgebefugnis beim Vormund in gemeinschaftlichem Umfang."
      (jointlyRetainedGuardiansCare f.matter),
    branch guardian "guardian-has-representation-authority-in-matter" [representationId]
      "Der Vormund ist im geprüften Umfang zur Vertretung in der Sache berufen. Art der Vertretung und weitere Voraussetzungen bestimmen die einschlägigen Regeln."
      (guardianRepresentationFor f),
    branch guardian "specific-representation-bar-applies" [correspondingExclusionId]
      "Ein rechtlich im konkreten Vertretungsgeschäft geprüfter Ausschluss greift." (excludedViaSection1824 f),
    branch guardian "family-court-can-remove-specific-representation" [removalPowerId]
      "Das Gericht kann für diese bestimmte Angelegenheit unter dem geltenden Maßstab die Vertretung entziehen."
      (courtMayWithdrawRepresentation f),
    branch guardian "substantial-conflict-supports-withdrawal" [removalInterestId]
      "Der gesetzlich bezeichnete erhebliche Interessengegensatz ist für die konkrete Angelegenheit belegt." (substantialRepresentationConflict f),
    branch guardian "court-withdrawal-effectively-applies" [removalPowerId]
      "Die gesondert festgestellte Entziehung ist für diese konkrete Angelegenheit wirksam geworden."
      (effectiveWithdrawal f) f.removalEffective.act.event.time]

def debtBranches (f : WardDebtFacts) : List (Branch String) :=
  [branch f.debt "ward-represented-debt-liability-limited" [wardDebtId]
    "Der in entsprechender Anwendung von § 1629a geprüfte Haftungsumfang für diese Vertreterverbindlichkeit ist begrenzt."
    (correspondingWardDebtLimit f)]

def developmentBranches (f : DevelopmentFacts) : List (Branch String) :=
  let guardian := f.rights.office.holder.id
  [branch guardian "independent-office-directed-to-wards-welfare" [independenceId]
      "Der Vormund ist unabhängig und hat das Amt im Interesse des Mündels zu dessen Wohl zu führen."
      (activeOffice f.rights.office independenceId),
    branch guardian "growing-autonomy-must-be-considered-and-encouraged" [selfResponsibilityId]
      "Der Vormund hat die wachsende Fähigkeit und das Bedürfnis zur Selbständigkeit zu berücksichtigen und zu fördern."
      (activeOffice f.rights.office selfResponsibilityId),
    branch guardian "growing-autonomy-actually-encouraged" [selfResponsibilityId]
      "Berücksichtigung und Förderung der wachsenden Selbständigkeit sind tatsächlich belegt." (autonomySupported f),
    branch guardian "discussion-and-participation-required" [consultAndParticipateId]
      "Diese Angelegenheit ist mit dem Mündel zu besprechen und bei der Entscheidung ist er zu beteiligen."
      (participationGround f.rights consultAndParticipateId),
    branch guardian "discussion-and-participation-carried-out" [consultAndParticipateId]
      "Besprechung und Beteiligung in der Angelegenheit fanden statt." (discussionAndParticipationFulfilled f),
    branch guardian "agreement-must-be-sought" [seekAgreementId]
      "In der Angelegenheit ist Einvernehmen mit dem Mündel anzustreben." (dutyToSeekAgreement f),
    branch guardian "agreement-was-sought" [seekAgreementId]
      "Das Bemühen des Vormunds um Einvernehmen ist belegt." (effortsTowardAgreement f),
    branch guardian "agreement-was-actually-reached" [seekAgreementId]
      "Einvernehmen wurde tatsächlich erzielt." (.all [dutyToSeekAgreement f,
        fact seekAgreementId "Einvernehmen über die konkrete Angelegenheit ist erzielt" f.actualAgreement]),
    branch guardian "parental-relationship-to-be-included-for-welfare" [parentalRelationshipId]
      "Der Vormund soll die Beziehung des Mündels zu seinen Eltern im Interesse des Kindes einbeziehen."
      (activeOffice f.rights.office parentalRelationshipId),
    branch guardian "parental-relationship-was-considered" [parentalRelationshipId]
      "Die zur Amtsführung einschlägige Elternbeziehung wurde im Interesse des Mündels berücksichtigt."
      (.all [activeOffice f.rights.office parentalRelationshipId,
        fact parentalRelationshipId "Beziehung des Mündels zu seinen Eltern ist bei der konkreten Entscheidung berücksichtigt"
          f.parentRelationshipConsideredForWelfare])]

def contactBranches (f : ContactFacts) : List (Branch String) :=
  let guardian := f.office.holder.id
  [branch guardian "guardian-has-personal-contact-right-and-duty" [guardianContactId]
      "Der Vormund ist zum persönlichen Kontakt berechtigt und verpflichtet." (activeOffice f.office guardianContactId),
    branch guardian "contact-personally-recorded" [guardianContactId]
      "Persönlicher Kontakt fand tatsächlich statt." (personalContactRecorded f) f.contactActual.act.event.time,
    branch guardian "monthly-interval-governs" [usualContactId]
      "Der monatliche Besuchsabstand ist im geprüften Fall der Sollmaßstab." (contactIntervalApplies f .monthly),
    branch guardian "shorter-interval-governs" [usualContactId]
      "Im geprüften Fall ist ein kürzerer Besuchsabstand geboten." (contactIntervalApplies f .shorter),
    branch guardian "longer-interval-governs" [usualContactId]
      "Im geprüften Fall ist ein längerer Besuchsabstand geboten." (contactIntervalApplies f .longer),
    branch guardian "visit-in-usual-environment" [usualContactId]
      "Das Aufsuchen soll in der üblichen Umgebung des Mündels stattfinden." (usualPlaceApplies f),
    branch guardian "other-place-warranted" [usualContactId]
      "Ein anderer Besuchsort ist im Einzelfall geboten." (differentPlaceApplies f)]

def informationBranches (f : InformationRequest) : List (Branch String) :=
  [branch f.requester "personal-information-owed" [informationId]
      "Die bezeichnete Person kann im geprüften persönlichen Umfang Auskunft verlangen." (personalInformationOwed f)]

def moveBranches (move : ResidenceOfficeMove) : List (Branch String) :=
  [branch move.oldOffice "relocation-to-be-reported-to-former-office" [moveNoticeId]
      "Der Vormund muss dem Jugendamt des früheren gewöhnlichen Aufenthalts die Verlegung mitteilen." (moveNoticeOwed move),
    branch move.office.holder.id "association-exempt-from-relocation-notice" [moveExceptionId]
      "Die Ausnahme für Vereinsvormund oder Vormundschaftsverein greift bei dieser Verlegung." (associationExemptFromMoveNotice move),
    branch move.oldOffice "relocation-notice-actually-given" [moveNoticeId]
      "Die zugeordnete Mitteilung beim bisherigen Jugendamt ist belegt." (moveNoticePerformed move) move.notice.act.event.time]

def householdBranches (f : HouseholdFacts) : List (Branch String) :=
  let ward := f.care.office.case.ward
  [branch ward "guardian-can-admit-ward-to-own-household" [admissionId]
      "Der Vormund kann den Mündel in diesem Personensorgeumfang zur Pflege und Erziehung in seinen Haushalt aufnehmen."
      (guardianMayAdmitToHousehold f),
    branch ward "household-admission-imposes-reciprocal-assistance" [mutualSupportId]
      "Vormund und Mündel schulden einander in dem belegten eigenen Haushalt Beistand und Rücksicht."
      (admittedToOwnHousehold f) f.takesIntoOwnHouseholdForCare.act.event.time,
    branch ward "household-service-within-statutory-limits" [householdServiceId]
      "Die entsprechende Pflicht nach § 1619 erfasst die im Fall angemessen eingeordnete Angelegenheit des Haushalts oder Geschäfts."
      (householdServiceDuty f)]

def spousesBranches (spouses : JointSpousesFacts) : List (Branch String) :=
  [branch spouses.first.holder.id "appointed-spouses-conduct-guardianship-jointly" [jointSpousesId]
      "Die gemeinschaftlich bestellten Ehegatten führen die Vormundschaft gemeinschaftlich." (spousesConductJointly spouses)]

def cooperationBranches (f : MatterScope) : List (Branch String) :=
  let guardian := f.office.holder.id
  [branch guardian "guardian-and-custodian-owe-information-and-cooperation" [cooperationId]
      "Vormund und Pfleger sind im Interesse des Mündels zu gegenseitiger Information und Zusammenarbeit verpflichtet."
      (guardianCustodianCooperate f),
    branch guardian "supplemental-custodian-must-weigh-guardians-position" [heedGuardianId]
      "Der zusätzlich bestellte Pfleger muss die Auffassung des Vormunds in seine Entscheidungen einbeziehen."
      (additionalCustodianMustIncludeView f),
    branch guardian "foster-custodian-and-guardian-must-agree-for-shared-matter" [jointFosterId]
      "Pflegepersonenpfleger und Vormund entscheiden die gemeinsam übertragene Sorgeangelegenheit im gegenseitigen Einvernehmen."
      (fosterJointAgreementRequired f)]

def jointRepresentationBranches (trans : JointTransaction) : List (Branch String) :=
  [branch trans.team.case.ward "joint-active-representation-required" [jointRepresentationId]
      "Für die ordentliche aktive Vertretung in der bezeichneten gemeinsamen Sache ist gemeinschaftliches Handeln erforderlich."
      (commonActionRequired trans),
    branch trans.team.case.ward "joint-active-representation-performed" [jointRepresentationId]
      "Die erforderliche aktive Vertretung wurde gemeinschaftlich ausgeübt." (commonActionPerformed trans),
    branch trans.team.case.ward "receipt-by-one-of-the-two-suffices" [jointRepresentationId]
      "Für die Erklärung gegenüber dem Mündel genügt der belegte Zugang bei einem der beiden Beteiligten."
      (oneOfJointTeamSufficesForReceipt trans) trans.wardActToBeReceived.act.event.time,
    branch trans.team.case.ward "necessary-emergency-act-by-one-with-notice-duty" [jointRepresentationId]
      "Die notwendige Eilrechtshandlung durfte bei Gefahr im Verzug durch einen Beteiligten vorgenommen werden. Der andere ist unverzüglich zu unterrichten."
      (necessaryEmergencyActByOne trans) trans.dangerEmergencyAction.act.event.time,
    branch trans.team.case.ward "other-informed-promptly-after-emergency-act" [jointRepresentationId]
      "Die unverzügliche Unterrichtung des jeweils anderen Beteiligten ist belegt." (emergencyNoticeOccurredPromptly trans)
      trans.emergencyAnswerToOther.act.event.time]

def disagreementBranches (f : DisagreementFacts) : List (Branch String) :=
  let ward := f.parties.case.ward
  let source := match f.parties with
    | .jointlyAppointed _ => jointDisagreementId
    | .differentSiblingGuardians .. => siblingsDisagreementId
    | .guardianAndCustodian _ => custodianDisagreementId
  [branch ward "disagreement-between-legally-designated-parties" [source]
      "Die Beteiligten gehören zur gesetzlichen Fallgruppe dieser bezeichneten Sorgeangelegenheit." (disagreementScope f),
    branch ward "qualified-party-requested-disagreement-decision" [eligibleApplicantId]
      "Ein gesetzlich berechtigter Antragsteller hat den konkreten Antrag gestellt."
      (entitledToRequestDisagreementDecision f) f.application.act.event.time,
    branch ward "family-court-must-resolve-disagreement" [courtDisagreementId]
      "Das Familiengericht hat auf den zulässigen Antrag über die nachgewiesene Meinungsverschiedenheit zu entscheiden."
      (courtMustDecideDisagreement f)]

def liabilityBranches (f : GuardianLiabilityFacts) (other : Option GuardianLiabilityFacts := none)
    (association : Option AssociationAttribution := none) : List (Branch String) :=
  [branch f.damageId "guardian-liable-for-ward-damage" [liabilityId]
      "Der Vormund haftet dem Mündel für den aus der zu vertretenden Pflichtverletzung entstandenen Schaden." (guardianLiableToWard f),
    branch f.damageId "no-liability-without-fault" [noFaultId]
      "Der Vormund hat die konkret schadenskausale Pflichtverletzung nach dem anwendbaren Maßstab nicht zu vertreten."
      (guardianExemptBecauseNoFault f),
    branch f.damageId "own-care-standard-in-voluntary-household" [ownCareId]
      "Bei der ehrenamtlichen Vormundschaft im eigenen Haushalt gilt entsprechend § 1664 der Maßstab eigener Sorgfalt. Grobe Fahrlässigkeit bleibt nach § 277 relevant."
      (ownCareStandardApplies f)] ++
  (other.toList.map fun second => branch f.damageId "guardians-jointly-liable-for-same-damage" [correspondingLiabilityId]
    "Die beiden Vormünder haften für denselben Schaden entsprechend § 1826 Absatz 2 gesamtschuldnerisch."
    (guardiansLiableJointly f second)) ++
  (association.toList.map fun detail => branch detail.damage "association-liable-by-corresponding-attribution" [correspondingLiabilityId]
    "Die Pflichtverletzung des konkret zugeordneten Mitglieds oder Beschäftigten wird dem Vormundschaftsverein entsprechend § 1826 Absatz 3 zugerechnet."
    (associationAttributedLiability detail))

def personalCareBranches (f : PersonalCareFacts) (reference : Option CareReference := none) : List (Branch String) :=
  let ward := f.scope.office.case.ward
  [branch ward "personal-care-with-child-rights" [personalScopeId]
      "Aufenthaltsbestimmung, Pflege, Erziehung oder Beaufsichtigung fällt im geprüften Umfang in die Personensorge. Rechte des Mündels sind berücksichtigt."
      (rightsRespectedInPersonalCare f),
    branch ward "personal-care-continues-outside-own-household" [continuingCareId]
      "Der Vormund muss Pflege und Erziehung auch außerhalb seines Haushalts persönlich fördern und gewährleisten."
      (careDutyBeyondHousehold f),
    branch ward "personal-promotion-of-care-proven" [continuingCareId]
      "Persönliche Förderung und Gewährleistung von Pflege und Erziehung sind tatsächlich belegt." (personalCareWasSecured f)] ++
  (reference.toList.map fun rule => branch ward "corresponding-care-rule-applies" [correspondingPersonalRulesId]
    "Die konkret bezeichnete Regel aus dem gesetzlichen Verweisungsbereich ist im geprüften Umfang entsprechend anwendbar."
    (correspondingPersonalCareRule rule))

def approvalBranches (f : ApprovalHistory) : List (Branch String) :=
  let subject := f.approval.requestId
  [branch subject "family-court-approval-required-for-this-act" [requiredApprovalId]
      "Der Vormund benötigt für den bezeichneten Vertrag oder Aufenthaltswechsel gerichtliche Genehmigung." (familyCourtApprovalRequired f.approval),
    branch subject "apprenticeship-longer-than-year-requires-approval" [apprenticeshipId]
      "Der Ausbildungsvertrag ist für eine Dauer von mehr als einem Jahr geschlossen." (apprenticeshipApprovalRequired f.approval),
    branch subject "personal-employment-longer-than-year-requires-approval" [workContractId]
      "Der Vertrag verpflichtet den Mündel zu persönlichen Leistungen für länger als ein Jahr." (workApprovalRequired f.approval),
    branch subject "habitual-residence-move-abroad-requires-approval" [foreignResidenceId]
      "Der konkrete Wechsel des gewöhnlichen Aufenthalts ins Ausland erfordert die gerichtliche Genehmigung."
      (foreignMoveApprovalRequired f.approval),
    branch subject "court-must-approve-after-consideration-of-rights" [grantApprovalId]
      "Das Familiengericht hat bei berücksichtigten Mündelrechten und dem feststehenden Kindeswohlbefund die Genehmigung zu erteilen."
      (familyCourtMustGrantApproval f.approval),
    branch subject "corresponding-approval-procedure-satisfied" [correspondingApprovalId]
      "Die rechtlich einschlägigen Voraussetzungen des zugeordneten Genehmigungsverfahrens sind entsprechend festgestellt."
      (correspondingApprovalProcedure f),
    branch subject "court-approval-effectively-given" [correspondingApprovalId]
      "Die rechtlich wirksame gerichtliche Genehmigung dieses Vorgangs ist bestätigt." (effectiveFamilyCourtApproval f) f.grant.act.event.time,
    branch subject "adult-ward-effectively-substitutes-court-approval" [adultApprovalId]
      "Die ausdrücklich festgestellte wirksame Genehmigung des volljährig Gewordenen tritt für den konkreten früheren Vorgang an die Stelle der gerichtlichen."
      (ownAdultApprovalSubstitutesForCourt f) f.adultApproval.act.event.time]

private def ward : WardCase := ⟨"Fam-Pflege-1", "K", 40⟩
private def caseActIn (c : WardCase) (t : Tick) : CaseAct := ⟨c.docket, c.ward, Event.known t, .yes⟩
private def caseAct (t : Tick) : CaseAct := caseActIn ward t

private def act (actor target : String) (t : Tick) : MatterAct := ⟨actor, target, caseAct t⟩

private def noAct (actor target : String) : MatterAct :=
  ⟨actor, target, ⟨ward.docket, ward.ward, { occurred := .no }, .no⟩⟩

private def volunteer : Candidate := { id := "V", kind := .volunteer, naturalPerson := .yes, actingVoluntarily := .yes }
private def employee : Candidate := {
  id := "Vereinsvormund M", kind := .associationEmployee, naturalPerson := .yes, associatedOrganization := "Verein",
  recognizedBySupraLocalYouthAuthority := .yes, isEmployeeOfThisOrganization := .yes, worksExclusivelyOrPartlyAsGuardian := .yes }
private def association : Candidate := {
  id := "Verein", kind := .recognizedAssociation, recognizedBySupraLocalYouthAuthority := .yes }
private def authority : Candidate := { id := "Jugendamt A", kind := .youthOffice, competentYouthOffice := .yes }

private def orderedOffice (c : WardCase) (candidate : Candidate) (kind : OrderKind := .regular)
    (issuedAt : Tick := 5) (effectiveAt : Tick := 6) : WardOffice :=
  let id := "V-1-" ++ candidate.id
  { case := c, holder := candidate, stillInOffice := .yes,
    entry := .judicial {
      case := c, candidate, id, kind, pronounced := caseActIn c issuedAt, legallyIssuedInThisFormAndScope := .yes,
      notificationMode := .announcementToGuardian, notice := caseActIn c effectiveAt, noticeDecision := id,
      noticeConcernsThisDecision := .yes, noticeRecipient := candidate.id } }

private def office := orderedOffice ward volunteer
private def lateOffice := orderedOffice ward volunteer .regular 28 30
private def secondOffice := orderedOffice ward { volunteer with id := "W" }

private def statutoryOffice : WardOffice := {
  case := ward, holder := authority, stillInOffice := .yes, entry := .ordinaryBirth {
    case := ward, birth := caseAct 8, needAtBirth := {
      case := { ward with asOf := 8 },
      bornMinor := .yes, parentalCustodyExists := .no, priorToBirthAtReview := .no },
    parentMarriageAtBirth := .no, domesticHabitualResidenceOfChildAtBirth := .yes, anyOtherPrenatalGuardianExcluded := .yes,
    office := ⟨authority, ward.ward, ward.docket, .ordinaryBirth, some 8⟩ } }

private def rights : WardRightsFacts := ⟨office, "Schulwahl", .yes, .yes⟩
private def ordinaryMatter : MatterScope :=
  { office, matter := "Schulwahl", field := .personal, noFurtherCustodianForMatter := .yes }

private def custodian (kind : CareAppointmentKind) (exercise : ExerciseMode) : CareAppointment := {
  case := ward, id := "Pflege-1", guardian := "V", carer := "F", matter := .individual "Schulwahl", kind, exercise,
  issued := caseAct 12, legallyEffective := caseAct 13, decisionHasThisCareScopeAndThesePersons := .yes }

private def jointFoster : MatterScope := {
  ordinaryMatter with
  delegated := some (custodian .fosterCarer .jointlyWithGuardian), coversMatter := .yes, delegatedOfficeStillActive := .yes }

private def exclusivePfleger : MatterScope := {
  jointFoster with delegated := some (custodian .additionalWithVolunteer .alone) }

private def representation : RepresentationFacts := {
  matter := ordinaryMatter, actId := "Rechtsgeschäft-S", exactActConcernsMatter := .yes,
  section1824ExcludesExactAct := .no, section181ExcludesExactAct := .no,
  conflictWithGuardian := .no, conflictWithRepresentedThirdParty := .no, conflictWithProtectedRelativeOrSpouse := .no,
  justifiedDepartureFromNoRemoval := .no,
  removalIssued := noAct "V" "Schulwahl", removalEffective := noAct "V" "Schulwahl", noOtherEffectiveRemoval := .yes }

private def withdrawal : RepresentationFacts := {
  representation with
  conflictWithRepresentedThirdParty := .yes,
  removalIssued := act "V" "Schulwahl" 25, removalEffective := act "V" "Schulwahl" 26 }

private def debt : WardDebtFacts := {
  representation, debt := "Eingegangene Verbindlichkeit V", legalDebtFromThatExactRepresentativeAct := .yes,
  liability := {
    debtActuallyExistsForChild := .yes, origin := .representation .otherRepresentative .transaction,
    aroseDuringMinority := .yes, representativeActWithinAuthority := .yes,
    independentTradeDebt := .no, transactionOnlyServedPersonalNeeds := .no, majorityBegan := Event.known 51 },
  evaluatedAt := 60 }

private def development : DevelopmentFacts := {
  rights, circumstancesOfAutonomyConsidered := .yes, growingAutonomySupported := .yes,
  discussedWithWard := .yes, wardTookPart := .yes, soughtAgreement := .yes,
  actualAgreement := .no, parentRelationshipConsideredForWelfare := .yes }

private def contacts : ContactFacts :=
  ⟨office, .monthly, .no, act "V" "K" 19, .yes⟩

private def info : InformationRequest :=
  ⟨office, "Vertrauensperson R", .trustedPerson, act "Vertrauensperson R" "K" 24, .yes, .no, .yes⟩

private def relocation : ResidenceOfficeMove := ⟨office, "Jugendamt Alt", "Jugendamt Neu", caseAct 25, .yes,
  act "V" "Jugendamt Alt" 26⟩

private def household : HouseholdFacts := ⟨ordinaryMatter, act "V" "K" 21, .yes, .yes, .yes⟩

private def spouses : JointSpousesFacts := ⟨office, secondOffice, .yes, .yes⟩

private def jointRepresentation : JointTransaction := {
  team := .fosterCare jointFoster, matter := "Schulwahl", representationScopeForTheActConfirmed := .yes,
  regularCommonRepresentation := .no, wardActToBeReceived := act "F" "Schulwahl" 19,
  dangerEmergencyAction := act "V" "Schulwahl" 20, dangerInDelayAtAct := .yes, actNecessaryForWelfare := .yes,
  emergencyAnswerToOther := act "F" "Schulwahl" 22, otherInformedPromptly := .yes }

private def conflict : DisagreementFacts := {
  parties := .guardianAndCustodian jointFoster, matter := "Schulwahl", verifiedDifferenceOfViews := .yes,
  applicant := .ward, application := act "K" "Schulwahl" 30, completedAgeAtApplication := some 14 }

private def siblingOffice := orderedOffice ⟨"Fam-Pflege-2", "G", 40⟩ { volunteer with id := "Z" }

private def liability : GuardianLiabilityFacts := {
  office, damageId := "Schaden 1", conduct := act "V" "Schaden 1" 25,
  officeAtConduct := some (officeAt office 25),
  dutyBreach := .yes, damageCausedByBreach := .yes, ordinarilyResponsibleForBreach := .yes,
  ownHouseholdCareExcluded := .yes, fallsBelowCustomaryOwnCare := .no, grossNegligence := .no }

private def householdLiability : GuardianLiabilityFacts :=
  { liability with household := some { household with care := {
      ordinaryMatter with office := officeAt office 25 } }, ownHouseholdCareExcluded := .no }

private def liableSecond : GuardianLiabilityFacts :=
  { liability with
    office := secondOffice, conduct := act "W" "Schaden 1" 25,
    officeAtConduct := some (officeAt secondOffice 25) }

private def associationLoss : AssociationAttribution := {
  office := orderedOffice ward association .interim, employeeOrMember := "S",
  damage := "Schaden 2", conduct := act "S" "Schaden 2" 25,
  officeAtConduct := some (officeAt (orderedOffice ward association .interim) 25),
  employeeOrMemberOfThisAssociation := .yes, faultAndDutyBreachCausedThisDamage := .yes, attributionConfirmedUnder1826 := .yes }

private def personalCare : PersonalCareFacts := ⟨ordinaryMatter, .no, .yes, .yes⟩

private def protectiveReferral : CareReference := ⟨ordinaryMatter, .temporaryStay, .yes⟩

private def apprenticeship : ApprovalFacts :=
  ⟨personalCare, "Vertrag A", .apprenticeship .longer, .yes, .no⟩

private def personalMatterAt (t : Tick) (continued : Evidence := .yes) : MatterScope :=
  { ordinaryMatter with office := { officeAt office t with stillInOffice := continued } }

private def approvalHistory : ApprovalHistory := {
  approval := apprenticeship, asOf := 60, regime := .subsequentContract, underlyingAct := act "V" "Vertrag A" 33,
  grant := act "V" "Vertrag A" 44, correspondingProcedureSatisfied := .yes,
  adulthood := act "K" "K" 51, adultApproval := noAct "K" "Vertrag A", adultApprovesFormerMatterEffectively := .no,
  scopeAtUnderlyingAct := some (personalMatterAt 33), scopeAtGrant := some (personalMatterAt 44) }

private def adultApproves : ApprovalHistory := {
  approvalHistory with
  grant := noAct "V" "Vertrag A", correspondingProcedureSatisfied := .unknown, scopeAtGrant := none,
  adultApproval := act "K" "Vertrag A" 54, adultApprovesFormerMatterEffectively := .yes }

private def beforeOfficeContract : ApprovalHistory :=
  { adultApproves with
    underlyingAct := act "V" "Vertrag A" 5
    scopeAtUnderlyingAct := some (personalMatterAt 5 .no) }

private def declarationInsteadOfContract : ApprovalHistory :=
  { adultApproves with regime := .unilateralToOther, correspondingProcedureSatisfied := .yes }

private def priorContractApproval : ApprovalHistory :=
  { approvalHistory with
    regime := .courtStatementToGuardian
    grant := act "V" "Vertrag A" 29
    scopeAtGrant := some (personalMatterAt 29) }

private def relocationsApproval : ApprovalHistory :=
  let whereTo := "Gewöhnlicher Aufenthaltswechsel W"
  let matterAt (t : Tick) : MatterScope := { personalMatterAt t with matter := whereTo }
  { adultApproves with
    approval := ⟨{ personalCare with scope := matterAt ward.asOf }, whereTo, .residenceAbroad .yes, .yes, .no⟩
    regime := .authorizationOfResidenceMove
    underlyingAct := act "V" whereTo 35
    scopeAtUnderlyingAct := some (matterAt 35)
    grant := noAct "V" whereTo
    adultApproval := act "K" whereTo 54 }

private def scheduledRelocation : ApprovalHistory :=
  let t := relocationsApproval.approval.requestId
  let scope := relocationsApproval.approval.care.scope
  { relocationsApproval with
    underlyingAct := noAct "V" t
    scopeAtUnderlyingAct := none
    grant := act "V" t 44
    scopeAtGrant := some { scope with office := officeAt office 44 }
    correspondingProcedureSatisfied := .yes
    adultApproval := noAct "K" t
    adultApprovesFormerMatterEffectively := .no }

private def yes (g : Guard) : Prop := g.established true = true
private def no (g : Guard) : Prop := g.established false = true
private def openBy (g : Guard) : Prop := g.established true = false ∧ g.established false = false
private instance (g : Guard) : Decidable (yes g) := inferInstanceAs (Decidable (g.established true = true))
private instance (g : Guard) : Decidable (no g) := inferInstanceAs (Decidable (g.established false = true))
private instance (g : Guard) : Decidable (openBy g) :=
  inferInstanceAs (Decidable (g.established true = false ∧ g.established false = false))

theorem active_office_and_participation_use_the_exact_subject :
    yes (activeOffice office developmentalRightId) ∧
    yes (activeOffice statutoryOffice personalContactRightId) ∧
    no (activeOffice { office with stillInOffice := .no } developmentalRightId) ∧
    yes (participationGround rights participationRightId) ∧
    no (participationGround { rights with participationIndicatedByDevelopment := .no } participationRightId) ∧
    openBy (participationGround { rights with participationIndicatedByDevelopment := .unknown } participationRightId) := by decide

theorem care_assignment_and_representation_have_separate_exclusions :
    yes (guardianCaresForMatter ordinaryMatter) ∧ yes (guardianRepresentationFor representation) ∧
    yes (soleCustodianExcludesGuardian exclusivePfleger) ∧ no (guardianCaresForMatter exclusivePfleger) ∧
    yes (jointlyRetainedGuardiansCare jointFoster) ∧ yes (guardianCaresForMatter jointFoster) ∧
    no (guardianRepresentationFor { representation with section1824ExcludesExactAct := .yes }) ∧
    yes (substantialRepresentationConflict withdrawal) ∧ yes (courtMayWithdrawRepresentation withdrawal) ∧
    yes (effectiveWithdrawal withdrawal) ∧ no (guardianRepresentationFor withdrawal) ∧
    no (effectiveWithdrawal { withdrawal with removalEffective := act "V" "Andere Angelegenheit" 26 }) ∧
    openBy (effectiveWithdrawal { withdrawal with removalEffective := act "V" "Schulwahl" 24 }) ∧
    yes (correspondingWardDebtLimit debt) ∧
    no (correspondingWardDebtLimit { debt with liability := { debt.liability with transactionOnlyServedPersonalNeeds := .yes } }) := by decide

theorem developmental_autonomy_contact_interval_and_contact_place_are_distinct :
    yes (autonomySupported development) ∧ yes (discussionAndParticipationFulfilled development) ∧
    yes (dutyToSeekAgreement development) ∧ yes (effortsTowardAgreement development) ∧
    no (effortsTowardAgreement { development with soughtAgreement := .no }) ∧
    yes (contactIntervalApplies contacts .monthly) ∧ yes (usualPlaceApplies contacts) ∧
    yes (contactIntervalApplies { contacts with usualPlaceDeviationRequired := .yes } .monthly) ∧
    yes (usualPlaceApplies { contacts with recommendedInterval := .shorter }) ∧
    yes (differentPlaceApplies { contacts with usualPlaceDeviationRequired := .yes }) ∧
    no (personalContactRecorded { contacts with contactWasPersonal := .no }) := by decide

theorem information_right_and_notice_exception_use_actual_parties :
    yes (personalInformationOwed info) ∧ no (personalInformationOwed { info with conflictsWithChildWelfare := .yes }) ∧
    openBy (personalInformationOwed { info with reasonableForGuardian := .unknown }) ∧
    no (personalInformationOwed { info with requesterAskedForPersonalCircumstances := act "Andere Person" "K" 24 }) ∧
    yes (moveNoticeOwed relocation) ∧ yes (moveNoticePerformed relocation) ∧
    no (moveNoticeOwed { relocation with office := lateOffice }) ∧
    no (moveNoticePerformed { relocation with notice := act "V" "Jugendamt Neu" 26 }) ∧
    yes (associationExemptFromMoveNotice { relocation with office := orderedOffice ward employee }) ∧
    no (moveNoticeOwed { relocation with office := orderedOffice ward association .interim }) := by decide

theorem own_household_creates_duties_under_its_own_scope :
    yes (guardianMayAdmitToHousehold household) ∧ yes (admittedToOwnHousehold household) ∧
    yes (householdServiceDuty household) ∧
    no (householdServiceDuty { household with serviceWithinAbilitiesAndPosition := .no }) ∧
    no (admittedToOwnHousehold { household with takesIntoOwnHouseholdForCare := noAct "V" "K" }) ∧
    yes (careDutyBeyondHousehold personalCare) ∧ yes (personalCareWasSecured personalCare) := by decide

theorem joint_acts_receipt_and_emergency_notice_are_distinct :
    yes (spousesConductJointly spouses) ∧ no (spousesConductJointly { spouses with sameJointAppointmentEffective := .no }) ∧
    yes (guardianCustodianCooperate jointFoster) ∧ yes (additionalCustodianMustIncludeView exclusivePfleger) ∧
    no (fosterJointAgreementRequired exclusivePfleger) ∧ yes (fosterJointAgreementRequired jointFoster) ∧
    yes (oneOfJointTeamSufficesForReceipt jointRepresentation) ∧ no (commonActionPerformed jointRepresentation) ∧
    yes (necessaryEmergencyActByOne jointRepresentation) ∧ yes (emergencyNoticeOccurredPromptly jointRepresentation) ∧
    yes (necessaryEmergencyActByOne { jointRepresentation with otherInformedPromptly := .no }) ∧
    no (emergencyNoticeOccurredPromptly { jointRepresentation with otherInformedPromptly := .no }) := by decide

theorem disputes_require_this_matter_eligible_application_and_actual_difference :
    yes (courtMustDecideDisagreement conflict) ∧
    no (courtMustDecideDisagreement { conflict with completedAgeAtApplication := some 13 }) ∧
    openBy (courtMustDecideDisagreement { conflict with verifiedDifferenceOfViews := .unknown }) ∧
    yes (courtMustDecideDisagreement { conflict with applicant := .custodian, application := act "F" "Schulwahl" 30 }) ∧
    no (courtMustDecideDisagreement { conflict with applicant := .custodian, application := act "F" "Schulwahl" 10 }) ∧
    yes (courtMustDecideDisagreement { conflict with parties := .jointlyAppointed spouses }) ∧
    yes (courtMustDecideDisagreement { conflict with parties := .differentSiblingGuardians office siblingOffice .yes .yes }) ∧
    no (courtMustDecideDisagreement { conflict with parties := .differentSiblingGuardians office siblingOffice .yes .no }) := by decide

theorem fault_scope_and_joint_damage_are_independently_established :
    yes (guardianLiableToWard liability) ∧
    no (guardianLiableToWard { liability with office := lateOffice, officeAtConduct := some (officeAt lateOffice 25) }) ∧
    yes (guardianLiableToWard { liability with office := { office with stillInOffice := .no } }) ∧
    openBy (guardianLiableToWard { liability with officeAtConduct := none }) ∧
    openBy (guardianLiableToWard { liability with officeAtConduct := some (officeAt office 26) }) ∧
    yes (guardianExemptBecauseNoFault { liability with ordinarilyResponsibleForBreach := .no }) ∧
    no (guardianLiableToWard { liability with damageCausedByBreach := .no }) ∧
    yes (ownCareStandardApplies householdLiability) ∧ no (guardianLiableToWard householdLiability) ∧
    yes (ownCareStandardApplies { householdLiability with office := { office with stillInOffice := .no } }) ∧
    openBy (guardianLiableToWard { householdLiability with household := some household }) ∧
    yes (guardianLiableToWard { householdLiability with grossNegligence := .yes }) ∧
    yes (guardiansLiableJointly liability liableSecond) ∧
    no (guardiansLiableJointly liability { liableSecond with damageId := "Anderer Schaden" }) ∧
    yes (associationAttributedLiability associationLoss) ∧
    yes (associationAttributedLiability { associationLoss with office := { associationLoss.office with stillInOffice := .no } }) ∧
    openBy (associationAttributedLiability { associationLoss with officeAtConduct := none }) := by decide

theorem specified_personal_care_approval_rules_preserve_scope :
    yes (rightsRespectedInPersonalCare personalCare) ∧
    yes (correspondingPersonalCareRule protectiveReferral) ∧
    no (correspondingPersonalCareRule { protectiveReferral with rule := .permanentStay }) ∧
    yes (apprenticeshipApprovalRequired apprenticeship) ∧
    no (familyCourtApprovalRequired { apprenticeship with subject := .apprenticeship .exactlyOneYear }) ∧
    yes (workApprovalRequired { apprenticeship with subject := .serviceOrEmployment .yes .longer }) ∧
    no (workApprovalRequired { apprenticeship with subject := .serviceOrEmployment .no .longer }) ∧
    yes (foreignMoveApprovalRequired { apprenticeship with subject := .residenceAbroad .yes }) ∧
    no (foreignMoveApprovalRequired { apprenticeship with subject := .residenceAbroad .no }) ∧
    yes (familyCourtMustGrantApproval apprenticeship) ∧
    no (familyCourtMustGrantApproval { apprenticeship with contradictsWardsWelfare := .yes }) ∧
    openBy (familyCourtMustGrantApproval { apprenticeship with care := { personalCare with wardRightsConsidered := .unknown } }) := by decide

theorem application_of_rules_effective_court_approval_and_adult_approval_are_different :
    yes (correspondingApprovalProcedure approvalHistory) ∧ yes (effectiveFamilyCourtApproval approvalHistory) ∧
    yes (effectiveFamilyCourtApproval { approvalHistory with asOf := 45 }) ∧
    yes (effectiveFamilyCourtApproval { approvalHistory with approval := {
      apprenticeship with care := { personalCare with wardRightsConsidered := .unknown } } }) ∧
    no (ownAdultApprovalSubstitutesForCourt approvalHistory) ∧
    yes (ownAdultApprovalSubstitutesForCourt adultApproves) ∧
    no (ownAdultApprovalSubstitutesForCourt { adultApproves with adultApproval := act "K" "Vertrag B" 54 }) ∧
    openBy (ownAdultApprovalSubstitutesForCourt { adultApproves with adultApproval := act "K" "Vertrag A" 51 }) ∧
    openBy (ownAdultApprovalSubstitutesForCourt { adultApproves with underlyingAct := act "V" "Vertrag A" 53 }) := by decide

theorem personal_care_approval_binds_underlying_contract_and_grant_to_historical_care :
    yes (effectiveFamilyCourtApproval priorContractApproval) ∧
    openBy (effectiveFamilyCourtApproval { approvalHistory with scopeAtGrant := none }) ∧
    openBy (effectiveFamilyCourtApproval { approvalHistory with scopeAtUnderlyingAct := none }) ∧
    no (ownAdultApprovalSubstitutesForCourt beforeOfficeContract) ∧
    openBy (ownAdultApprovalSubstitutesForCourt { adultApproves with scopeAtUnderlyingAct := some (personalMatterAt 34) }) ∧
    yes (ownAdultApprovalSubstitutesForCourt { adultApproves with approval := {
      apprenticeship with care := { personalCare with scope := personalMatterAt 60 .no } } }) := by decide

theorem personal_care_approval_distinguishes_contract_declaration_and_actual_relocation :
    no (correspondingApprovalProcedure declarationInsteadOfContract) ∧
    no (ownAdultApprovalSubstitutesForCourt declarationInsteadOfContract) ∧
    yes (effectiveFamilyCourtApproval scheduledRelocation) ∧
    no (personalCareApprovalProcedureMatchesSubject { relocationsApproval with regime := .subsequentContract }) ∧
    no (ownAdultApprovalSubstitutesForCourt { relocationsApproval with regime := .subsequentContract }) ∧
    openBy (ownAdultApprovalSubstitutesForCourt relocationsApproval) ∧
    no (ownAdultApprovalSubstitutesForCourt { relocationsApproval with ownApprovalOfFormerRelocationAvailable := .no }) ∧
    yes (ownAdultApprovalSubstitutesForCourt { relocationsApproval with ownApprovalOfFormerRelocationAvailable := .yes }) := by decide

private def demo (id description : String) (asOf : Tick) (findings : List (Branch String)) : PackageCase :=
  { id := "VORMUNDAMT-" ++ id, description, findings, asOf := some asOf }

def cases : List PackageCase := [
  demo "RIGHTS-JUDICIAL" "Seit der t6 wirksam gewordenen Bestellung besteht das Amt von V. Die Schulwahl betrifft K und eine Beteiligung entspricht seinem Entwicklungsstand." 40
    (rightsBranches rights),
  demo "RIGHTS-OFFICIAL" "Das Jugendamt A ist mit Geburt von K t8 gesetzlich Vormund geworden. Sein Amt besteht fort." 40
    (rightsBranches { rights with office := statutoryOffice }),
  demo "RIGHTS-PARTICIPATION-OPEN" "Das Amt besteht. Ob die Beteiligung bei dieser konkreten Schulwahl dem Entwicklungsstand von K entspricht, bleibt offen." 40
    (rightsBranches { rights with participationIndicatedByDevelopment := .unknown }),
  demo "CARE-ORDINARY" "V ist Vormund von K. Für die bezeichnete Sorgeangelegenheit besteht keine Pflegschaft und es greift kein belegter Vertretungsausschluss." 40
    (representationBranches representation),
  demo "CARE-SOLE-CUSTODIAN" "Für genau die fragliche Schulwahl ist eine zugeordnete ausschließliche Pflegschaft mit Wirksamkeit t13 eingerichtet." 40
    (representationBranches { representation with matter := exclusivePfleger }),
  demo "CARE-JOINT-CUSTODIAN" "Die Schulwahl ist gemeinsam an den Vormund V und den Pflegepersonenpfleger F übertragen." 40
    (representationBranches { representation with matter := jointFoster }),
  demo "REPRESENTATION-1824" "Für das bezeichnete Geschäft ist der Ausschluss nach § 1824 Absatz 1 als genau zugeordneter Rechtsbefund festgestellt." 40
    (representationBranches { representation with section1824ExcludesExactAct := .yes }),
  demo "REPRESENTATION-181-OPEN" "§ 1824 ist geprüft, die Auswirkung von § 181 für diese Erklärung bleibt offen." 40
    (representationBranches { representation with section181ExcludesExactAct := .unknown }),
  demo "REPRESENTATION-REMOVAL" "Erheblicher Interessengegensatz mit einem von V vertretenen Dritten. Gerichtlicher Entzug t25, wirksam t26, gerade für Schulwahl." 40
    (representationBranches withdrawal),
  demo "REPRESENTATION-REMOVAL-OTHER-MATTER" "Der t26 wirksam gewordene Entziehungsbeschluss betrifft eine andere Angelegenheit." 40
    (representationBranches { withdrawal with removalEffective := act "V" "Andere Angelegenheit" 26 }),
  demo "REPRESENTATION-REMOVAL-SCOPE-OPEN" "Für ein wirksames Entziehungsereignis wird t24 notiert, obwohl der bezeichnete Beschluss erst t25 erlassen ist." 40
    (representationBranches { withdrawal with removalEffective := act "V" "Schulwahl" 24 }),
  demo "DEBT-CAP" "V hat die persönlich zugeordnete Verbindlichkeit bei bestehender Vertretungsmacht für K begründet. K ist seit t51 volljährig." 60
    (debtBranches debt),
  demo "DEBT-PERSONAL-NEEDS" "Die qualifizierte Vertreterverbindlichkeit diente nach den Feststellungen allein der Befriedigung persönlicher Bedürfnisse von K." 60
    (debtBranches { debt with liability := { debt.liability with transactionOnlyServedPersonalNeeds := .yes } }),
  demo "AUTONOMY-CONSULTATION" "V berücksichtigt Entwicklung und Elternbeziehung, bespricht die Schulwahl und strebt Einvernehmen an. K und V sind sich danach weiterhin uneinig." 40
    (developmentBranches development),
  demo "AUTONOMY-OMITTED-CONSULTATION" "Die Entwicklungsprämisse verlangt Besprechung und Beteiligung. V hat die Besprechung und das Bemühen um Einvernehmen ausdrücklich unterlassen." 40
    (developmentBranches { development with discussedWithWard := .no, soughtAgreement := .no }),
  demo "CONTACT-REGULAR" "Der monatliche Abstand und die übliche Umgebung sind im Fall der rechtliche Sollmaßstab. Persönlicher Kontakt fand t19 statt." 40
    (contactBranches contacts),
  demo "CONTACT-PLACE-ONLY" "Für K ist ein anderer Besuchsort geboten. Der monatliche Abstand bleibt der belegte Maßstab." 40
    (contactBranches { contacts with usualPlaceDeviationRequired := .yes }),
  demo "CONTACT-INTERVAL-ONLY" "Für K ist ein kürzerer Abstand zwischen den Besuchen geboten. Am üblichen Besuchsort besteht kein Änderungsbedarf." 40
    (contactBranches { contacts with recommendedInterval := .shorter }),
  demo "CONTACT-ACT-OPEN" "Die persönliche Kontaktpflicht besteht. Ein tatsächlicher persönlicher Kontakt bei der angegebenen Gelegenheit bleibt offen." 40
    (contactBranches { contacts with contactWasPersonal := .unknown }),
  demo "INFORMATION-TRUSTED" "Eine bezeichnete Vertrauensperson verlangt t24 Auskunft über persönliche Verhältnisse von K. Berechtigtes Interesse, Kindeswohlverträglichkeit und Zumutbarkeit stehen fest." 40
    (informationBranches info),
  demo "INFORMATION-WELFARE" "Die Auskunft gegenüber derselben Vertrauensperson würde dem Kindeswohl im erbetenen Umfang widersprechen." 40
    (informationBranches { info with conflictsWithChildWelfare := .yes }),
  demo "INFORMATION-REASONABLENESS-OPEN" "Berechtigtes Interesse und Vereinbarkeit mit Kindeswohl stehen fest. Zumutbarkeit für V bleibt offen." 40
    (informationBranches { info with reasonableForGuardian := .unknown }),
  demo "MOVE-PREVIOUS-OFFICE" "Der gewöhnliche Aufenthalt von K wechselt t25 in einen anderen Jugendamtsbezirk. V benachrichtigt t26 das bisher zuständige Amt." 40
    (moveBranches relocation),
  demo "MOVE-NEW-OFFICE-ONLY" "Der Wille zur Mitteilung ist belegt. V fragt jedoch nur bei dem Jugendamt des neuen Aufenthalts an." 40
    (moveBranches { relocation with notice := act "V" "Jugendamt Neu" 26 }),
  demo "MOVE-BEFORE-OFFICE" "Der Aufenthaltswechsel erfolgte t25. V wurde erst durch einen t30 wirksam gewordenen Beschluss Vormund." 40
    (moveBranches { relocation with office := lateOffice }),
  demo "MOVE-EXEMPT-EMPLOYEE" "Der gewöhnliche Aufenthalt wechselt den Bezirk. Amtsträger ist der gerichtlich bestellte Vereinsvormund." 40
    (moveBranches { relocation with office := orderedOffice ward employee }),
  demo "MOVE-EXEMPT-ASSOCIATION" "Bei derselben Verlegung ist der anerkannte Vormundschaftsverein selbst wirksam zum vorläufigen Vormund bestellt." 40
    (moveBranches { relocation with office := orderedOffice ward association .interim }),
  demo "HOUSEHOLD-ENTERED" "V nimmt K t21 in seinen eigenen Haushalt zur Pflege und Erziehung auf. Die Haushaltssache entspricht seinen Kräften und seiner Lebensstellung." 40
    (householdBranches household),
  demo "HOUSEHOLD-OVERTAXED" "K lebt mit V im eigenen Haushalt des Vormunds. Die bezeichnete Haushaltssache geht nach der Fallfeststellung über seine Kräfte hinaus." 40
    (householdBranches { household with serviceWithinAbilitiesAndPosition := .no }),
  demo "HOUSEHOLD-POSSIBLE-BUT-NONE" "V dürfte K zur Pflege und Erziehung aufnehmen. Die Aufnahme in seinen Haushalt ist ausdrücklich unterblieben." 40
    (householdBranches { household with takesIntoOwnHouseholdForCare := noAct "V" "K" }),
  demo "SPOUSES-JOINT" "V und W sind verheiratet und ihre gemeinschaftliche Bestellung für K ist wirksam." 40
    (spousesBranches spouses),
  demo "SPOUSES-NO-COMMON-ORDER" "V und W sind verheiratet. Ein übergreifender gemeinschaftlicher Bestellungsumfang ist verneint." 40
    (spousesBranches { spouses with sameJointAppointmentEffective := .no }),
  demo "COOPERATION-ADDITIONAL" "V und der zusätzlich nach § 1776 bestellte Pfleger F bearbeiten Schulwahl innerhalb des belegten Pflegschaftsumfangs." 40
    (cooperationBranches exclusivePfleger),
  demo "COOPERATION-JOINT-FOSTER" "F ist Pflegepersonenpfleger nach § 1777. Die Schulwahl ist gemeinsam mit V wahrzunehmen." 40
    (cooperationBranches jointFoster),
  demo "JOINT-RECEIPT-AND-EMERGENCY" "Die Erklärung gegenüber K erreicht t19 nur F. V nimmt t20 eine belegte notwendige Eilrechtshandlung vor und unterrichtet F t22 unverzüglich." 40
    (jointRepresentationBranches jointRepresentation),
  demo "JOINT-ORDINARY-ACTION" "Die Ehegatten V und W handeln in der bezeichneten gemeinsamen Sache gemeinschaftlich." 40
    (jointRepresentationBranches { jointRepresentation with team := .spouses spouses, regularCommonRepresentation := .yes }),
  demo "JOINT-EMERGENCY-OTHER-NOT-TOLD" "Die Eilrechtshandlung von V ist erforderlich. Unverzügliche Unterrichtung von F ist ausdrücklich verneint." 40
    (jointRepresentationBranches { jointRepresentation with otherInformedPromptly := .no }),
  demo "DISAGREEMENT-SPOUSES" "Eine Sorgeangelegenheit ist zwischen den gemeinsam bestellten Ehegatten strittig. V stellt t30 den Antrag." 40
    (disagreementBranches { conflict with parties := .jointlyAppointed spouses, applicant := .guardian, application := act "V" "Schulwahl" 30 }),
  demo "DISAGREEMENT-SIBLINGS" "Vormünder V und Z betreuen die Geschwister K und G. Ihre streitige Schulfrage betrifft beide Geschwister. K stellt mit vierzehn Jahren den Antrag." 40
    (disagreementBranches { conflict with parties := .differentSiblingGuardians office siblingOffice .yes .yes }),
  demo "DISAGREEMENT-SIBLINGS-INDIVIDUAL" "Die Vormünder der Geschwister K und G sind uneinig. Die bezeichnete Frage betrifft ausdrücklich nur K." 40
    (disagreementBranches { conflict with parties := .differentSiblingGuardians office siblingOffice .yes .no }),
  demo "DISAGREEMENT-CUSTODIAN" "V und der bestellte Pflegepersonenpfleger F sind zur gemeinsamen Angelegenheit uneinig. F beantragt die Entscheidung." 40
    (disagreementBranches { conflict with applicant := .custodian, application := act "F" "Schulwahl" 30 }),
  demo "DISAGREEMENT-BEFORE-CUSTODIAN-OFFICE" "F stellt t10 seinen Antrag als Pflegepersonenpfleger. F wurde erst t13 wirksam zum Pfleger bestellt." 40
    (disagreementBranches { conflict with applicant := .custodian, application := act "F" "Schulwahl" 10 }),
  demo "DISAGREEMENT-WARD-14" "Als vierzehnjähriger stellt K selbst den Antrag zu der gemeinsamen Sorgeangelegenheit." 40
    (disagreementBranches conflict),
  demo "DISAGREEMENT-WARD-13" "K stellt den Antrag selbst mit dreizehn Jahren. Es ist kein Antrag eines Vormunds oder Pflegers verzeichnet." 40
    (disagreementBranches { conflict with completedAgeAtApplication := some 13 }),
  demo "LIABILITY-ORDINARY" "V hat im Amt eine dem Mündel geschuldete Pflicht verletzt. Der Schaden beruht auf diesem Verhalten, für das V nach allgemeinem Maßstab einsteht." 40
    (liabilityBranches liability),
  demo "LIABILITY-BEFORE-OFFICE" "V wird erst t30 als Vormund wirksam bestellt. Die ihm zugeschriebene Verletzung einer Amtspflicht liegt t25." 40
    (liabilityBranches { liability with office := lateOffice, officeAtConduct := some (officeAt lateOffice 25) }),
  demo "LIABILITY-AFTER-OFFICE" "Das Amt von V ist bei der Bewertung beendet. Sein Amt beim pflichtwidrigen Verhalten t25 ist ausdrücklich bestätigt." 40
    (liabilityBranches { liability with office := { office with stillInOffice := .no } }),
  demo "LIABILITY-HISTORICAL-OFFICE-OPEN" "Der aktuelle Amtsstand ist bekannt. Die Amtsstellung beim behaupteten schuldhaften Verhalten bleibt offen." 40
    (liabilityBranches { liability with officeAtConduct := none }),
  demo "LIABILITY-NO-FAULT" "Die Pflichtverletzung durch V verursacht einen Schaden. V hat sie nach dem anwendbaren Maßstab ausdrücklich nicht zu vertreten." 40
    (liabilityBranches { liability with ordinarilyResponsibleForBreach := .no }),
  demo "LIABILITY-OWN-CARE" "Ehrenamtlicher V hat K zur Pflege und Erziehung in seinen Haushalt aufgenommen. V hielt die eigene übliche Sorgfalt ein und handelte nicht grob fahrlässig." 40
    (liabilityBranches householdLiability),
  demo "LIABILITY-HOUSEHOLD-LATER-ONLY" "Für den Bewertungszeitpunkt besteht ein Haushaltsbeleg. Ob K bereits bei der behaupteten Pflichtverletzung im Haushalt war, ist ungeklärt." 40
    (liabilityBranches { householdLiability with household := some household }),
  demo "LIABILITY-GROSS-NEGLIGENCE" "Bei der Pflege im eigenen Haushalt des ehrenamtlichen V ist grobe Fahrlässigkeit rechtlich festgestellt." 40
    (liabilityBranches { householdLiability with grossNegligence := .yes }),
  demo "LIABILITY-SAME-DAMAGE" "Die Pflichtverletzungen von V und W waren für denselben bezeichneten Schaden 1 ursächlich. Beide haben ihre Pflichtverletzungen zu vertreten." 40
    (liabilityBranches liability (some liableSecond)),
  demo "LIABILITY-ASSOCIATION" "Ein eingesetzter Beschäftigter des Vormundschaftsvereins hat den Schaden 2 durch eine schuldhafte Pflichtverletzung verursacht. Die entsprechende rechtliche Zurechnung ist bestätigt." 40
    (liabilityBranches liability none (some associationLoss)),
  demo "LIABILITY-ASSOCIATION-AFTER-OFFICE" "Der Verein war t25 amtierender Vormund. Sein Amt ist bei der Bewertung beendet. Der konkrete historische Zurechnungsbefund ist bestätigt." 40
    (liabilityBranches liability none (some { associationLoss with office := { associationLoss.office with stillInOffice := .no } })),
  demo "PERSONAL-CARE-OUTSIDE-HOUSEHOLD" "K lebt außerhalb des Haushalts von V. Rechte, persönliche Förderung und Sicherstellung der Pflege wurden konkret berücksichtigt." 40
    (personalCareBranches personalCare),
  demo "PERSONAL-CARE-REFERENCE-TEMPORARY" "Für eine Verbleibensfrage sind die entsprechenden Voraussetzungen des § 1632 Absatz 4 Satz 1 rechtlich festgestellt." 40
    (personalCareBranches personalCare (some protectiveReferral)),
  demo "PERSONAL-CARE-REFERENCE-PERMANENT" "Geprüft ist allein die Verweisung des § 1795 Absatz 1 Satz 3 auf dauerhaften Verbleib nach § 1632 Absatz 4 Satz 2." 40
    (personalCareBranches personalCare (some { protectiveReferral with rule := .permanentStay })),
  demo "APPROVAL-APPRENTICESHIP" "Der Ausbildungsvertrag dauert rechtlich länger als ein Jahr. Mündelrechte und Kindeswohl sind geprüft." 60
    (approvalBranches approvalHistory),
  demo "APPROVAL-ONE-YEAR" "Der Ausbildungsvertrag ist rechtlich auf genau ein Jahr beschränkt." 60
    (approvalBranches { approvalHistory with approval := { apprenticeship with subject := .apprenticeship .exactlyOneYear } }),
  demo "APPROVAL-EMPLOYMENT-PERSONAL" "Der Dienst- oder Arbeitsvertrag verpflichtet K für mehr als ein Jahr zu persönlichen Leistungen." 60
    (approvalBranches { approvalHistory with approval := { apprenticeship with subject := .serviceOrEmployment .yes .longer } }),
  demo "APPROVAL-EMPLOYMENT-NO-PERSONAL-SERVICE" "Der Vertrag hat zwar eine Dauer von über einem Jahr. Persönliche Leistungen von K sind ausdrücklich nicht geschuldet." 60
    (approvalBranches { approvalHistory with approval := { apprenticeship with subject := .serviceOrEmployment .no .longer } }),
  demo "APPROVAL-FOREIGN-RESIDENCE" "Der gewöhnliche Aufenthalt von K soll nach bestätigter Beurteilung ins Ausland wechseln. Die dazu wirksame gerichtliche Genehmigung t44 wird im eigenen Aufenthaltsverfahren geprüft." 60
    (approvalBranches scheduledRelocation),
  demo "APPROVAL-FOREIGN-VISIT" "Die Reise ins Ausland ändert nach bestätigter Beurteilung den gewöhnlichen Aufenthalt von K nicht." 60
    (approvalBranches { relocationsApproval with
      approval := { relocationsApproval.approval with subject := .residenceAbroad .no } }),
  demo "APPROVAL-WELFARE-BAR" "Der genehmigungsbedürftige Ausbildungsvertrag widerspricht nach Beurteilung unter Berücksichtigung der Rechte von K seinem Wohl. Eine Genehmigung wurde nicht erteilt." 60
    (approvalBranches { approvalHistory with
      approval := { apprenticeship with contradictsWardsWelfare := .yes },
      grant := noAct "V" "Vertrag A", correspondingProcedureSatisfied := .no }),
  demo "APPROVAL-ORDER-SEPARATE" "Die wirksame gerichtliche Genehmigung t44 ist belegt. Ob bei der Entscheidung alle Rechte von K materiell berücksichtigt wurden, bleibt eigenständig offen." 60
    (approvalBranches { approvalHistory with approval := { apprenticeship with care := { personalCare with wardRightsConsidered := .unknown } } }),
  demo "APPROVAL-ADULT-OWN" "V schließt den Vertrag t33. K wird t51 volljährig und genehmigt die bezeichnete Sache persönlich t54." 60
    (approvalBranches adultApproves),
  demo "APPROVAL-ADULT-ABSENT" "K wird t51 volljährig. Es liegt weder eine wirksame gerichtliche Genehmigung noch eine eigene Genehmigung von K vor." 60
    (approvalBranches { approvalHistory with grant := noAct "V" "Vertrag A", correspondingProcedureSatisfied := .unknown }),
  demo "APPROVAL-ADULT-SAME-MARKER" "K wird t51 volljährig. Die behauptete Genehmigung trägt dieselbe Zeitmarke. Die Reihenfolge ist offen." 60
    (approvalBranches { adultApproves with adultApproval := act "K" "Vertrag A" 51 }),
  demo "APPROVAL-ADULT-ACT-BEFORE-OFFICE" "V gibt t5 eine Erklärung zum Ausbildungsvertrag ab. Sein Amt beginnt t6. Die persönliche Erklärung von K bei t54 wird auf ihre Ersatzwirkung für die gerichtliche Genehmigung geprüft." 60
    (approvalBranches beforeOfficeContract),
  demo "APPROVAL-HISTORICAL-CONTRACT-SCOPE-OPEN" "Der Ausbildungsvertrag t33 und die nachträgliche Genehmigung t44 sind aktenkundig. Der Beleg zur Zuständigkeit von V für die Angelegenheit beim Vertragsschluss fehlt." 60
    (approvalBranches { approvalHistory with scopeAtUnderlyingAct := none }),
  demo "APPROVAL-WRONG-UNILATERAL-PROCEDURE" "Die Genehmigungsfrage betrifft einen Ausbildungsvertrag. Die Akte ordnet ihr die Verfahrensart einer einseitigen Erklärung gegenüber einer anderen Person zu." 60
    (approvalBranches declarationInsteadOfContract),
  demo "APPROVAL-RELOCATION-OWN-PROCEDURE-OPEN" "V veranlasst t35 den Wechsel des gewöhnlichen Aufenthalts von K ins Ausland. K gibt t54 persönlich eine Erklärung ab. Die rechtliche Möglichkeit der nachträglichen eigenen Genehmigung für den umgesetzten Wechsel bleibt offen." 60
    (approvalBranches relocationsApproval),
  demo "APPROVAL-RELOCATION-CONTRACT-PROCEDURE-INAPPLICABLE" "Die Genehmigungsfrage betrifft den tatsächlichen Wechsel des gewöhnlichen Aufenthalts. Die Akte ordnet ihm das Verfahren der nachträglichen Genehmigung eines Vertrags zu." 60
    (approvalBranches { relocationsApproval with regime := .subsequentContract })
]

def package : Package := {
  id := "guardianship-duties-and-care"
  title := "Rechte des Mündels, Amtsführung, Haftung und Personensorge nach §§ 1788–1795 BGB"
  cases
}

end GermanLegalLean.BGB.GuardianshipDutiesAndCare
