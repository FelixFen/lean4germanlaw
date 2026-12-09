import GermanLegalLean.Statutes.BGB.CustodyDuringSeparation
import GermanLegalLean.Statutes.BGB.PersonalCustodyScope
import GermanLegalLean.Statutes.BGB.CareAdministrationSafeguards

namespace GermanLegalLean.BGB.CustodyContactAndCare

open KinshipAndParentage (Event ParentageOrigin)
open CustodyDuringSeparation (Scope ScopeEvent)

private def childContactRightId := "bgb.1684.1.1.child-contact-right"
private def parentContactRightDutyId := "bgb.1684.1.1.parent-contact-right-and-duty"
private def parentsNonInterferenceId := "bgb.1684.2.1.parents-noninterference"
private def careNonInterferenceId := "bgb.1684.2.2.caregiver-noninterference"
private def courtRegulatesContactId := "bgb.1684.3.1.court-regulates-contact"
private def courtReinforcesDutyId := "bgb.1684.3.2.court-reinforces-duties"
private def contactCustodianId := "bgb.1684.3.3.contact-curatorship"
private def contactCustodianHandoverId := "bgb.1684.3.4.curator-may-demand-handover"
private def contactCustodianResidenceId := "bgb.1684.3.4.curator-during-contact"
private def contactCustodianTermId := "bgb.1684.3.5.curatorship-term"
private def contactCustodianCompensationId := "bgb.1684.3.6.famfg-and-vbvg-compensation"
private def contactRestrictionId := "bgb.1684.4.1.contact-restriction-for-welfare"
private def longContactRestrictionId := "bgb.1684.4.2.long-contact-restriction-needs-danger"
private def accompaniedContactId := "bgb.1684.4.3.willing-third-person"
private def organizationMaySelectId := "bgb.1684.4.4.organization-selects-person"
private def otherRelativeContactId := "bgb.1685.1.1.grandparents-and-siblings"
private def closePersonContactId := "bgb.1685.2.1.close-person-contact"
private def householdPresumptionId := "bgb.1685.2.2.household-presumption"
private def otherContactRulesId := "bgb.1685.3.1.corresponding-contact-rules"
private def otherContactDangerGateId := "bgb.1685.3.2.curatorship-needs-risk-1666"
private def parentInfoId := "bgb.1686.1.information-between-parents"
private def biologicalFatherScopeId := "bgb.1686a.1.1.biological-father-while-other-father"
private def biologicalFatherContactId := "bgb.1686a.1.1.1.biological-father-contact"
private def biologicalFatherInfoId := "bgb.1686a.1.1.2.biological-father-information"
private def biologicalContactRulesId := "bgb.1686a.2.1.corresponding-contact-rules"
private def biologicalContactDangerGateId := "bgb.1686a.2.2.curatorship-needs-risk-1666"
private def significantAgreementId := "bgb.1687.1.1.significant-decisions-consent"
private def dailyResidentPowerId := "bgb.1687.1.2.habitual-resident-daily-decisions"
private def dailyMatterInferenceId := "bgb.1687.1.3.usual-daily-matter"
private def actualVisitingCareId := "bgb.1687.1.4.visiting-care-decisions"
private def separatedParentEmergencyId := "bgb.1687.1.5.emergency-and-noninterference"
private def courtLimitsCarePowerId := "bgb.1687.2.1.court-limits-daily-or-actual-care"
private def noncustodialParentCareId := "bgb.1687a.1.authorized-noncustodial-visit"
private def spouseDailyId := "bgb.1687b.1.1.spouse-co-decides"
private def spouseConflictId := "bgb.1687b.1.2.corresponding-section1824-exclusion"
private def spouseEmergencyId := "bgb.1687b.2.1.spouse-emergency"
private def spouseInformsParentId := "bgb.1687b.2.1.spouse-prompt-notice"
private def spouseJudicialLimitsId := "bgb.1687b.3.1.court-limits-spouse-co-decision"
private def spouseSeparatedId := "bgb.1687b.4.1.spouse-long-separation-exception"
private def fosterDailyId := "bgb.1688.1.1.foster-daily-decision-and-representation"
private def fosterWagesId := "bgb.1688.1.2.childs-earnings"
private def fosterBenefitsId := "bgb.1688.1.2.entitlements-assert-and-manage"
private def fosterEmergencyId := "bgb.1688.1.3.corresponding-emergency"
private def comparableCarePersonId := "bgb.1688.2.1.statutorily-equivalent-care-person"
private def holderDifferentDirectionId := "bgb.1688.3.1.custodians-contrary-direction"
private def fosterCourtLimitsId := "bgb.1688.3.2.court-limits-foster-powers"
private def courtStayCarePersonId := "bgb.1688.4.1.court-stay-and-exclusive-judicial-limit"
private def obstructionCourtDutyId := "bgb.1693.1.necessary-measures-when-parents-prevented"

private def fact (source label : String) (evidence : Evidence) : Guard := .fact label evidence [source]
private def absent (source label : String) (evidence : Evidence) : Guard := .deny (fact source label evidence)
private def noEvent : Event := { occurred := .no }

inductive ContactRole where
  | legalParent | grandparent | sibling | closeReferencePerson | biologicalNonlegalFather | other | unknown | disputed
  deriving BEq, DecidableEq, Repr

structure ContactFacts where
  role : ContactRole := .unknown
  identifiedRoleAndChild : Evidence := .unknown
  contactServesChildWelfare : Evidence := .unknown
  closeConnectionEstablished : Evidence := .unknown
  actualResponsibilityCurrentOrPast : Evidence := .unknown
  longSharedDomesticHousehold : Evidence := .unknown
  ordinaryResponsibilityInferenceCarries : Evidence := .unknown
  biologicalFatherEstablished : Evidence := .unknown
  currentFatherhoodOfAnotherPerson : ParentageOrigin := .unknown
  existingFatherhoodIsOfDistinctOtherMan : Evidence := .unknown
  seriousInterestDemonstrated : Evidence := .unknown
  deriving Repr

private def contactRoleIs (f : ContactFacts) (role : ContactRole) (source label : String) : Guard :=
  fact source label (match f.role with
    | .unknown => .unknown | .disputed => .disputed | _ => if f.role == role then .yes else .no)

private def identifiedContactPerson (f : ContactFacts) (source : String) : Guard :=
  fact source "Personenrolle und Bezug auf genau dasselbe Kind sind rechtlich festgestellt" f.identifiedRoleAndChild

def legalParentContact (f : ContactFacts) : Guard :=
  .all [identifiedContactPerson f childContactRightId,
    contactRoleIs f .legalParent parentContactRightDutyId "Kontakt betrifft einen rechtlichen Elternteil des Kindes"]

def closeRelativeContact (f : ContactFacts) : Guard :=
  .all [identifiedContactPerson f otherRelativeContactId,
    .any [contactRoleIs f .grandparent otherRelativeContactId "Anspruchsteller ist Großelternteil",
      contactRoleIs f .sibling otherRelativeContactId "Anspruchsteller ist Geschwister"],
    fact otherRelativeContactId "Gerade dieser Umgang dient dem Kindeswohl" f.contactServesChildWelfare]

def actualResponsibilityOrdinaryInference (f : ContactFacts) : Guard :=
  .all [fact householdPresumptionId "Person lebte längere Zeit in häuslicher Gemeinschaft mit dem Kind"
      f.longSharedDomesticHousehold,
    fact householdPresumptionId "Regelannahme tatsächlicher Verantwortung trägt nach Einzelfallprüfung"
      f.ordinaryResponsibilityInferenceCarries,
    match f.actualResponsibilityCurrentOrPast with
    | .no => .bottom
    | .disputed => fact householdPresumptionId "Belege zur tatsächlichen Verantwortung widersprechen sich" .disputed
    | _ => .top]

def closePersonContact (f : ContactFacts) : Guard :=
  .all [identifiedContactPerson f closePersonContactId,
    contactRoleIs f .closeReferencePerson closePersonContactId "Antragsteller ist gesetzlich bezeichnete nahe Bezugsperson",
    fact closePersonContactId "Enge Beziehung zum Kind ist festgestellt" f.closeConnectionEstablished,
    .any [fact closePersonContactId "Bezugsperson trägt oder trug tatsächliche Verantwortung" f.actualResponsibilityCurrentOrPast,
      actualResponsibilityOrdinaryInference f],
    fact closePersonContactId "Gerade dieser Umgang dient dem Kindeswohl" f.contactServesChildWelfare]

def biologicalFatherStatutoryContext (f : ContactFacts) : Guard :=
  .all [identifiedContactPerson f biologicalFatherScopeId,
    contactRoleIs f .biologicalNonlegalFather biologicalFatherScopeId "Gesuchsteller ist kein rechtlicher Vater des Kindes",
    fact biologicalFatherScopeId "Leibliche Vaterschaft des Gesuchstellers wurde rechtlich festgestellt" f.biologicalFatherEstablished,
    fact biologicalFatherScopeId "Rechtliche Vaterschaft einer anderen Person besteht im Beurteilungszeitpunkt"
      (match f.currentFatherhoodOfAnotherPerson with
        | .marriage | .formerMarriageDeath | .acknowledgment | .judicial => .yes
        | .none => .no | .unknown => .unknown | .disputed => .disputed),
    fact biologicalFatherScopeId "Rechtlicher Vater ist ein vom Gesuchsteller verschiedener Mann"
      f.existingFatherhoodIsOfDistinctOtherMan,
    fact biologicalFatherScopeId "Ernsthaftes Interesse des leiblichen Vaters an diesem Kind wurde gezeigt"
      f.seriousInterestDemonstrated]

def biologicalFatherContact (f : ContactFacts) : Guard :=
  .all [biologicalFatherStatutoryContext f,
    fact biologicalFatherContactId "Gerade dieser Umgang dient dem Kindeswohl" f.contactServesChildWelfare]

def correspondingContactUnder1685 (f : ContactFacts) : Guard := .any [closeRelativeContact f, closePersonContact f]

def contactRightBasis (f : ContactFacts) : Guard :=
  .any [legalParentContact f, correspondingContactUnder1685 f, biologicalFatherContact f]

structure InformationFacts where
  requestorAndRecipientAreDistinctLegalParents : Evidence := .unknown
  recipientIsLegalParentOfChild : Evidence := .unknown
  aboutPersonalCircumstancesOfChild : Evidence := .unknown
  legitimateInterest : Evidence := .unknown
  disclosureContraryToChildWelfare : Evidence := .unknown
  deriving Repr

def legitimateInformationContext (f : InformationFacts) (source : String) : Guard :=
  .all [fact source "Begehrte Auskunft betrifft persönliche Verhältnisse dieses Kindes" f.aboutPersonalCircumstancesOfChild,
    fact source "Berechtigtes Interesse für genau diese Auskunft ist festgestellt" f.legitimateInterest,
    absent source "Die konkrete Auskunft widerspricht dem Kindeswohl" f.disclosureContraryToChildWelfare]

def parentInformationClaim (f : InformationFacts) : Guard :=
  .all [fact parentInfoId "Anspruchsteller und Gegner sind verschiedene rechtliche Eltern desselben Kindes"
      f.requestorAndRecipientAreDistinctLegalParents, legitimateInformationContext f parentInfoId]

def biologicalFatherInformationClaim (c : ContactFacts) (f : InformationFacts) : Guard :=
  .all [biologicalFatherStatutoryContext c,
    fact biologicalFatherInfoId "Gegner ist rechtlicher Elternteil genau dieses Kindes" f.recipientIsLegalParentOfChild,
    legitimateInformationContext f biologicalFatherInfoId]

inductive NoninterferenceActor where
  | legalParent | personWithActualCare | other | unknown | disputed
  deriving BEq, DecidableEq, Repr

structure CooperationFacts where
  actor : NoninterferenceActor := .unknown
  roleActuallyConfirmedForThisChild : Evidence := .unknown
  subjectOfApplicableDuty : Evidence := .unknown
  impairsRelationship : Evidence := .unknown
  complicatesChildsUpbringing : Evidence := .unknown
  courtRegulationNeeded : Evidence := .unknown
  courtOrderForCooperationNeeded : Evidence := .unknown
  violationLasting : Evidence := .unknown
  violationRepeated : Evidence := .unknown
  violationSubstantial : Evidence := .unknown
  deriving Repr

def parentOmissionDuty (f : CooperationFacts) : Guard :=
  .all [fact parentsNonInterferenceId "Rechtliche Elternstellung für dieses Kind ist festgestellt"
      f.roleActuallyConfirmedForThisChild,
    fact parentsNonInterferenceId "Adressat ist Elternteil" (match f.actor with
      | .legalParent => .yes | .unknown => .unknown | .disputed => .disputed | _ => .no)]

def caregiverOmissionDuty (f : CooperationFacts) : Guard :=
  .all [fact careNonInterferenceId "Die konkrete andere Person hat das Kind tatsächlich in ihrer Obhut"
      f.roleActuallyConfirmedForThisChild,
    fact careNonInterferenceId "Adressat ist andere Person mit Obhut für das Kind" (match f.actor with
      | .personWithActualCare => .yes | .unknown => .unknown | .disputed => .disputed | _ => .no)]

def breachOfOmissionDuty (f : CooperationFacts) : Guard :=
  .all [.any [parentOmissionDuty f, caregiverOmissionDuty f],
    fact parentsNonInterferenceId "Betroffen ist die gesetzlich geschützte Umgangs- oder Erziehungssituation"
      f.subjectOfApplicableDuty,
    .any [fact parentsNonInterferenceId "Beurteiltes Verhalten beeinträchtigt das geschützte Verhältnis" f.impairsRelationship,
      fact parentsNonInterferenceId "Beurteiltes Verhalten erschwert die Erziehung des Kindes" f.complicatesChildsUpbringing]]

def courtMayRegulateContact (c : ContactFacts) (f : CooperationFacts) : Guard :=
  .all [contactRightBasis c, fact courtRegulatesContactId "Gerichtliche Bestimmung des Umfangs oder der Ausübung wird in dieser Sache geprüft"
      f.courtRegulationNeeded]

def courtMayOrderCooperation (c : ContactFacts) (f : CooperationFacts) : Guard :=
  .all [contactRightBasis c, .any [parentOmissionDuty f, caregiverOmissionDuty f],
    fact courtReinforcesDutyId "Gerichtliche Anordnung zur Erfüllung dieser Pflicht wird benötigt"
      f.courtOrderForCooperationNeeded]

structure ContactCuratorshipFacts where
  protection : CareAdministrationSafeguards.ProtectionFacts := {}
  protectionConcernsSameChild : Evidence := .unknown
  appointmentEffective : ScopeEvent := {}
  legallyVerifiedLastTime : Option Tick := none
  handoverServesAuthorizedContact : Evidence := .unknown
  contactTakesPlace : Evidence := .unknown
  contactStarts : Option Tick := none
  contactEnds : Option Tick := none
  compensationForNamedCurator : Evidence := .unknown
  deriving Repr

def contactCuratorshipDangerGate (c : ContactFacts) (f : ContactCuratorshipFacts) : Guard :=
  let protectedRisk := .all [fact otherContactDangerGateId "Gefährdungsprüfung nach § 1666 Absatz 1 betrifft dasselbe Kind"
      f.protectionConcernsSameChild, CareAdministrationSafeguards.familyCourtMustProtect f.protection]
  .any [legalParentContact c, .all [.any [correspondingContactUnder1685 c, biologicalFatherContact c], protectedRisk]]

def courtMayAppointContactCurator (c : ContactFacts) (f : CooperationFacts) (q : ContactCuratorshipFacts) : Guard :=
  .all [contactCuratorshipDangerGate c q, breachOfOmissionDuty f,
    fact contactCustodianId "Pflichtverletzung ist erheblich" f.violationSubstantial,
    .any [fact contactCustodianId "Pflichtverletzung ist dauerhaft" f.violationLasting,
      fact contactCustodianId "Pflicht wurde wiederholt verletzt" f.violationRepeated]]

def curatorshipTermActive (f : ContactCuratorshipFacts) (t : Tick) : Guard :=
  .all [f.appointmentEffective.byCutoff contactCustodianId "Umgangspfleger wurde wirksam für diesen Umfang bestellt" t,
    match f.appointmentEffective.occurred.time, f.legallyVerifiedLastTime with
    | some a, some b => if a ≤ b then .check s!"Gerichtlich bestimmtes Ende t={b} ist noch nicht überschritten" (t ≤ b)
        else fact contactCustodianTermId "Gerichtlicher Endzeitpunkt liegt vor der Bestellung" .disputed
    | _, _ => fact contactCustodianTermId "Rechtlich befristete Bestellung und ihr Zeitraum sind vollständig bestimmt" .unknown]

def curatorCanDemandHandover (f : ContactCuratorshipFacts) (t : Tick) : Guard :=
  .all [curatorshipTermActive f t,
    fact contactCustodianHandoverId "Herausgabe dient genau dem zugeordneten Umgang" f.handoverServesAuthorizedContact]

def curatorControlsStayDuringContact (f : ContactCuratorshipFacts) (t : Tick) : Guard :=
  .all [curatorshipTermActive f t,
    fact contactCustodianResidenceId "Der konkret bezeichnete Umgang findet statt" f.contactTakesPlace,
    match f.contactStarts, f.contactEnds with
    | some start, some finish => if start ≤ finish then
      .check "Beurteilungszeitpunkt liegt während des konkret bestimmten Umgangs" (start ≤ t && t ≤ finish)
      else fact contactCustodianResidenceId "Angegebener Umgang endet vor seinem Beginn" .disputed
    | _, _ => fact contactCustodianResidenceId "Beginn und Ende des maßgeblichen Umgangs sind bestimmt" .unknown]

def contactCuratorCompensationRegime (f : ContactCuratorshipFacts) (t : Tick) : Guard :=
  .all [f.appointmentEffective.byCutoff contactCustodianCompensationId "Rechtlich wirksame Umgangspflegschaft ist für den Bezugsfall belegt" t,
    fact contactCustodianCompensationId "Aufwendungen oder Vergütung beziehen sich auf gerade diese Umgangspflegschaft"
      f.compensationForNamedCurator]

structure LostContactAppointmentFacts where
  cancelledAppointment : Event := {}
  incurredForReasonPersonalToCurator : Evidence := .unknown
  informedAtLeast24HoursBefore : Evidence := .unknown
  declaredLostIncomeEuroCents : Option Nat := none
  deriving Repr

def missedAppointmentCompensation (f : ContactCuratorshipFacts) (loss : LostContactAppointmentFacts) (t : Tick) : Guard :=
  .all [contactCuratorCompensationRegime f t,
    loss.cancelledAppointment.byCutoff contactCustodianCompensationId "Der konkret bezeichnete Umgangstermin ist ausgefallen" t,
    match loss.cancelledAppointment.time with
    | some appointmentAt => curatorshipTermActive f appointmentAt
    | none => fact contactCustodianCompensationId "Der ausgefallene Termin ist zeitlich bestimmt" .unknown,
    absent contactCustodianCompensationId "Ein in der Person des Umgangspflegers liegender Grund veranlasste den Ausfall"
      loss.incurredForReasonPersonalToCurator,
    absent contactCustodianCompensationId "Der Ausfall wurde spätestens 24 Stunden vor dem Termin mitgeteilt"
      loss.informedAtLeast24HoursBefore,
    match loss.declaredLostIncomeEuroCents with
    | some cents => fact contactCustodianCompensationId s!"Einkommensverlust von {cents} Eurocent wurde der Höhe nach versichert" .yes
    | none => fact contactCustodianCompensationId "Einkommensverlust ist der Höhe nach versichert" .unknown]

def halfOfDeclaredLostIncome (loss : LostContactAppointmentFacts) : Option (Nat × Nat) :=
  loss.declaredLostIncomeEuroCents.map (·, 2)

inductive RestrictionTime where
  | short | longer | permanent | unknown | disputed
  deriving BEq, DecidableEq, Repr

inductive ContactRestrictionKind where
  | restrictRight | excludeRight | restrictEnforcement | excludeEnforcement | supervised | other | unknown | disputed
  deriving BEq, DecidableEq, Repr

inductive ThirdParticipant where
  | individual | youthWelfareBody | association | other | unknown | disputed
  deriving BEq, DecidableEq, Repr

structure ContactRestrictionFacts where
  kind : ContactRestrictionKind := .unknown
  measureNecessaryForWelfare : Evidence := .unknown
  intendedDuration : RestrictionTime := .unknown
  withoutRestrictionWelfareWouldBeEndangered : Evidence := .unknown
  willingThirdAvailable : Evidence := .unknown
  thirdParticipant : ThirdParticipant := .unknown
  organizationSelectedResponsibleIndividual : Evidence := .unknown
  courtOrderEffective : ScopeEvent := {}
  orderStillGovernsAtReference : Evidence := .unknown
  deriving Repr

def appropriateContactRestriction (f : ContactRestrictionFacts) : Guard :=
  fact contactRestrictionId "Betroffen ist Einschränkung oder Ausschluss des Umgangsrechts oder seines Vollzugs"
    (match f.kind with
      | .other => .no | .unknown => .unknown | .disputed => .disputed | _ => .yes)

def longContactInterference (f : ContactRestrictionFacts) : Guard :=
  fact longContactRestrictionId "Entscheidung wirkt längere Zeit oder auf Dauer"
    (match f.intendedDuration with
      | .longer | .permanent => .yes | .short => .no | .unknown => .unknown | .disputed => .disputed)

def dangerWithoutContactRestriction (f : ContactRestrictionFacts) : Guard :=
  fact longContactRestrictionId "Ohne Entscheidung wäre das Kindeswohl gefährdet" f.withoutRestrictionWelfareWouldBeEndangered

def contactRestrictionWelfareAndDuration (c : ContactFacts) (f : ContactRestrictionFacts) : Guard :=
  .all [contactRightBasis c, appropriateContactRestriction f,
    fact contactRestrictionId "Diese Maßnahme ist zum Wohl des Kindes erforderlich" f.measureNecessaryForWelfare,
    .any [.deny (longContactInterference f), dangerWithoutContactRestriction f]]

def courtMayRestrictContact (c : ContactFacts) (f : ContactRestrictionFacts) : Guard :=
  .all [contactRestrictionWelfareAndDuration c f,
    match f.kind with
    | .supervised => fact accompaniedContactId "Mitwirkungsbereiter Dritter ist vorhanden" f.willingThirdAvailable
    | _ => .top]

theorem longerRestrictionRequiresDanger (c : ContactFacts) (f : ContactRestrictionFacts)
    (duration : f.intendedDuration = .longer ∨ f.intendedDuration = .permanent)
    (supported : (courtMayRestrictContact c f).Holds true) :
    f.withoutRestrictionWelfareWouldBeEndangered = .yes := by
  have basis := supported.1.2.2.2
  cases duration with
  | inl longer =>
    simpa [longContactInterference, longer, dangerWithoutContactRestriction, fact, Guard.any,
      Guard.all, Guard.deny, Guard.fact, Guard.Holds] using basis
  | inr permanent =>
    simpa [longContactInterference, permanent, dangerWithoutContactRestriction, fact, Guard.any,
      Guard.all, Guard.deny, Guard.fact, Guard.Holds] using basis

def orderMayRequireAccompaniment (c : ContactFacts) (f : ContactRestrictionFacts) : Guard :=
  .all [courtMayRestrictContact c f,
    fact accompaniedContactId "Gericht betrachtet Umgang nur bei Anwesenheit eines Dritten" (match f.kind with
      | .supervised => .yes | .unknown => .unknown | .disputed => .disputed | _ => .no)]

def organizationalParticipantSelectsIndividual (c : ContactFacts) (f : ContactRestrictionFacts) : Guard :=
  .all [orderMayRequireAccompaniment c f,
    fact organizationMaySelectId "Mitwirkungsbereiter Dritter ist Jugendhilfeträger oder Verein" (match f.thirdParticipant with
      | .youthWelfareBody | .association => .yes | .unknown => .unknown | .disputed => .disputed | _ => .no)]

def contactOrderCurrentlyBinds (f : ContactRestrictionFacts) (t : Tick) : Guard :=
  .all [f.courtOrderEffective.byCutoff contactRestrictionId "Einschlägige gerichtliche Umgangsentscheidung ist wirksam" t,
    fact contactRestrictionId "Anordnung gilt in ihrem konkreten Regelungsumfang fort" f.orderStillGovernsAtReference]

structure MatterFacts where
  substantialImportanceToChild : Evidence := .unknown
  legallyEverydayMatter : Evidence := .unknown
  frequentlyOccurs : Evidence := .unknown
  hardToReverseEffectOnDevelopment : Evidence := .unknown
  usualEverydayInferenceCarries : Evidence := .unknown
  legallyInActualCare : Evidence := .unknown
  deriving Repr

def expectedEverydayMatter (f : MatterFacts) : Guard :=
  .all [fact dailyMatterInferenceId "Angelegenheit kommt häufig vor" f.frequentlyOccurs,
    absent dailyMatterInferenceId "Schwer abzuändernde Auswirkung auf die Entwicklung des Kindes besteht"
      f.hardToReverseEffectOnDevelopment,
    fact dailyMatterInferenceId "Die gesetzliche Regelannahme ist im bezeichneten Fall tragfähig" f.usualEverydayInferenceCarries,
    match f.substantialImportanceToChild with
    | .yes => .bottom
    | .disputed => fact dailyMatterInferenceId "Rechtlich erhebliche Bedeutung ist widersprüchlich beurteilt" .disputed
    | _ => match f.legallyEverydayMatter with
      | .no => .bottom
      | .disputed => fact dailyMatterInferenceId "Einordnung als tägliche Angelegenheit ist widersprüchlich belegt" .disputed
      | _ => .top]

def everydayMatter (f : MatterFacts) : Guard :=
  let direct := fact dailyResidentPowerId "Angelegenheit ist rechtlich als Angelegenheit des täglichen Lebens eingeordnet"
    (if f.legallyEverydayMatter == .yes &&
        (f.substantialImportanceToChild == .yes || f.substantialImportanceToChild == .disputed)
      then .disputed else f.legallyEverydayMatter)
  match f.legallyEverydayMatter with
  | .unknown => .any [direct, expectedEverydayMatter f]
  | _ => direct

def actualCareMatter (f : MatterFacts) : Guard :=
  fact actualVisitingCareId "Konkrete Angelegenheit fällt rechtlich unter die tatsächliche Betreuung"
    (if f.legallyInActualCare == .yes &&
        (f.substantialImportanceToChild == .yes || f.substantialImportanceToChild == .disputed)
      then .disputed else f.legallyInActualCare)

structure AuthorizedStay where
  legallyRelevantStayContinues : Evidence := .unknown
  consentFromAuthorizedPerson : ScopeEvent := {}
  courtDecisionForStay : ScopeEvent := {}
  deriving Repr

def isAuthorizedStay (f : AuthorizedStay) (source : String) (t : Tick) : Guard :=
  .all [fact source "Gesetzlich bezeichneter Aufenthalt besteht zum Bezugszeitpunkt" f.legallyRelevantStayContinues,
    .any [f.consentFromAuthorizedPerson.byCutoff source "Wirksame Einwilligung des für diese Aufenthaltsfrage zuständigen Sorgeinhabers" t,
      f.courtDecisionForStay.byCutoff source "Wirksame gerichtliche Entscheidung über den konkret bezeichneten Aufenthalt" t]]

structure CarePowerLimitation where
  necessaryForChildWelfare : Evidence := .unknown
  courtLimitationEffective : ScopeEvent := {}
  limitationStillInForce : Evidence := .unknown
  deriving Repr

def courtPowerLimitationInForce (f : CarePowerLimitation) (source : String) (t : Tick) : Guard :=
  .all [f.courtLimitationEffective.byCutoff source "Gerichtliche Einschränkung oder Ausschluss wirkt für diese konkrete Befugnis" t,
    fact source "Gerichtliche Einschränkung gilt weiterhin" f.limitationStillInForce]

inductive ParentInArrangement where
  | ordinarilyHostsChild | otherTemporarilyHostsChild | other | unknown | disputed
  deriving BEq, DecidableEq, Repr

structure SeparatedCareFacts where
  twoLegalParentsAndSameChild : Evidence := .unknown
  basis : CustodyDuringSeparation.CustodyBasis := .unknown
  notMerelyTemporarySeparation : Evidence := .unknown
  actor : ParentInArrangement := .unknown
  selectedActorIsTheRelevantLegalParent : Evidence := .unknown
  matter : MatterFacts := {}
  habitualStay : AuthorizedStay := {}
  actualStayWithOtherParent : AuthorizedStay := {}
  mutualAgreement : ScopeEvent := {}
  limitation : CarePowerLimitation := {}
  emergency : ParentalCustody.RepresentationFacts := {}
  cooperation : CooperationFacts := {}
  deriving Repr

def jointSeparationContext (f : SeparatedCareFacts) : Guard :=
  .all [fact significantAgreementId "Beide Personen sind rechtlich Eltern desselben Kindes" f.twoLegalParentsAndSameChild,
    CustodyDuringSeparation.jointCustodyBasis f.basis significantAgreementId,
    fact significantAgreementId "Eltern leben nicht nur vorübergehend getrennt" f.notMerelyTemporarySeparation]

private def parentInArrangementIs (f : SeparatedCareFacts) (role : ParentInArrangement) (source label : String) : Guard :=
  .all [fact source "Handelnde Person ist genau der für diesen Aufenthalt bezeichnete rechtliche Elternteil"
      f.selectedActorIsTheRelevantLegalParent,
    fact source label (match f.actor with
      | .unknown => .unknown | .disputed => .disputed | _ => if f.actor == role then .yes else .no)]

def mutualAgreementRequired (f : SeparatedCareFacts) : Guard :=
  .all [jointSeparationContext f,
    fact significantAgreementId "Regelung ist für dieses Kind von erheblicher Bedeutung" f.matter.substantialImportanceToChild]

def mutualAgreementObtained (f : SeparatedCareFacts) (t : Tick) : Guard :=
  .all [mutualAgreementRequired f,
    f.mutualAgreement.byCutoff significantAgreementId "Gegenseitiges Einvernehmen im bezeichneten Umfang ist belegt" t]

def habitualCareContext (f : SeparatedCareFacts) (t : Tick) : Guard :=
  .all [jointSeparationContext f,
    parentInArrangementIs f .ordinarilyHostsChild dailyResidentPowerId "Dieser Elternteil beherbergt das Kind gewöhnlich",
    isAuthorizedStay f.habitualStay dailyResidentPowerId t]

def visitingCareContext (f : SeparatedCareFacts) (t : Tick) : Guard :=
  .all [jointSeparationContext f,
    parentInArrangementIs f .otherTemporarilyHostsChild actualVisitingCareId "Das Kind hält sich aktuell bei dem anderen Elternteil auf",
    isAuthorizedStay f.actualStayWithOtherParent actualVisitingCareId t]

def separatedParentDecidesDailyMatter (f : SeparatedCareFacts) (t : Tick) : Guard :=
  .all [habitualCareContext f t, everydayMatter f.matter,
    .deny (courtPowerLimitationInForce f.limitation courtLimitsCarePowerId t)]

def visitingParentDecidesActualCare (f : SeparatedCareFacts) (t : Tick) : Guard :=
  .all [visitingCareContext f t, actualCareMatter f.matter,
    .deny (courtPowerLimitationInForce f.limitation courtLimitsCarePowerId t)]

def courtMayLimitSeparatedParentDecision (f : SeparatedCareFacts) (t : Tick) : Guard :=
  .all [.any [.all [habitualCareContext f t, everydayMatter f.matter],
      .all [visitingCareContext f t, actualCareMatter f.matter]],
    fact courtLimitsCarePowerId "Einschränkung oder Ausschluss dieser Befugnis ist zum Wohl des Kindes erforderlich"
      f.limitation.necessaryForChildWelfare]

def separatedParentEmergency (f : SeparatedCareFacts) (t : Tick) : Guard :=
  .all [jointSeparationContext f,
    fact separatedParentEmergencyId "Notvertretungsprüfung betrifft genau den handelnden Elternteil"
      f.selectedActorIsTheRelevantLegalParent,
    ParentalCustody.emergencyRepresentation f.emergency t]

def separatedParentEmergencyNotice (f : SeparatedCareFacts) (t : Tick) : Guard :=
  .all [separatedParentEmergency f t,
    ParentalCustody.emergencyInformationDuty f.emergency t]

structure NoncustodialCareFacts where
  legalParentOfChild : Evidence := .unknown
  isCustodianInSenseOf1687a : Evidence := .unknown
  stay : AuthorizedStay := {}
  matter : MatterFacts := {}
  limitation : CarePowerLimitation := {}
  emergency : ParentalCustody.RepresentationFacts := {}
  cooperation : CooperationFacts := {}
  deriving Repr

def noncustodialParentInCareContext (f : NoncustodialCareFacts) (t : Tick) : Guard :=
  .all [fact noncustodialParentCareId "Gastgebende Person ist rechtlicher Elternteil genau dieses Kindes" f.legalParentOfChild,
    absent noncustodialParentCareId "Dieser Elternteil ist im Rechtssinne des § 1687a Inhaber der elterlichen Sorge"
      f.isCustodianInSenseOf1687a,
    isAuthorizedStay f.stay noncustodialParentCareId t]

def noncustodialParentDecidesActualCare (f : NoncustodialCareFacts) (t : Tick) : Guard :=
  .all [noncustodialParentInCareContext f t, actualCareMatter f.matter,
    .deny (courtPowerLimitationInForce f.limitation courtLimitsCarePowerId t)]

def noncustodialParentEmergency (f : NoncustodialCareFacts) (t : Tick) : Guard :=
  .all [noncustodialParentInCareContext f t, ParentalCustody.emergencyRepresentation f.emergency t]

def courtMayLimitNoncustodialParentDecision (f : NoncustodialCareFacts) (t : Tick) : Guard :=
  .all [noncustodialParentInCareContext f t, actualCareMatter f.matter,
    fact courtLimitsCarePowerId "Einschränkung oder Ausschluss ist zum Wohl des Kindes erforderlich"
      f.limitation.necessaryForChildWelfare]

structure NonparentEmergencyFacts where
  imminentDanger : Evidence := .unknown
  exactlyThisLegalActNecessary : Evidence := .unknown
  actAlreadyTaken : Event := {}
  custodianPromptlyInformed : Evidence := .unknown
  deriving Repr

def emergencyRequirements (f : NonparentEmergencyFacts) (source : String) : Guard :=
  .all [fact source "Gefahr im Verzug ist rechtlich festgestellt" f.imminentDanger,
    fact source "Gerade diese Rechtshandlung ist zum Wohl des Kindes notwendig" f.exactlyThisLegalActNecessary]

structure SpouseCareFacts where
  spouseOfSoleCustodian : Evidence := .unknown
  spouseIsLegalParentOfChild : Evidence := .unknown
  spousesSeparatedNotMerelyTemporary : Evidence := .unknown
  relevantCustodialConsent : ScopeEvent := {}
  matter : MatterFacts := {}
  excludedCorrespondingTo1824 : Evidence := .unknown
  limitation : CarePowerLimitation := {}
  emergency : NonparentEmergencyFacts := {}
  deriving Repr

def spouseInCareContext (f : SpouseCareFacts) : Guard :=
  .all [fact spouseDailyId "Person ist Ehegatte des allein sorgeberechtigten Elternteils für diesen Sorgebereich"
      f.spouseOfSoleCustodian,
    absent spouseDailyId "Betreffender Ehegatte ist selbst rechtlicher Elternteil dieses Kindes" f.spouseIsLegalParentOfChild]

def spouseCoDecisionAvailable (f : SpouseCareFacts) (t : Tick) : Guard :=
  .all [spouseInCareContext f, everydayMatter f.matter,
    f.relevantCustodialConsent.byCutoff spouseDailyId "Einvernehmen mit dem allein sorgeberechtigten Elternteil liegt für diese Sache vor" t,
    absent spouseSeparatedId "Ehegatten leben nicht nur vorübergehend getrennt" f.spousesSeparatedNotMerelyTemporary,
    absent spouseConflictId "Entsprechender Ausschluss nach § 1629 Absatz 2 Satz 1 und § 1824 greift"
      f.excludedCorrespondingTo1824,
    .deny (courtPowerLimitationInForce f.limitation spouseJudicialLimitsId t)]

def courtMayLimitSpouseCoDecision (f : SpouseCareFacts) : Guard :=
  .all [spouseInCareContext f, everydayMatter f.matter,
    fact spouseJudicialLimitsId "Einschränkung oder Ausschluss der Mitentscheidung ist zum Wohl des Kindes erforderlich"
      f.limitation.necessaryForChildWelfare]

def spouseEmergencyAuthority (f : SpouseCareFacts) : Guard :=
  .all [spouseInCareContext f, emergencyRequirements f.emergency spouseEmergencyId]

def spouseOwesEmergencyNotice (f : SpouseCareFacts) (t : Tick) : Guard :=
  .all [spouseEmergencyAuthority f, f.emergency.actAlreadyTaken.byCutoff spouseInformsParentId
      "Ehegatte hat die konkrete rechtlich erfasste Notvertretungshandlung vorgenommen" t]

inductive FosterBasis where
  | longFamilyCare | assistance34 | assistance35 | assistance35aTwoThree | assistance35aTwoFour
  | other | unknown | disputed
  deriving Repr

inductive ProtectedFosterStay where
  | judicialStay1632 (facts : PersonalCustodyScope.StayFacts)
  | judicialStay1682 (facts : CustodyDuringSeparation.StayFacts)
  | absent | unknown | disputed
  deriving Repr

inductive BenefitKind where
  | support | insurance | provision | socialWelfare | other | unknown | disputed
  deriving BEq, DecidableEq, Repr

structure FosterPowersFacts where
  basis : FosterBasis := .unknown
  protectedStay : ProtectedFosterStay := .unknown
  isIdentifiedCarerForThisChild : Evidence := .unknown
  familyCareForLongPeriod : Evidence := .unknown
  legallyQualifyingHelpAndCare : Evidence := .unknown
  childActuallyInCareForThisCarer : Evidence := .unknown
  courtHistoryRefersToSameChildAndCarer : Evidence := .unknown
  matter : MatterFacts := {}
  holderMadeDifferentDirection : ScopeEvent := {}
  limitation : CarePowerLimitation := {}
  managingExactlyWagesOfTheChild : Evidence := .unknown
  benefitKind : BenefitKind := .unknown
  benefitConcernsChild : Evidence := .unknown
  emergency : NonparentEmergencyFacts := {}
  deriving Repr

def equivalentFosterCare (f : FosterPowersFacts) : Guard :=
  let actor := match f.basis with
    | .assistance34 | .assistance35 | .assistance35aTwoThree | .assistance35aTwoFour => .yes
    | .unknown => .unknown | .disputed => .disputed | _ => .no
  .all [fact comparableCarePersonId "Hilfeform gehört zu §§ 34, 35 oder § 35a Absatz 2 Nummer 3 oder 4 SGB VIII" actor,
    fact comparableCarePersonId "Person hat Erziehung und Betreuung im Rahmen dieser Hilfe rechtlich einschlägig übernommen"
      f.legallyQualifyingHelpAndCare]

def familyFosterCare (f : FosterPowersFacts) : Guard :=
  .all [fact fosterDailyId "Betrachtete Situation ist Familienpflege" (match f.basis with
      | .longFamilyCare => .yes | .unknown => .unknown | .disputed => .disputed | _ => .no),
    fact fosterDailyId "Das Kind lebt für längere Zeit in dieser Familienpflege" f.familyCareForLongPeriod]

def protectedCourtStay (f : FosterPowersFacts) (t : Tick) : Guard :=
  .all [fact courtStayCarePersonId "Diese Kindesangelegenheit und die bezeichnete Person fallen unter die gerichtliche Verbleibensanordnung"
      f.courtHistoryRefersToSameChildAndCarer,
    match f.protectedStay with
    | .judicialStay1632 facts => PersonalCustodyScope.actualStayOrder facts t
    | .judicialStay1682 facts => CustodyDuringSeparation.stayWithConnectionEffective facts t
    | .unknown => fact courtStayCarePersonId "Rechtsgrund des geschützten Verbleibs ist festgestellt" .unknown
    | .disputed => fact courtStayCarePersonId "Rechtsgrund des geschützten Verbleibs ist widersprüchlich" .disputed
    | .absent => .bottom]

def basicFosterContext (f : FosterPowersFacts) : Guard :=
  .all [fact fosterDailyId "Geprüfte Person ist rechtlich als Pflegeperson oder gleichgestellte Person für dieses Kind bestimmt"
      f.isIdentifiedCarerForThisChild,
    fact fosterDailyId "Das Kind lebt tatsächlich unter der Betreuung genau dieser Person"
      f.childActuallyInCareForThisCarer]

def ordinaryFosterContext (f : FosterPowersFacts) : Guard := .any [familyFosterCare f, equivalentFosterCare f]

def fosterContextRegardlessOfLimits (f : FosterPowersFacts) (t : Tick) : Guard :=
  .all [basicFosterContext f, .any [ordinaryFosterContext f, protectedCourtStay f t]]

def differentHolderDirection (f : FosterPowersFacts) (t : Tick) : Guard :=
  f.holderMadeDifferentDirection.byCutoff holderDifferentDirectionId
    "Sorgeinhaber hat für diese Befugnis wirksam etwas anderes erklärt" t

def fosterHasPowers (f : FosterPowersFacts) (t : Tick) : Guard :=
  .all [basicFosterContext f,
    .any [.all [ordinaryFosterContext f, .deny (differentHolderDirection f t)],
      protectedCourtStay f t],
    .deny (courtPowerLimitationInForce f.limitation fosterCourtLimitsId t)]

/-- Der rechtswirksame Verbleib eröffnet den Befugniszweig unabhängig von einer Erklärung des Sorgeinhabers. -/
theorem protectedStayCarriesFosterPowers (f : FosterPowersFacts) (t : Tick)
    (care : (basicFosterContext f).Holds true) (order : (protectedCourtStay f t).Holds true)
    (noLimit : (courtPowerLimitationInForce f.limitation fosterCourtLimitsId t).Holds false) :
    (fosterHasPowers f t).Holds true := ⟨care, Or.inr order, noLimit⟩

def fosterDecidesDailyMatter (f : FosterPowersFacts) (t : Tick) : Guard :=
  .all [fosterHasPowers f t, everydayMatter f.matter]

def fosterManagesChildWages (f : FosterPowersFacts) (t : Tick) : Guard :=
  .all [fosterHasPowers f t, fact fosterWagesId "Betroffen ist der konkret festgestellte Arbeitsverdienst des Kindes"
      f.managingExactlyWagesOfTheChild]

def fosterCanClaimAndManageBenefits (f : FosterPowersFacts) (t : Tick) : Guard :=
  .all [fosterHasPowers f t, fact fosterBenefitsId "Bezeichneter Anspruch oder Leistung betrifft dieses Kind" f.benefitConcernsChild,
    fact fosterBenefitsId "Es handelt sich um Unterhalt, Versicherung, Versorgung oder sonstige Sozialleistung" (match f.benefitKind with
      | .other => .no | .unknown => .unknown | .disputed => .disputed | _ => .yes)]

def fosterEmergencyAuthority (f : FosterPowersFacts) (t : Tick) : Guard :=
  .all [fosterHasPowers f t, emergencyRequirements f.emergency fosterEmergencyId]

def fosterOwesEmergencyNotice (f : FosterPowersFacts) (t : Tick) : Guard :=
  .all [fosterEmergencyAuthority f t,
    f.emergency.actAlreadyTaken.byCutoff fosterEmergencyId "Pflegeperson hat die konkret erfasste Notvertretungshandlung vorgenommen" t]

def courtMayLimitFosterPower (f : FosterPowersFacts) (t : Tick) : Guard :=
  .all [fosterContextRegardlessOfLimits f t,
    fact fosterCourtLimitsId "Einschränkung oder Ausschluss ist zum Wohl des Kindes erforderlich"
      f.limitation.necessaryForChildWelfare]

structure ParentObstructionFacts where
  currentCustodyBasis : CustodyDuringSeparation.CustodyBasis := .unknown
  scope : Scope := .entire
  firstParent : CustodyDuringSeparation.SuspensionFacts := {}
  otherParent : CustodyDuringSeparation.SuspensionFacts := {}
  soleParentIdentifiedForMatter : Evidence := .unknown
  anotherParentCanLegallyExerciseNow : Evidence := .unknown
  concreteMeasureNeededInChildInterest : Evidence := .unknown
  actualCourtMeasure : ScopeEvent := {}
  deriving Repr

def parentPreventedInScope (f : CustodyDuringSeparation.SuspensionFacts) (scope : Scope) (t : Tick) : Guard :=
  .all [CustodyDuringSeparation.sameMatter f.scope scope obstructionCourtDutyId,
    .any [CustodyDuringSeparation.actualInability f, CustodyDuringSeparation.exerciseBarWhileSuspended f t]]

def parentalExercisePrevented (f : ParentObstructionFacts) (t : Tick) : Guard :=
  .all [parentPreventedInScope f.firstParent f.scope t,
    .any [.all [CustodyDuringSeparation.jointCustodyBasis f.currentCustodyBasis obstructionCourtDutyId,
        parentPreventedInScope f.otherParent f.scope t],
      .all [fact obstructionCourtDutyId "Die konkret betroffene Alleinsorge und ihr Inhaber sind rechtlich festgestellt"
          (match f.currentCustodyBasis with
            | .motherSole1626aThree | .soleTransfer1671 | .otherSole => f.soleParentIdentifiedForMatter
            | .unknown => .unknown | .disputed => .disputed | _ => .no),
        absent obstructionCourtDutyId "Der andere Elternteil kann die Sorge im geprüften Bereich bereits kraft Gesetzes oder Übertragung ausüben"
          f.anotherParentCanLegallyExerciseNow]]]

def courtMustActForPreventedParents (f : ParentObstructionFacts) (t : Tick) : Guard :=
  .all [parentalExercisePrevented f t,
    fact obstructionCourtDutyId "Gerade diese Maßregel ist im Interesse des Kindes erforderlich"
      f.concreteMeasureNeededInChildInterest]

private def branch (subject id : String) (sources : List String) (outcome : String) (guard : Guard) (atTime : Option Tick := none) :
    Branch String := { id, sources, subject, outcome, guard, eventAt := atTime }

def contactBranches (s : String) (c : ContactFacts) (info : InformationFacts) : List (Branch String) :=
  [branch s "child-right-to-parent-contact" [childContactRightId] "Das Kind hat Umgangsrecht mit dem bezeichneten rechtlichen Elternteil"
      (legalParentContact c),
    branch s "parent-right-to-contact" [parentContactRightDutyId] "Der bezeichnete Elternteil ist zum Umgang berechtigt" (legalParentContact c),
    branch s "parent-duty-to-contact" [parentContactRightDutyId] "Der bezeichnete Elternteil ist zum Umgang verpflichtet" (legalParentContact c),
    branch s "grandparent-or-sibling-contact" [otherRelativeContactId] "Großelternteil oder Geschwister hat im bezeichneten Fall ein Umgangsrecht"
      (closeRelativeContact c),
    branch s "close-person-contact" [closePersonContactId] "Enge Bezugsperson hat ein Umgangsrecht bei tatsächlicher Verantwortung und entsprechender Kindeswohlbeurteilung"
      (closePersonContact c),
    branch s "responsibility-from-household" [householdPresumptionId]
      "Die Regelannahme tatsächlicher Verantwortung aus längerer häuslicher Gemeinschaft ist tragfähig"
      (.all [contactRoleIs c .closeReferencePerson closePersonContactId "Betrachtet wird eine enge Bezugsperson",
        actualResponsibilityOrdinaryInference c]),
    branch s "relative-corresponding-rules" [otherContactRulesId] "Umgangsregeln des § 1684 Absatz 2 bis 4 gelten entsprechend"
      (correspondingContactUnder1685 c),
    branch s "legal-parent-information" [parentInfoId] "Elternteil kann die konkret bezeichnete Auskunft vom anderen Elternteil verlangen"
      (parentInformationClaim info),
    branch s "biological-father-statutory-context" [biologicalFatherScopeId]
      "Leiblicher Vater mit ernsthaftem Interesse fällt bei fortbestehender Vaterschaft des anderen Mannes unter die Sonderregel"
      (biologicalFatherStatutoryContext c),
    branch s "biological-father-contact" [biologicalFatherContactId, biologicalContactRulesId]
      "Bei festgestellter Förderung des Kindeswohls hat der leibliche, nicht rechtliche Vater ein Umgangsrecht"
      (biologicalFatherContact c),
    branch s "biological-father-information" [biologicalFatherInfoId]
      "Leiblicher, nicht rechtlicher Vater hat im bezeichneten Umfang Anspruch auf Auskunft vom konkret benannten Elternteil"
      (biologicalFatherInformationClaim c info)]

def cooperationBranches (s : String) (c : ContactFacts) (f : CooperationFacts) : List (Branch String) :=
  [branch s "parents-must-avoid-interference" [parentsNonInterferenceId]
      "Eltern haben eine Beeinträchtigung des Verhältnisses zum anderen Elternteil und eine Erschwerung der Erziehung zu unterlassen"
      (parentOmissionDuty f),
    branch s "actual-carer-must-avoid-interference" [careNonInterferenceId]
      "Die Unterlassungspflicht gilt entsprechend für die andere Person mit Obhut über das Kind" (caregiverOmissionDuty f),
    branch s "established-breach-of-omission-duty" [parentsNonInterferenceId, careNonInterferenceId]
      "Eine konkrete Verletzung der Unterlassungspflicht ist festgestellt" (breachOfOmissionDuty f),
    branch s "court-may-decide-contact-rules" [courtRegulatesContactId]
      "Das Gericht kann Umfang und Ausübung des Umgangs auch gegenüber einem Dritten regeln" (courtMayRegulateContact c f),
    branch s "court-may-order-compliance" [courtReinforcesDutyId]
      "Das Gericht kann Beteiligte durch Anordnung zur Pflichtbefolgung anhalten" (courtMayOrderCooperation c f)]

def curatorshipBranches (s : String) (c : ContactFacts) (f : CooperationFacts) (q : ContactCuratorshipFacts)
    (loss : LostContactAppointmentFacts) (t : Tick) : List (Branch String) :=
  let sources := [contactCustodianId] ++ (match c.role with
    | .grandparent | .sibling | .closeReferencePerson => [otherContactDangerGateId]
    | .biologicalNonlegalFather => [biologicalContactDangerGateId]
    | _ => [])
  let amount := (halfOfDeclaredLostIncome loss).map (fun (n, d) => s!" · {n}/{d} Eurocent")
  [branch s "court-may-appoint-contact-curator" sources
      "Die rechtlichen Voraussetzungen für eine Umgangspflegschaft sind belegt" (courtMayAppointContactCurator c f q),
    branch s "curatorship-term-constraint" [contactCustodianTermId] "Die gerichtliche Umgangspflegschaft ist zu befristen"
      (q.appointmentEffective.byCutoff contactCustodianTermId "Bestellung zum Umgangspfleger liegt vor" t),
    branch s "court-curatorship-current" [contactCustodianId, contactCustodianTermId]
      "Umgangspflegschaft ist für den bezeichneten Zeitraum wirksam" (curatorshipTermActive q t) q.appointmentEffective.occurred.time,
    branch s "curator-may-demand-handover" [contactCustodianHandoverId] "Umgangspfleger kann die zweckgebundene Herausgabe zur Ausübung des Umgangs verlangen"
      (curatorCanDemandHandover q t),
    branch s "curator-may-decide-stay" [contactCustodianResidenceId] "Umgangspfleger kann während des konkret bestimmten Umgangs den Aufenthalt des Kindes bestimmen"
      (curatorControlsStayDuringContact q t),
    branch s "curator-compensation-regime" [contactCustodianCompensationId]
      "Für Aufwendungsersatz und Vergütung gilt § 277 FamFG entsprechend, gegebenenfalls zusammen mit § 17 VBVG"
      (contactCuratorCompensationRegime q t),
    branch s "missed-appointment-compensation" [contactCustodianCompensationId]
      ("Ausfallentschädigung in Höhe der Hälfte des versicherten Einkommensverlustes" ++ amount.getD "")
      (missedAppointmentCompensation q loss t)]

def restrictionBranches (s : String) (c : ContactFacts) (f : ContactRestrictionFacts) (t : Tick) : List (Branch String) :=
  let orderSources := [contactRestrictionId] ++
    (if f.intendedDuration == .longer || f.intendedDuration == .permanent then [longContactRestrictionId] else []) ++
    (if f.kind == .supervised then [accompaniedContactId] else [])
  [branch s "court-may-restrict-contact" [contactRestrictionId]
      "Kindeswohl- und Daueranforderungen der bezeichneten Beschränkung sind belegt" (courtMayRestrictContact c f),
    branch s "long-contact-restriction-protection" [longContactRestrictionId]
      "Für diese längerfristige oder dauerhafte Einschränkung liegt die erforderliche Kindeswohlgefährdung ohne Maßnahme vor"
      (.all [courtMayRestrictContact c f, longContactInterference f, dangerWithoutContactRestriction f]),
    branch s "court-may-require-accompaniment" [accompaniedContactId]
      "Gericht kann den Umgang von der Anwesenheit des mitwirkungsbereiten Dritten abhängig machen"
      (orderMayRequireAccompaniment c f),
    branch s "organizational-third-selects-person" [organizationMaySelectId]
      "Mitwirkungsbereiter Jugendhilfeträger oder Verein bestimmt die verantwortliche Einzelperson"
      (organizationalParticipantSelectsIndividual c f),
    branch s "organizational-third-selected-person" [organizationMaySelectId]
      "Die individuell mitwirkende Person wurde durch den bezeichneten Träger oder Verein bestimmt"
      (.all [organizationalParticipantSelectsIndividual c f,
        fact organizationMaySelectId "Hierzu bestimmte Einzelperson ist festgestellt" f.organizationSelectedResponsibleIndividual]),
    branch s "effective-contact-restriction" orderSources
      "Die auf den bezeichneten Umfang bezogene gerichtliche Entscheidung ist wirksam"
      (contactOrderCurrentlyBinds f t) f.courtOrderEffective.occurred.time]

def separatedCareBranches (s : String) (f : SeparatedCareFacts) (t : Tick) : List (Branch String) :=
  [branch s "must-agree-significant" [significantAgreementId] "Für die Angelegenheit von erheblicher Bedeutung ist gegenseitiges Einvernehmen erforderlich"
      (mutualAgreementRequired f),
    branch s "significant-agreement-obtained" [significantAgreementId] "Gegenseitiges Einvernehmen liegt für die erhebliche Angelegenheit wirksam vor"
      (mutualAgreementObtained f t),
    branch s "habitual-parent-daily-power" [dailyResidentPowerId]
      "Gewöhnlich beherbergender Elternteil kann die tägliche Angelegenheit allein entscheiden" (separatedParentDecidesDailyMatter f t),
    branch s "daily-matter-rebuttable-inference" [dailyMatterInferenceId]
      "Belegte Häufigkeit und fehlende schwer abänderbare Entwicklungsfolge tragen die Regelannahme"
      (.all [habitualCareContext f t, expectedEverydayMatter f.matter]),
    branch s "visiting-parent-actual-care-power" [actualVisitingCareId]
      "Der andere Elternteil kann beim rechtlich erfassten Aufenthalt in dieser Angelegenheit der tatsächlichen Betreuung allein entscheiden"
      (visitingParentDecidesActualCare f t),
    branch s "separated-parent-emergency-authority" [separatedParentEmergencyId] "Notbefugnis gilt entsprechend für diese Rechtshandlung"
      (separatedParentEmergency f t),
    branch s "separated-parent-emergency-notice" [separatedParentEmergencyId] "Der andere Elternteil ist nach der Notvertretung unverzüglich zu informieren"
      (separatedParentEmergencyNotice f t),
    branch s "separated-parent-noninterference" [separatedParentEmergencyId, parentsNonInterferenceId]
      "Unterlassungspflicht gegenüber der gesetzlich geschützten Beziehung gilt entsprechend"
      (.all [jointSeparationContext f, parentOmissionDuty f.cooperation]),
    branch s "court-may-limit-parental-care-power" [courtLimitsCarePowerId]
      "Gericht kann bei Kindeswohlerforderlichkeit die tägliche oder tatsächlich betreuungsbezogene Entscheidungsbefugnis beschränken"
      (courtMayLimitSeparatedParentDecision f t),
    branch s "court-limited-parental-care-power" [courtLimitsCarePowerId]
      "Die gerichtliche Einschränkung ist im sachlichen Umfang wirksam" (courtPowerLimitationInForce f.limitation courtLimitsCarePowerId t)]

def noncustodialCareBranches (s : String) (f : NoncustodialCareFacts) (t : Tick) : List (Branch String) :=
  [branch s "noncustodial-parent-actual-care-power" [noncustodialParentCareId]
      "Beim rechtmäßig gestatteten Aufenthalt ist der nicht sorgeberechtigte Elternteil zur bezeichneten tatsächlichen Betreuungsentscheidung befugt"
      (noncustodialParentDecidesActualCare f t),
    branch s "noncustodial-parent-emergency-authority" [noncustodialParentCareId, separatedParentEmergencyId]
      "Notbefugnis gilt für diese Rechtshandlung entsprechend" (noncustodialParentEmergency f t),
    branch s "noncustodial-parent-emergency-notice" [noncustodialParentCareId, separatedParentEmergencyId]
      "Entsprechende Unterrichtungspflicht folgt auf die konkrete Notvertretungshandlung"
      (.all [noncustodialParentEmergency f t, ParentalCustody.emergencyInformationDuty f.emergency t]),
    branch s "noncustodial-parent-noninterference" [noncustodialParentCareId, parentsNonInterferenceId]
      "Unterlassungspflicht des Elternteils gilt entsprechend"
      (.all [noncustodialParentInCareContext f t, parentOmissionDuty f.cooperation]),
    branch s "noncustodial-court-limits" [noncustodialParentCareId, courtLimitsCarePowerId]
      "Gericht kann die Befugnisse zur tatsächlichen Betreuung aus Gründen des Kindeswohls einschränken"
      (courtMayLimitNoncustodialParentDecision f t)]

def spouseCareBranches (s : String) (f : SpouseCareFacts) (t : Tick) : List (Branch String) :=
  [branch s "spouse-co-decision" [spouseDailyId] "Ehegatte kann in dieser täglichen Angelegenheit im Einvernehmen mitentscheiden"
      (spouseCoDecisionAvailable f t),
    branch s "spouse-conflict-exclusion" [spouseConflictId] "Der bezeichnete gesetzliche Ausschluss gilt im Mitentscheidungsbereich des Ehegatten entsprechend"
      (.all [spouseInCareContext f, everydayMatter f.matter,
        fact spouseConflictId "Der Ausschluss nach § 1824 ist im konkret bezeichneten Bereich festgestellt" f.excludedCorrespondingTo1824]),
    branch s "spouse-separated-exclusion" [spouseSeparatedId] "Nicht bloß vorübergehende Trennung beendet die Befugnis zur Mitentscheidung"
      (.all [spouseInCareContext f, everydayMatter f.matter,
        fact spouseSeparatedId "Ehegatten leben nicht nur vorübergehend getrennt" f.spousesSeparatedNotMerelyTemporary]),
    branch s "spouse-emergency-authority" [spouseEmergencyId] "Ehegatte ist in dem konkreten rechtlich qualifizierten Notfall zur Handlung befugt"
      (spouseEmergencyAuthority f),
    branch s "spouse-emergency-notice" [spouseInformsParentId] "Ehegatte muss den sorgeberechtigten Elternteil unverzüglich unterrichten"
      (spouseOwesEmergencyNotice f t),
    branch s "spouse-emergency-notice-complied" [spouseInformsParentId] "Sorgeberechtigter Elternteil ist unverzüglich unterrichtet worden"
      (.all [spouseOwesEmergencyNotice f t, fact spouseInformsParentId "Die unverzügliche Unterrichtung ist belegt"
          f.emergency.custodianPromptlyInformed]),
    branch s "court-may-limit-spouse-co-decision" [spouseJudicialLimitsId] "Gericht kann die Mitentscheidung des Ehegatten einschränken oder ausschließen"
      (courtMayLimitSpouseCoDecision f),
    branch s "spouse-court-limits-effective" [spouseJudicialLimitsId] "Gerichtliche Einschränkung greift für den konkret bezeichneten Mitentscheidungsbereich"
      (courtPowerLimitationInForce f.limitation spouseJudicialLimitsId t)]

def fosterCareBranches (s : String) (f : FosterPowersFacts) (t : Tick) : List (Branch String) :=
  [branch s "foster-daily-decision" [fosterDailyId] "Pflegeperson darf diese Angelegenheit des täglichen Lebens entscheiden"
      (fosterDecidesDailyMatter f t),
    branch s "foster-represents-custodian" [fosterDailyId] "Pflegeperson darf den Inhaber der elterlichen Sorge in dieser täglichen Angelegenheit vertreten"
      (fosterDecidesDailyMatter f t),
    branch s "foster-manages-wages" [fosterWagesId] "Pflegeperson darf den bezeichneten Arbeitsverdienst des Kindes verwalten"
      (fosterManagesChildWages f t),
    branch s "foster-manages-benefits" [fosterBenefitsId] "Pflegeperson kann die gesetzlich bezeichnete Leistung für das Kind verwalten"
      (fosterCanClaimAndManageBenefits f t),
    branch s "foster-claims-benefits" [fosterBenefitsId] "Pflegeperson kann die gesetzlich bezeichnete Leistung für das Kind geltend machen"
      (fosterCanClaimAndManageBenefits f t),
    branch s "foster-emergency-authority" [fosterEmergencyId] "Die Notbefugnis gilt entsprechend für die bezeichnete Handlung der Pflegeperson"
      (fosterEmergencyAuthority f t),
    branch s "foster-emergency-notice" [fosterEmergencyId] "Nach der erfassten Notvertretungshandlung ist die entsprechende Unterrichtungspflicht ausgelöst"
      (fosterOwesEmergencyNotice f t),
    branch s "equivalent-foster-care" [comparableCarePersonId] "Die Person ist aufgrund gesetzlich erfasster Hilfeform der Pflegeperson gleichgestellt"
      (.all [basicFosterContext f, equivalentFosterCare f]),
    branch s "holder-contrary-direction-observed" [holderDifferentDirectionId] "Wirksame anderweitige Erklärung des Sorgeinhabers liegt im bezeichneten Umfang vor"
      (.all [basicFosterContext f, ordinaryFosterContext f, differentHolderDirection f t]),
    branch s "holder-contrary-direction" [holderDifferentDirectionId, courtStayCarePersonId]
      "Die Erklärung verdrängt die Pflegebefugnis im bezeichneten Umfang ohne gerichtlichen Verbleibsschutz"
      (.all [basicFosterContext f, ordinaryFosterContext f, differentHolderDirection f t,
        .deny (protectedCourtStay f t)]),
    branch s "court-may-limit-foster-power" [fosterCourtLimitsId] "Gericht kann die bezeichnete Pflegebefugnis zum Kindeswohl einschränken oder ausschließen"
      (courtMayLimitFosterPower f t),
    branch s "court-stay-care-powers" [courtStayCarePersonId]
      "Bei wirksamem gerichtlich geschütztem Verbleib greifen die Befugnisse entsprechend und können nur gerichtlich eingeschränkt werden"
      (.all [basicFosterContext f, protectedCourtStay f t]),
    branch s "foster-court-restriction-effective" [fosterCourtLimitsId, courtStayCarePersonId]
      "Gerichtliche Einschränkung greift für diese Pflegebefugnis" (courtPowerLimitationInForce f.limitation fosterCourtLimitsId t)]

def parentObstructionBranches (s : String) (f : ParentObstructionFacts) (t : Tick) : List (Branch String) :=
  [branch s "court-must-act-when-parents-prevented" [obstructionCourtDutyId]
      "Bei Verhinderung der entscheidungsbefugten Eltern muss das Gericht die im Kindesinteresse erforderliche Maßregel treffen"
      (courtMustActForPreventedParents f t),
    branch s "court-measure-for-obstruction-effective" [obstructionCourtDutyId] "Die gerichtliche Maßregel wurde im bezeichneten Bereich wirksam getroffen"
      (f.actualCourtMeasure.byCutoff obstructionCourtDutyId "Maßregel des Familiengerichts ist rechtlich wirksam" t)
      f.actualCourtMeasure.occurred.time]

private def scopeAt (t : Tick) : ScopeEvent := ⟨Event.known t, .yes⟩
private def noScopeEvent : ScopeEvent := ⟨noEvent, .no⟩
private def unresolved (g : Guard) : Bool := !g.established && !g.established false

private def parentContact : ContactFacts := { role := .legalParent, identifiedRoleAndChild := .yes }
private def grandparentsContact : ContactFacts := {
  role := .grandparent, identifiedRoleAndChild := .yes, contactServesChildWelfare := .yes }
private def oldHouseholdContact : ContactFacts := {
  grandparentsContact with
  role := .closeReferencePerson, closeConnectionEstablished := .yes, longSharedDomesticHousehold := .yes,
  ordinaryResponsibilityInferenceCarries := .yes }
private def fatherRequest : ContactFacts := {
  grandparentsContact with
  role := .biologicalNonlegalFather, biologicalFatherEstablished := .yes,
  currentFatherhoodOfAnotherPerson := .acknowledgment, existingFatherhoodIsOfDistinctOtherMan := .yes,
  seriousInterestDemonstrated := .yes }
private def information : InformationFacts := {
  requestorAndRecipientAreDistinctLegalParents := .yes, recipientIsLegalParentOfChild := .yes,
  aboutPersonalCircumstancesOfChild := .yes, legitimateInterest := .yes, disclosureContraryToChildWelfare := .no }
private def fatherInformation : InformationFacts := {
  information with requestorAndRecipientAreDistinctLegalParents := .no }

private def behavior : CooperationFacts := {
  actor := .legalParent, roleActuallyConfirmedForThisChild := .yes, subjectOfApplicableDuty := .yes,
  impairsRelationship := .yes, complicatesChildsUpbringing := .no,
  courtRegulationNeeded := .yes, courtOrderForCooperationNeeded := .yes,
  violationLasting := .no, violationRepeated := .yes, violationSubstantial := .yes }
private def guardianOfChild : CooperationFacts := { behavior with actor := .personWithActualCare }
private def noProtectiveGround : CareAdministrationSafeguards.ProtectionFacts := {
  identifiedChildInCase := .yes, physicalWelfareAtRisk := .no, intellectualWelfareAtRisk := .no,
  emotionalWelfareAtRisk := .no, directlyEstablishedPropertyRisk := .no, parentalCustodyHolderRelevant := .no,
  parentsCanAvertDanger := .yes, parentsWillingToAvertDanger := .yes }
private def protection : CareAdministrationSafeguards.ProtectionFacts := {
  noProtectiveGround with
  emotionalWelfareAtRisk := .yes, parentsWillingToAvertDanger := .no }
private def curator : ContactCuratorshipFacts := {
  appointmentEffective := scopeAt 10, legallyVerifiedLastTime := some 20,
  handoverServesAuthorizedContact := .yes, contactTakesPlace := .yes,
  contactStarts := some 12, contactEnds := some 14,
  compensationForNamedCurator := .yes }
private def curatorWithCancellation : ContactCuratorshipFacts := {
  curator with handoverServesAuthorizedContact := .no, contactTakesPlace := .no }
private def protectiveCurator : ContactCuratorshipFacts := {
  curator with protection, protectionConcernsSameChild := .yes }
private def noProtectiveCurator : ContactCuratorshipFacts := {
  protection := noProtectiveGround, protectionConcernsSameChild := .yes, appointmentEffective := noScopeEvent }
private def timedLoss : LostContactAppointmentFacts := {
  cancelledAppointment := Event.known 13, incurredForReasonPersonalToCurator := .no,
  informedAtLeast24HoursBefore := .no, declaredLostIncomeEuroCents := some 12000 }

private def shortRestriction : ContactRestrictionFacts := {
  kind := .excludeEnforcement, measureNecessaryForWelfare := .yes, intendedDuration := .short,
  withoutRestrictionWelfareWouldBeEndangered := .no, courtOrderEffective := scopeAt 11,
  orderStillGovernsAtReference := .yes }
private def longerRestriction : ContactRestrictionFacts := { shortRestriction with
  intendedDuration := .longer, courtOrderEffective := noScopeEvent, orderStillGovernsAtReference := .no }
private def supervision : ContactRestrictionFacts := {
  shortRestriction with
  kind := .supervised, willingThirdAvailable := .yes, thirdParticipant := .youthWelfareBody,
  organizationSelectedResponsibleIndividual := .yes }

private def dailyMatter : MatterFacts := {
  substantialImportanceToChild := .no, frequentlyOccurs := .yes,
  hardToReverseEffectOnDevelopment := .no, usualEverydayInferenceCarries := .yes, legallyInActualCare := .yes }
private def importantMatter : MatterFacts := {
  substantialImportanceToChild := .yes, legallyEverydayMatter := .no, legallyInActualCare := .no }
private def stayedWithConsent : AuthorizedStay := {
  legallyRelevantStayContinues := .yes, consentFromAuthorizedPerson := scopeAt 5, courtDecisionForStay := noScopeEvent }
private def stayedByOrder : AuthorizedStay := {
  legallyRelevantStayContinues := .yes, consentFromAuthorizedPerson := noScopeEvent, courtDecisionForStay := scopeAt 9 }
private def noLimitation : CarePowerLimitation := {
  necessaryForChildWelfare := .no, courtLimitationEffective := noScopeEvent, limitationStillInForce := .no }
private def limitation : CarePowerLimitation := {
  necessaryForChildWelfare := .yes, courtLimitationEffective := scopeAt 16, limitationStillInForce := .yes }
private def parentEmergency : ParentalCustody.RepresentationFacts := {
  childIsMinor := .yes, candidateIsLegalParent := .yes, withinEmergencyParentScope := .yes,
  imminentDanger := .yes, legalActNeededForChildWelfare := .yes, emergencyActByCandidate := Event.known 12,
  otherParentPromptlyInformed := .yes, candidateExcludedLike1824 := .no, proceeding := .other,
  withdrawalForCandidate := noEvent }
private def habitualParent : SeparatedCareFacts := {
  twoLegalParentsAndSameChild := .yes, basis := .joint, notMerelyTemporarySeparation := .yes,
  actor := .ordinarilyHostsChild, selectedActorIsTheRelevantLegalParent := .yes,
  matter := dailyMatter, habitualStay := stayedWithConsent, mutualAgreement := noScopeEvent,
  limitation := noLimitation, cooperation := behavior }
private def visitingParent : SeparatedCareFacts := {
  habitualParent with actor := .otherTemporarilyHostsChild, actualStayWithOtherParent := stayedByOrder }
private def borrowedCare : NoncustodialCareFacts := {
  legalParentOfChild := .yes, isCustodianInSenseOf1687a := .no, stay := stayedWithConsent,
  matter := dailyMatter, limitation := noLimitation, emergency := parentEmergency, cooperation := behavior }
private def nonparentEmergency : NonparentEmergencyFacts := {
  imminentDanger := .yes, exactlyThisLegalActNecessary := .yes,
  actAlreadyTaken := Event.known 12, custodianPromptlyInformed := .yes }
private def spouse : SpouseCareFacts := {
  spouseOfSoleCustodian := .yes, spouseIsLegalParentOfChild := .no, spousesSeparatedNotMerelyTemporary := .no,
  relevantCustodialConsent := scopeAt 6, matter := dailyMatter, excludedCorrespondingTo1824 := .no,
  limitation := noLimitation, emergency := nonparentEmergency }

private def foster : FosterPowersFacts := {
  basis := .longFamilyCare, protectedStay := .absent,
  isIdentifiedCarerForThisChild := .yes, familyCareForLongPeriod := .yes,
  childActuallyInCareForThisCarer := .yes, matter := dailyMatter, holderMadeDifferentDirection := noScopeEvent,
  limitation := noLimitation, managingExactlyWagesOfTheChild := .yes, benefitKind := .insurance,
  benefitConcernsChild := .yes, emergency := nonparentEmergency }
private def fosterByHelp (kind : FosterBasis) : FosterPowersFacts := {
  foster with basis := kind, familyCareForLongPeriod := .no, legallyQualifyingHelpAndCare := .yes }
private def protectedFoster1632 : FosterPowersFacts := {
  foster with
  protectedStay := .judicialStay1632 {
    temporaryOrderEffective := noEvent, temporaryOrderCoversCaseAndTime := .no,
    durableOrderEffective := Event.known 10, durableOrderStillInForceInThisCase := .yes },
  courtHistoryRefersToSameChildAndCarer := .yes,
  holderMadeDifferentDirection := scopeAt 13 }
private def protectedFoster1682 : FosterPowersFacts := {
  protectedFoster1632 with
  basis := .other, familyCareForLongPeriod := .no,
  protectedStay := .judicialStay1682 { stayOrder := scopeAt 10, removingWouldEndangerChildNow := .yes } }
private def unavailableParent : CustodyDuringSeparation.SuspensionFacts := {
  scope := .personal, aroseForLegalCustodian := .yes, parentCapacityNow := .capable, parentIsMinorNow := .no,
  actualInabilityToExerciseNow := .yes, factualSuspensionFinding := noScopeEvent, factualRevivalFinding := noScopeEvent,
  confidentialBirthConfirmed := noEvent, otherLegallyEffectiveSuspension := noScopeEvent,
  effectsOfOtherSuspensionContinue := .no }
private def twoUnavailable : ParentObstructionFacts := {
  currentCustodyBasis := .joint, scope := .personal, firstParent := unavailableParent, otherParent := unavailableParent,
  concreteMeasureNeededInChildInterest := .yes, actualCourtMeasure := scopeAt 17 }
private def soleUnavailable : ParentObstructionFacts := {
  twoUnavailable with
  currentCustodyBasis := .otherSole, otherParent := {}, soleParentIdentifiedForMatter := .yes,
  anotherParentCanLegallyExerciseNow := .no, actualCourtMeasure := noScopeEvent }

/-- Rechtsinhaberschaft, widerlegbare Regelannahme und Kindeswohl bleiben getrennte Fragen. -/
theorem parentAndOtherContactCases :
    (legalParentContact parentContact).established = true ∧
    (closeRelativeContact grandparentsContact).established = true ∧
    (closeRelativeContact { grandparentsContact with role := .sibling, contactServesChildWelfare := .no }).established false = true ∧
    (closePersonContact oldHouseholdContact).established = true ∧
    (closePersonContact { oldHouseholdContact with actualResponsibilityCurrentOrPast := .no }).established false = true ∧
    unresolved (closePersonContact { oldHouseholdContact with ordinaryResponsibilityInferenceCarries := .unknown }) = true := by decide

/-- Der besondere Auskunftsanspruch besteht bei den bezeichneten Befunden auch ohne Umgangsanspruch. -/
theorem informationAndBiologicalFatherCases :
    (parentInformationClaim information).established = true ∧
    (parentInformationClaim { information with disclosureContraryToChildWelfare := .yes }).established false = true ∧
    (biologicalFatherContact fatherRequest).established = true ∧
    (biologicalFatherInformationClaim { fatherRequest with contactServesChildWelfare := .no } fatherInformation).established = true ∧
    (biologicalFatherContact { fatherRequest with currentFatherhoodOfAnotherPerson := .none }).established false = true ∧
    unresolved (biologicalFatherInformationClaim fatherRequest { fatherInformation with legitimateInterest := .unknown }) = true := by decide

/-- Besonderer Gefährdungsvorbehalt bei der entsprechenden Umgangspflegschaft. -/
theorem contactRegulationAndCuratorshipCases :
    (parentOmissionDuty behavior).established = true ∧
    (caregiverOmissionDuty guardianOfChild).established = true ∧
    (courtMayRegulateContact parentContact behavior).established = true ∧
    (courtMayOrderCooperation parentContact behavior).established = true ∧
    (courtMayAppointContactCurator parentContact behavior noProtectiveCurator).established = true ∧
    (courtMayAppointContactCurator parentContact { behavior with violationSubstantial := .no } curator).established false = true ∧
    (courtMayAppointContactCurator grandparentsContact behavior noProtectiveCurator).established false = true ∧
    (courtMayAppointContactCurator grandparentsContact behavior protectiveCurator).established = true ∧
    (courtMayAppointContactCurator fatherRequest behavior noProtectiveCurator).established false = true ∧
    (courtMayAppointContactCurator fatherRequest behavior protectiveCurator).established = true := by decide

theorem curatorshipTermAndCompensationCases :
    (curatorshipTermActive curator 9).established false = true ∧
    (curatorshipTermActive curator 20).established = true ∧
    (curatorshipTermActive curator 21).established false = true ∧
    (curatorCanDemandHandover curator 15).established = true ∧
    (curatorControlsStayDuringContact curator 15).established false = true ∧
    (curatorControlsStayDuringContact curator 13).established = true ∧
    (curatorControlsStayDuringContact curatorWithCancellation 13).established false = true ∧
    (missedAppointmentCompensation curatorWithCancellation timedLoss 13).established = true ∧
    halfOfDeclaredLostIncome timedLoss = some (12000, 2) ∧
    (missedAppointmentCompensation curatorWithCancellation { timedLoss with informedAtLeast24HoursBefore := .yes }
      13).established false = true ∧
    unresolved (curatorshipTermActive { curator with legallyVerifiedLastTime := none } 13) = true := by decide

theorem specialRequirementsForContactRestrictions :
    (courtMayRestrictContact parentContact shortRestriction).established = true ∧
    (courtMayRestrictContact parentContact longerRestriction).established false = true ∧
    (courtMayRestrictContact parentContact { longerRestriction with
      intendedDuration := .permanent, withoutRestrictionWelfareWouldBeEndangered := .yes }).established = true ∧
    unresolved (courtMayRestrictContact parentContact { longerRestriction with
      withoutRestrictionWelfareWouldBeEndangered := .unknown }) = true ∧
    (organizationalParticipantSelectsIndividual parentContact supervision).established = true ∧
    (courtMayRestrictContact parentContact { supervision with willingThirdAvailable := .no }).established false = true ∧
    (orderMayRequireAccompaniment parentContact { supervision with willingThirdAvailable := .no }).established false = true := by decide

theorem separatedCareCases :
    (separatedParentDecidesDailyMatter habitualParent 20).established = true ∧
    (separatedParentDecidesDailyMatter { habitualParent with matter := importantMatter } 20).established false = true ∧
    (mutualAgreementObtained { habitualParent with matter := importantMatter, mutualAgreement := scopeAt 19 } 20).established = true ∧
    (visitingParentDecidesActualCare visitingParent 20).established = true ∧
    (visitingParentDecidesActualCare { visitingParent with limitation } 20).established false = true ∧
    (visitingParentDecidesActualCare { visitingParent with limitation } 15).established = true ∧
    unresolved (visitingParentDecidesActualCare { visitingParent with matter :=
      { dailyMatter with substantialImportanceToChild := .yes } } 20) = true ∧
    (separatedParentEmergencyNotice { visitingParent with emergency := parentEmergency, limitation } 20).established = true := by decide

theorem noncustodialAndSpouseCases :
    (noncustodialParentDecidesActualCare borrowedCare 20).established = true ∧
    (noncustodialParentEmergency borrowedCare 20).established = true ∧
    (noncustodialParentDecidesActualCare { borrowedCare with stay :=
      { stayedWithConsent with consentFromAuthorizedPerson := noScopeEvent } } 20).established false = true ∧
    (spouseCoDecisionAvailable spouse 20).established = true ∧
    (spouseCoDecisionAvailable { spouse with excludedCorrespondingTo1824 := .yes } 20).established false = true ∧
    (spouseCoDecisionAvailable { spouse with spousesSeparatedNotMerelyTemporary := .yes } 20).established false = true ∧
    (spouseOwesEmergencyNotice { spouse with spousesSeparatedNotMerelyTemporary := .yes } 20).established = true ∧
    (spouseCoDecisionAvailable { spouse with limitation } 20).established false = true := by decide

theorem fosterPowersCases :
    (fosterDecidesDailyMatter foster 20).established = true ∧ (fosterManagesChildWages foster 20).established = true ∧
    (fosterCanClaimAndManageBenefits foster 20).established = true ∧ (fosterOwesEmergencyNotice foster 20).established = true ∧
    (fosterHasPowers (fosterByHelp .assistance34) 20).established = true ∧
    (fosterHasPowers (fosterByHelp .assistance35) 20).established = true ∧
    (fosterHasPowers (fosterByHelp .assistance35aTwoThree) 20).established = true ∧
    (fosterHasPowers (fosterByHelp .assistance35aTwoFour) 20).established = true ∧
    (fosterHasPowers { foster with holderMadeDifferentDirection := scopeAt 13 } 20).established false = true ∧
    unresolved (fosterHasPowers { foster with
      holderMadeDifferentDirection := scopeAt 13, protectedStay := .unknown } 20) = true ∧
    (protectedCourtStay protectedFoster1632 9).established false = true ∧
    (fosterHasPowers protectedFoster1632 9).established = true ∧
    (fosterHasPowers protectedFoster1632 20).established = true ∧
    (fosterHasPowers protectedFoster1682 20).established = true ∧
    (fosterHasPowers { protectedFoster1682 with limitation } 20).established false = true := by decide

theorem parentalObstructionCases :
    (courtMustActForPreventedParents twoUnavailable 20).established = true ∧
    (courtMustActForPreventedParents { twoUnavailable with otherParent :=
      { unavailableParent with actualInabilityToExerciseNow := .no } } 20).established false = true ∧
    (courtMustActForPreventedParents soleUnavailable 20).established = true ∧
    (courtMustActForPreventedParents { soleUnavailable with anotherParentCanLegallyExerciseNow := .yes } 20).established false = true ∧
    unresolved (courtMustActForPreventedParents { twoUnavailable with concreteMeasureNeededInChildInterest := .unknown } 20) = true := by decide

private def child := "Kind und bezeichnete Bezugsperson"

private def exampleCase (id description : String) (findings : List (Branch String)) (t : Tick) : PackageCase :=
  let premises := (findings.flatMap (·.guard.premises)).eraseDups
  { id := "UMGANG-" ++ id, description, findings, asOf := some t, premises,
    issues := ((premises.filter (·.evidence == .disputed)).map (·.label)).eraseDups }

private def contactCase (id description : String) (c : ContactFacts) (info : InformationFacts := {}) : PackageCase :=
  exampleCase id description (contactBranches child c info) 20

private def curatorshipCase (id description : String) (c : ContactFacts) (f : CooperationFacts)
    (q : ContactCuratorshipFacts) (t : Tick := 20) (loss : LostContactAppointmentFacts := {}) : PackageCase :=
  exampleCase id description (contactBranches child c {} ++ cooperationBranches child c f ++
    curatorshipBranches child c f q loss t) t

private def restrictionCase (id description : String) (f : ContactRestrictionFacts) (t : Tick := 20) : PackageCase :=
  exampleCase id description (restrictionBranches child parentContact f t) t

private def separationCase (id description : String) (f : SeparatedCareFacts) (t : Tick := 20) : PackageCase :=
  exampleCase id description (separatedCareBranches child f t) t

private def noncustodyCase (id description : String) (f : NoncustodialCareFacts) (t : Tick := 20) : PackageCase :=
  exampleCase id description (noncustodialCareBranches child f t) t

private def spouseCase (id description : String) (f : SpouseCareFacts) (t : Tick := 20) : PackageCase :=
  exampleCase id description (spouseCareBranches child f t) t

private def fosterCase (id description : String) (f : FosterPowersFacts) (t : Tick := 20) : PackageCase :=
  exampleCase id description (fosterCareBranches child f t) t

private def obstructionCase (id description : String) (f : ParentObstructionFacts) (t : Tick := 20) : PackageCase :=
  exampleCase id description (parentObstructionBranches child f t) t

def package : Package := {
  id := "custody-contact-and-care", title := "Umgang, Auskunft und einzelne Sorgebefugnisse nach §§ 1684–1693 BGB", cases := [
    contactCase "PARENT" "Elternstellung ist für das Kind festgestellt. Das Umgangsrecht des Kindes sowie Recht und Pflicht des Elternteils werden geprüft." parentContact,
    contactCase "GRANDPARENT" "Der bezeichnete Großelternteil hat eine wohldienliche Umgangsbeziehung." grandparentsContact,
    contactCase "SIBLING-NO-WELFARE" "Eine Geschwisterbeziehung ist festgestellt. Der geprüfte Umgang dient dem Kindeswohl ausdrücklich nicht."
      { grandparentsContact with role := .sibling, contactServesChildWelfare := .no },
    contactCase "HOUSEHOLD-PRESUMPTION" "Eine enge Bezugsperson lebte längere Zeit in häuslicher Gemeinschaft mit dem Kind. Die Regelannahme tatsächlicher Verantwortung trägt im Fall."
      oldHouseholdContact,
    contactCase "HOUSEHOLD-REBUTTED" "Trotz früherer häuslicher Gemeinschaft ist tatsächliche Verantwortung ausdrücklich widerlegt."
      { oldHouseholdContact with actualResponsibilityCurrentOrPast := .no },
    contactCase "PARENT-INFORMATION" "Persönliche Verhältnisse, legitimes Informationsinteresse und fehlender Kindeswohlwiderspruch sind festgestellt." parentContact information,
    contactCase "PARENT-INFORMATION-WELFARE" "Die beantragte Auskunft widerspricht ausdrücklich dem Kindeswohl."
      parentContact { information with disclosureContraryToChildWelfare := .yes },
    contactCase "OTHER-FATHER-CURRENT" "Neben dem leiblichen Vater mit gezeigtem ernsthaften Interesse hat das Kind einen anderen rechtlichen Vater. Umgang und Auskunft werden eigenständig geprüft."
      fatherRequest fatherInformation,
    contactCase "OTHER-FATHER-NO-CONTACT" "Das Kindeswohl trägt den Umgang nicht. Andere, bejahte Voraussetzungen tragen die begrenzte Auskunft."
      { fatherRequest with contactServesChildWelfare := .no } fatherInformation,
    contactCase "OTHER-FATHER-ABSENT" "Im Bewertungszeitpunkt besteht keine Vaterschaft eines anderen Mannes."
      { fatherRequest with currentFatherhoodOfAnotherPerson := .none } fatherInformation,
    contactCase "OTHER-FATHER-INTEREST-OPEN" "Das ernsthafte Interesse am Kind ist festgestellt. Ob das besondere berechtigte Auskunftsinteresse vorliegt, bleibt offen."
      fatherRequest { fatherInformation with legitimateInterest := .unknown },
    curatorshipCase "PARENT-CURATOR" "Eine wiederholte erhebliche Verletzung der Unterlassungspflicht ist festgestellt. Das Gericht prüft die Umgangspflegschaft nach § 1684."
      parentContact behavior noProtectiveCurator,
    curatorshipCase "CAREGIVER-DUTY" "Die Person hat tatsächlich Obhut. Sie beeinträchtigt eine geschützte Beziehung, verletzt die Pflicht ausdrücklich jedoch nicht erheblich."
      parentContact { guardianOfChild with violationSubstantial := .no } curator,
    curatorshipCase "RELATIVE-CURATOR-THRESHOLD" "Trotz wiederholter erheblicher Pflichtverletzung fehlen die besonderen Gefährdungsvoraussetzungen des § 1666 Abs. 1."
      grandparentsContact behavior noProtectiveCurator,
    curatorshipCase "RELATIVE-CURATOR-PROTECTION" "§ 1666 Abs. 1 ist für dasselbe Kind erfüllt. Ein vorheriger Gefährdungsbefund wird nur als rechtliche Tatsache ausgewertet."
      grandparentsContact behavior protectiveCurator,
    curatorshipCase "OTHER-FATHER-CURATOR-THRESHOLD" "Die Umgangspflegschaft zum Umgang des leiblichen Vaters setzt trotz der Pflichtverletzung § 1666 Abs. 1 voraus."
      fatherRequest behavior noProtectiveCurator,
    curatorshipCase "OTHER-FATHER-CURATOR-PROTECTION" "Das Umgangsrecht des leiblichen Vaters und die Gefährdungsvoraussetzungen des § 1666 Abs. 1 sind festgestellt."
      fatherRequest behavior protectiveCurator,
    curatorshipCase "CURATOR-CONTACT-INTERVAL" "Bestellung ab t10 bis einschließlich t20. Am Bezugszeitpunkt t13 dauert der bewilligte Umgang von t12 bis t14 an."
      parentContact behavior curator 13,
    curatorshipCase "CURATOR-LATE-HANDOVER-ONLY" "Bei t15 dauert die Pflegschaft fort. Die konkrete Umgangszeit ist beendet. Die Herausgabe zur Ausübung belegten Umgangs bleibt gesondert prüfbar."
      parentContact behavior curator 15,
    curatorshipCase "CURATOR-DEADLINE-EXPIRED" "Der letzte wirksame Zeitpunkt der Umgangspflegschaft ist t20. Bewertung bei t21."
      parentContact behavior curator 21,
    curatorshipCase "CURATOR-CANCELLATION-LOSS" "Der angesetzte Umgangstermin bei t13 fällt aus. Ein persönlicher Ausfallgrund und rechtzeitige Mitteilung fehlen. Der Einkommensverlust von 120 Euro ist der Höhe nach versichert."
      parentContact behavior curatorWithCancellation 13 timedLoss,
    curatorshipCase "CURATOR-CANCELLATION-PROMPT" "Der Ausfall wurde mindestens 24 Stunden vor dem Termin mitgeteilt. Die genaue Grenzfrage ist rechtlich vorgegeben."
      parentContact behavior curatorWithCancellation 13 { timedLoss with informedAtLeast24HoursBefore := .yes },
    restrictionCase "SHORT-RESTRICTION" "Kurzer Ausschluss des Vollzugs ist aus Kindeswohlgründen erforderlich. Die wirksame Anordnung trat bei t11 ein."
      shortRestriction,
    restrictionCase "LONG-RESTRICTION-NO-RISK" "Längere Beschränkung wird erwogen. Ohne sie wäre das Kindeswohl ausdrücklich nicht gefährdet."
      longerRestriction,
    restrictionCase "PERMANENT-RESTRICTION-RISK" "Dauerhafte Beschränkung ist erforderlich. Das Kindeswohl wäre ohne die Maßnahme gefährdet."
      { longerRestriction with intendedDuration := .permanent, withoutRestrictionWelfareWouldBeEndangered := .yes },
    restrictionCase "LONG-RESTRICTION-RISK-OPEN" "Das Gericht prüft eine längere Beschränkung. Ob das Kindeswohl ohne sie gefährdet wäre, ist offen."
      { longerRestriction with withoutRestrictionWelfareWouldBeEndangered := .unknown },
    restrictionCase "SUPERVISION-ASSIGNED" "Mitwirkungsbereiter Jugendhilfeträger hat eine verantwortliche Einzelperson bestimmt. Die übrigen Voraussetzungen der kurzen Beschränkung liegen vor."
      supervision,
    restrictionCase "SUPERVISION-NO-THIRD" "Die Voraussetzungen der kurzen Einschränkung sind als solche belegt. Für die bezeichnete Begleitung steht kein mitwirkungsbereiter Dritter bereit."
      { supervision with willingThirdAvailable := .no, courtOrderEffective := noScopeEvent, orderStillGovernsAtReference := .no },
    separationCase "SIGNIFICANT-NO-AGREEMENT" "Bei gemeinsamer Sorge und nicht bloß vorübergehender Trennung ist eine erhebliche Angelegenheit zu entscheiden. Einvernehmen fehlt ausdrücklich."
      { habitualParent with matter := importantMatter },
    separationCase "SIGNIFICANT-AGREEMENT" "Die Eltern stellen in der erheblichen Angelegenheit gegenseitiges Einvernehmen bei t19 her."
      { habitualParent with matter := importantMatter, mutualAgreement := scopeAt 19 },
    separationCase "HABITUAL-DAILY-MATTER" "Das Kind hält sich gewöhnlich und erlaubt bei einem Elternteil auf. Die gesetzliche Regelannahme trägt für die bezeichnete Angelegenheit."
      habitualParent,
    separationCase "VISITING-CARE" "Gerichtlich gestatteter aktueller Aufenthalt beim anderen Elternteil. Die Frage betrifft die tatsächliche Betreuung."
      visitingParent,
    separationCase "VISITING-PRE-LIMIT" "Ein späterer gerichtlicher Ausschluss bei t16 ist dokumentiert. Die Prüfung der Betreuungsbefugnis erfolgt t15."
      { visitingParent with limitation } 15,
    separationCase "VISITING-LIMITED-EMERGENCY" "Eine gerichtliche Beschränkung der Betreuung gilt seit t16. Die Voraussetzungen einer gesonderten Notbefugnis und der Unterrichtung sind rechtlich festgestellt."
      { visitingParent with limitation, emergency := parentEmergency },
    separationCase "VISITING-CLASSIFICATION-DISPUTED" "Für denselben Umfang sind tatsächlicher Betreuungsbedarf und erhebliche Bedeutung als rechtliche Einordnung gleichzeitig behauptet."
      { visitingParent with matter := { dailyMatter with substantialImportanceToChild := .yes } },
    noncustodyCase "NONCUSTODIAL-LAWFUL-STAY" "Der Elternteil hat keine Sorge und betreut das Kind während eines erlaubten Aufenthalts. Notvertretungshandlung erfolgte bei t12."
      borrowedCare,
    noncustodyCase "NONCUSTODIAL-STAY-UNAUTHORIZED" "Tatsächlicher Aufenthalt steht fest. Rechtlich wirksame Einwilligung und gerichtliche Gestattung fehlen ausdrücklich."
      { borrowedCare with stay := { stayedWithConsent with consentFromAuthorizedPerson := noScopeEvent } },
    noncustodyCase "NONCUSTODIAL-LIMIT" "Gerichtliche Beschränkung für die bezeichnete Betreuungsentscheidung gilt seit t16."
      { borrowedCare with limitation },
    spouseCase "SPOUSE-CO-DECISION" "Rechtlich einschlägiger Ehegatte entscheidet in täglicher Angelegenheit im Einvernehmen mit dem allein Sorgeberechtigten."
      spouse,
    spouseCase "SPOUSE-EXCLUSION" "Ausschluss der Vertretung in genau diesem Geschäft ist entsprechend § 1824 rechtlich festgestellt."
      { spouse with excludedCorrespondingTo1824 := .yes },
    spouseCase "SPOUSE-LONG-SEPARATION" "Ehegatten leben nicht nur vorübergehend getrennt. Für die getrennt geprüfte Notbefugnis liegt Gefahr im Verzug vor."
      { spouse with spousesSeparatedNotMerelyTemporary := .yes },
    spouseCase "SPOUSE-COURT-LIMIT" "Gerichtliche Beschränkung der täglichen Mitentscheidung gilt seit t16."
      { spouse with limitation },
    fosterCase "FOSTER-FAMILY-CARE" "Längere Familienpflege liegt vor. Alltagssorge, Arbeitsverdienst und Versicherungsleistung sind eigenständige Gegenstände."
      foster,
    fosterCase "FOSTER-HOLDER-DIRECTION" "Der Sorgeinhaber hat für den bezeichneten Bereich eine andere wirksame Bestimmung getroffen."
      { foster with holderMadeDifferentDirection := scopeAt 13 },
    fosterCase "FOSTER-HOLDER-DIRECTION-STAY-OPEN" "Der Sorgeinhaber hat eine abweichende Erklärung abgegeben. Das Bestehen eines gerichtlichen Verbleibsschutzes ist offen."
      { foster with holderMadeDifferentDirection := scopeAt 13, protectedStay := .unknown },
    fosterCase "FOSTER-HELP-34" "Erziehung und Betreuung wurden im Rahmen einer nach § 34 SGB VIII qualifizierten Hilfe übernommen."
      (fosterByHelp .assistance34),
    fosterCase "FOSTER-HELP-35" "Erziehung und Betreuung wurden im Rahmen einer nach § 35 SGB VIII qualifizierten Hilfe übernommen."
      (fosterByHelp .assistance35),
    fosterCase "FOSTER-HELP-35A-3" "Erziehung und Betreuung wurden in einer qualifizierten Hilfeform nach § 35a Abs. 2 Nr. 3 SGB VIII übernommen."
      (fosterByHelp .assistance35aTwoThree),
    fosterCase "FOSTER-HELP-35A-4" "Erziehung und Betreuung wurden in einer qualifizierten Hilfeform nach § 35a Abs. 2 Nr. 4 SGB VIII übernommen."
      (fosterByHelp .assistance35aTwoFour),
    fosterCase "FOSTER-PROTECTED-1632" "Wirksamer Verbleib nach § 1632 Abs. 4 ist für das Kind und die Bezugsperson belegt. Der Sorgeinhaber hat anderweitig erklärt."
      protectedFoster1632,
    fosterCase "FOSTER-BEFORE-PROTECTED-1632" "Vor der späteren Verbleibensanordnung ist die Pflegebefugnis der länger währenden Familienpflege bei t9 eigenständig belegt."
      protectedFoster1632 9,
    fosterCase "FOSTER-PROTECTED-1682" "Wirksamer Verbleib nach § 1682 ist für den geprüften Betreuungsumfang belegt. Eine gerichtliche Beschränkung fehlt."
      protectedFoster1682,
    fosterCase "FOSTER-PROTECTED-COURT-LIMIT" "Trotz wirksamer Verbleibensanordnung schränkt das Familiengericht die bezeichnete Befugnis ab t16 ein."
      { protectedFoster1682 with limitation },
    obstructionCase "PARENTS-BOTH-PREVENTED" "Beide Sorgeinhaber sind im bezeichneten Bereich tatsächlich verhindert. Das Gericht trifft bei t17 die im Kindesinteresse erforderliche Maßregel."
      twoUnavailable,
    obstructionCase "OTHER-PARENT-CAN-ACT" "Der andere gemeinsam sorgeberechtigte Elternteil bleibt entscheidungsfähig."
      { twoUnavailable with otherParent := { unavailableParent with actualInabilityToExerciseNow := .no }, actualCourtMeasure := noScopeEvent },
    obstructionCase "SOLE-PARENT-PREVENTED" "Der allein Sorgeberechtigte ist im bezeichneten Bereich verhindert. Der andere Elternteil kann die Sorge dort rechtlich nicht ausüben."
      soleUnavailable,
    obstructionCase "MEASURE-NECESSITY-OPEN" "Die Verhinderung beider Eltern ist festgelegt. Die Erforderlichkeit der konkreten Maßregel im Kindesinteresse bleibt offen."
      { twoUnavailable with concreteMeasureNeededInChildInterest := .unknown, actualCourtMeasure := noScopeEvent } ] }

end GermanLegalLean.BGB.CustodyContactAndCare
