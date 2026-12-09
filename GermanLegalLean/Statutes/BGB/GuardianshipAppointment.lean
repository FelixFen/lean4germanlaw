import GermanLegalLean.Statutes.BGB.KinshipAndParentage
import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.BGB.GuardianshipAppointment

open KinshipAndParentage (Event Capacity)

private def mandateId := "bgb.1773.1.1.guardianship-and-appointment-duty"
private def noParentalCareId := "bgb.1773.1.1.1.no-parental-custody"
private def noParentsRepresentId := "bgb.1773.1.1.2.parents-cannot-represent"
private def statusUnavailableId := "bgb.1773.1.1.3.family-status-undeterminable"
private def prenatalId := "bgb.1773.2.1.prenatal-order-and-appointment"
private def birthEffectId := "bgb.1773.2.2.effect-at-birth"
private def volunteerId := "bgb.1774.1.1.1.voluntary-natural-person"
private def professionalId := "bgb.1774.1.1.2.self-employed-professional-person"
private def associationEmployeeId := "bgb.1774.1.1.3.recognized-association-employee"
private def youthOfficeId := "bgb.1774.1.1.4.youth-office-as-guardian"
private def interimAssociationId := "bgb.1774.2.1.1.recognized-association-appointed-interim"
private def interimYouthOfficeId := "bgb.1774.2.1.2.youth-office-appointed-interim"
private def spousesId := "bgb.1775.1.1.joint-spousal-guardianship"
private def siblingGroupId := "bgb.1775.2.1.one-guardian-for-siblings-ordinary-rule"
private def siblingExceptionId := "bgb.1775.2.1.special-reasons-for-separate-appointments"
private def extraCustodianAtStartId := "bgb.1776.1.1.additional-custodian-with-volunteer-start"
private def extraCustodianLaterId := "bgb.1776.1.2.additional-custodian-later-with-assent"
private def cancellationExtentId := "bgb.1776.2.1.whole-or-partial-cancellation"
private def cancelContraryWelfareId := "bgb.1776.2.1.1.cancel-if-contrary-to-welfare"
private def cancelCarePartiesId := "bgb.1776.2.1.2.cancel-on-guardian-or-custodian-request"
private def cancelWardId := "bgb.1776.2.1.3.cancel-on-ward-request-from-fourteen"
private def waiveCancellationConsentsId := "bgb.1776.2.2.important-ground-waives-cancellation-consents"
private def correspondingCustodyId := "bgb.1776.3.1.corresponding-minors-custodianship"
private def noConcurrentCustodianId := "bgb.1776.3.2.no-parallel-custodian-under-1809-or-1777"
private def transferToFosterCarerId := "bgb.1777.1.1.transfer-to-foster-carer"
private def fosterBondId := "bgb.1777.1.1.1.foster-duration-or-initial-personal-bond"
private def fosterConsentId := "bgb.1777.1.1.2.assent-to-the-other-application"
private def fosterWelfareId := "bgb.1777.1.1.3.transfer-serves-wards-welfare"
private def takeOppositionIntoAccountId := "bgb.1777.1.2.consider-opposing-will"
private def substantialJointId := "bgb.1777.2.1.substantial-matters-joint-only"
private def fosterWardApplicationId := "bgb.1777.3.1.ward-application-at-fourteen"
private def fosterBothConsentId := "bgb.1777.3.2.ward-application-needs-both-consents"
private def fosterCancelId := "bgb.1777.4.1.corresponding-cancellation"
private def fosterCorrespondingId := "bgb.1777.4.2.corresponding-minors-custodianship"
private def fosterConcurrencyId := "bgb.1777.4.3.no-parallel-custodian-under-1809-or-1776"
private def bestChoiceId := "bgb.1778.1.1.best-suitable-with-no-effective-nomination"
private def wardFactorsId := "bgb.1778.2.1.1.ward-will-relationships-and-background"
private def parentsWillId := "bgb.1778.2.1.2.actual-or-presumed-parental-will"
private def wardCircumstancesId := "bgb.1778.2.1.3.wards-life-circumstances"
private def suitableNaturalPersonId := "bgb.1779.1.1.aptitude-for-wards-welfare"
private def knowledgeId := "bgb.1779.1.1.1.knowledge-and-experience"
private def personalQualitiesId := "bgb.1779.1.1.2.personal-qualities"
private def resourcesId := "bgb.1779.1.1.3.personal-and-financial-situation"
private def cooperationId := "bgb.1779.1.1.4.capacity-and-willingness-to-cooperate"
private def volunteerPriorityId := "bgb.1779.2.1.priority-for-qualified-volunteer"
private def suitableWithCustodianId := "bgb.1779.2.2.suitable-with-additional-custodian"
private def caseloadConsiderationId := "bgb.1780.1.professional-workload-considered"
private def caseloadDisclosureId := "bgb.1780.2.professional-workload-disclosure"
private def interimWhenSelectionPendingId := "bgb.1781.1.1.interim-guardian-during-search-or-temporary-obstacle"
private def interimDelegationId := "bgb.1781.2.1.association-delegates-to-employees"
private def interimNoticeId := "bgb.1781.2.2.notify-court-no-later-than-two-weeks"
private def promptFinalId := "bgb.1781.3.1.final-appointment-prompt-within-three-months"
private def extendAppointmentPeriodId := "bgb.1781.3.2.reasoned-heard-extension-up-to-three-months"
private def noAutomaticPromotionId := "bgb.1781.4.1.final-appointment-required-for-youth-office-or-employee"
private def endInterimId := "bgb.1781.5.1.interim-ends-with-effective-final-appointment"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]
private def absent (source label : String) (value : Evidence) : Guard := .deny (fact source label value)

structure WardCase where
  docket : String
  ward : String
  asOf : Tick
  deriving BEq, Repr

private def caseIdentified (c : WardCase) : Guard :=
  .check "Gerichtliches Verfahren und dieses Kind sind eindeutig bezeichnet" (!c.docket.isEmpty && !c.ward.isEmpty)

structure CaseAct where
  docket : String := ""
  ward : String := ""
  event : Event := {}
  verifiedForMatter : Evidence := .unknown
  deriving Repr

def CaseAct.matches (f : CaseAct) (c : WardCase) (source : String) : Guard :=
  if f.docket.isEmpty || f.ward.isEmpty then fact source "Zuordnung des Vorgangs zu Verfahren und Kind ist festgestellt" .unknown
  else .check "Tatsächlicher Vorgang gehört genau zum bezeichneten Verfahren und Kind" (f.docket == c.docket && f.ward == c.ward)

def CaseAct.by (f : CaseAct) (c : WardCase) (source label : String) (t : Tick) : Guard :=
  .all [f.matches c source, f.event.byCutoff source label t,
    fact source "Ereignis ist im angegebenen sachlichen und rechtlichen Umfang belegt" f.verifiedForMatter]

private def timeOrder (a b : Event) (source label : String) (strict : Bool := false) : Guard :=
  match a.time, b.time with
  | some before, some after =>
    if before > after then fact source (label ++ " · widersprüchliche Reihenfolge") .disputed
    else if strict && before == after then fact source (label ++ " · Reihenfolge bei gleicher Markierung offen") .unknown
    else .top
  | _, _ => fact source (label ++ " · Zeitpunkte sind nicht vollständig bestimmt") .unknown

private def ageAtLeast (years : Option Nat) (least : Nat) (source label : String) : Guard :=
  match years with
  | some age => .check s!"{label} ({age} ≥ {least})" (least ≤ age)
  | none => fact source label .unknown

structure GuardianshipNeed where
  case : WardCase
  bornMinor : Evidence := .unknown
  parentalCustodyExists : Evidence := .unknown
  parentsCanRepresentPerson : Evidence := .unknown
  parentsCanRepresentAssets : Evidence := .unknown
  familyStatusUndeterminable : Evidence := .unknown
  priorToBirthAtReview : Evidence := .unknown
  guardianshipExpectedAtBirth : Evidence := .unknown
  deriving Repr

def parentsLackGeneralRepresentation (f : GuardianshipNeed) : Guard :=
  .all [absent noParentsRepresentId "Eltern können das Kind allgemein in Personenangelegenheiten vertreten" f.parentsCanRepresentPerson,
    absent noParentsRepresentId "Eltern können das Kind allgemein in Vermögensangelegenheiten vertreten" f.parentsCanRepresentAssets]

def guardianshipRequired (f : GuardianshipNeed) : Guard :=
  .all [caseIdentified f.case,
    fact mandateId "Gerichtlich geprüftes Kind ist geboren und minderjährig"
      (if f.bornMinor == .yes && f.priorToBirthAtReview == .yes then .disputed else f.bornMinor),
    .any [absent noParentalCareId "Für dieses Kind besteht elterliche Sorge" f.parentalCustodyExists,
      parentsLackGeneralRepresentation f,
      fact statusUnavailableId "Familienstand dieses Kindes ist rechtlich maßgeblich nicht zu ermitteln" f.familyStatusUndeterminable]]

def guardianshipCanBeArrangedBeforeBirth (f : GuardianshipNeed) : Guard :=
  .all [caseIdentified f.case,
    fact prenatalId "Rechtlich geprüfte Entscheidung liegt vor der Geburt dieses Kindes"
      (if f.bornMinor == .yes && f.priorToBirthAtReview == .yes then .disputed else f.priorToBirthAtReview),
    fact prenatalId "Für genau dieses Kind ist Vormundschaftsbedarf ab Geburt zu erwarten" f.guardianshipExpectedAtBirth]

inductive CandidateKind where
  | volunteer | selfEmployed | associationEmployee | youthOffice | recognizedAssociation | other | unknown | disputed
  deriving BEq, DecidableEq, Repr

structure Candidate where
  id : String := ""
  kind : CandidateKind := .unknown
  naturalPerson : Evidence := .unknown
  actingVoluntarily : Evidence := .unknown
  selfEmployedProfessional : Evidence := .unknown
  associatedOrganization : String := ""
  recognizedBySupraLocalYouthAuthority : Evidence := .unknown
  isEmployeeOfThisOrganization : Evidence := .unknown
  worksExclusivelyOrPartlyAsGuardian : Evidence := .unknown
  competentYouthOffice : Evidence := .unknown
  otherRoleRestrictionsChecked : Evidence := .unknown
  deriving Repr

def candidateKind (f : Candidate) (wanted : CandidateKind) (source label : String) : Guard :=
  fact source label (match f.kind with
    | .unknown => .unknown | .disputed => .disputed | actual => if actual == wanted then .yes else .no)

private def candidateNamed (f : Candidate) (source : String) : Guard :=
  if f.id.isEmpty then fact source "Kandidat oder zuständige Stelle ist eindeutig bezeichnet" .unknown else .top

def volunteerCategory (f : Candidate) : Guard :=
  .all [candidateNamed f volunteerId, candidateKind f .volunteer volunteerId "Kandidat führt die Vormundschaft ehrenamtlich",
    fact volunteerId "Die bezeichnete Person ist eine natürliche Person" f.naturalPerson,
    fact volunteerId "Tatsächliche ehrenamtliche Führung ist bestätigt" f.actingVoluntarily]

def professionalCategory (f : Candidate) : Guard :=
  .all [candidateNamed f professionalId,
    candidateKind f .selfEmployed professionalId "Kandidat ist Berufsvormund",
    fact professionalId "Die bezeichnete Person ist eine natürliche Person" f.naturalPerson,
    fact professionalId "Person führt Vormundschaften beruflich selbständig" f.selfEmployedProfessional]

def associationEmployeeCategory (f : Candidate) : Guard :=
  .all [candidateNamed f associationEmployeeId,
    candidateKind f .associationEmployee associationEmployeeId "Kandidat ist ein Vereinsmitarbeiter",
    .check "Bezeichneter anerkannter Vormundschaftsverein und sein Mitarbeiter sind verschiedene Rechtsträger"
      (!f.associatedOrganization.isEmpty && f.associatedOrganization != f.id),
    fact associationEmployeeId "Der Verein ist durch den überörtlichen Träger der Jugendhilfe anerkannt"
      f.recognizedBySupraLocalYouthAuthority,
    fact associationEmployeeId "Kandidat ist Mitarbeiter gerade dieses Vereins" f.isEmployeeOfThisOrganization,
    fact associationEmployeeId "Kandidat ist dort ausschließlich oder teilweise als Vormund tätig"
      f.worksExclusivelyOrPartlyAsGuardian]

def youthOfficeCategory (f : Candidate) (source : String) : Guard :=
  .all [candidateNamed f source, candidateKind f .youthOffice source "Kandidat ist das zuständig bezeichnete Jugendamt",
    fact source "Gerade dieses Jugendamt ist für die bezeichnete Aufgabe zuständig" f.competentYouthOffice]

def associationInterimCategory (f : Candidate) : Guard :=
  .all [candidateNamed f interimAssociationId, candidateKind f .recognizedAssociation interimAssociationId
      "Der Vormundschaftsverein selbst wird vorläufig bestellt",
    fact interimAssociationId "Der Verein ist durch den zuständigen überörtlichen Träger anerkannt"
      f.recognizedBySupraLocalYouthAuthority]

def regularCategory (f : Candidate) : Guard :=
  .any [volunteerCategory f, professionalCategory f, associationEmployeeCategory f, youthOfficeCategory f youthOfficeId]

def interimCategory (f : Candidate) : Guard :=
  .any [associationInterimCategory f, youthOfficeCategory f interimYouthOfficeId]

inductive OrderKind where
  | regular | prenatal | interim | other | unknown | disputed
  deriving BEq, DecidableEq, Repr

inductive EffectMode where
  | announcementToGuardian | immediateToWard | immediateToProceduralGuardian | immediateViaCourtOffice | unknown | disputed
  deriving BEq, DecidableEq, Repr

structure Appointment where
  case : WardCase
  candidate : Candidate
  id : String := ""
  kind : OrderKind := .unknown
  pronounced : CaseAct := {}
  legallyIssuedInThisFormAndScope : Evidence := .unknown
  separatelyOrderedImmediateEffect : Evidence := .unknown
  ordinaryAnnouncementImpossible : Evidence := .unknown
  urgencyForImmediateEffect : Evidence := .unknown
  notificationMode : EffectMode := .unknown
  notice : CaseAct := {}
  noticeConcernsThisDecision : Evidence := .unknown
  noticeDecision : String := ""
  noticeRecipient : String := ""
  proceduralGuardian : String := ""
  courtOfficeCorrespondsToCase : Evidence := .unknown
  birthOfThisWard : CaseAct := {}
  deriving Repr

def orderClass (f : Appointment) (wanted : OrderKind) (source label : String) : Guard :=
  fact source label (match f.kind with
    | .unknown => .unknown | .disputed => .disputed | actual => if wanted == actual then .yes else .no)

private def sameDecisionNotice (f : Appointment) (source : String) : Guard :=
  .all [
    if f.noticeDecision.isEmpty then fact source "Bekanntgabe ist der bezeichneten Entscheidung zugeordnet" .unknown
    else .check "Bekanntgabe betrifft genau diesen gerichtlichen Bestellungsbeschluss" (f.noticeDecision == f.id),
    fact source "Bekanntgabe oder Übergabe umfasst diesen Beschluss in rechtlich wirksamer Form" f.noticeConcernsThisDecision]

private def lawfulImmediateEffect (f : Appointment) (source : String) : Guard :=
  .all [fact source "Gericht hat die sofortige Wirksamkeit dieser konkreten Entscheidung angeordnet"
      f.separatelyOrderedImmediateEffect,
    .any [fact source "Bekanntgabe an den Vormund war nicht möglich" f.ordinaryAnnouncementImpossible,
      fact source "Gefahr im Verzug für die Anordnung sofortiger Wirksamkeit ist festgestellt" f.urgencyForImmediateEffect]]

def appointmentNoticeLegallyOperative (f : Appointment) (t : Tick) : Guard :=
  let source := mandateId
  .all [caseIdentified f.case,
    .check "Bezeichneter gerichtlicher Akt ist eindeutig identifiziert" !f.id.isEmpty,
    f.pronounced.by f.case source "Gericht hat den bezeichneten Bestellungsbeschluss erlassen" t,
    fact source "Die gerichtliche Entscheidung bezieht sich rechtlich auf genau den bezeichneten Kandidaten und Umfang"
      f.legallyIssuedInThisFormAndScope,
    f.notice.by f.case source "Rechtlich maßgebliche Bekanntgabe oder Übergabe des Beschlusses ist erfolgt" t,
    timeOrder f.pronounced.event f.notice.event source "Bekanntgabe liegt frühestens beim Erlass des konkreten Beschlusses vor",
    sameDecisionNotice f source,
    (match f.notificationMode with
      | .announcementToGuardian =>
        .check "Beschluss wurde der bezeichneten Person oder dem bestellten Amt bekanntgegeben"
          (!f.noticeRecipient.isEmpty && f.noticeRecipient == f.candidate.id)
      | .immediateToWard =>
        .all [lawfulImmediateEffect f source, .check "Sofort wirksame Anordnung wurde dem betroffenen Kind bekanntgegeben"
          (f.noticeRecipient == f.case.ward)]
      | .immediateToProceduralGuardian =>
        .all [lawfulImmediateEffect f source, .check "Sofort wirksame Anordnung wurde dem Verfahrenspfleger dieses Kindes bekanntgegeben"
          (!f.proceduralGuardian.isEmpty && f.noticeRecipient == f.proceduralGuardian)]
      | .immediateViaCourtOffice =>
        .all [lawfulImmediateEffect f source,
          fact source "Übergabe gerade dieser Geschäftsstelle zur gesetzlich vorgesehenen Bekanntgabe ist festgestellt"
            f.courtOfficeCorrespondsToCase]
      | .unknown => fact source "Rechtlich einschlägiger Modus der Wirksamkeit ist bestimmt" .unknown
      | .disputed => fact source "Angaben zum rechtlichen Wirksamkeitsmodus sind widersprüchlich" .disputed)]

def effectiveRegularAppointment (f : Appointment) (t : Tick) : Guard :=
  .all [orderClass f .regular mandateId "Gerichtliche Bestellung betrifft die reguläre Vormundschaft",
    regularCategory f.candidate, appointmentNoticeLegallyOperative f t]

def effectivePrenatalAppointment (f : Appointment) (t : Tick) : Guard :=
  .all [orderClass f .prenatal birthEffectId "Der Beschluss betrifft eine vorgeburtliche Bestellung",
    regularCategory f.candidate,
    f.birthOfThisWard.by f.case birthEffectId "Das konkrete Kind ist geboren" t,
    timeOrder f.pronounced.event f.birthOfThisWard.event birthEffectId "Vorgeburtlicher Beschluss geht der Geburt voraus" true,
    match f.birthOfThisWard.event.time with
    | some birthAt => appointmentNoticeLegallyOperative f birthAt
    | none => fact birthEffectId "Geburtszeitpunkt des konkret betroffenen Kindes ist festgestellt" .unknown]

def effectiveInterimAppointment (f : Appointment) (t : Tick) : Guard :=
  .all [orderClass f .interim interimWhenSelectionPendingId "Der Beschluss betrifft die vorläufige Vormundschaft",
    interimCategory f.candidate, appointmentNoticeLegallyOperative f t]

def effectiveDefinitiveAppointment (f : Appointment) (t : Tick) : Guard :=
  .any [effectiveRegularAppointment f t, effectivePrenatalAppointment f t]

def definitiveEffectTime (f : Appointment) : Option Tick :=
  match f.kind with | .prenatal => f.birthOfThisWard.event.time | _ => f.notice.event.time

structure JointGuardiansFacts where
  case : WardCase
  first : Candidate
  second : Candidate
  marriedToEachOther : Evidence := .unknown
  bothIndividuallyQualifiedForJointOffice : Evidence := .unknown
  deriving Repr

def combinedSpousesAppointmentPossible (f : JointGuardiansFacts) : Guard :=
  .all [caseIdentified f.case, .check "Die gemeinsam zu bestellenden Personen sind verschieden und bezeichnet"
      (!f.first.id.isEmpty && !f.second.id.isEmpty && f.first.id != f.second.id),
    fact spousesId "Gerade diese beiden Personen sind miteinander verheiratet" f.marriedToEachOther,
    fact spousesId "Beide Personen sind für die gemeinschaftliche Vormundschaft rechtlich geeignet und bestellbar"
      f.bothIndividuallyQualifiedForJointOffice]

structure SiblingChoiceFacts where
  case : WardCase
  siblings : List String
  statutorySiblingGroupVerified : Evidence := .unknown
  specialGroundsForDifferentGuardians : Evidence := .unknown
  deriving Repr

def siblingGroupQualified (f : SiblingChoiceFacts) : Guard :=
  .all [caseIdentified f.case,
    .check "Mehrere eindeutig identifizierte Geschwister einschließlich des betroffenen Kindes sind erfasst"
      (f.siblings.length ≥ 2 && f.siblings.contains f.case.ward &&
        f.siblings.eraseDups.length == f.siblings.length && f.siblings.all (!·.isEmpty)),
    fact siblingGroupId "Geschwisterstellung der bezeichneten Kinder ist rechtlich festgestellt"
      f.statutorySiblingGroupVerified]

def ordinarySiblingAppointmentPreference (f : SiblingChoiceFacts) : Guard :=
  .all [siblingGroupQualified f, absent siblingGroupId "Besondere Gründe für verschiedene Vormünder liegen vor"
    f.specialGroundsForDifferentGuardians]

def canSeparateSiblingAppointments (f : SiblingChoiceFacts) : Guard :=
  .all [siblingGroupQualified f, fact siblingExceptionId "Besondere Gründe tragen unterschiedliche Vormünder einzelner Geschwister"
    f.specialGroundsForDifferentGuardians]

inductive CareMatter where
  | individual (matter : String) | category (kind : String) | allCareMatters | unknown | disputed
  deriving BEq, DecidableEq, Repr

private def specificCareMatter (f : CareMatter) (source : String) : Guard :=
  match f with
  | .individual name | .category name => .check "Einzelne Sorgeangelegenheit oder bestimmte Art von Sorgeangelegenheiten ist bezeichnet" !name.isEmpty
  | .allCareMatters => .bottom
  | .unknown => fact source "Einschlägige Einzelangelegenheit oder bestimmte Angelegenheitsart bleibt offen" .unknown
  | .disputed => fact source "Angaben zum sachlichen Sorgeumfang widersprechen sich" .disputed

def CareMatter.description : CareMatter → String
  | .individual name | .category name => name
  | .allCareMatters => "alle Sorgeangelegenheiten"
  | .unknown | .disputed => "offene Sorgeangelegenheit"

inductive CareAppointmentKind where
  | additionalWithVolunteer | fosterCarer | representationObstacle | other | unknown | disputed
  deriving BEq, DecidableEq, Repr

inductive ExerciseMode where
  | alone | jointlyWithGuardian | unknown | disputed
  deriving BEq, DecidableEq, Repr

structure CareAppointment where
  case : WardCase
  id : String := ""
  guardian : String := ""
  carer : String := ""
  matter : CareMatter := .unknown
  kind : CareAppointmentKind := .unknown
  exercise : ExerciseMode := .unknown
  issued : CaseAct := {}
  legallyEffective : CaseAct := {}
  decisionHasThisCareScopeAndThesePersons : Evidence := .unknown
  deriving Repr

def CareAppointment.kindIs (d : CareAppointment) (expected : CareAppointmentKind) (source : String) : Guard :=
  fact source "Gerichtlicher Beschluss betrifft die bezeichnete Pflegschaftsgrundlage"
    (match d.kind with
      | .unknown => .unknown | .disputed => .disputed | actual => if actual == expected then .yes else .no)

def operativeCareAppointment (d : CareAppointment) (t : Tick) (source : String) : Guard :=
  .all [caseIdentified d.case, .check "Gerichtlicher Akt zum benannten Pfleger ist eindeutig bezeichnet"
      (!d.id.isEmpty && !d.guardian.isEmpty && !d.carer.isEmpty && d.guardian != d.carer),
    specificCareMatter d.matter source,
    fact source "Bestellung und sachlicher Umfang gehören zu genau diesen Beteiligten"
      d.decisionHasThisCareScopeAndThesePersons,
    d.issued.by d.case source "Das Familiengericht hat den Pfleger für den konkreten Umfang bestellt" t,
    d.legallyEffective.by d.case source "Gerichtliche Übertragung ist in diesem Umfang rechtlich wirksam geworden" t,
    timeOrder d.issued.event d.legallyEffective.event source "Wirksame Pflegerbestellung folgt dem Erlass"]

structure CareAssent where
  byPerson : String := ""
  appointment : String := ""
  matter : CareMatter := .unknown
  declaration : CaseAct := {}
  deriving Repr

def CareAssent.by (a : CareAssent) (d : CareAppointment) (actor : String) (source label : String) (t : Tick) : Guard :=
  .all [a.declaration.by d.case source label t,
    if a.byPerson.isEmpty || a.appointment.isEmpty then fact source "Person und Bezug der Zustimmung sind geklärt" .unknown
    else .check "Zustimmung betrifft genau diese Bestellung, Person und Sorgeangelegenheit"
      (a.byPerson == actor && a.appointment == d.id && a.matter == d.matter)]

structure ConcurrentCareOrders where
  activeUnder1809 : Evidence := .unknown
  activeUnder1776 : Evidence := .unknown
  activeUnder1777 : Evidence := .unknown
  deriving Repr

def noConcurrentForVolunteer (f : ConcurrentCareOrders) : Guard :=
  .all [absent noConcurrentCustodianId "Für dieses Kind ist im Bestellungszeitpunkt ein Pfleger nach § 1809 im Amt" f.activeUnder1809,
    absent noConcurrentCustodianId "Für dieses Kind ist im Bestellungszeitpunkt ein Pflegepersonenpfleger nach § 1777 im Amt" f.activeUnder1777]

def noConcurrentForFoster (f : ConcurrentCareOrders) : Guard :=
  .all [absent fosterConcurrencyId "Für dieses Kind ist im Bestellungszeitpunkt ein Pfleger nach § 1809 im Amt" f.activeUnder1809,
    absent fosterConcurrencyId "Für dieses Kind ist im Bestellungszeitpunkt ein zusätzlicher Pfleger nach § 1776 im Amt" f.activeUnder1776]

structure VolunteerTransferFacts where
  guardianAppointment : Appointment
  plannedTransfer : CareAppointment
  decisionAsOf : Tick
  atGuardianAppointment : Evidence := .unknown
  proposedCustodianLegallyQualified : Evidence := .unknown
  guardianAssent : CareAssent := {}
  servesWelfare : Evidence := .unknown
  competing : ConcurrentCareOrders := {}
  deriving Repr

private def matchGuardianTransfer (a : Appointment) (d : CareAppointment) : Guard :=
  .check "Vormund, Verfahren und Kind stimmen zwischen Bestellung und Pflegschaft überein"
    (d.case.docket == a.case.docket && d.case.ward == a.case.ward && d.guardian == a.candidate.id && !d.guardian.isEmpty)

private def volunteerTransferBase (f : VolunteerTransferFacts) (source : String) : Guard :=
  let d := f.plannedTransfer
  .all [caseIdentified d.case, matchGuardianTransfer f.guardianAppointment d, specificCareMatter d.matter source,
    d.kindIs .additionalWithVolunteer source, volunteerCategory f.guardianAppointment.candidate,
    fact source "Der bezeichnete zusätzliche Pfleger ist für den konkreten Umfang bestellbar" f.proposedCustodianLegallyQualified,
    f.guardianAssent.by d d.guardian source "Ehrenamtlicher Vormund stimmt genau dieser Übertragung zu" f.decisionAsOf,
    fact source "Übertragung dieser Angelegenheit dient dem Wohl des betroffenen Mündels" f.servesWelfare,
    noConcurrentForVolunteer f.competing]

def additionalCustodianCanBeAppointedWithGuardian (f : VolunteerTransferFacts) : Guard :=
  .all [volunteerTransferBase f extraCustodianAtStartId,
    fact extraCustodianAtStartId "Die Übertragung wird bei der Bestellung des ehrenamtlichen Vormunds geprüft" f.atGuardianAppointment,
    f.guardianAppointment.pronounced.by f.guardianAppointment.case extraCustodianAtStartId
      "Bestellungsentscheidung für den ehrenamtlichen Vormund ist erlassen" f.decisionAsOf,
    match f.guardianAppointment.pronounced.event.time with
    | some t => .check "Vormundsbestellung und gleichzeitig geprüfter Übertragungsbedarf sind auf denselben Zeitpunkt bezogen"
        (t == f.decisionAsOf)
    | none => fact extraCustodianAtStartId "Gerichtlicher Zeitpunkt der Bestellung ist festgestellt" .unknown]

def additionalCustodianCanBeAppointedLater (f : VolunteerTransferFacts) : Guard :=
  .all [volunteerTransferBase f extraCustodianLaterId,
    absent extraCustodianLaterId "Übertragung erfolgt zugleich mit Bestellung des Vormunds" f.atGuardianAppointment,
    effectiveDefinitiveAppointment f.guardianAppointment f.decisionAsOf,
    match definitiveEffectTime f.guardianAppointment with
    | some t => if t == f.decisionAsOf then fact extraCustodianLaterId "Gleiche Zeitmarke lässt ein Nachfolgen der Übertragung offen" .unknown
      else .check "Übertragung wird nach wirksamer Bestellung des Vormunds geprüft" (t < f.decisionAsOf)
    | none => fact extraCustodianLaterId "Wirksamer Bestellungszeitpunkt ist festgestellt" .unknown]

def additionalTransferOperative (f : VolunteerTransferFacts) (t : Tick) : Guard :=
  .all [.any [additionalCustodianCanBeAppointedWithGuardian f, additionalCustodianCanBeAppointedLater f],
    effectiveDefinitiveAppointment f.guardianAppointment t,
    operativeCareAppointment f.plannedTransfer t extraCustodianAtStartId,
    match f.plannedTransfer.issued.event.time, definitiveEffectTime f.guardianAppointment with
    | some issuedAt, some guardianAt => .all [
        .check "Die tatsächliche Entscheidung ist demselben geprüften Bestellungszeitpunkt zugeordnet" (issuedAt == f.decisionAsOf),
        timeOrder (Event.known guardianAt) f.plannedTransfer.legallyEffective.event extraCustodianAtStartId
          "Zusätzliche Pflegschaft wird für den Amtsträger bei oder nach Beginn der Vormundschaft wirksam"]
    | _, _ => fact extraCustodianAtStartId "Bestellungszeitpunkte von Vormund und Pfleger sind zugeordnet" .unknown]

inductive CareApplicant where
  | guardian | custodian | fosterCarer | ward | other | unknown | disputed
  deriving BEq, DecidableEq, Repr

structure CareRequest where
  who : CareApplicant := .unknown
  requester : String := ""
  appointment : String := ""
  matter : CareMatter := .unknown
  filed : CaseAct := {}
  deriving Repr

private def petitionerKind (r : CareRequest) (p : CareApplicant → Bool) (source label : String) : Guard :=
  fact source label (match r.who with
    | .unknown => .unknown | .disputed => .disputed | role => if p role then .yes else .no)

def CareRequest.by (r : CareRequest) (d : CareAppointment) (source : String) (t : Tick) : Guard :=
  .all [r.filed.by d.case source "Auf die konkret bezeichnete Sorgeangelegenheit gerichteter Antrag ist gestellt" t,
    if r.appointment.isEmpty || r.requester.isEmpty then fact source "Antragsteller und Gegenstand des Antrags sind bestimmt" .unknown
    else .check "Antrag gehört zu genau dieser Pflegschaft und Sachfrage" (r.appointment == d.id && r.matter == d.matter),
    (match r.who with
      | .guardian => .check "Antragsteller ist der bezeichnete Vormund" (r.requester == d.guardian)
      | .custodian | .fosterCarer => .check "Antragsteller ist der bezeichnete Pfleger oder die Pflegeperson"
          (r.requester == d.carer)
      | .ward => .check "Antragsteller ist der betroffene Mündel" (r.requester == d.case.ward)
      | .other => .bottom
      | .unknown => fact source "Gesetzlich bestimmte Antragstellerrolle bleibt offen" .unknown
      | .disputed => fact source "Antragstellerrolle ist widersprüchlich eingegeben" .disputed)]

structure FosterTransferFacts where
  guardianAppointment : Appointment
  plannedTransfer : CareAppointment
  decisionAsOf : Tick
  request : CareRequest := {}
  fosterCareRelationshipVerified : Evidence := .unknown
  wardIsLivingWithFosterCarer : Evidence := .unknown
  livesWithFosterCarerForLongerTime : Evidence := .unknown
  personalBondAtBeginningOfPlacement : Evidence := .unknown
  guardianAssent : CareAssent := {}
  fosterCarerAssent : CareAssent := {}
  welfareServedByTransfer : Evidence := .unknown
  wardOpposes : Evidence := .unknown
  wardOppositionConsidered : Evidence := .unknown
  substantialImportanceToWard : Evidence := .unknown
  wardAgeAtApplication : Option Nat := none
  competing : ConcurrentCareOrders := {}
  deriving Repr

def fosterRelationshipGate (f : FosterTransferFacts) : Guard :=
  .all [fact fosterBondId "Die bezeichnete Person ist die Pflegeperson in genau diesem Pflegeverhältnis" f.fosterCareRelationshipVerified,
    .any [.all [fact fosterBondId "Der Mündel lebt bei dieser Pflegeperson" f.wardIsLivingWithFosterCarer,
        fact fosterBondId "Der Mündel lebt seit rechtlich längerer Zeit bei dieser Pflegeperson" f.livesWithFosterCarerForLongerTime],
      fact fosterBondId "Bei Begründung gerade dieses Pflegeverhältnisses bestand bereits eine persönliche Bindung"
        f.personalBondAtBeginningOfPlacement]]

def relevantOppositionConsidered (f : FosterTransferFacts) : Guard :=
  .any [absent takeOppositionIntoAccountId "Ein entgegenstehender Wille des Mündels liegt vor" f.wardOpposes,
    fact takeOppositionIntoAccountId "Der entgegenstehende Wille ist bei der konkreten Entscheidung rechtlich berücksichtigt"
      f.wardOppositionConsidered]

def fosterTransferOnAdultsApplication (f : FosterTransferFacts) : Guard :=
  let d := f.plannedTransfer
  .all [f.request.by d fosterConsentId f.decisionAsOf,
    match f.request.who with
    | .guardian => f.fosterCarerAssent.by d d.carer fosterConsentId "Pflegeperson stimmt dem konkreten Antrag des Vormunds zu" f.decisionAsOf
    | .fosterCarer => f.guardianAssent.by d d.guardian fosterConsentId "Vormund stimmt dem konkreten Antrag der Pflegeperson zu" f.decisionAsOf
    | .unknown => fact fosterConsentId "Rolle des gesetzlich benannten Antragstellers ist bestimmt" .unknown
    | .disputed => fact fosterConsentId "Keine eindeutige Antragstellerrolle aufgrund widersprüchlicher Angaben" .disputed
    | _ => .bottom]

def fosterWardMayRequest (f : FosterTransferFacts) : Guard :=
  .all [f.request.by f.plannedTransfer fosterWardApplicationId f.decisionAsOf,
    petitionerKind f.request (· == .ward) fosterWardApplicationId "Gesetzlich privilegierter Antrag stammt vom Mündel",
    ageAtLeast f.wardAgeAtApplication 14 fosterWardApplicationId "Mündel hat bei Antragstellung das vierzehnte Lebensjahr vollendet"]

def fosterTransferOnWardsApplication (f : FosterTransferFacts) : Guard :=
  .all [fosterWardMayRequest f,
    f.guardianAssent.by f.plannedTransfer f.plannedTransfer.guardian fosterBothConsentId
      "Vormund stimmt der durch den Mündel beantragten Übertragung zu" f.decisionAsOf,
    f.fosterCarerAssent.by f.plannedTransfer f.plannedTransfer.carer fosterBothConsentId
      "Pflegeperson stimmt der durch den Mündel beantragten Übertragung zu" f.decisionAsOf]

def fosterTransferRequirements (f : FosterTransferFacts) : Guard :=
  .all [caseIdentified f.plannedTransfer.case, matchGuardianTransfer f.guardianAppointment f.plannedTransfer,
    effectiveDefinitiveAppointment f.guardianAppointment f.decisionAsOf,
    f.plannedTransfer.kindIs .fosterCarer transferToFosterCarerId, specificCareMatter f.plannedTransfer.matter transferToFosterCarerId,
    fosterRelationshipGate f, .any [fosterTransferOnAdultsApplication f, fosterTransferOnWardsApplication f],
    fact fosterWelfareId "Übertragung gerade dieser Angelegenheit dient dem Wohl des Mündels" f.welfareServedByTransfer,
    relevantOppositionConsidered f, noConcurrentForFoster f.competing]

def fosterMatterMustBeJoint (f : FosterTransferFacts) : Guard :=
  .all [fosterTransferRequirements f, fact substantialJointId "Sorgeangelegenheit hat erhebliche Bedeutung für den Mündel"
    f.substantialImportanceToWard]

def fosterExerciseCorrect (f : FosterTransferFacts) : Guard :=
  match f.plannedTransfer.exercise with
  | .jointlyWithGuardian => .top
  | .alone => absent substantialJointId "Angelegenheit hat erhebliche Bedeutung für den Mündel" f.substantialImportanceToWard
  | .unknown => fact substantialJointId "Alleinige oder gemeinsame Wahrnehmung im gerichtlichen Beschluss ist bestimmt" .unknown
  | .disputed => fact substantialJointId "Umfang der Wahrnehmung ist widersprüchlich angegeben" .disputed

def fosterTransferOperative (f : FosterTransferFacts) (t : Tick) : Guard :=
  .all [fosterTransferRequirements f, fosterExerciseCorrect f,
    operativeCareAppointment f.plannedTransfer t transferToFosterCarerId,
    match f.plannedTransfer.issued.event.time with
    | some atTime => .check "Geprüfte Tatsachen gehören genau zum Zeitpunkt der gerichtlichen Übertragung" (atTime == f.decisionAsOf)
    | none => fact transferToFosterCarerId "Zeitpunkt gerichtlicher Übertragung ist bestimmt" .unknown]

inductive CancellationExtent where
  | wholeTransfer | part (scope : CareMatter) | unknown | disputed
  deriving Repr

structure CancellationFacts where
  transfer : CareAppointment
  decisionAsOf : Tick
  extent : CancellationExtent := .unknown
  partBelongsToOriginalScope : Evidence := .unknown
  request : CareRequest := {}
  completedAgeAtRequest : Option Nat := none
  importantReason : Evidence := .unknown
  priorTransferContraryToWelfare : Evidence := .unknown
  cancellationContraryToWelfare : Evidence := .unknown
  guardianAssent : CareAssent := {}
  carerAssent : CareAssent := {}
  courtCancellation : CaseAct := {}
  courtCancelsThisDecisionAndScope : Evidence := .unknown
  cancellationEffective : CaseAct := {}
  deriving Repr

def cancellationScope (f : CancellationFacts) : CareMatter :=
  match f.extent with
  | .wholeTransfer => f.transfer.matter | .part scope => scope | .unknown => .unknown | .disputed => .disputed

private def cancellationTarget (f : CancellationFacts) : CareAppointment :=
  { f.transfer with matter := cancellationScope f }

def appropriateCancellationTransfer (f : CancellationFacts) : Guard :=
  .all [operativeCareAppointment f.transfer f.decisionAsOf cancelContraryWelfareId,
    .any [f.transfer.kindIs .additionalWithVolunteer cancelContraryWelfareId,
      f.transfer.kindIs .fosterCarer fosterCancelId],
    specificCareMatter (cancellationScope f) cancelContraryWelfareId,
    match f.extent with
    | .part _ => fact cancelContraryWelfareId "Aufhebung betrifft einen Teil des bisherigen Übertragungsumfangs"
        f.partBelongsToOriginalScope
    | _ => .top]

def mustCancelWhenTransferContraryToWelfare (f : CancellationFacts) : Guard :=
  .all [appropriateCancellationTransfer f, fact cancelContraryWelfareId "Bestehende Übertragung widerspricht dem Kindeswohl"
    f.priorTransferContraryToWelfare]

def consentMayBeDispensedForImportantReason (f : CancellationFacts) : Guard :=
  .all [appropriateCancellationTransfer f,
    f.request.by (cancellationTarget f) waiveCancellationConsentsId f.decisionAsOf,
    (match f.request.who with
      | .guardian | .custodian | .fosterCarer => .top
      | .ward => ageAtLeast f.completedAgeAtRequest 14 cancelWardId "Mündel hat bei Antragstellung vierzehn Jahre vollendet"
      | .unknown | .disputed => fact waiveCancellationConsentsId "Zugeordnete zulässige Antragsrolle ist festgestellt" .unknown
      | .other => .bottom),
    fact waiveCancellationConsentsId "Ein wichtiger Grund für die Aufhebung ist rechtlich festgestellt" f.importantReason]

def mustCancelOnCarePartiesRequest (f : CancellationFacts) : Guard :=
  let d := cancellationTarget f
  .all [appropriateCancellationTransfer f, f.request.by d cancelCarePartiesId f.decisionAsOf,
    absent cancelCarePartiesId "Die Aufhebung widerspricht im konkreten Umfang dem Wohl des Mündels" f.cancellationContraryToWelfare,
    .any [(match f.request.who with
          | .guardian => f.carerAssent.by d d.carer cancelCarePartiesId "Pfleger stimmt dem konkreten Aufhebungsantrag des Vormunds zu" f.decisionAsOf
          | .custodian | .fosterCarer => f.guardianAssent.by d d.guardian cancelCarePartiesId "Vormund stimmt dem konkreten Aufhebungsantrag des Pflegers zu" f.decisionAsOf
          | .unknown | .disputed => fact cancelCarePartiesId "Beteiligter Antragsteller ist rechtlich bestimmt" .unknown
          | _ => .bottom),
      .all [petitionerKind f.request (fun who => who == .guardian || who == .custodian || who == .fosterCarer)
          cancelCarePartiesId "Aufhebungsantrag wird durch Vormund oder Pfleger gestellt",
        consentMayBeDispensedForImportantReason f]]]

def mustCancelOnWardsRequest (f : CancellationFacts) : Guard :=
  let d := cancellationTarget f
  .all [appropriateCancellationTransfer f, f.request.by d cancelWardId f.decisionAsOf,
    petitionerKind f.request (· == .ward) cancelWardId "Aufhebungsantrag stammt vom Mündel",
    ageAtLeast f.completedAgeAtRequest 14 cancelWardId "Mündel hat bei Antragstellung vierzehn Jahre vollendet",
    .any [.all [f.guardianAssent.by d d.guardian cancelWardId "Vormund hat dem Aufhebungsantrag des Mündels zugestimmt" f.decisionAsOf,
        f.carerAssent.by d d.carer cancelWardId "Pfleger hat dem Aufhebungsantrag des Mündels zugestimmt" f.decisionAsOf],
      consentMayBeDispensedForImportantReason f]]

def cancellationRequired (f : CancellationFacts) : Guard :=
  .any [mustCancelWhenTransferContraryToWelfare f, mustCancelOnCarePartiesRequest f, mustCancelOnWardsRequest f]

def cancellationEffectiveInThisScope (f : CancellationFacts) (t : Tick) : Guard :=
  let d := f.transfer
  .all [cancellationRequired f,
    f.courtCancellation.by d.case cancelContraryWelfareId "Das Gericht hat die Aufhebung für diese ganze oder einzelne Sorgeangelegenheit beschlossen" t,
    fact cancelContraryWelfareId "Aufhebung betrifft genau die bezeichnete Pflegschaft und ihren geprüften sachlichen Umfang"
      f.courtCancelsThisDecisionAndScope,
    match f.courtCancellation.event.time with
    | some atTime => .check "Gerichtlicher Aufhebungsbeschluss und geprüfter Entscheidungszeitpunkt sind identisch"
        (atTime == f.decisionAsOf)
    | none => fact cancelContraryWelfareId "Gerichtlicher Entscheidungszeitpunkt ist festgestellt" .unknown,
    f.cancellationEffective.by d.case cancelContraryWelfareId "Gerichtliche Aufhebung wurde im bezeichneten Umfang wirksam" t,
    timeOrder f.courtCancellation.event f.cancellationEffective.event cancelContraryWelfareId "Wirksamkeit der Aufhebung folgt ihrem gerichtlichen Ausspruch"]

inductive NominationStatus where
  | mustTransferToNominatedPerson | courtChooses | unknown | disputed
  deriving BEq, DecidableEq, Repr

structure SelectionFacts where
  case : WardCase
  candidate : Candidate
  nomination : NominationStatus := .unknown
  bestOverallForPersonAndProperty : Evidence := .unknown
  wardsWillConsidered : Evidence := .unknown
  familyRelationshipsConsidered : Evidence := .unknown
  personalAttachmentsConsidered : Evidence := .unknown
  religiousBackgroundConsidered : Evidence := .unknown
  culturalBackgroundConsidered : Evidence := .unknown
  actualOrPresumedParentsWillConsidered : Evidence := .unknown
  wardsLivingConditionsConsidered : Evidence := .unknown
  deriving Repr

def selectionByCourtRequired (f : SelectionFacts) : Guard :=
  .all [caseIdentified f.case,
    fact bestChoiceId "Für dieses Kind ist keine vorrangig zu übertragende Benennung nach § 1782 maßgeblich"
      (match f.nomination with
        | .courtChooses => .yes | .mustTransferToNominatedPerson => .no | .unknown => .unknown | .disputed => .disputed)]

def wardBackgroundFactorsConsidered (f : SelectionFacts) : Guard :=
  .all [fact wardFactorsId "Wille des Mündels wurde berücksichtigt" f.wardsWillConsidered,
    fact wardFactorsId "Familiäre Beziehungen des Mündels wurden berücksichtigt" f.familyRelationshipsConsidered,
    fact wardFactorsId "Persönliche Bindungen des Mündels wurden berücksichtigt" f.personalAttachmentsConsidered,
    fact wardFactorsId "Religiöses Bekenntnis des Mündels wurde berücksichtigt" f.religiousBackgroundConsidered,
    fact wardFactorsId "Kultureller Hintergrund des Mündels wurde berücksichtigt" f.culturalBackgroundConsidered]

def choosesBestSuitability (f : SelectionFacts) : Guard :=
  .all [selectionByCourtRequired f, regularCategory f.candidate,
    fact bestChoiceId "Weitere rechtliche Bestellungsgrenzen für diese Person nach den Anschlussnormen sind wirksam geprüft"
      f.candidate.otherRoleRestrictionsChecked,
    wardBackgroundFactorsConsidered f,
    fact parentsWillId "Wirklicher oder mutmaßlicher Wille der Eltern wurde rechtlich berücksichtigt"
      f.actualOrPresumedParentsWillConsidered,
    fact wardCircumstancesId "Lebensumstände des Mündels sind berücksichtigt" f.wardsLivingConditionsConsidered,
    fact bestChoiceId "Dieser Kandidat ist nach rechtlicher Gesamtwürdigung für Personen- und Vermögenssorge am besten geeignet"
      f.bestOverallForPersonAndProperty]

structure NaturalSuitability where
  case : WardCase
  candidate : Candidate
  requiredKnowledgeAndExperience : Evidence := .unknown
  requiredPersonalQualities : Evidence := .unknown
  suitablePersonalCircumstances : Evidence := .unknown
  suitableFinancialCircumstances : Evidence := .unknown
  ableToCooperate : Evidence := .unknown
  willingToCooperate : Evidence := .unknown
  enablesWelfareAppropriateGuardianship : Evidence := .unknown
  readyForVoluntaryGuardianship : Evidence := .unknown
  supplementalCustodian : Option CareAppointment := none
  additionalCustodianAppointedUnder1776 : Evidence := .unknown
  deriving Repr

private def personalSuitabilityScope (f : NaturalSuitability) (source : String) : Guard :=
  .all [caseIdentified f.case, candidateNamed f.candidate source,
    fact source "Bewertete Person ist eine natürliche Person" f.candidate.naturalPerson]

def knowledgeCriteriaMet (f : NaturalSuitability) : Guard :=
  .all [personalSuitabilityScope f knowledgeId,
    fact knowledgeId "Kenntnisse und Erfahrungen entsprechen der geprüften Aufgabe" f.requiredKnowledgeAndExperience]

def personalityCriteriaMet (f : NaturalSuitability) : Guard :=
  .all [personalSuitabilityScope f personalQualitiesId,
    fact personalQualitiesId "Persönliche Eigenschaften sind für die konkrete Vormundschaft geeignet" f.requiredPersonalQualities]

def personalAndFinancialCriteriaMet (f : NaturalSuitability) : Guard :=
  .all [personalSuitabilityScope f resourcesId,
    fact resourcesId "Persönliche Verhältnisse sind für die Vormundschaft geeignet" f.suitablePersonalCircumstances,
    fact resourcesId "Vermögenslage ist für die konkrete Vormundschaft geeignet" f.suitableFinancialCircumstances]

def cooperationCriteriaMet (f : NaturalSuitability) : Guard :=
  .all [personalSuitabilityScope f cooperationId,
    fact cooperationId "Person kann mit den an der Erziehung Beteiligten zusammenarbeiten" f.ableToCooperate,
    fact cooperationId "Person ist zu dieser Zusammenarbeit bereit" f.willingToCooperate]

def naturalPersonIsSuitable (f : NaturalSuitability) : Guard :=
  .all [knowledgeCriteriaMet f, personalityCriteriaMet f, personalAndFinancialCriteriaMet f, cooperationCriteriaMet f,
    fact suitableNaturalPersonId "Gesamtbeurteilung trägt eine dem Wohl gerade dieses Mündels entsprechende Vormundschaft"
      f.enablesWelfareAppropriateGuardianship]

def volunteerIsSuitableWithAdditionalCustodian (f : NaturalSuitability) : Guard :=
  .all [personalSuitabilityScope f suitableWithCustodianId, volunteerCategory f.candidate,
    match f.supplementalCustodian with
    | some d => .all [
        .check "Zusätzliche Pflegschaft gehört rechtlich genau zu Mündel, Verfahren und ehrenamtlichem Vormund"
          (d.case.ward == f.case.ward && d.case.docket == f.case.docket && d.guardian == f.candidate.id),
        d.kindIs .additionalWithVolunteer suitableWithCustodianId,
        specificCareMatter d.matter suitableWithCustodianId,
        d.issued.by d.case suitableWithCustodianId "Die gerichtliche Entscheidung über diese ergänzende Pflegschaft ist erlassen"
          f.case.asOf,
        fact suitableWithCustodianId "Die zusätzliche Bestellung für diese Angelegenheit erfüllt die Voraussetzungen des § 1776"
          f.additionalCustodianAppointedUnder1776,
        fact suitableWithCustodianId "Der Beschluss erfasst diese Personen und diesen ergänzenden Sorgeumfang"
          d.decisionHasThisCareScopeAndThesePersons]
    | none => fact suitableWithCustodianId "Zusätzliche Pflegschaft nach § 1776 ist fallbezogen bestimmt und rechtlich zugeordnet" .unknown]

structure GuardianPriority where
  volunteer : NaturalSuitability
  competing : Candidate
  candidatePoolSameWardAndDecision : Evidence := .unknown
  deriving Repr

def volunteerPriority (f : GuardianPriority) : Guard :=
  .all [volunteerCategory f.volunteer.candidate,
    fact volunteerPriorityId "Natürliche Person ist zur konkret geprüften ehrenamtlichen Vormundschaft bereit"
      f.volunteer.readyForVoluntaryGuardianship,
    .any [naturalPersonIsSuitable f.volunteer, volunteerIsSuitableWithAdditionalCustodian f.volunteer],
    .check "Der konkurrierende Kandidat und der ehrenamtliche Vormund sind verschieden"
      (!f.competing.id.isEmpty && f.competing.id != f.volunteer.candidate.id),
    fact volunteerPriorityId "Die Kandidaten stehen zur Bestellung für genau denselben Mündel und dieselbe Entscheidung zur Wahl"
      f.candidatePoolSameWardAndDecision,
    .any [professionalCategory f.competing, associationEmployeeCategory f.competing, youthOfficeCategory f.competing volunteerPriorityId]]

structure WorkloadFacts where
  case : WardCase
  candidate : Candidate
  intendedForThisAppointment : Evidence := .unknown
  knownGuardianships : Option Nat := none
  knownCustodianships : Option Nat := none
  numberAndScopeLegallyAssessed : Evidence := .unknown
  workloadActuallyConsidered : Evidence := .unknown
  disclosedToFamilyCourt : CaseAct := {}
  disclosedByThisCandidate : Evidence := .unknown
  deriving Repr

def workloadDutyScope (f : WorkloadFacts) : Guard :=
  .all [caseIdentified f.case, .any [professionalCategory f.candidate, associationEmployeeCategory f.candidate],
    fact caseloadConsiderationId "Genau diese beruflich tätige Person soll für den Mündel bestellt werden"
      f.intendedForThisAppointment]

def caseloadWasConsidered (f : WorkloadFacts) : Guard :=
  .all [workloadDutyScope f,
    match f.knownGuardianships, f.knownCustodianships with
    | some guardianships, some custodianships =>
      fact caseloadConsiderationId s!"Anzahl ({guardianships} Vormundschaften und {custodianships} Pflegschaften) und Umfang der bestehenden Aufgaben sind ermittelt"
        f.numberAndScopeLegallyAssessed
    | _, _ => fact caseloadConsiderationId "Anzahl und Umfang bestehender Aufgaben sind ermittelt" .unknown,
    fact caseloadConsiderationId "Gericht hat die berufliche Arbeitsbelastung bei dieser Bestellung tatsächlich berücksichtigt"
      f.workloadActuallyConsidered]

def caseloadDisclosureMade (f : WorkloadFacts) : Guard :=
  .all [workloadDutyScope f,
    f.disclosedToFamilyCourt.by f.case caseloadDisclosureId "Auskunft über die berufliche Arbeitsbelastung ging beim Familiengericht ein"
      f.case.asOf,
    fact caseloadDisclosureId "Auskunft stammt vom betroffenen beruflichen Vormund und betrifft seine bezeichneten Aufgaben"
      f.disclosedByThisCandidate]

structure InterimFacts where
  basis : GuardianshipNeed
  interim : Appointment
  inquiryIncompleteAtGuardianshipOrder : Evidence := .unknown
  temporaryObstacleToDefinitiveAppointment : Evidence := .unknown
  statutoryStart : CaseAct := {}
  statutoryStartDecision : String := ""
  deriving Repr

private def interimRefMatchesNeed (f : InterimFacts) : Guard :=
  .check "Bedarfsprüfung und vorläufiger Beschluss betreffen genau dasselbe Verfahren und Kind"
    (f.basis.case.docket == f.interim.case.docket && f.basis.case.ward == f.interim.case.ward)

def interimAppointmentRequired (f : InterimFacts) : Guard :=
  .all [interimRefMatchesNeed f, guardianshipRequired f.basis,
    .any [fact interimWhenSelectionPendingId "Erforderliche Auswahlermittlungen sind zum Zeitpunkt der Anordnung noch nicht abgeschlossen"
        f.inquiryIncompleteAtGuardianshipOrder,
      fact interimWhenSelectionPendingId "Ein vorübergehendes Hindernis steht der endgültigen Bestellung entgegen"
        f.temporaryObstacleToDefinitiveAppointment]]

def interimAppointmentActuallyEffective (f : InterimFacts) (t : Tick) : Guard :=
  .all [interimRefMatchesNeed f, effectiveInterimAppointment f.interim t]

structure LegalLimit where
  anchoredTo : Option Tick := none
  firstExcluded : Option Tick := none
  legallyDetermined : Evidence := .unknown
  deriving Repr

private def interimStatutoryClock (f : InterimFacts) (source : String) (t : Tick) : Guard :=
  .all [interimAppointmentActuallyEffective f t,
    f.statutoryStart.by f.interim.case source "Rechtlich für die Frist maßgeblicher Bestellungszeitpunkt des vorläufigen Vormunds ist belegt" t,
    (if f.statutoryStartDecision.isEmpty then fact source "Der Fristanlauf ist genau dem gerichtlichen Bestellungsbeschluss zugeordnet" .unknown
      else .check "Fristanlauf gehört zum gerichtlichen Bestellungsbeschluss dieses vorläufigen Vormunds"
        (f.statutoryStartDecision == f.interim.id)),
    timeOrder f.interim.pronounced.event f.statutoryStart.event source "Maßgeblicher Bestellungszeitpunkt liegt nicht vor dem Bestellungsbeschluss",
    timeOrder f.statutoryStart.event f.interim.notice.event source "Fristanlauf liegt nicht nach der wirksamen vorläufigen Bestellung"]

private def limitBelongsTo (b : LegalLimit) (start : Event) (source label : String) : Guard :=
  .all [fact source label b.legallyDetermined,
    match start.time, b.anchoredTo, b.firstExcluded with
    | some actualStart, some anchor, some endAt =>
      if actualStart == anchor && anchor < endAt then .top else
        fact source "Fristbeginn und Grenze sind der maßgeblichen Bestellung nicht widerspruchsfrei zugeordnet" .disputed
    | _, _, _ => fact source "Gesetzlicher Fristanlauf und erste ausgeschlossene Zeit sind rechtlich bestimmt" .unknown]

private def withinLimit (b : LegalLimit) (whenAct : Event) (source : String) : Guard :=
  match b.anchoredTo, b.firstExcluded, whenAct.time with
  | some fromAt, some excludedAt, some eventAt =>
    .check s!"Das Ereignis liegt ab t={fromAt} vor erster ausgeschlossener Markierung t={excludedAt}"
      (fromAt ≤ eventAt && eventAt < excludedAt)
  | _, _, _ => fact source "Ereignis, Fristbeginn und Grenze können rechtlich verglichen werden" .unknown

structure InterimDelegationFacts where
  interim : InterimFacts
  employee : String := ""
  delegatedByAssociation : String := ""
  isThisAssociationsEmployee : Evidence := .unknown
  employeeNotExcludedUnder1784 : Evidence := .unknown
  officeInForceAtDelegation : Evidence := .unknown
  delegation : CaseAct := {}
  communicatedEmployee : String := ""
  notifiedByAssociation : String := ""
  courtNotification : CaseAct := {}
  notifiedPromptly : Evidence := .unknown
  twoWeekBoundary : LegalLimit := {}
  deriving Repr

def associationDelegationOperative (f : InterimDelegationFacts) (t : Tick) : Guard :=
  let c := f.interim.interim.case
  .all [associationInterimCategory f.interim.interim.candidate,
    .check "Genau der vorläufig bestellte Vormundschaftsverein überträgt an den verschiedenen bezeichneten Mitarbeiter"
      (!f.employee.isEmpty && !f.delegatedByAssociation.isEmpty &&
        f.employee != f.delegatedByAssociation && f.delegatedByAssociation == f.interim.interim.candidate.id),
    fact interimDelegationId "Person ist Mitarbeiter genau dieses Vereins" f.isThisAssociationsEmployee,
    fact interimDelegationId "Bestellbarkeit nach dem entsprechend anwendbaren § 1784 ist für diesen Mitarbeiter rechtlich geprüft"
      f.employeeNotExcludedUnder1784,
    fact interimDelegationId "Das vorläufige Amt besteht zu diesem Übertragungszeitpunkt für genau dieses Mündel"
      f.officeInForceAtDelegation,
    f.delegation.by c interimDelegationId "Verein hat dem bezeichneten Mitarbeiter die Aufgaben des vorläufigen Vormunds übertragen" t,
    match f.delegation.event.time with
    | some atTime => interimAppointmentActuallyEffective f.interim atTime
    | none => fact interimDelegationId "Zeitpunkt der konkret zugeordneten Delegation ist festgestellt" .unknown]

def associationOwesInterimDelegation (f : InterimDelegationFacts) (t : Tick) : Guard :=
  .all [associationInterimCategory f.interim.interim.candidate, interimAppointmentActuallyEffective f.interim t]

def associationOwesInterimNotice (f : InterimDelegationFacts) (t : Tick) : Guard :=
  associationOwesInterimDelegation f t

def associationCourtNotificationTimely (f : InterimDelegationFacts) (t : Tick) : Guard :=
  let source := interimNoticeId
  .all [associationDelegationOperative f t, interimStatutoryClock f.interim source t,
    .check "Mitteilung nennt gerade den eingesetzten Mitarbeiter und stammt vom bestellten Verein"
      (f.communicatedEmployee == f.employee && f.notifiedByAssociation == f.delegatedByAssociation),
    f.courtNotification.by f.interim.interim.case source "Verein hat dem Familiengericht den eingesetzten Mitarbeiter mitgeteilt" t,
    timeOrder f.delegation.event f.courtNotification.event source "Gerichtliche Mitteilung folgt der vereinsinternen Aufgabenübertragung",
    fact source "Mitteilung an das Gericht erfolgte alsbald" f.notifiedPromptly,
    limitBelongsTo f.twoWeekBoundary f.interim.statutoryStart.event source "Zweiwochengrenze wurde rechtlich bestimmt",
    withinLimit f.twoWeekBoundary f.courtNotification.event source]

structure ExtensionFacts where
  order : CaseAct := {}
  appliesToThisInterimAppointment : Evidence := .unknown
  participantsWereHeard : CaseAct := {}
  allRequiredParticipantsHeard : Evidence := .unknown
  selectionInquiryStarted : CaseAct := {}
  suitableGuardianCouldNotYetBeAppointed : Evidence := .unknown
  deadlineCanBeExtendedAfterExpiry : Evidence := .unknown
  legallyWithinThreeAdditionalMonths : Evidence := .unknown
  extendedBoundary : LegalLimit := {}
  deriving Repr

structure TransitionFacts where
  interim : InterimFacts
  final : Appointment
  intendedFinalCandidate : Candidate := {}
  intendedCandidateToThisEnd : Evidence := .unknown
  originalThreeMonthBoundary : LegalLimit := {}
  extension : ExtensionFacts := {}
  finalStatutoryTime : CaseAct := {}
  finalStatutoryTimeDecision : String := ""
  finalAppointmentPrompt : Evidence := .unknown
  finalAppointmentHistoryComplete : Evidence := .unknown
  deriving Repr

private def transitionConcernsSameWard (f : TransitionFacts) : Guard :=
  .check "Vorläufige und endgültige Bestellung betreffen genau dasselbe Verfahren und Kind"
    (f.interim.interim.case.docket == f.final.case.docket &&
      f.interim.interim.case.ward == f.final.case.ward)

private def sameTransitionCases (f : TransitionFacts) : Guard :=
  .all [transitionConcernsSameWard f,
    .check "Vorläufige und endgültige Bestellung sind unterschiedliche Entscheidungen"
      (!f.final.id.isEmpty && f.final.id != f.interim.interim.id)]

def finalAppointmentRequiredAfterInterim (f : TransitionFacts) (t : Tick) : Guard :=
  interimAppointmentActuallyEffective f.interim t

def extendedDeadlineValid (f : TransitionFacts) (t : Tick) : Guard :=
  let s := f.interim.statutoryStart.event
  let c := f.interim.interim.case
  let d := f.extension
  let source := extendAppointmentPeriodId
  .all [interimStatutoryClock f.interim source t,
    d.order.by c source "Gerichtlicher Beschluss hat die Bestellungsfrist verlängert" t,
    fact source "Fristverlängerung betrifft genau diese vorläufige Bestellung und noch ausstehende Regelbestellung"
      d.appliesToThisInterimAppointment,
    d.participantsWereHeard.by c source "Die Beteiligten wurden zur Verlängerung gehört" t,
    fact source "Die für die Verlängerung erforderlichen Beteiligten sind gehört" d.allRequiredParticipantsHeard,
    timeOrder d.participantsWereHeard.event d.order.event source "Gerichtlicher Beschluss folgt der Anhörung" true,
    d.selectionInquiryStarted.by c source "Gerichtliche Ermittlungen zur Eignung waren eingeleitet" t,
    timeOrder d.selectionInquiryStarted.event d.order.event source "Gerichtliche Ermittlungen wurden vor der Verlängerungsentscheidung eingeleitet" true,
    fact source "Trotz eingeleiteter Ermittlungen konnte der am besten geeignete Vormund noch nicht bestellt werden"
      d.suitableGuardianCouldNotYetBeAppointed,
    limitBelongsTo f.originalThreeMonthBoundary s source "Ursprüngliche Dreimonatsgrenze wurde rechtlich bestimmt",
    .any [withinLimit f.originalThreeMonthBoundary d.order.event source,
      .all [timeOrder s d.order.event source "Anordnung der Verlängerung liegt nach Beginn der ursprünglichen Frist",
        fact source "Rechtliche Möglichkeit dieser Verlängerung nach Fristablauf ist festgestellt"
          d.deadlineCanBeExtendedAfterExpiry]],
    limitBelongsTo d.extendedBoundary s source "Die verlängerte Fristgrenze ist auf dieselbe vorläufige Bestellung bezogen",
    fact source "Zusätzliche Zeit beträgt rechtlich höchstens weitere drei Monate" d.legallyWithinThreeAdditionalMonths,
    (match d.order.event.time with
      | some atTime =>
        if (sameTransitionCases f).established && (effectiveDefinitiveAppointment f.final atTime).established then
          fact source "Die behauptete Verlängerung liegt nach bereits wirksam gewordener endgültiger Bestellung" .disputed
        else .top
      | none => fact source "Datum der Verlängerungsentscheidung ist bestimmt" .unknown),
    match f.originalThreeMonthBoundary.firstExcluded, d.extendedBoundary.firstExcluded with
    | some first, some extended => .check "Verlängerung setzt eine spätere Fristgrenze" (first < extended)
    | _, _ => fact source "Ursprüngliche und verlängerte Grenze sind bestimmt" .unknown]

private def withinOriginalFinalDeadline (f : TransitionFacts) (t : Tick) : Guard :=
  .all [interimStatutoryClock f.interim promptFinalId t,
    limitBelongsTo f.originalThreeMonthBoundary f.interim.statutoryStart.event promptFinalId
      "Ursprüngliche Dreimonatsgrenze ab vorläufiger Bestellung wurde rechtlich bestimmt",
    withinLimit f.originalThreeMonthBoundary f.finalStatutoryTime.event promptFinalId]

private def finalStatutoryClock (f : TransitionFacts) (t : Tick) : Guard :=
  .all [f.finalStatutoryTime.by f.final.case promptFinalId "Rechtlich maßgeblicher Zeitpunkt der endgültigen Bestellung ist belegt" t,
    (if f.finalStatutoryTimeDecision.isEmpty then fact promptFinalId "Fristrelevanter Vorgang ist dem endgültigen Beschluss zugeordnet" .unknown
      else .check "Der für die Frist beurteilte Vorgang gehört genau zum endgültigen Bestellungsbeschluss"
        (f.finalStatutoryTimeDecision == f.final.id)),
    timeOrder f.final.pronounced.event f.finalStatutoryTime.event promptFinalId
      "Maßgebliche endgültige Bestellung liegt frühestens beim Erlass ihres Beschlusses",
    match definitiveEffectTime f.final with
    | some actualAt => timeOrder f.finalStatutoryTime.event (Event.known actualAt) promptFinalId
        "Fristrelevanter Zeitpunkt liegt nicht nach der wirksam gewordenen endgültigen Bestellung"
    | none => fact promptFinalId "Wirksamkeitszeitpunkt der endgültigen Bestellung ist bekannt" .unknown]

def finalAppointmentIsTimely (f : TransitionFacts) (t : Tick) : Guard :=
  .all [sameTransitionCases f, effectiveDefinitiveAppointment f.final t, finalStatutoryClock f t,
    fact promptFinalId "Reguläre Bestellung erfolgte alsbald" f.finalAppointmentPrompt,
    .any [withinOriginalFinalDeadline f t, .all [extendedDeadlineValid f t,
      withinLimit f.extension.extendedBoundary f.finalStatutoryTime.event extendAppointmentPeriodId]]]

def formalFinalAppointmentRequiredForInstitutionalCandidate (f : TransitionFacts) (t : Tick) : Guard :=
  let prior := f.interim.interim
  let final := f.intendedFinalCandidate
  .all [caseIdentified prior.case, orderClass prior .interim noAutomaticPromotionId
      "Die vorangegangene Auswahl betrifft die vorläufige Vormundschaft",
    interimCategory prior.candidate,
    prior.pronounced.by prior.case noAutomaticPromotionId "Gericht hat die bezeichnete Stelle zuvor für dieses Kind vorläufig ausgewählt" t,
    fact noAutomaticPromotionId "Der gerichtliche Auswahlbeschluss erfasst genau diese Stelle und dieses Kind"
      prior.legallyIssuedInThisFormAndScope,
    fact noAutomaticPromotionId "Bezeichneter endgültiger Kandidat soll für genau dieses Kind und Verfahren eingesetzt werden"
      f.intendedCandidateToThisEnd,
    .any [youthOfficeCategory final youthOfficeId, associationEmployeeCategory final]]

def interimOfficeEnded (f : TransitionFacts) (t : Tick) : Guard :=
  .all [sameTransitionCases f, interimAppointmentActuallyEffective f.interim t,
    effectiveDefinitiveAppointment f.final t,
    match f.interim.interim.notice.event.time, definitiveEffectTime f.final with
    | some preliminaryAt, some regularAt =>
      timeOrder (Event.known preliminaryAt) (Event.known regularAt) endInterimId
        "Reguläre Bestellung wird nach Wirksamwerden der vorläufigen Bestellung wirksam" true
    | _, _ => fact endInterimId "Wirksamkeitszeitpunkte beider zugeordneten Bestellungen sind festgestellt" .unknown]

def interimOfficeStillContinues (f : TransitionFacts) (t : Tick) : Guard :=
  .all [interimAppointmentActuallyEffective f.interim t, transitionConcernsSameWard f,
    fact endInterimId "Die Akte zum Zeitpunkt der möglichen endgültigen Bestellung für dieses Kind ist vollständig"
      f.finalAppointmentHistoryComplete,
    match f.final.pronounced.event.occurred with
    | .no => .top
    | _ => .all [sameTransitionCases f, .deny (interimOfficeEnded f t)]]

private def branch (subject id : String) (sources : List String) (outcome : String) (guard : Guard)
    (eventAt : Option Tick := none) : Branch String := { id, sources, subject, outcome, guard, eventAt }

def needBranches (f : GuardianshipNeed) : List (Branch String) :=
  [branch f.case.ward "court-must-order-guardianship-and-appoint" [mandateId]
      "Das Familiengericht hat Vormundschaft anzuordnen und für dieses minderjährige Kind einen Vormund zu bestellen."
      (guardianshipRequired f),
    branch f.case.ward "no-parental-custody-grounds-guardianship" [noParentalCareId]
      "Fehlende elterliche Sorge trägt die Vormundschaft für dieses minderjährige Kind."
      (.all [guardianshipRequired f, absent noParentalCareId "Elterliche Sorge besteht" f.parentalCustodyExists]),
    branch f.case.ward "general-parental-representation-unavailable" [noParentsRepresentId]
      "Allgemeine gesetzliche Vertretung durch die Eltern fehlt sowohl in Personen- als auch in Vermögensangelegenheiten."
      (.all [guardianshipRequired f, parentsLackGeneralRepresentation f]),
    branch f.case.ward "undeterminable-family-status-grounds-guardianship" [statusUnavailableId]
      "Der rechtlich nicht ermittelbare Familienstand trägt die Vormundschaft."
      (.all [guardianshipRequired f, fact statusUnavailableId "Familienstand ist rechtlich maßgeblich nicht ermittelbar"
        f.familyStatusUndeterminable]),
    branch f.case.ward "prenatal-guardianship-order-possible" [prenatalId]
      "Bei dem belegt zu erwartenden Bedarf ab Geburt kann das Gericht schon vorher Vormundschaft anordnen und bestellen."
      (guardianshipCanBeArrangedBeforeBirth f)]

def appointmentBranches (f : Appointment) (t : Tick) : List (Branch String) :=
  [branch f.candidate.id "appointment-effectively-made-as-regular" [mandateId]
      "Der bezeichnete gerichtliche Bestellungsbeschluss hat die reguläre Vormundschaft für genau dieses Kind wirksam begründet."
      (effectiveRegularAppointment f t) f.notice.event.time,
    branch f.candidate.id "prenatal-appointment-effective-at-this-childs-birth" [birthEffectId]
      "Die vorgeburtliche Bestellung ist mit der Geburt dieses Kindes wirksam geworden."
      (effectivePrenatalAppointment f t) f.birthOfThisWard.event.time,
    branch f.candidate.id "interim-appointment-effective" [interimWhenSelectionPendingId]
      "Die gerichtliche vorläufige Bestellung der bezeichneten Stelle ist wirksam geworden."
      (effectiveInterimAppointment f t) f.notice.event.time]

def candidateBranches (f : Candidate) : List (Branch String) :=
  [branch f.id "voluntary-natural-person-category" [volunteerId]
      "Die Person gehört zur gesetzlichen Bestellungsgruppe der ehrenamtlichen natürlichen Personen."
      (volunteerCategory f),
    branch f.id "self-employed-professional-category" [professionalId]
      "Die Person gehört zur Bestellungsgruppe der beruflich selbständig tätigen Vormünder."
      (professionalCategory f),
    branch f.id "recognized-association-employee-category" [associationEmployeeId]
      "Der innerhalb des anerkannten Vereins entsprechend eingesetzte Mitarbeiter ist gesetzlich vorgesehener Vereinsvormund."
      (associationEmployeeCategory f),
    branch f.id "competent-youth-office-final-category" [youthOfficeId]
      "Das zuständige Jugendamt zählt zu den für die reguläre Vormundschaft bestellbaren Stellen."
      (youthOfficeCategory f youthOfficeId),
    branch f.id "recognized-association-interim-category" [interimAssociationId]
      "Der anerkannte Verein selbst zählt zu den vorläufig bestellbaren Stellen."
      (associationInterimCategory f),
    branch f.id "competent-youth-office-interim-category" [interimYouthOfficeId]
      "Das zuständige Jugendamt zählt zu den vorläufig bestellbaren Stellen."
      (youthOfficeCategory f interimYouthOfficeId)]

def siblingChoiceBranches (f : SiblingChoiceFacts) : List (Branch String) :=
  [branch f.case.ward "same-guardian-for-siblings-ordinary-rule" [siblingGroupId]
      "Für die bezeichneten Geschwister soll ein gemeinsamer Vormund bestellt werden."
      (ordinarySiblingAppointmentPreference f),
    branch f.case.ward "special-reasons-permit-separate-sibling-appointments" [siblingExceptionId]
      "Besondere Gründe tragen die Bestellung jeweils eines Vormunds für einzelne Geschwister."
      (canSeparateSiblingAppointments f)]

def volunteerTransferBranches (f : VolunteerTransferFacts) (t : Tick) : List (Branch String) :=
  let d := f.plannedTransfer
  [branch d.carer "additional-appointment-possible-at-volunteers-appointment" [extraCustodianAtStartId]
      "Bei Bestellung des ehrenamtlichen Vormunds ist die Übertragung der bezeichneten Einzelangelegenheit mit dessen Einverständnis möglich."
      (additionalCustodianCanBeAppointedWithGuardian f),
    branch d.carer "additional-appointment-possible-later" [extraCustodianLaterId]
      "Nach wirksamer Vormundschaft kann mit der zugeordneten Zustimmung eine ergänzende Pflegschaft übertragen werden."
      (additionalCustodianCanBeAppointedLater f),
    branch d.carer "no-additional-custodian-alongside-prohibited-type" [noConcurrentCustodianId]
      "Die konkret belegte andere Pflegschaft desselben Kindes sperrt neben ihr eine zusätzliche Pflegschaft nach § 1776."
      (.all [caseIdentified d.case, .deny (noConcurrentForVolunteer f.competing)]),
    branch d.carer "effective-additional-custodianship-with-corresponding-rules" [correspondingCustodyId]
      "Für die rechtswirksam bestellte ergänzende Pflegschaft gelten die Minderjährigenpflegschaftsvorschriften im Übrigen entsprechend."
      (additionalTransferOperative f t) d.legallyEffective.event.time]

def fosterTransferBranches (f : FosterTransferFacts) (t : Tick) : List (Branch String) :=
  let d := f.plannedTransfer
  [branch d.carer "foster-placement-duration-or-initial-bond-established" [fosterBondId]
      "Längeres Zusammenleben oder persönliche Bindung schon bei Begründung des Pflegeverhältnisses sind belegt."
      (fosterRelationshipGate f),
    branch d.carer "foster-transfer-on-adult-request-with-other-assent" [fosterConsentId]
      "Vormund oder Pflegeperson hat den Antrag gestellt und der jeweils andere hat zugestimmt."
      (fosterTransferOnAdultsApplication f),
    branch d.case.ward "ward-of-fourteen-can-request-foster-transfer" [fosterWardApplicationId]
      "Der vierzehnjährige oder ältere Mündel hat den bezeichneten Übertragungsantrag selbst gestellt."
      (fosterWardMayRequest f),
    branch d.case.ward "ward-request-has-both-assents" [fosterBothConsentId]
      "Vormund und Pflegeperson stimmen gerade dem Antrag des ausreichend alten Mündels zu."
      (fosterTransferOnWardsApplication f),
    branch d.case.ward "transfer-of-this-foster-matter-serves-welfare" [fosterWelfareId]
      "Gerade die Übertragung der bezeichneten Angelegenheit dient dem Wohl des Mündels."
      (fact fosterWelfareId "Die fallbezogene Beurteilung zum Kindeswohl wurde in diesem Umfang bejaht" f.welfareServedByTransfer),
    branch d.case.ward "opposing-will-was-considered" [takeOppositionIntoAccountId]
      "Der entgegenstehende Wille des Mündels wurde in dieser Übertragungsprüfung berücksichtigt."
      (.all [fact takeOppositionIntoAccountId "Mündel widerspricht der Übertragung" f.wardOpposes,
        fact takeOppositionIntoAccountId "Widerspruch ist in die Entscheidung einbezogen" f.wardOppositionConsidered]),
    branch d.carer "court-must-transfer-qualified-care-scope-to-foster-carer" [transferToFosterCarerId]
      "Bei den belegten Voraussetzungen überträgt das Gericht die bestimmte Sorgeangelegenheit auf die Pflegeperson als Pfleger."
      (fosterTransferRequirements f),
    branch d.carer "substantial-matter-must-be-exercised-jointly" [substantialJointId]
      "Die Angelegenheit von erheblicher Bedeutung ist nur zur gemeinsamen Wahrnehmung mit dem Vormund zu übertragen."
      (fosterMatterMustBeJoint f),
    branch d.carer "other-custodian-excludes-foster-appointment" [fosterConcurrencyId]
      "Die belegte gleichzeitige Pflegschaft desselben Kindes nach § 1809 oder § 1776 sperrt diese Bestellung der Pflegeperson."
      (.all [caseIdentified d.case, .deny (noConcurrentForFoster f.competing)]),
    branch d.carer "appointed-foster-custodian-corresponding-general-rules" [fosterCorrespondingId]
      "Die Übertragung auf die Pflegeperson ist im gesetzlich vorgesehenen Umfang wirksam. Die Minderjährigenpflegschaftsvorschriften gelten im Übrigen entsprechend."
      (fosterTransferOperative f t) d.legallyEffective.event.time]

def cancellationBranches (f : CancellationFacts) (t : Tick) : List (Branch String) :=
  let d := f.transfer
  let subject := d.case.ward ++ " · " ++ (cancellationScope f).description
  [branch subject "cancellation-required-when-transfer-contrary-to-welfare" [cancelContraryWelfareId]
      "Die bestehende Übertragung ist im bezeichneten Umfang aufzuheben, weil sie dem Wohl des Mündels widerspricht."
      (mustCancelWhenTransferContraryToWelfare f),
    branch subject "cancellation-required-on-request-of-care-party" [cancelCarePartiesId]
      "Es besteht die Pflicht zur Aufhebung auf Antrag des Vormunds oder Pflegers im konkret geprüften Sorgeumfang."
      (mustCancelOnCarePartiesRequest f),
    branch subject "cancellation-required-on-request-of-fourteen-year-old-ward" [cancelWardId]
      "Der Antrag des mindestens vierzehnjährigen Mündels trägt im geprüften Zweig die Pflicht zur Aufhebung."
      (mustCancelOnWardsRequest f),
    branch subject "important-ground-waives-required-assent" [waiveCancellationConsentsId]
      "Wichtiger Grund lässt die Zustimmung in den gesetzlich bezeichneten Antragszweigen entbehrlich werden."
      (consentMayBeDispensedForImportantReason f),
    branch subject "corresponding-foster-custodianship-cancellation" [fosterCancelId]
      "Für die Pflegschaft der Pflegeperson greift die entsprechende Aufhebungsregel des § 1776 Absatz 2."
      (.all [d.kindIs .fosterCarer fosterCancelId, cancellationRequired f]),
    branch subject "cancellation-effectively-ordered-for-verified-scope" [cancellationExtentId]
      "Der dem ursprünglichen Übertragungsbeschluss zugeordnete gerichtliche Aufhebungsbeschluss ist im geprüften Umfang wirksam."
      (cancellationEffectiveInThisScope f t) f.cancellationEffective.event.time]

def selectionBranches (f : SelectionFacts) : List (Branch String) :=
  [branch f.candidate.id "court-must-select-if-no-binding-nomination" [bestChoiceId]
      "Mangels vorrangig zu übertragender Benennung obliegt dem Gericht die Auswahl."
      (selectionByCourtRequired f),
    branch f.candidate.id "ward-will-and-background-weighed" [wardFactorsId]
      "Wille, familiäre Beziehungen, persönliche Bindungen, religiöses Bekenntnis und kultureller Hintergrund wurden bei der Auswahl berücksichtigt."
      (.all [selectionByCourtRequired f, wardBackgroundFactorsConsidered f]),
    branch f.candidate.id "parents-actual-or-presumed-will-weighed" [parentsWillId]
      "Der tatsächliche oder mutmaßliche Elternwille ist in der Auswahl berücksichtigt."
      (.all [selectionByCourtRequired f,
        fact parentsWillId "Gericht hat den einschlägigen Elternwillen berücksichtigt" f.actualOrPresumedParentsWillConsidered]),
    branch f.candidate.id "wards-living-conditions-weighed" [wardCircumstancesId]
      "Die Lebensumstände sind in der Auswahl berücksichtigt."
      (.all [selectionByCourtRequired f,
        fact wardCircumstancesId "Gericht hat Lebensumstände des Mündels berücksichtigt" f.wardsLivingConditionsConsidered]),
    branch f.candidate.id "court-selects-overall-most-suitable-guardian" [bestChoiceId]
      "Die fallbezogene Gesamtwürdigung bestätigt die beste Eignung des bezeichneten Kandidaten für Personen- und Vermögenssorge."
      (choosesBestSuitability f)]

def suitabilityBranches (f : NaturalSuitability) : List (Branch String) :=
  [branch f.candidate.id "guardian-knowledge-and-experience-considered" [knowledgeId]
      "Kenntnisse und Erfahrungen entsprechen der geprüften Aufgabe." (knowledgeCriteriaMet f),
    branch f.candidate.id "guardian-personal-qualities-considered" [personalQualitiesId]
      "Persönliche Eigenschaften sind für diese Vormundschaft geeignet." (personalityCriteriaMet f),
    branch f.candidate.id "guardian-personal-and-financial-situation-considered" [resourcesId]
      "Persönliche Verhältnisse und Vermögenslage tragen die Fallbeurteilung." (personalAndFinancialCriteriaMet f),
    branch f.candidate.id "guardian-cooperation-ability-and-willingness" [cooperationId]
      "Fähigkeit und Bereitschaft zur Zusammenarbeit mit den Erziehungsbeteiligten sind belegt." (cooperationCriteriaMet f),
    branch f.candidate.id "natural-person-qualified-overall" [suitableNaturalPersonId]
      "Die natürliche Person ist nach der Gesamtbeurteilung für die dem Kindeswohl entsprechende Vormundschaft geeignet." (naturalPersonIsSuitable f),
    branch f.candidate.id "volunteer-suitable-with-exact-supplemental-custodian" [suitableWithCustodianId]
      "Mit der zugleich oder bereits beschlossenen gesetzlichen Ergänzungspflegschaft ist von der Eignung der ehrenamtlichen Person auszugehen."
      (volunteerIsSuitableWithAdditionalCustodian f)]

def workloadBranches (f : WorkloadFacts) : List (Branch String) :=
  [branch f.candidate.id "professional-guardian-workload-must-be-considered" [caseloadConsiderationId]
      "Bei der beabsichtigten beruflichen Bestellung sind Arbeitsbelastung, Anzahl und Umfang bestehender Aufgaben zu berücksichtigen."
      (workloadDutyScope f),
    branch f.candidate.id "workload-actually-considered" [caseloadConsiderationId]
      "Die konkrete berufliche Arbeitsbelastung wurde bei der Auswahl berücksichtigt." (caseloadWasConsidered f),
    branch f.candidate.id "professional-guardian-owes-workload-disclosure" [caseloadDisclosureId]
      "Die berufliche Person ist gegenüber dem Familiengericht im bezeichneten Fall zur Auskunft verpflichtet."
      (workloadDutyScope f),
    branch f.candidate.id "workload-disclosed-by-professional" [caseloadDisclosureId]
      "Die rechtlich zugeordnete Auskunft dieser Person ist beim Familiengericht eingegangen."
      (caseloadDisclosureMade f) f.disclosedToFamilyCourt.event.time]

def interimDelegationBranches (f : InterimDelegationFacts) (t : Tick) : List (Branch String) :=
  [branch f.interim.interim.candidate.id "association-owes-delegation-to-employee" [interimDelegationId]
      "Der vorläufig bestellte Vormundschaftsverein hat die Aufgaben auf zulässige eigene Mitarbeiter zu übertragen."
      (associationOwesInterimDelegation f t),
    branch f.employee "association-assigns-interim-tasks-to-employee" [interimDelegationId]
      "Die Aufgaben des vorläufigen Vormunds sind durch den hierfür bestellten Vormundschaftsverein auf den bezeichneten zulässigen Mitarbeiter übertragen."
      (associationDelegationOperative f t) f.delegation.event.time,
    branch f.interim.interim.candidate.id "association-owes-court-notification-of-employee" [interimNoticeId]
      "Der bestellte Verein hat dem Familiengericht den eingesetzten Mitarbeiter alsbald und spätestens binnen zwei Wochen mitzuteilen."
      (associationOwesInterimNotice f t),
    branch f.employee "interim-association-notified-court-timely" [interimNoticeId]
      "Mitteilung über die konkret zugeordnete Delegation ging alsbald und innerhalb der rechtlich bestimmten Zweiwochengrenze ein."
      (associationCourtNotificationTimely f t) f.courtNotification.event.time]

def transitionBranches (f : TransitionFacts) (t : Tick) : List (Branch String) :=
  let ward := f.interim.interim.case.ward
  [branch ward "court-must-appoint-interim-guardian" [interimWhenSelectionPendingId]
      "Das Gericht muss bei noch laufender Auswahl oder einem vorübergehenden Hindernis einen vorläufigen Vormund bestellen."
      (interimAppointmentRequired f.interim),
    branch ward "definitive-guardian-appointment-owed-promptly-within-limit" [promptFinalId]
      "Mit der vorläufigen Bestellung ist die anschließende endgültige Bestellung alsbald und höchstens binnen der gesetzlichen Frist geschuldet."
      (finalAppointmentRequiredAfterInterim f t) f.interim.statutoryStart.event.time,
    branch ward "authorized-extension-of-final-appointment-period" [extendAppointmentPeriodId]
      "Die Verlängerung der Frist ist nach Anhörung, eingeleiteter Ermittlung und belegt fehlender Möglichkeit der rechtzeitigen geeigneten Bestellung wirksam beschlossen."
      (extendedDeadlineValid f t) f.extension.order.event.time,
    branch ward "definitive-appointment-was-timely-and-prompt" [promptFinalId, extendAppointmentPeriodId]
      "Die endgültige Bestellung erfolgte alsbald und liegt innerhalb der berechneten ursprünglichen oder wirksam verlängerten Frist."
      (finalAppointmentIsTimely f t) f.finalStatutoryTime.event.time,
    branch ward "prior-institution-does-not-become-definitive-automatically" [noAutomaticPromotionId]
      "Nach vorläufiger Auswahl von Jugendamt oder Verein bedarf es für das Jugendamt oder den Vereinsmitarbeiter einer eigenen endgültigen Bestellung."
      (formalFinalAppointmentRequiredForInstitutionalCandidate f t),
    branch ward "interim-office-ends-with-effective-definitive-appointment" [endInterimId]
      "Mit wirksamer endgültiger Bestellung für genau dieses Kind und Verfahren endet das vorläufige Amt."
      (interimOfficeEnded f t) (definitiveEffectTime f.final),
    branch ward "interim-office-proven-to-continue-awaiting-final" [endInterimId]
      "Die vorläufige Vormundschaft dauert im geprüften Zeitraum fort. Eine wirksame endgültige Bestellung ist noch nicht eingetreten."
      (interimOfficeStillContinues f t)]

private def ward : WardCase := ⟨"Fam-038", "K", 60⟩
private def caseAct (t : Tick) : CaseAct := ⟨ward.docket, ward.ward, Event.known t, .yes⟩
private def absentAct : CaseAct := ⟨ward.docket, ward.ward, { occurred := .no }, .no⟩
private def boundary (starts firstExcluded : Tick) : LegalLimit := ⟨some starts, some firstExcluded, .yes⟩

private def need : GuardianshipNeed := {
  case := ward, bornMinor := .yes, parentalCustodyExists := .no,
  familyStatusUndeterminable := .no, priorToBirthAtReview := .no }

private def beforeBirth : GuardianshipNeed := {
  need with bornMinor := .no, parentalCustodyExists := .unknown, priorToBirthAtReview := .yes, guardianshipExpectedAtBirth := .yes }

private def volunteer : Candidate := {
  id := "V", kind := .volunteer, naturalPerson := .yes, actingVoluntarily := .yes, otherRoleRestrictionsChecked := .yes }

private def professional : Candidate := {
  id := "P", kind := .selfEmployed, naturalPerson := .yes, selfEmployedProfessional := .yes, otherRoleRestrictionsChecked := .yes }

private def staff : Candidate := {
  id := "M", kind := .associationEmployee, naturalPerson := .yes, associatedOrganization := "Verein",
  recognizedBySupraLocalYouthAuthority := .yes, isEmployeeOfThisOrganization := .yes,
  worksExclusivelyOrPartlyAsGuardian := .yes, otherRoleRestrictionsChecked := .yes }

private def agency : Candidate := { id := "Jugendamt A", kind := .youthOffice, competentYouthOffice := .yes }
private def association : Candidate := { id := "Verein", kind := .recognizedAssociation, recognizedBySupraLocalYouthAuthority := .yes }

private def standardAppointment (c : Candidate) (id : String) (kind : OrderKind) (issued announced : Tick) : Appointment := {
  case := ward, candidate := c, id, kind, pronounced := caseAct issued, legallyIssuedInThisFormAndScope := .yes,
  notificationMode := .announcementToGuardian, notice := caseAct announced, noticeConcernsThisDecision := .yes,
  noticeDecision := id, noticeRecipient := c.id }

private def volunteerAppointment := standardAppointment volunteer "V-1" .regular 20 22

private def prenatalAppointment : Appointment :=
  { standardAppointment volunteer "V-prenatal" .prenatal 20 22 with birthOfThisWard := caseAct 30 }

private def immediate : Appointment := {
  volunteerAppointment with
  notificationMode := .immediateToWard, notice := caseAct 21, noticeRecipient := ward.ward,
  separatelyOrderedImmediateEffect := .yes, ordinaryAnnouncementImpossible := .no, urgencyForImmediateEffect := .yes }

private def spouses : JointGuardiansFacts :=
  ⟨ward, volunteer, { volunteer with id := "E" }, .yes, .yes⟩

private def siblings : SiblingChoiceFacts := ⟨ward, ["K", "G"], .yes, .no⟩

private def scholarship := CareMatter.category "Schulangelegenheiten"
private def changeSchool := CareMatter.individual "Schulwechsel"

private def orderCare (id : String) (kind : CareAppointmentKind) (issued effectiveAt : Tick) : CareAppointment := {
  case := ward, id, guardian := "V", carer := "F", matter := scholarship, kind, exercise := .alone,
  issued := caseAct issued, legallyEffective := caseAct effectiveAt, decisionHasThisCareScopeAndThesePersons := .yes }

private def agreedFor (d : CareAppointment) (byPerson : String) (t : Tick) : CareAssent :=
  ⟨byPerson, d.id, d.matter, caseAct t⟩

private def filedFor (d : CareAppointment) (role : CareApplicant) (person : String) (t : Tick) : CareRequest :=
  ⟨role, person, d.id, d.matter, caseAct t⟩

private def noneConcurrent : ConcurrentCareOrders := ⟨.no, .no, .no⟩

private def firstAdditional : CareAppointment := orderCare "PF-1" .additionalWithVolunteer 20 24
private def laterAdditional : CareAppointment := orderCare "PF-2" .additionalWithVolunteer 32 35
private def heldFosterCare : CareAppointment :=
  { orderCare "PF-3" .fosterCarer 30 33 with exercise := .jointlyWithGuardian }

private def initialVolunteerTransfer : VolunteerTransferFacts := {
  guardianAppointment := volunteerAppointment, plannedTransfer := firstAdditional, decisionAsOf := 20,
  atGuardianAppointment := .yes, proposedCustodianLegallyQualified := .yes,
  guardianAssent := agreedFor firstAdditional "V" 19, servesWelfare := .yes, competing := noneConcurrent }

private def laterVolunteerTransfer : VolunteerTransferFacts := {
  initialVolunteerTransfer with
  plannedTransfer := laterAdditional, decisionAsOf := 32, atGuardianAppointment := .no,
  guardianAssent := agreedFor laterAdditional "V" 29 }

private def fosterTransfer : FosterTransferFacts := {
  guardianAppointment := volunteerAppointment, plannedTransfer := heldFosterCare,
  decisionAsOf := 30, request := filedFor heldFosterCare .fosterCarer "F" 26,
  fosterCareRelationshipVerified := .yes, wardIsLivingWithFosterCarer := .yes, livesWithFosterCarerForLongerTime := .no,
  personalBondAtBeginningOfPlacement := .yes, guardianAssent := agreedFor heldFosterCare "V" 27,
  fosterCarerAssent := agreedFor heldFosterCare "F" 28, welfareServedByTransfer := .yes,
  wardOpposes := .yes, wardOppositionConsidered := .yes, substantialImportanceToWard := .yes,
  wardAgeAtApplication := some 14, competing := noneConcurrent }

private def wardFosterApplication : FosterTransferFacts :=
  { fosterTransfer with request := filedFor heldFosterCare .ward "K" 27 }

private def welfareCancellation : CancellationFacts := {
  transfer := firstAdditional, decisionAsOf := 42, extent := .wholeTransfer, priorTransferContraryToWelfare := .yes,
  cancellationContraryToWelfare := .no, importantReason := .no, courtCancellation := caseAct 42,
  courtCancelsThisDecisionAndScope := .yes, cancellationEffective := caseAct 44 }

private def partialCancellation : CancellationFacts := {
  welfareCancellation with
  extent := .part changeSchool, partBelongsToOriginalScope := .yes, priorTransferContraryToWelfare := .no,
  request := filedFor { firstAdditional with matter := changeSchool } .guardian "V" 36,
  carerAssent := agreedFor { firstAdditional with matter := changeSchool } "F" 37 }

private def wardFosterCancellation : CancellationFacts := {
  welfareCancellation with
  transfer := heldFosterCare, priorTransferContraryToWelfare := .no,
  request := filedFor heldFosterCare .ward "K" 36, completedAgeAtRequest := some 14,
  guardianAssent := agreedFor heldFosterCare "V" 37, carerAssent := agreedFor heldFosterCare "F" 38 }

private def examined : SelectionFacts := {
  case := ward, candidate := volunteer, nomination := .courtChooses, bestOverallForPersonAndProperty := .yes,
  wardsWillConsidered := .yes, familyRelationshipsConsidered := .yes, personalAttachmentsConsidered := .yes,
  religiousBackgroundConsidered := .yes, culturalBackgroundConsidered := .yes, actualOrPresumedParentsWillConsidered := .yes,
  wardsLivingConditionsConsidered := .yes }

private def suitable : NaturalSuitability := {
  case := ward, candidate := volunteer, requiredKnowledgeAndExperience := .yes, requiredPersonalQualities := .yes,
  suitablePersonalCircumstances := .yes, suitableFinancialCircumstances := .yes, ableToCooperate := .yes,
  willingToCooperate := .yes, enablesWelfareAppropriateGuardianship := .yes, readyForVoluntaryGuardianship := .yes }

private def supplementalSuitability : NaturalSuitability := {
  suitable with
  case := { ward with asOf := 20 }, requiredKnowledgeAndExperience := .no,
  supplementalCustodian := some firstAdditional, additionalCustodianAppointedUnder1776 := .yes }

private def volunteersFirst : GuardianPriority := ⟨suitable, professional, .yes⟩

private def workload : WorkloadFacts := {
  case := ward, candidate := professional, intendedForThisAppointment := .yes,
  knownGuardianships := some 12, knownCustodianships := some 3, numberAndScopeLegallyAssessed := .yes,
  workloadActuallyConsidered := .yes, disclosedToFamilyCourt := caseAct 11, disclosedByThisCandidate := .yes }

private def interimOffice : InterimFacts := {
  basis := need, interim := standardAppointment association "V-Interim" .interim 10 12,
  inquiryIncompleteAtGuardianshipOrder := .yes, temporaryObstacleToDefinitiveAppointment := .no,
  statutoryStart := caseAct 12, statutoryStartDecision := "V-Interim" }

private def interimDelegation : InterimDelegationFacts := {
  interim := interimOffice, employee := "M", delegatedByAssociation := "Verein",
  isThisAssociationsEmployee := .yes, employeeNotExcludedUnder1784 := .yes, officeInForceAtDelegation := .yes,
  delegation := caseAct 14, communicatedEmployee := "M", notifiedByAssociation := "Verein",
  courtNotification := caseAct 16, notifiedPromptly := .yes, twoWeekBoundary := boundary 12 26 }

private def extension : ExtensionFacts := {
  order := caseAct 40, appliesToThisInterimAppointment := .yes,
  participantsWereHeard := caseAct 37, allRequiredParticipantsHeard := .yes, selectionInquiryStarted := caseAct 20,
  suitableGuardianCouldNotYetBeAppointed := .yes, legallyWithinThreeAdditionalMonths := .yes, extendedBoundary := boundary 12 59 }

private def regularTransition : TransitionFacts := {
  interim := interimOffice, final := standardAppointment staff "M-Regulär" .regular 45 46,
  intendedFinalCandidate := staff, intendedCandidateToThisEnd := .yes, originalThreeMonthBoundary := boundary 12 42,
  extension, finalStatutoryTime := caseAct 46, finalStatutoryTimeDecision := "M-Regulär",
  finalAppointmentPrompt := .yes, finalAppointmentHistoryComplete := .yes }

private def yes (g : Guard) : Prop := g.established true = true
private def no (g : Guard) : Prop := g.established false = true
private def openBy (g : Guard) : Prop := g.established true = false ∧ g.established false = false
private instance (g : Guard) : Decidable (yes g) := inferInstanceAs (Decidable (g.established true = true))
private instance (g : Guard) : Decidable (no g) := inferInstanceAs (Decidable (g.established false = true))
private instance (g : Guard) : Decidable (openBy g) :=
  inferInstanceAs (Decidable (g.established true = false ∧ g.established false = false))

theorem needAndPrenatalEffectAreDifferentDeterminations :
    yes (guardianshipRequired need) ∧
    yes (guardianshipRequired { need with
      parentalCustodyExists := .yes, parentsCanRepresentPerson := .no,
      parentsCanRepresentAssets := .no }) ∧
    no (guardianshipRequired { need with
      parentalCustodyExists := .yes, parentsCanRepresentPerson := .no,
      parentsCanRepresentAssets := .yes }) ∧
    yes (guardianshipRequired { need with parentalCustodyExists := .yes, familyStatusUndeterminable := .yes }) ∧
    openBy (guardianshipRequired { need with bornMinor := .yes, priorToBirthAtReview := .yes }) ∧
    yes (guardianshipCanBeArrangedBeforeBirth beforeBirth) ∧
    no (effectivePrenatalAppointment prenatalAppointment 29) ∧
    yes (effectivePrenatalAppointment prenatalAppointment 30) ∧
    openBy (effectivePrenatalAppointment { prenatalAppointment with
      birthOfThisWard := caseAct 20, notice := caseAct 20 } 30) := by decide

theorem appointmentCategoriesAndNoticeAreBoundToRecipientAndOrder :
    yes (regularCategory volunteer) ∧ yes (regularCategory professional) ∧ yes (regularCategory staff) ∧
    yes (regularCategory agency) ∧ no (regularCategory association) ∧
    yes (interimCategory association) ∧ yes (interimCategory agency) ∧ no (interimCategory staff) ∧
    no (effectiveRegularAppointment volunteerAppointment 21) ∧
    yes (effectiveRegularAppointment volunteerAppointment 22) ∧
    no (effectiveRegularAppointment { volunteerAppointment with noticeDecision := "Anderer Beschluss" } 22) ∧
    no (effectiveRegularAppointment { volunteerAppointment with noticeRecipient := "Andere Person" } 22) ∧
    yes (effectiveRegularAppointment immediate 21) ∧
    no (effectiveRegularAppointment { immediate with urgencyForImmediateEffect := .no } 21) := by decide

theorem jointAndSiblingAppointmentsAreDifferent:
    yes (combinedSpousesAppointmentPossible spouses) ∧
    no (combinedSpousesAppointmentPossible { spouses with marriedToEachOther := .no }) ∧
    yes (ordinarySiblingAppointmentPreference siblings) ∧
    no (canSeparateSiblingAppointments siblings) ∧
    yes (canSeparateSiblingAppointments { siblings with specialGroundsForDifferentGuardians := .yes }) ∧
    openBy (canSeparateSiblingAppointments { siblings with specialGroundsForDifferentGuardians := .unknown }) := by decide

theorem voluntarySupplementHasTheRightMomentAndNoCompetingOrder :
    yes (additionalCustodianCanBeAppointedWithGuardian initialVolunteerTransfer) ∧
    no (additionalTransferOperative initialVolunteerTransfer 23) ∧
    yes (additionalTransferOperative initialVolunteerTransfer 24) ∧
    yes (additionalCustodianCanBeAppointedLater laterVolunteerTransfer) ∧
    openBy (additionalCustodianCanBeAppointedLater { laterVolunteerTransfer with guardianAssent := {} }) ∧
    no (additionalCustodianCanBeAppointedLater { laterVolunteerTransfer with competing := { noneConcurrent with activeUnder1809 := .yes } }) ∧
    no (additionalCustodianCanBeAppointedLater { laterVolunteerTransfer with competing := { noneConcurrent with activeUnder1777 := .yes } }) := by decide

theorem fosterTransferRespectsConsentAgeWelfareScopeAndOpposition :
    yes (fosterRelationshipGate fosterTransfer) ∧
    yes (fosterTransferOnAdultsApplication fosterTransfer) ∧
    yes (fosterTransferRequirements fosterTransfer) ∧
    yes (fosterMatterMustBeJoint fosterTransfer) ∧
    no (fosterTransferOperative { fosterTransfer with plannedTransfer := { heldFosterCare with exercise := .alone } } 33) ∧
    yes (fosterTransferOperative fosterTransfer 33) ∧
    no (fosterTransferRequirements { fosterTransfer with wardOppositionConsidered := .no }) ∧
    no (fosterTransferRequirements { fosterTransfer with competing := { noneConcurrent with activeUnder1776 := .yes } }) ∧
    yes (fosterTransferOnWardsApplication wardFosterApplication) ∧
    no (fosterTransferOnWardsApplication { wardFosterApplication with wardAgeAtApplication := some 13 }) ∧
    no (fosterTransferOnWardsApplication { wardFosterApplication with fosterCarerAssent := {
      wardFosterApplication.fosterCarerAssent with declaration := absentAct } }) := by decide

theorem cancellationKeepsGroundsAssentsAndExtentDistinct :
    yes (mustCancelWhenTransferContraryToWelfare welfareCancellation) ∧
    no (cancellationEffectiveInThisScope welfareCancellation 43) ∧
    yes (cancellationEffectiveInThisScope welfareCancellation 44) ∧
    yes (mustCancelOnCarePartiesRequest partialCancellation) ∧
    no (mustCancelOnCarePartiesRequest { partialCancellation with partBelongsToOriginalScope := .no }) ∧
    yes (mustCancelOnCarePartiesRequest { partialCancellation with importantReason := .yes, carerAssent := {} }) ∧
    no (mustCancelOnCarePartiesRequest { partialCancellation with importantReason := .yes, cancellationContraryToWelfare := .yes }) ∧
    yes (mustCancelOnWardsRequest wardFosterCancellation) ∧
    no (mustCancelOnWardsRequest { wardFosterCancellation with importantReason := .yes, completedAgeAtRequest := some 13 }) := by decide

theorem selectionAndVolunteerPreferenceUseTheRelevantCandidate :
    yes (choosesBestSuitability examined) ∧
    no (selectionByCourtRequired { examined with nomination := .mustTransferToNominatedPerson }) ∧
    no (choosesBestSuitability { examined with actualOrPresumedParentsWillConsidered := .no }) ∧
    openBy (choosesBestSuitability { examined with nomination := .unknown }) ∧
    yes (naturalPersonIsSuitable suitable) ∧
    yes (volunteerPriority volunteersFirst) ∧
    yes (volunteerIsSuitableWithAdditionalCustodian supplementalSuitability) ∧
    openBy (volunteerIsSuitableWithAdditionalCustodian { supplementalSuitability with
      additionalCustodianAppointedUnder1776 := .unknown }) ∧
    no (volunteerIsSuitableWithAdditionalCustodian { supplementalSuitability with supplementalCustodian := some {
      firstAdditional with guardian := "Andere Person" } }) ∧
    no (volunteerPriority { volunteersFirst with volunteer := { suitable with readyForVoluntaryGuardianship := .no } }) ∧
    yes (caseloadWasConsidered workload) ∧
    yes (caseloadDisclosureMade workload) ∧
    no (workloadDutyScope { workload with candidate := volunteer }) := by decide

theorem interimDelegationNoticeAndSelectionHaveExactTemporalScope :
    yes (interimAppointmentRequired interimOffice) ∧
    no (interimAppointmentRequired { interimOffice with inquiryIncompleteAtGuardianshipOrder := .no }) ∧
    yes (interimAppointmentRequired { interimOffice with
      inquiryIncompleteAtGuardianshipOrder := .no, temporaryObstacleToDefinitiveAppointment := .yes }) ∧
    yes (associationDelegationOperative interimDelegation 16) ∧
    no (associationDelegationOperative { interimDelegation with employeeNotExcludedUnder1784 := .no } 16) ∧
    yes (associationCourtNotificationTimely interimDelegation 16) ∧
    no (associationCourtNotificationTimely { interimDelegation with communicatedEmployee := "Anderer Mitarbeiter" } 16) ∧
    no (associationCourtNotificationTimely { interimDelegation with courtNotification := caseAct 26 } 26) ∧
    openBy (associationCourtNotificationTimely { interimDelegation with twoWeekBoundary := boundary 11 26 } 16) := by decide

theorem finalAppointmentExtensionAndTerminationAreSeparatelyGrounded :
    yes (extendedDeadlineValid regularTransition 40) ∧
    no (extendedDeadlineValid { regularTransition with extension := { extension with allRequiredParticipantsHeard := .no } } 40) ∧
    openBy (extendedDeadlineValid { regularTransition with extension := {
      extension with participantsWereHeard := caseAct 41 } } 41) ∧
    yes (formalFinalAppointmentRequiredForInstitutionalCandidate regularTransition 10) ∧
    yes (formalFinalAppointmentRequiredForInstitutionalCandidate { regularTransition with intendedFinalCandidate := agency } 44) ∧
    no (interimOfficeEnded regularTransition 45) ∧
    yes (interimOfficeStillContinues regularTransition 45) ∧
    yes (interimOfficeEnded regularTransition 46) ∧
    yes (finalAppointmentIsTimely regularTransition 46) ∧
    no (finalAppointmentIsTimely { regularTransition with extension := { order := absentAct } } 46) ∧
    no (interimOfficeEnded { regularTransition with final := { regularTransition.final with id := "V-Interim" } } 46) ∧
    no (interimOfficeStillContinues regularTransition 46) := by decide

def jointChoiceBranches (f : JointGuardiansFacts) : List (Branch String) :=
  [branch f.case.ward "spouses-can-jointly-be-appointed" [spousesId]
    "Das Gericht kann die beiden bestellbaren Ehegatten gemeinschaftlich für dieses Kind bestellen."
    (combinedSpousesAppointmentPossible f)]

def priorityBranches (f : GuardianPriority) : List (Branch String) :=
  [branch f.volunteer.candidate.id "qualified-willing-volunteer-has-priority" [volunteerPriorityId]
    "Die bereite und geeignete ehrenamtliche Person hat bei derselben Auswahl Vorrang vor dem bezeichneten beruflichen oder behördlichen Kandidaten."
    (volunteerPriority f)]

private def demo (id description : String) (asOf : Tick) (findings : List (Branch String)) : PackageCase :=
  { id := "VORMUNDSCHAFT-" ++ id, description, findings, asOf := some asOf }

def cases : List PackageCase := [
  demo "NEED-NO-CUSTODY" "Beim minderjährigen Kind K ist das Fehlen elterlicher Sorge ausdrücklich belegt." 60
    (needBranches need),
  demo "NEED-NO-REP" "Elterliche Sorge besteht, die allgemeine gesetzliche Vertretung in Personen- und Vermögensangelegenheiten fehlt." 60
    (needBranches { need with
      parentalCustodyExists := .yes, parentsCanRepresentPerson := .no, parentsCanRepresentAssets := .no }),
  demo "NEED-ONE-AREA" "Nur die allgemeine Vertretung in Personenangelegenheiten fehlt. Elterliche Sorge und die Vertretung in Vermögensangelegenheiten bestehen." 60
    (needBranches { need with
      parentalCustodyExists := .yes, parentsCanRepresentPerson := .no, parentsCanRepresentAssets := .yes }),
  demo "NEED-STATUS" "Die Ermittlung des Familienstands des minderjährigen Kindes ist rechtlich als unmöglich festgestellt." 60
    (needBranches { need with parentalCustodyExists := .yes, familyStatusUndeterminable := .yes }),
  demo "NEED-UNKNOWN" "Elterliche Sorge und allgemeine Elternvertretung sind unbekannt. Die Akte erlaubt keinen Schluss auf deren Fehlen." 60
    (needBranches { need with parentalCustodyExists := .unknown }),
  demo "NEED-PRENATAL" "K ist noch ungeboren. Der Vormundschaftsbedarf ab der Geburt ist ausdrücklich prognostiziert." 19
    (needBranches { beforeBirth with case := { ward with asOf := 19 } }),
  demo "APPOINTMENT-REGULAR" "Beschluss V-1 ergeht t20 und wird der bestellten Person V t22 bekanntgegeben." 22
    (appointmentBranches volunteerAppointment 22),
  demo "APPOINTMENT-WRONG-DECISION" "Der t22 bekanntgegebene Beschluss gehört zwar zu K, ist aber ein anderer Beschluss." 22
    (appointmentBranches { volunteerAppointment with noticeDecision := "V-anderer-Beschluss" } 22),
  demo "APPOINTMENT-PRENATAL-BEFORE" "Vorgeburtlicher Beschluss t20, Bekanntgabe t22, feststehende spätere Geburt t30." 29
    (appointmentBranches prenatalAppointment 29),
  demo "APPOINTMENT-PRENATAL-BIRTH" "Vorgeburtlicher Beschluss t20, Bekanntgabe t22 und Geburt von K t30." 30
    (appointmentBranches prenatalAppointment 30),
  demo "APPOINTMENT-PRENATAL-SAME-TICK" "Geburt, Erlass und Bekanntgabe fallen in dieselbe unaufgelöste Zeitmarke. Die Vorgeburtlichkeit bleibt offen." 30
    (appointmentBranches { prenatalAppointment with birthOfThisWard := caseAct 20, notice := caseAct 20 } 30),
  demo "APPOINTMENT-IMMEDIATE" "Die eilbedingte sofortige Wirksamkeit ist angeordnet. Bekanntgabe an K t21." 21
    (appointmentBranches immediate 21),
  demo "APPOINTMENT-IMMEDIATE-WRONG-RECIPIENT" "Die Eilanordnung betrifft K. Die unmittelbare Bekanntgabe ging an eine andere Person." 21
    (appointmentBranches { immediate with noticeRecipient := "Andere Person" } 21),
  demo "CATEGORY-VOLUNTEER" "V ist eine natürliche Person und übernimmt die Vormundschaft ehrenamtlich." 18
    (candidateBranches volunteer),
  demo "CATEGORY-PROFESSIONAL" "P ist eine natürliche Person und führt Vormundschaften beruflich selbständig." 18
    (candidateBranches professional),
  demo "CATEGORY-ASSOCIATION-EMPLOYEE" "M ist Mitarbeiter des anerkannten Vereins und arbeitet dort auch als Vormund." 18
    (candidateBranches staff),
  demo "CATEGORY-YOUTH-OFFICE" "Das Jugendamt A ist als zuständige Stelle für K bestimmt." 18
    (candidateBranches agency),
  demo "CATEGORY-ASSOCIATION-INTERIM" "Der anerkannt tätige Vormundschaftsverein steht selbst zur vorläufigen Bestellung. Sein Mitarbeiter ist eine andere Bestellungsgruppe." 18
    (candidateBranches association),
  demo "JOINT-SPOUSES" "V und E sind miteinander verheiratet und können beide für K bestellt werden." 18
    (jointChoiceBranches spouses),
  demo "JOINT-NO-MARRIAGE" "V und E sind bestellbar und ausdrücklich nicht miteinander verheiratet." 18
    (jointChoiceBranches { spouses with marriedToEachOther := .no }),
  demo "SIBLINGS-ONE" "K und G sind Geschwister. Besondere getrennte Bestellungsgründe fehlen ausdrücklich." 18
    (siblingChoiceBranches siblings),
  demo "SIBLINGS-SPECIAL" "K und G sind Geschwister. Das Gericht stellt besondere Gründe für getrennte Bestellungen fest." 18
    (siblingChoiceBranches { siblings with specialGroundsForDifferentGuardians := .yes }),
  demo "VOLUNTEER-INITIAL" "Der für K bestellte ehrenamtliche Vormund V stimmt t19 der zum t20 beschlossenen Schulangelegenheiten-Pflegschaft zu. Sie wird t24 wirksam." 24
    (volunteerTransferBranches initialVolunteerTransfer 24),
  demo "VOLUNTEER-LATER" "Die Vormundschaft wurde t22 wirksam. V stimmt t29 der t32 beschlossenen Ergänzungspflegschaft zu. Sie wird t35 wirksam." 35
    (volunteerTransferBranches laterVolunteerTransfer 35),
  demo "VOLUNTEER-ASSENT-OPEN" "Bei der späteren Übertragung fehlt ein Beleg über Inhalt und Eingang der konkreten Zustimmung von V." 35
    (volunteerTransferBranches { laterVolunteerTransfer with guardianAssent := {} } 35),
  demo "VOLUNTEER-1809-EXCLUDES" "Für genau K besteht zum t32 außerdem bereits eine Pflegschaft nach § 1809." 35
    (volunteerTransferBranches { laterVolunteerTransfer with competing := { noneConcurrent with activeUnder1809 := .yes } } 35),
  demo "VOLUNTEER-1777-EXCLUDES" "Für genau K besteht zum t32 außerdem bereits eine Pflegschaft nach § 1777." 35
    (volunteerTransferBranches { laterVolunteerTransfer with competing := { noneConcurrent with activeUnder1777 := .yes } } 35),
  demo "FOSTER-ADULTS-JOINT" "F beantragt die erheblich bedeutsame Übertragung. Die Bindung bestand schon bei Pflegebeginn, V stimmt zu, K widerspricht, der Widerspruch wird einbezogen und das Kindeswohl bejaht. Wirksamkeit t33." 33
    (fosterTransferBranches fosterTransfer 33),
  demo "FOSTER-DURATION" "Bei Pflegebeginn bestand keine frühere persönliche Bindung. Rechtlich längeres Zusammenleben von F und K ist belegt." 33
    (fosterTransferBranches { fosterTransfer with
      livesWithFosterCarerForLongerTime := .yes, personalBondAtBeginningOfPlacement := .no } 33),
  demo "FOSTER-WARD" "K hat bei seinem eigenen Antrag t27 vierzehn Jahre vollendet. Die konkrete Zustimmung beider Erwachsenen liegt vor." 33
    (fosterTransferBranches wardFosterApplication 33),
  demo "FOSTER-WARD-13" "K ist beim eigenen Antrag dreizehn. Beide Zustimmungen sind nachgewiesen." 33
    (fosterTransferBranches { wardFosterApplication with wardAgeAtApplication := some 13 } 33),
  demo "FOSTER-WARD-ASSENT-OPEN" "K ist beim eigenen Antrag vierzehn. Die Zustimmung der Pflegeperson bleibt offen." 33
    (fosterTransferBranches { wardFosterApplication with fosterCarerAssent := {} } 33),
  demo "FOSTER-OPPOSITION-IGNORED" "K widerspricht. Die Entscheidung im Übrigen dient seinem Wohl, der Widerspruch wurde aber nicht berücksichtigt." 33
    (fosterTransferBranches { fosterTransfer with wardOppositionConsidered := .no } 33),
  demo "FOSTER-SOLO-IMPORTANT" "Die Angelegenheit ist für K erheblich. Die Bestellung behauptet alleinige Wahrnehmung durch F." 33
    (fosterTransferBranches { fosterTransfer with plannedTransfer := { heldFosterCare with exercise := .alone } } 33),
  demo "FOSTER-1776-EXCLUDES" "Die zusätzliche Pflegschaft nach § 1776 besteht für K bereits bei der Bestellung von F." 33
    (fosterTransferBranches { fosterTransfer with competing := { noneConcurrent with activeUnder1776 := .yes } } 33),
  demo "CANCEL-WELFARE" "Die bisherige Übertragung widerspricht dem Kindeswohl. Gerichtlicher Aufhebungsbeschluss t42, Wirksamkeit t44." 44
    (cancellationBranches welfareCancellation 44),
  demo "CANCEL-BEFORE-EFFECT" "Die Aufhebung des nachweislich kindeswohlwidrigen Umfangs ist t42 beschlossen und wird erst t44 wirksam." 43
    (cancellationBranches welfareCancellation 43),
  demo "CANCEL-PARTIAL" "V beantragt die Aufhebung für den erfassten Teil Schulwechsel. F stimmt zu, Kindeswohl steht der Teilaufhebung nicht entgegen." 44
    (cancellationBranches partialCancellation 44),
  demo "CANCEL-OUTSIDE-SCOPE" "Der Schulwechsel gehört nach dem abgegrenzten Inhalt des ursprünglichen Beschlusses nicht zur übertragenen Sache." 44
    (cancellationBranches { partialCancellation with partBelongsToOriginalScope := .no } 44),
  demo "CANCEL-WARD" "Vierzehnjähriger K beantragt Aufhebung der wirksamen Pflegepersonenpflegschaft. V und F stimmen zu." 44
    (cancellationBranches wardFosterCancellation 44),
  demo "CANCEL-IMPORTANT" "V beantragt die Teilaufhebung. Die Zustimmung von F bleibt offen. Der wichtige Grund und die Kindeswohlverträglichkeit der Aufhebung sind festgestellt." 44
    (cancellationBranches { partialCancellation with importantReason := .yes, carerAssent := {} } 44),
  demo "CANCEL-WARD-13" "K beantragt mit dreizehn Jahren. Ein wichtiger Grund ist festgestellt." 44
    (cancellationBranches { wardFosterCancellation with importantReason := .yes, completedAgeAtRequest := some 13 } 44),
  demo "SELECT-EXAMINED" "Keine vorrangige Benennung. Wille und Beziehungen des Kindes, Religion, Kultur, Elternwille und Lebensumstände sind berücksichtigt. V ist insgesamt am besten geeignet." 60
    (selectionBranches examined),
  demo "SELECT-NOMINATED" "Für dieses Kind ist die Vormundschaft nach der vorgelagerten Prüfung einem gesetzlich Benannten zu übertragen." 60
    (selectionBranches { examined with nomination := .mustTransferToNominatedPerson }),
  demo "SELECT-PARENTS-WILL-OPEN" "Elternwille ist in der Auswahl nicht als berücksichtigt belegt. Den übrigen Faktoren ist die Entscheidung zugeordnet." 60
    (selectionBranches { examined with actualOrPresumedParentsWillConsidered := .unknown }),
  demo "SUITABILITY-COMPLETE" "Alle ausdrücklich eingegebenen Eignungsfaktoren für V und die Gesamtwürdigung sind belegt." 60
    (suitabilityBranches suitable),
  demo "SUITABILITY-SUPPLEMENT" "Schulangelegenheiten sind in dem t20 bereits erlassenen §-1776-Beschluss auf F übertragen. Die Rechtswirkung des Pflegeramts beginnt t24." 20
    (suitabilityBranches supplementalSuitability),
  demo "SUITABILITY-SUPPLEMENT-WRONG-GUARDIAN" "Die zusätzliche Pflegschaft ist einer anderen ehrenamtlichen Person zugeordnet, obwohl sie dasselbe Kind betrifft." 20
    (suitabilityBranches { supplementalSuitability with supplementalCustodian := some { firstAdditional with guardian := "G" } }),
  demo "VOLUNTEER-PRIORITY" "V ist geeignet und zur ehrenamtlichen Übernahme bereit. V und Berufsvormund P stehen für dieselbe Auswahl zu K an." 60
    (priorityBranches volunteersFirst),
  demo "VOLUNTEER-NOT-READY" "V ist geeignet und lehnt die konkret geprüfte ehrenamtliche Tätigkeit ausdrücklich ab." 60
    (priorityBranches { volunteersFirst with volunteer := { suitable with readyForVoluntaryGuardianship := .no } }),
  demo "WORKLOAD-ACCOUNT" "Bei P stellt das Gericht Zahl und Umfang seiner zwölf Vormundschaften und drei Pflegschaften fest. Die Auskunft des designierten P liegt vor." 60
    (workloadBranches workload),
  demo "WORKLOAD-UNDISCLOSED" "Das Gericht hat P für die berufliche Übernahme vorgesehen. Seine Auskunft ging ausdrücklich noch nicht ein." 60
    (workloadBranches { workload with disclosedToFamilyCourt := absentAct }),
  demo "INTERIM-DELEGATED" "Die Auswahlermittlungen sind t10 offen. Der Verein wird t12 vorläufiger Vormund, delegiert an M t14 und teilt die Delegation t16 innerhalb der gesetzlich bestimmten Grenze mit." 16
    (transitionBranches regularTransition 16 ++ interimDelegationBranches interimDelegation 16),
  demo "INTERIM-OBSTACLE" "Die Ermittlungen sind abgeschlossen. Zur Zeit der Anordnung steht der endgültigen Bestellung ein vorübergehendes Hindernis entgegen." 12
    (transitionBranches { regularTransition with interim := { interimOffice with
      inquiryIncompleteAtGuardianshipOrder := .no, temporaryObstacleToDefinitiveAppointment := .yes } } 12),
  demo "INTERIM-DELEGATION-ABSENT" "Der vorläufig bestellte Verein hat t16 trotz fortbestehenden Amts ausdrücklich keine Aufgaben übertragen." 16
    (interimDelegationBranches { interimDelegation with delegation := absentAct } 16),
  demo "INTERIM-NOTIFICATION-WRONG-EMPLOYEE" "M ist Aufgabenempfänger. Die rechtzeitige Mitteilung bezeichnet einen anderen Mitarbeiter." 16
    (interimDelegationBranches { interimDelegation with communicatedEmployee := "Anderer Mitarbeiter" } 16),
  demo "INTERIM-NOTIFICATION-LATE" "Die rechtlich bestimmte erste ausgeschlossene Zeit ist t26. Die Mitteilung über M trifft t26 ein." 26
    (interimDelegationBranches { interimDelegation with courtNotification := caseAct 26 } 26),
  demo "INTERIM-NOTIFICATION-FRIST-OFFEN" "Auskunft t16 über M. Das gesetzlich maßgebliche Fristende ist nicht belegt." 16
    (interimDelegationBranches { interimDelegation with twoWeekBoundary := {} } 16),
  demo "EXTENSION-VALID" "Das Gericht hat ermittelt, t37 angehört und t40 vor der ursprünglichen Grenze t42 verlängert. Der Ausschlusszeitpunkt t59 ist rechtlich bestimmt." 40
    (transitionBranches regularTransition 40),
  demo "EXTENSION-HEARING-MISSING" "Die Dauer und die Verzögerung sind belegt. Die erforderliche Anhörung ist ausdrücklich nicht vollständig." 40
    (transitionBranches { regularTransition with extension := { extension with allRequiredParticipantsHeard := .no } } 40),
  demo "EXTENSION-AFTER-EXPIRY-OPEN" "Verlängerung t44 bei ursprünglicher Fristgrenze t42. Die rechtliche Möglichkeit dieser Verlängerung nach Fristablauf bleibt offen." 44
    (transitionBranches { regularTransition with extension := { extension with order := caseAct 44 } } 44),
  demo "INTERIM-EXPIRED-WITHOUT-FINAL" "Die Dreimonatsgrenze t42 liegt zurück. Ausweislich vollständiger Akte gibt es t44 keine wirksame endgültige Bestellung." 44
    (transitionBranches { regularTransition with extension := { order := absentAct } } 44),
  demo "INTERIM-BEFORE-FINAL-EFFECT" "Der endgültige Beschluss für Vereinsmitarbeiter M liegt t45 vor. Die entscheidende Bekanntgabe erfolgt t46." 45
    (transitionBranches regularTransition 45),
  demo "INTERIM-ENDS-AT-FINAL-EFFECT" "Die wirksame, gesonderte endgültige Bestellung des Vereinsmitarbeiters M folgt t46 innerhalb der verlängerten Frist." 46
    (transitionBranches regularTransition 46),
  demo "INTERIM-CROSS-INSTITUTION" "Der vorläufig eingesetzte Verein und das nun für K vorgesehene Jugendamt sind verschiedene Stellen. Das Jugendamt braucht eine eigene gerichtliche Bestellung." 44
    (transitionBranches { regularTransition with intendedFinalCandidate := agency } 44),
  demo "INTERIM-SAME-DECISION" "Die Bestellungsakte schreibt der vermeintlichen endgültigen Bestellung dieselbe Kennung wie der vorläufigen Bestellung zu." 46
    (transitionBranches { regularTransition with final := { regularTransition.final with id := "V-Interim" } } 46)
]

def package : Package := {
  id := "guardianship-appointment"
  title := "Anordnung der Vormundschaft, Auswahl und Wechsel des Vormunds nach §§ 1773–1781 BGB"
  cases
}

end GermanLegalLean.BGB.GuardianshipAppointment
