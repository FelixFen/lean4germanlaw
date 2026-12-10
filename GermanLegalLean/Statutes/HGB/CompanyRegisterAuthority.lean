import GermanLegalLean.Statutes.HGB.CompanyRegister

namespace GermanLegalLean.HGB.CompanyRegisterAuthority

open CompanyRegister (Assessment)
open BGB.AvoidanceGrounds (Moment Observation)

abbrev appointmentSource := "hgb.9a.1.1.appointment-by-federal-ordinance"
abbrev federalAgencySource := "hgb.9a.1.2.federal-justice-authority"
abbrev sealSource := "hgb.9a.1.3.official-seal"
abbrev sealRulesSource := "hgb.9a.1.3.ordinance-details-for-seal"
abbrev termSource := "hgb.9a.1.4.fixed-term"
abbrev minimumSource := "hgb.9a.1.4.five-year-standard"
abbrev cancellationSource := "hgb.9a.1.4.good-cause-termination"
abbrev capacitySource := "hgb.9a.1.5.qualifications-of-delegate"
abbrev stateTransferSource := "hgb.9a.2.1.rules-for-transfer-from-state-authorities"
abbrev nonDerogationSource := "hgb.9a.2.2.state-law-cannot-derogate"
abbrev federalRuleSource := "hgb.9a.3.1.other-registry-ordinance-matters"
abbrev marketConsentSource := "hgb.9a.3.2.finance-ministry-agreement"
abbrev purposeSource := "hgb.9a.3.3.company-interest-against-repurposing"

inductive Issuer where
  | federalMinistryOfJustice | other | unknown
  deriving Repr

structure Ordinance where
  assessment : Assessment
  issuer : Issuer
  enacted : Observation
  isOrdinance : Evidence := .unknown
  bundesratConsent : Evidence := .unknown
  deriving Repr

def Ordinance.federalForm (o : Ordinance) (source : String) : Guard := .all [
  o.assessment.scope source,
  o.enacted.seen o.assessment.asOf "Erlass der konkreten Verordnung" [source],
  .fact "Die Regelung ist als Rechtsverordnung erlassen" o.isOrdinance [source],
  match o.issuer with
  | .federalMinistryOfJustice => .top
  | .other => .bottom
  | .unknown => .fact "Erlass durch das Bundesministerium der Justiz" .unknown [source]]

def Ordinance.approval (o : Ordinance) (source : String) : Guard := .all [
  o.federalForm source,
  .fact "Der Bundesrat hat der konkreten Rechtsverordnung zugestimmt" o.bundesratConsent [source]]

structure Candidate where
  identity : String
  privateLegalPerson : Evidence := .unknown
  capitalMarketPublishingExperience : Evidence := .unknown
  judicialPublishingExperience : Evidence := .unknown
  technicalCapacity : Evidence := .unknown
  financialCapacity : Evidence := .unknown
  durableAndSecureOperation : Evidence := .unknown
  deriving Repr

def Candidate.qualifies (c : Candidate) : Guard := .all [
  .check "Die zu beleihende Person ist bezeichnet" (!c.identity.isEmpty),
  .fact "Der Empfänger ist eine juristische Person des Privatrechts" c.privateLegalPerson [capacitySource],
  .fact "Grundlegende Erfahrung mit der Veröffentlichung kapitalmarktrechtlicher Informationen"
    c.capitalMarketPublishingExperience [capacitySource],
  .fact "Grundlegende Erfahrung mit der Veröffentlichung gerichtlicher Mitteilungen, insbesondere Handelsregisterdaten"
    c.judicialPublishingExperience [capacitySource],
  .fact "Ausreichende technische Ausstattung" c.technicalCapacity [capacitySource],
  .fact "Ausreichende finanzielle Ausstattung" c.financialCapacity [capacitySource],
  .fact "Ausstattung bietet Gewähr für einen langfristigen und sicheren Betrieb"
    c.durableAndSecureOperation [capacitySource]]

inductive Term where
  | fixed (endsBefore : Moment) | indefinite | unresolved
  deriving Repr

structure Appointment where
  ordinance : Ordinance
  candidate : Candidate
  starts : Observation
  term : Term
  earlierTermination : Observation
  delegatesSectionEightB : Evidence := .unknown
  exceptionalShortTermJustified : Evidence := .unknown
  terminationRightsForGoodCause : Evidence := .unknown
  deriving Repr

def Appointment.limit (a : Appointment) : Guard :=
  match a.term with
  | .fixed finish =>
    match a.starts.when? with
    | some start => .check "Ein positiver, bestimmter Beleihungszeitraum ist vorgesehen" (!finish.noLaterThan start)
    | none => .fact "Beginn der befristeten Beleihung" .unknown [termSource]
  | .indefinite => .bottom
  | .unresolved => .fact "Ob die Beleihung ein bestimmtes Ende hat, ist offen" .unknown [termSource]

def Appointment.standardDuration (a : Appointment) : Guard :=
  match a.term, a.starts.when? with
  | .fixed finish, some start =>
    let fiveYears : Moment := ⟨start.day.addMonthsClip 60,start.second⟩
    .any [
      .check "Vorgesehene Dauer beträgt mindestens fünf Jahre" (fiveYears.noLaterThan finish),
      .fact "Ein tragfähiger Ausnahmegrund für die Unterschreitung der Soll-Dauer liegt vor"
        a.exceptionalShortTermJustified [minimumSource]]
  | .indefinite, _ => .bottom
  | _, _ => .fact "Dauer der befristeten Beleihung" .unknown [minimumSource]

def Appointment.cancellationRights (a : Appointment) : Guard :=
  .fact "Die Beleihung sieht Kündigungsrechte aus wichtigem Grund vor" a.terminationRightsForGoodCause [cancellationSource]

def Appointment.authority (a : Appointment) : Guard := .all [
  a.ordinance.approval appointmentSource,
  .fact "Die Verordnung überträgt Aufgaben der elektronischen Registerführung nach § 8b Abs. 1"
    a.delegatesSectionEightB [appointmentSource],
  a.candidate.qualifies, a.limit, a.standardDuration, a.cancellationRights]

def Appointment.active (a : Appointment) : Guard := .all [
  a.authority,
  a.starts.seen a.ordinance.assessment.asOf "Wirksamwerden der konkreten Beleihung" [federalAgencySource],
  match a.term with
  | .fixed finish => .check "Die Befristung ist am Prüfstichtag nicht abgelaufen"
      (!finish.noLaterThan a.ordinance.assessment.asOf)
  | _ => .fact "Festgelegtes Ende der konkreten Beleihung" .unknown [federalAgencySource],
  .deny (a.earlierTermination.seen a.ordinance.assessment.asOf
    "Wirksamwerden einer vorzeitigen Kündigung der konkreten Beleihung" [federalAgencySource])]

def Appointment.officeHasAuthority (a : Appointment) (entity : String) : Guard := .all [
  a.active,
  .check "Die in Anspruch genommene Stellung betrifft genau den Beliehenen"
    (!entity.isEmpty && entity == a.candidate.identity)]

def Appointment.sealForCertification (a : Appointment) (entity : String) (certification : Evidence) : Guard := .all [
  a.officeHasAuthority entity,
  .fact "Das Dienstsiegel wird zur Erstellung einer Beglaubigung im übertragenen Aufgabenbereich geführt"
    certification [sealSource]]

def Appointment.sealRules (a : Appointment) (detailsForCertification : Evidence) : Guard := .all [
  a.ordinance.approval sealRulesSource,
  .fact "Die geprüfte Regel ist eine nähere Bestimmung zum Dienstsiegel für die Beglaubigung"
    detailsForCertification [sealRulesSource]]

inductive Matter where
  | structureAndOperation | userRegistrationAndIdentification | dataTransmission
  | reviewOfSubmittedData | deletionPeriod | bafinOversight | informationServices | outside
  deriving BEq, Repr

structure OrdinanceSubject where
  ordinance : Ordinance
  matter : Matter
  transferBetweenStateAuthoritiesAndRegister : Evidence := .unknown
  capitalMarketDataAffected : Evidence := .unknown
  financeMinistryAgreement : Evidence := .unknown
  appropriatelyProtectsCompanyInterests : Evidence := .unknown
  servicesBeyondStatutoryOperation : Evidence := .unknown
  bafinOverseesCapitalMarketData : Evidence := .unknown
  internationalNetwork : Evidence := .no
  officialEuOrEeaStorageSystem : Evidence := .unknown
  deriving Repr

def OrdinanceSubject.stateTransfer (s : OrdinanceSubject) : Guard := .all [
  s.ordinance.approval stateTransferSource,
  .check "Gegenstand ist ein Übermittlungsdetail oder Datenformat" (s.matter == .dataTransmission),
  .fact "Übermittlung erfolgt zwischen einer Landesbehörde und dem Unternehmensregister"
    s.transferBetweenStateAuthoritiesAndRegister [stateTransferSource]]

def OrdinanceSubject.federalMatter (s : OrdinanceSubject) : Guard :=
  match s.matter with
  | .structureAndOperation | .userRegistrationAndIdentification | .reviewOfSubmittedData | .deletionPeriod => .top
  | .dataTransmission => .deny (.fact "Übermittlung fällt unter Abs. 2"
      s.transferBetweenStateAuthoritiesAndRegister [federalRuleSource])
  | .bafinOversight => .all [
    .fact "BaFin-Aufsicht betrifft Übermittlung, Einstellung, Verwaltung, Verarbeitung oder Abruf kapitalmarktrechtlicher Daten"
      s.bafinOverseesCapitalMarketData [federalRuleSource],
    .any [
      .deny (.fact "Die Aufsicht regelt Zusammenarbeit in einem europäischen Speichernetz"
        s.internationalNetwork [federalRuleSource]),
      .fact "Bei der Zusammenarbeit handelt es sich um ein amtlich bestelltes EU- oder EWR-Speicherungssystem"
        s.officialEuOrEeaStorageSystem [federalRuleSource]]]
  | .informationServices => .fact "Geregelte Auskunftsdienstleistung geht über die gesetzlichen Aufgaben der Registerführung hinaus"
      s.servicesBeyondStatutoryOperation [federalRuleSource]
  | .outside => .bottom

def OrdinanceSubject.financeCondition (s : OrdinanceSubject) : Guard :=
  let marketData := if s.matter == .bafinOversight then .yes else s.capitalMarketDataAffected
  .any [
    .deny (.fact "Die Regelung berührt kapitalmarktrechtliche Daten" marketData [marketConsentSource]),
    .fact "Das Bundesministerium der Finanzen hat sein Einvernehmen erklärt"
      s.financeMinistryAgreement [marketConsentSource]]

def OrdinanceSubject.companyInterest (s : OrdinanceSubject) : Guard :=
  .fact "Die Regelung trägt dem Interesse der Unternehmen am Ausschluss einer Zweckänderung angemessen Rechnung"
    s.appropriatelyProtectsCompanyInterests [purposeSource]

def OrdinanceSubject.otherFederalRules (s : OrdinanceSubject) : Guard := .all [
  s.ordinance.federalForm federalRuleSource,
  s.federalMatter, s.financeCondition, s.companyInterest]

structure StateDeviation where
  federalRule : OrdinanceSubject
  state : String
  coversSameProcedure : Evidence := .unknown
  divergesByStateLaw : Evidence := .unknown
  deriving Repr

def StateDeviation.prohibited (d : StateDeviation) : Guard := .all [
  d.federalRule.stateTransfer,
  .check "Das abweichende Landesrecht geht von einem bezeichneten Land aus" (!d.state.isEmpty),
  .fact "Es handelt sich um dieselbe bundesrechtlich geregelte Verfahrensfrage"
    d.coversSameProcedure [nonDerogationSource],
  .fact "Die landesrechtliche Regel weicht von dieser Verfahrensregelung ab"
    d.divergesByStateLaw [nonDerogationSource]]

end GermanLegalLean.HGB.CompanyRegisterAuthority
