import GermanLegalLean.Statutes.HGB.CompanyRegisterAuthority
import GermanLegalLean.Statutes.HGB.CompanyRegisterCases

namespace GermanLegalLean.HGB.CompanyRegisterAuthority.Examples

open BGB (Package PackageCase)
open BGB.AvoidanceGrounds (Moment Observation)
open CompanyRegister (Assessment)

def review : Assessment :=
  { CompanyRegister.Examples.review with subject := "Verordnung zum Unternehmensregister" }
def made : Observation := .occurred ⟨date("2025-12-19"),0⟩
def started : Observation := .occurred ⟨date("2026-01-01"),0⟩
def endOfTerm : Moment := ⟨date("2032-01-01"),0⟩

def constitutionalOrdinance : Ordinance := ⟨review,.federalMinistryOfJustice,made,.yes,.yes⟩

def qualified : Candidate := {
  identity := CompanyRegister.Examples.appointment.delegate
  privateLegalPerson := .yes
  capitalMarketPublishingExperience := .yes
  judicialPublishingExperience := .yes
  technicalCapacity := .yes
  financialCapacity := .yes
  durableAndSecureOperation := .yes
}

def ordinary : Appointment :=
  ⟨constitutionalOrdinance,qualified,started,.fixed endOfTerm,.absent,.yes,.no,.yes⟩
def withoutBundesrat : Appointment :=
  { ordinary with ordinance := { constitutionalOrdinance with bundesratConsent := .no } }
def indefinite : Appointment := { ordinary with term := .indefinite }
def shortTerm : Appointment := { ordinary with term := .fixed ⟨date("2029-01-01"),0⟩ }
def exceptionalTerm : Appointment := { shortTerm with exceptionalShortTermJustified := .yes }
def exceptionalGroundOpen : Appointment := { shortTerm with exceptionalShortTermJustified := .unknown }
def noJudicialExperience : Appointment :=
  { ordinary with candidate := { qualified with judicialPublishingExperience := .no } }
def noTerminationRights : Appointment := { ordinary with terminationRightsForGoodCause := .no }
def terminated : Appointment := { ordinary with earlierTermination := .occurred ⟨date("2026-08-01"),0⟩ }

def stateTransfer : OrdinanceSubject := {
  ordinance := constitutionalOrdinance
  matter := .dataTransmission
  transferBetweenStateAuthoritiesAndRegister := .yes
}
def stateWithoutConsent : OrdinanceSubject :=
  { stateTransfer with ordinance := { constitutionalOrdinance with bundesratConsent := .no } }

def deviation : StateDeviation := ⟨stateTransfer,"Land A",.yes,.yes⟩
def otherStateProcedure : StateDeviation := { deviation with coversSameProcedure := .no }
def deviationOpen : StateDeviation := { deviation with coversSameProcedure := .unknown }

def technicalRules : OrdinanceSubject := {
  ordinance := { constitutionalOrdinance with bundesratConsent := .no }
  matter := .structureAndOperation
  transferBetweenStateAuthoritiesAndRegister := .no
  capitalMarketDataAffected := .no
  financeMinistryAgreement := .no
  appropriatelyProtectsCompanyInterests := .yes
}

def marketRules : OrdinanceSubject := {
  technicalRules with
  matter := .bafinOversight
  capitalMarketDataAffected := .yes
  financeMinistryAgreement := .yes
  bafinOverseesCapitalMarketData := .yes
  internationalNetwork := .yes
  officialEuOrEeaStorageSystem := .yes
}

def unapprovedMarketRules : OrdinanceSubject := { marketRules with financeMinistryAgreement := .no }
def openMarketRules : OrdinanceSubject := { marketRules with financeMinistryAgreement := .unknown }
def unsafeReuse : OrdinanceSubject := { technicalRules with appropriatelyProtectsCompanyInterests := .no }
def unsupportedNetwork : OrdinanceSubject := { marketRules with officialEuOrEeaStorageSystem := .no }
def wrongTransferRoute : OrdinanceSubject :=
  { technicalRules with matter := .dataTransmission, transferBetweenStateAuthoritiesAndRegister := .yes }

private def otherRulesExamples : List (String × String × OrdinanceSubject) := [
  ("technical-operation","Technische Führung des Unternehmensregisters ohne kapitalmarktrechtliche Daten",technicalRules),
  ("user-identification","Technische Einzelheiten zur Identifikation der registrierten Nutzer",
    { technicalRules with matter := .userRegistrationAndIdentification }),
  ("other-transmission","Übermittlungsformat für Daten außerhalb des Verhältnisses zu Landesbehörden",
    { technicalRules with matter := .dataTransmission }),
  ("data-review","Prüfung der eingereichten Rechnungslegungsdaten", { technicalRules with matter := .reviewOfSubmittedData }),
  ("retention","Löschungsfrist für im Unternehmensregister gespeicherte Daten",
    { technicalRules with matter := .deletionPeriod }),
  ("market-network","BaFin-Aufsicht bei Zusammenarbeit mit einem amtlichen EU- oder EWR-Speicherungssystem",marketRules),
  ("additional-services","Über die gesetzlichen Registeraufgaben hinausgehende Auskunftsdienstleistungen",
    { technicalRules with matter := .informationServices, servicesBeyondStatutoryOperation := .yes })
]

set_option maxRecDepth 8192

theorem a_qualified_appointment_requires_form_term_and_good_cause_rights :
    ordinary.authority.established ∧ withoutBundesrat.authority.established false ∧
    ordinary.limit.established ∧ indefinite.limit.established false ∧
    shortTerm.standardDuration.established false ∧ exceptionalTerm.standardDuration.established ∧
    !(exceptionalGroundOpen.standardDuration.established || exceptionalGroundOpen.standardDuration.established false) ∧
    noTerminationRights.cancellationRights.established false ∧
    noJudicialExperience.candidate.qualifies.established false := by decide

theorem authority_and_seal_follow_the_actual_appointment :
    (ordinary.officeHasAuthority qualified.identity).established ∧
    (terminated.officeHasAuthority qualified.identity).established false ∧
    (ordinary.sealForCertification qualified.identity .yes).established ∧
    (ordinary.sealForCertification qualified.identity .no).established false ∧
    (ordinary.sealRules .yes).established ∧ (withoutBundesrat.sealRules .yes).established false := by decide

theorem the_state_transfer_route_requires_consent_and_excludes_deviation :
    stateTransfer.stateTransfer.established ∧ stateWithoutConsent.stateTransfer.established false ∧
    deviation.prohibited.established ∧ otherStateProcedure.prohibited.established false ∧
    !(deviationOpen.prohibited.established || deviationOpen.prohibited.established false) ∧
    wrongTransferRoute.otherFederalRules.established false := by decide

theorem federal_rule_topics_require_consideration_of_data_purpose_and_finance :
    otherRulesExamples.all (fun (_, _, o) => o.otherFederalRules.established) = true ∧
    unapprovedMarketRules.financeCondition.established false ∧
    !(openMarketRules.financeCondition.established || openMarketRules.financeCondition.established false) ∧
    unsafeReuse.companyInterest.established false ∧ unsafeReuse.otherFederalRules.established false ∧
    unsupportedNetwork.otherFederalRules.established false := by decide

private def finding (id source outcome : String) (guard : Guard) : BGB.Branch String :=
  review.finding id [source] outcome guard

private def row (id description : String) (answers : List (BGB.Branch String)) : PackageCase :=
  ⟨"hgb-register-authority-" ++ id,description,answers,review.asOf.tick?,[],[]⟩

private def appointmentCase (id description : String) (a : Appointment) (certification : Evidence) : PackageCase :=
  row id description [
    finding "appointment" appointmentSource "Die Übertragungsverordnung erfüllt die Voraussetzungen der Ermächtigung" a.authority,
    finding "federal-justice-authority" federalAgencySource "Der Beliehene hat die Stellung einer Justizbehörde des Bundes"
      (a.officeHasAuthority qualified.identity),
    finding "official-seal" sealSource "Der Beliehene führt für die Beglaubigung im übertragenen Aufgabenbereich ein Dienstsiegel"
      (a.sealForCertification qualified.identity certification),
    finding "ordinance-for-official-seal" sealRulesSource "Die Übertragungsverordnung kann Einzelheiten zum Dienstsiegel regeln"
      (a.sealRules .yes),
    finding "fixed-term" termSource "Die Beleihung ist für einen begrenzten Zeitraum vorgesehen" a.limit,
    finding "standard-duration" minimumSource "Vorgesehene Dauer entspricht der Soll-Dauer oder einer tragfähig begründeten Ausnahme"
      a.standardDuration,
    finding "termination-for-good-cause" cancellationSource "Die Beleihung sieht Kündigungsrechte aus wichtigem Grund vor"
      a.cancellationRights,
    finding "qualifications-of-delegate" capacitySource "Der Empfänger erfüllt die persönlichen und sachlichen Anforderungen"
      a.candidate.qualifies]

private def stateCase (id description : String) (s : OrdinanceSubject) : PackageCase :=
  row id description [finding "state-transfer-rule" stateTransferSource
    "Regelung zu dieser Datenübermittlung ist von der Ermächtigung nach Absatz 2 gedeckt" s.stateTransfer]

private def deviationCase (id description : String) (d : StateDeviation) : PackageCase :=
  row id description [finding "state-deviation-prohibited" nonDerogationSource
    "Die konkrete landesrechtliche Abweichung von der Verfahrensregel ist ausgeschlossen" d.prohibited]

private def federalCase (id description : String) (s : OrdinanceSubject) : PackageCase :=
  row id description [
    finding "other-federal-rule" federalRuleSource "Die Regelung ist von der Verordnungsermächtigung nach Absatz 3 erfasst"
      s.otherFederalRules,
    finding "finance-ministry-condition" marketConsentSource "Die Voraussetzung des Einvernehmens ist in diesem Fall gewahrt"
      s.financeCondition,
    finding "company-interest" purposeSource "Schutzwürdiges Interesse gegen Zweckänderung ist angemessen berücksichtigt"
      s.companyInterest]

def cases : List PackageCase := [
  appointmentCase "ordinary-appointment" "Die Übertragungsverordnung mit Zustimmung des Bundesrates bestellt eine qualifizierte Gesellschaft mit Befristung und Kündigungsrechten." ordinary .yes,
  appointmentCase "no-bundesrat-consent" "Die Übertragungsverordnung ist ohne erforderliche Zustimmung des Bundesrates erlassen." withoutBundesrat .yes,
  appointmentCase "indefinite" "Die Beleihung ist unbefristet." indefinite .yes,
  appointmentCase "short-term-no-exception" "Die Beleihung dauert drei Jahre und ein Ausnahmegrund fehlt." shortTerm .yes,
  appointmentCase "short-term-exception" "Die begründete Ausnahme für die dreijährige Beleihung ist im Beispiel belegt." exceptionalTerm .yes,
  appointmentCase "short-term-open-exception" "Die rechtliche Tragfähigkeit des Ausnahmegrundes bleibt offen." exceptionalGroundOpen .yes,
  appointmentCase "no-judicial-publications" "Dem Bewerber fehlt Erfahrung mit der Veröffentlichung gerichtlicher Mitteilungen." noJudicialExperience .yes,
  appointmentCase "no-good-cause-termination" "Kündigungsrechte aus wichtigem Grund fehlen in der Beleihungsregelung." noTerminationRights .yes,
  appointmentCase "already-terminated" "Die Beleihung wurde bereits wirksam gekündigt." terminated .yes,
  appointmentCase "no-certification-use" "Das Dienstsiegel soll außerhalb der Beglaubigung verwendet werden." ordinary .no,
  stateCase "state-transfer-consent" "Das Bundesministerium regelt das Übermittlungsformat zwischen Landesbehörden und Register nach Zustimmung des Bundesrates." stateTransfer,
  stateCase "state-transfer-no-consent" "Für dasselbe Übermittlungsformat fehlt die Zustimmung des Bundesrates." stateWithoutConsent,
  deviationCase "same-procedure" "Ein Landesgesetz weicht von derselben bundesrechtlich geregelten Verfahrensfrage ab." deviation,
  deviationCase "other-procedure" "Die Landesregelung betrifft eine andere Verfahrensfrage." otherStateProcedure,
  deviationCase "procedure-open" "Deckungsgleichheit der Verfahrensfragen ist ungeklärt." deviationOpen
] ++ otherRulesExamples.map (fun (id, description, s) => federalCase id description s) ++ [
  federalCase "missing-finance-consent" "Für eine Regelung zu kapitalmarktrechtlichen Daten fehlt das erforderliche Einvernehmen." unapprovedMarketRules,
  federalCase "finance-consent-open" "Das Einvernehmen des Bundesministeriums der Finanzen ist nicht geklärt." openMarketRules,
  federalCase "inappropriate-secondary-use" "Die Verordnung berücksichtigt das Unternehmensinteresse gegen Zweckänderung nicht angemessen." unsafeReuse,
  federalCase "unofficial-storage-provider" "Die Zusammenarbeit betrifft kein amtlich bestelltes System der EU oder des EWR." unsupportedNetwork,
  federalCase "transfer-with-state-authority" "Die Verordnung nach Absatz 3 umfasst eine bereits unter Absatz 2 fallende Übermittlung." wrongTransferRoute
]

end GermanLegalLean.HGB.CompanyRegisterAuthority.Examples

namespace GermanLegalLean.HGB.CompanyRegisterAuthority

def package : BGB.Package :=
  ⟨"company-register-authority","Beleihung und Verordnungsermächtigungen nach § 9a HGB",Examples.cases⟩

end GermanLegalLean.HGB.CompanyRegisterAuthority
