import GermanLegalLean.Statutes.BGB.MarriageContractEffects
import GermanLegalLean.Statutes.BGB.MarriageContractPensions

namespace GermanLegalLean.BGB.MarriageContractCases

open FamilySupport MarriageContracts MarriageContractCare MarriageContractEffects MarriageContractPensions
open MarriageImpediments (Key)
open PerformanceBreach (Record)
open AvoidanceGrounds (Moment)

private def spouses : Key := ⟨"Ehe EA37","Clara Sattler","Rolf Simon"⟩
private def couple : Couple := ⟨spouses,200,500,.yes,.yes,.no⟩
private def contract : Contract := ⟨spouses,"Ehevertrag EV07",.known 200,500,.existing couple,.yes,.yes⟩
private def terms : Terms := ⟨contract.id,"Änderung des bisherigen Güterstands",.yes,[.endStatutory],.yes⟩
private def session := "Sitzung R61"
private def recording : JointRecording := ⟨contract.id,session,"Notarin Mara Roth","Niederschrift U97",
  ⟨spouses.first,spouses.first,session,.known 200,.yes⟩,⟨spouses.second,spouses.second,session,.known 200,.yes⟩,.yes⟩
private def form : FormRoute := .jointNotarial recording
private def separateOffer : FormRoute := .separateNotarial {
  declarations := .bilateral {} {},recordedOffer := .yes,offerRecordedAt := some 197,
  recordedAcceptance := .yes,acceptanceRecordedAt := some 200}
private def courtReplacement : FormRoute := .judicialSubstitute contract.id "Protokoll GS57"
  {judicialSettlement := .yes,declarationsInProtocol := .yes,protocolMeetsZPO := .yes} .yes
private def weddingLater : Contract := {contract with timing := .intended (.known 250) .yes}

private def oldReferral : Referral :=
  ⟨contract.id,"Verweisung R10","Außer Kraft getretene Güterstandsordnung für einen Vertrag ohne Übergangsfall",
    .domesticNoLongerInForce,.directlyDeterminesRegime,.yes⟩
private def foreignReferral : Referral :=
  {oldReferral with legalKind := .foreign,referencedCode := "Ausländisches Güterstandsrecht als Vertragsverweisung"}
private def pension : PensionArrangement := {
  contract := contract.id
  clause := "Versorgungsklausel K37"
  item := "Teil des jeweiligen Versorgungsausgleichs"
  kind := .fullyOrPartlyExcluded
  concernsPensionEqualizationInThisAgreement := .yes
  legallyDefinedArrangementScope := .yes
  form
  contentControlSatisfied := .yes
  exerciseControlSatisfied := .yes
  rights := .noTransfersOrEstablishment .yes
  remainingValidityAndEnforceability := .yes}
private def provider : ProviderApproval := ⟨pension.clause,"Träger P17","Anrecht PA19",.yes⟩
private def pensionTransfer : PensionArrangement := {pension with
  kind := .integratedIntoPropertyRules
  rights := .transferOrEstablish provider.pensionRight [provider] .yes .yes}

private def capable : PersonFacts :=
  ⟨some 58,.no,.no,.no,.no,.no⟩
private def unable : PersonFacts := {capable with pathologicalDisorder := .yes,freeChoiceExcluded := .yes}
private def party (name : String) : SpouseParticipation := ⟨name,name,.personally,capable,.noneApplicable .yes⟩
private def caretaker := "Gina Brück"
private def appointment : Appointment := ⟨contract.id,spouses.first,caretaker,"Betreuungsbeschluss B19",.yes,.yes⟩
private def reserved : Reservation := .ordered contract.id appointment.order "Vorbehalt A35" .yes
private def consent : Consent := ⟨contract.id,spouses.first,caretaker,"Betreuerzustimmung SZ8",.known 220,.yes⟩
private def approvedConsent : CourtApproval :=
  ⟨contract.id,spouses.first,caretaker,"Genehmigungsbeschluss G12",.guardianConsent consent.id,.known 235,.known 240,.yes⟩
private def actedWithConsent : SpouseParticipation :=
  {party spouses.first with care := .appointed appointment reserved ⟨some consent,.yes⟩ ⟨some approvedConsent,.yes⟩}
private def interestedAppointment : Appointment :=
  {appointment with noRepresentativeConflictInThisMatter := .no}
private def conflictedCare : SpouseParticipation := {actedWithConsent with
  care := .appointed interestedAppointment reserved ⟨some consent,.yes⟩ ⟨some approvedConsent,.yes⟩}
private def consentNoApproval : SpouseParticipation :=
  {party spouses.first with care := .appointed appointment reserved ⟨some consent,.yes⟩ ⟨none,.yes⟩}
private def consentUnknown : SpouseParticipation :=
  {party spouses.first with care := .appointed appointment reserved ⟨none,.unknown⟩ ⟨none,.unknown⟩}
private def representedApproval : CourtApproval := {approvedConsent with purpose := .representedConclusion}
private def incapacitatedSide : SpouseParticipation := {party spouses.first with
  formActor := caretaker
  participation := .byCaretaker caretaker
  atConclusion := unable
  care := .appointed appointment (.noApplicable .yes) ⟨none,.yes⟩ ⟨some representedApproval,.yes⟩}

private def altered := {terms with changes := [.excludeGainEqualization]}
private def chooseCommunity := {terms with changes := [.endStatutory,.chooseCommunity]}
private def agreement : OperativeAgreement :=
  ⟨contract,terms,form,party spouses.first,party spouses.second,.noRestrictiveReferrals .yes,.known 200,.yes,.yes,.yes⟩
private def reservedAgreement : OperativeAgreement := {agreement with
  terms := altered
  first := actedWithConsent
  begins := .known 240}
private def incapacitatedAgreement : OperativeAgreement := {agreement with
  first := incapacitatedSide
  form := .jointNotarial {recording with first.actor := caretaker}
  begins := .known 240}

private def shop := "Rosa Keller GmbH"
private def business : ProtectedSituation := .transaction "Geschäft D41" (.known 280) .yes
private def judgment : ProtectedSituation := .judgment "Urteil J17" "Verfahren E62" (.known 300) (.known 360) (.known 390) .yes
private def objection : ThirdPartyDefense :=
  ⟨contract.id,spouses.first,shop,"Zugeordnete güterrechtliche Einwendung",.yes,business,
    ⟨contract.id,business.id,shop,280,.yes,.no⟩⟩
private def objectionJudgment : ThirdPartyDefense := {objection with
  target := judgment
  knowledge := ⟨contract.id,judgment.id,shop,300,.no,.yes⟩}
private def calendar (year : Std.Time.Year.Offset) (month : Std.Time.Month.Ordinal) (day : Std.Time.Day.Ordinal) : Moment :=
  ⟨Std.Time.PlainDate.ofYearMonthDayClip year month day,0⟩
private def tick (m : Moment) : Tick := m.tick?.getD 0
private def closingBeforeRegistryAbolition := tick (calendar 2022 12 20)
private def historicAsOf := tick (calendar 2038 1 5)
private def recovery : OperativeAgreement :=
  {agreement with
    contract := {contract with
      signed := .known closingBeforeRegistryAbolition
      asOf := historicAsOf
      timing := .existing {couple with atTime := closingBeforeRegistryAbolition,asOf := historicAsOf}}
    form := .jointNotarial {recording with
      first.presentAt := .known closingBeforeRegistryAbolition
      second.presentAt := .known closingBeforeRegistryAbolition}
    begins := .known closingBeforeRegistryAbolition}
private def previousBusiness (m : Moment) : ThirdPartyDefense :=
  {objection with
    target := .transaction business.id (.known (tick m)) .yes
    knowledge.atTime := tick m
    knowledge.knewExistenceOfAgreement := .no}
private def oldEntry (relevant invoked : Moment) (situation : String := business.id) : LegacyRegistration :=
  ⟨contract.id,situation,"Archivblatt GR62",.known (tick (calendar 2022 12 22)),relevant,invoked,.yes,.yes⟩
private def lastBusinessDay := calendar 2027 12 31
private def firstDayOutside := calendar 2028 1 1
private def asserted := calendar 2028 4 1
private def subsequentJudgment : ThirdPartyDefense := {objectionJudgment with
  target := .judgment judgment.id "Verfahren E62" (.known (tick lastBusinessDay))
    (.known (tick (calendar 2028 2 4))) (.known (tick (calendar 2028 3 7))) .yes
  knowledge.atTime := tick lastBusinessDay
  knowledge.grosslyNegligentlyUnawareOfExistence := .no}
private def management : ManagementTransfer :=
  ⟨{couple with atTime := 410},"Verwaltungsüberlassung M95","Beteiligung aus dem Einzelvermögen",
    spouses.first,spouses.second,.known 285,.yes⟩
private def restriction := ManagementRestriction.byContract agreement management.id .yes

private def row (rows : List (Branch String)) (name : String) : Bool :=
  rows.any (fun b => b.id == name && b.supported)
private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def separationAtStatutoryEnd := "guetertrennung-bei-ausschluss-oder-aufhebung-des-gesetzlichen-gueterstands"
private def separationAtOtherChanges := "guetertrennung-bei-ausschluss-der-ausgleichsforderung-oder-aufhebung-der-guetergemeinschaft"
private def communityRule := "vereinbarte-guetergemeinschaft-nach-den-nachfolgenden-vorschriften"

set_option maxRecDepth 28000
set_option maxHeartbeats 42000000

theorem spouses_may_sign_for_existing_or_intended_marriage_with_distinct_effect_dates :
    let prospective := {agreement with contract := weddingLater}
    (terms.bound contract contractualFreedomSource).established ∧
    row (terms.rules contract) "gueterstand-auch-nach-eheschliessung-veraenderbar" ∧
    (terms.bound weddingLater contractualFreedomSource).established ∧
    (weddingLater.marriageInEffect contractualFreedomSource 245).established false ∧
    (weddingLater.marriageInEffect contractualFreedomSource 250).established ∧
    (prospective.applies 280 statutorySeparationSource).established false ∧
    ({prospective with begins := .known 250}.applies 280 statutorySeparationSource).established ∧
    ({terms with contract := "Fremde Urkunde"}.bound contract contractualFreedomSource).established false := by decide

theorem former_or_foreign_legislation_cannot_be_designated_by_reference_for_the_internal_regime :
    row (oldReferral.rules contract) "gueterstand-durch-ausser-kraft-getretenes-recht-nicht-bestimmbar" ∧
    row (foreignReferral.rules contract) "gueterstand-durch-auslaendisches-recht-nicht-bestimmbar" ∧
    !(row ({foreignReferral with function := .incorporatedPartiesOwnTerm .yes}.rules contract)
      "gueterstand-durch-auslaendisches-recht-nicht-bestimmbar") ∧
    openGuard ({foreignReferral with function := .seeksIndependentConflictOfLawsChoice}.restricts contract foreignSource (fun _ => true)) ∧
    ({agreement with law := .individualReferral foreignReferral .yes}.applies 290 foreignSource).established false := by decide

theorem simultaneous_attendance_and_same_notarial_record_differ_from_separate_recordings :
    (form.satisfied contract).established ∧
    row (form.rules contract) "beide-vertragsseiten-gleichzeitig-bei-abschluss-anwesend" ∧
    (FormRoute.satisfied (.jointNotarial {recording with second.presentAt := .known 201}) contract).established false ∧
    (FormRoute.satisfied (.jointNotarial {recording with declarationsDulyRecordedTogether := .no}) contract).established false ∧
    (separateOffer.satisfied contract).established false ∧ (courtReplacement.satisfied contract).established := by decide

theorem pension_binding_depends_on_controls_and_each_provider_consent :
    let withheld := RightsPlan.transferOrEstablish provider.pensionRight [{provider with effectiveConsent := .no}] .yes .yes
    (pension.referred contract).established ∧ (pension.courtBound contract).established ∧
    (pensionTransfer.courtBound contract).established ∧
    ({pension with contentControlSatisfied := .no}.courtBound contract).established false ∧
    openGuard ({pension with exerciseControlSatisfied := .unknown}.courtBound contract) ∧
    ({pensionTransfer with rights := withheld}.courtBound contract).established false ∧
    ({pensionTransfer with rights := .transferOrEstablish provider.pensionRight [provider] .yes .no}.courtBound contract).established false ∧
    (pension.courtBound {contract with id := "Andere Urkunde"}).established false := by decide

theorem adult_party_with_reservation_needs_consent_and_court_only_for_specified_changes :
    (actedWithConsent.reservationConsent contract).established ∧
    (actedWithConsent.accepts contract altered 260).established ∧
    (consentNoApproval.accepts contract altered 260).established false ∧
    (consentNoApproval.accepts contract {terms with changes := [.modifyStatutory]} 260).established ∧
    openGuard (consentUnknown.accepts contract altered 260) ∧
    (reservedAgreement.applies 237 extendedSeparationSource).established false ∧
    (reservedAgreement.applies 240 extendedSeparationSource).established := by decide

theorem representative_conflict_cannot_negate_the_ordered_reservation :
    (conflictedCare.reservationConsent contract).established ∧
    (conflictedCare.consentAdequate contract altered 260).established false ∧
    (conflictedCare.accepts contract altered 260).established false := by decide

theorem caretaker_of_incapable_spouse_needs_a_matching_order_and_cannot_change_community :
    (incapacitatedAgreement.applies 260 extendedSeparationSource).established ∧
    row (({incapacitatedSide with atConclusion := capable}).rules contract altered)
      "betreuer-kann-ehevertrag-fuer-geschaeftsfaehigen-nicht-abschliessen" ∧
    ({incapacitatedSide with atConclusion := capable}.accepts contract altered 260).established false ∧
    (incapacitatedSide.accepts contract chooseCommunity 260).established false ∧
    ({incapacitatedSide with care := .appointed appointment (.noApplicable .yes) ⟨none,.yes⟩ ⟨some approvedConsent,.yes⟩}.accepts
      contract altered 260).established false ∧
    row (incapacitatedSide.rules contract chooseCommunity)
      "betreuer-kann-fuer-geschaeftsunfaehigen-keine-guetergemeinschaft-aendern" := by decide

theorem defenses_against_transactions_or_judgments_use_their_own_knowledge_cutoffs :
    (objection.allowed agreement).established ∧ (objectionJudgment.allowed agreement).established ∧
    openGuard ({objectionJudgment with knowledge.atTime := 390}.allowed agreement) ∧
    openGuard ({objectionJudgment with knowledge.third := "Andere Person"}.allowed agreement) ∧
    ({objection with knowledge.knewExistenceOfAgreement := .no}.allowed agreement).established false ∧
    openGuard ({objection with knowledge.knewExistenceOfAgreement := .unknown}.allowed agreement) ∧
    ({objection with knowledge.grosslyNegligentlyUnawareOfExistence := .yes}.allowed agreement).gaps.any
      (·.evidence == Evidence.disputed) ∧
    openGuard ({objectionJudgment with target := .judgment judgment.id "Verfahren E62" (.known 300) (.known 360) {} .yes}.allowed agreement) := by decide

theorem retained_registry_entry_distinguishes_the_transitional_cutoff_and_time_of_assertion :
    let working := oldEntry lastBusinessDay asserted
    (working.supports (previousBusiness lastBusinessDay) recovery).established ∧
    ((previousBusiness lastBusinessDay).allowed recovery).established false ∧
    ((oldEntry firstDayOutside asserted).supports (previousBusiness firstDayOutside) recovery).established false ∧
    ((oldEntry lastBusinessDay (calendar 2038 1 1)).supports (previousBusiness lastBusinessDay) recovery).established false ∧
    (working.supports (previousBusiness firstDayOutside) recovery).established false ∧
    ({working with recorded := .known (tick (calendar 2024 1 3))}.supports
      (previousBusiness lastBusinessDay) recovery).established false ∧
    ({working with legallyRetainsItsEffect := .no}.supports (previousBusiness lastBusinessDay) recovery).established false ∧
    ((oldEntry lastBusinessDay asserted judgment.id).supports subsequentJudgment recovery).established ∧
    ((oldEntry lastBusinessDay (calendar 2028 3 1) judgment.id).supports subsequentJudgment recovery).established false := by decide

theorem informal_restriction_or_good_cause_leaves_revocation_available_in_its_own_scope :
    row (management.rules (.onlyInformal "Einfacher Brief" .yes) .no) "widerruf-der-vermoegensverwaltung-im-regelfall-zulaessig" ∧
    !(row (management.rules restriction .no) "widerruf-der-vermoegensverwaltung-im-regelfall-zulaessig") ∧
    row (management.rules restriction .yes) "widerruf-der-verwaltung-aus-wichtigem-grund-zulaessig" ∧
    row (management.rules .unknown .yes) "widerruf-der-verwaltung-aus-wichtigem-grund-zulaessig" ∧
    !(row (management.rules .unknown .no) "widerruf-der-vermoegensverwaltung-im-regelfall-zulaessig") := by decide

theorem statutory_separation_and_choice_of_community_depend_on_different_terms :
    row (agreement.regimeRules (.noDifferent .yes)) separationAtStatutoryEnd ∧
    row (reservedAgreement.regimeRules (.noDifferent .yes)) separationAtOtherChanges ∧
    row ({agreement with terms.changes := [.endCommunity]}.regimeRules (.noDifferent .yes)) separationAtOtherChanges ∧
    let chosen := {agreement with terms := chooseCommunity}
    row (chosen.regimeRules (.providesDifferent "Gütergemeinschaft" .yes)) communityRule ∧
    !(row (chosen.regimeRules (.providesDifferent "Gütergemeinschaft" .yes)) separationAtStatutoryEnd) ∧
    !(row (agreement.regimeRules .unknown) separationAtStatutoryEnd) ∧
    !(row ({agreement with earlierRegimeFitsTheIdentifiedChange := .no}.regimeRules (.noDifferent .yes)) separationAtStatutoryEnd) := by decide

theorem positively_agreed_community_cannot_be_combined_with_a_confirmed_statutory_default :
    let chosen := {agreement with terms := chooseCommunity}
    let rows := chosen.regimeRules (.providesDifferent "Gütergemeinschaft" .no)
    row rows communityRule ∧ !(row rows separationAtStatutoryEnd) ∧
    rows.any (fun result => result.id == separationAtStatutoryEnd && result.guard.gaps.any (·.evidence == .disputed)) := by decide

private def demo (id description : String) (rules : List (Branch String)) (asOf : Tick := contract.asOf) : PackageCase :=
  ⟨"EHV-" ++ id,description,rules,some asOf,[],[]⟩

def cases : List PackageCase := [
  demo "SPAETERER-EHEVERTRAG" "Die Ehegatten ändern durch den ordnungsgemäß beurkundeten Ehevertrag den bisherigen Güterstand."
    (terms.rules contract ++ form.rules contract),
  demo "VERTRAG-FUER-KUENFTIGE-EHE" "Der Vertrag wird für diese konkret beabsichtigte Ehe vor ihrer späteren Eingehung geschlossen."
    (terms.rules weddingLater ++
      {agreement with contract := weddingLater,begins := .known 250}.regimeRules (.noDifferent .yes)),
  demo "UNZUTREFFENDER-WIRKUNGSBEGINN-VOR-EHE" "Die Ehe schließt an eine früher beurkundete Vereinbarung an. Ein Prüfbeleg gibt den Güterstandswechsel bereits für den früheren Vertragstag an."
    ({agreement with contract := weddingLater}.regimeRules (.noDifferent .yes)),
  demo "NICHT-MEHR-GELTENDES-RECHT" "Der Güterstand soll durch Verweisung auf eine im konkreten Fall nicht mehr geltende Regelung bestimmt werden."
    (oldReferral.rules contract),
  demo "AUSLAENDISCHES-RECHT-ALS-VERWEISUNG" "Die Regelung verwendet ausländisches Recht als innerstaatliche Verweisung zur Bestimmung des Güterstands."
    (foreignReferral.rules contract),
  demo "KOLLISIONSRECHTLICHE-RECHTSWAHL" "Die Bezugnahme beansprucht, auf einer eigenständigen kollisionsrechtlichen Rechtswahl zu beruhen. Diese Beurteilung bleibt offen."
    ({foreignReferral with function := .seeksIndependentConflictOfLawsChoice}.rules contract),
  demo "ANGEBOT-UND-ANNAHME-GETRENNT-BEURKUNDET" "Angebot und Annahme wurden an verschiedenen Tagen beurkundet."
    (separateOffer.rules contract),
  demo "GERICHTLICHER-FORMERSATZ" "Der familiengerichtliche Vergleich erfasst den Vertrag. Die Anwendung des § 127a auf diese Konstellation ist bestätigt."
    (courtReplacement.rules contract),
  demo "VERSORGUNGSAUSGLEICH-KONTROLLE-BESTANDEN" "Eine im Ehevertrag formgerecht getroffene Teilvereinbarung hält der Inhalts- und Ausübungskontrolle stand."
    (pension.rules contract),
  demo "VERSORGUNGSAUSGLEICH-TRAEGERZUSTIMMUNG" "Die beabsichtigte Übertragung des Anrechts ist gesetzlich zugelassen und der betroffene Versorgungsträger hat zugestimmt."
    (pensionTransfer.rules contract),
  demo "VERSORGUNGSAUSGLEICH-AUSUEBUNGSKONTROLLE-OFFEN" "Die weitere Ausübungskontrolle ist für die Versorgungsausgleichsabrede noch offen."
    ({pension with exerciseControlSatisfied := .unknown}.rules contract),
  demo "EINWILLIGUNGSVORBEHALT-UND-GERICHTLICHE-GENEHMIGUNG" "Für den eigenen Abschluss besteht ein Einwilligungsvorbehalt. Die Zustimmung zur Ausschlussklausel wurde später wirksam genehmigt."
    (actedWithConsent.rules contract altered ++ reservedAgreement.regimeRules (.noDifferent .yes)),
  demo "GENEHMIGUNG-DER-ZUSTIMMUNG-FEHLT" "Der Betreuer hat der Ausschlussklausel zugestimmt. Die erforderliche Genehmigung des Betreuungsgerichts fehlt."
    (consentNoApproval.rules contract altered ++ {reservedAgreement with first := consentNoApproval}.regimeRules (.noDifferent .yes)),
  demo "INTERESSENKONFLIKT-TROTZ-EINWILLIGUNGSVORBEHALT" "Der Einwilligungsvorbehalt ist angeordnet. Beim handelnden Betreuer steht der konkreten Zustimmung ein Interessenkonflikt entgegen."
    (conflictedCare.rules contract altered ++ {reservedAgreement with first := conflictedCare}.regimeRules (.noDifferent .yes)),
  demo "BETREUER-HANDELT-FUER-GESCHAEFTSFAEHIGEN" "Ein geschäftsfähiger Ehegatte wird beim eigenen Ehevertrag durch seinen Betreuer vertreten."
    ({incapacitatedSide with atConclusion := capable}.rules contract altered),
  demo "BETREUER-HANDELT-FUER-GESCHAEFTSUNFAEHIGEN" "Die beurkundete Erklärung des Betreuers für den geschäftsunfähigen Ehegatten ist für gerade diesen Ehevertrag genehmigt."
    (incapacitatedSide.rules contract terms ++ incapacitatedAgreement.regimeRules (.noDifferent .yes)),
  demo "BETREUER-DARF-GUETERGEMEINSCHAFT-NICHT-VEREINBAREN" "Die Klausel des vertretungsweise geschlossenen Vertrags würde Gütergemeinschaft begründen."
    (incapacitatedSide.rules contract chooseCommunity),
  demo "DRITTER-KENNT-EHEVERTRAG-BEI-GESCHAEFT" "Der Dritte kennt das Vorhandensein des Ehevertrags bei Vornahme des Rechtsgeschäfts."
    [objection.rule agreement],
  demo "DRITTER-WEISS-ERST-NACH-RECHTSHAENGIGKEIT" "Kenntnis ist erst mit späterer Rechtskraft geprüft. Relevant ist der Eintritt der Rechtshängigkeit."
    [{objectionJudgment with knowledge.atTime := 390}.rule agreement],
  demo "DRITTER-BEI-RECHTSHAENGIGKEIT-GROB-FAHRLAESSIG" "Beim Eintritt der Rechtshängigkeit blieb dem Dritten der Ehevertrag aufgrund grober Fahrlässigkeit unbekannt. Das Urteil ist rechtskräftig."
    [objectionJudgment.rule agreement],
  demo "GUETERRECHTSREGISTER-VOR-DEM-STICHTAG" "Für das Rechtsgeschäft am 31. Dezember 2027 ist die fortwirkende Eintragung im alten Register belegt. Der Dritte kennt die Eintragung und den Vertrag beim Geschäft nicht."
    [(previousBusiness lastBusinessDay).rule recovery,
      (oldEntry lastBusinessDay asserted).rule (previousBusiness lastBusinessDay) recovery] historicAsOf,
  demo "GUETERRECHTSREGISTER-AB-DEM-STICHTAG" "Für das Rechtsgeschäft am 1. Januar 2028 liegt dieselbe alte Registereintragung vor."
    [(previousBusiness firstDayOutside).rule recovery,
      (oldEntry firstDayOutside asserted).rule (previousBusiness firstDayOutside) recovery] historicAsOf,
  demo "GUETERRECHTSREGISTER-RECHTSHAENGIGKEIT-VOR-STICHTAG" "Der Rechtsstreit ist 2027 rechtshängig. Das Urteil wird erst 2028 rechtskräftig. Die alte Eintragung wirkt für die konkrete Einwendung fort."
    [subsequentJudgment.rule recovery,(oldEntry lastBusinessDay asserted judgment.id).rule subsequentJudgment recovery] historicAsOf,
  demo "GUETERRECHTSREGISTER-UNPASSENDE-NEUBUCHUNG" "Die behauptete erste Registerbuchung lag im Jahr 2024, also nach der Registerabschaffung."
    [{oldEntry lastBusinessDay asserted with recorded := .known (tick (calendar 2024 1 3))}.rule
      (previousBusiness lastBusinessDay) recovery] historicAsOf,
  demo "INFORMELLE-WIDERRUFSBESCHRAENKUNG" "Die Überlassung zur Verwaltung wird durch einen einfachen Brief eingeschränkt."
    (management.rules (.onlyInformal "Einfacher Brief" .yes) .no),
  demo "EHEVERTRAGLICHE-WIDERRUFSBESCHRAENKUNG-UND-WICHTIGER-GRUND" "Der Ehevertrag enthält eine auf diese Vermögensverwaltung bezogene Einschränkung. Ein wichtiger Grund für den Widerruf ist festgestellt."
    (management.rules restriction .yes),
  demo "GUETERSTAND-AUFGEHOBEN" "Der bisherige gesetzliche Güterstand ist wirksam aufgehoben. Eine abweichende Regelung fehlt nach Prüfung der vollständigen Abrede."
    (agreement.regimeRules (.noDifferent .yes)),
  demo "GUETERGEMEINSCHAFT-WIRKSAM-VEREINBART" "Die Vertragsseiten ordnen für die Ehe wirksam Gütergemeinschaft an."
    ({agreement with terms := chooseCommunity}.regimeRules (.providesDifferent "Gütergemeinschaft" .yes)),
  demo "WIDERSPRUCH-ZUR-ABWEICHENDEN-REGELUNG" "Die Vertragsurkunde enthält eine positiv ermittelte Vereinbarung der Gütergemeinschaft. Ein anderer Prüfbeleg verneint eine abweichende Regelung zum bisherigen Güterstand."
    ({agreement with terms := chooseCommunity}.regimeRules (.providesDifferent "Gütergemeinschaft" .no)),
  demo "AUFHEBUNG-DER-GUETERGEMEINSCHAFT" "Eine bestehende Gütergemeinschaft wird wirksam aufgehoben. Die Ehegatten treffen dazu keine abweichende Regelung."
    ({agreement with terms.changes := [.endCommunity]}.regimeRules (.noDifferent .yes))]

def package : Package :=
  ⟨"marriage-contracts","Ehevertrag, Betreuung, Drittwirkung und Wahl des Güterstands (§§ 1408–1415 BGB)",cases⟩

end GermanLegalLean.BGB.MarriageContractCases
