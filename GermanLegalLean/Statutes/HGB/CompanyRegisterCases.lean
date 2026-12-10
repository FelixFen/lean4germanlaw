import GermanLegalLean.Statutes.HGB.CompanyRegister

namespace GermanLegalLean.HGB.CompanyRegister.Examples

open BGB (Package PackageCase)
open BGB.AvoidanceGrounds (Moment)

def review : Assessment :=
  ⟨"UR · Vorgang 8b",CommercialBusiness.Examples.evaluation,.yes⟩

def appointment : Delegation := {
  delegate := "Bundesanzeiger Verlag GmbH · AG Köln HRB 31248"
  takesEffect := .occurred ⟨date("2007-01-01"),0⟩
  lastDay := ⟨date("2031-12-31"),86399⟩
  earlierTermination := .absent
  coversRegister := .yes
}

def delegated : Operation := ⟨review,.delegate appointment.delegate,.yes,some appointment,.unknown⟩
def ministry : Operation := ⟨review,.federalMinistry,.yes,none,.yes⟩
def openDelegation : Operation := { ministry with noApplicableDelegation := .unknown }
def foreignOperator : Operation := { delegated with claimedOperator := .delegate "Andere GmbH" }

def input (kind : DataClass) : Datum := {
  assessment := review
  kind := kind
  qualifiedOrigin := .yes
  publiclyIssued := .yes
  permanentDeposit := .no
  samePublicationVia7 := .no
  samePublicationVia9 := .no
  insolvencyPartTen := .no
  reportingPeriod := .outsideTransition
}

def accounting : Datum :=
  { input (.accounting .hgb) with reportingPeriod := .annualPeriod (some ⟨date("2022-01-01"),0⟩) false }
def deposit : Datum := { accounting with permanentDeposit := .yes, publiclyIssued := .no }
def withoutPeriod : Datum := { accounting with reportingPeriod := .annualPeriod none false }
def oldAccounts : Datum :=
  { accounting with reportingPeriod := .annualPeriod (some ⟨date("2021-12-31"),0⟩) false }

def civilPartnership : Datum := input (.registerData .civilPartnership .filedDocument)
def publicMarket : Datum := input (.publicMarketInformation ⟨46,some 2,none⟩)
def duplicateInformation : Datum := { publicMarket with samePublicationVia7 := .yes }
def notice : Datum := input .noticeToBaFin
def duplicateNotice : Datum := { notice with samePublicationVia9 := .yes }
def openDuplicate : Datum := { notice with samePublicationVia7 := .unknown }
def gazetteMarket : Datum := input (.marketGazettePublication .wpueg .supervisoryBoard)
def forum : Datum := input .shareholdersForum
def insolvency : Datum := input .insolvencyCourtNotice
def partTen : Datum := { insolvency with insolvencyPartTen := .yes }
def bafinNotice : Datum := input (.bafinSecuritiesNotice ⟨109,some 3,some 2⟩)
def wrongBafinSentence : Datum := input (.bafinSecuritiesNotice ⟨109,some 3,some 1⟩)

def filer : Filing := {
  datum := accounting
  transmitter := .disclosureDebtor "Gesellschaft A"
  obligatedParty := "Gesellschaft A"
}

def commissioned : Filing :=
  { filer with datum := deposit, transmitter := .commissionedThirdParty "Agentur A", agentCommissionedForDatum := .yes }
def uncommissioned : Filing := { commissioned with agentCommissionedForDatum := .no }
def gazette : Filing := { datum := gazetteMarket, transmitter := .gazetteOperator }
def bafin : Filing := { datum := bafinNotice, transmitter := .bafin }
def state : Filing := {
  datum := civilPartnership
  transmitter := .stateJusticeAdministration "Land A"
  responsibleState := "Land A"
  neededForOriginalAccess := .yes
}
def stateWithoutNeed : Filing := { state with neededForOriginalAccess := .no }
def reuse : ReuseOfStateData :=
  ⟨state,.occurred review.asOf,.matchSubmission .shareholdersForum,.yes⟩
def secondaryUse : ReuseOfStateData := { reuse with purpose := .other }
def noReceipt : ReuseOfStateData := { reuse with receivedUnderSentenceTwo := .absent }

def supervision : MarketOversight := {
  assessment := review
  reference := ⟨116,some 2,none⟩
  obligation := .yes
  enforcementSuitable := .yes
  enforcementNecessary := .yes
  transmission := .incomplete
}
def withProperFiling : MarketOversight := { supervision with transmission := .proper }
def outsideSupervision : MarketOversight := { supervision with reference := ⟨116,some 3,none⟩ }
def openEnforcement : MarketOversight := {
  supervision with enforcementNecessary := .unknown, transmission := .disputed
}

def paperRequest : ServiceRequest :=
  ⟨accounting,.print .no,.occurred review.asOf,.yes⟩
def waivedPrint : ServiceRequest := { paperRequest with service := .print .yes }
def electronicRequest : ServiceRequest := { paperRequest with service := .certifyElectronic .yes }
def noTrustService : ServiceRequest := { electronicRequest with service := .certifyElectronic .no }
def depositCertification : ServiceRequest := { electronicRequest with datum := deposit }

set_option maxRecDepth 8192

theorem operation_follows_the_effective_designation :
    ministry.electronicOperation.established ∧ delegated.electronicOperation.established ∧
    !(openDelegation.electronicOperation.established || openDelegation.electronicOperation.established false) ∧
    foreignOperator.electronicOperation.established false := by decide

private def publicExamples : List (String × String × Datum) := [
  ("commercial-entry","Eintragung im Handelsregister",input (.registerData .commercial .entry)),
  ("cooperative-document","Zum Genossenschaftsregister eingereichtes Dokument",
    input (.registerData .cooperative .filedDocument)),
  ("company-document","Zum Gesellschaftsregister eingereichtes Dokument",civilPartnership),
  ("partnership-entry","Eintragung im Partnerschaftsregister",
    input (.registerData .professionalPartnership .entry)),
  ("accounting","Offengelegte Rechnungslegung für ein am 1. Januar 2022 begonnenes Geschäftsjahr",accounting),
  ("company-law-notice","Gesellschaftsrechtliche Bekanntmachung im Bundesanzeiger",input .companyLawGazetteNotice),
  ("shareholders-forum","Veröffentlichte Eintragung im Aktionärsforum nach § 127a AktG",forum),
  ("market-gazette","Veröffentlichung des Aufsichtsrats nach dem WpÜG im Bundesanzeiger",gazetteMarket),
  ("fund-notice","Bekanntmachung einer extern verwalteten Investmentgesellschaft nach dem KAGB im Bundesanzeiger",
    input (.fundGazetteNotice .kagb .externallyManagedInvestmentCompany)),
  ("wps-information","Öffentliche Information nach § 46 Abs. 2 WpHG ohne Einstellung über Nr. 7",publicMarket),
  ("bafin-notification","Mitteilung an die BaFin für eine über Nr. 7 und 9 noch nicht eingestellte Veröffentlichung",notice),
  ("insolvency-notice","Bekanntmachung des Insolvenzgerichts nach § 9 InsO außerhalb des Zehnten Teils",insolvency),
  ("civil-partnership-notice","Registerbekanntmachung aus dem Gesellschaftsregister",
    input (.registerNotice .civilPartnership)),
  ("bafin-notice","BaFin-Bekanntmachung nach § 109 Abs. 3 Satz 2 WpHG",bafinNotice),
  ("bafin-asset-notice","BaFin-Bekanntmachung nach § 31 Abs. 4 VermAnlG",input .bafinAssetInvestmentNotice)
]

theorem public_categories_are_accessible :
    publicExamples.all (fun (_, _, datum) => datum.websiteAccess.established) = true := by decide

theorem website_access_requires_the_claimed_statutory_origin :
    publicExamples.all (fun (_, _, datum) =>
      ({ datum with qualifiedOrigin := .no } : Datum).websiteAccess.established false) = true := by decide

theorem access_respects_deposit_duplicates_and_the_applicable_version :
    deposit.websiteAccess.established false ∧ oldAccounts.websiteAccess.established false ∧
    !(withoutPeriod.websiteAccess.established || withoutPeriod.websiteAccess.established false) ∧
    duplicateInformation.websiteAccess.established false ∧ duplicateNotice.websiteAccess.established false ∧
    !(openDuplicate.websiteAccess.established || openDuplicate.websiteAccess.established false) ∧
    partTen.websiteAccess.established false ∧ wrongBafinSentence.websiteAccess.established false := by decide

theorem transmitting_parties_are_bound_to_the_route :
    gazette.gazetteDuty.established ∧ filer.responsibleFilerDuty.established ∧
    commissioned.responsibleFilerDuty.established ∧ uncommissioned.responsibleFilerDuty.established false ∧
    bafin.bafinDuty.established ∧ state.stateTransmission.established ∧
    stateWithoutNeed.stateTransmission.established false := by decide

theorem state_data_are_reused_only_for_the_required_matching :
    reuse.discloseToGazette.established ∧ reuse.gazetteUseAllowed.established ∧
    secondaryUse.discloseToGazette.established false ∧ secondaryUse.gazetteUseAllowed.established false ∧
    noReceipt.discloseToGazette.established false := by decide

theorem supervision_separates_monitoring_orders_and_default :
    supervision.monitor.established ∧ outsideSupervision.monitor.established false ∧
    outsideSupervision.enforcementOrder.established false ∧ supervision.enforcementOrder.established ∧
    supervision.substituteAtDebtorCost.established ∧ withProperFiling.substituteAtDebtorCost.established false ∧
    openEnforcement.monitor.established ∧ !openEnforcement.enforcementOrder.established ∧
    !(openEnforcement.substituteAtDebtorCost.established || openEnforcement.substituteAtDebtorCost.established false) ∧
    (supervision.correspondingPower ⟨6,some 3,some 3⟩ .yes).established ∧
    (supervision.correspondingPower ⟨6,some 3,some 2⟩ .yes).established false := by decide

theorem copies_and_exchange_have_separate_conditions :
    paperRequest.officialPrintRequired.established ∧ waivedPrint.eligible.established ∧
    waivedPrint.officialPrintRequired.established false ∧ electronicRequest.electronicCertification.established ∧
    noTrustService.electronicCertification.established false ∧
    depositCertification.electronicCertification.established false ∧
    (delegated.informationExchange .yes).established ∧
    (delegated.informationExchange .no).established false := by decide

private def registerCase (id description : String) (a : Assessment)
    (findings : List (BGB.Branch String)) : PackageCase :=
  ⟨"hgb-company-register-" ++ id,description,findings,a.asOf.tick?,[],[]⟩

private def operationCase (id description : String) (o : Operation) : PackageCase :=
  registerCase id description o.assessment [
    o.assessment.finding "electronic-company-register" [operatorSource]
      "Die geprüfte Stelle führt das Unternehmensregister elektronisch in ihrer Zuständigkeit" o.electronicOperation]

private def accessCase (id description : String) (d : Datum) : PackageCase :=
  registerCase id description d.assessment [
    d.assessment.finding "company-register-website-access" [accessSource, d.kind.source]
      "Daten sind über die Internetseite des Unternehmensregisters zugänglich zu machen" d.websiteAccess]

private def filingCase (id description : String) (f : Filing) : PackageCase :=
  let a := f.datum.assessment
  registerCase id description a [
    a.finding "gazette-transmission" [gazetteSource] "Übermittlung durch den Betreiber des Bundesanzeigers" f.gazetteDuty,
    a.finding "filer-transmission" [filerSource] "Übermittlung durch den Verpflichteten oder seinen beauftragten Dritten"
      f.responsibleFilerDuty,
    a.finding "bafin-transmission" [authoritySource] "Übermittlung der eigenen Bekanntmachung durch die BaFin" f.bafinDuty,
    a.finding "state-transmission" [statesSource] "Erforderliche Übermittlung durch die zuständige Landesjustizverwaltung"
      f.stateTransmission]

private def reuseCase (id description : String) (r : ReuseOfStateData) : PackageCase :=
  let a := r.filing.datum.assessment
  registerCase id description a [
    a.finding "disclose-state-data-to-gazette" [matchingSource] "Bereitstellung der erforderlichen Zuordnungsdaten"
      r.discloseToGazette,
    a.finding "gazette-may-use-state-data" [purposeSource] "Verwendung im Rahmen der gebundenen Zuordnungsaufgabe"
      r.gazetteUseAllowed]

private def oversightCase (id description : String) (m : MarketOversight)
    (reference : WpHGReference) : PackageCase :=
  registerCase id description m.assessment [
    m.assessment.finding "bafin-oversight" [oversightSource] "Übermittlung unterliegt der BaFin-Überwachung" m.monitor,
    m.assessment.finding "bafin-enforcement-order" [orderSource] "BaFin kann die konkrete Anordnung treffen"
      m.enforcementOrder,
    m.assessment.finding "bafin-substitute-transmission" [substituteSource]
      "BaFin kann die Übermittlung auf Kosten des Pflichtigen vornehmen" m.substituteAtDebtorCost,
    m.assessment.finding "bafin-corresponding-power" [correspondingSource]
      "Die bezeichnete WpHG-Regel ist im Rahmen dieser Aufsicht entsprechend anwendbar"
      (m.correspondingPower reference .yes)]

private def serviceCase (id description : String) (r : ServiceRequest) : PackageCase :=
  let a := r.datum.assessment
  registerCase id description a [
    a.finding "accounting-document-service" [copiesSource] "Beantragte Unterlage fällt in den Dienstleistungsumfang" r.eligible,
    a.finding "official-accounting-document-print" [copiesSource] "Ausdruck ist als amtlicher Ausdruck zu fertigen"
      r.officialPrintRequired,
    a.finding "certify-accounting-document-electronically" [copiesSource] "Die geprüfte elektronische Beglaubigung ist möglich"
      r.electronicCertification]

private def exchangeCase (id description : String) (condition : Evidence) : PackageCase :=
  registerCase id description delegated.assessment [
    delegated.assessment.finding "company-register-information-exchange" [exchangeSource]
      "Der nach § 9c qualifizierte Informationsaustausch gehört zur Registerführung"
      (delegated.informationExchange condition)]

def cases : List PackageCase := [
  operationCase "ministry" "Die geprüfte Registerführung fällt mangels wirksamer Beleihung an das Bundesministerium." ministry,
  operationCase "appointed-operator" "Die nach eBAnzV bestellte Stelle führt das Register elektronisch. Eine vorzeitige Beendigung ist im Fall ausgeschlossen." delegated,
  operationCase "designation-open" "Das Bestehen einer wirksamen Beleihung ist ungeklärt." openDelegation,
  operationCase "wrong-operator" "Eine andere GmbH beruft sich auf die dokumentierte Beleihung." foreignOperator
] ++ publicExamples.flatMap (fun (id, description, datum) => [
  accessCase id description datum,
  accessCase (id ++ "-wrong-origin") ("Herkunft nicht belegt, weil die Unterlage nachweislich anders einzuordnen ist. Prüfart: " ++ description)
    { datum with qualifiedOrigin := .no }
]) ++ [
  accessCase "only-deposited" "Die dauerhaft hinterlegte Rechnungslegung ist nicht im Weg der Offenlegung zugänglich." deposit,
  accessCase "old-accounts" "Das Geschäftsjahr beginnt am 31. Dezember 2021." oldAccounts,
  accessCase "period-open" "Für die Unterlage ist der Geschäftsjahresbeginn ungeklärt." withoutPeriod,
  accessCase "information-via-seven" "Dieselbe Information ist bereits über Nr. 7 eingestellt." duplicateInformation,
  accessCase "notice-via-nine" "Die der Mitteilung zugrundeliegende Veröffentlichung ist bereits über Nr. 9 eingestellt." duplicateNotice,
  accessCase "duplication-open" "Einstellung derselben Veröffentlichung über Nr. 7 bleibt offen." openDuplicate,
  accessCase "insolvency-part-ten" "Die Bekanntmachung betrifft ein Verfahren nach dem Zehnten Teil der Insolvenzordnung." partTen,
  accessCase "bafin-other-sentence" "Die BaFin-Entscheidung beruht auf § 109 Abs. 3 Satz 1 WpHG." wrongBafinSentence,
  filingCase "gazette-sends" "Der Bundesanzeiger-Betreiber übermittelt eine Bekanntmachung nach Nr. 7." gazette,
  filingCase "debtor-sends" "Der Offenlegungspflichtige übermittelt dem Unternehmensregister die Rechnungslegung vor der Einstellung." filer,
  filingCase "agent-deposits" "Der beauftragte Dritte übermittelt Unterlagen zur dauerhaften Hinterlegung." commissioned,
  filingCase "agent-without-mandate" "Der Dritte ist für diese Unterlage nachweislich nicht beauftragt." uncommissioned,
  filingCase "bafin-sends" "Die BaFin übermittelt ihre eigene Bekanntmachung nach Nr. 13." bafin,
  filingCase "state-sends" "Die zuständige Landesjustizverwaltung übermittelt für den Originalzugang erforderliche Daten." state,
  filingCase "state-need-absent" "Der Originalzugang setzt die konkrete Übermittlung nicht voraus." stateWithoutNeed,
  reuseCase "necessary-matching" "Die nach Satz 2 erhaltenen Daten werden zur Zuordnung der Forumseinreichung benötigt." reuse,
  reuseCase "unrelated-purpose" "Der Bundesanzeiger-Betreiber möchte die Daten für einen anderen Zweck verwenden." secondaryUse,
  reuseCase "state-data-not-received" "Daten sind noch nicht nach Satz 2 von der Landesjustizverwaltung eingegangen." noReceipt,
  oversightCase "incomplete-transfer" "Die gebotene Übermittlung nach § 116 Abs. 2 WpHG ist unvollständig." supervision ⟨6,some 3,some 3⟩,
  oversightCase "proper-transfer" "Die gebotene Übermittlung ist vollständig und ordnungsgemäß." withProperFiling ⟨6,some 3,some 2⟩,
  oversightCase "outside-supervision" "Die Information betrifft § 116 Abs. 3 WpHG und fällt außerhalb der Verweisung." outsideSupervision ⟨21,none,none⟩,
  oversightCase "enforcement-open" "Erforderlichkeit der Anordnung ist offen und der Übermittlungsmangel ist streitig." openEnforcement ⟨21,none,none⟩,
  serviceCase "official-print" "Amtlicher Ausdruck der eingestellten Rechnungslegung wird ohne Verzicht beantragt." paperRequest,
  serviceCase "waived-certification" "Der Ausdruck wird mit Verzicht auf die Beglaubigung beantragt." waivedPrint,
  serviceCase "trust-service-certification" "Für die elektronische Beglaubigung wird ein eIDAS-Vertrauensdienst verwendet." electronicRequest,
  serviceCase "missing-trust-service" "Die elektronische Authentifizierung erfolgt ohne einschlägigen Vertrauensdienst." noTrustService,
  serviceCase "deposit-certification" "Elektronische Beglaubigung wird für eine nur hinterlegte Unterlage beantragt." depositCertification,
  exchangeCase "section-nine-c" "Das Ersuchen fällt unter den gesetzlich geregelten Austausch über Disqualifikationen." .yes,
  exchangeCase "other-exchange" "Das Ersuchen fällt außerhalb des Informationsaustauschs nach § 9c." .no
]

end GermanLegalLean.HGB.CompanyRegister.Examples

namespace GermanLegalLean.HGB.CompanyRegister

def package : BGB.Package :=
  ⟨"company-register","Führung, Zugriff, Übermittlung und Aufsicht nach § 8b HGB",Examples.cases⟩

end GermanLegalLean.HGB.CompanyRegister
