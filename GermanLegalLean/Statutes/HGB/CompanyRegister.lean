import GermanLegalLean.Statutes.HGB.CommercialRegister

namespace GermanLegalLean.HGB.CompanyRegister

open BGB (Branch)
open BGB.AvoidanceGrounds (Moment Observation)

abbrev operatorSource := "hgb.8b.1.1.electronic-register-operator"
abbrev accessSource := "hgb.8b.2.1.website-access"
abbrev gazetteSource := "hgb.8b.3.1.1.gazette-transmission"
abbrev filerSource := "hgb.8b.3.1.2.responsible-filer-transmission"
abbrev authoritySource := "hgb.8b.3.1.3.bafin-transmission"
abbrev statesSource := "hgb.8b.3.2.state-transmission-for-original-access"
abbrev matchingSource := "hgb.8b.3.3.gazette-matching-disclosure"
abbrev purposeSource := "hgb.8b.3.4.gazette-purpose-limitation"
abbrev oversightSource := "hgb.8b.3.5.bafin-oversight"
abbrev orderSource := "hgb.8b.3.5.bafin-enforcement-orders"
abbrev substituteSource := "hgb.8b.3.6.bafin-substitute-transmission"
abbrev correspondingSource := "hgb.8b.3.7.corresponding-wphg-provisions"
abbrev copiesSource := "hgb.8b.4.1.accounting-prints-and-certification"
abbrev exchangeSource := "hgb.8b.5.1.disqualification-information-exchange"

structure Assessment where
  subject : String
  asOf : Moment
  pinnedVersionApplies : Evidence
  deriving Repr

def Assessment.scope (a : Assessment) (source : String) : Guard := .all [
  .check "Der zu prüfende Gegenstand ist identifiziert" (!a.subject.isEmpty),
  .fact "Der geprüfte HGB-Normenstand ist auf den konkreten Sachverhalt anwendbar"
    a.pinnedVersionApplies [source]]

def Assessment.finding
    (a : Assessment) (id : String) (sources : List String) (outcome : String) (guard : Guard) :
    Branch String :=
  ⟨id,sources,a.subject,outcome,guard,if guard.established then a.asOf.tick? else none⟩

inductive Operator where
  | federalMinistry | delegate (legalEntity : String) | other | unknown
  deriving Repr

structure Delegation where
  delegate : String
  takesEffect : Observation
  lastDay : Moment
  earlierTermination : Observation
  coversRegister : Evidence
  deriving Repr

def Delegation.effective (d : Delegation) (asOf : Moment) : Guard := .all [
  d.takesEffect.seen asOf "Wirksamwerden der Beleihung nach § 9a Abs. 1" [operatorSource],
  .check "Der letzte Geltungstag der Übertragungsverordnung ist noch nicht überschritten"
    (Moment.noLaterThan asOf d.lastDay),
  .deny (d.earlierTermination.seen asOf "Vorzeitiges Ende der Beleihung" [operatorSource]),
  .fact "Die Übertragungsverordnung erfasst diese Registerführung" d.coversRegister [operatorSource]]

structure Operation where
  assessment : Assessment
  claimedOperator : Operator
  electronics : Evidence := .unknown
  delegation : Option Delegation := none
  noApplicableDelegation : Evidence := .unknown
  deriving Repr

def Operation.operatorCompetence (o : Operation) : Guard :=
  let delegated := match o.delegation with
    | some appointment => appointment.effective o.assessment.asOf
    | none => .deny (.fact "Für diese Registerführung besteht keine wirksame Beleihung"
        o.noApplicableDelegation [operatorSource])
  match o.claimedOperator, o.delegation with
  | .federalMinistry, _ => .deny delegated
  | .delegate actor, some appointment =>
    .all [delegated,.check "Die Stelle ist genau die beliehene juristische Person des Privatrechts"
      (!actor.isEmpty && actor == appointment.delegate)]
  | .delegate _, none => .all [delegated,.fact "Identität der beliehenen Stelle" .unknown [operatorSource]]
  | .other, _ => .bottom
  | .unknown, _ => .fact "Identität der registerführenden Stelle" .unknown [operatorSource]

def Operation.electronicOperation (o : Operation) : Guard := .all [
  o.assessment.scope operatorSource, o.operatorCompetence,
  .fact "Das Unternehmensregister wird elektronisch geführt" o.electronics [operatorSource]]

inductive RegisterKind where
  | commercial | cooperative | civilPartnership | professionalPartnership
  deriving BEq, Repr

inductive RegisterRecord where
  | entry | filedDocument
  deriving BEq, Repr

inductive AccountingBasis where
  | hgb | publg | eregg | enwg | entgtranspg | kagb | tkg | vermanlg | wphg | other
  deriving BEq, Repr

inductive MarketBasis where
  | wphg | vermanlg | wpueg | boerszulv | kagb | invg | invstg | other
  deriving BEq, Repr

inductive Publisher where
  | company | bidder | managingBoard | supervisoryBoard | capitalManagementCompany
  | externallyManagedInvestmentCompany | other
  deriving BEq, Repr

/-- Bei einer unbeschränkten Verweisung bezeichnet die ermittelte Teilfundstelle
    weiterhin die jeweilige Vorschrift. -/
structure WpHGReference where
  provision : Nat
  paragraph : Option Nat := none
  sentence : Option Nat := none
  deriving BEq, Repr

def WpHGReference.publicInformation (r : WpHGReference) : Bool :=
  match r.provision with
  | 5 | 41 | 50 | 127 => true
  | 26 => r.paragraph == some 1 || r.paragraph == some 2
  | 40 => r.paragraph == some 1
  | 46 | 51 => r.paragraph == some 2
  | _ => false

def WpHGReference.monitoredInformation (r : WpHGReference) : Bool :=
  r.publicInformation || match r.provision with
  | 114 | 115 | 117 => true
  | 116 => r.paragraph == some 1 || r.paragraph == some 2
  | 118 => r.paragraph == some 4
  | _ => false

def WpHGReference.bafinNotice (r : WpHGReference) : Bool :=
  match r.provision, r.paragraph, r.sentence with
  | 107, some 1, some 6 | 109, some 2, some 1 | 109, some 2, some 5 | 109, some 3, some 2 => true
  | _, _, _ => false

def WpHGReference.appliesToOversight (r : WpHGReference) : Bool :=
  match r.provision, r.paragraph, r.sentence with
  | 6, some 3, some 1 | 6, some 3, some 3 | 6, some 15, _ | 6, some 16, _
  | 13, _, _ | 18, _, _ | 21, _, _ => true
  | _, _, _ => false

inductive DataClass where
  | registerData (register : RegisterKind) (record : RegisterRecord)
  | accounting (basis : AccountingBasis)
  | companyLawGazetteNotice
  | shareholdersForum
  | marketGazettePublication (basis : MarketBasis) (publisher : Publisher)
  | fundGazetteNotice (basis : MarketBasis) (publisher : Publisher)
  | publicMarketInformation (reference : WpHGReference)
  | noticeToBaFin
  | insolvencyCourtNotice
  | registerNotice (register : RegisterKind)
  | bafinSecuritiesNotice (reference : WpHGReference)
  | bafinAssetInvestmentNotice
  deriving Repr

def DataClass.item : DataClass → String
  | .registerData .commercial _ => "1"
  | .registerData .cooperative _ => "2"
  | .registerData .civilPartnership _ => "2a"
  | .registerData .professionalPartnership _ => "3"
  | .accounting _ => "4"
  | .companyLawGazetteNotice => "5"
  | .shareholdersForum => "6"
  | .marketGazettePublication .. => "7"
  | .fundGazetteNotice .. => "8"
  | .publicMarketInformation _ => "9"
  | .noticeToBaFin => "10"
  | .insolvencyCourtNotice => "11"
  | .registerNotice _ => "12"
  | .bafinSecuritiesNotice _ | .bafinAssetInvestmentNotice => "13"

def DataClass.source (kind : DataClass) : String := "hgb.8b.2.1." ++ kind.item ++ ".access"

def DataClass.gazetteTransfer : DataClass → Bool
  | .companyLawGazetteNotice | .shareholdersForum | .marketGazettePublication .. | .fundGazetteNotice .. => true
  | _ => false

def DataClass.originalData : DataClass → Bool
  | .registerData .. | .insolvencyCourtNotice | .registerNotice _ => true
  | _ => false

inductive ReportingPeriod where
  | outsideTransition | annualPeriod (start : Option Moment) (paymentReport : Bool) | unclassified
  deriving Repr

structure Datum where
  assessment : Assessment
  kind : DataClass
  qualifiedOrigin : Evidence := .unknown
  publiclyIssued : Evidence := .unknown
  permanentDeposit : Evidence := .unknown
  samePublicationVia7 : Evidence := .unknown
  samePublicationVia9 : Evidence := .unknown
  insolvencyPartTen : Evidence := .unknown
  reportingPeriod : ReportingPeriod := .unclassified
  deriving Repr

/-- Art. 88 Abs. 2 EGHGB betrifft Rechnungslegungsunterlagen und Unternehmensberichte.
    Art. 75 Abs. 3 EGHGB erfasst darüber hinaus die historische BilRUG-Anwendung
    auf Zahlungsberichte und Konzernzahlungsberichte. -/
def ReportingPeriod.applicable (p : ReportingPeriod) (source : String) : Guard :=
  match p with
  | .outsideTransition => .top
  | .annualPeriod (some start) paymentReport => .all [
    if paymentReport then
      .check "Geschäftsjahresbeginn nach dem 23. Juli 2015 (Art. 75 Abs. 3 EGHGB)"
        (Moment.noLaterThan ⟨date("2015-07-24"),0⟩ start)
    else .top,
    .check "Geschäftsjahresbeginn nach dem 31. Dezember 2021 (Art. 88 Abs. 2 EGHGB)"
      (Moment.noLaterThan ⟨date("2022-01-01"),0⟩ start)]
  | .annualPeriod none _ => .fact "Beginn des betroffenen Geschäftsjahrs" .unknown [source]
  | .unclassified => .fact "Art der Unterlage und Anwendung des Geschäftsjahresübergangs" .unknown [source]

def Datum.origin (d : Datum) : Guard :=
  let source := d.kind.source
  let qualified label := Guard.fact label d.qualifiedOrigin [source]
  let issued label := Guard.fact label d.publiclyIssued [source]
  let notVia7 := Guard.deny (.fact "Dieselbe Veröffentlichung wird schon über Nr. 7 eingestellt"
    d.samePublicationVia7 [source])
  match d.kind with
  | .registerData _ .entry => qualified "Eintragung stammt aus dem bezeichneten Register"
  | .registerData _ .filedDocument => qualified "Dokument wurde zum bezeichneten Register eingereicht"
  | .accounting basis => .all [
    .check "In Nr. 4 genanntes Offenlegungsgesetz" (basis != .other),
    qualified "Rechnungslegungsunterlage oder Unternehmensbericht nach dem bezeichneten Gesetz",
    d.reportingPeriod.applicable source]
  | .companyLawGazetteNotice => .all [
    qualified "Gesellschaftsrechtliche Bekanntmachung", issued "Bekanntmachung im Bundesanzeiger"]
  | .shareholdersForum => .all [
    qualified "Eintragung nach § 127a AktG", issued "Veröffentlichung im Aktionärsforum"]
  | .marketGazettePublication basis publisher => .all [
    .check "Die Veröffentlichungsgrundlage und der Veröffentlichende sind von Nr. 7 erfasst"
      (match basis with
       | .wphg | .vermanlg => publisher == .company
       | .wpueg => ([.bidder, .company, .managingBoard, .supervisoryBoard] : List Publisher).contains publisher
       | .boerszulv => true
       | _ => false),
    qualified "Veröffentlichung beruht auf dem bezeichneten Gesetz oder der bezeichneten Verordnung",
    issued "Veröffentlichung im Bundesanzeiger"]
  | .fundGazetteNotice basis publisher => .all [
    .check "Rechtsgrundlage und Art der Investmentgesellschaft sind von Nr. 8 erfasst"
      (([.kagb, .invg, .invstg] : List MarketBasis).contains basis &&
       (publisher == .capitalManagementCompany || publisher == .externallyManagedInvestmentCompany)),
    qualified "Bekanntmachung oder Veröffentlichung beruht auf der bezeichneten Grundlage",
    issued "Bekanntmachung oder Veröffentlichung im Bundesanzeiger"]
  | .publicMarketInformation reference => .all [
    .check "Die bezeichnete WpHG-Fundstelle ist in Nr. 9 genannt" reference.publicInformation,
    qualified "Information beruht auf dieser WpHG-Vorschrift",
    issued "Information ist veröffentlicht oder sonst öffentlich zugänglich", notVia7]
  | .noticeToBaFin => .all [
    qualified "Mitteilung an die BaFin betrifft eine konkrete kapitalmarktrechtliche Veröffentlichung",
    notVia7,.deny (.fact "Dieselbe Veröffentlichung wird schon über Nr. 9 eingestellt"
      d.samePublicationVia9 [source])]
  | .insolvencyCourtNotice => .all [
    qualified "Insolvenzgerichtliche Bekanntmachung nach § 9 InsO",
    .deny (.fact "Es handelt sich um ein Verfahren des Zehnten Teils der InsO" d.insolvencyPartTen [source])]
  | .registerNotice _ => qualified "Amtliche Registerbekanntmachung aus dem bezeichneten Register"
  | .bafinSecuritiesNotice reference => .all [
    .check "Die BaFin-Bekanntmachung beruht auf einer in Nr. 13 genannten WpHG-Fundstelle"
      reference.bafinNotice, qualified "Bekanntmachung der BaFin gemäß der bezeichneten Vorschrift"]
  | .bafinAssetInvestmentNotice => qualified "Bekanntmachung der BaFin nach § 31 Abs. 4 VermAnlG"

def Datum.websiteAccess (d : Datum) : Guard := .all [
  d.assessment.scope accessSource, d.origin,
  match d.kind with
  | .accounting _ => .all [
    .fact "Unterlage oder Bericht ist nach dem bezeichneten Gesetz offengelegt" d.publiclyIssued [d.kind.source],
    .deny (.fact "Unterlage ist zur dauerhaften Hinterlegung eingestellt" d.permanentDeposit [d.kind.source])]
  | _ => .top]

inductive Transmitter where
  | gazetteOperator | disclosureDebtor (id : String) | commissionedThirdParty (id : String)
  | bafin | stateJusticeAdministration (state : String) | other | unknown
  deriving Repr

structure Filing where
  datum : Datum
  transmitter : Transmitter
  obligatedParty : String := ""
  agentCommissionedForDatum : Evidence := .unknown
  responsibleState : String := ""
  neededForOriginalAccess : Evidence := .unknown
  deriving Repr

def Filing.gazetteDuty (f : Filing) : Guard := .all [
  f.datum.assessment.scope gazetteSource,
  .check "Daten nach Nr. 5 bis 8" f.datum.kind.gazetteTransfer,
  f.datum.origin,
  match f.transmitter with
  | .gazetteOperator => .top
  | .unknown => .fact "Übermittelnde Stelle ist der Betreiber des Bundesanzeigers" .unknown [gazetteSource]
  | _ => .bottom]

def Filing.responsibleFilerDuty (f : Filing) : Guard := .all [
  f.datum.assessment.scope filerSource,
  match f.datum.kind with
  | .accounting _ | .publicMarketInformation _ | .noticeToBaFin => f.datum.origin
  | _ => .bottom,
  match f.transmitter with
  | .disclosureDebtor id =>
    if f.obligatedParty.isEmpty then .fact "Identität des jeweils Verpflichteten" .unknown [filerSource]
    else .check "Die übermittelnde Person ist der jeweils Verpflichtete" (id == f.obligatedParty)
  | .commissionedThirdParty id => .all [
    .check "Der beauftragte Dritte ist bezeichnet" (!id.isEmpty),
    .fact "Der jeweils Verpflichtete hat diesen Dritten für genau diese Offenlegung oder Veröffentlichung beauftragt"
      f.agentCommissionedForDatum [filerSource]]
  | .unknown => .fact "Identität des Verpflichteten oder seines konkret beauftragten Dritten" .unknown [filerSource]
  | _ => .bottom]

def Filing.bafinDuty (f : Filing) : Guard := .all [
  f.datum.assessment.scope authoritySource,
  .check "Bekanntmachung nach Nr. 13" (f.datum.kind.item == "13"),
  f.datum.origin,
  match f.transmitter with
  | .bafin => .top
  | .unknown => .fact "BaFin ist die übermittelnde Stelle" .unknown [authoritySource]
  | _ => .bottom]

def Filing.stateTransmission (f : Filing) : Guard := .all [
  f.datum.assessment.scope statesSource,
  .check "Originaldaten nach Nr. 1 bis 3, 11 oder 12" f.datum.kind.originalData,
  f.datum.origin,
  .fact "Datenübermittlung ist für den Zugang zu genau diesen Originaldaten erforderlich"
    f.neededForOriginalAccess [statesSource],
  match f.transmitter with
  | .stateJusticeAdministration state =>
    if f.responsibleState.isEmpty then .fact "Für diese Originaldaten zuständiges Land" .unknown [statesSource]
    else .check "Die Landesjustizverwaltung ist für diese Originaldaten zuständig" (state == f.responsibleState)
  | .unknown => .fact "Die übermittelnde Landesjustizverwaltung ist ermittelt" .unknown [statesSource]
  | _ => .bottom]

inductive GazettePurpose where
  | matchSubmission (kind : DataClass) | other | unknown
  deriving Repr

structure ReuseOfStateData where
  filing : Filing
  receivedUnderSentenceTwo : Observation
  purpose : GazettePurpose
  necessaryForMatching : Evidence := .unknown
  deriving Repr

def ReuseOfStateData.purposeGate (r : ReuseOfStateData) (source : String) : Guard :=
  match r.purpose with
  | .matchSubmission kind => .all [
    .check "Zuordnung betrifft eine Einreichung nach Nr. 5 bis 8" kind.gazetteTransfer,
    .fact "Diese Daten sind für die Zuordnung genau dieser Einreichung erforderlich" r.necessaryForMatching [source]]
  | .other => .bottom
  | .unknown => .fact "Verwendungszweck beim Betreiber des Bundesanzeigers" .unknown [source]

def ReuseOfStateData.received (r : ReuseOfStateData) (source : String) : Guard := .all [
  r.filing.stateTransmission,
  r.receivedUnderSentenceTwo.seen r.filing.datum.assessment.asOf
    "Genau diese Daten wurden von der Landesjustizverwaltung nach Satz 2 übermittelt" [source]]

def ReuseOfStateData.discloseToGazette (r : ReuseOfStateData) : Guard :=
  .all [r.received matchingSource, r.purposeGate matchingSource]

def ReuseOfStateData.gazetteUseAllowed (r : ReuseOfStateData) : Guard :=
  .all [r.received purposeSource, r.purposeGate purposeSource]

inductive TransmissionStatus where
  | proper | omitted | inaccurate | incomplete | wrongManner | unknown | disputed
  deriving Repr

structure MarketOversight where
  assessment : Assessment
  reference : WpHGReference
  obligation : Evidence := .unknown
  enforcementSuitable : Evidence := .unknown
  enforcementNecessary : Evidence := .unknown
  transmission : TransmissionStatus := .unknown
  deriving Repr

def MarketOversight.monitor (m : MarketOversight) : Guard := .all [
  m.assessment.scope oversightSource,
  .check "Die konkrete WpHG-Verweisung steht in § 8b Abs. 3 Satz 5" m.reference.monitoredInformation,
  .fact "Es besteht die konkrete Pflicht zur Übermittlung an das Unternehmensregister zur Einstellung"
    m.obligation [oversightSource]]

def MarketOversight.enforcementOrder (m : MarketOversight) : Guard := .all [
  m.monitor,
  .fact "Anordnung ist zur Durchsetzung dieser Übermittlung geeignet" m.enforcementSuitable [orderSource],
  .fact "Anordnung ist zur Durchsetzung dieser Übermittlung erforderlich" m.enforcementNecessary [orderSource]]

def MarketOversight.substituteAtDebtorCost (m : MarketOversight) : Guard := .all [
  m.monitor,
  .fact "Übermittlungspflicht wurde nicht, nicht richtig, nicht vollständig oder formwidrig erfüllt"
    (match m.transmission with
     | .proper => .no
     | .omitted | .inaccurate | .incomplete | .wrongManner => .yes
     | .unknown => .unknown
     | .disputed => .disputed)
    [substituteSource]]

def MarketOversight.correspondingPower (m : MarketOversight) (r : WpHGReference)
    (conditionsMet : Evidence) : Guard := .all [
  m.monitor,
  .check "WpHG-Fundstelle ist in Satz 7 genannt" r.appliesToOversight,
  .fact "Voraussetzungen der entsprechend angewendeten WpHG-Regel sind im Einzelfall erfüllt"
    conditionsMet [correspondingSource]]

inductive Service where
  | print (waiverOfCertification : Evidence) | certifyElectronic (trustServiceAuthentication : Evidence)
  deriving Repr

structure ServiceRequest where
  datum : Datum
  service : Service
  requested : Observation
  placedInCompanyRegister : Evidence := .unknown
  deriving Repr

def ServiceRequest.eligible (r : ServiceRequest) : Guard := .all [
  r.datum.assessment.scope copiesSource,
  match r.datum.kind with
  | .accounting _ => r.datum.websiteAccess
  | _ => .bottom,
  .fact "Die Unterlage ist im Unternehmensregister eingestellt" r.placedInCompanyRegister [copiesSource],
  r.requested.seen r.datum.assessment.asOf "Antrag für diese Unterlage" [copiesSource]]

def ServiceRequest.officialPrintRequired (r : ServiceRequest) : Guard :=
  match r.service with
  | .print waiver => .all [r.eligible,.deny (.fact "Die Beglaubigung wurde erlassen" waiver [copiesSource])]
  | _ => .bottom

def ServiceRequest.electronicCertification (r : ServiceRequest) : Guard :=
  match r.service with
  | .certifyElectronic authentication => .all [r.eligible,
    .fact "Die Beglaubigung authentifiziert die übermittelten Daten durch einen Vertrauensdienst nach eIDAS"
      authentication [copiesSource]]
  | _ => .bottom

def Operation.informationExchange (o : Operation) (meetsSectionNineC : Evidence) : Guard := .all [
  o.electronicOperation,
  .check "§ 9c Abs. 1 bis 5 sind ab 1. August 2023 anwendbar (Art. 88 Abs. 1 EGHGB)"
    (Moment.noLaterThan ⟨date("2023-08-01"),0⟩ o.assessment.asOf),
  .fact "Es liegt ein Informationsaustausch im Anwendungsbereich des § 9c vor"
    meetsSectionNineC [exchangeSource]]

end GermanLegalLean.HGB.CompanyRegister
