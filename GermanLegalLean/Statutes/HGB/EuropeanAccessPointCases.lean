import GermanLegalLean.Statutes.HGB.EuropeanAccessPoint
import GermanLegalLean.Statutes.HGB.CompanyRegisterAuthorityCases
import GermanLegalLean.Statutes.HGB.EuropeanRegisterNetworkCases

namespace GermanLegalLean.HGB.EuropeanAccessPoint.Examples

open BGB (Package PackageCase)
open BGB.AvoidanceGrounds (Moment Observation)
open CompanyRegister (Assessment WpHGReference)

def review : Assessment :=
  { EuropeanRegisterNetwork.Examples.review with subject := "Veröffentlichung für ESAP · § 9d" }
def occurred : Observation := .occurred review.asOf

def accounts : Filing := {
  assessment := review
  collector := EuropeanRegisterNetwork.Examples.operator
  material := .annualAccounting
  documentId := "Rechnungslegung A"
  issuerId := "Kapitalgesellschaft A"
  followsNamedProvision := .yes
  domesticIssuerUnderWpHG := .yes
  capitalCompany := .yes
  issuesSecuritiesUnderWpHG := .yes
  section327aExemption := .no
  esapReportingStartReached := .yes
}

def exemptAccounts : Filing := { accounts with section327aExemption := .yes }
def otherIssuerAccounts : Filing := { accounts with domesticIssuerUnderWpHG := .no }
def noSecuritiesIssued : Filing := { accounts with issuesSecuritiesUnderWpHG := .no }
def exemptionOpen : Filing := { accounts with section327aExemption := .unknown }
def foreignCollector : Filing := { accounts with collector := .stateJusticeAdministration "Land A" }

def securities (reference : WpHGReference) : Filing :=
  { accounts with material := .securitiesDisclosure reference }

def market (article paragraph : Nat) : Filing := {
  accounts with
  material := .marketAbusePublication article paragraph
  publishedByIssuer := occurred
  esapReportingStartReached := .no
}
def absentIssuerPublication : Filing := { market 19 1 with publishedByIssuer := .absent }
def nonDomesticMarket : Filing := { market 17 1 with domesticIssuerUnderWpHG := .no }
def originUnknown : Filing := { market 17 1 with followsNamedProvision := .unknown }

def onDay (asOf : Moment) : Filing :=
  let assessment := { review with asOf := asOf }
  let operator := { CompanyRegister.Examples.delegated with assessment := assessment }
  { accounts with assessment := assessment, collector := .companyRegister operator }
def beforeEnactment : Filing := onDay ⟨date("2026-07-09"),86399⟩
def firstDay : Filing := onDay ⟨date("2026-07-10"),0⟩
def lastDay : Filing := onDay ⟨date("2028-01-09"),86399⟩
def replacementDay : Filing := onDay ⟨date("2028-01-10"),0⟩

def ordinaryOrdinance : TransmissionOrdinance := {
  ordinance := ⟨review,.federalMinistryOfJustice,occurred,.yes,.no⟩
  filing := accounts
  detail := .fileFormat
  financeMinistryAgreement := .yes
  appliesToThisSubmission := .yes
}
def missingAgreement : TransmissionOrdinance := { ordinaryOrdinance with financeMinistryAgreement := .no }
def openAgreement : TransmissionOrdinance := { ordinaryOrdinance with financeMinistryAgreement := .unknown }
def outsideMatter : TransmissionOrdinance := { ordinaryOrdinance with detail := .outside }

private def references : List (String × String × WpHGReference) := [
  ("wphg-5","Veröffentlichung des Herkunftsmitgliedstaats",⟨5,some 1,none⟩),
  ("wphg-40","Veröffentlichung der Beteiligungsmitteilung",⟨40,some 1,none⟩),
  ("wphg-41","Veröffentlichung der Gesamtstimmrechtszahl",⟨41,some 1,none⟩),
  ("wphg-46","Veröffentlichung nach § 46 Abs. 2 WpHG",⟨46,some 2,none⟩),
  ("wphg-50","Veröffentlichung nach § 50 Abs. 1 WpHG",⟨50,some 1,none⟩),
  ("wphg-51","Veröffentlichung nach § 51 Abs. 2 WpHG",⟨51,some 2,none⟩),
  ("wphg-114","Zurverfügungstellung des Jahresfinanzberichts",⟨114,some 1,none⟩),
  ("wphg-115","Zurverfügungstellung des Halbjahresfinanzberichts",⟨115,some 1,none⟩),
  ("wphg-116","Zahlungsbericht nach § 116 Abs. 1 WpHG",⟨116,some 1,none⟩)
]

private def technicalTopics : List (String × String × TransmissionDetail) := [
  ("file-format","Regelung des Übermittlungsdateiformats",.fileFormat),
  ("metadata","Regelung der anzugebenden Metadaten",.metadata),
  ("identification","Regelung der Identifizierung",.identification),
  ("authentication","Regelung der Authentifizierung",.authentication)
]

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem the_collector_and_the_pinned_version_are_located_separately :
    accounts.collectorResponsible.established ∧ foreignCollector.collectorResponsible.established false ∧
    beforeEnactment.collectorResponsible.established false ∧ firstDay.collectorResponsible.established ∧
    lastDay.collectorResponsible.established ∧ replacementDay.collectorResponsible.established false := by decide

theorem accounting_material_requires_the_specific_forwarding_duty :
    accounts.collectorResponsible.established ∧ accounts.acceptsCurrentSubmission.established ∧
    exemptAccounts.collectorResponsible.established false ∧ otherIssuerAccounts.collectorResponsible.established false ∧
    noSecuritiesIssued.collectorResponsible.established false ∧
    !(exemptionOpen.collectorResponsible.established || exemptionOpen.collectorResponsible.established false) := by decide

theorem designated_disclosure_categories_use_exact_references_and_publication_evidence :
    references.all (fun (_, _, ref) => (securities ref).collectorResponsible.established) = true ∧
    (securities ⟨49,some 1,none⟩).collectorResponsible.established false ∧
    (securities ⟨116,some 2,none⟩).collectorResponsible.established false ∧
    (market 17 1).collectorResponsible.established ∧ (market 19 1).collectorResponsible.established ∧
    (market 19 1).acceptsCurrentSubmission.established false ∧ (market 17 2).collectorResponsible.established false ∧
    absentIssuerPublication.collectorResponsible.established false ∧ nonDomesticMarket.collectorResponsible.established false ∧
    !(originUnknown.collectorResponsible.established || originUnknown.collectorResponsible.established false) := by decide

theorem transmission_regulation_requires_agreement_and_a_covered_matter :
    ordinaryOrdinance.authorised.established ∧ missingAgreement.authorised.established false ∧
    !(openAgreement.authorised.established || openAgreement.authorised.established false) ∧
    outsideMatter.authorised.established false ∧
    technicalTopics.all (fun (_, _, detail) =>
      ({ ordinaryOrdinance with detail := detail } : TransmissionOrdinance).technicalDetail.established) = true ∧
    ({ ordinaryOrdinance with detail := .submissionTime } : TransmissionOrdinance).authorised.established ∧
    ({ ordinaryOrdinance with detail := .submissionTime } : TransmissionOrdinance).technicalDetail.established false :=
  by decide

private def row (id description : String) (a : Assessment) (answers : List (BGB.Branch String)) : PackageCase :=
  ⟨"hgb-esap-" ++ id,description,answers,a.asOf.tick?,[],[]⟩

private def filingCase (id description : String) (f : Filing) : PackageCase :=
  let a := f.assessment
  row id description a [
    a.finding "esap-collector" ([collectorSource,f.material.source].eraseDups)
      "Unternehmensregister ist für die bezeichnete Information die ESAP-Sammelstelle nach dem geprüften § 9d HGB"
      f.collectorResponsible,
    a.finding "esap-current-submission" [collectorSource]
      "Die Anwendbarkeit der Übermittlungspflicht erlaubt die Übermittlung zur Zugänglichmachung im ESAP"
      f.acceptsCurrentSubmission]

private def ordinanceCase (id description : String) (o : TransmissionOrdinance) : PackageCase :=
  let a := o.ordinance.assessment
  row id description a [
    a.finding "esap-transmission-ordinance" [ordinanceSource]
      "Die Verordnungsregelung zu Art, Zeitpunkt oder Form der Übermittlung ist in dieser Form ermächtigt" o.authorised,
    a.finding "esap-transmission-details" [detailsSource] "Die Ermächtigung erfasst diese technische Anforderung"
      o.technicalDetail]

def cases : List PackageCase := [
  filingCase "qualified-accounts" "Inlandsemittent gibt Wertpapiere aus, fällt nicht unter § 327a und übermittelt Rechnungslegung." accounts,
  filingCase "exempt-accounts" "Rechnungslegungsunterlage betrifft einen Fall des § 327a HGB." exemptAccounts,
  filingCase "issuer-not-domestic" "Die offenlegende Kapitalgesellschaft ist kein Inlandsemittent." otherIssuerAccounts,
  filingCase "no-securities-issued" "Die berichtende Gesellschaft begibt keine Wertpapiere." noSecuritiesIssued,
  filingCase "exemption-open" "Die Anwendbarkeit des § 327a HGB auf die konkrete Kapitalgesellschaft ist offen." exemptionOpen,
  filingCase "wrong-collector" "Eine Landesjustizverwaltung soll die Unterlagen als ESAP-Sammelstelle annehmen." foreignCollector,
  filingCase "before-effective" "Die Prüfung betrifft den Abend vor Inkrafttreten der bezeichneten Fassung." beforeEnactment,
  filingCase "commencement" "Die Prüfung betrifft den ersten Tag des Geltungszeitraums." firstDay,
  filingCase "last-day-of-original-scope" "Die Prüfung betrifft den letzten Tag der ursprünglichen Katalogfassung." lastDay,
  filingCase "replacement-applies" "Am 10. Januar 2028 tritt der geänderte Absatz 1 in Kraft." replacementDay
] ++ references.map (fun (id, description, ref) => filingCase id description (securities ref)) ++ [
  filingCase "wphg-49-omitted" "§ 49 Abs. 1 WpHG war im ursprünglichen Änderungsgesetz vorgesehen, wurde vor Geltungsbeginn gestrichen."
    (securities ⟨49,some 1,none⟩),
  filingCase "wphg-116-second-paragraph" "§ 116 Abs. 2 WpHG gehört erst zum späteren erweiterten Katalog."
    (securities ⟨116,some 2,none⟩),
  filingCase "mar-17" "Ein Inlandsemittent veröffentlicht Informationen nach Art. 17 Abs. 1 der Marktmissbrauchsverordnung."
    (market 17 1),
  filingCase "mar-19" "Ein Inlandsemittent veröffentlicht Informationen über ein nach Art. 19 Abs. 1 gemeldetes Eigengeschäft. Die EU-Übermittlungspflicht gilt am Stichtag noch nicht."
    (market 19 1),
  filingCase "mar-17-second-paragraph" "Art. 17 Abs. 2 der Marktmissbrauchsverordnung steht erst im erweiterten Katalog."
    (market 17 2),
  filingCase "unpublished-notification" "Eine Meldung nach Art. 19 Abs. 1 liegt vor. Der Inlandsemittent hat sie noch nicht veröffentlicht."
    absentIssuerPublication,
  filingCase "foreign-issuer-publication" "Veröffentlichender Emittent ist kein Inlandsemittent." nonDomesticMarket,
  filingCase "publication-basis-open" "Rechtsgrundlage der konkreten Veröffentlichung ist nicht feststellbar." originUnknown,
  ordinanceCase "ministerial-agreement" "Bundesministerium der Justiz regelt die Übermittlungsform im Einvernehmen mit dem Bundesministerium der Finanzen."
    ordinaryOrdinance,
  ordinanceCase "finance-agreement-absent" "Einvernehmen des Bundesministeriums der Finanzen fehlt." missingAgreement,
  ordinanceCase "finance-agreement-open" "Einvernehmen des Bundesministeriums der Finanzen bleibt ungeklärt." openAgreement,
  ordinanceCase "outside-matter" "Regelung betrifft einen anderen Gegenstand als die ESAP-Übermittlung." outsideMatter,
  ordinanceCase "submission-time" "Die Ministerien regeln den Übermittlungszeitpunkt."
    { ordinaryOrdinance with detail := .submissionTime }
] ++ technicalTopics.map (fun (id, description, detail) =>
  ordinanceCase id description { ordinaryOrdinance with detail := detail })

end GermanLegalLean.HGB.EuropeanAccessPoint.Examples

namespace GermanLegalLean.HGB.EuropeanAccessPoint

def package : BGB.Package :=
  ⟨"european-access-point","Sammelstelle und Übermittlung für ESAP nach § 9d HGB",Examples.cases⟩

end GermanLegalLean.HGB.EuropeanAccessPoint
