import GermanLegalLean.Statutes.HGB.EuropeanRegisterNetwork
import GermanLegalLean.Statutes.HGB.CompanyRegisterAuthority

namespace GermanLegalLean.HGB.EuropeanAccessPoint

open CompanyRegister (Assessment WpHGReference)
open EuropeanRegisterNetwork (Supplier)
open BGB.AvoidanceGrounds (Moment Observation)

abbrev collectorSource := "hgb.9d.1.1.esap-collection-body"
abbrev accountsSource := "hgb.9d.1.1.1.accounting-disclosure"
abbrev securitiesSource := "hgb.9d.1.1.2.securities-disclosure"
abbrev marketAbuseSource := "hgb.9d.1.1.3.domestic-issuer-mar-publication"
abbrev ordinanceSource := "hgb.9d.2.1.ministerial-transmission-ordinance"
abbrev detailsSource := "hgb.9d.2.2.technical-transmission-details"

def originalPhase (asOf : Moment) : Bool :=
  Moment.noLaterThan ⟨date("2026-07-10"),0⟩ asOf &&
    !Moment.noLaterThan ⟨date("2028-01-10"),0⟩ asOf

def phaseGuard (a : Assessment) (source : String) : Guard := .all [
  a.scope source,
  .check "Geltungsfenster der geprüften Erstfassung des § 9d HGB"
    (originalPhase a.asOf)]

inductive Material where
  | annualAccounting | securitiesDisclosure (reference : WpHGReference)
  | marketAbusePublication (article : Nat) (paragraph : Nat) | other
  deriving Repr

def Material.source : Material → String
  | .annualAccounting => accountsSource
  | .securitiesDisclosure _ => securitiesSource
  | .marketAbusePublication .. => marketAbuseSource
  | .other => collectorSource

def coveredWpHG (reference : WpHGReference) : Bool :=
  match reference.provision, reference.paragraph with
  | 5, some 1 | 40, some 1 | 41, some 1 | 46, some 2 | 50, some 1 | 51, some 2
  | 114, some 1 | 115, some 1 | 116, some 1 => true
  | _, _ => false

def coveredMAR (article paragraph : Nat) : Bool :=
  (article == 17 || article == 19) && paragraph == 1

structure Filing where
  assessment : Assessment
  collector : Supplier
  material : Material
  documentId : String
  issuerId : String
  followsNamedProvision : Evidence := .unknown
  domesticIssuerUnderWpHG : Evidence := .unknown
  capitalCompany : Evidence := .unknown
  issuesSecuritiesUnderWpHG : Evidence := .unknown
  section327aExemption : Evidence := .unknown
  publishedByIssuer : Observation := .unknown
  esapReportingStartReached : Evidence := .unknown
  deriving Repr

def Filing.qualifyingMaterial (f : Filing) : Guard :=
  let statute := f.material.source
  let domestic := Guard.fact "Inlandsemittent im Sinne des § 2 Abs. 14 WpHG"
    f.domesticIssuerUnderWpHG [statute]
  let underProvision := Guard.fact "Information beruht auf der bezeichneten Vorschrift"
    f.followsNamedProvision [statute]
  match f.material with
  | .annualAccounting => .all [
    underProvision, domestic,
    .fact "Offenlegende Stelle ist eine Kapitalgesellschaft" f.capitalCompany [statute],
    .fact "Die Kapitalgesellschaft begibt Wertpapiere im Sinne des § 2 Abs. 1 WpHG"
      f.issuesSecuritiesUnderWpHG [statute],
    .deny (.fact "Es handelt sich um eine Kapitalgesellschaft im Sinne des § 327a HGB"
      f.section327aExemption [statute])]
  | .securitiesDisclosure reference => .all [
    .check "WpHG-Fundstelle ist in der anwendbaren Fassung des § 9d Abs. 1 Nr. 2 genannt" (coveredWpHG reference),
    underProvision]
  | .marketAbusePublication article paragraph => .all [
    .check "Art. 17 Abs. 1 oder Art. 19 Abs. 1 der Marktmissbrauchsverordnung werden angewendet"
      (coveredMAR article paragraph),
    underProvision, domestic,
    f.publishedByIssuer.seen f.assessment.asOf "Genau diese Information wurde durch den Inlandsemittenten veröffentlicht" [statute]]
  | .other => .bottom

def Filing.collectionScope (f : Filing) : Guard := .all [
  phaseGuard f.assessment collectorSource,
  .check "Information und betroffener Rechtsträger sind bezeichnet" (!f.documentId.isEmpty && !f.issuerId.isEmpty),
  f.qualifyingMaterial]

def Filing.collectorResponsible (f : Filing) : Guard := .all [
  f.collectionScope,
  f.collector.operatorAt f.assessment.asOf collectorSource]


def Filing.acceptsCurrentSubmission (f : Filing) : Guard := .all [
  f.collectorResponsible,
  .fact "Die konkrete Pflicht zur Übermittlung für den Zugang im ESAP ist bereits anwendbar (Art. 1 Abs. 2 Verordnung (EU) 2023/2859)"
    f.esapReportingStartReached [collectorSource]]

inductive TransmissionDetail where
  | typeOfSubmission | submissionTime | formOfSubmission | fileFormat | metadata
  | identification | authentication | outside
  deriving BEq, Repr

def TransmissionDetail.isTechnical : TransmissionDetail → Bool
  | .fileFormat | .metadata | .identification | .authentication => true
  | _ => false

structure TransmissionOrdinance where
  ordinance : CompanyRegisterAuthority.Ordinance
  filing : Filing
  detail : TransmissionDetail
  financeMinistryAgreement : Evidence := .unknown
  appliesToThisSubmission : Evidence := .unknown
  deriving Repr

def TransmissionOrdinance.authorised (r : TransmissionOrdinance) : Guard := .all [
  phaseGuard r.ordinance.assessment ordinanceSource,
  r.ordinance.federalForm ordinanceSource,
  r.filing.collectorResponsible,
  .check "Sammelstellenzuständigkeit ist nach derselben zeitlichen Fassung geprüft"
    (r.filing.assessment.asOf.noLaterThan r.ordinance.assessment.asOf &&
     r.ordinance.assessment.asOf.noLaterThan r.filing.assessment.asOf),
  .check "Gegenstand ist eine nähere Bestimmung zu Art, Zeitpunkt oder Form der Übermittlung"
    (r.detail != .outside),
  .fact "Regelung betrifft diese an die Sammelstelle zu übermittelnde Information"
    r.appliesToThisSubmission [ordinanceSource],
  .fact "Bundesministerium der Finanzen hat sein Einvernehmen erklärt"
    r.financeMinistryAgreement [ordinanceSource]]

def TransmissionOrdinance.technicalDetail (r : TransmissionOrdinance) : Guard := .all [
  .check "Regelung betrifft Dateiformate, Metadaten, Identifizierung oder Authentifizierung"
    r.detail.isTechnical,
  r.authorised]

end GermanLegalLean.HGB.EuropeanAccessPoint
