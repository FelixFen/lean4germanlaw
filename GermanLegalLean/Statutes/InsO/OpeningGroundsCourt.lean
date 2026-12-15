import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.InsO.OpeningGroundsCourt

open BGB (Branch Package PackageCase)

abbrev collectiveSatisfactionSource := "inso.1.1.collective-satisfaction"
abbrev honestDebtorDischargeSource := "inso.1.1.honest-debtor-discharge"
abbrev amtsgerichtSeatCourtSource := "inso.2.1.1.amtsgericht-seat-court"
abbrev groupVenueDistrictSource := "inso.2.3.1.group-venue-district"
abbrev generalVenueSource := "inso.3.1.1.general-venue"
abbrev businessCentreVenueSource := "inso.3.1.2.business-centre-venue"
abbrev firstApplicationExcludesSource := "inso.3.3.1.first-application-excludes-others"
abbrev generalInsolvencyGroundSource := "inso.17.1.1.general-ground"
abbrev insolvencyDefinitionSource := "inso.17.2.1.insolvency-definition"
abbrev paymentsStoppedIndicationSource := "inso.17.2.2.payments-stopped-indication"
abbrev impendingOnDebtorApplicationSource := "inso.18.1.1.impending-on-debtor-application"
abbrev impendingDefinitionSource := "inso.18.2.1.impending-definition"
abbrev prognosisPeriod24Source := "inso.18.2.2.prognosis-period-24-months"
abbrev overindebtednessLegalPersonSource := "inso.19.1.1.overindebtedness-legal-person"
abbrev overindebtednessDefinitionSource := "inso.19.2.1.overindebtedness-definition"
abbrev shareholderLoanClaimsExcludedSource := "inso.19.2.2.shareholder-loan-claims-excluded"
abbrev partnershipNoNaturalPartnerSource := "inso.19.3.1.partnership-no-natural-partner"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]

/-! ## § 1 Ziele des Insolvenzverfahrens -/

inductive ProcedureMode where
  | realizationDistribution
  | insolvencyPlan
  | other
  deriving BEq, DecidableEq, Repr

/-! ## Schuldner und Eröffnungsgründe (§§ 17–19) -/

structure Debtor where
  name : String
  procedureMode : ProcedureMode := .other
  legalPerson : Evidence := .unknown
  partnershipWithoutNaturalPartner : Evidence := .unknown
  insolvent : Evidence := .unknown
  impendingInsolvent : Evidence := .unknown
  overindebted : Evidence := .unknown
  continuationProbable : Evidence := .unknown
  paymentsStopped : Evidence := .unknown
  debtorApplication : Evidence := .unknown
  honestDebtor : Evidence := .unknown
  shareholderLoanSubordinatedAgreement : Evidence := .unknown
  prognosisMonths : Nat := 0
  continuationHorizonMonths : Nat := 0
  deriving Repr

def Debtor.collectivePurpose (d : Debtor) : Guard := .all [
  .check "Der Schuldner ist bezeichnet" !d.name.isEmpty,
  .check "Gemeinschaftliche Befriedigung durch Verwertung und Erlösverteilung oder durch einen Insolvenzplan"
    (d.procedureMode == .realizationDistribution || d.procedureMode == .insolvencyPlan)]

def Debtor.honestDischargeOpportunity (d : Debtor) : Guard := .all [
  .check "Der Schuldner ist bezeichnet" !d.name.isEmpty,
  fact honestDebtorDischargeSource "Der Schuldner ist redlich" d.honestDebtor]

def Debtor.insolventGround (d : Debtor) : Guard := .all [
  .check "Der Schuldner ist bezeichnet" !d.name.isEmpty,
  fact insolvencyDefinitionSource "Der Schuldner ist zahlungsunfähig" d.insolvent,
  fact generalInsolvencyGroundSource
    "Zahlungsunfähigkeit als allgemeiner Eröffnungsgrund festgestellt" d.insolvent]

def Debtor.paymentsStoppedIndication (d : Debtor) : Guard := .all [
  .check "Der Schuldner ist bezeichnet" !d.name.isEmpty,
  fact paymentsStoppedIndicationSource
    "Der Schuldner hat seine Zahlungen eingestellt" d.paymentsStopped,
  fact insolvencyDefinitionSource
    "Zahlungsunfähigkeit gesondert festgestellt" d.insolvent]

def Debtor.impendingGround (d : Debtor) : Guard := .all [
  .check "Der Schuldner ist bezeichnet" !d.name.isEmpty,
  fact impendingDefinitionSource
    "Der Schuldner droht zahlungsunfähig zu werden" d.impendingInsolvent,
  fact impendingOnDebtorApplicationSource
    "Der Schuldner beantragt die Eröffnung des Insolvenzverfahrens" d.debtorApplication]

def Debtor.impendingPrognosisPeriod (d : Debtor) : Guard := .all [
  .check "Der Schuldner ist bezeichnet" !d.name.isEmpty,
  fact impendingDefinitionSource
    "Drohende Zahlungsunfähigkeit für die Prognose festgestellt" d.impendingInsolvent,
  .check "Der Prognosezeitraum beträgt 24 Monate" (d.prognosisMonths == 24)]

def Debtor.overindebtedGround (d : Debtor) : Guard := .all [
  .check "Der Schuldner ist bezeichnet" !d.name.isEmpty,
  .any [
    fact overindebtednessLegalPersonSource
      "Der Schuldner ist eine juristische Person" d.legalPerson,
    fact partnershipNoNaturalPartnerSource
      "Bei einer rechtsfähigen Personengesellschaft ist kein persönlich haftender Gesellschafter eine natürliche Person"
      d.partnershipWithoutNaturalPartner],
  fact overindebtednessDefinitionSource
    "Das Vermögen des Schuldners deckt die bestehenden Verbindlichkeiten nicht mehr (Überschuldung festgestellt)"
    d.overindebted,
  .neg (fact overindebtednessDefinitionSource
    "Die Fortführung des Unternehmens ist in den nächsten zwölf Monaten überwiegend wahrscheinlich"
    d.continuationProbable),
  .check "Die Fortführungsprognose betrifft die nächsten zwölf Monate"
    (d.continuationHorizonMonths == 12)]

def Debtor.overindebtedAfterShareholderLoanExclusion (d : Debtor) : Guard := .all [
  d.overindebtedGround,
  fact shareholderLoanClaimsExcludedSource
    "Für Gesellschafterdarlehen oder wirtschaftlich entsprechende Rechtshandlungen ist der Nachrang vereinbart; diese Forderungen bleiben bei den Verbindlichkeiten außer Betracht"
    d.shareholderLoanSubordinatedAgreement]

def Debtor.findings (d : Debtor) : List (Branch String) :=
  [⟨"inso-1-collective-satisfaction", [collectiveSatisfactionSource], d.name,
      "Die Gläubiger werden gemeinschaftlich befriedigt (Verwertung und Erlösverteilung oder Insolvenzplan)",
      d.collectivePurpose, none⟩,
   ⟨"inso-1-honest-debtor-discharge", [honestDebtorDischargeSource], d.name,
      "Dem redlichen Schuldner wird Gelegenheit gegeben, sich von seinen restlichen Verbindlichkeiten zu befreien",
      d.honestDischargeOpportunity, none⟩,
   ⟨"inso-17-insolvency-general-ground",
      [generalInsolvencyGroundSource, insolvencyDefinitionSource], d.name,
      "Zahlungsunfähigkeit ist allgemeiner Eröffnungsgrund",
      d.insolventGround, none⟩,
   ⟨"inso-17-2-payments-stopped-indication",
      [paymentsStoppedIndicationSource, insolvencyDefinitionSource], d.name,
      "Zahlungsunfähigkeit ist in der Regel anzunehmen",
      d.paymentsStoppedIndication, none⟩,
   ⟨"inso-18-impending-ground-on-application",
      [impendingOnDebtorApplicationSource, impendingDefinitionSource], d.name,
      "Drohende Zahlungsunfähigkeit ist auf Antrag des Schuldners Eröffnungsgrund",
      d.impendingGround, none⟩,
   ⟨"inso-18-2-prognosis-period-24-months",
      [impendingDefinitionSource, prognosisPeriod24Source], d.name,
      "Für die Prognose der drohenden Zahlungsunfähigkeit ist in aller Regel ein Zeitraum von 24 Monaten zugrunde zu legen",
      d.impendingPrognosisPeriod, none⟩,
   ⟨"inso-19-overindebtedness-ground",
      [overindebtednessLegalPersonSource, partnershipNoNaturalPartnerSource,
        overindebtednessDefinitionSource], d.name,
      "Überschuldung ist Eröffnungsgrund",
      d.overindebtedGround, none⟩,
   ⟨"inso-19-2-shareholder-loan-exclusion",
      [overindebtednessLegalPersonSource, partnershipNoNaturalPartnerSource,
        overindebtednessDefinitionSource, shareholderLoanClaimsExcludedSource], d.name,
      "Überschuldung unter Nichtberücksichtigung nachrangiger Gesellschafterdarlehensforderungen",
      d.overindebtedAfterShareholderLoanExclusion, none⟩]

/-! ## Insolvenzgericht und örtliche Zuständigkeit (§§ 2, 3) -/

structure CourtVenue where
  court : String
  atLandgerichtSeat : Evidence := .unknown
  groupVenueCourtDeterminedHere : Evidence := .unknown
  generalVenueHere : Evidence := .unknown
  businessCentreHere : Evidence := .unknown
  severalCourtsCompetent : Evidence := .unknown
  firstAppliedHere : Evidence := .unknown
  deriving Repr

def CourtVenue.atLandgerichtSeatCourt (v : CourtVenue) : Guard := .all [
  .check "Das Gericht ist bezeichnet" !v.court.isEmpty,
  fact amtsgerichtSeatCourtSource
    "Das Amtsgericht hat seinen Sitz in einer Stadt, in der ein Landgericht seinen Sitz hat"
    v.atLandgerichtSeat]

def CourtVenue.groupVenueDetermined (v : CourtVenue) : Guard := .all [
  .check "Das Gericht ist bezeichnet" !v.court.isEmpty,
  fact groupVenueDistrictSource
    "Durch Rechtsverordnung ist hier ein Insolvenzgericht bestimmt, an dem ein Gruppen-Gerichtsstand nach § 3a begründet werden kann"
    v.groupVenueCourtDeterminedHere]

def CourtVenue.generalVenueGround (v : CourtVenue) : Guard := .all [
  .check "Das Gericht ist bezeichnet" !v.court.isEmpty,
  fact generalVenueSource
    "Der Schuldner hat seinen allgemeinen Gerichtsstand in diesem Bezirk" v.generalVenueHere,
  .neg (fact businessCentreVenueSource
    "Der Mittelpunkt einer selbständigen wirtschaftlichen Tätigkeit liegt an einem anderen Ort"
    v.businessCentreHere)]

def CourtVenue.businessCentreGround (v : CourtVenue) : Guard := .all [
  .check "Das Gericht ist bezeichnet" !v.court.isEmpty,
  fact businessCentreVenueSource
    "Der Mittelpunkt einer selbständigen wirtschaftlichen Tätigkeit des Schuldners liegt in diesem Bezirk"
    v.businessCentreHere]

def CourtVenue.firstApplicationExcludesOthers (v : CourtVenue) : Guard := .all [
  .check "Das Gericht ist bezeichnet" !v.court.isEmpty,
  fact firstApplicationExcludesSource
    "Mehrere Gerichte sind zuständig" v.severalCourtsCompetent,
  fact firstApplicationExcludesSource
    "Die Eröffnung des Insolvenzverfahrens wurde zuerst bei diesem Gericht beantragt" v.firstAppliedHere]

def CourtVenue.findings (v : CourtVenue) : List (Branch String) :=
  [⟨"inso-2-1-amtsgericht-seat-court", [amtsgerichtSeatCourtSource], v.court,
      "Das Amtsgericht am Sitz eines Landgerichts ist als Insolvenzgericht für den Bezirk dieses Landgerichts ausschließlich zuständig",
      v.atLandgerichtSeatCourt, none⟩,
   ⟨"inso-2-3-group-venue-district", [groupVenueDistrictSource], v.court,
      "An diesem Insolvenzgericht kann ein Gruppen-Gerichtsstand nach § 3a begründet werden",
      v.groupVenueDetermined, none⟩,
   ⟨"inso-3-1-general-venue",
      [generalVenueSource, businessCentreVenueSource], v.court,
      "Örtlich zuständig ist das Insolvenzgericht, in dessen Bezirk der Schuldner seinen allgemeinen Gerichtsstand hat",
      v.generalVenueGround, none⟩,
   ⟨"inso-3-1-business-centre-venue", [businessCentreVenueSource], v.court,
      "Örtlich zuständig ist ausschließlich das Insolvenzgericht, in dessen Bezirk der Mittelpunkt der selbständigen wirtschaftlichen Tätigkeit liegt",
      v.businessCentreGround, none⟩,
   ⟨"inso-3-3-first-application-excludes-others", [firstApplicationExcludesSource], v.court,
      "Das Gericht des ersten Eröffnungsantrags schließt die übrigen zuständigen Gerichte aus",
      v.firstApplicationExcludesOthers, none⟩]

namespace Examples

def insolventDebtor : Debtor :=
  { name := "Muster GmbH", procedureMode := .realizationDistribution,
    legalPerson := .no, partnershipWithoutNaturalPartner := .no,
    insolvent := .yes, impendingInsolvent := .no, overindebted := .no,
    continuationProbable := .no, paymentsStopped := .yes,
    debtorApplication := .no, honestDebtor := .no,
    shareholderLoanSubordinatedAgreement := .no,
    prognosisMonths := 0, continuationHorizonMonths := 0 }

def honestDebtor : Debtor :=
  { name := "Redlicher Schuldner", procedureMode := .insolvencyPlan,
    legalPerson := .no, partnershipWithoutNaturalPartner := .no,
    insolvent := .no, impendingInsolvent := .no, overindebted := .no,
    continuationProbable := .no, paymentsStopped := .no,
    debtorApplication := .no, honestDebtor := .yes,
    shareholderLoanSubordinatedAgreement := .no,
    prognosisMonths := 0, continuationHorizonMonths := 0 }

def impendingDebtor : Debtor :=
  { name := "Muster AG", procedureMode := .realizationDistribution,
    legalPerson := .yes, partnershipWithoutNaturalPartner := .no,
    insolvent := .no, impendingInsolvent := .yes, overindebted := .no,
    continuationProbable := .no, paymentsStopped := .no,
    debtorApplication := .yes, honestDebtor := .no,
    shareholderLoanSubordinatedAgreement := .no,
    prognosisMonths := 24, continuationHorizonMonths := 0 }

def overindebtedCompany : Debtor :=
  { name := "Überschuldete GmbH", procedureMode := .realizationDistribution,
    legalPerson := .yes, partnershipWithoutNaturalPartner := .no,
    insolvent := .no, impendingInsolvent := .no, overindebted := .yes,
    continuationProbable := .no, paymentsStopped := .no,
    debtorApplication := .no, honestDebtor := .no,
    shareholderLoanSubordinatedAgreement := .yes,
    prognosisMonths := 0, continuationHorizonMonths := 12 }

def partnershipDebtor : Debtor :=
  { name := "Personengesellschaft ohne natürliche Person",
    procedureMode := .realizationDistribution,
    legalPerson := .no, partnershipWithoutNaturalPartner := .yes,
    insolvent := .no, impendingInsolvent := .no, overindebted := .yes,
    continuationProbable := .no, paymentsStopped := .no,
    debtorApplication := .no, honestDebtor := .no,
    shareholderLoanSubordinatedAgreement := .no,
    prognosisMonths := 0, continuationHorizonMonths := 12 }

def naturalPersonDebtor : Debtor :=
  { name := "Natürlicher Schuldner", procedureMode := .realizationDistribution,
    legalPerson := .no, partnershipWithoutNaturalPartner := .no,
    insolvent := .no, impendingInsolvent := .no, overindebted := .yes,
    continuationProbable := .no, paymentsStopped := .no,
    debtorApplication := .no, honestDebtor := .no,
    shareholderLoanSubordinatedAgreement := .no,
    prognosisMonths := 0, continuationHorizonMonths := 12 }

def seatCourt : CourtVenue :=
  { court := "Amtsgericht Musterstadt", atLandgerichtSeat := .yes,
    groupVenueCourtDeterminedHere := .yes, generalVenueHere := .yes,
    businessCentreHere := .no, severalCourtsCompetent := .no,
    firstAppliedHere := .no }

def businessCentreCourt : CourtVenue :=
  { court := "Amtsgericht Arbeitsstadt", atLandgerichtSeat := .no,
    groupVenueCourtDeterminedHere := .no, generalVenueHere := .no,
    businessCentreHere := .yes, severalCourtsCompetent := .no,
    firstAppliedHere := .no }

def firstApplicationCourt : CourtVenue :=
  { court := "Amtsgericht Antragstadt", atLandgerichtSeat := .no,
    groupVenueCourtDeterminedHere := .no, generalVenueHere := .yes,
    businessCentreHere := .no, severalCourtsCompetent := .yes,
    firstAppliedHere := .yes }

def incompetentCourt : CourtVenue :=
  { court := "Unzuständiges Gericht", atLandgerichtSeat := .no,
    groupVenueCourtDeterminedHere := .no, generalVenueHere := .no,
    businessCentreHere := .no, severalCourtsCompetent := .no,
    firstAppliedHere := .no }

theorem collective_purpose_by_realisation_or_plan :
    insolventDebtor.collectivePurpose.established ∧
    honestDebtor.collectivePurpose.established ∧
    ({ insolventDebtor with procedureMode := .other } : Debtor).collectivePurpose.established false := by
  decide

theorem honest_debtor_discharge_opportunity_requires_honest_evidence :
    honestDebtor.honestDischargeOpportunity.established ∧
    insolventDebtor.honestDischargeOpportunity.established false := by
  decide

theorem insolvency_is_general_opening_ground :
    insolventDebtor.insolventGround.established ∧
    ({ insolventDebtor with insolvent := .no } : Debtor).insolventGround.established false := by
  decide

theorem payments_stopped_is_indicator_not_derivation :
    insolventDebtor.paymentsStoppedIndication.established ∧
    ({ insolventDebtor with insolvent := .no } : Debtor).paymentsStoppedIndication.established false := by
  decide

theorem impending_insolvency_requires_debtor_application :
    impendingDebtor.impendingGround.established ∧
    ({ impendingDebtor with debtorApplication := .no } : Debtor).impendingGround.established false := by
  decide

theorem impending_prognosis_period_is_24_months :
    impendingDebtor.impendingPrognosisPeriod.established ∧
    ({ impendingDebtor with prognosisMonths := 12 } : Debtor).impendingPrognosisPeriod.established false := by
  decide

theorem overindebtedness_of_legal_person_without_probable_continuation :
    overindebtedCompany.overindebtedGround.established ∧
    ({ overindebtedCompany with continuationProbable := .yes } : Debtor).overindebtedGround.established false := by
  decide

theorem overindebtedness_of_partnership_without_natural_partner :
    partnershipDebtor.overindebtedGround.established ∧
    naturalPersonDebtor.overindebtedGround.established false := by
  decide

theorem shareholder_loan_exclusion_variant_requires_subordinated_agreement :
    overindebtedCompany.overindebtedAfterShareholderLoanExclusion.established ∧
    ({ overindebtedCompany with shareholderLoanSubordinatedAgreement := .no } : Debtor).overindebtedAfterShareholderLoanExclusion.established false := by
  decide

theorem amtsgericht_at_landgericht_seat_is_insolvency_court :
    seatCourt.atLandgerichtSeatCourt.established ∧
    incompetentCourt.atLandgerichtSeatCourt.established false := by
  decide

theorem group_venue_court_determined_for_district :
    seatCourt.groupVenueDetermined.established ∧
    incompetentCourt.groupVenueDetermined.established false := by
  decide

theorem general_venue_at_general_jurisdiction :
    seatCourt.generalVenueGround.established ∧
    firstApplicationCourt.generalVenueGround.established ∧
    businessCentreCourt.generalVenueGround.established false := by
  decide

theorem business_centre_venue_when_centre_elsewhere :
    businessCentreCourt.businessCentreGround.established ∧
    seatCourt.businessCentreGround.established false := by
  decide

theorem first_application_excludes_other_courts :
    firstApplicationCourt.firstApplicationExcludesOthers.established ∧
    incompetentCourt.firstApplicationExcludesOthers.established false := by
  decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"inso-" ++ id, description, findings, none, [],
    ["Die Personen, Gerichte und Feststellungen sind synthetisch; Zahlungsunfähigkeit, drohende Zahlungsunfähigkeit, Überschuldung und die Fortführungsprognose sind festgestellte Prämissen und werden nicht aus anderen Angaben abgeleitet."]⟩

def cases : List PackageCase := [
  demo "1-collective-satisfaction"
    "Die Gläubiger des Schuldners werden gemeinschaftlich durch Verwertung und Verteilung befriedigt."
    insolventDebtor.findings,
  demo "1-honest-debtor-insolvency-plan"
    "Dem redlichen Schuldner wird im Insolvenzplan Gelegenheit gegeben, sich von restlichen Verbindlichkeiten zu befreien."
    honestDebtor.findings,
  demo "17-insolvency-general-ground"
    "Der Schuldner ist zahlungsunfähig und hat seine Zahlungen eingestellt."
    insolventDebtor.findings,
  demo "17-no-insolvency-established"
    "Zahlungsunfähigkeit ist nicht festgestellt und Zahlungen sind nicht eingestellt."
    (Debtor.findings { insolventDebtor with insolvent := .no, paymentsStopped := .no }),
  demo "18-impending-on-debtor-application"
    "Der Schuldner beantragt die Eröffnung und droht zahlungsunfähig zu werden; der Prognosezeitraum beträgt 24 Monate."
    impendingDebtor.findings,
  demo "18-impending-without-debtor-application"
    "Drohende Zahlungsunfähigkeit bei einem Prognosezeitraum von 24 Monaten, aber ohne Antrag des Schuldners."
    (Debtor.findings { impendingDebtor with debtorApplication := .no }),
  demo "19-overindebted-legal-person"
    "Eine juristische Person ist überschuldet; die Fortführung ist nicht überwiegend wahrscheinlich; nachrangige Gesellschafterdarlehen bleiben außer Betracht."
    overindebtedCompany.findings,
  demo "19-overindebted-continuation-probable"
    "Überschuldung einer juristischen Person, aber die Fortführung in den nächsten zwölf Monaten ist überwiegend wahrscheinlich."
    (Debtor.findings { overindebtedCompany with continuationProbable := .yes }),
  demo "19-partnership-no-natural-partner"
    "Bei einer rechtsfähigen Personengesellschaft, bei der kein persönlich haftender Gesellschafter eine natürliche Person ist, liegt Überschuldung vor."
    partnershipDebtor.findings,
  demo "19-overindebtedness-not-for-natural-person"
    "Überschuldung ist festgestellt, ohne juristische Person und ohne rechtsfähige Personengesellschaft ohne natürlichen persönlich haftenden Gesellschafter."
    naturalPersonDebtor.findings,
  demo "2-amtsgericht-at-landgericht-seat"
    "Das Amtsgericht am Sitz eines Landgerichts ist für den Bezirk des Landgerichts zuständig; hier ist auch ein Insolvenzgericht für den Gruppen-Gerichtsstand bestimmt und der allgemeine Gerichtsstand begründet."
    seatCourt.findings,
  demo "3-business-centre-venue"
    "Der Mittelpunkt der selbständigen wirtschaftlichen Tätigkeit des Schuldners liegt in diesem Bezirk."
    businessCentreCourt.findings,
  demo "3-first-application-excludes-others"
    "Mehrere Gerichte sind zuständig; bei diesem Gericht wurde die Eröffnung des Insolvenzverfahrens zuerst beantragt."
    firstApplicationCourt.findings,
  demo "2-3-no-competent-court"
    "Dieses Gericht ist weder Amtsgericht am Landgerichtssitz noch sonst örtlich zuständig; ein Gruppen-Gerichtsstand ist hier nicht bestimmt."
    incompetentCourt.findings
]

end Examples

def package : Package :=
  ⟨"opening-grounds-court", "Eröffnungsgründe und Gerichtsstand nach §§ 1–3, 17–19 InsO", Examples.cases⟩

end GermanLegalLean.InsO.OpeningGroundsCourt
