import GermanLegalLean.Statutes.HGB.CommercialPledgeSalePeriod
import GermanLegalLean.Statutes.HGB.CommercialTransactionCases

namespace GermanLegalLean.HGB.CommercialPledgeSalePeriod
namespace Examples

open BGB.AvoidanceGrounds (Moment)

def rightToSell : Moment := ⟨date("2026-03-18"),900⟩
def warning : Moment := ⟨date("2026-03-20"),1200⟩
def firstAfterWarningWeek : Moment := ⟨date("2026-03-28"),0⟩

def bilateral : Review :=
  ⟨CommercialTransaction.Examples.deal, CommercialTransaction.Examples.merchant,
    CommercialTransaction.Examples.secondMerchant, .contractual, "Maschine 12", .yes,
    .occurred rightToSell, .occurred warning, .yes, .unknown, .no, .occurred firstAfterWarningWeek, .yes⟩

def oneSide : Review := { bilateral with otherParty := CommercialTransaction.Examples.customer }
def otherSideOnly : Review := { bilateral with pledgee := CommercialTransaction.Examples.privateMerchant }
def tradeOpen : Review := { bilateral with otherParty := { bilateral.otherParty with relatesToOperation := .unknown } }
def statutoryCommission : Review := { bilateral with basis := .statutory .commissionAgent }
def statutoryWarehouse : Review := { bilateral with basis := .statutory .warehouseKeeper }
def oneSideCommission : Review := { oneSide with basis := .statutory .commissionAgent }
def oneSideWarehouse : Review := { oneSide with basis := .statutory .warehouseKeeper }
def oneSideCarrier : Review := { oneSide with basis := .statutory .carrier }
def oneSideMaritimeCarrier : Review := { oneSide with basis := .statutory .maritimeCarrier }
def oneSideForwarder : Review := { oneSide with basis := .statutory .freightForwarder }
def roleOpen : Review := { bilateral with basis := .statutory .unresolved }
def notListed : Review := { bilateral with basis := .statutory .other }
def early : Review := { bilateral with saleAt := .occurred ⟨date("2026-03-27"),86399⟩ }
def impracticable : Review :=
  { bilateral with warningImpracticable := .yes, saleWarned := .absent,
                   saleAt := .occurred ⟨date("2026-03-26"),0⟩ }
def impracticableEarly : Review := { impracticable with saleAt := .occurred ⟨date("2026-03-25"),86399⟩ }
def prematureWarning : Review := { bilateral with saleWarned := .occurred ⟨date("2026-03-17"),1200⟩ }
def warningOpen : Review := { bilateral with saleWarned := .unknown }
def contractualAlternative : Review := { bilateral with applicablePledgeSaleProcedure := .no }

set_option maxHeartbeats 800000

theorem contractual_pledge_week_needs_both_commercial_sides :
    bilateral.contractualWeek.established ∧ oneSide.contractualWeek.established false ∧
    otherSideOnly.contractualWeek.established false ∧
    !(tradeOpen.contractualWeek.established || tradeOpen.contractualWeek.established false) := by decide

theorem statutory_liens_distinguish_bilateral_from_transport_exceptions :
    statutoryCommission.bilateralStatutoryWeek.established ∧ statutoryWarehouse.bilateralStatutoryWeek.established ∧
    oneSideCommission.weekApplies.established false ∧ oneSideWarehouse.weekApplies.established false ∧
    oneSideCarrier.singleSideStatutoryWeek.established ∧ oneSideMaritimeCarrier.singleSideStatutoryWeek.established ∧
    oneSideForwarder.singleSideStatutoryWeek.established ∧ oneSideCarrier.bilateralStatutoryWeek.established false ∧
    notListed.weekApplies.established false ∧
    !(roleOpen.weekApplies.established || roleOpen.weekApplies.established false) := by decide

theorem week_runs_after_warning_or_after_first_authority_if_warning_is_impracticable :
    bilateral.saleAfterWeek.established ∧ early.saleAfterWeek.established false ∧
    impracticable.saleAfterWeek.established ∧ impracticableEarly.saleAfterWeek.established false ∧
    prematureWarning.saleAfterWeek.established false ∧ contractualAlternative.saleAfterWeek.established false ∧
    !(warningOpen.saleAfterWeek.established || warningOpen.saleAfterWeek.established false) := by decide

private def row (id details : String) (r : Review) : BGB.PackageCase :=
  let check := r.relationship.assessment
  ⟨"hgb-commercial-pledge-sale-period-" ++ id, details, [
    check.finding contractualSource [contractualSource] "Für das vertragliche Pfandrecht gilt die einwöchige Wartefrist"
      r.contractualWeek,
    check.finding statutorySource [statutorySource] "Für das bezeichnete gesetzliche Pfandrecht gilt die Wartewoche bei beiderseitigem Handelsgeschäft"
      r.bilateralStatutoryWeek,
    check.finding oneSideSource [oneSideSource] "Die Wartewoche gilt für den Frachtführer, Verfrachter oder Spediteur bereits bei eigenem Handelsgeschäft"
      r.singleSideStatutoryWeek,
    check.finding "sale-after-week" [contractualSource,statutorySource,oneSideSource]
      "Die verkürzte Wartefrist ist für den geprüften Verkauf abgelaufen" r.saleAfterWeek
    ], check.asOf.tick?, [], []⟩

def cases : List BGB.PackageCase := [
  row "bilateral-pledge" "Die Verpfändung ist für beide Parteien Handelsgeschäft. Der Verkauf findet am ersten Tag nach Ablauf der Wartewoche statt." bilateral,
  row "one-sided-pledge" "Nur für den Pfandgläubiger ist die Verpfändung ein Handelsgeschäft." oneSide,
  row "other-side-only" "Nur für den Verpfänder ist die Verpfändung ein Handelsgeschäft." otherSideOnly,
  row "commercial-status-open" "Ob die Verpfändung für den Verpfänder ein Handelsgeschäft war, ist ungeklärt." tradeOpen,
  row "bilateral-commission" "Das Kommissionsgeschäft ist beiderseits Handelsgeschäft und begründet ein gesetzliches Pfandrecht." statutoryCommission,
  row "bilateral-warehouse" "Der Lagervertrag ist beiderseits Handelsgeschäft und begründet ein gesetzliches Pfandrecht." statutoryWarehouse,
  row "one-sided-commission" "Das Kommissionsgeschäft ist nur für den Kommissionär ein Handelsgeschäft." oneSideCommission,
  row "one-sided-warehouse" "Der Lagervertrag ist nur für den Lagerhalter ein Handelsgeschäft." oneSideWarehouse,
  row "one-sided-carrier" "Nur für den Frachtführer ist der Frachtvertrag ein Handelsgeschäft." oneSideCarrier,
  row "one-sided-maritime-carrier" "Nur für den Verfrachter ist der Seefrachtvertrag ein Handelsgeschäft." oneSideMaritimeCarrier,
  row "one-sided-forwarder" "Nur für den Spediteur ist der Speditionsvertrag ein Handelsgeschäft." oneSideForwarder,
  row "role-open" "Aus welchem gesetzlich geregelten Vertrag das Pfandrecht stammt, bleibt offen." roleOpen,
  row "unlisted-pledge" "Das gesetzliche Pfandrecht gehört keiner der genannten Gruppen an." notListed,
  row "last-second-of-week" "Der Verkauf findet in der letzten Sekunde des letzten Tages der Wartewoche statt." early,
  row "warning-impracticable" "Die Androhung ist untunlich. Der Verkauf erfolgt nach Ablauf der ab Verkaufsberechtigung berechneten Woche." impracticable,
  row "early-without-warning" "Bei untunlicher Androhung wird noch vor Ablauf der Wartewoche verkauft." impracticableEarly,
  row "warning-before-authority" "Der Gläubiger droht den Verkauf schon vor Eintritt der Verkaufsberechtigung an." prematureWarning,
  row "warning-time-open" "Der Zeitpunkt der Androhung ist noch ungeklärt." warningOpen,
  row "agreed-alternative" "Eine gesetzlich zugelassene abweichende Vereinbarung verdrängt die deutsche gesetzliche Wartefrist." contractualAlternative
]

end Examples

def package : BGB.Package :=
  ⟨"commercial-pledge-sale-period", "Wartefrist beim kaufmännischen Pfandverkauf nach § 368 HGB", Examples.cases⟩

end GermanLegalLean.HGB.CommercialPledgeSalePeriod
