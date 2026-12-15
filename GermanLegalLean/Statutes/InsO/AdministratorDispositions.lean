import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.InsO.AdministratorDispositions

open BGB (Branch Package PackageCase)

abbrev transferToAdministratorSource := "inso.80.1.1.transfer-to-administrator"
abbrev certainPersonsProhibitionSource := "inso.80.2.1.certain-persons-prohibition-no-effect"
abbrev debtorDispositionIneffectiveSource := "inso.81.1.1.debtor-disposition-ineffective"
abbrev counterPerformanceRefundSource := "inso.81.1.2.counter-performance-refund"
abbrev sameDayPresumptionSource := "inso.81.3.1.same-day-presumption"
abbrev performanceToDebtorDischargeSource := "inso.82.1.1.performance-to-debtor-discharge"
abbrev beforePublicationPresumptionSource := "inso.82.1.2.before-publication-presumption"
abbrev claimsOnlyInProcedureSource := "inso.87.1.1.claims-only-in-procedure"
abbrev recentEnforcementSecuritySource := "inso.88.1.1.recent-enforcement-security-ineffective"
abbrev consumerProceedingWindowSource := "inso.88.2.1.consumer-proceeding-three-months"
abbrev enforcementBarInsolvencyCreditorsSource := "inso.89.1.1.enforcement-bar-insolvency-creditors"
abbrev futureSalaryClaimsBarSource := "inso.89.2.1.future-salary-claims-bar"
abbrev massObligationsSixMonthBarSource := "inso.90.1.1.mass-obligations-six-month-bar"
abbrev chosenContractExcludedSource := "inso.90.2.1.chosen-contract-excluded"
abbrev noOtherAcquisitionSource := "inso.91.1.1.no-other-acquisition-of-rights"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]

/-! ## Sachverhalt zu §§ 80 bis 82 und 87 bis 91

Alle rechtlichen und tatsächlichen Merkmale sind `Evidence`-Prämissen.
Monatszahlen sind vollständig gezählte Monate im Sinne der unten
genannten Konventionen und werden nur mit den im Gesetz genannten
Grenzen (ein Monat, drei Monate, sechs Monate) verglichen. -/

structure Disposition where
  debtor : String
  counterparty : String
  objectName : String
  opened : Evidence := .unknown
  estateObject : Evidence := .unknown
  disposedByDebtor : Evidence := .unknown
  postOpeningDisposition : Evidence := .unknown
  onOpeningDay : Evidence := .unknown
  estateEnriched : Evidence := .unknown
  prohibitionExists : Evidence := .unknown
  prohibitionOnlyProtectsCertainPersons : Evidence := .unknown
  performanceToDebtor : Evidence := .unknown
  payableToEstate : Evidence := .unknown
  openingKnownToPayer : Evidence := .unknown
  beforePublication : Evidence := .unknown
  isInsolvencyCreditor : Evidence := .unknown
  enforcementAttempted : Evidence := .unknown
  futureSalaryEnforcement : Evidence := .unknown
  obtainedByEnforcement : Evidence := .unknown
  afterApplication : Evidence := .unknown
  monthsBeforeApplication : Nat := 99
  consumerProceeding : Bool := false
  massObligation : Evidence := .unknown
  massObligationByAdministratorAct : Evidence := .unknown
  chosenContract : Evidence := .unknown
  monthsSinceOpening : Nat := 99
  rightsAcquiredAfterOpening : Evidence := .unknown
  deriving Repr

/-- Frist des § 88 Abs. 1 (ein Monat) beziehungsweise Abs. 2 (drei Monate
    im Verbraucherinsolvenzverfahren). -/
def securityWindowMonths (d : Disposition) : Nat :=
  if d.consumerProceeding then 3 else 1

def inSecurityWindow (d : Disposition) : Bool :=
  d.monthsBeforeApplication <= securityWindowMonths d

/-- Vollständig seit der Eröffnung verstrichene Monate unter sechs. -/
def massBarWithinSixMonths (d : Disposition) : Bool :=
  d.monthsSinceOpening < 6

/-! ## § 80 Übergang und Veräußerungsverbote -/

def Disposition.authorityTransferred (d : Disposition) : Guard := .all [
  .check "Der Schuldner ist bezeichnet" !d.debtor.isEmpty,
  fact transferToAdministratorSource "Das Insolvenzverfahren ist eröffnet" d.opened,
  fact transferToAdministratorSource
    "Das Vermögen gehört zur Insolvenzmasse" d.estateObject]

def Disposition.certainPersonsProhibitionNoEffect (d : Disposition) : Guard := .all [
  .check "Der Schuldner ist bezeichnet" !d.debtor.isEmpty,
  fact certainPersonsProhibitionSource "Das Insolvenzverfahren ist eröffnet" d.opened,
  fact certainPersonsProhibitionSource
    "Ein Veräußerungsverbot gegen den Schuldner besteht" d.prohibitionExists,
  fact certainPersonsProhibitionSource
    "Das Veräußerungsverbot bezweckt nur den Schutz bestimmter Personen (§§ 135, 136 BGB)"
    d.prohibitionOnlyProtectsCertainPersons]

/-! ## § 81 Verfügungen des Schuldners -/

def Disposition.debtorDispositionIneffective (d : Disposition) : Guard := .all [
  .check "Der Schuldner ist bezeichnet" !d.debtor.isEmpty,
  .check "Die Gegenpartei ist bezeichnet" !d.counterparty.isEmpty,
  fact debtorDispositionIneffectiveSource
    "Die Verfügung wurde vom Schuldner vorgenommen" d.disposedByDebtor,
  fact debtorDispositionIneffectiveSource
    "Der Schuldner hat nach der Eröffnung über den Gegenstand verfügt"
    d.postOpeningDisposition,
  fact debtorDispositionIneffectiveSource
    "Der Gegenstand gehört zur Insolvenzmasse" d.estateObject]

def Disposition.sameDayPresumedIneffective (d : Disposition) : Guard := .all [
  .check "Der Schuldner ist bezeichnet" !d.debtor.isEmpty,
  .check "Die Gegenpartei ist bezeichnet" !d.counterparty.isEmpty,
  fact sameDayPresumptionSource
    "Die Verfügung wurde vom Schuldner vorgenommen" d.disposedByDebtor,
  fact sameDayPresumptionSource
    "Der Schuldner hat am Tag der Eröffnung des Verfahrens verfügt" d.onOpeningDay,
  fact sameDayPresumptionSource
    "Der Gegenstand gehört zur Insolvenzmasse" d.estateObject]

def Disposition.counterPerformanceRefund (d : Disposition) : Guard := .all [
  .check "Die Gegenpartei ist bezeichnet" !d.counterparty.isEmpty,
  fact counterPerformanceRefundSource
    "Die Verfügung wurde vom Schuldner vorgenommen" d.disposedByDebtor,
  fact counterPerformanceRefundSource
    "Der Schuldner hat nach der Eröffnung über den Gegenstand verfügt"
    d.postOpeningDisposition,
  fact counterPerformanceRefundSource
    "Der Gegenstand gehört zur Insolvenzmasse" d.estateObject,
  fact counterPerformanceRefundSource
    "Die Masse ist durch die Gegenleistung bereichert" d.estateEnriched]

/-! ## § 82 Leistungen an den Schuldner -/

def Disposition.performanceToDebtorDischarge (d : Disposition) : Guard := .all [
  .check "Die Gegenpartei ist bezeichnet" !d.counterparty.isEmpty,
  fact performanceToDebtorDischargeSource
    "Das Insolvenzverfahren ist eröffnet" d.opened,
  fact performanceToDebtorDischargeSource
    "Nach der Eröffnung wurde zur Erfüllung einer Verbindlichkeit an den Schuldner geleistet"
    d.performanceToDebtor,
  fact performanceToDebtorDischargeSource
    "Die Verbindlichkeit war zur Insolvenzmasse zu erfüllen" d.payableToEstate,
  Guard.deny (fact performanceToDebtorDischargeSource
    "Der Leistende kannte zur Zeit der Leistung die Eröffnung des Verfahrens"
    d.openingKnownToPayer)]

def Disposition.performanceBeforePublicationPresumed (d : Disposition) : Guard := .all [
  .check "Die Gegenpartei ist bezeichnet" !d.counterparty.isEmpty,
  fact beforePublicationPresumptionSource
    "Das Insolvenzverfahren ist eröffnet" d.opened,
  fact beforePublicationPresumptionSource
    "Nach der Eröffnung wurde zur Erfüllung einer Verbindlichkeit an den Schuldner geleistet"
    d.performanceToDebtor,
  fact beforePublicationPresumptionSource
    "Die Verbindlichkeit war zur Insolvenzmasse zu erfüllen" d.payableToEstate,
  fact beforePublicationPresumptionSource
    "Vor der öffentlichen Bekanntmachung der Eröffnung wurde geleistet" d.beforePublication]

/-! ## § 87 Forderungen der Insolvenzgläubiger -/

def Disposition.claimsOnlyInProcedure (d : Disposition) : Guard := .all [
  .check "Die Gegenpartei ist bezeichnet" !d.counterparty.isEmpty,
  fact claimsOnlyInProcedureSource "Das Insolvenzverfahren ist eröffnet" d.opened,
  fact claimsOnlyInProcedureSource
    "Der Verfolgende ist Insolvenzgläubiger" d.isInsolvencyCreditor,
  fact claimsOnlyInProcedureSource
    "Die Forderung wird außerhalb der Vorschriften über das Insolvenzverfahren verfolgt"
    d.enforcementAttempted]

/-! ## § 88 Vollstreckung vor Verfahrenseröffnung

`monthsBeforeApplication` zählt volle Monate vor dem Antrag; der Wert
`0` steht für den Antragsmonat oder die Zeit nach dem Antrag. -/

def Disposition.enforcementSecurityIneffective (d : Disposition) : Guard := .all [
  .check "Die Gegenpartei ist bezeichnet" !d.counterparty.isEmpty,
  fact recentEnforcementSecuritySource "Das Insolvenzverfahren ist eröffnet" d.opened,
  fact recentEnforcementSecuritySource
    "Der Handelnde ist Insolvenzgläubiger" d.isInsolvencyCreditor,
  fact recentEnforcementSecuritySource
    "Die Sicherung wurde durch Zwangsvollstreckung erlangt" d.obtainedByEnforcement,
  .any [
    fact recentEnforcementSecuritySource
      "Die Sicherung wurde nach dem Antrag auf Eröffnung erlangt" d.afterApplication,
    .check "Die Sicherung wurde im letzten Monat vor dem Antrag erlangt (ein Monat)"
      (d.monthsBeforeApplication <= 1)]]

def Disposition.consumerEnforcementSecurityIneffective (d : Disposition) : Guard := .all [
  .check "Die Gegenpartei ist bezeichnet" !d.counterparty.isEmpty,
  fact consumerProceedingWindowSource "Das Insolvenzverfahren ist eröffnet" d.opened,
  fact consumerProceedingWindowSource
    "Der Handelnde ist Insolvenzgläubiger" d.isInsolvencyCreditor,
  fact consumerProceedingWindowSource
    "Die Sicherung wurde durch Zwangsvollstreckung erlangt" d.obtainedByEnforcement,
  .check "Es wird ein Verbraucherinsolvenzverfahren nach § 304 eröffnet"
    d.consumerProceeding,
  .any [
    fact consumerProceedingWindowSource
      "Die Sicherung wurde nach dem Antrag auf Eröffnung erlangt" d.afterApplication,
    .check "Die Sicherung liegt innerhalb der Frist von drei Monaten"
      (d.monthsBeforeApplication <= securityWindowMonths d)]]

/-! ## § 89 Vollstreckungsverbot -/

def Disposition.enforcementBarredForInsolvencyCreditors (d : Disposition) : Guard := .all [
  .check "Die Gegenpartei ist bezeichnet" !d.counterparty.isEmpty,
  fact enforcementBarInsolvencyCreditorsSource
    "Das Insolvenzverfahren ist eröffnet und dauert an" d.opened,
  fact enforcementBarInsolvencyCreditorsSource
    "Der Vollstreckende ist einzelner Insolvenzgläubiger" d.isInsolvencyCreditor,
  fact enforcementBarInsolvencyCreditorsSource
    "Zwangsvollstreckung in die Insolvenzmasse oder das sonstige Vermögen wird betrieben"
    d.enforcementAttempted]

def Disposition.futureSalaryEnforcementBarred (d : Disposition) : Guard := .all [
  .check "Der Schuldner ist bezeichnet" !d.debtor.isEmpty,
  fact futureSalaryClaimsBarSource
    "Das Insolvenzverfahren ist eröffnet und dauert an" d.opened,
  fact futureSalaryClaimsBarSource
    "Zwangsvollstreckung in künftige Forderungen auf Bezüge aus einem Dienstverhältnis wird betrieben"
    d.futureSalaryEnforcement]

/-! ## § 90 Vollstreckungsverbot bei Masseverbindlichkeiten

`monthsSinceOpening` zählt volle Monate seit der Eröffnung. -/

def Disposition.massEnforcementBarred (d : Disposition) : Guard := .all [
  .check "Die Gegenpartei ist bezeichnet" !d.counterparty.isEmpty,
  fact massObligationsSixMonthBarSource "Das Insolvenzverfahren ist eröffnet" d.opened,
  fact massObligationsSixMonthBarSource
    "Zwangsvollstreckung wegen einer Masseverbindlichkeit wird betrieben" d.massObligation,
  fact massObligationsSixMonthBarSource
    "Eine Zwangsvollstreckung wird betrieben" d.enforcementAttempted,
  Guard.deny (fact massObligationsSixMonthBarSource
    "Die Masseverbindlichkeit wurde durch eine Rechtshandlung des Insolvenzverwalters begründet"
    d.massObligationByAdministratorAct),
  Guard.deny (fact chosenContractExcludedSource
    "Gegenseitiger Vertrag, dessen Erfüllung der Verwalter gewählt hat" d.chosenContract),
  .check "Seit der Eröffnung sind weniger als sechs Monate vergangen"
    (massBarWithinSixMonths d)]

def Disposition.chosenContractExcludedFromMassBar (d : Disposition) : Guard := .all [
  .check "Die Gegenpartei ist bezeichnet" !d.counterparty.isEmpty,
  fact chosenContractExcludedSource
    "Die Verbindlichkeit wird als Masseverbindlichkeit vorgebracht" d.massObligation,
  fact chosenContractExcludedSource
    "Gegenseitiger Vertrag, dessen Erfüllung der Verwalter gewählt hat" d.chosenContract,
  fact chosenContractExcludedSource
    "Eine Zwangsvollstreckung wird betrieben" d.enforcementAttempted]

/-! ## § 91 Ausschluss sonstigen Rechtserwerbs -/

def Disposition.rightsAcquisitionBarred (d : Disposition) : Guard := .all [
  .check "Die Gegenpartei ist bezeichnet" !d.counterparty.isEmpty,
  fact noOtherAcquisitionSource "Das Insolvenzverfahren ist eröffnet" d.opened,
  fact noOtherAcquisitionSource
    "Der Gegenstand gehört zur Insolvenzmasse" d.estateObject,
  fact noOtherAcquisitionSource
    "Ein Recht an dem Gegenstand wurde nach der Eröffnung erworben"
    d.rightsAcquiredAfterOpening]

/-! ## Fallbefunde -/

def Disposition.findings (d : Disposition) : List (Branch String) :=
  [⟨"inso-80-authority-transferred", [transferToAdministratorSource], d.debtor,
      "Das Recht, das zur Insolvenzmasse gehörende Vermögen zu verwalten und über es zu verfügen, geht auf den Insolvenzverwalter über",
      d.authorityTransferred, none⟩,
   ⟨"inso-80-certain-persons-prohibition-no-effect", [certainPersonsProhibitionSource], d.debtor,
      "Das Veräußerungsverbot hat im Verfahren keine Wirkung",
      d.certainPersonsProhibitionNoEffect, none⟩,
   ⟨"inso-81-debtor-disposition-ineffective", [debtorDispositionIneffectiveSource], d.debtor,
      "Die Verfügung des Schuldners ist unwirksam",
      d.debtorDispositionIneffective, none⟩,
   ⟨"inso-81-same-day-presumption",
      [sameDayPresumptionSource, debtorDispositionIneffectiveSource], d.debtor,
      "Es wird vermutet, dass der Schuldner nach der Eröffnung verfügt hat; die Verfügung ist unwirksam",
      d.sameDayPresumedIneffective, none⟩,
   ⟨"inso-81-counter-performance-refund",
      [counterPerformanceRefundSource, debtorDispositionIneffectiveSource], d.counterparty,
      "Die Gegenleistung ist aus der Insolvenzmasse zurückzugewähren, soweit die Masse durch sie bereichert ist",
      d.counterPerformanceRefund, none⟩,
   ⟨"inso-82-performance-to-debtor-discharge", [performanceToDebtorDischargeSource], d.counterparty,
      "Der Leistende wird befreit",
      d.performanceToDebtorDischarge, none⟩,
   ⟨"inso-82-before-publication-presumption",
      [beforePublicationPresumptionSource, performanceToDebtorDischargeSource], d.counterparty,
      "Es wird vermutet, dass der Leistende die Eröffnung nicht kannte; der Leistende wird befreit",
      d.performanceBeforePublicationPresumed, none⟩,
   ⟨"inso-87-claims-only-in-procedure", [claimsOnlyInProcedureSource], d.counterparty,
      "Die Forderung kann nur nach den Vorschriften über das Insolvenzverfahren verfolgt werden",
      d.claimsOnlyInProcedure, none⟩,
   ⟨"inso-88-enforcement-security-ineffective", [recentEnforcementSecuritySource], d.counterparty,
      "Die durch Zwangsvollstreckung erlangte Sicherung wird mit der Eröffnung des Verfahrens unwirksam",
      d.enforcementSecurityIneffective, none⟩,
   ⟨"inso-88-consumer-security-ineffective",
      [recentEnforcementSecuritySource, consumerProceedingWindowSource], d.counterparty,
      "Die durch Zwangsvollstreckung erlangte Sicherung wird mit der Eröffnung des Verfahrens unwirksam (Verbraucherinsolvenzverfahren, Frist drei Monate)",
      d.consumerEnforcementSecurityIneffective, none⟩,
   ⟨"inso-89-enforcement-bar-insolvency-creditors",
      [enforcementBarInsolvencyCreditorsSource], d.counterparty,
      "Die Zwangsvollstreckung ist weder in die Insolvenzmasse noch in das sonstige Vermögen des Schuldners zulässig",
      d.enforcementBarredForInsolvencyCreditors, none⟩,
   ⟨"inso-89-future-salary-bar", [futureSalaryClaimsBarSource], d.debtor,
      "Die Zwangsvollstreckung in künftige Bezüge ist während der Dauer des Verfahrens auch für Gläubiger unzulässig, die keine Insolvenzgläubiger sind",
      d.futureSalaryEnforcementBarred, none⟩,
   ⟨"inso-90-mass-obligations-six-month-bar",
      [massObligationsSixMonthBarSource, chosenContractExcludedSource], d.counterparty,
      "Die Zwangsvollstreckung wegen der Masseverbindlichkeit ist für die Dauer von sechs Monaten seit der Eröffnung unzulässig",
      d.massEnforcementBarred, none⟩,
   ⟨"inso-90-chosen-contract-excluded",
      [chosenContractExcludedSource, massObligationsSixMonthBarSource], d.counterparty,
      "Die Verbindlichkeit gilt nicht als Masseverbindlichkeit im Sinne des § 90 Abs. 1",
      d.chosenContractExcludedFromMassBar, none⟩,
   ⟨"inso-91-no-other-acquisition-of-rights", [noOtherAcquisitionSource], d.counterparty,
      "Das Recht an dem Gegenstand der Insolvenzmasse kann nicht wirksam erworben werden",
      d.rightsAcquisitionBarred, none⟩]

namespace Examples

def basic : Disposition := { debtor := "Schuldner S", counterparty := "Gegenpartei G", objectName := "Maschine M" }

def authorityExample : Disposition := { basic with opened := .yes, estateObject := .yes }

def prohibitionExample : Disposition := { basic with opened := .yes, prohibitionExists := .yes, prohibitionOnlyProtectsCertainPersons := .yes }

def prohibitionOtherExample : Disposition := { basic with opened := .yes, prohibitionExists := .yes, prohibitionOnlyProtectsCertainPersons := .no }

def debtorSaleExample : Disposition := { basic with opened := .yes, estateObject := .yes, disposedByDebtor := .yes, postOpeningDisposition := .yes, onOpeningDay := .no, estateEnriched := .yes }

def sameDayExample : Disposition := { basic with opened := .yes, estateObject := .yes, disposedByDebtor := .yes, onOpeningDay := .yes }

def saleNotEnrichedExample : Disposition := { debtorSaleExample with estateEnriched := .no }

def dischargeExample : Disposition := { basic with opened := .yes, performanceToDebtor := .yes, payableToEstate := .yes, openingKnownToPayer := .no, beforePublication := .no }

def knownOpeningExample : Disposition := { dischargeExample with openingKnownToPayer := .yes }

def beforePublicationExample : Disposition := { basic with opened := .yes, performanceToDebtor := .yes, payableToEstate := .yes, beforePublication := .yes }

def creditorOutsideExample : Disposition := { basic with opened := .yes, isInsolvencyCreditor := .yes, enforcementAttempted := .yes }

def securityLastMonthExample : Disposition := { basic with opened := .yes, isInsolvencyCreditor := .yes, obtainedByEnforcement := .yes, afterApplication := .no, monthsBeforeApplication := 1 }

def securityConsumerExample : Disposition := { securityLastMonthExample with consumerProceeding := true, monthsBeforeApplication := 3 }

def salaryExample : Disposition := { basic with opened := .yes, futureSalaryEnforcement := .yes }

def massExample : Disposition := { basic with opened := .yes, massObligation := .yes, enforcementAttempted := .yes, massObligationByAdministratorAct := .no, chosenContract := .no, monthsSinceOpening := 5 }

def chosenContractExample : Disposition := { massExample with chosenContract := .yes, monthsSinceOpening := 2 }

def rightsExample : Disposition := { basic with opened := .yes, estateObject := .yes, rightsAcquiredAfterOpening := .yes }

theorem authority_transferred_to_administrator_when_opened :
    authorityExample.authorityTransferred.established ∧
    ({ authorityExample with opened := .no } : Disposition).authorityTransferred.established false := by decide

theorem prohibition_only_for_certain_persons_has_no_effect :
    prohibitionExample.certainPersonsProhibitionNoEffect.established ∧
    prohibitionOtherExample.certainPersonsProhibitionNoEffect.established false := by decide

theorem post_opening_debtor_disposition_ineffective :
    debtorSaleExample.debtorDispositionIneffective.established ∧
    ({ debtorSaleExample with postOpeningDisposition := .no } : Disposition).debtorDispositionIneffective.established false := by decide

theorem same_day_disposition_presumed_after_opening :
    sameDayExample.sameDayPresumedIneffective.established ∧
    debtorSaleExample.sameDayPresumedIneffective.established false := by decide

theorem counter_performance_refunded_when_estate_enriched :
    debtorSaleExample.counterPerformanceRefund.established ∧
    saleNotEnrichedExample.counterPerformanceRefund.established false := by decide

theorem performance_to_debtor_discharges_when_opening_unknown :
    dischargeExample.performanceToDebtorDischarge.established ∧
    knownOpeningExample.performanceToDebtorDischarge.established false := by decide

theorem before_publication_performance_presumes_unknown_opening :
    beforePublicationExample.performanceBeforePublicationPresumed.established ∧
    dischargeExample.performanceBeforePublicationPresumed.established false := by decide

theorem insolvency_claims_only_in_procedure :
    creditorOutsideExample.claimsOnlyInProcedure.established ∧
    ({ creditorOutsideExample with isInsolvencyCreditor := .no } : Disposition).claimsOnlyInProcedure.established false := by decide

theorem enforcement_security_ineffective_in_last_month :
    securityLastMonthExample.enforcementSecurityIneffective.established ∧
    ({ securityLastMonthExample with monthsBeforeApplication := 2 } : Disposition).enforcementSecurityIneffective.established false ∧
    securityWindowMonths securityLastMonthExample = 1 ∧ inSecurityWindow securityLastMonthExample := by decide

theorem consumer_security_window_is_three_months :
    securityConsumerExample.consumerEnforcementSecurityIneffective.established ∧
    ({ securityConsumerExample with monthsBeforeApplication := 4 } : Disposition).consumerEnforcementSecurityIneffective.established false ∧
    securityWindowMonths securityConsumerExample = 3 ∧ inSecurityWindow securityConsumerExample := by decide

theorem individual_enforcement_barred_during_proceedings :
    creditorOutsideExample.enforcementBarredForInsolvencyCreditors.established ∧
    ({ creditorOutsideExample with opened := .no } : Disposition).enforcementBarredForInsolvencyCreditors.established false := by decide

theorem future_salary_enforcement_barred_during_proceedings :
    salaryExample.futureSalaryEnforcementBarred.established ∧
    ({ salaryExample with futureSalaryEnforcement := .no } : Disposition).futureSalaryEnforcementBarred.established false := by decide

theorem mass_enforcement_barred_for_six_months :
    massExample.massEnforcementBarred.established ∧
    ({ massExample with monthsSinceOpening := 6 } : Disposition).massEnforcementBarred.established false ∧
    massBarWithinSixMonths massExample ∧
    massBarWithinSixMonths ({ massExample with monthsSinceOpening := 6 } : Disposition) = false := by decide

theorem chosen_contract_excluded_from_mass_bar :
    chosenContractExample.chosenContractExcludedFromMassBar.established ∧
    chosenContractExample.massEnforcementBarred.established false ∧
    massExample.chosenContractExcludedFromMassBar.established false := by decide

theorem rights_acquired_after_opening_cannot_be_acquired :
    rightsExample.rightsAcquisitionBarred.established ∧
    ({ rightsExample with rightsAcquiredAfterOpening := .no } : Disposition).rightsAcquisitionBarred.established false := by decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"inso-" ++ id, description, findings, none, [],
    ["Synthetic Facts; die festgestellten Merkmale werden als Prämissen unterstellt und nicht selbst geprüft."]⟩

def cases : List PackageCase := [
  demo "80-authority"
    "Nach der Eröffnung gehört das Vermögen zur Masse; der Verwalter übernimmt Verwaltung und Verfügung."
    authorityExample.findings,
  demo "80-prohibition"
    "Ein Veräußerungsverbot bezweckt nur den Schutz bestimmter Personen."
    prohibitionExample.findings,
  demo "80-prohibition-other"
    "Ein Veräußerungsverbot bezweckt nicht nur den Schutz bestimmter Personen."
    prohibitionOtherExample.findings,
  demo "81-disposition"
    "Der Schuldner veräußert nach der Eröffnung einen Gegenstand der Masse; die Masse ist durch die Gegenleistung bereichert."
    debtorSaleExample.findings,
  demo "81-same-day"
    "Der Schuldner verfügt am Tag der Eröffnung; eine Verfügung nach der Eröffnung ist nicht gesondert festgestellt."
    sameDayExample.findings,
  demo "81-not-enriched"
    "Der Schuldner verfügt nach der Eröffnung, ohne dass die Masse durch die Gegenleistung bereichert ist."
    saleNotEnrichedExample.findings,
  demo "82-discharge"
    "An den Schuldner wird auf eine zur Masse zu erfüllende Verbindlichkeit geleistet; der Leistende kannte die Eröffnung nicht."
    dischargeExample.findings,
  demo "82-known-opening"
    "Der Leistende kannte die Eröffnung zur Zeit der Leistung."
    knownOpeningExample.findings,
  demo "82-before-publication"
    "Vor der öffentlichen Bekanntmachung der Eröffnung wird an den Schuldner geleistet; die Kenntnis ist nicht festgestellt."
    beforePublicationExample.findings,
  demo "87-only-procedure"
    "Ein Insolvenzgläubiger verfolgt seine Forderung außerhalb des Insolvenzverfahrens."
    creditorOutsideExample.findings,
  demo "88-last-month"
    "Ein Insolvenzgläubiger erlangt im letzten Monat vor dem Antrag durch Zwangsvollstreckung eine Sicherung."
    securityLastMonthExample.findings,
  demo "88-too-old"
    "Die durch Zwangsvollstreckung erlangte Sicherung liegt zwei volle Monate vor dem Antrag."
    ({ securityLastMonthExample with monthsBeforeApplication := 2 } : Disposition).findings,
  demo "88-consumer"
    "Im Verbraucherinsolvenzverfahren erlangt ein Insolvenzgläubiger drei volle Monate vor dem Antrag eine Sicherung durch Zwangsvollstreckung."
    securityConsumerExample.findings,
  demo "89-enforcement-bar"
    "Während des laufenden Verfahrens betreibt ein einzelner Insolvenzgläubiger die Zwangsvollstreckung."
    creditorOutsideExample.findings,
  demo "89-future-salary"
    "Es wird in künftige Forderungen auf Bezüge aus einem Dienstverhältnis des Schuldners vollstreckt."
    salaryExample.findings,
  demo "90-mass-bar"
    "Wegen einer nicht durch eine Rechtshandlung des Verwalters begründeten Masseverbindlichkeit wird fünf volle Monate nach der Eröffnung vollstreckt."
    massExample.findings,
  demo "90-chosen-contract"
    "Die Masseverbindlichkeit beruht auf einem gegenseitigen Vertrag, dessen Erfüllung der Verwalter gewählt hat."
    chosenContractExample.findings,
  demo "90-after-six-months"
    "Wegen einer Masseverbindlichkeit wird sechs volle Monate nach der Eröffnung vollstreckt."
    ({ massExample with monthsSinceOpening := 6 } : Disposition).findings,
  demo "91-rights"
    "Nach der Eröffnung wird ein Recht an einem Gegenstand der Insolvenzmasse erworben."
    rightsExample.findings
]

end Examples

def package : Package :=
  ⟨"administrator-dispositions", "Verwalterbefugnis, Schuldnerdispositionen und Vollstreckungsverbote nach §§ 80-82, 87-91 InsO", Examples.cases⟩

end GermanLegalLean.InsO.AdministratorDispositions
