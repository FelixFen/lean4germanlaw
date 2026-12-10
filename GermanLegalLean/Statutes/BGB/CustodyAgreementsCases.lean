import GermanLegalLean.Statutes.BGB.CustodyPerformance

namespace GermanLegalLean.BGB.CustodyAgreementsCases

open CustodyAgreements CustodyPerformance
open PerformanceBreach (Occurrence)

def happened (id : String) (atTime : Tick) : Occurrence := ⟨id,atTime,.yes⟩
def box : Ref := ⟨"V-19","Jana Hinterlegerin","Bruno Verwahrer","Aktenkiste A1"⟩
def c : Contract := ⟨box,happened "Geschlossenes Verwahrungsverhältnis" 10,70,.ordinaryMovable .yes,.yes,.yes⟩
def depot : Deposit := ⟨box,happened "Sache für diesen Vertrag tatsächlich übergeben" 12,box.depositor,box.keeper,.yes,.unknown,.unknown,.unknown,.unknown⟩
def atCustody (action : Occurrence) : CustodyAt := ⟨⟨box,action⟩,.yes,.unknown,.unknown⟩
def overdueFee : FeeReview := ⟨box,c.concluded,.yes,.yes⟩
def regularCare : CareReview := ⟨atCustody (happened "Konkretes Verhalten bei unentgeltlicher Aufbewahrung" 22),.yes,.yes,.no,.no⟩
def helper : ThirdPerson := ⟨atCustody (happened "Maurer hilft beim Tragen der Kiste" 27),"Tatsächliche Hilfsperson R",.assisting,.yes,.no,.yes⟩
def delegated : ThirdPerson := ⟨atCustody (happened "Tatsächliche Übergabe in selbständige Drittverwahrung" 36),"Dritte Verwahrerin P",.independentCustodian,.yes,.yes,.no⟩
def permission : PlacementPermission := ⟨box,delegated.delegate,happened "Spezifische wirksame Erlaubnis zur Übergabe" 29,.yes,.unknown⟩
def doubt : PermissionReview := .residualDoubt .yes

def proposal := "Vorschlag K13 zur trockenen Lagerung im Nebenraum"
def proposalSent : CustodyPerformance.Communication := ⟨box,proposal,box.keeper,box.depositor,happened "Konkreter Vorschlag geht zu" 22,.yes,.yes⟩
def accepted : CustodyPerformance.Communication := ⟨box,proposal,box.depositor,box.keeper,happened "Hinterlegerin billigt den genauen Vorschlag" 27,.yes,.yes⟩
def change : Change := ⟨proposal,atCustody (happened "Verwahrer wechselt Aufbewahrungsart" 32),"Vereinbarte unisolierte Halle","Trockener Nebenraum",
  .yes,.yes,.no,.informedApproval accepted,.unknown,.yes⟩
def notified : ChangeProcedure := ⟨proposalSent,.unknown,.unknown⟩
def urgent := {change with whetherDelayIsDangerous := .yes, depositorDecision := .noDecision .yes}
def preRefusal := {change with depositorDecision := .informedRefusal accepted}
def lateRefusal := {change with depositorDecision := .informedRefusal {accepted with reached := happened "Ablehnung erst nach Änderung" 34}}
def urgentLaterApproval := {urgent with depositorDecision := .informedApproval {accepted with reached := happened "Billigung erst nach Gefahrenabwehr" 34}}
def urgentAliasedApproval := {urgent with depositorDecision := .informedApproval {accepted with reached := happened depot.handover.name 27}}
def urgentForeignApproval := {urgent with depositorDecision := .informedApproval {accepted with ref := {box with contract := "Anderer Vertrag"}}}

def priorExpense : Expense := ⟨box,"Zahlung für geeigneten Behälter",box.keeper,happened "Vorbereitender Materialkauf nach Vertrag" 11,.preparation .yes,.yes,.yes,.unknown⟩
def paidFor : ExpensePayment := ⟨box,priorExpense.expense,box.keeper,priorExpense.occurred,.found 1450,.yes⟩
def debt : ReimbursementAndRemoval.OutstandingDebt := ⟨⟨priorExpense.expense,box.keeper,box.depositor,box.object⟩,
  "Risiko einer offen gebliebenen Lieferantenforderung","Drittlieferant der konkreten Verwahrungsbox",priorExpense.occurred,.yes,.yes,.yes,.atTime 80 .yes⟩

def hazard : Hazard := ⟨box,"Zerstörerische Ausdünstung dieser Kiste",depot.handover,.yes,.yes,.yes,.no⟩
def damage : ThingDamage := ⟨box,box.keeper,"Kausaler Schaden an der eigenen Lagertechnik",hazard.id,happened "Angegebenes Warnrisiko verwirklicht sich" 45,
  .found 4100,.yes,.unknown⟩
def warned : CustodyPerformance.Communication := ⟨box,hazard.id,box.depositor,box.keeper,happened "Warnung über genau diese Ausdünstung geht zu" 14,.yes,.yes⟩
def noWarning : WarningReview := .noWarning .yes

def amountIs (expected actual : Nat) : Guard := .check "Für den konkret bezeichneten Vorgang errechneter Betrag in Euro-Cent" (actual == expected)
def openResult (g : Guard) : Bool := !(g.established || g.established false)

set_option maxRecDepth 28000
set_option maxHeartbeats 90000000

theorem the_actual_movables_deposit_and_the_implied_fee_use_separate_facts :
    (depot.safekeepingOwed c).established ∧ (overdueFee.implied c).established ∧
    ({depot with handover := {depot.handover with established := .no}}.safekeepingOwed c).established false ∧
    ({overdueFee with noExpressFeeOrFreeTerms := .no}.implied c).established false ∧
    ({depot with ref := {box with object := "Andere Kiste"}}.safekeepingOwed c).established false ∧
    ({depot with handedBy := "Wirksam beauftragte Übergabeperson",legallyHandedForIdentifiedDepositor := .yes}.safekeepingOwed c).established ∧
    openResult ({depot with handedBy := "Nur tatsächlich handelnde Person"}.safekeepingOwed c) ∧
    openResult ({overdueFee with attachedToConclusion := {c.concluded with established := .no}}.implied c) ∧
    openResult ({overdueFee with couldBeExpectedOnlyForFeeInThoseCircumstances := .unknown}.implied c) := by decide +kernel

theorem gratuitous_custody_observes_own_care_except_gross_negligence_and_intent :
    (regularCare.ownStandard c depot).established ∧ (regularCare.answersForFault c depot).established false ∧
    ({regularCare with grossNegligenceInThisConduct := .yes}.answersForFault c depot).established ∧
    ({regularCare with usedOwnUsualCareForComparableAffair := .no}.answersForFault c depot).established ∧
    ({regularCare with custodyUndertakenWithoutCharge := .no}.ownStandard c depot).established false := by decide +kernel

theorem the_authorized_new_custodian_is_distinct_from_an_assistant_used_for_performance :
    (delegated.defaultBars c depot doubt).established ∧
    ({delegated with actuallyActedInThatRoleForThisCustody := .no}.defaultBars c depot doubt).established ∧
    (delegated.keeperOnlyAnswersForPlacement c depot (.legallyGranted permission)).established ∧
    (delegated.ownPlacementFault c depot (.legallyGranted permission)).established ∧
    (delegated.assistantFaultAttributed c depot).established false ∧
    (helper.assistantFaultAttributed c depot).established ∧
    (helper.defaultBars c depot doubt).established false ∧
    openResult (delegated.placedWithPermission c depot (.explicitlyExcluded .no)) ∧
    (delegated.placedWithPermission c depot (.legallyGranted {permission with grant := happened "Späte Erlaubnis" 37})).established false := by decide +kernel

theorem power_to_change_notification_waiting_and_danger_are_separate :
    (change.substantivePower c depot).established ∧
    (notified.fulfilled change c depot).established ∧
    (change.permittedWithProcedure c depot (.found (some notified))).established ∧
    (change.permittedWithProcedure c depot (.found none)).established false ∧
    (preRefusal.substantivePower c depot).established false ∧
    (lateRefusal.substantivePower c depot).established ∧
    (notified.fulfilled lateRefusal c depot).established false ∧
    (urgentLaterApproval.permittedWithProcedure c depot (.found none)).established ∧
    openResult (urgentAliasedApproval.permittedWithProcedure c depot (.found none)) ∧
    openResult (urgentForeignApproval.permittedWithProcedure c depot (.found none)) ∧
    (urgent.permittedWithProcedure c depot (.found none)).established ∧
    (urgent.dutyToNotifyAndWait c depot).established false := by decide +kernel

theorem paid_expense_and_specific_outstanding_debt_are_different_eligible_positions :
    (priorExpense.reimbursement c depot paidFor (amountIs 1450)).established ∧
    ({priorExpense with reasonablyRegardedAsNecessaryAtThisTime := .no}.reimbursement c depot paidFor (amountIs 1450)).established false ∧
    (priorExpense.reimbursement c depot {paidFor with expense := "Fremde Rechnung"} (amountIs 1450)).established false ∧
    (priorExpense.releaseOwed c depot debt).established ∧
    (priorExpense.allowSecurityInstead c depot debt).established := by decide +kernel

theorem damage_from_the_identified_hazard_is_subject_to_three_independent_defenses :
    (damage.amountOwed c depot hazard noWarning (amountIs 4100)).established ∧
    (damage.amountOwed c depot {hazard with depositorKnewAtDeposit := .no} noWarning (amountIs 4100)).established ∧
    (damage.entitlement c depot {hazard with depositorKnewAtDeposit := .no,depositorOughtToHaveKnownAtDeposit := .no} noWarning).established false ∧
    (damage.entitlement c depot {hazard with custodianActuallyKnewWithoutWarningAtLegallyRelevantTime := .yes} noWarning).established false ∧
    (damage.entitlement c depot hazard (.actual warned .yes .unknown)).established false ∧
    openResult (damage.entitlement c depot hazard (.actual {warned with about := "Ausdrücklich anderes Risiko"} .yes .unknown)) ∧
    openResult (damage.entitlement c depot {hazard with propertyAtDeposit := {depot.handover with established := .no}} noWarning) ∧
    (damage.entitlement c depot {hazard with id := "Andere Beschaffenheit"} noWarning).established false := by decide +kernel

private def result (id label : String) (sources : List String) (g : Guard) : Branch String := ⟨id,sources,box.contract,label,g,none⟩
private def demo (id desc : String) (findings : List (Branch String)) : PackageCase := ⟨id,desc,findings,some c.asOf,[],[]⟩

def dog : Ref := ⟨"PENSION-01","Jana Hinterlegerin","Bruno Verwahrer","Hund Kito"⟩
def dogDeposit : Deposit := {depot with ref := dog, handover := happened "Hund Kito wird in der Pension übergeben" 12}

def reviewed (r : Ref) (q : CustodyQuestion) : AnimalRuleReview := ⟨r,q,10,70,.noDifferentRule .yes⟩

def dogWith (reviews : List AnimalRuleReview) : Contract := {c with
  ref := dog
  concluded := happened "Eigenständiger Verwahrungsvertrag für Hund Kito" 10
  objectKind := .animal ⟨.yes,.yes,reviews⟩}

def dogSafekeeping := reviewed dog .safekeeping
def dogContract := dogWith [dogSafekeeping]
def hypotheticalOverride := {dogSafekeeping with otherRule := .differentRule "Fiktive, genau für diese Aufbewahrung geltende Vorschrift" .yes}
def dogFee : FeeReview := ⟨dog,dogContract.concluded,.yes,.yes⟩

theorem animal_safekeeping_requires_corresponding_application_for_the_actual_subject:
    (dogDeposit.safekeepingOwed dogContract).established ∧ dogContract.objectKind.movable.established false ∧
    (dogDeposit.safekeepingOwed (dogWith [hypotheticalOverride])).established false ∧
    (dogDeposit.safekeepingOwed {dogContract with effectiveAgreementForSafekeeping := .no}).established false ∧
    openResult (dogDeposit.safekeepingOwed (dogWith [])) ∧
    openResult (dogDeposit.safekeepingOwed (dogWith [{dogSafekeeping with fromTime := 13}])) ∧
    openResult (dogDeposit.safekeepingOwed (dogWith [{dogSafekeeping with ref := box}])) ∧
    (dogDeposit.safekeepingOwed (dogWith [dogSafekeeping,{dogSafekeeping with fromTime := 11,throughTime := 21}])).established ∧
    (dogDeposit.safekeepingOwed (dogWith [hypotheticalOverride,hypotheticalOverride])).established false ∧
    openResult (dogDeposit.safekeepingOwed (dogWith [dogSafekeeping,hypotheticalOverride])) := by decide +kernel

theorem a_fee_requires_its_own_animal_rule_assessment:
    openResult (dogFee.implied dogContract) ∧
    (dogFee.implied (dogWith [dogSafekeeping,reviewed dog .impliedFee])).established := by decide +kernel

private def animalResult (id label : String) (sources : List String) (g : Guard) : Branch String :=
  ⟨id,sources,dog.object,label,g,none⟩

def cases : List PackageCase := [
  demo "688-689-VERWAHRUNG-UND-VERGÜTUNG" "Die Hinterlegerin übergibt genau die vereinbarte Aktenkiste. Die Verwahrung ist unter den bestätigten konkreten Umständen nur entgeltlich zu erwarten." [
    result "aufbewahren" "Der Verwahrer muss die tatsächlich übergebene bewegliche Sache aufbewahren" [dutySource]
      (depot.safekeepingOwed c),
    result "vergütung" "Die Vergütung gilt als vereinbart" [feeSource] (overdueFee.implied c),
    result "vergütungserwartung-offen" "Die konkrete Erwartung entgeltlicher Verwahrung trägt die stillschweigende Vergütungsabrede" [feeSource]
      ({overdueFee with couldBeExpectedOnlyForFeeInThoseCircumstances := .unknown}.implied c)],
  demo "690-691-VERANTWORTUNG-UND-DRITTE" "Unentgeltliche Verwahrung und konkrete eigene Sorgfalt. In unabhängig geprüften Varianten übernimmt eine Dritte selbständig oder hilft nur bei der Aufbewahrung." [
    result "eigenübliche-sorgfalt" "Für die unentgeltliche Verwahrung gilt der Maßstab der eigenüblichen Sorgfalt" [ownCareSource]
      (regularCare.ownStandard c depot),
    result "grob-fahrlässig" "Die Verantwortlichkeit für grob fahrlässiges Handeln bleibt trotz eigenüblicher Sorgfalt bestehen" [ownCareSource]
      ({regularCare with grossNegligenceInThisConduct := .yes}.answersForFault c depot),
    result "zweifel" "Im festgestellten Zweifelsfall ist die Verwahrung durch eine selbständig tätige Dritte nicht gestattet" [thirdDefaultSource]
      (delegated.defaultBars c depot doubt),
    result "eigenes-übergabeverschulden" "Bei konkret gestatteter Drittverwahrung haftet der Verwahrer für seinen belegten eigenen Fehler beim Übergang" [delegatedFaultSource]
      (delegated.ownPlacementFault c depot (.legallyGranted permission)),
    result "gehilfe-278" "Der Fehler der eingesetzten Hilfsperson ist dem Verwahrer nach § 278 zuzurechnen" [servantSource]
      (helper.assistantFaultAttributed c depot)],
  demo "692-ÄNDERUNG-DER-AUFBEWAHRUNG" "Eine andere Unterbringung wird aufgrund konkreter Umstände erwogen. Vorgang, Anzeige und Antwort der Hinterlegerin liegen in belegter Reihenfolge vor." [
    result "annäherung-an-willen" "Der Verwahrer durfte unter den konkreten Umständen informierte Billigung annehmen" [changeSource]
      (change.substantivePower c depot),
    result "verfahren" "Die Anzeige ging vor der Änderung zu und die konkrete Entschließung wurde abgewartet" [changeNoticeSource]
      (notified.fulfilled change c depot),
    result "gefährlicher-aufschub" "Bei belegter Gefahr darf ohne vorangehendes Abwarten gehandelt werden" [changeSource,changeNoticeSource]
      (urgent.permittedWithProcedure c depot (.found none)),
    result "bekannte-ablehnung" "Trotz einer vorher zugegangenen Ablehnung durfte die Billigung für die Änderung unterstellt werden" [changeSource]
      (preRefusal.substantivePower c depot)],
  demo "693-AUFWAND-UND-FREISTELLUNG" "Der Verwahrer beschafft nach Vertragsschluss vor der Übergabe eine geeignete Box. Die separate Variante behandelt eine noch offene Lieferantenrechnung." [
    result "ausgabe" "Der rechtlich erforderliche und tatsächlich bezahlte Aufwand ist mit 14,50 Euro zu ersetzen" [expenseSource]
      (priorExpense.reimbursement c depot paidFor (amountIs 1450)),
    result "verbindlichkeit" "Eine eigene noch offene, genau dafür eingegangene Verbindlichkeit trägt die Freistellung" [expenseSource]
      (priorExpense.releaseOwed c depot debt),
    result "fremde-position" "Ein tatsächlich bezahlter, aber ausdrücklich fremder Kostenposten trägt die Erstattung dieser Ausgabe" [expenseSource]
      (priorExpense.reimbursement c depot {paidFor with expense := "Ausdrücklich andere Ausgabe"} (amountIs 1450))],
  demo "694-SCHADEN-DURCH-BESCHAFFENHEIT" "Eine konkret gefährliche Eigenschaft der übergebenen Sache verursacht beim Verwahrer einen bezifferten Schaden. Kenntnis, Erkennbarkeit und Warnung werden in jeweils eigenen Fällen variiert." [
    result "ursächlicher-schaden" "Hinterleger haftet für den kausal verursachten Schaden von 41 Euro" [hazardSource]
      (damage.amountOwed c depot hazard noWarning (amountIs 4100)),
    result "nicht-erkennbar" "Die konkret gefährliche Beschaffenheit war dem Hinterleger weder bekannt noch erkennbar" [ignoranceSource]
      ({hazard with depositorKnewAtDeposit := .no,depositorOughtToHaveKnownAtDeposit := .no}.depositorCouldNotKnow c depot),
    result "anzeige" "Rechtzeitig erfolgte einschlägige Warnung begründet die Ausnahme" [warningSource]
      ((WarningReview.actual warned .yes .unknown).exempts hazard c depot damage.arose),
    result "vorwissen" "Der Verwahrer kannte die gefährliche Beschaffenheit im maßgeblichen Zeitpunkt unabhängig von einer Anzeige" [knowledgeSource]
      ({hazard with custodianActuallyKnewWithoutWarningAtLegallyRelevantTime := .yes}.custodianKnew c depot),
    result "andere-warnung" "Eine Warnung über eine andere Eigenschaft klärt die konkrete Ersatzpflicht" [warningSource,hazardSource]
      (damage.entitlement c depot hazard (.actual {warned with about := "Fremde Gefahr"} .yes .unknown))],
  demo "688-689-TIERPENSION-ANWENDUNGSBEREICH" "Kito wurde aufgrund eines eigenständigen Aufbewahrungsvertrags übergeben. Die rechtliche Prüfung einer anderen Bestimmung ist für die Aufbewahrung und für die Vergütung getrennt eingetragen. Die verdrängende Regel in der Gegenvariante ist fiktiv." [
    animalResult "aufbewahrung" "Der Verwahrer muss das in seiner Pension tatsächlich übergebene Tier aufbewahren"
      [dutySource,Objects.analogousSource] (dogDeposit.safekeepingOwed dogContract),
    animalResult "keine-sache" "Das als Tier eingeordnete Verwahrungsobjekt ist keine Sache"
      [Objects.animalSource] (.deny dogContract.objectKind.movable),
    animalResult "fiktive-spezialregel" "Auch bei der unterstellten entgegenstehenden Spezialbestimmung entsteht die entsprechende gewöhnliche Aufbewahrungspflicht"
      [dutySource,Objects.analogousSource] (dogDeposit.safekeepingOwed (dogWith [hypotheticalOverride])),
    animalResult "erst-später-geprüft" "Die erst später erfasste Prüfung der Sonderregeln trägt die Pflicht schon am Übergabetag"
      [dutySource,Objects.analogousSource] (dogDeposit.safekeepingOwed (dogWith [{dogSafekeeping with fromTime := 13}])),
    animalResult "vergütung-offen" "Allein die Prüfung der ausdrücklich vereinbarten Aufbewahrung trägt auch die Anwendung der Vergütungsregel"
      [feeSource,Objects.analogousSource] (dogFee.implied dogContract),
    animalResult "vergütung-geprüft" "Die Vergütung gilt nach Prüfung dieser eigenen Rechtsfrage als stillschweigend vereinbart"
      [feeSource,Objects.analogousSource] (dogFee.implied (dogWith [dogSafekeeping,reviewed dog .impliedFee]))]]

def package : Package := ⟨"custody-agreements","Vertrag, Verwahrungspflichten, Aufwendungen und Schadensersatz nach §§ 688–694 BGB",cases⟩

end GermanLegalLean.BGB.CustodyAgreementsCases
