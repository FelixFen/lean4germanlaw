import GermanLegalLean.Statutes.BGB.EarlyAccruedGainsCutoff
import GermanLegalLean.Statutes.BGB.AccruedGainsAssetOrder

namespace GermanLegalLean.BGB.EarlyAccruedGainsCases

open FamilySupport MaritalPropertyAdministration AccruedGainsValuation AccruedGainsAccounting
open AccruedGainsClaim EarlyAccruedGains EarlyAccruedGainsCutoff
open MarriageImpediments (Key)
open Std.Internal (mkRat)

private def spouses : Key := ⟨"Ehe H77","Timo Wahl","Mara Lotz"⟩
private def couple : Couple := ⟨spouses,150,620,.yes,.yes,.no⟩
private def regime : Regime := ⟨couple,100,150,.noEffectiveDifferentAgreement .yes⟩
private def legalContext : EarlyAccruedGains.Context :=
  ⟨regime,"Familiensache A65",spouses.second,spouses.first,300,.yes,.yes⟩
private def separation : LongSeparation := ⟨spouses,.known 160,some 300,.yes,.yes⟩
private def jeopardy : Jeopardy :=
  ⟨spouses,legalContext.docket,"Beabsichtigte Übertragung aller maßgeblichen Aktiva",spouses.second,.assetsAsAWhole,
    .yes,.yes,.yes,.no,.unknown⟩
private def neglect : EconomicNeglect :=
  ⟨spouses,spouses.first,"Laufender Familienunterhalt für die eheliche Haushaltsführung",.yes,.yes,.yes⟩
private def previousDisclosure : DisclosureRequest :=
  ⟨"Auskunftsantrag T82",.known 250,.yes⟩
private def refusal : PersistentRefusal :=
  ⟨spouses,spouses.second,spouses.first,legalContext.docket,.yes,.no,some previousDisclosure,.yes,.no⟩
private def proceed (reason : Ground) : Review := ⟨legalContext,[reason],.yes⟩
private def basic := proceed (.separation separation)
private def needyOpposite : Review := {basic with
  context.applicant := spouses.first
  context.otherSpouse := spouses.second
  context.prospectiveEqualizationCreditor := .no}
private def filing : Filing :=
  ⟨spouses,legalContext.docket,"Antrag U41",legalContext.applicant,.equalizationUponEarlyDissolution,.known 300,.yes⟩
private def court : FinalOrder :=
  ⟨spouses,filing.application,"Beschluss F51",.known 430,.known 500,.yes⟩
private def endCase : EndOfRegime := ⟨spouses,court.order,court.final,.yes⟩
private def unit := "Vergleichseuro"
private def schedule (person : String) : Schedule :=
  ⟨⟨spouses,person,unit⟩,regime,endCase,100,.yes,.unknown⟩
private def cutoff : CutoffReview := ⟨basic,filing,court,.unknown⟩

private def position (s : Schedule) (id : String) (t amount : Tick) : Position :=
  ⟨s.scope,id,.asset (.ordinary ⟨t,unit,some amount,.yes⟩),.yes⟩

private def file (s : Schedule) (stichtag closing : Nat) : GainFile :=
  ⟨s,⟨s.scope,"Anfangsvermögen",[position s "Anfangsbestand" 100 1000],.yes⟩,[],.yes,
    ⟨s.scope,"Endvermögen",[position s "Am festgesetzten Stichtag vorhandenes Bankvermögen" stichtag closing],.yes⟩,[],.yes,none⟩

private def amountAtApplication : Option ClaimReview := do
  let payer ← cutoff.effectiveSchedule (schedule spouses.first)
  let payee ← cutoff.effectiveSchedule (schedule spouses.second)
  return ⟨"Früher Ausgleich G14",file payer 300 3000,file payee 300 2000,.terminationWhileBothLiving ⟨endCase,.yes⟩,
    .clearCasesOnly⟩

private def amountAtEnd : ClaimReview :=
  let payer := {schedule spouses.first with cutoff := .termination .yes}
  let payee := {schedule spouses.second with cutoff := .termination .yes}
  ⟨"Vergleich für tatsächliches Ende",file payer 500 5000,file payee 500 3000,.terminationWhileBothLiving ⟨endCase,.yes⟩,
    .clearCasesOnly⟩

private def gifted (s : Schedule) (date : Tick) : PrivilegedAcquisition :=
  ⟨s.scope,"Schenkung von außen",date,.gift,.yes,.yes,[⟨position s "Sparguthaben aus Schenkung" date 100,.no⟩],.yes⟩

private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def row (rows : List (Branch String)) (name : String) : Bool :=
  rows.any (fun b => b.id == name && b.supported)

set_option maxRecDepth 26000
set_option maxHeartbeats 35000000

theorem separation_at_the_boundary_does_not_let_a_premature_or_premarital_period_qualify :
    basic.earlySettlement.established ∧
    ({basic with context.currentAssessment := 299}.earlySettlement).established false ∧
    openGuard (proceed (.separation {separation with threeYearBoundaryLegallyCalculated := .unknown})).earlySettlement ∧
    (proceed (.separation {separation with began := .known 90})).earlySettlement.established false ∧
    ({basic with applicableGroundsFullyReviewed := .unknown}.earlySettlement).established := by decide

theorem danger_depends_on_this_threat_and_its_serious_connection_to_fulfilment :
    (proceed (.danger jeopardy)).earlySettlement.established ∧
    (proceed (.danger {jeopardy with fulfillmentSeriouslyEndangeredByThisAct := .no})).earlySettlement.established false ∧
    (proceed (.danger {jeopardy with actHasAlreadyTakenPlaceByReview := .yes})).earlySettlement.established false ∧
    openGuard (proceed (.danger {jeopardy with actLegallyOfThisKind := .unknown})).earlySettlement ∧
    (proceed (.danger {jeopardy with kind := .disadvantageousAction})).earlySettlement.established := by decide

theorem any_spouse_can_seek_dissolution_without_inverting_the_payment_claim :
    needyOpposite.earlySettlement.established false ∧ needyOpposite.earlyDissolution.established ∧
    openGuard ({needyOpposite with grounds := [.danger jeopardy]}.earlyDissolution) ∧
    ({needyOpposite with grounds := [.danger {jeopardy with
      correspondingApplicationForOtherCreditorConfirmed := .yes}]}.earlyDissolution).established := by decide

theorem culpable_failure_needs_a_further_forecast_of_nonperformance :
    (proceed (.default neglect)).earlySettlement.established ∧
    (proceed (.default {neglect with unlikelyToFulfillLater := .no})).earlySettlement.established false ∧
    (proceed (.default {neglect with culpable := .no})).earlySettlement.established false ∧
    openGuard (proceed (.default {neglect with unlikelyToFulfillLater := .unknown})).earlySettlement := by decide

theorem sufficient_reason_or_missing_persistence_is_separate_from_prior_refusal_until_request :
    let history := {refusal with refusalNowPersistent := .no}
    (refusal.now legalContext).established ∧ (history.now legalContext).established false ∧
    (history.untilRequest legalContext).established ∧ (proceed (.refusal history)).earlySettlement.established ∧
    ({history with sufficientReasonForPriorRefusal := .yes}.untilRequest legalContext).established false ∧
    ({history with earlierRequest := some {previousDisclosure with requested := .known 90}}.untilRequest legalContext).established false ∧
    openGuard ({history with earlierRequest := none}.untilRequest legalContext) := by decide

theorem finality_and_the_identified_proceeding_control_separation_of_property :
    (court.rule filing legalContext).supported ∧ (court.rule filing legalContext).eventAt = some 500 ∧
    ({court with final := ⟨.no,none⟩}.terminates filing legalContext).established false ∧
    ({court with application := "Anderer Antrag"}.terminates filing legalContext).established false ∧
    openGuard ({court with final := ⟨.unknown,none⟩}.terminates filing legalContext) := by decide

theorem a_qualified_application_changes_the_values_but_not_the_date_of_accrual :
    (schedule spouses.first).closingAt = none ∧
    (amountAtApplication.bind (·.debtor.schedule.closingAt)) = some 300 ∧
    (amountAtApplication.bind ClaimReview.payable) = some (mkRat 500 1) ∧
    amountAtEnd.payable = some (mkRat 1000 1) ∧
    (amountAtApplication.any fun c => c.rules.any fun result =>
      result.id == "entstehung-der-ausgleichsforderung" && result.eventAt == some 500 && result.supported) ∧
    (cutoff.stichtag amountAtEnd.debtor.schedule gainCutoffSource).gaps.any (·.evidence == Evidence.disputed) := by decide

theorem both_types_of_qualified_application_can_set_the_cutoff_and_foreign_records_cannot :
    let dissolution := {cutoff with filing.kind := .earlyDissolutionOnly}
    (dissolution.effectiveSchedule (schedule spouses.first)).any (fun s => s.closingAt == some 300) ∧
    ({cutoff with filing.docket := "Andere Familiensache"}.stichtag (schedule spouses.first) gainCutoffSource).established false ∧
    ({cutoff with filing.filed := .known 302}.effectiveSchedule (schedule spouses.first)).isNone ∧
    openGuard ({cutoff with decision.final := ⟨.unknown,none⟩}.stichtag (schedule spouses.first) gainCutoffSource) := by decide

theorem a_binding_determination_can_supply_the_original_filing_despite_later_substantive_review :
    let laterReview := {cutoff with basis.context.currentAssessment := 430}
    let determined := {laterReview with bindingDeterminationOfThisFilingAsRelevant := .yes}
    openGuard (laterReview.stichtag (schedule spouses.first) gainCutoffSource) ∧
    (determined.effectiveSchedule (schedule spouses.first)).any (fun s => s.closingAt == some 300) ∧
    ({determined with filing.application := "Unverbundener Antrag"}.effectiveSchedule (schedule spouses.first)).isNone := by decide

theorem competing_confirmed_end_routes_leave_the_operative_schedule_open :
    let sameEndAsDivorce : AccruedGainsAssetOrder.DivorceCutoff :=
      ⟨spouses,"Anderer Antrag in als Scheidung bezeichneter Akte",endCase.docket,.known 340,.known 500,.yes⟩
    let ordinary := schedule spouses.first
    (cutoff.effectiveSchedule ordinary).any (fun s =>
      (sameEndAsDivorce.applies s).gaps.any (·.evidence == .disputed) &&
        (sameEndAsDivorce.effectiveSchedule s).isNone) ∧
    (sameEndAsDivorce.effectiveSchedule ordinary).any (fun s =>
      (cutoff.stichtag s gainCutoffSource).gaps.any (·.evidence == .disputed) &&
        (cutoff.effectiveSchedule s).isNone) := by decide

theorem a_preapplication_acquisition_and_one_after_filing_have_different_calculation_effects :
    (cutoff.effectiveSchedule (schedule spouses.first)).any (fun s =>
      (gifted s 290).contribution s == some 100 && (gifted s 310).contribution s == some 0) ∧
    (gifted amountAtEnd.debtor.schedule 310).contribution amountAtEnd.debtor.schedule = some 100 := by decide

private def demo (id description : String) (rules : List (Branch String)) : PackageCase :=
  ⟨"ZAG-" ++ id,description,rules,some couple.asOf,[],[]⟩

def cases : List PackageCase := [
  demo "DREIJAHRESGRENZE-ERREICHT" "Zur Stellung des Antrags ist der rechtlich abgegrenzte Dreijahreszeitraum ununterbrochen vollendet."
    basic.rules,
  demo "DREIJAHRESGRENZE-NOCH-NICHT-ERREICHT" "Die für den Fall rechtlich bestimmte Dreijahresgrenze liegt am Folgetag."
    {basic with context.currentAssessment := 299}.rules,
  demo "KONKRETE-ERHEBLICHE-ERFUELLUNGSGEFAHR" "Eine konkret bezeichnete Übertragung des Vermögens im Ganzen ist zu befürchten. Sie gefährdet die Erfüllung erheblich."
    (proceed (.danger jeopardy)).rules,
  demo "BEFUERCHTETE-HANDLUNG-OHNE-SCHWERE-FOLGE" "Die bezeichnete Handlung ist zu befürchten. Eine erhebliche Gefährdung der Erfüllung ist nach der Fallprüfung ausgeschlossen."
    (proceed (.danger {jeopardy with fulfillmentSeriouslyEndangeredByThisAct := .no})).rules,
  demo "LAENGERFRISTIGE-SCHULDHAFTE-NICHTERFUELLUNG-DAUERT-VORAUSSICHTLICH-FORT" "Längerfristige schuldhafte Nichterfüllung ehelicher Wirtschaftspflichten und weitere voraussichtliche Nichterfüllung sind belegt."
    (proceed (.default neglect)).rules,
  demo "KUENFTIGE-ERFUELLUNG-OFFEN" "Die Pflichtverletzung liegt vor. Die weitere Erfüllung bleibt offen."
    (proceed (.default {neglect with unlikelyToFulfillLater := .unknown})).rules,
  demo "BEHARRLICHE-GRUNDLOSE-AUSKUNFTSVERWEIGERUNG" "Der andere Ehegatte verweigert die Auskunft über den Vermögensbestand weiterhin beharrlich ohne ausreichenden Grund."
    (proceed (.refusal refusal)).rules,
  demo "AUSKUNFT-SPAETER-ERTEILT" "Der andere Ehegatte verweigerte bis zum zugeordneten Auskunftsantrag beharrlich und ohne Grund. Er erteilte die Auskunft später."
    (proceed (.refusal {refusal with refusalNowPersistent := .no})).rules,
  demo "NICHT-AUSGLEICHSBERECHTIGTER-KANN-AUFHEBUNG-VERLANGEN" "Beim belegten dreijährigen Getrenntleben erfüllt der andere Ehegatte den Aufhebungsgrund aus derselben Ehe."
    needyOpposite.rules,
  demo "VORZEITIGER-AUSGLEICH-MIT-BERECHNUNG" "Antrag auf vorzeitigen Ausgleich zum Zeitpunkt 300, Beschluss zum Zeitpunkt 430 und Rechtskraft zum Zeitpunkt 500. Die Antragswerte ergeben einen Ausgleich von 500 Vergleichseuro."
    (cutoff.rules (schedule spouses.first) ++ [court.rule filing legalContext] ++ (amountAtApplication.map (·.rules)).getD []),
  demo "VORZEITIGE-RECHTSKRAFT-NOCH-OFFEN" "Der Beschluss über die vorzeitige Aufhebung liegt vor. Die Rechtskraft ist noch unbekannt."
    (let wait := {court with final := ⟨.unknown,none⟩}
     {cutoff with decision := wait}.rules (schedule spouses.first) ++ [wait.rule filing legalContext]),
  demo "MASSGEBLICHER-ANTRAG-BEI-SPAETERER-BEURTEILUNG" "Die Voraussetzungen wurden zu einer späteren Zeit beurteilt. Die gerichtliche Feststellung ordnet für § 1387 den ursprünglichen wirksamen Antrag als maßgeblich zu."
    ({cutoff with basis.context.currentAssessment := 430,bindingDeterminationOfThisFilingAsRelevant := .yes}.rules
      (schedule spouses.first)),
  demo "VORZEITIGER-ANTRAG-ANDERE-AKTE" "Die gerichtliche Aufhebungsentscheidung betrifft einen anderen Antrag."
    (let foreign := {court with application := "Anderer Antrag"}
     {cutoff with decision := foreign}.rules (schedule spouses.first) ++ [foreign.rule filing legalContext])]

def package : Package :=
  ⟨"early-accrued-gains","Vorzeitiger Zugewinnausgleich, Berechnungsstichtag und Gütertrennung (§§ 1385–1388 BGB)",cases⟩

end GermanLegalLean.BGB.EarlyAccruedGainsCases
