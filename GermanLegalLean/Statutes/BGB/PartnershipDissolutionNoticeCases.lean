import GermanLegalLean.Statutes.BGB.PartnershipDissolutionNotice
import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.BGB.PartnershipDissolutionNoticeCases

open PartnershipFormationAndSeat (Company Ref)
open PartnershipDissolutionGrounds (terminationSource)
open PartnershipDissolutionNotice
open PerformanceBreach (Occurrence)

private def event (name : String) (time : Tick) : Occurrence := ⟨name,time,.yes⟩

private def company : Company :=
  let ref : Ref := ⟨"Gewächshaus GbR","Gesellschaftsvereinbarung H4"⟩
  let form := event "Abschluss H4" 100
  ⟨⟨ref,form,["Ada","Bela"],"Gewächshaus für den gemeinsamen Betrieb",900,.yes,.yes,.yes⟩,
    .found (some ⟨ref,form,.yes,.unknown,.yes,.no,.unknown⟩),.found none⟩

private def incident : DutyIncident :=
  ⟨⟨company.formation.ref,event "Konkret ausgefallene Wasserzufuhr H9" 155,.unknown⟩,
    ⟨company.formation.ref,"Bela","§ 8 H4","Rechtzeitige Wartung der einzigen Wasserzufuhr",.yes,.yes⟩,.yes⟩

private def permission : Permission := ⟨⟨company.formation.ref,"Ada",incident.event.occurrence.name,220⟩,
  .wrongfulBreach incident .yes .intentional,.yes,.yes⟩

private def letter : Invocation := ⟨company.formation.ref,"Ada","Kündigungsschreiben K4",
  event "Abgabe K4" 220,event "Rechtlicher Zugang K4 bei der GbR" 225,"Bela als Empfangsperson der GbR",.assessed .yes,.unknown,.unknown,.yes,.yes,
  .found ⟨company.formation.ref,"Kündigungsschreiben K4",incident.event.occurrence.name,
    event "Rechtlicher Zugang K4 bei der GbR" 225,.yes,.yes⟩⟩

private def interimReview (ground : Evidence) (id : String := "Rechtlicher Zugang K4 bei der GbR") : AccessTimeReview :=
  ⟨letter.ref,letter.declaration,permission.key.occurrence,event id 225,ground,.yes⟩

private def absence : Receipt.Case := {
  id := "Access-K4"
  description := "Zugang der Auflösungserklärung K4"
  declaration := letter.declaration
  addressee := letter.recipient
  madeAt := 220
  asOf := 900
  applicableText := .yes
  addressedDeclaration := .yes
  declarationMade := .yes
  inAbsence := .yes
  recipient := .capable
  deliveries := [⟨225,.addressee,.declaration,.yes,.yes,.yes,.no⟩]
  deliveryHistoryClosed := .yes
  countermandHistoryClosed := .yes }

private def bar : Restriction := ⟨company.formation.ref,"§ 11 H4 enthält absoluten Kündigungsausschluss",company.formation.founded,
  .exclusion,.yes,.yes,.unknown,.unknown⟩

private def mandatoryPeriod : Restriction := {bar with clause := "§ 11 H4 nennt eine Zwangswartezeit nach wichtigem Grund",kind := .noticePeriod}

private def emit (id description : String) (label : List String) (scope : String) (g : Guard) (time : Tick) : Branch String :=
  ⟨id,label,scope,description,g,if g.established then some time else none⟩

private def review (name description : String) (r : Invocation := letter) (p : Permission := permission)
    (k : Restriction := bar) : PackageCase :=
  let scope := r.ref.company ++ " · " ++ r.fromPartner ++ " · " ++ r.declaration
  let reasonFindings := match p.reason with
    | .wrongfulBreach _ _ _ => [emit "731-intentional-or-gross-breach-established" "Die vorsätzliche oder grob fahrlässige Verletzung der konkret wesentlich geschuldeten Vertragspflicht ist festgestellt." [misconductSource]
        (scope ++ " · " ++ p.key.occurrence) (p.qualifiedGround company) p.reason.event.occurrence.atTime]
    | .dutyImpossible _ _ => [emit "731-impossible-essential-duty-established" "Die Erfüllung der wesentlichen Vertragspflicht des anderen Gesellschafters ist unmöglich geworden." [impossibilitySource]
        (scope ++ " · " ++ p.key.occurrence) (p.qualifiedGround company) p.reason.event.occurrence.atTime]
    | _ => []
  let d := r.ground company p
  ⟨"V731-" ++ name,description,reasonFindings ++ [
    emit "731-may-terminate-whole-company-immediately" "Die betreffende Person darf diese Gesellschaft wegen des konkret beurteilten wichtigen Grundes ohne Einhaltung einer Kündigungsfrist kündigen."
      [permissionSource] (scope ++ " · " ++ p.key.occurrence) (p.mayTerminate company) p.key.assessmentAt,
    ⟨"731-and-729-dissolution-on-effective-reception",[permissionSource,terminationSource],scope,
      "Die auf die ganze Gesellschaft gerichtete Auflösungskündigung wirkt beim konkret belegten rechtlichen Zugang.",d.conditions,d.time⟩,
    emit "731-contractual-bar-is-invalid" "Die konkret bezeichnete Klausel, die dieses Recht ausschließt oder gesetzwidrig einschränkt, ist unwirksam."
      [mandatorySource] (k.ref.company ++ " · " ++ k.clause) (k.invalid company) k.agreed.atTime
  ],some company.formation.asOf,[],[
    "Die rechtlich festgestellte wesentliche Pflicht, ihr Verletzungsvorgang, die verbindliche Beurteilung der Interessen und der maßgebliche Zugangsweg sind eigene Prämissen."]⟩

set_option maxRecDepth 17600
set_option maxHeartbeats 1200000

theorem intent_gross_negligence_and_lesser_culpability_change_the_statutory_example :
    (permission.qualifiedGround company).established = true ∧
    ({permission with reason := .wrongfulBreach incident .yes .grossNegligence}.qualifiedGround company).established = true ∧
    ({permission with reason := .wrongfulBreach incident .yes .lesser}.qualifiedGround company).established false = true ∧
    ({permission with reason := .wrongfulBreach {incident with duty.otherPartner := "Ada"} .yes .intentional}.qualifiedGround company).established false = true := by decide +kernel

theorem impossibility_of_the_actual_contract_duty_requires_no_finding_of_fault :
    ({permission with reason := .dutyImpossible incident .yes}.qualifiedGround company).established = true ∧
    ({permission with reason := .dutyImpossible incident .no}.qualifiedGround company).established false = true ∧
    ({permission with reason := .dutyImpossible {incident with duty.wasEssentialContractualDutyOfThisOtherPartner := .unknown} .yes}.qualifiedGround company).established false = false := by decide +kernel

theorem serious_statutory_example_preserves_the_proportionality_assessment :
    (permission.qualifiedGround company).established = true ∧
    ({permission with inAllTheCircumstancesContinuationOfTheCompanyIsUnreasonable := .no}.mayTerminate company).established false = true ∧
    ({permission with inAllTheCircumstancesContinuationOfTheCompanyIsUnreasonable := .unknown}.mayTerminate company).established false = false := by decide +kernel

theorem actual_dissolution_is_dated_at_verified_receipt_and_can_use_section_130 :
    (letter.ground company permission).time = some 225 ∧
    ({letter with access := .withinCheckedAbsence absence .yes}.ground company permission).time = some 225 ∧
    ({letter with access := .withinCheckedAbsence {absence with countermands := [⟨224,.yes⟩]} .yes}.ground company permission).time = none ∧
    ({letter with actuallyAimedToDissolveEntireCompany := .no}.dissolves company permission).established false = true := by decide +kernel

theorem later_access_keeps_its_own_legal_assessment_of_the_important_reason :
    (letter.accessed company).established = true ∧ (permission.mayTerminate company).established = true ∧
    ({letter with importantCauseAtReceivedDeclaration := .unknown}.dissolves company permission).established = false ∧
    ({letter with importantCauseAtReceivedDeclaration := .found (interimReview .no)}.dissolves company permission).established false = true ∧
    ({letter with importantCauseAtReceivedDeclaration := .found (interimReview .yes "Fremdes Empfangsereignis")}.dissolves company permission).established false = false ∧
    (letter.ground company permission).time = some 225 := by decide +kernel

theorem imperative_protection_covers_the_actual_clause_and_only_the_protected_right :
    (bar.invalid company).established = true ∧
    (mandatoryPeriod.invalid company).established = true ∧
    ({mandatoryPeriod with specificallyLimitsTheRightUnderSection731 := .no}.invalid company).established false = true ∧
    ({bar with kind := .furtherRestriction,violatesSection731InThisForm := .unknown}.invalid company).established false = false := by decide +kernel

def package : Package := ⟨"partnership-dissolution-notice","Auflösungskündigung aus wichtigem Grund",[
  review "vorstaetzliche-vertragsverletzung" "Eine wesentliche Pflicht des anderen Mitglieds wurde vorsätzlich verletzt, die Fortsetzung ist unzumutbar, und die Kündigung geht der Gesellschaft wirksam zu.",
  review "grob-fahrlaessige-vertragsverletzung" "Die wesentliche Pflicht wurde grob fahrlässig verletzt und die weiteren Voraussetzungen sind festgestellt." letter
    {permission with reason := .wrongfulBreach incident .yes .grossNegligence},
  review "leichte-fahrlaessigkeit" "Die festgestellte leichte Fahrlässigkeit erfüllt das konkret geprüfte gesetzliche Beispiel nicht." letter
    {permission with reason := .wrongfulBreach incident .yes .lesser},
  review "eigene-pflicht" "Die vorgelegte Pflichtakte bezeichnet den Kündigenden selbst als Verpflichteten, obwohl das konkret geprüfte Beispiel einen anderen Gesellschafter voraussetzt." letter
    {permission with reason := .wrongfulBreach {incident with duty.otherPartner := "Ada"} .yes .intentional},
  review "erfuellung-unmoeglich" "Die Erfüllung der wesentlichen konkret zugeordneten Pflicht ist unmöglich geworden." letter
    {permission with reason := .dutyImpossible incident .yes},
  review "erfuellung-weiter-moeglich" "Die konkrete Pflicht ist vorübergehend beeinträchtigt. Unmöglichkeit ist ausdrücklich widerlegt." letter
    {permission with reason := .dutyImpossible incident .no},
  review "milderes-mittel-reicht-aus" "Die wesentliche Pflichtverletzung steht fest. Nach dokumentierter Prüfung reicht ein milderes Mittel aus und die Fortsetzung der Gesellschaft bleibt zumutbar." letter
    {permission with inAllTheCircumstancesContinuationOfTheCompanyIsUnreasonable := .no},
  review "abwaegung-offen" "Die konkrete schwere Pflichtverletzung liegt vor. Ob gerade die Fortsetzung der Gesellschaft unzumutbar ist, bleibt offen." letter
    {permission with inAllTheCircumstancesContinuationOfTheCompanyIsUnreasonable := .unknown},
  review "rechtlicher-zugang-nach-130" "Die Auflösungserklärung ist beim bezeichneten, zum Empfang berechtigten Vertreter nach dem geprüften Zugangsweg wirksam eingegangen."
    {letter with access := .withinCheckedAbsence absence .yes},
  review "widerruf-erreicht-rechtzeitig" "Die Empfangsakte enthält einen vorherigen rechtlich hinreichenden Widerruf dieser Erklärung."
    {letter with access := .withinCheckedAbsence {absence with countermands := [⟨224,.yes⟩]} .yes},
  review "wichtiger-grund-beim-zugang-weggefallen" "Bei der Abgabe trug der wichtige Grund die sofortige Kündigung. Zur späteren wirksamen Zustellung hat er nach geklärtem Rechtsbefund seine Bedeutung für diese konkrete Kündigung verloren." {letter with importantCauseAtReceivedDeclaration := .found (interimReview .no)},
  review "wichtiger-grund-beim-zugang-offen" "Rechtlicher Zugang und ursprünglicher Kündigungsgrund stehen fest. Die rechtlichen Auswirkungen zwischenzeitlicher Änderungen sind beim Zugang noch offen." {letter with importantCauseAtReceivedDeclaration := .unknown},
  review "nur-mitgliedschaft" "Die vorliegende Erklärung ist bei demselben Hintergrund nur auf die eigene Mitgliedschaft gerichtet." {letter with actuallyAimedToDissolveEntireCompany := .no},
  review "vertragliche-zwangswartezeit" "Die Vertragsklausel würde für genau dieses zwingende Recht eine zusätzliche Wartezeit vorschreiben." letter permission mandatoryPeriod,
  review "frist-anderer-anwendungsbereich" "Die geprüfte Klausel gilt nur für eine andere Kündigungsart. Die Unwirksamkeitsfolge des § 731 Abs. 2 wird für sie nicht gestützt." letter permission
    {mandatoryPeriod with specificallyLimitsTheRightUnderSection731 := .no}
]⟩

end GermanLegalLean.BGB.PartnershipDissolutionNoticeCases
