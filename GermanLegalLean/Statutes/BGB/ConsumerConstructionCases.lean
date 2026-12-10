import GermanLegalLean.Statutes.BGB.ConsumerBuildingDescription

namespace GermanLegalLean.BGB.ConsumerConstructionCases

open Std.Time
open ConsumerConstructionContracts (FormFile scopeSource formSource chapterSource)
open ConsumerBuildingDescription

private abbrev BuildContext := ConsumerConstructionContracts.Context

def day (onDay : Day.Ordinal) : AvoidanceGrounds.Moment := WorkContracts.Examples.day 2035 4 onDay
def tick (onDay : Day.Ordinal) : Tick := (day onDay).tick?.getD 0

def project : BuildContext :=
  ⟨⟨"Bauvertrag RH7","Nora Hahn","Bauatelier Wilder",tick 9,.yes,.yes,.given .yes,.given .yes,.yes⟩,
    tick 21,⟨"Haus RH7",.main .buildingOrStructure,.yes⟩,"Errichtung des Wohnhauses RH7",
    .newBuilding .yes,.yes,.workOnly⟩

private def development : BuildContext := {project with landComponent := .ownershipTransfer .yes}

private def shellOnly : BuildContext :=
  {project with
    committedWork := "Ein einzelnes Gewerk am Neubau"
    workKind := .newBuilding .no
    project := ⟨"Dach RH7",.part project.project.id .buildingOrStructure .yes,.yes⟩}

private def majorConversion : BuildContext :=
  {project with committedWork := "Umfassender Umbau des vorhandenen Hauses RH7",workKind := .conversion .yes}

def inText : Form.DeclarationFacts := {
  readable := .yes, declarantNamed := .yes, declarationOnMedium := .yes,
  personallyAddressed := .yes, sufficientlyAccessibleRetention := .yes, unchangedReproduction := .yes }

private def form : FormFile :=
  ⟨project.contract.id,project.contract.business,project.contract.customer,project.asOf,inText,inText,.yes⟩

def access (id who : String) (onDay : Day.Ordinal) : LeaseNoticeEvidence.Access :=
  .assessed ⟨id,who,⟨tick onDay,tick onDay,.yes,.yes⟩,.yes⟩

private def deliveryId := "Beschreibung RH7-P3"
private def entries : List Entry :=
  (Item.mandatory.map (⟨·,.yes,.yes⟩)) ++
  (Item.conditional.map (fun item =>
    if item == .energy then ⟨item,.yes,.yes⟩ else ⟨item,.no,.unknown⟩))

private def description : Description :=
  ⟨project.contract.id,deliveryId,project.contract.business,project.contract.customer,
    some (access deliveryId project.contract.customer 3),inText,.yes,entries,
    .bindingCompletion (day 28).day .yes,.yes⟩

def consumerDeclaration : ConsumerDeclaration :=
  ⟨project.contract.id,project.contract.customer,⟨"Angebot RH7-E8",tick 8,.yes⟩,.yes⟩

private def startsUnfixed : Description :=
  {description with constructionStartFixed := .no,schedule := .duration (.weeks 20) .yes}

private def wrongPeriod : Description :=
  {description with constructionStartFixed := .no}

private def updatedEnergy (scope sufficient : Evidence) : Description :=
  {description with content := (entries.filter (·.item != .energy)) ++ [⟨.energy,scope,sufficient⟩]}

private def lateDescription : Description :=
  {description with access := some (access deliveryId project.contract.customer 9)}

private def incorrectRecipient : Description :=
  {description with access := some (access deliveryId "Nicht beteiligte Person" 3)}

private def term : WorkTerm :=
  ⟨project.contract.id,description.docId,"Ausführung Fußboden RH7-F1",.yes,.yes,.no⟩

private def interpretation : InterpretationReview :=
  ⟨project.contract.id,description.docId,term.id,.precontractual,.no,.yes,.yes,.yes,.yes⟩

private def contractSchedule : ContractSchedule := ⟨project.contract.id,.noneAfterReview,.yes⟩

private def ordinaryPlanning : EssentialPlanning := .notByConsumerSide project.contract.id

private def openIssue (finding : Guard) : Bool := !(finding.established || finding.established false)

set_option maxRecDepth 8192
set_option maxHeartbeats 18000000

theorem only_consumer_construction_requires_this_bilateral_text_form :
    project.qualifies.established ∧ project.chapterApplies.established ∧
    majorConversion.qualifies.established ∧ shellOnly.qualifies.established false ∧
    ({project with contract.customerStatus := .given .no}.chapterApplies).established false ∧
    openIssue ({project with workKind := .conversion .unknown}.qualifies) ∧
    (form.textFormMet project).established ∧
    ({form with madeByConsumer.declarantNamed := .no}.textFormMet project).established false ∧
    ({form with madeByConsumer.declarantNamed := .no}.needsConsequenceCheck project).established :=
  by decide

theorem scope_of_planning_exception_and_predeclaration_delivery :
    (mustDisclose {project with contract.concluded := .unknown} ordinaryPlanning).established ∧
    (mustDisclose project (.byConsumer project.contract.id project.contract.customer .yes)).established false ∧
    (mustDisclose project (.byAgent project.contract.id "Planerin Mohn" project.contract.customer .yes .yes)).established false ∧
    openIssue (mustDisclose project (.byAgent project.contract.id "Planerin Mohn" project.contract.customer .unknown .yes)) ∧
    openIssue (mustDisclose project (.byConsumer "Anderer Bauvertrag" project.contract.customer .yes)) ∧
    (description.disclosedOnTime consumerDeclaration project ordinaryPlanning .yes).established ∧
    (lateDescription.disclosedOnTime consumerDeclaration project ordinaryPlanning .yes).established false ∧
    openIssue (description.disclosedOnTime {consumerDeclaration with made.atTime := tick 10} project ordinaryPlanning .yes) ∧
    openIssue (description.disclosedOnTime {consumerDeclaration with made.name := description.docId} project ordinaryPlanning .yes) ∧
    openIssue (incorrectRecipient.disclosedOnTime consumerDeclaration project ordinaryPlanning .yes) :=
  by decide

theorem description_content_and_schedule_are_checked_separately :
    description.complete.established ∧ startsUnfixed.complete.established ∧ wrongPeriod.complete.established false ∧
    ((updatedEnergy .yes .no).complete).established false ∧
    ((updatedEnergy .no .no).complete).established ∧
    openIssue ((updatedEnergy .unknown .no).complete) ∧
    openIssue ({description with constructionStartFixed := .unknown}.complete) ∧
    ({description with
      constructionStartFixed := .unknown
      schedule := .both (day 28).day .yes (.weeks 20) .yes}.complete).established :=
  by decide

theorem incorporation_and_interpretation_depend_on_the_matched_description :
    (term.incorporated description project).established ∧
    ({term with expressOtherAgreement := .yes}.incorporated description project).established false ∧
    ({term with expressOtherAgreement := .yes}.expressDeparture description project).established ∧
    openIssue ({term with expressOtherAgreement := .unknown}.incorporated description project) ∧
    openIssue (term.incorporated lateDescription project) ∧
    (term.incorporated description development).established false ∧
    (term.incorporated description {project with contract.otherwiseEffective := .no}).established false ∧
    openIssue (term.incorporated description {project with landComponent := .unknown}) ∧
    (interpretation.doubtAgainstContractor description project).established ∧
    (interpretation.doubtAgainstContractor description development).established ∧
    ({interpretation with basis := .contractual .yes}.doubtAgainstContractor lateDescription project).established ∧
    openIssue ({interpretation with allAccompanyingCircumstancesConsidered := .unknown}.doubtAgainstContractor description project) ∧
    ({interpretation with doubtAboutContractorsPerformanceRemains := .no}.doubtAgainstContractor description project).established false :=
  by decide

theorem binding_completion_duration_and_precontractual_fallback_are_distinct :
    (contractSchedule.requiresDate project).established ∧
    (contractSchedule.fulfilled project).established false ∧
    (contractSchedule.fromDescription project description).established ∧
    contractSchedule.incorporatedTimes project description = [.completion (day 28).day] ∧
    contractSchedule.incorporatedTimes {project with contract.otherwiseEffective := .no} description = [] ∧
    ({contractSchedule with declared := .bindingCompletion (day 30).day .yes}.fromDescription project description).established false ∧
    ({contractSchedule with declared := .bindingCompletion (day 30).day .no}.fromDescription project description).established ∧
    ({contractSchedule with completionDateCouldBeSpecifiedAtConclusion := .no}.requiresDuration project).established ∧
    ({contractSchedule with
      completionDateCouldBeSpecifiedAtConclusion := .no
      declared := .duration (.weeks 20) .yes}.fulfilled project).established ∧
    openIssue ({contractSchedule with
      completionDateCouldBeSpecifiedAtConclusion := .unknown
      declared := .duration (.weeks 20) .yes}.fulfilled project) :=
  by decide

private def casePrefix := "consumer-construction-"

private def action (id source question : String) (supported : Guard) (time : Option Tick := none) : Branch String :=
  ⟨casePrefix ++ id,[source],project.contract.id,question,supported,time⟩

private def demo (id description : String) (branches : List (Branch String)) : PackageCase :=
  ⟨casePrefix ++ id,description,branches,some project.asOf,[],[]⟩

private def scopeCase (id description : String) (c : BuildContext) (f : FormFile) : PackageCase :=
  demo id description [
    action "scope" scopeSource "Der bezeichnete Vertrag ist ein Verbraucherbauvertrag." c.qualifies (some c.contract.atTime),
    action "text-required" formSource "Der bezeichnete Verbraucherbauvertrag bedarf der Textform." c.textFormRequired,
    action "text-met" formSource "Die zugeordneten Vertragserklärungen beider Beteiligten erfüllen die Textform." (f.textFormMet c),
    action "chapter" chapterSource "Die folgenden Vorschriften des Verbraucherbauvertragskapitels gelten ergänzend." c.chapterApplies]

private def disclosureCase (id descriptionText : String) (c : BuildContext) (d : Description)
    (p : EssentialPlanning) (e : ConsumerDeclaration := consumerDeclaration) : PackageCase :=
  demo id descriptionText [
    action "exempt-planning" planningExceptionSource "Die Baufirma ist wegen zugeordneter wesentlicher Planungsvorgaben des Verbrauchers oder seines Beauftragten von dieser Informationspflicht befreit."
      (.all [c.proposalForBuilding,p.qualified c]),
    action "disclosure-duty" disclosureSource "Die Baufirma schuldet die Baubeschreibung nach Art. 249 EGBGB." (mustDisclose c p),
    action "disclosure-done" disclosureSource "Die Baufirma hat die vollständige Baubeschreibung rechtzeitig vor der Verbrauchererklärung in Textform bereitgestellt."
      (d.disclosedOnTime e c p .yes) (d.accessed c disclosureSource).2]

private def termsCase (id descriptionText : String) (d : Description) (w : WorkTerm)
    (r : InterpretationReview) (c : BuildContext := project) : PackageCase :=
  demo id descriptionText [
    action "incorporated" incorporationSource s!"Die vorvertraglich beschriebene Ausführungsangabe {w.id} ist Vertragsinhalt."
      (w.incorporated d c) (some c.contract.atTime),
    action "contrary-term" expressDepartureSource "Eine ausdrückliche anderslautende Vereinbarung betrifft genau diese Ausführungsangabe."
      (w.expressDeparture d c),
    action "construe" interpretSource "Der Vertrag ist für diesen Teil unter Berücksichtigung der vertragsbegleitenden Umstände auszulegen."
      (r.required d c),
    action "doubt" doubtSource "Ein verbleibender Zweifel an der geschuldeten Leistung geht zu Lasten der Baufirma."
      (r.doubtAgainstContractor d c)]

private def scheduleText : TimeTerm → String
  | .completion day => s!"Fertigstellung am {Deadlines.dateText day}"
  | .execution (.days n) => s!"Ausführungsdauer von {n} Tagen"
  | .execution (.weeks n) => s!"Ausführungsdauer von {n} Wochen"
  | .execution (.months n) => s!"Ausführungsdauer von {n} Monaten"
  | .execution (.years n) => s!"Ausführungsdauer von {n} Jahren"
  | .execution .halfYear => "Ausführungsdauer von einem halben Jahr"
  | .execution .quarterYear => "Ausführungsdauer von einem Vierteljahr"
  | .execution .halfMonth => "Ausführungsdauer von einem halben Monat"
  | .execution (.monthsAndHalf n) => s!"Ausführungsdauer von {n} Monaten und einem halben Monat"

private def scheduleCase (id descriptionText : String) (d : Description) (s : ContractSchedule)
    (c : BuildContext := project) : PackageCase :=
  let clauses := s.incorporatedTimes c d
  let adoption := if clauses.isEmpty then "Die Baubeschreibung ersetzt die im Vertrag fehlende Zeitangabe."
    else "Die Baubeschreibung ergänzt als Vertragsinhalt " ++ String.intercalate " und " (clauses.map scheduleText) ++ "."
  demo id descriptionText [
    action "binding-date" completionSource "Für das bezeichnete Werk ist ein verbindlicher Fertigstellungstermin im Vertrag erforderlich."
      (s.requiresDate c),
    action "binding-duration" durationSource "Der Vertrag muss eine verbindliche Ausführungsdauer angeben."
      (s.requiresDuration c),
    action "time-met" completionSource "Die maßgebliche verbindliche Zeitangabe steht im Vertrag."
      (s.fulfilled c),
    action "time-from-description" defaultSource adoption
      (s.fromDescription c d) (some c.contract.atTime)]

def package : Package := ⟨"consumer-construction","Verbraucherbauvertrag, Baubeschreibung und Ausführung nach §§ 650i–650k BGB",[
  scopeCase "new-building" "Ein Verbraucher beauftragt die Baufirma mit der Errichtung des ganzen neuen Hauses. Beide Vertragserklärungen sind in zugeordneter Textform abgegeben." project form,
  scopeCase "single-trade" "Der Vertrag erfasst nachweislich allein das Dachgewerk eines deutlich bezeichneten Neubaus." shellOnly form,
  scopeCase "major-conversion" "Die Baufirma übernimmt gegenüber dem Verbraucher konkrete, als erheblich beurteilte Umbaumaßnahmen am bestehenden Haus." majorConversion form,
  scopeCase "work-extent-open" "Im Streit über den Umfang des Umbaus fehlt die Feststellung, ob die Maßnahmen erheblich sind."
    {project with workKind := .conversion .unknown} form,
  scopeCase "text-form-defect" "Am Verbraucherbauvertrag fehlt in der Erklärung des Verbrauchers nachweislich die Angabe der erklärenden Person." project
    {form with madeByConsumer.declarantNamed := .no},
  disclosureCase "precontract-duty" "Die Bauleistung wird angeboten. Der abschließende Vertrag steht bei der Prüfung der vorgelagerten Pflicht noch offen."
    {project with contract.concluded := .unknown} description ordinaryPlanning,
  disclosureCase "consumer-design" "Der Verbraucher gibt die dokumentierten wesentlichen Planungsdaten selbst vor." project description
    (.byConsumer project.contract.id project.contract.customer .yes),
  disclosureCase "agent-design" "Die dem Verbraucher zugeordnete beauftragte Planerin gibt die wesentlichen Planungsdaten vor." project description
    (.byAgent project.contract.id "Planerin Mohn" project.contract.customer .yes .yes),
  disclosureCase "agent-open" "Für die als wesentlich beurteilten Planungsvorgaben ist die Beauftragung der Planerin noch ungeklärt." project description
    (.byAgent project.contract.id "Planerin Mohn" project.contract.customer .unknown .yes),
  disclosureCase "other-contract-design" "Die einzigen belegten wesentlichen Planungsvorgaben der Verbraucherperson betreffen einen anderen Bauvertrag." project description
    (.byConsumer "Anderer Bauvertrag" project.contract.customer .yes),
  disclosureCase "disclosed" "Die Baubeschreibung liegt am 3. April in Textform vor. Am 8. April gibt der Verbraucher die zugeordnete Erklärung ab." project description ordinaryPlanning,
  disclosureCase "disclosed-late" "Die Baubeschreibung trifft am 9. April ein. Die Verbrauchererklärung wurde bereits am 8. April abgegeben." project lateDescription ordinaryPlanning,
  disclosureCase "consumer-event-after-conclusion" "Als für den Vertragsschluss am 9. April maßgebliche Erklärung ist allein ein erst am 10. April abgegebener Vorgang bezeichnet."
    project lateDescription ordinaryPlanning {consumerDeclaration with made.atTime := tick 10},
  disclosureCase "shared-event-id" "Die Verbraucherklärung am 8. April und die frühere Baubeschreibung vom 3. April tragen dieselbe Ereigniskennung."
    project description ordinaryPlanning {consumerDeclaration with made.name := description.docId},
  disclosureCase "wrong-addressee" "Der einzige beigefügte Beleg bestätigt die Bereitstellung an eine andere Person." project incorrectRecipient ordinaryPlanning,
  disclosureCase "conditional-item-required" "Die für dieses Vorhaben notwendigen Angaben zum Energiestandard fehlen ausdrücklich." project (updatedEnergy .yes .no) ordinaryPlanning,
  disclosureCase "conditional-item-open" "Der Text enthält keine Energieangaben. Ob das Vorhaben sie verlangt, bleibt offen." project (updatedEnergy .unknown .no) ordinaryPlanning,
  disclosureCase "start-unfixed-duration" "Der Beginn der Bauarbeiten steht noch nicht fest. Die Baubeschreibung gibt eine verbindliche Ausführungsdauer an." project startsUnfixed ordinaryPlanning,
  disclosureCase "start-unfixed-only-date" "Der Baubeginn ist noch nicht bestimmt. Die Baubeschreibung enthält einen verbindlichen Termin und ausdrücklich keine Ausführungsdauer." project wrongPeriod ordinaryPlanning,
  termsCase "incorporated" "Die Baufirma beschreibt die Ausführung des Fußbodens vor dem Vertragsschluss. Die Vertragsparteien haben keine ausdrückliche Abweichung vereinbart." description term interpretation,
  termsCase "express-departure" "Die Vertragsparteien vereinbaren für die vorab bezeichnete Ausführungsangabe ausdrücklich etwas anderes." description
    {term with expressOtherAgreement := .yes} interpretation,
  termsCase "property-developer-exclusion" "Der Vertrag umfasst die Bauleistung und die Grundstücksübertragung. Die vorab bereitgestellte Ausführungsbeschreibung bleibt für die Auslegung des Vertrags bedeutsam."
    description term interpretation development,
  termsCase "other-validity-defect" "Die Ausführungsangabe ist vorab mitgeteilt. Die sonstige Wirksamkeit dieses Vertrags ist nachweislich ausgeschlossen."
    description term interpretation {project with contract.otherwiseEffective := .no},
  termsCase "same-mark" "Bereitstellung der Baubeschreibung und Vertragsschluss tragen dieselbe Zeitmarke. Eine Reihenfolge ist offen." lateDescription term interpretation,
  termsCase "contractual-description" "Die unklare Beschreibung des Fußbodens ist als Vertragsanlage zugeordnet. Die Feststellung zur früheren Bereitstellung fehlt."
    {description with access := none} term {interpretation with basis := .contractual .yes},
  termsCase "interpretation-open" "Bei der unklaren Ausführungsangabe sind die vertragsbegleitenden Umstände noch nicht vollständig gewürdigt." description term
    {interpretation with allAccompanyingCircumstancesConsidered := .unknown},
  termsCase "no-residual-doubt" "Die berücksichtigte übrige Leistungsbeschreibung klärt den anfangs unklaren geschuldeten Standard." description term
    {interpretation with doubtAboutContractorsPerformanceRemains := .no},
  scheduleCase "missing-date" "Ein Fertigstellungstermin ist bestimmbar. Im Vertrag fehlt eine verbindliche Zeitangabe. Die vorvertragliche Baubeschreibung enthält den Termin." description contractSchedule,
  scheduleCase "date-in-contract" "Die vorvertragliche Beschreibung nennt den 28. April. Der Vertrag selbst legt den 30. April verbindlich fest." description
    {contractSchedule with declared := .bindingCompletion (day 30).day .yes},
  scheduleCase "nonbinding-contract-date" "Der 30. April steht lediglich unverbindlich im Vertrag. Die vorvertragliche Beschreibung enthält eine verbindliche Zeitangabe." description
    {contractSchedule with declared := .bindingCompletion (day 30).day .no},
  scheduleCase "other-validity-defect-date" "Die vorvertragliche Beschreibung enthält einen Termin. Die sonstige Wirksamkeit des Vertrags ist nachweislich ausgeschlossen."
    description contractSchedule {project with contract.otherwiseEffective := .no},
  scheduleCase "duration-in-contract" "Beim Vertragsschluss kann ein bestimmter Fertigstellungstermin noch nicht angegeben werden. Der Vertrag bestimmt verbindlich zwanzig Wochen Bauzeit." startsUnfixed
    {contractSchedule with declared := .duration (.weeks 20) .yes,completionDateCouldBeSpecifiedAtConclusion := .no},
  scheduleCase "date-possibility-open" "Der Vertrag nennt zwanzig Wochen Bauzeit. Die Möglichkeit, beim Vertragsschluss einen Termin anzugeben, ist ungeklärt." startsUnfixed
    {contractSchedule with declared := .duration (.weeks 20) .yes,completionDateCouldBeSpecifiedAtConclusion := .unknown}
]⟩

end GermanLegalLean.BGB.ConsumerConstructionCases
