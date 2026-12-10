import GermanLegalLean.Statutes.BGB.TreatmentContracts
import GermanLegalLean.Statutes.BGB.Form

namespace GermanLegalLean.BGB.TreatmentInformation

open TreatmentContracts
open KinshipAndParentage (Event)

abbrev cooperationSource := "bgb.630c.1.1.cooperation-for-treatment"
abbrev therapySource := "bgb.630c.2.1.comprehensible-information-on-material-circumstances"
abbrev errorSource := "bgb.630c.2.2.recognizable-error-circumstances-on-inquiry-or-to-prevent-harm"
abbrev evidentiarySource := "bgb.630c.2.3.restricted-evidentiary-use"
abbrev costSource := "bgb.630c.3.1.estimated-costs-in-text-form-before-treatment"
abbrev stricterSource := "bgb.630c.3.2.other-form-requirements-preserved"
abbrev exceptionSource := "bgb.630c.4.1.exceptional-dispensation-of-information"

inductive Participant where
  | provider | patient
  deriving Repr

def cooperationExpected (c : TreatmentContract) (r : TreatmentRef) (who : Participant) : Guard := .all [
  c.inCase r cooperationSource,
  fact cooperationSource
    (match who with
     | .provider => "Behandelnder soll zur Durchführung der Behandlung mitwirken"
     | .patient => "Patient soll zur Durchführung der Behandlung mitwirken") .yes]

inductive InformationKind where
  | therapy | possibleError | costs
  deriving BEq, Repr

structure InformationKey where
  ref : TreatmentRef
  kind : InformationKind
  occasion : String
  dueAt : Tick
  deriving BEq, Repr

def InformationKey.reviewed (k : InformationKey) (c : TreatmentContract) (kind : InformationKind) (src : String) :
    Guard := .all [
  c.inCase k.ref src,
  .check "Gegenstand und Anlass der konkreten Informationsfrage sind bezeichnet"
    (k.kind == kind && !k.occasion.isEmpty),
  .check "Geprüfter Informationszeitpunkt liegt bis zum Bewertungszeitpunkt vor" (k.dueAt ≤ c.asOf)]

inductive InformationException where
  | noneAfterReview (absenceEstablished : Evidence)
  | urgency (unpostponable : Evidence) (makesThisInformationDispensable : Evidence)
  | expressWaiver (statement : TreatmentEvent) (expresslyCoversThisInformation : Evidence)
      (legallyEffective : Evidence)
  | other (circumstance : String) (dispensesWithThisInformation : Evidence)
  | unknown | disputed
  deriving Repr

structure ExceptionReview where
  key : InformationKey
  exception : InformationException := .unknown
  otherExceptionsExamined : Evidence := .unknown
  deriving Repr

def ExceptionReview.candidate (e : ExceptionReview) (key : InformationKey) (c : TreatmentContract) : Guard :=
    match e.exception with
    | .noneAfterReview established =>
      match established with
      | .yes => fact exceptionSource "Kein Ausnahmegrund trägt den Wegfall dieser Information" .no
      | .disputed => fact exceptionSource "Ausnahmegrund für diese Information ist streitig" .disputed
      | _ => gap exceptionSource "Fehlen eines Ausnahmegrunds für diese Information ist festgestellt"
    | .urgency urgent dispenses => .all [
      fact exceptionSource "Die Behandlung ist unaufschiebbar" urgent,
      fact exceptionSource "Im konkreten Umfang macht die Dringlichkeit diese Information ausnahmsweise entbehrlich" dispenses]
    | .expressWaiver act covers effective => .all [
      act.by c.ref exceptionSource "Ausdrücklicher Patientenverzicht liegt zum Informationszeitpunkt vor"
        key.occasion c.ref.patient c.ref.provider key.dueAt,
      fact exceptionSource "Der Verzicht erfasst ausdrücklich genau diese Information" covers,
      fact exceptionSource "Der Verzicht des Patienten ist für diese Information rechtlich wirksam" effective]
    | .other name dispenses => .all [
      .check "Der besondere Ausnahmegrund ist bezeichnet" !name.isEmpty,
      fact exceptionSource "Die bezeichneten besonderen Umstände machen diese Information ausnahmsweise entbehrlich" dispenses]
    | .unknown => gap exceptionSource "Besondere Umstände für den Wegfall dieser Information sind geprüft"
    | .disputed => fact exceptionSource "Entbehrlichkeit der konkreten Information ist streitig" .disputed

def ExceptionReview.dispensed (e : ExceptionReview) (key : InformationKey) (c : TreatmentContract) : Guard :=
  if e.key != key then gap exceptionSource "Ausnahme ist für genau diese Information und zu diesem Zeitpunkt geprüft"
  else
    let candidate := e.candidate key c
    .all [key.reviewed c key.kind exceptionSource,
      if candidate.established || e.otherExceptionsExamined == .yes then candidate
      else match e.exception with
        | .noneAfterReview _ => candidate
        | _ => .any [candidate, gap exceptionSource "Weitere Ausnahmegründe für diese Information sind geprüft"]]

structure CourseStart where
  ref : TreatmentRef
  event : Event
  deriving Repr

def CourseStart.confirmed (s : CourseStart) (c : TreatmentContract) (source : String) : Guard := .all [
  c.inCase s.ref source,
  s.event.byCutoff source "Beginn dieser Behandlung ist belegt" c.asOf]

inductive TherapyStage where
  | beginning
  | during (inThisCourseAtThatTime : Evidence) (furtherInformationRequired : Evidence)
  deriving Repr

inductive TherapyTopic where
  | diagnosis | expectedDevelopment | therapy | duringTherapy | afterTherapy
  deriving BEq, Repr

def TherapyTopic.description : TherapyTopic → String
  | .diagnosis => "Diagnose"
  | .expectedDevelopment => "voraussichtliche gesundheitliche Entwicklung"
  | .therapy => "Therapie"
  | .duringTherapy => "zu der Therapie zu ergreifende Maßnahmen"
  | .afterTherapy => "nach der Therapie zu ergreifende Maßnahmen"

structure TopicReview where
  topic : TherapyTopic
  material : Evidence := .unknown
  explained : Evidence := .unknown
  deriving Repr

structure TherapyInformation where
  key : InformationKey
  start : CourseStart
  stage : TherapyStage
  exceptions : ExceptionReview
  communication : TreatmentEvent
  attributableToProvider : Evidence := .unknown
  understandableForPatient : Evidence := .unknown
  topics : List TopicReview := []
  remainingMaterialCircumstancesExplained : Evidence := .unknown
  deriving Repr

def TherapyInformation.designatedStage (i : TherapyInformation) (c : TreatmentContract) : Guard := .all [
  i.key.reviewed c .therapy therapySource, i.start.confirmed c therapySource,
  match i.stage with
  | .beginning =>
    match i.start.event.time with
    | some t => .check "Beginnpflicht ist am belegten Beginn derselben Behandlung geprüft" (t == i.key.dueAt)
    | none => gap therapySource "Genauer Beginn für die anfängliche Information ist belegt"
  | .during inCourse _ => .all [
    before therapySource "Der Anlass weiterer Information liegt nach dem Behandlungsbeginn"
      i.start.event.time (some i.key.dueAt),
    fact therapySource "Der Anlass liegt im Verlauf genau dieser Behandlung" inCourse]]

def TherapyInformation.owed (i : TherapyInformation) (c : TreatmentContract) : Guard := .all [
  i.designatedStage c,
  (match i.stage with
   | .beginning => .top
   | .during _ necessary => fact therapySource "Für den Anlass ist eine weitere Erläuterung erforderlich" necessary),
  .deny (i.exceptions.dispensed i.key c)]

def TherapyInformation.covers (i : TherapyInformation) (topic : TherapyTopic) : Guard :=
  match i.topics.filter (·.topic == topic) with
  | [check] =>
    .any [.deny (fact therapySource s!"Dieser Aspekt ist für die Behandlung wesentlich: {topic.description}" check.material),
      fact therapySource s!"Dieser Aspekt wurde erläutert: {topic.description}" check.explained]
  | [] => gap therapySource s!"Behandlungsrelevanz und Erläuterung sind geprüft: {topic.description}"
  | _ => fact therapySource s!"Der Aspekt hat mehrere Einträge im selben Befund: {topic.description}" .disputed

def TherapyInformation.provided (i : TherapyInformation) (c : TreatmentContract) : Guard := .all [
  i.designatedStage c,
  i.communication.by c.ref therapySource "Erläuterung an den Patienten zum Informationsanlass"
    i.key.occasion i.communication.actor c.ref.patient i.key.dueAt,
  fact therapySource "Die Erläuterung durch die bezeichnete Person ist dem Behandelnden zuzurechnen"
    i.attributableToProvider,
  fact therapySource "Erläuterung war für den Patienten verständlich" i.understandableForPatient,
  .all ([.diagnosis,.expectedDevelopment,.therapy,.duringTherapy,.afterTherapy].map i.covers),
  fact therapySource "Alle weiteren für diese Behandlung wesentlichen Umstände wurden erläutert"
    i.remainingMaterialCircumstancesExplained]

structure ErrorInformation where
  key : InformationKey
  recognizableCircumstancesSuggestError : Evidence := .unknown
  patientAskedAboutTheseCircumstances : Evidence := .unknown
  neededToAvertRiskToPatientsHealth : Evidence := .unknown
  exceptions : ExceptionReview
  disclosure : TreatmentEvent
  attributionToProvider : Evidence := .unknown
  disclosedUnderSentenceTwo : Evidence := .unknown
  deriving Repr

def ErrorInformation.owed (e : ErrorInformation) (c : TreatmentContract) : Guard := .all [
  e.key.reviewed c .possibleError errorSource,
  fact errorSource "Für den Behandelnden sind Umstände erkennbar, die die Annahme eines Behandlungsfehlers begründen"
    e.recognizableCircumstancesSuggestError,
  .any [fact errorSource "Der Patient hat nach diesem möglichen Behandlungsfehler gefragt" e.patientAskedAboutTheseCircumstances,
    fact errorSource "Die Information ist zur Abwendung gesundheitlicher Gefahren für den Patienten erforderlich"
      e.neededToAvertRiskToPatientsHealth],
  .deny (e.exceptions.dispensed e.key c)]

def ErrorInformation.actualDisclosure (e : ErrorInformation) (c : TreatmentContract) (cutoff : Tick) : Guard := .all [
  e.key.reviewed c .possibleError errorSource,
  e.disclosure.by c.ref evidentiarySource "Konkrete Information über die Fehlerumstände wurde dem Patienten erteilt"
    e.key.occasion e.disclosure.actor c.ref.patient cutoff,
  fact evidentiarySource "Die Information durch die bezeichnete Person ist dem Behandelnden zuzurechnen"
    e.attributionToProvider,
  fact evidentiarySource "Die bezeichnete Information ist als Information nach Absatz 2 Satz 2 eingeordnet"
    e.disclosedUnderSentenceTwo]

inductive Relation where
  | currentFiance | formerFiance | spouseOrFormerSpouse | civilPartnerOrFormerCivilPartner
  | straightKin | straightAffinity | collateralKin (degree : Nat) | collateralAffinity (degree : Nat)
  | other | unknown | disputed
  deriving Repr

def Relation.covered (r : Relation) : Guard :=
  fact evidentiarySource "Bezeichnete Beziehung fällt unter § 52 Absatz 1 StPO"
    (match r with
     | .currentFiance | .spouseOrFormerSpouse | .civilPartnerOrFormerCivilPartner | .straightKin | .straightAffinity => .yes
     | .collateralKin degree => if 2 ≤ degree && degree ≤ 3 then .yes else .no
     | .collateralAffinity degree => if degree == 2 then .yes else .no
     | .formerFiance | .other => .no
     | .unknown => .unknown
     | .disputed => .disputed)

inductive PersonRole where
  | provider (person : String)
  | relative (person : String) (relationToProvider : Relation) (relationshipEstablished : Evidence)
  | other (person : String)
  | unknown | disputed
  deriving Repr

def PersonRole.protected (p : PersonRole) (c : TreatmentContract) : Guard :=
  match p with
  | .provider name => .check "Bezeichnete Person ist der Behandelnde" (name == c.ref.provider)
  | .relative name relation established => .all [
    .check "Angehöriger ist vom Behandelnden verschieden und bezeichnet" (!name.isEmpty && name != c.ref.provider),
    fact evidentiarySource "Die bezeichnete Beziehung zum Behandelnden ist nach § 52 Absatz 1 StPO eingeordnet" established,
    relation.covered]
  | .other name =>
    if name.isEmpty then gap evidentiarySource "Die als ungeschützt eingeordnete Person ist bezeichnet"
    else if name == c.ref.provider then
      fact evidentiarySource "Die als ungeschützt eingeordnete Person ist der Behandelnde" .disputed
    else fact evidentiarySource "Diese ausdrücklich eingeordnete Person gehört nicht zum geschützten Personenkreis" .no
  | .unknown => gap evidentiarySource "Rolle der Person im Verhältnis zum Behandelnden ist bekannt"
  | .disputed => fact evidentiarySource "Rolle der Person im Verhältnis zum Behandelnden ist streitig" .disputed

inductive ProceedingKind where
  | criminal | administrativeFine | civil | other | unknown | disputed
  deriving Repr

structure EvidentiaryUse where
  ref : TreatmentRef
  proceeding : String
  informationId : String
  atTime : Tick
  kind : ProceedingKind
  forProvingInProceeding : Evidence := .unknown
  defendant : PersonRole
  errorCommittedBy : PersonRole
  actualErrorEstablished : Evidence := .unknown
  providerAgreed : Evidence := .unknown
  consent : Option TreatmentEvent := none
  deriving Repr

def EvidentiaryUse.restricted (u : EvidentiaryUse) (e : ErrorInformation) (c : TreatmentContract) : Guard := .all [
  c.inCase u.ref evidentiarySource,
  .check "Verfahren und dort zu verwendende konkrete Information sind bezeichnet"
    (!u.proceeding.isEmpty && !u.informationId.isEmpty && u.informationId == e.disclosure.id),
  .check "Beurteilte Verwendung liegt bis zum Bewertungszeitpunkt" (u.atTime ≤ c.asOf),
  e.actualDisclosure c u.atTime,
  fact evidentiarySource "Verwendung dient als Beweis im bezeichneten Verfahren" u.forProvingInProceeding,
  fact evidentiarySource "Es handelt sich um ein Straf- oder Bußgeldverfahren"
    (match u.kind with
     | .criminal | .administrativeFine => .yes
     | .civil | .other => .no | .unknown => .unknown | .disputed => .disputed),
  u.defendant.protected c, u.errorCommittedBy.protected c,
  fact evidentiarySource "Der Behandelnde oder ein erfasster Angehöriger hat den Behandlungsfehler tatsächlich begangen"
    u.actualErrorEstablished]

def EvidentiaryUse.agreement (u : EvidentiaryUse) (c : TreatmentContract) : Guard :=
  let actReview := match u.consent with
    | some act => act.by c.ref evidentiarySource "Zustimmung des Behandelnden ist bis zur Verwendung belegt"
        (u.proceeding ++ " · " ++ u.informationId) c.ref.provider u.proceeding u.atTime
    | none => gap evidentiarySource "Zustimmungsvorgang des Behandelnden ist belegt"
  if (u.providerAgreed == .no && actReview.established) || (u.providerAgreed == .yes && actReview.established false) then
    fact evidentiarySource "Zustimmungsbefund widerspricht dem zugeordneten Vorgang" .disputed
  else .all [fact evidentiarySource "Der Behandelnde stimmt der Beweisverwendung genau dieser Information in diesem Verfahren zu"
    u.providerAgreed, actReview]

def EvidentiaryUse.allowedByConsent (u : EvidentiaryUse) (e : ErrorInformation) (c : TreatmentContract) : Guard :=
  .all [u.restricted e c, u.agreement c]

def EvidentiaryUse.barredWithoutConsent (u : EvidentiaryUse) (e : ErrorInformation) (c : TreatmentContract) : Guard :=
  .all [u.restricted e c, .deny (u.agreement c)]

inductive OtherForm where
  | required (provision : String) (applies : Evidence) (fulfilled : Evidence)
  | noneApplies (established : Evidence)
  | unknown | disputed
  deriving Repr

structure CostInformation where
  key : InformationKey
  start : CourseStart
  providerKnewCompleteThirdPartyCoverageUnsecured : Evidence := .unknown
  circumstancesSufficientlyIndicatedUnsecuredCompleteCoverage : Evidence := .unknown
  exceptions : ExceptionReview
  transmission : TreatmentEvent
  estimatedCents : Option Nat := none
  estimateExplainedForThisTreatment : Evidence := .unknown
  attributableToProvider : Evidence := .unknown
  textDeclaration : Option TextDocument := none
  otherForm : OtherForm := .unknown
  deriving Repr

def CostInformation.owed (i : CostInformation) (c : TreatmentContract) : Guard := .all [
  i.key.reviewed c .costs costSource,
  .check "Beginnbefund gehört zu genau dieser Behandlung" (i.start.ref == c.ref),
  (match i.start.event.occurred with
   | .yes => before costSource "Erkenntnisstand für die Vorabinformation liegt vor dem Behandlungsbeginn"
       (some i.key.dueAt) i.start.event.time
   | .no => .top
   | .disputed => fact costSource "Behandlungsbeginn ist streitig" .disputed
   | .unknown => gap costSource "Bei der Erkenntnisfeststellung hatte diese Behandlung noch nicht begonnen"),
  .any [fact costSource "Dem Behandelnden ist die Unsicherheit vollständiger Drittübernahme bekannt"
      i.providerKnewCompleteThirdPartyCoverageUnsecured,
    fact costSource "Die konkreten Umstände geben hinreichende Anhaltspunkte für unsichere vollständige Drittübernahme"
      i.circumstancesSufficientlyIndicatedUnsecuredCompleteCoverage],
  .deny (i.exceptions.dispensed i.key c)]

def CostInformation.provided (i : CostInformation) (c : TreatmentContract) : Guard := .all [
  i.key.reviewed c .costs costSource, i.start.confirmed c costSource,
  i.transmission.by c.ref costSource "Kosteninformation dieser Behandlung wurde dem Patienten erteilt"
    i.key.occasion i.transmission.actor c.ref.patient c.asOf,
  fact costSource "Die Mitteilung durch die bezeichnete Person ist dem Behandelnden zuzurechnen" i.attributableToProvider,
  before costSource "Kosteninformation wurde vor Beginn genau dieser Behandlung erteilt"
    i.transmission.event.time i.start.event.time,
  (match i.estimatedCents with
  | some cents => fact costSource s!"Die voraussichtlichen Kosten dieser Behandlung wurden mit {cents} Cent beziffert"
      i.estimateExplainedForThisTreatment
  | none => gap costSource "Voraussichtliche Behandlungskosten und ihre Bezifferung wurden festgestellt"),
  match i.textDeclaration with
  | some record => record.formOf i.transmission c costSource
  | none => gap costSource "Textformbefund zur tatsächlich übermittelten Kosteninformation ist belegt"]

def CostInformation.stricterFormApplies (i : CostInformation) (c : TreatmentContract) : Guard := .all [
  i.key.reviewed c .costs stricterSource,
  match i.otherForm with
  | .required provision applies _ => .all [
    .check "Die andere Vorschrift, welche die weitergehende Form regelt, ist bezeichnet" !provision.isEmpty,
    fact stricterSource "Diese weitergehende Formanforderung gilt für die konkrete Kosteninformation" applies]
  | .noneApplies .yes => fact stricterSource "Für diese Kosteninformation gilt eine weitergehende Formanforderung" .no
  | .disputed => fact stricterSource "Anwendbarkeit weitergehender Formanforderungen ist streitig" .disputed
  | _ => gap stricterSource "Weitergehende Formanforderungen anderer Vorschriften sind geprüft"]

def CostInformation.stricterFormFulfilled (i : CostInformation) (c : TreatmentContract) : Guard := .all [
  i.stricterFormApplies c,
  match i.otherForm with
  | .required _ _ fulfilled =>
    fact stricterSource "Die genau bezeichnete weitergehende Formanforderung ist eingehalten" fulfilled
  | _ => gap stricterSource "Einhaltung der einschlägigen weitergehenden Formanforderung ist geprüft"]

namespace Examples

open TreatmentContracts.Examples (ref contract)

def courseStart : CourseStart := ⟨ref,.known 12⟩

def therapyKey : InformationKey := ⟨ref,.therapy,"Beginn-Erläuterung",12⟩
def therapyTopics : List TopicReview :=
  [.diagnosis,.expectedDevelopment,.therapy,.duringTherapy,.afterTherapy].map (⟨·,.yes,.yes⟩)
def therapy : TherapyInformation :=
  ⟨therapyKey,courseStart,.beginning,⟨therapyKey,.noneAfterReview .yes,.yes⟩,
    ⟨ref,"E1",therapyKey.occasion,"Dr. Landa",ref.patient,.known 12⟩,.yes,.yes,therapyTopics,.yes⟩
def laterKey : InformationKey := ⟨ref,.therapy,"Nachfrage zur Verlaufstherapie",20⟩
def later : TherapyInformation := {therapy with
  key := laterKey, stage := .during .yes .no, exceptions := ⟨laterKey,.noneAfterReview .yes,.yes⟩
  communication := {therapy.communication with topic := laterKey.occasion, event := .known 20}}

def errorKey : InformationKey := ⟨ref,.possibleError,"Nachfrage zu Ereignis D-24",20⟩
def asked : ErrorInformation :=
  ⟨errorKey,.yes,.yes,.no,⟨errorKey,.noneAfterReview .yes,.yes⟩,
    ⟨ref,"E2",errorKey.occasion,ref.provider,ref.patient,.known 21⟩,.yes,.yes⟩
def useFile : EvidentiaryUse :=
  ⟨ref,"OWi-35",asked.disclosure.id,25,.administrativeFine,.yes,
    .relative "Nikan" (.collateralKin 3) .yes,.relative "Nikan" (.collateralKin 3) .yes,.yes,.no,none⟩
def approval : TreatmentEvent :=
  ⟨ref,"Z-10",useFile.proceeding ++ " · " ++ useFile.informationId,ref.provider,useFile.proceeding,.known 24⟩

def costsKey : InformationKey := ⟨ref,.costs,"geschätzte Kosten",11⟩
def costTransmission : TreatmentEvent := ⟨ref,"K-1",costsKey.occasion,ref.provider,ref.patient,.known 11⟩
def costText : TextDocument := ⟨costTransmission,
  {readable := .yes, declarantNamed := .yes, declarationOnMedium := .yes, personallyAddressed := .yes,
   sufficientlyAccessibleRetention := .yes, unchangedReproduction := .yes}⟩
def costs : CostInformation := ⟨costsKey,courseStart,.no,.yes,⟨costsKey,.noneAfterReview .yes,.yes⟩,
  costTransmission,some 14500,.yes,.yes,some costText,.required "besondere Formregel" .yes .no⟩
def waivedCosts : CostInformation := {costs with exceptions :=
  ⟨costsKey,.expressWaiver ⟨ref,"V-1",costsKey.occasion,ref.patient,ref.provider,.known 9⟩ .yes .yes,.yes⟩}
def lateTransmission : TreatmentEvent := {costTransmission with event := .known 13}
def lateCosts : CostInformation := {costs with
  transmission := lateTransmission
  textDeclaration := some {costText with transmission := lateTransmission}}
def danger : ErrorInformation := {asked with
  patientAskedAboutTheseCircumstances := .no
  neededToAvertRiskToPatientsHealth := .yes}

theorem both_participants_should_cooperate_in_the_concrete_treatment :
    (cooperationExpected contract ref .provider).established = true ∧
      (cooperationExpected contract ref .patient).established = true ∧
      (cooperationExpected contract {ref with patient := "Andere Person"} .patient).established false = true := by decide

theorem therapeutic_information_at_start_and_due_only_if_needed_during_treatment :
    (therapy.owed contract).established = true ∧ (therapy.provided contract).established = true ∧
      (later.owed contract).established false = true ∧
      (({therapy with understandableForPatient := .no}).provided contract).established false = true := by decide

theorem recognizable_facts_need_inquiry_or_danger_and_not_a_proven_error :
    (asked.owed contract).established = true ∧
      (({asked with patientAskedAboutTheseCircumstances := .no}).owed contract).established false = true ∧
      (danger.owed contract).established = true ∧
      (({useFile with actualErrorEstablished := .no}).restricted asked contract).established false = true := by decide

theorem evidence_use_protection_requires_the_right_people_proceeding_information_and_approval :
    (useFile.barredWithoutConsent asked contract).established = true ∧
      (({useFile with providerAgreed := .yes, consent := some approval}).allowedByConsent asked contract).established = true ∧
      (({useFile with kind := .civil}).restricted asked contract).established false = true ∧
      (({useFile with defendant := .relative "Nikan" (.collateralAffinity 3) .yes}).restricted asked contract).established false = true ∧
      (({useFile with informationId := "andere Information"}).restricted asked contract).established false = true := by decide

theorem sufficient_indicia_text_timeliness_stricter_form_and_specific_waiver :
    (costs.owed contract).established = true ∧ (costs.provided contract).established = true ∧
      (costs.stricterFormApplies contract).established = true ∧
      (costs.stricterFormFulfilled contract).established false = true ∧
      (waivedCosts.owed contract).established false = true ∧
      (lateCosts.provided contract).established false = true ∧
      (({therapy with exceptions := waivedCosts.exceptions}).owed contract).established = false := by decide

theorem the_medium_for_a_different_transmission_does_not_prove_text_form :
    let separate := {costs with textDeclaration := some {costText with transmission.id := "Andere Mitteilung"}}
    let inconsistent := {costs with textDeclaration := some {costText with transmission.event := .known 10}}
    (separate.provided contract).established = false ∧
      (separate.provided contract).established false = false ∧
      (inconsistent.provided contract).established = false ∧
      (inconsistent.provided contract).established false = false := by decide

private def therapyCase (id title : String) (i : TherapyInformation) : PackageCase := caseFor id title contract [
  finding ref "therapy-information-owed" [therapySource,exceptionSource] "Verständliche Behandlungsinformation geschuldet"
    (i.owed contract),
  finding ref "therapy-information-provided" [therapySource] "Alle wesentlichen Behandlungsumstände verständlich erläutert"
    (i.provided contract)]

private def errorCase (id title : String) (e : ErrorInformation) (u : EvidentiaryUse) : PackageCase := caseFor id title contract [
  finding ref "error-information-owed" [errorSource,exceptionSource] "Information über erkennbare Fehlerumstände geschuldet"
    (e.owed contract),
  finding ref "evidentiary-use-restricted" [evidentiarySource] "Beweisverwendung setzt Zustimmung des Behandelnden voraus"
    (u.restricted e contract),
  finding ref "evidentiary-use-approved" [evidentiarySource] "Zustimmung zur konkreten Beweisverwendung ist belegt"
    (u.allowedByConsent e contract),
  finding ref "evidentiary-use-barred" [evidentiarySource] "Konkrete Beweisverwendung ist wegen fehlender Zustimmung gesperrt"
    (u.barredWithoutConsent e contract)]

private def costCase (id title : String) (i : CostInformation) : PackageCase := caseFor id title contract [
  finding ref "estimated-costs-owed" [costSource,exceptionSource] "Behandlungsbezogene Kosteninformation geschuldet"
    (i.owed contract),
  finding ref "estimated-costs-text" [costSource] "Bezifferte Kosteninformation rechtzeitig in Textform erteilt"
    (i.provided contract),
  finding ref "cost-form-additional" [stricterSource] "Eine weitergehende Formanforderung bleibt anzuwenden"
    (i.stricterFormApplies contract),
  finding ref "cost-form-additional-fulfilled" [stricterSource] "Weitergehende Formanforderung eingehalten"
    (i.stricterFormFulfilled contract),
  finding ref "information-exception" [exceptionSource] "Die bezeichnete Information ist ausnahmsweise entbehrlich"
    (i.exceptions.dispensed i.key contract)]

def cases : List PackageCase := [
  caseFor "TI-MITWIRKUNG" "Beide Vertragsparteien sollen an der Durchführung mitwirken" contract [
    finding ref "provider-cooperation" [cooperationSource] "Mitwirkungsobliegenheit des Behandelnden"
      (cooperationExpected contract ref .provider),
    finding ref "patient-cooperation" [cooperationSource] "Mitwirkungsobliegenheit des Patienten"
      (cooperationExpected contract ref .patient)],
  therapyCase "TI-BEGINN" "Wesentliche Umstände werden zu Beginn verständlich erläutert" therapy,
  therapyCase "TI-VERLAUF" "Im Verlauf ist keine weitere Erläuterung erforderlich" later,
  therapyCase "TI-UNVERSTAENDLICH" "Eine erfolgte Erläuterung war für den Patienten unverständlich"
    {therapy with understandableForPatient := .no},
  errorCase "TI-FEHLER-NACHFRAGE" "Nachfrage und erkennbare Fehlerumstände, Bußgeldverfahren gegen geschützten Angehörigen"
    asked useFile,
  errorCase "TI-FEHLER-GEFAHR" "Gesundheitsgefahr macht Information auch ohne Nachfrage erforderlich"
    danger useFile,
  errorCase "TI-FEHLER-ZUSTIMMUNG" "Behandelnder stimmt der Verwendung im bezeichneten Verfahren zu"
    asked {useFile with providerAgreed := .yes, consent := some approval},
  errorCase "TI-FEHLER-ZIVIL" "Beweisverwendung in einem Zivilverfahren"
    asked {useFile with kind := .civil},
  errorCase "TI-FEHLER-VERWANDTSCHAFT" "Dritter Grad einer Schwägerschaft in Seitenlinie fällt aus dem Personenkreis"
    asked {useFile with defendant := .relative "Nikan" (.collateralAffinity 3) .yes},
  costCase "TI-KOSTEN-TEXTFORM" "Konkrete Anhaltspunkte, Textform vor Behandlung und gesonderte strengere Form" costs,
  costCase "TI-KOSTEN-VERZICHT" "Ausdrücklicher Verzicht auf die konkrete Kosteninformation" waivedCosts,
  costCase "TI-KOSTEN-ZU-SPAET" "Kostenbezifferung erst nach Behandlungsbeginn" lateCosts,
  costCase "TI-KOSTEN-DATENTRAEGER-FREMD" "Der Textformbefund gehört zu einer anderen Übermittlung"
    {costs with textDeclaration := some {costText with transmission.id := "Andere Mitteilung"}},
  costCase "TI-DRINGLICHKEIT" "Unaufschiebbarkeit macht genau diese Information entbehrlich"
    {costs with exceptions := ⟨costsKey,.urgency .yes .yes,.yes⟩}]

end Examples

def package : Package := ⟨"treatment-information",
  "Mitwirkung und Information im Behandlungsvertrag nach § 630c BGB", Examples.cases⟩

end GermanLegalLean.BGB.TreatmentInformation
