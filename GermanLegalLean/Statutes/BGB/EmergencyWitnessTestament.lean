import GermanLegalLean.Statutes.BGB.EmergencyMayoralTestament

namespace GermanLegalLean.BGB.EmergencyWitnessTestament

open InheritanceAcceptance (Observed)
open EmergencyMayoralTestament (MayoralAttempt Record WitnessGroup)
open TestamentaryCapacity (Assessment)
open TestamentaryDesignations (Will)
open TestamentaryDesignations.Execution (Facts)

abbrev isolationSource := "bgb.2250.1.1.isolation-allows-mayor-or-oral-declaration-before-three-witnesses"
abbrev dangerSource := "bgb.2250.2.1.imminent-death-before-mayoral-execution-allows-three-witnesses"
abbrev recordSource := "bgb.2250.3.1.oral-testament-before-three-witnesses-must-be-recorded"
abbrev referenceSource := "bgb.2250.3.2.corresponding-witness-and-minutes-rules"
abbrev foreignLanguageSource := "bgb.2250.3.3.record-may-use-a-language-other-than-german"
abbrev knowledgeSource := "bgb.2250.3.4.testator-and-witnesses-must-know-the-record-language"
abbrev notesSource := "bgb.2250.3.4.foreign-language-proficiency-should-be-recorded"
abbrev seaSource := "bgb.2251.1.maritime-emergency-testament-before-three-witnesses"

private def fact (source label : String) (e : Evidence) : Guard := .fact label e [source]
private def gap (source label : String) : Guard := fact source label .unknown
private def emit (id subject outcome : String) (refs : List String) (g : Guard) (t : Option Tick) : Branch String :=
  ⟨id,refs,subject,outcome,g,if g.established then t else none⟩

structure Isolation where
  testament : String
  person : String
  location : String
  municipality : String
  atHearing : Tick
  testatorLocatedThere : Evidence := .unknown
  extraordinaryCircumstancesCutOffLocation : Evidence := .unknown
  notaryInaccessible : Evidence := .unknown
  notarialExecutionConsiderablyHindered : Evidence := .unknown
  deriving Repr

def Isolation.applies (s : Isolation) (w : Will) : Guard := .all [w.guard [isolationSource],
  .check "Abgesperrter Ort und Aufenthalt sind genau der bezeichneten Errichtung zugeordnet"
    (s.testament == w.id && s.person == w.testator && !s.location.isEmpty && !s.municipality.isEmpty &&
      w.executed.time == some s.atHearing),
  fact isolationSource "Der Erblasser hält sich im maßgeblichen Zeitpunkt an diesem Ort auf" s.testatorLocatedThere,
  fact isolationSource "Außerordentliche Umstände haben diesen Ort abgesperrt" s.extraordinaryCircumstancesCutOffLocation,
  .any [fact isolationSource "Notarielle Testamentserrichtung ist wegen dieser Absperrung unmöglich" s.notaryInaccessible,
    fact isolationSource "Notarielle Testamentserrichtung ist wegen dieser Absperrung erheblich erschwert"
      s.notarialExecutionConsiderablyHindered]]

def Isolation.beforeMayor (s : Isolation) (m : MayoralAttempt) : Guard := .all [
  s.applies m.declaration.will,
  .check "Das abgesperrte Gebiet gehört zur Gemeinde dieses Bürgermeisters" (s.municipality == m.mayor.municipality),
  m.formSatisfied]

inductive MistakenConcern where
  | jointlyHeld (witnesses : List String) (fearedDeathBeforeMayoralExecution : Evidence)
      (section2249TwoAppliesToThisErrorByCorrespondence : Evidence)
  | excludedAfterReview | unknown | disputed
  deriving Repr

structure DangerOfDeath where
  testament : String
  testator : String
  atHearing : Tick
  deathIsSoImminentMayoralExecutionLikelyImpossible : Evidence := .unknown
  mistakenConcern : MistakenConcern := .unknown
  deriving Repr

def DangerOfDeath.bound (d : DangerOfDeath) (w : Will) : Guard := .all [w.guard [dangerSource],
  .check "Nahe Todesgefahr ist derselben Person und genau dieser Errichtung zugeordnet"
    (d.testament == w.id && d.testator == w.testator && w.executed.time == some d.atHearing)]

def DangerOfDeath.applies (d : DangerOfDeath) (w : Will) : Guard := .all [d.bound w,
  fact dangerSource "Der Tod droht so nahe, dass eine Testamentserrichtung vor dem Bürgermeister voraussichtlich nicht mehr möglich wäre"
    d.deathIsSoImminentMayoralExecutionLikelyImpossible]

structure SeaVoyage where
  testament : String
  testator : String
  ship : String
  voyage : String
  atHearing : Tick
  testatorAboardDuringSeaVoyage : Evidence := .unknown
  shipIsGerman : Evidence := .unknown
  shipOutsideDomesticPort : Evidence := .unknown
  deriving Repr

def SeaVoyage.applies (s : SeaVoyage) (w : Will) : Guard := .all [w.guard [seaSource],
  .check "Schiff, Seereise und an Bord befindliche Person sind gerade dieser Errichtung zugeordnet"
    (s.testament == w.id && s.testator == w.testator && !s.ship.isEmpty && !s.voyage.isEmpty &&
      w.executed.time == some s.atHearing),
  fact seaSource "Der Erblasser befindet sich während dieser Seereise an Bord des bezeichneten Schiffes" s.testatorAboardDuringSeaVoyage,
  fact seaSource "Das bezeichnete Schiff ist bei der Errichtung ein deutsches Schiff" s.shipIsGerman,
  fact seaSource "Das Schiff befindet sich bei der Errichtung außerhalb eines inländischen Hafens" s.shipOutsideDomesticPort]

structure WitnessAttempt where
  declaration : Facts
  capacity : Assessment
  witnesses : WitnessGroup
  record : Record
  oralLastWillBeforeAllThree : Evidence := .unknown
  testatorKnowsLanguageOfRecordSufficiently : Evidence := .unknown
  knowledgeOfForeignLanguageRecorded : Evidence := .unknown
  actualConcernBeforeNotaryRecorded : Evidence := .unknown
  disposition : String
  dispositionInThisWill : Evidence := .unknown
  otherIndirectBenefitsAndExclusionsClearedForThisDisposition : Evidence := .unknown
  deriving Repr

def WitnessAttempt.languageIdentified (u : WitnessAttempt) : Guard :=
  match u.record.language with
  | .german => .top
  | .other name => .check "Fremdsprache, in der die Niederschrift aufgenommen ist, ist bezeichnet" !name.isEmpty
  | .unknown => gap knowledgeSource "Sprache der Niederschrift ist festgestellt"
  | .disputed => fact knowledgeSource "Sprache der Niederschrift ist streitig" .disputed

def WitnessAttempt.knowledge (u : WitnessAttempt) : Guard := .all [u.languageIdentified,
  fact knowledgeSource "Erblasser ist der konkreten Sprache der Niederschrift hinreichend kundig"
    u.testatorKnowsLanguageOfRecordSufficiently,
  .all (u.witnesses.members.map fun w => fact knowledgeSource s!"{w.person} ist der Sprache der Niederschrift hinreichend kundig"
    w.knowsLanguageOfRecordSufficiently)]

def WitnessAttempt.foreignLanguage (u : WitnessAttempt) : Guard := .all [u.knowledge,
  match u.record.language with
  | .german => .bottom
  | .other _ => .top
  | .unknown => gap foreignLanguageSource "Niederschrift in einer anderen Sprache ist bestimmt"
  | .disputed => fact foreignLanguageSource "Niederschrift in einer anderen Sprache ist streitig" .disputed]

def WitnessAttempt.constitutive (u : WitnessAttempt) : Guard :=
  let w := u.declaration.will
  .all [u.declaration.personal,u.capacity.mayMakeWill w,u.record.bound w recordSource,
    u.witnesses.present w 3 u.record.dateOfHearing recordSource,
    .all (u.witnesses.members.map (·.otherQualifications referenceSource)),
    fact recordSource "Der Erblasser hat seinen letzten Willen mündlich vor allen drei Zeugen erklärt" u.oralLastWillBeforeAllThree,
    u.knowledge]

def WitnessAttempt.dispositionAllowed (u : WitnessAttempt) : Guard := .all [
  .check "Die konkret geprüfte Verfügung ist bezeichnet" !u.disposition.isEmpty,
  fact referenceSource "Die konkret geprüfte Verfügung gehört zu dieser Niederschrift" u.dispositionInThisWill,
  .all (u.witnesses.members.map fun w => .deny (w.directlyAffected u.disposition referenceSource)),
  fact referenceSource "Weitere einschlägige Ausschlüsse und mittelbare Begünstigungen nach §§ 7 und 27 BeurkG sind für genau diese Verfügung rechtlich geprüft"
    u.otherIndirectBenefitsAndExclusionsClearedForThisDisposition]

def WitnessAttempt.regularRecord (u : WitnessAttempt) : Guard :=
  u.record.requirements u.witnesses referenceSource referenceSource referenceSource referenceSource false

def WitnessAttempt.formSatisfied (u : WitnessAttempt) : Guard := .all [
  u.constitutive,u.dispositionAllowed,
  u.record.requirements u.witnesses referenceSource referenceSource referenceSource referenceSource true]

def Isolation.beforeWitnesses (s : Isolation) (u : WitnessAttempt) : Guard :=
  .all [s.applies u.declaration.will,u.formSatisfied]

def DangerOfDeath.mistakenConcernSuffices (d : DangerOfDeath) (u : WitnessAttempt) : Guard :=
  let w := u.declaration.will
  let participants := u.witnesses.members.map (·.person)
  .all [d.bound w,u.witnesses.present w 3 u.record.dateOfHearing referenceSource,
    match d.mistakenConcern with
    | .jointlyHeld who feared analogue => .all [
        .check "Die drei bei dieser Errichtung mitwirkenden Zeugen teilen die festgestellte Einschätzung"
          (who.length == 3 && who.eraseDups.length == 3 && who.all participants.contains),
        .deny (fact dangerSource "Die konkrete Prognose der nahen Todesgefahr war objektiv begründet"
          d.deathIsSoImminentMayoralExecutionLikelyImpossible),
        fact referenceSource "Die drei Zeugen besorgten tatsächlich, dass der Tod noch vor einer möglichen Bürgermeisterbeurkundung eintreten werde"
          feared,
        fact referenceSource "Die entsprechende Anwendung von § 2249 Absatz 2 Satz 2 trägt genau diese objektiv unbegründete Besorgnis"
          analogue]
    | .excludedAfterReview => .bottom
    | .unknown => gap referenceSource "Ob und unter welchen Voraussetzungen eine bloß tatsächlich gehegte Besorgnis den Formweg eröffnet"
    | .disputed => fact referenceSource "Tatsächliche Besorgnis oder ihr rechtlicher Anschluss an § 2249 Absatz 2 ist streitig" .disputed]

def DangerOfDeath.beforeWitnesses (d : DangerOfDeath) (u : WitnessAttempt) : Guard :=
  .all [u.formSatisfied,.any [d.applies u.declaration.will,d.mistakenConcernSuffices u]]

def SeaVoyage.beforeWitnesses (s : SeaVoyage) (u : WitnessAttempt) : Guard :=
  .all [s.applies u.declaration.will,u.formSatisfied]

inductive EmergencyOrigin where
  | mayor (attempt : MayoralAttempt)
  | isolatedMayor (isolation : Isolation) (attempt : MayoralAttempt)
  | isolatedWitness (isolation : Isolation) (attempt : WitnessAttempt)
  | dangerWitness (danger : DangerOfDeath) (attempt : WitnessAttempt)
  | maritime (voyage : SeaVoyage) (attempt : WitnessAttempt)
  deriving Repr

def EmergencyOrigin.will : EmergencyOrigin → Will
  | .mayor m | .isolatedMayor _ m => m.declaration.will
  | .isolatedWitness _ w | .dangerWitness _ w | .maritime _ w => w.declaration.will

def EmergencyOrigin.validAtExecution : EmergencyOrigin → Guard
  | .mayor m => m.emergency
  | .isolatedMayor s m => s.beforeMayor m
  | .isolatedWitness s u => s.beforeWitnesses u
  | .dangerWitness d u => d.beforeWitnesses u
  | .maritime s u => s.beforeWitnesses u

def EmergencyOrigin.maritimeOrigin : EmergencyOrigin → Bool
  | .maritime _ _ => true
  | _ => false

def EmergencyOrigin.subject (o : EmergencyOrigin) : String :=
  match o with
  | .mayor _ | .isolatedMayor _ _ => o.will.id
  | .isolatedWitness _ u | .dangerWitness _ u | .maritime _ u => o.will.id ++ " · " ++ u.disposition

def EmergencyOrigin.finding (o : EmergencyOrigin) : Branch String :=
  let w := o.will
  let (id,label,source) := match o with
    | .mayor _ => ("2249-emergency-execution-before-mayor", "Gültige Errichtung im geprüften Bürgermeisterverfahren.", EmergencyMayoralTestament.beforeNotarySource)
    | .isolatedMayor _ _ => ("2250-isolation-permits-the-mapped-mayoral-form", "Am abgesperrten Ort ist die geprüfte Form vor dem Bürgermeister eröffnet.",isolationSource)
    | .isolatedWitness _ _ => ("2250-isolation-permits-oral-declaration-before-three-witnesses", "Am abgesperrten Ort erfüllt die mündliche Errichtung vor drei Zeugen die geprüften Voraussetzungen.",isolationSource)
    | .dangerWitness _ _ => ("2250-death-threat-permits-oral-declaration-before-three-witnesses", "Wegen der einschlägigen Nähe des Todes ist die Errichtung vor drei Zeugen gegeben.",dangerSource)
    | .maritime _ _ => ("2251-maritime-form-of-emergency-testament-established", "Für die konkrete Seereise ist die Errichtung vor drei Zeugen an Bord des deutschen Schiffes eröffnet.",seaSource)
  emit id o.subject label [source] o.validAtExecution w.executed.time

def WitnessAttempt.findings (u : WitnessAttempt) : List (Branch String) :=
  let w := u.declaration.will
  let time := w.executed.time
  [emit "2250-oral-testament-before-all-three-witnesses-is-recorded" w.id
      "Die mündliche Errichtung vor den drei Zeugen ist in der bezeichneten Niederschrift belegt."
      [recordSource] (.all [u.record.bound w recordSource,u.witnesses.present w 3 u.record.dateOfHearing recordSource,
        fact recordSource "Die mündliche Erklärung fand vor allen drei Zeugen statt" u.oralLastWillBeforeAllThree]) time,
   emit "2250-corresponding-record-and-witness-provisions-are-satisfied" (w.id ++ " · " ++ u.disposition)
      "Die entsprechend geltenden Zeugen- und Niederschriftsanforderungen sind für die bezeichnete Verfügung erfüllt."
      [referenceSource] u.formSatisfied time,
   emit "2250-testator-and-witnesses-know-the-language-of-the-record" w.id
      "Erblasser und alle drei Zeugen sind der Sprache der Niederschrift hinreichend kundig."
      [knowledgeSource] (.all [u.record.bound w recordSource,u.witnesses.present w 3 u.record.dateOfHearing recordSource,u.knowledge]) time,
   emit "2250-another-language-is-permitted-when-everyone-is-sufficiently-proficient" w.id
      "Die festgestellte andere Sprache ist für diese Niederschrift zulässig."
      [foreignLanguageSource] (.all [u.record.bound w recordSource,u.witnesses.present w 3 u.record.dateOfHearing recordSource,u.foreignLanguage]) time,
   emit "2250-the-required-proficiency-in-the-other-language-is-documented" w.id
      "Die Sprachkunde der Beteiligten ist für die Niederschrift in der anderen Sprache festgestellt."
      [notesSource] (.all [u.record.bound w recordSource,u.witnesses.present w 3 u.record.dateOfHearing recordSource,u.foreignLanguage,
        fact notesSource "Die bei der anderen Sprache verlangte Sprachkunde ist in der Niederschrift festgehalten" u.knowledgeOfForeignLanguageRecorded]) time,
   emit "2250-the-applied-rule-on-recording-concern-has-been-observed" w.id
      "Die einschlägige Besorgnis ist nachweislich in der Niederschrift festgestellt."
      [referenceSource] (.all [u.record.bound w recordSource,
        fact referenceSource "Die im konkreten Fall rechtlich einschlägige Besorgnis ist in der Niederschrift vermerkt"
          u.actualConcernBeforeNotaryRecorded]) time]

namespace Examples

open EmergencyMayoralTestament (Witness MayorAuthority)

private def w : Will := ⟨⟨"Nottestamentsakte H19","Letztwillige Erklärung im Notfall",870,.yes⟩,
  "Nottestament K12","Frieda Bahr",Observed.at 510⟩
private def declaration : Facts := ⟨w,.yes,.personal w.testator .yes⟩
private def age : Assessment := ⟨w.id,w.testator,510,some 70,⟨.noCoveredCauseAfterReview,.no,.no,.no,.no⟩⟩
private def witness (person : String) : Witness := ⟨w.id,person,510,.yes,.no,.no,.yes,.yes,.yes,[],.yes⟩
private def group : WitnessGroup := ⟨[witness "Silke Marks",witness "Paul Klei",witness "Iria Claus"],.yes⟩
private def record : Record := ⟨w.id,"Niederschrift N7",510,.yes,.yes,.signed .yes,.noCureAfterReview,.german⟩
private def o : WitnessAttempt := ⟨declaration,age,group,record,.yes,.yes,.unknown,.unknown,
  "Vermächtnis an Friedrich",.yes,.yes⟩
private def isolated : Isolation := ⟨w.id,w.testator,"Abgesperrtes Wattdorf", "Echtenried",510,.yes,.yes,.no,.yes⟩
private def danger : DangerOfDeath := ⟨w.id,w.testator,510,.yes,.excludedAfterReview⟩
private def voyage : SeaVoyage := ⟨w.id,w.testator,"Deutsches Schiff S18", "Seereise N19",510,.yes,.yes,.yes⟩
private def mayorWill : MayoralAttempt :=
  let mayor : MayorAuthority := ⟨"Bürgermeister Runge",isolated.municipality,.yes,.incumbent .yes⟩
  ⟨declaration,age,mayor,⟨group.members.take 2,.yes⟩,record,.declarationToMayor .yes,.no,.no,.no,.unknown,.no,.yes,.yes,.yes⟩
private def foreignRecord := {o with record.language := .other "Französisch",knowledgeOfForeignLanguageRecorded := .yes}
private def untrainedThird := {witness "Iria Claus" with knowsLanguageOfRecordSufficiently := .no}
private def withoutLanguage := {foreignRecord with witnesses.members := [witness "Silke Marks",witness "Paul Klei",untrainedThird]}
private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def directBeneficiary : Witness := {
  (witness "Silke Marks") with
  benefitsUnderThisWill := .yes
  appointedExecutorInThisWill := .yes
  directAppointments := [⟨"Vermächtnis an Zeugin Silke Marks",.benefit,.yes⟩,
    ⟨"Testamentsvollstreckung durch Zeugin Silke Marks",.testamentaryExecution,.yes⟩] }
private def withPersonalBenefit : WitnessAttempt := {o with
  witnesses.members := [directBeneficiary,witness "Paul Klei",witness "Iria Claus"]}
private def benefitingDisposition : WitnessAttempt := {withPersonalBenefit with
  disposition := "Vermächtnis an Zeugin Silke Marks"}
private def disputedRole : Witness := {directBeneficiary with
  directAppointments := ⟨benefitingDisposition.disposition,.benefit,.no⟩ :: directBeneficiary.directAppointments}
private def disputedDisposition : WitnessAttempt := {benefitingDisposition with
  witnesses.members := [disputedRole,witness "Paul Klei",witness "Iria Claus"]}
private def assignedExecutor := {withPersonalBenefit with disposition := "Testamentsvollstreckung durch Zeugin Silke Marks"}
private def recordError : WitnessAttempt := {
  o with
  record.officialRecordDetailsSatisfied := .no
  record.repair := .limitedRecordingError "Isolierter Protokollfehler bezüglich Wortlautaufnahme" [.officialDetails] .yes .yes }
private def signatureAlsoMissing : WitnessAttempt := {recordError with
  witnesses.members := [witness "Silke Marks",witness "Paul Klei",{witness "Iria Claus" with signedThisRecord := .no}]}
private def assessedConcern : DangerOfDeath := {
  danger with
  deathIsSoImminentMayoralExecutionLikelyImpossible := .no
  mistakenConcern := .jointlyHeld ["Silke Marks","Paul Klei","Iria Claus"] .yes .yes }
private def contestedLegalAnalogy : DangerOfDeath := {assessedConcern with
  mistakenConcern := .jointlyHeld ["Silke Marks","Paul Klei","Iria Claus"] .yes .unknown}

set_option maxRecDepth 19000
set_option maxHeartbeats 46000000

theorem exceptional_isolation_allows_two_distinct_forms_without_importing_imminent_death :
    (isolated.beforeWitnesses o).established && (isolated.beforeMayor mayorWill).established &&
    mayorWill.emergency.established false &&
    ({isolated with extraordinaryCircumstancesCutOffLocation := .no}.beforeWitnesses o).established false &&
    ({isolated with notarialExecutionConsiderablyHindered := .no}.beforeMayor mayorWill).established false &&
    openGuard ({isolated with notarialExecutionConsiderablyHindered := .unknown}.beforeWitnesses o) := by decide

theorem near_death_requires_the_same_three_actual_witnesses_and_recording :
    (danger.beforeWitnesses o).established &&
    ({danger with deathIsSoImminentMayoralExecutionLikelyImpossible := .no}.beforeWitnesses o).established false &&
    (danger.beforeWitnesses {o with witnesses.members := group.members.take 2}).established false &&
    (danger.beforeWitnesses {o with oralLastWillBeforeAllThree := .no}).established false &&
    (danger.beforeWitnesses {o with record.written := .no}).established false := by decide

theorem maritime_form_needs_the_identified_german_ship_outside_a_domestic_port_during_its_sea_voyage :
    (voyage.beforeWitnesses o).established &&
    ({voyage with shipIsGerman := .no}.beforeWitnesses o).established false &&
    ({voyage with shipOutsideDomesticPort := .no}.beforeWitnesses o).established false &&
    ({voyage with testatorAboardDuringSeaVoyage := .no}.beforeWitnesses o).established false := by decide

theorem another_language_is_admitted_only_with_sufficient_proficiency_and_its_note_is_separate :
    foreignRecord.foreignLanguage.established && (danger.beforeWitnesses foreignRecord).established &&
    (danger.beforeWitnesses withoutLanguage).established false &&
    (danger.beforeWitnesses {foreignRecord with testatorKnowsLanguageOfRecordSufficiently := .no}).established false &&
    (danger.beforeWitnesses {foreignRecord with knowledgeOfForeignLanguageRecorded := .no}).established := by decide

theorem witnesses_benefit_in_another_clause_does_not_replace_the_disposition_specific_review :
    (danger.beforeWitnesses withPersonalBenefit).established &&
    benefitingDisposition.constitutive.established &&
    (danger.beforeWitnesses benefitingDisposition).established false &&
    (danger.beforeWitnesses assignedExecutor).established false &&
    openGuard (danger.beforeWitnesses disputedDisposition) &&
    (danger.beforeWitnesses disputedDisposition).gaps.any (·.evidence == .disputed) &&
    openGuard (danger.beforeWitnesses {withPersonalBenefit with
      otherIndirectBenefitsAndExclusionsClearedForThisDisposition := .unknown}) := by decide

theorem a_recording_cure_only_covers_the_document_requirements_it_actually_addresses :
    (danger.beforeWitnesses recordError).established &&
    (danger.beforeWitnesses signatureAlsoMissing).established false := by decide

theorem the_mistaken_concern_route_requires_subjective_agreement_and_an_independent_legal_assessment :
    let opinions := ["Silke Marks","Paul Klei","Iria Claus"]
    (assessedConcern.beforeWitnesses o).established &&
    openGuard ({assessedConcern with mistakenConcern := .jointlyHeld opinions .yes .unknown}.beforeWitnesses o) &&
    ({assessedConcern with mistakenConcern := .jointlyHeld (opinions.take 2) .yes .yes}.beforeWitnesses o).established false &&
    ({assessedConcern with mistakenConcern := .jointlyHeld opinions .no .yes}.beforeWitnesses o).established false := by decide

private def row (id description : String) (origin : EmergencyOrigin) (attempt : Option WitnessAttempt := none) :
    PackageCase := ⟨"EWT-" ++ id,description,origin.finding :: attempt.toList.flatMap WitnessAttempt.findings,
      some origin.will.review.asOf,[],["Fortdauer der Notform und ein möglicher späterer Ablauf sind eigenständig zu prüfen."]⟩

def cases : List PackageCase := [
  row "ISOLATED-WITNESSES" "Ein außergewöhnlich abgesperrter Ort erschwert die Errichtung bei einem Notar erheblich. Drei Zeugen waren bei der mündlichen Erklärung beteiligt."
    (.isolatedWitness isolated o) (some o),
  row "ISOLATED-MAYOR" "Am abgesperrten Ort sind die Formanforderungen einer Errichtung vor dem Bürgermeister erfüllt."
    (.isolatedMayor isolated mayorWill),
  row "NOT-ISOLATED" "Der Ort war nachweislich nicht durch außergewöhnliche Umstände abgesperrt."
    (.isolatedWitness {isolated with extraordinaryCircumstancesCutOffLocation := .no} o) (some o),
  row "NEAR-DEATH" "Die belegte Todesgefahr lässt voraussichtlich keine Errichtung vor einem Bürgermeister mehr zu."
    (.dangerWitness danger o) (some o),
  row "TWO-WITNESSES" "In der nahen Todesgefahr waren nur zwei Zeugen anwesend."
    (.dangerWitness danger {o with witnesses.members := group.members.take 2})
    (some {o with witnesses.members := group.members.take 2}),
  row "SEA" "Die Erblasserin befindet sich auf einer Seereise an Bord eines deutschen Schiffes außerhalb eines inländischen Hafens."
    (.maritime voyage o) (some o),
  row "DOMESTIC-PORT" "Bei der Erklärung befindet sich das Schiff im inländischen Hafen."
    (.maritime {voyage with shipOutsideDomesticPort := .no} o) (some o),
  row "OTHER-LANGUAGE" "Erblasserin und drei Zeugen verstehen die französische Niederschrift hinreichend. Die Sprachkunde ist festgehalten."
    (.dangerWitness danger foreignRecord) (some foreignRecord),
  row "WITNESS-LANGUAGE-MISSING" "Ein Zeuge versteht die Sprache der Niederschrift nachweislich nicht hinreichend."
    (.dangerWitness danger withoutLanguage) (some withoutLanguage),
  row "OTHER-CLAUSE-UNTOUCHED" "In derselben Urkunde ist eine der Zeuginnen bedacht. Die bezeichnete andere Verfügung ist von der persönlichen Begünstigung nach gesonderter Prüfung unberührt."
    (.dangerWitness danger withPersonalBenefit) (some withPersonalBenefit),
  row "BENEFITING-CLAUSE" "Geprüft ist jetzt die Verfügung zugunsten der Zeugin. Die entsprechende Anwendung von §§ 7 und 27 BeurkG steht gerade ihr entgegen."
    (.dangerWitness danger benefitingDisposition) (some benefitingDisposition),
  row "WITNESS-APPOINTMENT-CLAUSE" "Die konkrete Verfügung ernennt eine der Zeuginnen zur Testamentsvollstreckerin."
    (.dangerWitness danger assignedExecutor) (some assignedExecutor),
  row "WITNESS-APPOINTMENT-DISPUTED" "Zwei Belege widersprechen einander darin, ob dieselbe Zeugin durch genau diese Klausel bedacht ist."
    (.dangerWitness danger disputedDisposition) (some disputedDisposition),
  row "RECORD-ERROR-CURED" "Die protokollierte Erklärung ist trotz eines erfassten Abfassungsmangels mit Sicherheit zuverlässig wiedergegeben."
    (.dangerWitness danger recordError) (some recordError),
  row "RECORD-ERROR-SIGNATURE" "Zusätzlich fehlt eine dritte Zeugenunterschrift. Der Heilungsbefund zur Wortlautaufnahme erfasst diese gesonderte Anforderung nicht."
    (.dangerWitness danger signatureAlsoMissing) (some signatureAlsoMissing),
  row "URGENCY-LEGAL-ASSESSMENT-OPEN" "Alle drei Zeugen befürchteten vor diesem Vorgang einen Tod vor möglicher Bürgermeisterbeurkundung. Die rechtliche Bedeutung der objektiv unbegründeten Besorgnis bleibt offen."
    (.dangerWitness contestedLegalAnalogy o) (some o)]

end Examples

def package : Package :=
  ⟨"emergency-witness-testament","Absperrung, Todesgefahr und Seereise nach §§ 2250–2251 BGB",Examples.cases⟩

end GermanLegalLean.BGB.EmergencyWitnessTestament
