import GermanLegalLean.Statutes.BGB.OrdinaryTestamentForms

namespace GermanLegalLean.BGB.EmergencyMayoralTestament

open InheritanceAcceptance (Observed)
open OrdinaryTestamentForms (Presentation)
open TestamentaryCapacity (Assessment)
open TestamentaryDesignations (Will)
open TestamentaryDesignations.Execution (Facts)

abbrev beforeNotarySource := "bgb.2249.1.1.mayoral-emergency-form-for-fear-of-death-before-notary"
abbrev twoWitnessSource := "bgb.2249.1.2.mayor-must-call-two-witnesses"
abbrev exclusionSource := "bgb.2249.1.3.beneficiaries-and-executors-excluded-as-witnesses"
abbrev procedureSource := "bgb.2249.1.4.corresponding-rules-for-the-mayoral-record"
abbrev witnessSignatureSource := "bgb.2249.1.5.witnesses-must-sign-the-record"
abbrev signatureReplacementSource := "bgb.2249.1.6.recorded-inability-to-write-name-replaces-signature"
abbrev concernRecordSource := "bgb.2249.2.1.fear-of-death-before-notary-should-be-recorded"
abbrev mistakenConcernSource := "bgb.2249.2.2.unfounded-fear-does-not-preclude-validity"
abbrev warningSource := "bgb.2249.3.1.warn-of-sunset-under-section-2252"
abbrev warningRecordSource := "bgb.2249.3.2.record-giving-that-warning"
abbrev representationSource := "bgb.2249.5.1.legal-representative-of-the-mayor-may-officiate"
abbrev representationRecordSource := "bgb.2249.5.2.representative-should-record-authority"
abbrev cureSource := "bgb.2249.6.1.recording-form-error-cured-by-reliably-reproduced-declaration"

private def fact (source label : String) (e : Evidence) : Guard := .fact label e [source]
private def gap (source label : String) : Guard := fact source label .unknown
private def emit (id subject outcome : String) (refs : List String) (g : Guard) (t : Option Tick) : Branch String :=
  ⟨id,refs,subject,outcome,g,if g.established then t else none⟩

inductive WitnessAppointmentKind where
  | benefit | testamentaryExecution
  deriving BEq, Repr

structure WitnessAppointment where
  disposition : String
  kind : WitnessAppointmentKind
  thisPersonIsDirectlyAffected : Evidence := .unknown
  deriving Repr

structure Witness where
  testament : String
  person : String
  atHearing : Tick
  participatedTogetherAsWitness : Evidence := .unknown
  benefitsUnderThisWill : Evidence := .unknown
  appointedExecutorInThisWill : Evidence := .unknown
  otherwiseEligibleUnderApplicableWitnessRules : Evidence := .unknown
  signedThisRecord : Evidence := .unknown
  knowsLanguageOfRecordSufficiently : Evidence := .unknown
  directAppointments : List WitnessAppointment := []
  allDirectAppointmentsExamined : Evidence := .unknown
  deriving Repr

def Witness.present (s : Witness) (w : Will) (atTime : Tick) (source : String) : Guard := .all [
  .check "Zeuge und Urkunde sind dem Zeitpunkt der Errichtung eindeutig zugeordnet"
    (s.testament == w.id && !s.person.isEmpty && s.person != w.testator && s.atHearing == atTime),
  fact source "Der bezeichnete Zeuge war bei derselben Errichtung gemeinsam anwesend und in Zeugenfunktion beteiligt"
    s.participatedTogetherAsWitness]

def Witness.otherQualifications (s : Witness) (source : String) : Guard :=
  fact source "Entsprechend anwendbare persönliche Zeugenvoraussetzungen sind für diese Person geprüft"
    s.otherwiseEligibleUnderApplicableWitnessRules

private def Witness.aggregateRole (s : Witness) : WitnessAppointmentKind → Evidence
  | .benefit => s.benefitsUnderThisWill
  | .testamentaryExecution => s.appointedExecutorInThisWill

def Witness.appointmentConsistency (s : Witness) (roles : List WitnessAppointment) (source : String) : Guard :=
  let clash := roles.any fun a =>
    a.thisPersonIsDirectlyAffected == .yes &&
      (s.aggregateRole a.kind == .no || s.aggregateRole a.kind == .disputed ||
        roles.any fun b => b.kind == a.kind && b.disposition == a.disposition &&
          (b.thisPersonIsDirectlyAffected == .no || b.thisPersonIsDirectlyAffected == .disputed))
  if clash then fact source
    "Positiver Einzelbefund zur selben Zeugenzuwendung oder -ernennung widerspricht dem übrigen Befund zur identischen Person und Rolle"
    .disputed
  else .all (roles.map fun a => .check "Die konkret zugeordnete Zeugenrolle bezeichnet die Verfügung" !a.disposition.isEmpty)

def Witness.qualified (s : Witness) (source : String) : Guard :=
  let consistent := s.appointmentConsistency s.directAppointments source
  let appointment := if consistent.established then .deny (.any [
      fact source "Der bezeichnete Zeuge ist in genau diesem Testament bedacht" s.benefitsUnderThisWill,
      fact source "Der bezeichnete Zeuge ist in genau diesem Testament zum Testamentsvollstrecker ernannt"
        s.appointedExecutorInThisWill,
      .any (s.directAppointments.map fun r => fact source s!"Zugeordneter direkter Begünstigungs- oder Ernennungsbefund zu {r.disposition}"
        r.thisPersonIsDirectlyAffected)])
    else consistent
  .all [appointment,s.otherQualifications source]

def Witness.directlyAffected (s : Witness) (disposition source : String) : Guard :=
  let roles := s.directAppointments.filter (·.disposition == disposition)
  let coherent := s.appointmentConsistency roles source
  let remaining := if s.allDirectAppointmentsExamined == .yes ||
      (s.benefitsUnderThisWill == .no && s.appointedExecutorInThisWill == .no) then .bottom
    else fact source "Unmittelbare Begünstigung oder Ernennung dieser Zeugenperson durch die konkrete Verfügung ist vollständig geprüft"
      (if s.allDirectAppointmentsExamined == .disputed then .disputed else .unknown)
  if coherent.established then .any (remaining :: roles.map fun r =>
    fact source s!"{s.person} ist unmittelbar durch die bezeichnete Verfügung bedacht oder zum Testamentsvollstrecker ernannt"
      r.thisPersonIsDirectlyAffected)
  else coherent

structure WitnessGroup where
  members : List Witness
  allRequiredParticipantsIdentified : Evidence := .unknown
  deriving Repr

def WitnessGroup.present (g : WitnessGroup) (w : Will) (count atTime : Nat) (source : String) : Guard :=
  let names := g.members.map (·.person)
  .all [
    fact source "Die in der gesetzlich verlangten Zeugenfunktion berücksichtigten Personen sind festgestellt"
      g.allRequiredParticipantsIdentified,
    .check "Die vorgeschriebene Anzahl verschiedener ausgewiesener Zeugen ist erfasst"
      (names.length == count && names.eraseDups.length == count),
    .all (g.members.map fun witness => witness.present w atTime source)]

def WitnessGroup.qualified (g : WitnessGroup) (source : String) : Guard :=
  .all (g.members.map (·.qualified source))

def WitnessGroup.signed (g : WitnessGroup) (source : String) : Guard :=
  .all (g.members.map fun w => fact source s!"{w.person} hat dieselbe Niederschrift unterschrieben" w.signedThisRecord)

inductive TestatorSignature where
  | signed (signedThisRecord : Evidence)
  | replaced (unableToWriteNameByStatementOrPresidingOfficersAssessment : Evidence)
      (thisFindingWasRecorded : Evidence)
  | absentAfterReview | unknown | disputed
  deriving Repr

def TestatorSignature.replacement (s : TestatorSignature) (source : String) : Guard :=
  match s with
  | .replaced unable recorded => .all [
      fact source "Unfähigkeit zum Schreiben des Namens nach Angabe oder gesetzlich maßgeblicher Überzeugung festgestellt" unable,
      fact source "Gerade diese Angabe oder Überzeugung wurde in derselben Niederschrift festgestellt" recorded]
  | .signed _ | .absentAfterReview => .bottom
  | .unknown => gap source "Ein rechtlich ausreichender Ersatz der Unterschrift ist geprüft"
  | .disputed => fact source "Ersatz der Unterschrift ist streitig" .disputed

def TestatorSignature.sufficient (s : TestatorSignature) (source : String) : Guard :=
  match s with
  | .signed proved => fact source "Der Erblasser hat die Niederschrift selbst unterschrieben" proved
  | _ => s.replacement source

inductive RecordingRequirement where
  | officialDetails
  | witnessSignature (person : String)
  | testatorSignature
  | writtenHandover
  | recordLanguage
  deriving BEq, Repr

inductive ProtocolRepair where
  | limitedRecordingError (defect : String) (coveredErrors : List RecordingRequirement)
      (theListedDefectsArePreciselyAssessedAndAreWithinThePreparationOfTheMinutes : Evidence)
      (reliablyReproducesTheTestatorsActualDeclaration : Evidence)
  | noCureAfterReview | unknown | disputed
  deriving Repr

def ProtocolRepair.available (c : ProtocolRepair) (source : String) : Guard :=
  match c with
  | .limitedRecordingError named covered proper faithful => .all [
      .check "Mangel und die davon konkret betroffenen, voneinander getrennten Protokollanforderungen sind bezeichnet"
        (!named.isEmpty && !covered.isEmpty && covered.eraseDups.length == covered.length),
      fact source "Die in jedem aufgelisteten Teil der Niederschrift bestehenden relevanten Defekte sind auf Abfassung beschränkt und von dieser Heilungsprüfung erfasst"
        proper,
      fact source "Die Niederschrift gibt die Erklärung des Erblassers trotzdem mit Sicherheit zuverlässig wieder" faithful]
  | .noCureAfterReview => .bottom
  | .unknown => gap source "Eine gesetzlich mögliche Heilung des bezeichneten Niederschriftsmangels ist geprüft"
  | .disputed => fact source "Heilung des Niederschriftsmangels oder zuverlässige Wiedergabe ist streitig" .disputed

def ProtocolRepair.covers (c : ProtocolRepair) (requirement : RecordingRequirement) (source : String) : Guard :=
  match c with
  | .limitedRecordingError _ covered _ _ => .all [
      c.available source,
      .check "Diese konkrete Protokollanforderung ist vom geprüften Abfassungsmangel erfasst" (covered.contains requirement)]
  | _ => c.available source

def ProtocolRepair.checkRequirement (c : ProtocolRepair) (requirement : RecordingRequirement)
    (source : String) (allowRepair : Bool) (regular : Guard) : Guard :=
  if allowRepair then .any [regular,c.covers requirement source] else regular

inductive LanguageOfRecord where
  | german | other (name : String) | unknown | disputed
  deriving Repr

structure Record where
  testament : String
  record : String
  dateOfHearing : Tick
  written : Evidence := .unknown
  officialRecordDetailsSatisfied : Evidence := .unknown
  testatorSignature : TestatorSignature := .unknown
  repair : ProtocolRepair := .unknown
  language : LanguageOfRecord := .unknown
  deriving Repr

def Record.bound (r : Record) (w : Will) (source : String) : Guard := .all [w.guard [source],
  .check "Die tatsächlich aufgenommene Niederschrift betrifft die konkret bezeichnete Verfügung"
    (r.testament == w.id && !r.record.isEmpty && r.dateOfHearing ≤ w.review.asOf),
  (match w.executed.time with
   | some t => .check "Die in der Niederschrift dokumentierte Verhandlung ist genau diese Errichtung" (r.dateOfHearing == t)
   | none => gap source "Verhandlung und Errichtung sind demselben Zeitpunkt zugeordnet"),
  fact source "Eine Niederschrift über genau diese Verhandlung wurde tatsächlich aufgenommen" r.written]

def Record.requirements (r : Record) (witnesses : WitnessGroup) (source witnessSource signSource repairSource : String)
    (allowRepair : Bool) : Guard :=
  let requirement (rType : RecordingRequirement) := r.repair.checkRequirement rType repairSource allowRepair
  .all [requirement .officialDetails
      (fact source "Die einschlägigen gesetzlichen Einzelanforderungen an die Niederschrift sind geprüft" r.officialRecordDetailsSatisfied),
    .all (witnesses.members.map fun witness =>
      requirement (.witnessSignature witness.person)
        (fact witnessSource s!"{witness.person} hat dieselbe Niederschrift unterschrieben" witness.signedThisRecord)),
    requirement .testatorSignature (r.testatorSignature.sufficient signSource)]

inductive MayorRole where
  | incumbent (legallyHoldsMayoralOffice : Evidence)
  | representative (legallyEntitledToRepresentTheMayor : Evidence) (authorityGround : String)
      (groundRecordedInTheMinutes : Evidence)
  | unknown | disputed
  deriving Repr

structure MayorAuthority where
  person : String
  municipality : String
  testatorWasInThatMunicipality : Evidence := .unknown
  legalRole : MayorRole
  deriving Repr

def MayorAuthority.mayPreside (m : MayorAuthority) (w : Will) : Guard := .all [
  .check "Bürgermeister und Aufenthaltsgemeinde sind für den Erblasser bestimmt"
    (!m.person.isEmpty && m.person != w.testator && !m.municipality.isEmpty),
  fact beforeNotarySource "Der Erblasser hält sich in der bezeichneten Gemeinde auf" m.testatorWasInThatMunicipality,
  match m.legalRole with
  | .incumbent proved => fact beforeNotarySource "Diese Person ist zum Errichtungszeitpunkt der amtierende Bürgermeister" proved
  | .representative proved reason _ => .all [
      .check "Die rechtliche Grundlage der Vertretungsbefugnis ist konkret bezeichnet" !reason.isEmpty,
      fact representationSource "Diese Person ist im Errichtungszeitpunkt gesetzlich zur Vertretung des Bürgermeisters befugt" proved]
  | .unknown => gap representationSource "Bürgermeisteramt oder rechtliche Vertreterstellung ist zum Errichtungszeitpunkt festgestellt"
  | .disputed => fact representationSource "Bürgermeisteramt oder rechtliche Vertreterstellung ist streitig" .disputed]

def MayorAuthority.representation (m : MayorAuthority) (w : Will) : Guard := .all [m.mayPreside w,
  match m.legalRole with
    | .representative _ _ _ => .top
    | .incumbent _ => .bottom
    | .unknown => gap representationSource "Tätigkeit als gesetzlich befugter Vertreter ist bestimmt"
    | .disputed => fact representationSource "Vertreterstellung ist streitig" .disputed]

def MayorAuthority.representationRecorded (m : MayorAuthority) (w : Will) : Guard := .all [m.representation w,
  match m.legalRole with
  | .representative _ _ recorded => fact representationRecordSource "Der Vertreter hat die Rechtsgrundlage seiner Befugnis in der Niederschrift angegeben" recorded
  | _ => .top]

inductive PresentationOfLastWill where
  | declarationToMayor (personallyMadeAsLegallyPermitted : Evidence)
  | delivered (writing : String) (sender recipient : String) (received : Observed) (condition : Presentation)
      (declaredWritingAsLastWill : Evidence) (handoverRecordedInMinutes : Evidence)
  | unknown | disputed
  deriving Repr

structure MayoralAttempt where
  declaration : Facts
  capacity : Assessment
  mayor : MayorAuthority
  witnesses : WitnessGroup
  record : Record
  presentation : PresentationOfLastWill
  testatorStatesUnableToRead : Evidence := .unknown
  mayorConvincedUnableToRead : Evidence := .unknown
  concreteConcernOfDeathBeforeNotary : Evidence := .unknown
  concernWasObjectivelyJustified : Evidence := .unknown
  concernRecorded : Evidence := .unknown
  warningGivenAboutTimeLimit : Evidence := .unknown
  warningRecorded : Evidence := .unknown
  officiatingExclusionsCleared : Evidence := .unknown
  deriving Repr

def MayoralAttempt.modeAllowed (m : MayoralAttempt) : Guard :=
  let w := m.declaration.will
  let source := procedureSource
  .all [m.declaration.personal,
    match m.presentation with
    | .declarationToMayor legallyMade =>
      fact source "Die unmittelbare Erklärung des letzten Willens gegenüber dem Bürgermeister ist rechtlich ausreichend belegt" legallyMade
    | .delivered writing sender recipient event presentation declared _ => .all [
      .check "Der Erblasser übergibt genau diese bezeichnete Schrift an den Bürgermeister"
        (!writing.isEmpty && sender == w.testator && recipient == m.mayor.person),
      event.byTime "Persönliche Übergabe ist bei der konkreten Errichtung erfolgt" m.record.dateOfHearing [source],
      (match event.time with
       | some delivered =>
         .check "Die persönliche Übergabe ist an genau der Zeitmarke der geprüften Errichtung festgestellt"
           (delivered == m.record.dateOfHearing)
       | none => gap source "Übergabe und diese konkrete Errichtung sind zeitlich genau zugeordnet"),
      fact source "Die Übergabe erfolgte mit der Erklärung, dass die Schrift den letzten Willen enthalte" declared,
      .deny (.any [fact source "Der Erblasser gibt an, Geschriebenes nicht lesen zu können" m.testatorStatesUnableToRead,
        fact source "Der Bürgermeister ist von der Lesebeschränkung überzeugt" m.mayorConvincedUnableToRead]),
      .any [presentation.openAtDelivery,.all [m.capacity.bound w source,.deny (m.capacity.isMinor w)]]]
    | .unknown => gap source "Die konkrete Erklärung oder die Übergabe der Schrift ist festgestellt"
    | .disputed => fact source "Weg der Errichtung vor dem Bürgermeister ist streitig" .disputed]

def MayoralAttempt.constitutive (m : MayoralAttempt) : Guard :=
  let w := m.declaration.will
  .all [m.capacity.mayMakeWill w,m.mayor.mayPreside w,m.modeAllowed,
    m.record.bound w procedureSource,
    m.witnesses.present w 2 m.record.dateOfHearing twoWitnessSource,
    .check "Der beurkundende Bürgermeister ist keine der beiden zugezogenen Zeugenpersonen"
      (!m.witnesses.members.any (·.person == m.mayor.person)),
    fact procedureSource "Für die konkret geprüfte Verfügung ist ein rechtlich einschlägiger Ausschluss des Beurkundenden ausgeschlossen"
      m.officiatingExclusionsCleared,
    m.witnesses.qualified exclusionSource]

def MayoralAttempt.recordRequirements (m : MayoralAttempt) (allowRepair : Bool) : Guard :=
  let requirement (kind : RecordingRequirement) := m.record.repair.checkRequirement kind cureSource allowRepair
  .all [
  m.record.requirements m.witnesses procedureSource witnessSignatureSource signatureReplacementSource cureSource allowRepair,
  requirement .writtenHandover (match m.presentation with
   | .delivered _ _ _ _ _ _ recorded =>
     fact procedureSource "Die Niederschrift enthält die Feststellung der konkreten Übergabe (§ 30 Satz 1 BeurkG)" recorded
   | _ => .top),
  requirement .recordLanguage (match m.record.language with
  | .german => .top
  | .other _ => .bottom
  | .unknown => gap procedureSource "Deutschsprachige Niederschrift im beurkundeten Bürgermeisterverfahren ist belegt"
  | .disputed => fact procedureSource "Sprache der Niederschrift im Bürgermeisterverfahren ist streitig" .disputed)]

def MayoralAttempt.regularRecord (m : MayoralAttempt) : Guard := m.recordRequirements false

def MayoralAttempt.curedRecord (m : MayoralAttempt) : Guard :=
  .all [m.constitutive,.deny m.regularRecord,m.record.repair.available cureSource,m.recordRequirements true]

def MayoralAttempt.formSatisfied (m : MayoralAttempt) : Guard :=
  .all [m.constitutive,m.recordRequirements true]

def MayoralAttempt.emergency (m : MayoralAttempt) : Guard := .all [m.formSatisfied,
  fact beforeNotarySource "Im Fall war vor Ort konkret zu besorgen, dass der Erblasser vor der möglichen Errichtung vor einem Notar sterben werde"
    m.concreteConcernOfDeathBeforeNotary]

def MayoralAttempt.validDespiteUnfoundedConcern (m : MayoralAttempt) : Guard := .all [m.emergency,
  .deny (fact mistakenConcernSource "Die tatsächlich gehegte Besorgnis war nach den maßgeblichen Umständen begründet"
    m.concernWasObjectivelyJustified)]

def MayoralAttempt.findings (m : MayoralAttempt) : List (Branch String) :=
  let w := m.declaration.will
  let time := w.executed.time
  [emit "2249-mayoral-emergency-testament-satisfies-the-checked-requirements" w.id
      "Die konkrete Errichtung vor dem Bürgermeister als Nottestament erfüllt die geprüften Voraussetzungen."
      [beforeNotarySource,procedureSource] m.emergency time,
   emit "2249-two-witnesses-attended-the-same-mayoral-execution" w.id
      "Genau die zwei gesetzlich erforderlichen Zeugen sind zur Errichtung zugezogen worden."
      [twoWitnessSource] (m.witnesses.present w 2 m.record.dateOfHearing twoWitnessSource) time,
   emit "2249-the-two-witnesses-meet-the-checked-personal-requirements" w.id
      "Die zugezogenen Personen erfüllen die geprüften persönlichen Zeugenvoraussetzungen."
      [exclusionSource] (.all [m.witnesses.present w 2 m.record.dateOfHearing twoWitnessSource,
        m.witnesses.qualified exclusionSource]) time,
   emit "2249-the-mayoral-record-has-both-witness-signatures" w.id
      "Beide Zeugen haben dieselbe Niederschrift unterschrieben."
      [witnessSignatureSource] (.all [m.record.bound w procedureSource,
        m.witnesses.present w 2 m.record.dateOfHearing twoWitnessSource,m.witnesses.signed witnessSignatureSource]) time,
   emit "2249-recorded-inability-suffices-in-place-of-the-testators-signature" w.id
      "Die Feststellung in der Niederschrift ersetzt hier die Unterschrift des Erblassers."
      [signatureReplacementSource] (.all [m.record.bound w procedureSource,m.record.testatorSignature.replacement signatureReplacementSource]) time,
   emit "2249-record-states-the-fear-that-notarial-execution-would-not-be-possible-in-time" w.id
      "Die konkrete Besorgnis ist nachweislich in der Niederschrift festgestellt."
      [concernRecordSource] (.all [m.record.bound w procedureSource,
        fact concernRecordSource "Die Niederschrift hält die gesetzlich bezeichnete Besorgnis fest" m.concernRecorded]) time,
   emit "2249-unfounded-but-actually-held-concern-does-not-bar-validity" w.id
      "Die tatsächlich gehegte, sachlich unbegründete Besorgnis hindert die Wirksamkeit hier nicht."
      [mistakenConcernSource] m.validDespiteUnfoundedConcern time,
   emit "2249-mayor-has-given-the-specific-statutory-sunset-warning" w.id
      "Der Erblasser wurde über den gesetzlich bestimmten Gültigkeitsverlust bei Überleben des Fristablaufs belehrt."
      [warningSource] (.all [m.record.bound w procedureSource,
        fact warningSource "Hinweis auf die Frist und Rechtsfolge nach § 2252 ist tatsächlich gegeben" m.warningGivenAboutTimeLimit]) time,
   emit "2249-statutory-sunset-warning-is-recorded" w.id
      "Die Niederschrift stellt die erteilte Belehrung über den Gültigkeitsverlust fest."
      [warningRecordSource] (.all [m.record.bound w procedureSource,
        fact warningRecordSource "Die gesetzliche Belehrung ist tatsächlich erfolgt" m.warningGivenAboutTimeLimit,
        fact warningRecordSource "Gerade der gegebene Hinweis ist in der Niederschrift vermerkt" m.warningRecorded]) time,
   emit "2249-mayors-legal-representative-can-preside" w.id
      "Der gesetzlich befugte Bürgermeistervertreter kann die bezeichnete Errichtung vornehmen."
      [representationSource] (m.mayor.representation w) time,
   emit "2249-mayors-representative-recorded-the-legal-basis-of-authority" w.id
      "Der Vertreter hat die Grundlage seiner Befugnis nachvollziehbar in der Niederschrift angegeben."
      [representationRecordSource] (.all [m.record.bound w procedureSource,m.mayor.representationRecorded w]) time,
   emit "2249-reliable-reproduction-cures-the-eligible-defect-in-preparing-the-record" w.id
      "Der konkrete Mangel bei Abfassung der Niederschrift hindert ihre Wirksamkeit aufgrund der sicher zuverlässigen Wiedergabe nicht."
      [cureSource] m.curedRecord time]

namespace Examples

private def will : Will := ⟨⟨"Nottestamentsakte R77","Beurkundung im Bürgermeisteramt",900,.yes⟩,
  "Nottestament N18","Taja Gross",Observed.at 540⟩
private def mayor : MayorAuthority := ⟨"Bürgermeister Ortwin Eich", "Birkendorf",.yes,.incumbent .yes⟩
private def witness (person : String) : Witness := ⟨will.id,person,540,.yes,.no,.no,.yes,.yes,.yes,[],.yes⟩
private def group : WitnessGroup := ⟨[witness "Hans Radt",witness "Selma List"],.yes⟩
private def record : Record := ⟨will.id,"Niederschrift R23",540,.yes,.yes,.signed .yes,.noCureAfterReview,.german⟩
private def capacity : Assessment := ⟨will.id,will.testator,540,some 48,⟨.noCoveredCauseAfterReview,.no,.no,.no,.no⟩⟩
private def sample : MayoralAttempt := ⟨⟨will,.yes,.personal will.testator .yes⟩,capacity,mayor,group,record,
  .declarationToMayor .yes,.no,.no,.yes,.yes,.yes,.yes,.yes,.yes⟩
private def representative := {
  sample with
  mayor.person := "Vertreterin Nona Meier"
  mayor.legalRole := .representative .yes "Gemeinderechtlich belegte Stellvertretung R91" .yes }
private def badWitness : Witness := {witness "Hans Radt" with benefitsUnderThisWill := .yes}
private def directlyBenefited : Witness := {witness "Hans Radt" with
  benefitsUnderThisWill := .unknown
  directAppointments := [⟨"Zuwendung an Hans Radt",.benefit,.yes⟩]}
private def conflictingWitness : Witness := {directlyBenefited with benefitsUnderThisWill := .no}
private def hasConflictingWitness : MayoralAttempt :=
  {sample with witnesses.members := [conflictingWitness,witness "Selma List"]}
private def defectOnly : MayoralAttempt := {
  sample with
  record.officialRecordDetailsSatisfied := .no
  record.repair := .limitedRecordingError "Fehler bei der Beschriftung der Niederschrift" [.officialDetails] .yes .yes }
private def unrelatedSignature : MayoralAttempt :=
  {defectOnly with witnesses.members := [witness "Hans Radt",{witness "Selma List" with signedThisRecord := .no}]}
private def deliveredAt (when : Tick) : PresentationOfLastWill :=
  .delivered "Schrift S71" will.testator mayor.person (Observed.at when) .openWriting .yes .yes
private def delivery : MayoralAttempt :=
  {sample with presentation := deliveredAt 540}
private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

set_option maxRecDepth 18000
set_option maxHeartbeats 38000000

theorem the_required_participants_and_qualification_are_real_conditions :
    sample.emergency.established &&
    ({sample with witnesses.members := [witness "Hans Radt"]}.emergency).established false &&
    ({sample with witnesses.members := [badWitness,witness "Selma List"]}.emergency).established false &&
    ({sample with officiatingExclusionsCleared := .no}.emergency).established false &&
    ({sample with mayor.testatorWasInThatMunicipality := .no}.emergency).established false &&
    representative.emergency.established := by decide

theorem a_genuinely_held_concern_does_not_need_to_turn_out_to_have_been_justified :
    ({sample with concernWasObjectivelyJustified := .no}.validDespiteUnfoundedConcern).established &&
    ({sample with concreteConcernOfDeathBeforeNotary := .no}.emergency).established false &&
    ({sample with concernRecorded := .no,warningGivenAboutTimeLimit := .no,warningRecorded := .no}.emergency).established &&
    openGuard ({sample with concreteConcernOfDeathBeforeNotary := .unknown}.emergency) := by decide

theorem recording_a_legally_recognized_inability_replaces_only_the_testators_signature :
    let substituted := {sample with record.testatorSignature := .replaced .yes .yes}
    substituted.emergency.established &&
    ({substituted with record.testatorSignature := .replaced .no .yes}.emergency).established false &&
    ({substituted with witnesses.members := [{witness "Hans Radt" with signedThisRecord := .no},
      witness "Selma List"]}.emergency).established false := by decide

theorem the_limited_recording_cure_does_not_replace_actual_witnesses_or_an_actual_record :
    defectOnly.curedRecord.established && defectOnly.emergency.established &&
    ({defectOnly with witnesses.members := [witness "Hans Radt"]}.emergency).established false &&
    ({defectOnly with officiatingExclusionsCleared := .no}.emergency).established false &&
    ({defectOnly with record.written := .no}.emergency).established false &&
    unrelatedSignature.emergency.established false &&
    ({defectOnly with record.repair := .limitedRecordingError "Nicht verlässliche Umschrift" [.officialDetails] .yes .no}.emergency).established false := by decide

theorem personal_delivery_must_belong_to_the_specific_execution_not_only_precede_it :
    delivery.emergency.established &&
    ({delivery with presentation := deliveredAt 490}.emergency).established false := by decide

theorem a_direct_witness_appointment_can_rebut_qualification_or_report_an_input_dispute :
    (directlyBenefited.qualified exclusionSource).established false &&
    openGuard hasConflictingWitness.emergency && disputed hasConflictingWitness.emergency := by decide

private def row (id description : String) (m : MayoralAttempt) : PackageCase :=
  ⟨"EMM-" ++ id,description,m.findings,some will.review.asOf,[],
    ["Geprüft sind die Errichtung und die dokumentierte Durchführung. Die Fortdauer nach § 2252 ist eine gesonderte Rechtsfrage."]⟩

def cases : List PackageCase := [
  row "MAYOR" "Die örtlich zuständige Person beurkundet vor zwei geeigneten Zeugen bei belegter Besorgnis eines Todes vor notarieller Errichtung."
    sample,
  row "ONE-WITNESS" "Bei derselben Errichtung war nur eine Person gesetzlicher Zeuge."
    {sample with witnesses.members := [witness "Hans Radt"]},
  row "BENEFITED-WITNESS" "Einer der Zeugen ist in gerade diesem Testament bedacht."
    {sample with witnesses.members := [badWitness,witness "Selma List"]},
  row "WITNESS-ROLE-DISPUTED" "Die konkrete Zuwendung an einen Zeugen widerspricht der verneinten Begünstigung desselben Zeugen in der Vorgangsakte."
    hasConflictingWitness,
  row "EXCLUDED-OFFICIANT" "Für die geprüfte Verfügung greift ein Ausschlussgrund in der Person des Beurkundenden."
    {defectOnly with officiatingExclusionsCleared := .no},
  row "REPRESENTATIVE" "Eine gesetzlich befugte Vertreterin beurkundet und gibt ihre Befugnisgrundlage in der Niederschrift an."
    representative,
  row "UNFOUNDED" "Die Besorgnis beim Bürgermeister bestand tatsächlich, war nach der geprüften Situation aber unbegründet."
    {sample with concernWasObjectivelyJustified := .no},
  row "NO-CONCERN" "Eine tatsächliche Sorge vor dem Tod vor notarieller Errichtung ist ausdrücklich ausgeschlossen."
    {sample with concreteConcernOfDeathBeforeNotary := .no,concernRecorded := .no},
  row "NO-WARNING" "Es fehlt die Belehrung über das Fristende nach § 2252."
    {sample with warningGivenAboutTimeLimit := .no,warningRecorded := .no},
  row "REPLACEMENT-SIGNATURE" "Die Niederschrift stellt die einschlägige Unfähigkeit des Erblassers zum Schreiben des Namens fest."
    {sample with record.testatorSignature := .replaced .yes .yes},
  row "CURE" "Die bereits erstellte Niederschrift hat einen begrenzten Abfassungsmangel. Der wirkliche Erblasserwille ist trotzdem mit Sicherheit zuverlässig wiedergegeben."
    defectOnly,
  row "CURE-UNRELATED-SIGNATURE" "Die Beschriftung lässt sich nach § 2249 Abs. 6 heilen. Die fehlende Unterschrift des zweiten Zeugen ist vom Heilungsbefund nicht erfasst."
    unrelatedSignature,
  row "DELIVERY-AT-EXECUTION" "Die Erblasserin übergibt gerade bei der bezeichneten Errichtung die offene Schrift an den Bürgermeister."
    delivery,
  row "DELIVERY-EARLIER" "Die persönliche Übergabe geschah separat früher. Für den Zeitpunkt der beurkundeten Errichtung ist sie nicht nachgewiesen."
    {delivery with presentation := deliveredAt 490},
  row "CANNOT-CURE" "Der Mangel betrifft die fehlende Aufnahme einer Niederschrift. Ein guter sonstiger Beleg ersetzt ihr tatsächliches Vorliegen nicht."
    {defectOnly with record.written := .no}]

end Examples

def package : Package :=
  ⟨"emergency-mayoral-testament","Nottestament vor dem Bürgermeister nach § 2249 BGB",Examples.cases⟩

end GermanLegalLean.BGB.EmergencyMayoralTestament
