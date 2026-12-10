import GermanLegalLean.Statutes.BGB.TreatmentContracts
import GermanLegalLean.Statutes.BGB.AvoidanceGrounds

namespace GermanLegalLean.BGB.TreatmentDocumentation

open TreatmentContracts
open AvoidanceGrounds (Moment Observation)
open Std.Time

abbrev fileSource := "bgb.630f.1.1.contemporaneous-paper-or-electronic-treatment-record"
abbrev revisionSource := "bgb.630f.1.2.original-and-time-remain-identifiable"
abbrev electronicSource := "bgb.630f.1.3.electronic-record-preserves-original-and-time"
abbrev contentSource := "bgb.630f.2.1.record-material-measures-and-results"
abbrev letterSource := "bgb.630f.2.2.include-medical-letters"
abbrev retentionSource := "bgb.630f.3.1.retain-ten-years-unless-other-statutory-period"

structure FileKey where
  treatment : TreatmentRef
  id : String
  deriving BEq, Repr

def FileKey.inCase (f : FileKey) (c : TreatmentContract) (source : String) : Guard := .all [
  c.inCase f.treatment source,
  .check "Behandlungsakte ist mit eigener Kennung genau dieser Behandlung zugeordnet" !f.id.isEmpty]

inductive Medium where
  | paper | electronic | other | unknown | disputed
  deriving Repr

def Medium.permitted : Medium → Guard
  | .paper => fact fileSource "Die Behandlungsakte wird in Papierform geführt" .yes
  | .electronic => fact fileSource "Die Behandlungsakte wird elektronisch geführt" .yes
  | .other => fact fileSource "Eine zulässige Aktenform ist für diese Behandlungsdokumentation festgestellt" .no
  | .unknown => gap fileSource "Aktenform ist festgestellt"
  | .disputed => fact fileSource "Aktenform ist streitig" .disputed

def Medium.isElectronic : Medium → Guard
  | .electronic => fact electronicSource "Die betreffende Akte wird elektronisch geführt" .yes
  | .paper | .other => .bottom
  | .unknown => gap electronicSource "Elektronische Führung dieser Behandlungsakte ist festgestellt"
  | .disputed => fact electronicSource "Elektronische Führung dieser Behandlungsakte ist streitig" .disputed

structure TreatmentFile where
  key : FileKey
  medium : Medium
  documentedCourseInImmediateConnection : Evidence := .unknown
  revisionsSafeguardedElectronically : Evidence := .unknown
  deriving Repr

def TreatmentFile.owed (f : TreatmentFile) (c : TreatmentContract) : Guard :=
  f.key.inCase c fileSource

def TreatmentFile.maintained (f : TreatmentFile) (c : TreatmentContract) : Guard := .all [
  f.owed c, f.medium.permitted,
  fact fileSource "Die Akte wird zum Zweck der Dokumentation in unmittelbarem zeitlichen Zusammenhang mit der Behandlung geführt"
    f.documentedCourseInImmediateConnection]

def TreatmentFile.electronicSafeguards (f : TreatmentFile) (c : TreatmentContract) : Guard := .all [
  f.key.inCase c electronicSource, f.medium.isElectronic,
  fact electronicSource "Das eingesetzte elektronische Verfahren hält Ursprungsinhalt und Änderungszeit erkennbar"
    f.revisionsSafeguardedElectronically]

inductive EntryKind where
  | history | diagnosis | examination | examinationResult | finding | therapy | therapyEffect
  | intervention | interventionEffect | consent | disclosure | medicalLetter | otherTreatmentCircumstance
  deriving BEq, Repr

structure EntryKey where
  file : FileKey
  position : MeasureRef
  id : String
  kind : EntryKind
  deriving BEq, Repr

def EntryKey.inCase (e : EntryKey) (f : TreatmentFile) (c : TreatmentContract) (source : String) : Guard := .all [
  f.key.inCase c source, e.position.identified c source,
  .check "Der Eintrag ist für genau die richtige Behandlungsakte bezeichnet" (e.file == f.key && !e.id.isEmpty)]

structure EntryReview where
  key : EntryKey
  underlyingEvent : TreatmentEvent
  clinicallyMaterialForPresentOrFutureTreatment : Evidence := .unknown
  document : TreatmentEvent
  documentAttributableToProvider : Evidence := .unknown
  correctlyRecordsThisItem : Evidence := .unknown
  immediateConnectionEstablished : Evidence := .unknown
  deriving Repr

def EntryReview.source (e : EntryReview) : String :=
  if e.key.kind == .medicalLetter then letterSource else contentSource

def EntryReview.owed (e : EntryReview) (f : TreatmentFile) (c : TreatmentContract) : Guard :=
  let src := e.source
  .all [e.key.inCase f c src,
    e.underlyingEvent.by c.ref src "Zu dokumentierender Behandlungsvorgang oder Arztbrief ist belegt"
      e.key.position.measure e.underlyingEvent.actor e.underlyingEvent.recipient c.asOf,
    (match e.key.kind with
     | .medicalLetter | .history | .disclosure | .consent => .top
     | _ => c.duringContract e.underlyingEvent.event.time src),
    if e.key.kind == .medicalLetter then .top
    else fact contentSource "Der konkrete Umstand ist aus fachlicher Sicht für die derzeitige oder künftige Behandlung wesentlich"
      e.clinicallyMaterialForPresentOrFutureTreatment]

def EntryReview.documented (e : EntryReview) (f : TreatmentFile) (c : TreatmentContract) : Guard := .all [
  e.owed f c, f.medium.permitted,
  e.document.by c.ref e.source "Der konkrete Akteneintrag ist dokumentiert"
    e.key.id e.document.actor c.ref.provider c.asOf,
  c.duringContract e.document.event.time e.source,
  fact e.source "Der dokumentierende Vorgang ist dem Behandelnden zuzurechnen" e.documentAttributableToProvider,
  fact e.source "Eintragung erfasst genau den beurteilten Behandlungsvorgang oder Brief"
    e.correctlyRecordsThisItem,
  (match e.underlyingEvent.event.time,e.document.event.time with
   | some performed,some written =>
     .check "Dokumentationsvorgang liegt bei oder nach dem eingetragenen Bezugsvorgang" (performed ≤ written)
   | _,_ => gap fileSource "Der Bezugsvorgang und der Zeitpunkt der Eintragung sind ermittelt"),
  fact fileSource "Die einzelne Eintragung steht zeitlich in unmittelbarem Zusammenhang mit dem Bezugsvorgang"
    e.immediateConnectionEstablished]

structure Revision where
  key : EntryKey
  original : TreatmentEvent
  amendment : TreatmentEvent
  originalContentStillRecognizable : Evidence := .unknown
  actualAmendmentTimeStillRecognizable : Evidence := .unknown
  amendmentAttributableToProvider : Evidence := .unknown
  deriving Repr

def Revision.permitted (r : Revision) (f : TreatmentFile) (c : TreatmentContract) : Guard := .all [
  r.key.inCase f c revisionSource, f.medium.permitted,
  .check "Ursprung und Änderung sind als zwei Vorgänge bezeichnet" (r.original.id != r.amendment.id),
  r.original.by c.ref revisionSource "Ursprüngliche Eintragung ist zugeordnet"
    r.key.id r.original.actor c.ref.provider c.asOf,
  r.amendment.by c.ref revisionSource "Änderung ist genau dieser Eintragung zugeordnet"
    r.key.id r.amendment.actor c.ref.provider c.asOf,
  before revisionSource "Änderung folgt der ursprünglichen Eintragung" r.original.event.time r.amendment.event.time,
  fact revisionSource "Ursprünglicher Inhalt bleibt neben der Änderung erkennbar" r.originalContentStillRecognizable,
  fact revisionSource "Tatsächlicher Zeitpunkt der Änderung bleibt erkennbar" r.actualAmendmentTimeStillRecognizable,
  fact revisionSource "Die Änderung ist dem Behandelnden zuzurechnen" r.amendmentAttributableToProvider]

inductive RetentionPeriod where
  | statutoryDefault (noOtherPrescribedPeriodApplies : Evidence)
  | anotherRule (provision : String) (firstTimeAfterRequiredRetention : Moment)
      (appliesAndDeterminesThisEnd : Evidence)
  | unknown | disputed
  deriving Repr

structure Retention where
  file : FileKey
  completion : Observation
  courseActuallyCompletedAtThatTime : Evidence := .unknown
  period : RetentionPeriod
  deriving Repr

def Retention.completed (r : Retention) (f : TreatmentFile) (c : TreatmentContract) : Guard := .all [
  f.key.inCase c retentionSource,
  .check "Abschluss und Aufbewahrungsbefund betreffen dieselbe Behandlungsakte" (r.file == f.key),
  fact retentionSource "Die bezeichnete Behandlung wurde zu diesem Zeitpunkt abgeschlossen"
    r.courseActuallyCompletedAtThatTime,
  (match r.completion with
   | .occurred time =>
     match time.tick?,c.conclusion.time with
     | some finished,some opened =>
       .check "Abschluss der Behandlung liegt zwischen Vertragsschluss und Bewertung" (opened ≤ finished && finished ≤ c.asOf)
     | _,_ => gap retentionSource "Abschluss ist der maßgeblichen Behandlung zeitlich zugeordnet"
   | .absent => fact retentionSource "Abschluss der Behandlung ist eingetreten" .no
   | .unknown => gap retentionSource "Abschluss der Behandlung ist bekannt"
   | .disputed => fact retentionSource "Abschluss der Behandlung ist streitig" .disputed)]

def Retention.firstAfter (r : Retention) (f : TreatmentFile) (c : TreatmentContract) : Option Moment := do
  if !(r.completed f c).established then none
  else
    let finished ← r.completion.when?
    match r.period with
    | .statutoryDefault .yes =>
      let endOfPeriod ← (Deadlines.periodEnd finished.day .event (.years 10)).toOption
      some ⟨endOfPeriod.lastDay.addDays 1,0⟩
    | .anotherRule provision endpoint .yes =>
      if !provision.isEmpty && finished.noLaterThan endpoint && !endpoint.noLaterThan finished then some endpoint
      else none
    | _ => none

def Retention.requiredAt (r : Retention) (f : TreatmentFile) (c : TreatmentContract) (t : Moment) : Guard := .all [
  r.completed f c,
  (match t.tick?,r.completion.when?.bind Moment.tick? with
   | some atTime,some finished =>
     .check "Geprüfte Aufbewahrung liegt seit Behandlungsabschluss bis zur Bewertung" (finished ≤ atTime && atTime ≤ c.asOf)
   | _,_ => gap retentionSource "Aufbewahrungszeitpunkt ist bestimmt"),
  (match r.firstAfter f c with
   | some endpoint => .check "Zeitpunkt liegt innerhalb der für diese Akte maßgeblichen Aufbewahrungsfrist"
       (t.noLaterThan endpoint && !endpoint.noLaterThan t)
   | none =>
     match r.period with
     | .disputed => fact retentionSource "Maßgebliche Aufbewahrungsfrist ist streitig" .disputed
     | _ => gap retentionSource "Gesetzliche Aufbewahrungsfrist und einschlägige anderweitige Vorschrift sind geprüft")]

structure RecordLoss where
  file : FileKey
  atTime : Moment
  occurrence : TreatmentEvent
  fileNoLongerPreserved : Evidence := .unknown
  deriving Repr

def RecordLoss.breachesRetention (l : RecordLoss) (r : Retention) (f : TreatmentFile) (c : TreatmentContract) : Guard :=
  .all [
    .check "Es geht um den Verlust genau dieser Behandlungsakte" (l.file == f.key),
    l.occurrence.by c.ref retentionSource "Verlust oder Vernichtung dieser Akte ist dokumentiert"
      f.key.id l.occurrence.actor c.ref.provider c.asOf,
    (match l.atTime.tick?,l.occurrence.event.time with
     | some a,some b =>
       if a == b then r.requiredAt f c l.atTime
       else fact retentionSource "Die Angaben zum Zeitpunkt des Verlusts derselben Akte widersprechen einander" .disputed
     | _,_ => gap retentionSource "Aktenverlust und Aufbewahrungsbefund sind zeitlich zugeordnet"),
    fact retentionSource "Die Akte ist in diesem Zeitpunkt nicht mehr aufbewahrt" l.fileNoLongerPreserved]

namespace Examples

open TreatmentContracts.Examples (ref measure)

def file : TreatmentFile := ⟨⟨ref,"Akte B-64"⟩,.electronic,.yes,.yes⟩
def date (year : Int) (month : Month.Ordinal) (day : Day.Ordinal) : Moment :=
  ⟨PlainDate.ofYearMonthDayClip year month day,0⟩
def tick (m : Moment) : Tick := m.tick?.getD 0
def contract : TreatmentContract := ⟨ref,tick (date 2041 1 3),.known (tick (date 2028 1 1)),.yes,.yes,.yes⟩
def entry : EntryKey := ⟨file.key,measure,"E-31",.interventionEffect⟩
def event : TreatmentEvent :=
  ⟨ref,"T-11",measure.measure,"Dr. Landa",ref.patient,.known (tick (date 2029 5 10))⟩
def written : TreatmentEvent := ⟨ref,"D-11",entry.id,"Dr. Landa",ref.provider,.known (tick (date 2029 5 10))⟩
def recordedEntry : EntryReview := ⟨entry,event,.yes,written,.yes,.yes,.yes⟩
def letter : EntryReview := {recordedEntry with key.kind := .medicalLetter, clinicallyMaterialForPresentOrFutureTreatment := .no}
def laterEntry : EntryReview := {recordedEntry with immediateConnectionEstablished := .no}
def precontractEntry : EntryReview := {recordedEntry with
  underlyingEvent.event := .known (tick (date 2027 9 1))
  document.event := .known (tick (date 2027 9 1))}
def corrected : Revision :=
  ⟨entry,written,⟨ref,"Ä-12",entry.id,"Dr. Landa",ref.provider,.known (tick (date 2029 6 1))⟩,.yes,.yes,.yes⟩
def retention : Retention := ⟨file.key,.occurred (date 2030 7 18),.yes,.statutoryDefault .yes⟩
def otherRetention : Retention := {retention with
  period := .anotherRule "Bezeichnete abweichende Fachvorschrift" (date 2035 1 20) .yes}
def earlyLoss : RecordLoss := ⟨file.key,date 2036 1 1,
  ⟨ref,"L-45",file.key.id,"Archivdienst",ref.provider,.known (tick (date 2036 1 1))⟩,.yes⟩

theorem paper_electronic_and_immediate_documentation_are_separate_prerequisites :
    (file.maintained contract).established = true ∧
      (({file with medium := .paper}).maintained contract).established = true ∧
      (({file with medium := .other}).maintained contract).established false = true ∧
      (recordedEntry.documented file contract).established = true ∧
      (precontractEntry.documented file contract).established false = true ∧
      (laterEntry.documented file contract).established false = true ∧
      (letter.documented file contract).established = true := by decide

theorem revisions_keep_both_the_original_and_the_actual_time_and_electronic_safeguards_are_separate :
    (corrected.permitted file contract).established = true ∧
      (({corrected with originalContentStillRecognizable := .no}).permitted file contract).established false = true ∧
      (({corrected with actualAmendmentTimeStillRecognizable := .no}).permitted file contract).established false = true ∧
      (file.electronicSafeguards contract).established = true ∧
      (({file with revisionsSafeguardedElectronically := .no}).electronicSafeguards contract).established false = true := by decide

theorem ten_calendar_years_run_from_completion_and_a_separate_legal_rule_can_displace_them :
    (retention.requiredAt file contract (date 2040 7 18)).established = true ∧
      (retention.requiredAt file contract (date 2040 7 19)).established false = true ∧
      (otherRetention.requiredAt file contract (date 2036 1 1)).established false = true ∧
      (earlyLoss.breachesRetention retention file contract).established = true ∧
      (earlyLoss.breachesRetention otherRetention file contract).established false = true ∧
      (({earlyLoss with atTime := date 2040 7 19}).breachesRetention retention file contract).established false = false ∧
      (({retention with period := .unknown}).requiredAt file contract (date 2036 1 1)).established = false := by decide

private def documentCase (id title : String) (f : TreatmentFile) (e : EntryReview) : PackageCase :=
  caseFor id title contract [
    finding ref "document-file-owed" [fileSource] "Behandlungsakte zur zeitnahen Dokumentation geschuldet" (f.owed contract),
    finding ref "document-file-maintained" [fileSource] "Behandlungsakte in zulässiger Form und zeitlichem Zusammenhang geführt"
      (f.maintained contract),
    finding ref "document-content-owed" [e.source] "Konkreter Vorgang oder Arztbrief muss aufgenommen werden" (e.owed f contract),
    finding ref "document-content-recorded" [e.source,fileSource] "Konkreter Vorgang oder Arztbrief rechtzeitig aufgenommen"
      (e.documented f contract)]

private def revisionCase (id title : String) (f : TreatmentFile) (r : Revision) : PackageCase :=
  caseFor id title contract [
    finding ref "document-correction-preserves-history" [revisionSource] "Änderung wahrt Ursprungsinhalt und Änderungszeit"
      (r.permitted f contract),
    finding ref "document-electronic-safeguards" [electronicSource] "Elektronische Aktenführung sichert Ursprungsinhalt und Änderungszeit"
      (f.electronicSafeguards contract)]

private def retentionCase (id title : String) (r : Retention) (atTime : Moment) : PackageCase :=
  caseFor id title contract [
    finding ref "document-retention-owed" [retentionSource] "Behandlungsakte ist zu diesem Zeitpunkt aufzubewahren"
      (r.requiredAt file contract atTime),
    finding ref "document-retention-lost" [retentionSource] "Verlust der Akte während der maßgeblichen Aufbewahrungszeit"
      (earlyLoss.breachesRetention r file contract)]

def cases : List PackageCase := [
  documentCase "TF-AKTE" "Zeitnahe elektronische Dokumentation einer fachlich wesentlichen Wirkung" file recordedEntry,
  documentCase "TF-PAPIER" "Die Behandlungsakte wird in Papierform geführt" {file with medium := .paper} recordedEntry,
  documentCase "TF-SPAETER-EINTRAG" "Eintragung ohne unmittelbaren zeitlichen Zusammenhang" file laterEntry,
  documentCase "TF-VOR-VERTRAG" "Durchführung und Eintragung liegen vor dem betreffenden Behandlungsvertrag" file
    precontractEntry,
  documentCase "TF-ARZTBRIEF" "Der konkrete Arztbrief ist in die Behandlungsakte aufgenommen" file letter,
  revisionCase "TF-NACHTRAG" "Ursprungsinhalt und Zeitpunkt bleiben bei der Änderung der elektronischen Akte erkennbar" file corrected,
  revisionCase "TF-URSPRUNG-UEBERSCHRIEBEN" "Der frühere Inhalt einer geänderten Eintragung ist nicht mehr erkennbar"
    {file with revisionsSafeguardedElectronically := .no}
    {corrected with originalContentStillRecognizable := .no},
  revisionCase "TF-AENDERUNGSZEIT-FEHLT" "Zeitliche Nachvollziehbarkeit der elektronischen Änderung fehlt"
    {file with revisionsSafeguardedElectronically := .no} {corrected with actualAmendmentTimeStillRecognizable := .no},
  retentionCase "TF-ZEHN-JAHRE" "Letzter Tag der gesetzlichen Zehnjahresfrist" retention (date 2040 7 18),
  retentionCase "TF-ABLAUF" "Der Zeitpunkt liegt jenseits der Zehnjahresfrist" retention (date 2040 7 19),
  retentionCase "TF-FACHVORSCHRIFT" "Eine anderweitige Vorschrift bestimmt für diese Akte eine andere Frist"
    otherRetention (date 2036 1 1)]

end Examples

def package : Package := ⟨"treatment-documentation","Behandlungsakte und Aufbewahrung nach § 630f BGB",Examples.cases⟩

end GermanLegalLean.BGB.TreatmentDocumentation
