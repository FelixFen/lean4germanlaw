import GermanLegalLean.Statutes.BGB.HandwrittenTestament
import GermanLegalLean.Statutes.BGB.PerformanceBreach

namespace GermanLegalLean.BGB.TestamentCustodyAndReturn

open PerformanceBreach (Occurrence)
open TestamentaryDesignations (Will)

abbrev depositSource := "bgb.2248.1.holographic-testament-taken-into-special-official-custody-on-request"
abbrev revocationSource := "bgb.2256.1.1.return-of-notarial-or-mayoral-testament-deemed-revocation"
abbrev adviceSource := "bgb.2256.1.2.notice-note-on-document-and-record-of-return-consequences"
abbrev requestSource := "bgb.2256.2.1.testator-may-demand-return-at-any-time"
abbrev personalSource := "bgb.2256.2.2.testament-may-only-be-handed-back-to-testator-personally"
abbrev appliesToHolographicSource := "bgb.2256.3.1.holographic-testament-deposited-under-2248-has-same-return-rules"
abbrev noRevocationSource := "bgb.2256.3.2.return-of-2248-testament-leaves-effectiveness-unaffected"

private def fact (source label : String) (e : Evidence) : Guard := .fact label e [source]
private def gap (source label : String) : Guard := fact source label .unknown
private def emit (id subject outcome : String) (sources : List String) (g : Guard) (when : Tick) : Branch String :=
  ⟨id,sources,subject,outcome,g,if g.established then some when else none⟩

private def distinctOccurrences (first second : Occurrence) (source : String) : Guard :=
  if first.name == second.name && first.established == .yes && second.established == .yes then
    fact source "Dieselbe Ereigniskennung bezeichnet zwei als eigenständig festgestellte Vorgänge" .disputed
  else .check "Die voneinander zu unterscheidenden Vorgänge tragen getrennte Kennungen" (first.name != second.name)

structure FilingRequest where
  caseId : String
  will : String
  applicant : String
  court : String
  requested : Occurrence
  courtOfSpecialOfficialCustody : Evidence := .unknown
  actIsEffectiveRequestForThisTestament : Evidence := .unknown
  deriving Repr

def FilingRequest.owed (r : FilingRequest) (f : HandwrittenTestament.Review) : Guard :=
  let w := f.will
  .all [f.formSatisfied,
    .check "Das Verwahrungsverlangen betrifft die eigene konkrete Erklärung und das bezeichnete Gericht"
      (r.caseId == w.review.caseId && r.will == w.id && r.applicant == w.testator &&
        !r.court.isEmpty && !r.requested.name.isEmpty),
    r.requested.observed w.review.asOf "Der Erblasser hat die besondere amtliche Verwahrung verlangt" [depositSource],
    (match w.executed.time with
     | some t => .check "Das Verwahrungsverlangen bezieht sich auf ein bereits errichtetes Testament" (t ≤ r.requested.atTime)
     | none => gap depositSource "Errichtung und Verwahrungsverlangen sind zeitlich zugeordnet"),
    fact depositSource "Das bezeichnete Gericht kann die besondere amtliche Verwahrung übernehmen"
      r.courtOfSpecialOfficialCustody,
    fact depositSource "Das belegte Verlangen ist auf besondere amtliche Verwahrung der konkreten Erklärung gerichtet"
      r.actIsEffectiveRequestForThisTestament]

inductive SourceForm where
  | notarial | mayorEmergency | holographic | witnesses | maritime | unknown | disputed
  deriving BEq, Repr

inductive CustodyBasis where
  | specialUnder2248 | otherOfficialCustody | privateKeeping | unknown | disputed
  deriving BEq, Repr

structure IntakeLink where
  request : Occurrence
  thisRequestPromptedThisIntake : Evidence := .unknown
  deriving Repr

structure Storage where
  will : Will
  original : String
  authority : String
  establishedForm : SourceForm
  basis : CustodyBasis
  admitted : Occurrence
  documentIsTheOriginalOfThisForm : Evidence := .unknown
  custodyCourtAndJudicialIntakeAreLegallyVerified : Evidence := .unknown
  intakeLink : Option IntakeLink := none
  deriving Repr

def Storage.bound (s : Storage) (source : String) : Guard := .all [s.will.guard [source],
  .check "Urschrift, gerichtliche Verwahrstelle und deren Aufnahmevorgang sind bezeichnet"
    (!s.original.isEmpty && !s.authority.isEmpty && !s.admitted.name.isEmpty),
  s.admitted.observed s.will.review.asOf "Die konkrete Urkunde wurde zur Verwahrung angenommen" [source],
  (match s.will.executed.time with
   | some t => .check "Aufnahme der Urkunde erfolgte beim oder nach der Errichtung" (t ≤ s.admitted.atTime)
   | none => gap source "Errichtung und Aufnahme der Urkunde sind zeitlich zugeordnet"),
  fact source "Es ist gerade die Urschrift des bezeichneten Testaments in seiner festgestellten Errichtungsform"
    s.documentIsTheOriginalOfThisForm,
  fact source "Gerichtliche Zuständigkeit und wirksame Aufnahme in Verwahrung sind für den bezeichneten Vorgang belegt"
    s.custodyCourtAndJudicialIntakeAreLegallyVerified]

def Storage.official (s : Storage) (source : String) : Guard := .all [s.bound source,
  match s.basis with
  | .specialUnder2248 | .otherOfficialCustody => .top
  | .privateKeeping => .bottom
  | .unknown => gap source "Amtliche Verwahrung der bezeichneten Urkunde ist eingeordnet"
  | .disputed => fact source "Amtliche Verwahrung der bezeichneten Urkunde ist streitig" .disputed]

def Storage.formConsistent (s : Storage) (source : String) : Guard :=
  match s.establishedForm,s.basis with
  | .disputed,_ | _,.disputed => fact source "Errichtungsform oder rechtlicher Verwahrgrund derselben Urkunde ist streitig" .disputed
  | .unknown,_ | _,.unknown => gap source "Errichtungsform und rechtlicher Verwahrgrund derselben Urkunde sind bestimmt"
  | .holographic,.specialUnder2248 => .top
  | _,.specialUnder2248 =>
    fact source "Festgestellte Errichtungsform widerspricht der besonders für eigenhändige Testamente bezeichneten Verwahrung nach § 2248" .disputed
  | _,_ => .top

def Storage.specialHolographic (s : Storage) : Guard := .all [s.official appliesToHolographicSource,
  s.formConsistent appliesToHolographicSource,
  .check "Amtliche Verwahrung wurde gerade nach § 2248 für eine eigenhändige Errichtung begründet"
    (s.basis == .specialUnder2248)]

def Storage.revocableByReturnForm (s : Storage) : Guard := .all [s.official revocationSource,
  s.formConsistent revocationSource,
  match s.establishedForm with
  | .notarial | .mayorEmergency => .top
  | .unknown => gap revocationSource "Notarielle oder bürgermeisterliche Errichtungsform der zurückgegebenen Urkunde ist geprüft"
  | .disputed => fact revocationSource "Rechtliche Form der zurückgegebenen Urkunde ist streitig" .disputed
  | _ => .bottom]

def Storage.returnRulesApply (s : Storage) : Guard := .any [s.specialHolographic,s.revocableByReturnForm]

def Storage.intakeConnectedTo (s : Storage) (r : FilingRequest) : Guard :=
  match s.intakeLink with
  | none => gap depositSource "Die Aufnahme ist anhand der Akte einem konkreten Verwahrungsverlangen zugeordnet"
  | some link =>
    if link.request.name != r.requested.name then
      gap depositSource "Die ausdrücklich verknüpfte Aufnahme betrifft ein anderes Verlangen. Ein Nachweis für dieses Verlangen fehlt."
    else if link.request.atTime != r.requested.atTime && link.request.established == .yes &&
        r.requested.established == .yes then
      fact depositSource "Zum selben Aufnahmeantrag sind unterschiedliche Zeiten belegt" .disputed
    else .all [link.request.observed s.will.review.asOf "Genau dieses im Verwahrvorgang dokumentierte Verlangen" [depositSource],
      .check "Die im Aufnahmevorgang bezeichnete Zeit stimmt mit dem Verlangen überein" (link.request.atTime == r.requested.atTime),
      fact depositSource "Diese amtliche Aufnahme wurde aufgrund des verknüpften Verlangens durchgeführt"
        link.thisRequestPromptedThisIntake]

def FilingRequest.completed (r : FilingRequest) (f : HandwrittenTestament.Review) (s : Storage) : Guard :=
  let w := f.will
  .all [r.owed f,s.specialHolographic,
    .check "Das zur besonderen amtlichen Verwahrung angenommene Original gehört zu derselben Akte und demselben Verlangen"
      (s.will.id == r.will && s.will.testator == w.testator && s.will.review.caseId == r.caseId &&
        s.will.executed.time == w.executed.time && s.authority == r.court &&
        r.requested.atTime ≤ s.admitted.atTime && s.admitted.atTime ≤ w.review.asOf),
    distinctOccurrences r.requested s.admitted depositSource,
    s.intakeConnectedTo r]

def FilingRequest.findings (r : FilingRequest) (f : HandwrittenTestament.Review)
    (storage : Option Storage := none) : List (Branch String) := [
  emit "2248-special-official-custody-owed-for-the-identified-holographic-testament" r.will
    "Auf das festgestellte Verlangen ist die eigenhändige Erklärung in besondere amtliche Verwahrung zu nehmen."
    [depositSource] (r.owed f) r.requested.atTime,
  emit "2248-the-specific-holographic-testament-was-taken-into-official-custody" r.will
    "Die genau bezeichnete Urschrift wurde aufgrund dieses Verlangens in besondere amtliche Verwahrung genommen."
    [depositSource] (match storage with
     | some s => r.completed f s
     | none => gap depositSource "Die tatsächliche Aufnahme dieser Urkunde in besondere amtliche Verwahrung ist belegt")
    (storage.map (·.admitted.atTime) |>.getD r.requested.atTime)]

structure ReturnRight where
  caseId : String
  original : String
  testator : String
  court : String
  atTime : Tick
  ongoingOfficialCustody : Evidence := .unknown
  deriving Repr

def ReturnRight.holds (r : ReturnRight) (s : Storage) : Guard := .all [s.returnRulesApply,
  .check "Rückgaberecht betrifft denselben Erblasser, dieselbe verwahrende Stelle und genau die verwahrte Urschrift"
    (r.caseId == s.will.review.caseId && r.original == s.original && r.testator == s.will.testator &&
      r.court == s.authority),
  .check "Geprüfter Zeitpunkt liegt zwischen Verwahrbeginn und Bewertungsstand"
    (s.admitted.atTime ≤ r.atTime && r.atTime ≤ s.will.review.asOf),
  fact requestSource "Die amtliche Verwahrung der konkret bezeichneten Urkunde dauert im beurteilten Zeitpunkt noch an"
    r.ongoingOfficialCustody]

def ReturnRight.finding (r : ReturnRight) (s : Storage) : Branch String :=
  emit "2256-testator-may-demand-release-of-the-original-in-official-custody" r.original
    "Die Erblasserin oder der Erblasser kann im beurteilten Zeitpunkt die Rückgabe der verwahrten Urkunde verlangen."
    [requestSource] (r.holds s) r.atTime

structure ReturnRequest where
  caseId : String
  original : String
  fromTestator : String
  court : String
  received : Occurrence
  officialCustodyContinuedAtRequest : Evidence := .unknown
  requestLegallyMadeForTheStoredOriginal : Evidence := .unknown
  deriving Repr

def ReturnRequest.rightAtRequestTime (r : ReturnRequest) : ReturnRight :=
  ⟨r.caseId,r.original,r.fromTestator,r.court,r.received.atTime,r.officialCustodyContinuedAtRequest⟩

def ReturnRequest.mayDemand (r : ReturnRequest) (s : Storage) : Guard := r.rightAtRequestTime.holds s

def ReturnRequest.exercised (r : ReturnRequest) (s : Storage) : Guard := .all [r.mayDemand s,
  .check "Eingang des Rückgabeverlangens ist als eigener Vorgang bezeichnet" !r.received.name.isEmpty,
  distinctOccurrences s.admitted r.received requestSource,
  r.received.observed s.will.review.asOf "Das konkrete Rückgabeverlangen ist eingegangen" [requestSource],
  fact requestSource "Dieses Rückgabeverlangen ist für genau das verwahrte Testament rechtlich wirksam"
    r.requestLegallyMadeForTheStoredOriginal]

def ReturnRequest.finding (r : ReturnRequest) (s : Storage) : Branch String :=
  r.rightAtRequestTime.finding s

def ReturnRequest.exerciseFinding (r : ReturnRequest) (s : Storage) : Branch String :=
  emit "2256-testator-has-exercised-the-right-to-claim-return" r.original
    "Das konkrete wirksame Rückgabeverlangen ist nachweislich ausgeübt."
    [requestSource] (r.exercised s) r.received.atTime

inductive Recipient where
  | testatorPersonally (who : String) (proved : Evidence)
  | otherPerson (who : String)
  | unknown | disputed
  deriving Repr

structure ActualReturn where
  caseId : String
  original : String
  authority : String
  recipient : Recipient
  handedBack : Occurrence
  officialCustodyImmediatelyBeforeReturn : Evidence := .unknown
  lawfulEffectiveReturnOfTheStoredOriginal : Evidence := .unknown
  deriving Repr

def ActualReturn.identified (r : ActualReturn) (s : Storage) (source : String) : Guard := .all [
  s.official source,
  .check "Herausgabe betrifft dieselbe in diesem Gericht verwahrte Urschrift"
    (r.caseId == s.will.review.caseId && r.original == s.original && r.authority == s.authority &&
      !r.handedBack.name.isEmpty && s.admitted.atTime ≤ r.handedBack.atTime),
  distinctOccurrences s.admitted r.handedBack source,
  r.handedBack.observed s.will.review.asOf "Die konkrete Rückgabe ist tatsächlich vollzogen" [source],
  fact source "Unmittelbar zuvor bestand für dieses Original noch die belegte amtliche Verwahrung"
    r.officialCustodyImmediatelyBeforeReturn]

def ActualReturn.toTestator (r : ActualReturn) (s : Storage) : Guard := .all [r.identified s personalSource,
  match r.recipient with
  | .testatorPersonally who proves => .all [.check "Empfänger ist genau der Erblasser" (who == s.will.testator),
      fact personalSource "Der Erblasser hat diese Urkunde selbst entgegengenommen" proves]
  | .otherPerson _ => .bottom
  | .unknown => gap personalSource "Empfänger und persönliche Entgegennahme der Urkunde sind bestimmt"
  | .disputed => fact personalSource "Identität oder persönliche Entgegennahme dieser Urkunde ist streitig" .disputed]

def ActualReturn.effectiveRelease (r : ActualReturn) (s : Storage) : Guard := .all [
  s.returnRulesApply,r.toTestator s,
  fact personalSource "Die konkrete Rückgabe erfüllt ihre rechtlichen Voraussetzungen für diese Urkunde"
    r.lawfulEffectiveReturnOfTheStoredOriginal]

def ActualReturn.deemedRevocation (r : ActualReturn) (s : Storage) : Guard := .all [
  r.effectiveRelease s,s.revocableByReturnForm]

def ActualReturn.exemptFromRevocationEffect (r : ActualReturn) (s : Storage) : Guard := .all [
  r.effectiveRelease s,s.specialHolographic]

structure ReturnNotice where
  authority : String
  original : String
  event : String
  legalEffectWasExplained : Evidence := .unknown
  noticeWasMarkedOnTheOriginal : Evidence := .unknown
  bothActionsWereEnteredInTheFile : Evidence := .unknown
  deriving Repr

def ActualReturn.adviceOwed (r : ActualReturn) (s : Storage) : Guard :=
  .all [r.toTestator s,s.revocableByReturnForm]

def ReturnNotice.complied (n : ReturnNotice) (r : ActualReturn) (s : Storage) : Guard := .all [
  r.adviceOwed s,.check "Belehrung, Urkunde und Aktenvermerk gehören zum selben Rückgabevorgang"
    (n.authority == s.authority && n.original == s.original && n.event == r.handedBack.name),
  fact adviceSource "Die zurückgebende Stelle hat über die Widerrufsfolge belehrt" n.legalEffectWasExplained,
  fact adviceSource "Die Belehrung ist auf der Urkunde vermerkt" n.noticeWasMarkedOnTheOriginal,
  fact adviceSource "Belehrung und Vermerk sind aktenkundig gemacht" n.bothActionsWereEnteredInTheFile]

def ActualReturn.findings (r : ActualReturn) (s : Storage) (n : Option ReturnNotice := none) : List (Branch String) :=
  let t := r.handedBack.atTime
  [emit "2256-personal-release-rules-extend-to-this-holographic-deposit" s.original
      "Die Rückgaberegeln des § 2256 Absatz 2 erstrecken sich auf die nach § 2248 verwahrte Urschrift."
      [appliesToHolographicSource] s.specialHolographic s.admitted.atTime,
   emit "2256-stored-original-factually-handed-back-personally" s.original
      "Die Erblasserin oder der Erblasser hat die bezeichnete Urkunde persönlich entgegengenommen."
      [] (r.toTestator s) t,
   emit "2256-personal-return-is-verified-under-the-applicable-return-rules" s.original
      "Die tatsächliche persönliche Übergabe erfüllt die persönliche Empfängeranforderung des § 2256 Absatz 2 Satz 2."
      [personalSource] (.all [s.returnRulesApply,r.toTestator s]) t,
   emit "2256-effective-return-of-the-notarial-or-mayoral-original-deemed-revocation" s.original
      "Die wirksame Rückgabe der genau bezeichneten Urschrift gilt als Widerruf dieses Testaments."
      [revocationSource] (r.deemedRevocation s) t,
   emit "2256-return-from-holographic-storage-does-not-alter-effectiveness" s.original
      "Die persönliche Rückgabe aus der besonderen amtlichen Verwahrung nach § 2248 ändert die Wirksamkeit dieses Testaments nicht."
      [noRevocationSource] (r.exemptFromRevocationEffect s) t,
   emit "2256-returning-authority-should-explain-and-document-the-consequence" s.original
      "Die Stelle soll über die Widerrufsfolge belehren, sie auf der Urkunde vermerken und beides aktenkundig machen."
      [adviceSource] (r.adviceOwed s) t,
   emit "2256-consequence-notice-and-its-two-records-are-established" s.original
      "Belehrung, Vermerk auf der Urkunde und ihre Aktenkundigkeit sind belegt."
      [adviceSource] (match n with
       | some proof => proof.complied r s
       | none => gap adviceSource "Die drei dokumentierten Befunde zur Belehrung sind belegt") t]

namespace Examples

open InheritanceAcceptance (Observed)

private def w : Will := ⟨⟨"Verwahrsache A18","Besondere amtliche Verwahrung eines Testaments",900,.yes⟩,
  "Testament 41","Aina Schlee",Observed.at 300⟩
private def form : HandwrittenTestament.Review := ⟨⟨w,.yes,.personal w.testator .yes⟩,
  ⟨w.id,w.testator,300,some 45,⟨.noCoveredCauseAfterReview,.no,.no,.no,.no⟩⟩,
  .yes,.givenAndFamilyName .yes,.yes,⟨.omitted,.no,.unknown,.unknown⟩,⟨.omitted,.no,.unknown,.unknown⟩⟩
private def file : FilingRequest := ⟨w.review.caseId,w.id,w.testator,"Verwahrgericht Eberkau",⟨"Verwahrungsantrag F28",375,.yes⟩,.yes,.yes⟩
private def stored : Storage := ⟨w,"Urschrift 41",file.court,.holographic,.specialUnder2248,
  ⟨"Verwahrung E31",430,.yes⟩,.yes,.yes,some ⟨file.requested,.yes⟩⟩
private def notarial : Storage := {stored with establishedForm := .notarial,basis := .otherOfficialCustody}
private def mayor : Storage := {notarial with establishedForm := .mayorEmergency}
private def claimed : ReturnRequest := ⟨w.review.caseId,stored.original,w.testator,stored.authority,
  ⟨"Rückgabeverlangen B31",640,.yes⟩,.yes,.yes⟩
private def returned : ActualReturn := ⟨w.review.caseId,stored.original,stored.authority,.testatorPersonally w.testator .yes,
  ⟨"Persönliche Rückgabe R49",715,.yes⟩,.yes,.yes⟩
private def explained : ReturnNotice := ⟨stored.authority,stored.original,returned.handedBack.name,.yes,.yes,.yes⟩
private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def showsDispute (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

set_option maxRecDepth 17500
set_option maxHeartbeats 34000000

theorem the_accurate_filing_request_and_actual_official_intake_are_separate :
    (file.owed form).established && (file.completed form stored).established &&
    ({file with requested.established := .no}.owed form).established false &&
    openGuard (file.completed form {stored with custodyCourtAndJudicialIntakeAreLegallyVerified := .unknown}) &&
    (file.completed form {stored with admitted.atTime := 320}).established false &&
    openGuard ({file with requested := ⟨"Früheres, nicht zugeordnetes Verlangen",350,.yes⟩}.completed form stored) &&
    showsDispute ({file with requested.atTime := 350}.completed form stored) := by decide

theorem requesting_return_does_not_establish_personal_return_of_the_original :
    (claimed.mayDemand notarial).established && (claimed.mayDemand mayor).established &&
    (claimed.mayDemand stored).established && (returned.toTestator stored).established &&
    ({claimed with received.established := .no}.mayDemand stored).established &&
    ({claimed with received.established := .no}.exercised stored).established false &&
    ({returned with recipient := .otherPerson "Vertreterin"}.deemedRevocation notarial).established false &&
    openGuard ({returned with handedBack.established := .unknown}.deemedRevocation notarial) &&
    ({returned with original := "Anderes Testament"}.deemedRevocation notarial).established false := by decide

theorem return_of_the_notarial_or_mayoral_will_revokes_but_the_holographic_custody_exception_is_specific :
    (returned.deemedRevocation notarial).established && (returned.deemedRevocation mayor).established &&
    (returned.deemedRevocation stored).established false && (returned.exemptFromRevocationEffect stored).established &&
    (returned.exemptFromRevocationEffect {stored with basis := .otherOfficialCustody}).established false &&
    (returned.toTestator {notarial with establishedForm := .witnesses}).established &&
    (returned.deemedRevocation {notarial with establishedForm := .witnesses}).established false &&
    showsDispute (returned.deemedRevocation {stored with establishedForm := .notarial}) &&
    showsDispute ({returned with handedBack.name := stored.admitted.name}.identified stored personalSource) := by decide

theorem a_missing_notice_does_not_by_itself_refute_the_effective_return :
    (returned.adviceOwed notarial).established && (explained.complied returned notarial).established &&
    ({explained with legalEffectWasExplained := .no}.complied returned notarial).established false &&
    (returned.deemedRevocation notarial).established && (returned.adviceOwed stored).established false := by decide

private def row (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"TCR-" ++ id,description,findings,some w.review.asOf,[],
    ["Geprüft werden Verwahrung oder Rückgabe der bezeichneten Urschrift und die Rechtsfolge dieses Vorgangs."]⟩

def cases : List PackageCase := [
  row "ASK-TO-DEPOSIT" "Die Erblasserin verlangt besondere amtliche Verwahrung des eigenhändigen Testaments."
    (file.findings form),
  row "STORED" "Das bezeichnete Gericht hat die Urschrift auf dieses Verlangen in besondere amtliche Verwahrung genommen."
    (file.findings form (some stored)),
  row "SEPARATE-REQUEST" "Ein anderes Verlangen geht zeitlich voraus. Die Aktenzuordnung der Aufnahme betrifft dieses frühere Verlangen nicht."
    ({file with requested := ⟨"Früheres, nicht zugeordnetes Verlangen",350,.yes⟩}.findings form (some stored)),
  row "NO-DEPOSIT-REQUEST" "Ein Verwahrungsverlangen der Erblasserin ist ausdrücklich nicht erfolgt."
    ({file with requested.established := .no}.findings form),
  row "ASK-TO-RETURN" "Aus amtlicher Verwahrung wird die konkrete notarielle Urkunde zurückverlangt. Eine tatsächliche Rückgabe ist offen."
    [claimed.finding notarial,claimed.exerciseFinding notarial],
  row "RIGHT-WITHOUT-REQUEST" "Die notarielle Urschrift befindet sich weiter in amtlicher Verwahrung. Die Erblasserin hat die mögliche Rückgabe noch nicht verlangt."
    [claimed.finding notarial,({claimed with received.established := .no}.exerciseFinding notarial)],
  row "RETURN-NOTARIAL" "Das verwahrte notarielle Testament wurde der Erblasserin persönlich zurückgegeben."
    (returned.findings notarial (some explained)),
  row "RETURN-MAYORAL" "Das amtlich verwahrte Bürgermeistertestament wurde der Erblasserin persönlich zurückgegeben."
    (returned.findings mayor (some explained)),
  row "RETURN-HOLOGRAPHIC" "Die Erblasserin verlangt und erhält die nach § 2248 hinterlegte eigenhändige Urschrift persönlich zurück."
    (claimed.finding stored :: returned.findings stored),
  row "RETURN-WITNESS-WILL" "Eine in amtlicher Verwahrung liegende Urschrift eines Drei-Zeugen-Testaments wird der Erblasserin tatsächlich persönlich zurückgegeben."
    (returned.findings {notarial with establishedForm := .witnesses}),
  row "INCOMPATIBLE-CUSTODY" "Die für eigenhändige Testamente bezeichnete Verwahrung nach § 2248 widerspricht der behaupteten notariellen Errichtung derselben Urkunde."
    (returned.findings {stored with establishedForm := .notarial}),
  row "ALIASED-INTAKE-RETURN" "Aufnahme und persönliche Rückgabe finden zu verschiedenen Zeitpunkten statt, nutzen aber dieselbe Ereigniskennung."
    ({returned with handedBack.name := stored.admitted.name}.findings stored),
  row "RETURN-TO-REPRESENTATIVE" "Die Urkunde wurde einer Vertreterin übergeben. Die Erblasserin erhielt sie im geprüften Vorgang nicht persönlich."
    ({returned with recipient := .otherPerson "Vertreterin"}.findings notarial),
  row "NOTICE-MISSING" "Die wirksame persönliche Rückgabe ist belegt. Über die Rechtsfolge hat die Stelle nicht belehrt."
    (returned.findings notarial (some {explained with legalEffectWasExplained := .no})),
  row "WRONG-ORIGINAL" "Eine andere Urkunde wurde zurückgegeben. Die bezeichnete Urschrift ist vom Nachweis nicht erfasst."
    ({returned with original := "Eine andere Urkunde"}.findings notarial)]

end Examples

def package : Package :=
  ⟨"testament-custody-and-return","Amtliche Verwahrung und persönliche Rückgabe nach §§ 2248 und 2256 BGB",Examples.cases⟩

end GermanLegalLean.BGB.TestamentCustodyAndReturn
