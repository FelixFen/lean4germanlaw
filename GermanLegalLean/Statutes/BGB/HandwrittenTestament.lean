import GermanLegalLean.Statutes.BGB.TestamentaryCapacity
import GermanLegalLean.Statutes.BGB.Deadlines

namespace GermanLegalLean.BGB.HandwrittenTestament

open TestamentaryCapacity (Assessment)
open TestamentaryDesignations (Will)

abbrev handwritingSource := "bgb.2247.1.1.holographic-text-and-testators-signature"
abbrev detailsSource := "bgb.2247.2.1.date-and-place-should-be-stated"
abbrev signatureSource := "bgb.2247.3.1.signature-should-use-given-and-family-name"
abbrev otherSignatureSource := "bgb.2247.3.2.other-signature-suffices-if-authorship-and-seriousness-established"
abbrev minorSource := "bgb.2247.4.1.minor-cannot-make-holographic-testament"
abbrev readingSource := "bgb.2247.4.1.person-unable-to-read-cannot-make-holographic-testament"
abbrev dateSource := "bgb.2247.5.1.missing-date-causing-doubts-needs-other-findings"
abbrev placeSource := "bgb.2247.5.2.missing-place-causing-doubts-needs-other-findings"

private def fact (source label : String) (e : Evidence) : Guard := .fact label e [source]
private def gap (source label : String) : Guard := fact source label .unknown

private def emit (id subject outcome : String) (sources : List String) (g : Guard) (t : Option Tick) : Branch String :=
  ⟨id,sources,subject,outcome,g,if g.established then t else none⟩

inductive Signature where
  | givenAndFamilyName (actuallySignedByTestatorOnThisDeclaration : Evidence)
  | other (actuallySignedByTestatorOnThisDeclaration : Evidence) (authorshipCanBeDetermined : Evidence)
      (seriousnessCanBeDetermined : Evidence)
  | absent | unknown | disputed
  deriving Repr

def Signature.usual : Signature → Guard
  | .givenAndFamilyName signed => fact signatureSource "Der Erblasser unterzeichnete die Erklärung eigenhändig mit Vor- und Familiennamen" signed
  | .other _ _ _ | .absent => .bottom
  | .unknown => gap signatureSource "Eine Unterschrift mit Vor- und Familiennamen unter genau dieser Erklärung ist geprüft"
  | .disputed => fact signatureSource "Art oder Zugehörigkeit der Unterschrift ist streitig" .disputed

def Signature.otherSuffices : Signature → Guard
  | .other signed author serious => .all [
      fact otherSignatureSource "Die andere Unterzeichnung stammt vom Erblasser und schließt seine konkrete Erklärung ab" signed,
      fact otherSignatureSource "Diese Unterzeichnung reicht zur Feststellung der Urheberschaft des Erblassers aus" author,
      fact otherSignatureSource "Diese Unterzeichnung reicht zur Feststellung der Ernstlichkeit seiner Erklärung aus" serious]
  | .givenAndFamilyName _ | .absent => .bottom
  | .unknown => gap otherSignatureSource "Eine andere rechtlich ausreichende Unterzeichnung ist geprüft"
  | .disputed => fact otherSignatureSource "Rechtliche Eignung der anderen Unterzeichnung ist streitig" .disputed

def Signature.suffices (s : Signature) : Guard := .any [s.usual,s.otherSuffices]

inductive Entry (α : Type) where
  | complete (data : α)
  | incomplete (recordedDetail : String)
  | omitted | unknown | disputed
  deriving Repr

structure Detail (α : Type) where
  entry : Entry α := .unknown
  doubtsAreDueToTheOmission : Evidence := .unknown
  necessaryFactsCanBeEstablishedOtherwise : Evidence := .unknown
  partialEntrySufficesForThisValidityQuestion : Evidence := .unknown
  deriving Repr

def Detail.recorded (d : Detail α) (label : String) (hasValue : α → Bool) : Guard :=
  match d.entry with
  | .complete present => .check (label ++ " ist vollständig in der Erklärung angegeben") (hasValue present)
  | .incomplete _ | .omitted => .bottom
  | .unknown => gap detailsSource (label ++ " ist in der Erklärung angegeben")
  | .disputed => fact detailsSource (label ++ " in der Erklärung ist streitig") .disputed

def Detail.requiresOtherFindings (d : Detail α) (source label : String) : Guard :=
  match d.entry with
  | .omitted => fact source (label ++ " fehlt und gerade daraus ergeben sich Zweifel an der Gültigkeit")
      d.doubtsAreDueToTheOmission
  | .complete _ => .bottom
  | .incomplete _ => gap source (label ++ " ist nur teilweise angegeben. Die Wirkung ist gesondert zu beurteilen")
  | .unknown => gap source (label ++ " und etwaige Zweifel wegen einer fehlenden Angabe sind geprüft")
  | .disputed => fact source (label ++ " und die rechtliche Bedeutung der Dokumentation sind streitig") .disputed

def Detail.permitsValidity (d : Detail α) (source label : String) (hasValue : α → Bool) : Guard :=
  match d.entry with
  | .complete data => .check (label ++ " ist mit den erforderlichen Angaben bezeichnet") (hasValue data)
  | .omitted => .any [
      .deny (d.requiresOtherFindings source label),
      fact source ("Die notwendigen Feststellungen zu " ++ label ++ " lassen sich anderweitig treffen")
        d.necessaryFactsCanBeEstablishedOtherwise]
  | .incomplete data => .all [
      .check (label ++ " enthält eine konkret festgestellte Angabe") !data.isEmpty,
      fact source ("Für " ++ label ++ " ist die rechtliche Auswirkung der unvollständigen Angabe geprüft")
        d.partialEntrySufficesForThisValidityQuestion]
  | .unknown => gap source (label ++ " und seine Bedeutung für die Gültigkeit sind festgestellt")
  | .disputed => fact source (label ++ " und seine Bedeutung für die Gültigkeit sind streitig") .disputed

structure Review where
  declaration : TestamentaryDesignations.Execution.Facts
  capacity : Assessment
  wholeDeclarationWrittenByTestatorByHand : Evidence := .unknown
  signature : Signature := .unknown
  canReadWrittenMatterAtExecution : Evidence := .unknown
  date : Detail Deadlines.Date := {}
  place : Detail String := {}
  deriving Repr

def Review.will (r : Review) : Will := r.declaration.will

def Review.handwritten (r : Review) : Guard := .all [r.declaration.personal,
  fact handwritingSource "Der Erblasser hat die konkrete letztwillige Erklärung vollständig eigenhändig niedergeschrieben"
    r.wholeDeclarationWrittenByTestatorByHand]

def Review.bodyAndSignature (r : Review) : Guard := .all [r.handwritten,r.signature.suffices]

def Review.minorExcluded (r : Review) : Guard := r.capacity.isMinor r.will

def Review.cannotRead (r : Review) : Guard := .all [r.capacity.bound r.will readingSource,
  .deny (fact readingSource "Der Erblasser vermag beim konkreten Errichtungsvorgang Geschriebenes zu lesen"
    r.canReadWrittenMatterAtExecution)]

def Review.formSatisfied (r : Review) : Guard := .all [
  r.bodyAndSignature,r.capacity.bound r.will minorSource,.deny r.minorExcluded,
  .deny r.cannotRead,
  r.date.permitsValidity dateSource "Errichtungszeit" (fun _ => true),
  r.place.permitsValidity placeSource "Errichtungsort" (!·.isEmpty)]

def Review.findings (r : Review) : List (Branch String) :=
  let w := r.will
  let t := w.executed.time
  [emit "2247-holographic-declaration-was-written-and-signed-by-the-testator" w.id
      "Die konkrete Erklärung wurde vom Erblasser vollständig eigenhändig geschrieben und unterzeichnet."
      [handwritingSource] r.bodyAndSignature t,
   emit "2247-testator-should-state-the-date-and-place-of-writing" w.id
      "Bei der eigenhändigen Errichtung sollen Tag, Monat, Jahr und Ort der Niederschrift angegeben werden."
      [detailsSource] r.handwritten t,
   emit "2247-should-state-date-and-place-both-recorded" w.id
      "Datum und Ort der Niederschrift sind in der Erklärung vollständig angegeben."
      [detailsSource] (.all [r.handwritten,r.date.recorded "Errichtungszeit" (fun _ => true),
        r.place.recorded "Errichtungsort" (!·.isEmpty)]) t,
   emit "2247-tested-signature-contains-given-and-family-name" w.id
      "Die eigenhändige Unterschrift enthält den Vor- und Familiennamen."
      [signatureSource] (.all [r.handwritten,r.signature.usual]) t,
   emit "2247-other-signature-suffices-to-establish-authorship-and-seriousness" w.id
      "Die konkret geprüfte andere Unterzeichnung genügt zur Feststellung der Urheberschaft und der Ernstlichkeit."
      [otherSignatureSource] (.all [r.handwritten,r.signature.otherSuffices]) t,
   emit "2247-the-minor-excluded-from-holographic-form" w.id
      "Für die minderjährige Person ist die eigenhändige Testamentsform ausgeschlossen."
      [minorSource] r.minorExcluded t,
   emit "2247-reading-inability-excludes-the-holographic-form" w.id
      "Die festgestellte Unfähigkeit, Geschriebenes zu lesen, schließt die eigenhändige Testamentsform aus."
      [readingSource] r.cannotRead t,
   emit "2247-missing-date-causing-doubts-must-be-resolved-by-other-findings" w.id
      "Aus der fehlenden Zeitangabe ergeben sich Zweifel an der Gültigkeit. Die erforderliche Zeitfeststellung ist anderweitig zu treffen."
      [dateSource] (.all [r.bodyAndSignature,r.date.requiresOtherFindings dateSource "Errichtungszeit"]) t,
   emit "2247-missing-place-causing-doubts-must-be-resolved-by-other-findings" w.id
      "Aus der fehlenden Ortsangabe ergeben sich Zweifel an der Gültigkeit. Die erforderliche Ortsfeststellung ist anderweitig zu treffen."
      [placeSource] (.all [r.bodyAndSignature,r.place.requiresOtherFindings placeSource "Errichtungsort"]) t,
   emit "2247-the-qualified-form-of-holographic-testament-has-been-met" w.id
      "Die für diesen Vorgang geprüften Anforderungen der eigenhändigen Testamentsform sind erfüllt."
      [handwritingSource,dateSource,placeSource] r.formSatisfied t]

namespace Examples

open InheritanceAcceptance (Observed)

private def w : Will := ⟨⟨"Erbakte W19","Private letztwillige Verfügung W19",770,.yes⟩,
  "Erklärung X51","Walter Kämpf",Observed.at 510⟩
private def civilDate : Deadlines.Date := Std.Time.PlainDate.ofYearMonthDayClip 2026 9 3
private def assessment : Assessment := ⟨w.id,w.testator,510,some 42,⟨.noCoveredCauseAfterReview,.no,.no,.no,.no⟩⟩
private def complete : Review := ⟨⟨w,.yes,.personal w.testator .yes⟩,assessment,.yes,.givenAndFamilyName .yes,.yes,
  ⟨.complete civilDate,.unknown,.unknown,.unknown⟩,⟨.complete "Siebenkirchen",.unknown,.unknown,.unknown⟩⟩
private def noDate : Review := {complete with date := ⟨.omitted,.no,.unknown,.unknown⟩}
private def noPlace : Review := {complete with place := ⟨.omitted,.no,.unknown,.unknown⟩}
private def alternativeName : Review := {complete with signature := .other .yes .yes .yes}
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 18000
set_option maxHeartbeats 30000000

theorem autograph_and_signature_must_both_belong_to_the_testators_declaration :
    complete.formSatisfied.established &&
    ({complete with wholeDeclarationWrittenByTestatorByHand := .no}.formSatisfied).established false &&
    ({complete with signature := .absent}.formSatisfied).established false &&
    ({complete with declaration.mode := .representative "Andere Person" .yes}.formSatisfied).established false := by decide

theorem an_alternative_signature_needs_both_attribution_and_seriousness :
    alternativeName.formSatisfied.established && alternativeName.signature.usual.established false &&
    ({alternativeName with signature := .other .yes .no .yes}.formSatisfied).established false &&
    openGuard ({alternativeName with signature := .other .yes .yes .unknown}.formSatisfied) := by decide

theorem ordinary_testamentary_capacity_does_not_remove_the_holographic_age_and_reading_restrictions :
    let minor := {complete with capacity.completedAge := some 17}
    let cannotRead := {complete with canReadWrittenMatterAtExecution := .no}
    (minor.capacity.mayMakeWill minor.will).established && minor.minorExcluded.established &&
    minor.formSatisfied.established false && cannotRead.cannotRead.established && cannotRead.formSatisfied.established false &&
    openGuard ({complete with canReadWrittenMatterAtExecution := .unknown}.formSatisfied) := by decide

theorem missing_date_and_place_are_separate_and_only_the_relevant_doubts_require_substitution :
    let timeDoubt := {noDate with date.doubtsAreDueToTheOmission := .yes}
    let placeDoubt := {noPlace with place.doubtsAreDueToTheOmission := .yes}
    noDate.formSatisfied.established && noPlace.formSatisfied.established &&
    (noDate.date.recorded "Errichtungszeit" (fun _ => true)).established false &&
    openGuard timeDoubt.formSatisfied && openGuard placeDoubt.formSatisfied &&
    ({timeDoubt with date.necessaryFactsCanBeEstablishedOtherwise := .no}.formSatisfied).established false &&
    ({placeDoubt with place.necessaryFactsCanBeEstablishedOtherwise := .no}.formSatisfied).established false &&
    ({timeDoubt with date.necessaryFactsCanBeEstablishedOtherwise := .yes}.formSatisfied).established &&
    ({placeDoubt with place.necessaryFactsCanBeEstablishedOtherwise := .yes}.formSatisfied).established &&
    openGuard ({placeDoubt with date.necessaryFactsCanBeEstablishedOtherwise := .yes}.formSatisfied) := by decide

private def row (id description : String) (r : Review) : PackageCase :=
  ⟨"HWT-" ++ id,description,r.findings,some r.will.review.asOf,[],
    ["Die Feststellungen zur Urheberschaft, zum Willen und zu den genauen Urkundenangaben gelten für dieses Schriftstück."]⟩

def cases : List PackageCase := [
  row "COMPLETE" "Der Erblasser hat diese Erklärung eigenhändig geschrieben und mit vollständigem Namen unterzeichnet. Ort und Datum sind angegeben." complete,
  row "TYPED" "Die unterschriebene Erklärung ist mit der Schreibmaschine geschrieben." {complete with wholeDeclarationWrittenByTestatorByHand := .no},
  row "NO-SIGNATURE" "Das Schriftstück ist handschriftlich, aber ohne Unterschrift." {complete with signature := .absent},
  row "OTHER-SIGNATURE" "Die alternative Unterschrift weist den Urheber und die Ernstlichkeit seiner Erklärung aus." alternativeName,
  row "SIGNATURE-AMBIGUOUS" "Die andere Unterzeichnung ist dem Urheber zugeordnet. Ihre Bedeutung für die Ernstlichkeit bleibt offen."
    {alternativeName with signature := .other .yes .yes .unknown},
  row "MINOR" "Die testierende Person hat das siebzehnte Lebensjahr vollendet. Für sie ist die eigenhändige Form ausgeschlossen."
    {complete with capacity.completedAge := some 17},
  row "CANNOT-READ" "Beim Errichtungsvorgang kann der Erblasser Geschriebenes nachweislich nicht lesen."
    {complete with canReadWrittenMatterAtExecution := .no},
  row "DATE-NO-DOUBT" "Datum fehlt. Die vollständige Prüfung zeigt, dass daraus in diesem Fall keine Gültigkeitszweifel entstehen." noDate,
  row "MISSING-DATE-DOUBT" "Die fehlende Zeitangabe verursacht Zweifel. Eine erforderliche andere Zeitfeststellung bleibt offen."
    {noDate with date.doubtsAreDueToTheOmission := .yes},
  row "MISSING-DATE-RESOLVED" "Die von der fehlenden Zeitangabe ausgelösten Zweifel sind durch eine spezifische unabhängige Zeitfeststellung geklärt."
    {noDate with date := ⟨.omitted,.yes,.yes,.unknown⟩},
  row "MISSING-PLACE-DOUBT" "Die fehlende Ortsangabe verursacht Zweifel. Die erforderliche andere Feststellung des Errichtungsorts ist ausdrücklich nicht möglich."
    {noPlace with place := ⟨.omitted,.yes,.no,.unknown⟩},
  row "MISSING-PLACE-RESOLVED" "Die fehlende Ortsangabe verursacht Zweifel. Für den Errichtungsort sind die erforderlichen anderen Feststellungen möglich."
    {noPlace with place := ⟨.omitted,.yes,.yes,.unknown⟩}]

end Examples

def package : Package :=
  ⟨"handwritten-testament","Eigenhändiges Testament nach § 2247 BGB",Examples.cases⟩

end GermanLegalLean.BGB.HandwrittenTestament
