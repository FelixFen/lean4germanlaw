import GermanLegalLean.Statutes.BGB.Package
import GermanLegalLean.Statutes.BGB.Capacity

namespace GermanLegalLean.BGB.WillDefects

def reservationSource := "bgb.116.1.reservation"
def knownReservationSource := "bgb.116.2.known-reservation"
def shamSource := "bgb.117.1.1.sham-declaration"
def concealedSource := "bgb.117.2.1.concealed-transaction"
def nonSeriousSource := "bgb.118.1.non-serious"

structure Concealment where
  apparentAct : String
  concealedAct : String
  apparentActIsSham : Evidence := .unknown
  concealsThisAct : Evidence := .unknown
  deriving Repr

structure Facts where
  declaration : String := "Erklärung E"
  madeAt : Tick := 2
  asOf : Tick := 5
  made : Evidence := .unknown
  recipientRequired : Evidence := .unknown
  secretReservation : Evidence := .unknown
  recipientKnowsReservation : Evidence := .unknown
  apparentOnly : Evidence := .unknown
  recipientAgreedToAppearance : Evidence := .unknown
  concealment : Option Concealment := none
  concealmentClosed : Evidence := .unknown
  nonSerious : Evidence := .unknown
  expectsRecognition : Evidence := .unknown
  deriving Repr

inductive Outcome where
  | reservationInsufficientForNullity
  | voidForKnownReservation
  | voidAsSham
  | applyConcealedLaw
  | voidForNonSeriousness
  deriving Repr

def Outcome.text : Outcome → String
  | .reservationInsufficientForNullity => "Der geheime Vorbehalt begründet für sich keine Nichtigkeit."
  | .voidForKnownReservation => "Nichtigkeit wegen bekannten geheimen Vorbehalts."
  | .voidAsSham => "Nichtigkeit der zum Schein abgegebenen Erklärung."
  | .applyConcealedLaw => "Die Vorschriften für das bezeichnete verdeckte Rechtsgeschäft sind anzuwenden."
  | .voidForNonSeriousness => "Nichtigkeit wegen des Mangels der Ernstlichkeit unter § 118."

def Facts.declared (facts : Facts) : Guard := .all [
  observedTime "Abgabe der Willenserklärung" facts.madeAt facts.asOf,
  .fact "Die ausgewählte Erklärung wurde abgegeben" facts.made]

def Facts.knownReservation (facts : Facts) : Guard := .all [
  .fact "Erklärung gegenüber einem anderen abzugeben" facts.recipientRequired [knownReservationSource],
  .fact "Der maßgebliche Empfänger kannte den Vorbehalt zum rechtlich maßgeblichen Zeitpunkt"
    facts.recipientKnowsReservation [knownReservationSource]]

def reservationRule (facts : Facts) : Branch Outcome :=
  ⟨"reservation-insufficient", [reservationSource, knownReservationSource], facts.declaration,
    .reservationInsufficientForNullity,
    .all [facts.declared,
      .fact "Geheimer Vorbehalt, das Erklärte nicht zu wollen" facts.secretReservation [reservationSource],
      .deny facts.knownReservation], some facts.madeAt⟩

def knownReservationRule (facts : Facts) : Branch Outcome :=
  ⟨"known-reservation-void", [knownReservationSource], facts.declaration, .voidForKnownReservation,
    .all [facts.declared,
      .fact "Geheimer Vorbehalt, das Erklärte nicht zu wollen" facts.secretReservation [reservationSource],
      facts.knownReservation], some facts.madeAt⟩

def shamRule (facts : Facts) : Branch Outcome :=
  ⟨"sham-declaration-void", [shamSource], facts.declaration, .voidAsSham,
    .all [facts.declared,
      .fact "Erklärung gegenüber einem anderen abzugeben" facts.recipientRequired [shamSource],
      .fact "Erklärung nur zum Schein abgegeben" facts.apparentOnly [shamSource],
      .fact "Der Erklärungsempfänger war mit der Abgabe nur zum Schein einverstanden"
        facts.recipientAgreedToAppearance [shamSource]], some facts.madeAt⟩

def concealedRule (facts : Facts) : Branch Outcome :=
  let (subject, concealment) := match facts.concealment with
    | none => ("Verdecktes Rechtsgeschäft",
        Guard.fact "Anderes Rechtsgeschäft durch das Scheingeschäft verdeckt"
          (absentEvidence facts.concealmentClosed) [concealedSource])
    | some relation => (relation.concealedAct, Guard.all [
        .check "Scheingeschäft und verdecktes Geschäft haben eigene Kennungen"
          (!relation.apparentAct.isEmpty && !relation.concealedAct.isEmpty &&
            relation.apparentAct != relation.concealedAct),
        .fact s!"{relation.apparentAct} ist als Rechtsgeschäft zum Schein belegt"
          relation.apparentActIsSham [shamSource, concealedSource],
        .fact s!"{relation.apparentAct} verdeckt gerade {relation.concealedAct}"
          relation.concealsThisAct [concealedSource]])
  ⟨"concealed-transaction-law", [concealedSource], subject, .applyConcealedLaw,
    .all [observedTime "Vornahme des ausgewählten Geschäfts" facts.madeAt facts.asOf, concealment],
    some facts.madeAt⟩

def nonSeriousRule (facts : Facts) : Branch Outcome :=
  ⟨"non-serious-declaration-void", [nonSeriousSource], facts.declaration, .voidForNonSeriousness,
    .all [facts.declared,
      .fact "Die Erklärung war bei Abgabe nicht ernst gemeint" facts.nonSerious [nonSeriousSource],
      .fact "Der Erklärende erwartete bei Abgabe die Erkennung des Mangels der Ernstlichkeit"
        facts.expectsRecognition [nonSeriousSource]], some facts.madeAt⟩

def branches (facts : Facts) : List (Branch Outcome) :=
  [reservationRule facts, knownReservationRule facts, shamRule facts, concealedRule facts, nonSeriousRule facts]

theorem knownReservationBlocksGeneralRule (facts : Facts)
    (directed : facts.recipientRequired = .yes) (known : facts.recipientKnowsReservation = .yes) :
    (reservationRule facts).supported = false := by
  simp [reservationRule, Branch.supported, Facts.knownReservation, Guard.all, Guard.deny,
    Guard.fact, Guard.established, directed, known]

private def base : Facts := {
  made := .yes
  recipientRequired := .yes
  secretReservation := .no
  apparentOnly := .no
  recipientAgreedToAppearance := .no
  concealmentClosed := .yes
  nonSerious := .no
  expectsRecognition := .no }

private def reservation (knows : Evidence) : Facts :=
  { base with secretReservation := .yes, recipientKnowsReservation := knows }

private def sham : Facts :=
  { base with apparentOnly := .yes, recipientAgreedToAppearance := .yes }

private def concealed : Facts := {
  sham with concealment := some ⟨"Scheingeschäft S", "Verdecktes Geschäft V", .yes, .yes⟩ }

private def joke : Facts := { base with nonSerious := .yes, expectsRecognition := .yes }

private def openBranch (branch : Branch Outcome) : Bool :=
  !branch.supported && !branch.guard.established false

theorem reservationCases :
    (reservationRule (reservation .no)).supported = true ∧
    (knownReservationRule (reservation .yes)).supported = true ∧
    (reservationRule { reservation .unknown with recipientRequired := .no }).supported = true ∧
    openBranch (knownReservationRule (reservation .unknown)) = true := by decide

theorem shamAgreementCases :
    (shamRule sham).supported = true ∧
    (shamRule { sham with recipientAgreedToAppearance := .no }).supported = false ∧
    openBranch (shamRule { sham with recipientAgreedToAppearance := .unknown }) = true := by decide

theorem concealedTransactionCases :
    (concealedRule concealed).supported = true ∧
    (concealedRule concealed).subject = "Verdecktes Geschäft V" ∧
    openBranch (concealedRule { concealed with
      concealment := some ⟨"Scheingeschäft S", "Verdecktes Geschäft V", .unknown, .yes⟩ }) = true := by decide

theorem nonSeriousCases :
    (nonSeriousRule joke).supported = true ∧
    (nonSeriousRule { joke with expectsRecognition := .no }).supported = false ∧
    openBranch (nonSeriousRule { joke with expectsRecognition := .unknown }) = true := by decide

private def exampleCase (id description : String) (facts : Facts) : PackageCase :=
  { id, description, findings := (branches facts).map (Branch.map Outcome.text), asOf := some facts.asOf }

def package : Package := {
  id := "will-defects"
  title := "Geheimer Vorbehalt, Scheinerklärung und mangelnde Ernstlichkeit (§§ 116–118 BGB)"
  cases := [
    exampleCase "W-geheim" "Der Erklärende will das Erklärte nicht. Der Empfänger kennt den geheimen Vorbehalt nicht."
      (reservation .no),
    exampleCase "W-bekannt" "Der Empfänger kennt den Vorbehalt der empfangsbedürftigen Erklärung tatsächlich."
      (reservation .yes),
    exampleCase "W-ohne-empfaenger" "Die Erklärung richtet sich rechtlich an keinen Empfänger. Ein Dritter kennt den Vorbehalt."
      { reservation .unknown with recipientRequired := .no },
    exampleCase "W-kenntnis-offen" "Die Kenntnis des Empfängers ist ungeklärt." (reservation .unknown),
    exampleCase "W-schein" "Die Erklärung wird im Einverständnis des Empfängers nur zum Schein abgegeben." sham,
    exampleCase "W-kein-einverstaendnis" "Der Empfänger erkennt den Schein, hat der Abgabe zum Schein aber ausdrücklich nicht zugestimmt."
      { sham with recipientAgreedToAppearance := .no },
    exampleCase "W-einverstaendnis-offen" "Das Einverständnis des Erklärungsempfängers ist ungeklärt."
      { sham with recipientAgreedToAppearance := .unknown },
    exampleCase "W-verdeckt" "Ein belegtes Scheingeschäft verdeckt das eigenständige Geschäft V." concealed,
    exampleCase "W-scheingeschaeft-offen" "Das verdeckte Geschäft ist bezeichnet. Ob das auftretende Rechtsgeschäft zum Schein vorgenommen wurde, bleibt offen."
      { concealed with concealment := some ⟨"Scheingeschäft S", "Verdecktes Geschäft V", .unknown, .yes⟩ },
    exampleCase "W-scherz" "Der Erklärende meint seine Erklärung nicht ernst und erwartet, dass der Scherz erkannt wird. Der Empfänger nimmt sie dennoch für ernst." joke,
    exampleCase "W-keine-erwartung" "Der Erklärende meint die Erklärung nicht ernst und erwartet ausdrücklich keine Erkennung."
      { joke with expectsRecognition := .no },
    exampleCase "W-erwartung-offen" "Die fehlende Ernstlichkeit ist belegt. Die Erwartung des Erklärenden bleibt offen."
      { joke with expectsRecognition := .unknown }] }

end GermanLegalLean.BGB.WillDefects
