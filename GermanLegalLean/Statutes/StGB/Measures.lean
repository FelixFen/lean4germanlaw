import GermanLegalLean.Statutes.StGB.Package

namespace GermanLegalLean.StGB.Measures

open GermanLegalLean.BGB

/-- Aussagenkennungen der Quellenakte `stgb-measures`. -/
def catalogueSource := "stgb.61.1.measures-catalogue"
def proportionalitySource := "stgb.62.1.disproportionate-measure-prohibited"
def psychiatricSource := "stgb.63.1.psychiatric-hospital-placement"
def psychiatricSecondSource := "stgb.63.2.special-circumstances-if-act-not-significant"
def addictionSource := "stgb.64.1.addiction-treatment-placement-hang"
def addictionProspectSource := "stgb.64.2.concrete-prospect-cure-or-protection"
def preventiveAbs1Source := "stgb.66.1.preventive-detention-abs1"
def preventiveAbs2Source := "stgb.66.2.preventive-detention-abs2-without-priors"
def preventiveAbs3Source := "stgb.66.3.preventive-detention-abs3-serious-crimes"
def reservationAbs1Source := "stgb.66a.1.reservation-abs1"
def reservationAbs2Source := "stgb.66a.2.reservation-abs2"
def subsequentSource := "stgb.66b.1.subsequent-preventive-detention-after-63-erledigt"
def orderAbs1Source := "stgb.67.1.measure-before-sentence"
def orderAbs2Source := "stgb.67.2.sentence-before-measure-if-easier-purpose"
def transferSource := "stgb.67a.1.transfer-to-other-measure"
def simultaneousSuspensionSource := "stgb.67b.1.suspend-placement-simultaneously"
def laterStartSource := "stgb.67c.1.later-start-suspension"
def addictionCapSource := "stgb.67d.1.addiction-placement-max-two-years"
def suspension67dSource := "stgb.67d.2.suspend-further-execution-if-no-offences-expected"
def reviewSource := "stgb.67e.1.court-review-of-placement"
def multipleOrdersSource := "stgb.67f.1.earlier-addiction-order-erledigt"
def revocationSource := "stgb.67g.1.revocation-of-suspension"
def crisisSource := "stgb.67h.1.crisis-intervention-max-three-months"

/-- Katalognummer des § 61: Nummern 1 bis 6. -/
def withinCatalogue (number : Nat) : Bool :=
  decide (1 ≤ number ∧ number ≤ 6)

/-- Mindestmaß in Monaten, etwa § 66 (zwei oder drei Jahre, fünf Jahre). -/
def atLeastMonths (minimum months : Nat) : Bool :=
  decide (minimum ≤ months)

/-- Höchstfrist der Entziehungsanstalt: zwei Jahre (§ 67d Abs. 1 Satz 1). -/
def withinAddictionCap (months : Nat) : Bool :=
  decide (months ≤ 24)

structure Facts where
  actSubject : String := "Person P"
  actAt : Tick := 10
  decisionAt : Tick := 20
  asOf : Tick := 20
  /-- Nummer der Maßregel im Katalog des § 61; `none` hält § 61 offen. -/
  measureKind : Option Nat := none
  /-- Die Maßregel steht zur Bedeutung der Taten und zum Grad der Gefahr
      außer Verhältnis (§ 62). -/
  disproportionate : Evidence := .unknown
  unlawfulAct63 : Evidence := .unknown
  section20State63 : Evidence := .unknown
  section21State63 : Evidence := .unknown
  overallAssessment63 : Evidence := .unknown
  expectedSignificant63 : Evidence := .unknown
  dangerousToPublic63 : Evidence := .unknown
  committedActSignificant63 : Evidence := .unknown
  specialCircumstances63 : Evidence := .unknown
  hang64 : Evidence := .unknown
  actDueToHang64 : Evidence := .unknown
  dangerFromHang64 : Evidence := .unknown
  concreteProspect64 : Evidence := .unknown
  newOffenceQualifying66 : Evidence := .unknown
  newSentenceMonths66 : Option Nat := none
  priorConvictionsTwice66 : Evidence := .unknown
  priorCustody66 : Evidence := .unknown
  hangDangerous66 : Evidence := .unknown
  threeOffences66 : Evidence := .unknown
  abs3Offence66 : Evidence := .unknown
  abs3PriorThreeYears66 : Evidence := .unknown
  otherAbs3ExceptNr4_66a : Evidence := .unknown
  nr4Likely66a : Evidence := .unknown
  seriousCrimes66a : Evidence := .unknown
  section66NotFulfilled66a : Evidence := .unknown
  nr4CertainOrLikely66a : Evidence := .unknown
  erledigtWithoutState66b : Evidence := .unknown
  qualifyingHistory66b : Evidence := .unknown
  highProbability66b : Evidence := .unknown
  placementBesidePrison67 : Evidence := .unknown
  sentenceFirstEasier67 : Evidence := .unknown
  orderedInstitutionalPlacement : Evidence := .unknown
  resocialisationBetter67a : Evidence := .unknown
  specialCircumstances67b : Evidence := .unknown
  remainingPrison67b : Evidence := .unknown
  laterStart67c : Evidence := .unknown
  addictionPlacementOrdered : Evidence := .unknown
  addictionDurationMonths : Option Nat := none
  noFurtherSignificant67d : Evidence := .unknown
  earlierAddictionOrder67f : Evidence := .unknown
  review67e : Evidence := .unknown
  revocation67g : Evidence := .unknown
  crisis67h : Evidence := .unknown
  deriving Repr

inductive Outcome where
  | catalogueMeasure
  | disproportionateBarred
  | psychiatricPlacement
  | addictionPlacement
  | preventiveAbs1
  | preventiveAbs2
  | preventiveAbs3
  | reservationAbs1
  | reservationAbs2
  | subsequentPreventive
  | measureBeforeSentence
  | sentenceBeforeMeasure
  | transferOtherMeasure
  | suspendSimultaneously
  | laterStartSuspension
  | addictionWithinCap
  | suspendFurtherExecution
  | reviewPlacement
  | earlierAddictionOrderErledigt
  | revocationOfSuspension
  | crisisIntervention
  deriving Repr

def Outcome.text : Outcome → String
  | .catalogueMeasure =>
      "Maßregeln der Besserung und Sicherung sind die Unterbringung in einem psychiatrischen Krankenhaus, die Unterbringung in einer Entziehungsanstalt, die Unterbringung in der Sicherungsverwahrung, die Führungsaufsicht, die Entziehung der Fahrerlaubnis und das Berufsverbot (§ 61)."
  | .disproportionateBarred =>
      "Die Maßregel darf nicht angeordnet werden, weil sie zur Bedeutung der begangenen und zu erwartenden Taten sowie zu dem Grad der ausgehenden Gefahr außer Verhältnis steht (§ 62)."
  | .psychiatricPlacement =>
      "Das Gericht ordnet die Unterbringung in einem psychiatrischen Krankenhaus an (§ 63)."
  | .addictionPlacement =>
      "Das Gericht soll die Unterbringung in einer Entziehungsanstalt anordnen (§ 64 Satz 1)."
  | .preventiveAbs1 =>
      "Das Gericht ordnet neben der Strafe die Sicherungsverwahrung an (§ 66 Abs. 1)."
  | .preventiveAbs2 =>
      "Das Gericht kann neben der Strafe die Sicherungsverwahrung auch ohne frühere Verurteilung oder Freiheitsentziehung anordnen (§ 66 Abs. 2)."
  | .preventiveAbs3 =>
      "Das Gericht kann neben der Strafe die Sicherungsverwahrung anordnen (§ 66 Abs. 3)."
  | .reservationAbs1 =>
      "Das Gericht kann im Urteil die Anordnung der Sicherungsverwahrung vorbehalten (§ 66a Abs. 1)."
  | .reservationAbs2 =>
      "Das Gericht kann im Urteil einen Vorbehalt der Sicherungsverwahrung aussprechen (§ 66a Abs. 2)."
  | .subsequentPreventive =>
      "Das Gericht kann die Unterbringung in der Sicherungsverwahrung nachträglich anordnen (§ 66b)."
  | .measureBeforeSentence =>
      "Die Maßregel wird vor der Strafe vollzogen (§ 67 Abs. 1)."
  | .sentenceBeforeMeasure =>
      "Die Strafe oder ein Teil der Strafe ist vor der Maßregel zu vollziehen, weil der Zweck der Maßregel dadurch leichter erreicht wird (§ 67 Abs. 2 Satz 1)."
  | .transferOtherMeasure =>
      "Das Gericht kann die untergebrachte Person nachträglich in den Vollzug der anderen Maßregel überweisen, wenn ihre Resozialisierung dadurch besser gefördert werden kann (§ 67a Abs. 1)."
  | .suspendSimultaneously =>
      "Das Gericht setzt zugleich die Vollstreckung der Unterbringung zur Bewährung aus, wenn besondere Umstände die Erwartung rechtfertigen, dass der Zweck der Maßregel auch dadurch erreicht werden kann (§ 67b Abs. 1)."
  | .laterStartSuspension =>
      "Das Gericht setzt die Vollstreckung der Unterbringung zur Bewährung aus (§ 67c Abs. 1)."
  | .addictionWithinCap =>
      "Die Unterbringung in einer Entziehungsanstalt übersteigt zwei Jahre nicht (§ 67d Abs. 1 Satz 1)."
  | .suspendFurtherExecution =>
      "Das Gericht setzt die weitere Vollstreckung der Unterbringung zur Bewährung aus, wenn zu erwarten ist, dass der Untergebrachte außerhalb des Maßregelvollzugs keine erheblichen rechtswidrigen Taten mehr begehen wird (§ 67d Abs. 2 Satz 1)."
  | .reviewPlacement =>
      "Das Gericht prüft, ob die weitere Vollstreckung der Unterbringung zur Bewährung auszusetzen oder für erledigt zu erklären ist (§ 67e Abs. 1)."
  | .earlierAddictionOrderErledigt =>
      "Eine frühere Anordnung der Unterbringung in einer Entziehungsanstalt ist erledigt (§ 67f)."
  | .revocationOfSuspension =>
      "Das Gericht widerruft die Aussetzung einer Unterbringung (§ 67g Abs. 1)."
  | .crisisIntervention =>
      "Das Gericht kann die ausgesetzte Unterbringung für eine Dauer von höchstens drei Monaten wieder in Vollzug setzen, um einen Widerruf zu vermeiden (§ 67h Abs. 1)."

def disproportionateGuard (facts : Facts) : Guard :=
  .fact "Die Maßregel steht zur Bedeutung der begangenen und zu erwartenden Taten sowie zu dem Grad der ausgehenden Gefahr außer Verhältnis"
    facts.disproportionate [proportionalitySource]

/-- Zustand des § 63: Schuldunfähigkeit (§ 20) oder verminderte Schuldfähigkeit (§ 21). -/
def section63StateGuard (facts : Facts) : Guard :=
  .any [.fact "Im Zustand der Schuldunfähigkeit (§ 20) begangen"
          facts.section20State63 [psychiatricSource],
        .fact "Im Zustand der verminderten Schuldfähigkeit (§ 21) begangen"
          facts.section21State63 [psychiatricSource]]

/-- Kern des § 63: rechtswidrige Tat im Zustand, Gesamtwürdigung, Prognose und
    Gefährlichkeit; bei nicht erheblicher Begangtat nur mit besonderen Umständen. -/
def psychiatricGuard (facts : Facts) : Guard :=
  .all [facts.unlawfulAct63 |> fun ev =>
          .fact "Eine rechtswidrige Tat wurde begangen" ev [psychiatricSource],
        section63StateGuard facts,
        .fact "Die Gesamtwürdigung des Täters und seiner Tat ergibt die Prognose des § 63 Satz 1"
          facts.overallAssessment63 [psychiatricSource],
        .fact "Infolge des Zustandes sind erhebliche rechtswidrige Taten zu erwarten, durch welche die Opfer seelisch oder körperlich erheblich geschädigt oder erheblich gefährdet werden oder schwerer wirtschaftlicher Schaden angerichtet wird"
          facts.expectedSignificant63 [psychiatricSource],
        .fact "Der Täter ist deshalb für die Allgemeinheit gefährlich"
          facts.dangerousToPublic63 [psychiatricSource],
        .any [.fact "Die begangene rechtswidrige Tat ist im Sinne von § 63 Satz 1 erheblich"
              facts.committedActSignificant63 [psychiatricSource],
            .fact "Besondere Umstände rechtfertigen die Erwartung, dass der Täter infolge seines Zustandes derartige erhebliche rechtswidrige Taten begehen wird"
              facts.specialCircumstances63 [psychiatricSecondSource]]]

def catalogueRule (facts : Facts) : Branch Outcome :=
  ⟨"catalogue-measures", [catalogueSource], facts.actSubject, .catalogueMeasure,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf,
      minMeasureGuard "Die Maßregel gehört zum Katalog des § 61 (Nummern 1 bis 6)"
        facts.measureKind withinCatalogue [catalogueSource]], some facts.actAt⟩

def disproportionateBarRule (facts : Facts) : Branch Outcome :=
  ⟨"disproportionate-measure-barred", [proportionalitySource], facts.actSubject,
    .disproportionateBarred,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf,
      disproportionateGuard facts], some facts.decisionAt⟩

def psychiatricPlacementRule (facts : Facts) : Branch Outcome :=
  ⟨"psychiatric-placement", [psychiatricSource, psychiatricSecondSource, proportionalitySource],
    facts.actSubject,
    .psychiatricPlacement,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf,
      psychiatricGuard facts, .deny (disproportionateGuard facts)], some facts.decisionAt⟩

def addictionPlacementRule (facts : Facts) : Branch Outcome :=
  ⟨"addiction-placement", [addictionSource, addictionProspectSource, proportionalitySource],
    facts.actSubject,
    .addictionPlacement,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf,
      .fact "Die Person hat den Hang, alkoholische Getränke oder andere berauschende Mittel im Übermaß zu sich zu nehmen; der Hang erfordert eine Substanzkonsumstörung mit dauernder und schwerwiegender Beeinträchtigung"
        facts.hang64 [addictionSource],
      .fact "Die Person wird wegen einer rechtswidrigen Tat verurteilt, die überwiegend auf ihren Hang zurückgeht, oder nur deshalb nicht verurteilt, weil ihre Schuldunfähigkeit erwiesen oder nicht auszuschließen ist"
        facts.actDueToHang64 [addictionSource],
      .fact "Es besteht die Gefahr, dass die Person infolge ihres Hanges erhebliche rechtswidrige Taten begehen wird"
        facts.dangerFromHang64 [addictionSource],
      .fact "Aufgrund tatsächlicher Anhaltspunkte ist zu erwarten, die Person durch die Behandlung in einer Entziehungsanstalt innerhalb der Frist nach § 67d Absatz 1 Satz 1 oder 3 zu heilen oder über eine erhebliche Zeit vor dem Rückfall in den Hang zu bewahren und von der Begehung erheblicher rechtswidriger Taten abzuhalten, die auf ihren Hang zurückgehen"
        facts.concreteProspect64 [addictionProspectSource],
      .deny (disproportionateGuard facts)], some facts.decisionAt⟩

def hangDangerousGuard66 (facts : Facts) : Guard :=
  .fact "Die Gesamtwürdigung ergibt, dass der Täter infolge eines Hanges zu erheblichen Straftaten, namentlich zu solchen, durch welche die Opfer seelisch oder körperlich schwer geschädigt werden, zum Zeitpunkt der Verurteilung für die Allgemeinheit gefährlich ist"
    facts.hangDangerous66 [preventiveAbs1Source]

def preventiveAbs1Rule (facts : Facts) : Branch Outcome :=
  ⟨"preventive-detention-abs1", [preventiveAbs1Source, proportionalitySource], facts.actSubject,
    .preventiveAbs1,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf,
      .fact "Jemand wird zu Freiheitsstrafe von mindestens zwei Jahren wegen einer vorsätzlichen Straftat verurteilt, die sich gegen Leben, körperliche Unversehrtheit, persönliche Freiheit oder sexuelle Selbstbestimmung richtet, unter den Ersten, Siebenten, Zwanzigsten oder Achtundzwanzigsten Abschnitt oder unter das Völkerstrafgesetzbuch oder das Betäubungsmittelgesetz fällt und im Höchstmaß mit mindestens zehn Jahren bedroht ist, oder den Tatbestand des § 145a oder § 323a in der in Nummer 1 bezeichneten Weise erfüllt"
        facts.newOffenceQualifying66 [preventiveAbs1Source],
      minMeasureGuard "Die neue Freiheitsstrafe beträgt mindestens zwei Jahre"
        facts.newSentenceMonths66 (atLeastMonths 24) [preventiveAbs1Source],
      .fact "Der Täter ist wegen Straftaten der in Nummer 1 genannten Art, die er vor der neuen Tat begangen hat, schon zweimal jeweils zu einer Freiheitsstrafe von mindestens einem Jahr verurteilt worden"
        facts.priorConvictionsTwice66 [preventiveAbs1Source],
      .fact "Der Täter hat wegen einer oder mehrerer dieser Taten vor der neuen Tat für die Zeit von mindestens zwei Jahren Freiheitsstrafe verbüßt oder sich im Vollzug einer freiheitsentziehenden Maßregel der Besserung und Sicherung befunden"
        facts.priorCustody66 [preventiveAbs1Source],
      hangDangerousGuard66 facts,
      .deny (disproportionateGuard facts)], some facts.decisionAt⟩

def preventiveAbs2Rule (facts : Facts) : Branch Outcome :=
  ⟨"preventive-detention-abs2", [preventiveAbs2Source, preventiveAbs1Source, proportionalitySource],
    facts.actSubject, .preventiveAbs2,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf,
      .fact "Jemand hat drei Straftaten der in § 66 Absatz 1 Satz 1 Nummer 1 genannten Art begangen, durch die er jeweils Freiheitsstrafe von mindestens einem Jahr verwirkt hat"
        facts.threeOffences66 [preventiveAbs2Source],
      minMeasureGuard "Jemand wird wegen einer oder mehrerer dieser Taten zu Freiheitsstrafe von mindestens drei Jahren verurteilt"
        facts.newSentenceMonths66 (atLeastMonths 36) [preventiveAbs2Source],
      hangDangerousGuard66 facts,
      .deny (disproportionateGuard facts)], some facts.decisionAt⟩

def preventiveAbs3Rule (facts : Facts) : Branch Outcome :=
  ⟨"preventive-detention-abs3", [preventiveAbs3Source, preventiveAbs1Source, proportionalitySource],
    facts.actSubject, .preventiveAbs3,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf,
      .fact "Jemand wird wegen eines Verbrechens der in § 66 Absatz 1 Satz 1 Nummer 1 Buchstabe a oder b bezeichneten Art oder wegen einer in § 66 Absatz 3 Satz 1 bezeichneten Straftat zu Freiheitsstrafe von mindestens zwei Jahren verurteilt"
        facts.abs3Offence66 [preventiveAbs3Source],
      minMeasureGuard "Die neue Freiheitsstrafe beträgt mindestens zwei Jahre"
        facts.newSentenceMonths66 (atLeastMonths 24) [preventiveAbs3Source],
      .fact "Der Täter ist wegen einer oder mehrerer solcher Straftaten, die er vor der neuen Tat begangen hat, schon einmal zu Freiheitsstrafe von mindestens drei Jahren verurteilt worden"
        facts.abs3PriorThreeYears66 [preventiveAbs3Source],
      .fact "Der Täter hat wegen einer oder mehrerer dieser Taten vor der neuen Tat für die Zeit von mindestens zwei Jahren Freiheitsstrafe verbüßt oder sich im Vollzug einer freiheitsentziehenden Maßregel der Besserung und Sicherung befunden"
        facts.priorCustody66 [preventiveAbs3Source],
      hangDangerousGuard66 facts,
      .deny (disproportionateGuard facts)], some facts.decisionAt⟩

def reservationAbs1Rule (facts : Facts) : Branch Outcome :=
  ⟨"preventive-reservation-abs1", [reservationAbs1Source], facts.actSubject, .reservationAbs1,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf,
      .fact "Jemand wird wegen einer der in § 66 Absatz 3 Satz 1 genannten Straftaten verurteilt"
        facts.abs3Offence66 [reservationAbs1Source],
      .fact "Die übrigen Voraussetzungen des § 66 Absatz 3 sind erfüllt, soweit dieser nicht auf § 66 Absatz 1 Satz 1 Nummer 4 verweist"
        facts.otherAbs3ExceptNr4_66a [reservationAbs1Source],
      .fact "Nicht mit hinreichender Sicherheit feststellbar, aber wahrscheinlich ist, dass die Voraussetzungen des § 66 Absatz 1 Satz 1 Nummer 4 vorliegen"
        facts.nr4Likely66a [reservationAbs1Source]], some facts.decisionAt⟩

def reservationAbs2Rule (facts : Facts) : Branch Outcome :=
  ⟨"preventive-reservation-abs2", [reservationAbs2Source], facts.actSubject, .reservationAbs2,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf,
      .fact "Jemand wird wegen eines oder mehrerer Verbrechen gegen das Leben, die körperliche Unversehrtheit, die persönliche Freiheit, die sexuelle Selbstbestimmung, nach dem Achtundzwanzigsten Abschnitt oder nach den §§ 250, 251, auch in Verbindung mit § 252 oder § 255, verurteilt"
        facts.seriousCrimes66a [reservationAbs2Source],
      minMeasureGuard "Die Freiheitsstrafe beträgt mindestens fünf Jahre"
        facts.newSentenceMonths66 (atLeastMonths 60) [reservationAbs2Source],
      .fact "Die Voraussetzungen des § 66 sind nicht erfüllt"
        facts.section66NotFulfilled66a [reservationAbs2Source],
      .fact "Mit hinreichender Sicherheit feststellbar oder zumindest wahrscheinlich ist, dass die Voraussetzungen des § 66 Absatz 1 Satz 1 Nummer 4 vorliegen"
        facts.nr4CertainOrLikely66a [reservationAbs2Source]], some facts.decisionAt⟩

def subsequentPreventiveRule (facts : Facts) : Branch Outcome :=
  ⟨"subsequent-preventive-66b", [subsequentSource], facts.actSubject, .subsequentPreventive,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf,
      .fact "Die Unterbringung in einem psychiatrischen Krankenhaus ist nach § 67d Absatz 6 für erledigt erklärt worden, weil der die Schuldfähigkeit ausschließende oder vermindernde Zustand im Zeitpunkt der Erledigungsentscheidung nicht bestanden hat"
        facts.erledigtWithoutState66b [subsequentSource],
      .fact "Die Unterbringung nach § 63 wurde wegen mehrerer der in § 66 Absatz 3 Satz 1 genannten Taten angeordnet, oder der Betroffene war wegen einer oder mehrerer solcher Taten vor der zur Unterbringung nach § 63 führenden Tat schon einmal zu Freiheitsstrafe von mindestens drei Jahren verurteilt oder in einem psychiatrischen Krankenhaus untergebracht"
        facts.qualifyingHistory66b [subsequentSource],
      .fact "Die Gesamtwürdigung ergibt, dass der Betroffene mit hoher Wahrscheinlichkeit erhebliche Straftaten begehen wird, durch welche die Opfer seelisch oder körperlich schwer geschädigt werden"
        facts.highProbability66b [subsequentSource]], some facts.decisionAt⟩

def placementBesidePrisonGuard (facts : Facts) : Guard :=
  .fact "Die Unterbringung in einer Anstalt nach den §§ 63 und 64 wird neben einer Freiheitsstrafe angeordnet"
    facts.placementBesidePrison67 [orderAbs1Source]

def sentenceFirstEasierGuard (facts : Facts) : Guard :=
  .fact "Der Zweck der Maßregel wird dadurch leichter erreicht, dass die Strafe oder ein Teil der Strafe vor der Maßregel vollzogen wird"
    facts.sentenceFirstEasier67 [orderAbs2Source]

def measureBeforeSentenceRule (facts : Facts) : Branch Outcome :=
  ⟨"measure-before-sentence", [orderAbs1Source, orderAbs2Source], facts.actSubject,
    .measureBeforeSentence,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf,
      placementBesidePrisonGuard facts, .deny (sentenceFirstEasierGuard facts)],
    some facts.decisionAt⟩

def sentenceBeforeMeasureRule (facts : Facts) : Branch Outcome :=
  ⟨"sentence-before-measure", [orderAbs2Source, orderAbs1Source], facts.actSubject,
    .sentenceBeforeMeasure,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf,
      placementBesidePrisonGuard facts, sentenceFirstEasierGuard facts], some facts.decisionAt⟩

def orderedInstitutionalGuard (facts : Facts) : Guard :=
  .fact "Die Unterbringung in einem psychiatrischen Krankenhaus oder einer Entziehungsanstalt ist angeordnet worden"
    facts.orderedInstitutionalPlacement [transferSource]

def transferMeasureRule (facts : Facts) : Branch Outcome :=
  ⟨"transfer-other-measure", [transferSource], facts.actSubject, .transferOtherMeasure,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf,
      orderedInstitutionalGuard facts,
      .fact "Die Resozialisierung kann durch die Überweisung in den Vollzug der anderen Maßregel besser gefördert werden"
        facts.resocialisationBetter67a [transferSource]], some facts.decisionAt⟩

def simultaneousSuspensionRule (facts : Facts) : Branch Outcome :=
  ⟨"suspend-placement-simultaneously", [simultaneousSuspensionSource, transferSource],
    facts.actSubject,
    .suspendSimultaneously,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf,
      orderedInstitutionalGuard facts,
      .fact "Besondere Umstände rechtfertigen die Erwartung, dass der Zweck der Maßregel auch durch die Aussetzung erreicht werden kann"
        facts.specialCircumstances67b [simultaneousSuspensionSource],
      .deny (.fact "Der Täter hat noch Freiheitsstrafe zu verbüßen, die gleichzeitig mit der Maßregel verhängt und nicht zur Bewährung ausgesetzt wird"
        facts.remainingPrison67b [simultaneousSuspensionSource])], some facts.decisionAt⟩

def laterStartSuspensionRule (facts : Facts) : Branch Outcome :=
  ⟨"later-start-suspension", [laterStartSource], facts.actSubject, .laterStartSuspension,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf,
      .fact "Die Prüfung vor dem Ende des Vollzugs der Strafe ergibt, dass der Zweck der Maßregel die Unterbringung nicht mehr erfordert oder die Unterbringung in der Sicherungsverwahrung unverhältnismäßig wäre, weil ausreichende Betreuung nicht angeboten worden ist"
        facts.laterStart67c [laterStartSource]], some facts.decisionAt⟩

def addictionPlacementOrderedGuard (facts : Facts) (source : String) : Guard :=
  .fact "Die Unterbringung in einer Entziehungsanstalt ist angeordnet"
    facts.addictionPlacementOrdered [source]

def addictionDurationCapRule (facts : Facts) : Branch Outcome :=
  ⟨"addiction-duration-cap", [addictionCapSource], facts.actSubject, .addictionWithinCap,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf,
      addictionPlacementOrderedGuard facts addictionCapSource,
      minMeasureGuard "Die Dauer der Unterbringung in einer Entziehungsanstalt übersteigt zwei Jahre nicht"
        facts.addictionDurationMonths withinAddictionCap [addictionCapSource]],
    some facts.decisionAt⟩

def suspensionFurtherExecutionRule (facts : Facts) : Branch Outcome :=
  ⟨"suspend-further-execution", [suspension67dSource], facts.actSubject,
    .suspendFurtherExecution,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf,
      .fact "Zu erwarten ist, dass der Untergebrachte außerhalb des Maßregelvollzugs keine erheblichen rechtswidrigen Taten mehr begehen wird"
        facts.noFurtherSignificant67d [suspension67dSource]], some facts.decisionAt⟩

def reviewPlacementRule (facts : Facts) : Branch Outcome :=
  ⟨"placement-review", [reviewSource], facts.actSubject, .reviewPlacement,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf,
      .fact "Die Prüfung, ob die weitere Vollstreckung auszusetzen oder für erledigt zu erklären ist, ist vor Ablauf der Frist fällig"
        facts.review67e [reviewSource]], some facts.decisionAt⟩

def earlierAddictionOrderRule (facts : Facts) : Branch Outcome :=
  ⟨"earlier-addiction-order-erledigt", [multipleOrdersSource], facts.actSubject,
    .earlierAddictionOrderErledigt,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf,
      addictionPlacementOrderedGuard facts multipleOrdersSource,
      .fact "Eine frühere Anordnung der Unterbringung in einer Entziehungsanstalt liegt vor"
        facts.earlierAddictionOrder67f [multipleOrdersSource]], some facts.decisionAt⟩

def revocationRule (facts : Facts) : Branch Outcome :=
  ⟨"revocation-of-suspension", [revocationSource], facts.actSubject, .revocationOfSuspension,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf,
      .fact "Die verurteilte Person begeht während der Führungsaufsicht eine rechtswidrige Tat, verstößt gröblich oder beharrlich gegen Weisungen, entzieht sich beharrlich der Aufsicht oder ergeben sich Umstände, die zur Versagung der Aussetzung geführt hätten, und erfordert der Zweck der Maßregel ihre Unterbringung"
        facts.revocation67g [revocationSource]], some facts.decisionAt⟩

def crisisInterventionRule (facts : Facts) : Branch Outcome :=
  ⟨"crisis-intervention", [crisisSource], facts.actSubject, .crisisIntervention,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf,
      .fact "Während der Führungsaufsicht ist eine akute Verschlechterung des Zustands oder ein Rückfall in das Suchtverhalten eingetreten und die Maßnahme ist erforderlich, um einen Widerruf zu vermeiden"
        facts.crisis67h [crisisSource]], some facts.decisionAt⟩

def branches (facts : Facts) : List (Branch Outcome) := [
  catalogueRule facts, disproportionateBarRule facts, psychiatricPlacementRule facts,
  addictionPlacementRule facts, preventiveAbs1Rule facts, preventiveAbs2Rule facts,
  preventiveAbs3Rule facts, reservationAbs1Rule facts, reservationAbs2Rule facts,
  subsequentPreventiveRule facts, measureBeforeSentenceRule facts, sentenceBeforeMeasureRule facts,
  transferMeasureRule facts, simultaneousSuspensionRule facts, laterStartSuspensionRule facts,
  addictionDurationCapRule facts, suspensionFurtherExecutionRule facts, reviewPlacementRule facts,
  earlierAddictionOrderRule facts, revocationRule facts, crisisInterventionRule facts ]

theorem catalogueBoundaries :
    withinCatalogue 0 = false ∧ withinCatalogue 1 = true ∧ withinCatalogue 6 = true ∧
    withinCatalogue 7 = false ∧ atLeastMonths 24 23 = false ∧ atLeastMonths 24 24 = true ∧
    atLeastMonths 36 36 = true ∧ atLeastMonths 60 59 = false ∧
    withinAddictionCap 24 = true ∧ withinAddictionCap 25 = false := by
  decide

theorem disproportionate_blocksPsychiatric (facts : Facts)
    (_disp : facts.disproportionate = .yes) :
    (psychiatricPlacementRule { facts with disproportionate := .yes }).supported = false := by
  simp [psychiatricPlacementRule, Branch.supported, Guard.all, Guard.deny, Guard.established,
    Guard.fact, disproportionateGuard]

theorem sentenceFirst_blocksMeasureBefore (facts : Facts)
    (_easier : facts.sentenceFirstEasier67 = .yes) :
    (measureBeforeSentenceRule { facts with sentenceFirstEasier67 := .yes }).supported = false := by
  simp [measureBeforeSentenceRule, Branch.supported, Guard.all, Guard.deny, Guard.established,
    Guard.fact, sentenceFirstEasierGuard]

private def base : Facts := {
  measureKind := none
  disproportionate := .no
  unlawfulAct63 := .no
  section20State63 := .no
  section21State63 := .no
  overallAssessment63 := .no
  expectedSignificant63 := .no
  dangerousToPublic63 := .no
  committedActSignificant63 := .no
  specialCircumstances63 := .no
  hang64 := .no
  actDueToHang64 := .no
  dangerFromHang64 := .no
  concreteProspect64 := .no
  newOffenceQualifying66 := .no
  newSentenceMonths66 := none
  priorConvictionsTwice66 := .no
  priorCustody66 := .no
  hangDangerous66 := .no
  threeOffences66 := .no
  abs3Offence66 := .no
  abs3PriorThreeYears66 := .no
  otherAbs3ExceptNr4_66a := .no
  nr4Likely66a := .no
  seriousCrimes66a := .no
  section66NotFulfilled66a := .no
  nr4CertainOrLikely66a := .no
  erledigtWithoutState66b := .no
  qualifyingHistory66b := .no
  highProbability66b := .no
  placementBesidePrison67 := .no
  sentenceFirstEasier67 := .no
  orderedInstitutionalPlacement := .no
  resocialisationBetter67a := .no
  specialCircumstances67b := .no
  remainingPrison67b := .no
  laterStart67c := .no
  addictionPlacementOrdered := .no
  addictionDurationMonths := none
  noFurtherSignificant67d := .no
  earlierAddictionOrder67f := .no
  review67e := .no
  revocation67g := .no
  crisis67h := .no }

private def openBranch (branch : Branch Outcome) : Bool :=
  !branch.supported && !branch.guard.established false

theorem psychiatricCases :
    (psychiatricPlacementRule { base with unlawfulAct63 := .yes, section20State63 := .yes, overallAssessment63 := .yes, expectedSignificant63 := .yes, dangerousToPublic63 := .yes, committedActSignificant63 := .yes }).supported = true ∧
    (disproportionateBarRule { base with disproportionate := .yes }).supported = true ∧
    (psychiatricPlacementRule { base with unlawfulAct63 := .yes, section20State63 := .yes, overallAssessment63 := .yes, expectedSignificant63 := .yes, dangerousToPublic63 := .yes, committedActSignificant63 := .yes, disproportionate := .yes }).supported = false ∧
    (psychiatricPlacementRule { base with unlawfulAct63 := .yes, section21State63 := .yes, overallAssessment63 := .yes, expectedSignificant63 := .yes, dangerousToPublic63 := .yes, specialCircumstances63 := .yes }).supported = true ∧
    (psychiatricPlacementRule { base with unlawfulAct63 := .yes, section20State63 := .yes, overallAssessment63 := .yes, expectedSignificant63 := .yes, dangerousToPublic63 := .yes }).supported = false ∧
    openBranch (psychiatricPlacementRule { base with unlawfulAct63 := .yes, section20State63 := .yes, overallAssessment63 := .yes, expectedSignificant63 := .unknown, dangerousToPublic63 := .yes, committedActSignificant63 := .yes }) = true := by
  decide

theorem addictionCases :
    (addictionPlacementRule { base with hang64 := .yes, actDueToHang64 := .yes, dangerFromHang64 := .yes, concreteProspect64 := .yes }).supported = true ∧
    (addictionPlacementRule { base with hang64 := .yes, actDueToHang64 := .yes, dangerFromHang64 := .yes }).supported = false ∧
    (addictionPlacementRule { base with hang64 := .yes, actDueToHang64 := .yes, dangerFromHang64 := .yes, concreteProspect64 := .yes, disproportionate := .yes }).supported = false ∧
    (addictionDurationCapRule { base with addictionPlacementOrdered := .yes, addictionDurationMonths := some 24 }).supported = true ∧
    (addictionDurationCapRule { base with addictionPlacementOrdered := .yes, addictionDurationMonths := some 25 }).supported = false ∧
    openBranch (addictionDurationCapRule { base with addictionPlacementOrdered := .yes }) = true := by
  decide

theorem preventiveCases :
    (preventiveAbs1Rule { base with newOffenceQualifying66 := .yes, newSentenceMonths66 := some 36, priorConvictionsTwice66 := .yes, priorCustody66 := .yes, hangDangerous66 := .yes }).supported = true ∧
    (preventiveAbs1Rule { base with newOffenceQualifying66 := .yes, newSentenceMonths66 := some 23, priorConvictionsTwice66 := .yes, priorCustody66 := .yes, hangDangerous66 := .yes }).supported = false ∧
    openBranch (preventiveAbs1Rule { base with newOffenceQualifying66 := .yes, priorConvictionsTwice66 := .yes, priorCustody66 := .yes, hangDangerous66 := .yes }) = true ∧
    (preventiveAbs2Rule { base with threeOffences66 := .yes, newSentenceMonths66 := some 36, hangDangerous66 := .yes }).supported = true ∧
    (preventiveAbs1Rule { base with threeOffences66 := .yes, newSentenceMonths66 := some 36, hangDangerous66 := .yes }).supported = false ∧
    (preventiveAbs3Rule { base with abs3Offence66 := .yes, newSentenceMonths66 := some 24, abs3PriorThreeYears66 := .yes, priorCustody66 := .yes, hangDangerous66 := .yes }).supported = true := by
  decide

theorem reservationAndSubsequentCases :
    (reservationAbs1Rule { base with abs3Offence66 := .yes, otherAbs3ExceptNr4_66a := .yes, nr4Likely66a := .yes }).supported = true ∧
    (reservationAbs1Rule { base with abs3Offence66 := .yes, otherAbs3ExceptNr4_66a := .yes }).supported = false ∧
    (reservationAbs2Rule { base with seriousCrimes66a := .yes, newSentenceMonths66 := some 60, section66NotFulfilled66a := .yes, nr4CertainOrLikely66a := .yes }).supported = true ∧
    (reservationAbs2Rule { base with seriousCrimes66a := .yes, newSentenceMonths66 := some 59, section66NotFulfilled66a := .yes, nr4CertainOrLikely66a := .yes }).supported = false ∧
    (subsequentPreventiveRule { base with erledigtWithoutState66b := .yes, qualifyingHistory66b := .yes, highProbability66b := .yes }).supported = true ∧
    (subsequentPreventiveRule { base with erledigtWithoutState66b := .yes, qualifyingHistory66b := .yes }).supported = false := by
  decide

theorem orderAndExecutionCases :
    (catalogueRule { base with measureKind := some 6 }).supported = true ∧
    (catalogueRule { base with measureKind := some 7 }).supported = false ∧
    openBranch (catalogueRule base) = true ∧
    (measureBeforeSentenceRule { base with placementBesidePrison67 := .yes }).supported = true ∧
    (sentenceBeforeMeasureRule { base with placementBesidePrison67 := .yes, sentenceFirstEasier67 := .yes }).supported = true ∧
    (measureBeforeSentenceRule { base with placementBesidePrison67 := .yes, sentenceFirstEasier67 := .yes }).supported = false ∧
    (transferMeasureRule { base with orderedInstitutionalPlacement := .yes, resocialisationBetter67a := .yes }).supported = true ∧
    (simultaneousSuspensionRule { base with orderedInstitutionalPlacement := .yes, specialCircumstances67b := .yes }).supported = true ∧
    (simultaneousSuspensionRule { base with orderedInstitutionalPlacement := .yes, specialCircumstances67b := .yes, remainingPrison67b := .yes }).supported = false ∧
    (laterStartSuspensionRule { base with laterStart67c := .yes }).supported = true ∧
    (suspensionFurtherExecutionRule { base with noFurtherSignificant67d := .yes }).supported = true ∧
    (reviewPlacementRule { base with review67e := .yes }).supported = true ∧
    (earlierAddictionOrderRule { base with addictionPlacementOrdered := .yes, earlierAddictionOrder67f := .yes }).supported = true ∧
    (revocationRule { base with revocation67g := .yes }).supported = true ∧
    (crisisInterventionRule { base with crisis67h := .yes }).supported = true := by
  decide

private def exampleCase (id description : String) (facts : Facts) : PackageCase :=
  { id, description, findings := (branches facts).map (Branch.map Outcome.text), asOf := some facts.asOf }

def package : Package := {
  id := "measures"
  title := "Maßregeln der Besserung und Sicherung: Katalog, Verhältnismäßigkeit, Unterbringung und Sicherungsverwahrung (§§ 61 bis 67h)"
  cases := [
    exampleCase "me-catalogue-kind-two"
      "Die Maßregel ist die Nummer zwei des Katalogs des § 61; weitere Feststellungen folgen der Ausgangslage."
      { base with measureKind := some 2 },
    exampleCase "me-catalogue-kind-outside"
      "Die angegebene Maßregelnummer liegt außerhalb des Katalogs des § 61."
      { base with measureKind := some 7 },
    exampleCase "me-no-findings-base"
      "Keine Maßregelnummer und keine Voraussetzung ist festgestellt; die Verhältnismäßigkeit ist verneint."
      base,
    exampleCase "me-disproportionate-bar-psychiatric"
      "Alle Voraussetzungen des § 63 liegen vor, die Maßregel steht aber außer Verhältnis."
      { base with unlawfulAct63 := .yes, section20State63 := .yes, overallAssessment63 := .yes, expectedSignificant63 := .yes, dangerousToPublic63 := .yes, committedActSignificant63 := .yes, disproportionate := .yes },
    exampleCase "me-psychiatric-section20"
      "Rechtswidrige Tat im Zustand der Schuldunfähigkeit (§ 20); Gesamtwürdigung, Prognose erheblicher Taten und Gefährlichkeit sind festgestellt, die Begangtat ist erheblich und die Maßregel ist nicht unverhältnismäßig."
      { base with unlawfulAct63 := .yes, section20State63 := .yes, overallAssessment63 := .yes, expectedSignificant63 := .yes, dangerousToPublic63 := .yes, committedActSignificant63 := .yes },
    exampleCase "me-psychiatric-section21-special"
      "Rechtswidrige Tat im Zustand der verminderten Schuldfähigkeit (§ 21); die Begangtat ist nicht erheblich, besondere Umstände rechtfertigen jedoch die Erwartung weiterer erheblicher Taten."
      { base with unlawfulAct63 := .yes, section21State63 := .yes, overallAssessment63 := .yes, expectedSignificant63 := .yes, dangerousToPublic63 := .yes, specialCircumstances63 := .yes },
    exampleCase "me-psychiatric-not-significant-no-special"
      "Rechtswidrige Tat im Zustand der Schuldunfähigkeit (§ 20) mit Gesamtwürdigung und Prognose; die Begangtat ist nicht erheblich und besondere Umstände sind nicht festgestellt."
      { base with unlawfulAct63 := .yes, section20State63 := .yes, overallAssessment63 := .yes, expectedSignificant63 := .yes, dangerousToPublic63 := .yes },
    exampleCase "me-psychiatric-prognosis-open"
      "Ob erhebliche rechtswidrige Taten zu erwarten sind, ist ungeklärt; die übrigen Voraussetzungen des § 63 liegen vor."
      { base with unlawfulAct63 := .yes, section20State63 := .yes, overallAssessment63 := .yes, expectedSignificant63 := .unknown, dangerousToPublic63 := .yes, committedActSignificant63 := .yes },
    exampleCase "me-addiction-placement"
      "Hang mit Substanzkonsumstörung, überwiegend auf dem Hang beruhende Tat, Gefahr erheblicher Taten infolge des Hanges und konkrete Aussicht auf Heilung oder Bewahrung vor Rückfall sind festgestellt; die Dauer beträgt vierundzwanzig Monate."
      { base with hang64 := .yes, actDueToHang64 := .yes, dangerFromHang64 := .yes, concreteProspect64 := .yes, addictionPlacementOrdered := .yes, addictionDurationMonths := some 24 },
    exampleCase "me-addiction-no-prospect"
      "Hang, Tatbezug und Gefahr des § 64 liegen vor; eine konkrete Aussicht auf Heilung oder Bewahrung vor Rückfall ist nicht festgestellt."
      { base with hang64 := .yes, actDueToHang64 := .yes, dangerFromHang64 := .yes },
    exampleCase "me-addiction-duration-over-cap"
      "Die Unterbringung in einer Entziehungsanstalt ist angeordnet und dauert fünfundzwanzig Monate."
      { base with addictionPlacementOrdered := .yes, addictionDurationMonths := some 25 },
    exampleCase "me-preventive-abs1"
      "Neue vorsätzliche Tat mit sechsunddreißig Monaten, zweimalige Vorverurteilung zu je mindestens einem Jahr, mindestens zwei Jahre Vorvollzug und Hangprognose des § 66 Absatz 1 sind festgestellt."
      { base with newOffenceQualifying66 := .yes, newSentenceMonths66 := some 36, priorConvictionsTwice66 := .yes, priorCustody66 := .yes, hangDangerous66 := .yes },
    exampleCase "me-preventive-abs2"
      "Drei Taten mit je mindestens einem Jahr Verwirkung, Verurteilung zu sechsunddreißig Monaten und Hangprognose liegen vor; frühere Verurteilungen oder Freiheitsentziehungen sind nicht festgestellt."
      { base with threeOffences66 := .yes, newSentenceMonths66 := some 36, hangDangerous66 := .yes },
    exampleCase "me-preventive-abs3"
      "Tat des § 66 Absatz 3 Satz 1 mit vierundzwanzig Monaten, frühere Verurteilung zu mindestens drei Jahren, Vorvollzug und Hangprognose sind festgestellt."
      { base with abs3Offence66 := .yes, newSentenceMonths66 := some 24, abs3PriorThreeYears66 := .yes, priorCustody66 := .yes, hangDangerous66 := .yes },
    exampleCase "me-reservation-abs1"
      "Verurteilung wegen einer Tat des § 66 Absatz 3 Satz 1 und die übrigen Voraussetzungen des § 66 Absatz 3 liegen vor; Nummer 4 ist nicht mit hinreichender Sicherheit feststellbar, aber wahrscheinlich."
      { base with abs3Offence66 := .yes, otherAbs3ExceptNr4_66a := .yes, nr4Likely66a := .yes },
    exampleCase "me-reservation-abs2"
      "Verurteilung zu sechzig Monaten wegen schwerer Verbrechen, § 66 ist nicht erfüllt und Nummer 4 ist mit hinreichender Sicherheit feststellbar oder zumindest wahrscheinlich."
      { base with seriousCrimes66a := .yes, newSentenceMonths66 := some 60, section66NotFulfilled66a := .yes, nr4CertainOrLikely66a := .yes },
    exampleCase "me-subsequent-66b"
      "Die Unterbringung nach § 63 ist für erledigt erklärt worden, weil der Zustand nicht bestanden hat; die Vorgeschichte des § 66b Nummer 1 und die hohe Wahrscheinlichkeit erheblicher Taten sind festgestellt."
      { base with erledigtWithoutState66b := .yes, qualifyingHistory66b := .yes, highProbability66b := .yes },
    exampleCase "me-measure-before-sentence"
      "Die Unterbringung nach §§ 63 und 64 wird neben einer Freiheitsstrafe angeordnet; eine Bestimmung, die Strafe zuerst zu vollziehen, ist nicht festgestellt."
      { base with placementBesidePrison67 := .yes },
    exampleCase "me-sentence-before-measure"
      "Die Unterbringung wird neben einer Freiheitsstrafe angeordnet und der Zweck der Maßregel wird leichter erreicht, wenn die Strafe oder ein Teil vorher vollzogen wird."
      { base with placementBesidePrison67 := .yes, sentenceFirstEasier67 := .yes },
    exampleCase "me-suspension-transfer-review"
      "Institutionelle Unterbringung ist angeordnet; Überweisung, gleichzeitige Aussetzung zur Bewährung, Aussetzung der weiteren Vollstreckung und fällige Prüfung sind festgestellt, eine noch zu verbüßende Freiheitsstrafe ist verneint."
      { base with orderedInstitutionalPlacement := .yes, resocialisationBetter67a := .yes, specialCircumstances67b := .yes, noFurtherSignificant67d := .yes, review67e := .yes },
    exampleCase "me-later-revocation-crisis"
      "Späterer Beginn, frühere Entziehungsanordnung, Widerrufsgrund und Krisenintervention sind festgestellt."
      { base with laterStart67c := .yes, addictionPlacementOrdered := .yes, earlierAddictionOrder67f := .yes, revocation67g := .yes, crisis67h := .yes }] }

end GermanLegalLean.StGB.Measures
