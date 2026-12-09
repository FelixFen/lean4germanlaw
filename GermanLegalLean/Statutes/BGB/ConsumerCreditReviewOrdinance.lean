import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.BGB.ConsumerCreditReviewOrdinance

abbrev authoritySource := "bgb.505e.1.joint-federal-ordinance-authority-without-bundesrat-consent"
abbrev factorsSource := "bgb.505e.2.1.repayment-capacity-assessment-factors"
abbrev methodsSource := "bgb.505e.2.2.procedures-obtaining-and-verification-of-information"

inductive Ministry where
  | federalFinance | federalJusticeAndConsumerProtection | other (name : String)
  deriving BEq, Repr

inductive Instrument where
  | jointStatutoryOrdinance | administrativeCircular | unilateralOrdinance | unknown | disputed
  deriving Repr

inductive LoanFamily where
  | mortgageConsumerLoan | generalConsumerLoan | other | unknown | disputed
  deriving Repr

inductive CreditingSubject where
  | section505a | section505b (subsection : Nat) | other (citation : String)
  deriving BEq, Repr

def CreditingSubject.covered : CreditingSubject → Bool
  | .section505a => true
  | .section505b p => 2 ≤ p && p ≤ 4
  | .other _ => false

inductive Topic where
  | performanceFactors | proceduresAndInformation | furtherCriteriaAndMethods (meaning : String) | unknown | disputed
  deriving Repr

structure ProposedGuideline where
  id : String
  asOf : Tick
  responsibleMinistries : List Ministry
  form : Instrument
  loans : LoanFamily
  implements : List CreditingSubject
  topic : Topic
  setContainsAllIssuingMinistries : Evidence := .unknown
  allCoveredProceduresAreIndividuallyIdentified : Evidence := .unknown
  applicableCurrentVersionEstablished : Evidence := .unknown
  concernsCriteriaAndMethodsOfCreditAssessment : Evidence := .unknown
  deriving Repr

private def fact (sr label : String) (value : Evidence) : Guard := .fact label value [sr]

def ProposedGuideline.issuedByBoth (g : ProposedGuideline) : Guard := .all [
  fact authoritySource "Die vollständig bezeugte Liste erfasst alle Stellen, die die beurteilte Rechtsverordnung gemeinsam erlassen sollen"
    (match g.setContainsAllIssuingMinistries with | .no => .unknown | other => other),
  if g.setContainsAllIssuingMinistries == .yes then
    .check "Der gemeinsame Ermächtigungsweg nennt das Bundesministerium der Finanzen und das Bundesministerium der Justiz und für Verbraucherschutz"
      (g.responsibleMinistries.eraseDups.length == 2 && g.responsibleMinistries.contains .federalFinance &&
        g.responsibleMinistries.contains .federalJusticeAndConsumerProtection)
  else .top]

def ProposedGuideline.fits (g : ProposedGuideline) : Guard := .all [
  .check "Genau beurteilte geplante Leitlinie ist bezeichnet" !g.id.isEmpty,
  fact authoritySource "Der archivierte § 505e ist für die beurteilte Zeit anwendbar"
    g.applicableCurrentVersionEstablished,
  g.issuedByBoth,
  fact authoritySource "Die genau bezeichnete Rechtsetzung ist als gemeinsame Rechtsverordnung eingeordnet"
    (match g.form with
     | .jointStatutoryOrdinance => .yes
     | .administrativeCircular | .unilateralOrdinance => .no | .unknown => .unknown | .disputed => .disputed),
  fact authoritySource "Leitlinien betreffen Kreditwürdigkeitsprüfung bei Immobiliar-Verbraucherdarlehensverträgen"
    (match g.loans with
     | .mortgageConsumerLoan => .yes | .generalConsumerLoan | .other => .no
     | .unknown => .unknown | .disputed => .disputed),
  fact authoritySource "Alle durch die konkret beurteilte Leitlinie ausgestalteten Verfahren sind bestimmt"
    (match g.allCoveredProceduresAreIndividuallyIdentified with | .no => .unknown | other => other),
  if g.allCoveredProceduresAreIndividuallyIdentified == .yes then
    .check "Erfasst sind die konkret bezeichneten Verfahren nach §§ 505a und 505b Abs. 2 bis 4"
      (!g.implements.isEmpty && g.implements.all CreditingSubject.covered)
  else .top,
  fact authoritySource "Inhalt der Leitlinie betrifft Kriterien und Methoden der gesetzlich bezeichneten Kreditwürdigkeitsprüfung"
    g.concernsCriteriaAndMethodsOfCreditAssessment]

def ProposedGuideline.topicMatches (g : ProposedGuideline) (factors : Bool) : Guard :=
  let sr := if factors then factorsSource else methodsSource
  fact sr "Inhalt erfüllt das konkret bezeichnete Beispiel für Leitlinien"
    (match g.topic with
     | .performanceFactors => if factors then .yes else .no
     | .proceduresAndInformation => if factors then .no else .yes
     | .furtherCriteriaAndMethods description => if description.isEmpty then .unknown else .no
     | .unknown => .unknown | .disputed => .disputed)

private def branch (id text source : String) (g : ProposedGuideline) (guard : Guard) : Branch String :=
  ⟨"consumer-credit-review-ordinance-" ++ id, [source], g.id, text, guard, none⟩

def delegatedAuthorityRule (g : ProposedGuideline) : Branch String :=
  branch "joint-statutory-ordinance-authority"
    "Die gemeinsame Rechtsverordnung zu den bezeichneten Kriterien und Methoden liegt im Ermächtigungsbereich des § 505e Satz 1. § 505e erfordert hierfür keine Zustimmung des Bundesrates."
    authoritySource g g.fits

def guidelineTopicRule (g : ProposedGuideline) (factors : Bool) : Branch String :=
  branch (if factors then "allowed-factor-guidance" else "allowed-procedure-and-information-guidance")
    (if factors then "Leitlinien dürfen die konkret bezeichneten Faktoren der voraussichtlichen Rückzahlungsfähigkeit ausgestalten."
     else "Leitlinien dürfen die konkret bezeichneten Verfahren sowie die Erhebung und Prüfung von Informationen ausgestalten.")
    (if factors then factorsSource else methodsSource) g (.all [g.fits, g.topicMatches factors])

namespace Examples

private def baseline : ProposedGuideline := {
  id := "Synthetischer gemeinsamer Regelungsentwurf",
  asOf := 1796850000,
  responsibleMinistries := [.federalFinance, .federalJusticeAndConsumerProtection],
  form := .jointStatutoryOrdinance,
  loans := .mortgageConsumerLoan,
  implements := [.section505a, .section505b 2, .section505b 3, .section505b 4],
  topic := .performanceFactors,
  setContainsAllIssuingMinistries := .yes,
  allCoveredProceduresAreIndividuallyIdentified := .yes,
  applicableCurrentVersionEstablished := .yes,
  concernsCriteriaAndMethodsOfCreditAssessment := .yes }
private def procedure := { baseline with topic := .proceduresAndInformation }
private def extra := { baseline with topic := .furtherCriteriaAndMethods "Rechtlich zugeordnete Bemessung eines haftungsbezogenen Prüfparameters" }
private def isOpen (b : Branch String) : Bool := !b.supported && !(b.guard.established false)

theorem exactJointAuthorityAndTheExamplesHaveDistinctScope :
    (delegatedAuthorityRule baseline).supported = true ∧
    (guidelineTopicRule baseline true).supported = true ∧
    (guidelineTopicRule procedure false).supported = true ∧
    (delegatedAuthorityRule extra).supported = true ∧
    (guidelineTopicRule extra true).guard.established false = true ∧
    (delegatedAuthorityRule { baseline with responsibleMinistries := [.federalFinance] }).guard.established false = true ∧
    (delegatedAuthorityRule { baseline with implements := [.section505b 1] }).guard.established false = true ∧
    (delegatedAuthorityRule { baseline with form := .administrativeCircular }).guard.established false = true ∧
    (delegatedAuthorityRule { baseline with loans := .generalConsumerLoan }).guard.established false = true ∧
    isOpen (delegatedAuthorityRule { baseline with allCoveredProceduresAreIndividuallyIdentified := .no }) = true ∧
    isOpen (delegatedAuthorityRule { baseline with setContainsAllIssuingMinistries := .no }) = true ∧
    isOpen (delegatedAuthorityRule { baseline with setContainsAllIssuingMinistries := .unknown }) = true := by decide

private def demo (id text : String) (g : ProposedGuideline) (findings : List (Branch String)) : PackageCase :=
  ⟨"VO-" ++ id, text, findings, some g.asOf, [],
    ["Geprüft wird die gesetzliche Ermächtigung für einen synthetischen Entwurf. Wortlaut, Geltungsbeginn und konkrete Rechtsfolgen einer erlassenen Verordnung bleiben eigenständig."]⟩

def package : Package := {
  id := "consumer-credit-review-ordinance"
  title := "Bundesermächtigung zu Leitlinien der Kreditwürdigkeitsprüfung (§ 505e BGB)"
  cases := [
    demo "GEMEINSAME-FAKTORENLEITLINIE" "Die beiden genannten Bundesministerien wollen gemeinsam eine Verordnung zu Faktoren der Rückzahlungsfähigkeit im Immobiliar-Verbraucherdarlehen erlassen."
      baseline [delegatedAuthorityRule baseline, guidelineTopicRule baseline true],
    demo "VERFAHREN-UND-INFORMATIONSERHEBUNG" "Der gemeinsame Entwurf konkretisiert die in den bezeichneten Vorschriften geregelte Prüfung und Einholung der Informationen."
      procedure [delegatedAuthorityRule procedure, guidelineTopicRule procedure false],
    demo "WEITERER-ZUGEORDNETER-METHODENPUNKT" "Eine weitere Leitlinie im ausdrücklich belegten Bereich der Kriterien und Methoden wird mit den beiden gesetzlichen Beispielen verglichen."
      extra [delegatedAuthorityRule extra, guidelineTopicRule extra true],
    let g := { baseline with responsibleMinistries := [.federalFinance] }
    demo "NUR-EIN-MINISTERIUM" "Das Bundesministerium der Finanzen soll allein die konkret untersuchte Verordnung erlassen."
      g [delegatedAuthorityRule g],
    let g := { baseline with implements := [.section505b 1] }
    demo "ABSATZ-EINS-AUSSERHALB-DES-VERWEISES" "Der Entwurf ist ausschließlich § 505b Abs. 1 zugeordnet."
      g [delegatedAuthorityRule g],
    let g := { baseline with loans := .generalConsumerLoan }
    demo "NUR-ALLGEMEIN-VERBRAUCHERDARLEHEN" "Der zu prüfende Entwurf richtet sich ausschließlich auf Allgemein-Verbraucherdarlehen."
      g [delegatedAuthorityRule g],
    let g := { baseline with setContainsAllIssuingMinistries := .unknown }
    demo "MITWIRKENDE-URHEBER-OFFEN" "Die konkrete Verordnungsakte ist bezeichnet. Welche Stellen die Verordnung gemeinsam erlassen sollen, ist noch offen."
      g [delegatedAuthorityRule g],
    let g := { baseline with allCoveredProceduresAreIndividuallyIdentified := .no }
    demo "REGELUNGSGEGENSTAENDE-UNVOLLSTAENDIG" "Die beigebrachte Liste der vorgesehenen konkreten Regelungsgegenstände ist bekannt unvollständig."
      g [delegatedAuthorityRule g]]
}

end Examples

def package : Package := Examples.package

end GermanLegalLean.BGB.ConsumerCreditReviewOrdinance
