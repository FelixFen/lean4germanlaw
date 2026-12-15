import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.GmbHG.ManagingDirectors

open BGB (Branch Package PackageCase)

abbrev sixOneSource := "gmbh.6.1.1.at-least-one-director"
abbrev sixTwoOneSource := "gmbh.6.2.1.natural-fully-capable-only"
abbrev sixTwoNo1Source := "gmbh.6.2.2.no1.guardianship-reservation-exclusion"
abbrev sixTwoNo2Source := "gmbh.6.2.2.no2.professional-ban-matching-purpose"
abbrev sixTwoNo3Source := "gmbh.6.2.2.no3.conviction-exclusion"
abbrev sixThreeTwoSource := "gmbh.6.3.2.appointment-in-contract-or-third-section"
abbrev sixFiveSource := "gmbh.6.5.1.entrustment-to-ineligible-liability"
abbrev thirtyFiveOneOneSource := "gmbh.35.1.1.representation-by-directors"
abbrev thirtyFiveOneTwoSource := "gmbh.35.1.2.leaderless-shareholder-representation"
abbrev thirtyFiveTwoOneSource := "gmbh.35.2.1.joint-representation-by-default"
abbrev thirtySevenOneSource := "gmbh.37.1.1.internal-representation-limits"
abbrev thirtySevenTwoSource := "gmbh.37.2.1.limit-ineffective-against-third-parties"
abbrev thirtyEightOneSource := "gmbh.38.1.1.revocation-at-any-time"
abbrev thirtyEightTwoOneSource := "gmbh.38.2.1.restriction-to-important-grounds"
abbrev thirtyEightThreeOneSource := "gmbh.38.3.1.provisional-revocation-request"
abbrev fortyThreeOneSource := "gmbh.43.1.1.duty-of-a-prudent-businessperson"
abbrev fortyThreeTwoSource := "gmbh.43.2.1.breach-of-duty-liability"
abbrev fortyThreeThreeOneSource := "gmbh.43.3.1.capital-maintenance-and-own-share-liability"
abbrev fortyThreeThreeThreeSource := "gmbh.43.3.3.resolution-does-not-remove-creditor-need-liability"
abbrev fortyThreeFourSource := "gmbh.43.4.1.five-year-limitation"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]

/-- Sachverhalt zu Bestellung, Vertretung, Widerruf und Haftung des Geschäftsführers.
    Unbestimmte Rechtsbegriffe sind Evidence-Prämissen; Zeiträume und Zählungen sind Nat. -/
structure Facts where
  person : String := "Kandidatin K"
  gfCount : Nat := 1
  directorCount : Nat := 1
  otherDirectorCount : Nat := 0
  naturalFullyCapable : Evidence := .unknown
  einwilligungsvorbehalt : Evidence := .unknown
  berufsverbot : Evidence := .unknown
  berufsverbotMatchesPurpose : Evidence := .unknown
  convictedNr3 : Evidence := .unknown
  sentenceYears : Nat := 0
  yearsSinceFinalJudgment : Nat := 0
  detentionYears : Nat := 0
  detentionNotCounted : Evidence := .unknown
  appointmentInContractOrThirdSection : Evidence := .unknown
  entrustedToIneligible : Evidence := .unknown
  entrustedFault : Evidence := .unknown
  breachByEntrusted : Evidence := .unknown
  damageFromEntrusting : Evidence := .unknown
  noDirectorLeaderless : Evidence := .unknown
  contractOtherwise : Evidence := .unknown
  internalLimit : Evidence := .unknown
  againstThirdParty : Evidence := .unknown
  contractRestrictsRevocation : Evidence := .unknown
  compensationPreserved : Evidence := .unknown
  importantGround : Evidence := .unknown
  grossBreachOrInability : Evidence := .unknown
  temporaryIncapacityGround : Evidence := .unknown
  appliedCare : Evidence := .unknown
  breachOfDuty : Evidence := .unknown
  damageFromBreach : Evidence := .unknown
  paymentContraryTo30 : Evidence := .unknown
  ownShareAcquisitionSection33 : Evidence := .unknown
  resolutionFollowed : Evidence := .unknown
  creditorNeed : Evidence := .unknown
  elapsedYears : Nat := 0
  deriving Repr

/-- Seit Rechtskraft berücksichtigte Jahre: bei festgestellter Nichtberücksichtigung
    wird die in einer Anstalt verbrachte Zeit abgezogen. -/
def Facts.effectiveYearsSinceJudgment (f : Facts) : Nat :=
  if f.detentionNotCounted == .yes then f.yearsSinceFinalJudgment - f.detentionYears
  else f.yearsSinceFinalJudgment

/-! ## § 6 Geschäftsführer -/

def companyDirectorRule (f : Facts) : Branch String :=
  ⟨"gmbh-6-company-director", [sixOneSource], f.person,
    "Die Gesellschaft hat mindestens einen Geschäftsführer.",
    .check "Die Gesellschaft hat mindestens einen Geschäftsführer" (f.gfCount >= 1), none⟩

def appointableRule (f : Facts) : Branch String :=
  ⟨"gmbh-6-appointable", [sixTwoOneSource, sixTwoNo1Source, sixTwoNo2Source, sixTwoNo3Source, sixThreeTwoSource], f.person,
    "Die Person kann zum Geschäftsführer bestellt werden.",
    .all [
      fact sixTwoOneSource "Die Person ist eine natürliche, unbeschränkt geschäftsfähige Person" f.naturalFullyCapable,
      .deny (fact sixTwoNo1Source "Die Person unterliegt als Betreuter einem Einwilligungsvorbehalt" f.einwilligungsvorbehalt),
      .deny (.all [
        fact sixTwoNo2Source "Ein gerichtliches oder behördliches Berufverbot liegt vor" f.berufsverbot,
        fact sixTwoNo2Source "Der Unternehmensgegenstand stimmt ganz oder teilweise mit dem Gegenstand des Verbots überein" f.berufsverbotMatchesPurpose]),
      .deny (.all [
        fact sixTwoNo3Source "Verurteilung wegen einer der in Nummer 3 genannten vorsätzlichen Straftaten" f.convictedNr3,
        fact sixTwoNo3Source "Die in Anstalt verbrachte Zeit wird bei den fünf Jahren nicht eingerechnet" f.detentionNotCounted,
        .check "Die Freiheitsstrafe beträgt mindestens ein Jahr" (f.sentenceYears >= 1),
        .check "Seit der Rechtskraft sind weniger als fünf Jahre vergangen" (f.effectiveYearsSinceJudgment < 5)]),
      fact sixThreeTwoSource "Die Bestellung erfolgt im Gesellschaftsvertrag oder nach dem dritten Abschnitt" f.appointmentInContractOrThirdSection],
    none⟩

def excludedRule (f : Facts) : Branch String :=
  ⟨"gmbh-6-excluded", [sixTwoOneSource, sixTwoNo1Source, sixTwoNo2Source, sixTwoNo3Source], f.person,
    "Die Person kann nicht Geschäftsführer sein.",
    .any [
      .deny (fact sixTwoOneSource "Die Person ist eine natürliche, unbeschränkt geschäftsfähige Person" f.naturalFullyCapable),
      fact sixTwoNo1Source "Die Person unterliegt als Betreuter einem Einwilligungsvorbehalt" f.einwilligungsvorbehalt,
      .all [
        fact sixTwoNo2Source "Ein gerichtliches oder behördliches Berufverbot liegt vor" f.berufsverbot,
        fact sixTwoNo2Source "Der Unternehmensgegenstand stimmt ganz oder teilweise mit dem Gegenstand des Verbots überein" f.berufsverbotMatchesPurpose],
      .all [
        fact sixTwoNo3Source "Verurteilung wegen einer der in Nummer 3 genannten vorsätzlichen Straftaten" f.convictedNr3,
        fact sixTwoNo3Source "Die in Anstalt verbrachte Zeit wird bei den fünf Jahren nicht eingerechnet" f.detentionNotCounted,
        .check "Die Freiheitsstrafe beträgt mindestens ein Jahr" (f.sentenceYears >= 1),
        .check "Seit der Rechtskraft sind weniger als fünf Jahre vergangen" (f.effectiveYearsSinceJudgment < 5)]],
    none⟩

def entrustLiabilityRule (f : Facts) : Branch String :=
  ⟨"gmbh-6-entrustment-liability", [sixFiveSource], f.person,
    "Die Gesellschafter haften solidarisch für den Schaden aus der Überlassung der Geschäftsführung an eine nicht zur Geschäftsführung berufene Person.",
    .all [
      fact sixFiveSource "Gesellschafter überlassen einer Person, die nicht Geschäftsführer sein kann, die Führung der Geschäfte" f.entrustedToIneligible,
      fact sixFiveSource "Die Überlassung geschieht vorsätzlich oder grob fahrlässig" f.entrustedFault,
      fact sixFiveSource "Diese Person verletzt ihre Obliegenheiten gegenüber der Gesellschaft" f.breachByEntrusted,
      fact sixFiveSource "Der Gesellschaft entsteht dadurch ein Schaden" f.damageFromEntrusting],
    none⟩

/-! ## § 35 Vertretung der Gesellschaft -/

def representationRule (f : Facts) : Branch String :=
  ⟨"gmbh-35-representation", [thirtyFiveOneOneSource], f.person,
    "Die Gesellschaft wird durch die Geschäftsführer gerichtlich und außergerichtlich vertreten.",
    .check "Mindestens ein Geschäftsführer ist bestellt" (f.gfCount >= 1), none⟩

def leaderlessRepresentationRule (f : Facts) : Branch String :=
  ⟨"gmbh-35-leaderless-representation", [thirtyFiveOneTwoSource], f.person,
    "Bei Führungslosigkeit wird die Gesellschaft durch die Gesellschafter für Erklärungen und Zustellungen vertreten.",
    .all [
      .check "Die Gesellschaft hat keinen Geschäftsführer" (f.gfCount == 0),
      fact thirtyFiveOneTwoSource "Die Gesellschaft ist führungslos" f.noDirectorLeaderless],
    none⟩

def jointRepresentationRule (f : Facts) : Branch String :=
  ⟨"gmbh-35-joint-representation", [thirtyFiveTwoOneSource], f.person,
    "Mehrere Geschäftsführer sind nur gemeinschaftlich zur Vertretung der Gesellschaft befugt.",
    .all [
      .check "Mindestens zwei Geschäftsführer sind bestellt" (f.directorCount >= 2),
      .deny (fact thirtyFiveTwoOneSource "Der Gesellschaftsvertrag bestimmt etwas anderes" f.contractOtherwise)],
    none⟩

def singleRepresentationRule (f : Facts) : Branch String :=
  ⟨"gmbh-35-single-representation", [thirtyFiveTwoOneSource], f.person,
    "Ein Geschäftsführer vertritt die Gesellschaft allein, weil der Gesellschaftsvertrag etwas anderes bestimmt.",
    .all [
      .check "Mindestens zwei Geschäftsführer sind bestellt" (f.directorCount >= 2),
      fact thirtyFiveTwoOneSource "Der Gesellschaftsvertrag bestimmt etwas anderes" f.contractOtherwise],
    none⟩

/-! ## § 37 Beschränkungen der Vertretungsbefugnis -/

def internalLimitRule (f : Facts) : Branch String :=
  ⟨"gmbh-37-internal-limit", [thirtySevenOneSource], f.person,
    "Die Geschäftsführer müssen gegenüber der Gesellschaft die festgesetzten Beschränkungen ihrer Vertretungsbefugnis einhalten.",
    fact thirtySevenOneSource "Eine Beschränkung der Vertretungsbefugnis ist durch Gesellschaftsvertrag oder Gesellschafterbeschluss festgesetzt" f.internalLimit,
    none⟩

def thirdPartyLimitRule (f : Facts) : Branch String :=
  ⟨"gmbh-37-third-party-limit", [thirtySevenOneSource, thirtySevenTwoSource], f.person,
    "Die Beschränkung der Vertretungsbefugnis hat gegenüber dritten Personen keine rechtliche Wirkung.",
    .all [
      fact thirtySevenOneSource "Eine Beschränkung der Vertretungsbefugnis ist durch Gesellschaftsvertrag oder Gesellschafterbeschluss festgesetzt" f.internalLimit,
      fact thirtySevenTwoSource "Die Beschränkung wird gegenüber einer dritten Person geltend gemacht" f.againstThirdParty],
    none⟩

/-! ## § 38 Widerruf der Bestellung -/

def revocationAnytimeRule (f : Facts) : Branch String :=
  ⟨"gmbh-38-revocation-anytime", [thirtyEightOneSource, thirtyEightTwoOneSource], f.person,
    "Die Bestellung ist jederzeit widerruflich; Entschädigungsansprüche aus bestehenden Verträgen bleiben unberührt.",
    .all [
      .deny (fact thirtyEightTwoOneSource "Der Gesellschaftsvertrag beschränkt den Widerruf auf wichtige Gründe" f.contractRestrictsRevocation),
      fact thirtyEightOneSource "Entschädigungsansprüche aus bestehenden Verträgen bleiben vom Widerruf unberührt" f.compensationPreserved],
    none⟩

def revocationRestrictedRule (f : Facts) : Branch String :=
  ⟨"gmbh-38-revocation-restricted", [thirtyEightTwoOneSource], f.person,
    "Der Widerruf ist nur zulässig, wenn ein wichtiger Grund ihn notwendig macht.",
    .all [
      fact thirtyEightTwoOneSource "Der Gesellschaftsvertrag beschränkt den Widerruf auf wichtige Gründe" f.contractRestrictsRevocation,
      fact thirtyEightTwoOneSource "Ein wichtiger Grund macht den Widerruf notwendig" f.importantGround,
      fact thirtyEightTwoOneSource "Grobe Pflichtverletzung oder Unfähigkeit zur ordnungsmäßigen Geschäftsführung liegt vor" f.grossBreachOrInability],
    none⟩

def revocationBlockedRule (f : Facts) : Branch String :=
  ⟨"gmbh-38-revocation-blocked", [thirtyEightTwoOneSource], f.person,
    "Der Widerruf ist wegen der vertraglichen Beschränkung ohne wichtigen Grund nicht zulässig.",
    .all [
      fact thirtyEightTwoOneSource "Der Gesellschaftsvertrag beschränkt den Widerruf auf wichtige Gründe" f.contractRestrictsRevocation,
      .deny (fact thirtyEightTwoOneSource "Ein wichtiger Grund macht den Widerruf notwendig" f.importantGround)],
    none⟩

def provisionalRevocationRequestRule (f : Facts) : Branch String :=
  ⟨"gmbh-38-provisional-request", [thirtyEightThreeOneSource], f.person,
    "Der Geschäftsführer kann um Widerruf seiner Bestellung ersuchen, wenn er vorübergehend wegen Mutterschutz, Elternzeit, Pflege eines Familienangehörigen oder Krankheit an der Amtspflicht gehindert ist und mindestens ein weiterer Geschäftsführer bestellt ist.",
    .all [
      fact thirtyEightThreeOneSource "Vorübergehende Verhinderung wegen Mutterschutz, Elternzeit, Pflege eines Familienangehörigen oder Krankheit" f.temporaryIncapacityGround,
      .check "Mindestens ein weiterer Geschäftsführer ist bestellt" (f.otherDirectorCount >= 1)],
    none⟩

/-! ## § 43 Haftung der Geschäftsführer -/

def careCompliedRule (f : Facts) : Branch String :=
  ⟨"gmbh-43-care-complied", [fortyThreeOneSource], f.person,
    "Die Sorgfalt eines ordentlichen Geschäftsmannes wurde angewandt.",
    fact fortyThreeOneSource "Die Sorgfalt eines ordentlichen Geschäftsmannes wurde angewandt" f.appliedCare,
    none⟩

def liabilityRule (f : Facts) : Branch String :=
  ⟨"gmbh-43-liability", [fortyThreeOneSource, fortyThreeTwoSource, fortyThreeFourSource], f.person,
    "Die Geschäftsführer haften solidarisch für den entstandenen Schaden.",
    .all [
      .deny (fact fortyThreeOneSource "Die Sorgfalt eines ordentlichen Geschäftsmannes wurde angewandt" f.appliedCare),
      fact fortyThreeTwoSource "Die Geschäftsführer verletzen ihre Obliegenheiten" f.breachOfDuty,
      fact fortyThreeTwoSource "Der Gesellschaft entsteht ein Schaden" f.damageFromBreach,
      .check "Der Anspruch ist noch nicht verjährt" (f.elapsedYears < 5)],
    none⟩

def specialLiabilityRule (f : Facts) : Branch String :=
  ⟨"gmbh-43-special-liability", [fortyThreeThreeOneSource], f.person,
    "Zum Ersatz verpflichtet ist, wer § 30 zuwider aus dem zur Erhaltung des Stammkapitals erforderlichen Vermögen zahlt oder § 33 zuwider eigene Geschäftsanteile erwirbt.",
    .all [
      .any [
        fact fortyThreeThreeOneSource "Zahlung entgegen § 30 aus dem zur Erhaltung des Stammkapitals erforderlichen Vermögen" f.paymentContraryTo30,
        fact fortyThreeThreeOneSource "Erwerb eigener Geschäftsanteile entgegen § 33" f.ownShareAcquisitionSection33],
      .check "Der Anspruch ist noch nicht verjährt" (f.elapsedYears < 5)],
    none⟩

def resolutionCreditorRule (f : Facts) : Branch String :=
  ⟨"gmbh-43-resolution-creditor", [fortyThreeTwoSource, fortyThreeThreeThreeSource], f.person,
    "Die Befolgung eines Gesellschafterbeschlusses hebt die Ersatzpflicht insoweit nicht auf, als der Ersatz zur Befriedigung der Gläubiger erforderlich ist.",
    .all [
      fact fortyThreeThreeThreeSource "Die Geschäftsführer handelten in Befolgung eines Beschlusses der Gesellschafter" f.resolutionFollowed,
      fact fortyThreeThreeThreeSource "Der Ersatz ist zur Befriedigung der Gläubiger der Gesellschaft erforderlich" f.creditorNeed,
      fact fortyThreeTwoSource "Die Geschäftsführer verletzen ihre Obliegenheiten" f.breachOfDuty,
      fact fortyThreeTwoSource "Der Gesellschaft entsteht ein Schaden" f.damageFromBreach,
      .check "Der Anspruch ist noch nicht verjährt" (f.elapsedYears < 5)],
    none⟩

def limitationRule (f : Facts) : Branch String :=
  ⟨"gmbh-43-limitation", [fortyThreeTwoSource, fortyThreeFourSource], f.person,
    "Der Anspruch aus der Pflichtverletzung ist noch nicht verjährt.",
    .all [
      fact fortyThreeTwoSource "Die Geschäftsführer verletzen ihre Obliegenheiten" f.breachOfDuty,
      .check "Weniger als fünf Jahre sind vergangen" (f.elapsedYears < 5)],
    none⟩

/-! ## Fallbefunde -/

def findings (f : Facts) : List (Branch String) :=
  [companyDirectorRule f, appointableRule f, excludedRule f, entrustLiabilityRule f,
    representationRule f, leaderlessRepresentationRule f, jointRepresentationRule f, singleRepresentationRule f,
    internalLimitRule f, thirdPartyLimitRule f, revocationAnytimeRule f, revocationRestrictedRule f,
    revocationBlockedRule f, provisionalRevocationRequestRule f, careCompliedRule f, liabilityRule f,
    specialLiabilityRule f, resolutionCreditorRule f, limitationRule f]

namespace Examples

private def base : Facts := {
  person := "Kandidatin K"
  gfCount := 1
  directorCount := 1
  otherDirectorCount := 0
  naturalFullyCapable := .yes
  einwilligungsvorbehalt := .no
  berufsverbot := .no
  berufsverbotMatchesPurpose := .no
  convictedNr3 := .no
  sentenceYears := 0
  yearsSinceFinalJudgment := 0
  detentionYears := 0
  detentionNotCounted := .no
  appointmentInContractOrThirdSection := .yes
  entrustedToIneligible := .no
  entrustedFault := .no
  breachByEntrusted := .no
  damageFromEntrusting := .no
  noDirectorLeaderless := .no
  contractOtherwise := .no
  internalLimit := .no
  againstThirdParty := .no
  contractRestrictsRevocation := .no
  compensationPreserved := .yes
  importantGround := .no
  grossBreachOrInability := .no
  temporaryIncapacityGround := .no
  appliedCare := .yes
  breachOfDuty := .no
  damageFromBreach := .no
  paymentContraryTo30 := .no
  ownShareAcquisitionSection33 := .no
  resolutionFollowed := .no
  creditorNeed := .no
  elapsedYears := 0 }

private def eligible : Facts := base
private def excludedNr1 : Facts := { base with einwilligungsvorbehalt := .yes, entrustedToIneligible := .yes, entrustedFault := .yes, breachByEntrusted := .yes, damageFromEntrusting := .yes }
private def convictedExcluded : Facts := { base with convictedNr3 := .yes, sentenceYears := 2, yearsSinceFinalJudgment := 3, detentionNotCounted := .yes }
private def afterFiveYears : Facts := { base with convictedNr3 := .yes, sentenceYears := 2, yearsSinceFinalJudgment := 7, detentionYears := 2, detentionNotCounted := .yes }
private def twoDirectorsDefault : Facts := { base with gfCount := 2, directorCount := 2 }
private def twoDirectorsSingle : Facts := { base with gfCount := 2, directorCount := 2, contractOtherwise := .yes }
private def thirdPartyFacts : Facts := { base with internalLimit := .yes, againstThirdParty := .yes }
private def blockedFacts : Facts := { base with contractRestrictsRevocation := .yes, importantGround := .no }
private def provisionalFacts : Facts := { base with gfCount := 2, directorCount := 2, otherDirectorCount := 1, contractRestrictsRevocation := .yes, importantGround := .yes, grossBreachOrInability := .yes, temporaryIncapacityGround := .yes }
private def liabilityFacts : Facts := { base with appliedCare := .no, breachOfDuty := .yes, damageFromBreach := .yes, paymentContraryTo30 := .yes, resolutionFollowed := .yes, creditorNeed := .yes, elapsedYears := 1 }
private def leaderlessFacts : Facts := { base with gfCount := 0, directorCount := 0, naturalFullyCapable := .unknown, noDirectorLeaderless := .yes }

private def openBranch (branch : Branch String) : Bool :=
  !branch.supported && !branch.guard.established false

theorem eligibility_and_entrusting_cases :
    (appointableRule eligible).supported = true ∧
    (companyDirectorRule eligible).supported = true ∧
    (excludedRule excludedNr1).supported = true ∧
    (appointableRule excludedNr1).supported = false ∧
    (excludedRule convictedExcluded).supported = true ∧
    (appointableRule afterFiveYears).supported = true ∧
    (entrustLiabilityRule excludedNr1).supported = true ∧
    (entrustLiabilityRule eligible).supported = false ∧
    openBranch (appointableRule leaderlessFacts) = true := by decide

theorem representation_cases :
    (representationRule eligible).supported = true ∧
    (jointRepresentationRule twoDirectorsDefault).supported = true ∧
    (jointRepresentationRule twoDirectorsSingle).supported = false ∧
    (singleRepresentationRule twoDirectorsSingle).supported = true ∧
    (leaderlessRepresentationRule leaderlessFacts).supported = true ∧
    (representationRule leaderlessFacts).supported = false ∧
    (companyDirectorRule leaderlessFacts).supported = false := by decide

theorem limits_and_revocation_cases :
    (internalLimitRule thirdPartyFacts).supported = true ∧
    (thirdPartyLimitRule thirdPartyFacts).supported = true ∧
    (internalLimitRule eligible).supported = false ∧
    (revocationAnytimeRule eligible).supported = true ∧
    (revocationBlockedRule blockedFacts).supported = true ∧
    (revocationRestrictedRule blockedFacts).supported = false ∧
    (revocationRestrictedRule provisionalFacts).supported = true ∧
    (provisionalRevocationRequestRule provisionalFacts).supported = true ∧
    (provisionalRevocationRequestRule eligible).supported = false ∧
    (revocationAnytimeRule blockedFacts).supported = false := by decide

theorem liability_cases :
    (liabilityRule liabilityFacts).supported = true ∧
    (specialLiabilityRule liabilityFacts).supported = true ∧
    (resolutionCreditorRule liabilityFacts).supported = true ∧
    (limitationRule liabilityFacts).supported = true ∧
    (careCompliedRule liabilityFacts).supported = false ∧
    (careCompliedRule eligible).supported = true ∧
    (resolutionCreditorRule { liabilityFacts with creditorNeed := .no }).supported = false ∧
    (limitationRule { liabilityFacts with elapsedYears := 6 }).supported = false ∧
    openBranch (liabilityRule { liabilityFacts with damageFromBreach := .unknown }) = true := by decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"gmbh-md-" ++ id, description, findings, none, [],
    ["Unbestimmte Rechtsbegriffe sind als festgestellte Evidence-Prämissen erfasst, nicht aus dem Gesetzestext abgeleitet."]⟩

def cases : List PackageCase := [
  demo "eligible-sole" "Eine natürliche, unbeschränkt geschäftsfähige Alleingeschäftsführerin ohne Ausschlussgrund ist bestellt; ihre Bestellung ist jederzeit widerruflich."
    (findings eligible),
  demo "excluded-nr1" "Die Kandidatin unterliegt einem Einwilligungsvorbehalt; die Geschäftsführung wurde ihr gleichwohl überlassen."
    (findings excludedNr1),
  demo "joint-representation" "Zwei Geschäftsführer sind bestellt; der Gesellschaftsvertrag bestimmt nichts anderes."
    (findings twoDirectorsDefault),
  demo "single-representation" "Zwei Geschäftsführer sind bestellt; der Gesellschaftsvertrag bestimmt Einzelvertretung."
    (findings twoDirectorsSingle),
  demo "third-party-limit" "Eine interne Vertretungsbeschränkung wird gegenüber einem Dritten geltend gemacht."
    (findings thirdPartyFacts),
  demo "revocation-blocked" "Der Gesellschaftsvertrag beschränkt den Widerruf auf wichtige Gründe; ein solcher Grund liegt nicht vor."
    (findings blockedFacts),
  demo "provisional-restricted" "Ein wichtiger Grund (Unfähigkeit) liegt vor; die Geschäftsführerin ist vorübergehend krankheitsbedingt verhindert und ein weiterer Geschäftsführer ist bestellt."
    (findings provisionalFacts),
  demo "liability-creditor" "Die Geschäftsführer verletzen ihre Pflichten durch eine § 30-widrige Zahlung in Befolgung eines Gesellschafterbeschlusses; der Ersatz ist zur Gläubigerbefriedigung erforderlich."
    (findings liabilityFacts),
  demo "leaderless-open" "Die Gesellschaft ist führungslos; ob die Kandidatin unbeschränkt geschäftsfähig ist, bleibt offen."
    (findings leaderlessFacts)
]

end Examples

def package : Package :=
  ⟨"managing-directors", "Geschäftsführer: Bestellung, Vertretung, Widerruf und Haftung nach §§ 6, 35, 37, 38 und 43 GmbHG", Examples.cases⟩

end GermanLegalLean.GmbHG.ManagingDirectors
