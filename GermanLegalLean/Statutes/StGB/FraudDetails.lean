import GermanLegalLean.Statutes.StGB.Package

namespace GermanLegalLean.StGB.FraudDetails

open GermanLegalLean.BGB

/-- Aussagenkennungen der Quellenakte `stgb-fraud`. -/
def fraudSource := "stgb.263.1.1.fraud-basic"
def fraudAttemptSource := "stgb.263.2.1.attempt-punishable-fraud-details"
def particularlySeriousSource := "stgb.263.3.1.particularly-serious-penalty"
def regelNr1Source := "stgb.263.3.2.1.commercial-or-gang"
def regelNr2Source := "stgb.263.3.2.2.large-loss-or-endangering-many"
def regelNr3Source := "stgb.263.3.2.3.brings-into-economic-distress"
def regelNr4Source := "stgb.263.3.2.4.abuse-of-office"
def regelNr5Source := "stgb.263.3.2.5.feigned-insurance-case"
def corresponding263Abs4Source := "stgb.263.4.1.section-243-2-and-247-248a-correspondingly"
def gangCommercialSource := "stgb.263.5.1.gang-commercial-fraud"
def supervisionSource := "stgb.263.6.1.supervision-of-conduct"
def computerFraudSource := "stgb.263a.1.1.computer-fraud-basic"
def computerNr1Source := "stgb.263a.1.1.1.incorrect-program-design"
def computerNr2Source := "stgb.263a.1.1.2.use-of-incorrect-or-incomplete-data"
def computerNr3Source := "stgb.263a.1.1.3.unauthorized-use-of-data"
def computerNr4Source := "stgb.263a.1.1.4.otherwise-unauthorized-intervention"
def computerCorrespondingSource := "stgb.263a.2.1.section-263-2-to-6-correspondingly"
def preparationPunishmentSource := "stgb.263a.3.1.preparation-punishment"
def prepNr1Source := "stgb.263a.3.1.1.preparation-by-computer-programs"
def prepNr2Source := "stgb.263a.3.1.2.preparation-by-passwords"
def preparationCorrespondingSource := "stgb.263a.4.1.section-149-2-3-correspondingly"

structure Facts where
  actSubject : String := "Tat T"
  actAt : Tick := 10
  asOf : Tick := 20
  deceivesAboutFacts : Evidence := .unknown
  causesError : Evidence := .unknown
  dispositionByDeceived : Evidence := .unknown
  financialLoss : Evidence := .unknown
  intentToEnrichSelfOrThird : Evidence := .unknown
  unlawfulEnrichmentIntent : Evidence := .unknown
  attemptedFraud : Evidence := .unknown
  regelNr1CommercialOrGang : Evidence := .unknown
  regelNr2LargeLossOrManyEndangered : Evidence := .unknown
  regelNr3BringsIntoEconomicDistress : Evidence := .unknown
  regelNr4AbusesOffice : Evidence := .unknown
  regelNr5FeignedInsuranceCase : Evidence := .unknown
  gangCommercial263Abs5 : Evidence := .unknown
  lesserSerious263Abs5 : Evidence := .unknown
  incorrectProgramDesign : Evidence := .unknown
  useOfIncorrectOrIncompleteData : Evidence := .unknown
  unauthorizedUseOfData : Evidence := .unknown
  otherwiseUnauthorizedIntervention : Evidence := .unknown
  attemptedComputerFraud : Evidence := .unknown
  preparesByComputerPrograms : Evidence := .unknown
  preparesByPasswordsOrCodes : Evidence := .unknown
  deriving Repr

inductive Outcome where
  | fraud
  | attemptedFraud
  | particularlySeriousFraud
  | gangCommercialFraud
  | gangCommercialFraudLesserCase
  | computerFraud
  | attemptedComputerFraud
  | preparingComputerFraud
  deriving Repr

def Outcome.text : Outcome → String
  | .fraud =>
      "Betrug (§ 263 Abs. 1): Wer in der Absicht, sich oder einem Dritten einen rechtswidrigen Vermögensvorteil zu verschaffen, das Vermögen eines anderen dadurch beschädigt, daß er durch Vorspiegelung falscher oder durch Entstellung oder Unterdrückung wahrer Tatsachen einen Irrtum erregt oder unterhält, wird mit Freiheitsstrafe bis zu fünf Jahren oder mit Geldstrafe bestraft."
  | .attemptedFraud =>
      "Der Versuch des Betrugs ist strafbar (§ 263 Abs. 2)."
  | .particularlySeriousFraud =>
      "Besonders schwerer Fall des Betrugs (§ 263 Abs. 3): Freiheitsstrafe von sechs Monaten bis zu zehn Jahren; ein besonders schwerer Fall liegt in der Regel vor, wenn ein Regelbeispiel erfüllt ist (Regelvermutung)."
  | .gangCommercialFraud =>
      "Gewerbsmäßiger Betrug als Mitglied einer Bande (§ 263 Abs. 5): Freiheitsstrafe von einem Jahr bis zu zehn Jahren."
  | .gangCommercialFraudLesserCase =>
      "Minder schwerer Fall des gewerbsmäßigen Bandenbetrugs: Freiheitsstrafe von sechs Monaten bis zu fünf Jahren (§ 263 Abs. 5)."
  | .computerFraud =>
      "Computerbetrug (§ 263a Abs. 1): Wer in der Absicht, sich oder einem Dritten einen rechtswidrigen Vermögensvorteil zu verschaffen, das Vermögen eines anderen dadurch beschädigt, daß er das Ergebnis eines Datenverarbeitungsvorgangs durch unrichtige Gestaltung des Programms, durch Verwendung unrichtiger oder unvollständiger Daten, durch unbefugte Verwendung von Daten oder sonst durch unbefugte Einwirkung auf den Ablauf beeinflußt, wird mit Freiheitsstrafe bis zu fünf Jahren oder mit Geldstrafe bestraft."
  | .attemptedComputerFraud =>
      "Der Versuch des Computerbetrugs ist strafbar (§ 263a Abs. 2 i.V.m. § 263 Abs. 2)."
  | .preparingComputerFraud =>
      "Vorbereitung eines Computerbetrugs (§ 263a Abs. 3): Freiheitsstrafe bis zu drei Jahren oder Geldstrafe."

/-- Kausalkette des § 263 Abs. 1: Täuschung über Tatsachen, Irrtum, Verfügung des
    Getäuschten und Vermögensschaden sind je eigene Glieder; hinzu kommen die
    Bereicherungsabsicht und die Rechtswidrigkeit des erstrebten Vorteils. -/
def fraudChainGuard (facts : Facts) : Guard :=
  .all [.fact "Der Täter täuscht durch Vorspiegelung falscher oder durch Entstellung oder Unterdrückung wahrer Tatsachen"
          facts.deceivesAboutFacts [fraudSource],
        .fact "Der Getäuschte erliegt einem Irrtum; der Irrtum wird erregt oder unterhalten"
          facts.causesError [fraudSource],
        .fact "Der Getäuschte nimmt aufgrund des Irrtums eine Vermögensverfügung vor"
          facts.dispositionByDeceived [fraudSource],
        .fact "Das Vermögen eines anderen wird dadurch beschädigt"
          facts.financialLoss [fraudSource],
        .fact "Der Täter handelt in der Absicht, sich oder einem Dritten einen Vermögensvorteil zu verschaffen"
          facts.intentToEnrichSelfOrThird [fraudSource],
        .fact "Der erstrebte Vermögensvorteil ist rechtswidrig"
          facts.unlawfulEnrichmentIntent [fraudSource]]

/-- Einwirkungsalternativen des § 263a Abs. 1: die Beeinflussung des Ergebnisses
    eines Datenverarbeitungsvorgangs ist in jeder Nr.-Feststellung mitgeführt. -/
def computerInterferenceGuard (facts : Facts) : Guard :=
  .any [.fact "Der Täter beeinflusst das Ergebnis eines Datenverarbeitungsvorgangs durch unrichtige Gestaltung des Programms (§ 263a Abs. 1 Nr. 1)"
          facts.incorrectProgramDesign [computerNr1Source],
        .fact "Der Täter beeinflusst das Ergebnis eines Datenverarbeitungsvorgangs durch Verwendung unrichtiger oder unvollständiger Daten (§ 263a Abs. 1 Nr. 2)"
          facts.useOfIncorrectOrIncompleteData [computerNr2Source],
        .fact "Der Täter beeinflusst das Ergebnis eines Datenverarbeitungsvorgangs durch unbefugte Verwendung von Daten (§ 263a Abs. 1 Nr. 3)"
          facts.unauthorizedUseOfData [computerNr3Source],
        .fact "Der Täter beeinflusst das Ergebnis eines Datenverarbeitungsvorgangs sonst durch unbefugte Einwirkung auf den Ablauf (§ 263a Abs. 1 Nr. 4)"
          facts.otherwiseUnauthorizedIntervention [computerNr4Source]]

def computerFraudCoreGuard (facts : Facts) : Guard :=
  .all [computerInterferenceGuard facts,
    .fact "Das Vermögen eines anderen wird dadurch beschädigt"
      facts.financialLoss [computerFraudSource],
    .fact "Der Täter handelt in der Absicht, sich oder einem Dritten einen Vermögensvorteil zu verschaffen"
      facts.intentToEnrichSelfOrThird [computerFraudSource],
    .fact "Der erstrebte Vermögensvorteil ist rechtswidrig"
      facts.unlawfulEnrichmentIntent [computerFraudSource]]

def seriousRegelGuard (facts : Facts) : Guard :=
  .any [.fact "Der Täter handelt gewerbsmäßig oder als Mitglied einer Bande, die sich zur fortgesetzten Begehung von Urkundenfälschung oder Betrug verbunden hat (§ 263 Abs. 3 Satz 2 Nr. 1)"
          facts.regelNr1CommercialOrGang [regelNr1Source],
        .fact "Der Täter führt einen Vermögensverlust großen Ausmaßes herbei oder handelt in der Absicht, durch die fortgesetzte Begehung von Betrug eine große Zahl von Menschen in die Gefahr des Verlustes von Vermögenswerten zu bringen (§ 263 Abs. 3 Satz 2 Nr. 2)"
          facts.regelNr2LargeLossOrManyEndangered [regelNr2Source],
        .fact "Der Täter bringt eine andere Person in wirtschaftliche Not (§ 263 Abs. 3 Satz 2 Nr. 3)"
          facts.regelNr3BringsIntoEconomicDistress [regelNr3Source],
        .fact "Der Täter missbraucht seine Befugnisse oder seine Stellung als Amtsträger oder Europäischer Amtsträger (§ 263 Abs. 3 Satz 2 Nr. 4)"
          facts.regelNr4AbusesOffice [regelNr4Source],
        .fact "Der Täter täuscht einen Versicherungsfall vor, nachdem er oder ein anderer zu diesem Zweck eine Sache von bedeutendem Wert in Brand gesetzt oder durch eine Brandlegung ganz oder teilweise zerstört oder ein Schiff zum Sinken oder Stranden gebracht hat (§ 263 Abs. 3 Satz 2 Nr. 5)"
          facts.regelNr5FeignedInsuranceCase [regelNr5Source]]

def fraudRule (facts : Facts) : Branch Outcome :=
  ⟨"fr-fraud", [fraudSource, corresponding263Abs4Source, supervisionSource], facts.actSubject, .fraud,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf, fraudChainGuard facts], some facts.actAt⟩

def fraudAttemptRule (facts : Facts) : Branch Outcome :=
  ⟨"fr-fraud-attempt", [fraudAttemptSource], facts.actSubject, .attemptedFraud,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf,
      .fact "Der Täter hat zum Betrug unmittelbar angesetzt (Versuchshandlung festgestellt)"
        facts.attemptedFraud [fraudAttemptSource]], some facts.actAt⟩

def particularlySeriousFraudRule (facts : Facts) : Branch Outcome :=
  ⟨"fr-particularly-serious-fraud", [fraudSource, particularlySeriousSource, regelNr1Source, regelNr2Source,
      regelNr3Source, regelNr4Source, regelNr5Source], facts.actSubject, .particularlySeriousFraud,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf, fraudChainGuard facts, seriousRegelGuard facts],
    some facts.actAt⟩

def gangCommercialFraudRule (facts : Facts) : Branch Outcome :=
  ⟨"fr-gang-commercial-fraud", [fraudSource, gangCommercialSource], facts.actSubject, .gangCommercialFraud,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf, fraudChainGuard facts,
      .fact "Der Täter begeht den Betrug als Mitglied einer Bande, die sich zur fortgesetzten Begehung von Straftaten nach den §§ 263 bis 264 oder 267 bis 269 verbunden hat, gewerbsmäßig"
        facts.gangCommercial263Abs5 [gangCommercialSource],
      .deny (.fact "Ein minder schwerer Fall nach § 263 Abs. 5 liegt vor"
        facts.lesserSerious263Abs5 [gangCommercialSource])], some facts.actAt⟩

def gangCommercialLesserFraudRule (facts : Facts) : Branch Outcome :=
  ⟨"fr-gang-commercial-fraud-lesser-case", [fraudSource, gangCommercialSource], facts.actSubject,
    .gangCommercialFraudLesserCase,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf, fraudChainGuard facts,
      .fact "Der Täter begeht den Betrug als Mitglied einer Bande, die sich zur fortgesetzten Begehung von Straftaten nach den §§ 263 bis 264 oder 267 bis 269 verbunden hat, gewerbsmäßig"
        facts.gangCommercial263Abs5 [gangCommercialSource],
      .fact "Ein minder schwerer Fall nach § 263 Abs. 5 liegt vor"
        facts.lesserSerious263Abs5 [gangCommercialSource]], some facts.actAt⟩

def computerFraudRule (facts : Facts) : Branch Outcome :=
  ⟨"fr-computer-fraud", [computerFraudSource, computerNr1Source, computerNr2Source, computerNr3Source,
      computerNr4Source], facts.actSubject, .computerFraud,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf, computerFraudCoreGuard facts], some facts.actAt⟩

def computerFraudAttemptRule (facts : Facts) : Branch Outcome :=
  ⟨"fr-computer-fraud-attempt", [fraudAttemptSource, computerCorrespondingSource], facts.actSubject,
    .attemptedComputerFraud,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf,
      .fact "Der Täter hat zu einem Computerbetrug nach § 263a Abs. 1 unmittelbar angesetzt (Versuchshandlung festgestellt)"
        facts.attemptedComputerFraud [computerCorrespondingSource]], some facts.actAt⟩

def preparationComputerFraudRule (facts : Facts) : Branch Outcome :=
  ⟨"fr-prepare-computer-fraud", [preparationPunishmentSource, prepNr1Source, prepNr2Source,
      preparationCorrespondingSource], facts.actSubject, .preparingComputerFraud,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf,
      .any [.fact "Der Täter bereitet eine Straftat nach § 263a Abs. 1 vor, indem er Computerprogramme, deren Zweck die Begehung einer solchen Tat ist, herstellt, sich oder einem anderen verschafft, feilhält, verwahrt oder einem anderen überlässt (§ 263a Abs. 3 Nr. 1)"
              facts.preparesByComputerPrograms [prepNr1Source],
            .fact "Der Täter bereitet eine Straftat nach § 263a Abs. 1 vor, indem er Passwörter oder sonstige Sicherungscodes, die zur Begehung einer solchen Tat geeignet sind, herstellt, sich oder einem anderen verschafft, feilhält, verwahrt oder einem anderen überlässt (§ 263a Abs. 3 Nr. 2)"
              facts.preparesByPasswordsOrCodes [prepNr2Source]]], some facts.actAt⟩

def branches (facts : Facts) : List (Branch Outcome) := [
  fraudRule facts, fraudAttemptRule facts, particularlySeriousFraudRule facts, gangCommercialFraudRule facts,
  gangCommercialLesserFraudRule facts, computerFraudRule facts, computerFraudAttemptRule facts,
  preparationComputerFraudRule facts ]

private def base : Facts := {
  deceivesAboutFacts := .yes
  causesError := .yes
  dispositionByDeceived := .yes
  financialLoss := .yes
  intentToEnrichSelfOrThird := .yes
  unlawfulEnrichmentIntent := .yes
  attemptedFraud := .no
  regelNr1CommercialOrGang := .no
  regelNr2LargeLossOrManyEndangered := .no
  regelNr3BringsIntoEconomicDistress := .no
  regelNr4AbusesOffice := .no
  regelNr5FeignedInsuranceCase := .no
  gangCommercial263Abs5 := .no
  lesserSerious263Abs5 := .no
  incorrectProgramDesign := .no
  useOfIncorrectOrIncompleteData := .no
  unauthorizedUseOfData := .no
  otherwiseUnauthorizedIntervention := .no
  attemptedComputerFraud := .no
  preparesByComputerPrograms := .no
  preparesByPasswordsOrCodes := .no }

private def openBranch (branch : Branch Outcome) : Bool :=
  !branch.supported && !branch.guard.established false

theorem fraudChainCases :
    (fraudRule base).supported = true ∧
    (fraudRule { base with deceivesAboutFacts := .no }).supported = false ∧
    (fraudRule { base with causesError := .no }).supported = false ∧
    (fraudRule { base with dispositionByDeceived := .no }).supported = false ∧
    (fraudRule { base with financialLoss := .no }).supported = false ∧
    (fraudRule { base with intentToEnrichSelfOrThird := .no }).supported = false ∧
    (fraudRule { base with unlawfulEnrichmentIntent := .no }).supported = false ∧
    openBranch (fraudRule { base with causesError := .unknown }) = true ∧
    (particularlySeriousFraudRule base).supported = false ∧
    (computerFraudRule base).supported = false := by
  decide

theorem computerFraudCases :
    (computerFraudRule { base with deceivesAboutFacts := .no, incorrectProgramDesign := .yes }).supported = true ∧
    (computerFraudRule { base with deceivesAboutFacts := .no, useOfIncorrectOrIncompleteData := .yes }).supported = true ∧
    (computerFraudRule { base with deceivesAboutFacts := .no, unauthorizedUseOfData := .yes }).supported = true ∧
    (computerFraudRule { base with deceivesAboutFacts := .no, otherwiseUnauthorizedIntervention := .yes }).supported = true ∧
    (computerFraudRule { base with deceivesAboutFacts := .no }).supported = false ∧
    (computerFraudRule { base with incorrectProgramDesign := .yes, financialLoss := .no }).supported = false ∧
    (computerFraudRule { base with incorrectProgramDesign := .yes, intentToEnrichSelfOrThird := .no }).supported = false ∧
    (fraudRule { base with deceivesAboutFacts := .no, incorrectProgramDesign := .yes }).supported = false := by
  decide

theorem seriousAndGangCases :
    (particularlySeriousFraudRule { base with regelNr1CommercialOrGang := .yes }).supported = true ∧
    (particularlySeriousFraudRule { base with regelNr2LargeLossOrManyEndangered := .yes }).supported = true ∧
    (particularlySeriousFraudRule { base with regelNr3BringsIntoEconomicDistress := .yes }).supported = true ∧
    (particularlySeriousFraudRule { base with regelNr4AbusesOffice := .yes }).supported = true ∧
    (particularlySeriousFraudRule { base with regelNr5FeignedInsuranceCase := .yes }).supported = true ∧
    (particularlySeriousFraudRule { base with regelNr1CommercialOrGang := .yes, deceivesAboutFacts := .no }).supported = false ∧
    (gangCommercialFraudRule { base with gangCommercial263Abs5 := .yes }).supported = true ∧
    (gangCommercialFraudRule { base with gangCommercial263Abs5 := .yes, lesserSerious263Abs5 := .yes }).supported = false ∧
    (gangCommercialLesserFraudRule { base with gangCommercial263Abs5 := .yes, lesserSerious263Abs5 := .yes }).supported = true ∧
    (gangCommercialFraudRule { base with gangCommercial263Abs5 := .yes, unlawfulEnrichmentIntent := .no }).supported = false := by
  decide

theorem attemptAndPreparationCases :
    (fraudAttemptRule { base with deceivesAboutFacts := .no, causesError := .no, dispositionByDeceived := .no, financialLoss := .no, intentToEnrichSelfOrThird := .no, unlawfulEnrichmentIntent := .no, attemptedFraud := .yes }).supported = true ∧
    (fraudAttemptRule base).supported = false ∧
    (computerFraudAttemptRule { base with deceivesAboutFacts := .no, causesError := .no, dispositionByDeceived := .no, financialLoss := .no, intentToEnrichSelfOrThird := .no, unlawfulEnrichmentIntent := .no, attemptedComputerFraud := .yes }).supported = true ∧
    (preparationComputerFraudRule { base with deceivesAboutFacts := .no, preparesByComputerPrograms := .yes }).supported = true ∧
    (preparationComputerFraudRule { base with deceivesAboutFacts := .no, preparesByPasswordsOrCodes := .yes }).supported = true ∧
    (preparationComputerFraudRule base).supported = false := by
  decide

private def exampleCase (id description : String) (facts : Facts) : PackageCase :=
  { id, description, findings := (branches facts).map (Branch.map Outcome.text), asOf := some facts.asOf }

def package : Package := {
  id := "fraud-details"
  title := "Betrug und Computerbetrug (§§ 263, 263a StGB)"
  cases := [
    exampleCase "fr-fraud-basic" "Die vollständige Kausalkette ist festgestellt: Täuschung über Tatsachen, Irrtum, Vermögensverfügung des Getäuschten, Vermögensschaden sowie Bereicherungsabsicht mit rechtswidrigem Vorteil; kein Regelbeispiel, keine Bande, keine Dateneinwirkung, keine Versuchshandlung und keine Vorbereitung sind festgestellt." base,
    exampleCase "fr-fraud-no-deception" "Eine Täuschung über Tatsachen ist nicht festgestellt; Irrtum, Verfügung, Vermögensschaden und Bereicherungsabsicht mit rechtswidrigem Vorteil sind festgestellt." { base with deceivesAboutFacts := .no },
    exampleCase "fr-fraud-no-error" "Ein Irrtum ist nicht festgestellt; Täuschung, Verfügung, Vermögensschaden und Bereicherungsabsicht mit rechtswidrigem Vorteil sind festgestellt." { base with causesError := .no },
    exampleCase "fr-fraud-no-disposition" "Eine Vermögensverfügung des Getäuschten ist nicht festgestellt; Täuschung, Irrtum, Vermögensschaden und Bereicherungsabsicht mit rechtswidrigem Vorteil sind festgestellt." { base with dispositionByDeceived := .no },
    exampleCase "fr-fraud-no-financial-loss" "Ein Vermögensschaden ist nicht festgestellt; Täuschung, Irrtum, Verfügung und Bereicherungsabsicht mit rechtswidrigem Vorteil sind festgestellt." { base with financialLoss := .no },
    exampleCase "fr-fraud-no-enrichment-intent" "Die Absicht, sich oder einem Dritten einen Vermögensvorteil zu verschaffen, ist nicht festgestellt; die übrige Kausalkette und eine Einwirkung über ein unrichtig gestaltetes Programm sind festgestellt." { base with intentToEnrichSelfOrThird := .no, incorrectProgramDesign := .yes },
    exampleCase "fr-fraud-no-unlawful-enrichment" "Rechtswidrigkeit des erstrebten Vermögensvorteils ist nicht festgestellt; Täuschung, Irrtum, Verfügung, Vermögensschaden und Bereicherungsabsicht sind festgestellt." { base with unlawfulEnrichmentIntent := .no },
    exampleCase "fr-fraud-open-error" "Täuschung, Verfügung, Vermögensschaden und Bereicherungsabsicht mit rechtswidrigem Vorteil sind festgestellt; ob ein Irrtum erregt oder unterhalten wurde, ist ungeklärt." { base with causesError := .unknown },
    exampleCase "fr-fraud-attempt" "Unmittelbares Ansetzen zum Betrug ist festgestellt; die Glieder der vollendeten Kausalkette sind nicht festgestellt." { base with deceivesAboutFacts := .no, causesError := .no, dispositionByDeceived := .no, financialLoss := .no, intentToEnrichSelfOrThird := .no, unlawfulEnrichmentIntent := .no, attemptedFraud := .yes },
    exampleCase "fr-serious-commercial-or-gang" "Der Betrug ist vollendet; gewerbsmäßiges Handeln oder Bandenmitgliedschaft nach § 263 Abs. 3 Satz 2 Nr. 1 ist festgestellt." { base with regelNr1CommercialOrGang := .yes },
    exampleCase "fr-serious-large-loss" "Der Betrug ist vollendet; ein Vermögensverlust großen Ausmaßes oder die Absicht, eine große Zahl von Menschen in die Gefahr des Verlustes von Vermögenswerten zu bringen, ist festgestellt." { base with regelNr2LargeLossOrManyEndangered := .yes },
    exampleCase "fr-serious-economic-distress" "Der Betrug ist vollendet; eine andere Person wird in wirtschaftliche Not gebracht." { base with regelNr3BringsIntoEconomicDistress := .yes },
    exampleCase "fr-serious-abuse-of-office" "Der Betrug ist vollendet; Befugnisse oder Stellung als Amtsträger oder Europäischer Amtsträger werden missbraucht." { base with regelNr4AbusesOffice := .yes },
    exampleCase "fr-serious-feigned-insurance" "Der Betrug ist vollendet; ein Versicherungsfall wird nach Brandlegung, Zerstörung oder Versenkung/Strandung eines Schiffs vorgetäuscht." { base with regelNr5FeignedInsuranceCase := .yes },
    exampleCase "fr-gang-commercial" "Der Betrug wird als Mitglied einer zur fortgesetzten Begehung von Straftaten nach den §§ 263 bis 264 oder 267 bis 269 verbundenen Bande gewerbsmäßig begangen; ein minder schwerer Fall ist nicht festgestellt." { base with gangCommercial263Abs5 := .yes },
    exampleCase "fr-gang-commercial-lesser" "Der Betrug wird als Mitglied einer Bande gewerbsmäßig begangen; ein minder schwerer Fall ist festgestellt." { base with gangCommercial263Abs5 := .yes, lesserSerious263Abs5 := .yes },
    exampleCase "fr-computer-program-design" "Das Ergebnis eines Datenverarbeitungsvorgangs wird durch unrichtige Gestaltung des Programms beeinflusst; Vermögensschaden, Bereicherungsabsicht mit rechtswidrigem Vorteil sind festgestellt, eine Täuschungskette nicht." { base with deceivesAboutFacts := .no, incorrectProgramDesign := .yes },
    exampleCase "fr-computer-incorrect-data" "Das Ergebnis eines Datenverarbeitungsvorgangs wird durch Verwendung unrichtiger oder unvollständiger Daten beeinflusst; Vermögensschaden und Bereicherungsabsicht sind festgestellt, eine Täuschungskette nicht." { base with deceivesAboutFacts := .no, useOfIncorrectOrIncompleteData := .yes },
    exampleCase "fr-computer-unauthorized-data-use" "Das Ergebnis eines Datenverarbeitungsvorgangs wird durch unbefugte Verwendung von Daten beeinflusst; Vermögensschaden und Bereicherungsabsicht sind festgestellt, eine Täuschungskette nicht." { base with deceivesAboutFacts := .no, unauthorizedUseOfData := .yes },
    exampleCase "fr-computer-unauthorized-intervention" "Das Ergebnis eines Datenverarbeitungsvorgangs wird sonst durch unbefugte Einwirkung auf den Ablauf beeinflusst; Vermögensschaden und Bereicherungsabsicht sind festgestellt, eine Täuschungskette nicht." { base with deceivesAboutFacts := .no, otherwiseUnauthorizedIntervention := .yes },
    exampleCase "fr-computer-no-interference" "Vermögensschaden und Bereicherungsabsicht sind festgestellt, aber keine Einwirkung auf einen Datenverarbeitungsvorgang und keine Täuschungskette." { base with deceivesAboutFacts := .no },
    exampleCase "fr-computer-attempt" "Unmittelbares Ansetzen zu einem Computerbetrug ist festgestellt; Vollendungsglieder sind nicht festgestellt." { base with deceivesAboutFacts := .no, causesError := .no, dispositionByDeceived := .no, financialLoss := .no, intentToEnrichSelfOrThird := .no, unlawfulEnrichmentIntent := .no, attemptedComputerFraud := .yes },
    exampleCase "fr-preparation-programs" "Computerprogramme, deren Zweck die Begehung eines Computerbetrugs ist, werden hergestellt oder verschafft; eine Täuschungskette ist nicht festgestellt." { base with deceivesAboutFacts := .no, preparesByComputerPrograms := .yes },
    exampleCase "fr-preparation-passwords" "Passwörter oder sonstige Sicherungscodes, die zur Begehung eines Computerbetrugs geeignet sind, werden hergestellt oder verschafft; eine Täuschungskette ist nicht festgestellt." { base with deceivesAboutFacts := .no, preparesByPasswordsOrCodes := .yes }] }

end GermanLegalLean.StGB.FraudDetails
