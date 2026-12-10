import GermanLegalLean.Statutes.StGB.Mitigation

namespace GermanLegalLean.StGB.Forgery

open BGB (Branch Package PackageCase)
open Mitigation (Range)

abbrev forgerySource := "stgb.267.1.1.forgery"
abbrev attemptSource := "stgb.267.2.1.attempt-punishable"
abbrev seriousRangeSource := "stgb.267.3.1.especially-serious-case-range"
abbrev regularExamplesSource := "stgb.267.3.2.regular-examples"
abbrev gangSource := "stgb.267.4.1.commercial-gang-forgery"
abbrev techSource := "stgb.268.1.1.technical-record"
abbrev techDefinitionSource := "stgb.268.2.1.technical-record-defined"
abbrev interferenceSource := "stgb.268.3.1.interference-equals-making"
abbrev techAttemptSource := "stgb.268.4.1.attempt-punishable"
abbrev techReferenceSource := "stgb.268.5.1.serious-and-gang-apply"

def basicRange : Range := { maxMonths := 60, fineMaxRates := some 360 }
def seriousRange : Range := { minMonths := 6, maxMonths := 120 }
def gangRange : Range := { minMonths := 12, maxMonths := 120 }
def gangLessRange : Range := { minMonths := 6, maxMonths := 60 }

/-- Täter und Tat, soweit § 267 und § 268 übereinstimmen. -/
structure Offence where
  actor : String
  /-- Urkunde (§ 267) beziehungsweise technische Aufzeichnung (§ 268 Abs. 2). -/
  object : Evidence := .yes
  makesFake : Evidence := .no
  alters : Evidence := .no
  uses : Evidence := .no
  /-- Nur § 268 Abs. 3: störende Einwirkung auf den Aufzeichnungsvorgang. -/
  interferes : Evidence := .no
  deceiveInLegalRelations : Evidence := .yes
  completed : Bool := true
  attemptStarted : Evidence := .no
  /-- Regelbeispiele nach § 267 Abs. 3 Satz 2 Nr. 1 bis 4. -/
  regularExamples : List Nat := []
  regularEffectRebutted : Evidence := .no
  commercialGang : Evidence := .no
  lessSevere : Evidence := .no
  deriving Repr

def Offence.core (o : Offence) (objectLabel : String) (objectSources variantSources attemptSources : List String)
    (acts : List Guard) : Guard := .all [
  .fact objectLabel o.object objectSources,
  .fact "Zur Täuschung im Rechtsverkehr" o.deceiveInLegalRelations variantSources,
  .any [.any acts,
        .all [.check "Versuch" !o.completed,
              .fact "Unmittelbares Ansetzen" o.attemptStarted attemptSources]]]

def Offence.documentElements (o : Offence) : Guard :=
  o.core "Urkunde" [forgerySource] [forgerySource] [attemptSource] [
    .fact "Unechte Urkunde hergestellt" o.makesFake [forgerySource],
    .fact "Echte Urkunde verfälscht" o.alters [forgerySource],
    .fact "Unechte oder verfälschte Urkunde gebraucht" o.uses [forgerySource]]

def Offence.technicalElements (o : Offence) : Guard :=
  o.core "Technische Aufzeichnung" [techSource, techDefinitionSource] [techSource] [techAttemptSource] [
    .fact "Unechte technische Aufzeichnung hergestellt" o.makesFake [techSource],
    .fact "Störende Einwirkung auf den Aufzeichnungsvorgang" o.interferes [interferenceSource],
    .fact "Technische Aufzeichnung verfälscht" o.alters [techSource],
    .fact "Unechte oder verfälschte technische Aufzeichnung gebraucht" o.uses [techSource]]

def Offence.regular (o : Offence) (elements : Guard) (src : List String) : Guard := .all [
  elements,
  .check "Ein Regelbeispiel des § 267 Abs. 3 Satz 2 ist verwirklicht" (o.regularExamples.any (fun n => 1 ≤ n && n ≤ 4)),
  .deny (.fact "Die Regelwirkung ist widerlegt" o.regularEffectRebutted src)]

def Offence.gang (o : Offence) (elements : Guard) (src : List String) : Guard := .all [
  elements,
  .fact "Gewerbsmäßige Begehung als Mitglied einer Bande" o.commercialGang src]

def Offence.documentFindings (o : Offence) : List (Branch String) :=
  [⟨"stgb-267-forgery", [forgerySource, attemptSource], o.actor,
     s!"{if o.completed then "Urkundenfälschung" else "Versuchte Urkundenfälschung"}: {basicRange.text}",
     o.documentElements, none⟩,
   ⟨"stgb-267-3-serious", [seriousRangeSource, regularExamplesSource], o.actor,
     s!"Besonders schwerer Fall der Urkundenfälschung: {seriousRange.text}",
     o.regular o.documentElements [regularExamplesSource], none⟩,
   ⟨"stgb-267-4-gang", [gangSource], o.actor,
     s!"Gewerbsmäßige Bandenurkundenfälschung: {(if o.lessSevere == .yes then gangLessRange else gangRange).text}",
     o.gang o.documentElements [gangSource], none⟩]

def Offence.technicalFindings (o : Offence) : List (Branch String) :=
  [⟨"stgb-268-technical", [techSource, techDefinitionSource, interferenceSource, techAttemptSource], o.actor,
     s!"{if o.completed then "Fälschung technischer Aufzeichnungen" else "Versuchte Fälschung technischer Aufzeichnungen"}: {basicRange.text}",
     o.technicalElements, none⟩,
   ⟨"stgb-268-5-serious", [techReferenceSource, seriousRangeSource, regularExamplesSource], o.actor,
     s!"Besonders schwerer Fall (§ 268 Abs. 5 i. V. m. § 267 Abs. 3): {seriousRange.text}",
     o.regular o.technicalElements [techReferenceSource], none⟩,
   ⟨"stgb-268-5-gang", [techReferenceSource, gangSource], o.actor,
     s!"Gewerbsmäßige Bandenfälschung (§ 268 Abs. 5 i. V. m. § 267 Abs. 4): {(if o.lessSevere == .yes then gangLessRange else gangRange).text}",
     o.gang o.technicalElements [techReferenceSource], none⟩]

namespace Examples

def fakeContract : Offence := { actor := "Ralf Brandt", makesFake := .yes }
def doctoredCertificate : Offence := { actor := "Maria Seidel", alters := .yes }
def fakeLicence : Offence := { actor := "Tim Vogt", uses := .yes }
def papersRing : Offence :=
  { actor := "Bande Yilmaz", makesFake := .yes, regularExamples := [1], commercialGang := .yes }
def tachograph : Offence := { actor := "Jonas Keil", alters := .yes }
def meterTamper : Offence := { actor := "Eva Roth", interferes := .yes }

theorem fake_document_is_forgery :
    fakeContract.documentElements.established ∧ doctoredCertificate.documentElements.established ∧
    fakeLicence.documentElements.established ∧
    ({ fakeContract with makesFake := .no } : Offence).documentElements.established false := by decide

theorem no_intent_to_deceive_or_no_document_is_no_forgery :
    ({ fakeContract with deceiveInLegalRelations := .no } : Offence).documentElements.established false ∧
    ({ fakeContract with object := .no } : Offence).documentElements.established false := by decide

theorem attempt_needs_incomplete_act_and_start :
    ({ fakeContract with makesFake := .no, completed := false, attemptStarted := .yes } : Offence).documentElements.established ∧
    ({ fakeContract with makesFake := .no, completed := false } : Offence).documentElements.established false ∧
    ({ fakeContract with makesFake := .no, attemptStarted := .yes } : Offence).documentElements.established false := by decide

theorem serious_case_needs_regular_example_unless_rebutted :
    (({ fakeContract with regularExamples := [3] } : Offence).regular fakeContract.documentElements []).established ∧
    (fakeContract.regular fakeContract.documentElements []).established false ∧
    (({ fakeContract with regularExamples := [3], regularEffectRebutted := .yes } : Offence).regular
      fakeContract.documentElements []).established false := by decide

theorem commercial_gang_forgery_is_a_felony_range :
    (papersRing.gang papersRing.documentElements []).established ∧ gangRange.minMonths = 12 ∧
    gangLessRange.minMonths = 6 ∧ (papersRing.regular papersRing.documentElements []).established := by decide

theorem interference_equals_making_a_fake_record :
    meterTamper.technicalElements.established ∧ tachograph.technicalElements.established ∧
    ({ meterTamper with interferes := .no } : Offence).technicalElements.established false ∧
    ({ meterTamper with interferes := .no, makesFake := .yes } : Offence).technicalElements.established := by decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"stgb-" ++ id, description, findings, none, [],
    ["Urkundenqualität, Täuschungsabsicht, Tathandlung, Bande und Regelbeispiele sind festgestellt."]⟩

def cases : List PackageCase := [
  demo "267-fake-contract" "Der Täter stellt einen Vertrag mit fremder Unterschrift her, um ihn im Rechtsverkehr vorzulegen."
    fakeContract.documentFindings,
  demo "267-alter-certificate" "Eine echte Bescheinigung wird nachträglich in den Noten verändert und bei der Bewerbung vorgelegt."
    doctoredCertificate.documentFindings,
  demo "267-use-fake-licence" "Der Täter legt bei einer Kontrolle einen gefälschten Führerschein vor."
    fakeLicence.documentFindings,
  demo "267-2-attempt" "Der Täter setzt zur Herstellung der Urkunde an, wird aber vorher gestört."
    ({ fakeContract with makesFake := .no, completed := false, attemptStarted := .yes } : Offence).documentFindings,
  demo "267-3-commercial" "Der Täter fälscht gewerbsmäßig Verträge."
    ({ fakeContract with regularExamples := [1] } : Offence).documentFindings,
  demo "267-4-gang" "Eine Bande fälscht gewerbsmäßig Ausweispapiere."
    papersRing.documentFindings,
  demo "267-no-intent-to-deceive" "Die Fälschung entsteht als Requisite für einen Film, ohne Täuschung im Rechtsverkehr."
    ({ fakeContract with deceiveInLegalRelations := .no } : Offence).documentFindings,
  demo "267-copy-no-document" "Eine einfache Fotokopie hat keine Urkundenqualität."
    ({ fakeContract with object := .no } : Offence).documentFindings,
  demo "268-tachograph" "Die Aufzeichnung eines Fahrtenschreibers wird verfälscht und der Behörde vorgelegt."
    tachograph.technicalFindings,
  demo "268-3-interference" "Der Täter stört einen Zähler, sodass er falsche Werte aufzeichnet."
    meterTamper.technicalFindings,
  demo "268-4-attempt" "Der Täter setzt zur Manipulation der Aufzeichnung an, wird aber gestoppt."
    ({ tachograph with alters := .no, completed := false, attemptStarted := .yes } : Offence).technicalFindings,
  demo "268-5-gang" "Eine Bande manipuliert gewerbsmäßig Fahrtenschreiber."
    ({ tachograph with regularExamples := [1], commercialGang := .yes } : Offence).technicalFindings,
  demo "268-no-technical-record" "Ein handschriftlicher Vermerk ist keine selbsttätig erzeugte technische Aufzeichnung."
    ({ tachograph with object := .no } : Offence).technicalFindings
]

end Examples

def package : Package := ⟨"forgery","Urkundenfälschung und Fälschung technischer Aufzeichnungen nach §§ 267, 268 StGB",Examples.cases⟩

end GermanLegalLean.StGB.Forgery
