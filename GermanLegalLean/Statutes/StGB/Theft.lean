import GermanLegalLean.Statutes.StGB.Mitigation

namespace GermanLegalLean.StGB.Theft

open BGB (Branch Package PackageCase)
open Mitigation (Range)

abbrev theftSource := "stgb.242.1.1.theft"
abbrev attemptSource := "stgb.242.2.1.attempt-punishable"
abbrev seriousRangeSource := "stgb.243.1.1.especially-serious-case-range"
abbrev regularExamplesSource := "stgb.243.1.2.regular-examples"
abbrev pettyExclusionSource := "stgb.243.2.1.petty-value-excludes-examples-one-to-six"
abbrev qualifiedSource := "stgb.244.1.1.aggravated-theft"
abbrev lessSevereSource := "stgb.244.3.1.less-serious-cases"
abbrev privateDwellingSource := "stgb.244.4.1.permanently-used-private-dwelling"
abbrev complaintSource := "stgb.248a.1.petty-theft-needs-complaint"

def basicRange : Range := { maxMonths := 60, fineMaxRates := some 360 }
def seriousRange : Range := { minMonths := 3, maxMonths := 120 }
def aggravatedRange : Range := { minMonths := 6, maxMonths := 120 }
def lessSevereRange : Range := { minMonths := 3, maxMonths := 60 }
def privateDwellingRange : Range := { minMonths := 12, maxMonths := 120 }

structure Theft where
  actor : String
  foreignMovable : Evidence := .yes
  taken : Evidence := .yes
  intentToAppropriate : Evidence := .yes
  completed : Bool := true
  petty : Evidence := .no
  /-- Verwirklichte Regelbeispiele nach § 243 Abs. 1 Satz 2 (Nummern 1 bis 7). -/
  regularExamples : List Nat := []
  regularEffectRebutted : Evidence := .no
  weapon : Evidence := .no
  gangTheft : Evidence := .no
  homeBurglary : Evidence := .no
  privateDwelling : Evidence := .no
  lessSevere : Evidence := .no
  publicInterest : Evidence := .no
  deriving Repr

def Theft.elements (t : Theft) : Guard := .all [
  .fact "Eine fremde bewegliche Sache" t.foreignMovable [theftSource],
  .fact "Absicht rechtswidriger Zueignung" t.intentToAppropriate [theftSource],
  .any [.fact "Die Sache wird weggenommen" t.taken [theftSource],
        .check "Versuch (§ 242 Abs. 2)" !t.completed]]

def Theft.qualification (t : Theft) : Guard := .any [
  .fact "Waffe, gefährliches Werkzeug oder sonstiges Mittel wird bei sich geführt (§ 244 Abs. 1 Nr. 1)" t.weapon [qualifiedSource],
  .fact "Bandendiebstahl (§ 244 Abs. 1 Nr. 2)" t.gangTheft [qualifiedSource],
  .fact "Wohnungseinbruchdiebstahl (§ 244 Abs. 1 Nr. 3)" t.homeBurglary [qualifiedSource]]

def Theft.exampleApplies (t : Theft) : Guard :=
  .any [.check "Waffen oder Sprengstoff (Nr. 7) sind von der Geringwertigkeit unberührt" (t.regularExamples.contains 7),
        .all [.check "Ein Regelbeispiel der Nummern 1 bis 6 ist verwirklicht" (t.regularExamples.any (fun n => 1 ≤ n && n ≤ 6)),
              .deny (.fact "Die Tat bezieht sich auf eine geringwertige Sache" t.petty [pettyExclusionSource])]]

def Theft.seriousCase (t : Theft) : Guard := .all [
  t.elements, t.exampleApplies,
  .deny (.fact "Die Regelwirkung ist durch besondere Umstände widerlegt" t.regularEffectRebutted [regularExamplesSource])]

def Theft.qualifiedRange (t : Theft) : Range :=
  if t.homeBurglary == .yes && t.privateDwelling == .yes then privateDwellingRange
  else if t.lessSevere == .yes then lessSevereRange
  else aggravatedRange

def Theft.complaintRequired (t : Theft) : Guard := .all [
  t.elements,
  .fact "Die Sache ist geringwertig" t.petty [complaintSource],
  .deny t.qualification,
  .deny (.fact "Die Strafverfolgungsbehörde bejaht das besondere öffentliche Interesse" t.publicInterest [complaintSource])]

def Theft.findings (t : Theft) : List (Branch String) :=
  [⟨"stgb-242-theft", [theftSource, attemptSource], t.actor,
     s!"{if t.completed then "Diebstahl" else "Versuchter Diebstahl"}: {basicRange.text}", t.elements, none⟩,
   ⟨"stgb-243-serious", [seriousRangeSource, regularExamplesSource, pettyExclusionSource], t.actor,
     s!"Besonders schwerer Fall des Diebstahls: {seriousRange.text}", t.seriousCase, none⟩,
   ⟨"stgb-244-qualified", [qualifiedSource, lessSevereSource, privateDwellingSource], t.actor,
     s!"Diebstahl mit Waffen, Bandendiebstahl oder Wohnungseinbruchdiebstahl: {t.qualifiedRange.text}",
     .all [t.elements, t.qualification], none⟩,
   ⟨"stgb-248a-complaint", [complaintSource], t.actor,
     "Die Tat wird nur auf Antrag verfolgt", t.complaintRequired, none⟩]

namespace Examples

def shoplifting : Theft := { actor := "Gina Wahl", petty := .yes }
def burglary : Theft := { actor := "Rolf Hein", regularExamples := [1] }
def flatBurglary : Theft := { actor := "Rolf Hein", homeBurglary := .yes, privateDwelling := .yes }

theorem petty_shoplifting_needs_a_complaint_unless_public_interest :
    shoplifting.complaintRequired.established ∧
    ({ shoplifting with publicInterest := .yes } : Theft).complaintRequired.established false ∧
    ({ shoplifting with petty := .no } : Theft).complaintRequired.established false := by decide

theorem breaking_in_is_a_regular_example_but_not_for_petty_things :
    burglary.seriousCase.established ∧
    ({ burglary with petty := .yes } : Theft).seriousCase.established false ∧
    ({ burglary with petty := .yes, regularExamples := [7] } : Theft).seriousCase.established ∧
    ({ burglary with regularEffectRebutted := .yes } : Theft).seriousCase.established false := by decide

theorem home_burglary_ranges :
    flatBurglary.qualifiedRange = privateDwellingRange ∧
    ({ flatBurglary with privateDwelling := .no } : Theft).qualifiedRange = aggravatedRange ∧
    ({ flatBurglary with privateDwelling := .no, lessSevere := .yes } : Theft).qualifiedRange = lessSevereRange ∧
    ({ flatBurglary with lessSevere := .yes } : Theft).qualifiedRange = privateDwellingRange := by decide

theorem qualified_theft_never_needs_a_complaint :
    ({ shoplifting with weapon := .yes } : Theft).complaintRequired.established false := by decide

theorem missing_intent_to_appropriate_is_no_theft :
    ({ burglary with intentToAppropriate := .no } : Theft).elements.established false ∧
    ({ burglary with taken := .no, completed := false } : Theft).elements.established := by decide

private def demo (id description : String) (t : Theft) : PackageCase :=
  ⟨"stgb-" ++ id, description, t.findings, none, [],
    ["Tatbestandsmerkmale, Geringwertigkeit und Regelbeispiele sind festgestellt; die Wertgrenze der Geringwertigkeit ist nicht gesetzlich bestimmt und Eingabe."]⟩

def cases : List PackageCase := [
  demo "242-shoplifting" "Ladendiebstahl einer Tafel Schokolade." shoplifting,
  demo "248a-public-interest" "Geringwertige Sache, die Staatsanwaltschaft bejaht das öffentliche Interesse." { shoplifting with publicInterest := .yes },
  demo "242-attempt" "Der Täter wird vor der Wegnahme gestellt." { burglary with taken := .no, completed := false, regularExamples := [] },
  demo "242-borrowing" "Der Täter will das Fahrrad nur kurz benutzen und zurückbringen." { burglary with intentToAppropriate := .no, regularExamples := [] },
  demo "243-break-in" "Einbruch in einen Geschäftsraum." burglary,
  demo "243-2-petty" "Einbruch in einen Geschäftsraum, erbeutet wird nur eine geringwertige Sache." { burglary with petty := .yes },
  demo "243-7-weapon" "Diebstahl einer erlaubnispflichtigen Handfeuerwaffe von geringem Wert." { burglary with petty := .yes, regularExamples := [7] },
  demo "244-weapon" "Der Ladendieb führt ein Messer bei sich." { shoplifting with weapon := .yes },
  demo "244-4-flat" "Einbruch in eine dauerhaft genutzte Privatwohnung." flatBurglary,
  demo "244-3-less-severe" "Einbruch in eine leerstehende Ferienwohnung, minder schwerer Fall."
    { flatBurglary with privateDwelling := .no, lessSevere := .yes }
]

end Examples

def package : Package := ⟨"theft","Diebstahl, besonders schwerer Fall, qualifizierter Diebstahl und Antragserfordernis nach §§ 242–244, 248a StGB",Examples.cases⟩

end GermanLegalLean.StGB.Theft
