import GermanLegalLean.Statutes.StGB.Mitigation

namespace GermanLegalLean.StGB.Fraud

open BGB (Branch Package PackageCase)
open Mitigation (Range)

abbrev fraudSource := "stgb.263.1.1.fraud"
abbrev attemptSource := "stgb.263.2.1.attempt-punishable"
abbrev seriousRangeSource := "stgb.263.3.1.especially-serious-case-range"
abbrev regularExamplesSource := "stgb.263.3.2.regular-examples"
abbrev referenceSource := "stgb.263.4.1.petty-value-and-complaint-apply"
abbrev gangSource := "stgb.263.5.1.commercial-gang-fraud"
abbrev supervisionSource := "stgb.263.6.1.supervision-may-be-ordered"

def basicRange : Range := { maxMonths := 60, fineMaxRates := some 360 }
def seriousRange : Range := { minMonths := 6, maxMonths := 120 }
def gangRange : Range := { minMonths := 12, maxMonths := 120 }
def gangLessRange : Range := { minMonths := 6, maxMonths := 60 }

structure Fraud where
  actor : String
  deception : Evidence := .yes
  error : Evidence := .yes
  damage : Evidence := .yes
  intentToGain : Evidence := .yes
  completed : Bool := true
  /-- Regelbeispiele nach § 263 Abs. 3 Satz 2 Nr. 1 bis 5. -/
  regularExamples : List Nat := []
  regularEffectRebutted : Evidence := .no
  petty : Evidence := .no
  publicInterest : Evidence := .no
  commercialGang : Evidence := .no
  lessSevere : Evidence := .no
  deriving Repr

def Fraud.elements (f : Fraud) : Guard := .all [
  .fact "Absicht rechtswidriger Bereicherung" f.intentToGain [fraudSource],
  .fact "Täuschung über Tatsachen" f.deception [fraudSource],
  .any [.all [.fact "Ein Irrtum wird erregt oder unterhalten" f.error [fraudSource],
              .fact "Das Vermögen eines anderen ist dadurch beschädigt" f.damage [fraudSource]],
        .check "Versuch (§ 263 Abs. 2)" !f.completed]]

/-- § 243 Abs. 2 entsprechend: bei geringwertigem Schaden scheidet der besonders schwere Fall aus. -/
def Fraud.seriousCase (f : Fraud) : Guard := .all [
  f.elements,
  .check "Ein Regelbeispiel des § 263 Abs. 3 Satz 2 ist verwirklicht" (f.regularExamples.any (fun n => 1 ≤ n && n ≤ 5)),
  .deny (.fact "Die Tat bezieht sich auf einen geringwertigen Vermögenswert" f.petty [referenceSource]),
  .deny (.fact "Die Regelwirkung ist widerlegt" f.regularEffectRebutted [regularExamplesSource])]

def Fraud.gangFraud (f : Fraud) : Guard := .all [
  f.elements,
  .fact "Gewerbsmäßige Begehung als Mitglied einer Bande" f.commercialGang [gangSource]]

def Fraud.complaintRequired (f : Fraud) : Guard := .all [
  f.elements,
  .fact "Der Vermögenswert ist geringwertig" f.petty [referenceSource],
  .deny (.fact "Gewerbsmäßiger Bandenbetrug" f.commercialGang [gangSource]),
  .deny (.fact "Die Strafverfolgungsbehörde bejaht das besondere öffentliche Interesse" f.publicInterest [referenceSource])]

def Fraud.findings (f : Fraud) : List (Branch String) :=
  [⟨"stgb-263-fraud", [fraudSource, attemptSource], f.actor,
     s!"{if f.completed then "Betrug" else "Versuchter Betrug"}: {basicRange.text}", f.elements, none⟩,
   ⟨"stgb-263-3-serious", [seriousRangeSource, regularExamplesSource, referenceSource], f.actor,
     s!"Besonders schwerer Fall des Betrugs: {seriousRange.text}", f.seriousCase, none⟩,
   ⟨"stgb-263-5-gang", [gangSource, supervisionSource], f.actor,
     s!"Gewerbsmäßiger Bandenbetrug: {(if f.lessSevere == .yes then gangLessRange else gangRange).text}; Führungsaufsicht kann angeordnet werden",
     f.gangFraud, none⟩,
   ⟨"stgb-263-4-complaint", [referenceSource], f.actor, "Die Tat wird nur auf Antrag verfolgt", f.complaintRequired, none⟩]

namespace Examples

def fakeShop : Fraud := { actor := "Rolf Hein", regularExamples := [1] }
def busFare : Fraud := { actor := "Gina Wahl", petty := .yes }
def callCentre : Fraud := { actor := "Karl Mohr", regularExamples := [1, 2], commercialGang := .yes }

theorem commercial_fraud_is_especially_serious_unless_petty :
    fakeShop.seriousCase.established ∧
    ({ fakeShop with petty := .yes } : Fraud).seriousCase.established false ∧
    ({ fakeShop with regularEffectRebutted := .yes } : Fraud).seriousCase.established false := by decide

theorem petty_fraud_needs_a_complaint :
    busFare.complaintRequired.established ∧
    ({ busFare with publicInterest := .yes } : Fraud).complaintRequired.established false ∧
    ({ busFare with commercialGang := .yes } : Fraud).complaintRequired.established false := by decide

theorem commercial_gang_fraud_is_a_felony_range :
    callCentre.gangFraud.established ∧ gangRange.minMonths = 12 ∧ callCentre.seriousCase.established := by decide

theorem no_damage_means_only_attempt :
    ({ fakeShop with damage := .no } : Fraud).elements.established false ∧
    ({ fakeShop with damage := .no, completed := false } : Fraud).elements.established ∧
    ({ fakeShop with deception := .no, completed := false } : Fraud).elements.established false := by decide

private def demo (id description : String) (f : Fraud) : PackageCase :=
  ⟨"stgb-" ++ id, description, f.findings, none, [],
    ["Täuschung, Irrtum, Schaden, Bereicherungsabsicht, Geringwertigkeit und Regelbeispiele sind festgestellt."]⟩

def cases : List PackageCase := [
  demo "263-fake-shop" "Ein Online-Händler verkauft gewerbsmäßig Ware, die er nie liefern will." fakeShop,
  demo "263-4-petty" "Ein geringwertiger Betrug, keine besonderen Umstände." busFare,
  demo "263-4-public-interest" "Geringwertiger Betrug, die Staatsanwaltschaft bejaht das öffentliche Interesse." { busFare with publicInterest := .yes },
  demo "263-3-petty-excluded" "Gewerbsmäßig, aber nur ein geringwertiger Schaden." { fakeShop with petty := .yes },
  demo "263-5-call-centre" "Bande betreibt gewerbsmäßig ein betrügerisches Callcenter." callCentre,
  demo "263-2-attempt" "Die Täuschung fällt auf, bevor gezahlt wird." { fakeShop with damage := .no, completed := false, regularExamples := [] },
  demo "263-no-deception" "Keine Täuschung über Tatsachen." { fakeShop with deception := .no, completed := false, regularExamples := [] }
]

end Examples

def package : Package := ⟨"fraud","Betrug, besonders schwerer Fall, gewerbsmäßiger Bandenbetrug und Antragserfordernis nach § 263 StGB",Examples.cases⟩

end GermanLegalLean.StGB.Fraud
