import GermanLegalLean.Statutes.StGB.Mitigation

namespace GermanLegalLean.StGB.Intoxication

open BGB (Branch Package PackageCase)
open Mitigation (Range)

abbrev offenceSource := "stgb.323a.1.1.intoxication-offence"
abbrev capSource := "stgb.323a.2.1.cap-by-intoxicated-deed"
abbrev complaintSource := "stgb.323a.3.1.complaint-as-for-intoxicated-deed"

def abs1Range : Range := { maxMonths := 60, fineMaxRates := some 360 }

/-- § 323a Abs. 2: Die Strafe darf nicht schwerer sein als die für die Rauschtat angedrohte (hier: die Höchstdauer). -/
def cap (r prior : Range) : Range := { r with maxMonths := min r.maxMonths prior.maxMonths }

/-- Rausch, Schuldunfähigkeit und Rauschtat sind Eingaben; die Schuldunfähigkeit wird nicht hergeleitet. -/
structure Deed where
  actor : String
  /-- Der Täter hat sich vorsätzlich oder fahrlässig in einen Rausch versetzt. -/
  selfInduced : Evidence := .yes
  /-- Der Rausch beruht auf alkoholischen Getränken oder anderen berauschenden Mitteln. -/
  intoxicant : Evidence := .yes
  /-- Der Täter hat eine rechtswidrige Tat begangen. -/
  unlawfulDeed : Evidence := .yes
  /-- Die Tat geschah in diesem Rauschzustand. -/
  inIntoxication : Evidence := .yes
  /-- Der Täter war infolge des Rausches schuldunfähig. -/
  incapable : Evidence := .no
  /-- Schuldunfähigkeit ist nicht auszuschließen. -/
  incapacityNotExcludable : Evidence := .no
  /-- Die Rauschtat wird nur auf Antrag, mit Ermächtigung oder auf Strafverlangen verfolgt. -/
  deedNeedsComplaint : Evidence := .no
  /-- Antrag, Ermächtigung oder Strafverlangen liegt vor. -/
  complaintFiled : Evidence := .no
  /-- Strafrahmen der Rauschtat; nur die Höchstdauer deckelt. -/
  deedRange : Range := { maxMonths := 60, fineMaxRates := some 360 }
  deriving Repr

def Deed.abs1 (d : Deed) : Guard := .all [
  .fact "Vorsätzliches oder fahrlässiges Sichversetzen in einen Rausch" d.selfInduced [offenceSource],
  .fact "Durch alkoholische Getränke oder andere berauschende Mittel" d.intoxicant [offenceSource],
  .fact "Rechtswidrige Tat" d.unlawfulDeed [offenceSource],
  .fact "Tat in diesem Zustand" d.inIntoxication [offenceSource],
  .any [.fact "Schuldunfähig infolge des Rausches" d.incapable [offenceSource],
        .fact "Schuldunfähigkeit nicht auszuschließen" d.incapacityNotExcludable [offenceSource]]]

def Deed.range (d : Deed) : Range := cap abs1Range d.deedRange

def Deed.prosecutable (d : Deed) : Guard := .any [
  .deny (.fact "Rauschtat nur auf Antrag verfolgbar" d.deedNeedsComplaint [complaintSource]),
  .fact "Antrag, Ermächtigung oder Strafverlangen liegt vor" d.complaintFiled [complaintSource]]

def Deed.findings (d : Deed) : List (Branch String) :=
  [⟨"stgb-323a-1", [offenceSource], d.actor,
     s!"Vollrausch: {d.range.text}", d.abs1, none⟩,
   ⟨"stgb-323a-2-cap", [capSource, offenceSource], d.actor,
     s!"Vollrausch, Strafrahmen durch die Rauschtat gedeckelt: {d.range.text}", d.abs1, none⟩,
   ⟨"stgb-323a-3-complaint", [complaintSource, offenceSource], d.actor,
     "Vollrausch ist verfolgbar: Antrag nicht erforderlich oder gestellt", .all [d.abs1, d.prosecutable], none⟩]

namespace Examples

def drunk : Deed := { actor := "Bruno", incapable := .yes }

theorem offence_needs_every_element_and_incapacity_or_its_non_exclusion :
    drunk.abs1.established ∧
    ({ drunk with incapable := .no, incapacityNotExcludable := .yes } : Deed).abs1.established ∧
    ({ drunk with incapable := .no } : Deed).abs1.established false ∧
    ({ drunk with intoxicant := .no } : Deed).abs1.established false ∧
    ({ drunk with selfInduced := .no } : Deed).abs1.established false ∧
    ({ drunk with unlawfulDeed := .no } : Deed).abs1.established false ∧
    ({ drunk with inIntoxication := .no } : Deed).abs1.established false := by decide

theorem penalty_is_capped_by_the_intoxicated_deed :
    drunk.range.maxMonths = 60 ∧
    ({ drunk with deedRange := { maxMonths := 12 } } : Deed).range.maxMonths = 12 ∧
    ({ drunk with deedRange := { maxMonths := 120 } } : Deed).range.maxMonths = 60 := by decide

theorem complaint_is_needed_only_if_the_intoxicated_deed_needs_one :
    drunk.prosecutable.established ∧
    ({ drunk with deedNeedsComplaint := .yes } : Deed).prosecutable.established false ∧
    ({ drunk with deedNeedsComplaint := .yes, complaintFiled := .yes } : Deed).prosecutable.established ∧
    ({ drunk with deedNeedsComplaint := .yes } : Deed).abs1.established := by decide

private def demo (id description : String) (d : Deed) : PackageCase :=
  ⟨"stgb-" ++ id, description, d.findings, none, [],
    ["Rausch, Schuldunfähigkeit, Rauschtat, Antragserfordernis und Strafrahmen der Rauschtat sind festgestellt."]⟩

def cases : List PackageCase := [
  demo "323a-1-drunk" "Bruno trinkt sich vorsätzlich in einen Rausch, verletzt im Rausch Paul und ist dabei schuldunfähig." drunk,
  demo "323a-1-not-excludable" "Bruno trinkt sich fahrlässig in einen Rausch und schlägt jemanden; seine Schuldunfähigkeit ist nicht auszuschließen." { drunk with incapable := .no, incapacityNotExcludable := .yes },
  demo "323a-1-culpable" "Bruno ist trotz Alkohol schuldfähig; er wird wegen der Tat selbst bestraft, nicht nach § 323a." { drunk with incapable := .no },
  demo "323a-1-no-intoxicant" "Bruno ist übermüdet und handelt im Dämmerzustand; ein Rauschmittel hat er nicht genommen." { drunk with intoxicant := .no },
  demo "323a-1-lawful-deed" "Bruno wehrt im Rausch einen Angriff in Notwehr ab; die Tat ist nicht rechtswidrig." { drunk with unlawfulDeed := .no },
  demo "323a-2-capped" "Die Rauschtat ist ein Hausfriedensbruch mit Höchststrafe von einem Jahr; der Vollrausch ist darauf gedeckelt." { drunk with deedRange := { maxMonths := 12 } },
  demo "323a-3-no-complaint" "Die Rauschtat ist ein Antragsdelikt; es fehlt der Strafantrag." { drunk with deedNeedsComplaint := .yes },
  demo "323a-3-complaint" "Die Rauschtat ist ein Antragsdelikt; der Verletzte hat Strafantrag gestellt." { drunk with deedNeedsComplaint := .yes, complaintFiled := .yes }
]

end Examples

def package : Package := ⟨"intoxication", "Vollrausch nach § 323a StGB", Examples.cases⟩

end GermanLegalLean.StGB.Intoxication
