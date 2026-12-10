import GermanLegalLean.Statutes.StGB.Mitigation

namespace GermanLegalLean.StGB.TrespassAndDamage

open BGB (Branch Package PackageCase)
open Mitigation (Range)

abbrev trespassSource := "stgb.123.1.1.trespass"
abbrev trespassComplaintSource := "stgb.123.2.1.complaint-required"
abbrev damageSource := "stgb.303.1.1.damage-to-property"
abbrev appearanceSource := "stgb.303.2.1.alteration-of-appearance"
abbrev attemptSource := "stgb.303.3.1.attempt-punishable"
abbrev complaintSource := "stgb.303c.1.complaint-unless-public-interest"

def trespassPenalty : Range := { maxMonths := 12, fineMaxRates := some 360 }
def damagePenalty : Range := { maxMonths := 24, fineMaxRates := some 360 }

structure Incident where
  actor : String
  /-- § 123: Wohnung, Geschäftsräume, befriedetes Besitztum oder öffentlicher Raum eines anderen. -/
  protectedPlace : Evidence := .no
  entered : Evidence := .no
  /-- Einverständnis des Berechtigten macht das Eindringen nicht widerrechtlich. -/
  consent : Evidence := .no
  lingering : Evidence := .no
  askedToLeave : Evidence := .no
  stayed : Evidence := .no
  /-- § 303 -/
  intent : Evidence := .yes
  foreign : Evidence := .yes
  damaged : Evidence := .no
  unlawful : Evidence := .yes
  appearanceChanged : Evidence := .no
  significant : Evidence := .yes
  lasting : Evidence := .yes
  unauthorized : Evidence := .yes
  completed : Bool := true
  publicInterest : Evidence := .no
  deriving Repr

def Incident.trespass (i : Incident) : Guard := .all [
  .fact "Wohnung, Geschäftsräume oder befriedetes Besitztum eines anderen" i.protectedPlace [trespassSource],
  .any [
    .all [.fact "Eindringen" i.entered [trespassSource],
          .deny (.fact "Einverständnis des Berechtigten" i.consent [trespassSource])],
    .all [.fact "Verweilen ohne Befugnis" i.lingering [trespassSource],
          .fact "Aufforderung des Berechtigten, sich zu entfernen" i.askedToLeave [trespassSource],
          .fact "Der Täter entfernt sich nicht" i.stayed [trespassSource]]]]

def Incident.trespassComplaint (i : Incident) : Guard := .all [
  i.trespass, .fact "Antrag" .yes [trespassComplaintSource]]

def Incident.damage (i : Incident) : Guard := .all [
  .fact "Vorsatz" i.intent [damageSource],
  .fact "Fremde Sache" i.foreign [damageSource],
  .fact "Die Sache ist beschädigt oder zerstört" i.damaged [damageSource],
  .fact "Rechtswidrig" i.unlawful [damageSource],
  .check "Die Tat ist vollendet" i.completed]

def Incident.appearance (i : Incident) : Guard := .all [
  .fact "Vorsatz" i.intent [appearanceSource],
  .fact "Fremde Sache" i.foreign [appearanceSource],
  .fact "Das Erscheinungsbild ist verändert" i.appearanceChanged [appearanceSource],
  .fact "Unbefugt" i.unauthorized [appearanceSource],
  .fact "Nicht nur unerheblich" i.significant [appearanceSource],
  .fact "Nicht nur vorübergehend" i.lasting [appearanceSource]]

def Incident.attempt (i : Incident) : Guard := .all [
  .fact "Vorsatz" i.intent [attemptSource],
  .fact "Fremde Sache" i.foreign [attemptSource],
  .check "Der Versuch ist nicht vollendet" !i.completed]

def Incident.damageComplaint (i : Incident) : Guard := .all [
  .any [i.damage, i.appearance, i.attempt],
  .deny (.fact "Die Strafverfolgungsbehörde bejaht das besondere öffentliche Interesse" i.publicInterest [complaintSource])]

def Incident.findings (i : Incident) : List (Branch String) :=
  [⟨"stgb-123-trespass", [trespassSource], i.actor, s!"Hausfriedensbruch: {trespassPenalty.text}", i.trespass, none⟩,
   ⟨"stgb-123-complaint", [trespassComplaintSource], i.actor, "Die Tat wird nur auf Antrag verfolgt", i.trespass, none⟩,
   ⟨"stgb-303-damage", [damageSource], i.actor, s!"Sachbeschädigung: {damagePenalty.text}", i.damage, none⟩,
   ⟨"stgb-303-appearance", [appearanceSource], i.actor, s!"Veränderung des Erscheinungsbildes: {damagePenalty.text}", i.appearance, none⟩,
   ⟨"stgb-303-attempt", [attemptSource], i.actor, "Der Versuch ist strafbar", i.attempt, none⟩,
   ⟨"stgb-303c-complaint", [complaintSource], i.actor, "Die Tat wird nur auf Antrag verfolgt", i.damageComplaint, none⟩]

namespace Examples

def garden : Incident := { actor := "Nina Berg", protectedPlace := .yes, entered := .yes }
def shop : Incident :=
  { actor := "Tom Eck", protectedPlace := .yes, lingering := .yes, askedToLeave := .yes, stayed := .yes }
def window : Incident := { actor := "Karl Rau", damaged := .yes }
def graffiti : Incident := { actor := "Max Lutz", appearanceChanged := .yes }

theorem entry_without_consent_is_trespass :
    garden.trespass.established ∧
    ({ garden with consent := .yes } : Incident).trespass.established false := by decide

theorem refusing_to_leave_is_trespass :
    shop.trespass.established ∧
    ({ shop with stayed := .no } : Incident).trespass.established false ∧
    ({ shop with askedToLeave := .no } : Incident).trespass.established false := by decide

theorem smashing_a_window_is_damage :
    window.damage.established ∧
    ({ window with foreign := .no } : Incident).damage.established false := by decide

theorem temporary_or_trivial_change_is_no_alteration :
    graffiti.appearance.established ∧
    ({ graffiti with lasting := .no } : Incident).appearance.established false ∧
    ({ graffiti with significant := .no } : Incident).appearance.established false := by decide

theorem public_interest_replaces_the_complaint_for_damage_only :
    window.damageComplaint.established ∧
    ({ window with publicInterest := .yes } : Incident).damageComplaint.established false ∧
    ({ garden with publicInterest := .yes } : Incident).trespassComplaint.established := by decide

private def demo (id description : String) (i : Incident) : PackageCase :=
  ⟨"stgb-" ++ id, description, i.findings, none, [],
    ["Vorsatz, Einverständnis, Aufforderung, Veränderung und Antrag sind festgestellt."]⟩

def cases : List PackageCase := [
  demo "123-garden" "Nina Berg steigt ohne Erlaubnis über den Zaun in einen fremden Garten." garden,
  demo "123-consent" "Der Eigentümer hat Nina Berg in den Garten eingeladen." { garden with consent := .yes },
  demo "123-refuses-to-leave" "Tom Eck bleibt nach Ladenschluss trotz Aufforderung im Geschäft." shop,
  demo "123-leaves" "Tom Eck verlässt das Geschäft auf die Aufforderung hin." { shop with stayed := .no },
  demo "303-window" "Karl Rau wirft eine fremde Fensterscheibe ein." window,
  demo "303-own-thing" "Karl Rau zerschlägt sein eigenes Fenster." { window with foreign := .no },
  demo "303-attempt" "Der Stein verfehlt die Scheibe." { window with damaged := .no, completed := false },
  demo "303-graffiti" "Max Lutz sprüht dauerhaft ein Graffiti auf eine fremde Hauswand." graffiti,
  demo "303-graffiti-temporary" "Max Lutz zeichnet mit Kreide, der nächste Regen wäscht es ab." { graffiti with lasting := .no, significant := .no },
  demo "303c-public-interest" "Die Staatsanwaltschaft bejaht das besondere öffentliche Interesse an der Scheibe." { window with publicInterest := .yes }
]

end Examples

def package : Package := ⟨"trespass-and-damage","Hausfriedensbruch und Sachbeschädigung mit Strafantrag nach §§ 123, 303, 303c StGB",Examples.cases⟩

end GermanLegalLean.StGB.TrespassAndDamage
