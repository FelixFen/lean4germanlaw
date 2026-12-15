import GermanLegalLean.Statutes.StGB.Mitigation

namespace GermanLegalLean.StGB.Insult

open BGB (Branch Package PackageCase)
open Mitigation (Range)

abbrev insultSource := "stgb.185.1.insult"
abbrev defamationSource := "stgb.186.1.defamation"
abbrev slanderSource := "stgb.187.1.slander"
abbrev complaintSource := "stgb.194.1.1.complaint-required"
abbrev persecutionSource := "stgb.194.1.2.persecution-exception"
abbrev superiorSource := "stgb.194.3.1.superior-complaint"

def insultBasic : Range := { maxMonths := 12, fineMaxRates := some 360 }
def insultQualified : Range := { maxMonths := 24, fineMaxRates := some 360 }
def slanderBasic : Range := { maxMonths := 24, fineMaxRates := some 360 }
def slanderQualified : Range := { maxMonths := 60, fineMaxRates := some 360 }

structure Utterance where
  actor : String
  /-- § 185: Kundgabe der Missachtung oder Nichtachtung. -/
  disrespect : Evidence := .no
  /-- §§ 186, 187: Tatsache in Beziehung auf einen anderen behauptet oder verbreitet. -/
  assertedFact : Evidence := .no
  /-- Eignung, verächtlich zu machen oder in der öffentlichen Meinung herabzuwürdigen. -/
  defamatory : Evidence := .yes
  /-- Eignung, den Kredit zu gefährden (nur § 187). -/
  creditHarm : Evidence := .no
  /-- Die Tatsache ist erweislich wahr (Beweislast beim Täter, § 186). -/
  provenTrue : Evidence := .no
  untrue : Evidence := .no
  /-- Wider besseres Wissen (§ 187). -/
  knowsFalse : Evidence := .no
  /-- Qualifikationen: öffentlich, in einer Versammlung, durch Verbreiten eines Inhalts, Tätlichkeit (nur § 185). -/
  public : Evidence := .no
  assembly : Evidence := .no
  spread : Evidence := .no
  physical : Evidence := .no
  /-- § 194 Abs. 1 Satz 2: verfolgte Gruppe, Teil der Bevölkerung, Zusammenhang mit der Verfolgung. -/
  persecutedGroup : Evidence := .no
  groupIsPartOfPopulation : Evidence := .no
  linkedToPersecution : Evidence := .no
  /-- § 194 Abs. 3: Amtsträger im Dienst oder in Beziehung auf den Dienst. -/
  victimOfficialOnDuty : Evidence := .no
  deriving Repr

def Utterance.insult (u : Utterance) : Guard :=
  .fact "Kundgabe der Missachtung" u.disrespect [insultSource]

def Utterance.defamation (u : Utterance) : Guard := .all [
  .fact "Tatsache in Beziehung auf einen anderen behauptet oder verbreitet" u.assertedFact [defamationSource],
  .fact "Eignung, verächtlich zu machen oder herabzuwürdigen" u.defamatory [defamationSource],
  .deny (.fact "Die Tatsache ist erweislich wahr" u.provenTrue [defamationSource])]

def Utterance.slander (u : Utterance) : Guard := .all [
  .fact "Tatsache in Beziehung auf einen anderen behauptet oder verbreitet" u.assertedFact [slanderSource],
  .any [.fact "Eignung, verächtlich zu machen oder herabzuwürdigen" u.defamatory [slanderSource],
        .fact "Eignung, den Kredit zu gefährden" u.creditHarm [slanderSource]],
  .fact "Die Tatsache ist unwahr" u.untrue [slanderSource],
  .fact "Wider besseres Wissen" u.knowsFalse [slanderSource]]

def Utterance.publicForm (u : Utterance) : Bool :=
  u.public == .yes || u.assembly == .yes || u.spread == .yes

def Utterance.insultRange (u : Utterance) : Range :=
  if u.publicForm || u.physical == .yes then insultQualified else insultBasic
def Utterance.defamationRange (u : Utterance) : Range :=
  if u.publicForm then insultQualified else insultBasic
def Utterance.slanderRange (u : Utterance) : Range :=
  if u.publicForm then slanderQualified else slanderBasic

def Utterance.offence (u : Utterance) : Guard := .any [u.insult, u.defamation, u.slander]

/-- § 194 Abs. 1 Satz 2: in einer Versammlung oder durch Verbreiten begangen, und der Verletzte gehörte einer verfolgten Gruppe an. -/
def Utterance.persecutionException (u : Utterance) : Guard := .all [
  u.offence,
  .any [.fact "In einer Versammlung begangen" u.assembly [persecutionSource],
        .fact "Durch Verbreiten oder Zugänglichmachen eines Inhalts begangen" u.spread [persecutionSource]],
  .fact "Der Verletzte wurde als Angehöriger einer Gruppe unter einer Gewalt- und Willkürherrschaft verfolgt" u.persecutedGroup [persecutionSource],
  .fact "Die Gruppe ist Teil der Bevölkerung" u.groupIsPartOfPopulation [persecutionSource],
  .fact "Die Beleidigung hängt mit der Verfolgung zusammen" u.linkedToPersecution [persecutionSource]]

def Utterance.complaintRequired (u : Utterance) : Guard := .all [
  .fact "Eine Beleidigungstat nach §§ 185 bis 187 liegt vor" (if u.offence.established then .yes else .no) [complaintSource],
  .deny u.persecutionException]

def Utterance.superiorComplaint (u : Utterance) : Guard := .all [
  u.offence,
  .fact "Die Tat richtet sich gegen einen Amtsträger im Dienst" u.victimOfficialOnDuty [superiorSource]]

def Utterance.findings (u : Utterance) : List (Branch String) :=
  [⟨"stgb-185-insult", [insultSource], u.actor, s!"Beleidigung: {u.insultRange.text}", u.insult, none⟩,
   ⟨"stgb-186-defamation", [defamationSource], u.actor, s!"Üble Nachrede: {u.defamationRange.text}", u.defamation, none⟩,
   ⟨"stgb-187-slander", [slanderSource], u.actor, s!"Verleumdung: {u.slanderRange.text}", u.slander, none⟩,
   ⟨"stgb-194-complaint", [complaintSource], u.actor, "Die Tat wird nur auf Antrag verfolgt", u.complaintRequired, none⟩,
   ⟨"stgb-194-persecution", [persecutionSource], u.actor, "Ein Antrag ist nicht erforderlich", u.persecutionException, none⟩,
   ⟨"stgb-194-superior", [superiorSource], u.actor, "Auch der Dienstvorgesetzte kann den Antrag stellen", u.superiorComplaint, none⟩]

namespace Examples

def insult : Utterance := { actor := "Ida Roth", disrespect := .yes }
def rumour : Utterance := { actor := "Bert Fink", assertedFact := .yes }
def lie : Utterance := { actor := "Bert Fink", assertedFact := .yes, untrue := .yes, knowsFalse := .yes }

theorem proven_truth_excludes_defamation :
    rumour.defamation.established ∧
    ({ rumour with provenTrue := .yes } : Utterance).defamation.established false := by decide

theorem slander_needs_falsity_and_knowledge :
    lie.slander.established ∧
    ({ lie with knowsFalse := .no } : Utterance).slander.established false ∧
    ({ lie with untrue := .no } : Utterance).slander.established false := by decide

theorem believed_untruth_is_defamation_not_slander :
    ({ lie with knowsFalse := .no } : Utterance).defamation.established ∧
    ({ lie with knowsFalse := .no } : Utterance).slander.established false := by decide

theorem public_forms_raise_the_range :
    insult.insultRange = insultBasic ∧
    ({ insult with physical := .yes } : Utterance).insultRange = insultQualified ∧
    ({ rumour with physical := .yes } : Utterance).defamationRange = insultBasic ∧
    ({ lie with spread := .yes } : Utterance).slanderRange = slanderQualified := by decide

theorem complaint_unless_persecution_exception :
    insult.complaintRequired.established ∧
    ({ insult with spread := .yes, persecutedGroup := .yes, groupIsPartOfPopulation := .yes,
                   linkedToPersecution := .yes } : Utterance).complaintRequired.established false ∧
    ({ insult with spread := .yes, persecutedGroup := .yes, groupIsPartOfPopulation := .yes } : Utterance).complaintRequired.established := by decide

private def demo (id description : String) (u : Utterance) : PackageCase :=
  ⟨"stgb-" ++ id, description, u.findings, none, [],
    ["Missachtung, Tatsachenbehauptung, Wahrheit, Wissen, Form der Begehung und Antrag sind festgestellt."]⟩

def cases : List PackageCase := [
  demo "185-insult" "Ida Roth beschimpft ihre Nachbarin im Treppenhaus." insult,
  demo "185-public" "Ida Roth beschimpft die Nachbarin auf dem Marktplatz vor vielen Leuten." { insult with public := .yes },
  demo "185-physical" "Ida Roth ohrfeigt die Nachbarin, um sie zu demütigen." { insult with physical := .yes },
  demo "185-none" "Ida Roth äußert nur eine Meinung ohne Missachtung." { insult with disrespect := .no },
  demo "186-rumour" "Bert Fink erzählt, der Bäcker betrüge seine Kunden; beweisen kann er es nicht." rumour,
  demo "186-proven-true" "Bert Fink erzählt, der Bäcker sei verurteilt worden; das Urteil liegt vor." { rumour with provenTrue := .yes },
  demo "186-believed-true" "Bert Fink glaubt das Gerücht, es stellt sich als falsch heraus." { rumour with untrue := .yes },
  demo "187-lie" "Bert Fink erfindet die Betrugsgeschichte, obwohl er weiß, dass sie falsch ist." lie,
  demo "187-credit" "Bert Fink behauptet wider besseres Wissen, der Betrieb sei zahlungsunfähig." { lie with defamatory := .no, creditHarm := .yes },
  demo "187-online" "Bert Fink verbreitet die Lüge in einem öffentlichen Netzwerk." { lie with spread := .yes },
  demo "194-persecution" "Ein Beitrag im Netz beleidigt einen Verfolgten wegen seiner Verfolgung; kein Antrag nötig."
    { insult with spread := .yes, persecutedGroup := .yes, groupIsPartOfPopulation := .yes, linkedToPersecution := .yes },
  demo "194-official" "Ida Roth beschimpft einen Polizisten im Dienst." { insult with victimOfficialOnDuty := .yes }
]

end Examples

def package : Package := ⟨"insult","Beleidigung, üble Nachrede, Verleumdung und Strafantrag nach §§ 185, 186, 187, 194 StGB",Examples.cases⟩

end GermanLegalLean.StGB.Insult
