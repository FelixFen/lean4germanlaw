import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.StGB.ForeignActs

open BGB (Branch Package PackageCase)

abbrev againstGermanSource := "stgb.7.1.acts-abroad-against-germans"
abbrev otherActsSource := "stgb.7.2.1.other-acts-abroad"
abbrev germanOffenderSource := "stgb.7.2.1.1.offender-german-at-or-after-the-act"
abbrev foreignOffenderSource := "stgb.7.2.1.2.foreigner-found-and-not-extradited"

structure ForeignAct where
  actor : String
  committedAbroad : Evidence := .yes
  victimGerman : Evidence := .no
  punishableAtPlace : Evidence := .unknown
  noJurisdictionAtPlace : Evidence := .no
  germanAtAct : Evidence := .no
  becameGermanAfter : Evidence := .no
  foreignerAtAct : Evidence := .no
  foundInGermany : Evidence := .no
  extraditionAdmissible : Evidence := .no
  notExtradited : Evidence := .no
  deriving Repr

def ForeignAct.locusCondition (a : ForeignAct) (source : String) : Guard := .any [
  .fact "Die Tat ist am Tatort mit Strafe bedroht" a.punishableAtPlace [source],
  .fact "Der Tatort unterliegt keiner Strafgewalt" a.noJurisdictionAtPlace [source]]

def ForeignAct.againstGerman (a : ForeignAct) : Guard := .all [
  .fact "Die Tat ist im Ausland begangen" a.committedAbroad [againstGermanSource],
  .fact "Die Tat richtet sich gegen einen Deutschen" a.victimGerman [againstGermanSource],
  a.locusCondition againstGermanSource]

def ForeignAct.germanOffender (a : ForeignAct) : Guard := .any [
  .fact "Der Täter war zur Zeit der Tat Deutscher" a.germanAtAct [germanOffenderSource],
  .fact "Der Täter ist nach der Tat Deutscher geworden" a.becameGermanAfter [germanOffenderSource]]

def ForeignAct.foreignOffender (a : ForeignAct) : Guard := .all [
  .fact "Der Täter war zur Zeit der Tat Ausländer" a.foreignerAtAct [foreignOffenderSource],
  .fact "Der Täter ist im Inland betroffen" a.foundInGermany [foreignOffenderSource],
  .fact "Das Auslieferungsgesetz ließe die Auslieferung nach der Art der Tat zu" a.extraditionAdmissible [foreignOffenderSource],
  .fact "Er wird nicht ausgeliefert (kein Ersuchen in angemessener Frist, Ablehnung oder Undurchführbarkeit)" a.notExtradited [foreignOffenderSource]]

def ForeignAct.otherActs (a : ForeignAct) : Guard := .all [
  .fact "Die Tat ist im Ausland begangen" a.committedAbroad [otherActsSource],
  a.locusCondition otherActsSource,
  .any [a.germanOffender, a.foreignOffender]]

def ForeignAct.findings (a : ForeignAct) : List (Branch String) :=
  [⟨"stgb-7-1-against-german", [againstGermanSource], a.actor,
     "Das deutsche Strafrecht gilt für die Auslandstat gegen einen Deutschen", a.againstGerman, none⟩,
   ⟨"stgb-7-2-other", [otherActsSource, germanOffenderSource, foreignOffenderSource], a.actor,
     "Das deutsche Strafrecht gilt für die Auslandstat wegen der Person des Täters", a.otherActs, none⟩]

namespace Examples

def theftOfGermanTourist : ForeignAct := { actor := "Täter in Spanien", victimGerman := .yes, punishableAtPlace := .yes }

theorem act_against_a_german_abroad_needs_punishability_at_the_place :
    theftOfGermanTourist.againstGerman.established ∧
    ({ theftOfGermanTourist with punishableAtPlace := .no } : ForeignAct).againstGerman.established false ∧
    ({ theftOfGermanTourist with punishableAtPlace := .no, noJurisdictionAtPlace := .yes } : ForeignAct).againstGerman.established := by decide

def germanAbroad : ForeignAct := { actor := "Deutscher in Frankreich", punishableAtPlace := .yes, germanAtAct := .yes }

theorem german_offender_or_later_naturalised :
    germanAbroad.otherActs.established ∧
    ({ germanAbroad with germanAtAct := .no, becameGermanAfter := .yes } : ForeignAct).otherActs.established := by decide

def foreignerFound : ForeignAct :=
  { actor := "Ausländer in Deutschland betroffen", punishableAtPlace := .yes, foreignerAtAct := .yes,
    foundInGermany := .yes, extraditionAdmissible := .yes, notExtradited := .yes }

theorem foreigner_needs_presence_and_failed_extradition :
    foreignerFound.otherActs.established ∧
    ({ foreignerFound with notExtradited := .no } : ForeignAct).otherActs.established false ∧
    ({ foreignerFound with notExtradited := .unknown } : ForeignAct).otherActs.established = false := by decide

theorem domestic_acts_are_not_governed_by_section_7 :
    ({ germanAbroad with committedAbroad := .no } : ForeignAct).otherActs.established false ∧
    ({ theftOfGermanTourist with committedAbroad := .no } : ForeignAct).againstGerman.established false := by decide

private def demo (id description : String) (a : ForeignAct) : PackageCase :=
  ⟨"stgb-" ++ id, description, a.findings, none, [],
    ["Tatort, Staatsangehörigkeiten, Strafbarkeit am Tatort und Auslieferungslage sind festgestellt."]⟩

def cases : List PackageCase := [
  demo "7-1-tourist" "Diebstahl zum Nachteil eines deutschen Touristen in Spanien." theftOfGermanTourist,
  demo "7-1-not-punishable" "Die Tat ist am Tatort nicht strafbar." { theftOfGermanTourist with punishableAtPlace := .no },
  demo "7-1-high-seas" "Die Tat geschieht auf hoher See ohne Strafgewalt." { theftOfGermanTourist with punishableAtPlace := .no, noJurisdictionAtPlace := .yes },
  demo "7-2-1-german" "Ein Deutscher begeht in Frankreich einen Betrug." germanAbroad,
  demo "7-2-1-naturalised" "Der Täter wird nach der Tat eingebürgert." { germanAbroad with germanAtAct := .no, becameGermanAfter := .yes },
  demo "7-2-2-foreigner" "Ein Ausländer wird in Deutschland betroffen; ein Auslieferungsersuchen bleibt aus." foreignerFound,
  demo "7-2-2-extradited" "Der Ausländer wird ausgeliefert." { foreignerFound with notExtradited := .no },
  demo "7-domestic" "Die Tat wurde im Inland begangen; § 3 ist einschlägig." { germanAbroad with committedAbroad := .no }
]

end Examples

def package : Package := ⟨"foreign-acts","Geltung für Auslandstaten in anderen Fällen nach § 7 StGB",Examples.cases⟩

end GermanLegalLean.StGB.ForeignActs
