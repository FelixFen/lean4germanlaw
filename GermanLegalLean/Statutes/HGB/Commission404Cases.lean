import GermanLegalLean.Statutes.HGB.Commission404
import GermanLegalLean.Statutes.HGB.Commission383Cases

namespace GermanLegalLean.HGB.Commission404
namespace Examples

def contract := Commission383.Examples.contract
def claim : Commission397.Claim := ⟨contract.agent,contract.principal,.yes,.commission,contract.subjectId,.no⟩
def principalOwned : Commission397.Review := ⟨contract,claim,.yes,.principal,.yes,.none⟩
def recordedLien : Review := ⟨⟨principalOwned,.yes⟩,.yes⟩
def agentOwned : Review :=
  ⟨⟨{ principalOwned with owner := .agent },.yes⟩,.yes⟩
def differentClaim : Review :=
  ⟨⟨{ principalOwned with claim := { claim with kind := .other } },.yes⟩,.yes⟩
def noPossession : Review :=
  ⟨⟨{ principalOwned with possession := .no, dispositionViaTitle := .none },.yes⟩,.yes⟩
def validTitle : Review :=
  ⟨⟨{ principalOwned with possession := .no, dispositionViaTitle := .billOfLading .yes },.yes⟩,.yes⟩
def noRemedy : Review := { recordedLien with secured := { recordedLien.secured with remediesAvailable := .no } }
def selfEntryOpen : Review := { recordedLien with validSelfEntry := .disputed }
def noSelfEntry : Review := { recordedLien with validSelfEntry := .no }

theorem lien_conditions_are_still_required :
    recordedLien.lien.established ∧ validTitle.lien.established ∧
    differentClaim.lien.established false ∧ noPossession.lien.established false := by decide

theorem statutory_satisfaction_can_use_agent_owned_goods :
    agentOwned.satisfaction.established ∧ agentOwned.lien.established false ∧
    recordedLien.satisfaction.established ∧ noRemedy.satisfaction.established false := by decide

theorem the_extension_depends_on_actual_self_entry :
    noSelfEntry.lien.established false ∧ noSelfEntry.satisfaction.established false ∧
    !(selfEntryOpen.lien.established || selfEntryOpen.lien.established false) ∧
    !(selfEntryOpen.satisfaction.established || selfEntryOpen.satisfaction.established false) := by decide

private def row (id description : String) (r : Review) : BGB.PackageCase :=
  let a := r.secured.security.contract.assessment
  ⟨"hgb-commission-404-" ++ id,description,[
    a.finding lienSource [lienSource]
      "Der Kommissionär hat auch im Selbsteintritt ein Pfandrecht nach § 397 HGB" r.lien,
    a.finding satisfactionSource [satisfactionSource]
      "Der Kommissionär darf sich im Selbsteintritt nach Maßgabe der Pfandvorschriften aus dem Gut befriedigen"
      r.satisfaction],a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "principal-owned" "Ein wirksamer Selbsteintritt betrifft die dem Kommittenten gehörende Ware im Besitz des Kommissionärs." recordedLien,
  row "agent-owned" "Der Kommissionär ist selbst Eigentümer der Ware. Er erfüllt die Voraussetzungen der Befriedigung aus dem Gut." agentOwned,
  row "outside-claim" "Die Forderung hat weder die erforderliche Kategorie noch stammt sie aus laufender Kommissionsrechnung." differentClaim,
  row "without-control" "Der Kommissionär hat weder Besitz noch kann er mittels eines Papiers über das Gut verfügen." noPossession,
  row "control-by-bill-of-lading" "Der Kommissionär kann das Kommissionsgut mittels Konnossements disponieren." validTitle,
  row "realisation-unavailable" "Das Pfandrecht besteht, die Voraussetzungen der konkreten Verwertung fehlen." noRemedy,
  row "self-entry-disputed" "Ein wirksamer Selbsteintritt ist zwischen den Beteiligten streitig." selfEntryOpen,
  row "no-self-entry" "Das Ausführungsgeschäft findet mit einem Dritten statt. Geprüft wird die besondere Regelung für Selbsteintritt." noSelfEntry
]

end Examples

def package : BGB.Package :=
  ⟨"commission-404","Pfandrecht und Befriedigung beim Selbsteintritt nach § 404 HGB",Examples.cases⟩

end GermanLegalLean.HGB.Commission404
