import GermanLegalLean.Statutes.HGB.CommercialRetentionSatisfaction
import GermanLegalLean.Statutes.HGB.CommercialRetentionCases

namespace GermanLegalLean.HGB.CommercialRetentionSatisfaction
namespace Examples

open BGB.AvoidanceGrounds (Moment)

def retained := CommercialRetention.Examples.base
def saleAuthority : Moment := ⟨date("2026-03-18"),0⟩
def warning : Moment := ⟨date("2026-03-20"),0⟩
def sale : Moment := ⟨date("2026-03-28"),0⟩

def goodTitle : Title :=
  ⟨"Titel A",retained.creditor.id,retained.debtor.id,retained.claim,retained.item,
    .occurred ⟨date("2026-03-19"),0⟩,.yes,.unknown⟩

def base : Review :=
  ⟨retained,.selfHelpSale,.occurred sale,.owner retained.debtor.id,.identified goodTitle,
    ⟨.occurred saleAuthority,.occurred warning,.yes,.unknown,.no,.yes⟩⟩

def security : Review := { base with retention := CommercialRetention.Examples.deposit }
def noRetention : Review := { base with retention := CommercialRetention.Examples.withoutConsent }
def retentionOpen : Review := { base with retention := CommercialRetention.Examples.dueOpen }
def enforcement : Review := { base with route := .enforcement, title := .absent }
def wrongRoute : Review := { base with route := .other }
def routeOpen : Review := { base with route := .unresolved }
def early : Review := { base with saleAt := .occurred ⟨date("2026-03-27"),86399⟩ }
def warningOpen : Review := { base with standstill := { base.standstill with warning := .unknown } }
def warningImpracticable : Review :=
  { base with saleAt := .occurred ⟨date("2026-03-26"),0⟩,
              standstill := { base.standstill with warning := .absent, warningImpracticable := .yes } }
def titleMissing : Review := { base with title := .absent }
def titleOpen : Review := { base with title := .unknown }
def differentTitle : Review := { base with title := .identified { goodTitle with claim := "Anderer Anspruch" } }
def titleLate : Review := { base with title := .identified { goodTitle with obtained := .occurred ⟨date("2026-03-29"),0⟩ } }
def creditorOwns : Review :=
  { base with retention := CommercialRetention.Examples.retransferFromDebtor, ownerForSatisfaction := .creditor }
def differentOwner : Review := { base with ownerForSatisfaction := .owner "Erwerber D" }
def rightOwnerTitle : Review := { differentOwner with title := .identified { goodTitle with against := "Erwerber D" } }
def ownerOpen : Review := { base with ownerForSatisfaction := .unresolved }
def contemplatedSale : Review := { titleMissing with saleAt := .absent }

def boundThird := CommercialRetention.Examples.boundThird
def freeThird := CommercialRetention.Examples.freeThird
def thirdOpen := CommercialRetention.Examples.thirdOpen

def generalVenue : Venue := ⟨"Gericht A",.yes,.no,.yes⟩
def branchVenue : Venue := ⟨"Gericht B",.no,.yes,.yes⟩
def wrongVenue : Venue := ⟨"Gericht C",.no,.no,.yes⟩
def venueOpen : Venue := ⟨"Gericht D",.no,.unknown,.yes⟩
def wrongAction : Venue := { generalVenue with actionForPermissionToSatisfy := .no }

set_option maxHeartbeats 1500000

theorem satisfaction_and_priority_depend_on_an_exercisable_right_and_binding_defences :
    base.canSeekSatisfaction.established ∧ security.canSeekSatisfaction.established false ∧
    noRetention.canSeekSatisfaction.established false ∧ (base.hasPriority boundThird .yes).established ∧
    !(retentionOpen.canSeekSatisfaction.established || retentionOpen.canSeekSatisfaction.established false) ∧
    (base.hasPriority freeThird .yes).established false ∧ (base.hasPriority boundThird .no).established false ∧
    !((base.hasPriority thirdOpen .yes).established || (base.hasPriority thirdOpen .yes).established false) := by decide

theorem applicable_pledge_rules_and_waiting_period_depend_on_satisfaction_procedure :
    base.pledgeLawApplies.established ∧ enforcement.pledgeLawApplies.established ∧
    wrongRoute.pledgeLawApplies.established false ∧ enforcement.weekApplies.established false ∧
    base.weekElapsed.established ∧ early.weekElapsed.established false ∧
    warningImpracticable.weekElapsed.established ∧
    !(warningOpen.weekElapsed.established || warningOpen.weekElapsed.established false) := by decide

theorem out_of_court_sale_requires_a_prior_title_covering_the_correct_party_and_claim :
    base.titleConditionMet.established ∧ enforcement.titleRequired.established false ∧
    differentTitle.titleConditionMet.established false ∧ differentOwner.titleConditionMet.established false ∧
    rightOwnerTitle.titleConditionMet.established ∧ creditorOwns.titleConditionMet.established ∧
    creditorOwns.usesDebtorAsOwner.established ∧ base.usesDebtorAsOwner.established false ∧
    !(ownerOpen.usesDebtorAsOwner.established || ownerOpen.usesDebtorAsOwner.established false) := by decide

theorem missing_or_late_title_makes_the_out_of_court_sale_unlawful :
    titleMissing.saleUnlawfulWithoutTitle.established ∧ titleLate.saleUnlawfulWithoutTitle.established ∧
    base.saleUnlawfulWithoutTitle.established false ∧ enforcement.saleUnlawfulWithoutTitle.established false ∧
    contemplatedSale.saleUnlawfulWithoutTitle.established false ∧
    !(titleOpen.saleUnlawfulWithoutTitle.established || titleOpen.saleUnlawfulWithoutTitle.established false) := by decide

theorem the_action_for_permission_allows_either_creditor_venue :
    (base.permittedVenue generalVenue).established ∧ (base.permittedVenue branchVenue).established ∧
    (base.permittedVenue wrongVenue).established false ∧ (base.permittedVenue wrongAction).established false ∧
    !((base.permittedVenue venueOpen).established || (base.permittedVenue venueOpen).established false) := by decide

private def row (id details : String) (r : Review) (third : CommercialRetention.ThirdParty := boundThird)
    (thirdRight : Evidence := .yes) (venue : Venue := generalVenue) : BGB.PackageCase :=
  let check := r.retention.receivableDeal.assessment
  ⟨"hgb-commercial-retention-satisfaction-" ++ id, details, [
    check.finding rightSource [rightSource] "Der Gläubiger kann Befriedigung aus dem zurückbehaltenen Gegenstand verlangen"
      r.canSeekSatisfaction,
    check.finding prioritySource [prioritySource] "Die Befriedigung geht dem bezeichneten Drittrecht vor"
      (r.hasPriority third thirdRight),
    check.finding pledgeRulesSource [pledgeRulesSource] "Auf die Befriedigung finden die Vorschriften für das Pfandrecht Anwendung"
      r.pledgeLawApplies,
    check.finding weekSource [weekSource] "Beim konkreten Pfandverkauf gilt die einwöchige Wartefrist"
      r.weekApplies,
    check.finding "elapsed-wait" [weekSource] "Die einwöchige Wartefrist ist für diesen Verkauf abgelaufen" r.weekElapsed,
    check.finding titleSource [titleSource] "Für den Verkauf liegt der erforderliche vollstreckbare Titel rechtzeitig vor"
      r.titleConditionMet,
    check.finding debtorSource [debtorSource] "Wegen Eigentums des Gläubigers finden die Eigentümervorschriften auf den Schuldner Anwendung"
      r.usesDebtorAsOwner,
    check.finding unlawfulSource [unlawfulSource] "Der außergerichtliche Verkauf ist wegen fehlenden Titels nicht rechtmäßig"
      r.saleUnlawfulWithoutTitle,
    check.finding venueSource [venueSource] "Das Gericht ist für die Klage auf Gestattung der Befriedigung nach § 371 Abs. 4 HGB zuständig"
      (r.permittedVenue venue)
    ], check.asOf.tick?, [], []⟩

def cases : List BGB.PackageCase := [
  row "retained-goods-sale" "Der Gläubiger behält die Sache rechtmäßig zurück, hat einen vollstreckbaren Titel und wartet bis zum Ablauf der Woche." base,
  row "retention-absent" "Die Sache gelangte ohne den Willen des Schuldners in den Besitz des Gläubigers." noRetention,
  row "retention-open" "Die Fälligkeit der Forderung und damit das Zurückbehaltungsrecht sind streitig." retentionOpen,
  row "security-provided" "Der Schuldner hat eine taugliche Sicherheit geleistet und damit die Ausübung verhindert." security,
  row "third-right-bound" "Der Dritte hat ein Recht an der Sache und muss die Einwendungen gegen den Schuldner gegen sich gelten lassen." base boundThird,
  row "third-right-unbound" "Das Recht des Dritten ist von den Einwendungen gegen den Schuldner unberührt." base freeThird,
  row "third-right-open" "Es ist ungeklärt, ob der Dritte die Einwendungen gegen sich gelten lassen muss." base thirdOpen,
  row "no-third-right" "Für den Dritten ist kein Recht an der Sache festgestellt." base boundThird .no,
  row "enforcement-route" "Die Befriedigung erfolgt im Wege der Zwangsvollstreckung." enforcement,
  row "unrecognised-route" "Der Gläubiger will sich in einem anderen als den erfassten Verfahren befriedigen." wrongRoute,
  row "sale-route-open" "Ob ein außergerichtlicher Pfandverkauf stattfinden soll, bleibt offen." routeOpen,
  row "sale-on-last-day" "Der Verkauf liegt auf dem letzten Tag der Wartewoche." early,
  row "warning-date-open" "Der Zeitpunkt der Androhung ist noch ungeklärt." warningOpen,
  row "warning-impracticable" "Die Androhung ist untunlich. Der Verkauf erfolgt nach Ablauf der Wartewoche ab Verkaufsberechtigung." warningImpracticable,
  row "title-missing" "Der Gläubiger verkauft ohne vollstreckbaren Titel für die Befriedigung." titleMissing,
  row "title-open" "Ob für die Befriedigung ein vollstreckbarer Titel erlangt wurde, bleibt offen." titleOpen,
  row "different-claim-title" "Das vorgelegte Urteil betrifft eine andere Forderung." differentTitle,
  row "title-later-than-sale" "Der Titel wird erst nach dem Pfandverkauf erlangt." titleLate,
  row "creditor-owned-goods" "Der Gläubiger ist Eigentümer und zur Rückübertragung verpflichtet. Der Titel richtet sich gegen den Schuldner." creditorOwns,
  row "wrong-owner-title" "Der Gegenstand gehört der für den Pfandverkauf maßgeblichen dritten Person. Der Titel richtet sich gegen den Schuldner." differentOwner,
  row "title-against-new-owner" "Der Titel richtet sich gegen den für die Befriedigung maßgeblichen Dritten." rightOwnerTitle,
  row "ownership-open" "Ob der Gläubiger selbst Eigentümer ist, bleibt ungeklärt." ownerOpen,
  row "sale-not-yet" "Ein Verkauf ohne Titel wird erwogen, hat aber noch nicht stattgefunden." contemplatedSale,
  row "general-venue" "Die Klage wird beim Gericht am allgemeinen Gerichtsstand des Gläubigers erhoben." base (venue := generalVenue),
  row "branch-venue" "Die Klage wird beim Gericht am Gerichtsstand der Niederlassung des Gläubigers erhoben." base (venue := branchVenue),
  row "wrong-venue" "Das Gericht liegt weder am allgemeinen noch am Niederlassungsgerichtsstand des Gläubigers." base (venue := wrongVenue),
  row "unknown-venue" "Ob die Niederlassung im Bezirk des Gerichts liegt, bleibt offen." base (venue := venueOpen),
  row "wrong-action" "Die Klage betrifft nicht die Gestattung der Befriedigung." base (venue := wrongAction)
]

end Examples

def package : BGB.Package := ⟨"commercial-retention-satisfaction", "Befriedigung aus zurückbehaltenen Gegenständen nach § 371 HGB", Examples.cases⟩

end GermanLegalLean.HGB.CommercialRetentionSatisfaction
