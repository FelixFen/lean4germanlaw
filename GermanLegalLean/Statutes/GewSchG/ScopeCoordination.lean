import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.GewSchG.ScopeCoordination

open BGB (Branch Package PackageCase)

abbrev minorSource := "gewschg.3.1.minor-under-care-at-act"
abbrev careRulesSource := "gewschg.3.1.care-rules-replace-1-and-2"
abbrev furtherClaimsSource := "gewschg.3.2.further-claims-unaffected"
abbrev officeExecutesSource := "gewschg.1b.1.coordination-office-executes-1a-order"
abbrev coordinationSource := "gewschg.1b.1.coordination-and-monitoring"
abbrev transferSource := "gewschg.1b.1.tasks-may-be-transferred"
abbrev threeWeeksSource := "gewschg.1b.2.three-weeks-notice-before-expiry"
abbrev regulationSource := "gewschg.1b.3.state-governments-regulation-authorization"

def minNoticeWeeks : Nat := 3

structure Facts where
  protectedPerson : String
  minorUnderCareAtAct : Evidence := .unknown
  actAgainstParentsOrCustodians : Evidence := .unknown
  furtherClaimsExist : Evidence := .unknown
  order1aExists : Evidence := .unknown
  landLawCompetentOffice : Evidence := .unknown
  coordinationPerformed : Evidence := .unknown
  complianceMonitored : Evidence := .unknown
  tasksTransferredToOtherOffice : Evidence := .unknown
  stateRegulationDeterminesOffices : Evidence := .unknown
  noticeLeadWeeks : Nat := 0
  deriving Repr

/-- Hinweis mit einem Vorlauf von mindestens drei Wochen (§ 1b Abs. 2). -/
def Facts.noticeWithinRequirement (f : Facts) : Bool :=
  minNoticeWeeks ≤ f.noticeLeadWeeks

def Facts.careDisplacement (f : Facts) : Guard := .all [
  .fact "Die verletzte oder bedrohte Person steht im Zeitpunkt einer Tat nach § 1 Abs. 1 oder Abs. 2 Satz 1 unter elterlicher Sorge, Vormundschaft oder Pflegschaft für Minderjährige" f.minorUnderCareAtAct [minorSource],
  .fact "Das Verhältnis besteht zu den Eltern oder zu sorgeberechtigten Personen" f.actAgainstParentsOrCustodians [careRulesSource]]

def Facts.furtherClaimsUnaffected (f : Facts) : Guard := .all [
  .fact "Weitergehende Ansprüche der verletzten Person bestehen" f.furtherClaimsExist [furtherClaimsSource]]

def Facts.officeExecutes (f : Facts) : Guard := .all [
  .fact "Eine Anordnung nach § 1a liegt vor" f.order1aExists [officeExecutesSource],
  .fact "Die zuständige Stelle ist nach dem Recht des Landes bestimmt, in dem das entscheidende Gericht seinen Sitz hat" f.landLawCompetentOffice [officeExecutesSource]]

def Facts.coordinationMonitoring (f : Facts) : Guard := .all [
  .fact "Eine Anordnung nach § 1a liegt vor" f.order1aExists [officeExecutesSource],
  .fact "Die Koordinierungsstelle koordiniert die Durchführung der Anordnung mit Gericht, beteiligten Stellen und Beteiligten" f.coordinationPerformed [coordinationSource],
  .fact "Die Koordinierungsstelle überwacht die Einhaltung der Anordnung durch den Täter" f.complianceMonitored [coordinationSource]]

def Facts.transferTasks (f : Facts) : Guard := .all [
  .fact "Eine Anordnung nach § 1a liegt vor" f.order1aExists [officeExecutesSource],
  .fact "Die Aufgaben der Koordinierungsstelle sind ganz oder teilweise auf andere Stellen übertragen" f.tasksTransferredToOtherOffice [transferSource]]

def Facts.threeWeeksNotice (f : Facts) : Guard := .all [
  .fact "Eine Anordnung nach § 1a liegt vor" f.order1aExists [officeExecutesSource],
  .check "Die geschützte Person wird mit einem Vorlauf von mindestens drei Wochen auf den Ablauf der Fristen nach § 1a Absatz 4 Satz 1 und 2 hingewiesen" f.noticeWithinRequirement]

def Facts.regulationAuthorization (f : Facts) : Guard := .all [
  .fact "Die für die Wahrnehmung der Aufgaben nach Absatz 1 zuständigen Stellen sind durch Rechtsverordnung der Landesregierung bestimmt" f.stateRegulationDeterminesOffices [regulationSource]]

def Facts.findings (f : Facts) : List (Branch String) :=
  [⟨"gewschg-3-care-displacement", [minorSource, careRulesSource], f.protectedPerson,
     "An die Stelle von §§ 1 und 2 treten im Verhältnis zu Eltern/sorgeberechtigten Personen die maßgebenden Sorgerechts-/Vormundschafts-/Pflegschaftsvorschriften.", f.careDisplacement, none⟩,
   ⟨"gewschg-3-further-claims", [furtherClaimsSource], f.protectedPerson,
     "Weitergehende Ansprüche werden durch dieses Gesetz nicht berührt.", f.furtherClaimsUnaffected, none⟩,
   ⟨"gewschg-1b-office-executes", [officeExecutesSource], f.protectedPerson,
     "Die Koordinierungsstelle(n) führen die Anordnung nach § 1a durch.", f.officeExecutes, none⟩,
   ⟨"gewschg-1b-coordination-monitoring", [officeExecutesSource, coordinationSource], f.protectedPerson,
     "Die Koordinierungsstelle koordiniert die Durchführung der Anordnung mit Gericht, beteiligten Stellen und Beteiligten und überwacht die Einhaltung der Anordnung durch den Täter.", f.coordinationMonitoring, none⟩,
   ⟨"gewschg-1b-transfer", [officeExecutesSource, transferSource], f.protectedPerson,
     "Aufgaben können ganz/teilweise auf andere Stellen übertragen werden.", f.transferTasks, none⟩,
   ⟨"gewschg-1b-three-weeks-notice", [officeExecutesSource, threeWeeksSource], f.protectedPerson,
     s!"Hinweis mit einem Vorlauf von {f.noticeLeadWeeks} Wochen (mindestens drei Wochen).", f.threeWeeksNotice, none⟩,
   ⟨"gewschg-1b-regulation-authorization", [regulationSource], f.protectedPerson,
     "Die Landesregierungen werden ermächtigt, durch Rechtsverordnung die zuständigen Stellen zu bestimmen.", f.regulationAuthorization, none⟩]

namespace Examples

def person : Facts := ⟨"Mara Klein", .unknown, .unknown, .unknown, .unknown, .unknown, .unknown, .unknown, .unknown, .unknown, 0⟩

theorem care_displacement_requires_care_and_parent_relation :
    ({ person with minorUnderCareAtAct := .yes, actAgainstParentsOrCustodians := .yes } : Facts).careDisplacement.established = true ∧
    ({ person with minorUnderCareAtAct := .no, actAgainstParentsOrCustodians := .yes } : Facts).careDisplacement.established false = true ∧
    ({ person with minorUnderCareAtAct := .unknown, actAgainstParentsOrCustodians := .yes } : Facts).careDisplacement.established = false ∧
    ({ person with minorUnderCareAtAct := .unknown, actAgainstParentsOrCustodians := .yes } : Facts).careDisplacement.established false = false := by decide

theorem further_claims_unaffected_if_established :
    ({ person with furtherClaimsExist := .yes } : Facts).furtherClaimsUnaffected.established = true ∧
    ({ person with furtherClaimsExist := .no } : Facts).furtherClaimsUnaffected.established false = true := by decide

theorem office_executes_and_coordinates_1a_order :
    let f : Facts := { person with order1aExists := .yes, landLawCompetentOffice := .yes, coordinationPerformed := .yes, complianceMonitored := .yes }
    f.officeExecutes.established = true ∧ f.coordinationMonitoring.established = true ∧
    ({ person with order1aExists := .yes, landLawCompetentOffice := .no } : Facts).officeExecutes.established false = true ∧
    ({ person with order1aExists := .yes, landLawCompetentOffice := .yes, coordinationPerformed := .unknown, complianceMonitored := .yes } : Facts).coordinationMonitoring.established = false := by decide

theorem tasks_may_be_transferred_with_1a_order :
    ({ person with order1aExists := .yes, tasksTransferredToOtherOffice := .yes } : Facts).transferTasks.established = true ∧
    ({ person with order1aExists := .yes, tasksTransferredToOtherOffice := .no } : Facts).transferTasks.established false = true := by decide

theorem three_weeks_minimum_notice_lead :
    minNoticeWeeks = 3 ∧
    ({ person with order1aExists := .yes, noticeLeadWeeks := 3 } : Facts).noticeWithinRequirement = true ∧
    ({ person with order1aExists := .yes, noticeLeadWeeks := 2 } : Facts).noticeWithinRequirement = false ∧
    ({ person with order1aExists := .yes, noticeLeadWeeks := 3 } : Facts).threeWeeksNotice.established = true ∧
    ({ person with order1aExists := .yes, noticeLeadWeeks := 2 } : Facts).threeWeeksNotice.established false = true ∧
    ({ person with order1aExists := .yes, noticeLeadWeeks := 4 } : Facts).threeWeeksNotice.established = true := by decide

theorem regulation_authorization_established :
    ({ person with stateRegulationDeterminesOffices := .yes } : Facts).regulationAuthorization.established = true ∧
    ({ person with stateRegulationDeterminesOffices := .no } : Facts).regulationAuthorization.established false = true := by decide

private def demo (id description : String) (f : Facts) : PackageCase :=
  ⟨"scope-coordination-" ++ id, description, f.findings, none, [],
    ["Die genannten Sorgerechts-, § 1a-Anordnungs-, Koordinierungs- und Fristenumstände sind festgestellt; das Bestehen einer Anordnung nach § 1a ist Evidence-Prämisse."]⟩

def cases : List PackageCase := [
  demo "3-care-displacement" "Die verletzte Person stand bei der Tat unter elterlicher Sorge; das Verhältnis zu den Eltern ist festgestellt."
    { person with minorUnderCareAtAct := .yes, actAgainstParentsOrCustodians := .yes },
  demo "3-care-refuted" "Die verletzte Person stand bei der Tat nicht unter elterlicher Sorge, Vormundschaft oder Pflegschaft."
    { person with minorUnderCareAtAct := .no, actAgainstParentsOrCustodians := .yes },
  demo "3-care-open" "Ob die verletzte Person bei der Tat unter elterlicher Sorge stand, ist nicht festgestellt."
    { person with minorUnderCareAtAct := .unknown, actAgainstParentsOrCustodians := .yes },
  demo "3-further-claims" "Weitergehende Ansprüche der verletzten Person bestehen."
    { person with furtherClaimsExist := .yes },
  demo "1b-office-coordination" "Eine Anordnung nach § 1a liegt vor; die landesrechtlich zuständige Stelle koordiniert und überwacht."
    { person with order1aExists := .yes, landLawCompetentOffice := .yes, coordinationPerformed := .yes, complianceMonitored := .yes },
  demo "1b-three-weeks-refuted" "Die geschützte Person wird mit nur zwei Wochen Vorlauf auf den Ablauf der § 1a-Fristen hingewiesen."
    { person with order1aExists := .yes, noticeLeadWeeks := 2 },
  demo "1b-three-weeks" "Die geschützte Person wird mit drei Wochen Vorlauf auf den Ablauf der § 1a-Fristen hingewiesen."
    { person with order1aExists := .yes, noticeLeadWeeks := 3 },
  demo "1b-transfer" "Die Aufgaben der Koordinierungsstelle sind auf andere Stellen übertragen."
    { person with order1aExists := .yes, tasksTransferredToOtherOffice := .yes },
  demo "1b-regulation" "Die zuständigen Stellen sind durch Rechtsverordnung der Landesregierung bestimmt."
    { person with stateRegulationDeterminesOffices := .yes }
]

end Examples

def package : Package := ⟨"scope-coordination", "Geltungsbereich, Konkurrenzen und Koordinierungsstelle nach §§ 3, 1b GewSchG", Examples.cases⟩

end GermanLegalLean.GewSchG.ScopeCoordination
