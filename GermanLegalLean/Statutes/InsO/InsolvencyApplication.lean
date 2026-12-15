import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.InsO.InsolvencyApplication

open BGB (Branch Package PackageCase)

abbrev writtenApplicationOnlySource := "inso.13.1.1.written-application-only"
abbrev entitledApplicantsSource := "inso.13.1.1.entitled-applicants"
abbrev creditorListAnnexSource := "inso.13.1.3.creditor-list-annex"
abbrev withdrawalSource := "inso.13.2.1.withdrawal-until-decision"
abbrev cureInadmissibleSource := "inso.13.3.1.cure-inadmissible-application"
abbrev creditorApplicationRequirementsSource := "inso.14.1.1.creditor-application-requirements"
abbrev fulfilmentDoesNotBarSource := "inso.14.1.2.fulfilment-does-not-bar"
abbrev debtorHearingSource := "inso.14.2.1.debtor-hearing"
abbrev costsAfterFulfilmentSource := "inso.14.3.1.costs-after-fulfilment"
abbrev organsEntitledSource := "inso.15.1.1.organs-entitled"
abbrev leaderlessShareholdersSource := "inso.15.1.2.leaderless-shareholders-and-supervisory"
abbrev notAllOrgansCredibleGroundSource := "inso.15.2.1.not-all-organs-credible-ground"
abbrev leaderlessnessCredibleSource := "inso.15.2.2.leaderlessness-credible"
abbrev hearingRemainingMembersSource := "inso.15.2.3.hearing-remaining-members"
abbrev groundRequiredSource := "inso.16.1.1.ground-required"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]

/-! ## Eröffnungsantrag -/

inductive ApplicantKind where
  | creditor | debtor | organMember | personallyLiablePartner | liquidator
  | shareholder | supervisoryBoardMember
  deriving BEq, DecidableEq, Repr

structure Applicant where
  name : String
  kind : ApplicantKind := .creditor
  written : Evidence := .unknown
  legalInterest : Evidence := .unknown
  claimCredible : Evidence := .unknown
  groundCredible : Evidence := .unknown
  groundGiven : Evidence := .unknown
  leaderless : Evidence := .unknown
  leaderlessCredible : Evidence := .unknown
  allOrgansApplied : Bool := true
  opened : Evidence := .unknown
  finallyDismissed : Evidence := .unknown
  claimFulfilledAfterApplication : Evidence := .unknown
  applicationDismissedAsUnfounded : Evidence := .unknown
  courtHeardDebtor : Evidence := .unknown
  creditorListAttached : Evidence := .unknown
  applicationInadmissible : Evidence := .unknown
  remainingMembersHeard : Evidence := .unknown
  deriving Repr

def Applicant.named (a : Applicant) : Guard :=
  .check "Der Antragsteller ist bezeichnet" !a.name.isEmpty

def Applicant.writtenApplication (a : Applicant) : Guard := .all [
  a.named,
  fact writtenApplicationOnlySource "Der Antrag ist schriftlich gestellt" a.written]

def Applicant.entitledGeneral (a : Applicant) : Guard := .all [
  a.named,
  .check "Der Antragsteller ist Gläubiger oder Schuldner"
    (decide (a.kind = .creditor ∨ a.kind = .debtor))]

def Applicant.entitledOrgans (a : Applicant) : Guard := .all [
  a.named,
  .check "Der Antragsteller ist Mitglied des Vertretungsorgans, persönlich haftender Gesellschafter oder Abwickler"
    (decide (a.kind = .organMember ∨ a.kind = .personallyLiablePartner ∨ a.kind = .liquidator))]

def Applicant.entitledLeaderlessPersons (a : Applicant) : Guard := .any [
  .all [a.named,
    .check "Der Antragsteller ist Gesellschafter" (decide (a.kind = .shareholder)),
    fact leaderlessShareholdersSource "Bei einer juristischen Person liegt Führungslosigkeit vor" a.leaderless],
  .all [a.named,
    .check "Der Antragsteller ist Mitglied des Aufsichtsrats" (decide (a.kind = .supervisoryBoardMember)),
    fact leaderlessShareholdersSource "Bei einer juristischen Person liegt Führungslosigkeit vor" a.leaderless]]

def Applicant.entitledToApply (a : Applicant) : Guard := .any [
  a.entitledGeneral, a.entitledOrgans, a.entitledLeaderlessPersons]

def Applicant.creditorListAnnex (a : Applicant) : Guard := .all [
  a.named,
  .check "Der Antragsteller ist der Schuldner" (decide (a.kind = .debtor)),
  fact creditorListAnnexSource
    "Dem Antrag des Schuldners ist ein Verzeichnis der Gläubiger und ihrer Forderungen beigefügt"
    a.creditorListAttached]

def Applicant.withdrawalPossible (a : Applicant) : Guard := .all [
  a.named,
  .deny (fact withdrawalSource "Das Insolvenzverfahren ist eröffnet" a.opened),
  .deny (fact withdrawalSource "Der Antrag ist rechtskräftig abgewiesen" a.finallyDismissed)]

def Applicant.cureInadmissibleApplication (a : Applicant) : Guard := .all [
  a.named,
  fact cureInadmissibleSource "Der Eröffnungsantrag ist unzulässig" a.applicationInadmissible]

def Applicant.groundCredibleUnlessAllApplied (a : Applicant) : Guard := .any [
  .check "Alle in § 15 Abs. 2 Satz 1 genannten Personen haben den Antrag gestellt" a.allOrgansApplied,
  fact notAllOrgansCredibleGroundSource "Der Eröffnungsgrund wird glaubhaft gemacht" a.groundCredible]

def Applicant.leaderlessCredibleIfShareholderOrSupervisory (a : Applicant) : Guard := .any [
  .check "Der Antragsteller ist weder Gesellschafter noch Mitglied des Aufsichtsrats"
    (decide (a.kind ≠ .shareholder ∧ a.kind ≠ .supervisoryBoardMember)),
  fact leaderlessnessCredibleSource "Die Führungslosigkeit wird glaubhaft gemacht" a.leaderlessCredible]

def Applicant.admissibleApplication (a : Applicant) : Guard := .all [
  a.writtenApplication, a.entitledToApply, a.groundCredibleUnlessAllApplied,
  a.leaderlessCredibleIfShareholderOrSupervisory]

/-! ## Gläubigerantrag -/

def Applicant.creditorRequirements (a : Applicant) : Guard := .all [
  a.named,
  .check "Der Antragsteller ist Gläubiger" (decide (a.kind = .creditor)),
  fact creditorApplicationRequirementsSource
    "Der Gläubiger hat ein rechtliches Interesse an der Eröffnung des Insolvenzverfahrens" a.legalInterest,
  fact creditorApplicationRequirementsSource "Der Gläubiger macht seine Forderung glaubhaft" a.claimCredible,
  fact creditorApplicationRequirementsSource "Der Gläubiger macht den Eröffnungsgrund glaubhaft" a.groundCredible]

def Applicant.creditorApplicationAdmissible (a : Applicant) : Guard := .all [
  a.writtenApplication, a.creditorRequirements]

def Applicant.fulfilmentDoesNotBar (a : Applicant) : Guard := .all [
  a.creditorApplicationAdmissible,
  fact fulfilmentDoesNotBarSource "Die Forderung wird nach der Antragstellung erfüllt"
    a.claimFulfilledAfterApplication]

def Applicant.debtorHearing (a : Applicant) : Guard := .all [
  a.creditorApplicationAdmissible,
  fact debtorHearingSource "Der Schuldner wurde vom Insolvenzgericht gehört" a.courtHeardDebtor]

def Applicant.costsAfterFulfilment (a : Applicant) : Guard := .all [
  a.named,
  .check "Der Antragsteller ist Gläubiger" (decide (a.kind = .creditor)),
  fact costsAfterFulfilmentSource "Die Forderung des Gläubigers wird nach Antragstellung erfüllt"
    a.claimFulfilledAfterApplication,
  fact costsAfterFulfilmentSource "Der Antrag wird als unbegründet abgewiesen"
    a.applicationDismissedAsUnfounded]

/-! ## Antragstellung bei juristischen Personen und Eröffnungsgrund -/

def Applicant.notAllOrgansCredibleGround (a : Applicant) : Guard := .all [
  a.named,
  .check "Der Antrag wird nicht von allen genannten Personen gestellt" !a.allOrgansApplied,
  .any [a.entitledOrgans, a.entitledLeaderlessPersons],
  fact notAllOrgansCredibleGroundSource "Der Eröffnungsgrund wird glaubhaft gemacht" a.groundCredible,
  a.leaderlessCredibleIfShareholderOrSupervisory]

def Applicant.leaderlessCredibleApplication (a : Applicant) : Guard := .all [
  a.named,
  .check "Der Antragsteller ist Gesellschafter oder Mitglied des Aufsichtsrats"
    (decide (a.kind = .shareholder ∨ a.kind = .supervisoryBoardMember)),
  fact leaderlessnessCredibleSource "Die Führungslosigkeit wird glaubhaft gemacht" a.leaderlessCredible]

def Applicant.hearingRemainingMembers (a : Applicant) : Guard := .all [
  a.notAllOrgansCredibleGround,
  fact hearingRemainingMembersSource
    "Die übrigen Mitglieder des Vertretungsorgans, persönlich haftenden Gesellschafter, Gesellschafter der juristischen Person, Mitglieder des Aufsichtsrats oder Abwickler wurden gehört"
    a.remainingMembersHeard]

def Applicant.openingRequiresGround (a : Applicant) : Guard :=
  .deny (fact groundRequiredSource "Ein Eröffnungsgrund ist gegeben" a.groundGiven)

/-- Alle Befunde zu einem Antragsteller. -/
def Applicant.findings (a : Applicant) : List (Branch String) := [
  ⟨"inso-13-1-written-application-only", [writtenApplicationOnlySource], a.name,
     "Das Insolvenzverfahren wird nur auf schriftlichen Antrag eröffnet", a.writtenApplication, none⟩,
  ⟨"inso-13-1-entitled-applicants", [entitledApplicantsSource], a.name,
     "Antragsberechtigt sind die Gläubiger und der Schuldner", a.entitledGeneral, none⟩,
  ⟨"inso-13-1-creditor-list-annex", [creditorListAnnexSource], a.name,
     "Dem Antrag des Schuldners ist ein Verzeichnis der Gläubiger und ihrer Forderungen beizufügen",
     a.creditorListAnnex, none⟩,
  ⟨"inso-13-15-admissible-application",
     [writtenApplicationOnlySource, entitledApplicantsSource, organsEntitledSource,
      leaderlessShareholdersSource, notAllOrgansCredibleGroundSource, leaderlessnessCredibleSource],
     a.name, "Der Antrag ist zulässig", a.admissibleApplication, none⟩,
  ⟨"inso-13-2-withdrawal-until-decision", [withdrawalSource], a.name,
     "Der Antrag kann zurückgenommen werden, bis das Insolvenzverfahren eröffnet oder der Antrag rechtskräftig abgewiesen ist",
     a.withdrawalPossible, none⟩,
  ⟨"inso-13-3-cure-inadmissible-application", [cureInadmissibleSource], a.name,
     "Das Insolvenzgericht fordert unverzüglich auf, den Mangel zu beheben, und räumt eine angemessene Frist ein",
     a.cureInadmissibleApplication, none⟩,
  ⟨"inso-14-1-creditor-application-admissible",
     [writtenApplicationOnlySource, creditorApplicationRequirementsSource], a.name,
     "Der Antrag eines Gläubigers ist zulässig", a.creditorApplicationAdmissible, none⟩,
  ⟨"inso-14-1-fulfilment-does-not-bar",
     [writtenApplicationOnlySource, creditorApplicationRequirementsSource, fulfilmentDoesNotBarSource], a.name,
     "Der Antrag wird nicht allein dadurch unzulässig, dass die Forderung erfüllt wird",
     a.fulfilmentDoesNotBar, none⟩,
  ⟨"inso-14-2-debtor-hearing",
     [writtenApplicationOnlySource, creditorApplicationRequirementsSource, debtorHearingSource], a.name,
     "Das Insolvenzgericht hat den Schuldner gehört", a.debtorHearing, none⟩,
  ⟨"inso-14-3-costs-after-fulfilment", [costsAfterFulfilmentSource], a.name,
     "Der Schuldner hat die Kosten des Verfahrens zu tragen", a.costsAfterFulfilment, none⟩,
  ⟨"inso-15-1-organs-entitled", [organsEntitledSource], a.name,
     "Die Mitglieder des Vertretungsorgans, die persönlich haftenden Gesellschafter und die Abwickler sind zur Antragstellung berechtigt",
     a.entitledOrgans, none⟩,
  ⟨"inso-15-1-leaderless-shareholders-and-supervisory", [leaderlessShareholdersSource], a.name,
     "Im Fall der Führungslosigkeit sind Gesellschafter und Mitglieder des Aufsichtsrats zur Antragstellung berechtigt",
     a.entitledLeaderlessPersons, none⟩,
  ⟨"inso-entitled-to-apply",
     [entitledApplicantsSource, organsEntitledSource, leaderlessShareholdersSource], a.name,
     "Der Antragsteller ist zur Antragstellung berechtigt", a.entitledToApply, none⟩,
  ⟨"inso-15-2-not-all-organs-credible-ground",
     [organsEntitledSource, leaderlessShareholdersSource, notAllOrgansCredibleGroundSource,
      leaderlessnessCredibleSource], a.name,
     "Der nicht von allen gestellte Antrag ist zulässig, wenn der Eröffnungsgrund glaubhaft gemacht wird",
     a.notAllOrgansCredibleGround, none⟩,
  ⟨"inso-15-2-leaderlessness-credible", [leaderlessnessCredibleSource], a.name,
     "Bei Antragstellung durch Gesellschafter oder Mitglieder des Aufsichtsrats ist auch die Führungslosigkeit glaubhaft zu machen",
     a.leaderlessCredibleApplication, none⟩,
  ⟨"inso-15-2-hearing-remaining-members",
     [organsEntitledSource, leaderlessShareholdersSource, notAllOrgansCredibleGroundSource,
      leaderlessnessCredibleSource, hearingRemainingMembersSource], a.name,
     "Das Insolvenzgericht hat die übrigen Mitglieder gehört", a.hearingRemainingMembers, none⟩,
  ⟨"inso-16-opening-requires-ground", [groundRequiredSource], a.name,
     "Die Eröffnung des Insolvenzverfahrens ist ohne gegebenen Eröffnungsgrund ausgeschlossen",
     a.openingRequiresGround, none⟩]

namespace Examples

def debtorWritten : Applicant :=
  { name := "Schuldnerin S", kind := .debtor, written := .yes, creditorListAttached := .yes,
    groundGiven := .yes, opened := .no, finallyDismissed := .no, allOrgansApplied := true }

def withdrawalAfterOpening : Applicant :=
  { debtorWritten with name := "Schuldner T", opened := .yes }

def cureApplicant : Applicant :=
  { name := "Gläubiger G", kind := .creditor, written := .no, legalInterest := .no,
    claimCredible := .yes, groundCredible := .yes, applicationInadmissible := .yes,
    claimFulfilledAfterApplication := .no, groundGiven := .yes, allOrgansApplied := true }

def creditorApplication : Applicant :=
  { name := "Gläubigerin G", kind := .creditor, written := .yes, legalInterest := .yes,
    claimCredible := .yes, groundCredible := .yes, claimFulfilledAfterApplication := .no,
    courtHeardDebtor := .yes, groundGiven := .yes, opened := .no, finallyDismissed := .no,
    applicationDismissedAsUnfounded := .no, allOrgansApplied := true }

def creditorFulfilled : Applicant :=
  { creditorApplication with name := "Gläubiger H", claimFulfilledAfterApplication := .yes }

def costsCase : Applicant :=
  { creditorFulfilled with name := "Gläubiger I", applicationDismissedAsUnfounded := .yes, groundGiven := .no }

def organAllApplied : Applicant :=
  { name := "Geschäftsführer G", kind := .organMember, written := .yes,
    allOrgansApplied := true, groundGiven := .yes }

def organNotAllCredible : Applicant :=
  { name := "Geschäftsführerin G", kind := .organMember, written := .yes,
    allOrgansApplied := false, groundCredible := .yes, remainingMembersHeard := .yes,
    groundGiven := .yes }

def shareholderLeaderless : Applicant :=
  { name := "Gesellschafter S", kind := .shareholder, written := .yes, leaderless := .yes,
    leaderlessCredible := .yes, groundCredible := .yes, allOrgansApplied := false,
    remainingMembersHeard := .yes, groundGiven := .yes }

def supervisoryLeaderless : Applicant :=
  { name := "Aufsichtsrätin A", kind := .supervisoryBoardMember, written := .yes,
    leaderless := .yes, leaderlessCredible := .yes, groundCredible := .yes,
    allOrgansApplied := false, remainingMembersHeard := .no, groundGiven := .yes }

def shareholderNotCredible : Applicant :=
  { shareholderLeaderless with name := "Gesellschafter T", leaderlessCredible := .no, remainingMembersHeard := .no }

def creditorNotHeard : Applicant :=
  { creditorApplication with name := "Gläubiger J", courtHeardDebtor := .no }

def debtorGroundMissing : Applicant :=
  { debtorWritten with name := "Schuldnerin U", creditorListAttached := .no, groundGiven := .no }

def organNotAllGroundNotCredible : Applicant :=
  { organNotAllCredible with name := "Geschäftsführer K", groundCredible := .no, remainingMembersHeard := .no }

def shareholderWithoutLeaderlessness : Applicant :=
  { name := "Gesellschafter W", kind := .shareholder, written := .yes, leaderless := .no,
    leaderlessCredible := .no, groundCredible := .yes, allOrgansApplied := false,
    remainingMembersHeard := .no, groundGiven := .yes }

theorem written_and_entitled_applicants :
    debtorWritten.writtenApplication.established ∧
    debtorWritten.entitledGeneral.established ∧
    creditorApplication.entitledGeneral.established ∧
    ({ debtorWritten with written := .no } : Applicant).writtenApplication.established false ∧
    ({ debtorWritten with written := .no } : Applicant).admissibleApplication.established false := by
  decide

theorem creditor_list_annex_for_debtor_application :
    debtorWritten.creditorListAnnex.established ∧
    debtorGroundMissing.creditorListAnnex.established false ∧
    creditorApplication.creditorListAnnex.established false := by
  decide

theorem withdrawal_until_opening_or_final_dismissal :
    debtorWritten.withdrawalPossible.established ∧
    withdrawalAfterOpening.withdrawalPossible.established false ∧
    ({ debtorWritten with finallyDismissed := .yes } : Applicant).withdrawalPossible.established false := by
  decide

theorem cure_of_inadmissible_application :
    cureApplicant.cureInadmissibleApplication.established ∧
    debtorWritten.cureInadmissibleApplication.established = false ∧
    debtorWritten.cureInadmissibleApplication.established false = false := by
  decide

theorem creditor_application_requirements_and_fulfilment :
    creditorFulfilled.creditorApplicationAdmissible.established ∧
    creditorFulfilled.fulfilmentDoesNotBar.established ∧
    creditorApplication.fulfilmentDoesNotBar.established false ∧
    cureApplicant.creditorApplicationAdmissible.established false := by
  decide

theorem debtor_hearing_for_admissible_creditor_application :
    creditorApplication.debtorHearing.established ∧
    creditorNotHeard.debtorHearing.established false := by
  decide

theorem costs_after_fulfilment_and_unfounded_dismissal :
    costsCase.costsAfterFulfilment.established ∧
    creditorFulfilled.costsAfterFulfilment.established false := by
  decide

theorem organ_members_and_liquidators_entitled :
    organNotAllCredible.entitledOrgans.established ∧
    organAllApplied.entitledOrgans.established ∧
    shareholderWithoutLeaderlessness.entitledOrgans.established false ∧
    organNotAllCredible.entitledToApply.established := by
  decide

theorem leaderless_shareholders_and_supervisory_entitled :
    shareholderLeaderless.entitledLeaderlessPersons.established ∧
    supervisoryLeaderless.entitledLeaderlessPersons.established ∧
    shareholderWithoutLeaderlessness.entitledLeaderlessPersons.established false ∧
    organNotAllCredible.entitledLeaderlessPersons.established false := by
  decide

theorem not_all_organs_credible_ground_admissible :
    organNotAllCredible.notAllOrgansCredibleGround.established ∧
    organNotAllGroundNotCredible.notAllOrgansCredibleGround.established false ∧
    organAllApplied.notAllOrgansCredibleGround.established false ∧
    shareholderLeaderless.notAllOrgansCredibleGround.established := by
  decide

theorem leaderlessness_credible_for_shareholders_and_supervisory :
    shareholderLeaderless.leaderlessCredibleApplication.established ∧
    supervisoryLeaderless.leaderlessCredibleApplication.established ∧
    shareholderNotCredible.leaderlessCredibleApplication.established false ∧
    organNotAllCredible.leaderlessCredibleApplication.established false := by
  decide

theorem hearing_remaining_members :
    organNotAllCredible.hearingRemainingMembers.established ∧
    supervisoryLeaderless.hearingRemainingMembers.established false ∧
    shareholderLeaderless.hearingRemainingMembers.established := by
  decide

theorem opening_without_given_ground_excluded :
    debtorGroundMissing.openingRequiresGround.established ∧
    debtorWritten.openingRequiresGround.established false ∧
    costsCase.openingRequiresGround.established := by
  decide

theorem admissible_application_variants :
    shareholderLeaderless.admissibleApplication.established ∧
    organAllApplied.admissibleApplication.established ∧
    organNotAllGroundNotCredible.admissibleApplication.established false ∧
    shareholderNotCredible.admissibleApplication.established false ∧
    shareholderWithoutLeaderlessness.admissibleApplication.established false ∧
    shareholderWithoutLeaderlessness.entitledToApply.established false := by
  decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"inso-" ++ id, description, findings, none, [],
    ["Die Antragsteller und ihre Angaben sind synthetisch; rechtliche Tatsachen sind als festgestellt unterstellt."]⟩

def cases : List PackageCase := [
  demo "13-1-debtor-written-application"
    "Eine Schuldnerin stellt einen schriftlichen Antrag mit beigefügtem Gläubigerverzeichnis; das Verfahren ist nicht eröffnet und der Antrag nicht rechtskräftig abgewiesen."
    debtorWritten.findings,
  demo "13-2-withdrawal-after-opening"
    "Nach Eröffnung des Insolvenzverfahrens wird die Rücknahme versucht."
    withdrawalAfterOpening.findings,
  demo "13-3-cure-inadmissible-application"
    "Ein nicht schriftlicher Antrag eines Gläubigers ohne rechtliches Interesse ist unzulässig."
    cureApplicant.findings,
  demo "14-1-creditor-application-admissible"
    "Eine Gläubigerin macht Forderung und Eröffnungsgrund glaubhaft und hat ein rechtliches Interesse; ihre Forderung ist nicht erfüllt und der Schuldner wurde gehört."
    creditorApplication.findings,
  demo "14-1-fulfilment-does-not-bar"
    "Die Forderung des Gläubigers wird nach Antragstellung erfüllt, die übrigen Voraussetzungen bleiben erfüllt und der Schuldner wurde gehört."
    creditorFulfilled.findings,
  demo "14-3-costs-after-fulfilment"
    "Die Forderung wird nach Antragstellung erfüllt und der Antrag wird als unbegründet abgewiesen; ein Eröffnungsgrund ist nicht gegeben."
    costsCase.findings,
  demo "15-1-organ-all-applied"
    "Alle Mitglieder des Vertretungsorgans stellen gemeinsam einen schriftlichen Antrag; die Glaubhaftmachung des Eröffnungsgrunds ist nicht festgestellt."
    organAllApplied.findings,
  demo "15-2-organ-not-all-credible-ground"
    "Ein Mitglied des Vertretungsorgans stellt allein einen schriftlichen Antrag, macht den Eröffnungsgrund glaubhaft; die übrigen Mitglieder wurden gehört."
    organNotAllCredible.findings,
  demo "15-1-shareholder-leaderless"
    "Bei Führungslosigkeit stellt ein Gesellschafter einen schriftlichen Antrag und macht Eröffnungsgrund und Führungslosigkeit glaubhaft; die übrigen wurden gehört."
    shareholderLeaderless.findings,
  demo "15-1-supervisory-leaderless-not-heard"
    "Bei Führungslosigkeit stellt ein Aufsichtsratsmitglied einer Aktiengesellschaft einen schriftlichen Antrag und macht beides glaubhaft; die übrigen wurden nicht gehört."
    supervisoryLeaderless.findings,
  demo "15-2-shareholder-leaderless-not-credible"
    "Ein Gesellschafter macht die Führungslosigkeit nicht glaubhaft, obwohl Führungslosigkeit festgestellt ist und der Eröffnungsgrund glaubhaft gemacht wird."
    shareholderNotCredible.findings,
  demo "14-2-creditor-debtor-not-heard"
    "Ein zulässiger Gläubigerantrag liegt vor, der Schuldner wurde jedoch nicht gehört."
    creditorNotHeard.findings,
  demo "16-debtor-ground-missing"
    "Eine Schuldnerin stellt einen schriftlichen Antrag ohne beigefügtes Gläubigerverzeichnis; ein Eröffnungsgrund ist nicht gegeben."
    debtorGroundMissing.findings,
  demo "15-2-organ-not-all-ground-not-credible"
    "Ein Mitglied des Vertretungsorgans stellt allein einen Antrag, ohne den Eröffnungsgrund glaubhaft zu machen; die übrigen wurden nicht gehört."
    organNotAllGroundNotCredible.findings,
  demo "15-1-shareholder-without-leaderlessness"
    "Ein Gesellschafter stellt einen Antrag, obwohl Führungslosigkeit nicht gegeben und nicht glaubhaft gemacht ist."
    shareholderWithoutLeaderlessness.findings
]

end Examples

def package : Package :=
  ⟨"insolvency-application", "Eröffnungsantrag nach §§ 13 bis 16 InsO", Examples.cases⟩

end GermanLegalLean.InsO.InsolvencyApplication
