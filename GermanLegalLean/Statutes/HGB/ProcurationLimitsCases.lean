import GermanLegalLean.Statutes.HGB.ProcurationLimits
import GermanLegalLean.Statutes.HGB.ProcurationScopeCases

namespace GermanLegalLean.HGB.ProcurationLimits

namespace Examples

def owner := ProcurationScope.Examples.owner

def ordinary : Review :=
  ⟨ProcurationScope.Examples.commercial,"Kundin Nord",.instruction .transactionTypes,
    .no,.no,.no,.no,.no⟩

def instructed (k : InternalLimit) : Review := { ordinary with limitation := .instruction k }

def main : Office :=
  ⟨"Leipzig",owner,"Riedel e.K.","Riedel e.K.",.yes,.yes,none⟩

def branch : Office :=
  ⟨"Dresden",owner,"Riedel e.K. Zweigniederlassung Dresden","Riedel e.K.",.yes,.no,
    some ⟨"Zweigniederlassung Dresden",.yes⟩⟩

def assignment : BranchAssignment :=
  ⟨owner,branch,[main],.yes,.yes,.occurred ⟨date("2026-03-10"),0⟩⟩

def assigned (a : BranchAssignment) : Review := { ordinary with limitation := .branch a }
def outside := assigned assignment
def inside : Review := { outside with actForAssignedOffice := .yes }
def otherFirm := assigned { assignment with assigned :=
  ⟨branch.id,owner,"Riedel Sachsen e.K.","Riedel Sachsen e.K.",.yes,.yes,none⟩ }
def sameFirm := assigned { assignment with assigned :=
  { branch with operatedFirm := main.operatedFirm, suffix := none } }
def decorativeSuffix := assigned { assignment with assigned :=
  { branch with operatedFirm := "Riedel e.K. Premium", suffix := some ⟨"Premium",.no⟩ } }
def onlyOnPaper := assigned { assignment with assigned := { branch with operatedFirm := main.operatedFirm } }
def branchNotProved := assigned { assignment with assigned := { branch with isEstablishment := .unknown } }
def omittedOffice := assigned { assignment with complete := .unknown }
def foreignOffice := assigned { assignment with otherOffices := [{ main with owner := "Anderer Inhaber" }] }
def implicitOrder := assigned { assignment with declaredAsBranchLimit := .no }
def noOtherOffice := assigned { assignment with otherOffices := [] }
def merelyInternal : Review := { ordinary with counterparty := owner }
def unauthorisedLand : Review := { ordinary with scope := ProcurationScope.Examples.sale }
def collusive : Review := { ordinary with collusion := .yes }
def evident : Review := { ordinary with consciousDisloyalty := .yes, disloyaltyObvious := .yes }
def knownLimitOnly : Review := { ordinary with disloyaltyKnown := .yes }
def uncertainAbuse : Review := { evident with disloyaltyObvious := .unknown }

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem internal_instructions_do_not_cut_down_statutory_authority_against_third_parties :
    ordinary.ineffectiveAgainstThirdParty.established ∧ ordinary.bindsPrincipal.established ∧
    (instructed .specificTransactions).enumeratedLimitIneffective.established ∧
    (instructed .circumstances).enumeratedLimitIneffective.established ∧
    (instructed .time).enumeratedLimitIneffective.established ∧
    (instructed .places).enumeratedLimitIneffective.established ∧
    (instructed .other).ineffectiveAgainstThirdParty.established ∧
    (instructed .other).enumeratedLimitIneffective.established false ∧
    merelyInternal.ineffectiveAgainstThirdParty.established false ∧
    unauthorisedLand.externalAuthority.established false := by decide

theorem only_a_proved_distinctly_firmed_establishment_can_limit_external_scope :
    outside.branchLimit.established ∧ outside.externalAuthority.established false ∧
    inside.externalAuthority.established ∧ otherFirm.branchLimit.established ∧
    sameFirm.ineffectiveAgainstThirdParty.established ∧ sameFirm.bindsPrincipal.established ∧
    foreignOffice.branchLimit.established false ∧ implicitOrder.branchLimit.established false ∧
    noOtherOffice.branchLimit.established false ∧
    !(branchNotProved.externalAuthority.established || branchNotProved.externalAuthority.established false) ∧
    !(omittedOffice.externalAuthority.established || omittedOffice.externalAuthority.established false) := by decide

theorem operative_suffix_identifies_branch_and_is_part_of_firm_actually_used :
    outside.suffixDistinguishes.established ∧ decorativeSuffix.suffixDistinguishes.established false ∧
    decorativeSuffix.branchLimit.established false ∧ onlyOnPaper.suffixDistinguishes.established false ∧
    onlyOnPaper.branchLimit.established false := by decide

theorem abuse_and_internal_limits_have_independent_effects :
    collusive.ineffectiveAgainstThirdParty.established ∧ collusive.externalAuthority.established ∧
    collusive.bindsPrincipal.established false ∧ evident.bindsPrincipal.established false ∧
    knownLimitOnly.bindsPrincipal.established ∧
    !(uncertainAbuse.bindsPrincipal.established || uncertainAbuse.bindsPrincipal.established false) := by decide

private def row (id details : String) (r : Review) : BGB.PackageCase :=
  let a : CompanyRegister.Assessment :=
    ⟨r.scope.actingFor,r.scope.atTime,r.scope.grant.operation.pinnedVersionApplies⟩
  ⟨"hgb-procuration-limits-" ++ id,details,[
    a.finding externalSource [externalSource,branchSource] "Die Beschränkung ist dem Dritten gegenüber unwirksam" r.ineffectiveAgainstThirdParty,
    a.finding examplesSource [examplesSource] "Der gesetzlich genannte Weisungstyp beschränkt die Prokura gegenüber Dritten nicht" r.enumeratedLimitIneffective,
    a.finding branchSource [branchSource,suffixSource] "Eine nach außen grundsätzlich wirksame Niederlassungsbeschränkung liegt vor" r.branchLimit,
    a.finding suffixSource [suffixSource] "Der Firmenzusatz kennzeichnet die Zweigniederlassung" r.suffixDistinguishes,
    a.finding "external-authority" [externalSource,branchSource] "Die Prokura umfasst die Handlung im Außenverhältnis" r.externalAuthority,
    a.finding "binding-in-absence-of-abuse" [externalSource,branchSource] "Das Geschäft bindet den Inhaber im geprüften Umfang" r.bindsPrincipal],
    a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "transaction-type" "Eine Liefervertragsweisung betrifft nur eine Geschäftsart." ordinary,
  row "specific-transaction" "Einzelne bezeichnete Verträge sind intern verboten." (instructed .specificTransactions),
  row "circumstances" "Intern ist eine Zustimmung für Geschäfte oberhalb einer Wertgrenze vorgesehen." (instructed .circumstances),
  row "time" "Der weiterhin bestellte Prokurist soll intern nur vormittags handeln." (instructed .time),
  row "places" "Der Prokurist soll nur in bestimmten Städten auftreten." (instructed .places),
  row "other-instruction" "Eine interne Weisung fällt außerhalb der aufgezählten Beispiele." (instructed .other),
  row "not-a-third-party" "Die Regel wird im Innenverhältnis zum Geschäftsherrn aufgerufen." merelyInternal,
  row "land-power-absent" "Die Grundstücksveräußerung überschreitet schon den Umfang nach § 49 HGB." unauthorisedLand,
  row "other-firm" "Die bezeichnete Niederlassung führt eine eigenständig unterscheidbare Firma." otherFirm,
  row "same-firm" "Beide Niederlassungen führen dieselbe Firma ohne kennzeichnenden Zusatz." sameFirm,
  row "outside-assigned-branch" "Eine wirksame Niederlassungsprokura trifft auf ein Geschäft für einen anderen Betriebsteil." outside,
  row "assigned-branch" "Das Geschäft betrifft die von der Niederlassungsprokura erfasste Zweigniederlassung." inside,
  row "decorative-suffix" "Der tatsächlich verwendete Zusatz kennzeichnet die Filiale nicht als Zweigniederlassung." decorativeSuffix,
  row "suffix-not-used" "Ein vorgesehener Zusatz ist der tatsächlich geführten Firma nicht beigefügt." onlyOnPaper,
  row "unproved-branch" "Der Niederlassungscharakter des Betriebsteils ist offen." branchNotProved,
  row "office-list-open" "Die Vollständigkeit des Niederlassungsvergleichs ist offen." omittedOffice,
  row "other-company" "Die Vergleichsniederlassung gehört einem anderen Inhaber." foreignOffice,
  row "implicit-only" "Eine ausdrückliche Niederlassungsbeschränkung wurde nicht erklärt." implicitOrder,
  row "sole-office" "Eine weitere Niederlassung existiert nicht." noOtherOffice,
  row "collusion" "Prokurist und Geschäftsgegner wirken zum Nachteil des Inhabers zusammen." collusive,
  row "evident-abuse" "Dem Dritten drängt sich ein bewusster Treueverstoß des Prokuristen auf." evident,
  row "knowledge-alone" "Die innere Weisung ist bekannt. Ein bewusster Missbrauch ist ausgeschlossen." knownLimitOnly,
  row "abuse-open" "Die Evidenz des behaupteten Missbrauchs ist ungeklärt." uncertainAbuse
]

end Examples

def package : BGB.Package :=
  ⟨"procuration-limits","Interne Beschränkungen und Niederlassungsprokura nach § 50 HGB",Examples.cases⟩

end GermanLegalLean.HGB.ProcurationLimits
