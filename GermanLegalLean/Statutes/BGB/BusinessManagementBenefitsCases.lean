import GermanLegalLean.Statutes.BGB.BusinessManagementBenefits
import GermanLegalLean.Statutes.BGB.BusinessManagementDutiesCases

namespace GermanLegalLean.BGB.BusinessManagementBenefitsCases

open BusinessManagementWithoutMandate
open BusinessManagementBenefits
open BusinessManagementDutiesCases (m business atEvent point moneyIs unknownGuard presumedOwner opposed noPriority publicDuty feasibility)
open EnrichmentClaims (Benefit)

def interested : InterestAtTakeover := ⟨business,business.principal,10,.yes⟩
def ordinary : EntitlementReview := ⟨interested,presumedOwner,noPriority⟩
def disproved := {ordinary with interest := {interested with takeOverWasInRealPrincipalsInterest := .no}, will := opposed}
def despite := {disproved with specialDuty := .duty publicDuty}
def paid : Outlay := ⟨point "Geschäftsführer zahlt geschäftsbezogene konkrete Ausgabe" 13,"Aufwand K26",business.manager,
  .paidOrExpendedAsset,.found 2400,.yes,.yes,.unknown⟩
def existingDebt : ReimbursementAndRemoval.OutstandingDebt :=
  ⟨⟨paid.expense,business.manager,business.principal,business.subject⟩,"Offene Rechnung R56","Tatsächlicher Handwerker",
    paid.point.event,.yes,.yes,.yes,.atTime 55 .yes⟩
def debt := {paid with kind := .incurredLiability existingDebt}
def noApproval : ApprovalReview := .noEffectiveApproval 45 .yes
def consent : Approval := ⟨business,business.principal,.yes,atEvent "Wirkliche Geschäftsherrin genehmigt" 30,
  .yes,.unknown,.found 30,.unknown,.unknown⟩
def noIdenticalChronology := {consent with approvalEffectivelyReached := atEvent paid.point.event.name 30}
def confirmedIntent : DemandIntention := .intended .yes

def benefited : Benefit := ⟨⟨business.operation,"Vermiedener eigener Aufwand B57",business.manager,business.principal⟩,
  .legalPosition,atEvent "Tatsächlicher Zufluss des Geschäftsnutzens" 16,.yes,.yes⟩
def relief : Restitution := ⟨m,benefited,.ordinary disproved noApproval confirmedIntent,.yes,.unknown⟩
def changedAfterApproval := {relief with route := .ordinary disproved (.approved consent) confirmedIntent}

def treatedAsOwn := {m with intention := .treatedAsOwn .yes}
def wronglyOwn := {m with intention := .believedEntirelyOwn .yes}
def onlyOwn := {wronglyOwn with relation := .entirelyOwn .yes}
def invocation : Assertion := ⟨"Rechtlich verlangte Anzeige der Übernahme",business.principal,business.manager,
  point "Tatsächlicher Geschäftsherr macht den Anzeigeanspruch geltend" 29,.notice feasibility,.yes,.unknown,.unknown⟩
def reciprocal : Restitution := {relief with business := treatedAsOwn, route := .followingAssertion invocation}
def aliasedBenefit := {benefited with received := atEvent feasibility.earliestFeasible.name 16}

def withMistake := {m with intention := .forAnother (.found "Tatsächlich irrtümlich gemeinte Dritte") .yes}
def identity : MistakenIdentity := ⟨business,"Tatsächlich irrtümlich gemeinte Dritte",m.undertook,.yes⟩
def family : FamilyMaintenance := ⟨business,business.manager,business.principal,atEvent "Konkret geleisteter Unterhalt" 14,.yes,.yes,.yes⟩

set_option maxRecDepth 27000
set_option maxHeartbeats 95000000

theorem payment_and_release_depend_on_the_precise_eligible_outlay_not_the_principals_receipt :
    (paid.reimbursed m noApproval ordinary confirmedIntent (moneyIs 2400)).established ∧
    (paid.reimbursed m noApproval despite confirmedIntent (moneyIs 2400)).established ∧
    (paid.reimbursed m noApproval {despite with interest := interested, will := {opposed with mode := .unknown, attitude := .unknown}}
      confirmedIntent (moneyIs 2400)).established ∧
    (paid.reimbursed m noApproval disproved confirmedIntent (moneyIs 2400)).established false ∧
    ({paid with reasonablyNecessaryWhenMade := .no}.reimbursed m noApproval ordinary confirmedIntent (moneyIs 2400)).established false ∧
    (debt.releaseOwed m noApproval ordinary confirmedIntent).established ∧
    (debt.principalMayGiveSecurity m noApproval ordinary confirmedIntent).established ∧
    (debt.reimbursed m noApproval ordinary confirmedIntent (moneyIs 2400)).established false := by decide +kernel

theorem actual_gain_and_later_approval_do_not_share_one_unconditional_remedy :
    (relief.surrender 45).established ∧
    (changedAfterApproval.surrender 20).established ∧
    (changedAfterApproval.surrender 45).established false ∧
    (paid.reimbursed m (.approved consent) disproved confirmedIntent (moneyIs 2400)).established ∧
    unknownGuard (paid.reimbursed m (.approved noIdenticalChronology) disproved confirmedIntent (moneyIs 2400)) ∧
    (paid.reimbursed {m with asOf := 20} (.approved consent) disproved confirmedIntent (moneyIs 2400)).established false ∧
    ({relief with benefit := {benefited with key := {benefited.key with recipient := "Unbeteiligte"}}}.surrender 45).established false ∧
    unknownGuard ({relief with actuallyGainedThroughPreciselyThisManagement := .unknown}.surrender 45) := by decide +kernel

theorem family_presumption_excludes_only_when_its_own_conditions_are_proved :
    (FamilyMaintenance.presumedNoDemand family m).established ∧
    ((DemandIntention.didNotIntend .yes).bars m).established ∧
    (paid.reimbursed m noApproval ordinary (.doubtfulMaintenance family) (moneyIs 2400)).established false ∧
    (paid.reimbursed m noApproval ordinary confirmedIntent (moneyIs 2400)).established ∧
    unknownGuard (paid.reimbursed m noApproval ordinary (.doubtfulMaintenance {family with ancestorsOrDescendantsOfOneAnother := .no})
      (moneyIs 2400)) := by decide +kernel

theorem mistaken_identity_preserves_the_true_principals_position_and_is_not_mistaking_foreign_business_for_own :
    (identity.truePrincipalPosition withMistake business.principal).established ∧
    (identity.truePrincipalPosition withMistake identity.believedPrincipal).established false ∧
    (BusinessManagementBenefits.Management.mistakenAsOwn withMistake).established false ∧
    (BusinessManagementBenefits.Management.mistakenAsOwn wronglyOwn).established ∧
    (BusinessManagementBenefits.Management.mistakenAsOwn onlyOwn).established false ∧
    (wronglyOwn.guidanceOwed .genuine).established false := by decide +kernel

theorem actual_principal_assertion_in_knowing_appropriation_triggers_reciprocity_without_inventing_intention :
    (treatedAsOwn.knowingAppropriation).established ∧
    (invocation.ground.supported treatedAsOwn).established ∧
    (invocation.made treatedAsOwn).established ∧
    (reciprocal.surrender 45).established ∧
    (reciprocal.surrender 20).established false ∧
    ({reciprocal with route := .followingAssertion {invocation with legallyAssertedExactlyThisClaim := .no}}.surrender 45).established false ∧
    ({reciprocal with business := wronglyOwn}.surrender 45).established false ∧
    unknownGuard ({reciprocal with benefit := aliasedBenefit}.surrender 45) := by decide +kernel

private def result (id label : String) (sources : List String) (g : Guard) : Branch String := ⟨id,sources,business.operation,label,g,none⟩
private def demo (id desc : String) (findings : List (Branch String)) : PackageCase := ⟨id,desc,findings,some m.asOf,[],[]⟩

def cases : List PackageCase := [
  demo "683-AUFWENDUNGEN-FÜR-FREMDE-SACHE" "Die tatsächliche Ausgabe für das übernommene Geschäft beträgt 24 Euro. Wille, Pflicht zum rechtzeitigen Handeln und alternativ eine noch offene Verbindlichkeit werden getrennt geprüft." [
    result "erforderlich" "Interesse, mutmaßlicher Wille und vernünftigerweise erforderliche Ausgabe tragen den Ersatz" [regularExpensesSource]
      (paid.reimbursed m noApproval ordinary confirmedIntent (moneyIs 2400)),
    result "trotz-widerspruch" "Trotz erklärter Ablehnung ist die Rechtsfolge durch den konkret geprüften §-679-Tatbestand gestützt" [dutyExpensesSource]
      (paid.reimbursed m noApproval despite confirmedIntent (moneyIs 2400)),
    result "pflicht-mit-offenem-willen" "Bei feststehendem Interesse trägt die konkret geprüfte Pflicht die Aufwandserstattung auch bei ungeklärtem Willen" [dutyExpensesSource]
      (paid.reimbursed m noApproval {despite with interest := interested,will := {opposed with mode := .unknown,attitude := .unknown}}
        confirmedIntent (moneyIs 2400)),
    result "freistellung" "Eine tatsächlich eingegangene, noch bestehende konkrete Drittverbindlichkeit trägt den separaten Befreiungsanspruch" [regularExpensesSource]
      (debt.releaseOwed m noApproval ordinary confirmedIntent)],
  demo "684-VORTEIL-UND-SPÄTERE-GENEHMIGUNG" "Die Übernahme entsprach nicht dem Willen der wirklichen Geschäftsherrin. Ein bestimmter Vorteil fließt ihr tatsächlich zu. Sie genehmigt das Geschäft erst später." [
    result "tatsächlicher-vorteil" "Der tatsächlich erlangte Vorteil ist nach § 684 S. 1 herauszugeben" [restitutionSource]
      (changedAfterApproval.surrender 20),
    result "genehmigter-aufwand" "Die konkret zugeordnete nachträgliche Genehmigung trägt jetzt den Ersatzanspruch" [approvalSource]
      (paid.reimbursed m (.approved consent) disproved confirmedIntent (moneyIs 2400)),
    result "wirkung-nachher" "Die ursprüngliche Herausgabeposition bleibt in der geprüften Lage nach wirksamer Genehmigung bestehen" [restitutionSource,approvalSource]
      (changedAfterApproval.surrender 45),
    result "origin-offen" "Der Vorteil steht in belegtem Zusammenhang mit der Geschäftsführung" [restitutionSource]
      ({relief with actuallyGainedThroughPreciselyThisManagement := .unknown}.surrender 45)],
  demo "685-ERSATZABSICHT-UND-UNTERHALT" "Tatsächlicher Unterhalt zwischen Angehörigen in direkter Linie und Zweifel an der Absicht, Ersatz zu verlangen. Gesonderte positive oder negative Absichtsbelege ändern die Prüfung." [
    result "keine-ersatzabsicht" "Feststehende fehlende Ersatzabsicht schließt die grundsätzlich in Betracht kommende Forderung aus" [noIntentionSource]
      ((DemandIntention.didNotIntend .yes).bars m),
    result "im-zweifel" "Bei tatsächlich gewährtem Unterhalt und verbleibenden Zweifeln gilt die gesetzliche Annahme" [maintenanceDoubtSource]
      (family.presumedNoDemand m),
    result "anderenfalls-offen" "Fehlende direkte Verwandtschaft bei ungeklärter Absicht entscheidet die tatsächliche Ersatzabsicht" [noIntentionSource,maintenanceDoubtSource]
      (paid.reimbursed m noApproval ordinary (.doubtfulMaintenance {family with ancestorsOrDescendantsOfOneAnother := .no}) (moneyIs 2400))],
  demo "686-687-IRRTUM-ÜBER-PERSON-UND-SACHE" "Bei tatsächlicher Besorgung eines Fremdgeschäfts wird einmal der Geschäftsherr verwechselt, einmal Fremdheit als solche nicht erkannt." [
    result "wirkliche-beteiligte" "Rechte und Pflichten betreffen die tatsächliche Geschäftsherrin" [mistakenIdentitySource]
      (identity.truePrincipalPosition withMistake business.principal),
    result "irrtümliche-beteiligte" "Die Rechtspositionen aus dem Geschäft treffen die irrtümlich bezeichnete Person" [mistakenIdentitySource]
      (identity.truePrincipalPosition withMistake identity.believedPrincipal),
    result "gutgläubig-eigen" "Die gewöhnlichen §§ 677–686 finden beim belegten Irrtum über die Fremdheit keine Anwendung" [mistakenlyOwnSource]
      (BusinessManagementBenefits.Management.mistakenAsOwn wronglyOwn)],
  demo "687-ANMASSUNG-UND-GEGENSEITIGER-AUSGLEICH" "Der Handelnde behandelt ein fremdes Geschäft wissentlich unberechtigt als eigenes. Die tatsächliche Geschäftsherrin macht ihren konkret belegten Anspruch geltend und erlangte selbst einen Vorteil." [
    result "benannter-anspruch" "Die tatsächliche Geschäftsherrin kann den konkreten Anzeigeanspruch aus dem ausdrücklich genannten § 681 geltend machen" [appropriationSource]
      (invocation.ground.supported treatedAsOwn),
    result "tatsächlich-geltend-gemacht" "Nach tatsächlicher Geltendmachung ist der selbst erlangte Vorteil nach § 684 S. 1 herauszugeben" [reciprocalSource]
      (reciprocal.surrender 45),
    result "vor-geltendmachung" "Die wechselseitige Herausgabepflicht greift schon vor tatsächlicher Geltendmachung" [reciprocalSource]
      (reciprocal.surrender 20)]]

def package : Package := ⟨"business-management-benefits","Aufwendungsersatz, Bereicherung und unechte Geschäftsführung nach §§ 683–687 BGB",cases⟩

end GermanLegalLean.BGB.BusinessManagementBenefitsCases
