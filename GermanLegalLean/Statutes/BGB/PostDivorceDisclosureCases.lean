import GermanLegalLean.Statutes.BGB.PostDivorceDisclosure

namespace GermanLegalLean.BGB.PostDivorceDisclosureCases

open PostDivorceDisclosure
open PostDivorceCare (ClaimKey Review)
open AccountingAndSwornStatements (Inventory AffidavitRef AffidavitCase AmendmentCase CourtAmendmentOrder
  CareReview Demand DocumentEvent ProtocolRecord SwornAct TakingCost CostCase)
open PerformanceBreach (Occurrence Record)
open MarriageImpediments (Key)

private def spouses : Key := ⟨"Ehe R12","Gudrun Beck","Samir Will"⟩
private def court : DivorceRequirements.Case := ⟨spouses,"Scheidung C4","Familiengericht",100,860,.no,.yes⟩
private def parties : ClaimKey := ⟨spouses,court.proceeding,spouses.first,spouses.second,"Bezeichnung des Unterhaltsverhältnisses L53"⟩
private def petition : DivorceRequirements.Petition :=
  ⟨spouses,court.proceeding,"Scheidungsantrag U4",spouses.first,.known 240,.yes,.yes⟩
private def ruling : DivorceRequirements.Decision :=
  ⟨spouses,court.proceeding,court.familyCourt,petition.petition,"Scheidungsbeschluss T28",.known 310,.known 340,.yes,.unknown,.unknown⟩
private def assessed : Review := ⟨parties,court,petition,ruling,800,.unknown⟩
private def income : Inquiry := ⟨parties,parties.creditor,parties.debtor,.income,"Einkünfte im geprüften Zeitraum I34"⟩
private def assets : Inquiry := ⟨parties,parties.debtor,parties.creditor,.assets,"Rechtlich geprüftes Vermögen X28"⟩
private def demand (domain : Inquiry) (name : String) (t : Tick) : Receipt := ⟨domain,name,.known t,.yes,.unknown⟩
private def first : Disclosure := ⟨income,demand income "Auskunftsverlangen C9" 520,.yes,.firstRequest .yes⟩
private def reciprocal : Disclosure := ⟨assets,demand assets "Gegenrichtung Vermögensverlangen B7" 530,.yes,.firstRequest .yes⟩
private def tooEarly : Disclosure := {first with demand.received := .known 330}
private def sameAsDivorce : Disclosure := {first with demand.received := .known 340}
private def previous : PriorDisclosure := ⟨income,"Rechtlich maßgebliche frühere Auskunft Q31",.known 470,.yes,700,.yes,.unknown,[],.yes⟩
private def second : Disclosure := {first with history := .repeat previous}
private def afterInterval : Disclosure := {second with demand.received := .known 715}
private def changed : MaterialDevelopment :=
  ⟨income,"Glaubhaft gemachter Entgeltanstieg J33",.substantiallyHigherEarnings,510,.yes,.unknown⟩
private def changedAssets : MaterialDevelopment := {changed with
  facts := "Konkret glaubhaft gemachter weiterer Vermögenserwerb"
  kind := .furtherAssetsAcquired}
private def earnsMore : Disclosure := {second with history := .repeat {previous with credibleDevelopments := [changed]}}
private def recentlyInherited : Disclosure := {second with history := .repeat {previous with credibleDevelopments := [changedAssets]}}
private def uncertainChange : Disclosure := {second with history := .repeat {previous with
  credibleDevelopments := [{changed with developmentCrediblyEstablished := .unknown}]}}
private def differentUnexaminedChanges : Disclosure := {second with
  history := .repeat {previous with
    credibleDevelopments := [{changed with developmentCrediblyEstablished := .no}]
    absenceOfAnyLegallySufficientCredibleDevelopmentEstablished := .unknown}}
private def sameChangeContradictory : Disclosure := {second with
  history := .repeat {previous with
    credibleDevelopments := [changed,{changed with developmentCrediblyEstablished := .no}]}}
private def anotherChange : Disclosure := {sameChangeContradictory with
  history := .repeat {previous with
    credibleDevelopments := [changed,{changed with developmentCrediblyEstablished := .no},changedAssets]}}
private def noValidPrior : Disclosure := {second with history := .repeat {previous with legallyCountsAsPriorDisclosureForThisScope := .no}}
private def earlierDisclosureAfterDemand : Disclosure := {second with history := .repeat {previous with supplied := .known 525}}
private def certificate : VoucherDemand :=
  ⟨demand income "Einkommensbeleg A17" 523,.employerCertificate "Arbeitgeber E35" .yes,.asPartOfCurrentDisclosure⟩
private def supplementation : VoucherDemand := {certificate with
  basis := .stillDueUnderIdentifiedEarlierRequest "Altes Auskunftsverlangen P16" .yes}
private def voucherAboutAssets : VoucherDemand := {certificate with receipt.inquiry := assets}

private def dated (name : String) (t : Tick) : Occurrence := ⟨name,t,.yes⟩
private def selected (a : α) : Record α := ⟨some a,.yes⟩
private def ref : AffidavitRef := ⟨reciprocal.key,.inventory,"Vermögensverzeichnis V5"⟩
private def supplied : DocumentEvent := ⟨ref.key,ref.document,ref.key.obligated,ref.key.entitled,
  dated "Verzeichnis vorgelegt B31" 580,.yes,.yes,.yes,.no⟩
private def inventory : Inventory := ⟨ref.key,800,.yes,.yes,.no,.yes,selected supplied⟩
private def care : CareReview := ⟨ref,.inventory,.yes⟩
private def oathDemand : Demand := ⟨ref,ref.key.entitled,ref.key.obligated,dated "Eidesstattliche Versicherung verlangt A55" 650,.yes⟩
private def affidavit : AffidavitCase := ⟨ref,800,.inventory inventory,selected care,.no,selected oathDemand⟩
private def ordered : CourtAmendmentOrder := ⟨ref,"Inhaltliche Änderung O17","Familiengericht",dated "Beschluss P29" 677,.yes⟩
private def amendment : AmendmentCase := ⟨affidavit,ordered.court,ordered.candidate,.yes,.yes,selected ordered⟩
private def atCourt : ProtocolRecord := ⟨ref,"Versicherung S7",ordered.court,dated "Protokoll L6" 691,.inProtocol .yes⟩
private def actual : SwornAct := ⟨ref,atCourt.statement,ref.key.obligated,atCourt.court,
  dated "Versicherung wirksam abgenommen" 690,.yes,.yes,atCourt⟩
private def costs : TakingCost := ⟨ref,actual.statement,actual.court,dated "Abnahmekosten C5" 700,.yes,some 5600⟩
private def costCase : CostCase := ⟨affidavit,selected actual,selected costs⟩
private def review : InventoryReview := ⟨inventory,some affidavit,some amendment,some costCase,.unknown⟩
private def minor : InventoryReview := {review with affidavit := some {affidavit with matterOfMinorImportance := .yes}}
private def noProvedDefect : InventoryReview := {review with affidavit := some {affidavit with
  review := selected {care with reasonableGroundsToDoubtDueCare := .no}}}
private def noCosts : InventoryReview := {review with takingCosts := some {costCase with fees := {}}}
private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

set_option maxRecDepth 39000
set_option maxHeartbeats 270000000

theorem mutual_income_and_asset_disclosure_does_not_require_owing_support_already :
    (first.owed assessed).established ∧ (reciprocal.owed assessed).established ∧
    (tooEarly.owed assessed).established false ∧ openGuard (sameAsDivorce.owed assessed) ∧
    (({sameAsDivorce with demand.followsDivorceFinalityWithinSameTick := .yes} : Disclosure).owed assessed).established ∧
    (({first with purposeRelevantToAscertainSupportClaimOrObligation := .no} : Disclosure).owed assessed).established false :=
  by decide

theorem evaluate_repeat_request_at_receipt_and_allow_both_credible_changes :
    (second.owed assessed).established false ∧ (afterInterval.owed assessed).established ∧
    (earnsMore.owed assessed).established ∧ (recentlyInherited.owed assessed).established ∧
    openGuard (uncertainChange.owed assessed) ∧ openGuard (noValidPrior.owed assessed) ∧
    openGuard (differentUnexaminedChanges.owed assessed) ∧ disputed (sameChangeContradictory.owed assessed) ∧
    (anotherChange.owed assessed).established ∧
    disputed (earlierDisclosureAfterDemand.owed assessed) :=
  by decide

theorem requested_employer_evidence_applies_to_income_while_old_vouchers_can_remain_owed :
    (certificate.owed first assessed).established ∧ (certificate.owed second assessed).established false ∧
    (supplementation.owed second assessed).established ∧
    (voucherAboutAssets.owed reciprocal assessed).established false :=
  by decide

theorem inventory_affidavit_judicial_change_and_costs_are_independent_recorded_steps :
    (review.qualified reciprocal assessed).established ∧ (review.owesOath reciprocal assessed).established ∧
    (review.courtPower reciprocal assessed).established ∧ (review.appliedAmendment reciprocal assessed).established ∧
    (review.accruedCosts reciprocal assessed).established ∧
    (minor.owesOath reciprocal assessed).established false ∧
    (noProvedDefect.owesOath reciprocal assessed).established false ∧
    (noCosts.owesOath reciprocal assessed).established ∧ openGuard (noCosts.accruedCosts reciprocal assessed) ∧
    openGuard (review.qualified first assessed) :=
  by decide

private def demo (name story : String) (results : List (Branch String)) : PackageCase :=
  ⟨"AUSK-" ++ name,story,results,some 800,[],[]⟩

def cases : List PackageCase := [
  demo "GEGENSEITIGES-ERFORDERLICHES-VERLANGEN" "Nach rechtskräftiger Scheidung verlangen die früheren Ehegatten voneinander erforderliche Angaben über Einkommen und Vermögen. Die Auskunft dient der Feststellung möglichen Unterhalts. Ein vor Rechtskraft zugegangenes Begehren und eine ungeklärte Gleichmarke geben unterschiedliche Ergebnisse."
    (first.rules assessed ++ reciprocal.rules assessed ++ tooEarly.rules assessed ++ sameAsDivorce.rules assessed),
  demo "ZWEIJAHRESGRENZE-UND-GLAUBHAFTMACHUNG" "Das frühe Wiederholungsverlangen wird zu seinem Empfang geprüft. Eine glaubhafte deutliche Einkommenssteigerung oder ein nachträglicher Vermögenserwerb ermöglichen die vorzeitige Auskunft. Nach dem rechtlich bestimmten Ablauf greift die Sperre nicht mehr. Unklare und zeitlich widersprüchliche frühere Auskünfte werden ausgewiesen."
    ([second,afterInterval,earnsMore,recentlyInherited,uncertainChange,differentUnexaminedChanges,sameChangeContradictory,anotherChange,noValidPrior,earlierDisclosureAfterDemand].flatMap (·.rules assessed)),
  demo "EINKOMMENSBELEGE-UND-NACHHOLUNG" "Die konkret verlangte Arbeitgeberbescheinigung betrifft die Einkommenshöhe. Ein fortbestehendes altes Belegverlangen bleibt getrennt von der Frage, ob dieselbe Auskunft erneut verlangt werden kann."
    [certificate.rule first assessed,certificate.rule second assessed,supplementation.rule second assessed,voucherAboutAssets.rule reciprocal assessed],
  demo "BESTANDSVERZEICHNIS-VERSICHERUNG-BESCHLUSS-UND-KOSTEN" "Nach Vorlage eines Verzeichnisses ist rechtlich Anlass zu Sorgfaltszweifeln festgestellt. Das konkrete Verlangen, die gerichtliche Änderung, die tatsächliche Abnahme und dafür entstandene Kosten werden einzeln ausgewiesen. Ohne Anlass oder bei geringer Bedeutung scheidet die Pflicht zur Versicherung aus."
    ([review,minor,noProvedDefect,noCosts].flatMap (·.rules reciprocal assessed))]

def package : Package := ⟨"post-divorce-disclosure","Nacheheliche Auskunft, Belege und entsprechende Verzeichnisregeln nach § 1580 BGB",cases⟩

end GermanLegalLean.BGB.PostDivorceDisclosureCases
