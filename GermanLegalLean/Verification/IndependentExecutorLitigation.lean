import GermanLegalLean.Statutes.BGB.TestamentaryExecutorLitigation

namespace GermanLegalLean.BGB.IndependentExecutorLitigationRevision

open TestamentaryExecutorLitigation
open TestamentaryExecutorDuties (Administration EstateAsset OfficeState)
open InheritanceAcceptance (Observed)

private def probate : TestamentaryExecutorAppointment.Context :=
  ⟨⟨⟨"Erfaat 32", "", 900, .yes⟩,"Testament Entwurf 3","Gisela Beck",Observed.at 41⟩,
    "Nachlass Beck","Ausführung und Verwaltung E12",120,Observed.at 120,.yes,"AG Windberg",.yes⟩

private def office (atTime : Tick := 405) : OfficeState :=
  ⟨probate,⟨probate.key,"David Mann","Ernennung E12",Observed.at 149,.yes⟩,atTime,.yes⟩

private def heir (acceptance : HeirAcceptance := .firstEffectiveAcceptance 338 .yes) : HeirParty :=
  ⟨probate.key,"Hannah Beck",.yes,acceptance⟩

private def subject : EstateAsset :=
  ⟨(office 405).ref,"Werklohnforderung aus Restaurierung MS2",.yes,.no⟩

private def furniture : EstateAsset :=
  ⟨(office 405).ref,"Tisch aus der Werkstatt, Werknummer 76",.yes,.yes⟩

private def personalItem : EstateAsset :=
  ⟨(office 405).ref,"Selbst erworbene Werkzeuge der Erbin",.no,.yes⟩

private def assigned : Administration := ⟨(office 405).ref,.entireEstate,.yes⟩

private def checks (atTime : Tick) : Lawsuit :=
  ⟨probate.key,"Herausgabeakte 74","Landgericht Windberg",atTime,.yes⟩

private def localRight (claimant : OutgoingClaimant := .executor "David Mann") : RightReview :=
  ⟨checks 405,subject,claimant,.entrusted assigned .yes,.yes⟩

private def contractDebt (atTime : Tick := 405) : ClaimReview :=
  ⟨checks atTime,"Erblasserschuld aus Lieferung S13","Firma Alpenregen KG",heir (.firstEffectiveAcceptance 338 .yes),
    .estateDebt,.yes,.entrusted assigned .yes,.yes⟩

private def personalDebt : ClaimReview :=
  {contractDebt 405 with liability := .personalDebtOfHeir, claim := "Darlehen für Eigenbedarf der Erbin"}

private def portion : ClaimReview :=
  {contractDebt 405 with liability := .compulsoryPortion, claim := "Pflichtteilszahlung"}

private def tol (claim : ClaimReview) : ToleranceReview :=
  ⟨(office 405).ref,"Duldung A13",claim.suit.caseId,claim.claim,claim.creditor,"David Mann",furniture,
    .entrusted ⟨(office 405).ref,.asset furniture.id,.yes⟩ .yes,
    Observed.at claim.suit.asAt,.yes,.yes⟩

private def enforce (claim : ClaimReview) (asset : EstateAsset := furniture) : CreditorAttachment :=
  ⟨asset,claim.claim,claim.heir.person,claim.creditor,.entrusted assigned .yes,.yes⟩

private def refuted (g : Guard) : Bool := g.established false
private def unresolved (g : Guard) : Bool := !g.established && !g.established false

theorem prozessfuehrung_betrifft_gerade_das_verwaltete_recht_und_das_konkrete_amt :
    ((localRight (.executor "David Mann")).assertableByClaimant (office 405)).established ∧
    ((localRight (.heir "Hannah Beck")).exclusive (office 405)).established ∧
    refuted ((localRight (.heir "Hannah Beck")).assertableByClaimant (office 405)) ∧
    refuted ((localRight (.executor "Frühere Vollstreckerin")).assertableByClaimant (office 405)) ∧
    refuted ({localRight (.executor "David Mann") with management := .entrusted ⟨(office 405).ref,.asset furniture.id,.yes⟩ .yes}.exclusive (office 405)) := by decide

theorem rechtsfolge_trennt_vorherige_von_nachtraeglicher_annahme_und_zeitgleichheit :
    ((contractDebt 405).againstHeir (office 405)).established ∧
    refuted ((contractDebt 330).againstHeir (office 330)) ∧
    ((contractDebt 330).againstExecutor (office 330)).established ∧
    unresolved ((contractDebt 338).againstHeir (office 338)) ∧
    ((contractDebt 338).againstExecutor (office 338)).established ∧
    refuted ((contractDebt 141).againstExecutor (office 141)) := by decide

theorem sichere_nichtannahme_bis_zum_stichtag_und_unvollstaendige_akte :
    let noneYet := {contractDebt 405 with heir := heir (.unacceptedThrough 430 .yes)}
    let older := {noneYet with heir := heir (.unacceptedThrough 400 .yes)}
    refuted (noneYet.againstHeir (office 405)) ∧
    unresolved (older.againstHeir (office 405)) ∧
    (noneYet.againstExecutor (office 405)).established ∧
    (older.againstExecutor (office 405)).established := by decide

theorem fehlende_verwaltung_und_pflichtteilszahlung_haben_getrennte_voraussetzungen :
    let noAdmin := {contractDebt 405 with management := .noAuthority .yes, managementConcernsThisClaim := .no}
    (noAdmin.noExecutorAdministration (office 405)).established ∧
    (noAdmin.againstHeir (office 405)).established ∧
    refuted (noAdmin.againstExecutor (office 405)) ∧
    (portion.portionOnlyHeir (office 405)).established ∧
    refuted (portion.againstExecutor (office 405)) ∧
    ((tol portion).mayDemand portion (office 501)).established := by decide

theorem fremder_befund_bleibt_offen :
    let foreign := {assigned with office := {(office 405).ref with person := "Früherer Testamentsvollstrecker"}}
    let input := {contractDebt 405 with management := .entrusted foreign .no,managementConcernsThisClaim := .unknown}
    (foreign.office != (office 405).ref) ∧
    unresolved (foreign.duty (office 405)) ∧
    unresolved (input.noExecutorAdministration (office 405)) ∧ unresolved (input.againstExecutor (office 405)) := by decide

theorem unbestimmter_verwaltungsgegenstand_bleibt_offen :
    let incomplete := {assigned with scope := .asset ""}
    let input := {contractDebt 405 with management := .entrusted incomplete .yes, managementConcernsThisClaim := .unknown}
    unresolved (input.noExecutorAdministration (office 405)) ∧ unresolved (input.againstExecutor (office 405)) := by decide

theorem widerspruechliche_daten_von_nichtbestehender_und_einschlaegiger_verwaltung :
    let input := {contractDebt 405 with management := .noAuthority .yes,managementConcernsThisClaim := .yes}
    unresolved (input.noExecutorAdministration (office 405)) ∧ unresolved (input.againstExecutor (office 405)) ∧
    (input.noExecutorAdministration (office 405)).gaps.any (·.evidence == .disputed) ∧
    (input.againstHeir (office 405)).established := by decide

theorem duldungsbegehren_benoetigt_denselben_erbenprozess_und_verwalteten_gegenstand :
    ((tol (contractDebt 405)).mayDemand (contractDebt 405) (office 501)).established ∧
    refuted ((tol (contractDebt 330)).mayDemand (contractDebt 330) (office 501)) ∧
    refuted ({tol (contractDebt 405) with asset := subject}.mayDemand (contractDebt 405) (office 501)) ∧
    refuted ({tol (contractDebt 405) with actualCourtAssertionAgainstHeir := Observed.at 499}.mayDemand (contractDebt 405) (office 501)) ∧
    unresolved ({tol (contractDebt 405) with stillAssertedAgainstHeir := .unknown}.mayDemand (contractDebt 405) (office 501)) := by decide

theorem sperre_gilt_dem_persoenlichen_glaeubiger_dieses_erben_fuer_diesen_gegenstand :
    ((enforce personalDebt furniture).barred personalDebt (office 405)).established ∧
    refuted ((enforce (contractDebt 405) furniture).barred (contractDebt 405) (office 405)) ∧
    refuted ((enforce personalDebt personalItem).barred personalDebt (office 405)) ∧
    refuted ({enforce personalDebt furniture with personalDebtor := "Weiterer Miterbe"}.barred personalDebt (office 405)) ∧
    unresolved ({enforce personalDebt furniture with management := .unknown}.barred personalDebt (office 405)) := by decide

#print axioms prozessfuehrung_betrifft_gerade_das_verwaltete_recht_und_das_konkrete_amt
#print axioms rechtsfolge_trennt_vorherige_von_nachtraeglicher_annahme_und_zeitgleichheit
#print axioms sichere_nichtannahme_bis_zum_stichtag_und_unvollstaendige_akte
#print axioms fehlende_verwaltung_und_pflichtteilszahlung_haben_getrennte_voraussetzungen
#print axioms fremder_befund_bleibt_offen
#print axioms unbestimmter_verwaltungsgegenstand_bleibt_offen
#print axioms widerspruechliche_daten_von_nichtbestehender_und_einschlaegiger_verwaltung
#print axioms duldungsbegehren_benoetigt_denselben_erbenprozess_und_verwalteten_gegenstand
#print axioms sperre_gilt_dem_persoenlichen_glaeubiger_dieses_erben_fuer_diesen_gegenstand

end GermanLegalLean.BGB.IndependentExecutorLitigationRevision
