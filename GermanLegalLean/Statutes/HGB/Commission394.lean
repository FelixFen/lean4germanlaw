import GermanLegalLean.Statutes.HGB.Commission383

namespace GermanLegalLean.HGB.Commission394

abbrev guaranteeSource := "hgb.394.1.1.guarantee-by-undertaking-or-local-custom"
abbrev performanceSource := "hgb.394.2.1.direct-liability-for-enforceable-performance-at-maturity"
abbrev remunerationSource := "hgb.394.2.2.special-guarantee-remuneration"

structure Guarantee where
  commission : Commission383.Contract
  executionId : String
  thirdParty : String
  effectiveExecutionForPrincipal : Evidence
  guaranteeUndertakenForThisObligation : Evidence
  localTradeCustomAtEstablishment : Evidence
  matures : BGB.AvoidanceGrounds.Observation
  outstandingAndEnforceable : Evidence
  deriving Repr

def Guarantee.applies (g : Guarantee) : Guard := .all [
  g.commission.qualifies,
  .check "Ein Ausführungsgeschäft mit einem bestimmten Dritten ist bezeichnet"
    (!g.executionId.isEmpty && !g.thirdParty.isEmpty && g.thirdParty != g.commission.agent &&
      g.thirdParty != g.commission.principal),
  .fact "Die übernommene Verbindlichkeit entstammt einem wirksamen Ausführungsgeschäft für Rechnung des Kommittenten"
    g.effectiveExecutionForPrincipal [guaranteeSource],
  .any [
    .fact "Der Kommissionär hat das Einstehen für diese Verbindlichkeit übernommen"
      g.guaranteeUndertakenForThisObligation [guaranteeSource],
    .fact "Einstehen für diese Verbindlichkeit entspricht dem Handelsgebrauch am Ort der Niederlassung"
      g.localTradeCustomAtEstablishment [guaranteeSource]]]

def Guarantee.directPerformance (g : Guarantee) : Guard := .all [
  g.applies,
  g.matures.seen g.commission.assessment.asOf "Die Forderung aus dem Vertrag mit dem Dritten ist fällig" [performanceSource],
  .fact "Die geprüfte Erfüllung kann aus dem Vertrag mit dem Dritten noch gefordert werden"
    g.outstandingAndEnforceable [performanceSource]]

def Guarantee.remuneration (g : Guarantee) : Guard := g.applies

end GermanLegalLean.HGB.Commission394
