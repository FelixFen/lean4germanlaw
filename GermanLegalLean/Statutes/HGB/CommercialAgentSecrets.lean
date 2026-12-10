import GermanLegalLean.Statutes.HGB.CompanyRegister

namespace GermanLegalLean.HGB.CommercialAgentSecrets

open BGB.Deadlines (Date)
open BGB.AvoidanceGrounds (Moment Observation)
open Std.Time

abbrev secretSource := "hgb.90.1.secret"
abbrev useSource := "hgb.90.1.use"
abbrev disclosureSource := "hgb.90.1.disclosure"
abbrev standardSource := "hgb.90.1.standard"
abbrev afterSource := "hgb.90.1.after"

inductive Knowledge where | businessSecret | operatingSecret | publicInformation | generalExperience deriving BEq, Repr
inductive Act where | use | discloseToAnother | retain | other deriving BEq, Repr

structure Review where
  assessment : CompanyRegister.Assessment
  qualifyingAgent : Evidence
  knowledge : Knowledge
  stillSecret : Evidence
  entrusted : Evidence
  learnedAsSecretThroughAgency : Evidence
  act : Act
  conduct : Observation
  contractEnd : Observation
  conflictsWithCommercialStandards : Evidence
  deriving Repr

def Review.protected (r : Review) : Guard := .all [
  r.assessment.scope secretSource,
  .fact "Der Handelnde ist oder war Handelsvertreter des betroffenen Unternehmers" r.qualifyingAgent [secretSource],
  .check "Gegenstand ist ein Geschäfts- oder Betriebsgeheimnis" (r.knowledge == .businessSecret || r.knowledge == .operatingSecret),
  .fact "Die Information ist zur Zeit des Verhaltens noch geheim" r.stillSecret [secretSource],
  .any [.fact "Das Geheimnis wurde dem Vertreter anvertraut" r.entrusted [secretSource],
    .fact "Der Vertreter hat es durch seine Tätigkeit für diesen Unternehmer als Geheimnis erfahren"
      r.learnedAsSecretThroughAgency [secretSource]]]

def Review.contraryConduct (r : Review) : Guard := .all [r.protected,
  r.conduct.seen r.assessment.asOf "Der Vertreter hat die untersuchte Handlung vorgenommen" [useSource,disclosureSource],
  .fact "Die konkrete Handlung widerspricht nach sämtlichen Umständen der Berufsauffassung eines ordentlichen Kaufmanns"
    r.conflictsWithCommercialStandards [standardSource]]

def Review.prohibitedUse (r : Review) : Guard := .all [r.contraryConduct,
  .check "Die untersuchte Handlung verwertet das Geheimnis" (r.act == .use)]

def Review.prohibitedDisclosure (r : Review) : Guard := .all [r.contraryConduct,
  .check "Der Vertreter teilt die Information einem anderen mit" (r.act == .discloseToAnother)]

def Review.postContractBreach (r : Review) : Guard := .all [ .any [r.prohibitedUse,r.prohibitedDisclosure],
  r.contractEnd.seen r.assessment.asOf "Das Handelsvertreterverhältnis ist beendet" [afterSource],
  match r.contractEnd.when?, r.conduct.when? with
  | some stop, some action => .check "Die Handlung geschah nach Vertragsende" (!action.noLaterThan stop)
  | _, _ => .top]

end GermanLegalLean.HGB.CommercialAgentSecrets
