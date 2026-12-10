import GermanLegalLean.Statutes.HGB.ProcurationLifecycle
import GermanLegalLean.Statutes.HGB.CommercialRegisterFiling
import GermanLegalLean.Statutes.HGB.CommercialRegisterPublicity

namespace GermanLegalLean.HGB.ProcurationRegistration

open BGB.AvoidanceGrounds (Moment Observation)
open CompanyRegister (Assessment)

abbrev grantSource := "hgb.53.1.1.application-to-register-grant"
abbrev collectiveSource := "hgb.53.1.2.application-to-disclose-collective-grant"
abbrev endSource := "hgb.53.2.1.application-to-register-extinction"

structure Review where
  lifecycle : ProcurationLifecycle.Review
  grantId : String
  currentHolder : String
  registerSheet : String
  competentCourt : String
  deriving Repr

def Review.assessment (r : Review) : Assessment :=
  ⟨r.currentHolder,r.lifecycle.asOf,r.lifecycle.grant.operation.pinnedVersionApplies⟩

def Review.grantDuty (r : Review) : Guard := r.lifecycle.wasGranted

def Review.collectiveDuty (r : Review) : Guard := .all [
  r.grantDuty,
  r.lifecycle.grant.collectivelyGranted]

def Review.extinctionDuty (r : Review) : Guard := r.lifecycle.extinguished

inductive ReportedEvent where
  | grant (disclosesCollectiveMode : Bool)
  | extinction
  deriving Repr

structure Application where
  form : CommercialRegisterFiling.RegisterApplication
  sheet : String
  grantId : String
  procurist : String
  filedFor : String
  applicant : String
  authorisedForFiling : Evidence
  event : ReportedEvent
  deriving Repr

def Application.validlyFiled (a : Application) (r : Review) (source : String) : Guard := .all [
  .check "Anmeldung und Registerblatt betreffen dieselbe Prokura und dieselbe bestellte Person"
    (!r.registerSheet.isEmpty && !r.grantId.isEmpty && a.sheet == r.registerSheet &&
      a.grantId == r.grantId && a.procurist == r.lifecycle.procurist),
  .check "Die anmeldende Person handelt für den bezeichneten Inhaber des Handelsgeschäfts"
    (!a.applicant.isEmpty && !r.currentHolder.isEmpty && a.filedFor == r.currentHolder),
  .fact "Der Inhaber selbst oder eine zur konkreten Anmeldung befugte Person handelt"
    a.authorisedForFiling [source],
  a.form.authenticatedReceiptAt r.assessment r.competentCourt]

def Review.at (r : Review) (whenChecked : Moment) : Review :=
  { r with lifecycle := { r.lifecycle with asOf := whenChecked } }

def Application.reportsGrant (a : Application) (r : Review) : Guard := .all [
  a.validlyFiled r grantSource,
  match a.event, a.form.filing.acted.when? with
  | .grant _, some filed => (r.at filed).grantDuty
  | .extinction, _ => .bottom
  | .grant _, none => .fact "Zeitpunkt der Anmeldung der Erteilung ist ungeklärt" .unknown [grantSource]]

def Application.reportsCollectiveGrant (a : Application) (r : Review) : Guard := .all [
  r.collectiveDuty,
  a.reportsGrant r,
  match a.event with
  | .grant true => .top
  | _ => .bottom]

def Application.reportsExtinction (a : Application) (r : Review) : Guard := .all [
  a.validlyFiled r endSource,
  match a.event, a.form.filing.acted.when? with
  | .extinction, some filed => (r.at filed).extinctionDuty
  | .grant _, _ => .bottom
  | .extinction, none => .fact "Zeitpunkt der Anmeldung des Erlöschens ist ungeklärt" .unknown [endSource]]

structure ExtinctionReliance where
  reliance : CommercialRegisterPublicity.RepresentativeReliance
  legallyRelevantPriorGrantDisclosure : Evidence
  deriving Repr

def Review.extinctionFactId (r : Review) : String := r.grantId ++ " · Erlöschen"

def ExtinctionReliance.protected (e : ExtinctionReliance) (r : Review) : Guard :=
  let facts := e.reliance.publicity.register.facts
  .all [
    .check "Der Registervorgang betrifft das Erlöschen derselben Prokura in den Angelegenheiten des bezeichneten Inhabers"
      (!r.grantId.isEmpty && facts.factId == r.extinctionFactId && facts.partyInWhoseAffairs == r.currentHolder &&
        facts.transactionTime.noLaterThan r.lifecycle.asOf),
    (r.at facts.transactionTime).extinctionDuty,
    .fact "Die frühere Erteilung begründet im konkreten Fall einen relevanten Rechtsschein"
      e.legallyRelevantPriorGrantDisclosure [endSource],
    e.reliance.protected]

end GermanLegalLean.HGB.ProcurationRegistration
