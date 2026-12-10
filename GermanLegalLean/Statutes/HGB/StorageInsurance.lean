import GermanLegalLean.Statutes.HGB.CompanyRegister

namespace GermanLegalLean.HGB.StorageInsurance

open BGB.AvoidanceGrounds (Moment Observation)

abbrev insuranceSource := "hgb.472.1.1.insurance-on-request"
abbrev consumerSource := "hgb.472.1.2.inform-consumer"
abbrev outsourcingSource := "hgb.472.2.1.express-permission-for-third-party-storage"

structure Storage where
  assessment : CompanyRegister.Assessment
  depositor : String
  goods : String
  governedContract : Evidence
  deriving Repr

def Storage.scope (s : Storage) (source : String) : Guard := .all [
  s.assessment.scope source,
  .check "Einlagerer und Lagergut sind identifiziert" (!s.depositor.isEmpty && !s.goods.isEmpty),
  .fact "Für das bezeichnete Gut besteht ein Lagervertrag im Anwendungsbereich des HGB"
    s.governedContract [source]]

def reachedInOrder (earlier later : Observation) (source : String) : Guard :=
  match earlier.when?, later.when? with
  | some start, some finish => .check "Die erforderliche Ereignisreihenfolge ist gewahrt" (start.noLaterThan finish)
  | _, _ => .fact "Die erforderliche Ereignisreihenfolge bleibt offen" .unknown [source]

structure Instruction where
  applicant : String
  goods : String
  received : Observation
  deriving Repr

def Instruction.relevant (i : Instruction) (s : Storage) (source : String) : Guard := .all [
  .check "Erklärung betrifft das bezeichnete Gut und stammt vom Einlagerer"
    (i.applicant == s.depositor && i.goods == s.goods),
  i.received.seen s.assessment.asOf "Erklärung ist dem Lagerhalter zugegangen" [source]]

structure Review where
  storage : Storage
  request : Instruction
  insuredOnRequest : Evidence
  consumer : Evidence
  informedOfInsurance : Evidence
  thirdParty : String
  permission : Instruction
  expressPermissionForPlacement : Evidence
  intendedPlacement : Moment
  deriving Repr

def Review.insuranceDuty (r : Review) : Guard := .all [
  r.storage.scope insuranceSource,
  r.request.relevant r.storage insuranceSource]

def Review.insuranceFulfilled (r : Review) : Guard := .all [
  r.insuranceDuty,
  .fact "Das Gut wurde auf das Verlangen hin versichert" r.insuredOnRequest [insuranceSource]]

def Review.informationDuty (r : Review) : Guard := .all [
  r.storage.scope consumerSource,
  .fact "Der Einlagerer handelt als Verbraucher" r.consumer [consumerSource]]

def Review.informationFulfilled (r : Review) : Guard := .all [
  r.informationDuty,
  .fact "Der Verbraucher erhielt den erforderlichen Hinweis auf die Versicherungsmöglichkeit"
    r.informedOfInsurance [consumerSource]]

def Review.mayPlaceWithThirdParty (r : Review) : Guard := .all [
  r.storage.scope outsourcingSource,
  .check "Der für die Einlagerung vorgesehene Dritte ist identifiziert"
    (!r.thirdParty.isEmpty && r.thirdParty != r.storage.assessment.subject),
  r.permission.relevant r.storage outsourcingSource,
  reachedInOrder r.permission.received (.occurred r.intendedPlacement) outsourcingSource,
  .fact "Der Einlagerer hat diese Unterbringung ausdrücklich gestattet"
    r.expressPermissionForPlacement [outsourcingSource]]

end GermanLegalLean.HGB.StorageInsurance
