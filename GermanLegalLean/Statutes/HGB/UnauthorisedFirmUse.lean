import GermanLegalLean.Statutes.HGB.CompanyRegister

namespace GermanLegalLean.HGB.UnauthorisedFirmUse

open BGB.AvoidanceGrounds (Moment Observation)

abbrev publicSource := "hgb.37.1.1.register-court-acts-against-unlawful-firm-use"
abbrev privateSource := "hgb.37.2.1.injured-person-may-demand-cessation"
abbrev damagesSource := "hgb.37.2.2.independent-damages-claims-preserved"

structure Use where
  assessment : CompanyRegister.Assessment
  user : String
  designation : String
  competentCourt : String
  usedAt : Observation
  usedAsBusinessFirm : Evidence
  entitledUnderFirmLaw : Evidence
  deriving Repr

def Use.unlawful (u : Use) (source : String) : Guard := .all [
  u.assessment.scope source,
  .check "Die verwendete Bezeichnung und die sie verwendende Person sind bestimmt"
    (!u.user.isEmpty && !u.designation.isEmpty),
  u.usedAt.seen u.assessment.asOf "Der konkrete Firmengebrauch hat stattgefunden" [source],
  .fact "Die Bezeichnung tritt im Geschäftsverkehr als Firma auf" u.usedAsBusinessFirm [source],
  .deny (.fact "Die Firmenführung steht dieser Person nach den Firmenvorschriften zu"
    u.entitledUnderFirmLaw [source])]

structure ProhibitionOrder where
  court : String
  user : String
  designation : String
  notified : Observation
  deadline : Moment
  credibleNoticeOfMisuse : Evidence
  effectiveOrderWithThreat : Evidence
  deriving Repr

def ProhibitionOrder.mayProceed (o : ProhibitionOrder) (u : Use) : Guard := .all [
  u.unlawful publicSource,
  .check "Das zuständige Registergericht prüft den Gebrauch derselben Firma durch dieselbe Person"
    (!u.competentCourt.isEmpty && o.court == u.competentCourt && o.user == u.user && o.designation == u.designation),
  .fact "Dem Registergericht liegt ein glaubhafter Hinweis auf den unbefugten Gebrauch vor"
    o.credibleNoticeOfMisuse [publicSource]]

inductive ObjectionStatus where
  | noneFiled | rejectedFinally (finalAt : Observation) | pending | accepted | unresolved
  deriving Repr

structure PenaltyReview where
  order : ProhibitionOrder
  objection : ObjectionStatus
  laterUse : Use
  deriving Repr

def PenaltyReview.mayImpose (r : PenaltyReview) (u : Use) : Guard :=
  let now := u.assessment.asOf
  .all [
    r.order.mayProceed u,
    .fact "Das Unterlassungsgebot wurde mit Ordnungsgeldandrohung und Einspruchsfrist wirksam erlassen"
      r.order.effectiveOrderWithThreat [publicSource],
    r.order.notified.seen now "Der Beschluss wurde der betroffenen Person bekanntgemacht" [publicSource],
    (match r.objection with
     | .noneFiled => .check "Die bestimmte Einspruchsfrist ist ohne Einspruch verstrichen" (!now.noLaterThan r.order.deadline)
     | .rejectedFinally finalAt => finalAt.seen now "Der Einspruch wurde rechtskräftig verworfen" [publicSource]
     | .pending | .accepted => .bottom
     | .unresolved => .fact "Einspruch oder Rechtskraft seiner Verwerfung sind ungeklärt" .unknown [publicSource]),
    .check "Die Zuwiderhandlung betrifft dieselbe Person, Firma und Registerangelegenheit"
      (r.laterUse.user == u.user && r.laterUse.designation == u.designation && r.laterUse.competentCourt == u.competentCourt),
    r.laterUse.unlawful publicSource,
    r.laterUse.usedAt.seen now "Die Zuwiderhandlung liegt im geprüften Zeitraum" [publicSource],
    (match u.usedAt.when?, r.order.notified.when?, r.laterUse.usedAt.when? with
     | some initialUse, some notified, some repeatedUse => .check "Erstgebrauch, Bekanntmachung, Einspruchsfrist und Zuwiderhandlung sind zeitlich zugeordnet"
       (initialUse.noLaterThan notified && !r.order.deadline.noLaterThan notified && !repeatedUse.noLaterThan notified)
     | _, _, _ => .fact "Die Zeitpunkte von Erstgebrauch, Bekanntmachung und Zuwiderhandlung sind bezeichnet" .unknown [publicSource])]

structure PrivateClaim where
  claimant : String
  claimantRightOrDirectLegalInterest : Evidence
  impairedByThisUse : Evidence
  furtherMisuseThreatened : Evidence
  independentDamagesEstablished : Evidence
  deriving Repr

def PrivateClaim.identified (c : PrivateClaim) (u : Use) : Guard :=
  .check "Die anspruchstellende Person ist bezeichnet und vom Firmenverwender verschieden"
    (!c.claimant.isEmpty && c.claimant != u.user)

def PrivateClaim.cessation (c : PrivateClaim) (u : Use) : Guard := .all [
  c.identified u,
  u.unlawful privateSource,
  .fact "Die Person hat ein eigenes Recht oder ein unmittelbar betroffenes rechtliches Interesse wirtschaftlicher Art"
    c.claimantRightOrDirectLegalInterest [privateSource],
  .fact "Der konkrete unbefugte Firmengebrauch beeinträchtigt dieses Recht oder Interesse unmittelbar"
    c.impairedByThisUse [privateSource],
  .fact "Weiterer unbefugter Firmengebrauch droht" c.furtherMisuseThreatened [privateSource]]

def PrivateClaim.damagesPreserved (c : PrivateClaim) (u : Use) : Guard := .all [
  c.identified u,
  u.assessment.scope damagesSource,
  .fact "Ein Schadensersatzanspruch für die konkrete Beeinträchtigung ist nach einer anderen Vorschrift begründet"
    c.independentDamagesEstablished [damagesSource]]

end GermanLegalLean.HGB.UnauthorisedFirmUse
