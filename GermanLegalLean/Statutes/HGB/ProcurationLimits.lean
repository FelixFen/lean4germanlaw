import GermanLegalLean.Statutes.HGB.ProcurationScope

namespace GermanLegalLean.HGB.ProcurationLimits

open BGB.AvoidanceGrounds (Moment Observation)

abbrev externalSource := "hgb.50.1.1.internal-limit-ineffective-against-third-party"
abbrev examplesSource := "hgb.50.2.1.transactions-conditions-time-and-place"
abbrev branchSource := "hgb.50.3.1.effect-of-branch-limit"
abbrev suffixSource := "hgb.50.3.2.distinctive-branch-suffix"

inductive InternalLimit where
  | specificTransactions | transactionTypes | circumstances | time | places | other
  deriving BEq, Repr

def InternalLimit.enumerated (limit : InternalLimit) : Bool := limit != .other

structure BranchSuffix where
  text : String
  denotesThisBranch : Evidence
  deriving Repr

structure Office where
  id : String
  owner : String
  operatedFirm : String
  baseFirm : String
  isEstablishment : Evidence
  independentlyDistinctFirm : Evidence
  suffix : Option BranchSuffix
  deriving Repr

def Office.branchSuffixDistinguishes (o : Office) : Guard :=
  match o.suffix with
  | none => .bottom
  | some suffix => .all [
    .check "Der tatsächlich geführten Firma ist der bezeichnete Zusatz beigefügt"
      (!o.baseFirm.isEmpty && !suffix.text.isEmpty && o.operatedFirm == o.baseFirm ++ " " ++ suffix.text),
    .fact "Der Zusatz kennzeichnet die Firma als die dieser Zweigniederlassung" suffix.denotesThisBranch [suffixSource]]

def Office.distinctFrom (target other : Office) : Guard :=
  let verified (o : Office) : Guard := .any [
    .fact "Die Niederlassung führt eine eigenständige Firma" o.independentlyDistinctFirm [branchSource],
    o.branchSuffixDistinguishes]
  let baseName (o : Office) : Guard :=
    .check "Die Niederlassung führt unverändert die Grundfirma" (o.operatedFirm == o.baseFirm && o.suffix.isNone)
  .all [
    .check "Die tatsächlich geführten Firmen haben verschiedene Wortlaute"
      (!target.operatedFirm.isEmpty && !other.operatedFirm.isEmpty && target.operatedFirm != other.operatedFirm),
    .any [
      .all [.check "Die Niederlassungen führen verschiedene Grundfirmen" (target.baseFirm != other.baseFirm),
        verified target, verified other],
      .all [target.branchSuffixDistinguishes, .any [baseName other, other.branchSuffixDistinguishes],
        .check "Die Vergleichsniederlassung führt dieselbe Grundfirma" (target.baseFirm == other.baseFirm)],
      .all [other.branchSuffixDistinguishes, baseName target,
        .check "Die bezeichnete Niederlassung führt dieselbe Grundfirma" (target.baseFirm == other.baseFirm)]]]

structure BranchAssignment where
  principal : String
  assigned : Office
  otherOffices : List Office
  complete : Evidence
  declaredAsBranchLimit : Evidence
  effective : Observation
  deriving Repr

def BranchAssignment.valid (b : BranchAssignment) (owner : String) (atTime : Moment) : Guard := .all [
  .check "Die Beschränkung ordnet die Prokura einer Niederlassung des Geschäftsherrn zu"
    (!b.assigned.id.isEmpty && b.principal == owner && b.assigned.owner == owner),
  b.effective.seen atTime "Die Niederlassungsbeschränkung galt beim Geschäft" [branchSource],
  .fact "Die Prokura wurde ausdrücklich auf den Betrieb dieser Niederlassung beschränkt"
    b.declaredAsBranchLimit [branchSource],
  .fact "Die bezeichnete Niederlassung ist ein Betriebsteil mit Niederlassungseigenschaft"
    b.assigned.isEstablishment [branchSource],
  .check "Mindestens eine weitere Niederlassung ist bezeichnet" (!b.otherOffices.isEmpty),
  .fact "Die zu vergleichenden Niederlassungen sind vollständig festgestellt" b.complete [branchSource],
  .all (b.otherOffices.map fun other => .all [
    .check "Die weitere Niederlassung ist bezeichnet und gehört demselben Inhaber"
      (!other.id.isEmpty && other.id != b.assigned.id && other.owner == owner),
    .fact "Die Vergleichsniederlassung besteht als Niederlassung" other.isEstablishment [branchSource],
    b.assigned.distinctFrom other])]

inductive Limitation where
  | absent
  | instruction (kind : InternalLimit)
  | branch (assignment : BranchAssignment)
  | unresolved
  deriving Repr

structure Review where
  scope : ProcurationScope.Review
  counterparty : String
  limitation : Limitation
  actForAssignedOffice : Evidence
  collusion : Evidence
  consciousDisloyalty : Evidence
  disloyaltyKnown : Evidence
  disloyaltyObvious : Evidence
  deriving Repr

def Review.thirdParty (r : Review) : Guard :=
  .check "Der Geschäftsgegner ist ein bestimmter Dritter"
    (!r.counterparty.isEmpty && r.counterparty != r.scope.actingFor &&
      !r.scope.signers.contains r.counterparty)

def Review.branchLimit (r : Review) : Guard :=
  match r.limitation with
  | .branch assignment => assignment.valid r.scope.actingFor r.scope.atTime
  | .unresolved => .fact "Das Bestehen einer Niederlassungsbeschränkung ist ungeklärt" .unknown [branchSource]
  | _ => .bottom

def Review.ineffectiveAgainstThirdParty (r : Review) : Guard := .all [
  r.scope.authorised, r.thirdParty,
  match r.limitation with
  | .instruction _ => .top
  | .branch _ => .deny r.branchLimit
  | .absent => .bottom
  | .unresolved => .fact "Die Art der Beschränkung der Prokura ist ungeklärt" .unknown [externalSource]]

def Review.enumeratedLimitIneffective (r : Review) : Guard := .all [
  r.ineffectiveAgainstThirdParty,
  match r.limitation with
  | .instruction kind =>
    .check "Die Weisung betrifft Geschäfte, Geschäftsarten, Umstände, Zeit oder Orte" kind.enumerated
  | _ => .bottom]

def Review.suffixDistinguishes (r : Review) : Guard :=
  match r.limitation with
  | .branch assignment => assignment.assigned.branchSuffixDistinguishes
  | _ => .bottom

def Review.abuseBarsBinding (r : Review) : Guard := .any [
  .fact "Prokurist und Geschäftsgegner wirken bewusst zum Nachteil des Inhabers zusammen"
    r.collusion [externalSource],
  .all [
    .fact "Der Prokurist missbraucht die Vertretungsmacht bewusst zum Nachteil des Inhabers"
      r.consciousDisloyalty [externalSource],
    .any [
      .fact "Der Geschäftsgegner kennt diesen Missbrauch" r.disloyaltyKnown [externalSource],
      .fact "Der Missbrauch ist für den Geschäftsgegner objektiv evident" r.disloyaltyObvious [externalSource]]]]

def Review.externalAuthority (r : Review) : Guard := .all [
  r.scope.authorised, r.thirdParty,
  .any [.deny r.branchLimit,
    .fact "Das konkrete Geschäft betrifft den Betrieb der bezeichneten Niederlassung"
      r.actForAssignedOffice [branchSource]]]

def Review.bindsPrincipal (r : Review) : Guard := .all [
  r.externalAuthority, .deny r.abuseBarsBinding]

end GermanLegalLean.HGB.ProcurationLimits
