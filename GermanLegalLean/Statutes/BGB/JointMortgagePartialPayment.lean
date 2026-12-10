import GermanLegalLean.Statutes.BGB.JointMortgageEffectsAndOwnerCharge

namespace GermanLegalLean.BGB.JointMortgagePartialPayment

open AvoidanceGrounds (Moment Observation)
open MortgageEstablishmentAndScope (Money)
open MortgageOnMultipleParcels (WholeMortgage ParcelSecurity jointCollateralSource)
open MortgageOwnerSatisfaction (OwnerCase OwnerSettlement PaymentBasis PartialDocumentation)
open MortgageOwnerAndDebtorProtection (RegressOpponent SecuredPortion)
open JointMortgageEffectsAndOwnerCharge (JointEvent ParcelPosition ResidualPriorityCase)

abbrev claimSource := "bgb.1143.1.1.partial-payment-claim-split-third-party-owner"
abbrev claimProtectionSource := "bgb.1143.1.2.partial-payment-keeps-original-creditors-claim-protected"
abbrev jointSource := "bgb.1143.2.1.partial-payment-of-a-claim-secured-by-joint-mortgage"
abbrev letterSource := "bgb.1145.1.1.partial-joint-payment-does-not-release-letter"
abbrev endorsementSource := "bgb.1145.1.2.partial-joint-payment-must-be-endorsed"
abbrev ownSource := "bgb.1173.1.1.partial-owner-acquisition-and-proportional-expiry"
abbrev recourseSource := "bgb.1173.2.1.partial-payment-recourse-transfers-in-the-assessed-amount"
abbrev prioritySource := "bgb.1176.1.partial-owner-acquisition-respects-the-proven-remainder"

private def amount (m : Money) : String := s!"{m.units} {m.currencyUnit}"
private def openFact (label : String) (refs : List String) : Guard := .fact label .unknown refs
private def missingUnless (given : Evidence) : Evidence := if given == .no then .unknown else given
private def sameMoment (a b : Moment) : Bool := a.noLaterThan b && b.noLaterThan a
private def atTime (when : Observation) (g : Guard) : Option Tick :=
  if g.established then when.when?.bind Moment.tick? else none
private def branch (id : String) (refs : List String) (subject result : String) (g : Guard)
    (when : Observation) : Branch String := ⟨id,refs,subject,result,g,atTime when g⟩

structure Review where
  owner : OwnerCase
  basis : PaymentBasis
  payment : OwnerSettlement
  before : WholeMortgage
  priorSnapshotImmediatelyBeforePayment : Evidence := .unknown
  wholeUndividedMortgageCoversExactlyThisPrincipalBeforePayment : Evidence := .unknown
  personalDebtorForThisClaimAtPayment : Evidence := .unknown
  deriving Repr

def Review.event (r : Review) : JointEvent :=
  ⟨r.payment.id,r.before,r.payment.amountSettled,r.owner.mortgage.asOf,r.payment.event,
    r.priorSnapshotImmediatelyBeforePayment⟩

def Review.paidParcel (r : Review) : ParcelPosition := ⟨r.owner.mortgage.land.id,r.owner.mortgage.id⟩

def Review.remainingAmount (r : Review) : Money :=
  ⟨r.payment.dueAmountBeforeSettlement.units - r.payment.amountSettled.units,r.payment.dueAmountBeforeSettlement.currencyUnit⟩

def Review.actualPartialPayment (r : Review) : Guard :=
  let refs := [jointSource]
  .all [r.payment.completed r.owner r.basis,
    .check "Der befriedigende Grundstückseigentümer ist eine andere Person als der ursprüngliche Gläubiger"
      (r.payment.payer != r.payment.receiver),
    .check "Ein positiver Betrag unterhalb des offenen Betrags ist durch diese Leistung tatsächlich beglichen"
      (0 < r.payment.amountSettled.units && r.payment.amountSettled.units < r.payment.dueAmountBeforeSettlement.units),
    match r.payment.method with
    | .performance _ => .top
    | .deposit .. | .setoff .. => openFact "Dieser Anschluss erfasst die tatsächliche Zahlung. Für den anderen Befriedigungsweg ist die Wirkungszeit gesondert zu prüfen" refs
    | .unknown => openFact "Die rechtliche Einordnung des Zahlungsvorgangs ist offen" refs
    | .disputed => .fact "Die rechtliche Einordnung des Zahlungsvorgangs ist streitig" .disputed refs]

private def Review.parcel (r : Review) (key : ParcelPosition) : Option ParcelSecurity :=
  (r.before.parcel key.parcel).filter (fun p => ParcelPosition.from p == key)

private def Review.member (r : Review) (key : ParcelPosition) (refs : List String) : Guard :=
  match r.before.parcel key.parcel with
  | some p => .all [p.scope r.before,.check "Geprüfte Rechtsfolge bezeichnet Hypothek und Grundstück derselben Position"
      (ParcelPosition.from p == key)]
  | none => .fact "Das bezeichnete Grundstück und sein konkretes Hypothekenrecht gehören zu diesem Haftungsverbund"
      (absentEvidence r.before.parcelsComplete) refs

def Review.scope (r : Review) : Guard :=
  let m := r.owner.mortgage
  let refs := [jointSource,jointCollateralSource]
  .all [r.actualPartialPayment,r.event.scope refs,r.member r.paidParcel refs,
    .check "Gesamthypothek, Zahlung und ursprüngliche Gläubigerposition betreffen dieselbe Forderung und denselben Betrag vor Zahlung"
      (r.before.creditor == m.creditor && r.before.singleClaim == m.securedClaim &&
        r.before.outstanding == r.payment.dueAmountBeforeSettlement),
    .fact "Vor der Teilbefriedigung hafteten die bezeichneten Grundstücke ungeteilt für denselben bezifferten Hauptforderungsbetrag"
      r.wholeUndividedMortgageCoversExactlyThisPrincipalBeforePayment refs,
    match r.parcel r.paidParcel with
    | some p =>
      if p.security.mortgage.owner == m.owner then .top
      else .fact "Zahlungsakte und zugrunde gelegter Bestand nennen verschiedene Eigentümer desselben Grundstücks" .disputed refs
    | none => openFact "Vorzustand der Hypothek auf dem Grundstück des zahlenden Eigentümers" refs]

private def Review.debtorRole (r : Review) : Guard :=
  let refs := [claimSource]
  .all [.fact "Die bezeichnete Person ist bei der Teilzahlung persönlicher Schuldner genau der gesicherten Forderung"
      r.personalDebtorForThisClaimAtPayment refs,
    if r.owner.personalDebtor.isEmpty then openFact "Identität des persönlichen Schuldners im Zeitpunkt der Teilzahlung" refs
    else .check "Persönlicher Schuldner und ursprünglicher Gläubiger gehören zur bezeichneten fortbestehenden Forderung"
      (r.owner.personalDebtor != r.payment.receiver)]

def Review.claimPasses (r : Review) : Guard :=
  .all [r.actualPartialPayment,r.debtorRole,.check "Zahlender Grundstückseigentümer ist im Ereigniszeitpunkt nicht der persönliche Schuldner"
    (r.payment.payer != r.owner.personalDebtor)]

def Review.claimFindings (r : Review) : List (Branch String) :=
  let a := r.payment
  let title := s!"Persönliche Forderung {a.claim}"
  let t := a.event
  [branch "1173-partial-joint-mortgage-applies" [jointSource] r.before.id
    "Die zugeordnete Teilzahlung betrifft die durch diese Gesamthypothek gesicherte Forderung. Der dingliche Umfang wird je Grundstück geprüft."
    r.scope t,
   branch "1143-part-claim-passes-to-non-debtor-owner" [claimSource] title
    s!"{a.payer} erwirbt gegen {r.owner.personalDebtor} die persönliche Forderung im Zahlungsbetrag von {amount a.amountSettled}."
    r.claimPasses t,
   branch "1143-original-creditor-keeps-one-unpaid-personal-claim" [jointSource,jointCollateralSource]
    title s!"{a.receiver} bleibt Inhaber derselben einen Restforderung in Höhe von {amount r.remainingAmount}."
    r.actualPartialPayment t,
   branch "1143-774-claim-transfer-may-not-prejudice-creditor" [claimProtectionSource,MortgageOwnerSatisfaction.suretyPrioritySource]
    title s!"Der Teilübergang darf {a.receiver} hinsichtlich der verbleibenden Forderung in Höhe von {amount r.remainingAmount} nicht beeinträchtigen."
    r.claimPasses t,
   branch "1143-774-debtors-internal-defences-remain" [claimProtectionSource,MortgageOwnerSatisfaction.suretyInternalSource]
    title s!"Einwendungen des persönlichen Schuldners aus seinem Rechtsverhältnis zu {a.payer} bleiben beim Teilübergang erhalten."
    r.claimPasses t,
   branch "1173-debtor-owner-payment-has-a-separate-allocation-route" [claimSource] title
    "Die zahlende Person ist zugleich persönlicher Schuldner. Für ihren gezahlten Teil ist der dingliche Schuldnerweg gesondert zu beurteilen."
    (.all [r.actualPartialPayment,r.debtorRole,.check "Zahlender Eigentümer ist der persönliche Schuldner" (a.payer == r.owner.personalDebtor)]) t]

inductive RecourseAssessment where
  | none (legallyRuledOutForOwnerAndPredecessors : Evidence)
  | claim (id : String) (against : RegressOpponent) (securedByThisPayment : Money)
      (existsForExactlyThisPayment : Evidence)
  | unknown | disputed
  deriving Repr

structure ParcelRecourse where
  group : String
  position : ParcelPosition
  claim : String
  payment : String
  appliedAt : Observation
  forOwner : String
  fromCreditor : String
  paidAmount : Money
  assessment : RecourseAssessment := .unknown
  deriving Repr

private def ParcelRecourse.isFor (x : ParcelRecourse) (r : Review) (key : ParcelPosition) : Bool :=
  x.group == r.before.id && x.position == key && x.claim == r.payment.claim && x.payment == r.payment.id &&
    x.forOwner == r.payment.payer && x.fromCreditor == r.payment.receiver && x.paidAmount == r.payment.amountSettled

private def ParcelRecourse.samePaymentTime (x : ParcelRecourse) (p : OwnerSettlement) : Guard :=
  let refs := [recourseSource]
  match x.appliedAt,p.event with
  | .occurred t,.occurred paid =>
    if sameMoment t paid then .top
    else .fact "Ersatzakte und Zahlung verwenden dieselbe Kennung mit widersprüchlichen Zeitpunkten" .disputed refs
  | .disputed,_ | _,.disputed => .fact "Zeitbezug der Ersatzakte zur konkreten Teilzahlung ist streitig" .disputed refs
  | _,_ => openFact "Zeitzuordnung des Ersatzanspruchs zur nachgewiesenen Teilzahlung" refs

private def opponentOnParcel (d : RegressOpponent) (owner payer : String) : Guard :=
  let refs := [recourseSource]
  match d with
  | .owner party => .check "Ersatzschuldner ist der Eigentümer genau dieses anderen Grundstücks"
      (party == owner && party != payer)
  | .predecessorOfOwner party applies => .all [
      .check "Der bezeichnete Rechtsvorgänger ist vom aktuellen Eigentümer und vom zahlenden Eigentümer verschieden"
        (!party.isEmpty && party != owner && party != payer),
      .fact "Diese Person ist rechtlich erheblicher Rechtsvorgänger am konkreten anderen Grundstück" applies refs]
  | .unknown => openFact "Person des Ersatzschuldners für dieses Grundstück" refs
  | .disputed => .fact "Person des Ersatzschuldners für dieses Grundstück ist streitig" .disputed refs

private def sameObservation : Observation → Observation → Bool
  | .occurred a,.occurred b => sameMoment a b
  | .absent,.absent | .unknown,.unknown | .disputed,.disputed => true
  | _,_ => false

private def sameOpponent : RegressOpponent → RegressOpponent → Bool
  | .owner a,.owner b => a == b
  | .predecessorOfOwner a h,.predecessorOfOwner b k => a == b && h == k
  | .unknown,.unknown | .disputed,.disputed => true
  | _,_ => false

private def sameAssessment : RecourseAssessment → RecourseAssessment → Bool
  | .none a,.none b => a == b
  | .claim claim party amount proof,.claim another successor alternative verified =>
    claim == another && sameOpponent party successor && amount == alternative && proof == verified
  | .unknown,.unknown | .disputed,.disputed => true
  | _,_ => false

private def Review.recourseOn (r : Review) (cases : List ParcelRecourse) (key : ParcelPosition)
    (owner : String) : Guard × Option Money :=
  let refs := [recourseSource]
  let missing := openFact "Für diesen Teilbetrag ist Ersatz gegen den Eigentümer oder einen Rechtsvorgänger eigenständig zu beurteilen" refs
  match cases.filter (·.isFor r key) with
  | [] => (missing,none)
  | x :: additional =>
    if additional.all (fun other =>
        sameObservation other.appliedAt x.appliedAt && sameAssessment other.assessment x.assessment) then
      let (law, portion) := match x.assessment with
        | .none checked =>
          (.fact "Ersatz gegen den Eigentümer und rechtlich erhebliche Rechtsvorgänger ist ausdrücklich ausgeschlossen"
            (missingUnless checked) refs,some ⟨0,r.payment.amountSettled.currencyUnit⟩)
        | .claim recordId opponent portion effective =>
          let assessed := Guard.all [
            .check "Eigenständige Rechtsgrundlage und positiver Ersatzbetrag sind für diesen Zahlungsteil bezeichnet"
              (!recordId.isEmpty && portion.positive && portion.currencyUnit == r.payment.amountSettled.currencyUnit &&
                portion.units ≤ r.payment.amountSettled.units),
            opponentOnParcel opponent owner r.payment.payer,
            .fact "Der Ersatzanspruch aus dieser konkreten Zahlung und sein Betrag sind auf eigenständiger Rechtsgrundlage belegt"
              effective refs]
          if assessed.established false then (missing,none) else (assessed,some portion)
        | .unknown => (missing,none)
        | .disputed => (.fact "Ersatzanspruch oder sein Betrag ist für dieses Grundstück streitig" .disputed refs,none)
      (.all [x.samePaymentTime r.payment,law],portion)
    else (.fact "Abweichende Ersatzakten beanspruchen denselben Zahlungsausschnitt und dieselbe Grundstücksposition"
      .disputed refs,none)

structure ParcelAllocation where
  transferredToPayer : Money
  extinguishedOnThisParcel : Money
  retainedByFirstCreditor : Money
  deriving BEq, Repr

def divide (unit : String) (before paid carried : Nat) : ParcelAllocation :=
  ⟨⟨carried,unit⟩,⟨paid - carried,unit⟩,⟨before - paid,unit⟩⟩

theorem dividedAmountsConserveTheOriginalLiability (unit : String) (before paid carried : Nat)
    (h₁ : carried ≤ paid) (h₂ : paid ≤ before) :
    let p := divide unit before paid carried
    p.transferredToPayer.units + p.extinguishedOnThisParcel.units + p.retainedByFirstCreditor.units = before := by
  simp [divide]
  omega

private def Review.apportioned (r : Review) (cases : List ParcelRecourse) (key : ParcelPosition) :
    Guard × Option Money :=
  let refs := [jointSource,ownSource]
  let base := Guard.all [r.scope,r.claimPasses,r.member key refs]
  if key == r.paidParcel then (base,some r.payment.amountSettled)
  else match r.parcel key with
    | some p =>
      if p.security.mortgage.owner == r.payment.payer then
        (.all [base,openFact "Mehrere Grundstücke desselben zahlenden Eigentümers erfordern eine gesonderte gesetzliche Zuordnung" refs],none)
      else
        let (checked,part) := r.recourseOn cases key p.security.mortgage.owner
        (.all [base,checked],part)
    | none => (base,none)

def Review.allocationOn (r : Review) (cases : List ParcelRecourse) (key : ParcelPosition) : Option ParcelAllocation :=
  let (gate,carried) := r.apportioned cases key
  if gate.established then carried.map (fun share => divide r.before.outstanding.currencyUnit
      r.before.outstanding.units r.payment.amountSettled.units share.units)
  else none

private def Review.subjectOn (r : Review) (p : ParcelPosition) : String :=
  s!"Grundstück {p.parcel}, Hypothek {p.mortgage}, Forderung {r.before.singleClaim} ({r.before.id})"

def Review.remainingOn (r : Review) (key : ParcelPosition) : Branch Money :=
  let refs := [jointSource,jointCollateralSource]
  let g := Guard.all [r.scope,r.member key refs]
  ⟨"1173-original-creditors-residual-lien-on-this-parcel",refs,r.subjectOn key,r.remainingAmount,g,atTime r.payment.event g⟩

private def fromGuard (g : Guard) : Evidence :=
  if g.established then .yes
  else if g.established false then .no
  else if g.gaps.any (·.evidence == .disputed) then .disputed else .unknown

def Review.priorityOn (r : Review) (cases : List ParcelRecourse) (key : ParcelPosition) : Branch String :=
  let refs := [prioritySource,ownSource]
  let remainder := r.remainingOn key
  let (allocationGuard,_) := r.apportioned cases key
  let combined := Guard.all [remainder.guard,allocationGuard]
  let (g,result) := match r.allocationOn cases key,r.parcel key with
    | some p,some prior =>
      let m := {prior.security.mortgage with asOf := r.owner.mortgage.asOf}
      let beginning := prior.security.began
      let before := r.before.outstanding
      let security : SecuredPortion := ⟨r.subjectOn key,m,before,beginning,
        prior.security.existsForThisClaim,r.wholeUndividedMortgageCoversExactlyThisPrincipalBeforePayment⟩
      let c : ResidualPriorityCase := ⟨r.payment.id,security,r.before.creditor,r.payment.payer,r.payment.event,
        .section1173,p.transferredToPayer,r.payment.amountSettled,p.retainedByFirstCreditor,
        prior.security.heldByCreditor,r.priorSnapshotImmediatelyBeforePayment,fromGuard allocationGuard,
        fromGuard remainder.guard⟩
      let priority := JointMortgageEffectsAndOwnerCharge.residualPriorityRule c
      (.all [combined,priority.guard],priority.outcome)
    | _,_ => (combined,"Die auf genau diesem Grundstück erworbene Teilhypothek ist im Verhältnis zum ursprünglichen Restgläubiger zu prüfen.")
  branch "1176-original-creditors-priority-on-this-parcel" refs (r.subjectOn key) result g r.payment.event

private def Review.findingsOn (r : Review) (cases : List ParcelRecourse) (key : ParcelPosition) : List (Branch String) :=
  let time := r.payment.event
  let payer := r.payment.payer
  let title := r.subjectOn key
  let (gate,carried) := r.apportioned cases key
  let transferred := carried.filter Money.positive
  let release := carried.map (fun share => {share with units := r.payment.amountSettled.units - share.units})
  let onOwn := key == r.paidParcel
  let baseSources := if onOwn then [ownSource] else [recourseSource]
  let supportedParcelEffects :=
    [branch (if onOwn then "1173-owner-takes-the-paid-part-on-own-parcel" else "1173-recourse-part-passes-on-other-parcel")
      baseSources title
      (transferred.elim "Der Übergang eines positiven Teils der Hypothek an diesem Grundstück wird geprüft." (fun part =>
        if onOwn then s!"{payer} erwirbt die Teilhypothek im gezahlten Umfang von {amount part} auf diesem Grundstück."
        else s!"Die Teilhypothek über {amount part} geht im Ersatzumfang auf {payer} über und bleibt mit der Hypothek am eigenen Grundstück Gesamthypothek."))
      (.all [gate,if carried.isSome then .check "Übergehender Teilbetrag ist positiv" transferred.isSome else .top]) time]
  let releaseEffect := if onOwn then [] else
    [branch "1173-only-paid-part-outside-recourse-expires-on-other-parcel" [ownSource,recourseSource] title
      (release.elim "Das Erlöschen nur des vom Ersatz nicht gedeckten Zahlungsteils wird je Grundstück geprüft." (fun part =>
        s!"Auf diesem Grundstück erlischt die Hypothek im nicht vom Ersatz erfassten Zahlungsteil von {amount part}."))
      (.all [gate,if carried.isSome then .check "Vom Ersatz nicht erfasster Zahlungsteil ist positiv" (release.any Money.positive) else .top]) time]
  let rest := (r.remainingOn key).map (fun m =>
    s!"Die Hypothek bleibt auf diesem Grundstück zugunsten von {r.before.creditor} im Umfang derselben einen Restforderung von {amount m} bestehen.")
  [rest] ++ supportedParcelEffects ++ releaseEffect ++ [r.priorityOn cases key]

def Review.parcelFindings (r : Review) (cases : List ParcelRecourse) : List (Branch String) :=
  r.before.parcels.flatMap (fun p => r.findingsOn cases (ParcelPosition.from p))

def Review.documentFindings (r : Review) (d : PartialDocumentation) : List (Branch String) :=
  (MortgageOwnerSatisfaction.partialDocumentationRules r.owner r.basis r.payment d).map fun b =>
    let sources := match b.id with
      | "1145-partial-payment-no-delivery-of-original-letter" => letterSource :: b.sources
      | "1145-partial-satisfaction-must-be-endorsed" => endorsementSource :: b.sources
      | _ => b.sources
    let g := Guard.all [r.actualPartialPayment,b.guard]
    {b with sources,guard := g,eventAt := atTime r.payment.event g}

end GermanLegalLean.BGB.JointMortgagePartialPayment
