import GermanLegalLean.Statutes.BGB.AdultCareAssetNotices
import GermanLegalLean.Statutes.BGB.Obligations

namespace GermanLegalLean.BGB.AdultCareTransactionApprovals

open AdultCareAppointment (CaseEvent CaseRef)
open AdultCareAssetManagement (AssetMatter)
open AdultCareAssetNotices (ActionOccurrence)
open AdultCareDepositBlocking (ReliefOrigin ValuableDeposit verifiedAt verifiedEvent)
open AdultCareDutiesAndWishes (Matter)
open AdultCareLiquidityAndCustody (Account Funds Securities)
open Obligations (Datum)
open KinshipAndParentage (Event)

abbrev dispositionId := "bgb.1849.1.1.approval-for-asset-dispositions"
abbrev moneyId := "bgb.1849.1.1.1.right-to-payment"
abbrev deliveryId := "bgb.1849.1.1.1.right-to-delivery-of-securities"
abbrev paperId := "bgb.1849.1.1.2.resident-securities"
abbrev valuablesId := "bgb.1849.1.1.3.resident-deposited-valuables"
abbrev commitmentId := "bgb.1849.1.2.commitment-to-dispose"
abbrev exceptionsId := "bgb.1849.2.1.statutory-approval-exceptions"
abbrev moneyExceptionsId := "bgb.1849.2.1.1.monetary-right-exceptions"
abbrev smallId := "bgb.1849.2.1.1.a.payment-claim-up-to-3000-euro"
abbrev giroId := "bgb.1849.2.1.1.b.current-account-credit"
abbrev reserveId := "bgb.1849.2.1.1.c.unblocked-disposal-money-investment-account"
abbrev useId := "bgb.1849.2.1.1.d.benefits-of-assets"
abbrev incidentalId := "bgb.1849.2.1.1.e.incidental-money-claims"
abbrev paperExceptionsId := "bgb.1849.2.1.2.security-exceptions"
abbrev paperUseId := "bgb.1849.2.1.2.a.use-of-security-asset"
abbrev renameId := "bgb.1849.2.1.2.b.reregister-in-residents-name"
abbrev previouslyApprovedId := "bgb.1849.2.1.3.approved-underlying-commitment"
abbrev paperCommitmentId := "bgb.1849.2.2.security-exceptions-for-commitments"
abbrev restrictedSmallId := "bgb.1849.3.1.small-claim-exception-excludes-blocked-investments"
abbrev redemptionId := "bgb.1849.3.1.small-claim-exception-excludes-redemption-claims"
abbrev restrictedUseId := "bgb.1849.3.2.asset-benefit-exception-excludes-blocked-capital-benefits"
abbrev acceptanceId := "bgb.1849.4.1.corresponding-application-to-acceptance"

def fact (src label : String) (value : Evidence) : Guard := .fact label value [src]
def gap (src label : String) : Guard := fact src label .unknown

def same (src label a b : String) : Guard :=
  if a.isEmpty || b.isEmpty then gap src label else .check label (a == b)

def report (package object id : String) (sources : List String) (outcome : String) (g : Guard)
    (time : Option Tick) : Branch String :=
  ⟨package ++ "-" ++ id, sources, object, outcome, g, if g.established then time else none⟩

inductive TransactionEvent where
  | planned (definitiveInThisMatter : Evidence)
  | performed (action : ActionOccurrence)
  | unknown | disputed
  deriving Repr

def TransactionEvent.timeFor (x : TransactionEvent) (m : Matter) : Option Tick :=
  match x with | .planned .yes => some m.context.asOf | .performed action => verifiedAt action.event | _ => none

structure ReviewedTransaction where
  id : String
  event : TransactionEvent
  actsForResidentInThisMatter : Evidence := .unknown
  deriving Repr

def ReviewedTransaction.scoped (f : ReviewedTransaction) (m : Matter) (src : String) : Guard := .all [
  m.covered src, .check "Das geprüfte Rechtsgeschäft ist eigenständig bezeichnet" !f.id.isEmpty,
  fact src "Der Betreuer handelt bei genau diesem Geschäft in seiner Vertretungsfunktion für die betreute Person" f.actsForResidentInThisMatter,
  match f.event with
  | .planned exact => fact src "Die konkrete rechtlich eingeordnete Handlung ist für diesen Vorgang beabsichtigt" exact
  | .performed actual =>
    let act := actual.verified m f.id src "Der konkret geprüfte Vorgang wurde durch diesen Betreuer vorgenommen"
    if act.established && verifiedAt actual.event != some m.context.asOf then
      gap src "Die Vermögens- und Vertretungsbefunde betreffen den belegten Vollzugszeitpunkt"
    else act
  | .unknown => gap src "Die beabsichtigte oder vorgenommene Handlung steht für diesen Vorgang fest"
  | .disputed => fact src "Der konkret geprüfte Vorgang ist streitig" .disputed]

inductive DispositionMode where
  | disposition | commitment | acceptance | other | unknown | disputed
  deriving BEq, Repr

def DispositionMode.base (f : DispositionMode) : Guard :=
  match f with
  | .disposition | .commitment | .acceptance => .top
  | .other => .bottom
  | .unknown => gap dispositionId "Verfügung, Eingehung der Verpflichtung oder Leistungsannahme ist eingeordnet"
  | .disputed => fact dispositionId "Verfügung, Verpflichtung oder Leistungsannahme ist streitig" .disputed

def DispositionMode.onRight (f : DispositionMode) : Guard :=
  match f with
  | .disposition | .acceptance => .top
  | .commitment | .other => .bottom
  | .unknown => gap moneyExceptionsId "Verfügung über das Recht oder entsprechende Leistungsannahme ist belegt"
  | .disputed => fact moneyExceptionsId "Einordnung als Verfügung oder Annahme ist streitig" .disputed

structure DispositionScope where
  asset : AssetMatter
  transaction : ReviewedTransaction
  portion : String
  mode : DispositionMode
  deriving Repr

def DispositionScope.covered (f : DispositionScope) (src : String) : Guard := .all [
  f.asset.covered src, f.transaction.scoped f.asset.matter src,
  .check "Gegenstand und gesondert beurteilter Wirkungsumfang des Geschäfts sind bestimmt" !f.portion.isEmpty]

def DispositionScope.time (f : DispositionScope) : Option Tick := f.transaction.event.timeFor f.asset.matter

def DispositionScope.samePosition (a b : AssetMatter) : Bool :=
  a.asset == b.asset && a.matter.context == b.matter.context && a.matter.question == b.matter.question &&
  a.matter.office.order.reference == b.matter.office.order.reference && a.matter.office.order.holder == b.matter.office.order.holder &&
  a.matter.area == b.matter.area

structure ScopeRef where
  context : CaseRef
  appointment : String
  asset : String
  transaction : String
  portion : String
  mode : DispositionMode
  deriving BEq, Repr

def DispositionScope.reference (f : DispositionScope) : ScopeRef :=
  ⟨f.asset.matter.context, f.asset.matter.office.order.reference, f.asset.asset, f.transaction.id, f.portion, f.mode⟩

inductive AccountCredit where
  | current (account : Account) (exactCredit : Evidence)
  | reserve (funds : Funds) (openedByCaretakerWithoutBlock : Evidence) (exactCredit : Evidence)
  | other | unknown | disputed
  deriving Repr

def AccountCredit.onCurrentAccount (f : AccountCredit) (scope : DispositionScope) : Guard :=
  match f with
  | .current a exact => .all [a.currentFor scope.asset.matter.context.person giroId,
      fact giroId "Der Zahlungsanspruch betrifft genau das Guthaben auf diesem Girokonto" exact]
  | .reserve funds _ exact => .all [
      if !(DispositionScope.samePosition scope.asset funds.subject) then gap giroId "Kontobeleg ist derselben Vermögensposition zugeordnet" else
        (match funds.placement with
        | .account a _ => a.currentFor scope.asset.matter.context.person giroId
        | .unknown => gap giroId "Art des bezeichneten Anlagekontos ist bestimmt"
        | .disputed => fact giroId "Art des bezeichneten Anlagekontos ist streitig" .disputed
        | _ => .bottom),
      fact giroId "Der Zahlungsanspruch ist dem Guthaben auf genau diesem Konto zugeordnet" exact]
  | .other => .bottom
  | .unknown => gap giroId "Herkunft des Zahlungsanspruchs aus einem Girokonto ist geprüft"
  | .disputed => fact giroId "Herkunft des Zahlungsanspruchs aus einem Girokonto ist streitig" .disputed

def AccountCredit.openReserve (f : AccountCredit) (scope : DispositionScope) : Guard :=
  match f with
  | .reserve funds opened exact =>
    if !(DispositionScope.samePosition scope.asset funds.subject) then
      gap reserveId "Die Bereithaltung von Verfügungsgeld betrifft genau die geprüfte Vermögensposition"
    else .all [funds.interestReserve,
      fact reserveId "Das Anlagekonto wurde durch einen zuständigen Betreuer gerade für Verfügungsgeld ohne Sperrvereinbarung eröffnet" opened,
      fact reserveId "Der geltend gemachte Zahlungsanspruch betrifft genau das Guthaben auf diesem Anlagekonto" exact]
  | .current .. | .other => .bottom
  | .unknown => gap reserveId "Der Bezug zu einem vom Betreuer für Verfügungsgeld eröffneten Anlagekonto wurde geprüft"
  | .disputed => fact reserveId "Der Bezug zu einem für Verfügungsgeld eröffneten Anlagekonto ist streitig" .disputed

structure AgreementReview where
  reference : ScopeRef
  coversThisClaimPortion : Evidence := .unknown
  deriving Repr

structure PaymentClaim where
  right : String
  residentCanDemandPayment : Evidence := .unknown
  totalClaimInCents : Datum Nat := .unknown
  accountCredit : AccountCredit := .unknown
  fromInvestment : Evidence := .unknown
  fromSecuritiesRedemption : Evidence := .unknown
  benefitOfAssets : Evidence := .unknown
  capitalBenefit : Evidence := .unknown
  incidentalPayment : Evidence := .unknown
  blocking : Option AgreementReview := none
  deriving Repr

def PaymentClaim.isRight (p : PaymentClaim) : Guard := .all [
  .check "Das Recht, aus dem sich der Geldanspruch ergibt, ist bezeichnet" !p.right.isEmpty,
  fact moneyId "Die betreute Person kann aus diesem Recht eine Geldleistung verlangen" p.residentCanDemandPayment]

def PaymentClaim.blockingInScope (p : PaymentClaim) (scope : DispositionScope) (src : String) : Guard :=
  let label := "Eine wirksame Sperrvereinbarung erfasst den genau geprüften Teil des Zahlungsanspruchs"
  match p.blocking with
  | some review => if review.reference == scope.reference then fact src label review.coversThisClaimPortion
    else gap src "Die Sperrprüfung ist demselben Anspruch und Wirkungsumfang zugeordnet"
  | none => gap src label

def PaymentClaim.blocksSmallInvestment (p : PaymentClaim) (scope : DispositionScope) : Guard := .all [
  fact restrictedSmallId "Der Zahlungsanspruch ergibt sich aus der konkret bezeichneten Geldanlage" p.fromInvestment,
  p.blockingInScope scope restrictedSmallId]

def PaymentClaim.blocksSmallRedemption (p : PaymentClaim) : Guard :=
  fact redemptionId "Der Zahlungsanspruch ergibt sich gerade aus der Einlösung eines Wertpapiers" p.fromSecuritiesRedemption

def PaymentClaim.blocksCapitalBenefit (p : PaymentClaim) (scope : DispositionScope) : Guard := .all [
  p.blockingInScope scope restrictedUseId,
  fact restrictedUseId "Der Zahlungsanspruch betrifft eine Kapitalnutzung" p.capitalBenefit]

def PaymentClaim.smallTotal (p : PaymentClaim) : Guard :=
  p.totalClaimInCents.checked "Höhe des gesamten Zahlungsanspruchs aus diesem Recht" [smallId] fun v =>
    .check "Der gesamte Zahlungsanspruch beträgt höchstens 3000 Euro" (v ≤ 300000)

def PaymentClaim.smallExempt (p : PaymentClaim) (scope : DispositionScope) : Guard := .all [
  p.smallTotal, .deny (p.blocksSmallInvestment scope), .deny p.blocksSmallRedemption]

def PaymentClaim.benefitExempt (p : PaymentClaim) (scope : DispositionScope) : Guard := .all [
  fact useId "Der konkrete Zahlungsanspruch gehört zu den Nutzungen des Vermögens der betreuten Person" p.benefitOfAssets,
  .deny (p.blocksCapitalBenefit scope)]

structure PaperUse where
  security : Securities
  isUseOfAssets : Evidence := .unknown
  renamedTo : Datum String := .unknown
  qualifiesAsReregistration : Evidence := .unknown
  deriving Repr

def PaperUse.asBenefit (p : PaperUse) : Guard :=
  fact paperUseId "Die genau bezeichnete Verfügung über das Wertpapier stellt eine Vermögensnutzung dar" p.isUseOfAssets

def PaperUse.asReregistration (p : PaperUse) (scope : DispositionScope) : Guard := .all [
  fact renameId "Das geprüfte Geschäft ist als Umschreibung des Wertpapiers rechtlich eingeordnet" p.qualifiesAsReregistration,
  p.renamedTo.checked "Person, auf die das Wertpapier tatsächlich umgeschrieben wird" [renameId] fun name =>
    same renameId "Die Umschreibung erfolgt auf den Namen der betreuten Person" scope.asset.matter.context.person name]

inductive DispositionTarget where
  | payment (claim : PaymentClaim)
  | securityDeliveryRight (right : String) (residentCanDemandSecurity : Evidence)
  | security (use : PaperUse)
  | depositedValuable (custody : ValuableDeposit)
  | other | unknown | disputed
  deriving Repr

def DispositionTarget.source : DispositionTarget → String
  | .payment _ => moneyId
  | .securityDeliveryRight .. => deliveryId
  | .security _ => paperId
  | .depositedValuable _ => valuablesId
  | _ => dispositionId

def DispositionTarget.covered (f : DispositionTarget) (scope : DispositionScope) : Guard :=
  match f with
  | .payment c => if c.right == scope.asset.asset then c.isRight
    else gap moneyId "Der Zahlungsanspruch und das Geschäft betreffen dasselbe Recht"
  | .securityDeliveryRight right qualified =>
    if right == scope.asset.asset then
      fact deliveryId "Die betreute Person kann aus genau diesem Recht die Leistung eines Wertpapiers verlangen" qualified
    else gap deliveryId "Das Lieferungsrecht und das Geschäft betreffen denselben Vermögensgegenstand"
  | .security p =>
    if DispositionScope.samePosition scope.asset p.security.subject then p.security.inScope paperId
    else gap paperId "Die Einordnung als Wertpapier betrifft den konkret bezeichneten Gegenstand"
  | .depositedValuable v =>
    if DispositionScope.samePosition scope.asset v.subject then v.complied
    else gap valuablesId "Der Nachweis der gerichtlichen Hinterlegung betrifft denselben Wertgegenstand"
  | .other => .bottom
  | .unknown => gap dispositionId "Der vom Geschäft betroffene Anspruch oder Gegenstand ist qualifiziert"
  | .disputed => fact dispositionId "Die rechtliche Qualifikation des Anspruchs oder Gegenstands ist streitig" .disputed

structure PriorApproval where
  scope : ScopeRef
  commitment : String
  decidedForThisCommitment : CaseEvent := {}
  effectiveEarlierAtSameTime : Evidence := .unknown
  legalApprovalForThatCommitment : Evidence := .unknown
  commitmentRequiresExactlyThisPerformance : Evidence := .unknown
  deriving Repr

def PriorApproval.alreadyEffective (f : PriorApproval) (scope : DispositionScope) : Guard :=
  let src := previouslyApprovedId
  let m := scope.asset.matter
  if f.scope != scope.reference || f.commitment.isEmpty || f.commitment == scope.transaction.id then
    gap src "Der Beschluss ist der genau zur geprüften Verfügung führenden Verpflichtung zugeordnet"
  else
    let decision := Guard.all [
      (verifiedEvent f.decidedForThisCommitment).forSubject m.context m.office.order.court f.commitment src
        "Wirksamwerden der gerichtlichen Genehmigung genau des Verpflichtungsgeschäfts ist belegt" m.context.asOf,
      fact src "Die Entscheidung des Betreuungsgerichts genehmigt wirksam dieses Verpflichtungsgeschäft" f.legalApprovalForThatCommitment,
      fact src "Die Verfügung oder Annahme erfüllt die Verpflichtung genau im geprüften Umfang" f.commitmentRequiresExactlyThisPerformance,
      match verifiedAt f.decidedForThisCommitment, scope.time with
      | some approval, some disposition =>
        if approval == disposition then fact src "Rechtlich genügend frühere Genehmigung bei gemeinsamem Zeitwert" f.effectiveEarlierAtSameTime
        else .check "Die wirksame Genehmigung der Verpflichtung liegt bereits vor dem geprüften Vorgang" (approval < disposition)
      | _, _ => gap src "Reihenfolge der wirksamen Genehmigung und des zugeordneten Vorgangs ist festgestellt"]
    if decision.established then
      let recipient := f.decidedForThisCommitment.forRecipient m.office.order.holder src
      .all [decision, if recipient.established false then
        fact src "Die Angaben zum Empfänger und zur wirksamen gerichtlichen Erklärung nach § 1855 widersprechen sich" .disputed
      else recipient]
    else decision

inductive ApprovalHistory where
  | approved (decision : PriorApproval)
  | noneEstablished (completedInquiry : Evidence)
  | unknown | disputed
  deriving Repr

def ApprovalHistory.premise (f : ApprovalHistory) (scope : DispositionScope) : Guard :=
  match f with
  | .approved approval =>
    let claim := approval.alreadyEffective scope
    if claim.established then claim
    else fact previouslyApprovedId "Eine wirksame, schon vorher erteilte Genehmigung genau für die Verpflichtung ist festgestellt"
      (if claim.gaps.any (·.evidence == .disputed) then .disputed else .unknown)
  | .noneEstablished .yes => fact previouslyApprovedId "Eine hinreichende frühere Genehmigung genau der zugrunde liegenden Verpflichtung liegt vor" .no
  | .noneEstablished .disputed | .disputed => fact previouslyApprovedId "Eine einschlägige frühere Genehmigung ist streitig" .disputed
  | _ => gap previouslyApprovedId "Eine wirksame vorherige Genehmigung des Verpflichtungsgeschäfts ist geprüft"

structure ScopedRelief where
  origin : ReliefOrigin
  scope : ScopeRef
  effectiveForThisRestriction : Evidence := .unknown
  deriving Repr

def ScopedRelief.ground (f : ScopedRelief) : String :=
  match f.origin with
  | .statutory1859 => "§ 1859"
  | .smallEstate1860 => "§ 1860 Absatz 1"
  | .managementNecessity1860 => "§ 1860 Absatz 2"
  | .activeSecuritiesAccount1860 => "§ 1860 Absatz 3"

inductive DispositionRelief where
  | applicable (relief : ScopedRelief)
  | noneEstablished (completedInquiry : Evidence)
  | unknown | disputed
  deriving Repr

def DispositionRelief.premise (f : DispositionRelief) (scope : DispositionScope) (target : DispositionTarget) : Guard :=
  let label := "Die einschlägige betreuungsrechtliche Befreiung nach §§ 1859 und 1860 ist für dieses Geschäft geklärt"
  match scope.mode, target with
  | .disposition, .depositedValuable _ | .acceptance, .depositedValuable _ => .bottom
  | _, _ =>
    match f with
    | .applicable r =>
      if r.scope == scope.reference then
        fact exceptionsId ("Die Befreiung nach " ++ r.ground ++ " erfasst gerade diesen Vorgang")
          (if r.effectiveForThisRestriction == .no then .unknown else r.effectiveForThisRestriction)
      else gap exceptionsId label
    | .noneEstablished .yes => fact exceptionsId "Für genau dieses Geschäft liegt eine einschlägige betreuungsrechtliche Befreiung vor" .no
    | .noneEstablished .disputed | .disputed => fact exceptionsId label .disputed
    | _ => gap exceptionsId label

structure DispositionReview where
  scope : DispositionScope
  target : DispositionTarget
  approval : ApprovalHistory := .unknown
  relief : DispositionRelief := .unknown
  deriving Repr

def DispositionReview.base (f : DispositionReview) : Guard := .all [
  f.scope.covered dispositionId, f.scope.mode.base, f.target.covered f.scope]

structure ExceptionCheck where
  id : String
  source : String
  outcome : String
  guard : Guard

def DispositionReview.exceptions (f : DispositionReview) : List ExceptionCheck :=
  let scope := f.scope
  let special : List ExceptionCheck := match f.target with
    | .payment c =>
      let onRight := scope.mode.onRight
      [⟨"limit", smallId, "Der Zahlungsanspruch ist aufgrund der gesetzlichen Betragsgrenze genehmigungsfrei.", .all [onRight, c.smallExempt scope]⟩,
       ⟨"giro", giroId, "Die Verfügung über das Guthaben auf dem Girokonto ist nach § 1849 genehmigungsfrei.", .all [onRight, c.accountCredit.onCurrentAccount scope]⟩,
       ⟨"reserve", reserveId, "Die Verfügung über das Guthaben des einschlägigen Anlagekontos für Verfügungsgeld ist nach § 1849 genehmigungsfrei.",
        .all [onRight, c.accountCredit.openReserve scope,
          .deny (c.blockingInScope scope reserveId)]⟩,
       ⟨"benefit", useId, "Die Verfügung über den nicht rückausgenommenen Zahlungsanspruch auf eine Vermögensnutzung ist nach § 1849 genehmigungsfrei.", .all [onRight, c.benefitExempt scope]⟩,
       ⟨"incidental", incidentalId, "Die Verfügung über die bezeichnete Nebenleistung ist nach § 1849 genehmigungsfrei.",
         .all [onRight, fact incidentalId "Der Zahlungsanspruch lautet auf eine Nebenleistung" c.incidentalPayment]⟩]
    | .security paper =>
      [⟨"paper-benefit", paperUseId, "Die bezeichnete Wertpapierverfügung oder die zugeordnete Verpflichtung ist als Vermögensnutzung genehmigungsfrei.", paper.asBenefit⟩,
       ⟨"reregister", renameId, "Die Umschreibung oder die zugeordnete Verpflichtung ist für den Namen der betreuten Person genehmigungsfrei.", paper.asReregistration scope⟩]
    | _ => []
  special ++
    [⟨"approval-of-underlying", previouslyApprovedId, "Eine zusätzliche Genehmigung für die konkrete Erfüllungshandlung ist wegen der früheren Genehmigung entbehrlich.",
      .all [scope.mode.onRight, f.approval.premise scope]⟩,
     ⟨"personal-or-judicial-relief", exceptionsId, "Die konkret einschlägige gesetzliche oder gerichtliche Befreiung entbindet von der Genehmigungspflicht.",
       f.relief.premise scope f.target⟩]

def DispositionReview.approvalRequired (f : DispositionReview) : Guard :=
  let base := f.base
  if base.established then .all [base, .deny (.any (f.exceptions.map (·.guard)))] else base

def DispositionReview.exempt (f : DispositionReview) : Guard :=
  let base := f.base
  if base.established then .all [base, .any (f.exceptions.map (·.guard))] else base

def DispositionReview.findings (f : DispositionReview) : List (Branch String) :=
  let s := f.scope
  let emit := report "adult-care-transaction-approvals" s.transaction.id
  let src := f.target.source
  let sourceList := (if src == dispositionId then [dispositionId] else [dispositionId, src]) ++
    (match s.mode with | .acceptance => [acceptanceId] | .commitment => [commitmentId] | _ => [])
  let legalScope := match f.target with
    | .payment _ => [moneyExceptionsId]
    | .security _ => [paperExceptionsId] ++ (if s.mode == .commitment then [paperCommitmentId] else [])
    | _ => []
  [emit "covered" sourceList "Die Handlung fällt ihrem Gegenstand und ihrer rechtlichen Art nach unter § 1849." f.base s.time,
   emit "required" (sourceList ++ legalScope) "Nach Prüfung der Ausnahmen bedarf die konkrete Handlung der betreuungsgerichtlichen Genehmigung." f.approvalRequired s.time,
   emit "exempt" (exceptionsId :: legalScope) "Für die erfasste Handlung greift eine Ausnahme von der Genehmigungspflicht." f.exempt s.time] ++
  f.exceptions.map (fun result => emit result.id (result.source :: legalScope) result.outcome (.all [f.base, result.guard]) s.time) ++
  match f.target with
  | .payment claim =>
    let inScope := Guard.all [f.base, s.mode.onRight]
    [emit "blocked-investment" [restrictedSmallId, smallId] "Die Sperre für den Anlageanspruch schließt die Befreiung aufgrund der Betragsgrenze aus."
      (.all [inScope, claim.smallTotal, claim.blocksSmallInvestment s]) s.time,
     emit "redemption" [redemptionId, smallId] "Der Anspruch aus Wertpapiereinlösung ist von der Befreiung aufgrund der Betragsgrenze ausgenommen."
      (.all [inScope, claim.smallTotal, claim.blocksSmallRedemption]) s.time,
     emit "blocked-capital-benefit" [restrictedUseId, useId] "Die Sperre einer Kapitalnutzung schließt die Befreiung als Vermögensnutzung aus."
      (.all [inScope, fact useId "Der Anspruch betrifft eine Vermögensnutzung" claim.benefitOfAssets, claim.blocksCapitalBenefit s]) s.time]
  | _ => []

theorem PaymentClaim.amountComparisonChecksTheEntireBound (p : PaymentClaim) (entireAmount : Nat) :
    ({p with totalClaimInCents := .found entireAmount} : PaymentClaim).smallTotal.established = true ↔ entireAmount ≤ 300000 := by
  by_cases h : entireAmount ≤ 300000 <;>
    simp [PaymentClaim.smallTotal, Datum.checked, Guard.established_iff, Guard.check, Guard.Holds, h]

namespace Examples

open AdultCareAppointment (Area)
open AdultCareDepositBlocking (CourtAct DepositVenue)

private def ctx : CaseRef := ⟨"AG W · XVII 17", "Ilja Amin", 91⟩
private def court := "Betreuungsgericht W"
private def caretaker := "Lia Novak"
private def area : Area := .ordinary "Vermögensangelegenheiten"
private def event (id actor recipient subject : String) (time : Tick) : CaseEvent :=
  ⟨ctx.docket, ctx.person, id, actor, recipient, subject, Event.known time, .yes⟩

private def asset (id : String) : AssetMatter :=
  let order : AdultCareAppointment.CourtOrder := {
    context := ctx, court := court, holder := caretaker, reference := "BESTELLUNG W17",
    issued := event "ERLASS W17" court "Akte" "BESTELLUNG W17" 15, appointsThisHolderInThisCase := .yes,
    notice := .ordinary (event "BEKANNTGABE W17" court caretaker "BESTELLUNG W17" 20) }
  let office : AdultCareAppointment.Scope.Facts := {
    order := order, assignments := [⟨area, .yes, .no⟩], completeAssignmentList := .yes,
    effectBasis := .ordinary ⟨{ ctx with asOf := 15 }, court, order.reference, order.issued.eventId, some 57, .yes⟩,
    stillOperativeInThisCase := .yes }
  ⟨⟨office, area, "Vorgang zu " ++ id, "", .yes⟩, id, .yes, .yes⟩

private def scope (position transaction : String) (mode : DispositionMode) : DispositionScope :=
  ⟨asset position, ⟨transaction, .planned .yes, .yes⟩, "gesamter ausgewiesener Teil", mode⟩

private def cashScope := scope "Forderung F1" "Abtretung F1" .disposition
private def payment (s : DispositionScope) (amount : Datum Nat) : PaymentClaim := {
  right := s.asset.asset, residentCanDemandPayment := .yes, totalClaimInCents := amount,
  accountCredit := .other, fromInvestment := .no, fromSecuritiesRedemption := .no,
  benefitOfAssets := .no, capitalBenefit := .no, incidentalPayment := .no,
  blocking := some ⟨s.reference, .no⟩ }

private def review (s : DispositionScope) (target : DispositionTarget) : DispositionReview :=
  ⟨s, target, .noneEstablished .yes, .noneEstablished .yes⟩

private def fixedAmount := payment cashScope (.found 300000)
private def exactThreshold := review cashScope (.payment fixedAmount)
private def largerClaim := review { cashScope with portion := "abgetretener Teilbetrag von 10 Euro" }
  (.payment { fixedAmount with totalClaimInCents := .found 300001 })
private def amountOpen := review cashScope (.payment { fixedAmount with totalClaimInCents := .unknown })
private def otherExactRight := review cashScope (.payment { fixedAmount with right := "Andere Forderung F18" })
private def commitmentToSmall := review { cashScope with mode := .commitment } (.payment fixedAmount)
private def acceptedMoney := review { cashScope with mode := .acceptance } (.payment fixedAmount)
private def staleReview :=
  let action : ActionOccurrence :=
    ⟨event "ABTRETUNG AM STICHTAG" caretaker "Dritter" cashScope.asset.matter.question 76, cashScope.transaction.id⟩
  review { cashScope with transaction := { cashScope.transaction with event := .performed action } } (.payment fixedAmount)
private def cashWithBlock := review cashScope (.payment { fixedAmount with
  fromInvestment := .yes, blocking := some ⟨cashScope.reference, .yes⟩ })
private def cashWithForeignBlock := review cashScope (.payment { fixedAmount with
  fromInvestment := .yes, blocking := some ⟨{ cashScope.reference with portion := "nicht geprüfter Teil" }, .yes⟩ })
private def receivedRedemption := review { cashScope with mode := .acceptance }
  (.payment { fixedAmount with fromSecuritiesRedemption := .yes })
private def ordinaryGiro : Account := ⟨"Girokonto A2", ctx.person, "Bank B", .current, .yes, .no⟩
private def savings : Account := ⟨"Anlagekonto R8", ctx.person, "Bank B", .investment, .yes, .yes⟩
private def large := payment cashScope (.found 950000)
private def giro := review cashScope (.payment { large with accountCredit := .current ordinaryGiro .yes })
private def notOwnersAccount :=
  let account := { ordinaryGiro with owner := "Betreuer als Kontoinhaber" }
  review cashScope (.payment { large with accountCredit := .current account .yes })
private def reserveFunds : Funds := {
  subject := cashScope.asset, requiredForResidentExpenses := .yes, placement := .account savings .yes,
  actualPlacementOfIdentifiedFunds := .yes }
private def disposalsReserve := review cashScope (.payment { large with accountCredit := .reserve reserveFunds .yes .yes })
private def recordedReserveIsBlocked := review cashScope (.payment { large with
  accountCredit := .reserve reserveFunds .yes .yes, blocking := some ⟨cashScope.reference, .yes⟩ })
private def rentBenefit := review cashScope (.payment { large with benefitOfAssets := .yes })
private def ordinaryInterest := review cashScope (.payment { large with benefitOfAssets := .yes, capitalBenefit := .yes })
private def blockedInterest := review cashScope (.payment { large with
  benefitOfAssets := .yes, capitalBenefit := .yes,
  fromInvestment := .yes, blocking := some ⟨cashScope.reference, .yes⟩ })
private def incidental := review cashScope (.payment { large with incidentalPayment := .yes })
private def delivery := review (scope "Depotguthaben auf Wertpapierlieferung D5" "Kündigung D5" .disposition)
  (.securityDeliveryRight "Depotguthaben auf Wertpapierlieferung D5" .yes)
private def other := review (scope "Lieferrecht Möbel" "Annahme Lieferung Möbel" .acceptance) .other

private def paperScope := scope "Urkunde W8" "Umschreibung W8" .disposition
private def paper : PaperUse := ⟨⟨paperScope.asset, .share, .yes, .unknown⟩, .no, .found ctx.person, .yes⟩
private def reregisterPaper := review paperScope (.security paper)
private def wrongName := review paperScope (.security { paper with renamedTo := .found "Dritte Person" })
private def commitmentToReregister := review { paperScope with mode := .commitment } (.security paper)
private def usingPaper := review paperScope (.security { paper with isUseOfAssets := .yes, qualifiesAsReregistration := .no })
private def paperInOrdinarySale := review paperScope (.security { paper with qualifiesAsReregistration := .no })
private def authorizedRelief := { paperInOrdinarySale with relief := .applicable ⟨.statutory1859, paperScope.reference, .yes⟩ }
private def reliefForAnotherTransaction := { authorizedRelief with relief := .applicable ⟨.statutory1859,
  { paperScope.reference with transaction := "Anderes Geschäft" }, .yes⟩ }

private def artScope := scope "Gemälde A7" "Veräußerung A7" .disposition
private def venue : DepositVenue := ⟨"Depotstelle M", "Fach A7", .depositOffice, .yes⟩
private def depositOrder : CourtAct := {
  kind := .depositValuables, question := artScope.asset.matter.question, asset := artScope.asset.asset, transaction := venue.locator,
  issued := event "BESCHLUSS A7" court caretaker artScope.asset.matter.question 55,
  effective := event "WIRKSAM A7" court caretaker artScope.asset.matter.question 61,
  forOrder := "BESCHLUSS A7", legallyEffectiveForThisAct := .yes }
private def deposit : ValuableDeposit := {
  subject := artScope.asset, venue := venue, qualifiesAsValuableObject := .yes,
  courtOrder := some depositOrder, deposited := event "HINTERLEGT A7" caretaker venue.office venue.locator 66,
  remainsAtSite := .yes }
private def deposited := review artScope (.depositedValuable deposit)
private def notDepositedHere := review artScope (.depositedValuable {deposit with remainsAtSite := .no})
private def protectedItemAndExemptHolder := {deposited with relief := .applicable ⟨.statutory1859, artScope.reference, .yes⟩}
private def prior : PriorApproval := ⟨cashScope.reference,"Verpflichtung V27",
  event "GENEHMIGUNG V27" court caretaker "Verpflichtung V27" 74,.unknown,.yes,.yes⟩
private def approvalOfCommitment := { review cashScope (.payment large) with approval := .approved prior }
private def sameTickApproval := { approvalOfCommitment with approval := .approved { prior with
  decidedForThisCommitment := { prior.decidedForThisCommitment with event := Event.known 91 } } }
private def pendingApproval := { approvalOfCommitment with approval := .approved { prior with
  decidedForThisCommitment := { prior.decidedForThisCommitment with event := ⟨.unknown, some 150⟩ } } }
private def approvalWrongRecipient := { approvalOfCommitment with approval := .approved { prior with
  decidedForThisCommitment := { prior.decidedForThisCommitment with recipient := "Dritter" } } }

private def yes (g : Guard) : Prop := g.established = true
private def no (g : Guard) : Prop := g.established false = true
private def openBy (g : Guard) : Prop := g.established = false ∧ g.established false = false
private instance (g : Guard) : Decidable (yes g) := inferInstanceAs (Decidable (g.established = true))
private instance (g : Guard) : Decidable (no g) := inferInstanceAs (Decidable (g.established false = true))
private instance (g : Guard) : Decidable (openBy g) := inferInstanceAs (Decidable (g.established = false ∧ g.established false = false))

theorem exact_amount_scope_and_legal_action_are_separate :
    yes exactThreshold.base ∧ yes exactThreshold.exempt ∧ no exactThreshold.approvalRequired ∧
    yes largerClaim.approvalRequired ∧ openBy amountOpen.approvalRequired ∧ openBy otherExactRight.base ∧
    yes commitmentToSmall.approvalRequired ∧ yes acceptedMoney.exempt ∧ openBy staleReview.approvalRequired := by decide

theorem back_exceptions_preserve_the_claim_portion_and_performance_scope :
    yes cashWithBlock.approvalRequired ∧ openBy cashWithForeignBlock.approvalRequired ∧
    yes receivedRedemption.approvalRequired ∧ yes ordinaryInterest.exempt ∧ yes blockedInterest.approvalRequired := by decide

theorem accounts_asset_benefits_and_incidental_claims_are_independent :
    yes giro.exempt ∧ yes notOwnersAccount.approvalRequired ∧ yes disposalsReserve.exempt ∧ yes recordedReserveIsBlocked.approvalRequired ∧
    yes rentBenefit.exempt ∧ yes incidental.exempt := by decide

theorem paper_delivery_use_and_name_change_are_distinct :
    yes delivery.approvalRequired ∧ yes usingPaper.exempt ∧ yes reregisterPaper.exempt ∧
    yes wrongName.approvalRequired ∧ yes commitmentToReregister.exempt ∧ no other.base := by decide

theorem custody_and_relief_do_not_replace_the_correct_subject :
    yes deposited.approvalRequired ∧ no notDepositedHere.base ∧ yes authorizedRelief.exempt ∧
    openBy reliefForAnotherTransaction.approvalRequired ∧ yes protectedItemAndExemptHolder.approvalRequired := by decide

theorem already_effective_approval_must_cover_the_underlying_commitment :
    yes approvalOfCommitment.exempt ∧ openBy sameTickApproval.exempt ∧
    openBy pendingApproval.exempt ∧ openBy approvalWrongRecipient.exempt ∧
    (approvalWrongRecipient.approval.premise cashScope).gaps.any (·.evidence == .disputed) = true := by decide

private def row (id description : String) (f : DispositionReview) : PackageCase :=
  ⟨"GENEHMIGUNG-1849-" ++ id, description, f.findings, some ctx.asOf, [], []⟩

def cases : List PackageCase := [
  row "PAYMENT-LIMIT-EXACT" "Der gesamte Anspruch aus dem abgetretenen Recht beträgt genau 3000 Euro. Sämtliche einschlägigen Rückausnahmen wurden ausgeschlossen." exactThreshold,
  row "PAYMENT-ABOVE-LIMIT-PARTIAL" "Vom Gesamtanspruch über 3000,01 Euro werden nur 10 Euro abgetreten." largerClaim,
  row "PAYMENT-AMOUNT-UNKNOWN" "Die Höhe des gesamten Anspruchs ist offen." amountOpen,
  row "OTHER-MONEY-RIGHT" "Die Unterlagen zum Anspruch betreffen ein anderes Recht als die konkrete Verfügung." otherExactRight,
  row "COMMITMENT-TO-ASSIGN-SMALL" "Der Betreuer verpflichtet sich zur Abtretung einer Forderung von 3000 Euro." commitmentToSmall,
  row "ACCEPTING-ORDINARY-PAYMENT" "Der Betreuer nimmt die geschuldete Zahlung zu einem gewöhnlichen Zahlungsanspruch von 3000 Euro an." acceptedMoney,
  row "REVIEW-DOES-NOT-COVER-EXECUTION-TIME" "Ein Vollzug früherer Zeit ist erfasst. Der geprüfte Vermögens- und Amtsbefund gilt für einen anderen Zeitpunkt." staleReview,
  row "SMALL-BLOCKED-INVESTMENT-CLAIM" "Die Sperrvereinbarung erfasst den genau geprüften Teil einer Anlagerückforderung von 3000 Euro." cashWithBlock,
  row "SMALL-INVESTMENT-WITH-OTHER-BLOCK" "Die beigefügte Sperrprüfung gilt für einen anderen Teil der Anlageforderung." cashWithForeignBlock,
  row "ACCEPTING-SECURITY-REDEMPTION" "Der Anspruch von 3000 Euro entsteht durch Einlösung eines Wertpapiers. Die Leistung wird entgegengenommen." receivedRedemption,
  row "GIRO-CREDIT-ABOVE-LIMIT" "Der Betreuer verfügt über 9500 Euro auf dem Girokonto der betreuten Person." giro,
  row "UNRELATED-GIRO-ACCOUNT" "Das zugeordnete Konto ist ein vom Betreuer auf seinen eigenen Namen geführtes Konto." notOwnersAccount,
  row "OPEN-RESERVE-CREDIT-ABOVE-LIMIT" "Das gesonderte Zinskonto für Verfügungsgeld wurde vom Betreuer ohne Sperrvereinbarung eröffnet und ist unversperrt." disposalsReserve,
  row "RESERVE-IS-NOW-BLOCKED" "Für genau den geprüften Guthabenteil auf dem Zinskonto ist eine Sperrvereinbarung wirksam festgestellt." recordedReserveIsBlocked,
  row "ASSET-BENEFIT-RENT" "Der Zahlungsanspruch ist als Ertrag aus dem Vermögen belegt." rentBenefit,
  row "UNRESTRICTED-INTEREST" "Die Zinsforderung ist eine Vermögensnutzung. Eine Sperrvereinbarung erfasst sie ausdrücklich nicht." ordinaryInterest,
  row "BLOCKED-CAPITAL-BENEFIT" "Die konkret betrachtete Zinsforderung als Kapitalnutzung ist wirksam gesperrt." blockedInterest,
  row "INCIDENTAL-PAYMENT" "Die zugeordnete Geldleistung stellt nach der Fallprüfung eine Nebenleistung dar." incidental,
  row "RIGHT-TO-DELIVERY" "Der Betreuer kündigt den Depotvertrag und verfügt damit über das Recht der betreuten Person auf Auslieferung der Wertpapiere." delivery,
  row "ORDINARY-DELIVERY-ACCEPTANCE" "Der Betreuer nimmt die Lieferung eines Möbelstücks an." other,
  row "RENAMING-TO-RESIDENT" "Das Papier wird auf den Namen der betreuten Person umgeschrieben." reregisterPaper,
  row "RENAMING-TO-ANOTHER-PERSON" "Die belegte Umschreibung geht auf den Namen einer dritten Person." wrongName,
  row "COMMITMENT-TO-RENAME-TO-RESIDENT" "Der Betreuer verpflichtet sich zu einer Umschreibung zugunsten der betreuten Person." commitmentToReregister,
  row "SECURITY-USE" "Der geprüfte Ertragsschein wird zur belegten Nutzung des Wertpapiervermögens eingelöst." usingPaper,
  row "SECURITY-SOLD" "Der Betreuer veräußert ein Wertpapier ohne eine einschlägige Befreiung." paperInOrdinarySale,
  row "SAME-GUARDIAN-RELIEF" "Die gesetzliche Befreiung ist für den Betreuer und genau diese Wertpapierveräußerung festgestellt." authorizedRelief,
  row "GUARDIAN-RELIEF-WRONG-TRANSACTION" "Die beigefügte Befreiung bezieht sich auf ein anderes Geschäft." reliefForAnotherTransaction,
  row "DEPOSITED-VALUABLE-SALE" "Ein auf Anordnung des Betreuungsgerichts hinterlegtes Gemälde soll veräußert werden." deposited,
  row "VALUABLE-NO-LONGER-DEPOSITED" "Das ehemals hinterlegte Gemälde befindet sich nachweislich nicht mehr in der Hinterlegung." notDepositedHere,
  row "DEPOSITED-VALUABLE-REQUIRES-APPROVAL-DESPITE-HOLDER-STATUS" "Der Betreuer beruft sich auf eine gesetzliche Befreiung bei Verfügung über ein nach § 1844 hinterlegtes Gemälde." protectedItemAndExemptHolder,
  row "SAME-COMMITMENT-APPROVED-BEFORE" "Die verpflichtende Grundlage dieser konkreten Abtretung ist bereits mit wirksamem Beschluss genehmigt worden." approvalOfCommitment,
  row "ORDER-AND-DISPOSITION-SAME-TIME" "Die wirksame Genehmigung der Verpflichtung und die Abtretung haben denselben Zeitwert. Ihre Reihenfolge ist offen." sameTickApproval,
  row "EFFECT-OF-PRIOR-APPROVAL-UNCONFIRMED" "Im Beleg steht ein Datum. Ob der Beschluss wirksam wurde, ist ungeklärt." pendingApproval,
  row "APPROVAL-ADDRESS-DISPUTED" "Die Wirksamkeit des Beschlusses ist behauptet. In der relevanten Erklärung steht eine dritte Person als Empfänger." approvalWrongRecipient]

end Examples

def package : Package := ⟨"adult-care-transaction-approvals", "Verfügungen, Verpflichtungen und Leistungsannahme nach § 1849 BGB", Examples.cases⟩

end GermanLegalLean.BGB.AdultCareTransactionApprovals
