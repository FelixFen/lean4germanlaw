import GermanLegalLean.Statutes.BGB.AdultCareTransactionApprovals

namespace GermanLegalLean.BGB.AdultCareOtherTransactions

open AdultCareAppointment (Area CaseEvent CaseRef)
open AdultCareDutiesAndWishes (Matter)
open AdultCareTransactionApprovals (ReviewedTransaction fact gap same report)
open AdultCareLiquidityAndCustody (Account)
open Obligations (Datum)
open KinshipAndParentage (Event)

abbrev otherDealsId := "bgb.1854.1.approval-of-other-care-transactions"
abbrev assetsId := "bgb.1854.1.1.commitment-to-dispose-of-entire-estate"
abbrev loanId := "bgb.1854.1.2.borrow-on-residents-credit"
abbrev overdraftId := "bgb.1854.1.2.qualifying-current-account-overdraft-exception"
abbrev bearerId := "bgb.1854.1.3.issue-bearer-debt-security"
abbrev endorsableId := "bgb.1854.1.3.incur-liability-under-bill-or-endorsable-instrument"
abbrev debtId := "bgb.1854.1.4.assumption-of-anothers-liability"
abbrev suretyId := "bgb.1854.1.5.give-surety"
abbrev disputeId := "bgb.1854.1.6.settlement-or-arbitration-agreement"
abbrev lowValueId := "bgb.1854.1.6.exception-for-monetarily-valued-dispute-up-to-6000-euro"
abbrev courtProposalId := "bgb.1854.1.6.exception-for-matching-documented-court-proposal"
abbrev collateralEffectId := "bgb.1854.1.7.release-or-reduce-residents-collateral"
abbrev collateralPromiseId := "bgb.1854.1.7.commitment-to-release-or-reduce-residents-collateral"
abbrev giftId := "bgb.1854.1.8.gift-or-gratuitous-benefit"
abbrev appropriateGiftId := "bgb.1854.1.8.exception-for-gift-appropriate-to-living-circumstances"
abbrev customaryGiftId := "bgb.1854.1.8.exception-for-customary-occasional-gift"

structure OtherDealRef where
  context : CaseRef
  appointment : String
  transaction : String
  deriving BEq, Repr

def OtherDealRef.of (m : Matter) (t : ReviewedTransaction) : OtherDealRef :=
  ⟨m.context, m.office.order.reference, t.id⟩

structure OverdraftReview where
  reference : OtherDealRef
  account : Account
  loanIsTheArrangedLimitForThisAccount : Evidence := .unknown
  holdsDisposalMoneyUnder1839Abs1 : Evidence := .unknown
  deriving Repr

inductive CreditRoute where
  | overdraft (assessment : OverdraftReview)
  | separateCredit | unknown | disputed
  deriving Repr

def CreditRoute.exception (f : CreditRoute) (m : Matter) (t : ReviewedTransaction) : Guard :=
  match f with
  | .overdraft o =>
    if o.reference != OtherDealRef.of m t then gap overdraftId "Die Überziehungsmöglichkeit gehört zum genau betrachteten Geschäft"
    else .all [o.account.currentFor m.context.person overdraftId,
      fact overdraftId "Die konkret betrachtete Kreditaufnahme gehört zur eingeräumten Überziehungsmöglichkeit für genau dieses Girokonto"
        o.loanIsTheArrangedLimitForThisAccount,
      fact overdraftId "Das Girokonto ist für das dort nach § 1839 Absatz 1 bereitzuhaltende Verfügungsgeld bestimmt"
        o.holdsDisposalMoneyUnder1839Abs1]
  | .separateCredit => .bottom
  | .unknown => gap overdraftId "Einräumung oder Nutzung einer einschlägigen Überziehungsmöglichkeit ist geklärt"
  | .disputed => fact overdraftId "Einordnung als einschlägige Überziehungsmöglichkeit ist streitig" .disputed

inductive CostlyPaperKind where
  | billOfExchange | otherTransferByEndorsement (transferableByEndorsement : Evidence)
  deriving Repr

def CostlyPaperKind.qualifies (p : CostlyPaperKind) : Guard :=
  match p with
  | .billOfExchange => .top
  | .otherTransferByEndorsement x => fact endorsableId "Das andere Papier ist durch Indossament übertragbar" x

inductive DebtAssumptionReading where
  | wording | explanatoryMaterials
  deriving Repr

structure DebtAssumption where
  wasThirdPartysDebt : Evidence := .unknown
  transactionAimsToAssumeIt : Evidence := .unknown
  rightToRecourseOrIndemnity : Evidence := .unknown
  deriving Repr

def DebtAssumption.inScope (f : DebtAssumption) (reading : DebtAssumptionReading) : Guard := .all [
  fact debtId "Die übernommene Verbindlichkeit ist ursprünglich die Schuld einer anderen Person" f.wasThirdPartysDebt,
  fact debtId "Das konkrete Rechtsgeschäft ist auf die Übernahme dieser Schuld gerichtet" f.transactionAimsToAssumeIt,
  match reading with
  | .wording => .assumed "Die Prüfung folgt hier dem Wortlaut der auf Übernahme gerichteten Rechtshandlung" true [debtId]
  | .explanatoryMaterials => .all [
    .assumed "Die Prüfung folgt der engeren in der Gesetzesbegründung dargestellten Schutzrichtung" true [debtId],
    fact debtId "Ein rechtlich erheblicher Rückgriffs- oder Befreiungsanspruch gegen den ursprünglichen Schuldner ist festgestellt"
      f.rightToRecourseOrIndemnity]]

inductive DisputeResolutionKind where
  | settlement | arbitrationAgreement | other | unknown | disputed
  deriving Repr

inductive ProposalForm where
  | written | recordedInCourtMinutes | informal | unknown | disputed
  deriving Repr

def ProposalForm.formal (f : ProposalForm) : Guard :=
  match f with
  | .written | .recordedInCourtMinutes => .top
  | .informal => .bottom
  | .unknown => gap courtProposalId "Schriftlicher oder gerichtlich protokollierter Vorschlag ist festgestellt"
  | .disputed => fact courtProposalId "Dokumentation des gerichtlichen Vergleichsvorschlags ist streitig" .disputed

structure CourtProposal where
  reference : OtherDealRef
  proposal : String
  form : ProposalForm
  issuedByCourt : Evidence := .unknown
  matchesThisSettlement : Evidence := .unknown
  deriving Repr

def CourtProposal.adequateFor (f : CourtProposal) (m : Matter) (t : ReviewedTransaction) : Guard :=
  if f.reference != OtherDealRef.of m t || f.proposal.isEmpty then
    gap courtProposalId "Der konkret bezeichnete gerichtliche Vorschlag ist demselben Vergleich zugeordnet"
  else .all [f.form.formal, fact courtProposalId "Der Vorschlag stammt vom Gericht" f.issuedByCourt,
    fact courtProposalId "Der konkrete Vergleich entspricht dem schriftlichen oder protokollierten gerichtlichen Vorschlag"
      f.matchesThisSettlement]

inductive ProposalCheck where
  | found (record : CourtProposal)
  | noneEstablished (completedInquiry : Evidence)
  | unknown | disputed
  deriving Repr

def ProposalCheck.exception (f : ProposalCheck) (m : Matter) (t : ReviewedTransaction) : Guard :=
  match f with
  | .found proposed => proposed.adequateFor m t
  | .noneEstablished .yes => fact courtProposalId "Der Vergleich entspricht einem schriftlichen oder protokollierten gerichtlichen Vorschlag" .no
  | .noneEstablished .disputed | .disputed => fact courtProposalId "Ein einschlägiger gerichtlich dokumentierter Vorschlag ist streitig" .disputed
  | _ => gap courtProposalId "Das Vorliegen eines einschlägigen gerichtlich dokumentierten Vergleichsvorschlags ist geprüft"

structure DisputeResolution where
  kind : DisputeResolutionKind
  subjectOfDispute : String
  coversExactlyThisDispute : Evidence := .unknown
  estimableInMoney : Evidence := .unknown
  disputeValueCents : Datum Nat := .unknown
  proposal : ProposalCheck := .unknown
  deriving Repr

def DisputeResolution.applies (f : DisputeResolution) : Guard := .all [
  .check "Gegenstand des Streites oder der Ungewissheit ist bezeichnet" !f.subjectOfDispute.isEmpty,
  fact disputeId "Die Vereinbarung betrifft den genau bezeichneten Streit oder die Ungewissheit" f.coversExactlyThisDispute,
  match f.kind with
  | .settlement | .arbitrationAgreement => .top
  | .other => .bottom
  | .unknown => gap disputeId "Vergleich oder eine auf ein Schiedsverfahren gerichtete Vereinbarung ist qualifiziert"
  | .disputed => fact disputeId "Rechtliche Einordnung der Vereinbarung ist streitig" .disputed]

def DisputeResolution.lowValue (f : DisputeResolution) : Guard := .all [
  fact lowValueId "Der Gegenstand des Streites oder der Ungewissheit ist in Geld schätzbar" f.estimableInMoney,
  f.disputeValueCents.checked "Wert des Gegenstandes des Streites oder der Ungewissheit" [lowValueId] fun cents =>
    .check "Der Wert des Gegenstandes beträgt höchstens 6000 Euro" (cents ≤ 600000)]

def DisputeResolution.agreesWithCourt (f : DisputeResolution) (m : Matter) (t : ReviewedTransaction) : Guard :=
  match f.kind with
  | .settlement => f.proposal.exception m t
  | .arbitrationAgreement | .other => .bottom
  | .unknown => gap courtProposalId "Die Vereinbarung ist als Vergleich eingeordnet"
  | .disputed => fact courtProposalId "Die Einordnung als Vergleich ist streitig" .disputed

inductive CollateralAction where
  | release | reduce | promiseRelease | promiseReduction
  deriving Repr

def CollateralAction.source : CollateralAction → String
  | .release | .reduce => collateralEffectId
  | .promiseRelease | .promiseReduction => collateralPromiseId

inductive GiftKind where
  | gift | gratuitousBenefit | other | unknown | disputed
  deriving Repr

def GiftKind.qualifies (f : GiftKind) : Guard :=
  match f with
  | .gift | .gratuitousBenefit => .top
  | .other => .bottom
  | .unknown => gap giftId "Die Zuwendung ist als Schenkung oder andere unentgeltliche Zuwendung eingeordnet"
  | .disputed => fact giftId "Unentgeltlichkeit der Zuwendung ist streitig" .disputed

structure GiftReview where
  kind : GiftKind
  linkedToThisTransaction : Evidence := .unknown
  appropriateToResidentsCircumstances : Evidence := .unknown
  customaryOccasionalGift : Evidence := .unknown
  deriving Repr

def GiftReview.applies (f : GiftReview) : Guard := .all [f.kind.qualifies,
  fact giftId "Die rechtlich eingeordnete Zuwendung betrifft genau dieses Geschäft" f.linkedToThisTransaction]

def GiftReview.appropriate (f : GiftReview) : Guard := fact appropriateGiftId
  "Die konkrete Zuwendung ist nach den Lebensverhältnissen dieser betreuten Person angemessen" f.appropriateToResidentsCircumstances

def GiftReview.customary (f : GiftReview) : Guard := fact customaryGiftId
  "Die konkrete Zuwendung ist als Gelegenheitsgeschenk üblich" f.customaryOccasionalGift

inductive DealAspect where
  | disposeOfWholeEstateCommitment (coversEstateAsWhole : Evidence)
  | borrow (onResidentsCredit : Evidence) (route : CreditRoute)
  | issueBearerDebtSecurity (qualifiesAsBearerIssue : Evidence)
  | undertakePaperLiability (kind : CostlyPaperKind) (liabilityBeingUndertaken : Evidence)
  | assumeDebt (assessment : DebtAssumption) (reading : DebtAssumptionReading)
  | giveSurety (qualifiesAsSurety : Evidence)
  | settleOrArbitrate (assessment : DisputeResolution)
  | impairCollateral (kind : CollateralAction) (securesResidentsClaim : Evidence) (concernsThisCollateral : Evidence)
  | grantGift (assessment : GiftReview)
  deriving Repr

def DealAspect.source : DealAspect → String
  | .disposeOfWholeEstateCommitment _ => assetsId
  | .borrow .. => loanId
  | .issueBearerDebtSecurity _ => bearerId
  | .undertakePaperLiability .. => endorsableId
  | .assumeDebt .. => debtId
  | .giveSurety _ => suretyId
  | .settleOrArbitrate _ => disputeId
  | .impairCollateral kind _ _ => kind.source
  | .grantGift _ => giftId

def DealAspect.base (f : DealAspect) : Guard :=
  match f with
  | .disposeOfWholeEstateCommitment whole => fact assetsId "Die betreute Person geht eine Verpflichtung zur Verfügung über ihr Vermögen im Ganzen ein" whole
  | .borrow credit _ => fact loanId "Der Betreuer nimmt Geld auf den Kredit der betreuten Person auf" credit
  | .issueBearerDebtSecurity bearer => fact bearerId "Die beabsichtigte oder ausgeführte Ausstellung betrifft eine Schuldverschreibung auf den Inhaber" bearer
  | .undertakePaperLiability kind liability => .all [kind.qualifies,
    fact endorsableId "Die betreute Person soll gerade die Verbindlichkeit aus diesem Papier eingehen" liability]
  | .assumeDebt assumption reading => assumption.inScope reading
  | .giveSurety surety => fact suretyId "Die rechtlich qualifizierte Verpflichtung ist eine Bürgschaft" surety
  | .settleOrArbitrate agreement => agreement.applies
  | .impairCollateral kind own exact => .all [fact kind.source "Die Sicherheit besteht für eine Forderung der betreuten Person" own,
    fact kind.source "Das Geschäft betrifft die konkret bezeichnete Aufhebung oder Minderung der Sicherheit oder die Verpflichtung dazu" exact]
  | .grantGift gift => gift.applies

def DealAspect.exceptions (a : DealAspect) (m : Matter) (t : ReviewedTransaction) : List (String × String × Guard) :=
  match a with
  | .borrow _ route => [(overdraftId, "Die eingeräumte Überziehungsmöglichkeit ist für das dem § 1839 Absatz 1 zugeordnete Girokonto von der Genehmigungspflicht befreit.", route.exception m t)]
  | .settleOrArbitrate f =>
    [(lowValueId, "Der in Geld schätzbare Streit oder die Ungewissheit überschreitet die Wertgrenze von 6000 Euro nicht.", f.lowValue),
     (courtProposalId, "Der Vergleich entspricht einem schriftlichen oder protokollierten gerichtlichen Vergleichsvorschlag.", f.agreesWithCourt m t)]
  | .grantGift f => [(appropriateGiftId, "Die Zuwendung ist nach den Lebensverhältnissen der betreuten Person angemessen.", f.appropriate),
    (customaryGiftId, "Die Zuwendung ist als Gelegenheitsgeschenk üblich.", f.customary)]
  | _ => []

def DealAspect.canBeRelievedBy1860 (a : DealAspect) : Bool :=
  match a with
  | .borrow .. | .issueBearerDebtSecurity .. | .undertakePaperLiability .. | .assumeDebt .. | .giveSurety .. => true
  | _ => false

structure OtherDealRelief where
  reference : OtherDealRef
  dutySource : String
  operativeUnder1860Abs2 : Evidence := .unknown
  deriving Repr

def OtherDealRelief.covers (f : OtherDealRelief) (a : DealAspect) (m : Matter) (t : ReviewedTransaction) : Guard :=
  if f.reference == OtherDealRef.of m t && f.dutySource == a.source then
    fact a.source "Die wirksame gerichtliche Befreiung nach § 1860 Absatz 2 erfasst dieses Geschäft und diesen Genehmigungstatbestand"
      f.operativeUnder1860Abs2
  else gap a.source "Die gerichtliche Befreiung ist auf das Geschäft und den Genehmigungstatbestand bezogen"

structure OtherDealReview where
  matter : Matter
  transaction : ReviewedTransaction
  aspects : List DealAspect
  relief : List OtherDealRelief := []
  classificationComplete : Evidence := .unknown
  reliefReviewComplete : Evidence := .unknown
  deriving Repr

def OtherDealReview.reliefFor (f : OtherDealReview) (a : DealAspect) : Guard :=
  if a.canBeRelievedBy1860 then .any (
    (f.relief.filter (fun r => r.dutySource == a.source)).map (·.covers a f.matter f.transaction) ++
    [fact a.source "Eine weitere wirksame gerichtliche Befreiung nach § 1860 Absatz 2 ist möglich"
      (match f.reliefReviewComplete with | .yes => .no | .disputed => .disputed | _ => .unknown)])
  else .bottom

def OtherDealReview.aspectRequirement (f : OtherDealReview) (a : DealAspect) : Guard :=
  let exceptions := a.exceptions f.matter f.transaction
  .all [a.base, .deny (.any (f.reliefFor a :: exceptions.map (·.2.2)))]

def OtherDealReview.approvalRequired (f : OtherDealReview) : Guard := .all [f.transaction.scoped f.matter otherDealsId,
  .any (f.aspects.map f.aspectRequirement ++ [fact otherDealsId "Ein weiterer Genehmigungstatbestand nach § 1854 kommt in Betracht"
    (match f.classificationComplete with | .yes => .no | .disputed => .disputed | _ => .unknown)])]

def OtherDealReview.findings (f : OtherDealReview) : List (Branch String) :=
  let emit := report "adult-care-other-transactions" f.transaction.id
  let timing := f.transaction.event.timeFor f.matter
  let scope := f.transaction.scoped f.matter otherDealsId
  [emit "required" [otherDealsId] "Das konkret bezeichnete Geschäft bedarf nach § 1854 der Genehmigung des Betreuungsgerichts." f.approvalRequired timing] ++
  f.aspects.flatMap (fun a =>
    [emit a.source [a.source] "Die Genehmigungspflicht folgt für das Geschäft aus diesem Tatbestand." (.all [scope, f.aspectRequirement a]) timing] ++
    ((a.exceptions f.matter f.transaction).map fun (src, description, g) =>
      emit src [src, a.source] description (.all [scope, a.base, g]) timing) ++
    (if a.canBeRelievedBy1860 then [emit ("relief-" ++ a.source) [a.source]
      "Die gerichtliche Befreiung nach § 1860 Absatz 2 erfasst diesen Genehmigungstatbestand."
      (.all [scope, a.base, f.reliefFor a]) timing] else []))

namespace Examples

private def ctx : CaseRef := ⟨"AG P · XVII 605", "Isabel Sanz", 95⟩
private def court := "Betreuungsgericht P"
private def caretaker := "Yun Scholz"
private def area : Area := .ordinary "Vermögensangelegenheiten"
private def event (id actor recipient subject : String) (time : Tick) : CaseEvent :=
  ⟨ctx.docket, ctx.person, id, actor, recipient, subject, Event.known time, .yes⟩
private def matter (question : String) : Matter :=
  let order : AdultCareAppointment.CourtOrder := {
    context := ctx, court := court, holder := caretaker, reference := "BESTELLUNG P605",
    issued := event "ERLASS P605" court "Akte" "BESTELLUNG P605" 10, appointsThisHolderInThisCase := .yes,
    notice := .ordinary (event "BEKANNTGABE P605" court caretaker "BESTELLUNG P605" 15) }
  let office : AdultCareAppointment.Scope.Facts := {
    order := order, assignments := [⟨area, .yes, .no⟩], completeAssignmentList := .yes,
    effectBasis := .ordinary ⟨{ ctx with asOf := 10 }, court, order.reference, order.issued.eventId, some 50, .yes⟩,
    stillOperativeInThisCase := .yes }
  ⟨office, area, question, "", .yes⟩
private def planned (id : String) (aspects : List DealAspect) : OtherDealReview :=
  ⟨matter id, ⟨id, .planned .yes, .yes⟩, aspects, [], .yes, .yes⟩
private def entire := planned "Verpflichtung gesamtes Vermögen" [.disposeOfWholeEstateCommitment .yes]
private def someAssets := { entire with aspects := [.disposeOfWholeEstateCommitment .no] }
private def onlyLoan := planned "Allgemeiner Verbraucherkredit K5" [.borrow .yes .separateCredit]
private def account : Account := ⟨"Girokonto P31", ctx.person, "Bank P", .current, .yes, .no⟩
private def overdraft : OverdraftReview := ⟨OtherDealRef.of onlyLoan.matter onlyLoan.transaction, account, .yes, .yes⟩
private def creditForGiro := {onlyLoan with aspects := [.borrow .yes (.overdraft overdraft)]}
private def creditForForeignAccount := {onlyLoan with aspects := [.borrow .yes (.overdraft { overdraft with
  account := {account with owner := "Fremde Kontoinhaberin"} })]}
private def overdraftForOtherTransaction := {onlyLoan with aspects := [.borrow .yes (.overdraft { overdraft with
  reference := {overdraft.reference with transaction := "Kreditzusage S11"} })]}
private def loanRelieved := {onlyLoan with relief := [⟨overdraft.reference,loanId,.yes⟩]}
private def overbroadRelief := { entire with relief := [⟨OtherDealRef.of entire.matter entire.transaction,assetsId,.yes⟩] }
private def bearer := planned "Ausstellung Inhaberschuldverschreibung W1" [.issueBearerDebtSecurity .yes]
private def bill := planned "Verbindlichkeit aus Wechsel W2" [.undertakePaperLiability .billOfExchange .yes]
private def endorsed := planned "Verbindlichkeit aus indossablem Papier W3" [.undertakePaperLiability (.otherTransferByEndorsement .yes) .yes]
private def nonEndorsable := planned "Verbindlichkeit aus nicht indossablem Papier W4" [.undertakePaperLiability (.otherTransferByEndorsement .no) .yes]
private def recourse : DebtAssumption := ⟨.yes,.yes,.yes⟩
private def debt := planned "Schuldübernahme mit Rückgriff" [.assumeDebt recourse .explanatoryMaterials]
private def mereIncidentalLiability := planned "Gesetzliche Haftung als Nebenfolge" [.assumeDebt {recourse with transactionAimsToAssumeIt := .no} .wording]
private def withoutRecourseWording := planned "Schuldübernahme ohne Rückgriff" [.assumeDebt {recourse with rightToRecourseOrIndemnity := .no} .wording]
private def withoutRecourseMaterials := {withoutRecourseWording with aspects := [.assumeDebt {recourse with rightToRecourseOrIndemnity := .no} .explanatoryMaterials]}
private def surety := planned "Schriftliche Bürgschaft B5" [.giveSurety .yes]
private def doubtfulSurety := {surety with aspects := [.giveSurety .unknown]}
private def compromise : DisputeResolution := ⟨.settlement, "Streit um Anspruch A6", .yes, .yes, .found 600000, .noneEstablished .yes⟩
private def atThreshold := planned "Vergleich V61" [.settleOrArbitrate compromise]
private def largerDispute := { atThreshold with aspects := [.settleOrArbitrate {compromise with disputeValueCents := .found 600001}] }
private def courtProposal : CourtProposal := ⟨OtherDealRef.of atThreshold.matter atThreshold.transaction, "Vorschlag AV1", .recordedInCourtMinutes, .yes,.yes⟩
private def settledByProposal := {atThreshold with aspects := [.settleOrArbitrate { compromise with
  disputeValueCents := .found 760000, proposal := .found courtProposal }]}
private def settlementProposalUnknown := {atThreshold with aspects := [.settleOrArbitrate { compromise with
  disputeValueCents := .found 760000, proposal := .found {courtProposal with reference := {courtProposal.reference with transaction := "Anderer Vergleich"}} }]}
private def largeArbitration := {atThreshold with aspects := [.settleOrArbitrate { compromise with
  kind := .arbitrationAgreement, disputeValueCents := .found 760000, proposal := .found courtProposal }]}
private def smallArbitration := {atThreshold with aspects := [.settleOrArbitrate {compromise with kind := .arbitrationAgreement}]}
private def unassessableArbitration := {atThreshold with aspects := [.settleOrArbitrate { compromise with
  kind := .arbitrationAgreement, estimableInMoney := .no, disputeValueCents := .unknown }]}
private def releaseSecurity := planned "Aufgabe bestehender Sicherheit" [.impairCollateral .release .yes .yes]
private def reduceSecurity := planned "Minderung bestehender Sicherheit" [.impairCollateral .reduce .yes .yes]
private def promiseRelease := planned "Verpflichtung zur Aufgabe der Sicherheit" [.impairCollateral .promiseRelease .yes .yes]
private def promiseReduction := planned "Verpflichtung zur Reduzierung der Sicherheit" [.impairCollateral .promiseReduction .yes .yes]
private def securityOfOther := { releaseSecurity with aspects := [.impairCollateral .release .no .yes] }
private def baselineGift : GiftReview := ⟨.gift,.yes,.no,.no⟩
private def ordinaryGift := planned "Schenkung G74" [.grantGift baselineGift]
private def appropriateGift := { ordinaryGift with aspects := [.grantGift {baselineGift with appropriateToResidentsCircumstances := .yes}] }
private def usualGift := { ordinaryGift with aspects := [.grantGift {baselineGift with customaryOccasionalGift := .yes}] }
private def giftUnknown := { ordinaryGift with aspects := [.grantGift {baselineGift with appropriateToResidentsCircumstances := .unknown}] }
private def gratuitousBenefit := { ordinaryGift with aspects := [.grantGift {baselineGift with kind := .gratuitousBenefit}] }
private def debtAndGift := { appropriateGift with aspects := [.assumeDebt recourse .wording,
  .grantGift { baselineGift with appropriateToResidentsCircumstances := .yes }] }
private def missingClassification := {ordinaryGift with aspects := [], classificationComplete := .unknown}

private def yes (g : Guard) : Prop := g.established = true
private def no (g : Guard) : Prop := g.established false = true
private def openBy (g : Guard) : Prop := g.established = false ∧ g.established false = false
private instance (g : Guard) : Decidable (yes g) := inferInstanceAs (Decidable (g.established = true))
private instance (g : Guard) : Decidable (no g) := inferInstanceAs (Decidable (g.established false = true))
private instance (g : Guard) : Decidable (openBy g) := inferInstanceAs (Decidable (g.established = false ∧ g.established false = false))

theorem whole_estate_and_limited_overdraft_relief_have_distinct_scopes :
  yes entire.approvalRequired ∧ no someAssets.approvalRequired ∧ yes onlyLoan.approvalRequired ∧
  no creditForGiro.approvalRequired ∧ yes creditForForeignAccount.approvalRequired ∧
  openBy overdraftForOtherTransaction.approvalRequired ∧ no loanRelieved.approvalRequired ∧ yes overbroadRelief.approvalRequired := by decide

theorem issuer_obligations_and_surety_are_each_reviewed :
  yes bearer.approvalRequired ∧ yes bill.approvalRequired ∧ yes endorsed.approvalRequired ∧
  no nonEndorsable.approvalRequired ∧ yes surety.approvalRequired ∧ openBy doubtfulSurety.approvalRequired := by decide

theorem debt_readings_and_gift_exceptions_do_not_erase_other_grounds :
  yes debt.approvalRequired ∧ no mereIncidentalLiability.approvalRequired ∧ yes withoutRecourseWording.approvalRequired ∧
  no withoutRecourseMaterials.approvalRequired ∧ yes ordinaryGift.approvalRequired ∧ yes gratuitousBenefit.approvalRequired ∧
  no appropriateGift.approvalRequired ∧ no usualGift.approvalRequired ∧ openBy giftUnknown.approvalRequired ∧
  yes debtAndGift.approvalRequired ∧ openBy missingClassification.approvalRequired := by decide

theorem dispute_exception_applies_to_the_value_of_the_subject_and_to_same_proposal :
  no atThreshold.approvalRequired ∧ yes largerDispute.approvalRequired ∧ no settledByProposal.approvalRequired ∧
  openBy settlementProposalUnknown.approvalRequired ∧ yes largeArbitration.approvalRequired ∧
  no smallArbitration.approvalRequired ∧ yes unassessableArbitration.approvalRequired := by decide

theorem disabling_security_and_promising_it_require_the_residents_claim :
  yes releaseSecurity.approvalRequired ∧ yes reduceSecurity.approvalRequired ∧ yes promiseRelease.approvalRequired ∧
  yes promiseReduction.approvalRequired ∧ no securityOfOther.approvalRequired := by decide

private def row (id description : String) (f : OtherDealReview) : PackageCase :=
  ⟨"SONSTIGES-GESCHAEFT-" ++ id,description,f.findings,some ctx.asOf,[],[]⟩

def cases : List PackageCase := [
  row "WHOLE-ESTATE" "Das Geschäft verpflichtet die betreute Person zur Verfügung über ihr Vermögen im Ganzen." entire,
  row "SOME-ASSETS" "Das Geschäft verpflichtet zur Verfügung über einzelne Vermögensstücke." someAssets,
  row "CREDIT" "Der Betreuer nimmt einen eigenen Kredit für die betreute Person auf." onlyLoan,
  row "OVERDRAFT" "Der Kredit betrifft genau die eingeräumte Überziehungsmöglichkeit für das Verfügungsgeld auf dem Girokonto der betreuten Person." creditForGiro,
  row "OTHER-PERSONS-GIRO" "Die Überziehungsmöglichkeit betrifft das Konto einer anderen Person." creditForForeignAccount,
  row "OVERDRAFT-OF-ANOTHER-DEAL" "Die vorgelegte Vereinbarung über die Kontoüberziehung wurde für ein anderes Geschäft geprüft." overdraftForOtherTransaction,
  row "CREDIT-RELIEF" "Die wirksame gerichtliche Befreiung umfasst diese konkrete Kreditaufnahme." loanRelieved,
  row "RELIEF-CANNOT-COVER-WHOLE-ESTATE" "Der Betreuer verweist für eine Verpflichtung über das Vermögen im Ganzen auf § 1860 Absatz 2." overbroadRelief,
  row "BEARER-SECURITY" "Der Betreuer stellt eine Schuldverschreibung auf den Inhaber aus." bearer,
  row "BILL-OF-EXCHANGE" "Der Betreuer geht eine Verbindlichkeit aus einem Wechsel ein." bill,
  row "OTHER-ENDORSABLE-PAPER" "Die Verbindlichkeit rührt aus einem durch Indossament übertragbaren Papier her." endorsed,
  row "NOT-ENDORSABLE" "Das andere Papier kann ausdrücklich nicht durch Indossament übertragen werden." nonEndorsable,
  row "ASSUME-DEBT-WITH-RECOURSE" "Das Geschäft dient der Übernahme einer fremden Schuld mit einem im Innenverhältnis belegten Rückgriff." debt,
  row "INCIDENTAL-LIABILITY" "Die Haftung tritt lediglich als gesetzliche Folge eines anderen Geschäfts ein. Das Geschäft ist nicht auf Übernahme der Schuld gerichtet." mereIncidentalLiability,
  row "NO-RECOURSE-WORDING" "Bei unverändertem Sachverhalt wird die gezielte Übernahme ohne Rückgriff anhand der wörtlichen Lesart geprüft." withoutRecourseWording,
  row "NO-RECOURSE-MATERIALS" "Bei unverändertem Sachverhalt wird die gezielte Übernahme ohne Rückgriff anhand der engeren Gesetzesbegründung geprüft." withoutRecourseMaterials,
  row "SURETY" "Der Betreuer übernimmt für die betreute Person eine Bürgschaft." surety,
  row "SURETY-QUALIFICATION-OPEN" "Ob die Verpflichtung eine Bürgschaft ist, ist ungeklärt." doubtfulSurety,
  row "DISPUTE-AT-VALUE-LIMIT" "Der in Geld schätzbare Streit betrifft genau 6000 Euro. Der Vergleich selbst sagt einen niedrigeren Betrag zu." atThreshold,
  row "DISPUTE-ABOVE-LIMIT" "Der Vergleich betrifft einen Streit mit einem Gegenstandswert von 6000,01 Euro. Es gibt keinen einschlägigen gerichtlichen Vorschlag." largerDispute,
  row "MATCHING-COURT-PROPOSAL" "Der Vergleich betrifft mehr als 6000 Euro und entspricht genau dem protokollierten gerichtlichen Vorschlag." settledByProposal,
  row "COURT-PROPOSAL-FOR-OTHER-DEAL" "Der Vorschlag stammt vom Gericht und ist dokumentiert. Er gehört zu einem anderen Vergleich." settlementProposalUnknown,
  row "ARBITRATION-ABOVE-LIMIT" "Die Vereinbarung betrifft ein Schiedsverfahren für einen Streit von 7600 Euro." largeArbitration,
  row "ARBITRATION-WITHIN-LIMIT" "Die Vereinbarung betrifft ein Schiedsverfahren für einen schätzbaren Streit von 6000 Euro." smallArbitration,
  row "ARBITRATION-NONMONETARY" "Der dem Schiedsverfahren unterstellte Streit ist nach rechtlicher Prüfung in Geld nicht schätzbar." unassessableArbitration,
  row "RELEASE-SECURITY" "Eine Sicherheit für eine Forderung der betreuten Person wird aufgehoben." releaseSecurity,
  row "REDUCE-SECURITY" "Eine Sicherheit für eine Forderung der betreuten Person wird verringert." reduceSecurity,
  row "PROMISE-RELEASE-SECURITY" "Der Betreuer begründet die Verpflichtung zur Aufhebung einer Sicherheit für die betreute Person." promiseRelease,
  row "PROMISE-REDUCE-SECURITY" "Der Betreuer begründet eine Verpflichtung zur Minderung der Sicherheit für die betreute Person." promiseReduction,
  row "SECURITY-OTHERS-CLAIM" "Die Sicherheit besteht für eine Forderung einer anderen Person." securityOfOther,
  row "GIFT" "Die Schenkung ist nach den Lebensverhältnissen unangemessen und als Gelegenheitsgeschenk unüblich." ordinaryGift,
  row "OTHER-GRATUITOUS-BENEFIT" "Die konkret bezeichnete Leistung ist eine andere unentgeltliche Zuwendung. Die Ausnahmen sind geprüft und greifen nicht." gratuitousBenefit,
  row "GIFT-APPROPRIATE" "Die einmalige Schenkung ist nach den Lebensverhältnissen der betreuten Person angemessen." appropriateGift,
  row "CUSTOMARY-OCCASIONAL-GIFT" "Die konkret bezeichnete Schenkung ist als Gelegenheitsgeschenk üblich." usualGift,
  row "GIFT-APPROPRIATENESS-OPEN" "Ein übliches Gelegenheitsgeschenk ist ausgeschlossen. Die Angemessenheit der Zuwendung bleibt offen." giftUnknown,
  row "APPROPRIATE-GIFT-ALONGSIDE-DEBT-ASSUMPTION" "Das Geschäft ist zugleich auf eine Schuldübernahme gerichtet. Die Ausnahme für die angemessene Zuwendung betrifft den getrennten Schenkungstatbestand." debtAndGift,
  row "CLASSIFICATION-INCOMPLETE" "Die Genehmigungstatbestände konnten noch nicht vollständig beurteilt werden." missingClassification]

end Examples

def package : Package := ⟨"adult-care-other-transactions", "Sonstige genehmigungspflichtige Rechtsgeschäfte nach § 1854 BGB", Examples.cases⟩

end GermanLegalLean.BGB.AdultCareOtherTransactions
