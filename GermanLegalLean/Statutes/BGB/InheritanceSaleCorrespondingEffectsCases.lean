import GermanLegalLean.Statutes.BGB.InheritanceSaleCorrespondingEffects
import GermanLegalLean.Statutes.BGB.InheritanceSaleCorrespondingBenefitAndLiabilityCases

namespace GermanLegalLean.BGB.InheritanceSaleCorrespondingEffects.Cases

open PerformanceBreach (Occurrence)
open InheritanceSaleAgreement (Agreement)
open InheritanceSaleAgreement.Examples (estate sale happening reviewed)
open InheritanceSaleAnalogies (Assessment GiftPerformanceForm)
open InheritanceSaleInternalAccounts
open InheritanceSaleCreditorProtection
open InheritanceSaleDelivery (Money)
open AvoidanceGrounds (Moment)

private def originalResale : Assessment :=
  let title := InheritanceSaleAgreement.Title.acquiredUnderEarlierAgreement
    (happening "Tatsächlich belegter früherer Vertragserwerb W7" 220) "Erwerbsurkunde W7" .yes
  let a := { sale with deed := "Weiterverkauf W11", title := title }
  ⟨reviewed a,.sameNotarialStandard,.yes⟩

private def resale : Basis := ⟨originalResale, []⟩

private def formMissing : Basis :=
  ⟨{ originalResale with transfer.form := .onlyPrivateWriting }, []⟩

private def earlierTitleMissing : Basis :=
  let q := originalResale
  let earlier := InheritanceSaleAgreement.Title.acquiredUnderEarlierAgreement
    (happening "Tatsächliche Abwicklung des vorausgehenden Geschäfts" 220) "Erwerbsurkunde W7" .unknown
  ⟨{ q with transfer.contract.title := earlier }, []⟩

private def date (day : Std.Time.Day.Ordinal) : Moment := ⟨Std.Time.PlainDate.ofYearMonthDayClip 2026 12 day,0⟩
private def on (day : Std.Time.Day.Ordinal) : Tick := (date day).tick?.getD 0
private def laterGift : Agreement :=
  { sale with
    deed := "Nachlassschenkung G11"
    kind := .gift
    estate := { estate with fallAt := on 1, asOf := on 12 }
    agreedAt := happening "Privates Schenkungsversprechen G11" (on 4)
    opening := happening "Belegter Erbfall N11" (on 1) }

private def curedForm : GiftPerformanceForm :=
  let a := laterGift
  let ref : GiftAgreementAndForm.GiftRef := ⟨a.deed,a.seller,a.buyer,a.estate.estate⟩
  let reviewed : GiftAgreementAndForm.Review := ⟨ref,date 12,.yes⟩
  let promise : GiftAgreementAndForm.GiftPromise := ⟨ref,"Vertragserklärung G11",
    "Genau den vollständigen bezeichneten Nachlass erfüllen",.giftPromise,.occurred (date 4),.yes,.yes⟩
  let form : GiftAgreementAndForm.PromiseForm := ⟨ref,promise.declaration,.occurred (date 4),.yes,
    {jointNotarialRecording := .no,judicialSettlement := .no}⟩
  let performance : GiftAgreementAndForm.ActualGiftPerformance :=
    ⟨ref,promise.declaration,promise.promisedPerformance,.occurred (date 6),.yes⟩
  ⟨a.key,reviewed,promise,form,performance,happening "Tatsächlich vollzogene Schenkung G11" (on 6),.yes⟩

private def gift : Basis :=
  let v : Assessment := ⟨⟨laterGift,.onlyPrivateWriting⟩,.performedGift curedForm,.yes⟩
  let target := (Basis.mk v []).key
  let links : List Question := [.internalDebt,.useAndBurden,.lossRisk,.expenses,.externalDebt,
    .liabilityExtent,.inventory,.notice,.inspection]
  ⟨v,links.map (fun q => ⟨target,q,"Festgestellte Anknüpfung der entsprechenden Anwendung an die vollzogene Schenkung G11",.yes⟩)⟩

private def giftWithoutTiming : Basis := { gift with correspondingTiming := [] }

private def giftWithoutInventoryTiming : Basis :=
  { gift with correspondingTiming := gift.correspondingTiming.filter (fun e => e.question != .inventory) }

private def account (b : Basis) : DebtKey :=
  ⟨b.key.agreement,"Darlehensforderung W88","Nachlassgläubigerin Ines Stein",
    "Genau der zugeordnete Hauptforderungsrest","EUR"⟩

private def payment (b : Basis) (when : Tick) : AppliedPayment :=
  ⟨account b,b.key.agreement.seller,(account b).creditor,happening "Nachgewiesene Tilgung W88" when,
    ⟨30000,"EUR"⟩,.yes⟩

private def ledger (b : Basis) (when : Tick) : DebtLedger :=
  let e := b.context.review.contract.estate
  let k := account b
  let debt : EstateLiabilities.Debt := ⟨k.claimId,e.estate,k.sale.seller,k.creditor,.decedent,.yes⟩
  ⟨k,debt,e.fallAt,⟨100000,"EUR"⟩,.yes,[payment b when],e.asOf,.yes⟩

private def internal (b : Basis) (when : Tick) : InteriorDebt :=
  ⟨ledger b when,.absenceEstablished (account b) .yes,.statutoryAfterReview .yes,account b,.generalDebt .yes⟩

private def excludedInternally (b : Basis) (when : Tick) : InteriorDebt :=
  { internal b when with agreed := .expresslySeller "Fortdauernde alleinige vertragliche Innenlast W88" .yes }

private def payable (b : Basis) (when : Tick) : CreditorClaim :=
  ⟨ledger b when,(account b).creditor,b.context.review.contract.estate.asOf,.yes⟩

private def protection (b : Basis) (when : Tick) : CreditorProtection :=
  let c := payable b when
  let k := account b
  ⟨c,some ⟨k,c.measuredAt,.yes⟩,some (excludedInternally b when),
    some ⟨k,"Vereinbarter Ausschluss der Erwerberhaftung gegenüber Ines Stein",.exclusion,.yes⟩⟩

private def beforeTransfer : CreditorProtection :=
  { protection gift (on 5) with claim.measuredAt := on 5 }

private def borrowedCreditor : CreditorProtection :=
  { protection resale 284 with claim.claimant := "Gläubiger eines anderen Nachlasses" }

private def misboundAntecedent : CreditorProtection :=
  { protection resale 284 with claim.account.debt.obligor := "Nur ursprüngliche Erbin eines anderen Erwerbs" }

private def loanInterest : Flow :=
  ⟨resale.key.agreement,"Zinsen der konkreten Schuld",235,335,.interestOnEstateDebt (account resale).claimId,.yes,
    some (account resale)⟩

private def earlyUse (b : Basis) (start stop : Tick) : Flow :=
  ⟨b.key.agreement,"Vermietungsertrag aus dem bezeichneten Grundstück",start,stop,.benefit,.yes,none⟩

private def laterBurden (b : Basis) (start stop : Tick) : Flow :=
  ⟨b.key.agreement,"Grundstückslast aus dem späten Zeitraum",start,stop,.ordinaryBurden,.yes,none⟩

private def estateLevy : Flow :=
  ⟨resale.key.agreement,"Durchgängige Erbschaftsabgabe",333,382,.estateLevy "Konkret zugeordneter Abgabenabschnitt",.yes,none⟩

private def loanWithInterest : InteriorDebt := { internal resale 284 with affectedPosition := .periodicCharge loanInterest }

private def loss (b : Basis) (event : Occurrence) : RiskEvent :=
  ⟨⟨b.key.agreement,"Konkretes Nachlassboot N11","Alle im Vertrag übertragenen Anteile"⟩,event,
    .destruction,.yes,.yes,.yes⟩

private def internalGift : InteriorDebt := { internal gift (on 5) with sellerAnswers := .unknown }
private def lateRisk := loss gift (happening "Zufälliger Untergang N11 am Folgetag" (on 7))
private def earlyRisk := loss gift (happening "Zufälliger Untergang N11 vor Heilung" (on 5))
private def substitutedRisk := loss gift (happening gift.key.eventId (on 7))

private def necessaryOutlay (b : Basis) (when : Tick) : Outlay :=
  ⟨b.key.agreement,"Aufwand an der bezeichneten Nachlassanlage",.yes,b.key.agreement.seller,
    happening "Individuell belegte Aufwendung A78" when,⟨10000,"EUR"⟩,.yes,.necessary .yes⟩

private def otherOutlay (b : Basis) (when ascertained : Tick) : Outlay :=
  let x := necessaryOutlay b when
  { x with kind := .other ⟨x.key,ascertained,⟨4000,"EUR"⟩,.yes⟩ }

private def trust (b : Basis) (v : ExtentReview) : ExtentEvidence :=
  ⟨b.key,v.creditor.account.key,v.creditor.measuredAt,.yes⟩

private def limited (b : Basis) (paidAt : Tick) : ExtentReview :=
  let c := payable b paidAt
  let k := account b
  ⟨c,.notUnrestrictedAfterReview k .yes,some ⟨k,c.measuredAt,"Wirksame Begrenzung auf den Nachlass",.yes⟩,
    some ⟨b.key.agreement,b.key.agreement.buyer,"Konkreter Anspruch aus der Weiterveräußerung W95",
      "Genauer Ausschnitt des Vertragsanspruchs",.yes⟩⟩

private def unrestricted (b : Basis) (paidAt began : Tick) : ExtentReview :=
  let c := payable b paidAt
  ⟨c,.unrestricted (account b) "Rechtlich belegter Ablauf einer Inventarfrist"
      (happening "Eigenständiger Eintritt unbeschränkter Haftung W96" began) .yes,none,none⟩

private def court := "Nachlassgericht Friedberg"

private def inventory (b : Basis) (prepared : Tick) : InventoryEffect :=
  let a := b.context.review.contract
  let e := a.estate
  let caseFile : EstateInterimAdministration.Estate := ⟨e.id,e.description,e.decedent,e.estate,e.fallAt,e.asOf,.yes,.yes⟩
  let k := account b
  let scope : EstateInventory.Matter :=
    ⟨caseFile,⟨a.seller,.yes⟩,⟨court,.yes⟩,"Vollständiger im Vertrag erfasster Nachlass",.undetermined,.yes⟩
  let liability : EstateInventory.Inventory.Item := ⟨k.claimId,.liability,.yes,.unknown,.unknown,.unknown⟩
  let asset : EstateInventory.Inventory.Item := ⟨"Konkretes Nachlassgrundstück",.asset,.yes,.yes,.yes,.yes⟩
  let book : EstateInventory.Inventory.Book :=
    ⟨"Vollständiges Nachlassinventar W95",e.estate,scope.share,e.fallAt,[liability,asset],.yes,.yes⟩
  ⟨k,.seller,a.seller,scope,book,happening "Wirksame Errichtung des erfassten Inventars W95" prepared,
    ⟨a.key,book.id,book.share,.yes⟩,.yes,.no⟩

private def notice (b : Basis) (arrived : Tick) : Notice :=
  let a := b.key.agreement
  ⟨a,.buyer,a.buyer,court,a.buyer,a.deed,happening "Wirksamer Gerichtseingang der Erwerberanzeige G21" arrived,.yes,.yes⟩

private def notify (b : Basis) (when arrived : Tick) : NotificationReview :=
  ⟨⟨b.key.agreement,court,.yes⟩,payable b when,none,some (notice b arrived)⟩

private def prompt (b : Basis) (n : Notice) : PromptReceipt :=
  ⟨b.key,n.court,n.delivery.name,n.delivery.atTime,.yes⟩

private def inspectNotice (b : Basis) (arrived atTime : Tick) : Inspection :=
  ⟨⟨b.key.agreement,court,.yes⟩,notice b arrived,"Einsicht beantragende Leoni Wendt",
    happening "Konkret geprüftes Einsichtsersuchen W82" atTime,.yes⟩

private def useBeforeResaleTransferorAcquired : Flow := earlyUse resale 171 197

private def qualifiedEarlierUse : IndependentPriorPeriod :=
  let f := useBeforeResaleTransferorAcquired
  ⟨resale.key,f.position,f.startAt,f.firstExcluded,f.debtLink,resale.key.agreement.seller,.sellerUse,
    "Eigenständige frühere Zuweisung gerade dieses Nutzungszeitraums im damaligen Vertrag",.yes⟩

private def inventoryBeforeResaleTransferorAcquired : InventoryEffect := inventory resale 188

private def qualifiedEarlierInventory : EarlierInventoryCapacity :=
  let i := inventoryBeforeResaleTransferorAcquired
  ⟨resale.key,i.account,i.book.id,i.identifiedPreparer,i.completed.atTime,
    "Eigenständig belegte frühere Rechtsstellung zur konkreten Inventaraufnahme",.yes⟩

private def differentlyRecordedNotice : NotificationReview :=
  let actual := notice resale 379
  { notify resale 284 379 with buyerNotice := some { actual with identifiedBuyer := "Andere Person laut tatsächlicher Akte" } }

private def paymentReusesEarlierAcquisition : CreditorProtection :=
  let c := protection resale 284
  let replaced := {payment resale 284 with payment.name := "Tatsächlich belegter früherer Vertragserwerb W7"}
  { c with claim.account.payments := [replaced] }

private def noticeReusesEarlierAcquisition : NotificationReview :=
  let c := notify resale 284 379
  { c with buyerNotice := c.buyerNotice.map (fun p =>
      { p with delivery.name := "Tatsächlich belegter früherer Vertragserwerb W7" }) }

private def unrelatedEarlierInterest : Flow :=
  { loanInterest with position := "Zinsperiode vor dem eigenen Vorerwerb",startAt := 169,firstExcluded := 199 }

private def earlierPeriodicDebt : InteriorDebt :=
  { internal resale 284 with affectedPosition := .periodicCharge unrelatedEarlierInterest }

private def qualifiedEarlierInterest : IndependentPriorPeriod :=
  let f := unrelatedEarlierInterest
  ⟨resale.key,f.position,f.startAt,f.firstExcluded,f.debtLink,resale.key.agreement.seller,.sellerBurden,
    "Gesonderte zeitgebundene Übernahme dieser früheren Zinslast",.yes⟩

private def protectionAgainstEarlierPeriodicDebt : CreditorProtection :=
  { protection resale 284 with internalDebt := some earlierPeriodicDebt }

private def supports (findings : List (Branch String)) (id : String) : Bool :=
  findings.any (fun f => f.id == id && f.guard.established)

private def timeFor (findings : List (Branch String)) (id : String) : Option Tick :=
  (findings.find? (·.id == id)).bind (·.eventAt)

set_option maxHeartbeats 95000000
set_option maxRecDepth 24000

theorem actual_resale_executes_creditor_liability_without_a_fictional_direct_sale :
    (resale.creditorAmount (protection resale 284) == some ⟨70000,"EUR"⟩) = true ∧
      (resale.context.review.valid).established false = true ∧
      (formMissing.creditorAmount (protection formMissing 284) == none) = true ∧
      (earlierTitleMissing.creditorAmount (protection earlierTitleMissing 284) == none) = true ∧
      (resale.creditorAmount borrowedCreditor == none) = true ∧
      (resale.creditorAmount misboundAntecedent == none) = true := by decide +kernel

theorem accounting_and_the_external_obligation_remain_distinct :
    (resale.internalPerformance (internal resale 284)).established = true ∧
      (resale.sellerReimbursement (internal resale 284) (payment resale 284)).established = true ∧
      (resale.internalPerformance (excludedInternally resale 284)).established false = true ∧
      supports (resale.creditorFindings (protection resale 284)) "2385-external-liability-despite-proved-nonassumption-internally" = true ∧
      supports (resale.creditorFindings (protection resale 284)) "2385-private-limitation-cannot-bind-this-estate-creditor" = true ∧
      (resale.internalPerformance loanWithInterest).established false = true := by decide +kernel

theorem gift_has_effect_once_healed_and_the_specific_attachment_must_be_proved :
    (gift.creditorAmount (protection gift (on 5)) == some ⟨70000,"EUR"⟩) = true ∧
      (gift.creditorAmount beforeTransfer == none) = true ∧
      (giftWithoutTiming.creditorAmount (protection giftWithoutTiming (on 5)) == none) = true ∧
      (gift.internalPerformance internalGift).established = true ∧
      (gift.sellerReimbursement internalGift (payment gift (on 5))).established = true := by decide +kernel

theorem established_timing_and_specific_objects_drive_use_risk_and_expenses :
    supports (gift.periodicFindings (earlyUse gift (on 4) (on 6))) "2385-transferor-keeps-pre-effect-use" = true ∧
      supports (gift.periodicFindings (laterBurden gift (on 6) (on 8))) "2385-recipient-bears-the-specific-later-burden" = true ∧
      supports (resale.periodicFindings estateLevy) "2385-recipient-bears-the-specific-estate-levy-or-extraordinary-burden" = true ∧
      (gift.accidentalLoss lateRisk).established = true ∧
      (gift.accidentalLoss earlyRisk).established false = true ∧
      (gift.accidentalLoss substitutedRisk).gaps.any (·.evidence == .disputed) = true ∧
      (gift.expenseAmount (otherOutlay gift (on 5) (on 6)) == some ⟨4000,"EUR"⟩) = true ∧
      (gift.expenseAmount (otherOutlay gift (on 5) (on 4)) == none) = true := by decide +kernel

theorem temporal_reach_inventory_notice_and_inspection_have_separate_evidence :
    supports (resale.extentFindings (unrestricted resale 284 267)) "2385-recipient-unrestricted-in-the-proved-transferor-extent" = true ∧
      supports (resale.extentFindings (unrestricted resale 284 401)) "2385-recipient-unrestricted-in-the-proved-transferor-extent" = false ∧
      supports (gift.extentFindings (limited gift (on 5))) "2385-recipients-purchase-derived-right-counts-in-the-limited-estate" = false ∧
      supports (gift.extentFindings (limited gift (on 5)) (some (trust gift (limited gift (on 5)))))
        "2385-recipients-purchase-derived-right-counts-in-the-limited-estate" = true ∧
      (gift.inventoryEffect (inventory gift (on 3)) (payable gift (on 5))).established = true ∧
      (giftWithoutInventoryTiming.inventoryEffect (inventory gift (on 3)) (payable gift (on 5))).established = false ∧
      (gift.noticeSubstitution (notify gift (on 5) (on 5))).established false = true ∧
      (gift.noticeSubstitution (notify gift (on 5) (on 7))).established = true ∧
      (gift.inspectionAllowed (inspectNotice gift (on 7) (on 9))).established = true ∧
      timeFor (gift.noticeFindings (notify gift (on 5) (on 7)) (some (notice gift (on 7),prompt gift (notice gift (on 7)))))
        "2385-the-exact-notice-was-delivered-without-culpable-delay" = some (on 7) := by decide +kernel

theorem earlier_separate_capacity_is_bound_to_the_exact_period_and_inventory :
    supports (resale.periodicFindings useBeforeResaleTransferorAcquired) "2385-transferor-keeps-pre-effect-use" = false ∧
    supports (resale.periodicFindings useBeforeResaleTransferorAcquired (some qualifiedEarlierUse))
      "2385-transferor-keeps-pre-effect-use" = true ∧
    (resale.inventoryEffect inventoryBeforeResaleTransferorAcquired (payable resale 284)).established = false ∧
    (resale.inventoryEffect inventoryBeforeResaleTransferorAcquired (payable resale 284)
      (some qualifiedEarlierInventory)).established = true ∧
    (resale.inventoryEffect inventoryBeforeResaleTransferorAcquired (payable resale 284)
      (some {qualifiedEarlierInventory with inventoryId := "Anderes Inventar"})).established = false := by decide +kernel

theorem positive_receipt_is_not_interchangeable_with_differently_reported_contents :
    (resale.noticeSubstitution differentlyRecordedNotice).established false = true ∧
    (resale.promptNotice differentlyRecordedNotice (notice resale 379)
      (prompt resale (notice resale 379))).gaps.any (·.evidence == .disputed) = true := by decide +kernel

theorem independent_later_payment_and_notice_must_not_reuse_the_prior_acquisition_event :
    (resale.creditorLiability paymentReusesEarlierAcquisition).gaps.any (·.evidence == .disputed) = true ∧
    (resale.noticeSubstitution noticeReusesEarlierAcquisition).gaps.any (·.evidence == .disputed) = true := by decide +kernel

theorem a_prior_period_cannot_decide_the_same_statutory_internal_debt_through_an_unchecked_route :
    supports (resale.periodicFindings unrelatedEarlierInterest) "2385-transferor-bears-pre-effect-ordinary-burden" = false ∧
    (resale.internalPerformance earlierPeriodicDebt).established false = false ∧
    supports (resale.creditorFindings protectionAgainstEarlierPeriodicDebt)
      "2385-external-liability-despite-proved-nonassumption-internally" = false ∧
    supports (resale.creditorFindings protectionAgainstEarlierPeriodicDebt)
      "2385-corresponding-external-liability-for-the-exact-estate-debt" = true ∧
    supports (resale.creditorFindings protectionAgainstEarlierPeriodicDebt (some qualifiedEarlierInterest))
      "2385-external-liability-despite-proved-nonassumption-internally" = true := by decide +kernel

private def row (b : Basis) (id description : String) (findings : List (Branch String)) : PackageCase :=
  let a := b.context.review.contract
  ⟨"ISCO-" ++ id,description,findings,some a.estate.asOf,(findings.flatMap (·.guard.premises)).eraseDups,
    ["Die entsprechende Vertragsfolge wird getrennt von der gewöhnlichen § 2371-Prüfung betrachtet. Bei der Schenkung sind Wirksamkeitszeitpunkt und seine Anknüpfung für die beurteilte Folge getrennt geprüft."]⟩

def cases : List PackageCase :=
  let surveyed := notify gift (on 5) (on 7)
  let early := notice gift (on 7)
  [row resale "EXACT-RESALE-OUTSTANDING-CREDITOR" "Der Nachlass wurde vorher wirksam vertraglich erworben und weiterverkauft. Die genau zugeordnete Ausgangsforderung über 1.000 Euro ist teilweise erfüllt. Interne Freistellung und Außenhaftung betreffen dieselbe Forderung."
    (resale.creditorFindings (protection resale 284)),
   row formMissing "PRIVATE-WRITING-DOES-NOT-TRIGGER-LIABILITY" "Der Weiterverkauf bleibt privatschriftlich. Die zugeordnete positive Nachlassforderung trägt daher noch keine Außenhaftung des Erwerbers."
     (formMissing.creditorFindings (protection formMissing 284)),
   row earlierTitleMissing "PRIOR-ACQUISITION-OPEN" "Vorvertrag und tatsächliche Abwicklung sind benannt. Der durch ihn vermittelte konkrete frühere Erwerb ist offen."
     (earlierTitleMissing.creditorFindings (protection earlierTitleMissing 284)),
   row resale "DIFFERENT-CREDITOR" "Die geltend machende Person ist Gläubigerin einer anderen Forderung."
     (resale.creditorFindings borrowedCreditor),
   row resale "DIFFERENT-ALLEGED-PREVIOUS-OBLIGOR" "Die angebotene Nachlassakte bindet die Verbindlichkeit an eine andere als die für diese Veräußerung geprüfte bisherige Person."
     (resale.creditorFindings misboundAntecedent),
   row resale "OWN-TRANSFERORS-EARLIER-EXACT-PAYMENT" "Die Veräußererin hat vor dem Weiterverkauf die festgestellte konkrete Nachlassforderung um 300 Euro getilgt. Die gewöhnliche Innenzuordnung greift."
     (resale.internalFindings (internal resale 284) (some (payment resale 284))),
   row resale "INTEREST-PERIOD-BEFORE-RESALE" "Die Zinsforderung fällt vollständig in die Zeit vor dem Weiterverkauf und bleibt gerade auf der Verkäuferseite. Die getrennt geprüfte Innenlast wird ausgewiesen."
     (resale.periodicFindings loanInterest ++ resale.internalFindings loanWithInterest),
   row resale "SPECIAL-LEVY-SPANNING-THE-TRANSFER" "Eine konkret zugeordnete Erbschaftsabgabe umfasst einheitlich eine Zeit vor und nach dem wirksamen Weiterverkauf."
     (resale.periodicFindings estateLevy),
   row gift "GIFT-CURED-BEFORE-ACTUAL-EVALUATION" "Beim bewirkten formheilenden Vollzug ist die zeitliche Anknüpfung dieser Außenhaftung im Fall eigenständig bestätigt. Der konkrete Forderungsrest und die Innenpflicht werden getrennt geprüft."
     (gift.creditorFindings (protection gift (on 5)) ++ gift.internalFindings internalGift (some (payment gift (on 5)))),
   row gift "GIFT-HAS-NO-LIABILITY-PRIOR-TO-HEALING" "Die konkrete Außenforderung wird mit einem Zeitpunkt zwischen Versprechen und formheilender Bewirkung beurteilt."
     (gift.creditorFindings beforeTransfer),
   row giftWithoutTiming "FORM-EXISTS-ATTACHMENT-UNKNOWN" "Die formheilend vollzogene Schenkung ist belegt. Die zeitliche Anknüpfung dieser entsprechenden Außenhaftung bleibt im Fall offen."
     (giftWithoutTiming.creditorFindings (protection giftWithoutTiming (on 5))),
   row gift "PRIOR-USE-AND-LATER-BURDEN" "Die Nutzung zwischen Versprechen und tatsächlichem Vollzug verbleibt beim Veräußerer. Eine spätere konkret zugeordnete Last trifft die Erwerberperson."
     (gift.periodicFindings (earlyUse gift (on 4) (on 6)) ++ gift.periodicFindings (laterBurden gift (on 6) (on 8))),
   row gift "ACCIDENTAL-LOSS-AFTER-HEALING" "Zufälliger Untergang des in der wirksamen Übertragung genau bezeichneten Nachlassgegenstands nach dem formheilenden Vollzug."
     [gift.riskFinding lateRisk],
   row gift "ACCIDENTAL-LOSS-BEFORE-HEALING" "Zufälliger Untergang des bezeichneten Nachlassgegenstands zwischen Schenkungsversprechen und dem Zeitpunkt des angenommenen formheilenden Vollzugs. Der für den späteren Vollzug beurteilte Gefahrübergang erfasst dieses Ereignis nicht."
     [gift.riskFinding earlyRisk],
   row gift "LOSS-ALIASES-THE-TRANSFER" "Der belegte Schaden soll dieselbe Ereigniskennung wie der formheilende Vollzug tragen, aber unabhängig eingetreten sein."
     [gift.riskFinding substitutedRisk],
   row gift "NECESSARY-EXPENSE" "Eine vor Wirksamkeit tatsächlich geleistete und im Fall notwendige Verwendung wird im festgestellten Umfang berücksichtigt."
     [gift.expenseFinding (necessaryOutlay gift (on 5))],
   row gift "OTHER-EXPENSE-WITH-EFFECTIVE-VALUATION" "Ein weiterer Aufwand des Veräußerers wird durch die tatsächlich belegte Wertsteigerung am Wirksamkeitsereignis begrenzt."
     [gift.expenseFinding (otherOutlay gift (on 5) (on 6))],
   row gift "OTHER-EXPENSE-VALUED-AT-PRIOR-PROMISE" "Die Werterhöhung ist nur zum Zeitpunkt des früheren Versprechens bewertet. Der entscheidende Wert zum späteren Wirksamkeitsereignis liegt nicht vor."
     [gift.expenseFinding (otherOutlay gift (on 5) (on 4))],
   row resale "UNRESTRICTED-LIABILITY-ALREADY-EXISTS-AT-EFFECT" "Die vorher wirksam eingetretene unbeschränkte Haftung wirkt im konkret belegten Forderungsausschnitt fort."
     (resale.extentFindings (unrestricted resale 284 267)),
   row resale "UNRESTRICTED-LIABILITY-ARISES-ONLY-LATER" "Der einzige angegebene Haftungsgrund ist erst nach der Veräußerung eingetreten. Für den früheren Zeitpunkt bleibt die Haftungsweite offen."
     (resale.extentFindings (unrestricted resale 284 401)),
   row gift "LIMITED-LIABILITY-AND-PARTICULAR-CONTRACT-RIGHT" "Die für das Wirksamkeitsereignis bestätigte Haftungsbegrenzung lässt den eindeutig zugeordneten Erwerberanspruch für diesen Zweck zum Nachlass zählen."
     (gift.extentFindings (limited gift (on 5)) (some (trust gift (limited gift (on 5))))),
   row gift "LIMITED-LIABILITY-TIME-UNCONFIRMED" "Die konkret bezeichnete frühere Haftungsweite ist noch nicht dem Wirksamkeitsereignis zugeordnet."
     (gift.extentFindings (limited gift (on 5))),
   row gift "INVENTORY-DOES-NOT-IMPLY-HEIR-STATUS" "Die für den richtigen Umfang und die beurteilte Vertragsrolle nachgewiesene Inventarerrichtung begünstigt die andere beschränkt haftende Partei."
     [gift.inventoryFinding (inventory gift (on 3)) (payable gift (on 5))],
   row gift "REGISTERED-INVENTORY-BELONGS-TO-ANOTHER-PERSON" "Die vorgelegte Inventarakte benennt eine andere Inventarperson als die insoweit beurteilte Partei."
     [gift.inventoryFinding { inventory gift (on 3) with scope.heir.heir := "Andere Inventarperson" } (payable gift (on 5))],
   row giftWithoutInventoryTiming "EXACT-INVENTORY-BUT-ANALOGY-TIMING-OPEN" "Das Inventar ist erfasst und die bisherige Außenhaftung wird geprüft. Die gesonderte zeitliche Anwendbarkeit der entsprechenden Inventarwirkung bleibt offen."
     [giftWithoutInventoryTiming.inventoryFinding (inventory gift (on 3)) (payable gift (on 5))],
   row gift "COURT-RECEIPT-AND-INTEREST" "Die Erwerberanzeige geht genau beim zuständigen Gericht nach Wirksamkeit zu, ihre Unverzüglichkeit ist für den maßgeblichen Vorgang belegt. Die spätere Antragstellerin hat ein glaubhaft gemachtes rechtliches Interesse."
     (gift.noticeFindings surveyed (some (early,prompt gift early)) ++
       [gift.inspectionFinding (inspectNotice gift (on 7) (on 9))]),
   row gift "ATTEMPTED-NOTICE-BEFORE-THE-FORM-CURES" "Die Anzeige geht zwischen privatem Schenkungsversprechen und dem maßgeblichen Vollzug zu."
     (gift.noticeFindings (notify gift (on 5) (on 5))),
   row gift "INCORRECT-PROBATE-COURT" "Die Erwerberanzeige und das darauf bezogene Einsichtsersuchen betreffen ein anderes als das zuständige Gericht."
     (gift.noticeFindings { surveyed with buyerNotice := some { early with court := "Anderes Gericht" } } ++
       [gift.inspectionFinding { inspectNotice gift (on 7) (on 9) with lodged.court := "Anderes Gericht" }]),
   row resale "PERIOD-BEFORE-TRANSFEROR-ACQUIRED"
     "Die frühere Nutzung betrifft einen Zeitraum, der vor dem eigenen Erwerb des Veräußerers vollständig abgeschlossen war. Ein eigener Rechtsgrund für diesen früheren Zeitraum bleibt offen."
     (resale.periodicFindings useBeforeResaleTransferorAcquired),
   row resale "EARLIER-PERIOD-WITH-SEPARATELY-PROVED-ALLOCATION"
     "Eine eigene Rechtsgrundlage weist genau die frühere Nutzung für den beurteilten Zeitraum dem Veräußerer zu."
     (resale.periodicFindings useBeforeResaleTransferorAcquired (some qualifiedEarlierUse)),
   row resale "INVENTORY-BEFORE-TRANSFEROR-ACQUIRED"
     "Das eigene Inventar ist vor dem belegten Erwerb des Veräußerers errichtet. Eine wirksame frühere Inventarisierungsrolle bleibt in der Akte offen."
     [resale.inventoryFinding inventoryBeforeResaleTransferorAcquired (payable resale 284)],
   row resale "EARLIER-INVENTORY-WITH-EXACT-INDEPENDENT-CAPACITY"
     "Gerade für das frühere Inventar und den bestimmten Nachlassausschnitt ist eine eigenständige frühere Rechtsstellung belegt."
     [resale.inventoryFinding inventoryBeforeResaleTransferorAcquired (payable resale 284) (some qualifiedEarlierInventory)],
   row resale "TWO-CONTENTS-OF-THE-SAME-PROVED-RECEIPT"
     "Unter der bestätigten Kennung für denselben Zugang werden zwei verschiedene Angaben über den Erwerber geführt. Die tatsächliche Unverzüglichkeit einer zutreffenden Anzeige bleibt streitig."
     (resale.noticeFindings differentlyRecordedNotice (some (notice resale 379,prompt resale (notice resale 379)))),
   row resale "PAYMENT-OR-NOTICE-REUSES-PRIOR-ACQUISITION"
     "Zwei alternative Akten verwenden die tatsächlich bestätigte Kennung des ursprünglichen Erwerbs für eine später bewirkte Tilgung oder einen späteren Gerichtseingang. Die jeweils darauf bezogene Lücke bleibt streitig."
     (resale.creditorFindings paymentReusesEarlierAcquisition ++ resale.noticeFindings noticeReusesEarlierAcquisition),
   row resale "OUTER-LIABILITY-ESTABLISHED-BUT-EARLIER-INTEREST-OPEN"
     "Die frühere Zinsperiode liegt vor dem eigenen Erwerb des Veräußerers. Die konkret geprüfte Außenforderung ist belegt, während die gesetzliche Innenzuordnung der früheren Zinslast ohne weitere Rechtsgrundlage offen bleibt."
     (resale.periodicFindings unrelatedEarlierInterest ++ resale.internalFindings earlierPeriodicDebt ++
       resale.creditorFindings protectionAgainstEarlierPeriodicDebt),
   row resale "EARLIER-INTEREST-EXPRESSLY-ATTRIBUTED"
     "Die eigenständig bestätigte Rechtsgrundlage ordnet gerade die frühe Zinsperiode dem Veräußerer zu. Der zugeordnete Anspruch ist dennoch in der Außenhaftung zu berücksichtigen."
     (resale.periodicFindings unrelatedEarlierInterest (some qualifiedEarlierInterest) ++
       resale.creditorFindings protectionAgainstEarlierPeriodicDebt (some qualifiedEarlierInterest)),
   row resale "FURTHER-CORRESPONDING-EFFECTS-STILL-OPEN" "Der gesetzlich erfasste Weiterverkauf steht fest. Für die fünf bezeichneten einzelnen Folgen fehlen in dieser Fallakte eigene zugeordnete Belege."
     ([.laterAdvantage,.presumptivelyRetained,.replacement,.warranty,.mergedRelationship].map resale.unconnected)]

end GermanLegalLean.BGB.InheritanceSaleCorrespondingEffects.Cases

namespace GermanLegalLean.BGB.InheritanceSaleCorrespondingEffectsCases

def package : Package := ⟨"inheritance-sale-analogies","Vertragliche Nachlassveräußerung und beurteilte entsprechende Folgen",
  InheritanceSaleAnalogies.Examples.cases ++ InheritanceSaleCorrespondingEffects.Cases.cases ++
    InheritanceSaleCorrespondingBenefitAndLiabilityCases.cases⟩

end GermanLegalLean.BGB.InheritanceSaleCorrespondingEffectsCases
