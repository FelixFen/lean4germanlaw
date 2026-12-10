import GermanLegalLean.Statutes.BGB.InheritanceSaleAnalogies
import GermanLegalLean.Verification.IndependentInheritanceSale

namespace GermanLegalLean.Verification.IndependentInheritanceSaleAnalogy

open GermanLegalLean GermanLegalLean.BGB
open InheritanceSaleAnalogies
open InheritanceSaleDelivery (AssetKey Delivery Depletion LegalDefect)
open GermanLegalLean.Verification.IndependentInheritanceSale (agreement assessed estate event)
open AvoidanceGrounds (Moment)

set_option maxRecDepth 4096
set_option maxHeartbeats 1700000

def saleFromPreviousContract : InheritanceSaleAgreement.Agreement :=
  let title := InheritanceSaleAgreement.Title.acquiredUnderEarlierAgreement
    (event "Bestätigter Vollzug des früheren Erwerbs" 220) "Kauf des Nachlasses im ersten Vertrag" .yes
  {agreement with title := title}

def resale : Assessment := ⟨assessed saleFromPreviousContract,.sameNotarialStandard,.yes⟩

def actualAsset : AssetKey := ⟨saleFromPreviousContract.key,"Verkaufter Schreibtisch Q im Nachlass","bezeichneter vollständiger Gegenstand"⟩
def expectedDelivery : Delivery := ⟨actualAsset,.tangible,.existingEstateItem .yes,300,.yes,.yes⟩

def informalResale : Assessment := ⟨{resale.transfer with form := .onlyPrivateWriting},
  .separatelyDetermined "Nur Privatschrift ohne Formersetzung" .yes,.yes⟩

theorem proved_resale_carries_exact_corresponding_delivery_without_fictional_heirship :
    resale.resale.established = true ∧ resale.transfer.valid.established false = true ∧
    (expectedDelivery.constructedScope resale.transfer).established false = true ∧
    (resale.deliveryOwed expectedDelivery).established = true ∧
    (resale.deliveryFinding expectedDelivery).eventAt = some 300 ∧
    (resale.deliveryOwed {expectedDelivery with origin := .unrelated}).established false = true ∧
    (resale.deliveryOwed {expectedDelivery with parcel.sale.deed := "Fremder Kauf"}).established false = true := by decide +kernel

theorem private_writing_cannot_prove_the_form_for_a_resale :
    (informalResale.transfer.formSatisfied earlierSaleSource).established false = true ∧
    informalResale.resale.established false = true ∧
    (informalResale.deliveryOwed expectedDelivery).established = false := by decide +kernel

def directGift : InheritanceSaleAgreement.Agreement := {agreement with kind := .gift}
def gift : Assessment := ⟨assessed directGift,.sameNotarialStandard,.yes⟩
def depletion : Depletion := ⟨⟨directGift.key,"Vorbestehende Verbrauchsposition B","eindeutige Sache"⟩,
  event "Durch Sam vor Schenkung verbraucht" 240,.consumed,.yes,.yes,.yes⟩
def defect : LegalDefect := ⟨directGift.key,"Rechtsbelastung der Schenkung",300,.coveredBurden .legacy "Vermächtnis L" .yes⟩
def fraud : Concealment := ⟨directGift.key,defect,"Sam","Ari",event "Belegte arglistige Unterlassung" 270,.yes,
  event "Kausaler Schaden entstanden" 411,⟨12000,"EUR"⟩,.yes⟩

def disguisesWrongObject : Concealment := {fraud with giftDefect.contract := {directGift.key with deed := "Andere Zuwendung"}}

theorem actual_gift_preserves_separate_fraud_damage_and_the_statutory_exemptions :
    gift.gift.established = true ∧ (GiftLoss.qualifies depletion gift).established = true ∧
    (GiftTitleDefect.qualifies defect gift).established = true ∧
    (fraud.damagesOwed gift).established = true ∧
    (disguisesWrongObject.damagesOwed gift).established false = true := by decide +kernel

def misleadingEvent : Concealment := {fraud with concealment := event directGift.agreedAt.name 270}
def sameDamageEvent : Concealment := {fraud with damage := event directGift.agreedAt.name 411}

theorem gift_and_separately_confirmed_concealment_or_damage_need_coherent_event_identity :
    (misleadingEvent.damagesOwed gift).established = false ∧
    (misleadingEvent.damagesOwed gift).gaps.any (·.evidence == .disputed) = true ∧
    (sameDamageEvent.damagesOwed gift).established = false ∧
    (sameDamageEvent.damagesOwed gift).gaps.any (·.evidence == .disputed) = true := by decide +kernel

def moment (seconds : Fin 86400) : Moment := ⟨Std.Time.PlainDate.ofYearMonthDayClip 2026 12 10,seconds⟩
def calendarTick (seconds : Fin 86400) : Tick := (moment seconds).tick?.getD 0

def calendarGift : InheritanceSaleAgreement.Agreement := {
  directGift with
  estate := {estate with fallAt := calendarTick 100,asOf := calendarTick 900}
  agreedAt := event "Versprochen im Fall G" (calendarTick 300)
  opening := event "Tatsächlicher Erbfall" (calendarTick 100) }

def giftReference : GiftAgreementAndForm.GiftRef := ⟨calendarGift.deed,"Sam","Ari",calendarGift.estate.estate⟩
def giftPromise : GiftAgreementAndForm.GiftPromise := ⟨giftReference,"Geschenkte Erbschaftsansprache P",
  "Vollständig versprochener Nachlassausschnitt",.giftPromise,.occurred (moment 300),.yes,.yes⟩
def noNotarialForm : GiftAgreementAndForm.PromiseForm := ⟨giftReference,giftPromise.declaration,.occurred (moment 300),.yes,
  {declarations := .single {},jointNotarialRecording := .no,judicialSettlement := .no}⟩
def performance : GiftAgreementAndForm.ActualGiftPerformance := ⟨giftReference,giftPromise.declaration,giftPromise.promisedPerformance,
  .occurred (moment 520),.yes⟩
def healed : GiftPerformanceForm := ⟨calendarGift.key,⟨giftReference,moment 900,.yes⟩,giftPromise,noNotarialForm,performance,
  event "Die gesamte Erbschaft tatsächlich geleistet" (calendarTick 520),.yes⟩
def healedGift : Assessment := ⟨⟨calendarGift,.onlyPrivateWriting⟩,.performedGift healed,.yes⟩
def incompletelyPerformed : Assessment := {healedGift with form := .performedGift {healed with
  entirePromisedInheritanceInTheRecordedContractScope := .no}}

def lateDefect (sec : Fin 86400) : LegalDefect := ⟨calendarGift.key,"Später wirksam gewordenes Vermächtnis L",
  calendarTick sec,.coveredBurden .legacy "Spätere Bedingung der Ausführung L" .yes⟩

def lateFraud : Concealment := ⟨calendarGift.key,lateDefect 520,"Sam","Ari",event "Vor Heilung verschwiegene Last" (calendarTick 501),.yes,
  event "Belegter hierdurch eingetretener Schaden" (calendarTick 600),⟨12000,"EUR"⟩,.yes⟩

theorem defect_and_concealment_are_tied_to_the_effective_performed_gift :
    healedGift.gift.established = true ∧ healedGift.effectAt = calendarTick 520 ∧
    incompletelyPerformed.gift.established false = true ∧
    (GiftTitleDefect.qualifies (lateDefect 300) healedGift).established false = true ∧
    (GiftTitleDefect.qualifies (lateDefect 520) healedGift).established = true ∧
    (lateFraud.damagesOwed healedGift).established = true ∧
    (lateFraud.finding healedGift).eventAt = some (calendarTick 600) := by decide +kernel

def actualGiftAsset : Delivery := ⟨⟨calendarGift.key,"Nachlassgegenstand am Tag der vollständigen Bewirkung","Identifizierte Sache"⟩,
  .tangible,.existingEstateItem .yes,calendarTick 520,.yes,.yes⟩

theorem corresponding_gift_delivery_uses_the_proved_performance_instead_of_the_promise :
    (healedGift.deliveryOwed actualGiftAsset).established = true ∧
    (healedGift.deliveryFinding actualGiftAsset).eventAt = some (calendarTick 520) ∧
    (healedGift.deliveryOwed {actualGiftAsset with measuredAt := calendarTick 300}).established false = true ∧
    (incompletelyPerformed.deliveryOwed actualGiftAsset).established false = true := by decide +kernel

#print axioms corresponding_gift_delivery_uses_the_proved_performance_instead_of_the_promise
#print axioms proved_resale_carries_exact_corresponding_delivery_without_fictional_heirship
#print axioms private_writing_cannot_prove_the_form_for_a_resale
#print axioms actual_gift_preserves_separate_fraud_damage_and_the_statutory_exemptions
#print axioms gift_and_separately_confirmed_concealment_or_damage_need_coherent_event_identity
#print axioms defect_and_concealment_are_tied_to_the_effective_performed_gift

end GermanLegalLean.Verification.IndependentInheritanceSaleAnalogy
