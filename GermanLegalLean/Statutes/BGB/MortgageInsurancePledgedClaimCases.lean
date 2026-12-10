import GermanLegalLean.Statutes.BGB.MortgageInsurancePledgedClaim
import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.BGB.MortgageInsurancePledgedClaimCases

open AvoidanceGrounds (Observation Moment)
open MortgageAdditionalCollateral
  (InsuranceClaim Event Payment DamageNotice RelevantMonth BuildingPayment Restoration)
open MortgageEstablishmentAndScope (MortgageRef ActiveSecurity Money)
open MortgageInsurancePledgedClaim
open PledgedClaimCollection (AgreementAssessment CollectionLimit Tender TenderRecipient)
open PerformanceBreach (Record)

def date (month : Std.Time.Month.Ordinal) (day : Std.Time.Day.Ordinal) : Deadlines.Date :=
  Std.Time.PlainDate.ofYearMonthDayClip 2028 month day
def moment (month : Std.Time.Month.Ordinal) (day : Std.Time.Day.Ordinal) : Moment := ⟨date month day,0⟩
def observed (month : Std.Time.Month.Ordinal) (day : Std.Time.Day.Ordinal) : Observation :=
  .occurred (moment month day)
def event (id : String) (month : Std.Time.Month.Ordinal) (day : Std.Time.Day.Ordinal) : Event :=
  ⟨id,observed month day,.yes⟩

def mortgage : MortgageRef := ⟨"Hypothek HL-22",⟨"Grundstück Nord 18",.land⟩,"Lena Stein","Bank am Hafen",
  "Gesicherte Darlehensforderung L-22",.yes,moment 6 30⟩
def insurance : InsuranceClaim :=
  let security : ActiveSecurity := ⟨mortgage,observed 1 2,.yes,.yes⟩
  ⟨⟨security,"Ersatzforderung Gebäude GB-13","Versicherung V","Lena Stein",event "Entschädigung ist gegenüber V fällig" 2 12,.yes⟩,
    ⟨"Versichertes Gebäude auf Nord 18",.land⟩,.building,.yes,"Police Gebäude P-459",.yes,"Lena Stein",.owner,.yes,
    event "Putz- und Gebäudeschaden" 2 1,⟨none,.yes⟩⟩

abbrev extent := "Einzeln geprüfter Teil der Gebäudeversicherungsleistung"
def claimKey : PledgesOnRightsEstablishment.RightPledgeKey :=
  ⟨mortgage.id,insurance.position.id,mortgage.securedClaim,extent⟩
def atPayment := event "Vorgang der Auszahlung oder des eigenen Verlangens" 3 10
def defaults : List AgreementAssessment :=
  [.jointTender,.jointDemand,.substitutePerformance,.collection,.soleTender,.assignment,.otherDisposition].map
    (fun (kind : PledgedClaimCollection.Issue) => ⟨claimKey,atPayment.occurred,kind,.noDifferentAgreement .yes⟩)

def immature : Review :=
  ⟨insurance,atPayment,extent,⟨claimKey,atPayment.occurred,.yes,none⟩,
    ⟨[],[],.yes,.yes⟩,defaults,.yes⟩

def mature : Review := {immature with readiness :=
  ⟨claimKey,atPayment.occurred,.no,
    some ⟨claimKey,mortgage.securedClaim,mortgage.creditor,atPayment.occurred,observed 3 1,
      .part,.yes,.original .yes⟩⟩}

def bound : CollectionLimit :=
  ⟨claimKey,atPayment.occurred,⟨100000,"Cent"⟩,⟨42000,"Cent"⟩,.yes⟩

def request (amount : Nat := 42000) : Collection :=
  ⟨⟨claimKey,atPayment.id,mortgage.creditor,insurance.position.debtor,atPayment.occurred,
    some ⟨amount,"Cent"⟩,some bound,.yes⟩,.yes⟩

def tender (recipient : TenderRecipient) (amount : Nat) : Tender :=
  ⟨claimKey,atPayment.id,insurance.position.debtor,atPayment.occurred,recipient,.yes,some ⟨amount,"Cent"⟩⟩

def joint : PaymentReview :=
  ⟨tender (.joint mortgage.creditor insurance.protectedPerson .yes) 100000,none,.yes,.no,[],.yes⟩
def alone : PaymentReview :=
  ⟨tender (.sole mortgage.creditor) 42000,some bound,.yes,.no,[],.yes⟩
def insuredOnly : PaymentReview :=
  ⟨tender (.sole insurance.protectedPerson) 100000,none,.yes,.no,[],.yes⟩

def actualPayment : Payment :=
  ⟨atPayment,insurance.position.id,insurance.position.debtor,insurance.protectedPerson,.yes⟩
def notification : DamageNotice :=
  ⟨event "V meldet Schaden dem Hypothekengläubiger" 2 4,insurance.loss.id,insurance.position.id,
    insurance.position.debtor,mortgage.creditor,.yes⟩
def month : RelevantMonth := ⟨notification.receipt.id,insurance.position.id,.known (date 3 5),.yes⟩
def building : BuildingPayment := ⟨insurance,actualPayment,.reported notification,month,⟨none,.yes⟩,⟨none,.yes⟩,⟨none,.yes⟩⟩
def withSpecial : PaymentReview := {insuredOnly with special := [.building building ⟨100000,"Cent"⟩]}
def withRepairClause : PaymentReview := {insuredOnly with
  special := [.restoration ⟨insurance,actualPayment,"Ausschließliche Wiederherstellungsklausel der Police P-459",.yes,.yes⟩
    ⟨100000,"Cent"⟩]}

def restored : Review := {mature with insurance.restoration := ⟨
    some ⟨event "Versichertes Gebäude vor der Auszahlung wiederhergestellt" 2 25,insurance.insuredThing.id,
      insurance.position.id,.restoration,.yes⟩,.yes⟩}

def seniorPosition : PledgedClaimPriority.CompetingPledge :=
  ⟨{mature.asPledge with
      right.key := ⟨"Vorrangige Hypothek V-1",insurance.position.id,"Andere gesicherte Forderung V-1",extent⟩
      holder := "Inhaberin der Hypothek V-1"},
    .yes⟩
def subordinated : Review := {mature with rankings :=
  ⟨[seniorPosition],[⟨claimKey,seniorPosition.position.key,extent,atPayment.occurred,.secondPrecedesFirst,.yes⟩],.yes,.yes⟩}

def knowledge : KnowledgeReview :=
  ⟨mortgage.id,insurance.position.id,insurance.position.debtor,atPayment,.yes,.yes⟩

def moneyPaid (p : PaymentReview) (amount : Nat) (route : PledgedClaimProceeds.PerformanceRoute) :
    PledgedClaimProceeds.Performance :=
  ⟨claimKey,atPayment.id,atPayment.occurred,p.tender,"Konkret übereignetes Bargeld aus der Zahlung",.money ⟨amount,"Cent"⟩,
    route,.yes,.yes⟩

def credited : PledgedClaimProceeds.CreditAllocation :=
  ⟨claimKey,atPayment.id,atPayment.occurred,⟨42000,"Cent"⟩,⟨42000,"Cent"⟩,.yes⟩

def investing : PledgedClaimProceeds.InvestmentScope :=
  ⟨claimKey,atPayment.id,atPayment.occurred,⟨100000,"Cent"⟩,.yes,.yes⟩

private def finding (id caption : String) (guard : Guard) : Branch String :=
  ⟨id,[source],insurance.position.id,caption,guard,if guard.established then atPayment.occurred.when?.bind Moment.tick? else none⟩

private def entry (id caption : String) (records : List (Branch String)) : PackageCase :=
  ⟨id,caption,records,mortgage.asOf.tick?,[],[
    "Sicherung, Pfandreife, Versicherungsfälligkeit und konkret empfangene Leistung werden für denselben Fall geprüft.",
    "Eine gesetzliche Form der Zahlung muss je Forderungsumfang feststehen. Die möglichen weiteren Wirkungen unerschlossener Sonderfälle bleiben offen."]⟩

private def collectionCase (id caption : String) (r : Review) (c : Collection) : PackageCase :=
  entry id caption [
    finding "1128-3-collection-of-insurance-claim" (c.maximum r |>.map (fun x => s!"Die Einziehungsgrenze für dieses Verlangen liegt bei {x.units} {x.currencyUnit}.") |>.getD
      "Die Voraussetzungen und der konkrete Umfang des bezeichneten Einziehungsverlangens werden geprüft.")
      (c.applies r),
    finding "1128-3-assignment-of-insurance-claim-instead-of-payment" "Abtretung an Zahlungs statt ist innerhalb des konkret geprüften Umfangs zulässig."
      (c.assignmentInsteadOfPayment r)]

set_option maxRecDepth 26000
set_option maxHeartbeats 2900000

theorem statutory_extension_supplies_parties_and_the_correct_two_claims :
    immature.active.established = true ∧
    immature.asPledge.holder = "Bank am Hafen" ∧
    immature.relationship.creditor = "Lena Stein" ∧
    immature.relationship.debtor = "Versicherung V" ∧
    immature.key.claim ≠ immature.key.right := by decide +kernel

theorem maturity_of_insurance_alone_does_not_authorize_collection_and_money_is_bounded :
    ((request 42000).applies immature).established false = true ∧
    ((request 42000).applies mature).established = true ∧
    (((request 42000).maximum mature).map (·.units) = some 42000) ∧
    ((request 100000).applies mature).established false = true ∧
    ((request 42000).applies subordinated).established false = true := by decide +kernel

theorem special_payment_to_the_insured_remains_distinct_from_joint_performance :
    (joint.generalJoint immature).established = true ∧
    (withSpecial.generalJoint immature).established false = true ∧
    (withSpecial.hasEffectAgainstMortgage immature).established = true ∧
    (withRepairClause.hasEffectAgainstMortgage immature).established = true ∧
    (insuredOnly.hasEffectAgainstMortgage immature).established false = true := by decide +kernel

theorem former_release_an_offer_and_an_exact_payment_control_different_effects :
    ((request 42000).applies restored).established false = true ∧
    (alone.generalSole mature).established = true ∧
    ({alone with actualPaymentMadeForThisExtent := .no}.generalSole mature).established false = true ∧
    (creditRule mature alone (moneyPaid alone 42000 (.section1282 (some bound))) credited).guard.established = true ∧
    (creditRule mature alone (moneyPaid {alone with tender.amount := some ⟨40000,"Cent"⟩} 40000 (.section1282 (some bound)))
      {credited with portionDueForSatisfaction := ⟨40000,"Cent"⟩}).guard.established = false := by decide +kernel

theorem ignorance_of_this_visible_mortgage_and_visibility_of_another_do_not_match :
    (knowledge.ignoranceBar immature).established = true ∧
    ({knowledge with mortgage := "Eine andere Hypothek"}.ignoranceBar immature).established = false ∧
    ({knowledge with visibleInTheLandRegisterAtThisTime := .unknown}.ignoranceBar immature).established = false := by decide +kernel

private def zeroPayment : PaymentReview := {joint with tender.amount := some ⟨0,"Cent"⟩}
private def dueWithPaymentIdentity : Review := {immature with insurance.position.due.id := atPayment.id}
private def lossWithPaymentIdentity : Review := {immature with insurance.loss.id := atPayment.id}
private def repairWithLossIdentity : PaymentReview := {insuredOnly with
  special := [.restoration ⟨lossWithPaymentIdentity.insurance,actualPayment,
    "Ausschließliche Wiederherstellungsklausel der Police P-459",.yes,.yes⟩ ⟨100000,"Cent"⟩]}
private def disputedOnly (g : Guard) : Bool :=
  !g.established && !g.established false && g.gaps.any (·.evidence == .disputed)

theorem payment_effect_needs_a_positive_amount_and_keeps_missing_amount_open :
    (zeroPayment.hasEffectAgainstMortgage immature).established false = true ∧
    (!({joint with tender.amount := none}.hasEffectAgainstMortgage immature).established &&
      !({joint with tender.amount := none}.hasEffectAgainstMortgage immature).established false) = true ∧
    (joint.hasEffectAgainstMortgage immature).established = true := by decide +kernel

theorem contested_payment_identity_blocks_both_regular_and_special_discharge :
    disputedOnly (joint.hasEffectAgainstMortgage dueWithPaymentIdentity) = true ∧
    disputedOnly ({joint with separatelyPermittedEarlyPayment := .yes}.hasEffectAgainstMortgage dueWithPaymentIdentity) = true ∧
    disputedOnly (repairWithLossIdentity.hasEffectAgainstMortgage lossWithPaymentIdentity) = true ∧
    (withRepairClause.hasEffectAgainstMortgage immature).established = true := by decide +kernel

def package : Package := ⟨"mortgage-insurance-pledged-claim","Einziehung und Zahlungswirkungen der Gebäudeversicherungsforderung",[
  entry "V1128-gesetzliche-erstreckung" "Die gesetzliche Erstreckung ordnet Versicherungsschuldner, Versicherten und Hypothekengläubiger derselben Forderung und Sicherung zu."
    [finding "1128-3-secured-insurance-claim" "Die Versicherungssumme ist durch die konkret zugeordnete Hypothek erfasst." immature.active],
  entry "V1128-vor-pfandreife-gemeinsam" "Die Versicherungsforderung ist fällig. Vor Fälligkeit aus dem gesicherten Darlehen zahlt der Versicherer an beide Rechtsinhaber gemeinsam."
    [paymentFinding immature joint],
  collectionCase "V1128-vor-pfandreife-alleinige-einziehung-ausgeschlossen" "Nur die Versicherungsforderung ist fällig. Die für die Alleineinziehung maßgebliche Sicherungsforderung ist noch nicht pfandreif." immature (request 42000),
  collectionCase "V1128-sicherungsteil-420-euro" "Die Versicherung schuldet 1.000 Euro. Zur Befriedigung des Hypothekengläubigers sind davon konkret 420 Euro erforderlich." mature (request 42000),
  collectionCase "V1128-ueberhoehte-einziehung-1000-euro" "Der Gläubiger verlangt allein 1.000 Euro, obwohl der belegte erforderliche Betrag nur 420 Euro umfasst." mature (request 100000),
  collectionCase "V1128-rang-geht-vor" "Für dieselbe Versicherungsforderung und denselben Teil ist in der vollständigen Akte eine andere Hypothek vorrangig." subordinated (request 42000),
  collectionCase "V1128-pfandreife-der-sicherungsforderung-offen" "Die Fälligkeit aus der Versicherung steht fest. Die wirkliche Pfandreife des gesicherten Darlehens ist offen."
    {immature with readiness.hasNotReachedTheSection1228Paragraph2Conditions := .unknown} (request 42000),
  collectionCase "V1128-wiederherstellung-vor-einziehungsversuch" "Die Sache ist vor dem beurteilten Vorgang vollständig wiederhergestellt. Die dingliche Haftung der Versicherungsforderung besteht zu diesem Zeitpunkt nicht mehr."
    restored (request 42000),
  entry "V1128-versicherter-nach-monat-wirksam" "Der Versicherer zahlt nach Ablauf der belegten Monatsfrist und nach wirksamer Schadensanzeige unmittelbar an den Versicherten."
    [paymentFinding immature withSpecial],
  entry "V1128-versicherter-mit-wiederherstellungsklausel" "Der Versicherer schuldet die Leistung ausschließlich zur Wiederherstellung und zahlt an den Versicherten genau entsprechend der einschlägigen Versicherungsklausel."
    [paymentFinding immature withRepairClause],
  entry "V1128-auszahlung-nur-angebot" "420 Euro wurden dem Hypothekengläubiger angeboten. Die konkrete Zahlung ist ausdrücklich noch nicht vollzogen."
    [paymentFinding mature {alone with actualPaymentMadeForThisExtent := .no}],
  entry "V1128-nullbetrag-ohne-zahlungswirkung" "Als gemeinsam empfangen ist eine Zahlung von null Cent eingetragen."
    [paymentFinding immature zeroPayment],
  entry "V1128-ohne-belegten-zahlungsbetrag" "Der genannte Zahlungsvorgang hat weder einen belegten Betrag noch eine geschlossene Negativfeststellung."
    [paymentFinding immature {joint with tender.amount := none}],
  entry "V1128-gleiche-kennung-faelligkeit-und-zahlung" "Die Versicherungsfälligkeit und die spätere gemeinsame Zahlung verwenden dieselbe Ereigniskennung."
    [paymentFinding dueWithPaymentIdentity joint],
  entry "V1128-gleiche-kennung-schaden-und-wiederherstellungszahlung" "Der frühere Schaden und die spätere Zahlung nach der Wiederherstellungsklausel verwenden dieselbe Ereigniskennung."
    [paymentFinding lossWithPaymentIdentity repairWithLossIdentity],
  entry "V1128-alleineinziehung-420-euro-anrechnung" "Der Versicherer leistete 420 Euro wirksam an die Bank. Die exakt zugeordneten 420 Euro stehen ihr zur Befriedigung der Darlehensforderung zu."
    [paymentFinding mature alone,creditRule mature alone (moneyPaid alone 42000 (.section1282 (some bound))) credited],
  entry "V1128-gemeinsam-eingezogen-ersatzpfand" "Für die tatsächlich gemeinschaftlich bewirkte Zahlung ist der geleistete Geldgegenstand individualisiert. Die Voraussetzungen zweckmäßiger Anlage der gemeinsamen Summe sind angegeben."
    ([paymentFinding immature joint] ++ substituteRules immature joint (moneyPaid joint 100000 .section1281) ++
      investmentRules immature joint (moneyPaid joint 100000 .section1281) investing),
  entry "V1128-sichtbare-hypothek-unkenntnis" "Der Versicherer beruft sich zur selben Zahlung auf Unkenntnis der Hypothek, die im geprüften Zeitpunkt aus dem Grundbuch ersichtlich war."
    [finding "1128-3-ignorance-not-available" "Unkenntnis der konkret eingetragenen Hypothek kann nicht eingewandt werden."
      (knowledge.ignoranceBar immature)],
  entry "V1128-grundbuchsichtbarkeit-offen" "Der Versicherer beruft sich auf Unkenntnis derselben Hypothek. Ihre rechtlich relevante Sichtbarkeit in der Grundbuchakte bleibt offen."
    [finding "1128-3-ignorance-not-available" "Der Unkenntniseinwand ist nur bei konkret belegter Sichtbarkeit verwehrt."
      ({knowledge with visibleInTheLandRegisterAtThisTime := .unknown}.ignoranceBar immature)]
]⟩

end GermanLegalLean.BGB.MortgageInsurancePledgedClaimCases
