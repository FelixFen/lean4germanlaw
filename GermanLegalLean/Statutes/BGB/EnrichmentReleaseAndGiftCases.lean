import GermanLegalLean.Examples.EnrichmentInputs
import GermanLegalLean.Statutes.BGB.EnrichmentReleaseAndGift

namespace GermanLegalLean.BGB.EnrichmentReleaseAndGiftCases

open Examples.EnrichmentInputs EnrichmentScope EnrichmentReleaseAndGift
open SuretyAgreement (PrincipalKey)
open EnrichmentClaims (BenefitKey BenefitKind)

private def undertakingKey := {key with exchange := "Urkunde U73",subject := "Verbindlichkeit G1 aus der Urkunde U73"}
private def undertakingDebt : PrincipalKey := ⟨"Verbindlichkeit G1","Urkunde U73",key.recipient,key.claimant⟩
private def undertakingElsewhere := {undertakingDebt with obligation := "Zweite Verbindlichkeit G2"}
private def entry := event "Bezeichnete Übernahme in Urkunde U73" 48
private def undertaking : UndertakingWithoutBasis :=
  ⟨makeReview undertakingKey .legalPosition entry (event "Recht aus Urkunde U73 erlangt" 48),
    undertakingDebt,entry,⟨undertakingDebt,undertakingKey,48,.yes⟩,.yes⟩
private def releaseClaim : ClaimToBeFreed :=
  ⟨undertakingDebt,⟨"Befreiung von G1","Befreiungsanspruch U73",key.claimant,key.recipient⟩,asOf,.yes,.yes⟩

theorem refusal_requires_the_exact_undertaking_and_survives_limitation_of_its_release_claim :
    (undertaking.refusal asOf).established ∧
    (releaseClaim.refusalDespiteLimitation undertaking asOf).established ∧
    ({releaseClaim with claimIsTimeBarred := .no}.refusalDespiteLimitation undertaking asOf).established false ∧
    openGuard ({releaseClaim with fromObligation := undertakingElsewhere}.refusalDespiteLimitation undertaking asOf) ∧
    openGuard ({undertaking with obligation := undertakingElsewhere}.refusal asOf) ∧
    ({undertaking with review.initial.effectiveLegalGroundEstablished := .yes}.refusal asOf).established false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private def cash : BenefitKey := {key with subject := "100 Euro aus der Zuwendung U19"}
private def fund := makeReview cash (.money "EUR" (.found 10000)) paid received
private def moneyOrigin : RestitutionBasis := .enrichment (recovery fund paid) .initialPerformance
private def presentMoney : GratuitousGift :=
  ⟨cash,event "Schenkung U19-T42" 62,
    ⟨⟨"Schenkung U19-T42","60 Euro von ursprünglich 100 Euro",key.claimant,"Uma"⟩,.money "EUR" (.found 6000),
      event "Uma erhält konkreten Geldbetrag" 63,.yes,.yes⟩,.yes,.yes,.unknown⟩
private def initialBalance : BalanceAtReview := ⟨cash,asOf,.yes,.yes,.full⟩
private def resultingBalance := {initialBalance with remains := .amount "EUR" 6000}
private def monetaryRelief : GiftRelief := ⟨cash,presentMoney.made.name,presentMoney.received.key,asOf,
  initialBalance,resultingBalance,.yes⟩
private def valueCash : Valuation := ⟨cash,"EUR",event "Betrag der Zuwendung belegt" 68,45,.found 10000,.yes⟩
private def balanceForUma : BalanceAtReview := ⟨presentMoney.received.key,asOf,.yes,.yes,.amount "EUR" 2200⟩

private def presentObject : GratuitousGift :=
  ⟨key,event "Schenkung der Maschine U19" 64,
    ⟨⟨"Schenkung der Maschine U19","Sämtliche Teile der erlangten Maschine",key.claimant,"Uma"⟩,.physicalThing,
      event "Übergabe der gesamten Maschine" 65,.yes,.yes⟩,.yes,.yes,.unknown⟩
private def objectBalance : BalanceAtReview := {initialBalance with item := key}
private def objectRelief : GiftRelief := ⟨key,presentObject.made.name,presentObject.received.key,asOf,
  objectBalance,{objectBalance with remains := .exhausted},.yes⟩

theorem gratuitous_transfer_only_carries_the_actual_discharge_of_the_original_recipient :
    monetaryRelief.monetaryExtent presentMoney moneyOrigin valueCash asOf = .found 4000 ∧
    ({monetaryRelief with afterThisGift := initialBalance}.monetaryExtent presentMoney moneyOrigin valueCash asOf) = .found 0 ∧
    ({monetaryRelief with thisGiftCausedTheLegalReleaseInThisScope := .no}.applies presentMoney moneyOrigin asOf).established false ∧
    (monetaryRelief.applies {presentMoney with gratuitous := .no} moneyOrigin asOf).established false ∧
    (objectRelief.entireItem presentObject initialBasis asOf .yes).established ∧
    (objectRelief.entireItem presentObject initialBasis asOf .no).established false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | rfl | decide

theorem the_fiction_does_not_change_the_actual_donor_or_settle_the_recipient_balance :
    ((monetaryRelief.asFromClaimant presentMoney moneyOrigin valueCash asOf .no).any (fun finding =>
      finding.supported && finding.outcome.actualDonor == key.recipient &&
        finding.outcome.claimantAsHypotheticalProviderWithoutLegalGround == key.claimant &&
        finding.outcome.scopeBeforeRecipientDefences == .monetaryCeiling 4000)) ∧
    monetaryRelief.recipientMonetaryExtent presentMoney moneyOrigin valueCash balanceForUma asOf = .found 2200 ∧
    monetaryRelief.recipientMonetaryExtent presentMoney moneyOrigin valueCash {balanceForUma with remains := .exhausted}
      asOf = .found 0 ∧
    monetaryRelief.recipientMonetaryExtent presentMoney moneyOrigin valueCash {balanceForUma with item := cash}
      asOf = .unknown := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> first | rfl | decide

private def report (id description : String) (branches : List (Branch String)) : PackageCase :=
  ⟨"enrichment-release-" ++ id,description,branches,some asOf,[],[]⟩

private def refusalFindings (record : UndertakingWithoutBasis) (claim : ClaimToBeFreed := releaseClaim) : List (Branch String) := [
  ⟨"refusal",[refusalSource],record.obligation.obligation,"Der Verpflichtete darf die Erfüllung dieser ohne Rechtsgrund eingegangenen Verbindlichkeit verweigern.",
    record.refusal asOf,some asOf⟩,
  ⟨"refusal-despite-release-limitation",[limitationSource],record.obligation.obligation,
    "Die Befugnis bleibt trotz eingetretener Verjährung des konkret zugeordneten Befreiungsanspruchs bestehen.",
    claim.refusalDespiteLimitation record asOf,some asOf⟩]

private def renderComparison (comparison : GiftComparison) : String :=
  let extent := match comparison.scopeBeforeRecipientDefences with
    | .identifiedObject => "der bezeichnete Gegenstand"
    | .monetaryCeiling amount => s!"höchstens {amount} Cent"
  s!"{comparison.actualDonor} ist Schenker. Für {comparison.giftRecipient} richtet sich die Herausgabe bis zur gesetzlichen Grenze nach dem Vergleich mit einem Erwerb von {comparison.claimantAsHypotheticalProviderWithoutLegalGround} ohne Rechtsgrund. Vor den eigenen Einwendungen der beschenkten Person ist der Umfang {extent}."

private def cashFindings (relief : GiftRelief := monetaryRelief) (gift : GratuitousGift := presentMoney)
    (balance : BalanceAtReview := balanceForUma) : List (Branch String) :=
  let comparison := (relief.asFromClaimant gift moneyOrigin valueCash asOf .no).map (·.map renderComparison)
  let (amount, guard) := match relief.recipientMonetaryExtent gift moneyOrigin valueCash balance asOf with
    | .found n =>
      let basis := relief.applies gift moneyOrigin asOf
      let amountSource := match relief.monetaryExtent gift moneyOrigin valueCash asOf with
        | .found 0 => basis
        | _ => .all [basis,balance.appliesTo gift.received.key asOf]
      (s!"Im geprüften Umfang ergeben sich nach der eigenen Restbilanz {n} Cent.",amountSource)
    | .disputed => ("Die Bilanzangaben zur Zuwendung widersprechen sich.",
        SuretyAgreement.fact comparisonSource "Widersprüchliche Bilanzangaben für die konkrete Zuwendung" .disputed)
    | .unknown => ("Die eigene Restbereicherung der beschenkten Person ist für den Anspruch noch zu beurteilen.",
        .all [relief.applies gift moneyOrigin asOf,
          SuretyAgreement.gap comparisonSource "Vollständiger Rechts- und Bilanzbefund für die beschenkte Person selbst"])
  comparison ++ [⟨"own-balance",[],gift.received.key.subject,amount,guard,some asOf⟩]

def package : Package := ⟨"enrichment-release-and-third-recipient","Einrede und unentgeltlicher Dritter nach §§ 821–822 BGB",[
  report "refusal-after-limitation" "Die Verbindlichkeit wurde ohne Rechtsgrund eingegangen. Der konkrete Befreiungsanspruch ist verjährt."
    (refusalFindings undertaking),
  report "still-enforceable-release" "Der Befreiungsanspruch ist ausdrücklich unverjährt." (refusalFindings undertaking {releaseClaim with claimIsTimeBarred := .no}),
  report "different-undertaking" "Dieselben Personen haben in derselben Urkunde eine zweite Verbindlichkeit übernommen. Die Rechtsgrundakte betrifft die erste."
    (refusalFindings {undertaking with obligation := undertakingElsewhere}),
  report "valid-origin" "Die Verpflichtung wurde mit einem wirksamen Rechtsgrund eingegangen."
    (refusalFindings {undertaking with review.initial.effectiveLegalGroundEstablished := .yes}),
  report "partial-release" "Der ursprüngliche Empfänger verschenkt 60 Euro. Dadurch entfallen 40 Euro seiner Pflicht. Bei der Dritten verbleiben 22 Euro."
    (cashFindings monetaryRelief),
  report "recipient-fully-depleted" "Die Vergleichsobergrenze der Schenkung beträgt 40 Euro. Die eigene Bereicherung der Dritten ist vollständig entfallen."
    (cashFindings monetaryRelief presentMoney {balanceForUma with remains := .exhausted}),
  report "third-balance-open" "Die Bilanzakte betrifft allein den Schenker. Die Restbereicherung der Empfängerin ist offen."
    (cashFindings monetaryRelief presentMoney {balanceForUma with item := cash}),
  report "liability-unchanged" "Der ursprüngliche Empfänger hat weiter die ganze Herausgabepflicht."
    (cashFindings {monetaryRelief with afterThisGift := initialBalance}),
  report "no-causal-release" "Der ermittelte Unterschied beruht rechtlich auf einem anderen Ereignis."
    (cashFindings {monetaryRelief with thisGiftCausedTheLegalReleaseInThisScope := .no}),
  report "whole-object" "Die gesamte Maschine wird unentgeltlich übertragen. Dadurch entfällt die ursprüngliche Pflicht zur Gegenstandsherausgabe vollständig."
    ((objectRelief.asFromClaimant presentObject initialBasis valueCash asOf .yes).map (·.map renderComparison))
]⟩

end GermanLegalLean.BGB.EnrichmentReleaseAndGiftCases
