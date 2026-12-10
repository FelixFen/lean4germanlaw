import GermanLegalLean.Examples.EnrichmentInputs
import GermanLegalLean.Statutes.BGB.EnrichmentLiability
import GermanLegalLean.Statutes.BGB.BusinessManagementBenefitsCases

namespace GermanLegalLean.BGB.EnrichmentMeasureCases

open Examples.EnrichmentInputs EnrichmentScope EnrichmentLiability

private def extra (subject : String) (amount time : Nat) (kind : FurtherBenefitKind) : FurtherBenefit :=
  ⟨key,⟨{key with subject := subject},.money "EUR" (.found amount),event (subject ++ " vereinnahmt") time,.yes,.yes⟩,kind⟩

private def actualYield := extra "Belegte Nutzungen U19" 1200 58 (.yield "Vermietung der Maschine U19" .yes)
private def acquiredRight := extra "Zahlung aus erlangtem Anspruch U19" 2600 61
  (.fromObtainedRight key "Bezeichneter erlangter Zahlungsanspruch U19" .yes)
private def insurance := extra "Versicherungsersatz U19" 9000 70
  (.replacement .destruction key (event "Zerstörung Maschine U19" 66) .yes)
private def repairCompensation := extra "Ersatz wegen Beschädigung U19" 1800 67
  (.replacement .damage key (event "Beschädigung der Maschine U19" 62) .yes)
private def seizureCompensation := extra "Ersatz für Entziehung U19" 8000 74
  (.replacement .deprivation key (event "Entziehung der Maschine U19" 68) .yes)
private def affectedElsewhere := {insurance with
  kind := .replacement .damage ({key with subject := "Fremde Maschine V2"})
    (event "Beschädigung fremde Maschine V2" 66) .yes}
private def expectedOnly := {actualYield with
  acquired.actuallyGainedTheIdentifiedBenefit := .no
  acquired.received.established := .no
  kind := .yield "Erwarteter Gebrauch ohne nachgewiesene Nutzung" .no}

private def goaKey := {BusinessManagementBenefitsCases.benefited.key with subject := "Forderung aus der Geschäftsführung B57"}
private def goaLaterApproved : BusinessManagementBenefits.Restitution := {BusinessManagementBenefitsCases.changedAfterApproval with
  benefit.key := goaKey}
private def goaBasis : RestitutionBasis := .managementWithoutMandate goaLaterApproved
private def goaFurther : FurtherBenefit := ⟨goaKey,
  ⟨{goaKey with subject := "Belegte 90 Euro aus der erlangten Forderung"},.money "EUR" (.found 9000),
    event "Geld aus erlangter Forderung vereinnahmt" 19,.yes,.yes⟩,
  .fromObtainedRight goaKey "Forderung aus der Geschäftsführung B57" .yes⟩
private def goaTimeDisputed := {goaFurther with acquired.received.name := goaBasis.original.received.name}

theorem section_684_supplies_the_basis_of_the_further_gain_until_the_relevant_approval :
    (goaBasis.established 20).established ∧ (goaFurther.included goaBasis 20).established ∧
    (goaBasis.established 45).established false ∧ (goaFurther.included goaBasis 45).established false ∧
    ((goaTimeDisputed.included goaBasis 20).gaps.any (·.evidence == Evidence.disputed)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

private def item : RestitutionItem := .original initialBasis
private def asValue : Valuation := ⟨key,"EUR",event "Belegte Wertermittlung U19" 86,45,.found 10000,.yes⟩
private def balance : BalanceAtReview := ⟨key,asOf,.yes,.yes,.amount "EUR" 6000⟩
private def fullyLost : BalanceAtReview := {balance with remains := .exhausted}
private def returnPossible : AbilityAtReview := ⟨key,asOf,.yes,.no,.no,""⟩
private def unavailable : AbilityAtReview := ⟨key,asOf,.no,.no,.yes,"Maschine ist zerstört"⟩
private def useKey := {key with subject := "Rechtlich bestimmter bereits verbrauchter Gebrauchsvorteil U19"}
private def useAcquired := makeReview useKey .legalPosition paid received
private def useItem : RestitutionItem := .original (.enrichment (recovery useAcquired paid) .initialPerformance)
private def useCannotReturn : AbilityAtReview := ⟨useKey,asOf,.no,.yes,.no,""⟩

theorem received_yield_and_compensation_do_not_include_expected_yield_or_compensation_for_a_different_thing :
    (actualYield.included initialBasis asOf).established ∧ (acquiredRight.included initialBasis asOf).established ∧
    (insurance.included initialBasis asOf).established ∧ (repairCompensation.included initialBasis asOf).established ∧
    (seizureCompensation.included initialBasis asOf).established ∧ (expectedOnly.included initialBasis asOf).established false ∧
    openGuard (affectedElsewhere.included initialBasis asOf) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem inability_to_return_the_item_is_independent_of_the_amount_remaining :
    (useCannotReturn.valueInstead useItem .nature asOf).established ∧
    (unavailable.valueInstead item .other asOf).established ∧
    (returnPossible.valueInstead item .other asOf).established false ∧
    balance.replacementAmount unavailable item asValue asOf = .found 6000 ∧
    fullyLost.replacementAmount unavailable item {asValue with fullValue := .unknown} asOf = .found 0 ∧
    ({balance with remains := .amount "EUR" 10000}.limitsRestitution item asValue asOf).established false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | rfl | decide

private def originalReceipt := ReceiptKey.fromBenefit simple.benefit
private def court : ActualPendency := ⟨originalReceipt,"Herausgabeprozess U19",event "Beleg aus dem Verfahren" 81,74,.yes⟩
private def defect : DefectEvidence := ⟨originalReceipt,title,45,.yes⟩
private def awareWhenReceived : DefectKnowledge := ⟨originalReceipt,title,key.recipient,received,.yes,.unknown,.no,.unknown⟩
private def awareAfterReceipt : DefectKnowledge :=
  {awareWhenReceived with knew := event "Erste zuverlässige Kenntnis U19" 72,firstLearnedAtThisTimeIfAfterReceipt := .yes}
private def ambiguousKnowledge := {awareWhenReceived with knew := event "Gesonderter Kenntnisbefund" 45}
private def laterOnSameTick := {ambiguousKnowledge with
  firstLearnedAtThisTimeIfAfterReceipt := .yes
  alreadyKnownOnReceiptWhenEventsShareTheSameTime := .no}
private def awareOfLoss := {defect with missingFrom := loss.ended.atTime}
private def seenAcceptance := event "Empfänger nimmt die Zuwendung U19 an" 44
private def acceptedAgainstLaw : ViolationByAcceptance :=
  ⟨originalReceipt,seenAcceptance,"Einordnung der Annahme U19",.yes,
    ⟨⟨key,"Einordnung der Annahme U19",key.recipient,seenAcceptance.name,seenAcceptance.atTime,"Im Fall bestimmtes gesetzliches Verbot",.yes⟩,
      ⟨key,"Einordnung der Annahme U19",key.recipient,seenAcceptance.name,seenAcceptance.atTime,"Im Fall beurteilte gute Sitten",.no⟩⟩⟩
private def acceptedAgainstMorals := {acceptedAgainstLaw with
  recipient.statutoryProhibition.ownRelevantViolation := .no
  recipient.goodMorals.ownRelevantViolation := .yes}

theorem actual_pendency_and_knowledge_bind_separate_starts_of_liability :
    (court.finding initialBasis asOf).supported ∧ (court.finding initialBasis asOf).eventAt = some 74 ∧
    (court.finding initialBasis 73).guard.established false ∧
    (awareWhenReceived.finding defect .atReceipt initialBasis asOf).supported ∧
    (awareWhenReceived.finding defect .atReceipt initialBasis asOf).eventAt = some 45 ∧
    (awareAfterReceipt.finding awareOfLoss .learnedLater lossBasis asOf).supported ∧
    (awareAfterReceipt.finding awareOfLoss .learnedLater lossBasis asOf).eventAt = some 72 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem knowledge_does_not_infer_a_missing_ground_before_its_loss_or_an_unproved_order :
    (awareWhenReceived.applies defect .atReceipt lossBasis asOf).gaps.any (·.evidence == .disputed) ∧
    openGuard (ambiguousKnowledge.applies defect .atReceipt initialBasis asOf) ∧
    (laterOnSameTick.applies defect .atReceipt initialBasis asOf).established false ∧
    (laterOnSameTick.applies defect .learnedLater initialBasis asOf).established := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

theorem acceptance_violations_are_distinguished_and_both_take_effect_on_receipt :
    (acceptedAgainstLaw.finding .statutoryProhibition initialBasis asOf).supported ∧
    (acceptedAgainstLaw.finding .statutoryProhibition initialBasis asOf).eventAt = some 45 ∧
    (acceptedAgainstMorals.finding .goodMorals initialBasis asOf).supported ∧
    (acceptedAgainstLaw.applies .goodMorals initialBasis asOf).established false ∧
    (acceptedAgainstMorals.applies .statutoryProhibition initialBasis asOf).established false := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

private def report (id title : String) (branches : List (Branch String)) (asOf : Tick := 90) : PackageCase :=
  ⟨"enrichment-measure-" ++ id,title,branches,some asOf,[],[]⟩

private def extraFinding (extra : FurtherBenefit) : Branch String :=
  ⟨"extra-benefit",[extra.source],extra.acquired.key.subject,"Die Herausgabepflicht erstreckt sich auf diesen weiteren Vorteil.",
    extra.included initialBasis asOf,some extra.acquired.received.atTime⟩

private def goaFurtherFinding (asOf : Tick) (receipt : FurtherBenefit := goaFurther) : Branch String :=
  ⟨"extra-benefit-from-management",[rightsSource],receipt.acquired.key.subject,
    "Die Herausgabepflicht aus der Geschäftsführung erstreckt sich auf den weiteren Zufluss aus dem erlangten Recht.",
    receipt.included goaBasis asOf,some receipt.acquired.received.atTime⟩

private def valueFindings (measure : BalanceAtReview) (ability : AbilityAtReview) (item : RestitutionItem)
    (valuation : Valuation) : List (Branch String) :=
  let subject := item.benefit.key.subject
  let amount := match measure.replacementAmount ability item valuation asOf with
    | .found amount => s!" Im geprüften Umfang ergibt sich Wertersatz in Höhe von {amount} Cent."
    | _ => " Der genaue Wertersatz bleibt offen."
  [⟨"value-by-nature",[natureSource],subject,"Wegen der Beschaffenheit tritt Wertersatz an die Stelle der Herausgabe.",
    ability.valueInstead item .nature asOf,none⟩,
   ⟨"value-other-reason",[anotherReasonSource],subject,"Aus dem bezeichneten anderen Grund tritt Wertersatz an die Stelle der Herausgabe.",
    ability.valueInstead item .other asOf,none⟩,
   ⟨"balance",[balanceSource],subject,"Der Wegfall der Bereicherung begrenzt den Umfang." ++ amount,
    measure.limitsRestitution item valuation asOf,some asOf⟩]

private def renderLiability : LiabilityMeasure → String
  | .generalRulesOnActualPendency => "Die allgemeinen Vorschriften gelten ab der tatsächlich eingetretenen Rechtshängigkeit."
  | .generalRulesAsIfPending => "Für die Haftung gelten die allgemeinen Vorschriften ab dem ausgewiesenen Zeitpunkt wie bei Rechtshängigkeit."

private def knownFindings (record : DefectKnowledge) (defect : DefectEvidence)
    (basis : RestitutionBasis) : List (Branch String) := [
  (record.finding defect .atReceipt basis asOf).map renderLiability,
  (record.finding defect .learnedLater basis asOf).map renderLiability]

def package : Package := ⟨"enrichment-measure-and-liability","Umfang und Haftung nach §§ 818–819 BGB",[
  report "actual-yield" "Der Empfänger hat eine konkret bezifferte Nutzung gezogen." [extraFinding actualYield],
  report "expected-yield" "Die erwartete Nutzung der Maschine ist ausgeblieben." [extraFinding expectedOnly],
  report "right-acquired" "Der Empfänger hat eine weitere Zahlung aus einem konkret erlangten Recht erhalten." [extraFinding acquiredRight],
  report "foreign-right" "Die Zahlung beruht auf einem anderen Recht."
    [extraFinding {acquiredRight with kind := .fromObtainedRight ({key with subject := "Fremdes Recht"}) "Titel V2" .yes}],
  report "management-receipt-before-approval" "Die Geschäftsführung verschafft der Geschäftsherrin eine Forderung. Die daraus erlangten 90 Euro sind vor der Genehmigung nach § 684 in Verbindung mit § 818 erfasst."
    [goaFurtherFinding 20] 20,
  report "management-receipt-after-approval" "Die Geschäftsherrin genehmigt nachträglich. Die Auswertung wiederholt die Prüfung der 90 Euro zu einem späteren Bezugspunkt."
    [goaFurtherFinding 45] 45,
  report "management-receipt-disputed" "Der Zufluss des ursprünglichen Rechts und der Erhalt der Zahlung bezeichnen dieselbe Akte zu verschiedenen Zeitpunkten."
    [goaFurtherFinding 20 goaTimeDisputed] 20,
  report "replacement" "Die Versicherung entschädigt den Empfänger für die Zerstörung der erlangten Maschine." [extraFinding insurance],
  report "damage-replacement" "Der Empfänger erhält Ersatz für die Beschädigung genau der erlangten Maschine." [extraFinding repairCompensation],
  report "deprivation-replacement" "Der Empfänger erhält einen belegten Ersatz für die Entziehung des erlangten Gegenstands." [extraFinding seizureCompensation],
  report "foreign-damage" "Die Versicherungszahlung betrifft eine andere Maschine." [extraFinding affectedElsewhere],
  report "replacement-before-loss" "Die behauptete Entziehung liegt erst nach der Ersatzleistung."
    [extraFinding {insurance with kind := .replacement .deprivation key (event "Spätere Entziehung U19" 78) .yes}],
  report "partial-balance" "Die Maschine ist zerstört. 60 Euro der bewerteten Bereicherung sind rechtlich noch vorhanden."
    (valueFindings balance unavailable item asValue),
  report "whole-loss" "Die Maschine ist zerstört und der rechtlich vorgesehene Umfangsvorbehalt greift vollständig ein."
    (valueFindings fullyLost unavailable item {asValue with fullValue := .unknown}),
  report "same-valued-balance" "Der ermittelte Rest entspricht dem vollständigen Wert des Vorteils."
    (valueFindings {balance with remains := .amount "EUR" 10000} unavailable item asValue),
  report "return-possible" "Die Maschine ist noch vorhanden und kann herausgegeben werden."
    (valueFindings {balance with remains := .full} returnPossible item asValue),
  report "inconsistent-ability" "Für dieselbe Maschine sind Rückgabefähigkeit und eine festgestellte Hinderung belegt."
    (valueFindings balance {unavailable with capableOfReturn := .yes} item asValue),
  report "consumed-use" "Der bereits verbrauchte Gebrauchsvorteil kann nur wertmäßig ausgeglichen werden."
    (valueFindings {balance with item := useKey,remains := .full} useCannotReturn useItem {asValue with item := useKey}),
  report "pending" "Der Anspruch ist tatsächlich bei Gericht rechtshängig geworden." [(court.finding initialBasis asOf).map renderLiability],
  report "before-pendency" "Zum Prüfzeitpunkt ist die Rechtshängigkeit noch nicht eingetreten."
    [(court.finding initialBasis 73).map renderLiability] 73,
  report "known-on-receipt" "Der Empfänger kennt den Rechtsgrundmangel bei Empfang." (knownFindings awareWhenReceived defect initialBasis),
  report "ground-loss-before-knowledge" "Der Empfänger erfährt vom weggefallenen Titel nach dem Wegfall."
    (knownFindings awareAfterReceipt awareOfLoss lossBasis),
  report "loss-time-contradiction" "Derselbe Titel ist ursprünglich wirksam und soll zugleich schon bei Empfang fehlen."
    (knownFindings awareWhenReceived defect lossBasis),
  report "order-open" "Die Kenntnis und der Empfang sind in derselben Zeitmarke belegt. Die Reihenfolge bleibt offen."
    (knownFindings ambiguousKnowledge defect initialBasis),
  report "later-same-time" "Die Kenntnis innerhalb desselben Zeitabschnitts wurde nachweislich erst nach dem Empfang erlangt."
    (knownFindings laterOnSameTick defect initialBasis),
  report "acceptance-law" "Der Empfänger verletzt bei der Annahme ein geltendes gesetzliches Verbot."
    [(acceptedAgainstLaw.finding .statutoryProhibition initialBasis asOf).map renderLiability,
      (acceptedAgainstLaw.finding .goodMorals initialBasis asOf).map renderLiability],
  report "acceptance-morals" "Die Annahme ist dem Empfänger als Verstoß gegen die guten Sitten zurechenbar."
    [(acceptedAgainstMorals.finding .statutoryProhibition initialBasis asOf).map renderLiability,
      (acceptedAgainstMorals.finding .goodMorals initialBasis asOf).map renderLiability]
]⟩

end GermanLegalLean.BGB.EnrichmentMeasureCases
