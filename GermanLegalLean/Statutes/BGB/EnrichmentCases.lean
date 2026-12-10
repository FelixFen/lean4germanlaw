import GermanLegalLean.Statutes.BGB.EnrichmentDefences

namespace GermanLegalLean.BGB.EnrichmentCases

open EnrichmentClaims EnrichmentDefences
open SuretyAgreement (PrincipalKey)

private def event (name : String) (time : Tick) : PerformanceBreach.Occurrence := ⟨name,time,.yes⟩
private def key : BenefitKey := ⟨"Zuwendung W44","120 Euro aus W44","Daria","Eren"⟩
private def debt : PrincipalKey := ⟨"Forderung D8","Abrede D8",key.recipient,key.claimant⟩
private def asOf : Tick := 90
private def benefit : Benefit := ⟨key,.money "EUR" (.found 12000),event "Zufluss W44" 30,.yes,.yes⟩
private def performance : EnrichmentClaims.Performance :=
  ⟨key,event "Zahlung W44 veranlasst und bewirkt" 20,"Von Daria beauftragte Zahlstelle",key.recipient,.yes,.yes,.unknown⟩
private def noGround : InitialGround := ⟨key,"",benefit.received.atTime,.no⟩
private def ground : InitialGround := ⟨key,"Rechtsgrund D8",benefit.received.atTime,.yes⟩
private def lostBasis : GroundLoss := ⟨key,ground.title,event "Wirksamer Wegfall des Grunds D8" 45,.yes,.unknown,.no⟩
private def aim : AgreedPurpose :=
  ⟨key,"Vereinbarte gemeinsame Nutzung der Werkstatt W44",event "Beide einigen sich über den Erfolg" 15,.yes,.yes,.unknown⟩
private def outcome : PurposeResult :=
  ⟨key,aim.specificPurpose,event "Erfolg fällt endgültig aus" 52,.yes,.unknown⟩
private def primary : Review := ⟨benefit,.actOfPerformance performance,noGround,none,none⟩
private def unassigned := {primary with
  attribution := .actOfPerformance {performance with legallyAttributedToClaimantForThisRecipient := .no}}
private def nonPerformance : Review := {primary with attribution := .otherwiseAcquired key .yes .yes}
private def subsequent : Review := {primary with initial := ground,groundLoss := some lostBasis}
private def replacedGround := {subsequent with
  groundLoss := some {lostBasis with effectiveAlternativeGroundStillCoversBenefit := .yes}}
private def purpose : Review := {primary with agreedPurpose := some (aim,outcome)}
private def lateAgreement := {purpose with agreedPurpose := some ({aim with agreement.atTime := 22},outcome)}
private def privateMotive := {purpose with agreedPurpose := some ({aim with establishedInTheLegalTransaction := .no},outcome)}
private def recognitionKey := {key with subject := "Rechtsposition aus Anerkenntnis W44"}
private def recognition : Acknowledgment := ⟨recognitionKey,debt,.existingRelationship,event "Anerkenntnisvertrag W44" 25,
  .yes,.yes,.yes,.unknown⟩
private def recognized : Review := {primary with
  benefit.key := recognitionKey
  benefit.kind := .legalPosition
  initial := {ground with key := recognitionKey}
  attribution := .contractualAcknowledgment recognition}
private def negativeRecognition := {recognition with statement := .noExistingRelationship}

private def debtLink : DebtRelation := ⟨key,debt,performance.made,.yes⟩
private def f : Fulfillment := ⟨debtLink,.yes⟩
private def identifiedDefence : ClaimDefence := ⟨debt,performance.made.atTime,.yes,.permanent .yes⟩
private def limitation : LimitationSatisfaction :=
  ⟨debtLink,.performance,⟨debt,performance.made.name,performance.made.atTime,.no⟩,.no⟩
private def expired : LimitationSatisfaction := {limitation with
  expiry.expired := .yes
  thisFormOfSatisfactionActuallyOccurred := .yes}
private def expiredForRecognition : LimitationSatisfaction := ⟨{debtLink with
  benefit := recognitionKey
  act := recognition.bindingAgreement},
  .contractualAcknowledgement,⟨debt,recognition.bindingAgreement.name,recognition.bindingAgreement.atTime,.yes⟩,.yes⟩
private def premature : EarlyPerformance := ⟨debt,.yes,.found 40,.unknown⟩
private def known : KnowledgeAtPerformance := ⟨key,debt,key.claimant,performance.made.atTime,.no,.yes⟩
private def lateKnowledge := {known with examinedAt := 47,actuallyKnewThereWasNoDuty := .yes}
private def ethics : EthicalReview := ⟨key,debt,performance.made.atTime,.no,.no⟩
private def possible : InitialImpossibility := ⟨key,aim.specificPurpose,.no,performance.made.atTime,.no⟩
private def impaired : Interference := ⟨key,aim.specificPurpose,event "Zugeordneter Einfluss auf den Erfolg" 40,
  key.claimant,.no,.no,.unknown,.unknown⟩
private def review : RecoveryReview := ⟨primary,f,⟨debt,20,.no,.unknown⟩,limitation,
  {premature with owedAlreadyWhenPerformed := .no},known,ethics,possible,impaired⟩
private def openGuard (guard : Guard) : Bool := !guard.established && !guard.established false
private def noReceipt := {primary with
  benefit.received.established := .no
  benefit.actuallyGainedTheIdentifiedBenefit := .no}
private def contradictsReceipt := {primary with benefit.received.established := .no}

theorem rendered_performance_and_other_acquisition_need_their_own_attribution_and_legal_ground :
    (primary.initialPerformance asOf).established ∧
    (nonPerformance.initialNonPerformance asOf).established ∧
    (primary.initialNonPerformance asOf).established false ∧
    (unassigned.initialPerformance asOf).established false ∧
    openGuard (unassigned.initialNonPerformance asOf) ∧
    (noReceipt.initialPerformance asOf).established false ∧
    ((contradictsReceipt.initialPerformance asOf).gaps.any (·.evidence == .disputed)) ∧
    openGuard ({primary with initial.effectiveLegalGroundEstablished := .unknown}.initialPerformance asOf) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem an_old_title_and_its_loss_and_the_agreed_purpose_are_different_questions :
    (subsequent.initialPerformance asOf).established false ∧
    (subsequent.subsequentLoss asOf).established ∧
    ({lostBasis with effectiveAlternativeGroundStillCoversBenefit := .yes}.titleEnded ground benefit asOf).established ∧
    (replacedGround.subsequentLoss asOf).established false ∧
    (purpose.failedPurpose asOf).established ∧
    (lateAgreement.failedPurpose asOf).established false ∧
    (privateMotive.failedPurpose asOf).established false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem either_contractual_acknowledgment_counts_as_performance_but_the_time_bar_has_its_own_scope :
    (recognition.countsAsPerformance recognized.benefit asOf).established ∧
    (negativeRecognition.countsAsPerformance recognized.benefit asOf).established ∧
    ({recognition with contractualRecognitionActuallyAgreed := .no}.countsAsPerformance recognized.benefit asOf).established false ∧
    (recognized.initialPerformance asOf).established false ∧
    (expiredForRecognition.barsRecovery recognized asOf).established ∧
    (expiredForRecognition.barsRecovery {recognized with attribution := .contractualAcknowledgment negativeRecognition}
      asOf).established false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem a_permanent_defence_distinguishes_limitation_and_does_not_decide_early_performance :
    let payable := {primary with initial := ground}
    let blocked := {review with
      enrichment := payable
      defence := {identifiedDefence with kind := .limitation}
      limitation := expired}
    let ordinaryDefence := {blocked with defence := identifiedDefence,limitation := limitation}
    (ordinaryDefence.recovery .permanentDefence asOf).established ∧
    (blocked.candidate .permanentDefence asOf).established ∧
    (blocked.recovery .permanentDefence asOf).established false ∧
    openGuard ({blocked with limitation.expiry.expired := .disputed}.recovery .permanentDefence asOf) ∧
    (premature.recoveryBar f payable asOf).established ∧
    (premature.interestBar f payable asOf).established ∧
    ({premature with owedAlreadyWhenPerformed := .no}.recoveryBar f primary asOf).established false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem knowing_non_obligation_is_distinct_from_a_moral_duty_and_from_later_information :
    (review.recovery .initialPerformance asOf).established ∧
    (review.candidate .initialPerformance asOf).established ∧
    ({review with knowledge.actuallyKnewThereWasNoDuty := .yes}.recovery .initialPerformance asOf).established false ∧
    openGuard ({review with knowledge := lateKnowledge}.recovery .initialPerformance asOf) ∧
    ({review with
      knowledge.actuallyKnewThereWasNoDuty := .unknown
      ethical.performanceMetSpecificMoralDuty := .yes}.recovery .initialPerformance asOf).established false ∧
    ({review with ethical.performanceMetSpecificDecencyConsideration := .yes}.recovery .initialPerformance asOf).established false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem knowing_initial_impossibility_or_causal_bad_faith_bars_only_the_failed_purpose_route :
    let forPurpose := {review with enrichment := purpose}
    let impossible := {forPurpose with
      obstacle.actuallyImpossibleAtStart := .yes
      obstacle.performerKnewTheImpossibilityAtThatTime := .yes}
    let prevented := {forPurpose with
      interference.actuallyPreventsTheSpecificLegalPurpose := .yes
      interference.violatesGoodFaithInThisRelation := .yes}
    (forPurpose.recovery .failedPurpose asOf).established ∧
    (impossible.candidate .failedPurpose asOf).established ∧
    (impossible.recovery .failedPurpose asOf).established false ∧
    (impossible.recovery .initialPerformance asOf).established ∧
    (prevented.recovery .failedPurpose asOf).established false ∧
    ({prevented with interference.violatesGoodFaithInThisRelation := .no}.recovery .failedPurpose asOf).established ∧
    ({impossible with obstacle.performerKnewTheImpossibilityAtThatTime := .no}.recovery .failedPurpose asOf).established := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private def casePrefix := "enrichment-"
private def finding (id source subject text : String) (condition : Guard)
    (eventAt : Option Tick := none) : Branch String :=
  ⟨casePrefix ++ id,[source],subject,text,condition,eventAt⟩

private def foundations (id text : String) (r : Review := primary) : PackageCase :=
  let subject := r.benefit.key.subject
  let titleEnded := r.groundLoss.elim
    (SuretyAgreement.gap basisLostSource "Beleg für einen wirksamen Wegfall des zugeordneten Titels")
    (fun loss => loss.titleEnded r.initial r.benefit asOf)
  let acknowledgment := match r.attribution with
    | .contractualAcknowledgment agreement => agreement.countsAsPerformance r.benefit asOf
    | _ => Guard.bottom
  ⟨casePrefix ++ id,text,[
    finding "initial-payment" performanceSource subject "Die Leistung hat dem Empfänger den Vorteil ohne rechtlichen Grund verschafft."
      (r.initialPerformance asOf) (some r.benefit.received.atTime),
    finding "other-acquisition" otherAcquisitionSource subject "Der Empfänger hat den Vorteil in sonstiger Weise auf Kosten der bezeichneten Person erlangt."
      (r.initialNonPerformance asOf) (some r.benefit.received.atTime),
    finding "title-ended" basisLostSource subject "Der konkret bezeichnete ursprüngliche Rechtsgrund ist später weggefallen."
      titleEnded,
    finding "later-loss" basisLostSource subject "Der Wegfall der rechtlichen Deckung trägt die Herausgabe des konkret erlangten Vorteils."
      (r.subsequentLoss asOf),
    finding "purpose-failed" purposeSource subject "Der belegte Ausfall des beiderseits festgelegten Leistungszwecks trägt einen Herausgabegrund."
      (r.failedPurpose asOf),
    finding "acknowledgment" acknowledgmentSource subject "Der tatsächlich abgeschlossene Anerkenntnisvertrag gilt als Leistung."
      acknowledgment
  ],some asOf,[],[]⟩

private def limits (id text : String) (caseReview : RecoveryReview := review)
    (basis : RecoveryBasis := .initialPerformance) : PackageCase :=
  let r := caseReview.enrichment
  let f := caseReview.fulfillment
  let subject := r.benefit.key.subject
  let selectedSource := match basis with
    | .initialPerformance => performanceSource
    | .initialNonPerformance => otherAcquisitionSource
    | .subsequentLoss => basisLostSource
    | .failedPurpose => purposeSource
    | .permanentDefence => permanentSource
  ⟨casePrefix ++ id,text,[
    finding "permanent-defence" permanentSource subject
      "Die Leistung zur Erfüllung trotz einer dauerhaften Einrede stützt einen gesetzlichen Rückforderungsgrund."
      (caseReview.candidate .permanentDefence asOf),
    finding "time-bar" timeBarSource subject "Die auf den verjährten Anspruch bezogene Leistung oder Sicherheit fällt unter § 214 Abs. 2."
      (caseReview.limitation.barsRecovery r asOf),
    finding "early-recovery-bar" earlySource subject "Die vorzeitige Leistung auf die bereits bestehende betagte Verbindlichkeit ist von der Rückforderung ausgeschlossen."
      (caseReview.early.recoveryBar f r asOf),
    finding "early-interest-bar" interimInterestSource subject "Aus der vorzeitigen Erfüllung können keine Zwischenzinsen verlangt werden."
      (caseReview.early.interestBar f r asOf),
    finding "positive-knowledge" knowledgeSource subject "Das positive Wissen um die fehlende Leistungspflicht schließt die Rückforderung aus."
      (caseReview.knowledge.established f r asOf),
    finding "moral-duty" moralSource subject "Die Leistung zur Erfüllung der konkret beurteilten sittlichen Pflicht schließt die Rückforderung aus."
      (caseReview.ethical.moralBar f r asOf),
    finding "decency" decencySource subject "Die konkret festgestellte Rücksicht auf den Anstand schließt die Rückforderung aus."
      (caseReview.ethical.decencyBar f r asOf),
    finding "initial-impossibility" impossibleSource subject
      "Die anfängliche Unmöglichkeit und das damalige Wissen schließen den Herausgabegrund aus dem bezweckten Erfolg aus."
      (caseReview.obstacle.bars r asOf),
    finding "bad-faith-interference" interferenceSource subject
      "Die treuwidrige Vereitelung schließt den Herausgabegrund aus dem bezweckten Erfolg aus."
      (caseReview.interference.bars r asOf),
    finding "considered-candidate" selectedSource subject "Die Voraussetzungen des hier ausgewählten Herausgabegrunds sind belegt."
      (caseReview.candidate basis asOf),
    finding "recovery-after-objections" selectedSource subject "Die Rückforderung auf diesem Weg trägt nach Prüfung der konkret erfassten Ausschlussgründe."
      (caseReview.recovery basis asOf)
  ],some asOf,[],[]⟩

private def ordinaryDefence : RecoveryReview := {review with enrichment.initial := ground,defence := identifiedDefence}
private def limitationDefence : RecoveryReview := {ordinaryDefence with
  defence.kind := .limitation
  limitation := expired}
private def impossibility : RecoveryReview := {review with
  enrichment := purpose
  obstacle.actuallyImpossibleAtStart := .yes
  obstacle.performerKnewTheImpossibilityAtThatTime := .yes}
private def interference : RecoveryReview := {review with
  enrichment := purpose
  interference.actuallyPreventsTheSpecificLegalPurpose := .yes
  interference.violatesGoodFaithInThisRelation := .yes}

def package : Package := ⟨"enrichment-grounds-and-bars","Bereicherung und Rückforderung nach §§ 812–815 BGB",[
  foundations "no-initial-ground" "120 Euro wurden der bezeichneten Person als Leistung tatsächlich ohne wirksamen Rechtsgrund zugewendet.",
  foundations "no-receipt" "Die Zahlung war veranlasst, der Zufluss ist ausdrücklich widerlegt." noReceipt,
  foundations "conflicting-receipt" "Zwei Belege widersprechen sich zur Auszahlung desselben Vorteils." contradictsReceipt,
  foundations "unassigned-performance" "Die Zahlung ist dem Antragsteller gegenüber dieser Empfängerperson rechtlich nicht als seine Leistung zugeordnet." unassigned,
  foundations "other-mode-of-acquisition" "Der konkret bezeichnete Vorteil wurde in sonstiger Weise auf Kosten der anspruchstellenden Person erworben." nonPerformance,
  foundations "unclear-initial-ground" "Der Zufluss ist nachgewiesen, ein Rechtsgrund zum Erwerbszeitpunkt bleibt offen."
    {primary with initial.effectiveLegalGroundEstablished := .unknown},
  foundations "later-loss" "Ein zunächst wirksamer Rechtsgrund fällt für den erlangten Vorteil später weg." subsequent,
  foundations "new-ground" "Der alte Titel fällt weg. Eine bereits wirksame Ausgleichsabrede deckt den Vorteil weiterhin." replacedGround,
  foundations "agreed-purpose-fails" "Der bei Leistung vereinbarte Zweck tritt im maßgeblichen Zeitpunkt endgültig nicht ein." purpose,
  foundations "purpose-after-transfer" "Die Vereinbarung stammt zeitlich erst nach der konkret bezeichneten Leistung." lateAgreement,
  foundations "private-motive" "Ein Beteiligter erhoffte sich eine Folge. Die Parteien vereinbarten sie rechtlich nicht." privateMotive,
  foundations "positive-acknowledgment" "Die Parteien erkennen das Bestehen einer konkret bezeichneten Verbindlichkeit vertraglich an." recognized,
  foundations "negative-acknowledgment" "Die Parteien erkennen das Nichtbestehen des konkret bezeichneten Schuldverhältnisses vertraglich an."
    {recognized with attribution := .contractualAcknowledgment negativeRecognition},
  foundations "unilateral-acknowledgment" "Die Akte widerlegt den Abschluss eines Anerkenntnisvertrags."
    {recognized with attribution := .contractualAcknowledgment {recognition with contractualRecognitionActuallyAgreed := .no}},
  limits "permanent-defence" "Bei der tatsächlichen Erfüllung besteht eine andere dauerhaft entgegenstehende Einrede." ordinaryDefence .permanentDefence,
  limits "expired-obligation" "Bei der tatsächlichen Erfüllung war der konkrete Anspruch verjährt. Beide gesetzlichen Wirkungen verwenden denselben Befund."
    limitationDefence .permanentDefence,
  limits "conflicting-limitation" "Ob die bezahlte Verbindlichkeit schon im Zeitpunkt der Leistung verjährt war, ist streitig."
    {limitationDefence with limitation.expiry.expired := .disputed} .permanentDefence,
  limits "prior-payment" "Eine bereits bestehende Schuld wird vor ihrem Fälligkeitstermin tatsächlich erfüllt."
    {ordinaryDefence with early := premature} .permanentDefence,
  limits "known-no-obligation" "Die Person leistet bewusst auf eine nicht bestehende Verpflichtung und weiß das bei der Leistung."
    {review with knowledge.actuallyKnewThereWasNoDuty := .yes},
  limits "subsequent-knowledge" "Die Person erfährt später, dass sie nichts schuldete. Ihre Kenntnis zum Leistungszeitpunkt bleibt offen."
    {review with knowledge := lateKnowledge},
  limits "moral-duty" "Eine konkret beurteilte sittliche Pflicht trägt die erbrachte Leistung. Die Kenntnislage ist offen."
    {review with knowledge.actuallyKnewThereWasNoDuty := .unknown,ethical.performanceMetSpecificMoralDuty := .yes},
  limits "decency" "Die Leistung entspricht einer in diesem Fall rechtlich eingeordneten Rücksicht auf den Anstand."
    {review with ethical.performanceMetSpecificDecencyConsideration := .yes},
  limits "unobstructed-purpose" "Der vereinbarte Erfolg scheitert. Das Scheitern ist weder von Anfang an unvermeidbar noch auf das Einwirken der leistenden Person zurückzuführen."
    {review with enrichment := purpose} .failedPurpose,
  limits "impossibility-known" "Die Person kennt die anfängliche Unmöglichkeit des tatsächlich vereinbarten Erfolgs."
    impossibility .failedPurpose,
  limits "bad-faith-failure" "Die leistende Person verhindert den vereinbarten Erfolg selbst und handelt dabei treuwidrig."
    interference .failedPurpose,
  limits "other-ground-survives" "Die bekannte anfängliche Unmöglichkeit betrifft den vereinbarten Erfolg. Der Fall prüft das daneben fehlende Rechtsfundament."
    impossibility .initialPerformance
]⟩

end GermanLegalLean.BGB.EnrichmentCases
