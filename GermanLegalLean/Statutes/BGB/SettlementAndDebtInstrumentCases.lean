import GermanLegalLean.Statutes.BGB.DebtInstruments

namespace GermanLegalLean.BGB.SettlementAndDebtInstrumentCases

open SettlementAgreements DebtInstruments
open PerformanceBreach (Occurrence)

private def event (name : String) (time : Tick) : Occurrence := ⟨name,time,.yes⟩
private def asOf : Tick := 90
private def parties : Relation := ⟨"Ausgleich nach defekter Presse","Nada","Tim"⟩
private def settlementId : String := "Einigung V24"
private def bargain : Bargain := ⟨settlementId,parties,event "Abschluss V24" 49,
  .legalDisagreement parties .yes,
  ⟨settlementId,parties.first,parties.second,"Verzicht auf neue Presse",.yes⟩,
  ⟨settlementId,parties.second,parties.first,"Tragung verbleibender Reparaturkosten",.yes⟩,.yes,.yes⟩
private def realizationRisk : Bargain :=
  {bargain with originalPosition := .insecureRealization parties "Belegter Aufwendungsersatz P24" .yes}
private def fixedFact : BasisFact :=
  ⟨settlementId,"Die Presse gehörte unstreitig der Partei Tim.",49,.fixedByAgreement .yes,.yes,.yes⟩
private def discovered : FactFile := ⟨[fixedFact],.yes⟩
private def correctlyAssumed : FactFile := ⟨[{fixedFact with differsFromRealityAtConclusion := .no}],.yes⟩
private def complementaryFile : FactFile := ⟨[
  {fixedFact with noDisputeOrUncertaintyHadThePartiesKnown := .unknown},
  {fixedFact with differsFromRealityAtConclusion := .unknown}],.yes⟩
private def openIssue (g : Guard) : Bool := !(g.established || g.established false)

private def instrumentKey : Key := ⟨"Südtor 251",⟨"Verpflichtung P24",parties.subject,parties.second,parties.first⟩⟩
private def issue := event "Maßgebliche Erklärung Südtor 251" 44
private def writing : Form.DeclarationFacts := {actualDocument := .yes,handwrittenNameSignature := .yes}
private def signedPromise : Instrument :=
  ⟨instrumentKey,.independentPromise .yes,issue,instrumentKey.debt.creditor,event "Annahme Südtor 251" 49,
    some (.assessed ⟨issue.name,instrumentKey.debt.creditor,⟨44,46,.yes,.yes⟩,.yes⟩),.signed writing,.yes,.yes,.yes⟩
private def signedAcknowledgment : Instrument := {signedPromise with classification := .acknowledgment .yes}
private def noBasis : IssueBases := {accountingInquiryComplete := .yes,settlementInquiryComplete := .yes}
private def ordinaryPromise : Review := ⟨signedPromise,.nonCommercial instrumentKey .yes,noBasis,.ordinary .yes,asOf⟩
private def ordinaryAcknowledgment : Review := {ordinaryPromise with instrument := signedAcknowledgment}
private def oralAcknowledgment : Review := {ordinaryAcknowledgment with instrument.medium := .onlyOral .yes}

private def account : Accounting :=
  ⟨"Saldierte Abrechnung K03",parties,event "Abrechnung K03 fertiggestellt" 40,.yes,.unknown⟩
private def accountingBasis : IssueBases := {noBasis with accounting := some account}
private def settlementBasis : IssueBases :=
  {noBasis with settlement := some ⟨bargain,correctlyAssumed,.yes,.yes⟩}
private def wrongSettlement : IssueBases :=
  {noBasis with settlement := some ⟨bargain,discovered,.yes,.yes⟩}

private def notarialDetails : SpecialForm := {
  key := instrumentKey
  declaration := issue.name
  legalOrigin := "§ 311b Abs. 1 Satz 1 BGB im ausdrücklich abgegrenzten Verweisfall"
  prescribedFor := .creationOfAcknowledgedDebt instrumentKey.debt
  kind := .notarial
  applicableToThisInstrument := .yes
  formFactsAreForTheLegallyRequiredDeclarations := .yes
  facts := {declarations := .bilateral {} {}, jointNotarialRecording := .yes}
}
private def missingNotary : SpecialForm := {notarialDetails with
  facts := {declarations := .bilateral {} {}
            jointNotarialRecording := .no
            recordedOffer := .no
            judicialSettlement := .no}}
private def ordinaryPaperButNoNotary : Review := {ordinaryAcknowledgment with form := .special missingNotary}
private def giftPromiseForm : SpecialForm := {notarialDetails with
  legalOrigin := "§ 518 Abs. 1 Satz 2 BGB im ausdrücklich abgegrenzten Schenkungsfall"
  prescribedFor := .promiseItself}
private def electronicPromise : Review := {ordinaryPromise with instrument.medium := .electronic .yes}
private def electronicAcknowledgment : Review := {ordinaryAcknowledgment with instrument.medium := .electronic .yes}
private def conflictingWrittenForm : SpecialForm := {notarialDetails with
  legalOrigin := "§ 492 Abs. 1 BGB im abgegrenzten Verweisfall eines Immobiliar-Verbraucherdarlehens"
  kind := .written
  facts := {declarations := .bilateral writing writing, samePaperDocument := .yes}}

set_option maxRecDepth 22000
set_option maxHeartbeats 30000000

theorem mutual_concessions_require_a_real_dispute_or_uncertain_realization :
    (bargain.isSettlement asOf).established ∧
    (realizationRisk.isSettlement asOf).established ∧
    (realizationRisk.originalPosition.realizationUncertain realizationRisk.relation).established ∧
    ({bargain with secondContribution.legallyConcededToResolveThisMatter := .no}.isSettlement asOf).established false ∧
    openIssue ({bargain with originalPosition := .unknown}.isSettlement asOf) := by decide

theorem false_fixed_premise_and_a_causal_counterfactual_are_both_required :
    (discovered.invalidUnder779 bargain asOf).established ∧
    (complementaryFile.invalidUnder779 bargain asOf).established ∧
    ({discovered with premises := [{fixedFact with role := .itselfDisputed .yes}]}.invalidUnder779 bargain asOf).established false ∧
    ({discovered with premises := [{fixedFact with noDisputeOrUncertaintyHadThePartiesKnown := .no}]}.invalidUnder779 bargain asOf).established false ∧
    openIssue ({discovered with premises := [fixedFact,{fixedFact with differsFromRealityAtConclusion := .no}]}.invalidUnder779 bargain asOf) := by decide

theorem traditional_writing_is_assessed_on_the_operating_declaration_not_both_signatures :
    (ordinaryPromise.formSatisfied .independentPromise).established ∧
    (ordinaryAcknowledgment.formSatisfied .acknowledgment).established ∧
    (ordinaryPromise.ordinaryWritingRequired .independentPromise).established ∧
    (ordinaryAcknowledgment.ordinaryWritingRequired .acknowledgment).established ∧
    ({ordinaryPromise with instrument.classification := .other .yes}.formSatisfied .independentPromise).established false ∧
    ({ordinaryPromise with instrument.recipient := "Anderer Schuldgläubiger", instrument.received := none}.formSatisfied .independentPromise).established false := by decide

theorem electronic_issue_fails_in_the_ordinary_route_but_the_borrowers_trading_case_is_separate :
    (electronicPromise.electronicBar .independentPromise).established ∧
    (electronicPromise.formSatisfied .independentPromise).established false ∧
    (electronicAcknowledgment.electronicBar .acknowledgment).established ∧
    (electronicAcknowledgment.formSatisfied .acknowledgment).established false ∧
    ({electronicAcknowledgment with commercial := .transactional instrumentKey .yes}.formSatisfied .acknowledgment).established ∧
    ({electronicAcknowledgment with commercial := .transactional instrumentKey .yes}.electronicBar .acknowledgment).established false := by decide

theorem accounting_and_settlement_must_supply_the_ground_for_this_particular_declaration :
    ({oralAcknowledgment with basis := accountingBasis}.accountingExemption .acknowledgment).established ∧
    ({oralAcknowledgment with basis := accountingBasis}.formSatisfied .acknowledgment).established ∧
    ({oralAcknowledgment with basis := settlementBasis}.settlementExemption .acknowledgment).established ∧
    ({oralAcknowledgment with basis := wrongSettlement}.settlementExemption .acknowledgment).established false ∧
    (oralAcknowledgment.formSatisfied .acknowledgment).established false ∧
    openIssue ({oralAcknowledgment with basis := {}}.formSatisfied .acknowledgment) := by decide

theorem independently_prescribed_form_survives_the_accounting_and_commercial_exceptions :
    (ordinaryPaperButNoNotary.specialRequirement .acknowledgment).established ∧
    ({ordinaryPaperButNoNotary with basis := accountingBasis}.accountingExemption .acknowledgment).established ∧
    ({ordinaryPaperButNoNotary with basis := accountingBasis}.formSatisfied .acknowledgment).established false ∧
    ({ordinaryPaperButNoNotary with commercial := .transactional instrumentKey .yes}.formSatisfied .acknowledgment).established false ∧
    ({ordinaryPaperButNoNotary with basis := accountingBasis}.formDefect .acknowledgment).established ∧
    openIssue ({oralAcknowledgment with form := .special notarialDetails}.formSatisfied .acknowledgment) ∧
    openIssue ({electronicAcknowledgment with form := .special conflictingWrittenForm}.formSatisfied .acknowledgment) ∧
    ({ordinaryPromise with form := .special giftPromiseForm}.specialRequirement .independentPromise).established ∧
    ({ordinaryAcknowledgment with
      form := .special notarialDetails
      instrument.medium := .officialEquivalent notarialDetails.facts .yes}.formSatisfied .acknowledgment).established := by decide

private def branch (suffix source subject outcome : String) (guard : Guard) : Branch String :=
  ⟨"settlement-and-debt-" ++ suffix,[source],subject,outcome,guard,none⟩

private def settlementCase (id story : String) (b : Bargain := bargain) (file : FactFile := discovered) : PackageCase := ⟨
  "settlement-and-debt-" ++ id,story,[
    branch "settlement" mutualSettlementSource b.identifier
      "Der bezeichnete Vertrag beseitigt einen bestehenden Streit oder eine Ungewissheit durch gegenseitiges Nachgeben."
      (b.isSettlement asOf),
    branch "realization" realizationRiskSource b.identifier
      "Die belegte Unsicherheit über die Verwirklichung des konkreten Anspruchs ist der Ungewissheit über sein Bestehen gleichgestellt."
      (.all [b.isSettlement asOf,b.originalPosition.realizationUncertain b.relation]),
    branch "invalid-fixed-premise" mistakenBasisSource b.identifier
      "Der Vergleich ist wegen einer kausal erheblichen falschen Tatsachengrundlage nach § 779 Abs. 1 unwirksam."
      (file.invalidUnder779 b asOf)
  ],some asOf,[],[]⟩

private def formCase (id story : String) (r : Review) (kind : Kind) : PackageCase :=
  let subject := r.instrument.key.agreement
  ⟨"settlement-and-debt-" ++ id,story,[
    branch "writing" kind.writingSource subject "Für die maßgebliche Erteilung greift die allgemeine gesetzliche Schriftform."
      (r.ordinaryWritingRequired kind),
    branch "electronic" kind.electronicSource subject "Die festgestellte elektronische Erteilung genügt der anwendbaren Grundform nicht."
      (r.electronicBar kind),
    branch "special" kind.specialSource subject "Die für das konkret bezeichnete Geschäft vorgeschriebene besondere Form ist zu beachten."
      (r.specialRequirement kind),
    branch "completed-form" kind.writingSource subject "Die geprüften Formanforderungen des konkret bezeichneten Vertrags sind erfüllt."
      (r.formSatisfied kind),
    branch "form-defect" kind.writingSource subject "Das konkret eingeordnete Schuldinstrument weist einen belegten Mangel der geprüften Form auf."
      (r.formDefect kind),
    branch "accounting" accountingExemptionSource subject
      "Die einschlägige Abrechnung lässt die allgemeine Schriftform der Erteilung entfallen." (r.accountingExemption kind),
    branch "agreement" settlementExemptionSource subject
      "Die Erteilung im bezeichneten Vergleich lässt die allgemeine Schriftform entfallen." (r.settlementExemption kind)
  ],some r.asOf,[],[]⟩

def package : Package := ⟨"settlement-and-debt-instruments","Vergleich, Schuldversprechen und Schuldanerkenntnis nach §§ 779–782 BGB",[
  settlementCase "false-assumed-fact" "Zwei Parteien geben nach. Eine im Vertrag als feststehend behandelte Tatsache ist nachweislich falsch und bei richtiger Kenntnis wäre der Streit nicht entstanden.",
  settlementCase "one-sided-concession" "Nur eine Partei gibt nach. Ein gegenseitiger Vergleich ist in diesem Fall nicht belegt."
    {bargain with secondContribution.legallyConcededToResolveThisMatter := .no},
  settlementCase "underlying-claim-realization" "Beide Parteien legen die Unsicherheit der Verwirklichung einer bestimmten Forderung durch gegenseitiges Nachgeben bei."
    realizationRisk correctlyAssumed,
  settlementCase "fact-in-dispute" "Die als falsch beurteilte Annahme war gerade Gegenstand des Streits."
    (file := {discovered with premises := [{fixedFact with role := .itselfDisputed .yes}]}),
  settlementCase "different-dispute-would-exist" "Die falsche Annahme steht fest. Auch bei richtiger Kenntnis wäre der Streit entstanden."
    (file := {discovered with premises := [{fixedFact with noDisputeOrUncertaintyHadThePartiesKnown := .no}]}),
  settlementCase "conflicting-witnesses" "Zwei Belege widersprechen sich für dieselbe untersuchte Tatsache."
    (file := {discovered with premises := [fixedFact,{fixedFact with differsFromRealityAtConclusion := .no}]}),
  settlementCase "complementary-witnesses" "Für dieselbe Tatsache belegt eine Akte die Abweichung und eine zweite deren Bedeutung für die Entstehung des Streits."
    (file := complementaryFile),
  formCase "signed-promise" "Die maßgebliche Erklärung ist eigenhändig unterzeichnet, dem Gläubiger zugegangen und als selbständiges Schuldversprechen angenommen."
    ordinaryPromise .independentPromise,
  formCase "ordinary-electronic-promise" "Das private Schuldversprechen wurde ausschließlich elektronisch erteilt. Keine einschlägige Ausnahme."
    electronicPromise .independentPromise,
  formCase "ordinary-electronic-acknowledgment" "Ein privates Schuldanerkenntnis wurde ausschließlich elektronisch erteilt. Andere Ausnahmetatbestände sind ausgeschlossen."
    electronicAcknowledgment .acknowledgment,
  formCase "trading-acknowledgment" "Belegtes Handelsgeschäft auf Seiten des Erklärenden, elektronische Erteilung und kein Anwendungsfall besonderer Form."
    {electronicAcknowledgment with commercial := .transactional instrumentKey .yes} .acknowledgment,
  formCase "ordinary-oral-acknowledgment" "Nur mündliche private Erteilung. Belegte Abwesenheit von Vergleich und Abrechnung."
    oralAcknowledgment .acknowledgment,
  formCase "oral-debt-after-accounting" "Ein bestimmtes Schuldanerkenntnis wird aufgrund der ihm nachweislich zugrunde liegenden Abrechnung mündlich erteilt."
    {oralAcknowledgment with basis := accountingBasis} .acknowledgment,
  formCase "oral-debt-during-settlement" "Ein mündliches Anerkenntnis ist Teil einer konkret geprüften Einigung."
    {oralAcknowledgment with basis := settlementBasis} .acknowledgment,
  formCase "oral-debt-ineffective-settlement" "Das mündliche Anerkenntnis ist ausdrücklich Teil einer rechtsfehlerhaften Einigung. Deren Grundlage scheitert an § 779 Abs. 1."
    {oralAcknowledgment with basis := wrongSettlement} .acknowledgment,
  formCase "statutory-form-still-required" "Die Abrechnung nimmt die Schriftform. Die für das zugrunde liegende Geschäft erforderliche besondere Form ist beim Anerkennungsvertrag ausdrücklich nicht gewahrt."
    {ordinaryPaperButNoNotary with basis := accountingBasis} .acknowledgment,
  formCase "statutory-form-proved" "Die anerkannte Schuld und die gesetzlich bestimmte besondere Form sind zugeordnet. Der Anerkennungsvertrag ist notariell beurkundet."
    {ordinaryAcknowledgment with form := .special notarialDetails,instrument.medium := .officialEquivalent notarialDetails.facts .yes}
    .acknowledgment,
  formCase "promise-gift-form" "Die für dieses schenkweise erteilte Schuldversprechen vorgeschriebene Beurkundung ist belegt."
    {ordinaryPromise with form := .special giftPromiseForm,instrument.medium := .officialEquivalent giftPromiseForm.facts .yes}
    .independentPromise,
  formCase "oral-and-notarial-file" "Zwei Unterlagen derselben Anerkennung bezeichnen die maßgebliche Erteilung als ausschließlich mündlich und als gesetzlich beurkundet."
    {oralAcknowledgment with form := .special notarialDetails} .acknowledgment,
  formCase "electronic-and-paper-file" "Die maßgebliche Anerkennung ist in einer Akte als rein elektronisch und in einer anderen als auf Papier beiderseits eigenhändig unterzeichnet belegt."
    {electronicAcknowledgment with form := .special conflictingWrittenForm} .acknowledgment,
  formCase "form-basis-not-known" "Mündliche Erteilung ist belegt. Eine dazu gehörende Abrechnung oder ein Vergleich sind noch unaufgeklärt."
    {oralAcknowledgment with basis := {}} .acknowledgment
]⟩

end GermanLegalLean.BGB.SettlementAndDebtInstrumentCases
