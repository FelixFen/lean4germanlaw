import GermanLegalLean.Statutes.BGB.BearerPaperCancellation

namespace GermanLegalLean.BGB.BearerPaperProcedureCases

open BearerDebtInstruments BearerDebtPerformance
open BearerPaperReplacement BearerPaperCancellation
open PerformanceBreach (Occurrence)

private def asOf : Tick := 90
private def key : Key := ⟨"IH-9132","Emre","Ausgabe 201 B"⟩
private def event (id : String) (time : Tick) : Occurrence := ⟨id,time,.yes⟩
private def paper : Instrument := ⟨key,event "Ausstellung IH-9132" 10,.handwrittenName .yes,.ordinary .yes,
  .money "EUR",.found 50,.yes,.yes,.yes,.yes⟩
private def circulated : Circulation := ⟨key,event "Begebung IH-9132" 24,.withWill .yes,.yes,.unknown⟩
private def possession (time : Tick) : Holding := ⟨key,"Ava",time,.yes,.yes⟩
private def tears : Damage := ⟨key,event "Beschädigung der Urkunde" 40,.damage,55,.yes,.yes,.yes,.yes,.yes,.unknown⟩
private def alternativeMarked : Damage := {tears with kind := .disfigurement}
private def request : Demand := ⟨key,possession 55,key.issuer,event "Verlangen der Ersatzurkunde" 55,.yes,.yes,
  some ⟨key,"Ava",key.issuer,event "Original als Gegenleistung angeboten" 62,.tender,.yes,.yes,.unknown⟩⟩
private def estimate : ReplacementEstimate := ⟨key,request.asserted.name,"Ava",.yes,.found 3500⟩

private def missing : Loss := ⟨key,possession 34,event "Original abhanden gekommen" 45,.missing,.yes,.yes,.unknown,
  .missingThrough 100 .yes⟩
private def destruction : Loss := {missing with kind := .destroyed,laterLocation := .unknown}
private def rediscovered : Loss := {missing with
  laterLocation := .recovered key (event "Original wieder aufgefunden" 70) .yes .yes}
private def terms : CancellationTerms := ⟨key,.bearerDebt .no .no,.noDeviation .yes⟩
private def application : Application := ⟨key,"Aufgebot 100 X","Ava","Amtsgericht Musterstadt",
  event "Antrag auf Kraftloserklärung" 60,.yes,.yes,.yes,.yes,.yes,.unknown⟩
private def judicialOrder : Annulment := ⟨key,application.proceeding,application.court,application.applicant,
  event "Ausschließungsbeschluss 100 X" 72,.yes,.yes,.unknown⟩
private def prohibit : PaymentBan := ⟨key,application.proceeding,application.court,application.applicant,
  event "Antrag auf Zahlungssperre" 62,event "Gerichtliche Zahlungssperre" 66,key.issuer,
  .yes,.yes,.yes,.duringProceeding .unknown,.unknown⟩
private def preliminary : PaymentBan := {prohibit with
  requested := event "Eigenständiger Vorantrag" 52
  issued := event "Gerichtliche Voranordnung der Sperre" 54
  timing := .priorToProceeding .yes .unknown}
private def information : AssistanceRequest := ⟨key,"Ava",key.issuer,event "Auskunft verlangt" 55,
  .information,.publicNotice,.yes,.unknown⟩
private def certificate : AssistanceRequest := ⟨key,"Ava",key.issuer,event "Zeugnis verlangt" 58,
  .certificate,.paymentBan,.yes,.unknown⟩
private def recoveredThroughProcedure : SubstitutionRequest := ⟨key,"Ava",key.issuer,judicialOrder.decision.name,
  event "Ersatz wegen Kraftloserklärung verlangt" 77,.yes,.unknown⟩
private def openIssue (g : Guard) : Bool := !(g.established || g.established false)

set_option maxRecDepth 18000
set_option maxHeartbeats 35000000

theorem damaged_paper_needs_both_content_and_identification_and_the_right_document_for_surrender :
    (request.dueAgainstSurrender paper circulated tears asOf).established ∧
    (request.dueAgainstSurrender paper circulated alternativeMarked asOf).established ∧
    (request.dueAgainstSurrender paper circulated {tears with identificationMarksStillRecognizableWithCertainty := .no}
      asOf).established false ∧
    (request.dueAgainstSurrender paper circulated {tears with materialContentStillRecognizableWithCertainty := .no}
      asOf).established false ∧
    openIssue ({request with surrender := none}.dueAgainstSurrender paper circulated tears asOf) := by decide

theorem replacement_cost_can_be_quantified_separately_and_previous_damage_can_remain_relevant_after_issuance :
    (estimate.advance request paper circulated tears asOf).2 = some 3500 ∧
    (estimate.advance request paper circulated {tears with changed := event "Schaden vor Begebung" 19} asOf).2 = some 3500 ∧
    (estimate.advance request paper circulated {tears with changed := event "Vor der Ausfertigung" 5} asOf).2 = none ∧
    (estimate.advance {request with surrender := none} paper circulated tears asOf).2 = some 3500 ∧
    ({estimate with holder := "Fremde Inhaberin"}.advance request paper circulated tears asOf).2 = none := by decide

theorem the_procedure_exceptions_distinguish_the_three_coupons_and_the_combined_sight_condition :
    (maySeekAnnulment paper circulated missing terms asOf).established ∧
    (maySeekAnnulment paper circulated destruction terms asOf).established ∧
    (maySeekAnnulment paper circulated missing {terms with kind := .interestCoupon} asOf).established false ∧
    (maySeekAnnulment paper circulated missing {terms with kind := .annuityCoupon} asOf).established false ∧
    (maySeekAnnulment paper circulated missing {terms with kind := .profitShareCoupon} asOf).established false ∧
    (maySeekAnnulment paper circulated missing {terms with kind := .bearerDebt .yes .yes} asOf).established false ∧
    (maySeekAnnulment paper circulated missing {terms with kind := .bearerDebt .yes .no} asOf).established ∧
    (maySeekAnnulment paper circulated missing {terms with kind := .bearerDebt .no .yes} asOf).established ∧
    (maySeekAnnulment paper circulated missing {terms with terms := .excludesProcedure "Ausschluss in IH-9132" .yes}
      asOf).established false ∧
    (maySeekAnnulment paper circulated rediscovered terms 69).established ∧
    (maySeekAnnulment paper circulated rediscovered terms 70).established false ∧
    (application.regular paper circulated rediscovered terms asOf).established := by decide

theorem the_application_and_the_annulment_order_have_separate_substantive_and_procedural_evidence :
    (application.regular paper circulated missing terms asOf).established ∧
    ({application with oathOffered := .no}.regular paper circulated missing terms asOf).established false ∧
    (judicialOrder.effective application paper 67 cancellationSource).established false ∧
    (judicialOrder.effective application paper asOf cancellationSource).established ∧
    openIssue ({judicialOrder with key.document := "Fremdes Blatt"}.effective application paper asOf cancellationSource) := by decide

theorem only_the_certificate_carries_its_cost_and_actual_court_prohibition_needs_its_own_request :
    (information.owed paper circulated missing asOf).established ∧
    (information.certificateCosts paper circulated missing asOf).established false ∧
    (certificate.owed paper circulated missing asOf).established ∧
    (certificate.certificateCosts paper circulated missing asOf).established ∧
    (prohibit.applies application paper 59).established false ∧
    (prohibit.applies application paper asOf).established ∧
    (preliminary.applies application paper 56).established ∧
    (preliminary.applies application paper 53).established false ∧
    ({prohibit with specificallyRequestedByTheNamedApplicant := .no}.applies application paper asOf).established false := by decide

theorem the_identified_applicant_can_seek_a_replacement_and_keep_the_independent_claim_from_the_paper :
    (recoveredThroughProcedure.replacement paper application judicialOrder asOf).established ∧
    (recoveredThroughProcedure.costs paper application judicialOrder asOf).established ∧
    (judicialOrder.retainsClaimForSuccessfulApplicant application paper asOf).established ∧
    (recoveredThroughProcedure.replacement paper application judicialOrder 67).established false ∧
    openIssue ({recoveredThroughProcedure with requester := "Anderer früherer Inhaber"}.replacement
      paper application judicialOrder asOf) := by decide

private def prefixId := "bearer-paper-procedure-"
private def out (name source target wording : String) (g : Guard) (tick : Option Tick := none) : Branch String :=
  ⟨prefixId ++ name,[source],target,wording,g,tick⟩

private def damageCase (id story : String) (d : Damage := tears) (r : Demand := request) : PackageCase :=
  let (g,amount) := estimate.advance r paper circulated d asOf
  ⟨prefixId ++ id,story,[
    out "replacement-claim" replacementSource key.document "Die konkrete Ersatzurkunde kann gegen Aushändigung des Originals verlangt werden."
      (r.dueAgainstSurrender paper circulated d asOf),
    out "replacement-cost-burden" replacementCostSource r.holder.holder "Der Inhaber trägt die Kosten der verlangten Ersatzurkunde und hat sie vorzuschießen."
      (r.costBurden paper circulated d asOf),
    out "advance-amount" replacementCostSource r.holder.holder
      (amount.elim "Die bezifferbare Höhe des Vorschusses ist gesondert zu prüfen." (fun n => s!"Der belegte Vorschuss beträgt {n} Cent.")) g
  ],some asOf,[],[]⟩

private def cancellationCase (id story : String) (x : CancellationTerms := terms) (l : Loss := missing)
    (a : Application := application) (atTime : Tick := asOf) (order : Option Annulment := none) : PackageCase :=
  let ordered := match order with
    | some o => o.effective a paper atTime cancellationSource
    | none => SuretyAgreement.gap cancellationSource "Tatsächlich ergangener und rechtlich wirksamer Ausschließungsbeschluss"
  ⟨prefixId ++ id,story,[
    out "statutory-exclusion" exceptionsSource key.document "Die Art der Urkunde fällt unter den gesetzlichen Ausschluss des Aufgebots."
      (x.kind.excluded),
    out "eligible-procedure" cancellationSource key.document "Für die konkrete verlorene oder vernichtete Urkunde kommt das Aufgebot in Betracht."
      (maySeekAnnulment paper circulated l x atTime),
    out "application" cancellationSource a.proceeding "Der Antrag erfüllt die modellierten formellen Voraussetzungen des Aufgebotsverfahrens."
      (a.regular paper circulated l x atTime),
    out "effective-order" cancellationSource a.proceeding "Ein operativer gerichtlicher Ausschließungsbeschluss für diese Urkunde ist nachgewiesen."
      ordered (if ordered.established then order.map (·.decision.atTime) else none)
  ],some atTime,[],[]⟩

private def helpCase (id story : String) (r : AssistanceRequest) (moment : Tick) (ban : PaymentBan := prohibit) : PackageCase :=
  ⟨prefixId ++ id,story,[
    out "owed-assistance" r.kind.source key.document "Der Aussteller schuldet der konkret berechtigten früheren Inhaberin die erforderliche Auskunft oder das Zeugnis."
      (r.owed paper circulated missing moment),
    out "certificate-costs" certificateCostSource r.byFormerHolder "Die frühere Inhaberin trägt die Kosten des benötigten Zeugnisses und hat sie vorzuschießen."
      (r.certificateCosts paper circulated missing moment),
    out "ban" informationSource key.document "Eine eigenständig beantragte und erlassene gerichtliche Zahlungssperre ist belegt."
      (ban.applies application paper moment)
  ],some moment,[],[]⟩

private def substitutionCase (id story : String) (r : SubstitutionRequest := recoveredThroughProcedure)
    (moment : Tick := asOf) : PackageCase := ⟨prefixId ++ id,story,[
  out "after-annulment" substitutionSource key.document "Die erfolgreiche Antragstellerin kann nach Kraftloserklärung eine neue Schuldverschreibung verlangen."
    (r.replacement paper application judicialOrder moment),
  out "underlying-claim" continueClaimSource key.document "Die Rechte aus der Urkunde können aufgrund des Beschlusses eigenständig geltend gemacht werden."
    (judicialOrder.retainsClaimForSuccessfulApplicant application paper moment),
  out "replacement-cost" substitutionCostSource r.requester "Die erfolgreiche Antragstellerin trägt und bevorschusst die Kosten der verlangten Ersatzurkunde."
    (r.costs paper application judicialOrder moment)
],some moment,[],[]⟩

def package : Package := ⟨"bearer-paper-procedure","Ersatzurkunde und Kraftloserklärung nach §§ 798–800 BGB",[
  damageCase "damage-recognizable" "Das beschädigte Original ist umlaufuntauglich, sein Inhalt und seine Kennzeichen sind sicher erkennbar. Der Vorschuss beträgt 35 Euro.",
  damageCase "disfigured-recognizable" "Die Verunstaltung macht das bezeichnete Original umlaufuntauglich. Beide Identitätsnachweise sind gesichert." alternativeMarked,
  damageCase "damage-before-circulation" "Das ausgefertigte Papier wird vor seiner tatsächlichen Begebung beschädigt. Der Schaden und seine Folge bestehen beim späteren Verlangen fort."
    {tears with changed := event "Schaden vor Begebung" 19},
  damageCase "identifier-missing" "Der wesentliche Inhalt ist sicher erkennbar. Die Unterscheidungsmerkmale sind nachweislich nicht mehr sicher zu erkennen."
    {tears with identificationMarksStillRecognizableWithCertainty := .no},
  damageCase "no-surrender-yet" "Das Ersatzverlangen und der erforderliche Vorschuss sind belegt. Die Aushändigung der beschädigten Urkunde ist offen."
    (r := {request with surrender := none}),
  cancellationCase "lost-before-order" "Das Original ist abhandengekommen und der ordnungsgemäße Antrag liegt vor. Der konkret dokumentierte Beschluss ergeht erst später."
    (atTime := 67) (order := some judicialOrder),
  cancellationCase "destroyed-and-annulled" "Das Original ist vernichtet. Die erfolgreiche Antragstellerin hat einen wirksam gewordenen Ausschließungsbeschluss erwirkt."
    (l := destruction) (order := some judicialOrder),
  cancellationCase "original-rediscovered" "Das Original ist nach dem Antrag wieder aufgefunden worden. Die frühere Antragssituation und die Lage danach werden getrennt geprüft."
    (l := rediscovered),
  cancellationCase "interest-coupon" "Das verlorene Papier ist ein Zinsschein." {terms with kind := .interestCoupon},
  cancellationCase "annuity-coupon" "Das verlorene Papier ist ein Rentenschein." {terms with kind := .annuityCoupon},
  cancellationCase "profit-coupon" "Das verlorene Papier ist ein Gewinnanteilschein." {terms with kind := .profitShareCoupon},
  cancellationCase "interest-free-sight-paper" "Das Original ist auf Sicht zahlbar und unverzinslich." {terms with kind := .bearerDebt .yes .yes},
  cancellationCase "interest-bearing-sight-paper" "Das Papier ist auf Sicht zahlbar, trägt aber Zinsen." {terms with kind := .bearerDebt .yes .no},
  cancellationCase "interest-free-term-paper" "Die Urkunde ist unverzinslich und nachweislich nicht auf Sicht zahlbar." {terms with kind := .bearerDebt .no .yes},
  cancellationCase "procedure-excluded-in-text" "Die Originalurkunde enthält eine wirksame abweichende Ausschlussbestimmung."
    {terms with terms := .excludesProcedure "Ausschluss in IH-9132" .yes},
  cancellationCase "missing-oath-offer" "Der Antrag nennt das konkrete verlorene Original. Das Angebot einer eidesstattlichen Versicherung fehlt ausdrücklich." (a := {application with oathOffered := .no}) (atTime := 67),
  helpCase "information-no-certificate-cost" "Die frühere Inhaberin verlangt notwendige Auskunft zur Erlangung des Aufgebots. Ein Zeugnis und ein gerichtliches Zahlungsverbot liegen am Prüfzeitpunkt nicht vor."
    information 59,
  helpCase "certificate-before-payment-ban" "Ein Zeugnis für die beantragte Zahlungssperre ist erforderlich. Der gerichtliche Erlass liegt noch in der Zukunft." certificate 64,
  helpCase "certificate-and-subsequent-ban" "Das erforderliche Zeugnis und das eigenständig beantragte und erlassene gerichtliche Zahlungsverbot sind getrennt belegt." certificate asOf,
  helpCase "preliminary-payment-ban" "Die gerichtliche Zahlungssperre wird zunächst eigenständig beantragt und angeordnet. Das Aufgebot wird erst später beantragt."
    information 56 preliminary,
  substitutionCase "substitution-after-order" "Die erfolgreiche Antragstellerin fordert nach wirksamer Kraftloserklärung ein neues Original.",
  substitutionCase "substitution-before-order" "Der Beschluss ergeht erst nach dem Prüfzeitpunkt." (moment := 67),
  substitutionCase "wrong-applicant" "Eine andere frühere Inhaberin verlangt Ersatz, obwohl sie den Beschluss nicht erwirkt hat."
    {recoveredThroughProcedure with requester := "Andere Inhaberin"}
]⟩

end GermanLegalLean.BGB.BearerPaperProcedureCases
