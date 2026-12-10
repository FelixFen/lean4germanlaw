import GermanLegalLean.Statutes.BGB.ConstructionSecurityConsequences

namespace GermanLegalLean.BGB.ConstructionPerformanceSecurityCases

open AvoidanceGrounds (Moment)
open ConstructionPerformanceSecurity
open ConstructionSecurityConsequences
open ConstructionTerminationForm.Examples (construction date letter project review)
open WorkContracts (Review caseFor finding)
open WorkTermination (Notice FeeSplit DeductionAccount)

def time (d : Std.Time.Day.Ordinal) : Tick := (date d).tick?.getD 0
def regime : Regime := ⟨construction,.no,.no,.no,.no,.otherConfirmed,.no,.no⟩
def consumer : Regime := {regime with customerConsumer := .yes, protectedContract := .consumerConstruction .yes}
def managedConsumer : Regime := {consumer with authorizedFinancingManager := .yes, actuallyManagedByThatPerson := .yes}
def publicEstate : Regime := {regime with separatePublicEstate := .yes, insolvencyLegallyUnavailable := .yes}
def claimName := "Bauvergütung B41"
def item (name : String) (basis : ComponentKind) (amount : Nat) : FeeComponent :=
  ⟨project,claimName,name,basis,.yes,.found amount⟩
def undisputed : Offset := ⟨project,claimName,"Zuordnungsforderung E15",review.asOf,.yes,.yes,.no,.found 15000⟩
def contested : Offset := ⟨project,claimName,"Gegenforderung E17",review.asOf,.yes,.no,.no,.found 20000⟩
def demand : SecurityDemand := ⟨claimName,
  [item "Hauptvertrag" .original 100000,item "Nachtrag" (.additional "N1") 20000,
   item "Ersatz statt Vergütung" (.substitute "Frühere Preisposition R7") 15000],
  [undisputed,contested],.yes,.yes,.yes,.yes⟩
def bank : Instrument := ⟨project,claimName,"Garantie G11","Bank W",.bank .yes,.guarantee,.occurred (date 8),
  .yes,.found 132000,.subjectTo .yes .yes⟩
def recognized : BankPayment := ⟨project,bank.id,claimName,bank.providerId,.acknowledged .yes,.found 70000,.yes⟩
def court : BankPayment := {recognized with linkedAuthority := .provisionalJudgment .yes .yes}
def delivered : ReceivedSecurity := ⟨bank,.occurred (date 9),.yes,.yes,.found 60000,.yes⟩
def annualReview : Review := {review with asOf := WorkContracts.Examples.day 2032 8 10}
def atAnnual : SecurityDemand := {demand with offsets := [{undisputed with assessedAt := annualReview.asOf},
  {contested with assessedAt := annualReview.asOf}]}
def cost : AnnualCost := ⟨project,bank.id,"Ein abgeschlossenes Sicherungsjahr",.occurred (date 9),
  .occurred (WorkContracts.Examples.day 2032 8 9),(1,1),.found 132000,.found 4100,.yes,.yes,.no,.unknown⟩
def deadline : SecurityDeadline := ⟨project,claimName,"Aufforderung S14",.occurred (date 5),.found (date 11),.yes,.yes,.yes⟩
def workNotice : Notice := ⟨⟨project,.whole⟩,letter.notice,project.contractor,project.customer,.occurred (date 12),
  some (.assessed ⟨letter.notice,project.customer,⟨time 12,time 13,.yes,.yes⟩,.yes⟩),.unknown,.onReceipt,
  .yes,.yes,.yes,.yes⟩
def cancellation : SecurityTermination := ⟨workNotice,letter,claimName,deadline.request,.yes,.yes⟩
def price : FeeSplit := ⟨workNotice.key,letter.notice,time 13,.found ⟨175000,150000,25000⟩,.yes⟩
def credit (n : Nat) : WorkTermination.Credit := ⟨.found n,.yes⟩
def documented : DeductionAccount :=
  ⟨workNotice.key,letter.notice,time 13,credit 12000,credit 5000,credit 2000,.yes⟩
def precise : SecuritySettlement := ⟨price,.documented documented⟩
def presumption : SecuritySettlement := ⟨price,.noCounterproofAfterReview .yes⟩
def clause : Divergence := ⟨project,"Klausel V4",.occurred (date 3),.yes⟩

def securedReview := ConstructionMortgageClaim.Examples.review
def mortgageDemand := ConstructionMortgageClaim.Examples.demand
def securedRegime : Regime := {regime with basis := mortgageDemand.basis}
def localSecurity : SecurityDemand :=
  ⟨mortgageDemand.debt.id,[⟨securedReview.ref,mortgageDemand.debt.id,"Ausstehendes Hauptentgelt",.original,.yes,.found 930000⟩],
    [],.yes,.yes,.no,.no⟩
def localGuarantee : Instrument := {bank with
  contract := securedReview.ref
  demand := localSecurity.id
  offered := .occurred (ConstructionMortgageClaim.Examples.date 23)
  amountCents := .found 120000}
def locallyObtained : ReceivedSecurity := ⟨localGuarantee,.occurred (ConstructionMortgageClaim.Examples.date 25),.yes,.yes,.found 120000,.yes⟩

def openIssue (a : Guard) : Bool := !(a.established || a.established false)

set_option maxRecDepth 8192
set_option maxHeartbeats 25000000

theorem net_unpaid_fee_and_ten_percent_use_only_the_qualified_counterclaims :
    demand.netPrincipal regime review = some 120000 ∧
    demand.totalHundredths regime review = some 13200000 ∧
    (demand.despitePerformance regime review).established ∧
    ({demand with performanceRemainsDemandable := .no}.despitePerformance regime review).established ∧
    ({demand with acceptedWork := .no}.despitePerformance regime review).established ∧
    ({demand with parts := demand.parts ++ [item "Frühere Preisposition R7" .original 15000]}.demandable
      regime review).established false ∧
    ({demand with offsets := [undisputed,{contested with establishedByFinalDecision := .yes}]}.netPrincipal regime review) =
      some 100000 ∧
    ({demand with offsets := [undisputed,{contested with undisputed := .unknown}]}.netPrincipal regime review) = none :=
  by decide

theorem public_and_consumer_exclusions_and_financing_manager_are_independent :
    (publicEstate.publicExcluded review).established ∧
    (demand.demandable publicEstate review).established false ∧
    (consumer.consumerExcluded review).established ∧
    (demand.demandable consumer review).established false ∧
    (managedConsumer.managerException review).established ∧
    (demand.demandable managedConsumer review).established ∧
    (demand.demandable {consumer with protectedContract := .otherConfirmed} review).established ∧
    (clause.invalid regime review).established ∧ (clause.invalid consumer review).established false :=
  by decide

theorem adequate_instrument_and_provider_payment_require_separate_conditions :
    (bank.sufficient demand regime review).established ∧
    ({bank with revocation := .subjectTo .yes .no}.sufficient demand regime review).established false ∧
    ({bank with provider := .creditInsurer .no}.bankRoute demand regime review).established false ∧
    (recognized.allows bank demand regime review).established ∧
    (court.allows bank demand regime review).established ∧
    ({court with linkedAuthority := .provisionalJudgment .yes .no}.allows bank demand regime review).established false :=
  by decide

theorem reimbursement_caps_usual_costs_and_uses_the_specific_objection_exception :
    cost.exactAmount delivered atAnnual regime annualReview = some (264000,100) ∧
    cost.exactAmount {delivered with stillEffectiveAtAssessment := .no} atAnnual regime annualReview = some (264000,100) ∧
    ({cost with securityEffectiveDuringPeriod := .no}.exactAmount delivered atAnnual regime annualReview) = none ∧
    ({cost with usualCostsCents := .found 2000}.exactAmount delivered atAnnual regime annualReview) = some (200000,100) ∧
    ({cost with requiredBecauseOfCustomersObjection := .yes, thatObjectionWasUnfounded := .yes}.exception
      delivered atAnnual regime annualReview).established ∧
    ({cost with requiredBecauseOfCustomersObjection := .yes, thatObjectionWasUnfounded := .yes}.exactAmount
      delivered atAnnual regime annualReview) = none := by decide

theorem only_actual_security_for_the_same_claim_enters_the_mortgage_computation :
    let transferred := (locallyObtained.toMortgageHistory localSecurity securedRegime securedReview mortgageDemand.debt)
    let reduced := transferred.bind (fun history => {mortgageDemand with otherSecurity := history}.remainingAmount securedReview)
    (locallyObtained.excludesMortgageInThisExtent localSecurity securedRegime mortgageDemand securedReview).established ∧
    reduced = some 490000 ∧
    (({locallyObtained with received := .absent}.toMortgageHistory localSecurity securedRegime securedReview mortgageDemand.debt).isNone) ∧
    ((locallyObtained.toMortgageHistory localSecurity securedRegime securedReview
      {mortgageDemand.debt with id := "Forderung aus anderem Bauauftrag"}).isNone) := by decide

theorem fruitless_expiry_can_support_written_termination_and_remuneration_with_proof_or_presumption :
    (deadline.canSuspend demand regime review .yes).established ∧
    (cancellation.operative deadline demand regime review).established ∧
    (cancellation.operative {deadline with firstAfterExpiry := .found (date 14)} demand regime review).established false ∧
    (cancellation.operative {deadline with noAdequateSecurityByExpiry := .no} demand regime review).established false ∧
    ({cancellation with writing.form := ConstructionTerminationForm.Examples.simpleEmail}.operative deadline
      demand regime review).established false ∧
    precise.itemizedAmount cancellation deadline demand regime review = some 156000 ∧
    (precise.presumed cancellation deadline demand regime review).established false ∧
    presumption.presumedAmount cancellation deadline demand regime review = some (15125000,100) := by decide

private def basisCase (id description : String) (d : SecurityDemand) (g : Regime) : PackageCase :=
  let branch := finding review
  let amount := d.totalHundredths g review
  let payable := d.demandable g review
  caseFor id description review [
    branch "demand-unpaid-remuneration" [demandSource]
      (amount.elim "Anspruch auf Sicherheit für die zugeordnete offene Vergütung." (fun p => s!"Sicherungsbetrag einschließlich Zuschlag {p}/100 Cent.")) payable,
    branch "includes-replacement-remuneration" [replacementSource]
      "Sicherheit umfasst den konkret an die Stelle der Vergütung getretenen Anspruch."
      (.all [payable,.any (d.parts.map fun component => match component.basis with
        | .substitute _ => component.qualified d.id review | _ => .bottom)]),
    branch "ten-percent-accessory-amount" [tenPercentSource]
      "Die Nebenforderungen sind bei der Sicherheitsberechnung mit zehn Prozent der sicherungsfähigen Vergütung angesetzt." payable,
    branch "qualifying-counterclaim-applied" [setoffSource]
      "Die berücksichtigte Gegenforderung ist aufrechenbar und unstreitig oder rechtskräftig festgestellt."
      (.all [g.applies review,.any (d.offsets.map (·.counts d.id review))]),
    branch "security-despite-performance-or-acceptance" [continuingSource]
      "Das Erfüllungsverlangen oder die Abnahme sperrt den konkreten Anspruch auf Sicherheit nicht." (d.despitePerformance g review),
    branch "public-status-excludes-regime" [publicSource]
      "Die Voraussetzungen für den Ausschluss bei einem insolvenzunfähigen öffentlich-rechtlichen Besteller sind erfüllt."
      (g.publicExcluded review),
    branch "protected-consumer-excludes-regime" [consumerSource]
      "Der Verbraucherausschluss ist für den bezeichneten Vertrag erfüllt." (g.consumerExcluded review),
    branch "authorized-financing-manager-exception" [managerSource]
      "Der ermächtigte und tatsächlich tätige Baubetreuer lässt den Verbraucherausschluss entfallen." (g.managerException review),
    branch "deviating-agreement-invalid" [invalidClauseSource]
      "Die von § 650f Absätzen 1 bis 5 abweichende belegte Vereinbarung ist unwirksam." (clause.invalid g review)]

private def bankCase (id description : String) (s : Instrument) (p : BankPayment) : PackageCase :=
  caseFor id description review [
    finding review "eligible-institutional-security" [instrumentSource]
      "Die zugeordnete Garantie oder das Zahlungsversprechen stammt vom befugten Institut." (s.bankRoute demand regime review),
    finding review "sufficient-even-with-qualified-reservation" [reservationSource]
      "Das geprüfte Sicherungsmittel reicht mit dem bezeichneten Widerrufsvorbehalt aus."
      (.all [s.sufficient demand regime review,match s.revocation with | .subjectTo _ _ => .top | _ => .bottom]),
    finding review "provider-may-pay-in-qualified-scope" [bankPaymentSource]
      "Die gesetzliche Auszahlungsschranke ist im anerkannten oder vollstreckbar titulierten Umfang erfüllt."
      (p.allows s demand regime review)]

private def costCase (id description : String) (c : AnnualCost) (s : ReceivedSecurity := delivered) : PackageCase :=
  let amount := c.exactAmount s atAnnual regime annualReview
  caseFor id description annualReview [
    finding annualReview "reimbursement-limited-to-usual-costs-and-cap" [reimbursementSource]
      (amount.elim "Erstattung der üblichen Kosten ergibt sich aus der gesetzlichen Begrenzung."
        (fun (num,den) => s!"Zu erstatten sind {num}/{den} Cent.")) (c.reimbursable s atAnnual regime annualReview),
    finding annualReview "unfounded-objections-exclude-reimbursement" [objectionCostsSource]
      "Die erfolglosen Einwendungen schließen die Kostenerstattung für den bezeichneten Zeitraum aus."
      (c.exception s atAnnual regime annualReview)]

private def exitCase (id description : String) (n : SecurityDeadline) (t : SecurityTermination) (p : SecuritySettlement) :
    PackageCase :=
  let actual := p.itemizedAmount t n demand regime review
  let presumed := p.presumedAmount t n demand regime review
  caseFor id description review [
    finding review "contractor-may-suspend-for-no-security" [stopSource]
      "Der Unternehmer kann die Leistung nach fruchtlosem Ablauf der angemessenen Frist verweigern."
      (n.canSuspend demand regime review .yes),
    finding review "termination-after-no-security" [terminateSource]
      "Die ausgeübte Kündigung wegen fehlender Sicherheit trägt im geprüften Zeitpunkt."
      (t.operative n demand regime review),
    finding review "contractual-fee-subject-to-credits" [wagesSource]
      (actual.elim "Der Vergütungsanspruch unterliegt den gesetzlichen Abzügen."
        (fun n => s!"Die Abrechnung nach den festgestellten Abzügen ergibt {n} Cent.")) (p.basis t n demand regime review),
    finding review "presumed-five-percent-for-outstanding-work" [estimateSource]
      (presumed.elim "Fünf Prozent der Vergütung für unterbliebene Leistungen sind nach Beweislage vermutet."
        (fun (a,b) => s!"Mit der Vermutung ergibt sich ein Gesamtbetrag von {a}/{b} Cent."))
      (p.presumed t n demand regime review)]

def cases : List PackageCase := [
  basisCase "650f-OFFENE-VERGUETUNG" "Offene Vergütung, Zusatzauftrag und Ersatzanspruch sind erfasst. Eine Gegenforderung ist unstreitig."
    demand regime,
  basisCase "650f-RECHTSKRAEFTIGE-AUFRECHNUNG" "Auch die zweite, inzwischen rechtskräftig festgestellte Gegenforderung wird abgezogen."
    {demand with offsets := [undisputed,{contested with establishedByFinalDecision := .yes}]} regime,
  basisCase "650f-KLASSIFIKATION-GEGENFORDERUNG-OFFEN" "Ob die zweite Gegenforderung unstreitig ist, bleibt offen."
    {demand with offsets := [undisputed,{contested with undisputed := .unknown}]} regime,
  basisCase "650f-OEFFENTLICHES-SONDERVERMOEGEN" "Über das öffentliche Sondervermögen ist ein Insolvenzverfahren unzulässig." demand publicEstate,
  basisCase "650f-VERBRAUCHERBAUVERTRAG" "Der Besteller ist Verbraucher eines Verbraucherbauvertrags ohne ermächtigten Baubetreuer."
    demand consumer,
  basisCase "650f-VERBRAUCHER-BAUTRAEGER" "Der Verbraucher ist Besteller eines Bauträgervertrags ohne ermächtigten Baubetreuer."
    demand {consumer with protectedContract := .development .yes},
  basisCase "650f-FINANZBAUBETREUER" "Der tatsächlich betreuende Baubetreuer darf über die Finanzierungsmittel verfügen."
    demand managedConsumer,
  bankCase "650f-WIDERRUFSVORBEHALT-ZULAESSIG" "Die Garantie beschränkt den Vorbehalt auf die gesetzlichen Voraussetzungen. Der Besteller erkennt die Forderung an."
    bank recognized,
  bankCase "650f-WIDERRUFSVORBEHALT-ZU-BREIT" "Der Vorbehalt erfasst auch bereits erbrachte Bauleistungen."
    {bank with revocation := .subjectTo .yes .no} recognized,
  bankCase "650f-VOLLSTRECKBARES-URTEIL" "Vorläufig vollstreckbares Urteil und Voraussetzungen des Vollstreckungsbeginns sind belegt."
    bank court,
  bankCase "650f-VOLLSTRECKUNG-NOCH-GESPERRT" "Urteil liegt vor. Die Voraussetzungen für den Vollstreckungsbeginn fehlen."
    bank {court with linkedAuthority := .provisionalJudgment .yes .no},
  costCase "650f-KOSTEN-ZWEI-PROZENT" "Die üblichen Jahreskosten übersteigen die gesetzliche Obergrenze." cost,
  costCase "650f-KOSTEN-NACH-SICHERUNGSENDE" "Die Sicherheit ist nach dem mit Kosten belegten Jahr ausgelaufen."
    cost {delivered with stillEffectiveAtAssessment := .no},
  costCase "650f-KOSTEN-EINWAND-UNBEGRUENDET" "Die Sicherheit wurde wegen unbegründeter Einwendungen des Bestellers aufrechterhalten."
    {cost with requiredBecauseOfCustomersObjection := .yes,thatObjectionWasUnfounded := .yes},
  caseFor "650f-HYPOTHEK-TEILDECKUNG" "Die zwischenzeitlich tatsächlich erlangte Sicherheit deckt 120.000 Cent derselben Forderung."
    securedReview [finding securedReview "obtained-security-excludes-mortgage-slice" [mortgageSource]
      "Der Anspruch auf Einräumung einer Sicherungshypothek entfällt im tatsächlich gedeckten Teil."
      (locallyObtained.excludesMortgageInThisExtent localSecurity securedRegime mortgageDemand securedReview)],
  caseFor "650f-SICHERHEIT-NUR-ANGEBOTEN" "Das Angebot wurde belegt. Der Unternehmer hat das Sicherungsmittel noch nicht erlangt."
    securedReview [finding securedReview "obtained-security-excludes-mortgage-slice" [mortgageSource]
      "Der Anspruch auf Einräumung der Sicherungshypothek ist im zugeordneten Umfang ausgeschlossen."
      ({locallyObtained with received := .absent}.excludesMortgageInThisExtent localSecurity securedRegime mortgageDemand securedReview)],
  exitCase "650f-KUENDIGUNG-NACH-FRIST" "Der Unternehmer kündigt nach erfolgloser Sicherheitsfrist schriftlich." deadline cancellation precise,
  exitCase "650f-FUENF-PROZENT-VERMUTUNG" "Nach wirksamer Kündigung bleibt die gesetzliche Vermutung ohne Gegenbeweis."
    deadline cancellation presumption,
  exitCase "650f-FRIST-LAEUFT" "Die maßgebliche Frist ist zum Prüfzeitpunkt noch nicht abgelaufen."
    {deadline with firstAfterExpiry := .found (date 27)} cancellation precise,
  exitCase "650f-KUENDIGUNG-OHNE-SCHRIFTFORM" "Der Unternehmer kündigt nach Ablauf der Frist nur per einfacher E-Mail."
    deadline {cancellation with writing.form := ConstructionTerminationForm.Examples.simpleEmail} precise
]

def package : Package :=
  ⟨"construction-performance-security","Bauhandwerkersicherung und Kündigungsfolgen nach § 650f BGB",cases⟩

end GermanLegalLean.BGB.ConstructionPerformanceSecurityCases
