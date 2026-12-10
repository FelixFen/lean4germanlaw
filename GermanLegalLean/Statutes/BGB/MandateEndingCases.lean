import GermanLegalLean.Statutes.BGB.MandateEnding
import GermanLegalLean.Statutes.BGB.MandateExpenses

namespace GermanLegalLean.BGB.MandateEndingCases

open MandatePerformance MandateExpenses MandateEnding
open ReimbursementAndRemoval (ExpenseKey OutstandingDebt)

namespace Examples

private def ref : Ref := ⟨"M-27","Eva Berger","Farid Kaya","Sicherung der Sammlung Brandt"⟩

private def point (id : String) (when : Tick) : Point := ⟨ref,⟨id,when,.yes⟩⟩

private def fromPrincipal (id relates : String) (when : Tick) : Message :=
  ⟨point id when,ref.principal,ref.agent,relates,.yes⟩

private def fromAgent (id relates : String) (when : Tick) : Message :=
  ⟨point id when,ref.agent,ref.principal,relates,.yes⟩

private def mandate : Mandate :=
  ⟨⟨ref,60,fromPrincipal "Angebot M1" ref.business 10,.yes,.yes,.yes,.yes⟩,
    fromAgent "Annahme M2" "Angebot M1" 12,.yes,.declarationToPrincipal⟩

private def funds : AssetReceipt := ⟨point "Geldübergabe M3" 9,"Geld für die Sicherung",ref.agent,.forExecution,.yes⟩

private def ownUse : MoneyUse :=
  ⟨funds,point "Privatüberweisung M4" 22,"Teilbetrag für den Privatkauf",ref.agent,.yes,.yes,.yes,.no,.found 12500⟩

private def advance : Advance :=
  ⟨ref,"Klimakisten für den Transport",fromAgent "Vorschussanfrage M5" "Klimakisten für den Transport" 18,.yes,.yes⟩

private def payment : Outlay := ⟨ref,"Trockene Übergangsverpackung",point "Zahlung M6" 24,ref.agent,
  .paidOrExpendedAsset,.yes,.yes,.yes⟩

private def earlierFullPayment : Outlay :=
  {payment with expense := advance.expense,occurrence := point "Vollständige Zahlung M8" 16}

private def liability : OutstandingDebt :=
  ⟨⟨"Notlagerung F3",ref.agent,ref.principal,ref.business⟩,"Lagervergütung F3","Nuri Yilmaz",
    ⟨"Vertrag F3",26,.yes⟩,.yes,.yes,.yes,.atTime 70 .yes⟩

private def encumbered : Outlay := ⟨ref,"Notlagerung F3",point "Vertrag F3" 26,ref.agent,
  .incurredLiability liability,.yes,.yes,.yes⟩

private def revocation : ExitNotice := ⟨.principalRevocation,fromPrincipal "Widerruf W1" ref.id 30,
  .yes,.yes,.unknown,.unknown,.unknown,.unknown⟩

private def untimely : ExitNotice := ⟨.agentTermination,fromAgent "Kündigung K1" ref.id 30,
  .yes,.yes,.no,.no,.no,.no⟩

private def damage : ExitDamage := ⟨point "Mehrkosten K2" 32,ref.principal,"Kündigung K1",.yes⟩

private def principalDeath : PersonalChange := ⟨point "Tod P1" 30,ref.principal,.principalDeath,
  .yes,.yes,.residualDoubt⟩

private def principalIncapacity : PersonalChange :=
  {principalDeath with point := point "Eintritt der Geschäftsunfähigkeit P2" 30,kind := .principalIncapacity}

private def agentDeath : PersonalChange := ⟨point "Tod A1" 30,ref.agent,.agentDeath,.yes,.yes,.residualDoubt⟩

private def heir : Heir := ⟨"Sema Kaya","Tod A1",.yes⟩

private def notice : DeathNoticeReview :=
  ⟨heir,agentDeath,⟨some ⟨point "Todesanzeige A2" 32,heir.person,ref.principal,"Tod A1",.yes⟩,.yes⟩,.yes⟩

private def principalEmergency : EmergencyReview :=
  ⟨{principalDeath with construction := .specifiedEnd},.agent ref.agent,ref,
    "Umlagern des bereits feuchten Bestands",35,.yes,.yes,
    ⟨"Tod P1","Umlagern des bereits feuchten Bestands",.heirsOrStatutoryRepresentatives,.firstPossible 40⟩⟩

private def heirEmergency : EmergencyReview :=
  ⟨agentDeath,.heir heir,ref,"Abdecken des Bestands gegen weiteren Wassereintritt",35,.yes,.yes,
    ⟨"Tod A1","Abdecken des Bestands gegen weiteren Wassereintritt",.principal,.noneThrough 40⟩⟩

private def expiry : OtherExpiration := ⟨point "Vereinbarter Endtermin E1" 30,"Ende einer vereinbarten Laufzeit",.yes,.yes⟩

private def ignorance : FavorableContinuation := ⟨.other expiry,ref,ref.agent,"Aufwand zum Sichern des Bestands",35,.yes,
  "Vereinbarter Endtermin E1",.firstAt 42,.firstAt 38⟩

private def unresolved (g : Guard) : Bool := !g.established && !g.established false

private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

theorem protected_money_is_subject_to_interest_from_the_specific_use :
    ownUse.initInterestAt mandate = some 22 ∧
    (ownUse.interestBase mandate).established = true ∧
    ({ownUse with legalDutyToReturnAtUse := .no,legalDutyToUseForPrincipalAtUse := .yes}.interestOwed mandate).established = true ∧
    ({ownUse with legalDutyToReturnAtUse := .no}.interestOwed mandate).established false = true ∧
    ({ownUse with useOfThisMoneyForOwnPurpose := .no}.interestOwed mandate).established false = true ∧
    ({ownUse with use := point "Noch zukünftige Verwendung" 65}.initInterestAt mandate) = none ∧
    ({ownUse with cents := .found 0}.initInterestAt mandate) = none ∧
    disputed ({ownUse with cents := .found 0}.interestOwed mandate) = true ∧
    unresolved ({ownUse with legalDutyToReturnAtUse := .disputed}.interestOwed mandate) = true := by decide

theorem rate_and_amount_do_not_supply_the_legal_ground :
    (ownUse.statutoryDefaultRate mandate .no).established = true ∧
    (ownUse.statutoryDefaultRate mandate .yes).established false = true ∧
    unresolved (ownUse.statutoryDefaultRate mandate .unknown) = true ∧
    ({ownUse with cents := .unknown}.initInterestAt mandate) = some 22 ∧
    unresolved ({ownUse with cents := .unknown}.interestBase mandate) = true ∧
    ({ownUse with qualifiesAsMoney := .no}.statutoryDefaultRate mandate .no).established false = true := by decide

theorem requested_advance_and_reasonable_actual_outlay_have_distinct_grounds :
    (advance.owed mandate).established = true ∧
    ({advance with request.relatesTo := "Andere Ausgabe"}.owed mandate).established false = true ∧
    ({advance with request.point.event.established := .no}.owed mandate).established false = true ∧
    unresolved ({advance with request.contentEstablished := .unknown}.owed mandate) = true ∧
    ({advance with requiredForThisMandate := .no}.owed mandate).established false = true ∧
    ({advance with expenseStillFutureForMandate := .no}.owed mandate).established false = true ∧
    (payment.reimbursedAsExpense mandate).established = true ∧
    ({payment with occurrence.event.established := .no}.reimbursedAsExpense mandate).established false = true ∧
    ({payment with couldReasonablyConsiderNecessary := .no}.reimbursedAsExpense mandate).established false = true ∧
    unresolved ({payment with couldReasonablyConsiderNecessary := .unknown}.reimbursedAsExpense mandate) = true := by decide

theorem earlier_full_expense_blocks_an_inconsistent_advance_without_blocking_reimbursement :
    (earlierFullPayment.reimbursedAsExpense mandate).established = true ∧
    disputed (advance.owed mandate (some earlierFullPayment)) = true ∧
    ({advance with expenseStillFutureForMandate := .no}.owed mandate (some earlierFullPayment)).established false = true ∧
    (advance.owed mandate (some {earlierFullPayment with coversWholeExpensePosition := .no})).established = true ∧
    (advance.owed mandate (some {earlierFullPayment with occurrence.event.atTime := 23})).established = true ∧
    (advance.owed mandate (some {earlierFullPayment with couldReasonablyConsiderNecessary := .no})).established = false := by decide

theorem only_matching_liabilities_trigger_release_and_the_security_alternative :
    (encumbered.reimbursedAsExpense mandate).established false = true ∧
    (encumbered.claimsRelease mandate).established = true ∧
    (encumbered.principalMayGiveSecurity mandate).established = true ∧
    ({encumbered with kind := .incurredLiability {liability with maturity := .atTime 50 .yes}}.principalMayGiveSecurity mandate).established false = true ∧
    ({encumbered with kind := .incurredLiability {liability with assumption.name := "Vertrag eines anderen Vorgangs"}}.claimsRelease mandate).established false = true := by decide

theorem untimely_effective_termination_and_damage_may_coexist :
    (revocation.revokes mandate).established = true ∧
    ({revocation with declaration.recipient := "Falscher Empfänger"}.revokes mandate).established false = true ∧
    ({revocation.power with atTime := 15}.mayRevoke mandate).established = true ∧
    ({revocation.power with actor := ref.agent}.mayRevoke mandate).established false = true ∧
    ({revocation.power with activeAtReview := .no}.mayRevoke mandate).established false = true ∧
    (untimely.power.mayTerminate mandate).established = true ∧
    ({untimely with declaration.contentEstablished := .no}.terminates mandate).established false = true ∧
    disputed ({untimely with declaration.point.event.name := "Annahme M2"}.terminates mandate) = true ∧
    (untimely.terminates mandate).established = true ∧
    (untimely.permitsManner mandate).established false = true ∧
    (damage.owed untimely mandate).established = true ∧
    disputed ({damage with harm.event.name := "Kündigung K1"}.owed untimely mandate) = true ∧
    ({damage with harmFromUntimeliness := .no}.owed untimely mandate).established false = true ∧
    ({damage with harm.event.atTime := 29}.owed untimely mandate).established false = true ∧
    (damage.owed {untimely with principalCanMakeOtherArrangements := .yes} mandate).established false = true := by decide

theorem essential_ground_for_waiver_and_justification_of_timing_are_separate :
    let waived := {untimely with agentWaivedOrdinaryTermination := .yes}
    let justified := {waived with importantGroundForTermination := .yes}
    (waived.terminates mandate).established false = true ∧
    (justified.terminatesDespiteWaiver mandate).established = true ∧
    (justified.permitsManner mandate).established false = true ∧
    (justified.justificationForUntimeliness mandate).established false = true ∧
    ({justified with importantGroundForThisTiming := .yes}.permitsManner mandate).established = true ∧
    ({justified with importantGroundForThisTiming := .yes}.justificationForUntimeliness mandate).established = true ∧
    (damage.owed {justified with importantGroundForThisTiming := .yes} mandate).established false = true ∧
    unresolved ({waived with importantGroundForTermination := .unknown}.terminates mandate) = true := by decide

theorem different_default_rules_require_a_doubt_after_interpretation :
    (principalDeath.continuesByDefault mandate).established = true ∧
    (principalIncapacity.continuesByDefault mandate).established = true ∧
    (principalDeath.ended mandate).established false = true ∧
    (agentDeath.endsByDefault mandate).established = true ∧
    (agentDeath.ended mandate).established = true ∧
    ({agentDeath with construction := .specifiedContinuation}.ended mandate).established false = true ∧
    ({agentDeath with construction := .specifiedContinuation}.continues mandate).established = true ∧
    unresolved ({agentDeath with construction := .unknown}.ended mandate) = true ∧
    ({principalIncapacity with natureEstablished := .no}.continuesByDefault mandate).established false = true := by decide

theorem continuation_after_expiry_needs_danger_the_right_actor_and_lack_of_provision :
    (principalEmergency.owed mandate).established = true ∧
    ({principalEmergency with change := principalDeath}.owed mandate).established false = true ∧
    ({principalEmergency with reviewedAt := 40}.owed mandate).established false = true ∧
    disputed ({principalEmergency with alternativeCare.availability := .firstPossible 29}.owed mandate) = true ∧
    ({principalEmergency with delayDangerous := .no}.owed mandate).established false = true ∧
    unresolved ({principalEmergency with alternativeCare.availability := .unknown}.owed mandate) = true ∧
    unresolved ({principalEmergency with alternativeCare.changeId := "Fremder Erbfall"}.owed mandate) = true ∧
    unresolved ({principalEmergency with alternativeCare.responsible := .principal}.owed mandate) = true ∧
    (principalEmergency.fictionApplies mandate principalEmergency.act).established = true ∧
    (principalEmergency.fictionApplies mandate "Verkauf der Sammlung").established false = true ∧
    (heirEmergency.owed mandate).established = true ∧
    ({heirEmergency with actor := .agent ref.agent}.owed mandate).established false = true ∧
    ({heirEmergency with alternativeCare.availability := .firstPossible 35}.owed mandate).established false = true ∧
    (heirEmergency.fictionApplies mandate heirEmergency.act).established = true := by decide

theorem heirs_notice_is_independent_of_danger_and_requires_the_right_recipient :
    (notice.owed mandate).established = true ∧ (notice.suppliedPromptly mandate).established = true ∧
    ({heirEmergency with delayDangerous := .no}.owed mandate).established false = true ∧
    ({notice with withoutCulpableDelay := .no}.suppliedPromptly mandate).established false = true ∧
    ({notice with heir.relatedChange := "Tod einer anderen Person"}.owed mandate).established false = true ∧
    ({notice with supplied := ⟨some ⟨point "Fremde Todesanzeige A3" 32,heir.person,"Fremder Empfänger","Tod A1",.yes⟩,.yes⟩}.suppliedPromptly mandate).established false = true ∧
    ({notice with change.construction := .specifiedContinuation}.owed mandate).established false = true := by decide

theorem legal_continuity_favors_the_agent_only_until_either_knowledge_trigger :
    (ignorance.applies mandate).established = true ∧
    ({ignorance with atTime := 38}.applies mandate).established false = true ∧
    ({ignorance with actualKnowledge := .firstAt 35,hadToKnow := .absentThrough 40}.applies mandate).established false = true ∧
    ({ignorance with expiry := .notice revocation}.applies mandate).established false = true ∧
    ({ignorance with beneficiary := ref.principal}.applies mandate).established false = true ∧
    ({ignorance with atTime := 29}.applies mandate).established false = true ∧
    unresolved ({ignorance with knowledgeOfExpiry := "Anderes Erlöschensereignis"}.applies mandate) = true ∧
    unresolved ({ignorance with actualKnowledge := .unknown}.applies mandate) = true ∧
    unresolved ({ignorance with actualKnowledge := .absentThrough 34}.applies mandate) = true ∧
    disputed ({ignorance with
      expiry := .other {expiry with point.event.name := "Annahme M2"}
      knowledgeOfExpiry := "Annahme M2"}.applies mandate) = true ∧
    unresolved ({ignorance with actualKnowledge := .firstAt 20}.applies mandate) = true := by decide

private def branch (id : String) (sources : List String) (subject outcome : String) (guard : Guard)
    (time : Option Tick := none) : Branch String := ⟨id,sources,subject,outcome,guard,time⟩

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"mandate-ending-" ++ id,description,findings,some mandate.asOf,[],[]⟩

private def interestCase (id description : String) (u : MoneyUse) (differentRate : Evidence := .no) : PackageCase :=
  demo id description [branch "interest-from-self-use" [interestSource] u.portion
    "Der für sich verwendete Geldbetrag ist vom Zeitpunkt der Verwendung an zu verzinsen."
    (u.interestOwed mandate) (u.initInterestAt mandate),
  branch "interest-base" [interestSource] u.portion "Die bestimmte Höhe des tatsächlich für sich verwendeten Teilbetrags ist belegt."
    (u.interestBase mandate),
  branch "four-percent-default" [interestSource,Obligations.fourPercentSource] u.portion
    "Diese Zinsverbindlichkeit unterliegt mangels abweichender Bestimmung dem subsidiären Zinssatz von vier Prozent im Jahr."
    (u.statutoryDefaultRate mandate differentRate)]

private def expenditureCase (id description : String) (a : Advance) (o : Outlay) : PackageCase :=
  demo id description [branch "advance" [advanceSource] a.expense
    "Für die tatsächlich erforderliche künftige Aufwendung schuldet der Auftraggeber auf das bezeichnete Verlangen einen Vorschuss."
    (a.owed mandate (some o)) (some a.request.point.event.atTime),
  branch "reimbursement" [reimbursementSource] o.expense
    "Der bezeichnete Vermögensaufwand ist zu ersetzen, weil der Beauftragte ihn für diese Auftragsausführung für erforderlich halten durfte."
    (o.reimbursedAsExpense mandate) (some o.occurrence.event.atTime),
  branch "release" [reimbursementSource,ReimbursementAndRemoval.releaseSource] o.expense
    "Für die eingegangene Verbindlichkeit für diesen konkreten Aufwendungszweck kann der Beauftragte Befreiung verlangen."
    (o.claimsRelease mandate),
  branch "security-instead" [reimbursementSource,ReimbursementAndRemoval.securityInLieuSource] o.expense
    "Solange die zugeordnete Drittverbindlichkeit noch nicht fällig ist, kann der Auftraggeber anstelle der Befreiung Sicherheit leisten."
    (o.principalMayGiveSecurity mandate)]

private def exitCase (id description : String) (n : ExitNotice) (d : ExitDamage := damage) : PackageCase :=
  let subject := n.declaration.point.event.name
  demo id description [branch "principal-may-revoke" [revocationSource] mandate.ref.id
    "Der Auftraggeber ist zum geprüften Zeitpunkt befugt, den bestehenden Auftrag zu widerrufen." (n.power.mayRevoke mandate) (some n.atTime),
  branch "agent-may-terminate" [terminationSource] mandate.ref.id
    "Der Beauftragte ist zum geprüften Zeitpunkt befugt, den bestehenden Auftrag zu kündigen." (n.power.mayTerminate mandate) (some n.atTime),
  branch "principal-revocation" [revocationSource] subject
    "Der Auftraggeber hat den Auftrag durch die bezeichnete Erklärung widerrufen." (n.revokes mandate) (some n.atTime),
  branch "agent-termination" [terminationSource] subject
    "Die bezeichnete Kündigung des Beauftragten beendet den Auftrag." (n.terminates mandate) (some n.atTime),
  branch "even-with-waiver" [waiverSource] subject
    "Der wichtige Grund trägt die Kündigung trotz des festgestellten Verzichts." (n.terminatesDespiteWaiver mandate),
  branch "manner" [timingSource] subject "Die Kündigung wahrt die Anforderungen an ihre Art unter Berücksichtigung eines wichtigen Grundes."
    (n.permitsManner mandate),
  branch "untimeliness-excused" [timingExceptionSource] subject
    "Ein wichtiger Grund rechtfertigt diese Kündigung zur Unzeit." (n.justificationForUntimeliness mandate),
  branch "untimely-damage" [untimelyDamageSource] d.harm.event.name
    "Der Beauftragte schuldet Ersatz des gerade durch die Kündigung zur Unzeit entstandenen Schadens."
    (d.owed n mandate) (some d.harm.event.atTime)]

private def changeCase (id description : String) (c : PersonalChange) : PackageCase :=
  let subject := c.point.event.name
  let source := if c.kind == .agentDeath then agentDefaultSource else principalDefaultSource
  demo id description [branch "principal-default" [principalDefaultSource] subject
    "Im festgestellten Zweifelsfall besteht der Auftrag trotz der Personenänderung des Auftraggebers fort."
    (c.continuesByDefault mandate) (some c.atTime),
  branch "agent-default" [agentDefaultSource] subject
    "Im festgestellten Zweifelsfall erlischt der Auftrag mit dem Tod des Beauftragten."
    (c.endsByDefault mandate) (some c.atTime),
  branch "change-actually-ends-mandate" [source] subject
    "Der Auftrag erlischt aufgrund dieser Personenänderung nach der festgestellten Auslegung oder Zweifelsregel."
    (c.ended mandate) (some c.atTime),
  branch "change-does-not-end-mandate" [source] subject
    "Der Auftrag besteht trotz der Personenänderung nach der festgestellten Auslegung oder Zweifelsregel fort."
    (c.continues mandate) (some c.atTime)]

private def emergencyCase (id description : String) (r : EmergencyReview) (act : String) : PackageCase :=
  let (duty,fiction) := if r.change.kind == .agentDeath then (heirEmergencySource,heirFictionSource)
    else (principalEmergencySource,principalFictionSource)
  demo id description [branch "necessary-emergency-management" [duty] r.act
    "Bis zur Möglichkeit anderweitiger Fürsorge ist die bezeichnete Besorgungsmaßnahme bei Gefahr im Aufschub fortzusetzen."
    (r.owed mandate) (some r.reviewedAt),
  branch "continuity-within-scope" [fiction] act
    "Der Auftrag gilt im Umfang dieser einzelnen Notgeschäftsmaßnahme als fortbestehend."
    (r.fictionApplies mandate act) (some r.reviewedAt)]

private def noticeCase (id description : String) (n : DeathNoticeReview) : PackageCase :=
  demo id description [branch "death-notice-due" [deathNoticeSource] n.change.point.event.name
    "Der Erbe des Beauftragten muss dem Auftraggeber den Tod unverzüglich anzeigen." (n.owed mandate),
  branch "death-notice-promptly-given" [deathNoticeSource] n.change.point.event.name
    "Die geschuldete Todesanzeige für diesen Auftrag ist unverzüglich erfolgt." (n.suppliedPromptly mandate)
    (n.supplied.selected.map (·.point.event.atTime))]

private def ignoranceCase (id description : String) (r : FavorableContinuation) : PackageCase :=
  demo id description [branch "continuity-in-agent-favor" [ignoranceSource] r.inquiry
    "Für die bezeichnete Frage und den geprüften Zeitpunkt gilt der Auftrag zugunsten des Beauftragten als fortbestehend."
    (r.applies mandate) (some r.atTime)]

def cases : List PackageCase := [
  interestCase "self-use" "Früher erhaltenes Geld war bei einer späteren Privatüberweisung dem Auftraggeber herauszugeben." ownUse,
  interestCase "budget-diversion" "Der Beauftragte leitet Geld für ein Eigeninteresse um, das er für die Sicherung der Sammlung verwenden musste."
    {ownUse with legalDutyToReturnAtUse := .no,legalDutyToUseForPrincipalAtUse := .yes},
  interestCase "own-money" "Der Beauftragte verwendet eine Geldposition, die er für sich behalten durfte."
    {ownUse with legalDutyToReturnAtUse := .no},
  interestCase "money-for-principal" "Die tatsächliche Verwendung dient nur der Auftragsdurchführung."
    {ownUse with useOfThisMoneyForOwnPurpose := .no},
  interestCase "amount-and-rate-open" "Privatverwendung ist belegt, Höhe und anderweitige Zinsbestimmung bleiben offen."
    {ownUse with cents := .unknown} .unknown,
  interestCase "zero-use-disputed" "Die angebliche Privatverwendung und der bestätigte Nullbetrag beziehen sich auf dieselbe Position."
    {ownUse with cents := .found 0},
  expenditureCase "advance-and-outlay" "Für objektiv erforderliche Kisten ist ein Vorschuss verlangt. Die tatsächlich bezahlte zusätzliche Verpackung durfte der Beauftragte damals für erforderlich halten."
    advance payment,
  expenditureCase "neither-request-nor-outlay" "Weder Vorschussverlangen noch tatsächliche Aufwendung sind erfolgt."
    {advance with request.point.event.established := .no} {payment with occurrence.event.established := .no},
  expenditureCase "unneeded-but-reasonable" "Die Kisten sind objektiv entbehrlich. Die gesonderte bezahlte Verpackung war im Zeitpunkt des Kaufs vertretbar."
    {advance with requiredForThisMandate := .no} payment,
  expenditureCase "misdirected-request" "Ein Vorschussverlangen bezeichnet eine andere Ausgabe. Der gesonderte Vermögensaufwand war nach damaligen Umständen nicht vertretbar."
    {advance with request.relatesTo := "Auslage für einen anderen Auftrag"} {payment with couldReasonablyConsiderNecessary := .no},
  expenditureCase "open-expense-basis" "Zugang des Vorschussverlangens und Angemessenheit des bereits bezahlten Vermögensaufwands sind ungeklärt."
    {advance with request.point.event.established := .unknown} {payment with couldReasonablyConsiderNecessary := .unknown},
  expenditureCase "already-paid-on-request" "Die bereits vollständig bezahlte einmalige Ausgabe ist im Vorschussverlangen widersprüchlich als noch bevorstehend bezeichnet."
    advance earlierFullPayment,
  expenditureCase "third-party-liability" "Die nach den Umständen nötige Lagervergütung ist noch geschuldet und wird später fällig." advance encumbered,
  expenditureCase "due-liability" "Dieselbe gesicherte Notlagerung ist bereits fällig." advance
    {encumbered with kind := .incurredLiability {liability with maturity := .atTime 50 .yes}},
  exitCase "revoked" "Der Auftraggeber widerruft den bestehenden Auftrag durch eine zugegangene Erklärung." revocation,
  exitCase "revocation-wrong-recipient" "Die angebliche Widerrufserklärung ist an einen unbeteiligten Dritten gerichtet."
    {revocation with declaration.recipient := "Unbeteiligter"},
  exitCase "termination-reuses-acceptance" "Ein späterer Kündigungsvorgang und die Annahme des Auftrags benutzen in der Akte dieselbe Kennung."
    {untimely with declaration.point.event.name := "Annahme M2"},
  exitCase "untimely-caused-loss" "Die Kündigung zur Unzeit beendet den Auftrag und verursacht zurechenbare Mehrkosten." untimely,
  exitCase "damage-reuses-termination" "Die Kündigung und der zu einem anderen Zeitpunkt eingetretene Schaden tragen dieselbe Aktenkennung."
    untimely {damage with harm.event.name := "Kündigung K1"},
  exitCase "untimely-no-loss" "Vorgelegte Mehrkosten beruhen auf einer Preisänderung und nicht auf dem Kündigungszeitpunkt."
    untimely {damage with harmFromUntimeliness := .no},
  exitCase "principal-can-arrange" "Der Auftraggeber kann die Sicherung auf andere Weise rechtzeitig in Auftrag geben."
    {untimely with principalCanMakeOtherArrangements := .yes},
  exitCase "waived-without-reason" "Der Beauftragte hat verzichtet und es besteht kein wichtiger Kündigungsgrund."
    {untimely with agentWaivedOrdinaryTermination := .yes},
  exitCase "waiver-overridden-with-timing-reason" "Ein wichtiger Grund trägt trotz Verzichts die Kündigung und rechtfertigt auch die gewählte Kündigung zur Unzeit."
    {untimely with agentWaivedOrdinaryTermination := .yes,importantGroundForTermination := .yes,importantGroundForThisTiming := .yes},
  exitCase "waiver-ground-open" "Das Vorliegen eines wichtigen Grundes für die Kündigung trotz Verzichts bleibt ungeklärt."
    {untimely with agentWaivedOrdinaryTermination := .yes,importantGroundForTermination := .unknown},
  changeCase "principal-death-doubt" "Der Auftraggeber stirbt. Nach Auslegung bleibt zweifelhaft, ob der Auftrag dadurch erlischt." principalDeath,
  changeCase "principal-incapacity-doubt" "Die Geschäftsunfähigkeit des Auftraggebers ist rechtlich festgestellt, die Auslegung lässt die Wirkung auf den Auftrag im Zweifel." principalIncapacity,
  changeCase "principal-death-express-end" "Die ausgelegte Abrede lässt den Auftrag beim Tod des Auftraggebers enden."
    {principalDeath with construction := .specifiedEnd},
  changeCase "agent-death-doubt" "Der Beauftragte stirbt. Nach Auslegung bleibt die Wirkung auf den Auftrag im Zweifel." agentDeath,
  changeCase "agent-death-express-continuation" "Die ausgelegte Abrede lässt den Auftrag über den Tod des Beauftragten hinaus fortbestehen."
    {agentDeath with construction := .specifiedContinuation},
  changeCase "construction-open" "Die Auswirkungen des Todes auf den Auftrag sind noch nicht ausgelegt."
    {agentDeath with construction := .unknown},
  emergencyCase "principal-emergency" "Der Auftrag endet bei Tod des Auftraggebers. Beim Aufschub der Umlagerung drohen weitere Schäden, die Erben können erst später eingreifen."
    principalEmergency principalEmergency.act,
  emergencyCase "incapacity-emergency" "Der Auftrag endet bei festgestellter Geschäftsunfähigkeit. Der gesetzliche Vertreter kann erst später handeln."
    {principalEmergency with
      change := {principalIncapacity with construction := .specifiedEnd}
      alternativeCare.changeId := principalIncapacity.point.event.name} principalEmergency.act,
  emergencyCase "principal-emergency-excess" "Unter derselben Gefahr wird zusätzlich gefragt, ob die Fiktion einen Verkauf statt der nötigen Umlagerung erfasst."
    principalEmergency "Verkauf der Sammlung",
  emergencyCase "principal-replacement-ready" "Die Erben können ab dem geprüften Zeitpunkt selbst anderweitige Fürsorge treffen."
    {principalEmergency with reviewedAt := 40} principalEmergency.act,
  emergencyCase "principal-replacement-unknown" "Ob rechtlich zuständige Erben oder Vertreter die konkrete Fürsorge rechtzeitig übernehmen können, ist offen."
    {principalEmergency with alternativeCare.availability := .unknown} principalEmergency.act,
  emergencyCase "principal-replacement-wrong-record" "Die erste mögliche Fürsorge ist aus einem anderen Erbfall dokumentiert."
    {principalEmergency with alternativeCare.changeId := "Fremder Erbfall"} principalEmergency.act,
  emergencyCase "principal-replacement-before-death" "Die berichtete erste Fürsorgemöglichkeit des Erben ist vor den Tod datiert."
    {principalEmergency with alternativeCare.availability := .firstPossible 29} principalEmergency.act,
  emergencyCase "heir-emergency" "Der zuständige Erbe des verstorbenen Beauftragten muss bis zur Fürsorgemöglichkeit des Auftraggebers weitere Wasserschäden verhindern."
    heirEmergency heirEmergency.act,
  emergencyCase "heir-no-danger" "Aufschub nach dem Erlöschen wegen Todes des Beauftragten gefährdet das Geschäft nicht."
    {heirEmergency with delayDangerous := .no} heirEmergency.act,
  emergencyCase "heir-excess" "Der Erbe fragt zusätzlich nach einem Verkauf, obwohl nur die Abdeckung zur Notbesorgung gehört."
    heirEmergency "Verkauf der Sammlung",
  noticeCase "heir-reported" "Der Auftrag erlischt durch Tod des Beauftragten. Der Erbe zeigt dies dem Auftraggeber ohne schuldhaftes Zögern an." notice,
  noticeCase "heir-report-late" "Die Todesanzeige war geschuldet, erfolgte jedoch zu spät."
    {notice with withoutCulpableDelay := .no},
  noticeCase "heir-no-duty-despite-death" "Die Abrede lässt den Auftrag über den Tod des Beauftragten hinaus fortgelten."
    {notice with change.construction := .specifiedContinuation},
  ignoranceCase "unaware" "Der Auftrag ist durch Fristende erloschen. Der Beauftragte schützt den Bestand vor Eintritt der Kenntnis und des Kennenmüssens." ignorance,
  ignoranceCase "imputed-knowledge" "Der Beauftragte kennt das Erlöschen noch nicht tatsächlich, muss es aber ab dem geprüften Zeitpunkt kennen."
    {ignorance with atTime := 38},
  ignoranceCase "actual-knowledge" "Der Beauftragte erlangt zum Zeitpunkt der betrachteten Maßnahme bereits tatsächliche Kenntnis."
    {ignorance with actualKnowledge := .firstAt 35,hadToKnow := .absentThrough 40},
  ignoranceCase "revocation-excluded" "Der Auftrag ist durch Widerruf des Auftraggebers erloschen. § 674 wird trotz behaupteter Unkenntnis abgefragt."
    {ignorance with expiry := .notice revocation},
  ignoranceCase "awareness-open" "Der Zeitpunkt des Kennenmüssens ist belegt. Zur tatsächlichen Kenntnis fehlen Ermittlungen."
    {ignorance with actualKnowledge := .unknown},
  ignoranceCase "awareness-wrong-record" "Der Kenntnisbefund stammt aus einem anderen Beendigungsvorgang."
    {ignorance with knowledgeOfExpiry := "Fremder Endtermin"},
  ignoranceCase "expiry-reuses-acceptance" "Die frühere Annahme und das behauptete spätere Erlöschen tragen dieselbe Aktenkennung."
    {ignorance with expiry := .other {expiry with point.event.name := "Annahme M2"}, knowledgeOfExpiry := "Annahme M2"}]

end Examples

def package : Package :=
  ⟨"mandate-ending","Verzinsung, Aufwendungen, Beendigung und Fortbestand des Auftrags (§§ 668–674 BGB)",Examples.cases⟩

end GermanLegalLean.BGB.MandateEndingCases
