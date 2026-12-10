import GermanLegalLean.Statutes.BGB.MandateEnding
import GermanLegalLean.Statutes.BGB.MandateExpenses

namespace GermanLegalLean.BGB.IndependentMandateEndingRevision

open MandatePerformance MandateEnding MandateExpenses
open ReimbursementAndRemoval (OutstandingDebt)

private def r : Ref := ⟨"K-14","Emine Küster","Lothar Hamann","Konservierung empfindlicher Originaldokumente"⟩

private def p (id : String) (when : Tick) : Point := ⟨r,⟨id,when,.yes⟩⟩

private def principal (id topic : String) (when : Tick) : Message :=
  ⟨p id when,r.principal,r.agent,topic,.yes⟩

private def agent (id topic : String) (when : Tick) : Message :=
  ⟨p id when,r.agent,r.principal,topic,.yes⟩

private def m : Mandate :=
  ⟨⟨r,195,principal "Dokumentiertes Angebot D1" r.business 22,.yes,.yes,.yes,.yes⟩,
    agent "Wirksame Annahme D2" "Dokumentiertes Angebot D1" 28,.yes,.declarationToPrincipal⟩

private def money : AssetReceipt :=
  ⟨p "Empfangene Geldstelle K9" 32,"Gesondert anvertraute Geldposition K9",r.agent,.forExecution,.unknown⟩

private def appropriation : MoneyUse :=
  ⟨money,p "Ausgeführte Eigenüberweisung K11" 49,"Bei K11 verwendeter Teil von K9",r.agent,.yes,.yes,.no,.yes,.found 17400⟩

private def advance : Advance :=
  ⟨r,"Einmalige Zolluntersuchung im Vorgang Z7",agent "Vorschussverlangen V4" "Einmalige Zolluntersuchung im Vorgang Z7" 45,.yes,.yes⟩

private def outlay : Outlay :=
  ⟨r,advance.expense,p "Vollständige eigene Zahlung für Z7" 75,r.agent,.paidOrExpendedAsset,.yes,.yes,.yes⟩

private def storage : OutstandingDebt :=
  ⟨⟨"Zwischenlagerkosten F14",r.agent,r.principal,r.business⟩,"Lagervertrag F14","Kabinettservice GmbH",⟨"Lagerabschluss M8",71,.yes⟩,
    .yes,.yes,.yes,.atTime 210 .yes⟩

private def storageOutlay : Outlay :=
  ⟨r,"Zwischenlagerkosten F14",p "Lagerabschluss M8" 71,r.agent,.incurredLiability storage,.yes,.yes,.yes⟩

private def exit : ExitNotice :=
  ⟨.agentTermination,agent "Kündigung G4" r.id 62,.yes,.yes,.no,.no,.no,.no⟩

private def revoke : ExitNotice :=
  ⟨.principalRevocation,principal "Widerruf G5" r.id 62,.yes,.yes,.unknown,.unknown,.unknown,.unknown⟩

private def damage : ExitDamage :=
  ⟨p "Mehrkosten aus zusätzlicher Kühlung" 64,r.principal,exit.declaration.point.event.name,.yes⟩

private def principalDeath : PersonalChange :=
  ⟨p "Tod des Auftraggebers H1" 92,r.principal,.principalDeath,.yes,.yes,.residualDoubt⟩

private def incapacitated : PersonalChange :=
  {principalDeath with
    point := p "Rechtlich festgestellte Geschäftsunfähigkeit H3" 92
    kind := .principalIncapacity}

private def agentDeath : PersonalChange :=
  ⟨p "Tod des Beauftragten H4" 92,r.agent,.agentDeath,.yes,.yes,.residualDoubt⟩

private def emergency : EmergencyReview :=
  ⟨{principalDeath with construction := .specifiedEnd},.agent r.agent,r,"Nass gewordene Originale trocken lagern",103,.yes,.yes,
     ⟨principalDeath.point.event.name,"Nass gewordene Originale trocken lagern",.heirsOrStatutoryRepresentatives,.firstPossible 113⟩⟩

private def heir : Heir := ⟨"Valentin Hamann",agentDeath.point.event.name,.yes⟩

private def heirEmergency : EmergencyReview :=
  ⟨agentDeath,.heir heir,r,"Sofortige Stabilisierung der Originalverpackung",104,.yes,.yes,
    ⟨agentDeath.point.event.name,"Sofortige Stabilisierung der Originalverpackung",.principal,.noneThrough 120⟩⟩

private def deathNotice : DeathNoticeReview :=
  ⟨heir,agentDeath,⟨some ⟨p "Todesanzeige durch den Erben H9" 98,heir.person,r.principal,agentDeath.point.event.name,.yes⟩,.yes⟩,.yes⟩

private def expiry : OtherExpiration :=
  ⟨p "Vereinbartes Ende der Dokumentensicherung" 92,"Wirksam festgelegtes Ende dieses befristeten Auftrags",.yes,.yes⟩

private def protection : FavorableContinuation :=
  ⟨.other expiry,r,r.agent,"Kosten für konservierende Raumluft am 8. Juni",103,.yes,
    expiry.point.event.name,.firstAt 109,.firstAt 107⟩

private def refuted (g : Guard) : Bool := g.established false
private def unresolved (g : Guard) : Bool := !g.established && !g.established false

private def contested (g : Guard) : Bool :=
  unresolved g && g.gaps.any (·.evidence == .disputed)

theorem zinsbeginn_ist_eigennutzung_und_beide_qualifizierten_geldbindungen_genuegen :
    appropriation.initInterestAt m = some 49 ∧
    (appropriation.interestBase m).established ∧
    ({appropriation with legalDutyToReturnAtUse := .yes,legalDutyToUseForPrincipalAtUse := .no}.interestOwed m).established ∧
    refuted ({appropriation with useOfThisMoneyForOwnPurpose := .no}.interestOwed m) ∧
    refuted ({appropriation with legalDutyToUseForPrincipalAtUse := .no}.interestOwed m) ∧
    (appropriation.statutoryDefaultRate m .no).established ∧
    unresolved (appropriation.statutoryDefaultRate m .unknown) := by decide

theorem nullbetrag_widerspricht_belegter_eigennutzung :
    let zero := {appropriation with cents := .found 0}
    contested (zero.interestOwed m) ∧ zero.initInterestAt m = none ∧ refuted (zero.interestBase m) := by decide

theorem spaeterer_vermoegensaufwand_und_frueheres_vorschussverlangen_sind_getrennt :
    (advance.owed m (some outlay)).established ∧ (outlay.reimbursedAsExpense m).established ∧
    refuted ({advance with requiredForThisMandate := .no}.owed m) ∧
    refuted ({advance with request.relatesTo := "Eine andere Zolluntersuchung"}.owed m) ∧
    refuted ({outlay with occurrence.event.established := .no}.reimbursedAsExpense m) ∧
    unresolved ({outlay with couldReasonablyConsiderNecessary := .unknown}.reimbursedAsExpense m) := by decide

theorem fruehere_vollzahlung_sperrt_vorschuss_aber_bewiesene_teilzahlung_kann_einen_rest_lassen :
    let delayed := {advance with request.point.event.atTime := 88}
    delayed.expense = outlay.expense ∧ outlay.occurrence.event.atTime < delayed.request.point.event.atTime ∧
    contested (delayed.owed m (some outlay)) ∧
    contested (delayed.owed m (some {outlay with couldReasonablyConsiderNecessary := .unknown})) ∧
    (delayed.owed m (some {outlay with coversWholeExpensePosition := .no})).established ∧
    (delayed.owed m (some {outlay with expense := "Andere Zahlung für Z8"})).established ∧
    unresolved (delayed.owed m (some {outlay with coversWholeExpensePosition := .unknown})) ∧
    unresolved (delayed.owed m (some {outlay with occurrence.event.atTime := 88})) ∧
    (outlay.reimbursedAsExpense m).established := by decide

theorem offene_drittschuld_unterscheidet_befreiung_von_objektiv_faelliger_schuld_und_aufwand :
    (storageOutlay.claimsRelease m).established ∧ (storageOutlay.principalMayGiveSecurity m).established ∧
    refuted (storageOutlay.reimbursedAsExpense m) ∧
    refuted ({storageOutlay with kind := .incurredLiability {storage with stillOutstandingAtAssessment := .no}}.claimsRelease m) ∧
    refuted ({storageOutlay with kind := .incurredLiability {storage with maturity := .atTime 190 .yes}}.principalMayGiveSecurity m) ∧
    refuted ({storageOutlay with kind := .incurredLiability {storage with assumption.atTime := 70}}.claimsRelease m) := by decide

theorem wirksamkeit_zeitliche_zulaessigkeit_kausalitaet_und_verzicht_sind_selbstaendig :
    (revoke.revokes m).established ∧ (exit.terminates m).established ∧
    refuted (exit.permitsManner m) ∧ (damage.owed exit m).established ∧
    refuted ({damage with harmFromUntimeliness := .no}.owed exit m) ∧
    refuted ({exit with agentWaivedOrdinaryTermination := .yes}.terminates m) ∧
    ({exit with agentWaivedOrdinaryTermination := .yes,importantGroundForTermination := .yes}.terminatesDespiteWaiver m).established ∧
    ({exit with importantGroundForThisTiming := .yes}.permitsManner m).established ∧
    refuted (damage.owed {exit with importantGroundForThisTiming := .yes} m) := by decide

theorem kuendigung_und_annahme_benoetigen_eigene_ereigniskennungen :
    let duplicate := {exit with declaration.point.event.name := m.acceptance.point.event.name}
    duplicate.declaration.point.event.name = m.acceptance.point.event.name ∧
    m.acceptance.point.event.atTime < duplicate.atTime ∧ contested (duplicate.terminates m) := by decide

theorem schadenseintritt_und_kuendigung_benoetigen_eigene_ereigniskennungen :
    let duplicate := {damage with harm.event.name := exit.declaration.point.event.name}
    duplicate.harm.event.name = exit.declaration.point.event.name ∧ exit.atTime < duplicate.harm.event.atTime ∧
    contested (duplicate.owed exit m) := by decide

theorem gesetzliche_zweifelsregeln_unterscheiden_tod_und_rolle :
    (principalDeath.continuesByDefault m).established ∧
    (incapacitated.continuesByDefault m).established ∧
    refuted (principalDeath.ended m) ∧
    (agentDeath.endsByDefault m).established ∧ (agentDeath.ended m).established ∧
    refuted ({agentDeath with construction := .specifiedContinuation}.ended m) ∧
    unresolved ({principalDeath with construction := .unknown}.ended m) ∧
    refuted ({agentDeath with who := r.principal}.ended m) := by decide

theorem ersatzfuersorge_gilt_ab_ursache_bis_zur_rechtlichen_moeglichkeit :
    (emergency.owed m).established ∧ (emergency.fictionApplies m emergency.act).established ∧
    refuted (emergency.fictionApplies m "Unverbundener Privatkauf") ∧
    refuted ({emergency with reviewedAt := 91}.owed m) ∧
    refuted ({emergency with reviewedAt := 113}.owed m) ∧
    refuted ({emergency with delayDangerous := .no}.owed m) ∧
    unresolved ({emergency with alternativeCare.changeId := "Anderer Todesfall"}.owed m) ∧
    unresolved ({emergency with alternativeCare.act := "Unverbundene Maßnahme"}.owed m) ∧
    unresolved ({emergency with alternativeCare.responsible := .principal}.owed m) := by decide

theorem vor_tod_datierte_erste_fuersorge_ist_streitiger_zeitbefund :
    let impossible := {emergency with alternativeCare.availability := .firstPossible 89}
    (impossible.change.ended m).established ∧
    (89 < impossible.change.atTime) ∧
    contested (impossible.owed m) := by decide

theorem erbe_zeigt_tod_unverzueglich_an_auch_ohne_notmassnahme :
    (deathNotice.owed m).established ∧ (deathNotice.suppliedPromptly m).established ∧
    (heirEmergency.owed m).established ∧
    refuted ({heirEmergency with delayDangerous := .no}.owed m) ∧
    refuted ({deathNotice with withoutCulpableDelay := .no}.suppliedPromptly m) ∧
    refuted ({deathNotice with heir.relatedChange := principalDeath.point.event.name}.owed m) ∧
    refuted ({heirEmergency with actor := .agent r.agent}.owed m) := by decide

theorem guenstige_fiktion_erfasst_nur_das_konkrete_ende_ohne_kenntnis_oder_kennenmuessen :
    (protection.applies m).established ∧
    refuted ({protection with atTime := 107}.applies m) ∧
    refuted ({protection with actualKnowledge := .firstAt 101,hadToKnow := .absentThrough 150}.applies m) ∧
    refuted ({protection with expiry := .notice revoke}.applies m) ∧
    refuted ({protection with atTime := 90}.applies m) ∧
    refuted ({protection with operatesInFavorOfThisAgent := .no}.applies m) ∧
    unresolved ({protection with knowledgeOfExpiry := "Ein anderer Fristablauf"}.applies m) ∧
    unresolved ({protection with actualKnowledge := .unknown}.applies m) ∧
    unresolved ({protection with actualKnowledge := .absentThrough 98}.applies m) ∧
    unresolved ({protection with actualKnowledge := .firstAt 72}.applies m) := by decide

theorem entstehung_und_erloeschen_benoetigen_eigene_ereigniskennungen :
    let duplicate := {expiry with point.event.name := m.acceptance.point.event.name}
    let review := {protection with expiry := .other duplicate,knowledgeOfExpiry := duplicate.point.event.name}
    duplicate.point.event.name = m.acceptance.point.event.name ∧ m.acceptance.point.event.atTime < duplicate.point.event.atTime ∧
    contested (duplicate.ended m) ∧ contested (review.applies m) := by decide

#print axioms zinsbeginn_ist_eigennutzung_und_beide_qualifizierten_geldbindungen_genuegen
#print axioms nullbetrag_widerspricht_belegter_eigennutzung
#print axioms spaeterer_vermoegensaufwand_und_frueheres_vorschussverlangen_sind_getrennt
#print axioms fruehere_vollzahlung_sperrt_vorschuss_aber_bewiesene_teilzahlung_kann_einen_rest_lassen
#print axioms offene_drittschuld_unterscheidet_befreiung_von_objektiv_faelliger_schuld_und_aufwand
#print axioms wirksamkeit_zeitliche_zulaessigkeit_kausalitaet_und_verzicht_sind_selbstaendig
#print axioms kuendigung_und_annahme_benoetigen_eigene_ereigniskennungen
#print axioms schadenseintritt_und_kuendigung_benoetigen_eigene_ereigniskennungen
#print axioms gesetzliche_zweifelsregeln_unterscheiden_tod_und_rolle
#print axioms ersatzfuersorge_gilt_ab_ursache_bis_zur_rechtlichen_moeglichkeit
#print axioms vor_tod_datierte_erste_fuersorge_ist_streitiger_zeitbefund
#print axioms erbe_zeigt_tod_unverzueglich_an_auch_ohne_notmassnahme
#print axioms guenstige_fiktion_erfasst_nur_das_konkrete_ende_ohne_kenntnis_oder_kennenmuessen
#print axioms entstehung_und_erloeschen_benoetigen_eigene_ereigniskennungen

end GermanLegalLean.BGB.IndependentMandateEndingRevision
