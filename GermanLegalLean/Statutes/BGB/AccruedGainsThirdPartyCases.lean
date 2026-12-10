import GermanLegalLean.Statutes.BGB.AccruedGainsThirdParty

namespace GermanLegalLean.BGB.AccruedGainsThirdPartyCases

open FamilySupport MaritalPropertyAdministration AccruedGainsValuation AccruedGainsAccounting
open AccruedGainsAtTermination AccruedGainsClaim AccruedGainsJudicialRelief AccruedGainsThirdParty
open MarriageImpediments (Key)
open Std.Internal (mkRat)

private def spouses : Key := ⟨"Ehe L38","Ben Fleck","Maja Veith"⟩
private def couple : Couple := ⟨spouses,140,560,.yes,.yes,.no⟩
private def regime : Regime := ⟨couple,100,140,.noEffectiveDifferentAgreement .yes⟩
private def ended : EndOfRegime := ⟨spouses,"Güterstandsende H62",.known 420,.yes⟩
private def unit := "Vergleichseuro"
private def schedule (person : String) : Schedule :=
  ⟨⟨spouses,person,unit⟩,regime,ended,100,.yes,.termination .yes⟩

private def money (atTime amount : Nat) : Amount := ⟨atTime,unit,some amount,.yes⟩
private def funds (s : Schedule) (id : String) (atTime amount : Nat) : Position :=
  ⟨s.scope,id,.asset (.ordinary (money atTime amount)),.yes⟩

private def debtorClosing (s : Schedule) (atTime fundsHeld : Nat) : Ledger := ⟨s.scope,"Schlussbestand K8",
  [funds s "Bankguthaben" atTime fundsHeld,⟨s.scope,"Verbindlichkeit V7",.debt (money atTime 45),.yes⟩],.yes⟩
private def transferId := "Vermögensübertragung M83"
private def recipient := "Iris Sulz"
private def loss (s : Schedule) (referenceTime : Nat) : LossReview :=
  ⟨s.scope,transferId,350,355,.yes,⟨.yes,.no,.no,.no,.yes,.no,.no⟩,
    money 355 200,.yes,some ⟨s.scope,ended.docket,referenceTime,230,.yes⟩⟩

private def debtorFile (s : Schedule) (accountAt fundsHeld : Nat) : GainFile :=
  ⟨s,⟨s.scope,"Anfang D51",[funds s "Anfangsguthaben" 100 55],.yes⟩,[],.yes,
    debtorClosing s accountAt fundsHeld,[loss s accountAt],.yes,none⟩

private def creditorFile (s : Schedule) (accountAt : Nat) : GainFile :=
  ⟨s,⟨s.scope,"Anfang B61",[funds s "Anfangsguthaben der Gläubigerin" 100 100],.yes⟩,[],.yes,
    ⟨s.scope,"Schlussbestand der Gläubigerin",[funds s "Schlussguthaben" accountAt 100],.yes⟩,[],.yes,none⟩

private def monetaryClaim : ClaimReview :=
  ⟨"Ausgleich C14",debtorFile (schedule spouses.first) 420 80,creditorFile (schedule spouses.second) 420,
    .terminationWhileBothLiving ⟨ended,.yes⟩,.clearCasesOnly⟩

private def conveyance : Conveyance := ⟨spouses,monetaryClaim.id,transferId,spouses.first,recipient,"Wertgegenstand G14",
  .known 350,.known 355,.yes,.yes,.gift .yes⟩
private def dritt : ClaimAgainstThird := ⟨.basic monetaryClaim,conveyance,.fromClosingLedger⟩
private def knownIntent : Knowledge := ⟨transferId,recipient,350,.yes⟩
private def forOther (knowledge : Knowledge) : ClaimAgainstThird :=
  let lossFromOtherAct := {loss (schedule spouses.first) 420 with conduct.unremuneratedGift := .no}
  {dritt with
    act.kind := .other .yes knowledge
    basis := .basic {monetaryClaim with debtor.loss := [lossFromOtherAct]}}
private def valuation : EnrichmentValue :=
  ⟨transferId,recipient,conveyance.benefit,unit,some (mkRat 40 1),.yes,none⟩
private def approvedLimit : EnrichmentValue :=
  {valuation with amount := some (mkRat 70 1),combinedLegalLimit := some ⟨mkRat 55 1,.yes⟩}

private def earlierSchedule (person : String) : Schedule :=
  {schedule person with cutoff := .divorceProceeding 380 .yes}
private def filingDossier : ClaimAgainstThird := {dritt with
  basis := .basic {monetaryClaim with
    debtor := debtorFile (earlierSchedule spouses.first) 380 110
    creditor := creditorFile (earlierSchedule spouses.second) 380}}
private def separateEnd := EndingNet.separateEndLedger monetaryClaim.debtor.closing .yes

private def estateFacts : IntestateSuccession.Context :=
  ⟨"Erbfallprüfung M11","Erbfall P24",spouses.first,"Nachlass J8",420,560,.yes,.yes,.yes⟩
private def deathFacts : DeathContext := ⟨regime,ended,estateFacts,spouses.first,spouses.second,.yes,.yes⟩
private def deathDossier : ClaimAgainstThird := {dritt with
  basis := .basic {monetaryClaim with
    route := .deathOfDebtor deathFacts ⟨spouses,estateFacts.estate,spouses.second,.no,.no⟩}}
private def pendingRenunciation : ClaimAgainstThird := {dritt with
  basis := .basic {monetaryClaim with
    route := .deathOfDebtor deathFacts ⟨spouses,estateFacts.estate,spouses.second,.yes,.no⟩}}
private def bothInheriting : ClaimAgainstThird := {dritt with
  basis := .basic {monetaryClaim with
    route := .deathOfDebtor deathFacts ⟨spouses,estateFacts.estate,spouses.second,.yes,.yes⟩}}
private def awaiting : RenunciationDelay := ⟨monetaryClaim.id,estateFacts.estate,spouses.second,.inheritance,.yes⟩

private def fullPayment (r : ClaimAgainstThird) : MultipleObligors.Satisfaction :=
  ⟨r.subject,"Tilgung des deckungsgleichen Betrags",spouses.second,spouses.first,
    ⟨"Zahlung der gemeinsamen 40 Euro",490,.yes⟩,.found 490,.performance,.whole,.yes⟩
private def paidDossier (f : MultipleObligors.JointDebt) (payment : MultipleObligors.Satisfaction) :
    MultipleObligors.Dossier := ⟨f,520,[payment],.yes,.found 40,unit,.yes,none⟩

private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def row (rows : List (Branch String)) (rule : String) : Bool :=
  rows.any (fun r => r.id == rule && r.supported)

set_option maxRecDepth 27000
set_option maxHeartbeats 42000000

theorem actual_net_omits_the_fictional_addition_and_exposes_the_deficit :
    monetaryClaim.availableNet = some 35 ∧ monetaryClaim.addedBack = some 200 ∧
    monetaryClaim.payable = some (mkRat 90 1) ∧
    (dritt.net.deficit dritt.basis).2 = some (mkRat 55 1) ∧ dritt.qualified.established ∧
    ({dritt with basis := .basic {monetaryClaim with debtor := debtorFile (schedule spouses.first) 420 350}}.qualified).established false := by
  decide

theorem a_gift_needs_conferred_benefit_disadvantaging_intent_and_an_identified_third_party :
    row dritt.rules "wertersatzanspruch-gegen-beschenkten-dritten" ∧
    ({dritt with act.obtained := ⟨.no,none⟩}.qualified).established false ∧
    ({dritt with act.intendedToDisadvantageThisCreditor := .no}.qualified).established false ∧
    ({dritt with act.third := spouses.second}.qualified).established false ∧
    openGuard {dritt with net := .unknown}.qualified := by decide

theorem other_acts_require_this_thirds_knowledge_at_the_act_without_a_gift :
    (forOther knownIntent).qualified.established ∧
    !(row (forOther knownIntent).rules "wertersatzanspruch-gegen-beschenkten-dritten") ∧
    row (forOther knownIntent).rules "wertersatzanspruch-gegen-dritten-bei-anderer-rechtshandlung" ∧
    (forOther {knownIntent with knewTheDebtorsDisadvantagingIntentAtThatTime := .no}).qualified.established false ∧
    (forOther {knownIntent with checkedAt := 355}).qualified.established false ∧
    openGuard (forOther {knownIntent with knewTheDebtorsDisadvantagingIntentAtThatTime := .unknown}).qualified := by decide

theorem an_earlier_calculation_cannot_by_itself_substitute_for_the_actual_end_ledger :
    filingDossier.basis.amount = some (mkRat 105 1) ∧
    openGuard filingDossier.qualified ∧
    ((separateEnd.deficit filingDossier.basis).2) = some (mkRat 70 1) ∧
    ({filingDossier with net := separateEnd}.qualified).established ∧
    ({filingDossier with net := .separateEndLedger filingDossier.basis.review.debtor.closing .yes}.qualified).established false := by
  decide

theorem restitution_option_is_distinct_from_the_quantified_enrichment_and_actual_performance :
    row dritt.rules "zahlung-durch-herausgabe-des-erlangten-abwendbar" ∧
    (valuation.compensation dritt).2 = some (mkRat 40 1) ∧
    (dritt.jointDebt valuation).isSome ∧
    ({valuation with third := "Andere Person"}.compensation dritt).2.isNone ∧
    openGuard ({valuation with amount := some (mkRat 70 1)}.compensation dritt).1 := by decide

theorem an_adjudicated_combined_limit_can_supply_the_amount_without_an_automatic_cap :
    (approvedLimit.compensation dritt).2 = some (mkRat 55 1) ∧
    ({approvedLimit with combinedLegalLimit := some ⟨mkRat 75 1,.yes⟩}.compensation dritt).2.isNone ∧
    openGuard ({approvedLimit with combinedLegalLimit := some ⟨mkRat 55 1,.unknown⟩}.compensation dritt).1 := by decide

theorem payment_of_the_common_portion_counts_once_even_if_the_spouses_claim_is_higher :
    (dritt.jointDebt valuation).any (fun obligation =>
      ((fullPayment dritt).forOther obligation recipient 520).supported ∧
      ((paidDossier obligation (fullPayment dritt)).outstanding).established false ∧
      ((paidDossier obligation
          {fullPayment dritt with event.established := .unknown}).outstanding).established false == false) ∧
    dritt.basis.amount = some (mkRat 90 1) := by decide

theorem inheritance_and_legacy_renunciation_delays_leave_commencement_tied_to_termination :
    let start := deathDossier.rules.find? (·.id == "verjaehrung-des-drittanspruchs-beginnt-mit-gueterstandsende")
    start.any (fun finding => finding.supported && finding.eventAt == some 420) ∧
    (awaiting.noSuspension deathDossier).established ∧
    ({awaiting with kind := .legacy}.noSuspension deathDossier).established ∧
    (awaiting.noSuspension dritt).established false ∧
    ({awaiting with estate := "Fremder Nachlass"}.noSuspension deathDossier).established false := by decide

theorem pending_disclaimer_does_not_suspend_the_later_claim_under_the_stated_condition :
    pendingRenunciation.qualified.established false ∧
    (awaiting.noSuspension pendingRenunciation).established false ∧
    (awaiting.conditionalRule pendingRenunciation).supported ∧
    (awaiting.conditionalRule pendingRenunciation).eventAt = some 420 ∧
    (awaiting.conditional pendingRenunciation).premises.any (·.basis == .interpretation) ∧
    (awaiting.conditional bothInheriting).established false := by decide

private def demo (id description : String) (rules : List (Branch String)) : PackageCase :=
  ⟨"ZAD-" ++ id,description,rules,some couple.asOf,[],[]⟩

def cases : List PackageCase := [
  demo "SCHENKUNG-MIT-DECKUNGSLUECKE" "Der Schuldner gibt einem Dritten unentgeltlich und in Benachteiligungsabsicht einen Wertgegenstand. Die berechnete Ausgleichsforderung beträgt 90 Euro, der tatsächlich vorhandene Nettobestand 35 Euro."
    (dritt.rules (some valuation)),
  demo "NUR-ZUR-ZUWENDUNG-VERPFLICHTET" "Der Dritte hat den versprochenen Gegenstand noch nicht erhalten."
    ({dritt with act.obtained := ⟨.no,none⟩}.rules),
  demo "KEIN-DECKUNGSFEHLBETRAG" "Der berechneten Ausgleichsforderung steht ein ausreichender tatsächlicher Nettobestand beim Güterstandsende gegenüber."
    ({dritt with basis := .basic {monetaryClaim with debtor := debtorFile (schedule spouses.first) 420 350}}.rules),
  demo "ANDERE-HANDLUNG-MIT-KENNTNIS" "Die andere Rechtshandlung verschafft dem Dritten einen Vorteil. Er kennt zur maßgeblichen Zeit die Benachteiligungsabsicht."
    ((forOther knownIntent).rules (some valuation)),
  demo "ANDERE-HANDLUNG-OHNE-KENNTNISBELEG" "Die Kenntnis des Dritten im Zeitpunkt der anderen Rechtshandlung ist noch ungeklärt."
    ((forOther {knownIntent with knewTheDebtorsDisadvantagingIntentAtThatTime := .unknown}).rules),
  demo "TATSAECHLICHER-ENDSTICHTAG-FEHLT" "Die Berechnung der Forderung knüpft an einen früheren Stichtag an. Der für § 1390 maßgebliche spätere Bestand ist gesondert zu bestimmen."
    (filingDossier.rules),
  demo "SPAETERER-TATSAECHLICHER-NETTOBESTAND" "Neben der vorverlegten Ausgleichsrechnung ist ein geeigneter Nettobestand beim tatsächlichen Güterstandsende ermittelt."
    ({filingDossier with net := separateEnd}.rules),
  demo "BEREICHERUNGSWERT-UEBER-DECKUNGSLUECKE" "Der für die Bereicherung ermittelte Betrag übersteigt die Deckungslücke. Der anschließend ersatzfähige Betrag bleibt offen."
    (dritt.rules (some {valuation with amount := some (mkRat 70 1)})),
  demo "BEREICHERUNGSWERT-UND-ERMITTELTE-HAFTUNGSGRENZE" "Der bereicherungsrechtliche Wert beträgt 70 Euro. Der gesetzlich ersatzfähige Betrag ist unter Berücksichtigung der Deckungslücke im konkreten Fall mit 55 Euro rechtsverbindlich ermittelt."
    (dritt.rules (some approvedLimit)),
  demo "ZAHLUNG-AUF-DEN-GEMEINSAMEN-TEIL" "Der Ehegatte zahlt den ganzen gemeinsamen Teil von 40 Euro. Er kann im selben Umfang auch vom Dritten nicht nochmals verlangt werden."
    (dritt.rules (some valuation) ++ ((dritt.jointDebt valuation).map (fun obligation =>
      [(fullPayment dritt).forOther obligation recipient 520])).getD []),
  demo "VERJAEHRUNGSBEGINN-TROTZ-ERBAUSSCHLAGUNG" "Die Ehegattin kann den Drittanspruch erst nach Ausschlagung geltend machen. Als Verjährungsbeginn bleibt die Beendigung des Güterstands bestimmt."
    (deathDossier.rules ++ [awaiting.rule deathDossier]),
  demo "VERJAEHRUNGSBEGINN-TROTZ-VERMAECHTNISAUSSCHLAGUNG" "Die Ehegattin kann den Drittanspruch erst nach Ausschlagung des Vermächtnisses geltend machen. Die bezeichnete Verzögerung hemmt die Verjährung aus diesem Grund nicht."
    (deathDossier.rules ++ [{awaiting with kind := .legacy}.rule deathDossier]),
  demo "AUSSCHLAGUNG-STEHT-NOCH-AUS" "Die Ehegattin ist als Erbin berufen und hat noch nicht ausgeschlagen. Unter der ausgewiesenen Annahme der wirksamen Ausschlagung ist die fehlende Hemmung durch dieses Warten prüfbar."
    (pendingRenunciation.rules ++ [awaiting.conditionalRule pendingRenunciation])]

def package : Package :=
  ⟨"accrued-gains-third-party","Wertersatz, Gesamtschuld und Verjährungsbeginn beim Drittanspruch (§ 1390 BGB)",cases⟩

end GermanLegalLean.BGB.AccruedGainsThirdPartyCases
