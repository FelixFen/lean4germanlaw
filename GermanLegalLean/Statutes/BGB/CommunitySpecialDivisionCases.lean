import GermanLegalLean.Statutes.BGB.CommunitySpecialDivision

namespace GermanLegalLean.BGB.CommunitySpecialDivisionCases

open FamilySupport MarriageContracts MarriageContractCare MarriageContractEffects
open CommunityAssetHoldings CommunityAssetAdministration CommunityLiquidation
open CommunityLiquidationAssets CommunityLiquidationBalances CommunitySpecialDivision
open CommunityTerminationEffects (JudicialTermination)
open MarriageImpediments (Key)

private def spouses : Key := ⟨"Ehe Z74","Hanna Fuchs","Kai Bender"⟩
private def couple : Couple := ⟨spouses,150,730,.yes,.yes,.no⟩
private def contract : MarriageContracts.Contract :=
  ⟨spouses,"Ehevertrag T9",.known 150,730,.existing couple,.yes,.yes⟩
private def terms : Terms := ⟨contract.id,"Gütergemeinschaft H9",.yes,[.chooseCommunity],.yes⟩
private def record : JointRecording := ⟨contract.id,"Termin X7","Notarin D2","Urkunde H49",
  ⟨spouses.first,spouses.first,"Termin X7",.known 150,.yes⟩,⟨spouses.second,spouses.second,"Termin X7",.known 150,.yes⟩,.yes⟩
private def participates (person : String) : SpouseParticipation :=
  ⟨person,person,.personally,⟨some 44,.no,.no,.no,.no,.no⟩,.noneApplicable .yes⟩
private def agreement : OperativeAgreement := ⟨contract,terms,.jointNotarial record,participates spouses.first,participates spouses.second,
  .noRestrictiveReferrals .yes,.known 190,.yes,.yes,.yes⟩
private def former : Community := ⟨agreement,350,.yes⟩
private def remaining : UndividedPool := ⟨former,.known 410,.yes,.yes,none⟩
private def settlement : SettlementContext := ⟨⟨agreement,640,.no⟩,remaining,.formerSpouses .yes⟩
private def divorcePlan : SettlementPlan := ⟨settlement,.specialRuleAfterDivorce,.noDeparture .yes⟩
private def divorced : DivorceDecision := ⟨spouses,"Scheidungsbeschluss S5",.known 430,.yes⟩
private def request : SpouseDemand := ⟨contract.id,spouses.first,.known 535,.yes,.unknown,.unknown⟩
private def afterDivorce : DivorceRestitution := ⟨divorcePlan,divorced,request⟩
private def noDemand : DivorceRestitution := {afterDivorce with demand.made := ⟨.no,none⟩}
private def beforeDivorce : DivorceRestitution := {afterDivorce with divorce.becameOperative := .known 690}
private def afterDivision : DivorceRestitution := {afterDivorce with plan.context.undivided.unpartitionedPoolStillExists := .no}
private def conflictingDivorce : DivorceRestitution := {afterDivorce with divorce.becameOperative := .known 400}

private def initialAsset : Contribution :=
  ⟨"Anfangsbestand A8",spouses.first,contract.id,.known 190,.ownedAtEntry .yes,some ⟨"Anfangsbestand A8",spouses.first,190,90000,.yes⟩⟩
private def acquiredAsset : Contribution := ⟨"Geschenk R45",spouses.second,contract.id,.known 330,
  .privileged .gift (.known 310) .yes .no,some ⟨"Geschenk R45",spouses.second,330,30000,.yes⟩⟩
private def privilegedDifferent (route : PrivilegedAcquisition) : Contribution := {acquiredAsset with
  basis := .privileged route (.known 310) .yes .no}
private def lateGift : Contribution := {acquiredAsset with
  legalContribution := .known 450
  basis := .privileged .gift (.known 440) .yes .no
  value := some ⟨acquiredAsset.asset,spouses.second,450,30000,.yes⟩}
private def sameTimeGift : Contribution := {acquiredAsset with
  legalContribution := .known 410
  basis := .privileged .gift (.known 410) .yes .no}
private def asIncome : Contribution := {acquiredAsset with basis := .privileged .gift (.known 310) .yes .yes}
private def uncertainIncome : Contribution := {acquiredAsset with basis := .privileged .gift (.known 310) .yes .unknown}
private def datedAtAcquisition : Contribution := {acquiredAsset with value := some ⟨acquiredAsset.asset,spouses.second,310,48000,.yes⟩}
private def actualContribution : Contribution := ⟨"Lagerbestand",spouses.second,contract.id,.known 250,
  .actualContribution .yes,some ⟨"Lagerbestand",spouses.second,250,400,.yes⟩⟩
private def expiringRight : Contribution := ⟨"Wohnungsrecht N7",spouses.first,contract.id,.known 200,
  .deathDependent (.extinguishedAtDeath spouses.first) .yes,none⟩
private def conditionalRight : Contribution := {expiringRight with
  asset := "Bedingtes Recht W71"
  basis := .deathDependent (.arisesDueToDeath spouses.second) .yes}
private def monetary : RestitutionAccount := ⟨afterDivorce,[initialAsset,acquiredAsset],.yes,60000,.yes⟩
private def allCovered : RestitutionAccount := {monetary with poolAvailableCents := 180000}
private def incomeReview : RestitutionAccount := {monetary with contributions := [initialAsset,asIncome]}
private def unknownIncomeReview : RestitutionAccount := {monetary with contributions := [initialAsset,uncertainIncome]}
private def notValued : RestitutionAccount := {monetary with contributions := [initialAsset,datedAtAcquisition]}

private def calculationPlan : SettlementPlan := ⟨settlement,.calculationDateAfterJudicialTermination,.noDeparture .yes⟩
private def actualOrder : JudicialTermination := ⟨former,"Familiengericht D7","Akte DB74","Aufhebung R5",
  .known 380,.known 410,.yes,.yes,.unknown⟩
private def grounds (ground : TerminationGround) : JudicialBasis := ⟨actualOrder,ground,"Antrag H6",.yes⟩
private def filed : TerminationPetition := ⟨spouses.first,"Antrag H6",.known 260,"Akte DB74",
  "Familiengericht D7",.unknown,.unknown,.unknown⟩
private def court : JudicialCutoff := ⟨calculationPlan,grounds .under1469,filed,request⟩
private def otherRequest : JudicialCutoff := {court with petition.petition := "Anderer Antrag H7"}
private def otherDemand : JudicialCutoff := {court with demand.person := spouses.second}
private def tooLate : JudicialCutoff := {court with petition.filed := .known 395}
private def differentCourt : JudicialCutoff := {court with petition.court := "Familiengericht D9"}
private def correctlyTransferred : JudicialCutoff := {differentCourt with petition.attributionAfterCourtOrFileTransfer := .yes}
private def unsettled : JudicialCutoff := {court with termination.order.becameFinal := {}}
private def mismatchedCourtEnd : JudicialCutoff := {court with plan.context.undivided.ended := .known 450}
private def prematureFiling : JudicialCutoff := {court with petition.filed := .known 180}

private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 43000
set_option maxHeartbeats 90000000

theorem contribution_request_of_one_spouse_after_divorce_triggers_both_while_partition_is_pending :
    afterDivorce.applies.established ∧ monetary.measured.established ∧
    monetary.refundNumerator spouses.first = 5400000000 ∧ monetary.refundNumerator spouses.second = 1800000000 ∧
    noDemand.applies.established false ∧ beforeDivorce.applies.established false ∧ afterDivision.applies.established false ∧
    openGuard conflictingDivorce.applies ∧
    openGuard ({afterDivorce with demand.made := .known 410}.applies) ∧
    ({afterDivorce with demand.made := .known 410,demand.remainsOperativeIfOriginallyPremature := .yes}.applies).established := by
  decide

theorem proportional_refund_consumes_at_most_the_available_pool_and_exactly_tracks_contributions (a : RestitutionAccount) :
    let m := a.restitution.plan.context.review.marriage
    a.refundNumerator m.first + a.refundNumerator m.second = min a.total a.poolAvailableCents * a.total := by
  simp [RestitutionAccount.refundNumerator,RestitutionAccount.total,Nat.mul_add]

theorem unequal_contributions_share_a_shortfall_in_proportion_without_rounding :
    monetary.denominator = 120000 ∧ monetary.total = 120000 ∧ monetary.shortfall = 60000 ∧
    monetary.lossNumerator spouses.first = 45000 * monetary.denominator ∧
    monetary.lossNumerator spouses.second = 15000 * monetary.denominator ∧
    monetary.refundNumerator spouses.first = 45000 * monetary.denominator ∧
    monetary.refundNumerator spouses.second = 15000 * monetary.denominator ∧
    allCovered.shortfall = 0 ∧ allCovered.refundNumerator spouses.first = 90000 * allCovered.denominator ∧
    openGuard ({monetary with poolValueLegallyAvailableAndMeasured := .unknown}.measured) := by
  decide

theorem ownership_at_entry_and_each_privileged_route_are_separately_checked :
    (initialAsset.counts settlement).established ∧ (actualContribution.counts settlement).established ∧
    ({initialAsset with legalContribution := .known 195}.counts settlement).established false ∧
    ([.uponDeath,.futureInheritance,.gift,.endowment] : List PrivilegedAcquisition).all
      (fun route => ((privilegedDifferent route).counts settlement).established) = true ∧
    (asIncome.counts settlement).established false ∧ (asIncome.excludedAsIncome settlement).established ∧
    incomeReview.measured.established ∧ incomeReview.totalOf spouses.second = 0 ∧
    (lateGift.counts settlement).established false ∧
    openGuard (sameTimeGift.counts settlement) ∧
    openGuard (uncertainIncome.counts settlement) ∧ openGuard unknownIncomeReview.measured := by
  decide

theorem death_dependency_and_valuation_by_legal_contribution_do_not_follow_date_of_acquisition :
    (expiringRight.counts settlement).established ∧ (conditionalRight.counts settlement).established ∧
    ({conditionalRight with legalContribution := .known 410}.counts settlement).established ∧
    ({conditionalRight with basis := .deathDependent (.arisesDueToDeath "Fremde Person") .yes}.counts settlement).established false ∧
    (acquiredAsset.valued settlement).established ∧ openGuard (datedAtAcquisition.valued settlement) ∧
    openGuard notValued.measured ∧
    ({monetary with contributions := [initialAsset,initialAsset]}.measured).established false := by
  decide

theorem the_successful_petition_creates_a_distinct_fictional_pendency_date_after_judicial_termination :
    court.fictionalPendency = some 260 ∧ court.termination.order.becameFinal.time = some 410 ∧
    [TerminationGround.under1447,.under1448,.under1469].all
      (fun ground => ({court with termination := grounds ground}.fictionalPendency == some 260)) = true ∧
    otherRequest.applies.established false ∧ otherDemand.fictionalPendency = none ∧
    ({court with termination.ground := .different}.applies).established false ∧
    tooLate.applies.established false ∧
    openGuard differentCourt.applies ∧ correctlyTransferred.fictionalPendency = some 260 ∧
    openGuard unsettled.applies ∧ openGuard mismatchedCourtEnd.applies ∧
    openGuard prematureFiling.applies := by
  decide

private def demo (id story : String) (branches : List (Branch String)) : PackageCase :=
  ⟨"TBS-" ++ id,story,branches,some settlement.review.reviewedAt,[],[]⟩

def cases : List PackageCase := [
  demo "NUR-EINER-VERLANGT-ERSTATTUNG-FUER-BEIDE" "Nur Hanna verlangt nach wirksamer Scheidung die gesetzliche Wertabrechnung. Die Auseinandersetzung ist noch nicht abgeschlossen. Hanna hat 900 Euro und Kai 300 Euro eingebracht, verfügbar sind 600 Euro."
    (monetary.rules ++ initialAsset.rules settlement ++ acquiredAsset.rules settlement),
  demo "VOLLSTAENDIGE-DECKUNG-BEIDER-BEITRAEGE" "Nach Abzug vorrangiger Positionen stehen 1.800 Euro für 1.200 Euro Einbringungswerte beider Ehegatten zur Verfügung."
    allCovered.rules,
  demo "OHNE-VERLANGEN" "Die Ehe ist bereits geschieden und die Auseinandersetzung läuft. Ein Verlangen nach der besonderen Wertabrechnung wurde nachweislich nicht gestellt."
    [noDemand.rule],
  demo "SCHEIDUNG-ERST-NACH-BEWERTUNG" "Die Auseinandersetzung läuft. Der bestätigte Zeitpunkt der Rechtskraft der Scheidung liegt erst nach dem Bewertungszeitpunkt."
    [beforeDivorce.rule],
  demo "AUSEINANDERSETZUNG-BEREITS-BEENDET" "Die Masse ist zum Prüfzeitpunkt auseinandergesetzt. Geprüft ist ein zu diesem Zeitpunkt geltend gemachtes Verlangen."
    [afterDivision.rule],
  demo "SCHEIDUNG-UND-GUETERSTAND-WIDERSPRECHEN-SICH" "Die Informationen belegen eine frühere rechtswirksame Scheidung und führen den Güterstand derselben Ehe als erst später beendet."
    [conflictingDivorce.rule],
  demo "BEI-EINTRITT-EIGENES-VERMOEGEN" "Der bezeichnete Anfangsbestand gehörte Hanna beim Eintritt. Der bei Eintritt festgestellte Wert beträgt 900 Euro."
    (initialAsset.rules settlement),
  demo "ERWERB-VON-TODES-WEGEN" "Der konkrete Erwerb von Todes wegen ist rechtlich als begünstigter Erwerb eingeordnet. Die Einbringung und ihr Zeitpunkt sind festgestellt."
    ((privilegedDifferent .uponDeath).rules settlement),
  demo "ERWERB-WEGEN-KUENFTIGEM-ERBRECHT" "Kai hat den konkret bezeichneten Gegenstand mit Rücksicht auf sein künftiges Erbrecht erworben."
    ((privilegedDifferent .futureInheritance).rules settlement),
  demo "SCHENKUNG-ERST-NACH-ENDE-DER-GUETERGEMEINSCHAFT" "Der konkret bezeichnete Geschenkgegenstand wurde erst nach dem rechtlich bestätigten Ende der Gütergemeinschaft erworben und angeblich eingebracht."
    (lateGift.rules settlement),
  demo "SCHENKUNG-AN-DERSELBEN-ZEITMARKE-WIE-ENDE" "Erwerb und Ende fallen in dieselbe Zeitmarke; die Reihenfolge innerhalb der Zeitmarke ist offen."
    (sameTimeGift.rules settlement),
  demo "SCHENKUNG-IST-HIER-EINKUNFT" "Der nach seiner Art grundsätzlich erfasste Erwerb ist nach den konkret geprüften Umständen rechtlich als Einkunft einzuordnen."
    (incomeReview.rules ++ asIncome.rules settlement),
  demo "EINKUENFTE-EINORDNUNG-OFFEN" "Herkunft und Wert sind belegt. Die Einordnung als Einkünfte und damit die Berücksichtigung beim Eingebrachten ist offen."
    (unknownIncomeReview.rules ++ uncertainIncome.rules settlement),
  demo "AUSSTATTUNG-REGULAER" "Die dem Ehegatten rechtlich zugeordnete Ausstattung wird für die Einbringungsrechnung geprüft."
    ((privilegedDifferent .endowment).rules settlement),
  demo "RECHT-ERLISCHT-MIT-TOD" "Das bezeichnete Recht der Ehefrau würde mit ihrem Tod erlöschen."
    (expiringRight.rules settlement),
  demo "ERWERB-DURCH-TOD-BEDINGT" "Der Erwerb des konkret bezeichneten Rechts ist durch den Tod des anderen Ehegatten bedingt."
    (conditionalRight.rules settlement),
  demo "WERTERMITTLUNG-AM-FALSCHEN-TAG" "Für das am Tag 330 rechtlich eingebrachte Geschenk liegt nur der Wert am früheren Erwerbstag 310 vor."
    (notValued.rules ++ datedAtAcquisition.rules settlement),
  demo "FIKTION-DATUM-DES-ERFOLGREICHEN-AUFHEBUNGSANTRAGS" "Hannas einschlägiger Aufhebungsantrag wurde an Tag 260 gestellt. Die gerichtliche Aufhebung wurde an Tag 410 rechtskräftig. Hanna verlangt die Abrechnung am fiktiven Stichtag."
    [court.rule],
  demo "FIKTION-AUS-AUFHEBUNG-NACH-1447" "Die verifizierte Aufhebungsentscheidung dieser Akte beruht auf § 1447. Die obsiegende Partei stellt das besondere Verlangen."
    [({court with termination := grounds .under1447}).rule],
  demo "FIKTION-AUS-AUFHEBUNG-NACH-1448" "Die verifizierte Aufhebungsentscheidung dieser Akte beruht auf § 1448. Die obsiegende Partei stellt das besondere Verlangen."
    [({court with termination := grounds .under1448}).rule],
  demo "FIKTION-ANTRAG-AUS-ANDERER-AKTE" "Das vorhandene Dokument bezeichnet einen anderen Aufhebungsantrag. Geprüft wird die Bindung an den konkret erfolgreichen Antrag."
    [otherRequest.rule,differentCourt.rule],
  demo "FIKTION-VERLANGEN-DES-ANDEREN-EHEGATTEN" "Die gerichtliche Entscheidung erwirkte Hanna. Das besondere Verlangen wird nur von Kai gestellt."
    [otherDemand.rule],
  demo "FIKTION-EINZIGER-ANTRAG-ERST-NACH-ERLASS" "Der angeblich maßgebliche Antrag wurde erst nach Erlass des konkreten Aufhebungsbeschlusses gestellt."
    [tooLate.rule],
  demo "FIKTION-RECHTSKRAFT-OFFEN" "Beschluss und Antrag sind bezeichnet. Die Rechtskraft der Aufhebung ist noch nicht festgestellt."
    [unsettled.rule],
  demo "FIKTION-VERWEISUNG-BELEGT" "Die konkret zugeordnete gerichtliche Verweisung verbindet den Antrag im früheren Verfahren mit der erfolgreichen Entscheidung."
    [correctlyTransferred.rule]]

def package : Package :=
  ⟨"community-special-division","Werterstattung nach Scheidung und gerichtlicher Stichtag (§§ 1478–1479 BGB)",cases⟩

end GermanLegalLean.BGB.CommunitySpecialDivisionCases
