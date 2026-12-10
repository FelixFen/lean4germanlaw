import GermanLegalLean.Statutes.HGB.SilentPartnershipSettlement
import GermanLegalLean.Statutes.HGB.SilentPartnershipCases

namespace GermanLegalLean.HGB.SilentPartnershipSettlement
namespace Examples

open BGB.AvoidanceGrounds (Moment)

def atDissolution : Moment := ⟨date("2026-03-20"),0⟩
def atFinalAccount : Moment := ⟨date("2026-10-25"),0⟩
def atClose : Moment := ⟨date("2026-11-30"),0⟩
def nextClose : Moment := ⟨date("2027-11-30"),0⟩
def evaluation : Moment := ⟨date("2026-12-10"),0⟩
def historical : SilentPartnership.Participation :=
  let p := SilentPartnership.Examples.participation
  { p with operation := { p.operation with atTime := atDissolution } }

def dissolved : Review := ⟨historical,evaluation,.occurred atDissolution,.yes⟩
def noDissolution : Review := { dissolved with dissolution := .absent }
def laterDissolution : Review := { dissolved with dissolution := .occurred nextClose }
def dissolutionOpen : Review := { dissolved with dissolution := .disputed }
def differentRegime : Review := { dissolved with statutorySettlementApplies := .no }

def positiveFinal : FinalBalance := ⟨.occurred atFinalAccount,.no,some 20_000⟩
def noAccount : FinalBalance := { positiveFinal with overallAccount := .absent }
def anticipated : FinalBalance := { noAccount with otherGroundForMaturity := .yes }
def staleAccount : FinalBalance :=
  { positiveFinal with overallAccount := .occurred ⟨date("2026-03-19"),0⟩ }
def negativeFinal : FinalBalance := { positiveFinal with creditCents := some (-100) }
def openCredit : FinalBalance := { positiveFinal with creditCents := none }

def openDeal : PendingDeal := ⟨"Warenauftrag 16",SilentPartnership.Examples.trade,.absent,.yes⟩
def completed : PendingDeal := { openDeal with completed := .occurred ⟨date("2026-08-12"),0⟩ }
def priorDeal : PendingDeal := { openDeal with completed := .occurred atDissolution }
def afterClose : PendingDeal := { openDeal with completed := .occurred ⟨date("2026-12-09"),0⟩ }
def completionOpen : PendingDeal := { openDeal with completed := .unknown }
def differentTrade := { openDeal.trade with businessId := "Anderer Betrieb" }
def differentDeal : PendingDeal := { openDeal with trade := differentTrade }
def internalTrade := { openDeal.trade with counterparty := historical.partner }
def internalDeal : PendingDeal := { openDeal with trade := internalTrade }
def newTrade := { openDeal.trade with concluded := .occurred atFinalAccount }
def newDeal : PendingDeal := { openDeal with trade := newTrade }
def sharesOpen : PendingDeal := { openDeal with usesApplicableParticipationRules := .unknown }

def firstFiscalClose : FiscalClose := ⟨none,atClose,.yes,some 600⟩
def noPayout : FiscalClose := { firstFiscalClose with distributionCents := some 0 }
def payoutOpen : FiscalClose := { firstFiscalClose with distributionCents := none }
def nonFiscalDate : FiscalClose := { firstFiscalClose with endsBusinessYear := .no }
def futureClose : FiscalClose := { firstFiscalClose with close := nextClose }
def secondFiscalClose : FiscalClose := { futureClose with previousClose := some atClose }
def laterAssessment : Review := { dissolved with asOf := nextClose }

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem dissolution_establishes_settlement_but_only_a_due_credit_requires_money_payment :
    dissolved.settlementRequired.established ∧
    noDissolution.settlementRequired.established false ∧ laterDissolution.settlementRequired.established false ∧
    differentRegime.settlementRequired.established false ∧
    (positiveFinal.creditPayableInMoney dissolved).established ∧
    (noAccount.creditPayableInMoney dissolved).established false ∧
    (anticipated.creditPayableInMoney dissolved).established ∧
    (staleAccount.creditPayableInMoney dissolved).established false ∧
    (negativeFinal.creditPayableInMoney dissolved).established false ∧
    !((openCredit.creditPayableInMoney dissolved).established ||
      (openCredit.creditPayableInMoney dissolved).established false) := by decide

theorem pending_deals_require_existing_open_third_party_business_at_dissolution :
    (openDeal.windingUpRequired dissolved).established ∧ (completed.windingUpRequired dissolved).established ∧
    (priorDeal.windingUpRequired dissolved).established false ∧ (newDeal.windingUpRequired dissolved).established false ∧
    (internalDeal.windingUpRequired dissolved).established false ∧
    (differentDeal.windingUpRequired dissolved).established false ∧
    !((completionOpen.windingUpRequired dissolved).established ||
      (completionOpen.windingUpRequired dissolved).established false) := by decide

theorem only_pending_deal_results_enter_continued_participation :
    (openDeal.stillSharesInResult dissolved).established ∧ (completed.stillSharesInResult dissolved).established ∧
    (newDeal.stillSharesInResult dissolved).established false ∧
    !((sharesOpen.stillSharesInResult dissolved).established ||
      (sharesOpen.stillSharesInResult dissolved).established false) := by decide

theorem fiscal_close_requires_accounts_for_newly_completed_deals_and_only_pays_credit :
    (completed.accountsMayBeDemanded dissolved firstFiscalClose).established ∧
    (completed.accountsMayBeDemanded laterAssessment secondFiscalClose).established false ∧
    (afterClose.accountsMayBeDemanded dissolved firstFiscalClose).established false ∧
    (afterClose.accountsMayBeDemanded laterAssessment secondFiscalClose).established ∧
    (completed.accountsMayBeDemanded dissolved futureClose).established false ∧
    (completed.accountsMayBeDemanded dissolved nonFiscalDate).established false ∧
    (firstFiscalClose.paymentMayBeDemanded dissolved [completed]).established ∧
    (firstFiscalClose.paymentMayBeDemanded dissolved [openDeal]).established false ∧
    (noPayout.paymentMayBeDemanded dissolved [completed]).established false ∧
    !((payoutOpen.paymentMayBeDemanded dissolved [completed]).established ||
      (payoutOpen.paymentMayBeDemanded dissolved [completed]).established false) := by decide

theorem information_concerns_deals_still_pending_at_the_fiscal_cutoff :
    (openDeal.informationMayBeDemanded dissolved firstFiscalClose).established ∧
    (afterClose.informationMayBeDemanded dissolved firstFiscalClose).established ∧
    (afterClose.informationMayBeDemanded laterAssessment secondFiscalClose).established false ∧
    (completed.informationMayBeDemanded dissolved firstFiscalClose).established false ∧
    (internalDeal.informationMayBeDemanded dissolved firstFiscalClose).established false ∧
    !((completionOpen.informationMayBeDemanded dissolved firstFiscalClose).established ||
      (completionOpen.informationMayBeDemanded dissolved firstFiscalClose).established false) := by decide

private def row (id details : String) (r : Review := dissolved) (b : FinalBalance := positiveFinal)
    (d : PendingDeal := completed) (f : FiscalClose := firstFiscalClose) : BGB.PackageCase :=
  let a := r.assessment
  ⟨"hgb-silent-partnership-settlement-" ++ id,details,[
    a.finding settlementSource [settlementSource] "Der Geschäftsinhaber schuldet die Auseinandersetzung"
      r.settlementRequired,
    a.finding creditSource [creditSource] "Der Geschäftsinhaber hat das fällige positive Auseinandersetzungsguthaben in Geld zu berichtigen"
      (b.creditPayableInMoney r),
    a.finding windingUpSource [windingUpSource] "Der Geschäftsinhaber hat das bei Auflösung schwebende Betriebsgeschäft abzuwickeln"
      (d.windingUpRequired r),
    a.finding participationSource [participationSource] "Die stille Beteiligung erfasst das Ergebnis aus diesem bei Auflösung schwebenden Geschäft"
      (d.stillSharesInResult r),
    a.finding accountsSource [accountsSource] "Der stille Gesellschafter kann zum Geschäftsjahresschluss Rechenschaft über dieses inzwischen beendigte Geschäft verlangen"
      (d.accountsMayBeDemanded r f),
    a.finding annualPaymentSource [annualPaymentSource] "Der stille Gesellschafter kann Auszahlung des für das Geschäftsjahr gebührenden Betrags verlangen"
      (f.paymentMayBeDemanded r [d]),
    a.finding informationSource [informationSource] "Der stille Gesellschafter kann Auskunft über den Stand des zum Geschäftsjahresschluss noch schwebenden Geschäfts verlangen"
      (d.informationMayBeDemanded r f)],a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "positive-final-credit" "Nach Auflösung und Gesamtabrechnung verbleibt ein fälliges Guthaben.",
  row "not-dissolved" "Die stille Gesellschaft besteht fort." noDissolution,
  row "dissolution-future" "Die Auflösung tritt erst nach dem Prüfzeitpunkt ein." laterDissolution,
  row "dissolution-disputed" "Die Wirksamkeit der Auflösung ist streitig." dissolutionOpen,
  row "other-regime" "Die Auseinandersetzung folgt einer vorrangigen Regelung." differentRegime,
  row "awaiting-account" "Die Auseinandersetzung ist noch nicht abgerechnet." (b := noAccount),
  row "other-maturity-ground" "Ein anderer Rechtsgrund macht das Guthaben bereits vor der Abrechnung fällig." (b := anticipated),
  row "account-before-dissolution" "Die vorgelegte Rechnung entstand vor der Auflösung." (b := staleAccount),
  row "no-final-credit" "Aus der Gesamtauseinandersetzung ergibt sich kein positives Guthaben." (b := negativeFinal),
  row "final-credit-open" "Die Höhe des Auseinandersetzungsguthabens steht noch nicht fest." (b := openCredit),
  row "pending" "Das Betriebsgeschäft schwebte bei Auflösung und ist am Geschäftsjahresschluss noch offen." (d := openDeal),
  row "completed-at-dissolution" "Das Geschäft war bereits bei Auflösung vollständig abgewickelt." (d := priorDeal),
  row "late-completion" "Das bei Auflösung schwebende Geschäft wird erst nach dem ausgewählten Geschäftsjahresschluss abgeschlossen." (d := afterClose),
  row "next-year-completion" "Das schwebende Geschäft wird bis zum nächsten Geschäftsjahresschluss abgeschlossen." laterAssessment (d := afterClose) (f := secondFiscalClose),
  row "previously-completed" "Das Geschäft war schon im vorangegangenen Geschäftsjahr abgeschlossen." laterAssessment (d := completed) (f := secondFiscalClose),
  row "completion-open" "Der Zeitpunkt der Beendigung des Betriebsgeschäfts ist ungeklärt." (d := completionOpen),
  row "unrelated-business" "Der Vertrag gehört zu einem anderen Betrieb." (d := differentDeal),
  row "internal-settlement" "Der Vertrag betrifft nur das Innenverhältnis zum stillen Gesellschafter." (d := internalDeal),
  row "new-liquidation-deal" "Der Geschäftsinhaber schließt während der Abwicklung einen neuen Vertrag." (d := newDeal),
  row "applicable-participation-open" "Ob die Beteiligungsregeln dieses Ergebnis erfassen, ist ungeklärt." (d := sharesOpen),
  row "annual-no-credit" "Für die im Geschäftsjahr abgeschlossenen Geschäfte gebührt kein Auszahlungsbetrag." (f := noPayout),
  row "annual-amount-open" "Der gebührende Abrechnungsbetrag steht noch nicht fest." (f := payoutOpen),
  row "wrong-closing-date" "Der gewählte Tag ist kein Geschäftsjahresschluss." (f := nonFiscalDate),
  row "future-closing-date" "Der Geschäftsjahresschluss liegt noch in der Zukunft." (f := futureClose)
]

end Examples

def package : BGB.Package :=
  ⟨"silent-partnership-settlement","Auseinandersetzung und schwebende Geschäfte nach § 235 HGB",Examples.cases⟩

end GermanLegalLean.HGB.SilentPartnershipSettlement
