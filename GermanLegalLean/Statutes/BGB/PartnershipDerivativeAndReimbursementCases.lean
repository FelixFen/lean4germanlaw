import GermanLegalLean.Statutes.BGB.PartnershipDerivativeAction
import GermanLegalLean.Statutes.BGB.PartnershipManagementReimbursement
import GermanLegalLean.Statutes.BGB.PartnershipFormationAndSeatCases

namespace GermanLegalLean.BGB.PartnershipDerivativeAndReimbursementCases

open PartnershipFormationAndSeat PartnershipMemberContributions PartnershipManagement PartnershipDerivativeAction PartnershipManagementReimbursement
open PartnershipFormationAndSeatCases (subject formation active rebutted time foundingMembers isOpen)
open PerformanceBreach (Occurrence)

def management (atTime : Tick) : ManagementAt := ⟨foundingMembers atTime,atTime,
  .statutoryAll (.noOperativeDeviation subject (.chapter .section715) atTime .yes)⟩
def claim : UnderlyingClaim := ⟨subject,"Betragsanspruch-A1",.member "Béa" .yes,.yes⟩
def omission : Omission := ⟨subject,claim.claimId,"Caro",time "Caro versäumt die konkret gebotene Sache" 24,management 24,.yes,.yes,.yes⟩
def legalPower : ActionPower := ⟨30,"Alma",claim,foundingMembers 30,omission,.yes,.unknown⟩
def thirdPower := {legalPower with claim := {claim with defendant := .thirdParty "Elias" (.found (.no,.yes))}}
def unknowingThird := {thirdPower with claim := {claim with defendant := .thirdParty "Elias" (.found (.no,.no))}}
def noProvenStanding := {legalPower with failure := {omission with failedToPursueInBreachOfDuty := .unknown}}
def earlyOmission : ActionPower := {legalPower with failure := {omission with remainsRecognizableIn := time "Angebliches Unterlassen vor Gründung" 6}}
def nonMemberOmission : ActionPower := {legalPower with failure := {omission with managingMember := "Externer Betriebsleiter"}}
def suit : FiledSuit := ⟨legalPower,"Landgericht Prüfstadt","Zivilakte AZ1",time "Alma erhebt die Klage im eigenen Namen" 30,.yes⟩
def pendingStanding := {suit with power := noProvenStanding}
def process : ProceduralStatus := ⟨suit.file,claim.claimId,time "Neue konkret festgestellte Prozesslage" 34,.yes,.unknown⟩
def filingNotice : SocietyNotice := ⟨suit.file,claim.claimId,"Alma",subject.company,time "Gesellschaft erfährt von der Klageerhebung" 31,
  .filed,.yes,.yes,.unknown⟩
def progressNotice : SocietyNotice := ⟨suit.file,claim.claimId,"Alma",subject.company,time "Gesellschaft wird über die Lage unterrichtet" 36,
  .status process,.yes,.no,.unknown⟩
def courtNotice : CourtNotice := ⟨suit.file,"Alma",suit.court,time "Gericht erfährt von der tatsächlich erfolgten Mitteilung" 39,.yes,.unknown⟩
def dubiousReport := {courtNotice with received := time process.identifiedUpdate.name 39}
def finalJudgment : Judgment := ⟨suit.file,suit.court,claim.claimId,time "Teilbezogene Entscheidung ist rechtskräftig" 47,"Entscheidung über Rechtsposition R1",.yes,.unknown⟩
def barredClause : ContractRestriction := ⟨subject,formation.founded,"Ausschluss des gesetzlichen Klagerechts K1",.yes,.yes⟩

def service : Service := ⟨subject,"Montagegeschäft G1","Alma",foundingMembers 28,28,.toCapableSociety,.yes,
  .found (time "Konkrete Geschäftsbesorgung wurde tatsächlich aufgenommen" 29),.unknown⟩
def expense : Expense := ⟨subject,service.matter,"E-11","Alma",time "Alma zahlt für konkret erforderliche Vorbereitung" 27,
  .yes,.yes,.found 1450,.unknown⟩
def loss : Loss := ⟨subject,service.matter,"L-12","Alma",time "Konkrete unfallbedingte Vermögenseinbuße" 33,.yes,.yes,.found 7300,.unknown,.unknown⟩
def request : AdvanceRequest := ⟨subject,service.matter,"Alma","Eigener noch vorbereiteter Aufwand P-3",time "Betragsvorschuss wurde wirksam verlangt" 25,
  subject.company,.yes,.yes,.yes⟩
def acquiredCash : Acquired := ⟨subject,service.matter,"R-7","Alma",time "Alma erhält das bezeichnete Geld aus der Geschäftsbesorgung" 31,
  .money "EUR" (.found 5800),.yes,.yes,.unknown,.unknown⟩
def cashAlreadySurrendered := {acquiredCash with notYetSurrenderedAsOfAssessment := .no}
def zeroCash := {acquiredCash with kind := .money "EUR" (.found 0)}
def ownUse : PrivateUse := ⟨subject,service.matter,acquiredCash.benefit,"Alma",time "Alma verwendet den Betrag tatsächlich für sich" 37,
  .found 1200,.yes,.yes,.unknown⟩
def useWithConflictingActivity := {ownUse with used := time "Konkrete Geschäftsbesorgung wurde tatsächlich aufgenommen" 37}
def expectedDate (expected actual : Tick) : Guard := .check "Die Wirkung beginnt genau am abgeleiteten Ereignis" (expected == actual)

set_option maxRecDepth 28000
set_option maxHeartbeats 100000000

theorem action_power_depends_on_an_actual_manager_omission_and_the_precise_defendant :
    (legalPower.mayPursue active).established ∧ (thirdPower.mayPursue active).established ∧
    (unknowingThird.mayPursue active).established false ∧ (nonMemberOmission.mayPursue active).established false ∧
    isOpen (earlyOmission.mayPursue active) ∧ (legalPower.mayPursue rebutted).established false ∧
    (barredClause.invalid active 30).established := by decide +kernel

theorem procedural_duties_and_the_actual_merits_judgment_are_distinct :
    isOpen (pendingStanding.mayBePursued active) ∧ (pendingStanding.owesFilingNotice active).established ∧
    (filingNotice.fulfilledPromptly suit active).established ∧ (suit.owesStatusNotice active process).established ∧
    (progressNotice.fulfilledPromptly suit active).established false ∧ (suit.mustNotifyCourt progressNotice active).established ∧
    (courtNotice.fulfilled suit progressNotice active).established ∧ isOpen (dubiousReport.fulfilled suit progressNotice active) ∧
    (suit.courtMustEncourageNotice active).established ∧ (finalJudgment.bindsSociety suit active finalJudgment.exactPartResolved).established ∧
    (finalJudgment.bindsSociety suit active "Separater nicht entschiedener Teil").established false := by decide +kernel

theorem expenses_losses_and_future_advances_use_their_own_prerequisites :
    (expense.eligible service active).established ∧ (loss.reimbursable service active).established ∧
    ({loss with causedAsImmediateConsequence := .no}.reimbursable service active).established false ∧
    (request.owed service active).established ∧ ({request with actuallyNecessitatedForPlannedManagement := .no}.owed service active).established false ∧
    isOpen ({request with reached := time "Angeblicher Vorschusseingang vor Gründung" 6}.owed service active) ∧
    isOpen ({expense with securedAmountCents := .found 0}.eligible service active) ∧
    isOpen ({loss with measuredCents := .found 0}.reimbursable service active) ∧
    (expense.interestSince service active (expectedDate 27)).established ∧ (loss.interestSince service active (expectedDate 33)).established := by decide +kernel

theorem interest_for_private_use_can_remain_after_surrender_but_needs_the_actual_money_position :
    (acquiredCash.toBeSurrendered service active).established ∧
    (cashAlreadySurrendered.toBeSurrendered service active).established false ∧
    (ownUse.interestSince cashAlreadySurrendered service active (expectedDate 37)).established ∧
    (ownUse.interestSince acquiredCash service active (expectedDate 31)).established false ∧
    isOpen ({ownUse with usedPartCents := .unknown}.interestSince zeroCash service active (expectedDate 37)) ∧
    isOpen (useWithConflictingActivity.interestSince acquiredCash service active (expectedDate 37)) := by decide +kernel

private def result (id label : String) (sources : List String) (g : Guard) : Branch String :=
  ⟨id,sources,subject.company,label,g,none⟩
private def demo (id desc : String) (atTime : Tick) (findings : List (Branch String)) : PackageCase :=
  ⟨id,desc,findings,some atTime,[],[]⟩

def cases : List PackageCase := [
  demo "715B-KLAGERECHT-UND-GEGNER" "Alma will einen konkret identifizierten Anspruch der Gesellschaft im eigenen Namen verfolgen. Die Varianten unterscheiden den Mitgesellschafter, den an der konkreten Pflichtverletzung beteiligten oder informierten Dritten und die unbekannte Rechtsverfolgungspflicht." 30 [
    result "anspruch-gegen-mitgesellschafter" "Alma kann den bezeichneten Anspruch gegen den anderen Gesellschafter selbst geltend machen" [memberClaimSource]
      (legalPower.mayPursue active),
    result "informierter-dritter" "Der rechtlich festgestellte Kenntnisbeleg eröffnet auch den Weg gegen den konkret eingeordneten Dritten" [thirdClaimSource]
      (thirdPower.mayPursue active),
    result "unbeteiligter-dritter" "Auch der ausdrücklich unbeteiligte und unwissende Dritte kann auf demselben Weg belangt werden" [thirdClaimSource]
      (unknowingThird.mayPursue active),
    result "ausschlussklausel" "Die Gesellschaftsvertragsklausel zum Ausschluss gerade dieses Klagerechts ist unwirksam" [mandatoryActionSource]
      (barredClause.invalid active 30)],
  demo "715B-UNTERRICHTUNG-UND-URTEIL" "Der tatsächliche Eingang der Klage, die spätere Prozesslage, die Mitteilung an die Gesellschaft und die an das Gericht gehen auseinander. Das Urteil entscheidet rechtskräftig nur über einen Teil des Anspruchs." 47 [
    result "erhebung" "Die tatsächliche Klageerhebung musste der Gesellschaft unverzüglich mitgeteilt werden" [notifyFilingSource]
      (suit.owesFilingNotice active),
    result "lage" "Die festgestellte neue Prozesslage begründet eine eigene Unterrichtungspflicht" [notifyProgressSource]
      (suit.owesStatusNotice active process),
    result "gericht" "Nach tatsächlich erfolgter Unterrichtung besteht die Mitteilungspflicht an das Gericht" [notifyCourtSource]
      (suit.mustNotifyCourt progressNotice active),
    result "hinwirken" "Das konkrete Gericht ist unabhängig vom späteren Urteil zum Hinwirken auf unverzügliche Unterrichtung verpflichtet" [courtEncouragesSource]
      (suit.courtMustEncourageNotice active),
    result "materielle-wirkung" "Das rechtskräftige Urteil wirkt für und gegen die Gesellschaft nur hinsichtlich des konkret entschiedenen Teils" [finalJudgmentSource]
      (finalJudgment.bindsSociety suit active finalJudgment.exactPartResolved)],
  demo "716-ERSATZ-UND-VORSCHUSS" "Alma hat Vorbereitungskosten getragen. Davon unabhängig erleidet sie im laufenden Geschäft einen unmittelbaren Verlust. Für einen anderen, noch nicht finanzierten Aufwand verlangt sie Vorschuss." 42 [
    result "bedarf-und-umstände" "Die konkret belegten, nach den Umständen für erforderlich gehaltenen Aufwendungen waren ersatzfähig" [expenseSource]
      (expense.eligible service active),
    result "unmittelbarer-verlust" "Der unmittelbar aus der Geschäftsbesorgung entstandene konkrete Verlust war zu ersetzen" [lossSource]
      (loss.reimbursable service active),
    result "vorschuss" "Für den konkret geprüften zukünftigen erforderlichen Aufwand ist der Vorschuss nach dem Zugang des Verlangens geschuldet" [advanceSource]
      (request.owed service active),
    result "ausgabe-zinsbeginn" "Der Zinsbeginn der Aufwendungsersatzforderung knüpft an die tatsächliche Aufwendung bei Marke 27 an" [expenseInterestSource]
      (expense.interestSince service active (expectedDate 27)),
    result "verlust-zinsbeginn" "Der Zinsbeginn beim unmittelbaren Verlust knüpft an seinen Eintritt bei Marke 33 an" [lossInterestSource]
      (loss.interestSince service active (expectedDate 33))],
  demo "716-HERAUSGABE-UND-EIGENNUTZUNG" "Alma erlangte aus dem Gesellschaftsgeschäft einen genau erfassten Geldbetrag. Sie verwendete einen konkreten Anteil davon für sich. Zum späteren Bewertungszeitpunkt ist die Herausgabe in einer Variante bereits erfolgt." 40 [
    result "herausgabe" "Die konkret aus der Geschäftsbesorgung erlangte Geldposition ist an die Gesellschaft herauszugeben" [surrenderSource]
      (acquiredCash.toBeSurrendered service active),
    result "eigennutzung" "Der Zinsbeginn aus der privaten Verwendung ist bei Marke 37 auch nach späterer Herausgabe nachvollziehbar" [selfUseInterestSource]
      (ownUse.interestSince cashAlreadySurrendered service active (expectedDate 37)),
    result "nullbetrag" "Ein nachweislich leerer Geldbestand trägt trotz behaupteter Eigennutzung die Verzinsung" [selfUseInterestSource]
      ({ownUse with usedPartCents := .unknown}.interestSince zeroCash service active (expectedDate 37))]]

def package : Package := ⟨"partnership-derivative-action-and-reimbursement","Gesellschafterklage, Aufwand, Verluste und Herausgabe nach §§ 715b und 716 BGB",cases⟩

end GermanLegalLean.BGB.PartnershipDerivativeAndReimbursementCases
