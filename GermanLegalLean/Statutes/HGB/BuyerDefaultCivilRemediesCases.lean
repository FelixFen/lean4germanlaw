import GermanLegalLean.Statutes.HGB.BuyerDefaultCivilRemedies
import GermanLegalLean.Statutes.HGB.SelfHelpSaleCases

namespace GermanLegalLean.HGB.BuyerDefaultCivilRemedies
namespace Examples

open BGB.AvoidanceGrounds (Moment)
open BGB.CreditorDefault (Facts Performance PerformanceEvent)
open BGB.PerformanceBreach (Occurrence Record)

private def tick (m : Moment) : Tick := m.tick?.getD 0
private def atOffer : Moment := ⟨date("2026-03-19"),36000⟩
private def atAct := SelfHelpSale.Examples.atSale
private def atCreated : Moment := ⟨date("2026-03-10"),36000⟩
private def asOf := CommercialSale.baseline.assessment.asOf
private def event (name : String) (m : Moment) : Occurrence := ⟨name,tick m,.yes⟩
private def recorded (a : α) : Record α := ⟨some a,.yes⟩
private def absent : Record α := ⟨none,.yes⟩

def performance : Performance :=
  ⟨CommercialSale.baseline.id, SelfHelpSale.Examples.item,"Kiste Ware",
    CommercialSale.baseline.seller, CommercialSale.baseline.buyer⟩

def defaultFacts : Facts := {
  key := performance, time := tick atOffer, asOf := tick asOf, obligationExamined := .yes
  actualOffer := recorded ⟨performance,event "Geschuldete Ware gehörig angeboten" atOffer,.yes⟩
  verbalOffer := absent, priorRefusal := absent
  cooperation := { actionNeededForThisPerformance := .no, timing := .notFixed, invoked := absent }
  ability := some ⟨performance,tick atOffer,.yes⟩, acceptance := .notAccepted, tenderTime := .fixedTimeReached
  temporaryPrevention := .no, announced := absent, ended := absent }

def review : Review := ⟨CommercialSale.baseline,performance,.calculated defaultFacts,atAct⟩
def noDefault : Review := { review with buyerDefault := .assessed .no }
def openDefault : Review := { review with buyerDefault := .assessed .unknown }
def hgbProposalWithoutWarning : SelfHelpSale.Review :=
  { SelfHelpSale.Examples.nonWarning with buyerDefault := review.buyerDefault, completed := .no }
def noCommercialParty : CommercialSale.Party := ⟨.no,.no,.no⟩
def privateTrade : Review := { review with sale := { review.sale with
  sellerBusiness := noCommercialParty, buyerBusiness := noCommercialParty } }

def expenses : BGB.CreditorDefaultEffects.ExtraExpense :=
  ⟨defaultFacts,⟨performance,event "Notwendige Aufbewahrungskosten entstanden" atAct,.yes⟩,.storage,2500,.yes,.yes⟩
def normalCosts := { expenses with requiredExtraExpense := .no }
def openCosts := { expenses with requiredExtraExpense := .unknown }
def otherObligation : Performance := { performance with obligation := "Kauf B" }
def foreignCosts : BGB.CreditorDefaultEffects.ExtraExpense :=
  { expenses with defaultCase := { defaultFacts with key := otherObligation } }

private def matter : BGB.PerformancePlaceAndTime.Case :=
  ⟨performance,event "Wirksamer Anspruch" atCreated,tick asOf,.yes,.yes⟩
private def depositGrounds : BGB.PerformanceDeposit.DepositGrounds :=
  ⟨tick atAct,performance,.calculated defaultFacts,.no,.no,.no,.no,.no⟩
private def securities : Performance := { performance with item := "Wertpapierposten W", subject := "Wertpapiere" }
private def securitiesTender : PerformanceEvent :=
  ⟨securities,event "Geschuldete Wertpapiere gehörig angeboten" atOffer,.yes⟩
private def securitiesDefault : Facts := { defaultFacts with
  key := securities, actualOffer := recorded securitiesTender, ability := some ⟨securities,tick atOffer,.yes⟩ }
private def depositSubmission : BGB.PerformanceDeposit.Submission :=
  ⟨"Hinterlegung H1",securities,"Geschuldete Wertpapiere",.securities,securities.debtor,"Hinterlegungsstelle",
    event "Die bezeichnete öffentliche Stelle nimmt die Wertpapiere an" atAct,.yes,.yes,.yes⟩
def securitySale : Review := { review with
  sale := { review.sale with subject := .securities }, performance := securities, buyerDefault := .calculated securitiesDefault }
def depositFacts : BGB.PerformanceDeposit.Facts :=
  ⟨{ matter with key := securities },depositSubmission,
    { depositGrounds with key := securities, delay := .calculated securitiesDefault }⟩
def unqualifiedOffice : BGB.PerformanceDeposit.Facts :=
  { depositFacts with submission := { depositSubmission with designatedPublicOffice := .no } }

private def saleKey : BGB.SelfHelpSale.SaleKey :=
  ⟨performance,"Kiste Ware","Zivilrechtlicher Verkauf V1","Handelsmaklerin L",tick atAct⟩
private def civilSaleGrounds : BGB.SelfHelpSale.Grounds :=
  ⟨matter,saleKey,depositGrounds,.yes,.yes,.outside,.no,.no⟩
def civilFreeSale : BGB.SelfHelpSale.FreeSale :=
  ⟨civilSaleGrounds,.commercialBroker saleKey saleKey.actor .yes .yes,
    ⟨saleKey,.market,some 8000,"EUR",.yes⟩,.yes,absent⟩
def civilFreeSaleCanDeposit : BGB.SelfHelpSale.FreeSale :=
  { civilFreeSale with grounds := { civilSaleGrounds with unsuitableForDeposit := .no } }

private def announcement : BGB.SelfHelpSale.Announcement :=
  ⟨saleKey,event "Öffentliche Bekanntmachung" atOffer,.unknown,.yes,.yes,
    .found (some (tick atAct)),.found (some "Halle S"),.found none⟩
private def auctionWarning : BGB.SelfHelpSale.PrivateNotice :=
  ⟨saleKey,.warning,performance.debtor,performance.creditor,
    event "Die Androhung geht dem Käufer zu" atOffer,.yes,.unknown,.unknown,.no⟩
def civilAuction : BGB.SelfHelpSale.PublicAuction := {
  grounds := civilSaleGrounds
  officer := ⟨saleKey,saleKey.actor,"Süd",.appointedAuctioneer .yes .yes .yes⟩
  mode := .onsite "Halle S" .yes .yes
  actuallyOpenToPublic := .yes
  announcement := recorded announcement
  warning := ⟨recorded auctionWarning,.no,.no,.no⟩ }
def auctionMissingPublication : BGB.SelfHelpSale.PublicAuction := { civilAuction with announcement := absent }

def other : OtherCivilPower := ⟨performance,tick atAct,tick asOf,"§ 300 Abs. 1 BGB",.yes⟩
def unspecified : OtherCivilPower := { other with basis := "" }
def subsequent : OtherCivilPower := { other with time := tick atOffer }

set_option maxHeartbeats 600000

theorem ordinary_necessary_expense_survives_without_hgb_sale :
    hgbProposalWithoutWarning.publicAuctionPermitted.established false ∧
    (review.preserves (.extraExpense expenses)).established ∧
    (review.preserves (.extraExpense normalCosts)).established false ∧
    !((review.preserves (.extraExpense openCosts)).established ||
      (review.preserves (.extraExpense openCosts)).established false) := by decide

theorem independently_supported_deposit_and_sale_remain_available :
    (securitySale.preserves (.deposit depositFacts)).established ∧
    (securitySale.preserves (.deposit unqualifiedOffice)).established false ∧
    (review.preserves (.selfHelpSale (.directSale civilFreeSale))).established ∧
    (review.preserves (.selfHelpSale (.directSale civilFreeSaleCanDeposit))).established false ∧
    (review.preserves (.selfHelpSale (.auction civilAuction))).established ∧
    (review.preserves (.selfHelpSale (.auction auctionMissingPublication))).established false := by decide

theorem civil_right_stays_bound_to_the_claim_default_and_legal_basis :
    (review.preserves (.extraExpense foreignCosts)).established false ∧
    (noDefault.preserves (.extraExpense expenses)).established false ∧
    !((openDefault.preserves (.extraExpense expenses)).established ||
      (openDefault.preserves (.extraExpense expenses)).established false) ∧
    (privateTrade.preserves (.extraExpense expenses)).established false ∧
    (review.preserves (.other other)).established ∧
    (review.preserves (.other subsequent)).established false ∧
    !((review.preserves (.other unspecified)).established ||
      (review.preserves (.other unspecified)).established false) := by decide

private def row (id description : String) (p : CivilPower) (r : Review := review) : BGB.PackageCase :=
  let check := r.sale.assessment
  ⟨"hgb-buyer-default-civil-remedies-" ++ id,description,[
    check.finding preservationSource [preservationSource]
      "Die nach dem BGB geprüfte Befugnis des Verkäufers bleibt bei Annahmeverzug unberührt" (r.preserves p)],
    check.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "expense-preserved-without-hgb-sale" "Der Verkäufer verlangt notwendige zusätzliche Aufbewahrungskosten; ein Selbsthilfeverkauf nach § 373 HGB scheidet mangels Androhung aus." (.extraExpense expenses),
  row "ordinary-costs" "Die geltend gemachten Lagerkosten wären ohnehin angefallen." (.extraExpense normalCosts),
  row "expense-evidence-open" "Ob die geltend gemachte Aufbewahrung notwendige Mehrkosten verursachte, lässt sich noch nicht beurteilen." (.extraExpense openCosts),
  row "foreign-expense" "Die Kostenprüfung betrifft einen anderen Kauf." (.extraExpense foreignCosts),
  row "buyer-not-in-default" "Der Käufer ist zum maßgeblichen Zeitpunkt nicht im Annahmeverzug." (.extraExpense expenses) noDefault,
  row "buyer-default-open" "Ob sich der Käufer zum maßgeblichen Zeitpunkt im Annahmeverzug befand, ist ungeklärt." (.extraExpense expenses) openDefault,
  row "outside-commercial-sale" "Das Geschäft gehört für keine Partei zum Betrieb eines Handelsgewerbes." (.extraExpense expenses) privateTrade,
  row "deposit-preserved" "Der Verkäufer hinterlegt die geschuldeten Wertpapiere bei der dazu bestimmten öffentlichen Stelle." (.deposit depositFacts) securitySale,
  row "unqualified-deposit-office" "Die Stelle, bei der der Verkäufer die Wertpapiere hinterlegt, ist dafür nicht bestimmt." (.deposit unqualifiedOffice) securitySale,
  row "civil-sale-preserved" "Der Verkäufer kann die nicht hinterlegungsfähige Ware zum Marktpreis nach dem BGB freihändig verkaufen lassen." (.selfHelpSale (.directSale civilFreeSale)),
  row "civil-sale-deposit-possible" "Für die nach dem BGB prüfbare Selbsthilfeveräußerung steht die Hinterlegungsfähigkeit der Sache fest." (.selfHelpSale (.directSale civilFreeSaleCanDeposit)),
  row "civil-auction-preserved" "Die nicht hinterlegungsfähige Ware kann nach Androhung, öffentlicher Bekanntmachung und richtiger Versteigererbestellung versteigert werden." (.selfHelpSale (.auction civilAuction)),
  row "civil-auction-no-publication" "Die nach dem BGB notwendige öffentliche Bekanntmachung fehlt." (.selfHelpSale (.auction auctionMissingPublication)),
  row "other-civil-power" "Die fallbezogen geprüfte Haftungserleichterung des § 300 Abs. 1 BGB bleibt bestehen." (.other other),
  row "missing-civil-basis" "Die Rechtsgrundlage der geltend gemachten bürgerlichrechtlichen Befugnis fehlt." (.other unspecified),
  row "civil-power-at-other-time" "Die Prüfung der bürgerlichrechtlichen Befugnis bezieht sich auf einen früheren Zeitpunkt." (.other subsequent)
]

end Examples

def package : BGB.Package :=
  ⟨"buyer-default-civil-remedies","Bürgerlichrechtliche Befugnisse bei Annahmeverzug nach § 374 HGB",Examples.cases⟩

end GermanLegalLean.HGB.BuyerDefaultCivilRemedies
