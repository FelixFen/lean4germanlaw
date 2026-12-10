import GermanLegalLean.Statutes.HGB.SelfHelpSale

namespace GermanLegalLean.HGB.SelfHelpSale
namespace Examples

open BGB.AvoidanceGrounds (Moment Observation)

def sale := CommercialSale.baseline
def item := "Warenposten K3"
def atSale : Moment := ⟨date("2026-03-20"),36000⟩
def atWarning : Moment := ⟨date("2026-03-12"),36000⟩
def atAuctionNotice : Moment := ⟨date("2026-03-17"),36000⟩
def atAfterNotice : Moment := ⟨date("2026-03-20"),37000⟩
def prior : AuctionNotice :=
  ⟨.occurred atAuctionNotice,.onsite "Halle 5" .yes .yes,.yes,.yes,.no,.no,.yes⟩
def post : SaleNotice := ⟨.occurred atAfterNotice,.yes,.no,.yes⟩
def procedure : Procedure :=
  ⟨.publicAuction .yes,atSale,.occurred atWarning,.no,.no,.no,prior,post,.yes⟩
def review : Review := ⟨sale,item,.assessed .yes,procedure,.yes,.no,.no,.no⟩
def warehouse : Deposit := ⟨sale,item,.assessed .yes,.publicWarehouse .yes,.occurred atSale⟩
def safeKeeping : Deposit := { warehouse with location := .otherSafePlace .yes }
def unsafeKeeping : Deposit := { warehouse with location := .otherSafePlace .no }
def unknownKeeping : Deposit := { warehouse with location := .otherSafePlace .unknown }
def storeWithoutDefault : Deposit := { warehouse with buyerDefault := .assessed .no }
def privateProcedure : Procedure := { procedure with method := .privateSale .yes (.authorisedBroker .yes) .yes }
def privateReview : Review := { review with procedure := privateProcedure }
def noMarket : Review := { review with procedure := { privateProcedure with method := .privateSale .no (.authorisedBroker .yes) .yes } }
def wrongPrice : Review := { review with procedure := { privateProcedure with method := .privateSale .yes (.authorisedBroker .yes) .no } }
def unqualifiedBroker : Review := { review with procedure := { privateProcedure with method := .privateSale .yes (.authorisedBroker .no) .yes } }
def approvedAuctioneer : Review := { review with procedure := { privateProcedure with method := .privateSale .yes (.auctioneer .yes) .yes } }
def defaultMissing : Review := { review with buyerDefault := .assessed .no }
def defaultOpen : Review := { review with buyerDefault := .assessed .unknown }
def withoutWarning : Procedure := { procedure with threatenedAt := .absent }
def nonWarning : Review := { review with procedure := withoutWarning }
def urgentProcedure : Procedure := { withoutWarning with perishable := .yes, dangerInDelay := .yes }
def urgent : Review := { review with procedure := urgentProcedure }
def justPerishable : Review := { review with procedure := { urgentProcedure with dangerInDelay := .no } }
def warningImpractical : Review := { review with procedure := { withoutWarning with threatImpracticable := .yes } }
def warningOtherRecipient : Review := { review with procedure := { procedure with warningCoversThisSaleAndRecipient := .no } }
def warningAfterSale : Review := { review with procedure := { procedure with threatenedAt := .occurred atAfterNotice } }
def approvedOnly : Review := { review with completed := .no }
def virtualNotice : AuctionNotice :=
  { prior with mode := .virtual "Online-Zugang" .yes .yes, venueMatches := .no, accessMatches := .yes }
def virtualReview : Review := { review with procedure := { procedure with beforeAuction := virtualNotice } }
def hybridNotice : AuctionNotice :=
  { prior with mode := .hybrid "Halle 5" "Online-Zugang" .yes .yes, accessMatches := .yes }
def hybridReview : Review := { review with procedure := { procedure with beforeAuction := hybridNotice } }
def noAccessNotice : AuctionNotice := { hybridNotice with accessMatches := .no }
def noAccess : Review := { review with procedure := { procedure with beforeAuction := noAccessNotice }, priorOmissionCausedDamage := .yes }
def noPlaceNotice : AuctionNotice := { hybridNotice with venueMatches := .no }
def noPlace : Review := { review with procedure := { procedure with beforeAuction := noPlaceNotice } }
def noTimeNotice : AuctionNotice := { prior with timeMatches := .no }
def noTime : Review := { review with procedure := { procedure with beforeAuction := noTimeNotice } }
def priorImpossible : AuctionNotice := { prior with givenAt := .absent, impracticable := .yes }
def impossiblePrior : Review := { review with procedure := { procedure with beforeAuction := priorImpossible }, priorOmissionCausedDamage := .yes }
def absentPostNotice : SaleNotice := { post with givenAt := .absent }
def postMissing : Review := { review with procedure := { procedure with afterSale := absentPostNotice } }
def overdueNoLostValue : Review := { postMissing with completionNoticeOverdue := .yes }
def damage : Review := { overdueNoLostValue with completionOmissionCausedDamage := .yes }
def privateDamage : Review := { damage with procedure := { privateProcedure with afterSale := absentPostNotice } }
def postExcusedNotice : SaleNotice := { absentPostNotice with impracticable := .yes }
def postExcused : Review := { damage with procedure := { procedure with afterSale := postExcusedNotice } }
def upcoming : Review := { damage with completionNoticeOverdue := .no }
def pastVersion : Review := { review with procedure := { procedure with saleAt := ⟨date("2024-12-20"),36000⟩ } }
def earlyPost : SaleNotice := { post with givenAt := .occurred atAuctionNotice }
def noticeBeforeSale : Review := { damage with procedure := { procedure with afterSale := earlyPost } }

set_option maxHeartbeats 600000

theorem deposit_requires_buyer_default_and_qualifying_storage :
    warehouse.atBuyersRiskAndExpense.established ∧ safeKeeping.atBuyersRiskAndExpense.established ∧
    unsafeKeeping.atBuyersRiskAndExpense.established false ∧ storeWithoutDefault.atBuyersRiskAndExpense.established false ∧
    !(unknownKeeping.atBuyersRiskAndExpense.established || unknownKeeping.atBuyersRiskAndExpense.established false) := by decide

theorem auction_requires_qualified_sale_and_prior_warning_or_exception :
    review.publicAuctionPermitted.established ∧ nonWarning.publicAuctionPermitted.established false ∧
    warningOtherRecipient.publicAuctionPermitted.established false ∧ warningAfterSale.publicAuctionPermitted.established false ∧
    urgent.publicAuctionPermitted.established ∧ warningImpractical.publicAuctionPermitted.established ∧
    justPerishable.publicAuctionPermitted.established false := by decide

theorem private_route_requires_market_price_and_qualified_intermediary :
    privateReview.privateSalePermitted.established ∧ approvedAuctioneer.privateSalePermitted.established ∧
    noMarket.privateSalePermitted.established false ∧ wrongPrice.privateSalePermitted.established false ∧
    unqualifiedBroker.privateSalePermitted.established false := by decide

theorem completed_authorised_sale_goes_to_buyer_account_and_auction_admits_both_bidders :
    review.buyersAccount.established ∧ approvedOnly.buyersAccount.established false ∧ privateReview.buyersAccount.established ∧
    review.partiesMayBid.established ∧ privateReview.partiesMayBid.established false ∧
    defaultMissing.buyersAccount.established false := by decide

theorem auction_notice_requires_time_and_mode_specific_details :
    review.procedure.priorNoticeGiven.established ∧ virtualReview.procedure.priorNoticeGiven.established ∧
    hybridReview.procedure.priorNoticeGiven.established ∧ noAccess.procedure.priorNoticeGiven.established false ∧
    noPlace.procedure.priorNoticeGiven.established false ∧ noTime.procedure.priorNoticeGiven.established false ∧
    privateReview.auctionInformationRequired.established false ∧ pastVersion.auctionInformationRequired.established false := by decide

theorem timely_notification_and_causal_loss_are_separate_from_sale_authority :
    damage.publicAuctionPermitted.established ∧ (review.procedure.completionNoticeGiven sale.assessment).established ∧
    (noticeBeforeSale.procedure.completionNoticeGiven sale.assessment).established false ∧
    damage.damagesFromNoticeOmission.established ∧ privateDamage.damagesFromNoticeOmission.established ∧
    noAccess.damagesFromNoticeOmission.established ∧ overdueNoLostValue.damagesFromNoticeOmission.established false ∧
    upcoming.damagesFromNoticeOmission.established false := by decide

theorem impracticability_of_notice_is_checked_separately_from_sale_threat :
    impossiblePrior.noticeMayBeOmitted.established ∧ impossiblePrior.damagesFromNoticeOmission.established false ∧
    postExcused.noticeMayBeOmitted.established ∧ postExcused.damagesFromNoticeOmission.established false ∧
    warningImpractical.noticeMayBeOmitted.established false ∧ urgent.auctionInformationRequired.established := by decide

private def row (id description : String) (r : Review := review) (storage : Deposit := warehouse) : BGB.PackageCase :=
  let check := r.sale.assessment
  ⟨"hgb-commercial-self-help-sale-" ++ id,description,[
    check.finding depositSource [depositSource]
      "Die Hinterlegung erfolgt auf Gefahr und Kosten des Käufers" storage.atBuyersRiskAndExpense,
    check.finding auctionSource [auctionSource] "Die öffentliche Versteigerung ist zulässig" r.publicAuctionPermitted,
    check.finding privateSource [privateSource] "Der freihändige Verkauf ist zulässig" r.privateSalePermitted,
    check.finding dangerSource [dangerSource] "Verderbsgefahr in Verbindung mit Gefahr im Verzug lässt die Androhung entfallen"
      (.all [r.scope dangerSource, r.procedure.urgentWarningException]),
    check.finding impracticalWarningSource [impracticalWarningSource] "Die Untunlichkeit lässt die Androhung entfallen"
      (.all [r.scope impracticalWarningSource, r.procedure.impracticalWarningException]),
    check.finding accountSource [accountSource] "Der vollzogene Selbsthilfeverkauf erfolgt auf Rechnung des säumigen Käufers"
      r.buyersAccount,
    check.finding biddingSource [biddingSource] "Verkäufer und Käufer dürfen bei der öffentlichen Versteigerung mitbieten"
      r.partiesMayBid,
    check.finding priorNoticeSource [priorNoticeSource] "Die erforderlichen Versteigerungsinformationen wurden dem Käufer vorher mitgeteilt"
      (.all [r.auctionInformationRequired, r.procedure.priorNoticeGiven]),
    check.finding completionNoticeSource [completionNoticeSource] "Der Käufer wurde nach dem Verkauf unverzüglich benachrichtigt"
      (.all [r.completionInformationRequired,r.procedure.completionNoticeGiven check]),
    check.finding damageSource [damageSource] "Der Verkäufer schuldet Ersatz des durch eine unterlassene Nachricht verursachten Schadens"
      r.damagesFromNoticeOmission,
    check.finding impracticalNoticeSource [impracticalNoticeSource] "Wenigstens eine Benachrichtigung darf wegen Untunlichkeit unterbleiben"
      r.noticeMayBeOmitted],check.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "warehouse" "Eine öffentliche Lagerstelle nimmt während des Annahmeverzugs den Warenposten zur Hinterlegung an.",
  row "safe-storage" "Die Ware wird außerhalb eines öffentlichen Lagerhauses sicher hinterlegt." (storage := safeKeeping),
  row "unsafe-storage" "Die Aufbewahrung außerhalb des öffentlichen Lagerhauses ist für die konkrete Ware unsicher." (storage := unsafeKeeping),
  row "storage-safety-open" "Ob sich der Ort zur sicheren Hinterlegung eignet, ist noch ungeklärt." (storage := unknownKeeping),
  row "no-default-at-storage" "Bei der Hinterlegung ist der Käufer mit der Annahme noch nicht im Verzug." (storage := storeWithoutDefault),
  row "regular-auction" "Nach rechtzeitiger Androhung und vollständiger Vorabinformation wird öffentlich versteigert.",
  row "regular-private-sale" "Ein ermächtigter Handelsmakler verkauft zum laufenden Marktpreis." privateReview,
  row "private-sale-no-market" "Ein freihändiger Verkauf soll ohne Börsen- oder Marktpreis stattfinden." noMarket,
  row "private-sale-wrong-price" "Ein Handelsmakler verkauft die Ware zu einem anderen als dem laufenden Preis." wrongPrice,
  row "unqualified-broker" "Der eingesetzte Handelsmakler besitzt keine erforderliche öffentliche Ermächtigung." unqualifiedBroker,
  row "private-sale-auctioneer" "Eine zur öffentlichen Versteigerung befugte Person verkauft die Ware freihändig zum laufenden Preis." approvedAuctioneer,
  row "no-default-at-sale" "Beim Verkauf befindet sich der Käufer nicht im Annahmeverzug." defaultMissing,
  row "default-open-at-sale" "Ob Annahmeverzug im Verkaufszeitpunkt vorlag, bleibt ungeklärt." defaultOpen,
  row "no-threat" "Der nach Lage der Sache zumutbare Verkauf wird nicht vorher angedroht." nonWarning,
  row "perishability-and-danger" "Der weitere Aufschub der Versteigerung gefährdet die verderbliche Ware." urgent,
  row "perishability-alone" "Die Ware ist verderblich, aber ein Aufschub verursacht keine Gefahr." justPerishable,
  row "threat-impracticable" "Die Verkaufsandrohung ist aus anderen Gründen untunlich. Die Mitteilungspflichten sind gesondert prüfbar." warningImpractical,
  row "threat-other-recipient" "Die Androhung wurde einer anderen Person mitgeteilt." warningOtherRecipient,
  row "threat-too-late" "Die Androhung erfolgt erst nach dem Verkaufszeitpunkt." warningAfterSale,
  row "sale-not-completed" "Die öffentliche Versteigerung wäre zulässig. Der Verkauf wurde noch nicht vollzogen." approvedOnly,
  row "virtual-auction" "Der Käufer erhält vor der virtuellen Versteigerung Zeit und Zugangsdaten." virtualReview,
  row "hybrid-auction" "Vor der hybriden Versteigerung erhält der Käufer Zeit, Ort und Zugangsdaten." hybridReview,
  row "hybrid-access-missing" "Der Käufer erhält keine Zugangsdaten zur Hybridauktion. Hierdurch entsteht ihm ein Schaden." noAccess,
  row "hybrid-place-missing" "Die Vorabnachricht für die Hybridauktion enthält keinen oder den falschen Ort." noPlace,
  row "auction-time-missing" "Aus der Vorabnachricht ergibt sich keine zutreffende Zeitangabe." noTime,
  row "prior-notice-impracticable" "Die sonst erforderliche vorherige Mitteilung wäre untunlich gewesen." impossiblePrior,
  row "completion-no-damage" "Der Verkäufer lässt die gebotene nachträgliche Nachricht aus. Ein daraus folgender Schaden fehlt." overdueNoLostValue,
  row "completion-damage" "Der Verkäufer benachrichtigt den Käufer nicht unverzüglich. Die Unterlassung verursacht einen Schaden." damage,
  row "private-sale-notice-damage" "Auch beim freihändigen Verkauf verursacht die fehlende Nachricht einen Schaden." privateDamage,
  row "completion-notice-impracticable" "Die nachträgliche Benachrichtigung ist untunlich." postExcused,
  row "completion-not-yet-overdue" "Unmittelbar nach Versteigerung ist die Zeit zur unverzüglichen Nachricht noch nicht verstrichen." upcoming,
  row "completion-notice-before-event" "Die Abschlusserklärung wurde vor dem Verkaufsereignis übermittelt." noticeBeforeSale
]

end Examples

def package : BGB.Package :=
  ⟨"commercial-self-help-sale","Hinterlegung und Selbsthilfeverkauf bei Annahmeverzug nach § 373 HGB",Examples.cases⟩

end GermanLegalLean.HGB.SelfHelpSale
