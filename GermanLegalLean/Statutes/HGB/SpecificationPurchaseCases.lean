import GermanLegalLean.Statutes.HGB.SpecificationPurchase

namespace GermanLegalLean.HGB.SpecificationPurchase
namespace Examples

def sale := CommercialSale.baseline

def review : Review :=
  ⟨sale,.form,.yes,.yes,.occurred ⟨date("2026-03-01"),0⟩,none,
    .warning (.occurred ⟨date("2026-03-02"),0⟩) .yes,.yes⟩

def dimensions : Review := {review with reservation := .dimension}
def similar : Review := {review with reservation := .similarAttribute}
def election : Review := {review with reservation := .alternativePerformance}
def noReservation : Review := {review with reservedToBuyer := .no}
def reservationOpen : Review := {review with reservation := .unresolved}
def immovable : Review := {review with movableThing := .no}
def manufactured : Review := {review with sale := {sale with subject := .movablesToBeMade}}
def privateDeal : Review :=
  {review with sale := {sale with sellerBusiness := ⟨.no,.no,.no⟩, buyerBusiness := ⟨.no,.no,.no⟩}}
def unilateral : Review := {review with sale := {sale with buyerBusiness := ⟨.no,.no,.no⟩}}
def dueLater : Review := {review with due := .occurred ⟨date("2027-01-01"),0⟩}
def earlyWarning : Review :=
  {review with defaultTrigger := .warning (.occurred ⟨date("2026-02-28"),0⟩) .yes}
def noFault : Review := {review with buyerResponsibleForDelay := .no}
def exception : Review := {review with defaultTrigger := .withoutWarning .yes}
def defaultOpen : Review := {review with defaultTrigger := .unresolved}

def buyerSelection : Determination :=
  ⟨sale.id,sale.buyer,sale.seller,"Ausführung B",.yes,.yes,.occurred ⟨date("2026-03-14"),0⟩⟩
def timelyBuyer : Review := {review with buyerDetermination := some buyerSelection}
def buyerAlreadySelected : Review := {review with buyerDetermination := some {buyerSelection with received := .occurred ⟨date("2026-03-04"),0⟩}}
def lateBuyer : Review := {review with buyerDetermination := some {buyerSelection with received := .occurred ⟨date("2026-03-18"),0⟩}}
def selectionOpen : Review := {review with buyerDetermination := some {buyerSelection with received := .unknown}}
def selectionOther : Review := {review with buyerDetermination := some {buyerSelection with contract := "Kauf B"}}

def remediable : RemedyPreparation :=
  ⟨.occurred ⟨date("2026-03-04"),0⟩,.occurred ⟨date("2026-03-16"),0⟩,.yes,.yes,.no⟩
def noCure : RemedyPreparation := ⟨.absent,.absent,.no,.no,.no⟩
def cureException : RemedyPreparation := {noCure with deadlineException := .yes}
def cureExceptionOpen : RemedyPreparation := {noCure with deadlineException := .unknown}
def cureTooSoon : RemedyPreparation :=
  {remediable with demandedAt := .occurred ⟨date("2026-02-27"),0⟩}

def substitute : SellerSubstitution :=
  ⟨⟨sale.id,sale.seller,sale.buyer,"Ausführung A",.yes,.yes,.occurred ⟨date("2026-03-08"),0⟩⟩,
    .occurred ⟨date("2026-03-05"),0⟩,.yes,.yes,.yes,.occurred ⟨date("2026-03-17"),0⟩⟩
def separateDeadline : SellerSubstitution := {substitute with noticeIncludesDeadline := .no}
def shortDeadline : SellerSubstitution := {substitute with alternatePeriodReasonable := .no}
def wrongRecipient : SellerSubstitution :=
  {substitute with selection := {substitute.selection with toParty := "Anderer Empfänger"}}
def relevantSelectionOpen : SellerSubstitution :=
  {substitute with selection := {substitute.selection with appliesToReservedAttribute := .unknown}}
def deadlinePending : SellerSubstitution :=
  {substitute with alternateDeadline := .occurred ⟨date("2027-01-01"),0⟩}

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem buyer_duty_only_for_reserved_variants_of_movable_goods :
    review.buyerDuty.established ∧ dimensions.buyerDuty.established ∧ similar.buyerDuty.established ∧
    manufactured.buyerDuty.established ∧ unilateral.buyerDuty.established ∧
    election.buyerDuty.established false ∧ noReservation.buyerDuty.established false ∧
    privateDeal.buyerDuty.established false ∧ immovable.buyerDuty.established false ∧
    !(reservationOpen.buyerDuty.established || reservationOpen.buyerDuty.established false) := by decide

theorem buyer_default_requires_due_unfulfilled_and_responsible_delay :
    review.maySubstitute.established ∧ exception.maySubstitute.established ∧
    dueLater.maySubstitute.established false ∧ earlyWarning.maySubstitute.established false ∧
    noFault.maySubstitute.established false ∧ buyerAlreadySelected.maySubstitute.established false ∧
    !(defaultOpen.maySubstitute.established || defaultOpen.maySubstitute.established false) := by decide

theorem damages_and_withdrawal_require_their_own_bgb_prerequisites :
    review.maySubstitute.established ∧ (review.mayClaimDamages noCure .yes .yes).established false ∧
    (review.mayClaimDamages remediable .yes .yes).established ∧ (review.mayClaimDamages remediable .no .yes).established false ∧
    (review.mayClaimDamages cureException .yes .yes).established ∧
    (review.mayWithdraw remediable .yes).established ∧ (review.mayWithdraw remediable .no).established false ∧
    (review.mayWithdraw cureTooSoon .yes).established false ∧
    !((review.mayWithdraw cureExceptionOpen .yes).established ||
      (review.mayWithdraw cureExceptionOpen .yes).established false) := by decide

theorem seller_substitution_requires_a_concurrent_reasonable_notice :
    (substitute.noticeValid review).established ∧ (substitute.noticeValid buyerAlreadySelected).established false ∧
    (separateDeadline.noticeValid review).established false ∧ (shortDeadline.noticeValid review).established false ∧
    (wrongRecipient.noticeValid review).established false ∧
    !((relevantSelectionOpen.noticeValid review).established ||
      (relevantSelectionOpen.noticeValid review).established false) := by decide

theorem only_a_timely_proper_buyer_specification_displaces_the_sellers :
    (substitute.sellerSpecificationControls review).established ∧
    (substitute.sellerSpecificationControls timelyBuyer).established false ∧
    (substitute.sellerSpecificationControls lateBuyer).established ∧
    (substitute.sellerSpecificationControls selectionOther).established ∧
    (deadlinePending.sellerSpecificationControls review).established false ∧
    !((substitute.sellerSpecificationControls selectionOpen).established ||
      (substitute.sellerSpecificationControls selectionOpen).established false) := by decide

private def row (id description : String) (r : Review := review) (s : SellerSubstitution := substitute)
    (preparation : RemedyPreparation := remediable) (loss requirements : Evidence := .yes) : BGB.PackageCase :=
  let check := r.sale.assessment
  ⟨"hgb-specification-purchase-" ++ id,description,[
    check.finding dutySource [dutySource] "Der Käufer muss das vorbehaltene Merkmal bestimmen" r.buyerDuty,
    check.finding substituteSource [dutySource,substituteSource] "Der Verkäufer darf anstelle des säumigen Käufers bestimmen"
      r.maySubstitute,
    check.finding damagesSource [damagesSource] "Der Verkäufer kann Schadensersatz statt der Leistung verlangen"
      (r.mayClaimDamages preparation loss requirements),
    check.finding withdrawalSource [withdrawalSource] "Der Verkäufer kann nach § 323 BGB zurücktreten"
      (r.mayWithdraw preparation requirements),
    check.finding noticeSource [noticeSource] "Die mitgeteilte Ersatzbestimmung enthält eine angemessene Nachfrist"
      (s.noticeValid r),
    check.finding bindingSource [noticeSource,bindingSource] "Die Ersatzbestimmung des Verkäufers ist maßgebend"
      (s.sellerSpecificationControls r)],check.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "reserved-form" "Der Käufer bestimmt die Form der beweglichen Kaufsache.",
  row "reserved-dimension" "Das konkrete Maß der Ware innerhalb der Vereinbarung bleibt dem Käufer vorbehalten." dimensions,
  row "similar-attribute" "Der Käufer darf die Farbe derselben Warenart aussuchen." similar,
  row "alternative-performance" "Es besteht eine Wahlschuld zwischen verschiedenen Leistungen." election,
  row "no-reservation" "Dem Käufer ist keine nähere Bestimmung vorbehalten." noReservation,
  row "reservation-open" "Der Gegenstand des Bestimmungsvorbehalts bleibt offen." reservationOpen,
  row "immovable-subject" "Das bezeichnete Geschäft betrifft keine bewegliche Sache." immovable,
  row "manufactured" "Die Vertragspartner haben die Lieferung erst herzustellender beweglicher Sachen vereinbart." manufactured,
  row "not-a-commercial-sale" "Keine Partei handelt als Kaufmann für ihr Handelsgewerbe." privateDeal,
  row "one-commercial-party" "Der Kauf gehört nur für den Verkäufer zu seinem Handelsgewerbe." unilateral,
  row "not-yet-due" "Die vereinbarte Bestimmungspflicht ist am Stichtag noch nicht fällig." dueLater,
  row "premature-warning" "Die Mahnung ist vor Fälligkeit der Bestimmungspflicht zugegangen." earlyWarning,
  row "not-responsible" "Der Käufer hat seine Verzögerung nicht zu vertreten." noFault,
  row "warning-unnecessary" "Für diese fällige Pflicht ist eine Mahnung entbehrlich." exception,
  row "default-open" "Der Eintritt des Käuferverzugs ist ungeklärt." defaultOpen,
  row "buyer-specified-first" "Der Käufer spezifiziert bereits vor der Ersatzbestimmung des Verkäufers." buyerAlreadySelected,
  row "no-cure-period" "Eine Nachfrist und eine Ausnahme für die BGB-Rechte fehlen." (preparation := noCure),
  row "no-causal-loss" "Ein ersatzfähiger Schaden ist nicht eingetreten." (loss := .no),
  row "cure-exception" "Die für die BGB-Rechte einschlägige Nachfrist ist entbehrlich." (preparation := cureException),
  row "cure-exception-open" "Die Entbehrlichkeit der Nachfrist ist ungeklärt." (preparation := cureExceptionOpen),
  row "premature-cure-period" "Die für den Rücktritt oder Ersatz geltend gemachte Frist wurde vor Fälligkeit gesetzt."
    (preparation := cureTooSoon),
  row "separate-deadline" "Der Verkäufer teilt die Ersatzbestimmung und Frist getrennt mit." (s := separateDeadline),
  row "unreasonable-deadline" "Die mitgeteilte Frist lässt dem Käufer keine angemessene Zeit." (s := shortDeadline),
  row "misaddressed-notice" "Die Ersatzbestimmung erreicht einen anderen Empfänger." (s := wrongRecipient),
  row "replacement-scope-open" "Der Bezug der Ersatzbestimmung zum vorbehaltenen Merkmal ist ungeklärt."
    (s := relevantSelectionOpen),
  row "buyer-in-time" "Der Käufer teilt innerhalb der eingeräumten Frist eine andere rechtmäßige Bestimmung mit." timelyBuyer,
  row "late-buyer" "Die Erklärung des Käufers geht dem Verkäufer erst nach Fristablauf zu." lateBuyer,
  row "other-purchase" "Die Erklärung des Käufers betrifft einen anderen Kauf." selectionOther,
  row "buyer-selection-open" "Der rechtzeitige Zugang der Käuferbestimmung ist ungeklärt." selectionOpen,
  row "deadline-pending" "Die eingeräumte Frist ist am Stichtag noch offen." (s := deadlinePending)
]

end Examples

def package : BGB.Package :=
  ⟨"specification-purchase","Bestimmungspflicht, Verkäuferrechte und Ersatzbestimmung nach § 375 HGB",Examples.cases⟩

end GermanLegalLean.HGB.SpecificationPurchase
