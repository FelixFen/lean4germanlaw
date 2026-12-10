import GermanLegalLean.Statutes.HGB.LostBearerInstruments
import GermanLegalLean.Statutes.HGB.CommercialTransactionCases

namespace GermanLegalLean.HGB.LostBearerInstruments
namespace Examples

open BGB.AvoidanceGrounds (Moment Observation)

def acquisition : Moment := ⟨date("2026-03-10"),0⟩
def publishedPreviously : Moment := ⟨date("2025-01-03"),0⟩
def security := "Papier A17"

def base : Review :=
  ⟨CommercialTransaction.Examples.deal,CommercialTransaction.Examples.merchant,security,.bearer,.alienation,
    .yes,.yes,.no,.no,⟨security,.yes,.occurred publishedPreviously,.bundesanzeiger⟩,.no,.no⟩

def lateNotice : Review := { base with publication := { base.publication with issued := .occurred ⟨date("2026-03-11"),0⟩ } }
def expired : Review := { base with publication := { base.publication with issued := .occurred ⟨date("2024-12-31"),0⟩ } }
def wrongPaper : Review := { base with publication := { base.publication with instrument := "Papier B12" } }
def noticeOpen : Review := { base with publication := { base.publication with issued := .unknown } }
def nonBank : Review := { base with bankOrMoneyChanger := .no }
def noLoss : Review := { base with involuntaryLoss := .no }
def pledge : Review := { base with transaction := .pledge }
def historic : Review :=
  { base with deal := { base.deal with made := .occurred ⟨date("2007-12-31"),86399⟩ },
              publication := { base.publication with issued := .occurred ⟨date("2006-12-31"),0⟩,
                                                     medium := .paperBundesanzeiger } }
def historicWrongMedium : Review := { historic with publication := { historic.publication with medium := .bundesanzeiger } }
def paperToday : Review := { base with publication := { base.publication with medium := .paperBundesanzeiger } }
def registeredShare : Review := { base with instrument := .registeredShare, blankEndorsed := .yes }
def orderBond : Review := { registeredShare with instrument := .orderBond }
def interimCertificate : Review := { registeredShare with instrument := .interimCertificate }
def namedEndorsement : Review := { orderBond with blankEndorsed := .no }
def endorsementOpen : Review := { orderBond with blankEndorsed := .unknown }
def excused : Review := { base with specialCircumstancesPreventedKnowledge := .yes }
def grosslyNegligent : Review := { excused with grosslyNegligentUnawareness := .yes }
def excuseOpen : Review := { excused with grosslyNegligentUnawareness := .disputed }
def interestDue : Review := { base with instrument := .interestCoupon, couponDueByNextRedemption := .yes }
def annuityDue : Review := { interestDue with instrument := .annuityCoupon }
def dividendLater : Review := { base with instrument := .dividendCoupon }
def couponOpen : Review := { dividendLater with couponDueByNextRedemption := .unknown }
def bearerOnDemand : Review := { base with instrument := .nonInterestBearingPayableOnDemand }
def banknote : Review := { base with instrument := .banknote }
def kindOpen : Review := { base with instrument := .unresolved }

set_option maxHeartbeats 800000

theorem publication_must_concern_the_lost_instrument_and_precede_acquisition_in_time :
    base.goodFaithExcludedByPublication.established ∧ pledge.goodFaithExcludedByPublication.established ∧
    lateNotice.goodFaithExcludedByPublication.established false ∧ expired.goodFaithExcludedByPublication.established false ∧
    nonBank.goodFaithExcludedByPublication.established false ∧ noLoss.goodFaithExcludedByPublication.established false ∧
    wrongPaper.goodFaithExcludedByPublication.established false ∧
    !(noticeOpen.goodFaithExcludedByPublication.established || noticeOpen.goodFaithExcludedByPublication.established false) := by decide

theorem paper_gazette_route_is_historical_and_uses_the_end_of_the_publication_year :
    historic.publication.inHistoricalPeriod.established ∧ historic.goodFaithExcludedByPublication.established ∧
    historicWrongMedium.goodFaithExcludedByPublication.established false ∧
    base.publication.inHistoricalPeriod.established false ∧ paperToday.goodFaithExcludedByPublication.established false ∧
    !(noticeOpen.publication.inHistoricalPeriod.established || noticeOpen.publication.inHistoricalPeriod.established false) := by decide

theorem equivalent_papers_need_blank_endorsement :
    registeredShare.equivalentToBearerPaper.established ∧ orderBond.equivalentToBearerPaper.established ∧
    interimCertificate.equivalentToBearerPaper.established ∧ namedEndorsement.goodFaithExcludedByPublication.established false ∧
    !(endorsementOpen.equivalentToBearerPaper.established || endorsementOpen.equivalentToBearerPaper.established false) := by decide

theorem special_circumstances_excuse_ignorance_only_without_gross_negligence :
    excused.unawarenessExcused.established ∧ excused.goodFaithExcludedByPublication.established false ∧
    grosslyNegligent.unawarenessExcused.established false ∧ grosslyNegligent.goodFaithExcludedByPublication.established ∧
    !(excuseOpen.unawarenessExcused.established || excuseOpen.unawarenessExcused.established false) := by decide

theorem coupon_maturity_and_instrument_kind_define_the_exclusions :
    interestDue.couponExcluded.established ∧ annuityDue.couponExcluded.established ∧
    interestDue.goodFaithExcludedByPublication.established false ∧ dividendLater.goodFaithExcludedByPublication.established ∧
    bearerOnDemand.instrumentExcluded.established ∧ bearerOnDemand.goodFaithExcludedByPublication.established false ∧
    banknote.instrumentExcluded.established ∧ banknote.goodFaithExcludedByPublication.established false ∧
    !(couponOpen.couponExcluded.established || couponOpen.couponExcluded.established false) ∧
    !(kindOpen.instrumentExcluded.established || kindOpen.instrumentExcluded.established false) := by decide

private def row (id details : String) (r : Review) : BGB.PackageCase :=
  let check := r.deal.assessment
  ⟨"hgb-lost-bearer-instruments-" ++ id, details, [
    check.finding noticeSource [noticeSource] "Die Verlustbekanntmachung schließt den guten Glauben des Erwerbers aus"
      r.goodFaithExcludedByPublication,
    check.finding paperSource [paperSource] "Für die Bekanntmachung ist der Bundesanzeiger in Papierform maßgeblich"
      r.publication.inHistoricalPeriod,
    check.finding equivalentSource [equivalentSource] "Das mit Blankoindossament versehene Papier steht einem Inhaberpapier gleich"
      r.equivalentToBearerPaper,
    check.finding excusedSource [excusedSource] "Besondere Umstände entschuldigen die Unkenntnis der Bekanntmachung"
      r.unawarenessExcused,
    check.finding couponSource [couponSource] "Der Schein ist wegen Fälligkeit bis zum nächsten Einlösungstermin ausgenommen"
      r.couponExcluded,
    check.finding demandSource [demandSource] "Das unverzinsliche, auf Sicht zahlbare Inhaberpapier ist ausgenommen"
      (r.matchesKind .nonInterestBearingPayableOnDemand demandSource),
    check.finding noteSource [noteSource] "Banknoten sind ausgenommen" (r.matchesKind .banknote noteSource)
    ], check.asOf.tick?, [], []⟩

def cases : List BGB.PackageCase := [
  row "bank-sale" "Eine Bank kauft das abhandengekommene, rechtzeitig im Bundesanzeiger bezeichnete Papier." base,
  row "bank-pledge" "Eine Bank erhält das abhandengekommene Papier zur Verpfändung." pledge,
  row "late-notice" "Der Verlust wird erst nach dem Erwerb veröffentlicht." lateNotice,
  row "expired-notice" "Seit dem Ablauf des Bekanntmachungsjahres ist mehr als ein Jahr verstrichen." expired,
  row "wrong-paper" "Die Veröffentlichung bezeichnet ein anderes Papier." wrongPaper,
  row "notice-open" "Der Veröffentlichungszeitpunkt steht noch nicht fest." noticeOpen,
  row "no-banking-business" "Der Erwerber ist Kaufmann und betreibt weder Bankier- noch Geldwechslergeschäfte." nonBank,
  row "no-involuntary-loss" "Der Eigentümer hat das Papier freiwillig aus der Hand gegeben." noLoss,
  row "historic-paper-gazette" "Die Bekanntmachung erfolgte 2006 in der Papierausgabe. Der Erwerb liegt am letzten Tag des Folgejahres." historic,
  row "historic-wrong-medium" "Für die Bekanntmachung im Jahr 2006 ist lediglich das andere Medium belegt." historicWrongMedium,
  row "current-paper-medium" "Für das Jahr 2025 liegt allein ein Nachweis in Papierform vor." paperToday,
  row "blank-registered-share" "Die Namensaktie ist blankoindossiert." registeredShare,
  row "blank-order-bond" "Die an Order lautende Anleiheschuldverschreibung ist blankoindossiert." orderBond,
  row "blank-interim-certificate" "Der Zwischenschein ist blankoindossiert." interimCertificate,
  row "not-blank-endorsement" "Die an Order lautende Anleiheschuldverschreibung trägt kein Blankoindossament." namedEndorsement,
  row "endorsement-open" "Für die an Order lautende Anleiheschuldverschreibung ist das Blankoindossament nicht festgestellt." endorsementOpen,
  row "excused-unawareness" "Besondere Umstände hindern die Kenntnis. Grobe Fahrlässigkeit liegt nicht vor." excused,
  row "grossly-negligent-unawareness" "Die Unkenntnis beruht trotz besonderer Umstände auf grober Fahrlässigkeit." grosslyNegligent,
  row "excuse-open" "Grobe Fahrlässigkeit hinsichtlich der Unkenntnis ist streitig." excuseOpen,
  row "interest-coupon-next-date" "Der Zinsschein ist am nächsten Einlösungstermin fällig." interestDue,
  row "annuity-coupon-next-date" "Der Rentenschein wird spätestens am nächsten Einlösungstermin fällig." annuityDue,
  row "dividend-coupon-later" "Der Gewinnanteilschein wird erst nach dem nächsten Einlösungstermin fällig." dividendLater,
  row "coupon-maturity-open" "Der Fälligkeitszeitpunkt des Gewinnanteilscheins ist im Verhältnis zum nächsten Einlösungstermin ungeklärt." couponOpen,
  row "bearer-on-demand" "Das unverzinsliche Inhaberpapier ist auf Sicht zahlbar." bearerOnDemand,
  row "banknote" "Der Erwerb betrifft eine verlorene Banknote." banknote,
  row "instrument-kind-open" "Die rechtliche Art des konkret bezeichneten Papiers bleibt offen." kindOpen
]

end Examples

def package : BGB.Package := ⟨"lost-bearer-instruments", "Veröffentlichter Verlust von Inhaberpapieren nach § 367 HGB", Examples.cases⟩

end GermanLegalLean.HGB.LostBearerInstruments
