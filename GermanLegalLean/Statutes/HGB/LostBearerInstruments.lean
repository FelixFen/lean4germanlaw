import GermanLegalLean.Statutes.HGB.CommercialTransaction

namespace GermanLegalLean.HGB.LostBearerInstruments

open BGB.AvoidanceGrounds (Moment Observation)

abbrev noticeSource := "hgb.367.1.1.published-loss-excludes-banking-acquirer-good-faith"
abbrev paperSource := "hgb.367.1.2.paper-gazette-before-2007"
abbrev equivalentSource := "hgb.367.1.3.blank-endorsed-instruments"
abbrev excusedSource := "hgb.367.2.1.excused-unawareness-of-publication"
abbrev couponSource := "hgb.367.3.1.coupon-due-by-next-redemption-date"
abbrev demandSource := "hgb.367.3.1.non-interest-bearing-instrument-payable-on-demand"
abbrev noteSource := "hgb.367.3.1.banknotes-excluded"

inductive Instrument where
  | bearer | orderBond | registeredShare | interimCertificate
  | interestCoupon | annuityCoupon | dividendCoupon
  | nonInterestBearingPayableOnDemand | banknote | other | unresolved
  deriving BEq, Repr

inductive Transaction where
  | alienation | pledge | other | unresolved
  deriving Repr

inductive Medium where
  | bundesanzeiger | paperBundesanzeiger | other | unresolved
  deriving Repr

structure Publication where
  instrument : String
  lossAnnounced : Evidence
  issued : Observation
  medium : Medium
  deriving Repr

structure Review where
  deal : CommercialTransaction.Deal
  acquirer : CommercialTransaction.Party
  security : String
  instrument : Instrument
  transaction : Transaction
  bankOrMoneyChanger : Evidence
  involuntaryLoss : Evidence
  blankEndorsed : Evidence
  couponDueByNextRedemption : Evidence
  publication : Publication
  specialCircumstancesPreventedKnowledge : Evidence
  grosslyNegligentUnawareness : Evidence
  deriving Repr

def Review.equivalentToBearerPaper (r : Review) : Guard :=
  match r.instrument with
  | .orderBond | .registeredShare | .interimCertificate =>
    .fact "Das konkret bezeichnete Papier ist mit einem Blankoindossament versehen" r.blankEndorsed [equivalentSource]
  | .unresolved => .fact "Die Art des Wertpapiers ist festgestellt" .unknown [equivalentSource]
  | _ => .bottom

def Review.couponExcluded (r : Review) : Guard :=
  match r.instrument with
  | .interestCoupon | .annuityCoupon | .dividendCoupon =>
    .fact "Der Schein wird spätestens am nächsten Einlösungstermin nach dem Geschäft fällig"
      r.couponDueByNextRedemption [couponSource]
  | .unresolved => .fact "Die Art des Wertpapiers ist festgestellt" .unknown [couponSource]
  | _ => .bottom

def Review.matchesKind (r : Review) (expected : Instrument) (source : String) : Guard :=
  match r.instrument with
  | .unresolved => .fact "Die Art des Wertpapiers ist festgestellt" .unknown [source]
  | kind => .check "Das konkret bezeichnete Papier hat die geprüfte Art" (kind == expected)

def Review.bearerOrEquivalent (r : Review) : Guard := .any [
  r.equivalentToBearerPaper,
  match r.instrument with
  | .bearer | .interestCoupon | .annuityCoupon | .dividendCoupon
  | .nonInterestBearingPayableOnDemand | .banknote => .top
  | .unresolved => .fact "Die Art des Wertpapiers ist festgestellt" .unknown [noticeSource]
  | _ => .bottom]

def digitalBoundary : Moment := ⟨date("2007-01-01"),0⟩

def Publication.inHistoricalPeriod (p : Publication) : Guard :=
  match p.issued.when? with
  | some issuedAt => .check "Die Veröffentlichung erfolgte vor dem 1. Januar 2007" (!digitalBoundary.noLaterThan issuedAt)
  | none => .fact "Zeitpunkt der Veröffentlichung ist festgestellt" .unknown [paperSource]

def Publication.statutoryMedium (p : Publication) : Guard :=
  match p.medium with
  | .paperBundesanzeiger => p.inHistoricalPeriod
  | .bundesanzeiger => .deny p.inHistoricalPeriod
  | .other => .bottom
  | .unresolved => .fact "Das Veröffentlichungsmedium ist festgestellt" .unknown [noticeSource,paperSource]

def Publication.coversTransaction (p : Publication) (d : CommercialTransaction.Deal) (security : String) : Guard := .all [
  .check "Die Bekanntmachung betrifft das bezeichnete Papier" (!security.isEmpty && p.instrument == security),
  .fact "Der Verlust dieses Papiers ist bekanntgemacht" p.lossAnnounced [noticeSource],
  p.issued.seen d.assessment.asOf "Zeitpunkt der Veröffentlichung" [noticeSource],
  p.statutoryMedium,
  match p.issued.when?, d.made.when? with
  | some published, some acquired => .all [
    .check "Die Bekanntmachung liegt zur Zeit der Veräußerung oder Verpfändung bereits vor"
      (published.noLaterThan acquired),
    .check "Das Geschäft liegt spätestens im Kalenderjahr nach der Bekanntmachung"
      (decide (acquired.day.year.toInt ≤ published.day.year.toInt + 1))]
  | _, _ => .fact "Bekanntmachungs- und Erwerbszeitpunkt sind festgestellt" .unknown [noticeSource]]

def Review.base (r : Review) : Guard := .all [
  r.deal.partyIsMerchant r.acquirer noticeSource,
  (match r.transaction with
  | .alienation | .pledge => .top
  | .other => .bottom
  | .unresolved => .fact "Das Papier wurde veräußert oder verpfändet" .unknown [noticeSource]),
  .fact "Der erwerbende Kaufmann betreibt Bankier- oder Geldwechslergeschäfte" r.bankOrMoneyChanger [noticeSource],
  .fact "Das Papier ist dem Eigentümer durch Diebstahl, Verlust oder sonst abhanden gekommen"
    r.involuntaryLoss [noticeSource],
  r.bearerOrEquivalent,
  r.publication.coversTransaction r.deal r.security]

def Review.instrumentExcluded (r : Review) : Guard := .any [
  r.couponExcluded,
  r.matchesKind .nonInterestBearingPayableOnDemand demandSource,
  r.matchesKind .banknote noteSource]

def Review.unawarenessExcused (r : Review) : Guard := .all [
  r.base,
  .deny r.instrumentExcluded,
  .fact "Der Erwerber kannte die Veröffentlichung infolge besonderer Umstände nicht"
    r.specialCircumstancesPreventedKnowledge [excusedSource],
  .deny (.fact "Die Unkenntnis beruht auf grober Fahrlässigkeit" r.grosslyNegligentUnawareness [excusedSource])]

def Review.goodFaithExcludedByPublication (r : Review) : Guard := .all [
  r.base, .deny r.instrumentExcluded, .deny r.unawarenessExcused]

end GermanLegalLean.HGB.LostBearerInstruments
