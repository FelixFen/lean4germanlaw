import GermanLegalLean.Statutes.HGB.CommercialSale

namespace GermanLegalLean.HGB.SpecificationPurchase

open BGB.AvoidanceGrounds (Moment Observation)

abbrev dutySource := "hgb.375.1.1.buyers-specification-duty"
abbrev substituteSource := "hgb.375.2.1.seller-substitute-specification"
abbrev damagesSource := "hgb.375.2.1.damages-instead-of-performance"
abbrev withdrawalSource := "hgb.375.2.1.withdrawal"
abbrev noticeSource := "hgb.375.2.2.notify-and-set-reasonable-period"
abbrev bindingSource := "hgb.375.2.3.seller-specification-after-deadline"

inductive Reservation where
  | form | dimension | similarAttribute | alternativePerformance | noReservation | unresolved
  deriving Repr

def Reservation.qualifies : Reservation → Guard
  | .form | .dimension | .similarAttribute => .top
  | .alternativePerformance | .noReservation => .bottom
  | .unresolved => .fact "Gegenstand des Bestimmungsvorbehalts ist ungeklärt" .unknown [dutySource]

structure Determination where
  contract : String
  fromParty : String
  toParty : String
  specification : String
  appliesToReservedAttribute : Evidence
  lawfulWithinAgreedScope : Evidence
  received : Observation
  deriving Repr

def Determination.matches (d : Determination) (r : CommercialSale.Review)
    (fromParty toParty source : String) : Guard := .all [
  .check "Die Bestimmung bezeichnet den Kaufvertrag, den Erklärenden, den Empfänger und den gewählten Inhalt"
    (d.contract == r.id && d.fromParty == fromParty && d.toParty == toParty && !d.specification.isEmpty),
  .fact "Die Erklärung bestimmt gerade das dem Käufer vorbehaltene Merkmal"
    d.appliesToReservedAttribute [source],
  .fact "Die konkrete Bestimmung hält den vereinbarten Rahmen und die gesetzlichen Bestimmungsgrenzen ein"
    d.lawfulWithinAgreedScope [source]]

inductive DefaultTrigger where
  | warning (received : Observation) (effectiveForDuty : Evidence)
  | withoutWarning (statutoryGroundEstablished : Evidence)
  | unresolved
  deriving Repr

def strictlyBefore (a b : Moment) : Bool := a.noLaterThan b && !(b.noLaterThan a)

def DefaultTrigger.effective (t : DefaultTrigger) (due : Observation) (asOf : Moment)
    (source : String) : Guard :=
  match t with
  | .warning received effectiveForDuty => .all [
    received.seen asOf "Die Mahnung zur Bestimmung ist dem Käufer zugegangen" [source],
    .fact "Die Mahnung betrifft diese Pflicht und ist wirksam" effectiveForDuty [source],
    match due.when?, received.when? with
    | some due, some received =>
      .check "Die Mahnung wird nach Fälligkeit wirksam" (due.noLaterThan received)
    | _, _ => .fact "Reihenfolge von Fälligkeit und wirksamer Mahnung ist ungeklärt" .unknown [source]]
  | .withoutWarning ground =>
    .fact "Eine Mahnung ist für diesen Verzug nach § 286 BGB entbehrlich" ground [source]
  | .unresolved => .fact "Die Voraussetzungen des Verzugsbeginns sind ungeklärt" .unknown [source]

structure Review where
  sale : CommercialSale.Review
  reservation : Reservation
  movableThing : Evidence
  reservedToBuyer : Evidence
  due : Observation
  buyerDetermination : Option Determination
  defaultTrigger : DefaultTrigger
  buyerResponsibleForDelay : Evidence
  deriving Repr

def Review.buyerDuty (r : Review) : Guard := .all [
  r.sale.handelskauf dutySource,
  .fact "Der Kauf betrifft eine bewegliche Sache oder eine gleichgestellte Lieferung beweglicher Sachen"
    r.movableThing [dutySource],
  .fact "Die Bestimmung ist nach dem Vertrag gerade dem Käufer vorbehalten" r.reservedToBuyer [dutySource],
  r.reservation.qualifies]

def Review.buyerDetermined (r : Review) (asOf : Moment) (source : String) : Guard :=
  match r.buyerDetermination with
  | none => .bottom
  | some determination => .all [
    determination.matches r.sale r.sale.buyer r.sale.seller source,
    determination.received.seen asOf "Die konkrete Bestimmung des Käufers ist dem Verkäufer zugegangen" [source]]

def Review.inDefaultAt (r : Review) (asOf : Moment) (source : String) : Guard := .all [
  r.buyerDuty,
  r.due.seen asOf "Die Bestimmungspflicht ist fällig" [source],
  .deny (r.buyerDetermined asOf source),
  r.defaultTrigger.effective r.due asOf source,
  .fact "Der Käufer hat die Verzögerung zu vertreten" r.buyerResponsibleForDelay [source]]

def Review.maySubstitute (r : Review) : Guard :=
  r.inDefaultAt r.sale.assessment.asOf substituteSource

structure RemedyPreparation where
  demandedAt : Observation
  expiredAt : Observation
  validForThisDuty : Evidence
  reasonable : Evidence
  deadlineException : Evidence
  deriving Repr

def RemedyPreparation.ready (p : RemedyPreparation) (r : Review) (source : String) : Guard := .any [
  .fact "Nach dem für dieses Recht einschlägigen BGB-Tatbestand ist eine Fristsetzung entbehrlich oder ersetzt"
    p.deadlineException [source],
  .all [
    p.demandedAt.seen r.sale.assessment.asOf "Die Nachfrist zur Bestimmung wurde dem Käufer gesetzt" [source],
    p.expiredAt.seen r.sale.assessment.asOf "Die gesetzte Nachfrist ist abgelaufen" [source],
    .fact "Die Fristsetzung ist einschlägig und wirksam" p.validForThisDuty [source],
    .fact "Die Nachfrist ist angemessen" p.reasonable [source],
    match r.due.when?, p.demandedAt.when?, p.expiredAt.when? with
    | some due, some start, some finish =>
      .check "Die wirksame Nachfrist liegt ab Fälligkeit und hat ein späteres Ende"
        (due.noLaterThan start && strictlyBefore start finish)
    | _, _, _ => .fact "Die zeitliche Reihenfolge der Nachfrist ist nicht festgestellt" .unknown [source]]]

def Review.mayClaimDamages (r : Review) (preparation : RemedyPreparation)
    (causalLoss otherRequirements : Evidence) : Guard := .all [
  r.inDefaultAt r.sale.assessment.asOf damagesSource,
  preparation.ready r damagesSource,
  .fact "Die Pflichtverletzung hat einen ersatzfähigen Schaden statt der Leistung verursacht"
    causalLoss [damagesSource],
  .fact "Sonstige Anforderungen nach §§ 280 und 281 BGB an den geprüften Ersatzanspruch liegen vor"
    otherRequirements [damagesSource]]

def Review.mayWithdraw (r : Review) (preparation : RemedyPreparation)
    (otherRequirements : Evidence) : Guard := .all [
  r.inDefaultAt r.sale.assessment.asOf withdrawalSource,
  preparation.ready r withdrawalSource,
  .fact "Sonstige Voraussetzungen des geprüften Rücktrittsrechts nach § 323 BGB liegen vor"
    otherRequirements [withdrawalSource]]

structure SellerSubstitution where
  selection : Determination
  selectedAt : Observation
  allowsBuyerAlternative : Evidence
  noticeIncludesDeadline : Evidence
  alternatePeriodReasonable : Evidence
  alternateDeadline : Observation
  deriving Repr

def SellerSubstitution.noticeValid (s : SellerSubstitution) (r : Review) : Guard := .all [
  r.buyerDuty,
  s.selectedAt.seen r.sale.assessment.asOf "Der Verkäufer hat die Ersatzbestimmung vorgenommen" [noticeSource],
  s.selection.matches r.sale r.sale.seller r.sale.buyer noticeSource,
  s.selection.received.seen r.sale.assessment.asOf "Die Ersatzbestimmung ist dem Käufer zugegangen" [noticeSource],
  .fact "Die Mitteilung eröffnet dem Käufer eine anderweitige Bestimmung" s.allowsBuyerAlternative [noticeSource],
  .fact "Die Frist für diese Bestimmung wurde zugleich mit der Mitteilung gesetzt"
    s.noticeIncludesDeadline [noticeSource],
  .fact "Die dem Käufer eingeräumte Frist ist angemessen" s.alternatePeriodReasonable [noticeSource],
  match s.selectedAt.when?, s.selection.received.when?, s.alternateDeadline.when? with
  | some selected, some received, some deadline => .all [
    r.inDefaultAt selected substituteSource,
    .check "Zugang folgt auf die Bestimmung, das Fristende liegt nach dem Zugang"
      (selected.noLaterThan received && strictlyBefore received deadline)]
  | _, _, _ => .fact "Zeitfolge von Ersatzbestimmung, Mitteilung und Fristende ist ungeklärt" .unknown [noticeSource]]

def SellerSubstitution.sellerSpecificationControls (s : SellerSubstitution) (r : Review) : Guard := .all [
  s.noticeValid r,
  s.alternateDeadline.seen r.sale.assessment.asOf "Die Frist zur anderweitigen Bestimmung ist abgelaufen" [bindingSource],
  match s.alternateDeadline.when? with
  | some deadline => .deny (r.buyerDetermined deadline bindingSource)
  | none => .fact "Rechtzeitigkeit einer abweichenden Käuferbestimmung ist ungeklärt" .unknown [bindingSource]]

end GermanLegalLean.HGB.SpecificationPurchase
