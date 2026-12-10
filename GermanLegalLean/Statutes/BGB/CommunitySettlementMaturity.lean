import GermanLegalLean.Statutes.BGB.CommunityPropertyOffsets

namespace GermanLegalLean.BGB.CommunitySettlementMaturity

open FamilySupport CommunityAssetHoldings CommunitySoleManagement CommunityPropertyOffsets
open KinshipAndParentage (Event)

abbrev managerPaysSource := "bgb.1446.1.1.manager-pays-what-he-owes-only-after-community-ends"
abbrev managerRecoversSource := "bgb.1446.1.1.manager-demands-what-pool-owes-only-after-community-ends"
abbrev otherPaysPoolSource := "bgb.1446.2.1.other-spouse-pays-what-he-owes-pool-only-after-end"
abbrev otherPaysPrivateSource := "bgb.1446.2.1.other-spouse-pays-what-he-owes-other-spouses-private-property-only-after-end"
abbrev availableFundsSource := "bgb.1446.2.1.early-payment-to-extent-of-own-reserved-and-separate-property"

inductive InternalDebtDirection where
  | toPool (debtor : String)
  | fromPool (creditor : String)
  | toOtherPrivate (debtor creditor : String) (property : Classification)
  deriving Repr

structure PaymentClaim where
  management : SoleManagement
  debt : String
  direction : InternalDebtDirection
  incurred : Event
  owedCents : Nat
  scopeOfCurrentClaimLegallyEstablished : Evidence := .unknown
  deriving Repr

def PaymentClaim.bound (p : PaymentClaim) (source : String) : Guard :=
  let g := p.management.community
  .all [p.management.authority source,
    .check "Der zugeordnete Anspruch und positive Schuldrest sind bestimmt" (!p.debt.isEmpty && 0 < p.owedCents),
    p.incurred.byCutoff source "Der zugeordnete Anspruch ist bis zum maßgeblichen Zeitpunkt entstanden" g.reviewedAt,
    (match p.incurred.time with
    | some time => .check "Die Rollen der Ehegatten sind auf den maßgeblichen Entstehungszeitpunkt bezogen" (time == g.reviewedAt)
    | none => gap source "Die Entstehung dieses Zahlungsanspruchs ist zeitlich zugeordnet"),
    fact source "Die konkrete Schuld, ihre Zuordnung und der noch offene Betrag sind rechtlich festgestellt"
      p.scopeOfCurrentClaimLegallyEstablished]

def PaymentClaim.managerPays (p : PaymentClaim) : Guard := .all [p.bound managerPaysSource,
  match p.direction with
  | .toPool debtor => .check "Der Verwalter schuldet den bezeichneten Betrag zum Gesamtgut" (debtor == p.management.manager)
  | _ => .bottom]

def PaymentClaim.managerRecovers (p : PaymentClaim) : Guard := .all [p.bound managerRecoversSource,
  match p.direction with
  | .fromPool creditor => .check "Der Verwalter hat den bezeichneten Betrag aus dem Gesamtgut zu fordern" (creditor == p.management.manager)
  | _ => .bottom]

def PaymentClaim.otherPaysPool (p : PaymentClaim) : Guard := .all [p.bound otherPaysPoolSource,
  match p.direction with
  | .toPool debtor => .check "Der nicht verwaltende Ehegatte schuldet den Betrag zum Gesamtgut" (debtor == p.management.other)
  | _ => .bottom]

def PaymentClaim.otherPaysPrivate (p : PaymentClaim) : Guard :=
  let source := otherPaysPrivateSource
  let c := p.management.community
  .all [p.bound source,
    match p.direction with
    | .toOtherPrivate debtor creditor f =>
      if creditor == p.management.manager && debtor == p.management.other && f.asset.spouse == creditor &&
          f.community.agreement.contract.id == c.agreement.contract.id &&
          f.community.marriage == c.marriage && f.community.reviewedAt == c.reviewedAt then
        .all [f.asset.current f.community source,.any [f.special,f.reserved]]
      else gap source "Schuldner, Gläubiger und betroffenes Privatgut sind diesem Anspruch und der Rollenverteilung bei Entstehung zugeordnet"
    | _ => .bottom]

def PaymentClaim.otherOwes (p : PaymentClaim) : Guard := .any [p.otherPaysPool,p.otherPaysPrivate]

inductive ClosingReview where
  | stillInForce (continuityConfirmed : Evidence)
  | ended (agreement : String) (effectiveEnd : Event) (legallyTerminated : Evidence) (alreadyEndedWithinSameTick : Evidence)
  | unknown | disputed
  deriving Repr

def ClosingReview.afterEndFor (r : ClosingReview) (c : Community) (assessment : Tick) (source : String) : Guard :=
  .all [.check "Der Bewertungszeitpunkt liegt innerhalb des beurteilten Zeitraums" (c.reviewedAt ≤ assessment && assessment ≤ c.agreement.contract.asOf),
    match r with
    | .stillInForce .yes => fact source "Der Bewertungszeitpunkt liegt nach der Beendigung" .no
    | .ended id event actuallyEnded atSameMark =>
      if id != c.agreement.contract.id then gap source "Beendigung betrifft genau die bezeichnete Gütergemeinschaft"
      else if actuallyEnded == .disputed then fact source "Rechtswirkung des bezeichneten Beendigungsereignisses ist streitig" .disputed
      else if actuallyEnded != .yes then gap source "Das bezeichnete Ereignis ist als wirksame Beendigung dieser Gütergemeinschaft bestätigt"
      else if event.occurred == .no then
        fact source "Das ausdrücklich ausgebliebene Ereignis wird widersprüchlich als wirksame Beendigung der Gütergemeinschaft bezeichnet" .disputed
      else .all [
        event.byCutoff source "Die Beendigung der zugeordneten Gütergemeinschaft ist als Ereignis belegt" assessment,
        fact source "Die Gütergemeinschaft ist aus dem bezeichneten Rechtsgrund wirksam beendet" actuallyEnded,
        (match event.time with
        | some ending =>
          if ending < c.reviewedAt then fact source "Die angebliche Beendigung liegt vor dem maßgeblichen belegten Fortbestand" .disputed
          else if ending == c.reviewedAt then gap source "Die zeitliche Folge von Entstehung des Anspruchs und Ende der Gütergemeinschaft ist bei derselben Zeitmarke bestimmt"
          else if assessment == ending then fact source "Die Bewertung liegt an derselben Zeitmarke bereits nach wirksamer Beendigung" atSameMark
          else .check "Bewertung erfolgt nach Beendigung der Gütergemeinschaft" (ending < assessment)
        | none => gap source "Der Zeitpunkt der Beendigung der Gütergemeinschaft ist bestimmt")]
    | .stillInForce .disputed | .disputed => fact source "Fortbestand der konkret bezeichneten Gütergemeinschaft ist streitig" .disputed
    | _ => gap source "Fortbestand oder Beendigung der zugeordneten Gütergemeinschaft sind geklärt"]

def ClosingReview.afterEnd (r : ClosingReview) (p : PaymentClaim) (assessment : Tick) (source : String) : Guard :=
  r.afterEndFor p.management.community assessment source

structure AvailableValue where
  cents : Nat
  establishedAvailable : Evidence := .unknown
  deriving Repr

structure PrivateLiquidity where
  owner : String
  obligation : String
  atTime : Tick
  reserved : AvailableValue
  special : AvailableValue
  qualifiedDistinctMeansForThisDebt : Evidence := .unknown
  deriving Repr

def PrivateLiquidity.fitsFor (v : PrivateLiquidity) (owner obligation : String) (time : Tick) (source : String) : Guard :=
  if v.owner == owner && v.obligation == obligation && v.atTime == time then
    fact source "Die jeweils belegten Mittel sind eigenes Vorbehalts- oder Sondergut, überschneiden sich nicht und stehen für diese Tilgung zur Verfügung"
      v.qualifiedDistinctMeansForThisDebt
  else gap source "Tilgungsmittel betreffen genau diesen Schuldner, Anspruch und Bewertungszeitpunkt"


def PrivateLiquidity.fits (v : PrivateLiquidity) (p : PaymentClaim) (time : Tick) : Guard :=
  v.fitsFor p.management.other p.debt time availableFundsSource

def PrivateLiquidity.knownAvailable (v : PrivateLiquidity) : Nat :=
  (if v.reserved.establishedAvailable == .yes then v.reserved.cents else 0) +
  (if v.special.establishedAvailable == .yes then v.special.cents else 0)

def PrivateLiquidity.quantified (v : PrivateLiquidity) (source : String) : Guard := .all [
  fact source s!"Verfügbares Vorbehaltsgut ist vollständig mit {v.reserved.cents} Cent bestimmt"
    (if v.reserved.establishedAvailable == .no then .unknown else v.reserved.establishedAvailable),
  fact source s!"Verfügbares Sondergut ist vollständig mit {v.special.cents} Cent bestimmt"
    (if v.special.establishedAvailable == .no then .unknown else v.special.establishedAvailable)]

def AvailableValue.positiveFor (value : AvailableValue) (source amountLabel positiveLabel : String) : Guard :=
  match value.establishedAvailable with
  | .yes => .all [fact source amountLabel .yes,.check positiveLabel (0 < value.cents)]
  | .disputed => fact source amountLabel .disputed
  | _ => gap source amountLabel

def PrivateLiquidity.hasPositive (funds : PrivateLiquidity) (source : String) : Guard := .any [
  funds.reserved.positiveFor source "Der bezifferte, für die Schuld einsetzbare Bestand an Vorbehaltsgut ist belegt"
    "Aus diesem Vorbehaltsgut ist ein positiver Betrag verfügbar",
  funds.special.positiveFor source "Der bezifferte, für die Schuld einsetzbare Bestand an Sondergut ist belegt"
    "Aus diesem Sondergut ist ein positiver Betrag verfügbar"]

structure MaturityReview where
  claim : PaymentClaim
  assessment : Tick
  closing : ClosingReview
  available : Option PrivateLiquidity
  rolesAtIncurrenceRemainApplicableToTiming : Evidence := .unknown
  deriving Repr

def MaturityReview.timeScope (r : MaturityReview) : Guard :=
  let c := r.claim.management.community
  .check s!"Bewertungszeitpunkt {r.assessment} ist dem maßgeblichen Beobachtungszeitraum zugeordnet"
    (c.reviewedAt ≤ r.assessment && r.assessment ≤ c.agreement.contract.asOf)

def MaturityReview.roleScope (r : MaturityReview) (source : String) : Guard :=
  fact source "Bei dieser Schuld bleibt die bei ihrer Entstehung festgestellte Rollenverteilung für die Fälligkeit rechtlich maßgeblich"
    r.rolesAtIncurrenceRemainApplicableToTiming

def MaturityReview.beforeEnd (r : MaturityReview) (source : String) : Guard := .all [
  r.timeScope,r.roleScope source,.deny (r.closing.afterEnd r.claim r.assessment source)]

def MaturityReview.earlyLowerBound (r : MaturityReview) : Nat :=
  match r.available with
  | some funds => min r.claim.owedCents funds.knownAvailable
  | none => 0

def MaturityReview.earlyRequired (r : MaturityReview) : Guard := .all [
  r.claim.otherOwes,r.beforeEnd availableFundsSource,
  match r.available with
  | some funds => .all [funds.fits r.claim r.assessment,
    funds.hasPositive availableFundsSource]
  | none => gap availableFundsSource "Vorhandenes Vorbehalts- oder Sondergut des Schuldners ist für diese Tilgung bewertet"]

def MaturityReview.waitsForRemainder (r : MaturityReview) : Guard := .all [
  r.claim.otherOwes,r.beforeEnd availableFundsSource,
  match r.available with
  | some funds => .all [funds.fits r.claim r.assessment,funds.quantified availableFundsSource,
    .check "Das verfügbare eigene Vorbehalts- und Sondergut reicht zur Berichtigung eines Teils der Schuld nicht aus"
      (r.earlyLowerBound < r.claim.owedCents)]
  | none => gap availableFundsSource "Bis zur Beendigung aus eigenen Mitteln zahlbarer Anteil und Rest sind beziffert"]

def MaturityReview.rules (r : MaturityReview) : List (Branch String) :=
  let label := r.claim.debt ++ " / " ++ r.claim.management.community.agreement.contract.id
  let time := some r.assessment
  let early := r.earlyRequired
  let wait := r.waitsForRemainder
  let afterSource := match r.claim.direction with
    | .toPool debtor => if debtor == r.claim.management.manager then managerPaysSource else otherPaysPoolSource
    | .fromPool _ => managerRecoversSource
    | .toOtherPrivate .. => otherPaysPrivateSource
  [emit "verwalter-leistet-zum-gesamtgut-erst-nach-beendigung" label
    "Der Verwalter braucht die bezeichnete Schuld zum Gesamtgut erst nach Beendigung der Gütergemeinschaft zu leisten."
    [managerPaysSource] (.all [r.claim.managerPays,r.beforeEnd managerPaysSource]) time,
   emit "verwalter-kann-ersatz-aus-gesamtgut-erst-nach-beendigung-verlangen" label
    "Der Verwalter kann die bezeichnete Zahlung aus dem Gesamtgut erst nach Beendigung der Gütergemeinschaft verlangen."
    [managerRecoversSource] (.all [r.claim.managerRecovers,r.beforeEnd managerRecoversSource]) time,
   emit "schon-vor-beendigung-zahlung-aus-eigenem-vorbehalts-oder-sondergut" label
    (if early.established then s!"Der nicht verwaltende Ehegatte muss bereits vor Beendigung mindestens {r.earlyLowerBound} Cent aus den belegten eigenen Mitteln bezahlen."
      else "Vor Beendigung ist eine Tilgung aus eigenen Mitteln in dem bezeichneten gesetzlichen Umfang zu prüfen.")
    [availableFundsSource] early time,
   emit "restschuld-des-nichtverwaltenden-ehegatten-zum-gesamtgut-erst-nach-ende" label
    (if wait.established then s!"Der nicht aus eigenen Mitteln gedeckte Rest von {r.claim.owedCents - r.earlyLowerBound} Cent zum Gesamtgut ist erst nach Beendigung zu leisten."
      else "Die Fälligkeit des aus eigenen Mitteln ungedeckten Rests zum Gesamtgut richtet sich nach der Beendigung der Gütergemeinschaft.")
    [otherPaysPoolSource,availableFundsSource] (.all [r.claim.otherPaysPool,wait]) time,
   emit "restschuld-des-nichtverwaltenden-ehegatten-zum-privatgut-erst-nach-ende" label
    (if wait.established then s!"Der nicht gedeckte Rest von {r.claim.owedCents - r.earlyLowerBound} Cent zum Privatgut des anderen Ehegatten ist erst nach Beendigung zu leisten."
      else "Die Fälligkeit des aus eigenen Mitteln ungedeckten Rests zum Privatgut richtet sich nach der Beendigung der Gütergemeinschaft.")
    [otherPaysPrivateSource,availableFundsSource] (.all [r.claim.otherPaysPrivate,wait]) time,
   emit "zeitliche-schranke-des-1446-nach-beendigung-abgelaufen" label
    "Nach der wirksamen Beendigung ist die besondere güterrechtliche Zahlungsfrist für diese Forderung abgelaufen."
    [afterSource]
    (.all [.any [r.claim.managerPays,r.claim.managerRecovers,r.claim.otherOwes],
      r.roleScope afterSource,
      r.closing.afterEnd r.claim r.assessment afterSource]) time]

end GermanLegalLean.BGB.CommunitySettlementMaturity
