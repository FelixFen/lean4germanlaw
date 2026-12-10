import GermanLegalLean.Statutes.BGB.PackageTravelLiability

namespace GermanLegalLean.BGB.TravelMandatoryProtection

open PackageTravelContracts (Trip fact gap)
open PackageTravelLiability (CapAgreement DamageDemand)
open PerformanceBreach (Occurrence)
open Obligations (Datum)

abbrev deviationSource := "bgb.651y.1.no-detriment-to-traveller-except-where-otherwise-provided"
abbrev circumventionSource := "bgb.651y.2.protection-applies-to-circumventing-arrangements"

inductive Relationship where
  | travellerAndTrader (thisProtectionConcernsTheirRelationship : Evidence)
  | amongTraders | other | unknown | disputed
  deriving Repr

def Relationship.protected (r : Relationship) (source : String) : Guard :=
  match r with
  | .travellerAndTrader verified =>
    fact source "Geprüft ist das gesetzlich geschützte Verhältnis des Reisenden zum Unternehmer" verified
  | .amongTraders | .other =>
    fact source "Die Vorschrift schützt den Reisenden in dem konkret betrachteten Verhältnis" .no
  | .unknown => gap source "Beteiligte im geschützten Verhältnis des Reisenden zum Unternehmer"
  | .disputed => fact source "Das geschützte Rechtsverhältnis ist streitig" .disputed

structure Context where
  trip : Trip
  contractOrBooking : String
  trader : String
  relationship : Relationship
  deriving Repr

def Context.bound (c : Context) (source : String) : Guard := .all [
  c.trip.inScope source,
  .check "Buchung und beide Beteiligte sind bestimmt"
    (!c.contractOrBooking.isEmpty && !c.trader.isEmpty && c.trader != c.trip.traveller),
  c.relationship.protected source]

structure ProtectedPosition where
  transaction : String
  traveller : String
  debtorOrCounterparty : String
  item : String
  section651 : Char
  specificRightOrRule : String
  governsThisRelationshipOnItsSubstance : Evidence := .unknown
  deriving Repr

def ProtectedPosition.bound (p : ProtectedPosition) (c : Context) (source : String) : Guard := .all [
  .check "Geschützte Position liegt im Untertitel der §§ 651a bis 651y BGB"
    ('a' ≤ p.section651 && p.section651 ≤ 'y'),
  .check "Geprüfte Rechtsposition ist genau für diese Beteiligten und diesen Vertrag bezeichnet"
    (p.transaction == c.contractOrBooking && p.traveller == c.trip.traveller &&
      p.debtorOrCounterparty == c.trader && !p.item.isEmpty && !p.specificRightOrRule.isEmpty),
  fact source "Die bezeichnete Reisevorschrift erfasst die Rechtsbeziehung nach ihrem sachlichen Inhalt"
    p.governsThisRelationshipOnItsSubstance]

inductive Comparison where
  | moneyForTraveller (statutory agreed : Datum Nat)
  | moneyFromTraveller (statutory agreed : Datum Nat)
  | assessment (specificLegalQuestion : String) (disadvantagedComparedToStatute : Evidence)
  deriving Repr

def Comparison.disadvantages (p : Comparison) : Guard :=
  let compareCents := fun law term (test : Nat → Nat → Bool) =>
    Datum.checked law "Gesetzlich maßgeblicher Betrag zu derselben Position in Cent" [deviationSource] fun statutory =>
      Datum.checked term "Vereinbarter Betrag zu derselben Position in Cent" [deviationSource] fun agreed =>
        .check "Gesetzliche und vereinbarte Leistungen ergeben einen Nachteil des Reisenden" (test statutory agreed)
  match p with
  | .moneyForTraveller statutory agreed => compareCents statutory agreed (fun law term => term < law)
  | .moneyFromTraveller statutory agreed => compareCents statutory agreed (fun law term => law < term)
  | .assessment question disadvantage => .all [
    .check "Die rechtlich verglichene Position des Reisenden ist konkret benannt" !question.isEmpty,
    fact deviationSource "Die vereinbarte Position ist für den Reisenden nachteiliger als die gesetzliche Position"
      disadvantage]

structure Clause where
  target : ProtectedPosition
  id : String
  adopted : Occurrence
  agreementAboutThisPosition : Evidence := .unknown
  compared : Comparison
  comparedPositionsLegallyMatch : Evidence := .unknown
  deriving Repr

def Clause.adverse (a : Clause) (c : Context) : Guard := .all [
  c.bound deviationSource,a.target.bound c deviationSource,
  .check "Die geprüfte Abrede ist eindeutig bezeichnet" (!a.id.isEmpty && !a.adopted.name.isEmpty),
  a.adopted.observed c.trip.asOf "Abweichende Vereinbarung zwischen den bezeichneten Beteiligten" [deviationSource],
  fact deviationSource "Die Abrede erfasst genau die untersuchte Position des Reisenden"
    a.agreementAboutThisPosition,
  fact deviationSource "Verglichen werden die gesetzliche und die vereinbarte Rechtsposition im selben sachlichen Umfang"
    a.comparedPositionsLegallyMatch,
  a.compared.disadvantages]

structure SpecificAuthorization where
  transaction : String
  item : String
  arrangement : String
  authority : String
  permitsThisExactEffect : Evidence := .unknown
  deriving Repr

def SpecificAuthorization.matches (j : SpecificAuthorization) (p : ProtectedPosition)
    (act source : String) : Guard :=
  if j.transaction == p.transaction && j.item == p.item && j.arrangement == act then
    .all [
      .check "Abweichend maßgebliche gesetzliche Ermächtigung ist als konkrete Fundstelle angegeben" !j.authority.isEmpty,
      fact source "Diese gesetzliche Ermächtigung gestattet genau die untersuchte Abweichung oder Gestaltung"
        j.permitsThisExactEffect]
  else gap source "Anderweitige gesetzliche Anordnung gerade für diese konkrete Regelposition"

inductive OtherProvision where
  | noneAfterLegalReview (noOtherRuleVerified : Evidence)
  | specificallyAssessed (authorization : SpecificAuthorization)
  | unknown | disputed
  deriving Repr

def OtherProvision.permits (r : OtherProvision) (p : ProtectedPosition) (act source : String) : Guard :=
  match r with
  | .noneAfterLegalReview checked =>
    if checked == .yes then fact source "Anderweitige gesetzliche Bestimmung gestattet die konkrete Gestaltung" .no
    else if checked == .disputed then fact source "Geprüftes Fehlen einer abweichenden Ermächtigung ist streitig" .disputed
    else gap source "Eine Prüfung auf konkrete abweichende gesetzliche Bestimmungen ist erforderlich"
  | .specificallyAssessed j => j.matches p act source
  | .unknown => gap source "Gesetzlich zugelassene Ausnahme im konkret betrachteten Umfang"
  | .disputed => fact source "Anderweitige gesetzliche Regelung für den bezeichneten Umfang ist streitig" .disputed

inductive ClausePermission where
  | section651pFirstParagraph (cap : CapAgreement) (claim : DamageDemand)
  | other (provision : OtherProvision)
  deriving Repr

def ClausePermission.applies (r : ClausePermission) (a : Clause) (c : Context) : Guard :=
  match r with
  | .other p => p.permits a.target a.id deviationSource
  | .section651pFirstParagraph cap claim =>
    if a.target.section651 != 'n' || claim.key.contract != c.contractOrBooking ||
        claim.key.traveller != c.trip.traveller || claim.key.id != a.target.item ||
        claim.facts.trip.id != c.trip.id || claim.facts.trip.asOf != c.trip.asOf ||
        cap.organiser != c.trader || cap.clause != a.id then
      gap deviationSource "Die §-651p-Prüfung muss gerade den bezeichneten Schadensersatz nach § 651n und diese Klausel erfassen"
    else .all [
      cap.canLimit claim,
      match a.compared,claim.amount,cap.cappedAmount claim with
      | .moneyForTraveller (.found statutory) (.found agreed),some full,some ceiling =>
        if statutory != full then
          fact deviationSource "Für denselben gesetzlichen Anspruch sind verschiedene Beträge bestätigt" .disputed
        else .check "Die vereinbarte Leistung erreicht mindestens den nach der gesetzlichen Dreifachgrenze geschuldeten Betrag"
          (ceiling ≤ agreed)
      | _,_,_ => gap deviationSource "Gesetzlicher und vereinbarter Endbetrag der konkret bezeichneten Haftungsbegrenzung"]

def Clause.prohibited (a : Clause) (c : Context) (r : ClausePermission) : Guard := .all [
  a.adverse c,.deny (r.applies a c)]

def Clause.permittedDespiteDisadvantage (a : Clause) (c : Context) (r : ClausePermission) : Guard := .all [
  a.adverse c,r.applies a c]

structure Arrangement where
  target : ProtectedPosition
  id : String
  operative : Occurrence
  description : String
  assignedToThisRelationship : Evidence := .unknown
  bypassesThisExactProvision : Evidence := .unknown
  deriving Repr

def Arrangement.circumvents (a : Arrangement) (c : Context) : Guard := .all [
  c.bound circumventionSource,a.target.bound c circumventionSource,
  .check "Gestaltung und ihr beobachteter Vorgang sind genau bezeichnet"
    (!a.id.isEmpty && !a.operative.name.isEmpty && !a.description.isEmpty),
  a.operative.observed c.trip.asOf "Tatsächlich verwendete anderweitige Gestaltung" [circumventionSource],
  fact circumventionSource "Die Gestaltung wird in diesem Verhältnis gegenüber dem Reisenden verwendet"
    a.assignedToThisRelationship,
  fact circumventionSource "Die Gestaltung umgeht nach ihrem tatsächlichen und rechtlichen Gehalt genau diese Reisevorschrift"
    a.bypassesThisExactProvision]

def Arrangement.retainsStatutoryProtection (a : Arrangement) (c : Context) (r : OtherProvision) : Guard := .all [
  a.circumvents c,.deny (r.permits a.target a.id circumventionSource)]

end GermanLegalLean.BGB.TravelMandatoryProtection
