import GermanLegalLean.Statutes.BGB.BearerDebtInstruments
import GermanLegalLean.Statutes.BGB.BearerPaperCancellation

namespace GermanLegalLean.BGB.BearerRenewalAndRewrite

open BearerDebtInstruments
open BearerPaperCancellation (PaperKind)
open SuretyAgreement (fact gap followedBy)
open PerformanceBreach (Occurrence)

abbrev prohibitSource := "bgb.805.1.after-objection-no-issue-to-renewal-certificate-holder"
abbrev surrenderSource := "bgb.805.2.new-coupons-must-be-delivered-to-bond-holder-upon-production"
abbrev issuerSource := "bgb.806.1.only-issuer-may-rewrite-an-instrument-to-a-named-entitled-person"
abbrev noDutySource := "bgb.806.2.issuer-has-no-duty-to-rewrite-under-this-provision"

structure SeriesKey where
  bond : Key
  renewalCertificate : String
  couponBatch : String
  deriving BEq, Repr

structure RenewalSeries where
  key : SeriesKey
  kind : PaperKind
  correspondToTheObligationInTheBond : Evidence := .unknown
  authorizesReceivingExactlyTheseCoupons : Evidence := .unknown
  deriving Repr

def RenewalSeries.established (series : RenewalSeries) (bond : Instrument) (issued : Circulation)
    (asOf : Tick) (source : String) : Guard :=
  if series.key.bond != bond.key || series.key.renewalCertificate.isEmpty || series.key.couponBatch.isEmpty ||
    series.key.renewalCertificate == bond.key.document then
    gap source "Zuordnung der Hauptschuldverschreibung, der neuen Scheine und des getrennten Erneuerungsscheins"
  else .all [issued.binds bond asOf,
    match series.kind with
    | .interestCoupon | .annuityCoupon =>
      fact source "Bei den neuen Scheinen handelt es sich um bezeichnete Zins- oder Rentenscheine"
        series.correspondToTheObligationInTheBond
    | .unknown => gap source "Art der konkret bezeichneten neuen Scheine"
    | .disputed => fact source "Art der konkret bezeichneten neuen Scheine ist streitig" .disputed
    | _ => Guard.bottom,
    fact source "Gerade der bezeichnete Erneuerungsschein ermächtigt zum Empfang der konkreten Serie"
      series.authorizesReceivingExactlyTheseCoupons]

structure Objection where
  key : SeriesKey
  holder : Holding
  received : Occurrence
  addressedToIssuer : String
  applicableToThisIssue : Evidence := .unknown
  effectivelyReceived : Evidence := .unknown
  deriving Repr

def Objection.operative (objection : Objection) (series : RenewalSeries) (bond : Instrument)
    (asOf : Tick) (source : String) : Guard :=
  if objection.key != series.key || objection.addressedToIssuer != bond.key.issuer then
    gap source "Widerspruch genau gegen die Ausgabe der geprüften Serie an den Inhaber des zugeordneten Erneuerungsscheins"
  else .all [objection.received.observed asOf "Der Widerspruch ist im geprüften Zeitpunkt bereits eingegangen" [source],
    objection.holder.actual bond objection.received.atTime source,
    fact source "Der zugeordnete Widerspruch ist gegenüber dem Aussteller wirksam geworden" objection.effectivelyReceived,
    fact source "Der Widerspruch betrifft zum geprüften Zeitpunkt weiterhin die konkrete Ausgabe"
      objection.applicableToThisIssue]

inductive IssueCapacity where
  | renewalCertificateHolder (possessesThisRenewalCertificate : Evidence)
  | uponProductionOfBond | other | unknown | disputed
  deriving Repr

inductive IssueStage where
  | planned | performed
  deriving BEq, Repr

structure IssueReview where
  key : SeriesKey
  destination : String
  proposesOrIssues : Occurrence
  capacity : IssueCapacity
  stage : IssueStage
  afterReceivedObjectionIfAtSameTime : Evidence := .unknown
  deriving Repr

def IssueReview.prohibited (review : IssueReview) (series : RenewalSeries) (bond : Instrument)
    (issued : Circulation) (objection : Objection) (asOf : Tick) : Guard :=
  if review.key != series.key || review.destination.isEmpty then
    gap prohibitSource "Bezeichnete Empfängerperson und konkrete Ausgabe der von § 805 erfassten Serie"
  else .all [series.established bond issued asOf prohibitSource,objection.operative series bond asOf prohibitSource,
    review.proposesOrIssues.observed asOf "Zeitlich eindeutig zugeordneter geplanter oder ausgeführter Ausgabevorgang" [prohibitSource],
    followedBy objection.received review.proposesOrIssues review.afterReceivedObjectionIfAtSameTime prohibitSource,
    match review.capacity with
    | .renewalCertificateHolder holds =>
      fact prohibitSource "Die bezeichnete Empfängerperson wird gerade als Inhaber des Erneuerungsscheins bedient" holds
    | .unknown => gap prohibitSource "Rolle der Empfängerperson bei der konkreten Ausgabe"
    | .disputed => fact prohibitSource "Die Rolle bei dieser Ausgabe ist streitig" .disputed
    | .uponProductionOfBond | .other => .bottom]

def IssueReview.actuallyViolated (review : IssueReview) (series : RenewalSeries) (bond : Instrument)
    (issued : Circulation) (objection : Objection) (asOf : Tick) : Guard :=
  .all [review.prohibited series bond issued objection asOf,
    .check "Die geprüfte Ausgabe wurde tatsächlich ausgeführt" (review.stage == .performed)]

structure Production where
  key : SeriesKey
  presenter : Holding
  presented : Occurrence
  toIssuer : String
  actualOriginalProducedForThisSeries : Evidence := .unknown
  afterObjectionIfAtSameTime : Evidence := .unknown
  presentationAndHolderStatusContinuedWhenObjectionBecameEffective : Evidence := .unknown
  deriving Repr

def Production.withOperativeObjection (production : Production) (objection : Objection) : Guard :=
  let sequential := followedBy objection.received production.presented production.afterObjectionIfAtSameTime surrenderSource
  if production.presented.name == objection.received.name then sequential
  else .any [sequential,.all [
    .check "Die schon erfolgte Vorlage kann zum späteren oder gleichzeitigen Widerspruch fortwirken"
      (production.presented.atTime ≤ objection.received.atTime),
    fact surrenderSource "Die Vorlage blieb bis zum Wirksamwerden des Widerspruchs dem aktuellen Inhaber zugeordnet"
      production.presentationAndHolderStatusContinuedWhenObjectionBecameEffective]]

def Production.newCouponsOwed (production : Production) (series : RenewalSeries) (bond : Instrument)
    (issued : Circulation) (objection : Objection) (asOf : Tick) : Guard :=
  if production.key != series.key || production.toIssuer != bond.key.issuer then
    gap surrenderSource "Vorlage der genau bezeichneten Hauptschuldverschreibung beim Aussteller für dieselbe Serie"
  else .all [series.established bond issued asOf surrenderSource,
    objection.operative series bond asOf surrenderSource,
    production.presented.observed asOf "Tatsächliche Vorlage der Originalschuldverschreibung" [surrenderSource],
    production.presenter.actual bond production.presented.atTime surrenderSource,
    production.withOperativeObjection objection,
    fact surrenderSource "Die Originalschuldverschreibung wurde gerade zur Aushändigung dieser neuen Scheine vorgelegt"
      production.actualOriginalProducedForThisSeries]

structure RewriteTarget where
  bond : Key
  changeId : String
  desiredName : String
  specificallyEntitledToTheIntendedNamedPromise : Evidence := .unknown
  deriving Repr

def RewriteTarget.scope (target : RewriteTarget) (paper : Instrument) (issued : Circulation)
    (asOf : Tick) (source : String) : Guard :=
  if target.bond != paper.key || target.changeId.isEmpty || target.desiredName.isEmpty then
    gap source "Umschreibung genau der bezeichneten Inhaberschuldverschreibung auf eine bestimmte Person"
  else .all [issued.binds paper asOf,
    fact source "Die konkrete Person ist als Berechtigte für die angestrebte Namensschuldverschreibung bestimmt"
      target.specificallyEntitledToTheIntendedNamedPromise]

inductive RewriteActor where
  | issuer (person : String)
  | attributableAgent (actor principal : String) (authorityEstablishedForThisAct : Evidence)
  | unaffiliated (person : String) (noAttributionToIssuer : Evidence)
  | unknown | disputed
  deriving Repr

def RewriteActor.actsAsIssuer (actor : RewriteActor) (key : Key) : Guard :=
  match actor with
  | .issuer person =>
    .check "Die handelnde Person ist der Aussteller dieser Inhaberschuldverschreibung" (person == key.issuer)
  | .attributableAgent person principal authority =>
    .all [.check "Die Handlung ist auf den Aussteller genau dieser Schuldverschreibung bezogen"
        (!person.isEmpty && principal == key.issuer),
      fact issuerSource "Die Vertretungshandlung ist dem Aussteller gerade für diese Umschreibung zuzurechnen" authority]
  | .unaffiliated person confirmed =>
    if person.isEmpty || person == key.issuer then gap issuerSource "Identität einer vom Aussteller verschiedenen Person"
    else fact issuerSource "Die konkrete Handlung wird dem Aussteller zugerechnet" (absentEvidence confirmed)
  | .unknown => gap issuerSource "Handelnde Person oder genaue Zurechnung ihrer Handlung zum Aussteller"
  | .disputed => fact issuerSource "Zurechnung des konkreten Umschreibungsvorgangs ist streitig" .disputed

structure RewriteAct where
  bond : Key
  changeId : String
  toName : String
  made : Occurrence
  actor : RewriteActor
  afterIssueIfAtSameTime : Evidence := .unknown
  deriving Repr

def RewriteAct.byIssuer (act : RewriteAct) (target : RewriteTarget) (paper : Instrument)
    (issued : Circulation) (asOf : Tick) : Guard :=
  if act.bond != paper.key || act.changeId != target.changeId || act.toName != target.desiredName then
    gap issuerSource "Tatsächlich geprüfte Umschreibung auf die bezeichnete berechtigte Person genau dieser Urkunde"
  else .all [target.scope paper issued act.made.atTime issuerSource,
    act.made.observed asOf "Der konkrete Umschreibungsakt wurde tatsächlich vorgenommen" [issuerSource],
    followedBy issued.act act.made act.afterIssueIfAtSameTime issuerSource,
    act.actor.actsAsIssuer paper.key]

def RewriteTarget.noDutyUnder806 (target : RewriteTarget) (paper : Instrument) (issued : Circulation)
    (asOf : Tick) : Guard := target.scope paper issued asOf noDutySource

end GermanLegalLean.BGB.BearerRenewalAndRewrite
