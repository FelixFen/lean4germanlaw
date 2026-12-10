import GermanLegalLean.Statutes.BGB.BearerPaperCancellation

namespace GermanLegalLean.BGB.InterestCouponRights

open BearerDebtInstruments
open BearerPaperCancellation (PaperKind)
open SuretyAgreement (fact gap followedBy)
open PerformanceBreach (Occurrence)
open Obligations (Datum)

abbrev continuitySource := "bgb.803.1.1.interest-coupons-remain-operative-despite-principal-change"
abbrev clauseSource := "bgb.803.1.1.opposite-term-in-the-coupons-may-exclude-continuity"
abbrev retentionSource := "bgb.803.2.1.issuer-may-retain-amount-payable-for-missing-coupons"

structure Coupon where
  paper : Instrument
  circulation : Circulation
  kind : PaperKind
  classificationAppliesToThisPaper : Evidence := .unknown
  deriving Repr

def Coupon.isKind (c : Coupon) (interestOnly : Bool) (source : String) : Guard :=
  let classification := match c.kind with
    | .interestCoupon => some true
    | .annuityCoupon | .profitShareCoupon => some (!interestOnly)
    | .bearerDebt .. => some false
    | .unknown | .disputed => none
  match classification,c.kind with
  | some applies,_ => fact source "Die für die Regel einschlägige Scheinart ist festgestellt"
      (if applies then c.classificationAppliesToThisPaper else absentEvidence c.classificationAppliesToThisPaper)
  | none,.disputed => fact source "Art des bezeichneten Scheins ist streitig" .disputed
  | none,_ => gap source "Rechtlich zugeordnete Scheinart der bezeichneten Urkunde"

def Coupon.issued (c : Coupon) (asOf : Tick) (interestOnly : Bool) (source : String) : Guard :=
  .all [c.circulation.binds c.paper asOf,c.isKind interestOnly source]

structure InterestLink where
  principal : Key
  coupon : Coupon
  wasIssuedForInterestOnThisBond : Evidence := .unknown
  deriving Repr

def InterestLink.attached (link : InterestLink) (bond : Instrument) (issued : Circulation)
    (asOf : Tick) (source : String) : Guard :=
  if link.principal != bond.key || link.coupon.paper.key.document == bond.key.document ||
     link.coupon.paper.key.issuer != bond.key.issuer then
    gap source "Zinsschein und Hauptschuldverschreibung gehören zu derselben bezeichneten Emission"
  else .all [issued.binds bond asOf,link.coupon.issued asOf true source,
    fact source "Der konkret ausgegebene Zinsschein betrifft Zinsen gerade aus dieser Hauptschuldverschreibung"
      link.wasIssuedForInterestOnThisBond]

inductive ChangeKind where
  | debtExtinguished | interestRemoved | interestChanged
  deriving Repr

structure PrincipalChange where
  principal : Key
  occurrence : Occurrence
  kind : ChangeKind
  operativeEffect : Evidence := .unknown
  afterCouponWasIssuedIfAtSameTime : Evidence := .unknown
  deriving Repr

def PrincipalChange.effective (change : PrincipalChange) (bond : Instrument) (asOf : Tick) : Guard :=
  if change.principal != bond.key then gap continuitySource "Wirkung gerade auf die bezeichnete Hauptschuldverschreibung"
  else .all [change.occurrence.observed asOf "Rechtlich maßgebliches Ereignis an der Hauptschuldverschreibung" [continuitySource],
    fact continuitySource (match change.kind with
      | .debtExtinguished => "Die Hauptforderung ist erloschen"
      | .interestRemoved => "Die Verpflichtung zur Verzinsung wurde aufgehoben"
      | .interestChanged => "Die Verpflichtung zur Verzinsung wurde geändert") change.operativeEffect]

inductive TermsReview where
  | statutory (fullCouponTermsExamined : Evidence)
  | clause (paper : Key) (operativeText : String) (concernsChange : String)
      (opposesContinuityInThisCase : Evidence)
  | unknown | disputed
  deriving Repr

def TermsReview.excludes (term : TermsReview) (link : InterestLink) (change : PrincipalChange) : Guard :=
  match term with
  | .statutory complete => fact clauseSource "Im konkret betroffenen Zinsschein ist eine gegenteilige Bestimmung enthalten"
      (if complete == .no then .unknown else absentEvidence complete)
  | .clause paper text scope proof =>
    if paper != link.coupon.paper.key || text.isEmpty || scope != change.occurrence.name then
      gap clauseSource "Wirksame Bestimmung im konkreten Zinsschein für gerade die geprüfte Veränderung"
    else fact clauseSource "Die wirksame Bestimmung im Zinsschein schließt sein Fortbestehen bei der Änderung aus" proof
  | .unknown => gap clauseSource "Vollständiger Inhalt des konkret ausgegebenen Zinsscheins"
  | .disputed => fact clauseSource "Gegenteilige Bestimmung im konkret ausgegebenen Zinsschein ist streitig" .disputed

def InterestLink.survives (link : InterestLink) (bond : Instrument) (issued : Circulation) (asOf : Tick)
    (change : PrincipalChange) (terms : TermsReview) : Guard :=
  .all [link.attached bond issued asOf continuitySource,change.effective bond asOf,
    followedBy link.coupon.circulation.act change.occurrence change.afterCouponWasIssuedIfAtSameTime continuitySource,
    .deny (terms.excludes link change)]

inductive ChangeReview where
  | noChange (fullHistory : Evidence)
  | changed (effect : PrincipalChange) (terms : TermsReview)
  | unknown | disputed
  deriving Repr

def ChangeReview.doesNotEndCoupon (change : ChangeReview) (link : InterestLink) (bond : Instrument)
    (issued : Circulation) (asOf : Tick) : Guard :=
  match change with
  | .noChange examined => fact retentionSource "Im maßgeblichen Verlauf hat sich die Hauptforderung oder Verzinsung nicht rechtlich relevant geändert"
      (if examined == .no then .unknown else examined)
  | .changed effect term => link.survives bond issued asOf effect term
  | .unknown => gap retentionSource "Rechtlich relevante Veränderung der Hauptschuldverschreibung und ihre Wirkung auf diesen Schein"
  | .disputed => fact retentionSource "Bedeutung der Änderung für den konkreten Zinsschein ist streitig" .disputed

structure RedemptionFrame where
  bond : Key
  exchange : Occurrence
  currency : String
  outstandingAmount : Datum Nat := .unknown
  isActualRedemptionOfThisPrincipal : Evidence := .unknown
  deriving Repr

def RedemptionFrame.establishedFor (frame : RedemptionFrame) (bond : Instrument) (asOf : Tick) : Guard :=
  if frame.bond != bond.key || bond.subject != .money frame.currency || frame.currency.isEmpty then
    gap retentionSource "Tatsächlicher Einlösungsvorgang und Geldleistung aus derselben bezeichneten Haupturkunde"
  else .all [frame.exchange.observed asOf "Einlösungsvorgang zur Hauptschuldverschreibung" [retentionSource],
    fact retentionSource "Die erfasste Leistung steht bei der konkreten Einlösung zur Verfügung"
      frame.isActualRedemptionOfThisPrincipal]

inductive CouponReturn where
  | returned (paper : Key) (act : Occurrence) (takenBackInThisRedemption : Evidence)
  | missing (redemption : String) (completeExchangeRecords : Evidence)
  | unknown | disputed
  deriving Repr

def CouponReturn.missingFor (status : CouponReturn) (paper : Key) (frame : RedemptionFrame) (asOf : Tick) : Guard :=
  match status with
  | .returned key act proof =>
    if key != paper then gap retentionSource "Rückgabe gerade dieses Zinsscheins"
    else
      let returned := Guard.all [act.observed asOf "Rückgabe des konkreten Zinsscheins ist tatsächlich erfolgt" [retentionSource],
        fact retentionSource "Die Rückgabe dieser Urkunde ist der erfassten Einlösung zugeordnet" proof]
      if returned.established false then gap retentionSource "Vollständiger Rückgabebeleg bei derselben Einlösung"
      else .deny returned
  | .missing redemption complete =>
    if redemption != frame.exchange.name then gap retentionSource "Feststellung fehlender Rückgabe bei gerade dieser Einlösung"
    else fact retentionSource "Bei der vollständig geprüften Einlösung wurde der konkret bezeichnete Zinsschein nicht zurückgegeben"
      (if complete == .no then .unknown else complete)
  | .unknown => gap retentionSource "Rückgabe des konkreten Zinsscheins bei der geprüften Einlösung"
  | .disputed => fact retentionSource "Rückgabe des konkreten Zinsscheins bei der Einlösung ist streitig" .disputed

structure CouponAccount where
  link : InterestLink
  changes : ChangeReview
  returnStatus : CouponReturn
  amountStillPayable : Datum Nat := .unknown
  couponIsOtherwiseStillOwed : Evidence := .unknown
  deriving Repr

def CouponAccount.eligible (account : CouponAccount) (bond : Instrument) (issued : Circulation)
    (frame : RedemptionFrame) (asOf : Tick) : Guard :=
  .all [frame.establishedFor bond asOf,account.link.attached bond issued asOf retentionSource,
    account.changes.doesNotEndCoupon account.link bond issued asOf,
    account.returnStatus.missingFor account.link.coupon.paper.key frame asOf,
    .check "Zinsschein und Hauptschuldverschreibung sind auf dieselbe zu verrechnende Geldleistung bezogen"
      (account.link.coupon.paper.subject == .money frame.currency),
    fact retentionSource "Die konkrete Scheinleistung ist im Übrigen weiterhin geschuldet und unerfüllt"
      account.couponIsOtherwiseStillOwed]

def CouponAccount.retention (account : CouponAccount) (bond : Instrument) (issued : Circulation)
    (frame : RedemptionFrame) (asOf : Tick) : Guard × Option Nat :=
  let eligible := account.eligible bond issued frame asOf
  if eligible.established false then (Guard.deny eligible,some 0)
  else
    let amount := account.amountStillPayable.checked "Betrag der konkret noch aus dem Zinsschein geschuldeten Leistung"
      [retentionSource] (fun _ => .top)
    let supported := Guard.all [eligible,amount]
    (supported,if supported.established then account.amountStillPayable.value? else none)

structure RetentionReview where
  accounts : List CouponAccount
  fullCouponRoster : Evidence := .unknown
  deriving Repr

def RetentionReview.maximum (review : RetentionReview) (bond : Instrument) (issued : Circulation)
    (frame : RedemptionFrame) (asOf : Tick) : Guard × Option Nat :=
  let keys := review.accounts.map (·.link.coupon.paper.key)
  let separate := [keys.map (·.document),keys.map (·.promise)].all (fun ids => ids.eraseDups.length == ids.length)
  let lines := review.accounts.map (fun line => line.retention bond issued frame asOf)
  let qualifications := Guard.all ([frame.establishedFor bond asOf,
    fact retentionSource "Bei der Einlösung sind sämtliche einschlägigen Zinsscheine erfasst"
      (if review.fullCouponRoster == .no then .unknown else review.fullCouponRoster),
    if separate then .top else
      fact retentionSource "Ein Zinsschein oder dieselbe Scheinleistung ist mehrfach aufgeführt" .disputed,
    frame.outstandingAmount.checked "Von der Einlösungsleistung ist ein konkret bestimmter Betrag verfügbar"
      [retentionSource] (fun _ => .top)] ++ lines.map Prod.fst)
  let total := (lines.filterMap Prod.snd).foldl (· + ·) 0
  (qualifications,if qualifications.established then frame.outstandingAmount.value?.map (min total) else none)

end GermanLegalLean.BGB.InterestCouponRights
