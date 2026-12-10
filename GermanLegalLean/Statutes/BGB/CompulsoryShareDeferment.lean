import GermanLegalLean.Statutes.BGB.CompulsoryShareTestamentaryBurden
import GermanLegalLean.Statutes.BGB.AccruedGainsJudicialRelief

namespace GermanLegalLean.BGB.CompulsoryShareDeferment

open Std.Internal (Rat)
open CompulsoryShareBasics (fact gap emit)
open CompulsoryShareTestamentaryBurden (Load Account)
open ClaimReleaseAndAssignment (ClaimRef)
open PerformanceBreach (Occurrence)
open AccruedGainsJudicialRelief (interestSource securitySource discretionInterestSource
  discretionSecuritySource litigationSource changeSource)

abbrev demandSource := "bgb.2331a.1.1.heir-can-request-deferment-for-undue-estate-related-hardship"
abbrev homeSource := "bgb.2331a.1.1.forced-surrender-of-the-family-home-is-a-hardship-example"
abbrev assetSource := "bgb.2331a.1.1.forced-sale-of-the-family-livelihood-asset-is-a-hardship-example"
abbrev interestBalanceSource := "bgb.2331a.1.2.compulsory-beneficiary-interests-must-be-appropriately-considered"
abbrev courtSource := "bgb.2331a.2.1.probate-court-has-competence-for-undisputed-claims"
abbrev correspondingSource := "bgb.2331a.2.2.section-1382-two-through-six-applies-with-probate-court-substitution"
abbrev correspondingInterest := "bgb.2331a.2.2.deferred-portion-bears-interest-and-the-court-determines-its-terms-by-equity"
abbrev correspondingSecurity := "bgb.2331a.2.2.court-may-order-security-on-application-and-determines-its-extent-by-equity"
abbrev correspondingLitigation := "bgb.2331a.2.2.pending-litigation-concentrates-application-in-the-same-proceeding"
abbrev correspondingChange := "bgb.2331a.2.2.final-order-may-be-varied-on-motion-after-a-material-change"

structure Scope where
  claim : ClaimRef
  account : Account
  deriving BEq, Repr

def scopeOf (b : Load) : Scope := ⟨b.right.identity,b.account⟩

structure Portion where
  scope : Scope
  label : String
  amount : Rat
  legallyMeasured : Evidence := .unknown
  deriving Repr

def Portion.same (a b : Portion) : Bool := a.scope == b.scope && a.label == b.label && a.amount == b.amount

def Portion.bound (p : Portion) (b : Load) (source : String) : Guard := .all [b.bound source,
  .check "Der bezeichnete Ausschnitt gehört exakt zur bezifferten Forderung, Währung und Bewertung"
    (p.scope == scopeOf b && !p.label.isEmpty && 0 < p.amount && p.amount ≤ b.balance.value),
  fact source "Der rechtliche Umfang des bezeichneten Forderungsteils ist festgestellt" p.legallyMeasured]

inductive Hardship where
  | familyHome (home : String) (isEstateAsset isUsedAsFamilyHome lossNecessarilyFollows : Evidence)
  | familyLivelihood (asset : String) (isEstateAsset supportsTheFamilyEconomy disposalNecessarilyFollows : Evidence)
  | otherEstateAsset (asset description : String) (arisesFromThisTypeOfEstateAsset immediatePaymentCausesSevereLoss : Evidence)
  | none (confirmedNoEstateRelatedHardship : Evidence)
  | unknown | disputed
  deriving Repr

def Hardship.home : Hardship → Guard
  | .familyHome home asset isHome loss => .all [
      .check "Das konkret betroffene Familienheim ist bezeichnet" !home.isEmpty,
      fact homeSource "Das Familienheim ist ein Gegenstand dieses Nachlasses" asset,
      fact homeSource "Der Erbe nutzt diesen konkret bezeichneten Gegenstand als Familienheim" isHome,
      fact homeSource "Die sofortige Zahlung des gesamten Anspruchs zwingt zur Aufgabe dieses Familienheims" loss]
  | .unknown => gap homeSource "Eine die Aufgabe des Familienheims erzwingende Lage ist konkret beurteilt"
  | .disputed => fact homeSource "Auswirkungen auf ein konkret zugeordnetes Familienheim sind streitig" .disputed
  | _ => .bottom

def Hardship.livelihood : Hardship → Guard
  | .familyLivelihood asset inEstate basis sale => .all [
      .check "Das Wirtschaftsgut und seine Bezugsperson sind konkret bezeichnet" !asset.isEmpty,
      fact assetSource "Das benannte Wirtschaftsgut ist ein Gegenstand dieses Nachlasses" inEstate,
      fact assetSource "Dieses Gut bildet die wirtschaftliche Lebensgrundlage des Erben und seiner Familie" basis,
      fact assetSource "Die sofortige Zahlung des gesamten Anspruchs würde zur Veräußerung dieses Wirtschaftsguts zwingen" sale]
  | .unknown => gap assetSource "Eine die Veräußerung des konkreten Wirtschaftsguts erzwingende Lage ist beurteilt"
  | .disputed => fact assetSource "Auswirkungen auf die wirtschaftliche Lebensgrundlage sind streitig" .disputed
  | _ => .bottom

def Hardship.estatesCause (h : Hardship) : Guard := match h with
  | .familyHome .. => h.home
  | .familyLivelihood .. => h.livelihood
  | .otherEstateAsset asset why cause loss => .all [
      .check "Der sonst betroffene Nachlassgegenstand und der konkrete Härtegrund sind bezeichnet" (!asset.isEmpty && !why.isEmpty),
      fact demandSource "Diese Belastung beruht gerade auf der Art dieses konkreten Nachlassgegenstands" cause,
      fact demandSource "Die sofortige Erfüllung der gesamten Forderung verursacht gerade die bezeichnete Härte" loss]
  | .none .yes => .bottom
  | .none .disputed | .disputed => fact demandSource "Nachlassbezogene Härte ist konkret streitig" .disputed
  | _ => gap demandSource "Die nachlassbezogene Wirkung sofortiger vollständiger Erfüllung ist beurteilt"

structure Balance where
  scope : Scope
  heir : String
  compulsoryBeneficiary : String
  amountImmediatelyOwedInFull : Rat
  hardship : Hardship
  interestsAppropriatelyConsidered : Evidence := .unknown
  immediateFullPerformanceResultsInUndueHardship : Evidence := .unknown
  deriving Repr

def Balance.fullScope (r : Balance) (b : Load) : Guard := .all [b.bound demandSource,
  .check "Härtebeurteilung erfasst den gesamten zum Stichtag geschuldeten Betrag des konkreten Pflichtteils"
    (r.scope == scopeOf b && r.heir == b.right.debtor.person && r.compulsoryBeneficiary == b.right.identity.originalCreditor &&
      r.amountImmediatelyOwedInFull == b.balance.value && 0 < r.amountImmediatelyOwedInFull)]

def Balance.interests (r : Balance) (b : Load) : Guard := .all [r.fullScope b,
  fact interestBalanceSource "Die Interessen genau der Pflichtteilsberechtigten sind in der konkreten Härtebeurteilung angemessen berücksichtigt"
    r.interestsAppropriatelyConsidered]

def Balance.rightToRequest (r : Balance) (b : Load) : Guard := .all [r.interests b,r.hardship.estatesCause,
  fact demandSource "Nach rechtlicher Abwägung wäre die sofortige Erfüllung des ganzen Pflichtteils wegen der Art der Nachlassgegenstände unbillig"
    r.immediateFullPerformanceResultsInUndueHardship]

structure Forum where
  scope : Scope
  probateCourt : String
  claimUndisputedInThisScope : Evidence := .unknown
  identifiesTheCompetentProbateCourt : Evidence := .unknown
  deriving Repr

def Forum.competence (f : Forum) (b : Load) : Guard := .all [b.bound courtSource,
  .check "Gericht und Streitstatus sind genau dieser Forderung zugeordnet" (f.scope == scopeOf b && !f.probateCourt.isEmpty),
  fact courtSource "Die Pflichtteilsforderung wird im konkret geprüften Umfang nicht bestritten" f.claimUndisputedInThisScope,
  fact courtSource "Das für diesen Nachlass örtlich und funktionell zuständige Nachlassgericht ist bezeichnet" f.identifiesTheCompetentProbateCourt]

structure Motion where
  portion : Portion
  applicant : String
  procedure : String
  court : String
  filed : Occurrence
  procedurallyValidForTheIdentifiedPurpose : Evidence := .unknown
  deriving Repr

def Motion.recorded (m : Motion) (b : Load) (source : String) : Guard := .all [m.portion.bound b source,
  .check "Antrag, Antragsteller, Gericht und Verfahren sind identifiziert"
    (!m.applicant.isEmpty && !m.procedure.isEmpty && !m.court.isEmpty && !m.filed.name.isEmpty && b.account.measuredAt ≤ m.filed.atTime),
  m.filed.observed b.right.claimant.estate.asOf "Tatsächlicher Eingang des konkreten Antrags" [source],
  fact source "Die prozessual erheblichen Voraussetzungen gerade dieses Antrags sind rechtlich geprüft" m.procedurallyValidForTheIdentifiedPurpose]

inductive Litigation where
  | noRelevantLitigation (scope : Scope) (atApplication : String) (reviewed : Evidence)
  | pending (scope : Scope) (proceeding court : String) (started : Occurrence)
      (atApplication : String) (stillPendingOnFiling : Evidence)
  | unknown | disputed
  deriving Repr

private def sequence (prior next : Occurrence) (source label : String) : Guard :=
  if prior.established == .yes && next.established == .yes && prior.name == next.name then
    fact source "Zwei rechtlich getrennte Vorgänge benutzen widersprüchlich dieselbe Ereigniskennung" .disputed
  else if prior.atTime == next.atTime then gap source label
  else .check label (prior.atTime < next.atTime)

private def sameFilingAgrees (a b : Occurrence) (source : String) : Guard :=
  if a.established == .yes && b.established == .yes && a.name == b.name && a.atTime != b.atTime then
    fact source "Die getrennten Akten desselben Antragseingangs belegen zwei widersprüchliche Zeitpunkte" .disputed
  else .top

def Litigation.procedure (l : Litigation) (m : Motion) (b : Load) : Guard :=
  let bind (scope : Scope) (application : String) :=
    .check "Die Akte der Anhängigkeit gehört genau derselben Forderung und diesem Antragszeitpunkt"
      (scope == m.portion.scope && application == m.filed.name)
  match l with
  | .noRelevantLitigation s app reviewed => .all [bind s app,
      fact litigationSource "Bei diesem konkreten Antrag war kein Rechtsstreit über die Forderung anhängig" reviewed]
  | .pending s n court started app still =>
    let order := sequence started m.filed litigationSource "Die rechtlich festgestellte Anhängigkeit beginnt vor dem Antrag"
    .all [bind s app,.check "Dieser Antrag ist in dem genau bezeichneten Rechtsstreit angebracht" (m.procedure == n && m.court == court),
      started.observed b.right.claimant.estate.asOf "Beginn der Anhängigkeit dieser Forderung" [litigationSource],
      if order.established false && started.established == .yes && still == .yes && m.filed.established == .yes then
        fact litigationSource "Die zeitlichen Angaben widersprechen der für diesen Antrag behaupteten Anhängigkeit" .disputed
      else order,
      fact litigationSource "Genau dieses Verfahren über die Forderung war zum Antrag noch anhängig" still]
  | .unknown => gap litigationSource "Anhängigkeit eines Rechtsstreits über diese Forderung und genaue Verfahrenszuordnung sind geprüft"
  | .disputed => fact litigationSource "Anhängigkeit des konkret betroffenen Verfahrens ist streitig" .disputed

def Forum.validApplication (f : Forum) (m : Motion) (l : Litigation) (b : Load) : Guard := .all [
  m.recorded b correspondingSource,l.procedure m b,
  match l with
  | .pending .. => .top
  | .noRelevantLitigation .. => .all [f.competence b,
      .check "Der Antrag ist beim für diese unbestrittene Forderung zuständigen Nachlassgericht angebracht" (m.court == f.probateCourt)]
  | _ => gap litigationSource "Für diesen Antrag ist der einschlägige Gerichtsweg konkret zugeordnet"]

def Forum.caseCompetence (f : Forum) (l : Litigation) (m : Option Motion) (b : Load) : Guard := .all [
  f.competence b,
  match l,m with
  | .noRelevantLitigation _ _ _,some request | .pending ..,some request =>
    match l with
    | .pending scope _ _ started application pending =>
      if scope != scopeOf b || application != request.filed.name then
        gap litigationSource "Die mögliche Anhängigkeit gehört zur konkreten Pflichtteilsforderung und zum bezeichneten Antrag"
      else .all [started.observed b.right.claimant.estate.asOf "Beginn der einschlägigen Anhängigkeit" [litigationSource],
        fact litigationSource "Einschlägige Anhängigkeit besteht anlässlich des beurteilten Antrags" pending,
        sequence started request.filed litigationSource "Die Anhängigkeit ist gegenüber dem Antrag eingeordnet",
        if started.atTime == b.account.measuredAt then
          gap litigationSource "Beginn der Anhängigkeit und Bewertungszeitpunkt fallen auf dieselbe Zeitmarke"
        else .check "Beim Bewertungszeitpunkt läuft noch kein für diesen Antrag maßgeblicher Rechtsstreit"
          (b.account.measuredAt < started.atTime)]
    | _ => l.procedure request b
  | .disputed,_ => fact litigationSource "Anhängigkeit eines für diese Entscheidung maßgeblichen Verfahrens ist streitig" .disputed
  | _,_ => gap litigationSource "Eine fehlende oder zeitlich zugeordnete Anhängigkeit für diesen Antrag ist festgestellt"]

inductive OrderKind where
  | granted | denied | interest | security
  deriving BEq, Repr

def OrderKind.label : OrderKind → String
  | .granted => "Stundungsbeschluss"
  | .denied => "Ablehnung der Stundung"
  | .interest => "Zinsentscheidung"
  | .security => "Entscheidung über die Sicherheitsleistung"

structure Order where
  portion : Portion
  kind : OrderKind
  onMotion : Motion
  decided : Occurrence
  legallyIssuedInThisCase : Evidence := .unknown
  remainsEffectiveForThisPortion : Evidence := .unknown
  deriving Repr

def Order.recorded (o : Order) (f : Forum) (l : Litigation) (b : Load) : Guard := .all [
  f.validApplication o.onMotion l b,o.portion.bound b correspondingSource,
  .check "Die Entscheidung betrifft dieselbe Forderung und den nachgewiesenen Antrag im ganz oder teilweise erfassten Umfang"
    (o.portion.scope == o.onMotion.portion.scope && o.portion.amount ≤ o.onMotion.portion.amount && !o.decided.name.isEmpty),
  (if o.portion.label == o.onMotion.portion.label || o.onMotion.portion.amount == b.balance.value then .top
   else gap correspondingSource "Die anders bezeichnete Teilforderung gehört in genau diesem Umfang zu dem nur auf einen Teil gerichteten Antrag"),
  (match o.kind with
   | .granted | .denied => .check "Der Antrag auf Stundung stammt vom für diese Forderung haftenden Erben"
       (o.onMotion.applicant == b.right.debtor.person)
   | .interest | .security => .top),
  sequence o.onMotion.filed o.decided correspondingSource "Die Entscheidung folgt zeitlich auf den konkret zugeordneten Antrag",
  o.decided.observed b.right.claimant.estate.asOf "Die gerichtliche Entscheidung ist belegt" [correspondingSource],
  fact correspondingSource "Diese Entscheidung ist in genau dem hier geprüften Stundungsverfahren rechtlich ergangen" o.legallyIssuedInThisCase]

def Order.grantedFor (o : Order) (f : Forum) (l : Litigation) (b : Load) : Guard := .all [o.recorded f l b,
  .check "Genau diese Entscheidung hat im bezeichneten Umfang eine Stundung gewährt" (o.kind == .granted)]

def Order.stayed (o : Order) (f : Forum) (l : Litigation) (b : Load) : Guard := .all [o.grantedFor f l b,
  fact correspondingSource "Die Stundung wirkt im konkret geprüften Ausschnitt" o.remainsEffectiveForThisPortion]

structure PastStay where
  order : String
  portion : Portion
  began : Tick
  ended : Tick
  legallyEffectiveDuringThisPeriod : Evidence := .unknown
  deriving Repr

def PastStay.historicalInterest (p : PastStay) (o : Order) (f : Forum) (l : Litigation) (b : Load) : Guard := .all [
  o.grantedFor f l b,
  .check "Der frühere Stundungszeitraum betrifft genau den Beschluss und seinen Anspruchsteil"
    (p.order == o.decided.name && p.portion.same o.portion &&
      o.decided.atTime ≤ p.began && p.began < p.ended && p.ended ≤ b.right.claimant.estate.asOf),
  fact interestSource "Die damalige Stundung war in genau diesem Zeitraum rechtlich wirksam"
    p.legallyEffectiveDuringThisPeriod]

inductive SecurityTiming where
  | followingOrder
  | contingentOnGrant (motion : String) (legallyMaintainedAfterTheGrant : Evidence)
  | unknown | disputed
  deriving Repr

structure SecurityMotion where
  request : Motion
  order : String
  isAuthorizedForThisRequest : Evidence := .unknown
  timing : SecurityTiming := .followingOrder
  deriving Repr

def SecurityMotion.available (s : SecurityMotion) (o : Order) (f : Forum) (l : Litigation) (b : Load) : Guard := .all [
  o.stayed f l b,s.request.recorded b securitySource,
  .check "Sicherheitsantrag betrifft dieselbe Stundung, zuständige Stelle und Forderungsposition"
    (s.order == o.decided.name && s.request.portion.same o.portion && s.request.court == o.onMotion.court &&
       s.request.procedure == o.onMotion.procedure),
  (match s.timing with
   | .followingOrder => sequence o.decided s.request.filed securitySource "Der nachträgliche Sicherheitsantrag folgt auf den Stundungsbeschluss"
   | .contingentOnGrant m maintained => .all [
       .check "Der bedingte Sicherungsantrag ist an die Bewilligung genau dieses Stundungsantrags geknüpft"
         (m == o.onMotion.filed.name),
       sequence s.request.filed o.decided securitySource "Der bedingte Sicherungsantrag ist vor der ihn auslösenden Bewilligung gestellt",
       sameFilingAgrees s.request.filed o.onMotion.filed securitySource,
       fact securitySource "Der bedingte Sicherungsantrag ist seit der Bewilligung prozessual wirksam"
         maintained]
   | .unknown => gap securitySource "Der spätere oder bedingte Sicherheitsantrag ist dem Verfahrensablauf zeitlich zugeordnet"
   | .disputed => fact securitySource "Zeitliche Voraussetzungen des konkret bezeichneten Sicherheitsantrags sind streitig" .disputed),
  fact securitySource "Der konkret benannte Antragsteller ist zu diesem Sicherheitsantrag berechtigt" s.isAuthorizedForThisRequest]

structure ChangedCircumstances where
  request : Motion
  originalDecision : String
  finality : Occurrence
  change : Occurrence
  legallyFinalForThisDecision : Evidence := .unknown
  materialChangeForThisDecision : Evidence := .unknown
  legallyEligibleToRequestChange : Evidence := .unknown
  deriving Repr

def ChangedCircumstances.available (c : ChangedCircumstances) (o : Order) (f : Forum) (l : Litigation) (b : Load) : Guard := .all [
  o.recorded f l b,c.request.recorded b changeSource,
  .check "Rechtskraft und Änderungsantrag sind dem genauen Gericht, Verfahren und Umfang der früheren Entscheidung zugeordnet"
    (c.originalDecision == o.decided.name && c.request.portion.same o.portion && c.request.court == o.onMotion.court &&
      c.request.procedure == o.onMotion.procedure && !c.finality.name.isEmpty && !c.change.name.isEmpty),
  c.finality.observed b.right.claimant.estate.asOf "Rechtskraft gerade dieser Entscheidung" [changeSource],
  c.change.observed b.right.claimant.estate.asOf "Spätere Veränderung der maßgeblichen Verhältnisse" [changeSource],
  sequence o.decided c.finality changeSource "Die festgestellte Rechtskraft betrifft die ergangene Entscheidung",
  sequence o.decided c.change changeSource "Die konkrete wesentliche Änderung folgt auf die frühere Entscheidung",
  sequence c.finality c.request.filed changeSource "Bei diesem Änderungsantrag ist die frühere Entscheidung bereits rechtskräftig",
  sequence c.change c.request.filed changeSource "Der Änderungsantrag folgt auf die wesentliche Veränderung",
  if c.finality.name == c.change.name && c.finality.established == .yes && c.change.established == .yes && c.finality.atTime != c.change.atTime then
    fact changeSource "Rechtskraft und Veränderung benutzen dieselbe Ereigniskennung mit zwei Daten" .disputed
  else .top,
  fact changeSource "Die frühere Entscheidung ist in diesem Umfang rechtskräftig" c.legallyFinalForThisDecision,
  fact changeSource "Die nachträgliche Veränderung ist für genau diese Entscheidung wesentlich" c.materialChangeForThisDecision,
  fact changeSource "Der Antragsteller kann die Abänderung der konkreten Entscheidung verlangen" c.legallyEligibleToRequestChange]

structure Review where
  load : Load
  hardship : Balance
  forum : Forum
  litigation : Litigation := .unknown
  request : Option Motion := none
  ruling : Option Order := none
  security : Option SecurityMotion := none
  modification : Option ChangedCircumstances := none

def Review.findings (r : Review) (past : Option PastStay := none) : List (Branch String) :=
  let b := r.load
  let subject := b.right.subject
  let forum := r.forum.probateCourt
  let atTime := some b.account.measuredAt
  let coordinated := match r.request,r.ruling with
    | some m,some o => if m.portion.scope == o.onMotion.portion.scope then
        sameFilingAgrees m.filed o.onMotion.filed correspondingSource
      else .top
    | _,_ => .top
  let linkedMotion := r.request.orElse (fun () => r.ruling.map (·.onMotion))
  let application := r.request.elim (gap litigationSource "Ein konkreter Antrag ist gestellt") (fun m => .all [
    coordinated,r.forum.validApplication m r.litigation b,
    .check "Den Antrag auf Stundung stellt der für diese Forderung haftende Erbe" (m.applicant == b.right.debtor.person)])
  let validOrder := r.ruling.elim (gap correspondingSource "Eine wirksame Stundungsentscheidung ist für die Forderung erfasst")
    (fun o => .all [coordinated,o.stayed r.forum r.litigation b])
  let deferred := r.ruling.elim subject (fun o => subject ++ " · " ++ o.portion.label ++ " · " ++ o.decided.name)
  let court := r.ruling.elim forum (·.onMotion.court)
  let secured := match r.security,r.ruling with
    | some s,some o => .all [coordinated,s.available o r.forum r.litigation b]
    | _,_ => gap securitySource "Stundungsbeschluss und hierzu gestellter Sicherungsantrag sind erfasst"
  let change := match r.modification,r.ruling with
    | some c,some o => .all [coordinated,c.available o r.forum r.litigation b]
    | _,_ => gap changeSource "Eine rechtskräftige Vorentscheidung und der konkrete Änderungsantrag sind zugeordnet"
  let referred id s outcome branchSource source guard t : Branch String :=
    ⟨id,[correspondingSource,branchSource,source],s,outcome,guard,t⟩
  [emit "2331a-heir-may-demand-deferment-for-undue-hardship" subject
    "Der Erbe kann Stundung dieses Pflichtteilsanspruchs verlangen, weil sofortige vollständige Erfüllung im konkret abgewogenen Fall eine unbillige Härte wäre."
    demandSource (r.hardship.rightToRequest b) atTime,
   emit "2331a-family-home-loss-is-the-described-hardship-factor" subject
    "Sofortige vollständige Erfüllung würde den Erben zur Aufgabe des belegten Familienheims zwingen."
    homeSource (.all [r.hardship.fullScope b,r.hardship.hardship.home]) atTime,
   emit "2331a-forced-sale-of-family-livelihood-is-the-described-hardship-factor" subject
    "Sofortige vollständige Erfüllung würde den Erben zur Veräußerung des Wirtschaftsguts zwingen, das die wirtschaftliche Lebensgrundlage seiner Familie bildet."
    assetSource (.all [r.hardship.fullScope b,r.hardship.hardship.livelihood]) atTime,
   emit "2331a-compulsory-beneficiary-interests-appropriately-included" subject
    "Die Interessen der konkret Pflichtteilsberechtigten sind für die Stundungsentscheidung angemessen berücksichtigt."
    interestBalanceSource (r.hardship.interests b) atTime,
   emit "2331a-named-probate-court-has-competence-in-undisputed-case" subject
    s!"Das bezeichnete Nachlassgericht {forum} ist für die Stundungsentscheidung über diese unbestrittene Forderung zuständig."
    courtSource (.all [coordinated,r.forum.caseCompetence r.litigation linkedMotion b]) atTime,
   referred "2331a-deferment-motion-placed-in-the-legally-assigned-procedure" subject
    "Der Antrag des Erben ist für die konkrete Forderung in dem Verfahren gestellt, das für die Stundungsentscheidung maßgeblich ist."
    correspondingLitigation litigationSource application (r.request.map (·.filed.atTime)),
   referred "2331a-actually-deferred-portion-bears-interest" deferred
    "Der Schuldner muss den durch die konkrete Entscheidung gestundeten Teil des Pflichtteils für die Dauer der Stundung verzinsen."
    correspondingInterest interestSource validOrder (r.ruling.map (·.decided.atTime)),
   referred "2331a-court-determines-interest-rate-and-payment-date" deferred
    s!"{court} bestimmt Höhe und Fälligkeit der Zinsen nach billigem Ermessen."
    correspondingInterest discretionInterestSource validOrder (r.ruling.map (·.decided.atTime)),
   referred "2331a-security-possible-on-the-bound-motion" deferred
    s!"{court} kann auf den konkret zugeordneten Antrag Sicherheit für diese gestundete Forderung anordnen."
    correspondingSecurity securitySource secured (r.security.map (·.request.filed.atTime)),
   referred "2331a-court-determines-kind-and-scope-of-security" deferred
    s!"{court} entscheidet bei diesem Antrag über Art und Umfang einer etwaigen Sicherheit nach billigem Ermessen."
    correspondingSecurity discretionSecuritySource secured (r.security.map (·.request.filed.atTime)),
   referred "2331a-final-order-may-be-reopened-on-material-change" deferred
    s!"{court} kann die konkret bezeichnete rechtskräftige Entscheidung auf den zugeordneten Antrag aufheben oder ändern."
    correspondingChange changeSource change (r.modification.map (·.request.filed.atTime))] ++
  match past,r.ruling with
  | some period,some order => [referred "2331a-historical-deferral-period-bears-interest" deferred
      s!"Der Erbe muss für den nachgewiesenen früheren Stundungszeitraum ab t={period.began} bis t={period.ended} den bezeichneten Anspruchsteil verzinsen."
      correspondingInterest interestSource (.all [coordinated,period.historicalInterest order r.forum r.litigation b]) (some period.ended)]
  | _,_ => []

namespace Examples

open CompulsoryShareTestamentaryBurden.Examples (load)

private def bank := "Amtsgericht Eichenwald, Nachlassgericht"
private def proceeding := "Nachlassverfahren ST31"
private def claimPart : Portion := ⟨scopeOf load,"Eine bezifferte Teilforderung ST31",150000,.yes⟩
private def fullBalance : Balance := ⟨scopeOf load,load.right.debtor.person,load.right.identity.originalCreditor,
  300000,.familyHome "Wohnhaus Heideweg" .yes .yes .yes,.yes,.yes⟩
private def assets : Balance := {fullBalance with hardship := .familyLivelihood "Werkstatt im Nachlass" .yes .yes .yes}
private def otherHardship : Balance := {fullBalance with
  hardship := .otherEstateAsset "Miteigentumsanteil an Flurstück 73" "Kurzfristiger Verlust wesentlicher Nutzungsrechte" .yes .yes}
private def absentHardship : Balance := {fullBalance with hardship := .none .yes}
private def openInterests : Balance := {fullBalance with interestsAppropriatelyConsidered := .unknown}
private def noEstateAsset : Balance := {fullBalance with hardship := .familyHome "Wohnhaus Heideweg" .no .yes .yes}
private def probateForum : Forum := ⟨scopeOf load,bank,.yes,.yes⟩
private def claimContested : Forum := {probateForum with claimUndisputedInThisScope := .no}
private def stayFile : Motion := ⟨claimPart,load.right.debtor.person,proceeding,bank,
  ⟨"Eingang Stundungsantrag A61",340,.yes⟩,.yes⟩
private def noLitigation : Litigation := .noRelevantLitigation (scopeOf load) stayFile.filed.name .yes
private def differentCourt := "Landgericht Eichenwald, Zivilkammer"
private def pendingInCourt : Litigation := .pending (scopeOf load) "Zivilverfahren G15" differentCourt
  ⟨"Anhängigkeit G17",325,.yes⟩ stayFile.filed.name .yes
private def pendingMotion : Motion := {stayFile with procedure := "Zivilverfahren G15",court := differentCourt}
private def courtOrder : Order := ⟨claimPart,.granted,stayFile,⟨"Stundungsbeschluss B77",353,.yes⟩,.yes,.yes⟩
private def rejected : Order := {courtOrder with kind := .denied}
private def securityFiling : Motion := {
  stayFile with
  applicant := load.right.identity.originalCreditor
  filed := ⟨"Eingang Sicherheitsantrag S91",360,.yes⟩}
private def securityRequest : SecurityMotion := ⟨securityFiling,courtOrder.decided.name,.yes,.followingOrder⟩
private def contingentRequest : SecurityMotion := {
  securityRequest with
  request.filed := stayFile.filed
  timing := .contingentOnGrant stayFile.filed.name .yes}
private def alienRequest : SecurityMotion := {securityRequest with request.portion.label := "Andere Teilforderung"}
private def changingCircumstances : ChangedCircumstances :=
  ⟨{stayFile with filed := ⟨"Zugeordneter Folgeantrag Ä75",392,.yes⟩},courtOrder.decided.name,
   ⟨"Rechtskraftvermerk K80",370,.yes⟩,⟨"Veränderte wirtschaftliche Verhältnisse D85",380,.yes⟩,.yes,.yes,.yes⟩
private def aliasesDecision : ChangedCircumstances := {changingCircumstances with change.name := courtOrder.decided.name}
private def earlierChange : ChangedCircumstances := {changingCircumstances with change.atTime := 337}
private def rulingReview : Review := ⟨load,fullBalance,probateForum,noLitigation,some stayFile,some courtOrder,
  some securityRequest,some changingCircumstances⟩
private def earlierCivilProceeding : Litigation := .pending (scopeOf load) "Zivilverfahren G15" differentCourt
  ⟨"Anhängigkeit G17",310,.yes⟩ stayFile.filed.name .yes
private def claimedWhole : Motion := {stayFile with portion.amount := 300000,portion.label := "Beanspruchte vollständige Stundung"}
private def distinctPart : Order := {courtOrder with portion.amount := 70000,portion.label := "Anders bezeichneter Ausschnitt"}
private def conflictingFilingReview : Review := {rulingReview with request := some {stayFile with filed.atTime := 343}}
private def otherContingentDate : SecurityMotion := {contingentRequest with request.filed.atTime := 342}
private def historical : PastStay := ⟨courtOrder.decided.name,claimPart,354,371,.yes⟩
private def noLonger : Review := {rulingReview with ruling := some {courtOrder with remainsEffectiveForThisPortion := .no}}
private def supported (r : Review) (target : String) (past : Option PastStay := none) : Bool :=
  (r.findings past).any (fun result => result.id == target && result.supported)
private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

set_option maxHeartbeats 75000000
set_option maxRecDepth 18000

theorem concretely_bound_estate_hardship_supports_a_request_with_assessed_creditor_interests :
    (fullBalance.rightToRequest load).established && fullBalance.hardship.home.established &&
    (assets.rightToRequest load).established && assets.hardship.livelihood.established &&
    (otherHardship.rightToRequest load).established && (noEstateAsset.rightToRequest load).established false &&
    (absentHardship.rightToRequest load).established false && openGuard (openInterests.rightToRequest load) := by decide +kernel

theorem an_actual_partial_deferral_and_pending_claim_proceedings_have_distinct_requirements :
    (probateForum.competence load).established && (claimContested.competence load).established false &&
    (claimContested.validApplication pendingMotion pendingInCourt load).established &&
    (claimContested.validApplication stayFile pendingInCourt load).established false &&
    (courtOrder.grantedFor probateForum noLitigation load).established &&
    (rejected.grantedFor probateForum noLitigation load).established false &&
    (({courtOrder with onMotion := claimedWhole}).grantedFor probateForum noLitigation load).established &&
    openGuard (distinctPart.grantedFor probateForum noLitigation load) &&
    (probateForum.caseCompetence earlierCivilProceeding (some pendingMotion) load).established false := by decide +kernel

theorem security_and_reopening_are_tied_to_the_decision_the_portion_and_evidenced_procedure :
    (securityRequest.available courtOrder probateForum noLitigation load).established &&
    (contingentRequest.available courtOrder probateForum noLitigation load).established &&
    (alienRequest.available courtOrder probateForum noLitigation load).established false &&
    (changingCircumstances.available courtOrder probateForum noLitigation load).established &&
    (changingCircumstances.available rejected probateForum noLitigation load).established &&
    (earlierChange.available courtOrder probateForum noLitigation load).established false &&
    disputed (aliasesDecision.available courtOrder probateForum noLitigation load) := by decide +kernel

theorem interest_requires_effective_deferment_and_a_single_filing_cannot_have_two_dates :
    !(supported noLonger "2331a-actually-deferred-portion-bears-interest") &&
    supported noLonger "2331a-historical-deferral-period-bears-interest" (some historical) &&
    !(supported conflictingFilingReview "2331a-deferment-motion-placed-in-the-legally-assigned-procedure") &&
    !(supported conflictingFilingReview "2331a-actually-deferred-portion-bears-interest") &&
    disputed (otherContingentDate.available courtOrder probateForum noLitigation load) := by decide +kernel

private def row (id description : String) (r : Review) (past : Option PastStay := none) : PackageCase :=
  ⟨"CSDM-" ++ id,description,r.findings past,some load.right.claimant.estate.asOf,[],
   ["Die Beurteilung der unbilligen Härte und das billige Ermessen erfolgen als rechtliche Feststellungen beziehungsweise als offene gerichtliche Entscheidung."]⟩

def cases : List PackageCase := [
  row "FAMILY-HOME-UNDUE-HARDSHIP" "Für die bezifferte Pflichtteilsforderung gegen die Erbin würde sofortige vollständige Zahlung die Aufgabe des Familienheims auslösen. Die Gläubigerinteressen sind konkret abgewogen." rulingReview,
  row "FAMILY-LIVELIHOOD" "Die sofortige Erfüllung zwingt zur Veräußerung der nachgewiesenen wirtschaftlichen Lebensgrundlage der Familie. Der Stundungsantrag hat eine eigene, nachvollziehbare Grundlage." {rulingReview with hardship := assets,ruling := none,security := none,modification := none},
  row "OPEN-CREDITOR-INTERESTS" "Die drohende Aufgabe des Familienheims ist belegt, die Interessen der Pflichtteilsberechtigten sind noch nicht bewertet." {rulingReview with hardship := openInterests,ruling := none,security := none,modification := none},
  row "NOT-AN-ESTATE-ASSET" "Die Familie bewohnt ein Haus, doch das bezeichnete Haus gehört nach dem rechtlichen Befund nicht zum Nachlass." {rulingReview with hardship := noEstateAsset,ruling := none,security := none,modification := none},
  row "NO-ESTATE-HARDSHIP" "Eine nachlassbezogene Härte ist nach den Feststellungen ausgeschlossen." {rulingReview with hardship := absentHardship,ruling := none,security := none,modification := none},
  row "CONTESTED-CLAIM-OWN-LITIGATION" "Die Forderung ist bestritten. Der Antrag wird im bereits anhängigen Zivilverfahren über genau diese Forderung angebracht." {rulingReview with forum := claimContested,litigation := pendingInCourt,request := some pendingMotion,ruling := none,security := none,modification := none},
  row "CONTESTED-CLAIM-WRONG-PROCEEDING" "Während dieses bereits anhängigen Verfahrens reicht die Erbin den Stundungsantrag für dieselbe Forderung gesondert beim Nachlassgericht ein." {rulingReview with forum := claimContested,litigation := pendingInCourt,ruling := none,security := none,modification := none},
  row "UNDISPUTED-BUT-ALREADY-PENDING" "Die Forderung ist unbestritten, doch derselbe Rechtsstreit ist bereits zum Bewertungszeitpunkt anhängig. Die Erbin reicht den Antrag in genau diesem Zivilverfahren ein." {rulingReview with litigation := earlierCivilProceeding,request := some pendingMotion,ruling := none,security := none,modification := none},
  row "SECURITY-REQUEST-CONTINGENT-ON-ORDER" "Die Gläubigerin beantragt Sicherheit bedingt auf die Bewilligung dieser Stundung. Die spätere Bewilligung löst den zugeordneten Antrag aus." {rulingReview with security := some contingentRequest,modification := none},
  row "SAME-FILING-CONTINGENT-SECURITY-TWO-DATES" "Der bedingte Sicherungsantrag und der Stundungsantrag sind als derselbe tatsächliche Eingang ausgewiesen, doch mit zwei gesicherten verschiedenen Zeitpunkten." {rulingReview with security := some otherContingentDate,modification := none},
  row "SECURITY-OTHER-PORTION" "Der Antrag auf Sicherheit gehört zu einem anderen Teil der Forderung als die in der Akte zugeordnete tatsächliche Stundung." {rulingReview with security := some alienRequest,modification := none},
  row "ORDER-NAMES-DIFFERENT-PART" "Die Entscheidung bezeichnet einen anderen Teil der Forderung als der ursprüngliche Teilantrag. Die Zugehörigkeit dieses geringeren Betrags zum beantragten Ausschnitt ist ungeklärt." {rulingReview with ruling := some distinctPart,security := none,modification := none},
  row "COURT-AND-MOTION-DIFFER-ON-FILING-DATE" "Der Eingang desselben Stundungsantrags ist in der Antragsschrift und der verbundenen gerichtlichen Akte mit zwei belegten Zeitpunkten verknüpft." conflictingFilingReview,
  row "ENDED-DEFERRAL-HISTORICAL-INTEREST" "Die konkrete Stundung ist beendet, war aber im ausdrücklich nachgewiesenen früheren Zeitraum rechtlich wirksam." noLonger (some historical),
  row "FINAL-REFUSAL-REVIEWABLE" "Das Gericht hatte die Stundung abgelehnt. Nach der Entscheidung ändern sich die Verhältnisse wesentlich. Der Änderungsantrag betrifft dieselbe rechtskräftig gewordene Ablehnung." {rulingReview with ruling := some rejected,security := none},
  row "CIRCUMSTANCE-PRECEDES-ORDER" "Der ausdrücklich belegte tatsächliche Umstand lag vor der konkret zugeordneten in Rechtskraft erwachsenen Entscheidung vor." {rulingReview with modification := some earlierChange},
  row "CONTRADICTORY-COURT-EVENTS" "Dieselbe Aktenkennung bezeichnet die frühere Entscheidung und die behauptete spätere Änderung der Verhältnisse." {rulingReview with modification := some aliasesDecision}]

end Examples

def package : Package := ⟨"compulsory-share-deferment","Stundung des Pflichtteils nach § 2331a BGB",Examples.cases⟩

end GermanLegalLean.BGB.CompulsoryShareDeferment
