import GermanLegalLean.Statutes.BGB.AccruedGainsCredit

namespace GermanLegalLean.BGB.AccruedGainsJudicialRelief

open FamilySupport AccruedGainsClaim AccruedGainsCredit
open KinshipAndParentage (Event)
open Std.Internal (Rat)

abbrev inequitySource := "bgb.1381.1.1.performance-may-be-refused-for-gross-inequity"
abbrev neglectSource := "bgb.1381.2.1.persistent-culpable-neglect-as-indication"
abbrev staySource := "bgb.1382.1.1.court-stays-undisputed-claim-on-motion-when-payment-untimely"
abbrev childrenSource := "bgb.1382.1.2.lasting-harm-to-joint-children-makes-payment-untimely"
abbrev interestSource := "bgb.1382.2.1.stayed-claim-bears-interest"
abbrev securitySource := "bgb.1382.3.1.court-can-order-security-on-motion"
abbrev discretionInterestSource := "bgb.1382.4.1.court-determines-amount-and-due-date-of-interest"
abbrev discretionSecuritySource := "bgb.1382.4.1.court-determines-kind-and-extent-of-security"
abbrev litigationSource := "bgb.1382.5.1.stay-motion-in-the-pending-claim-litigation"
abbrev changeSource := "bgb.1382.6.1.court-can-change-final-order-on-material-change"

inductive ClaimBase where
  | basic (c : ClaimReview)
  | afterCredit (c : CreditCalculation)
  deriving Repr

def ClaimBase.review : ClaimBase → ClaimReview
  | .basic c => c
  | .afterCredit c => c.underlying

def ClaimBase.amount : ClaimBase → Option Rat
  | .basic c => c.payable
  | .afterCredit c => c.remaining

def ClaimBase.asOf (b : ClaimBase) : Tick := b.review.debtor.schedule.regime.marriage.asOf

structure Portion where
  claim : String
  label : String
  amount : Rat
  stillOutstandingToThisExtent : Evidence := .unknown
  deriving Repr

def Portion.measured (p : Portion) (b : ClaimBase) (source : String) : Guard := .all [
  b.review.bound source,
  .check "Forderungsidentität und der geprüfte Teil sind konkret bezeichnet, sein Betrag ist positiv"
    (p.claim == b.review.id && !p.label.isEmpty && 0 < p.amount),
  (match b.amount with
  | some total => .check s!"Forderungsteil ({p.amount}) überschreitet die berechnete Forderung ({total}) nicht"
      (p.amount ≤ total)
  | none => gap source "Der Betrag der konkret zugeordneten Ausgleichsforderung ist berechnet")]

def Portion.bound (p : Portion) (b : ClaimBase) (source : String) : Guard := .all [
  p.measured b source,
  fact source "Dieser Teil der Ausgleichsforderung ist im Prüfzeitpunkt offen" p.stillOutstandingToThisExtent]

def Portion.subject (p : Portion) (b : ClaimBase) : String := b.review.subject ++ " / " ++ p.label

structure GrossInequity where
  portion : Portion
  debtor : String
  grosslyUnfairInThisExtent : Evidence := .unknown
  creditorInThisRelationshipNeglectedEconomicDutiesOverTime : Evidence := .unknown
  neglectWasCulpable : Evidence := .unknown
  deriving Repr

def GrossInequity.refusal (g : GrossInequity) (b : ClaimBase) : Guard := .all [
  g.portion.bound b inequitySource,
  .check "Die Verweigerungsbefugnis wird für den Schuldner der geprüften Forderung beurteilt"
    (g.debtor == b.review.debtor.schedule.scope.person),
  fact inequitySource "Erfüllung wäre unter den konkreten Umständen im bezeichneten Umfang grob unbillig"
    g.grosslyUnfairInThisExtent]

def GrossInequity.indication (g : GrossInequity) (b : ClaimBase) : Guard := .all [
  g.portion.bound b neglectSource,
  .check "Verweigerungsprüfung betrifft den Schuldner dieser Forderung"
    (g.debtor == b.review.debtor.schedule.scope.person),
  (match b.review.creditor.gain,b.review.debtor.gain with
  | some lower,some greater => .check "Die dokumentierten Pflichtverletzungen betreffen den Ehegatten mit dem geringeren Zugewinn"
      (lower < greater)
  | _,_ => gap neglectSource "Die Zugewinne beider Ehegatten sind für den gesetzlichen Beispielsfall beurteilt"),
  fact neglectSource "Der andere Ehegatte erfüllte über längere Zeit die wirtschaftlichen Verpflichtungen aus dieser Ehe nicht"
    g.creditorInThisRelationshipNeglectedEconomicDutiesOverTime,
  fact neglectSource "Diese Verletzung der ehelichen wirtschaftlichen Verpflichtungen war schuldhaft" g.neglectWasCulpable]

def GrossInequity.rules (g : GrossInequity) (b : ClaimBase) : List (Branch String) :=
  [emit "leistungsverweigerung-im-umfang-grober-unbilligkeit" (g.portion.subject b)
    "Der Schuldner kann die Erfüllung im festgestellten Ausmaß der groben Unbilligkeit verweigern."
    [inequitySource] (g.refusal b) none,
   emit "schuldhafte-laengerfristige-verletzung-als-unbilligkeitsgrund" (g.portion.subject b)
    "Die festgestellte längerfristige und schuldhafte Verletzung wirtschaftlicher Verpflichtungen kann die Bewertung als grob unbillig tragen."
    [neglectSource] (g.indication b) none]

structure Motion where
  portion : Portion
  id : String
  applicant : String
  procedure : String
  filed : Event
  legallyFiledAtCompetentFamilyCourt : Evidence := .unknown
  deriving Repr

def Motion.process (m : Motion) (b : ClaimBase) (expected source : String) : Guard := .all [
  .check "Der Antrag bezeichnet den konkreten Antragsteller und Verfahrensvorgang"
    (m.applicant == expected && !m.id.isEmpty && !m.procedure.isEmpty),
  m.filed.byCutoff source "Der Antrag ist bis zum Prüfzeitpunkt eingereicht" b.asOf,
  fact source "Der Antrag ist für diesen Umfang beim zuständigen Familiengericht prozessual wirksam gestellt"
    m.legallyFiledAtCompetentFamilyCourt]

def Motion.filedBy (m : Motion) (b : ClaimBase) (expected source : String) : Guard :=
  .all [m.portion.bound b source,m.process b expected source]

inductive Litigation where
  | noneForThisPortion (reviewed : Evidence)
  | pending (claim portion procedure : String) (since : Event) (legallyPendingWhenMotionFiled : Evidence)
  | unknown | disputed
  deriving Repr

def Litigation.procedureFits (l : Litigation) (m : Motion) (source : String) : Guard :=
  match l with
  | .noneForThisPortion .yes => .top
  | .noneForThisPortion .disputed | .disputed => fact source "Der anhängige Streit ist streitig zugeordnet" .disputed
  | .noneForThisPortion _ | .unknown => gap source "Ein für diesen Forderungsteil maßgebliches anhängiges Verfahren ist geprüft"
  | .pending claim portion procedure pendingSince analyzed =>
    if claim != m.portion.claim || portion != m.portion.label || procedure.isEmpty then
      gap source "Der Streit über genau diesen Forderungsteil ist dem Antrag zugeordnet"
    else if pendingSince.occurred == .disputed || analyzed == .disputed then
      fact source "Eintritt oder Fortbestand der Anhängigkeit ist für den konkreten Antrag streitig" .disputed
    else match pendingSince.time,m.filed.time with
      | some began,some filing =>
        let fits := Guard.check "Der Antrag ist in gerade diesem Rechtsstreit über die Ausgleichsforderung gestellt"
          (m.procedure == procedure)
        if analyzed == .yes && (pendingSince.occurred == .no || (pendingSince.occurred == .yes && filing < began)) then
          fact source "Angaben zum Beginn der Anhängigkeit und zur bereits eingetretenen Anhängigkeit widersprechen sich" .disputed
        else if pendingSince.occurred == .yes && filing < began then .top
        else if pendingSince.occurred == .yes && analyzed == .yes then fits
        else if analyzed == .no then gap source "Ein anderweitiger anhängiger Streit über diesen Forderungsteil ist geprüft"
        else .any [fits,gap source "Wirksamer Beginn und rechtlicher Fortbestand der Anhängigkeit sind geprüft"]
      | _,_ => gap source "Anhängigkeit und Zeitpunkt des Antrags sind dem Verfahrensablauf zugeordnet"

inductive ChildHarm where
  | housing (expectedLastingDeterioration : Evidence)
  | otherLivingConditions (circumstance : String) (expectedLastingDeterioration : Evidence)
  | notEstablished (confirmedAbsent : Evidence)
  | unknown | disputed
  deriving Repr

structure ChildReview where
  child : String
  jointChildOfBothSpouses : Evidence := .unknown
  harm : ChildHarm
  deriving Repr

def ChildReview.untimely (c : ChildReview) (b : ClaimBase) : Guard := .all [
  .check "Gemeinschaftliches Kind ist konkret bezeichnet und von beiden Beteiligten verschieden"
    (!c.child.isEmpty && c.child != b.review.debtor.schedule.scope.person && c.child != b.review.creditor.schedule.scope.person),
  fact childrenSource "Das Kind ist gemeinschaftliches Kind der beiden Ehegatten" c.jointChildOfBothSpouses,
  match c.harm with
  | .housing e => fact childrenSource "Sofortige Zahlung würde die Wohnverhältnisse dieses Kindes nachhaltig verschlechtern" e
  | .otherLivingConditions condition e => .all [
    .check "Betroffene sonstige Lebensverhältnisse des Kindes sind konkret bezeichnet" !condition.isEmpty,
    fact childrenSource "Sofortige Zahlung würde die bezeichneten sonstigen Lebensverhältnisse nachhaltig verschlechtern" e]
  | .notEstablished .yes => fact childrenSource "Nachhaltige Verschlechterung der Lebensverhältnisse dieses Kindes tritt ein" .no
  | .notEstablished .disputed | .disputed => fact childrenSource "Die nachhaltigen Auswirkungen auf dieses Kind sind streitig" .disputed
  | _ => gap childrenSource "Nachhaltige Verschlechterung der Lebensverhältnisse dieses Kindes ist bewertet"]

structure StayReview where
  motion : Motion
  litigation : Litigation
  undisputedByDebtorToThisExtent : Evidence := .unknown
  creditorInterestsConsidered : Evidence := .unknown
  paymentOtherwiseUntimely : Evidence := .unknown
  children : List ChildReview := []
  affectedChildrenReviewed : Evidence := .unknown
  deriving Repr

def StayReview.childGround (r : StayReview) (b : ClaimBase) : Guard :=
  let reviewed := Guard.any (r.children.map (·.untimely b))
  if reviewed.established false && r.affectedChildrenReviewed != .yes then
    if r.affectedChildrenReviewed == .disputed then fact childrenSource "Feststellungen zu gemeinschaftlichen Kindern sind streitig" .disputed
    else gap childrenSource "Weitere erhebliche Auswirkungen auf gemeinschaftliche Kinder sind geprüft"
  else reviewed

def StayReview.available (r : StayReview) (b : ClaimBase) : Guard := .all [
  r.motion.filedBy b b.review.debtor.schedule.scope.person staySource,
  r.litigation.procedureFits r.motion litigationSource,
  fact staySource "Der Schuldner bestreitet die Ausgleichsforderung im bezeichneten Umfang nicht" r.undisputedByDebtorToThisExtent,
  .any [.all [
    fact staySource "Die Interessen gerade dieses Gläubigers wurden in die Prüfung der sofortigen Zahlung einbezogen"
      r.creditorInterestsConsidered,
    fact staySource "Die sofortige Zahlung würde nach den sonstigen konkreten Umständen zur Unzeit erfolgen"
      r.paymentOtherwiseUntimely],r.childGround b]]

def StayReview.rules (r : StayReview) (b : ClaimBase) : List (Branch String) :=
  [emit "familiengericht-stundet-ausgleichsforderung-in-diesem-umfang" (r.motion.portion.subject b)
    "Auf den zugeordneten Antrag stundet das Familiengericht unter den festgestellten Voraussetzungen diesen Teil der Ausgleichsforderung."
    [staySource] (r.available b) r.motion.filed.time,
   emit "sofortige-zahlung-beeintraechtigt-gemeinschaftliche-kinder-nachhaltig" (r.motion.portion.subject b)
    "Die nachhaltige Verschlechterung der Wohn- oder sonstigen Lebensverhältnisse eines gemeinschaftlichen Kindes begründet die Zahlung zur Unzeit."
    [childrenSource] (.all [r.motion.portion.bound b childrenSource,r.childGround b]) none,
   emit "stundungsantrag-im-anhaengigen-rechtsstreit-geprueft" (r.motion.portion.subject b)
    "Die für den Stundungsantrag einschlägige Zuordnung zum Rechtsstreit ist erfüllt."
    [litigationSource] (.all [r.motion.filedBy b b.review.debtor.schedule.scope.person litigationSource,
      r.litigation.procedureFits r.motion litigationSource]) r.motion.filed.time]

structure StayOrder where
  portion : Portion
  id : String
  decided : Event
  court : String
  legallyEffectiveDefermentOfThisPortion : Evidence := .unknown
  stillEffectiveInThisExtent : Evidence := .unknown
  deriving Repr

def StayOrder.recorded (o : StayOrder) (b : ClaimBase) (source : String) : Guard := .all [
  o.portion.bound b source,
  .check "Der Beschluss des bezeichneten Familiengerichts ist identifiziert"
    (!o.id.isEmpty && !o.court.isEmpty),
  o.decided.byCutoff source "Stundungsbeschluss für diesen Forderungsteil liegt bis zur Prüfung vor" b.asOf,
  fact source "Der wirksame Beschluss stundet diesen konkret bezeichneten Teil der Forderung"
    o.legallyEffectiveDefermentOfThisPortion]

def StayOrder.bound (o : StayOrder) (b : ClaimBase) (source : String) : Guard := .all [
  o.recorded b source,
  fact source "Die Stundung besteht im angegebenen Umfang am Prüfzeitpunkt" o.stillEffectiveInThisExtent]

def StayOrder.rules (o : StayOrder) (b : ClaimBase) : List (Branch String) :=
  [emit "gestundete-forderung-zu-verzinsen" (o.portion.subject b)
    "Der Schuldner muss den wirksam gestundeten Forderungsteil verzinsen."
    [interestSource] (o.bound b interestSource) o.decided.time,
   emit "familiengericht-bestimmt-zins-und-faelligkeit" (o.portion.subject b)
    "Über Höhe und Fälligkeit der Zinsen entscheidet das Familiengericht nach billigem Ermessen."
    [discretionInterestSource] (o.bound b discretionInterestSource) o.decided.time]

structure SecurityMotion where
  motion : Motion
  stayOrder : String
  applicantLegallyEligibleForThisMotion : Evidence := .unknown
  deriving Repr

def SecurityMotion.available (m : SecurityMotion) (o : StayOrder) (b : ClaimBase) : Guard := .all [
  o.bound b securitySource,
  .check "Sicherheitsverlangen betrifft denselben Beschluss und denselben Forderungsteil"
    (m.stayOrder == o.id && m.motion.portion.claim == o.portion.claim && m.motion.portion.label == o.portion.label &&
      m.motion.portion.amount == o.portion.amount && !m.motion.applicant.isEmpty),
  m.motion.filedBy b m.motion.applicant securitySource,
  fact securitySource "Der konkret bezeichnete Antragsteller ist zum Sicherheitsantrag befugt"
    m.applicantLegallyEligibleForThisMotion]

def SecurityMotion.rules (m : SecurityMotion) (o : StayOrder) (b : ClaimBase) : List (Branch String) :=
  [emit "familiengericht-kann-sicherheit-fuer-stundung-anordnen" (o.portion.subject b)
    "Das Familiengericht kann auf diesen Antrag für den wirksam gestundeten Forderungsteil eine Sicherheitsleistung anordnen."
    [securitySource] (m.available o b) m.motion.filed.time,
   emit "familiengericht-bestimmt-art-und-umfang-der-sicherheit" (o.portion.subject b)
    "Über Art und Umfang der Sicherheitsleistung entscheidet das Familiengericht nach billigem Ermessen."
    [discretionSecuritySource] (m.available o b) m.motion.filed.time]

structure ChangedCircumstances where
  originatingOrder : String
  priorFinal : Event
  motion : Motion
  change : Event
  materiallyDifferentFollowingDecision : Evidence := .unknown
  entitledMover : Evidence := .unknown
  deriving Repr

inductive DecisionKind where
  | deferment (granted : Bool)
  | interest | security
  deriving Repr

def DecisionKind.label : DecisionKind → String
  | .deferment true => "Bewilligung der Stundung"
  | .deferment false => "Ablehnung der Stundung"
  | .interest => "Zinsregelung"
  | .security => "Sicherheitsleistung"

structure PriorDecision where
  portion : Portion
  id : String
  decided : Event
  court : String
  kind : DecisionKind
  legallyIssuedForThisPartUnder1382 : Evidence := .unknown
  deriving Repr

def PriorDecision.recorded (o : PriorDecision) (b : ClaimBase) : Guard := .all [
  o.portion.measured b changeSource,
  .check "Die frühere familiengerichtliche Entscheidung ist identifiziert" (!o.id.isEmpty && !o.court.isEmpty),
  o.decided.byCutoff changeSource "Die konkret zugeordnete Entscheidung ist bis zum Prüfzeitpunkt ergangen" b.asOf,
  fact changeSource s!"Die Entscheidung über {o.kind.label} ist nach § 1382 in diesem Umfang rechtlich zugeordnet"
    o.legallyIssuedForThisPartUnder1382]

def StayOrder.toPriorDecision (o : StayOrder) : PriorDecision :=
  ⟨o.portion,o.id,o.decided,o.court,.deferment true,o.legallyEffectiveDefermentOfThisPortion⟩

def ChangedCircumstances.availableDecision (m : ChangedCircumstances) (o : PriorDecision) (b : ClaimBase) : Guard := .all [
  o.recorded b,
  .check "Änderungsantrag, belegte Rechtskraft und geänderter Umstand sind der gleichen früheren Entscheidung zugeordnet"
    (m.originatingOrder == o.id && m.motion.portion.claim == o.portion.claim &&
      m.motion.portion.label == o.portion.label && m.motion.portion.amount == o.portion.amount),
  m.motion.process b m.motion.applicant changeSource,
  m.priorFinal.byCutoff changeSource "Die ursprüngliche Entscheidung ist rechtskräftig" b.asOf,
  m.change.byCutoff changeSource "Die behauptete Veränderung ist bis zum Prüfzeitpunkt eingetreten" b.asOf,
  (match o.decided.time,m.change.time,m.priorFinal.time,m.motion.filed.time with
  | some decision,some change,some final,some filing =>
    .check "Die tatsächliche Veränderung folgt auf die Entscheidung und der Antrag folgt auf Veränderung und Rechtskraft"
      (decision < change && decision ≤ final && change ≤ filing && final ≤ filing)
  | _,_,_,_ => gap changeSource "Entscheidung, Rechtskraft, Veränderung und Folgeantrag sind zeitlich unterschieden"),
  fact changeSource "Diese nachträgliche Veränderung ist zum Umfang der ursprünglichen Entscheidung wesentlich"
    m.materiallyDifferentFollowingDecision,
  fact changeSource "Antragsteller ist für den Änderungsantrag zur konkreten Entscheidung befugt" m.entitledMover]

def ChangedCircumstances.decisionRule (m : ChangedCircumstances) (o : PriorDecision) (b : ClaimBase) : Branch String :=
  emit "familiengericht-kann-rechtskraeftige-stundungsentscheidung-aendern" (o.portion.subject b)
    "Das Familiengericht kann die zugeordnete rechtskräftige Entscheidung wegen der späteren wesentlichen Veränderung auf Antrag aufheben oder ändern."
    [changeSource] (m.availableDecision o b) m.motion.filed.time

def ChangedCircumstances.available (m : ChangedCircumstances) (o : StayOrder) (b : ClaimBase) : Guard :=
  m.availableDecision o.toPriorDecision b

def ChangedCircumstances.rule (m : ChangedCircumstances) (o : StayOrder) (b : ClaimBase) : Branch String :=
  m.decisionRule o.toPriorDecision b

end GermanLegalLean.BGB.AccruedGainsJudicialRelief
