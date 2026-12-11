import GermanLegalLean.Statutes.BGB.AvoidanceGrounds
import GermanLegalLean.Statutes.BGB.Deadlines
import GermanLegalLean.Statutes.BGB.Package
import Std.Time.Date.PlainDate

namespace GermanLegalLean.HGB.SeaPassengerClaims

open BGB (Branch Package PackageCase)
open BGB.AvoidanceGrounds (Moment)
open BGB.Deadlines (periodEnd)
open Std.Time (PlainDate)

-- § 545
abbrev capsSource := "hgb.545.1.caps-fall-away-for-qualified-fault"
abbrev contractCapSource := "hgb.545.1.contractual-caps-fall-away-too"
abbrev selfSource := "hgb.545.1.act-must-be-the-carriers-own"
abbrev intentSource := "hgb.545.1.intent-to-cause-such-damage"
abbrev recklessSource := "hgb.545.1.reckless-with-awareness-of-probable-damage"
-- § 546
abbrev performingSource := "hgb.546.1.1.third-party-performing-carriage-is-liable-as-carrier"
abbrev extensionSource := "hgb.546.1.2.extended-liability-binds-only-with-text-form-consent"
abbrev defencesSource := "hgb.546.2.1.performing-carrier-may-raise-the-carriers-defences"
abbrev jointSource := "hgb.546.3.1.carrier-and-performing-carrier-are-joint-debtors"
-- § 547
abbrev leuteSource := "hgb.547.1.1.persons-acting-in-their-duties-may-invoke-defences-and-limits"
abbrev crewSource := "hgb.547.1.2.crew-members-may-invoke-them-too"
abbrev barSource := "hgb.547.2.1.no-invocation-after-own-intent-or-recklessness"
abbrev jointPersonSource := "hgb.547.3.1.carrier-and-person-are-joint-debtors"
-- § 548
abbrev exclusiveSource := "hgb.548.1.claims-only-on-the-basis-of-this-subsection"
-- § 549
abbrev presumptionSource := "hgb.549.1.1.untimely-notice-presumes-undamaged-receipt"
abbrev jointExamSource := "hgb.549.1.2.joint-examination-replaces-notice"
abbrev nr1Source := "hgb.549.2.1.nr1.visible-cabin-damage-at-disembarkation"
abbrev nr2Source := "hgb.549.2.1.nr2.visible-other-damage-at-handover"
abbrev nr3Source := "hgb.549.2.1.nr3.hidden-damage-or-loss-within-15-days"
abbrev textFormSource := "hgb.549.3.1.notice-needs-text-form"
abbrev sendingSource := "hgb.549.3.2.timely-dispatch-suffices"
-- § 550
abbrev expirySource := "hgb.550.1.claim-expires-unless-sued-within-one-of-the-periods"
abbrev threeYearSource := "hgb.550.1.nr1.three-years-from-knowledge"
abbrev fiveYearSource := "hgb.550.1.nr2.five-years-from-disembarkation"
-- § 551
abbrev voidSource := "hgb.551.1.1.agreements-limiting-liability-before-the-event-are-void"
abbrev deductibleSource := "hgb.551.1.2.except-the-deductible-of-542-4"
-- § 552
abbrev lienSource := "hgb.552.1.1.carrier-has-a-lien-on-the-passengers-luggage-for-the-fare"
abbrev lienLastSource := "hgb.552.2.1.lien-exists-only-while-luggage-is-retained-or-deposited"

private def branch (subject : String) (t : Option Tick) (id : String) (sources : List String) (outcome : String)
    (g : Guard) : Branch String :=
  ⟨id, sources, subject, outcome, g, if g.established then t else none⟩

/-- Gemeinsamer Rahmen: Fall bezeichnet, gepinnter HGB-Stand gilt. -/
def sc (subject : String) (pinned : Evidence) (source : String) : Guard := .all [
  .check "Der Fall ist bezeichnet" (!subject.isEmpty),
  .fact "Der ausgewiesene HGB-Stand gilt für den geprüften Zeitpunkt" pinned [source]]

/-- Ende einer Frist von `n` Jahren oder Tagen nach den §§ 187, 188 BGB (Ereignisfrist). -/
def yearsEnd (start : BGB.Deadlines.Date) (n : Nat) : Option BGB.Deadlines.Date :=
  (periodEnd start .event (.years n)).toOption.map (·.lastDay)

def daysEnd (start : BGB.Deadlines.Date) (n : Nat) : Option BGB.Deadlines.Date :=
  (periodEnd start .event (.days n)).toOption.map (·.lastDay)

def notAfter (day : Option BGB.Deadlines.Date) (end_ : Option BGB.Deadlines.Date) : Bool :=
  match day, end_ with
  | some d, some e => (compare d e).isLE
  | _, _ => false

/-! ### § 545: Wegfall der Haftungsbeschränkung -/

structure Unlimited where
  subject : String
  atTime : Moment
  /-- Der Schaden ist auf die Handlung oder Unterlassung zurückzuführen. -/
  causal : Evidence := .unknown
  /-- Die Handlung stammt vom Beförderer selbst, nicht von Leuten, Besatzung oder dem ausführenden Beförderer. -/
  byCarrier : Evidence := .unknown
  intent : Evidence := .unknown
  reckless : Evidence := .unknown
  aware : Evidence := .unknown
  damage : Nat
  /-- Höchstbetrag nach den §§ 541, 542. -/
  limit : Nat
  /-- Im Personenbeförderungsvertrag vorgesehener Höchstbetrag. -/
  contractCap : Option Nat := none
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Unlimited.intentG (a : Unlimited) (s : String) : Guard :=
  .fact "Die Handlung geschah in der Absicht, einen solchen Schaden herbeizuführen" a.intent [s]

def Unlimited.recklessG (a : Unlimited) (s : String) : Guard := .all [
  .fact "Die Handlung geschah leichtfertig" a.reckless [s],
  .fact "Der Beförderer war sich bewusst, dass ein solcher Schaden mit Wahrscheinlichkeit eintreten werde" a.aware [s]]

def Unlimited.qualified (a : Unlimited) (s : String) : Guard := .all [
  sc a.subject a.pinnedVersionApplies s,
  .fact "Der Schaden ist auf die Handlung oder Unterlassung zurückzuführen" a.causal [s],
  .fact "Der Beförderer selbst hat gehandelt" a.byCarrier [s],
  .any [a.intentG s, a.recklessG s]]

def Unlimited.effectiveLimit (a : Unlimited) : Nat := min a.limit (a.contractCap.getD a.limit)

def Unlimited.payable (a : Unlimited) : Nat :=
  if (a.qualified capsSource).established then a.damage else min a.damage a.effectiveLimit

def Unlimited.selfG (a : Unlimited) : Guard := .all [
  sc a.subject a.pinnedVersionApplies selfSource,
  .fact "Der Beförderer selbst hat gehandelt" a.byCarrier [selfSource]]

def Unlimited.contractG (a : Unlimited) : Guard := .all [
  a.qualified contractCapSource,
  .check "Der Personenbeförderungsvertrag sieht einen Höchstbetrag vor" a.contractCap.isSome]

def Unlimited.findings (a : Unlimited) : List (Branch String) :=
  let b := branch a.subject a.atTime.tick?
  [b "caps" [capsSource] "Die Höchstbeträge der §§ 541 und 542 gelten nicht" (a.qualified capsSource),
   b "contract" [contractCapSource] "Auch der vertragliche Höchstbetrag gilt nicht" a.contractG,
   b "self" [selfSource] "Der Beförderer hat selbst gehandelt" a.selfG,
   b "intent" [intentSource] "Der Beförderer handelte in Schädigungsabsicht" (.all [a.qualified intentSource, a.intentG intentSource]),
   b "reckless" [recklessSource] "Der Beförderer handelte leichtfertig im Bewusstsein wahrscheinlichen Schadens"
     (.all [a.qualified recklessSource, a.recklessG recklessSource])]

/-! ### § 546: Ausführender Beförderer -/

structure Performing where
  subject : String
  atTime : Moment
  thirdPerforms : Evidence := .unknown
  thirdIsCarrier : Evidence := .unknown
  /-- Tod, Körperverletzung, Verlust, Beschädigung oder verspätete Aushändigung. -/
  coveredDamage : Evidence := .unknown
  duringPerformedPart : Evidence := .unknown
  extension : Evidence := .unknown
  textConsent : Evidence := .unknown
  carrierDefence : Evidence := .unknown
  carrierLiable : Evidence := .unknown
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Performing.liable (a : Performing) (s : String) : Guard := .all [
  sc a.subject a.pinnedVersionApplies s,
  .fact "Ein Dritter führt die Beförderung ganz oder teilweise aus" a.thirdPerforms [s],
  .deny (.fact "Der Dritte ist selbst der Beförderer" a.thirdIsCarrier [s]),
  .fact "Der Schaden betrifft Tod, Körperverletzung oder Gepäck des Fahrgasts" a.coveredDamage [s],
  .fact "Der Schaden entstand während der vom Dritten durchgeführten Beförderung" a.duringPerformedPart [s]]

def Performing.extensionBinds (a : Performing) : Guard := .all [
  a.liable extensionSource,
  .fact "Der Beförderer hat seine Haftung vertraglich erweitert" a.extension [extensionSource],
  .fact "Der ausführende Beförderer hat in Textform zugestimmt" a.textConsent [extensionSource]]

def Performing.extensionIneffective (a : Performing) : Guard := .all [
  a.liable extensionSource,
  .fact "Der Beförderer hat seine Haftung vertraglich erweitert" a.extension [extensionSource],
  .deny (.fact "Der ausführende Beförderer hat in Textform zugestimmt" a.textConsent [extensionSource])]

def Performing.defences (a : Performing) : Guard := .all [
  a.liable defencesSource,
  .fact "Dem Beförderer stehen Einwendungen oder Einreden aus dem Personenbeförderungsvertrag zu" a.carrierDefence [defencesSource]]

def Performing.joint (a : Performing) : Guard := .all [
  a.liable jointSource,
  .fact "Der Beförderer haftet für denselben Schaden" a.carrierLiable [jointSource]]

def Performing.findings (a : Performing) : List (Branch String) :=
  let b := branch a.subject a.atTime.tick?
  [b "liable" [performingSource] "Der ausführende Beförderer haftet, als wäre er der Beförderer" (a.liable performingSource),
   b "extension-binds" [extensionSource] "Die Haftungserweiterung wirkt gegen den ausführenden Beförderer" a.extensionBinds,
   b "extension-ineffective" [extensionSource] "Die Haftungserweiterung wirkt mangels Textformzustimmung nicht gegen ihn" a.extensionIneffective,
   b "defences" [defencesSource] "Der ausführende Beförderer kann die Einwendungen des Beförderers geltend machen" a.defences,
   b "joint" [jointSource] "Beförderer und ausführender Beförderer haften als Gesamtschuldner" a.joint]

/-! ### § 547: Haftung der Leute und der Schiffsbesatzung -/

structure Personal where
  subject : String
  atTime : Moment
  leute : Evidence := .unknown
  crew : Evidence := .unknown
  /-- Er wird wegen Tod, Körperverletzung oder Gepäckschaden eines Fahrgasts in Anspruch genommen. -/
  claimed : Evidence := .unknown
  inDuties : Evidence := .unknown
  intent : Evidence := .unknown
  reckless : Evidence := .unknown
  aware : Evidence := .unknown
  carrierResponsible : Evidence := .unknown
  personResponsible : Evidence := .unknown
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Personal.base (a : Personal) (s : String) (who : Evidence) (label : String) : Guard := .all [
  sc a.subject a.pinnedVersionApplies s,
  .fact "Er wird wegen Tod, Körperverletzung oder Gepäckschaden eines Fahrgasts in Anspruch genommen" a.claimed [s],
  .fact label who [s],
  .fact "Er hat in Ausübung seiner Verrichtungen gehandelt" a.inDuties [s]]

def Personal.severe (a : Personal) (s : String) : Guard := .any [
  .fact "Er handelte selbst vorsätzlich" a.intent [s],
  .all [.fact "Er handelte selbst leichtfertig" a.reckless [s],
        .fact "Er handelte im Bewusstsein wahrscheinlichen Schadens" a.aware [s]]]

def Personal.byLeute (a : Personal) : Guard :=
  a.base leuteSource a.leute "Er gehört zu den Leuten des Beförderers oder des ausführenden Beförderers"

def Personal.byCrew (a : Personal) : Guard :=
  a.base crewSource a.crew "Er ist Mitglied der Schiffsbesatzung"

def Personal.barred (a : Personal) : Guard := .all [
  sc a.subject a.pinnedVersionApplies barSource,
  .fact "Er wird wegen Tod, Körperverletzung oder Gepäckschaden eines Fahrgasts in Anspruch genommen" a.claimed [barSource],
  a.severe barSource]

def Personal.mayInvoke (a : Personal) : Guard := .all [.any [a.byLeute, a.byCrew], .deny a.barred]

def Personal.joint (a : Personal) : Guard := .all [
  sc a.subject a.pinnedVersionApplies jointPersonSource,
  .fact "Der Beförderer oder ausführende Beförderer ist für den Schaden verantwortlich" a.carrierResponsible [jointPersonSource],
  .fact "Die in Anspruch genommene Person ist für den Schaden verantwortlich" a.personResponsible [jointPersonSource]]

def Personal.findings (a : Personal) : List (Branch String) :=
  let b := branch a.subject a.atTime.tick?
  [b "leute" [leuteSource] "Die Person kann sich auf Einreden und Haftungsbeschränkungen berufen" a.byLeute,
   b "crew" [crewSource] "Das Besatzungsmitglied kann sich darauf berufen" a.byCrew,
   b "barred" [barSource] "Die Berufung auf die Haftungsbeschränkungen ist ausgeschlossen" a.barred,
   b "may-invoke" [leuteSource, crewSource, barSource] "Die Berufung steht der Person im Ergebnis zu" a.mayInvoke,
   b "joint" [jointPersonSource] "Beförderer und Person haften als Gesamtschuldner" a.joint]

/-! ### § 548: Konkurrierende Ansprüche -/

structure Exclusive where
  subject : String
  atTime : Moment
  coveredClaim : Evidence := .unknown
  againstCarrier : Evidence := .unknown
  otherBasis : Evidence := .unknown
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Exclusive.exclusive (a : Exclusive) : Guard := .all [
  sc a.subject a.pinnedVersionApplies exclusiveSource,
  .fact "Der Anspruch betrifft Tod, Körperverletzung oder Gepäck eines Fahrgasts" a.coveredClaim [exclusiveSource],
  .fact "Der Anspruch richtet sich gegen den Beförderer oder den ausführenden Beförderer" a.againstCarrier [exclusiveSource]]

def Exclusive.otherBarred (a : Exclusive) : Guard := .all [
  a.exclusive, .fact "Der Anspruch wird auf eine andere Rechtsgrundlage gestützt" a.otherBasis [exclusiveSource]]

def Exclusive.findings (a : Exclusive) : List (Branch String) :=
  let b := branch a.subject a.atTime.tick?
  [b "exclusive" [exclusiveSource] "Der Anspruch besteht nur nach den Vorschriften dieses Unterabschnitts" a.exclusive,
   b "other-basis" [exclusiveSource] "Eine andere Anspruchsgrundlage ist ausgeschlossen" a.otherBarred]

/-! ### § 549: Schadensanzeige -/

inductive Kind where | cabin | other deriving Repr, DecidableEq

inductive Damage where | visible | hidden | lost deriving Repr, DecidableEq

structure Notice where
  subject : String
  atTime : Moment
  kind : Kind
  damage : Damage
  /-- Ein Verlust oder eine Beschädigung des Gepäcks wird geltend gemacht. -/
  claimsLoss : Evidence := .unknown
  /-- Ausschiffung (äußerlich erkennbare Beschädigung von Kabinengepäck), Aushändigung (anderes Gepäck)
      oder bei Verborgenem und Verlust der Tag der Ausschiffung, Aushändigung oder Soll-Aushändigung. -/
  refDay : BGB.Deadlines.Date
  sentDay : Option BGB.Deadlines.Date := none
  receivedDay : Option BGB.Deadlines.Date := none
  textForm : Evidence := .unknown
  jointExam : Evidence := .unknown
  pinnedVersionApplies : Evidence := .unknown

def Notice.deadline (a : Notice) : Option BGB.Deadlines.Date :=
  match a.damage with
  | .visible => some a.refDay
  | _ => daysEnd a.refDay 15

def Notice.inTime (a : Notice) : Bool := notAfter a.sentDay a.deadline

def Notice.rule (a : Notice) (s : String) (applies : Bool) (label : String) : Guard := .all [
  sc a.subject a.pinnedVersionApplies s,
  .check label applies,
  .check "Die Anzeige wurde spätestens am Fristtag abgesendet" a.inTime]

def Notice.nr1 (a : Notice) : Guard :=
  a.rule nr1Source (a.kind == .cabin && a.damage == .visible) "Äußerlich erkennbare Beschädigung von Kabinengepäck"

def Notice.nr2 (a : Notice) : Guard :=
  a.rule nr2Source (a.kind == .other && a.damage == .visible) "Äußerlich erkennbare Beschädigung anderen Gepäcks"

def Notice.nr3 (a : Notice) : Guard :=
  a.rule nr3Source (a.damage != .visible) "Äußerlich nicht erkennbare Beschädigung oder Verlust (15 Tage)"

def Notice.textFormG (a : Notice) : Guard := .all [
  sc a.subject a.pinnedVersionApplies textFormSource,
  .fact "Die Schadensanzeige liegt in Textform vor" a.textForm [textFormSource]]

def Notice.timely (a : Notice) : Guard := .all [a.textFormG, .any [a.nr1, a.nr2, a.nr3]]

def Notice.sending (a : Notice) : Guard := .all [
  sc a.subject a.pinnedVersionApplies sendingSource,
  .check "Die Anzeige wurde rechtzeitig abgesendet" a.inTime,
  .check "Sie ist erst nach Fristende zugegangen" (match a.receivedDay, a.deadline with
    | some r, some d => (compare r d).isGT
    | _, _ => false)]

def Notice.jointExamG (a : Notice) : Guard := .all [
  sc a.subject a.pinnedVersionApplies jointExamSource,
  .fact "Der Zustand wurde bei Empfang gemeinsam festgestellt oder geprüft" a.jointExam [jointExamSource]]

def Notice.presumption (a : Notice) : Guard := .all [
  sc a.subject a.pinnedVersionApplies presumptionSource,
  .fact "Ein Verlust oder eine Beschädigung des Gepäcks wird geltend gemacht" a.claimsLoss [presumptionSource],
  .deny (.fact "Der Zustand wurde gemeinsam festgestellt oder geprüft" a.jointExam [presumptionSource]),
  .deny a.timely]

def Notice.findings (a : Notice) : List (Branch String) :=
  let b := branch a.subject a.atTime.tick?
  [b "nr1" [nr1Source] "Die Anzeige ist bis zur Ausschiffung rechtzeitig" a.nr1,
   b "nr2" [nr2Source] "Die Anzeige ist bis zur Aushändigung rechtzeitig" a.nr2,
   b "nr3" [nr3Source] "Die Anzeige ist binnen 15 Tagen rechtzeitig" a.nr3,
   b "text-form" [textFormSource] "Die Schadensanzeige wahrt die Textform" a.textFormG,
   b "sending" [sendingSource] "Die rechtzeitige Absendung genügt trotz späten Zugangs" a.sending,
   b "joint-exam" [jointExamSource] "Eine Anzeige ist wegen gemeinsamer Feststellung entbehrlich" a.jointExamG,
   b "presumption" [presumptionSource] "Es wird vermutet, dass der Fahrgast das Gepäck unbeschädigt erhalten hat" a.presumption]

/-! ### § 550: Erlöschen -/

structure Expiry where
  subject : String
  atTime : Moment
  covered : Evidence := .unknown
  /-- Tag, an dem der Gläubiger Kenntnis hatte oder normalerweise hätte haben müssen. -/
  knowledge : BGB.Deadlines.Date
  disembarkation : BGB.Deadlines.Date
  /-- Tag, an dem die Ausschiffung hätte erfolgen sollen. -/
  dueDisembarkation : Option BGB.Deadlines.Date := none
  suit : Option BGB.Deadlines.Date := none
  pinnedVersionApplies : Evidence := .unknown

def Expiry.fiveStart (a : Expiry) : BGB.Deadlines.Date :=
  match a.dueDisembarkation with
  | some d => if (compare d a.disembarkation).isGT then d else a.disembarkation
  | none => a.disembarkation

def Expiry.end3 (a : Expiry) := yearsEnd a.knowledge 3
def Expiry.end5 (a : Expiry) := yearsEnd a.fiveStart 5

def Expiry.within3 (a : Expiry) : Guard := .all [
  sc a.subject a.pinnedVersionApplies threeYearSource,
  .fact "Der Anspruch betrifft Tod, Körperverletzung oder Gepäck" a.covered [threeYearSource],
  .check "Die Klage wurde spätestens am Ende der Dreijahresfrist erhoben" (notAfter a.suit a.end3)]

def Expiry.within5 (a : Expiry) : Guard := .all [
  sc a.subject a.pinnedVersionApplies fiveYearSource,
  .fact "Der Anspruch betrifft Tod, Körperverletzung oder Gepäck" a.covered [fiveYearSource],
  .check "Die Klage wurde spätestens am Ende der Fünfjahresfrist erhoben" (notAfter a.suit a.end5)]

def Expiry.extinguished (a : Expiry) : Guard := .all [
  sc a.subject a.pinnedVersionApplies expirySource,
  .fact "Der Anspruch betrifft Tod, Körperverletzung oder Gepäck" a.covered [expirySource],
  .check "Beide Fristen sind vor dem Prüftag abgelaufen"
    (match a.end3, a.end5 with
     | some e3, some e5 => (compare a.atTime.day e3).isGT && (compare a.atTime.day e5).isGT
     | _, _ => false),
  .deny a.within3, .deny a.within5]

def Expiry.findings (a : Expiry) : List (Branch String) :=
  let b := branch a.subject a.atTime.tick?
  [b "within3" [threeYearSource] "Die Klage wahrt die Dreijahresfrist ab Kenntnis" a.within3,
   b "within5" [fiveYearSource] "Die Klage wahrt die Fünfjahresfrist ab Ausschiffung" a.within5,
   b "extinguished" [expirySource] "Der Schadensersatzanspruch ist erloschen" a.extinguished]

/-! ### § 551: Abweichende Vereinbarungen -/

structure Deviation where
  subject : String
  atTime : Moment
  /-- Die Vereinbarung schließt die Haftung wegen Tod, Körperverletzung oder Gepäckschaden aus oder schränkt sie ein. -/
  limits : Evidence := .unknown
  agreementDay : BGB.Deadlines.Date
  eventDay : BGB.Deadlines.Date
  /-- Es handelt sich um einen nach § 542 Absatz 4 zulässigen Selbstbehalt. -/
  deductible : Evidence := .unknown
  pinnedVersionApplies : Evidence := .unknown

def Deviation.before (a : Deviation) : Bool := compare a.agreementDay a.eventDay == .lt

def Deviation.void (a : Deviation) : Guard := .all [
  sc a.subject a.pinnedVersionApplies voidSource,
  .fact "Die Vereinbarung schließt die Haftung aus oder schränkt sie ein" a.limits [voidSource],
  .check "Die Vereinbarung wurde vor Eintritt des Ereignisses getroffen" a.before,
  .deny (.fact "Es handelt sich um den Selbstbehalt nach § 542 Absatz 4" a.deductible [voidSource])]

def Deviation.exception (a : Deviation) : Guard := .all [
  sc a.subject a.pinnedVersionApplies deductibleSource,
  .fact "Die Vereinbarung schließt die Haftung aus oder schränkt sie ein" a.limits [deductibleSource],
  .fact "Es handelt sich um den Selbstbehalt nach § 542 Absatz 4" a.deductible [deductibleSource]]

def Deviation.findings (a : Deviation) : List (Branch String) :=
  let b := branch a.subject a.atTime.tick?
  [b "void" [voidSource] "Die Vereinbarung ist unwirksam" a.void,
   b "deductible" [deductibleSource] "Der Selbstbehalt nach § 542 Absatz 4 bleibt zulässig" a.exception]

/-! ### § 552: Pfandrecht des Beförderers -/

structure Lien where
  subject : String
  atTime : Moment
  fareClaim : Evidence := .unknown
  passengerLuggage : Evidence := .unknown
  retained : Evidence := .unknown
  deposited : Evidence := .unknown
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Lien.arises (a : Lien) (s : String) : Guard := .all [
  sc a.subject a.pinnedVersionApplies s,
  .fact "Der Beförderer hat eine Forderung auf das Beförderungsentgelt" a.fareClaim [s],
  .fact "Das Gepäck gehört dem Fahrgast" a.passengerLuggage [s]]

def Lien.exists_ (a : Lien) : Guard := .all [
  a.arises lienLastSource,
  .any [.fact "Das Gepäck ist zurückbehalten" a.retained [lienLastSource],
        .fact "Das Gepäck ist hinterlegt" a.deposited [lienLastSource]]]

def Lien.lapsed (a : Lien) : Guard := .all [
  a.arises lienLastSource,
  .deny (.fact "Das Gepäck ist zurückbehalten" a.retained [lienLastSource]),
  .deny (.fact "Das Gepäck ist hinterlegt" a.deposited [lienLastSource])]

def Lien.findings (a : Lien) : List (Branch String) :=
  let b := branch a.subject a.atTime.tick?
  [b "arises" [lienSource] "Der Beförderer hat ein Pfandrecht am Gepäck des Fahrgasts" (a.arises lienSource),
   b "exists" [lienLastSource] "Das Pfandrecht besteht, solange das Gepäck zurückbehalten oder hinterlegt ist" a.exists_,
   b "lapsed" [lienLastSource] "Das Pfandrecht besteht nicht mehr" a.lapsed]

/-! ### Beispiele und Nachweise -/

namespace Examples

def evaluation : Moment := ⟨date("2026-12-10"), 0⟩

def unlimited : Unlimited :=
  { subject := "Brand wegen bewusst unterlassener Wartung", atTime := evaluation, causal := .yes, byCarrier := .yes,
    intent := .no, reckless := .yes, aware := .yes, damage := 500000, limit := 400000, contractCap := some 300000,
    pinnedVersionApplies := .yes }

def performing : Performing :=
  { subject := "Teilstrecke durch Partnerreederei", atTime := evaluation, thirdPerforms := .yes, thirdIsCarrier := .no,
    coveredDamage := .yes, duringPerformedPart := .yes, extension := .no, textConsent := .no, carrierDefence := .yes,
    carrierLiable := .yes, pinnedVersionApplies := .yes }

def personal : Personal :=
  { subject := "Steward wird auf Schadensersatz verklagt", atTime := evaluation, leute := .yes, crew := .no, claimed := .yes,
    inDuties := .yes, intent := .no, reckless := .no, aware := .no, carrierResponsible := .yes, personResponsible := .yes,
    pinnedVersionApplies := .yes }

def exclusive : Exclusive :=
  { subject := "Klage auf Ersatz des Gepäckschadens aus Deliktsrecht", atTime := evaluation, coveredClaim := .yes,
    againstCarrier := .yes, otherBasis := .yes, pinnedVersionApplies := .yes }

def notice : Notice :=
  { subject := "Beschädigter Koffer", atTime := evaluation, kind := .other, damage := .hidden, claimsLoss := .yes,
    refDay := date("2026-12-01"), sentDay := some date("2026-12-16"), receivedDay := some date("2026-12-18"),
    textForm := .yes, jointExam := .no, pinnedVersionApplies := .yes }

def expiry : Expiry :=
  { subject := "Körperverletzung bei der Überfahrt", atTime := evaluation, covered := .yes,
    knowledge := date("2020-03-01"), disembarkation := date("2020-02-20"), suit := none, pinnedVersionApplies := .yes }

def deviation : Deviation :=
  { subject := "Haftungsausschluss in den Beförderungsbedingungen", atTime := evaluation, limits := .yes,
    agreementDay := date("2026-06-01"), eventDay := date("2026-07-01"), deductible := .no, pinnedVersionApplies := .yes }

def lien : Lien :=
  { subject := "Zurückbehaltener Koffer", atTime := evaluation, fareClaim := .yes, passengerLuggage := .yes,
    retained := .yes, deposited := .no, pinnedVersionApplies := .yes }

theorem the_caps_fall_away_only_for_the_carriers_own_intent_or_aware_recklessness :
    unlimited.payable = 500000 ∧ (unlimited.qualified capsSource).established ∧ unlimited.contractG.established ∧
    !({ unlimited with aware := .no } : Unlimited).contractG.established ∧
    ({ unlimited with aware := .no } : Unlimited).payable = 300000 ∧
    ({ unlimited with reckless := .no, aware := .no, intent := .yes } : Unlimited).payable = 500000 ∧
    ({ unlimited with byCarrier := .no } : Unlimited).payable = 300000 ∧
    !({ unlimited with byCarrier := .no } : Unlimited).selfG.established ∧
    ({ unlimited with causal := .no } : Unlimited).payable = 300000 ∧
    ({ unlimited with contractCap := none, aware := .no } : Unlimited).payable = 400000 ∧
    ({ unlimited with contractCap := some 450000, aware := .no } : Unlimited).payable = 400000 ∧
    ({ unlimited with damage := 100000, aware := .no } : Unlimited).payable = 100000 := by
  decide +kernel

theorem a_third_party_performing_the_carriage_is_liable_as_carrier_with_his_defences_and_text_form_consent :
    (performing.liable performingSource).established ∧ performing.joint.established ∧ performing.defences.established ∧
    !performing.extensionBinds.established ∧ !performing.extensionIneffective.established ∧
    ({ performing with extension := .yes } : Performing).extensionIneffective.established ∧
    !({ performing with extension := .yes } : Performing).extensionBinds.established ∧
    ({ performing with extension := .yes, textConsent := .yes } : Performing).extensionBinds.established ∧
    !({ performing with thirdIsCarrier := .yes } : Performing).joint.established ∧
    !(({ performing with duringPerformedPart := .no } : Performing).liable performingSource).established ∧
    !({ performing with coveredDamage := .no } : Performing).joint.established ∧
    !({ performing with carrierDefence := .no } : Performing).defences.established ∧
    !({ performing with carrierLiable := .no } : Performing).joint.established := by
  decide +kernel

theorem crew_and_leute_may_invoke_the_limits_unless_they_acted_with_intent_or_aware_recklessness :
    personal.byLeute.established ∧ personal.mayInvoke.established ∧ !personal.byCrew.established ∧
    ({ personal with leute := .no, crew := .yes } : Personal).byCrew.established ∧
    ({ personal with leute := .no, crew := .yes } : Personal).mayInvoke.established ∧
    !({ personal with inDuties := .no } : Personal).mayInvoke.established ∧
    ({ personal with intent := .yes } : Personal).barred.established ∧
    !({ personal with intent := .yes } : Personal).mayInvoke.established ∧
    ({ personal with reckless := .yes, aware := .yes } : Personal).barred.established ∧
    !({ personal with reckless := .yes, aware := .no } : Personal).barred.established ∧
    ({ personal with reckless := .yes, aware := .no } : Personal).mayInvoke.established ∧
    personal.joint.established ∧ !({ personal with personResponsible := .no } : Personal).joint.established := by
  decide +kernel

theorem competing_claims_and_the_lien_follow_the_covered_damage_and_the_possession_of_the_luggage :
    exclusive.exclusive.established ∧ exclusive.otherBarred.established ∧
    !({ exclusive with otherBasis := .no } : Exclusive).otherBarred.established ∧
    !({ exclusive with againstCarrier := .no } : Exclusive).exclusive.established ∧
    !({ exclusive with coveredClaim := .no } : Exclusive).otherBarred.established ∧
    (lien.arises lienSource).established ∧ lien.exists_.established ∧ !lien.lapsed.established ∧
    ({ lien with retained := .no, deposited := .yes } : Lien).exists_.established ∧
    ({ lien with retained := .no } : Lien).lapsed.established ∧
    !({ lien with retained := .no } : Lien).exists_.established ∧
    !({ lien with fareClaim := .no } : Lien).exists_.established ∧
    !(({ lien with passengerLuggage := .no } : Lien).arises lienSource).established := by
  decide +kernel

theorem the_notice_period_runs_fifteen_days_or_to_disembarkation_and_dispatch_suffices :
    notice.nr3.established ∧ notice.timely.established ∧ notice.sending.established ∧ !notice.presumption.established ∧
    !({ notice with sentDay := some date("2026-12-17") } : Notice).nr3.established ∧
    ({ notice with sentDay := some date("2026-12-17") } : Notice).presumption.established ∧
    !({ notice with textForm := .no } : Notice).timely.established ∧
    ({ notice with textForm := .no } : Notice).presumption.established ∧
    ({ notice with textForm := .no, jointExam := .yes } : Notice).jointExamG.established ∧
    !({ notice with textForm := .no, jointExam := .yes } : Notice).presumption.established ∧
    !({ notice with receivedDay := some date("2026-12-15") } : Notice).sending.established ∧
    ({ notice with kind := .cabin, damage := .visible, sentDay := some date("2026-12-01") } : Notice).nr1.established ∧
    !({ notice with kind := .cabin, damage := .visible, sentDay := some date("2026-12-02") } : Notice).nr1.established ∧
    !({ notice with kind := .cabin, damage := .visible, sentDay := some date("2026-12-01") } : Notice).nr2.established ∧
    ({ notice with kind := .other, damage := .visible, sentDay := some date("2026-12-01") } : Notice).nr2.established ∧
    !({ notice with damage := .lost, sentDay := none } : Notice).timely.established := by
  decide +kernel

theorem claims_expire_after_both_periods_and_prior_agreements_limiting_liability_are_void_except_the_deductible :
    expiry.extinguished.established ∧ !expiry.within3.established ∧ !expiry.within5.established ∧
    ({ expiry with suit := some date("2023-03-01") } : Expiry).within3.established ∧
    !({ expiry with suit := some date("2023-03-01") } : Expiry).extinguished.established ∧
    !({ expiry with suit := some date("2023-03-02") } : Expiry).within3.established ∧
    ({ expiry with suit := some date("2023-03-02") } : Expiry).within5.established ∧
    !({ expiry with suit := some date("2023-03-02") } : Expiry).extinguished.established ∧
    ({ expiry with suit := some date("2025-06-01") } : Expiry).extinguished.established ∧
    !({ expiry with knowledge := date("2024-05-01") } : Expiry).extinguished.established ∧
    ({ expiry with dueDisembarkation := some date("2021-01-10"), suit := some date("2026-01-09") } : Expiry).within5.established ∧
    !({ expiry with dueDisembarkation := some date("2021-01-10"), suit := some date("2026-01-11") } : Expiry).within5.established ∧
    deviation.void.established ∧ !deviation.exception.established ∧
    !({ deviation with agreementDay := date("2026-07-02") } : Deviation).void.established ∧
    !({ deviation with agreementDay := date("2026-07-01") } : Deviation).void.established ∧
    !({ deviation with deductible := .yes } : Deviation).void.established ∧
    ({ deviation with deductible := .yes } : Deviation).exception.established ∧
    !({ deviation with limits := .no } : Deviation).void.established := by
  decide +kernel

private def mk (id description : String) (a : Moment) (fs : List (Branch String)) : PackageCase :=
  ⟨"hgb-sea-passenger-claims-" ++ id, description, fs, a.tick?, [],
    ["Tatsachen, Verschulden, Bewusstsein, Zugehörigkeit zu den Leuten, Textformzustimmung und Rechtsgrundlagen werden als Belege eingegeben; Fristen werden aus den eingegebenen Tagen nach den §§ 187, 188 BGB berechnet, Uhrzeiten nicht."]⟩

def cases : List PackageCase := [
  mk "unlimited" "Der Beförderer unterließ bewusst und leichtfertig die Wartung; die Höchstbeträge entfallen." evaluation unlimited.findings,
  mk "unlimited-intent" "Absicht ohne Bewusstseinsfeststellung; der vertragliche Höchstbetrag entfällt ebenfalls."
    evaluation ({ unlimited with intent := .yes, reckless := .no, aware := .no } : Unlimited).findings,
  mk "unlimited-leichtfertig" "Leichtfertig, aber ohne Bewusstsein wahrscheinlichen Schadens; die Höchstbeträge bleiben."
    evaluation ({ unlimited with aware := .no } : Unlimited).findings,
  mk "unlimited-crew" "Die Besatzung hat gehandelt, nicht der Beförderer selbst; die Höchstbeträge bleiben."
    evaluation ({ unlimited with byCarrier := .no } : Unlimited).findings,
  mk "performing" "Eine Partnerreederei führt die Teilstrecke aus; Beförderer und sie haften gesamtschuldnerisch." evaluation performing.findings,
  mk "performing-extension" "Der Beförderer hat seine Haftung erweitert; der ausführende Beförderer stimmte in Textform zu."
    evaluation ({ performing with extension := .yes, textConsent := .yes } : Performing).findings,
  mk "performing-extension-ineffective" "Haftungserweiterung ohne Zustimmung des ausführenden Beförderers."
    evaluation ({ performing with extension := .yes, textConsent := .no, carrierDefence := .no } : Performing).findings,
  mk "performing-third-is-carrier" "Der Dritte ist selbst der Beförderer; § 546 greift nicht."
    evaluation ({ performing with thirdIsCarrier := .yes } : Performing).findings,
  mk "personal" "Ein Steward der Leute beruft sich auf die Haftungsbeschränkung." evaluation personal.findings,
  mk "personal-crew" "Ein Besatzungsmitglied handelte in Ausübung seiner Verrichtungen."
    evaluation ({ personal with leute := .no, crew := .yes } : Personal).findings,
  mk "personal-barred" "Der Steward handelte vorsätzlich; die Berufung ist ausgeschlossen."
    evaluation ({ personal with intent := .yes } : Personal).findings,
  mk "personal-outside-duties" "Der Steward handelte außerhalb seiner Verrichtungen."
    evaluation ({ personal with inDuties := .no, personResponsible := .no } : Personal).findings,
  mk "exclusive" "Der Fahrgast stützt den Gepäckschaden auf Deliktsrecht; das ist ausgeschlossen." evaluation exclusive.findings,
  mk "exclusive-other-claim" "Der Anspruch richtet sich gegen einen Dritten, nicht gegen den Beförderer."
    evaluation ({ exclusive with againstCarrier := .no } : Exclusive).findings,
  mk "notice-hidden" "Verborgener Schaden: Anzeige am 15. Tag in Textform abgesendet, am 17. Tag zugegangen." evaluation notice.findings,
  mk "notice-late" "Die Anzeige wurde am 16. Tag abgesendet; die Vermutung unbeschädigten Empfangs greift."
    evaluation ({ notice with sentDay := some date("2026-12-17") } : Notice).findings,
  mk "notice-cabin-visible" "Äußerlich erkennbarer Kabinengepäckschaden, am Tag der Ausschiffung angezeigt."
    evaluation ({ notice with kind := .cabin, damage := .visible, sentDay := some date("2026-12-01") } : Notice).findings,
  mk "notice-other-visible" "Äußerlich erkennbarer Schaden an anderem Gepäck, bei der Aushändigung angezeigt."
    evaluation ({ notice with kind := .other, damage := .visible, sentDay := some date("2026-12-01") } : Notice).findings,
  mk "notice-other-visible-late" "Äußerlich erkennbarer Schaden an anderem Gepäck, erst nach der Aushändigung angezeigt."
    evaluation ({ notice with kind := .other, damage := .visible, sentDay := some date("2026-12-03") } : Notice).findings,
  mk "notice-joint-exam" "Der Zustand wurde bei Empfang gemeinsam festgestellt; keine Anzeige nötig."
    evaluation ({ notice with sentDay := none, receivedDay := none, jointExam := .yes } : Notice).findings,
  mk "notice-not-in-text-form" "Die Anzeige erfolgte mündlich, nicht in Textform."
    evaluation ({ notice with textForm := .no } : Notice).findings,
  mk "expiry" "Keine Klage innerhalb beider Fristen; der Anspruch erlischt." evaluation expiry.findings,
  mk "expiry-sued-3y" "Klage am letzten Tag der Dreijahresfrist."
    evaluation ({ expiry with suit := some date("2023-03-01") } : Expiry).findings,
  mk "expiry-sued-5y" "Klage nach Ablauf von drei, aber innerhalb von fünf Jahren."
    evaluation ({ expiry with suit := some date("2023-03-02") } : Expiry).findings,
  mk "expiry-late" "Klage nach Ablauf beider Fristen."
    evaluation ({ expiry with suit := some date("2025-06-01") } : Expiry).findings,
  mk "expiry-latent" "Späte Kenntnis; die Dreijahresfrist läuft noch."
    evaluation ({ expiry with knowledge := date("2024-05-01") } : Expiry).findings,
  mk "deviation" "Vor dem Ereignis vereinbarter Haftungsausschluss." evaluation deviation.findings,
  mk "deviation-deductible" "Ein Selbstbehalt nach § 542 Absatz 4 bleibt wirksam."
    evaluation ({ deviation with deductible := .yes } : Deviation).findings,
  mk "deviation-after" "Die Vereinbarung folgt dem Ereignis."
    evaluation ({ deviation with agreementDay := date("2026-07-02") } : Deviation).findings,
  mk "lien" "Der Koffer ist zurückbehalten; das Pfandrecht besteht." evaluation lien.findings,
  mk "lien-lapsed" "Der Koffer wurde herausgegeben; das Pfandrecht ist erloschen."
    evaluation ({ lien with retained := .no } : Lien).findings,
  mk "lien-deposited" "Der Koffer ist hinterlegt." evaluation ({ lien with retained := .no, deposited := .yes } : Lien).findings
]

end Examples

def package : Package :=
  ⟨"sea-passenger-claims", "Ansprüche und Fristen im Personenbeförderungsvertrag im Seehandel nach §§ 545–552 HGB", Examples.cases⟩

end GermanLegalLean.HGB.SeaPassengerClaims
