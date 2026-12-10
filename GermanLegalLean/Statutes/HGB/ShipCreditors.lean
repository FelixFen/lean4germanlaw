import GermanLegalLean.Statutes.BGB.AvoidanceGrounds
import GermanLegalLean.Statutes.BGB.Package
import Std.Time.Date.PlainDate

namespace GermanLegalLean.HGB.ShipCreditors

open BGB (Branch Package PackageCase)
open BGB.AvoidanceGrounds (Moment)
open Std.Time (PlainDate)

abbrev introSource := "hgb.596.1.1.listed-creditors-have-ship-creditor-rights"
abbrev crewSource := "hgb.596.1.nr1.crew-wages"
abbrev duesSource := "hgb.596.1.nr2.public-dues-and-pilotage"
abbrev damageSource := "hgb.596.1.nr3.damage-claims-from-ship-use"
abbrev contractSource := "hgb.596.1.nr3.contract-based-property-claims-excluded"
abbrev salvageSource := "hgb.596.1.nr4.salvage-special-compensation-and-salvage-costs"
abbrev averageSource := "hgb.596.1.nr4.general-average-contribution"
abbrev wreckSource := "hgb.596.1.nr4.wreck-removal"
abbrev socialSource := "hgb.596.1.nr5.social-insurance-claims-against-reeder"
abbrev nuclearSource := "hgb.596.2.1.nuclear-damage-excluded"
abbrev lienSource := "hgb.597.1.1.statutory-lien-on-the-ship"
abbrev possessorSource := "hgb.597.1.2.lien-enforceable-against-every-possessor"
abbrev interestSource := "hgb.597.2.1.interest-and-enforcement-costs-secured"
abbrev accessorySource := "hgb.598.1.1.accessories-owned-by-the-ship-owner"
abbrev compensationSource := "hgb.598.2.1.compensation-claim-for-loss-or-damage-of-ship"
abbrev averageCompSource := "hgb.598.2.2.general-average-compensation-for-ship-damage"
abbrev insuranceSource := "hgb.598.3.1.insurance-claim-not-covered"
abbrev extinguishSource := "hgb.599.1.lien-expires-with-the-claim"
abbrev yearSource := "hgb.600.1.1.lien-expires-one-year-after-claim-arose"
abbrev seizureSource := "hgb.600.2.1.seizure-within-the-period-preserves-the-lien"
abbrev joinderSource := "hgb.600.2.2.joining-enforcement-within-the-period-preserves-the-lien"
abbrev blockedSource := "hgb.600.3.1.legal-obstacle-time-not-counted"
abbrev noSuspensionSource := "hgb.600.3.2.no-other-suspension-or-restart"
abbrev satisfactionSource := "hgb.601.1.1.satisfaction-by-enforcement"
abbrev suitSource := "hgb.601.2.1.suit-for-toleration-against-owner-or-outfitter"
abbrev judgmentSource := "hgb.601.2.2.judgment-against-outfitter-binds-the-owner"
abbrev registeredSource := "hgb.601.3.1.registered-owner-counts-as-owner"
abbrev objectionSource := "hgb.601.3.2.unregistered-owner-keeps-his-objections"
abbrev priorityOthersSource := "hgb.602.1.ship-creditor-liens-rank-before-all-other-pledges"
abbrev priorityDutiesSource := "hgb.602.2.rank-before-security-for-public-duties"
abbrev numberOrderSource := "hgb.603.1.1.rank-follows-the-order-of-the-numbers"
abbrev salvagePrioritySource := "hgb.603.2.1.number-4-liens-rank-before-earlier-claims"
abbrev deemedDateSource := "hgb.603.3.1.deemed-time-of-arising"
abbrev sameNumberSource := "hgb.604.1.1.same-number-same-rank"
abbrev personalFirstSource := "hgb.604.2.1.personal-injury-before-property-damage"
abbrev laterFirstSource := "hgb.604.3.1.later-number-4-claim-ranks-first"
abbrev simultaneousSource := "hgb.604.3.2.simultaneous-number-4-claims-rank-equally"

private def branch (subject : String) (t : Option Tick) (id : String) (sources : List String) (outcome : String)
    (g : Guard) : Branch String :=
  ⟨id, sources, subject, outcome, g, if g.established then t else none⟩

private def onOrBefore (a b : PlainDate) : Bool := compare a b != .gt

/-! ### §§ 596 bis 600: Forderung, Pfandrecht und Erlöschen -/

inductive ClaimKind where
  | crewWages | publicDues | pilotage | personalInjury | propertyDamage
  | salvage | specialCompensation | salvageCosts | generalAverage | wreckRemoval
  | socialInsurance | other
  deriving BEq, DecidableEq, Repr

/-- Nummer der Forderung in § 596 Absatz 1. -/
def ClaimKind.number : ClaimKind → Option Nat
  | .crewWages => some 1
  | .publicDues | .pilotage => some 2
  | .personalInjury | .propertyDamage => some 3
  | .salvage | .specialCompensation | .salvageCosts | .generalAverage | .wreckRemoval => some 4
  | .socialInsurance => some 5
  | .other => none

structure Claim where
  creditor : String
  atTime : Moment
  kind : ClaimKind
  /-- Tag der Entstehung der Forderung. -/
  arisen : Option PlainDate := none
  /-- Havereifall, Ende der Bergungsmaßnahmen oder Ende der Wrackbeseitigung (§ 603 Absatz 3). -/
  eventEnd : Option PlainDate := none
  fromShipUse : Evidence := .unknown
  contractual : Evidence := .unknown
  /-- Die Forderung ist auf radioaktive Eigenschaften von Kernbrennstoffen oder Abfällen zurückzuführen. -/
  nuclear : Evidence := .unknown
  againstOwnerOrFreight : Evidence := .unknown
  againstReeder : Evidence := .unknown
  possessor : String := ""
  principal : Nat := 0
  interest : Nat := 0
  costs : Nat := 0
  /-- Betrag, für den das Pfandrecht beansprucht wird. -/
  secured : Nat := 0
  claimExtinguished : Evidence := .unknown
  seizure : Option PlainDate := none
  joined : Option PlainDate := none
  soldInEnforcement : Evidence := .unknown
  released : Evidence := .unknown
  blocked : Evidence := .unknown
  blockedDays : Nat := 0
  otherSuspension : Bool := false
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Claim.scope (a : Claim) (source : String) : Guard := .all [
  .check "Der Gläubiger ist bezeichnet" (!a.creditor.isEmpty),
  .fact "Der ausgewiesene HGB-Stand gilt für den geprüften Zeitpunkt" a.pinnedVersionApplies [source]]

def Claim.crew (a : Claim) : Guard := .all [
  a.scope crewSource,
  .check "Es handelt sich um Heuerforderungen des Kapitäns oder der Schiffsbesatzung" (a.kind == .crewWages)]

def Claim.dues (a : Claim) : Guard := .all [
  a.scope duesSource,
  .check "Es handelt sich um öffentliche Schiffs-, Schifffahrts- oder Hafenabgaben oder Lotsgelder"
    (a.kind == .publicDues || a.kind == .pilotage)]

def Claim.isDamage (a : Claim) : Bool := a.kind == .personalInjury || a.kind == .propertyDamage

def Claim.nuclearExcluded (a : Claim) : Guard := .all [
  a.scope nuclearSource,
  .check "Es geht um eine Forderung nach Absatz 1 Nummer 3" a.isDamage,
  .fact "Die Forderung ist auf radioaktive Eigenschaften von Kernbrennstoffen oder Abfällen zurückzuführen" a.nuclear [nuclearSource]]

def Claim.contractExcluded (a : Claim) : Guard := .all [
  a.scope contractSource,
  .check "Es geht um den Verlust oder die Beschädigung von Sachen" (a.kind == .propertyDamage),
  .fact "Die Forderung wird aus einem Vertrag hergeleitet oder kann daraus hergeleitet werden" a.contractual [contractSource]]

def Claim.damages (a : Claim) : Guard := .all [
  a.scope damageSource,
  .check "Es geht um Tötung oder Verletzung von Menschen oder um Verlust oder Beschädigung von Sachen" a.isDamage,
  .fact "Die Forderung ist aus der Verwendung des Schiffes entstanden" a.fromShipUse [damageSource],
  .deny a.nuclearExcluded, .deny a.contractExcluded]

def Claim.salvageClaim (a : Claim) : Guard := .all [
  a.scope salvageSource,
  .check "Es handelt sich um Bergelohn, Sondervergütung oder Bergungskosten"
    (a.kind == .salvage || a.kind == .specialCompensation || a.kind == .salvageCosts)]

def Claim.average (a : Claim) : Guard := .all [
  a.scope averageSource,
  .check "Es handelt sich um einen Beitrag zur Großen Haverei" (a.kind == .generalAverage),
  .fact "Die Forderung richtet sich gegen den Schiffseigentümer oder den Frachtgläubiger" a.againstOwnerOrFreight [averageSource]]

def Claim.wreck (a : Claim) : Guard := .all [
  a.scope wreckSource,
  .check "Es handelt sich um Forderungen wegen der Beseitigung des Wracks" (a.kind == .wreckRemoval)]

def Claim.social (a : Claim) : Guard := .all [
  a.scope socialSource,
  .check "Es handelt sich um Forderungen eines Sozialversicherungsträgers" (a.kind == .socialInsurance),
  .fact "Die Forderung richtet sich gegen den Reeder" a.againstReeder [socialSource]]

/-- Die Forderung gehört zu einer der Nummern des § 596 Absatz 1. -/
def Claim.listed (a : Claim) : Guard :=
  .any [a.crew, a.dues, a.damages, a.salvageClaim, a.average, a.wreck, a.social]

def Claim.shipCreditor (a : Claim) : Guard := .all [a.scope introSource, a.listed]

def Claim.lien (a : Claim) : Guard := .all [
  a.scope lienSource, a.listed,
  .deny (.fact "Die gesicherte Forderung ist erloschen" a.claimExtinguished [lienSource])]

def Claim.followsPossessor (a : Claim) : Guard := .all [
  a.scope possessorSource, a.lien,
  .check "Der Besitzer des Schiffes ist bezeichnet" (!a.possessor.isEmpty)]

def Claim.securesInterest (a : Claim) : Guard := .all [
  a.scope interestSource, a.lien,
  .check "Das Pfandrecht sichert Hauptforderung, gesetzliche Zinsen und Kosten der Rechtsverfolgung" (a.secured == a.principal + a.interest + a.costs)]

def Claim.extinguishes (a : Claim) : Guard := .all [
  a.scope extinguishSource, a.listed,
  .fact "Die gesicherte Forderung ist erloschen" a.claimExtinguished [extinguishSource]]

def ClaimKind.isNr4 (k : ClaimKind) : Bool := k.number == some 4

/-- Entstehungszeitpunkt: für Forderungen der Nummer 4 der nach § 603 Absatz 3 maßgebliche Tag. -/
def Claim.arisenOn (a : Claim) : Option PlainDate := if a.kind.isNr4 then a.eventEnd else a.arisen

def Claim.blockedBy (a : Claim) : Nat := if a.blocked == .yes then a.blockedDays else 0

/-- Letzter Tag des Pfandrechts nach § 600 Absatz 1 und 3 (§ 187 Absatz 1, § 188 Absatz 2 BGB). -/
def Claim.lastDay? (a : Claim) : Option PlainDate :=
  a.arisenOn.map fun d => (d.addYearsClip 1).addDays (.ofNat a.blockedBy)

def Claim.inTime (a : Claim) (d : Option PlainDate) : Bool :=
  match a.lastDay?, d with
  | some e, some x => onOrBefore x e
  | _, _ => false

def Claim.expired (a : Claim) : Guard := .all [
  a.scope yearSource, a.listed,
  match a.lastDay? with
  | some e => .check "Das Fristende liegt vor dem Prüftag" (compare e a.atTime.day == .lt)
  | none => .fact "Der Entstehungstag steht fest" .unknown [yearSource]]

def Claim.seizurePreserves (a : Claim) : Guard := .all [
  a.scope seizureSource, a.listed,
  .check "Die Beschlagnahme des Schiffes wurde innerhalb der Frist erwirkt" (a.inTime a.seizure),
  .fact "Das Schiff wird später im Wege der Zwangsvollstreckung veräußert" a.soldInEnforcement [seizureSource],
  .deny (.fact "Das Schiff ist in der Zwischenzeit von der Beschlagnahme frei geworden" a.released [seizureSource])]

def Claim.joinderPreserves (a : Claim) : Guard := .all [
  a.scope joinderSource, a.listed,
  .check "Der Gläubiger ist dem Zwangsvollstreckungsverfahren innerhalb der Frist beigetreten" (a.inTime a.joined),
  .fact "Das Schiff wird später im Wege der Zwangsvollstreckung veräußert" a.soldInEnforcement [joinderSource],
  .deny (.fact "Das Schiff ist in der Zwischenzeit von der Beschlagnahme frei geworden" a.released [joinderSource])]

def Claim.lapsed (a : Claim) : Guard := .all [
  a.expired, .deny (.any [a.seizurePreserves, a.joinderPreserves])]

def Claim.blockedNotCounted (a : Claim) : Guard := .all [
  a.scope blockedSource, a.listed,
  .fact "Der Gläubiger war rechtlich daran gehindert, sich aus dem Schiff zu befriedigen" a.blocked [blockedSource],
  .check "Die Dauer der Hinderung ist angegeben" (a.blockedDays > 0)]

def Claim.noOtherSuspension (a : Claim) : Guard := .all [
  a.scope noSuspensionSource, a.listed,
  .check "Es wird eine Hemmung, Ablaufhemmung oder ein Neubeginn aus anderen Gründen geltend gemacht" a.otherSuspension]

def Claim.deemedDate (a : Claim) : Guard := .all [
  a.scope deemedDateSource,
  .check "Es geht um eine Forderung der Nummer 4" a.kind.isNr4,
  .check "Havereifall, Ende der Bergung oder Ende der Wrackbeseitigung ist angegeben" a.eventEnd.isSome]

def Claim.endText (a : Claim) : String :=
  match a.lastDay? with
  | some e => s!"letzter Tag {BGB.Deadlines.dateText e}"
  | none => "Fristende offen"

def Claim.findings (a : Claim) : List (Branch String) :=
  let b := branch a.creditor a.atTime.tick?
  [b "crew" [crewSource] "Heuerforderungen gewähren die Rechte eines Schiffsgläubigers" a.crew,
   b "dues" [duesSource] "Öffentliche Abgaben und Lotsgelder gewähren die Rechte eines Schiffsgläubigers" a.dues,
   b "damages" [damageSource]
     "Schadensersatzforderungen aus der Verwendung des Schiffes gewähren die Rechte eines Schiffsgläubigers" a.damages,
   b "contract-excluded" [contractSource]
     "Vertraglich herleitbare Sachschadensforderungen sind ausgenommen" a.contractExcluded,
   b "nuclear-excluded" [nuclearSource]
     "Nukleare Schäden begründen kein Schiffsgläubigerrecht nach Nummer 3" a.nuclearExcluded,
   b "salvage" [salvageSource] "Bergungsforderungen gewähren die Rechte eines Schiffsgläubigers" a.salvageClaim,
   b "average" [averageSource]
     "Beiträge zur Großen Haverei gewähren die Rechte eines Schiffsgläubigers" a.average,
   b "wreck" [wreckSource] "Forderungen wegen der Wrackbeseitigung gewähren die Rechte eines Schiffsgläubigers" a.wreck,
   b "social" [socialSource]
     "Forderungen der Sozialversicherungsträger gegen den Reeder gewähren die Rechte eines Schiffsgläubigers" a.social,
   b "ship-creditor" [introSource] "Der Gläubiger hat die Rechte eines Schiffsgläubigers" a.shipCreditor,
   b "lien" [lienSource] "Der Gläubiger hat ein gesetzliches Pfandrecht an dem Schiff" a.lien,
   b "possessor" [possessorSource] "Das Pfandrecht kann gegen jeden Besitzer des Schiffes verfolgt werden" a.followsPossessor,
   b "interest" [interestSource]
     "Das Schiff haftet auch für gesetzliche Zinsen und die Kosten der Rechtsverfolgung" a.securesInterest,
   b "extinguished" [extinguishSource] "Das Pfandrecht erlischt mit der gesicherten Forderung" a.extinguishes,
   b "lapsed" [yearSource] s!"Das Pfandrecht ist durch Zeitablauf erloschen; {a.endText}" a.lapsed,
   b "seizure" [seizureSource] "Die Beschlagnahme erhält das Pfandrecht über die Jahresfrist hinaus" a.seizurePreserves,
   b "joinder" [joinderSource] "Der Beitritt zur Zwangsvollstreckung erhält das Pfandrecht über die Jahresfrist hinaus" a.joinderPreserves,
   b "blocked" [blockedSource] s!"Die Zeit der rechtlichen Hinderung wird nicht eingerechnet; {a.endText}" a.blockedNotCounted,
   b "no-suspension" [noSuspensionSource]
     "Eine Hemmung oder ein Neubeginn aus anderen Gründen ist ausgeschlossen" a.noOtherSuspension,
   b "deemed-date" [deemedDateSource]
     "Die Forderung gilt zum Ende des Havereifalls, der Bergung oder der Wrackbeseitigung als entstanden" a.deemedDate]

/-! ### § 598: Gegenstand des Pfandrechts -/

inductive ObjectKind where
  | accessory | shipCompensation | averageCompensation | insuranceClaim | other
  deriving BEq, DecidableEq, Repr

structure Object where
  creditor : String
  atTime : Moment
  kind : ObjectKind
  lien : Evidence := .unknown
  ownedByShipOwner : Evidence := .unknown
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Object.scope (a : Object) (source : String) (k : ObjectKind) : Guard := .all [
  .check "Der Gläubiger ist bezeichnet" (!a.creditor.isEmpty),
  .fact "Der ausgewiesene HGB-Stand gilt für den geprüften Zeitpunkt" a.pinnedVersionApplies [source],
  .fact "Ein Pfandrecht eines Schiffsgläubigers besteht" a.lien [source],
  .check "Der Gegenstand ist der in der Vorschrift genannte" (a.kind == k)]

def Object.accessory (a : Object) : Guard := .all [
  a.scope accessorySource .accessory,
  .fact "Das Zubehörstück ist in das Eigentum des Schiffseigentümers gelangt" a.ownedByShipOwner [accessorySource]]

def Object.compensation (a : Object) : Guard := a.scope compensationSource .shipCompensation
def Object.averageCompensation (a : Object) : Guard := a.scope averageCompSource .averageCompensation
def Object.insuranceExcluded (a : Object) : Guard := a.scope insuranceSource .insuranceClaim

def Object.findings (a : Object) : List (Branch String) :=
  let b := branch a.creditor a.atTime.tick?
  [b "accessory" [accessorySource] "Das Pfandrecht erstreckt sich auf das Zubehör im Eigentum des Schiffseigentümers" a.accessory,
   b "compensation" [compensationSource]
     "Das Pfandrecht erstreckt sich auf den Ersatzanspruch des Reeders wegen Verlusts oder Beschädigung des Schiffes"
     a.compensation,
   b "average-compensation" [averageCompSource]
     "Das Pfandrecht erstreckt sich auf die Vergütung für Schäden am Schiff in Fällen der Großen Haverei" a.averageCompensation,
   b "insurance" [insuranceSource] "Das Pfandrecht erstreckt sich nicht auf die Forderung aus der Schiffsversicherung" a.insuranceExcluded]

/-! ### § 601: Befriedigung -/

inductive Defendant where
  | owner | outfitter | other
  deriving BEq, DecidableEq, Repr

structure Enforcement where
  creditor : String
  atTime : Moment
  defendant : Defendant
  /-- Befriedigung im Wege der Zwangsvollstreckung (nicht durch Selbsthilfe). -/
  viaEnforcement : Bool := true
  lien : Evidence := .unknown
  judgmentAgainstOutfitter : Evidence := .unknown
  registeredAsOwner : Evidence := .unknown
  unregisteredOwnerObjects : Evidence := .unknown
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Enforcement.scope (a : Enforcement) (source : String) : Guard := .all [
  .check "Der Gläubiger ist bezeichnet" (!a.creditor.isEmpty),
  .fact "Der ausgewiesene HGB-Stand gilt für den geprüften Zeitpunkt" a.pinnedVersionApplies [source],
  .fact "Ein Pfandrecht eines Schiffsgläubigers besteht" a.lien [source]]

def Enforcement.satisfaction (a : Enforcement) : Guard := .all [
  a.scope satisfactionSource,
  .check "Die Befriedigung erfolgt nach den Vorschriften über die Zwangsvollstreckung" a.viaEnforcement]

def Enforcement.suit (a : Enforcement) : Guard := .all [
  a.scope suitSource,
  .check "Die Duldungsklage richtet sich gegen den Eigentümer oder den Ausrüster" (a.defendant != .other)]

def Enforcement.judgmentBinds (a : Enforcement) : Guard := .all [
  a.scope judgmentSource,
  .check "Die Klage richtete sich gegen den Ausrüster" (a.defendant == .outfitter),
  .fact "Ein Urteil gegen den Ausrüster liegt vor" a.judgmentAgainstOutfitter [judgmentSource]]

def Enforcement.registered (a : Enforcement) : Guard := .all [
  a.scope registeredSource,
  .fact "Der Beklagte ist im Schiffsregister als Eigentümer eingetragen" a.registeredAsOwner [registeredSource]]

def Enforcement.objections (a : Enforcement) : Guard := .all [
  a.scope objectionSource,
  .fact "Der nicht eingetragene Eigentümer erhebt Einwendungen gegen das Pfandrecht" a.unregisteredOwnerObjects [objectionSource]]

def Enforcement.findings (a : Enforcement) : List (Branch String) :=
  let b := branch a.creditor a.atTime.tick?
  [b "satisfaction" [satisfactionSource] "Die Befriedigung aus dem Schiff erfolgt nach den Vorschriften über die Zwangsvollstreckung" a.satisfaction,
   b "suit" [suitSource] "Die Klage auf Duldung der Zwangsvollstreckung ist gegen den Beklagten zulässig" a.suit,
   b "judgment" [judgmentSource] "Das Urteil gegen den Ausrüster wirkt auch gegenüber dem Eigentümer" a.judgmentBinds,
   b "registered" [registeredSource] "Zugunsten des Schiffsgläubigers gilt der Eingetragene als Eigentümer" a.registered,
   b "objections" [objectionSource] "Das Recht des nicht eingetragenen Eigentümers auf Einwendungen bleibt unberührt" a.objections]

/-! ### § 602: Vorrang vor anderen Pfandrechten -/

inductive OtherRight where
  | mortgage | contractualPledge | dutySecurity | shipCreditorLien
  deriving BEq, DecidableEq, Repr

structure Priority where
  claim : Claim
  other : OtherRight

def Priority.overPledges (a : Priority) : Guard := .all [
  a.claim.scope priorityOthersSource, a.claim.listed,
  .check "Das andere Recht ist ein sonstiges Pfandrecht am Schiff" (a.other == .mortgage || a.other == .contractualPledge)]

def Priority.overDutySecurity (a : Priority) : Guard := .all [
  a.claim.scope priorityDutiesSource, a.claim.listed,
  .check "Zoll- oder steuerpflichtige Sachen dienen als Sicherheit für öffentliche Abgaben" (a.other == .dutySecurity)]

def Priority.findings (a : Priority) : List (Branch String) :=
  let b := branch a.claim.creditor a.claim.atTime.tick?
  [b "pledges" [priorityOthersSource] "Das Pfandrecht der Schiffsgläubiger hat Vorrang vor allen anderen Pfandrechten am Schiff" a.overPledges,
   b "duty-security" [priorityDutiesSource]
     "Der Vorrang besteht auch gegenüber der Sicherheit für öffentliche Abgaben an zoll- und steuerpflichtigen Sachen" a.overDutySecurity]

/-! ### §§ 603 und 604: Rangordnung -/

def Claim.nr (a : Claim) : Nat := a.kind.number.getD 0

def Claim.cmpArisen (a b : Claim) : Option Ordering :=
  match a.arisenOn, b.arisenOn with
  | some x, some y => some (compare x y)
  | _, _ => none

/-- Gefragt wird, ob das Pfandrecht von `first` dem von `second` vorgeht. -/
structure Ranking where
  first : Claim
  second : Claim

def Ranking.swap (r : Ranking) : Ranking := ⟨r.second, r.first⟩

def Ranking.both (r : Ranking) (source : String) : Guard := .all [
  r.first.scope source, r.second.scope source, r.first.listed, r.second.listed]

def Ranking.salvagePriority (r : Ranking) : Guard := .all [
  r.both salvagePrioritySource,
  .check "Der vorrangige Gläubiger hat eine Forderung der Nummer 4" (r.first.nr == 4),
  .check "Der andere Gläubiger hat keine Forderung der Nummer 4" (r.second.nr != 4),
  .check "Die Forderung des anderen Gläubigers ist früher entstanden" (r.second.cmpArisen r.first == some .lt)]

def Ranking.byNumber (r : Ranking) : Guard := .all [
  r.both numberOrderSource,
  .check "Die Nummer des vorrangigen Gläubigers ist kleiner" (r.first.nr < r.second.nr),
  .deny r.swap.salvagePriority]

def Ranking.sameNumber (r : Ranking) : Guard := .all [
  r.both sameNumberSource,
  .check "Die Forderungen stehen unter derselben Nummer" (r.first.nr == r.second.nr),
  .check "Die Nummer ist 1, 2, 3 oder 5" (r.first.nr != 4),
  .check "Personen- und Sachschäden der Nummer 3 werden nicht gemischt"
    (!(r.first.nr == 3 && r.first.kind != r.second.kind))]

def Ranking.personalFirst (r : Ranking) : Guard := .all [
  r.both personalFirstSource,
  .check "Der vorrangige Gläubiger macht einen Personenschaden geltend" (r.first.kind == .personalInjury),
  .check "Der andere Gläubiger macht einen Sachschaden geltend" (r.second.kind == .propertyDamage)]

def Ranking.laterFirst (r : Ranking) : Guard := .all [
  r.both laterFirstSource,
  .check "Beide Forderungen gehören zur Nummer 4" (r.first.nr == 4 && r.second.nr == 4),
  .check "Die Forderung des vorrangigen Gläubigers ist später entstanden" (r.first.cmpArisen r.second == some .gt)]

def Ranking.simultaneous (r : Ranking) : Guard := .all [
  r.both simultaneousSource,
  .check "Beide Forderungen gehören zur Nummer 4" (r.first.nr == 4 && r.second.nr == 4),
  .check "Die Forderungen sind gleichzeitig entstanden" (r.first.cmpArisen r.second == some .eq)]

def Ranking.findings (r : Ranking) : List (Branch String) :=
  let b := branch (r.first.creditor ++ " und " ++ r.second.creditor) r.first.atTime.tick?
  [b "by-number" [numberOrderSource] "Das Pfandrecht des ersten Gläubigers geht nach der Reihenfolge der Nummern vor" r.byNumber,
   b "salvage-priority" [salvagePrioritySource]
     "Das Pfandrecht der Nummer 4 geht den Pfandrechten früher entstandener Forderungen vor" r.salvagePriority,
   b "same-number" [sameNumberSource] "Die Pfandrechte unter derselben Nummer haben gleichen Rang, gleich wann sie entstanden sind" r.sameNumber,
   b "personal-first" [personalFirstSource] "Das Pfandrecht wegen Personenschäden geht dem wegen Sachschäden vor" r.personalFirst,
   b "later-first" [laterFirstSource] "Das Pfandrecht der später entstandenen Forderung der Nummer 4 geht vor" r.laterFirst,
   b "simultaneous" [simultaneousSource] "Pfandrechte gleichzeitig entstandener Forderungen der Nummer 4 sind gleichberechtigt" r.simultaneous]

namespace Examples

def evaluation : Moment := ⟨date("2026-12-10"), 0⟩

def crewWages : Claim :=
  { creditor := "Kapitän Jansen", atTime := evaluation, kind := .crewWages, arisen := some (date("2026-09-01")),
    nuclear := .no, claimExtinguished := .no, possessor := "Hanse Reederei GmbH",
    principal := 5000, interest := 100, costs := 50, secured := 5150, pinnedVersionApplies := .yes }

def injury : Claim :=
  { crewWages with
    creditor := "Matrose Berg", kind := .personalInjury, fromShipUse := .yes, contractual := .no, arisen := some (date("2026-08-01")) }

def propertyDamage : Claim :=
  { injury with creditor := "Hafenbetrieb Cuxhaven", kind := .propertyDamage, arisen := some (date("2026-08-15")) }

def salvage : Claim :=
  { crewWages with
    creditor := "Bergungs GmbH", kind := .salvage, arisen := some (date("2026-07-01")), eventEnd := some (date("2026-07-20")) }

def average : Claim :=
  { salvage with
    creditor := "Ladungseigner AG", kind := .generalAverage, againstOwnerOrFreight := .yes, eventEnd := some (date("2026-06-10")) }

def wreck : Claim :=
  { salvage with creditor := "Wasserstraßenamt", kind := .wreckRemoval, eventEnd := some (date("2026-10-01")) }

def social : Claim :=
  { crewWages with creditor := "Seekasse", kind := .socialInsurance, againstReeder := .yes }

def dues : Claim := { crewWages with creditor := "Hafenamt Kiel", kind := .publicDues }

/-- Entstanden am 10.12.2025; das Pfandrecht besteht bis einschließlich 10.12.2026. -/
def ageing : Claim := { crewWages with arisen := some (date("2025-12-10")) }
def ageingExpired : Claim := { ageing with atTime := ⟨date("2026-12-11"), 0⟩ }

theorem listed_claims_give_ship_creditor_rights_except_excluded_ones :
    crewWages.crew.established ∧ crewWages.shipCreditor.established ∧ dues.dues.established ∧
    ({ dues with kind := .pilotage } : Claim).dues.established ∧
    injury.damages.established ∧ propertyDamage.damages.established ∧
    ({ propertyDamage with contractual := .yes } : Claim).damages.established false ∧
    ({ propertyDamage with contractual := .yes } : Claim).contractExcluded.established ∧
    ({ injury with contractual := .yes } : Claim).damages.established ∧
    ({ injury with fromShipUse := .no } : Claim).damages.established false ∧
    ({ injury with nuclear := .yes } : Claim).damages.established false ∧
    ({ injury with nuclear := .yes } : Claim).nuclearExcluded.established ∧
    !({ injury with nuclear := .unknown } : Claim).damages.established ∧
    salvage.salvageClaim.established ∧ ({ salvage with kind := .salvageCosts } : Claim).salvageClaim.established ∧
    average.average.established ∧ ({ average with againstOwnerOrFreight := .no } : Claim).average.established false ∧
    wreck.wreck.established ∧ social.social.established ∧
    ({ social with againstReeder := .no } : Claim).shipCreditor.established false ∧
    ({ crewWages with kind := .other } : Claim).shipCreditor.established false := by decide +kernel

theorem the_lien_secures_interest_and_costs_and_ends_with_the_claim :
    crewWages.lien.established ∧ crewWages.followsPossessor.established ∧ crewWages.securesInterest.established ∧
    ({ crewWages with secured := 5400 } : Claim).securesInterest.established false ∧
    ({ crewWages with possessor := "" } : Claim).followsPossessor.established false ∧
    ({ crewWages with claimExtinguished := .yes } : Claim).extinguishes.established ∧
    ({ crewWages with claimExtinguished := .yes } : Claim).lien.established false ∧
    crewWages.extinguishes.established false ∧ !({ crewWages with claimExtinguished := .unknown } : Claim).lien.established := by
  decide +kernel

theorem the_lien_lapses_one_year_after_the_claim_arose_unless_preserved_or_suspended :
    ageing.lastDay? = some (date("2026-12-10")) ∧ ageing.lapsed.established false ∧
    ageingExpired.lapsed.established ∧
    ({ ageingExpired with seizure := some (date("2026-06-01")), soldInEnforcement := .yes, released := .no } : Claim).lapsed.established false ∧
    ({ ageingExpired with seizure := some (date("2026-06-01")), soldInEnforcement := .yes, released := .no } : Claim).seizurePreserves.established ∧
    ({ ageingExpired with seizure := some (date("2026-12-20")), soldInEnforcement := .yes, released := .no } : Claim).lapsed.established ∧
    ({ ageingExpired with seizure := some (date("2026-06-01")), soldInEnforcement := .yes, released := .yes } : Claim).lapsed.established ∧
    !({ ageingExpired with seizure := some (date("2026-06-01")), soldInEnforcement := .unknown } : Claim).lapsed.established ∧
    ({ ageingExpired with joined := some (date("2026-12-10")), soldInEnforcement := .yes, released := .no } : Claim).joinderPreserves.established ∧
    ({ ageingExpired with blocked := .yes, blockedDays := 30 } : Claim).lastDay? = some (date("2027-01-09")) ∧
    ({ ageingExpired with blocked := .yes, blockedDays := 30 } : Claim).lapsed.established false ∧
    ({ ageingExpired with blocked := .yes, blockedDays := 30 } : Claim).blockedNotCounted.established ∧
    ({ ageingExpired with otherSuspension := true } : Claim).noOtherSuspension.established ∧
    ({ ageingExpired with otherSuspension := true } : Claim).lapsed.established ∧
    salvage.lastDay? = some (date("2027-07-20")) ∧ average.lastDay? = some (date("2027-06-10")) := by decide +kernel

def accessory : Object :=
  { creditor := "Kapitän Jansen", atTime := evaluation, kind := .accessory, lien := .yes, ownedByShipOwner := .yes,
    pinnedVersionApplies := .yes }

def suit : Enforcement :=
  { creditor := "Kapitän Jansen", atTime := evaluation, defendant := .owner, lien := .yes,
    judgmentAgainstOutfitter := .no, registeredAsOwner := .yes, unregisteredOwnerObjects := .no, pinnedVersionApplies := .yes }

def mortgagePriority : Priority := ⟨crewWages, .mortgage⟩

theorem the_pledge_covers_accessories_and_claims_but_not_insurance_and_is_enforced_against_owner_or_outfitter :
    accessory.accessory.established ∧ ({ accessory with ownedByShipOwner := .no } : Object).accessory.established false ∧
    ({ accessory with kind := .shipCompensation } : Object).compensation.established ∧
    ({ accessory with kind := .averageCompensation } : Object).averageCompensation.established ∧
    ({ accessory with kind := .insuranceClaim } : Object).insuranceExcluded.established ∧
    ({ accessory with kind := .insuranceClaim } : Object).compensation.established false ∧
    ({ accessory with lien := .no } : Object).compensation.established false ∧
    suit.satisfaction.established ∧ suit.suit.established ∧
    ({ suit with viaEnforcement := false } : Enforcement).satisfaction.established false ∧
    ({ suit with defendant := .outfitter } : Enforcement).suit.established ∧
    ({ suit with defendant := .other } : Enforcement).suit.established false ∧
    ({ suit with defendant := .outfitter, judgmentAgainstOutfitter := .yes } : Enforcement).judgmentBinds.established ∧
    suit.judgmentBinds.established false ∧ suit.registered.established ∧
    ({ suit with registeredAsOwner := .no } : Enforcement).registered.established false ∧
    ({ suit with unregisteredOwnerObjects := .yes } : Enforcement).objections.established ∧
    mortgagePriority.overPledges.established ∧ ({ mortgagePriority with other := .dutySecurity } : Priority).overDutySecurity.established ∧
    ({ mortgagePriority with other := .shipCreditorLien } : Priority).overPledges.established false ∧
    ({ mortgagePriority with other := .dutySecurity } : Priority).overPledges.established false := by decide +kernel

/-- Heuer vor Personenschaden vor Sachschaden; Nummer 4 geht früher entstandenen Forderungen vor. -/
theorem ranking_follows_the_numbers_with_the_exceptions_for_number_4_and_equal_rank :
    (Ranking.mk crewWages injury).byNumber.established ∧ (Ranking.mk injury crewWages).byNumber.established false ∧
    (Ranking.mk crewWages social).byNumber.established ∧ (Ranking.mk crewWages crewWages).byNumber.established false ∧
    (Ranking.mk crewWages salvage).byNumber.established ∧ (Ranking.mk salvage crewWages).salvagePriority.established false ∧
    (Ranking.mk salvage { crewWages with arisen := some (date("2026-05-01")) }).salvagePriority.established ∧
    (Ranking.mk { crewWages with arisen := some (date("2026-05-01")) } salvage).byNumber.established false ∧
    (Ranking.mk salvage social).byNumber.established ∧
    (Ranking.mk crewWages { crewWages with creditor := "Matrose Berg", arisen := some (date("2025-01-01")) }).sameNumber.established ∧
    (Ranking.mk injury propertyDamage).sameNumber.established false ∧
    (Ranking.mk injury propertyDamage).personalFirst.established ∧
    (Ranking.mk propertyDamage injury).personalFirst.established false ∧
    (Ranking.mk wreck salvage).laterFirst.established ∧ (Ranking.mk salvage wreck).laterFirst.established false ∧
    (Ranking.mk salvage average).laterFirst.established ∧
    (Ranking.mk salvage { wreck with eventEnd := some (date("2026-07-20")) }).simultaneous.established ∧
    (Ranking.mk salvage wreck).simultaneous.established false ∧
    (Ranking.mk salvage { crewWages with kind := .other }).byNumber.established false := by decide +kernel

private def claimCase (id description : String) (a : Claim) : PackageCase :=
  ⟨"hgb-ship-creditors-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Geprüft ist, ob die Forderung zu den Nummern des § 596 Absatz 1 gehört und welche Folgen das Pfandrecht hat. Verwendung des Schiffes, Vertragsherleitbarkeit, nukleare Ursache und Befriedigungsvorgänge werden als Belege eingegeben; die Frist wird nach den §§ 187, 188 BGB berechnet."]⟩

private def objectCase (id description : String) (a : Object) : PackageCase :=
  ⟨"hgb-ship-creditors-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Der Bestand des Pfandrechts und das Eigentum des Schiffseigentümers am Zubehör werden als Belege eingegeben."]⟩

private def enforcementCase (id description : String) (a : Enforcement) : PackageCase :=
  ⟨"hgb-ship-creditors-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Geprüft werden Klagegegner und Eigentümerstellung; die Zwangsvollstreckung selbst richtet sich nach den hier nicht modellierten Gesetzen."]⟩

private def priorityCase (id description : String) (a : Priority) : PackageCase :=
  ⟨"hgb-ship-creditors-" ++ id, description, a.findings, a.claim.atTime.tick?, [],
    ["Das andere Recht am Schiff wird nur nach seiner Art unterschieden; sein Bestand wird nicht geprüft."]⟩

private def rankingCase (id description : String) (a : Ranking) : PackageCase :=
  ⟨"hgb-ship-creditors-" ++ id, description, a.findings, a.first.atTime.tick?, [],
    ["Verglichen werden zwei Pfandrechte nach Nummer und Entstehungstag (für Nummer 4 nach § 603 Absatz 3); Beträge und die Verteilung des Erlöses bleiben außer Betracht."]⟩

def cases : List PackageCase := [
  claimCase "crew-wages" "Der Kapitän verlangt rückständige Heuer." crewWages,
  claimCase "public-dues" "Ein Hafenamt verlangt Hafenabgaben." dues,
  claimCase "personal-injury" "Ein Matrose wird beim Laden verletzt." injury,
  claimCase "property-damage" "Ein Hafenbetrieb verlangt Ersatz für eine beschädigte Kaianlage." propertyDamage,
  claimCase "property-damage-contract" "Der Sachschaden folgt auch aus einem Vertrag."
    { propertyDamage with contractual := .yes },
  claimCase "nuclear-damage" "Der Personenschaden geht auf radioaktive Abfälle zurück."
    { injury with nuclear := .yes },
  claimCase "damage-without-ship-use" "Der Schaden ist nicht aus der Verwendung des Schiffes entstanden."
    { injury with fromShipUse := .no },
  claimCase "salvage" "Ein Berger verlangt Bergelohn." salvage,
  claimCase "general-average" "Ein Ladungseigner verlangt den Beitrag zur Großen Haverei vom Schiffseigentümer." average,
  claimCase "general-average-other-debtor" "Der Beitrag richtet sich nicht gegen Eigentümer oder Frachtgläubiger."
    { average with againstOwnerOrFreight := .no },
  claimCase "wreck-removal" "Eine Behörde verlangt die Kosten der Wrackbeseitigung." wreck,
  claimCase "social-insurance" "Die Seekasse verlangt Beiträge vom Reeder." social,
  claimCase "social-insurance-other-debtor" "Die Beiträge richten sich nicht gegen den Reeder."
    { social with againstReeder := .no },
  claimCase "other-claim" "Ein Lieferant verlangt den Preis für Proviant." { crewWages with kind := .other },
  claimCase "interest-secured" "Das Pfandrecht wird für Hauptforderung, gesetzliche Zinsen und Kosten beansprucht." crewWages,
  claimCase "contractual-interest" "Das Pfandrecht wird auch für vertraglich vereinbarte Zinsen beansprucht."
    { crewWages with secured := 5400 },
  claimCase "claim-paid" "Die Heuerforderung ist durch Zahlung erloschen." { crewWages with claimExtinguished := .yes },
  claimCase "last-day" "Der Prüftag ist der letzte Tag des Jahres seit Entstehung der Forderung." ageing,
  claimCase "year-expired" "Der Prüftag liegt einen Tag nach Ablauf des Jahres." ageingExpired,
  claimCase "seizure-preserves" "Der Gläubiger erwirkt rechtzeitig die Beschlagnahme; das Schiff wird später versteigert."
    { ageingExpired with seizure := some (date("2026-06-01")), soldInEnforcement := .yes, released := .no },
  claimCase "seizure-too-late" "Die Beschlagnahme wird erst nach Fristablauf erwirkt."
    { ageingExpired with seizure := some (date("2026-12-20")), soldInEnforcement := .yes, released := .no },
  claimCase "seizure-released" "Das Schiff wird zwischenzeitlich aus der Beschlagnahme frei."
    { ageingExpired with seizure := some (date("2026-06-01")), soldInEnforcement := .yes, released := .yes },
  claimCase "joined-enforcement" "Der Gläubiger tritt am letzten Tag dem Zwangsvollstreckungsverfahren bei."
    { ageingExpired with joined := some (date("2026-12-10")), soldInEnforcement := .yes, released := .no },
  claimCase "sale-open" "Die Beschlagnahme war rechtzeitig, ob das Schiff versteigert wird, ist offen."
    { ageingExpired with seizure := some (date("2026-06-01")), soldInEnforcement := .unknown },
  claimCase "legal-obstacle" "Der Gläubiger war 30 Tage rechtlich an der Befriedigung gehindert."
    { ageingExpired with blocked := .yes, blockedDays := 30 },
  claimCase "other-suspension" "Der Gläubiger beruft sich auf eine Hemmung aus anderen Gründen."
    { ageingExpired with otherSuspension := true },
  objectCase "accessory" "Das Zubehör gehört dem Schiffseigentümer." accessory,
  objectCase "accessory-third-party" "Das Zubehör gehört einem Dritten." { accessory with ownedByShipOwner := .no },
  objectCase "ship-compensation" "Der Reeder hat einen Ersatzanspruch gegen den Verursacher eines Schiffsschadens."
    { accessory with kind := .shipCompensation },
  objectCase "average-compensation" "Der Reeder erhält eine Vergütung für Schäden am Schiff in der Großen Haverei."
    { accessory with kind := .averageCompensation },
  objectCase "insurance" "Der Reeder hat eine Forderung gegen den Schiffsversicherer."
    { accessory with kind := .insuranceClaim },
  enforcementCase "suit-owner" "Der Gläubiger verklagt den eingetragenen Eigentümer auf Duldung." suit,
  enforcementCase "suit-outfitter" "Der Gläubiger verklagt den Ausrüster; das Urteil liegt vor."
    { suit with defendant := .outfitter, judgmentAgainstOutfitter := .yes },
  enforcementCase "suit-other" "Der Gläubiger verklagt den Kapitän auf Duldung." { suit with defendant := .other },
  enforcementCase "unregistered-owner" "Der wahre Eigentümer ist nicht eingetragen und erhebt Einwendungen."
    { suit with registeredAsOwner := .no, unregisteredOwnerObjects := .yes },
  priorityCase "mortgage" "Der Kapitän konkurriert mit einer Schiffshypothek." mortgagePriority,
  priorityCase "duty-security" "Der Kapitän konkurriert mit der Sicherheit für Abgaben." { mortgagePriority with other := .dutySecurity },
  priorityCase "other-ship-creditor" "Der Kapitän konkurriert mit einem anderen Schiffsgläubiger."
    { mortgagePriority with other := .shipCreditorLien },
  rankingCase "wages-before-injury" "Heuer geht dem Personenschaden vor." ⟨crewWages, injury⟩,
  rankingCase "injury-before-wages" "Der Personenschaden soll der Heuer vorgehen." ⟨injury, crewWages⟩,
  rankingCase "equal-wages" "Zwei Besatzungsmitglieder machen Heuer geltend, entstanden zu verschiedenen Zeiten."
    ⟨crewWages, { crewWages with creditor := "Matrose Berg", arisen := some (date("2025-01-01")) }⟩,
  rankingCase "personal-before-property" "Der Personenschaden geht dem Sachschaden der Nummer 3 vor." ⟨injury, propertyDamage⟩,
  rankingCase "property-before-personal" "Der Sachschaden soll dem Personenschaden vorgehen." ⟨propertyDamage, injury⟩,
  rankingCase "salvage-before-earlier-wages" "Die Bergung wird nach der Entstehung der Heuer beendet."
    ⟨salvage, { crewWages with arisen := some (date("2026-05-01")) }⟩,
  rankingCase "wages-before-salvage" "Die Heuer entsteht nach Ende der Bergung." ⟨crewWages, salvage⟩,
  rankingCase "later-salvage-first" "Eine Wrackbeseitigung endet nach der Bergung." ⟨wreck, salvage⟩,
  rankingCase "earlier-salvage-behind" "Die Bergung endete vor der Wrackbeseitigung." ⟨salvage, wreck⟩,
  rankingCase "simultaneous-salvage" "Bergung und Wrackbeseitigung enden am selben Tag."
    ⟨salvage, { wreck with eventEnd := some (date("2026-07-20")) }⟩,
  rankingCase "salvage-before-social" "Die Bergung geht den Sozialversicherungsbeiträgen vor." ⟨salvage, social⟩,
  rankingCase "unlisted-claim" "Der Lieferant hat keine Schiffsgläubigerforderung." ⟨salvage, { crewWages with kind := .other }⟩
]

end Examples

def package : Package :=
  ⟨"ship-creditors", "Schiffsgläubiger nach §§ 596–604 HGB", Examples.cases⟩

end GermanLegalLean.HGB.ShipCreditors
