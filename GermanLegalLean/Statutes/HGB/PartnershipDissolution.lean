import GermanLegalLean.Statutes.BGB.AvoidanceGrounds
import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.HGB.PartnershipDissolution

open BGB (Branch Package PackageCase)
open BGB.AvoidanceGrounds (Moment)

abbrev Day := BGB.Deadlines.Date

/-! ### Quellen -/

abbrev expiry138 := "hgb.138.1.1.1.expiry-of-term"
abbrev insolv138 := "hgb.138.1.1.2.insolvency-opened"
abbrev courtDec138 := "hgb.138.1.1.3.court-decision"
abbrev resol138 := "hgb.138.1.1.4.resolution"
abbrev refusal138 := "hgb.138.2.1.1.refusal-for-lack-of-assets"
abbrev deletion138 := "hgb.138.2.1.2.deletion-for-lack-of-assets"
abbrev exception138 := "hgb.138.2.2.exception-partnership-with-natural-person"
abbrev contract138 := "hgb.138.3.1.further-grounds-by-contract"
abbrev courtReason139 := "hgb.139.1.1.important-reason-court-dissolution"
abbrev breach139 := "hgb.139.1.2.breach-is-important-reason"
abbrev clause139 := "hgb.139.2.1.contrary-clause-void"
abbrev threeQ140 := "hgb.140.1.three-quarters-majority"
abbrev filing141 := "hgb.141.1.1.filing-by-all-partners"
abbrev exOff141 := "hgb.141.1.2.insolvency-registered-ex-officio"
abbrev noEntry141 := "hgb.141.1.3.no-entry-on-deletion"
abbrev noHeirs141 := "hgb.141.2.1.filing-without-heirs"
abbrev continue142 := "hgb.142.1.1.continuation-after-removal-of-ground"
abbrev threeQ142 := "hgb.142.2.1.three-quarters-majority"
abbrev filing142 := "hgb.142.3.1.filing-by-all-partners"
abbrev liquidate143 := "hgb.143.1.1.liquidation-after-dissolution"
abbrev deletion143 := "hgb.143.1.2.deletion-only-with-remaining-assets"
abbrev otherAbw143 := "hgb.143.2.1.other-settlement-by-agreement"
abbrev consent143 := "hgb.143.2.2.consent-of-private-creditor-or-administrator"
abbrev rules143 := "hgb.143.3.1.statutory-rules-unless-contract-differs"
abbrev all144 := "hgb.144.1.1.all-partners-are-liquidators"
abbrev admin144 := "hgb.144.2.1.administrator-replaces-partner"
abbrev heirs144 := "hgb.144.3.1.heirs-appoint-joint-representative"
abbrev others144 := "hgb.144.4.1.others-by-contract-or-resolution"
abbrev majority144 := "hgb.144.5.1.majority-clause-does-not-cover-appointment"
abbrev court145 := "hgb.145.1.1.court-appointment-for-important-reason"
abbrev clause145 := "hgb.145.1.2.contrary-clause-void"
abbrev partner145 := "hgb.145.2.1.partner"
abbrev admin145 := "hgb.145.2.2.administrator"
abbrev rep145 := "hgb.145.2.3.joint-representative"
abbrev creditor145 := "hgb.145.2.4.private-creditor"
abbrev entitled145 := "hgb.145.3.1.outside-liquidator-entitled"
abbrev fixes145 := "hgb.145.3.2.court-fixes-remuneration"
abbrev appeal145 := "hgb.145.3.3.complaint-admissible-no-legal-complaint"
abbrev enforce145 := "hgb.145.3.4.enforcement-under-code-of-civil-procedure"
abbrev expire146 := "hgb.146.1.1.contractual-authority-expires"
abbrev joint146 := "hgb.146.1.2.liquidators-act-jointly"
abbrev fiction146 := "hgb.146.2.1.fiction-until-knowledge"
abbrev filing147 := "hgb.147.1.1.filing-by-all-partners"
abbrev changes147 := "hgb.147.1.2.changes-filed"
abbrev noHeirs147 := "hgb.147.1.3.filing-without-heirs"
abbrev exOff147 := "hgb.147.2.1.court-appointed-registered-ex-officio"
abbrev instr148 := "hgb.148.1.1.liquidators-follow-instructions"
abbrev consent148 := "hgb.148.1.2.majority-needs-consent-of-administrators-and-creditors"
abbrev duties148 := "hgb.148.2.1.duties-of-liquidation"
abbrev newBiz148 := "hgb.148.2.2.new-transactions-permitted"
abbrev sign148 := "hgb.148.3.1.liquidation-addition-to-signature"
abbrev letter148 := "hgb.148.3.2.addition-on-business-letters"
abbrev balance148 := "hgb.148.4.1.balance-at-start-and-end"
abbrev creditors148 := "hgb.148.5.1.creditors-first"
abbrev retain148 := "hgb.148.5.2.retention-for-undue-or-disputed"
abbrev refund148 := "hgb.148.6.1.contributions-refunded"
abbrev inKind148 := "hgb.148.6.2.in-kind-at-value-on-contribution"
abbrev service148 := "hgb.148.6.3.no-refund-for-services-or-use"
abbrev prov148 := "hgb.148.7.1.provisional-distribution"
abbrev final148 := "hgb.148.8.1.final-distribution-by-capital-shares"
abbrev shortfall149 := "hgb.149.1.contribution-to-shortfall-by-capital-shares"
abbrev default149 := "hgb.149.2.default-borne-by-others"
abbrev extinct150 := "hgb.150.1.extinction-filed-by-all-liquidators"
abbrev five151 := "hgb.151.1.1.five-years"
abbrev start151 := "hgb.151.2.1.start-at-knowledge-or-registration"
abbrev effect151 := "hgb.151.3.1.effect-against-partners"
abbrev custody152 := "hgb.152.1.1.records-custody"
abbrev courtCust152 := "hgb.152.1.2.court-designates-custodian"
abbrev inspect152 := "hgb.152.2.1.partners-and-heirs-keep-inspection"

private def branch (subject : String) (t : Option Tick) (id : String) (sources : List String) (outcome : String)
    (g : Guard) : Branch String :=
  ⟨id, sources, subject, outcome, g, if g.established then t else none⟩

private def before (a b : Day) : Bool := compare a b == .lt
private def notAfter (a b : Day) : Bool := compare a b != .gt
private def earlierOf (a b : Day) : Day := if before a b then a else b
private def plusMonths (d : Day) (n : Nat) : Day := d.addMonthsClip (Std.Time.Month.Offset.ofNat n)
private def atOrBefore (d : Option Day) (limit : Day) : Bool := match d with | some x => notAfter x limit | none => false
private def allIn (xs ys : List String) : Bool := xs.all fun x => ys.contains x
/-- Mindestens drei Viertel der abgegebenen Stimmen. -/
private def threeQuarters (yes cast : Nat) : Bool := 0 < cast && 3 * cast ≤ 4 * yes

/-- Gemeinsame Eingaben jeder Prüfung. -/
structure Ctx where
  name : String
  atTime : Moment
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Ctx.base (c : Ctx) (source : String) : Guard := .all [
  .check "Der Gegenstand der Prüfung ist bezeichnet" (!c.name.isEmpty),
  .fact "Der ausgewiesene HGB-Stand gilt für den geprüften Zeitpunkt" c.pinnedVersionApplies [source]]

inductive PartnerKind where
  | natural | legalEntity | partnershipWithNatural | partnershipWithoutNatural
  deriving BEq, DecidableEq, Repr

inductive Reason where
  | time | insolvency | court | resolution | refusal | deletion | contract | death | creditorNotice | partnerInsolvency
  deriving BEq, DecidableEq, Repr

/-! ### §§ 138 bis 140: Auflösung -/

structure Dissolution extends Ctx where
  partners : List String
  /-- Art der persönlich haftenden Gesellschafter. -/
  liable : List PartnerKind
  termEnd : Option Day := none
  insolvencyOn : Option Day := none
  courtFinalOn : Option Day := none
  resolutionOn : Option Day := none
  majorityClause : Bool := false
  votesFor : Nat := 0
  votesCast : Nat := 0
  refusalFinalOn : Option Day := none
  deletedOn : Option Day := none
  contractGroundOn : Option Day := none
  contractAgrees : Evidence := .unknown
  deriving Repr

def Dissolution.capitalOnly (a : Dissolution) : Bool := !a.liable.isEmpty && a.liable.all fun k => k != .natural
def Dissolution.exempt (a : Dissolution) : Bool := a.liable.any fun k => k == .partnershipWithNatural
def Dissolution.threeQ (a : Dissolution) : Bool := threeQuarters a.votesFor a.votesCast
/-- Ohne Mehrheitsklausel ist Einstimmigkeit aller Gesellschafter erforderlich (Lesart, siehe Modellgrenzen). -/
def Dissolution.carried (a : Dissolution) : Bool :=
  if a.majorityClause then a.threeQ
  else 0 < a.partners.length && a.votesFor == a.partners.length && a.votesCast == a.partners.length

def Dissolution.byTime (a : Dissolution) : Guard := .all [
  a.base expiry138,
  .check "Die Zeit, für die die Gesellschaft eingegangen wurde, ist abgelaufen"
    (match a.termEnd with | some e => before e a.atTime.day | none => false)]

def Dissolution.byInsolvency (a : Dissolution) : Guard := .all [
  a.base insolv138,
  .check "Das Insolvenzverfahren über das Vermögen der Gesellschaft ist eröffnet" (atOrBefore a.insolvencyOn a.atTime.day)]

def Dissolution.byCourt (a : Dissolution) : Guard := .all [
  a.base courtDec138,
  .check "Die gerichtliche Entscheidung über die Auflösung ist rechtskräftig" (atOrBefore a.courtFinalOn a.atTime.day)]

def Dissolution.byResolution (a : Dissolution) : Guard := .all [
  a.base resol138,
  .check "Der Auflösungsbeschluss ist gefasst" (atOrBefore a.resolutionOn a.atTime.day),
  .check "Der Beschluss hat die erforderliche Mehrheit" a.carried]

def Dissolution.majority (a : Dissolution) : Guard := .all [
  a.base threeQ140,
  .check "Nach dem Gesellschaftsvertrag entscheidet die Mehrheit der Stimmen" a.majorityClause,
  .check "Der Beschluss hat mindestens drei Viertel der abgegebenen Stimmen" a.threeQ]

def Dissolution.noNatural (a : Dissolution) : Guard := .all [
  .check "Kein persönlich haftender Gesellschafter ist eine natürliche Person" a.capitalOnly,
  .check "Zu den persönlich haftenden Gesellschaftern gehört keine Personengesellschaft mit natürlichem persönlich haftendem Gesellschafter" (!a.exempt)]

def Dissolution.byRefusal (a : Dissolution) : Guard := .all [
  a.base refusal138, a.noNatural,
  .check "Der Beschluss über die Ablehnung der Eröffnung mangels Masse ist rechtskräftig" (atOrBefore a.refusalFinalOn a.atTime.day)]

def Dissolution.byDeletion (a : Dissolution) : Guard := .all [
  a.base deletion138, a.noNatural,
  .check "Die Gesellschaft ist wegen Vermögenslosigkeit gelöscht" (atOrBefore a.deletedOn a.atTime.day)]

def Dissolution.exception (a : Dissolution) : Guard := .all [
  a.base exception138,
  .check "Kein persönlich haftender Gesellschafter ist eine natürliche Person" a.capitalOnly,
  .check "Zu den persönlich haftenden Gesellschaftern gehört eine Personengesellschaft mit natürlichem persönlich haftendem Gesellschafter" a.exempt,
  .check "Die Eröffnung wurde mangels Masse abgelehnt oder die Gesellschaft ist gelöscht"
    (a.refusalFinalOn.isSome || a.deletedOn.isSome)]

def Dissolution.byContract (a : Dissolution) : Guard := .all [
  a.base contract138,
  .fact "Der Gesellschaftsvertrag vereinbart diesen weiteren Auflösungsgrund" a.contractAgrees [contract138],
  .check "Der vereinbarte Grund ist eingetreten" (atOrBefore a.contractGroundOn a.atTime.day)]

/-- Frühester Tag, an dem ein Auflösungsgrund eingetreten ist. -/
def Dissolution.dissolvedOn (a : Dissolution) : Option Day :=
  let ds : List (Guard × Option Day) :=
    [(a.byTime, a.termEnd), (a.byInsolvency, a.insolvencyOn), (a.byCourt, a.courtFinalOn),
     (a.byResolution, a.resolutionOn), (a.byRefusal, a.refusalFinalOn), (a.byDeletion, a.deletedOn),
     (a.byContract, a.contractGroundOn)]
  ds.foldl (fun acc p =>
    match acc, (if p.1.established then p.2 else none) with
    | some x, some y => some (earlierOf x y)
    | none, y => y
    | x, none => x) none

def Dissolution.findings (a : Dissolution) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "time" [expiry138] "Die Gesellschaft ist durch Ablauf der Zeit aufgelöst" a.byTime,
   b "insolvency" [insolv138] "Die Gesellschaft ist durch Eröffnung des Insolvenzverfahrens aufgelöst" a.byInsolvency,
   b "court" [courtDec138] "Die Gesellschaft ist durch gerichtliche Entscheidung aufgelöst" a.byCourt,
   b "resolution" [resol138] "Die Gesellschaft ist durch Auflösungsbeschluss aufgelöst" a.byResolution,
   b "majority" [threeQ140] "Der Auflösungsbeschluss hat die Dreiviertelmehrheit des § 140" a.majority,
   b "refusal" [refusal138] "Die Gesellschaft ohne natürlichen persönlich Haftenden ist durch die Ablehnung mangels Masse aufgelöst" a.byRefusal,
   b "deletion" [deletion138] "Die Gesellschaft ohne natürlichen persönlich Haftenden ist durch die Löschung aufgelöst" a.byDeletion,
   b "exception" [exception138] "Die Auflösung nach Absatz 2 Satz 1 tritt wegen der Personengesellschaft hinter dem persönlich Haftenden nicht ein" a.exception,
   b "contract" [contract138] "Die Gesellschaft ist durch einen vereinbarten Grund aufgelöst" a.byContract]

/-! #### § 139: Auflösung durch gerichtliche Entscheidung -/

inductive Breach where
  | none | intentional | grossNegligence | negligent | impossible
  deriving BEq, DecidableEq, Repr

structure CourtDissolution extends Ctx where
  partners : List String
  applicant : String
  breacher : Option String := none
  breach : Breach := .none
  essentialDuty : Evidence := .unknown
  importantReason : Evidence := .unknown
  unreasonable : Evidence := .unknown
  clauseRestricts : Bool := false
  deriving Repr

def CourtDissolution.isPartner (a : CourtDissolution) : Bool := a.partners.contains a.applicant

def CourtDissolution.regular (a : CourtDissolution) : Guard := .all [
  a.base courtReason139,
  .check "Der Antragsteller ist Gesellschafter" a.isPartner,
  .fact "Ein wichtiger Grund liegt vor" a.importantReason [courtReason139],
  .fact "Die Fortsetzung der Gesellschaft ist dem Antragsteller nicht zuzumuten" a.unreasonable [courtReason139]]

def CourtDissolution.breachReason (a : CourtDissolution) : Guard := .all [
  a.base breach139,
  .check "Der Antragsteller ist Gesellschafter" a.isPartner,
  .check "Ein anderer Gesellschafter ist der Verpflichtete"
    (match a.breacher with | some b => a.partners.contains b && b != a.applicant | none => false),
  .fact "Die Verpflichtung ist eine wesentliche Verpflichtung nach dem Gesellschaftsvertrag" a.essentialDuty [breach139],
  .check "Die Verpflichtung ist vorsätzlich oder grob fahrlässig verletzt oder ihre Erfüllung ist unmöglich geworden"
    (a.breach == .intentional || a.breach == .grossNegligence || a.breach == .impossible)]

def CourtDissolution.clauseVoid (a : CourtDissolution) : Guard := .all [
  a.base clause139,
  .check "Der Gesellschaftsvertrag schließt das Recht, die Auflösung aus wichtigem Grund zu verlangen, aus oder beschränkt es" a.clauseRestricts]

def CourtDissolution.findings (a : CourtDissolution) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "regular" [courtReason139] "Das Gericht kann die Auflösung aus wichtigem Grund aussprechen" a.regular,
   b "breach" [breach139] "Die Pflichtverletzung oder Unmöglichkeit ist ein wichtiger Grund" a.breachReason,
   b "clause" [clause139] "Die Vereinbarung über den Ausschluss oder die Beschränkung ist unwirksam" a.clauseVoid]

/-! ### §§ 141, 142, 150: Anmeldungen -/

private def exemptFromFiling (r : Reason) : Bool := r == .insolvency || r == .refusal || r == .deletion

structure Filing extends Ctx where
  reason : Reason
  /-- Die übrigen Gesellschafter. -/
  partners : List String
  heirs : List String := []
  applicants : List String
  heirsObstacle : Evidence := .unknown
  deriving Repr

def Filing.required (a : Filing) : List String := a.partners ++ (if a.reason == .death then a.heirs else [])

def Filing.complete (a : Filing) : Guard := .all [
  a.base filing141,
  .check "Die Auflösung ist nicht durch Eröffnung oder Ablehnung des Insolvenzverfahrens oder Löschung eingetreten" (!exemptFromFiling a.reason),
  .check "Es sind Gesellschafter zur Anmeldung verpflichtet" (!a.required.isEmpty),
  .check "Sämtliche Gesellschafter haben die Auflösung angemeldet" (allIn a.required a.applicants)]

def Filing.exOfficio (a : Filing) : Guard := .all [
  a.base exOff141,
  .check "Das Insolvenzverfahren ist eröffnet oder die Eröffnung mangels Masse abgelehnt" (a.reason == .insolvency || a.reason == .refusal)]

def Filing.noEntry (a : Filing) : Guard := .all [
  a.base noEntry141,
  .check "Die Gesellschaft ist wegen Vermögenslosigkeit gelöscht" (a.reason == .deletion)]

def Filing.withoutHeirs (a : Filing) : Guard := .all [
  a.base noHeirs141,
  .check "Die Gesellschaft ist aufgrund einer Vereinbarung im Gesellschaftsvertrag durch den Tod eines Gesellschafters aufgelöst" (a.reason == .death),
  .fact "Der Mitwirkung der Erben stehen besondere Hindernisse entgegen" a.heirsObstacle [noHeirs141],
  .check "Die übrigen Gesellschafter haben die Auflösung sämtlich angemeldet" (!a.partners.isEmpty && allIn a.partners a.applicants)]

def Filing.findings (a : Filing) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "complete" [filing141] "Die Auflösung ist von sämtlichen Gesellschaftern angemeldet" a.complete,
   b "ex-officio" [exOff141] "Das Gericht trägt die Auflösung und ihren Grund von Amts wegen ein" a.exOfficio,
   b "no-entry" [noEntry141] "Die Eintragung der Auflösung entfällt" a.noEntry,
   b "without-heirs" [noHeirs141] "Die Anmeldung kann ohne Mitwirkung der Erben erfolgen" a.withoutHeirs]

/-! #### § 142: Fortsetzung -/

structure Continuation extends Ctx where
  partners : List String
  dissolvedOn : Option Day := none
  groundRemoved : Evidence := .unknown
  resolutionOn : Option Day := none
  majorityClause : Bool := false
  votesFor : Nat := 0
  votesCast : Nat := 0
  applicants : List String := []
  deriving Repr

def Continuation.threeQ (a : Continuation) : Bool := threeQuarters a.votesFor a.votesCast
def Continuation.carried (a : Continuation) : Bool :=
  if a.majorityClause then a.threeQ
  else 0 < a.partners.length && a.votesFor == a.partners.length && a.votesCast == a.partners.length

def Continuation.resolved (a : Continuation) : Guard := .all [
  a.base continue142,
  .check "Die Gesellschaft ist aufgelöst und der Beschluss nach der Auflösung gefasst"
    (match a.dissolvedOn, a.resolutionOn with | some d, some r => notAfter d r && notAfter r a.atTime.day | _, _ => false),
  .fact "Der Auflösungsgrund ist beseitigt" a.groundRemoved [continue142],
  .check "Der Fortsetzungsbeschluss hat die erforderliche Mehrheit" a.carried]

def Continuation.majority (a : Continuation) : Guard := .all [
  a.base threeQ142,
  .check "Nach dem Gesellschaftsvertrag entscheidet die Mehrheit der Stimmen" a.majorityClause,
  .check "Der Beschluss hat mindestens drei Viertel der abgegebenen Stimmen" a.threeQ]

def Continuation.filing (a : Continuation) : Guard := .all [
  a.base filing142,
  .check "Die Fortsetzung ist beschlossen" (atOrBefore a.resolutionOn a.atTime.day),
  .check "Sämtliche Gesellschafter haben die Fortsetzung angemeldet" (!a.partners.isEmpty && allIn a.partners a.applicants)]

def Continuation.findings (a : Continuation) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "resolved" [continue142] "Die Gesellschafter können die Fortsetzung beschließen" a.resolved,
   b "majority" [threeQ142] "Der Fortsetzungsbeschluss bedarf einer Mehrheit von drei Vierteln der abgegebenen Stimmen" a.majority,
   b "filing" [filing142] "Die Fortsetzung ist von sämtlichen Gesellschaftern anzumelden" a.filing]

/-! #### § 150: Erlöschen der Firma -/

structure Extinction extends Ctx where
  liquidators : List String
  applicants : List String := []
  liquidationEndedOn : Option Day := none
  deriving Repr

def Extinction.filed (a : Extinction) : Guard := .all [
  a.base extinct150,
  .check "Die Liquidation ist beendet" (atOrBefore a.liquidationEndedOn a.atTime.day),
  .check "Es sind Liquidatoren vorhanden" (!a.liquidators.isEmpty),
  .check "Sämtliche Liquidatoren haben das Erlöschen der Firma angemeldet" (allIn a.liquidators a.applicants)]

def Extinction.findings (a : Extinction) : List (Branch String) :=
  [branch a.name a.atTime.tick? "filed" [extinct150] "Das Erlöschen der Firma ist von sämtlichen Liquidatoren angemeldet" a.filed]

/-! ### § 143: Liquidation -/

structure Liquidation extends Ctx where
  reason : Reason
  partners : List String
  assetsFound : Evidence := .unknown
  /-- Gesellschafter, die eine andere Art der Abwicklung vereinbart haben. -/
  agreeing : List String := []
  consent : Evidence := .unknown
  selfAdministration : Bool := false
  debtorConsent : Evidence := .unknown
  contractDifferent : Evidence := .unknown
  deriving Repr

def Liquidation.required (a : Liquidation) : Guard := .all [
  a.base liquidate143,
  .check "Die Gesellschaft ist aufgelöst und nicht durch Insolvenzverfahren oder Löschung" (a.reason != .insolvency && a.reason != .deletion)]

def Liquidation.afterDeletion (a : Liquidation) : Guard := .all [
  a.base deletion143,
  .check "Die Gesellschaft ist durch Löschung wegen Vermögenslosigkeit aufgelöst" (a.reason == .deletion),
  .fact "Nach der Löschung ist verteilbares Vermögen vorhanden" a.assetsFound [deletion143]]

def Liquidation.otherSettlement (a : Liquidation) : Guard := .all [
  a.base otherAbw143,
  .check "Es gibt Gesellschafter" (!a.partners.isEmpty),
  .check "Sämtliche Gesellschafter haben eine andere Art der Abwicklung vereinbart" (allIn a.partners a.agreeing)]

def Liquidation.consentNeeded (a : Liquidation) : Guard := .all [
  a.base consent143,
  .check "Die Gesellschaft ist durch Kündigung eines Privatgläubigers oder Insolvenz eines Gesellschafters aufgelöst"
    (a.reason == .creditorNotice || a.reason == .partnerInsolvency),
  .check "Eine andere Art der Abwicklung ist vereinbart" (allIn a.partners a.agreeing && !a.partners.isEmpty),
  .any [
    .all [.check "Es ist keine Eigenverwaltung angeordnet" (!a.selfAdministration),
          .fact "Der Privatgläubiger oder der Insolvenzverwalter stimmt zu" a.consent [consent143]],
    .all [.check "Im Insolvenzverfahren ist Eigenverwaltung angeordnet" a.selfAdministration,
          .fact "Der Schuldner stimmt zu" a.debtorConsent [consent143]]]]

def Liquidation.statutoryRules (a : Liquidation) : Guard := .all [
  a.required,
  a.base rules143,
  .deny (.fact "Der Gesellschaftsvertrag bestimmt etwas anderes" a.contractDifferent [rules143])]

def Liquidation.findings (a : Liquidation) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "required" [liquidate143] "Nach der Auflösung findet die Liquidation statt" a.required,
   b "after-deletion" [deletion143] "Nach der Löschung findet eine Liquidation statt, weil Vermögen vorhanden ist" a.afterDeletion,
   b "other" [otherAbw143] "Die Gesellschafter können eine andere Art der Abwicklung vereinbaren" a.otherSettlement,
   b "consent" [consent143] "Die andere Art der Abwicklung ist wirksam vereinbart" a.consentNeeded,
   b "rules" [rules143] "Die Liquidation folgt den Vorschriften dieses Titels" a.statutoryRules]

/-! ### §§ 144, 145: Liquidatoren -/

inductive Basis where
  | statute | contract | resolution
  deriving BEq, DecidableEq, Repr

structure Liquidators extends Ctx where
  partners : List String
  /-- Gesellschafter mit Insolvenzverwalter (Gesellschafter, Verwalter). -/
  administrators : List (String × String) := []
  heirs : List String := []
  heirRepresentative : Option String := none
  liquidators : List String
  basis : Basis := .statute
  majorityClause : Bool := false
  contractCoversAppointment : Evidence := .unknown
  deriving Repr

def Liquidators.administratorOf (a : Liquidators) (p : String) : Option String :=
  (a.administrators.find? fun x => x.1 == p).map (·.2)

def Liquidators.called (a : Liquidators) : List String :=
  a.partners.map fun p => (a.administratorOf p).getD p

def Liquidators.statutory (a : Liquidators) : Guard := .all [
  a.base all144,
  .check "Die Liquidatoren beruhen auf dem Gesetz" (a.basis == .statute),
  .check "Es gibt Gesellschafter" (!a.partners.isEmpty),
  .check "Jeder Gesellschafter ohne Insolvenzverwalter ist zum Liquidator berufen"
    (a.partners.all fun p => (a.administratorOf p).isSome || a.liquidators.contains p)]

def Liquidators.administrator (a : Liquidators) : Guard := .all [
  a.base admin144,
  .check "Über das Vermögen eines Gesellschafters ist das Insolvenzverfahren eröffnet und ein Verwalter bestellt" (!a.administrators.isEmpty),
  .check "Der Insolvenzverwalter ist Liquidator und der Gesellschafter nicht"
    (a.administrators.all fun x => a.partners.contains x.1 && a.liquidators.contains x.2 && !a.liquidators.contains x.1)]

def Liquidators.heirGroup (a : Liquidators) : Guard := .all [
  a.base heirs144,
  .check "Mehrere Erben eines Gesellschafters sind vorhanden" (2 ≤ a.heirs.length),
  .check "Die Erben haben einen gemeinsamen Vertreter bestellt" a.heirRepresentative.isSome]

def Liquidators.others (a : Liquidators) : Guard := .all [
  a.base others144,
  .check "Die Berufung beruht auf dem Gesellschaftsvertrag oder einem Beschluss" (a.basis != .statute),
  .check "Es sind Liquidatoren berufen" (!a.liquidators.isEmpty)]

def Liquidators.majorityNotCovered (a : Liquidators) : Guard := .all [
  a.base majority144,
  .check "Nach dem Gesellschaftsvertrag entscheidet die Mehrheit der Stimmen" a.majorityClause,
  .deny (.fact "Der Gesellschaftsvertrag erfasst Berufung und Abberufung ausdrücklich" a.contractCoversAppointment [majority144])]

def Liquidators.findings (a : Liquidators) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "all" [all144] "Alle Gesellschafter sind zur Liquidation berufen" a.statutory,
   b "administrator" [admin144] "Der Insolvenzverwalter tritt an die Stelle des Gesellschafters" a.administrator,
   b "heirs" [heirs144] "Die Erben haben einen gemeinsamen Vertreter zu bestellen" a.heirGroup,
   b "others" [others144] "Einzelne Gesellschafter oder andere Personen können zu Liquidatoren berufen werden" a.others,
   b "majority" [majority144] "Die Mehrheitsklausel gilt im Zweifel nicht für Berufung und Abberufung eines Liquidators" a.majorityNotCovered]

/-! #### § 145: Gerichtliche Berufung und Abberufung -/

structure CourtLiquidator extends Ctx where
  seat : String
  court : String
  partners : List String
  administrators : List String := []
  heirRepresentative : Option String := none
  creditor : Option String := none
  applicant : String
  importantReason : Evidence := .unknown
  clauseExcludes : Bool := false
  deriving Repr

def CourtLiquidator.isPartner (a : CourtLiquidator) : Bool := a.partners.contains a.applicant
def CourtLiquidator.isAdministrator (a : CourtLiquidator) : Bool := a.administrators.contains a.applicant
def CourtLiquidator.isRepresentative (a : CourtLiquidator) : Bool := a.heirRepresentative == some a.applicant
def CourtLiquidator.isCreditor (a : CourtLiquidator) : Bool := a.creditor == some a.applicant

def CourtLiquidator.partner (a : CourtLiquidator) : Guard := .all [
  a.base partner145, .check "Der Antragsteller ist Gesellschafter" a.isPartner]
def CourtLiquidator.administrator (a : CourtLiquidator) : Guard := .all [
  a.base admin145, .check "Der Antragsteller ist Insolvenzverwalter über das Vermögen eines Gesellschafters" a.isAdministrator]
def CourtLiquidator.representative (a : CourtLiquidator) : Guard := .all [
  a.base rep145, .check "Der Antragsteller ist der gemeinsame Vertreter der Erben" a.isRepresentative]
def CourtLiquidator.privateCreditor (a : CourtLiquidator) : Guard := .all [
  a.base creditor145, .check "Der Antragsteller ist der kündigende Privatgläubiger eines Gesellschafters" a.isCreditor]

def CourtLiquidator.appointment (a : CourtLiquidator) : Guard := .all [
  a.base court145,
  .any [a.partner, a.administrator, a.representative, a.privateCreditor],
  .fact "Ein wichtiger Grund liegt vor" a.importantReason [court145],
  .check "Das Gericht ist das Gericht des Gesellschaftssitzes" (a.court == a.seat)]

def CourtLiquidator.clauseVoid (a : CourtLiquidator) : Guard := .all [
  a.base clause145,
  .check "Der Gesellschaftsvertrag schließt das Recht auf gerichtliche Berufung und Abberufung aus" a.clauseExcludes]

def CourtLiquidator.findings (a : CourtLiquidator) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "appointment" [court145] "Das Gericht kann den Liquidator aus wichtigem Grund berufen oder abberufen" a.appointment,
   b "clause" [clause145] "Die Vereinbarung, die das Recht ausschließt, ist unwirksam" a.clauseVoid,
   b "partner" [partner145] "Der Gesellschafter ist Beteiligter" a.partner,
   b "administrator" [admin145] "Der Insolvenzverwalter ist Beteiligter" a.administrator,
   b "representative" [rep145] "Der gemeinsame Vertreter ist Beteiligter" a.representative,
   b "creditor" [creditor145] "Der Privatgläubiger ist Beteiligter" a.privateCreditor]

inductive Appeal where
  | complaint | legalComplaint
  deriving BEq, DecidableEq, Repr

structure Remuneration extends Ctx where
  liquidator : String
  partners : List String
  agreed : Bool := false
  courtFixed : Bool := false
  appeal : Appeal := .complaint
  finalOn : Option Day := none
  deriving Repr

def Remuneration.outsider (a : Remuneration) : Bool := !a.partners.contains a.liquidator

def Remuneration.entitled (a : Remuneration) : Guard := .all [
  a.base entitled145,
  .check "Der Liquidator gehört nicht zu den Gesellschaftern" a.outsider]

def Remuneration.courtFixes (a : Remuneration) : Guard := .all [
  a.base fixes145,
  .check "Der Liquidator gehört nicht zu den Gesellschaftern" a.outsider,
  .check "Liquidator und Gesellschaft haben sich nicht geeinigt" (!a.agreed),
  .check "Das Gericht hat die Aufwendungen und die Vergütung festgesetzt" a.courtFixed]

def Remuneration.complaint (a : Remuneration) : Guard := .all [
  a.base appeal145,
  .check "Das Gericht hat entschieden" a.courtFixed,
  .check "Das Rechtsmittel ist die Beschwerde" (a.appeal == .complaint)]

def Remuneration.legalComplaintExcluded (a : Remuneration) : Guard := .all [
  a.base appeal145,
  .check "Das Gericht hat entschieden" a.courtFixed,
  .check "Das Rechtsmittel ist die Rechtsbeschwerde" (a.appeal == .legalComplaint)]

def Remuneration.enforceable (a : Remuneration) : Guard := .all [
  a.base enforce145,
  .check "Das Gericht hat entschieden" a.courtFixed,
  .check "Die Entscheidung ist rechtskräftig" (atOrBefore a.finalOn a.atTime.day)]

def Remuneration.findings (a : Remuneration) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "entitled" [entitled145] "Der Liquidator hat Anspruch auf Ersatz der Aufwendungen und auf Vergütung" a.entitled,
   b "court-fixes" [fixes145] "Das Gericht setzt Aufwendungen und Vergütung fest" a.courtFixes,
   b "complaint" [appeal145] "Gegen die Entscheidung ist die Beschwerde zulässig" a.complaint,
   b "no-legal-complaint" [appeal145] "Die Rechtsbeschwerde ist ausgeschlossen" a.legalComplaintExcluded,
   b "enforceable" [enforce145] "Aus der Entscheidung findet die Zwangsvollstreckung statt" a.enforceable]

/-! ### § 146: Geschäftsführungs- und Vertretungsbefugnis -/

structure Authority extends Ctx where
  dissolvedOn : Option Day := none
  /-- Gesellschafter, dem der Gesellschaftsvertrag die Befugnis übertragen hat. -/
  holder : Option String := none
  liquidators : List String
  actors : List String := []
  actDay : Day
  knowledgeDay : Option Day := none
  /-- Tag, von dem an der Gesellschafter die Auflösung kennen muss. -/
  knowableDay : Option Day := none
  deriving Repr

def Authority.dissolved (a : Authority) : Bool := atOrBefore a.dissolvedOn a.atTime.day

/-- Ende der Fiktion: der frühere der Tage von Kenntnis und Kennenmüssen. -/
def Authority.knownFrom (a : Authority) : Option Day :=
  match a.knowledgeDay, a.knowableDay with
  | some k, some m => some (earlierOf k m)
  | some k, none => some k
  | none, m => m

def Authority.expires (a : Authority) : Guard := .all [
  a.base expire146,
  .check "Die Gesellschaft ist aufgelöst" a.dissolved,
  .check "Einem Gesellschafter ist im Gesellschaftsvertrag die Befugnis übertragen" a.holder.isSome]

def Authority.joint (a : Authority) : Guard := .all [
  a.base joint146,
  .check "Die Gesellschaft ist aufgelöst" a.dissolved,
  .check "Es sind Liquidatoren vorhanden" (!a.liquidators.isEmpty),
  .check "Sämtliche Liquidatoren handeln gemeinsam" (allIn a.liquidators a.actors)]

def Authority.fiction (a : Authority) : Guard := .all [
  a.base fiction146,
  .check "Die Gesellschaft ist zur Zeit des Handelns aufgelöst"
    (match a.dissolvedOn with | some d => notAfter d a.actDay && notAfter a.actDay a.atTime.day | none => false),
  .check "Der Gesellschafter mit vertraglicher Befugnis handelt"
    (match a.holder with | some h => a.actors.contains h | none => false),
  .check "Der Gesellschafter kannte die Auflösung zur Zeit des Handelns nicht und musste sie nicht kennen"
    (match a.knownFrom with | some e => before a.actDay e | none => true)]

def Authority.findings (a : Authority) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "expires" [expire146] "Die vertragliche Befugnis zur Geschäftsführung und Vertretung ist erloschen" a.expires,
   b "joint" [joint146] "Die Befugnis steht allen Liquidatoren gemeinsam zu" a.joint,
   b "fiction" [fiction146] "Die bisherige Befugnis gilt zugunsten des Gesellschafters als fortbestehend" a.fiction]

/-! ### § 147: Anmeldung der Liquidatoren -/

structure LiquidatorFiling extends Ctx where
  partners : List String
  heirs : List String := []
  death : Bool := false
  applicants : List String
  liquidators : List String
  powerStated : Bool := false
  changeOn : Option Day := none
  heirsObstacle : Evidence := .unknown
  factsMatch : Evidence := .unknown
  courtAppointed : Bool := false
  courtRemoved : Bool := false
  deriving Repr

def LiquidatorFiling.required (a : LiquidatorFiling) : List String := a.partners ++ (if a.death then a.heirs else [])

def LiquidatorFiling.initial (a : LiquidatorFiling) : Guard := .all [
  a.base filing147,
  .check "Es sind Liquidatoren berufen" (!a.liquidators.isEmpty),
  .check "Die Vertretungsbefugnis der Liquidatoren ist angemeldet" a.powerStated,
  .check "Sämtliche Gesellschafter haben die Anmeldung vorgenommen" (!a.required.isEmpty && allIn a.required a.applicants)]

def LiquidatorFiling.change (a : LiquidatorFiling) : Guard := .all [
  a.base changes147,
  .check "In der Person des Liquidators oder in seiner Vertretungsbefugnis ist eine Änderung eingetreten" (atOrBefore a.changeOn a.atTime.day),
  .check "Sämtliche Gesellschafter haben die Änderung angemeldet" (!a.required.isEmpty && allIn a.required a.applicants)]

def LiquidatorFiling.withoutHeirs (a : LiquidatorFiling) : Guard := .all [
  a.base noHeirs147,
  .check "Ein Gesellschafter ist gestorben" a.death,
  .fact "Die Anmeldung entspricht den Tatsachen" a.factsMatch [noHeirs147],
  .fact "Der Mitwirkung der Erben stehen besondere Hindernisse entgegen" a.heirsObstacle [noHeirs147],
  .check "Die übrigen Gesellschafter haben die Anmeldung sämtlich vorgenommen" (!a.partners.isEmpty && allIn a.partners a.applicants)]

def LiquidatorFiling.exOfficio (a : LiquidatorFiling) : Guard := .all [
  a.base exOff147,
  .check "Der Liquidator ist gerichtlich berufen oder abberufen" (a.courtAppointed || a.courtRemoved)]

def LiquidatorFiling.findings (a : LiquidatorFiling) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "initial" [filing147] "Die Liquidatoren und ihre Vertretungsbefugnis sind von sämtlichen Gesellschaftern angemeldet" a.initial,
   b "change" [changes147] "Die Änderung ist von sämtlichen Gesellschaftern angemeldet" a.change,
   b "without-heirs" [noHeirs147] "Die Eintragung kann ohne Mitwirkung der Erben erfolgen" a.withoutHeirs,
   b "ex-officio" [exOff147] "Das Gericht trägt die gerichtliche Berufung oder Abberufung von Amts wegen ein" a.exOfficio]

/-! ### § 148 Absätze 1 bis 4: Rechtsstellung -/

structure Instructions extends Ctx where
  majorityClause : Bool := false
  resolutionAdopted : Bool := false
  followed : Bool := false
  /-- Beteiligte nach § 145 Absatz 2 Nummer 2 und 4 (Insolvenzverwalter, Privatgläubiger). -/
  mustConsent : List String := []
  consenting : List String := []
  deriving Repr

def Instructions.bound (a : Instructions) : Guard := .all [
  a.base instr148,
  .check "Die Beteiligten haben eine Weisung zur Geschäftsführung beschlossen" a.resolutionAdopted,
  .check "Der Liquidator folgt der Weisung" a.followed]

def Instructions.consent (a : Instructions) : Guard := .all [
  a.base consent148,
  .check "Nach dem Gesellschaftsvertrag entscheidet die Mehrheit der Stimmen" a.majorityClause,
  .check "Ein Beschluss ist gefasst" a.resolutionAdopted,
  .check "Es sind Beteiligte nach § 145 Absatz 2 Nummer 2 oder 4 vorhanden" (!a.mustConsent.isEmpty),
  .check "Sämtliche Insolvenzverwalter und Privatgläubiger haben zugestimmt" (allIn a.mustConsent a.consenting)]

def Instructions.findings (a : Instructions) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "bound" [instr148] "Der Liquidator hat den Weisungen der Beteiligten Folge zu leisten" a.bound,
   b "consent" [consent148] "Der Mehrheitsbeschluss ist mit Zustimmung der Verwalter und Privatgläubiger wirksam" a.consent]

structure Tasks extends Ctx where
  businessEnded : Bool := false
  claimsCollected : Bool := false
  assetsConverted : Bool := false
  newTransaction : Bool := false
  servesEnding : Evidence := .unknown
  deriving Repr

def Tasks.duties (a : Tasks) : Guard := .all [
  a.base duties148,
  .check "Die laufenden Geschäfte sind beendigt" a.businessEnded,
  .check "Die Forderungen der Gesellschaft sind eingezogen" a.claimsCollected,
  .check "Das übrige Vermögen ist in Geld umgesetzt" a.assetsConverted]

def Tasks.newBusiness (a : Tasks) : Guard := .all [
  a.base newBiz148,
  .check "Ein neues Geschäft wird eingegangen" a.newTransaction,
  .fact "Das neue Geschäft dient der Beendigung der laufenden Geschäfte" a.servesEnding [newBiz148]]

def Tasks.findings (a : Tasks) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "duties" [duties148] "Die Liquidatoren haben die Abwicklungsaufgaben erfüllt" a.duties,
   b "new-business" [newBiz148] "Die Liquidatoren dürfen das neue Geschäft eingehen" a.newBusiness]

structure Addition extends Ctx where
  signedWithAddition : Bool := false
  lettersWithAddition : Bool := false
  deriving Repr

def Addition.signature (a : Addition) : Guard := .all [
  a.base sign148, .check "Die Unterschrift trägt der Firma einen Liquidationszusatz bei" a.signedWithAddition]

def Addition.letters (a : Addition) : Guard := .all [
  a.base letter148, .check "Die Geschäftsbriefe nach § 125 tragen den Liquidationszusatz" a.lettersWithAddition]

def Addition.findings (a : Addition) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "signature" [sign148] "Die Unterschrift der Liquidatoren trägt den Liquidationszusatz" a.signature,
   b "letters" [letter148] "Die Pflicht nach § 125 ist mit dem Liquidationszusatz erfüllt" a.letters]

structure Balance extends Ctx where
  dissolvedOn : Option Day := none
  startOn : Option Day := none
  endOn : Option Day := none
  liquidationEndedOn : Option Day := none
  participants : List String := []
  deliveredStart : List String := []
  deliveredEnd : List String := []
  deriving Repr

def Balance.start (a : Balance) : Guard := .all [
  a.base balance148,
  .check "Die Bilanz bei Beginn der Liquidation ist nach der Auflösung aufgestellt"
    (match a.dissolvedOn, a.startOn with | some d, some s => notAfter d s && notAfter s a.atTime.day | _, _ => false),
  .check "Die Bilanz liegt sämtlichen Beteiligten vor" (!a.participants.isEmpty && allIn a.participants a.deliveredStart)]

def Balance.final (a : Balance) : Guard := .all [
  a.base balance148,
  .check "Die Schlussbilanz ist bei Beendigung der Liquidation aufgestellt"
    (match a.endOn, a.liquidationEndedOn with | some e, some l => notAfter e l && notAfter e a.atTime.day | _, _ => false),
  .check "Die Schlussbilanz liegt sämtlichen Beteiligten vor" (!a.participants.isEmpty && allIn a.participants a.deliveredEnd)]

def Balance.findings (a : Balance) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "start" [balance148] "Die Bilanz bei Beginn der Liquidation ist gegenüber den Beteiligten aufgestellt" a.start,
   b "final" [balance148] "Die Bilanz bei Beendigung der Liquidation ist gegenüber den Beteiligten aufgestellt" a.final]

/-! ### § 148 Absätze 5 bis 8, § 149: Verteilung des Vermögens -/

inductive Contribution where
  | cash (amount : Nat) | inKind (valueAtContribution : Nat) | service | use
  deriving BEq, DecidableEq, Repr

structure Member where
  name : String
  contribution : Contribution
  /-- Kapitalanteil nach der Schlussbilanz. -/
  capital : Nat
  solvent : Bool := true
  deriving Repr

def Contribution.refund : Contribution → Nat
  | .cash n => n
  | .inKind v => v
  | .service => 0
  | .use => 0

structure Settlement extends Ctx where
  members : List Member
  subject : String
  /-- Zu Geld gemachtes Vermögen. -/
  assets : Nat
  dueLiabilities : Nat := 0
  /-- Noch nicht fällige oder streitige Verbindlichkeiten. -/
  disputedLiabilities : Nat := 0
  paidCreditors : Nat := 0
  retained : Nat := 0
  refundAgreed : Evidence := .unknown
  claimedRefund : Nat := 0
  provisionalPaid : Nat := 0
  claimedFinal : Nat := 0
  finalBalanceOn : Option Day := none
  claimedContribution : Nat := 0
  claimedExtra : Nat := 0
  deriving Repr

def Settlement.find (a : Settlement) : Option Member := a.members.find? fun m => m.name == a.subject
def Settlement.refunds (a : Settlement) : Nat := a.members.foldl (fun s m => s + m.contribution.refund) 0
def Settlement.capital (a : Settlement) : Nat := a.members.foldl (fun s m => s + m.capital) 0
def Settlement.liabilities (a : Settlement) : Nat := a.dueLiabilities + a.disputedLiabilities
/-- Verbleibendes Vermögen nach Berichtigung der Verbindlichkeiten. -/
def Settlement.afterCreditors (a : Settlement) : Nat := a.assets - a.liabilities
/-- Nach Rückerstattung der Beiträge zu verteilendes Vermögen. -/
def Settlement.remaining (a : Settlement) : Nat := a.afterCreditors - a.refunds
/-- Fehlbetrag: Verbindlichkeiten und Rückerstattungen übersteigen das Vermögen. -/
def Settlement.shortfall (a : Settlement) : Nat := a.liabilities + a.refunds - a.assets
def Settlement.refundOf (a : Settlement) : Nat := match a.find with | some m => m.contribution.refund | none => 0
/-- Anteil an der Schlussverteilung nach dem Verhältnis der Kapitalanteile (abgerundet). -/
def Settlement.finalShare (a : Settlement) : Nat :=
  match a.find with | some m => if 0 < a.capital then a.remaining * m.capital / a.capital else 0 | none => 0
def Settlement.entitlement (a : Settlement) : Nat := a.refundOf + a.finalShare
/-- Anteil am Fehlbetrag nach dem Verhältnis der Kapitalanteile (abgerundet). -/
def Settlement.shortfallShare (a : Settlement) : Nat :=
  match a.find with | some m => if 0 < a.capital then a.shortfall * m.capital / a.capital else 0 | none => 0
/-- Auf zahlungsunfähige Gesellschafter entfallender Betrag. -/
def Settlement.defaulted (a : Settlement) : Nat :=
  a.members.foldl (fun s m => if m.solvent || a.capital == 0 then s else s + a.shortfall * m.capital / a.capital) 0
def Settlement.solventCapital (a : Settlement) : Nat :=
  a.members.foldl (fun s m => if m.solvent then s + m.capital else s) 0
/-- Anteil am Ausfall nach dem gleichen Verhältnis unter den übrigen Gesellschaftern. -/
def Settlement.extra (a : Settlement) : Nat :=
  match a.find with
  | some m => if m.solvent && 0 < a.solventCapital then a.defaulted * m.capital / a.solventCapital else 0
  | none => 0

def Settlement.creditorsFirst (a : Settlement) : Guard := .all [
  a.base creditors148,
  .check "Es bestehen fällige Verbindlichkeiten" (0 < a.dueLiabilities),
  .check "Das Vermögen reicht für die fälligen Verbindlichkeiten" (a.dueLiabilities ≤ a.assets),
  .check "Die fälligen Gläubiger sind befriedigt, bevor an Gesellschafter verteilt wird" (a.dueLiabilities ≤ a.paidCreditors)]

def Settlement.retention (a : Settlement) : Guard := .all [
  a.base retain148,
  .check "Es bestehen nicht fällige oder streitige Verbindlichkeiten" (0 < a.disputedLiabilities),
  .check "Das zur Berichtigung Erforderliche ist zurückbehalten" (a.disputedLiabilities ≤ a.retained)]

def Settlement.refund (a : Settlement) : Guard := .all [
  a.base refund148,
  .check "Der Gesellschafter hat einen Beitrag geleistet" (0 < a.refundOf),
  .check "Das Vermögen deckt Verbindlichkeiten und Rückerstattungen" (a.shortfall == 0),
  .check "Verlangt wird ein positiver Betrag, höchstens der Beitrag" (0 < a.claimedRefund && a.claimedRefund ≤ a.refundOf)]

def Settlement.inKind (a : Settlement) : Guard := .all [
  a.base inKind148,
  .check "Der Beitrag bestand nicht in Geld"
    (match a.find with | some m => (match m.contribution with | .inKind _ => true | _ => false) | none => false),
  .check "Das Vermögen deckt Verbindlichkeiten und Rückerstattungen" (a.shortfall == 0),
  .check "Verlangt wird ein positiver Betrag, höchstens der Wert zur Zeit der Einbringung" (0 < a.claimedRefund && a.claimedRefund ≤ a.refundOf)]

def Settlement.noService (a : Settlement) : Guard := .all [
  a.base service148,
  .check "Der Beitrag bestand in Diensten oder der Überlassung der Benutzung"
    (match a.find with | some m => m.contribution == .service || m.contribution == .use | none => false),
  .deny (.fact "Die Gesellschafter haben einen Ersatz vereinbart" a.refundAgreed [service148])]

def Settlement.provisional (a : Settlement) : Guard := .all [
  a.base prov148,
  .check "Das Vermögen deckt Verbindlichkeiten und Rückerstattungen" (a.shortfall == 0),
  .check "Die vorläufige Verteilung ist positiv, höchstens der entbehrliche Betrag und der Betrag der Schlussverteilung"
    (0 < a.provisionalPaid && a.provisionalPaid ≤ a.remaining && a.provisionalPaid ≤ a.entitlement)]

def Settlement.finalDistribution (a : Settlement) : Guard := .all [
  a.base final148,
  .check "Die Schlussbilanz liegt vor" (atOrBefore a.finalBalanceOn a.atTime.day),
  .check "Das Vermögen deckt Verbindlichkeiten und Rückerstattungen" (a.shortfall == 0),
  .check "Der Gesellschafter nimmt an der Verteilung teil" a.find.isSome,
  .check "Verlangt wird ein positiver Betrag, höchstens der Anteil nach den Kapitalanteilen"
    (0 < a.claimedFinal && a.claimedFinal ≤ a.finalShare)]

def Settlement.contribution (a : Settlement) : Guard := .all [
  a.base shortfall149,
  .check "Das Vermögen reicht für Verbindlichkeiten und Rückerstattung nicht aus" (0 < a.shortfall),
  .check "Der Gesellschafter hat einen Kapitalanteil" (match a.find with | some m => 0 < m.capital | none => false),
  .check "Verlangt wird ein positiver Betrag, höchstens der Anteil am Fehlbetrag"
    (0 < a.claimedContribution && a.claimedContribution ≤ a.shortfallShare)]

def Settlement.default (a : Settlement) : Guard := .all [
  a.base default149,
  .check "Das Vermögen reicht nicht aus" (0 < a.shortfall),
  .check "Von einem Gesellschafter kann der Betrag nicht erlangt werden" (0 < a.defaulted),
  .check "Der in Anspruch genommene Gesellschafter ist zahlungsfähig" (match a.find with | some m => m.solvent | none => false),
  .check "Verlangt wird ein positiver Betrag, höchstens der Anteil am Ausfall" (0 < a.claimedExtra && a.claimedExtra ≤ a.extra)]

def Settlement.findings (a : Settlement) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "creditors-first" [creditors148] "Aus dem Vermögen sind zunächst die Gläubiger zu befriedigen" a.creditorsFirst,
   b "retention" [retain148] "Das zur Berichtigung Erforderliche ist zurückzubehalten" a.retention,
   b "refund" [refund148] "Der geleistete Beitrag ist zurückzuerstatten" a.refund,
   b "in-kind" [inKind148] "Für Sacheinlagen ist der Wert zur Zeit der Einbringung zu ersetzen" a.inKind,
   b "service" [service148] "Für Dienste und die Überlassung der Benutzung kann im Zweifel kein Ersatz verlangt werden" a.noService,
   b "provisional" [prov148] "Entbehrliches Geld wird vorläufig verteilt" a.provisional,
   b "final" [final148] "Das verbleibende Vermögen ist nach den Kapitalanteilen zu verteilen" a.finalDistribution,
   b "contribution" [shortfall149] "Die Gesellschafter haben für den Fehlbetrag nach dem Verhältnis ihrer Kapitalanteile aufzukommen" a.contribution,
   b "default" [default149] "Die anderen Gesellschafter tragen den Ausfall nach dem gleichen Verhältnis" a.default]

/-! ### § 151: Verjährung -/

inductive Effect where
  | none | restart | suspension | other
  deriving BEq, DecidableEq, Repr

structure Limitation extends Ctx where
  extinguishedOn : Option Day := none
  partners : List String
  partner : String
  companyDebt : Evidence := .unknown
  /-- Verjährungsfrist des Anspruchs gegen die Gesellschaft in Jahren. -/
  companyYears : Nat := 5
  knowledgeDay : Option Day := none
  registeredDay : Option Day := none
  effect : Effect := .none
  deriving Repr

def Limitation.years (a : Limitation) : Nat := if a.companyYears < 5 then a.companyYears else 5

/-- Beginn: Kenntnis des Gläubigers oder Eintragung des Erlöschens, je nachdem was früher eintritt. -/
def Limitation.start (a : Limitation) : Option Day :=
  match a.knowledgeDay, a.registeredDay with
  | some k, some r => some (earlierOf k r)
  | some k, none => some k
  | none, r => r

def Limitation.expiresOn (a : Limitation) : Option Day := a.start.map fun s => plusMonths s (12 * a.years)

def Limitation.applies (a : Limitation) : Guard := .all [
  a.base five151,
  .check "Die Gesellschaft ist erloschen" (atOrBefore a.extinguishedOn a.atTime.day),
  .check "Der Anspruch richtet sich gegen einen Gesellschafter" (a.partners.contains a.partner),
  .fact "Der Anspruch beruht auf einer Verbindlichkeit der Gesellschaft" a.companyDebt [five151],
  .check "Die Verjährung hat begonnen" a.start.isSome]

def Limitation.barred (a : Limitation) : Guard := .all [
  a.applies,
  .check "Die Verjährungsfrist ist abgelaufen" (match a.expiresOn with | some e => before e a.atTime.day | none => false)]

def Limitation.begins (a : Limitation) : Guard := .all [
  a.base start151,
  .check "Der Gläubiger hat Kenntnis vom Erlöschen oder es ist im Handelsregister eingetragen" a.start.isSome,
  .check "Die Gesellschaft ist erloschen" (atOrBefore a.extinguishedOn a.atTime.day)]

def Limitation.extended (a : Limitation) : Guard := .all [
  a.base effect151,
  .check "Der Gesellschafter hat der Gesellschaft zur Zeit des Erlöschens angehört" (a.partners.contains a.partner),
  .check "Die Verjährung des Anspruchs gegen die Gesellschaft beginnt neu oder ist nach §§ 203 bis 206 BGB gehemmt"
    (a.effect == .restart || a.effect == .suspension)]

def Limitation.findings (a : Limitation) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "applies" [five151] "Der Anspruch gegen den Gesellschafter verjährt in fünf Jahren oder der kürzeren Frist" a.applies,
   b "barred" [five151] "Der Anspruch gegen den Gesellschafter ist verjährt" a.barred,
   b "start" [start151] "Die Verjährung beginnt mit Kenntnis oder Eintragung des Erlöschens" a.begins,
   b "effect" [effect151] "Neubeginn oder Hemmung wirkt auch gegenüber dem Gesellschafter" a.extended]

/-! ### § 152: Geschäftsunterlagen -/

structure Records extends Ctx where
  partners : List String
  heirs : List String := []
  custodian : Option String := none
  agreed : Bool := false
  seat : String
  court : String
  courtDesignated : Bool := false
  inspector : String
  deriving Repr

def Records.custody (a : Records) : Guard := .all [
  a.base custody152,
  .check "Die Unterlagen sind einem der Gesellschafter oder einem Dritten in Verwahrung gegeben" a.custodian.isSome,
  .check "Der Verwahrer ist durch Verständigung oder durch das Gericht bestimmt" (a.agreed || a.courtDesignated)]

def Records.byCourt (a : Records) : Guard := .all [
  a.base courtCust152,
  .check "Es fehlt an einer Verständigung" (!a.agreed),
  .check "Das Gericht des Gesellschaftssitzes hat den Verwahrer bestimmt" (a.courtDesignated && a.court == a.seat && a.custodian.isSome)]

def Records.inspection (a : Records) : Guard := .all [
  a.base inspect152,
  .check "Der Einsichtsberechtigte ist Gesellschafter oder Erbe" (a.partners.contains a.inspector || a.heirs.contains a.inspector)]

def Records.findings (a : Records) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "custody" [custody152] "Die Geschäftsunterlagen sind in Verwahrung gegeben" a.custody,
   b "by-court" [courtCust152] "Das Gericht bestimmt den Verwahrer" a.byCourt,
   b "inspection" [inspect152] "Gesellschafter und Erben behalten das Recht auf Einsicht und Benutzung" a.inspection]

namespace Examples

def evaluation : Moment := ⟨date("2026-12-11"), 0⟩
def ctx : Ctx :=
  { name := "Muster-OHG", atTime := evaluation, pinnedVersionApplies := .yes }

def anna := "Anna Müller"
def bernd := "Bernd Schulz"
def carla := "Carla Weber"
def erich := "Erich Müller (Erbe)"
def vera := "Vera Verwalter (Insolvenzverwalterin)"
def gerd := "Gerd Gläubiger (Privatgläubiger)"
def lutz := "Lutz Liquidator"

def diss : Dissolution :=
  { ctx with partners := [anna, bernd, carla], liable := [.natural, .natural],
             termEnd := some date("2026-06-30"), insolvencyOn := some date("2026-09-01"),
             courtFinalOn := some date("2026-10-15"), resolutionOn := some date("2026-07-01"),
             majorityClause := true, votesFor := 3, votesCast := 4,
             refusalFinalOn := some date("2026-05-01"), deletedOn := some date("2026-05-15"),
             contractGroundOn := some date("2026-08-01"), contractAgrees := .yes }
def capitalCo : Dissolution := { diss with liable := [.legalEntity, .partnershipWithoutNatural] }
def exemptCo : Dissolution := { diss with liable := [.legalEntity, .partnershipWithNatural] }

def courtDiss : CourtDissolution :=
  { ctx with partners := [anna, bernd], applicant := anna, breacher := some bernd, breach := .intentional,
             essentialDuty := .yes, importantReason := .yes, unreasonable := .yes }

def filing : Filing := { ctx with reason := .resolution, partners := [anna, bernd], applicants := [anna, bernd] }
def deathFiling : Filing :=
  { filing with reason := .death, partners := [anna], heirs := [erich], applicants := [anna], heirsObstacle := .yes }

def cont : Continuation :=
  { ctx with partners := [anna, bernd, carla], dissolvedOn := some date("2026-07-01"), groundRemoved := .yes,
             resolutionOn := some date("2026-11-20"), majorityClause := true, votesFor := 3, votesCast := 4,
             applicants := [anna, bernd, carla] }

def extinction : Extinction :=
  { ctx with liquidators := [anna, bernd], applicants := [anna, bernd], liquidationEndedOn := some date("2026-11-30") }

def liq : Liquidation :=
  { ctx with reason := .time, partners := [anna, bernd], agreeing := [anna, bernd], contractDifferent := .no,
             assetsFound := .yes, consent := .yes, debtorConsent := .yes }

def lqs : Liquidators :=
  { ctx with partners := [anna, bernd, carla], liquidators := [anna, bernd, carla], majorityClause := true,
             contractCoversAppointment := .no }
def withAdministrator : Liquidators :=
  { lqs with administrators := [(carla, vera)], liquidators := [anna, bernd, vera] }

def cl : CourtLiquidator :=
  { ctx with seat := "Hamburg", court := "Hamburg", partners := [anna, bernd], administrators := [vera],
             heirRepresentative := some erich, creditor := some gerd, applicant := anna, importantReason := .yes }

def rem : Remuneration :=
  { ctx with liquidator := lutz, partners := [anna, bernd], courtFixed := true, finalOn := some date("2026-11-01") }

def auth : Authority :=
  { ctx with dissolvedOn := some date("2026-07-01"), holder := some anna, liquidators := [anna, bernd],
             actors := [anna], actDay := date("2026-07-10"), knowledgeDay := some date("2026-08-01") }

def lf : LiquidatorFiling :=
  { ctx with partners := [anna, bernd], applicants := [anna, bernd], liquidators := [anna, bernd], powerStated := true,
             changeOn := some date("2026-10-01"), factsMatch := .yes, heirsObstacle := .no }
def deathLf : LiquidatorFiling :=
  { lf with death := true, partners := [anna], heirs := [erich], applicants := [anna], heirsObstacle := .yes }

def ins : Instructions :=
  { ctx with majorityClause := true, resolutionAdopted := true, followed := true, mustConsent := [vera, gerd],
             consenting := [vera, gerd] }
def tasks : Tasks :=
  { ctx with businessEnded := true, claimsCollected := true, assetsConverted := true, newTransaction := true,
             servesEnding := .yes }
def addition : Addition := { ctx with signedWithAddition := true, lettersWithAddition := true }
def balance : Balance :=
  { ctx with dissolvedOn := some date("2026-07-01"), startOn := some date("2026-07-15"), endOn := some date("2026-11-25"),
             liquidationEndedOn := some date("2026-11-30"), participants := [anna, bernd],
             deliveredStart := [anna, bernd], deliveredEnd := [anna, bernd] }

def members : List Member :=
  [⟨anna, .cash 60000, 60000, true⟩, ⟨bernd, .inKind 30000, 30000, true⟩, ⟨carla, .service, 10000, true⟩]
def st : Settlement :=
  { ctx with members := members, subject := anna, assets := 150000, dueLiabilities := 40000,
             disputedLiabilities := 10000, paidCreditors := 40000, retained := 10000, refundAgreed := .no,
             claimedRefund := 60000, provisionalPaid := 5000, claimedFinal := 6000,
             finalBalanceOn := some date("2026-11-30") }
def deficit : Settlement :=
  { st with assets := 60000, members := [⟨anna, .cash 60000, 60000, true⟩, ⟨bernd, .inKind 30000, 30000, true⟩,
                                         ⟨carla, .service, 10000, false⟩],
            claimedContribution := 48000, claimedExtra := 5333 }

def lim : Limitation :=
  { ctx with extinguishedOn := some date("2026-03-31"), partners := [anna, bernd], partner := bernd,
             companyDebt := .yes, knowledgeDay := some date("2026-04-15"), registeredDay := some date("2026-05-02") }
def oldLim : Limitation :=
  { lim with extinguishedOn := some date("2020-01-01"), knowledgeDay := some date("2020-01-10"), registeredDay := none }

def rec : Records :=
  { ctx with partners := [anna, bernd], heirs := [erich], custodian := some anna, agreed := true, seat := "Hamburg",
             court := "Hamburg", inspector := anna }

set_option maxHeartbeats 3200000

theorem dissolution_grounds_follow_dates_votes_and_the_court :
    diss.byTime.established = true ∧ ({ diss with termEnd := some date("2027-06-30") } : Dissolution).byTime.established = false ∧
    diss.byInsolvency.established = true ∧ ({ diss with insolvencyOn := some date("2027-01-15") } : Dissolution).byInsolvency.established = false ∧
    diss.byCourt.established = true ∧ ({ diss with courtFinalOn := none } : Dissolution).byCourt.established = false ∧
    diss.byResolution.established = true ∧ diss.majority.established = true ∧
    ({ diss with votesFor := 2 } : Dissolution).byResolution.established = false ∧
    ({ diss with votesFor := 2 } : Dissolution).majority.established = false ∧
    ({ diss with majorityClause := false, votesFor := 3, votesCast := 3 } : Dissolution).byResolution.established = true ∧
    ({ diss with majorityClause := false } : Dissolution).byResolution.established = false ∧
    diss.byRefusal.established = false ∧ capitalCo.byRefusal.established = true ∧ capitalCo.byDeletion.established = true ∧
    ({ capitalCo with deletedOn := none } : Dissolution).byDeletion.established = false ∧
    exemptCo.byRefusal.established = false ∧ exemptCo.exception.established = true ∧ diss.exception.established = false ∧
    diss.byContract.established = true ∧ ({ diss with contractAgrees := .no } : Dissolution).byContract.established = false ∧
    diss.dissolvedOn = some date("2026-06-30") ∧
    ({ diss with termEnd := some date("2027-06-30") } : Dissolution).dissolvedOn = some date("2026-07-01") ∧
    courtDiss.regular.established = true ∧ ({ courtDiss with applicant := carla } : CourtDissolution).regular.established = false ∧
    ({ courtDiss with unreasonable := .no } : CourtDissolution).regular.established = false ∧
    courtDiss.breachReason.established = true ∧
    ({ courtDiss with breach := .negligent } : CourtDissolution).breachReason.established = false ∧
    ({ courtDiss with breacher := some anna } : CourtDissolution).breachReason.established = false ∧
    ({ courtDiss with breach := .impossible } : CourtDissolution).breachReason.established = true ∧
    courtDiss.clauseVoid.established = false ∧ ({ courtDiss with clauseRestricts := true } : CourtDissolution).clauseVoid.established = true := by
  decide +kernel

theorem filing_continuation_and_extinction_follow_the_partners :
    filing.complete.established = true ∧ ({ filing with applicants := [anna] } : Filing).complete.established = false ∧
    ({ filing with reason := .insolvency } : Filing).complete.established = false ∧
    ({ filing with reason := .insolvency } : Filing).exOfficio.established = true ∧
    filing.exOfficio.established = false ∧
    ({ filing with reason := .deletion } : Filing).noEntry.established = true ∧ filing.noEntry.established = false ∧
    deathFiling.complete.established = false ∧ deathFiling.withoutHeirs.established = true ∧
    ({ deathFiling with heirsObstacle := .no } : Filing).withoutHeirs.established = false ∧
    ({ deathFiling with applicants := [] } : Filing).withoutHeirs.established = false ∧
    ({ deathFiling with reason := .resolution } : Filing).withoutHeirs.established = false ∧
    cont.resolved.established = true ∧ ({ cont with groundRemoved := .no } : Continuation).resolved.established = false ∧
    ({ cont with resolutionOn := some date("2026-06-01") } : Continuation).resolved.established = false ∧
    ({ cont with votesFor := 2 } : Continuation).resolved.established = false ∧
    ({ cont with majorityClause := false, votesFor := 3, votesCast := 3 } : Continuation).resolved.established = true ∧
    cont.majority.established = true ∧ ({ cont with majorityClause := false } : Continuation).majority.established = false ∧
    cont.filing.established = true ∧ ({ cont with applicants := [anna, bernd] } : Continuation).filing.established = false ∧
    extinction.filed.established = true ∧ ({ extinction with applicants := [anna] } : Extinction).filed.established = false ∧
    ({ extinction with liquidationEndedOn := none } : Extinction).filed.established = false ∧
    ({ extinction with liquidators := [], applicants := [] } : Extinction).filed.established = false := by
  decide +kernel

theorem liquidation_and_liquidators_follow_reason_and_basis :
    liq.required.established = true ∧ ({ liq with reason := .insolvency } : Liquidation).required.established = false ∧
    ({ liq with reason := .deletion } : Liquidation).required.established = false ∧
    ({ liq with reason := .deletion } : Liquidation).afterDeletion.established = true ∧
    ({ liq with reason := .deletion, assetsFound := .no } : Liquidation).afterDeletion.established = false ∧
    liq.otherSettlement.established = true ∧ ({ liq with agreeing := [anna] } : Liquidation).otherSettlement.established = false ∧
    ({ liq with reason := .creditorNotice } : Liquidation).consentNeeded.established = true ∧
    ({ liq with reason := .creditorNotice, consent := .no } : Liquidation).consentNeeded.established = false ∧
    liq.consentNeeded.established = false ∧
    ({ liq with reason := .partnerInsolvency, selfAdministration := true, consent := .no } : Liquidation).consentNeeded.established = true ∧
    ({ liq with reason := .partnerInsolvency, selfAdministration := true, debtorConsent := .no } : Liquidation).consentNeeded.established = false ∧
    liq.statutoryRules.established = true ∧ ({ liq with contractDifferent := .yes } : Liquidation).statutoryRules.established = false ∧
    lqs.statutory.established = true ∧ ({ lqs with liquidators := [anna, bernd] } : Liquidators).statutory.established = false ∧
    withAdministrator.statutory.established = true ∧ withAdministrator.administrator.established = true ∧
    withAdministrator.called = [anna, bernd, vera] ∧
    ({ withAdministrator with liquidators := [anna, bernd, carla, vera] } : Liquidators).administrator.established = false ∧
    lqs.administrator.established = false ∧
    ({ lqs with basis := .contract, liquidators := [anna, lutz] } : Liquidators).others.established = true ∧
    ({ lqs with basis := .contract, liquidators := [anna, lutz] } : Liquidators).statutory.established = false ∧
    lqs.others.established = false ∧
    ({ lqs with heirs := [erich, anna], heirRepresentative := some bernd } : Liquidators).heirGroup.established = true ∧
    ({ lqs with heirs := [erich, anna] } : Liquidators).heirGroup.established = false ∧
    ({ lqs with heirs := [erich], heirRepresentative := some erich } : Liquidators).heirGroup.established = false ∧
    lqs.majorityNotCovered.established = true ∧
    ({ lqs with contractCoversAppointment := .yes } : Liquidators).majorityNotCovered.established = false ∧
    ({ lqs with majorityClause := false } : Liquidators).majorityNotCovered.established = false ∧
    cl.appointment.established = true ∧ ({ cl with applicant := "Fremder Fritz" } : CourtLiquidator).appointment.established = false ∧
    ({ cl with applicant := vera } : CourtLiquidator).administrator.established = true ∧
    ({ cl with applicant := erich } : CourtLiquidator).representative.established = true ∧
    ({ cl with applicant := gerd } : CourtLiquidator).privateCreditor.established = true ∧
    ({ cl with applicant := gerd } : CourtLiquidator).partner.established = false ∧
    ({ cl with court := "Berlin" } : CourtLiquidator).appointment.established = false ∧
    ({ cl with importantReason := .no } : CourtLiquidator).appointment.established = false ∧
    cl.clauseVoid.established = false ∧ ({ cl with clauseExcludes := true } : CourtLiquidator).clauseVoid.established = true := by
  decide +kernel

theorem remuneration_authority_and_liquidator_filing_follow_their_conditions :
    rem.entitled.established = true ∧ ({ rem with liquidator := anna } : Remuneration).entitled.established = false ∧
    rem.courtFixes.established = true ∧ ({ rem with agreed := true } : Remuneration).courtFixes.established = false ∧
    rem.complaint.established = true ∧ rem.legalComplaintExcluded.established = false ∧
    ({ rem with appeal := .legalComplaint } : Remuneration).legalComplaintExcluded.established = true ∧
    ({ rem with appeal := .legalComplaint } : Remuneration).complaint.established = false ∧
    rem.enforceable.established = true ∧ ({ rem with finalOn := some date("2027-01-01") } : Remuneration).enforceable.established = false ∧
    auth.expires.established = true ∧ ({ auth with holder := none } : Authority).expires.established = false ∧
    ({ auth with dissolvedOn := some date("2027-01-01") } : Authority).expires.established = false ∧
    auth.joint.established = false ∧ ({ auth with actors := [anna, bernd] } : Authority).joint.established = true ∧
    auth.fiction.established = true ∧ ({ auth with actDay := date("2026-08-15") } : Authority).fiction.established = false ∧
    ({ auth with knowableDay := some date("2026-07-05") } : Authority).fiction.established = false ∧
    ({ auth with actors := [bernd] } : Authority).fiction.established = false ∧
    auth.knownFrom = some date("2026-08-01") ∧
    ({ auth with knowableDay := some date("2026-07-05") } : Authority).knownFrom = some date("2026-07-05") ∧
    lf.initial.established = true ∧ ({ lf with applicants := [anna] } : LiquidatorFiling).initial.established = false ∧
    ({ lf with powerStated := false } : LiquidatorFiling).initial.established = false ∧
    lf.change.established = true ∧ ({ lf with changeOn := none } : LiquidatorFiling).change.established = false ∧
    deathLf.initial.established = false ∧ deathLf.withoutHeirs.established = true ∧
    ({ deathLf with heirsObstacle := .no } : LiquidatorFiling).withoutHeirs.established = false ∧
    ({ deathLf with factsMatch := .no } : LiquidatorFiling).withoutHeirs.established = false ∧
    lf.exOfficio.established = false ∧ ({ lf with courtAppointed := true } : LiquidatorFiling).exOfficio.established = true := by
  decide +kernel

theorem instructions_duties_and_balances_follow_their_conditions :
    ins.bound.established = true ∧ ({ ins with followed := false } : Instructions).bound.established = false ∧
    ({ ins with resolutionAdopted := false } : Instructions).bound.established = false ∧
    ins.consent.established = true ∧ ({ ins with consenting := [vera] } : Instructions).consent.established = false ∧
    ({ ins with majorityClause := false } : Instructions).consent.established = false ∧
    ({ ins with mustConsent := [], consenting := [] } : Instructions).consent.established = false ∧
    tasks.duties.established = true ∧ ({ tasks with claimsCollected := false } : Tasks).duties.established = false ∧
    tasks.newBusiness.established = true ∧ ({ tasks with servesEnding := .no } : Tasks).newBusiness.established = false ∧
    ({ tasks with newTransaction := false } : Tasks).newBusiness.established = false ∧
    addition.signature.established = true ∧ ({ addition with signedWithAddition := false } : Addition).signature.established = false ∧
    addition.letters.established = true ∧ ({ addition with lettersWithAddition := false } : Addition).letters.established = false ∧
    balance.start.established = true ∧ ({ balance with startOn := some date("2026-06-01") } : Balance).start.established = false ∧
    ({ balance with deliveredStart := [anna] } : Balance).start.established = false ∧
    balance.final.established = true ∧ ({ balance with endOn := some date("2026-12-05") } : Balance).final.established = false ∧
    ({ balance with endOn := none } : Balance).final.established = false := by
  decide +kernel

theorem distribution_and_shortfall_follow_the_capital_shares :
    st.shortfall = 0 ∧ st.refunds = 90000 ∧ st.afterCreditors = 100000 ∧ st.remaining = 10000 ∧ st.capital = 100000 ∧
    st.finalShare = 6000 ∧ st.entitlement = 66000 ∧
    st.creditorsFirst.established = true ∧ ({ st with paidCreditors := 30000 } : Settlement).creditorsFirst.established = false ∧
    st.retention.established = true ∧ ({ st with retained := 5000 } : Settlement).retention.established = false ∧
    ({ st with disputedLiabilities := 0 } : Settlement).retention.established = false ∧
    st.refund.established = true ∧ ({ st with claimedRefund := 70000 } : Settlement).refund.established = false ∧
    ({ st with subject := carla } : Settlement).refund.established = false ∧
    st.inKind.established = false ∧
    ({ st with subject := bernd, claimedRefund := 30000 } : Settlement).inKind.established = true ∧
    ({ st with subject := carla } : Settlement).noService.established = true ∧
    ({ st with subject := carla, refundAgreed := .yes } : Settlement).noService.established = false ∧
    st.noService.established = false ∧
    st.provisional.established = true ∧ ({ st with provisionalPaid := 20000 } : Settlement).provisional.established = false ∧
    ({ st with provisionalPaid := 0 } : Settlement).provisional.established = false ∧
    st.finalDistribution.established = true ∧ ({ st with claimedFinal := 7000 } : Settlement).finalDistribution.established = false ∧
    ({ st with finalBalanceOn := none } : Settlement).finalDistribution.established = false ∧
    st.contribution.established = false ∧
    deficit.shortfall = 80000 ∧ deficit.shortfallShare = 48000 ∧ deficit.defaulted = 8000 ∧ deficit.extra = 5333 ∧
    deficit.contribution.established = true ∧ ({ deficit with claimedContribution := 50000 } : Settlement).contribution.established = false ∧
    deficit.refund.established = false ∧
    deficit.default.established = true ∧ ({ deficit with claimedExtra := 6000 } : Settlement).default.established = false ∧
    ({ deficit with subject := carla, claimedExtra := 1 } : Settlement).default.established = false ∧
    st.default.established = false := by
  decide +kernel

theorem limitation_and_records_follow_their_conditions :
    lim.applies.established = true ∧ lim.barred.established = false ∧ lim.start = some date("2026-04-15") ∧
    lim.expiresOn = some date("2031-04-15") ∧ oldLim.barred.established = true ∧
    ({ oldLim with companyYears := 2, knowledgeDay := some date("2024-01-10") } : Limitation).barred.established = true ∧
    ({ oldLim with knowledgeDay := some date("2024-01-10") } : Limitation).barred.established = false ∧
    ({ lim with knowledgeDay := some date("2026-06-01") } : Limitation).start = some date("2026-05-02") ∧
    ({ lim with companyYears := 3 } : Limitation).years = 3 ∧ ({ lim with companyYears := 30 } : Limitation).years = 5 ∧
    ({ lim with extinguishedOn := some date("2027-01-01") } : Limitation).applies.established = false ∧
    ({ lim with partner := carla } : Limitation).applies.established = false ∧
    ({ lim with companyDebt := .no } : Limitation).applies.established = false ∧
    ({ lim with knowledgeDay := none, registeredDay := none } : Limitation).begins.established = false ∧
    lim.begins.established = true ∧
    lim.extended.established = false ∧ ({ lim with effect := .restart } : Limitation).extended.established = true ∧
    ({ lim with effect := .other } : Limitation).extended.established = false ∧
    ({ lim with effect := .suspension, partner := carla } : Limitation).extended.established = false ∧
    rec.custody.established = true ∧ ({ rec with custodian := none } : Records).custody.established = false ∧
    ({ rec with agreed := false } : Records).custody.established = false ∧
    ({ rec with agreed := false, courtDesignated := true } : Records).byCourt.established = true ∧
    ({ rec with agreed := false, courtDesignated := true, court := "Berlin" } : Records).byCourt.established = false ∧
    rec.byCourt.established = false ∧
    rec.inspection.established = true ∧ ({ rec with inspector := erich } : Records).inspection.established = true ∧
    ({ rec with inspector := lutz } : Records).inspection.established = false := by
  decide +kernel

private def mk (premise : String) (id description : String) (findings : List (Branch String)) (t : Option Tick) :
    PackageCase :=
  ⟨"hgb-partnership-dissolution-" ++ id, description, findings, t, [], [premise]⟩

private def dissCase (id d : String) (a : Dissolution) : PackageCase :=
  mk "Die Tage der Auflösungsgründe werden mit dem Prüftag verglichen; die Mehrheit wird aus den Stimmen gerechnet, die Art der persönlich haftenden Gesellschafter ist Eingabe, die Vertragsklausel ein Beleg." id d a.findings a.atTime.tick?
private def courtDissCase (id d : String) (a : CourtDissolution) : PackageCase :=
  mk "Antragsteller und Verpflichteter werden mit den Gesellschaftern verglichen; wichtiger Grund, Unzumutbarkeit und Wesentlichkeit der Pflicht sind Belege." id d a.findings a.atTime.tick?
private def filingCase (id d : String) (a : Filing) : PackageCase :=
  mk "Die Anmeldenden werden mit den Gesellschaftern (bei Tod mit den Erben) verglichen; der Auflösungsgrund ist Eingabe, die Hindernisse sind ein Beleg." id d a.findings a.atTime.tick?
private def contCase (id d : String) (a : Continuation) : PackageCase :=
  mk "Auflösungs-, Beschluss- und Prüftag werden verglichen; die Mehrheit wird aus den Stimmen gerechnet, die Beseitigung des Grundes ist ein Beleg." id d a.findings a.atTime.tick?
private def extCase (id d : String) (a : Extinction) : PackageCase :=
  mk "Das Ende der Liquidation wird mit dem Prüftag verglichen; die Anmeldenden werden mit den Liquidatoren verglichen." id d a.findings a.atTime.tick?
private def liqCase (id d : String) (a : Liquidation) : PackageCase :=
  mk "Der Auflösungsgrund ist Eingabe; die Vereinbarenden werden mit den Gesellschaftern verglichen, Zustimmungen, Vermögen und Vertragsbestimmungen sind Belege." id d a.findings a.atTime.tick?
private def lqsCase (id d : String) (a : Liquidators) : PackageCase :=
  mk "Die Liquidatoren werden mit den Gesellschaftern, den Insolvenzverwaltern und den Erben verglichen; die Berufungsgrundlage ist Eingabe, die Vertragsklausel ein Beleg." id d a.findings a.atTime.tick?
private def clCase (id d : String) (a : CourtLiquidator) : PackageCase :=
  mk "Der Antragsteller wird mit den Beteiligten verglichen, das Gericht mit dem Sitz; der wichtige Grund ist ein Beleg." id d a.findings a.atTime.tick?
private def remCase (id d : String) (a : Remuneration) : PackageCase :=
  mk "Der Liquidator wird mit den Gesellschaftern verglichen; Festsetzung, Rechtsmittel und der Tag der Rechtskraft sind Eingaben." id d a.findings a.atTime.tick?
private def authCase (id d : String) (a : Authority) : PackageCase :=
  mk "Auflösungs-, Handlungs-, Kenntnis- und Prüftag werden verglichen; die Handelnden werden mit den Liquidatoren verglichen." id d a.findings a.atTime.tick?
private def lfCase (id d : String) (a : LiquidatorFiling) : PackageCase :=
  mk "Die Anmeldenden werden mit den Gesellschaftern (bei Tod mit den Erben) verglichen; Richtigkeit der Anmeldung und Hindernisse sind Belege." id d a.findings a.atTime.tick?
private def insCase (id d : String) (a : Instructions) : PackageCase :=
  mk "Beschluss und Befolgung sind Eingaben; die Zustimmenden werden mit den Insolvenzverwaltern und Privatgläubigern verglichen." id d a.findings a.atTime.tick?
private def tasksCase (id d : String) (a : Tasks) : PackageCase :=
  mk "Die Erledigung der Abwicklungsaufgaben ist Eingabe; ob ein neues Geschäft der Beendigung dient, ist ein Beleg." id d a.findings a.atTime.tick?
private def addCase (id d : String) (a : Addition) : PackageCase :=
  mk "Der Liquidationszusatz bei Unterschrift und auf den Geschäftsbriefen ist Eingabe." id d a.findings a.atTime.tick?
private def balCase (id d : String) (a : Balance) : PackageCase :=
  mk "Die Tage von Auflösung, Aufstellung und Ende der Liquidation werden verglichen; die Empfänger werden mit den Beteiligten verglichen." id d a.findings a.atTime.tick?
private def stCase (id d : String) (a : Settlement) : PackageCase :=
  mk "Vermögen, Verbindlichkeiten, Beiträge und Kapitalanteile sind Beträge in Euro; Rückerstattung, Schlussverteilung, Fehlbetrag und Ausfall werden gerechnet (abgerundet)." id d a.findings a.atTime.tick?
private def limCase (id d : String) (a : Limitation) : PackageCase :=
  mk "Kenntnis-, Eintragungs-, Erlöschens- und Prüftag werden verglichen; die Frist wird nach dem Kalender gerechnet, die Verbindlichkeit der Gesellschaft ist ein Beleg." id d a.findings a.atTime.tick?
private def recCase (id d : String) (a : Records) : PackageCase :=
  mk "Verwahrer, Verständigung und gerichtliche Bestimmung sind Eingaben; das Gericht wird mit dem Sitz verglichen, der Einsichtnehmende mit Gesellschaftern und Erben." id d a.findings a.atTime.tick?

def cases : List PackageCase := [
  dissCase "diss-all-grounds" "Die Gesellschaft hat natürliche persönlich haftende Gesellschafter; Zeitablauf, Insolvenz, Urteil, Beschluss und Vertragsgrund liegen vor." diss,
  dissCase "diss-capital-company" "Kein persönlich haftender Gesellschafter ist eine natürliche Person; die Eröffnung wurde mangels Masse abgelehnt und die Gesellschaft ist gelöscht." capitalCo,
  dissCase "diss-exempt" "Hinter einem persönlich haftenden Gesellschafter steht eine Personengesellschaft mit natürlichem persönlich haftendem Gesellschafter." exemptCo,
  dissCase "diss-term-not-over" "Die vereinbarte Zeit ist noch nicht abgelaufen." { diss with termEnd := some date("2027-06-30") },
  dissCase "diss-future-insolvency" "Die Eröffnung des Insolvenzverfahrens liegt nach dem Prüftag; das Urteil ist nicht rechtskräftig." { diss with insolvencyOn := some date("2027-01-15"), courtFinalOn := none },
  dissCase "diss-short-majority" "Der Auflösungsbeschluss hat weniger als drei Viertel der abgegebenen Stimmen." { diss with votesFor := 2 },
  dissCase "diss-unanimous" "Ohne Mehrheitsklausel stimmen alle drei Gesellschafter zu." { diss with majorityClause := false, votesFor := 3, votesCast := 3 },
  dissCase "diss-not-unanimous" "Ohne Mehrheitsklausel stimmt ein Gesellschafter nicht zu." { diss with majorityClause := false, votesFor := 2, votesCast := 3 },
  dissCase "diss-contract-ground-open" "Ob der Gesellschaftsvertrag den Grund vereinbart, ist ungeklärt." { diss with contractAgrees := .unknown },
  dissCase "diss-contract-ground-not-agreed" "Der Gesellschaftsvertrag vereinbart den Grund nicht." { diss with contractAgrees := .no },
  courtDissCase "court-regular" "Ein Gesellschafter beantragt die Auflösung aus wichtigem Grund; die Fortsetzung ist ihm unzumutbar." courtDiss,
  courtDissCase "court-not-partner" "Der Antragsteller ist kein Gesellschafter." { courtDiss with applicant := carla },
  courtDissCase "court-reasonable" "Die Fortsetzung ist dem Antragsteller zuzumuten." { courtDiss with unreasonable := .no },
  courtDissCase "court-negligent-breach" "Der andere Gesellschafter hat die Pflicht nur leicht fahrlässig verletzt." { courtDiss with breach := .negligent },
  courtDissCase "court-self-breach" "Der Verpflichtete ist der Antragsteller selbst." { courtDiss with breacher := some anna },
  courtDissCase "court-impossible" "Die Erfüllung der wesentlichen Pflicht ist unmöglich geworden." { courtDiss with breach := .impossible },
  courtDissCase "court-inessential-duty" "Die Pflicht ist keine wesentliche Pflicht." { courtDiss with essentialDuty := .no },
  courtDissCase "court-clause" "Der Gesellschaftsvertrag schließt das Recht aus." { courtDiss with clauseRestricts := true },
  filingCase "filing-complete" "Sämtliche Gesellschafter melden die Auflösung durch Beschluss an." filing,
  filingCase "filing-missing-partner" "Ein Gesellschafter wirkt an der Anmeldung nicht mit." { filing with applicants := [anna] },
  filingCase "filing-insolvency" "Das Insolvenzverfahren ist eröffnet." { filing with reason := .insolvency },
  filingCase "filing-refusal" "Die Eröffnung des Insolvenzverfahrens ist mangels Masse abgelehnt." { filing with reason := .refusal },
  filingCase "filing-deletion" "Die Gesellschaft ist wegen Vermögenslosigkeit gelöscht." { filing with reason := .deletion },
  filingCase "filing-death-heirs-missing" "Ein Gesellschafter ist gestorben; die Erben melden nicht mit an; Hindernisse stehen entgegen." deathFiling,
  filingCase "filing-death-no-obstacle" "Ein Gesellschafter ist gestorben; es stehen keine Hindernisse entgegen." { deathFiling with heirsObstacle := .no },
  filingCase "filing-death-with-heirs" "Ein Gesellschafter ist gestorben; Gesellschafter und Erben melden an." { deathFiling with applicants := [anna, erich] },
  filingCase "filing-death-nobody" "Ein Gesellschafter ist gestorben; niemand meldet an." { deathFiling with applicants := [] },
  contCase "cont-resolved" "Die Gesellschafter beschließen die Fortsetzung nach Beseitigung des Grundes." cont,
  contCase "cont-ground-remains" "Der Auflösungsgrund ist nicht beseitigt." { cont with groundRemoved := .no },
  contCase "cont-before-dissolution" "Der Beschluss liegt vor der Auflösung." { cont with resolutionOn := some date("2026-06-01") },
  contCase "cont-short-majority" "Der Beschluss hat weniger als drei Viertel der abgegebenen Stimmen." { cont with votesFor := 2 },
  contCase "cont-unanimous" "Ohne Mehrheitsklausel stimmen alle Gesellschafter zu; ein Gesellschafter meldet nicht an." { cont with majorityClause := false, votesFor := 3, votesCast := 3, applicants := [anna, bernd] },
  extCase "extinction-filed" "Sämtliche Liquidatoren melden das Erlöschen der Firma an." extinction,
  extCase "extinction-one-missing" "Ein Liquidator meldet nicht mit an." { extinction with applicants := [anna] },
  extCase "extinction-not-ended" "Die Liquidation ist nicht beendet." { extinction with liquidationEndedOn := none },
  extCase "extinction-no-liquidators" "Es sind keine Liquidatoren vorhanden." { extinction with liquidators := [], applicants := [] },
  liqCase "liq-required" "Die Gesellschaft ist durch Zeitablauf aufgelöst." liq,
  liqCase "liq-insolvency" "Über das Vermögen der Gesellschaft ist das Insolvenzverfahren eröffnet." { liq with reason := .insolvency },
  liqCase "liq-deletion-assets" "Die Gesellschaft ist gelöscht; es ist noch Vermögen vorhanden." { liq with reason := .deletion },
  liqCase "liq-deletion-no-assets" "Die Gesellschaft ist gelöscht; es ist kein Vermögen vorhanden." { liq with reason := .deletion, assetsFound := .no },
  liqCase "liq-other-one-missing" "Nur ein Gesellschafter stimmt einer anderen Art der Abwicklung zu." { liq with agreeing := [anna] },
  liqCase "liq-creditor-consent" "Ein Privatgläubiger hat gekündigt und stimmt der anderen Abwicklung zu." { liq with reason := .creditorNotice },
  liqCase "liq-creditor-no-consent" "Der kündigende Privatgläubiger stimmt nicht zu." { liq with reason := .creditorNotice, consent := .no },
  liqCase "liq-self-administration" "Über das Vermögen eines Gesellschafters ist Eigenverwaltung angeordnet; der Schuldner stimmt zu." { liq with reason := .partnerInsolvency, selfAdministration := true, consent := .no },
  liqCase "liq-self-administration-refused" "Eigenverwaltung ist angeordnet; der Schuldner stimmt nicht zu." { liq with reason := .partnerInsolvency, selfAdministration := true, debtorConsent := .no },
  liqCase "liq-contract-differs" "Der Gesellschaftsvertrag bestimmt etwas anderes." { liq with contractDifferent := .yes },
  lqsCase "lqs-all-partners" "Alle Gesellschafter sind Liquidatoren." lqs,
  lqsCase "lqs-partner-missing" "Ein Gesellschafter ist nicht Liquidator." { lqs with liquidators := [anna, bernd] },
  lqsCase "lqs-administrator" "Der Insolvenzverwalter tritt an die Stelle eines Gesellschafters." withAdministrator,
  lqsCase "lqs-administrator-and-partner" "Neben dem Insolvenzverwalter ist auch der Gesellschafter Liquidator." { withAdministrator with liquidators := [anna, bernd, carla, vera] },
  lqsCase "lqs-contract" "Der Gesellschaftsvertrag beruft einen Dritten und einen Gesellschafter." { lqs with basis := .contract, liquidators := [anna, lutz] },
  lqsCase "lqs-heirs" "Mehrere Erben bestellen einen gemeinsamen Vertreter." { lqs with heirs := [erich, anna], heirRepresentative := some bernd },
  lqsCase "lqs-heirs-no-representative" "Mehrere Erben haben keinen gemeinsamen Vertreter." { lqs with heirs := [erich, anna] },
  lqsCase "lqs-single-heir" "Es gibt nur einen Erben." { lqs with heirs := [erich], heirRepresentative := some erich },
  lqsCase "lqs-contract-covers-appointment" "Der Gesellschaftsvertrag erfasst die Berufung ausdrücklich." { lqs with contractCoversAppointment := .yes },
  lqsCase "lqs-no-majority-clause" "Der Gesellschaftsvertrag enthält keine Mehrheitsklausel." { lqs with majorityClause := false },
  clCase "cl-partner" "Ein Gesellschafter beantragt die Berufung aus wichtigem Grund." cl,
  clCase "cl-administrator" "Der Insolvenzverwalter beantragt die Abberufung." { cl with applicant := vera },
  clCase "cl-representative" "Der gemeinsame Vertreter der Erben beantragt die Berufung." { cl with applicant := erich },
  clCase "cl-creditor" "Der kündigende Privatgläubiger beantragt die Berufung." { cl with applicant := gerd },
  clCase "cl-stranger" "Ein Fremder beantragt die Berufung." { cl with applicant := "Fremder Fritz" },
  clCase "cl-wrong-court" "Der Antrag geht an ein Gericht außerhalb des Sitzes." { cl with court := "Berlin" },
  clCase "cl-no-reason" "Ein wichtiger Grund liegt nicht vor." { cl with importantReason := .no },
  clCase "cl-clause" "Der Gesellschaftsvertrag schließt die gerichtliche Berufung aus." { cl with clauseExcludes := true },
  remCase "rem-outsider" "Ein außenstehender Liquidator; das Gericht setzt die Vergütung fest und die Entscheidung ist rechtskräftig." rem,
  remCase "rem-partner" "Der Liquidator ist selbst Gesellschafter." { rem with liquidator := anna },
  remCase "rem-agreed" "Liquidator und Gesellschaft haben sich geeinigt." { rem with agreed := true },
  remCase "rem-legal-complaint" "Gegen die Entscheidung wird Rechtsbeschwerde eingelegt." { rem with appeal := .legalComplaint },
  remCase "rem-not-final" "Die Entscheidung ist noch nicht rechtskräftig." { rem with finalOn := some date("2027-01-01") },
  remCase "rem-not-fixed" "Das Gericht hat nichts festgesetzt." { rem with courtFixed := false },
  authCase "auth-fiction" "Der Gesellschafter handelt vor Kenntnis der Auflösung." auth,
  authCase "auth-joint" "Beide Liquidatoren handeln gemeinsam." { auth with actors := [anna, bernd] },
  authCase "auth-after-knowledge" "Der Gesellschafter handelt nach Kenntnis der Auflösung." { auth with actDay := date("2026-08-15") },
  authCase "auth-must-know" "Der Gesellschafter musste die Auflösung bereits kennen." { auth with knowableDay := some date("2026-07-05") },
  authCase "auth-not-dissolved" "Die Auflösung liegt nach dem Prüftag." { auth with dissolvedOn := some date("2027-01-01") },
  authCase "auth-no-holder" "Dem Gesellschafter ist keine Befugnis übertragen." { auth with holder := none },
  authCase "auth-other-actor" "Ein anderer als der Befugte handelt." { auth with actors := [bernd] },
  lfCase "lf-complete" "Sämtliche Gesellschafter melden die Liquidatoren und die Änderung an." lf,
  lfCase "lf-missing-partner" "Ein Gesellschafter wirkt nicht mit." { lf with applicants := [anna] },
  lfCase "lf-no-power" "Die Vertretungsbefugnis ist nicht angemeldet." { lf with powerStated := false },
  lfCase "lf-no-change" "Es ist keine Änderung eingetreten." { lf with changeOn := none },
  lfCase "lf-death" "Ein Gesellschafter ist gestorben; die Erben wirken nicht mit; Hindernisse stehen entgegen." deathLf,
  lfCase "lf-death-no-obstacle" "Ein Gesellschafter ist gestorben; Hindernisse stehen nicht entgegen." { deathLf with heirsObstacle := .no },
  lfCase "lf-death-facts-differ" "Die Anmeldung entspricht nicht den Tatsachen." { deathLf with factsMatch := .no },
  lfCase "lf-court" "Das Gericht hat einen Liquidator berufen." { lf with courtAppointed := true },
  insCase "ins-bound" "Die Beteiligten beschließen eine Weisung; der Liquidator folgt; Verwalter und Privatgläubiger stimmen zu." ins,
  insCase "ins-not-followed" "Der Liquidator folgt der Weisung nicht." { ins with followed := false },
  insCase "ins-no-resolution" "Es ist kein Beschluss gefasst." { ins with resolutionAdopted := false },
  insCase "ins-consent-missing" "Der Privatgläubiger stimmt nicht zu." { ins with consenting := [vera] },
  insCase "ins-no-majority-clause" "Der Gesellschaftsvertrag sieht keine Mehrheit vor." { ins with majorityClause := false },
  insCase "ins-nobody-to-consent" "Es gibt weder Verwalter noch Privatgläubiger." { ins with mustConsent := [], consenting := [] },
  tasksCase "tasks-done" "Die Liquidatoren haben alle Aufgaben erfüllt und ein neues Geschäft zur Beendigung eingegangen." tasks,
  tasksCase "tasks-claims-open" "Die Forderungen sind nicht eingezogen." { tasks with claimsCollected := false },
  tasksCase "tasks-new-business-unrelated" "Das neue Geschäft dient nicht der Beendigung." { tasks with servesEnding := .no },
  tasksCase "tasks-no-new-business" "Es wird kein neues Geschäft eingegangen." { tasks with newTransaction := false },
  addCase "addition-complete" "Unterschrift und Geschäftsbriefe tragen den Liquidationszusatz." addition,
  addCase "addition-signature-only" "Nur die Unterschrift trägt den Zusatz." { addition with lettersWithAddition := false },
  addCase "addition-letters-only" "Nur die Geschäftsbriefe tragen den Zusatz." { addition with signedWithAddition := false },
  balCase "balance-complete" "Die Bilanzen bei Beginn und Beendigung liegen allen Beteiligten vor." balance,
  balCase "balance-before-dissolution" "Die Anfangsbilanz ist vor der Auflösung aufgestellt." { balance with startOn := some date("2026-06-01") },
  balCase "balance-not-delivered" "Ein Beteiligter hat die Anfangsbilanz nicht erhalten." { balance with deliveredStart := [anna] },
  balCase "balance-after-end" "Die Schlussbilanz ist nach dem Ende der Liquidation aufgestellt." { balance with endOn := some date("2026-12-05") },
  balCase "balance-no-final" "Eine Schlussbilanz fehlt." { balance with endOn := none },
  stCase "st-regular" "Die Gläubiger sind befriedigt; Beiträge werden erstattet; der Rest wird nach Kapitalanteilen verteilt." st,
  stCase "st-in-kind" "Ein Gesellschafter fordert den Wert seiner Sacheinlage." { st with subject := bernd, claimedRefund := 30000, claimedFinal := 3000 },
  stCase "st-service" "Ein Gesellschafter hat nur Dienste geleistet." { st with subject := carla, claimedRefund := 0, claimedFinal := 1000 },
  stCase "st-service-agreed" "Für die Dienste ist ein Ersatz vereinbart." { st with subject := carla, refundAgreed := .yes, claimedRefund := 0, claimedFinal := 1000 },
  stCase "st-creditors-open" "Die fälligen Gläubiger sind noch nicht befriedigt." { st with paidCreditors := 30000 },
  stCase "st-retention-short" "Zu wenig ist zurückbehalten." { st with retained := 5000 },
  stCase "st-no-disputed" "Es gibt keine streitigen Verbindlichkeiten." { st with disputedLiabilities := 0, retained := 0 },
  stCase "st-over-refund" "Der Gesellschafter verlangt mehr als seinen Beitrag." { st with claimedRefund := 70000 },
  stCase "st-provisional-too-high" "Die vorläufige Verteilung übersteigt den entbehrlichen Betrag." { st with provisionalPaid := 20000 },
  stCase "st-over-final" "Verlangt wird mehr als der Anteil nach den Kapitalanteilen." { st with claimedFinal := 7000 },
  stCase "st-no-final-balance" "Eine Schlussbilanz liegt nicht vor." { st with finalBalanceOn := none },
  stCase "st-shortfall" "Das Vermögen reicht nicht; ein Gesellschafter ist zahlungsunfähig." deficit,
  stCase "st-shortfall-over" "Verlangt wird mehr als der Anteil am Fehlbetrag und am Ausfall." { deficit with claimedContribution := 50000, claimedExtra := 6000 },
  stCase "st-shortfall-insolvent-partner" "Der in Anspruch genommene Gesellschafter ist selbst zahlungsunfähig." { deficit with subject := carla, claimedExtra := 1, claimedContribution := 8000 },
  limCase "lim-pending" "Das Erlöschen ist vor acht Monaten eingetreten; die Frist läuft noch." lim,
  limCase "lim-barred" "Das Erlöschen liegt über fünf Jahre zurück." oldLim,
  limCase "lim-shorter-company-period" "Der Anspruch gegen die Gesellschaft verjährt nach zwei Jahren." { oldLim with companyYears := 2, knowledgeDay := some date("2024-01-10") },
  limCase "lim-registration-first" "Die Eintragung des Erlöschens liegt vor der Kenntnis." { lim with knowledgeDay := some date("2026-06-01") },
  limCase "lim-not-extinguished" "Das Erlöschen liegt nach dem Prüftag." { lim with extinguishedOn := some date("2027-01-01") },
  limCase "lim-not-partner" "Der Anspruch richtet sich gegen einen Nichtgesellschafter." { lim with partner := carla },
  limCase "lim-no-company-debt" "Es besteht keine Verbindlichkeit der Gesellschaft." { lim with companyDebt := .no },
  limCase "lim-no-start" "Weder Kenntnis noch Eintragung liegen vor." { lim with knowledgeDay := none, registeredDay := none },
  limCase "lim-restart" "Die Verjährung gegen die Gesellschaft beginnt neu." { lim with effect := .restart },
  limCase "lim-suspension" "Die Verjährung gegen die Gesellschaft ist gehemmt." { lim with effect := .suspension },
  limCase "lim-other-effect" "Ein sonstiger Umstand liegt vor." { lim with effect := .other },
  limCase "lim-later-partner" "Der Gesellschafter hat der Gesellschaft bei Erlöschen nicht angehört." { lim with effect := .suspension, partner := carla },
  recCase "rec-agreed" "Die Gesellschafter verständigen sich auf einen Verwahrer." rec,
  recCase "rec-court" "Ohne Verständigung bestimmt das Gericht des Sitzes den Verwahrer." { rec with agreed := false, courtDesignated := true },
  recCase "rec-wrong-court" "Ein Gericht außerhalb des Sitzes bestimmt den Verwahrer." { rec with agreed := false, courtDesignated := true, court := "Berlin" },
  recCase "rec-no-custodian" "Es ist kein Verwahrer bestimmt." { rec with custodian := none },
  recCase "rec-heir-inspection" "Ein Erbe nimmt Einsicht." { rec with inspector := erich },
  recCase "rec-stranger-inspection" "Ein Dritter verlangt Einsicht." { rec with inspector := lutz }
]

end Examples

def package : Package :=
  ⟨"partnership-dissolution", "Offene Handelsgesellschaft: Auflösung, Liquidation und Verjährung nach §§ 138–152 HGB", Examples.cases⟩

end GermanLegalLean.HGB.PartnershipDissolution
