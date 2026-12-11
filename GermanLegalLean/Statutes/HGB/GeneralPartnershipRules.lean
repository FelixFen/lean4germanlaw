import GermanLegalLean.Statutes.BGB.AvoidanceGrounds
import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.HGB.GeneralPartnershipRules

open BGB (Branch Package PackageCase)
open BGB.AvoidanceGrounds (Moment)

abbrev Day := BGB.Deadlines.Date

/-! ### Quellen -/

abbrev registrationSource := "hgb.123.1.1.arises-on-registration"
abbrev participationSource := "hgb.123.1.2.arises-on-participation-with-consent"
abbrev delaySource := "hgb.123.2.1.later-start-void-to-third-parties"
abbrev singleSource := "hgb.124.1.1.each-partner-represents-unless-excluded"
abbrev jointSource := "hgb.124.2.1.joint-representation-by-agreement"
abbrev delegationSource := "hgb.124.2.2.joint-representatives-may-authorise-one"
abbrev scopeSource := "hgb.124.4.1.scope-covers-all-transactions"
abbrev restrictionSource := "hgb.124.4.2.restriction-void-to-third-parties"
abbrev examplesSource := "hgb.124.4.3.examples-of-void-restrictions"
abbrev passiveSource := "hgb.124.6.1.declaration-to-one-representative-suffices"
abbrev letterSource := "hgb.125.1.1.letter-details"
abbrev letterPartnersSource := "hgb.125.1.2.partner-details-without-natural-person"
abbrev letterExceptionSource := "hgb.125.1.3.exception-natural-person-behind-partnership"
abbrev liabilitySource := "hgb.126.1.joint-and-several-personal-liability"
abbrev liabilityAgreementSource := "hgb.126.2.contrary-agreement-void"
abbrev entrantSource := "hgb.127.1.entrant-liable-for-prior-obligations"
abbrev entrantAgreementSource := "hgb.127.2.contrary-agreement-void"
abbrev objectionSource := "hgb.128.1.1.objections-of-the-company"
abbrev refusalSource := "hgb.128.2.1.refusal-while-formative-right"
abbrev titleSource := "hgb.129.1.1.title-against-company-needed"
abbrev noPartnerEnforcementSource := "hgb.129.2.1.no-enforcement-against-partners"
abbrev groundsSource := "hgb.130.1.1.statutory-grounds"
abbrev contractGroundsSource := "hgb.130.2.1.contractual-grounds"
abbrev exitTimeSource := "hgb.130.3.1.time-of-exit"
abbrev heirRequestSource := "hgb.131.1.1.heir-may-request-limited-partner-position"
abbrev heirTerminateSource := "hgb.131.2.1.heir-may-terminate"
abbrev heirPeriodSource := "hgb.131.3.1.three-months"
abbrev heirExtensionSource := "hgb.131.3.3.extension-until-disclaimer-period-ends"
abbrev heirLiabilitySource := "hgb.131.4.1.liability-limited-to-estate"
abbrev heirClauseSource := "hgb.131.5.1.contract-cannot-exclude"
abbrev noticeSource := "hgb.132.1.1.notice-six-months-to-year-end"
abbrev fixedTermSource := "hgb.132.2.1.fixed-term-needs-important-reason"
abbrev breachSource := "hgb.132.2.2.breach-is-important-reason"
abbrev noPeriodSource := "hgb.132.3.1.no-notice-period-with-breach"
abbrev adultSource := "hgb.132.4.1.coming-of-age"
abbrev adultExceptionSource := "hgb.132.4.2.coming-of-age-exceptions"
abbrev adultPeriodSource := "hgb.132.4.3.three-month-declaration"
abbrev untimelySource := "hgb.132.5.2.damages-for-untimely-notice"
abbrev noticeClauseSource := "hgb.132.6.1.contrary-clause-void"
abbrev creditorNoticeSource := "hgb.133.1.creditor-notice"
abbrev exclusionSource := "hgb.134.1.exclusion-by-court"
abbrev exclusionBreachSource := "hgb.134.2.breach-is-important-reason"
abbrev soleRemainingSource := "hgb.134.3.sole-remaining-partner"
abbrev releaseSource := "hgb.135.1.1.release-from-liability"
abbrev compensationSource := "hgb.135.1.1.compensation-for-share-value"
abbrev securitySource := "hgb.135.1.2.security-for-undue-liabilities"
abbrev valuationDaySource := "hgb.135.2.1.valuation-at-filing-of-exclusion-claim"
abbrev estimationSource := "hgb.135.3.1.estimation-of-value"
abbrev shortfallSource := "hgb.136.1.contribution-to-shortfall"
abbrev afterDueSource := "hgb.137.1.1.due-within-five-years"
abbrev afterTitleSource := "hgb.137.1.1.1.title-established"
abbrev afterEnforcementSource := "hgb.137.1.1.2.enforcement-action"
abbrev afterDamagesSource := "hgb.137.1.2.damages-breach-before-exit"
abbrev afterStartSource := "hgb.137.1.3.period-starts-at-knowledge-or-entry"
abbrev afterAcknowledgmentSource := "hgb.137.2.1.written-acknowledgment"

private def branch (subject : String) (t : Option Tick) (id : String) (sources : List String) (outcome : String)
    (g : Guard) : Branch String :=
  ⟨id, sources, subject, outcome, g, if g.established then t else none⟩

private def before (a b : Day) : Bool := compare a b == .lt
private def notAfter (a b : Day) : Bool := compare a b != .gt
private def laterOf (a b : Day) : Day := if before a b then b else a
private def plusMonths (d : Day) (n : Nat) : Day := d.addMonthsClip (Std.Time.Month.Offset.ofNat n)
private def atOrBefore (d : Option Day) (limit : Day) : Bool := match d with | some x => notAfter x limit | none => false

/-- Gemeinsame Eingaben jeder Prüfung. -/
structure Ctx where
  name : String
  atTime : Moment
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Ctx.base (c : Ctx) (source : String) : Guard := .all [
  .check "Der Gegenstand der Prüfung ist bezeichnet" (!c.name.isEmpty),
  .fact "Der ausgewiesene HGB-Stand gilt für den geprüften Zeitpunkt" c.pinnedVersionApplies [source]]

/-! ### § 123: Entstehung im Verhältnis zu Dritten -/

structure Arising extends Ctx where
  partners : List String
  registeredOn : Option Day := none
  participatingSince : Option Day := none
  consenting : List String := []
  /-- Aus § 107 Absatz 1 ergibt sich etwas anderes (Gewerbe ist kein Handelsgewerbe, keine Eintragung möglich). -/
  excludedBy107 : Evidence := .unknown
  agreedStart : Option Day := none
  deriving Repr

def Arising.byRegistration (a : Arising) : Guard := .all [
  a.base registrationSource,
  .check "Die Gesellschaft ist im Handelsregister eingetragen" (atOrBefore a.registeredOn a.atTime.day)]

def Arising.byParticipation (a : Arising) : Guard := .all [
  a.base participationSource,
  .check "Die Gesellschaft nimmt am Rechtsverkehr teil" (atOrBefore a.participatingSince a.atTime.day),
  .check "Sämtliche Gesellschafter haben dem Handeln im Rechtsverkehr zugestimmt"
    (!a.partners.isEmpty && a.partners.all fun p => a.consenting.contains p),
  .deny (.fact "Aus § 107 Absatz 1 ergibt sich etwas anderes" a.excludedBy107 [participationSource])]

/-- Frühester Tag, ab dem die Gesellschaft Dritten gegenüber besteht. -/
def Arising.start (a : Arising) : Option Day :=
  let p := if a.byParticipation.established then a.participatingSince else none
  let r := if a.byRegistration.established then a.registeredOn else none
  match r, p with
  | some x, some y => some (if before x y then x else y)
  | some x, none => some x
  | none, some y => some y
  | none, none => none

def Arising.delayVoid (a : Arising) : Guard := .all [
  a.base delaySource,
  .check "Die Gesellschaft besteht Dritten gegenüber" a.start.isSome,
  .check "Vereinbart ist ein späterer Entstehungszeitpunkt als der des Bestehens"
    (match a.agreedStart, a.start with | some d, some s => before s d | _, _ => false)]

def Arising.findings (a : Arising) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "registration" [registrationSource] "Die Gesellschaft entsteht Dritten gegenüber mit der Eintragung" a.byRegistration,
   b "participation" [participationSource] "Die Gesellschaft entsteht Dritten gegenüber mit der Teilnahme am Rechtsverkehr" a.byParticipation,
   b "delay" [delaySource] "Die Vereinbarung eines späteren Entstehens ist Dritten gegenüber unwirksam" a.delayVoid]

/-! ### § 124: Vertretung -/

inductive Restriction where
  | byKind | byCircumstance | byTime | byPlace | other
  deriving BEq, DecidableEq, Repr

structure Representation extends Ctx where
  partners : List String
  excluded : List String := []
  /-- Gesellschafter, die nur gemeinsam vertreten dürfen. -/
  jointGroup : List String := []
  actors : List String
  delegate : Option String := none
  authorisedBy : List String := []
  delegatedActs : Evidence := .unknown
  companyTransaction : Evidence := .unknown
  restriction : Option Restriction := none
  thirdParty : Evidence := .unknown
  addressee : Option String := none
  deriving Repr

def Representation.mayAct (a : Representation) (p : String) : Bool :=
  a.partners.contains p && !a.excluded.contains p

def Representation.single (a : Representation) : Guard := .all [
  a.base singleSource,
  .check "Ein vertretungsbefugter Gesellschafter handelt, der weder ausgeschlossen noch an Gesamtvertretung gebunden ist"
    (a.actors.any fun p => a.mayAct p && !a.jointGroup.contains p)]

def Representation.joint (a : Representation) : Guard := .all [
  a.base jointSource,
  .check "Gesamtvertretung ist vereinbart" (!a.jointGroup.isEmpty),
  .check "Alle zur Gesamtvertretung befugten Gesellschafter handeln"
    (a.jointGroup.all fun p => a.mayAct p && a.actors.contains p)]

def Representation.delegation (a : Representation) : Guard := .all [
  a.base delegationSource,
  .check "Gesamtvertretung ist vereinbart" (!a.jointGroup.isEmpty),
  .check "Ein Gesamtvertreter handelt, der von allen anderen ermächtigt worden ist"
    (match a.delegate with
     | some d => a.jointGroup.contains d && a.mayAct d && a.actors.contains d &&
                 (a.jointGroup.filter fun p => p != d).all fun p => a.authorisedBy.contains p
     | none => false),
  .fact "Die Ermächtigung betrifft bestimmte Geschäfte oder bestimmte Arten von Geschäften" a.delegatedActs [delegationSource]]

def Representation.valid (a : Representation) : Guard := .any [a.single, a.joint, a.delegation]

def Representation.scope (a : Representation) : Guard := .all [
  a.base scopeSource, a.valid,
  .fact "Das Geschäft ist ein Geschäft der Gesellschaft (auch Grundstücke oder Prokura)" a.companyTransaction [scopeSource]]

def Representation.limitation (a : Representation) : Guard := .all [
  a.base restrictionSource, a.valid,
  .check "Die Vertretungsbefugnis ist beschränkt" a.restriction.isSome,
  .fact "Der Gläubiger ist ein Dritter" a.thirdParty [restrictionSource]]

def Representation.examples (a : Representation) : Guard := .all [
  a.base examplesSource, a.valid,
  .check "Die Beschränkung betrifft Geschäftsarten, Umstände, Zeit oder Ort"
    (match a.restriction with | some r => r != .other | none => false),
  .fact "Der Gläubiger ist ein Dritter" a.thirdParty [examplesSource]]

def Representation.passive (a : Representation) : Guard := .all [
  a.base passiveSource,
  .check "Die Erklärung wird einem vertretungsbefugten Gesellschafter gegenüber abgegeben"
    (match a.addressee with | some p => a.mayAct p | none => false)]

def Representation.findings (a : Representation) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "single" [singleSource] "Der Gesellschafter vertritt die Gesellschaft allein" a.single,
   b "joint" [jointSource] "Die Gesamtvertreter vertreten gemeinsam" a.joint,
   b "delegation" [delegationSource] "Ein Gesamtvertreter ist zu bestimmten Geschäften ermächtigt" a.delegation,
   b "scope" [scopeSource] "Die Vertretungsbefugnis erstreckt sich auf das Geschäft" a.scope,
   b "limitation" [restrictionSource] "Die Beschränkung ist Dritten gegenüber unwirksam" a.limitation,
   b "examples" [examplesSource] "Die Beschränkung nach Art, Umständen, Zeit oder Ort ist Dritten gegenüber unwirksam" a.examples,
   b "passive" [passiveSource] "Die Abgabe gegenüber dem vertretungsbefugten Gesellschafter genügt" a.passive]

/-! ### § 125: Geschäftsbriefe -/

inductive PartnerKind where
  | natural | legalEntity | partnershipWithNatural | partnershipWithoutNatural
  deriving BEq, DecidableEq, Repr

structure Letter extends Ctx where
  partners : List PartnerKind
  shown : List String
  partnerDataShown : Bool := false
  deriving Repr

def Letter.required : List String := ["Firma", "Sitz", "Registergericht", "Registernummer"]
def Letter.noNatural (a : Letter) : Bool := !a.partners.isEmpty && a.partners.all fun k => k != .natural
def Letter.exempt (a : Letter) : Bool := a.partners.any fun k => k == .partnershipWithNatural

def Letter.basic (a : Letter) : Guard := .all [
  a.base letterSource,
  .check "Firma, Sitz, Registergericht und Registernummer sind angegeben" (Letter.required.all fun x => a.shown.contains x)]

def Letter.partnerData (a : Letter) : Guard := .all [
  a.base letterPartnersSource,
  .check "Kein Gesellschafter ist eine natürliche Person" a.noNatural,
  .check "Keine Personengesellschaft mit natürlicher Person als persönlich haftendem Gesellschafter gehört zu den Gesellschaftern" (!a.exempt),
  .check "Die Firmen oder Namen der Gesellschafter und die Angaben nach § 35a GmbHG oder § 80 AktG stehen auf dem Brief" a.partnerDataShown]

def Letter.exception (a : Letter) : Guard := .all [
  a.base letterExceptionSource,
  .check "Kein Gesellschafter ist eine natürliche Person" a.noNatural,
  .check "Zu den Gesellschaftern gehört eine Personengesellschaft mit natürlicher Person als persönlich haftendem Gesellschafter" a.exempt]

def Letter.findings (a : Letter) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "basic" [letterSource] "Der Geschäftsbrief enthält die Pflichtangaben der Gesellschaft" a.basic,
   b "partner-data" [letterPartnersSource] "Der Geschäftsbrief enthält die vorgeschriebenen Angaben zu den Gesellschaftern" a.partnerData,
   b "exception" [letterExceptionSource] "Die Angaben zu den Gesellschaftern sind nicht erforderlich" a.exception]

/-! ### §§ 126 bis 128: Haftung der Gesellschafter -/

inductive FormativeRight where
  | none | avoidance | setoff | other
  deriving BEq, DecidableEq, Repr

structure Claim extends Ctx where
  partners : List String
  debtor : String
  /-- Betrag der Verbindlichkeit der Gesellschaft in Euro. -/
  claim : Nat
  demanded : Nat
  companyDebt : Evidence := .unknown
  limitAgreed : Bool := false
  thirdParty : Evidence := .unknown
  entryDay : Option Day := none
  obligationDay : Option Day := none
  objectionPersonal : Bool := false
  companyCanRaise : Evidence := .unknown
  right : FormativeRight := .none
  rightWouldJustify : Evidence := .unknown
  rightHeld : Evidence := .unknown
  deriving Repr

def Claim.core (a : Claim) (source : String) : Guard := .all [
  a.base source,
  .check "Der in Anspruch Genommene ist Gesellschafter" (a.partners.contains a.debtor),
  .fact "Es besteht eine Verbindlichkeit der Gesellschaft" a.companyDebt [source],
  .check "Verlangt wird ein positiver Betrag, höchstens die Höhe der Verbindlichkeit" (0 < a.demanded && a.demanded ≤ a.claim)]

def Claim.liable (a : Claim) : Guard := a.core liabilitySource

def Claim.agreementVoid (a : Claim) : Guard := .all [
  a.core liabilityAgreementSource,
  .check "Die Gesellschafter haben die persönliche Haftung ausgeschlossen oder beschränkt" a.limitAgreed,
  .fact "Der Gläubiger ist ein Dritter" a.thirdParty [liabilityAgreementSource]]

def Claim.priorObligation (a : Claim) (source : String) : Guard := .all [
  a.core source,
  .check "Der Gesellschafter ist eingetreten" (atOrBefore a.entryDay a.atTime.day),
  .check "Die Verbindlichkeit ist vor dem Eintritt begründet worden"
    (match a.obligationDay, a.entryDay with | some o, some e => before o e | _, _ => false)]

def Claim.entrant (a : Claim) : Guard := a.priorObligation entrantSource

def Claim.entrantAgreementVoid (a : Claim) : Guard := .all [
  a.priorObligation entrantAgreementSource,
  .check "Eine entgegenstehende Vereinbarung besteht" a.limitAgreed,
  .fact "Der Gläubiger ist ein Dritter" a.thirdParty [entrantAgreementSource]]

def Claim.objection (a : Claim) : Guard := .all [
  a.core objectionSource,
  .check "Die Einwendung oder Einrede ist nicht in der Person des Gesellschafters begründet" (!a.objectionPersonal),
  .fact "Die Gesellschaft kann die Einwendung oder Einrede erheben" a.companyCanRaise [objectionSource]]

def Claim.refusal (a : Claim) : Guard := .all [
  a.core refusalSource,
  .check "Der Gesellschaft steht ein Gestaltungsrecht zu" (a.right != .none),
  .any [.check "Es ist ein Anfechtungs- oder Aufrechnungsrecht" (a.right == .avoidance || a.right == .setoff),
        .fact "Die Ausübung des Gestaltungsrechts würde die Gesellschaft zur Leistungsverweigerung berechtigen" a.rightWouldJustify [refusalSource]],
  .fact "Das Gestaltungsrecht steht der Gesellschaft noch zu" a.rightHeld [refusalSource]]

def Claim.findings (a : Claim) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "liable" [liabilitySource] "Der Gesellschafter haftet als Gesamtschuldner persönlich" a.liable,
   b "agreement" [liabilityAgreementSource] "Die entgegenstehende Vereinbarung ist Dritten gegenüber unwirksam" a.agreementVoid,
   b "entrant" [entrantSource] "Der Eintretende haftet für die vor dem Eintritt begründete Verbindlichkeit" a.entrant,
   b "entrant-agreement" [entrantAgreementSource] "Die entgegenstehende Vereinbarung des Eintretenden ist Dritten gegenüber unwirksam" a.entrantAgreementVoid,
   b "objection" [objectionSource] "Der Gesellschafter kann die Einwendung der Gesellschaft geltend machen" a.objection,
   b "refusal" [refusalSource] "Der Gesellschafter kann die Befriedigung des Gläubigers verweigern" a.refusal]

/-! ### § 129: Zwangsvollstreckung -/

inductive Title where
  | none | againstCompany | againstPartner
  deriving BEq, DecidableEq, Repr

inductive Target where
  | companyAssets | partnerAssets
  deriving BEq, DecidableEq, Repr

structure Enforcement extends Ctx where
  title : Title
  target : Target
  /-- Zusätzlich liegt ein Titel gegen den betroffenen Gesellschafter persönlich vor. -/
  personalTitle : Bool := false
  deriving Repr

def Enforcement.companyAssets (a : Enforcement) : Guard := .all [
  a.base titleSource,
  .check "Vollstreckt wird in das Vermögen der Gesellschaft" (a.target == .companyAssets),
  .check "Ein Titel gegen die Gesellschaft liegt vor" (a.title == .againstCompany)]

def Enforcement.noPartner (a : Enforcement) : Guard := .all [
  a.base noPartnerEnforcementSource,
  .check "Es liegt ein Titel gegen die Gesellschaft vor" (a.title == .againstCompany),
  .check "Vollstreckt wird in das Vermögen eines Gesellschafters" (a.target == .partnerAssets),
  .check "Gegen den Gesellschafter liegt kein eigener Titel vor" (!a.personalTitle)]

def Enforcement.findings (a : Enforcement) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "company-assets" [titleSource] "Die Zwangsvollstreckung in das Gesellschaftsvermögen setzt einen Titel gegen die Gesellschaft voraus" a.companyAssets,
   b "no-partner" [noPartnerEnforcementSource] "Aus dem Titel gegen die Gesellschaft findet keine Zwangsvollstreckung gegen die Gesellschafter statt" a.noPartner]

/-! ### § 130: Ausscheiden -/

inductive ExitReason where
  | death | notice | insolvency | creditorNotice | exclusion | contractual | other
  deriving BEq, DecidableEq, Repr

structure Exit extends Ctx where
  reason : ExitReason
  contractDissolves : Evidence := .unknown
  contractAllows : Evidence := .unknown
  eventDay : Day
  noticeEnd : Option Day := none
  judgmentFinalOn : Option Day := none
  deriving Repr

/-- Tag des Ausscheidens; `none`, solange eine Ausschließung nicht rechtskräftig ist. -/
def Exit.exitDay (a : Exit) : Option Day :=
  match a.reason with
  | .notice | .creditorNotice => some (match a.noticeEnd with | some e => laterOf a.eventDay e | none => a.eventDay)
  | .exclusion => match a.judgmentFinalOn with | some j => some (laterOf a.eventDay j) | none => none
  | _ => some a.eventDay

def Exit.statutory (a : Exit) : Guard := .all [
  a.base groundsSource,
  .check "Es liegt einer der fünf gesetzlichen Gründe vor" (a.reason != .contractual && a.reason != .other),
  .deny (.fact "Der Gesellschaftsvertrag sieht für diesen Fall die Auflösung vor" a.contractDissolves [groundsSource])]

def Exit.contractual (a : Exit) : Guard := .all [
  a.base contractGroundsSource,
  .check "Der Grund ist im Gesellschaftsvertrag vereinbart" (a.reason == .contractual),
  .fact "Der Gesellschaftsvertrag vereinbart diesen Grund für das Ausscheiden" a.contractAllows [contractGroundsSource]]

def Exit.exited (a : Exit) : Guard := .all [
  a.base exitTimeSource,
  .any [a.statutory, a.contractual],
  .check "Der Zeitpunkt des Ausscheidens (Kündigungsfrist, Rechtskraft) ist erreicht" (atOrBefore a.exitDay a.atTime.day)]

def Exit.findings (a : Exit) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "statutory" [groundsSource] "Ein gesetzlicher Grund führt zum Ausscheiden" a.statutory,
   b "contractual" [contractGroundsSource] "Ein vertraglicher Grund führt zum Ausscheiden" a.contractual,
   b "exited" [exitTimeSource] "Der Gesellschafter ist ausgeschieden" a.exited]

/-! ### § 131: Erbe -/

inductive HeirAct where
  | request | terminate | other
  deriving BEq, DecidableEq, Repr

structure Heir extends Ctx where
  /-- Der Anteil ist auf den Erben übergegangen. -/
  inherited : Evidence := .unknown
  knowledgeDay : Day
  /-- Ende der Ausschlagungsfrist, solange das Recht zur Ausschlagung nicht verloren ist. -/
  disclaimerEnd : Option Day := none
  act : HeirAct
  actDay : Day
  requestMade : Evidence := .unknown
  accepted : Evidence := .unknown
  /-- Tag des Ausscheidens, der Auflösung oder der Einräumung der Kommanditistenstellung. -/
  endEventDay : Option Day := none
  clauseExcludes : Evidence := .unknown
  deriving Repr

def Heir.threeMonths (a : Heir) : Day := plusMonths a.knowledgeDay 3

def Heir.deadline (a : Heir) : Day :=
  match a.disclaimerEnd with | some e => laterOf e a.threeMonths | none => a.threeMonths

def Heir.request (a : Heir) : Guard := .all [
  a.base heirRequestSource,
  .fact "Der Anteil des verstorbenen Gesellschafters ist auf den Erben übergegangen" a.inherited [heirRequestSource],
  .check "Der Erbe beantragt die Stellung eines Kommanditisten" (a.act == .request),
  .check "Der Antrag ist innerhalb der Frist gestellt" (notAfter a.actDay a.deadline)]

def Heir.terminate (a : Heir) : Guard := .all [
  a.base heirTerminateSource,
  .fact "Der Anteil des verstorbenen Gesellschafters ist auf den Erben übergegangen" a.inherited [heirTerminateSource],
  .fact "Der Erbe hat den Antrag gestellt" a.requestMade [heirTerminateSource],
  .deny (.fact "Die anderen Gesellschafter nehmen den Antrag an" a.accepted [heirTerminateSource]),
  .check "Der Erbe kündigt" (a.act == .terminate),
  .check "Die Kündigung geht innerhalb der Frist ein" (notAfter a.actDay a.deadline)]

def Heir.withinThree (a : Heir) : Guard := .all [
  a.base heirPeriodSource,
  .check "Das Recht wird geltend gemacht" (a.act != .other),
  .check "Die Erklärung kommt innerhalb von drei Monaten nach Kenntnis vom Anfall der Erbschaft" (notAfter a.actDay a.threeMonths)]

def Heir.extended (a : Heir) : Guard := .all [
  a.base heirExtensionSource,
  .check "Das Recht wird geltend gemacht" (a.act != .other),
  .check "Das Recht zur Ausschlagung ist bei Ablauf der drei Monate noch nicht verloren"
    (match a.disclaimerEnd with | some e => before a.threeMonths e | none => false),
  .check "Die Erklärung kommt nach den drei Monaten, aber noch vor Ende der Ausschlagungsfrist"
    (before a.threeMonths a.actDay && notAfter a.actDay a.deadline)]

def Heir.limited (a : Heir) : Guard := .all [
  a.base heirLiabilitySource,
  .check "Der Erbe scheidet aus, die Gesellschaft wird aufgelöst oder ihm wird die Kommanditistenstellung eingeräumt, jeweils innerhalb der Frist"
    (atOrBefore a.endEventDay a.deadline)]

def Heir.clauseVoid (a : Heir) : Guard := .all [
  a.base heirClauseSource,
  .fact "Der Gesellschaftsvertrag schließt die Rechte der Absätze 1 bis 4 aus" a.clauseExcludes [heirClauseSource]]

def Heir.findings (a : Heir) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "request" [heirRequestSource] "Der Erbe kann die Stellung eines Kommanditisten beantragen" a.request,
   b "terminate" [heirTerminateSource] "Der Erbe kann ohne Kündigungsfrist kündigen" a.terminate,
   b "three-months" [heirPeriodSource] "Das Recht ist innerhalb von drei Monaten ausgeübt" a.withinThree,
   b "extended" [heirExtensionSource] "Die Frist reicht bis zum Ende der Ausschlagungsfrist" a.extended,
   b "limited" [heirLiabilitySource] "Der Erbe haftet nur nach Erbrecht für die Nachlassverbindlichkeiten" a.limited,
   b "clause" [heirClauseSource] "Der Gesellschaftsvertrag kann die Rechte nicht ausschließen" a.clauseVoid]

/-! ### § 132: Kündigung durch den Gesellschafter -/

inductive Term where
  | indefinite | fixed
  deriving BEq, DecidableEq, Repr

structure Notice extends Ctx where
  term : Term
  noticeDay : Day
  yearEnds : List Day
  effectiveOn : Day
  importantReason : Evidence := .unknown
  breach : Evidence := .unknown
  adult : Evidence := .unknown
  authorised112 : Evidence := .unknown
  personalNeedsOnly : Evidence := .unknown
  knowledgeDay : Day
  untimely : Evidence := .unknown
  damage : Nat := 0
  clauseExcludes : Evidence := .unknown
  deriving Repr

def Notice.ordinary (a : Notice) : Guard := .all [
  a.base noticeSource,
  .check "Das Gesellschaftsverhältnis ist auf unbestimmte Zeit eingegangen" (a.term == .indefinite),
  .check "Die Kündigung wirkt zum Ablauf eines Geschäftsjahres" (a.yearEnds.contains a.effectiveOn),
  .check "Zwischen Kündigung und Ablauf des Geschäftsjahres liegen mindestens sechs Monate"
    (notAfter (plusMonths a.noticeDay 6) a.effectiveOn)]

def Notice.fixedTerm (a : Notice) : Guard := .all [
  a.base fixedTermSource,
  .check "Für das Gesellschaftsverhältnis ist eine Zeitdauer vereinbart" (a.term == .fixed),
  .fact "Ein wichtiger Grund liegt vor" a.importantReason [fixedTermSource]]

def Notice.breachReason (a : Notice) : Guard := .all [
  a.base breachSource,
  .check "Das Gesellschaftsverhältnis ist für eine Zeitdauer eingegangen" (a.term == .fixed),
  .fact "Ein anderer Gesellschafter hat eine wesentliche Pflicht vorsätzlich oder grob fahrlässig verletzt oder sie wird unmöglich" a.breach [breachSource]]

def Notice.noPeriod (a : Notice) : Guard := .all [
  a.base noPeriodSource,
  .fact "Ein wichtiger Grund nach Absatz 2 Satz 2 liegt vor" a.breach [noPeriodSource],
  .check "Die Kündigung wirkt ohne Kündigungsfrist" (a.effectiveOn == a.noticeDay)]

def Notice.adultRight (a : Notice) : Guard := .all [
  a.base adultSource,
  .fact "Der Gesellschafter ist volljährig geworden" a.adult [adultSource],
  .deny (.fact "Der Gesellschafter war zum selbständigen Betrieb eines Erwerbsgeschäfts nach § 112 BGB ermächtigt" a.authorised112 [adultSource]),
  .deny (.fact "Der Zweck der Gesellschaft diente allein persönlichen Bedürfnissen" a.personalNeedsOnly [adultSource])]

def Notice.adultExcluded (a : Notice) : Guard := .all [
  a.base adultExceptionSource,
  .fact "Der Gesellschafter ist volljährig geworden" a.adult [adultExceptionSource],
  .any [.fact "Der Gesellschafter war nach § 112 BGB ermächtigt" a.authorised112 [adultExceptionSource],
        .fact "Der Zweck der Gesellschaft diente allein persönlichen Bedürfnissen" a.personalNeedsOnly [adultExceptionSource]]]

def Notice.adultInTime (a : Notice) : Guard := .all [
  a.base adultPeriodSource,
  .fact "Der Gesellschafter ist volljährig geworden" a.adult [adultPeriodSource],
  .check "Die Kündigung wird binnen drei Monaten nach Kenntnis der Gesellschafterstellung erklärt"
    (notAfter a.noticeDay (plusMonths a.knowledgeDay 3))]

def Notice.damages (a : Notice) : Guard := .all [
  a.base untimelySource,
  .fact "Die Kündigung geschieht zur Unzeit" a.untimely [untimelySource],
  .deny (.fact "Ein wichtiger Grund für die unzeitige Kündigung liegt vor" a.importantReason [untimelySource]),
  .check "Der Gesellschaft ist ein Schaden entstanden" (0 < a.damage)]

def Notice.clauseVoid (a : Notice) : Guard := .all [
  a.base noticeClauseSource,
  .fact "Der Gesellschaftsvertrag schließt das Kündigungsrecht aus oder beschränkt es zuwider" a.clauseExcludes [noticeClauseSource]]

def Notice.findings (a : Notice) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "ordinary" [noticeSource] "Die Kündigung wirkt nach sechs Monaten zum Ablauf des Geschäftsjahres" a.ordinary,
   b "fixed-term" [fixedTermSource] "Die Kündigung vor Zeitablauf ist zulässig" a.fixedTerm,
   b "breach" [breachSource] "Ein wichtiger Grund liegt vor" a.breachReason,
   b "no-period" [noPeriodSource] "Die Kündigung ist ohne Kündigungsfrist zulässig" a.noPeriod,
   b "adult" [adultSource] "Der Volljährige kann seine Mitgliedschaft kündigen" a.adultRight,
   b "adult-excluded" [adultExceptionSource] "Das Kündigungsrecht des Volljährigen besteht nicht" a.adultExcluded,
   b "adult-in-time" [adultPeriodSource] "Die Kündigung des Volljährigen ist rechtzeitig" a.adultInTime,
   b "damages" [untimelySource] "Der Gesellschafter hat der Gesellschaft den Schaden in Höhe des Betrags zu ersetzen" a.damages,
   b "clause" [noticeClauseSource] "Die vertragliche Regelung ist unwirksam" a.clauseVoid]

/-! ### § 133: Kündigung durch Privatgläubiger -/

structure CreditorNotice extends Ctx where
  failedAttemptOn : Option Day := none
  attachmentOn : Option Day := none
  titleFinal : Evidence := .unknown
  noticeDay : Day
  yearEnds : List Day
  effectiveOn : Day
  deriving Repr

def CreditorNotice.notice (a : CreditorNotice) : Guard := .all [
  a.base creditorNoticeSource,
  .check "Eine Zwangsvollstreckung in das bewegliche Vermögen ist innerhalb der letzten sechs Monate vor der Pfändung erfolglos versucht worden"
    (match a.failedAttemptOn, a.attachmentOn with
     | some f, some p => notAfter f p && notAfter p (plusMonths f 6)
     | _, _ => false),
  .fact "Der Schuldtitel ist nicht bloß vorläufig vollstreckbar" a.titleFinal [creditorNoticeSource],
  .check "Die Pfändung des Anteils ist vor der Kündigung erwirkt" (atOrBefore a.attachmentOn a.noticeDay),
  .check "Die Kündigung wirkt zum Ablauf eines Geschäftsjahres nach sechs Monaten"
    (a.yearEnds.contains a.effectiveOn && notAfter (plusMonths a.noticeDay 6) a.effectiveOn)]

def CreditorNotice.findings (a : CreditorNotice) : List (Branch String) :=
  [branch a.name a.atTime.tick? "notice" [creditorNoticeSource]
    "Der Privatgläubiger kann die Mitgliedschaft nach sechs Monaten zum Ablauf des Geschäftsjahrs kündigen" a.notice]

/-! ### § 134: Ausschließung -/

structure Exclusion extends Ctx where
  partners : List String
  target : String
  applicants : List String
  importantReason : Evidence := .unknown
  breach : Evidence := .unknown
  contractDifferent : Evidence := .unknown
  deriving Repr

def Exclusion.remaining (a : Exclusion) : Nat := (a.partners.filter fun p => p != a.target).length

def Exclusion.court (a : Exclusion) : Guard := .all [
  a.base exclusionSource,
  .check "Der Betroffene ist Gesellschafter" (a.partners.contains a.target),
  .fact "In der Person des Gesellschafters ist ein wichtiger Grund eingetreten" a.importantReason [exclusionSource],
  .check "Alle anderen Gesellschafter haben die Ausschließung beantragt"
    (!(a.partners.filter fun p => p != a.target).isEmpty &&
     (a.partners.filter fun p => p != a.target).all fun p => a.applicants.contains p),
  .deny (.fact "Der Gesellschaftsvertrag bestimmt etwas anderes" a.contractDifferent [exclusionSource])]

def Exclusion.breachReason (a : Exclusion) : Guard := .all [
  a.base exclusionBreachSource,
  .fact "Der Gesellschafter hat eine wesentliche Pflicht vorsätzlich oder grob fahrlässig verletzt oder sie wird ihm unmöglich" a.breach [exclusionBreachSource]]

def Exclusion.sole (a : Exclusion) : Guard := .all [
  a.court,
  .check "Nach der Ausschließung verbleibt nur ein Gesellschafter" (a.remaining == 1)]

def Exclusion.findings (a : Exclusion) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "court" [exclusionSource] "Die Ausschließung kann durch gerichtliche Entscheidung ausgesprochen werden" a.court,
   b "breach" [exclusionBreachSource] "Ein wichtiger Grund liegt vor" a.breachReason,
   b "sole" [soleRemainingSource] "Der Klage steht nicht entgegen, dass nur ein Gesellschafter verbleibt" (.all [a.base soleRemainingSource, a.sole])]

/-! ### §§ 135, 136: Abfindung und Fehlbetrag -/

structure Settlement extends Ctx where
  exitedOn : Option Day := none
  contractDifferent : Evidence := .unknown
  partnerLiable : Evidence := .unknown
  byExclusion : Bool := false
  claimFiledOn : Option Day := none
  valuationDay : Option Day := none
  /-- Wert des Gesellschaftsvermögens in Euro am Tag des Ausscheidens und am Tag der Klageerhebung. -/
  valueAtExit : Nat
  valueAtClaim : Nat
  shareNum : Nat
  shareDen : Nat
  claimed : Nat
  unduedAmount : Nat := 0
  securityOffered : Nat := 0
  needsEstimate : Evidence := .unknown
  deriving Repr

def Settlement.exited (a : Settlement) : Bool := atOrBefore a.exitedOn a.atTime.day

def Settlement.value (a : Settlement) : Nat := if a.byExclusion then a.valueAtClaim else a.valueAtExit

/-- Abfindung nach dem Wert des Anteils: Anteil am maßgebenden Vermögen. -/
def Settlement.compensation (a : Settlement) : Nat := a.value * a.shareNum / a.shareDen

def Settlement.release (a : Settlement) : Guard := .all [
  a.base releaseSource,
  .check "Der Gesellschafter ist ausgeschieden" a.exited,
  .fact "Der Ausgeschiedene haftet für Verbindlichkeiten der Gesellschaft" a.partnerLiable [releaseSource],
  .deny (.fact "Der Gesellschaftsvertrag bestimmt etwas anderes" a.contractDifferent [releaseSource])]

def Settlement.pay (a : Settlement) : Guard := .all [
  a.base compensationSource,
  .check "Der Gesellschafter ist ausgeschieden" a.exited,
  .check "Der Nenner des Anteils ist positiv" (0 < a.shareDen),
  .deny (.fact "Der Gesellschaftsvertrag bestimmt etwas anderes" a.contractDifferent [compensationSource]),
  .check "Verlangt wird ein positiver Betrag, höchstens der Wert des Anteils" (0 < a.claimed && a.claimed ≤ a.compensation)]

def Settlement.security (a : Settlement) : Guard := .all [
  a.base securitySource,
  .check "Der Gesellschafter ist ausgeschieden" a.exited,
  .check "Es bestehen noch nicht fällige Verbindlichkeiten" (0 < a.unduedAmount),
  .check "Die angebotene Sicherheit deckt die noch nicht fälligen Verbindlichkeiten" (a.unduedAmount ≤ a.securityOffered)]

def Settlement.valuation (a : Settlement) : Guard := .all [
  a.base valuationDaySource,
  .check "Es handelt sich um eine Ausschließung nach § 134" a.byExclusion,
  .check "Maßgebend ist der Tag der Klageerhebung"
    (match a.claimFiledOn, a.valuationDay with | some c, some v => c == v | _, _ => false)]

def Settlement.estimate (a : Settlement) : Guard := .all [
  a.base estimationSource,
  .fact "Der Wert des Anteils lässt sich nicht anders ermitteln" a.needsEstimate [estimationSource]]

def Settlement.findings (a : Settlement) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "release" [releaseSource] "Die Gesellschaft hat den Ausgeschiedenen von der Haftung zu befreien" a.release,
   b "compensation" [compensationSource] "Die Gesellschaft hat dem Ausgeschiedenen die angemessene Abfindung zu zahlen" a.pay,
   b "security" [securitySource] "Die Gesellschaft kann Sicherheit statt Befreiung leisten" a.security,
   b "valuation" [valuationDaySource] "Maßgebend ist die Vermögenslage bei Erhebung der Ausschließungsklage" a.valuation,
   b "estimate" [estimationSource] "Der Wert des Anteils ist durch Schätzung zu ermitteln" a.estimate]

structure Shortfall extends Ctx where
  exitedOn : Option Day := none
  assets : Nat
  liabilities : Nat
  lossNum : Nat
  lossDen : Nat
  claimed : Nat
  deriving Repr

def Shortfall.amount (a : Shortfall) : Nat := a.liabilities - a.assets
/-- Anteil des Ausgeschiedenen am Fehlbetrag nach dem Verhältnis seines Anteils an Gewinn und Verlust. -/
def Shortfall.share (a : Shortfall) : Nat := a.amount * a.lossNum / a.lossDen

def Shortfall.contribution (a : Shortfall) : Guard := .all [
  a.base shortfallSource,
  .check "Der Gesellschafter ist ausgeschieden" (atOrBefore a.exitedOn a.atTime.day),
  .check "Der Wert des Gesellschaftsvermögens reicht zur Deckung der Verbindlichkeiten nicht aus" (a.assets < a.liabilities),
  .check "Der Nenner des Verlustanteils ist positiv" (0 < a.lossDen),
  .check "Verlangt wird ein positiver Betrag, höchstens der Anteil am Fehlbetrag" (0 < a.claimed && a.claimed ≤ a.share)]

def Shortfall.findings (a : Shortfall) : List (Branch String) :=
  [branch a.name a.atTime.tick? "shortfall" [shortfallSource]
    "Der Ausgeschiedene hat der Gesellschaft für den Fehlbetrag nach seinem Verlustanteil aufzukommen" a.contribution]

/-! ### § 137: Nachhaftung -/

structure AfterLiability extends Ctx where
  exitDay : Day
  arisenDay : Day
  dueDay : Day
  knowledgeDay : Option Day := none
  registeredDay : Option Day := none
  titled : Evidence := .unknown
  enforcement : Evidence := .unknown
  writtenAck : Evidence := .unknown
  damages : Bool := false
  breachDay : Option Day := none
  deriving Repr

/-- Beginn der Fünfjahresfrist: Kenntnis des Gläubigers oder Eintragung, je nachdem was zuerst eintritt. -/
def AfterLiability.start (a : AfterLiability) : Option Day :=
  match a.knowledgeDay, a.registeredDay with
  | some k, some r => some (if before k r then k else r)
  | some k, none => some k
  | none, some r => some r
  | none, none => none

def AfterLiability.dueInTime (a : AfterLiability) : Guard := .all [
  a.base afterDueSource,
  .check "Die Verbindlichkeit ist bis zum Ausscheiden begründet worden" (notAfter a.arisenDay a.exitDay),
  .check "Die Verbindlichkeit ist vor Ablauf von fünf Jahren fällig"
    (match a.start with | some s => notAfter a.dueDay (plusMonths s 60) | none => false)]

def AfterLiability.title (a : AfterLiability) : Guard := .all [
  a.dueInTime, a.base afterTitleSource,
  .fact "Der Anspruch ist durch Urteil, Vollstreckungstitel oder Insolvenztabelle festgestellt" a.titled [afterTitleSource]]

def AfterLiability.enforce (a : AfterLiability) : Guard := .all [
  a.dueInTime, a.base afterEnforcementSource,
  .fact "Eine Vollstreckungshandlung ist vorgenommen oder beantragt (bei öffentlich-rechtlichen Verbindlichkeiten genügt ein Verwaltungsakt)" a.enforcement [afterEnforcementSource]]

def AfterLiability.damagesRule (a : AfterLiability) : Guard := .all [
  a.dueInTime, a.base afterDamagesSource,
  .check "Die Verbindlichkeit ist auf Schadensersatz gerichtet" a.damages,
  .check "Die zum Schadensersatz führende Pflichtverletzung liegt vor dem Ausscheiden" (atOrBefore a.breachDay a.exitDay)]

def AfterLiability.periodStart (a : AfterLiability) : Guard := .all [
  a.base afterStartSource,
  .check "Der Gläubiger hat Kenntnis vom Ausscheiden oder es ist im Handelsregister eingetragen" a.start.isSome]

def AfterLiability.acknowledgment (a : AfterLiability) : Guard := .all [
  a.dueInTime, a.base afterAcknowledgmentSource,
  .fact "Der Gesellschafter hat den Anspruch schriftlich anerkannt" a.writtenAck [afterAcknowledgmentSource]]

def AfterLiability.findings (a : AfterLiability) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "due" [afterDueSource] "Die Verbindlichkeit ist innerhalb von fünf Jahren fällig" a.dueInTime,
   b "title" [afterTitleSource] "Der Ausgeschiedene haftet, weil der Anspruch festgestellt ist" a.title,
   b "enforcement" [afterEnforcementSource] "Der Ausgeschiedene haftet, weil vollstreckt oder die Vollstreckung beantragt ist" a.enforce,
   b "damages" [afterDamagesSource] "Der Ausgeschiedene haftet für den Schadensersatz, weil die Pflichtverletzung vor dem Ausscheiden liegt" a.damagesRule,
   b "start" [afterStartSource] "Die Frist beginnt mit Kenntnis oder Eintragung" a.periodStart,
   b "acknowledgment" [afterAcknowledgmentSource] "Die Feststellung ist wegen des schriftlichen Anerkenntnisses entbehrlich" a.acknowledgment]

namespace Examples

def evaluation : Moment := ⟨date("2026-12-11"), 0⟩
def ctx : Ctx :=
  { name := "Muster-OHG", atTime := evaluation, pinnedVersionApplies := .yes }

def anna := "Anna Müller"
def bernd := "Bernd Schulz"
def carla := "Carla Weber"
def yearEnds : List Day := [date("2026-12-31"), date("2027-12-31")]

/-! #### § 123 -/

def arising : Arising :=
  { ctx with partners := [anna, bernd], registeredOn := some date("2026-03-01"), excludedBy107 := .no,
             agreedStart := some date("2026-09-01") }
def participating : Arising :=
  { arising with registeredOn := none, participatingSince := some date("2026-02-01"), consenting := [anna, bernd],
                 agreedStart := none }

/-! #### § 124 -/

def rep : Representation :=
  { ctx with partners := [anna, bernd, carla], actors := [anna], companyTransaction := .yes, thirdParty := .yes,
             addressee := some anna }
def jointRep : Representation :=
  { rep with jointGroup := [anna, bernd], actors := [anna, bernd], addressee := some bernd }
def delegating : Representation :=
  { rep with jointGroup := [anna, bernd], actors := [anna], delegate := some anna, authorisedBy := [bernd], delegatedActs := .yes }

/-! #### § 125 -/

def letter : Letter :=
  { ctx with partners := [.legalEntity, .legalEntity], shown := Letter.required, partnerDataShown := true }

/-! #### §§ 126 bis 128 -/

def claim : Claim :=
  { ctx with partners := [anna, bernd], debtor := bernd, claim := 10000, demanded := 6000, companyDebt := .yes,
             thirdParty := .yes, entryDay := some date("2026-04-01"), obligationDay := some date("2026-02-01"),
             companyCanRaise := .yes, right := .avoidance, rightHeld := .yes }

/-! #### § 130 -/

def exit : Exit := { ctx with reason := .death, eventDay := date("2026-05-10"), contractDissolves := .no, contractAllows := .no }
def noticeExit : Exit :=
  { exit with reason := .notice, eventDay := date("2026-06-30"), noticeEnd := some date("2027-06-30") }

/-! #### § 131 -/

def heir : Heir :=
  { ctx with inherited := .yes, knowledgeDay := date("2026-09-20"), act := .request, actDay := date("2026-11-30"),
             requestMade := .yes, accepted := .no, clauseExcludes := .no }

/-! #### § 132 -/

def notice : Notice :=
  { ctx with term := .indefinite, noticeDay := date("2026-06-15"), yearEnds := yearEnds, effectiveOn := date("2026-12-31"),
             importantReason := .no, breach := .no, adult := .no, authorised112 := .no, personalNeedsOnly := .no,
             knowledgeDay := date("2026-05-01"), untimely := .no, clauseExcludes := .no }

/-! #### § 133 -/

def creditorNotice : CreditorNotice :=
  { ctx with failedAttemptOn := some date("2026-03-10"), attachmentOn := some date("2026-05-20"), titleFinal := .yes,
             noticeDay := date("2026-06-15"), yearEnds := yearEnds, effectiveOn := date("2026-12-31") }

/-! #### § 134 -/

def exclusion : Exclusion :=
  { ctx with partners := [anna, bernd, carla], target := carla, applicants := [anna, bernd],
             importantReason := .yes, breach := .yes, contractDifferent := .no }

/-! #### §§ 135, 136 -/

def settlement : Settlement :=
  { ctx with exitedOn := some date("2026-09-30"), contractDifferent := .no, partnerLiable := .yes,
             claimFiledOn := some date("2026-06-01"), valuationDay := some date("2026-06-01"),
             valueAtExit := 300000, valueAtClaim := 240000, shareNum := 1, shareDen := 3, claimed := 100000,
             unduedAmount := 20000, securityOffered := 20000, needsEstimate := .yes }
def shortfall : Shortfall :=
  { ctx with exitedOn := some date("2026-09-30"), assets := 400000, liabilities := 520000, lossNum := 1, lossDen := 4,
             claimed := 30000 }

/-! #### § 137 -/

def after : AfterLiability :=
  { ctx with exitDay := date("2026-03-31"), arisenDay := date("2025-11-01"), dueDay := date("2027-06-30"),
             knowledgeDay := some date("2026-04-15"), registeredDay := some date("2026-05-02"),
             titled := .yes, enforcement := .no, writtenAck := .no }

set_option maxHeartbeats 1600000

theorem arising_follows_registration_or_consented_participation_and_a_later_start_is_void :
    arising.byRegistration.established = true ∧ arising.delayVoid.established = true ∧
    ({ arising with agreedStart := some date("2026-01-01") } : Arising).delayVoid.established = false ∧
    ({ arising with registeredOn := some date("2027-01-15") } : Arising).byRegistration.established = false ∧
    participating.byParticipation.established = true ∧ participating.start = some date("2026-02-01") ∧
    ({ participating with consenting := [anna] } : Arising).byParticipation.established = false ∧
    ({ participating with excludedBy107 := .yes } : Arising).byParticipation.established = false := by
  decide +kernel

theorem representation_and_letter_follow_actors_and_partners :
    rep.single.established = true ∧ ({ rep with excluded := [anna] } : Representation).single.established = false ∧
    jointRep.joint.established = true ∧ jointRep.single.established = false ∧
    ({ jointRep with actors := [anna] } : Representation).joint.established = false ∧
    delegating.delegation.established = true ∧
    ({ delegating with delegatedActs := .no } : Representation).delegation.established = false ∧
    rep.limitation.established = false ∧ ({ rep with restriction := some .byTime } : Representation).examples.established = true ∧
    ({ rep with restriction := some .other } : Representation).examples.established = false ∧
    letter.basic.established = true ∧ letter.partnerData.established = true ∧
    ({ letter with shown := ["Firma", "Sitz", "Registernummer"] } : Letter).basic.established = false ∧
    ({ letter with partners := [.legalEntity, .partnershipWithNatural], partnerDataShown := false } : Letter).exception.established = true ∧
    ({ letter with partners := [.natural, .legalEntity] } : Letter).partnerData.established = false := by
  decide +kernel

theorem liability_enforcement_and_objections_follow_their_conditions :
    claim.liable.established = true ∧ ({ claim with demanded := 12000 } : Claim).liable.established = false ∧
    claim.entrant.established = true ∧ ({ claim with obligationDay := some date("2026-06-01") } : Claim).entrant.established = false ∧
    claim.agreementVoid.established = false ∧ ({ claim with limitAgreed := true } : Claim).agreementVoid.established = true ∧
    claim.objection.established = true ∧ ({ claim with objectionPersonal := true } : Claim).objection.established = false ∧
    claim.refusal.established = true ∧ ({ claim with rightHeld := .no } : Claim).refusal.established = false ∧
    ({ ctx with title := .againstCompany, target := .companyAssets } : Enforcement).companyAssets.established = true ∧
    ({ ctx with title := .againstPartner, target := .companyAssets } : Enforcement).companyAssets.established = false ∧
    ({ ctx with title := .againstCompany, target := .partnerAssets } : Enforcement).noPartner.established = true ∧
    ({ ctx with title := .againstCompany, target := .partnerAssets, personalTitle := true } : Enforcement).noPartner.established = false := by
  decide +kernel

theorem exit_and_heir_rights_follow_the_dates_and_the_deadline :
    exit.exited.established = true ∧ noticeExit.statutory.established = true ∧ noticeExit.exited.established = false ∧
    ({ noticeExit with noticeEnd := some date("2026-09-30") } : Exit).exited.established = true ∧
    ({ exit with contractDissolves := .yes } : Exit).statutory.established = false ∧
    ({ exit with reason := .exclusion, eventDay := date("2026-08-01") } : Exit).exited.established = false ∧
    ({ exit with reason := .contractual, contractAllows := .yes } : Exit).contractual.established = true ∧
    heir.threeMonths = date("2026-12-20") ∧ heir.request.established = true ∧
    ({ heir with actDay := date("2027-01-10") } : Heir).request.established = false ∧
    ({ heir with actDay := date("2027-01-10"), disclaimerEnd := some date("2027-02-15") } : Heir).extended.established = true ∧
    ({ heir with actDay := date("2027-01-10"), disclaimerEnd := some date("2027-02-15") } : Heir).withinThree.established = false ∧
    ({ heir with act := .terminate, actDay := date("2026-12-05") } : Heir).terminate.established = true ∧
    ({ heir with act := .terminate, accepted := .yes } : Heir).terminate.established = false ∧
    ({ heir with endEventDay := some date("2026-12-01") } : Heir).limited.established = true := by
  decide +kernel

theorem notice_creditor_notice_and_exclusion_follow_their_conditions :
    notice.ordinary.established = true ∧ ({ notice with noticeDay := date("2026-07-15") } : Notice).ordinary.established = false ∧
    ({ notice with effectiveOn := date("2026-10-31") } : Notice).ordinary.established = false ∧
    ({ notice with term := .fixed, breach := .yes, effectiveOn := date("2026-06-15") } : Notice).noPeriod.established = true ∧
    ({ notice with adult := .yes } : Notice).adultInTime.established = true ∧
    ({ notice with adult := .yes, noticeDay := date("2026-09-01") } : Notice).adultInTime.established = false ∧
    ({ notice with adult := .yes, authorised112 := .yes } : Notice).adultRight.established = false ∧
    ({ notice with untimely := .yes, damage := 3000 } : Notice).damages.established = true ∧
    ({ notice with untimely := .yes, importantReason := .yes, damage := 3000 } : Notice).damages.established = false ∧
    creditorNotice.notice.established = true ∧
    ({ creditorNotice with failedAttemptOn := some date("2025-11-01") } : CreditorNotice).notice.established = false ∧
    ({ creditorNotice with noticeDay := date("2026-08-01") } : CreditorNotice).notice.established = false ∧
    exclusion.court.established = true ∧ exclusion.sole.established = false ∧
    ({ exclusion with partners := [anna, carla], applicants := [anna] } : Exclusion).sole.established = true ∧
    ({ exclusion with applicants := [anna] } : Exclusion).court.established = false := by
  decide +kernel

theorem settlement_shortfall_and_after_liability_are_computed :
    settlement.compensation = 100000 ∧ settlement.pay.established = true ∧
    ({ settlement with claimed := 120000 } : Settlement).pay.established = false ∧
    ({ settlement with byExclusion := true } : Settlement).compensation = 80000 ∧
    ({ settlement with byExclusion := true, claimed := 80000 } : Settlement).valuation.established = true ∧
    settlement.valuation.established = false ∧ settlement.security.established = true ∧
    ({ settlement with securityOffered := 10000 } : Settlement).security.established = false ∧
    shortfall.share = 30000 ∧ shortfall.contribution.established = true ∧
    ({ shortfall with claimed := 40000 } : Shortfall).contribution.established = false ∧
    ({ shortfall with assets := 520000 } : Shortfall).contribution.established = false ∧
    after.start = some date("2026-04-15") ∧ after.title.established = true ∧
    ({ after with dueDay := date("2031-06-30") } : AfterLiability).dueInTime.established = false ∧
    ({ after with dueDay := date("2031-04-15") } : AfterLiability).dueInTime.established = true ∧
    ({ after with arisenDay := date("2026-06-01") } : AfterLiability).dueInTime.established = false ∧
    ({ after with damages := true, breachDay := some date("2026-01-15") } : AfterLiability).damagesRule.established = true ∧
    ({ after with damages := true, breachDay := some date("2026-05-01") } : AfterLiability).damagesRule.established = false := by
  decide +kernel

/-! #### Fälle -/

private def mk (premise : String) (id description : String) (findings : List (Branch String)) (t : Option Tick) :
    PackageCase :=
  ⟨"hgb-general-partnership-rules-" ++ id, description, findings, t, [], [premise]⟩

private def arisingCase (id d : String) (a : Arising) : PackageCase :=
  mk "Eintragungs- und Teilnahmetage werden mit dem Prüftag verglichen; die Zustimmung wird aus den Gesellschaftern gerechnet, § 107 Absatz 1 ist ein Beleg." id d a.findings a.atTime.tick?
private def repCase (id d : String) (a : Representation) : PackageCase :=
  mk "Handelnde, Ausgeschlossene und Gesamtvertreter werden mit den Gesellschaftern verglichen; Gläubigerstellung und Art des Geschäfts sind Belege." id d a.findings a.atTime.tick?
private def letterCase (id d : String) (a : Letter) : PackageCase :=
  mk "Die Angaben auf dem Geschäftsbrief werden mit den Pflichtangaben verglichen; die Art der Gesellschafter ist Eingabe." id d a.findings a.atTime.tick?
private def claimCase (id d : String) (a : Claim) : PackageCase :=
  mk "Betrag der Verbindlichkeit und Forderung sind Beträge in Euro; Eintritts- und Begründungstag werden verglichen, Tatsachen zur Gesellschaft sind Belege." id d a.findings a.atTime.tick?
private def enforcementCase (id d : String) (a : Enforcement) : PackageCase :=
  mk "Art des Titels und Ziel der Vollstreckung sind Eingaben." id d a.findings a.atTime.tick?
private def exitCase (id d : String) (a : Exit) : PackageCase :=
  mk "Grund, Ereignistag, Kündigungsfristende und Rechtskraft werden verglichen; Vertragsbestimmungen sind Belege." id d a.findings a.atTime.tick?
private def heirCase (id d : String) (a : Heir) : PackageCase :=
  mk "Kenntnis-, Handlungs- und Ausschlagungsfristtage werden verglichen; die Dreimonatsfrist wird gerechnet, Erbfall und Annahme des Antrags sind Belege." id d a.findings a.atTime.tick?
private def noticeCase (id d : String) (a : Notice) : PackageCase :=
  mk "Kündigungstag, Geschäftsjahresende und Kenntnistag werden verglichen; die Sechs- und Dreimonatsfristen werden gerechnet, wichtiger Grund und Vertragsklausel sind Belege." id d a.findings a.atTime.tick?
private def creditorCase (id d : String) (a : CreditorNotice) : PackageCase :=
  mk "Tage der erfolglosen Vollstreckung, der Pfändung und der Kündigung werden verglichen; die Vollstreckbarkeit des Titels ist ein Beleg." id d a.findings a.atTime.tick?
private def exclusionCase (id d : String) (a : Exclusion) : PackageCase :=
  mk "Die antragstellenden Gesellschafter werden mit den übrigen Gesellschaftern verglichen; der wichtige Grund ist ein Beleg." id d a.findings a.atTime.tick?
private def settlementCase (id d : String) (a : Settlement) : PackageCase :=
  mk "Wert des Gesellschaftsvermögens, Anteil, Forderung und Sicherheit sind Beträge in Euro; die Abfindung wird gerechnet." id d a.findings a.atTime.tick?
private def shortfallCase (id d : String) (a : Shortfall) : PackageCase :=
  mk "Vermögen, Verbindlichkeiten und Verlustanteil sind Eingaben; der Fehlbetrag und der Anteil daran werden gerechnet." id d a.findings a.atTime.tick?
private def afterCase (id d : String) (a : AfterLiability) : PackageCase :=
  mk "Ausscheiden, Begründung, Fälligkeit, Kenntnis und Eintragung werden als Tage verglichen; die Fünfjahresfrist wird gerechnet, Feststellung und Vollstreckung sind Belege." id d a.findings a.atTime.tick?

def cases : List PackageCase := [
  arisingCase "arising-registered" "Die Gesellschaft ist eingetragen; vereinbart ist ein späterer Beginn." arising,
  arisingCase "arising-participation" "Die Gesellschaft nimmt mit Zustimmung aller Gesellschafter am Rechtsverkehr teil, ohne eingetragen zu sein." participating,
  arisingCase "arising-no-consent" "Ein Gesellschafter hat dem Handeln im Rechtsverkehr nicht zugestimmt." { participating with consenting := [anna] },
  arisingCase "arising-no-commercial-business" "Nach § 107 Absatz 1 ist die Eintragung erforderlich." { participating with excludedBy107 := .yes },
  arisingCase "arising-not-yet" "Die Eintragung liegt nach dem Prüftag." { arising with registeredOn := some date("2027-01-15") },
  arisingCase "arising-earlier-agreement" "Der vereinbarte Beginn liegt vor dem Bestehen." { arising with agreedStart := some date("2026-01-01") },
  repCase "rep-single" "Ein Gesellschafter handelt allein." rep,
  repCase "rep-excluded" "Der handelnde Gesellschafter ist von der Vertretung ausgeschlossen." { rep with excluded := [anna] },
  repCase "rep-restricted-by-time" "Die Vertretungsbefugnis ist zeitlich beschränkt." { rep with restriction := some .byTime },
  repCase "rep-restricted-other" "Die Beschränkung gehört nicht zu den genannten Fällen." { rep with restriction := some .other },
  repCase "rep-restricted-not-third" "Der Gläubiger ist kein Dritter." { rep with restriction := some .byPlace, thirdParty := .no },
  repCase "rep-transaction-unknown" "Ob das Geschäft der Gesellschaft zuzurechnen ist, ist ungeklärt." { rep with companyTransaction := .unknown },
  repCase "rep-joint-complete" "Beide Gesamtvertreter handeln." jointRep,
  repCase "rep-joint-incomplete" "Nur einer der beiden Gesamtvertreter handelt." { jointRep with actors := [anna] },
  repCase "rep-delegation" "Ein Gesamtvertreter ist von dem anderen für bestimmte Geschäfte ermächtigt." delegating,
  repCase "rep-delegation-general" "Die Ermächtigung ist nicht auf bestimmte Geschäfte beschränkt." { delegating with delegatedActs := .no },
  repCase "rep-delegation-missing" "Der andere Gesamtvertreter hat nicht ermächtigt." { delegating with authorisedBy := [] },
  repCase "rep-addressee-not-authorised" "Die Erklärung geht an einen nicht vertretungsbefugten Gesellschafter." { rep with excluded := [anna, bernd], addressee := some bernd },
  letterCase "letter-complete" "Der Geschäftsbrief nennt alle Pflichtangaben und die Gesellschafter." letter,
  letterCase "letter-missing-court" "Das Registergericht fehlt." { letter with shown := ["Firma", "Sitz", "Registernummer"] },
  letterCase "letter-no-partner-data" "Die Angaben zu den Gesellschaftern fehlen." { letter with partnerDataShown := false },
  letterCase "letter-natural-partner" "Ein Gesellschafter ist eine natürliche Person." { letter with partners := [.natural, .legalEntity], partnerDataShown := false },
  letterCase "letter-exempt" "Eine Personengesellschaft mit natürlicher Person als persönlich haftendem Gesellschafter gehört zu den Gesellschaftern." { letter with partners := [.legalEntity, .partnershipWithNatural], partnerDataShown := false },
  letterCase "letter-partnership-without-natural" "Eine Personengesellschaft ohne natürliche Person als persönlich haftenden Gesellschafter gehört dazu." { letter with partners := [.legalEntity, .partnershipWithoutNatural], partnerDataShown := false },
  claimCase "claim-regular" "Der Gläubiger nimmt einen Gesellschafter für einen Teil der Verbindlichkeit in Anspruch." claim,
  claimCase "claim-agreement" "Die Gesellschafter haben die Haftung untereinander ausgeschlossen." { claim with limitAgreed := true },
  claimCase "claim-over-demand" "Verlangt wird mehr als die Verbindlichkeit." { claim with demanded := 12000 },
  claimCase "claim-not-partner" "Der Inanspruchgenommene ist kein Gesellschafter." { claim with debtor := carla },
  claimCase "claim-after-entry" "Die Verbindlichkeit ist erst nach dem Eintritt begründet worden." { claim with obligationDay := some date("2026-06-01") },
  claimCase "claim-entry-in-future" "Der Eintritt liegt nach dem Prüftag." { claim with entryDay := some date("2027-02-01") },
  claimCase "claim-personal-objection" "Die Einwendung ist in der Person des Gesellschafters begründet." { claim with objectionPersonal := true },
  claimCase "claim-company-cannot-raise" "Die Gesellschaft kann die Einrede nicht erheben." { claim with companyCanRaise := .no },
  claimCase "claim-right-lapsed" "Das Anfechtungsrecht steht der Gesellschaft nicht mehr zu." { claim with rightHeld := .no },
  claimCase "claim-other-right-justifies" "Ein sonstiges Gestaltungsrecht würde zur Leistungsverweigerung berechtigen." { claim with right := .other, rightWouldJustify := .yes },
  claimCase "claim-other-right-unjustified" "Ein sonstiges Gestaltungsrecht würde nicht zur Leistungsverweigerung berechtigen." { claim with right := .other, rightWouldJustify := .no },
  claimCase "claim-debt-unknown" "Das Bestehen der Verbindlichkeit ist ungeklärt." { claim with companyDebt := .unknown },
  enforcementCase "enforcement-company-title" "Der Gläubiger vollstreckt mit einem Titel gegen die Gesellschaft in deren Vermögen." { ctx with title := .againstCompany, target := .companyAssets },
  enforcementCase "enforcement-partner-assets" "Der Gläubiger will mit dem Titel gegen die Gesellschaft in das Vermögen eines Gesellschafters vollstrecken." { ctx with title := .againstCompany, target := .partnerAssets },
  enforcementCase "enforcement-partner-title" "Der Titel richtet sich nur gegen einen Gesellschafter." { ctx with title := .againstPartner, target := .companyAssets },
  enforcementCase "enforcement-personal-title" "Gegen den Gesellschafter liegt auch ein eigener Titel vor." { ctx with title := .againstCompany, target := .partnerAssets, personalTitle := true },
  enforcementCase "enforcement-no-title" "Es liegt kein Titel vor." { ctx with title := .none, target := .companyAssets },
  exitCase "exit-death" "Ein Gesellschafter ist gestorben." exit,
  exitCase "exit-notice-pending" "Die Kündigungsfrist läuft noch." noticeExit,
  exitCase "exit-notice-ended" "Die Kündigungsfrist ist abgelaufen." { noticeExit with noticeEnd := some date("2026-09-30") },
  exitCase "exit-contract-dissolution" "Der Gesellschaftsvertrag sieht für den Fall die Auflösung vor." { exit with contractDissolves := .yes },
  exitCase "exit-contractual" "Der Gesellschaftsvertrag nennt einen weiteren Grund." { exit with reason := .contractual, contractAllows := .yes, eventDay := date("2026-07-01") },
  exitCase "exit-contractual-not-agreed" "Der Grund ist im Gesellschaftsvertrag nicht vereinbart." { exit with reason := .contractual },
  exitCase "exit-exclusion-not-final" "Das Ausschließungsurteil ist nicht rechtskräftig." { exit with reason := .exclusion, eventDay := date("2026-08-01") },
  exitCase "exit-exclusion-final" "Das Ausschließungsurteil ist rechtskräftig." { exit with reason := .exclusion, eventDay := date("2026-08-01"), judgmentFinalOn := some date("2026-10-15") },
  exitCase "exit-other-reason" "Ein anderer Grund führt nicht zum Ausscheiden." { exit with reason := .other },
  heirCase "heir-request" "Der Erbe beantragt innerhalb der Frist die Stellung eines Kommanditisten." heir,
  heirCase "heir-terminate" "Der Erbe kündigt, nachdem der Antrag nicht angenommen wurde." { heir with act := .terminate, actDay := date("2026-12-05") },
  heirCase "heir-accepted" "Die Gesellschafter haben den Antrag angenommen." { heir with act := .terminate, accepted := .yes, actDay := date("2026-12-05") },
  heirCase "heir-no-request" "Der Erbe hat keinen Antrag gestellt." { heir with act := .terminate, requestMade := .no, actDay := date("2026-12-05") },
  heirCase "heir-late" "Der Erbe handelt nach Ablauf der Frist." { heir with actDay := date("2027-01-10") },
  heirCase "heir-extended" "Das Recht zur Ausschlagung besteht noch; die Frist ist verlängert." { heir with actDay := date("2027-01-10"), disclaimerEnd := some date("2027-02-15") },
  heirCase "heir-limited" "Der Erbe scheidet innerhalb der Frist aus." { heir with endEventDay := some date("2026-12-01") },
  heirCase "heir-limited-late" "Der Erbe scheidet nach der Frist aus." { heir with endEventDay := some date("2027-03-01") },
  heirCase "heir-clause" "Der Gesellschaftsvertrag schließt die Rechte aus." { heir with clauseExcludes := .yes },
  noticeCase "notice-ordinary" "Kündigung auf unbestimmte Zeit mit sechs Monaten zum Geschäftsjahresende." notice,
  noticeCase "notice-short" "Die Kündigung liegt weniger als sechs Monate vor dem Geschäftsjahresende." { notice with noticeDay := date("2026-07-15") },
  noticeCase "notice-not-year-end" "Die Kündigung wirkt nicht zum Ende des Geschäftsjahres." { notice with effectiveOn := date("2026-10-31") },
  noticeCase "notice-fixed" "Das Gesellschaftsverhältnis ist befristet; ein wichtiger Grund liegt vor." { notice with term := .fixed, importantReason := .yes },
  noticeCase "notice-fixed-breach" "Ein Gesellschafter hat eine wesentliche Pflicht grob fahrlässig verletzt; gekündigt wird sofort." { notice with term := .fixed, importantReason := .yes, breach := .yes, effectiveOn := date("2026-06-15") },
  noticeCase "notice-fixed-no-reason" "Das Gesellschaftsverhältnis ist befristet; es liegt kein wichtiger Grund vor." { notice with term := .fixed },
  noticeCase "notice-adult" "Der Gesellschafter ist volljährig geworden und kündigt rechtzeitig." { notice with adult := .yes },
  noticeCase "notice-adult-late" "Der Volljährige kündigt nach Ablauf der drei Monate." { notice with adult := .yes, noticeDay := date("2026-09-01") },
  noticeCase "notice-adult-authorised" "Der Gesellschafter war nach § 112 BGB ermächtigt." { notice with adult := .yes, authorised112 := .yes },
  noticeCase "notice-untimely" "Die Kündigung geschieht zur Unzeit; der Gesellschaft entsteht ein Schaden." { notice with untimely := .yes, damage := 3000 },
  noticeCase "notice-untimely-reason" "Für die unzeitige Kündigung liegt ein wichtiger Grund vor." { notice with untimely := .yes, importantReason := .yes, damage := 3000 },
  noticeCase "notice-clause" "Der Gesellschaftsvertrag schließt das Kündigungsrecht aus." { notice with clauseExcludes := .yes },
  creditorCase "creditor-notice" "Ein Privatgläubiger kündigt nach erfolgloser Vollstreckung und Pfändung des Anteils." creditorNotice,
  creditorCase "creditor-old-attempt" "Die erfolglose Vollstreckung liegt mehr als sechs Monate vor der Pfändung." { creditorNotice with failedAttemptOn := some date("2025-11-01") },
  creditorCase "creditor-provisional-title" "Der Titel ist nur vorläufig vollstreckbar." { creditorNotice with titleFinal := .no },
  creditorCase "creditor-short-notice" "Die Kündigung liegt weniger als sechs Monate vor dem Geschäftsjahresende." { creditorNotice with noticeDay := date("2026-08-01") },
  creditorCase "creditor-no-attachment" "Der Anteil ist nicht gepfändet." { creditorNotice with attachmentOn := none },
  exclusionCase "exclusion-court" "Die beiden anderen Gesellschafter beantragen die Ausschließung des dritten." exclusion,
  exclusionCase "exclusion-sole" "Nach der Ausschließung verbleibt ein Gesellschafter." { exclusion with partners := [anna, carla], applicants := [anna] },
  exclusionCase "exclusion-not-all-applied" "Nur einer der beiden anderen Gesellschafter beantragt die Ausschließung." { exclusion with applicants := [anna] },
  exclusionCase "exclusion-contract" "Der Gesellschaftsvertrag bestimmt etwas anderes." { exclusion with contractDifferent := .yes },
  exclusionCase "exclusion-no-reason" "Ein wichtiger Grund liegt nicht vor." { exclusion with importantReason := .no, breach := .no },
  settlementCase "settlement-regular" "Der Gesellschafter ist ausgeschieden und verlangt die Abfindung." settlement,
  settlementCase "settlement-overclaim" "Verlangt wird mehr als der Wert des Anteils." { settlement with claimed := 120000 },
  settlementCase "settlement-exclusion" "Der Gesellschafter wurde ausgeschlossen; maßgebend ist der Tag der Klageerhebung." { settlement with byExclusion := true, claimed := 80000 },
  settlementCase "settlement-exclusion-wrong-day" "Bewertet wird zum Tag des Ausscheidens statt zur Klageerhebung." { settlement with byExclusion := true, valuationDay := some date("2026-09-30") },
  settlementCase "settlement-contract" "Der Gesellschaftsvertrag bestimmt etwas anderes." { settlement with contractDifferent := .yes },
  settlementCase "settlement-not-exited" "Der Gesellschafter ist noch nicht ausgeschieden." { settlement with exitedOn := some date("2027-03-01") },
  settlementCase "settlement-security-short" "Die angebotene Sicherheit deckt die nicht fälligen Verbindlichkeiten nicht." { settlement with securityOffered := 10000 },
  settlementCase "settlement-no-undue" "Es gibt keine nicht fälligen Verbindlichkeiten." { settlement with unduedAmount := 0 },
  settlementCase "settlement-no-estimate" "Der Wert lässt sich ohne Schätzung ermitteln." { settlement with needsEstimate := .no },
  shortfallCase "shortfall-regular" "Das Vermögen deckt die Verbindlichkeiten nicht; der Ausgeschiedene hat einen Viertel des Fehlbetrags zu tragen." shortfall,
  shortfallCase "shortfall-overclaim" "Verlangt wird mehr als der Anteil am Fehlbetrag." { shortfall with claimed := 40000 },
  shortfallCase "shortfall-covered" "Das Vermögen deckt die Verbindlichkeiten." { shortfall with assets := 520000 },
  shortfallCase "shortfall-not-exited" "Der Gesellschafter ist noch nicht ausgeschieden." { shortfall with exitedOn := some date("2027-03-01") },
  afterCase "after-titled" "Der Anspruch ist festgestellt und innerhalb von fünf Jahren fällig." after,
  afterCase "after-enforced" "Es ist vollstreckt worden; eine Feststellung liegt nicht vor." { after with titled := .no, enforcement := .yes },
  afterCase "after-too-late" "Die Verbindlichkeit wird erst nach den fünf Jahren fällig." { after with dueDay := date("2031-06-30") },
  afterCase "after-arisen-later" "Die Verbindlichkeit ist erst nach dem Ausscheiden begründet worden." { after with arisenDay := date("2026-06-01") },
  afterCase "after-damages" "Die Pflichtverletzung liegt vor dem Ausscheiden." { after with damages := true, breachDay := some date("2026-01-15") },
  afterCase "after-damages-later" "Die Pflichtverletzung liegt nach dem Ausscheiden." { after with damages := true, breachDay := some date("2026-05-01") },
  afterCase "after-acknowledged" "Der Ausgeschiedene hat den Anspruch schriftlich anerkannt." { after with titled := .no, writtenAck := .yes },
  afterCase "after-no-start" "Der Gläubiger kennt das Ausscheiden nicht und es ist nicht eingetragen." { after with knowledgeDay := none, registeredDay := none }
]

end Examples

def package : Package :=
  ⟨"general-partnership-rules", "Offene Handelsgesellschaft: Entstehung, Vertretung, Haftung, Ausscheiden und Nachhaftung nach §§ 123–137 HGB", Examples.cases⟩

end GermanLegalLean.HGB.GeneralPartnershipRules
