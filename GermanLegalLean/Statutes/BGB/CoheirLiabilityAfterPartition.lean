import GermanLegalLean.Statutes.BGB.EstatePartition
import GermanLegalLean.Statutes.BGB.EstateInventoryAndDefenses

namespace GermanLegalLean.BGB.CoheirLiabilityAfterPartition

open EstateInterimAdministration (Estate)
open InheritanceAcceptance (Observed)
open EstateCommunity (Community Fraction)
open EstateLiabilities (Assertion Claim Party)
open EstateInventoryAndDefenses (DebtScope)
open EstateInventoryAndDefenses.Unrestricted (Liability)
open EstatePartition (Review)
open EstatePartition.CreditorDelay (DualPublication)

private def jointId := "bgb.2058.1.joint-liability-for-common-estate-debts"
private def ownEstateBarId := "bgb.2059.1.1.before-division-private-estate-defense"
private def quotaExceptionId := "bgb.2059.1.2.unrestricted-liability-quota-exception"
private def undividedPoolId := "bgb.2059.2.1.collective-demand-against-undivided-estate"
private def quotaId := "bgb.2060.1.quota-after-partition"
private def excludedId := "bgb.2060.1.1.judicial-exclusion-after-partition"
private def lateId := "bgb.2060.1.2.late-assertion-with-knowledge-registration-and-security-exceptions"
private def insolvencyId := "bgb.2060.1.3.insolvency-completed-by-distribution-or-plan"
private def callId := "bgb.2061.1.1.coheir-public-creditor-notice"
private def publicQuotaId := "bgb.2061.1.2.post-partition-quota-with-registration-and-knowledge-exceptions"
private def channelsId := "bgb.2061.2.1.publication-in-both-publication-outlets"
private def anchorId := "bgb.2061.2.2.last-publication-starts-registration-period"
private def costId := "bgb.2061.2.3.issuing-coheir-bears-notice-costs"
private def administrationJointId := "bgb.2062.1.joint-heirs-only-may-request-administration"
private def administrationAfterId := "bgb.2062.1.administration-barred-after-division"
private def inventoryBenefitId := "bgb.2063.1.1.inventory-benefit-for-other-coheirs"
private def internalBarId := "bgb.2063.2.1.internal-defense-despite-external-unrestricted-liability"

private def totalDebtRefId := "bgb.421.1.common-estate-joint-debt-reference"
private def divisionReserveId := "bgb.2060.1.1.external-reservation-after-division"
private def oldLateId := "bgb.1974.1.1.late-creditor-equivalence"
private def deathOrderId := "bgb.1974.1.2.final-death-determination"
private def protectedDebtRefId := "bgb.1972.1.compulsory-share-legacy-charge"
private def inventoryRefId := "bgb.1993.1.heir-may-file-inventory"
private def publicSupervisionId := "bgb.1975.1.estate-only-liability"
private def unlimitedAdministrationRefId := "bgb.2013.1.1.general-unrestricted-liability-effects"
private def individualAdministrationRefId := "bgb.2013.2.1.individual-creditor-effect-only"

private def branch (id subject outcome : String) (refs : List String) (g : Guard)
    (atTime : Option Tick := none) : Branch String := ⟨id, refs, subject, outcome, g, atTime⟩

private def fact (label : String) (e : Evidence) (refs : List String) : Guard := .fact label e refs

private def unresolved (label : String) (e : Evidence) (refs : List String) : Guard :=
  fact label (if e == .disputed then .disputed else .unknown) refs

private def before (a b : Option Tick) (label : String) (refs : List String) : Guard :=
  match a, b with
  | some a, some b => if a == b then fact (label ++ ". Reihenfolge bei gleicher Zeitmarke offen.") .unknown refs
    else .check s!"{label}, t={a} < t={b}" (a < b)
  | _, _ => fact (label ++ ". Beide rechtlich maßgeblichen Zeitpunkte sind festgestellt.") .unknown refs

private def latest (first second : Option Tick) : Option Tick := do
  let a ← first
  let b ← second
  some (max a b)

def sameEstate (first second : Estate) : Bool :=
  first.estate == second.estate && first.decedent == second.decedent && first.fallAt == second.fallAt

def sameReach : EstateLiabilities.Reach → EstateLiabilities.Reach → Bool
  | .general, .general => true
  | .concerning a .satisfaction, .concerning b .satisfaction => a == b
  | .concerning a .preservedRight, .concerning b .preservedRight => a == b
  | _, _ => false

def sameClaimExtent (a b : Claim) : Bool :=
  a.debt.id == b.debt.id && a.debt.estate == b.debt.estate && a.debt.claimant == b.debt.claimant &&
    a.debt.obligor == b.debt.obligor && a.debt.origin == b.debt.origin && a.extent == b.extent && sameReach a.reach b.reach

/-- Der geprüfte Zustand betrifft die Teilung des gesamten Nachlasses. -/
structure EstateStatus where
  community : Community
  reviewedWholeEstateDivision : Evidence := .unknown
  deriving Repr

def EstateStatus.context (s : EstateStatus) : Estate := s.community.context

def EstateStatus.wholeScope (s : EstateStatus) (refs : List String) : Guard :=
  fact "Geprüfte Teilungsakte erfasst den gesamten Nachlass" (match s.reviewedWholeEstateDivision with
    | .yes => .yes | .disputed => .disputed | _ => .unknown) refs

def EstateStatus.divisionTime (s : EstateStatus) : Option Tick := match s.community.division with
  | .completed e .yes => if e.occurred == .yes then e.time else none
  | _ => none

def EstateStatus.divided (s : EstateStatus) (t : Tick) (refs : List String) : Guard :=
  let c := s.context
  .all [c.contextAt t, s.community.multipleEstablished,
    s.wholeScope refs,
    match s.community.division with
    | .undividedThrough untilTime v =>
        if t ≤ untilTime && v == .yes then
          fact "Der gesamte Nachlass war in dieser Zeit noch ungeteilt" .no refs
        else unresolved "Teilungsstand des gesamten Nachlasses zur Bezugszeit bekannt" v refs
    | .completed completion .yes => if completion.occurred == .yes then
        c.observe completion "Die Auseinandersetzung des gesamten Nachlasses ist vollzogen" t refs
      else unresolved "Vollzug der Auseinandersetzung für den gesamten Nachlass liegt fest" completion.occurred refs
    | .completed _ e => unresolved "Vollständigkeit der vollzogenen Auseinandersetzung für den Nachlass ist geprüft" e refs
    | .unsettled => fact "Vollzug der vollständigen Teilung ist noch ungeklärt" .unknown refs]

def EstateStatus.undividedForAct (s : EstateStatus) (t : Tick) (refs : List String) : Guard :=
  if s.divisionTime == some t then
    .all [s.context.contextAt t, fact "Zeitliche Reihenfolge des geprüften Aktes und des Teilungsvollzugs ist offen" .unknown refs]
  else .all [s.context.contextAt t, s.community.multipleEstablished,
    s.wholeScope refs,
    .deny (s.divided t refs)]

structure Matter where
  estate : EstateStatus
  debt : DebtScope
  legallyIdentifiedAsCoheir : Evidence := .unknown
  commonEstateLiability : Evidence := .unknown
  legalQuota : Option Fraction := none
  legalQuotaVerified : Evidence := .unknown
  debtAmount : Option Nat := none
  debtAmountVerified : Evidence := .unknown
  deriving Repr

def Matter.context (m : Matter) : Estate := m.estate.context

def Matter.base (m : Matter) (t : Tick) (refs : List String) : Guard := .all [
  m.debt.checked t refs, m.context.contextAt t, m.estate.community.multipleEstablished,
  .check "Erbe, Nachlassverbindlichkeit und Teilungsakte gehören zum selben Erbfall und Bewertungszeitpunkt"
    (sameEstate m.context m.debt.context && m.context.asOf == m.debt.context.asOf),
  fact "Geprüfte Person ist im bezeichneten Erbteil Miterbe dieses Nachlasses" m.legallyIdentifiedAsCoheir refs]

def Matter.common (m : Matter) (refs : List String) : Guard := .all [m.base m.context.asOf refs,
  fact "Diese Forderung gehört zu den gemeinschaftlichen Nachlassverbindlichkeiten"
    m.commonEstateLiability refs]

def Matter.afterDivision (m : Matter) (refs : List String) : Guard := .all [
  m.base m.context.asOf refs, m.estate.divided m.context.asOf refs]

def Matter.quotaEvidence (m : Matter) : Guard := .all [
  fact "Geprüfte Erbteilsquote gehört zu derselben Miterbenhaftung und Forderung"
    m.legalQuotaVerified [quotaId, quotaExceptionId],
  match m.legalQuota with
  | some q => .check "Rechtlich zugeordnete Quote des Miterben ist echt und positiv" (0 < q.numerator && q.numerator < q.denominator)
  | none => fact "Konkrete Erbteilsquote ist beziffert" .unknown [quotaId, quotaExceptionId]]

def Matter.proportionalAmount (m : Matter) : Option Fraction := do
  if m.quotaEvidence.established && m.debtAmountVerified == .yes then
    let q ← m.legalQuota
    let a ← m.debtAmount
    let n := a * q.numerator
    let g := max 1 (Nat.gcd n q.denominator)
    some ⟨n / g, q.denominator / g⟩
  else none

def Matter.toCase (m : Matter) (findings : List (Branch String)) (limits : List String := []) : PackageCase :=
  ⟨m.context.id, m.context.description, findings, some m.context.asOf,
    (findings.flatMap (·.guard.premises)).eraseDups, limits⟩

def Matter.generalJointFinding (m : Matter) : Branch String :=
  branch "coheirs-joint-debt-baseline" m.debt.claim.subject
    "Ausgangspunkt ist die Gesamtschuld für eine nur einmal geschuldete Gläubigerleistung. Der durchsetzbare Umfang bestimmt sich zusätzlich nach den erschlossenen Einreden und Beschränkungen."
    [jointId, totalDebtRefId] (m.common [jointId])

namespace BeforeDivision

inductive EnforcementTarget where
  | outsideOwnEstateShare | heirShare | undividedEstateFromAll | unknown | disputed
  deriving BEq, Repr

structure CollectiveDemand where
  claim : String
  extent : String
  claimant : String
  directedAt : List String
  asserted : Observed := {}
  validExactlyAgainstThisCohort : Evidence := .unknown
  deriving Repr

structure Facts where
  matter : Matter
  target : EnforcementTarget
  legalTargetVerified : Evidence := .unknown
  liabilities : Liability
  actualDemand : Option CollectiveDemand := none
  deriving Repr

def Facts.base (f : Facts) (refs : List String) : Guard :=
  let m := f.matter
  .all [m.base m.context.asOf refs, m.estate.undividedForAct m.context.asOf refs]

def Facts.targets (f : Facts) (expected : EnforcementTarget) (refs : List String) : Guard := .all [
  fact "Betroffener Haftungsgegenstand ist für diesen Vollstreckungs- oder Geltendmachungsweg rechtlich bestimmt"
    f.legalTargetVerified refs,
  fact "Geprüfter Haftungsgegenstand entspricht diesem gesetzlichen Weg" (match f.target with
    | .unknown => .unknown | .disputed => .disputed | target => if target == expected then .yes else .no) refs]

def Facts.privateAssets (f : Facts) : Guard := .all [f.base [ownEstateBarId],
  f.targets .outsideOwnEstateShare [ownEstateBarId]]

def Facts.unlimitedForClaim (f : Facts) : Guard := f.liabilities.unrestricted f.matter.debt

def Facts.collectiveRecourse (f : Facts) : Guard :=
  .all [f.base [undividedPoolId], f.matter.common [undividedPoolId]]

def Facts.findings (f : Facts) : List (Branch String) :=
  let m := f.matter
  let subject := m.debt.claim.subject
  let within := subject ++ " – Erbteilsquote"
  let excess := subject ++ " – oberhalb der Erbteilsquote"
  let privateAssets := f.privateAssets
  let unrestricted := f.unlimitedForClaim
  [branch "undivided-estate-private-assets-defense-in-full-scope" subject
    "Bei dieser vor der Teilung erhobenen Forderung darf der Miterbe die Befriedigung aus seinem Vermögen außerhalb des eigenen Nachlassanteils im geprüften ganzen Umfang verweigern."
    [ownEstateBarId] (.all [privateAssets, .deny unrestricted]),
   branch "unrestricted-coheirs-private-assets-defense-barred-within-own-quota" within
    s!"Wegen der gerade für diese Verbindlichkeit unbeschränkten Haftung greift die Einrede aus § 2059 insoweit nicht. Bezifferter Quotenbetrag: {(m.proportionalAmount.map Fraction.describe).getD "offen"}."
    [quotaExceptionId] (.all [privateAssets, unrestricted]),
   branch "coheirs-private-assets-defense-retained-above-own-quota" excess
    "Die Einrede gegenüber Befriedigung aus dem Privatvermögen bleibt für den Teil jenseits der eigenen Erbquote erhalten."
    [ownEstateBarId, quotaExceptionId] privateAssets,
   branch "collective-recourse-to-the-undivided-estate-remains" subject
    "Die Nachlassgläubiger können für diese gemeinschaftliche Forderung Befriedigung aus dem ungeteilten Nachlass von sämtlichen Miterben verlangen."
    [undividedPoolId] f.collectiveRecourse] ++
    f.actualDemand.elim [] (fun a => [branch "actual-collective-demand-against-the-undivided-estate" subject
      "Die Forderung wird im bezeichneten Umfang gegen die gesamte Miterbengemeinschaft aus dem ungeteilten Nachlass geltend gemacht."
      [undividedPoolId] (.all [m.common [undividedPoolId], f.targets .undividedEstateFromAll [undividedPoolId],
        .check "Geltendmachung betrifft denselben Gläubiger, dieselbe Forderung und denselben Umfang"
          (a.claimant == m.debt.claim.debt.claimant && a.claim == m.debt.claim.debt.id && a.extent == m.debt.claim.extent),
        m.context.observe a.asserted "Konkrete Geltendmachung gegenüber den Miterben ist erfolgt" m.context.asOf [undividedPoolId],
        fact "Die tatsächliche Geltendmachung richtete sich im geprüften Umfang rechtlich an die bezeichneten Miterben"
          a.validExactlyAgainstThisCohort [undividedPoolId],
        match a.asserted.time with
        | some atTime => .all [m.estate.undividedForAct atTime [undividedPoolId],
            m.estate.community.allRepresented a.directedAt atTime [undividedPoolId]]
        | none => fact "Teilungsstand und Gruppe beim Geltendmachungsereignis sind bestimmt" .unknown [undividedPoolId]]) a.asserted.time])

def Facts.toCase (f : Facts) : PackageCase := f.matter.toCase (f.matter.generalJointFinding :: f.findings) [
  "Ausgangspunkt ist der konkret ausgewiesene Forderungsausschnitt. Eigener Erbteil, Privatvermögen und Befriedigung aus dem ungeteilten Nachlass gegenüber allen Miterben bleiben getrennt. Für Gegenstände des Privatvermögens sind sonstige Gründe der Befriedigung eigenständig zu prüfen."]

end BeforeDivision

namespace AfterDivision

structure Exclusion where
  proceeding : EstateLiabilities.Summons.Proceeding
  finalExclusion : Observed := {}
  claimant : String
  excludedClaim : String
  excludedExtent : String
  exclusionActuallyIncludesThisScopeUnder2060 : Evidence := .unknown
  objectRights : EstateLiabilities.Summons.InterestRecord := {}
  deriving Repr

def Exclusion.qualifies (s : Exclusion) (m : Matter) : Guard :=
  let refs := [excludedId, divisionReserveId]
  let t := m.context.asOf
  .all [m.afterDivision refs, s.proceeding.actual m.context t,
    .check "Gerichtlicher Ausschluss betrifft diesen Gläubiger und genau den geprüften Ausschnitt"
      (s.claimant == m.debt.claim.debt.claimant && s.excludedClaim == m.debt.claim.debt.id && s.excludedExtent == m.debt.claim.extent),
    m.context.observe s.finalExclusion "Der Ausschluss dieses Gläubigers im gerichtlichen Aufgebotsverfahren ist rechtlich wirksam geworden" t refs,
    before s.proceeding.announced.time s.finalExclusion.time "Das Aufgebot ging dem wirksamen Ausschluss voraus" refs,
    fact "Gerichtliches Aufgebot und effektiver Ausschluss erfassen diesen Anspruch gerade im Sinne des § 2060 Nr. 1"
      s.exclusionActuallyIncludesThisScopeUnder2060 refs,
    .deny (s.objectRights.exempt m.debt.claim)]

def Exclusion.findings (s : Exclusion) (m : Matter) (liability : Liability) : List (Branch String) :=
  let g := s.qualifies m
  let time := latest m.estate.divisionTime s.finalExclusion.time
  let subject := m.debt.claim.subject
  [branch "post-division-quota-by-judicial-creditor-exclusion" subject
    "Nach Teilung ist die Haftung des Miterben wegen des einschlägigen gerichtlichen Ausschlusses auf seine Erbteilsquote begrenzt."
    [quotaId, excludedId] g time,
   branch "judicial-exclusion-quota-includes-protected-estate-claim" subject
    "Für die anteilige Haftung nach der Teilung erfasst der geprüfte Ausschluss auch die konkret bezeichnete Forderung aus § 1972."
    [excludedId, protectedDebtRefId] (.all [g, m.debt.claim.debt.origin.protectedDebt]) time,
   branch "judicial-exclusion-quota-includes-otherwise-unrestricted-coheir" subject
    "Für die anteilige Haftung nach der Teilung wirkt der geprüfte Ausschluss auch gegenüber dem ansonsten unbeschränkt haftenden Miterben."
    [excludedId] (.all [g, liability.unrestricted m.debt]) time]

structure LateCreditor where
  case : EstateLiabilities.Late.Facts
  legallySupports2060ForThisExtent : Evidence := .unknown
  deriving Repr

def LateCreditor.qualifies (f : LateCreditor) (m : Matter) : Guard :=
  let refs := [lateId, oldLateId, deathOrderId]
  let c := m.context
  let t := c.asOf
  let s := f.case.summons
  let claim := m.debt.claim
  .all [m.afterDivision refs,
    .check "Frist- und Kenntnisakte betrifft denselben Erbfall, Bewertungszeitpunkt, Schuldner und Forderungsausschnitt"
      (sameEstate c s.context && s.context.asOf == t && s.heir.heir == m.debt.heir.heir && sameClaimExtent claim s.claim),
    f.case.assertion.qualified claim c m.debt.heir t,
    f.case.elapsedForAssertion t, f.case.noKnowledgeBeforeDeadline t,
    .deny (f.case.registration.applies c s.proceeding claim t),
    .deny (s.interests.exempt claim),
    fact "Der rechtlich geprüfte Anspruchsumfang unterfällt hier dem eigenständigen § 2060 Nr. 2"
      f.legallySupports2060ForThisExtent refs]

def LateCreditor.finding (f : LateCreditor) (m : Matter) : Branch String :=
  branch "post-division-quota-by-late-first-assertion" m.debt.claim.subject
    "Die erste maßgebliche Geltendmachung lag nach Ablauf der §-1974-Zeit. Im geprüften Forderungsausschnitt trägt sie nach Teilung die Quotenhaftung."
    [quotaId, lateId, oldLateId, deathOrderId] (f.qualifies m)
    (latest m.estate.divisionTime f.case.assertion.made.time)

inductive InsolvencyEndKind where
  | distributionOfEstate | insolvencyPlan | otherwise | unknown | disputed
  deriving BEq, Repr

structure Insolvency where
  id : String
  estate : String
  opened : Observed := {}
  properlyOpenedEstateInsolvency : Evidence := .unknown
  finished : Observed := {}
  endKind : InsolvencyEndKind := .unknown
  endLegallyBelongsToThisProceeding : Evidence := .unknown
  deriving Repr

def Insolvency.qualifies (f : Insolvency) (m : Matter) : Guard :=
  let refs := [insolvencyId]
  let c := m.context
  let t := c.asOf
  .all [m.afterDivision refs, .check "Nachlassinsolvenzverfahren gehört zum selben bezeichneten Nachlass"
    (!f.id.isEmpty && f.estate == c.estate),
    c.observe f.opened "Nachlassinsolvenz wurde förmlich eröffnet" t refs,
    fact "Die Eröffnung betrifft gerade dieses Nachlassinsolvenzverfahren"
      f.properlyOpenedEstateInsolvency refs,
    c.observe f.finished "Verfahren ist rechtlich beendet" t refs,
    before f.opened.time f.finished.time "Insolvenzeröffnung ging der Beendigung voraus" refs,
    fact "Die Beendigung ist für genau dieses Verfahren nachgewiesen" f.endLegallyBelongsToThisProceeding refs,
    fact "Verfahren endete durch Verteilung der Masse oder durch Insolvenzplan" (match f.endKind with
      | .distributionOfEstate | .insolvencyPlan => .yes | .otherwise => .no | .unknown => .unknown | .disputed => .disputed) refs]

def Insolvency.finding (f : Insolvency) (m : Matter) : Branch String :=
  branch "post-division-quota-by-completed-estate-insolvency" m.debt.claim.subject
    "Nach Teilung wird anteilig gehaftet, weil die eröffnete Nachlassinsolvenz gesetzlich qualifiziert beendet ist."
    [quotaId, insolvencyId] (f.qualifies m) (latest m.estate.divisionTime f.finished.time)

end AfterDivision

namespace PublicCall

structure Notice where
  id : String
  estate : String
  issuedBy : String
  estateCourt : String
  issued : Observed := {}
  issuingCoheirWasAuthorized : Evidence := .unknown
  legallyTheNoticeForThisEstate : Evidence := .unknown
  publications : DualPublication
  noticeCosts : Option Nat := none
  costsBelongToIssuingNotice : Evidence := .unknown
  deriving Repr

def Notice.scope (n : Notice) (s : EstateStatus) : Guard := .all [
  s.context.contextAt s.context.asOf, s.community.multipleEstablished,
  .check "Aufforderung, herausgebender Miterbe und Nachlassgericht sind diesem Nachlass zugeordnet"
    (!n.id.isEmpty && !n.issuedBy.isEmpty && !n.estateCourt.isEmpty && n.estate == s.context.estate),
  fact "Herausgebender Miterbe war in der geprüften Rolle zur Aufforderung berechtigt"
    n.issuingCoheirWasAuthorized [callId],
  fact "Es handelt sich um die einschlägige Aufforderung an Nachlassgläubiger für diesen Nachlass"
    n.legallyTheNoticeForThisEstate [callId]]

def Notice.issuedByCoheir (n : Notice) (s : EstateStatus) (refs : List String) : Guard :=
  .all [n.scope s, s.context.observe n.issued "Der Miterbe hat die Aufforderung erlassen" s.context.asOf refs,
    match n.issued.time with
    | some t => s.community.memberAt n.issuedBy t refs
    | none => fact "Person des berechtigten Miterben im Zeitpunkt des Erlasses ist geklärt" .unknown refs]

def Notice.bothPublished (n : Notice) (s : EstateStatus) : Guard :=
  let c := s.context
  let d := n.publications
  let refs := [callId, channelsId, anchorId]
  .all [n.issuedByCoheir s refs,
    c.observe d.federalGazette "Einrückung im Bundesanzeiger ist festgestellt" c.asOf refs,
    c.observe d.courtGazette "Einrückung im maßgeblichen Blatt des Nachlassgerichts ist festgestellt" c.asOf refs,
    before n.issued.time d.federalGazette.time "Erlass ging der Einrückung im Bundesanzeiger voraus" refs,
    before n.issued.time d.courtGazette.time "Erlass ging der Einrückung im gerichtlichen Bekanntmachungsblatt voraus" refs,
    fact "Beide Einrückungen veröffentlichen dieselbe Aufforderung" d.publicationsBelongToThisCall refs]

def Notice.boundary (n : Notice) : Option Tick := do
  let t ← n.publications.last
  n.publications.sixMonths.boundary t

def Notice.deadlineChecked (n : Notice) : Guard :=
  match n.publications.last with
  | some start => n.publications.sixMonths.explained start
      "Rechtlich bestimmter Ablauf der Sechsmonatsfrist ab letzter Einrückung" [publicQuotaId, anchorId]
  | none => fact "Letzte Einrückung als Anker der rechtlich bestimmten Anmeldefrist ist bekannt" .unknown [anchorId]

def Notice.findings (n : Notice) (s : EstateStatus) : List (Branch String) :=
  let refs := [callId, channelsId, anchorId]
  [branch "coheir-may-invite-creditors-to-register" n.id
    "Der berechtigte Miterbe kann die Nachlassgläubiger zur Anmeldung binnen sechs Monaten bei ihm oder beim Nachlassgericht öffentlich auffordern."
    [callId] (n.scope s),
   branch "coheir-creditor-call-published-in-both-outlets" n.id
    "Dieselbe nach ihrem Erlass im Bundesanzeiger und im gerichtlichen Bekanntmachungsblatt veröffentlichte Aufforderung ist geprüft."
    refs (n.bothPublished s) n.publications.last,
   branch "last-publication-starts-six-month-creditor-registration-period" n.id
    s!"Die letzte Einrückung ist Fristbeginn. Erste rechtliche Zeitmarke nach dem Fristablauf: {(n.boundary.map toString).getD "offen"}."
    refs (n.bothPublished s) n.publications.last,
   branch "issuing-coheir-bears-public-creditor-notice-costs" n.issuedBy
    s!"Der herausgebende Miterbe trägt die Kosten dieser Aufforderung. Bezifferte Kosten: {(n.noticeCosts.map toString).getD "offen"}."
    [costId] (.all [n.issuedByCoheir s [costId],
      fact "Die konkret betrachteten Kosten sind durch genau diese Aufforderung veranlasst"
        n.costsBelongToIssuingNotice [costId]]) n.issued.time]

inductive Recipient where
  | issuer (person : String)
  | estateCourt (court : String)
  | other
  | unknown
  deriving Repr

structure Registration where
  notice : String
  creditor : String
  claim : String
  extent : String
  recipient : Recipient
  received : Observed := {}
  legallyRegisteredForThisNotice : Evidence := .unknown
  deriving Repr

def Registration.timely (r : Registration) (n : Notice) (m : Matter) (endTime : Tick) : Guard :=
  let refs := [callId, publicQuotaId, anchorId]
  let c := m.context
  .all [.check "Anmeldung bezieht sich auf Aufforderung, Gläubiger und denselben Forderungsausschnitt"
      (r.notice == n.id && r.creditor == m.debt.claim.debt.claimant && r.claim == m.debt.claim.debt.id && r.extent == m.debt.claim.extent),
    match r.recipient with
    | .issuer who => .check "Anmeldung ging dem herausgebenden Miterben zu" (who == n.issuedBy)
    | .estateCourt which => .check "Anmeldung ging dem einschlägigen Nachlassgericht zu" (which == n.estateCourt)
    | .other => .bottom
    | .unknown => fact "Rechtlich einschlägiger Empfänger der Anmeldung ist festgestellt" .unknown refs,
    c.observe r.received "Rechtlich einschlägige Anmeldung wurde empfangen" c.asOf refs,
    fact "Es handelt sich um eine rechtlich wirksame Anmeldung gerade zu dieser öffentlichen Aufforderung"
      r.legallyRegisteredForThisNotice refs,
    match r.received.time with
    | some received => .check "Anmeldung ging vor der ersten Zeitmarke nach Ablauf der Anmeldungsfrist zu" (received < endTime)
    | none => fact "Zeitpunkt des rechtlichen Empfangs der Anmeldung ist festgestellt" .unknown refs]

structure Knowledge where
  creditor : String
  claim : String
  extent : String
  heir : String
  assessedAt : Option Tick := none
  actualKnowledge : Evidence := .unknown
  deriving Repr

def Knowledge.atDivision (k : Knowledge) (m : Matter) : Guard :=
  let step := m.estate.divisionTime
  let refs := [publicQuotaId]
  if k.creditor == m.debt.claim.debt.claimant && k.claim == m.debt.claim.debt.id && k.extent == m.debt.claim.extent &&
      k.heir == m.debt.heir.heir && step.isSome && k.assessedAt == step then
    fact "Der konkret geprüfte Miterbe kannte diese Forderung gerade zum Zeitpunkt der Teilung" k.actualKnowledge refs
  else unresolved "Kenntnis dieses Miterben von dieser Forderung beim tatsächlichen Teilungsvollzug bleibt zu klären"
    k.actualKnowledge refs

structure QuotaFacts where
  notice : Notice
  registrations : Review Registration := {}
  knowledge : Option Knowledge := none
  deriving Repr

def QuotaFacts.knownAtDivision (f : QuotaFacts) (m : Matter) : Guard :=
  f.knowledge.elim (fact "Kenntnis der konkreten Forderung im Zeitpunkt der Teilung ist geprüft" .unknown [publicQuotaId])
    (·.atDivision m)

def QuotaFacts.registered (f : QuotaFacts) (m : Matter) : Guard :=
  match f.notice.boundary with
  | some stop =>
      let auditedTo := min stop m.context.asOf
      let test r := r.timely f.notice m stop
      .all [f.notice.deadlineChecked, if stop ≤ m.context.asOf then f.registrations.someGround test stop
        "Anmeldeakte für diesen Anspruch und beide zulässigen Empfänger bis Fristablauf abgeschlossen" [publicQuotaId]
      else { f.registrations with exhaustive := .unknown, through := some auditedTo }.someGround test auditedTo
        "Solange die Frist läuft, bleibt eine noch rechtzeitige Anmeldung möglich" [publicQuotaId]]
  | none => f.notice.deadlineChecked

def QuotaFacts.qualifies (f : QuotaFacts) (m : Matter) : Guard := .all [
  m.afterDivision [publicQuotaId], f.notice.bothPublished m.estate,
  .deny (f.registered m), .deny (f.knownAtDivision m)]

def QuotaFacts.findings (f : QuotaFacts) (m : Matter) : List (Branch String) :=
  let subject := m.debt.claim.subject
  let g := f.notice.bothPublished m.estate
  f.notice.findings m.estate ++
  [branch "post-division-quota-by-public-creditor-notice" subject
    "Nach Teilung ist die Haftung des Miterben im geprüften Ausschnitt wegen des öffentlichen Aufgebots auf seine Erbteilsquote begrenzt."
    [publicQuotaId] (f.qualifies m) (latest m.estate.divisionTime f.notice.boundary),
   branch "timely-claim-registration-bars-public-notice-quota" subject
    "Diese Forderung wurde rechtzeitig für das öffentliche Aufgebot angemeldet. Die Haftungsbeschränkung aus dieser Aufforderung greift im erfassten Umfang nicht."
    [publicQuotaId] (.all [m.afterDivision [publicQuotaId], g, f.registered m]),
   branch "knowledge-at-division-bars-public-notice-quota" subject
    "Dieser Miterbe kannte die bezeichnete Forderung im Zeitpunkt der Teilung. Die Haftungsbeschränkung aus dieser Aufforderung greift insoweit ihm gegenüber nicht."
    [publicQuotaId] (.all [m.afterDivision [publicQuotaId], g, f.knownAtDivision m]) m.estate.divisionTime]

end PublicCall

structure QuotaReview where
  matter : Matter
  liabilities : Liability
  judicial : Review AfterDivision.Exclusion := {}
  late : Review AfterDivision.LateCreditor := {}
  insolvencies : Review AfterDivision.Insolvency := {}
  publicCalls : Review PublicCall.QuotaFacts := {}
  deriving Repr

def QuotaReview.restricted (f : QuotaReview) : Guard :=
  let m := f.matter
  let t := m.context.asOf
  .all [m.afterDivision [quotaId, publicQuotaId],
    .any [f.judicial.someGround (·.qualifies m) t "Einschlägige gerichtliche Ausschlüsse sind geprüft" [excludedId],
      f.late.someGround (·.qualifies m) t "Einschlägige verspätete Geltendmachung ist geprüft" [lateId],
      f.insolvencies.someGround (·.qualifies m) t "Gesetzlich beendete Nachlassinsolvenz geprüft" [insolvencyId],
      f.publicCalls.someGround (·.qualifies m) t "Wirksame öffentliche Aufforderungen und Ausnahmen untersucht" [publicQuotaId]]]

def QuotaReview.findings (f : QuotaReview) : List (Branch String) :=
  let m := f.matter
  let subject := m.debt.claim.subject
  [m.generalJointFinding,
   branch "post-division-coheir-liability-limited-to-inheritance-quota" subject
    s!"Ein nachgewiesener gesetzlicher Grund beschränkt nach Teilung die Haftung in dieser Rechtsbeziehung auf den der Erbteilsquote entsprechenden Teil. Berechneter Betrag: {(m.proportionalAmount.map Fraction.describe).getD "offen"}."
    [quotaId, publicQuotaId] f.restricted,
   branch "no-proven-division-quota-limit-in-completely-reviewed-routes" subject
    "Für die gemeinschaftliche Schuld bleibt es im Umfang der vollständig geprüften Teilungstatbestände bei der gesamtschuldnerischen Ausgangslage."
    [jointId, quotaId, publicQuotaId] (.all [m.common [jointId], m.afterDivision [quotaId], .deny f.restricted])] ++
  f.judicial.records.flatMap (·.findings m f.liabilities) ++ f.late.records.map (·.finding m) ++
  f.insolvencies.records.map (·.finding m) ++ f.publicCalls.records.flatMap (·.findings m)

def QuotaReview.toCase (f : QuotaReview) : PackageCase := f.matter.toCase f.findings [
  "Jeder Weg der Quotenhaftung wird auf denselben Forderungsausschnitt bezogen. Das gerichtliche Aufgebot und die öffentliche Aufforderung eines Miterben sind getrennt. Sonstige Haftungsgrenzen, dingliche Zugriffsrechte und Innenausgleich brauchen eigene Befunde.",
  "Die Auswertung kennt den Vollzug des gesamten Nachlasses und rechtlich errechnete Fristen. Die öffentlich angekündigte Quote wird bei noch laufender Anmeldungsfrist ohne andere entschiedene Ausnahmen offen gehalten."]

namespace Administration

structure Application where
  estate : EstateStatus
  proceeding : String
  filed : Observed := {}
  applicants : List String
  jointApplicationAtProperCourt : Evidence := .unknown
  otherProceduralEntitlementAsCoheirs : Evidence := .unknown
  ordered : Observed := {}
  sameOrderAndApplicableProcedure : Evidence := .unknown
  deriving Repr

def Application.jointFiled (f : Application) : Guard :=
  let refs := [administrationJointId, administrationAfterId]
  let c := f.estate.context
  .all [c.contextAt c.asOf, .check "Verfahren und Antragsteller sind eindeutig bezeichnet"
      (!f.proceeding.isEmpty && !f.applicants.isEmpty && f.applicants.eraseDups.length == f.applicants.length),
    c.observe f.filed "Gemeinsamer Antrag auf Anordnung der Nachlassverwaltung wurde beim Gericht gestellt" c.asOf refs,
    fact "Antrag ist dem zuständigen Gericht und dem bezeichneten Nachlass zugeordnet"
      f.jointApplicationAtProperCourt refs,
    fact "Weitere Antragsberechtigungen im bezeichneten Verfahren, einschließlich etwa einschlägiger §-2013-Grenzen, sind geprüft"
      f.otherProceduralEntitlementAsCoheirs (refs ++ [unlimitedAdministrationRefId, individualAdministrationRefId]),
    match f.filed.time with
    | some atTime => .all [f.estate.undividedForAct atTime refs, f.estate.community.allRepresented f.applicants atTime refs]
    | none => fact "Teilungslage und vollständig erfasste Antragsteller bei Einreichung sind festgestellt" .unknown refs]

def Application.actualOrderAllowedByPartitionState (f : Application) : Guard :=
  let c := f.estate.context
  let refs := [administrationJointId, administrationAfterId]
  .all [f.jointFiled, c.observe f.ordered "Für diesen Nachlass ist die Anordnung der Nachlassverwaltung beobachtet"
      c.asOf refs,
    before f.filed.time f.ordered.time "Gemeinschaftliche Einreichung ging der Anordnung voraus" refs,
    fact "Anordnung betrifft denselben Antrag und gerade die Nachlassverwaltung" f.sameOrderAndApplicableProcedure refs,
    match f.ordered.time with
    | some atTime => f.estate.undividedForAct atTime refs
    | none => fact "Teilungsstand im Zeitpunkt der Anordnung ist geklärt" .unknown refs]

def Application.findings (f : Application) : List (Branch String) :=
  let c := f.estate.context
  [branch "coheirs-submitted-joint-estate-administration-application" f.proceeding
    "Die gemeinschaftliche Einreichung zur Nachlassverwaltung erfüllt die erfassten Anforderungen des Teilungsstands und der gemeinsamen Antragstellung."
    [administrationJointId] f.jointFiled f.filed.time,
   branch "estate-administration-cannot-be-ordered-after-complete-division" c.estate
    "Nach dem vollständigen Teilungsvollzug ist die Anordnung einer Nachlassverwaltung ausgeschlossen."
    [administrationAfterId] (f.estate.divided c.asOf [administrationAfterId]) f.estate.divisionTime,
   branch "observed-estate-administration-order-clears-partition-constraints" f.proceeding
    "Die bezeichnete Anordnung erfolgt im geprüften Antragsweg vor Teilung. Die Voraussetzungen des § 2062 sind im bezeichneten Umfang erfüllt."
    [administrationJointId, administrationAfterId, publicSupervisionId] f.actualOrderAllowedByPartitionState f.ordered.time]

end Administration

namespace InventoryBenefit

structure Facts where
  matter : Matter
  inventory : EstateInventoryAndDefenses.InventoryEffect.Record
  relevantForOtherCoheirsInThisEstate : Evidence := .unknown
  liabilities : Liability
  deriving Repr

def Facts.otherCoheirInventoryEstablished (f : Facts) : Guard :=
  let m := f.matter
  let c := m.context
  let source := f.inventory.qualifiedInventory.timeline.matter
  let refs := [inventoryBenefitId, inventoryRefId]
  .all [m.base c.asOf refs,
    .check "Inventar eines anderen Miterben betrifft denselben Erblasser, Erbfall und Nachlass"
      (sameEstate c source.context && c.asOf == source.context.asOf && source.heir.heir != m.debt.heir.heir &&
        !source.share.isEmpty && source.share != m.debt.share),
    source.heir.qualified c refs,
    fact "Inventar des anderen rechtlich bezeichneten Miterben kommt für diesen gemeinsamen Nachlass in Betracht"
      f.relevantForOtherCoheirsInThisEstate refs,
    f.inventory.erectedBy c.asOf]

def Facts.findings (f : Facts) : List (Branch String) :=
  let subject := f.matter.debt.share
  let unlimited := f.liabilities.unrestricted f.matter.debt
  let erected := f.otherCoheirInventoryEstablished
  [branch "inventory-erected-by-one-coheir-benefits-other-coheir" subject
    "Das tatsächlich errichtete Inventar des anderen Miterben kommt diesem Miterben für die geprüfte Haftung zugute."
    [inventoryBenefitId, inventoryRefId] (.all [erected, .deny unlimited]),
   branch "unrestricted-liability-excludes-borrowing-coheirs-inventory-benefit" f.matter.debt.claim.subject
    "Soweit der bezeichnete Miterbe unbeschränkt haftet, kommt ihm die Inventarerrichtung durch einen anderen Miterben in diesem Umfang nicht zugute."
    [inventoryBenefitId] (.all [erected, unlimited])]

inductive Demandant where
  | sameEstateCoheir (roleAndConnection : Evidence)
  | outsideCreditor
  | unclear
  deriving Repr

structure InternalClaim where
  matter : Matter
  identifyingInternalClaim : String
  counterparty : String
  opposingRole : Demandant := .unclear
  internalMatterMatchesEstateLiability : Evidence := .unknown
  internalDefenceAlreadyEstablished : Evidence := .unknown
  externalLiability : Liability
  deriving Repr

def InternalClaim.access (f : InternalClaim) : Guard :=
  let m := f.matter
  let t := m.context.asOf
  let refs := [internalBarId]
  .all [m.base t refs,
    .check "Bezeichneter Innenanspruch betrifft einen anderen Miterben und den ausgewählten Nachlass"
      (!f.identifyingInternalClaim.isEmpty && !f.counterparty.isEmpty && f.counterparty != m.debt.heir.heir),
    match f.opposingRole with
    | .sameEstateCoheir e => fact "Anspruchsteller handelt in diesem Innenverhältnis tatsächlich als anderer Miterbe desselben Nachlasses" e refs
    | .outsideCreditor => .bottom
    | .unclear => fact "Rechtsrolle des Anspruchstellers und Innenbezug sind bestimmt" .unknown refs,
    fact "Ausgewählter Innenanspruch und seine Teilbeträge entsprechen dieser Nachlassverbindlichkeit"
      f.internalMatterMatchesEstateLiability refs,
    fact "Im Innenverhältnis besteht eine rechtlich geprüfte Haftungsbeschränkung für diesen Anspruch"
      f.internalDefenceAlreadyEstablished refs]

def InternalClaim.findings (f : InternalClaim) : List (Branch String) :=
  [branch "coheir-may-invoke-independently-established-internal-defense" f.identifyingInternalClaim
    "Der Miterbe kann sich gegenüber dem anderen Miterben auf die rechtlich geprüfte Haftungsbeschränkung in diesem Innenverhältnis berufen."
    [internalBarId] f.access,
   branch "unrestricted-external-liability-does-not-bar-coheirs-internal-defense" f.identifyingInternalClaim
    "Die belegte unbeschränkte Außenhaftung schließt die Haftungsbeschränkung für diesen Innenanspruch zwischen Miterben nicht aus."
    [internalBarId] (.all [f.access, f.externalLiability.unrestricted f.matter.debt])]

end InventoryBenefit

namespace Examples

private def estate (id description : String) (asOf : Tick := 340)
    (division : EstateCommunity.Partition := .completed (.at 220) .yes) : EstateStatus := {
  community := {
    context := ⟨id, description, "Erblasser E", "Nachlass E", 100, asOf, .yes, .yes⟩
    members := [⟨"Anna", .yes, 100, 400, .yes, .no, some ⟨1, 2⟩, .yes⟩,
      ⟨"Bela", .yes, 100, 400, .yes, .no, some ⟨1, 3⟩, .yes⟩,
      ⟨"Caro", .yes, 100, 400, .yes, .no, some ⟨1, 6⟩, .yes⟩]
    rosterCompleteForFall := .yes
    rosterCompleteForCheckedWindow := .yes
    division }
  reviewedWholeEstateDivision := .yes }

private def matter (s : EstateStatus) : Matter := {
  estate := s,
  debt := ⟨s.context, ⟨"Anna", .yes⟩, ⟨⟨"Forderung Q", "Nachlass E", "Anna", "Gläubiger G", .decedent, .yes⟩,
    "voller Forderungsausschnitt", .general, .yes⟩, "Erbteil Anna"⟩,
  legallyIdentifiedAsCoheir := .yes, commonEstateLiability := .yes,
  legalQuota := some ⟨1, 2⟩, legalQuotaVerified := .yes, debtAmount := some 180, debtAmountVerified := .yes }

private def limited : Liability := ⟨.noGeneral .yes, .established .no⟩
private def oneCreditorUnlimited : Liability := ⟨.noGeneral .yes, .established .yes⟩
private def generalUnlimited : Liability := ⟨.established (.otherEstablished "Belegter Inventarhaftungsgrund" (.at 140) .yes), .established .no⟩
private def unsecured : EstateLiabilities.Summons.InterestRecord := ⟨[], .yes⟩

private def closed (items : List α := []) : Review α := ⟨items, some 400, .yes⟩

private def prior (id description : String) (l : Liability) (target : BeforeDivision.EnforcementTarget := .outsideOwnEstateShare) : BeforeDivision.Facts := {
  matter := matter (estate id description 190), target, legalTargetVerified := .yes, liabilities := l }

private def priorLimited := prior "E2059-undivided-limited-heir-private-assets-defense"
  "Bei ungeteiltem Nachlass verlangt G Zahlung aus Annas Privatvermögen. Individuelle und allgemeine unbeschränkte Haftung sind positiv ausgeschlossen." limited
private def priorUnlimited := prior "E2059-individual-unrestricted-liability-creates-quota-exception"
  "Anna haftet allein gegenüber G für diese Forderung unbeschränkt. Ihr Erbteil beträgt eine Hälfte. Zugang zum Eigenvermögen ist im Quotenbereich getrennt zu prüfen." oneCreditorUnlimited
private def priorUnknown := prior "E2059-unrestricted-status-open-independent-excess-defense"
  "Der Stand unbeschränkter Haftung gegenüber G ist offen. Der Anspruchsausschnitt jenseits der Erbteilsquote bleibt ein eigener Befund."
  ⟨.unsettled, .established .unknown⟩
private def shareAssetOnly := prior "E2059-no-private-asset-defense-against-demand-on-inherited-share"
  "Die Befriedigung wird nur aus Annas Erbteil verlangt. Der Schutz ihres eigenen Vermögens ist hierfür nicht der einschlägige Weg." limited .heirShare
private def allCoheirs : BeforeDivision.Facts := { prior "E2059-collective-enforcement-from-undivided-estate-remains"
    "G verlangt im bezeichneten Umfang von Anna, Bela und Caro Befriedigung aus dem ungeteilten Nachlass." oneCreditorUnlimited .undividedEstateFromAll with
  actualDemand := some ⟨"Forderung Q", "voller Forderungsausschnitt", "Gläubiger G", ["Anna", "Bela", "Caro"], .at 180, .yes⟩ }
private def incompleteCollectiveDemand : BeforeDivision.Facts := { prior "E2059-enforcement-from-estate-omits-one-coheir"
    "Die Nachlassforderung ist gemeinschaftlich, das tatsächliche Verlangen gegen den ungeteilten Nachlass lässt Caro aus." limited .undividedEstateFromAll with
  actualDemand := some ⟨"Forderung Q", "voller Forderungsausschnitt", "Gläubiger G", ["Anna", "Bela"], .at 180, .yes⟩ }

private def after (id description : String) (asOf : Tick := 340) : QuotaReview := {
  matter := matter (estate id description asOf), liabilities := limited,
  judicial := closed [], late := closed [], insolvencies := closed [], publicCalls := closed [] }
private def generalBaseline := after "E2058-no-specified-quota-exception-in-completed-review"
  "Gemeinschaftliche Nachlassverbindlichkeit und vollständige Teilung stehen fest. Die Prüfung aller erfassten Tatbestände ergibt keine Quotenbeschränkung."
private def missingReasons : QuotaReview := { after "E2060-incomplete-docket-does-not-prove-ordinary-enforcement"
    "Der Nachlass ist geteilt. Ob ein ausschließendes gerichtliches Verfahren vorlag, ist noch nicht geprüft." with judicial := {} }

private def proceeding : EstateLiabilities.Summons.Proceeding := ⟨"Gerichtliches Aufgebot P", "Nachlass E", .at 130, .yes⟩
private def excluded : AfterDivision.Exclusion := ⟨proceeding, .at 194, "Gläubiger G", "Forderung Q", "voller Forderungsausschnitt", .yes, unsecured⟩
private def onlyPartial : QuotaReview := {
  generalBaseline with
  matter := matter (estate "E2060-partial-distribution-leaves-full-division-open"
    "Ausschluss im gerichtlichen Aufgebot und Teilauseinandersetzung bei t=220 sind belegt. Ein vollständiger Vollzug des ganzen Nachlasses bleibt offen."
    340 (.completed (.at 220) .no)),
  judicial := closed [excluded] }
private def judicialCase := { after "E2060-judicial-exclusion-actually-covers-claim"
    "Das gerichtliche Aufgebot schloss G für genau diese Forderung bei t=194 aus. Der Nachlass wurde bei t=220 geteilt." with
  judicial := closed [excluded] }
private def wrongExclusion := { after "E2060-exclusion-of-other-scope-does-not-reduce-liability"
    "Der geprüfte Ausschluss betrifft ausdrücklich nur einen anderen Ausschnitt der Forderung. Weitere Verfahren sind vollständig geprüft." with
  judicial := closed [{ excluded with excludedExtent := "anderer Forderungsausschnitt" }] }
private def legacyAndUnlimited : QuotaReview :=
  let base := after "E2060-judicial-exclusion-reaches-legacy-and-unrestricted-coheir"
    "Im gerichtlichen Verfahren ist gerade der §-2060-Ausschluss des Vermächtnisnehmers belegt. Anna haftet ihm ansonsten unbeschränkt."
  let m := base.matter
  let d := m.debt
  let debt := { d.claim.debt with origin := .heirAsSuch .legacy }
  let claim := { d.claim with debt }
  { base with
    matter := { m with debt := { d with claim } },
    liabilities := oneCreditorUnlimited, judicial := closed [excluded] }

private def lateFacts (m : Matter) : AfterDivision.LateCreditor := {
  case := {
    summons := ⟨m.context, m.debt.heir, m.debt.claim, proceeding, unsecured, none⟩,
    assertion := ⟨"Gläubiger G", "Forderung Q", "Anna", "voller Forderungsausschnitt", .at 300, .yes⟩,
    anchor := .ordinaryDeath .yes, clock := ⟨some 100, some 280, .yes⟩,
    knowledge := .noneThrough 280 .yes, registration := .noneThrough 340 .yes },
  legallySupports2060ForThisExtent := .yes }
private def withLate (id description : String) (change : AfterDivision.LateCreditor → AfterDivision.LateCreditor) : QuotaReview :=
  let base := after id description
  { base with late := closed [change (lateFacts base.matter)] }
private def lateNormal := withLate "E2060-late-first-claim-assertion-activates-quota"
  "Die erste maßgebliche Geltendmachung bei t=300 folgt der rechtlich bestimmten Fünfjahreszeit t=280. Kenntnis und gerichtliche Anmeldung fehlen nach geprüfter Akte." id
private def earlyKnowledge := withLate "E2060-known-claim-before-five-years-excludes-lateness-route"
  "Anna kannte genau diesen Anspruch schon bei t=279 vor Ablauf der Fünfjahreszeit." fun p =>
  { p with case := { p.case with knowledge := .first 279 .yes } }
private def exactlyAtLimit := withLate "E2060-assertion-at-boundary-is-not-later"
  "G macht die Forderung genau an der rechtlich berechneten Ablaufmarke t=280 erstmals geltend." fun p =>
  { p with case := { p.case with assertion := { p.case.assertion with made := .at 280 } } }
private def olderDocket := withLate "E2060-valid-judicial-registration-bars-lateness-route"
  "Die konkret geprüfte Forderung wurde im gerichtlichen Aufgebotsverfahren wirksam angemeldet." fun p =>
  { p with case := { p.case with registration := .registered proceeding.id "Forderung Q" (.at 153) .yes } }
private def finalDeathBound := withLate "E2060-final-death-order-governs-start-of-five-years"
  "Der Rechtskraftbeschluss im passenden Verschollenheitsverfahren datiert auf t=140. Die errechnete Grenze liegt bei t=310, die Geltendmachung schon bei t=300." fun p =>
  let order : EstateLiabilities.Late.DeathOrder := ⟨"Nachlass E", "Erblasser E", "Verfahren Tod", .at 140, .yes⟩
  { p with case := { p.case with anchor := .determinationOfTimeOfDeath order, clock := ⟨some 140, some 310, .yes⟩ } }
private def protectedAsset : QuotaReview := Id.run do
  let base := after "E2060-secured-satisfaction-preserved-for-specified-asset"
    "G weist ein Pfandrecht an der Maschine im ausdrücklich geprüften Befriedigungsumfang nach. Die Geltendmachung erfolgt sonst nach Fristablauf."
  let m := base.matter
  let namedClaim : Claim := { m.debt.claim with reach := .concerning "Maschine" .satisfaction }
  let q := { m with debt := { m.debt with claim := namedClaim } }
  let late := lateFacts q
  let case := { late.case with summons := { late.case.summons with
      interests := ⟨[⟨"Forderung Q", "Gläubiger G", "Maschine", .pledge, .yes⟩], .yes⟩ } }
  pure { base with matter := q, late := closed [{ late with case }] }

private def insolvency : AfterDivision.Insolvency := ⟨"InsO E", "Nachlass E", .at 158, .yes, .at 244, .distributionOfEstate, .yes⟩
private def withInsolvency (id description : String) (i : AfterDivision.Insolvency) (asOf : Tick := 340) : QuotaReview :=
  { after id description asOf with insolvencies := closed [i] }
private def fullDistribution := withInsolvency "E2060-insolvency-ended-by-distribution-after-division"
  "Nachlass ist ab t=220 geteilt. Die ordnungsgemäß eröffnete Nachlassinsolvenz endet durch Verteilung der Masse bei t=244." insolvency
private def insolvencyPlan := withInsolvency "E2060-insolvency-ended-by-plan"
  "Die Nachlassinsolvenz ist durch einen auf dasselbe Verfahren bezogenen Insolvenzplan abgeschlossen."
  { insolvency with endKind := .insolvencyPlan }
private def insolvencyOtherwise := withInsolvency "E2060-other-form-of-insolvency-termination-does-not-reduce-quota"
  "Die Nachlassinsolvenz endet in anderer Form. Verteilung oder Insolvenzplan stehen ausdrücklich nicht fest."
  { insolvency with endKind := .otherwise }
private def insolvencyStillOpen := withInsolvency "E2060-opening-alone-does-not-create-post-division-quota"
  "Die Nachlassinsolvenz ist eröffnet. Im Bewertungszeitpunkt t=230 ist keine einschlägige Beendigung eingetreten." insolvency 230

private def notice : PublicCall.Notice := {
  id := "Öffentliche Aufforderung A", estate := "Nachlass E", issuedBy := "Bela", estateCourt := "Nachlassgericht Z",
  issued := .at 138, issuingCoheirWasAuthorized := .yes, legallyTheNoticeForThisEstate := .yes,
  publications := ⟨.at 153, .at 161, .yes, ⟨some 161, some 285, .yes⟩⟩,
  noticeCosts := some 19, costsBelongToIssuingNotice := .yes }
private def knowledge (e : Evidence) (t : Tick := 220) (who : String := "Anna") : PublicCall.Knowledge :=
  ⟨"Gläubiger G", "Forderung Q", "voller Forderungsausschnitt", who, some t, e⟩
private def registration (r : PublicCall.Recipient) (t : Tick) : PublicCall.Registration :=
  ⟨notice.id, "Gläubiger G", "Forderung Q", "voller Forderungsausschnitt", r, .at t, .yes⟩
private def call : PublicCall.QuotaFacts := ⟨notice, closed [], some (knowledge .no)⟩
private def withCall (id description : String) (a : PublicCall.QuotaFacts) (asOf : Tick := 340) : QuotaReview :=
  { after id description asOf with publicCalls := closed [a] }
private def publicLimit := withCall "E2061-verified-public-call-no-registration-no-knowledge"
  "Bela veröffentlicht dieselbe Aufforderung in den beiden vorgeschriebenen Publikationsorganen. Anna kennt Q bei Teilung nicht. Die Anmeldeakte ist vollständig." call
private def afterDivisionNotice := withCall "E2061-qualifying-public-notice-issued-after-estate-division"
  "Die Teilung ist bei t=220 vollzogen. Die rechtlich qualifizierte Aufforderung folgt bei t=236, letzte Einrückung t=252. Zum Bewertungszeitpunkt ist die Anmeldefrist abgelaufen."
  { call with notice := { notice with issued := .at 236, publications := ⟨.at 243, .at 252, .yes, ⟨some 252, some 315, .yes⟩⟩ } }
private def registeredToIssuer := withCall "E2061-registration-with-issuing-coheir-prevents-quota"
  "G meldet gerade Q rechtzeitig gegenüber dem herausgebenden Miterben Bela an."
  { call with registrations := closed [registration (.issuer "Bela") 269] }
private def registeredToCourt := withCall "E2061-registration-at-estate-court-prevents-quota"
  "Die rechtlich wirksame Anmeldung von Q geht noch vor dem Fristende beim zuständigen Nachlassgericht ein."
  { call with registrations := closed [registration (.estateCourt "Nachlassgericht Z") 284] }
private def registrationLate := withCall "E2061-first-registration-at-expired-boundary-does-not-bar-quota"
  "Die einzige rechtlich zugeordnete Anmeldung geht dem Nachlassgericht bei t=285 zu, der ersten Zeitmarke nach Fristablauf."
  { call with registrations := closed [registration (.estateCourt "Nachlassgericht Z") 285] }
private def wrongRecipient := withCall "E2061-notice-to-other-coheir-does-not-bar-quota"
  "Die vollständige Akte belegt nur eine Nachricht an Caro. Herausgebender Miterbe ist Bela."
  { call with registrations := closed [registration (.issuer "Caro") 272] }
private def knewThen := withCall "E2061-knowledge-right-at-division-prevents-quota"
  "Annas Kenntnis gerade bei Teilung t=220 ist positiv belegt."
  { call with knowledge := some (knowledge .yes) }
private def newKnowledge := withCall "E2061-knowledge-only-assessed-later-leaves-division-open"
  "Kenntnis ist bei t=290 festgestellt. Ob Anna den Anspruch schon bei Vollzug t=220 kannte, bleibt offen."
  { call with knowledge := some (knowledge .yes 290) }
private def anotherKnow := withCall "E2061-other-coheirs-knowledge-cannot-decide-this-heirs-quota"
  "Nur eine Kenntnisfeststellung für Caro liegt vor. Sie beantwortet nicht den Kenntnisstand Annas."
  { call with knowledge := some (knowledge .yes 220 "Caro") }
private def openNoticeWindow := withCall "E2061-division-before-open-registration-window-ends"
  "Der Nachlass ist bereits geteilt. Bis t=260 ist keine Anmeldung bekannt. Das Anmeldefenster läuft noch bis zur rechtlichen Grenze t=285."
  call 260
private def missingFederalGazette := withCall "E2061-missing-second-outlet-keeps-limitation-open"
  "Für die Aufforderung steht nur die Veröffentlichung im gerichtlichen Bekanntmachungsblatt fest."
  { call with notice := { notice with publications := { notice.publications with federalGazette := {} } } }
private def missingCalendar := withCall "E2061-published-notice-and-start-known-even-when-deadline-open"
  "Dieselbe Aufforderung ist zweimal veröffentlicht. Der letzte Veröffentlichungstermin ist belegt, der rechtlich bestimmte Fristablauf noch unbekannt."
  { call with notice := { notice with publications := { notice.publications with sixMonths := {} } } }
private def prematurePublication := withCall "E2061-first-publication-precedes-issuance"
  "Der datierte Eintrag im Bundesanzeiger liegt vor Erlass der Aufforderung. Die zweite Veröffentlichung liegt danach."
  { call with notice := { notice with publications := { notice.publications with federalGazette := .at 137 } } }

private def requestAdmin (id description : String) (filed ordered : Tick) (who : List String) : Administration.Application := {
  estate := estate id description, proceeding := "Verwaltungsverfahren A", filed := .at filed, applicants := who,
  jointApplicationAtProperCourt := .yes, otherProceduralEntitlementAsCoheirs := .yes,
  ordered := .at ordered, sameOrderAndApplicableProcedure := .yes }
private def jointBefore := requestAdmin "E2062-joint-application-and-order-both-before-division"
  "Alle drei Miterben beantragen die Nachlassverwaltung bei t=166. Die rechtlich zugehörige Anordnung tritt bei t=201 ein." 166 201 ["Anna", "Bela", "Caro"]
private def singleBefore := requestAdmin "E2062-one-coheir-alone-cannot-request-admin"
  "Der Antrag ist rechtzeitig eingegangen, stammt aber nur von Anna." 166 201 ["Anna"]
private def afterRequest := requestAdmin "E2062-division-between-joint-request-and-order"
  "Gemeinschaftlicher Antrag bei t=166, vollständige Teilung bei t=220, gerichtliche Anordnung erst bei t=229." 166 229 ["Anna", "Bela", "Caro"]
private def tooLate := requestAdmin "E2062-request-expressly-after-completed-division"
  "Die Teilung ist vollzogen. Der gemeinsame Antrag auf Nachlassverwaltung wurde erst anschließend gestellt." 228 240 ["Anna", "Bela", "Caro"]

private def inventoryCourt : EstateInterimAdministration.ProbateCourt := ⟨"Nachlassgericht Z", .yes⟩
private def book : EstateInventory.Inventory.Book := ⟨"Inventar B", "Nachlass E", "Erbteil Bela", 100,
  [⟨"Forderung Q", .liability, .yes, .no, .no, .yes⟩], .yes, .yes⟩
private def filing : EstateInventory.Filing := ⟨"Inventareinreichung", "Nachlass E", "Erbteil Bela",
  "Nachlassgericht Z", "Bela", book.id, .at 154, .yes⟩
private def direct : EstateInventory.Inventory.DirectFiling :=
  ⟨filing, ⟨"Notar N", book.id, .notary, .at 149, .yes⟩⟩

private def inventoryRecord (c : Estate) (form : Option EstateInventory.Inventory.DirectFiling := some direct) :
    EstateInventoryAndDefenses.InventoryEffect.Record := {
  qualifiedInventory := {
    timeline := {
      matter := ⟨c, ⟨"Bela", .yes⟩, inventoryCourt, "Erbteil Bela", .heir, .yes⟩,
      request := {
        filed := { filing with id := "Offener Fristantrag", party := "Gläubiger G", object := "Forderung Q", received := {} },
        creditor := "Gläubiger G", allegedClaim := "Forderung Q" },
      decision := {
        id := "Offene Fristentscheidung", request := "Offener Fristantrag",
        estate := c.estate, share := "Erbteil Bela", debtor := "Bela", court := inventoryCourt.id },
      acceptance := .unknown },
    book, direct := form, restorationHistoryClosed := .yes, docketCompleteThroughDeadline := .yes },
  fileHistoryClosed := .yes, noDeadlineAppliesAtFiling := .yes, noSpecialCommunity := .yes }

private def inventoryBenefit (id description : String) (l : Liability) : InventoryBenefit.Facts :=
  let m := matter (estate id description)
  ⟨m, inventoryRecord m.context, .yes, l⟩
private def benefits := inventoryBenefit "E2063-completed-inventory-by-coheir-benefits-other-coheir"
  "Bela hat das qualifiziert aufgenommene Inventar beim Nachlassgericht eingereicht. Anna ist gegenüber G nicht unbeschränkt haftbar." limited
private def blockedBenefit := inventoryBenefit "E2063-unrestricted-heir-loses-inventory-benefit-in-scope"
  "Bela hat das Inventar errichtet. Anna haftet G in diesem Umfang bereits unbeschränkt." generalUnlimited
private def mereApplication : InventoryBenefit.Facts :=
  let base := inventoryBenefit "E2063-request-for-official-inventory-is-not-erection"
    "Bela hat lediglich amtliche Aufnahme beantragt. Eine wirksame Errichtung wurde nach abgeschlossener Gerichtsakte nicht nachgewiesen." limited
  let record := inventoryRecord base.matter.context none
  let application := { filing with id := "Antrag auf amtliche Aufnahme" }
  let review := { record.qualifiedInventory with official := some { application } }
  { base with inventory := { record with qualifiedInventory := review } }

private def internal : InventoryBenefit.InternalClaim := {
  matter := matter (estate "E2063-internal-defense-survives-unrestricted-external-liability"
    "Anna haftet G außen unbeschränkt. Gegen Bela ist für einen konkret zugeordneten Innenregress eine eigene Haftungsbeschränkung belegt."),
  identifyingInternalClaim := "Regress für Forderung Q", counterparty := "Bela", opposingRole := .sameEstateCoheir .yes,
  internalMatterMatchesEstateLiability := .yes, internalDefenceAlreadyEstablished := .yes, externalLiability := oneCreditorUnlimited }
private def external : InventoryBenefit.InternalClaim := { internal with
  matter := matter (estate "E2063-same-person-in-outside-role-no-internal-defense"
    "Dieselbe Person Bela macht einen Anspruch in der Rolle eines Außenstehenden geltend. Der für das Innenverhältnis geprüfte Befund wird nicht übertragen."),
  opposingRole := .outsideCreditor }
private def noInternalDefence : InventoryBenefit.InternalClaim := { internal with
  matter := matter (estate "E2063-internal-defense-must-exist-independently"
    "Innenverhältnis und unbeschränkte Außenhaftung sind festgestellt. Eine eigene Haftungsbeschränkung im Innenverhältnis bleibt offen."),
  internalDefenceAlreadyEstablished := .unknown }

def cases : List PackageCase :=
  [priorLimited, priorUnlimited, priorUnknown, shareAssetOnly, allCoheirs, incompleteCollectiveDemand].map BeforeDivision.Facts.toCase ++
  [generalBaseline, onlyPartial, missingReasons, judicialCase, wrongExclusion, legacyAndUnlimited,
    lateNormal, earlyKnowledge, exactlyAtLimit, olderDocket, finalDeathBound, protectedAsset,
    fullDistribution, insolvencyPlan, insolvencyOtherwise, insolvencyStillOpen,
    publicLimit, afterDivisionNotice, registeredToIssuer, registeredToCourt, registrationLate,
    wrongRecipient, knewThen, newKnowledge, anotherKnow, openNoticeWindow, missingFederalGazette, missingCalendar,
    prematurePublication].map QuotaReview.toCase ++
  [jointBefore, singleBefore, afterRequest, tooLate].map (fun f =>
    ⟨f.estate.context.id, f.estate.context.description, f.findings, some f.estate.context.asOf,
      (f.findings.flatMap (·.guard.premises)).eraseDups, []⟩) ++
  [benefits, blockedBenefit, mereApplication].map (fun f => f.matter.toCase f.findings []) ++
  [internal, external, noInternalDefence].map (fun f => f.matter.toCase f.findings [])

end Examples

private def supports (rules : List (Branch String)) (id : String) : Bool :=
  rules.any (fun b => b.id == id && b.guard.established)
private def refutes (rules : List (Branch String)) (id : String) : Bool :=
  rules.any (fun b => b.id == id && b.guard.established false)
private def openBy (rules : List (Branch String)) (id : String) : Bool :=
  rules.any (fun b => b.id == id && !b.guard.established && !b.guard.established false)
private def atTime (rules : List (Branch String)) (id : String) (t : Tick) : Bool :=
  rules.any (fun b => b.id == id && b.guard.established && b.eventAt == some t)

open Examples in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem jointDebtAndPriorDivisionProtectionChecked :
    supports priorLimited.toCase.findings "coheirs-joint-debt-baseline" = true ∧
    supports priorLimited.findings "undivided-estate-private-assets-defense-in-full-scope" = true ∧
    refutes priorUnlimited.findings "undivided-estate-private-assets-defense-in-full-scope" = true ∧
    supports priorUnlimited.findings "unrestricted-coheirs-private-assets-defense-barred-within-own-quota" = true ∧
    supports priorUnlimited.findings "coheirs-private-assets-defense-retained-above-own-quota" = true ∧
    priorUnlimited.matter.proportionalAmount = some ⟨90, 1⟩ ∧
    openBy priorUnknown.findings "undivided-estate-private-assets-defense-in-full-scope" = true ∧
    supports priorUnknown.findings "coheirs-private-assets-defense-retained-above-own-quota" = true ∧
    refutes shareAssetOnly.findings "undivided-estate-private-assets-defense-in-full-scope" = true ∧
    supports allCoheirs.findings "collective-recourse-to-the-undivided-estate-remains" = true ∧
    atTime allCoheirs.findings "actual-collective-demand-against-the-undivided-estate" 180 = true ∧
    refutes incompleteCollectiveDemand.findings "actual-collective-demand-against-the-undivided-estate" = true := by decide

open Examples in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2200000 in
theorem judicialAndInsolvencyQuotaPathsChecked :
    supports generalBaseline.findings "no-proven-division-quota-limit-in-completely-reviewed-routes" = true ∧
    openBy onlyPartial.findings "post-division-coheir-liability-limited-to-inheritance-quota" = true ∧
    openBy missingReasons.findings "no-proven-division-quota-limit-in-completely-reviewed-routes" = true ∧
    atTime judicialCase.findings "post-division-quota-by-judicial-creditor-exclusion" 220 = true ∧
    refutes wrongExclusion.findings "post-division-quota-by-judicial-creditor-exclusion" = true ∧
    supports legacyAndUnlimited.findings "judicial-exclusion-quota-includes-protected-estate-claim" = true ∧
    supports legacyAndUnlimited.findings "judicial-exclusion-quota-includes-otherwise-unrestricted-coheir" = true ∧
    atTime fullDistribution.findings "post-division-quota-by-completed-estate-insolvency" 244 = true ∧
    supports insolvencyPlan.findings "post-division-quota-by-completed-estate-insolvency" = true ∧
    refutes insolvencyOtherwise.findings "post-division-quota-by-completed-estate-insolvency" = true ∧
    refutes insolvencyStillOpen.findings "post-division-quota-by-completed-estate-insolvency" = true := by decide

open Examples in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem lateQuotaBoundToCreditorAndDatesChecked :
    atTime lateNormal.findings "post-division-quota-by-late-first-assertion" 300 = true ∧
    refutes earlyKnowledge.findings "post-division-quota-by-late-first-assertion" = true ∧
    refutes exactlyAtLimit.findings "post-division-quota-by-late-first-assertion" = true ∧
    refutes olderDocket.findings "post-division-quota-by-late-first-assertion" = true ∧
    refutes finalDeathBound.findings "post-division-quota-by-late-first-assertion" = true ∧
    refutes protectedAsset.findings "post-division-quota-by-late-first-assertion" = true := by decide

open Examples in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2800000 in
theorem publicNoticeQuotaRequiresDeadlineAndClaimSpecificExceptions :
    atTime publicLimit.findings "last-publication-starts-six-month-creditor-registration-period" 161 = true ∧
    atTime publicLimit.findings "post-division-quota-by-public-creditor-notice" 285 = true ∧
    supports publicLimit.findings "issuing-coheir-bears-public-creditor-notice-costs" = true ∧
    atTime afterDivisionNotice.findings "post-division-quota-by-public-creditor-notice" 315 = true ∧
    supports registeredToIssuer.findings "timely-claim-registration-bars-public-notice-quota" = true ∧
    refutes registeredToCourt.findings "post-division-quota-by-public-creditor-notice" = true ∧
    supports registrationLate.findings "post-division-quota-by-public-creditor-notice" = true ∧
    supports wrongRecipient.findings "post-division-quota-by-public-creditor-notice" = true ∧
    supports knewThen.findings "knowledge-at-division-bars-public-notice-quota" = true ∧
    openBy newKnowledge.findings "post-division-quota-by-public-creditor-notice" = true ∧
    openBy anotherKnow.findings "post-division-quota-by-public-creditor-notice" = true ∧
    openBy openNoticeWindow.findings "post-division-quota-by-public-creditor-notice" = true ∧
    atTime missingCalendar.findings "last-publication-starts-six-month-creditor-registration-period" 161 = true ∧
    openBy missingCalendar.findings "post-division-quota-by-public-creditor-notice" = true ∧
    refutes prematurePublication.findings "coheir-creditor-call-published-in-both-outlets" = true ∧
    refutes prematurePublication.findings "post-division-quota-by-public-creditor-notice" = true ∧
    openBy missingFederalGazette.findings "post-division-quota-by-public-creditor-notice" = true := by decide

open Examples in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2100000 in
theorem administrationAndInventoryScopesChecked :
    atTime jointBefore.findings "coheirs-submitted-joint-estate-administration-application" 166 = true ∧
    atTime jointBefore.findings "observed-estate-administration-order-clears-partition-constraints" 201 = true ∧
    refutes singleBefore.findings "coheirs-submitted-joint-estate-administration-application" = true ∧
    supports afterRequest.findings "coheirs-submitted-joint-estate-administration-application" = true ∧
    refutes afterRequest.findings "observed-estate-administration-order-clears-partition-constraints" = true ∧
    refutes tooLate.findings "coheirs-submitted-joint-estate-administration-application" = true ∧
    supports benefits.findings "inventory-erected-by-one-coheir-benefits-other-coheir" = true ∧
    supports blockedBenefit.findings "unrestricted-liability-excludes-borrowing-coheirs-inventory-benefit" = true ∧
    refutes mereApplication.findings "inventory-erected-by-one-coheir-benefits-other-coheir" = true ∧
    supports internal.findings "unrestricted-external-liability-does-not-bar-coheirs-internal-defense" = true ∧
    refutes external.findings "coheir-may-invoke-independently-established-internal-defense" = true ∧
    openBy noInternalDefence.findings "coheir-may-invoke-independently-established-internal-defense" = true := by decide

def package : Package :=
  ⟨"coheir-liability-after-partition", "BGB §§ 2058–2063 – Haftung der Miterben vor und nach Teilung", Examples.cases⟩

end GermanLegalLean.BGB.CoheirLiabilityAfterPartition
