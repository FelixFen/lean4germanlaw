import GermanLegalLean.Statutes.BGB.InheritanceRecoveryExtensions

namespace GermanLegalLean.BGB.EstateCommunity

open InheritanceAcceptance (Observed)
open EstateInterimAdministration (Estate)
open EstateInventory (Clock)
open EstateLiabilities (Debt Party)

private def communityId := "bgb.2032.1.1.joint-estate-of-several-heirs"
private def beforePartitionId := "bgb.2032.2.1.community-rules-until-partition"
private def sharePowerId := "bgb.2033.1.1.disposition-of-share-in-whole-estate"
private def shareFormId := "bgb.2033.1.2.notarial-form-of-disposition-contract"
private def itemShareBarId := "bgb.2033.2.1.no-individual-share-of-estate-item"
private def firstRefusalId := "bgb.2034.1.1.coheirs-preemption-on-sale-to-outsider"
private def preemptionPeriodId := "bgb.2034.2.1.two-month-preemption-period"
private def inheritRightId := "bgb.2034.2.2.preemption-is-inheritable"
private def buyerRouteId := "bgb.2035.1.1.preemption-against-buyer-after-transfer"
private def sellerRouteEndId := "bgb.2035.1.2.seller-route-ends-on-transfer"
private def transferNoticeId := "bgb.2035.2.1.seller-informs-coheirs-of-transfer"
private def releaseBuyerId := "bgb.2036.1.buyer-released-after-transfer-to-coheirs"
private def ownLiabilityId := "bgb.2036.2.independent-management-liability-retained"
private def limitationsId := "bgb.2036.2.corresponding-insufficient-estate-rules"
private def onwardId := "bgb.2037.1.corresponding-rules-on-onward-transfer"
private def jointManagementId := "bgb.2038.1.1.joint-administration"
private def cooperationId := "bgb.2038.1.2.cooperate-with-required-proper-administration"
private def emergencyId := "bgb.2038.1.2.necessary-preservation-by-one"
private def managementRefsId := "bgb.2038.2.1.corresponding-administration-and-expense-rules"
private def fruitDivisionId := "bgb.2038.2.2.fruits-divided-on-partition"
private def annualIncomeId := "bgb.2038.2.3.annual-net-income-on-prolonged-exclusion"
private def collectivePerformanceId := "bgb.2039.1.collective-performance-of-estate-claim"
private def requestForAllId := "bgb.2039.1.coheir-may-demand-for-all"
private def depositId := "bgb.2039.2.hinterlegung-for-all"
private def custodianId := "bgb.2039.2.court-appointed-custodian"
private def jointDispositionId := "bgb.2040.1.1.joint-disposition-of-estate-assets"
private def setoffBarId := "bgb.2040.2.1.no-setoff-against-single-coheir"
private def surrogateId := "bgb.2041.1.immediate-substitution-in-joint-estate"
private def debtorRefId := "bgb.2041.2.corresponding-debtor-rules"
private def exerciseReferenceId := "bgb.464.1.1.coheir-preemption-exercise-reference"
private def exerciseFormRefId := "bgb.464.1.2.coheir-preemption-exercise-form-reference"
private def purchaseOnExerciseId := "bgb.464.2.1.coheir-preemption-creates-purchase-reference"
private def noticeReferenceId := "bgb.469.1.1.coheir-preemption-contract-notice-reference"
private def noticeStartId := "bgb.469.2.1.coheir-preemption-receipt-reference"
private def groupRightId := "bgb.472.1.coheir-joint-preemption-reference"
private def legalCostRefId := "bgb.748.1.coheir-share-of-estate-costs-reference"
private def voteRefId := "bgb.745.1.1.coheir-majority-administration-reference"
private def individualManagementDemandId := "bgb.745.2.1.coheir-management-demand-reference"
private def changeBarId := "bgb.745.3.1.coheir-essential-change-reference"
private def impairedYieldId := "bgb.745.3.2.coheir-impaired-use-share-reference"
private def shareFruitRefId := "bgb.743.1.1.coheir-fruit-share-reference"
private def useRightRefId := "bgb.743.2.1.coheir-use-reference"
private def specialSuccessorId := "bgb.746.1.coheir-successor-administration-reference"

private def branch (id subject outcome : String) (sources : List String) (guard : Guard)
    (time : Option Tick := none) : Branch String := ⟨id, sources, subject, outcome, guard, time⟩

private def packageCase (c : Estate) (findings : List (Branch String)) (issues : List String) : PackageCase :=
  let premises := (findings.flatMap (·.guard.premises)).eraseDups
  let issues := issues ++ if premises.any (·.evidence == .disputed) then ["Mindestens eine Fallprämisse ist widersprüchlich."] else []
  ⟨c.id, c.description, findings, some c.asOf, premises, issues⟩

private def ordering (label : String) (a b : Option Tick) (strict : Bool) (refs : List String) : Guard :=
  match a, b with
  | some a, some b => if strict && a == b then .fact (label ++ ": Reihenfolge bei derselben Zeitmarke offen") .unknown refs
    else .check s!"{label}, t={a} {if strict then "<" else "≤"} t={b}" (if strict then a < b else a ≤ b)
  | _, _ => .fact (label ++ ": Zeitpunkte sind festgestellt") .unknown refs

private def gap (label : String) (e : Evidence) (refs : List String) : Guard :=
  .fact label (if e == .disputed then .disputed else .unknown) refs

structure Fraction where
  numerator : Nat
  denominator : Nat
  deriving BEq, DecidableEq, Repr

def Fraction.wellFormed (f : Fraction) : Bool := 0 < f.numerator && f.numerator ≤ f.denominator

def Fraction.add (a b : Fraction) : Fraction :=
  ⟨a.numerator * b.denominator + b.numerator * a.denominator, a.denominator * b.denominator⟩

def Fraction.describe (f : Fraction) : String := s!"{f.numerator}/{f.denominator}"

structure Member where
  person : String
  heirAtFall : Evidence := .unknown
  fromTime : Tick
  through : Tick
  memberDuringWindow : Evidence := .unknown
  outsideWindow : Evidence := .unknown
  share : Option Fraction := none
  shareQualified : Evidence := .unknown
  deriving Repr

def Member.named (m : Member) : Bool := !m.person.isEmpty

def Member.evidenceAt (m : Member) (t : Tick) : Evidence :=
  if m.through < m.fromTime then .disputed
  else if m.fromTime ≤ t && t ≤ m.through then m.memberDuringWindow
  else m.outsideWindow

def Member.activeAt (m : Member) (t : Tick) : Bool := m.named && m.evidenceAt t == .yes

def Member.statusAt (m : Member) (person : String) (t : Tick) (refs : List String) : Guard := .all [
  .check "Akte betrifft genau diese bezeichnete Person" (m.named && m.person == person),
  .fact "Materielle Mitgliedschaft im Zeitpunkt des konkret bewerteten Vorgangs ist bestätigt"
    (m.evidenceAt t) refs]

inductive Partition where
  | undividedThrough (untilTime : Tick) (verified : Evidence)
  | completed (event : Observed) (fullInConsideredScope : Evidence)
  | unsettled
  deriving Repr

structure Community where
  context : Estate
  members : List Member
  rosterCompleteForFall : Evidence := .unknown
  rosterCompleteForCheckedWindow : Evidence := .unknown
  division : Partition := .unsettled
  deriving Repr

def Community.multipleEstablished (f : Community) : Guard :=
  let positive := ((f.members.filter (fun m => m.named && m.heirAtFall == .yes)).map Member.person).eraseDups
  let possible := if f.rosterCompleteForFall == .yes then Guard.bottom
      else gap "Die Erbenstellung weiterer Personen beim Erbfall ist abschließend geklärt"
        f.rosterCompleteForFall [communityId]
  let candidates := if f.members.any (·.heirAtFall == .disputed) then .disputed
      else if f.members.any (·.heirAtFall == .unknown) then .unknown else .no
  .all [f.context.contextAt f.context.fallAt,
    .fact "Personen in der Erbenliste sind eindeutig identifiziert"
      (if (f.members.map Member.person).eraseDups.length == f.members.length then .yes else .disputed) [communityId],
    .any [.check "Mindestens zwei bezeichnete Personen waren beim Erbfall tatsächlich Erben" (2 ≤ positive.length),
      .fact "Weitere in der Akte bezeichnete Personen waren Erben beim Erbfall" candidates [communityId], possible]]

def Community.undividedAt (f : Community) (t : Tick) : Guard :=
  let refs := [beforePartitionId]
  match f.division with
  | .undividedThrough limit v => .all [
    (if t ≤ limit then .top else .fact "Stand der Auseinandersetzung nach Abschluss der bekannten Akte offen" .unknown refs),
    if v == .yes then .fact "Rechtlich noch keine Auseinandersetzung im festgelegten Umfang bis zum geprüften Zeitpunkt" .yes refs
    else gap "Stand der Auseinandersetzung im geprüften Umfang ist festgestellt" v refs]
  | .completed e v =>
    if v != .yes || e.occurred != .yes then gap "Zeitpunkt vollzogener Auseinandersetzung im geprüften Umfang"
      (if v == .disputed || e.occurred == .disputed then .disputed else .unknown) refs
    else .all [f.context.observe e "Maßgebliche Auseinandersetzung für den bezeichneten Nachlass ist festgestellt"
        (max f.context.asOf (e.time.getD f.context.asOf)) refs,
      match e.time with
      | some atTime => .check "Bewertung liegt vor der vollzogenen Auseinandersetzung" (t < atTime)
      | none => .fact "Belegter Zeitpunkt der Auseinandersetzung" .unknown refs]
  | .unsettled => .fact "Stand der Auseinandersetzung ist geprüft" .unknown refs

def Community.memberAt (f : Community) (name : String) (time : Tick) (refs : List String) : Guard := .all [
  f.context.contextAt time,
  .any ((if f.rosterCompleteForCheckedWindow == .yes then Guard.bottom else
     gap "Weitere Befunde zur Mitgliedschaft der bezeichneten Person sind abgeschlossen"
      f.rosterCompleteForCheckedWindow refs) :: f.members.map (·.statusAt name time refs))]

def Community.membersKnownAt (f : Community) (t : Tick) (refs : List String) : Guard := .all [
  .fact "Vollständiger Kreis der rechtlich Beteiligten im Zeitpunkt der Handlung ist geprüft"
    (if f.rosterCompleteForCheckedWindow == .no then .unknown else f.rosterCompleteForCheckedWindow) refs,
  .fact "Mitgliedschaft aller möglichen Beteiligten ist für diesen Zeitpunkt geklärt"
    (if f.members.any (fun m => m.evidenceAt t == .disputed) then .disputed
     else if f.members.any (fun m => m.evidenceAt t == .unknown) then .unknown else .yes) refs]

def Community.currentMembers (f : Community) (t : Tick) : List String :=
  (f.members.filter (·.activeAt t)).map Member.person

def Community.active (f : Community) (t : Tick) : Guard := .all [
  f.multipleEstablished, f.context.contextAt t, f.undividedAt t,
  if (f.membersKnownAt t [beforePartitionId]).established && (f.currentMembers t).length < 2 then
    .fact "Der vollständig festgestellte Beteiligtenkreis widerspricht einer noch bestehenden ungeteilten Gemeinschaft"
      .disputed [beforePartitionId]
  else .top]

def Community.allRepresented (f : Community) (represented : List String) (t : Tick)
    (refs : List String) : Guard := .all [
  f.active t, f.membersKnownAt t refs,
  if (f.membersKnownAt t refs).established then .all [
    .check "Rechtlich Beteiligte sind identifiziert und mindestens zwei bestehen" (2 ≤ (f.currentMembers t).length),
    .check "Für jeden Beteiligten ist Mitwirkung oder Vertretung in dieser Handlung erfasst"
      ((f.currentMembers t).all represented.contains)]
  else .fact "Die gemeinschaftliche Mitwirkung kann nach Klärung des Beteiligtenkreises bewertet werden" .unknown refs]

def Community.findings (f : Community) : List (Branch String) :=
  [branch "joint-estate-of-several-heirs" f.context.estate
    "Mit dem Erbfall wurde der Nachlass gemeinschaftliches Vermögen der festgestellten Erben."
    [communityId] f.multipleEstablished (some f.context.fallAt),
   branch "community-rules-apply-before-partition" f.context.estate
    "Bis zur Auseinandersetzung gelten für die Erbengemeinschaft die §§ 2033–2041."
    [beforePartitionId] (f.active f.context.asOf)]

def Community.toPackageCase (f : Community) : PackageCase :=
  packageCase f.context f.findings
    ["Mehrere festgestellte Erben genügen für die Entstehung der Erbengemeinschaft. Zusammensetzung und Umfang eines betroffenen Anteils sowie der Stand der Auseinandersetzung sind getrennte Befunde."]

namespace Shares

inductive Target where
  | estateShare (id : String)
  | fractionOfItem (id : String)
  | unresolved
  deriving Repr

def Target.subject : Target → String
  | .estateShare id | .fractionOfItem id => id
  | .unresolved => "Verfügungsgegenstand"

structure Deed where
  actor : String
  receiver : String
  estate : String
  target : Target
  declared : Observed := {}
  notarized : Evidence := .unknown
  deriving Repr

def Deed.applicable (p : Deed) (f : Community) : Guard :=
  let refs := [sharePowerId, itemShareBarId]
  .all [.check "Beteiligte, Nachlass und Verfügungsgegenstand sind konkret bezeichnet"
      (!p.actor.isEmpty && !p.receiver.isEmpty && p.actor != p.receiver &&
        p.estate == f.context.estate && !p.target.subject.isEmpty),
    f.context.observe p.declared "Vertrag zur bezeichneten Verfügung wurde tatsächlich geschlossen" f.context.asOf refs,
    match p.declared.time with
    | some t => .all [f.active t, f.memberAt p.actor t refs]
    | none => .fact "Erbengemeinschaft und Mitgliedschaft bei Vertragsschluss bestimmt" .unknown refs]

def Deed.concernsShare (p : Deed) : Guard := match p.target with
  | .estateShare _ => .top
  | .fractionOfItem _ => .bottom
  | .unresolved => .fact "Gegenstand des Vertrags war der Anteil am gesamten Nachlass" .unknown [shareFormId]

def Deed.findings (p : Deed) (f : Community) : List (Branch String) :=
  let base := Guard.all [p.applicable f, p.concernsShare]
  [branch "coheir-may-dispose-of-estate-share" p.target.subject
    "Der Miterbe kann über den bezeichneten Anteil am Nachlass verfügen."
    [sharePowerId] base p.declared.time,
   branch "estate-share-disposition-needs-notarization" p.target.subject
    "Der Vertrag, durch den dieser Miterbe über seinen Erbteil verfügt, bedarf notarieller Beurkundung."
    [shareFormId] base,
   branch "estate-share-disposition-notarial-form-met" p.target.subject
    "Die vorgeschriebene notarielle Beurkundung dieses Vertrags ist festgestellt."
    [shareFormId] (.all [base, .fact "Notarielle Beurkundung gerade dieses Vertrags ist rechtlich belegt"
      p.notarized [shareFormId]]) p.declared.time,
   branch "coheir-may-not-dispose-of-fraction-of-estate-item" p.target.subject
    "Der Miterbe kann über einen bloßen Anteil an diesem einzelnen Nachlassgegenstand nicht verfügen."
    [itemShareBarId] (.all [p.applicable f, .deny p.concernsShare]) p.declared.time]

def Deed.toPackageCase (p : Deed) (f : Community) : PackageCase :=
  packageCase f.context (p.findings f)
    ["Erbteil und scheinbarer Anteil am Einzelgegenstand sind getrennte Verfügungsgegenstände. Notarielle Form wird als eigenständige Voraussetzung geprüft. Der dingliche Vollzug bleibt ein eigenes Rechtsereignis."]

end Shares

namespace Preemption

structure Sale where
  seller : String
  buyer : String
  share : String
  estate : String
  contracted : Observed := {}
  buyerOutsideCoheirs : Evidence := .unknown
  lawfullySoldThisShare : Evidence := .unknown
  deriving Repr

def Sale.outsiderAt (s : Sale) (f : Community) (t : Tick) : Guard :=
  let refs := [firstRefusalId]
  let knownCoheir := f.members.any (fun m => m.person == s.buyer && m.heirAtFall == .yes && m.activeAt t)
  if knownCoheir then
    .fact "Drittkäuferstatus beim Verkauf ist mit der belegten fortbestehenden persönlichen Miterbenstellung vereinbar"
      (if s.buyerOutsideCoheirs == .yes || s.buyerOutsideCoheirs == .disputed then .disputed else .no) refs
  else .fact "Käufer ist im Verkaufszeitpunkt rechtlich ein Dritter" s.buyerOutsideCoheirs refs

def Sale.valid (s : Sale) (f : Community) (beneficiary : String) : Guard :=
  let refs := [firstRefusalId]
  .all [.check "Anteil, Käufer, veräußernder Miterbe und der andere Berechtigte sind demselben Nachlass zugeordnet"
      (!s.share.isEmpty && !s.buyer.isEmpty && !beneficiary.isEmpty && s.buyer != s.seller &&
        s.buyer != beneficiary && beneficiary != s.seller && s.estate == f.context.estate),
    f.context.observe s.contracted "Kaufvertrag über den bezeichneten Erbteil ist geschlossen" f.context.asOf refs,
    .fact "Kaufvertrag und Verkauf gerade dieses Erbteils sind rechtlich wirksam" s.lawfullySoldThisShare refs,
    match s.contracted.time with
    | some t => .all [f.active t, f.memberAt s.seller t refs, f.memberAt beneficiary t refs, s.outsiderAt f t]
    | none => .fact "Miterben und ungeteilte Erbengemeinschaft beim Verkauf festgestellt" .unknown refs]

structure Transfer where
  share : String
  estate : String
  transferor : String
  recipient : String
  tookEffect : Observed := {}
  effectiveInThisScope : Evidence := .unknown
  deriving Repr

def Transfer.matches (p : Transfer) (f : Community) (share transferor recipient : String) : Bool :=
  p.share == share && p.estate == f.context.estate && p.transferor == transferor &&
    p.recipient == recipient && transferor != recipient && !recipient.isEmpty

def Transfer.valid (p : Transfer) (f : Community) (share transferor recipient : String)
    (earliest : Option Tick) (t : Tick) (refs : List String) : Guard := .all [
  .check "Übertragung betrifft denselben Erbteil, dieselben Beteiligten und denselben Nachlass"
    (p.matches f share transferor recipient),
  f.context.observe p.tookEffect "Rechtlich erheblicher Vollzug der Erbteilsübertragung ist festgestellt" t refs,
  ordering "Übertragung erfolgte ab dem zugeordneten Rechtsvorgang" earliest p.tookEffect.time false refs,
  .fact "Übertragung ist für den bezeichneten Erbteil wirksam" p.effectiveInThisScope refs]

inductive TransferHistory where
  | recorded (event : Transfer)
  | noTransferThrough (through : Tick) (covered : Evidence)
  | unsettled
  deriving Repr

structure Notice where
  fromParty : String
  deliveredTo : String
  share : String
  arrival : Observed := {}
  relevantContentsLegallyVerified : Evidence := .unknown
  deriving Repr

inductive NoticeHistory where
  | notice (record : Notice)
  | noNoticeThrough (through : Tick) (covered : Evidence)
  | unsettled
  deriving Repr

structure Succession where
  priorRightHolder : String
  newRightHolder : String
  inheritedAt : Observed := {}
  successionWithinThisRight : Evidence := .unknown
  deriving Repr

structure Exercise where
  actor : String
  recipient : String
  share : String
  received : Observed := {}
  validDeclarationForThisRight : Evidence := .unknown
  exerciseForWholeRightAndEligibleGroup : Evidence := .unknown
  deriving Repr

structure Facts where
  community : Community
  sale : Sale
  beneficiary : String
  completion : TransferHistory := .unsettled
  contractNotice : NoticeHistory := .unsettled
  twoMonthPeriod : Clock := {}
  transferNotification : Option Notice := none
  notificationUnverzueglich : Evidence := .unknown
  succession : Option Succession := none
  originalRightStillHeld : Evidence := .unknown
  exercise : Option Exercise := none
  deriving Repr

def Facts.saleQualifies (f : Facts) : Guard := f.sale.valid f.community f.beneficiary

def Facts.transferredBy (f : Facts) (t : Tick) : Guard :=
  let s := f.sale
  let refs := [buyerRouteId, sellerRouteEndId]
  match f.completion with
  | .recorded e =>
    if !e.matches f.community s.share s.seller s.buyer then
      .fact "Der Übertragungsnachweis betrifft denselben Erbteil und dieselben am Kauf beteiligten Personen"
        .disputed refs
    else if e.effectiveInThisScope == .yes && e.tookEffect.occurred == .yes then
      e.valid f.community s.share s.seller s.buyer s.contracted.time t refs
    else gap "Ob der Erbteil wirksam auf den Käufer übertragen wurde, ist geprüft"
      (if e.effectiveInThisScope == .disputed || e.tookEffect.occurred == .disputed then .disputed else .unknown) refs
  | .noTransferThrough endTime .yes => if t ≤ endTime then .bottom else
      .fact "Etwaige Übertragung nach Ende des vollständig belegten Zeitraums ist offen" .unknown refs
  | .noTransferThrough _ v => gap "Stand der Erbteilsübertragung festgestellt" v refs
  | .unsettled => .fact "Stand der Übertragung des Erbteils ist offen" .unknown refs

def Facts.transferTime (f : Facts) : Option Tick := match f.completion with
  | .recorded e => e.tookEffect.time
  | _ => none

def Facts.successor (f : Facts) (s : Succession) (t : Tick) : Guard := .all [
  f.saleQualifies,
  .check "Rechtsnachfolge betrifft den ursprünglich berechtigten Miterben und den bezeichneten Nachfolger"
    (s.priorRightHolder == f.beneficiary && !s.newRightHolder.isEmpty && s.newRightHolder != s.priorRightHolder),
  f.community.context.observe s.inheritedAt "Erbfolge in das bestehende Vorkaufsrecht ist festgestellt"
    t [inheritRightId],
  ordering "Vererbtes Recht bestand vor dem Eintritt der maßgeblichen Erbfolge"
    f.sale.contracted.time s.inheritedAt.time false [inheritRightId],
  .fact "Gerade dieses Vorkaufsrecht ist kraft Erbrechts auf diese Person übergegangen"
    s.successionWithinThisRight [inheritRightId]]

def Facts.actorIsRightHolder (f : Facts) (actor : String) (t : Tick) : Guard :=
  let original := Guard.all [.check "Ausübender ist der ursprüngliche Berechtigte" (actor == f.beneficiary),
    .fact "Der ursprüngliche Berechtigte hält das maßgebliche Recht zu diesem Zeitpunkt"
      f.originalRightStillHeld [inheritRightId]]
  match f.succession with
  | none => original
  | some s => .any [
    .all [original, .deny (f.successor s t)],
    .all [.check "Ausübender ist der in Betracht kommende Rechtsnachfolger" (actor == s.newRightHolder), f.successor s t]]

def Facts.noticeValid (f : Facts) (n : Notice) (recipient : String) : Guard :=
  let s := f.sale
  let refs := [noticeReferenceId, noticeStartId, preemptionPeriodId]
  .all [.check "Mitteilung über den Verkauf stammt von Verkäufer oder Käufer und betrifft den bezeichneten Empfänger und Erbteil"
      ((n.fromParty == s.seller || n.fromParty == s.buyer) && n.deliveredTo == recipient && n.share == s.share),
    f.community.context.observe n.arrival "Rechtlich maßgebliche Vertragsmitteilung ging dem Berechtigten zu"
      f.community.context.asOf refs,
    ordering "Mitteilung über den Vertragsinhalt liegt ab Abschluss dieses Kaufs"
      s.contracted.time n.arrival.time false refs,
    .fact "Der für den Fristbeginn erhebliche Vertragsinhalt wurde gegenüber dieser Person rechtlich wirksam mitgeteilt"
      n.relevantContentsLegallyVerified refs]

def Facts.timely (f : Facts) (atTime : Tick) : Guard :=
  let refs := [preemptionPeriodId]
  match f.contractNotice with
  | .notice n =>
    match n.arrival.time with
    | some start =>
      let qualified := Guard.all [f.noticeValid n n.deliveredTo, f.actorIsRightHolder n.deliveredTo start]
      if qualified.established then
        .all [qualified,
          if atTime < start then .fact "Vorgang liegt vor Zugang der ersten rechtlich maßgeblichen Mitteilung" .yes refs
          else .all [f.twoMonthPeriod.explained start "Rechtlich berechnete Zweimonatsfrist für die Ausübung" refs,
            match f.twoMonthPeriod.boundary start with
            | some stop => .check "Vorgang liegt vor der ersten Zeitmarke nach Fristablauf" (atTime < stop)
            | none => .fact "Auf diese Mitteilung bezogene Zweimonatsgrenze ist festgestellt" .unknown refs]]
      else .any [qualified, .fact "Der erste rechtlich maßgebliche Zugang ist nach dieser Akte weiterhin offen" .unknown refs]
    | none => .fact "Konkreter Zeitpunkt des Empfangs der Vertragsmitteilung festgestellt" .unknown refs
  | .noNoticeThrough endTime .yes => if atTime ≤ endTime then
      .fact "Akten belegen bis zur Ausübung keine fristauslösende Mitteilung an den Berechtigten" .yes refs
    else .fact "Mitteilung zwischen Ende des Aktenzeitraums und Ausübung offen" .unknown refs
  | .noNoticeThrough _ v => gap "Feststellung zum Fehlen einer fristauslösenden Mitteilung" v refs
  | .unsettled => .fact "Stand der Vertragsmitteilung und damit der Fristablauf ist offen" .unknown refs

def Facts.exerciseValid (f : Facts) (a : Exercise) : Guard :=
  let c := f.community.context
  let s := f.sale
  let refs := [exerciseReferenceId, preemptionPeriodId, groupRightId]
  .all [f.saleQualifies, .check "Ausübungserklärung betrifft genau den verkauften Erbteil" (a.share == s.share),
    c.observe a.received "Der jeweils maßgebliche Verpflichtete hat die Ausübungserklärung erhalten" c.asOf refs,
    ordering "Ausübung liegt ab dem qualifizierenden Verkauf vor" s.contracted.time a.received.time false refs,
    .fact "Die formfreie Ausübungserklärung ist für dieses Vorkaufsrecht rechtlich wirksam"
      a.validDeclarationForThisRight (exerciseFormRefId :: refs),
    .fact "Ausübung betrifft den gesamten einschlägigen Erbteil und den gemeinschaftlich berechtigten Kreis"
      a.exerciseForWholeRightAndEligibleGroup refs,
    match a.received.time with
    | some t => .all [f.actorIsRightHolder a.actor t, f.timely t,
      .any [
        .all [.check "Erklärung ging dem Verkäufer zu" (a.recipient == s.seller), .deny (f.transferredBy t)],
        .all [.check "Erklärung ging dem Käufer zu" (a.recipient == s.buyer), f.transferredBy t]]]
    | none => .fact "Ausübungszeitpunkt bindet Berechtigten, Frist und Erklärungsempfänger" .unknown refs]

def Facts.notification (f : Facts) (n : Notice) : Guard :=
  let refs := [transferNoticeId]
  .all [f.saleQualifies, f.transferredBy f.community.context.asOf,
    .check "Übertragungsmitteilung stammt vom Verkäufer und betrifft diesen Miterben und Erbteil"
      (n.fromParty == f.sale.seller && n.deliveredTo == f.beneficiary && n.share == f.sale.share),
    f.community.context.observe n.arrival "Übertragungsbenachrichtigung ist tatsächlich zugegangen" f.community.context.asOf refs,
    ordering "Übertragung liegt vor dem Zugang der Mitteilung über ihren Vollzug" f.transferTime n.arrival.time false refs,
    .fact "Inhalt bezieht sich rechtlich wirksam auf die bezeichnete Übertragung"
      n.relevantContentsLegallyVerified refs,
    .fact "Verkäufer hat nach den Umständen unverzüglich benachrichtigt" f.notificationUnverzueglich refs]

def Facts.findings (f : Facts) : List (Branch String) :=
  let c := f.community.context
  let s := f.sale
  let base := f.saleQualifies
  let done := f.transferredBy c.asOf
  [branch "remaining-coheir-has-preemption" f.beneficiary
    "Der bezeichnete übrige Miterbe ist nach dem Verkauf des Erbteils an den Dritten zum Vorkauf berechtigt."
    [firstRefusalId] base s.contracted.time,
   branch "coheir-preemption-two-month-period" s.share
    "Für die Ausübung des Vorkaufsrechts gilt eine Zweimonatsfrist."
    [preemptionPeriodId] base,
   branch "coheir-preemption-is-inheritable" f.beneficiary
    "Das Vorkaufsrecht des bezeichneten Miterben ist vererblich."
    [inheritRightId] base,
   branch "seller-is-recipient-before-share-transfer" s.seller
    "Vor Vollzug der Übertragung ist der Verkäufer Adressat einer etwa noch zulässigen Ausübung."
    [firstRefusalId, sellerRouteEndId] (.all [base, .deny done]),
   branch "buyer-is-recipient-after-share-transfer" s.buyer
    "Ab Übertragung des Anteils ist der Käufer Adressat einer etwa noch zulässigen Ausübung."
    [buyerRouteId] (.all [base, done]) f.transferTime,
   branch "preemption-against-seller-ended-on-transfer" s.seller
    "Ein fristlich noch bestehendes Vorkaufsrecht erlischt gegenüber dem Verkäufer mit der Übertragung des Anteils."
    [sellerRouteEndId] (.all [base, done,
      match f.transferTime with
      | some t => f.timely t
      | none => .fact "Im Vollzugszeitpunkt war die Zweimonatsfrist noch nicht abgelaufen" .unknown [sellerRouteEndId]])
    f.transferTime,
   branch "seller-must-notify-coheir-of-transfer" s.seller
    "Verkäufer hat den Miterben von der Übertragung unverzüglich zu benachrichtigen."
    [transferNoticeId] (.all [base, done]) f.transferTime] ++
    f.transferNotification.elim [] (fun n => [branch "seller-notified-coheir-of-transfer-without-undue-delay" f.beneficiary
      "Der Verkäufer hat den bezeichneten Miterben über die Übertragung unverzüglich unterrichtet."
      [transferNoticeId] (f.notification n) n.arrival.time]) ++
    f.succession.elim [] (fun e => [branch "coheir-preemption-transferred-by-inheritance" e.newRightHolder
      "Das bezeichnete Vorkaufsrecht ist kraft Erbrechts auf diese Person übergegangen."
      [inheritRightId] (f.successor e c.asOf) e.inheritedAt.time]) ++
    f.exercise.elim [] (fun a => [
      branch "coheir-preemption-exercised" a.recipient
        "Vorkaufsrecht wirksam und fristgerecht gegenüber dem einschlägigen Verpflichteten ausgeübt."
        [preemptionPeriodId, firstRefusalId, buyerRouteId] (f.exerciseValid a) a.received.time,
      branch "purchase-with-seller-arises-on-preemption-exercise" s.share
        "Bei der wirksamen Ausübung gegenüber dem Verkäufer kommt der Kauf über diesen Anteil nach den Bedingungen des Drittkaufs zustande."
        [firstRefusalId, purchaseOnExerciseId] (.all [f.exerciseValid a,
          .check "Erklärung bewirkt den Kauf gegenüber dem ursprünglich verpflichteten Verkäufer" (a.recipient == s.seller)])
        a.received.time])

def Facts.toPackageCase (f : Facts) : PackageCase :=
  let c := f.community.context
  packageCase c (f.findings)
    ["Kaufvertrag, Anteilsübertragung, Mitteilung des Vertragsinhalts, Erklärung über die Ausübung und Benachrichtigung über die Übertragung sind getrennt. Ob die Erklärung für den rechtlich zuständigen, gegebenenfalls erblich veränderten Kreis wirkt, wird als geprüftes Eingabemerkmal geführt.",
      "Die Mitteilungsakte bezeichnet den ersten rechtlich maßgeblichen Zugang oder einen Zeitraum mit ausgeschlossener Mitteilung. Aus einem nicht einschlägigen Beleg folgt kein Fristablauf. Die Ausübungsroute bezeichnet den Adressaten einer weiterhin zulässigen Ausübung."]

end Preemption

namespace BuyerLiability

structure SubsequentGroup where
  groupId : String
  actualRecipients : List String
  transferred : Preemption.Transfer
  eligibleAcquisitionByCoheirs : Evidence := .unknown
  deriving Repr

inductive ManagementBasis where
  | administration1978 | payment1979 | insolvency1980
  deriving BEq, Repr

structure SurvivingDuty where
  buyer : String
  creditor : String
  debt : String
  ground : ManagementBasis
  /-- Zeitpunkt, in dem die Voraussetzungen der gesonderten Verantwortung vorlagen. -/
  event : Observed := {}
  independentLiabilityInThisExtent : Evidence := .unknown
  deriving Repr

structure ReferredLimitation where
  insufficientEstateForTheCostsUnder1990 : Evidence := .unknown
  refusalExercised : Observed := {}
  consequencesUnder1991IndependentlySet : Evidence := .unknown
  deriving Repr

structure Facts where
  transaction : Preemption.Facts
  creditorDebt : Debt
  actualPriorBuyerLiability : Evidence := .unknown
  retransfer : Option SubsequentGroup := none
  onward : Option Preemption.Transfer := none
  onwardIsContractualDisposition : Evidence := .unknown
  onwardTransferCountsAsReacquisitionByCoheirs : Evidence := .unknown
  surviving : Option SurvivingDuty := none
  referredLimitation : Option ReferredLimitation := none
  deriving Repr

def Facts.creditorScope (f : Facts) : Guard :=
  let refs := [releaseBuyerId, ownLiabilityId]
  let c := f.transaction.community.context
  .all [f.transaction.saleQualifies, c.contextAt c.asOf,
    .check "Betrachtete Nachlassgläubigerforderung ist bezeichnet und demselben Nachlass zugeordnet"
      (!f.creditorDebt.id.isEmpty && !f.creditorDebt.claimant.isEmpty && f.creditorDebt.estate == c.estate),
    f.creditorDebt.origin.isEstateLiability,
    .fact "Bestand und geprüfter Umfang der bezeichneten Nachlassverbindlichkeit ist belegt"
      f.creditorDebt.established refs]

def Facts.priorOrdinaryLiability (f : Facts) : Guard :=
  .fact "Käufer haftete diesem Gläubiger im gewöhnlichen Umfang vor der Weiterübertragung"
    f.actualPriorBuyerLiability [releaseBuyerId]

def Facts.completedToCoheirs (f : Facts) (g : SubsequentGroup) : Guard :=
  let p := f.transaction
  let c := p.community.context
  let refs := [releaseBuyerId]
  .all [p.saleQualifies, p.transferredBy c.asOf,
    .check "Erwerbende Miterben sind einzeln und als Gruppe bezeichnet"
      (!g.groupId.isEmpty && !g.actualRecipients.isEmpty && g.actualRecipients.eraseDups.length == g.actualRecipients.length),
    g.transferred.valid p.community p.sale.share p.sale.buyer g.groupId p.transferTime c.asOf refs,
    .fact "Rechtlich einschlägiger Erwerb genau durch diese vorkaufsberechtigten Miterben ist festgestellt"
      g.eligibleAcquisitionByCoheirs refs,
    match g.transferred.tookEffect.time with
    | some t => .all (g.actualRecipients.map (fun person => p.community.memberAt person t refs))
    | none => .fact "Mitgliedschaft der Erwerbenden beim Vollzug ist geprüft" .unknown refs]

def Facts.survives (f : Facts) (d : SurvivingDuty) : Guard :=
  let p := f.transaction
  let c := p.community.context
  let refs := [ownLiabilityId]
  .all [f.creditorScope,
    .check "Eigenverantwortung betrifft denselben Käufer, denselben Gläubiger und dieselbe Verbindlichkeit"
      (d.buyer == p.sale.buyer && d.creditor == f.creditorDebt.claimant && d.debt == f.creditorDebt.id),
    c.observe d.event "Zeitpunkt, in dem die Voraussetzungen der gesonderten Verantwortung vorlagen, ist festgestellt"
      c.asOf refs,
    ordering "Der festgestellte Eintritt der gesonderten Verantwortung liegt ab Abschluss des Anteilskaufs"
      p.sale.contracted.time d.event.time false refs,
    .fact (match d.ground with
      | .administration1978 => "Eigenverantwortung aus ordnungsgemäßer Verwaltung nach § 1978 für diese Position rechtlich geprüft"
      | .payment1979 => "Eigenverantwortung wegen geprüfter Berichtigung nach § 1979 für diese Position rechtlich geprüft"
      | .insolvency1980 => "Eigenverantwortung nach § 1980 für diesen Vorgang und Schaden rechtlich geprüft")
      d.independentLiabilityInThisExtent refs]

def Facts.onwardValid (f : Facts) (n : Preemption.Transfer) : Guard :=
  let p := f.transaction
  let c := p.community.context
  let refs := [onwardId]
  .all [p.saleQualifies, p.transferredBy c.asOf,
    n.valid p.community p.sale.share p.sale.buyer n.recipient p.transferTime c.asOf refs]

def Facts.liberationAfterOnwardTransfer (f : Facts) (n : Preemption.Transfer) : Guard := .all [
  f.onwardValid n,
  .fact "Weiterübertragung erfüllt im bezeichneten Umfang die Voraussetzungen einer Rückübertragung auf Miterben"
    f.onwardTransferCountsAsReacquisitionByCoheirs [onwardId, releaseBuyerId],
  match n.tookEffect.time with
  | some t => f.transaction.community.memberAt n.recipient t [onwardId, releaseBuyerId]
  | none => .fact "Miterbenstellung des weiteren Erwerbers im Vollzugszeitpunkt ist festgestellt" .unknown [onwardId]]

def Facts.findings (f : Facts) : List (Branch String) :=
  let p := f.transaction
  let c := p.community.context
  let s := p.sale
  let originalRelease := f.retransfer.elim (.fact "Wirksame Weiterübertragung auf die Miterben ist geklärt" .unknown [releaseBuyerId])
    (f.completedToCoheirs ·)
  let laterRelease := f.onward.elim .bottom (f.liberationAfterOnwardTransfer ·)
  let release := Guard.any [originalRelease, laterRelease]
  let releaseTime :=
    if originalRelease.established && laterRelease.established then do
      let a ← f.retransfer.bind (·.transferred.tookEffect.time)
      let b ← f.onward.bind (·.tookEffect.time)
      some (min a b)
    else if laterRelease.established then f.onward.bind (·.tookEffect.time)
    else f.retransfer.bind (·.transferred.tookEffect.time)
  let retained := f.surviving.elim (.fact "Eigenverantwortung nach §§ 1978–1980 ist geprüft" .unknown [ownLiabilityId])
    (f.survives ·)
  let retainedAtRelease := Guard.all [retained,
    ordering "Gesonderte Verantwortung bestand spätestens bei Weiterübertragung auf die Miterben"
      (f.surviving.bind (·.event.time)) releaseTime false [ownLiabilityId]]
  let retainedScope := Guard.all [f.creditorScope, p.transferredBy c.asOf,
    .any [f.priorOrdinaryLiability, retained]]
  [branch "buyer-ordinary-estate-debt-liability-released" f.creditorDebt.id
    "Mit Übertragung auf die Miterben wird der Käufer im bezeichneten Umfang von der gewöhnlichen Haftung für die Nachlassverbindlichkeit frei."
    [releaseBuyerId] (.all [f.creditorScope, f.priorOrdinaryLiability, release]) releaseTime,
   branch "buyer-independent-management-liability-survives" f.creditorDebt.id
    "Die gegenüber diesem Nachlassgläubiger gesondert begründete Verantwortung des Käufers nach §§ 1978–1980 bleibt im festgestellten Umfang bestehen."
    [ownLiabilityId] (.all [release, retainedAtRelease]) releaseTime,
   branch "insufficient-estate-rules-apply-correspondingly-to-buyer" s.buyer
    "Für den geprüften Käuferhaftungsausschnitt finden die §§ 1990 und 1991 entsprechende Anwendung."
    [limitationsId] retainedScope] ++
    f.referredLimitation.elim [] (fun l =>
      let limit := Guard.all [retainedScope,
        .fact "Unzulänglichkeit des Nachlasses im Sinn der entsprechenden §-1990-Voraussetzungen ist rechtlich festgestellt"
          l.insufficientEstateForTheCostsUnder1990 [limitationsId]]
      [branch "buyer-may-invoke-insufficiency-in-specified-extent" f.creditorDebt.id
        "Käufer kann für den geprüften Forderungsausschnitt die entsprechend anwendbare Dürftigkeitseinrede erheben."
        [limitationsId] limit,
       branch "buyer-invokes-insufficiency-and-1991-consequences" f.creditorDebt.id
        "Die Ausübung dieser Einrede ist belegt. Ihre konkreten Folgen nach § 1991 sind gesondert festgestellt."
        [limitationsId] (.all [limit, c.observe l.refusalExercised "Einrede des Käufers wurde gegenüber dem konkreten Gläubiger ausgeübt"
            c.asOf [limitationsId],
          .fact "Die entsprechende Folge nach § 1991 ist in dieser Rechtsbeziehung und Reichweite fachlich geklärt"
            l.consequencesUnder1991IndependentlySet [limitationsId]]) l.refusalExercised.time]) ++
    f.onward.elim [] (fun n =>
      let onwardScope := f.onwardValid n
      [branch "buyer-onward-transfer-uses-corresponding-rules" s.share
        "Bei dieser tatsächlichen Weiterübertragung durch den Käufer werden §§ 2033, 2035 und 2036 entsprechend auf den Vorgang bezogen."
        [onwardId] onwardScope n.tookEffect.time,
       branch "onward-contractual-disposition-requires-notarial-form" s.share
        "Der Vertrag über die Weiterverfügung ist nach entsprechendem § 2033 notariell zu beurkunden."
        [onwardId, shareFormId] (.all [onwardScope,
          .fact "Die Weiterverfügung beruht auf einem entsprechenden Vertrag"
            f.onwardIsContractualDisposition [onwardId]]) n.tookEffect.time,
       branch "onward-transferee-may-be-preemption-recipient" n.recipient
        "Der weitere Erwerber ist ab Übertragung der Adressat des in diesem Umfang noch bestehenden Vorkaufsrechts."
        [onwardId, buyerRouteId] (.all [onwardScope,
          match n.tookEffect.time with
          | some t => p.timely t
          | none => .fact "Friststand der Ausübung bei Weiterübertragung festgestellt" .unknown [onwardId]])
        n.tookEffect.time])

def Facts.toPackageCase (f : Facts) : PackageCase :=
  let c := f.transaction.community.context
  packageCase c f.findings
    ["Vorherige Haftung des Käufers, Weiterübertragung, gewöhnliche Freistellung, fortbestehende Eigenverantwortung und die entsprechenden Dürftigkeitseinreden werden getrennt geprüft. Der Käufer wird dabei nicht als Person mit eigener Erbenstellung vorausgesetzt.",
    "Der Beginn der gesonderten Verantwortung kann ab Kaufabschluss vor dem Vollzug liegen. Dass die konkrete Haftung schon zu diesem Zeitpunkt erfüllt war, setzt einen eigenen Rechtsbefund voraus."]

end BuyerLiability

structure EstateItem where
  id : String
  estate : String
  subjectToCommunity : Evidence := .unknown
  deriving Repr

def EstateItem.verified (s : EstateItem) (f : Community) (refs : List String) : Guard := .all [
  .check "Gegenstand ist bestimmt und demselben Nachlass zugeordnet" (!s.id.isEmpty && s.estate == f.context.estate),
  .fact "Gegenstand gehört rechtlich zum gemeinschaftlichen Nachlass im geprüften Zeitraum"
    s.subjectToCommunity refs]

namespace Administration

structure Measure where
  id : String
  initiator : String
  atTime : Tick
  neededForProperAdministration : Evidence := .unknown
  necessaryToPreserve : Evidence := .unknown
  properGivenNature : Evidence := .unknown
  essentialAlteration : Evidence := .unknown
  harmsProtectedUsesFraction : Evidence := .unknown
  affectedAgreed : Evidence := .unknown
  priorRulesInForce : Evidence := .unknown
  equitableForAll : Evidence := .unknown
  deriving Repr

structure Vote where
  member : String
  verdict : Evidence := .unknown
  deriving Repr

structure Ballot where
  onMeasure : String
  event : Observed := {}
  votes : List Vote
  votesComplete : Evidence := .unknown
  deriving Repr

def aggregate (shares : List Fraction) : Fraction :=
  shares.foldl Fraction.add ⟨0, 1⟩

def Ballot.weight (b : Ballot) (f : Community) (t : Tick) : Option (Fraction × Fraction) := do
  let active := f.members.filter (·.activeAt t)
  let shares ← active.mapM (·.share)
  let agreeing := active.filter fun m => b.votes.any fun v => v.member == m.person && v.verdict == .yes
  let support ← agreeing.mapM (·.share)
  some (aggregate support, aggregate shares)

def Ballot.majority (b : Ballot) (f : Community) (m : Measure) : Guard :=
  let refs := [managementRefsId, voteRefId]
  .all [.check "Abstimmung betrifft die bezeichnete Maßnahme" (b.onMeasure == m.id),
    f.context.observe b.event "Beschlussfassung ist erfolgt" f.context.asOf refs,
    .fact "Abgegebene Stimmen sind vollständig festgestellt"
      (if b.votesComplete == .no then .unknown else b.votesComplete) refs,
    match b.event.time with
    | some t =>
      let active := f.members.filter (·.activeAt t)
      let eligible := f.membersKnownAt t refs
      .all [f.active t, f.membersKnownAt t refs,
        .fact "Für alle berücksichtigten Miterben ist ein rechtlich bestimmter Anteil belegt"
          (if active.any (·.shareQualified == .disputed) then .disputed
           else if active.all (·.shareQualified == .yes) then .yes else .unknown) refs,
        .fact "Jede aufgeführte Stimme ist genau einem aktuell stimmberechtigten Miterben zugeordnet"
          (if (b.votes.map Vote.member).eraseDups.length != b.votes.length then .disputed
           else if !eligible.established then .unknown
           else if b.votes.all (fun v => active.any (·.person == v.member)) then .yes else .disputed) refs,
        .fact "Das Stimmverhalten ist für die aufgeführten Personen bekannt"
          (if b.votes.any (·.verdict == .disputed) then .disputed
           else if b.votes.any (·.verdict == .unknown) then .unknown else .yes) refs,
        if !eligible.established then
          .fact "Stimmengewichte können nach Klärung des Beteiligtenkreises verglichen werden" .unknown refs
        else match b.weight f t with
        | some (agreed, total) => .all [
          .fact "Die bezifferten Anteile sind geeignet und decken zusammen den ganzen Nachlassanteil"
            (if active.all (fun a => a.share.any Fraction.wellFormed) && total.denominator > 0 &&
              total.numerator == total.denominator then .yes else .disputed) refs,
          .check s!"Stimmen für die Maßnahme nach Größe der Anteile: {agreed.describe}, mehr als die Hälfte"
            (agreed.denominator < 2 * agreed.numerator)]
        | none => .fact "Die Summe der nach Anteilen gewichteten Stimmen ist bestimmt" .unknown refs]
    | none => .fact "Abstimmungszeit und anteilige Stimmberechtigung sind festgestellt" .unknown refs]

structure UseEnjoyment where
  actor : String
  item : String
  noAdverseEffectsOnOtherMembers : Evidence := .unknown
  equallyQualifiedUse : Evidence := .unknown
  deriving Repr

structure SpecialSuccession where
  ruleId : String
  beneficiary : String
  establishedRule : Observed := {}
  successorAcquired : Observed := {}
  sameRuleAndRelevantSuccessor : Evidence := .unknown
  deriving Repr

inductive CostKind where
  | burden | preservation | administration | commonUse | unrelated | unsettled
  deriving Repr

structure Cost where
  id : String
  party : String
  incurred : Observed := {}
  kind : CostKind := .unsettled
  relatesToCommonItem : Evidence := .unknown
  acceptedUnits : Option Nat := none
  deriving Repr

inductive FruitTag where
  | actualFruits | netIncome
  deriving BEq, Repr

structure Fruits where
  holder : String
  id : String
  tag : FruitTag
  accrual : Observed := {}
  fruitCalculationChecked : Evidence := .unknown
  exclusionLongerThanYear : Evidence := .unknown
  yearEnding : Observed := {}
  coveredYearAndExclusion : Evidence := .unknown
  deriving Repr

structure Facts where
  community : Community
  item : EstateItem
  measure : Measure
  ballot : Option Ballot := none
  use : Option UseEnjoyment := none
  successor : Option SpecialSuccession := none
  cost : Option Cost := none
  fruit : Option Fruits := none
  deriving Repr

def Facts.subjectAt (f : Facts) (t : Tick) (refs : List String) : Guard := .all [
  f.community.active t, f.item.verified f.community refs]

def Facts.managementLimits (f : Facts) : Guard := .all [
  .deny (.fact "Maßnahme würde den Gegenstand wesentlich verändern" f.measure.essentialAlteration [changeBarId]),
  .any [.deny (.fact "Maßnahme beeinträchtigt den geschützten Bruchteil der Nutzungen eines Miterben"
      f.measure.harmsProtectedUsesFraction [impairedYieldId]),
    .fact "Betroffener Miterbe hat der konkreten Beeinträchtigung zugestimmt" f.measure.affectedAgreed [impairedYieldId]]]

def Facts.costScope (f : Facts) (p : Cost) : Guard :=
  let c := f.community.context
  let refs := [managementRefsId, legalCostRefId]
  .all [.check "Konkreter Kostenposten ist bezeichnet" !p.id.isEmpty,
    c.observe p.incurred "Gemeinsame Last oder Kostenposition ist tatsächlich entstanden" c.asOf refs,
    .fact "Posten betrifft den gemeinschaftlichen Gegenstand und die interne Kostentragung" p.relatesToCommonItem refs,
    (match p.kind with
     | .burden | .preservation | .administration | .commonUse => .top
     | .unrelated => .bottom
     | .unsettled => .fact "Einschlägige Art der Last oder Kosten ist bestimmt" .unknown refs),
    match p.incurred.time with
    | some t => .all [f.subjectAt t refs, f.community.memberAt p.party t refs]
    | none => .fact "Mitgliedschaft und Nachlassbezug bei Entstehung der Kosten sind bestimmt" .unknown refs]

def Facts.memberProportion (f : Facts) (party : String) (time : Option Tick) (units : Option Nat) : Option Fraction := do
  let t ← time
  let a ← f.community.members.find? (fun m => m.person == party && m.activeAt t && m.shareQualified == .yes)
  let s ← a.share
  let n ← units
  if s.wellFormed then some ⟨n * s.numerator, s.denominator⟩ else none

def Facts.findings (f : Facts) : List (Branch String) :=
  let c := f.community.context
  let m := f.measure
  let t := m.atTime
  let item := f.item.id
  let base := f.subjectAt t [jointManagementId]
  let chosen := Guard.all [base, .check "Konkrete Maßnahme ist identifiziert" !m.id.isEmpty]
  let actor := f.community.memberAt m.initiator t [cooperationId, emergencyId]
  let moderation := f.managementLimits
  [branch "joint-heirs-administer-estate" item
    "Die Verwaltung des bezeichneten Nachlassgegenstands steht den Erben gemeinschaftlich zu."
    [jointManagementId] base (some t),
   branch "coheir-must-cooperate-with-necessary-proper-management" m.initiator
    "Der bezeichnete Miterbe muss gegenüber den anderen an der für ordnungsmäßige Verwaltung erforderlichen Maßnahme mitwirken."
    [cooperationId] (.all [chosen, actor, .fact "Für ordnungsmäßige Verwaltung ist diese Maßnahme erforderlich"
      m.neededForProperAdministration [cooperationId], moderation]) (some t),
   branch "coheir-may-take-necessary-preservation-alone" m.initiator
    "Der Miterbe kann diese zur Erhaltung des betreffenden Gegenstands notwendige Maßnahme ohne Mitwirkung der übrigen treffen."
    [emergencyId] (.all [chosen, actor, .fact "Die identifizierte Maßnahme ist zur Erhaltung rechtlich notwendig"
      m.necessaryToPreserve [emergencyId]]) (some t),
   branch "fractional-community-administration-rules-apply" item
    "Für diese Verwaltung sind §§ 743, 745, 746 und 748 zu berücksichtigen."
    [managementRefsId] base (some t),
   branch "coheir-can-demand-equitable-administration" m.id
    "Der bezeichnete Miterbe kann eine den gemeinsamen Interessen nach billigem Ermessen entsprechende Regelung der Verwaltung oder Benutzung verlangen."
    [managementRefsId, individualManagementDemandId] (.all [chosen, actor, moderation,
      .deny (.fact "Vereinbarung oder Mehrheitsbeschluss regelt diese Frage schon verbindlich"
        m.priorRulesInForce [individualManagementDemandId]),
      .fact "Gerade diese Regelung entspricht dem Interesse aller Miterben nach billigem Ermessen"
        m.equitableForAll [individualManagementDemandId]]) (some t)] ++
    f.ballot.elim [] (fun b => [branch "weighted-majority-authorizes-proper-administration" m.id
      "Für die ordnungsmäßige Verwaltung oder Benutzung trägt die Mehrheit nach Größe der Anteile den konkreten Beschluss."
      [managementRefsId, voteRefId, changeBarId, impairedYieldId] (.all [chosen, moderation,
        .fact "Maßnahme entspricht der Beschaffenheit des gemeinschaftlichen Gegenstands und ordnungsmäßiger Verwaltung oder Benutzung"
          m.properGivenNature [voteRefId], b.majority f.community m]) b.event.time]) ++
    f.use.elim [] (fun u => [branch "coheir-may-use-without-impairing-shared-use" u.actor
      "Der bezeichnete Miterbe darf den gemeinschaftlichen Gegenstand in diesem Umfang gebrauchen."
      [managementRefsId, useRightRefId] (.all [base, f.community.memberAt u.actor t [useRightRefId],
        .check "Mitgebrauch betrifft genau den bezeichneten Nachlassgegenstand" (u.item == f.item.id),
        .fact "Mitgebrauch der übrigen Miterben wird im geprüften Umfang nicht beeinträchtigt"
          u.noAdverseEffectsOnOtherMembers [useRightRefId],
        .fact "Benutzung steht mit wirksamen Verwaltungsregelungen im Einklang" u.equallyQualifiedUse [useRightRefId]])]) ++
    f.successor.elim [] (fun s => [branch "coheir-management-rule-binds-specific-successor" s.beneficiary
      "Die wirksame Regelung zur Verwaltung oder Benutzung gilt im geprüften Umfang für und gegen den Sondernachfolger."
      [managementRefsId, specialSuccessorId] (.all [base,
        .check "Regelung und Sondernachfolger sind identifizierbar"
          (!s.ruleId.isEmpty && !s.beneficiary.isEmpty),
        c.observe s.establishedRule "Die rechtlich wirksame Regelung wurde zuvor getroffen" c.asOf [specialSuccessorId],
        c.observe s.successorAcquired "Die betreffende Rechtsposition ging wirksam auf den Sondernachfolger über"
          c.asOf [specialSuccessorId],
        ordering "Regelung ist bereits vor der Sondernachfolge getroffen"
          s.establishedRule.time s.successorAcquired.time false [specialSuccessorId],
        .fact "Regelung und Sondernachfolge betreffen dasselbe Recht am bezeichneten Gegenstand"
          s.sameRuleAndRelevantSuccessor [specialSuccessorId]]) s.successorAcquired.time]) ++
    f.cost.elim [] (fun p =>
      let amount := f.memberProportion p.party p.incurred.time p.acceptedUnits
      [branch "coheir-bears-common-costs-in-proportion-to-share" p.id
        (match amount with
         | some a => s!"Der Miterbe trägt für diesen Kostenposten nach seinem Anteil {a.describe} Rechnungseinheiten."
         | none => "Gemeinschaftliche Kosten sind im Verhältnis des Erbteils zu tragen. Der konkrete Betrag bleibt offen.")
        [managementRefsId, legalCostRefId] (f.costScope p) p.incurred.time]) ++
    f.fruit.elim [] (fun p =>
      let r := [managementRefsId, shareFruitRefId, fruitDivisionId]
      let pos := Guard.all [f.community.multipleEstablished, f.item.verified f.community r,
        .check "Ertrag und Berechtigter sind bezeichnet" (!p.id.isEmpty && !p.holder.isEmpty),
        c.observe p.accrual "Früchte oder Reinertrag aus dem konkreten Nachlassgegenstand erfasst" c.asOf r,
        .fact "Art, Zeitraum und Zuordnung des Ertrags sind rechtlich geprüft" p.fruitCalculationChecked r,
        match p.accrual.time with
        | some accrued => f.community.memberAt p.holder accrued r
        | none => .fact "Mitgliedschaft im Zeitpunkt der Ertragserfassung festgestellt" .unknown r]
      [branch "coheir-has-aliquot-fruit-interest" p.holder
        "Dem Miterben gebührt der seinem Erbteil entsprechende Anteil an den Früchten. Teilungszeit und tatsächliche Auszahlung werden gesondert beurteilt."
        [managementRefsId, shareFruitRefId] (.all [pos, .check "Es handelt sich um Früchte" (p.tag == .actualFruits)]),
       branch "fruit-division-deferred-to-partition" item
        "Vor der Auseinandersetzung steht die Teilung der gemeinschaftlichen Früchte noch aus."
        [fruitDivisionId] (.all [pos, f.community.active c.asOf, .check "Es handelt sich um Früchte" (p.tag == .actualFruits)]),
       branch "coheir-may-demand-net-income-on-year-end" p.holder
        "Bei länger als ein Jahr ausgeschlossener Auseinandersetzung kann dieser Miterbe am Jahresende Teilung des Reinertrags verlangen."
        [annualIncomeId] (.all [pos, f.community.active c.asOf,
          .check "Prüfgegenstand ist der Reinertrag" (p.tag == .netIncome),
          .fact "Die Auseinandersetzung war im geltend gemachten Umfang rechtlich für länger als ein Jahr ausgeschlossen"
            p.exclusionLongerThanYear [annualIncomeId],
          c.observe p.yearEnding "Der bezeichnete Jahresschluss ist erreicht" c.asOf [annualIncomeId],
          .fact "Reinertrag, Ausschluss der Auseinandersetzung und Jahresende beziehen sich auf denselben Zeitraum"
            p.coveredYearAndExclusion [annualIncomeId]]) p.yearEnding.time])

def Facts.toPackageCase (f : Facts) : PackageCase :=
  packageCase f.community.context f.findings
    ["Für Zweige mit Stimmengewicht sind die endliche Erbteilsliste und deren genaue Gewichte als rechtlich geprüft vorausgesetzt. Verwaltung im Innenverhältnis und Verfügung über einen Gegenstand werden getrennt geprüft. Teilungszeitpunkt und Höhe des Ertrags sind eigenständige Befunde."]

end Administration

namespace CollectiveActs

structure Receivable where
  id : String
  estate : String
  debtor : String
  includedInUndividedEstate : Evidence := .unknown
  enforceableForThisRequest : Evidence := .unknown
  deriving Repr

def Receivable.checked (a : Receivable) (f : Community) (t : Tick) (refs : List String) : Guard := .all [
  f.active t, .check "Forderung und Verpflichteter sind demselben Nachlass konkret zugeordnet"
    (!a.id.isEmpty && !a.debtor.isEmpty && a.estate == f.context.estate),
  .fact "Die bezeichnete Forderung gehört zum Nachlass" a.includedInUndividedEstate refs,
  .fact "Einschlägigkeit und sonstige Anspruchsvoraussetzungen der konkret verlangten Leistung sind geprüft"
    a.enforceableForThisRequest refs]

inductive RequestKind where
  | forAllHeirs | ownPart | depositForAll | designatedCustodian | unsettled
  deriving BEq, Repr

structure ClaimRequest where
  actor : String
  debtor : String
  claim : String
  mode : RequestKind := .unsettled
  applicableTime : Tick
  eligibleForDeposit : Evidence := .unknown
  legallyDesignatedCustodian : Evidence := .unknown
  custodyAppointment : Observed := {}
  deriving Repr

structure Performance where
  obligor : String
  claim : String
  event : Observed := {}
  representedAsCollective : List String
  qualifiedPerformanceToThesePersons : Evidence := .unknown
  deriving Repr

structure ItemDisposition where
  subject : String
  purportedTransfer : Observed := {}
  representedAsCollective : List String
  qualifiedCooperationOfNamedPersons : Evidence := .unknown
  otherwiseLawful : Evidence := .unknown
  deriving Repr

structure Offset where
  debtor : String
  claim : String
  counterclaim : String
  againstOnlyMember : String
  assertedAt : Observed := {}
  personallyAgainstOnlyThisMember : Evidence := .unknown
  deriving Repr

structure Facts where
  community : Community
  item : EstateItem
  receivable : Receivable
  request : Option ClaimRequest := none
  performance : Option Performance := none
  disposition : Option ItemDisposition := none
  offset : Option Offset := none
  deriving Repr

def Facts.requestScope (f : Facts) (q : ClaimRequest) : Guard :=
  let refs := [requestForAllId, depositId, custodianId]
  .all [f.receivable.checked f.community q.applicableTime refs,
    .check "Vorgebrachtes Leistungsverlangen betrifft diese Forderung und ihren Verpflichteten"
      (q.claim == f.receivable.id && q.debtor == f.receivable.debtor),
    f.community.memberAt q.actor q.applicableTime refs]

def Facts.findings (f : Facts) : List (Branch String) :=
  let c := f.community.context
  let a := f.receivable
  [branch "estate-debt-performed-collectively" a.id
    "Der Verpflichtete kann die hier geprüfte Nachlassforderung im gewöhnlichen Leistungsweg nur an alle Erben gemeinschaftlich erfüllen."
    [collectivePerformanceId] (a.checked f.community c.asOf [collectivePerformanceId])] ++
    f.request.elim [] (fun q =>
      let base := f.requestScope q
      let action := fun tag => if q.mode == .unsettled then
        Guard.fact "Gerade verlangter Leistungs- oder Hinterlegungsweg ist bestimmt" .unknown [requestForAllId]
        else .check "Der bezeichnete Rechtsweg wurde gewählt" (q.mode == tag)
      [branch "coheir-may-demand-performance-to-all" q.actor
        "Der einzelne Miterbe kann die Leistung an sämtliche Erben gemeinschaftlich verlangen."
        [requestForAllId] (.all [base, action .forAllHeirs]),
       branch "coheir-may-not-demand-performance-to-self-alone" q.actor
        "Der einzelne Miterbe kann aus dieser gemeinschaftlichen Forderung keine allein an ihn gerichtete Leistung verlangen."
        [requestForAllId] (.all [base, action .ownPart]),
       branch "coheir-may-demand-deposit-for-all" q.actor
        "Der Miterbe kann die Hinterlegung der geeigneten Sache für alle Erben verlangen."
        [depositId] (.all [base, action .depositForAll,
          .fact "Sache eignet sich im Rechtssinne zur Hinterlegung" q.eligibleForDeposit [depositId]]),
       branch "coheir-may-demand-delivery-to-court-appointed-custodian" q.actor
        "Der Miterbe kann Ablieferung an einen gerichtlich zu bestellenden Verwahrer verlangen."
        [custodianId] (.all [base, action .designatedCustodian,
          .deny (.fact "Sache eignet sich zur Hinterlegung" q.eligibleForDeposit [custodianId])]),
       branch "custodian-appointed-for-individual-delivery" q.actor
        "Bestellung des einschlägigen gerichtlichen Verwahrers ist für diese Ablieferung belegt."
        [custodianId] (.all [base, action .designatedCustodian,
          .deny (.fact "Sache eignet sich zur Hinterlegung" q.eligibleForDeposit [custodianId]),
          c.observe q.custodyAppointment "Gericht hat den Verwahrer tatsächlich bestellt" c.asOf [custodianId],
          .fact "Bestellung erfasst gerade diese Ablieferung und Sache" q.legallyDesignatedCustodian [custodianId]]) q.custodyAppointment.time]) ++
    f.performance.elim [] (fun p =>
      let refs := [collectivePerformanceId]
      [branch "estate-debt-actual-collective-performance" a.id
        "Leistung an sämtliche Erben in der geprüften rechtlich zurechenbaren Form ist belegt."
        refs (.all [.check "Leistung stammt vom bezeichneten Verpflichteten und betrifft diese Forderung"
            (p.obligor == a.debtor && p.claim == a.id),
          c.observe p.event "Konkrete Leistung wurde erbracht" c.asOf refs,
          .fact "Leistung ist den erfassten Berechtigten in dieser Form rechtlich zuzurechnen" p.qualifiedPerformanceToThesePersons refs,
          match p.event.time with
          | some t => .all [a.checked f.community t refs, f.community.allRepresented p.representedAsCollective t refs]
          | none => .fact "Leistung und tatsächlicher Empfängerkreis sind einem Zeitpunkt zugeordnet" .unknown refs]) p.event.time]) ++
    f.disposition.elim [] (fun p =>
      let refs := [jointDispositionId]
      [branch "disposition-over-estate-item-must-be-joint" f.item.id
        "Eine Verfügung über den bezeichneten Nachlassgegenstand setzt gemeinschaftliche Mitwirkung der Erben voraus."
        refs (.all [f.community.active c.asOf, f.item.verified f.community refs]),
       branch "joint-disposition-over-estate-item-observed" f.item.id
        "Der bezeichnete Nachlassgegenstand wurde im geprüften Maßstab gemeinschaftlich wirksam verfügt."
        refs (.all [f.item.verified f.community refs,
          .check "Verfügung betrifft genau diesen gemeinschaftlichen Gegenstand" (p.subject == f.item.id),
          c.observe p.purportedTransfer "Verfügung über diesen Gegenstand ist belegt" c.asOf refs,
          .fact "Mitwirkung oder Vertretung der bezeichneten Personen rechtlich wirksam"
            p.qualifiedCooperationOfNamedPersons refs,
          .fact "Die sonstigen Voraussetzungen des Verfügungsgeschäfts sind geprüft" p.otherwiseLawful refs,
          match p.purportedTransfer.time with
          | some t => f.community.allRepresented p.representedAsCollective t refs
          | none => .fact "Gegenstandsverfügung und Kreis Berechtigter sind demselben Zeitpunkt zugeordnet" .unknown refs])
        p.purportedTransfer.time]) ++
    f.offset.elim [] (fun o =>
      let refs := [setoffBarId]
      [branch "setoff-with-claim-against-single-coheir-barred" o.counterclaim
         "Eine Aufrechnung mit dieser Gegenforderung nur gegen den einzelnen Miterben ist gegenüber der Nachlassforderung ausgeschlossen."
         refs (.all [.check "Aufrechnung betrifft dieselbe Nachlassforderung und denselben Schuldner"
            (o.debtor == a.debtor && o.claim == a.id && !o.counterclaim.isEmpty),
           c.observe o.assertedAt "Aufrechnung gegen diese Forderung ist geltend gemacht" c.asOf refs,
           .fact "Die Gegenforderung richtet sich persönlich nur gegen den bezeichneten Miterben"
             o.personallyAgainstOnlyThisMember refs,
           match o.assertedAt.time with
           | some t => .all [a.checked f.community t refs, f.community.memberAt o.againstOnlyMember t refs]
           | none => .fact "Forderungen und betroffener Miterbe im Aufrechnungszeitpunkt festgestellt" .unknown refs])
         o.assertedAt.time])

def Facts.toPackageCase (f : Facts) : PackageCase :=
  packageCase f.community.context f.findings
    ["Anspruch, Geltendmachung durch einen Miterben für alle, tatsächlich empfangene Leistung, gemeinschaftliche Verfügung und Aufrechnung sind getrennte Befunde. Hinterlegung und Ablieferung an einen gerichtlichen Verwahrer sind rechtlich unterschiedliche Wege."]

end CollectiveActs

namespace Replacement

inductive LossKind where
  | destruction | deterioration | taking
  deriving Repr

inductive Basis where
  | exerciseOfEstateRight (right : EstateItem) (actuallyObtainedByRight : Evidence)
  | compensationForLoss (object : EstateItem) (kind : LossKind) (loss : Observed) (causallyCompensates : Evidence)
  | transactionRelatingToEstate (transaction : Observed) (relationToEstate : Evidence)
  | unrelated
  | unsettled
  deriving Repr

inductive AcquisitionKind where
  | materialOrOtherRight
  | receivable (debtor : String)
  | unsettled
  deriving Repr

structure Asset where
  id : String
  estate : String
  acquired : Observed := {}
  kind : AcquisitionKind := .unsettled
  acquisitionLawfullyEstablished : Evidence := .unknown
  deriving Repr

structure DebtorRelation where
  debtor : String
  claim : String
  estate : String
  knowledge : InheritanceRecovery.Debtor.Knowledge := .unsettled
  deriving Repr

structure Facts where
  community : Community
  asset : Asset
  basis : Basis
  debtor : Option DebtorRelation := none
  deriving Repr

def Facts.attributed (f : Facts) : Guard :=
  let c := f.community.context
  let p := f.asset
  let refs := [surrogateId]
  .all [f.community.multipleEstablished,
    .check "Erworbener Gegenstand und Nachlass sind identifiziert" (!p.id.isEmpty && p.estate == c.estate),
    c.observe p.acquired "Der konkrete neue Gegenstand oder das Recht wurde erworben" c.asOf refs,
    .fact "Wirksamer Erwerb des konkreten Gegenstands und seine beteiligten Personen sind rechtlich belegt"
      p.acquisitionLawfullyEstablished refs,
    (match p.acquired.time with
     | some t => f.community.active t
     | none => .fact "Erbengemeinschaft bestand beim Erwerb im betrachteten Umfang" .unknown refs),
    match f.basis with
    | .exerciseOfEstateRight e v => .all [e.verified f.community refs,
      .fact "Der Erwerb beruht gerade auf diesem zum Nachlass gehörenden Recht" v refs]
    | .compensationForLoss e kind event v => .all [e.verified f.community refs,
      c.observe event (match kind with
        | .destruction => "Nachlassgegenstand wurde zerstört"
        | .deterioration => "Nachlassgegenstand wurde beschädigt"
        | .taking => "Nachlassgegenstand wurde entzogen") c.asOf refs,
      ordering "Schädigung, Zerstörung oder Entziehung liegt ab Erwerb des Ersatzes nicht später"
        event.time p.acquired.time false refs,
      .fact "Der Erwerb stellt gerade den rechtlich zugeordneten Ersatz für diesen Vorgang dar" v refs]
    | .transactionRelatingToEstate event v => .all [
      c.observe event "Rechtsgeschäft mit Bezug zu diesem Nachlass ist belegt" c.asOf refs,
      ordering "Rechtsgeschäft liegt spätestens beim Erwerb seines Gegenstands vor" event.time p.acquired.time false refs,
      .fact "Gerade dieses Rechtsgeschäft bezieht sich rechtlich auf den Nachlass und führte zu diesem Erwerb" v refs]
    | .unrelated => .bottom
    | .unsettled => .fact "Gesetzlicher Erwerbsgrund für die Zuordnung zum Nachlass ist bestimmt" .unknown refs]

def Facts.receivableBusiness (f : Facts) : Guard := .all [f.attributed,
  (match f.asset.kind with
   | .receivable d => .check "Schuldner der Surrogatforderung ist bezeichnet" !d.isEmpty
   | .materialOrOtherRight => .bottom
   | .unsettled => .fact "Durch das Rechtsgeschäft erworbener Gegenstand ist eine Forderung" .unknown [debtorRefId]),
  match f.basis with
  | .transactionRelatingToEstate _ _ => .top
  | .unsettled => .fact "Erwerb gerade durch ein nachlassbezogenes Rechtsgeschäft festgestellt" .unknown [debtorRefId]
  | _ => .bottom]

def Facts.knownBy (f : Facts) (q : DebtorRelation) (t : Tick) : Guard :=
  let refs := [debtorRefId, "bgb.2019.2.1.debtor-knowledge-of-estate-attribution"]
  match q.knowledge with
  | .learned e .yes =>
    if e.occurred != .yes then gap "Erste tatsächliche Kenntnis dieser Zuordnung festgestellt" e.occurred refs
    else match e.time, f.asset.acquired.time with
      | some atTime, some created =>
        if created ≤ atTime then e.byTime "Schuldner erlangte tatsächliche Kenntnis der Zuordnung zur Erbschaft" t refs
        else .fact "Kenntniszeit geht Entstehen der bezeichneten Surrogatforderung voraus" .disputed refs
      | _, _ => .fact "Erwerb und tatsächliche Kenntnis sind zeitlich zugeordnet" .unknown refs
  | .learned _ e | .noneThrough _ e => match q.knowledge with
    | .noneThrough limit .yes => if t ≤ limit then .bottom else gap "Nach Ende des Kenntnisdossiers fehlt ein Befund" .unknown refs
    | _ => gap "Kenntnis zur konkreten Forderung ist tatsächlich festgestellt" e refs
  | .unsettled => gap "Kenntnis der konkreten Forderungszuordnung ist offen" .unknown refs
  | .disputed => gap "Kenntnis der konkreten Forderungszuordnung ist widersprüchlich" .disputed refs

def Facts.findings (f : Facts) : List (Branch String) :=
  let p := f.asset
  let t := f.community.context.asOf
  let b := f.receivableBusiness
  [branch "new-asset-belongs-to-joint-estate-by-replacement" p.id
    "Der aufgrund des Nachlassrechts, als Ersatz oder durch das nachlassbezogene Rechtsgeschäft erworbene Gegenstand gehört zum Nachlass."
    [surrogateId] f.attributed p.acquired.time,
   branch "commercial-surrogate-claim-subject-to-2019-debtor-rules" p.id
    "Auf die nachlassbezogen rechtsgeschäftlich erworbene Forderung finden die Regeln des § 2019 Abs. 2 einschließlich der entsprechenden Schuldnerschutzvorschriften Anwendung."
    [debtorRefId, "bgb.2019.2.1.corresponding-debtor-defenses"] b p.acquired.time] ++
    f.debtor.elim [] (fun q =>
      let identified := Guard.all [b,
        .check "Kenntnisbeleg betrifft dieselbe Forderung und denselben Nachlass"
          (q.claim == p.id && q.estate == p.estate),
        match p.kind with
        | .receivable debtor => .check "Beleg betrifft den Schuldner gerade dieser Forderung" (debtor == q.debtor)
        | _ => .bottom]
      let known := f.knownBy q t
      [branch "joint-estate-debtor-must-recognize-attribution" q.debtor
        "Schuldner muss die Zugehörigkeit gerade dieser Forderung zum Nachlass nach Kenntniserlangung gegen sich gelten lassen."
        [debtorRefId, "bgb.2019.2.1.debtor-knowledge-of-estate-attribution"]
        (.all [identified, known]),
       branch "joint-estate-claim-attribution-not-opposable-before-knowledge" q.debtor
        "Schuldner muss die Zugehörigkeit gerade dieser Forderung vor Kenntniserlangung nicht gegen sich gelten lassen."
        [debtorRefId, "bgb.2019.2.1.debtor-knowledge-of-estate-attribution"] (.all [identified, .deny known])])

def Facts.toPackageCase (f : Facts) : PackageCase :=
  packageCase f.community.context f.findings
    ["Erwerbsgrund, Zuordnung des Gegenstands und relative Wirkung gegenüber dem Schuldner sind getrennte Fragen. Die entsprechenden Einzelwirkungen aus §§ 406–408 setzen eigene rechtlich geprüfte Vorgänge voraus."]

end Replacement

namespace Examples

private def context (id details : String) (asOf : Tick := 100) : Estate :=
  ⟨id, details, "E", "Nachlass N", 3, asOf, .yes, .yes⟩
private def member (person : String) (part : Nat) : Member := {
  person, heirAtFall := .yes, fromTime := 3, through := 200,
  memberDuringWindow := .yes, outsideWindow := .no, share := some ⟨part, 5⟩, shareQualified := .yes }
private def ars := member "A" 3
private def ber := member "B" 1
private def cec := member "C" 1
private def allMembers := ["A", "B", "C"]
private def estate (id details : String) (asOf : Tick := 100) : Community :=
  ⟨context id details asOf, [ars, ber, cec], .yes, .yes, .undividedThrough 200 .yes⟩
private def thing : EstateItem := ⟨"Grundstück X", "Nachlass N", .yes⟩

private def heirCommunity := estate "E2032-several-heirs-and-undivided-estate"
  "Beim Erbfall sind A, B und C Erben. Der Nachlass ist nachweislich noch nicht auseinandergesetzt."
private def soleHeir : Community := {
  estate "E2032-only-one-heir-in-verified-roster" "Die vollständige Akte weist nur A als Erben aus." with
  members := [ars] }
private def furtherHeirOpen : Community := {
  estate "E2032-second-heir-currently-unsettled"
    "A ist Erbe. Ob B neben A berufen ist, steht noch nicht fest. Die Unsicherheit betrifft die Erbenstellung beim Erbfall." with
  members := [ars, { ber with heirAtFall := .unknown }] }
private def afterPartition : Community := {
  estate "E2032-after-completed-partition"
    "Die ursprüngliche Erbengemeinschaft bestand tatsächlich. Die einschlägige Auseinandersetzung ist bei t=80 vollzogen." with
  division := .completed (.at 80) .yes }
private def contradictoryContinuity : Community := {
  estate "E2032-one-current-participant-conflicts-with-claimed-continuity"
    "Beim Erbfall gab es drei Erben. Die vollständige spätere Akte nennt bei Bewertung nur noch einen Beteiligten und bescheinigt gleichzeitig eine weiterhin bestehende ungeteilte Erbengemeinschaft." with
  members := [ars, { ber with through := 50 }, { cec with through := 50 }] }

private def deed : Shares.Deed := ⟨"A", "D", "Nachlass N", .estateShare "Anteil A", .at 15, .yes⟩
private def deedCommunity (id description : String) := estate id description
private def ownShare := deed.toPackageCase (deedCommunity "E2033-own-estate-share-disposition"
  "A verfügt mit notarieller Beurkundung des Vertrags über seinen Anteil an der gesamten Erbschaft.")
private def notNotarized := ({ deed with notarized := .no } : Shares.Deed).toPackageCase
  (deedCommunity "E2033-absence-of-notarial-form" "Der Vertrag über die Erbteilsverfügung ist nur mündlich geschlossen.")
private def singularShare := ({ deed with target := .fractionOfItem thing.id } : Shares.Deed).toPackageCase
  (deedCommunity "E2033-individual-fraction-of-estate-item"
    "A will nur über einen vermeintlichen Anteil am einzelnen Nachlassgrundstück verfügen. Die notarielle Mitwirkung ändert diesen Gegenstand nicht.")

private def sale : Preemption.Sale := ⟨"A", "D", "Anteil A", "Nachlass N", .at 12, .yes, .yes⟩
private def transfer : Preemption.Transfer := ⟨sale.share, sale.estate, sale.seller, sale.buyer, .at 34, .yes⟩
private def saleNotice : Preemption.Notice := ⟨sale.seller, "B", sale.share, .at 19, .yes⟩
private def noticeOfTransfer : Preemption.Notice := ⟨sale.seller, "B", sale.share, .at 36, .yes⟩
private def exercise (actor opponent : String) (when : Tick) : Preemption.Exercise :=
  ⟨actor, opponent, sale.share, .at when, .yes, .yes⟩
private def preempt (id description : String) (asOf : Tick := 100) : Preemption.Facts := {
  community := estate id description asOf
  sale
  beneficiary := "B"
  completion := .recorded transfer
  contractNotice := .notice saleNotice
  originalRightStillHeld := .yes
  twoMonthPeriod := ⟨some 19, some 82, .yes⟩ }
private def buyerAfterTransfer : Preemption.Facts := {
  preempt "E2035-buyer-route-after-share-transfer"
    "A verkauft seinen Anteil an D. B kennt seit t=19 den Kaufinhalt. Übertragung bei t=34, Benachrichtigung t=36 und Ausübung gegenüber D bei t=40." with
  transferNotification := some noticeOfTransfer
  notificationUnverzueglich := .yes
  exercise := some (exercise "B" "D" 40) }
private def sellerBeforeTransfer : Preemption.Facts := {
  preempt "E2034-exercise-against-selling-coheir-before-transfer"
    "Der Verkauf ist abgeschlossen und B hat ein Vorkaufsrecht. Bei Bewertung t=32 lag noch keine Übertragung vor. B hat bei t=29 gegenüber A ausgeübt." 32 with
  exercise := some (exercise "B" "A" 29) }
private def coheirBuyer : Preemption.Facts := {
  preempt "E2034-sale-to-coheir"
    "A verkauft seinen Anteil an C, der bereits Miterbe ist. Eine Übertragung hat noch nicht stattgefunden." with
  sale := { sale with buyer := "C", buyerOutsideCoheirs := .no }
  completion := .noTransferThrough 100 .yes }
private def contradictoryBuyer : Preemption.Facts := {
  preempt "E2034-coheir-registration-conflicts-with-outsider-evidence"
    "C ist beim Verkauf nachweislich weiterhin Miterbe. Die Kaufakte bezeichnet C gleichzeitig als Dritten." with
  sale := { sale with buyer := "C" }
  completion := .noTransferThrough 100 .yes }
private def partialRoster : Preemption.Facts := {
  sellerBeforeTransfer with
  community := { (estate "E2034-verified-outsider-despite-incomplete-roster"
      "Verkauf an D und dessen Drittkäuferstatus sind eigenständig belegt. Die Liste weiterer Miterben ist offen." 32) with
    rosterCompleteForCheckedWindow := .unknown } }
private def sellerAfterTransfer : Preemption.Facts := {
  preempt "E2035-seller-is-wrong-recipient-after-transfer"
    "B erklärt die Ausübung bei t=50 nur gegenüber A. Der verkaufte Anteil war bereits bei t=34 übertragen." with
  exercise := some (exercise "B" "A" 50) }
private def transferOpen : Preemption.Facts := {
  preempt "E2035-transfer-timing-open"
    "Der Verkauf ist belegt. Ob die Übertragung wirksam vollzogen wurde und damit der Empfänger gewechselt hat, ist nicht geklärt." with
  completion := .unsettled }
private def wrongTransferEvidence : Preemption.Facts := {
  preempt "E2035-other-share-transfer-does-not-establish-seller-recipient"
    "Der Verkauf des Anteils A ist belegt. Der vorgelegte Übertragungsnachweis betrifft aber einen anderen Erbteil. Ob Anteil A übertragen wurde, ist ungeklärt." with
  completion := .recorded { transfer with share := "Anderer Anteil" } }
private def inheritedPreemption : Preemption.Facts := {
  preempt "E2034-inherited-preemption-retains-original-notice-anchor"
    "B erhielt die Vertragsmitteilung bei t=19. Das Vorkaufsrecht ging bei t=55 auf F über. F übt entsprechend der ursprünglichen Frist bei t=64 gegenüber D aus." with
  succession := some ⟨"B", "F", .at 55, .yes⟩
  exercise := some (exercise "F" "D" 64) }
private def elapsedPreemption : Preemption.Facts := {
  preempt "E2034-exercise-at-first-after-deadline"
    "Die rechtlich berechnete Frist ab der Vertragsmitteilung ist bei t=82 abgelaufen. Die eigene Ausübung geht erst zu diesem Zeitpunkt beim richtigen Empfänger zu." with
  exercise := some (exercise "B" "D" 82) }
private def beforeNotice : Preemption.Facts := {
  preempt "E2034-exercise-before-contract-notice"
    "B erklärt die Ausübung bei t=14 nach Verkauf und vor dem erstmaligen Zugang ordnungsgemäßer Vertragsmitteilung bei t=19." with
  twoMonthPeriod := {}
  exercise := some (exercise "B" "A" 14) }
private def noticeToWrongPerson : Preemption.Facts := {
  preempt "E2034-irrelevant-notice-keeps-exercise-period-open"
    "Der vorgelegte Beleg betrifft eine Nachricht an D selbst. Ob und wann die erste zum konkreten Vorkaufsrecht gehörige Vertragsmitteilung an B zuging, ist offen." with
  contractNotice := .notice { saleNotice with deliveredTo := "D" }
  exercise := some (exercise "B" "D" 40) }
private def expiredBeforeTransfer : Preemption.Facts := {
  preempt "E2035-preemption-period-expired-before-share-transfer"
    "Die Vorkaufsfrist ist ab t=82 abgelaufen. Der Vollzug bei t=91 ändert den gesetzlichen Erklärungsempfänger, lässt aber ein schon abgelaufenes Recht nicht erst dann erlöschen." with
  completion := .recorded { transfer with tookEffect := .at 91 }
  exercise := some (exercise "B" "D" 95) }

private def claimDebt : Debt := ⟨"Nachlassschuld N1", "Nachlass N", "A", "G", .decedent, .yes⟩
private def handback := Preemption.Transfer.mk sale.share sale.estate "D" "Miterbengruppe B+C" (.at 60) .yes
private def release (id details : String) : BuyerLiability.Facts := {
  transaction := preempt id details
  creditorDebt := claimDebt
  actualPriorBuyerLiability := .yes
  retransfer := some ⟨"Miterbengruppe B+C", ["B", "C"], handback, .yes⟩ }
private def buyerReleased := release "E2036-buyer-released-after-transfer-to-coheirs"
  "D haftete für die bezeichnete Forderung gegenüber G. D überträgt den erworbenen Anteil wirksam auf die Miterben B und C."
private def continued : BuyerLiability.Facts := {
  release "E2036-own-management-liability-survives-and-limitation"
    "Die gewöhnliche Käuferhaftung endet mit Übertragung auf B und C. Eine eigenständige Verantwortung gegenüber G wegen der Nachlassverwaltung bei t=48 und anschließende Dürftigkeitseinrede sind rechtlich geprüft." with
  surviving := some ⟨"D", claimDebt.claimant, claimDebt.id, .administration1978, .at 48, .yes⟩
  referredLimitation := some ⟨.yes, .at 70, .yes⟩ }
private def onlyOwnResponsibility : BuyerLiability.Facts := {
  release "E2036-management-liability-without-prior-ordinary-liability"
    "Gewöhnliche Käuferhaftung für die bezeichnete Verbindlichkeit ist im erfassten Umfang ausgeschlossen. Eine eigene Haftung aus der Nachlassverwaltung bei t=48 und die spätere Weiterübertragung auf die Miterben sind belegt." with
  actualPriorBuyerLiability := .no
  surviving := some ⟨"D", claimDebt.claimant, claimDebt.id, .administration1978, .at 48, .yes⟩ }
private def beforeOriginalTransfer : BuyerLiability.Facts := {
  release "E2036-management-liability-between-purchase-and-transfer"
    "Kaufvertrag bei t=12, Vollzug bei t=34. Der Eintritt der eigenständigen Verantwortung des Käufers gegen G ist schon bei t=24 rechtlich bestätigt." with
  surviving := some ⟨"D", claimDebt.claimant, claimDebt.id, .administration1978, .at 24, .yes⟩ }
private def afterRetransfer : BuyerLiability.Facts := {
  release "E2036-later-management-liability-does-not-survive-earlier-transfer"
    "Übertragung auf die Miterben bei t=60. Die bezeichnete Haftung entsteht erst bei t=70 und konnte bei t=60 noch nicht bestehen." with
  surviving := some ⟨"D", claimDebt.claimant, claimDebt.id, .administration1978, .at 70, .yes⟩ }
private def transferNotProven : BuyerLiability.Facts := {
  release "E2036-exercise-without-coheir-transfer"
    "Das Vorkaufsrecht wurde in den erfassten Verfahrensdaten ausgeübt. Ein Vollzug der Erbteilsübertragung auf die Miterben ist offen." with
  retransfer := none }
private def onward : BuyerLiability.Facts := {
  release "E2037-original-buyer-onward-to-new-third-party"
    "Nach bereits seit t=34 wirksamem Erwerb überträgt der Käufer D seinen Anteil bei t=71 auf einen weiteren Dritten T." with
  retransfer := none
  onward := some ⟨sale.share, sale.estate, "D", "T", .at 71, .yes⟩
  onwardIsContractualDisposition := .yes
  onwardTransferCountsAsReacquisitionByCoheirs := .no }
private def onwardToCoheir : BuyerLiability.Facts := {
  release "E2037-analogous-release-on-transfer-to-eligible-coheir"
    "D überträgt den Anteil bei t=72 auf B. Für diesen Erwerb durch den verbliebenen Berechtigten sind die Voraussetzungen des entsprechenden §2036 geprüft." with
  retransfer := none
  onward := some ⟨sale.share, sale.estate, "D", "B", .at 72, .yes⟩
  onwardTransferCountsAsReacquisitionByCoheirs := .yes }

private def ordinaryMeasure : Administration.Measure := {
  id := "Maßnahme A"
  initiator := "A"
  atTime := 27
  neededForProperAdministration := .yes
  necessaryToPreserve := .no
  properGivenNature := .yes
  essentialAlteration := .no
  harmsProtectedUsesFraction := .no
  affectedAgreed := .no
  priorRulesInForce := .no
  equitableForAll := .yes }
private def management (id description : String) : Administration.Facts :=
  ⟨estate id description, thing, ordinaryMeasure, none, none, none, none, none⟩
private def votes (voters : List Administration.Vote) : Administration.Ballot :=
  ⟨ordinaryMeasure.id, .at 28, voters, .yes⟩
private def majorityInWeight : Administration.Facts := {
  management "E2038-majority-by-weights-not-headcount"
    "A mit drei Fünfteln stimmt für eine ordnungsgemäße, nicht umgestaltende Maßnahme. B und C mit zusammen zwei Fünfteln votieren dagegen." with
  ballot := some (votes [⟨"A", .yes⟩, ⟨"B", .no⟩, ⟨"C", .no⟩]) }
private def headCountInsufficient : Administration.Facts := {
  management "E2038-headcount-majority-is-insufficient"
    "B und C mit zusammen zwei Fünfteln stimmen für die Maßnahme. A mit drei Fünfteln stimmt dagegen." with
  ballot := some (votes [⟨"A", .no⟩, ⟨"B", .yes⟩, ⟨"C", .yes⟩]) }
private def preservesByOne : Administration.Facts := {
  management "E2038-necessary-preservation-by-one"
    "Die rechtlich notwendige Sicherungsmaßnahme für das Grundstück kann A im Erhaltungsinteresse allein ergreifen." with
  measure := { ordinaryMeasure with necessaryToPreserve := .yes } }
private def essentialChange : Administration.Facts := {
  management "E2038-majority-cannot-impose-essential-change"
    "Alle bekannten Stimmen befürworten die Maßnahme. Der Gegenstand würde dadurch wesentlich verändert." with
  measure := { ordinaryMeasure with essentialAlteration := .yes }
  ballot := some (votes [⟨"A", .yes⟩, ⟨"B", .yes⟩, ⟨"C", .yes⟩]) }
private def possibilityOpen : Administration.Facts :=
  let f := management "E2038-majority-open-while-member-window-unsettled"
    "A hat drei Fünftel und stimmt zu. Die Mitgliedschaft von C bei Beschlussfassung ist ungeklärt, auch wenn die drei Personen beim Erbfall Erben waren."
  { f with
    community := { f.community with members := [ars, ber, { cec with memberDuringWindow := .unknown }] }
    ballot := some (votes [⟨"A", .yes⟩, ⟨"B", .no⟩]) }
private def managementRights : Administration.Facts := {
  management "E2038-use-costs-and-onward-administration-rule"
    "A nutzt das Grundstück ohne Beeinträchtigung des Mitgebrauchs und im Einklang mit der Regelung. Ein Sondernachfolger ist nachgewiesen. Gemeinschaftliche Kosten von 70 Einheiten sind entstanden." with
  use := some ⟨"A", thing.id, .yes, .yes⟩
  successor := some ⟨"Verwaltungsregelung R", "Nachfolger N", .at 18, .at 51, .yes⟩
  cost := some ⟨"Erhaltungskosten", "A", .at 29, .preservation, .yes, some 70⟩ }
private def fruitsBeforePartition : Administration.Facts := {
  management "E2038-fruits-allocated-division-later"
    "Früchte wurden im laufenden Jahr tatsächlich gezogen. Es liegt bei Bewertung noch keine Auseinandersetzung vor." with
  fruit := some ⟨"A", "Früchte F", .actualFruits, .at 65, .yes, .no, .absent, .no⟩ }
private def excludedForYear : Administration.Facts := {
  management "E2038-annual-net-income-when-partition-excluded"
    "Die Auseinandersetzung ist rechtlich für länger als ein Jahr ausgeschlossen. Der Jahresschluss und der zugehörige Reinertrag sind rechtlich festgestellt." with
  fruit := some ⟨"A", "Reinertrag R", .netIncome, .at 65, .yes, .yes, .at 88, .yes⟩ }
private def practicalDelay : Administration.Facts := {
  management "E2038-delay-alone-does-not-give-annual-net-income"
    "Die Miterben haben seit über einem Jahr faktisch nicht geteilt. Ein rechtlicher Ausschluss der Auseinandersetzung ist ausdrücklich verneint." with
  fruit := some ⟨"A", "Reinertrag R", .netIncome, .at 65, .yes, .no, .at 88, .yes⟩ }

private def claim : CollectiveActs.Receivable := ⟨"Nachlassforderung F", "Nachlass N", "S", .yes, .yes⟩
private def collective (id description : String) : CollectiveActs.Facts :=
  ⟨estate id description, thing, claim, none, none, none, none⟩
private def request (mode : CollectiveActs.RequestKind) : CollectiveActs.ClaimRequest :=
  ⟨"A", claim.debtor, claim.id, mode, 32, .unknown, .unknown, .absent⟩
private def allHeirs : CollectiveActs.Facts := {
  collective "E2039-one-demands-for-all-and-collective-performance"
    "A verlangt die Leistung für alle Erben. S leistet bei t=60 an den vollständig belegten Kreis." with
  request := some (request .forAllHeirs)
  performance := some ⟨claim.debtor, claim.id, .at 60, allMembers, .yes⟩ }
private def ownPart : CollectiveActs.Facts := {
  collective "E2039-coheir-may-not-demand-own-payment"
    "A verlangt eine Zahlung nur an sich. Der Verpflichtete zahlt tatsächlich nur an A und damit nicht an den vollständigen Erbenkreis." with
  request := some (request .ownPart)
  performance := some ⟨claim.debtor, claim.id, .at 60, ["A"], .yes⟩ }
private def deposit : CollectiveActs.Facts := {
  collective "E2039-coheir-demands-deposit-for-all"
    "A verlangt Hinterlegung einer rechtlich dafür geeigneten Sache für sämtliche Miterben." with
  request := some { request .depositForAll with eligibleForDeposit := .yes } }
private def custody : CollectiveActs.Facts := {
  collective "E2039-delivery-to-court-appointed-custodian"
    "Die zu leistende Sache eignet sich nicht zur Hinterlegung. A verlangt die Ablieferung an einen gerichtlich zu bestellenden Verwahrer. Bestellung bei t=62." with
  request := some { request .designatedCustodian with
    eligibleForDeposit := .no, legallyDesignatedCustodian := .yes, custodyAppointment := .at 62 } }
private def depositEligibilityOpen : CollectiveActs.Facts := {
  collective "E2039-custodian-route-if-deposit-eligibility-unclear"
    "A verlangt die Ablieferung an einen Verwahrer. Die Eignung zur Hinterlegung ist noch nicht geprüft." with
  request := some (request .designatedCustodian) }
private def jointlyDispose : CollectiveActs.Facts := {
  collective "E2040-joint-disposition-and-personal-offset-bar"
    "A, B und C wirken bei der Verfügung über das Grundstück mit. S versucht mit einer persönlichen Gegenforderung allein gegen A aufzurechnen." with
  disposition := some ⟨thing.id, .at 50, allMembers, .yes, .yes⟩
  offset := some ⟨claim.debtor, claim.id, "Gegenforderung G", "A", .at 40, .yes⟩ }
private def unilaterallyDispose : CollectiveActs.Facts := {
  collective "E2040-majority-does-not-prove-joint-disposition"
    "A und B versuchen die Verfügung. C, ein feststehender Miterbe, ist weder beteiligt noch vertreten." with
  disposition := some ⟨thing.id, .at 50, ["A","B"], .yes, .yes⟩ }
private def jointScopeOpen : CollectiveActs.Facts :=
  let f := collective "E2040-membership-open-at-disposition"
    "A und B haben mitgewirkt. Bei einem dritten möglichen Beteiligten ist Mitgliedschaft am konkreten Vorgang offen."
  { f with
    community := { f.community with members := [ars, ber, { cec with memberDuringWindow := .unknown }] }
    disposition := some ⟨thing.id, .at 50, ["A","B"], .yes, .yes⟩ }

private def replacement (id description : String) (basis : Replacement.Basis) : Replacement.Facts :=
  ⟨estate id description,
    ⟨"Neuer Gegenstand Y", "Nachlass N", .at 50, .materialOrOtherRight, .yes⟩, basis, none⟩
private def byRight := replacement "E2041-acquisition-by-estate-right"
  "Der neue Gegenstand wurde aufgrund eines nachweislich zum Nachlass gehörenden Rechts erworben." (.exerciseOfEstateRight thing .yes)
private def byLoss := replacement "E2041-compensation-for-destruction"
  "Der neue Gegenstand ist Ersatz für das bei t=30 zerstörte Nachlassstück." (.compensationForLoss thing .destruction (.at 30) .yes)
private def byTransaction (id description : String) (knowledge : InheritanceRecovery.Debtor.Knowledge) : Replacement.Facts :=
  ⟨estate id description, ⟨"Neue Forderung G", "Nachlass N", .at 50, .receivable "S", .yes⟩,
    .transactionRelatingToEstate (.at 48) .yes, some ⟨"S", "Neue Forderung G", "Nachlass N", knowledge⟩⟩
private def debtorKnows := byTransaction "E2041-commercial-claim-debtor-has-knowledge"
  "Eine nachlassbezogene Transaktion begründet Forderung G. Schuldner S erlangt bei t=80 Kenntnis von deren Zugehörigkeit zur Erbschaft." (.learned (.at 80) .yes)
private def debtorUnaware := byTransaction "E2041-commercial-claim-before-debtor-knowledge"
  "Forderung G wurde rechtswirksam für den Nachlass erworben. S kennt die Zuordnung nach vollständiger Akte bis zur Bewertung nicht." (.noneThrough 100 .yes)
private def claimByLoss : Replacement.Facts := {
  byTransaction "E2041-loss-based-receivable-controls-reference"
    "Die Forderung gilt als Ersatz für den bezeichneten entzogenen Nachlassgegenstand. Sie wurde ohne das in Satz 2 genannte Rechtsgeschäft erworben." .unsettled with
  basis := .compensationForLoss thing .taking (.at 20) .yes }
private def privatePurchase := replacement "E2041-unrelated-purchase-no-replacement"
  "Der Gegenstand wurde ausschließlich im Privatbereich gekauft und hat keinen Bezug zur Erbschaft." .unrelated

def cases : List PackageCase :=
  [heirCommunity, soleHeir, furtherHeirOpen, afterPartition, contradictoryContinuity].map Community.toPackageCase ++
  [ownShare, notNotarized, singularShare] ++
  [buyerAfterTransfer, sellerBeforeTransfer, coheirBuyer, contradictoryBuyer, partialRoster, sellerAfterTransfer, transferOpen,
    wrongTransferEvidence, inheritedPreemption, elapsedPreemption, beforeNotice, noticeToWrongPerson,
    expiredBeforeTransfer].map Preemption.Facts.toPackageCase ++
  [buyerReleased, continued, onlyOwnResponsibility, beforeOriginalTransfer, afterRetransfer,
    transferNotProven, onward, onwardToCoheir].map BuyerLiability.Facts.toPackageCase ++
  [majorityInWeight, headCountInsufficient, preservesByOne, essentialChange, possibilityOpen, managementRights, fruitsBeforePartition,
    excludedForYear, practicalDelay].map Administration.Facts.toPackageCase ++
  [allHeirs, ownPart, deposit, custody, depositEligibilityOpen, jointlyDispose, unilaterallyDispose, jointScopeOpen].map CollectiveActs.Facts.toPackageCase ++
  [byRight, byLoss, debtorKnows, debtorUnaware, claimByLoss, privatePurchase].map Replacement.Facts.toPackageCase

end Examples

private def supports (rules : List (Branch String)) (id : String) : Bool :=
  rules.any (fun b => b.id == id && b.guard.established)

private def supportsAt (rules : List (Branch String)) (id : String) (t : Tick) : Bool :=
  rules.any (fun b => b.id == id && b.guard.established && b.eventAt == some t)

private def refutes (rules : List (Branch String)) (id : String) : Bool :=
  rules.any (fun b => b.id == id && b.guard.established false)

private def openBy (rules : List (Branch String)) (id : String) : Bool :=
  rules.any (fun b => b.id == id && !b.guard.established && !b.guard.established false)

open Examples in
set_option maxRecDepth 8192 in
theorem communityAndShareChecked :
    supportsAt heirCommunity.findings "joint-estate-of-several-heirs" 3 = true ∧
    supports heirCommunity.findings "community-rules-apply-before-partition" = true ∧
    refutes soleHeir.findings "joint-estate-of-several-heirs" = true ∧
    openBy furtherHeirOpen.findings "joint-estate-of-several-heirs" = true ∧
    supports afterPartition.findings "joint-estate-of-several-heirs" = true ∧
    refutes afterPartition.findings "community-rules-apply-before-partition" = true ∧
    openBy contradictoryContinuity.findings "community-rules-apply-before-partition" = true ∧
    (contradictoryContinuity.toPackageCase.premises.any (·.evidence == .disputed)) = true ∧
    supports ownShare.findings "estate-share-disposition-notarial-form-met" = true ∧
    refutes notNotarized.findings "estate-share-disposition-notarial-form-met" = true ∧
    supports singularShare.findings "coheir-may-not-dispose-of-fraction-of-estate-item" = true := by decide

open Examples in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2300000 in
theorem preemptionChecked :
    supportsAt buyerAfterTransfer.findings "remaining-coheir-has-preemption" 12 = true ∧
    supportsAt buyerAfterTransfer.findings "buyer-is-recipient-after-share-transfer" 34 = true ∧
    supportsAt buyerAfterTransfer.findings "preemption-against-seller-ended-on-transfer" 34 = true ∧
    supportsAt buyerAfterTransfer.findings "seller-notified-coheir-of-transfer-without-undue-delay" 36 = true ∧
    supportsAt buyerAfterTransfer.findings "coheir-preemption-exercised" 40 = true ∧
    supports sellerBeforeTransfer.findings "seller-is-recipient-before-share-transfer" = true ∧
    supportsAt sellerBeforeTransfer.findings "coheir-preemption-exercised" 29 = true ∧
    supportsAt sellerBeforeTransfer.findings "purchase-with-seller-arises-on-preemption-exercise" 29 = true ∧
    refutes coheirBuyer.findings "remaining-coheir-has-preemption" = true ∧
    refutes sellerAfterTransfer.findings "coheir-preemption-exercised" = true ∧
    openBy transferOpen.findings "buyer-is-recipient-after-share-transfer" = true ∧
    openBy wrongTransferEvidence.findings "seller-is-recipient-before-share-transfer" = true ∧
    supportsAt inheritedPreemption.findings "coheir-preemption-transferred-by-inheritance" 55 = true ∧
    supportsAt inheritedPreemption.findings "coheir-preemption-exercised" 64 = true ∧
    refutes elapsedPreemption.findings "coheir-preemption-exercised" = true ∧
    supportsAt beforeNotice.findings "coheir-preemption-exercised" 14 = true := by decide

open Examples in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem preemptionEvidenceChecked :
    openBy contradictoryBuyer.findings "remaining-coheir-has-preemption" = true ∧
    (contradictoryBuyer.toPackageCase.premises.any (·.evidence == .disputed)) = true ∧
    supportsAt partialRoster.findings "remaining-coheir-has-preemption" 12 = true ∧
    openBy noticeToWrongPerson.findings "coheir-preemption-exercised" = true ∧
    supportsAt expiredBeforeTransfer.findings "buyer-is-recipient-after-share-transfer" 91 = true ∧
    refutes expiredBeforeTransfer.findings "preemption-against-seller-ended-on-transfer" = true ∧
    refutes expiredBeforeTransfer.findings "coheir-preemption-exercised" = true := by decide

open Examples in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem buyerLiabilityChecked :
    supportsAt buyerReleased.findings "buyer-ordinary-estate-debt-liability-released" 60 = true ∧
    supportsAt continued.findings "buyer-independent-management-liability-survives" 60 = true ∧
    supportsAt onlyOwnResponsibility.findings "buyer-independent-management-liability-survives" 60 = true ∧
    refutes onlyOwnResponsibility.findings "buyer-ordinary-estate-debt-liability-released" = true ∧
    supportsAt beforeOriginalTransfer.findings "buyer-independent-management-liability-survives" 60 = true ∧
    refutes afterRetransfer.findings "buyer-independent-management-liability-survives" = true ∧
    supports continued.findings "insufficient-estate-rules-apply-correspondingly-to-buyer" = true ∧
    supportsAt continued.findings "buyer-invokes-insufficiency-and-1991-consequences" 70 = true ∧
    openBy transferNotProven.findings "buyer-ordinary-estate-debt-liability-released" = true ∧
    supportsAt onward.findings "buyer-onward-transfer-uses-corresponding-rules" 71 = true ∧
    supportsAt onward.findings "onward-contractual-disposition-requires-notarial-form" 71 = true ∧
    supportsAt onward.findings "onward-transferee-may-be-preemption-recipient" 71 = true ∧
    supportsAt onwardToCoheir.findings "buyer-ordinary-estate-debt-liability-released" 72 = true := by decide

open Examples in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2200000 in
theorem administrationChecked :
    supports majorityInWeight.findings "joint-heirs-administer-estate" = true ∧
    supports majorityInWeight.findings "coheir-must-cooperate-with-necessary-proper-management" = true ∧
    supports majorityInWeight.findings "coheir-can-demand-equitable-administration" = true ∧
    supportsAt majorityInWeight.findings "weighted-majority-authorizes-proper-administration" 28 = true ∧
    refutes headCountInsufficient.findings "weighted-majority-authorizes-proper-administration" = true ∧
    supports preservesByOne.findings "coheir-may-take-necessary-preservation-alone" = true ∧
    refutes essentialChange.findings "weighted-majority-authorizes-proper-administration" = true ∧
    openBy possibilityOpen.findings "weighted-majority-authorizes-proper-administration" = true ∧
    supports managementRights.findings "coheir-may-use-without-impairing-shared-use" = true ∧
    supportsAt managementRights.findings "coheir-management-rule-binds-specific-successor" 51 = true ∧
    supportsAt managementRights.findings "coheir-bears-common-costs-in-proportion-to-share" 29 = true ∧
    managementRights.memberProportion "A" (some 29) (some 70) = some ⟨210, 5⟩ ∧
    supports fruitsBeforePartition.findings "coheir-has-aliquot-fruit-interest" = true ∧
    supports fruitsBeforePartition.findings "fruit-division-deferred-to-partition" = true ∧
    supportsAt excludedForYear.findings "coheir-may-demand-net-income-on-year-end" 88 = true ∧
    refutes practicalDelay.findings "coheir-may-demand-net-income-on-year-end" = true := by decide

open Examples in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem collectiveActsChecked :
    supports allHeirs.findings "coheir-may-demand-performance-to-all" = true ∧
    supportsAt allHeirs.findings "estate-debt-actual-collective-performance" 60 = true ∧
    supports ownPart.findings "coheir-may-not-demand-performance-to-self-alone" = true ∧
    refutes ownPart.findings "estate-debt-actual-collective-performance" = true ∧
    supports deposit.findings "coheir-may-demand-deposit-for-all" = true ∧
    supports custody.findings "coheir-may-demand-delivery-to-court-appointed-custodian" = true ∧
    supportsAt custody.findings "custodian-appointed-for-individual-delivery" 62 = true ∧
    openBy depositEligibilityOpen.findings "coheir-may-demand-delivery-to-court-appointed-custodian" = true ∧
    supportsAt jointlyDispose.findings "joint-disposition-over-estate-item-observed" 50 = true ∧
    supportsAt jointlyDispose.findings "setoff-with-claim-against-single-coheir-barred" 40 = true ∧
    refutes unilaterallyDispose.findings "joint-disposition-over-estate-item-observed" = true ∧
    openBy jointScopeOpen.findings "joint-disposition-over-estate-item-observed" = true := by decide

open Examples in
set_option maxRecDepth 8192 in
theorem substitutionChecked :
    supportsAt byRight.findings "new-asset-belongs-to-joint-estate-by-replacement" 50 = true ∧
    supports byLoss.findings "new-asset-belongs-to-joint-estate-by-replacement" = true ∧
    supports debtorKnows.findings "joint-estate-debtor-must-recognize-attribution" = true ∧
    supports debtorUnaware.findings "new-asset-belongs-to-joint-estate-by-replacement" = true ∧
    supports debtorUnaware.findings "joint-estate-claim-attribution-not-opposable-before-knowledge" = true ∧
    supports claimByLoss.findings "new-asset-belongs-to-joint-estate-by-replacement" = true ∧
    refutes claimByLoss.findings "commercial-surrogate-claim-subject-to-2019-debtor-rules" = true ∧
    refutes privatePurchase.findings "new-asset-belongs-to-joint-estate-by-replacement" = true := by decide

def package : Package :=
  ⟨"estate-community", "BGB §§ 2032–2041 – Verhältnis der Miterben vor der Auseinandersetzung", Examples.cases⟩

end GermanLegalLean.BGB.EstateCommunity
