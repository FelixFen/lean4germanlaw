import GermanLegalLean.Statutes.BGB.GiftNeedsAndLiability

namespace GermanLegalLean.BGB.LoanForUse

open AvoidanceGrounds (Moment Observation)
open GiftNeedsAndLiability (FaultGrade)

abbrev freeUseSource := "bgb.598.1.lender-must-permit-gratuitous-use"
abbrev culpabilitySource := "bgb.599.1.intent-and-gross-negligence-only"
abbrev legalDefectSource := "bgb.600.1.damages-from-fraudulently-concealed-legal-defect"
abbrev physicalDefectSource := "bgb.600.1.damages-from-fraudulently-concealed-physical-defect"
abbrev ordinaryExpenseSource := "bgb.601.1.1.ordinary-maintenance-costs"
abbrev feedingSource := "bgb.601.1.1.feeding-of-loaned-animal"
abbrev otherExpenseSource := "bgb.601.2.1.other-expenses-under-management-without-mandate"
abbrev removalSource := "bgb.601.2.2.borrower-may-remove-installed-fixture"
abbrev changesSource := "bgb.602.1.changes-from-use-in-accordance-with-the-agreement"
abbrev deteriorationSource := "bgb.602.1.deterioration-from-use-in-accordance-with-the-agreement"
abbrev useRestrictionSource := "bgb.603.1.no-use-beyond-agreement"
abbrev thirdUseSource := "bgb.603.2.no-transfer-of-use-without-lenders-permission"

private def premise (source label : String) (value : Evidence) : Guard := .fact label value [source]
private def gap (source label : String) : Guard := premise source label .unknown

private def order (first second : Observation) (source label : String) : Guard :=
  match first, second with
  | .occurred before, .occurred after => .check label (before.noLaterThan after)
  | .disputed, _ | _, .disputed => premise source label .disputed
  | .absent, _ | _, .absent => premise source label .no
  | _, _ => gap source label

structure LoanRef where
  transaction : String
  lender : String
  borrower : String
  object : String
  deriving Repr, BEq

def LoanRef.subject (r : LoanRef) : String := r.transaction ++ " · " ++ r.object

inductive ObjectKind where
  | thing | animal | other | unknown | disputed
  deriving Repr

def ObjectKind.qualifies (kind : ObjectKind) : Guard :=
  premise freeUseSource "Der betroffene Gegenstand ist eine Sache oder ein entsprechend erfasstes Tier"
    (match kind with | .thing | .animal => .yes | .other => .no | .unknown => .unknown | .disputed => .disputed)

structure Review where
  ref : LoanRef
  asOf : Moment
  concluded : Observation
  objectKind : ObjectKind := .unknown
  agreementLegallyEstablished : Evidence := .unknown
  agreedThisGratuitousUse : Evidence := .unknown
  pinnedTextApplies : Evidence := .unknown
  deriving Repr

def Review.scope (r : Review) (source : String) : Guard := .all [
  .check "Vertrag, Verleiher, Entleiher und überlassener Gegenstand sind bestimmt"
    (!r.ref.transaction.isEmpty && !r.ref.object.isEmpty && !r.ref.lender.isEmpty && !r.ref.borrower.isEmpty &&
      r.ref.lender != r.ref.borrower),
  r.concluded.seen r.asOf "Der bezeichnete Vertrag ist geschlossen" [source],
  r.objectKind.qualifies,
  premise source "Der bezeichnete Vertrag wurde zwischen diesen Parteien rechtlich geschlossen" r.agreementLegallyEstablished,
  premise freeUseSource "Die Parteien vereinbarten den unentgeltlichen Gebrauch genau dieses Gegenstands" r.agreedThisGratuitousUse,
  premise source "Die gepinnte Vorschrift ist für diesen Vorgang maßgeblich" r.pinnedTextApplies]

def Review.inCase (r : Review) (ref : LoanRef) (source : String) (condition : Guard) : Guard :=
  if ref != r.ref then gap source "Befund für denselben Leihvertrag, dieselben Parteien und dieselbe Sache"
  else .all [r.scope source, condition]

private def emit (id text : String) (r : Review) (sources : List String) (guard : Guard)
    (event : Observation) : Branch String :=
  ⟨"loan-for-use-" ++ id,sources,r.ref.subject,text,guard,
    if guard.established then event.when?.bind Moment.tick? else none⟩

def dutyToPermitUse (r : Review) : Branch String :=
  emit "gratuitous-use-owed" "Der Verleiher muss dem Entleiher den vereinbarten unentgeltlichen Gebrauch gestatten."
    r [freeUseSource] (r.scope freeUseSource) r.concluded

structure LenderConduct where
  ref : LoanRef
  actor : String
  acted : Observation
  attributableToLenderInThisLoan : Evidence := .unknown
  degree : FaultGrade := .unknown
  deriving Repr

def LenderConduct.responsible (c : LenderConduct) (r : Review) : Guard :=
  if c.actor != r.ref.lender then gap culpabilitySource "Handlung des rechtlich zuständigen Verleihers"
  else r.inCase c.ref culpabilitySource (.all [
    c.acted.seen r.asOf "Beurteilter Vorgang im Leihverhältnis" [culpabilitySource],
    premise culpabilitySource "Der Vorgang ist dem Verleiher im geprüften Leihverhältnis zuzurechnen" c.attributableToLenderInThisLoan,
    premise culpabilitySource "Vorsatz oder grobe Fahrlässigkeit sind festgestellt"
      (match c.degree with
      | .intent | .grossNegligence => .yes
      | .ordinaryNegligence | .withoutFault => .no
      | .unknown => .unknown | .disputed => .disputed)])

def LenderConduct.finding (c : LenderConduct) (r : Review) : Branch String :=
  emit "conduct-within-aggravated-fault-standard" "Das konkret festgestellte Verhalten liegt im Verschuldensmaßstab des § 599 BGB."
    r [culpabilitySource] (c.responsible r) c.acted

inductive DefectKind where
  | legal | physical
  deriving Repr, BEq

def DefectKind.source : DefectKind → String
  | .legal => legalDefectSource
  | .physical => physicalDefectSource

structure ConcealedDefect where
  ref : LoanRef
  defect : String
  kind : DefectKind
  concealer : String
  concerningLentObject : Evidence := .unknown
  qualifyingDefect : Evidence := .unknown
  concealment : Observation
  fraudulentlyConcealed : Evidence := .unknown
  deriving Repr

structure Loss where
  ref : LoanRef
  sufferedBy : String
  basedOnDefect : String
  occurred : Observation
  legallyAssessableLoss : Evidence := .unknown
  damageCausedByThisConcealment : Evidence := .unknown
  deriving Repr

def ConcealedDefect.replacementOwed (d : ConcealedDefect) (loss : Loss) (r : Review) : Guard :=
  let src := d.kind.source
  if loss.ref != r.ref || d.concealer != r.ref.lender || loss.sufferedBy != r.ref.borrower ||
      d.defect.isEmpty || loss.basedOnDefect != d.defect then
    gap src "Verschweigen und Schaden sind dem konkreten Verleiher, Entleiher und Mangel zugeordnet"
  else r.inCase d.ref src (.all [
    premise src "Der beurteilte Mangel ist der tatsächlich verliehenen Sache konkret zugeordnet" d.concerningLentObject,
    premise src "Der konkret bezeichnete Mangel erfüllt den Tatbestand der geprüften Mangelart" d.qualifyingDefect,
    d.concealment.seen r.asOf "Konkretes Verschweigen des Mangels durch den Verleiher" [src],
    premise src "Der Verleiher hat diesen Mangel arglistig verschwiegen" d.fraudulentlyConcealed,
    loss.occurred.seen r.asOf "Der zugeordnete Schaden des Entleihers ist eingetreten" [src],
    order d.concealment loss.occurred src "Der bezeugte Vorgang des Verschweigens liegt beim oder vor dem verursachten Schaden",
    premise src "Der konkrete Nachteil ist rechtlich als Schaden eingeordnet" loss.legallyAssessableLoss,
    premise src "Gerade dieses Verschweigen verursachte den konkreten Schaden" loss.damageCausedByThisConcealment])

def ConcealedDefect.finding (d : ConcealedDefect) (loss : Loss) (r : Review) : Branch String :=
  emit "damages-from-concealment" "Der Verleiher muss den durch das arglistige Verschweigen verursachten Schaden ersetzen."
    r [d.kind.source] (d.replacementOwed loss r) loss.occurred

inductive CostKind where
  | ordinaryMaintenance | feeding | otherUseExpense | unknown | disputed
  deriving Repr

structure Expense where
  ref : LoanRef
  id : String
  paidOrIncurredBy : String
  occurred : Observation
  forUseOrMaintenanceOfThisObject : Evidence := .unknown
  kind : CostKind := .unknown
  deriving Repr

def Expense.scope (x : Expense) (r : Review) (source : String) : Guard :=
  if x.paidOrIncurredBy != r.ref.borrower || x.id.isEmpty then
    gap source "Konkret entstandener Aufwand des Entleihers für diese Sache"
  else r.inCase x.ref source (.all [
    x.occurred.seen r.asOf "Aufwand ist entstanden" [source],
    order r.concluded x.occurred source "Der Aufwand betrifft die bereits begründete Leihe",
    premise source "Der konkret bezeichnete Aufwand ist auf diese Sache bezogen" x.forUseOrMaintenanceOfThisObject])

def Expense.ordinary (x : Expense) (r : Review) : Guard := .all [x.scope r ordinaryExpenseSource,
  match x.kind with
  | .ordinaryMaintenance => premise ordinaryExpenseSource "Gewöhnlicher Aufwand zur Erhaltung ist festgestellt" .yes
  | .feeding => premise feedingSource "Die gewöhnlichen Fütterungskosten betreffen das verliehene Tier"
      (match r.objectKind with | .animal => .yes | .thing | .other => .no | .unknown => .unknown | .disputed => .disputed)
  | .otherUseExpense => premise ordinaryExpenseSource "Es handelt sich um gewöhnliche Erhaltungskosten" .no
  | .unknown => gap ordinaryExpenseSource "Einordnung als gewöhnlicher Erhaltungsaufwand"
  | .disputed => premise ordinaryExpenseSource "Einordnung als gewöhnliche Erhaltungskosten ist streitig" .disputed]

def Expense.recoveryByManagement (x : Expense) (r : Review) : Guard := .all [x.scope r otherExpenseSource,
  premise otherExpenseSource "Der Aufwand ist rechtlich als andere Verwendung auf die Sache eingeordnet"
    (match x.kind with
    | .otherUseExpense => .yes | .ordinaryMaintenance | .feeding => .no
    | .unknown => .unknown | .disputed => .disputed)]

def Expense.findings (x : Expense) (r : Review) : List (Branch String) :=
  let sources := match x.kind with
    | .feeding => [ordinaryExpenseSource, feedingSource]
    | _ => [ordinaryExpenseSource]
  [emit "borrower-bears-ordinary-cost" s!"Der Entleiher trägt die konkret bezeichneten gewöhnlichen Kosten ({x.id})."
    r sources (x.ordinary r) x.occurred,
   emit "other-expense-follows-management-law" s!"Für den anderen Aufwand ({x.id}) gelten die Vorschriften der Geschäftsführung ohne Auftrag."
    r [otherExpenseSource] (x.recoveryByManagement r) x.occurred]

structure Fixture where
  ref : LoanRef
  id : String
  installer : String
  installed : Observation
  qualifiesAsFixtureOfThisObject : Evidence := .unknown
  deriving Repr

def Fixture.removable (f : Fixture) (r : Review) : Guard :=
  if f.installer != r.ref.borrower || f.id.isEmpty then gap removalSource "Einrichtung durch den Entleiher dieser Sache"
  else r.inCase f.ref removalSource (.all [
    f.installed.seen r.asOf "Der Entleiher hat die Sache mit der bezeichneten Einrichtung versehen" [removalSource],
    premise removalSource "Der Gegenstand ist eine Einrichtung der konkret verliehenen Sache" f.qualifiesAsFixtureOfThisObject])

def Fixture.finding (f : Fixture) (r : Review) : Branch String :=
  emit "borrower-may-remove-fixture" s!"Der Entleiher darf die bezeichnete Einrichtung ({f.id}) wegnehmen."
    r [removalSource] (f.removable r) f.installed

inductive EffectOfUse where
  | change | deterioration
  deriving Repr

def EffectOfUse.source : EffectOfUse → String
  | .change => changesSource
  | .deterioration => deteriorationSource

structure Wear where
  ref : LoanRef
  affectedObject : String
  borrower : String
  effect : EffectOfUse
  incurred : Observation
  causedByAgreedUse : Evidence := .unknown
  deriving Repr

def Wear.notResponsible (w : Wear) (r : Review) : Guard :=
  let src := w.effect.source
  if w.affectedObject != r.ref.object || w.borrower != r.ref.borrower then
    gap src "Veränderung oder Verschlechterung betrifft die konkrete Sache und diesen Entleiher"
  else r.inCase w.ref src (.all [
    w.incurred.seen r.asOf "Veränderung oder Verschlechterung ist eingetreten" [src],
    order r.concluded w.incurred src "Die Abnutzung gehört zum Zeitraum des Leihverhältnisses",
    premise src "Gerade der vertragsmäßige Gebrauch hat diese Veränderung oder Verschlechterung herbeigeführt"
      w.causedByAgreedUse])

def Wear.finding (w : Wear) (r : Review) : Branch String :=
  emit "borrower-not-responsible-for-agreed-use"
    "Der Entleiher hat diese Folge des vertragsmäßigen Gebrauchs nicht zu vertreten."
    r [w.effect.source] (w.notResponsible r) w.incurred

structure Use where
  ref : LoanRef
  id : String
  actor : String
  occurred : Observation
  legallyWithinAgreedUse : Evidence := .unknown
  duringThisLoan : Evidence := .unknown
  deriving Repr

def Use.violatesScope (u : Use) (r : Review) : Guard :=
  if u.actor != r.ref.borrower || u.id.isEmpty then gap useRestrictionSource "Konkreter Gebrauch durch diesen Entleiher"
  else r.inCase u.ref useRestrictionSource (.all [
    u.occurred.seen r.asOf "Der Entleiher hat den bezeichneten Gebrauch tatsächlich ausgeübt" [useRestrictionSource],
    order r.concluded u.occurred useRestrictionSource "Der ausgeübte Gebrauch folgt dem Vertragsschluss",
    premise useRestrictionSource "Der bezeichnete Gebrauch gehört zum maßgeblichen Leihverhältnis" u.duringThisLoan,
    .deny (premise useRestrictionSource "Der konkrete Gebrauch ist von der vertraglichen Gebrauchsbefugnis gedeckt"
      u.legallyWithinAgreedUse)])

def Use.finding (u : Use) (r : Review) : Branch String :=
  emit "borrower-used-the-thing-outside-agreement" "Der ausgeübte Gebrauch geht über die vertragliche Gebrauchsbefugnis hinaus."
    r [useRestrictionSource] (u.violatesScope r) u.occurred

structure TransferRef where
  loan : LoanRef
  occasion : String
  thirdParty : String
  deriving Repr, BEq

structure PermissionReview where
  ref : TransferRef
  authorizesThisTransferAtItsTime : Evidence := .unknown
  examinedAt : Moment
  deriving Repr

structure ThirdUse where
  ref : TransferRef
  grantedBy : String
  transferred : Observation
  useActuallyGrantedToThirdParty : Evidence := .unknown
  duringThisLoan : Evidence := .unknown
  deriving Repr

def ThirdUse.actualTransfer (a : ThirdUse) (r : Review) : Guard :=
  r.inCase a.ref.loan thirdUseSource (.all [
    .check "Überlassung wurde durch den Entleiher an einen bezeichneten Dritten vorgenommen"
      (a.grantedBy == r.ref.borrower && !a.ref.occasion.isEmpty && !a.ref.thirdParty.isEmpty &&
        a.ref.thirdParty != r.ref.borrower && a.ref.thirdParty != r.ref.lender),
    a.transferred.seen r.asOf "Überlassung des Gebrauchs an den Dritten ist belegt" [thirdUseSource],
    order r.concluded a.transferred thirdUseSource "Überlassung erfolgte beim oder nach Abschluss des Leihvertrags",
    premise thirdUseSource "Im Zeitpunkt des Vorgangs bestand das bezeichnete Leihverhältnis" a.duringThisLoan,
    premise thirdUseSource "Dem Dritten wurde rechtlich der Gebrauch an der Sache überlassen" a.useActuallyGrantedToThirdParty])

def PermissionReview.applies (p : PermissionReview) (a : ThirdUse) : Guard :=
  if p.ref == a.ref && (a.transferred.when?.any fun occurred =>
      p.examinedAt.noLaterThan occurred && occurred.noLaterThan p.examinedAt) then
    premise thirdUseSource "Erlaubnis dieses Verleihers für die bestimmte Gebrauchsüberlassung bei ihrer Vornahme ist festgestellt"
      p.authorizesThisTransferAtItsTime
  else gap thirdUseSource "Erlaubnis ist für denselben Dritten, denselben Vorgang und Zeitpunkt geprüft"

def ThirdUse.unauthorized (a : ThirdUse) (r : Review) (permission : PermissionReview) : Guard :=
  .all [a.actualTransfer r, .deny (permission.applies a)]

def ThirdUse.finding (a : ThirdUse) (r : Review) (permission : PermissionReview) : Branch String :=
  emit "usage-granted-without-required-permission" "Der Entleiher hat den Gebrauch an diesen Dritten ohne die erforderliche Erlaubnis überlassen."
    r [thirdUseSource] (a.unauthorized r permission) a.transferred

theorem establishedPermissionRefutesTheAllegedUnauthorizedTransfer (a : ThirdUse) (r : Review)
    (p : PermissionReview) (granted : (p.applies a).established = true) :
    (a.unauthorized r p).established false = true := by
  simp [ThirdUse.unauthorized, Guard.all, Guard.deny, Guard.established, granted]

namespace Examples

private def day (d : Std.Time.Day.Ordinal) : Moment := ⟨Std.Time.PlainDate.ofYearMonthDayClip 2026 12 d,0⟩
private def tool : LoanRef := ⟨"Leihvertrag L8","Nele","Kim","Handhobel H8"⟩
private def animal : LoanRef := ⟨"Leihvertrag L9","Nele","Kim","Pferd P9"⟩
private def review : Review := ⟨tool,day 20,.occurred (day 3),.thing,.yes,.yes,.yes⟩
private def animalReview : Review := {review with ref := animal,objectKind := .animal}
private def fault : LenderConduct := ⟨tool,tool.lender,.occurred (day 5),.yes,.grossNegligence⟩
private def concealed : ConcealedDefect := ⟨tool,"Defekt 8",.physical,tool.lender,.yes,.yes,.occurred (day 2),.yes⟩
private def damage : Loss := ⟨tool,tool.borrower,concealed.defect,.occurred (day 8),.yes,.yes⟩
private def upkeep : Expense := ⟨tool,"Erhaltungsaufwand 8",tool.borrower,.occurred (day 9),.yes,.ordinaryMaintenance⟩
private def feed : Expense := {upkeep with ref := animal,id := "Fütterung P9",kind := .feeding}
private def improvement : Expense := {upkeep with id := "Weitere Verwendung 8",kind := .otherUseExpense}
private def fixture : Fixture := ⟨tool,"Einrichtung F8",tool.borrower,.occurred (day 10),.yes⟩
private def wearing : Wear := ⟨tool,tool.object,tool.borrower,.deterioration,.occurred (day 11),.yes⟩
private def unauthorizedUse : Use := ⟨tool,"Gewerblich genutzter Hobel",tool.borrower,.occurred (day 13),.no,.yes⟩
private def thirdRef : TransferRef := ⟨tool,"Überlassung U8","Emil"⟩
private def third : ThirdUse := ⟨thirdRef,tool.borrower,.occurred (day 15),.yes,.yes⟩
private def permission : PermissionReview := ⟨thirdRef,.yes,day 15⟩
private def openBy (g : Guard) : Bool := !g.established && !g.established false

set_option maxHeartbeats 8500000
set_option maxRecDepth 8192

theorem gratuitousUseAndAggravatedFaultHaveIndependentRequirements :
  (dutyToPermitUse review).supported = true ∧
  (dutyToPermitUse {review with agreedThisGratuitousUse := .no}).guard.established false = true ∧
  (fault.responsible review).established = true ∧
  ({fault with degree := .ordinaryNegligence}.responsible review).established false = true ∧
  openBy ({fault with actor := "Andere Person"}.responsible review) = true := by decide

theorem lossHasToBeCausedByFraudAboutTheActualLentThing :
  (concealed.replacementOwed damage review).established = true ∧
  ({concealed with kind := .legal}.replacementOwed damage review).established = true ∧
  ({concealed with concerningLentObject := .no}.replacementOwed damage review).established false = true ∧
  ({concealed with fraudulentlyConcealed := .no}.replacementOwed damage review).established false = true ∧
  openBy (concealed.replacementOwed {damage with basedOnDefect := "Anderer Mangel"} review) = true ∧
  (concealed.replacementOwed {damage with occurred := .occurred (day 1)} review).established false = true := by decide

theorem feedingAndFurtherExpensesAndRemovalHaveDifferentConditions :
  (upkeep.ordinary review).established = true ∧ (feed.ordinary animalReview).established = true ∧
  ({feed with ref := tool}.ordinary review).established false = true ∧
  (improvement.recoveryByManagement review).established = true ∧
  (improvement.ordinary review).established false = true ∧ (fixture.removable review).established = true ∧
  openBy ({fixture with installer := tool.lender}.removable review) = true := by decide

theorem allowedUseCanExcuseWearButExcessAndThirdPartyTransferAreSeparate :
  (wearing.notResponsible review).established = true ∧
  ({wearing with causedByAgreedUse := .no}.notResponsible review).established false = true ∧
  (unauthorizedUse.violatesScope review).established = true ∧
  ({unauthorizedUse with legallyWithinAgreedUse := .yes}.violatesScope review).established false = true ∧
  (third.unauthorized review permission).established false = true ∧
  (third.unauthorized review {permission with authorizesThisTransferAtItsTime := .no}).established = true ∧
  openBy (third.unauthorized review {permission with examinedAt := day 16}) = true := by decide

private def demo (id description : String) (r : Review) (findings : List (Branch String)) : PackageCase :=
  ⟨"loan-for-use-" ++ id,description,findings,r.asOf.tick?,[],[]⟩

def cases : List PackageCase := [
  demo "agreed-gratuitous-permission" "Der Vertrag gewährt den Gebrauch des bezeichneten Hobels unentgeltlich."
    review [dutyToPermitUse review],
  demo "priced-use" "Für den Gebrauch des Hobels ist ein Entgelt vereinbart."
    review [dutyToPermitUse {review with agreedThisGratuitousUse := .no}],
  demo "gross-negligence-of-lender" "Der Verleiher handelt in der zugeordneten Angelegenheit grob fahrlässig."
    review [fault.finding review],
  demo "ordinary-negligence-of-lender" "Die Akte stellt einfache Fahrlässigkeit fest."
    review [{fault with degree := .ordinaryNegligence}.finding review],
  demo "fraudulently-concealed-physical-defect" "Der Verleiher verschweigt den tatsächlichen Fehler des ausgeliehenen Hobels arglistig. Genau dies verursacht einen festgestellten Schaden."
    review [concealed.finding damage review],
  demo "fraudulently-concealed-legal-defect" "Mit demselben zeitlichen Ablauf wird ein rechtlich festgestellter Rechtsmangel der verliehenen Sache arglistig verschwiegen."
    review [{concealed with kind := .legal}.finding damage review],
  demo "loss-of-another-defect" "Die vorhandene Schadensakte betrifft einen anderen Mangel."
    review [concealed.finding {damage with basedOnDefect := "Anderer Mangel"} review],
  demo "ordinary-maintenance-expense" "Zum gewöhnlichen Erhalt des Hobels entstehen konkret zugeordnete Kosten."
    review (upkeep.findings review),
  demo "feeding-the-lent-animal" "Für das ausgeliehene Pferd entstehen gewöhnliche Fütterungskosten."
    animalReview (feed.findings animalReview),
  demo "expense-under-management-rules" "Der Entleiher trägt eine konkret zugeordnete andere Verwendung auf die Sache."
    review (improvement.findings review),
  demo "borrower-added-fixture" "Der Entleiher hat die Sache selbst mit der bezeichneten Einrichtung versehen."
    review [fixture.finding review],
  demo "agreed-use-causes-wear" "Der vereinbarte Gebrauch bringt die festgestellte Verschlechterung mit sich."
    review [wearing.finding review],
  demo "agreed-use-causes-change" "Die festgestellte Veränderung wurde durch den vereinbarten Gebrauch herbeigeführt."
    review [{wearing with effect := .change}.finding review],
  demo "other-than-agreed-use" "Der Entleiher hat die Sache nachweislich außerhalb des vereinbarten Gebrauchs verwendet."
    review [unauthorizedUse.finding review],
  demo "permission-granted-to-third-party" "Die Erlaubnis ist für denselben Dritten und zum maßgeblichen Zeitpunkt festgestellt."
    review [third.finding review permission],
  demo "permission-absent-for-third-party" "Die Akte verneint die Erlaubnis für genau diese Gebrauchsüberlassung."
    review [third.finding review {permission with authorizesThisTransferAtItsTime := .no}],
  demo "permission-record-different-time" "Die Prüfung der Erlaubnis bezieht sich auf einen anderen Zeitpunkt als die zu bewertende Überlassung."
    review [third.finding review {permission with examinedAt := day 16}]]

end Examples

def package : Package := ⟨"loan-for-use", "Leihe, Vertragspflichten, Haftung und Gebrauch nach §§ 598–603 BGB", Examples.cases⟩

end GermanLegalLean.BGB.LoanForUse
