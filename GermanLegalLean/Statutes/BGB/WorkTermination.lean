import GermanLegalLean.Statutes.BGB.WorkAcceptance
import GermanLegalLean.Statutes.BGB.LeaseNoticeEvidence

namespace GermanLegalLean.BGB.WorkTermination

open AvoidanceGrounds (Observation)
open WorkContracts (Review WorkRef caseFor fact finding gap)
open WorkAcceptance (Key)
open LeaseNoticeEvidence (Access)
open Obligations (Datum)

abbrev freeSource := "bgb.648.1.customer-may-terminate-before-completion"
abbrev remunerationSource := "bgb.648.2.contractual-remuneration-on-customer-termination"
abbrev savingsSource := "bgb.648.2.termination-related-cost-savings"
abbrev earningsSource := "bgb.648.2.actual-alternative-earnings"
abbrev badFaithSource := "bgb.648.2.bad-faith-omission-of-alternative-earnings"
abbrev presumptionSource := "bgb.648.3.rebuttable-five-percent-of-remaining-work"
abbrev overrunRestrictionSource := "bgb.649.1.1.limited-claim-on-cost-overrun-termination"

inductive NoticeContent where
  | free | forCause (ground : String) | forCostOverrun (estimate : String)
  | unknown | disputed
  deriving BEq, Repr

inductive NoticeEffect where
  | onReceipt
  | later (time : Tick) (laterEffectLegallyEstablishedForThisNotice : Evidence)
  | unknown | disputed
  deriving Repr

structure Notice where
  key : Key
  id : String
  sender : String
  recipient : String
  issued : Observation
  access : Option Access := none
  content : NoticeContent := .unknown
  endAt : NoticeEffect := .unknown
  correspondsToLegalInterpretation : Evidence := .unknown
  otherwiseValidAsDeclaration : Evidence := .unknown
  extentAliveImmediatelyBeforeEnding : Evidence := .unknown
  extentAliveOnReceipt : Evidence := .unknown
  deriving Repr

def Notice.bound (n : Notice) (r : Review) (source : String) : Guard := .all [
  r.inCase n.key.contract source,
  .check "Kündigung und beide Vertragsseiten sind eindeutig bezeichnet"
    (!n.id.isEmpty &&
      ((n.sender == r.ref.customer && n.recipient == r.ref.contractor) ||
       (n.sender == r.ref.contractor && n.recipient == r.ref.customer))),
  (match n.key.part with
  | .whole => .top
  | .identified part => .check "Gekündigter Teil des Werks ist bezeichnet" !part.isEmpty),
  n.issued.seen r.asOf "Die konkrete Kündigung wurde abgegeben" [source],
  r.onOrAfterConclusion n.issued source,
  fact source "Die bezeichnete Erklärung ist in ihrem Inhalt und Umfang als diese Kündigung eingeordnet"
    n.correspondsToLegalInterpretation,
  fact source "Die Erklärung erfüllt die sonst einschlägigen Anforderungen einschließlich etwaiger Form und Vertretung"
    n.otherwiseValidAsDeclaration]

private def Notice.accessStamp (n : Notice) (a : Access) : Option Stamp :=
  match a with
  | .fromReceipt original => original.toStamp? n.id n.recipient
  | .assessed e =>
    if e.declaration == n.id && e.addressee == n.recipient then some e.stamp else none

def Notice.receipt (n : Notice) (r : Review) (source : String) : Guard × Option Tick :=
  match r.asOf.tick?, n.issued.when?.bind AvoidanceGrounds.Moment.tick? with
  | some now, some issued =>
    let (legalAccess,time) := Access.recorded n.access n.id n.recipient now source
    let agreement := match n.access.bind n.accessStamp with
      | some stamp => if stamp.madeAt == issued then .top
        else fact source "Abgabezeit ist in Erklärung und Zugangsbeleg widersprüchlich" .disputed
      | none => gap source "Der Zugangsbeleg enthält die Abgabezeit der zugeordneten Kündigung"
    let total := Guard.all [n.bound r source,legalAccess,agreement]
    (total,if total.established then time else none)
  | _,_ => (.all [n.bound r source,gap source "Abgabe und Zugang sind zeitlich zugeordnet"], none)

def Notice.effect (n : Notice) (r : Review) (source : String) : Guard × Option Tick :=
  let (receipt,access) := n.receipt r source
  let live := fact source "Der gekündigte Umfang bestand unmittelbar vor dem geprüften Ende fort"
    n.extentAliveImmediatelyBeforeEnding
  let (term,time) := match n.endAt,access,r.asOf.tick? with
    | .onReceipt,some arrived,_ => (.top,some arrived)
    | .later atTime valid,some arrived,some now => (.all [
        .check "Ein späterer Wirkungstermin liegt beim oder nach Zugang und bis zum Prüfzeitpunkt"
          (arrived ≤ atTime && atTime ≤ now),
        fact source "Gerade diese Kündigung hat im bezeichneten Umfang den anderweitig bestimmten späteren Wirkungstermin" valid],
        some atTime)
    | .disputed,_,_ => (fact source "Wirkungszeit dieser Kündigung ist streitig" .disputed,none)
    | _,_,_ => (gap source "Wirkungszeit dieser Kündigung ist rechtlich bestimmt",none)
  let total := Guard.all [receipt,live,term]
  (total,if total.established then time else none)

inductive CompletionHistory where
  | noCompletionThrough (checkedThrough : Tick) (closed : Evidence)
  | completed (when : Observation) (legallyTheWholeWork : Evidence)
      (noticeArrivedBeforeCompletionAtSameMark : Evidence)
  | unknown | disputed
  deriving Repr

structure CompletionFile where
  ref : WorkRef
  assessedForNotice : String
  history : CompletionHistory
  deriving Repr

def CompletionFile.beforeCompletion (c : CompletionFile) (n : Notice) (r : Review) (receipt : Tick) : Guard :=
  if c.ref != r.ref || c.assessedForNotice != n.id then
    gap freeSource "Vollendungsbefund ist gerade diesem Werk und Zugang zugeordnet"
  else match c.history with
  | .noCompletionThrough checked complete => .all [
      (match r.asOf.tick? with
      | some now => if receipt ≤ checked && checked ≤ now then .top
        else gap freeSource "Geprüfter Zeitraum ohne Vollendung reicht bis zum Kündigungszugang"
      | none => gap freeSource "Prüfzeitraum der Vollendung ist zeitlich bestimmt"),
      let label := "Das Werk war bis zum Ende des ausdrücklich geprüften Zeitraums unvollendet"
      match complete with
      | .yes => fact freeSource label .yes
      | .disputed => fact freeSource label .disputed
      | _ => gap freeSource label]
  | .completed stamp legal sameMark =>
    let proof := Guard.all [
      stamp.seen r.asOf "Die Vollendung des bezeichneten Werks ist eingetreten" [freeSource],
      r.onOrAfterConclusion stamp freeSource,
      fact freeSource "Gerade dieser Vorgang ist die für § 648 maßgebliche Vollendung des ganzen Werks" legal]
    if proof.established false then gap freeSource "Ein rechtlich maßgeblicher Zeitpunkt der Vollendung ist noch zu ermitteln"
    else .all [proof,
      match stamp.when?.bind AvoidanceGrounds.Moment.tick? with
      | some finished =>
        if finished == receipt then fact freeSource "Der Zugang lag trotz gleicher Zeitmarke nachweislich vor der Vollendung" sameMark
        else .check "Die Kündigung ging vor Vollendung des Werks zu" (receipt < finished)
      | none => gap freeSource "Reihenfolge von Kündigungszugang und Vollendung ist geklärt"]
  | .unknown => gap freeSource "Vollendung bis zum Kündigungszugang ist geprüft"
  | .disputed => fact freeSource "Vollendung bis zum Kündigungszugang ist streitig" .disputed

structure FreeTermination where
  notice : Notice
  stage : CompletionFile
  deriving Repr

def FreeTermination.exercised (f : FreeTermination) (r : Review) : Guard := .all [
  (f.notice.receipt r freeSource).1,
  fact freeSource "Der Werkvertrag bestand bei Zugang im geprüften Umfang" f.notice.extentAliveOnReceipt,
  .check "Freie Kündigung wird vom Besteller für den Vertrag im Ganzen erklärt"
    (f.notice.sender == r.ref.customer && f.notice.key.part == .whole),
  (match f.notice.content with
  | .free | .forCostOverrun _ => .top
  | .forCause _ => .bottom
  | .unknown => gap freeSource "Auslegung der Erklärung als Ausübung des freien Kündigungsrechts"
  | .disputed => fact freeSource "Auslegung als freie Kündigung ist streitig" .disputed),
  match (f.notice.receipt r freeSource).2 with
  | some received => f.stage.beforeCompletion f.notice r received
  | none => gap freeSource "Der maßgebliche Kündigungszugang ist im Vergleich zur Vollendung bestimmt"]

def FreeTermination.operative (f : FreeTermination) (r : Review) : Guard :=
  .all [f.exercised r,(f.notice.effect r freeSource).1]

structure FeeParts where
  agreed : Nat
  rendered : Nat
  outstanding : Nat
  deriving Repr

structure FeeSplit where
  key : Key
  notice : String
  atEnding : Tick
  prices : Datum FeeParts := .unknown
  allocationConfirmedForWorkAtEnding : Evidence := .unknown
  deriving Repr

def FeeSplit.sameEnding (p : FeeSplit) (n : Notice) (r : Review) (source : String) : Guard :=
  .check "Vergütungsanteile beziehen sich auf das beendete Werk, dieselbe Erklärung und denselben Wirkungstermin"
    (p.key == n.key && p.notice == n.id && (n.effect r source).2 == some p.atEnding)

def FeeSplit.linked (p : FeeSplit) (n : Notice) (r : Review) (source : String) : Guard := .all [
  p.sameEnding n r source,
  fact source "Die vereinbarte Vergütung ist der bis zur Kündigung erbrachten und der danach entfallenden Leistung rechtsverbindlich zugeordnet"
    p.allocationConfirmedForWorkAtEnding]

def FeeSplit.priced (p : FeeSplit) (n : Notice) (r : Review) (source : String) : Guard := .all [
  p.linked n r source,
  p.prices.checked "Vereinbarte Vergütung und ihre Teilbeträge sind in Cent beziffert" [source] fun amounts =>
    .check "Erbrachter und nicht erbrachter Teil ergeben zusammen die vereinbarte Vergütung"
      (amounts.rendered + amounts.outstanding == amounts.agreed)]

structure Credit where
  amount : Datum Nat := .unknown
  fallsUnderSpecifiedBasis : Evidence := .unknown
  deriving Repr

def Credit.qualified (c : Credit) (source label : String) : Guard := .all [
  fact source label c.fallsUnderSpecifiedBasis,
  c.amount.checked (label ++ " ist beziffert") [source] fun _ => .top]

structure DeductionAccount where
  key : Key
  notice : String
  atEnding : Tick
  saved : Credit := {}
  earnedElsewhere : Credit := {}
  maliciouslyNotEarned : Credit := {}
  entriesDistinctAndComplete : Evidence := .unknown
  deriving Repr

def DeductionAccount.qualified (a : DeductionAccount) (p : FeeSplit) : Guard := .all [
  .check "Abzugsposten beziehen sich auf denselben beendeten Umfang und Zeitpunkt"
    (a.key == p.key && a.notice == p.notice && a.atEnding == p.atEnding),
  a.saved.qualified savingsSource "Ersparte Aufwendungen folgen aus der Kündigung des geprüften Umfangs",
  a.earnedElsewhere.qualified earningsSource "Anderweitiger Erwerb stammt aus derselben durch Kündigung frei gewordenen Arbeitskraft",
  a.maliciouslyNotEarned.qualified badFaithSource "Böswillig unterlassener Erwerb betrifft diese frei gewordene Arbeitskraft",
  fact remunerationSource "Abzugsposten sind im rechtlich beurteilten Umfang vollständig und überschneidungsfrei"
    a.entriesDistinctAndComplete]

def DeductionAccount.total (a : DeductionAccount) (p : FeeSplit) : Option Nat := do
  if !(a.qualified p).established then none else
    let savings ← a.saved.amount.value?
    let earned ← a.earnedElsewhere.amount.value?
    let missed ← a.maliciouslyNotEarned.amount.value?
    return savings + earned + missed

inductive CalculationHistory where
  | documented (account : DeductionAccount)
  | noCounterproofAfterReview (closed : Evidence)
  | unknown | disputed
  deriving Repr

structure FreeSettlement where
  portions : FeeSplit
  deductions : CalculationHistory
  deriving Repr

def FreeSettlement.candidate (p : FreeSettlement) (e : FreeTermination) (r : Review) : Guard := .all [
  e.operative r,p.portions.sameEnding e.notice r remunerationSource]

def FreeSettlement.regular (p : FreeSettlement) (e : FreeTermination) (r : Review)
    (specialCostRestriction : Guard) : Guard :=
  .all [p.candidate e r,.deny specialCostRestriction]

def FreeSettlement.itemized (p : FreeSettlement) : Guard :=
  match p.deductions with
  | .documented account => account.qualified p.portions
  | .noCounterproofAfterReview _ | .unknown => gap remunerationSource "Konkrete Anrechnungsposten sind vollständig beziffert"
  | .disputed => fact remunerationSource "Konkrete Anrechnungsposten sind streitig" .disputed

def FreeSettlement.agreedAmount (p : FreeSettlement) (e : FreeTermination) (r : Review)
    (specialCostRestriction : Guard) : Option Nat := do
  if !(.all [p.regular e r specialCostRestriction,p.portions.priced e.notice r remunerationSource,
      p.itemized] : Guard).established then none else
    let amounts ← p.portions.prices.value?
    match p.deductions with
    | .documented account =>
      let deductions ← account.total p.portions
      some (amounts.rendered + (amounts.outstanding - deductions))
    | _ => none

def FreeSettlement.counterproof (p : FreeSettlement) (e : FreeTermination) (r : Review) : Guard :=
  let label := "Belegter Vergütungsrest für die unterbliebene Leistung weicht von fünf Prozent ab"
  match p.deductions with
  | .noCounterproofAfterReview closed => fact presumptionSource label (absentEvidence closed)
  | .documented account =>
    let evidence := Guard.all [p.portions.priced e.notice r presumptionSource,account.qualified p.portions]
    if evidence.established false then gap presumptionSource "Ein zurückgewiesener Berechnungsbeleg schließt einen Gegenbeweis nicht aus"
    else .all [evidence,
      match account.total p.portions,p.portions.prices.value? with
      | some deductions,some amounts => .check label
          ((amounts.outstanding - deductions) * 100 != amounts.outstanding * 5)
      | _,_ => gap presumptionSource "Gegenbeweis ist rechnerisch ausgewiesen"]
  | .unknown => gap presumptionSource label
  | .disputed => fact presumptionSource label .disputed

def FreeSettlement.presumed (p : FreeSettlement) (e : FreeTermination) (r : Review)
    (specialCostRestriction : Guard) : Guard := .all [
  p.regular e r specialCostRestriction,p.portions.priced e.notice r presumptionSource,.deny (p.counterproof e r)]

/-- Numerator and denominator of the exact cent amount, with no rounding. -/
def FreeSettlement.presumedAmount (p : FreeSettlement) (e : FreeTermination) (r : Review)
    (specialCostRestriction : Guard) : Option (Nat × Nat) := do
  if !(p.presumed e r specialCostRestriction).established then none else
    let amounts ← p.portions.prices.value?
    some (amounts.rendered * 100 + amounts.outstanding * 5,100)

def branchAt (r : Review) (id : String) (sources : List String) (outcome : String)
    (guard : Guard) (time : Option Tick) : Branch String :=
  {finding r id sources outcome guard with eventAt := if guard.established then time else none}


namespace Examples

open Std.Time
open WorkContracts.Examples (day)

def atDay (d : Day.Ordinal) : AvoidanceGrounds.Moment := day 2030 7 d
def tick (d : Day.Ordinal) : Tick := (atDay d).tick?.getD 0
def work : WorkRef := ⟨"Werkvertrag K64","Restaurierung Ehlers","Toni Neumann","Instandsetzung des Geräts T81"⟩
def contract : Review := ⟨work,atDay 28,.occurred (atDay 2),.yes,.yes,.yes⟩
def key : Key := ⟨work,.whole⟩
def evidence (id recipient : String) (issued received : Day.Ordinal) : Option Access :=
  some (.assessed ⟨id,recipient,⟨tick issued,tick received,.yes,.yes⟩,.yes⟩)
def notice : Notice := ⟨key,"Kündigung U15",work.customer,work.contractor,.occurred (atDay 7),
  evidence "Kündigung U15" work.contractor 7 10,.free,.onReceipt,.yes,.yes,.yes,.yes⟩
def stage : CompletionFile := ⟨work,notice.id,.completed (.occurred (atDay 18)) .yes .unknown⟩
def freeEnd : FreeTermination := ⟨notice,stage⟩
def deferredEnd : FreeTermination := {freeEnd with notice.endAt := .later (tick 16) .yes}
def fees : FeeSplit := ⟨key,notice.id,tick 10,.found ⟨117000,42000,75000⟩,.yes⟩
def credit (cents : Nat) : Credit := ⟨.found cents,.yes⟩
def account : DeductionAccount := ⟨key,notice.id,tick 10,credit 48000,credit 15000,credit 7000,.yes⟩
def itemized : FreeSettlement := ⟨fees,.documented account⟩
def presumedOnly : FreeSettlement := ⟨fees,.noCounterproofAfterReview .yes⟩
def noSpecial : Guard := fact overrunRestrictionSource "Bei dieser Kündigung liegt keine Sonderfolge des § 649 vor" .no

def openIssue (g : Guard) : Bool := !(g.established || g.established false)

set_option maxRecDepth 8192
set_option maxHeartbeats 24000000

theorem customer_receipt_precedes_completion_and_later_effect_has_its_own_cutoff :
    let completedBeforeReceipt := {freeEnd with stage.history := .completed (.occurred (atDay 9)) .yes .unknown}
    let sameTime := {freeEnd with stage.history := .completed (.occurred (atDay 10)) .yes .unknown}
    let noAccess := {freeEnd with notice.access := none}
    let afterIssueBeforeEffect := {contract with asOf := atDay 13}
    let awaitingEffect := {deferredEnd with stage.history := .noCompletionThrough (tick 13) .yes}
    (freeEnd.operative contract).established ∧ (freeEnd.notice.effect contract freeSource).2 = some (tick 10) ∧
    (completedBeforeReceipt.exercised contract).established false ∧ openIssue (sameTime.exercised contract) ∧
    openIssue (noAccess.exercised contract) ∧
    ({freeEnd with notice.extentAliveOnReceipt := .no}.exercised contract).established false ∧
    (awaitingEffect.exercised afterIssueBeforeEffect).established ∧
    (awaitingEffect.operative afterIssueBeforeEffect).established false ∧
    (deferredEnd.notice.effect contract freeSource).2 = some (tick 16) := by decide

theorem contract_fee_is_reduced_by_the_three_independently_linked_credits :
    itemized.agreedAmount freeEnd contract noSpecial = some 47000 ∧
    ({itemized with deductions := .documented {account with saved := credit 51000}}.agreedAmount
      freeEnd contract noSpecial) = some 44000 ∧
    ({itemized with deductions := .documented {account with earnedElsewhere := credit 17000}}.agreedAmount
      freeEnd contract noSpecial) = some 45000 ∧
    ({itemized with deductions := .documented {account with maliciouslyNotEarned := credit 8900}}.agreedAmount
      freeEnd contract noSpecial) = some 45100 ∧
    ({itemized with deductions := .documented {account with entriesDistinctAndComplete := .no}}.agreedAmount
      freeEnd contract noSpecial) = none ∧
    ({itemized with deductions := .documented {account with saved := credit 65000}}.agreedAmount
      freeEnd contract noSpecial) = some 42000 := by decide

theorem five_percent_uses_only_outstanding_price_and_matched_counterproof :
    let matching := {itemized with deductions := .documented {account with maliciouslyNotEarned := credit 8250}}
    presumedOnly.presumedAmount freeEnd contract noSpecial = some (4575000,100) ∧
    (itemized.counterproof freeEnd contract).established ∧
    (itemized.presumed freeEnd contract noSpecial).established false ∧
    openIssue ({itemized with deductions := .documented {account with notice := "Fremde Kündigung"}}.presumed
      freeEnd contract noSpecial) ∧
    openIssue ({itemized with deductions := .unknown}.presumed freeEnd contract noSpecial) ∧
    matching.agreedAmount freeEnd contract noSpecial = some 45750 ∧
    matching.presumedAmount freeEnd contract noSpecial = some (4575000,100) ∧
    (presumedOnly.regular freeEnd contract .top).established false := by decide

private def cancellationCase (id description : String) (e : FreeTermination) (r : Review := contract) : PackageCase :=
  let result := e.notice.effect r freeSource
  caseFor id description r [
    branchAt r "free-notice-prior-to-completion" [freeSource] "Der Besteller hat sein Kündigungsrecht vor Vollendung ausgeübt."
      (e.exercised r) (e.notice.receipt r freeSource).2,
    branchAt r "free-termination-takes-effect" [freeSource] "Die Kündigung beendet den Werkvertrag im geprüften Zeitpunkt."
      (e.operative r) result.2]

private def settlementCase (id description : String) (p : FreeSettlement) : PackageCase :=
  let actual := p.agreedAmount freeEnd contract noSpecial
  let expected := p.presumedAmount freeEnd contract noSpecial
  let base := p.regular freeEnd contract noSpecial
  let adjustment := fun (source label : String) (field : DeductionAccount → Credit) =>
    branchAt contract ("credit-" ++ source) [source] label
      (.all [base,match p.deductions with
        | .documented items => .all [
            .check "Abzugsposten gehört zu dieser Kündigung"
              (items.key == p.portions.key && items.notice == p.portions.notice && items.atEnding == p.portions.atEnding),
            (field items).qualified source label]
        | .disputed => fact source "Der Abzugsposten ist streitig" .disputed
        | _ => gap source "Der konkrete Abzugsposten ist beziffert und zugeordnet"])
      none
  caseFor id description contract [
    branchAt contract "contractual-fee-subject-to-credits" [remunerationSource]
      "Der Unternehmer kann die vereinbarte Vergütung unter Berücksichtigung der gesetzlichen Abzüge beanspruchen."
      base none,
    branchAt contract "contractual-fee-itemized" [remunerationSource]
      (actual.elim "Vergütung nach konkreten Abzügen ist betragsmäßig offen." (fun n => s!"Vergütung nach Abzügen {n} Cent."))
      (.all [base,p.portions.priced freeEnd.notice contract remunerationSource,p.itemized]) none,
    adjustment savingsSource "Durch die Kündigung ersparte Aufwendungen werden angerechnet." (·.saved),
    adjustment earningsSource "Erwerb aus anderweitig verwendeter Arbeitskraft wird angerechnet." (·.earnedElsewhere),
    adjustment badFaithSource "Böswillig unterlassener anderweitiger Erwerb wird angerechnet." (·.maliciouslyNotEarned),
    branchAt contract "remaining-fee-presumed-five-percent" [presumptionSource]
      (expected.elim "Vergütung unter Anwendung der widerlegbaren Vermutung bleibt offen."
        (fun (n,d) => s!"Rechnerischer Anspruch mit widerlegbarer Vermutung {n}/{d} Cent."))
      (p.presumed freeEnd contract noSpecial) none,
    branchAt contract "five-percent-contradicted-by-itemized-proof" [presumptionSource]
      "Der zugeordnete konkrete Gegenbeweis verdrängt die Fünfprozentvermutung."
      (.all [base,p.counterproof freeEnd contract]) none]

def cases : List PackageCase := [
  cancellationCase "648-ZUGANG-VOR-VOLLENDUNG" "Erklärung und Zugang liegen vor der Vollendung." freeEnd,
  cancellationCase "648-ZUGANG-NACH-VOLLENDUNG" "Der Besteller gibt die Erklärung vor der Vollendung ab. Sie geht erst danach zu."
    {freeEnd with stage.history := .completed (.occurred (atDay 9)) .yes .unknown},
  cancellationCase "648-ZUGANG-OFFEN" "Ob die Erklärung rechtlich zugegangen ist, bleibt offen."
    {freeEnd with notice.access := none},
  cancellationCase "648-ZUGANG-GLEICHE-ZEIT" "Zugang und Vollendung haben dieselbe grobe Zeitmarke. Die Reihenfolge fehlt."
    {freeEnd with stage.history := .completed (.occurred (atDay 10)) .yes .unknown},
  cancellationCase "648-SPAETERER-WIRKUNGSTERMIN" "Der Zugang liegt früher als der rechtlich bestätigte Wirkungstermin." deferredEnd,
  cancellationCase "648-WIRKUNG-NOCH-ZUKUENFTIG" "Der Zugang ist erfolgt. Der spätere Wirkungstermin ist noch nicht eingetreten."
    {deferredEnd with stage.history := .noCompletionThrough (tick 13) .yes} {contract with asOf := atDay 13},
  settlementCase "648-DREI-ABZUEGE" "Drei vollständige und überschneidungsfreie Abzugsposten lassen 47.000 Cent verbleiben."
    itemized,
  settlementCase "648-FUENF-PROZENT" "Der abgeschlossene Beweisstand enthält keinen Gegenbeweis zur gesetzlichen Vermutung."
    presumedOnly,
  settlementCase "648-RECHNUNG-BESTAETIGT-VERMUTUNG" "Die zugeordneten Abzüge ergeben für die unterbliebene Leistung genau fünf Prozent."
    {itemized with deductions := .documented {account with maliciouslyNotEarned := credit 8250}},
  settlementCase "648-GEGENBEWEIS-FREMDER-VERTRAG" "Die Abrechnung bezieht sich auf eine andere Kündigung."
    {itemized with deductions := .documented {account with notice := "Fremde Kündigung"}},
  settlementCase "648-ABZUEGE-OFFEN" "Die vereinbarte Vergütung steht fest. Konkrete Abzüge und ein Gegenbeweis bleiben offen."
    {itemized with deductions := .unknown}
]

end Examples

def package : Package := ⟨"work-termination","Freie Kündigung und vertragliche Vergütung nach § 648 BGB",Examples.cases⟩

end GermanLegalLean.BGB.WorkTermination
