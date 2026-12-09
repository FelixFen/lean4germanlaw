import GermanLegalLean.Statutes.BGB.Receipt
import GermanLegalLean.Statutes.BGB.Deadlines
import GermanLegalLean.Verification.MVP

namespace GermanLegalLean.Examples.CapacityIntegrations

open BGB Verification

private def pendingSource := "bgb.108.1.1.pending"
private def requestSource := "bgb.108.2.2.two-weeks"
private def refusalSource := "bgb.108.2.2.deemed-refusal"
private def receiptSource := "bgb.130.1.1.absence-and-receipt"

private def approvalReceipt : Receipt.Case := {
  id := "C-genehmigung-zugang"
  description := "Die Genehmigung geht dem voll geschäftsfähigen Vertragspartner G im Machtbereich und bei gewöhnlicher Kenntnismöglichkeit zu. Er liest sie zu diesem Zeitpunkt nicht."
  declaration := "Genehmigung R1"
  addressee := "G"
  madeAt := 12
  asOf := 20
  applicableText := .yes
  addressedDeclaration := .yes
  declarationMade := .yes
  inAbsence := .yes
  recipient := .capable
  deliveries := [{
    time := 15
    knownContents := .no
    reachedControl := .yes
    ordinaryKnowledgePossible := .yes }]
  deliveryHistoryClosed := .yes
  countermandHistoryClosed := .yes }

private def openApprovalReceipt : Receipt.Case := {
  approvalReceipt with
  id := "C-genehmigung-zugang-offen"
  description := "Der Zugang bei t=15 ist belegt. Ein früherer Zugangsweg kann noch nicht ausgeschlossen werden. Die bisherige Geschäftsfähigkeitsauswertung braucht eine genaue Zeitmarke."
  deliveryHistoryClosed := .unknown }

def approvalThroughReceipt (input : Receipt.Case) (concernsContract authority : Evidence) : Option LegalCase := do
  if concernsContract != .yes then none else
  let base := minorBase input.id input.description input.asOf
  let stamp ← input.toStamp? "Genehmigung R1" base.situation.counterparty
  let message : Communication := ⟨"Genehmigung R1", stamp, .representative, .counterparty, authority⟩
  return withEvents base [.decision ⟨message, .approves, .statutory⟩]

theorem exactReceiptSupportsApproval :
    (approvalThroughReceipt approvalReceipt .yes .yes).any
      (fun input => caseHas input "contract-approved" .effective) = true := by decide

theorem openOrWrongReceiptCannotSupplyExactTime :
    (approvalThroughReceipt openApprovalReceipt .yes .yes).isNone = true ∧
    (approvalThroughReceipt { approvalReceipt with addressee := "Andere Person" } .yes .yes).isNone = true ∧
    (approvalThroughReceipt approvalReceipt .unknown .yes).isNone = true ∧
    (approvalThroughReceipt approvalReceipt .yes .unknown).any
      (fun input => caseHas input "contract-approved" .openBranch) = true :=
  by decide

private def fromCapacityAssessment (input : LegalCase) (ruleId : String) : Guard :=
  let evaluation := input.assess
  let rule := (evaluation.effective.find? (·.rule.id == ruleId)).map (·.rule) <|>
    evaluation.rules.find? (fun rule => rule.id == ruleId && evaluation.isOpenRule rule)
  match rule with
  | some accepted => accepted.guardAt input.situation.asOf
  | none => .check "Die bezeichnete Folge ist in dieser Geschäftsfähigkeitsauswertung gesperrt"
      false

private def receiptExample (input : Receipt.Case) : PackageCase :=
  let base := input.toPackageCase
  let mapped := approvalThroughReceipt input .yes .yes
  let guard := match mapped with
    | none => Guard.fact "Der vorhandene Auswerter benötigt den genauen Zugang dieser Genehmigung"
        .unknown [receiptSource, pendingSource]
    | some capacityCase => fromCapacityAssessment capacityCase "contract-approved"
  { base with
    premises := base.premises ++ [
      ⟨"Die übermittelte Genehmigung bezieht sich auf den ausgewählten Vertrag K", .yes, .casePremise,
        [pendingSource]⟩,
      ⟨"Die erklärende Person ist für diese Genehmigung gesetzlich vertretungsbefugt", .yes, .casePremise,
        ["bgb.1629.1.1.parental-representation", "bgb.1789.2.1.guardian-representation"]⟩]
    findings := base.findings ++ [
    ⟨"approval-through-receipt", [receiptSource, pendingSource], "Verpflichtungsvertrag K",
      "Die zeitlich belegte Genehmigung erfüllt den Geschäftsfähigkeitsausschnitt des Vertrags.",
      guard, input.exactInitialAccess?⟩] }

private def firstJanuary : Deadlines.Date := ⟨2026, 1, 1, by decide⟩
private def receivedJanuary : Deadlines.Date := ⟨2026, 1, 3, by decide⟩
private def workingJanuary : Deadlines.Date := ⟨2026, 1, 19, by decide⟩
private def followingJanuary : Deadlines.Date := ⟨2026, 1, 20, by decide⟩
private def location := "Ort der Genehmigung im Beispielfall"

/-- In diesen Januarfällen stehen zwei Marken je Kalendertag für Tagesbeginn
    und einen Zeitpunkt im Tageslauf. Die Fallzeitachse beginnt am 1. Januar. -/
private def dayStart (date : Deadlines.Date) : Tick :=
  2 * (date.toDaysSinceUNIXEpoch.val - firstJanuary.toDaysSinceUNIXEpoch.val).toNat

def computedRequest (holiday : Evidence) : ApprovalRequest :=
  let cutoff := Deadlines.evaluate .statute
    (.period receivedJanuary .event (.weeks 2) (.declaration (some location)))
    [⟨workingJanuary, location, holiday⟩]
  request (dayStart receivedJanuary + 1) (cutoff.firstAfter?.map dayStart)

def refusalCase (id description : String) (time : Tick) (holiday : Evidence) : LegalCase :=
  let base := minorBase id description time
  withRequest { base with situation := { base.situation with declarationAt := 1, actAt := 1 } }
    (computedRequest holiday)

private def beforeRefusal := refusalCase "C-frist-letzter-tag"
  "§-108-Aufforderung empfangen am 3. Januar 2026. Am belegten letzten Tag 19. Januar ist die Erklärung noch möglich. Eine Genehmigung ist bis zur betrachteten Marke nicht eingegangen."
  (dayStart workingJanuary + 1) .no

private def afterRefusal := refusalCase "C-frist-abgelaufen"
  "Die am 3. Januar 2026 angelaufene Zweiwochenfrist endet nach der Verschiebung mit Ablauf des 19. Januar. Bei Beginn des 20. Januar liegt laut vollständiger Akte keine Genehmigung vor."
  (dayStart followingJanuary) .no

private def openRefusal := refusalCase "C-frist-feiertag-offen"
  "Ob der 19. Januar am maßgeblichen Ort ein allgemeiner Feiertag ist, ist ungeklärt. Ob die Zweiwochenfrist bei Beginn des 20. Januar abgelaufen ist, bleibt offen."
  (dayStart followingJanuary) .unknown

theorem calendarDeadlineControlsDeemedRefusal :
    (computedRequest .no).firstAfterDeadline = some (dayStart followingJanuary) ∧
    caseHas beforeRefusal "contract-deemed-refusal" .absent = true ∧
    caseHas afterRefusal "contract-deemed-refusal" .effective = true ∧
    (computedRequest .unknown).firstAfterDeadline = none ∧
    caseHas openRefusal "contract-deemed-refusal" .openBranch = true := by decide

private def expirationExample (input : LegalCase) (holiday : Evidence) : PackageCase :=
  let deadlineSources := [requestSource, Deadlines.scopeSource, Deadlines.eventSource,
    Deadlines.monthsSource, Deadlines.workingSource]
  let cutoff := input.contract.request.bind (·.firstAfterDeadline)
  let deadlineGuard := match cutoff with
    | some _ => Guard.top
    | none => .fact "Der Status des 19. Januar als Werktag am maßgeblichen Ort ist belegt"
        .unknown [Deadlines.workingSource]
  let refusalGuard := fromCapacityAssessment input "contract-deemed-refusal"
  { id := input.situation.id, description := input.situation.description,
    asOf := some input.situation.asOf,
    premises := [
      ⟨"Der 19. Januar 2026 ist am bezeichneten Zugangsort ein staatlich anerkannter allgemeiner Feiertag",
        holiday, .casePremise, [Deadlines.workingSource]⟩,
      ⟨"Die Zeitachse beginnt am 1. Januar. Jeder Tag hat eine Marke zum Tagesbeginn und eine im Tageslauf.",
        .yes, .interpretation, [Deadlines.eventSource]⟩],
    findings := [
      ⟨"computed-approval-deadline", deadlineSources, "Genehmigungsfrist",
        "Die kalendarisch ermittelte erste Zeitmarke nach Fristablauf ist belegt.", deadlineGuard, cutoff⟩,
      ⟨"deemed-refusal-after-computed-deadline", refusalSource :: deadlineSources, "Verpflichtungsvertrag K",
        "Die Genehmigung gilt nach Ablauf der konkret berechneten Frist als verweigert.",
        refusalGuard, cutoff⟩] }

def package : Package := {
  id := "capacity-links"
  title := "Zugang und Fristberechnung in der Geschäftsfähigkeitsprüfung (§ 108 BGB)"
  cases := [receiptExample approvalReceipt, receiptExample openApprovalReceipt,
    expirationExample beforeRefusal .no, expirationExample afterRefusal .no, expirationExample openRefusal .unknown] }

end GermanLegalLean.Examples.CapacityIntegrations
