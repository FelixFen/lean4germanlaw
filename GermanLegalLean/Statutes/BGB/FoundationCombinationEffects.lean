import GermanLegalLean.Statutes.BGB.FoundationCombination
import GermanLegalLean.Statutes.BGB.Deadlines
import GermanLegalLean.Statutes.BGB.Form

namespace GermanLegalLean.BGB.FoundationCombinationEffects

open PerformanceBreach (Occurrence Record)
open Deadlines (Date dateText)

abbrev additionSource := "bgb.86f.1.1.addition-effect"
abbrev mergerSource := "bgb.86f.2.1.merger-effect"
abbrev contractDefectsSource := "bgb.86f.3.1.contract-defects-with-final-approval"
abbrev publicationSource := "bgb.86g.1.publish-within-one-month"
abbrev creditorWarningSource := "bgb.86g.2.notice-of-creditor-right"
abbrev deemedPublicationSource := "bgb.86g.3.effective-at-end-of-second-day"
abbrev securitySource := "bgb.86h.1.security-for-earlier-not-demandable-claim"
abbrev filingSource := "bgb.86h.1.1.six-month-written-registration"
abbrev hazardSource := "bgb.86h.1.2.credible-risk-from-combination"

inductive AdministrativeBasis
  | contractApproval
  | decisionWithoutContract
  | unknown
  deriving BEq, Repr

structure Finalization where
  basis : AdministrativeBasis
  made : Occurrence
  stillEffective : Evidence := .unknown
  competentAuthority : Evidence := .unknown
  appliesToThisCombination : Evidence := .unknown
  bindingFinality : Record Occurrence := {}
  finalityMatchesAdministrativeAct : Evidence := .unknown
  contractHasDefect : Evidence := .unknown
  deriving Repr

structure Effects where
  planBeforeTransfer : FoundationCombination.Plan
  assessmentTime : Tick
  finalization : Finalization
  deriving Repr

def Effects.actSources (f : Effects) : List String :=
  match f.planBeforeTransfer.kind with
  | .addition _ => [additionSource]
  | .merger _ => [mergerSource]
  | .unknown => [additionSource, mergerSource]

def Effects.finality (f : Effects) : Guard :=
  let a := f.finalization
  let sources := f.actSources
  .all [f.planBeforeTransfer.sameParties,
    .any [f.planBeforeTransfer.addition, f.planBeforeTransfer.merger],
    match a.basis with
    | .unknown => .fact "Genehmigung oder behördliche Entscheidung als Rechtsgrund bestimmt" .unknown sources
    | _ => .top,
    .fact "Aktenbezogen zuständige Behörde hat gehandelt" a.competentAuthority sources,
    .fact "Verwaltungsakt ist rechtlich wirksam" a.stillEffective sources,
    .fact "Verwaltungsakt betrifft genau den bezeichneten Zusammenschluss" a.appliesToThisCombination sources,
    a.made.observed f.assessmentTime "Behördlicher Ausgangsakt" sources,
    a.bindingFinality.guard "Unanfechtbarkeit des konkreten Verwaltungsakts" sources fun event => .all [
      event.observed f.assessmentTime "Unanfechtbarkeit rechtlich festgestellt" sources,
      .fact "Unanfechtbarkeit betrifft denselben Verwaltungsakt" a.finalityMatchesAdministrativeAct sources,
      .check "Unanfechtbarkeit liegt bei oder nach dem Ausgangsakt" (a.made.atTime ≤ event.atTime)]]

def effectsRules (f : Effects) : List (Branch String) :=
  let plan := f.planBeforeTransfer
  let finality := f.finality
  let addition := Guard.all [finality, plan.addition]
  let merger := Guard.all [finality, plan.merger]
  let source := f.actSources
  let start := f.finalization.bindingFinality.selected.map (·.atTime)
  let assetTransfers := plan.transferors.map fun transferor =>
    ⟨"whole-foundation-assets-transfer-to-successor", source, transferor.foundation,
      s!"Das Stiftungsvermögen von {transferor.foundation} geht als Ganzes auf {plan.receivingFoundation} über.",
      finality, start⟩
  let expirations := plan.transferors.map fun transferor =>
    ⟨"transferor-foundation-ceases-to-exist", source, transferor.foundation,
      "Die übertragende Stiftung erlischt mit Unanfechtbarkeit des maßgeblichen Verwaltungsakts.",
      finality, start⟩
  [⟨"addition-effects-start-with-admin-finality", [additionSource], plan.identity,
    "Die Zulegung wird mit Unanfechtbarkeit des maßgeblichen Verwaltungsakts wirksam.", addition, start⟩,
   ⟨"new-foundation-is-created-by-final-merger", [mergerSource], plan.receivingFoundation,
    "Die neue übernehmende Stiftung entsteht mit Unanfechtbarkeit des maßgeblichen Verwaltungsakts.",
    merger, start⟩,
   ⟨"contract-defect-does-not-undo-final-approval-effects", [contractDefectsSource], plan.identity,
    "Die Wirkungen der unanfechtbaren Genehmigung bleiben bei dem bezeichneten Vertragsmangel bestehen.",
    .all [finality, .check "Unanfechtbarer Verwaltungsakt ist Vertragsgenehmigung"
      (f.finalization.basis == .contractApproval),
      .fact "Der bezeichnete Zulegungs- oder Zusammenlegungsvertrag weist einen Mangel auf"
        f.finalization.contractHasDefect [contractDefectsSource]], start⟩] ++ assetTransfers ++ expirations

structure Insertion where
  day : Date
  established : Evidence := .unknown
  inBundesanzeiger : Evidence := .unknown
  publishedByReceiver : Evidence := .unknown
  identifiesThisCombination : Evidence := .unknown
  sameDayOccurredAfterEffects : Evidence := .unknown
  creditorRightNotice : Evidence := .unknown
  deriving Repr

structure Notice where
  effects : Effects
  assessmentDay : Date
  effectsDay : Option Date := none
  effectsDayMatchesFinality : Evidence := .unknown
  insertion : Record Insertion := {}
  publicationLastDay : Option Date := none
  publicationDeadlineDeterminedForThisEffect : Evidence := .unknown
  deriving Repr

def Insertion.deemedDay (p : Insertion) : Date := p.day.addDays 2

def Notice.effectDate (f : Notice) : Guard := .all [
  f.effects.finality, .fact "Kalendertag der tatsächlich eingetretenen Wirkung richtig zugeordnet"
    f.effectsDayMatchesFinality [publicationSource],
  match f.effectsDay with
  | some day => .check "Wirkungstag liegt bis zum Bewertungsdatum" (compare day f.assessmentDay != .gt)
  | none => .fact "Kalendertag der Unanfechtbarkeit festgestellt" .unknown [publicationSource]]

def Notice.qualifyingInsertion (f : Notice) (p : Insertion) : Guard := .all [
  .fact "Veröffentlichung im Bundesanzeiger tatsächlich festgestellt" p.established [publicationSource],
  .fact "Bundesanzeiger ist das veröffentlichende Medium" p.inBundesanzeiger [publicationSource],
  .fact "Veröffentlichung stammt von der übernehmenden Stiftung" p.publishedByReceiver [publicationSource],
  .fact "Veröffentlichung betrifft genau die wirksam gewordene Zulegung oder Zusammenlegung"
    p.identifiesThisCombination [publicationSource],
  .check "Veröffentlichung liegt bis zum Bewertungsdatum" (compare p.day f.assessmentDay != .gt),
  match f.effectsDay with
  | some day =>
    match compare day p.day with
    | .lt => .top
    | .eq => .fact "Am selben Tag erfolgte die Veröffentlichung nach Eintritt der Wirkungen"
      p.sameDayOccurredAfterEffects [publicationSource]
    | .gt => .bottom
  | none => .fact "Veröffentlichung folgte dem gesetzlichen Eintritt der Wirkungen" .unknown [publicationSource]]

def Insertion.qualifiedCreditorWarning (p : Insertion) : Guard :=
  .fact "Bekanntmachung weist die Gläubiger der beteiligten Stiftungen auf § 86h hin"
    p.creditorRightNotice [creditorWarningSource]

def Notice.deemedAtAssessment (f : Notice) (p : Insertion) : Guard := .all [
  f.qualifyingInsertion p,
  p.qualifiedCreditorWarning,
  .check s!"Das Ende des zweiten Tages {dateText p.deemedDay} liegt vor dem Bewertungsdatum"
    (compare p.deemedDay f.assessmentDay == .lt)]

def Notice.withinMonth (f : Notice) (p : Insertion) : Guard := .all [
  .fact "Letzter Tag der gesetzlichen Bekanntmachungsfrist ist für dieses Wirkungsereignis rechtlich bestimmt"
    f.publicationDeadlineDeterminedForThisEffect [publicationSource],
  .assumed "Die Monatsfrist bezieht sich auf die bewirkte Bekanntmachung nach § 86g Satz 3"
    true [publicationSource, deemedPublicationSource],
  match f.publicationLastDay with
  | some day => .check s!"Bewirkungsdatum {dateText p.deemedDay} liegt bis zum letzten zulässigen Tag {dateText day}"
      (compare p.deemedDay day != .gt)
  | none => .fact "Letzter Tag der Monatsfrist bekannt" .unknown [publicationSource]]

def noticeRules (f : Notice) : List (Branch String) :=
  let sub := f.effects.planBeforeTransfer.receivingFoundation
  let scope := f.effectDate
  [⟨"successor-must-announce-combination-in-bundesanzeiger", [publicationSource], sub,
    "Die übernehmende Stiftung hat den wirksam gewordenen Zusammenschluss innerhalb eines Monats im Bundesanzeiger bekannt zu machen.",
    f.effects.finality, none⟩,
   ⟨"combination-notice-must-advise-creditors", [creditorWarningSource], sub,
    "Die Bekanntmachung muss die Gläubiger auf ihr Recht nach § 86h hinweisen.",
    f.effects.finality, none⟩,
   ⟨"combination-notice-has-creditor-rights-warning", [creditorWarningSource], sub,
    "Die bezeichnete Veröffentlichung enthält den Hinweis auf das Gläubigerrecht.",
    .all [scope, f.insertion.guard "Veröffentlichung zum aktuellen Zusammenschluss" [creditorWarningSource] fun p =>
      .all [f.qualifyingInsertion p, p.qualifiedCreditorWarning]], none⟩,
   ⟨"combination-notice-deemed-given-at-end-of-second-day", [deemedPublicationSource], sub,
    "Die Bekanntmachung gilt mit Ablauf des zweiten Tages nach der zugeordneten Veröffentlichung als bewirkt.",
    .all [scope, f.insertion.guard "Zu prüfende Veröffentlichung" [deemedPublicationSource]
      f.deemedAtAssessment], none⟩,
   ⟨"combination-notice-deemed-given-within-month", [publicationSource, deemedPublicationSource], sub,
    "Die Bekanntmachung ist im bezeichneten Monatszeitraum bewirkt worden.",
    .all [scope, f.insertion.guard "Zu prüfende Veröffentlichung" [publicationSource] fun p =>
      .all [f.deemedAtAssessment p, f.withinMonth p]], none⟩]

structure CreditorFiling where
  day : Date
  receivedByReceiver : Evidence := .unknown
  concernsSameClaim : Evidence := .unknown
  identifiesLegalBasis : Evidence := .unknown
  specifiesAmount : Evidence := .unknown
  writtenForm : Form.Facts := {}
  crediblyShowsCombinationRisk : Evidence := .unknown
  deriving Repr

structure CreditorCase where
  notice : Notice
  creditor : String
  claim : String
  creditorOfParticipatingFoundation : Evidence := .unknown
  claimAroseAt : Option Tick := none
  creditorCannotDemandPerformanceYet : Evidence := .unknown
  filing : Record CreditorFiling
  filingPurposeForDeadline : Deadlines.Purpose := .unknown
  holidays : Deadlines.Holidays := []
  earlierFilingLegallySufficient : Evidence := .unknown
  deriving Repr

def CreditorCase.claimPrecedesEffects (c : CreditorCase) : Guard :=
  c.notice.effects.finalization.bindingFinality.guard "Maßgeblicher Eintritt der Zusammenschlusswirkungen"
    [securitySource] fun final =>
    match c.claimAroseAt with
    | none => .fact "Entstehungszeitpunkt des konkret bezeichneten Anspruchs festgestellt" .unknown [securitySource]
    | some arose => .check "Der Anspruch ist vor den Zusammenschlusswirkungen entstanden" (arose < final.atTime)

def CreditorCase.withinFilingPeriod (c : CreditorCase) (f : CreditorFiling) (p : Insertion) : Guard :=
  let date := p.deemedDay
  let rel := compare date f.day
  let deadline := Deadlines.evaluate .statute (.period date .event (.months 6) c.filingPurposeForDeadline)
    c.holidays
  if rel != .lt then
    .fact "Diese vor oder am Ende des Bekanntmachungstags eingereichte Anmeldung ist nach gesonderter Rechtsprüfung fristwahrend"
      c.earlierFilingLegallySufficient [filingSource, deemedPublicationSource]
  else
    match deadline.lastDay? with
    | none => .fact "Sechsmonatsfrist einschließlich gegebenenfalls örtlicher Werktagskorrektur berechnet"
        .unknown [filingSource, Deadlines.workingSource]
    | some day => .all [
        .fact "Frühester für die Anmeldung maßgeblicher Bekanntmachungstag bestimmt" .yes
          [deemedPublicationSource, Deadlines.eventSource, Deadlines.monthsSource],
        .check s!"Eingang am {dateText f.day} liegt bis zum Ablauf der Sechsmonatsfrist am {dateText day}"
          (compare f.day day != .gt)]

def CreditorCase.validFiling (c : CreditorCase) (f : CreditorFiling) : Guard := .all [
  .check "Anmeldung liegt bis zum Bewertungsdatum" (compare f.day c.notice.assessmentDay != .gt),
  .fact "Anmeldung ging der übernehmenden Stiftung zu" f.receivedByReceiver [filingSource],
  .fact "Anmeldung bezieht sich auf denselben Anspruch" f.concernsSameClaim [filingSource],
  .fact "Anmeldung bezeichnet den Grund des Anspruchs" f.identifiesLegalBasis [filingSource],
  .fact "Anmeldung bezeichnet die Höhe des Anspruchs" f.specifiesAmount [filingSource],
  Form.writtenForm f.writtenForm,
  .any [
    c.notice.insertion.guard "Für den Fristbeginn einschlägige wirksame Bekanntmachung"
      [deemedPublicationSource, filingSource] fun p => .all [
        c.notice.deemedAtAssessment p, c.withinFilingPeriod f p],
    .all [.deny (c.notice.insertion.guard "Ordnungsgemäß bewirkte fristauslösende Bekanntmachung"
        [deemedPublicationSource, filingSource] c.notice.deemedAtAssessment),
      .fact "Anmeldung ohne bereits bewirkte ordnungsgemäße Bekanntmachung ist rechtlich fristwahrend"
        c.earlierFilingLegallySufficient [filingSource, deemedPublicationSource]]]]

def creditorRules (c : CreditorCase) : List (Branch String) :=
  let subject := s!"{c.creditor} · {c.claim}"
  let scope := Guard.all [c.notice.effectDate,
    .check "Gläubiger und konkreter Anspruch bezeichnet" (!c.creditor.isEmpty && !c.claim.isEmpty),
    .fact "Gläubiger gehört zu einer beteiligten Stiftung im Sinne des § 86g"
      c.creditorOfParticipatingFoundation [securitySource]]
  let preliminary := Guard.all [scope, c.claimPrecedesEffects,
    .fact "Erfüllung des bezeichneten Anspruchs kann noch nicht verlangt werden"
      c.creditorCannotDemandPerformanceYet [securitySource]]
  let filing := c.filing.guard "Fristgebundene schriftliche Anmeldung" [filingSource]
    (c.validFiling ·)
  let danger := c.filing.guard "Mit der Anmeldung glaubhaft gemachte Gefährdung" [hazardSource] fun f => .all [
    .check "Anmeldung liegt bis zum Bewertungsdatum" (compare f.day c.notice.assessmentDay != .gt),
    .fact "Die Glaubhaftmachung betrifft denselben Anspruch" f.concernsSameClaim [hazardSource],
    .fact "Erfüllungsgefährdung gerade durch die Zulegung oder Zusammenlegung glaubhaft gemacht"
      f.crediblyShowsCombinationRisk [hazardSource]]
  [⟨"creditor-made-written-identifiable-filing-in-time", [filingSource, deemedPublicationSource], subject,
    "Die Anmeldung des Anspruchs nach Grund und Höhe erfüllt Schriftform, Empfänger und Frist.",
    .all [scope, filing], none⟩,
   ⟨"creditor-established-combination-specific-risk", [hazardSource], subject,
    "Eine durch den Zusammenschluss verursachte Erfüllungsgefährdung wurde mit der Anmeldung glaubhaft gemacht.",
    .all [scope, danger], none⟩,
   ⟨"receiving-foundation-must-provide-security", [securitySource, filingSource, hazardSource], subject,
    "Die übernehmende Stiftung muss für den bezeichneten noch nicht zu erfüllenden Anspruch Sicherheit leisten.",
    .all [preliminary, c.filing.guard "Dieselbe Anmeldung trägt sämtliche Anspruchsvoraussetzungen"
      [filingSource, hazardSource] fun f => .all [c.validFiling f,
        .fact "Diese Anmeldung macht die Erfüllungsgefährdung durch den Zusammenschluss glaubhaft"
          f.crediblyShowsCombinationRisk [hazardSource]]], none⟩]

private def happened (name : String) (atTime : Tick) : Occurrence := ⟨name, atTime, .yes⟩

private def only (entry : α) : Record α := ⟨some entry, .yes⟩

private def absent : Record α := ⟨none, .yes⟩

private def date := Std.Time.PlainDate.ofYearMonthDayClip

def completedAddition : Effects := {
  planBeforeTransfer := FoundationCombination.addition, assessmentTime := 24,
  finalization := {
    basis := .contractApproval, made := happened "Genehmigung Z1" 12,
    stillEffective := .yes, competentAuthority := .yes, appliesToThisCombination := .yes,
    bindingFinality := only (happened "Unanfechtbarkeit derselben Genehmigung" 18),
    finalityMatchesAdministrativeAct := .yes, contractHasDefect := .yes } }

def completedMerger : Effects := {
  completedAddition with
  planBeforeTransfer := FoundationCombination.merger,
  finalization := { completedAddition.finalization with
    basis := .decisionWithoutContract, made := happened "Behördliche Zusammenlegung M1" 12 } }

def actualInsertion : Insertion := {
  day := date 2024 2 27, established := .yes, inBundesanzeiger := .yes,
  publishedByReceiver := .yes, identifiesThisCombination := .yes, creditorRightNotice := .yes }

def announced : Notice := {
  effects := completedAddition, assessmentDay := date 2024 3 1, effectsDay := some (date 2024 2 20),
  effectsDayMatchesFinality := .yes, insertion := only actualInsertion,
  publicationLastDay := some (date 2024 3 20), publicationDeadlineDeterminedForThisEffect := .yes }

def paperFiling : Form.Facts :=
  { declarations := .single { actualDocument := .yes, handwrittenNameSignature := .yes } }

def filed : CreditorFiling := {
  day := date 2024 8 29, receivedByReceiver := .yes, concernsSameClaim := .yes,
  identifiesLegalBasis := .yes, specifiesAmount := .yes,
  writtenForm := paperFiling, crediblyShowsCombinationRisk := .yes }

def securityClaim : CreditorCase := {
  notice := { announced with assessmentDay := date 2024 8 31 },
  creditor := "Gläubiger G", claim := "Anspruch S1",
  creditorOfParticipatingFoundation := .yes, claimAroseAt := some 17,
  creditorCannotDemandPerformanceYet := .yes, filing := only filed,
  filingPurposeForDeadline := .declaration (some "Fulda"),
  holidays := [⟨date 2024 8 29, "Fulda", .no⟩] }

private def status (branches : List (Branch String)) (key : String) : Option Evidence :=
  (branches.find? fun branch => branch.id == key).map fun branch =>
    if branch.supported then .yes else if branch.guard.established false then .no else .unknown

private def onsetOf (branches : List (Branch String)) (key : String) : Option Tick :=
  (branches.find? fun branch => branch.id == key && branch.supported).bind (·.eventAt)

theorem finalityTransfersAssetsAndDefectiveContractIsNotASecondGate :
    onsetOf (effectsRules completedAddition) "addition-effects-start-with-admin-finality" = some 18 ∧
    onsetOf (effectsRules completedAddition) "whole-foundation-assets-transfer-to-successor" = some 18 ∧
    onsetOf (effectsRules completedAddition) "transferor-foundation-ceases-to-exist" = some 18 ∧
    status (effectsRules completedAddition) "contract-defect-does-not-undo-final-approval-effects" = some .yes ∧
    status (effectsRules { completedAddition with assessmentTime := 17 })
      "addition-effects-start-with-admin-finality" = some .no ∧
    status (effectsRules { completedAddition with finalization := { completedAddition.finalization with
      finalityMatchesAdministrativeAct := .no } }) "addition-effects-start-with-admin-finality" = some .no ∧
    onsetOf (effectsRules completedMerger) "new-foundation-is-created-by-final-merger" = some 18 ∧
    ((effectsRules completedMerger).filter fun b => b.id == "transferor-foundation-ceases-to-exist" && b.supported).length = 2 := by decide

theorem noticeDeemedOnlyAfterSecondCalendarDayOfProperPublication :
    actualInsertion.deemedDay = date 2024 2 29 ∧
    status (noticeRules announced) "combination-notice-deemed-given-at-end-of-second-day" = some .yes ∧
    status (noticeRules { announced with assessmentDay := date 2024 2 29 })
      "combination-notice-deemed-given-at-end-of-second-day" = some .no ∧
    status (noticeRules { announced with insertion := only { actualInsertion with inBundesanzeiger := .no } })
      "combination-notice-deemed-given-at-end-of-second-day" = some .no ∧
    status (noticeRules { announced with insertion := only { actualInsertion with creditorRightNotice := .no } })
      "combination-notice-deemed-given-at-end-of-second-day" = some .no ∧
    status (noticeRules { announced with effectsDay := some actualInsertion.day })
      "combination-notice-deemed-given-at-end-of-second-day" = some .unknown ∧
    status (noticeRules { announced with publicationLastDay := some (date 2024 2 28) })
      "combination-notice-deemed-given-within-month" = some .no := by decide

theorem securityUsesSameFilingAndSixMonthBoundaryForPriorUndueClaim :
    status (creditorRules securityClaim) "receiving-foundation-must-provide-security" = some .yes ∧
    status (creditorRules { securityClaim with filing := only { filed with day := date 2024 8 30 } })
      "receiving-foundation-must-provide-security" = some .no ∧
    status (creditorRules { securityClaim with claimAroseAt := some 18 })
      "receiving-foundation-must-provide-security" = some .no ∧
    status (creditorRules { securityClaim with creditorCannotDemandPerformanceYet := .no })
      "receiving-foundation-must-provide-security" = some .no ∧
    status (creditorRules { securityClaim with filing := only { filed with crediblyShowsCombinationRisk := .unknown } })
      "creditor-made-written-identifiable-filing-in-time" = some .yes ∧
    status (creditorRules { securityClaim with filing := only { filed with crediblyShowsCombinationRisk := .unknown } })
      "receiving-foundation-must-provide-security" = some .unknown ∧
    status (creditorRules { securityClaim with holidays := [] })
      "receiving-foundation-must-provide-security" = some .unknown ∧
    status (creditorRules { securityClaim with notice := { securityClaim.notice with
      insertion := only { actualInsertion with creditorRightNotice := .no } } })
      "receiving-foundation-must-provide-security" = some .unknown := by decide

private def sample (id description : String) (branches : List (Branch String)) (asOf : Tick := 24) : PackageCase :=
  ⟨id, description, branches, some asOf, [], []⟩

def cases : List PackageCase := [
  sample "fce-addition" "Unanfechtbarkeit der Zulegungsgenehmigung bei t=18 trotz dokumentierten Vertragsmangels."
    (effectsRules completedAddition),
  sample "fce-before-finality" "Bewertung bei t=17 vor Eintritt der Unanfechtbarkeit bei t=18."
    (effectsRules { completedAddition with assessmentTime := 17 }) 17,
  sample "fce-wrong-finality" "Die Unanfechtbarkeit ist für einen anderen Verwaltungsakt belegt."
    (effectsRules { completedAddition with finalization := { completedAddition.finalization with
      finalityMatchesAdministrativeAct := .no } }),
  sample "fce-merger" "Die neue Stiftung entsteht bei Unanfechtbarkeit der Entscheidung und übernimmt beide Gesamtvermögen."
    (effectsRules completedMerger),
  sample "fce-publication" "Veröffentlichung am 27. Februar 2024. Ablauf des zweiten Tages am Schalttag. Bewertung am 1. März."
    (noticeRules announced),
  sample "fce-second-day-still-running" "Bewertung am 29. Februar im Tagesmodell vor Ablauf des zweiten Tages."
    (noticeRules { announced with assessmentDay := date 2024 2 29 }),
  sample "fce-no-qualifying-medium" "Bekanntmachung wurde außerhalb des Bundesanzeigers veröffentlicht."
    (noticeRules { announced with insertion := only { actualInsertion with inBundesanzeiger := .no } }),
  sample "fce-no-warning" "Die Veröffentlichung enthält keinen Hinweis auf das Gläubigerrecht."
    (noticeRules { announced with insertion := only { actualInsertion with creditorRightNotice := .no } }),
  sample "fce-late-deemed-publication" "Der rechtlich bestimmte letzte Tag liegt einen Tag vor dem bewirkten Bekanntmachungstag."
    (noticeRules { announced with publicationLastDay := some (date 2024 2 28) }),
  sample "fce-security-on-last-day" "Ein früherer, noch nicht zu erfüllender Anspruch wird am letzten Tag schriftlich angemeldet und konkret gefährdet."
    (creditorRules securityClaim),
  sample "fce-security-late" "Schriftliche Anmeldung erst am Tag nach der kalendarisch bestimmten Grenze."
    (creditorRules { securityClaim with filing := only { filed with day := date 2024 8 30 } }),
  sample "fce-claim-did-not-precede-effects" "Der Anspruch entsteht zum selben Zeitpunkt wie die Zusammenschlusswirkungen."
    (creditorRules { securityClaim with claimAroseAt := some 18 }),
  sample "fce-claim-demandable" "Der Gläubiger kann Erfüllung bereits verlangen."
    (creditorRules { securityClaim with creditorCannotDemandPerformanceYet := .no }),
  sample "fce-risk-open" "Die zugeordnete Gefährdung ist trotz rechtzeitiger Anmeldung noch nicht glaubhaft gemacht."
    (creditorRules { securityClaim with filing := only { filed with crediblyShowsCombinationRisk := .unknown } }),
  sample "fce-holiday-open" "Für den maßgeblichen Tag und Ort fehlt der Feiertagsbefund."
    (creditorRules { securityClaim with holidays := [] }),
  sample "fce-filing-before-notice-open" "Die Anmeldung ging vor einer ordnungsgemäßen Bekanntmachung ein. Rechtsbefund zur Fristwahrung fehlt."
    (creditorRules { securityClaim with filing := only { filed with day := date 2024 2 23 } })]

def package : Package := ⟨"foundation-combination-effects",
  "Vermögensübergang, Bekanntmachung und Gläubigerschutz (§§ 86f–86h BGB)", cases⟩

end GermanLegalLean.BGB.FoundationCombinationEffects
