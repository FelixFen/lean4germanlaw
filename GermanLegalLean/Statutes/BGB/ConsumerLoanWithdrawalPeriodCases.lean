import GermanLegalLean.Statutes.BGB.ConsumerLoanWithdrawalPeriods
import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.BGB.ConsumerLoanWithdrawalPeriodCases

open ConsumerLoanWithdrawalPeriods
open AvoidanceGrounds (Moment)
open LoanObligations (LoanRef)
open Std.Time

set_option maxRecDepth 16000
set_option maxHeartbeats 36000000

def date (year : Int) (month : Month.Ordinal) (day : Day.Ordinal) (second : Fin 86400 := 0) : Moment :=
  ⟨PlainDate.ofYearMonthDayClip year month day,second⟩
def when (year : Int) (month : Month.Ordinal) (day : Day.Ordinal) (second : Fin 86400 := 0) : Tick :=
  (date year month day second).tick?.getD 0

def ref := (⟨"Privatdarlehen B61","Darlehensservice Markt","J. Ehlers"⟩ : LoanRef)
def estateRef := {ref with loan := "Grundpfandrechtlich gesichertes Darlehen U34"}
def received (reference : LoanRef) (id : String) (stamp : Moment) : LoanCommunication :=
  ⟨reference,id,reference.lender,reference.borrower,.occurred stamp,.yes⟩
def scopeFor (reference : LoanRef) (family : Family) (closing : Moment := date 2032 1 20) :
    ConsumerLoanWithdrawalPeriods.Context :=
  let transaction : ConsumerLoanScope.Context := ⟨reference,closing,date 2033 6 1,.concluded,.given .yes,.given .yes,.yes,.yes,.yes⟩
  let ordinary : ConsumerLoanScope.Facts := ⟨transaction,.yes,.absent .yes,.absent .yes,.absent .yes,
    .absent .yes,.absent .yes,.absent .yes,⟨none,.yes⟩,.absent .yes⟩
  let qualifying := match family with
    | .general => ordinary
    | .immovable => {ordinary with security := .recorded ⟨reference,"Grundpfandrecht W7",.groundLien,.yes⟩}
  ⟨⟨qualifying,.absent .yes,.absent .yes,.absent .yes⟩,family,.yes⟩

def ordinary := scopeFor ref .general
def mortgage := scopeFor estateRef .immovable
def doc (reference : LoanRef) (stamp : Moment) : InitialDocument :=
  ⟨received reference "Darlehensunterlagen" stamp,"Urkunde C61",.contractInstrumentForBorrower,.yes,.yes,.yes,.yes⟩
def allDocuments := doc ref (date 2032 1 25)
def containsGaps := {allDocuments with allLegallyRequiredGeneralInformationContained := .no}
def lateMortgage := doc estateRef (date 2032 1 29)
def financeAdvisory (stamp : Moment) : AdviceForGeneralLimit :=
  ⟨received ref "Konkrete Belehrung zum Widerruf" stamp,.yes,.yes⟩
def curesAt (reference : LoanRef) (stamp : Moment) : Correction :=
  .external ⟨received reference "Einschlägige Nachholung" stamp,"Urkunde C61",.yes⟩
def plain : Clock := {
  context := ordinary, initial := .recorded allDocuments, revision := .noneRequired .yes,
  generalAdvice := .recorded (financeAdvisory (date 2032 1 25)),normalPurpose := .other,extinctionPurpose := .other }
def cured : Clock := {
  plain with initial := .recorded containsGaps, correction := curesAt ref (date 2032 1 31) }
def immovable : Clock := {
  context := mortgage,initial := .recorded lateMortgage,normalPurpose := .other,extinctionPurpose := .other }
def immovableMissing := {lateMortgage with mortgageWithdrawalInformationContained := .no}
def immovableRepaired : Clock :=
  {immovable with initial := .recorded immovableMissing,correction := curesAt estateRef (date 2032 1 31)}
def copied : Clock := {
  cured with revision := .external .yes (.recorded ⟨received ref "Berichtigte Abschrift" (date 2032 2 5),"Urkunde C61",.yes⟩) }
def copyHasTwoDates : Clock := {cured with revision := .external .yes (.recorded
  ⟨received ref "Darlehensunterlagen" (date 2032 2 5),"Urkunde C61",.yes⟩)}
def sameMessageForCorrectionAndCopy : Clock := {cured with revision := .external .yes (.recorded
  ⟨received ref "Einschlägige Nachholung" (date 2032 2 5),"Urkunde C61",.yes⟩)}
def adviceAliasesFirstCopy : AdviceForGeneralLimit :=
  ⟨received ref "Darlehensunterlagen" (date 2032 1 29),.yes,.yes⟩
def sameMessageForFirstCopyAndAdvice : Clock := {plain with generalAdvice := .recorded adviceAliasesFirstCopy}
def overdueCorrection : Clock := {cured with
  correction := curesAt ref (date 2033 2 21), generalAdvice := .recorded (financeAdvisory (date 2033 2 21)) }
def openG (g : Guard) : Bool := !g.established && !g.established false

def declaration : LoanCommunication := ⟨ref,"Widerruf B61",ref.borrower,ref.lender,.unknown,.unknown⟩
def medium : Form.DeclarationFacts := {
  declarationOnMedium := .yes, personallyAddressed := .yes, sufficientlyAccessibleRetention := .yes, unchangedReproduction := .yes }
def paper : MediumUse := ⟨declaration,.occurred (date 2032 2 3),.paper,.unknown,.yes,.yes⟩
def digital : MediumUse :=
  {paper with used := .other "Speicherbares Postfach" medium, designatedInThisContract := .yes}
def otherDurable : MediumUse := {digital with designatedInThisContract := .no}
def ephemeral : MediumUse :=
  {otherDurable with used := .other "Flüchtiges Fenster" {medium with sufficientlyAccessibleRetention := .no}}

private def timeOf (c : Clock) : Option Tick := c.periodStart.2.bind (fun (stamp,_) => stamp.tick?)

theorem a_qualified_instrument_is_required_after_conclusion_or_before_it_with_later_start :
    plain.initialTime.1.established ∧
    timeOf plain = some (when 2032 1 25) ∧
    plain.calendarEnd.2 = some (when 2032 2 8 86399) ∧
    timeOf {plain with initial := .recorded (doc ref (date 2032 1 17))} = some (when 2032 1 20) ∧
    (timeOf {plain with initial := .absent .yes}).isNone ∧
    openG ({plain with initial := .unknown}.initialTime.1) ∧
    (timeOf {plain with context := scopeFor ref .general (date 2026 11 19)}).isNone :=
  by decide +kernel

theorem other_identified_durable_medium_avoids_the_specific_objection :
    (paper.primary ordinary).established ∧
    (digital.primary ordinary).established ∧
    (otherDurable.primary ordinary).established false ∧
    (otherDurable.otherDurableNoInvalidityForThatReason ordinary).established ∧
    (ephemeral.otherDurableNoInvalidityForThatReason ordinary).established false ∧
    openG ({otherDurable with designatedInThisContract := .unknown}.otherDurableNoInvalidityForThatReason ordinary) ∧
    (paper.primary mortgage).established false :=
  by decide +kernel

theorem month_for_correction_differs_from_general_end_and_mortgage_requires_its_withdrawal_information :
    timeOf cured = some (when 2032 1 31) ∧
    cured.calendarEnd.2 = some (when 2032 2 29 86399) ∧
    timeOf {cured with correction := .absent} = none ∧
    timeOf immovableRepaired = some (when 2032 1 31) ∧
    immovableRepaired.calendarEnd.2 = some (when 2032 2 29 86399) ∧
    timeOf {immovable with initial := .recorded {lateMortgage with allLegallyRequiredGeneralInformationContained := .no}}
      = some (when 2032 1 29) ∧
    timeOf {immovable with initial := .recorded immovableMissing,correction := .absent} = none :=
  by decide +kernel

theorem mortgage_uses_later_instrument_and_general_limit_uses_conclusion_with_advice :
    immovable.absoluteLast.2 = some (when 2033 2 12 86399) ∧
    ({immovable with initial := .recorded (doc estateRef (date 2032 1 13))}.absoluteLast.2) = some (when 2033 2 3 86399) ∧
    plain.absoluteLast.2 = some (when 2033 2 3 86399) ∧
    ({plain with generalAdvice := .absent .yes}.absoluteLast.1).established false ∧
    openG ({plain with generalAdvice := .unknown}.absoluteLast.1) ∧
    openG overdueCorrection.absoluteLast.1 ∧
    ({overdueCorrection with afterOrdinaryCap := .effectiveFromLaterInformation}.absoluteLast.2)
      = some (when 2033 2 21 - 1) ∧
    ({overdueCorrection with afterOrdinaryCap := .onlyInformationByOrdinaryCap}.absoluteLast.1).established false :=
  by decide +kernel

theorem revised_copy_delays_the_regular_start_without_moving_the_general_limit :
    timeOf copied = some (when 2032 2 5) ∧
    copied.calendarEnd.2 = some (when 2032 3 5 86399) ∧
    copied.absoluteLast.2 = plain.absoluteLast.2 ∧
    (copyHasTwoDates.periodStart.1.gaps.any (·.evidence == .disputed)) ∧
    timeOf {copied with revision := .external .yes (.absent .yes)} = none ∧
    timeOf {copied with revision := .external .yes (.recorded
      ⟨received ref "Erst viel später überlassene Abschrift" (date 2033 2 8),"Urkunde C61",.yes⟩)} = none :=
  by decide +kernel

theorem only_the_deduction_using_conflicting_delivery_records_remains_disputed :
    sameMessageForCorrectionAndCopy.correctionTime.1.established ∧
    sameMessageForCorrectionAndCopy.revisedTime.1.established ∧
    (sameMessageForCorrectionAndCopy.periodStart.1.gaps.any (·.evidence == .disputed)) ∧
    sameMessageForCorrectionAndCopy.periodStart.2.isNone ∧
    sameMessageForFirstCopyAndAdvice.initialTime.1.established ∧
    (sameMessageForFirstCopyAndAdvice.absoluteLast.1.gaps.any (·.evidence == .disputed)) ∧
    sameMessageForFirstCopyAndAdvice.absoluteLast.2.isNone ∧
    timeOf sameMessageForFirstCopyAndAdvice = some (when 2032 1 25) :=
  by decide +kernel

private def branch (c : ConsumerLoanWithdrawalPeriods.Context) (id source effect : String)
    (g : Guard) (atTime : Option Tick := none) : Branch String :=
  ⟨id,[source],c.loan.context.reference.loan,effect,g,if g.established then atTime else none⟩

private def caseOf (id description : String) (c : Clock) (use : Option MediumUse := none) : PackageCase :=
  let basis := c.context
  let (documents,d) := c.initialTime
  let (correction,fixedAt) := c.correctionTime
  let (revised,receivedCopy) := c.revisedTime
  let (period,start) := c.periodStart
  let (limit,last) := c.absoluteLast
  let (ending,expires) := c.calendarEnd
  let applying (test : MediumUse → ConsumerLoanWithdrawalPeriods.Context → Guard) :=
    match use with | some u => test u basis | none => .fact "Medium der konkreten Widerrufserklärung ist nicht betrachtet" .unknown
  let receiptOfRevised := match c.revision with
    | .noneRequired .yes => .bottom
    | _ => Guard.all [revised,if receivedCopy.isSome then .top
        else .fact "Tatsächlicher Empfang der erforderlichen berichtigten Abschrift ist geklärt" .unknown [revisedSource]]
  ⟨"356b-" ++ id,description,[
    branch basis "verified-document" instrumentSource "Erste zugeordnete Urkunde, Antrag oder Abschrift wurde bereitgestellt."
      documents (d.bind Moment.tick?),
    branch basis "designated-medium" mediumSource "Der abgegebene Widerruf benutzt Papier oder einen gewählten vertraglich bezeichneten dauerhaften Datenträger."
      (applying MediumUse.primary),
    branch basis "other-durable-medium-saved" substituteMediumSource "Das benutzte andere dauerhafte Medium macht den Widerruf aus diesem Grund nicht unwirksam."
      (applying MediumUse.otherDurableNoInvalidityForThatReason),
    branch basis "correction-timing"
      (if basis.family == .general then generalCorrectionSource else mortgageCorrectionSource)
      "Nachholung der für diesen Vertrag ursprünglich fehlenden einschlägigen Angaben ist zeitlich belegt."
      correction (fixedAt.bind Moment.tick?),
    branch basis "one-month-period" monthSource "Die auf juristisch geprüfter Nachholung beruhende Monatsfrist beginnt zu diesem Zeitpunkt."
      (.all [period,match start with
        | some (_, .months 1) => .top
        | some _ => .bottom
        | none => .fact "Nachholung und Beginn einer Monatsfrist sind noch entscheidungserheblich" .unknown [monthSource]])
      (start.bind (fun (k,_) => k.tick?)),
    branch basis "absolute-last-instant"
      (if basis.family == .general then generalLimitSource else mortgageLimitSource)
      "Letzter Zeitpunkt einschließlich der einschlägigen äußersten gesetzlichen Frist ist bestimmt."
      limit last,
    branch basis "corrected-copy-received" revisedSource "Die nach § 494 Abs. 7 erforderliche berichtigte Vertragsabschrift ist erhalten."
      receiptOfRevised (receivedCopy.bind Moment.tick?),
    branch basis "general-absolute-limit-preserved" preservedLimitSource
      "Eine erforderliche spätere Abschrift verschiebt die einschlägige gesetzliche Höchstfrist des Allgemein-Verbraucherdarlehens nicht."
      (.all [receiptOfRevised,limit]) last,
    branch basis "actual-end" monthSource "Der unter den einschlägigen Einzelfristen maßgebliche letzte Zeitpunkt ist berechnet."
      ending expires
  ],basis.loan.context.evaluationMark,[],[]⟩

def package : Package := ⟨"consumer-loan-withdrawal-periods","Wirkung von Unterlagen, Nachholung und Fristen beim Verbraucherdarlehen nach § 356b BGB",[
  caseOf "DOCUMENT-AND-PAPER" "Das neue Allgemein-Verbraucherdarlehen wird vollständig dokumentiert. Die Erklärung ist auf Papier abgegeben." plain (some paper),
  caseOf "NO-QUALIFIED-INSTRUMENT" "Keine der in Absatz 1 genannten Unterlagen ist nach vollständiger Prüfung bereitgestellt."
    {plain with initial := .absent .yes},
  caseOf "OLD-LOAN" "Ein vor dem 20. November 2026 geschlossenes Darlehen fällt in die bisherige Fassung."
    {plain with context := scopeFor ref .general (date 2026 11 19)},
  caseOf "DESIGNATED-MEDIUM" "Der Darlehensnehmer benutzt das zugängliche und vertraglich benannte elektronische Postfach." plain (some digital),
  caseOf "OTHER-DURABLE-MEDIUM" "Der Darlehensnehmer benutzt einen anderen nachweislich dauerhaften, im Vertrag nicht benannten Datenträger."
    plain (some otherDurable),
  caseOf "EPHEMERAL-MEDIUM" "Der Inhalt verbleibt in einem nicht dauerhaft aufbewahrbaren Fenster." plain (some ephemeral),
  caseOf "GENERAL-CORRECTION" "Fehlende Pflichtinformationen gehen am 31. Januar eines Schaltjahres mit der erforderlichen Belehrung zu."
    cured,
  caseOf "GENERAL-CORRECTION-OPEN" "Ob die einschlägige Nachholung erfolgt ist, steht noch nicht fest." {cured with correction := .unknown},
  caseOf "MORTGAGE-DOCUMENTS" "Die maßgebliche Urkunde für einen Immobiliar-Verbraucherdarlehensvertrag geht erst am 29. Januar zu."
    immovable,
  caseOf "MORTGAGE-CORRECTION" "Die erste Urkunde enthält die Angaben zum Widerruf nicht. Sie werden ordnungsgemäß nachgeholt."
    immovableRepaired,
  caseOf "MORTGAGE-CORRECTION-MISSING" "Die notwendigen Geldkreditinformationen zum Widerruf fehlen in der Urkunde und werden nachweislich nicht nachgeholt."
    {immovableRepaired with correction := .absent},
  caseOf "NO-GENERAL-LIMIT-WITHOUT-VERIFIED-ADVICE" "Eine für die Höchstfrist ordnungsgemäße Widerrufsbelehrung wurde nachweislich nicht erteilt."
    {plain with generalAdvice := .absent .yes},
  caseOf "GENERAL-LATE-ADVICE-OPEN" "Die erste ordnungsgemäße Belehrung liegt nach dem rechnerischen Endtermin. Die Rechtswirkung bleibt im Standardprofil offen."
    overdueCorrection,
  caseOf "GENERAL-LATE-ADVICE-PROFILE" "Ein ausdrücklich künstliches Profil behandelt die außergewöhnlich späte Belehrung erst ab ihrem tatsächlichen Zugang als Erlöschensauslöser."
    {overdueCorrection with afterOrdinaryCap := .effectiveFromLaterInformation},
  caseOf "GENERAL-LATE-ADVICE-STRICT-PROFILE" "Ein anderes künstliches Profil schließt die Höchstfrist bei einer ersten ordnungsgemäßen Belehrung nach ihrem rechnerischen Ende aus."
    {overdueCorrection with afterOrdinaryCap := .onlyInformationByOrdinaryCap},
  caseOf "REVISED-COPY" "Die berichtigte Abschrift kommt nach der üblichen Nachholung und vor der weiterhin geltenden Höchstfrist an." copied,
  caseOf "TWO-DATES-FOR-ONE-INSTRUMENT" "Eine Übermittlungskennung wird für Ausgangsurkunde und Berichtigung mit zwei verschiedenen Zeiten verwendet."
    copyHasTwoDates,
  caseOf "TWO-DATES-FOR-CORRECTION-AND-COPY" "Nachholung und berichtigte Abschrift verwenden dieselbe Übermittlungskennung mit zwei belegten Zeiten."
    sameMessageForCorrectionAndCopy,
  caseOf "TWO-DATES-FOR-FIRST-COPY-AND-ADVICE" "Erste Urkunde und Widerrufsbelehrung für die Höchstfrist verwenden dieselbe Übermittlungskennung mit verschiedenen belegten Zeiten."
    sameMessageForFirstCopyAndAdvice,
  caseOf "REVISED-COPY-MISSING" "Die einschlägige berichtigte Abschrift wird nach vollständiger Prüfung nicht übergeben."
    {copied with revision := .external .yes (.absent .yes)}
]⟩

end GermanLegalLean.BGB.ConsumerLoanWithdrawalPeriodCases
