import GermanLegalLean.Statutes.BGB.ConsumerLoanFormAndContent
import GermanLegalLean.Statutes.BGB.Obligations

namespace GermanLegalLean.BGB.ConsumerLoanDefectsAndCure

open AvoidanceGrounds (Moment Observation)
open ConsumerLoanScope (Facts)
open ConsumerLoanPrecontractInformation (observedConclusion)
open ConsumerLoanContractForm (ContentKey BorrowerPower StricterForm ContractDeclarations LoanCommunication)
open LoanObligations (LoanRef Money)

abbrev formDefectSource := "bgb.494.1.total-defect-of-legally-required-form"
abbrev absentInformationSource := "bgb.494.1.missing-required-contract-information-in-specified-articles"
abbrev powerSource := "bgb.494.1.separately-covered-borrower-power"
abbrev receiptSource := "bgb.494.2.1.loan-valid-to-the-extent-received-or-used"
abbrev statutoryInterestSource := "bgb.494.2.2.borrowing-rate-reduced-to-statutory-rate"
abbrev understatedAprSource := "bgb.494.3.borrowing-rate-reduced-by-apr-understatement"
abbrev costSource := "bgb.494.4.1.omitted-costs-not-owed"
abbrev adjustmentConditionSource := "bgb.494.4.2.no-adverse-adjustment-if-conditions-omitted"
abbrev instalmentSource := "bgb.494.5.recalculate-instalments-with-reduced-interest-or-costs"
abbrev terminateSource := "bgb.494.6.1.borrower-can-terminate-if-term-or-right-omitted"
abbrev thirdSecuritySource := "bgb.494.6.2.security-cannot-be-demanded-if-omitted"
abbrev netExceptionSource := "bgb.494.6.2.exception-for-general-loan-above-75000-euro"
abbrev conversionSource := "bgb.494.6.3.exercise-conversion-if-required-information-omitted"
abbrev revisedCopySource := "bgb.494.7.provide-revised-contract-copy-reflecting-changes"

private def fact (src label : String) (evidence : Evidence) : Guard := .fact label evidence [src]
private def mark (o : Observation) := o.when?.bind Moment.tick?

private def branch (id : String) (sources : List String) (f : Facts) (outcome : String) (guard : Guard)
    (eventAt : Option Tick := none) : Branch String :=
  ⟨"consumer-loan-defects-" ++ id, sources, f.context.subject, outcome, guard,
    if guard.established then eventAt else none⟩

private def fromStart (start : Observation) (next : Observation) (src label : String) : Guard :=
  match start.when?, next.when? with
  | some a, some b => .check label (a.noLaterThan b)
  | _, _ => fact src label .unknown

inductive InformationAspect where
  | annualBorrowingRate | effectiveAnnualPercentage | totalAmount | duration | termination | collateral | conversion
  | cost (charge : String) | conditionsForAdjustingCosts | conditionsForAdjustingInterest
  | otherRequiredField (label : String)
  deriving BEq, Repr

def InformationAspect.label : InformationAspect → String
  | .annualBorrowingRate => "Sollzinssatz" | .effectiveAnnualPercentage => "effektiver Jahreszins"
  | .totalAmount => "Gesamtbetrag" | .duration => "Darlehenslaufzeit" | .termination => "Kündigungsrecht"
  | .collateral => "Sicherheiten" | .conversion => "Umwandlungsrecht"
  | .cost id => "Kosten " ++ id | .conditionsForAdjustingCosts => "Voraussetzungen der Kostenanpassung"
  | .conditionsForAdjustingInterest => "Voraussetzungen der Zinsanpassung" | .otherRequiredField d => d

inductive FieldStatus where
  | present | absent | inaccuratelyStated | unknown | disputed
  deriving Repr

structure InformationEntry where
  legalPoint : ContentKey
  aspect : InformationAspect
  disclosure : FieldStatus
  requiredForThisDocumentAndLoan : Evidence := .unknown
  legallyMatchesArticle247Field : Evidence := .unknown
  deriving Repr

def InformationEntry.requirement (i : InformationEntry) (f : Facts) (src : String) : Guard :=
  .all [i.legalPoint.withinScope f,
    fact src (i.legalPoint.label ++ " betrifft rechtlich genau die bezeichnete Angabe") i.legallyMatchesArticle247Field,
    fact src ("Die Angabe über " ++ i.aspect.label ++ " war für diese Urkunde tatsächlich vorgeschrieben")
      i.requiredForThisDocumentAndLoan]

def InformationEntry.missing (i : InformationEntry) (src : String) : Guard :=
  fact src ("Angabe über " ++ i.aspect.label ++ " fehlt in der geprüften Urkunde") (match i.disclosure with
    | .absent => .yes | .present | .inaccuratelyStated => .no | .unknown => .unknown | .disputed => .disputed)

def InformationEntry.nullityArticle (i : InformationEntry) : Bool :=
  match i.legalPoint with
  | .sixFirst _ | .sixFurther _ | .eleven _ | .twelve _ | .thirteen _ => true
  | _ => false

inductive ObjectKind where
  | loan | power (p : BorrowerPower)
  deriving Repr

structure InitialInstrument where
  reference : LoanRef
  id : String
  objectKind : ObjectKind
  recordedAsTheRelevantDocument : Evidence := .unknown
  entries : List InformationEntry
  everyRelevantFieldExamined : Evidence := .unknown
  deriving Repr

def InitialInstrument.objectScope (d : InitialInstrument) (f : Facts) : Guard :=
  match d.objectKind with
  | .loan => f.context.formed
  | .power p => .all [p.ordinary f,
      .check "Ausgangsurkunde ist die konkret bezeichnete Vollmacht" (p.id == d.id)]

def InitialInstrument.scope (d : InitialInstrument) (f : Facts) (src : String) : Guard :=
  f.context.sameLoan d.reference src "Darlehensdokument" (.all [f.withinScope .bgb494, d.objectScope f,
    .check "Darlehensurkunde oder Darlehensvollmacht ist bezeichnet" (!d.id.isEmpty),
    fact src "Belege gehören zur ursprünglichen Urkunde des konkret bezeichneten Rechtsgeschäfts"
      d.recordedAsTheRelevantDocument])

def InitialInstrument.whenDrawn? (d : InitialInstrument) (f : Facts) : Option Tick :=
  match d.objectKind with
  | .loan => f.context.timeMark
  | .power p => mark p.granted

private def InitialInstrument.objectLabel (d : InitialInstrument) (f : Facts) : String :=
  match d.objectKind with
  | .loan => f.context.subject
  | .power p => s!"Vollmacht {p.id} für {f.context.subject}"

private def InitialInstrument.otherData (d : InitialInstrument) (src label : String) : Guard :=
  fact src label (match d.everyRelevantFieldExamined with
    | .yes => .no | .disputed => .disputed | _ => .unknown)

private def InitialInstrument.uniqueEntry (d : InitialInstrument) (i : InformationEntry) (src : String) : Guard :=
  if (d.entries.filter (·.aspect == i.aspect)).length == 1 then .top
  else fact src ("Mehrere nicht eindeutig zusammengeführte Belege zur Angabe über " ++ i.aspect.label) .disputed

def InitialInstrument.missingForNullity (d : InitialInstrument) (f : Facts) : Guard :=
  let src := absentInformationSource
  .all [d.scope f src,
    .any [.any ((d.entries.filter InformationEntry.nullityArticle).map (fun i =>
        .all [d.uniqueEntry i src, i.requirement f src, i.missing src])),
      d.otherData src "Weitere fehlende Pflichtangaben der ausdrücklich bezeichneten EGBGB-Paragraphen"]]

def InitialInstrument.missing (d : InitialInstrument) (f : Facts) (role : InformationAspect) (src : String)
    (requireArticle247 : Bool := true) : Guard :=
  .all [d.scope f src,
    .any [.any ((d.entries.filter (·.aspect == role)).map fun i => .all [d.uniqueEntry i src,
      (if requireArticle247 then i.requirement f src else
        fact src "Die geprüfte Angabe ist dem konkret bezeichneten Inhalt rechtlich zugeordnet" i.legallyMatchesArticle247Field),
      i.missing src]),
      d.otherData src ("Weitere Ermittlung zur fehlenden Angabe über " ++ role.label)]]

inductive FormReview where
  | assessed (coversAllPrescribedForm : Evidence) (formAsAWholeMissing : Evidence)
  | checkedContract (standard : StricterForm) (declarations : ContractDeclarations)
      (exactAndCompleteFormRecord : Evidence)
  | unknown | disputed
  deriving Repr

def FormReview.missing (r : FormReview) (d : InitialInstrument) (f : Facts) : Guard :=
  let src := formDefectSource
  .all [d.scope f src, match r with
    | .assessed complete missing => .all [
        fact src "Alle zulässigen Formen einschließlich formersetzender Wege für diese Urkunde sind geprüft" complete,
        fact src "Die vorgeschriebene Form ist insgesamt nicht eingehalten" missing]
    | .checkedContract s declarations complete => match d.objectKind with
      | .loan => .all [
          factsCheckedAgainstSameDocument declarations complete,
          .deny (ConsumerLoanContractForm.contractFormSatisfiedRule f s declarations).guard]
      | .power _ => fact src "Eigenständige Prüfung vorgeschriebener Form der Darlehensvollmacht" .unknown
    | .unknown => fact src "Insgesamt fehlende gesetzliche Form der Urkunde" .unknown
    | .disputed => fact src "Belege zur gesetzlichen Form der Urkunde sind widersprüchlich" .disputed]
where
  factsCheckedAgainstSameDocument (declarations : ContractDeclarations) (complete : Evidence) : Guard :=
    .all [declarations.guard f formDefectSource,
      fact formDefectSource "Formbelege betreffen genau diese Urkunde mit vollständig geprüften Formerfordernissen" complete]

structure DefectCase where
  instrument : InitialInstrument
  form : FormReview := .unknown
  deriving Repr

def DefectCase.initialDefect (c : DefectCase) (f : Facts) : Guard := .any [
  c.form.missing c.instrument f, c.instrument.missingForNullity f]

def initialInvalidityRule (f : Facts) (c : DefectCase) (missingField : Bool) : Branch String :=
  let src := if missingField then absentInformationSource else formDefectSource
  let sourceList := match c.instrument.objectKind with | .loan => [src] | .power _ => [src, powerSource]
  let b := branch (if missingField then "original-invalidity-for-omitted-mandatory-information" else "original-invalidity-for-form-defect")
    sourceList f (if missingField then "Das bezeichnete Rechtsgeschäft war bei Abschluss oder Erteilung wegen einer fehlenden Angabe unter den in § 494 Abs. 1 genannten Vorschriften nichtig."
      else "Das bezeichnete Rechtsgeschäft war bei Abschluss oder Erteilung wegen des insgesamt fehlenden vorgeschriebenen Formstandards nichtig.")
    (if missingField then c.instrument.missingForNullity f else c.form.missing c.instrument f) (c.instrument.whenDrawn? f)
  { b with subject := c.instrument.objectLabel f }

inductive DrawKind where
  | actualReceipt | actualUse | unknown | disputed
  deriving Repr

structure ActualDraw where
  reference : LoanRef
  beneficiary : String
  id : String
  event : Observation
  amount : Money
  kind : DrawKind
  legallyFundsThisLoanInTheGivenExtent : Evidence := .unknown
  deriving Repr

def ActualDraw.scope (d : ActualDraw) (f : Facts) : Guard :=
  let src := receiptSource
  f.context.sameLoan d.reference src "Darlehensmittel" (.all [
    .check "Mittelereignis, Darlehensnehmer, Betrag und Einheit sind bestimmt"
      (!d.id.isEmpty && d.beneficiary == f.context.reference.borrower && d.amount.specified),
    d.event.seen f.context.asOf "Tatsächlicher Empfang oder tatsächliche Inanspruchnahme" [src],
    fromStart (observedConclusion f.context) d.event src "Empfang oder Inanspruchnahme erfolgte beim oder nach dem zugeordneten Darlehensabschluss",
    fact src "Tatsächlicher Empfang oder tatsächliche Inanspruchnahme desselben Darlehens ist belegt"
      (match d.kind with | .actualReceipt | .actualUse => .yes | .unknown => .unknown | .disputed => .disputed),
    fact src "Die beobachtete Summe ist rechtlich diesem Darlehen und genau dem ausgewiesenen Umfang zugeordnet"
      d.legallyFundsThisLoanInTheGivenExtent])

def DefectCase.isContract (c : DefectCase) : Guard :=
  match c.instrument.objectKind with | .loan => .top | .power _ => .bottom

def healingByReceiptRule (f : Facts) (c : DefectCase) (d : ActualDraw) : Branch String :=
  branch "loan-valid-to-the-extent-of-actual-funds" [receiptSource] f
    s!"Der Verbraucherdarlehensvertrag wird im gesetzlich erfassten Umfang der tatsächlichen Valutierung von {d.amount.quantity} {d.amount.unit} gültig."
    (.all [c.isContract, c.initialDefect f, d.scope f]) (mark d.event)

def validityForLaterInformation (f : Facts) (c : DefectCase) (d : ActualDraw) : ConsumerLoanFormAndContent.InitialLoanValidity :=
  let g := (healingByReceiptRule f c d).guard
  ⟨f.context.reference, c.instrument.id, .validUnder494Two d.event
    (if g.established then .yes else if g.established false then .no else if g.gaps.any (·.evidence == .disputed) then .disputed else .unknown)⟩

inductive LoanState where
  | otherwiseEffective (reference : LoanRef) (document : String) (effective : Observation)
      (effectForThisDocumentAndLoan : Evidence)
  | healed (draw : ActualDraw)
  | unknown | disputed
  deriving Repr

def LoanState.guard (s : LoanState) (c : DefectCase) (f : Facts) (src : String) : Guard :=
  match s with
  | .otherwiseEffective r id event e => f.context.sameLoan r src "Vertragsgültigkeit" (.all [
      c.isContract, c.instrument.scope f src,
      .check "Die bezeugte rechtliche Wirkung betrifft die konkrete Darlehensurkunde" (id == c.instrument.id),
      event.seen f.context.asOf "Rechtlich einschlägiger Gültigkeitszeitpunkt für diese Rechtsfolge" [src],
      fromStart (observedConclusion f.context) event src "Wirksamkeitszeitpunkt liegt beim oder nach dem zugeordneten Abschluss",
      fact src "Verbraucherdarlehensvertrag ist nach gesondert nachvollziehbarer Prüfung für die Rechtsfolge gültig" e])
  | .healed d => (healingByReceiptRule f c d).guard
  | .unknown => fact src "Vertragsgültigkeit für den konkret bezeichneten Umfang" .unknown
  | .disputed => fact src "Vertragsgültigkeit für den konkret bezeichneten Umfang" .disputed

def LoanState.effectiveAt : LoanState → Observation
  | .otherwiseEffective _ _ event _ => event
  | .healed d => d.event
  | .unknown => .unknown
  | .disputed => .disputed

inductive StatutoryRate where
  | subsidiarilyUnder246 (noDifferentStatutoryRate : Evidence)
  | specificallyDetermined (source : String) (rate : Int) (applicable : Evidence)
  | unknown | disputed
  deriving Repr

def StatutoryRate.value? : StatutoryRate → Option Int
  | .subsidiarilyUnder246 _ => some 4000000
  | .specificallyDetermined _ value _ => some value
  | _ => none

def StatutoryRate.guard (r : StatutoryRate) : Guard :=
  let src := statutoryInterestSource
  match r with
  | .subsidiarilyUnder246 e => .fact "§ 246 ist als gesetzlicher Zinssatz einschlägig, eine andere gesetzliche Rate ist ausgeschlossen"
      e [src, Obligations.fourPercentSource]
  | .specificallyDetermined statutorySource _ e => .all [
      .check "Andere gesetzliche Zinsgrundlage ist ausdrücklich bezeichnet" (!statutorySource.isEmpty),
      fact src "Der bezeugte andere gesetzliche Zinssatz ist hier als Vergleichswert einschlägig" e]
  | .unknown => fact src "Rechtlich einschlägiger gesetzlicher Zinssatz" .unknown
  | .disputed => fact src "Rechtlich einschlägiger gesetzlicher Zinssatz" .disputed

def statutoryRateTrigger (f : Facts) (c : DefectCase) (d : ActualDraw) : Guard :=
  let src := statutoryInterestSource
  .all [(healingByReceiptRule f c d).guard,
    .any ([.annualBorrowingRate, .effectiveAnnualPercentage, .totalAmount].map fun role => c.instrument.missing f role src)]

def statutoryRateBenchmarkRule (f : Facts) (c : DefectCase) (d : ActualDraw) (rate : StatutoryRate) : Branch String :=
  let src := statutoryInterestSource
  let shown := match rate.value? with
    | some value => s!"Der gesetzliche Vergleichszins für die Ermäßigung beträgt {value} Millionstel eines Prozentpunkts."
    | none => "Für die Prüfung der Zinsermäßigung ist der einschlägige gesetzliche Vergleichszins zu bestimmen."
  branch "statutory-borrowing-rate-benchmark" [src] f shown
    (.all [statutoryRateTrigger f c d, rate.guard]) (mark d.event)

inductive OriginalBorrowingRate where
  | established (reference : LoanRef) (document : String) (rate : Int) (basedOnThisLoan : Evidence)
  | noAgreedRate (reference : LoanRef) (document : String) (completeRecord : Evidence)
  | unknown | disputed
  deriving Repr

def OriginalBorrowingRate.compareAgainst (original : OriginalBorrowingRate) (f : Facts) (c : DefectCase)
    (rate : StatutoryRate) (reduction : Bool) : Guard :=
  let src := statutoryInterestSource
  let associated (reference : LoanRef) (document : String) (check : Guard) :=
    f.context.sameLoan reference src "Ursprünglicher Sollzins"
      (if document == c.instrument.id then check
       else fact src "Ursprünglicher Sollzins für die hier beurteilte Ausgangsurkunde" .unknown)
  match original with
  | .established reference document initial exact => associated reference document (
    let relevant := fact src "Der zugrunde gelegte ursprüngliche Sollzins für genau den betroffenen Darlehensumfang ist belegt" exact
    match rate.value? with
    | some legal => .all [relevant,
      if relevant.established && rate.guard.established then
        if reduction then .check s!"Der ursprüngliche Sollzins {initial} liegt über dem gesetzlichen Satz {legal}" (legal < initial)
        else .check s!"Der ursprüngliche Sollzins {initial} liegt höchstens beim gesetzlichen Satz {legal}" (initial ≤ legal)
      else .top]
    | none => .all [relevant, fact src "Einschlägiger gesetzlicher Vergleichswert" .unknown])
  | .noAgreedRate reference document complete => associated reference document (
      .fact "Ein für die beurteilte Senkung zugrunde gelegter ursprünglicher Sollzins ist vorhanden"
        (match complete with | .yes => .no | .disputed => .disputed | _ => .unknown) [src])
  | .unknown => fact src "Der für diesen Darlehensumfang zugrunde gelegte ursprüngliche Sollzins" .unknown
  | .disputed => fact src "Der für diesen Darlehensumfang zugrunde gelegte ursprüngliche Sollzins ist streitig" .disputed

def legalRateRule (f : Facts) (c : DefectCase) (d : ActualDraw) (rate : StatutoryRate)
    (original : OriginalBorrowingRate := .unknown) : Branch String :=
  let src := statutoryInterestSource
  let shown := match rate.value? with
    | some value => s!"Der Sollzinssatz wird für belegte {d.amount.quantity} {d.amount.unit} auf den gesetzlichen Satz von {value} Millionsteln eines Prozentpunkts reduziert."
    | none => "Die mögliche Ermäßigung hängt vom gesetzlichen Vergleichswert und dem ursprünglichen Sollzins ab."
  branch "loan-with-statutory-borrowing-rate" [src] f shown
    (.all [(statutoryRateBenchmarkRule f c d rate).guard, original.compareAgainst f c rate true]) (mark d.event)

def statutoryRateDoesNotIncreaseLowerInterestRule (f : Facts) (c : DefectCase) (d : ActualDraw)
    (rate : StatutoryRate) (original : OriginalBorrowingRate) : Branch String :=
  let src := statutoryInterestSource
  branch "statutory-rate-does-not-increase-low-interest" [src] f
    "§ 494 Abs. 2 Satz 2 belässt den belegten, höchstens ebenso hohen Sollzins bei seiner Höhe. Andere Zinsfolgen sind eigenständig zu prüfen."
    (.all [(statutoryRateBenchmarkRule f c d rate).guard, original.compareAgainst f c rate false]) (mark d.event)

structure AprUnderstatement where
  reference : LoanRef
  document : String
  indicatedApr : Int
  actualApr : Int
  originalBorrowingRate : Int
  ratesLegallyAndPreciselyDetermined : Evidence := .unknown
  reportedAprIsThisDocumentsActualDisclosure : Evidence := .unknown
  deriving Repr

def AprUnderstatement.scope (x : AprUnderstatement) (c : DefectCase) (f : Facts) : Guard :=
  let src := understatedAprSource
  f.context.sameLoan x.reference src "Angaben zum effektiven Jahreszins" (.all [
    .check "Zinsrechnung betrifft dieselbe Originalurkunde" (x.document == c.instrument.id),
    fact src "Tatsächlich ausgewiesener effektiver Jahreszins ist der überprüften Angabe zugeordnet"
      x.reportedAprIsThisDocumentsActualDisclosure,
    (if x.reportedAprIsThisDocumentsActualDisclosure == .yes &&
        c.instrument.entries.any (fun item => item.aspect == .effectiveAnnualPercentage && match item.disclosure with
          | .absent | .disputed => true | _ => false)
      then fact src "Das Vorliegen derselben Angabe zum effektiven Jahreszins ist widersprüchlich belegt" .disputed
      else .top),
    fact src "Sollzins und beide effektiven Jahreszinssätze sind für dasselbe Darlehen rechtlich und exakt bestimmt"
      x.ratesLegallyAndPreciselyDetermined])

def AprUnderstatement.adjustedRate (x : AprUnderstatement) : Int :=
  x.originalBorrowingRate - (x.actualApr - x.indicatedApr)

def understatedEffectiveRateRule (f : Facts) (c : DefectCase) (s : LoanState) (x : AprUnderstatement) : Branch String :=
  let src := understatedAprSource
  let known := x.scope c f
  branch "nominal-rate-reduced-by-the-actual-apr-understatement" [src] f
    s!"Der Sollzinssatz vermindert sich um die festgestellte Unterangabe des effektiven Jahreszinses. Der Satz in Millionsteln eines Prozentpunkts beträgt rechnerisch {x.adjustedRate}."
    (.all [s.guard c f src, if known.established then
      .all [known, .check "Der angegebene Effektivzins unterschreitet den tatsächlichen Effektivzins" (x.indicatedApr < x.actualApr)]
      else known]) (mark s.effectiveAt)

def distinctRateConsequencesRule (f : Facts) (c : DefectCase) (d : ActualDraw) (rate : StatutoryRate)
    (x : AprUnderstatement) : Branch String :=
  branch "distinct-rate-results-require-separate-legal-assessment" [statutoryInterestSource, understatedAprSource] f
    "Die getrennt gestützten Rechenfolgen nach Absatz 2 Satz 2 und Absatz 3 ergeben unterschiedliche Werte. Ihre rechtliche Zusammenwirkung bleibt offen."
    (.all [(legalRateRule f c d rate
        (.established x.reference x.document x.originalBorrowingRate x.ratesLegallyAndPreciselyDetermined)).guard,
      (understatedEffectiveRateRule f c (.healed d) x).guard,
      match rate.value? with
      | some v => .check "Getrennte Zinswerte sind verschieden" (v != x.adjustedRate)
      | none => fact statutoryInterestSource "Beide konkreten Zinswerte" .unknown]) (mark d.event)

structure SpecificFee where
  reference : LoanRef
  id : String
  amount : Money
  chargedForPreciselyThisLoan : Evidence := .unknown
  deriving Repr

def undisclosedCostRule (f : Facts) (c : DefectCase) (s : LoanState) (fee : SpecificFee) : Branch String :=
  let src := costSource
  branch "named-undisclosed-cost-not-owed" [src] f
    s!"Die bezeichneten nicht angegebenen Kosten von {fee.amount.quantity} {fee.amount.unit} werden vom Darlehensnehmer nicht geschuldet."
    (f.context.sameLoan fee.reference src "Kosten" (.all [s.guard c f src,
      .check "Kostenposition und Betrag sind bestimmt" (!fee.id.isEmpty && fee.amount.specified),
      fact src "Die konkrete Kostenposition gehört zu genau diesem Darlehen" fee.chargedForPreciselyThisLoan,
      c.instrument.missing f (.cost fee.id) src false])) (mark s.effectiveAt)

inductive AdjustmentTarget where
  | costs | interest
  deriving Repr

def AdjustmentTarget.conditions : AdjustmentTarget → InformationAspect
  | .costs => .conditionsForAdjustingCosts
  | .interest => .conditionsForAdjustingInterest

structure AdverseAdjustment where
  reference : LoanRef
  target : AdjustmentTarget
  id : String
  disadvantagesThisBorrower : Evidence := .unknown
  deriving Repr

def adverseAdjustmentBlockedRule (f : Facts) (c : DefectCase) (s : LoanState) (a : AdverseAdjustment) : Branch String :=
  let src := adjustmentConditionSource
  branch "adverse-adjustment-blocked-for-undisclosed-conditions" [src] f
    "Die Möglichkeit der bezeichneten nachteiligen Anpassung entfällt, weil die dafür maßgeblichen Bedingungen im Vertrag nicht angegeben sind."
    (f.context.sameLoan a.reference src "Kosten- oder Zinsanpassung" (.all [s.guard c f src,
      .check "Die konkret nachteilige Änderung ist bezeichnet" (!a.id.isEmpty),
      fact src "Dieselbe Zins- oder Kostenanpassung wirkt sich zum Nachteil des Darlehensnehmers aus" a.disadvantagesThisBorrower,
      c.instrument.missing f a.target.conditions src false])) (mark s.effectiveAt)

inductive FinancialReduction where
  | statutoryRate (draw : ActualDraw) (rate : StatutoryRate) (original : OriginalBorrowingRate)
  | actualAprCorrection (state : LoanState) (data : AprUnderstatement)
  | omittedCost (state : LoanState) (fee : SpecificFee)
  deriving Repr

def FinancialReduction.rule (r : FinancialReduction) (c : DefectCase) (f : Facts) : Branch String :=
  match r with
  | .statutoryRate d rate original => legalRateRule f c d rate original
  | .actualAprCorrection s data => understatedEffectiveRateRule f c s data
  | .omittedCost s fee => undisclosedCostRule f c s fee

structure Instalments where
  reference : LoanRef
  arrangement : String
  agreedForThisLoan : Evidence := .unknown
  reductionAffectsThesePayments : Evidence := .unknown
  deriving Repr

def recalculationDutyRule (f : Facts) (c : DefectCase) (i : Instalments) (r : FinancialReduction) : Branch String :=
  let src := instalmentSource
  branch "recalculate-identified-instalments" [src] f
    "Der Darlehensgeber muss die vereinbarten Teilzahlungen im betroffenen Umfang unter Berücksichtigung der festgestellten verminderten Zinsen oder Kosten neu berechnen."
    (f.context.sameLoan i.reference src "Teilzahlungsabrede" (.all [(r.rule c f).guard,
      .check "Teilzahlungsabrede ist bezeichnet" (!i.arrangement.isEmpty),
      fact src "Teilzahlungen wurden für diesen konkreten Darlehensvertrag vereinbart" i.agreedForThisLoan,
      fact src "Die Zins- oder Kostensenkung wirkt sich konkret auf dieselben Teilzahlungen aus" i.reductionAffectsThesePayments]))
    (r.rule c f).eventAt

def terminationRightForOmissionsRule (f : Facts) (c : DefectCase) (s : LoanState) : Branch String :=
  let src := terminateSource
  branch "borrower-may-terminate-for-missing-term-or-right" [src] f
    "Der Darlehensnehmer darf das konkrete Darlehensverhältnis wegen fehlender Angaben zur Laufzeit oder zum Kündigungsrecht jederzeit kündigen."
    (.all [s.guard c f src,
      .any [c.instrument.missing f .duration src false, c.instrument.missing f .termination src false]])
    (mark s.effectiveAt)

structure NetLoanAmount where
  reference : LoanRef
  cents : Nat
  legallyDeterminedAsEuroNetLoanAmount : Evidence := .unknown
  deriving Repr

def NetLoanAmount.exception (a : NetLoanAmount) (f : Facts) : Guard :=
  let src := netExceptionSource
  let comparable := f.context.sameLoan a.reference src "Nettodarlehensbetrag"
    (fact src "Betrag ist rechtlich als Nettodarlehensbetrag dieses Darlehens in Eurocent bestimmt"
      (match a.legallyDeterminedAsEuroNetLoanAmount with | .no => .unknown | other => other))
  .all [f.general,
    if comparable.established then .all [comparable,
      .check s!"Belegter Nettodarlehensbetrag von {a.cents} Cent übersteigt 75 000 Euro" (7500000 < a.cents)]
    else comparable]

def securityDemandBlockedRule (f : Facts) (c : DefectCase) (s : LoanState) (a : NetLoanAmount) : Branch String :=
  let src := thirdSecuritySource
  branch "security-not-demandable-with-omitted-information" [src] f
    "Wegen der fehlenden Sicherheitenangaben kann der Darlehensgeber die konkret betroffene Sicherheit aus diesem Darlehensverhältnis nicht fordern."
    (.all [s.guard c f src, c.instrument.missing f .collateral src false, .deny (a.exception f)]) (mark s.effectiveAt)

def collateralNetAmountExceptionRule (f : Facts) (c : DefectCase) (s : LoanState) (a : NetLoanAmount) : Branch String :=
  let src := netExceptionSource
  branch "security-omission-exception-above-threshold" [src] f
    "Bei diesem Allgemein-Verbraucherdarlehen oberhalb von 75 000 Euro greift der Ausschluss nach § 494 Abs. 6 Satz 2 wegen fehlender Angaben zu Sicherheiten nicht."
    (.all [s.guard c f src, c.instrument.missing f .collateral src false, a.exception f]) (mark s.effectiveAt)

structure ForeignConversionBasis where
  reference : LoanRef
  contractCurrency : String
  designatedBorrowerCurrency : String
  legallyCoveredForeignCurrencyLoanUnder503 : Evidence := .unknown
  deriving Repr

def conversionAnytimeRule (f : Facts) (c : DefectCase) (s : LoanState) (v : ForeignConversionBasis) : Branch String :=
  let src := conversionSource
  branch "foreign-currency-conversion-may-be-exercised-anytime" [src] f
    "Das Umwandlungsrecht für das konkrete Immobiliar-Verbraucherdarlehen in Fremdwährung kann wegen der fehlenden Angaben jederzeit ausgeübt werden."
    (.all [s.guard c f src, f.immovable, c.instrument.missing f .conversion src false,
      f.context.sameLoan v.reference src "Umwandlungsvoraussetzung" (.all [
        .check "Vertragswährung und rechtlich einschlägige abweichende Landeswährung sind bestimmt"
          (!v.contractCurrency.isEmpty && !v.designatedBorrowerCurrency.isEmpty &&
            v.contractCurrency != v.designatedBorrowerCurrency),
        fact src "Rechtlich einschlägiger Fremdwährungstatbestand nach § 503 für genau dieses Darlehen"
          v.legallyCoveredForeignCurrencyLoanUnder503])]) (mark s.effectiveAt)

inductive ContractChangeBasis where
  | lowerFinancialTerm (reduction : FinancialReduction)
  | nonAdjustable (state : LoanState) (adjustment : AdverseAdjustment)
  | rescheduledInstalments (instalments : Instalments) (basedOn : FinancialReduction)
  | terminationPossibility (state : LoanState)
  | securityBlocked (state : LoanState) (netAmount : NetLoanAmount)
  | conversionAvailable (state : LoanState) (foreign : ForeignConversionBasis)
  deriving Repr

def ContractChangeBasis.rule (b : ContractChangeBasis) (c : DefectCase) (f : Facts) : Branch String :=
  match b with
  | .lowerFinancialTerm reduction => reduction.rule c f
  | .nonAdjustable s a => adverseAdjustmentBlockedRule f c s a
  | .rescheduledInstalments i r => recalculationDutyRule f c i r
  | .terminationPossibility s => terminationRightForOmissionsRule f c s
  | .securityBlocked s net => securityDemandBlockedRule f c s net
  | .conversionAvailable s data => conversionAnytimeRule f c s data

structure ContractRevision where
  reference : LoanRef
  evidenceForInstrument : String
  changes : List ContractChangeBasis
  actualContractualChangesVerified : Evidence := .unknown
  deriving Repr

def ContractRevision.scope (r : ContractRevision) (f : Facts) (c : DefectCase) : Guard :=
  let src := revisedCopySource
  f.context.sameLoan r.reference src "Änderungen in der Vertragsabschrift" (.all [
    .check "Änderungen betreffen dieselbe Ausgangsurkunde" (r.evidenceForInstrument == c.instrument.id),
    .any (r.changes.map (fun b => (b.rule c f).guard)),
    fact src "Die nach § 494 Abs. 2 bis 6 tatsächlich eingetretenen Vertragsänderungen sind für diese Urkunde rechtlich festgestellt"
      r.actualContractualChangesVerified])

def ContractRevision.changesBeforeDelivery (r : ContractRevision) (f : Facts) (c : DefectCase)
    (delivery : Observation) : Guard :=
  let src := revisedCopySource
  match mark delivery with
  | none => fact src "Empfangszeit der zur Prüfung vorgelegten berichtigten Abschrift" .unknown
  | some t => .all (r.changes.map fun change =>
    let concrete := change.rule c f
    if concrete.supported then match concrete.eventAt with
      | some atChange => .check "Die konkret belegte Änderung bestand spätestens beim Empfang der Abschrift" (atChange ≤ t)
      | none => fact src "Eintrittszeit einer konkret belegten Vertragsänderung" .unknown
    else .deny concrete.guard)

structure RevisedCopy where
  communication : LoanCommunication
  correctedOriginal : String
  includesEveryActuallyEffectiveChange : Evidence := .unknown
  deliveredAsCopyOfThisContract : Evidence := .unknown
  deriving Repr

def revisedCopyDutyRule (f : Facts) (c : DefectCase) (r : ContractRevision) : Branch String :=
  branch "revised-contract-copy-required" [revisedCopySource] f
    "Der Darlehensgeber hat eine Abschrift bereitzustellen, die die für den konkreten Vertrag eingetretenen Änderungen nach § 494 Abs. 2 bis 6 berücksichtigt."
    (r.scope f c)

def revisedCopyProvidedRule (f : Facts) (c : DefectCase) (r : ContractRevision) (p : RevisedCopy) : Branch String :=
  let src := revisedCopySource
  branch "revised-contract-copy-has-actually-been-provided" [src] f
    "Die tatsächlich erhaltene Abschrift gehört zum konkreten Darlehensvertrag und enthält die hierzu festgestellten Vertragsänderungen."
    (.all [r.scope f c, p.communication.guard f.context .lenderToBorrower src,
      .check "Abschrift ist der ursprünglichen Urkunde und Beschaffenheit der Korrektur zugeordnet"
        (p.correctedOriginal == r.evidenceForInstrument && p.communication.id != r.evidenceForInstrument),
      fromStart (observedConclusion f.context) p.communication.received src "Die Abschrift ging beim oder nach dem zugeordneten Darlehensabschluss zu",
      r.changesBeforeDelivery f c p.communication.received,
      fact src "Bezeichnete Abschrift gibt das richtige Vertragsdokument wieder" p.deliveredAsCopyOfThisContract,
      fact src "Abschrift enthält alle tatsächlich eingetretenen erforderlichen Vertragsänderungen" p.includesEveryActuallyEffectiveChange])
    (mark p.communication.received)

private def dated (year : Std.Time.Year.Offset) (month : Std.Time.Month.Ordinal)
    (day : Std.Time.Day.Ordinal) : Moment := ⟨Std.Time.PlainDate.ofYearMonthDayClip year month day, 0⟩

private def day := dated 2030 3
private def ref : LoanRef := ⟨"Vertrag D494", "Unternehmerische Darlehensgeberin G", "Darlehensnehmer R"⟩
private def context : ConsumerLoanScope.Context := ⟨ref, day 6, day 21, .concluded, .given .yes, .given .yes, .yes, .yes, .yes⟩
private def ordinary : Facts := ⟨context, .yes, .absent .yes, .absent .yes, .absent .yes, .absent .yes,
  .absent .yes, .absent .yes, ⟨none, .yes⟩, .absent .yes⟩
private def mortgage : Facts := { ordinary with
  security := .recorded ⟨ref, "Bezeichnetes Grundpfandrecht H", .groundLien, .yes⟩ }
private def old : Facts := { ordinary with context := { context with atTime := dated 2026 11 19 } }
private def rescheduled : Facts := { ordinary with
  repaymentAdjustments := .recorded ⟨ref, { ref with loan := "Ursprungsvertrag U492" },
    .occurred (dated 2024 7 11), .occurred (dated 2026 11 2), ["Zugeordneter neuer Zahlungsplan"], .replace, .yes, .yes, .yes, .yes⟩ }
private def send (id : String) (whenSent : Moment) (lender : Bool := true) : LoanCommunication :=
  ⟨ref, id, if lender then ref.lender else ref.borrower, if lender then ref.borrower else ref.lender,
    .occurred whenSent, .yes⟩
private def withEntries (found : List InformationEntry) : InitialInstrument := ⟨ref, "Ursprüngliche Vertragsurkunde A", .loan, .yes, found, .yes⟩
private def checkedForm : FormReview := .assessed .yes .no
private def absentApr : InformationEntry := ⟨.sixFirst 7, .effectiveAnnualPercentage, .absent, .yes, .yes⟩
private def absentNominal : InformationEntry := ⟨.sixFirst 6, .annualBorrowingRate, .absent, .yes, .yes⟩
private def defective : DefectCase := ⟨withEntries [absentApr], checkedForm⟩
private def terms (es : List InformationEntry) : DefectCase := ⟨withEntries es, checkedForm⟩
private def noProperForm : DefectCase := ⟨withEntries [], .assessed .yes .yes⟩
private def textDeclaration : Form.DeclarationFacts := {
  readable := .yes
  declarantNamed := .yes
  declarationOnMedium := .yes
  personallyAddressed := .yes
  sufficientlyAccessibleRetention := .yes
  unchangedReproduction := .yes }
private def defectiveDeclarations : ContractDeclarations := ⟨
  ⟨send "Vertragliches Angebot" (day 3), textDeclaration, .no, .yes⟩,
  ⟨send "Unlesbare Annahme" (day 6) false, { textDeclaration with readable := .no }, .no, .yes⟩,
  .yes, .yes, .no, {}, .yes⟩
private def independentlyCheckedForm : DefectCase :=
  ⟨withEntries [], .checkedContract (.noneRequired .yes) defectiveDeclarations .yes⟩
private def missingSeven : DefectCase := terms [⟨.seven "Hinweise zur Fremdwährungsumwandlung", .conversion, .absent, .yes, .yes⟩]
private def missingEleven : DefectCase := terms [⟨.eleven "Rechtlich einschlägiger ergänzender Vertragsinhalt", .otherRequiredField "Zusätzlich erforderliche Angabe nach § 11", .absent, .yes, .yes⟩]
private def originalPower : BorrowerPower := ⟨ref, "Konkrete Darlehensvollmacht P", ref.borrower, "Bevollmächtigte Person X",
  .occurred (day 4), .ordinary, .yes, .yes, textDeclaration, ⟨ref, "Konkrete Darlehensvollmacht P", [], .yes, .unknown⟩⟩
private def withPower : DefectCase := ⟨{ (withEntries [absentApr]) with
  id := originalPower.id
  objectKind := .power originalPower }, checkedForm⟩
private def firstDraw : ActualDraw := ⟨ref, ref.borrower, "Tatsächlich empfangene Auszahlung X", .occurred (day 8), ⟨200000, "Cent"⟩,
  .actualReceipt, .yes⟩
private def usedDraw : ActualDraw := { firstDraw with id := "Tatsächliche Inanspruchnahme Y", kind := .actualUse }
private def current : LoanState := .otherwiseEffective ref defective.instrument.id (.occurred (day 6)) .yes
private def statutory : StatutoryRate := .subsidiarilyUnder246 .yes
private def originalRate (rate : Int) : OriginalBorrowingRate :=
  .established ref defective.instrument.id rate .yes
private def higherRate : OriginalBorrowingRate := originalRate 5000000
private def lowerRate : OriginalBorrowingRate := originalRate 2000000
private def inaccurateApr : DefectCase := terms [{ absentApr with disclosure := .inaccuratelyStated }]
private def understatement : AprUnderstatement := ⟨ref, defective.instrument.id, 6000000, 7500000, 5000000, .yes, .yes⟩
private def lateCost : SpecificFee := ⟨ref, "Bearbeitung A", ⟨25000, "Cent"⟩, .yes⟩
private def costDetails : DefectCase := terms [⟨.sixFirst 11, .cost lateCost.id, .absent, .yes, .yes⟩,
  ⟨.sixFirst 11, .conditionsForAdjustingCosts, .absent, .yes, .yes⟩]
private def adverse : AdverseAdjustment := ⟨ref, .costs, "Konkrete nachteilige Gebührenerhöhung", .yes⟩
private def instalments : Instalments := ⟨ref, "Fest vereinbarte Monatsraten", .yes, .yes⟩
private def revisedReduction : FinancialReduction := .statutoryRate firstDraw statutory higherRate
private def terminationDetails : DefectCase := terms [⟨.sixFirst 5, .duration, .absent, .yes, .yes⟩]
private def collateralDetails : DefectCase := terms [⟨.sixFirst 15, .collateral, .absent, .yes, .yes⟩]
private def exactNet : NetLoanAmount := ⟨ref, 7500000, .yes⟩
private def highNet : NetLoanAmount := { exactNet with cents := 7500001 }
private def foreign : ForeignConversionBasis := ⟨ref, "CHF", "EUR", .yes⟩
private def revised : ContractRevision := ⟨ref, defective.instrument.id, [.lowerFinancialTerm revisedReduction], .yes⟩
private def copy : RevisedCopy := ⟨send "Berichtigte Vertragsabschrift" (day 10), defective.instrument.id, .yes, .yes⟩
private def isOpen (b : Branch String) : Bool := !b.supported && !(b.guard.established false)

set_option maxHeartbeats 6900000 in
set_option maxRecDepth 8192 in
theorem actualFormDefectsAndDeficientRequiredEntriesHaveDistinctEvidence :
    (initialInvalidityRule ordinary noProperForm false).supported = true ∧
    (initialInvalidityRule ordinary independentlyCheckedForm false).supported = true ∧
    (initialInvalidityRule ordinary defective true).supported = true ∧
    (initialInvalidityRule mortgage missingSeven true).guard.established false = true ∧
    (initialInvalidityRule rescheduled missingEleven true).supported = true ∧
    (initialInvalidityRule ordinary inaccurateApr true).guard.established false = true ∧
    (initialInvalidityRule ordinary withPower true).supported = true ∧
    (initialInvalidityRule old defective true).guard.established false = true := by decide

set_option maxHeartbeats 6900000 in
set_option maxRecDepth 8192 in
theorem partialReceiptHealsOnlyItsLoanAndTriggersItsStatutoryInterestConsequence :
    (initialInvalidityRule ordinary defective true).eventAt = (day 6).tick? ∧
    (healingByReceiptRule ordinary defective firstDraw).eventAt = (day 8).tick? ∧
    (healingByReceiptRule ordinary defective usedDraw).supported = true ∧
    (healingByReceiptRule ordinary withPower firstDraw).guard.established false = true ∧
    (healingByReceiptRule ordinary defective { firstDraw with event := .occurred (day 5) }).guard.established false = true ∧
    isOpen (healingByReceiptRule ordinary defective { firstDraw with event := .unknown }) = true ∧
    (legalRateRule ordinary defective firstDraw statutory higherRate).supported = true ∧
    isOpen (legalRateRule ordinary defective firstDraw .unknown higherRate) = true ∧
    ((validityForLaterInformation ordinary defective firstDraw).basis.when?.bind Moment.tick?) = (day 8).tick? := by decide

set_option maxHeartbeats 6900000 in
set_option maxRecDepth 8192 in
theorem statutoryRateBenchmarkDoesNotRaiseLowerContractualInterest :
    (statutoryRateBenchmarkRule ordinary defective firstDraw statutory).supported = true ∧
    (legalRateRule ordinary defective firstDraw statutory higherRate).supported = true ∧
    (legalRateRule ordinary defective firstDraw statutory lowerRate).guard.established false = true ∧
    (statutoryRateDoesNotIncreaseLowerInterestRule ordinary defective firstDraw statutory lowerRate).supported = true ∧
    (statutoryRateDoesNotIncreaseLowerInterestRule ordinary defective firstDraw statutory (originalRate 4000000)).supported = true ∧
    isOpen (legalRateRule ordinary defective firstDraw statutory .unknown) = true ∧
    isOpen (legalRateRule ordinary defective firstDraw statutory .disputed) = true ∧
    isOpen (legalRateRule ordinary defective firstDraw statutory
      (.established ref "Anderes Darlehensdokument" 5000000 .yes)) = true ∧
    (recalculationDutyRule ordinary defective instalments (.statutoryRate firstDraw statutory lowerRate)).guard.established false = true := by decide

set_option maxHeartbeats 6800000 in
set_option maxRecDepth 8192 in
theorem aprSubtractionIndividualChargesAndAdverseAdjustmentsKeepTheirOwnEffects :
    understatement.adjustedRate = 3500000 ∧
    (understatedEffectiveRateRule ordinary inaccurateApr current understatement).supported = true ∧
    (understatedEffectiveRateRule ordinary inaccurateApr current { understatement with indicatedApr := 7500000 }).guard.established false = true ∧
    (distinctRateConsequencesRule ordinary (terms [absentNominal, { absentApr with disclosure := .inaccuratelyStated }]) firstDraw statutory understatement).supported = true ∧
    (undisclosedCostRule ordinary costDetails current lateCost).supported = true ∧
    (adverseAdjustmentBlockedRule ordinary costDetails current adverse).supported = true ∧
    (adverseAdjustmentBlockedRule ordinary costDetails current { adverse with disadvantagesThisBorrower := .no }).guard.established false = true ∧
    (recalculationDutyRule ordinary defective instalments revisedReduction).supported = true ∧
    (recalculationDutyRule ordinary defective { instalments with reductionAffectsThesePayments := .no } revisedReduction).guard.established false = true := by decide

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 8192 in
theorem exactNetBoundaryCurrencyConversionAndRevisedCopyUseTheRelevantContract :
    (terminationRightForOmissionsRule ordinary terminationDetails current).supported = true ∧
    (securityDemandBlockedRule ordinary collateralDetails current exactNet).supported = true ∧
    (securityDemandBlockedRule ordinary collateralDetails current highNet).guard.established false = true ∧
    (collateralNetAmountExceptionRule ordinary collateralDetails current highNet).supported = true ∧
    (securityDemandBlockedRule mortgage collateralDetails current highNet).supported = true ∧
    isOpen (securityDemandBlockedRule ordinary collateralDetails current { exactNet with legallyDeterminedAsEuroNetLoanAmount := .unknown }) = true ∧
    (conversionAnytimeRule mortgage missingSeven current foreign).supported = true ∧
    (conversionAnytimeRule ordinary missingSeven current foreign).guard.established false = true ∧
    (revisedCopyDutyRule ordinary defective revised).supported = true ∧
    (revisedCopyProvidedRule ordinary defective revised copy).supported = true ∧
    (revisedCopyProvidedRule ordinary defective revised { copy with communication := send "Abschrift vor Eintritt der Änderung" (day 7) }).guard.established false = true := by decide

private def demo (id description : String) (f : Facts) (findings : List (Branch String))
    (issues : List String := []) : PackageCase :=
  ⟨"VM-" ++ id, description, findings, f.context.evaluationMark, [], issues⟩

def package : Package := {
  id := "consumer-loan-defects-and-cure"
  title := "Form- und Informationsmängel bei Verbraucherdarlehen (§ 494 BGB)"
  cases := [
    demo "UNLESBARE-VERTRAGSANNAHME-FORMMANGEL" "Die exakt zugeordneten Erklärungen wurden nach § 492 geprüft. Die unlesbare Annahme erfüllt die hier erforderliche Textform insgesamt nicht."
      ordinary [initialInvalidityRule ordinary independentlyCheckedForm false],
    demo "EFFEKTIVZINSANGABE-FEHLT-ANFAENGLICH" "Der effektive Jahreszins fehlt als gesetzlich vorgeschriebene Angabe in derselben ursprünglichen Vertragsurkunde."
      ordinary [initialInvalidityRule ordinary defective true],
    demo "NUR-FEHLENDE-ANGABE-NACH-ART247-7" "Im Immobilienvertrag fehlt lediglich eine nach Art. 247 § 7 erforderliche Angabe. Alle anderen einschlägigen Angaben der Ausgangsurkunde sind geprüft vorhanden."
      mortgage [initialInvalidityRule mortgage missingSeven true, conversionAnytimeRule mortgage missingSeven current foreign],
    demo "UMSCHULDUNG-ERFORDERLICHE-ANGABE-NACH-ART247-11-FEHLT" "Für die rechtlich qualifizierte Umschuldung fehlt eine ihr konkret vorgeschriebene Angabe nach Art. 247 § 11."
      rescheduled [initialInvalidityRule rescheduled missingEleven true],
    demo "VOLLMACHT-ANFAENGIG-NICHTIG-KEINE-HEILUNG-DURCH-VALUTA" "Die konkret erteilte, gewöhnliche Vollmacht enthält eine gesetzliche Pflichtangabe nicht. Die spätere Geldüberlassung ist in der Darlehensakte belegt."
      ordinary [initialInvalidityRule ordinary withPower true, healingByReceiptRule ordinary withPower firstDraw],
    demo "TEILBETRAG-TATSAECHLICH-EMPFANGEN" "Die ursprüngliche Urkunde weist keinen Effektivzins aus. Ein Teilbetrag ist tatsächlich empfangen, der ursprüngliche Sollzins von 5 Prozent ist belegt."
      ordinary [initialInvalidityRule ordinary defective true, healingByReceiptRule ordinary defective firstDraw,
        statutoryRateBenchmarkRule ordinary defective firstDraw statutory,
        legalRateRule ordinary defective firstDraw statutory higherRate],
    demo "DARLEHEN-TATSAECHLICH-IN-ANSPRUCH-GENOMMEN" "Für den bezeichneten Umfang ist die tatsächliche Inanspruchnahme des ursprünglich formmangelhaften Darlehens belegt."
      ordinary [healingByReceiptRule ordinary noProperForm usedDraw],
    demo "VALUTIERUNG-OFFEN" "Ob die zugeordneten Darlehensmittel bereits empfangen oder in Anspruch genommen worden sind, ist ungeklärt."
      ordinary [healingByReceiptRule ordinary defective { firstDraw with event := .unknown }],
    demo "GESETZLICHER-ZINSSATZ-OFFEN" "Empfang und fehlende relevante Angabe sind belegt. Ob hier der allgemeine gesetzliche oder ein anderer Satz maßgeblich ist, bleibt offen."
      ordinary [healingByReceiptRule ordinary defective firstDraw, legalRateRule ordinary defective firstDraw .unknown higherRate],
    demo "NIEDRIGERER-SOLLZINS-BLEIBT" "Der Effektivzins fehlt. Die Parteien legten nachweislich 2 Prozent Sollzins zugrunde. Der gesetzliche Vergleichswert beträgt 4 Prozent."
      ordinary [statutoryRateBenchmarkRule ordinary defective firstDraw statutory,
        legalRateRule ordinary defective firstDraw statutory lowerRate,
        statutoryRateDoesNotIncreaseLowerInterestRule ordinary defective firstDraw statutory lowerRate,
        recalculationDutyRule ordinary defective instalments (.statutoryRate firstDraw statutory lowerRate)],
    demo "SOLLZINS-GLEICH-GESETZLICHEM-SATZ" "Der belegte Sollzins und der gesetzliche Vergleichswert liegen beide bei 4 Prozent."
      ordinary [statutoryRateDoesNotIncreaseLowerInterestRule ordinary defective firstDraw statutory (originalRate 4000000)],
    demo "URSPRUENGLICHER-SOLLZINS-OFFEN" "Der gesetzliche Vergleichszins ist bekannt. Der ursprünglich für den betroffenen Umfang zugrunde gelegte Sollzins fehlt in der Belegakte."
      ordinary [statutoryRateBenchmarkRule ordinary defective firstDraw statutory,
        legalRateRule ordinary defective firstDraw statutory .unknown],
    demo "EFFEKTIVZINS-ANGEGEBEN-ABER-ZU-NIEDRIG" "Die vorhandene Effektivzinsangabe ist um 1,5 Prozentpunkte zu niedrig. Der vereinbarte Sollzinssatz liegt bei 5 Prozent."
      ordinary [initialInvalidityRule ordinary inaccurateApr true, understatedEffectiveRateRule ordinary inaccurateApr current understatement],
    let c := terms [absentNominal, { absentApr with disclosure := .inaccuratelyStated }]
    demo "ZWEI-GESONDERTE-ZINSFOLGEN" "Der angegebene Effektivzins ist zu niedrig. Der als Pflichtangabe fehlende Sollzins ist mit anderen Belegen als ursprünglich vereinbarte Rate festgestellt. Die Einzelfolgen und ihre noch offene Zusammenwirkung sind ausgewiesen."
      ordinary [legalRateRule ordinary c firstDraw statutory higherRate, understatedEffectiveRateRule ordinary c (.healed firstDraw) understatement,
        distinctRateConsequencesRule ordinary c firstDraw statutory understatement],
    demo "NICHT-ANGEGEBENE-KOSTEN" "Die gesondert bezeichnete Bearbeitungsgebühr ist in der vorliegenden Urkunde nicht angegeben."
      ordinary [undisclosedCostRule ordinary costDetails current lateCost],
    demo "NICHT-ANGEGEBENE-BEDINGUNG-DER-NACHTEILIGEN-KOSTENANPASSUNG" "Die konkrete nachteilige Erhöhung ist belegt. Die dazugehörigen Anpassungsbedingungen stehen nicht im Vertrag."
      ordinary [adverseAdjustmentBlockedRule ordinary costDetails current adverse],
    demo "TEILZAHLUNGEN-MIT-VERMINDERTEN-ZINSEN-NEU-RECHNEN" "Die vereinbarten Monatsraten sind von der bestätigten Verminderung des Sollzinssatzes in diesem Darlehen konkret betroffen."
      ordinary [recalculationDutyRule ordinary defective instalments revisedReduction],
    demo "LAUFZEITANGABE-FEHLT-KUENDIGUNGSRECHT" "Die Urkunde enthält nach vollständiger Prüfung keine Laufzeitangabe für das zugeordnete Darlehensverhältnis."
      ordinary [terminationRightForOmissionsRule ordinary terminationDetails current],
    demo "NETTODARLEHEN-GENAU-75000-EURO" "Sicherheiten sind im allgemeinen Darlehensvertrag nicht angegeben. Der Nettodarlehensbetrag liegt genau auf der gesetzlichen Grenze."
      ordinary [securityDemandBlockedRule ordinary collateralDetails current exactNet,
        collateralNetAmountExceptionRule ordinary collateralDetails current exactNet],
    demo "NETTODARLEHEN-EIN-CENT-UEBER-75000-EURO" "Beim bezeichneten Allgemein-Verbraucherdarlehen fehlt die Sicherheitenangabe. Der rechtlich feststehende Nettodarlehensbetrag überschreitet die Schwelle um einen Cent."
      ordinary [collateralNetAmountExceptionRule ordinary collateralDetails current highNet,
        securityDemandBlockedRule ordinary collateralDetails current highNet],
    demo "IMMOBILIARDARLEHEN-UEBER-GRENZE-KEINE-MENGENAUSNAHME" "Das Immobiliar-Verbraucherdarlehen überschreitet 75 000 Euro. Die Angabe zu den Sicherheiten fehlt."
      mortgage [securityDemandBlockedRule mortgage collateralDetails current highNet,
        collateralNetAmountExceptionRule mortgage collateralDetails current highNet],
    demo "NETTODARLEHENSBETRAG-RECHTLICH-OFFEN" "Der Beleg erlaubt keine belastbare Einordnung des Nettodarlehensbetrags in Euro für das bezeichnete Allgemein-Verbraucherdarlehen."
      ordinary [securityDemandBlockedRule ordinary collateralDetails current { exactNet with legallyDeterminedAsEuroNetLoanAmount := .unknown }],
    demo "BERICHTIGTE-ABSCHRIFT-MIT-WIRKSAMEN-AENDERUNGEN" "Nach der belegten Zinsänderung erhält der Darlehensnehmer eine zugeordnete Abschrift, die alle wirksamen Vertragsänderungen enthält."
      ordinary [revisedCopyDutyRule ordinary defective revised, revisedCopyProvidedRule ordinary defective revised copy],
    demo "ABSCHRIFT-VOR-TATSAECHLICHER-AENDERUNG" "Die Abschrift wurde bereits vor Eintritt der belegten Änderung empfangen."
      ordinary [revisedCopyProvidedRule ordinary defective revised { copy with communication := send "Frühere Abschrift" (day 7) }],
    demo "ALTER-DARLEHENSVERTRAG-VON-NOVEMBER" "Das Darlehensschuldverhältnis entstand am 19. November 2026. Die Zuordnung wird nach Art. 229 § 71 getrennt vom späteren Zahlungs- und Bewertungszeitpunkt geprüft."
      old [initialInvalidityRule old defective true] ["Der materielle alte § 494 wird hier nicht ausgewertet."]]
}

end GermanLegalLean.BGB.ConsumerLoanDefectsAndCure
