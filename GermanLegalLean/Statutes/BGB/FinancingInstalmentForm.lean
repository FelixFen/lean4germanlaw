import GermanLegalLean.Statutes.BGB.ConsumerFinancingAidScope
import GermanLegalLean.Statutes.BGB.ConsumerLoanContractForm

namespace GermanLegalLean.BGB.FinancingInstalmentForm

open AvoidanceGrounds (Moment Observation)
open ConsumerLoanScope (Assessment)
open ConsumerFinancingAidScope (Facts Family Target Money)
open LoanObligations (LoanRef)

abbrev displacementSource := "bgb.507.1.specific-loan-defect-rules-excluded"
abbrev initialSource := "bgb.507.2.1.nullity-for-form-or-missing-required-information"
abbrev healingSource := "bgb.507.2.2.delivery-or-service-cures-specific-defect"
abbrev interestSource := "bgb.507.2.3.statutory-interest-cap-for-missing-total-or-apr"
abbrev marketSource := "bgb.507.2.4.market-price-default-in-case-of-doubt"
abbrev reductionSource := "bgb.507.2.5.total-amount-reduced-for-understated-effective-rate"

private def fact (s text : String) (e : Evidence) : Guard := .fact text e [s]
private def mark (o : Observation) : Option Tick := o.when?.bind Moment.tick?

structure Case where
  financing : Facts
  subject : String
  document : String
  docCapturesExactConcludingTerms : Evidence := .unknown
  deriving Repr

def Case.scope (c : Case) : Guard := .all [
  c.financing.ruleFor .instalmentForm507, c.financing.context.formed,
  c.financing.instalmentFor c.subject,
  .check "Konkrete ursprüngliche Vertragsurkunde und Gegenstand sind identifiziert"
    (!c.subject.isEmpty && !c.document.isEmpty),
  fact initialSource "Prüfung betrifft genau die bei Abschluss vereinbarte Gestaltung"
    c.docCapturesExactConcludingTerms]

def Case.same (c : Case) (loan : LoanRef) (document source : String) (next : Guard) : Guard :=
  c.financing.context.sameLoan loan source "Teilzahlungsakte" (
    if c.document == document then next
    else fact source "Rechtlich maßgebliche beurteilte Vertragsurkunde bleibt offen" .unknown)

def Case.concluded (c : Case) : Observation :=
  ConsumerLoanPrecontractInformation.observedConclusion c.financing.context

def Case.event (o : Observation) (c : Case) (source label : String) (shared : Evidence) : Guard := .all [
  o.seen c.financing.context.asOf label [source],
  match c.concluded.when?, o.when? with
  | some contract, some occurred =>
    if occurred.noLaterThan contract && contract.noLaterThan occurred then
      fact source "Zeitliche Zuordnung nach oder bei Vertragsschluss ist in derselben Zeitmarke belegt" shared
    else .check "Bezeichnetes Ereignis liegt nach dem wirklichen Vertragsschluss" (contract.noLaterThan occurred)
  | _, _ => fact source "Reihenfolge von tatsächlichem Vertragsschluss und Ereignis bleibt offen" .unknown]

inductive FormStandard where
  | textForOrdinary | signedForImmovable | separatelyRequired
  deriving Repr

structure FormInspection where
  loan : LoanRef
  document : String
  standard : FormStandard
  stricter : ConsumerLoanContractForm.StricterForm
  allApplicableFormMethodsConsidered : Evidence := .unknown
  satisfiesAtConclusion : Evidence := .unknown
  deriving Repr

def FormInspection.defect (p : FormInspection) (c : Case) : Guard :=
  let src := initialSource
  c.same p.loan p.document src (
    let standard := match p.standard with
     | .textForOrdinary => .all [c.financing.boundFor .ordinary (.form492 .primary), p.stricter.standard]
     | .signedForImmovable => .all [c.financing.boundFor .landRelated (.form492 .primary), p.stricter.standard]
     | .separatelyRequired => p.stricter.governs
    if !standard.established then
      fact src "Vorgelegte Formbeurteilung belegt den für dieses Geschäft geltenden Standard noch nicht"
        (if standard.gaps.any (·.evidence == .disputed) then .disputed else .unknown)
    else
      let complete := fact src "Vollständige genaue Formprüfung umfasst alle gesetzlich zulässigen Ersatzwege"
        (match p.allApplicableFormMethodsConsidered with | .no => .unknown | x => x)
      .all [standard, complete,
        if complete.established then
          .deny (fact src "Das genau zugeordnete Vertragspaar erfüllt den maßgeblichen Formstandard" p.satisfiesAtConclusion)
        else .top])

inductive ContentKind where
  | article247Section6 (specificItem : String)
  | article247Section12 (specificItem : String)
  | article247Section13 (specificItem : String)
  | totalAmount | effectiveAnnualRate
  deriving BEq, Repr

def ContentKind.name : ContentKind → String
  | .article247Section6 name => "Art. 247 § 6 EGBGB " ++ name
  | .article247Section12 name => "Art. 247 § 12 EGBGB " ++ name
  | .article247Section13 name => "Art. 247 § 13 EGBGB " ++ name
  | .totalAmount => "Gesamtbetrag"
  | .effectiveAnnualRate => "effektiver Jahreszins"

structure ContentEntry where
  slot : ContentKind
  legallyRequiredForThisExactForm : Evidence := .unknown
  actuallyEnteredAtConclusion : Evidence := .unknown
  deriving Repr

def ContentEntry.missing (p : ContentEntry) : Guard :=
  let src := initialSource
  .all [
    (match p.slot with
     | .article247Section6 field | .article247Section12 field | .article247Section13 field =>
          .check "Konkrete gesetzliche Einzelangabe ist bezeichnet" !field.isEmpty
     | _ => .top),
    fact src (p.slot.name ++ " ist für genau diesen Vertrag eine vorgeschriebene Angabe") p.legallyRequiredForThisExactForm,
    .deny (fact src (p.slot.name ++ " ist bei tatsächlichem Abschluss eingetragen") p.actuallyEnteredAtConclusion)]

structure Contents where
  loan : LoanRef
  document : String
  entries : List ContentEntry
  allLegallyRelevantSlotsExamined : Evidence := .unknown
  deriving Repr

def Contents.entry (i : Contents) (c : Case) (kind : ContentKind) (k : ContentEntry → Guard) : Guard :=
  c.same i.loan i.document initialSource
    (match i.entries.filter (·.slot == kind) with
     | [e] => k e
     | [] => fact initialSource (kind.name ++ " ist in der Akte nicht eigens festgestellt") .unknown
     | _ => fact initialSource (kind.name ++ " ist durch mehr als einen Eintrag widersprüchlich zugeordnet") .disputed)

def Contents.lacksRequired (i : Contents) (c : Case) : Guard :=
  c.same i.loan i.document initialSource
    (.any (fact initialSource "Vollständigkeit der Rechtsprüfung zu allen vorgeschriebenen Angaben"
        (match i.allLegallyRelevantSlotsExamined with | .yes => .no | .disputed => .disputed | _ => .unknown)
      :: (i.entries.map (fun e => i.entry c e.slot (·.missing)))))

structure Review where
  terms : Contents
  form : Assessment FormInspection := .unknown
  deriving Repr

def Review.defect (r : Review) (c : Case) : Guard := .all [c.scope,
  .any [r.form.guard initialSource "Rechtlich bezeugter Formmangel im bezeichneten Originalvertrag"
      (·.defect c),
    r.terms.lacksRequired c]]

inductive PerformedKind where
  | handedOverThing (thing : String)
  | renderedService (service : String)
  | unrelated | unknown | disputed
  deriving Repr

structure Performance where
  loan : LoanRef
  document : String
  recipient : String
  kind : PerformedKind
  completed : Observation
  thisActLegallyConstitutesHandoverOrPerformance : Evidence := .unknown
  afterOrAtContractAtSharedTime : Evidence := .unknown
  deriving Repr

def Performance.delivered (p : Performance) (c : Case) : Guard :=
  c.same p.loan p.document healingSource (.all [
    .check "Empfänger ist genau der an diesem Geschäft beteiligte Verbraucher"
      (p.recipient == c.financing.context.reference.borrower),
    c.event p.completed healingSource "Konkrete Übergabe oder Leistung wurde tatsächlich bewirkt"
      p.afterOrAtContractAtSharedTime,
    fact healingSource "Der bezeugte Vorgang ist die rechtlich erforderliche Übergabe oder Leistung"
      p.thisActLegallyConstitutesHandoverOrPerformance,
    match p.kind, c.financing.instalments with
    | .handedOverThing thing, .recorded ⟨_, .specifiedThing object, _, _, _⟩ =>
        if thing == object && thing == c.subject then .top
        else fact healingSource "Übergabeakt für gerade die im Vertrag bezeichnete Sache fehlt" .unknown
    | .renderedService service, .recorded ⟨_, .specifiedOtherService object, _, _, _⟩ =>
        if service == object && service == c.subject then .top
        else fact healingSource "Erbringungsakt gerade zur beurteilten Dienstleistung fehlt" .unknown
    | .handedOverThing _, .recorded ⟨_, .specifiedOtherService _, _, _, _⟩
    | .renderedService _, .recorded ⟨_, .specifiedThing _, _, _, _⟩
    | .unrelated, _ => .bottom
    | .disputed, _ => fact healingSource "Übergabe- oder Leistungsart ist streitig" .disputed
    | _, _ => fact healingSource "Art der Leistung und rechtliche Objektidentität bleiben offen" .unknown])

def Review.cured (r : Review) (c : Case) (p : Assessment Performance) : Guard := .all [
  r.defect c, p.guard healingSource "Konkrete Übergabe an den Verbraucher oder Erbringung der versprochenen Leistung"
    (·.delivered c)]

def Review.stillDefective (r : Review) (c : Case) (p : Assessment Performance) : Guard := .all [
  r.defect c,
  match p with
  | .absent .yes => fact healingSource "Die vollständige Leistungsakte schließt eine zugeordnete Übergabe oder Erbringung bis zur Bewertung aus" .yes
  | .absent .disputed | .disputed => fact healingSource "Der konkrete Leistungsstand bis zur Bewertung ist streitig" .disputed
  | .recorded x =>
    if (x.delivered c).established then .deny (x.delivered c)
    else fact healingSource "Eine andere einschlägige Übergabe bleibt mangels vollständiger Leistungsakte unaufgeklärt" .unknown
  | _ => fact healingSource "Tatsächliche Übergabe oder Erbringung ist bis zur Bewertung nicht abschließend geklärt" .unknown]

inductive CashDisclosure where
  | stated (amount : Money)
  | notStated (completeCheckingOfThisDocument : Evidence)
  | unknown | disputed
  deriving Repr

structure RelevantMarketPrice where
  subject : String
  amount : Money
  determinedAt : Observation
  actualPriceForThisQualityPlaceAndMoment : Evidence := .unknown
  deriving Repr

structure CashPriceFile where
  loan : LoanRef
  document : String
  stated : CashDisclosure
  reasonableDoubtRemainsAfterReview : Evidence := .unknown
  market : Option RelevantMarketPrice := none
  deriving Repr

def CashPriceFile.presumed (p : CashPriceFile) (c : Case) : Guard :=
  c.same p.loan p.document marketSource (.all [c.scope,
    (match p.stated with
     | .stated _ => .bottom
     | .notStated .yes => .top
     | .notStated .disputed | .disputed => fact marketSource "Fehlende Barpreisangabe ist streitig" .disputed
     | _ => fact marketSource "Es ist offen, ob der Vertrag einen Barpreis nennt" .unknown),
    fact marketSource "Nach Prüfung des konkreten Vertrags bleibt der rechtlich gemeinte Barzahlungspreis im Zweifel"
      p.reasonableDoubtRemainsAfterReview,
    match p.market with
    | some v =>
      if v.subject != c.subject then fact marketSource "Marktpreis gerade für den zugeordneten Gegenstand bleibt offen" .unknown
      else .all [v.amount.guard marketSource,
        v.determinedAt.seen c.financing.context.asOf "Beurteilte Marktpreisfeststellung liegt zur Auswertung vor" [marketSource],
        fact marketSource "Marktpreis betrifft den erbracht versprochenen Gegenstand zur rechtlich richtigen Qualitäts-, Orts- und Zeitgrundlage"
          v.actualPriceForThisQualityPlaceAndMoment]
    | none => fact marketSource "Konkreter rechtlich vergleichbarer Marktpreis wurde noch nicht festgestellt" .unknown])

def CashPriceFile.price (p : CashPriceFile) (c : Case) : Option Money :=
  match p.stated with
  | .stated m =>
    if (c.same p.loan p.document marketSource (m.guard marketSource)).established then some m else none
  | .notStated _ =>
    if (p.presumed c).established then p.market.map (·.amount) else none
  | _ => none

def Review.capApplies (r : Review) (c : Case) (p : Assessment Performance) : Guard :=
  .all [r.cured c p, .any [
    r.terms.entry c .totalAmount (·.missing),
    r.terms.entry c .effectiveAnnualRate (·.missing)]]

structure EffectiveRateReview where
  loan : LoanRef
  document : String
  assessment : String
  shownInBasisPoints : Int
  legallyComputedInBasisPoints : Int
  exactRatesForThisContractAndDisclosure : Evidence := .unknown
  legalPercentageReductionInBasisPoints : Option Nat := none
  statutoryReductionPercentageEstablished : Evidence := .unknown
  agreedTotal : Option Money := none
  performance : Assessment Performance := .unknown
  deriving Repr

def EffectiveRateReview.understated (a : EffectiveRateReview) (c : Case) (r : Review) : Guard :=
  c.same a.loan a.document reductionSource (.all [c.scope,
    r.terms.entry c .effectiveAnnualRate (fun e =>
      fact reductionSource "Im Originalvertrag steht ein bestimmter effektiver Jahreszins" e.actuallyEnteredAtConclusion),
    .check "Die Berechnung der gesetzlich zutreffenden Rate ist identifiziert" !a.assessment.isEmpty,
    fact reductionSource "Beide Zinssätze sind derselben rechtlichen Bemessung des konkreten Geschäfts zugeordnet"
      a.exactRatesForThisContractAndDisclosure,
    if a.exactRatesForThisContractAndDisclosure == .yes then
      .check "Rechtlich berechneter effektiver Jahreszins liegt über dem im Vertrag angegebenen Satz"
        (a.shownInBasisPoints < a.legallyComputedInBasisPoints)
    else .top])

def EffectiveRateReview.reduced (a : EffectiveRateReview) (c : Case) (r : Review) : Guard :=
  .all [a.understated c r,
    .any [.deny (r.defect c), r.cured c a.performance],
    r.terms.entry c .totalAmount (fun e =>
      fact reductionSource "Der bezifferte Gesamtbetrag ist als ursprünglicher Gesamtbetrag im konkreten Vertrag ausgewiesen"
        e.actuallyEnteredAtConclusion),
    match a.agreedTotal, a.legalPercentageReductionInBasisPoints with
    | some m, some cut => .all [m.guard reductionSource,
       fact reductionSource "Der rechtlich aus der Unterangabe folgende Minderungsprozentsatz ist bezeugt"
         a.statutoryReductionPercentageEstablished,
       if a.statutoryReductionPercentageEstablished == .yes then
         .check "Der bezeugte Minderungsprozentsatz bewirkt einen positiven Abzug bis zur Höhe des Gesamtbetrags"
           (0 < cut && cut ≤ 10000)
       else .top]
    | _, _ => fact reductionSource "Rechtlich berechneter Minderungsprozentsatz oder Vergleichsgesamtbetrag ist noch offen" .unknown]

def EffectiveRateReview.valueNumerator (a : EffectiveRateReview) (c : Case) (r : Review) : Option Nat :=
  if (a.reduced c r).established then do
    let m ← a.agreedTotal
    let cut ← a.legalPercentageReductionInBasisPoints
    pure (m.cent * (10000 - cut))
  else none

def EffectiveRateReview.earliestCalculation (a : EffectiveRateReview) (c : Case) (r : Review) : Option Tick :=
  if (r.defect c).established false then c.financing.context.timeMark
  else match a.performance with
    | .recorded p => mark p.completed
    | _ => none

private def branch (id text : String) (c : Case) (sources : List String) (g : Guard)
    (eventAt : Option Tick := none) : Branch String :=
  ⟨"instalment-form-" ++ id, sources, c.financing.subject, text, g, if g.established then eventAt else none⟩

def displacementRule (c : Case) (target : Target) : Branch String :=
  branch ("displace-loan-rule-" ++ target.label)
    s!"Die konkret genannte Regel {target.label} gilt für das bezeichnete Teilzahlungsgeschäft nach § 507 Abs. 1 nicht."
    c [displacementSource] (.all [c.scope,
      .check "Ausgewählte Folge des § 494 steht im gesetzlichen Ausschlusskatalog"
        target.excludedByContractFormSubstitution]) c.financing.context.timeMark

def initialInvalidityRule (c : Case) (r : Review) : Branch String :=
  branch "initial-nullity" "Bei Vertragsschluss lag aus einem belegten Form- oder Pflichtangabenmangel Nichtigkeit nach § 507 Abs. 2 Satz 1 vor."
    c [initialSource] (r.defect c) c.financing.context.timeMark

def curedRule (c : Case) (r : Review) (p : Assessment Performance) : Branch String :=
  branch "cure-by-delivery-or-service"
    "Die bezeugte Übergabe der konkreten Sache oder die Erbringung der Leistung heilt den festgestellten Mangel aus Satz 1."
    c [healingSource] (r.cured c p)
    (match p with | .recorded x => mark x.completed | _ => none)

def currentInvalidityRule (c : Case) (r : Review) (p : Assessment Performance) : Branch String :=
  branch "initial-defect-still-unhealed"
    "Der belegte anfängliche Mangel ist in der abschließend beurteilten tatsächlichen Leistungsakte bis zur Auswertung ungeheilt."
    c [initialSource, healingSource] (r.stillDefective c p) c.financing.context.evaluationMark

def statutoryInterestCapRule (c : Case) (r : Review) (p : Assessment Performance) (cash : CashPriceFile) : Branch String :=
  branch "interest-capped-on-cash-price"
    (match cash.price c with
     | some m => s!"Für den konkret bezeugten Barzahlungspreis von {m.cent} Hundertsteln in {m.currency} gilt höchstens der gesetzliche Zinssatz."
     | none => "Der rechtlich maßgebliche Barzahlungspreis ist im geprüften Fall höchstens mit dem gesetzlichen Zinssatz zu verzinsen. Der Betrag bleibt offen.")
    c [interestSource] (r.capApplies c p)
    (match p with | .recorded x => mark x.completed | _ => none)

def marketPriceRule (c : Case) (cash : CashPriceFile) : Branch String :=
  branch "contract-cash-price-presumed"
    (match cash.price c with
     | some m => s!"Im belegten Zweifel übernimmt der Vertrag den rechtlich festgestellten Marktpreis von {m.cent} Hundertsteln in {m.currency} als Barzahlungspreis."
     | none => "Im belegten Zweifel übernimmt der Vertrag den einschlägigen Marktpreis als Barzahlungspreis.")
    c [marketSource] (cash.presumed c)

def understateReductionRule (c : Case) (r : Review) (a : EffectiveRateReview) : Branch String :=
  branch "lower-total-for-understated-apr"
    (match a.valueNumerator c r with
     | some value => s!"Der vertragliche Gesamtbetrag vermindert sich aufgrund der Unterangabe. Neuer Betrag in Hundertsteln, vor Geldrundung: {value} / 10000."
     | none => "Der Gesamtbetrag ist wegen des zu niedrig angegebenen effektiven Jahreszinses im gesetzlich bestimmten Umfang vermindert.")
    c [reductionSource] (a.reduced c r) (a.earliestCalculation c r)

namespace Examples

open ConsumerFinancingAidScope.Examples (ref ordinary t pair)

private def caseSale : Case := ⟨ordinary, "Regal R", "Vertrag F-506", .yes⟩
private def goodForm : FormInspection := ⟨ref, caseSale.document, .textForOrdinary, .noneRequired .yes, .yes, .yes⟩
private def legal : ContentEntry := ⟨.article247Section12 "einschlägige Pflichtangabe U-1", .yes, .yes⟩
private def allTerms : Contents :=
  ⟨ref, caseSale.document, [legal, ⟨.totalAmount, .yes, .yes⟩, ⟨.effectiveAnnualRate, .yes, .yes⟩], .yes⟩
private def good : Review := ⟨allTerms, .recorded goodForm⟩
private def missingSignature : Review := { good with form := .recorded { goodForm with satisfiesAtConclusion := .no } }
private def incompleteForm : Review :=
  { good with form := .recorded { goodForm with allApplicableFormMethodsConsidered := .no } }
private def wrongForm : Review :=
  { good with form := .recorded { goodForm with standard := .signedForImmovable } }
private def missingApr : Review := { good with terms := { allTerms with entries :=
  [legal, ⟨.totalAmount, .yes, .yes⟩, ⟨.effectiveAnnualRate, .yes, .no⟩] } }
private def missingTotal : Review := { good with terms := { allTerms with entries :=
  [legal, ⟨.totalAmount, .yes, .no⟩, ⟨.effectiveAnnualRate, .yes, .yes⟩] } }
private def delivered : Performance :=
  ⟨ref, caseSale.document, ref.borrower, .handedOverThing caseSale.subject, .occurred (t 8), .yes, .unknown⟩
private def serviceCase : Case :=
  { caseSale with
    financing := { ordinary with instalments := .recorded { pair with supply := .specifiedOtherService "Wartung W" } }
    subject := "Wartung W" }
private def serviceWork : Performance := { delivered with kind := .renderedService serviceCase.subject }
private def cash : CashPriceFile := ⟨ref, caseSale.document, .stated ⟨88000, "EUR", .yes⟩, .unknown, none⟩
private def market : CashPriceFile := ⟨ref, caseSale.document, .notStated .yes, .yes,
  some ⟨caseSale.subject, ⟨90000, "EUR", .yes⟩, .occurred (t 3), .yes⟩⟩
private def rates : EffectiveRateReview := ⟨ref, caseSale.document, "Rechenakte W24",
  600, 800, .yes, some 200, .yes, some ⟨100000, "EUR", .yes⟩, .unknown⟩
private def isOpen (b : Branch String) : Bool := !b.supported && !b.guard.established false

set_option maxRecDepth 8192
set_option maxHeartbeats 9700000

theorem displacedRulesAndInitialDefectDependOnTheIdentifiedFacts :
    (displacementRule caseSale .defects494FirstThree).supported = true ∧
    (displacementRule caseSale .defects494SixSecondHalf).supported = true ∧
    (displacementRule caseSale .defects494Other).guard.established false = true ∧
    (initialInvalidityRule caseSale missingSignature).supported = true ∧
    (initialInvalidityRule caseSale missingApr).supported = true ∧
    (initialInvalidityRule caseSale good).guard.established false = true ∧
    isOpen (initialInvalidityRule caseSale incompleteForm) = true ∧
    isOpen (initialInvalidityRule caseSale wrongForm) = true ∧
    isOpen (initialInvalidityRule caseSale { missingApr with terms := { missingApr.terms with document := "Fremdurkunde" } }) = true := by decide

theorem cureRequiresExactPerformanceAndCanFollowInitialNullity :
    (initialInvalidityRule caseSale missingSignature).eventAt = (t 3).tick? ∧
    (curedRule caseSale missingSignature (.recorded delivered)).eventAt = (t 8).tick? ∧
    (curedRule serviceCase missingSignature (.recorded serviceWork)).supported = true ∧
    (currentInvalidityRule caseSale missingSignature (.absent .yes)).supported = true ∧
    (currentInvalidityRule caseSale missingSignature (.recorded delivered)).guard.established false = true ∧
    isOpen (curedRule caseSale missingSignature .unknown) = true ∧
    isOpen (curedRule caseSale missingSignature (.recorded { delivered with kind := .handedOverThing "Fremdregal" })) = true ∧
    (curedRule caseSale missingSignature (.recorded { delivered with completed := .occurred (t 2) })).guard.established false = true := by decide

theorem missingAndUnderstatedFinancialTermsStayDistinct :
    (statutoryInterestCapRule caseSale missingApr (.recorded delivered) cash).supported = true ∧
    (statutoryInterestCapRule caseSale missingTotal (.recorded delivered) cash).supported = true ∧
    (statutoryInterestCapRule caseSale missingSignature (.recorded delivered) cash).guard.established false = true ∧
    (marketPriceRule caseSale market).supported = true ∧
    (marketPriceRule caseSale cash).guard.established false = true ∧
    (market.price caseSale).map (·.cent) = some 90000 ∧
    (understateReductionRule caseSale good rates).supported = true ∧
    (understateReductionRule caseSale good rates).eventAt = (t 3).tick? ∧
    (understateReductionRule caseSale missingSignature { rates with performance := .recorded delivered }).eventAt = (t 8).tick? ∧
    rates.valueNumerator caseSale good = some 980000000 ∧
    (understateReductionRule caseSale good { rates with shownInBasisPoints := 800 }).guard.established false = true ∧
    isOpen (understateReductionRule caseSale good { rates with legalPercentageReductionInBasisPoints := none }) = true := by decide

private def demo (id text : String) (c : Case) (findings : List (Branch String)) : PackageCase :=
  ⟨"TZF-" ++ id, text, findings, c.financing.context.evaluationMark, [],
    ["Geprüft werden nur die bezeichneten Sonderfolgen des § 507 BGB für den konkreten Vertrag."]⟩

def package : Package := {
  id := "financing-instalment-form",
  title := "§ 507 BGB: Form, Pflichtangaben und Übergabe beim Teilzahlungsgeschäft",
  cases := [
    demo "NUR-BEZEICHNETE-TEILE-DES-494" "Die Sondervorschrift verdrängt Absätze 1–3 sowie den zweiten Halbsatz der bezeichneten Stelle in Absatz 6."
      caseSale [displacementRule caseSale .defects494FirstThree, displacementRule caseSale .defects494SixSecondHalf,
        displacementRule caseSale .defects494Other],
    demo "FORMMANGEL-UND-SPAETERE-UEBERGABE" "Die vorgeschriebene Form fehlte. Das bezeichnete Regal ging später tatsächlich an die Verbraucherin."
      caseSale [initialInvalidityRule caseSale missingSignature, curedRule caseSale missingSignature (.recorded delivered),
        currentInvalidityRule caseSale missingSignature (.recorded delivered)],
    demo "PFLICHTANGABE-FEHLT-POSITIV" "Der diesem Vertrag rechtlich vorgeschriebene Effektivzins fehlt im Originalvertrag."
      caseSale [initialInvalidityRule caseSale missingApr],
    demo "KEIN-FORM-ODER-INFORMATIONSMANGEL" "Die vollständige Formprüfung und die zugeordneten Pflichtfelder belegen keinen Mangel dieser Art."
      caseSale [initialInvalidityRule caseSale good],
    demo "FORMPRUEFUNG-UNVOLLSTAENDIG" "Die Prüfung deckte vorhandene Formersatzwege noch nicht vollständig ab."
      caseSale [initialInvalidityRule caseSale incompleteForm],
    demo "KEINE-UEBERGABE-BIS-ZUR-BEWERTUNG" "Ein anfänglicher Formmangel ist belegt. Die erschöpfende Leistungsakte schließt eine bereits erfolgte Übergabe aus."
      caseSale [currentInvalidityRule caseSale missingSignature (.absent .yes)],
    demo "UEBERGABE-OFFEN" "Der Anhaltspunkt für den anfänglichen Formmangel steht fest. Ob das Regal schon übergeben wurde, ist offen."
      caseSale [currentInvalidityRule caseSale missingSignature .unknown, curedRule caseSale missingSignature .unknown],
    demo "UEBERGEBEN-WURDE-EIN-ANDERER-GEGENSTAND" "Als Übergabeakte liegt nur das anders bezeichnete Regal vor."
      caseSale [curedRule caseSale missingSignature (.recorded { delivered with kind := .handedOverThing "Fremdregal" })],
    demo "DIENSTLEISTUNG-TATSAECHLICH-ERBRACHT" "Beim formmangelhaften Vertrag wurde die genau bezeichnete Wartung tatsächlich erbracht."
      serviceCase [curedRule serviceCase missingSignature (.recorded serviceWork)],
    demo "APR-FEHLT-ZINSOBERGRENZE" "Der auf den feststehenden Barpreis bezogene Effektivzins fehlt. Übergabe und Beleg des Barpreises liegen tatsächlich vor."
      caseSale [statutoryInterestCapRule caseSale missingApr (.recorded delivered) cash],
    demo "GESAMTBETRAG-FEHLT-ZINSOBERGRENZE" "Die Leistung wurde erbracht. Der Effektivzins war angegeben. Es fehlte der vorgeschriebene Gesamtbetrag."
      caseSale [statutoryInterestCapRule caseSale missingTotal (.recorded delivered) cash],
    demo "MARKTPREIS-ALS-ZWEIFELSREGEL" "Ein Barpreis ist im Vertrag ausdrücklich nicht genannt. Der ansonsten verbleibende Zweifel und der rechtliche Marktpreis sind belegt."
      caseSale [marketPriceRule caseSale market],
    demo "MARKTPREIS-VERDRAENGT-ANGEGEBENEN-PREIS-NICHT" "Die Vertragsurkunde nennt einen bezeugten Barpreis."
      caseSale [marketPriceRule caseSale cash],
    demo "EFFEKTIVZINS-ZU-NIEDRIG" "Mit bezeugter rechtlicher Einordnung sind 6 statt 8 Prozent Effektivzins angegeben. Der bestätigte gesetzliche Minderungsprozentsatz beträgt 2 Prozent."
      caseSale [understateReductionRule caseSale good rates],
    demo "UNTERANGABE-UND-SPAETERE-HEILUNG" "Unterangabe und gesonderter Formmangel liegen beim Vertragsschluss vor. Die spätere tatsächliche Übergabe ist die erste belegte Marke für die berechnete Folge."
      caseSale [understateReductionRule caseSale missingSignature { rates with performance := .recorded delivered }],
    demo "MINDERUNGSPROZENTSATZ-OFFEN" "Die Unterangabe steht fest. Der gesetzliche Minderungsprozentsatz ist konkret noch nicht rechtlich bezeugt."
      caseSale [understateReductionRule caseSale good { rates with legalPercentageReductionInBasisPoints := none }],
    demo "KEINE-UNTERANGABE" "Der ursprünglich ausgewiesene und der bezeugte rechtliche Effektivzins sind identisch."
      caseSale [understateReductionRule caseSale good { rates with shownInBasisPoints := 800 }]]
}

end Examples

def package : Package := Examples.package

end GermanLegalLean.BGB.FinancingInstalmentForm
