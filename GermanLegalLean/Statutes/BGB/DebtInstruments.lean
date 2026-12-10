import GermanLegalLean.Statutes.BGB.SettlementAgreements

namespace GermanLegalLean.BGB.DebtInstruments

open SettlementAgreements
open SuretyAgreement (PrincipalKey fact gap followedBy)
open PerformanceBreach (Occurrence Record)
open LeaseNoticeEvidence (Access)

abbrev promiseWritingSource := "bgb.780.1.written-issue-of-independent-debt-promise"
abbrev promiseElectronicSource := "bgb.780.2.electronic-issue-cannot-replace-statutory-writing"
abbrev acknowledgmentWritingSource := "bgb.781.1.written-issue-of-debt-acknowledgment"
abbrev acknowledgmentElectronicSource := "bgb.781.2.electronic-issue-cannot-replace-statutory-writing"
abbrev acknowledgmentSpecialSource := "bgb.781.3.acknowledgment-contract-requires-other-form-of-acknowledged-obligation"
abbrev accountingExemptionSource := "bgb.782.1.no-writing-required-when-issued-on-accounting"
abbrev settlementExemptionSource := "bgb.782.1.no-writing-required-when-issued-in-settlement"

structure Key where
  agreement : String
  debt : PrincipalKey
  deriving BEq, Repr

def Key.relation (k : Key) : Relation := ⟨k.debt.relation,k.debt.debtor,k.debt.creditor⟩

inductive Kind where
  | independentPromise | acknowledgment
  deriving BEq, Repr

inductive Classification where
  | independentPromise (thePromiseItselfCreatesTheSpecificObligation : Evidence)
  | acknowledgment (enforceableContractRecognizesTheSpecifiedDebtRelationship : Evidence)
  | other (qualification : Evidence)
  | unknown | disputed
  deriving Repr

def Classification.ofKind (c : Classification) (kind : Kind) (source : String) : Guard := match c with
  | .independentPromise recognized =>
    fact source "Das Versprechen soll die bezeichnete Verpflichtung selbständig begründen"
      (if kind == .independentPromise then recognized else absentEvidence recognized)
  | .acknowledgment recognized =>
    fact source "Die vertragliche Anerkennung des bezeichneten Schuldverhältnisses hat den für § 781 geprüften rechtlichen Anspruchscharakter"
      (if kind == .acknowledgment then recognized else absentEvidence recognized)
  | .other recognized => fact source "Die geprüfte Erklärung hat die bezeichnete gesetzliche Vertragsart" (absentEvidence recognized)
  | .unknown => gap source "Rechtliche Einordnung als Schuldversprechen oder Schuldanerkenntnis"
  | .disputed => fact source "Einordnung des Schuldinstruments ist streitig" .disputed

inductive Medium where
  | signed (declaration : Form.DeclarationFacts)
  | officialEquivalent (facts : Form.Facts) (equivalenceAppliesToThisDeclaration : Evidence)
  | electronic (actualElectronicDeclaration : Evidence)
  | onlyOral (recordsComplete : Evidence)
  | unknown | disputed
  deriving Repr

def Medium.writing (m : Medium) (source : String) : Guard := match m with
  | .signed f => Form.writtenPaper {declarations := .single f}
  | .officialEquivalent f allowed =>
    .all [.any [Form.notarialForm f,Form.authenticatedEquivalentWriting f],
      fact source "Die für diese konkrete Erteilung belegte Form ersetzt nach den allgemeinen Formvorschriften die Schriftform" allowed]
  | .electronic proved => fact source "Die ausschließlich elektronische Erteilung erfüllt die gesetzlich geforderte Schriftform"
      (absentEvidence proved)
  | .onlyOral complete => fact source "Die tatsächliche Erteilung ist in der vollständigen Akte schriftlich belegt"
      (absentEvidence complete)
  | .unknown => gap source "Vorgeschriebene Form der wirksam erteilten Erklärung"
  | .disputed => fact source "Belege zur tatsächlichen Erteilungsform widersprechen sich" .disputed

def Medium.electronicIssue (m : Medium) (source : String) : Guard := match m with
  | .electronic recorded => fact source "Das Instrument wurde ausschließlich in elektronischer Form erteilt" recorded
  | .unknown => gap source "Ob die maßgebliche Erteilung elektronisch erfolgt ist"
  | .disputed => fact source "Elektronische Erteilung ist streitig" .disputed
  | _ => .bottom

structure Instrument where
  key : Key
  classification : Classification
  issue : Occurrence
  recipient : String
  acceptance : Occurrence
  received : Option Access := none
  medium : Medium := .unknown
  operativeIssueFromDebtor : Evidence := .unknown
  agreementOnThisInstrument : Evidence := .unknown
  versionApplies : Evidence := .unknown
  deriving Repr

private def Instrument.issuedAtInReceipt (i : Instrument) : Option Tick := match i.received with
  | some (.assessed receipt) => some receipt.stamp.madeAt
  | some (.fromReceipt native) => (native.toStamp? i.issue.name i.recipient).map (·.madeAt)
  | none => none

def Instrument.issuedForAssessment (i : Instrument) (kind : Kind) (asOf : Tick) (source : String) : Guard :=
  let (receipt,time) := Access.recorded i.received i.issue.name i.recipient asOf source
  .all [
    .check "Schuldurkunde, Schuldner, Gläubiger und konkrete Verpflichtung sind bestimmt"
      (!i.key.agreement.isEmpty && i.key.debt.identified && i.recipient == i.key.debt.creditor && !i.acceptance.name.isEmpty),
    i.classification.ofKind kind source,
    i.issue.observed asOf "Konkrete Erklärung des Schuldners" [source],
    i.acceptance.observed asOf "Nachgewiesene vertragliche Einigung" [source],
    fact source "Die konkrete Erklärung stammt rechtlich vom Schuldner und ist für diese Vertragsbeziehung maßgeblich"
      i.operativeIssueFromDebtor,
    fact source "Die Einigung der Parteien betrifft genau dieses Schuldversprechen oder Anerkenntnis"
      i.agreementOnThisInstrument,
    fact source "Die Modellfassung wird auf dieses Schuldinstrument angewendet" i.versionApplies,
    receipt,
    match time,i.issuedAtInReceipt with
    | some reached,some sent =>
      if receipt.established && sent != i.issue.atTime then
        fact source "Abgabe und Zugangsbeleg widersprechen sich für dieselbe Erklärung" .disputed
      else .check "Die Erklärung war spätestens beim festgestellten Vertragsschluss zugegangen"
        (i.issue.atTime ≤ reached && reached ≤ i.acceptance.atTime)
    | _,_ => gap source "Belegter Zugang der tatsächlich maßgeblichen Erklärung beim bezeichneten Gläubiger"]

inductive CommercialIssue where
  | transactional (key : Key) (isTradingTransactionOfThisDebtor : Evidence)
  | nonCommercial (key : Key) (legalClassificationComplete : Evidence)
  | unknown | disputed
  deriving Repr

def CommercialIssue.dispensesWithOrdinaryWriting (c : CommercialIssue) (i : Instrument) (source : String) : Guard :=
  match c with
  | .transactional key proved | .nonCommercial key proved =>
    if key != i.key then gap source "Handelsgeschäft auf der Seite des Schuldners bei genau diesem Instrument"
    else fact source "Auf der Seite des Schuldners liegt beim bezeichneten Geschäft ein Handelsgeschäft nach §§ 343 ff., 350 HGB vor"
      (match c with | .transactional .. => proved | _ => absentEvidence proved)
  | .unknown => gap source "Handelsrechtliche Einordnung genau dieses Schuldgeschäfts"
  | .disputed => fact source "Handelsgeschäft auf der Schuldnerseite ist streitig" .disputed

structure Accounting where
  reference : String
  relation : Relation
  completed : Occurrence
  resultDecisiveForThisInstrument : Evidence := .unknown
  issuedAfterAccountingIfAtSameTick : Evidence := .unknown
  deriving Repr

def Accounting.basisFor (a : Accounting) (i : Instrument) (asOf : Tick) : Guard :=
  if !a.relation.sameMatter i.key.relation || a.reference.isEmpty then
    gap accountingExemptionSource "Die konkreten Parteien und der erfasste Abrechnungsgegenstand müssen übereinstimmen"
  else .all [
    a.completed.observed asOf "Abrechnung aus dem konkret bezeichneten Schuldverhältnis" [accountingExemptionSource],
    followedBy a.completed i.issue a.issuedAfterAccountingIfAtSameTick accountingExemptionSource,
    fact accountingExemptionSource "Das Ergebnis dieser Abrechnung trägt gerade das bezeichnete Schuldversprechen oder Anerkenntnis"
      a.resultDecisiveForThisInstrument]

structure SettlementBasis where
  bargain : Bargain
  foundations : FactFile
  issuedInThisSettlement : Evidence := .unknown
  remainingSettlementRequirements : Evidence := .unknown
  deriving Repr

def SettlementBasis.basisFor (s : SettlementBasis) (i : Instrument) (asOf : Tick) : Guard :=
  if !s.bargain.relation.sameMatter i.key.relation then
    gap settlementExemptionSource "Vergleich und Instrument betreffen dasselbe konkrete Rechtsverhältnis"
  else .all [
    s.bargain.isSettlement asOf,
    .deny (s.foundations.invalidUnder779 s.bargain asOf),
    .check "Der zugeordnete Vergleich war bei Abschluss des Schuldinstruments bereits oder zugleich vereinbart"
      (s.bargain.conclusion.atTime ≤ i.acceptance.atTime),
    fact settlementExemptionSource "Diese Erklärung bildet gerade die im bezeichneten Vergleich getroffene Regelung"
      s.issuedInThisSettlement,
    fact settlementExemptionSource "Für den Vergleich sind die von dieser Einzelurkunde unabhängigen übrigen Voraussetzungen festgestellt"
      s.remainingSettlementRequirements]

structure IssueBases where
  accounting : Option Accounting := none
  settlement : Option SettlementBasis := none
  accountingInquiryComplete : Evidence := .unknown
  settlementInquiryComplete : Evidence := .unknown
  deriving Repr

def IssueBases.accountingBranch (b : IssueBases) (i : Instrument) (asOf : Tick) : Guard :=
  (Record.mk b.accounting b.accountingInquiryComplete).guard "Erteilung auf Grund einer einschlägigen Abrechnung"
    [accountingExemptionSource] (fun a => a.basisFor i asOf)

def IssueBases.settlementBranch (b : IssueBases) (i : Instrument) (asOf : Tick) : Guard :=
  (Record.mk b.settlement b.settlementInquiryComplete).guard "Erteilung im Wege eines einschlägigen Vergleichs"
    [settlementExemptionSource] (fun s => s.basisFor i asOf)

inductive PrescribedFor where
  | promiseItself
  | creationOfAcknowledgedDebt (debt : PrincipalKey)
  deriving Repr

def PrescribedFor.sameSubject (p : PrescribedFor) (i : Instrument) (kind : Kind) : Bool :=
  match p, kind with
  | .promiseItself, .independentPromise => true
  | .creationOfAcknowledgedDebt debt, .acknowledgment => debt == i.key.debt
  | _, _ => false

structure SpecialForm where
  key : Key
  declaration : String
  legalOrigin : String
  prescribedFor : PrescribedFor
  kind : Form.FormKind
  applicableToThisInstrument : Evidence := .unknown
  formFactsAreForTheLegallyRequiredDeclarations : Evidence := .unknown
  facts : Form.Facts := {}
  deriving Repr

def SpecialForm.applies (s : SpecialForm) (i : Instrument) (kind : Kind) (source : String) : Guard :=
  if s.key != i.key || s.declaration != i.issue.name || s.legalOrigin.isEmpty || !s.prescribedFor.sameSubject i kind then
    gap source "Andere gesetzliche Form für genau dieses Instrument und seine tatsächlich abgegebene Erklärung"
  else fact source "Die bezeichnete andere Form ist für das konkrete rechtliche Geschäft vorgeschrieben" s.applicableToThisInstrument

def SpecialForm.complies (s : SpecialForm) (i : Instrument) (kind : Kind) (source : String) : Guard :=
  let actual := Form.normForm ⟨i.key.agreement,s.kind,.statutory,.yes,.unknown,s.facts⟩
  let compatible := match i.medium with
    | .onlyOral .yes =>
      if actual.established && s.kind != .other then
        fact source "Für dieselbe Erklärung sind reine Mündlichkeit und Erfüllung einer weiteren Form zugleich belegt" .disputed
      else .top
    | .electronic .yes =>
      if s.kind == .written && (Form.writtenPaper s.facts).established then
        fact source "Für dieselbe Erklärung sind ausschließliche elektronische Erteilung und Papierform zugleich belegt" .disputed
      else .top
    | .disputed => fact source "Tatsächliche Erteilungsform derselben Erklärung ist streitig" .disputed
    | _ => .top
  .all [s.applies i kind source,
    fact source "Die Formakte erfasst die gesetzlich vorgeschriebenen Erklärungen des konkret bezeichneten Vertrags"
      s.formFactsAreForTheLegallyRequiredDeclarations,
    actual, compatible]

inductive FormRegime where
  | ordinary (noOtherApplicableStatutoryForm : Evidence)
  | special (details : SpecialForm)
  | unknown | disputed
  deriving Repr

def FormRegime.specialApplies (f : FormRegime) (i : Instrument) (kind : Kind) (source : String) : Guard := match f with
  | .special s => s.applies i kind source
  | .ordinary noOther => fact source "Eine andere für diesen Vertrag geltende gesetzliche Form liegt vor"
      (absentEvidence noOther)
  | .unknown => gap source "Ob eine andere gesetzliche Formvorschrift für diesen Vertrag maßgeblich ist"
  | .disputed => fact source "Andere gesetzliche Formvorschrift ist streitig" .disputed

def FormRegime.compliesSpecial (f : FormRegime) (i : Instrument) (kind : Kind) (source : String) : Guard := match f with
  | .special s => s.complies i kind source
  | _ => f.specialApplies i kind source

def FormRegime.ordinaryApplies (f : FormRegime) (i : Instrument) (kind : Kind) (source : String) : Guard := match f with
  | .ordinary established => fact source "Andere für diesen Vertrag geltende gesetzliche Formen sind vollständig ausgeschlossen"
      established
  | .special s =>
    if (s.applies i kind source).established then .bottom
    else gap source "Vollständige Prüfung auf andere gesetzliche Formen, wenn die ausgewählte Form nicht belegt ist"
  | .unknown => gap source "Ob eine andere gesetzliche Formvorschrift für diesen Vertrag maßgeblich ist"
  | .disputed => fact source "Andere gesetzliche Formvorschrift ist streitig" .disputed

structure Review where
  instrument : Instrument
  commercial : CommercialIssue
  basis : IssueBases
  form : FormRegime
  asOf : Tick
  deriving Repr

def Kind.writingSource : Kind → String
  | .independentPromise => promiseWritingSource
  | .acknowledgment => acknowledgmentWritingSource

def Kind.electronicSource : Kind → String
  | .independentPromise => promiseElectronicSource
  | .acknowledgment => acknowledgmentElectronicSource

def Kind.specialSource : Kind → String
  | .independentPromise => promiseWritingSource
  | .acknowledgment => acknowledgmentSpecialSource

def Review.accountingExemption (r : Review) (kind : Kind) : Guard := .all [
  r.instrument.issuedForAssessment kind r.asOf accountingExemptionSource,r.basis.accountingBranch r.instrument r.asOf]

def Review.settlementExemption (r : Review) (kind : Kind) : Guard := .all [
  r.instrument.issuedForAssessment kind r.asOf settlementExemptionSource,r.basis.settlementBranch r.instrument r.asOf]

def Review.ordinaryExemption (r : Review) (source : String) : Guard := .any [
  r.commercial.dispensesWithOrdinaryWriting r.instrument source,
  r.basis.accountingBranch r.instrument r.asOf,
  r.basis.settlementBranch r.instrument r.asOf]

def Review.ordinaryWritingRequired (r : Review) (kind : Kind) : Guard := .all [
  r.instrument.issuedForAssessment kind r.asOf kind.writingSource,
  r.form.ordinaryApplies r.instrument kind kind.specialSource,.deny (r.ordinaryExemption kind.writingSource)]

def Review.electronicBar (r : Review) (kind : Kind) : Guard := .all [
  r.ordinaryWritingRequired kind,r.instrument.medium.electronicIssue kind.electronicSource]

def Review.specialRequirement (r : Review) (kind : Kind) : Guard := .all [
  r.instrument.issuedForAssessment kind r.asOf kind.specialSource,
  r.form.specialApplies r.instrument kind kind.specialSource]

def Review.formSatisfied (r : Review) (kind : Kind) : Guard := .all [
  r.instrument.issuedForAssessment kind r.asOf kind.writingSource,
  .any [r.form.compliesSpecial r.instrument kind kind.specialSource,
    .all [r.form.ordinaryApplies r.instrument kind kind.specialSource,
      .any [r.instrument.medium.writing kind.writingSource,r.ordinaryExemption kind.writingSource]]]]

def Review.formDefect (r : Review) (kind : Kind) : Guard := .all [
  r.instrument.issuedForAssessment kind r.asOf kind.writingSource,.deny (r.formSatisfied kind)]

end GermanLegalLean.BGB.DebtInstruments
