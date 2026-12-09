import GermanLegalLean.Statutes.BGB.ConsumerLoanPrecontractInformation

namespace GermanLegalLean.BGB.ConsumerLoanContractForm

open AvoidanceGrounds (Moment Observation)
open ConsumerLoanScope (Facts Provision FormPart)
open ConsumerLoanPrecontractInformation (observedConclusion)
open LoanObligations (LoanRef)

abbrev LoanCommunication := ConsumerLoanPrecontractInformation.Communication

abbrev baseFormSource := "bgb.492.1.1.type-specific-statutory-form"
abbrev stricterSource := "bgb.492.1.1.stricter-form-remains-applicable"
abbrev separateSource := "bgb.492.1.2.separate-written-offer-and-acceptance"
abbrev automatedDeclarationSource := "bgb.492.1.3.automated-lender-declaration-no-signature"
abbrev preselectedSource := "bgb.492.1a.1.preselected-option-insufficient"
abbrev checkboxSource := "bgb.492.1a.2.prior-notice-and-unambiguous-assent"
abbrev additionalServiceSource := "bgb.492.1a.3.additional-services-same-protection"
abbrev requiredContentSource := "bgb.492.2.article-247-contract-content"
abbrev copySource := "bgb.492.3.1.provide-copy-after-conclusion"
abbrev scheduleSource := "bgb.492.3.2.repayment-schedule-if-repayment-date-fixed"
abbrev powerSource := "bgb.492.4.1.form-and-content-of-borrower-power"
abbrev exceptPowerSource := "bgb.492.4.2.litigation-and-notarial-power-excluded"

private def fact (src label : String) (evidence : Evidence) : Guard := .fact label evidence [src]

private def branch (id : String) (sources : List String) (f : Facts) (outcome : String) (guard : Guard)
    (eventAt : Option Tick := none) : Branch String :=
  ⟨"consumer-loan-contract-" ++ id, sources, f.context.subject, outcome, guard,
    if guard.established then eventAt else none⟩

inductive StricterForm where
  | noneRequired (legallyEstablished : Evidence)
  | required (kind : Form.FormKind) (sourceDescription : String) (legallyEstablished : Evidence)
  | unknown | disputed
  deriving Repr

def StricterForm.standard (s : StricterForm) : Guard :=
  let src := stricterSource
  fact src "Eine strengere vorgeschriebene Form ist nach rechtlicher Prüfung für diesen Gegenstand ausgeschlossen"
    (match s with
      | .noneRequired .yes => .yes | .required _ _ .yes => .no
      | .noneRequired .disputed | .required _ _ .disputed | .disputed => .disputed
      | _ => .unknown)

def StricterForm.governs (s : StricterForm) : Guard :=
  let src := stricterSource
  match s with
  | .required _ legal established => .all [.check "Rechtsgrund der strengeren Form ist bezeichnet" (!legal.isEmpty),
      fact src "Die konkret bezeichnete strengere Form ist gesetzlich vorgeschrieben" established]
  | .noneRequired .yes => fact src "Eine strengere gesetzliche Form ist einschlägig" .no
  | .noneRequired .disputed | .disputed => fact src "Ob eine strengere Form gesetzlich gilt" .disputed
  | _ => fact src "Ob eine strengere Form gesetzlich gilt" .unknown

def standardFormDutyRule (f : Facts) (s : StricterForm) (written : Bool) : Branch String :=
  let kind := if written then "Schriftform" else "Textform"
  branch (if written then "written-form-for-mortgage-credit" else "text-form-for-general-credit")
    [baseFormSource] f ("Der bezeichnete Verbraucherdarlehensvertrag bedarf der " ++ kind ++ ".")
    (.all [f.withinScope (.form .primary), s.standard, if written then f.immovable else f.general]) f.context.timeMark

def stricterFormRule (f : Facts) (s : StricterForm) : Branch String :=
  let (outcome, requiredBy) := match s with
    | .required _ legal _ => ("Für den bezeichneten Vertrag bleibt die strengere Formvorschrift maßgeblich. Grundlage ist " ++ legal ++ ".", s.governs)
    | _ => ("Eine strengere Form ist nur unter ihren eigenen Voraussetzungen vorgeschrieben.", s.governs)
  branch "stricter-form-prevails" [stricterSource] f outcome (.all [f.withinScope (.form .primary), requiredBy]) f.context.timeMark

structure DocumentDeclaration where
  act : LoanCommunication
  formal : Form.DeclarationFacts
  generatedByAutomatedInstallation : Evidence := .unknown
  legallyAttributesDeclarationToSender : Evidence := .unknown
  deriving Repr

def DocumentDeclaration.guard (d : DocumentDeclaration) (f : Facts) (byLender : Bool) (src : String) : Guard :=
  .all [d.act.guard f.context (if byLender then .lenderToBorrower else .borrowerToLender) src,
    fact src "Die konkrete Willenserklärung gehört rechtlich dem angegebenen Aussteller"
      d.legallyAttributesDeclarationToSender]

structure ContractDeclarations where
  lender : DocumentDeclaration
  borrower : DocumentDeclaration
  lenderOffers : Evidence := .unknown
  accordingAcceptanceForTheseExactTerms : Evidence := .unknown
  deliveredAsSeparateWrittenOfferAndAcceptance : Evidence := .unknown
  sameOrEquivalentDocuments : Form.Facts := {}
  coversThisVersionOfTheAgreement : Evidence := .unknown
  deriving Repr

private def ordered (a b : Observation) (src label : String) : Guard :=
  match a.when?, b.when? with
  | some t, some u => .check label (t.noLaterThan u)
  | _, _ => fact src label .unknown

def ContractDeclarations.guard (d : ContractDeclarations) (f : Facts) (src : String) : Guard :=
  .all [d.lender.guard f true src, d.borrower.guard f false src,
    .check "Antrag und Annahme sind durch unterschiedliche Kennungen bestimmt"
      (d.lender.act.id != d.borrower.act.id),
    fact src "Die Annahme ist rechtlich als passende Annahme der konkret zugeordneten Darlehensbedingungen belegt"
      d.accordingAcceptanceForTheseExactTerms,
    fact src "Die vorgelegten Erklärungen decken genau die am maßgeblichen Zeitpunkt geprüfte Fassung des Darlehens"
      d.coversThisVersionOfTheAgreement,
    (match f.context.stage with
      | .concluded => .all [
          ordered d.borrower.act.received (observedConclusion f.context) src "Darlehensnehmererklärung spätestens beim Abschluss",
          ordered d.lender.act.received (observedConclusion f.context) src "Darlehensgebererklärung spätestens beim Abschluss"]
      | _ => .top),
    match d.lenderOffers with
    | .yes => ordered d.lender.act.received d.borrower.act.received src "Antrag des Darlehensgebers vor Annahme des Darlehensnehmers"
    | .no => ordered d.borrower.act.received d.lender.act.received src "Antrag des Darlehensnehmers vor Annahme des Darlehensgebers"
    | .unknown => fact src "Zuordnung von Antrag und Annahme" .unknown
    | .disputed => fact src "Zuordnung von Antrag und Annahme" .disputed]

def ContractDeclarations.formFacts (d : ContractDeclarations) : Form.Facts :=
  { d.sameOrEquivalentDocuments with declarations := .bilateral d.lender.formal d.borrower.formal }

def DocumentDeclaration.lenderAutomation (d : DocumentDeclaration) (f : Facts) : Guard :=
  let src := automatedDeclarationSource
  .all [d.guard f true src,
    fact src "Gerade diese Erklärung des Darlehensgebers ist mit einer automatischen Einrichtung erstellt"
      d.generatedByAutomatedInstallation]

def automatedLenderDeclarationRule (f : Facts) (s : StricterForm) (d : DocumentDeclaration) : Branch String :=
  branch "lenders-automated-declaration-needs-no-signature" [automatedDeclarationSource] f
    "Die konkret automatisiert erstellte Erklärung des Darlehensgebers bedarf keiner Unterzeichnung. Die übrigen Formerfordernisse bleiben eigenständig prüfbar."
    (.all [f.withinScope (.form .primary), s.standard, d.lenderAutomation f]) (d.act.received.when?.bind Moment.tick?)

def ContractDeclarations.separateWriting (d : ContractDeclarations) (f : Facts) : Guard :=
  let src := separateSource
  .all [d.guard f src,
    fact src "Antrag und Annahme wurden jeweils auf getrennten schriftlichen Urkunden erklärt"
      d.deliveredAsSeparateWrittenOfferAndAcceptance,
    Form.signedPaper "Darlehensnehmer" d.borrower.formal,
    .any [Form.signedPaper "Darlehensgeber" d.lender.formal,
      .all [fact src "Die automatisierte Erklärung des Darlehensgebers ist schriftlich dokumentiert" d.lender.formal.actualDocument,
        d.lender.lenderAutomation f]]]

def separateWrittenDeclarationsRule (f : Facts) (s : StricterForm) (d : ContractDeclarations) : Branch String :=
  branch "separate-written-declarations-suffice" [separateSource] f
    "Der getrennt schriftliche Antrag und die getrennt schriftliche Annahme genügen hier der vorgeschriebenen Schriftform."
    (.all [(standardFormDutyRule f s true).guard, d.separateWriting f]) f.context.timeMark

def contractFormSatisfiedRule (f : Facts) (s : StricterForm) (d : ContractDeclarations) : Branch String :=
  let checked := match s with
    | .required kind legal _ => .all [(stricterFormRule f s).guard,
        Form.formCompliance ⟨legal, kind, .statutory, .yes, .unknown, d.formFacts⟩]
    | _ => .any [
        .all [(standardFormDutyRule f s false).guard, Form.textForm d.formFacts],
        .all [(standardFormDutyRule f s true).guard, .any [Form.writtenForm d.formFacts, d.separateWriting f]]]
  branch "loan-form-satisfied-by-matching-declarations" [baseFormSource] f
    "Die für den konkreten Darlehensvertrag geprüfte Form wird durch die zugeordneten Erklärungen eingehalten."
    (.all [d.guard f baseFormSource, checked]) f.context.timeMark

inductive CheckboxTarget where
  | principal
  | associatedService (otherContract : String) (service : String) (offeredWithThisLoan : Evidence)
  deriving Repr

inductive Selection where
  | preselected (usedAsOnlyAssent : Evidence)
  | active (clearlyAndUnambiguouslyMarksAssent : Evidence)
  | withoutCheckbox | unknown | disputed
  deriving Repr

structure CheckboxDeclaration where
  reference : LoanRef
  madeBy : String
  declaration : String
  givenAt : Observation
  target : CheckboxTarget
  selection : Selection
  informedAt : Observation
  informedOfContent : Evidence := .unknown
  informedOfEssentialMeaning : Evidence := .unknown
  noticeBeforeDeclarationAtSameMark : Evidence := .unknown
  deriving Repr

def CheckboxDeclaration.targetGuard (b : CheckboxDeclaration) (f : Facts) : Guard :=
  match b.target with
  | .principal => .top
  | .associatedService id service e => .all [
      .check "Zusatzvertrag und Leistung sind bezeichnet und vom Darlehen unterscheidbar"
        (!id.isEmpty && id != f.context.reference.loan && !service.isEmpty),
      fact additionalServiceSource "Weitere Leistung wurde in Verbindung mit genau diesem Allgemein-Verbraucherdarlehen angeboten" e]

def CheckboxDeclaration.guard (b : CheckboxDeclaration) (f : Facts) (src : String) : Guard :=
  f.context.sameLoan b.reference src "Darlehensnehmererklärung" (.all [
    f.withinScope (.form .checkboxes), f.general,
    .check "Die bezeichnete Erklärung stammt vom konkreten Darlehensnehmer"
      (b.madeBy == f.context.reference.borrower && !b.declaration.isEmpty),
    b.givenAt.seen f.context.asOf "Abgabe der bezeichneten Darlehensnehmererklärung" [src],
    b.targetGuard f])

private def CheckboxDeclaration.source (b : CheckboxDeclaration) (src : String) : List String :=
  match b.target with
  | .principal => [src]
  | .associatedService _ _ _ => [src, additionalServiceSource]

def presetCheckboxInsufficientRule (f : Facts) (b : CheckboxDeclaration) : Branch String :=
  let src := preselectedSource
  branch "preset-is-insufficient" (b.source src) f
    "Die festgestellte voreingestellte Option reicht als alleinige Erklärung des Darlehensnehmers zum Abschluss des bezeichneten Vertrags nicht aus."
    (.all [b.guard f src, fact src "Vorbelegte Option ist die einzige als Zustimmung vorgelegte Handlung" (match b.selection with
      | .preselected e => e | .active _ | .withoutCheckbox => .no | .unknown => .unknown | .disputed => .disputed)])
    (b.givenAt.when?.bind Moment.tick?)

def CheckboxDeclaration.priorNotice (b : CheckboxDeclaration) (c : ConsumerLoanScope.Context) : Guard :=
  let src := checkboxSource
  .all [b.informedAt.seen c.asOf "Belegter Hinweis für den Darlehensnehmer zum selben Kästchen" [src],
    (match b.informedAt.when?, b.givenAt.when? with
      | some informed, some declared =>
        if !(informed.noLaterThan declared) then .check "Hinweis kam vor der Erklärung" false
        else if !(declared.noLaterThan informed) then .check "Hinweis kam vor der Erklärung" true
        else fact src "Hinweis wurde vor der konkreten Erklärung bei gleicher Zeitmarke gegeben" b.noticeBeforeDeclarationAtSameMark
      | _, _ => fact src "Reihenfolge der Abgabe dieser Erklärung und des Hinweises" .unknown),
    fact src "Hinweis vermittelt den Inhalt der konkret vermittelten Vereinbarung" b.informedOfContent,
    fact src "Hinweis vermittelt den Wesensgehalt dieser Vereinbarung" b.informedOfEssentialMeaning]

def checkboxRequirementsRule (f : Facts) (b : CheckboxDeclaration) : Branch String :=
  let src := checkboxSource
  branch "active-checkboxes-require-prior-notice-and-clear-assent" (b.source src) f
    "Bei verwendeten zu markierenden Kästchen muss der Darlehensnehmer vor seiner Erklärung über Inhalt und Wesensgehalt informiert sein und seinen Abschlusswillen eindeutig und unmissverständlich erklären."
    (.all [b.guard f src, fact src "Im konkret geprüften Abschlussweg verwendet der Darlehensgeber zu markierende Kästchen"
      (match b.selection with
        | .active _ => .yes | .preselected _ | .withoutCheckbox => .no | .unknown => .unknown | .disputed => .disputed)])
    (b.givenAt.when?.bind Moment.tick?)

def positiveCheckboxDeclarationRule (f : Facts) (b : CheckboxDeclaration) : Branch String :=
  let src := checkboxSource
  branch "active-checkbox-assent-after-prior-notice" (b.source src) f
    "Bei diesem Kästchen sind der vorherige Hinweis zu Inhalt und Wesensgehalt sowie die eindeutige und unmissverständliche Erklärung des Darlehensnehmers belegt."
    (.all [b.guard f src, b.priorNotice f.context, fact src "Darlehensnehmer hat der konkret bezeichneten Vereinbarung aktiv und eindeutig zugestimmt"
      (match b.selection with
        | .active e => e | .preselected _ | .withoutCheckbox => .no | .unknown => .unknown | .disputed => .disputed)])
    (b.givenAt.when?.bind Moment.tick?)

/-- Einzelgruppen der Pflichtangaben. Insbesondere können die durch § 491
    eingeschränkten Nummern nicht als anderer Punkt desselben Satzes eingegeben werden. -/
inductive ContentKey where
  | sixFirst (number : Fin 24)
  | sixFurther (designation : String)
  | seven (designation : String)
  | eight (firstSentence : Bool) (designation : String)
  | eleven (designation : String)
  | twelve (designation : String)
  | thirteen (designation : String)
  deriving BEq, Repr

def ContentKey.label : ContentKey → String
  | .sixFirst n => s!"Art. 247 § 6 Abs. 1 Satz 1 Nr. {n.val + 1} EGBGB"
  | .sixFurther d => "Art. 247 § 6 EGBGB, " ++ d
  | .seven d => "Art. 247 § 7 EGBGB, " ++ d
  | .eight true d => "Art. 247 § 8 Satz 1 EGBGB, " ++ d
  | .eight false d => "Art. 247 § 8 Sätze 2 und 3 EGBGB, " ++ d
  | .eleven d => "Art. 247 § 11 EGBGB, " ++ d
  | .twelve d => "Art. 247 § 12 EGBGB, " ++ d
  | .thirteen d => "Art. 247 § 13 EGBGB, " ++ d

def ContentKey.withinScope (k : ContentKey) (f : Facts) : Guard :=
  match k with
  | .sixFirst n => f.withinScope (.egbgb247SixOne n)
  | .sixFurther _ => .deny f.hasRescheduling
  | .seven _ => f.immovable
  | .eight firstSentence _ => f.withinScope (.egbgb247Eight firstSentence)
  | _ => .top

private def alwaysRequiredKeys : List ContentKey :=
  [.sixFirst 0, .sixFirst 1, .sixFirst 3, .sixFirst 5, .sixFirst 6, .sixFirst 7, .sixFirst 16]

structure ContentItem where
  key : ContentKey
  otherwiseRequiredForThisKindOfLoan : Evidence := .unknown
  statedProperlyInThisDocument : Evidence := .unknown
  deriving Repr

def ContentItem.required (i : ContentItem) (f : Facts) : Guard :=
  let e := if alwaysRequiredKeys.contains i.key then .yes else i.otherwiseRequiredForThisKindOfLoan
  .all [i.key.withinScope f,
    fact requiredContentSource (i.key.label ++ " ist nach den konkreten Art.-247-Voraussetzungen einschlägig") e]

def ContentItem.stated (i : ContentItem) : Guard :=
  fact requiredContentSource (i.key.label ++ " ist im geprüften Dokument mit richtigem Inhalt angegeben")
    i.statedProperlyInThisDocument

structure ContentChecklist where
  reference : LoanRef
  document : String
  items : List ContentItem
  concernsPreciselyThisContractDocumentation : Evidence := .unknown
  legallyCoversEveryRelevantItem : Evidence := .unknown
  deriving Repr

def ContentChecklist.bound (c : ContentChecklist) (f : Facts) : Guard :=
  f.context.sameLoan c.reference requiredContentSource "Liste der Pflichtangaben" (.all [
    .check "Formdokument ist konkret bezeichnet" (!c.document.isEmpty),
    fact requiredContentSource "Die Liste betrifft die genau bezeichnete Darlehensurkunde"
      c.concernsPreciselyThisContractDocumentation])

def ContentChecklist.consistency (c : ContentChecklist) : Guard :=
  if c.items.all (fun i => (c.items.filter (fun other => other.key == i.key)).length == 1) then .top
  else fact requiredContentSource "Mehrfach belegter identischer Informationspunkt im Ausgangsdokument ist zu klären" .disputed

def ContentChecklist.complete (c : ContentChecklist) (f : Facts) : Guard := .all [
  c.bound f, c.consistency,
  .all (alwaysRequiredKeys.map fun k =>
    if c.items.any (·.key == k) then .top else .any [.deny (k.withinScope f),
      fact requiredContentSource (k.label ++ " benötigt einen konkreten Beleg in der Liste") .unknown]),
  fact requiredContentSource "Sämtliche nach Vertragsart und weiteren Voraussetzungen einschlägigen Angaben aus Art. 247 §§ 6 bis 13 wurden geprüft"
    c.legallyCoversEveryRelevantItem,
  .all (c.items.map fun i => .any [.deny (i.required f), i.stated])]

def ContentChecklist.omitsRequired (c : ContentChecklist) (f : Facts) : Guard := .all [
  c.bound f, c.consistency,
  .any [
    .any (c.items.map fun i => .all [i.required f, .deny i.stated]),
    .fact "Weitere tatsächlich fehlende Pflichtangaben aus der geprüften Urkunde und Art. 247 §§ 6 bis 13"
      (if c.legallyCoversEveryRelevantItem == .yes then .no else if c.legallyCoversEveryRelevantItem == .disputed then .disputed else .unknown)
      [requiredContentSource]]]

def contractContentDutyRule (f : Facts) : Branch String :=
  branch "loan-document-must-contain-statutory-details" [requiredContentSource] f
    "Der Verbraucherdarlehensvertrag muss die für diesen Vertrag vorgeschriebenen Angaben nach Art. 247 §§ 6 bis 13 EGBGB enthalten."
    (f.withinScope (.form .content)) f.context.timeMark

def contractContentSatisfiedRule (f : Facts) (c : ContentChecklist) : Branch String :=
  branch "loan-document-contains-statutory-details" [requiredContentSource] f
    "Die konkret bezeichnete Urkunde enthält nach den belegten Art.-247-Prüfungen alle erforderlichen Vertragsangaben."
    (.all [(contractContentDutyRule f).guard, c.complete f]) f.context.timeMark

structure ContractCopy where
  instrument : LoanCommunication
  correctCopyOfThisContract : Evidence := .unknown
  deriving Repr

def copyDutyRule (f : Facts) : Branch String :=
  branch "provide-copy-after-closing" [copySource] f
    "Nach Abschluss muss der Darlehensgeber dem Darlehensnehmer eine Abschrift des konkreten Vertrags zur Verfügung stellen."
    (.all [f.withinScope (.form .copy), f.context.formed]) f.context.timeMark

def copyProvidedRule (f : Facts) (c : ContractCopy) : Branch String :=
  branch "loan-copy-actually-provided" [copySource] f
    "Eine Abschrift des konkreten Vertrags wurde dem Darlehensnehmer nach Abschluss zur Verfügung gestellt."
    (.all [(copyDutyRule f).guard, c.instrument.guard f.context .lenderToBorrower copySource,
      ordered (observedConclusion f.context) c.instrument.received copySource "Vertragsabschrift beim oder nach rechtlichem Abschluss",
      fact copySource "Bezeichnete Urkunde ist eine Abschrift des konkret abgeschlossenen Vertrags"
        c.correctCopyOfThisContract]) (c.instrument.received.when?.bind Moment.tick?)

inductive LoanContinuance where
  | assessed (reference : LoanRef) (asOf : Moment) (stillExists : Evidence)
  | ended (reference : LoanRef) (whenEnded : Observation) (terminationLegallyEffective : Evidence)
  | unknown | disputed
  deriving Repr

def LoanContinuance.guard (x : LoanContinuance) (f : Facts) : Guard :=
  let src := scheduleSource
  let label := "Darlehensverhältnis besteht am konkret geprüften Zeitpunkt nach Art. 247 § 14 Abs. 3 EGBGB fort"
  match x with
  | .assessed reference asOf e => f.context.sameLoan reference src "Fortbestand des Darlehensvertrags" (
      if asOf.noLaterThan f.context.asOf && f.context.asOf.noLaterThan asOf
      then fact src label e else fact src (label ++ " für den aktuellen Bewertungszeitpunkt") .unknown)
  | .ended reference expiry effective => f.context.sameLoan reference src "Ende des Darlehensvertrags" (
      match (observedConclusion f.context).when?, expiry, effective with
      | some started, .occurred endTime, .yes =>
        if !(started.noLaterThan endTime) then fact src (label ++ " bei widersprüchlicher Ereignisfolge") .disputed
        else if endTime.noLaterThan f.context.asOf then fact src s!"{label} bei belegtem Vertragsende am {endTime.display}" .no
        else fact src (label ++ " vor dem späteren dokumentierten Endzeitpunkt") .unknown
      | _, .disputed, _ | _, _, .disputed => fact src label .disputed
      | _, _, _ => fact src label .unknown)
  | .unknown => fact src label .unknown
  | .disputed => fact src label .disputed

structure RepaymentScheduleBasis where
  reference : LoanRef
  repaymentDate : Option Moment := none
  designatedTimeExists : Evidence := .unknown
  legallyAppliesToThisRepayment : Evidence := .unknown
  continuing : LoanContinuance := .unknown
  deriving Repr

def RepaymentScheduleBasis.guard (b : RepaymentScheduleBasis) (f : Facts) : Guard :=
  let src := scheduleSource
  f.context.sameLoan b.reference src "Zeit für die Rückzahlung" (.all [
    fact src "Ein Zeitpunkt für die Rückzahlung ist rechtlich bestimmt" b.designatedTimeExists,
    fact src "Fälligkeitstermin gehört zur Rückzahlung gerade dieses Darlehens" b.legallyAppliesToThisRepayment,
    b.continuing.guard f,
    match (observedConclusion f.context).when?, b.repaymentDate with
    | some concluded, some repayment => .check s!"Rückzahlungstermin am {repayment.display} liegt frühestens beim Vertragsabschluss"
        (concluded.noLaterThan repayment)
    | _, _ => fact src "Rechtlich bestimmter Abschluss- und Rückzahlungstermin" .unknown])

def repaymentScheduleClaimRule (f : Facts) (b : RepaymentScheduleBasis) : Branch String :=
  branch "claim-for-repayment-schedule" [scheduleSource] f
    "Bei bestimmter Rückzahlungszeit kann der Darlehensnehmer während des laufenden Darlehensverhältnisses jederzeit einen Tilgungsplan nach Art. 247 § 14 EGBGB verlangen."
    (.all [f.withinScope (.form .schedule), f.context.formed, b.guard f]) f.context.timeMark

inductive PowerKind where
  | ordinary | notarized | litigation | unknown | disputed
  deriving Repr

structure BorrowerPower where
  reference : LoanRef
  id : String
  grantor : String
  representative : String
  granted : Observation
  kind : PowerKind
  legalKindEstablished : Evidence := .unknown
  specificallyToConcludeThisCredit : Evidence := .unknown
  formalDeclaration : Form.DeclarationFacts := {}
  content : ContentChecklist
  deriving Repr

def BorrowerPower.scope (p : BorrowerPower) (f : Facts) : Guard :=
  let src := powerSource
  f.context.sameLoan p.reference src "Vollmacht" (.all [f.withinScope (.form .power),
    .check "Vollmachtgeber, Bevollmächtigter und Gegenstand sind konkret zugeordnet"
      (!p.id.isEmpty && p.grantor == f.context.reference.borrower && !p.representative.isEmpty && p.representative != p.grantor),
    p.granted.seen f.context.asOf "Erteilung der bezeichneten Darlehensvollmacht" [src],
    (match f.context.stage with
      | .concluded => ordered p.granted (observedConclusion f.context) src "Darlehensvollmacht spätestens beim bezeichneten Abschluss erteilt"
      | _ => .top),
    fact src "Vollmacht wird vom Darlehensnehmer zum Abschluss genau dieses Verbraucherdarlehens erteilt"
      p.specificallyToConcludeThisCredit,
    fact src "Rechtliche Einordnung der konkret erteilten Vollmacht als angegebene Vollmachtsart" p.legalKindEstablished])

def BorrowerPower.ordinary (p : BorrowerPower) (f : Facts) : Guard :=
  .all [p.scope f, fact powerSource "Anders als Prozessvollmacht und notariell beurkundete Vollmacht"
    (match p.kind with
      | .ordinary => .yes | .notarized | .litigation => .no | .unknown => .unknown | .disputed => .disputed)]

def powerExceptionRule (f : Facts) (p : BorrowerPower) : Branch String :=
  branch "notarial-or-litigation-power-is-excepted" [exceptPowerSource] f
    "Bei der konkret zugeordneten Prozessvollmacht oder notariell beurkundeten Vollmacht gilt die Erstreckung nach § 492 Abs. 4 Satz 1 nicht."
    (.all [p.scope f, fact exceptPowerSource "Vollmacht ist Prozessvollmacht oder notariell beurkundet" (match p.kind with
      | .notarized | .litigation => .yes | .ordinary => .no | .unknown => .unknown | .disputed => .disputed)])
    (p.granted.when?.bind Moment.tick?)

def ordinaryPowerRequirementsRule (f : Facts) (p : BorrowerPower) : Branch String :=
  branch "loan-form-and-content-extend-to-the-power" [powerSource] f
    "Die für den Vertrag vorgesehenen Regeln aus § 492 Abs. 1 und 2 gelten auch für die konkret bezeichnete Vollmacht des Darlehensnehmers."
    (p.ordinary f) (p.granted.when?.bind Moment.tick?)

def powerRequirementsSatisfiedRule (f : Facts) (p : BorrowerPower) (s : StricterForm) : Branch String :=
  let fFacts : Form.Facts := { declarations := .single p.formalDeclaration }
  let imposed := match s with
    | .required kind legal _ => .all [s.governs, Form.formCompliance ⟨legal, kind, .statutory, .yes, .unknown, fFacts⟩]
    | _ => .all [s.standard, .any [.all [f.general, Form.textForm fFacts], .all [f.immovable, Form.writtenForm fFacts]]]
  branch "power-contains-the-required-form-and-content" [powerSource] f
    "Die konkrete Vollmacht erfüllt unter den bezeugten Umständen die auf sie erstreckten Formerfordernisse und die Pflichtangaben."
    (.all [p.ordinary f, imposed,
      .check "Die geprüften Pflichtangaben stehen in der Urkunde der konkret bezeichneten Vollmacht"
        (p.content.document == p.id),
      p.content.complete f]) (p.granted.when?.bind Moment.tick?)

end GermanLegalLean.BGB.ConsumerLoanContractForm
