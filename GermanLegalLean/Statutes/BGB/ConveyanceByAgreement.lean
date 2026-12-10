import GermanLegalLean.Statutes.BGB.LandRegisterTransactions
import GermanLegalLean.Statutes.BGB.PriorityNotice
import GermanLegalLean.Statutes.BGB.MovablesTitle
import GermanLegalLean.Statutes.BGB.ContractObligations

namespace GermanLegalLean.BGB.ConveyanceByAgreement

open PerformanceBreach (Occurrence Record)
open AvoidanceGrounds (Moment Observation)

abbrev presenceSource := "bgb.925.1.1.simultaneous-appearance"
abbrev notarySource := "bgb.925.1.2.notary-competent"
abbrev otherAuthoritySource := "bgb.925.1.2.other-competent-authorities"
abbrev settlementSource := "bgb.925.1.3.court-settlement"
abbrev insolvencySource := "bgb.925.1.3.insolvency-plan"
abbrev restructuringSource := "bgb.925.1.3.restructuring-plan"
abbrev termSource := "bgb.925.2.1.condition-or-time"
abbrev deedSource := "bgb.925a.1.underlying-deed"
abbrev includedAccessorySource := "bgb.926.1.1.accessory-title"
abbrev doubtSource := "bgb.926.1.2.accessory-intent"
abbrev movableReferenceSource := "bgb.926.2.1.movable-rules-reference"
abbrev possessionTimeSource := "bgb.926.2.1.possession-good-faith-time"
abbrev accessoryConsequencesSource := "bgb.926.2.1.corresponding-concrete-acquisition-paths"
abbrev exclusionOptionSource := "bgb.927.1.1.exclusion-with-possession"
abbrev possessionCalculationSource := "bgb.927.1.2.possession-calendar"
abbrev registeredOwnerSource := "bgb.927.1.3.registered-owner-extra-requirements"
abbrev exclusionAcquisitionSource := "bgb.927.2.1.title-through-registration"
abbrev thirdOwnerSource := "bgb.927.3.1.protected-third-owner"
abbrev thirdObjectionSource := "bgb.927.3.1.protected-third-objection"
abbrev abandonmentSource := "bgb.928.1.1.abandonment-and-registration"
abbrev statePowerSource := "bgb.928.2.1.state-fiscus-power"
abbrev stateTitleSource := "bgb.928.2.2.state-fiscus-registration"

private def finding (id : String) (sources : List String) (subject outcome : String)
    (guard : Guard) (time : Option Tick := none) : Branch String :=
  ⟨id, sources, subject, outcome, guard, if guard.established then time else none⟩

private def identified (event : Occurrence) (time : Tick) (label : String) (sources : List String) : Guard :=
  .all [.check (label ++ " trägt eine konkrete Vorgangskennung") !event.name.isEmpty,
    event.observed time label sources]

inductive Participant where
  | personal (person : String)
  | represented (principal representative : String) (representationAllowed : Evidence)
  | unknown | disputed
  deriving Repr

def Participant.represents (p : Participant) (proper : String) : Guard :=
  match p with
  | .personal person => .check "Der bezeichnete Teil nimmt selbst an der Erklärung teil" (person == proper)
  | .represented principal representative allowed => .all [
      .check "Der konkret bezeichnete Vertreter erklärt für den richtigen Teil"
        (principal == proper && !representative.isEmpty),
      .fact "Vertretungsbefugnis und Zulässigkeit der Vertretung in diesem Vorgang sind festgestellt"
        allowed [presenceSource]]
  | .unknown => .fact ("Teilnahme an der Auflassung für " ++ proper) .unknown [presenceSource]
  | .disputed => .fact ("Teilnahme an der Auflassung für " ++ proper) .disputed [presenceSource]

inductive ReceivingOffice where
  | notary (person : String) (commissionEstablished : Evidence)
  | furtherOffice (authority : String) (competenceEstablished : Evidence)
  | unknown | disputed
  deriving Repr

inductive InstrumentKind where
  | courtSettlement | insolvencyPlan | restructuringPlan
  deriving BEq, Repr

def InstrumentKind.source : InstrumentKind → String
  | .courtSettlement => settlementSource
  | .insolvencyPlan => insolvencySource
  | .restructuringPlan => restructuringSource

def InstrumentKind.label : InstrumentKind → String
  | .courtSettlement => "gerichtlicher Vergleich"
  | .insolvencyPlan => "rechtskräftig bestätigter Insolvenzplan"
  | .restructuringPlan => "rechtskräftig bestätigter Restrukturierungsplan"

def InstrumentKind.id : InstrumentKind → String
  | .courtSettlement => "court-settlement"
  | .insolvencyPlan => "insolvency-plan"
  | .restructuringPlan => "restructuring-plan"

structure Appearance where
  office : ReceivingOffice
  first : Participant
  second : Participant
  simultaneousInThisProceeding : Evidence := .unknown
  deriving Repr

structure Instrument where
  kind : InstrumentKind
  document : String
  contentRecorded : Occurrence
  legallyRecognizedAsThisInstrument : Evidence := .unknown
  exactDeclarationsRecorded : Evidence := .unknown
  finalConfirmation : Record Occurrence := {}
  deriving Repr

inductive Setting where
  | appearance (facts : Appearance)
  | instrument (facts : Instrument)
  | outside | unknown | disputed
  deriving Repr

inductive DeclarationTerm where
  | unconditional | condition | timeTerm | both | unknown | disputed
  deriving Repr

def DeclarationTerm.isRestricted : DeclarationTerm → Evidence
  | .unconditional => .no
  | .condition | .timeTerm | .both => .yes
  | .unknown => .unknown
  | .disputed => .disputed

structure Conveyance where
  matter : LandRegisterTransactions.Matter
  observation : Occurrence
  mutualDeclarationOfTransfer : Evidence := .unknown
  setting : Setting := .unknown
  term : DeclarationTerm := .unknown
  independentRequirements : Evidence := .unknown
  deriving Repr

def Conveyance.declarations (f : Conveyance) (source : String) : Guard := .all [
  .check "Erklärungsakt, Grundstück, Veräußerer und Erwerber sind bezeichnet"
    (!f.matter.id.isEmpty && !f.matter.parcel.isEmpty && !f.matter.holder.isEmpty && !f.matter.other.isEmpty),
  .check "Veräußerer und Erwerber sind verschiedene Personen" (f.matter.holder != f.matter.other),
  identified f.observation f.matter.asOf "Erklärte Einigung über die Übertragung dieses Grundeigentums" [source],
  .fact "Beide Willenserklärungen stimmen über die Übertragung dieses Grundstückseigentums überein"
    f.mutualDeclarationOfTransfer [source]]

def Conveyance.appearance (f : Conveyance) (notarial : Bool) : Guard :=
  let source := if notarial then notarySource else otherAuthoritySource
  match f.setting with
  | .appearance a =>
    let competence := match a.office with
      | .notary person appointed => .all [.check "Der Notar ist bezeichnet" !person.isEmpty,
          .check "Die urkundliche Person ist Notar" notarial,
          .fact "Die Notareigenschaft ist für diesen Zeitpunkt belegt" appointed [source]]
      | .furtherOffice authority enabled => .all [.check "Die weitere Stelle ist bezeichnet" !authority.isEmpty,
          .check "Die Empfangsstelle ist eine weitere Stelle" !notarial,
          .fact "Die konkrete Zuständigkeit dieser weiteren Stelle ist nach den sonstigen Vorschriften festgestellt"
            enabled [source]]
      | .unknown => .fact "Art und Zuständigkeit der Empfangsstelle" .unknown [source]
      | .disputed => .fact "Art und Zuständigkeit der Empfangsstelle" .disputed [source]
    .all [f.declarations presenceSource, competence, a.first.represents f.matter.holder,
      a.second.represents f.matter.other,
      .fact "Beide Teile sind bei der Abgabe der Erklärungen gleichzeitig vor dieser Stelle anwesend"
        a.simultaneousInThisProceeding [presenceSource]]
  | .unknown => .fact "Abgabe bei gleichzeitiger Anwesenheit vor der zuständigen Stelle" .unknown [source]
  | .disputed => .fact "Abgabe bei gleichzeitiger Anwesenheit vor der zuständigen Stelle" .disputed [source]
  | _ => .bottom

def presenceRule (f : Conveyance) (notarial : Bool) : Branch String :=
  let source := if notarial then notarySource else otherAuthoritySource
  finding (if notarial then "conveyance-notarial-appearance" else "conveyance-other-authority")
    [presenceSource, source] f.matter.id
    (if notarial then "Die dingliche Einigung ist bei gleichzeitiger Anwesenheit beider Teile vor einem Notar erklärt."
      else "Die dingliche Einigung ist bei gleichzeitiger Anwesenheit beider Teile vor der bezeichneten weiteren zuständigen Stelle erklärt.")
    (f.appearance notarial) (some f.observation.atTime)

def Conveyance.instrument (f : Conveyance) (kind : InstrumentKind) : Guard :=
  let source := kind.source
  match f.setting with
  | .instrument instrument => .all [f.declarations source,
      .check "Dokumentart und konkreter gerichtlicher Vorgang sind bezeichnet"
        (instrument.kind == kind && !instrument.document.isEmpty),
      identified instrument.contentRecorded f.observation.atTime "Erklärungen im bezeichneten Dokument aufgenommen" [source],
      .fact ("Die Voraussetzungen für die rechtliche Einordnung als " ++ kind.label ++ " sind festgestellt")
        instrument.legallyRecognizedAsThisInstrument [source],
      .fact "Das Dokument enthält die Erklärungen zu dieser Übertragung zwischen diesen Beteiligten"
        instrument.exactDeclarationsRecorded [source],
      if kind == .courtSettlement then .top else
        instrument.finalConfirmation.guard "Rechtskraft der Bestätigung gerade dieses Plans" [source] fun e => .all [
          identified e f.observation.atTime "Rechtskraft der Planbestätigung eingetreten" [source],
          .check "Rechtskräftige Bestätigung bezieht sich auf den bezeichneten Plan"
            (e.name == instrument.document && instrument.contentRecorded.atTime ≤ e.atTime)]]
  | .unknown => .fact kind.label .unknown [source]
  | .disputed => .fact kind.label .disputed [source]
  | _ => .bottom

def instrumentRule (f : Conveyance) (kind : InstrumentKind) : Branch String :=
  finding ("conveyance-instrument-" ++ kind.id) [kind.source] f.matter.id
    s!"Für die Erklärung der Auflassung ist die Form {kind.label} belegt."
    (f.instrument kind) (some f.observation.atTime)

def Conveyance.conditional (f : Conveyance) : Guard :=
  .fact "Die dingliche Einigung selbst ist auf eine Bedingung oder Zeitbestimmung gestellt"
    f.term.isRestricted [termSource]

def restrictedConveyanceRule (f : Conveyance) : Branch String :=
  finding "conveyance-condition-or-time-ineffective" [termSource] f.matter.id
    "Die bedingte oder mit Zeitbestimmung erklärte Auflassung ist unwirksam."
    (.all [f.declarations termSource, f.conditional]) (some f.observation.atTime)

def validConveyanceRule (f : Conveyance) : Branch String :=
  finding "conveyance-effective-declarations" [presenceSource, termSource] f.matter.id
    "Für die erklärte Auflassung sind die geprüften Form- und Inhaltsvoraussetzungen erfüllt."
    (.all [.any [f.appearance true, f.appearance false, f.instrument .courtSettlement,
      f.instrument .insolvencyPlan, f.instrument .restructuringPlan], .deny f.conditional,
      .fact "Die übrigen Voraussetzungen der konkret erklärten Auflassung sind festgestellt, insbesondere Geschäftsfähigkeit und sonstige erforderliche Zustimmung"
        f.independentRequirements [presenceSource]]) (some f.observation.atTime)

structure OwnershipEntry where
  entry : LandRegisterTransactions.RegisterRecord
  parcel : String
  owner : String
  deriving Repr

def OwnershipEntry.matchesTransfer (e : OwnershipEntry) (m : LandRegisterTransactions.Matter) (source : String) : Guard :=
  .all [identified e.entry.observation m.asOf "Bestimmte Eigentumseintragung" [source],
    e.entry.guard m .entry m.asOf source,
    .check "Die Eintragung betrifft den Eigentumswechsel an genau diesem Grundstück und für die bezeichnete Person"
      (e.parcel == m.parcel && e.owner == m.other)]

structure TitleTransfer where
  conveyance : Conveyance
  ownershipPosition : String
  entitledTransferorAtDeclaration : Evidence := .unknown
  otherStatutoryRoute : Evidence := .unknown
  agreementContinuesAtCompletion : Evidence := .unknown
  entry : Record OwnershipEntry := {}
  forms : List LandRegisterTransactions.AgreementForm := []
  formsComplete : Evidence := .unknown
  deriving Repr

def TitleTransfer.agreementFacts (f : TitleTransfer) : LandRegisterTransactions.AgreementFacts := {
  matter := f.conveyance.matter
  operation := .transferOwnership
  agreement := ⟨some {
    observation := f.conveyance.observation
    matter := f.conveyance.matter.id
    operation := .transferOwnership
    holder := f.conveyance.matter.holder
    other := f.conveyance.matter.other
    mutualAgreement := f.conveyance.mutualDeclarationOfTransfer
    holderEntitledAtDeclaration := f.entitledTransferorAtDeclaration }, .yes⟩
  registration := ⟨(f.entry.selected.filter (fun e =>
    e.parcel == f.conveyance.matter.parcel && e.owner == f.conveyance.matter.other)).map (·.entry), f.entry.closed⟩
  formEvidence := f.forms
  formsComplete := f.formsComplete
  statuteOtherwiseProvides := f.otherStatutoryRoute
  agreementContinuingAtCompletion := f.agreementContinuesAtCompletion
}

def TitleTransfer.completion (f : TitleTransfer) : Option Occurrence := do
  let e ← f.entry.selected
  let d := f.conveyance.observation
  pure (if d.atTime ≤ e.entry.observation.atTime then e.entry.observation else d)

def acquiredTitleRule (f : TitleTransfer) : Branch String :=
  let m := f.conveyance.matter
  let sources := [presenceSource, termSource, LandRegisterTransactions.agreementSource]
  let exactEntry := f.entry.guard "Eigentumseintragung für diese Auflassung" sources
    (fun e => e.matchesTransfer m LandRegisterTransactions.agreementSource)
  finding "conveyance-title-acquired" sources m.parcel
    s!"Die bezeichneten Voraussetzungen des rechtsgeschäftlichen Eigentumserwerbs durch {m.other} sind erfüllt."
    (.all [(validConveyanceRule f.conveyance).guard, exactEntry,
      (LandRegisterTransactions.concurrenceRule f.agreementFacts).guard])
    (f.completion.map (·.atTime))

def bindingRule (f : TitleTransfer) (mode : LandRegisterTransactions.BindingForm) : Branch String :=
  let base := LandRegisterTransactions.agreementBindingRule f.agreementFacts mode
  finding "conveyance-binding-before-registration" (presenceSource :: base.sources) base.subject base.outcome
    (.all [(validConveyanceRule f.conveyance).guard, base.guard]) base.eventAt

structure LaterRestriction where
  application : Record LandRegisterTransactions.RegisterApplication := {}
  restriction : Record LandRegisterTransactions.RestrictionEvent := {}
  declarationCancelledBeforeRestriction : Evidence := .unknown
  deriving Repr

def protectedTitleDeclarationRule (f : TitleTransfer) (r : LaterRestriction) : Branch String :=
  let base := LandRegisterTransactions.dispositionProtectionRule
    ⟨.bilateral f.agreementFacts, r.application, r.restriction, r.declarationCancelledBeforeRestriction⟩
  finding "conveyance-later-disposition-restriction" (presenceSource :: base.sources) base.subject base.outcome
    (.all [(validConveyanceRule f.conveyance).guard, base.guard]) base.eventAt

def noticePriorityRule (f : TitleTransfer) (s : PriorityNotice.Security) (g : PriorityNotice.GrantedRight) : Branch String :=
  let m := f.conveyance.matter
  let base := PriorityNotice.securedPriorityRule s g m.asOf
  let grant := match f.completion with
    | none => Guard.fact "Vollzug des Grundstückserwerbs für genau diesen Anspruch" .unknown [PriorityNotice.rankSource]
    | some e => Guard.check "Rechtseinräumung bezeichnet denselben Vollzug am selben Zeitpunkt"
        (g.observation.name == e.name && g.observation.atTime == e.atTime)
  finding "conveyance-matching-notice-priority" [PriorityNotice.rankSource, LandRegisterTransactions.agreementSource]
    m.parcel "Die Vormerkung ist für den Rang dieses konkret vollzogenen Grundstückserwerbs maßgeblich."
    (.all [(acquiredTitleRule f).guard, grant,
      .check "Vormerkungsanspruch betrifft Eigentum desselben Grundstücks und Einräumung an denselben Erwerber"
        (s.notice.claim.target == .parcel m.parcel && g.beneficiary == m.other &&
          g.right == f.ownershipPosition && !f.ownershipPosition.isEmpty && s.notice.registry == m.registry),
      base.guard]) base.eventAt

inductive DeedMode where
  | presented | concurrentlyDrawn
  deriving BEq, Repr

structure UnderlyingDeed where
  observation : Occurrence
  conveyance : String
  contract : String
  parcel : String
  mode : DeedMode
  qualifiesAsSection311bDeed : Evidence := .unknown
  deriving Repr

structure ReceiptOfConveyance where
  conveyance : Conveyance
  acceptingAuthority : Evidence := .unknown
  underlyingContract : String
  deedRequiredUnder311b : Evidence := .unknown
  deed : Record UnderlyingDeed := {}
  deriving Repr

def ReceiptOfConveyance.scope (f : ReceiptOfConveyance) : Guard := .all [
  f.conveyance.declarations deedSource,
  .check "Das der Auflassung zugeordnete Grundgeschäft ist bezeichnet" !f.underlyingContract.isEmpty,
  .fact "Der konkrete Vorgang betrifft eine Stelle bei der Entgegennahme der Auflassung"
    f.acceptingAuthority [deedSource],
  .fact "Für das konkrete Grundgeschäft ist eine Urkunde nach § 311b Abs. 1 Satz 1 erforderlich"
    f.deedRequiredUnder311b [deedSource, ContractObligations.landFormSource]]

def ReceiptOfConveyance.matchingDeed (f : ReceiptOfConveyance) : Guard :=
  let d := f.conveyance
  f.deed.guard "Vorgelegte oder gleichzeitig errichtete Urkunde über das Grundgeschäft" [deedSource] fun doc => .all [
    identified doc.observation d.observation.atTime "Urkunde im Entgegennahmevorgang" [deedSource],
    .check "Urkunde betrifft dieselbe Auflassung, das zugeordnete Grundgeschäft und dasselbe Grundstück"
      (doc.conveyance == d.matter.id && doc.contract == f.underlyingContract && doc.parcel == d.matter.parcel),
    .fact "Urkunde erfüllt die Form des zugrunde liegenden Vertrags" doc.qualifiesAsSection311bDeed [deedSource],
    .check "Vorgelegte Urkunde liegt bei Entgegennahme vor oder wird im gleichen Vorgang errichtet"
      (doc.mode == .presented || doc.observation.atTime == d.observation.atTime)]

def deedReceiptRule (f : ReceiptOfConveyance) (compliant : Bool) : Branch String :=
  let guard := if compliant then f.matchingDeed else .deny f.matchingDeed
  finding (if compliant then "conveyance-underlying-deed-shown" else "conveyance-underlying-deed-missing")
    [deedSource, ContractObligations.landFormSource] f.conveyance.matter.id
    (if compliant then "Für die Entgegennahme liegt eine passende Urkunde vor oder wird gleichzeitig errichtet."
      else "Die Entgegennahme entspricht im geprüften Regelfall ohne Urkunde der Sollvorschrift nicht.")
    (.all [f.scope, guard]) (some f.conveyance.observation.atTime)

structure PriorEntry where
  observation : Occurrence
  matter : String
  parcel : String
  registry : String
  affectedPerson : String
  correctAffectedRight : Evidence := .unknown
  deriving Repr

structure PriorRegistrationCheck where
  matter : LandRegisterTransactions.Matter
  proposedEntry : Occurrence
  requiredAfterProceduralExceptions : Evidence := .unknown
  priorRegistration : Record PriorEntry := {}
  deriving Repr

def priorRegistrationRule (f : PriorRegistrationCheck) : Branch String :=
  finding "conveyance-external-prior-registration" [] f.matter.id
    "Für die geplante Eintragung ist die extern als erforderlich bestimmte Voreintragung belegt."
    (.all [f.matter.identified,
      identified f.proposedEntry f.matter.asOf "Verfahrensbezogener Prüfzeitpunkt der vorgesehenen Eintragung" [],
      .fact "Das einschlägige Grundbuchverfahrensrecht verlangt diese Voreintragung nach gesonderter Ausnahmenprüfung"
        f.requiredAfterProceduralExceptions,
      f.priorRegistration.guard "Voreintragung derselben betroffenen Person und Rechtsposition" [] (fun e => .all [
        identified e.observation f.proposedEntry.atTime "Voreintragung" [],
        .check "Voreintragung ist früher und betrifft diese Person, dasselbe Grundstück und Amt"
          (e.observation.atTime < f.proposedEntry.atTime && e.matter == f.matter.id && e.parcel == f.matter.parcel &&
            e.registry == f.matter.registry && e.affectedPerson == f.matter.holder),
        .fact "Die Voreintragung erfasst das tatsächlich betroffene Recht" e.correctAffectedRight])])
    (f.priorRegistration.selected.map (·.observation.atTime))

def priorRegistrationExceptionRule (f : PriorRegistrationCheck) : Branch String :=
  finding "conveyance-external-prior-registration-exception" [] f.matter.id
    "Nach der gesonderten grundbuchverfahrensrechtlichen Beurteilung braucht die betroffene Person hier keine Voreintragung."
    (.all [f.matter.identified,
      identified f.proposedEntry f.matter.asOf "Verfahrensbezogener Prüfzeitpunkt der vorgesehenen Eintragung" [],
      .deny (.fact "Voreintragung ist nach Prüfung der verfahrensrechtlichen Ausnahmen erforderlich"
        f.requiredAfterProceduralExceptions)])

structure RegistryProof where
  observation : Occurrence
  matter : String
  parcel : String
  registry : String
  provenDeclaration : Occurrence
  publicProofLegallySufficient : Evidence := .unknown
  deriving Repr

def registryDeclarationProofRule (f : Conveyance) (plannedEntry : Occurrence) (proof : Record RegistryProof) : Branch String :=
  let m := f.matter
  finding "conveyance-external-registry-declaration-proof" [] m.id
    "Der grundbuchverfahrensrechtlich erforderliche Nachweis gerade dieser erklärten Auflassung ist belegt."
    (.all [(validConveyanceRule f).guard,
      identified plannedEntry m.asOf "Prüfzeitpunkt für die geplante Grundbucheintragung" [],
      proof.guard "GBO-Nachweis der konkreten Auflassung" [] (fun p => .all [
        identified p.observation plannedEntry.atTime "Nachweis dem Grundbuchamt zugeordnet" [],
        identified p.provenDeclaration p.observation.atTime "Durch die Urkunde nachgewiesene Erklärung" [],
        .check "Nachweis betrifft denselben Fall, dieselben Vorgangs- und Zeitdaten sowie Grundstück und Grundbuchamt"
          (p.matter == m.id && p.parcel == m.parcel && p.registry == m.registry &&
            p.provenDeclaration.name == f.observation.name && p.provenDeclaration.atTime == f.observation.atTime),
        .fact "Art und Inhalt des Nachweises genügen nach gesonderter Prüfung den einschlägigen Anforderungen der GBO"
          p.publicProofLegallySufficient])])

inductive AccessoryIntent where
  | included | excluded | doubtAfterInterpretation | unknown | disputed
  deriving Repr

def AccessoryIntent.covers : AccessoryIntent → Evidence
  | .included | .doubtAfterInterpretation => .yes
  | .excluded => .no
  | .unknown => .unknown
  | .disputed => .disputed

structure AccessoryScope where
  item : String
  parcel : String
  transaction : String
  intent : AccessoryIntent := .unknown
  deriving Repr

def AccessoryScope.matchesTransaction (a : AccessoryScope) (m : LandRegisterTransactions.Matter) : Guard :=
  .check "Zubehörstück und Grundstück sind identifiziert und gehören zum bezeichneten Vorgang"
    (!a.item.isEmpty && a.item != m.parcel && a.parcel == m.parcel && a.transaction == m.id)

def AccessoryScope.included (a : AccessoryScope) : Guard :=
  .fact "Die Veräußerung erfasst das Zubehör nach festgestellter Einigung oder ausgelegter Zweifelslage"
    a.intent.covers [includedAccessorySource, doubtSource]

def accessoryDoubtRule (d : Conveyance) (a : AccessoryScope) : Branch String :=
  finding "conveyance-accessory-included-on-doubt" [doubtSource] a.item
    "Im festgestellten Auslegungszweifel ist die Erstreckung auf das Zubehör anzunehmen."
    (.all [d.declarations doubtSource, a.matchesTransaction d.matter,
      .fact "Auch nach Prüfung der konkreten Erklärungen bleibt ein Auslegungszweifel über die Aufnahme des Zubehörs"
        (match a.intent with
          | .doubtAfterInterpretation => .yes | .included | .excluded => .no
          | .unknown => .unknown | .disputed => .disputed) [doubtSource]])

structure AccessoryInventory where
  reference : Occurrence
  accessoryAtReference : Evidence := .unknown
  existsAtReference : Evidence := .unknown
  transferorOwnsAtReference : Evidence := .unknown
  deriving Repr

def ownerAccessoryRule (f : TitleTransfer) (a : AccessoryScope) (inv : AccessoryInventory) : Branch String :=
  let m := f.conveyance.matter
  let timing := match f.completion with
    | none => Guard.fact "Zeitpunkt, in dem das Grundstückseigentum erworben wird" .unknown [includedAccessorySource]
    | some e => Guard.check "Zubehörbestand ist zum konkreten Erwerb des Grundstücks festgestellt"
        (inv.reference.name == e.name && inv.reference.atTime == e.atTime)
  finding "conveyance-owner-accessory-title" [includedAccessorySource] a.item
    s!"{m.other} erwirbt dieses Zubehörstück mit dem Grundstückseigentum."
    (.all [(acquiredTitleRule f).guard, a.matchesTransaction m, a.included,
      identified inv.reference m.asOf "Zubehörbestand zum Bezugspunkt" [includedAccessorySource], timing,
      .fact "Das Stück ist zum Grundstückserwerb Zubehör nach den maßgeblichen Regeln einschließlich §§ 97–98"
        inv.accessoryAtReference [includedAccessorySource],
      .fact "Dieses Zubehörstück ist zum Eigentumserwerb am Grundstück vorhanden"
        inv.existsAtReference [includedAccessorySource],
      .fact "Dieses Zubehörstück gehört vor dem Rechtsübergang dem Veräußerer"
        inv.transferorOwnsAtReference [includedAccessorySource]]) (f.completion.map (·.atTime))

inductive AccessoryDefect where
  | foreignOwnership
  | thirdPartyRight (right holder : String)
  deriving Repr

structure AccessoryReceipt where
  scope : AccessoryScope
  obtainsPossession : Occurrence
  possessionBasedOnThisSale : Evidence := .unknown
  qualifiesAsAccessoryAtReceipt : Evidence := .unknown
  movable : MovablesTitle.Context
  momentOfReceipt : Observation
  defect : AccessoryDefect
  exceptionsToLoss : MovablesTitle.Exceptions935 := {}
  deriving Repr

def AccessoryReceipt.factAt (r : AccessoryReceipt) (position : MovablesTitle.Position)
    (question : MovablesTitle.Question) (label source : String) : Guard :=
  .fact label (MovablesTitle.factAt r.movable r.momentOfReceipt position question) [source]

def AccessoryReceipt.forMatter (r : AccessoryReceipt) (m : LandRegisterTransactions.Matter) : Guard :=
  let source := movableReferenceSource
  .all [r.scope.matchesTransaction m, r.scope.included,
    identified r.obtainsPossession m.asOf "Besitzerlangung am Zubehör" [source],
    .fact "Der Grundstückserwerber erlangt den Besitz gerade aufgrund der das Zubehör erfassenden Veräußerung"
      r.possessionBasedOnThisSale [source],
    .fact "Die Sache ist bei Besitzerlangung Zubehör dieses Grundstücks im rechtlich maßgeblichen Sinne"
      r.qualifiesAsAccessoryAtReceipt [source],
    r.movable.guard, r.movable.object.thing.isKind .movable source,
    r.momentOfReceipt.seen r.movable.asOf "Besitzerlangung für die Prüfung nach §§ 932–936" [source],
    .check "Bewegliche Sache, Veräußerer, Erwerber und beide Zeitbezüge stimmen überein"
      (r.movable.object.thing.id == r.scope.item && r.movable.object.share.isNone &&
        r.movable.seller == m.holder && r.movable.buyer == m.other && r.movable.asOf.tick? == some m.asOf &&
        r.momentOfReceipt.when?.bind Moment.tick? == some r.obtainsPossession.atTime)]

def AccessoryReceipt.scopeGuard (r : AccessoryReceipt) (f : Conveyance) : Guard :=
  .all [(validConveyanceRule f).guard, r.forMatter f.matter]

def AccessoryReceipt.defectGuard (r : AccessoryReceipt) : Guard :=
  match r.defect with
  | .foreignOwnership => .deny (r.factAt .before (.ownership r.movable.seller)
      "Veräußerer ist vor Besitzerlangung Eigentümer des Zubehörstücks" movableReferenceSource)
  | .thirdPartyRight right holder => .all [
      .check "Ein vom Zubehörerwerb berührtes Recht eines bezeichneten Dritten ist konkretisiert"
        (!right.isEmpty && !holder.isEmpty && holder != r.movable.buyer && holder != r.movable.seller),
      r.factAt .before (.rightBurden right holder) "Die Sache ist mit dem konkret bezeichneten Recht des Dritten belastet"
        movableReferenceSource]

def accessoryMovableReferenceRule (f : Conveyance) (r : AccessoryReceipt) : Branch String :=
  finding "conveyance-accessory-movable-protections" [movableReferenceSource] r.scope.item
    "Für das Zubehörstück finden wegen seines festgestellten Eigentums- oder Belastungsmangels die §§ 932–936 Anwendung."
    (.all [r.scopeGuard f, r.defectGuard]) (some r.obtainsPossession.atTime)

def accessoryFaithTimeRule (f : Conveyance) (r : AccessoryReceipt) : Branch String :=
  finding "conveyance-accessory-good-faith-possession-time" [possessionTimeSource, movableReferenceSource]
    r.scope.item "Für den guten Glauben des Erwerbers ist diese Besitzerlangung maßgebend."
    (accessoryMovableReferenceRule f r).guard (some r.obtainsPossession.atTime)

def AccessoryReceipt.goodFaith (r : AccessoryReceipt) : Guard :=
  match r.defect with
  | .foreignOwnership => .deny (MovablesTitle.titleBadFaith r.movable r.momentOfReceipt)
  | .thirdPartyRight right _ => .deny (.any [
      r.factAt .atTime (.rightKnown r.movable.buyer right) "Erwerber kennt das konkrete Drittrecht bei Besitzerlangung"
        MovablesTitle.extinctFaithSource,
      r.factAt .atTime (.rightGrossNegligence r.movable.buyer right)
        "Drittrecht bleibt dem Erwerber bei Besitzerlangung aus grober Fahrlässigkeit unbekannt"
        MovablesTitle.extinctFaithSource])

def accessoryGoodFaithRule (f : Conveyance) (r : AccessoryReceipt) : Branch String :=
  let knowledge := match r.defect with
    | .foreignOwnership => MovablesTitle.knowledgeSource | .thirdPartyRight _ _ => MovablesTitle.extinctFaithSource
  finding "conveyance-accessory-good-faith-gate" [possessionTimeSource, knowledge] r.scope.item
    "Der gute Glaube hinsichtlich des geprüften Mangels ist im Zeitpunkt der Besitzerlangung belegt."
    (.all [(accessoryFaithTimeRule f r).guard, r.goodFaith]) (some r.obtainsPossession.atTime)

def accessoryNoLossBlockRule (f : Conveyance) (r : AccessoryReceipt) : Branch String :=
  finding "conveyance-accessory-abhandenkommen-gate" [movableReferenceSource, MovablesTitle.lossOwnerSource,
      MovablesTitle.lossPossessorSource, MovablesTitle.cashSource, MovablesTitle.auctionSource] r.scope.item
    "Das Abhandenkommen steht im geprüften Zweig der Prüfung des Erwerbs vom Nichteigentümer nicht entgegen."
    (.all [(accessoryMovableReferenceRule f r).guard,
      .check "Geprüft wird Eigentumserwerb von einem Nichteigentümer" (match r.defect with
        | .foreignOwnership => true | .thirdPartyRight _ _ => false),
      MovablesTitle.clear935 r.movable r.momentOfReceipt r.exceptionsToLoss]) (some r.obtainsPossession.atTime)

structure AccessoryAcquisition where
  receipt : AccessoryReceipt
  agreement : MovablesTitle.Act
  agreementContinues : Evidence := .unknown
  path : MovablesTitle.Path
  possession : MovablesTitle.Act
  routeCorrespondsToTheIdentifiedLandDisposition : Evidence := .unknown
  relevantCircumstancesStillApplyAtLaterLandCompletion : Evidence := .unknown
  deriving Repr

def AccessoryAcquisition.basic (f : AccessoryAcquisition) : MovablesTitle.Basic :=
  ⟨f.receipt.movable,f.agreement,f.agreementContinues,f.receipt.exceptionsToLoss⟩

private def AccessoryAcquisition.sameReceipt (f : AccessoryAcquisition) (a : MovablesTitle.Act) : Guard :=
  .all [a.guard f.receipt.movable f.possession.first f.possession.second
      "Für diesen Erwerbsweg maßgeblicher Besitzvorgang" [accessoryConsequencesSource],
    match f.receipt.momentOfReceipt.when?, a.event.when? with
    | some time,some other => .check "Erwerbsweg betrifft den tatsächlich geprüften Besitzzeitpunkt"
        (time.noLaterThan other && other.noLaterThan time)
    | _,_ => .fact "Zeitpunkt des für den Erwerbsweg maßgeblichen Besitzvorgangs" .unknown [accessoryConsequencesSource]]

private def AccessoryAcquisition.routeReceipt (f : AccessoryAcquisition) : Guard :=
  let src := accessoryConsequencesSource
  let later (a : Option MovablesTitle.Act) := a.elim
    (.fact "Ein etwaiger späterer Besitzerwerb für diesen konkreten Erwerbsweg" .unknown [src]) f.sameReceipt
  match f.path with
  | .delivery a => f.sameReceipt a
  | .existingPossession =>
    match f.receipt.momentOfReceipt.when?, f.agreement.event.when? with
    | some possession,some agreement =>
      .check "Der aus der Veräußerung hergeleitete Besitz liegt bei der entsprechenden Einigung bereits vor"
        (possession.noLaterThan agreement)
    | _,_ => .fact "Zeitbezug des vorher erlangten Besitzes zur entsprechenden Einigung" .unknown [src]
  | .constitutum a => .any [f.sameReceipt a.arrangement,later a.laterDelivery]
  | .assignment a => .any [
    .all [f.sameReceipt a.assigned,
      .fact "Die Abtretung verschafft im beurteilten Zweig den mittelbaren Besitz des Veräußerers"
        (MovablesTitle.factAt f.receipt.movable a.assigned.event .before (.indirectPossession f.receipt.movable.seller))
        [MovablesTitle.faithAssignmentIndirectSource]],later a.possFromThird]
  | .ship _ => .check "Die geprüfte Besitzverschaffung am Schiff betrifft den Veräußerer"
      (f.possession.first == f.receipt.movable.seller)
  | .shipWithPossession _ a => f.sameReceipt a.act

def AccessoryAcquisition.applies (f : AccessoryAcquisition) : Guard :=
  let src := accessoryConsequencesSource
  .all [f.receipt.defectGuard,
    f.sameReceipt f.possession, f.routeReceipt,
    .check "Besitzverschaffende Person und Erwerber gehören zum konkreten Besitzvorgang"
      (!f.possession.first.isEmpty && f.possession.second == f.receipt.movable.buyer),
    .fact "Der bezeichnete Weg nach §§ 932–936 wird auf den konkret erfassten Zubehörvorgang angewandt"
      f.routeCorrespondsToTheIdentifiedLandDisposition [src]]

private def AccessoryAcquisition.lossAlongAcquisition (f : AccessoryAcquisition)
    (title : MovablesTitle.Acquisition) : Guard :=
  if title.mode == .byOwner then .top
  else
    let r := f.receipt
    let atReceipt := MovablesTitle.loss935 r.movable r.momentOfReceipt
    let atAcquisition := MovablesTitle.loss935 r.movable title.event
    let exceptions := if title.route == .ship then
      {r.exceptionsToLoss with instrument := .ordinary}
      else r.exceptionsToLoss
    let disputedLoss := atReceipt.gaps.any (·.evidence == .disputed) ||
      (atReceipt.established && atAcquisition.established false)
    if disputedLoss then .any [exceptions.guard,
      .fact "Das Abhandenkommen in derselben Besitzstrecke ist widersprüchlich belegt" .disputed
        [MovablesTitle.lossOwnerSource,MovablesTitle.lossPossessorSource]]
    else if atReceipt.established then exceptions.guard
    else .top

def AccessoryAcquisition.candidates (f : AccessoryAcquisition) (landScope : Guard) :
    List (Branch MovablesTitle.Acquisition) :=
  (MovablesTitle.acquisitions f.basic f.path).map fun candidate =>
    let assessed := MovablesTitle.withGoodFaithAt f.basic candidate f.receipt.momentOfReceipt
    let scope := match f.receipt.defect with
      | .foreignOwnership => Guard.check "Für die festgestellte fehlende Eigentümerstellung wird der gutgläubige Weg geprüft"
          (candidate.outcome.mode == .goodFaith)
      | .thirdPartyRight .. => .top
    {assessed with guard := .all [landScope,f.applies,scope,assessed.guard,
      f.lossAlongAcquisition candidate.outcome]}

def AccessoryAcquisition.effectTime (f : AccessoryAcquisition) (landCompletion : Option Occurrence)
    (event : Observation) : Option Tick := do
  let land ← landCompletion
  let eventTime ← event.when?.bind Moment.tick?
  some (max land.atTime (max f.receipt.obtainsPossession.atTime eventTime))

def AccessoryAcquisition.effectGuard (f : AccessoryAcquisition) (landCompletion : Option Occurrence)
    (event : Observation) : Guard :=
  match landCompletion,event.when?.bind Moment.tick? with
  | some land,some movement =>
    let possession := f.receipt.obtainsPossession
    if land.established == .yes && possession.established == .yes &&
        !land.name.isEmpty && land.name == possession.name && land.atTime != possession.atTime then
      .fact "Grundstücksvollzug und Besitzerlangung sind unter derselben tatsächlichen Kennung widersprüchlich datiert"
        .disputed [accessoryConsequencesSource]
    else if max possession.atTime movement < land.atTime then
      .fact "Zubehörzuordnung, Beteiligtenrolle und tatsächlich maßgebliche Umstände gelten auch beim späteren Grundstücksvollzug"
        f.relevantCircumstancesStillApplyAtLaterLandCompletion [accessoryConsequencesSource]
    else .top
  | _,_ => .fact "Maßgebliche Zeitpunkte der Grundstücks- und Zubehörwirkung sind konkret belegt"
      .unknown [accessoryConsequencesSource]

def AccessoryAcquisition.rightEffects (f : AccessoryAcquisition) (landScope : Guard)
    (right holder : String) (covered : Evidence) : List (Branch MovablesTitle.RightEffect) :=
  let matchRight := match f.receipt.defect with
    | .foreignOwnership => Guard.fact "Rechtsbelastung ist für dieses Zubehörstück gesondert zu belegen"
        .unknown [accessoryConsequencesSource]
    | .thirdPartyRight id owner => .check "Recht und Rechtsinhaber sind der Zubehörbesitzakte genau zugeordnet"
        (id == right && owner == holder)
  let burden : MovablesTitle.ThirdPartyRight :=
    ⟨right,holder,f.receipt.movable.object.key,covered,some f.possession⟩
  (f.candidates landScope).flatMap fun title =>
    MovablesTitle.thirdPartyEffectsAt f.receipt.movable burden
      {title with guard := .all [matchRight,title.guard]} (some f.receipt.momentOfReceipt)

def accessoryAcquisitionRules (t : TitleTransfer) (f : AccessoryAcquisition) : List (Branch String) :=
  let scope := Guard.all [(acquiredTitleRule t).guard,f.receipt.scopeGuard t.conveyance]
  (f.candidates scope).map fun title =>
    finding ("conveyance-accessory-" ++ title.id)
      (accessoryConsequencesSource :: possessionTimeSource :: title.sources) f.receipt.scope.item
      s!"{title.outcome.buyer} erwirbt das konkret bezeichnete Zubehörstück in diesem Erwerbszweig."
      (.all [title.guard,f.effectGuard t.completion title.outcome.event])
      (f.effectTime t.completion title.outcome.event)

def accessoryRightRules (t : TitleTransfer) (f : AccessoryAcquisition) (right holder : String)
    (covered : Evidence) : List (Branch String) :=
  let scope := Guard.all [(acquiredTitleRule t).guard,f.receipt.scopeGuard t.conveyance]
  (f.rightEffects scope right holder covered).map fun assessment =>
    let consequence := match assessment.outcome.status with
      | .extinct => s!"Das bezeichnete Drittrecht {right} am Zubehörstück erlischt."
      | .protectedByThirdPossession => s!"Das Recht {right} des dritten Besitzers bleibt am Zubehörstück bestehen."
      | .protectedByKnowledge => s!"Das Drittrecht {right} bleibt wegen Kenntnis oder grober Fahrlässigkeit bestehen."
      | .protectedByPriorPossessionOrigin => s!"Das Drittrecht {right} bleibt wegen der Herkunft des Vorbesitzes bestehen."
      | .stillRequiresPossession => s!"Für das Erlöschen des Drittrechts {right} bleibt ein entsprechender Besitzerwerb erforderlich."
    finding ("conveyance-accessory-" ++ assessment.id)
      (accessoryConsequencesSource :: possessionTimeSource :: assessment.sources) right consequence
      (.all [assessment.guard,f.effectGuard t.completion assessment.outcome.event])
      (f.effectTime t.completion assessment.outcome.event)

/-- Rechtskalender und Berücksichtigung von Hemmung, Unterbrechung und Zurechnung werden
    für die zutreffend bezeichnete Dreißigjahresfrist mitgegeben. -/
structure ThirtyYearPeriod where
  parcel : String
  subject : String
  began : Tick
  threshold : Option Tick := none
  legallyDeterminedWithAdjustments : Evidence := .unknown
  conditionMaintainedToReview : Evidence := .unknown
  deriving Repr

def ThirtyYearPeriod.atReview (p : ThirtyYearPeriod) (parcel subject : String) (review : Tick)
    (label source : String) : Guard := .all [
  .check "Fristnachweis ist demselben Grundstück und der richtigen Person zugeordnet"
    (p.parcel == parcel && p.subject == subject),
  .fact (label ++ " nach den einschlägigen Zeitregeln bestimmt") p.legallyDeterminedWithAdjustments [source],
  .fact (label ++ " mit rechtlich maßgeblichem Verlauf bis zum Prüfzeitpunkt belegt")
    p.conditionMaintainedToReview [source],
  match p.threshold with
  | none => .fact (label ++ " erreicht die belegte Zeitgrenze") .unknown [source]
  | some t => .check s!"{label} beginnt bei t={p.began} und erreicht die Dreißigjahresschwelle t={t} bis t={review}"
      (p.began < t && t ≤ review)]

structure OwnerExclusionOrder where
  issuance : Occurrence
  file : String
  matter : String
  parcel : String
  applicant : String
  excludedOwner : String
  issuedUnderThisProcedure : Evidence := .unknown
  finality : Record Occurrence := {}
  deriving Repr

inductive ThirdEntryKind where
  | ownership | objectionForOwnership
  deriving BEq, Repr

def ThirdEntryKind.source : ThirdEntryKind → String
  | .ownership => thirdOwnerSource | .objectionForOwnership => thirdObjectionSource

structure ThirdEntry where
  observation : Occurrence
  kind : ThirdEntryKind
  parcel : String
  registry : String
  third : String
  verifiedInThatCapacity : Evidence := .unknown
  deriving Repr

structure ThirdPartyEffect where
  person : String
  otherwiseEffectiveAgainst : Evidence := .unknown
  deriving Repr

structure OwnerExclusion where
  matter : LandRegisterTransactions.Matter
  statutoryReview : Occurrence
  possession : ThirtyYearPeriod
  registeredOwnerAtReview : Evidence := .unknown
  ownerDeceased : Evidence := .unknown
  ownerMissingInLaw : Evidence := .unknown
  timeSinceOwnerConsentEntry : Option ThirtyYearPeriod := none
  proceduralPrerequisites : Evidence := .unknown
  order : Record OwnerExclusionOrder := {}
  entry : Record OwnershipEntry := {}
  interveningEntries : List ThirdEntry := []
  thirdEntriesComplete : Evidence := .unknown
  thirdPartyEffect : Option ThirdPartyEffect := none
  deriving Repr

def OwnerExclusion.scope (f : OwnerExclusion) : Guard := .all [f.matter.identified,
  .check "Bisheriger Eigentümer und aus dem Eigenbesitz Berechtigter sind verschieden" (f.matter.holder != f.matter.other),
  identified f.statutoryReview f.matter.asOf "Materieller Prüfzeitpunkt des Aufgebots" [exclusionOptionSource]]

def OwnerExclusion.registered (f : OwnerExclusion) : Guard :=
  .fact "Der bisherige Eigentümer ist im maßgeblichen Zeitpunkt als Eigentümer eingetragen"
    f.registeredOwnerAtReview [registeredOwnerSource]

def OwnerExclusion.additional (f : OwnerExclusion) : Guard := .all [f.registered,
  .any [.fact "Der eingetragene Eigentümer ist verstorben" f.ownerDeceased [registeredOwnerSource],
    .fact "Der eingetragene Eigentümer ist im rechtlich maßgeblichen Sinne verschollen"
      f.ownerMissingInLaw [registeredOwnerSource]],
  match f.timeSinceOwnerConsentEntry with
  | none => .fact "30 Jahre ohne eine der Zustimmung des Eigentümers bedürftige Eintragung" .unknown [registeredOwnerSource]
  | some p => p.atReview f.matter.parcel f.matter.holder f.statutoryReview.atTime
      "Zeit ohne eine der Zustimmung des Eigentümers bedürftige Eintragung" registeredOwnerSource]

def possessionCalculationRule (f : OwnerExclusion) : Branch String :=
  finding "conveyance-exclusion-possession-calculation" [possessionCalculationSource] f.matter.parcel
    "Die Besitzzeit des Aufgebots ist wie die Frist der Ersitzung beweglicher Sachen zu berechnen."
    f.scope

def registeredOwnerExclusionRule (f : OwnerExclusion) : Branch String :=
  finding "conveyance-exclusion-registered-owner-extra-requirements" [registeredOwnerSource] f.matter.parcel
    "Die besonderen Zulässigkeitsvoraussetzungen bei eingetragenem Eigentümer sind belegt."
    (.all [f.scope, f.additional])

def ownerExclusionOptionRule (f : OwnerExclusion) : Branch String :=
  finding "conveyance-owner-exclusion-option" [exclusionOptionSource, possessionCalculationSource, registeredOwnerSource]
    f.matter.parcel "Die geprüften Voraussetzungen ermöglichen das Aufgebotsverfahren zur Eigentümerausschließung."
    (.all [f.scope,
      f.possession.atReview f.matter.parcel f.matter.other f.statutoryReview.atTime
        "Eigenbesitz des Antragstellers" exclusionOptionSource,
      .any [.deny f.registered, f.additional],
      .fact "Die sonstigen verfahrensrechtlichen Voraussetzungen des konkreten Aufgebots nach FamFG sind belegt"
        f.proceduralPrerequisites [exclusionOptionSource]]) (some f.statutoryReview.atTime)

def OwnerExclusion.issuance (f : OwnerExclusion) (o : OwnerExclusionOrder) : Guard := .all [
  identified o.issuance f.matter.asOf "Erlass des bezeichneten Ausschließungsbeschlusses" [exclusionAcquisitionSource],
  .check "Beschluss betrifft dasselbe Grundstück, denselben Antragsteller und den bezeichneten Eigentümer"
    (o.matter == f.matter.id && o.parcel == f.matter.parcel && o.applicant == f.matter.other &&
      o.excludedOwner == f.matter.holder && !o.file.isEmpty && f.statutoryReview.atTime ≤ o.issuance.atTime),
  .fact "Beschluss ist in diesem Verfahren zur Ausschließung des bezeichneten Eigentümers erlassen"
    o.issuedUnderThisProcedure [exclusionAcquisitionSource]]

def OwnerExclusion.protectedThird (f : OwnerExclusion) (o : OwnerExclusionOrder) (person : String)
    (kind : ThirdEntryKind) : Guard :=
  let source := kind.source
  let candidates := f.interveningEntries.filter (·.kind == kind)
  let further := Guard.fact "Weitere einschlägige Drittposition aus dem Grundbuch vor Beschlusserlass"
    (absentEvidence f.thirdEntriesComplete) [source]
  .any (further :: candidates.map fun e => .all [
    identified e.observation f.matter.asOf "Drittposition ins Grundbuch eingetragen" [source],
    .check "Dritte Person, betroffenes Grundstück und zuständiges Amt stimmen überein"
      (person == e.third && person != f.matter.holder && person != f.matter.other && !person.isEmpty &&
        e.parcel == f.matter.parcel && e.registry == f.matter.registry),
    .check "Eintragung dieser Drittposition liegt strikt vor Erlass des Ausschließungsbeschlusses"
      (e.observation.atTime < o.issuance.atTime),
    .fact "Die Eintragung ist Eigentum oder der Widerspruch wegen des Eigentums gerade dieser Person"
      e.verifiedInThatCapacity [source]])

def thirdProtectedFromExclusionRule (f : OwnerExclusion) (person : String) (kind : ThirdEntryKind) : Branch String :=
  let source := kind.source
  finding (if kind == .ownership then "conveyance-exclusion-third-owner" else "conveyance-exclusion-third-objection")
    [source] f.matter.parcel s!"Der Ausschließungsbeschluss wirkt gegenüber der bezeichneten Person {person} nicht."
    (.all [f.scope, f.order.guard "Maßgeblicher Ausschließungsbeschluss" [source] (fun o =>
      .all [f.issuance o, f.protectedThird o person kind])]) (f.order.selected.map (·.issuance.atTime))

def orderRegistrationRule (f : OwnerExclusion) (opponent : String) : Branch String :=
  let m := f.matter
  let source := exclusionAcquisitionSource
  let registered := f.entry.guard "Eintragung des Antragstellers als Eigentümer" [source] fun e => .all [
    e.matchesTransfer m source,
    f.order.guard "Geeigneter Ausschließungsbeschluss vor Eigentumseintragung" [source] (fun o => .all [
      f.issuance o,
      o.finality.guard "Rechtskraft des passenden Ausschließungsbeschlusses" [source] (fun j => .all [
        identified j e.entry.observation.atTime "Rechtskraft des Ausschließungsbeschlusses eingetreten" [source],
        .check "Rechtskraft bezieht sich auf diesen Beschluss und liegt zwischen Erlass und Eigentumseintragung"
          (j.name == o.file && o.issuance.atTime ≤ j.atTime)]),
      if opponent == m.holder then .top else
        .all [.check "Eine konkrete Drittperson für die Wirkungsfrage ist benannt"
                (!opponent.isEmpty && opponent != m.other),
          .deny (f.protectedThird o opponent .ownership),
          .deny (f.protectedThird o opponent .objectionForOwnership),
          match f.thirdPartyEffect with
          | none => .fact ("Sonstige Rechtslage mit Wirkung gegenüber " ++ opponent) .unknown [source]
          | some x => .all [.check "Weitere Rechtswirkung ist gegenüber derselben Person untersucht"
                (x.person == opponent),
              .fact "Die sonstigen materiellrechtlichen Voraussetzungen des Eigentumserwerbs im Verhältnis zu dieser Person sind festgestellt"
                x.otherwiseEffectiveAgainst [source]]]])]
  finding "conveyance-exclusion-title-at-registration" [source] m.parcel
    s!"{m.other} erlangt aus dem Ausschließungsbeschluss gegenüber {opponent} das Eigentum durch Eintragung."
    (.all [(ownerExclusionOptionRule f).guard, registered]) (f.entry.selected.map (·.entry.observation.atTime))

structure LandWaiver where
  observation : Occurrence
  matter : String
  parcel : String
  declarant : String
  recipient : String
  ownershipAtDeclaration : Evidence := .unknown
  legallyEffectiveDeclaration : Evidence := .unknown
  deriving Repr

structure LandAbandonment where
  matter : LandRegisterTransactions.Matter
  waiver : Record LandWaiver := {}
  registration : Record LandRegisterTransactions.RegisterRecord := {}
  entitledAtRegistration : Evidence := .unknown
  deriving Repr

def LandAbandonment.scope (f : LandAbandonment) : Guard :=
  let m := f.matter
  .all [.check "Einseitiger Verzichtsvorgang, Grundstück, betroffener Eigentümer und Amt sind bestimmt"
    (!m.id.isEmpty && !m.parcel.isEmpty && !m.holder.isEmpty && !m.registry.isEmpty),
    .fact "Bezeichnetes Grundbuchamt ist für das Grundstück zuständig" m.registryCompetent [abandonmentSource]]

def abandonmentRule (f : LandAbandonment) : Branch String :=
  let m := f.matter
  let source := abandonmentSource
  let entered := f.registration.guard "Eintragung des Verzichts auf Grundstückseigentum" [source] fun e => .all [
    identified e.observation m.asOf "Bestimmte Eintragung des Verzichts" [source],
    e.guard m .entry m.asOf source,
    .fact "Die Befugnis zur Aufgabe ist bei Eintragung für die erklärende Person festgestellt" f.entitledAtRegistration [source],
    f.waiver.guard "Verzichtserklärung gegenüber zuständigem Grundbuchamt" [source] (fun w => .all [
      identified w.observation e.observation.atTime "Eigentumsverzicht gegenüber dem Grundbuchamt erklärt" [source],
      .check "Verzichterklärung betrifft den Eigentümer, dasselbe Grundstück und genau dieses Grundbuchamt"
        (w.matter == m.id && w.parcel == m.parcel && w.declarant == m.holder && w.recipient == m.registry),
      .fact "Erklärende Person ist vor dem Verzicht Eigentümer des Grundstücks" w.ownershipAtDeclaration [source],
      .fact "Der bezeichnete Verzicht ist im Übrigen wirksam erklärt" w.legallyEffectiveDeclaration [source]])]
  finding "conveyance-land-ownership-abandoned" [source] m.parcel
    s!"{m.holder} hat das Grundstückseigentum durch Erklärung und Eintragung des Verzichts aufgegeben."
    (.all [f.scope, entered]) (f.registration.selected.map (·.observation.atTime))

structure Landesfiskus where
  parcel : String
  land : String
  fiscus : String
  locationInThatLand : Evidence := .unknown
  exactFiscusOfLand : Evidence := .unknown
  deriving Repr

structure StateAppropriation where
  abandonment : LandAbandonment
  jurisdiction : Landesfiskus
  appropriationMatter : LandRegisterTransactions.Matter
  groundStillAvailableAtReview : Evidence := .unknown
  groundAvailableAtStateEntry : Evidence := .unknown
  ownershipRegistration : Record OwnershipEntry := {}
  deriving Repr

def StateAppropriation.beneficiary (f : StateAppropriation) : Guard :=
  let w := f.abandonment.matter
  let m := f.appropriationMatter
  let u := f.jurisdiction
  .all [m.identified,
    .check "Aneignungsakten bezeichnen dasselbe Grundstück, zuständige Amt, Land und den örtlichen Landesfiskus"
      (m.parcel == w.parcel && u.parcel == w.parcel && m.registry == w.registry &&
        !u.land.isEmpty && u.fiscus == m.other && w.asOf == m.asOf && w.id != m.id),
    .fact "Das Grundstück liegt im bezeichneten Land" u.locationInThatLand [statePowerSource],
    .fact "Die aneignende Person handelt als der Fiskus gerade dieses Landes" u.exactFiscusOfLand [statePowerSource]]

def fiscusPowerRule (f : StateAppropriation) : Branch String :=
  let m := f.appropriationMatter
  finding "conveyance-local-fiscus-appropriation-power" [statePowerSource] m.parcel
    s!"{m.other} hat als Fiskus des belegenen Landes das Aneignungsrecht am aufgegebenen Grundstück."
    (.all [(abandonmentRule f.abandonment).guard, f.beneficiary,
      .fact "Das Grundstück ist im Bewertungszeitpunkt ein verfügbares aufgegebenes Grundstück"
        f.groundStillAvailableAtReview [statePowerSource]])
    (f.abandonment.registration.selected.map (·.observation.atTime))

def fiscusTitleRule (f : StateAppropriation) : Branch String :=
  let m := f.appropriationMatter
  let source := stateTitleSource
  let acquisition := f.ownershipRegistration.guard "Landesfiskus als Eigentümer eingetragen" [source] fun e => .all [
    e.matchesTransfer m source,
    f.abandonment.registration.guard "Vor der Aneignung erfolgte Eintragung des Verzichts" [source] (fun w =>
      .check "Eintragung des Verzichts liegt vor der Eigentumseintragung des Landesfiskus"
        (w.matter == f.abandonment.matter.id && w.observation.atTime < e.entry.observation.atTime)),
    .fact "Grundstück stand bei der Eintragung zur Aneignung durch den bezeichneten Landesfiskus offen"
      f.groundAvailableAtStateEntry [source]]
  finding "conveyance-fiscus-title-through-registration" [source, statePowerSource] m.parcel
    s!"{m.other} hat das Grundstückseigentum durch seine Eintragung als Eigentümer erworben."
    (.all [(abandonmentRule f.abandonment).guard, f.beneficiary, acquisition])
    (f.ownershipRegistration.selected.map (·.entry.observation.atTime))

private def happened (name : String) (time : Tick) : Occurrence := ⟨name, time, .yes⟩
private def closed (item : α) : Record α := ⟨some item, .yes⟩
private def absent : Record α := { closed := .yes }
private def isOpen (b : Branch String) : Bool := !b.supported && !(b.guard.established false)

private def matter : LandRegisterTransactions.Matter := ⟨"Rechtsvorgang P", "Grundstück P", "V", "E", "G", .yes, 40⟩

private def audience : Appearance := ⟨.notary "Notarin N" .yes, .personal "V", .represented "E" "R" .yes, .yes⟩

private def conveyance : Conveyance := ⟨matter, happened "Auflassung P" 10, .yes, .appearance audience,
  .unconditional, .yes⟩

private def deedAt (kind : InstrumentKind) : Instrument := {
  kind
  document := "Gerichtsakte J"
  contentRecorded := happened "Erklärungen im Dokument J" 7
  legallyRecognizedAsThisInstrument := .yes
  exactDeclarationsRecorded := .yes
  finalConfirmation := closed (happened "Gerichtsakte J" 9)
}

private def buyerEntry : OwnershipEntry := ⟨⟨happened "Eintragung E/P" 19, matter.id, matter.registry, .entry, .yes⟩,
  matter.parcel, matter.other⟩

private def notarization : LandRegisterTransactions.AgreementForm := {
  observation := happened "Dingliche Einigung beurkundet" 10
  matter := matter.id
  mode := .notarized
  legalFormVerified := .yes
}

private def transfer : TitleTransfer := ⟨conveyance, "Eigentum an Grundstück P", .yes, .no, .yes,
  closed buyerEntry, [notarization], .yes⟩

private def pendingTransfer : TitleTransfer := { transfer with entry := absent }

private def application : LandRegisterTransactions.RegisterApplication :=
  ⟨happened "Eintragungsantrag" 12, matter.id, matter.registry, .entry, .yes⟩

private def restriction : LandRegisterTransactions.RestrictionEvent :=
  ⟨happened "Verfügungsbeschränkung" 15, matter.id, matter.holder, .yes⟩

private def restrictedLater : LaterRestriction := ⟨closed application, closed restriction, .no⟩
private def simultaneousApplication : LandRegisterTransactions.RegisterApplication :=
  { application with observation := happened "Antrag am Beschränkungstermin" 15 }

private def documentReceipt : ReceiptOfConveyance := ⟨conveyance, .yes, "Kaufvertrag P", .yes,
  closed ⟨happened "Kaufvertragsurkunde" 9, matter.id, "Kaufvertrag P", matter.parcel, .presented, .yes⟩⟩

private def concurrentlyDrawn : ReceiptOfConveyance := {
  documentReceipt with
  deed := closed ⟨happened "Kaufvertragsurkunde" 10, matter.id, "Kaufvertrag P", matter.parcel, .concurrentlyDrawn, .yes⟩
}

private def plannedEntry := happened "Prüfung des vorgesehenen Eintrags" 18
private def priorEntry : PriorEntry := ⟨happened "Eintragung V/P" 3, matter.id, matter.parcel, matter.registry, matter.holder, .yes⟩
private def priorCheck : PriorRegistrationCheck := ⟨matter, plannedEntry, .yes, closed priorEntry⟩
private def exactProof : RegistryProof := ⟨happened "Öffentlicher Nachweis" 13,
  matter.id, matter.parcel, matter.registry, conveyance.observation, .yes⟩

private def claim : PriorityNotice.Claim := ⟨"Anspruch auf Eigentum P", matter.other, matter.holder,
  .parcel matter.parcel, transfer.ownershipPosition, .grant, .existing, .yes, .yes⟩

private def notice : PriorityNotice.Notice := {
  id := "Vormerkung P"
  claim
  affectedHolderAtEntry := matter.holder
  registry := matter.registry
  registryCompetent := .yes
  entry := closed ⟨happened "Vormerkung eingetragen" 5, "Vormerkung P", claim.id,
    matter.registry, claim.target, matter.other, .yes⟩
  order := absent
  authorization := closed ⟨happened "Bewilligung abgegeben" 4, "Vormerkung P", claim.id,
    matter.holder, claim.target, "Bewilligung P", .yes⟩
}

private def security : PriorityNotice.Security := ⟨notice, .original matter.other, .yes, absent⟩
private def granted : PriorityNotice.GrantedRight := ⟨buyerEntry.entry.observation, claim.id,
  transfer.ownershipPosition, matter.other, .yes⟩

private def accessory : AccessoryScope := ⟨"Landmaschine M", matter.parcel, matter.id, .included⟩
private def inventory : AccessoryInventory := ⟨buyerEntry.entry.observation, .yes, .yes, .yes⟩
private def moment (seconds : Fin 86400) : Moment := ⟨Std.Time.PlainDate.ofYearMonthDayClip 1970 1 1, seconds⟩
private def item : MovablesTitle.Object := ⟨⟨accessory.item, .movable⟩, none⟩

private def receiptContext : MovablesTitle.Context := {
  id := "Bewegliches Zubehör M"
  object := item
  seller := matter.holder
  buyer := matter.other
  asOf := moment 40
  applicability := .yes
  facts := [⟨item.key, moment 25, .before, .ownership matter.holder, .no⟩,
    ⟨item.key, moment 19, .atTime, .titleDefectKnown matter.other matter.holder, .yes⟩,
    ⟨item.key, moment 25, .atTime, .titleDefectKnown matter.other matter.holder, .no⟩,
    ⟨item.key, moment 25, .atTime, .titleDefectGrossNegligence matter.other matter.holder, .no⟩,
    ⟨item.key, moment 25, .before, .lossFromOwner, .no⟩,
    ⟨item.key, moment 25, .before, .ownerWasOnlyIndirectPossessor, .no⟩]
}

private def receipt : AccessoryReceipt := ⟨accessory, happened "Zubehörbesitz erlangt" 25, .yes, .yes,
  receiptContext, .occurred (moment 25), .foreignOwnership, ⟨.ordinary, .none⟩⟩

private def receiptWithRight : AccessoryReceipt := {
  receipt with
  defect := .thirdPartyRight "Pfandrecht D" "D"
  movable := { receiptContext with facts := [⟨item.key, moment 25, .before, .rightBurden "Pfandrecht D" "D", .yes⟩,
    ⟨item.key, moment 25, .atTime, .rightKnown matter.other "Pfandrecht D", .yes⟩,
    ⟨item.key, moment 25, .atTime, .rightGrossNegligence matter.other "Pfandrecht D", .no⟩] }
}

private def accessoryAct (first second : String) (atTime : Fin 86400) : MovablesTitle.Act :=
  ⟨item.key,first,second,.occurred (moment atTime),.yes⟩

private def accessoryFact (atTime : Fin 86400) (position : MovablesTitle.Position)
    (question : MovablesTitle.Question) (value : Evidence) : MovablesTitle.Fact :=
  ⟨item.key,moment atTime,position,question,value⟩

private def possessionAct := accessoryAct matter.holder matter.other 25
private def deliveredAccessory : AccessoryAcquisition :=
  ⟨receipt,accessoryAct matter.holder matter.other 19,.yes,.delivery possessionAct,possessionAct,.yes,.unknown⟩

private def observedFact (p : AccessoryAcquisition) (value : MovablesTitle.Fact) : AccessoryAcquisition :=
  let facts := p.receipt.movable.facts.filter fun old =>
    old.object != value.object || old.position != value.position || old.question != value.question ||
      !(old.time.noLaterThan value.time && value.time.noLaterThan old.time)
  {p with receipt.movable.facts := value :: facts}

private def stolenAccessory :=
  observedFact deliveredAccessory (accessoryFact 25 .before .lossFromOwner .yes)

private def earlierPossessionAccessory : AccessoryAcquisition :=
  let agreed := accessoryAct matter.holder matter.other 30
  let facts := [accessoryFact 30 .before (.ownership matter.holder) .no,
    accessoryFact 30 .before (.directPossession matter.other) .yes,
    accessoryFact 30 .before (.possessionFrom matter.other matter.holder) .yes,
    accessoryFact 30 .atTime (.titleDefectKnown matter.other matter.holder) .yes,
    accessoryFact 30 .before .lossFromOwner .no,accessoryFact 30 .before .ownerWasOnlyIndirectPossessor .no]
  {deliveredAccessory with
    agreement := agreed
    path := .existingPossession
    receipt.movable.facts := receiptContext.facts ++ facts}

private def contradictoryLoss :=
  observedFact earlierPossessionAccessory (accessoryFact 25 .before .lossFromOwner .yes)

private def landReceiptAlias : TitleTransfer :=
  let entry := {buyerEntry with entry.observation := happened receipt.obtainsPossession.name 19}
  {transfer with entry := closed entry}

private def documentedMediationAccessory : AccessoryAcquisition :=
  let arrangement := accessoryAct matter.holder matter.other 22
  let facts := [accessoryFact 22 .before (.ownership matter.holder) .no,
    accessoryFact 22 .before (.directPossession matter.holder) .yes]
  {deliveredAccessory with
    path := .constitutum ⟨arrangement,.yes,some possessionAct⟩
    receipt.movable.facts := receiptContext.facts ++ facts}

private def acquisitionFromThird : AccessoryAcquisition :=
  let delivery := accessoryAct "D" matter.other 25
  let assigned := accessoryAct matter.holder matter.other 22
  let facts := [accessoryFact 22 .before (.ownership matter.holder) .no,
    accessoryFact 22 .before (.indirectPossession matter.holder) .no,
    accessoryFact 22 .before (.directPossession "D") .yes]
  {deliveredAccessory with
    path := .assignment ⟨assigned,"D",some delivery⟩
    possession := delivery
    receipt.movable.facts := receiptContext.facts ++ facts}

private def acquisitionByAssignedPossession : AccessoryAcquisition :=
  let facts := [accessoryFact 25 .before (.indirectPossession matter.holder) .yes,
    accessoryFact 25 .before (.directPossession "D") .yes]
  {deliveredAccessory with
    path := .assignment ⟨possessionAct,"D",none⟩
    receipt.movable.facts := receiptContext.facts ++ facts}

private def harborAccessory : AccessoryAcquisition :=
  let fitting := "Seegängiges Arbeitsboot des Hafenbetriebs"
  let object : MovablesTitle.Object := ⟨⟨fitting,.movable⟩,none⟩
  let facts := accessoryFact 19 .before (.ownership matter.holder) .no :: receiptContext.facts
  let agreement : MovablesTitle.Act := {deliveredAccessory.agreement with object := object.key}
  let possession : MovablesTitle.Act := {possessionAct with object := object.key}
  {deliveredAccessory with
    agreement := agreement
    path := .shipWithPossession ⟨.yes,.yes,.yes⟩ ⟨possession,.wholeShip,.yes⟩
    possession := possession
    receipt.scope.item := fitting
    receipt.movable.object := object
    receipt.movable.facts := facts.map (fun f => {f with object := object.key})}

private def accessoryWithUnknownRight : AccessoryAcquisition :=
  let facts := [accessoryFact 25 .before (.ownership matter.holder) .yes,
    accessoryFact 25 .before (.rightBurden "Pfandrecht D" "D") .yes,
    accessoryFact 19 .atTime (.rightKnown matter.other "Pfandrecht D") .yes,
    accessoryFact 25 .atTime (.rightKnown matter.other "Pfandrecht D") .no,
    accessoryFact 25 .atTime (.rightGrossNegligence matter.other "Pfandrecht D") .no]
  {deliveredAccessory with receipt := {receiptWithRight with movable.facts := facts}}

private def accessoryWithThirdPossessorRight : AccessoryAcquisition :=
  let possession := accessoryAct "D" matter.other 25
  let facts := [accessoryFact 22 .before (.ownership matter.holder) .yes,
    accessoryFact 22 .before (.directPossession "D") .yes,
    accessoryFact 22 .before (.indirectPossession matter.holder) .no,
    accessoryFact 22 .before (.rightBurden "Pfandrecht D" "D") .yes] ++
    accessoryWithUnknownRight.receipt.movable.facts
  {accessoryWithUnknownRight with
    path := .assignment ⟨accessoryAct matter.holder matter.other 22,"D",some possession⟩
    possession := possession
    receipt.movable.facts := facts}

private def hasAccessoryFinding (branches : List (Branch String)) (rule : String) (t : Tick) : Bool :=
  branches.any fun b => b.id == "conveyance-accessory-" ++ rule && b.supported && b.eventAt == some t

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem accessoryConveyanceUsesTheProvenMovablesRouteAndPossessionTime :
    hasAccessoryFinding (accessoryAcquisitionRules transfer deliveredAccessory) "932-delivery-good-faith" 25 = true ∧
    hasAccessoryFinding (accessoryAcquisitionRules transfer earlierPossessionAccessory) "932-existing-good-faith" 30 = true ∧
    hasAccessoryFinding (accessoryAcquisitionRules transfer documentedMediationAccessory) "933-constitutum-good-faith" 25 = true ∧
    hasAccessoryFinding (accessoryAcquisitionRules transfer acquisitionByAssignedPossession)
      "934-assignment-indirect-good-faith" 25 = true ∧
    hasAccessoryFinding (accessoryAcquisitionRules transfer acquisitionFromThird) "934-assignment-third-good-faith" 25 = true ∧
    hasAccessoryFinding (accessoryAcquisitionRules transfer harborAccessory) "932a-delivered-ship" 25 = true ∧
    hasAccessoryFinding (accessoryAcquisitionRules transfer stolenAccessory) "932-delivery-good-faith" 25 = false ∧
    !(accessoryAcquisitionRules transfer {deliveredAccessory with receipt.movable.object.thing.id := "Fremdes Stück"}).any
      (·.supported) = true := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem accessoryRightRequiresTheSameRightAndRetainsTheThirdPossessorsProtection :
    hasAccessoryFinding (accessoryRightRules transfer accessoryWithUnknownRight "Pfandrecht D" "D" .yes)
      "929-delivery-owner-at-title-extinct" 25 = true ∧
    !(accessoryRightRules transfer accessoryWithUnknownRight "Pfandrecht im fremden Sitz" "D" .yes).any
      (·.supported) = true ∧
    hasAccessoryFinding (accessoryRightRules transfer accessoryWithThirdPossessorRight "Pfandrecht D" "D" .yes)
      "931-assignment-owner-third-possessor-retains" 25 = true ∧
    hasAccessoryFinding (accessoryRightRules transfer accessoryWithThirdPossessorRight "Pfandrecht D" "D" .yes)
      "931-assignment-owner-after-possession-extinct" 25 = false := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem accessoryAcquisitionKeepsEventIdentityAndTheLossInTheSamePossessionChain :
    (acquiredTitleRule landReceiptAlias).supported = true ∧
    (accessoryAcquisitionRules landReceiptAlias deliveredAccessory).any
      (fun branch => !branch.supported && branch.guard.gaps.any (·.evidence == .disputed)) = true ∧
    (accessoryNoLossBlockRule conveyance contradictoryLoss.receipt).guard.established false = true ∧
    (accessoryAcquisitionRules transfer contradictoryLoss).any
      (fun branch => !branch.supported && branch.guard.gaps.any (·.evidence == .disputed)) = true ∧
    hasAccessoryFinding (accessoryAcquisitionRules transfer
      {contradictoryLoss with receipt.exceptionsToLoss.auction := .public})
      "932-existing-good-faith" 30 = true := by decide +kernel

private def exclusionMatter : LandRegisterTransactions.Matter := { matter with id := "Aufgebot P" }
private def adversePossession : ThirtyYearPeriod := ⟨matter.parcel, matter.other, 1, some 20, .yes, .yes⟩
private def noInterveningApproval : ThirtyYearPeriod := ⟨matter.parcel, matter.holder, 2, some 21, .yes, .yes⟩
private def exclusionOrder : OwnerExclusionOrder := ⟨happened "Beschluss erlassen" 26, "Gerichtsakte A", exclusionMatter.id,
  matter.parcel, matter.other, matter.holder, .yes, closed (happened "Gerichtsakte A" 32)⟩
private def exclusionEntry : OwnershipEntry :=
  ⟨⟨happened "Eintragung der Antragstellerin E" 36, exclusionMatter.id, matter.registry, .entry, .yes⟩,
    matter.parcel, matter.other⟩
private def exclusion : OwnerExclusion := {
  matter := exclusionMatter
  statutoryReview := happened "Voraussetzungen des Aufgebots geprüft" 23
  possession := adversePossession
  registeredOwnerAtReview := .no
  proceduralPrerequisites := .yes
  order := closed exclusionOrder
  entry := closed exclusionEntry
  thirdEntriesComplete := .yes
}
private def registeredOwner : OwnerExclusion := { exclusion with
  registeredOwnerAtReview := .yes, ownerDeceased := .no, ownerMissingInLaw := .yes,
  timeSinceOwnerConsentEntry := some noInterveningApproval }
private def thirdOwnerBefore : ThirdEntry :=
  ⟨happened "D als Eigentümer eingetragen" 24, .ownership, matter.parcel, matter.registry, "D", .yes⟩
private def thirdObjectionBefore : ThirdEntry :=
  ⟨happened "Widerspruch wegen Eigentums D eingetragen" 24, .objectionForOwnership, matter.parcel, matter.registry, "D", .yes⟩

private def waiver : LandWaiver :=
  ⟨happened "Verzicht V" 8, matter.id, matter.parcel, matter.holder, matter.registry, .yes, .yes⟩
private def waiverEntry : LandRegisterTransactions.RegisterRecord :=
  ⟨happened "Verzicht eingetragen" 14, matter.id, matter.registry, .entry, .yes⟩
private def abandonment : LandAbandonment := ⟨matter, closed waiver, closed waiverEntry, .yes⟩
private def fiscusMatter : LandRegisterTransactions.Matter := { matter with
  id := "Aneignung P", other := "Fiskus Land L" }
private def fiscusEntry : OwnershipEntry := ⟨⟨happened "Landesfiskus eingetragen" 30, fiscusMatter.id,
    fiscusMatter.registry, .entry, .yes⟩, fiscusMatter.parcel, fiscusMatter.other⟩
private def state : StateAppropriation := ⟨abandonment,
  ⟨matter.parcel, "Land L", "Fiskus Land L", .yes, .yes⟩, fiscusMatter, .yes, .yes, absent⟩
private def stateEntered : StateAppropriation := { state with
  groundStillAvailableAtReview := .no, ownershipRegistration := closed fiscusEntry }

theorem validConveyanceHasNoTerm (f : Conveyance) (supported : (validConveyanceRule f).supported = true) :
    f.term.isRestricted = .no := by
  have actual := (Branch.supported_iff _).mp supported
  exact actual.2.1

theorem generalTitleAndProtectionCases :
    (presenceRule conveyance true).supported = true ∧
    (presenceRule { conveyance with setting := .appearance { audience with office := .furtherOffice "Amt Z" .yes } } false).supported = true ∧
    (presenceRule { conveyance with setting := .appearance { audience with simultaneousInThisProceeding := .no } } true).guard.established false = true ∧
    (validConveyanceRule conveyance).supported = true ∧
    (validConveyanceRule { conveyance with matter := { matter with registryCompetent := .unknown } }).supported = true ∧
    (restrictedConveyanceRule { conveyance with term := .condition }).supported = true ∧
    (restrictedConveyanceRule { conveyance with term := .timeTerm }).supported = true ∧
    isOpen (validConveyanceRule { conveyance with term := .unknown }) = true ∧
    (acquiredTitleRule transfer).eventAt = some 19 ∧
    (acquiredTitleRule { transfer with entry := closed { buyerEntry with parcel := "Grundstück Q" } }).guard.established false = true ∧
    (acquiredTitleRule pendingTransfer).guard.established false = true ∧
    (bindingRule pendingTransfer .notarized).supported = true ∧
    (protectedTitleDeclarationRule pendingTransfer restrictedLater).eventAt = some 15 ∧
    (protectedTitleDeclarationRule pendingTransfer { restrictedLater with
      application := closed simultaneousApplication }).guard.established false = true ∧
    (noticePriorityRule transfer security granted).eventAt = some 5 ∧
    (noticePriorityRule transfer security { granted with observation := happened "anderer Vorgang" 19 }).guard.established false = true ∧
    (noticePriorityRule transfer security { granted with observation := happened "Eintragung E/P" 18 }).guard.established false = true := by decide

theorem alternativeInstrumentCases :
    (instrumentRule { conveyance with setting := .instrument (deedAt .courtSettlement) } .courtSettlement).supported = true ∧
    (instrumentRule { conveyance with setting := .instrument (deedAt .insolvencyPlan) } .insolvencyPlan).supported = true ∧
    (instrumentRule { conveyance with setting := .instrument (deedAt .restructuringPlan) } .restructuringPlan).supported = true ∧
    isOpen (instrumentRule { conveyance with setting := .instrument { (deedAt .restructuringPlan) with
      finalConfirmation := {} } } .restructuringPlan) = true ∧
    (instrumentRule { conveyance with setting := .instrument { (deedAt .insolvencyPlan) with
      finalConfirmation := closed (happened "falsche Gerichtsakte" 9) } } .insolvencyPlan).guard.established false = true := by decide

theorem formAndRegisterProcedureCases :
    (deedReceiptRule documentReceipt true).supported = true ∧
    (deedReceiptRule concurrentlyDrawn true).supported = true ∧
    (deedReceiptRule { documentReceipt with deed := absent } false).supported = true ∧
    isOpen (deedReceiptRule { documentReceipt with deed := {} } true) = true ∧
    (validConveyanceRule { documentReceipt with deed := absent }.conveyance).supported = true ∧
    (priorRegistrationRule priorCheck).eventAt = some 3 ∧
    (priorRegistrationExceptionRule { priorCheck with requiredAfterProceduralExceptions := .no }).supported = true ∧
    (registryDeclarationProofRule conveyance plannedEntry (closed exactProof)).supported = true ∧
    (registryDeclarationProofRule conveyance plannedEntry (closed { exactProof with
      provenDeclaration := happened "Auflassung Q" 10 })).guard.established false = true := by decide

theorem accessoryCases :
    (ownerAccessoryRule transfer accessory inventory).eventAt = some 19 ∧
    (accessoryDoubtRule conveyance { accessory with intent := .doubtAfterInterpretation }).supported = true ∧
    (ownerAccessoryRule transfer { accessory with intent := .excluded } inventory).guard.established false = true ∧
    isOpen (ownerAccessoryRule transfer { accessory with intent := .unknown } inventory) = true ∧
    (ownerAccessoryRule transfer accessory { inventory with existsAtReference := .no }).guard.established false = true ∧
    (ownerAccessoryRule transfer accessory { inventory with transferorOwnsAtReference := .no }).guard.established false = true ∧
    (accessoryMovableReferenceRule conveyance receipt).supported = true ∧
    (accessoryFaithTimeRule conveyance receipt).eventAt = some 25 ∧
    (accessoryGoodFaithRule conveyance receipt).supported = true ∧
    (accessoryNoLossBlockRule conveyance receipt).supported = true ∧
    (accessoryMovableReferenceRule conveyance receiptWithRight).supported = true ∧
    (accessoryGoodFaithRule conveyance receiptWithRight).guard.established false = true ∧
    (accessoryFaithTimeRule conveyance { receipt with momentOfReceipt := .occurred (moment 19) }).guard.established false = true := by decide

theorem exclusionCases :
    (possessionCalculationRule exclusion).supported = true ∧
    (ownerExclusionOptionRule exclusion).supported = true ∧
    (registeredOwnerExclusionRule registeredOwner).supported = true ∧
    (ownerExclusionOptionRule { registeredOwner with ownerMissingInLaw := .no }).guard.established false = true ∧
    (ownerExclusionOptionRule { exclusion with possession := { adversePossession with threshold := some 24 } }).guard.established false = true ∧
    isOpen (ownerExclusionOptionRule { exclusion with possession := { adversePossession with threshold := none } }) = true ∧
    (orderRegistrationRule exclusion matter.holder).eventAt = some 36 ∧
    (orderRegistrationRule { exclusion with order := closed { exclusionOrder with finality := absent } }
      matter.holder).guard.established false = true ∧
    (orderRegistrationRule { exclusion with entry := absent } matter.holder).guard.established false = true ∧
    (thirdProtectedFromExclusionRule { exclusion with interveningEntries := [thirdOwnerBefore] } "D" .ownership).eventAt = some 26 ∧
    (thirdProtectedFromExclusionRule { exclusion with interveningEntries := [thirdObjectionBefore] } "D" .objectionForOwnership).eventAt = some 26 ∧
    (orderRegistrationRule { exclusion with interveningEntries := [thirdObjectionBefore] } "D").guard.established false = true ∧
    (thirdProtectedFromExclusionRule { exclusion with interveningEntries :=
      [{ thirdOwnerBefore with observation := happened "D nach Erlass eingetragen" 28 }] } "D" .ownership).guard.established false = true ∧
    isOpen (orderRegistrationRule exclusion "D") = true := by decide

theorem abandonmentCases :
    (abandonmentRule abandonment).eventAt = some 14 ∧
    (abandonmentRule { abandonment with waiver := closed { waiver with recipient := matter.other } }).guard.established false = true ∧
    (abandonmentRule { abandonment with registration := absent }).guard.established false = true ∧
    (fiscusPowerRule state).supported = true ∧
    (fiscusPowerRule { state with jurisdiction := { state.jurisdiction with locationInThatLand := .no } }).guard.established false = true ∧
    (fiscusTitleRule state).guard.established false = true ∧
    (fiscusTitleRule stateEntered).eventAt = some 30 ∧
    isOpen (fiscusTitleRule { stateEntered with groundAvailableAtStateEntry := .unknown }) = true := by decide

private def demo (id description : String) (findings : List (Branch String)) (asOf : Tick := 40)
    (issues : List String := []) : PackageCase := ⟨"UE-" ++ id, description, findings, some asOf, [], issues⟩

private def declared (id description : String) (f : Conveyance) (extra : List (Branch String) := []) : PackageCase :=
  demo id description ([presenceRule f true, presenceRule f false, instrumentRule f .courtSettlement,
    instrumentRule f .insolvencyPlan, instrumentRule f .restructuringPlan, restrictedConveyanceRule f,
    validConveyanceRule f] ++ extra) f.matter.asOf
    ["Gegenstand ist die dingliche Einigung zu diesem Grundstück und ihre Form. Eine Bedingung des Grundgeschäfts oder eine Vollzugsanweisung ist gesondert zu beurteilen."]

private def declarationCases : List PackageCase := [
  declared "NOTAR" "V und die zur Vertretung von E berechtigte Person R erscheinen gleichzeitig bei Notarin N und erklären die unbedingte Auflassung zu t=10." conveyance,
  declared "WEITERE-STELLE" "Beide Teile sind gleichzeitig vor der gesondert als zuständig festgestellten weiteren Stelle vertreten."
    { conveyance with setting := .appearance { audience with office := .furtherOffice "Amt Z" .yes } },
  declared "GETRENNTE-TERMINE" "Die beiden Erklärungen wurden bei getrennten Terminen aufgenommen. Eine gesetzliche Dokumentalternative liegt für diese Prüfung nicht vor."
    { conveyance with setting := .appearance { audience with simultaneousInThisProceeding := .no } },
  declared "VERTRETUNGSBEFUGNIS-OFFEN" "Beide handeln im gleichen Termin. Ob R E wirksam vertritt, ist offen."
    { conveyance with setting := .appearance { audience with second := .represented "E" "R" .unknown } },
  declared "GERICHTLICHER-VERGLEICH" "Der gerichtliche Vergleich enthält die konkrete unbedingte Auflassung."
    { conveyance with setting := .instrument (deedAt .courtSettlement) },
  declared "INSOLVENZPLAN" "Der Insolvenzplan enthält die Auflassung und die Rechtskraft seiner Bestätigung ist zu t=9 festgestellt."
    { conveyance with setting := .instrument (deedAt .insolvencyPlan) },
  declared "RESTRUKTURIERUNGSPLAN" "Der rechtskräftig bestätigte Restrukturierungsplan enthält die Auflassung."
    { conveyance with setting := .instrument (deedAt .restructuringPlan) },
  declared "PLAN-RECHTSKRAFT-OFFEN" "Der Restrukturierungsplan enthält die Erklärung. Ob seine Bestätigung rechtskräftig ist, ist offen."
    { conveyance with setting := .instrument { (deedAt .restructuringPlan) with finalConfirmation := {} } },
  declared "BEDINGUNG" "Die dingliche Einigung soll selbst nur bei vollständiger Kaufpreiszahlung gelten."
    { conveyance with term := .condition },
  declared "ZEITBESTIMMUNG" "Die dingliche Einigung selbst soll erst zum vereinbarten Zeitpunkt gelten."
    { conveyance with term := .timeTerm },
  declared "GRUNDGESCHAEFT-ODER-VOLLZUG" "Die Beteiligten haben nur die Verwendung der Auflassung zur Eintragung an die Kaufpreiszahlung gebunden. Die Auflassung selbst ist nachweislich unbedingt."
    conveyance,
  declared "BEDINGUNG-OFFEN" "Die gemeinsame Erklärung beim Notar ist festgestellt. Ob die dingliche Einigung selbst bedingt ist, ist offen."
    { conveyance with term := .unknown }]

private def receiptDemo (id description : String) (d : ReceiptOfConveyance) (more : List (Branch String) := []) : PackageCase :=
  demo id description ([deedReceiptRule d true, deedReceiptRule d false, validConveyanceRule d.conveyance] ++ more)
    d.conveyance.matter.asOf
    ["Die Sollvorschrift betrifft die Urkunde des Verpflichtungsgeschäfts bei Entgegennahme. Der GBO-Nachweis für die Eintragung und die vorherige Bindung nach § 873 Abs. 2 werden gesondert festgestellt."]

private def deedCases : List PackageCase := [
  receiptDemo "URKUNDE-VORGELEGT" "Die nach § 311b erforderliche Urkunde über Kaufvertrag P wurde vor der Entgegennahme vorgelegt."
    documentReceipt,
  receiptDemo "URKUNDE-GLEICHZEITIG" "Die nach § 311b erforderliche Urkunde wird im selben Termin wie die Entgegennahme der Auflassung errichtet."
    concurrentlyDrawn,
  receiptDemo "URKUNDE-FEHLT" "Der beurkundungsbedürftige Grundstückskauf ist bestimmt. Es wurde keine Urkunde vorgelegt oder errichtet. Die gesonderten Auflassungsvoraussetzungen sind erfüllt."
    { documentReceipt with deed := absent },
  receiptDemo "URKUNDE-UNBEKANNT" "Ob eine Urkunde vorgelegt oder gleichzeitig errichtet wurde, ist offen."
    { documentReceipt with deed := {} },
  receiptDemo "URKUNDE-FALSCHES-GRUNDSTUECK" "Die vorgelegte Kaufurkunde betrifft ein anderes Grundstück. Im Übrigen ist die Akte vollständig."
    { documentReceipt with deed := closed ⟨happened "Kaufvertragsurkunde Q" 9,
      matter.id, "Kaufvertrag P", "Grundstück Q", .presented, .yes⟩ },
  receiptDemo "GRUNDBUCHNACHWEIS" "Die Urkunde des Grundgeschäfts wurde vorgelegt. Auch der Nachweis derselben Auflassung für das Grundbuchamt ist gesondert belegt."
    documentReceipt [registryDeclarationProofRule conveyance plannedEntry (closed exactProof)],
  receiptDemo "GRUNDBUCHNACHWEIS-FALSCHER-AKT" "Die Grundgeschäftsurkunde liegt vor. Der gesondert ausgewertete Grundbuchnachweis betrifft eine andere Auflassung."
    documentReceipt [registryDeclarationProofRule conveyance plannedEntry
      (closed { exactProof with provenDeclaration := happened "Auflassung Q" 10 })],
  demo "VOREINTRAGUNG" "Die nach GBO-Prüfung nötige Voreintragung des V in derselben Rechtsposition ist zu t=3 erfolgt."
    [priorRegistrationRule priorCheck, validConveyanceRule conveyance],
  demo "VOREINTRAGUNG-FEHLT" "Die Voreintragung ist nach gesonderter GBO-Prüfung nötig und fehlt nachweislich. Die dingliche Einigung erfüllt ihre Voraussetzungen."
    [priorRegistrationRule { priorCheck with priorRegistration := absent }, validConveyanceRule conveyance],
  demo "VOREINTRAGUNG-AUSNAHME" "Die externe GBO-Prüfung hat eine einschlägige Ausnahme von der Voreintragung festgestellt."
    [priorRegistrationExceptionRule { priorCheck with requiredAfterProceduralExceptions := .no }, validConveyanceRule conveyance],
  demo "VOREINTRAGUNG-OFFEN" "Ob die Voreintragung nach den einschlägigen Verfahrensregeln erforderlich ist, bleibt offen."
    [priorRegistrationRule { priorCheck with requiredAfterProceduralExceptions := .unknown }, validConveyanceRule conveyance]]

private def registrationAndSecurityCases : List PackageCase := [
  demo "EIGENTUMSEINTRAGUNG" "Unbedingte Auflassung zu t=10 und Eigentumseintragung desselben Grundstücks an E zu t=19 sind festgestellt. Die Einigung gilt bei Vollzug fort."
    [validConveyanceRule conveyance, acquiredTitleRule transfer],
  let d := { conveyance with matter := { matter with registryCompetent := .unknown } }
  demo "GRUNDBUCHAMT-ZUSTAENDIGKEIT-OFFEN" "Die notarielle Auflassung ist belegt. Ob das mit der Eintragung befasste Grundbuchamt zuständig ist, ist ungeklärt."
    [validConveyanceRule d, acquiredTitleRule { transfer with conveyance := d }],
  demo "EINTRAGUNG-ANDERES-GRUNDSTUECK" "Die Auflassung betrifft P. Das Registerdokument bezeichnet Eigentum an Q."
    [validConveyanceRule conveyance, acquiredTitleRule { transfer with entry := closed { buyerEntry with parcel := "Grundstück Q" } }],
  demo "EINTRAGUNG-ANDERE-PERSON" "Die Auflassung erfolgt an E. Die Eintragung bezeichnet eine andere Person."
    [validConveyanceRule conveyance, acquiredTitleRule { transfer with entry := closed { buyerEntry with owner := "D" } }],
  demo "EINTRAGUNG-VOR-BINDUNG" "Die passende Eigentumseintragung liegt zu t=19 vor. Die erst zu t=21 erklärte und an diesem Zeitpunkt fortgeltende Auflassung vervollständigt den geprüften Erwerbsvorgang."
    [acquiredTitleRule { transfer with conveyance := { conveyance with observation := happened "Nachgeholte Auflassung P" 21 } }],
  demo "BINDUNG-OHNE-EINTRAGUNG" "Die Auflassung ist beurkundet und bindet im vorgesehenen Rahmen. Eine Eigentumseintragung ist nachweislich noch nicht erfolgt."
    [bindingRule pendingTransfer .notarized, acquiredTitleRule pendingTransfer],
  demo "BESCHRAENKUNG-NACH-ANTRAG" "Auflassung und Beurkundung t=10, wirksamer Antrag t=12, Verfügungsbeschränkung t=15. Die Eigentumseintragung steht noch aus."
    [protectedTitleDeclarationRule pendingTransfer restrictedLater, acquiredTitleRule pendingTransfer],
  demo "BESCHRAENKUNG-GLEICHER-TERMIN" "Die frühere Auflassung bindet. Der Antrag ist jedoch erst zur selben rechtlich maßgeblichen Zeitmarke wie der Eintritt der Beschränkung gestellt."
    [protectedTitleDeclarationRule pendingTransfer { restrictedLater with application := closed simultaneousApplication }],
  demo "VORMERKUNG-PASSEND" "Die Vormerkung zu t=5 sichert den Anspruch auf Eigentum an P für E. Der eindeutig zugeordnete Erwerb vollzieht sich zu t=19."
    [acquiredTitleRule transfer, noticePriorityRule transfer security granted],
  demo "VORMERKUNG-ANDERER-VOLLZUG" "Die Vormerkung bezieht sich auf P. Die für die Rangprüfung vorgelegte Rechtseinräumung bezeichnet jedoch einen anderen Vorgang zur selben Zeit."
    [acquiredTitleRule transfer, noticePriorityRule transfer security { granted with observation := happened "anderer Vorgang" 19 }],
  demo "VORMERKUNG-ANDERE-ZEIT" "Die für die Rangprüfung vorgelegte Angabe benennt den richtigen Erwerber und Vorgang, ordnet ihm aber eine abweichende Erwerbszeit zu."
    [acquiredTitleRule transfer, noticePriorityRule transfer security { granted with observation := happened "Eintragung E/P" 18 }]]

private def accessoryDemo (id description : String) (a : AccessoryScope) (inv : AccessoryInventory) : PackageCase :=
  demo id description [accessoryDoubtRule conveyance a, ownerAccessoryRule transfer a inv]

private def thirdAccessoryDemo (id description : String) (r : AccessoryReceipt) : PackageCase :=
  demo id description [accessoryMovableReferenceRule conveyance r, accessoryFaithTimeRule conveyance r,
    accessoryGoodFaithRule conveyance r, accessoryNoLossBlockRule conveyance r] matter.asOf
    ["Der Fall prüft die Verweisung und den Bezug der Gutglaubensprüfung. Für eine konkrete Eigentums- oder Drittwirkung ist der passende tatsächliche Erwerbsweg zu belegen."]

private def actualAccessoryDemo (id description : String) (p : AccessoryAcquisition) : PackageCase :=
  demo id description (accessoryAcquisitionRules transfer p) matter.asOf []

private def accessoryConsequencesExamples : List PackageCase := [
  actualAccessoryDemo "ZUBEHOER-ERWERB-DURCH-UEBERGABE"
    "Das von der wirksamen Grundstücksveräußerung erfasste Zubehör gehört einem Dritten. Der Käufer ist bei Übergabe gutgläubig." deliveredAccessory,
  actualAccessoryDemo "ZUBEHOER-ERWERB-BEI-VORBESITZ"
    "Der Käufer erlangt den aus dem Grundstücksvorgang hergeleiteten Besitz zuerst vom Veräußerer. Bei der späteren zugerechneten Einigung kennt er den Eigentumsmangel. Maßgeblich bleibt seine Kenntnis beim früheren Besitzerwerb." earlierPossessionAccessory,
  actualAccessoryDemo "ZUBEHOER-BESITZKONSTITUT-MIT-UEBERGABE"
    "Der Nichteigentümer begründet im zugeordneten Vorgang mittelbaren Besitz. Die notwendige spätere Übergabe ist nachgewiesen." documentedMediationAccessory,
  actualAccessoryDemo "ZUBEHOER-ABTRETUNG-MITTELBARER-BESITZ"
    "Mit der zugeordneten Abtretung erlangt der Käufer den mittelbaren Besitz. Der Veräußerer besitzt zu diesem Vorgang nur mittelbar." acquisitionByAssignedPossession,
  actualAccessoryDemo "ZUBEHOER-BESITZ-NACH-ABTRETUNG-VON-DRITTEM"
    "Der abtretende Veräußerer besitzt im maßgeblichen Zeitpunkt nicht mittelbar. Der Käufer erhält das Zubehör danach vom konkret bezeichneten Dritten." acquisitionFromThird,
  actualAccessoryDemo "ZUBEHOER-NICHT-REGISTRIERTES-ARBEITSBOOT"
    "Die konkret als Grundstückszubehör bestätigte bewegliche Sache ist ein nicht eingetragenes Seeschiff. Die nach § 932a maßgebliche Übergabe ist nachgewiesen." harborAccessory,
  actualAccessoryDemo "ZUBEHOER-ERWERB-ABHANDENGEKOMMEN"
    "Das Zubehör ist dem Eigentümer abhandengekommen. Die Ausnahmen aus § 935 Abs. 2 sind ausdrücklich nicht einschlägig." stolenAccessory,
  actualAccessoryDemo "ZUBEHOER-ERWERB-FALSCHE-SACHE"
    "Die beweglichensachenrechtliche Akte betrifft eine andere Sache als das Zubehör des konkreten Grundstücksvorgangs."
    {deliveredAccessory with receipt.movable.object.thing.id := "Fremdes Stück"},
  actualAccessoryDemo "ZUBEHOER-POSSESSORISCHE-VERLUSTAKTE-STREITIG"
    "Bei der Besitzerlangung ist Abhandenkommen belegt. Für dieselbe Besitzstrecke wird dies beim späteren Erwerbsvorgang ausdrücklich verneint. Der entsprechende Erwerb bleibt streitig."
    contradictoryLoss,
  demo "ZUBEHOER-EINTRAGUNG-UND-BESITZ-GLEICHE-KENNUNG"
    "Die tatsächliche Grundbucheintragung und die spätere Besitzerlangung tragen dieselbe Ereigniskennung mit zwei verschiedenen Zeiten."
    (accessoryAcquisitionRules landReceiptAlias deliveredAccessory) matter.asOf [],
  demo "ZUBEHOER-GUTGLAEUBIG-ERLISCHT-PFANDRECHT"
    "E erwirbt das belastete Zubehör durch Übergabe. Beim nachgewiesenen Erwerb des Besitzes kennt E das bezeichnete Pfandrecht weder tatsächlich noch infolge grober Fahrlässigkeit."
    (accessoryRightRules transfer accessoryWithUnknownRight "Pfandrecht D" "D" .yes) matter.asOf [],
  demo "ZUBEHOER-DRITTBESITZER-BEHAELT-PFANDRECHT"
    "Der Käufer erwirbt Zubehör nach Abtretung und anschließendem Besitzübergang. Das konkret bezeichnete Pfandrecht steht dem dritten Besitzer zu."
    (accessoryRightRules transfer accessoryWithThirdPossessorRight "Pfandrecht D" "D" .yes) matter.asOf []]

private def accessoryExamples : List PackageCase := [
  accessoryDemo "ZUBEHOER-EIGENTUM" "Das vorhandene Zubehörstück M ist von der Einigung erfasst und gehört beim Eigentumserwerb am Grundstück V."
    accessory inventory,
  accessoryDemo "ZUBEHOER-ZWEIFEL" "Nach Auslegung der konkreten Einigung verbleibt ein rechtlich festgestellter Zweifel über die Aufnahme des M. Das vorhandene Stück gehört V."
    { accessory with intent := .doubtAfterInterpretation } inventory,
  accessoryDemo "ZUBEHOER-AUSGESCHLOSSEN" "V und E schließen Zubehör M ausdrücklich von der Veräußerung aus."
    { accessory with intent := .excluded } inventory,
  accessoryDemo "ZUBEHOER-AUSLEGUNG-OFFEN" "Zur Erstreckung der Veräußerung liegen noch keine auswertbaren Tatsachen vor. Auch eine ausgelegte Zweifelslage ist nicht festgestellt."
    { accessory with intent := .unknown } inventory,
  accessoryDemo "ZUBEHOER-NOCH-NICHT-VORHANDEN" "M ist beim Grundstückserwerb zu t=19 noch nicht als Zubehörstück vorhanden."
    accessory { inventory with existsAtReference := .no },
  accessoryDemo "ZUBEHOER-NICHT-EIGENTUM-V" "M ist bei Grundstückserwerb vorhanden, gehört aber einer Dritten."
    accessory { inventory with transferorOwnsAtReference := .no },
  thirdAccessoryDemo "ZUBEHOER-GUTER-GLAUBE-BESITZ" "Die Eigentumslage des Zubehörstücks ist bei Grundstückseintragung zu t=19 anders beurteilt als bei der nachgewiesenen Besitzerlangung zu t=25. Die Prämissen zum guten Glauben sind für die Besitzerlangung belegt."
    receipt,
  thirdAccessoryDemo "ZUBEHOER-DRITTRECHT-KENNTNIS" "E erlangt aufgrund der Veräußerung Besitz am belasteten Zubehörstück und kennt bei Besitzerlangung das konkrete Pfandrecht D."
    receiptWithRight,
  thirdAccessoryDemo "ZUBEHOER-FALSCHER-BESITZZEITPUNKT" "Die Besitzerlangung ist zu t=25 belegt. Für die Gutglaubensprüfung wurde als angeblicher Besitzzeitpunkt t=19 angegeben."
    { receipt with momentOfReceipt := .occurred (moment 19) },
  thirdAccessoryDemo "ZUBEHOER-BESITZERWERB-OFFEN" "Ob der festgestellte Besitz gerade aufgrund der Veräußerung erlangt wurde, ist offen."
    { receipt with possessionBasedOnThisSale := .unknown }]

private def exclusionDemo (id description : String) (f : OwnerExclusion) (opponent : String := matter.holder) : PackageCase :=
  demo id description [possessionCalculationRule f, registeredOwnerExclusionRule f, ownerExclusionOptionRule f,
    orderRegistrationRule f opponent, thirdProtectedFromExclusionRule f opponent .ownership,
    thirdProtectedFromExclusionRule f opponent .objectionForOwnership] f.matter.asOf
    ["Die Dreißigjahresgrenzen sind rechtlich bestimmte Fallprämissen. Das Paket trennt die so bewertete Besitzzeit, Erlass, Rechtskraft und Grundbucheintragung."]

private def exclusionExamples : List PackageCase := [
  exclusionDemo "AUFGEBOT-UND-EINTRAGUNG" "Der nicht eingetragene bisherige Eigentümer ist nach 30 Jahren Eigenbesitz des E Gegenstand des Aufgebots. Erlass t=26, Rechtskraft t=32, Eintragung des E t=36."
    exclusion,
  exclusionDemo "AUFGEBOT-EIGENTUEMER-VERSCHOLLEN" "Der eingetragene bisherige Eigentümer ist nachweislich verschollen. Die gesonderte Dreißigjahresfrist ohne zustimmungsbedürftige Eintragung ist erfüllt."
    registeredOwner,
  exclusionDemo "AUFGEBOT-EIGENTUEMER-VERSTORBEN" "Der eingetragene bisherige Eigentümer ist verstorben. Die übrigen Voraussetzungen einschließlich der fehlenden zustimmungspflichtigen Eintragung sind belegt."
    { registeredOwner with ownerDeceased := .yes, ownerMissingInLaw := .no },
  exclusionDemo "AUFGEBOT-EIGENTUEMER-LEBT" "Der eingetragene bisherige Eigentümer lebt und ist nachweislich nicht verschollen."
    { registeredOwner with ownerMissingInLaw := .no },
  exclusionDemo "AUFGEBOT-ZUSTIMMUNGSEINTRAGUNG" "Die Zeit ohne eine zustimmungsbedürftige Eintragung hat die bestimmte Dreißigjahresgrenze beim Prüfzeitpunkt noch nicht erreicht."
    { registeredOwner with timeSinceOwnerConsentEntry := some { noInterveningApproval with threshold := some 24 } },
  exclusionDemo "AUFGEBOT-EIGENBESITZ-ZU-KURZ" "Rechtlich bestimmte Besitzfrist erreicht die Dreißigjahresschwelle erst nach dem materiellen Prüfzeitpunkt."
    { exclusion with possession := { adversePossession with threshold := some 24 } },
  exclusionDemo "AUFGEBOT-FRISTGRENZE-OFFEN" "Die Dreißigjahresschwelle des Eigenbesitzes ist noch nicht ermittelt."
    { exclusion with possession := { adversePossession with threshold := none } },
  exclusionDemo "AUFGEBOT-RECHTSKRAFT-FEHLT" "Der passende Beschluss ist erlassen. Bei der bezeichneten Eintragung ist die Rechtskraft nachweislich noch nicht eingetreten."
    { exclusion with order := closed { exclusionOrder with finality := absent } },
  exclusionDemo "AUFGEBOT-KEINE-EINTRAGUNG" "Der Ausschließungsbeschluss ist rechtskräftig, der E ist noch nicht als Eigentümer eingetragen."
    { exclusion with entry := absent },
  exclusionDemo "AUFGEBOT-DRITTEIGENTUEMER" "D ist zu t=24 und damit vor dem Erlass des Ausschließungsbeschlusses t=26 als Eigentümer eingetragen."
    { exclusion with interveningEntries := [thirdOwnerBefore] } "D",
  exclusionDemo "AUFGEBOT-DRITTWIDERSPRUCH" "Der Widerspruch wegen des Eigentums des D ist vor Erlass des Ausschließungsbeschlusses eingetragen."
    { exclusion with interveningEntries := [thirdObjectionBefore] } "D",
  exclusionDemo "AUFGEBOT-DRITTRECHT-NACH-ERLASS" "Die Drittposition des D ist erst nach Erlass, jedoch vor Rechtskraft des Ausschließungsbeschlusses eingetragen."
    { exclusion with interveningEntries := [{ thirdOwnerBefore with observation := happened "D nach Erlass eingetragen" 28 }] } "D"]

private def stateDemo (id description : String) (f : StateAppropriation) : PackageCase :=
  demo id description [abandonmentRule f.abandonment, fiscusPowerRule f, fiscusTitleRule f]

private def abandonmentExamples : List PackageCase := [
  stateDemo "VERZICHT-NUR-ERKLAERT" "V hat dem zuständigen Grundbuchamt den Verzicht erklärt. Eine Eintragung der Aufgabe fehlt."
    { state with abandonment := { abandonment with registration := absent } },
  stateDemo "VERZICHT-FALSCHER-ADRESSAT" "Die ausgewählte Verzichtserklärung richtet sich an E. Sie ist dem Grundbuchamt gegenüber nicht abgegeben."
    { state with abandonment := { abandonment with waiver := closed { waiver with recipient := matter.other } } },
  stateDemo "VERZICHT-KEINE-PARTEI" "Der Verzicht wurde allein vom Eigentümer gegenüber dem Amt erklärt und eingetragen. Der Verzichtsvorgang hat keinen vertraglichen Gegenpart."
    { state with abandonment := { abandonment with matter := { matter with other := "" } } },
  stateDemo "FISKUS-ANEIGNUNGSRECHT" "Nach dem eingetragenen Verzicht ist das Grundstück aufgegeben. Das Grundstück liegt im Land L. Der Fiskus dieses Landes ist noch nicht eingetragen."
    state,
  stateDemo "FISKUS-FALSCHES-LAND" "Der zu prüfende Landesfiskus gehört nicht zum Land der Belegenheit des Grundstücks."
    { state with jurisdiction := { state.jurisdiction with locationInThatLand := .no } },
  stateDemo "FISKUS-EINGETRAGEN" "Der Verzicht wurde zu t=14 eingetragen. Der Fiskus des richtigen Landes wird zu t=30 als Eigentümer eingetragen."
    stateEntered,
  stateDemo "FISKUS-ANEIGNUNG-OFFEN" "Der richtige Landesfiskus ist eingetragen. Ob das Grundstück bei Eintragung noch für die Aneignung verfügbar war, ist ungeklärt."
    { stateEntered with groundAvailableAtStateEntry := .unknown }]

def package : Package := {
  id := "conveyance-by-agreement"
  title := "Auflassung, Zubehör, Aufgebot und Eigentumsaufgabe (§§ 925–928 BGB)"
  cases := declarationCases ++ deedCases ++ registrationAndSecurityCases ++ accessoryExamples ++
    accessoryConsequencesExamples ++ exclusionExamples ++ abandonmentExamples
}

end GermanLegalLean.BGB.ConveyanceByAgreement
