import GermanLegalLean.Statutes.BGB.MortgageReplacementAndSecurity

namespace GermanLegalLean.BGB.MortgageSpecialFormsAndGroundCharge

open AvoidanceGrounds (Moment Observation)
open MortgageEstablishmentAndScope (ActiveSecurity MortgageRef Money Rate)
open LandRegisterTransactions (AgreementFacts BurdensAssessment RegisterApplication RestrictionEvent ProtectionFacts)
open PerformanceBreach (Record Occurrence)

abbrev securityToOrdinarySource := "bgb.1186.1.security-mortgage-may-be-converted-to-ordinary"
abbrev ordinaryToSecuritySource := "bgb.1186.1.ordinary-mortgage-may-be-converted-to-security"
abbrev rankConsentNotNeededSource := "bgb.1186.2.consent-from-equal-or-lower-rank-unnecessary"
abbrev instrumentsOnlySecuritySource := "bgb.1187.1.instrument-claims-can-only-have-security-mortgage"
abbrev instrumentsDeemedSecuritySource := "bgb.1187.2.instrument-mortgage-deemed-security-without-designation"
abbrev instrumentsTransferExceptionSource := "bgb.1187.3.1154-third-paragraph-does-not-apply"
abbrev instrumentsDeletionExceptionSource := "bgb.1187.4.no-statutory-deletion-claim-under-1179a-or-1179b"
abbrev bearerCreationSource := "bgb.1188.1.1.owner-declaration-to-office-and-register-entry"
abbrev bearerProtectionSource := "bgb.1188.1.1.878-protects-bearer-mortgage-creation"
abbrev bearerPresentationDeadlineSource := "bgb.1188.2.1.exclusion-only-after-presentation-period"
abbrev bearerLimitationSource := "bgb.1188.2.2.timely-presentation-or-judicial-assertion-requires-limitation"
abbrev representativeDispositionsSource := "bgb.1189.1.1.representative-may-make-specified-dispositions-for-later-creditors"
abbrev representativeEnforcementSource := "bgb.1189.1.1.representative-may-pursue-mortgage"
abbrev representativeRegistrationSource := "bgb.1189.1.2.representative-appointment-requires-entry"
abbrev representativeOwnerDemandSource := "bgb.1189.2.1.owner-may-demand-authorized-disposition-from-representative"
abbrev maximumScopeSource := "bgb.1190.1.1.maximum-specified-and-claim-determination-reserved"
abbrev maximumEntrySource := "bgb.1190.1.2.maximum-must-be-entered"
abbrev maximumIncludesInterestSource := "bgb.1190.2.1.interest-counted-within-maximum"
abbrev maximumDeemedSecuritySource := "bgb.1190.3.1.maximum-mortgage-deemed-security-without-designation"
abbrev maximumAssignmentSource := "bgb.1190.4.1.claim-transfer-under-general-rules"
abbrev maximumNoMortgageTransferSource := "bgb.1190.4.2.general-claim-transfer-does-not-transfer-mortgage"
abbrev groundChargeSource := "bgb.1191.1.1.land-charge-confers-fixed-sum-from-land"
abbrev groundInterestSource := "bgb.1191.2.1.ground-charge-can-provide-interest-on-amount"
abbrev groundAccessoriesSource := "bgb.1191.2.1.ground-charge-can-provide-other-ancillary-payments"

private def premise (label : String) (value : Evidence) (refs : List String) : Guard := .fact label value refs
private def gap (label : String) (refs : List String) : Guard := premise label .unknown refs
private def comprehensive (label : String) (value : Evidence) (refs : List String) : Guard :=
  premise label (if value == .no then .unknown else value) refs
private def tick (o : Observation) : Option Tick := o.when?.bind Moment.tick?
private def same (a b : Moment) : Bool := a.noLaterThan b && b.noLaterThan a
private def before (a b : Moment) : Bool := a.noLaterThan b && !b.noLaterThan a
private def moneyText (a : Money) : String := s!"{a.units} {a.currencyUnit}"

private def timing (label : String) (refs : List String) (a b : Observation) (accept : Moment → Moment → Bool) : Guard :=
  match a, b with
  | .occurred x, .occurred y => .check label (accept x y)
  | .disputed, _ | _, .disputed => premise label .disputed refs
  | .absent, _ | _, .absent => .bottom
  | _, _ => gap label refs

private def timeTest (o : Observation) (label : String) (refs : List String) (accept : Moment → Guard) : Guard :=
  match o with
  | .occurred t => accept t
  | .disputed => premise label .disputed refs
  | .absent => .bottom
  | .unknown => gap label refs

private def tiedTick (o : Observation) (t : Option Tick) (label : String) (refs : List String) : Guard :=
  timeTest o label refs fun time => match time.tick?, t with
  | some a, some b => .check label (a == b)
  | _, _ => gap label refs

private def branch (id : String) (sources : List String) (subject outcome : String) (guard : Guard) (t : Option Tick := none) : Branch String :=
  ⟨id, sources.eraseDups, subject, outcome, guard, if guard.established then t else none⟩

inductive MortgageFormBefore where
  | ordinary (legallyOrdinaryAtChange : Evidence)
  | securityAsDesignated (basis : MortgageReplacementAndSecurity.SecurityMortgageCase)
  | securityByStatute (legalBasis : String) (legallySecurityAtChange : Evidence)
  | unknown | disputed
  deriving Repr

inductive ContinuingMandatorySecurity where
  | instrumentClaim1187 | maximum1190
  | noneApplies (independentlyDetermined : Evidence)
  | unknown | disputed
  deriving Repr

inductive ConversionRestriction where
  | excluded (independentlyVerified : Evidence)
  | intervening (application : Record RegisterApplication) (restriction : Record RestrictionEvent)
      (declarationCancelledBeforeRestriction : Evidence)
  | unknown | disputed
  deriving Repr

structure FormConversion where
  security : ActiveSecurity
  fromForm : MortgageFormBefore := .unknown
  actualOwnerAtChange : String
  creditorAtChange : String
  targetSecurity : Bool
  transaction : AgreementFacts
  completion : Observation := .unknown
  sameSecurityAndClaimThroughout : Evidence := .unknown
  ownerAtChangeLegallyEstablished : Evidence := .unknown
  creditorAtChangeLegallyEstablished : Evidence := .unknown
  destinationLegallyDescribedAtRegistration : Evidence := .unknown
  compulsorySecurity : ContinuingMandatorySecurity := .unknown
  independentThirdBurdens : BurdensAssessment := {}
  dispositionRestriction : ConversionRestriction := .unknown
  deriving Repr

def FormConversion.scope (f : FormConversion) : Guard :=
  let m := f.security.mortgage
  let tx := f.transaction
  let refs := [if f.targetSecurity then ordinaryToSecuritySource else securityToOrdinarySource]
  let prior := match f.fromForm with
    | .ordinary verified => .all [.check "Umwandlung führt von der gewöhnlichen zur Sicherungshypothek" f.targetSecurity,
        premise "Bisherige Hypothek besteht beim Vorgang in der gewöhnlichen Form" verified refs]
    | .securityAsDesignated origin => .all [
        .check "Bisherige Sicherungshypothek ist dasselbe Recht am selben Grundstück für genau dieselbe Forderung und wird zur gewöhnlichen Form"
          (!f.targetSecurity && origin.mortgage.id == m.id && origin.mortgage.land.id == m.land.id &&
            origin.mortgage.securedClaim == m.securedClaim && same origin.mortgage.asOf m.asOf), origin.scope]
    | .securityByStatute title verified => .all [.check "Rechtsgrund der bereits als Sicherungshypothek geltenden Form ist bezeichnet"
        (!f.targetSecurity && !title.isEmpty), premise "Das zugeordnete Recht ist unmittelbar vor der Änderung kraft Gesetzes Sicherungshypothek" verified refs]
    | .unknown => gap "Bisherige rechtliche Hypothekenart unmittelbar vor dem Vorgang" refs
    | .disputed => premise "Bisherige Hypothekenart ist streitig" .disputed refs
  let permitted := if f.targetSecurity then Guard.top else match f.compulsorySecurity with
    | .instrumentClaim1187 | .maximum1190 => .bottom
    | .noneApplies verified => premise "Weder Forderungsart noch feststehender Höchstbetragszweck erzwingen weiterhin die Sicherungsform" verified refs
    | .unknown => gap "Möglicherweise zwingende Sicherungshypothek nach § 1187 oder § 1190" refs
    | .disputed => premise "Fortbestehender gesetzlicher Zwang zur Sicherungsform ist streitig" .disputed refs
  .all [f.security.guard,
    .check "Änderung betrifft genau diese Hypothek am Grundstück bei ihrem Gläubiger und rechtlich einschlägigen Eigentümer"
      (tx.operation == .changeContent m.id && tx.matter.parcel == m.land.id && tx.matter.holder == f.creditorAtChange &&
        tx.matter.other == f.actualOwnerAtChange && !f.actualOwnerAtChange.isEmpty && !f.creditorAtChange.isEmpty),
    tiedTick (.occurred m.asOf) (some tx.matter.asOf) "Bewertung des Hypothekenfalls und Registerakte stimmen zeitlich überein" refs,
    premise "Die gesetzliche Ausgestaltung wird an derselben Hypothek und derselben Forderung geändert" f.sameSecurityAndClaimThroughout refs,
    premise "Diese Person ist beim Formwechsel Eigentümer des belasteten Grundstücks" f.ownerAtChangeLegallyEstablished refs,
    premise "Diese Person ist beim Formwechsel Gläubiger derselben Hypothek" f.creditorAtChangeLegallyEstablished refs,
    prior, permitted]

private def FormConversion.restrictionGuard (f : FormConversion) : Guard :=
  let refs := [LandRegisterTransactions.restrictionSource]
  match f.dispositionRestriction with
  | .excluded verified => comprehensive "Relevante Verfügungsbeschränkung für die Änderung ist ausgeschlossen" verified refs
  | .intervening app restraint cancelled =>
    let p : ProtectionFacts := ⟨.bilateral f.transaction, app, restraint, cancelled⟩
    .all [(LandRegisterTransactions.dispositionProtectionRule p).guard,
      match tick f.completion with
      | some atTime => restraint.guard "Beschränkung in der hier erfassten Zeitspanne" refs fun r =>
          .check "Beschränkung war spätestens bei Vollzug des Formwechsels eingetreten" (r.observation.atTime ≤ atTime)
      | none => gap "Vollzug des Formwechsels zum Verhältnis der Verfügungsbeschränkung" refs]
  | .unknown => gap "Für den Formwechsel erhebliche Verfügungsbeschränkungen sind noch nicht vollständig beurteilt" refs
  | .disputed => premise "Beschränkung der Verfügungsbefugnis beim Formwechsel ist streitig" .disputed refs

def conversionRules (f : FormConversion) : List (Branch String) :=
  let subject := f.security.mortgage.id
  let refs := [if f.targetSecurity then ordinaryToSecuritySource else securityToOrdinarySource]
  let names := if f.targetSecurity then ("ordinary-into-security", "Sicherungshypothek") else ("security-into-ordinary", "gewöhnliche Hypothek")
  let content := LandRegisterTransactions.contentChangeWithThirdRightsRule f.transaction f.independentThirdBurdens
  let formerDesignation := match f.fromForm with
    | .securityAsDesignated security => security.designation.guard "Frühere Eintragung der Sicherungsform" refs (fun d =>
        timing "Die frühere Sicherungsform bestand vor Vollzug des Formwechsels" refs d.entered f.completion before)
    | _ => Guard.top
  [branch ("1186-mortgage-may-convert-" ++ names.1) refs subject
    s!"Diese Hypothek kann in eine {names.2} umgewandelt werden." f.scope,
   branch ("1186-mortgage-converted-" ++ names.1) (refs ++ [LandRegisterTransactions.contentSource]) subject
    s!"Die Hypothek ist durch die konkret zugeordnete wirksame Änderung als {names.2} ausgestaltet."
    (.all [f.scope, content.guard, f.restrictionGuard, formerDesignation,
      timing "Die Hypothek bestand bereits vor der vollzogenen Änderung ihrer Rechtsform" refs f.security.began f.completion before,
      tiedTick f.completion content.eventAt "Wirksamkeitszeit ist dieselbe Zeit des belegten Formwechsels" refs,
      premise "Das Grundbuch weist die rechtlich erforderliche Art des vollzogenen Formwechsels aus"
        f.destinationLegallyDescribedAtRegistration refs]) (tick f.completion)]

inductive NeighborRank where
  | prior | equal | later | unknown | disputed
  deriving Repr

structure ConversionNeighbor where
  right : String
  person : String
  parcel : String
  givenMortgage : String
  rank : NeighborRank := .unknown
  actualRightAndRelativeRankLegallyDetermined : Evidence := .unknown
  deriving Repr

def conversionNeighborRule (f : FormConversion) (right : ConversionNeighbor) : Branch String :=
  let m := f.security.mortgage
  let refs := [rankConsentNotNeededSource]
  let rank := match right.rank with
    | .equal | .later => Guard.top
    | .prior => .bottom
    | .unknown => gap "Rechtlich einschlägiger Rang der weiteren Belastung" refs
    | .disputed => premise "Rang der weiteren Belastung ist streitig" .disputed refs
  branch "1186-equal-or-lower-ranked-party-need-not-consent-as-such" refs right.right
    "Die Zustimmung des gleich- oder nachrangig Berechtigten ist allein aus dieser Rangstellung für den Formwechsel entbehrlich."
    (.all [f.scope, .check "Weitere Belastung betrifft dasselbe Grundstück und genau den Rang zur umgewandelten Hypothek"
        (!right.right.isEmpty && right.right != m.id && !right.person.isEmpty && right.parcel == m.land.id && right.givenMortgage == m.id),
      rank, premise "Recht und Rang sind im Anwendungsbereich der konkret einschlägigen Umwandlung belegt"
        right.actualRightAndRelativeRankLegallyDetermined refs])

inductive InstrumentKind where
  | bearerBond | billOfExchange | otherEndorseable | other | unknown | disputed
  deriving Repr

structure InstrumentMortgage where
  mortgage : MortgageRef
  paper : String
  issuer : String
  kind : InstrumentKind := .unknown
  sameClaimArisesOutOfPaper : Evidence := .unknown
  paperClassLegallyEstablished : Evidence := .unknown
  otherwiseEffectivelyConstituted : Evidence := .unknown
  deriving Repr

def InstrumentMortgage.instrumentGuard (f : InstrumentMortgage) : Guard :=
  let refs := [instrumentsOnlySecuritySource]
  .all [f.mortgage.guard, .check "Urkunde und Aussteller sind bestimmt" (!f.paper.isEmpty && !f.issuer.isEmpty),
    premise "Gesicherte Forderung entsteht aus genau dieser Urkunde und ist ihr eindeutig zugeordnet" f.sameClaimArisesOutOfPaper refs,
    premise "Urkundenart ist für diese konkrete Forderung rechtlich festgestellt" f.paperClassLegallyEstablished refs,
    match f.kind with
    | .bearerBond | .billOfExchange | .otherEndorseable => .top
    | .other => .bottom
    | .unknown => gap "Urkunde ist Inhaberschuldverschreibung, Wechsel oder ein durch Indossament übertragbares Papier" refs
    | .disputed => premise "Urkundenart ist streitig" .disputed refs]

def InstrumentMortgage.scope (f : InstrumentMortgage) : Guard :=
  .all [f.instrumentGuard,
    premise "Die Hypothek ist unabhängig von der besonderen Artbezeichnung für genau diese Forderung wirksam bestellt"
      f.otherwiseEffectivelyConstituted [instrumentsDeemedSecuritySource]]

def instrumentMortgageRules (f : InstrumentMortgage) : List (Branch String) :=
  let m := f.mortgage
  [branch "1187-only-security-mortgage-can-secure-these-instrument-claims" [instrumentsOnlySecuritySource] m.id
      "Für die nachgewiesene Forderung aus der bezeichneten Urkunde kann nur eine Sicherungshypothek bestellt werden."
      f.instrumentGuard,
   branch "1187-instrument-mortgage-deemed-security-without-designation" [instrumentsDeemedSecuritySource] m.id
      "Die wirksam bestellte Hypothek für diese Urkundenforderung gilt kraft Gesetzes als Sicherungshypothek."
      f.scope,
   branch "1187-security-mortgage-for-instrument-excludes-mortgage-letter"
      [instrumentsDeemedSecuritySource, MortgageReplacementAndSecurity.noSecurityLetterSource] m.id
      "Bei dieser Sicherungshypothek ist die Erteilung eines Hypothekenbriefs ausgeschlossen. Die Inhaberschuldverschreibung bleibt eine eigenständige Urkunde."
      f.scope,
   branch "1187-does-not-apply-book-assignment-form-of-1154-paragraph-3" [instrumentsTransferExceptionSource] m.id
      "Die Vorschrift des § 1154 Absatz 3 über die Abtretung bei ausgeschlossener Brieferteilung findet hier keine Anwendung."
      f.scope,
   branch "1187-instrument-mortgage-not-subject-to-1179a-1179b-deletion-claim" [instrumentsDeletionExceptionSource] m.id
      "Für diese Hypothek besteht kein gesetzlicher Löschungsanspruch nach §§ 1179a und 1179b."
      f.scope]

private def InstrumentMortgage.isBearerBond (f : InstrumentMortgage) : Guard :=
  match f.kind with
  | .bearerBond => Guard.top
  | .unknown => gap "Die konkrete Urkunde ist als Inhaberschuldverschreibung einzuordnen" [bearerCreationSource]
  | .disputed => premise "Urkundenart als Inhaberschuldverschreibung ist streitig" .disputed [bearerCreationSource]
  | _ => .bottom

structure BearerDeclaration where
  mortgage : String
  claim : String
  paper : String
  owner : String
  registry : String
  received : Observation := .unknown
  ownerAtDeclaration : Evidence := .unknown
  actualDeclarationToEstablishMortgage : Evidence := .unknown
  declarationBindingAtOffice : Evidence := .unknown
  deriving Repr

structure BearerMortgageCreation where
  id : String
  context : InstrumentMortgage
  registry : String
  competentRegistry : Evidence := .unknown
  declaring : BearerDeclaration
  registration : Record LandRegisterTransactions.RegisterRecord := {}
  completed : Observation := .unknown
  otherwiseLegalEstablishmentConditions : Evidence := .unknown
  declarationStillOperativeAtCompletion : Evidence := .unknown
  restrictions : ConversionRestriction := .unknown
  deriving Repr

private def BearerMortgageCreation.matter (f : BearerMortgageCreation) : LandRegisterTransactions.Matter :=
  let m := f.context.mortgage
  ⟨f.id, m.land.id, f.declaring.owner, m.creditor, f.registry, f.competentRegistry, m.asOf.tick?.getD 0⟩

def BearerMortgageCreation.declarationGuard (f : BearerMortgageCreation) : Guard :=
  let m := f.context.mortgage
  let d := f.declaring
  let refs := [bearerCreationSource]
  .all [f.context.instrumentGuard, f.context.isBearerBond, f.matter.identified,
    .check "Bestellungserklärung ist dem zuständigen Grundbuchamt zugegangen und bezeichnet dieselbe Hypothek sowie genau die Forderung aus der Urkunde"
      (d.mortgage == m.id && d.claim == m.securedClaim && d.paper == f.context.paper && d.registry == f.registry),
    d.received.seen m.asOf "Einseitige Erklärung des Eigentümers ist beim Grundbuchamt abgegeben" refs,
    premise "Diese Person ist beim Eintritt der rechtlich maßgeblichen Erklärung Eigentümer des belasteten Grundstücks"
      d.ownerAtDeclaration refs,
    premise "Die wirksame Erklärung gegenüber dem Amt bestellt die Hypothek in der für diese Urkunde bezeichneten Weise"
      d.actualDeclarationToEstablishMortgage refs]

private def BearerMortgageCreation.protected (f : BearerMortgageCreation) : Guard :=
  let d := f.declaring
  let m := f.context.mortgage
  let refs := [bearerProtectionSource, LandRegisterTransactions.restrictionSource]
  match f.restrictions with
  | .intervening application limitation cancelled =>
    limitation.guard "Einschlägige Verfügungsbeschränkung nach Eigentümererklärung" refs fun restriction =>
      .all [restriction.observation.observed f.matter.asOf "Rechtlich erhebliche Verfügungsbeschränkung ist eingetreten" refs,
        .check "Beschränkung betrifft die konkrete Bestellung und die erklärende Eigentümerperson"
          (restriction.matter == f.id && restriction.restrictedPerson == d.owner),
        premise "Beschränkung gilt im Übrigen für gerade diese Verfügung" restriction.affectsThisDisposition refs,
        match tick d.received, tick f.completed with
        | some declaration, some complete => .check "Bindende Erklärung geht der Verfügungsbeschränkung voraus und diese liegt vor oder bei Vollzug"
            (declaration < restriction.observation.atTime && restriction.observation.atTime ≤ complete)
        | _, _ => gap "Zeitlicher Zusammenhang von bindender Erklärung, Beschränkung und Vollzug" refs,
        premise "Erklärung ist im maßgeblichen Zeitpunkt vor der Beschränkung bereits rechtlich bindend" d.declarationBindingAtOffice refs,
        .deny (premise "Bindende Erklärung war vor der Beschränkung bereits erloschen" cancelled refs),
        application.guard "Einschlägiger Antrag zur Eintragung vor der Beschränkung" refs fun a => .all [
          a.observation.observed f.matter.asOf "Antrag auf Eintragung dieser Hypothek beim Grundbuchamt" refs,
          .check "Der richtige Eintragungsantrag liegt vor Eintritt der Verfügungsbeschränkung"
            (a.matter == f.id && a.registry == f.registry && a.action == .entry && a.observation.atTime < restriction.observation.atTime),
          premise "Diese Antragstellung ist verfahrensrechtlich einschlägig" a.effectiveApplication refs],
        .check "Zeitbezug des berechtigten Grundstücks ist in der Ereignisakte dargestellt" m.asOf.tick?.isSome]
  | .excluded _ => .bottom
  | .unknown => gap "Einschlägige nachträgliche Verfügungsbeschränkung bei der Bestellung für diese Inhaberschuldverschreibung" refs
  | .disputed => premise "Verfügungsbeschränkung bei der Bestellung ist streitig" .disputed refs

def bearerCreationRules (f : BearerMortgageCreation) : List (Branch String) :=
  let m := f.context.mortgage
  let refs := [bearerCreationSource, bearerProtectionSource]
  let completed := do
    let declaration ← tick f.declaring.received
    let register ← f.registration.selected.map (·.observation.atTime)
    pure (max declaration register)
  let gate := match f.restrictions with
    | .excluded verified => comprehensive "Rechtlich erhebliche Verfügungsbeschränkungen beim Vollzug sind ausgeschlossen" verified refs
    | _ => f.protected
  let final := Guard.all [f.declarationGuard, gate,
    LandRegisterTransactions.matchingRegisterRecord f.registration f.matter .entry f.matter.asOf bearerCreationSource,
    tiedTick f.completed completed "Der Wirksamkeitseintritt wird dem Vorliegen von Erklärung und Eintragung zugeordnet" refs,
    premise "Die konkrete Bestellung erfüllt die sonstigen Voraussetzungen" f.otherwiseLegalEstablishmentConditions refs,
    premise "Die einseitige Erklärung besteht beim Vollzug beider Voraussetzungen rechtlich fort" f.declarationStillOperativeAtCompletion refs]
  [branch "1188-bearer-mortgage-owner-declaration-received-by-registry" [bearerCreationSource] m.id
    "Die nach § 1188 erforderliche einseitige Erklärung des Eigentümers ist dem zuständigen Grundbuchamt gegenüber abgegeben."
    f.declarationGuard (tick f.declaring.received),
   branch "1188-bearer-mortgage-constituted-by-owner-declaration-and-entry" [bearerCreationSource] m.id
    "Die Hypothek für die Forderung aus dieser Inhaberschuldverschreibung ist durch Eigentümererklärung und Eintragung bestellt."
    final (tick f.completed),
   branch "1188-bearer-mortgage-protected-by-878" [bearerProtectionSource] m.id
    "Die bindende und bereits angemeldete Erklärung des Eigentümers ist gegen die konkrete spätere Verfügungsbeschränkung geschützt."
    (.all [f.declarationGuard, f.protected])]

inductive PresentationAction where
  | presentedToIssuer (issuer : String) (legallyPresentedForRedemption : Evidence)
  | broughtBeforeCourt (courtCase : String) (legallyAssertedClaim : Evidence)
  | other | unknown | disputed
  deriving Repr

structure BondPresentation where
  id : String
  paper : String
  claim : String
  occurred : Observation := .unknown
  manner : PresentationAction := .unknown
  deriving Repr

structure PresentationWindow where
  id : String
  paper : String
  claim : String
  earliestRelevant : Moment
  firstTooLate : Moment
  boundaryLegallyDeterminedUnder801And802 : Evidence := .unknown
  deriving Repr

structure PresentationHistory where
  included : List BondPresentation := []
  examinedThrough : Observation := .unknown
  completeForPaperAndWindow : Evidence := .unknown
  deriving Repr

structure BondLimitationFinding where
  window : String
  paper : String
  claim : String
  occurred : Observation := .unknown
  legalLimitationEstablished : Evidence := .unknown
  deriving Repr

structure BearerExclusion where
  mortgage : InstrumentMortgage
  ordinary : MortgageDispositionAndExclusion.LongExclusion
  presentation : PresentationWindow
  history : PresentationHistory
  limitation : Option BondLimitationFinding := none
  deriving Repr

private def BearerExclusion.scope (f : BearerExclusion) : Guard :=
  let m := f.mortgage.mortgage
  let d := f.ordinary.matter.property.mortgage
  let w := f.presentation
  let refs := [bearerPresentationDeadlineSource]
  .all [f.mortgage.scope, f.mortgage.isBearerBond,
    .check "Die Uhr aus § 801 und das Aufgebot aus § 1170 betreffen genau diese Inhaberschuldverschreibung und Hypothek"
      (!w.id.isEmpty && w.paper == f.mortgage.paper && w.claim == m.securedClaim && d.id == m.id &&
        d.land.id == m.land.id && d.securedClaim == m.securedClaim && same d.asOf m.asOf),
    .check "Ende der ermittelten Vorlegungsfrist liegt nach dem Beginn" (before w.earliestRelevant w.firstTooLate),
    premise "Die Grenze der Vorlegungsfrist ist für dieselbe Urkunde einschließlich einer etwaigen besonderen Fristbestimmung und Hemmung nach §§ 801 und 802 rechtlich ermittelt"
      w.boundaryLegallyDeterminedUnder801And802 refs]

private def BearerExclusion.presentationAt (f : BearerExclusion) (p : BondPresentation) (review : Moment) : Guard :=
  let w := f.presentation
  let refs := [bearerLimitationSource]
  if p.paper != w.paper || p.claim != w.claim then .bottom else
  .all [.check "Vorlegung oder gerichtliche Geltendmachung ist konkret bezeichnet" !p.id.isEmpty,
    p.occurred.seen review "Vorlegung oder gerichtliche Geltendmachung ist mit tatsächlichem Zeitpunkt beobachtet" refs,
    timeTest p.occurred "Zeitpunkt im Bezug zur eindeutig abgegrenzten Vorlegungsfrist" refs fun time =>
      .check "Rechtlich zählende Handlung erfolgt innerhalb der Vorlegungsfrist" (w.earliestRelevant.noLaterThan time && before time w.firstTooLate),
    match p.manner with
    | .presentedToIssuer issuer effective => .all [
        .check "Vorlegung betrifft den konkret bestimmten Aussteller" (issuer == f.mortgage.issuer),
        premise "Diese Urkunde ist diesem Aussteller im rechtlich einschlägigen Sinn zur Einlösung vorgelegt" effective refs]
    | .broughtBeforeCourt docket effective => .all [
        .check "Verfahren zur gerichtlichen Geltendmachung des Anspruchs aus der Urkunde ist bezeichnet" !docket.isEmpty,
        premise "Anspruch aus dieser Urkunde ist in diesem Verfahren rechtlich wirksam gerichtlich geltend gemacht" effective refs]
    | .other => .bottom
    | .unknown => gap "Vorlegung beim Aussteller oder gerichtliche Geltendmachung der zugehörigen Urkundenforderung" refs
    | .disputed => premise "Vorlegung oder gerichtliche Geltendmachung der Urkunde ist streitig" .disputed refs]

private def BearerExclusion.timelyPresentation (f : BearerExclusion) (review : Moment) : Guard :=
  let w := f.presentation
  let refs := [bearerLimitationSource]
  let unmatched := match f.history.examinedThrough with
    | .occurred through =>
      if w.firstTooLate.noLaterThan through && through.noLaterThan review then
        match f.history.completeForPaperAndWindow with
        | .yes => Evidence.no
        | .disputed => .disputed
        | _ => .unknown
      else .unknown
    | .disputed => .disputed
    | _ => .unknown
  .any (premise "Eine weitere rechtzeitige Handlung ist nach vollständiger Erhebung des Vorlegungsverlaufs belegt oder ausgeschlossen"
    unmatched refs :: f.history.included.map (fun p => f.presentationAt p review))

private def BearerExclusion.limitationAt (f : BearerExclusion) (review : Moment) : Guard :=
  let w := f.presentation
  let refs := [bearerLimitationSource]
  match f.limitation with
  | none => gap "Bei rechtzeitiger Vorlegung oder Klage ist der eingetretene Verjährungsbefund gesondert erforderlich" refs
  | some l => if l.paper != w.paper || l.claim != w.claim || l.window != w.id then
        gap "Verjährungsbefund betrifft diese Urkunde und dieselbe Vorlegungsfrist noch nicht" refs
      else .all [l.occurred.seen review "Verjährung der bezeichneten Urkundenforderung ist eingetreten" refs,
        timing "Verjährungsbefund zu dieser Vorlegungsfrist liegt frühestens nach Ablauf der Frist" refs
          (.occurred w.firstTooLate) l.occurred Moment.noLaterThan,
        premise "Materielle Verjährung einschließlich etwaiger Hemmung und weiterer Auswirkungen ist für diese Forderung nachgewiesen"
          l.legalLimitationEstablished refs]

def BearerExclusion.extraAt (f : BearerExclusion) (review : Moment) : Guard :=
  .all [f.scope, .check "Vorlegungsfrist ist beim zugeordneten Prüfzeitpunkt verstrichen" (f.presentation.firstTooLate.noLaterThan review),
    .any [.deny (f.timelyPresentation review), f.limitationAt review]]

def bearerExclusionRules (f : BearerExclusion) (r : MortgageDispositionAndExclusion.ExclusionResolution) : List (Branch String) :=
  let review := f.ordinary.matter.review
  let subject := f.ordinary.matter.id
  let refs := [bearerPresentationDeadlineSource, bearerLimitationSource]
  let base := Guard.all [f.scope, f.ordinary.eligible]
  let elapsed := Guard.check "Maßgeblicher Zeitabschnitt der Vorlegungsfrist ist abgelaufen" (f.presentation.firstTooLate.noLaterThan review)
  let limitation := f.limitationAt review
  let matched := f.timelyPresentation review
  let direct := [branch "1188-1170-eligibility-after-bond-presentation-period" [bearerPresentationDeadlineSource] subject
      "Die Ausschließung nach § 1170 setzt bei dieser Inhaberschuldverschreibung den Ablauf der Vorlegungsfrist voraus."
      (.all [base, elapsed]) (review.tick?),
    branch "1188-timely-presentation-requires-limitation-for-exclusion" [bearerLimitationSource] subject
      "Wegen rechtzeitiger Vorlegung oder gerichtlicher Geltendmachung kann der Gläubiger erst nach Eintritt der Verjährung ausgeschlossen werden."
      (.all [base, matched]) (review.tick?),
    branch "1188-bearer-creditor-eligible-in-1170-proceeding" refs subject
      "Der unbekannte Gläubiger dieser Inhaberschuldverschreibung kann im konkret geprüften § 1170-Verfahren unter den zusätzlichen Schranken ausgeschlossen werden."
      (.all [f.ordinary.eligible, f.extraAt review]) (review.tick?),
    branch "1188-1170-limitation-barrier-after-timely-act-is-passed" [bearerLimitationSource] subject
      "Im Fall der rechtzeitigen Vorlegung oder Klage ist auch der zusätzliche Verjährungsbefund rechtlich eingetreten."
      (.all [base, elapsed, matched, limitation]) (f.limitation.bind (fun l => tick l.occurred))]
  direct ++ (MortgageDispositionAndExclusion.longExclusionRules f.ordinary r).filterMap fun finding =>
    if !finding.sources.contains MortgageDispositionAndExclusion.exclusionOwnerSource then none else
    let allowed := timeTest r.resolved "Zeitpunkt der tatsächlichen Ausschließung ist für die § 1188-Prüfung belegt" refs f.extraAt
    let guarded := Guard.all [finding.guard, allowed]
    some (branch ("1188-conditioned-" ++ finding.id) (refs ++ finding.sources) finding.subject finding.outcome guarded finding.eventAt)

inductive RepresentativeDisposition where
  | releaseWhole | releasePart | changeRank | changeContent
  deriving BEq, Repr

structure RegisteredDispositionPower where
  id : String
  act : RepresentativeDisposition
  exactStatutoryOrContractualScope : Evidence := .unknown
  deriving Repr

structure RegisteredRepresentative where
  appointment : String
  mortgage : String
  parcel : String
  registry : String
  person : String
  entered : Observation := .unknown
  legalEntryMatchesAppointment : Evidence := .unknown
  deriving Repr

structure InstrumentRepresentative where
  context : InstrumentMortgage
  id : String
  representative : String
  registry : String
  appointmentAct : Observation := .unknown
  appointmentOtherwiseLegallyValid : Evidence := .unknown
  registerEntry : Record RegisteredRepresentative := {}
  dispositionPowers : List RegisteredDispositionPower := []
  listOfDispositionPowersComplete : Evidence := .unknown
  authorisedToRepresentForPursuit : Evidence := .unknown
  deriving Repr

def InstrumentRepresentative.proposal (f : InstrumentRepresentative) : Guard :=
  let refs := [representativeRegistrationSource]
  .all [f.context.scope, .check "Vertreter, Vorgang und zuständiges Grundbuchamt sind bestimmt"
      (!f.id.isEmpty && !f.representative.isEmpty && !f.registry.isEmpty),
    f.appointmentAct.seen f.context.mortgage.asOf "Vertreterbestellung für den jeweiligen Gläubiger ist erklärt" refs,
    premise "Die Vertreterbestellung zu genau dieser Hypothek erfüllt die übrigen rechtlichen Voraussetzungen"
      f.appointmentOtherwiseLegallyValid refs]

def InstrumentRepresentative.registered (f : InstrumentRepresentative) : Guard :=
  let m := f.context.mortgage
  let refs := [representativeRegistrationSource]
  .all [f.proposal,
    f.registerEntry.guard "Registervollzug zur konkreten Vertreterbestellung" refs fun record => .all [
      .check "Bestellung und Vertreter betreffen die identische Hypothek am selben Grundstück"
        (record.appointment == f.id && record.mortgage == m.id && record.parcel == m.land.id &&
          record.registry == f.registry && record.person == f.representative),
      record.entered.seen m.asOf "Vertreterbestellung ist tatsächlich im Grundbuch eingetragen" refs,
      timing "Die auf diese Bestellung bezogene Eintragung erfolgt bei oder nach der Bestellhandlung"
        refs f.appointmentAct record.entered Moment.noLaterThan,
      premise "Registereintrag entspricht rechtlich der konkreten Vertreterbestellung" record.legalEntryMatchesAppointment refs]]

private def InstrumentRepresentative.at (f : InstrumentRepresentative) (t : Observation) (stillInOffice : Evidence)
    (refs : List String) : Guard :=
  .all [f.registered, t.seen f.context.mortgage.asOf "Rechtlich einschlägiger Bezugsvorgang ist zeitlich festgestellt" refs,
    f.registerEntry.guard "Wirksamkeitszeit derselben eingetragenen Vertreterbestellung" refs (fun i =>
      timing "Vertreterbestellung war beim rechtlichen Bezugsvorgang bereits im Register vollzogen"
        refs i.entered t Moment.noLaterThan),
    premise "Bestellung dieser Person für dieselbe Hypothek gilt im maßgeblichen Zeitpunkt fort" stillInOffice refs]

private def InstrumentRepresentative.scopeOfPower (f : InstrumentRepresentative) (id : String) (act : RepresentativeDisposition)
    (refs : List String) : Guard :=
  match f.dispositionPowers.filter (·.id == id) with
  | [r] => .all [.check "Die bezeichnete Befugnis erfasst genau diese konkrete Art der Verfügung" (!id.isEmpty && r.act == act),
      premise "Die untersuchte Befugnis liegt im rechtlich bestimmten Umfang für diesen Vertreter vor"
        r.exactStatutoryOrContractualScope refs]
  | [] => .deny (comprehensive "Die gesamten für diese Bestellung erteilten Verfügungsbefugnisse sind erfasst"
      f.listOfDispositionPowersComplete refs)
  | _ => premise "Befugnis ist in verschiedenen Zulassungsbelegen mit derselben Kennung streitig" .disputed refs

structure RepresentativeAct where
  appointment : String
  mortgage : String
  byRepresentative : String
  effectiveForCreditor : String
  act : Observation := .unknown
  activeAppointmentAtAct : Evidence := .unknown
  actualCreditorAtAct : Evidence := .unknown
  laterCreditorObtainedPosition : Observation := .unknown
  successorOfSameMortgage : Evidence := .unknown
  disposition : Option (String × RepresentativeDisposition) := none
  dispositionActuallyPerformedAndOtherwiseEffective : Evidence := .unknown
  exactPursuitInCoveredScope : Evidence := .unknown
  deriving Repr

def representativeRules (f : InstrumentRepresentative) (a : RepresentativeAct) : List (Branch String) :=
  let m := f.context.mortgage
  let refs := [representativeDispositionsSource, representativeEnforcementSource]
  let identity := Guard.all [f.at a.act a.activeAppointmentAtAct refs,
    .check "Vertretungsakt gehört zu genau dieser Bestellung, Hypothek, Vertreterperson und bezeichneten Gläubigerstellung"
      (a.appointment == f.id && a.mortgage == m.id && a.byRepresentative == f.representative && !a.effectiveForCreditor.isEmpty)]
  let disposition := match a.disposition with
    | some (id, act) => f.scopeOfPower id act refs
    | none => gap "Konkret zu prüfende Verfügung aus dem bezeichneten Aufgabenkatalog" refs
  let enters := f.registerEntry.selected.bind (fun x => tick x.entered)
  let effectForSuccessor := do
    let act ← tick a.act
    let successor ← tick a.laterCreditorObtainedPosition
    pure (max act successor)
  let succession := Guard.all [
    a.laterCreditorObtainedPosition.seen m.asOf "Die spätere Gläubigerstellung ist tatsächlich eingetreten" refs,
    f.registerEntry.guard "Bekannter Registervollzug zum zeitlichen Bezug der späteren Gläubigerstellung" refs (fun i =>
      timing "Die spätere Gläubigerstellung liegt nach dem wirksamen Registervollzug der Bestellung"
        refs i.entered a.laterCreditorObtainedPosition before),
    premise "Die bezeichnete Person ist in die Gläubigerstellung derselben Hypothek nachgerückt"
      a.successorOfSameMortgage refs]
  [branch "1189-appointment-possible-for-successive-mortgage-creditors" [representativeDispositionsSource] m.id
      "Für die jeweiligen Gläubiger dieser Hypothek kann ein Vertreter mit rechtlich bestimmtem Aufgabenkreis eingesetzt werden."
      f.context.scope,
   branch "1189-representative-appointment-effective-after-registration" [representativeRegistrationSource] m.id
      "Die Vertreterbestellung ist nach nachgewiesener Eintragung im Grundbuch wirksam."
      f.registered enters,
   branch "1189-specific-disposition-within-representative-power" [representativeDispositionsSource] m.id
      "Der eingetragene Vertreter ist zur konkret umfassten Verfügung über diese Hypothek befugt."
      (.all [identity, disposition]) (tick a.act),
   branch "1189-representative-disposition-also-operates-for-and-against-later-creditor" [representativeDispositionsSource] m.id
      "Die rechtlich umfasste Verfügung des Vertreters wirkt für und gegen den nachweislich späteren Gläubiger im konkret bezeichneten Vorgang."
      (.all [identity, disposition, succession, premise "Die umfasste Verfügung wurde tatsächlich vorgenommen und ist im Übrigen wirksam"
        a.dispositionActuallyPerformedAndOtherwiseEffective refs]) effectForSuccessor,
   branch "1189-represents-current-creditor-in-mortgage-pursuit" [representativeEnforcementSource] m.id
      "Der Vertreter darf den jeweiligen Gläubiger bei der geprüften Geltendmachung der konkret zugeordneten Hypothek vertreten."
      (.all [identity, premise "Die vertretene Person ist beim einschlägigen Vorgang tatsächlich jeweiliger Gläubiger" a.actualCreditorAtAct refs,
        premise "Befugnis zur Vertretung bei der Geltendmachung ist im Auftrag enthalten" f.authorisedToRepresentForPursuit refs,
        premise "Konkrete Geltendmachung ist genau dieser Hypothek und diesem Aufgabenkreis zugeordnet"
          a.exactPursuitInCoveredScope refs]) (tick a.act)]

structure OwnerDemandToRepresentative where
  appointment : String
  mortgage : String
  owner : String
  requestedPower : String
  act : RepresentativeDisposition
  requested : Observation := .unknown
  actualOwnerAtDemand : Evidence := .unknown
  representativeStillAppointed : Evidence := .unknown
  rightAgainstMortgageCreditorEstablished : Evidence := .unknown
  deriving Repr

def ownerDemandFromRepresentativeRule (f : InstrumentRepresentative) (d : OwnerDemandToRepresentative) : Branch String :=
  let m := f.context.mortgage
  let refs := [representativeOwnerDemandSource]
  branch "1189-owner-may-demand-a-covered-disposition-from-appointed-representative" refs m.id
    "Der Eigentümer kann die Vornahme dieser Verfügung unmittelbar vom eingetragenen Vertreter verlangen."
    (.all [f.at d.requested d.representativeStillAppointed refs,
      .check "Verlangen betrifft genau diese Bestellung, Hypothek und eine bezeichnete Eigentümerperson"
        (d.appointment == f.id && d.mortgage == m.id && !d.owner.isEmpty),
      premise "Diese Person ist beim Verlangen Eigentümer des belasteten Grundstücks" d.actualOwnerAtDemand refs,
      premise "Eigentümer kann gerade diese Verfügung über die Hypothek vom Gläubiger beanspruchen"
        d.rightAgainstMortgageCreditorEstablished refs,
      f.scopeOfPower d.requestedPower d.act refs]) (tick d.requested)

structure RegisteredMaximum where
  mortgage : String
  parcel : String
  registry : String
  maximum : Money
  registeredAt : Observation := .unknown
  registeredAmountSpecifiesMaximum : Evidence := .unknown
  deriving Repr

structure MaximumMortgage where
  id : String
  land : Possession.Thing
  owner : String
  beneficiary : String
  registry : String
  asOf : Moment
  maximum : Money
  applicableNorm : Evidence := .unknown
  furtherDeterminationOfClaimReserved : Evidence := .unknown
  otherwiseLegallyConstituted : Evidence := .unknown
  entry : Record RegisteredMaximum := {}
  deriving Repr

def MaximumMortgage.proposed (f : MaximumMortgage) : Guard :=
  let refs := [maximumScopeSource]
  .all [f.land.identified, f.land.isKind .land maximumScopeSource,
    .check "Grundstück, Hypothekenposition, Begünstigter, Eigentümer und bezifferter positiver Haftungshöchstbetrag sind bezeichnet"
      (!f.id.isEmpty && !f.owner.isEmpty && !f.beneficiary.isEmpty && !f.registry.isEmpty && f.maximum.positive),
    premise "Gepinnter Wortlaut passt zur rechtlich bestimmten Fallzeit und Rechtsfrage" f.applicableNorm refs,
    premise "Die Bestimmung der gesicherten Forderung bleibt jenseits der Haftungsgrenze in der geregelten Weise vorbehalten"
      f.furtherDeterminationOfClaimReserved refs]

def MaximumMortgage.label (f : MaximumMortgage) : Guard :=
  let refs := [maximumEntrySource]
  f.entry.guard "Eintragung des bestimmten Höchstbetrags" refs (fun s => .all [
    .check "Beschränkter Haftungsbetrag ist für dieselbe Hypothek am selben Grundstück mit exakt demselben Betrag eingetragen"
      (s.mortgage == f.id && s.parcel == f.land.id && s.registry == f.registry && s.maximum == f.maximum),
    s.registeredAt.seen f.asOf "Der für diese Hypothek maßgebliche Registereintrag ist erfolgt" refs,
    premise "Eintragung bestimmt gerade den Höchstbetrag der Grundstückshaftung" s.registeredAmountSpecifiesMaximum refs])

def MaximumMortgage.scope (f : MaximumMortgage) : Guard :=
  .all [f.proposed, f.label, premise "Höchstbetragsbestellung ist für genau diese Hypothek im Übrigen wirksam"
    f.otherwiseLegallyConstituted [maximumScopeSource]]

def maximumMortgageRules (f : MaximumMortgage) : List (Branch String) :=
  let time := f.entry.selected.bind (fun e => tick e.registeredAt)
  [branch "1190-maximum-liability-may-be-set-with-claim-reserved" [maximumScopeSource] f.id
    s!"Die Hypothek kann auf einen Haftungshöchstbetrag von {moneyText f.maximum} beschränkt und die weitere Forderungsfeststellung vorbehalten werden."
    f.proposed,
   branch "1190-maximum-liability-amount-is-entered" [maximumEntrySource] f.id
    "Der bei dieser Hypothek maßgebliche Höchstbetrag bezeichnet im Grundbuch den Haftungsrahmen."
    (.all [f.proposed, f.label]) time,
   branch "1190-maximum-mortgage-deemed-security" [maximumDeemedSecuritySource] f.id
    "Die wirksam bestellte Höchstbetragshypothek gilt kraft Gesetzes als Sicherungshypothek."
    f.scope time]

inductive MaximumInterest where
  | bearsInterest (interest : Money) (legallyAssessedForClaim : Evidence)
  | interestFree (legallyDoesNotBearInterest : Evidence)
  | unknown | disputed
  deriving Repr

structure MaximumClaimAssessment where
  mortgage : String
  claim : String
  principal : Money
  amountAlreadyIndependentlyDetermined : Evidence := .unknown
  claimCoversRightfulSecuredSlice : Evidence := .unknown
  interest : MaximumInterest := .unknown
  deriving Repr

def cappedUnits (cap principal interest : Nat) : Nat := min cap (principal + interest)

theorem cappedUnitsDoesNotExceedCapOrDebt (cap principal interest : Nat) :
    cappedUnits cap principal interest ≤ cap ∧ cappedUnits cap principal interest ≤ principal + interest :=
  ⟨Nat.min_le_left _ _, Nat.min_le_right _ _⟩

private def MaximumClaimAssessment.scope (a : MaximumClaimAssessment) (f : MaximumMortgage) (refs : List String) : Guard :=
  .all [.check "Forderung und Betrag sind derselben Höchstbetragshypothek und derselben Geldeinheit zugeordnet"
      (a.mortgage == f.id && !a.claim.isEmpty && a.principal.currencyUnit == f.maximum.currencyUnit),
    premise "Diese Forderung gehört zum rechtlich maßgeblichen Haftungsausschnitt der Höchstbetragshypothek"
      a.claimCoversRightfulSecuredSlice refs,
    premise "Hauptforderung ist für die Berechnung rechtlich eigenständig festgestellt"
      a.amountAlreadyIndependentlyDetermined refs]

def maximumClaimRules (f : MaximumMortgage) (a : MaximumClaimAssessment) : List (Branch String) :=
  let refs := [maximumIncludesInterestSource]
  let common := Guard.all [f.scope, a.scope f refs]
  let (amount, interest, interestBearing) := match a.interest with
    | .bearsInterest money checked => (some money.units, .all [
        .check "Zinsen und Forderung sind in derselben Geldeinheit wie die eingetragene Höchstgrenze bestimmt"
          (money.currencyUnit == f.maximum.currencyUnit),
        premise "Die für diese Forderung rechtlich maßgeblichen Zinsen sind beziffert" checked refs], Guard.top)
    | .interestFree checked => (some 0, premise "Die bezeichnete gesicherte Forderung ist rechtlich zinsfrei" checked refs, .bottom)
    | .unknown => (none, gap "Verzinsung und Betrag der für die Forderung maßgeblichen Zinsen" refs, .top)
    | .disputed => (none, premise "Verzinsung oder Betrag der maßgeblichen Zinsen sind streitig" .disputed refs, .top)
  let summed := match amount with
    | some interest => s!"{cappedUnits f.maximum.units a.principal.units interest} {f.maximum.currencyUnit}"
    | none => "der zu ermittelnde Höchstbetragsausschnitt"
  [branch "1190-interest-counts-toward-the-registered-maximum" refs f.id
    s!"Die Zinsen werden in den Haftungshöchstbetrag eingerechnet. Aus Hauptforderung und Zinsen ist der haftende Ausschnitt {summed}."
    (.all [common, interest, interestBearing]),
   branch "1190-land-securing-this-claim-inside-maximum" [maximumScopeSource, maximumIncludesInterestSource] f.id
    s!"Die belegte Hauptforderung und gegebenenfalls Zinsen sind in Höhe des Haftungsausschnitts {summed} durch das Grundstück gesichert."
    (.all [common, interest])]

structure MaximumAssignment where
  claimTransfer : MortgageTransferAndLetterReliance.EstablishedClaimTransfer
  belongsToThisMaximumMortgage : Evidence := .unknown
  transferFollowsGeneralAssignmentLaw : Evidence := .unknown
  previousCreditorLegallyHeldThisClaimAtTransfer : Evidence := .unknown
  mortgageSecuredThisClaimAtTransfer : Evidence := .unknown
  deriving Repr

def maximumAssignmentRules (f : MaximumMortgage) (a : MaximumAssignment) : List (Branch String) :=
  let r := a.claimTransfer
  let refs := [maximumAssignmentSource, maximumNoMortgageTransferSource]
  let related := Guard.all [f.scope,
    .check "Selbständiger Forderungsübergang betrifft genau die bezeichnete Hypothek und Änderungsakte"
      (r.mortgage == f.id && !r.claim.isEmpty && !r.former.isEmpty && !r.successor.isEmpty && r.former != r.successor && !r.legalGround.isEmpty),
    premise "Genau diese Forderung gehört zum Haftungsverband der Höchstbetragshypothek" a.belongsToThisMaximumMortgage refs]
  let transfer := Guard.all [related, r.effectiveAt.seen f.asOf "Forderungsübergang ist tatsächlich wirksam geworden" refs,
    f.entry.guard "Maßgeblicher Eintrag des Höchstbetrags beim Forderungsübergang" refs (fun e =>
      timing "Die Höchstbetragsbestellung ist beim Forderungsübergang bereits eingetragen"
        refs e.registeredAt r.effectiveAt Moment.noLaterThan),
    premise "Diese Höchstbetragshypothek sichert die Forderung beim Forderungsübergang tatsächlich"
      a.mortgageSecuredThisClaimAtTransfer refs,
    premise "Frühere Gläubigerperson war vor diesem Vorgang Inhaberin gerade der Forderung"
      a.previousCreditorLegallyHeldThisClaimAtTransfer refs,
    premise "Der Übertragungsvorgang für die Forderung folgt den allgemeinen Regeln über Forderungsübergänge"
      a.transferFollowsGeneralAssignmentLaw refs,
    premise "Genau diese Forderung ist aus dem bezeichneten Grund auf den neuen Gläubiger übergegangen"
      r.claimAlreadyPassedUnderIndependentLaw refs]
  [branch "1190-claim-can-be-transferred-under-general-assignment-law" [maximumAssignmentSource] f.id
    "Die Forderung zu dieser Höchstbetragshypothek kann nach den allgemeinen Vorschriften über Forderungsübergänge übertragen werden."
    related,
   branch "1190-general-claim-transfer-does-not-transfer-maximum-mortgage" [maximumNoMortgageTransferSource] f.id
    "Bei diesem Übertragungsvorgang nach allgemeinem Forderungsrecht ist der Übergang der Höchstbetragshypothek ausgeschlossen."
    transfer (tick r.effectiveAt)]

structure GroundCharge where
  id : String
  land : Possession.Thing
  owner : String
  creditor : String
  capital : Money
  asOf : Moment
  pinnedRegimeApplies : Evidence := .unknown
  securedPaymentFromLandLegallySpecified : Evidence := .unknown
  deriving Repr

def GroundCharge.scope (f : GroundCharge) : Guard :=
  let refs := [groundChargeSource]
  .all [f.land.identified, f.land.isKind .land groundChargeSource,
    .check "Grundschuld, Grundstück, Beteiligte und bestimmte positive Geldsumme sind bezeichnet"
      (!f.id.isEmpty && !f.owner.isEmpty && !f.creditor.isEmpty && f.capital.positive),
    premise "Die zeitliche Anwendbarkeit der gepinnten Grundschuldregel ist im Fall belegt" f.pinnedRegimeApplies refs,
    premise "Belastungsinhalt knüpft die bestimmte Geldleistung an das Grundstück selbst" f.securedPaymentFromLandLegallySpecified refs]

structure GroundChargeEntry where
  mortgageIndependentCharge : GroundCharge
  effectiveAt : Observation := .unknown
  transaction : AgreementFacts
  legalRolesAndEffectAtCompletion : Evidence := .unknown
  deriving Repr

def GroundChargeEntry.established (f : GroundChargeEntry) : Guard :=
  let a := f.mortgageIndependentCharge
  let refs := [groundChargeSource]
  let tx := f.transaction
  let registered := LandRegisterTransactions.concurrenceRule tx
  .all [a.scope, .check "Einigung und Eintragungsakte betreffen die Bestellung dieser Grundschuld am bezeichneten Grundstück"
      (tx.operation == .burdenLand a.id && tx.matter.parcel == a.land.id && tx.matter.holder == a.owner &&
        tx.matter.other == a.creditor),
    tiedTick (.occurred a.asOf) (some tx.matter.asOf) "Bewertungszeit der Grundschuld und Grundbuchsache sind identisch" refs,
    registered.guard,
    tiedTick f.effectiveAt registered.eventAt "Zeitpunkt des Vollzugs beider Bestellvoraussetzungen ist ermittelt" refs,
    premise "Weitere rechtlich relevante Bestellungsvoraussetzungen dieses dinglichen Rechts sind im Vollzugszeitpunkt festgestellt"
      f.legalRolesAndEffectAtCompletion refs]

def groundChargeRules (f : GroundChargeEntry) : List (Branch String) :=
  let a := f.mortgageIndependentCharge
  let refs := [groundChargeSource]
  [branch "1191-land-can-be-charged-with-determined-fixed-sum" refs a.id
    s!"Das Grundstück kann in der bezeichneten Weise mit einer bestimmten Geldsumme von {moneyText a.capital} belastet werden."
    a.scope,
   branch "1191-registered-ground-charge-confers-sum-from-land" (refs ++ [LandRegisterTransactions.agreementSource]) a.id
    s!"Die konkret bestellte Grundschuld gewährt eine dingliche Position über {moneyText a.capital} aus dem Grundstück zugunsten von {a.creditor}."
    f.established (tick f.effectiveAt)]

inductive GroundChargeAccessory where
  | interest (rate : Rate) (validlyProvidedForOnCapital : Evidence)
  | otherAncillary (name : String) (validlyProvidedForFromLand : Evidence)
  | unknown | disputed
  deriving Repr

structure GroundChargeAccessoryCase where
  groundCharge : String
  parcel : String
  part : GroundChargeAccessory
  deriving Repr

def groundChargeAccessoryRules (f : GroundChargeEntry) (r : GroundChargeAccessoryCase) : List (Branch String) :=
  let a := f.mortgageIndependentCharge
  let matching := Guard.all [f.established, .check "Zins- oder Nebenleistung betrifft dieselbe bezeichnete Grundschuld und dasselbe Grundstück"
      (r.groundCharge == a.id && r.parcel == a.land.id)]
  let interest := match r.part with
    | .interest rate included => .all [.check "Vom bestimmten Kapital zu leistender Zinssatz ist identifiziert" rate.valid,
        premise "Verzinsung der Geldsumme ist im Prüfzeitpunkt als dinglicher Inhalt dieser Grundschuld rechtlich bestimmt"
          included [groundInterestSource]]
    | .otherAncillary .. => .bottom
    | .unknown => gap "Zinsleistung aus dieser Grundschuld ist rechtlich festzustellen" [groundInterestSource]
    | .disputed => premise "Dingliche Bestimmung des Grundschuldzinses ist streitig" .disputed [groundInterestSource]
  let other := match r.part with
    | .otherAncillary name included => .all [.check "Andere Nebenleistung ist bestimmt" !name.isEmpty,
        premise "Diese andere Nebenleistung ist im Prüfzeitpunkt nach dem rechtlich festgestellten Grundschuldinhalt aus dem Grundstück zu entrichten"
          included [groundAccessoriesSource]]
    | .interest .. => .bottom
    | .unknown => gap "Andere aus dem Grundstück geschuldete Nebenleistung" [groundAccessoriesSource]
    | .disputed => premise "Dingliche Bestimmung anderer Nebenleistung ist streitig" .disputed [groundAccessoriesSource]
  [branch "1191-interest-also-due-from-land" [groundInterestSource] a.id
    "Nach dem wirksamen Grundschuldinhalt können Zinsen von der bestimmten Grundschuldsumme aus dem Grundstück zu leisten sein."
    (.all [matching, interest]),
   branch "1191-other-ancillary-payments-due-from-land" [groundAccessoriesSource] a.id
    "Die konkret bestimmte weitere Nebenleistung ist Inhalt der Grundschuld und aus dem Grundstück zu entrichten."
    (.all [matching, other])]

private def dated (year : Std.Time.Year.Offset) (month : Std.Time.Month.Ordinal) (day : Std.Time.Day.Ordinal) : Moment :=
  ⟨Std.Time.PlainDate.ofYearMonthDayClip year month day, 0⟩
private def day := dated 2028
private def happened (month : Std.Time.Month.Ordinal) (d : Std.Time.Day.Ordinal) : Observation := .occurred (day month d)
private def stamp (when : Moment) : Tick := when.tick?.getD 0
private def act (name : String) (when : Moment) : Occurrence := ⟨name, stamp when, .yes⟩
private def saved (a : α) : Record α := ⟨some a, .yes⟩
private def cents (n : Nat) : Money := ⟨n, "EUR-Cent"⟩
private def finding (rules : List (Branch String)) (id subject : String) : Option (Branch String) :=
  rules.find? fun b => b.id == id && b.subject == subject
private def has (rules : List (Branch String)) (id subject : String) : Bool :=
  ((finding rules id subject).map (·.supported)).getD false
private def refutes (rules : List (Branch String)) (id subject : String) : Bool :=
  ((finding rules id subject).map (·.guard.established false)).getD false
private def isOpen (rules : List (Branch String)) (id subject : String) : Bool :=
  ((finding rules id subject).map (fun b => !b.supported && !(b.guard.established false))).getD false
private def effect (rules : List (Branch String)) (id subject : String) : Option Tick :=
  (finding rules id subject).bind (·.eventAt)

private def now := day 8 20
private def owner := "Rita"
private def creditor := "Kreditbank"
private def registry := "Grundbuchamt G"
private def parcel : Possession.Thing := ⟨"Grundstück A", .land⟩
private def m : MortgageRef := ⟨"Hypothek H", parcel, owner, creditor, "Forderung F", .yes, now⟩
private def establishedMortgage : ActiveSecurity := ⟨m, .occurred (dated 1998 7 11), .yes, .yes⟩
private def registerMatter (id holder other : String) : LandRegisterTransactions.Matter :=
  ⟨id, parcel.id, holder, other, registry, .yes, stamp now⟩
private def agreementOf (matter : LandRegisterTransactions.Matter) (operation : LandRegisterTransactions.Operation) : AgreementFacts :=
  { matter, operation
    agreement := saved ⟨act "Einigung über genau diese Rechtsänderung" (day 4 1), matter.id,
      operation, matter.holder, matter.other, .yes, .yes⟩
    registration := saved ⟨act "Rechtsänderung eingetragen" (day 4 15), matter.id, registry, .entry, .yes⟩
    statuteOtherwiseProvides := .no, agreementContinuingAtCompletion := .yes }
private def conversionMatter := registerMatter "Formwechsel W" creditor owner
private def ordinaryConversion : FormConversion :=
  { security := establishedMortgage, fromForm := .ordinary .yes, actualOwnerAtChange := owner, creditorAtChange := creditor, targetSecurity := true
    transaction := agreementOf conversionMatter (.changeContent m.id)
    completion := happened 4 15, sameSecurityAndClaimThroughout := .yes, destinationLegallyDescribedAtRegistration := .yes
    ownerAtChangeLegallyEstablished := .yes, creditorAtChangeLegallyEstablished := .yes
    independentThirdBurdens := ⟨[], .yes⟩, dispositionRestriction := .excluded .yes }
private def originalSecurityDesignation : MortgageReplacementAndSecurity.SecurityMortgageCase :=
  ⟨m, registry, saved ⟨m.id, m.land.id, creditor, registry, .occurred (dated 1998 7 11), .yes, .yes⟩, .yes, .yes⟩
private def securityConversion : FormConversion :=
  { ordinaryConversion with
    targetSecurity := false, fromForm := .securityAsDesignated originalSecurityDesignation, compulsorySecurity := .noneApplies .yes }
private def equalRight : ConversionNeighbor := ⟨"Recht E", "Dritte Dina", parcel.id, m.id, .equal, .yes⟩
private def independentlyRelevantRight : LandRegisterTransactions.ThirdBurden := {
  right := equalRight.right, holder := equalRight.person, position := .directlyOnRight, burdenExistsForThisDisposition := .yes
  consent := ⟨none, .yes⟩ }
private def conversionWithUnclearedBurden : FormConversion :=
  { ordinaryConversion with independentThirdBurdens := ⟨[independentlyRelevantRight], .yes⟩ }

private def bond : InstrumentMortgage := ⟨m, "Urkunde U", "Aussteller A", .bearerBond, .yes, .yes, .yes⟩
private def creationId := "Bestellung B"
private def creation : BearerMortgageCreation :=
  { id := creationId, context := { bond with otherwiseEffectivelyConstituted := .unknown }
    registry, competentRegistry := .yes
    declaring := ⟨m.id, m.securedClaim, bond.paper, owner, registry, happened 4 2, .yes, .yes, .yes⟩
    registration := saved ⟨act "Bestellung eingetragen" (day 4 15), creationId, registry, .entry, .yes⟩
    completed := happened 4 15, otherwiseLegalEstablishmentConditions := .yes, declarationStillOperativeAtCompletion := .yes
    restrictions := .excluded .yes }
private def application : RegisterApplication := ⟨act "Eintragungsantrag beim Grundbuchamt" (day 4 5), creationId, registry, .entry, .yes⟩
private def restriction : RestrictionEvent := ⟨act "Verfügungsbeschränkung" (day 4 8), creationId, owner, .yes⟩
private def creationWithProtection : BearerMortgageCreation :=
  { creation with restrictions := .intervening (saved application) (saved restriction) .no }
private def creationWithEarlierEntry : BearerMortgageCreation :=
  { creation with
    registration := saved ⟨act "Einschlägige Eintragung ist bereits wirksam" (day 4 1), creationId, registry, .entry, .yes⟩
    completed := happened 4 2 }
private def creationWithLateApplication : BearerMortgageCreation :=
  { creation with
    restrictions := .intervening
      (saved { application with observation := act "Antrag nach der Beschränkung" (day 4 10) }) (saved restriction) .no }
private def bearerWithUnknownHolder : InstrumentMortgage :=
  { bond with mortgage := { m with creditor := "jeweiliger unbekannter Urkundeninhaber" } }
private def bearerReview : MortgageDispositionAndExclusion.UnknownCreditorCase :=
  ⟨"Aufgebot für Urkunde U", ⟨"Haftungsumfang B", bearerWithUnknownHolder.mortgage, cents 10000,
    .occurred (dated 1998 7 11), .yes, .yes⟩,
    owner, day 5 1, .yes, .yes⟩
private def tenYears : MortgageDispositionAndExclusion.LongExclusion :=
  ⟨bearerReview, ⟨"Letzter Eintrag L", m.id, parcel.id, .occurred (dated 1998 7 11), .occurred (dated 2005 6 18), .yes, .yes⟩,
    .fixed (dated 1995 2 4).day .yes, ⟨m.id, [], happened 4 30, .yes⟩, .individualMortgage⟩
private def bondWindow : PresentationWindow := ⟨"Vorlegungszeit P", bond.paper, m.securedClaim,
  dated 1995 2 4, dated 2025 2 5, .yes⟩
private def bearer : BearerExclusion :=
  ⟨bearerWithUnknownHolder, tenYears, bondWindow, ⟨[], .occurred bondWindow.firstTooLate, .yes⟩, none⟩
private def bearerDecision : MortgageDispositionAndExclusion.ExclusionResolution :=
  ⟨"Ausschließung X", bearerReview.id, m.id, parcel.id, "Amtsgericht K", .tenYears, happened 5 3, happened 5 13, happened 5 30,
    .yes, .yes, .yes, owner, .yes, .book .yes⟩
private def timelyAction : BondPresentation :=
  ⟨"Vorlegung vom 03.02.", bond.paper, m.securedClaim, .occurred (dated 2025 2 3), .presentedToIssuer bond.issuer .yes⟩
private def timelyBeforeCourt : BondPresentation := { timelyAction with manner := .broughtBeforeCourt "Gerichtsakte C" .yes }
private def timelyButNotLimited : BearerExclusion :=
  { bearer with
    history := { bearer.history with included := [timelyAction] }
    limitation := some ⟨bondWindow.id, bond.paper, m.securedClaim, .absent, .no⟩ }
private def provenBondLimitation : BondLimitationFinding :=
  ⟨bondWindow.id, bond.paper, m.securedClaim, happened 4 20, .yes⟩
private def timelyAndLimited : BearerExclusion := { timelyButNotLimited with limitation := some provenBondLimitation }
private def lateAtDecision : BearerExclusion :=
  { timelyAndLimited with limitation := some { provenBondLimitation with occurred := happened 5 14 } }
private def openPresentationHistory : BearerExclusion :=
  { bearer with history := { bearer.history with examinedThrough := .absent } }
private def reviewBeforeDeadline : BearerExclusion :=
  { bearer with presentation := { bondWindow with firstTooLate := day 5 2 } }

private def appointedEntry : RegisteredRepresentative :=
  ⟨"Bestellung Vertretung V", m.id, parcel.id, registry, "Vic", happened 3 18, .yes⟩
private def appointment : InstrumentRepresentative :=
  { context := bond, id := appointedEntry.appointment, representative := appointedEntry.person, registry
    appointmentAct := happened 3 10, appointmentOtherwiseLegallyValid := .yes, registerEntry := saved appointedEntry
    dispositionPowers := [⟨"Teilfreigabe", .releasePart, .yes⟩], listOfDispositionPowersComplete := .yes
    authorisedToRepresentForPursuit := .yes }
private def coveredAct : RepresentativeAct :=
  { appointment := appointment.id, mortgage := m.id, byRepresentative := appointment.representative
    effectiveForCreditor := "Nachfolgerin Stefanie", act := happened 4 7, activeAppointmentAtAct := .yes
    actualCreditorAtAct := .yes, laterCreditorObtainedPosition := happened 3 28, successorOfSameMortgage := .yes
    disposition := some ("Teilfreigabe", .releasePart), dispositionActuallyPerformedAndOtherwiseEffective := .yes
    exactPursuitInCoveredScope := .yes }
private def laterSuccession : RepresentativeAct :=
  { coveredAct with laterCreditorObtainedPosition := happened 4 10, actualCreditorAtAct := .no }
private def effectStillOpen : RepresentativeAct :=
  { coveredAct with dispositionActuallyPerformedAndOtherwiseEffective := .unknown }
private def ownerDemand : OwnerDemandToRepresentative :=
  ⟨appointment.id, m.id, owner, "Teilfreigabe", .releasePart, happened 4 18, .yes, .yes, .yes⟩

private def capRecord : RegisteredMaximum := ⟨"Hypothek M", parcel.id, registry, cents 10000, happened 4 15, .yes⟩
private def maximum : MaximumMortgage :=
  ⟨capRecord.mortgage, parcel, owner, creditor, registry, now, capRecord.maximum, .yes, .yes, .yes, saved capRecord⟩
private def maxDebt : MaximumClaimAssessment :=
  ⟨maximum.id, "Einzelforderung I", cents 9000, .yes, .yes, .bearsInterest (cents 2000) .yes⟩
private def maxDebtNoInterest : MaximumClaimAssessment := { maxDebt with interest := .interestFree .yes }
private def assignment : MaximumAssignment :=
  ⟨⟨maxDebt.claim, maximum.id, "Erste Forderungsinhaberin Ada", "Späterer Forderungsinhaber Jan", "wirksame Abtretung nach § 398", happened 4 19, .yes, .unknown⟩,
    .yes, .yes, .yes, .yes⟩

private def groundCharge : GroundCharge := ⟨"Grundschuld G", parcel, owner, "Grundschuldgläubiger Kai", cents 12000, now, .yes, .yes⟩
private def groundMatter := registerMatter "Bestellung Grundschuld G" groundCharge.owner groundCharge.creditor
private def ground : GroundChargeEntry := ⟨groundCharge, happened 4 15, agreementOf groundMatter (.burdenLand groundCharge.id), .yes⟩
private def groundWithoutEntry : GroundChargeEntry :=
  { ground with effectiveAt := .absent, transaction := { ground.transaction with registration := ⟨none, .yes⟩ } }
private def groundInterest : GroundChargeAccessoryCase := ⟨groundCharge.id, parcel.id, .interest ⟨4, 1⟩ .yes⟩
private def groundExtra : GroundChargeAccessoryCase :=
  ⟨groundCharge.id, parcel.id, .otherAncillary "einmalige dingliche Nebenleistung N" .yes⟩

private def newerCreditorSnapshot : ActiveSecurity := { establishedMortgage with
  mortgage := { m with creditor := "Spätere Gläubigerin" } }
private def newerMortgage : FormConversion :=
  { ordinaryConversion with security := { establishedMortgage with began := happened 5 1 } }
private def earlierAssignment : MaximumAssignment := { assignment with
  claimTransfer := { assignment.claimTransfer with effectiveAt := happened 4 14 } }
private def extendedWindowAtReview : BearerExclusion := { bearer with
  ordinary := { tenYears with matter := { bearerReview with review := day 5 16 } }
  history := { bearer.history with included := [timelyAction] }
  limitation := some { provenBondLimitation with occurred := happened 5 14 } }
private def earlyDecision : MortgageDispositionAndExclusion.ExclusionResolution := { bearerDecision with
  filed := happened 5 17
  resolved := happened 5 21 }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem conversionKeepsBothFormsHistoricalRolesAndRankSeparate :
    has (conversionRules ordinaryConversion) "1186-mortgage-converted-ordinary-into-security" m.id = true ∧
    has (conversionRules securityConversion) "1186-mortgage-converted-security-into-ordinary" m.id = true ∧
    has (conversionRules { ordinaryConversion with security := newerCreditorSnapshot })
      "1186-mortgage-converted-ordinary-into-security" m.id = true ∧
    refutes (conversionRules newerMortgage) "1186-mortgage-converted-ordinary-into-security" m.id = true ∧
    refutes (conversionRules { securityConversion with compulsorySecurity := .instrumentClaim1187 })
      "1186-mortgage-may-convert-security-into-ordinary" m.id = true ∧
    refutes (conversionRules { securityConversion with compulsorySecurity := .maximum1190 })
      "1186-mortgage-may-convert-security-into-ordinary" m.id = true ∧
    refutes (conversionRules conversionWithUnclearedBurden) "1186-mortgage-converted-ordinary-into-security" m.id = true ∧
    (conversionNeighborRule conversionWithUnclearedBurden equalRight).supported = true ∧
    (conversionNeighborRule ordinaryConversion { equalRight with rank := .later }).supported = true ∧
    (conversionNeighborRule ordinaryConversion { equalRight with rank := .prior }).guard.established false = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem instrumentClassesYieldSpecificSecurityExceptions :
    has (instrumentMortgageRules bond) "1187-only-security-mortgage-can-secure-these-instrument-claims" m.id = true ∧
    has (instrumentMortgageRules { bond with kind := .billOfExchange })
      "1187-instrument-mortgage-deemed-security-without-designation" m.id = true ∧
    has (instrumentMortgageRules { bond with kind := .otherEndorseable })
      "1187-does-not-apply-book-assignment-form-of-1154-paragraph-3" m.id = true ∧
    has (instrumentMortgageRules bond) "1187-instrument-mortgage-not-subject-to-1179a-1179b-deletion-claim" m.id = true ∧
    has (instrumentMortgageRules bond) "1187-security-mortgage-for-instrument-excludes-mortgage-letter" m.id = true ∧
    refutes (instrumentMortgageRules { bond with kind := .other })
      "1187-instrument-mortgage-not-subject-to-1179a-1179b-deletion-claim" m.id = true ∧
    isOpen (instrumentMortgageRules { bond with kind := .unknown })
      "1187-instrument-mortgage-deemed-security-without-designation" m.id = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem bearerBondCreationRequiresOwnerOfficeAndEntryAndChecksRestriction :
    has (bearerCreationRules creation) "1188-bearer-mortgage-constituted-by-owner-declaration-and-entry" m.id = true ∧
    (effect (bearerCreationRules creationWithEarlierEntry) "1188-bearer-mortgage-constituted-by-owner-declaration-and-entry" m.id
      == tick (happened 4 2)) = true ∧
    refutes (bearerCreationRules { creation with context := { creation.context with kind := .billOfExchange } })
      "1188-bearer-mortgage-constituted-by-owner-declaration-and-entry" m.id = true ∧
    refutes (bearerCreationRules { creation with declaring := { creation.declaring with registry := "Fremdes Amt" } })
      "1188-bearer-mortgage-owner-declaration-received-by-registry" m.id = true ∧
    refutes (bearerCreationRules { creation with registration := ⟨none, .yes⟩ })
      "1188-bearer-mortgage-constituted-by-owner-declaration-and-entry" m.id = true ∧
    has (bearerCreationRules creationWithProtection) "1188-bearer-mortgage-protected-by-878" m.id = true ∧
    refutes (bearerCreationRules creationWithLateApplication) "1188-bearer-mortgage-protected-by-878" m.id = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem bearerExclusionDistinguishesElapsedWindowTimelyActsAndLimitation :
    (bearer.extraAt (day 5 1)).established = true ∧
    (reviewBeforeDeadline.extraAt (day 5 1)).established false = true ∧
    (timelyButNotLimited.extraAt (day 5 1)).established false = true ∧
    ({ timelyButNotLimited with history := { bearer.history with included := [timelyBeforeCourt] } }.extraAt (day 5 1)).established false = true ∧
    (timelyAndLimited.extraAt (day 5 1)).established = true ∧
    (openPresentationHistory.extraAt (day 5 1)).established = false ∧
    (openPresentationHistory.extraAt (day 5 1)).established false = false ∧
    refutes (bearerExclusionRules lateAtDecision bearerDecision)
      "1188-conditioned-1170-owner-acquires-on-finality-of-the-specific-exclusion" bearerReview.property.id = true ∧
    has (bearerExclusionRules extendedWindowAtReview earlyDecision)
      "1188-conditioned-1170-owner-acquires-on-finality-of-the-specific-exclusion" bearerReview.property.id = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem representativeNeedsRegistrationParticularAuthorityAndSuccessorFacts :
    has (representativeRules appointment coveredAct) "1189-representative-disposition-also-operates-for-and-against-later-creditor" m.id = true ∧
    (effect (representativeRules appointment laterSuccession)
      "1189-representative-disposition-also-operates-for-and-against-later-creditor" m.id == tick (happened 4 10)) = true ∧
    refutes (representativeRules appointment laterSuccession) "1189-represents-current-creditor-in-mortgage-pursuit" m.id = true ∧
    has (representativeRules appointment coveredAct) "1189-represents-current-creditor-in-mortgage-pursuit" m.id = true ∧
    refutes (representativeRules appointment { coveredAct with disposition := some ("Teilfreigabe", .releaseWhole) })
      "1189-specific-disposition-within-representative-power" m.id = true ∧
    refutes (representativeRules appointment { coveredAct with act := happened 3 17 })
      "1189-specific-disposition-within-representative-power" m.id = true ∧
    isOpen (representativeRules appointment effectStillOpen)
      "1189-representative-disposition-also-operates-for-and-against-later-creditor" m.id = true ∧
    (ownerDemandFromRepresentativeRule appointment ownerDemand).supported = true ∧
    (ownerDemandFromRepresentativeRule appointment { ownerDemand with rightAgainstMortgageCreditorEstablished := .no }).guard.established false = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem maximumIncludesInterestAndKeepsGeneralClaimTransferSeparate :
    has (maximumMortgageRules maximum) "1190-maximum-mortgage-deemed-security" maximum.id = true ∧
    refutes (maximumMortgageRules { maximum with entry := saved { capRecord with maximum := cents 9000 } })
      "1190-maximum-liability-amount-is-entered" maximum.id = true ∧
    has (maximumClaimRules maximum maxDebt) "1190-interest-counts-toward-the-registered-maximum" maximum.id = true ∧
    cappedUnits 10000 9000 2000 = 10000 ∧ cappedUnits 10000 6000 1000 = 7000 ∧
    has (maximumClaimRules maximum maxDebtNoInterest) "1190-land-securing-this-claim-inside-maximum" maximum.id = true ∧
    isOpen (maximumClaimRules maximum { maxDebt with interest := .unknown })
      "1190-interest-counts-toward-the-registered-maximum" maximum.id = true ∧
    has (maximumAssignmentRules maximum assignment)
      "1190-general-claim-transfer-does-not-transfer-maximum-mortgage" maximum.id = true ∧
    refutes (maximumAssignmentRules maximum earlierAssignment)
      "1190-general-claim-transfer-does-not-transfer-maximum-mortgage" maximum.id = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem groundChargeHasOwnCapitalAndDeterminedAncillaryContents :
    has (groundChargeRules ground) "1191-registered-ground-charge-confers-sum-from-land" groundCharge.id = true ∧
    refutes (groundChargeRules groundWithoutEntry) "1191-registered-ground-charge-confers-sum-from-land" groundCharge.id = true ∧
    has (groundChargeAccessoryRules ground groundInterest) "1191-interest-also-due-from-land" groundCharge.id = true ∧
    has (groundChargeAccessoryRules ground groundExtra) "1191-other-ancillary-payments-due-from-land" groundCharge.id = true ∧
    refutes (groundChargeAccessoryRules ground { groundExtra with parcel := "Anderes Grundstück" })
      "1191-other-ancillary-payments-due-from-land" groundCharge.id = true ∧
    isOpen (groundChargeAccessoryRules ground { groundExtra with part := .unknown })
      "1191-other-ancillary-payments-due-from-land" groundCharge.id = true := by decide

private def demo (id description : String) (findings : List (Branch String)) (issues : List String := []) : PackageCase :=
  { id := "HN-" ++ id, description, findings, asOf := some (stamp now), issues }

def package : Package where
  id := "mortgage-special-forms-and-ground-charge"
  title := "Umwandlung, Urkunden- und Höchstbetragshypothek sowie Grundschuld nach §§ 1186–1191 BGB"
  cases := [
    demo "1186-ORDINARY-TO-SECURITY" "Altgläubigerin und Eigentümerin einigen sich am 1. April über die Fortführung derselben Hypothek als Sicherungshypothek. Eintragung am 15. April."
      (conversionRules ordinaryConversion),
    demo "1186-SECURITY-TO-ORDINARY" "Die eingetragene Sicherungshypothek wird ohne fortbestehenden gesetzlichen Zwang zur Sicherungsform in die gewöhnliche Form umgewandelt."
      (conversionRules securityConversion),
    demo "1186-ROLES-AT-CONVERSION" "Die ursprüngliche Bank ist beim Formwechsel Gläubigerin. Bei späterer Bewertung gehört dieselbe Hypothek einer anderen Gläubigerin."
      (conversionRules { ordinaryConversion with security := newerCreditorSnapshot }),
    demo "1186-CHANGE-BEFORE-MORTGAGE-EXISTED" "Die Hypothek entsteht nachweislich erst nach dem vorgetragenen Vollzugstag der Umwandlung."
      (conversionRules newerMortgage),
    demo "1186-COMPULSORY-SECURITY" "Eine Urkundenhypothek bleibt für genau die gesetzlich erfasste Forderung gebunden. Die gewöhnliche Form ist nicht eröffnet."
      (conversionRules { securityConversion with compulsorySecurity := .instrumentClaim1187 }),
    demo "1186-COMPULSORY-SECURITY-ASSESSMENT-OPEN" "Die bisherige Sicherungsform steht fest. Eine weiterhin zwingende besondere Hypothekenart bedarf noch der rechtlichen Einordnung."
      (conversionRules { securityConversion with compulsorySecurity := .unknown }),
    demo "1186-EQUAL-AND-LOWER-RANK" "Berechtigte sind gleich- oder nachrangig. Der Formwechsel benötigt ihre Zustimmung aus dieser Rangstellung nicht."
      [conversionNeighborRule ordinaryConversion equalRight,
        conversionNeighborRule ordinaryConversion { equalRight with right := "Recht J", rank := .later }],
    demo "1186-HIGHER-RANK" "Ein anderes Recht am Grundstück ist vorrangig. Die geprüfte Regel über gleich- oder nachrangige Berechtigte greift hier nicht."
      [conversionNeighborRule ordinaryConversion { equalRight with rank := .prior }],
    demo "1186-OTHER-RIGHT-RELEVANT-UNDER-876" "Der Rangnachbar ist für sich entbehrlich. Ein eigenständig geprüftes Recht am umzuwandelnden Recht erfordert eine gesonderte Zustimmung nach § 876."
      (conversionRules conversionWithUnclearedBurden ++ [conversionNeighborRule conversionWithUnclearedBurden
        { equalRight with right := "Zweites Recht eines Rangnachbarn" }]),
    demo "1187-BEARER-BOND" "Die wirksam bestellte Hypothek sichert genau die Forderung aus der Schuldverschreibung auf den Inhaber."
      (instrumentMortgageRules bond),
    demo "1187-BILL-OF-EXCHANGE" "Die zugeordnete Hypothek sichert die Forderung aus einem rechtlich festgestellten Wechsel."
      (instrumentMortgageRules { bond with kind := .billOfExchange }),
    demo "1187-ENDORSEABLE-INSTRUMENT" "Die wiedergegebene Forderung entsteht aus einem anderen rechtlich durch Indossament übertragbaren Papier."
      (instrumentMortgageRules { bond with kind := .otherEndorseable }),
    demo "1187-UNRELATED-INSTRUMENT" "Die konkret bezeichnete Urkunde gehört nach Fallfeststellung zu keiner der gesetzlich genannten Gruppen."
      (instrumentMortgageRules { bond with kind := .other }),
    demo "1187-INSTRUMENT-KIND-OPEN" "Die rechtlich einschlägige Urkundenart bleibt offen."
      (instrumentMortgageRules { bond with kind := .unknown }),
    demo "1188-UNILATERAL-DECLARATION-AND-ENTRY" "Für die Inhaberschuldverschreibung erklärt die Eigentümerin die Bestellung beim zuständigen Grundbuchamt am 2. April. Das Amt trägt sie am 15. April ein."
      (bearerCreationRules creation),
    demo "1188-ORDER-OF-CUMULATIVE-REQUIREMENTS" "Die bereits wirksame Eintragung ist im künstlichen Fall ausdrücklich vorgegeben. Die Eigentümererklärung gegenüber dem Grundbuchamt liegt am 2. April vor."
      (bearerCreationRules creationWithEarlierEntry),
    demo "1188-NON-BEARER-CANNOT-USE-UNILATERAL-PATH" "Dasselbe Formular wird für eine rechtlich als Wechsel eingeordnete Urkunde verwendet."
      (bearerCreationRules { creation with context := { creation.context with kind := .billOfExchange } } ++
        instrumentMortgageRules { bond with kind := .billOfExchange }),
    demo "1188-WRONG-REGISTRY" "Eine Erklärung wurde einem anderen Amt abgegeben."
      (bearerCreationRules { creation with declaring := { creation.declaring with registry := "Fremdes Amt" } }),
    demo "1188-ENTRY-DID-NOT-OCCUR" "Der Amtsempfang ist belegt. Die konkrete Eintragung ist erwiesen ausgeblieben."
      (bearerCreationRules { creation with registration := ⟨none, .yes⟩ }),
    demo "1188-BINDING-AND-APPLICATION-BEFORE-RESTRICTION" "Bindende Erklärung am 2. April, Antrag am 5. April und rechtlich einschlägige Beschränkung am 8. April."
      (bearerCreationRules creationWithProtection),
    demo "1188-APPLICATION-AFTER-RESTRICTION" "Der Eintragungsantrag folgt der Beschränkung. Der geprüfte Schutz nach § 878 scheidet aus."
      (bearerCreationRules creationWithLateApplication),
    demo "1188-ELAPSED-AND-NO-TIMELY-ACT" "Das besondere Vorlegungsfenster ist abgelaufen. Die vollständige Akte belegt weder Vorlegung noch gerichtliche Geltendmachung."
      (bearerExclusionRules bearer bearerDecision),
    demo "1188-DEADLINE-STILL-RUNNING" "Eine besonders rechtlich geprüfte Verlängerung hält die Vorlegungsfrist bei der Bewertung noch offen."
      (bearerExclusionRules reviewBeforeDeadline bearerDecision),
    demo "1188-TIMELY-PRESENTATION-NO-LIMITATION" "Der Aussteller erhält die Urkunde rechtzeitig zur Einlösung. Die Verjährung ist nach der eingegebenen Rechtsbeurteilung noch nicht eingetreten."
      (bearerExclusionRules timelyButNotLimited bearerDecision),
    demo "1188-TIMELY-COURT-ACT-NO-LIMITATION" "Eine wirksame gerichtliche Geltendmachung derselben Forderung liegt in der Vorlegungsfrist. Die Verjährung ist gesondert ausdrücklich verneint."
      (bearerExclusionRules { timelyButNotLimited with history := { bearer.history with included := [timelyBeforeCourt] } } bearerDecision),
    demo "1188-TIMELY-AND-LIMITATION-PROVEN" "Nach rechtzeitiger Handlung ist der Verjährungseintritt zusätzlich rechtlich festgestellt. Der zugehörige Beschluss wird am 30. Mai rechtskräftig."
      (bearerExclusionRules timelyAndLimited bearerDecision)
      ["Die rechtlich ermittelten Fristgrenzen einschließlich möglicher Hemmung sind Prämissen des künstlichen Falls."],
    demo "1188-PRESENTATION-LEDGER-OPEN" "Die Akte enthält keine nachweislich vollständige Erhebung des Vorlegungsverlaufs."
      (bearerExclusionRules openPresentationHistory bearerDecision),
    demo "1188-LIMITATION-ONLY-AFTER-DECISION" "Rechtzeitige Vorlegung und ein erst nach der Ausschließungsentscheidung belegter Verjährungseintritt genügen für diesen früheren Beschluss nicht."
      (bearerExclusionRules lateAtDecision bearerDecision),
    demo "1189-REGISTERED-SPECIFIC-AUTHORITY-AND-PURSUIT" "Die Bestellung ist am 18. März eingetragen. Im April sind Teilfreigabe, Gläubigerstellung und Vertretung in der Geltendmachung gesondert belegt."
      (representativeRules appointment coveredAct),
    demo "1189-APPOINTMENT-NOT-REGISTERED" "Dem nachgewiesenen Bestellungsakt ist noch keine Grundbucheintragung gefolgt."
      (representativeRules { appointment with registerEntry := ⟨none, .yes⟩ } coveredAct),
    demo "1189-LATER-CREDITOR-BOUND" "Die gedeckte und wirksame Teilfreigabe liegt vor dem Rechtsübergang am 10. April. Erst ab dem Eintritt in die Gläubigerstellung ist die Nachfolgerin betroffen."
      (representativeRules appointment laterSuccession),
    demo "1189-POWER-OUTSIDE-AUTHORIZED-PART" "Die einzige rechtlich zugeordnete Befugnis erfasst Teilfreigabe. Beantragt ist vollständige Freigabe."
      (representativeRules appointment { coveredAct with disposition := some ("Teilfreigabe", .releaseWhole) }),
    demo "1189-DISPOSITION-PERFORMANCE-OPEN" "Die zustehende Befugnis ist belegt, die tatsächliche Durchführung der Verfügung noch offen."
      (representativeRules appointment effectStillOpen),
    demo "1189-OWNER-DEMANDS-AUTHORIZED-DISPOSITION" "Die Eigentümerin kann diese Teilfreigabe vom Gläubiger beanspruchen. Der eingetragene Vertreter hat genau die dafür erforderliche Befugnis."
      [ownerDemandFromRepresentativeRule appointment ownerDemand],
    demo "1189-OWNER-HAS-NO-UNDERLYING-DEMAND" "Die Befugnis des Vertreters ist festgestellt. Ein eigener Anspruch der Eigentümerin gegen den Gläubiger ist ausdrücklich verneint."
      [ownerDemandFromRepresentativeRule appointment { ownerDemand with rightAgainstMortgageCreditorEstablished := .no }],
    demo "1190-REGISTERED-MAXIMUM-AND-CLAIM-RESERVED" "Ein Haftungshöchstbetrag von 100 Euro ist eingetragen. Die Feststellung der einzelnen Forderung bleibt im Übrigen vorbehalten."
      (maximumMortgageRules maximum),
    demo "1190-DIFFERENT-REGISTERED-MAXIMUM" "Die ausgewiesene Eintragung nennt einen anderen Betrag als die geprüfte Höchstbetragsbestellung."
      (maximumMortgageRules { maximum with entry := saved { capRecord with maximum := cents 9000 } }),
    demo "1190-INTEREST-COUNTS-TOWARD-CAP" "90 Euro Hauptforderung und 20 Euro Zinsen sind festgestellt. Der Haftungshöchstbetrag beträgt 100 Euro."
      (maximumMortgageRules maximum ++ maximumClaimRules maximum maxDebt),
    demo "1190-PRINCIPAL-AND-INTEREST-BELOW-CAP" "60 Euro Hauptforderung und 10 Euro Zinsen sind festgestellt. Beides bleibt zusammen unter dem eingetragenen Höchstbetrag."
      (maximumClaimRules maximum { maxDebt with principal := cents 6000, interest := .bearsInterest (cents 1000) .yes }),
    demo "1190-INTEREST-FACTS-OPEN" "Die Einzelhauptforderung ist belegt. Ob und in welcher Höhe Zinsen einzurechnen sind, bleibt offen."
      (maximumClaimRules maximum { maxDebt with interest := .unknown }),
    demo "1190-GENERAL-ASSIGNMENT-WITHOUT-MORTGAGE" "Die inzwischen bei einer anderen Inhaberin liegende Einzelforderung wird wirksam nach § 398 abgetreten. Es wird nur der Übergang infolge dieser Abtretung geprüft."
      (maximumAssignmentRules maximum assignment),
    demo "1190-ASSIGNMENT-BEFORE-MAXIMUM-ENTRY" "Der Forderungsübergang liegt vor der Eintragung des Höchstbetrags. Die konkret behauptete gleichzeitige Wirkung auf eine bereits bestellte Höchstbetragshypothek scheidet damit aus."
      (maximumAssignmentRules maximum earlierAssignment),
    demo "1191-DISTINCT-REGISTERED-GROUND-CHARGE" "Dinglich vereinbart und am 15. April eingetragen sind 120 Euro aus dem Grundstück zugunsten des Grundschuldgläubigers Kai."
      (groundChargeRules ground),
    demo "1191-GROUND-CHARGE-ENTRY-ABSENT" "Die Einigung über die bestimmte aus dem Grundstück zu leistende Geldsumme liegt vor. Die notwendige Eintragung fehlt erwiesenermaßen."
      (groundChargeRules groundWithoutEntry),
    demo "1191-CAPITAL-INTEREST-AND-OTHER-ANCILLARY-PAYMENT" "Vier Prozent Zinsen und eine weitere bestimmte Nebenleistung sind als dinglicher Inhalt derselben Grundschuld gesondert belegt."
      (groundChargeRules ground ++ groundChargeAccessoryRules ground groundInterest ++ groundChargeAccessoryRules ground groundExtra),
    demo "1191-ANCILLARY-CONTENT-BELONGS-ELSEWHERE" "Die Nebenleistungsakte gehört zu einem anderen Grundstück."
      (groundChargeAccessoryRules ground { groundExtra with parcel := "Anderes Grundstück" }),
    demo "1191-ANCILLARY-CONTENT-OPEN" "Die eingetragene Grundschuld ist belegt. Die behauptete Nebenleistung muss inhaltlich noch geklärt werden."
      (groundChargeRules ground ++ groundChargeAccessoryRules ground { groundExtra with part := .unknown })]

end GermanLegalLean.BGB.MortgageSpecialFormsAndGroundCharge
