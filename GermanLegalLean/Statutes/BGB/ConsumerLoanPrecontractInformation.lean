import GermanLegalLean.Statutes.BGB.ConsumerLoanScope
import GermanLegalLean.Statutes.BGB.Form

namespace GermanLegalLean.BGB.ConsumerLoanPrecontractInformation

open AvoidanceGrounds (Moment Observation)
open ConsumerLoanScope (Facts)
open LoanObligations (LoanRef)

abbrev informationSource := "bgb.491a.1.article-247-information"
abbrev draftClaimSource := "bgb.491a.2.1.borrower-can-request-draft"
abbrev willingnessSource := "bgb.491a.2.2.lender-ready-to-conclude"
abbrev offerDraftSource := "bgb.491a.2.3.offer-draft-when-mortgage-terms-bind"
abbrev deliverDraftSource := "bgb.491a.2.3.deliver-draft-when-no-withdrawal-right"
abbrev adequateSource := "bgb.491a.3.1.adequate-explanations-before-conclusion"
abbrev detailsSource := "bgb.491a.3.2.contract-characteristics-and-effects"
abbrev packageSource := "bgb.491a.3.3.separate-cancellation-and-effects-of-package-services"
abbrev preferentialSource := "bgb.491a.4.preferential-mortgage-esis-3-4-13"
abbrev privacySource := "bgb.491a.5.controller-information-duties-preserved"
abbrev personalizationSource := "bgb.491a.5.inform-about-automatically-personalized-offer-or-draft"

private def fact (src label : String) (evidence : Evidence) : Guard := .fact label evidence [src]

inductive Direction where
  | lenderToBorrower | borrowerToLender
  deriving Repr

/-- `fromParty` und `toParty` nehmen die rechtlich zugeordneten Beteiligten
    einschließlich einer bereits belegten wirksamen Vertretung in Bezug. -/
structure Communication where
  reference : LoanRef
  id : String
  fromParty : String
  toParty : String
  received : Observation
  receivedByTheLegalAddressee : Evidence := .unknown
  deriving Repr

def Communication.guard (m : Communication) (c : ConsumerLoanScope.Context) (direction : Direction) (src : String) : Guard :=
  let (sender, recipient) := match direction with
    | .lenderToBorrower => (c.reference.lender, c.reference.borrower)
    | .borrowerToLender => (c.reference.borrower, c.reference.lender)
  c.sameLoan m.reference src "Mitteilung" (.all [
    .check "Kommunikation ist bezeichnet und betrifft die zugehörigen Sender und Empfänger"
      (!m.id.isEmpty && m.fromParty == sender && m.toParty == recipient),
    m.received.seen c.asOf "Zugeordnete Mitteilung und Empfang" [src],
    fact src "Mitteilung wurde rechtlich dem angegebenen Empfänger übermittelt" m.receivedByTheLegalAddressee])

inductive Medium where
  | paper
  | other (id : String) (characteristics : Form.DeclarationFacts)
  | unknown | disputed
  deriving Repr

def Medium.durable (m : Medium) (src : String) : Guard :=
  match m with
  | .paper => fact src "Zur Aufbewahrung überlassenes Papier" .yes
  | .other id characteristics => .all [
      .check "Der konkret verwendete Datenträger ist bezeichnet" (!id.isEmpty),
      fact src "Die konkrete Erklärung liegt auf dem bezeichneten Datenträger vor" characteristics.declarationOnMedium,
      Form.retention "Diese persönlich zugeordnete Information" characteristics,
      Form.reproduction "Diese persönlich zugeordnete Information" characteristics]
  | .unknown => fact src "Dauerhafter Datenträger für die konkrete Mitteilung" .unknown
  | .disputed => fact src "Dauerhaftigkeit des verwendeten Datenträgers ist streitig" .disputed

structure BorrowerDeclaration where
  reference : LoanRef
  borrower : String
  id : String
  submitted : Observation
  constitutesBorrowerContractDeclaration : Evidence := .unknown
  deriving Repr

def observedConclusion (c : ConsumerLoanScope.Context) : Observation :=
  match c.stage, c.relevantTimeEstablished with
  | .concluded, .yes => .occurred c.atTime
  | .proposed, _ => .absent
  | .disputed, _ | _, .disputed => .disputed
  | _, _ => .unknown

def BorrowerDeclaration.guard (d : BorrowerDeclaration) (c : ConsumerLoanScope.Context) (src : String) : Guard :=
  c.sameLoan d.reference src "Vertragserklärung" (.all [
    .check "Vertragserklärung und rechtlich zugeordneter Darlehensnehmer sind bezeichnet"
      (!d.id.isEmpty && d.borrower == c.reference.borrower),
    d.submitted.seen c.asOf "Abgabe der Vertragserklärung" [src],
    (match observedConclusion c, d.submitted.when? with
      | .occurred atConclusion, some t => .check
          "Maßgebliche Darlehensnehmererklärung wurde spätestens beim zugeordneten Abschluss abgegeben"
          (t.noLaterThan atConclusion)
      | .disputed, _ => fact src "Rechtlich einschlägiger Abschlusszeitpunkt ist umstritten" .disputed
      | .unknown, _ => fact src "Rechtlich einschlägiger Abschlusszeitpunkt" .unknown
      | _, _ => .top),
    fact src "Erklärung ist die maßgebliche Vertragserklärung dieses Darlehensnehmers"
      d.constitutesBorrowerContractDeclaration])

private def definitelyBefore (first second : Observation) (sameMarkOrder : Evidence)
    (src label : String) : Guard :=
  match first.when?, second.when? with
  | some a, some b =>
    if !(a.noLaterThan b) then .check label false
    else if !(b.noLaterThan a) then .check label true
    else fact src (label ++ " bei gleicher Zeitmarke") sameMarkOrder
  | _, _ => fact src label .unknown

private def beforeConclusion (observed : Observation) (c : ConsumerLoanScope.Context) (sameMarkOrder : Evidence) (src : String) : Guard :=
  .all [c.reached, match observedConclusion c with
    | .absent => fact src "Vertragsschluss steht am Bewertungszeitpunkt noch aus" .yes
    | .occurred t => definitelyBefore observed (.occurred t) sameMarkOrder src "Ereignis lag vor dem Vertragsschluss"
    | .unknown => fact src "Zeitliches Verhältnis der Mitteilung zum Abschluss" .unknown
    | .disputed => fact src "Zeitliches Verhältnis der Mitteilung zum Abschluss" .disputed]

private def branch (id : String) (src : String) (f : Facts) (outcome : String) (guard : Guard)
    (eventAt : Option Tick := none) : Branch String :=
  ⟨"consumer-loan-information-" ++ id, [src], f.context.subject, outcome, guard,
    if guard.established then eventAt else none⟩

private def Communication.timeMark (c : Communication) : Option Tick :=
  c.received.when?.bind Moment.tick?

def informationDutyRule (f : Facts) : Branch String :=
  branch "article-247-information-duty" informationSource f
    "Der Darlehensgeber muss den Darlehensnehmer nach den konkret einschlägigen Informationsvorschriften des Art. 247 EGBGB unterrichten."
    (f.withinScope (.info .basic)) f.context.timeMark

inductive InformationForm where
  | generalAnnexFour | reschedulingAnnexFive | immovableAnnexSix
  deriving BEq, Repr

def InformationForm.label : InformationForm → String
  | .generalAnnexFour => "Europäische Standardinformationen für Verbraucherkredite nach Anlage 4"
  | .reschedulingAnnexFive => "Europäische Informationen für die Umschuldung nach Anlage 5"
  | .immovableAnnexSix => "Europäisches Standardisiertes Merkblatt (ESIS) nach Anlage 6"

def InformationForm.applicable (form : InformationForm) (f : Facts) : Guard :=
  .all [f.withinScope (.info .basic), match form with
    | .generalAnnexFour => .all [f.general, .deny f.hasRescheduling]
    | .reschedulingAnnexFive => f.hasRescheduling
    | .immovableAnnexSix => f.immovable]

def prescribedInformationFormRule (f : Facts) (form : InformationForm) : Branch String :=
  branch ("specified-form-" ++ form.label) informationSource f
    (form.label ++ " ist für die bezeichnete reguläre Unterrichtung nach Art. 247 § 1 oder § 2 EGBGB zu verwenden.")
    (form.applicable f) f.context.timeMark

structure Article247Information where
  delivery : Communication
  declaration : BorrowerDeclaration
  form : InformationForm
  medium : Medium
  correctArticlesAndApplicableItems : Evidence := .unknown
  followsAnnexAndPresentationRequirements : Evidence := .unknown
  selectedByBorrowerWhenRequired : Evidence := .unknown
  timelyForThisDeclaration : Evidence := .unknown
  promptAfterReceivingRequiredDataWhenImmovable : Evidence := .unknown
  adequatelyAddressesOtherApplicableDocumentsAndDuties : Evidence := .unknown
  precedesDeclarationAtSameMark : Evidence := .unknown
  deriving Repr

def Article247Information.guard (i : Article247Information) (f : Facts) : Guard :=
  let src := informationSource
  .all [i.form.applicable f,
    i.delivery.guard f.context .lenderToBorrower src,
    i.declaration.guard f.context src,
    i.medium.durable src,
    definitelyBefore i.delivery.received i.declaration.submitted i.precedesDeclarationAtSameMark src
      "Unterrichtung vor Abgabe der bezeichneten Darlehenserklärung",
    fact src "Unterrichtung war für genau diese Vertragserklärung rechtzeitig" i.timelyForThisDeclaration,
    fact src "Die nach dem konkreten Art.-247-Kanal einschlägigen Informationspunkte sind geprüft vollständig"
      i.correctArticlesAndApplicableItems,
    fact src "Das benannte Formular entspricht der maßgeblichen Anlage und Darstellungsweise"
      i.followsAnnexAndPresentationRequirements,
    (match i.form with
      | .immovableAnnexSix => fact src "ESIS in rechtlich geprüfter Textform unverzüglich nach erforderlichen Angaben übermittelt"
          i.promptAfterReceivingRequiredDataWhenImmovable
      | _ => fact src "Papier oder dauerhaftes Medium wurde entsprechend der gesetzlichen Wahl des Darlehensnehmers verwendet"
          i.selectedByBorrowerWhenRequired),
    fact src "Gesondert einschlägige Zusätze und Dokumente nach Art. 247 sind festgestellt erfüllt"
      i.adequatelyAddressesOtherApplicableDocumentsAndDuties]

def informationProvidedRule (f : Facts) (i : Article247Information) : Branch String :=
  branch "actual-article-247-information" informationSource f
    "Der konkret zugeordnete reguläre Formularweg und die damit verbundenen vorvertraglichen Informationspflichten sind unter den ausgewiesenen Art.-247-Belegen erfüllt."
    (i.guard f) i.delivery.timeMark

structure Willingness where
  reference : LoanRef
  lender : String
  determinedAt : Observation
  readyAtThisCheck : Evidence := .unknown
  determiningReadinessAtTheRelevantTime : Evidence := .unknown
  precedesConclusionAtSameMark : Evidence := .unknown
  deriving Repr

def Willingness.guard (w : Willingness) (c : ConsumerLoanScope.Context) (ready : Bool) : Guard :=
  c.sameLoan w.reference willingnessSource "Abschlussbereitschaft" (.all [
    .check "Abschlussbereitschaft der konkreten Darlehensgeberseite" (w.lender == c.reference.lender),
    w.determinedAt.seen c.asOf "Maßgeblicher Stand der Abschlussbereitschaft" [willingnessSource],
    beforeConclusion w.determinedAt c w.precedesConclusionAtSameMark willingnessSource,
    fact willingnessSource "Feststellung trägt die Abschlussbereitschaft gerade zum für das Verlangen maßgeblichen Zeitpunkt"
      w.determiningReadinessAtTheRelevantTime,
    let status := fact willingnessSource "Darlehensgeber ist bereit, das bezeichnete Darlehen abzuschließen" w.readyAtThisCheck
    if ready then status else .deny status])

def claimToDraftRule (f : Facts) (w : Willingness) : Branch String :=
  branch "borrower-entitled-to-request-draft" draftClaimSource f
    "Der Darlehensnehmer kann vom Darlehensgeber die Zurverfügungstellung eines Entwurfs des bezeichneten Darlehensvertrags verlangen."
    (.all [f.withinScope (.info .draft), w.guard f.context true]) (w.determinedAt.when?.bind Moment.tick?)

def draftClaimSuspendedRule (f : Facts) (w : Willingness) : Branch String :=
  branch "draft-claim-suspended-while-lender-not-ready" willingnessSource f
    "Solange die konkrete fehlende Abschlussbereitschaft fortbesteht, besteht das Recht, einen Entwurf zu verlangen, nicht."
    (.all [f.withinScope (.info .draft), w.guard f.context false]) (w.determinedAt.when?.bind Moment.tick?)

inductive OfferKind where
  | offerToConclude | bindingTerms | uncommittedMaterial | unknown | disputed
  deriving Repr

structure TermsOffer where
  proposal : Communication
  kind : OfferKind
  exactlyTheTermsOfThisLoan : Evidence := .unknown
  precedesConclusionAtSameMark : Evidence := .unknown
  deriving Repr

def TermsOffer.guard (o : TermsOffer) (c : ConsumerLoanScope.Context) : Guard :=
  let src := offerDraftSource
  .all [o.proposal.guard c .lenderToBorrower src,
    beforeConclusion o.proposal.received c o.precedesConclusionAtSameMark src,
    fact src "Vorschlag betrifft genau die Darlehensgestaltung" o.exactlyTheTermsOfThisLoan,
    fact src "Vertragsangebot oder für einzelne Bedingungen bindender Vorschlag" (match o.kind with
      | .offerToConclude | .bindingTerms => .yes | .uncommittedMaterial => .no
      | .unknown => .unknown | .disputed => .disputed)]

structure WithdrawalEvidence where
  reference : LoanRef
  offerId : String
  determinedForThisOffer : Evidence := .unknown
  rightUnderSection495 : Evidence := .unknown
  deriving Repr

def WithdrawalEvidence.absence (w : WithdrawalEvidence) (c : ConsumerLoanScope.Context) (o : TermsOffer) : Guard :=
  let src := deliverDraftSource
  c.sameLoan w.reference src "§-495-Befund" (
    if w.offerId != o.proposal.id then fact src "Widerrufsrecht nach § 495 für das konkret vorgelegte Angebot" .unknown
    else match w.determinedForThisOffer with
      | .yes => .deny (fact src "Nach vollständiger Prüfung steht ein Widerrufsrecht nach § 495 für dieses Angebot zu"
        w.rightUnderSection495)
      | .disputed => fact src "Zuordnung der §-495-Einordnung zum Angebot" .disputed
      | _ => fact src "§-495-Anwendungs- und Ausnahmetatbestand für dieses Angebot" .unknown)

def offerMortgageDraftRule (f : Facts) (o : TermsOffer) : Branch String :=
  branch "lender-must-offer-draft-at-concrete-mortgage-offer" offerDraftSource f
    "Beim konkreten Immobiliar-Verbraucherdarlehensangebot muss der Darlehensgeber anbieten, einen Vertragsentwurf auszuhändigen oder zu übermitteln."
    (.all [f.withinScope (.info .draft), f.immovable, o.guard f.context]) o.proposal.timeMark

def deliverMortgageDraftRule (f : Facts) (o : TermsOffer) (w : WithdrawalEvidence) : Branch String :=
  branch "lender-must-provide-draft-without-withdrawal-right" deliverDraftSource f
    "Beim konkreten Immobilienangebot ohne Widerrufsrecht nach § 495 muss der Darlehensgeber den Vertragsentwurf aushändigen oder übermitteln."
    (.all [(offerMortgageDraftRule f o).guard, w.absence f.context o]) o.proposal.timeMark

structure Explanations where
  delivered : Communication
  explainsSuitabilityForBorrowerPurpose : Evidence := .unknown
  enablesReviewOfBorrowerFinancialCircumstances : Evidence := .unknown
  reasonableInThisCase : Evidence := .unknown
  precedesConclusionAtSameMark : Evidence := .unknown
  containsPrecontractInformation : Evidence := .unknown
  containsMainLoanFeatures : Evidence := .unknown
  explainsTypicalEffects : Evidence := .unknown
  explainsLateOrMissedPayments : Evidence := .unknown
  deriving Repr

def explanationsDutyRule (f : Facts) : Branch String :=
  branch "adequate-explanations-before-conclusion" adequateSource f
    "Der Darlehensgeber muss vor Vertragsschluss angemessen so erläutern, dass der Darlehensnehmer die Eignung für seinen Zweck und seine Vermögensverhältnisse beurteilen kann."
    (f.withinScope (.info .explanation)) f.context.timeMark

def Explanations.adequate (e : Explanations) (f : Facts) : Guard :=
  let src := adequateSource
  .all [e.delivered.guard f.context .lenderToBorrower src,
    beforeConclusion e.delivered.received f.context e.precedesConclusionAtSameMark src,
    fact src "Eignung für den konkreten Zweck des Darlehensnehmers ist anhand der Erläuterung beurteilbar"
      e.explainsSuitabilityForBorrowerPurpose,
    fact src "Eignung für die Vermögensverhältnisse des Darlehensnehmers ist beurteilbar"
      e.enablesReviewOfBorrowerFinancialCircumstances,
    fact src "Inhalt und Gestaltung der Erläuterung sind im konkreten Fall angemessen" e.reasonableInThisCase]

def adequateExplanationsGivenRule (f : Facts) (e : Explanations) : Branch String :=
  branch "appropriate-explanations-at-conclusion" adequateSource f
    "Die Erläuterung der Eignung für Zweck und Vermögensverhältnisse ist unter den bezeugten fallbezogenen Voraussetzungen vor dem Abschluss erfolgt."
    (.all [(explanationsDutyRule f).guard, e.adequate f]) e.delivered.timeMark

def detailsRequired (f : Facts) (requiredForThisMortgage : Evidence) : Guard :=
  .all [f.withinScope (.info .explanation), .any [f.general, .all [f.immovable,
    fact detailsSource "Art und Umstände dieses Immobiliar-Verbraucherdarlehens verlangen die konkret benannten Erläuterungen"
      requiredForThisMortgage]]]

def detailedExplanationsRule (f : Facts) (requiredForThisMortgage : Evidence) : Branch String :=
  branch "detailed-contents-required-for-this-credit" detailsSource f
    "Vorvertragliche Informationen, Hauptmerkmale, vertragstypische Auswirkungen und Folgen von Verzug oder Zahlungsausfall sind zu erläutern."
    (detailsRequired f requiredForThisMortgage) f.context.timeMark

def detailedExplanationsGivenRule (f : Facts) (e : Explanations) (requiredForThisMortgage : Evidence) : Branch String :=
  let src := detailsSource
  branch "detailed-contents-explained-before-conclusion" src f
    "Der Darlehensgeber hat die gesetzlich bezeichneten Erläuterungsinhalte für dieses Darlehen vor Abschluss tatsächlich vermittelt."
    (.all [detailsRequired f requiredForThisMortgage,
      e.delivered.guard f.context .lenderToBorrower src,
      beforeConclusion e.delivered.received f.context e.precedesConclusionAtSameMark src,
      fact src "Vorvertragliche Informationen wurden erläutert" e.containsPrecontractInformation,
      fact src "Hauptmerkmale der angebotenen Verträge wurden erläutert" e.containsMainLoanFeatures,
      fact src "Vertragstypische Auswirkungen für diesen Darlehensnehmer wurden erläutert" e.explainsTypicalEffects,
      fact src "Folgen bei Zahlungsverzug oder Zahlungsausfall wurden erläutert" e.explainsLateOrMissedPayments])
    e.delivered.timeMark

structure PackageOffer where
  delivery : Communication
  additionalServices : List String
  jointlyMarketedWithThisLoan : Evidence := .unknown
  precedesConclusionAtSameMark : Evidence := .unknown
  deriving Repr

def PackageOffer.guard (p : PackageOffer) (f : Facts) : Guard := .all [
  p.delivery.guard f.context .lenderToBorrower packageSource,
  beforeConclusion p.delivery.received f.context p.precedesConclusionAtSameMark packageSource,
  .check "Die weiteren im Paket angebotenen Leistungen sind konkret bezeichnet"
    (!p.additionalServices.isEmpty && p.additionalServices.all (!·.isEmpty)),
  fact packageSource "Die weiteren Leistungen werden als Paket mit dem bezeichneten Darlehen angeboten"
    p.jointlyMarketedWithThisLoan]

def bundledServicesExplanationRule (f : Facts) (p : PackageOffer) : Branch String :=
  branch "explain-possibility-and-consequences-of-separate-cancellation" packageSource f
    "Der Darlehensgeber muss für die bezeichneten Paketleistungen erklären, ob sie gesondert kündbar sind und welche Folgen eine Kündigung hat."
    (.all [f.withinScope (.info .explanation), p.guard f]) p.delivery.timeMark

structure BundleExplanation where
  addressedToBorrower : Communication
  offerId : String
  services : List String
  explainsWhetherIndividuallyCancellable : Evidence := .unknown
  explainsCancellationConsequences : Evidence := .unknown
  precedesConclusionAtSameMark : Evidence := .unknown
  deriving Repr

def bundledServicesExplainedRule (f : Facts) (p : PackageOffer) (e : BundleExplanation) : Branch String :=
  let src := packageSource
  branch "concrete-bundle-separate-cancellation-was-explained" src f
    "Die Möglichkeit und Folgen der gesonderten Kündigung der bezeichneten Paketleistungen sind erklärt."
    (.all [(bundledServicesExplanationRule f p).guard,
      e.addressedToBorrower.guard f.context .lenderToBorrower src,
      .check "Erläuterung ist diesem Paket und allen konkret bezeichneten Zusatzleistungen zugeordnet"
        (e.offerId == p.delivery.id && p.additionalServices.all (e.services.contains ·)),
      beforeConclusion e.addressedToBorrower.received f.context e.precedesConclusionAtSameMark src,
      fact src "Ob die Paketleistungen einzeln kündbar sind, ist erläutert" e.explainsWhetherIndividuallyCancellable,
      fact src "Kündigungsfolgen der Paketleistungen sind erläutert" e.explainsCancellationConsequences])
    e.addressedToBorrower.timeMark

structure PreferentialInformation where
  delivery : Communication
  borrowerDeclaration : BorrowerDeclaration
  medium : Medium
  identifiesMainLoanFeatures : Evidence := .unknown
  identifiesInterestAndCosts : Evidence := .unknown
  identifiesNoncomplianceConsequences : Evidence := .unknown
  timelyBeforeSubmission : Evidence := .unknown
  precedesDeclarationAtSameMark : Evidence := .unknown
  deriving Repr

def preferentialInformationDutyRule (f : Facts) : Branch String :=
  branch "special-preferential-mortgage-information" preferentialSource f
    "Beim gesetzlich geförderten Immobiliar-Verbraucherdarlehen muss der Darlehensgeber rechtzeitig vor der Vertragserklärung des Darlehensnehmers die Merkmale nach ESIS 3, 4 und 13 auf einem dauerhaften Datenträger mitteilen."
    (.all [f.withinScope (.info .preferential), f.preferentialImmovable]) f.context.timeMark

def preferentialInformationGivenRule (f : Facts) (d : PreferentialInformation) : Branch String :=
  let src := preferentialSource
  branch "special-mortgage-information-with-required-features" src f
    "Die für dieses geförderte Immobiliardarlehen erforderlichen drei ESIS-Merkmalsgruppen wurden rechtzeitig vor Abgabe der zugeordneten Darlehenserklärung auf dauerhaftem Datenträger übermittelt."
    (.all [(preferentialInformationDutyRule f).guard, d.medium.durable src,
      d.delivery.guard f.context .lenderToBorrower src, d.borrowerDeclaration.guard f.context src,
      definitelyBefore d.delivery.received d.borrowerDeclaration.submitted d.precedesDeclarationAtSameMark src
        "Unterrichtung erfolgte vor Abgabe der Vertragserklärung des Darlehensnehmers",
      fact src "Rechtzeitigkeit bezogen auf die konkret bezeichnete Vertragserklärung" d.timelyBeforeSubmission,
      fact src "Abschnitt 3 enthält Hauptmerkmale des Kredits" d.identifiesMainLoanFeatures,
      fact src "Abschnitt 4 enthält Zinssatz und andere Kosten" d.identifiesInterestAndCosts,
      fact src "Abschnitt 13 enthält Konsequenzen der Nichteinhaltung der Kreditpflichten" d.identifiesNoncomplianceConsequences])
    d.delivery.timeMark

inductive PersonalizedDocument where
  | lenderOffer | transmittedTermsDraft | other | unknown | disputed
  deriving Repr

structure Personalization where
  document : Communication
  kind : PersonalizedDocument
  personalizedForThisBorrower : Evidence := .unknown
  basedOnAutomatedProcessingOfPersonalData : Evidence := .unknown
  matchingDataAndDocument : Evidence := .unknown
  precedesConclusionAtSameMark : Evidence := .unknown
  deriving Repr

def Personalization.modernEvent (p : Personalization) : Guard :=
  let src := personalizationSource
  match p.document.received with
  | .occurred t => .check "Personalisiertes Angebot oder personalisierter Entwurf wurde ab dem 20. November 2026 unterbreitet"
      (ConsumerLoanScope.reformCutoff.noLaterThan t)
  | .absent => fact src "Tatsächlich unterbreitetes Angebot oder übermittelter Entwurf ab Gesetzesbeginn" .no
  | .unknown => fact src "Maßgeblicher Unterbreitungs- oder Übermittlungszeitpunkt" .unknown
  | .disputed => fact src "Maßgeblicher Unterbreitungs- oder Übermittlungszeitpunkt" .disputed

def Personalization.guard (p : Personalization) (f : Facts) : Guard :=
  let src := personalizationSource
  .all [p.document.guard f.context .lenderToBorrower src,
    p.modernEvent,
    beforeConclusion p.document.received f.context p.precedesConclusionAtSameMark src,
    fact src "Angebot des Darlehensgebers oder dem Verbraucher übermittelter Entwurf bestimmter Bedingungen"
      (match p.kind with
        | .lenderOffer | .transmittedTermsDraft => .yes | .other => .no
        | .unknown => .unknown | .disputed => .disputed),
    fact src "Dargestelltes Angebot oder Bedingungsentwurf wurde für diesen Verbraucher personalisiert"
      p.personalizedForThisBorrower,
    fact src "Personalisierung beruht auf automatisierter Verarbeitung personenbezogener Daten"
      p.basedOnAutomatedProcessingOfPersonalData,
    fact src "Verarbeitung ist diesem personalisierten Darlehensdokument eindeutig zugeordnet" p.matchingDataAndDocument]

def personalizationNoticeRule (f : Facts) (p : Personalization) : Branch String :=
  branch "clearly-disclose-personalization" personalizationSource f
    "Der Darlehensgeber muss den Darlehensnehmer klar und verständlich über die automatisierte Personalisierung des konkret bezeichneten Angebots oder Bedingungsentwurfs informieren."
    (.all [f.withinScope (.info .automated), f.general, p.guard f]) p.document.timeMark

def privacyDutiesPreservedRule (f : Facts) (p : Personalization) : Branch String :=
  branch "controller-duties-preserved" privacySource f
    "Die ausdrücklich angeordnete darlehensbezogene Information lässt rechtlich einschlägige Informationspflichten des datenschutzrechtlich Verantwortlichen nach Verordnung (EU) 2016/679 unberührt."
    (personalizationNoticeRule f p).guard p.document.timeMark

structure PersonalizationNotice where
  delivery : Communication
  documentId : String
  correctlyExplainsPersonalizationWithPersonalData : Evidence := .unknown
  clearAndUnderstandable : Evidence := .unknown
  deriving Repr

def personalizationNoticeGivenRule (f : Facts) (p : Personalization) (n : PersonalizationNotice) : Branch String :=
  let src := personalizationSource
  branch "clear-personalization-notice-was-delivered" src f
    "Die klar verständliche Information zu dem konkret personalisierten Angebot oder Bedingungsentwurf ist dem Verbraucher zugeordnet zugegangen."
    (.all [(personalizationNoticeRule f p).guard, n.delivery.guard f.context .lenderToBorrower src,
      .check "Die Information betrifft das tatsächlich personalisierte Dokument" (n.documentId == p.document.id),
      fact src "Information gibt die konkrete Personalisierung aufgrund der automatisierten Verarbeitung personenbezogener Daten richtig wieder"
        n.correctlyExplainsPersonalizationWithPersonalData,
      fact src "Information ist klar und verständlich" n.clearAndUnderstandable]) n.delivery.timeMark

private def dated (year : Std.Time.Year.Offset) (month : Std.Time.Month.Ordinal)
    (day : Std.Time.Day.Ordinal) : Moment := ⟨Std.Time.PlainDate.ofYearMonthDayClip year month day, 0⟩

private def day := dated 2026 12
private def ref : LoanRef := ⟨"Verbraucherdarlehen VD", "Kreditgeberin K", "Verbraucherin V"⟩
private def context : ConsumerLoanScope.Context := ⟨ref, day 6, day 8, .concluded, .given .yes, .given .yes, .yes, .yes, .yes⟩
private def ordinary : Facts := ⟨context, .yes, .absent .yes, .absent .yes, .absent .yes, .absent .yes,
  .absent .yes, .absent .yes, ⟨none, .yes⟩, .absent .yes⟩
private def mortgage : Facts := { ordinary with
  security := .recorded ⟨ref, "Bezeichnetes Grundpfandrecht", .groundLien, .yes⟩ }
private def preferentialMortgage : Facts := { mortgage with
  publicInterest := .recorded ⟨ref, "Förderprogramm", "Begrenzte Gruppe", .yes, .yes, .yes, .yes,
    some ⟨ref, context.atTime, .nominal, 4000000, 4200000, .yes, .yes⟩⟩ }
private def adjusted : Facts := { ordinary with
  repaymentAdjustments := .recorded ⟨ref, { ref with loan := "Ursprungsdarlehen" },
    .occurred (dated 2024 1 4), .occurred (dated 2026 11 1), ["Neue Rückzahlungsabrede R"],
    .supplement, .yes, .yes, .yes, .yes⟩ }
private def sent (id : String) (t : Moment) : Communication :=
  ⟨ref, id, context.reference.lender, context.reference.borrower, .occurred t, .yes⟩
private def declaration : BorrowerDeclaration := ⟨ref, ref.borrower, "Bezeichnete Antragserklärung", .occurred (day 4), .yes⟩
private def formInformation : Article247Information :=
  ⟨sent "Unterrichtung mit Anlage 4" (day 1), declaration, .generalAnnexFour, .paper,
    .yes, .yes, .yes, .yes, .unknown, .yes, .unknown⟩
private def modifiedInformation : Article247Information := { formInformation with form := .reschedulingAnnexFive }
private def notBeforeDeclaration : Article247Information := { formInformation with
  declaration := { declaration with submitted := .occurred (day 1) }
  precedesDeclarationAtSameMark := .no }
private def declarationAfterClosing : BorrowerDeclaration :=
  { declaration with submitted := .occurred (day 7) }
private def ready : Willingness := ⟨ref, ref.lender, .occurred (day 2), .yes, .yes, .unknown⟩
private def binding : TermsOffer := ⟨sent "Bindender Vorschlag für spezifische Bedingungen" (day 1), .bindingTerms, .yes, .unknown⟩
private def withoutRight : WithdrawalEvidence := ⟨ref, binding.proposal.id, .yes, .no⟩
private def explanations : Explanations := ⟨sent "Ausführliche Erläuterung" (day 2), .yes, .yes, .yes, .unknown,
  .yes, .yes, .yes, .yes⟩
private def bundle : PackageOffer := ⟨sent "Kredit und zwei weitere Leistungen im Paket" (day 1),
  ["Zusatzleistung A", "Zusatzleistung B"], .yes, .unknown⟩
private def bundleStatement : BundleExplanation := ⟨sent "Beide Paketleistungen erklärt" (day 2), bundle.delivery.id,
  bundle.additionalServices, .yes, .yes, .unknown⟩
private def special : PreferentialInformation := ⟨sent "Förderkredit-Merkmale" (day 2), declaration,
  .other "Zugestellter Brief als speicherbarer Anhang" {
    declarationOnMedium := .yes
    personallyAddressed := .yes
    sufficientlyAccessibleRetention := .yes
    unchangedReproduction := .yes }, .yes, .yes, .yes, .yes, .unknown⟩
private def personalized : Personalization := ⟨sent "Personalisierter Bedingungsentwurf" (day 1),
  .transmittedTermsDraft, .yes, .yes, .yes, .unknown⟩
private def beforeReformPersonalized : Personalization :=
  { personalized with document := sent "Personalisierter Entwurf vom 19. November" (dated 2026 11 19) }
private def onReformPersonalized : Personalization :=
  { personalized with document := sent "Personalisierter Entwurf vom 20. November" (dated 2026 11 20) }
private def notification : PersonalizationNotice := ⟨sent "Hinweis auf Personalisierung" (day 2),
  personalized.document.id, .yes, .yes⟩
private def isOpen (b : Branch String) : Bool := !b.supported && !(b.guard.established false)

set_option maxHeartbeats 6300000 in
set_option maxRecDepth 8192 in
theorem generalInformationFormsAreDependentOnTheConsumerLoanScope :
    (informationDutyRule ordinary).supported = true ∧
    (informationProvidedRule ordinary formInformation).supported = true ∧
    (informationProvidedRule adjusted modifiedInformation).supported = true ∧
    (prescribedInformationFormRule mortgage .immovableAnnexSix).supported = true ∧
    (informationProvidedRule adjusted formInformation).guard.established false = true ∧
    (informationDutyRule preferentialMortgage).guard.established false = true ∧
    isOpen (informationProvidedRule ordinary { formInformation with timelyForThisDeclaration := .unknown }) = true ∧
    (informationProvidedRule ordinary { formInformation with declaration := declarationAfterClosing }).guard.established false = true ∧
    isOpen (informationProvidedRule { ordinary with context := { context with relevantTimeEstablished := .unknown } }
      { formInformation with declaration := declarationAfterClosing }) = true ∧
    (informationProvidedRule { ordinary with context := { context with stage := .proposed } }
      { formInformation with declaration := declarationAfterClosing }).supported = true ∧
    (informationProvidedRule ordinary notBeforeDeclaration).guard.established false = true := by decide

set_option maxHeartbeats 6900000 in
set_option maxRecDepth 8192 in
theorem draftRightsAndMortgageDraftDeliveryDependOnDifferentInputs :
    (claimToDraftRule ordinary ready).supported = true ∧
    (draftClaimSuspendedRule ordinary { ready with readyAtThisCheck := .no }).supported = true ∧
    isOpen (claimToDraftRule ordinary { ready with readyAtThisCheck := .unknown }) = true ∧
    isOpen (draftClaimSuspendedRule ordinary { ready with readyAtThisCheck := .unknown }) = true ∧
    (draftClaimSuspendedRule ordinary { ready with lender := "Fremde Darlehensgeberin" }).guard.established false = true ∧
    (draftClaimSuspendedRule ordinary { ready with determinedAt := .occurred (day 7), readyAtThisCheck := .no }).guard.established false = true ∧
    (offerMortgageDraftRule mortgage binding).supported = true ∧
    (deliverMortgageDraftRule mortgage binding withoutRight).supported = true ∧
    (deliverMortgageDraftRule mortgage binding { withoutRight with rightUnderSection495 := .yes }).guard.established false = true ∧
    isOpen (deliverMortgageDraftRule mortgage binding { withoutRight with offerId := "Anderes Angebot" }) = true ∧
    (offerMortgageDraftRule mortgage { binding with kind := .uncommittedMaterial }).guard.established false = true := by decide

set_option maxHeartbeats 7500000 in
set_option maxRecDepth 8192 in
theorem adequacyContentsAndAdditionalServicesAreIndependentlyCheckable :
    (adequateExplanationsGivenRule ordinary explanations).supported = true ∧
    (detailedExplanationsGivenRule ordinary explanations .unknown).supported = true ∧
    (explanationsDutyRule mortgage).supported = true ∧
    isOpen (detailedExplanationsRule mortgage .unknown) = true ∧
    (detailedExplanationsRule mortgage .no).guard.established false = true ∧
    (detailedExplanationsGivenRule mortgage explanations .yes).supported = true ∧
    (detailedExplanationsGivenRule ordinary { explanations with explainsLateOrMissedPayments := .no } .unknown).guard.established false = true ∧
    (adequateExplanationsGivenRule ordinary { explanations with delivered := sent "Erklärung erst nach Schluss" (day 7) }).guard.established false = true ∧
    (bundledServicesExplanationRule ordinary bundle).supported = true ∧
    (bundledServicesExplainedRule ordinary bundle bundleStatement).supported = true ∧
    (bundledServicesExplainedRule ordinary bundle { bundleStatement with services := ["Zusatzleistung A"] }).guard.established false = true ∧
    (explanationsDutyRule adjusted).guard.established false = true := by decide

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
theorem preferentialInformationUsesTheBorrowersDeclarationAndTheActualDurableMedium :
    (preferentialInformationDutyRule preferentialMortgage).supported = true ∧
    (preferentialInformationGivenRule preferentialMortgage special).supported = true ∧
    (preferentialInformationGivenRule mortgage special).guard.established false = true ∧
    (preferentialInformationGivenRule preferentialMortgage { special with borrowerDeclaration := declarationAfterClosing }).guard.established false = true ∧
    isOpen (preferentialInformationGivenRule { preferentialMortgage with context := { context with relevantTimeEstablished := .unknown } }
      { special with borrowerDeclaration := declarationAfterClosing }) = true ∧
    (preferentialInformationGivenRule preferentialMortgage { special with borrowerDeclaration := { declaration with
      submitted := .occurred context.atTime } }).supported = true ∧
    (preferentialInformationGivenRule preferentialMortgage { special with delivery := sent "Nur vor Vertragsschluss" (day 5) }).guard.established false = true ∧
    isOpen (preferentialInformationGivenRule preferentialMortgage { special with medium := .unknown }) = true ∧
    isOpen (preferentialInformationGivenRule preferentialMortgage { special with identifiesNoncomplianceConsequences := .unknown }) = true := by decide

set_option maxHeartbeats 5700000 in
set_option maxRecDepth 8192 in
theorem automatedPersonalizationRequiresTheConcreteConsumerDraftOrOffer :
    (personalizationNoticeRule ordinary personalized).supported = true ∧
    (personalizationNoticeRule ordinary { personalized with kind := .lenderOffer }).supported = true ∧
    (personalizationNoticeGivenRule ordinary personalized notification).supported = true ∧
    (privacyDutiesPreservedRule ordinary personalized).supported = true ∧
    (personalizationNoticeRule ordinary { personalized with personalizedForThisBorrower := .no }).guard.established false = true ∧
    (personalizationNoticeRule mortgage personalized).guard.established false = true ∧
    (personalizationNoticeRule adjusted personalized).guard.established false = true ∧
    (personalizationNoticeGivenRule ordinary personalized { notification with documentId := "Fremder Entwurf" }).guard.established false = true ∧
    isOpen (personalizationNoticeRule ordinary { personalized with basedOnAutomatedProcessingOfPersonalData := .unknown }) = true := by decide

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 8192 in
theorem personalizationDutyStartsWithTheActualOfferOrDraftEvent :
    (personalizationNoticeRule ordinary beforeReformPersonalized).guard.established false = true ∧
    (personalizationNoticeRule ordinary onReformPersonalized).eventAt = (dated 2026 11 20).tick? ∧
    isOpen (personalizationNoticeRule ordinary { personalized with document := { personalized.document with
      received := .unknown } }) = true ∧
    isOpen (personalizationNoticeRule ordinary { personalized with document := { personalized.document with
      received := .disputed } }) = true ∧
    (personalizationNoticeRule ordinary { personalized with document := { personalized.document with
      received := .disputed } }).guard.gaps.any (·.evidence == .disputed) = true := by decide

private def demo (id description : String) (f : Facts) (findings : List (Branch String))
    (issues : List String := []) : PackageCase :=
  ⟨"VI-" ++ id, description, findings, f.context.evaluationMark, [], issues⟩

def package : Package := {
  id := "consumer-loan-precontract-information"
  title := "Vorvertragliche Informationen bei Verbraucherdarlehen (§ 491a BGB)"
  cases := [
    demo "ALLGEMEINES-DARLEHEN-ANLAGE-VIER" "Die nach Art. 247 vorgeschriebenen Informationen und die bezeugten einschlägigen Zusätze gehen auf dem gewählten Medium vor der Darlehenserklärung zu."
      ordinary [informationDutyRule ordinary, prescribedInformationFormRule ordinary .generalAnnexFour,
        informationProvidedRule ordinary formInformation],
    demo "UMSCHULDUNG-ANLAGE-FUENF" "Die Voraussetzungen der Umschuldung nach § 491 Abs. 5 sind erfüllt. Die Grundinformation bleibt nach einem anderen Muster geschuldet."
      adjusted [informationDutyRule adjusted, prescribedInformationFormRule adjusted .reschedulingAnnexFive,
        prescribedInformationFormRule adjusted .generalAnnexFour, informationProvidedRule adjusted modifiedInformation,
        explanationsDutyRule adjusted, personalizationNoticeRule adjusted personalized],
    demo "REGULAERES-IMMOBILIENDARLEHEN-ESIS" "Eine Grundpfandsicherheit trägt den regulären Immobiliar-Verbraucherdarlehensvertrag."
      mortgage [informationDutyRule mortgage, prescribedInformationFormRule mortgage .immovableAnnexSix],
    demo "RECHTZEITIGKEIT-DER-UNTERLAGEN-OFFEN" "Der Zugang des Formulars ist vor Abgabe der Darlehenserklärung belegt. Seine Rechtzeitigkeit im Einzelfall bleibt offen."
      ordinary [informationProvidedRule ordinary { formInformation with timelyForThisDeclaration := .unknown }],
    demo "DARLEHENSERKLAERUNG-ERST-NACH-VERTRAGSABSCHLUSS" "Die als maßgeblich bezeichnete Verbrauchererklärung datiert eindeutig nach dem bereits festgestellten Vertragsschluss."
      ordinary [informationProvidedRule ordinary { formInformation with declaration := declarationAfterClosing }],
    demo "DARLEHENSGEBER-ABSCHLUSSBEREIT" "Die Abschlussbereitschaft der bezeichneten Darlehensgeberin ist für den vorvertraglichen Zeitpunkt belegt."
      ordinary [claimToDraftRule ordinary ready, draftClaimSuspendedRule ordinary ready],
    let unwilling := { ready with readyAtThisCheck := .no }
    demo "DARLEHENSGEBER-NOCH-NICHT-ABSCHLUSSBEREIT" "Die konkret zuständige Darlehensgeberin ist vor dem vorgesehenen Abschluss nachweislich noch nicht bereit."
      ordinary [claimToDraftRule ordinary unwilling, draftClaimSuspendedRule ordinary unwilling],
    demo "ABSCHLUSSBEREITSCHAFT-OFFEN" "Der Darlehensakte lässt sich für den maßgeblichen Zeitpunkt keine Abschlussbereitschaft entnehmen."
      ordinary [claimToDraftRule ordinary { ready with readyAtThisCheck := .unknown },
        draftClaimSuspendedRule ordinary { ready with readyAtThisCheck := .unknown }],
    demo "BINDENDE-IMMOBILIENBEDINGUNGEN-ENTWURF-AUSHAENDIGEN" "Der Darlehensgeber hat bindende Immobilienkreditbedingungen übermittelt. Ein gesonderter Befund schließt das Widerrufsrecht nach § 495 gerade für dieses Angebot aus."
      mortgage [offerMortgageDraftRule mortgage binding, deliverMortgageDraftRule mortgage binding withoutRight],
    demo "WIDERRUFSRECHT-ANDERER-VERTRAGSENTWURF" "Der §-495-Befund gehört zu einem anderen Dokument. Die Pflicht zum Angebot des Entwurfs beruht eigenständig auf dem bindenden Vorschlag."
      mortgage [offerMortgageDraftRule mortgage binding,
        deliverMortgageDraftRule mortgage binding { withoutRight with offerId := "Fremder Vorschlag" }],
    demo "NUR-UNVERBINDLICHE-WERBUNG" "Die Immobilienkreditinformation ist nachweislich nur Werbung und weder ein Vertragsangebot noch ein bindender Vorschlag zu Vertragsbestimmungen."
      mortgage [offerMortgageDraftRule mortgage { binding with kind := .uncommittedMaterial }],
    demo "ZWECK-UND-FINANZEN-PLUS-DETAILS" "Vor dem Abschluss erklärt die Darlehensgeberin Eignung, Hauptmerkmale, Folgen und Risiken für die konkrete Darlehensnehmerin."
      ordinary [explanationsDutyRule ordinary, adequateExplanationsGivenRule ordinary explanations,
        detailedExplanationsRule ordinary .unknown, detailedExplanationsGivenRule ordinary explanations .unknown],
    demo "DETAILPFLICHT-BEIM-IMMOBILIARDARLEHEN-OFFEN" "Die angemessene Erläuterung ist geschuldet. Ob die benannten Detailinhalte in dieser Immobilienkonstellation erforderlich sind, ist ungeklärt."
      mortgage [explanationsDutyRule mortgage, detailedExplanationsRule mortgage .unknown],
    demo "ZAHLUNGSAUSFALL-NICHT-ERKLAERT" "Die Erläuterung der Folgen von Zahlungsverzug oder Zahlungsausfall fehlt ausdrücklich."
      ordinary [detailedExplanationsGivenRule ordinary { explanations with explainsLateOrMissedPayments := .no } .unknown],
    demo "BEIDE-PAKETLEISTUNGEN-GESONDERT-ERLAEUTERT" "Beide bezeichneten Zusatzleistungen sind zusammen mit dem Darlehen angeboten. Die Verbraucherinneninformation erläutert ihre Kündigbarkeit und die Folgen."
      ordinary [bundledServicesExplanationRule ordinary bundle, bundledServicesExplainedRule ordinary bundle bundleStatement],
    demo "NUR-EINE-PAKETLEISTUNG-ERKLAERT" "Die vollständige geprüfte Erklärung erfasst nur eine von zwei Paketleistungen."
      ordinary [bundledServicesExplainedRule ordinary bundle { bundleStatement with services := ["Zusatzleistung A"] }],
    demo "OEFFENTLICHE-FOERDERUNG-NUR-BESONDERE-MERKMALE" "Die Voraussetzungen des Förderdarlehens sind belegt. Die drei einschlägigen Merkmalgruppen wurden vor Abgabe der Vertragserklärung auf dauerhaftem Datenträger übermittelt."
      preferentialMortgage [preferentialInformationDutyRule preferentialMortgage,
        preferentialInformationGivenRule preferentialMortgage special, informationDutyRule preferentialMortgage],
    demo "FOERDERINFORMATION-NACH-VERBRAUCHERERKLAERUNG" "Der Informationszeitpunkt liegt vor Vertragsabschluss, aber eindeutig nach Abgabe der einschlägigen Darlehenserklärung des Verbrauchers."
      preferentialMortgage [preferentialInformationGivenRule preferentialMortgage { special with delivery := sent "Verspätete Unterrichtung" (day 5) }],
    demo "FOERDERDARLEHENSERKLAERUNG-ERST-NACH-ABSCHLUSS" "Die vorgesehene Bezugserklärung der Verbraucherin liegt erst nach dem festgestellten Abschluss des Förderdarlehens."
      preferentialMortgage [preferentialInformationGivenRule preferentialMortgage { special with borrowerDeclaration := declarationAfterClosing }],
    demo "FOERDERMEDIUM-OFFEN" "Ob das Informationsmedium die persönliche Aufbewahrung und unveränderte Wiedergabe erlaubt, bleibt offen."
      preferentialMortgage [preferentialInformationGivenRule preferentialMortgage { special with medium := .unknown }],
    demo "AUTOMATISCH-PERSONALISIERTER-ENTWURF" "Der konkrete übermittelte Bedingungsentwurf beruht nachweislich auf automatisierter Verarbeitung personenbezogener Daten. Der Hinweis ist verständlich erteilt."
      ordinary [personalizationNoticeRule ordinary personalized, personalizationNoticeGivenRule ordinary personalized notification,
        privacyDutiesPreservedRule ordinary personalized],
    demo "PERSONALISIERTER-ENTWURF-VOR-REFORMSTICHTAG" "Der personalisierte Entwurf wurde vor dem 20. November 2026 übermittelt. Der bezeichnete Darlehensvertrag kam später zustande."
      ordinary [personalizationNoticeRule ordinary beforeReformPersonalized],
    demo "PERSONALISIERTER-ENTWURF-AM-REFORMSTICHTAG" "Der personalisierte Entwurf wurde am 20. November 2026 tatsächlich an den Darlehensnehmer übermittelt."
      ordinary [personalizationNoticeRule ordinary onReformPersonalized],
    demo "ZEITPUNKT-DES-PERSONALISIERTEN-ENTWURFS-STREITIG" "Unterschiedliche Datierungen der Übermittlung lassen offen, ob die neue Informationspflicht bereits galt."
      ordinary [personalizationNoticeRule ordinary { personalized with document := { personalized.document with
        received := .disputed } }],
    demo "ALLGEMEINES-VERTRAGSPRODUKT-NICHT-PERSONALISIERT" "Daten wurden verarbeitet, doch der an die Verbraucherin übermittelte Entwurf ist gerade nicht aufgrund dieser Daten personalisiert."
      ordinary [personalizationNoticeRule ordinary { personalized with personalizedForThisBorrower := .no }],
    demo "DATENVERARBEITUNG-AUTOMATISIERT-OFFEN" "Das individualisierte Angebot wurde übermittelt. Die Bezugnahme auf eine automatisierte Verarbeitung personenbezogener Daten ist offen."
      ordinary [personalizationNoticeRule ordinary { personalized with basedOnAutomatedProcessingOfPersonalData := .unknown }]]
}

end GermanLegalLean.BGB.ConsumerLoanPrecontractInformation
