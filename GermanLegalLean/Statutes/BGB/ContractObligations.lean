import GermanLegalLean.Statutes.BGB.PerformanceBreach
import GermanLegalLean.Statutes.BGB.Form

namespace GermanLegalLean.BGB.ContractObligations

open PerformanceBreach (Demand Expense Extent Impediment Occurrence Record)

abbrev agreementSource := "bgb.311.1.1.agreement"
abbrev assentExceptionSource := "bgb.311.1.1.statutory-deviation"
abbrev protectiveDutiesSource := "bgb.311.2.1.protective-duties"
abbrev negotiationSource := "bgb.311.2.1.negotiations"
abbrev preparationSource := "bgb.311.2.2.preparations"
abbrev contactSource := "bgb.311.2.3.similar-contact"
abbrev thirdPartySource := "bgb.311.3.1.nonparty-duties"
abbrev trustSource := "bgb.311.3.2.particular-trust"
abbrev obstacleSource := "bgb.311a.1.1.no-effectiveness-obstacle"
abbrev choiceSource := "bgb.311a.2.1.remedy-choice"
abbrev exculpationSource := "bgb.311a.2.2.excusable-ignorance"
abbrev correspondingSource := "bgb.311a.2.3.extent-and-restitution"
abbrev landFormSource := "bgb.311b.1.1.land-form"
abbrev landCureSource := "bgb.311b.1.2.land-cure"
abbrev futureAssetsSource := "bgb.311b.2.1.future-assets"
abbrev currentAssetsSource := "bgb.311b.3.1.current-assets"
abbrev estateSource := "bgb.311b.4.1.living-estate"
abbrev estateBenefitsSource := "bgb.311b.4.2.living-estate-interests"
abbrev estateExceptionSource := "bgb.311b.5.1.statutory-heirs-exception"
abbrev estateFormSource := "bgb.311b.5.2.heirs-form"
abbrev accessorySource := "bgb.311c.1.accessory-obligation"
abbrev statutoryNullitySource := "bgb.125.1.statutory-form-invalidity"

inductive Effect where
  | contractRequired | alternateStatutoryBasis | protectiveDuties | nonpartyProtectiveDuties
  | initialImpedimentNoBar | initialImpedimentExcused | damages (extent : Extent)
  | expenses | wholeDamagesRestricted | returnPerformance
  | notarialFormRequired | landFormDefect | landFormCured | futureAssetsVoid
  | estateAgreementVoid | statutoryHeirsException | estateFormNullity | accessoryCovered
  deriving BEq, Repr

def Effect.text : Effect → String
  | .contractRequired => "Die rechtsgeschäftliche Begründung oder Inhaltsänderung erfordert Vertrag zwischen den Beteiligten."
  | .alternateStatutoryBasis => "Eine bezeichnete gesetzliche Abweichung verdrängt das Vertragserfordernis."
  | .protectiveDuties => "Aus diesem Kontakt entsteht ein Schuldverhältnis mit Rücksichtnahmepflichten nach § 241 Abs. 2."
  | .nonpartyProtectiveDuties => "Auch die bezeichnete Nichtvertragspartei ist am Schuldverhältnis mit Pflichten nach § 241 Abs. 2 beteiligt."
  | .initialImpedimentNoBar => "Das anfängliche Leistungshindernis steht für sich der Wirksamkeit des Vertrags nicht entgegen."
  | .initialImpedimentExcused => "Die Rechtsbehelfe aus § 311a Abs. 2 Satz 1 scheiden wegen unverschuldeter Unkenntnis bei Vertragsschluss aus."
  | .damages extent => s!"Schadensersatz statt der Leistung ist {extent.label} als Wahlalternative eröffnet."
  | .expenses => "Die bezeichnete Aufwendung kann anstelle des Schadensersatzes im Umfang des § 284 ersetzt verlangt werden."
  | .wholeDamagesRestricted => "Der Schadensersatz statt der ganzen Leistung ist nach § 281 Abs. 1 Satz 2 oder 3 beschränkt."
  | .returnPerformance => "Für das bereits Geleistete kann der Schuldner Rückgewähr nach §§ 346–348 verlangen."
  | .notarialFormRequired => "Der bezeichnete Verpflichtungsvertrag bedarf der notariellen Beurkundung."
  | .landFormDefect => "Der anfängliche Formmangel des Grundstücksvertrags ist am Bewertungszeitpunkt noch nicht geheilt."
  | .landFormCured => "Auflassung und Eintragung heilen den Formmangel des Vertrags seinem ganzen Inhalt nach."
  | .futureAssetsVoid => "Die bezeichnete Verpflichtung hinsichtlich künftigen Vermögens ist nach § 311b Abs. 2 nichtig."
  | .estateAgreementVoid => "Der Vertrag über den Nachlass eines lebenden Dritten oder das bezeichnete Recht daran ist nach § 311b Abs. 4 nichtig."
  | .statutoryHeirsException => "Die bezeichnete Vereinbarung unter künftigen gesetzlichen Erben ist von § 311b Abs. 4 ausgenommen."
  | .estateFormNullity => "Die Vereinbarung ist im Formprüfungsausschnitt nach § 125 Satz 1 nichtig."
  | .accessoryCovered => "Die Verpflichtung erstreckt sich im Zweifel auf das bezeichnete Zubehör."

inductive Change where
  | create | modify | other
  deriving BEq, Repr

structure RelationshipFacts where
  asOf : Tick
  relation : String
  change : Change := .other
  byLegalAct : Evidence := .unknown
  statutoryDeviation : Evidence := .unknown
  negotiations : Record Occurrence := {}
  preparations : Record Occurrence := {}
  permissionToAffect : Evidence := .unknown
  entrustedInterests : Evidence := .unknown
  inContemplationOfTransaction : Evidence := .unknown
  similarBusinessContact : Record Occurrence := {}
  nonparty : Evidence := .unknown
  particularTrust : Record Occurrence := {}
  seriousInfluence : Record Occurrence := {}
  trustCausedInfluence : Evidence := .unknown
  otherNonpartyGround : Evidence := .unknown
  deriving Repr

def relationshipRules (f : RelationshipFacts) : List (Branch Effect) :=
  let scope := Guard.check "Bezeichnetes Schuldverhältnis identifiziert" (!f.relation.isEmpty)
  let change := Guard.all [scope, .check "Begründung oder Inhaltsänderung"
    (f.change == .create || f.change == .modify),
    .fact "Vorgesehene Begründung oder Änderung durch Rechtsgeschäft" f.byLegalAct [agreementSource]]
  let deviation := Guard.fact "Eine konkrete gesetzliche Regelung erlaubt hier die Änderung oder Begründung auf anderem Wege"
    f.statutoryDeviation [assentExceptionSource]
  let contact := fun (record : Record Occurrence) label source => record.guard label [source] fun event =>
    event.observed f.asOf label [source]
  let negotiations := contact f.negotiations "Aufnahme konkreter Vertragsverhandlungen" negotiationSource
  let preparation := Guard.all [contact f.preparations "Anbahnung des bezeichneten Vertrags" preparationSource,
    .fact "Kontakt im Hinblick auf die mögliche rechtsgeschäftliche Beziehung" f.inContemplationOfTransaction [preparationSource],
    .any [.fact "Der andere Teil erhält Gelegenheit zur Einwirkung auf eigene Rechte, Rechtsgüter oder Interessen"
      f.permissionToAffect [preparationSource],
      .fact "Der eine Teil vertraut dem anderen eigene Rechte, Rechtsgüter oder Interessen an" f.entrustedInterests [preparationSource]]]
  let similar := contact f.similarBusinessContact "Rechtlich vergleichbarer geschäftlicher Kontakt" contactSource
  let nonparty := Guard.all [scope,
    .fact "Die bezeichnete Person soll nicht selbst Vertragspartei werden" f.nonparty [thirdPartySource]]
  let trust := f.particularTrust.guard "Besondere persönliche Vertrauensinanspruchnahme" [trustSource] fun assumption =>
    f.seriousInfluence.guard "Erhebliche Beeinflussung von Verhandlungen oder Vertragsschluss" [trustSource] fun influence => .all [
      assumption.observed f.asOf "Besondere persönliche Vertrauensinanspruchnahme" [trustSource],
      influence.observed f.asOf "Erhebliche Beeinflussung von Verhandlungen oder Vertragsschluss" [trustSource],
      .check "Vertrauensinanspruchnahme spätestens bei der von ihr beeinflussten Entscheidung"
        (assumption.atTime ≤ influence.atTime),
      .fact "Gerade die persönliche Vertrauensinanspruchnahme verursachte die erhebliche Beeinflussung"
        f.trustCausedInfluence [trustSource]]
  let other := Guard.fact "Eine gesondert rechtlich beurteilte Grundlage der Einbeziehung der Nichtvertragspartei liegt vor"
    f.otherNonpartyGround [thirdPartySource]
  [⟨"agreement-required", [agreementSource], f.relation, .contractRequired, .all [change, .deny deviation], none⟩,
   ⟨"statutory-exception-to-agreement", [assentExceptionSource], f.relation, .alternateStatutoryBasis, .all [change, deviation], none⟩,
   ⟨"duties-from-negotiations", [protectiveDutiesSource, negotiationSource], f.relation, .protectiveDuties, .all [scope, negotiations], none⟩,
   ⟨"duties-from-preparations", [protectiveDutiesSource, preparationSource], f.relation, .protectiveDuties, .all [scope, preparation], none⟩,
   ⟨"duties-from-similar-contact", [protectiveDutiesSource, contactSource], f.relation, .protectiveDuties, .all [scope, similar], none⟩,
   ⟨"duties-of-third-party-personal-trust", [thirdPartySource, trustSource], f.relation,
     .nonpartyProtectiveDuties, .all [nonparty, trust], none⟩,
   ⟨"duties-of-third-party-other-basis", [thirdPartySource], f.relation, .nonpartyProtectiveDuties, .all [nonparty, other], none⟩]

structure InitialLoss where
  observedAt : Option Tick := none
  harmInsteadOfPerformance : Evidence := .unknown
  causedByObstacle : Evidence := .unknown
  deriving Repr

structure InitialFacts where
  asOf : Tick
  contract : Occurrence
  obstacle : Record Impediment := {}
  debtorKnewAtFormation : Evidence := .unknown
  responsibleForIgnoranceAtFormation : Evidence := .unknown
  loss : InitialLoss := {}
  performance : PerformanceBreach.Performance := { fromTime := 0 }
  expense : Option (Tick × Expense) := none
  demand : Record Demand := {}
  deriving Repr

def InitialFacts.obstacleAtFormation (f : InitialFacts) (time : Tick) : Guard := .all [
  .check "Bezeichneter Vertrag identifiziert" (!f.contract.name.isEmpty),
  f.contract.observed time "Schluss des bezeichneten Vertrags" [obstacleSource],
  f.obstacle.guard "Befreiung gerade von der bezeichneten Leistung" [obstacleSource] fun obstacle => .all [
    obstacle.occurred time [obstacleSource],
    .check "Genau das leistungsbefreiende Hindernis lag spätestens bei Vertragsschluss vor"
      (obstacle.underlyingSince ≤ f.contract.atTime)]]

def InitialFacts.excused (f : InitialFacts) : Guard := .all [
  .deny (.fact "Der Schuldner kannte das Hindernis bei Vertragsschluss" f.debtorKnewAtFormation [exculpationSource]),
  .deny (.fact "Der Schuldner hat Unkenntnis des Hindernisses bei Vertragsschluss zu vertreten"
    f.responsibleForIgnoranceAtFormation [exculpationSource])]

def InitialFacts.remedyBasis (f : InitialFacts) (time : Tick) : Guard :=
  .all [f.obstacleAtFormation time, .deny f.excused]

def InitialFacts.damages (f : InitialFacts) (extent : Extent) (time : Tick) : Guard := .all [
  f.remedyBasis time, f.performance.permitsExtent extent time,
  .fact "Ersatzfähiger Schaden statt der Leistung im bezeichneten Umfang" f.loss.harmInsteadOfPerformance [choiceSource],
  .fact "Gerade das anfängliche Leistungshindernis verursachte den Schaden" f.loss.causedByObstacle [choiceSource],
  match f.loss.observedAt with
  | none => .fact "Schadenszeitpunkt ab Eintritt der vertraglichen Leistungspflicht" .unknown [choiceSource]
  | some damageAt => .check s!"Schaden statt der Leistung tritt zu t={damageAt} zwischen Schluss und Bewertung ein"
      (f.contract.atTime ≤ damageAt && damageAt ≤ time)]

def initialRules (f : InitialFacts) : List (Branch Effect) :=
  let subject := f.contract.name
  let sc := [choiceSource, exculpationSource, correspondingSource]
  let pre := f.remedyBasis f.asOf
  let restitution := f.demand.guard "Schadensersatzverlangen statt der ganzen Leistung"
      [correspondingSource, PerformanceBreach.reimbursementSource] fun demand => .all [
    demand.occurrence.observed f.asOf "Empfangenes Ersatzverlangen" [correspondingSource],
    .check "Das Verlangen betrifft Schadensersatz statt der ganzen Leistung" (demand.extent == .whole),
    .fact "Verlangen betrifft genau diese vom Hindernis erfasste Leistung"
      demand.forThisPerformanceInLieu [correspondingSource],
    f.damages .whole demand.occurrence.atTime,
    .fact "Der Gläubiger hat eine Leistung des Schuldners empfangen"
      f.performance.receivedPartialOrDefectivePerformance [PerformanceBreach.reimbursementSource]]
  let damagesBranches := [Extent.affected, .whole].map fun extent =>
    Branch.mk (if extent == .whole then "initial-whole-damages" else "initial-affected-damages")
      sc subject (.damages extent) (f.damages extent f.asOf) none
  [⟨"initial-impediment-alone-no-bar", [obstacleSource], subject, .initialImpedimentNoBar,
      f.obstacleAtFormation f.asOf, none⟩,
   ⟨"initial-impediment-exculpatory-exception", [exculpationSource], subject, .initialImpedimentExcused,
      .all [f.obstacleAtFormation f.asOf, f.excused], none⟩,
   ⟨"initial-no-whole-damages", [correspondingSource, PerformanceBreach.partialSource, PerformanceBreach.defectSource],
      subject, .wholeDamagesRestricted, .all [pre, f.performance.observed f.asOf,
        .any [f.performance.partialBar, f.performance.defectBar]], none⟩,
   ⟨"initial-return-performance-after-demand", [correspondingSource, PerformanceBreach.reimbursementSource],
      subject, .returnPerformance, restitution, none⟩] ++ damagesBranches ++
  f.expense.toList.map (fun (time, expense) => ⟨"initial-expenses-instead-of-damages",
    [choiceSource, PerformanceBreach.expenditureSource, PerformanceBreach.purposeSource], expense.item, .expenses,
    .all [pre, .check s!"Aufwendung zu t={time} bis zum Bewertungszeitpunkt" (time ≤ f.asOf),
      expense.reliance, expense.purpose], none⟩)

inductive LandCommitment where
  | transferOwnership | acquireOwnership | other | unknown | disputed
  deriving BEq, Repr

inductive PropertyExtent where
  | entirety | fraction | namedAsset | unknown | disputed
  deriving Repr

inductive PropertyCommitment where
  | giveOwnership | grantUsufruct | other | unknown | disputed
  deriving Repr

inductive PropertyTime where
  | current | future | unknown | disputed
  deriving Repr

inductive EstateConcern where
  | estate | statutoryShare | compulsoryShare | legacy | other | unknown | disputed
  deriving Repr

structure LandAct where
  parcel : String
  event : Occurrence
  appliesToThisContract : Evidence := .unknown
  deriving Repr

structure FormalContract where
  asOf : Tick
  contract : Occurrence
  deriving Repr

def FormalContract.scope (f : FormalContract) (sources : List String) : Guard := .all [
  .check "Bezeichneter Verpflichtungsvertrag identifiziert" (!f.contract.name.isEmpty),
  f.contract.observed f.asOf "Schluss des Verpflichtungsvertrags" sources]

structure LandFacts extends FormalContract where
  parcel : String
  commitment : LandCommitment := .unknown
  notarialFormAtConclusion : Evidence := .unknown
  conveyance : Record LandAct := {}
  registration : Record LandAct := {}
  deriving Repr

def LandFacts.landScope (f : LandFacts) : Guard := .all [f.toFormalContract.scope [landFormSource],
  .check "Betroffenes Grundstück des Verpflichtungsvertrags identifiziert" (!f.parcel.isEmpty),
  .fact "Ein Teil verpflichtet sich zur Übertragung oder zum Erwerb des Grundeigentums"
    (match f.commitment with
      | .transferOwnership | .acquireOwnership => .yes | .other => .no
      | .unknown => .unknown | .disputed => .disputed) [landFormSource]]

def LandFacts.landAct (f : LandFacts) (record : Record LandAct) (label : String) : Guard :=
  record.guard label [landCureSource] fun act => .all [
    act.event.observed f.asOf label [landCureSource],
    .check (label ++ " betrifft das Grundstück aus diesem Verpflichtungsgeschäft") (act.parcel == f.parcel),
    .fact (label ++ " ist gerade für die Heilung dieses Vertrags einschlägig")
      act.appliesToThisContract [landCureSource]]

def landRules (f : LandFacts) : List (Branch Effect) :=
  let missing := Guard.deny (.fact "Die notarielle Form des Verpflichtungsvertrags war bei Vertragsschluss gewahrt"
    f.notarialFormAtConclusion [landFormSource, landCureSource])
  let formalDefect := Guard.all [f.landScope, missing]
  let cured := Guard.all [f.landAct f.conveyance "Wirksame Auflassung",
    f.landAct f.registration "Einschlägige Eigentumseintragung in das Grundbuch"]
  let cureAt := f.conveyance.selected.bind fun conveyance =>
    f.registration.selected.map fun registration => max f.contract.atTime (max conveyance.event.atTime registration.event.atTime)
  [⟨"land-obligation-notarial-form", [landFormSource], f.contract.name, .notarialFormRequired,
    f.landScope, some f.contract.atTime⟩,
   ⟨"land-defect-before-cure", [landFormSource, landCureSource], f.contract.name, .landFormDefect,
    .all [formalDefect, .deny cured], none⟩,
   ⟨"land-defect-cured", [landCureSource], f.contract.name, .landFormCured,
    .all [formalDefect, cured], cureAt⟩]

structure AssetFacts extends FormalContract where
  assetTime : PropertyTime := .unknown
  extent : PropertyExtent := .unknown
  commitment : PropertyCommitment := .unknown
  deriving Repr

def assetRules (f : AssetFacts) : List (Branch Effect) :=
  let sources := [futureAssetsSource, currentAssetsSource]
  let scope := Guard.all [f.toFormalContract.scope sources,
    .fact "Das gesamte eigene Vermögen oder ein Bruchteil davon ist Vertragsgegenstand" (match f.extent with
      | .entirety | .fraction => .yes | .namedAsset => .no | .unknown => .unknown | .disputed => .disputed) sources,
    .fact "Ein Teil verpflichtet sich zur Übertragung oder Belastung mit einem Nießbrauch" (match f.commitment with
      | .giveOwnership | .grantUsufruct => .yes | .other => .no | .unknown => .unknown | .disputed => .disputed) sources]
  let future := Guard.fact "Der Vertrag betrifft hier künftiges statt gegenwärtiges eigenes Vermögen"
    (match f.assetTime with
     | .future => .yes
     | .current => .no
     | .unknown => .unknown
     | .disputed => .disputed) sources
  [⟨"future-assets-agreement-void", [futureAssetsSource], f.contract.name, .futureAssetsVoid,
    .all [scope, future], some f.contract.atTime⟩,
   ⟨"current-assets-agreement-form", [currentAssetsSource], f.contract.name, .notarialFormRequired,
    .all [scope, .deny future], some f.contract.atTime⟩]

structure EstateFacts extends FormalContract where
  concern : EstateConcern := .unknown
  thirdPersonAliveAtConclusion : Evidence := .unknown
  amongFutureStatutoryHeirs : Evidence := .unknown
  concernsShareOfOneOfThem : Evidence := .unknown
  formEvidenceAtConclusion : Form.Facts := {}
  varyingConsequenceOfDefectiveForm : Evidence := .unknown
  deriving Repr

def EstateFacts.scope (f : EstateFacts) : Guard :=
  let sources := [estateSource, estateBenefitsSource, estateExceptionSource, estateFormSource]
  .all [f.toFormalContract.scope sources,
    .fact "Der Dritte lebte bei Vertragsschluss" f.thirdPersonAliveAtConclusion sources]

def EstateFacts.matchesConcern (f : EstateFacts) (label source : String)
    (includesConcern : EstateConcern → Bool) : Guard :=
  .fact label (match f.concern with
    | .unknown => .unknown | .disputed => .disputed
    | concern => if includesConcern concern then .yes else .no) [source]

def EstateFacts.heirsException (f : EstateFacts) : Guard := .all [
  f.matchesConcern "Vertragsgegenstand ist der gesetzliche Erbteil oder Pflichtteil" estateExceptionSource (fun
    | .statutoryShare | .compulsoryShare => true | _ => false),
  .fact "Vertrag ist unter künftigen gesetzlichen Erben geschlossen" f.amongFutureStatutoryHeirs [estateExceptionSource],
  .fact "Vertrag betrifft den gesetzlichen Erbteil oder Pflichtteil eines an diesem Vertrag Beteiligten"
    f.concernsShareOfOneOfThem [estateExceptionSource]]

def estateRules (f : EstateFacts) : List (Branch Effect) :=
  let general := f.matchesConcern "Vertragsgegenstand ist der Nachlass oder gesetzliche Erbteil" estateSource fun
    | .estate | .statutoryShare => true | _ => false
  let benefits := f.matchesConcern "Vertragsgegenstand ist der Pflichtteil oder ein Vermächtnis" estateBenefitsSource fun
    | .compulsoryShare | .legacy => true | _ => false
  let withinException := Guard.all [f.scope, f.heirsException]
  let subject := f.contract.name
  let form : Form.Request := {
    subject, kind := .notarial, origin := .statutory, requirementEstablished := .yes,
    statutoryConsequenceVaries := f.varyingConsequenceOfDefectiveForm, facts := f.formEvidenceAtConclusion }
  [⟨"living-third-party-estate-void", [estateSource, estateExceptionSource], subject, .estateAgreementVoid,
    .all [f.scope, general, .deny f.heirsException], some f.contract.atTime⟩,
   ⟨"living-estate-benefit-agreement-void", [estateBenefitsSource, estateExceptionSource], subject, .estateAgreementVoid,
    .all [f.scope, benefits, .deny f.heirsException], some f.contract.atTime⟩,
   ⟨"future-statutory-heirs-exception", [estateExceptionSource], subject, .statutoryHeirsException,
    withinException, some f.contract.atTime⟩,
   ⟨"future-statutory-heirs-notarial-form", [estateFormSource], subject, .notarialFormRequired,
    withinException, some f.contract.atTime⟩,
   ⟨"future-statutory-heirs-form-nullity", [estateFormSource, statutoryNullitySource], subject, .estateFormNullity,
    .all [withinException, Form.nullity form], some f.contract.atTime⟩]

structure AccessoryFacts where
  asOf : Tick
  duty : Occurrence
  mainThing : String
  allegedAccessory : String
  saleOrEncumbranceObligation : Evidence := .unknown
  accessoryUnderApplicableRules : Evidence := .unknown
  contraryInterpretation : Evidence := .unknown
  deriving Repr

def accessoryRuleUsing (f : AccessoryFacts) (quality : Guard) : Branch Effect :=
  ⟨"obligation-includes-accessory-by-default", [accessorySource], f.duty.name, .accessoryCovered, .all [
    f.duty.observed f.asOf "Bezeichnete Verpflichtung über die Hauptsache" [accessorySource],
    .check s!"Hauptsache {f.mainThing} und Zubehör {f.allegedAccessory} sind verschieden und identifiziert"
      (!f.mainThing.isEmpty && !f.allegedAccessory.isEmpty && f.mainThing != f.allegedAccessory),
    .fact "Bezeichnete Pflicht dient der Veräußerung oder Belastung der Hauptsache"
      f.saleOrEncumbranceObligation [accessorySource],
    quality,
    .deny (.fact "Bezeichnete Verpflichtung erfasst nach konkreter Auslegung das Zubehör nicht"
      f.contraryInterpretation [accessorySource])], some f.duty.atTime⟩

def accessoryRule (f : AccessoryFacts) : Branch Effect :=
  accessoryRuleUsing f (.fact "Gegenstand ist Zubehör genau dieser Hauptsache nach insbesondere §§ 97–98"
    f.accessoryUnderApplicableRules [accessorySource])

private def happened (name : String) (atTime : Tick) : Occurrence := ⟨name, atTime, .yes⟩
private def only (item : α) : Record α := ⟨some item, .yes⟩
private def absent : Record α := { closed := .yes }

def demoRelationship : RelationshipFacts := {
  asOf := 20, relation := "Schuldverhältnis Z", change := .modify,
  byLegalAct := .yes, statutoryDeviation := .no, negotiations := absent, preparations := absent,
  similarBusinessContact := absent, particularTrust := absent, seriousInfluence := absent,
  nonparty := .no, otherNonpartyGround := .no }

def demoAccess : RelationshipFacts := { demoRelationship with
  change := .other, negotiations := only (happened "Verhandlung" 11),
  preparations := only (happened "Zugang zum Prüfgelände" 8),
  permissionToAffect := .yes, entrustedInterests := .no, inContemplationOfTransaction := .yes,
  similarBusinessContact := only (happened "Vergleichbarer Kontakt" 17) }

def demoTrust : RelationshipFacts := { demoRelationship with
  change := .other, nonparty := .yes, particularTrust := only (happened "Persönlicher Vertrauensappell" 12),
  seriousInfluence := only (happened "Erheblicher Einfluss auf Entscheidung" 18), trustCausedInfluence := .yes }

def demoObstacle : Impediment := {
  underlyingSince := 4, event := happened "Objektive Leistungsbefreiung" 10,
  regime := .impossibleForAll, requirements := .yes }

def demoExpense : Expense := {
  item := "Versandvorbereitung", made := .yes, relyingOnPerformance := .yes,
  reasonablyIncurred := .yes, wouldAchievePurposeWithoutBreach := .yes }

def demoInitial : InitialFacts := {
  asOf := 30, contract := happened "Vertrag über P" 10, obstacle := only demoObstacle,
  debtorKnewAtFormation := .yes, responsibleForIgnoranceAtFormation := .no,
  loss := { observedAt := some 15, harmInsteadOfPerformance := .yes, causedByObstacle := .yes },
  performance := { fromTime := 10, state := .omitted, receivedPartialOrDefectivePerformance := .no },
  expense := some (13, demoExpense), demand := absent }

def demoPartial : InitialFacts := { demoInitial with performance := {
  fromTime := 14, state := .part, creditorHasInterestInPart := .yes, receivedPartialOrDefectivePerformance := .yes } }

def demoDemand : InitialFacts := { demoPartial with
  performance := { demoPartial.performance with creditorHasInterestInPart := .no },
  demand := only ⟨happened "Ganzes Ersatzverlangen" 19, .whole, .yes⟩ }

def demoLand : LandFacts := {
  asOf := 30, contract := happened "Grundstückskaufvertrag" 10, notarialFormAtConclusion := .no,
  parcel := "Flurstück L", commitment := .acquireOwnership,
  conveyance := only ⟨"Flurstück L", happened "Auflassung" 15, .yes⟩,
  registration := only ⟨"Flurstück L", happened "Eigentumseintragung" 24, .yes⟩ }

def demoAssets : AssetFacts := {
  asOf := 30, contract := happened "Vermögensvertrag" 10, assetTime := .future,
  extent := .fraction, commitment := .grantUsufruct }

def demoEstate : EstateFacts := {
  asOf := 30, contract := happened "Erbteilvereinbarung" 10, concern := .statutoryShare,
  thirdPersonAliveAtConclusion := .yes, amongFutureStatutoryHeirs := .yes,
  concernsShareOfOneOfThem := .yes, varyingConsequenceOfDefectiveForm := .no,
  formEvidenceAtConclusion := {
    declarations := .bilateral {} {}, jointNotarialRecording := .no,
    recordedOffer := .no, recordedAcceptance := .no, judicialSettlement := .no } }

def demoAccessory : AccessoryFacts := {
  asOf := 25, duty := happened "Verpflichtung zum Verkauf der Werkstattmaschine" 20,
  mainThing := "Werkstattmaschine", allegedAccessory := "gesondertes Werkzeug",
  saleOrEncumbranceObligation := .yes, accessoryUnderApplicableRules := .yes, contraryInterpretation := .no }

def has (branches : List (Branch Effect)) (effect : Effect) : Bool :=
  (supportedBranches branches).any (·.outcome == effect)

def atTime (branches : List (Branch Effect)) (effect : Effect) : Option Tick :=
  ((supportedBranches branches).find? (·.outcome == effect)).bind (·.eventAt)

theorem agreementExceptionsAreLocal :
    has (relationshipRules demoRelationship) .contractRequired = true ∧
    has (relationshipRules { demoRelationship with change := .create }) .contractRequired = true ∧
    has (relationshipRules { demoRelationship with statutoryDeviation := .yes }) .contractRequired = false ∧
    has (relationshipRules { demoRelationship with statutoryDeviation := .yes }) .alternateStatutoryBasis = true ∧
    has (relationshipRules { demoRelationship with statutoryDeviation := .unknown }) .contractRequired = false := by decide

def held (branches : List (Branch Effect)) (id : String) : Bool :=
  (supportedBranches branches).any (·.id == id)

theorem contactRoutes :
    held (relationshipRules demoAccess) "duties-from-negotiations" = true ∧
    held (relationshipRules demoAccess) "duties-from-preparations" = true ∧
    held (relationshipRules demoAccess) "duties-from-similar-contact" = true ∧
    held (relationshipRules { demoAccess with permissionToAffect := .no, entrustedInterests := .yes })
      "duties-from-preparations" = true ∧
    held (relationshipRules { demoAccess with permissionToAffect := .no }) "duties-from-preparations" = false ∧
    held (relationshipRules { demoAccess with asOf := 16 }) "duties-from-similar-contact" = false := by decide

theorem particularTrustMustInfluence :
    has (relationshipRules demoTrust) .nonpartyProtectiveDuties = true ∧
    has (relationshipRules { demoTrust with nonparty := .no }) .nonpartyProtectiveDuties = false ∧
    has (relationshipRules { demoTrust with asOf := 17 }) .nonpartyProtectiveDuties = false ∧
    has (relationshipRules { demoTrust with trustCausedInfluence := .no }) .nonpartyProtectiveDuties = false ∧
    has (relationshipRules { demoTrust with particularTrust := absent, otherNonpartyGround := .yes })
      .nonpartyProtectiveDuties = true := by decide

theorem initialAndLaterObstaclesDiffer :
    has (initialRules demoInitial) .initialImpedimentNoBar = true ∧
    has (initialRules { demoInitial with obstacle := only { demoObstacle with
      underlyingSince := 11, event := happened "Späteres Hindernis" 11 } }) .initialImpedimentNoBar = false ∧
    has (initialRules { demoInitial with asOf := 9 }) .initialImpedimentNoBar = false ∧
    has (initialRules { demoInitial with loss := { demoInitial.loss with observedAt := some 3 } })
      (.damages .affected) = false := by decide

theorem alternativeRequiresKnowledgeOrResponsibility :
    has (initialRules demoInitial) (.damages .affected) = true ∧
    has (initialRules demoInitial) .expenses = true ∧
    has (initialRules { demoInitial with debtorKnewAtFormation := .no, responsibleForIgnoranceAtFormation := .yes })
      (.damages .affected) = true ∧
    has (initialRules { demoInitial with debtorKnewAtFormation := .no }) .initialImpedimentExcused = true ∧
    has (initialRules { demoInitial with debtorKnewAtFormation := .no }) (.damages .affected) = false ∧
    has (initialRules { demoInitial with debtorKnewAtFormation := .unknown }) (.damages .affected) = false ∧
    has (initialRules { demoInitial with debtorKnewAtFormation := .unknown }) .initialImpedimentExcused = false := by decide

theorem expensePurposeIsIndependentOfDamage :
    has (initialRules { demoInitial with loss := {} }) .expenses = true ∧
    let failedPurpose := { demoExpense with wouldAchievePurposeWithoutBreach := .no }
    has (initialRules { demoInitial with expense := some (13, failedPurpose) }) .expenses = false := by decide

theorem wholeDamagesAndRestitutionHaveAdditionalConditions :
    has (initialRules demoPartial) (.damages .affected) = true ∧
    has (initialRules demoPartial) (.damages .whole) = false ∧
    has (initialRules demoPartial) .wholeDamagesRestricted = true ∧
    has (initialRules demoDemand) .returnPerformance = true ∧
    has (initialRules { demoDemand with asOf := 18 }) .returnPerformance = false ∧
    has (initialRules { demoDemand with demand := only ⟨happened "Teilersatzverlangen" 19, .affected, .yes⟩ })
      .returnPerformance = false ∧
    has (initialRules { demoInitial with performance := { demoInitial.performance with
      state := .defective, insignificantDefect := .yes } }) .wholeDamagesRestricted = true := by decide

theorem landCureNeedsBothEventsAndScope :
    has (landRules { demoLand with asOf := 23 }) .landFormDefect = true ∧
    has (landRules { demoLand with registration := absent }) .landFormCured = false ∧
    has (landRules { demoLand with conveyance := absent }) .landFormCured = false ∧
    has (landRules { demoLand with registration := only ⟨"Flurstück M", happened "Fremde Eintragung" 24, .yes⟩ })
      .landFormCured = false ∧
    has (landRules { demoLand with registration := only ⟨"Flurstück L", happened "Nicht zugeordnete Eintragung" 24, .unknown⟩ })
      .landFormCured = false ∧
    atTime (landRules demoLand) .landFormCured = some 24 ∧
    has (landRules demoLand) .landFormDefect = false ∧
    has (landRules { demoLand with commitment := .transferOwnership }) .notarialFormRequired = true := by decide

theorem assetTimeAndExtentMatter :
    has (assetRules demoAssets) .futureAssetsVoid = true ∧
    has (assetRules { demoAssets with assetTime := .current, extent := .entirety, commitment := .giveOwnership })
      .notarialFormRequired = true ∧
    has (assetRules { demoAssets with extent := .namedAsset }) .futureAssetsVoid = false ∧
    has (assetRules { demoAssets with assetTime := .unknown }) .notarialFormRequired = false := by decide

theorem estateExceptionRequiresStatutoryHeirsAndSuitableShare :
    has (estateRules demoEstate) .statutoryHeirsException = true ∧
    has (estateRules demoEstate) .notarialFormRequired = true ∧
    has (estateRules demoEstate) .estateAgreementVoid = false ∧
    has (estateRules { demoEstate with concern := .estate }) .estateAgreementVoid = true ∧
    has (estateRules { demoEstate with concern := .legacy }) .estateAgreementVoid = true ∧
    has (estateRules { demoEstate with concern := .compulsoryShare }) .statutoryHeirsException = true ∧
    has (estateRules { demoEstate with concernsShareOfOneOfThem := .no }) .estateAgreementVoid = true ∧
    has (estateRules { demoEstate with amongFutureStatutoryHeirs := .unknown }) .estateAgreementVoid = false ∧
    has (estateRules { demoEstate with thirdPersonAliveAtConclusion := .no }) .estateAgreementVoid = false := by decide

theorem estateExceptionStillRequiresValidForm :
    has (estateRules demoEstate) .statutoryHeirsException = true ∧
    has (estateRules demoEstate) .estateFormNullity = true ∧
    has (estateRules demoEstate) .estateAgreementVoid = false ∧
    has (estateRules { demoEstate with formEvidenceAtConclusion := {} }) .estateFormNullity = false ∧
    has (estateRules { demoEstate with formEvidenceAtConclusion := {
      demoEstate.formEvidenceAtConclusion with jointNotarialRecording := .yes } }) .estateFormNullity = false ∧
    has (estateRules { demoEstate with concern := .legacy }) .estateFormNullity = false := by decide

theorem accessoryDefaultStaysWithinObligation :
    (accessoryRule demoAccessory).supported = true ∧
    (accessoryRule { demoAccessory with contraryInterpretation := .yes }).supported = false ∧
    (accessoryRule { demoAccessory with accessoryUnderApplicableRules := .unknown }).supported = false ∧
    (accessoryRule { demoAccessory with saleOrEncumbranceObligation := .no }).supported = false := by decide

private def demoCase (id description : String) (now : Tick) (rules : List (Branch Effect))
    (issues : List String := []) : PackageCase := {
  id := s!"co-{id}", description, findings := rules.map (Branch.map Effect.text), asOf := some now, issues }

def package : Package := {
  id := "contract-obligations", title := "Entstehung von Schuldverhältnissen und Form besonderer Verpflichtungsverträge",
  cases :=
    ([ ("agreement", "Eine rechtsgeschäftliche Änderung ohne gesetzliche Ausnahme erfordert einen Vertrag.", demoRelationship),
       ("agreement-exception", "Eine konkret festgestellte gesetzliche Sonderregel geht vor.", { demoRelationship with statutoryDeviation := .yes }),
       ("agreement-open", "Eine gesetzliche Ausnahme ist ungeklärt.", { demoRelationship with statutoryDeviation := .unknown }),
       ("contacts", "Verhandlungen, Anbahnung mit Einwirkungsmöglichkeit und vergleichbarer Kontakt sind belegt.", demoAccess),
       ("entrusted", "Anvertraute Interessen tragen die Anbahnung ohne Einwirkungserlaubnis.", { demoAccess with permissionToAffect := .no, entrustedInterests := .yes }),
       ("preparation-insufficient", "Ein bloßer Anbahnungszeitpunkt trägt ohne die beiden Qualifikationen keine Rücksichtnahmepflicht aus Nr. 2.", { demoAccess with permissionToAffect := .no }),
       ("nonparty", "Außenstehender beeinflusst die Entscheidung gerade durch besonderes eigenes Vertrauen.", demoTrust),
       ("nonparty-early", "Erheblicher Einfluss liegt noch in der Zukunft.", { demoTrust with asOf := 17 }),
       ("nonparty-other", "Eine gesondert rechtlich beurteilte dritte Fallgruppe bleibt als Schnittstelle sichtbar.", { demoTrust with particularTrust := absent, otherNonpartyGround := .yes })]
      : List (String × String × RelationshipFacts)).map (fun (id, description, f) => demoCase id description f.asOf (relationshipRules f)) ++
    ([ ("initial", "Anfängliches Hindernis, Kenntnis, nachgewiesener Schaden und ersatzfähige Aufwendungen.", demoInitial),
       ("later-obstacle", "Das Hindernis tritt erst nach Vertragsschluss auf.", { demoInitial with obstacle := only { demoObstacle with underlyingSince := 11, event := happened "Späteres Hindernis" 11 } }),
       ("excused", "Der Schuldner kannte das Anfangshindernis ohne eigenes Vertretenmüssen nicht.", { demoInitial with debtorKnewAtFormation := .no }),
       ("knowledge-open", "Die Kenntnis bei Vertragsschluss bleibt offen.", { demoInitial with debtorKnewAtFormation := .unknown }),
       ("partial", "Bei Interesse an der Teilleistung kommt nur Ersatz im betroffenen Umfang in Betracht.", demoPartial),
       ("demand", "Nach berechtigtem Verlangen von Schadensersatz statt der ganzen Leistung wird die Rückgewährschnittstelle eröffnet.", demoDemand),
       ("before-demand", "Ein zukünftiges Ersatzverlangen eröffnet noch keine Rückgewähr.", { demoDemand with asOf := 18 })]
      : List (String × String × InitialFacts)).map (fun (id, description, f) => demoCase id description f.asOf (initialRules f)) ++
    ([ ("land-cure", "Auflassung und passende Grundbucheintragung heilen den Formmangel zu t=24.", demoLand),
       ("land-before-entry", "Vor Grundbucheintragung reicht die Auflassung allein nicht.", { demoLand with asOf := 23 }),
       ("land-entry-alone", "Grundbucheintragung ohne passend festgestellte Auflassung heilt nicht.", { demoLand with conveyance := absent }),
       ("land-wrong-entry", "Eintragung eines anderen Grundstücks bleibt wirkungslos.", { demoLand with registration := only ⟨"Flurstück M", happened "Andere Eintragung" 24, .yes⟩ }),
       ("land-open", "Unterlagen bestätigen eine Eintragung, doch ihre Zuordnung zu diesem Vertrag ist offen.", { demoLand with registration := only ⟨"Flurstück L", happened "Ungeklärte Eintragung" 24, .unknown⟩ })]
      : List (String × String × LandFacts)).map (fun (id, description, f) => demoCase id description f.asOf (landRules f)
        ["Nur Heilung des Formmangels dieses Verpflichtungsvertrags. Eigentumslage und weitere Wirksamkeitsfragen bleiben gesondert."]) ++
    ([ ("assets-future", "Verpflichtung zur Nießbrauchbelastung eines Bruchteils des künftigen Vermögens.", demoAssets),
       ("assets-current", "Die Verpflichtung zum Transfer des gesamten gegenwärtigen Vermögens löst die notarielle Formpflicht aus.", { demoAssets with assetTime := .current, extent := .entirety, commitment := .giveOwnership }),
       ("assets-particular", "Ein einzelner Gegenstand ist als solcher weder Gesamt- noch Bruchteilsvermögen.", { demoAssets with extent := .namedAsset })]
      : List (String × String × AssetFacts)).map (fun (id, description, f) => demoCase id description f.asOf (assetRules f)) ++
    ([ ("estate-heirs-form", "Bezeichneter gesetzlicher Erbteil eines Beteiligten und Vereinbarung unter künftigen gesetzlichen Erben. Die notarielle Form ist nicht gewahrt.", demoEstate),
       ("estate-heirs-form-open", "Ohne Belege für die Einhaltung der Form bleibt deren Wirkung offen.", { demoEstate with formEvidenceAtConclusion := {} }),
       ("estate-itself", "Der ungeteilte Nachlass eines lebenden Dritten ist Gegenstand der Abrede.", { demoEstate with concern := .estate }),
       ("estate-legacy", "Auch unter gesetzlichen Erben greift die Ausnahme für das Vermächtnis nicht.", { demoEstate with concern := .legacy }),
       ("estate-compulsory", "Bei entsprechendem Pflichtteil eines Beteiligten greift die Ausnahme.", { demoEstate with concern := .compulsoryShare }),
       ("estate-open", "Die Stellung der Beteiligten als künftige gesetzliche Erben ist ungeklärt.", { demoEstate with amongFutureStatutoryHeirs := .unknown })]
      : List (String × String × EstateFacts)).map (fun (id, description, f) => demoCase id description f.asOf (estateRules f)
        ["Die Formfolge verwendet die Formregeln des § 125. Die Wirksamkeit aus anderen Rechtsgründen bleibt gesondert."]) ++
    ([ ("accessory", "Rechtlich qualifiziertes Zubehör bei Auslegungszweifel.", demoAccessory),
       ("accessory-excluded", "Die Rechtsgeschäftsauslegung ergibt eine ausdrückliche gegenteilige Abrede.", { demoAccessory with contraryInterpretation := .yes }),
       ("accessory-open", "Die Feststellungen zur Zubehöreigenschaft fehlen.", { demoAccessory with accessoryUnderApplicableRules := .unknown })]
      : List (String × String × AccessoryFacts)).map (fun (id, description, f) => demoCase id description f.asOf [accessoryRule f]
        ["Beurteilung der Zubehöreigenschaft nach §§ 97–98 ist externe Fallprämisse. Eine Verfügung über das Zubehör wird hier nicht abgeleitet."]) }

end GermanLegalLean.BGB.ContractObligations
