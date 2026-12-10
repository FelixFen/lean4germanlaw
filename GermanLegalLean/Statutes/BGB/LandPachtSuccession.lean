import GermanLegalLean.Statutes.BGB.LandPachtUseChanges

namespace GermanLegalLean.BGB.LandPachtSuccession

open AvoidanceGrounds (Moment Observation)
open PachtContracts (branch fact gap relate)
open LandPachtUseChanges (LandMatter MatterRef RelatedAct before)

abbrev transferSource := "bgb.593a.1.1.anticipated-inheritance-successor-enters-pacht"
abbrev informationSource := "bgb.593a.1.2.prompt-information-to-the-lessor"
abbrev managementSource := "bgb.593a.1.3.extraordinary-notice-if-management-not-assured"
abbrev disposalSource := "bgb.593b.1.1.analogous-property-transfer-and-third-party-right-rules"

structure FarmTransfer where
  link : LandMatter
  successor : String
  handover : Observation
  farmTransferredInAnticipationOfSuccession : Evidence := .unknown
  sameAgriculturalLeasedParcelHandedOverWithFarm : Evidence := .unknown
  adequateManagementBySuccessor : Evidence := .unknown
  deriving Repr

def FarmTransfer.enters (f : FarmTransfer) : Guard :=
  let r := f.link.lease
  .all [f.link.scope transferSource,r.parcel transferSource,
    .check "Übernehmer des Betriebs ist bezeichnet und vom bisherigen Pächter und Verpächter verschieden"
      (!f.successor.isEmpty && f.successor != r.ref.tenant && f.successor != r.ref.landlord),
    f.handover.seen r.asOf "Übergabe des landwirtschaftlichen Betriebs" [transferSource],
    match f.handover.when? with
    | some t => r.interval.includes t transferSource
    | none => gap transferSource "Übergabe findet während der rechtlich laufenden Pacht statt",
    fact transferSource "Betriebsübergabe erfolgt im Wege der vorweggenommenen Erbfolge"
      f.farmTransferredInAnticipationOfSuccession,
    fact transferSource "Das landwirtschaftlich genutzte zugepachtete Grundstück wird als Teil derselben Übergabe mit übergeben"
      f.sameAgriculturalLeasedParcelHandedOverWithFarm]

def FarmTransfer.informationOwed (f : FarmTransfer) : Guard := f.enters

def FarmTransfer.informed (f : FarmTransfer) (a : RelatedAct) (withoutUndueDelay : Evidence) : Guard :=
  let r := f.link.lease.ref
  .all [f.informationOwed,
    .check "Mitteilung der Betriebsübergabe ist einer an der Übergabe beteiligten Partei zugeordnet"
      (a.actor == r.tenant || a.actor == f.successor),
    a.applies f.link a.actor r.landlord informationSource "Benachrichtigung des Verpächters über genau diese Betriebsübergabe",
    relate f.handover a.event Moment.noLaterThan informationSource "Mitteilung bezieht sich auf die bereits vollzogene Übergabe",
    fact informationSource "Benachrichtigung erfolgte nach Fallbeurteilung unverzüglich" withoutUndueDelay]

def FarmTransfer.lessorMayGiveNotice (f : FarmTransfer) : Guard := .all [f.enters,
  .deny (fact managementSource "Der Übernehmer gewährleistet die ordnungsmäßige Bewirtschaftung der Pachtsache"
    f.adequateManagementBySuccessor)]

inductive Disposal where
  | sale | encumbrance | unknown | disputed
  deriving Repr

structure PropertyAct where
  link : LandMatter
  kind : Disposal
  holder : String
  action : Observation
  effectiveAsToSameProperty : Evidence := .unknown
  deriving Repr

def PropertyAct.referral (p : PropertyAct) : Guard :=
  let r := p.link.lease
  .all [p.link.scope disposalSource,r.parcel disposalSource,
    .check "Erwerber oder Drittberechtigter ist bestimmt und vom Verpächter verschieden"
      (!p.holder.isEmpty && p.holder != r.ref.landlord),
    p.action.seen r.asOf "Dinglicher Vorgang am verpachteten Grundstück ist belegt" [disposalSource],
    r.conclusion.seen r.asOf "Die in Bezug genommene Pacht ist geschlossen" [disposalSource],
    relate r.conclusion p.action Moment.noLaterThan disposalSource "Dinglicher Vorgang betrifft das schon verpachtete Grundstück",
    fact disposalSource "Dingliche Veräußerung oder Belastung betrifft dieses Grundstück und diese Pacht" p.effectiveAsToSameProperty,
    match p.kind with
    | .sale | .encumbrance => .top
    | .unknown => gap disposalSource "Veräußerung oder Belastung mit einem Recht eines Dritten"
    | .disputed => fact disposalSource "Rechtlich erhebliche Veräußerung oder Belastung ist streitig" .disputed]

inductive PropertyQuestion where
  | substitution | security | priorDisposition | transaction | setoff | noticeOfTransfer
  | thirdPartyUse | beforeDelivery | subsequentDisposal
  deriving BEq, Repr

def PropertyQuestion.citation : PropertyQuestion → String
  | .substitution => "§ 566"
  | .security => "§ 566a"
  | .priorDisposition => "§ 566b"
  | .transaction => "§ 566c"
  | .setoff => "§ 566d"
  | .noticeOfTransfer => "§ 566e"
  | .thirdPartyUse => "§ 567"
  | .beforeDelivery => "§ 567a"
  | .subsequentDisposal => "§ 567b"

structure PropertyReview where
  key : MatterRef
  holder : String
  action : Observation
  question : PropertyQuestion
  conditionsOfCorrespondingProvision : Evidence := .unknown
  deriving Repr

def PropertyReview.effect (r : PropertyReview) (p : PropertyAct) : Guard := .all [p.referral,
  if r.key == p.link.matter && r.holder == p.holder then
    .all [relate r.action p.action PachtContracts.sameMoment disposalSource
        "Verweisbeurteilung betrifft genau den geprüften dinglichen Vorgang",
      fact disposalSource (s!"Voraussetzungen der entsprechenden Anwendung von {r.question.citation} sind für diesen Vorgang festgestellt")
        r.conditionsOfCorrespondingProvision]
  else gap disposalSource "Prüfung der verwiesenen Norm gehört zu genau diesem Erwerber oder Drittberechtigten und Grundstück"]

def transferFindings (f : FarmTransfer) (a : RelatedAct) (prompt : Evidence) : List (Branch String) :=
  let emit := fun id label src g => branch "land-pacht-succession" id label f.link.lease [src] g
  [emit "farm-transfer-entry" "Der Übernehmer tritt mit der Betriebsübergabe an die Stelle des Pächters." transferSource f.enters,
   emit "notification-owed" "Der Verpächter ist unverzüglich von der Betriebsübergabe zu benachrichtigen." informationSource f.informationOwed,
   emit "notification-completed" "Die unverzügliche Benachrichtigung des Verpächters über diese Betriebsübergabe ist belegt."
      informationSource (f.informed a prompt),
   emit "extraordinary-statutory-notice" "Der Verpächter hat wegen fehlender Gewähr ordnungsmäßiger Bewirtschaftung ein außerordentliches Kündigungsrecht mit gesetzlicher Frist."
      managementSource f.lessorMayGiveNotice]

def propertyFindings (p : PropertyAct) (r : PropertyReview) : List (Branch String) :=
  [branch "land-pacht-succession" "property-referral" "Bei der dinglichen Veräußerung oder Belastung gelten die §§ 566 bis 567b entsprechend."
      p.link.lease [disposalSource] p.referral,
   branch "land-pacht-succession" "property-effect" (s!"Die auf diese Pachtfrage bezogenen Voraussetzungen von {r.question.citation} sind entsprechend erfüllt.")
      p.link.lease [disposalSource] (r.effect p)]

namespace Examples

open PachtContracts.Examples (review parcel day)
open LandPachtUseChanges.Examples (link openBy)

private def matter := link "Vorweggenommene Übergabe des Hofs" review
private def transfer : FarmTransfer := ⟨matter,"Ada",.occurred (day 10),.yes,.yes,.no⟩
private def message : RelatedAct := ⟨matter.matter,"Ada",parcel.landlord,.occurred (day 11),.yes⟩
private def disposal : PropertyAct := ⟨matter,.sale,"Ilyas",.occurred (day 12),.yes⟩
private def rights : PropertyReview := ⟨matter.matter,disposal.holder,disposal.action,.substitution,.yes⟩
private def encumbrance := {disposal with kind := .encumbrance}
private def useRestriction := {rights with question := .thirdPartyUse}
private def beforeDelivery := {rights with question := .beforeDelivery,conditionsOfCorrespondingProvision := .no}

set_option maxHeartbeats 8500000
set_option maxRecDepth 8192

theorem entryDoesNotDependOnNotificationOrOnAssuranceOfGoodManagement :
    transfer.enters.established = true ∧ transfer.informationOwed.established = true ∧
    (transfer.informed message .yes).established = true ∧ (transfer.informed message .no).established false = true ∧
    transfer.lessorMayGiveNotice.established = true ∧
    {transfer with adequateManagementBySuccessor := .yes}.lessorMayGiveNotice.established false = true ∧
    openBy {transfer with adequateManagementBySuccessor := .unknown}.lessorMayGiveNotice = true ∧
    {transfer with sameAgriculturalLeasedParcelHandedOverWithFarm := .no}.enters.established false = true ∧
    {transfer with farmTransferredInAnticipationOfSuccession := .no}.enters.established false = true := by decide

theorem saleAndEncumbranceTriggerTheReferralWithoutDecidingEveryCorrespondingEffect :
    disposal.referral.established = true ∧ encumbrance.referral.established = true ∧
    {disposal with effectiveAsToSameProperty := .no}.referral.established false = true ∧
    (rights.effect disposal).established = true ∧ (useRestriction.effect encumbrance).established = true ∧
    (beforeDelivery.effect disposal).established false = true ∧
    openBy ({rights with conditionsOfCorrespondingProvision := .unknown}.effect disposal) = true ∧
    openBy ({rights with holder := "Fremder Erwerber"}.effect disposal) = true := by decide

private def row (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"LPS-" ++ id,description,findings,review.asOf.tick?,[],[]⟩

def cases : List PackageCase := [
  row "VORWEGGENOMMENE-ERBFOLGE" "Der Hof und die bezeichnete gepachtete Landwirtschaftsfläche werden im Wege vorweggenommener Erbfolge übergeben. Der Erwerber bietet keine Gewähr ordnungsmäßiger Bewirtschaftung." (transferFindings transfer message .yes),
  row "MITTEILUNG-VERSPAETET" "Der Verpächter wurde verspätet benachrichtigt. Die übrigen Voraussetzungen der Betriebsübergabe sind bestätigt." (transferFindings transfer message .no),
  row "GEWAEHRLEISTETE-BEWIRTSCHAFTUNG" "Die Betriebsübernehmerin gewährleistet die ordnungsmäßige Bewirtschaftung." (transferFindings {transfer with adequateManagementBySuccessor := .yes} message .yes),
  row "GRUNDSTUECK-NICHT-MIT-UEBERGEBEN" "Die Parteien übergeben den Betrieb ohne dieses zugepachtete Grundstück." (transferFindings {transfer with sameAgriculturalLeasedParcelHandedOverWithFarm := .no} message .yes),
  row "VERAEUSSERUNG" "Die Fläche wurde dinglich veräußert. Die Voraussetzungen des entsprechenden Eintritts des Erwerbers sind ausdrücklich beurteilt." (propertyFindings disposal rights),
  row "BELASTUNG" "Die Fläche wurde mit einem Recht belastet, dessen Ausübung den vertragsgemäßen Gebrauch beschränkt. Die entsprechende Rechtsfolge ist beurteilt." (propertyFindings encumbrance useRestriction),
  row "KAUFVERTRAG-OHNE-EIGENTUMSWECHSEL" "Der schuldrechtliche Vertrag ist geschlossen. Ein dinglicher Vorgang an dieser Fläche steht aus." (propertyFindings {disposal with effectiveAsToSameProperty := .no} rights),
  row "VERWEIS-KEINE-PFLICHTUEBERNAHME" "Für die Veräußerung vor Überlassung ist festgestellt, dass der Erwerber keine Pflichten übernommen hat." (propertyFindings disposal beforeDelivery),
  row "VERWEIS-VORAUSSETZUNG-OFFEN" "Die Veräußerung ist bestätigt. Die konkreten Voraussetzungen beim Eintritt bleiben offen." (propertyFindings disposal {rights with conditionsOfCorrespondingProvision := .unknown}),
  row "VERWEIS-FREMDER-ERWERBER" "Die Anschlussprüfung identifiziert einen anderen Erwerber." (propertyFindings disposal {rights with holder := "Fremder Erwerber"})]

end Examples

def package : Package := ⟨"land-pacht-succession","Betriebsübergabe und dingliche Vorgänge nach §§ 593a–593b BGB",Examples.cases⟩

end GermanLegalLean.BGB.LandPachtSuccession
