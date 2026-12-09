import GermanLegalLean.Statutes.BGB.FoundationConstitutionAndCapital
import GermanLegalLean.Statutes.BGB.FoundationRecognition

namespace GermanLegalLean.BGB.FoundationCharterAmendment

open PerformanceBreach (Occurrence Record)

abbrev impossibilitySource := "bgb.85.1.1.1.original-purpose-no-longer-feasible"
abbrev dangerSource := "bgb.85.1.1.2.original-purpose-dangerous"
abbrev resourcesSource := "bgb.85.1.2.insufficient-means-and-acquisition"
abbrev newPurposeSource := "bgb.85.1.3.prospective-purpose-viability"
abbrev conversionSource := "bgb.85.1.4.conversion-to-consumption-foundation"
abbrev adaptationSource := "bgb.85.2.1.adaptation-to-material-change"
abbrev definingSource := "bgb.85.2.2.normally-defining-provisions"
abbrev otherProvisionSource := "bgb.85.3.1.other-changes-serve-purpose"
abbrev founderLimitSource := "bgb.85.4.1.settlor-exclusion-or-limitation"
abbrev founderAuthorizationSource := "bgb.85.4.2.additional-organ-authorization"
abbrev definitenessSource := "bgb.85.4.3.authorization-content-and-extent"
abbrev competentOrganSource := "bgb.85a.1.1.competent-decision-organ"
abbrev approvalSource := "bgb.85a.1.2.authority-approval"
abbrev substituteSource := "bgb.85a.2.1.subsidiary-authority-amendment"
abbrev consentsSource := "bgb.85a.3.1.new-authority-consent"

inductive Characteristic
  | name | legalSeat | methodOfFulfillingPurpose | capitalAdministration | other
  deriving BEq, Repr

inductive ChangeKind
  | replacePurpose
  | significantlyLimitPurpose
  | otherPurposeChange
  | conversionToConsumption
  | provision (subject : Characteristic)
  | unknown
  deriving Repr

inductive SettlorLimit
  | absent
  | excludes
  | limited (permittedWithinLimit : Evidence)
  | unknown
  deriving Repr

structure OrganAuthorization where
  originatedInCreationTransaction : Evidence := .unknown
  contentDefined : Evidence := .unknown
  extentDefined : Evidence := .unknown
  appliesToThisOrganAndChange : Evidence := .unknown
  conformsToConcreteOtherSettlorTerms : Evidence := .unknown
  deriving Repr

structure Amendment where
  situation : FoundationConstitutionAndCapital.Situation
  proposal : String
  kind : ChangeKind
  charterIsChangeableSource : Evidence := .unknown
  originalPurposeCanNoLongerBeFulfilled : Evidence := .unknown
  lacksMeans : Evidence := .unknown
  cannotAcquireMeansInForeseeableTime : Evidence := .unknown
  originalPurposeThreatensPublicGood : Evidence := .unknown
  proposedPurposeDurable : Evidence := .unknown
  proposedPurposeSustainable : Evidence := .unknown
  conversionCharter : FoundationRecognition.Charter := {}
  conversionThreatensPublicGood : Evidence := .unknown
  circumstancesChangedMateriallyAfterFormation : Evidence := .unknown
  adaptationRequired : Evidence := .unknown
  provisionDefiningAfterLegalAssessment : Evidence := .unknown
  changeServesFoundationPurpose : Evidence := .unknown
  usualScopeOfSettlorLimit : SettlorLimit := .unknown
  organAuthorization : Option OrganAuthorization := none
  authorizationRecordComplete : Evidence := .unknown
  compliesWithApplicableSettlorWill : Evidence := .unknown
  deriving Repr

def Amendment.scope (f : Amendment) : Guard := .all [
  f.situation.active [otherProvisionSource], .check "Konkreter Satzungsänderungsvorschlag bezeichnet" (!f.proposal.isEmpty),
  .fact "Gegenstand kann durch die Stiftungssatzung gestaltet werden"
    f.charterIsChangeableSource ["bgb.83.1.1.constitution-bases"]]

def Amendment.financialBasis (f : Amendment) : Guard := .all [
  .fact "Mittel für nachhaltige Erfüllung des bisherigen Stiftungszwecks reichen nicht aus" f.lacksMeans [resourcesSource],
  .fact "Ausreichende Mittel können in absehbarer Zeit nicht erworben werden"
    f.cannotAcquireMeansInForeseeableTime [resourcesSource]]

def Amendment.originalInfeasible (f : Amendment) : Guard :=
  let assessment := Guard.fact "Bisheriger Zweck kann dauerhaft und nachhaltig nicht mehr erfüllt werden"
    f.originalPurposeCanNoLongerBeFulfilled [impossibilitySource]
  if f.originalPurposeCanNoLongerBeFulfilled == .no && f.financialBasis.established then
    .fact "Direkte Beurteilung und belegte gesetzliche Mittelknappheit widersprechen sich"
      .disputed [impossibilitySource, resourcesSource]
  else .any [assessment, f.financialBasis]

def Amendment.prospects (f : Amendment) : Guard := .all [
  .fact "Erfüllung des beabsichtigten neuen, beschränkten oder umgestalteten Zwecks erscheint dauernd gesichert"
    f.proposedPurposeDurable [newPurposeSource],
  .fact "Erfüllung des beabsichtigten neuen, beschränkten oder umgestalteten Zwecks erscheint nachhaltig gesichert"
    f.proposedPurposeSustainable [newPurposeSource]]

def Amendment.significantChange (f : Amendment) : Guard :=
  match f.kind with
  | .replacePurpose | .significantlyLimitPurpose => .top
  | .unknown => .fact "Zweckwechsel oder erhebliche Zweckbeschränkung festgestellt" .unknown [newPurposeSource]
  | _ => .bottom

def Amendment.mediumChange (f : Amendment) : Guard :=
  match f.kind with
  | .otherPurposeChange => .top
  | .provision _ => .fact "Satzungsbestimmung ist in diesem Zusammenhang prägend"
      f.provisionDefiningAfterLegalAssessment [adaptationSource, definingSource]
  | .unknown => .fact "Änderung einer sonstigen Zweckbestimmung oder prägenden Vorschrift festgestellt"
      .unknown [adaptationSource]
  | _ => .bottom

def Amendment.residualChange (f : Amendment) : Guard :=
  match f.kind with
  | .provision _ => .deny (f.mediumChange)
  | .unknown => .fact "Sonstige, weder von Absatz 1 noch von Absatz 2 Satz 1 erfasste Bestimmung"
      .unknown [otherProvisionSource]
  | _ => .bottom

def Amendment.conversion (f : Amendment) : Guard :=
  match f.kind with
  | .conversionToConsumption => .all [
      f.situation.permanent, f.originalInfeasible, f.prospects,
      .assumed "Anerkennungsanforderungen bei Umgestaltung gemäß BT-Drs. 19/28173, S. 66"
        true [conversionSource, "bgb.82.1.recognition-duty"],
      .deny (.fact "Umgestaltete Verbrauchsstiftung würde das Gemeinwohl gefährden"
        f.conversionThreatensPublicGood ["bgb.82.1.recognition-duty"]),
      f.conversionCharter.durationTerms (.consumption .unknown)]
  | .unknown => .fact "Umgestaltung einer Dauerstiftung in eine Verbrauchsstiftung" .unknown [conversionSource]
  | _ => .bottom

def Amendment.risk (f : Amendment) : Guard :=
  .fact "Bestehender Stiftungszweck gefährdet das Gemeinwohl" f.originalPurposeThreatensPublicGood [dangerSource]

def Amendment.significantGround (f : Amendment) : Guard := .all [
  f.significantChange, .any [f.originalInfeasible, f.risk], f.prospects]

def Amendment.mediumGround (f : Amendment) : Guard := .all [
  f.mediumChange,
  .fact "Verhältnisse haben sich nach Errichtung wesentlich verändert"
    f.circumstancesChangedMateriallyAfterFormation [adaptationSource],
  .fact "Diese Änderung ist zur Anpassung an die neuen Verhältnisse erforderlich"
    f.adaptationRequired [adaptationSource]]

def Amendment.residualGround (f : Amendment) : Guard := .all [
  f.residualChange,
  .fact "Bezeichnete Änderung dient der Erfüllung des Stiftungszwecks"
    f.changeServesFoundationPurpose [otherProvisionSource]]

def Amendment.defaultRoutes (f : Amendment) : Guard := .all [
  f.scope, .any [f.significantGround, f.conversion, f.mediumGround, f.residualGround]]

def Amendment.defaultLimitCleared (f : Amendment) : Guard :=
  match f.usualScopeOfSettlorLimit with
  | .absent => .top
  | .excludes => .bottom
  | .limited permit => .fact "Konkrete Änderung genügt der im Stiftungsgeschäft festgelegten Beschränkung"
      permit [founderLimitSource]
  | .unknown => .fact "Satzungsmäßiger Ausschluss oder Beschränkung dieser gesetzlichen Änderung geprüft"
      .unknown [founderLimitSource]

def Amendment.doesRespectWill (f : Amendment) : Guard :=
  .fact "Bezeichnete Änderung achtet den maßgeblichen Stifterwillen nach § 83 Abs. 2"
    f.compliesWithApplicableSettlorWill ["bgb.83.2.1.original-expressed-will", "bgb.83.2.1.presumed-will"]

def Amendment.authorizedBySettlor (f : Amendment) : Guard :=
  match f.organAuthorization with
  | none => .fact "Ein wirksamer Ermächtigungstatbestand im Stiftungsgeschäft gefunden"
      (absentEvidence f.authorizationRecordComplete) [founderAuthorizationSource]
  | some authority => .all [
      .fact "Abweichende Ermächtigung stammt aus dem Stiftungsgeschäft" authority.originatedInCreationTransaction
        [founderAuthorizationSource],
      .fact "Inhalt der Änderungsermächtigung hinreichend bestimmt" authority.contentDefined [definitenessSource],
      .fact "Ausmaß der Änderungsermächtigung hinreichend bestimmt" authority.extentDefined [definitenessSource],
      .fact "Ermächtigung erfasst gerade dieses Organ und diese Änderung" authority.appliesToThisOrganAndChange
        [founderAuthorizationSource],
      .fact "Konkreter Ermächtigungsweg steht mit den übrigen wirksamen Stiftervorgaben in Einklang"
        authority.conformsToConcreteOtherSettlorTerms [founderAuthorizationSource, founderLimitSource]]

def Amendment.allowedByDefault (f : Amendment) : Guard := .all [
  f.defaultRoutes, f.defaultLimitCleared, f.doesRespectWill]

def Amendment.allowedToOrgan (f : Amendment) : Guard := .all [
  f.scope, f.doesRespectWill, .any [f.allowedByDefault, f.authorizedBySettlor]]

def changeRules (f : Amendment) : List (Branch String) :=
  let subject := f.proposal
  let scope := f.scope
  let standard := Guard.all [scope, f.defaultLimitCleared, f.doesRespectWill]
  let typical := match f.kind with
    | .provision characteristic => .check "Gegenstand ist regelmäßig prägende Satzungsbestimmung"
        (characteristic != .other)
    | .unknown => .fact "Zu ändernder Gegenstand gehört zu den ausdrücklich bezeichneten Regelbeispielen"
        .unknown [definingSource]
    | _ => .bottom
  let limit := match f.usualScopeOfSettlorLimit with
    | .absent => Guard.bottom
    | .unknown => .fact "Einschlägige Stifterbeschränkung festgestellt" .unknown [founderLimitSource]
    | _ => .top
  [⟨"old-purpose-no-longer-durable-and-sustainable", [impossibilitySource], subject,
    "Die dauernde und nachhaltige Erfüllung des bisherigen Zwecks ist nicht mehr möglich.",
    .all [scope, f.originalInfeasible], none⟩,
   ⟨"financial-shortfall-is-statutory-example", [resourcesSource], subject,
    "Fehlende Mittel und ihr ausgeschlossener absehbarer Erwerb erfüllen das gesetzliche Regelbeispiel.",
    .all [scope, f.financialBasis], none⟩,
   ⟨"existing-purpose-endangers-public-good", [dangerSource], subject,
    "Der bestehende Stiftungszweck gefährdet das Gemeinwohl.", .all [scope, f.risk], none⟩,
   ⟨"significant-purpose-change-substantively-permitted", [impossibilitySource, dangerSource, newPurposeSource], subject,
    "Der Zweckwechsel oder die erhebliche Beschränkung erfüllt die materiellen Voraussetzungen des § 85 Abs. 1 Satz 1 bis 3.",
    .all [standard, f.significantGround], none⟩,
   ⟨"perpetual-foundation-may-convert-to-consumption", [conversionSource], subject,
    "Die Dauerstiftung kann im geprüften Umfang durch Satzungsänderung in eine Verbrauchsstiftung umgestaltet werden.",
    .all [standard, f.conversion], none⟩,
   ⟨"provision-is-typically-defining", [definingSource], subject,
    "Die Satzungsbestimmung gehört zu den in der Regel prägenden Gegenständen.", .all [scope, typical], none⟩,
   ⟨"material-change-justifies-charter-adaptation", [adaptationSource], subject,
    "Die konkrete Anpassung der sonstigen Zweckbestimmung oder der prägenden Regelung ist materiell zulässig.",
    .all [standard, f.mediumGround], none⟩,
   ⟨"ordinary-provision-can-be-changed-for-purpose", [otherProvisionSource], subject,
    "Die Änderung der sonstigen Satzungsbestimmung dient dem Stiftungszweck und ist danach materiell zulässig.",
    .all [standard, f.residualGround], none⟩,
   ⟨"settlor-excludes-or-restricts-default-changes", [founderLimitSource], subject,
    "Für den geprüften Regelungsbereich besteht ein Ausschluss oder eine Beschränkung im Stiftungsgeschäft.",
    .all [scope, limit], none⟩,
   ⟨"organ-has-specific-additional-settlor-authorization", [founderAuthorizationSource, definitenessSource],
    subject, "Das Stiftungsorgan kann den hinreichend bestimmten abweichenden Satzungsänderungsweg nutzen.",
    .all [scope, f.doesRespectWill, f.authorizedBySettlor], none⟩]

inductive DecisionBody
  | board | otherOrgan (designatedByCharter : Evidence) | foreign | unknown
  deriving Repr

inductive SeatChange
  | newAuthority
  | sameAuthorityOrNoMove
  | unknown
  deriving Repr

structure Procedure where
  change : Amendment
  body : DecisionBody
  charterAssignsAmendmentAwayFromBoard : Evidence := .unknown
  resolution : Record Occurrence := {}
  sameResolution : Evidence := .unknown
  resolutionLegallyAdopted : Evidence := .unknown
  authorityIsCompetent : Evidence := .unknown
  approval : Record Occurrence := {}
  approvalAppliesToThisResolution : Evidence := .unknown
  approvalIsLegallyEffective : Evidence := .unknown
  seatChange : SeatChange := .unknown
  otherAuthorityCompetent : Evidence := .unknown
  otherAuthorityConsent : Record Occurrence := {}
  consentRelatesToThisSeatAmendment : Evidence := .unknown
  amendmentNecessary : Evidence := .unknown
  legallyTimelyOrganResolution : Evidence := .unknown
  authorityResolution : Record Occurrence := {}
  authorityAdoptedThisAmendment : Evidence := .unknown
  replacementDecisionLegallyEffective : Evidence := .unknown
  deriving Repr

def Procedure.organCompetence (f : Procedure) : Guard :=
  match f.body with
  | .board => .deny (.fact "Wirksame Satzung weist diese Satzungsänderung einem anderen Organ zu"
      f.charterAssignsAmendmentAwayFromBoard [competentOrganSource])
  | .otherOrgan designated => .fact "Satzung bestimmt dieses Organ für die konkrete Satzungsänderung"
      designated [competentOrganSource]
  | .foreign => .bottom
  | .unknown => .fact "Vorstand oder anderes satzungsmäßig bestimmtes Organ hat beschlossen"
      .unknown [competentOrganSource]

def Procedure.organResolutionAt (f : Procedure) (time : Tick) : Guard := .all [
  f.organCompetence,
  f.resolution.guard "Wirksamer Beschluss des zuständigen Stiftungsorgans" [competentOrganSource] fun decision =>
    .all [decision.observed time "Konkreter Organbeschluss" [competentOrganSource],
      .fact "Beschluss hat die geprüfte Fassung zum Gegenstand" f.sameResolution [competentOrganSource],
      .fact "Beschluss wurde nach den sonst anwendbaren Verfahrensregeln wirksam gefasst"
        f.resolutionLegallyAdopted [competentOrganSource]]]

def Procedure.transferredSeat (f : Procedure) : Guard :=
  match f.seatChange with
  | .newAuthority => .top
  | .sameAuthorityOrNoMove => .bottom
  | .unknown => .fact "Satzungsänderung verlegt den Sitz in anderen Behördenbezirk"
      .unknown [consentsSource]

def Procedure.newAuthorityConsentAt (f : Procedure) (time : Tick) : Guard := .all [
  .fact "Zuständige Behörde am neuen Sitz ist bestimmt" f.otherAuthorityCompetent [consentsSource],
  f.otherAuthorityConsent.guard "Zustimmung der Behörde des neuen Sitzes" [consentsSource] fun entry =>
    .all [entry.observed time "Zustimmung für die geprüfte Genehmigung" [consentsSource],
      .fact "Zustimmung gehört zu diesem Antrag und Sitzwechsel"
        f.consentRelatesToThisSeatAmendment [consentsSource]]]

def Procedure.approvedAt (f : Procedure) (time : Tick) : Guard := .all [
  .fact "Nach Landesrecht zuständige Genehmigungsbehörde festgestellt" f.authorityIsCompetent [approvalSource],
  f.approval.guard "Rechtlich wirksame Genehmigung für diesen Organbeschluss" [approvalSource] fun entry =>
    .all [entry.observed time "Genehmigung erteilt" [approvalSource], f.organResolutionAt entry.atTime,
      .fact "Genehmigung betrifft diesen Beschluss in der geprüften Fassung"
        f.approvalAppliesToThisResolution [approvalSource],
      .fact "Genehmigung ist zum angegebenen Zeitpunkt wirksam" f.approvalIsLegallyEffective [approvalSource],
      .any [.deny f.transferredSeat, .all [f.transferredSeat, f.newAuthorityConsentAt entry.atTime]]]]

def Procedure.authorityAllowed (f : Procedure) : Guard := .all [
  f.change.allowedByDefault,
  .fact "Nach Landesrecht zuständige Aufsichtsbehörde für diese Ersatzentscheidung"
    f.authorityIsCompetent [substituteSource],
  .fact "Die konkrete Satzungsänderung ist notwendig" f.amendmentNecessary [substituteSource],
  .deny (.fact "Zuständiges Stiftungsorgan hat diese notwendige Änderung rechtzeitig beschlossen"
    f.legallyTimelyOrganResolution [substituteSource])]

def procedureRules (f : Procedure) : List (Branch String) :=
  let time := f.change.situation.asOf
  let subject := f.change.proposal
  let scope := f.change.scope
  let resolution := f.organResolutionAt time
  let approval := f.approvedAt time
  [⟨"designated-organ-can-decide-charter-amendment", [competentOrganSource], subject,
    "Vorstand oder durch die Satzung zuständiges weiteres Organ kommt für diesen Beschluss in Betracht.",
    .all [scope, f.organCompetence], none⟩,
   ⟨"organ-amendment-needs-land-authority-approval", [approvalSource], subject,
    "Der belegte Satzungsbeschluss des zuständigen Stiftungsorgans bedarf der behördlichen Genehmigung.",
    .all [scope, resolution], f.resolution.selected.map (·.atTime)⟩,
   ⟨"seat-move-needs-consent-of-receiving-authority", [consentsSource], subject,
    "Die Genehmigung eines Organbeschlusses zur Sitzverlegung in einen anderen Behördenbezirk erfordert die Zustimmung der Behörde am neuen Sitz.",
    .all [scope, resolution, f.transferredSeat], f.resolution.selected.map (·.atTime)⟩,
   ⟨"receiving-authority-has-consented-to-this-seat-move", [consentsSource], subject,
    "Die am neuen Stiftungsort zuständige Behörde hat dem bezeichneten Sitzwechsel zugestimmt.",
    .all [scope, f.transferredSeat, f.newAuthorityConsentAt time], f.otherAuthorityConsent.selected.map (·.atTime)⟩,
   ⟨"organ-amendment-effective-after-approval", [competentOrganSource, approvalSource, consentsSource], subject,
    "Die materiell zulässige Satzungsänderung durch das Organ ist im bezeichneten Verfahren wirksam genehmigt.",
    .all [f.change.allowedToOrgan, approval], f.approval.selected.map (·.atTime)⟩,
   ⟨"authority-can-adopt-necessary-amendment-subsidiarily", [substituteSource], subject,
    "Die zuständige Behörde kann die gesetzlich zulässige notwendige Änderung wegen ausgebliebenen rechtzeitigen Organbeschlusses selbst vornehmen.",
    f.authorityAllowed, none⟩,
   ⟨"authority-has-effectively-amended-charter", [substituteSource], subject,
    "Eine wirksame Ersatzentscheidung der Behörde zu genau dieser Satzungsänderung liegt vor.",
    .all [f.authorityAllowed, f.authorityResolution.guard "Wirksame behördliche Satzungsänderung" [substituteSource] fun entry =>
      .all [entry.observed time "Ersatzentscheidung" [substituteSource],
        .fact "Behörde hat die bezeichnete Änderung in dieser Fassung verfügt"
          f.authorityAdoptedThisAmendment [substituteSource],
        .fact "Ersatzentscheidung ist nach den sonst anwendbaren Verfahrensregeln wirksam"
          f.replacementDecisionLegallyEffective [substituteSource]]], f.authorityResolution.selected.map (·.atTime)⟩]

private def occurred (name : String) (atTime : Tick) : Occurrence := ⟨name, atTime, .yes⟩

private def closed : Record α := ⟨none, .yes⟩

private def recorded (event : α) : Record α := ⟨some event, .yes⟩

def newPurpose : Amendment := {
  situation := FoundationConstitutionAndCapital.existing, proposal := "Satzungsneufassung F1",
  kind := .replacePurpose, charterIsChangeableSource := .yes,
  originalPurposeCanNoLongerBeFulfilled := .unknown, lacksMeans := .yes, cannotAcquireMeansInForeseeableTime := .yes,
  originalPurposeThreatensPublicGood := .no, proposedPurposeDurable := .yes, proposedPurposeSustainable := .yes,
  usualScopeOfSettlorLimit := .absent, authorizationRecordComplete := .yes, compliesWithApplicableSettlorWill := .yes }

def dangerousPurpose : Amendment := {
  newPurpose with
  originalPurposeCanNoLongerBeFulfilled := .no, lacksMeans := .no,
  originalPurposeThreatensPublicGood := .yes }

def convert : Amendment := {
  newPurpose with
  proposal := "Satzung mit befristeter Verbrauchsregelung", kind := .conversionToConsumption,
  conversionCharter := FoundationRecognition.consumptionCharter, conversionThreatensPublicGood := .no }

def adapt : Amendment := {
  newPurpose with
  proposal := "Änderung der Sitzregelung", kind := .provision .legalSeat,
  provisionDefiningAfterLegalAssessment := .yes, circumstancesChangedMateriallyAfterFormation := .yes,
  adaptationRequired := .yes }

def ancillary : Amendment := {
  adapt with
  proposal := "Anpassung einer internen Ablagebestimmung", kind := .provision .other,
  provisionDefiningAfterLegalAssessment := .no, changeServesFoundationPurpose := .yes }

def permit : OrganAuthorization := {
  originatedInCreationTransaction := .yes, contentDefined := .yes, extentDefined := .yes,
  appliesToThisOrganAndChange := .yes, conformsToConcreteOtherSettlorTerms := .yes }

def procedure : Procedure := {
  change := adapt, body := .board, charterAssignsAmendmentAwayFromBoard := .no,
  resolution := recorded (occurred "Beschluss über die Anpassung" 10), sameResolution := .yes,
  resolutionLegallyAdopted := .yes,
  authorityIsCompetent := .yes, approval := closed, approvalAppliesToThisResolution := .yes,
  approvalIsLegallyEffective := .yes, seatChange := .newAuthority,
  otherAuthorityCompetent := .yes, otherAuthorityConsent := closed, consentRelatesToThisSeatAmendment := .yes,
  amendmentNecessary := .yes, legallyTimelyOrganResolution := .yes, authorityResolution := closed }

def approved : Procedure := {
  procedure with
  otherAuthorityConsent := recorded (occurred "Zustimmung der zuständigen Behörde am neuen Sitz" 13),
  approval := recorded (occurred "Genehmigung derselben Satzungsänderung" 15) }

def substitution : Procedure := {
  procedure with
  resolution := closed, legallyTimelyOrganResolution := .no,
  authorityResolution := recorded (occurred "Wirksame behördliche Ersatzentscheidung" 16),
  authorityAdoptedThisAmendment := .yes, replacementDecisionLegallyEffective := .yes,
  seatChange := .sameAuthorityOrNoMove }

private def status (branches : List (Branch String)) (key : String) : Option Evidence :=
  (branches.find? fun branch => branch.id == key).map fun branch =>
    if branch.supported then .yes else if branch.guard.established false then .no else .unknown

private def effectiveTime (branches : List (Branch String)) (key : String) : Option Tick :=
  (branches.find? fun branch => branch.id == key && branch.supported).bind (·.eventAt)

theorem distinctPurposeTriggersStillRequireProspectiveViability :
    status (changeRules newPurpose) "financial-shortfall-is-statutory-example" = some .yes ∧
    status (changeRules newPurpose) "significant-purpose-change-substantively-permitted" = some .yes ∧
    status (changeRules dangerousPurpose) "existing-purpose-endangers-public-good" = some .yes ∧
    status (changeRules dangerousPurpose) "significant-purpose-change-substantively-permitted" = some .yes ∧
    status (changeRules { dangerousPurpose with proposedPurposeSustainable := .no })
      "significant-purpose-change-substantively-permitted" = some .no ∧
    status (changeRules { newPurpose with cannotAcquireMeansInForeseeableTime := .unknown })
      "significant-purpose-change-substantively-permitted" = some .unknown ∧
    status (changeRules { newPurpose with originalPurposeCanNoLongerBeFulfilled := .no })
      "old-purpose-no-longer-durable-and-sustainable" = some .unknown := by decide

theorem conversionRequiresFailureOfOriginalPurposeAndNewConsumptionTerms :
    status (changeRules convert) "perpetual-foundation-may-convert-to-consumption" = some .yes ∧
    status (changeRules { convert with
      originalPurposeCanNoLongerBeFulfilled := .no, lacksMeans := .no,
      originalPurposeThreatensPublicGood := .yes }) "perpetual-foundation-may-convert-to-consumption" = some .no ∧
    status (changeRules { convert with conversionThreatensPublicGood := .unknown })
      "perpetual-foundation-may-convert-to-consumption" = some .unknown ∧
    status (changeRules { convert with conversionCharter := { convert.conversionCharter with
      planSustainsPurposeAndConsumesAssets := .no } }) "perpetual-foundation-may-convert-to-consumption" =
      some .no := by decide

theorem materialAndAncillaryProvisionsUseDifferentGrounds :
    status (changeRules adapt) "provision-is-typically-defining" = some .yes ∧
    status (changeRules adapt) "material-change-justifies-charter-adaptation" = some .yes ∧
    status (changeRules { adapt with adaptationRequired := .no })
      "material-change-justifies-charter-adaptation" = some .no ∧
    status (changeRules { adapt with provisionDefiningAfterLegalAssessment := .unknown })
      "material-change-justifies-charter-adaptation" = some .unknown ∧
    status (changeRules ancillary) "ordinary-provision-can-be-changed-for-purpose" = some .yes ∧
    status (changeRules { ancillary with changeServesFoundationPurpose := .no })
      "ordinary-provision-can-be-changed-for-purpose" = some .no := by decide

theorem excludedStandardRouteAndDefiniteOrganPermissionAreDistinct :
    status (changeRules { adapt with usualScopeOfSettlorLimit := .excludes })
      "material-change-justifies-charter-adaptation" = some .no ∧
    status (changeRules { adapt with usualScopeOfSettlorLimit := .excludes })
      "settlor-excludes-or-restricts-default-changes" = some .yes ∧
    status (changeRules { adapt with
      circumstancesChangedMateriallyAfterFormation := .no, organAuthorization := some permit })
      "organ-has-specific-additional-settlor-authorization" = some .yes ∧
    status (changeRules { adapt with organAuthorization := some { permit with extentDefined := .no } })
      "organ-has-specific-additional-settlor-authorization" = some .no ∧
    status (procedureRules { substitution with change := { adapt with
      circumstancesChangedMateriallyAfterFormation := .no, organAuthorization := some permit } })
      "authority-can-adopt-necessary-amendment-subsidiarily" = some .no := by decide

theorem approvalAndSeatConsentAreEffectiveOnlyForTheirOwnResolution :
    status (procedureRules procedure) "organ-amendment-needs-land-authority-approval" = some .yes ∧
    status (procedureRules procedure) "seat-move-needs-consent-of-receiving-authority" = some .yes ∧
    status (procedureRules procedure) "organ-amendment-effective-after-approval" = some .no ∧
    effectiveTime (procedureRules approved) "organ-amendment-effective-after-approval" = some 15 ∧
    status (procedureRules { approved with approvalAppliesToThisResolution := .no })
      "organ-amendment-effective-after-approval" = some .no ∧
    status (procedureRules { approved with resolutionLegallyAdopted := .unknown })
      "organ-amendment-effective-after-approval" = some .unknown ∧
    status (procedureRules { approved with resolutionLegallyAdopted := .no })
      "organ-amendment-effective-after-approval" = some .no ∧
    status (procedureRules { approved with otherAuthorityConsent := recorded (occurred "Spätere Zustimmung" 16) })
      "organ-amendment-effective-after-approval" = some .no ∧
    status (procedureRules { approved with
      body := .otherOrgan .yes, charterAssignsAmendmentAwayFromBoard := .yes })
      "organ-amendment-effective-after-approval" = some .yes ∧
    status (procedureRules { approved with charterAssignsAmendmentAwayFromBoard := .yes })
      "organ-amendment-effective-after-approval" = some .no := by decide

theorem supervisoryActionIsSubsidiaryAndDependsOnActualOrder :
    status (procedureRules substitution) "authority-can-adopt-necessary-amendment-subsidiarily" = some .yes ∧
    effectiveTime (procedureRules substitution) "authority-has-effectively-amended-charter" = some 16 ∧
    status (procedureRules { substitution with authorityResolution := closed })
      "authority-has-effectively-amended-charter" = some .no ∧
    status (procedureRules { substitution with replacementDecisionLegallyEffective := .unknown })
      "authority-has-effectively-amended-charter" = some .unknown ∧
    status (procedureRules { substitution with legallyTimelyOrganResolution := .yes })
      "authority-can-adopt-necessary-amendment-subsidiarily" = some .no ∧
    status (procedureRules { substitution with legallyTimelyOrganResolution := .unknown })
      "authority-can-adopt-necessary-amendment-subsidiarily" = some .unknown ∧
    status (procedureRules { substitution with amendmentNecessary := .no })
      "authority-can-adopt-necessary-amendment-subsidiarily" = some .no := by decide

private def sample (id description : String) (branches : List (Branch String)) : PackageCase :=
  ⟨id, description, branches, some 20, [], []⟩

def cases : List PackageCase := [
  sample "fs-financial-failure" "Die Dauerstiftung hat keine ausreichenden Mittel und kann sie absehbar nicht erwerben."
    (changeRules newPurpose),
  sample "fs-dangerous-purpose" "Der bestehende Zweck gefährdet das Gemeinwohl. Die neue Ausrichtung erscheint dauerhaft tragfähig."
    (changeRules dangerousPurpose),
  sample "fs-prognosis-adverse" "Der vorgesehene neue Zweck erscheint nicht nachhaltig erfüllbar."
    (changeRules { dangerousPurpose with proposedPurposeSustainable := .no }),
  sample "fs-acquisition-open" "Mittel fehlen. Ihr Erwerb in absehbarer Zeit wurde noch nicht beurteilt."
    (changeRules { newPurpose with cannotAcquireMeansInForeseeableTime := .unknown }),
  sample "fs-consumption-conversion" "Die bisherige Stiftung kann ihren Zweck nicht nachhaltig erfüllen. Verbrauchsplan und positive Prognose sind belegt."
    (changeRules convert),
  sample "fs-conversion-risk-open" "Die Voraussetzungen des Verbrauchsplans stehen fest. Der Gemeinwohlbefund zur umgestalteten Stiftung fehlt."
    (changeRules { convert with conversionThreatensPublicGood := .unknown }),
  sample "fs-adaptation" "Wesentlich veränderte Umstände erfordern die bezeichnete Änderung der Sitzregelung."
    (changeRules adapt),
  sample "fs-adaptation-unnecessary" "Die Änderung ist zur Anpassung an die neuen Umstände nicht erforderlich."
    (changeRules { adapt with adaptationRequired := .no }),
  sample "fs-ancillary" "Es geht um eine sonstige Satzungsänderung, die zur Erfüllung des Stiftungszwecks beiträgt."
    (changeRules ancillary),
  sample "fs-reservation" "Eine im Stiftungsgeschäft wirksame Beschränkung schließt den gesetzlichen Änderungsweg aus."
    (changeRules { adapt with usualScopeOfSettlorLimit := .excludes }),
  sample "fs-determinate-authorization" "Das ausdrücklich ermächtigte Organ hat eine hinreichend bestimmte, zum Vorschlag passende Ermächtigung."
    (changeRules { adapt with
      circumstancesChangedMateriallyAfterFormation := .no, organAuthorization := some permit }),
  sample "fs-blanket-authorization" "Die Stifterklausel bestimmt das Ausmaß der Änderungsermächtigung nicht hinreichend."
    (changeRules { adapt with organAuthorization := some { permit with extentDefined := .no } }),
  sample "fs-organ-awaits-approval" "Der Organbeschluss t=10 ist belegt. Alt- und Neubeteiligung der Behörden stehen aus."
    (procedureRules procedure),
  sample "fs-seat-approved" "Die zuständige Behörde am neuen Sitz stimmt bei t=13 zu. Die Genehmigung folgt bei t=15."
    (procedureRules approved),
  sample "fs-disconnected-approval" "Genehmigung und Satzungsbeschluss betreffen unterschiedliche Fassungen."
    (procedureRules { approved with approvalAppliesToThisResolution := .no }),
  sample "fs-resolution-procedure-open" "Das dokumentierte Beschlussereignis erfüllt möglicherweise weitere Verfahrensvoraussetzungen."
    (procedureRules { approved with resolutionLegallyAdopted := .unknown }),
  sample "fs-late-seat-consent" "Die Zustimmung trifft erst nach der bezeichneten Genehmigung ein."
    (procedureRules { approved with otherAuthorityConsent := recorded (occurred "Spätere Zustimmung" 16) }),
  sample "fs-other-organ" "Die Satzung hat ausdrücklich ein anderes Organ für den Änderungsbeschluss bestimmt."
    (procedureRules { approved with
      body := .otherOrgan .yes, charterAssignsAmendmentAwayFromBoard := .yes }),
  sample "fs-authority-substitute" "Das zuständige Organ hat die notwendige Änderung nicht rechtzeitig beschlossen. Ersatzentscheidung t=16."
    (procedureRules substitution),
  sample "fs-authority-awaits-record" "Ein rechtzeitiger Organbeschluss bleibt ungeklärt."
    (procedureRules { substitution with legallyTimelyOrganResolution := .unknown }),
  sample "fs-actual-replacement-effect-open" "Die Behörde hat eine Ersatzentscheidung erlassen. Ihre verfahrensrechtliche Wirksamkeit bleibt offen."
    (procedureRules { substitution with replacementDecisionLegallyEffective := .unknown }),
  sample "fs-authority-not-authorized-by-settlor" "Die zusätzliche Ermächtigung gilt für das Organ. Der Behörde fehlt der eigene gesetzliche Änderungsgrund."
    (procedureRules { substitution with change := { adapt with
      circumstancesChangedMateriallyAfterFormation := .no, organAuthorization := some permit } })]

def package : Package := ⟨"foundation-charter-amendment", "Satzungsänderung der Stiftung (§§ 85–85a BGB)", cases⟩

end GermanLegalLean.BGB.FoundationCharterAmendment
