import GermanLegalLean.Statutes.BGB.FoundationOrgans
import GermanLegalLean.Statutes.BGB.AssociationLiquidation

namespace GermanLegalLean.BGB.FoundationAssetSuccession

open PerformanceBreach (Occurrence Record)
open AssociationDissolution (State)

abbrev charterSource := "bgb.87c.1.1.charter-beneficiary"
abbrev organSource := "bgb.87c.1.2.charter-organs-designation"
abbrev fiscusSource := "bgb.87c.1.3.fallback-seat-state-fiscus"
abbrev publicReplacementSource := "bgb.87c.1.4.public-body-under-state-law"
abbrev publicRulesSource := "bgb.87c.2.1.section-46-public-recipients"
abbrev liquidationSource := "bgb.87c.2.2.sections-47-53-liquidation"

inductive EndKind
  | dissolved | annulled | other | unknown
  deriving Repr

inductive Recipient
  | federalFiscus
  | stateFiscus (state : State)
  | publicLegalPerson (identity : String)
  | other (identity : String)
  deriving BEq, Repr

def Recipient.description : Recipient → String
  | .federalFiscus => "Fiskus des Bundes"
  | .stateFiscus state => s!"Fiskus des Landes {state.label}"
  | .publicLegalPerson name | .other name => name

def Recipient.isFiscus : Recipient → Bool
  | .federalFiscus | .stateFiscus _ => true
  | _ => false

inductive StateDesignation
  | fiscus
  | substitute (body : Recipient) (appliesToThisCase : Evidence)
  | unknown
  deriving Repr

structure Appointment where
  recipient : Recipient
  act : Occurrence
  appliesToThisShareAtEnding : Evidence := .unknown
  issuedByCompetentOrgan : Evidence := .unknown
  deriving Repr

structure AssetCase where
  foundation : String
  assetScope : String
  asOf : Tick
  kind : EndKind
  ending : Occurrence
  endingIsLegallyEffectiveForFoundation : Evidence := .unknown
  charterBeneficiary : Record Appointment := {}
  charterAuthorizesOrgan : Evidence := .unknown
  organBeneficiary : Record Appointment := {}
  formerSeatState : Option State := none
  stateFallback : StateDesignation := .unknown
  purposeUseFeasible : Evidence := .unknown
  insolvencyProceedingsCoverThisEstate : Evidence := .unknown
  deriving Repr

def AssetCase.scope (f : AssetCase) : Guard := .all [
  .check "Betroffene Stiftung und Umfang des Vermögensanfalls bezeichnet"
    (!f.foundation.isEmpty && !f.assetScope.isEmpty),
  match f.kind with
  | .dissolved | .annulled => .top
  | .other => .bottom
  | .unknown => .fact "Jeweils erfasste Auflösung oder Aufhebung festgestellt" .unknown [charterSource],
  f.ending.observed f.asOf "Auflösung oder Aufhebung dieser Stiftung" [charterSource],
  .fact "Die bezeichnete Auflösung oder Aufhebung ist rechtswirksam"
    f.endingIsLegallyEffectiveForFoundation [charterSource]]

def AssetCase.direct (f : AssetCase) : Guard :=
  f.charterBeneficiary.guard "Bezeichnete Anfallbestimmung in der Stiftungssatzung" [charterSource] fun entry =>
    .all [entry.act.observed f.ending.atTime "Vorliegende Satzungsbestimmung" [charterSource],
      .check "Anfallberechtigter identifiziert" (!entry.recipient.description.isEmpty),
      .fact "Wirksame Satzung weist diesem Empfänger gerade den bezeichneten Vermögensumfang zu"
        entry.appliesToThisShareAtEnding [charterSource]]

def AssetCase.byOrgan (f : AssetCase) : Guard := .all [
  .fact "Wirksame Satzung überträgt die Bestimmung dem Organ" f.charterAuthorizesOrgan [organSource],
  f.organBeneficiary.guard "Satzungsmäßig wirksame Bestimmung durch das zuständige Organ" [organSource] fun entry =>
    .all [entry.act.observed f.asOf "Tatsächlich vorgenommene Anfallbestimmung" [organSource],
      .check "Anfallberechtigter identifiziert" (!entry.recipient.description.isEmpty),
      .fact "Bezeichnetes Organ war zuständig" entry.issuedByCompetentOrgan [organSource],
      .fact "Organbestimmung erfasst den konkreten Vermögensanfall mit Wirkung zum rechtlich einschlägigen Zeitpunkt"
        entry.appliesToThisShareAtEnding [organSource]]]

def AssetCase.competingDesignations (f : AssetCase) : Guard :=
  match f.charterBeneficiary.selected, f.organBeneficiary.selected with
  | some charter, some organ => .all [f.direct, f.byOrgan,
      .check "Zwei bezeichnete Bestimmungen weisen denselben Umfang verschiedenen Empfängern zu"
        (charter.recipient != organ.recipient)]
  | _, _ => .bottom

def AssetCase.designationConsistent (f : AssetCase) : Guard :=
  if f.competingDesignations.established then
    .fact "Bestimmungen desselben Vermögensanfalls widersprechen sich" .disputed [charterSource, organSource]
  else .top

def AssetCase.unassigned (f : AssetCase) : Guard := .all [f.scope, .deny (.any [f.direct, f.byOrgan])]

def AssetCase.seatFallback (f : AssetCase) : Guard := .all [
  f.unassigned,
  AssociationDissolution.seatIn f.formerSeatState [fiscusSource],
  match f.stateFallback with
  | .fiscus => .top
  | .substitute (.publicLegalPerson _) covered => .deny (.fact
      "Die landesrechtliche Bestimmung einer öffentlichen Ersatzperson greift für diesen Anfall"
      covered [publicReplacementSource])
  | .substitute _ _ => .fact "Eignung der geltend gemachten Ersatzperson als juristische Person des öffentlichen Rechts"
      .disputed [publicReplacementSource]
  | .unknown => .fact "Anwendbare landesrechtliche Ersatzregelung geprüft" .unknown [publicReplacementSource]]

def AssetCase.publicBodyFallback (f : AssetCase) : Guard := .all [
  f.unassigned, AssociationDissolution.seatIn f.formerSeatState [publicReplacementSource],
  match f.stateFallback with
  | .substitute (.publicLegalPerson name) covered => .all [
      .check "Andere juristische Person des öffentlichen Rechts bezeichnet" (!name.isEmpty),
      .fact "Die geltende landesrechtliche Vorschrift bestimmt diese Person für den vorliegenden Auffangfall"
        covered [publicReplacementSource]]
  | .substitute _ _ | .fiscus => .bottom
  | .unknown => .fact "Bezeichnete landesrechtliche Ersatzperson geklärt" .unknown [publicReplacementSource]]

def AssetCase.namedRecipientOfClass (f : AssetCase) (isFiscus : Bool) : Guard :=
  let selectedClass := fun (record : Record Appointment) (designated : Guard) =>
    record.guard "Zu prüfende Empfängerart der wirksamen Bestimmung" [charterSource, organSource] fun entry =>
      .all [designated, .check "Bezeichnete Empfängerart entspricht diesem Regelzweig"
        (entry.recipient.isFiscus == isFiscus)]
  .all [f.scope, f.designationConsistent,
    .any [selectedClass f.charterBeneficiary f.direct, selectedClass f.organBeneficiary f.byOrgan]]

def AssetCase.publicSuccession (f : AssetCase) : Guard :=
  .any [f.seatFallback, f.publicBodyFallback, f.namedRecipientOfClass true]

def AssetCase.otherSuccession (f : AssetCase) : Guard :=
  f.namedRecipientOfClass false

def AssetCase.liquidationRequired (f : AssetCase) : Guard := .all [
  f.otherSuccession,
  .deny (.fact "Über denselben Vermögensumfang ist ein einschlägiges Insolvenzverfahren eröffnet"
    f.insolvencyProceedingsCoverThisEstate [AssociationDissolution.liquidationSource])]

def assetRules (f : AssetCase) : List (Branch String) :=
  let s := s!"{f.foundation} · {f.assetScope}"
  let time := some f.ending.atTime
  let direct := (f.charterBeneficiary.selected.map (·.recipient.description)).getD "bezeichneter Empfänger"
  let organ := (f.organBeneficiary.selected.map (·.recipient.description)).getD "bezeichneter Empfänger"
  let public := f.publicSuccession
  [⟨"charter-recipient-entitled-to-foundation-asset-share", [charterSource], s,
    s!"Die Satzung bestimmt {direct} für den bezeichneten Anfallumfang.",
    .all [f.scope, f.direct, f.designationConsistent], time⟩,
   ⟨"foundation-charter-may-authorize-recipient-selection-by-organ", [organSource], f.foundation,
    "Die Satzung kann die Bestimmung der Anfallberechtigten einem Stiftungsorgan übertragen.",
    .check "Stiftung bezeichnet" (!f.foundation.isEmpty), none⟩,
   ⟨"authorized-organ-has-designated-recipient", [organSource], s,
    s!"Die wirksame Organbestimmung weist den bezeichneten Anfallumfang {organ} zu.",
    .all [f.scope, f.byOrgan, f.designationConsistent], time⟩,
   ⟨"competing-charter-and-organ-designations-are-recorded", [charterSource, organSource], s,
    "Für denselben Umfang liegen miteinander unvereinbare Empfängerzuordnungen zur Prüfung vor.",
    .all [f.scope, f.competingDesignations], time⟩,
   ⟨"estate-falls-to-fiscus-at-foundations-former-seat", [fiscusSource], s,
    s!"Der Fiskus am früheren Satzungssitz ({(f.formerSeatState.map State.label).getD "offen"}) ist gesetzlicher Anfallberechtigter.",
    f.seatFallback, time⟩,
   ⟨"state-law-can-designate-public-legal-person", [publicReplacementSource], s,
    "Landesrecht kann an Stelle des Fiskus eine andere juristische Person des öffentlichen Rechts bestimmen.",
    f.unassigned, none⟩,
   ⟨"designated-public-legal-person-receives-assets", [publicReplacementSource], s,
    "Die landesrechtlich bestimmte juristische Person des öffentlichen Rechts ist Anfallberechtigte.",
    f.publicBodyFallback, time⟩,
   ⟨"fiscus-or-state-substitute-receives-under-section-46", [publicRulesSource, AssociationDissolution.successionSource],
    s, "Bei diesem öffentlichen Empfänger gelten die Vorschriften zum gesetzlichen Erbanfall beim Fiskus entsprechend.",
    public, time⟩,
   ⟨"public-recipient-must-use-assets-for-foundation-purpose-where-feasible",
    [publicRulesSource, AssociationDissolution.purposeUseSource], s,
    "Die öffentliche Anfallberechtigte muss das Vermögen soweit tunlich zweckentsprechend verwenden.", public, time⟩,
   ⟨"designated-use-of-assets-for-purpose-is-feasible", [publicRulesSource, AssociationDissolution.purposeUseSource], s,
    "Die gewählte zweckentsprechende Verwendung ist nach der Fallakte tunlich.",
    .all [public, .fact "Konkrete zweckentsprechende Verwendung ist tunlich"
      f.purposeUseFeasible [AssociationDissolution.purposeUseSource]], none⟩,
   ⟨"other-recipient-triggers-corresponding-liquidation-rules", [liquidationSource], s,
    "Bei diesem anderen Anfallberechtigten gelten die Vorschriften der §§ 47 bis 53 entsprechend.",
    f.otherSuccession, time⟩,
   ⟨"foundation-assets-subject-to-ordinary-liquidation",
    [liquidationSource, AssociationDissolution.liquidationSource], s,
    "Bei dem bezeichneten Anfall ist die entsprechende Liquidation nach § 47 geboten.",
    f.liquidationRequired, time⟩]

inductive LiquidationInquiry
  | office (facts : AssociationLiquidation.LiquidatorOffice)
  | business (facts : AssociationLiquidation.LiquidationTask)
  | publication (facts : AssociationLiquidation.AnnouncementCase)
  | creditors (facts : AssociationLiquidation.CreditorSafeguard)
  | liability (facts : AssociationLiquidation.LiquidatorLoss)
  deriving Repr

def adaptedLiquidation (f : AssetCase) (inquiry : LiquidationInquiry)
    (sameEndAndAssets : Evidence) : List (Branch String) :=
  let (identity, atTime, branches) := match inquiry with
    | .office facts => (facts.phase.association, some facts.phase.asOf, AssociationLiquidation.officeRules facts)
    | .business facts => (facts.phase.association, some facts.phase.asOf, AssociationLiquidation.taskRules facts)
    | .publication facts => (facts.medium.association, none, AssociationLiquidation.announcementRules facts)
    | .creditors facts => (facts.phase.association, some facts.phase.asOf, AssociationLiquidation.safeguardRules facts)
    | .liability facts => (facts.association, some facts.asOf, AssociationLiquidation.liabilityRules facts)
  let scope := Guard.all [f.liquidationRequired,
    .check "Liquidationsfall betrifft die bezeichnete Stiftung" (identity == f.foundation),
    .check "Zeitmarke der Liquidationsprüfung ist dem Bewertungszeitpunkt zugeordnet" (atTime.all (· == f.asOf)),
    .fact "Liquidationsbefund gehört zum selben Ereignis, Bewertungsbezug und Vermögensumfang"
      sameEndAndAssets [liquidationSource]]
  branches.map fun branch =>
    let text := branch.outcome.replace "oder Entziehung" "oder Aufhebung"
    ⟨branch.id, liquidationSource :: branch.sources, branch.subject,
      (text.replace "Vereinssitzes" "Satzungssitzes").replace "Verein" "Stiftung",
      .all [scope, FoundationOrgans.adaptedPremises branch.guard], branch.eventAt⟩

private def happened (name : String) (atTime : Tick) : Occurrence := ⟨name, atTime, .yes⟩

private def only (entry : α) : Record α := ⟨some entry, .yes⟩

private def absent : Record α := ⟨none, .yes⟩

def fallback : AssetCase := {
  foundation := "Stiftung Lesesaal", assetScope := "dieses ungeteilte Abwicklungsvermögen",
  asOf := 30, kind := .dissolved, ending := happened "Wirksame Auflösung" 19,
  endingIsLegallyEffectiveForFoundation := .yes, charterBeneficiary := absent,
  charterAuthorizesOrgan := .no, organBeneficiary := absent,
  formerSeatState := some .hesse, stateFallback := .fiscus, purposeUseFeasible := .yes,
  insolvencyProceedingsCoverThisEstate := .no }

def privateRecipient : AssetCase := {
  fallback with charterBeneficiary := only ⟨.other "Anfallberechtigte Person P",
    happened "Satzung des Anfalls" 2, .yes, .unknown⟩ }

def delegatedRecipient : AssetCase := {
  fallback with
  charterAuthorizesOrgan := .yes, organBeneficiary := only ⟨.federalFiscus,
    happened "Bestimmung durch Kuratorium" 15, .yes, .yes⟩ }

def statutorySubstitute : AssetCase := {
  fallback with stateFallback := .substitute (.publicLegalPerson "Öffentliche Stiftungsanstalt A") .yes }

def office : AssociationLiquidation.LiquidatorOffice := {
  phase := {
    association := privateRecipient.foundation, asOf := 30, legallyDue := .yes,
    beginning := happened "Beginn der nach § 47 gebotenen Liquidation der Stiftung" 19,
    completion := absent },
  boardEntitled := .yes, separateAppointment := absent }

def ongoingBusiness : AssociationLiquidation.LiquidationTask := {
  phase := office.phase, task := .finishPending, subject := "Vertrag G",
  actorIsLiquidator := .yes, existsInThisPhase := .yes }

private def status (branches : List (Branch String)) (key : String) : Option Evidence :=
  (branches.find? fun branch => branch.id == key).map fun branch =>
    if branch.supported then .yes else if branch.guard.established false then .no else .unknown

theorem charterOrOrganMayDetermineBeneficiaryButCompetingDesignationsStayOpen :
    status (assetRules privateRecipient) "charter-recipient-entitled-to-foundation-asset-share" = some .yes ∧
    status (assetRules privateRecipient) "estate-falls-to-fiscus-at-foundations-former-seat" = some .no ∧
    status (assetRules delegatedRecipient) "authorized-organ-has-designated-recipient" = some .yes ∧
    status (assetRules delegatedRecipient) "fiscus-or-state-substitute-receives-under-section-46" = some .yes ∧
    status (assetRules { delegatedRecipient with charterBeneficiary := privateRecipient.charterBeneficiary })
      "competing-charter-and-organ-designations-are-recorded" = some .yes ∧
    status (assetRules { delegatedRecipient with charterBeneficiary := privateRecipient.charterBeneficiary })
      "charter-recipient-entitled-to-foundation-asset-share" = some .unknown := by decide

theorem fallbackRecipientKeepsPublicRulesSeparateFromLiquidation :
    status (assetRules fallback) "estate-falls-to-fiscus-at-foundations-former-seat" = some .yes ∧
    status (assetRules statutorySubstitute) "designated-public-legal-person-receives-assets" = some .yes ∧
    status (assetRules statutorySubstitute) "estate-falls-to-fiscus-at-foundations-former-seat" = some .no ∧
    status (assetRules statutorySubstitute) "fiscus-or-state-substitute-receives-under-section-46" = some .yes ∧
    status (assetRules { fallback with formerSeatState := none }) "estate-falls-to-fiscus-at-foundations-former-seat" =
      some .unknown ∧
    status (assetRules { privateRecipient with charterBeneficiary := only ⟨.publicLegalPerson "Öffentliche Anstalt A",
      happened "Satzungsbestimmung" 2, .yes, .unknown⟩ })
      "other-recipient-triggers-corresponding-liquidation-rules" = some .yes ∧
    status (assetRules privateRecipient) "foundation-assets-subject-to-ordinary-liquidation" = some .yes ∧
    status (assetRules { privateRecipient with insolvencyProceedingsCoverThisEstate := .yes })
      "foundation-assets-subject-to-ordinary-liquidation" = some .no := by decide

theorem analogousLiquidationRequiresTheSameFoundationAndEstate :
    status (adaptedLiquidation privateRecipient (.office office) .yes) "board-conducts-liquidation" = some .yes ∧
    status (adaptedLiquidation privateRecipient (.business ongoingBusiness) .yes) "pending-business-must-end" = some .yes ∧
    status (adaptedLiquidation privateRecipient (.office office) .unknown) "board-conducts-liquidation" = some .unknown ∧
    status (adaptedLiquidation fallback (.office office) .yes) "board-conducts-liquidation" = some .no ∧
    status (adaptedLiquidation privateRecipient (.office { office with
      phase := { office.phase with association := "Andere Stiftung" } }) .yes)
      "board-conducts-liquidation" = some .no := by decide

private def sample (id description : String) (branches : List (Branch String)) : PackageCase :=
  ⟨id, description, branches, some 30, [], []⟩

def cases : List PackageCase := [
  sample "fas-private" "Eine Person ist für den bezeichneten Vermögensanfall wirksam durch die Satzung bestimmt."
    (assetRules privateRecipient),
  sample "fas-organ" "Das satzungsmäßig befugte Organ bestimmt den Bundesfiskus für den bezeichneten Umfang."
    (assetRules delegatedRecipient),
  sample "fas-competing" "Satzungs- und Organbestimmung weisen denselben Umfang verschiedenen Empfängern zu."
    (assetRules { delegatedRecipient with charterBeneficiary := privateRecipient.charterBeneficiary }),
  sample "fas-fallback" "Weder eine direkte noch eine wirksame Organbestimmung ist vorhanden. Maßgeblich ist der frühere Satzungssitz."
    (assetRules fallback),
  sample "fas-fallback-no-seat" "Das Land des früheren Satzungssitzes steht noch nicht fest."
    (assetRules { fallback with formerSeatState := none }),
  sample "fas-law-substitute" "Landesrecht bestimmt für diesen Anfall eine andere juristische Person des öffentlichen Rechts."
    (assetRules statutorySubstitute),
  sample "fas-substitute-not-applicable" "Die geprüfte Ersatzvorschrift gilt für den konkreten Anfall nachweislich nicht."
    (assetRules { statutorySubstitute with stateFallback := .substitute (.publicLegalPerson "Anstalt A") .no }),
  sample "fas-insolvency" "Für den sonstigen Anfallumfang läuft ein einschlägig eröffnetes Insolvenzverfahren."
    (assetRules { privateRecipient with insolvencyProceedingsCoverThisEstate := .yes }),
  sample "fas-liquidator-office" "Der Vorstand übernimmt nach belegtem Anfall an eine private Person und ausbleibender Ersatzbestellung die Liquidation."
    (assetRules privateRecipient ++ adaptedLiquidation privateRecipient (.office office) .yes),
  sample "fas-liquidator-finishes-business" "Die Liquidation muss ein laufendes Geschäft der bezeichneten Stiftung beenden."
    (adaptedLiquidation privateRecipient (.business ongoingBusiness) .yes),
  sample "fas-wrong-liquidation-estate" "Die erfassten Liquidationsmaßnahmen betreffen eine andere Stiftung."
    (adaptedLiquidation privateRecipient (.office { office with
      phase := { office.phase with association := "Andere Stiftung" } }) .yes)]

def package : Package := ⟨"foundation-asset-succession", "Vermögensanfall und Liquidation der Stiftung (§ 87c BGB)", cases⟩

end GermanLegalLean.BGB.FoundationAssetSuccession
