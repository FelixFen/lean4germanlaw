import GermanLegalLean.Statutes.BGB.LandPachtDuties

namespace GermanLegalLean.BGB.LandPachtMeasuresAndUse

open AvoidanceGrounds (Moment Observation)
open PachtContracts (PachtRef Review LandReview branch fact gap relate sameMoment)
open LandPachtDuties (during)

abbrev conservationSource := "bgb.588.1.1.necessary-conservation-measures-tolerated"
abbrev improvementSource := "bgb.588.2.1.improvement-tolerated-subject-to-unjustified-hardship"
abbrev costsSource := "bgb.588.2.2.reimburse-appropriate-costs-and-lost-yield"
abbrev advanceSource := "bgb.588.2.3.advance-on-request"
abbrev increaseSource := "bgb.588.3.1.increased-yields-allow-demand-for-consent-to-reasonable-increase"
abbrev businessHardshipSource := "bgb.588.3.1.unreasonable-increase-for-farm-excluded"
abbrev courtSource := "bgb.588.4.1.agricultural-court-decides-conservation-and-improvement-on-application"
abbrev replacesSource := "bgb.588.4.2.agricultural-court-may-replace-refused-consent"
abbrev otherPartySource := "bgb.589.1.1.third-party-use-including-subpacht-needs-permission"
abbrev poolingSource := "bgb.589.1.2.joint-agricultural-use-in-whole-or-part-needs-permission"
abbrev faultSource := "bgb.589.2.1.third-partys-fault-attributed-even-with-permission"

structure MeasureRef where
  pacht : PachtRef
  id : String
  deriving BEq, Repr

structure MeasureReview where
  ref : MeasureRef
  checkedAt : Moment
  necessaryToPreserve : Evidence := .unknown
  improvesThisHolding : Evidence := .unknown
  hardshipUnjustifiedOnBalancing : Evidence := .unknown
  executed : Observation := .unknown
  deriving Repr

def MeasureReview.context (m : MeasureReview) (r : Review) (land : LandReview) (source : String) : Guard :=
  r.atSameTime m.ref.pacht m.checkedAt source (.all [
    during r land source,.check "Die Einwirkung auf diese Pachtsache ist konkret bezeichnet" !m.ref.id.isEmpty])

def MeasureReview.conservation (m : MeasureReview) (r : Review) (land : LandReview) : Guard := .all [
  m.context r land conservationSource,
  fact conservationSource "Die konkret bezeichnete Einwirkung ist zur Erhaltung dieser Pachtsache erforderlich" m.necessaryToPreserve]

def MeasureReview.improvement (m : MeasureReview) (r : Review) (land : LandReview) (source : String) : Guard := .all [
  m.context r land source,
  fact source "Einwirkung ist eine konkrete Verbesserung dieser Pachtsache" m.improvesThisHolding]

def MeasureReview.improvementTolerated (m : MeasureReview) (r : Review) (land : LandReview) : Guard := .all [
  m.improvement r land improvementSource,
  .deny (fact improvementSource "Die Verbesserung bedeutet für den Pächter eine unter Würdigung der berechtigten Verpächterinteressen unzumutbare Härte"
    m.hardshipUnjustifiedOnBalancing)]

structure LossReview where
  ref : MeasureRef
  checkedAt : Moment
  monetaryOutlaysCents : Nat
  lostYieldsCents : Nat
  attributableAndAppropriateScope : Evidence := .unknown
  deriving Repr

def LossReview.total (v : LossReview) : Nat := v.monetaryOutlaysCents + v.lostYieldsCents

def LossReview.owed (v : LossReview) (m : MeasureReview) (r : Review) (land : LandReview) : Guard :=
  r.atSameTime v.ref.pacht v.checkedAt costsSource (
    if v.ref != m.ref then gap costsSource "Aufwendungen und entgangene Erträge für genau diese Maßnahme"
    else
      let g := Guard.all [m.improvement r land costsSource,
        m.executed.seen r.asOf "Die konkrete Verbesserung wurde tatsächlich ausgeführt" [costsSource],
        fact costsSource "Tatsächliche Aufwendungen und entgangene Erträge sind auf diese Maßnahme und den angemessenen Umfang bezogen"
          v.attributableAndAppropriateScope]
      if g.established then .all [g,.check "Angemessener Ersatzbetrag ist positiv" (0 < v.total)] else g)

structure AdvanceRequest where
  ref : MeasureRef
  claimant : String
  asked : Observation
  legallyAppropriateAmountChecked : Evidence := .unknown
  deriving Repr

def AdvanceRequest.owed (a : AdvanceRequest) (m : MeasureReview) (r : Review) (land : LandReview) : Guard :=
  if a.ref != m.ref then gap advanceSource "Vorschussverlangen zu genau dieser Verbesserung"
  else .all [
    m.improvement r land advanceSource,
    .check "Das Verlangen stammt vom konkret bezeichneten Pächter" (a.claimant == r.ref.tenant),
    a.asked.seen r.asOf "Zugeordnetes Verlangen nach Vorschuss ist erfolgt" [advanceSource],
    fact advanceSource "Positiver und angemessener Vorschussbetrag für diesbezüglichen Ersatz ist geprüft" a.legallyAppropriateAmountChecked]

structure IncreasedYield where
  ref : MeasureRef
  reviewedAt : Moment
  earlierYieldCents : Nat
  achievedYieldCents : Nat
  achievableYieldUnderProperManagementCents : Nat
  changeAttributableAndComparable : Evidence := .unknown
  appropriatePositiveIncreaseAssessed : Evidence := .unknown
  increaseIsUnreasonableUnderOperatingConditions : Evidence := .unknown
  deriving Repr

def IncreasedYield.growth (f : IncreasedYield) : Nat :=
  max f.achievedYieldCents f.achievableYieldUnderProperManagementCents - f.earlierYieldCents

def IncreasedYield.base (f : IncreasedYield) (m : MeasureReview) (r : Review) (land : LandReview) : Guard :=
  r.atSameTime f.ref.pacht f.reviewedAt increaseSource (
    if f.ref != m.ref then gap increaseSource "Rechtlich erhebliche Mehrerträge gerade infolge derselben Verbesserung"
    else
      let checked := Guard.all [
        m.improvement r land increaseSource,
        m.executed.seen r.asOf "Die zugeordneten Verbesserungen sind durchgeführt" [increaseSource],
        fact increaseSource "Ausgangsertrag und tatsächlicher oder ordnungsmäßig möglicher Ertrag sind vergleichbar und der Maßnahme zuzurechnen"
          f.changeAttributableAndComparable,
        fact increaseSource "Eine positive Erhöhung der Pacht ist in diesem Umfang angemessen bemessen" f.appropriatePositiveIncreaseAssessed]
      if checked.established then .all [checked,
        .check s!"Vergleich liefert eine beurteilte Mehrertragsdifferenz von {f.growth} Cent" (0 < f.growth)]
      else checked)

def IncreasedYield.hardship (f : IncreasedYield) : Guard :=
  fact businessHardshipSource "Die bezeichnete Erhöhung ist nach den konkreten Betriebsverhältnissen für den Pächter unzumutbar"
    f.increaseIsUnreasonableUnderOperatingConditions

def IncreasedYield.consentMayBeDemanded (f : IncreasedYield) (m : MeasureReview) (r : Review) (land : LandReview) : Guard :=
  .all [f.base m r land,.deny f.hardship]

inductive DisputeKind where
  | conservation | improvementAndReimbursement | other | unresolved | disputed
  deriving Repr

structure AgriculturalCourtApplication where
  ref : MeasureRef
  applicant : String
  proceeding : String
  court : String
  filed : Observation
  competentAgriculturalCourt : Evidence := .unknown
  deriving Repr

def AgriculturalCourtApplication.received (a : AgriculturalCourtApplication) (m : MeasureReview)
    (r : Review) (land : LandReview) (source : String) : Guard :=
  if a.ref != m.ref then gap source "Antrag betrifft genau diese Maßnahme und Landpacht"
  else .all [m.context r land source,
    .check "Antragsteller, Gericht und dieser gerichtliche Vorgang sind bestimmt"
      (!a.proceeding.isEmpty && !a.court.isEmpty && (a.applicant == r.ref.landlord || a.applicant == r.ref.tenant)),
    a.filed.seen r.asOf "Rechtlich zugeordneter Antrag beim Landwirtschaftsgericht ist erfolgt" [source],
    fact source "Gericht ist als Landwirtschaftsgericht für das konkrete Verfahren zuständig" a.competentAgriculturalCourt]

def AgriculturalCourtApplication.adjudicates (a : AgriculturalCourtApplication) (kind : DisputeKind)
    (m : MeasureReview) (r : Review) (land : LandReview) : Guard := .all [
  a.received m r land courtSource,
  match kind with
  | .conservation | .improvementAndReimbursement => .top
  | .other => .bottom
  | .unresolved => gap courtSource "Der konkrete Rechtsstreit betrifft Erhaltung oder Verbesserung nach den Absätzen 1 oder 2"
  | .disputed => fact courtSource "Gesetzlicher Gegenstand des Rechtsstreits ist streitig" .disputed]

structure RefusedConsent where
  ref : MeasureRef
  refusingTenant : String
  refusal : Observation
  refusesThisProposedIncrease : Evidence := .unknown
  deriving Repr

def RefusedConsent.mayBeReplaced (c : RefusedConsent) (a : AgriculturalCourtApplication)
    (f : IncreasedYield) (m : MeasureReview) (r : Review) (land : LandReview) : Guard :=
  if c.ref != m.ref then gap replacesSource "Weigerung muss die Einwilligung in genau diese Pachterhöhung betreffen"
  else .all [
    f.consentMayBeDemanded m r land,a.received m r land replacesSource,
    .check "Antrag stammt vom Verpächter und Weigerung vom bezeichneten Pächter"
      (a.applicant == r.ref.landlord && c.refusingTenant == r.ref.tenant),
    c.refusal.seen r.asOf "Der Pächter hat die konkret begehrte Einwilligung verweigert" [replacesSource],
    relate c.refusal a.filed Moment.noLaterThan replacesSource "Antrag auf Ersetzung liegt seit der Weigerung vor",
    fact replacesSource "Die Weigerung betrifft gerade die geprüfte Pachterhöhung" c.refusesThisProposedIncrease]

inductive TransferKind where
  | toThirdParty (asThirdPartyForThisUse : Evidence) (isSubpacht : Evidence)
  | agriculturalPool (areaDescription : String) (agriculturalAssociationForJointUse : Evidence)
  | unresolved | disputed
  deriving Repr

def TransferKind.source : TransferKind → String
  | .agriculturalPool .. => poolingSource
  | _ => otherPartySource

structure TransferReview where
  ref : PachtRef
  transfer : String
  recipient : String
  checkedAt : Moment
  performed : Observation
  kind : TransferKind
  legallyIdentifiedUseTransfer : Evidence := .unknown
  deriving Repr

def TransferReview.base (t : TransferReview) (r : Review) (land : LandReview) (source : String) : Guard :=
  r.atSameTime t.ref t.checkedAt source (.all [
    during r land source,
    .check "Die konkrete Nutzungsüberlassung durch den Pächter und ihr Empfänger sind bezeichnet"
      (!t.transfer.isEmpty && !t.recipient.isEmpty && t.recipient != r.ref.tenant && t.recipient != r.ref.landlord),
    fact source "Die rechtlich geplante oder tatsächlich ausgeführte Nutzungsüberlassung betrifft diese Pachtsache"
      t.legallyIdentifiedUseTransfer,
    match t.kind with
    | .toThirdParty third subpacht =>
      if third == .no && subpacht == .yes then
        fact source "Die Akte bestätigt eine Unterpacht und verneint die Überlassung an einen Dritten" .disputed
      else .any [fact source "Erfasst ist eine Nutzungsüberlassung an einen Dritten" third,
        fact source "Die konkret bezeichnete Unterpacht ist rechtlich festgestellt" subpacht]
    | .agriculturalPool area applies => .all [
        .check "Nutzungseinbringung der ganzen Pachtsache oder eines bestimmten Teils ist bezeichnet" !area.isEmpty,
        fact source "Empfänger ist ein landwirtschaftlicher Zusammenschluss zum Zweck gemeinsamer Nutzung" applies]
    | .unresolved => gap source "Art der konkret geplanten Nutzungsüberlassung ist zu beurteilen"
    | .disputed => fact source "Art der Überlassung ist streitig" .disputed])

structure PermissionReview where
  ref : PachtRef
  checkedAt : Moment
  transfer : String
  recipient : String
  legallyEffectivePermissionForThisTransfer : Evidence := .unknown
  deriving Repr

def PermissionReview.has (p : PermissionReview) (t : TransferReview) (r : Review) : Guard :=
  r.atSameTime p.ref p.checkedAt t.kind.source (
    if p.transfer != t.transfer || p.recipient != t.recipient then
      gap t.kind.source "Erlaubnis des Verpächters zu genau dieser Form und Reichweite der Überlassung"
    else fact t.kind.source "Erlaubnis des Verpächters liegt für die konkret bezeichnete Überlassung vor"
      p.legallyEffectivePermissionForThisTransfer)

def TransferReview.prohibited (t : TransferReview) (p : PermissionReview) (r : Review) (land : LandReview) : Guard :=
  .all [t.base r land t.kind.source,.deny (p.has t r)]

structure UsageFault where
  ref : PachtRef
  transfer : String
  actor : String
  fault : Observation
  recipientWasLegallyADifferentThirdParty : Evidence := .unknown
  culpableConductDuringThisUse : Evidence := .unknown
  deriving Repr

def UsageFault.imputed (f : UsageFault) (t : TransferReview) (r : Review) (land : LandReview) : Guard :=
  if f.ref != t.ref || f.transfer != t.transfer || f.actor != t.recipient then
    gap faultSource "Verschulden muss diesem Dritten bei der konkreten Nutzungsüberlassung zugeordnet sein"
  else .all [
    t.base r land faultSource,t.performed.seen r.asOf "Die konkrete Nutzungsüberlassung durch den Pächter wurde vorgenommen" [faultSource],
    f.fault.seen r.asOf "Die konkrete Handlung oder Unterlassung des beauftragten Dritten ist belegt" [faultSource],
    relate r.conclusion t.performed Moment.noLaterThan faultSource "Die Überlassung liegt seit Abschluss dieses Landpachtvertrags vor",
    (match t.performed.when?,f.fault.when? with
     | some granted,some action => .all [r.interval.includes granted faultSource,r.interval.includes action faultSource]
     | _,_ => gap faultSource "Überlassung und Verschulden liegen beide im maßgeblichen rechtlichen Pachtzeitraum"),
    relate t.performed f.fault Moment.noLaterThan faultSource "Verschulden fällt seit der tatsächlichen Überlassung an",
    fact faultSource "Empfänger der tatsächlichen Nutzungsüberlassung ist für diese Zurechnung ein Dritter" f.recipientWasLegallyADifferentThirdParty,
    fact faultSource "Konkretes Verschulden des Dritten bei der Nutzung ist rechtlich festgestellt" f.culpableConductDuringThisUse]

def conservationRule (m : MeasureReview) (r : Review) (land : LandReview) : Branch String :=
  branch "land-measures" "conservation" "Der Pächter hat die notwendige Einwirkung zur Erhaltung der Pachtsache zu dulden."
    r [conservationSource] (m.conservation r land)

def improvementRule (m : MeasureReview) (r : Review) (land : LandReview) : Branch String :=
  branch "land-measures" "improvement" "Der Pächter hat die geprüfte Verbesserung unter Berücksichtigung der Härteausnahme zu dulden."
    r [improvementSource] (m.improvementTolerated r land)

def costsRule (v : LossReview) (m : MeasureReview) (r : Review) (land : LandReview) : Branch String :=
  let applicable := v.owed m r land
  let text := if applicable.established then s!"Der Verpächter schuldet im angemessenen Umfang {v.total} Cent aus Aufwendungen und entgangenen Erträgen."
    else "Der Verpächter hat die im konkreten Umfang angemessenen Aufwendungen und entgangenen Erträge zu ersetzen."
  branch "land-measures" "outlays-and-lost-yield" text r [costsSource] applicable

def advanceRule (a : AdvanceRequest) (m : MeasureReview) (r : Review) (land : LandReview) : Branch String :=
  branch "land-measures" "advance-on-request" "Der Verpächter hat auf das festgestellte Verlangen den beurteilten Vorschuss zu leisten."
    r [advanceSource] (a.owed m r land)

def increaseRule (f : IncreasedYield) (m : MeasureReview) (r : Review) (land : LandReview) : Branch String :=
  branch "land-measures" "demand-consent-to-increase" "Der Verpächter kann Einwilligung in die angemessene Pachterhöhung wegen der beurteilten Mehrerträge verlangen."
    r [increaseSource] (f.consentMayBeDemanded m r land)

def hardshipRule (f : IncreasedYield) (m : MeasureReview) (r : Review) (land : LandReview) : Branch String :=
  branch "land-measures" "increase-barred-by-business-hardship" "Die Erhöhung kann der Pächter wegen der konkreten Betriebsverhältnisse ablehnen."
    r [businessHardshipSource] (.all [f.base m r land,f.hardship])

def courtRule (a : AgriculturalCourtApplication) (kind : DisputeKind)
    (m : MeasureReview) (r : Review) (land : LandReview) : Branch String :=
  branch "land-measures" "agricultural-court-decides" "Das Landwirtschaftsgericht entscheidet den beurteilten Streit nach Abs. 1 oder 2 auf Antrag."
    r [courtSource] (a.adjudicates kind m r land)

def replacementRule (c : RefusedConsent) (a : AgriculturalCourtApplication) (f : IncreasedYield)
    (m : MeasureReview) (r : Review) (land : LandReview) : Branch String :=
  branch "land-measures" "court-may-replace-consent" "Das Landwirtschaftsgericht kann auf den Antrag des Verpächters die verweigerte Einwilligung ersetzen."
    r [replacesSource] (c.mayBeReplaced a f m r land)

def unauthorisedUseRule (t : TransferReview) (p : PermissionReview) (r : Review) (land : LandReview) : Branch String :=
  branch "land-third-use" "without-permission-forbidden" "Die konkret bezeichnete Nutzungsüberlassung ist mangels Erlaubnis des Verpächters untersagt."
    r [t.kind.source] (t.prohibited p r land)

def faultRule (f : UsageFault) (t : TransferReview) (r : Review) (land : LandReview) : Branch String :=
  branch "land-third-use" "third-party-fault-attributed" "Der Pächter hat das zugeordnete Verschulden des Dritten bei der Nutzung zu vertreten."
    r [faultSource] (f.imputed t r land)

namespace Examples

open PachtContracts.Examples (day parcel review farmland)

private def key : MeasureRef := ⟨parcel,"Entwässerung und Bodenschutz E26"⟩
private def measure : MeasureReview := ⟨key,day 19,.yes,.yes,.no,.occurred (day 9)⟩
private def undue : MeasureReview := {measure with hardshipUnjustifiedOnBalancing := .yes}
private def damage : LossReview := ⟨key,day 19,8900,3210,.yes⟩
private def advance : AdvanceRequest := ⟨key,parcel.tenant,.occurred (day 8),.yes⟩
private def growth : IncreasedYield := ⟨key,day 19,84000,83000,103000,.yes,.yes,.no⟩
private def demand : AgriculturalCourtApplication := ⟨key,parcel.landlord,"Feldstreit B1","Landwirtschaftsgericht A",.occurred (day 17),.yes⟩
private def denied : RefusedConsent := ⟨key,parcel.tenant,.occurred (day 15),.yes⟩
private def useFile : TransferReview := ⟨parcel,"Nutzung Z5","Kirian",day 19,.occurred (day 13),.toThirdParty .yes .yes,.yes⟩
private def pooling : TransferReview := ⟨parcel,"Gemeinschaft C","Verbund M",day 19,.unknown,
  .agriculturalPool "Nur Flurstück 4" .yes,.yes⟩
private def lackOfPermission : PermissionReview := ⟨parcel,day 19,useFile.transfer,useFile.recipient,.no⟩
private def culpable : UsageFault := ⟨parcel,useFile.transfer,useFile.recipient,.occurred (day 16),.yes,.yes⟩
private def formerDate : Moment := ⟨Std.Time.PlainDate.ofYearMonthDayClip 2026 11 15,0⟩
private def priorUse := {useFile with performed := .occurred formerDate}
private def priorFault := {culpable with fault := .occurred formerDate}
private def openBy (g : Guard) : Bool := !g.established && !g.established false

set_option maxHeartbeats 8500000
set_option maxRecDepth 8192

theorem conservationAndImprovementRemainIndependentAndExpensesNeedTheirOwnProof :
    (conservationRule undue review farmland).supported = true ∧
    (improvementRule undue review farmland).guard.established false = true ∧
    (improvementRule measure review farmland).supported = true ∧
    (costsRule damage measure review farmland).supported = true ∧ damage.total = 12110 ∧
    openBy (costsRule {damage with attributableAndAppropriateScope := .unknown} measure review farmland).guard = true ∧
    (advanceRule advance measure review farmland).supported = true ∧
    (advanceRule {advance with asked := .absent} measure review farmland).guard.established false = true := by decide

theorem attainableYieldAndJudicialSubstitutionHaveSeparatePrerequisites :
    growth.growth = 19000 ∧ (increaseRule growth measure review farmland).supported = true ∧
    (hardshipRule {growth with increaseIsUnreasonableUnderOperatingConditions := .yes} measure review farmland).supported = true ∧
    (increaseRule {growth with increaseIsUnreasonableUnderOperatingConditions := .yes} measure review farmland).guard.established false = true ∧
    (courtRule demand .conservation measure review farmland).supported = true ∧
    (courtRule demand .improvementAndReimbursement measure review farmland).supported = true ∧
    (courtRule demand .other measure review farmland).guard.established false = true ∧
    (replacementRule denied demand growth measure review farmland).supported = true ∧
    openBy (replacementRule {denied with refusal := .unknown} demand growth measure review farmland).guard = true := by decide

theorem permissionAndFaultAndPoolClassificationAnswerDistinctQuestions :
    (unauthorisedUseRule useFile lackOfPermission review farmland).supported = true ∧
    (unauthorisedUseRule useFile {lackOfPermission with legallyEffectivePermissionForThisTransfer := .yes} review farmland).guard.established false = true ∧
    openBy (unauthorisedUseRule useFile {lackOfPermission with legallyEffectivePermissionForThisTransfer := .unknown} review farmland).guard = true ∧
    (unauthorisedUseRule pooling ⟨parcel,day 19,pooling.transfer,pooling.recipient,.no⟩ review farmland).supported = true ∧
    (faultRule culpable useFile review farmland).supported = true ∧
    (faultRule priorFault priorUse review farmland).guard.established false = true ∧
    (faultRule culpable {useFile with performed := .absent} review farmland).guard.established false = true ∧
    openBy (faultRule {culpable with actor := "Fremder Nutzer"} useFile review farmland).guard = true := by decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"LN-" ++ id,description,findings,review.asOf.tick?,[],
  ["Betriebsverhältnisse, rechtliche Härte, angemessener Ersatz, Zumutbarkeit sowie Gerichtszuständigkeit werden im konkret bezeichneten Umfang beurteilt."]⟩

def cases : List PackageCase := [
  demo "ERHALTUNG-UND-VERBESSERUNG" "Die Einwirkung ist sowohl für die Erhaltung erforderlich als auch eine Verbesserung. Die beurteilte Härte sperrt die Verbesserungspflicht."
    [conservationRule undue review farmland,improvementRule undue review farmland],
  demo "VERBESSERUNG-UND-ERSATZ" "Die Verbesserung führt zu bezeugten Aufwendungen und entgangenen Erträgen. Der angemessene Ersatzumfang ist bewertet."
    [improvementRule measure review farmland,costsRule damage measure review farmland],
  demo "ERSATZUMFANG-OFFEN" "Die Ausführung ist belegt. Der angemessene und zurechenbare Ersatzumfang ist offen."
    [costsRule {damage with attributableAndAppropriateScope := .unknown} measure review farmland],
  demo "VORSCHUSS-VERLANGT" "Der Pächter hat für dieselbe Verbesserung Vorschuss in beurteiltem Umfang verlangt."
    [advanceRule advance measure review farmland],
  demo "VORSCHUSS-NICHT-VERLANGT" "Ein Verlangen des Pächters nach Vorschuss ist ausdrücklich ausgeschlossen."
    [advanceRule {advance with asked := .absent} measure review farmland],
  demo "MOEGLICHER-MEHRERTRAG" "Die bezifferte Steigerung wäre bei ordnungsmäßiger Bewirtschaftung der Maßnahme zuzurechnen. Die angemessene Erhöhung ist eingeordnet."
    [increaseRule growth measure review farmland],
  demo "BETRIEBLICH-UNZUMUTBARE-ERHOEHUNG" "Der Mehrertrag ist belegt. Die konkrete Pachterhöhung ist nach den Betriebsverhältnissen unzumutbar."
    [increaseRule {growth with increaseIsUnreasonableUnderOperatingConditions := .yes} measure review farmland,
     hardshipRule {growth with increaseIsUnreasonableUnderOperatingConditions := .yes} measure review farmland],
  demo "GERICHT-ERHALTUNG" "Der auf Antrag zu entscheidende Streit betrifft eine Erhaltungsmaßnahme."
    [courtRule demand .conservation measure review farmland],
  demo "GERICHT-ANDERER-STREIT" "Der Antrag betrifft eine eigenständige Frage außerhalb von Erhaltung und Verbesserung nach dieser Vorschrift."
    [courtRule demand .other measure review farmland],
  demo "ERSETZUNG-NACH-WEIGERUNG" "Die Einwilligung in die konkret zulässige Erhöhung wurde verweigert. Der Verpächter hat die Ersetzung beantragt."
    [replacementRule denied demand growth measure review farmland],
  demo "ERSETZUNG-WEIGERUNG-OFFEN" "Der Antrag liegt vor. Ob die konkret begehrte Einwilligung verweigert wurde, ist offen."
    [replacementRule {denied with refusal := .unknown} demand growth measure review farmland],
  demo "UNTERPACHT-OHNE-ERLAUBNIS" "Die bezeichnete Unterpacht erfolgt an einen Dritten und ohne Erlaubnis."
    [unauthorisedUseRule useFile lackOfPermission review farmland],
  demo "GEMEINSAME-NUTZUNG-OHNE-ERLAUBNIS" "Ein Teil des Grundstücks soll ohne Erlaubnis für den konkret bezeichneten landwirtschaftlichen Zusammenschluss genutzt werden."
    [unauthorisedUseRule pooling ⟨parcel,day 19,pooling.transfer,pooling.recipient,.no⟩ review farmland],
  demo "ERLAUBT-UND-DRITTES-VERSCHULDEN" "Die Erlaubnis reicht für diese Unterpacht. Ein konkret zugeordnetes Verschulden des Nutzers ist trotzdem gesondert belegt."
    [unauthorisedUseRule useFile {lackOfPermission with legallyEffectivePermissionForThisTransfer := .yes} review farmland,
     faultRule culpable useFile review farmland],
  demo "ERLAUBNIS-OFFEN" "Für genau die beurteilte Unterpacht fehlt ein belegter Befund über die Erlaubnis."
    [unauthorisedUseRule useFile {lackOfPermission with legallyEffectivePermissionForThisTransfer := .unknown} review farmland],
  demo "DRITTES-VERSCHULDEN-FREMDER-NUTZER" "Der Verschuldensbefund nennt einen anderen Nutzer."
    [faultRule {culpable with actor := "Fremder Nutzer"} useFile review farmland],
  demo "DRITTES-VERSCHULDEN-VOR-PACHTBEGINN" "Überlassung und Verschulden sind im November belegt. Der geprüfte Pachtvertrag beginnt erst im Dezember."
    [faultRule priorFault priorUse review farmland]
]

end Examples

def package : Package := ⟨"land-pacht-measures-and-use","Erhaltung, Verbesserung und Drittüberlassung bei Landpacht nach §§ 588 und 589 BGB",Examples.cases⟩

end GermanLegalLean.BGB.LandPachtMeasuresAndUse
