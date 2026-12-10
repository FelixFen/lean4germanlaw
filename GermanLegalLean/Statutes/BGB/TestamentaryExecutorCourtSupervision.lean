import GermanLegalLean.Statutes.BGB.TestamentaryExecutorOfficeEnding

namespace GermanLegalLean.BGB.TestamentaryExecutorCourtSupervision

open PerformanceBreach (Occurrence)
open TestamentaryExecutorAppointment (OfficeKey)
open TestamentaryExecutorAssumption (AppointmentRef)
open TestamentaryExecutorDuties (OfficeState)
open TestamentaryExecutorOfficeEnding (activeImmediatelyBefore consistentEnd)

abbrev dismissalSource := "bgb.2227.1.probate-court-may-dismiss-on-participants-application-for-important-ground"
abbrev breachSource := "bgb.2227.1.gross-duty-violation-as-an-important-ground"
abbrev inabilitySource := "bgb.2227.1.inability-to-manage-properly-as-an-important-ground"
abbrev inspectionSource := "bgb.2228.1.inspection-of-designated-declarations-with-credible-legal-interest"

private def fact (source label : String) (e : Evidence) : Guard := .fact label e [source]
private def gap (source label : String) : Guard := fact source label .unknown
private def emit (id subject outcome : String) (refs : List String) (g : Guard) (t : Tick) : Branch String :=
  ⟨id,refs,subject,outcome,g,if g.established then some t else none⟩

structure DismissalPetition where
  office : AppointmentRef
  proceeding : String
  court : String
  petitioner : String
  received : Occurrence
  participatingInThisProceeding : Evidence := .unknown
  effectivePetitionForDismissalOfThisExecutor : Evidence := .unknown
  deriving Repr

def DismissalPetition.bound (p : DismissalPetition) (o : OfficeState) (reviewAt : Tick) : Guard :=
  let src := dismissalSource
  .all [o.context.courtIdentified p.court [src],
    .check "Das Verfahren, der Antragsteller und die Amtsstellung sind eindeutig bezeichnet"
      (p.office == o.ref && !p.proceeding.isEmpty && !p.received.name.isEmpty &&
        !p.petitioner.isEmpty && p.petitioner != o.context.will.testator && o.context.fall ≤ p.received.atTime),
    p.received.observed reviewAt "Antrag auf Entlassung ist für dieses Verfahren eingegangen" [src],
    fact src "Die antragstellende Person ist Beteiligter gerade dieses Nachlassverfahrens" p.participatingInThisProceeding,
    fact src "Der Antrag auf Entlassung genau dieses Testamentsvollstreckers ist rechtlich beachtlich"
      p.effectivePetitionForDismissalOfThisExecutor]

inductive GroundKind where
  | grossDutyBreach (violatedDuty : String) (legallyGross : Evidence)
  | inability (affectedManagement : String) (legallyUnableToManage : Evidence)
  | otherImportantGround (identifiedReason : String) (legallySufficient : Evidence)
  | noneAfterReview | unknown | disputed
  deriving Repr

structure DismissalGround where
  office : AppointmentRef
  proceeding : String
  assessedAt : Tick
  kind : GroundKind
  deriving Repr

def DismissalGround.links (r : DismissalGround) (p : DismissalPetition) (o : OfficeState) (reviewAt : Tick) : Guard :=
  if r.office != o.ref || r.office != p.office || r.proceeding != p.proceeding || r.assessedAt != reviewAt then
    gap dismissalSource "Wichtiger Grund ist genau diesem Verfahren, Amt und Zeitpunkt zugeordnet"
  else .top

def DismissalGround.qualifies (r : DismissalGround) (p : DismissalPetition) (o : OfficeState)
    (reviewAt : Tick) : Guard := .all [r.links p o reviewAt,
  match r.kind with
  | .grossDutyBreach duty established => .all [
      .check "Der bezeichnete grobe Verstoß betraf eine konkret benannte Amtspflicht" !duty.isEmpty,
      fact breachSource "Eine als grob eingeordnete Verletzung dieser Amtspflicht liegt vor" established]
  | .inability management established => .all [
      .check "Geschäftsführung, zu der der Vollstrecker unfähig ist, ist konkret bezeichnet" !management.isEmpty,
      fact inabilitySource "Unfähigkeit zur ordnungsmäßigen Führung der konkret zugewiesenen Geschäfte liegt vor" established]
  | .otherImportantGround reason sufficient => .all [
      .check "Der andere als wichtig geprüfte Grund ist konkret bezeichnet" !reason.isEmpty,
      fact dismissalSource "Der andere Grund trägt die Entlassung rechtlich" sufficient]
  | .noneAfterReview => .bottom
  | .unknown => gap dismissalSource "Ein wichtiger Grund für die Entlassung dieses Testamentsvollstreckers ist geprüft"
  | .disputed => fact dismissalSource "Ein wichtiger Grund für die Entlassung ist streitig" .disputed]

structure DismissalReview where
  petition : DismissalPetition
  ground : DismissalGround
  reviewAt : Tick
  officeHeldImmediatelyBeforeReview : Evidence := .unknown
  deriving Repr

def DismissalReview.mayDismiss (r : DismissalReview) (o : OfficeState) : Guard := .all [
  activeImmediatelyBefore o r.reviewAt r.officeHeldImmediatelyBeforeReview dismissalSource,
  r.petition.bound o r.reviewAt,
  r.ground.qualifies r.petition o r.reviewAt]

structure DismissalOrder where
  office : AppointmentRef
  proceeding : String
  court : String
  petition : String
  issued : Occurrence
  effective : Occurrence
  operativeOrderDismissesThisExecutor : Evidence := .unknown
  deriving Repr

def DismissalOrder.ends (d : DismissalOrder) (r : DismissalReview) (o : OfficeState) : Guard :=
  let src := dismissalSource
  let p := r.petition
  consistentEnd o (.all [r.mayDismiss o,o.context.courtIdentified d.court [src],
    .check "Beschluss und Wirkungsbeginn betreffen genau diesen Entlassungsantrag und diese Ernennung"
      (d.office == o.ref && d.proceeding == p.proceeding && d.petition == p.received.name &&
        !d.issued.name.isEmpty && !d.effective.name.isEmpty && d.issued.atTime == r.reviewAt &&
        d.issued.atTime ≤ d.effective.atTime),
    d.issued.observed o.atTime "Erlass des Entlassungsbeschlusses ist belegt" [src],
    d.effective.observed o.atTime "Der gesetzlich maßgebliche Wirkungsbeginn ist tatsächlich erreicht" [src],
    if d.issued.name == p.received.name && d.issued.established == .yes && p.received.established == .yes then
      fact src "Antrag und gerichtlicher Beschluss sind unter derselben Ereigniskennung belegt" .disputed
    else .top,
    if d.effective.name == p.received.name && d.effective.established == .yes && p.received.established == .yes then
      fact src "Antrag und Wirkung der gerichtlichen Entlassung sind unter derselben Ereigniskennung belegt" .disputed
    else .top,
    if d.issued.name == d.effective.name && d.issued.atTime != d.effective.atTime &&
        d.issued.established == .yes && d.effective.established == .yes then
      fact src "Derselbe konkrete Vorgang ist als Erlass und Wirksamwerden zu verschiedenen Zeiten belegt" .disputed
    else .top,
    fact src "Das Gericht hat diese Person durch genau diesen Beschluss rechtswirksam entlassen"
      d.operativeOrderDismissesThisExecutor]) src

def DismissalReview.findings (r : DismissalReview) (o : OfficeState)
    (decision : Option DismissalOrder := none) : List (Branch String) :=
  let groundSource := match r.ground.kind with
    | .grossDutyBreach _ _ => [breachSource]
    | .inability _ _ => [inabilitySource]
    | _ => []
  [emit "2227-probate-court-may-dismiss-this-executor-on-the-qualified-application" r.petition.proceeding
      "Auf den festgestellten Antrag und aus dem wichtigen Grund kann das Nachlassgericht den bezeichneten Testamentsvollstrecker entlassen."
      (dismissalSource :: groundSource) (r.mayDismiss o) r.reviewAt,
   emit "2227-effective-court-order-ended-this-executors-office" r.petition.proceeding
      "Das Amt ist durch den wirksamen Beschluss des Nachlassgerichts im bezeichneten Zeitpunkt beendet."
      [dismissalSource] (match decision with
       | some d => d.ends r o
       | none => gap dismissalSource "Eine tatsächlich wirksame gerichtliche Entlassungsentscheidung ist belegt")
      (decision.map (·.effective.atTime) |>.getD r.reviewAt)]

inductive DeclarationKind where
  | designationByThirdPartyUnder2198
  | appointmentByExecutorUnder2199
  | acceptanceUnder2202
  | refusalUnder2202
  | resignationUnder2226
  | differentDocument | unknown | disputed
  deriving Repr

def DeclarationKind.covered : DeclarationKind → Guard
  | .designationByThirdPartyUnder2198 | .appointmentByExecutorUnder2199 | .acceptanceUnder2202
  | .refusalUnder2202 | .resignationUnder2226 => .top
  | .differentDocument => .bottom
  | .unknown => gap inspectionSource "Schriftstück ist einer tatsächlich abgegebenen Erklärung aus dem gesetzlichen Katalog zugeordnet"
  | .disputed => fact inspectionSource "Zuordnung zum gesetzlichen Kreis der Erklärungen ist streitig" .disputed

structure FiledDeclaration where
  estate : OfficeKey
  document : String
  kind : DeclarationKind
  declarant : String
  court : String
  filing : Stamp
  legallySubmittedAsTheSpecifiedDeclaration : Evidence := .unknown
  deriving Repr

def FiledDeclaration.present (d : FiledDeclaration) (o : OfficeState) : Guard := .all [
  o.context.bound [inspectionSource],o.context.courtIdentified d.court [inspectionSource],
  .check "Erklärung, Aussteller und Aktenzeichen beziehen sich auf denselben Erbfall"
    (d.estate == o.context.key && !d.document.isEmpty && !d.declarant.isEmpty &&
      d.declarant != o.context.will.testator && o.atTime ≤ o.context.asOf),
  d.filing.guard "Die konkret bezeichnete Erklärung ist beim Nachlassgericht abgegeben" o.atTime,
  fact inspectionSource "Das bestimmbare Schriftstück wurde tatsächlich als bezeichnete Erklärung in diesem Verfahren abgegeben"
    d.legallySubmittedAsTheSpecifiedDeclaration]

structure InspectionInterest where
  estate : OfficeKey
  document : String
  applicant : String
  assessedAt : Tick
  legallyRelevantInterest : Evidence := .unknown
  crediblySubstantiated : Evidence := .unknown
  deriving Repr

structure InspectionReview where
  declaration : FiledDeclaration
  interest : InspectionInterest
  deriving Repr

def InspectionReview.standing (r : InspectionReview) (o : OfficeState) : Guard :=
  let a := r.interest
  let d := r.declaration
  .all [
    .check "Auskunftsfrage betrifft diese konkrete Erklärung und die bezeichnete antragstellende Person"
      (a.estate == o.context.key && a.document == d.document && !a.applicant.isEmpty &&
        a.applicant != o.context.will.testator && a.assessedAt == o.atTime),
    fact inspectionSource "Der bezeichnete Antragsteller hat ein rechtliches Interesse an der Einsicht in diese Erklärung"
      a.legallyRelevantInterest,
    fact inspectionSource "Das konkrete rechtliche Interesse ist glaubhaft gemacht" a.crediblySubstantiated]

def InspectionReview.mustPermit (r : InspectionReview) (o : OfficeState) : Guard := .all [
  r.declaration.present o,r.declaration.kind.covered,r.standing o]

structure PermissionEvent where
  estate : OfficeKey
  document : String
  applicant : String
  authorizingCourt : String
  granted : Occurrence
  actuallyPermitsInspectionOfThisDeclaration : Evidence := .unknown
  deriving Repr

def PermissionEvent.verified (p : PermissionEvent) (r : InspectionReview) (o : OfficeState) : Guard :=
  let d := r.declaration
  .all [d.present o,o.context.courtIdentified p.authorizingCourt [inspectionSource],
    if p.applicant.isEmpty then gap inspectionSource "Empfänger der tatsächlich gestatteten Einsicht ist konkret bezeichnet"
    else .check "Die für die tatsächliche Gestattung bezeichnete Person ist vom verstorbenen Erblasser verschieden"
      (p.applicant != o.context.will.testator),
    .check "Gestattung betrifft genau die Erklärung, die antragstellende Person und die Akte"
      (p.estate == d.estate && p.document == d.document && p.applicant == r.interest.applicant &&
        !p.granted.name.isEmpty && d.filing.time ≤ p.granted.atTime),
    p.granted.observed o.atTime "Eine konkrete Gestattung der Einsicht liegt vor" [inspectionSource],
    fact inspectionSource "Der Gerichtsvorgang gestattet die Einsicht der bezeichneten Person in diese Erklärung"
      p.actuallyPermitsInspectionOfThisDeclaration]

def InspectionReview.findings (r : InspectionReview) (o : OfficeState)
    (permission : Option PermissionEvent := none) : List (Branch String) := [
  emit "2228-probate-court-must-allow-inspection-of-the-identified-declaration" r.declaration.document
    "Das Nachlassgericht hat der bezeichneten Person aufgrund des glaubhaft gemachten rechtlichen Interesses die Einsicht in die Erklärung zu gestatten."
    [inspectionSource] (r.mustPermit o) o.atTime,
  emit "2228-the-specific-inspection-has-in-fact-been-permitted" r.declaration.document
    "Das Nachlassgericht hat der bezeichneten Person Einsicht in diese Erklärung tatsächlich gestattet."
    [inspectionSource] (match permission with
     | some p => p.verified r o
     | none => gap inspectionSource "Tatsächliche Gestattung der genau bezeichneten Einsicht ist festgestellt")
    (permission.map (·.granted.atTime) |>.getD o.atTime)]

namespace Examples

open TestamentaryExecutorLitigation.Examples (office)

private def former := {office with stillHoldsThisOfficeAtTime := .no}
private def petition : DismissalPetition := ⟨office.ref,"Entlassungsakte P5",office.context.probateCourt,"Erbin Marit Wolke",
  ⟨"Entlassungsantrag A7",705,.yes⟩,.yes,.yes⟩
private def major : DismissalReview := ⟨petition,⟨office.ref,petition.proceeding,810,
  .grossDutyBreach "Belegte grobe Verletzung der Sicherungspflicht aus der Nachlassverwaltung" .yes⟩,810,.yes⟩
private def incapable : DismissalReview := {major with ground.kind := .inability "Sicherung und Verwaltung der Rentenforderungen" .yes}
private def atypical : DismissalReview := {major with ground.kind := .otherImportantGround "Konkret festgestellter schwerwiegender Interessenkonflikt" .yes}
private def order : DismissalOrder := ⟨office.ref,petition.proceeding,petition.court,petition.received.name,
  ⟨"Entlassungsbeschluss B3 erlassen",810,.yes⟩,⟨"Wirksamkeit des Entlassungsbeschlusses B3",860,.yes⟩,.yes⟩

private def doc (k : DeclarationKind := .resignationUnder2226) : FiledDeclaration :=
  ⟨office.context.key,"Kündigungserklärung K17",k,office.ref.person,office.context.probateCourt,⟨730,740,.yes,.yes⟩,.yes⟩
private def evidence : InspectionInterest := ⟨office.context.key,(doc).document,"Frieda Schmeer",office.atTime,.yes,.yes⟩
private def inspection : InspectionReview := ⟨doc,evidence⟩
private def granted : PermissionEvent := ⟨office.context.key,(doc).document,evidence.applicant,office.context.probateCourt,
  ⟨"Gestattung G61",880,.yes⟩,.yes⟩

private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 18500
set_option maxHeartbeats 44000000

theorem a_participants_request_and_an_important_ground_only_enable_dismissal :
    (major.mayDismiss office).established && (incapable.mayDismiss office).established &&
    (atypical.mayDismiss office).established &&
    ({major with petition.participatingInThisProceeding := .no}.mayDismiss office).established false &&
    ({incapable with ground.kind := .inability "Verwaltung der Rentenforderungen" .no}.mayDismiss office).established false &&
    ({major with ground.kind := .noneAfterReview}.mayDismiss office).established false &&
    openGuard ({major with ground.kind := .unknown}.mayDismiss office) &&
    ((major.findings office).any (fun x => x.id == "2227-effective-court-order-ended-this-executors-office" && x.supported)) == false := by decide

theorem only_the_mapped_effective_order_ends_this_office :
    (order.ends major former).established &&
    ({order with petition := "Zweiter Fremdantrag"}.ends major former).established false &&
    ({order with effective.atTime := 981}.ends major former).established false &&
    ({order with effective.name := order.issued.name}.ends major former).gaps.any (·.evidence == Evidence.disputed) &&
    ({order with effective.name := petition.received.name}.ends major former).gaps.any (·.evidence == Evidence.disputed) &&
    openGuard ({order with effective.name := petition.received.name}.ends major former) &&
    openGuard ({order with operativeOrderDismissesThisExecutor := .unknown}.ends major former) &&
    (order.ends major office).gaps.any (·.evidence == .disputed) := by decide

theorem inspection_requires_a_catalogued_filed_declaration_and_supported_legal_interest :
    ([DeclarationKind.designationByThirdPartyUnder2198,.appointmentByExecutorUnder2199,.acceptanceUnder2202,
      .refusalUnder2202,.resignationUnder2226].all fun k =>
        ({inspection with declaration := doc k}.mustPermit former).established) &&
    ({inspection with interest.crediblySubstantiated := .no}.mustPermit former).established false &&
    ({inspection with interest.legallyRelevantInterest := .no}.mustPermit former).established false &&
    ({inspection with declaration.kind := .differentDocument}.mustPermit former).established false &&
    ({inspection with declaration.filing.access := .no}.mustPermit former).established false &&
    openGuard ({inspection with interest.crediblySubstantiated := .unknown}.mustPermit former) := by decide

theorem actual_permission_is_specific_and_separate_from_entitlement :
    (inspection.mustPermit former).established && (granted.verified inspection former).established &&
    (granted.verified {inspection with interest.legallyRelevantInterest := .no} former).established &&
    openGuard ({granted with applicant := ""}.verified {inspection with interest.applicant := ""} former) &&
    ({granted with applicant := "Unbeteiligte andere Person"}.verified inspection former).established false &&
    ((inspection.findings former).any (fun x => x.id == "2228-the-specific-inspection-has-in-fact-been-permitted" && x.supported)) == false := by decide

private def row (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"TCS-" ++ id,description,findings,some office.atTime,[],
    ["Die Entscheidung über das Amt, ihre Wirkung und ein gesonderter Anspruch auf Einsicht werden getrennt geprüft."]⟩

def cases : List PackageCase := [
  row "GROSS-BREACH" "Der Beteiligte beantragt Entlassung wegen einer belegten groben Amtspflichtverletzung. Die gerichtliche Entscheidung ist offen."
    (major.findings office),
  row "INABILITY" "Im konkret übertragenen Geschäftsbereich liegt Unfähigkeit zur ordnungsmäßigen Geschäftsführung vor."
    (incapable.findings office),
  row "NO-INABILITY" "Für den konkret übertragenen Geschäftsbereich liegt die geltend gemachte Unfähigkeit ausdrücklich nicht vor."
    ({incapable with ground.kind := .inability "Sicherung und Verwaltung der Rentenforderungen" .no}.findings office),
  row "OTHER-GROUND" "Ein anderer benannter Grund ist rechtlich als wichtig eingeordnet."
    (atypical.findings office),
  row "NO-VALID-PARTICIPANT" "Der Antrag stammt nach vollständig geprüftem Befund von einer Person, die im Verfahren nicht beteiligt ist."
    ({major with petition.participatingInThisProceeding := .no}.findings office),
  row "NO-IMPORTANT-GROUND" "Für den Antrag ist nach Prüfung kein wichtiger Grund belegt."
    ({major with ground.kind := .noneAfterReview}.findings office),
  row "ORDER" "Der entsprechend dem Antrag erlassene Beschluss des zuständigen Nachlassgerichts ist wirksam geworden."
    (major.findings former (some order)),
  row "ORDER-NOT-YET" "Der Erlass ist belegt. Der rechtliche Wirkungsbeginn liegt erst nach der Bewertung."
    (major.findings office (some {order with effective.atTime := 981})),
  row "DISPUTED-ORDER-EFFECT" "Für den Antrag und das Wirksamwerden der gerichtlichen Entlassung ist dieselbe Ereigniskennung angegeben."
    (major.findings former (some {order with effective.name := petition.received.name})),
  row "INSPECTION" "Die Antragstellerin hat ihr rechtliches Interesse an der beim Nachlassgericht abgegebenen Kündigungserklärung glaubhaft gemacht."
    (inspection.findings former),
  row "INSPECTION-GRANTED" "Die Einsicht in die konkret bezeichnete Erklärung wurde dieser Person tatsächlich gestattet."
    (inspection.findings former (some granted)),
  row "UNIDENTIFIED-RECIPIENT" "Bei der protokollierten Gestattung der Einsicht fehlt die Bezeichnung des Empfängers."
    ({inspection with interest.applicant := ""}.findings former (some {granted with applicant := ""})),
  row "OTHER-FILE" "Die bezeichnete Unterlage fällt außerhalb des gesetzlichen Katalogs."
    ({inspection with declaration.kind := .differentDocument}.findings former),
  row "NO-CREDIBLE-INTEREST" "Die Antragstellerin hat ein rechtliches Interesse, konnte es im Verfahren jedoch nicht glaubhaft machen."
    ({inspection with interest.crediblySubstantiated := .no}.findings former),
  row "DRAFT" "Im Vorgang ist nur ein Entwurf vorhanden. Die Erklärung wurde nicht beim Nachlassgericht abgegeben."
    ({inspection with declaration.filing.access := .no}.findings former)]

end Examples

def package : Package :=
  ⟨"testamentary-executor-court-supervision","Entlassung und Einsicht nach §§ 2227–2228 BGB",Examples.cases⟩

end GermanLegalLean.BGB.TestamentaryExecutorCourtSupervision
