import GermanLegalLean.Statutes.BGB.TreatmentDocumentation

namespace GermanLegalLean.BGB.TreatmentRecordAccess

open TreatmentContracts
open TreatmentDocumentation (FileKey)
open KinshipAndParentage (Event)

abbrev inspectSource := "bgb.630g.1.1.prompt-access-to-complete-record-on-request"
abbrev locationSource := "bgb.630g.1.2.corresponding-presentation-rules"
abbrev copiesSource := "bgb.630g.1.3.copies-including-electronic-copies"
abbrev firstCopySource := "bgb.630g.1.4.first-copy-free"
abbrev restrictionsSource := "bgb.630g.2.1.material-therapeutic-or-third-party-bar"
abbrev reasonsSource := "bgb.630g.2.2.refusal-to-be-reasoned"
abbrev heirsSource := "bgb.630g.3.1.heirs-property-interests-and-costs"
abbrev relativesSource := "bgb.630g.3.2.closest-relatives-nonproperty-interests"
abbrev willSource := "bgb.630g.3.3.patients-express-or-presumed-will"
abbrev preservePrivacySource := "bgb.630g.4.1.data-protection-rights-preserved"
abbrev freePrivacySource := "bgb.630g.4.2.free-data-protection-right-precludes-inspection-charge"
abbrev restrictPrivacySource := "bgb.630g.4.3.access-bar-applies-to-data-rights-between-provider-and-patient"

inductive Portion where
  | entire | section (id : String)
  deriving BEq, Repr

def Portion.identified : Portion → Bool
  | .entire => true
  | .section id => !id.isEmpty

def Portion.includes (held wanted : Portion) : Bool :=
  match held,wanted with
  | .entire,_ => true
  | .section a,.section b => a == b
  | _,_ => false

def Portion.overlaps (a b : Portion) : Bool := a.includes b || b.includes a

inductive RequestKind where
  | inspect | copy | electronicCopy
  deriving BEq, Repr

def RequestKind.copies (k : RequestKind) : Bool := k != .inspect

structure RequestKey where
  file : FileKey
  id : String
  requester : String
  kind : RequestKind
  portion : Portion
  deriving BEq, Repr

def RequestKey.inCase (k : RequestKey) (c : TreatmentContract) (src : String) : Guard := .all [
  k.file.inCase c src,
  .check "Antrag, ersuchende Person und Umfang sind eindeutig bezeichnet"
    (!k.id.isEmpty && !k.requester.isEmpty && k.portion.identified)]

structure Postmortem where
  request : RequestKey
  deceasedPatient : String
  death : Event
  expressWillOpposesThisAccess : Evidence := .unknown
  presumedWillOpposesThisAccess : Evidence := .unknown
  deriving Repr

def Postmortem.scope (p : Postmortem) (k : RequestKey) (cutoff : Tick) (c : TreatmentContract) (src : String) : Guard :=
  .all [
    .check "Sterbefall betrifft genau den Patienten, die Akte und das nachträgliche Verlangen"
      (p.request == k && p.deceasedPatient == c.ref.patient && k.requester != p.deceasedPatient),
    p.death.byCutoff src "Tod des Patienten ist im Zeitpunkt des Verlangens belegt" cutoff,
    before src "Verlangen des Hinterbliebenen folgt dem Tod des Patienten" p.death.time (some cutoff)]

def Postmortem.willBars (p : Postmortem) : Guard :=
  .any [fact willSource "Ausdrücklicher Wille des Patienten steht diesem Zugang entgegen" p.expressWillOpposesThisAccess,
    fact willSource "Mutmaßlicher Wille des Patienten steht diesem Zugang entgegen" p.presumedWillOpposesThisAccess]

inductive Claimant where
  | patient (sameLivingPatientAtRequest : Evidence)
  | heir (postmortem : Postmortem) (successionEstablished : Evidence) (propertyInterests : Evidence)
  | closestRelative (postmortem : Postmortem) (relationshipEstablished : Evidence) (nonpropertyInterests : Evidence)
  | other | unknown | disputed
  deriving Repr

structure Request where
  key : RequestKey
  received : TreatmentEvent
  claimant : Claimant
  specificallyAsksForThisAccess : Evidence := .unknown
  deriving Repr

def Request.made (r : Request) (c : TreatmentContract) (src : String) : Guard := .all [
  r.key.inCase c src,
  r.received.by c.ref src "Verlangen ist beim Behandelnden eingegangen"
    (r.key.file.id ++ " · " ++ r.key.id) r.key.requester c.ref.provider c.asOf,
  fact src "Verlangen ist auf genau diese Zugangsart und diesen Umfang gerichtet" r.specificallyAsksForThisAccess]

def Request.patientRole (r : Request) (c : TreatmentContract) (src : String) : Guard :=
  match r.claimant with
  | .patient established => .all [
    .check "Der Patient verlangt Zugang zu seiner eigenen Behandlungsakte" (r.key.requester == c.ref.patient),
    fact src "Der Patient hat das Verlangen zu seinen Lebzeiten selbst wirksam gestellt" established]
  | .unknown => gap src "Die Rolle des ersuchenden Patienten ist geklärt"
  | .disputed => fact src "Die Rolle des Ersuchenden ist streitig" .disputed
  | _ => .bottom

def Request.postmortemRole (r : Request) (c : TreatmentContract) : Guard :=
  let scope p src :=
    match r.received.event.time with
    | some t => .all [p.scope r.key t c src,.deny p.willBars]
    | none => gap src "Sterbefall und Zugang des nachträglichen Verlangens sind zeitlich zugeordnet"
  match r.claimant with
  | .heir p succeeded interest => .all [scope p heirsSource,
    fact heirsSource "Die ersuchende Person ist Erbe dieses Patienten" succeeded,
    fact heirsSource "Der konkret begehrte Umfang dient einem vermögensrechtlichen Interesse dieses Erben" interest]
  | .closestRelative p relationship interest => .all [scope p relativesSource,
    fact relativesSource "Die ersuchende Person gehört zum Kreis der nächsten Angehörigen dieses Patienten" relationship,
    fact relativesSource "Der konkret begehrte Umfang dient einem geltend gemachten immateriellen Interesse" interest]
  | .unknown => gap heirsSource "Nach dem Tod berechtigte ersuchende Person ist festgestellt"
  | .disputed => fact heirsSource "Rolle der nach dem Tod ersuchenden Person ist streitig" .disputed
  | _ => .bottom

def Request.willBlocks (r : Request) (c : TreatmentContract) : Guard :=
  let check p := match r.received.event.time with
    | some t => .all [r.made c willSource,p.scope r.key t c willSource,p.willBars]
    | none => gap willSource "Sterbefall und Zugang des Verlangens sind bestimmt"
  match r.claimant with
  | .heir p .. | .closestRelative p .. => check p
  | .unknown | .disputed => gap willSource "Das Verlangen ist als postmortales Verlangen eingeordnet"
  | _ => .bottom

structure Restriction where
  forRequest : RequestKey
  portion : Portion
  substantialTherapeuticGrounds : Evidence := .unknown
  substantialRightsOfOthers : Evidence := .unknown
  deriving Repr

def Restriction.blocks (b : Restriction) (r : Request) : Guard := .all [
  .check "Erheblicher Grund ist genau diesem Zugang und einem betroffenen Aktenteil zugeordnet"
    (b.forRequest == r.key && b.portion.identified && b.portion.overlaps r.key.portion),
  .any [fact restrictionsSource "Erhebliche therapeutische Gründe stehen diesem Umfang entgegen" b.substantialTherapeuticGrounds,
    fact restrictionsSource "Sonstige erhebliche Rechte Dritter stehen diesem Umfang entgegen" b.substantialRightsOfOthers]]

structure RestrictionReview where
  request : RequestKey
  entries : List Restriction := []
  assessedThroughoutRequestedPortion : Evidence := .unknown
  deriving Repr

def RestrictionReview.hasBarrier (b : RestrictionReview) (r : Request) : Guard :=
  if b.request != r.key then gap restrictionsSource "Einsichtsgründe sind genau für dieses Verlangen geprüft"
  else .any (b.entries.map (·.blocks r) ++
    [match b.assessedThroughoutRequestedPortion with
     | .yes => .bottom
     | .disputed => fact restrictionsSource "Vollständigkeit der Prüfung von Ausschlussgründen ist streitig" .disputed
     | _ => gap restrictionsSource "Weitere erhebliche Ausschlussgründe im begehrten Umfang sind geprüft"])

structure AccessReview where
  request : Request
  limits : RestrictionReview
  deriving Repr

def AccessReview.right (a : AccessReview) (c : TreatmentContract) : Guard :=
  let r := a.request
  let src := if r.key.kind.copies then copiesSource else inspectSource
  .all [r.made c src,
    .any [r.patientRole c src,r.postmortemRole c],
    .deny (a.limits.hasBarrier r)]

structure AccessDelivery where
  request : RequestKey
  event : TreatmentEvent
  actuallyProvidesRequestedPortionAndForm : Evidence := .unknown
  withoutCulpableDelay : Evidence := .unknown
  deriving Repr

def AccessDelivery.fulfilled (d : AccessDelivery) (a : AccessReview) (c : TreatmentContract) : Guard :=
  let r := a.request
  let src := if r.key.kind.copies then copiesSource else inspectSource
  .all [a.right c,
    .check "Erfüllung ist genau dem bezeichneten Verlangen zugeordnet" (d.request == r.key),
    d.event.by c.ref src "Einsicht oder Abschrift wird der ersuchenden Person gewährt"
      (r.key.file.id ++ " · " ++ r.key.id) c.ref.provider r.key.requester c.asOf,
    (match r.received.event.time,d.event.event.time with
     | some received,some delivered => .check "Zugang wurde beim oder nach dem Verlangen gewährt" (received ≤ delivered)
     | _,_ => gap src "Zugang von Verlangen und Erfüllung sind zeitlich zugeordnet"),
    fact src "Gewährter Zugang erfasst die beantragte Art und den vollständigen beantragten Umfang"
      d.actuallyProvidesRequestedPortionAndForm,
    if r.key.kind.copies then .top
    else fact inspectSource "Einsicht wurde ohne schuldhaftes Zögern gewährt" d.withoutCulpableDelay]

structure Refusal where
  request : RequestKey
  actualRefusal : TreatmentEvent
  reason : Option TreatmentEvent := none
  reasonsCoverThisDenial : Evidence := .unknown
  deriving Repr

def Refusal.mustGiveReasons (f : Refusal) (a : AccessReview) (c : TreatmentContract) : Guard := .all [
  a.request.made c reasonsSource,
  .check "Ablehnung betrifft das konkrete Einsichtsverlangen" (f.request == a.request.key && f.request.kind == .inspect),
  f.actualRefusal.by c.ref reasonsSource "Behandelnder hat das Einsichtsverlangen abgelehnt"
    (f.request.file.id ++ " · " ++ f.request.id) c.ref.provider f.request.requester c.asOf,
  (match a.request.received.event.time,f.actualRefusal.event.time with
   | some received,some refused => .check "Ablehnung liegt beim oder nach dem Verlangen" (received ≤ refused)
   | _,_ => gap reasonsSource "Verlangen und Ablehnung sind zeitlich zugeordnet")]

def Refusal.reasonsGiven (f : Refusal) (a : AccessReview) (c : TreatmentContract) : Guard := .all [
  f.mustGiveReasons a c,
  match f.reason with
  | some record => .all [
    record.by c.ref reasonsSource "Begründung der Ablehnung wurde der ersuchenden Person mitgeteilt"
      (f.request.file.id ++ " · " ++ f.request.id) c.ref.provider f.request.requester c.asOf,
    (match f.actualRefusal.event.time,record.event.time with
     | some refused,some explained => .check "Begründung ist mit der konkreten Ablehnung oder danach mitgeteilt" (refused ≤ explained)
     | _,_ => gap reasonsSource "Ablehnung und Mitteilung ihrer Gründe sind zeitlich zugeordnet"),
    fact reasonsSource "Begründung betrifft genau diese Ablehnung im bezeichneten Umfang" f.reasonsCoverThisDenial]
  | none => gap reasonsSource "Eine mitgeteilte Begründung ist belegt"]

structure Presentation where
  request : RequestKey
  recordLocation : String
  requestedLocation : String
  importantGroundForOtherLocation : Evidence := .unknown
  riskAndCostsLegallyAllocatedUnder811 : Evidence := .unknown
  advanceAndSecurityLawfullyDemandable : Evidence := .unknown
  deriving Repr

def Presentation.place (p : Presentation) (a : AccessReview) (c : TreatmentContract) : Guard := .all [
  a.right c,
  .check "Ortsfrage betrifft die konkrete Einsicht und zwei bezeichnete Ortsangaben"
    (p.request == a.request.key && p.request.kind == .inspect &&
      !p.recordLocation.isEmpty && !p.requestedLocation.isEmpty),
  .any [.check "Vorlageort ist der Ort der Akte" (p.recordLocation == p.requestedLocation),
    fact locationSource "Ein wichtiger Grund rechtfertigt den verlangten anderen Ort"
      p.importantGroundForOtherLocation]]

structure PreviousCopy where
  file : FileKey
  recipient : String
  covered : Portion
  delivery : TreatmentEvent
  legallyCountsAsCopy : Evidence := .unknown
  deriving Repr

def PreviousCopy.counts (p : PreviousCopy) (r : Request) (c : TreatmentContract) : Guard := .all [
  .check "Frühere Abschrift gehört zur gleichen Akte, zum Empfänger und zum gefragten Umfang"
    (p.file == r.key.file && p.recipient == r.key.requester && p.covered.identified && p.covered.includes r.key.portion),
  p.delivery.by c.ref firstCopySource "Frühere Bereitstellung derselben Abschrift ist belegt"
    p.file.id c.ref.provider p.recipient c.asOf,
  before firstCopySource "Bereitstellung lag vor dem neuen Abschriftenverlangen"
    p.delivery.event.time r.received.event.time,
  fact firstCopySource "Frühere Bereitstellung erfüllt den Begriff derselben Abschrift" p.legallyCountsAsCopy]

structure CopyHistory where
  request : RequestKey
  previous : List PreviousCopy := []
  historyReviewed : Evidence := .unknown
  deriving Repr

def CopyHistory.freeFirst (h : CopyHistory) (a : AccessReview) (c : TreatmentContract) : Guard :=
  let r := a.request
  .all [a.right c,r.patientRole c firstCopySource,
    .check "Erstabschriftprüfung ist dem konkreten Abschriftenverlangen zugeordnet" (h.request == r.key && r.key.kind.copies),
    .deny (.any (h.previous.map (·.counts r c) ++
      [match h.historyReviewed with
       | .yes => .bottom
       | .disputed => fact firstCopySource "Bisherige Abschriften sind widersprüchlich erfasst" .disputed
       | _ => gap firstCopySource "Vollständige Prüfung früherer Abschriften für denselben Empfänger und Umfang"]))]

def AccessReview.reimbursementAfterDeath (a : AccessReview) (c : TreatmentContract)
    (actuallyIncurredCents : Option Nat) : Guard :=
  let source := match a.request.claimant with | .closestRelative .. => relativesSource | _ => heirsSource
  .all [a.right c,a.request.postmortemRole c,
    match actuallyIncurredCents with
    | some cents => .check s!"Für den postmortalen Zugang sind nachweislich {cents} Cent entstanden" (0 < cents)
    | none => gap source "Für dieses Verlangen entstandene Kosten sind konkret festgestellt"]

inductive PrivacyInterest where
  | access | notice | otherRight
  deriving BEq, Repr

structure PrivacyReview where
  request : RequestKey
  claimant : String
  partyResponsible : String
  interest : PrivacyInterest
  independentRightUnderDataLaw : Evidence := .unknown
  dataLawRequiresFreeAccessOrNotice : Evidence := .unknown
  nationalRestrictionEffectiveInThisRelationship : Evidence := .unknown
  deriving Repr

def PrivacyReview.scope (p : PrivacyReview) (a : AccessReview) (c : TreatmentContract) (src : String) : Guard := .all [
  a.request.key.inCase c src,
  .check "Datenschutzbefund betrifft dieselbe Akte im bezeichneten Umfang zwischen genau diesem Patienten und Behandelnden"
    (p.request == a.request.key && p.claimant == c.ref.patient && p.claimant == a.request.key.requester &&
      p.partyResponsible == c.ref.provider),
  fact src "Der im Datenschutzrecht geprüfte Anspruch oder die Informationspflicht ist für diesen Gegenstand belegt"
    p.independentRightUnderDataLaw]

def PrivacyReview.barred (p : PrivacyReview) (a : AccessReview) (c : TreatmentContract) : Guard := .all [
  p.scope a c restrictPrivacySource,
  .check "Es geht um einen datenschutzrechtlichen Auskunftsanspruch oder eine Informationspflicht"
    (p.interest != .otherRight),
  a.limits.hasBarrier a.request,
  fact restrictPrivacySource "Die in Absatz 4 Satz 3 angeordnete Beschränkung gilt in diesem Einzelfall auch datenschutzrechtlich"
    p.nationalRestrictionEffectiveInThisRelationship]

def PrivacyReview.preserved (p : PrivacyReview) (a : AccessReview) (c : TreatmentContract) : Guard := .all [
  p.scope a c preservePrivacySource, .deny (p.barred a c)]

def PrivacyReview.barsInspectionFee (p : PrivacyReview) (a : AccessReview) (c : TreatmentContract) : Guard := .all [
  p.preserved a c,
  a.request.made c freePrivacySource,
  .check "Geprüft wird ein Entgelt für die Einsichtnahme nach Absatz 1" (a.request.key.kind == .inspect),
  .check "Datenschutzrechtlich unentgeltliche Leistung ist Auskunft oder Information" (p.interest != .otherRight),
  fact freePrivacySource "Dieser datenschutzrechtliche Anspruch oder diese Informationspflicht ist unentgeltlich zu erfüllen"
    p.dataLawRequiresFreeAccessOrNotice]

def Presentation.requesterBearsCosts (p : Presentation) (a : AccessReview) (data : PrivacyReview) (c : TreatmentContract) :
    Guard := .all [p.place a c,.deny (data.barsInspectionFee a c),
  fact locationSource "Kosten und Gefahr der konkreten Vorlage sind entsprechend § 811 Absatz 2 rechtlich zugeordnet"
    p.riskAndCostsLegallyAllocatedUnder811]

def Presentation.advanceMayBeDemanded (p : Presentation) (a : AccessReview) (data : PrivacyReview) (c : TreatmentContract) :
    Guard := .all [p.requesterBearsCosts a data c,
  fact locationSource "Vorschuss und Sicherheit sind für diese Vorlage rechtlich verlangbar"
    p.advanceAndSecurityLawfullyDemandable]

namespace Examples

open TreatmentContracts.Examples (contract ref)

def file : FileKey := ⟨ref,"Akte L-1"⟩
def key : RequestKey := ⟨file,"R-21",ref.patient,.inspect,.entire⟩
def request : Request := ⟨key,⟨ref,"E-21",file.id ++ " · " ++ key.id,ref.patient,ref.provider,.known 12⟩,.patient .yes,.yes⟩
def access : AccessReview := ⟨request,⟨key,[],.yes⟩⟩
def keyCopy : RequestKey := {key with kind := .electronicCopy}
def first : AccessReview := ⟨{request with key := keyCopy},⟨keyCopy,[],.yes⟩⟩
def history : CopyHistory := ⟨keyCopy,[],.yes⟩
def prior : PreviousCopy := ⟨file,ref.patient,.entire,
  ⟨ref,"K-11",file.id,ref.provider,ref.patient,.known 8⟩,.yes⟩
def sent : AccessDelivery := ⟨key,⟨ref,"E-25",file.id ++ " · " ++ key.id,ref.provider,ref.patient,.known 13⟩,.yes,.yes⟩
def limited : AccessReview := {access with limits.entries := [⟨key,.section "Hinweis über Dritte",.no,.yes⟩]}
def refused : Refusal := ⟨key,⟨ref,"A-22",file.id ++ " · " ++ key.id,ref.provider,ref.patient,.known 13⟩,
  some ⟨ref,"G-23",file.id ++ " · " ++ key.id,ref.provider,ref.patient,.known 13⟩,.yes⟩
def location : Presentation := ⟨key,"Ort Akte","Ort Akte",.no,.yes,.yes⟩
def privacy : PrivacyReview := ⟨key,ref.patient,ref.provider,.access,.yes,.yes,.yes⟩
def heirKey : RequestKey := {keyCopy with requester := "Sena"}
def post : Postmortem := ⟨heirKey,ref.patient,.known 8,.no,.no⟩
def heirs : AccessReview := ⟨⟨heirKey,{request.received with actor := heirKey.requester},.heir post .yes .yes,.yes⟩,
  ⟨heirKey,[],.yes⟩⟩
def relatives : AccessReview := {heirs with request.claimant := .closestRelative post .yes .yes}
def blockedByPatient : AccessReview := {heirs with request.claimant := .heir {post with presumedWillOpposesThisAccess := .yes} .yes .yes}

theorem inspection_copy_and_unreasonable_delay_are_separate :
    (access.right contract).established = true ∧ (sent.fulfilled access contract).established = true ∧
      (({sent with withoutCulpableDelay := .no}).fulfilled access contract).established false = true ∧
      (first.right contract).established = true ∧
      (({access with request.specificallyAsksForThisAccess := .no}).right contract).established false = true := by decide

theorem first_copy_depends_on_the_same_scope_and_does_not_erase_heirs_costs :
    (history.freeFirst first contract).established = true ∧
      (({history with previous := [prior]}).freeFirst first contract).established false = true ∧
      (({history with previous := [{prior with covered := .section "Nur Diagnose"}]}).freeFirst first contract).established = true ∧
      (heirs.reimbursementAfterDeath contract (some 1850)).established = true ∧
      (relatives.reimbursementAfterDeath contract (some 1850)).established = true ∧
      (blockedByPatient.request.willBlocks contract).established = true ∧
      (blockedByPatient.right contract).established false = true := by decide

theorem serious_obstacles_apply_to_the_affected_portion_and_refusal_requires_reasons :
    (limited.right contract).established false = true ∧ (refused.mustGiveReasons limited contract).established = true ∧
      (refused.reasonsGiven limited contract).established = true ∧
      (({refused with reasonsCoverThisDenial := .no}).reasonsGiven limited contract).established false = true ∧
      (({refused with reason := refused.reason.map (fun (sent : TreatmentEvent) => {sent with event := .known 10})}).reasonsGiven
        limited contract).established false = true ∧
      let localKey := {key with portion := .section "Diagnosen"}
      let localAccess : AccessReview := ⟨{request with key := localKey},
        ⟨localKey,[⟨localKey,.section "Hinweis über Dritte",.no,.yes⟩],.yes⟩⟩
      (localAccess.right contract).established = true := by decide

theorem presentation_location_and_data_law_are_distinct_connected_questions :
    (location.place access contract).established = true ∧
      (({location with requestedLocation := "Anderer Ort"}).place access contract).established false = true ∧
      (privacy.preserved access contract).established = true ∧
      (privacy.barsInspectionFee access contract).established = true ∧
      (location.requesterBearsCosts access privacy contract).established false = true ∧
      (privacy.barred limited contract).established = true ∧
      (privacy.preserved limited contract).established false = true ∧
      (({privacy with interest := .otherRight}).preserved limited contract).established = true ∧
      (({privacy with nationalRestrictionEffectiveInThisRelationship := .unknown}).preserved limited
        contract).established false = false := by decide

def absentRequest (a : AccessReview) : AccessReview := {a with request.received.event := {occurred := .no}}

theorem information_can_be_owed_without_an_actual_civil_inspection_request :
    let notice := {privacy with interest := .notice}
    (notice.preserved (absentRequest access) contract).established = true ∧
      (notice.barsInspectionFee (absentRequest access) contract).established false = true ∧
      (notice.barred (absentRequest limited) contract).established = true ∧
      (notice.preserved (absentRequest limited) contract).established false = true := by decide

private def patientCase (id description : String) (a : AccessReview) (h : CopyHistory) : PackageCase :=
  caseFor id description contract [
    finding ref "patient-access-right" [if a.request.key.kind.copies then copiesSource else inspectSource]
      "Der konkret beantragte Zugang zur Behandlungsakte steht zu" (a.right contract),
    finding ref "patient-first-copy-free" [firstCopySource] "Die erste Abschrift ist unentgeltlich bereitzustellen"
      (h.freeFirst a contract),
    finding ref "patient-inspection-bar" [restrictionsSource] "Erhebliche Gründe begrenzen Zugang im betroffenen Umfang"
      (a.limits.hasBarrier a.request)]

private def postmortemCase (id description : String) (a : AccessReview) (source : String) : PackageCase :=
  caseFor id description contract [
    finding ref "postmortem-access-right" [source] "Der begehrte Zugang nach Tod des Patienten steht im geprüften Umfang zu"
      (a.right contract),
    finding ref "postmortem-reimburse" [source] "Für den postmortalen Zugang tatsächlich entstandene Kosten sind zu erstatten"
      (a.reimbursementAfterDeath contract (some 1850)),
    finding ref "postmortem-patient-will-bars" [willSource] "Der Patientenwille schließt diesen Zugang nach dem Tod aus"
      (a.request.willBlocks contract)]

private def privacyCase (id description : String) (a : AccessReview) (p : PrivacyReview) : PackageCase :=
  caseFor id description contract [
    finding ref "privacy-right-preserved" [preservePrivacySource] "Der eigene datenschutzrechtliche Anspruch bleibt gewahrt"
      (p.preserved a contract),
    finding ref "privacy-free-inspection" [freePrivacySource] "Datenschutzrechtliche Unentgeltlichkeit steht dem Einsichtsentgelt entgegen"
      (p.barsInspectionFee a contract),
    finding ref "privacy-access-bar" [restrictPrivacySource] "Ausschluss erfasst auch den geprüften datenschutzrechtlichen Zugang"
      (p.barred a contract)]

def cases : List PackageCase := [
  caseFor "TG-EINSICHT" "Vollständige Behandlungsakte wird dem Patienten ohne schuldhaftes Zögern gezeigt" contract [
    finding ref "full-inspection-realized" [inspectSource] "Unverzügliche vollständige Einsicht gewährt"
      (sent.fulfilled access contract),
    finding ref "presentation-place" [locationSource] "Einsicht am Ort der Akte ist zulässig"
      (location.place access contract)],
  patientCase "TG-ERSTABSCHRIFT" "Erste elektronische Abschrift des Patienten" first history,
  patientCase "TG-ZWEITE-ABSCHRIFT" "Weitere Abschrift desselben Umfangs" first {history with previous := [prior]},
  patientCase "TG-DRITTRECHTE" "Erhebliche Rechte eines Dritten begrenzen die beantragte vollständige Einsicht" limited history,
  caseFor "TG-BEGRUENDUNG" "Behandelnder begründet die konkrete Ablehnung der Einsicht" contract [
    finding ref "refusal-reasons-owed" [reasonsSource] "Ablehnung der Einsicht ist zu begründen"
      (refused.mustGiveReasons limited contract),
    finding ref "refusal-reasons-provided" [reasonsSource] "Begründung für die konkrete Ablehnung ist mitgeteilt"
      (refused.reasonsGiven limited contract)],
  caseFor "TG-BEGRUENDUNG-ZU-FRUEH" "Frühere Nachricht erklärt die spätere Ablehnung des Einsichtsverlangens nicht" contract [
    finding ref "refusal-reasons-provided" [reasonsSource] "Begründung für die konkrete Ablehnung ist mitgeteilt"
      (({refused with reason := refused.reason.map (fun (sent : TreatmentEvent) => {sent with event := .known 10})}).reasonsGiven limited contract)],
  postmortemCase "TG-ERBIN-KOSTEN" "Erbin verfolgt vermögensrechtliches Interesse und trägt entstandene Kosten" heirs heirsSource,
  postmortemCase "TG-ANGEHOERIGE" "Nächste Angehörige verfolgt immaterielles Interesse" relatives relativesSource,
  postmortemCase "TG-PATIENTENWILLE" "Mutmaßlicher Wille schließt den postmortalen Zugang aus" blockedByPatient heirsSource,
  privacyCase "TG-DATEN-KOSTENFREI" "Unentgeltlicher Datenschutzanspruch steht einem Entgelt für die Einsicht entgegen" access privacy,
  privacyCase "TG-DATEN-AUSSCHLUSS" "Ausschluss erfasst die konkrete datenschutzrechtliche Auskunft im Behandlungsverhältnis" limited privacy,
  privacyCase "TG-DATEN-ANDERES-RECHT" "Ein selbständiges anderes Datenschutzrecht bleibt gesondert bestehen" limited
    {privacy with interest := .otherRight},
  privacyCase "TG-DATEN-INFORMATION-OHNE-ANTRAG" "Gesetzliche Dateninformation ohne Einsichtsverlangen" (absentRequest access)
    {privacy with interest := .notice},
  privacyCase "TG-DATEN-INFORMATION-BESCHRAENKT" "Nachgewiesener Ausschluss erfasst auch antragsunabhängige Information"
    (absentRequest limited) {privacy with interest := .notice}]

end Examples

def package : Package := ⟨"treatment-record-access","Einsicht in die Behandlungsakte nach § 630g BGB",Examples.cases⟩

end GermanLegalLean.BGB.TreatmentRecordAccess
