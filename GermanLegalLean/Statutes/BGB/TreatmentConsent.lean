import GermanLegalLean.Statutes.BGB.TreatmentContracts
import GermanLegalLean.Statutes.BGB.AdultCarePatientDirectives

namespace GermanLegalLean.BGB.TreatmentConsent

open TreatmentContracts
open AdultCareAppointment (CaseRef)
open AdultCarePatientDirectives (DecisionKey MeasureKind DecisionRole DirectiveRecord Direction)

abbrev ownConsentSource := "bgb.630d.1.1.obtain-patient-consent-before-medical-measure"
abbrev representedSource := "bgb.630d.1.2.authorized-person-if-patient-incapable"
abbrev directiveSource := "bgb.630d.1.2.applicable-directive-permits-or-prohibits"
abbrev additionalSource := "bgb.630d.1.3.other-consent-requirements-preserved"
abbrev emergencySource := "bgb.630d.1.4.urgent-measure-matches-presumed-will"
abbrev disclosureSource := "bgb.630d.2.1.prior-disclosure-under-630e"
abbrev withdrawalSource := "bgb.630d.3.1.withdrawal-at-any-time-without-form-or-reasons"

structure Intervention where
  position : MeasureRef
  situation : String
  kind : MeasureKind
  boundary : Tick
  adultCareFile : String := ""
  deriving BEq, Repr

def Intervention.inCase (m : Intervention) (c : TreatmentContract) (src : String) : Guard := .all [
  m.position.identified c src,
  .check "Konkrete Lebens- und Behandlungssituation ist bezeichnet" !m.situation.isEmpty,
  c.duringContract (some m.boundary) src,
  fact src "Die konkrete Maßnahme ist medizinischer Art"
    (match m.kind with
     | .examination | .treatment | .medicalIntervention => .yes
     | .other => .no | .unknown => .unknown | .disputed => .disputed)]

def Intervention.adultKey (m : Intervention) (atTime : Tick) : DecisionKey :=
  ⟨⟨m.adultCareFile,m.position.treatment.patient,atTime⟩,m.position.measure,m.situation,m.kind⟩

structure CapacityReview where
  measure : Intervention
  atTime : Tick
  ableToConsent : Evidence := .unknown
  deriving Repr

def CapacityReview.capable (f : CapacityReview) (m : Intervention) (atTime : Tick) (src : String) : Guard :=
  if f.measure != m || f.atTime != atTime then
    gap src "Einwilligungsfähigkeit ist für diese Maßnahme am genau maßgeblichen Zeitpunkt geprüft"
  else fact src "Patient konnte über diese konkrete Maßnahme einwilligungsfähig entscheiden" f.ableToConsent

structure OtherAuthorityEvidence where
  person : String
  provision : String
  measure : Intervention
  atTime : Tick
  currentlyAuthorizedForMeasure : Evidence := .unknown
  deriving Repr

inductive Representative where
  | adultCare (role : DecisionRole)
  | otherAuthority (file : OtherAuthorityEvidence)
  | unknown | disputed
  deriving Repr

def Representative.person : Representative → Option String
  | .adultCare role => role.person
  | .otherAuthority file => some file.person
  | _ => none

def Representative.authorized (r : Representative) (m : Intervention) (actor : String) (t : Tick) : Guard := .all [
  .check "Die konkret einwilligende Person ist vom Patienten verschieden"
    (!actor.isEmpty && actor != m.position.treatment.patient),
  (match r.person with
   | some person => .check "Der Befund benennt genau die konkret einwilligende Person" (actor == person)
   | none => gap representedSource "Identität des hierzu Berechtigten ist festgestellt"),
  match r with
  | .adultCare role => role.authorized (m.adultKey t) representedSource (some .consent)
  | .otherAuthority f =>
    if f.measure != m || f.atTime != t then
      gap representedSource "Berechtigung ist für genau diese Maßnahme und den Zeitpunkt der Einwilligung geprüft"
    else .all [
      .check "Rechtsgrundlage der Berechtigung ist bezeichnet" !f.provision.isEmpty,
      fact representedSource "Diese Person war bei dieser Erklärung für genau diese Maßnahme einwilligungsberechtigt"
        f.currentlyAuthorizedForMeasure]
  | .unknown => gap representedSource "Berechtigung für die konkrete Maßnahme liegt als Befund vor"
  | .disputed => fact representedSource "Berechtigung für die konkrete Maßnahme ist streitig" .disputed]

inductive DisclosureBasis where
  | explained (conversation : TreatmentEvent) (attributableAndQualified : Evidence)
      (meetsSection630eParagraphsOneToFour : Evidence)
  | excused (provisionAndCircumstance : String) (legallyDispensedUnder630e : Evidence)
  | unknown | disputed
  deriving Repr

structure DisclosureReview where
  measure : Intervention
  forConsentId : String
  recipient : String
  checkedAtConsent : Tick
  basis : DisclosureBasis
  deriving Repr

def DisclosureReview.sufficient (f : DisclosureReview) (m : Intervention) (c : TreatmentContract)
    (consent : TreatmentEvent) (givenAt : Tick) : Guard :=
  if f.measure != m || f.forConsentId != consent.id || f.recipient != consent.actor || f.checkedAtConsent != givenAt then
    gap disclosureSource "Aufklärungsbefund ist dieser Maßnahme, der konkreten Einwilligung und dem richtigen Empfänger zugeordnet"
  else
    match f.basis with
    | .explained conversation qualified meets => .all [
      conversation.by c.ref disclosureSource "Eingriffsaufklärung gegenüber der einwilligenden Person ist dokumentiert"
        m.position.measure conversation.actor consent.actor givenAt,
      before disclosureSource "Eingriffsaufklärung erfolgte vor dieser Einwilligung"
        conversation.event.time (some givenAt),
      fact disclosureSource "Die aufklärende Person war hierfür befugt und fachlich qualifiziert" qualified,
      fact disclosureSource "Die Aufklärung erfüllt inhaltlich und formell § 630e Absatz 1 bis 4" meets]
    | .excused ground legallyDispensed => .all [
      .check "Die Ausnahme der Eingriffsaufklärung ist bezeichnet" !ground.isEmpty,
      fact disclosureSource "Die nach § 630e zu beurteilende Aufklärung war im konkreten Umfang vor Einwilligung entbehrlich"
        legallyDispensed]
    | .unknown => gap disclosureSource "Vorherige ordnungsgemäße Eingriffsaufklärung oder ihre Entbehrlichkeit ist geprüft"
    | .disputed => fact disclosureSource "Ordnungsgemäße Eingriffsaufklärung ist streitig" .disputed

structure Withdrawal where
  consentId : String
  act : TreatmentEvent
  authorizedAtWithdrawal : Evidence := .unknown
  unambiguouslyRevokesThisConsent : Evidence := .unknown
  deriving Repr

def Withdrawal.revokes (w : Withdrawal) (m : Intervention) (c : TreatmentContract) (consent : TreatmentEvent) : Guard :=
  if w.consentId != consent.id then .check "Widerruf bezeichnet eine andere Einwilligung" false
  else .all [
    w.act.by c.ref withdrawalSource "Konkrete Widerrufserklärung ist im Zeitpunkt der Durchführung bekannt"
      m.position.measure w.act.actor c.ref.provider m.boundary,
    before withdrawalSource "Diese Einwilligung ist vor dem Widerruf erteilt worden"
      consent.event.time w.act.event.time,
    before withdrawalSource "Der Widerruf lag vor der beurteilten Durchführung vor"
      w.act.event.time (some m.boundary),
    fact withdrawalSource "Die erklärende Person durfte die bezeichnete Einwilligung im Zeitpunkt des Widerrufs widerrufen"
      w.authorizedAtWithdrawal,
    fact withdrawalSource "Erklärung bringt den Widerruf genau dieser Einwilligung eindeutig zum Ausdruck"
      w.unambiguouslyRevokesThisConsent]

structure ConsentFile where
  measure : Intervention
  act : TreatmentEvent
  capacityAtDeclaration : CapacityReview
  assentForThisMeasure : Evidence := .unknown
  relatesToUnchangedProcedure : Evidence := .unknown
  disclosure : DisclosureReview
  withdrawals : List Withdrawal := []
  withdrawalsFullyExamined : Evidence := .unknown
  deriving Repr

def ConsentFile.withdrawn (f : ConsentFile) (m : Intervention) (c : TreatmentContract) : Guard :=
  if f.measure != m then gap withdrawalSource "Widerrufsprüfung betrifft dieselbe Einwilligung in dieselbe Maßnahme"
  else
    let review := Guard.any (f.withdrawals.map (·.revokes m c f.act))
    if review.established || f.withdrawalsFullyExamined == .yes then review
    else .any [review, gap withdrawalSource "Weitere mögliche Widerrufe dieser Einwilligung sind geprüft"]

def ConsentFile.recordedRefusal (f : ConsentFile) (m : Intervention) (c : TreatmentContract) : Guard :=
  if f.measure != m then .bottom
  else .any (f.withdrawals.map (·.revokes m c f.act))

def ConsentFile.afterDisclosure (f : ConsentFile) (m : Intervention) (c : TreatmentContract) : Guard :=
  match f.act.event.time with
  | some givenAt => f.disclosure.sufficient m c f.act givenAt
  | none => gap disclosureSource "Zeitpunkt der Einwilligung ist für die Aufklärungsreihenfolge bekannt"

def ConsentFile.base (f : ConsentFile) (m : Intervention) (c : TreatmentContract) (src : String) : Guard := .all [
  m.inCase c src,
  .check "Einwilligung betrifft genau die beurteilte medizinische Maßnahme" (f.measure == m),
  f.act.by c.ref src "Konkrete Einwilligung gegenüber dem Behandelnden ist belegt"
    m.position.measure f.act.actor c.ref.provider m.boundary,
  before src "Erklärung erfolgte vor der beurteilten Durchführung" f.act.event.time (some m.boundary),
  fact src "Erklärung ist tatsächlich eine Einwilligung in genau diese Maßnahme" f.assentForThisMeasure,
  fact src "Die Einwilligung deckt die Maßnahme auch im beurteilten Zeitpunkt und Inhalt"
    f.relatesToUnchangedProcedure,
  f.afterDisclosure m c, .deny (f.withdrawn m c)]

def ConsentFile.personal (f : ConsentFile) (m : Intervention) (c : TreatmentContract) : Guard := .all [
  f.base m c ownConsentSource,
  .check "Die Einwilligung wurde vom Patienten selbst erklärt" (f.act.actor == c.ref.patient),
  match f.act.event.time with
  | some t => f.capacityAtDeclaration.capable m t ownConsentSource
  | none => gap ownConsentSource "Einwilligungsfähigkeit wurde am Zeitpunkt der eigenen Einwilligung geprüft"]

def ConsentFile.represented (f : ConsentFile) (m : Intervention) (c : TreatmentContract) (r : Representative) : Guard :=
  .all [f.base m c representedSource,
    match f.act.event.time with
    | some t => .all [.deny (f.capacityAtDeclaration.capable m t representedSource),r.authorized m f.act.actor t]
    | none => gap representedSource "Einwilligungsunfähigkeit und Vertretungsbefugnis bei der Erklärung sind geprüft"]

structure MedicalDirective where
  original : DirectiveRecord
  assentWasInformedOrDisclosureEffectivelyWaived : Evidence := .unknown
  deriving Repr

def MedicalDirective.applies (f : MedicalDirective) (key : DecisionKey) : Guard := .all [
  key.identified, f.original.instrument.recorded key.case, .deny (f.original.revoked key),
  (match f.original.matchFinding with
   | some matchFile => matchFile.matches f.original.instrument key
   | none => gap directiveSource "Genau diese Festlegung ist der aktuellen Behandlungs- und Lebenssituation zugeordnet"),
  (match f.original.instrument.direction with
   | .consent => fact directiveSource "Die positive Festlegung beruht auf vorheriger Aufklärung oder wirksamem Aufklärungsverzicht"
       f.assentWasInformedOrDisclosureEffectivelyWaived
   | _ => .top)]

structure Directives where
  measure : Intervention
  files : List MedicalDirective := []
  dossierFullyExamined : Evidence := .unknown
  deriving Repr

def Directives.directionFound (d : Directives) (m : Intervention) (direction : Direction) : Guard :=
  if d.measure != m then gap directiveSource "Verfügungsakte wurde für genau diese Maßnahme und Behandlungssituation geprüft"
  else
    let key := m.adultKey m.boundary
    .any (d.files.map fun f => .all [f.applies key, f.original.instrument.direction.is direction directiveSource])

def Directives.complete (d : Directives) (m : Intervention) : Guard :=
  if d.measure != m then gap directiveSource "Verfügungsakte wurde für genau diese Maßnahme und Grenze geprüft"
  else match d.dossierFullyExamined with
  | .yes => fact directiveSource "Patientenverfügungen für diese Maßnahme wurden vollständig geprüft" .yes
  | .disputed => fact directiveSource "Vollständigkeit der Verfügungsprüfung ist streitig" .disputed
  | _ => gap directiveSource "Patientenverfügungen für diese Maßnahme wurden vollständig geprüft"

def Directives.governs (d : Directives) (m : Intervention) (direction : Direction) : Guard :=
  let sought := d.directionFound m direction
  let opposed := d.directionFound m (if direction == .consent then .refuse else .consent)
  if sought.established && opposed.established then
    fact directiveSource "Die Akte enthält entgegenstehende Festlegungen zur selben Maßnahme" .disputed
  else .all [d.complete m, sought, .deny opposed]

def Directives.noneApplies (d : Directives) (m : Intervention) : Guard := .all [
  d.complete m, .deny (.any [d.directionFound m .consent, d.directionFound m .refuse])]

inductive AdditionalConsentRequirements where
  | assessed (basis : String) (requirementsSatisfied : Evidence)
  | noneAfterAssessment (established : Evidence)
  | unknown | disputed
  deriving Repr

structure AdditionalReview where
  measure : Intervention
  additional : AdditionalConsentRequirements
  deriving Repr

def AdditionalReview.satisfied (s : AdditionalReview) (m : Intervention) : Guard :=
  if s.measure != m then gap additionalSource "Weitere Einwilligungserfordernisse sind für genau diese Maßnahme geprüft"
  else match s.additional with
  | .assessed basis satisfied => .all [
    .check "Andere Rechtsgrundlage mit weiteren Einwilligungserfordernissen ist bezeichnet" !basis.isEmpty,
    fact additionalSource "Alle sonst einschlägigen Einwilligungserfordernisse sind erfüllt" satisfied]
  | .noneAfterAssessment .yes =>
    fact additionalSource "Eine vollständige Prüfung ergab keine weiteren Einwilligungserfordernisse" .yes
  | .disputed => fact additionalSource "Weitere Einwilligungserfordernisse sind streitig" .disputed
  | _ => gap additionalSource "Weitere Einwilligungserfordernisse aus anderen Vorschriften sind geprüft"

structure UrgentReview where
  measure : Intervention
  unpostponable : Evidence := .unknown
  timelyConsentImpossible : Evidence := .unknown
  matchesThisPatientsPresumedWill : Evidence := .unknown
  noKnownApplicableRefusalAfterAvailableInquiry : Evidence := .unknown
  deriving Repr

def UrgentReview.prerequisites (u : UrgentReview) (m : Intervention) (c : TreatmentContract) : Guard := .all [
  m.inCase c emergencySource,
  if u.measure != m then gap emergencySource "Dringlichkeit und Patientenwille sind für genau diese Maßnahme geprüft"
  else .all [
    fact emergencySource "Diese Maßnahme ist unaufschiebbar" u.unpostponable,
    fact emergencySource "Eine Einwilligung kann vor der unaufschiebbaren Maßnahme nicht rechtzeitig eingeholt werden"
      u.timelyConsentImpossible,
    fact emergencySource "Durchführung genau dieser Maßnahme entspricht dem mutmaßlichen Willen gerade dieses Patienten"
      u.matchesThisPatientsPresumedWill,
    fact emergencySource "Eine dem entgegenstehende Patientenentscheidung ist nach der möglichen Prüfung nicht bekannt"
      u.noKnownApplicableRefusalAfterAvailableInquiry]]

structure Review where
  measure : Intervention
  capacityAtMeasure : CapacityReview
  directives : Directives
  requirements : AdditionalReview
  urgent : UrgentReview
  ordinaryConsent : Option ConsentFile := none
  representative : Representative := .unknown
  noPersonalConsentAfterExaminingFile : Evidence := .unknown
  deriving Repr

def Review.personalConsentConflicts (r : Review) (c : TreatmentContract) : Bool :=
  r.noPersonalConsentAfterExaminingFile == .yes &&
    r.ordinaryConsent.any (fun f => (f.personal r.measure c).established)

def Review.personalConsent (r : Review) (c : TreatmentContract) : Guard :=
  match r.ordinaryConsent with
  | some f =>
    if r.personalConsentConflicts c then
      fact ownConsentSource "Diese persönliche Einwilligung widerspricht dem Befund, es liege keine vor" .disputed
    else f.personal r.measure c
  | none =>
    match r.noPersonalConsentAfterExaminingFile with
    | .yes => fact ownConsentSource "Es liegt keine Einwilligung des Patienten vor" .no
    | .disputed => fact ownConsentSource "Vorliegen der persönlichen Einwilligung ist streitig" .disputed
    | _ => gap ownConsentSource "Wirksame persönliche Einwilligung ist geprüft"

def Review.directiveDirection (r : Review) (c : TreatmentContract) (direction : Direction) : Guard := .all [
  r.measure.inCase c directiveSource,
  .deny (r.capacityAtMeasure.capable r.measure r.measure.boundary directiveSource),
  r.directives.governs r.measure direction]

def Review.representativeConsent (r : Review) (c : TreatmentContract) : Guard := .all [
  r.measure.inCase c representedSource,
  .deny (r.capacityAtMeasure.capable r.measure r.measure.boundary representedSource),
  r.directives.noneApplies r.measure,
  match r.ordinaryConsent with
  | some f => f.represented r.measure c r.representative
  | none => gap representedSource "Einwilligung des für die Maßnahme konkret Berechtigten ist belegt"]

def Review.ordinaryPermission (r : Review) (c : TreatmentContract) : Guard := .any [
  r.personalConsent c,r.representativeConsent c,r.directiveDirection c .consent]

def Review.directiveCompatible (r : Review) (c : TreatmentContract) : Guard :=
  let refusal := r.directiveDirection c .refuse
  if refusal.established then .deny refusal
  else
    let found := Guard.all [
      .deny (r.capacityAtMeasure.capable r.measure r.measure.boundary directiveSource),
      r.directives.directionFound r.measure .refuse]
    if found.established then
      fact directiveSource "Die Wirkung einer vorliegenden Untersagung für die konkrete Maßnahme ist geklärt" .disputed
    else .top

def Review.emergencyPermission (r : Review) (c : TreatmentContract) : Guard :=
  let urgent := r.urgent.prerequisites r.measure c
  let withdrawal := r.ordinaryConsent.elim Guard.bottom (·.recordedRefusal r.measure c)
  .all [urgent, r.directiveCompatible c,.deny withdrawal,
    if r.personalConsentConflicts c then
      fact emergencySource "Die belegte Einwilligungsakte und der gegenteilige Befund sind vor Prüfung der Ausnahme zu klären" .disputed
    else if urgent.established && (r.ordinaryPermission c).established then
      fact emergencySource "Belegte Freigabe widerspricht dem Befund zur Nichterreichbarkeit einer Einwilligung" .disputed
    else .top]

def Review.ownConsentOwed (r : Review) (c : TreatmentContract) : Guard := .all [
  r.measure.inCase c ownConsentSource,
  r.capacityAtMeasure.capable r.measure r.measure.boundary ownConsentSource,
  .deny (r.urgent.prerequisites r.measure c)]

def Review.representativeConsentOwed (r : Review) (c : TreatmentContract) : Guard := .all [
  r.measure.inCase c representedSource,
  .deny (r.capacityAtMeasure.capable r.measure r.measure.boundary representedSource),
  .deny (r.personalConsent c), r.directives.noneApplies r.measure,
  .deny (r.urgent.prerequisites r.measure c)]

def Review.consentAllowsMeasure (r : Review) (c : TreatmentContract) : Guard := .all [
  r.measure.inCase c ownConsentSource,
  r.requirements.satisfied r.measure,
  .any [r.ordinaryPermission c, r.emergencyPermission c],
  r.directiveCompatible c]

namespace Examples

open TreatmentContracts.Examples (ref contract measure)

def intervention : Intervention := ⟨measure,"aktuelle Aufnahmesituation",.treatment,19,"Betreuungsakte A-1"⟩
def capacity : CapacityReview := ⟨intervention,19,.yes⟩
def noneDirectives : Directives := ⟨intervention,[],.yes⟩
def requirements : AdditionalReview := ⟨intervention,.noneAfterAssessment .yes⟩
def nonUrgent : UrgentReview := ⟨intervention,.no,.no,.unknown,.unknown⟩
def personalAct : TreatmentEvent := ⟨ref,"E-1",measure.measure,ref.patient,ref.provider,.known 15⟩
def disclosure : DisclosureReview := ⟨intervention,personalAct.id,ref.patient,15,
  .explained ⟨ref,"A-1",measure.measure,"Dr. Landa",ref.patient,.known 13⟩ .yes .yes⟩
def personal : ConsentFile :=
  ⟨intervention,personalAct,⟨intervention,15,.yes⟩,.yes,.yes,disclosure,[],.yes⟩
def review : Review := ⟨intervention,capacity,noneDirectives,requirements,nonUrgent,some personal,.unknown,.no⟩
def cannotDecide : Review := {review with
    capacityAtMeasure := {capacity with ableToConsent := .no}
    ordinaryConsent := none
    noPersonalConsentAfterExaminingFile := .yes}
def representativeFile : ConsentFile := {personal with
    act := {personalAct with actor := "Dana"}
    capacityAtDeclaration := ⟨intervention,15,.no⟩
    disclosure := {disclosure with
      recipient := "Dana"
      basis := .explained ⟨ref,"A-2",measure.measure,"Dr. Landa","Dana",.known 13⟩ .yes .yes}}
def authorityFile : OtherAuthorityEvidence := ⟨"Dana","Bezeichnete Vertretungsgrundlage",intervention,15,.yes⟩
def proxyCase : Review := {cannotDecide with
  ordinaryConsent := some representativeFile
  representative := .otherAuthority authorityFile}
def w : Withdrawal := ⟨personalAct.id,⟨ref,"W-1",measure.measure,ref.patient,ref.provider,.known 17⟩,.yes,.yes⟩
def withdrawnConsent : ConsentFile := {personal with withdrawals := [w]}
def revocationCase : Review := {review with ordinaryConsent := some withdrawnConsent}
def emergency : Review := {cannotDecide with urgent := ⟨intervention,.yes,.yes,.yes,.yes⟩}
def directiveOriginal (direction : Direction) : DirectiveRecord :=
  let k := intervention.adultKey intervention.boundary
  let document : AdultCarePatientDirectives.Directive := {
    document := "Verfügung 3", clause := "Klausel 2", direction := direction,
    made := ⟨k.case.docket,ref.patient,"Errichtung 3",ref.patient,"","Verfügung 3",.known 4,.yes⟩,
    adultAtMaking := .yes, capableAtMaking := .yes, written := .yes, anticipatesInability := .yes,
    specificMeasureAtMaking := .yes, notImmediatelyImminentAtMaking := .yes }
  {instrument := document, revocationsReviewed := .yes,
    matchFinding := some ⟨document.key, document.clause,k,.yes⟩}
def directiveAssents : Review := {cannotDecide with directives := ⟨intervention,[⟨directiveOriginal .consent,.yes⟩],.yes⟩}
def directiveRefuses : Review := {emergency with directives := ⟨intervention,[⟨directiveOriginal .refuse,.unknown⟩],.yes⟩}
def missingDisclosure : ConsentFile := {personal with disclosure := {disclosure with basis := .unknown}}
def lateDisclosure : ConsentFile := {personal with disclosure := {disclosure with
  basis := .explained ⟨ref,"A-3",measure.measure,"Dr. Landa",ref.patient,.known 16⟩ .yes .yes}}
def personalBeforeIncapacity : Review := {cannotDecide with
  ordinaryConsent := some personal
  noPersonalConsentAfterExaminingFile := .no}

theorem personal_consent_with_prior_disclosure_and_later_still_valid :
    (review.ownConsentOwed contract).established = true ∧ (review.consentAllowsMeasure contract).established = true ∧
      (lateDisclosure.personal intervention contract).established false = true ∧
      (missingDisclosure.personal intervention contract).established = false ∧
      (personalBeforeIncapacity.consentAllowsMeasure contract).established = true := by decide

theorem incapacity_requires_a_concretely_authorized_and_informed_representative :
    (cannotDecide.representativeConsentOwed contract).established = true ∧
      (proxyCase.representativeConsent contract).established = true ∧
      (({proxyCase with representative := .otherAuthority {authorityFile with person := "Andere Person"}}).representativeConsent
        contract).established false = true ∧
      (({proxyCase with requirements := ⟨intervention,.assessed "zusätzliches Einwilligungserfordernis" .no⟩}).consentAllowsMeasure
        contract).established false = true := by decide

theorem applicable_directive_works_in_both_directions_even_without_available_representative :
    (directiveAssents.directiveDirection contract .consent).established = true ∧
      (directiveAssents.consentAllowsMeasure contract).established = true ∧
      (directiveAssents.representativeConsentOwed contract).established false = true ∧
      (directiveRefuses.directiveDirection contract .refuse).established = true ∧
      (directiveRefuses.emergencyPermission contract).established false = true ∧
      (directiveRefuses.consentAllowsMeasure contract).established false = true := by decide

theorem urgent_inability_to_obtain_consent_and_presumed_will_are_separate :
    (emergency.emergencyPermission contract).established = true ∧
      (({emergency with urgent.matchesThisPatientsPresumedWill := .no}).emergencyPermission
        contract).established false = true ∧
      (({emergency with urgent.timelyConsentImpossible := .no}).emergencyPermission
        contract).established false = true ∧
      (({emergency with urgent.noKnownApplicableRefusalAfterAvailableInquiry := .unknown}).emergencyPermission
        contract).established = false := by decide

theorem withdrawal_and_conflicting_assent_file_cannot_be_bypassed_as_an_emergency :
    let revoked := {emergency with ordinaryConsent := some withdrawnConsent}
    let conflicted := {emergency with ordinaryConsent := some personal}
    let disputedFile := {personal with withdrawals := [{w with authorizedAtWithdrawal := .disputed}]}
    let disputedWithdrawal := {emergency with ordinaryConsent := some disputedFile}
    (revoked.emergencyPermission contract).established false = true ∧
      (revoked.consentAllowsMeasure contract).established false = true ∧
      (conflicted.personalConsent contract).established = false ∧
      (conflicted.emergencyPermission contract).established = false ∧
      (conflicted.emergencyPermission contract).established false = false ∧
      (conflicted.consentAllowsMeasure contract).established = false ∧
      (disputedWithdrawal.emergencyPermission contract).established = false ∧
      (disputedWithdrawal.emergencyPermission contract).established false = false ∧
      (disputedWithdrawal.consentAllowsMeasure contract).established = false := by decide

theorem withdrawal_without_form_or_reasons_changes_only_the_subsequent_position :
    (withdrawnConsent.withdrawn intervention contract).established = true ∧
      (revocationCase.personalConsent contract).established false = true ∧
      (({personal with withdrawals := [{w with act.event := .known 21}]}).personal intervention
        contract).established = true ∧
      (({personal with withdrawals := [{w with consentId := "andere Einwilligung"}]}).personal intervention
        contract).established = true := by decide

private def consentCase (id title : String) (r : Review) : PackageCase := caseFor id title contract [
  finding ref "obtain-own-consent" [ownConsentSource] "Einwilligung des Patienten vor Durchführung einzuholen"
    (r.ownConsentOwed contract),
  finding ref "personal-consent" [ownConsentSource,disclosureSource,withdrawalSource] "Vorherige wirksame persönliche Einwilligung"
    (r.personalConsent contract),
  finding ref "obtain-representative-consent" [representedSource,directiveSource] "Einwilligung der hierzu berechtigten Person einzuholen"
    (r.representativeConsentOwed contract),
  finding ref "representative-consent" [representedSource,disclosureSource,withdrawalSource]
    "Vorherige wirksame Einwilligung der hierzu berechtigten Person" (r.representativeConsent contract),
  finding ref "patient-directive-assents" [directiveSource] "Einschlägige Patientenverfügung gestattet die Maßnahme"
    (r.directiveDirection contract .consent),
  finding ref "patient-directive-refuses" [directiveSource] "Einschlägige Patientenverfügung untersagt die Maßnahme"
    (r.directiveDirection contract .refuse),
  finding ref "additional-consent-requirements" [additionalSource] "Weitere Einwilligungserfordernisse sind geprüft und gewahrt"
    (r.requirements.satisfied r.measure),
  finding ref "urgent-consent-exception" [emergencySource] "Unaufschiebbare Maßnahme ohne rechtzeitig erreichbare Einwilligung"
    (r.emergencyPermission contract),
  finding ref "prior-treatment-disclosure" [disclosureSource] "Aufklärung des Einwilligenden nach § 630e vor der Erklärung"
    (match r.ordinaryConsent with
     | some f => f.afterDisclosure r.measure contract
     | none => gap disclosureSource "Die beurteilte Einwilligung und deren Aufklärungsbefund sind vorgelegt"),
  finding ref "consent-withdrawal" [withdrawalSource] "Konkrete Einwilligung ist vor der Maßnahme widerrufen"
    (match r.ordinaryConsent with
     | some f => f.withdrawn r.measure contract
     | none => gap withdrawalSource "Konkrete Einwilligung als Gegenstand des Widerrufs ist bezeichnet"),
  finding ref "permission-under-consent-law"
    [ownConsentSource,representedSource,directiveSource,additionalSource,emergencySource,disclosureSource,withdrawalSource]
    "Durchführung ist hinsichtlich Einwilligung und ihrer Voraussetzungen zulässig" (r.consentAllowsMeasure contract)]

def cases : List PackageCase := [
  consentCase "TW-PERSOENLICH" "Einwilligungsfähiger Patient erteilt nach Aufklärung eine Einwilligung" review,
  consentCase "TW-SPAETE-AUFKLAERUNG" "Aufklärung nach Erteilung der Einwilligung"
    {review with ordinaryConsent := some lateDisclosure},
  consentCase "TW-VERTRETUNG" "Der konkret Berechtigte willigt nach eigener Aufklärung ein" proxyCase,
  consentCase "TW-FREMDER-WIDERRUF" "Widerruf betrifft eine andere Einwilligung"
    {review with ordinaryConsent := some {personal with withdrawals := [{w with consentId := "andere Einwilligung"}]}},
  consentCase "TW-WIDERRUF" "Formfreier Widerruf vor Durchführung" revocationCase,
  consentCase "TW-VERFUEGUNG-JA" "Verfügung gestattet die konkrete Behandlung ohne erneute Vertreterentscheidung" directiveAssents,
  consentCase "TW-VERFUEGUNG-NEIN" "Untersagung in einer anwendbaren Verfügung steht auch im Notfall entgegen" directiveRefuses,
  consentCase "TW-DRINGEND" "Unaufschiebbare Behandlung entspricht dem mutmaßlichen Willen" emergency,
  consentCase "TW-DRINGEND-WILLE-OFFEN" "Mutmaßlicher Wille bleibt bei unaufschiebbarer Behandlung offen"
    {emergency with urgent.matchesThisPatientsPresumedWill := .unknown},
  consentCase "TW-DRINGEND-WIDERRUF" "Dokumentierter Widerruf vor der dringenden Maßnahme"
    {emergency with ordinaryConsent := some withdrawnConsent},
  consentCase "TW-DRINGEND-WIDERRUF-STREITIG" "Berechtigung zum dokumentierten Widerruf vor der dringenden Maßnahme ist streitig"
    {emergency with ordinaryConsent := some {personal with withdrawals := [{w with authorizedAtWithdrawal := .disputed}]}},
  consentCase "TW-DRINGEND-AKTENKONFLIKT" "Widersprüchliche Befunde zur persönlichen Einwilligung vor der dringenden Maßnahme"
    {emergency with ordinaryConsent := some personal},
  consentCase "TW-ZUSATZREGEL" "Weitergehendes Einwilligungserfordernis ist nicht erfüllt"
    {proxyCase with requirements := ⟨intervention,.assessed "zusätzliches Einwilligungserfordernis" .no⟩}]

end Examples

def package : Package := ⟨"treatment-consent", "Einwilligung vor medizinischen Maßnahmen nach § 630d BGB", Examples.cases⟩

end GermanLegalLean.BGB.TreatmentConsent
