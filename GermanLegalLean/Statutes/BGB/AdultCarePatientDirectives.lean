import GermanLegalLean.Statutes.BGB.AdultCareDutiesAndWishes
import GermanLegalLean.Statutes.BGB.AdultCarePowerOversight

namespace GermanLegalLean.BGB.AdultCarePatientDirectives

open AdultCareAppointment (Area CaseEvent CaseRef sameCase)
open AdultCareDutiesAndWishes (Matter)
open AdultCarePowerOversight (Power)
open KinshipAndParentage (Event)

private def directiveId := "bgb.1827.1.1.patient-directive-and-review"
private def implementationId := "bgb.1827.1.2.give-effect-to-applicable-will"
private def revocationId := "bgb.1827.1.3.informal-revocation"
private def alternativeId := "bgb.1827.2.1.treatment-wishes-or-presumed-will"
private def concreteId := "bgb.1827.2.2.concrete-indicia"
private def examplesId := "bgb.1827.2.3.earlier-statements-beliefs-and-values"
private def diseaseNeutralId := "bgb.1827.3.1.independent-of-disease-and-stage"
private def assistanceId := "bgb.1827.4.1.information-and-support-on-request"
private def noCreationDutyId := "bgb.1827.5.1.no-duty-to-create"
private def noConditionId := "bgb.1827.5.2.no-contractual-creation-or-production-condition"
private def proxyId := "bgb.1827.6.1.corresponding-application-to-proxy"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]
private def gap (source label : String) : Guard := fact source label .unknown
private def readiness (source label : String) (value : Evidence) : Guard :=
  fact source label (if value == .no then .unknown else value)

private def branch (subject id : String) (sources : List String) (outcome : String) (g : Guard)
    (eventAt : Option Tick := none) : Branch String :=
  ⟨"patient-directive-" ++ id, sources, subject, outcome, g, if g.established then eventAt else none⟩

inductive MeasureKind where
  | examination | treatment | medicalIntervention | other | unknown | disputed
  deriving BEq, Repr

def MeasureKind.covered (f : MeasureKind) : Guard := fact directiveId
  "Bezeichnete Maßnahme ist rechtlich als Untersuchung des Gesundheitszustands, Heilbehandlung oder ärztlicher Eingriff eingeordnet"
  (match f with
    | .examination | .treatment | .medicalIntervention => .yes
    | .other => .no | .unknown => .unknown | .disputed => .disputed)

inductive Direction where
  | consent | refuse | unknown | disputed
  deriving BEq, Repr

def Direction.is (f expected : Direction) (source : String) : Guard := fact source
  (match expected with
   | .consent => "Der Patient befürwortet diese konkrete Maßnahme"
   | .refuse => "Der Patient untersagt diese konkrete Maßnahme"
   | _ => "Entscheidungsrichtung ist für diese konkrete Maßnahme festgestellt")
  (match f with | .unknown => .unknown | .disputed => .disputed | value => if value == expected then .yes else .no)

def Direction.determined (f : Direction) (source : String) : Guard :=
  .any [f.is .consent source, f.is .refuse source]

structure DecisionKey where
  case : CaseRef
  measure : String
  situation : String
  kind : MeasureKind
  deriving BEq, Repr

def DecisionKey.identified (f : DecisionKey) : Guard := .all [f.case.identified,
  .check "Medizinische Maßnahme und konkret bewertete Lebens- und Behandlungssituation sind bezeichnet"
    (!f.measure.isEmpty && !f.situation.isEmpty), f.kind.covered]

inductive ProxyReview where
  | ordinary (specialRequirementsDoNotApply : Evidence)
  | special (facts : AdultCarePowerOversight.Form.Review)
  | unknown | disputed
  deriving Repr

inductive DecisionRole where
  | carer (office : Matter)
  | proxy (power : Power) (review : ProxyReview) (exactPowerCoversMeasure : Evidence)
  | unknown | disputed
  deriving Repr

def DecisionRole.person : DecisionRole → Option String
  | .carer m => some m.office.order.holder
  | .proxy power .. => some power.proxy
  | _ => none

private def medicalDecisionFits (special : AdultCarePowerOversight.Form.Decision)
    (direction : Option Direction) : Guard :=
  let permitted := match special with
    | .grantConsent1829 => direction.all (· == .consent)
    | .revokeConsent1829 | .withholdConsent1829 => direction.all (· == .refuse)
    | _ => false
  .check "Besondere Vollmachtsbefugnis betrifft die genau geprüfte medizinische Entscheidungsrichtung" permitted

def DecisionRole.authorized (f : DecisionRole) (key : DecisionKey) (source : String)
    (direction : Option Direction := none) : Guard :=
  match f with
  | .carer office =>
    if office.context != key.case || office.question != key.measure then
      gap source "Amts- und Aufgabenbereichsbeleg betrifft genau diese Maßnahme im bewerteten Fall und Zeitpunkt"
    else office.covered source
  | .proxy power review exact =>
    if power.context != key.case then gap proxyId "Vollmachtsbeleg betrifft genau diese Person und diesen Bewertungszeitpunkt"
    else .all [power.established proxyId,
      fact proxyId "Die konkrete Vollmacht deckt die ausgewertete medizinische Entscheidung inhaltlich" exact,
      match review with
      | .ordinary doesNotApply => fact proxyId "Die besonderen Anforderungen des § 1820 Absatz 2 sind hierfür nicht einschlägig" doesNotApply
      | .special facts =>
        if facts.measure == key.measure && facts.power.context == key.case && facts.power.sameFile power then
          .all [medicalDecisionFits facts.exactDecision direction, facts.formAndScopeSatisfied]
        else gap proxyId "Besonderer Vollmachtsbefund ist genau dieser Vollmacht, Entscheidung und Maßnahme zugeordnet"
      | .unknown => gap proxyId "Anwendbarkeit besonderer gesetzlicher Vollmachtserfordernisse ist geklärt"
      | .disputed => fact proxyId "Besondere gesetzliche Vollmachtserfordernisse sind streitig" .disputed]
  | .unknown => gap source "Betreuer oder für genau diese Entscheidung Bevollmächtigter ist zugeordnet"
  | .disputed => fact source "Zuständige Person für die Maßnahme ist streitig" .disputed

structure Situation where
  key : DecisionKey
  role : DecisionRole
  unableToConsentNow : Evidence := .unknown
  diseaseAndStageForDescription : String := ""
  deriving Repr

def Situation.applies (f : Situation) (source : String) (direction : Option Direction := none) : Guard := .all [
  f.key.identified, f.role.authorized f.key source direction,
  fact source "Der Patient ist bei genau dieser aktuellen Entscheidung rechtlich einwilligungsunfähig" f.unableToConsentNow]

structure InstrumentKey where
  docket : String
  patient : String
  document : String
  makingId : String
  madeAt : Option Tick
  deriving BEq, Repr

structure Directive where
  document : String
  clause : String
  made : CaseEvent := {}
  direction : Direction := .unknown
  adultAtMaking : Evidence := .unknown
  capableAtMaking : Evidence := .unknown
  written : Evidence := .unknown
  anticipatesInability : Evidence := .unknown
  specificMeasureAtMaking : Evidence := .unknown
  notImmediatelyImminentAtMaking : Evidence := .unknown
  deriving Repr

def Directive.key (f : Directive) : InstrumentKey :=
  ⟨f.made.docket, f.made.person, f.document, f.made.eventId, f.made.event.time⟩

def Directive.recorded (f : Directive) (c : CaseRef) : Guard := .all [
  f.made.forSubject c c.person f.document directiveId "Die Errichtung dieses Dokuments durch den Patienten ist belegt" c.asOf,
  .check "Dokument und geprüfte Festlegung sind eindeutig bezeichnet" (!f.document.isEmpty && !f.clause.isEmpty),
  fact directiveId "Patient war bei Errichtung volljährig" f.adultAtMaking,
  fact directiveId "Patient konnte bei Errichtung über die bezeichnete Maßnahme einwilligungsfähig entscheiden" f.capableAtMaking,
  fact directiveId "Diese eigenständige Festlegung wurde schriftlich getroffen" f.written,
  fact directiveId "Festlegung gilt für den Fall späterer Einwilligungsunfähigkeit" f.anticipatesInability,
  fact directiveId "Bestimmte Untersuchung, Heilbehandlung oder ärztlicher Eingriff ist bei Errichtung rechtlich bestimmt" f.specificMeasureAtMaking,
  fact directiveId "Die bezeichnete Maßnahme stand bei Errichtung noch nicht unmittelbar bevor" f.notImmediatelyImminentAtMaking,
  f.direction.determined directiveId]

structure Revocation where
  instrument : InstrumentKey
  event : CaseEvent := {}
  unambiguouslyRevokesThisInstrument : Evidence := .unknown
  legallyEffectiveOtherwise : Evidence := .unknown
  deriving Repr

def Revocation.forDirective (f : Revocation) (d : Directive) (c : CaseRef) : Guard :=
  if f.instrument != d.key then .check "Der Widerruf ist ausdrücklich einem anderen Dokument zugeordnet" false
  else .all [
    f.event.forSubject c c.person d.document revocationId "Widerruf des Patienten zu genau diesem Dokument ist dokumentiert" c.asOf,
    fact revocationId "Erklärung bezieht sich eindeutig auf Widerruf dieses konkreten Dokuments" f.unambiguouslyRevokesThisInstrument,
    fact revocationId "Übrige Voraussetzungen des Widerrufs sind rechtlich eingeordnet" f.legallyEffectiveOtherwise,
    match d.made.event.time, f.event.event.time with
    | some made, some revoked =>
      if made < revoked then .check "Der Widerruf erfolgte nach Errichtung" true
      else if made == revoked then gap revocationId "Reihenfolge von Errichtung und Widerruf an derselben Zeitmarke ist geklärt"
      else fact revocationId "Widerruf desselben Dokuments ist vor seiner belegten Errichtung datiert" .disputed
    | _, _ => gap revocationId "Reihenfolge von Errichtung und Widerruf ist festgestellt"]

structure ApplicabilityFinding where
  instrument : InstrumentKey
  clause : String
  situation : DecisionKey
  applies : Evidence := .unknown
  deriving Repr

def ApplicabilityFinding.matches (f : ApplicabilityFinding) (d : Directive) (s : DecisionKey) : Guard :=
  if f.instrument == d.key && f.clause == d.clause && f.situation == s then
    fact directiveId "Genau diese Festlegung trifft auf die konkrete aktuelle Lebens- und Behandlungssituation zu" f.applies
  else gap directiveId "Zuordnung der konkreten Festlegung zu dieser Maßnahme und genau der aktuellen Situation ist geprüft"

structure DirectiveRecord where
  instrument : Directive
  revocations : List Revocation := []
  revocationsReviewed : Evidence := .unknown
  matchFinding : Option ApplicabilityFinding := none
  deriving Repr

def DirectiveRecord.revoked (f : DirectiveRecord) (s : DecisionKey) : Guard :=
  let found := Guard.any (f.revocations.map (·.forDirective f.instrument s.case))
  if found.established || f.revocationsReviewed == .yes then found
  else .any [found, readiness revocationId "Mögliche Widerrufe dieses Dokuments wurden vollständig geprüft" f.revocationsReviewed]

def DirectiveRecord.needsMatchReview (f : DirectiveRecord) (s : Situation) : Guard :=
  .all [s.applies directiveId, f.instrument.recorded s.key.case, .deny (f.revoked s.key)]

def DirectiveRecord.applicable (f : DirectiveRecord) (s : Situation) : Guard := .all [f.needsMatchReview s,
  match f.matchFinding with
  | some fit => fit.matches f.instrument s.key
  | none => gap directiveId "Anwendbarkeit dieser Festlegung in der aktuellen Situation ist rechtlich geprüft"]

structure DirectiveDossier where
  records : List DirectiveRecord := []
  searchComplete : Evidence := .unknown
  deriving Repr

def DirectiveDossier.supports (f : DirectiveDossier) (s : Situation) (direction : Direction) : Guard :=
  Guard.any (f.records.map fun entry => .all [entry.applicable s, entry.instrument.direction.is direction implementationId])

def DirectiveDossier.definitivelyNoApplicable (f : DirectiveDossier) (s : Situation) : Guard := .all [
  readiness alternativeId "Vollständige angemessene Prüfung auf für diese Entscheidung in Betracht kommende Verfügungen"
    f.searchComplete,
  .deny (Guard.any (f.records.map (·.applicable s)))]

def DirectiveDossier.governs (f : DirectiveDossier) (s : Situation) (direction : Direction) : Guard :=
  let other := if direction == .consent then Direction.refuse else Direction.consent
  .all [s.applies implementationId (some direction), f.supports s direction,
    readiness implementationId "Weitere für diese Entscheidung maßgebliche Verfügungen sind geprüft" f.searchComplete,
    .deny (f.supports s other)]

def DirectiveDossier.opposedInstructions (f : DirectiveDossier) (s : Situation) : Guard :=
  .all [f.supports s .consent, f.supports s .refuse]

inductive IndiciumKind where
  | previousExpression | ethicalConviction | religiousConviction | personalValues | other
  deriving Repr

structure Indicium where
  id : String
  situation : DecisionKey
  kind : IndiciumKind
  established : Evidence := .unknown
  deriving Repr

def Indicium.relevant (f : Indicium) (s : DecisionKey) : Guard := .all [
  .check "Konkreter Anhaltspunkt ist identifiziert und betrifft genau diese Person und Entscheidung"
    (!f.id.isEmpty && f.situation == s),
  fact concreteId s!"Konkreter Anhaltspunkt {f.id} ist im Sachverhalt festgestellt" f.established]

structure WillFinding where
  situation : DecisionKey
  finding : CaseEvent := {}
  direction : Direction := .unknown
  legallyReasonedForThisMeasure : Evidence := .unknown
  deriving Repr

def WillFinding.determined (f : WillFinding) (s : Situation) (source : String) : Guard :=
  if f.situation != s.key then gap source "Willensbefund ist genau dieser Maßnahme, Situation und Zeitpunkt zugeordnet"
  else match s.role.person with
  | some actor => .all [f.finding.forSubject s.key.case actor s.key.measure source
      "Willensbefund für genau diese medizinische Entscheidung ist rechtlich dokumentiert" s.key.case.asOf,
    f.direction.determined source,
    fact source "Feststellung des Willens ist für diese konkrete Entscheidung rechtlich begründet" f.legallyReasonedForThisMeasure]
  | none => gap source "Person, die den Willen festzustellen hat, ist für diese Angelegenheit bestimmt"

structure Presumption where
  will : WillFinding
  indicia : List Indicium := []
  earlierStatementsConsidered : Evidence := .unknown
  ethicalOrReligiousConvictionsConsidered : Evidence := .unknown
  personalValuesConsidered : Evidence := .unknown
  deriving Repr

def Presumption.concreteIndicia (f : Presumption) (s : Situation) : Guard :=
  Guard.any (f.indicia.map (·.relevant s.key))

def Presumption.requiredCategoriesConsidered (f : Presumption) : Guard := .all [
  fact examplesId "Frühere Äußerungen wurden geprüft und im einschlägigen Umfang berücksichtigt" f.earlierStatementsConsidered,
  fact examplesId "Ethische oder religiöse Überzeugungen wurden geprüft und einschlägige Befunde berücksichtigt" f.ethicalOrReligiousConvictionsConsidered,
  fact examplesId "Sonstige persönliche Wertvorstellungen wurden geprüft und einschlägige Befunde berücksichtigt" f.personalValuesConsidered]

inductive AlternativeWill where
  | treatmentWish (actual : WillFinding)
  | presumed (estimated : Presumption) (noControllingWishAfterInquiry : Evidence)
  | unknown | disputed
  deriving Repr

structure Review where
  situation : Situation
  directives : DirectiveDossier := {}
  alternative : AlternativeWill := .unknown
  deriving Repr

def Review.fallbackOwed (f : Review) : Guard := .all [
  f.situation.applies alternativeId, f.directives.definitivelyNoApplicable f.situation]

def Review.fallbackDirection (f : Review) (direction : Direction) : Guard := .all [f.fallbackOwed,
  f.situation.applies alternativeId (some direction),
  match f.alternative with
  | .treatmentWish actual => .all [actual.determined f.situation alternativeId, actual.direction.is direction alternativeId]
  | .presumed estimated noControllingWish => .all [
    fact alternativeId "Ein für diese Entscheidung einschlägiger Behandlungswunsch ist nach rechtlich ausreichender Prüfung nicht feststellbar"
      noControllingWish,
    estimated.will.determined f.situation alternativeId,
    estimated.concreteIndicia f.situation, estimated.requiredCategoriesConsidered,
    estimated.will.direction.is direction alternativeId]
  | .unknown => gap alternativeId "Maßgeblicher Behandlungswunsch oder mutmaßlicher Wille ist bestimmt"
  | .disputed => fact alternativeId "Maßgeblicher Behandlungswunsch oder mutmaßlicher Wille ist streitig" .disputed]

def Review.presumptionGrounded (f : Review) : Guard := .all [f.fallbackOwed,
  match f.alternative with
  | .presumed p noControllingWish => .all [
    fact alternativeId "Ein vorrangiger Behandlungswunsch ist nach rechtlich ausreichender Suche nicht feststellbar" noControllingWish,
    p.will.determined f.situation alternativeId, p.concreteIndicia f.situation, p.requiredCategoriesConsidered]
  | .treatmentWish _ => .bottom
  | .unknown => gap concreteId "Anhaltspunkte für den mutmaßlichen Willen sind für diese Entscheidung geprüft"
  | .disputed => fact concreteId "Anhaltspunkte für den mutmaßlichen Willen sind streitig" .disputed]

def Review.findings (f : Review) : List (Branch String) :=
  let s := f.situation
  let docs := f.directives
  let scope := s.key.measure
  let proxySources := match s.role with | .proxy .. => [proxyId] | _ => []
  let findings := docs.records.flatMap fun entry =>
    let d := entry.instrument
    [branch d.document "check-exact-current-applicability" (directiveId :: proxySources)
      "Die hierfür zuständige Person prüft die Anwendbarkeit der Festlegung auf die konkrete aktuelle Situation."
      (entry.needsMatchReview s),
     branch d.document "matched-instrument" (directiveId :: proxySources)
      "Diese einzelne Festlegung trifft auf die aktuelle Lebens- und Behandlungssituation zu." (entry.applicable s)] ++
    (entry.revocations.map fun attempt => branch d.document "effective-informal-revocation" [revocationId]
      "Der Patient hat diese Verfügung formfrei wirksam widerrufen."
      (.all [d.recorded s.key.case, attempt.forDirective d s.key.case]) attempt.event.event.time)
  findings ++
  [branch scope "implement-consent" ([implementationId, diseaseNeutralId] ++ proxySources)
    "Der dokumentierten Einwilligung in genau diese Maßnahme ist rechtlich Geltung zu verschaffen."
    (docs.governs s .consent),
   branch scope "implement-refusal" ([implementationId, diseaseNeutralId] ++ proxySources)
    "Der dokumentierten Untersagung genau dieser Maßnahme ist rechtlich Geltung zu verschaffen."
    (docs.governs s .refuse),
   branch scope "opposed-directive-records" ([implementationId, diseaseNeutralId] ++ proxySources)
    "Mehrere für diese Maßnahme als einschlägig bewertete Dokumente geben entgegengesetzte Anweisungen. Der Belegkonflikt bedarf der Klärung."
    (docs.opposedInstructions s),
   branch scope "ascertain-alternative-will" ([alternativeId, diseaseNeutralId] ++ proxySources)
    "Behandlungswünsche oder mutmaßlicher Wille sind für genau diese Maßnahme zu ermitteln."
    f.fallbackOwed,
   branch scope "grounded-presumed-will" ([alternativeId, concreteId, examplesId] ++ proxySources)
    "Der mutmaßliche Wille ist für die konkrete Entscheidung durch Anhaltspunkte und rechtlich begründete Bewertung festgestellt."
    f.presumptionGrounded,
   branch scope "alternative-will-consent" ([alternativeId, diseaseNeutralId] ++ proxySources)
    "Die Entscheidung zur Einwilligung in die bezeichnete Maßnahme folgt dem belegten Behandlungswunsch oder mutmaßlichen Willen."
    (f.fallbackDirection .consent),
   branch scope "alternative-will-refusal" ([alternativeId, diseaseNeutralId] ++ proxySources)
    "Die Entscheidung zur Untersagung der bezeichneten Maßnahme folgt dem belegten Behandlungswunsch oder mutmaßlichen Willen."
    (f.fallbackDirection .refuse)]

structure Guidance where
  matter : Matter
  suitableSituation : Evidence := .unknown
  request : CaseEvent := {}
  helpScopeLegallyAppropriate : Evidence := .unknown
  deriving Repr

def Guidance.shouldInform (f : Guidance) : Guard := .all [f.matter.covered assistanceId,
  fact assistanceId "Hinweis auf eine Patientenverfügung ist in diesem konkreten Fall rechtlich geeignet" f.suitableSituation]

def Guidance.shouldHelp (f : Guidance) : Guard := .all [f.matter.covered assistanceId,
  f.request.forSubject f.matter.context f.matter.context.person f.matter.question assistanceId
    "Der Betreute erbittet Hilfe bei der Errichtung seiner Patientenverfügung" f.matter.context.asOf,
  f.request.forRecipient f.matter.office.order.holder assistanceId,
  fact assistanceId "Bezeichnete Unterstützung betrifft Wunsch und sachlichen Umfang der Errichtung" f.helpScopeLegallyAppropriate]

def Guidance.findings (f : Guidance) : List (Branch String) :=
  [branch f.matter.question "should-inform" [assistanceId]
    "In diesem geeigneten Fall soll auf die Möglichkeit einer Patientenverfügung hingewiesen werden." f.shouldInform,
   branch f.matter.question "should-assist-on-request" [assistanceId]
    "Auf Wunsch des Betreuten soll bei der Errichtung unterstützt werden." f.shouldHelp]

inductive ConditionKind where
  | creation | production | different | unknown | disputed
  deriving BEq, Repr

def ConditionKind.is (observed expected : ConditionKind) (source : String) : Guard :=
  fact source "Voraussetzung ist genau die bezeichnete gesetzliche Art der Forderung"
    (match observed with | .unknown => .unknown | .disputed => .disputed | result => if result == expected then .yes else .no)

structure RequestedCondition where
  subject : String
  person : String
  demander : String
  identifiedRequirement : String
  kind : ConditionKind
  creationDutyAsserted : Evidence := .unknown
  contractActuallyDependsOnIt : Evidence := .unknown
  deriving Repr

def RequestedCondition.identified (f : RequestedCondition) : Guard := .check
  "Person, andere Seite und konkret bezeichnete Forderung oder Bedingung sind identifiziert"
  (!f.subject.isEmpty && !f.person.isEmpty && !f.demander.isEmpty && !f.identifiedRequirement.isEmpty)

def RequestedCondition.cannotObligeCreation (f : RequestedCondition) : Guard := .all [f.identified,
  f.kind.is .creation noCreationDutyId,
  fact noCreationDutyId "Die bezeichnete Person soll zu genau dieser Errichtung verpflichtet werden" f.creationDutyAsserted]

def RequestedCondition.cannotConditionContract (f : RequestedCondition) : Guard := .all [f.identified,
  .any [f.kind.is .creation noConditionId, f.kind.is .production noConditionId],
  fact noConditionId "Errichtung oder Vorlage wird für diesen Vertrag tatsächlich zur Abschlussbedingung gemacht"
    f.contractActuallyDependsOnIt]

def RequestedCondition.findings (f : RequestedCondition) : List (Branch String) :=
  [branch f.subject "cannot-impose-creation-duty" [noCreationDutyId]
    "Die bezeichnete Person kann zur Errichtung der Patientenverfügung nicht verpflichtet werden." f.cannotObligeCreation,
   branch f.subject "cannot-condition-contract-on-directive" [noConditionId]
    "Der Vertragsschluss darf nicht von dieser Errichtung oder Vorlage abhängig gemacht werden." f.cannotConditionContract]

namespace Examples

private def ctx : CaseRef := ⟨"Betreuungsakte P22", "Noa", 105⟩
private def court := "Betreuungsgericht B"
private def carer := "Jan"
private def proxy := "Ari"
private def area : Area := .ordinary "Entscheidung über bezeichnete Gesundheitsangelegenheit"
private def measure := "Maßnahme M22"
private def key : DecisionKey := ⟨ctx, measure, "Aktuelle Situation S4", .treatment⟩
private def event (name actor recipient subject : String) (time : Tick) : CaseEvent :=
  ⟨ctx.docket, ctx.person, name, actor, recipient, subject, Event.known time, .yes⟩
private def office : AdultCareAppointment.Scope.Facts :=
  let ref := "BESTELLUNG B9"
  let o : AdultCareAppointment.CourtOrder := {
    context := ctx, court := court, reference := ref, holder := carer,
    issued := event "ERLASS B9" court "Akte" ref 22, appointsThisHolderInThisCase := .yes,
    notice := .ordinary (event "BEKANNTGABE B9" court carer ref 31) }
  { order := o, assignments := [⟨area, .yes, .no⟩], completeAssignmentList := .yes,
    effectBasis := .ordinary ⟨{ ctx with asOf := 22 }, court, ref, o.issued.eventId, some 42, .yes⟩,
    stillOperativeInThisCase := .yes }
private def matter : Matter := ⟨office, area, measure, "", .yes⟩
private def current : Situation := ⟨key, .carer matter, .yes, "Dokumentierte frühe Erkrankungsphase im synthetischen Fall"⟩
private def sameOtherPhase : Situation := { current with diseaseAndStageForDescription := "Andere Erkrankung und spätere Phase" }
private def documentA : Directive := ⟨"Patientenverfügung PV3", "Festlegung C4",
  event "ERRICHTUNG PV3" ctx.person "Akte" "Patientenverfügung PV3" 18, .refuse, .yes, .yes, .yes, .yes, .yes, .yes⟩
private def recordA : DirectiveRecord := ⟨documentA, [], .yes, some ⟨documentA.key, documentA.clause, key, .yes⟩⟩
private def actual : Review := ⟨current, ⟨[recordA], .yes⟩, .unknown⟩
private def differentPhase : Review := { actual with situation := sameOtherPhase }
private def documentB : Directive := { documentA with
  document := "Patientenverfügung PV4", clause := "Festlegung E5", direction := .consent,
  made := event "ERRICHTUNG PV4" ctx.person "Akte" "Patientenverfügung PV4" 21 }
private def recordB : DirectiveRecord := ⟨documentB, [], .yes, some ⟨documentB.key, documentB.clause, key, .yes⟩⟩
private def opposed : Review := { actual with directives := ⟨[recordA, recordB], .yes⟩ }
private def otherSituation : DirectiveRecord := { recordA with
  matchFinding := some ⟨documentA.key, documentA.clause, { key with situation := "Andere Situation S7" }, .yes⟩ }
private def wrongClause : DirectiveRecord := { recordA with
  matchFinding := some ⟨documentA.key, "Fremde Festlegung", key, .yes⟩ }
private def objectiveNonMatch : DirectiveRecord := { recordA with matchFinding := some ⟨documentA.key, documentA.clause, key, .no⟩ }
private def revokedAt (time : Tick) : Revocation := ⟨documentA.key,
  event "WIDERRUF PV3" ctx.person "Akte" documentA.document time, .yes, .yes⟩
private def revoked : DirectiveRecord := { recordA with revocations := [revokedAt 73] }
private def premature : DirectiveRecord := { recordA with revocations := [revokedAt 14] }
private def future : DirectiveRecord := { recordA with revocations := [revokedAt 119] }
private def wrongDocument : DirectiveRecord := { recordA with
  revocations := [{ revokedAt 73 with instrument := documentB.key }] }
private def knownPresent : WillFinding := ⟨key, event "WUNSCH W2" carer "Akte" measure 81, .consent, .yes⟩
private def alternativeWish : Review := ⟨current, ⟨[objectiveNonMatch], .yes⟩, .treatmentWish knownPresent⟩
private def grounded := Presumption.mk { knownPresent with direction := .refuse }
  [⟨"Konkrete Äußerung A1", key, .previousExpression, .yes⟩,
   ⟨"Rechtlich zugeordnete Wertvorstellung A5", key, .personalValues, .yes⟩] .yes .yes .yes
private def onlyPresumed : Review := ⟨current, ⟨[], .yes⟩, .presumed grounded .yes⟩
private def presumedAfterRevocation : Review := { onlyPresumed with directives := ⟨[revoked], .yes⟩ }
private def notEnoughForPresumed : Review := { onlyPresumed with
  alternative := .presumed { grounded with indicia := [] } .yes }
private def potentialOtherDirective : Review := { presumedAfterRevocation with directives := ⟨[revoked], .unknown⟩ }
private def wrongSituationReview : Review := { alternativeWish with directives := ⟨[otherSituation], .yes⟩ }
private def unclosedRevocations : Review := { actual with directives := ⟨[{ recordA with revocationsReviewed := .unknown }], .yes⟩ }
private def casePower : Power := ⟨ctx, proxy, "VOLLMACHT V6", event "ERTEILUNG V6" ctx.person proxy "VOLLMACHT V6" 44, .yes⟩
private def proxySituation (check : ProxyReview) : Situation := { current with role := .proxy casePower check .yes }
private def ordinaryProxy : Review := { actual with situation := proxySituation (.ordinary .yes) }
private def special (kind : AdultCarePowerOversight.Form.Decision) : AdultCarePowerOversight.Form.Review :=
  ⟨casePower, kind, measure, .yes, some ⟨casePower, .yes, [kind], .yes⟩⟩
private def correctSpecial : Review := { actual with situation := proxySituation (.special (special .withholdConsent1829)) }
private def oppositeSpecial : Review := { actual with situation := proxySituation (.special (special .grantConsent1829)) }
private def differentSpecial : Review := { actual with situation := proxySituation (.special (special .accommodation1831)) }
private def wrongSpecialMeasure : Review := { actual with situation := proxySituation (.special {
  special .withholdConsent1829 with measure := "Weitere Maßnahme M77" }) }
private def wishesSupport : Guidance := ⟨matter, .yes, event "ERSUCHEN U8" ctx.person carer measure 89, .yes⟩
private def contractCondition : RequestedCondition := ⟨"Vertrag C4", ctx.person, "Anbieter K", "Klausel A1", .creation, .yes, .yes⟩
private def productionCondition : RequestedCondition := { contractCondition with kind := .production, creationDutyAsserted := .no }
private def ordinaryRequirement : RequestedCondition := { contractCondition with kind := .different }

private def yes (g : Guard) : Prop := g.established = true
private def no (g : Guard) : Prop := g.established false = true
private def openBy (g : Guard) : Prop := g.established = false ∧ g.established false = false
private instance (g : Guard) : Decidable (yes g) := inferInstanceAs (Decidable (g.established = true))
private instance (g : Guard) : Decidable (no g) := inferInstanceAs (Decidable (g.established false = true))
private instance (g : Guard) : Decidable (openBy g) := inferInstanceAs (Decidable (g.established = false ∧ g.established false = false))

theorem enforceable_directive_uses_current_and_then_present_capacity_and_exact_match :
  yes (recordA.needsMatchReview current) ∧ yes (actual.directives.governs current .refuse) ∧
  yes (differentPhase.directives.governs sameOtherPhase .refuse) ∧
  no (recordA.applicable { current with unableToConsentNow := .no }) ∧
  no (({ recordA with instrument := { documentA with capableAtMaking := .no } } : DirectiveRecord).applicable current) ∧
  no (({ recordA with instrument := { documentA with notImmediatelyImminentAtMaking := .no } } : DirectiveRecord).applicable current) ∧
  openBy (otherSituation.applicable current) ∧ openBy (wrongClause.applicable current) ∧
  yes (opposed.directives.opposedInstructions current) ∧ no (opposed.directives.governs current .refuse) ∧
  no (opposed.directives.governs current .consent) := by decide

theorem revocation_is_form_free_document_specific_and_assessed_in_time :
  yes (revoked.revoked key) ∧ no (revoked.applicable current) ∧
  yes (wrongDocument.applicable current) ∧ yes (future.applicable current) ∧
  openBy (premature.revoked key) ∧ openBy (premature.applicable current) ∧
  openBy (unclosedRevocations.directives.governs current .refuse) ∧
  yes presumedAfterRevocation.fallbackOwed ∧ openBy potentialOtherDirective.fallbackOwed := by decide

theorem alternative_will_needs_an_established_gap_and_concrete_evidence :
  yes alternativeWish.fallbackOwed ∧ yes (alternativeWish.fallbackDirection .consent) ∧
  no (alternativeWish.fallbackDirection .refuse) ∧ no actual.fallbackOwed ∧
  yes onlyPresumed.presumptionGrounded ∧ yes (onlyPresumed.fallbackDirection .refuse) ∧
  no notEnoughForPresumed.presumptionGrounded ∧ openBy wrongSituationReview.fallbackOwed ∧
  no ({ onlyPresumed with alternative := .presumed grounded .no } : Review).presumptionGrounded ∧
  openBy ({ onlyPresumed with alternative := .presumed { grounded with personalValuesConsidered := .unknown } .yes } : Review).presumptionGrounded := by decide

theorem proxy_and_contract_terms_keep_their_own_scope :
  yes (ordinaryProxy.directives.governs ordinaryProxy.situation .refuse) ∧
  yes (correctSpecial.directives.governs correctSpecial.situation .refuse) ∧
  no (oppositeSpecial.directives.governs oppositeSpecial.situation .refuse) ∧
  no (differentSpecial.directives.governs differentSpecial.situation .refuse) ∧
  openBy (wrongSpecialMeasure.directives.governs wrongSpecialMeasure.situation .refuse) ∧
  yes wishesSupport.shouldInform ∧ yes wishesSupport.shouldHelp ∧
  openBy ({ wishesSupport with request := {} } : Guidance).shouldHelp ∧
  yes contractCondition.cannotObligeCreation ∧ yes contractCondition.cannotConditionContract ∧
  no productionCondition.cannotObligeCreation ∧ yes productionCondition.cannotConditionContract ∧
  no ordinaryRequirement.cannotConditionContract := by decide

private def caseRow (id description : String) (findings : List (Branch String))
    (issues : List String := []) : PackageCase := ⟨"PATIENTENVERFUEGUNG-" ++ id, description, findings, some ctx.asOf, [], issues⟩

def cases : List PackageCase := [
  caseRow "EXACT-APPLICABLE-DIRECTIVE" "Schriftliche Festlegung t18 bei Volljährigkeit und Einwilligungsfähigkeit. Die bezeichnete Maßnahme stand damals nicht unmittelbar bevor. Bei aktueller Einwilligungsunfähigkeit passt die Festlegung rechtlich genau auf die geprüfte Situation."
    actual.findings,
  caseRow "SAME-WILL-IN-OTHER-DISEASE-AND-STAGE" "Art und Stadium der Erkrankung unterscheiden sich. Der für die konkrete Lebens- und Behandlungssituation bejahte rechtliche Maßstab bleibt belegt."
    differentPhase.findings,
  caseRow "CURRENT-CAPACITY" "Die betroffene Person ist in der aktuellen Entscheidung einwilligungsfähig."
    ({ actual with situation := { current with unableToConsentNow := .no } } : Review).findings,
  caseRow "OPPOSED-DIRECTIVES" "Zwei Festlegungen werden als formal wirksam und für dieselbe aktuelle Entscheidung einschlägig behauptet, weisen aber in entgegengesetzte Richtungen."
    opposed.findings ["Vorrang und Fortgeltung widersprechender Festlegungen bedürfen der Sachverhaltsklärung und rechtlichen Einordnung."],
  caseRow "WRONG-SITUATION" "Die vorgelegte Einordnung der Festlegung betrifft eine andere Lebens- und Behandlungssituation. Der aktuelle Befund bleibt offen."
    wrongSituationReview.findings,
  caseRow "INFORMAL-REVOCATION" "Die betroffene Person widerruft ihre Patientenverfügung bei t73 formfrei und eindeutig. Es ist keine weitere einschlägige Verfügung festgestellt."
    presumedAfterRevocation.findings,
  caseRow "FOREIGN-DOCUMENT-REVOCATION" "Der Widerruf von t73 ist als Erklärung zu einem anderen Dokument belegt."
    ({ actual with directives := ⟨[wrongDocument], .yes⟩ } : Review).findings,
  caseRow "PURPORTED-REVOCATION-BEFORE-MAKING" "Der angebliche Widerruf bezeichnet dasselbe Dokument, ist aber vor dessen Errichtung datiert."
    ({ actual with directives := ⟨[premature], .yes⟩ } : Review).findings,
  caseRow "REVOCATION-DOSSIER-INCOMPLETE" "Die Festlegung wurde als passend eingeordnet. Mögliche Widerrufe dieses Dokuments sind noch nicht vollständig geprüft."
    unclosedRevocations.findings,
  caseRow "NONMATCHING-DIRECTIVE-AND-MEASURE-WISH" "Eine Verfügung besteht, trifft aber nach Prüfung auf die konkrete Situation nicht zu. Ein festgestellter Behandlungswunsch befürwortet diese Maßnahme."
    alternativeWish.findings,
  caseRow "NO-DIRECTIVE-PRESUMED-WILL" "Die Prüfung findet keine einschlägige Verfügung oder maßgeblichen Behandlungswunsch. Konkrete Äußerung und Wertvorstellung stützen den rechtlich eingeordneten mutmaßlichen Willen."
    onlyPresumed.findings,
  caseRow "NO-CONCRETE-INDICIA" "Eine Verfügung und ein feststellbarer Behandlungswunsch fehlen. Für den bezeichneten mutmaßlichen Willen wurde kein einschlägiger konkreter Anhaltspunkt vorgelegt."
    notEnoughForPresumed.findings,
  caseRow "INCOMPLETE-SEARCH-FOR-OTHER-DIRECTIVE" "Ein wirksamer Widerruf ist festgestellt. Die Suche nach anderen Verfügungen dauert noch an."
    potentialOtherDirective.findings,
  caseRow "AUTHORIZED-PROXY" "Der rechtlich ausreichend bevollmächtigten Person obliegt die Prüfung für diese Maßnahme im entsprechenden Anwendungsbereich."
    ordinaryProxy.findings,
  caseRow "SPECIAL-PROXY-CORRECT-DIRECTION" "Die besondere schriftliche Vollmacht erfasst gerade die konkreten Anforderungen der medizinischen Entscheidungsrichtung."
    correctSpecial.findings,
  caseRow "SPECIAL-PROXY-DIFFERENT-DIRECTION" "Die Zulassung zur Einwilligung in die medizinische Maßnahme deckt nach dem vorgelegten besonderen Befund die rechtlich eigenständige Untersagung nicht."
    oppositeSpecial.findings,
  caseRow "SUITABLE-GUIDANCE-AND-EXPRESS-REQUEST" "Ein geeigneter Fall und eigenes Ersuchen der betreuten Person beim zuständigen Betreuer bei t89 sind belegt."
    wishesSupport.findings,
  caseRow "GUIDANCE-REQUEST-OPEN" "Der Betreuer soll im vorliegenden geeigneten Fall informieren. Ein Ersuchen um Unterstützung bei der Errichtung wurde bislang nicht aufgeklärt."
    ({ wishesSupport with request := {} } : Guidance).findings,
  caseRow "CREATION-OBLIGATION-AND-CONTRACT-CONDITION" "Ein Anbieter fordert die Errichtung einer Patientenverfügung und macht davon den Abschluss des bezeichneten Vertrags abhängig."
    contractCondition.findings,
  caseRow "PRODUCTION-CONDITION" "Die vertragliche Bedingung betrifft die Vorlage einer bestehenden Patientenverfügung."
    productionCondition.findings,
  caseRow "UNRELATED-CONTRACT-CONDITION" "Der rechtlich bestimmte Vertragsgegenstand macht weder Errichtung noch Vorlage zur Bedingung."
    ordinaryRequirement.findings]

end Examples

def package : Package := ⟨"adult-care-patient-directives", "Patientenverfügung und alternativer Patientenwille nach § 1827 BGB", Examples.cases⟩

end GermanLegalLean.BGB.AdultCarePatientDirectives
