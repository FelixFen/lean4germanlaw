import GermanLegalLean.Statutes.BGB.PerformanceBreach
import GermanLegalLean.Statutes.BGB.TestamentaryDesignations

namespace GermanLegalLean.BGB.TestamentDelivery

open InheritanceAcceptance (Observed)
open PerformanceBreach (Occurrence Record)
open TestamentaryDesignations (Will)

abbrev privateDeliverySource := "bgb.2259.1.1.possessor-outside-special-official-custody-delivers-promptly-after-learning-of-death"
abbrev authorityDeliverySource := "bgb.2259.2.1.noncourt-authority-delivers-officially-stored-will-after-death"
abbrev courtInitiativeSource := "bgb.2259.2.2.probate-court-arranges-delivery-after-learning-of-the-will"
abbrev refusalSource := "bgb.2263.1.nullity-of-instruction-barring-prompt-opening-after-death"

private def fact (source label : String) (e : Evidence) : Guard := .fact label e [source]
private def gap (source label : String) : Guard := fact source label .unknown
private def emit (id subject outcome source : String) (g : Guard) (time : Option Tick := none) : Branch String :=
  ⟨id,[source],subject,outcome,g,if g.established then time else none⟩

private def distinct (first second : Occurrence) (source : String) : Guard :=
  if first.name == second.name && first.established == .yes && second.established == .yes then
    fact source "Gesondert festgestellte tatsächliche Vorgänge tragen dieselbe Ereigniskennung" .disputed
  else .check "Die Ereignisse sind separat bezeichnet" (first.name != second.name)

structure Dossier where
  will : Will
  document : String
  probateCourt : String
  thisDocumentIsTheConcreteTestament : Evidence := .unknown
  competentProbateCourt : Evidence := .unknown
  deriving Repr

def Dossier.documentBound (d : Dossier) (source : String) : Guard := .all [
  d.will.review.guard,
  .check "Erblasser, Testament und konkret zu prüfende Urkunde sind bezeichnet"
    (!d.will.testator.isEmpty && !d.will.id.isEmpty && !d.document.isEmpty),
  fact source "Die bezeichnete Urkunde enthält gerade dieses Testament" d.thisDocumentIsTheConcreteTestament]

def Dossier.deliveryScope (d : Dossier) (source : String) : Guard := .all [d.documentBound source,
  .check "Für die Ablieferung ist ein bestimmtes Nachlassgericht bezeichnet" !d.probateCourt.isEmpty,
  fact source "Die rechtliche Zuständigkeit des bezeichneten Nachlassgerichts für den Vorgang ist bestimmt"
    d.competentProbateCourt]

structure DeathReport where
  person : String
  death : Occurrence
  legallyRelevantDeathEstablished : Evidence := .unknown
  deriving Repr

def DeathReport.bound (m : DeathReport) (d : Dossier) (source : String) : Guard := .all [
  .check "Der festgestellte Todesfall betrifft den Erblasser" (m.person == d.will.testator && !m.death.name.isEmpty),
  m.death.observed d.will.review.asOf "Festgestellter Todesfall" [source],
  (match d.will.executed.time with
   | some t =>
     if m.death.atTime < t && d.will.executed.occurred == .yes then
       fact source "Die positiv festgestellte Errichtung liegt nach dem ebenfalls belegten Tod dieses Erblassers" .disputed
     else .top
   | none => .top),
  fact source "Der Tod wird für diese Ablieferungsfrage als maßgeblicher Erbfall behandelt" m.legallyRelevantDeathEstablished]

structure HoldingAtDeathNotice where
  person : String
  testament : String
  document : String
  knowledgeOfDeath : Occurrence
  tookPossession : Occurrence
  knewOfThisTestatorsDeath : Evidence := .unknown
  heldTheTestamentWhenDutyConditionsCoincide : Evidence := .unknown
  inSpecialOfficialCustodyAtRelevantTime : Evidence := .unknown
  deriving Repr

def HoldingAtDeathNotice.start (h : HoldingAtDeathNotice) : Tick :=
  max h.knowledgeOfDeath.atTime h.tookPossession.atTime

def HoldingAtDeathNotice.duty (h : HoldingAtDeathNotice) (d : Dossier) (death : DeathReport) : Guard :=
  let source := privateDeliverySource
  .all [d.deliveryScope source,death.bound d source,
    .check "Kenntnis, Besitz, Testament und Urkunde betreffen dieselbe Ablieferungsfrage"
      (!h.person.isEmpty && h.testament == d.will.id && h.document == d.document &&
        !h.knowledgeOfDeath.name.isEmpty && !h.tookPossession.name.isEmpty),
    distinct death.death h.knowledgeOfDeath source,
    distinct h.knowledgeOfDeath h.tookPossession source,
    h.knowledgeOfDeath.observed d.will.review.asOf "Tatsächlicher Zeitpunkt dieser Todesnachricht" [source],
    h.tookPossession.observed d.will.review.asOf "Belegter Erwerb des Besitzes gerade dieser Urkunde" [source],
    .check "Der Besitzende hat die maßgebliche Kenntnis nach dem Todesfall erlangt"
      (death.death.atTime ≤ h.knowledgeOfDeath.atTime),
    fact source "Der Besitzende kennt den Tod gerade dieses Erblassers" h.knewOfThisTestatorsDeath,
    fact source "Der bezeichnete Besitzer hält die Urkunde noch, wenn Besitz und Todeskenntnis erstmals zusammentreffen"
      h.heldTheTestamentWhenDutyConditionsCoincide,
    .deny (fact source "Die bezeichnete Urkunde befindet sich in besonderer amtlicher Verwahrung"
      h.inSpecialOfficialCustodyAtRelevantTime)]

structure DeliveredOriginal where
  document : String
  actor : String
  recipient : String
  delivered : Occurrence
  originalActuallyReceived : Evidence := .unknown
  promptlyWithoutCulpableDelay : Evidence := .unknown
  deriving Repr

def DeliveredOriginal.received (g : DeliveredOriginal) (d : Dossier) (actor : String) (source : String) : Guard := .all [
  d.deliveryScope source,
  .check "Ablieferung betrifft die genau bezeichnete Urkunde, ihren Besitzer und das zuständige Nachlassgericht"
    (g.document == d.document && g.recipient == d.probateCourt && g.actor == actor && !g.delivered.name.isEmpty),
  g.delivered.observed d.will.review.asOf "Tatsächliche Ablieferung an das Nachlassgericht" [source],
  fact source "Die bezeichnete Urkunde ist tatsächlich im zuständigen Nachlassgericht eingegangen" g.originalActuallyReceived]

def HoldingAtDeathNotice.promptCompliance (h : HoldingAtDeathNotice) (d : Dossier) (death : DeathReport)
    (delivered : DeliveredOriginal) : Guard :=
  let source := privateDeliverySource
  .all [h.duty d death,delivered.received d h.person source,
    distinct h.knowledgeOfDeath delivered.delivered source,
    distinct h.tookPossession delivered.delivered source,
    .check "Die konkret geprüfte Ablieferung erfolgte nach dem Zusammentreffen von Besitz und Todeskenntnis"
      (h.start ≤ delivered.delivered.atTime),
    fact source "Die tatsächliche Ablieferung geschah in diesem Einzelfall unverzüglich" delivered.promptlyWithoutCulpableDelay]

def HoldingAtDeathNotice.findings (h : HoldingAtDeathNotice) (d : Dossier) (death : DeathReport)
    (delivery : Record DeliveredOriginal := {}) : List (Branch String) :=
  let source := privateDeliverySource
  let t := delivery.selected.map (·.delivered.atTime)
  [emit "2259-private-possessor-owes-prompt-delivery-after-learning-of-the-death" d.document
     "Der bezeichnete Besitzer ist ab dem Zusammentreffen von Besitz und Todeskenntnis zur unverzüglichen Ablieferung an das Nachlassgericht verpflichtet."
     source (h.duty d death) (some h.start),
   emit "2259-the-private-possessor-delivered-the-concrete-original" d.document
     "Das Nachlassgericht hat die bezeichnete Urkunde tatsächlich vom Besitzer erhalten."
     source (delivery.guard "Tatsächliche Ablieferung durch den Besitzer" [source] (·.received d h.person source)) t,
   emit "2259-the-private-possessor-performed-the-prompt-delivery-duty" d.document
     "Der Besitzer hat seine Ablieferungspflicht nachgewiesen unverzüglich erfüllt."
     source (.all [h.duty d death,delivery.guard "Unverzügliche Ablieferung durch den verpflichteten Besitzer" [source]
       (h.promptCompliance d death)]) t]

inductive PublicCustodianKind where
  | administrativeAuthority (provenNotCourt : Evidence)
  | court | unknown | disputed
  deriving Repr

structure OfficialStorage where
  institution : String
  custodialKind : PublicCustodianKind
  testament : String
  document : String
  enteredCustody : Occurrence
  officiallyStoredAtRelevantTime : Evidence := .unknown
  deriving Repr

def OfficialStorage.nonCourt (s : OfficialStorage) (d : Dossier) : Guard :=
  let source := authorityDeliverySource
  .all [d.deliveryScope source,
    .check "Behörde, Testament und amtlich verwahrte Urkunde sind dieser Akte zugeordnet"
      (!s.institution.isEmpty && s.testament == d.will.id && s.document == d.document && !s.enteredCustody.name.isEmpty),
    s.enteredCustody.observed d.will.review.asOf "Aufnahme genau dieser Urkunde in amtliche Verwahrung" [source],
    fact source "Diese Urkunde befindet sich bei der bezeichneten Stelle in amtlicher Verwahrung" s.officiallyStoredAtRelevantTime,
    match s.custodialKind with
    | .administrativeAuthority proved =>
      if s.institution == d.probateCourt && proved == .yes && d.competentProbateCourt == .yes then
        fact source "Dieselbe bezeichnete Stelle ist zugleich als Nachlassgericht und als Nichtgericht positiv festgestellt" .disputed
      else fact source "Die amtlich verwahrende Stelle ist eine Behörde, die kein Gericht ist" proved
    | .court => .bottom
    | .unknown => gap source "Einordnung der amtlich verwahrenden Stelle"
    | .disputed => fact source "Gerichtliche oder sonstige behördliche amtliche Verwahrung ist streitig" .disputed]

def OfficialStorage.duty (s : OfficialStorage) (d : Dossier) (death : DeathReport) : Guard := .all [
  s.nonCourt d,death.bound d authorityDeliverySource,
  distinct s.enteredCustody death.death authorityDeliverySource]

structure CourtKnowledge where
  court : String
  testament : String
  document : String
  learned : Occurrence
  courtKnowsAboutThisWill : Evidence := .unknown
  deriving Repr

def CourtKnowledge.mustArrange (k : CourtKnowledge) (d : Dossier) (s : OfficialStorage) (death : DeathReport) : Guard :=
  let source := courtInitiativeSource
  .all [s.duty d death,
    .check "Konkrete Kenntnis des Nachlassgerichts ist genau diesem Testament zugeordnet"
      (k.court == d.probateCourt && k.testament == d.will.id && k.document == d.document && !k.learned.name.isEmpty),
    distinct death.death k.learned source,
    k.learned.observed d.will.review.asOf "Tatsächliche gerichtlich erlangte Kenntnis vom Testament" [source],
    fact source "Das zuständige Nachlassgericht hat von gerade diesem Testament Kenntnis erlangt" k.courtKnowsAboutThisWill]

structure Arrangement where
  court : String
  authority : String
  original : String
  initiated : Occurrence
  concreteStepForTransferIsEstablished : Evidence := .unknown
  deriving Repr

def Arrangement.arranged (a : Arrangement) (d : Dossier) (s : OfficialStorage) (death : DeathReport) (k : CourtKnowledge) : Guard :=
  let source := courtInitiativeSource
  .all [k.mustArrange d s death,
    .check "Das Nachlassgericht veranlasst die Ablieferung derselben Urkunde bei der verwahrenden Behörde"
      (a.court == d.probateCourt && a.authority == s.institution && a.original == d.document && !a.initiated.name.isEmpty),
    a.initiated.observed d.will.review.asOf "Abgabe der konkret zugeordneten gerichtlichen Veranlassung" [source],
    distinct k.learned a.initiated source,
    .check "Gerichtliche Veranlassung folgt auf die pflichtbegründenden Umstände"
      (max (max death.death.atTime s.enteredCustody.atTime) k.learned.atTime ≤ a.initiated.atTime),
    fact source "Die Handlung ist rechtlich ein konkretes Veranlassen dieser Ablieferung durch das Nachlassgericht"
      a.concreteStepForTransferIsEstablished]

def OfficialStorage.findings (s : OfficialStorage) (d : Dossier) (death : DeathReport)
    (learned : CourtKnowledge) (arrangement : Record Arrangement := {})
    (delivery : Record DeliveredOriginal := {}) : List (Branch String) :=
  let obligation := max death.death.atTime s.enteredCustody.atTime
  let jurisdiction := max obligation learned.learned.atTime
  [emit "2259-noncourt-authority-owes-delivery-from-its-official-custody" d.document
     "Die amtlich verwahrende Behörde ist nach dem Tod des Erblassers zur Ablieferung an das Nachlassgericht verpflichtet."
     authorityDeliverySource (s.duty d death) (some obligation),
   emit "2259-delivery-from-noncourt-official-custody-is-established" d.document
     "Die zuständige Behörde hat die bezeichnete Urkunde aus amtlicher Verwahrung tatsächlich an das Nachlassgericht abgeliefert."
     authorityDeliverySource (.all [s.duty d death,
       delivery.guard "Tatsächliche Ablieferung der amtlich verwahrten Urkunde" [authorityDeliverySource]
         (fun delivered => .all [delivered.received d s.institution authorityDeliverySource,
           distinct death.death delivered.delivered authorityDeliverySource,
           .check "Ablieferung ist im Zeitraum der Ablieferungspflicht geschehen"
             (obligation ≤ delivered.delivered.atTime)])]) (delivery.selected.map (·.delivered.atTime)),
   emit "2259-probate-court-must-arrange-delivery-from-the-authority" d.document
     "Das zuständige Nachlassgericht muss die Ablieferung veranlassen, da es Kenntnis vom konkret amtlich verwahrten Testament hat."
     courtInitiativeSource (learned.mustArrange d s death) (some jurisdiction),
   emit "2259-probate-court-actually-arranged-the-concrete-delivery" d.document
     "Das Nachlassgericht hat die Ablieferung dieser Urkunde tatsächlich veranlasst."
     courtInitiativeSource
     (.all [learned.mustArrange d s death,
       arrangement.guard "Veranlassung genau dieser Ablieferung" [courtInitiativeSource] (·.arranged d s death learned)])
     (arrangement.selected.map (·.initiated.atTime))]

inductive OpeningInstruction where
  | neverOpen (established : Evidence)
  | forbidsPromptOpeningAfterDeath (establishedLegalEffect : Evidence)
  | allowsPromptOpening (established : Evidence)
  | unknown | disputed
  deriving Repr

def OpeningInstruction.prohibits (direction : OpeningInstruction) : Guard :=
  match direction with
  | .neverOpen proved => fact refusalSource "Die testamentarische Anordnung verbietet die Eröffnung uneingeschränkt" proved
  | .forbidsPromptOpeningAfterDeath proved =>
    fact refusalSource "Die Anordnung verbietet rechtlich gerade die alsbaldige Eröffnung nach dem Tod" proved
  | .allowsPromptOpening proved =>
    .deny (fact refusalSource "Die konkret geprüfte Anordnung lässt die alsbaldige Eröffnung nach dem Tod zu"
      (if proved == .no then .unknown else proved))
  | .unknown => gap refusalSource "Ob die konkrete Anordnung eine alsbaldige Eröffnung ausschließt"
  | .disputed => fact refusalSource "Reichweite der Anordnung für die Eröffnung ist streitig" .disputed

structure OpeningRestriction where
  testament : String
  testator : String
  order : String
  placedByTestatorInThisWill : Evidence := .unknown
  instruction : OpeningInstruction
  deriving Repr

def OpeningRestriction.void (r : OpeningRestriction) (d : Dossier) : Guard := .all [
  d.documentBound refusalSource,
  .check "Eröffnungsanordnung und anordnender Erblasser beziehen sich auf dieses Testament"
    (r.testament == d.will.id && r.testator == d.will.testator && !r.order.isEmpty),
  fact refusalSource "Der Erblasser hat genau diese testamentarische Anordnung getroffen" r.placedByTestatorInThisWill,
  r.instruction.prohibits]

def OpeningRestriction.finding (r : OpeningRestriction) (d : Dossier) : Branch String :=
  emit "2263-specific-prohibition-of-prompt-opening-after-death-is-void" (d.document ++ " · " ++ r.order)
    "Die konkret geprüfte Anordnung, die eine alsbaldige Eröffnung nach dem Tod verbietet, ist nichtig."
    refusalSource (r.void d) d.will.executed.time

namespace Examples

private def w : Will := ⟨⟨"Ablieferungsakte 26C","Testament bei einem Besitzer oder einer Behörde",965,.yes⟩,
  "Testament F14","Klara Otten",Observed.at 340⟩
private def d : Dossier := ⟨w,"Urschrift F14b","Nachlassgericht Northeim",.yes,.yes⟩
private def death : DeathReport := ⟨w.testator,⟨"Belegter Erbfall G3",730,.yes⟩,.yes⟩
private def h : HoldingAtDeathNotice := ⟨"Berit Wendt",w.id,d.document,⟨"Todeskenntnis K4",755,.yes⟩,
  ⟨"Besitzaufnahme A8",730,.yes⟩,.yes,.yes,.no⟩
private def laterPossession : HoldingAtDeathNotice := {h with tookPossession.atTime := 760}
private def delivered : DeliveredOriginal := ⟨d.document,h.person,d.probateCourt,⟨"Eingang E5",772,.yes⟩,.yes,.yes⟩
private def agency : OfficialStorage := ⟨"Kommunalarchiv Hatten",.administrativeAuthority .yes,w.id,d.document,
  ⟨"Amtliche Aufnahme M9",680,.yes⟩,.yes⟩
private def knowledge : CourtKnowledge := ⟨d.probateCourt,w.id,d.document,⟨"Testamentsnachricht J1",770,.yes⟩,.yes⟩
private def initiative : Arrangement := ⟨d.probateCourt,agency.institution,d.document,⟨"Gerichtliches Ersuchen E7",831,.yes⟩,.yes⟩
private def agencyDelivery := {delivered with actor := agency.institution,delivered := ⟨"Ablieferung vom Archiv N5",912,.yes⟩}
private def prohibited : OpeningRestriction := ⟨w.id,w.testator,"Eröffnungsanordnung N5",.yes,.neverOpen .yes⟩
private def closed (a : α) : Record α := ⟨some a,.yes⟩
private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

set_option maxRecDepth 18000
set_option maxHeartbeats 37000000

theorem knowledge_custody_and_prompt_fulfilment_are_independently_relevant :
    (h.duty d death).established && (h.promptCompliance d death delivered).established &&
    laterPossession.start == 760 && (laterPossession.duty d death).established &&
    ({h with knowledgeOfDeath.established := .no}.duty d death).established false &&
    ({h with inSpecialOfficialCustodyAtRelevantTime := .yes}.duty d death).established false &&
    (h.promptCompliance d death {delivered with promptlyWithoutCulpableDelay := .no}).established false &&
    openGuard (h.promptCompliance d death {delivered with promptlyWithoutCulpableDelay := .unknown}) &&
    (h.promptCompliance d death {delivered with recipient := "Anderes Gericht"}).established false := by decide

theorem an_agency_duty_does_not_require_court_knowledge_but_the_court_has_own_duty :
    (agency.duty d death).established &&
    openGuard ({knowledge with courtKnowsAboutThisWill := .unknown}.mustArrange d agency death) &&
    (knowledge.mustArrange d agency death).established &&
    (initiative.arranged d agency death knowledge).established &&
    ({agency with custodialKind := .court}.duty d death).established false &&
    openGuard ({agency with institution := d.probateCourt}.duty d death) &&
    disputed ({agency with institution := d.probateCourt}.duty d death) &&
    ({initiative with authority := "Andere Behörde"}.arranged d agency death knowledge).established false := by decide

theorem it_is_the_specific_prohibition_of_prompt_opening_that_is_void :
    (prohibited.void d).established &&
    ({prohibited with instruction := .forbidsPromptOpeningAfterDeath .yes}.void d).established &&
    ({prohibited with instruction := .allowsPromptOpening .yes}.void d).established false &&
    ({prohibited with testator := "Andere Person"}.void d).established false &&
    openGuard ({prohibited with instruction := .unknown}.void d) := by decide

private def row (id label : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"TD-" ++ id,label,findings,some w.review.asOf,[],
    ["Die Ablieferungs-, Kenntnis- oder Eröffnungsfrage betrifft ausschließlich die konkret bezeichnete Urkunde beziehungsweise Anordnung."]⟩

def cases : List PackageCase := [
  row "POSSESSOR-PROMPT" "Die Besitzerin erfährt den Tod und gibt die Urkunde unverzüglich beim zuständigen Nachlassgericht ab."
    (h.findings d death (closed delivered)),
  row "POSSESSOR-AFTER-KNOWLEDGE" "Die Person erfährt vom Tod, bevor sie die Urkunde überhaupt in Besitz nimmt. Die Ablieferungspflicht setzt bei Aufnahme des Besitzes ein."
    (laterPossession.findings d death (closed delivered)),
  row "POSSESSOR-NOT-INFORMED" "Die Besitzerin der Urkunde hat von dem konkreten Tod noch nicht erfahren."
    ({h with knowledgeOfDeath.established := .no}.findings d death),
  row "POSSESSOR-OFFICIAL-STORAGE" "Die bezeichnete Urkunde ist in besonderer amtlicher Verwahrung."
    ({h with inSpecialOfficialCustodyAtRelevantTime := .yes}.findings d death),
  row "POSSESSOR-DELAY" "Die tatsächliche Ablieferung ist belegt, hat aber im konkreten Fall nachweislich nicht unverzüglich stattgefunden."
    (h.findings d death (closed {delivered with promptlyWithoutCulpableDelay := .no})),
  row "POSSESSOR-TIMELINESS-OPEN" "Der Eingang ist belegt. Die rechtliche Bewertung der Verzögerung bleibt offen."
    (h.findings d death (closed {delivered with promptlyWithoutCulpableDelay := .unknown})),
  row "PUBLIC-AGENCY-DUTY" "Eine Behörde verwahrt amtlich. Der Tod ist festgestellt, die Kenntnis des Nachlassgerichts bleibt offen."
    (agency.findings d death {knowledge with courtKnowsAboutThisWill := .unknown}),
  row "PUBLIC-AGENCY-COURT" "Das zuständige Nachlassgericht erfährt von der Urkunde und veranlasst die belegte Ablieferung durch die amtlich verwahrende Behörde."
    (agency.findings d death knowledge (closed initiative) (closed agencyDelivery)),
  row "COURT-CUSTODY" "Das Testament befindet sich in amtlicher gerichtlicher Verwahrung. Die spezifische Ablieferungspflicht einer anderen Behörde greift nicht."
    ({agency with custodialKind := .court}.findings d death knowledge),
  row "PUBLIC-AGENCY-SAME-AS-COURT" "Ein und dieselbe Stelle ist im Fall als Nichtgericht und als zuständiges Nachlassgericht erfasst."
    ({agency with institution := d.probateCourt}.findings d death knowledge),
  row "COURT-INITIATIVE-WRONG-INSTITUTION" "Ein tatsächlich veranlasster Schritt richtet sich an eine andere Stelle als die amtlich verwahrende Behörde."
    (agency.findings d death knowledge (closed {initiative with authority := "Anderes Archiv"})),
  row "OPENING-BANNED" "Die Erblasserin verbietet im Testament dauerhaft jede Eröffnung."
    [prohibited.finding d],
  row "OPENING-REGULATED" "Die Anordnung regelt die Eröffnung, obwohl eine alsbaldige Eröffnung nach dem Tod weiter zulässig bleibt."
    [({prohibited with instruction := .allowsPromptOpening .yes}).finding d],
  row "OPENING-WISH-OPEN" "Ob die Anordnung die alsbaldige Eröffnung untersagt oder lediglich Modalitäten regelt, ist ungeklärt."
    [({prohibited with instruction := .unknown}).finding d]]

end Examples

def package : Package := ⟨"testament-delivery",
  "Ablieferung des Testaments und Nichtigkeit eines Eröffnungsverbots nach §§ 2259, 2263 BGB",Examples.cases⟩

end GermanLegalLean.BGB.TestamentDelivery
