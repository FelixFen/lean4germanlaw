import GermanLegalLean.Statutes.BGB.AdultCareDutiesAndWishes
import GermanLegalLean.Statutes.BGB.Contracts
import GermanLegalLean.Statutes.BGB.Authority

namespace GermanLegalLean.BGB.AdultCareConsentReservation

open AdultCareAppointment (Area CaseEvent CaseRef NoticeMode sameCase)
open AdultCareDutiesAndWishes (Matter)
open KinshipAndParentage (Event)

private def requiredId := "bgb.1825.1.1.court-order-and-required-consent"
private def freeWillId := "bgb.1825.1.2.no-order-against-free-will"
private def crossId := "bgb.1825.1.3.corresponding-rules"
private def exclusionsId := "bgb.1825.2.1.excluded-declarations"
private def marriageId := "bgb.1825.2.1.1.marriage"
private def deathId := "bgb.1825.2.1.2.disposition-on-death"
private def challengeId := "bgb.1825.2.1.3.inheritance-contract-challenge"
private def rescissionId := "bgb.1825.2.1.4.agreed-ending-inheritance-contract"
private def independentId := "bgb.1825.2.1.5.independent-family-inheritance-declaration"
private def advantageId := "bgb.1825.3.1.solely-legal-advantage"
private def smallDailyId := "bgb.1825.3.2.small-daily-matter"
private def prospectiveId := "bgb.1825.4.1.prospective-order-at-seventeen"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]
private def gap (source label : String) : Guard := fact source label .unknown
private def noLater (source label : String) (a b : Option Tick) : Guard :=
  match a, b with
  | some x, some y => .check label (x ≤ y)
  | _, _ => gap source label

private def strictBefore (source label : String) (a b : Option Tick) : Guard :=
  match a, b with
  | some x, some y => if x == y then gap source (label ++ " · Reihenfolge an derselben Zeitmarke")
    else .check label (x < y)
  | _, _ => gap source label

private def branch (subject id : String) (sources : List String) (outcome : String) (g : Guard)
    (eventAt : Option Tick := none) : Branch String :=
  ⟨"care-consent-reservation-" ++ id, sources, subject, outcome, g, if g.established then eventAt else none⟩

structure OrderRef where
  case : CaseRef
  court : String
  orderId : String
  area : Area
  declarationCircle : String
  deriving BEq, Repr

def OrderRef.identified (f : OrderRef) : Guard := .all [f.case.identified,
  .check "Gericht, Anordnung und in der Beschlussformel bezeichneter Erklärungskreis sind bestimmt"
    (!f.court.isEmpty && !f.orderId.isEmpty && !f.declarationCircle.isEmpty), f.area.identified requiredId]

structure IssuanceAge where
  reference : OrderRef
  issuance : String
  dated : Tick
  completedAge : Option Nat := none
  legallyDetermined : Evidence := .unknown
  deriving Repr

def IssuanceAge.until (f : IssuanceAge) (reference : OrderRef) (issue : CaseEvent)
    (fromAge : Nat) (beforeAge : Option Nat) (source : String) : Guard :=
  if f.reference != reference || f.issuance != issue.eventId || issue.event.time != some f.dated then
    gap source "Rechtlich vollendetes Lebensalter ist für genau diesen Erlasszeitpunkt belegt"
  else match f.completedAge, f.legallyDetermined with
  | some age, .yes => .check s!"Rechtlich vollendetes Lebensalter bei Erlass t={f.dated}: {age}"
      (fromAge ≤ age && beforeAge.all (fun endAge => age < endAge))
  | _, .disputed => fact source "Rechtlich vollendetes Lebensalter beim Erlass ist streitig" .disputed
  | _, _ => gap source "Rechtlich vollendetes Lebensalter beim Erlass steht fest"

inductive OperativeTiming where
  | ordinary
  | prospective (majority : CaseEvent) (start : CaseEvent) (legalEffectAtThisStartingEvent : Evidence)
  | unknown | disputed
  deriving Repr

structure Order where
  reference : OrderRef
  caretaker : String
  issued : CaseEvent := {}
  exactReservationIssued : Evidence := .unknown
  age : Option IssuanceAge := none
  notice : NoticeMode := .unknown
  timing : OperativeTiming := .unknown
  deriving Repr

def Order.issuedBy (f : Order) (cutoff : Tick) : Guard := .all [f.reference.identified,
  f.issued.forSubject f.reference.case f.reference.court f.reference.orderId requiredId
    "Gericht hat die bezeichnete Anordnung erlassen" cutoff,
  fact requiredId "Die Beschlussformel enthält den bezeichneten Einwilligungsvorbehalt und den konkreten Erklärungskreis"
    f.exactReservationIssued]

def Order.ageIn (f : Order) (start : Nat) (stop : Option Nat) (source : String) : Guard :=
  match f.age with
  | some a => a.until f.reference f.issued start stop source
  | none => gap source "Vollendetes Lebensalter beim Erlass ist für diesen Beschluss festgestellt"

def Order.noticeBy (f : Order) (cutoff : Tick) : Guard :=
  let received := fun who (e : CaseEvent) => .all [
    e.forSubject f.reference.case f.reference.court f.reference.orderId requiredId "Zugang gerade dieser Anordnung" cutoff,
    e.forRecipient who requiredId,
    noLater requiredId "Bekanntgabe oder Übergabe erfolgt frühestens beim Erlass" f.issued.event.time e.event.time]
  match f.notice with
  | .ordinary e => received f.caretaker e
  | .immediate ordered cannotNotify danger delivery => .all [
    fact requiredId "Sofortige Wirksamkeit ist im Beschluss angeordnet und ihr Zeitpunkt vermerkt" ordered,
    .any [fact requiredId "Bekanntgabe an den Betreuer ist unmöglich" cannotNotify,
      fact requiredId "Gefahr im Verzug für das Bekanntgabeverfahren festgestellt" danger],
    match delivery with
    | .affectedPerson e => received f.reference.case.person e
    | .proceduralGuardian guardian appointed e => .all [received guardian e,
      fact requiredId "Empfänger ist für diesen Fall als Verfahrenspfleger bestellt" appointed]
    | .courtOffice office qualified e => .all [received office e,
      fact requiredId "Übergabe an die Geschäftsstelle zum gesetzlich bestimmten Bekanntgabezweck" qualified]
    | .unknown => gap requiredId "Wirksame Bekanntgabe oder Übergabe im Sofortverfahren ist geklärt"
    | .disputed => fact requiredId "Bekanntgabe oder Übergabe im Sofortverfahren ist streitig" .disputed]
  | .unknown => gap requiredId "Wirksame Bekanntgabe oder Übergabe gerade dieser Anordnung ist geklärt"
  | .disputed => fact requiredId "Bekanntgabe oder Übergabe der Anordnung ist streitig" .disputed

def Order.inForceBy (f : Order) (cutoff : Tick) : Guard := .all [
  .check "Wirkungszeitpunkt liegt bis zum Aktenstichtag" (cutoff ≤ f.reference.case.asOf),
  f.issuedBy cutoff, f.noticeBy cutoff,
  match f.timing with
  | .ordinary => f.ageIn 18 none requiredId
  | .prospective maturity start legal => .all [f.ageIn 17 (some 18) prospectiveId,
    maturity.forSubject f.reference.case f.reference.case.person f.reference.orderId prospectiveId
      "Rechtlich bestimmter Eintritt der Volljährigkeit für diese Anordnung" cutoff,
    start.forSubject f.reference.case f.reference.court f.reference.orderId prospectiveId
      "Rechtlich festgestellter Wirkungsbeginn der vorsorglichen Anordnung" cutoff,
    noLater prospectiveId "Vorbehalt wirkt frühestens mit Eintritt der Volljährigkeit" maturity.event.time start.event.time,
    noLater prospectiveId "Wirkungsbeginn liegt frühestens beim prozessualen Wirksamkeitsereignis" f.notice.eventTime start.event.time,
    fact prospectiveId "Der konkrete Wirkungsbeginn der vorsorglichen Anordnung steht rechtlich fest" legal]
  | .unknown => gap requiredId "Ordentlicher oder vorsorglicher Wirkungsweg ist bestimmt"
  | .disputed => fact requiredId "Wirkungsweg des Vorbehalts ist streitig" .disputed]

def Order.effectTime (f : Order) : Option Tick :=
  if (f.inForceBy f.reference.case.asOf).established then
    match f.timing with
    | .ordinary => f.notice.eventTime
    | .prospective _ start _ => start.event.time
    | _ => none
  else none

structure ProtectionReview where
  order : Order
  substantialDangerPerson : Evidence := .unknown
  substantialDangerAssets : Evidence := .unknown
  exactReservationNecessity : Evidence := .unknown
  againstFreeWill : Evidence := .unknown
  prognosisRequiredAtMajority : Evidence := .unknown
  deriving Repr

def ProtectionReview.ordinaryAge (f : ProtectionReview) : Guard := f.order.ageIn 18 none requiredId

def ProtectionReview.freeWillBar (f : ProtectionReview) : Guard := .all [f.order.reference.identified,
  f.ordinaryAge, fact freeWillId "Konkrete Anordnung widerspricht dem freien Willen des Volljährigen im Erlasszeitpunkt" f.againstFreeWill]

def ProtectionReview.mayOrder (f : ProtectionReview) : Guard := .all [f.order.reference.identified, f.ordinaryAge,
  .any [fact requiredId "Erhebliche Gefahr für die Person ist im Erlasszeitpunkt rechtlich festgestellt" f.substantialDangerPerson,
    fact requiredId "Erhebliche Gefahr für das Vermögen ist im Erlasszeitpunkt rechtlich festgestellt" f.substantialDangerAssets],
  fact requiredId "Vorbehalt dieses genauen Umfangs ist zur Abwendung der Gefahr erforderlich" f.exactReservationNecessity,
  .deny f.freeWillBar]

def ProtectionReview.mayOrderProspectively (f : ProtectionReview) : Guard := .all [f.order.reference.identified,
  f.order.ageIn 17 (some 18) prospectiveId,
  fact prospectiveId "Bei Eintritt der Volljährigkeit wird der Vorbehalt voraussichtlich im bezeichneten Umfang erforderlich"
    f.prognosisRequiredAtMajority]

def ProtectionReview.findings (f : ProtectionReview) : List (Branch String) :=
  let person := f.order.reference.case.person
  [branch person "may-order" [requiredId, freeWillId] "Das Gericht darf den genau bezeichneten Vorbehalt anordnen."
    f.mayOrder,
   branch person "free-will-bar" [freeWillId] "Der freie Wille sperrt die bezeichnete Anordnung." f.freeWillBar,
   branch person "may-order-prospectively" [prospectiveId] "Das Gericht kann für die minderjährige Person vorsorglich anordnen."
    f.mayOrderProspectively,
   branch person "order-shown-in-effect" [requiredId] "Die bezeichnete Anordnung ist nach dem belegten Verfahrensablauf in Kraft getreten."
    (f.order.inForceBy f.order.reference.case.asOf) f.order.effectTime]

structure CoveredMatter where
  order : Order
  matterAtEvent : Matter
  remainsInForceAtEvent : Evidence := .unknown
  withinExactDeclarationCircle : Evidence := .unknown
  deriving Repr

def CoveredMatter.covered (f : CoveredMatter) (event : CaseEvent) (source : String) : Guard :=
  let o := f.order.reference
  let m := f.matterAtEvent
  if !sameCase o.case m.context || m.office.order.holder != f.order.caretaker ||
    event.event.time != some m.context.asOf then
    gap source "Historischer Amts- und Aufgabenbefund betrifft denselben Fall, Betreuer und Zeitpunkt"
  else .all [f.order.inForceBy m.context.asOf, m.covered source,
    .check "Konkrete Angelegenheit liegt im in der Anordnung bezeichneten Aufgabenbereich" (o.area == m.area),
    fact source "Die konkrete Willenserklärung fällt sachlich in den bezeichneten Erklärungskreis" f.withinExactDeclarationCircle,
    fact source "Die konkrete Anordnung bestand im Zeitpunkt des betrachteten Vorgangs" f.remainsInForceAtEvent]

inductive DeclarationClass where
  | marriage | dispositionOnDeath | challengeInheritanceContract | agreeToEndInheritanceContract
  | independentFamilyOrSuccessionDeclaration | ordinary | unknown | disputed
  deriving BEq, Repr

def DeclarationClass.exclusions : List (DeclarationClass × String) :=
  [(.marriage, marriageId), (.dispositionOnDeath, deathId), (.challengeInheritanceContract, challengeId),
   (.agreeToEndInheritanceContract, rescissionId), (.independentFamilyOrSuccessionDeclaration, independentId)]

def DeclarationClass.is (f expected : DeclarationClass) (source : String) : Guard :=
  fact source "Die untersuchte Willenserklärung ist der bezeichneten gesetzlichen Kategorie zugeordnet" <|
    match f with | .unknown => .unknown | .disputed => .disputed | v => if v == expected then .yes else .no

structure DeclarationKey where
  order : OrderRef
  transaction : String
  declaration : String
  eventId : String
  declaredAt : Option Tick
  deriving BEq, Repr

structure ExactFinding where
  key : DeclarationKey
  result : Evidence := .unknown
  deriving Repr

def ExactFinding.matches (f : ExactFinding) (key : DeclarationKey) (source label : String) : Guard :=
  if f.key == key then fact source label f.result else gap source (label ++ " · genau diese Erklärung")

structure AuthorizationInput where
  key : DeclarationKey
  correspondingAuthorityApplies : Evidence := .unknown
  facts : AuthorityFacts := {}
  deriving Repr

structure Declaration where
  coverage : CoveredMatter
  transaction : String
  declaration : String
  counterpart : String
  issued : CaseEvent := {}
  actAt : Option Tick := none
  transactionKind : TransactionKind := .standalone
  classification : DeclarationClass := .unknown
  solelyLegalAdvantage : Evidence := .unknown
  smallDailyMatter : Evidence := .unknown
  courtOrderedExceptionToDailyExemption : Option ExactFinding := none
  authorization : Option AuthorizationInput := none
  deriving Repr

def Declaration.key (f : Declaration) : DeclarationKey :=
  ⟨f.coverage.order.reference, f.transaction, f.declaration, f.issued.eventId, f.issued.event.time⟩

def Declaration.own (f : Declaration) : Guard :=
  let c := f.coverage.order.reference.case
  .all [f.issued.forSubject c c.person f.declaration requiredId "Die betroffene Person gab genau diese eigene Erklärung ab" c.asOf,
    .check "Erklärung und Rechtsgeschäft sind eigenständig bezeichnet" (!f.declaration.isEmpty && !f.transaction.isEmpty),
    noLater requiredId "Erklärung liegt spätestens bei Vornahme des bezeichneten Geschäfts" f.issued.event.time f.actAt,
    noLater requiredId "Vornahme liegt bis zum Stichtag" f.actAt (some c.asOf)]

def Declaration.underOrder (f : Declaration) : Guard := .all [f.own, f.coverage.covered f.issued requiredId]

def Declaration.excluded (f : Declaration) : Guard :=
  Guard.any (DeclarationClass.exclusions.map fun (kind, source) => f.classification.is kind source)

def Declaration.byAdvantage (f : Declaration) : Guard :=
  fact advantageId "Genau diese Willenserklärung bringt lediglich rechtlichen Vorteil" f.solelyLegalAdvantage

def Declaration.byDailyMatter (f : Declaration) : Guard := .all [
  fact smallDailyId "Diese Erklärung betrifft eine geringfügige Angelegenheit des täglichen Lebens" f.smallDailyMatter,
  .deny (match f.courtOrderedExceptionToDailyExemption with
    | some finding => finding.matches f.key smallDailyId "Gericht ordnet im geprüften Zeitpunkt die Einwilligung auch hierfür an"
    | none => gap smallDailyId "Gerichtliche Bestimmung für genau diese geringfügige Angelegenheit ist geprüft")]

def Declaration.situation (f : Declaration) (declaredAt actedAt : Tick) : Situation := {
  id := f.transaction, actor := f.coverage.order.reference.case.person, counterparty := f.counterpart,
  representative := f.coverage.order.caretaker, declaration := f.declaration, act := f.transaction,
  kind := f.transactionKind, declarationAt := declaredAt, actAt := actedAt,
  asOf := f.coverage.order.reference.case.asOf, temporalApplicability := .yes }

def Declaration.adapterGuard (f : Declaration) (input : AuthorizationInput) : Guard :=
  if input.key != f.key then gap crossId "Ermächtigungsakte betrifft genau diese Anordnung und Erklärung"
  else fact crossId "Entsprechende Anwendbarkeit der bezeichneten Ermächtigungsart ist für diesen Fall rechtlich eingeordnet"
    input.correspondingAuthorityApplies

def Declaration.authorityScope (f : Declaration) (enterprise : Bool) : Guard :=
  match f.authorization, f.issued.event.time, f.actAt with
  | some input, some decl, some act => .all [f.adapterGuard input,
    let analysis := input.facts.analyze (f.situation decl act) f.underOrder
    if enterprise then analysis.enterpriseCovers else analysis.employmentCovers]
  | _, _, _ => gap crossId "Mögliche rechtliche Ermächtigung ist für diese Erklärung und ihren Zeitpunkt geprüft"

def Declaration.consentRequired (f : Declaration) : Guard := .all [f.underOrder, .deny f.excluded,
  .deny f.byAdvantage, .deny f.byDailyMatter, .deny (f.authorityScope true), .deny (f.authorityScope false)]

private def subjectId : Subject → String
  | .person s | .declaration s | .contract s | .unilateral s | .performance s | .consent s
  | .authorization s | .approval s | .withdrawal s | .disposition s => s

private def correspondingText (s : String) : String :=
  s.replace "Unbeschränkte Geschäftsfähigkeit" "Eigene Entscheidungsbefugnis zu diesem Geschäft"
    |>.replace "unbeschränkter Geschäftsfähigkeit" "eigener Entscheidungsbefugnis zu diesem Geschäft"
    |>.replace "unbeschränkt geschäftsfähige Person" "nun selbst zustimmungsberechtigte betroffene Person"
    |>.replace "kannte Minderjährigkeit" "kannte den konkreten Einwilligungsvorbehalt"
    |>.replace "Minderjährigkeit" "Anwendbarkeit des konkreten Einwilligungsvorbehalts"
    |>.replace "gegenüber Minderjährigem" "gegenüber der betreuten Person"
    |>.replace "des Minderjährigen" "der betreuten Person"
    |>.replace "Minderjähriger behauptete" "Betreute Person behauptete"
    |>.replace "Familiengericht" "Betreuungsgericht"
    |>.replace "des Mündels" "der betreuten Person"

private def correspondingGuard : Guard → Guard
  | .atom p =>
    let replacedSources := ["bgb.2.1.adult", "bgb.104.2.persistent-disorder",
      "bgb.1629.1.1.parental-representation", "bgb.1789.2.1.guardian-representation"]
    let sources := p.sources.filter (fun source => !replacedSources.contains source)
    .atom { p with
      label := correspondingText p.label
      sources := if sources == p.sources then sources else crossId :: sources }
  | .constant x => .constant x
  | .neg g => .neg (correspondingGuard g)
  | .conj a b => .conj (correspondingGuard a) (correspondingGuard b)
  | .disj a b => .disj (correspondingGuard a) (correspondingGuard b)

private def renderAuthority : Outcome → String
  | .authorizationGranted => "Ermächtigung ist im entsprechenden Anwendungsbereich nachgewiesen."
  | .authorizationChanged => "Eine Rücknahme oder Einschränkung der Ermächtigung ist nachgewiesen."
  | .authorizationPresumed => "Die Zweifelsregel zum Umfang der Arbeitsermächtigung greift."
  | .authorizationCourtException => "Die gerichtliche Genehmigungsausnahme sperrt die eigene Befugnis in diesem Geschäft."
  | .judicialSubstitution => "Eine entsprechende gerichtliche Ersetzung ist erfolgt."
  | .judicialSubstitutionPermitted => "Die Voraussetzungen der entsprechenden gerichtlichen Ersetzungsbefugnis liegen vor."
  | .judicialDuty => "Die entsprechende Pflicht zur gerichtlichen Ersetzung ist belegt."
  | _ => "Weitere Ermächtigungsfolge in entsprechender Anwendung."

def Declaration.authorityFindings (f : Declaration) : List (Branch String) :=
  match f.authorization, f.issued.event.time, f.actAt with
  | some input, some decl, some act =>
    let s := f.situation decl act
    let eligible := f.adapterGuard input
    let analysis := input.facts.analyze s f.underOrder
    analysis.rules.map fun r => branch (subjectId r.subject) r.id (crossId :: r.sources) (renderAuthority r.outcome)
      (.all [eligible, f.underOrder, correspondingGuard (r.guardAt s.asOf)]) r.eventAt
  | _, _, _ => []

def Declaration.findings (f : Declaration) : List (Branch String) :=
  (DeclarationClass.exclusions.map fun (kind, source) =>
    branch f.declaration ("exclusion-" ++ source) [exclusionsId, source]
      "Ein Einwilligungsvorbehalt kann sich nicht auf diese gesetzlich ausgeschlossene Erklärung erstrecken."
      (.all [f.own, f.classification.is kind source]) f.issued.event.time) ++
  [branch f.declaration "needs-consent" [requiredId, exclusionsId, advantageId, smallDailyId, crossId]
    "Die konkrete Erklärung im bezeichneten Wirkungsumfang bedarf der Einwilligung des Betreuers."
    f.consentRequired f.issued.event.time,
   branch f.declaration "solely-legal-advantage" [advantageId]
    "Einwilligung ist für die rechtlich lediglich vorteilhafte Erklärung trotz Vorbehalts entbehrlich."
    (.all [f.underOrder, f.byAdvantage]) f.issued.event.time,
   branch f.declaration "small-daily-exemption" [smallDailyId]
    "Einwilligung ist für die geringfügige Angelegenheit des täglichen Lebens im bezeichneten Umfang entbehrlich."
    (.all [f.underOrder, f.byDailyMatter]) f.issued.event.time,
   branch f.declaration "enterprise-authority" [crossId, "bgb.112.1.1.enterprise-scope"]
    "Eine entsprechende Ermächtigung für dieses Erwerbsgeschäft deckt die eigene Erklärung."
    (correspondingGuard (f.authorityScope true)) f.issued.event.time,
   branch f.declaration "employment-authority" [crossId, "bgb.113.1.1.employment-scope"]
    "Eine entsprechende Ermächtigung im Dienst- oder Arbeitsverhältnis deckt die eigene Erklärung."
    (correspondingGuard (f.authorityScope false)) f.issued.event.time] ++ f.authorityFindings

structure AnalogHistory where
  key : DeclarationKey
  consent : ConsentHistory := {}
  contract : ContractHistory := {}
  exactChronologyAndRoles : Evidence := .unknown
  deriving Repr

private def strictlyOrdered : List ContractEvent → Bool
  | first :: second :: rest => first.time < second.time && strictlyOrdered (second :: rest)
  | _ => true

def AnalogHistory.matched (f : AnalogHistory) (d : Declaration) : Guard :=
  if f.key != d.key then gap crossId "Zustimmungsverlauf und Rollenzuordnung betreffen genau dieses Rechtsgeschäft und die zugeordnete Anordnung"
  else fact crossId "Chronologie und Rollen sind für dieses Rechtsgeschäft rechtlich eingeordnet" f.exactChronologyAndRoles

def AnalogHistory.contractChronology (f : AnalogHistory) : Guard := .all [
  if !strictlyOrdered f.contract.events then
    fact crossId "Reihenfolge der für diese Genehmigung maßgeblichen Ereignisse lässt sich aus der Eingabe nicht ableiten" .disputed
  else .top,
  match f.contract.request with
  | some request =>
    if request.firstAfterDeadline.any (· ≤ request.message.stamp.time) then
      fact crossId "Bezeichnete Fristgrenze liegt nicht nach dem Zugang der zugehörigen Aufforderung" .disputed
    else .top
  | none => .top]

def AnalogHistory.priorConsent (f : AnalogHistory) (d : Declaration) : Guard := .all [f.matched d,
  if f.consent.issuerRole == .representative then .top
  else gap crossId "Die Zustimmungsakte muss die Rolle des zuständigen Betreuers betreffen",
  match d.issued.event.time with
  | some atTime => f.consent.covers atTime
  | none => gap crossId "Abgabezeitpunkt der geprüften Erklärung liegt vor"]

private def renderContract : Outcome → String
  | .capacityEffective => "Der Zustimmungsmangel ist im geprüften Vorbehaltsumfang behoben."
  | .capacityIneffective => "Das Geschäft bleibt im geprüften Vorbehaltsumfang unwirksam."
  | .approvalPending => "Das Geschäft war im bezeichneten Zeitraum von der Genehmigung abhängig."
  | .representativeApproves => "Die Genehmigung fällt in diesem Prüfstand dem zuständigen Betreuer zu."
  | .personApproves => "Die betroffene Person entscheidet nach festgestelltem Kompetenzwechsel selbst über die Genehmigung."
  | .counterpartyOnly => "Nach dieser Aufforderung ist nur der andere Teil Erklärungsempfänger."
  | .deadlineApplies => "Die Zweiwochenfrist läuft ab Empfang der wirksamen Aufforderung."
  | .approvalVoided => "Die frühere Erklärung dem Betreuten gegenüber ist durch Empfang der Aufforderung unwirksam geworden."
  | .approvalGranted => "Genehmigung wurde im maßgeblichen Verfahren wirksam erklärt."
  | .approvalTiming => "Der Wirkungsbeginn der Genehmigung folgt aus der rechtlich bestimmten Rückwirkungsgrundlage."
  | .approvalRefused => "Verweigerung wurde im maßgeblichen Verfahren wirksam erklärt."
  | .refusalDeemed => "Die Genehmigung gilt nach dem rechtlich festgestellten Fristablauf als verweigert."
  | .mayWithdraw => "Der Widerruf steht im Prüfstand grundsätzlich bis zur Genehmigung offen."
  | .withdrawalExcluded => "Der Widerruf ist aufgrund des bezeichneten Verfahrensstands oder Kenntnisbefunds ausgeschlossen."
  | .minorRecipientPermitted => "Der Widerruf darf in diesem Fall auch gegenüber der betreuten Person erklärt werden."
  | .withdrawalExercised => "Der Widerruf wurde im entsprechenden Verfahrensweg wirksam ausgeübt."
  | .consentFormIndependent => "Die geprüfte Zustimmung braucht nach § 182 Abs. 2 die Form des Rechtsgeschäfts nicht."
  | .protectedDisposition => "Die bezeichnete Zwischenverfügung bleibt von der Rückwirkung unberührt."
  | _ => "Vertragsfolge in entsprechender Anwendung."

def AnalogHistory.applyTo (f : AnalogHistory) (d : Declaration) : List (Branch String) :=
  let applicable := Guard.all [d.consentRequired, f.matched d]
  let prior := f.priorConsent d
  let priorBranch := branch d.declaration "prior-consent" [crossId, "bgb.183.1.prior-consent-and-revocation"]
    "Eine vorherige wirksame Einwilligung des zuständigen Betreuers deckt genau die bezeichnete Erklärung."
    (.all [applicable, prior]) (f.consent.grant.map (·.stamp.time))
  priorBranch ::
  match d.transactionKind, d.issued.event.time, d.actAt with
  | .contract, some decl, some act =>
    let s := d.situation decl act
    let initial := Guard.all [applicable, f.contractChronology, .deny prior]
    let h := f.contract
    let stillPending := Guard.all [initial, h.noTerminal s (h.replay s initial) s.asOf, .deny (h.expired s s.asOf)]
    let pending := branch d.transaction "contract-still-pending" [crossId, ContractHistory.pendingSource]
      "Der Vertrag ist im bewerteten Zeitpunkt im Vorbehaltsumfang noch genehmigungsabhängig." (correspondingGuard stillPending)
    pending :: ((h.rules s initial).map fun r =>
      let actual := if r.outcome == .mayWithdraw then .all [r.guardAt s.asOf, h.permission] else r.guardAt s.asOf
      branch (subjectId r.subject) r.id (crossId :: r.sources) (renderContract r.outcome) (correspondingGuard actual) r.eventAt)
  | .unilateral, some decl, some act =>
    let s := d.situation decl act
    let rejection := { f.consent.proofReview with notificationRole := Role.representative }
    let rejected := rejection.defeats "§ 111 entsprechend" act s.asOf
    [branch d.transaction "unilateral-without-consent" [crossId, "bgb.111.1.missing-consent"]
      "Das einseitige Geschäft ist wegen ausdrücklich fehlender Einwilligung im Vorbehaltsumfang unwirksam."
      (.all [applicable, .deny prior]) (some act),
     branch d.transaction "unilateral-rejected" [crossId, "bgb.111.2.written-proof-and-rejection", "bgb.111.3.notification"]
      "Die wirksame Zurückweisung wegen fehlender Vorlage schließt die Wirkung trotz Einwilligung aus."
      (.all [applicable, prior, correspondingGuard rejected]) (rejection.rejection.map (·.stamp.time)),
     branch d.transaction "unilateral-with-effective-consent" [crossId, "bgb.111.1.missing-consent",
        "bgb.111.2.written-proof-and-rejection", "bgb.111.3.notification"]
      "Der konkrete Zustimmungsmangel liegt im einseitigen Geschäft nicht vor."
      (.all [applicable, prior, .deny (correspondingGuard rejected)]) (some act)]
  | _, _, _ => []

structure Incoming where
  coverage : CoveredMatter
  declaration : String
  declarant : String
  receipt : CaseEvent := {}
  exactlyThisReceivingRouteEffective : Evidence := .unknown
  solelyLegalAdvantage : Evidence := .unknown
  receivingConsent : Option CaseEvent := none
  consentDossierComplete : Evidence := .unknown
  deriving Repr

def Incoming.base (f : Incoming) : Guard := .all [f.coverage.covered f.receipt crossId,
  .check "Erklärender und betroffene Empfangsperson sind bestimmt und verschieden"
    (!f.declarant.isEmpty && f.declarant != f.coverage.order.reference.case.person),
  f.receipt.forSubject f.coverage.order.reference.case f.declarant f.declaration crossId
    "Zugang dieser Willenserklärung über den untersuchten Weg ist belegt" f.coverage.order.reference.case.asOf,
  fact crossId "Zugang und Empfangszuständigkeit für den konkreten Weg sind rechtlich eingeordnet" f.exactlyThisReceivingRouteEffective]

def Incoming.receiverConsent (f : Incoming) : Guard :=
  match f.receivingConsent with
  | some consent => .all [consent.forSubject f.coverage.order.reference.case f.coverage.order.caretaker f.declaration crossId
      "Betreuer hat diesem konkreten Empfang zuvor zugestimmt" f.coverage.order.reference.case.asOf,
    strictBefore crossId "Einwilligung geht diesem Empfang voraus" consent.event.time f.receipt.event.time]
  | none => fact crossId "Vorherige Einwilligung zum persönlichen Empfang dieser Willenserklärung ist belegt" (absentEvidence f.consentDossierComplete)

def Incoming.throughCaretaker (f : Incoming) : Guard := .all [f.base, f.receipt.forRecipient f.coverage.order.caretaker crossId]

def Incoming.throughProtectedPerson (f : Incoming) : Guard := .all [f.base,
  f.receipt.forRecipient f.coverage.order.reference.case.person crossId,
  .any [fact crossId "Die eingehende Willenserklärung bringt ausschließlich rechtlichen Vorteil" f.solelyLegalAdvantage, f.receiverConsent]]

def Incoming.findings (f : Incoming) : List (Branch String) :=
  [branch f.declaration "receipt-by-caretaker" [crossId, "bgb.131.2.1.recipient-limited"]
    "Empfang bei dem zuständigen Betreuer genügt für den entsprechend geprüften Zugangsweg."
    f.throughCaretaker f.receipt.event.time,
   branch f.declaration "exceptional-personal-receipt" [crossId, "bgb.131.2.2.recipient-exception"]
    "Der persönliche Empfang genügt bei dem belegten rechtlichen Vorteil oder vorheriger Einwilligung."
    f.throughProtectedPerson f.receipt.event.time]

inductive LimitationRelief where
  | ownAuthority | representative (appointedPerson : String)
  deriving Repr

inductive LimitationEnd where
  | noneYet (completeHistory : Evidence)
  | released (kind : LimitationRelief) (removed : CaseEvent) (firstAfterMinimum : Tick)
      (legallyEndsGap : Evidence) (periodQualified : Evidence)
  | unknown | disputed
  deriving Repr

structure LimitationReview where
  order : Order
  claim : String
  gapBegin : Tick
  withinCorrespondingScope : Evidence := .unknown
  noEffectiveRepresentativeInPeriod : Evidence := .unknown
  hasProceduralCapacity : Evidence := .unknown
  runningLimitation : Evidence := .unknown
  endOfProtection : LimitationEnd := .unknown
  deriving Repr

def LimitationReview.qualified (f : LimitationReview) : Guard := .all [
  f.order.inForceBy f.gapBegin, .check "Verjährungsrechtlich betrachteter Anspruch ist bezeichnet" !f.claim.isEmpty,
  fact crossId "Betroffener Anspruch und gleichwertige Schutzlage sind dem konkreten Vorbehalt rechtlich zugeordnet" f.withinCorrespondingScope,
  fact crossId "Im bezeichneten Schutzzeitraum fehlt die einschlägige Vertretung" f.noEffectiveRepresentativeInPeriod,
  .deny (fact crossId "Betroffener ist in dieser konkreten Angelegenheit prozessfähig" f.hasProceduralCapacity),
  fact crossId "Verjährung läuft für oder gegen die betroffene Person wegen dieses Anspruchs" f.runningLimitation]

def LimitationReview.protectedAtAssessment (f : LimitationReview) : Guard := .all [f.qualified,
  match f.endOfProtection with
  | .noneYet complete => fact crossId "Kein wirksames Ende der Schutzlage nach abgeschlossener Prüfung festgestellt"
      (if complete == .no then .unknown else complete)
  | .released kind e limit ended qualified => .all [
    e.forSubject f.order.reference.case (match kind with
      | .ownAuthority => f.order.reference.case.person
      | .representative who => who) f.claim crossId
      "Behebung des Vertretungsmangels oder eigene Rechtsmacht für denselben Anspruch ist rechtlich festgestellt" f.order.reference.case.asOf,
    fact crossId "Das bezeichnete Ereignis beendet nach rechtlicher Einordnung den Mangel für diesen Anspruch" ended,
    noLater crossId "Behebung erfolgt nicht vor Beginn der Schutzlage" (some f.gapBegin) e.event.time,
    strictBefore crossId "Maßgebliches Mindestfristende folgt auf die Behebung" e.event.time (some limit),
    fact crossId "Fristgrenze nach sechs Monaten oder der kürzeren gesetzlichen Frist ist fachlich bestimmt" qualified,
    .check "Der Stichtag liegt vor der ersten Zeitmarke nach der rechtlich bestimmten Mindestfrist" (f.order.reference.case.asOf < limit)]
  | .unknown => gap crossId "Behebung und rechtlich bestimmte Mindestfrist sind geklärt"
  | .disputed => fact crossId "Behebung oder Mindestfristgrenze sind streitig" .disputed]

def LimitationReview.findings (f : LimitationReview) : List (Branch String) :=
  [branch f.claim "minimum-claim-protected-from-expiry" [crossId, "bgb.210.1.1.capacity-minimum",
      "bgb.210.1.2.shorter-period", "bgb.210.2.1.procedural-capacity"]
    "Der Verjährungsablauf ist für diesen Anspruch im entsprechend geschützten Zeitraum gehemmt."
    f.protectedAtAssessment]

namespace Examples

private def ctx : CaseRef := ⟨"Betreuungsakte VK8", "Sam", 95⟩
private def court := "Betreuungsgericht A"
private def caretaker := "Lia"
private def counterparty := "Kim"
private def area : Area := .ordinary "Vermögensangelegenheiten VK"
private def reference : OrderRef := ⟨ctx, court, "VORBEHALT E7", area, "Erklärungskreis EK2"⟩
private def event (id actor recipient subject : String) (time : Tick) : CaseEvent :=
  ⟨ctx.docket, ctx.person, id, actor, recipient, subject, Event.known time, .yes⟩
private def issuance := event "ERLASS E7" court "Akte" reference.orderId 25
private def notice := event "BEKANNTGABE E7" court caretaker reference.orderId 30
private def ordinary : Order := ⟨reference, caretaker, issuance, .yes,
  some ⟨reference, issuance.eventId, 25, some 36, .yes⟩, .ordinary notice, .ordinary⟩
private def fromSeventeen : Order := { ordinary with
  age := some ⟨reference, issuance.eventId, 25, some 17, .yes⟩,
  timing := .prospective (event "VOLLJÄHRIGKEIT J4" ctx.person "Akte" reference.orderId 45)
    (event "WIRKUNGSBEGINN J4" court "Akte" reference.orderId 45) .yes }
private def protection : ProtectionReview := ⟨ordinary, .no, .yes, .yes, .no, .unknown⟩
private def freeOpposition : ProtectionReview := { protection with againstFreeWill := .yes }
private def prospective : ProtectionReview := { protection with order := fromSeventeen, prognosisRequiredAtMajority := .yes }
private def matter (time : Tick) : Matter :=
  let ref := "BESTELLUNG L4"
  let o : AdultCareAppointment.CourtOrder := {
    context := { ctx with asOf := time }, court := court, reference := ref, holder := caretaker,
    issued := event "ERLASS L4" court "Akte" ref 11, appointsThisHolderInThisCase := .yes,
    notice := .ordinary (event "ZUGANG L4" court caretaker ref 18) }
  let h : AdultCareAppointment.Scope.Facts := {
    order := o, assignments := [⟨area, .yes, .no⟩], completeAssignmentList := .yes,
    effectBasis := .ordinary ⟨{ ctx with asOf := 11 }, court, ref, o.issued.eventId, some 36, .yes⟩,
    stillOperativeInThisCase := .yes }
  ⟨h, area, "Vereinbarung Anwendung V3", "", .yes⟩
private def coverage (time : Tick) : CoveredMatter := ⟨ordinary, matter time, .yes, .yes⟩
private def inScope (kind : TransactionKind := .contract) : Declaration :=
  let f : Declaration := {
    coverage := coverage 40, transaction := "Rechtsgeschäft R2", declaration := "Erklärung DE2", counterpart := counterparty,
    issued := event "ABGABE DE2" ctx.person counterparty "Erklärung DE2" 40, actAt := some 42,
    transactionKind := kind, classification := .ordinary, solelyLegalAdvantage := .no, smallDailyMatter := .no }
  { f with authorization := some ⟨f.key, .yes, AuthorityFacts.none⟩ }
private def normal := inScope .contract
private def advantageous : Declaration := { normal with solelyLegalAdvantage := .yes }
private def small : Declaration := { normal with
  smallDailyMatter := .yes
  courtOrderedExceptionToDailyExemption := some ⟨normal.key, .no⟩ }
private def smallButOrdered : Declaration := { small with courtOrderedExceptionToDailyExemption := some ⟨small.key, .yes⟩ }
private def smallOpen : Declaration := { small with courtOrderedExceptionToDailyExemption := none }
private def correspondingEmployment : Declaration := { normal with authorization := some ⟨normal.key, .yes, {
  AuthorityFacts.none with transactionNeedsCourt := .no, employment := { AuthorityFacts.none.employment with
    id := "Arbeitsermächtigung D8", grant := Authority.RepresentativeEvent.known 35 caretaker,
    minorAtGrant := .yes, matter := .entry, directlyCovers := .yes } }⟩ }
private def correspondingEnterprise : Declaration := { normal with authorization := some ⟨normal.key, .yes, {
  AuthorityFacts.none with transactionNeedsCourt := .no, enterprise := { AuthorityFacts.none.enterprise with
    id := "Erwerbsgeschäft E8", grant := Authority.RepresentativeEvent.known 34 caretaker,
    minorAtGrant := .yes, grantApproval := Authority.CourtDecision.known 36 37, inBusinessScope := .yes } }⟩ }
private def authorityCourtException : Declaration := { normal with
  authorization := correspondingEmployment.authorization.map
    (fun h => { h with facts := { h.facts with transactionNeedsCourt := .yes } }) }
private def messages (d : Declaration) : AnalogHistory := ⟨d.key, ConsentHistory.none, ContractHistory.closed, .yes⟩
private def approval : Communication := ⟨"GENEHMIGUNG G4", Stamp.known 51, .representative, .counterparty, .yes⟩
private def approvedHistory : AnalogHistory := { messages normal with contract := { ContractHistory.closed with
  events := [.decision ⟨approval, .approves, .statutory⟩] } }
private def paymentHistory : AnalogHistory := { messages normal with contract := { ContractHistory.closed with
  events := [.performance ⟨"Eigene Vollleistung L7", 58, .yes⟩
    ⟨.no, .yes, .yes, .no, .no⟩] } }
private def calledHistory : AnalogHistory := { messages normal with contract := { ContractHistory.closed with
  request := some ⟨⟨"AUFFORDERUNG A2", Stamp.known 65, .counterparty, .representative, .yes⟩, .yes, some 80, .yes⟩,
  events := [.decision ⟨{ approval with toRole := .actor }, .approves, .statutory⟩] } }
private def impossibleDeadline : AnalogHistory := {
  calledHistory with contract := { calledHistory.contract with
    request := calledHistory.contract.request.map (fun q => { q with firstAfterDeadline := some 49 }) } }
private def personalApproval : AnalogHistory := { messages normal with contract := { ContractHistory.closed with
  capacityChange := some ⟨49, .yes⟩,
  events := [.decision ⟨{ approval with fromRole := .actor }, .approves, .statutory⟩] } }
private def withdrawalAllowed : AnalogHistory := { messages normal with contract := { ContractHistory.closed with knewMinority := .no } }
private def withdrawalBar : AnalogHistory := { messages normal with contract := { ContractHistory.closed with
  knewMinority := .yes, consentClaimed := .yes, knewMissingConsent := .yes } }
private def unilateral := inScope .unilateral
private def rejectedUnilateral : AnalogHistory := { messages unilateral with consent := { ConsentHistory.none with
  grant := some ⟨"Einwilligung zum einseitigen Geschäft E3", Stamp.known 33, .representative, .actor, .yes⟩,
  proofReview := { RejectionFacts.none with
    writtenShown := .no, withoutCulpableDelay := .yes, becauseOfMissingProof := .yes,
    rejection := some ⟨"Zurückweisung Z3", Stamp.known 46, .counterparty, .actor, .yes⟩ } } }
private def noticeBeforeRejection : AnalogHistory := { rejectedUnilateral with consent := { rejectedUnilateral.consent with
  proofReview := { rejectedUnilateral.consent.proofReview with
    notice := some ⟨"Kenntnissetzung K5", Stamp.known 36, .representative, .counterparty, .yes⟩ } } }
private def accessPersonal : Incoming := ⟨coverage 41, "Eingangserklärung EN3", counterparty,
  event "ZUGANG EN3" counterparty ctx.person "Eingangserklärung EN3" 41, .yes, .yes, none, .yes⟩
private def accessCaretaker : Incoming := { accessPersonal with
  receipt := event "ZUGANG EN3-V" counterparty caretaker "Eingangserklärung EN3" 41, solelyLegalAdvantage := .no }
private def limitation : LimitationReview := ⟨ordinary, "Anspruch H4", 51, .yes, .yes, .no, .yes, .noneYet .yes⟩
private def minimumStillProtected : LimitationReview := { limitation with
  endOfProtection := .released .ownAuthority (event "BEHEBUNG H4" ctx.person "Akte" "Anspruch H4" 62) 102 .yes .yes }
private def minimumOver : LimitationReview := { minimumStillProtected with
  endOfProtection := .released .ownAuthority (event "BEHEBUNG H4" ctx.person "Akte" "Anspruch H4" 62) 89 .yes .yes }

private def yes (g : Guard) : Prop := g.established = true
private def no (g : Guard) : Prop := g.established false = true
private def openBy (g : Guard) : Prop := g.established = false ∧ g.established false = false
private instance (g : Guard) : Decidable (yes g) := inferInstanceAs (Decidable (g.established = true))
private instance (g : Guard) : Decidable (no g) := inferInstanceAs (Decidable (g.established false = true))
private instance (g : Guard) : Decidable (openBy g) := inferInstanceAs (Decidable (g.established = false ∧ g.established false = false))
private def finding (id : String) (rows : List (Branch String)) : Guard :=
  match rows.find? (fun row => row.id == "care-consent-reservation-" ++ id) with
  | some row => row.guard
  | none => .bottom

theorem court_protection_free_will_and_effect_are_separate :
  yes protection.mayOrder ∧ yes freeOpposition.freeWillBar ∧ no freeOpposition.mayOrder ∧
  openBy ({ protection with againstFreeWill := .unknown } : ProtectionReview).mayOrder ∧
  no ({ protection with substantialDangerAssets := .no } : ProtectionReview).mayOrder ∧
  no (ordinary.inForceBy 27) ∧ yes (ordinary.inForceBy 30) ∧
  yes prospective.mayOrderProspectively ∧ no prospective.mayOrder ∧ no (fromSeventeen.inForceBy 44) ∧
  yes (fromSeventeen.inForceBy 45) ∧ fromSeventeen.effectTime = some 45 := by decide

theorem exclusions_and_declaration_exceptions_have_distinct_guards :
  yes normal.consentRequired ∧
  (DeclarationClass.exclusions.map fun item =>
    ({ normal with classification := item.1 } : Declaration).consentRequired.established false) = [true, true, true, true, true] ∧
  no advantageous.consentRequired ∧ yes advantageous.byAdvantage ∧
  yes small.byDailyMatter ∧ no small.consentRequired ∧ yes smallButOrdered.consentRequired ∧
  openBy smallOpen.consentRequired ∧
  openBy ({ normal with solelyLegalAdvantage := .unknown } : Declaration).consentRequired := by decide

theorem contract_history_and_own_performance_follow_the_corresponding_rules :
  yes (finding "contract-still-pending" ((messages normal).applyTo normal)) ∧
  yes (finding "contract-approved" (approvedHistory.applyTo normal)) ∧
  no (finding "contract-still-pending" (approvedHistory.applyTo normal)) ∧
  yes (finding "approval-invalidated-by-request" (calledHistory.applyTo normal)) ∧
  yes (finding "contract-deemed-refusal" (calledHistory.applyTo normal)) ∧
  openBy (finding "contract-deemed-refusal" (impossibleDeadline.applyTo normal)) ∧
  yes (finding "contract-approved" (personalApproval.applyTo normal)) ∧
  yes (finding "withdrawal-available" (withdrawalAllowed.applyTo normal)) ∧
  no (finding "withdrawal-available" (withdrawalBar.applyTo normal)) ∧
  yes (finding "withdrawal-knowledge-bars" (withdrawalBar.applyTo normal)) ∧
  yes (finding "contract-own-means" (paymentHistory.applyTo normal)) ∧
  yes (finding "unilateral-without-consent" ((messages unilateral).applyTo unilateral)) ∧
  yes (finding "unilateral-rejected" (rejectedUnilateral.applyTo unilateral)) ∧
  no (finding "unilateral-rejected" (noticeBeforeRejection.applyTo unilateral)) ∧
  yes (finding "unilateral-with-effective-consent" (noticeBeforeRejection.applyTo unilateral)) ∧
  openBy (finding "contract-approved" (({ approvedHistory with key := { normal.key with eventId := "Fremde Abgabe" } } : AnalogHistory).applyTo normal)) := by decide

theorem authority_coverage_is_bound_to_the_act_and_respects_court_exception :
  yes (correspondingEmployment.authorityScope false) ∧ no correspondingEmployment.consentRequired ∧
  yes (correspondingEnterprise.authorityScope true) ∧ no correspondingEnterprise.consentRequired ∧
  no (authorityCourtException.authorityScope false) ∧ yes authorityCourtException.consentRequired ∧
  openBy ({ normal with authorization := none } : Declaration).consentRequired := by decide

theorem receipt_and_procedural_capacity_have_independent_conditions :
  yes accessPersonal.throughProtectedPerson ∧ no accessPersonal.throughCaretaker ∧
  yes accessCaretaker.throughCaretaker ∧ no accessCaretaker.throughProtectedPerson ∧
  no ({ accessPersonal with solelyLegalAdvantage := .no } : Incoming).throughProtectedPerson ∧
  openBy ({ accessPersonal with solelyLegalAdvantage := .no, consentDossierComplete := .unknown } : Incoming).throughProtectedPerson ∧
  yes limitation.protectedAtAssessment ∧ yes minimumStillProtected.protectedAtAssessment ∧ no minimumOver.protectedAtAssessment ∧
  no ({ limitation with hasProceduralCapacity := .yes } : LimitationReview).protectedAtAssessment ∧
  openBy ({ limitation with hasProceduralCapacity := .unknown } : LimitationReview).protectedAtAssessment := by decide

private def row (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"VORBEHALT-" ++ id, description, findings, some ctx.asOf, [], []⟩

private def withHistory (f : Declaration) (h : AnalogHistory) : List (Branch String) := f.findings ++ h.applyTo f

def cases : List PackageCase := [
  row "ORDINARY-ORDER" "Erhebliche Gefahr und Notwendigkeit im Umfang der Erklärung sind belegt. Der freie Wille steht der Anordnung nicht entgegen."
    protection.findings,
  row "FREE-WILL-BARS-ORDER" "Der freie Wille des Volljährigen richtet sich gegen den Vorbehalt."
    freeOpposition.findings,
  row "FREE-WILL-OPEN" "Die Gefahrenlage und Erforderlichkeit sind belegt. Der freie Wille zur konkret geplanten Anordnung ist offen."
    ({ protection with againstFreeWill := .unknown } : ProtectionReview).findings,
  row "PREVENTIVE-AT-SEVENTEEN" "Bei Erlass ist die Person siebzehn. Die Notwendigkeit bei Volljährigkeit ist prognostiziert. Der rechtlich festgestellte spätere Wirkungsbeginn t45 ist getrennt nachgewiesen."
    prospective.findings,
  row "ORDINARY-DECLARATION" "Bei Abgabe t40 gilt der seit t30 wirksame Vorbehalt im zugewiesenen Sachbereich. Einwilligung war erforderlich und fehlt. Über Genehmigung wurde noch nicht entschieden."
    (withHistory normal (messages normal)),
  row "MARRIAGE" "Die Erklärung betrifft die Eingehung der Ehe und ist gesetzlich ausgenommen."
    ({ normal with classification := .marriage } : Declaration).findings,
  row "DISPOSITION-ON-DEATH" "Die Einordnung als Verfügung von Todes wegen ist belegt."
    ({ normal with classification := .dispositionOnDeath } : Declaration).findings,
  row "CHALLENGE-INHERITANCE-CONTRACT" "Es geht um Anfechtung eines Erbvertrags."
    ({ normal with classification := .challengeInheritanceContract } : Declaration).findings,
  row "AGREED-ENDING-INHERITANCE-CONTRACT" "Die Erklärung dient der Aufhebung des Erbvertrags durch Vertrag."
    ({ normal with classification := .agreeToEndInheritanceContract } : Declaration).findings,
  row "INDEPENDENT-FAMILY-OR-SUCCESSION-ACT" "Die unabhängige Befugnis ohne gesetzlichen Vertreter nach Buch 4 oder Buch 5 ist für genau diese Erklärung festgestellt."
    ({ normal with classification := .independentFamilyOrSuccessionDeclaration } : Declaration).findings,
  row "ONLY-LEGAL-ADVANTAGE" "Lediglich rechtlicher Vorteil ist für diese Erklärung festgestellt."
    advantageous.findings,
  row "SMALL-DAILY-MATTER" "Geringfügige Angelegenheit des täglichen Lebens und fehlende gegenteilige Anordnung sind festgestellt."
    small.findings,
  row "DAILY-MATTER-BUT-COURT-ORDERED" "Das Gericht hat für genau diesen geringfügigen Vorgang im wirksamen Vorbehalt die Einwilligung angeordnet."
    smallButOrdered.findings,
  row "DAILY-MATTER-COURT-FINDING-OPEN" "Geringfügige Alltagsangelegenheit ist belegt. Eine für sie maßgebliche gerichtliche Bestimmung wurde noch nicht festgestellt."
    smallOpen.findings,
  row "CONTRACT-APPROVED" "Die Genehmigung des hierfür zuständigen Betreuers geht dem anderen Teil bei t51 zu. Der Wirkungsbeginn folgt der gesetzlich zugeordneten Rückwirkung."
    (withHistory normal approvedHistory),
  row "CALL-VOIDS-PRIOR-AND-DEADLINE-EXPIRES" "Eine Aufforderung erreicht den zuständigen Betreuer bei t65. Die an die betreute Person gerichtete Erklärung bei t51 verliert ihre Wirkung. Die rechtlich bestimmte Frist ist bei t80 verstrichen."
    (withHistory normal calledHistory),
  row "DEADLINE-BEFORE-REQUEST" "Für eine Aufforderung mit Zugang t65 wird eine Fristgrenze bei t49 angegeben. Die Chronologie ist widersprüchlich."
    (withHistory normal impossibleDeadline),
  row "COMPETENCE-CHANGE-FOLLOWED-BY-OWN-APPROVAL" "Die eigene Genehmigungsbefugnis zu diesem Geschäft entsteht rechtlich nach Vertragsschluss bei t49. Die betroffene Person genehmigt gegenüber ihrem Vertragspartner bei t51."
    (withHistory normal personalApproval),
  row "WITHDRAWAL-BEFORE-APPROVAL" "Die Kenntnis des auf dieses Geschäft bezogenen Vorbehalts bei Abschluss ist ausdrücklich ausgeschlossen. Der Vertrag ist noch genehmigungsabhängig."
    (withHistory normal withdrawalAllowed),
  row "WITHDRAWAL-KNOWLEDGE-BAR" "Der andere Teil kannte Vorbehalt und fehlende Einwilligung bei Abschluss trotz Behauptung der Einwilligung."
    (withHistory normal withdrawalBar),
  row "FULL-PERFORMANCE-FREE-MEANS" "Der Betreute bewirkt seine vollständige Leistung nachträglich aus Mitteln des Betreuers zur freien Verfügung."
    (withHistory normal paymentHistory),
  row "UNILATERAL-NO-CONSENT" "Das einseitige Geschäft wurde ohne erforderliche Einwilligung vorgenommen."
    (withHistory unilateral (messages unilateral)),
  row "UNILATERAL-REJECTED-MISSING-PROOF" "Einwilligung liegt vor. Die schriftliche Vorlage fehlt. Die einschlägige Zurückweisung bei t46 ist unverzüglich."
    (withHistory unilateral rejectedUnilateral),
  row "UNILATERAL-CAREGIVER-INFORMED-COUNTERPARTY" "Der Betreuer hat die andere Seite bei t36 über seine Einwilligung in Kenntnis gesetzt."
    (withHistory unilateral noticeBeforeRejection),
  row "EMPLOYMENT-AUTHORITY" "Die rechtlich entsprechend anwendbare Arbeitsermächtigung deckt genau die Erklärung."
    correspondingEmployment.findings,
  row "ENTERPRISE-AUTHORITY" "Die rechtlich entsprechend anwendbare Erwerbsgeschäftsermächtigung und notwendige Gerichtsgenehmigung erfassen genau das Geschäft."
    correspondingEnterprise.findings,
  row "COURT-EXCEPTION-TO-WORK-AUTHORITY" "Bedarf gerichtlicher Genehmigung für den konkreten Vertrag ist festgestellt."
    authorityCourtException.findings,
  row "RECEIPT-CARETAKER" "Die eingehende Willenserklärung erreicht den zuständigen Betreuer."
    accessCaretaker.findings,
  row "RECEIPT-BY-PROTECTED-PERSON-LEGAL-ADVANTAGE" "Die konkrete eingehende Willenserklärung ist rechtlich lediglich vorteilhaft und erreicht die betreute Person selbst."
    accessPersonal.findings,
  row "LIMITATION-UNTIL-LEGAL-BOUNDARY" "Die Schutzlage endete t62. Die für den Anspruch rechtlich festgestellte Mindestfrist reicht über den Stichtag hinaus."
    minimumStillProtected.findings,
  row "LIMITATION-PROCEDURAL-CAPACITY" "Prozessfähigkeit in genau dieser Angelegenheit ist festgestellt."
    ({ limitation with hasProceduralCapacity := .yes } : LimitationReview).findings]

end Examples

def package : Package := ⟨"adult-care-consent-reservation", "Einwilligungsvorbehalt und entsprechende Rechtsfolgen nach § 1825 BGB", Examples.cases⟩

end GermanLegalLean.BGB.AdultCareConsentReservation
