import GermanLegalLean.Statutes.BGB.ContinuedCommunitySuccession

namespace GermanLegalLean.BGB.ContinuedCommunityEnding

open FamilySupport ContinuedCommunityEntry ContinuedCommunityRefusal ContinuedCommunityAssets ContinuedCommunitySuccession
open KinshipAndParentage (Event)

abbrev mayEndSource := "bgb.1492.1.1.survivor-may-terminate-at-any-time"
abbrev declarationSource := "bgb.1492.1.2.publicly-authenticated-declaration-to-responsible-probate-court"
abbrev noticeDescendantSource := "bgb.1492.1.3.notice-to-entitled-descendants"
abbrev noticeFamilySource := "bgb.1492.1.3.notice-to-family-court-when-survivor-is-legal-representative"
abbrev noticeCareSource := "bgb.1492.1.3.notice-to-supervisory-court-when-care-exists"
abbrev agreementSource := "bgb.1492.2.1.survivor-and-entitled-descendants-may-contract-to-end"
abbrev notarialSource := "bgb.1492.2.2.contract-requires-notarial-form"
abbrev approvalSource := "bgb.1492.3.1.directed-supervisory-court-approval-for-carer"
abbrev weddingSource := "bgb.1493.1.1.remarriage-terminates-continuation"
abbrev partnershipSource := "bgb.1493.1.1.establishment-of-civil-partnership-terminates-continuation"
abbrev announcementSource := "bgb.1493.2.1.notice-of-intended-remarriage-and-inventory"
abbrev preparationSource := "bgb.1493.2.1.terminate-and-bring-about-partition-before-remarriage"
abbrev permissionSource := "bgb.1493.2.2.court-may-permit-later-termination-and-partition"
abbrev careProtectionSource := "bgb.1493.2.3.corresponding-application-with-supervisory-court-for-protected-adult"
abbrev registrarSource := "bgb.1493.3.1.registry-office-reports-marriage-registration-to-family-court"
abbrev deathSource := "bgb.1494.1.1.death-of-survivor-terminates-continuation"
abbrev declaredDeathSource := "bgb.1494.2.1.missing-person-law-effective-death-time-terminates-continuation"

structure EndContext where
  c : ActiveContinuation
  survivor : String
  effectsAt : Event
  sameCommunityStillExistedAtEarlierRelevantEvent : Evidence := .unknown
  earlierStartWithinSameTick : Evidence := .unknown
  deriving Repr

def EndContext.historical (r : EndContext) (source : String) : Guard :=
  let c := r.c
  let d := c.review.death
  .all [c.opened,
    .check "Der beendende Vorgang betrifft den überlebenden Ehegatten genau dieser Fortsetzung" (r.survivor == d.survivor),
    r.effectsAt.byCutoff source "Der beim früheren Ereignis eintretende rechtliche Zeitpunkt ist belegt" d.assessedAt,
    (match d.died.time,r.effectsAt.time with
    | some started,some stopped =>
      if started == stopped then fact source "Die konkret fortgesetzte Gütergemeinschaft wurde innerhalb der Zeitmarke zuerst wirksam begründet"
        r.earlierStartWithinSameTick
      else .check "Der konkret beendende Vorgang liegt nach dem ursprünglichen Eintritt der Fortsetzung" (started < stopped)
    | _,_ => gap source "Der rechtliche Beginn und das konkret beendende Ereignis sind zeitlich festgestellt"),
    fact source "Dieselbe fortgesetzte Gütergemeinschaft bestand unmittelbar vor dem beendenden Vorgang"
      r.sameCommunityStillExistedAtEarlierRelevantEvent]

def EndContext.checkedAgainstCurrent (r : EndContext) (ends : Guard) (source : String) : Guard :=
  if ends.established && (r.c.continuedPoolStillExistsAtAssessment == .yes ||
      r.c.continuedPoolStillExistsAtAssessment == .disputed) then
    .all [ends,fact source "Ein rechtlich wirksames Ende und gleichzeitiger Fortbestand derselben Gütergemeinschaft sind widersprüchlich belegt"
      .disputed]
  else ends

structure SurvivorTerminationDeclaration where
  id : String
  person : String
  estate : String
  court : String
  delivered : Event
  competentCourtForOriginalEstate : Evidence := .unknown
  publiclyCertified : Evidence := .unknown
  clearlyTerminatesThisContinuation : Evidence := .unknown
  followsFirstDeathWithinSameTick : Evidence := .unknown
  deriving Repr

structure SurvivorTerminationContract where
  id : String
  mass : String
  concluded : Event
  roster : InterestRoster
  signatures : List WaiverSignature
  survivorLegallyAssented : Evidence := .unknown
  notarialInstrumentsSufficient : Evidence := .unknown
  deriving Repr

inductive SurvivorEndInstrument where
  | declaration (entry : SurvivorTerminationDeclaration)
  | contract (entry : SurvivorTerminationContract)
  | unknown | disputed
  deriving Repr

inductive EndRepresentative where
  | personally (canActLegallyInThisCase : Evidence)
  | carer (appointed : String) (empoweredForExactlyThisAct : Evidence) (approval : Option CareApprovalOrder)
      (laterApprovalHasInstrumentTiming : Evidence)
  | unknown | disputed
  deriving Repr

structure SurvivorTermination where
  context : EndContext
  choice : SurvivorEndInstrument
  representation : EndRepresentative
  deriving Repr

def SurvivorTermination.ordinaryAbility (r : SurvivorTermination) : Guard :=
  .all [r.context.c.active mayEndSource,
    .check "Die Befugnis steht dem Überlebenden genau dieser Gütergemeinschaft zu"
      (r.context.survivor == r.context.c.review.death.survivor)]

def SurvivorTermination.recordedDeclaration (r : SurvivorTermination) : Guard :=
  let d := r.context.c.review.death
  match r.choice with
  | .declaration statement =>
    if statement.estate != d.estateId || statement.person != d.survivor then
      gap declarationSource "Die eingegangene Erklärung betrifft denselben zuerst Verstorbenen und seine fortgesetzte Gütergemeinschaft"
    else .all [r.context.c.opened,
      .check "Die konkrete Erklärung und das gesetzlich zuständige Nachlassgericht sind bezeichnet"
        (!statement.id.isEmpty && !statement.court.isEmpty),
      statement.delivered.byCutoff declarationSource "Die konkret zugeordnete Erklärung ist beim Gericht eingegangen" d.assessedAt,
      (match d.died.time,statement.delivered.time with
      | some first,some arrived =>
        if first == arrived then fact declarationSource "Der gerichtliche Eingang folgte innerhalb derselben Zeitmarke auf den ursprünglichen Todesfall"
          statement.followsFirstDeathWithinSameTick
        else .check "Der konkrete gerichtliche Eingang liegt nach Eintritt der Fortsetzung durch den ursprünglichen Todesfall"
          (first < arrived)
      | _,_ => gap declarationSource "Ursprünglicher Todesfall und gerichtlicher Eingang sind zeitlich zugeordnet"),
      fact declarationSource "Das konkret bezeichnete Gericht ist für den ursprünglichen Nachlass zuständig"
        statement.competentCourtForOriginalEstate,
      fact declarationSource "Die konkrete Erklärung wurde öffentlich beglaubigt" statement.publiclyCertified,
      fact declarationSource "Die Erklärung ordnet ausdrücklich die Aufhebung genau dieser fortgesetzten Gütergemeinschaft an"
        statement.clearlyTerminatesThisContinuation]
  | .contract _ => .bottom
  | .unknown => gap declarationSource "Eine öffentlich beglaubigte Erklärung für den konkret zugeordneten Nachlass ist geprüft"
  | .disputed => fact declarationSource "Die Erklärung oder ihre Zuordnung zum zuständigen Gericht ist streitig" .disputed

def SurvivorTermination.announcementTime (r : SurvivorTermination) : Option Tick :=
  match r.choice with
  | .declaration statement => statement.delivered.time
  | .contract agreement => agreement.concluded.time
  | _ => none

def SurvivorTermination.careApproved (r : SurvivorTermination) : Guard :=
  let d := r.context.c.review.death
  match r.representation with
  | .carer actor competent (some order) timing =>
    .all [
      .check "Der mit der Erledigung betraute Betreuer und das konkret zuständige Gericht sind bezeichnet"
        (!actor.isEmpty && actor != d.survivor && !order.court.isEmpty && !order.orderId.isEmpty),
      fact approvalSource "Die Bestellung und der Aufgabenkreis betreffen die konkrete Aufhebung dieser Fortsetzung" competent,
      fact approvalSource "Das Betreuungsgericht war für die Genehmigung gerade dieses Vorgangs zuständig" order.courtCompetentForThisApproval,
      fact approvalSource "Der konkrete Beschluss genehmigt genau die hier bezeichnete Aufhebung"
        order.approvesPreciselyThisDeclaration,
      fact approvalSource "Gericht und Aktenbezug stimmen mit der tatsächlich geprüften Termination überein"
        order.independentlyEstablishedLegalConnection,
      order.issued.byCutoff approvalSource "Der konkret zugeordnete Genehmigungsbeschluss ist erlassen" d.assessedAt,
      order.becameFinal.byCutoff approvalSource "Der konkret zugeordnete Genehmigungsbeschluss ist rechtskräftig" d.assessedAt,
      (match order.issued.time,order.becameFinal.time,r.announcementTime,r.context.effectsAt.time with
      | some issued,some final,some filed,some effect =>
        .all [.check "Rechtskraft tritt frühestens zugleich mit dem Erlass ein" (issued ≤ final),
          match order.timing with
          | .prior => .check "Vorherige Genehmigung war bei Erklärung oder Vertrag bereits wirksam"
              (final ≤ filed && filed == effect)
          | .subsequent start =>
            .all [start.byCutoff approvalSource "Das konkret zugeordnete Genehmigungsverfahren ist geführt worden" d.assessedAt,
              (match start.time with
              | some began => .check "Beginn des nachträglichen Genehmigungsverfahrens und Eingang liegen spätestens bei Erlass vor"
                  (began ≤ issued && filed ≤ issued && filed < final)
              | none => gap approvalSource "Verfahrensbeginn und Erlass sind zeitlich zugeordnet"),
              match r.choice with
              | .declaration _ => .check "Die nachträglich genehmigte Betreuererklärung wird mit Rechtskraft wirksam"
                  (effect == final)
              | .contract _ => fact approvalSource "Der besondere gesetzliche Wirkungszeitpunkt des nachträglich genehmigten Vertrages ist für den konkreten Abschluss geprüft"
                  timing
              | _ => gap approvalSource "Der konkret nachträglich genehmigte Aufhebungsweg ist geprüft"]]
      | _,_,_,_ => gap approvalSource "Erlass, Rechtskraft, tatsächlicher Zugang und wirksamer Aufhebungszeitpunkt sind einander zugeordnet")]
  | .carer .. => gap approvalSource "Die betreuungsgerichtliche Genehmigung gerade dieser Aufhebung ist geprüft"
  | .personally _ => .bottom
  | .unknown => gap approvalSource "Einschlägiger Aufgabenkreis und betreuungsgerichtliche Genehmigung sind geprüft"
  | .disputed => fact approvalSource "Stellung des Betreuers und konkret zugeordnete Genehmigung sind streitig" .disputed

def SurvivorTermination.representationEffective (r : SurvivorTermination) : Guard :=
  match r.representation with
  | .personally proven => .all [
    fact mayEndSource "Der Überlebende konnte den konkret bezeichneten Vorgang rechtlich selbst vornehmen" proven,
    match r.announcementTime,r.context.effectsAt.time with
    | some acted,some operation =>
      .check "Bei persönlicher Aufhebung stimmt der konkrete Wirksamkeitszeitpunkt mit dem rechtlich zugeordneten Vorgang überein"
        (acted == operation)
    | _,_ => gap mayEndSource "Erklärung oder Vertrag und der dadurch bestimmte Wirkungstag sind einander zugeordnet"]
  | _ => r.careApproved

def SurvivorTerminationContract.signed (r : SurvivorTerminationContract) (person : String) (closed : Tick) : Guard :=
  let proofs := r.signatures.filter (fun s => s.participant == person && s.document == r.id &&
    s.atTime ≤ closed && !s.individualNotarialInstrument.isEmpty)
  if proofs.isEmpty then gap agreementSource "Die rechtlich zugeordnete notarielle Erklärung dieses anderen Beteiligten ist geprüft"
  else fact agreementSource "Die notariell beurkundete Erklärung dieser rechtlich beteiligten Person war beim Abschluss wirksam"
    (descendanceEvidence (proofs.map (·.boundAtConclusion)))

def SurvivorTermination.byAgreement (r : SurvivorTermination) : Guard :=
  let a := r.context
  let c := a.c
  match r.choice with
  | .contract agreement => .all [a.historical agreementSource,r.representationEffective,
    .check "Vertragsanlage und fortgesetzte Gütergemeinschaft sind einander zugeordnet"
      (!agreement.id.isEmpty && agreement.mass == c.continuedPool),
    agreement.concluded.byCutoff agreementSource "Der konkrete Vertrag ist rechtswirksam geschlossen" c.review.death.assessedAt,
    fact agreementSource "Der Überlebende hat dem konkret notariell zugeordneten Vertrag rechtswirksam zugestimmt"
      agreement.survivorLegallyAssented,
    fact agreementSource "Der vollständige Kreis der bei Abschluss noch anteilsberechtigten Abkömmlinge ist ermittelt"
      agreement.roster.allRemainingLegallyIdentified,
    fact notarialSource "Die konkret zugeordneten Vertragserklärungen erfüllen die gesetzlich erforderliche notarielle Beurkundungsform"
      agreement.notarialInstrumentsSufficient,
    match agreement.concluded.time with
    | some when => .all (agreement.roster.people.map fun person =>
      let entitled := agreement.roster.forPerson c a.survivor when person agreementSource
      .any [.deny entitled,.all [entitled,agreement.signed person when]])
    | none => gap agreementSource "Verbleibende Beteiligte und einzelne Vertragserklärungen sind zum Abschluss eingeordnet"]
  | .declaration _ => .bottom
  | .unknown => gap agreementSource "Der mögliche wirksame Aufhebungsvertrag mit allen notwendigen Beteiligten ist geprüft"
  | .disputed => fact agreementSource "Der Aufhebungsvertrag oder seine rechtliche Wirksamkeit ist streitig" .disputed

def SurvivorTermination.byDeclaration (r : SurvivorTermination) : Guard := .all [
  r.context.historical declarationSource,r.recordedDeclaration,r.representationEffective]

def SurvivorTermination.ends (r : SurvivorTermination) : Guard :=
  r.context.checkedAgainstCurrent (.any [r.byDeclaration,r.byAgreement]) mayEndSource

inductive NotificationTarget where
  | participant (identifiesAsEntitled : ContinuedInterest)
  | familyCourt (court : String) (child : ContinuedInterest)
      (survivorLegallyRepresentsExactlyThisPerson : Evidence)
  | supervisoryCourt (court : String) (specificExistingCareForThisMatter : Evidence)
  deriving Repr

def SurvivorTermination.notification (r : SurvivorTermination) (target : NotificationTarget) : Branch String :=
  let a := r.context
  let c := a.c
  let (recipient,source,recipientGuard) := match target,r.announcementTime with
    | .participant descendant,some actual =>
      (descendant.person,noticeDescendantSource,descendant.qualified c actual noticeDescendantSource)
    | .familyCourt court descendant identifies,some actual =>
      (court,noticeFamilySource,.all [
        .check "Das für den konkret geschützten Abkömmling zuständige Familiengericht ist bezeichnet" !court.isEmpty,
        descendant.qualified c actual noticeFamilySource,
        fact noticeFamilySource "Der Überlebende ist rechtlich gesetzlicher Vertreter gerade dieses Abkömmlings" identifies])
    | .supervisoryCourt court identified,_ =>
      (court,noticeCareSource,.all [
        .check "Das für die konkret bestehende Betreuung zuständige Betreuungsgericht ist bezeichnet" !court.isEmpty,
        fact noticeCareSource "Eine dem Vorgang rechtlich zugeordnete Betreuung besteht in der konkreten Angelegenheit" identified])
    | _,_ => ("Beteiligtenstellung offen",noticeDescendantSource,
      gap noticeDescendantSource "Die Beteiligtenstellung ist zum Eingang der konkreten Erklärung festgestellt")
  emit "nachlassgericht-soll-aufhebungserklaerung-mitteilen" (c.continuedPool ++ " / " ++ recipient)
    "Das zuständige Nachlassgericht soll die konkret eingegangene Aufhebungserklärung dem bezeichneten Berechtigten oder Gericht mitteilen."
    [source] (.all [r.recordedDeclaration,recipientGuard]) r.announcementTime

def SurvivorTermination.rules (r : SurvivorTermination) : List (Branch String) :=
  let a := r.context
  let subject := a.c.continuedPool ++ " / " ++ a.survivor
  let time := a.effectsAt.time
  [emit "ueberlebender-kann-fortsetzung-jederzeit-aufheben" subject
    "Der überlebende Ehegatte kann die konkret fortbestehende fortgesetzte Gütergemeinschaft jederzeit aufheben."
    [mayEndSource] r.ordinaryAbility (some a.c.review.death.assessedAt),
   emit "aufhebung-durch-oeffentlich-beglaubigte-gerichtserklaerung" subject
    "Die fortgesetzte Gütergemeinschaft wird durch die konkret rechtlich wirksame öffentlich beglaubigte Erklärung gegenüber dem zuständigen Nachlassgericht aufgehoben."
    [declarationSource] (a.checkedAgainstCurrent r.byDeclaration declarationSource) time,
   emit "aufhebung-durch-vertrag-mit-allen-anteilsberechtigten" subject
    "Die Aufhebung erfolgt aufgrund des Vertrags des Überlebenden mit den konkret erforderlichen anteilsberechtigten Abkömmlingen."
    [agreementSource,notarialSource] (a.checkedAgainstCurrent r.byAgreement agreementSource) time,
   emit "betreuungsgerichtliche-genehmigung-fuer-konkrete-aufhebung-durch-betreuer" subject
    "Für die durch den Betreuer des Überlebenden vorgenommene konkret zugeordnete Aufhebung ist die erforderliche betreuungsgerichtliche Genehmigung geprüft."
    [approvalSource] r.careApproved time]

inductive MarriageTransition where
  | remarries (ceremony : String) (validLegalMarriage : Evidence)
  | partnership (legalAct : String) (validLegalEstablishment : Evidence)
  | unknown | disputed
  deriving Repr

def MarriageTransition.source : MarriageTransition → String
  | .partnership .. => partnershipSource
  | _ => weddingSource

structure LaterUnion where
  context : EndContext
  route : MarriageTransition
  deriving Repr

def LaterUnion.ends (r : LaterUnion) : Guard :=
  let source := r.route.source
  r.context.checkedAgainstCurrent (.all [r.context.historical source,
    match r.route with
    | .remarries ceremony lawful => .all [
      .check "Die konkret nachgewiesene erneute Eheschließung ist bezeichnet" !ceremony.isEmpty,
      fact source "Der konkret überlebende Ehegatte hat rechtlich wirksam wieder geheiratet" lawful]
    | .partnership ceremony lawful => .all [
      .check "Der zugeordnete Vorgang zur Begründung der Lebenspartnerschaft ist bezeichnet" !ceremony.isEmpty,
      fact source "Der überlebende Ehegatte hat eine nach der rechtlich anwendbaren Ordnung wirksame Lebenspartnerschaft begründet" lawful]
    | .disputed => fact source "Die spätere wirksame Eheschließung oder Begründung einer Lebenspartnerschaft ist streitig" .disputed
    | .unknown => gap source "Eine spätere wirksame Eheschließung oder Begründung einer Lebenspartnerschaft ist geprüft"]) source

def LaterUnion.rule (r : LaterUnion) : Branch String :=
  emit "vorhandene-fortsetzung-endet-bei-bestimmter-neuer-verbindung"
    (r.context.c.continuedPool ++ " / " ++ r.context.survivor)
    (match r.route with
      | .partnership .. => "Die fortgesetzte Gütergemeinschaft endet mit der im konkreten Fall rechtlich wirksamen Begründung dieser Lebenspartnerschaft."
      | _ => "Die fortgesetzte Gütergemeinschaft endet mit der rechtlich wirksamen Wiederheirat des Überlebenden.")
    [r.route.source] r.ends r.context.effectsAt.time

inductive RemarriageProtection where
  | minor (legallyMinorAtRelevantTime : Evidence) (familyCourt : String)
  | adultInCare (assetsWithinCarersTasks : Evidence) (supervisoryCourt : String)
  | neither (confirmed : Evidence)
  | unknown | disputed
  deriving Repr

structure RemarriageIntent where
  c : ActiveContinuation
  participant : ContinuedInterest
  survivor : String
  plan : String
  intended : Event
  actualIntentionToRemarry : Evidence := .unknown
  existingContinuationAtIntention : Evidence := .unknown
  protection : RemarriageProtection
  deriving Repr

def RemarriageIntent.recipient (r : RemarriageIntent) : String :=
  match r.protection with | .minor _ court | .adultInCare _ court => court | _ => ""

def RemarriageIntent.careRefs (r : RemarriageIntent) : List String :=
  match r.protection with | .adultInCare .. => [careProtectionSource] | _ => []

def RemarriageIntent.bound (r : RemarriageIntent) : Guard := .all [
  r.c.opened,
  .check "Der Überlebende und sein konkreter Plan sind genau dieser fortgesetzten Gütergemeinschaft zugeordnet"
    (r.survivor == r.c.review.death.survivor && !r.plan.isEmpty),
  r.intended.byCutoff announcementSource "Die Absicht einer Wiederverheiratung ist im konkreten Fall zeitlich festgestellt"
    r.c.review.death.assessedAt,
  (match r.c.review.death.died.time,r.intended.time with
  | some start,some intention => .check "Die konkret angezeigte Absicht fällt in die Zeit ab Eintritt der Fortsetzung" (start ≤ intention)
  | _,_ => gap announcementSource "Eintritt und beabsichtigte Wiederverheiratung sind zeitlich zugeordnet"),
  fact announcementSource "Die Fortsetzung bestand im Zeitpunkt der konkret zugeordneten Wiederverheiratungsabsicht"
    r.existingContinuationAtIntention,
  fact announcementSource "Der Überlebende beabsichtigt tatsächlich eine erneute Eheschließung" r.actualIntentionToRemarry,
  match r.intended.time with
  | some atTime => r.participant.qualified r.c atTime announcementSource
  | none => gap announcementSource "Stellung des konkreten Anteilsberechtigten ist zeitlich zur Absicht eingeordnet"]

def RemarriageIntent.protected (r : RemarriageIntent) : Guard :=
  .all [r.bound,
    match r.protection with
    | .minor minor court => .all [
      .check "Das zuständige Familiengericht ist näher bezeichnet" !court.isEmpty,
      fact announcementSource "Ein konkret anteilsberechtigter Abkömmling ist zum maßgeblichen Zeitpunkt minderjährig" minor]
    | .adultInCare assets court => .all [
      .check "Das zuständige Betreuungsgericht für die entsprechende Anwendung ist näher bezeichnet" !court.isEmpty,
      fact careProtectionSource "Die Sorge um das konkret geprüfte Vermögen des anteilsberechtigten Abkömmlings gehört zum Aufgabenkreis eines Betreuers"
        assets]
    | .neither .yes => .bottom
    | .neither .disputed | .disputed => fact announcementSource "Minderjährigkeit oder entsprechender betreuungsgerichtlicher Schutz sind streitig" .disputed
    | _ => gap announcementSource "Der gesetzlich maßgebliche Schutz gerade dieses anteilsberechtigten Abkömmlings ist geprüft"]

structure DefermentOrder where
  court : String
  order : String
  plan : String
  issued : Event
  operative : Event
  familyOrCareCourtCompetent : Evidence := .unknown
  legallyGovernsTheTimeOfThesePreparations : Evidence := .unknown
  postponesEndingUntilMarriage : Evidence := .unknown
  allowsLaterPartition : Evidence := .unknown
  deriving Repr

def DefermentOrder.basis (o : DefermentOrder) (r : RemarriageIntent) : Guard :=
  .all [r.protected,
    .check "Die wirksame gerichtliche Gestattung ist demselben Plan und dem zuständigen Gericht zugeordnet"
      (o.court == r.recipient && !o.order.isEmpty && o.plan == r.plan),
    fact permissionSource "Das für die konkrete Regelung zuständige Gericht hat diese Gestattung getroffen" o.familyOrCareCourtCompetent,
    o.issued.byCutoff permissionSource "Die konkrete gerichtliche Gestattung ist erlassen" r.c.review.death.assessedAt,
    o.operative.byCutoff permissionSource "Die konkrete gerichtliche Gestattung ist wirksam geworden" r.c.review.death.assessedAt,
    fact permissionSource "Die wirksame Gestattung betrifft die zeitliche Durchführung genau dieser noch maßgeblichen Schritte"
      o.legallyGovernsTheTimeOfThesePreparations,
    match o.issued.time,o.operative.time with
    | some issued,some operative => .check "Wirksamkeit der Gestattung liegt bei oder nach Erlass" (issued ≤ operative)
    | _,_ => gap permissionSource "Erlass und Wirksamkeit der Gestattung sind zeitlich zugeordnet"]

def RemarriageIntent.rules (r : RemarriageIntent) (order : Option DefermentOrder) : List (Branch String) :=
  let subject := r.c.continuedPool ++ " / " ++ r.plan ++ " / " ++ r.recipient
  let time := r.intended.time
  let allowance := fun (condition : DefermentOrder → Evidence) => match order with
    | some court => .all [court.basis r,fact permissionSource "Die konkrete rechtliche Gestattung umfasst diesen einzelnen Schritt" (condition court)]
    | none => gap permissionSource "Eine rechtlich zugeordnete Gestattung des zuständigen Gerichts ist für diesen konkreten Schritt geprüft"
  [emit "absicht-der-wiederverheiratung-an-zustaendiges-gericht-anzeigen" subject
    "Der Überlebende hat die konkret zugeordnete Absicht der Wiederverheiratung dem zuständigen Gericht anzuzeigen."
    (announcementSource :: r.careRefs) r.protected time,
   emit "verzeichnis-des-fortgesetzten-gesamtguts-einreichen" subject
    "Der Überlebende hat das Verzeichnis des fortgesetzten Gesamtguts beim zuständigen Gericht einzureichen."
    (announcementSource :: r.careRefs) r.protected time,
   emit "fortgesetzte-guetergemeinschaft-aufheben-und-auseinandersetzen" subject
    "Der Überlebende hat die konkrete fortgesetzte Gütergemeinschaft aufzuheben und die Auseinandersetzung herbeizuführen. Etwaige gerichtliche Gestattungen bestimmen den Zeitpunkt."
    (preparationSource :: r.careRefs) r.protected time,
   emit "gericht-ist-zur-gestattung-der-zeitlichen-verschiebung-befugt" subject
    "Das zuständige Gericht kann in dieser Schutzlage die Aufhebung bis zur Eheschließung und eine spätere Auseinandersetzung gestatten."
    (permissionSource :: r.careRefs) r.protected time,
   emit "gericht-gestattet-aufhebung-bis-zur-eheschliessung-aufzuschieben" subject
    "Die konkret zugeordnete gerichtliche Gestattung erlaubt, die Aufhebung bis zur Eheschließung aufzuschieben."
    (permissionSource :: r.careRefs) (allowance (·.postponesEndingUntilMarriage)) (order.bind (·.operative.time)),
   emit "gericht-gestattet-spaetere-auseinandersetzung" subject
    "Die konkret zugeordnete gerichtliche Gestattung erlaubt die spätere Auseinandersetzung."
    (permissionSource :: r.careRefs) (allowance (·.allowsLaterPartition)) (order.bind (·.operative.time))]

structure MarriageRegistration where
  c : ActiveContinuation
  marryingSurvivor : String
  registryOffice : String
  application : String
  registered : Event
  preciselyThisRemarriageRegistration : Evidence := .unknown
  registeredWhileThisContinued : Evidence := .unknown
  deriving Repr

def MarriageRegistration.rule (r : MarriageRegistration) : Branch String :=
  emit "standesamt-teilt-anmeldung-der-eheschliessung-familiengericht-mit" (r.registryOffice ++ " / " ++ r.application)
    "Das konkret befasste Standesamt hat die Anmeldung der Eheschließung dem Familiengericht mitzuteilen."
    [registrarSource] (.all [r.c.opened,
      .check "Standesamt, Anmeldung und der konkret erneut heiratende Überlebende sind bezeichnet"
        (!r.application.isEmpty && !r.registryOffice.isEmpty && r.c.review.death.survivor == r.marryingSurvivor),
      r.registered.byCutoff registrarSource "Die konkret bezeichnete Anmeldung der Eheschließung ist tatsächlich erfolgt"
        r.c.review.death.assessedAt,
      (match r.c.review.death.died.time,r.registered.time with
      | some start,some registered => .check "Der ursprüngliche Todesfall ging der Anmeldung der Wiederverheiratung voraus" (start ≤ registered)
      | _,_ => gap registrarSource "Ursprünglicher Todesfall und Anmeldung der Wiederverheiratung sind zeitlich zugeordnet"),
      fact registrarSource "Die Anmeldung ist der in diesem Zeitpunkt fortgesetzten Gütergemeinschaft zugeordnet"
        r.registeredWhileThisContinued,
      fact registrarSource "Die konkrete Anmeldung bezieht sich rechtlich auf die beabsichtigte Wiederverheiratung dieses Überlebenden"
        r.preciselyThisRemarriageRegistration]) r.registered.time

inductive MissingPersonDisposition where
  | declaredDead | fixedTimeOfDeath
  deriving Repr

structure MissingPersonDecision where
  court : String
  decision : String
  person : String
  issued : Event
  becameOperative : Event
  determinedDeathAt : Tick
  kind : MissingPersonDisposition
  legallyBindingDeterminationUnderMissingPersonsLaw : Evidence := .unknown
  evidenceAgainstThePresumedTime : Evidence := .unknown
  deriving Repr

inductive SurvivorDeathBasis where
  | observedDeath (diedInFact : Evidence)
  | judicialMissingPerson (determination : MissingPersonDecision)
  | unknown | disputed
  deriving Repr

structure SurvivorDeath where
  context : EndContext
  basis : SurvivorDeathBasis
  deriving Repr

def SurvivorDeath.ends (r : SurvivorDeath) : Guard :=
  let a := r.context
  let source := match r.basis with | .judicialMissingPerson _ => declaredDeathSource | _ => deathSource
  a.checkedAgainstCurrent (.all [a.historical source,
    match r.basis with
    | .observedDeath proved => fact source "Der konkrete überlebende Ehegatte ist zum nachgewiesenen Zeitpunkt tatsächlich verstorben" proved
    | .judicialMissingPerson order => .all [
      .check "Die konkrete rechtswirksame gerichtliche Entscheidung bezeichnet diesen Überlebenden und genau den fiktiven Todeszeitpunkt"
        (!order.court.isEmpty && !order.decision.isEmpty && order.person == a.survivor &&
          a.effectsAt.time == some order.determinedDeathAt),
      order.issued.byCutoff source "Der konkret zugeordnete Beschluss ist erlassen" a.c.review.death.assessedAt,
      order.becameOperative.byCutoff source "Der konkret zugeordnete Beschluss ist rechtlich wirksam geworden" a.c.review.death.assessedAt,
      (match order.issued.time,order.becameOperative.time with
      | some issued,some operative =>
        .check "Der ermittelte Todeszeitpunkt liegt nicht nach dem ergangenen Beschluss"
          (order.determinedDeathAt ≤ issued && issued ≤ operative)
      | _,_ => gap source "Beschlusserlass, Wirksamkeit und vermutete Todeszeit sind rechtlich zugeordnet"),
      fact source "Festsetzung oder Todeserklärung beruht rechtswirksam auf dem Verschollenheitsgesetz"
        order.legallyBindingDeterminationUnderMissingPersonsLaw,
      .deny (fact source "Es liegt ein rechtlich erheblicher Gegenbeleg gegen die konkret festgestellte vermutete Todeszeit vor"
        order.evidenceAgainstThePresumedTime)]
    | .unknown => gap source "Tatsächlicher Tod oder rechtlich beachtliche gerichtliche Todesfeststellung sind geprüft"
    | .disputed => fact source "Die konkret maßgebliche Todeszeit ist streitig" .disputed]) source

def SurvivorDeath.rule (r : SurvivorDeath) : Branch String :=
  let c := r.context
  let subject := c.c.continuedPool ++ " / " ++ c.survivor
  match r.basis with
  | .judicialMissingPerson order =>
    emit "fortsetzung-endet-im-gerichtlich-bestimmten-todeszeitpunkt" subject
      (match order.kind with
      | .declaredDead => "Die fortgesetzte Gütergemeinschaft endet mit dem nach der wirksamen Todeserklärung als Todeszeit geltenden Zeitpunkt."
      | .fixedTimeOfDeath => "Die fortgesetzte Gütergemeinschaft endet mit dem aufgrund des Verschollenheitsgesetzes verbindlich zugeordneten Todeszeitpunkt.")
      [declaredDeathSource] r.ends c.effectsAt.time
  | _ =>
    emit "fortsetzung-endet-mit-tod-des-ueberlebenden" subject
      "Die fortgesetzte Gütergemeinschaft endet mit dem Tod des Überlebenden."
      [deathSource] r.ends c.effectsAt.time

end GermanLegalLean.BGB.ContinuedCommunityEnding
