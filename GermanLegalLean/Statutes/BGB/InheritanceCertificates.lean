import GermanLegalLean.Statutes.BGB.IntestateSuccession
import GermanLegalLean.Statutes.BGB.TestamentaryExecutorDuties
import GermanLegalLean.Statutes.BGB.CompulsoryShareDeprivation

namespace GermanLegalLean.BGB.InheritanceCertificates

open CompulsoryShareBasics (fact gap emit)
open CompulsoryShareDeprivation (strictlyBefore)
open PerformanceBreach (Occurrence)
open Std.Internal (Rat)
open TestamentaryExecutorAssumption (AppointmentRef)

abbrev issueSource := "bgb.2353.1.probate-court-must-issue-certificate-to-an-heir-after-application"
abbrev quotaSource := "bgb.2353.1.certificate-specifies-fractional-inheritance-share"
abbrev withdrawSource := "bgb.2361.1.probate-court-must-withdraw-an-incorrect-certificate"
abbrev powerlessSource := "bgb.2361.2.effective-withdrawal-invalidates-the-certificate"
abbrev returnSource := "bgb.2362.1.1.true-heir-can-demand-return-to-probate-court-from-the-current-possessor"
abbrev infoSource := "bgb.2362.2.1.recipient-must-give-estate-and-location-information-to-the-true-heir"
abbrev furtherSource := "bgb.2363.1.successor-heir-and-executor-have-the-return-claim-under-section2362-first-paragraph"

structure Estate where
  caseId : String
  estate : String
  decedent : String
  probateCourt : String
  asOf : Tick
  normApplies : Evidence := .unknown
  localCompetenceAssessed : Evidence := .unknown
  deriving Repr

def Estate.identified (e : Estate) (s : String) : Guard := .all [
  .check "Erblasser, Nachlass, Akte und bezeichnetes Nachlassgericht sind eindeutig zugeordnet"
    (!e.caseId.isEmpty && !e.estate.isEmpty && !e.decedent.isEmpty && !e.probateCourt.isEmpty),
  fact s "Die gepinnte Fassung gilt für das konkret zugeordnete Verfahren" e.normApplies]

def Estate.competent (e : Estate) (s : String) : Guard := .all [e.identified s,
  fact s "Das konkret bezeichnete Nachlassgericht ist für genau diesen Nachlass zuständig" e.localCompetenceAssessed]

inductive DocumentKind where
  | heirship | executorship
  deriving BEq, Repr

inductive Scope where
  | estate | domesticOnly
  deriving BEq, Repr

inductive Share where
  | sole | fractional (value : Rat) | jointWithoutStatedShares
  deriving BEq, Repr

def Share.legallyAdmissible : Share → Bool
  | .sole | .jointWithoutStatedShares => true
  | .fractional n => 0 < n && n < 1

def Share.statedFraction : Share → Option Rat
  | .sole => some 1
  | .fractional n => some n
  | .jointWithoutStatedShares => none

structure HeirLine where
  holder : String
  share : Share
  deriving BEq, Repr

inductive RestrictionKind where
  | subsequentSuccession | estateExecutor | curtailedExecutorAdministration | extendedExecutorObligations
  deriving BEq, Repr

structure Restriction where
  kind : RestrictionKind
  clause : String
  holder : String
  extent : String
  deriving BEq, Repr

structure OfficeLine where
  executor : String
  appointment : AppointmentRef
  deriving BEq, Repr

inductive Contents where
  | inheritance (namedHeirs : List HeirLine)
  | executor (appointment : OfficeLine)
  deriving BEq, Repr

def Contents.kind : Contents → DocumentKind
  | .inheritance _ => .heirship
  | .executor _ => .executorship

def Contents.holders : Contents → List String
  | .inheritance lines => lines.map (·.holder)
  | .executor position => [position.executor]

def Contents.wellFormed : Contents → Bool
  | .executor position => !position.executor.isEmpty && position.executor == position.appointment.person
  | .inheritance lines =>
    let holders := lines.map (·.holder)
    let shares := lines.filterMap (·.share.statedFraction)
    !holders.isEmpty && holders.all (!·.isEmpty) && holders.eraseDups.length == holders.length &&
      lines.all (·.share.legallyAdmissible) &&
      (if shares.isEmpty then 1 < lines.length
       else shares.length == lines.length && shares.foldl (· + ·) 0 ≤ 1)

structure DocumentKey where
  caseId : String
  estate : String
  decedent : String
  court : String
  version : String
  issuedEvent : String
  issuedAt : Tick
  kind : DocumentKind
  deriving BEq, Repr

structure Certificate where
  estate : Estate
  version : String
  issued : Occurrence
  issuedTo : String
  contents : Contents
  scope : Scope := .estate
  orders : List Restriction := []
  courtActuallyGaveOutThisDocument : Evidence := .unknown
  documentaryStatementsCompletelyRead : Evidence := .unknown
  deriving Repr

def Certificate.key (c : Certificate) : DocumentKey :=
  ⟨c.estate.caseId,c.estate.estate,c.estate.decedent,c.estate.probateCourt,c.version,c.issued.name,c.issued.atTime,c.contents.kind⟩

def Certificate.existedBy (c : Certificate) (when : Tick) (s : String) : Guard := .all [
  c.estate.identified s,
  .check "Die tatsächlich erteilte Fassung, Erteilungsempfänger und Zeitpunkt sind genau bezeichnet"
    (!c.version.isEmpty && !c.issued.name.isEmpty && !c.issuedTo.isEmpty && when ≤ c.estate.asOf),
  c.issued.observed when "Ausgabe der konkret bezeichneten Fassung durch das Nachlassgericht" [s],
  fact s "Das Nachlassgericht hat genau diese Ausfertigung tatsächlich erteilt und in den Verkehr gegeben" c.courtActuallyGaveOutThisDocument]

def Certificate.decoded (c : Certificate) (s : String) : Guard := .all [
  .check "Die Urkunde bezeichnet rechtlich mögliche Rollen und eindeutige Anordnungskennungen"
    (c.contents.wellFormed && !c.contents.holders.contains c.estate.decedent &&
      c.orders.eraseDups.length == c.orders.length &&
      c.orders.all (fun x => !x.clause.isEmpty && !x.holder.isEmpty && !x.extent.isEmpty)),
  (match c.contents with
   | .inheritance _ => .top
   | .executor o => .check "Die ausgewiesene Ernennung gehört zu genau dem Erblasser, der Fallakte und dem in der Urkunde bezeichneten Nachlass"
       (o.appointment.key.caseId == c.estate.caseId && o.appointment.key.estate == c.estate.estate &&
        o.appointment.key.testator == c.estate.decedent && !o.appointment.id.isEmpty)),
  fact s "Aussagen und Begrenzungen genau dieser erteilten Fassung sind vollständig und zuverlässig gelesen"
    c.documentaryStatementsCompletelyRead]

def Certificate.namedHeir (c : Certificate) (person : String) : Option HeirLine :=
  match c.contents with
  | .inheritance entries => entries.find? (·.holder == person)
  | .executor _ => none

def Certificate.identifiesOffice (c : Certificate) (office : AppointmentRef) : Bool :=
  match c.contents with
  | .executor e => e.appointment == office && e.executor == office.person
  | _ => false

def sameEstate (a : Estate) (b : IntestateSuccession.Context) : Bool :=
  a.caseId == b.id && a.estate == b.estate && a.decedent == b.decedent && a.asOf == b.asOf

inductive TrueBasis where
  | ascertainedIntestacy (f : IntestateSuccession.Facts)
  | testamentary (will clause : String) (actuallyInheritedInThisScope : Evidence)
  | otherEstablishedTitle (title : String) (actuallyInheritedInThisScope : Evidence)
  | unknown | disputed

structure TrueHeir where
  estate : IntestateSuccession.Context
  person : String
  quota : Rat
  basis : TrueBasis

def TrueHeir.establishedIn (h : TrueHeir) (e : Estate) (s : String) : Guard := .all [
  e.identified s,h.estate.death,
  .check "Die wirkliche Erbberechtigung ist derselben Person und demselben Erbfall mit möglicher Quote zugeordnet"
    (sameEstate e h.estate && !h.person.isEmpty && h.person != e.decedent && h.quota > 0 && h.quota ≤ 1),
  match h.basis with
  | .ascertainedIntestacy f =>
    if !sameEstate e f.context || f.context.fallAt != h.estate.fallAt then
      gap s "Ermittelte gesetzliche Erbfolge betrifft genau denselben Nachlass und Erbfall"
    else match f.shares with
    | some shares =>
      let atPerson := shares.filter (·.person == h.person)
      .all [f.context.legal,.check "Die Quote folgt aus den tatsächlich ermittelten gesetzlichen Erbteilen dieser Person"
        (!atPerson.isEmpty && IntestateSuccession.shareSum atPerson == h.quota)]
    | none => gap s "Die gesetzliche Erbfolge kann für diesen vollständig belegten Familienbestand berechnet werden"
  | .testamentary w k actual => .all [.check "Konkrete Verfügung und ihre Klausel sind bezeichnet" (!w.isEmpty && !k.isEmpty),
      fact s "Die genau bezeichnete Person hat unter dieser Verfügung im geprüften gesetzlichen Umfang tatsächlich geerbt" actual]
  | .otherEstablishedTitle title actual => .all [.check "Der konkret bestätigte andere Berufungsgrund ist bezeichnet" !title.isEmpty,
      fact s "Die wirkliche Erbenstellung ist aus dem konkret bezeichneten selbständigen Grund festgestellt" actual]
  | .unknown => gap s "Tatsächliche Erbenstellung der genau bezeichneten Person ist ermittelt"
  | .disputed => fact s "Wirkliche Erbenstellung für diesen Nachlass und Ausschnitt ist streitig" .disputed]

inductive RequestedDocument where
  | soleHeirship | fractional (size : Rat)
  | joint (named : List HeirLine) (omitsQuotas : Bool) (requirementsForJointFormAreMet : Evidence)
  | unknown | disputed
  deriving Repr

def RequestedDocument.fits (p : RequestedDocument) (h : TrueHeir) : Guard := match p with
  | .soleHeirship => .check "Die belegt beanspruchte Erbenstellung ist eine Alleinerbenstellung" (h.quota == 1)
  | .fractional q => .check "Der beantragte Erbschein nennt genau den nachgewiesenen Bruchteil" (q > 0 && q < 1 && h.quota == q)
  | .joint named noShares e => .all [
    .check "Die beantragte gemeinschaftliche Urkunde benennt eindeutig mehrere Erben und ist zur Person des Antrags zugeordnet"
      ((Contents.inheritance named).wellFormed && 1 < named.length && named.any (fun line => line.holder == h.person &&
        if noShares then line.share == .jointWithoutStatedShares else line.share.statedFraction == some h.quota) &&
        (noShares || (named.filterMap (·.share.statedFraction)).foldl (· + ·) 0 == 1)),
    fact issueSource "Die für diese gemeinschaftliche Urkunde im FamFG vorgeschriebenen Antrags-, Anteils- und Nachweisvoraussetzungen sind festgestellt" e]
  | .unknown => gap issueSource "Zu erteilender Allein-, Teil- oder gemeinschaftlicher Erbschein ist konkret bestimmt"
  | .disputed => fact issueSource "Rechtlich zulässiger Antragsgegenstand des Erbscheins ist streitig" .disputed

def RequestedDocument.agreesWithCompleteIntestacy (p : RequestedDocument) (h : TrueHeir) : Guard :=
  match p,h.basis with
  | .joint lines withoutQuotas _, .ascertainedIntestacy f =>
    match f.shares with
    | none => gap issueSource "Die vollständige gesetzliche Erbfolge für den gemeinschaftlichen Erbschein ist ermittelt"
    | some shares =>
      let participants := (shares.map (·.person)).eraseDups
      let compatible := lines.length == participants.length && lines.all (fun l =>
        participants.contains l.holder && (withoutQuotas || l.share.statedFraction ==
          some (IntestateSuccession.shareSum (shares.filter (·.person == l.holder)))))
      if compatible then .top
      else fact issueSource "Namen oder Quoten des beantragten gemeinschaftlichen Erbscheins widersprechen der vollständigen ermittelten Erbfolge" .disputed
  | _,_ => .top

structure Application where
  estate : Estate
  actor : String
  principal : String
  materialRequest : String
  received : Occurrence
  requested : RequestedDocument
  requestOnBehalfOfTheIdentifiedHeirEffective : Evidence := .unknown
  requiredFamFGDetailsAndProofsEstablishedForThisRequest : Evidence := .unknown
  requestedScope : Scope := .estate
  domesticAndForeignClassificationUnder352c : Evidence := .unknown

def Application.eligible (a : Application) (h : TrueHeir) : Guard := .all [a.estate.competent issueSource,
  .check "Konkreter Antrag, eingegangene Erklärung und erbrechtlich bezeichneter Antragsteller sind genau zugeordnet"
    (!a.actor.isEmpty && a.principal == h.person && !a.materialRequest.isEmpty && !a.received.name.isEmpty),
  a.received.observed a.estate.asOf "Der für dieses Nachlassgericht bestimmte Antrag ist eingegangen" [issueSource],
  (if h.estate.fallAt == a.received.atTime then gap issueSource "Erbfall und Antragseingang sind bei gleicher Zeitmarke rechtlich geordnet"
   else .check "Der für einen tatsächlich eingetretenen Erbfall gestellte Antrag ist danach eingegangen" (h.estate.fallAt < a.received.atTime)),
  fact issueSource "Der so bezeichnete Antrag wurde von oder wirksam für diesen Erben gestellt"
    a.requestOnBehalfOfTheIdentifiedHeirEffective,
  h.establishedIn a.estate issueSource,a.requested.fits h,a.requested.agreesWithCompleteIntestacy h,
  fact issueSource "Erforderliche Angaben und Nachweise ergeben sich für diesen konkreten Antrag aus dem FamFG"
    a.requiredFamFGDetailsAndProofsEstablishedForThisRequest,
  match a.requestedScope with
  | .estate => .top
  | .domesticOnly => fact issueSource "Beschränkung auf bestimmt inländische Gegenstände wurde für eine Erbschaft mit Auslandsgegenständen rechtlich geprüft"
      a.domesticAndForeignClassificationUnder352c]

inductive DecisionStatus where
  | common (noOpposingDeclaredWillAfterReview : Evidence)
  | inOpposition (final : Occurrence) (confirmedFormalFinality : Evidence)
  | unknown | disputed
  deriving Repr

structure IssuanceDecision where
  estate : String
  court : String
  request : String
  ruling : Occurrence
  relevantFactsAscertainedInThisRuling : Evidence := .unknown
  approves : Evidence := .unknown
  status : DecisionStatus := .unknown

def IssuanceDecision.ready (d : IssuanceDecision) (a : Application) : Guard := .all [
  .check "Entscheidung, Gericht und zugrunde liegender Antrag sind eindeutig derselben Akte zugeordnet"
    (d.estate == a.estate.estate && d.court == a.estate.probateCourt && d.request == a.materialRequest && !d.ruling.name.isEmpty),
  d.ruling.observed a.estate.asOf "Beschluss über den konkreten Erbscheinsantrag" [issueSource],
  strictlyBefore a.received d.ruling issueSource "Der Beschluss beruht auf dem vorher eingegangenen konkreten Antrag",
  fact issueSource "Das Nachlassgericht hält die hierfür erforderlichen Tatsachen im Beschluss für festgestellt"
    d.relevantFactsAscertainedInThisRuling,
  fact issueSource "Beschluss ist auf Erteilung genau des geprüften Erbscheins gerichtet" d.approves,
  match d.status with
  | .common reviewed => fact issueSource "Der Beschluss widerspricht nach der konkreten Akte keinem erklärten Willen eines Beteiligten" reviewed
  | .inOpposition final proved => .all [
      .check "Die Rechtskraft des Beschlusses wird durch ein eindeutig bezeichnetes Ereignis belegt" !final.name.isEmpty,
      final.observed a.estate.asOf "Rechtskraft nach ausdrücklich entgegenstehendem Willen eines Beteiligten" [issueSource],
      strictlyBefore d.ruling final issueSource "Rechtskraft des widersprochenen Beschlusses ist nach seinem Erlass eingetreten",
      fact issueSource "Die formelle Rechtskraft gerade des zugeordneten Beschlusses ist festgestellt" proved]
  | .unknown => gap issueSource "Beteiligtenwille und gegebenenfalls erforderliche formelle Rechtskraft sind ausgewertet"
  | .disputed => fact issueSource "Der für diesen Beschluss maßgebliche Verfahrensstand ist streitig" .disputed]

structure ApplicationReview where
  application : Application
  heir : TrueHeir
  courtOrder : Option IssuanceDecision := none

def ApplicationReview.rightToCertificate (r : ApplicationReview) : Guard := r.application.eligible r.heir

def ApplicationReview.readyToIssue (r : ApplicationReview) : Guard := .all [r.rightToCertificate,
  r.courtOrder.elim (gap issueSource "Der gemäß FamFG für genau diesen Antrag notwendige Beschluss und seine sofortige Wirkung sind geprüft")
    (·.ready r.application)]

def ApplicationReview.fractionRecorded (r : ApplicationReview) : Guard := .all [r.rightToCertificate,
  match r.application.requested with
  | .fractional _ => .top
  | .joint _ false _ => .check "Für diese Rechtsstellung ist die in der gemeinsamen Urkunde angegebene Quote kleiner als eins" (r.heir.quota < 1)
  | .soleHeirship | .joint _ true _ => .bottom
  | .unknown => gap quotaSource "Antragsumfang und konkrete Rechtsstellung sind festgestellt"
  | .disputed => fact quotaSource "Quotenangabe in der konkret beurteilten Erbscheinform ist streitig" .disputed]

structure IssuedForApplication where
  certificate : Certificate
  applicationId : String
  orderId : String
  associatedIssuanceIsEstablished : Evidence := .unknown

def IssuedForApplication.fits (s : IssuedForApplication) (r : ApplicationReview) : Guard :=
  let a := r.application
  let c := s.certificate
  let potentialContents := match a.requested with
    | .soleHeirship => .inheritance [⟨r.heir.person,.sole⟩]
    | .fractional p => .inheritance [⟨r.heir.person,.fractional p⟩]
    | .joint lines _ _ => .inheritance lines
    | .unknown | .disputed => .inheritance []
  .all [r.readyToIssue,c.existedBy a.estate.asOf issueSource,c.decoded issueSource,
    .check "Gerichtszuständigkeit, Urkundenfassung, Antrag und Erteilungsempfänger gehören genau zum selben Verfahren"
      (c.estate.caseId == a.estate.caseId && c.estate.probateCourt == a.estate.probateCourt &&
        c.estate.estate == a.estate.estate && c.estate.decedent == a.estate.decedent && c.issuedTo == a.principal &&
        s.applicationId == a.materialRequest && c.contents == potentialContents && c.scope == a.requestedScope),
    r.courtOrder.elim (gap issueSource "Erteilungsmaßnahme ist genau dem konkret ausgeführten Beschluss zugeordnet") (fun d => .all [
      .check "Die Erteilung vollzieht genau diesen Beschluss" (s.orderId == d.ruling.name),
      (match d.status with
       | .common _ => strictlyBefore d.ruling c.issued issueSource "Erbschein ist entsprechend dem vorausgehenden Beschluss erteilt"
       | .inOpposition final _ => strictlyBefore final c.issued issueSource "Erbschein ist nach der festgestellten Rechtskraft des Beschlusses erteilt"
       | _ => gap issueSource "Bezugszeit der Erteilung ist festgestellt")]),
    fact issueSource "Die konkrete gerichtliche Ausgabe erfolgte für diesen genau bezeichneten Antragsgegenstand"
      s.associatedIssuanceIsEstablished]

def ApplicationReview.findings (r : ApplicationReview) : List (Branch String) :=
  let subject := r.application.estate.estate ++ " · " ++ r.application.materialRequest ++ " · " ++ r.heir.person
  [emit "2353-probate-court-owes-a-certificate-on-this-heirs-application" subject
    "Der konkret zugeordnete Erbe kann die Erteilung im bestimmten Antragsumfang verlangen."
    issueSource r.rightToCertificate,
   emit "2353-issued-certificate-must-state-this-established-fraction" subject
    s!"Für die bezeichnete Erbenstellung gehört der nachgewiesene Anteil {r.heir.quota} in den Erbschein."
    quotaSource r.fractionRecorded,
   emit "2353-the-application-is-ready-for-issuance-after-the-designated-order" subject
    "Nach dem ausgewerteten Beschluss- und Beteiligtenstand sind die Voraussetzungen zur Erteilung des beantragten Erbscheins belegt."
    issueSource r.readyToIssue]

inductive Inaccuracy where
  | legallyDetermined (finding : String) (occurrence : Occurrence) (legallyEstablishedForThisVersion : Evidence)
  | personNamedButNotHeir (person : String) (noActualInheritanceInThisScope : Evidence)
  | incorrectShare (actually : TrueHeir)
  | relevantOmittedOrder (order : Restriction) (legallyRequiredForThisVersion : Evidence)
  | noneAfterReview | unknown | disputed

structure ErrorReview where
  document : DocumentKey
  atTime : Tick
  ground : Inaccuracy

def ErrorReview.incorrect (r : ErrorReview) (c : Certificate) (source : String) : Guard := .all [
  c.existedBy r.atTime source,
  .check "Feststellung der Unrichtigkeit betrifft genau dieselbe erteilte Fassung" (r.document == c.key),
  match r.ground with
  | .legallyDetermined name occurrence proved => .all [
      .check "Ausgewerteter Feststellungsgrund und zugehörige Ereigniskennung sind bezeichnet"
        (!name.isEmpty && !occurrence.name.isEmpty),
      occurrence.observed r.atTime "Konkrete rechtliche Feststellung der Unrichtigkeit" [source],
      strictlyBefore c.issued occurrence source "Unrichtigkeit des bereits ausgegebenen Dokuments wurde danach konkret festgestellt",
      fact source "Die bezeichnete Feststellung ergibt die materielle Unrichtigkeit gerade dieser Urkunde" proved]
  | .personNamedButNotHeir person actual => .all [
      c.decoded source,.check "Die betreffende Person ist in dieser Ausfertigung als Erbe bezeichnet" (c.namedHeir person).isSome,
      fact source "Die bezeichnete Person ist tatsächlich im erfassten Umfang nicht Erbe" actual]
  | .incorrectShare actual => .all [c.decoded source,actual.establishedIn c.estate source,
      match (c.namedHeir actual.person).bind (·.share.statedFraction) with
      | some n => .check "Die tatsächlich festgestellte Quote weicht von der tatsächlich angegebenen ab" (n != actual.quota)
      | none => gap source "Genau zu vergleichende Angabe zum Erbteil ist bestimmt"]
  | .relevantOmittedOrder order required => .all [
      c.decoded source,.check "Die bezeichnete notwendige Anordnung fehlt in genau dieser Ausfertigung"
        (!order.clause.isEmpty && !order.holder.isEmpty && !order.extent.isEmpty && !c.orders.contains order),
      fact source "Anordnung ist im konkret betroffenen Ausschnitt wirksam und hätte nach den Zeugnisregeln in diese Fassung gehört" required]
  | .noneAfterReview => .bottom
  | .unknown => gap source "Materielle Unrichtigkeit genau des bezeichneten Zeugnisses ist konkret geprüft"
  | .disputed => fact source "Materielle Richtigkeit genau dieser Zeugnisfassung ist streitig" .disputed]

def ErrorReview.canRecall (r : ErrorReview) (c : Certificate) : Guard := .all [c.estate.competent withdrawSource,
  .check "Der gesetzliche Einziehungsweg wird für einen Erbschein ausgewertet" (c.contents.kind == .heirship),
  r.incorrect c withdrawSource]

structure Collection where
  document : DocumentKey
  court : String
  completed : Occurrence
  legallyCollected : Evidence := .unknown
  deriving Repr

def Collection.effective (r : Collection) (c : Certificate) (when : Tick) (source : String) : Guard := .all [
  c.existedBy when source,
  .check "Die vollzogene Einziehung betrifft dieselbe Ausfertigung und das zugeordnete Nachlassgericht"
    (r.document == c.key && r.court == c.estate.probateCourt && !r.completed.name.isEmpty),
  r.completed.observed when "Tatsächlich vollzogene Einziehung durch das Nachlassgericht" [source],
  strictlyBefore c.issued r.completed source "Erteilung und spätere Einziehung sind zeitlich und als getrennte Ereignisse festgestellt",
  fact source "Die Einziehung war für genau dieses Zeugnis rechtlich wirksam und vollzogen" r.legallyCollected]

structure PowerlessDeclaration where
  document : DocumentKey
  court : String
  decision : Occurrence
  publication : Occurrence
  effectiveAfterMonth : Occurrence
  couldNotImmediatelyRetrieve : Evidence := .unknown
  requiredPublicAnnouncement : Evidence := .unknown
  expiryDeterminedForThisPublication : Evidence := .unknown
  cancellationLegalInThisProceeding : Evidence := .unknown
  deriving Repr

def PowerlessDeclaration.effective (d : PowerlessDeclaration) (c : Certificate) (when : Tick) (source : String) : Guard := .all [
  c.existedBy when source,
  .check "Die gerichtliche Kraftloserklärung, Veröffentlichung und Rechtswirkung sind derselben Urkunde und dem zuständigen Gericht zugeordnet"
    (d.document == c.key && d.court == c.estate.probateCourt && !d.decision.name.isEmpty &&
      !d.publication.name.isEmpty && !d.effectiveAfterMonth.name.isEmpty),
  strictlyBefore c.issued d.decision source "Die gerichtliche Entscheidung betrifft genau den vorher erteilten Erbschein",
  strictlyBefore d.decision d.publication source "Genau dieser Beschluss wurde nach seinem Erlass bekannt gemacht",
  strictlyBefore d.publication d.effectiveAfterMonth source "Die dem Beschluss zugeordnete Monatsfrist ist nach Veröffentlichung abgelaufen",
  (if [c.issued.name,d.decision.name,d.publication.name,d.effectiveAfterMonth.name].eraseDups.length != 4 then
    fact source "Rechtlich verschiedene Vorgänge werden unter derselben Ereigniskennung geführt" .disputed else .top),
  d.decision.observed when "Beschluss mit Kraftloserklärung" [source],
  d.publication.observed when "Veröffentlichung genau dieses Beschlusses im Bundesanzeiger" [source],
  d.effectiveAfterMonth.observed when "Zeitpunkt der Kraftlosigkeit nach Ablauf der rechtlich bestimmten Monatsfrist" [source],
  fact source "Die einzuziehende Ausfertigung war nicht sofort zu erlangen" d.couldNotImmediatelyRetrieve,
  fact source "Die für genau diesen Beschluss erforderliche öffentliche Bekanntmachung ist belegt" d.requiredPublicAnnouncement,
  fact source "Ablauf der Monatsfrist nach dieser Veröffentlichung ist gemäß § 353 Absatz 1 FamFG bestimmt"
    d.expiryDeterminedForThisPublication,
  fact source "Die rechtlichen Voraussetzungen der gerichtlichen Kraftloserklärung sind im bezeichneten Einziehungsverfahren festgestellt"
    d.cancellationLegalInThisProceeding]

inductive LifeOfCertificate where
  | collected (event : Collection)
  | publiclyDeclaredPowerless (decision : PowerlessDeclaration)
  | noInvalidationFoundThroughout (document : DocumentKey) (through : Tick) (filesComplete : Evidence)
  | unknown | disputed
  deriving Repr

def LifeOfCertificate.invalidated (h : LifeOfCertificate) (c : Certificate) (when : Tick) (source : String) : Guard :=
  match h with
  | .collected r => if r.document == c.key then r.effective c when source
    else gap source "Die Einziehungsakte betrifft eine andere Zeugnisfassung"
  | .publiclyDeclaredPowerless r => if r.document == c.key then r.effective c when source
    else gap source "Die gerichtliche Aufhebung betrifft eine andere Zeugnisfassung"
  | .noInvalidationFoundThroughout d reviewAt complete =>
    if d == c.key && when ≤ reviewAt && reviewAt ≤ c.estate.asOf then
      if complete == .yes then .bottom
      else if complete == .disputed then fact source "Aktenlage zur tatsächlichen Einziehung oder Kraftloserklärung ist streitig" .disputed
      else gap source "Die maßgebliche Einziehungs- oder Kraftlosigkeitsakte ist bis zum gewählten Zeitpunkt vollständig geprüft"
    else gap source "Die Prüfung von Einziehung und Kraftlosigkeit deckt Urkunde und gesamten gewählten Zeitraum ab"
  | .unknown => gap source "Die zeitliche Geltung des konkreten Zeugnisses ist für den Prüfzeitpunkt festgestellt"
  | .disputed => fact source "Zeitliche Geltung des konkreten Zeugnisses ist streitig" .disputed

def LifeOfCertificate.available (h : LifeOfCertificate) (c : Certificate) (when : Tick) (source : String) : Guard := .all [
  c.existedBy when source,
  match h with
  | .collected r =>
    let established := r.effective c c.estate.asOf source
    if established.established then .check "Die nachgewiesene Einziehung liegt nach dem geprüften Zeitpunkt" (when < r.completed.atTime)
    else if established.gaps.any (·.evidence == .disputed) then fact source "Die Einziehungsakte ist streitig" .disputed
    else gap source "Geltung dieses Erbscheins im geprüften Zeitraum ist rechtlich bestimmt"
  | .publiclyDeclaredPowerless r =>
    let established := r.effective c c.estate.asOf source
    if established.established then .check "Die feststehende Kraftlosigkeit liegt nach dem geprüften Zeitpunkt" (when < r.effectiveAfterMonth.atTime)
    else if established.gaps.any (·.evidence == .disputed) then fact source "Die Kraftloserklärungsakte ist streitig" .disputed
    else gap source "Geltung des Zeugnisses im konkret geprüften Zeitraum ist ermittelt"
  | _ => .deny (h.invalidated c when source)]

structure RecallReview where
  document : Certificate
  error : ErrorReview
  life : LifeOfCertificate

def RecallReview.findings (r : RecallReview) : List (Branch String) :=
  let c := r.document
  let who := c.estate.estate ++ " · " ++ c.version ++ " · " ++ c.estate.probateCourt
  let collection := match r.life with
    | .collected x => x.effective c c.estate.asOf powerlessSource
    | .unknown => gap powerlessSource "Tatsächlich vollzogene Einziehung der konkreten Fassung ist festgestellt"
    | .disputed => fact powerlessSource "Einziehung oder Wirksamkeit der konkret bezeichneten Fassung ist streitig" .disputed
    | _ => .bottom
  let declaration := match r.life with
    | .publiclyDeclaredPowerless d => d.effective c c.estate.asOf powerlessSource
    | .unknown => gap powerlessSource "Die gerichtliche Kraftloserklärung wurde mit gesetzlich bestimmtem Ablauf wirksam"
    | .disputed => fact powerlessSource "Kraftloserklärung im geprüften Verfahren ist streitig" .disputed
    | _ => .bottom
  [emit "2361-probate-court-must-recall-this-incorrect-certificate" who
    "Aus der festgestellten Unrichtigkeit der genau bezeichneten Ausfertigung ergibt sich die Einziehungspflicht des zuständigen Nachlassgerichts."
    withdrawSource (r.error.canRecall c) (some r.error.atTime),
   emit "2361-effective-collection-renders-this-certificate-powerless" who
    "Die wirksam vollzogene Einziehung macht genau diese Ausfertigung kraftlos." powerlessSource
    (.all [.check "Das einzuziehende Zeugnis ist ein Erbschein" (c.contents.kind == .heirship),collection])
    (match r.life with | .collected x => some x.completed.atTime | _ => none),
   emit "2361-reference-to-family-procedure-for-effective-declaration-of-powerlessness" who
    "Der konkret bezeichnete Erbschein ist mit der nach § 353 FamFG wirksam gewordenen gerichtlichen Kraftloserklärung kraftlos."
    powerlessSource (.all [.check "Das betroffene Zeugnis ist ein Erbschein" (c.contents.kind == .heirship),declaration])
    (match r.life with | .publiclyDeclaredPowerless x => some x.effectiveAfterMonth.atTime | _ => none)]

structure Possession where
  certificate : DocumentKey
  currentHolder : String
  atTime : Tick
  legallyActualPossessionOfThisDocument : Evidence := .unknown
  deriving Repr

def Possession.returnSubject (p : Possession) (c : Certificate) (time : Tick) (source : String) : Guard := .all [
  c.existedBy time source,
  .check "Die Besitzakte betrifft die genaue Fassung und bezeichnet ihren Besitzer zum tatsächlich geprüften Zeitpunkt"
    (p.certificate == c.key && p.atTime == time && !p.currentHolder.isEmpty && p.currentHolder != c.estate.probateCourt),
  fact source "Diese Person besitzt die genau bezeichnete Urkunde zum maßgeblichen Zeitpunkt tatsächlich"
    p.legallyActualPossessionOfThisDocument]

structure HolderReview where
  certificate : Certificate
  error : ErrorReview
  asOfPossession : Option Possession := none

def HolderReview.returnBasis (r : HolderReview) (source : String) : Guard := .all [
  .check "Die bezeichnete Urkunde ist ein Erbschein" (r.certificate.contents.kind == .heirship),
  r.error.incorrect r.certificate source,
  r.asOfPossession.elim (gap source "Aktueller Besitzer der bezeichneten unrichtigen Urkunde ist festgestellt")
    (·.returnSubject r.certificate r.certificate.estate.asOf source)]

def HolderReview.infoBasis (r : HolderReview) (source : String) : Guard := .all [
  .check "Die erteilte unrichtige Urkunde ist ein Erbschein" (r.certificate.contents.kind == .heirship),
  r.error.incorrect r.certificate source]

def HolderReview.returnFor (r : HolderReview) (person source : String) : Guard := .all [r.returnBasis source,
  r.asOfPossession.elim (gap source "Person des Verpflichteten ist konkret von der berechtigten Person unterschieden")
    (fun p => .check "Der aktuelle Besitzer und die berechtigte Person sind voneinander verschieden"
      (!person.isEmpty && person != p.currentHolder))]

def HolderReview.infoFor (r : HolderReview) (person source : String) : Guard := .all [r.infoBasis source,
  .check "Berechtigte Person und ursprünglicher Erteilungsempfänger sind verschieden"
    (!person.isEmpty && r.certificate.issuedTo != person)]

def HolderReview.trueHeirReturn (r : HolderReview) (h : TrueHeir) : Guard :=
  .all [r.returnFor h.person returnSource,h.establishedIn r.certificate.estate returnSource]

def HolderReview.trueHeirInformation (r : HolderReview) (h : TrueHeir) : Guard :=
  .all [r.infoFor h.person infoSource,h.establishedIn r.certificate.estate infoSource]

def HolderReview.heirFindings (r : HolderReview) (h : TrueHeir) : List (Branch String) :=
  let c := r.certificate
  let subject := c.version ++ " · " ++ h.person
  let current := r.asOfPossession.elim "Besitzer noch zu bestimmen" (·.currentHolder)
  [emit "2362-true-heir-may-demand-return-of-the-certificate-to-probate-court" (subject ++ " · " ++ current ++ " · " ++ c.estate.probateCourt)
    "Der wirkliche Erbe kann vom aktuellen Besitzer die Herausgabe der konkret unrichtigen Ausfertigung an das Nachlassgericht verlangen."
    returnSource (r.trueHeirReturn h) (some c.estate.asOf),
   emit "2362-recipient-must-inform-the-true-heir-on-estate-and-whereabouts" (subject ++ " · " ++ c.issuedTo)
    "Der ursprüngliche Erteilungsempfänger hat dem wirklichen Erben Auskunft über Bestand und Verbleib der Erbschaftsgegenstände zu geben."
    infoSource (r.trueHeirInformation h) (some c.estate.asOf)]

structure SubsequentHeir where
  estate : String
  decedent : String
  person : String
  instrument : String
  clause : String
  specificallyDesignatedAsSuccessorInThisEstate : Evidence := .unknown
  deriving Repr

inductive FurtherClaimant where
  | subsequentHeir (h : SubsequentHeir)
  | currentExecutor (office : TestamentaryExecutorDuties.OfficeState)
  | outside | unknown | disputed

def FurtherClaimant.person : FurtherClaimant → String
  | .subsequentHeir h => h.person
  | .currentExecutor o => o.accepted.person
  | _ => "Noch nicht bestimmte weitere Person"

def FurtherClaimant.standing (a : FurtherClaimant) (c : Certificate) : Guard := match a with
  | .subsequentHeir h => .all [
    .check "Die Position des Nacherben gehört zum betroffenen Nachlass desselben Erblassers"
      (h.estate == c.estate.estate && h.decedent == c.estate.decedent && !h.person.isEmpty && h.person != h.decedent &&
        !h.instrument.isEmpty && !h.clause.isEmpty),
    fact furtherSource "Diese Person hat im bezeichneten Ausschnitt die rechtliche Stellung als Nacherbe" h.specificallyDesignatedAsSuccessorInThisEstate]
  | .currentExecutor o => .all [o.operative [furtherSource],
    .check "Dieses tatsächlich ausgeübte Testamentsvollstreckeramt ist mit Nachlass, Erblasser, Fallakte und Stichtag verbunden"
      (o.context.key.caseId == c.estate.caseId && o.context.estate == c.estate.estate &&
        o.context.will.testator == c.estate.decedent && o.atTime == c.estate.asOf)]
  | .outside => .bottom
  | .unknown => gap furtherSource "Nacherbenstellung oder tatsächlich bestehendes Testamentsvollstreckeramt ist für genau diesen Nachlass belegt"
  | .disputed => fact furtherSource "Die konkret behauptete Stellung als Nacherbe oder Testamentsvollstrecker ist streitig" .disputed

def HolderReview.furtherReturn (r : HolderReview) (a : FurtherClaimant) : Guard :=
  .all [r.returnFor a.person furtherSource,a.standing r.certificate]

def HolderReview.furtherFinding (r : HolderReview) (a : FurtherClaimant) : Branch String :=
  let c := r.certificate
  let current := r.asOfPossession.elim "Besitzer noch zu bestimmen" (·.currentHolder)
  emit "2363-successor-or-executor-may-demand-return-to-probate-court" (c.version ++ " · " ++ a.person ++ " · " ++ current ++ " · " ++ c.estate.probateCourt)
    "Der konkret berechtigte Nacherbe oder amtierende Testamentsvollstrecker kann Herausgabe dieser Urkunde vom Besitzer an das Nachlassgericht verlangen."
    furtherSource (r.furtherReturn a) (some c.estate.asOf)

namespace Examples

open Std.Internal (mkRat)
open InheritanceAcceptance (Observed)

def estate : Estate := ⟨"Verfahren AB46","Nachlass von Yvonne Meldau","Yvonne Meldau","Nachlassgericht Wernfeld",960,.yes,.yes⟩
def succession : IntestateSuccession.Context := ⟨estate.caseId,"Festgestellter Erbfall",estate.decedent,estate.estate,60,estate.asOf,.yes,.yes,.no⟩
def heir : TrueHeir := ⟨succession,"Rasmus Meldau",mkRat 1 2,.testamentary "Eigenhändiges Testament S16" "Klausel zum hälftigen Anteil" .yes⟩
def courtEvent (label : String) (t : Tick) : Occurrence := ⟨label,t,.yes⟩
def applied : Application := ⟨estate,heir.person,heir.person,"Bestimmter Teilerbscheinsantrag T14",
  courtEvent "Zugang beim Nachlassgericht" 155,.fractional (mkRat 1 2),.yes,.yes,.estate,.unknown⟩
def grant : IssuanceDecision := ⟨estate.estate,estate.probateCourt,applied.materialRequest,
  courtEvent "Positiver gerichtlicher Beschluss E44" 210,.yes,.yes,.common .yes⟩
def regular : ApplicationReview := ⟨applied,heir,some grant⟩
private def disputedByOthers : IssuanceDecision := {grant with
  status := .inOpposition {courtEvent "Rechtskraft ist noch nicht belegt" 480 with established := .unknown} .unknown}
private def awaitingFinal : ApplicationReview := {regular with courtOrder := some disputedByOthers}
private def finalAfterOpposition : ApplicationReview := {regular with courtOrder := some {grant with
  status := .inOpposition (courtEvent "Nach ausgewertetem Beteiligtenwiderspruch rechtskräftig" 318) .yes}}
private def noEffectiveApplication : ApplicationReview := {regular with application.received.established := .no}
private def wrongQuotaInRequest : ApplicationReview := {regular with application.requested := .fractional (mkRat 2 3)}
private def jointNoQuota : ApplicationReview :=
  let entries : List HeirLine := [⟨heir.person,.jointWithoutStatedShares⟩,⟨"Andere Miterbin Nelli",.jointWithoutStatedShares⟩]
  {regular with application.requested := .joint entries true .yes}
private def domestic : ApplicationReview := {regular with application := {applied with
  requestedScope := .domesticOnly,domesticAndForeignClassificationUnder352c := .yes}}
def certificate : Certificate := ⟨estate,"Unrichtige Ausfertigung E-R25",courtEvent "Getrennt belegte Erteilung R25" 345,
  "Benannter scheinbarer Erbe Nico",.inheritance [⟨"Benannter scheinbarer Erbe Nico",.sole⟩],.estate,[],.yes,.yes⟩
private def validReturn : IssuedForApplication :=
  let issued := {
    certificate with
    version := "Korrekt erteilte Ausfertigung K48"
    issuedTo := heir.person
    contents := .inheritance [⟨heir.person,.fractional (mkRat 1 2)⟩]}
  ⟨issued,applied.materialRequest,grant.ruling.name,.yes⟩
private def onOtherApplication : IssuedForApplication := {validReturn with applicationId := "Fremder Antrag V49"}

def mistake : ErrorReview := ⟨certificate.key,520,.personNamedButNotHeir certificate.issuedTo .yes⟩
private def actualCollection : Collection := ⟨certificate.key,estate.probateCourt,courtEvent "Tatsächlich vollzogene Einziehung" 775,.yes⟩
private def recall : RecallReview := ⟨certificate,mistake,.collected actualCollection⟩
private def stillOpen : RecallReview := {recall with life := .unknown}
private def publicCancellation : PowerlessDeclaration := ⟨certificate.key,estate.probateCourt,
  courtEvent "Einziehungsbeschluss F22" 601,courtEvent "Bundesanzeiger Parzelle Nr. 16" 621,
  courtEvent "Rechtlich belegtes Ende der Monatsfrist" 775,.yes,.yes,.yes,.yes⟩
private def publicWay : RecallReview := {recall with life := .publiclyDeclaredPowerless publicCancellation}
private def otherPaper : RecallReview := {recall with life := .publiclyDeclaredPowerless {publicCancellation with document.version := "Fremde Ausfertigung E91"}}

def holder : HolderReview := ⟨certificate,mistake,some ⟨certificate.key,"Samir Dahl als aktueller Besitzer",estate.asOf,.yes⟩⟩
private def noPossession : HolderReview := {holder with asOfPossession := none}
private def noInaccuracy : HolderReview := {holder with error.ground := .noneAfterReview}
def secondary : SubsequentHeir := ⟨estate.estate,estate.decedent,"Nacherbin Mara Kamp", "Testament HK5", "Nacherbfolge Nr. 2",.yes⟩
private def otherEstate : SubsequentHeir := {secondary with estate := "Ein anderer Nachlass"}
def acceptedOffice (when : Tick := estate.asOf) : TestamentaryExecutorDuties.OfficeState :=
  let test : TestamentaryDesignations.Evaluation := ⟨estate.caseId,"Zuordnung des Testamentsvollstreckeramts",estate.asOf,.yes⟩
  let will : TestamentaryDesignations.Will := ⟨test,"Testament S16",estate.decedent,Observed.at 36⟩
  let office : TestamentaryExecutorAppointment.Context := ⟨will,estate.estate,"Ernennung 62",60,Observed.at 60,.yes,estate.probateCourt,.yes⟩
  ⟨office,⟨office.key,"Testamentsvollstrecker Bartek", "Ernennung B71",Observed.at 97,.yes⟩,when,.yes⟩
private def wrongOffice : TestamentaryExecutorDuties.OfficeState := {acceptedOffice estate.asOf with context.estate := "Anderer Nachlass Q58"}

set_option maxRecDepth 18000
set_option maxHeartbeats 70000000

theorem application_entitlement_decision_and_actual_issue_are_independent :
    regular.rightToCertificate.established && regular.fractionRecorded.established &&
    awaitingFinal.rightToCertificate.established && !awaitingFinal.readyToIssue.established &&
    finalAfterOpposition.readyToIssue.established && (validReturn.fits regular).established &&
    (onOtherApplication.fits regular).established false && noEffectiveApplication.rightToCertificate.established false := by decide +kernel

theorem issued_share_and_joint_certificate_content_are_bound_to_the_controlling_request :
    wrongQuotaInRequest.fractionRecorded.established false && jointNoQuota.readyToIssue.established &&
    jointNoQuota.fractionRecorded.established false && domestic.readyToIssue.established := by decide +kernel

theorem judicial_recall_collection_and_published_declaration_have_distinct_requirements :
    (mistake.canRecall certificate).established && (actualCollection.effective certificate estate.asOf powerlessSource).established &&
    (publicWay.life.available certificate 690 powerlessSource).established &&
    (publicWay.life.available certificate estate.asOf powerlessSource).established false &&
    !(otherPaper.life.available certificate estate.asOf powerlessSource).established &&
    !(stillOpen.life.invalidated certificate estate.asOf powerlessSource).established := by decide +kernel

theorem the_actual_holder_assignee_and_further_right_holders_follow_separate_paths :
    (holder.trueHeirReturn heir).established && (holder.trueHeirInformation heir).established &&
    ! (noPossession.trueHeirReturn heir).established && (noPossession.trueHeirInformation heir).established &&
    (noInaccuracy.trueHeirInformation heir).established false && (holder.furtherReturn (.subsequentHeir secondary)).established &&
    (holder.furtherReturn (.subsequentHeir otherEstate)).established false &&
    (holder.furtherReturn (.currentExecutor (acceptedOffice estate.asOf))).established &&
    (holder.furtherReturn (.currentExecutor wrongOffice)).established false := by decide +kernel

private def row (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"ICES-" ++ id,description,findings,some estate.asOf,[],
   ["Der Zeitpunkt wird als bereits rechtlich eingeordnetes Zeitzeichen geführt. Ausfertigung, Erbfallakte, Erteilungsempfänger, Besitz und gegebenenfalls Beschlussakten haben getrennte Kennungen."]⟩

def cases : List PackageCase := [
  row "HEIR-REQUEST-CORRECT-FRACTION" "Der wirkliche Erbe beantragt für seinen bestätigten hälftigen Anteil einen Erbschein, und der zugehörige Beschluss wird ausgeführt."
    (regular.findings ++ [emit "2353-actual-issue-follows-the-exact-court-proceeding" validReturn.certificate.version "Die bezeichnete Ausfertigung wurde aufgrund des geprüften Antrags und zugeordneten Beschlusses erteilt." issueSource (validReturn.fits regular) (some validReturn.certificate.issued.atTime)]),
  row "UNRESOLVED-FINALITY-FOR-OPPOSED-ORDER" "Ein Beteiligter widerspricht. Der Beschluss liegt vor und seine formelle Rechtskraft ist offen." awaitingFinal.findings,
  row "FINALITY-FOR-ACTUALLY-OPPOSED-ORDER" "Der Widerspruch betrifft den konkret zugeordneten Beschluss. Dessen spätere Rechtskraft ist belegt." finalAfterOpposition.findings,
  row "ABSENT-APPLICATION" "Eine bestimmte Erbposition ist festgestellt. Ein Antrag an das Nachlassgericht ging ausdrücklich nicht ein." noEffectiveApplication.findings,
  row "WRONG-QUOTA-IN-APPLICATION" "Der Antrag nennt zwei Drittel, die tatsächliche zugeordnete Quote beträgt ein Halb." wrongQuotaInRequest.findings,
  row "JOINT-CERTIFICATE-EXPLICITLY-WITHOUT-QUOTAS" "Die gemeinschaftliche Erteilung ist geprüft. Für diese konkrete gemeinschaftliche Urkunde verzichten alle Antragstellenden auf die Angabe von Quoten." jointNoQuota.findings,
  row "CERTIFICATE-ONLY-FOR-INLAND-ASSETS" "Ein Nachlass mit ausländischen Gegenständen beantragt eine nach FamFG zulässige Begrenzung auf inländische Gegenstände." domestic.findings,
  row "ESTABLISHED-UNTRUTH-COLLECTED-ORIGINAL" "Ein Erbschein nennt einen nachweislich Unberechtigten. Die Einziehung genau dieser Ausfertigung ist vollzogen." recall.findings,
  row "ESTABLISHED-UNTRUTH-COLLECTION-STILL-OPEN" "Die konkrete Fassung ist unrichtig. Ob das Gericht sie bereits eingezogen hat, ist offen." stillOpen.findings,
  row "PUBLIC-DECLARATION-AND-EXPIRATION" "Das Gericht konnte die unrichtige Ausfertigung nicht erlangen. Zugeordneter Beschluss, Veröffentlichung und Fristablauf sind belegt." publicWay.findings,
  row "DECLARATION-FOR-A-DIFFERENT-VERSION" "Der vorgelegte Beschluss betrifft nachweislich eine andere Ausfertigung." otherPaper.findings,
  row "DISTINCT-HOLDER-AND-ORIGINAL-RECIPIENT" "Der wirkliche Erbe verlangt die Urkunde vom Besitzer an das Gericht zurück. Der andere ursprüngliche Empfänger ist zur Auskunft verpflichtet." (holder.heirFindings heir),
  row "NO-IDENTIFIED-CURRENT-HOLDER" "Der Besitzer des Erbscheins ist unbekannt. Der für die Auskunft maßgebliche ursprüngliche Empfänger ist bekannt." (noPossession.heirFindings heir),
  row "NO-INACCURACY-DETERMINED" "Eine vollständige Prüfung ergibt für die konkret bezeichnete Ausfertigung keine Unrichtigkeit." (noInaccuracy.heirFindings heir),
  row "SUCCESSOR-AND-EXECUTOR-REQUEST-RETURN" "Die konkret bezeichnete Nacherbin und der in diesem Nachlass amtierende Testamentsvollstrecker verlangen Herausgabe an das Nachlassgericht."
    [holder.furtherFinding (.subsequentHeir secondary),holder.furtherFinding (.currentExecutor (acceptedOffice estate.asOf))],
  row "FOREIGN-ESTATE-AND-APPOINTMENT" "Nacherbenstellung und Vollstreckeramt sind tatsächlich belegt, beziehen sich aber auf einen anderen Nachlass."
    [holder.furtherFinding (.subsequentHeir otherEstate),holder.furtherFinding (.currentExecutor wrongOffice)]]

end Examples

def package : Package := ⟨"inheritance-certificates","Erbschein erteilen, einziehen und vom Besitzer zurückverlangen",Examples.cases⟩

end GermanLegalLean.BGB.InheritanceCertificates
