import GermanLegalLean.Statutes.BGB.PledgesOnRightsEstablishment
import GermanLegalLean.Statutes.BGB.UsufructOfRights
import GermanLegalLean.Statutes.BGB.AssignmentConsequences

namespace GermanLegalLean.BGB.PledgesOnRightsAdministration

open AvoidanceGrounds (Moment Observation)
open PledgesOnRightsEstablishment (RightPledgeKey RightPledgeAt)
open PledgeEnding (BeforeEnding ActualReturn ReturnReservation ReturnPresumption ReturnRebuttal)
open UsufructOfRights (AdministrationKind ConsentRecipient)

abbrev debtorAnalogySource := "bgb.1275.1.transfer-rules-correspondingly-govern-obligor-relationship"
abbrev courtOrderSource := "bgb.1275.1.corresponding-section-1070-paragraph-2-for-section-1217-court-order"
abbrev releaseSource := "bgb.1276.1.1.legal-transaction-releasing-pledged-right-needs-consent"
abbrev addresseeSource := "bgb.1276.1.2.consent-declared-to-beneficiary"
abbrev irrevocableSource := "bgb.1276.1.2.consent-is-irrevocable"
abbrev registrySource := "bgb.1276.1.3.preserves-section-876-sentence-3"
abbrev impairmentSource := "bgb.1276.2.1.impairing-change-subject-to-the-same-consent-requirements"
abbrev executionSource := "bgb.1277.1.enforcement-by-enforceable-title-unless-different-provision"
abbrev preserves1229Source := "bgb.1277.2.section-1229-remains-unaffected"
abbrev preserves1245Source := "bgb.1277.2.section-1245-paragraph-2-remains-unaffected"
abbrev returnSource := "bgb.1278.1.corresponding-section-1253-upon-return-of-required-object"

private def premise (label : String) (value : Evidence) (refs : List String) : Guard := .fact label value refs
private def gap (label : String) (refs : List String) : Guard := premise label .unknown refs
private def tick (o : Observation) : Option Tick := o.when?.bind Moment.tick?
private def same (a b : Moment) : Bool := a.noLaterThan b && b.noLaterThan a
private def before (a b : Moment) : Bool := a.noLaterThan b && !b.noLaterThan a
private def ordered (x y : Observation) (accept : Moment → Moment → Bool) (label : String) (refs : List String) : Guard :=
  match x, y with
  | .occurred a, .occurred b => .check label (accept a b)
  | .disputed, _ | _, .disputed => premise label .disputed refs
  | .absent, _ | _, .absent => premise label .no refs
  | _, _ => gap label refs

private def identified (matchesSubject : Bool) (label : String) (refs : List String) : Guard :=
  if matchesSubject then .top else gap label refs

private def emit (id : String) (refs : List String) (subject result : String) (guard : Guard) (t : Option Tick := none) : Branch String :=
  ⟨id, refs.eraseDups, subject, result, guard, if guard.established then t else none⟩

structure EndingOfRightPledge where
  pledge : RightPledgeKey
  basis : String
  ended : Observation
  legallyExtinguishedInThisExtent : Evidence := .unknown
  deriving Repr

def RightPledgeAt.activeForAct (p : RightPledgeAt) (act : Observation)
    (ending : Option EndingOfRightPledge) (refs : List String) : Guard :=
  let atAct := match p.right.time, act with
    | .occurred snapshot, .occurred event =>
      if same snapshot event then RightPledgeAt.guard p refs
      else gap "Fortbestand des konkreten Pfandrechts beim späteren Vorgang braucht einen eigenen Stichtagsbefund" refs
    | .disputed, _ | _, .disputed => premise "Zeitlicher Bezug des aktuellen Pfandbestands ist streitig" .disputed refs
    | _, _ => gap "Pfandbestandsbeleg und Rechtsvorgang sind demselben konkreten Zeitpunkt zugeordnet" refs
  match ending with
  | some endRecord =>
    if endRecord.pledge != p.key || endRecord.basis.isEmpty then atAct else
      match endRecord.ended, act with
      | .occurred ended, .occurred event =>
        if !ended.noLaterThan event then atAct else
          match endRecord.legallyExtinguishedInThisExtent with
          | .yes =>
            if same ended event then
              .all [atAct, gap "Reihenfolge der Beendigung des Pfandrechts und des Vorgangs bei gemeinsamer Zeitmarke" refs]
            else if atAct.established then
              premise s!"Pfandbestand am Vorgang widerspricht dem belegten früheren Erlöschen ({endRecord.basis})" .disputed refs
            else premise s!"Dasselbe Pfandrecht ist im geprüften Umfang schon vorher nachweislich erloschen ({endRecord.basis})" .no refs
          | .disputed => premise "Rechtlich relevantes früheres Erlöschen des Pfandrechts ist streitig" .disputed refs
          | _ => atAct
      | .disputed, _ => premise "Zeitpunkt eines ausdrücklich streitigen Erlöschens desselben Pfandrechts ist offen" .disputed refs
      | _, _ => atAct
  | none => atAct

structure ObligorAt where
  pledge : RightPledgeKey
  obligor : String
  atTime : Observation
  owesThisPerformanceUnderThePledgedRight : Evidence := .unknown
  deriving Repr

private def ObligorAt.relation (o : ObligorAt) (p : RightPledgeAt) (refs : List String) : Guard := .all [
  identified (o.pledge == p.key) "Verpflichteter und Leistung gehören zum selben verpfändeten Recht" refs,
  .check "Verpflichteter des verpfändeten Rechts ist bestimmt" !o.obligor.isEmpty,
  o.atTime.seen p.right.asOf "Festgestellter Bezugspunkt der Leistungsbeziehung zum Verpflichteten" refs,
  premise "Genau diese Person schuldet kraft des verpfändeten Rechts die geprüfte Leistung" o.owesThisPerformanceUnderThePledgedRight refs,
  match p.right.kind with
  | .claimForPerformance => .top
  | .otherRight | .notARight => .bottom
  | .unknown => gap "Konkret verpfändetes Recht ist ein Recht auf Leistung" refs
  | .disputed => premise "Rechtsnatur des verpfändeten Leistungsrechts ist streitig" .disputed refs]

def ObligorAt.scope (o : ObligorAt) (p : RightPledgeAt) (refs : List String) : Guard := .all [
  p.guard refs, o.relation p refs,
  ordered o.atTime p.right.time same "Leistungsbeziehung und Pfandstellung sind zum selben Zeitpunkt festgestellt" refs]

structure TransferRuleReview where
  pledge : RightPledgeKey
  obligor : String
  atTime : Observation
  provision : String
  issue : String
  governsObligorAndAcquirerIfTransferred : Evidence := .unknown
  adjustedToThePresentPledge : Evidence := .unknown
  deriving Repr

def obligorAnalogyRule (p : RightPledgeAt) (o : ObligorAt) (r : TransferRuleReview) : Branch String :=
  let refs := [debtorAnalogySource]
  let condition := .all [o.scope p refs,
    identified (r.pledge == p.key && r.obligor == o.obligor) "Vergleichsregel betrifft genau dieses Leistungsrecht und diesen Verpflichteten" refs,
    ordered r.atTime o.atTime same "Schuldnerbezogene Vergleichsregel wurde zum selben Zeitpunkt beurteilt" refs,
    .check "Übertragungsvorschrift und konkrete Frage sind bezeichnet" (!r.provision.isEmpty && !r.issue.isEmpty),
    premise "Diese Vorschrift gilt im Übertragungsfall gerade im Verhältnis des Erwerbers zum Verpflichteten" r.governsObligorAndAcquirerIfTransferred refs,
    premise "Die schuldnerbezogene Folge ist in ihrer entsprechenden Anwendung auf dieses Pfandrecht juristisch geprüft" r.adjustedToThePresentPledge refs]
  emit "1275-identified-transfer-rule-applies-to-obligor-relation" refs r.issue
    s!"Die bezeichnete Übertragungsregel ({r.provision}) wird für das geprüfte Verhältnis zwischen Pfandgläubiger und Verpflichtetem entsprechend angewandt."
    condition (tick r.atTime)

structure ObligorDefence where
  pledge : RightPledgeKey
  obligor : String
  id : String
  founded : Observation
  legallyAvailableAgainstHolderOfRight : Evidence := .unknown
  deriving Repr

def defenceRule (p : RightPledgeAt) (o : ObligorAt) (r : TransferRuleReview) (d : ObligorDefence) : Branch String :=
  let refs := [debtorAnalogySource, AssignmentConsequences.priorDefenceSource]
  let condition := .all [(obligorAnalogyRule p o r).guard,
    identified (d.pledge == p.key && d.obligor == o.obligor) "Einwendung gehört zu demselben Leistungsrecht und Verpflichteten" refs,
    .check "Zu dieser konkreten Einwendung ist § 404 als Vergleichsregel bestimmt" (r.provision == "§ 404 BGB" && !d.id.isEmpty),
    d.founded.seen p.right.asOf "Festgestellter Zeitpunkt der rechtlichen Begründung der Einwendung" refs,
    ordered d.founded p.created Moment.noLaterThan "Einwendung war bei Bestellung des Pfandrechts bereits rechtlich begründet" refs,
    premise "Gerade diese Einwendung kann dem Inhaber des verpfändeten Rechts entgegengehalten werden"
      d.legallyAvailableAgainstHolderOfRight refs]
  emit "1275-404-prior-defence-applies-to-pledgee" refs d.id
    "Diese bei Bestellung begründete Einwendung kann der Verpflichtete dem Pfandgläubiger entsprechend § 404 entgegenhalten."
    condition (tick o.atTime)

structure CourtOrder where
  pledge : RightPledgeKey
  id : String
  management : String
  kind : AdministrationKind
  legalEvent : Observation
  measureUnder1217Paragraph1 : Evidence := .unknown
  deriving Repr

structure OrderCommunication where
  pledge : RightPledgeKey
  courtOrder : String
  obligor : String
  atTime : Observation
  qualifiesInThisMode : Evidence := .unknown
  deriving Repr

inductive CommunicationReview where
  | recorded (event : OrderCommunication)
  | noneThrough (pledge : RightPledgeKey) (order : String) (person : String) (through : Observation) (verifiedNoCommunication : Evidence)
  | unknown | disputed
  deriving Repr

private def CommunicationReview.asObservation : CommunicationReview → Observation
  | .recorded c => c.atTime
  | _ => .unknown

private def CommunicationReview.absence (r : CommunicationReview) (p : RightPledgeAt) (o : ObligorAt) (c : CourtOrder)
    (label : String) : Guard :=
  let refs := [courtOrderSource]
  match r with
  | .noneThrough right order whose through verified => .all [
      identified (right == p.key && order == c.id && whose == o.obligor) "Ausbleiben ist für dieselbe Anordnung und Person geprüft" refs,
      ordered through o.atTime same "Ausbleiben bis zu genau diesem Beurteilungszeitpunkt festgestellt" refs,
      if verified == .no then gap label refs else premise ("Nachweislich ausgeblieben: " ++ label) verified refs]
  | .disputed => premise label .disputed refs
  | _ => gap ("Vollständiger negativer Nachweis für " ++ label) refs

private def CommunicationReview.guard (r : CommunicationReview) (p : RightPledgeAt) (o : ObligorAt) (c : CourtOrder)
    (label : String) : Guard :=
  let refs := [courtOrderSource]
  match r with
  | .recorded row => .all [
      identified (row.pledge == p.key && row.courtOrder == c.id && row.obligor == o.obligor)
        "Kommunikation betrifft dieselbe Anordnung und genau diesen Verpflichteten" refs,
      row.atTime.seen p.right.asOf label refs,
      ordered c.legalEvent row.atTime Moment.noLaterThan "Kommunikation betrifft die bereits getroffene gerichtliche Anordnung" refs,
      ordered row.atTime o.atTime Moment.noLaterThan "Kommunikation ist beim geprüften Zeitpunkt eingetreten" refs,
      premise "Bezeichnete Kommunikation erfüllt die Anforderungen des jeweiligen Zugangswegs" row.qualifiesInThisMode refs]
  | .noneThrough .. => .all [.deny (r.absence p o c label), gap "Positiver Kommunikationsbeleg für die bezeichnete Anordnung" refs]
  | .unknown => gap label refs
  | .disputed => premise label .disputed refs

def administrationRules (p : RightPledgeAt) (o : ObligorAt) (c : CourtOrder)
    (knowledge service : CommunicationReview := .unknown) : List (Branch String) :=
  let refs := [courtOrderSource]
  let common := .all [p.guard refs, o.relation p refs,
    identified (c.pledge == p.key) "Gerichtliche Maßnahme gehört zur konkret verpfändeten Rechtsposition" refs,
    .check "Gerichtliche Maßnahme und zugeordnete Verwaltung sind benannt" (!c.id.isEmpty && !c.management.isEmpty),
    c.legalEvent.seen p.right.asOf "Festgestellte gerichtliche Maßnahme" refs,
    ordered p.created c.legalEvent Moment.noLaterThan "Gerichtliche Maßnahme betrifft das bereits bestellte Pfandrecht" refs,
    ordered p.right.time c.legalEvent Moment.noLaterThan "Der nachgewiesene Bestand des Pfandrechts liegt beim oder vor dem gerichtlichen Vorgang" refs,
    ordered c.legalEvent o.atTime Moment.noLaterThan "Gerichtliche Maßnahme ist im geprüften Zeitraum getroffen" refs,
    premise "Anordnung oder Aufhebung dieser Maßnahme nach § 1217 Abs. 1 ist rechtlich festgestellt" c.measureUnder1217Paragraph1 refs]
  let knew := knowledge.guard p o c "Kenntnis von der konkreten gerichtlichen Anordnung"
  let served := service.guard p o c "Zustellung der Mitteilung über die konkrete gerichtliche Anordnung"
  let missingCommunication := .all [
    knowledge.absence p o c "Kenntnis von der konkreten gerichtlichen Anordnung",
    service.absence p o c "Zustellung der Mitteilung über die konkrete gerichtliche Anordnung"]
  let action := match c.kind with | .appointed => "Die Übertragung der Ausübung" | .lifted => "Die Aufhebung der Verwaltung"
  [emit "1275-judicial-measure-effective-through-actual-knowledge" refs c.management
     s!"{action} ist gegenüber dem Verpflichteten spätestens mit der festgestellten Kenntnis wirksam."
     (.all [common, knew]) (tick knowledge.asObservation),
   emit "1275-judicial-measure-effective-through-formal-service" refs c.management
     s!"{action} ist gegenüber dem Verpflichteten spätestens mit der festgestellten Zustellung wirksam."
     (.all [common, served]) (tick service.asObservation),
   emit "1275-judicial-measure-not-yet-effective-against-obligor" refs c.management
     s!"{action} ist gegenüber dem Verpflichteten bis zum Prüfzeitpunkt wegen fehlender Kenntnis und Zustellung noch nicht wirksam."
     (.all [common, .deny (.any [knew, served]), missingCommunication]) (tick o.atTime)]

inductive RightChange where
  | release | change (impairsThisPledge : Evidence) | outside | unknown | disputed
  deriving Repr

structure UnderlyingDisposition where
  pledge : RightPledgeKey
  id : String
  benefits : String
  when : Observation
  kind : RightChange
  throughLegalTransaction : Evidence := .unknown
  otherConditionsForThisDisposition : Evidence := .unknown
  deriving Repr

def UnderlyingDisposition.scope (d : UnderlyingDisposition) (p : RightPledgeAt) (refs : List String)
    (ending : Option EndingOfRightPledge := none) : Guard := .all [RightPledgeAt.activeForAct p d.when ending refs,
  identified (d.pledge == p.key) "Geprüfte Verfügung gehört zum selben verpfändeten Recht und Umfang" refs,
  .check "Konkrete rechtsgeschäftliche Verfügung und begünstigte Person sind bezeichnet" (!d.id.isEmpty && !d.benefits.isEmpty),
  d.when.seen p.right.asOf "Festgestellte rechtsgeschäftliche Aufhebung oder Änderung" refs,
  premise "Verpfändetes Recht wird durch eigenes Rechtsgeschäft aufgehoben oder geändert" d.throughLegalTransaction refs]

private def UnderlyingDisposition.requires (d : UnderlyingDisposition) : Guard :=
  match d.kind with
  | .release => .top
  | .change impairs => premise "Konkrete Rechtsänderung beeinträchtigt dieses Pfandrecht" impairs [impairmentSource]
  | .outside => .bottom
  | .unknown => gap "Art der konkreten Aufhebung oder Rechtsänderung" [releaseSource, impairmentSource]
  | .disputed => premise "Art der Aufhebung oder Rechtsänderung ist streitig" .disputed [releaseSource, impairmentSource]

structure Consent where
  pledge : RightPledgeKey
  act : String
  giver : String
  recipient : ConsentRecipient
  received : Observation
  giverHadThisPledgeAtTheDeclaration : Evidence := .unknown
  legallyExpressesConsent : Evidence := .unknown
  effectToTheDisposition : Evidence := .unknown
  deriving Repr

private def Consent.recipientGuard (c : Consent) (d : UnderlyingDisposition) : Guard :=
  match c.recipient with
  | .beneficiaryOfAction person => .check "Empfänger ist der Begünstigte genau dieser Verfügung" (person == d.benefits)
  | .landRegistry office legal => .all [.check "Konkret bezeichnetes Grundbuchamt ist bestimmt" !office.isEmpty,
      premise "Für diese Verfügung ist das Grundbuchamt als Empfänger nach § 876 Satz 3 rechtlich bestätigt" legal [registrySource]]
  | .other => .bottom
  | .unknown => gap "Rechtlich einschlägiger Erklärungsempfänger der Zustimmung" [addresseeSource]
  | .disputed => premise "Der Erklärungsempfänger der Zustimmung ist streitig" .disputed [addresseeSource]

private def Consent.declared (c : Consent) (p : RightPledgeAt) (d : UnderlyingDisposition) : Guard :=
  let refs := [addresseeSource, irrevocableSource]
  .all [identified (c.pledge == p.key && c.act == d.id && c.giver == p.holder)
      "Zustimmung betrifft dieselbe Verfügung und stammt vom zugeordneten Pfandgläubiger" refs,
    c.received.seen p.right.asOf "Festgestellte Erklärung der Zustimmung" refs,
    c.recipientGuard d,
    premise "Erklärende Person ist beim Erklären Inhaber dieses Pfandrechts" c.giverHadThisPledgeAtTheDeclaration refs,
    premise "Erklärung stellt rechtlich die Zustimmung zur bezeichneten Aufhebung oder Änderung dar" c.legallyExpressesConsent refs]

inductive ConsentReview where
  | declared (record : Consent) (allRelevantDeclarationsChecked : Evidence := .unknown)
  | noneAfterReview (pledge : RightPledgeKey) (act : String) (through : Observation) (verified : Evidence)
  | unknown | disputed
  deriving Repr

def dispositionRules (p : RightPledgeAt) (d : UnderlyingDisposition) (consent : ConsentReview := .unknown)
    (ending : Option EndingOfRightPledge := none) : List (Branch String) :=
  let requirement := match d.kind with | .change _ => impairmentSource | _ => releaseSource
  let base := d.scope p [requirement] ending
  let required := .all [base, d.requires]
  let timely := match consent with
    | .declared c _ => .all [c.declared p d,
        premise "Zeitliche Wirkung der Zustimmung gerade für diesen Vorgang im geprüften Zeitraum ist geklärt" c.effectToTheDisposition [requirement]]
    | .noneAfterReview key represented through verified => .all [
        identified (key == p.key && represented == d.id) "Ausbleiben betrifft die Zustimmung zur selben Verfügung" [requirement],
        through.seen p.right.asOf "Zeitpunkt, bis zu dem das Fehlen der Zustimmung geprüft ist" [requirement],
        ordered d.when through Moment.noLaterThan "Ausbleiben ist mindestens bis zum einschlägigen Vorgang geprüft" [requirement],
        ordered through (.occurred p.right.asOf) same "Für die Aussage zur Wirksamkeit ist das Ausbleiben bis zum aktuellen Prüfstand belegt" [requirement],
        .deny (premise "Vollständige Prüfung belegt, dass keine Zustimmung zu dieser Verfügung vorliegt" verified [requirement]),
        gap "Wirksame Zustimmung zu dieser Verfügung" [requirement]]
    | .unknown => gap "Zustimmung des Pfandgläubigers zur bezeichneten Verfügung" [requirement]
    | .disputed => premise "Zustimmung des Pfandgläubigers ist streitig" .disputed [requirement]
  let missingConsent := match consent with
    | .declared _ complete => .all [.deny timely,
        premise "Für den Zeitraum sind sämtliche weiteren Zustimmungen zu dieser Verfügung ausgeschlossen" complete [requirement]]
    | _ => .deny timely
  let nonImpairing := match d.kind with
    | .change impairs => .deny (premise "Konkrete Änderung beeinträchtigt das Pfandrecht" impairs [impairmentSource])
    | .unknown => gap "Auswirkung der konkreten Änderung auf das Pfandrecht" [impairmentSource]
    | .disputed => premise "Auswirkung der konkreten Änderung ist streitig" .disputed [impairmentSource]
    | _ => .bottom
  [emit "1276-disposition-requires-pledgees-consent" [requirement] d.id
     "Für die bezeichnete rechtsgeschäftliche Verfügung ist die Zustimmung des Pfandgläubigers erforderlich." required (tick d.when),
   emit "1276-required-consent-missing-in-the-assessed-period" [requirement] d.id
     "Die bezeichnete Verfügung ist im geprüften Zeitraum unwirksam, weil die erforderliche Zustimmung nachweislich fehlt." (.all [required, missingConsent]),
   emit "1276-required-consent-and-other-elements-met" [requirement] d.id
     "Die bezeichnete Verfügung erfüllt das Zustimmungserfordernis und die gesondert geprüften weiteren Voraussetzungen."
     (.all [required, timely, premise "Weitere Voraussetzungen genau dieser Verfügung sind erfüllt" d.otherConditionsForThisDisposition [requirement]]),
   emit "1276-no-consent-for-nonimpairing-change" [impairmentSource] d.id
     "Diese nachweislich nicht beeinträchtigende Änderung verlangt nach § 1276 keine Zustimmung." (.all [base, nonImpairing]) (tick d.when)] ++
   match consent with
   | .declared c _ =>
     let path := match c.recipient with
       | .beneficiaryOfAction _ => (addresseeSource, "1276-consent-declared-to-right-beneficiary", "Die Zustimmung ist dem zugeordneten Begünstigten erklärt.")
       | .landRegistry .. => (registrySource, "1276-recognized-land-registry-recipient-under-876", "In der konkret festgestellten Grundbuchlage genügt die Erklärung gegenüber dem bezeichneten Grundbuchamt.")
       | _ => (addresseeSource, "1276-consent-declared-to-right-beneficiary", "Der für die Zustimmung richtige Empfänger ist zu prüfen.")
     let declared := .all [required, c.declared p d]
     [emit path.2.1 [path.1] d.id path.2.2 declared (tick c.received),
      emit "1276-effective-consent-is-irrevocable" [irrevocableSource] d.id
        "Die zum richtigen Empfänger wirksam erklärte Zustimmung ist unwiderruflich." declared (tick c.received)]
   | _ => []

inductive EnforcementBasis where
  | standard (noDifferentProvisionForThisAction : Evidence)
  | special (citation : String) (governsThisParticularEnforcement : Evidence)
  | unknown | disputed
  deriving Repr

structure EnforceableTitle where
  pledge : RightPledgeKey
  action : String
  claimant : String
  id : String
  executableSince : Observation
  legallyEnforceableForThisSpecificPledgeAndTarget : Evidence := .unknown
  deriving Repr

structure Enforcement where
  pledge : RightPledgeKey
  id : String
  soughtAt : Observation
  basis : EnforcementBasis
  title : Option EnforceableTitle := none
  respectsExecutionLawInThisExtent : Evidence := .unknown
  deriving Repr

def enforcementRules (p : RightPledgeAt) (e : Enforcement) (ending : Option EndingOfRightPledge := none) : List (Branch String) :=
  let refs := [executionSource]
  let base := .all [RightPledgeAt.activeForAct p e.soughtAt ending refs, identified (e.pledge == p.key) "Zwangsvollstreckung betrifft dieselbe Pfandposition am Recht" refs,
    .check "Konkrete Befriedigungshandlung aus dem Recht ist bezeichnet" !e.id.isEmpty,
    e.soughtAt.seen p.right.asOf "Beurteilter Zeitpunkt der Befriedigung aus dem Recht" refs]
  let ordinary := match e.basis with
    | .standard verified => premise "Keine eigenständige abweichende Vorschrift ist für diesen Vorgang einschlägig" verified refs
    | .special cite verified => .all [.check "Abweichende gesetzliche Grundlage ist konkret benannt" !cite.isEmpty,
        .deny (premise "Diese abweichende Vorschrift erfasst die konkrete Befriedigung" verified refs),
        gap "Anwendbarkeit der allgemeinen Vollstreckungsregel bei fehlender Sonderregel" refs]
    | .unknown => gap "Abweichende Vorschrift für Befriedigung aus genau diesem Recht" refs
    | .disputed => premise "Anwendbarkeit einer abweichenden Befriedigungsvorschrift ist streitig" .disputed refs
  let special := match e.basis with
    | .special cite verified => .all [.check "Abweichende gesetzliche Grundlage ist konkret benannt" !cite.isEmpty,
        premise "Diese abweichende Vorschrift erfasst die konkrete Befriedigung" verified refs]
    | .standard verified => .all [.deny (premise "Abschließende Beurteilung belegt die allgemeine Vollstreckungsregel" verified refs),
        gap "Besondere Befriedigungsvorschrift" refs]
    | .unknown => gap "Abweichende Vorschrift für Befriedigung aus genau diesem Recht" refs
    | .disputed => premise "Anwendbarkeit einer abweichenden Befriedigungsvorschrift ist streitig" .disputed refs
  let allowed := match e.title with
    | none => gap "Vollstreckbarer Titel für gerade diese Befriedigung aus dem Recht" refs
    | some t => .all [identified (t.pledge == p.key && t.action == e.id && t.claimant == p.holder)
        "Titel, Pfandgläubiger und Vollstreckung sind einander zugeordnet" refs,
      .check "Vollstreckungstitel ist bezeichnet" !t.id.isEmpty,
      t.executableSince.seen p.right.asOf "Belegter Zeitpunkt der Vollstreckbarkeit des bezeichneten Titels" refs,
      ordered t.executableSince e.soughtAt Moment.noLaterThan "Titel ist bei der beabsichtigten Befriedigung bereits vollstreckbar" refs,
      premise "Titel ist für genau diese Befriedigung aus dem Recht gegen das maßgebliche Vollstreckungsziel vollstreckbar"
        t.legallyEnforceableForThisSpecificPledgeAndTarget refs,
      premise "Vorschriften der Zwangsvollstreckung sind für diesen Vorgang rechtlich geprüft eingehalten"
        e.respectsExecutionLawInThisExtent refs]
  [emit "1277-ordinary-enforcement-requires-an-enforceable-title" refs e.id
     "Befriedigung aus diesem Recht setzt einen vollstreckbaren Titel und die Beachtung des Vollstreckungsrechts voraus."
     (.all [base, ordinary]) (tick e.soughtAt),
   emit "1277-identified-enforcement-qualifies-under-title-and-procedure" refs e.id
     "Für den bezeichneten Befriedigungsvorgang sind vollstreckbarer Titel und eingehaltene Vollstreckungsvorschriften belegt."
     (.all [base, ordinary, allowed]) (tick e.soughtAt),
   emit "1277-special-provision-displaces-the-ordinary-enforcement-rule" refs e.id
     "Die zugeordnete spezielle gesetzliche Vorschrift geht in diesem konkreten Vorgang der allgemeinen Vollstreckungsregel vor."
     (.all [base, special]) (tick e.soughtAt),
   emit "1277-section-1229-remains-unaffected" [preserves1229Source] e.id
     "Die Vorschrift über vorzeitige Verfallabreden (§ 1229) bleibt unberührt." base (tick e.soughtAt),
   emit "1277-section-1245-paragraph-2-remains-unaffected" [preserves1245Source] e.id
     "§ 1245 Abs. 2 über die Grenzen vorzeitigen Verzichts auf Verkaufsregeln bleibt unberührt." base (tick e.soughtAt)]

structure ReturnLink where
  pledge : RightPledgeKey
  physical : BeforeEnding
  medium : MovablesTitle.ObjectKey
  deliveryOfThisObjectWasRequiredToPledgeTheRight : Evidence := .unknown
  actualDeliveryFormsPartOfThisPledgeOnTheRight : Evidence := .unknown
  roleMappingForCorrespondingApplicationEstablished : Evidence := .unknown
  acquisitionAfterRightPledgeOnSameTimeMark : Evidence := .unknown
  deriving Repr

def ReturnLink.scope (r : ReturnLink) (p : RightPledgeAt) : Guard :=
  let refs := [returnSource]
  .all [p.guard refs, identified (r.pledge == p.key && r.medium == r.physical.key.object &&
      r.physical.claim == p.key.claim && r.physical.security.holder == p.holder)
      "Die körperliche Pfandaktenposition betrifft dieselbe Pfandsicherheit am Recht, Forderung, Sache und Person" refs,
    ordered r.physical.security.pledge.completed p.created Moment.noLaterThan
      "Erforderliche körperliche Übergabe ist bei Entstehung der rechtlich zugeordneten Pfandposition am Recht bereits erfolgt" refs,
    premise "Bei der Bestellung gerade dieses Pfandrechts am Recht ist die Übergabe der konkret bezeichneten Sache erforderlich"
      r.deliveryOfThisObjectWasRequiredToPledgeTheRight refs,
    premise "Tatsächliche Übergabe gehört rechtlich gerade zu der geprüften Bestellung des Pfandrechts am Recht"
      r.actualDeliveryFormsPartOfThisPledgeOnTheRight refs,
    premise "Verpfänder, Berechtigter und Besitzstellungen sind für die entsprechende Anwendung von § 1253 diesem Recht zugeordnet"
      r.roleMappingForCorrespondingApplicationEstablished refs]

private def correspondingReturn (p : RightPledgeAt) (r : ReturnLink) (reference : Observation)
    (extra : Guard) (rows : List (Branch String)) : List (Branch String) :=
  rows.map fun raw =>
    emit ("1278-" ++ raw.id) (returnSource :: raw.sources) p.key.subject raw.outcome
      (.all [r.scope p, raw.guard, extra,
        reference.seen p.right.asOf "Rückgabe oder zugeordneter Besitzbefund liegt im Prüfzeitraum" [returnSource],
        ordered p.right.time reference Moment.noLaterThan "Vorherige Pfandposition am Recht besteht beim festgestellten Bezugszeitpunkt" [returnSource]]) raw.eventAt

def actualReturnRules (p : RightPledgeAt) (r : ReturnLink) (facts : ActualReturn)
    (reservation : Option ReturnReservation := none) : List (Branch String) :=
  correspondingReturn p r facts.occurred .top (PledgeEnding.returnExtinctionRules r.physical facts reservation)

def provedEndByReturn (p : RightPledgeAt) (r : ReturnLink) (facts : ActualReturn) : Option EndingOfRightPledge :=
  let rows := actualReturnRules p r facts
  if rows.any (fun row => row.id == "1278-1253-the-pledge-extinguishes-through-actual-return" && row.supported) then
    some ⟨p.key, "§ 1278 in Verbindung mit § 1253 Abs. 1 Satz 1 BGB", facts.occurred, .yes⟩
  else none

def presumedReturnRules (p : RightPledgeAt) (r : ReturnLink) (facts : ReturnPresumption)
    (rebuttal : Option ReturnRebuttal := none) : List (Branch String) :=
  let acquiredAfter := match facts.origin with
    | .thirdParty d =>
      match p.created, d.acquisition with
      | .occurred creation, .occurred acquired =>
        if same creation acquired then premise "Drittbesitz ist bei gemeinsamer Zeitmarke nach Pfandentstehung am Recht eingeordnet"
          r.acquisitionAfterRightPledgeOnSameTimeMark [returnSource]
        else .check "Drittbesitz wurde nach Entstehung des Pfandrechts am Recht erworben" (before creation acquired)
      | _, _ => ordered p.created d.acquisition before "Drittbesitz wurde nach Entstehung des Pfandrechts am Recht erworben" [returnSource]
    | _ => .top
  correspondingReturn p r facts.assessedAt acquiredAfter (PledgeEnding.returnPresumptionRules r.physical facts rebuttal)

namespace Examples

open PledgeEnding.Examples (date atDate assessPledge activationFor)
open PledgesOnRightsEstablishment.Examples (alreadyHeld physicalObject)

def atAct (p : RightPledgeAt) (time : Observation) : RightPledgeAt := {p with right := {p.right with time}}

def obligor := "Holzhändlerin Riva"
def debtorRelationship : ObligorAt := ⟨alreadyHeld.key, obligor, alreadyHeld.right.time, .yes⟩
def rule404 : TransferRuleReview :=
  ⟨alreadyHeld.key, obligor, alreadyHeld.right.time, "§ 404 BGB", "Einwendung aus der Holzlieferungsforderung", .yes, .yes⟩
def defence : ObligorDefence :=
  ⟨alreadyHeld.key, obligor, "Bereits begründete Einwendung W19", atDate 1 1, .yes⟩

def assessedObligor : ObligorAt := { debtorRelationship with atTime := atDate 4 25 }
def transferOrder : CourtOrder :=
  ⟨alreadyHeld.key, "Gerichtliche Verfügung A81", "Verwaltung des verpfändeten Leistungsrechts", .appointed, atDate 4 5, .yes⟩
def lifted : CourtOrder :=
  {transferOrder with id := "Gerichtliche Aufhebung B71", kind := .lifted, legalEvent := atDate 4 15}
def knowledgeable : OrderCommunication := ⟨alreadyHeld.key, transferOrder.id, obligor, atDate 4 9, .yes⟩
def served : OrderCommunication := ⟨alreadyHeld.key, lifted.id, obligor, atDate 4 16, .yes⟩
def noCommunication : CommunicationReview := .noneThrough alreadyHeld.key transferOrder.id obligor assessedObligor.atTime .yes

def release : UnderlyingDisposition :=
  ⟨alreadyHeld.key, "Erlass E3", obligor, atDate 3 19, .release, .yes, .yes⟩
def modification : UnderlyingDisposition := {release with id := "Änderung A4", kind := .change .yes}
def releasePosition := atAct alreadyHeld release.when
def registeredPledge : RightPledgeAt := {
  alreadyHeld with right := {alreadyHeld.right with
      key := {alreadyHeld.key with id := "Pfand an Hypothek H7", right := "Eingetragene Hypothek H7"}
      kind := .otherRight}
}
def registeredModification : UnderlyingDisposition := {modification with pledge := registeredPledge.key}
def approved : Consent :=
  ⟨alreadyHeld.key, release.id, alreadyHeld.holder, .beneficiaryOfAction obligor, atDate 3 17, .yes, .yes, .yes⟩
def approvedViaRegistry : Consent :=
  {approved with pledge := registeredPledge.key, act := registeredModification.id, recipient := .landRegistry "Grundbuchamt W" .yes}

def enforcement : Enforcement :=
  ⟨alreadyHeld.key, "Vollstreckung V9", atDate 3 15, .standard .yes,
    some ⟨alreadyHeld.key, "Vollstreckung V9", alreadyHeld.holder, "Titel T45", atDate 3 10, .yes⟩, .yes⟩
def enforcementPosition := atAct alreadyHeld enforcement.soughtAt

def paperPosition : RightPledgeAt := {
  alreadyHeld with right := {alreadyHeld.right with
      key := {alreadyHeld.key with id := "Pfand am Wertpapierrecht W7", right := "Urkundengebundenes Recht U12"}}
}
def possessionBeforeReturn : BeforeEnding :=
  let base := PledgeEnding.Examples.prior
  let security := assessPledge "Briefübergabe U12" ⟨physicalObject, none⟩ (atDate 2 1)
  {base with security, activation := activationFor security}

def delivery : ReturnLink :=
  ⟨paperPosition.key, possessionBeforeReturn, possessionBeforeReturn.key.object, .yes, .yes, .yes, .unknown⟩

def returnedDocument : ActualReturn :=
  let old := PledgeEnding.Examples.actualReturn
  {old with pledge := possessionBeforeReturn.key, role := {old.role with pledge := possessionBeforeReturn.key}}

def presumption : ReturnPresumption :=
  let b := possessionBeforeReturn
  let old := PledgeEnding.Examples.possession
  {old with pledge := b.key, origin := .privileged ⟨b.key, b.pledgor, .pledgor, old.assessedAt, .unknown⟩}

def noRebuttal : ReturnRebuttal :=
  ⟨possessionBeforeReturn.key, presumption.id, presumption.assessedAt, .no⟩

def thirdPartyRecorded : ReturnPresumption :=
  let b := possessionBeforeReturn
  let received := atDate 3 3
  let trace : PledgeEnding.DerivedPossession := ⟨⟨b.key, b.pledgor, .pledgor, received, .unknown⟩, received, .yes, .unknown⟩
  {presumption with holder := "Abnehmer Joram", origin := .thirdParty trace}

def paperPledgeCreatedAfterThirdAcquisition : RightPledgeAt :=
  {paperPosition with created := atDate 3 5, right := {paperPosition.right with time := atDate 3 6}}

def subsequentRelease : UnderlyingDisposition := {release with pledge := paperPosition.key}

def subsequentEnforcement : Enforcement :=
  {enforcement with pledge := paperPosition.key, title := some ⟨paperPosition.key, enforcement.id,
    paperPosition.holder, "Titel U12", atDate 3 10, .yes⟩}

def provedPaperEnd := provedEndByReturn paperPosition delivery returnedDocument

private def status (rows : List (Branch String)) (id : String) (polarity : Bool := true) : Bool :=
  (rows.find? (·.id == id)).any (fun b => b.guard.established polarity)

private abbrev openGuard (g : Guard) : Prop := g.established = false ∧ g.established false = false

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem prior_obligor_defence_requires_the_correct_right_party_and_time :
    let foreign := {defence with obligor := "Eine andere Schuldnerin"}
    let later := {defence with founded := atDate 1 3}
    (defenceRule alreadyHeld debtorRelationship rule404 defence).supported = true ∧
    (defenceRule alreadyHeld debtorRelationship rule404 later).guard.established false = true ∧
    openGuard (defenceRule alreadyHeld debtorRelationship rule404 foreign).guard := by decide

theorem administration_and_its_lifting_require_a_matching_way_of_communication :
    let k := "1275-judicial-measure-effective-through-actual-knowledge"
    let s := "1275-judicial-measure-effective-through-formal-service"
    let absent := "1275-judicial-measure-not-yet-effective-against-obligor"
    let mismatch := {knowledgeable with courtOrder := "Andere Anordnung"}
    let unknown := administrationRules alreadyHeld assessedObligor transferOrder (.recorded mismatch) .unknown
    status (administrationRules alreadyHeld assessedObligor transferOrder (.recorded knowledgeable)) k = true ∧
    status (administrationRules alreadyHeld assessedObligor lifted .unknown (.recorded served)) s = true ∧
    status (administrationRules alreadyHeld assessedObligor transferOrder noCommunication noCommunication) absent = true ∧
    status unknown k = false ∧ status unknown k false = false ∧ status unknown absent = false := by decide

theorem consent_recipient_and_absence_depend_on_scoped_independent_evidence :
    let needs := "1276-disposition-requires-pledgees-consent"
    let no := "1276-required-consent-missing-in-the-assessed-period"
    let rightRecipient := "1276-consent-declared-to-right-beneficiary"
    let irrevocable := "1276-effective-consent-is-irrevocable"
    let granted := dispositionRules releasePosition release (.declared approved)
    let merelyWrong := dispositionRules releasePosition release (.declared {approved with recipient := .other})
    let provedAbsent := dispositionRules releasePosition release (.noneAfterReview alreadyHeld.key release.id (.occurred alreadyHeld.right.asOf) .yes)
    let registry := dispositionRules (atAct registeredPledge registeredModification.when) registeredModification (.declared approvedViaRegistry)
    let harmless := dispositionRules releasePosition {modification with kind := .change .no}
    status granted needs = true ∧ status granted rightRecipient = true ∧ status granted irrevocable = true ∧
    status provedAbsent no = true ∧ status merelyWrong no = false ∧ status merelyWrong no false = false ∧
    status registry "1276-recognized-land-registry-recipient-under-876" = true ∧
    status harmless "1276-no-consent-for-nonimpairing-change" = true := by decide

theorem enforcement_title_and_special_rule_are_evaluated_independently :
    let req := "1277-ordinary-enforcement-requires-an-enforceable-title"
    let act := "1277-identified-enforcement-qualifies-under-title-and-procedure"
    let special := "1277-special-provision-displaces-the-ordinary-enforcement-rule"
    let known := enforcementRules enforcementPosition enforcement
    let missing := enforcementRules enforcementPosition {enforcement with title := none}
    let other := enforcementRules enforcementPosition {enforcement with basis := .special "§ 1282 Abs. 1 BGB im konkret geprüften Einziehungsfall" .yes}
    status known req = true ∧ status known act = true ∧
    status missing req = true ∧ status missing act = false ∧ status missing act false = false ∧
    status other req false = true ∧ status other special = true ∧
    status other "1277-section-1229-remains-unaffected" = true ∧ status other "1277-section-1245-paragraph-2-remains-unaffected" = true := by decide

theorem return_needs_required_delivery_and_third_party_timing_runs_from_the_right_pledge :
    let ended := "1278-1253-the-pledge-extinguishes-through-actual-return"
    let derived := "1278-1253-later-derived-possession-triggers-the-return-presumption"
    let presumptive := "1278-1253-unrebutted-presumption-carries-extinction-for-this-review"
    let optional := {delivery with deliveryOfThisObjectWasRequiredToPledgeTheRight := .no}
    let unknown := {delivery with deliveryOfThisObjectWasRequiredToPledgeTheRight := .unknown}
    status (actualReturnRules paperPosition delivery returnedDocument) ended = true ∧
    status (actualReturnRules paperPosition optional returnedDocument) ended false = true ∧
    status (actualReturnRules paperPosition unknown returnedDocument) ended = false ∧
    status (presumedReturnRules paperPosition delivery presumption (some noRebuttal)) presumptive = true ∧
    status (presumedReturnRules paperPosition delivery thirdPartyRecorded) derived = true ∧
    status (presumedReturnRules paperPledgeCreatedAfterThirdAcquisition delivery thirdPartyRecorded) derived false = true := by decide

theorem later_acts_use_current_pledge_evidence_and_respect_proved_extinction :
    let consent := "1276-disposition-requires-pledgees-consent"
    let exec := "1277-identified-enforcement-qualifies-under-title-and-procedure"
    let ended := provedPaperEnd
    let onRelease := atAct paperPosition subsequentRelease.when
    let onEnforcement := atAct paperPosition subsequentEnforcement.soughtAt
    let knownAbsent := {onRelease with exactPledgeExistsAndIsHeldForTheSameExtent := .no}
    ended.isSome = true ∧
    status (dispositionRules paperPosition subsequentRelease) consent = false ∧
    status (dispositionRules paperPosition subsequentRelease) consent false = false ∧
    status (enforcementRules paperPosition subsequentEnforcement) exec = false ∧
    status (enforcementRules paperPosition subsequentEnforcement) exec false = false ∧
    status (dispositionRules paperPosition subsequentRelease .unknown ended) consent false = true ∧
    status (enforcementRules paperPosition subsequentEnforcement ended) exec false = true ∧
    status (dispositionRules knownAbsent subsequentRelease) consent false = true ∧
    status (dispositionRules onRelease subsequentRelease .unknown ended) consent = false ∧
    status (dispositionRules onRelease subsequentRelease .unknown ended) consent false = false ∧
    status (enforcementRules onEnforcement subsequentEnforcement ended) exec = false ∧
    status (enforcementRules onEnforcement subsequentEnforcement ended) exec false = false := by decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"RA-" ++ id, description, findings, (date 8 25).tick?, [], []⟩

def cases : List PackageCase := [
  demo "1275-EXISTING-OBLIGOR-DEFENCE"
    "Die Verpflichtete des verpfändeten Leistungsrechts hat eine bereits beim Bestellen begründete Einwendung. Die Voraussetzungen für die entsprechende Anwendung von § 404 sind auf diese Leistungsbeziehung bezogen."
    [obligorAnalogyRule alreadyHeld debtorRelationship rule404, defenceRule alreadyHeld debtorRelationship rule404 defence],
  demo "1275-LATER-DEFENCE"
    "Die konkrete Einwendung ist erst nach der Bestellung begründet. Der geprüfte Zweig betrifft die Erhaltung früherer Einwendungen."
    [defenceRule alreadyHeld debtorRelationship rule404 {defence with founded := atDate 1 3}],
  demo "1275-PLACEMENT-WITH-KNOWLEDGE"
    "Die gerichtliche Übertragung der Ausübung nach § 1217 Abs. 1 ist am 5. April festgestellt. Die Verpflichtete erfährt davon am 9. April tatsächlich."
    (administrationRules alreadyHeld assessedObligor transferOrder (.recorded knowledgeable)),
  demo "1275-LIFTING-WITH-SERVICE"
    "Die gerichtliche Aufhebung derselben Verwaltung ist am 15. April festgestellt. Die Mitteilung darüber wird der zuständigen Verpflichteten am Folgetag förmlich zugestellt."
    (administrationRules alreadyHeld assessedObligor lifted .unknown (.recorded served)),
  demo "1275-PROVEN-NO-COMMUNICATION"
    "Die Maßnahme ist getroffen. Tatsächliche Kenntnis und Zustellung sind bis zum gleichen Prüfzeitpunkt nachweislich ausgeblieben."
    (administrationRules alreadyHeld assessedObligor transferOrder noCommunication noCommunication),
  demo "1275-UNRELATED-NOTICE-OPEN"
    "Die bekannte Mitteilung betrifft eine fremde gerichtliche Anordnung. Kenntnis und Zustellung der konkreten Maßnahme bleiben offen."
    (administrationRules alreadyHeld assessedObligor transferOrder (.recorded {knowledgeable with courtOrder := "Andere Anordnung"})),
  demo "1276-RELEASE-WITH-BENEFICIARY-CONSENT"
    "Der Pfandgläubiger stimmt dem vereinbarten Erlass gegenüber der dadurch begünstigten Person zu. Die übrigen Voraussetzungen der Verfügung sind für diesen Sachverhalt festgestellt."
    (dispositionRules releasePosition release (.declared approved)),
  demo "1276-VERIFIED-ABSENCE-OF-CONSENT"
    "Das verpfändete Recht soll rechtsgeschäftlich aufgehoben werden. Die bis zum Prüfzeitpunkt vollständige Untersuchung belegt das Fehlen der erforderlichen Zustimmung."
    (dispositionRules releasePosition release (.noneAfterReview alreadyHeld.key release.id (.occurred alreadyHeld.right.asOf) .yes)),
  demo "1276-IMPAIRMENT-WITH-REGISTRY-CONSENT"
    "Die Änderung der eingetragenen Hypothek beeinträchtigt das konkret verpfändete Recht. Nach dem beigebrachten Grundbuchbefund ist bei dieser Verfügung die Erklärung gegenüber dem bezeichneten Grundbuchamt ausreichend."
    (dispositionRules (atAct registeredPledge registeredModification.when) registeredModification (.declared approvedViaRegistry)),
  demo "1276-HARMLESS-CHANGE"
    "Die geprüfte Änderung beeinträchtigt das konkret verpfändete Recht nach der rechtlichen Einordnung nicht."
    (dispositionRules releasePosition {modification with kind := .change .no}),
  demo "1276-WRONG-DECLARATION-PATH"
    "Eine Erklärung wurde einem unbeteiligten Dritten zugeleitet. Ob daneben eine hinreichende Zustimmung vorliegt, bleibt ohne weitere Erkenntnisse offen."
    (dispositionRules releasePosition release (.declared {approved with recipient := .other})),
  demo "1277-VALID-ENFORCEMENT-TITLE-AND-PROCEDURE"
    "Der konkret beabsichtigte Vollstreckungsvorgang ist einem vollstreckbaren Titel zugeordnet. Einschlägige Vollstreckungsregeln sind nach dem Sachverhalt eingehalten."
    (enforcementRules enforcementPosition enforcement),
  demo "1277-SPECIAL-COLLECTION-PROVISION"
    "Für die genau bezeichnete Forderung ist ein eigener, qualifizierter Einziehungsweg nach § 1282 Abs. 1 geprüft. Über die Durchführung dieses besonderen Wegs selbst wird hier nicht entschieden."
    (enforcementRules enforcementPosition {enforcement with basis := .special "§ 1282 Abs. 1 BGB im konkret geprüften Einziehungsfall" .yes}),
  demo "1277-MISSING-TITLE-FILE"
    "Die allgemeine Vollstreckungsregel greift, der für diese konkrete Maßnahme erforderliche Titel ist aber noch ohne Beleg."
    (enforcementRules enforcementPosition {enforcement with title := none}),
  demo "1278-ACTUAL-RETURN-OF-THE-REQUIRED-PAPER"
    "Für die Bestellung dieses Pfandrechts am Recht ist die Übergabe der zugeordneten Urkunde erforderlich. Dieselbe Urkunde wird im konkreten Rechtsverhältnis an den Verpfänder tatsächlich zurückgegeben."
    (actualReturnRules paperPosition delivery returnedDocument),
  demo "1278-POSSESSION-PRESUMPTION"
    "Die benötigte Urkunde befindet sich im geprüften Verfahren wieder beim Verpfänder. Nach dem beigebrachten Befund ist die Rückgabevermutung im Verfahren nicht widerlegt."
    (presumedReturnRules paperPosition delivery presumption (some noRebuttal)),
  demo "1278-THIRD-PARTY-HAS-PAPER-BEFORE-RIGHT-PLEDGE-CREATED"
    "Der Dritte erwirbt die Urkunde nach ihrer ursprünglichen körperlichen Übergabe. Die Pfandposition am Recht selbst entsteht erst später."
    (presumedReturnRules paperPledgeCreatedAfterThirdAcquisition delivery thirdPartyRecorded),
  demo "1278-TRANSFER-DOES-NOT-REQUIRE-DELIVERY"
    "Die Urkunde wurde tatsächlich zurückgegeben. Für die Bestellung des konkret verpfändeten Rechts war diese Sachübergabe rechtlich entbehrlich."
    (actualReturnRules paperPosition {delivery with deliveryOfThisObjectWasRequiredToPledgeTheRight := .no} returnedDocument),
  demo "1276-1277-HISTORICAL-STATUS-ALONE"
    "Die Pfandstellung ist zunächst am 2. Januar festgestellt. Für die spätere Verfügung und Vollstreckung fehlt ein eigener Beleg des Fortbestands."
    (dispositionRules paperPosition subsequentRelease ++ enforcementRules paperPosition subsequentEnforcement),
  demo "1278-PROVED-END-BEFORE-LATER-ACTS"
    "Die zugeordnete Rückgabe der zur Verpfändung erforderlichen Urkunde am 12. März trägt das Erlöschen. Beide spätere Vorgänge betreffen exakt dieselbe Pfandposition."
    (actualReturnRules paperPosition delivery returnedDocument ++ dispositionRules paperPosition subsequentRelease .unknown provedPaperEnd ++
      enforcementRules paperPosition subsequentEnforcement provedPaperEnd),
  demo "1276-1277-CONTINUATION-CONTRADICTS-PROVED-END"
    "Trotz nachweislichen Erlöschens bei der Rückgabe wird für dieselbe Pfandposition bei späterer Verfügung und Vollstreckung ein Fortbestand behauptet. Die widersprüchlichen Befunde bleiben streitig."
    (actualReturnRules paperPosition delivery returnedDocument ++
      dispositionRules (atAct paperPosition subsequentRelease.when) subsequentRelease .unknown provedPaperEnd ++
      enforcementRules (atAct paperPosition subsequentEnforcement.soughtAt) subsequentEnforcement provedPaperEnd)]

end Examples

def package : Package := ⟨"pledges-on-rights-administration", "Befriedigung, Zustimmung und Rückgabe beim Pfand an Rechten §§ 1275–1278 BGB", Examples.cases⟩

end GermanLegalLean.BGB.PledgesOnRightsAdministration
