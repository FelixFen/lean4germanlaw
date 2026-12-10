import GermanLegalLean.Statutes.BGB.SuretyAgreement

namespace GermanLegalLean.BGB.DocumentaryDirections

open SuretyAgreement (fact gap followedBy)
open PerformanceBreach (Occurrence)
open LeaseNoticeEvidence (Access)

abbrev receiveSource := "bgb.783.1.delivery-authorizes-recipient-to-collect-in-own-name"
abbrev performSource := "bgb.783.1.delivery-authorizes-drawee-to-perform-for-the-issuers-account"
abbrev dutySource := "bgb.784.1.1.acceptance-obligates-drawee-toward-the-recipient"
abbrev defenceSource := "bgb.784.1.1.defences-limited-to-acceptance-document-or-immediate-defences"
abbrev acceptanceValiditySource := "bgb.784.1.1.defence-concerns-validity-of-acceptance"
abbrev documentTextSource := "bgb.784.1.1.defence-arises-from-direction-text"
abbrev acceptanceTextSource := "bgb.784.1.1.defence-arises-from-acceptance-text"
abbrev directDefenceSource := "bgb.784.1.1.defence-available-immediately-against-recipient"
abbrev notationSource := "bgb.784.2.1.acceptance-by-written-notation-on-the-direction"
abbrev earlySource := "bgb.784.2.2.notation-before-delivery-effective-on-delivery"
abbrev handbackSource := "bgb.785.1.duty-to-perform-only-against-surrender-of-the-direction"

structure Key where
  document : String
  issuer : String
  drawee : String
  beneficiary : String
  deriving BEq, Repr

def Key.identified (k : Key) : Bool :=
  !k.document.isEmpty && !k.issuer.isEmpty && !k.drawee.isEmpty && !k.beneficiary.isEmpty &&
  k.issuer != k.drawee && k.issuer != k.beneficiary && k.drawee != k.beneficiary

inductive RequestedProperty where
  | money (currency : String)
  | securities (description : String)
  | fungibles (description : String) (legallyFungible : Evidence)
  | other (verified : Evidence)
  | unknown | disputed
  deriving Repr

def RequestedProperty.qualifies (p : RequestedProperty) (source : String) : Guard := match p with
  | .money currency => .check "Währung der angewiesenen Geldleistung ist bezeichnet" !currency.isEmpty
  | .securities description => .check "Angewiesene Wertpapierleistung ist bezeichnet" !description.isEmpty
  | .fungibles description proved =>
    .all [.check "Geschuldete Gattung der Sachen ist bezeichnet" !description.isEmpty,
      fact source "Die angewiesene Sache ist rechtlich vertretbar" proved]
  | .other verified => fact source "Belegter Leistungsgegenstand gehört zu Geld, Wertpapieren oder vertretbaren Sachen"
      (absentEvidence verified)
  | .unknown => gap source "Der angewiesene Leistungsgegenstand ist rechtlich einzuordnen"
  | .disputed => fact source "Rechtliche Zuordnung des Leistungsgegenstands ist streitig" .disputed

structure Handing where
  document : String
  givenBy : String
  receivedBy : String
  physicallyGiven : Occurrence
  isActualTransferOfOriginal : Evidence := .unknown
  deriving Repr

def Handing.belongs (h : Handing) (key : Key) (asOf : Tick) (source : String) : Guard :=
  if h.document != key.document || h.givenBy != key.issuer || h.receivedBy != key.beneficiary then
    gap source "Originalurkunde vom konkreten Anweisenden an den bezeichneten Anweisungsempfänger"
  else .all [
    h.physicallyGiven.observed asOf "Tatsächliche Aushändigung an den bezeichneten Empfänger" [source],
    fact source "Der tatsächliche Vorgang übergibt gerade die Originalurkunde" h.isActualTransferOfOriginal]

structure Direction where
  key : Key
  property : RequestedProperty
  documentMade : Occurrence
  delivered : Handing
  signedOrOtherwiseEstablishedAsIssuersUrkunde : Evidence := .unknown
  containsAuthenticDirectionForTheseParties : Evidence := .unknown
  deliveryAfterIssueIfAtSameTime : Evidence := .unknown
  versionAppliesToThisRelationship : Evidence := .unknown
  deriving Repr

def Direction.deliveredWithAuthority (d : Direction) (asOf : Tick) (source : String) : Guard := .all [
  .check "Anweisungsurkunde, Anweisender, Angewiesener und Anweisungsempfänger sind bestimmt" d.key.identified,
  d.property.qualifies source,
  d.documentMade.observed asOf "Ausstellung der konkret bezeichneten Urkunde" [source],
  d.delivered.belongs d.key asOf source,
  followedBy d.documentMade d.delivered.physicallyGiven d.deliveryAfterIssueIfAtSameTime source,
  fact source "Das Original ist dem Anweisenden als seine Urkunde rechtlich zugeordnet" d.signedOrOtherwiseEstablishedAsIssuersUrkunde,
  fact source "Die Urkunde weist den bezeichneten Angewiesenen auf die konkrete Leistung an diesen Empfänger an"
    d.containsAuthenticDirectionForTheseParties,
  fact source "Die geprüfte Fassung erfasst die Urkundenaushändigung" d.versionAppliesToThisRelationship]

def Direction.recipientAuthority (d : Direction) (asOf : Tick) : Guard :=
  d.deliveredWithAuthority asOf receiveSource

def Direction.draweeAuthority (d : Direction) (asOf : Tick) : Guard :=
  d.deliveredWithAuthority asOf performSource

inductive NotationRoute where
  | beforeHanding (notationPrecedesHandingIfAtSameTime : Evidence)
  | afterHanding (access : Access) (handingPrecedesNotationIfAtSameTime : Evidence)
  | unknown | disputed
  deriving Repr

structure Acceptance where
  direction : Key
  actor : String
  counterpart : String
  placed : Occurrence
  signature : Form.DeclarationFacts := {}
  acceptanceOnSameOriginal : Evidence := .unknown
  acceptsThisDirectionWithItsRecordedTerms : Evidence := .unknown
  route : NotationRoute := .unknown
  deriving Repr

def Acceptance.writtenNotation (a : Acceptance) (d : Direction) (asOf : Tick) : Guard :=
  if a.direction != d.key || a.actor != d.key.drawee || a.counterpart != d.key.beneficiary then
    gap notationSource "Schriftlicher Annahmevermerk des konkreten Angewiesenen auf genau dieser Urkunde"
  else .all [
    d.documentMade.observed asOf "Die bezeichnete Urkunde ist ausgestellt" [notationSource],
    a.placed.observed asOf "Die konkrete Annahme wurde auf der Anweisung vermerkt" [notationSource],
    .check "Der tatsächliche Annahmevermerk liegt auf der schon ausgefertigten Anweisung"
      (d.documentMade.atTime ≤ a.placed.atTime),
    fact notationSource "Der Vermerk befindet sich auf genau der Anweisungsurkunde" a.acceptanceOnSameOriginal,
    fact notationSource "Inhalt des Vermerks nimmt diese Anweisung für den bezeichneten Empfänger an"
      a.acceptsThisDirectionWithItsRecordedTerms,
    Form.writtenPaper {declarations := .single a.signature}]

def Acceptance.precedesHanding (a : Acceptance) (d : Direction) (asOf : Tick) : Guard :=
  match a.route with
  | .beforeHanding ordering => .all [
    a.writtenNotation d asOf, d.deliveredWithAuthority asOf earlySource,
    followedBy a.placed d.delivered.physicallyGiven ordering earlySource]
  | .afterHanding .. => .bottom
  | .unknown => gap earlySource "Der schriftliche Vermerk wurde vor der Aushändigung gesetzt"
  | .disputed => fact earlySource "Die Reihenfolge von Annahmevermerk und Aushändigung ist streitig" .disputed

private def acceptanceIssuedAt? (access : Access) (declaration addressee : String) : Option Tick :=
  match access with
  | .assessed e => some e.stamp.madeAt
  | .fromReceipt e => (e.toStamp? declaration addressee).map (·.madeAt)

def Acceptance.effective (a : Acceptance) (d : Direction) (asOf : Tick) : Guard × Option Tick :=
  match a.route with
  | .beforeHanding _ =>
    let g := a.precedesHanding d asOf
    (g, if g.established then some d.delivered.physicallyGiven.atTime else none)
  | .afterHanding evidence order =>
    let (receipt,reached) := evidence.verify a.placed.name a.counterpart asOf dutySource
    let timed := match reached, acceptanceIssuedAt? evidence a.placed.name a.counterpart with
      | some reach, some fromReceipt =>
        if receipt.established && fromReceipt != a.placed.atTime then
          fact dutySource "Zugangsakte und Annahmevermerk widersprechen sich zum Zeitpunkt derselben Erklärung" .disputed
        else .check "Der Annahmevermerk war bis zum konkret belegten Zugang abgegeben" (a.placed.atTime ≤ reach)
      | _, _ => gap dutySource "Belegter Zugang des konkreten Annahmevermerks beim Empfänger"
    let g := Guard.all [
      a.writtenNotation d asOf, d.deliveredWithAuthority asOf dutySource,
      followedBy d.delivered.physicallyGiven a.placed order dutySource, receipt, timed]
    (g, if g.established then reached else none)
  | .unknown => (gap dutySource "Rechtswirksame Annahme gegenüber dem Anweisungsempfänger",none)
  | .disputed => (fact dutySource "Annahmevorgang zum maßgeblichen Zeitpunkt ist streitig" .disputed,none)

def Acceptance.dutyToRecipient (a : Acceptance) (d : Direction) (asOf : Tick) : Guard :=
  (a.effective d asOf).1

inductive DefenceReason where
  | validityOfAcceptance (endorsement : String) (supported : Evidence)
  | textOfInstruction (document : String) (supported : Evidence)
  | textOfAcceptance (endorsement : String) (supported : Evidence)
  | directAgainstRecipient (drawee recipient relationship : String) (supported : Evidence)
  | otherRelationship (onlyIndirect : Evidence)
  | unknown | disputed
  deriving Repr

def DefenceReason.source : DefenceReason → String
  | .validityOfAcceptance .. => acceptanceValiditySource
  | .textOfInstruction .. => documentTextSource
  | .textOfAcceptance .. => acceptanceTextSource
  | .directAgainstRecipient .. => directDefenceSource
  | _ => defenceSource

def DefenceReason.allowed (r : DefenceReason) (a : Acceptance) (d : Direction) (asOf : Tick) : Guard :=
  let category := match r with
    | .validityOfAcceptance declaration proved | .textOfAcceptance declaration proved =>
      if declaration != a.placed.name then gap defenceSource "Bezug zur konkreten Annahme"
      else fact defenceSource "Einwendung betrifft unmittelbar Gültigkeit oder Inhalt gerade dieser Annahme" proved
    | .textOfInstruction document proved =>
      if document != d.key.document then gap defenceSource "Bezug zur konkreten Anweisung"
      else fact defenceSource "Einwendung ergibt sich aus dem Inhalt genau dieser Anweisung" proved
    | .directAgainstRecipient drawee beneficiary relationship proved =>
      if drawee != d.key.drawee || beneficiary != d.key.beneficiary || relationship.isEmpty then
        gap defenceSource "Unmittelbare Einwendung gegenüber dem konkreten Anweisungsempfänger"
      else fact defenceSource "Dem Angewiesenen steht die bezeichnete Einwendung direkt gegen diesen Empfänger zu" proved
    | .otherRelationship established =>
      fact defenceSource "Einwendung fällt nach Prüfung der Beziehungen in eine zulässige Kategorie" (absentEvidence established)
    | .unknown => gap defenceSource "Inhalt und persönliche Beziehungen der konkret erhobenen Einwendung"
    | .disputed => fact defenceSource "Einwendungsgrund oder Rechtsbezug ist streitig" .disputed
  let position := match r with
    | .validityOfAcceptance .. =>
      .check "Die Wirksamkeitseinwendung bezieht sich auf die für diese Anweisung behauptete Annahme"
        (d.key.identified && a.direction == d.key && a.actor == d.key.drawee && a.counterpart == d.key.beneficiary &&
          !a.placed.name.isEmpty && a.placed.atTime ≤ asOf)
    | _ => a.dutyToRecipient d asOf
  Guard.all [position,category]

inductive SurrenderFile where
  | actual (document recipient drawee : String) (handover : Occurrence) (originalSurrendered : Evidence)
      (afterHandingIfAtSameTime : Evidence) (appliesToDemandAtAssessment : Evidence)
  | tender (document recipient drawee : String) (tendered : Occurrence) (appropriateConcurrentSurrender : Evidence)
      (afterHandingIfAtSameTime : Evidence) (appliesToDemandAtAssessment : Evidence)
  | incomplete (notOfferedOrSurrendered : Evidence)
  | unknown | disputed
  deriving Repr

def SurrenderFile.forPerformance (s : SurrenderFile) (d : Direction) (a : Acceptance) (asOf : Tick) : Guard :=
  let tender := match s with
    | .actual document beneficiary drawee event proved order applies
    | .tender document beneficiary drawee event proved order applies =>
      if document != d.key.document || beneficiary != d.key.beneficiary || drawee != d.key.drawee then
        gap handbackSource "Rückgabe oder Zug-um-Zug-Angebot der konkreten Urkunde an den Angewiesenen"
      else .all [
        event.observed asOf "Rückgabe oder rechtlich eingeordnetes Angebot zur gleichzeitigen Rückgabe" [handbackSource],
        followedBy d.delivered.physicallyGiven event order handbackSource,
        fact handbackSource "Die konkrete Originalurkunde wird als Gegenleistung ordnungsgemäß ausgehändigt oder angeboten" proved,
        fact handbackSource "Die frühere Aushändigung oder das Angebot gilt im Prüfzeitpunkt für genau diese Leistung aus der Annahme" applies]
    | .incomplete complete => fact handbackSource "Originalurkunde wird nach vollständiger Prüfung zur Gegenleistung ausgehändigt"
        (absentEvidence complete)
    | .unknown => gap handbackSource "Aushändigung der Originalurkunde zur konkreten Leistung"
    | .disputed => fact handbackSource "Aushändigung der Urkunde zur konkreten Leistung ist streitig" .disputed
  Guard.all [a.dutyToRecipient d asOf,tender]

end GermanLegalLean.BGB.DocumentaryDirections
