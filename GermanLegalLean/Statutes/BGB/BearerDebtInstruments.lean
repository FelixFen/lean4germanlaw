import GermanLegalLean.Statutes.BGB.SuretyAgreement

namespace GermanLegalLean.BGB.BearerDebtInstruments

open SuretyAgreement (fact gap followedBy)
open PerformanceBreach (Occurrence)
open Obligations (Datum)

abbrev holderClaimSource := "bgb.793.1.1.bearer-entitled-to-dispose-may-claim-the-promised-performance"
abbrev dischargeSource := "bgb.793.1.2.issuer-is-discharged-even-by-performance-to-an-unauthorized-bearer"
abbrev signatureConditionSource := "bgb.793.2.1.document-may-require-a-special-form-of-signature"
abbrev printedSignatureSource := "bgb.793.2.2.mechanically-reproduced-name-signature-suffices"
abbrev involuntaryIssueSource := "bgb.794.1.1.issuer-bound-on-theft-loss-or-other-involuntary-circulation"
abbrev laterLifeEventSource := "bgb.794.2.1.later-death-or-incapacity-before-issue-does-not-prevent-validity"
abbrev defenceSource := "bgb.796.1.only-defences-of-issue-content-or-immediately-against-holder"
abbrev againstSurrenderSource := "bgb.797.1.performance-duty-only-against-surrender-of-bearer-instrument"
abbrev issuerOwnershipSource := "bgb.797.2.surrender-transfers-document-ownership-even-from-unauthorized-bearer"

structure Key where
  document : String
  issuer : String
  promise : String
  deriving BEq, Repr

def Key.identified (k : Key) : Bool :=
  !k.document.isEmpty && !k.issuer.isEmpty && !k.promise.isEmpty

inductive Signature where
  | handwrittenName (authentic : Evidence)
  | mechanicalName (identifiesAndIsAttributableToIssuer : Evidence)
  | differentMethod (notAQualifiedNameSignature : Evidence)
  | unknown | disputed
  deriving Repr

def Signature.ordinary (s : Signature) (source : String) : Guard := match s with
  | .handwrittenName proved =>
    fact source "Eigenhändiger und dem Aussteller zurechenbarer Namenszug ist belegt" proved
  | .mechanicalName proved =>
    fact printedSignatureSource "Mechanisch vervielfältigter Namenszug des Ausstellers ist belegt" proved
  | .differentMethod classified =>
    fact source "Unterschrift erfüllt nach Prüfung den gesetzlichen Namenszug" (absentEvidence classified)
  | .unknown => gap source "Tatsächliche und zurechenbare Unterschrift auf der Urkunde"
  | .disputed => fact source "Art oder Zurechnung der Unterschrift auf dieser Urkunde ist streitig" .disputed

structure RequiredSignature where
  key : Key
  clause : String
  imposedByThisInstrument : Evidence := .unknown
  prescribedSignatureCompliedWith : Evidence := .unknown
  deriving Repr

def RequiredSignature.applicable (f : RequiredSignature) (key : Key) : Guard :=
  if f.key != key || f.clause.isEmpty then
    gap signatureConditionSource "Wirksame Formbestimmung in genau dieser Schuldverschreibung"
  else fact signatureConditionSource "In der Urkunde ist die konkrete Voraussetzung für die Gültigkeit ihrer Unterzeichnung bestimmt"
    f.imposedByThisInstrument

inductive SignatureRegime where
  | ordinary (exhaustedNoSpecialForm : Evidence)
  | special (details : RequiredSignature)
  | unknown | disputed
  deriving Repr

def SignatureRegime.valid (f : SignatureRegime) (key : Key) (s : Signature) : Guard := match f with
  | .ordinary .yes => .all [
    fact signatureConditionSource "Eine abweichende Unterschriftsform ist für diese Urkunde ausgeschlossen" .yes,
    s.ordinary holderClaimSource]
  | .ordinary .disputed => fact signatureConditionSource "Das Fehlen abweichender Unterzeichnungsanforderungen ist streitig" .disputed
  | .ordinary _ => gap signatureConditionSource "Maßgebliche Unterzeichnungsform ohne bestätigte Vollständigkeit der gewöhnlichen Prüfung"
  | .special requirement =>
    let applies := requirement.applicable key
    if applies.established then .all [applies,
      fact signatureConditionSource "Die tatsächliche Unterzeichnung erfüllt die aus dieser Urkunde geltende Formbestimmung"
        requirement.prescribedSignatureCompliedWith]
    else if applies.established false then
      gap signatureConditionSource "Die anderweitige für diese Urkunde maßgebliche Form muss eigenständig geprüft werden"
    else applies
  | .unknown => gap signatureConditionSource "Etwaige besondere Bestimmung in der Urkunde zur Unterzeichnungsform"
  | .disputed => fact signatureConditionSource "Geltung der besonderen Unterzeichnungsform ist streitig" .disputed

def SignatureRegime.specialRequirement (f : SignatureRegime) (key : Key) : Guard := match f with
  | .ordinary complete => fact signatureConditionSource "Für diese Urkunde liegt eine besondere Formbestimmung vor"
      (absentEvidence complete)
  | .special requirement => requirement.applicable key
  | .unknown => gap signatureConditionSource "Besondere Formbestimmung in dieser Urkunde"
  | .disputed => fact signatureConditionSource "Besondere Formbestimmung ist streitig" .disputed

inductive PromisedObject where
  | money (currency : String)
  | propertyOrService (description : String)
  deriving BEq, Repr

def PromisedObject.identified : PromisedObject → Bool
  | .money currency | .propertyOrService currency => !currency.isEmpty

structure Instrument where
  key : Key
  signedAt : Occurrence
  signature : Signature
  signatureRules : SignatureRegime
  subject : PromisedObject
  dueAt : Datum Tick := .unknown
  expresslyPromisesPerformanceToBearer : Evidence := .unknown
  issuerCapableAndEffectiveWhenSigned : Evidence := .unknown
  thisIsTheActualPaperInstrument : Evidence := .unknown
  pinnedLawApplies : Evidence := .unknown
  deriving Repr

def Instrument.issued (b : Instrument) (asOf : Tick) (source : String) : Guard := .all [
  .check "Aussteller, Inhaberurkunde und Inhalt des Leistungsversprechens sind bezeichnet"
    (b.key.identified && b.subject.identified),
  b.signedAt.observed asOf "Wirksamkeitsrelevante Ausstellung der konkret bezeichneten Urkunde" [source],
  fact source "Genau dieses Papier ist die Originalurkunde zum konkreten Leistungsversprechen"
    b.thisIsTheActualPaperInstrument,
  fact source "Die Urkunde verspricht die konkrete Leistung an ihren jeweiligen Inhaber"
    b.expresslyPromisesPerformanceToBearer,
  fact source "Geschäftsfähigkeit und sonstige persönliche Wirksamkeitsbedingungen bei Ausstellung sind für den Aussteller rechtlich belegt"
    b.issuerCapableAndEffectiveWhenSigned,
  fact source "Die geprüfte Fassung ist für genau dieses Inhaberpapier anwendbar" b.pinnedLawApplies,
  b.signatureRules.valid b.key b.signature]

def Instrument.printedFormSuffices (b : Instrument) (asOf : Tick) : Guard := .all [
  b.issued asOf printedSignatureSource,
  match b.signatureRules,b.signature with
  | .ordinary _,.mechanicalName verified =>
    fact printedSignatureSource "Zum Beleg liegt gerade eine mechanisch vervielfältigte Namensunterschrift vor" verified
  | .special _,_ =>
    gap printedSignatureSource "Bei einer besonderen Formbestimmung bedarf die mechanische Unterschrift eigener Prüfung"
  | .unknown,_ | _,.unknown => gap printedSignatureSource "Art der Unterschrift und geltende Formbestimmung"
  | .disputed,_ | _,.disputed => fact printedSignatureSource "Unterzeichnungsform ist streitig" .disputed
  | _,_ => .bottom]

def Instrument.due (b : Instrument) (asOf : Tick) (source : String) : Guard :=
  b.dueAt.checked "Maßgebliche Fälligkeit nach dem Inhalt der konkreten Schuldverschreibung" [source]
    (fun due => .check "Das konkrete Versprechen ist zum Beurteilungszeitpunkt fällig" (due ≤ asOf))

inductive InvoluntaryCause where
  | theft | loss | otherWithoutWill
  deriving Repr

inductive IssueRoute where
  | withWill (authorized : Evidence)
  | withoutWill (kind : InvoluntaryCause) (positionLost : Occurrence)
      (lostOrInvoluntaryReleaseOfThisOriginal : Evidence) (lossPrecedesCirculationAtSameTime : Evidence)
  | unknown | disputed
  deriving Repr

structure Circulation where
  key : Key
  act : Occurrence
  route : IssueRoute
  actuallyPutIntoCirculation : Evidence := .unknown
  followsIssuanceIfAtSameTime : Evidence := .unknown
  deriving Repr

def Circulation.actual (c : Circulation) (b : Instrument) (asOf : Tick) (source : String) : Guard :=
  if c.key != b.key then gap source "Inverkehrgabe genau der authentisch ausgestellten Schuldverschreibung"
  else .all [
    b.issued asOf source,
    c.act.observed asOf "Die konkret bezeichnete Urkunde gelangte tatsächlich in den Verkehr" [source],
    followedBy b.signedAt c.act c.followsIssuanceIfAtSameTime source,
    fact source "Die Originalurkunde wurde in dem bezeichneten Vorgang tatsächlich ausgegeben"
      c.actuallyPutIntoCirculation]

def Circulation.involuntary (c : Circulation) (b : Instrument) (asOf : Tick) : Guard :=
  if c.key != b.key then gap involuntaryIssueSource "Unfreiwillige Inverkehrgabe genau dieser Schuldverschreibung"
  else match c.route with
  | .withoutWill kind lost proven before =>
    let label := match kind with
      | .theft => "Die bezeichnete Schuldverschreibung wurde dem Aussteller gestohlen"
      | .loss => "Die bezeichnete Schuldverschreibung ging dem Aussteller verloren"
      | .otherWithoutWill => "Das bezeichnete Original verließ den Herrschaftsbereich sonst ohne Ausgabewillen des Ausstellers"
    .all [c.actual b asOf involuntaryIssueSource,
      lost.observed asOf "Bestätigtes Ereignis vor der unfreiwilligen Inverkehrgabe" [involuntaryIssueSource],
      .check "Verlust oder Entziehung betrifft erst die bereits ausgefertigte Urkunde" (b.signedAt.atTime ≤ lost.atTime),
      if lost.name == c.act.name then
        if lost.atTime != c.act.atTime then
          fact involuntaryIssueSource "Zum Eintritt desselben Umlaufereignisses stehen sich zwei Zeiten gegenüber" .disputed
        else fact involuntaryIssueSource "Verlust des Originals und Inverkehrgabe liegen im selben rechtlich eingeordneten Vorgang"
          before
      else followedBy lost c.act before involuntaryIssueSource,
      fact involuntaryIssueSource label proven]
  | .withWill proof => fact involuntaryIssueSource "Unfreiwillige Inverkehrgabe ist für den konkret erfassten Vorgang belegt"
      (absentEvidence proof)
  | .unknown => gap involuntaryIssueSource "Ausgabewille oder Verlust-, Diebstahls- beziehungsweise sonstiger unfreiwilliger Vorgang"
  | .disputed => fact involuntaryIssueSource "Freiwilligkeit dieses Umlaufs ist streitig" .disputed

def Circulation.binds (c : Circulation) (b : Instrument) (asOf : Tick) : Guard :=
  match c.route with
  | .withWill authorized => .all [c.actual b asOf holderClaimSource,
    fact holderClaimSource "Der konkrete Vorgang ist als freiwillige Begebung durch den Aussteller belegt" authorized]
  | _ => c.involuntary b asOf

inductive IssuerChange where
  | death | lossOfCapacity
  deriving Repr

structure IssuerEvent where
  key : Key
  issuer : String
  change : IssuerChange
  act : Occurrence
  deathOrLaterIncapacityIsLegallyProved : Evidence := .unknown
  afterSignedIfAtSameTime : Evidence := .unknown
  beforeCirculationIfAtSameTime : Evidence := .unknown
  deriving Repr

def IssuerEvent.noExclusionFromLaterEvent (e : IssuerEvent) (b : Instrument) (c : Circulation) (asOf : Tick) : Guard :=
  if e.key != b.key || e.issuer != b.key.issuer then
    gap laterLifeEventSource "Späterer Tod oder Eintritt der Geschäftsunfähigkeit genau des Ausstellers"
  else .all [
    c.actual b asOf laterLifeEventSource,
    e.act.observed asOf "Belegtes persönliches Ereignis nach Ausstellung und vor Begebung" [laterLifeEventSource],
    followedBy b.signedAt e.act e.afterSignedIfAtSameTime laterLifeEventSource,
    followedBy e.act c.act e.beforeCirculationIfAtSameTime laterLifeEventSource,
    fact laterLifeEventSource (match e.change with
      | .death => "Der Aussteller verstarb nach Ausstellung der Urkunde"
      | .lossOfCapacity => "Die rechtlich festgestellte Geschäftsunfähigkeit begann nach Ausstellung")
      e.deathOrLaterIncapacityIsLegallyProved]

structure Holding where
  key : Key
  holder : String
  assessedAt : Tick
  possessesOriginal : Evidence := .unknown
  authorizedToDispose : Evidence := .unknown
  deriving Repr

def Holding.actual (h : Holding) (b : Instrument) (asOf : Tick) (source : String) : Guard :=
  if h.key != b.key || h.assessedAt != asOf || h.holder.isEmpty then
    gap source "Beleg für den Besitz der konkreten Originalurkunde im rechtlich maßgeblichen Zeitpunkt"
  else fact source "Die bezeichnete Person ist im Prüfzeitpunkt Inhaber genau dieser Originalurkunde" h.possessesOriginal

def Holding.mayClaim (h : Holding) (b : Instrument) (c : Circulation) (asOf : Tick) : Guard := .all [
  c.binds b asOf,b.due asOf holderClaimSource,h.actual b asOf holderClaimSource,
  fact holderClaimSource "Inhaber ist rechtlich zur Verfügung über die bezeichnete Urkunde berechtigt" h.authorizedToDispose]

end GermanLegalLean.BGB.BearerDebtInstruments
