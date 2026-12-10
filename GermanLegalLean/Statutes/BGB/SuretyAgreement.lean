import GermanLegalLean.Statutes.BGB.Form
import GermanLegalLean.Statutes.BGB.LeaseNoticeEvidence
import GermanLegalLean.Statutes.BGB.Obligations
import GermanLegalLean.Statutes.BGB.PerformanceBreach

namespace GermanLegalLean.BGB.SuretyAgreement

open PerformanceBreach (Occurrence)
open Obligations (Datum)
open LeaseNoticeEvidence (Access)

abbrev promiseSource := "bgb.765.1.1.surety-promises-creditor-performance-of-third-party-obligation"
abbrev futureSource := "bgb.765.2.1.surety-for-future-or-conditional-obligation"
abbrev writtenSource := "bgb.766.1.written-issue-required-for-the-surety-declaration"
abbrev electronicSource := "bgb.766.2.electronic-issue-does-not-replace-writing"
abbrev cureSource := "bgb.766.3.form-defect-cured-to-extent-surety-fulfils-main-obligation"

def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]
def gap (source label : String) : Guard := fact source label .unknown

structure PrincipalKey where
  obligation : String
  relation : String
  creditor : String
  debtor : String
  deriving BEq, Repr

def PrincipalKey.identified (p : PrincipalKey) : Bool :=
  !p.obligation.isEmpty && !p.relation.isEmpty && !p.creditor.isEmpty && !p.debtor.isEmpty && p.creditor != p.debtor

structure SuretyKey where
  contract : String
  surety : String
  forDebt : PrincipalKey
  deriving BEq, Repr

def SuretyKey.identified (g : SuretyKey) : Bool :=
  g.forDebt.identified && !g.contract.isEmpty && !g.surety.isEmpty &&
    g.surety != g.forDebt.creditor && g.surety != g.forDebt.debtor

inductive AtUndertaking where
  | existing (proved : Evidence)
  | future (sufficientlyDesignatedFutureDebt : Evidence)
  | conditional (clause : String) (securedAsAConditionalDebt : Evidence)
  | unknown | disputed
  deriving Repr

def AtUndertaking.permits (a : AtUndertaking) : Guard :=
  match a with
  | .existing proven => fact promiseSource "Verbindlichkeit des Dritten besteht bei Übernahme der Bürgschaft" proven
  | .future proven => fact futureSource "Die künftig entstehende Schuld ist als Gegenstand der Bürgschaft hinreichend bestimmbar" proven
  | .conditional clause proven => .all [.check "Gesicherte auf eine Bedingung bezogene Schuld ist bezeichnet" !clause.isEmpty,
      fact futureSource "Die konkret gesicherte Verbindlichkeit steht unter der rechtlich eingeordneten Bedingung" proven]
  | .unknown => gap promiseSource "Bezeichnete bestehende, künftige oder bedingte Hauptverbindlichkeit"
  | .disputed => fact promiseSource "Rechtliche Zuordnung der bezeichneten Verbindlichkeit ist streitig" .disputed

def AtUndertaking.anticipatory (a : AtUndertaking) : Guard :=
  match a with
  | .existing _ => .bottom
  | _ => a.permits

structure Undertaking where
  key : SuretyKey
  madeTo : String
  accepted : Occurrence
  atUndertaking : AtUndertaking
  sameVersionAppliesToThisRelationship : Evidence := .unknown
  mutualAssentToCoverDebtAsSurety : Evidence := .unknown
  otherValidityRequirements : Evidence := .unknown
  deriving Repr

def Undertaking.bound (u : Undertaking) (asOf : Tick) (source : String) : Guard := .all [
  .check "Bürge, Gläubiger, Hauptschuldner und gesicherte Schuld sind verschieden und identifiziert"
    (u.key.identified && u.madeTo == u.key.forDebt.creditor),
  u.accepted.observed asOf "Belegter Abschluss des Bürgschaftsvertrags" [source],
  fact source "Die geprüfte Fassung ist für dieses Bürgschaftsverhältnis anwendbar" u.sameVersionAppliesToThisRelationship,
  fact source "Bürge und Gläubiger sind sich über das Einstehen für die bezeichnete Drittschuld einig"
    u.mutualAssentToCoverDebtAsSurety,
  fact source "Rechtliche Wirksamkeitsvoraussetzungen außerhalb der hier geprüften Form sind erfüllt"
    u.otherValidityRequirements]

def Undertaking.obligation (u : Undertaking) (asOf : Tick) : Guard :=
  .all [u.bound asOf promiseSource,u.atUndertaking.permits]

def Undertaking.futureOrConditional (u : Undertaking) (asOf : Tick) : Guard :=
  .all [u.bound asOf futureSource,u.atUndertaking.anticipatory]

inductive CommercialCharacter where
  | nonCommercial (legallyClassified : Evidence)
  | commercial (contract : SuretyKey) (legallyAssessedOnTheSuretysSide : Evidence)
  | unknown | disputed
  deriving Repr

def CommercialCharacter.commercialFor (m : CommercialCharacter) (g : SuretyKey) (source : String) : Guard :=
  match m with
  | .nonCommercial verified =>
    fact source "Die Bürgschaft ist auf der Seite dieses Bürgen nach der geprüften Einordnung ein Handelsgeschäft"
      (absentEvidence verified)
  | .commercial key verified =>
    if key != g then gap source "Handelsgeschäft auf der Seite genau dieses Bürgen für diesen Vertrag"
    else fact source "Diese Bürgschaft ist auf Seiten des Bürgen ein Handelsgeschäft im Sinne des HGB" verified
  | .unknown => gap source "Handelsgeschäft des konkret bezeichneten Bürgen ist nach §§ 343, 344, 350 HGB einzuordnen"
  | .disputed => fact source "Handelsgeschäft des Bürgen ist streitig" .disputed

inductive Medium where
  | paper (document : Form.DeclarationFacts)
  | notarisedOrEquivalent (facts : Form.Facts) (legallySubstitutesWritingForThisSurety : Evidence)
  | electronic (electronicallyIssued : Evidence)
  | onlyOral (fileComplete : Evidence)
  | unknown | disputed
  deriving Repr

structure Declaration where
  key : SuretyKey
  issuer : String
  recipient : String
  issued : Occurrence
  access : Option Access := none
  form : Medium := .unknown
  thisIsTheOperativeDeclaration : Evidence := .unknown
  deriving Repr

private def Declaration.accessIssuance (d : Declaration) : Option Tick :=
  match d.access with
  | some (.assessed verification) => some verification.stamp.madeAt
  | some (.fromReceipt original) => (original.toStamp? d.issued.name d.recipient).map (·.madeAt)
  | none => none

def Declaration.issuedToCreditor (d : Declaration) (u : Undertaking) (asOf : Tick) (source : String) : Guard :=
  if d.key != u.key || d.issuer != u.key.surety || d.recipient != u.key.forDebt.creditor then
    gap source "Die Erklärung ist genau diesem Bürgen, seinem Gläubiger und der bezeichneten Schuld zuzuordnen"
  else
    let (proof,time) := Access.recorded d.access d.issued.name d.recipient asOf source
    .all [d.issued.observed asOf "Abgabe der konkret bezeichneten Bürgschaftserklärung" [source],
      fact source "Die bezeichnete Erklärung ist rechtlich die maßgebliche Erteilung dieses Bürgschaftsversprechens"
        d.thisIsTheOperativeDeclaration,
      proof,
      match time,d.accessIssuance with
      | some reached,some issued =>
        if proof.established && issued != d.issued.atTime then
          fact source "Abgabeakte und Zugangsbeleg widersprechen sich beim Abgabezeitpunkt" .disputed
        else .check "Erteilung ging dem Gläubiger bis zum belegten Vertragsschluss zu"
          (d.issued.atTime ≤ reached && reached ≤ u.accepted.atTime)
      | _,_ => gap source "Maßgebliche Abgabe und Zugang der Erklärung beim Gläubiger"]

def Declaration.ordinaryWriting (d : Declaration) (u : Undertaking) (asOf : Tick) : Guard :=
  let medium := match d.form with
    | .paper facts => Form.writtenPaper {declarations := .single facts}
    | .notarisedOrEquivalent facts assessed =>
      .all [.any [Form.authenticatedEquivalentWriting facts,Form.notarialForm facts],
        fact writtenSource "Diese tatsächlich beurkundete oder beglaubigte Form ersetzt rechtlich die Schriftform im konkreten Fall" assessed]
    | .electronic proven =>
      fact electronicSource "Die festgestellte elektronische Erteilung erfüllt die verlangte Schriftform" (absentEvidence proven)
    | .onlyOral complete => fact writtenSource "Schriftliche Erteilung liegt in der vollständigen relevanten Akte vor"
        (absentEvidence complete)
    | .unknown => gap writtenSource "Form der maßgeblichen Erteilung"
    | .disputed => fact writtenSource "Form der maßgeblichen Erteilung ist streitig" .disputed
  .all [d.issuedToCreditor u asOf writtenSource,medium]

def validWithoutCure (u : Undertaking) (d : Declaration) (h : CommercialCharacter) (asOf : Tick) : Guard := .all [
  u.obligation asOf,d.issuedToCreditor u asOf writtenSource,
  .any [d.ordinaryWriting u asOf,h.commercialFor u.key writtenSource]]

def electronicBar (u : Undertaking) (d : Declaration) (h : CommercialCharacter) (asOf : Tick) : Guard := .all [
  u.obligation asOf,d.issuedToCreditor u asOf electronicSource,
  .deny (h.commercialFor u.key electronicSource),
  match d.form with
  | .electronic proven =>
    fact electronicSource "Die Akte belegt eine elektronische Erteilung der maßgeblichen Bürgschaftserklärung" proven
  | .unknown => gap electronicSource "Ob die maßgebliche Erteilung elektronisch erfolgte"
  | .disputed => fact electronicSource "Elektronische Erteilung ist streitig" .disputed
  | _ => .bottom]

structure CurePayment where
  key : SuretyKey
  paidBy : String
  receivedBy : String
  payment : Occurrence
  principalDischargedCents : Datum Nat := .unknown
  fulfillsExactlyThisPrincipalObligation : Evidence := .unknown
  authorizedToReceiveForCreditor : Evidence := .unknown
  paidAfterUndertakingAtSameTime : Evidence := .unknown
  deriving Repr

def followedBy (earlier later : Occurrence) (sameTime : Evidence) (source : String) : Guard :=
  if earlier.name == later.name then
    fact source "Verschiedene rechtliche Ereignisse teilen widersprüchlich dieselbe Kennung" .disputed
  else if earlier.atTime == later.atTime then
    fact source "Die spätere Handlung folgt an derselben Zeitmarke nachweisbar der früheren" sameTime
  else .check "Die frühere Handlung ist vor der späteren belegt" (earlier.atTime < later.atTime)

def CurePayment.extent (p : CurePayment) (u : Undertaking) (d : Declaration) (h : CommercialCharacter)
    (asOf : Tick) : Guard × Option Nat :=
  let assessed := Guard.all [
    u.obligation asOf,d.issuedToCreditor u asOf cureSource,
    .deny (d.ordinaryWriting u asOf),.deny (h.commercialFor u.key cureSource),
    .check "Belegter Zahlungsvorgang des Bürgen führt zur Erfüllung genau der gesicherten Hauptschuld"
      (p.key == u.key && p.paidBy == u.key.surety && !p.receivedBy.isEmpty),
    (if p.receivedBy == u.key.forDebt.creditor then .top
     else fact cureSource "Der Empfänger durfte diese Leistung mit Wirkung für den Gläubiger entgegennehmen"
       p.authorizedToReceiveForCreditor),
    p.payment.observed asOf "Der Bürge hat die bezeichnete Leistung tatsächlich erbracht" [cureSource],
    followedBy u.accepted p.payment p.paidAfterUndertakingAtSameTime cureSource,
    fact cureSource "Die Erfüllung tilgt in der erfassten Höhe genau diese Hauptverbindlichkeit"
      p.fulfillsExactlyThisPrincipalObligation,
    p.principalDischargedCents.checked "Durch den Bürgen erfüllter Betrag der Hauptschuld in Cent" [cureSource]
      (fun n => .check "Ein positiver Teil der Hauptschuld ist erfüllt" (0 < n))]
  (assessed,if assessed.established then p.principalDischargedCents.value? else none)

end GermanLegalLean.BGB.SuretyAgreement
