import GermanLegalLean.Statutes.BGB.LinkedOnlineTravel
import GermanLegalLean.Statutes.BGB.Form

namespace GermanLegalLean.BGB.PackageTravelInformationContents

open PackageTravelContracts (Trip fact gap)
open PerformanceBreach (Occurrence)

abbrev priorSource := "bgb.651d.1.1.precontract-information-art-250-one-to-three"
abbrev costSource := "bgb.651d.2.1.additional-costs-only-after-prior-disclosure"
abbrev termsSource := "bgb.651d.3.1.identified-precontract-information-incorporated"
abbrev copySource := "bgb.651d.3.2.contract-copy-or-confirmation-at-or-promptly-after-conclusion"
abbrev laterSource := "bgb.651d.3.3.necessary-travel-documents-before-departure"
abbrev specialSource := "bgb.651d.5.1.online-special-information-art-250-four-and-eight"

inductive Topic where
  | destinations | route | transport | departuresAndConnections | lodging | meals | visitsAndIncludedActivities
  | groupSize | language | mobility | traders | totalPrice | payment | minimumParticipants | passportsAndHealth
  | withdrawal | insurance
  deriving BEq, Repr

def Topic.all : List Topic := [.destinations,.route,.transport,.departuresAndConnections,.lodging,.meals,
  .visitsAndIncludedActivities,.groupSize,.language,.mobility,.traders,.totalPrice,.payment,.minimumParticipants,
  .passportsAndHealth,.withdrawal,.insurance]

def Topic.label : Topic → String
  | .destinations => "Art. 250 § 3 Nr. 1 a, Bestimmungsorte und Aufenthaltszeiträume"
  | .route => "Art. 250 § 3 Nr. 1 b, Route"
  | .transport => "Art. 250 § 3 Nr. 1 c, Transportmittel und Klasse"
  | .departuresAndConnections => "Art. 250 § 3 Nr. 1 d, Abreise, Rückreise und Stationen"
  | .lodging => "Art. 250 § 3 Nr. 1 e, Unterkunft"
  | .meals => "Art. 250 § 3 Nr. 1 f, Mahlzeiten"
  | .visitsAndIncludedActivities => "Art. 250 § 3 Nr. 1 g, weitere inbegriffene Leistungen"
  | .groupSize => "Art. 250 § 3 Nr. 1 h, Gruppe und ungefähre Größe"
  | .language => "Art. 250 § 3 Nr. 1 i, Sprache touristischer Leistungen"
  | .mobility => "Art. 250 § 3 Nr. 1 j, allgemeine und verlangte individuelle Eignung bei eingeschränkter Mobilität"
  | .traders => "Art. 250 § 3 Nr. 2, beteiligte Unternehmer und ihre Kontaktdaten"
  | .totalPrice => "Art. 250 § 3 Nr. 3, Gesamtpreis mit Steuern und Zusatzkosten"
  | .payment => "Art. 250 § 3 Nr. 4, Zahlungsmodalitäten und Sicherheiten"
  | .minimumParticipants => "Art. 250 § 3 Nr. 5, Teilnehmerzahl und Rücktrittsfrist des Veranstalters"
  | .passportsAndHealth => "Art. 250 § 3 Nr. 6, Pässe, Visa, Visumfristen und Gesundheit"
  | .withdrawal => "Art. 250 § 3 Nr. 7, Rücktritt und Entschädigung"
  | .insurance => "Art. 250 § 3 Nr. 8, mögliche Versicherungen"

def Topic.incorporated (t : Topic) : Bool :=
  !([.traders,.passportsAndHealth,.insurance] : List Topic).contains t

inductive CopyTopic where
  | acceptedSpecialRequests | responsibilityAndAssistance | insolvencyProtection | localContacts
  | defectNotice | contactWithUnaccompaniedMinor | complaintProcess | alternativeDisputeResolution
  | euOnlineDisputePlatform | transferRight
  deriving BEq, Repr

def CopyTopic.all : List CopyTopic := [.acceptedSpecialRequests,.responsibilityAndAssistance,.insolvencyProtection,
  .localContacts,.defectNotice,.contactWithUnaccompaniedMinor,.complaintProcess,.alternativeDisputeResolution,
  .euOnlineDisputePlatform,.transferRight]

def CopyTopic.label : CopyTopic → String
  | .acceptedSpecialRequests => "Art. 250 § 6 Abs. 2 Nr. 1, vereinbarte besondere Vorgaben"
  | .responsibilityAndAssistance => "Art. 250 § 6 Abs. 2 Nr. 2, Gesamtverantwortung und Beistand"
  | .insolvencyProtection => "Art. 250 § 6 Abs. 2 Nr. 3, Insolvenzschutz und Kontaktdaten"
  | .localContacts => "Art. 250 § 6 Abs. 2 Nr. 4, erreichbare Kontaktstelle"
  | .defectNotice => "Art. 250 § 6 Abs. 2 Nr. 5, unverzügliche Anzeige eines Reisemangels"
  | .contactWithUnaccompaniedMinor => "Art. 250 § 6 Abs. 2 Nr. 6, erreichbare Kontaktperson bei unbeaufsichtigter Reise mit Unterkunft"
  | .complaintProcess => "Art. 250 § 6 Abs. 2 Nr. 7 a, interne Beschwerdeverfahren"
  | .alternativeDisputeResolution => "Art. 250 § 6 Abs. 2 Nr. 7 b, alternative Verbraucherstreitbeilegung"
  | .euOnlineDisputePlatform => "Art. 250 § 6 Abs. 2 Nr. 7 c, Anwendbarkeit des Verweises auf die EU-Streitbeilegungsplattform"
  | .transferRight => "Art. 250 § 6 Abs. 2 Nr. 8, Vertragsübertragung"

structure ItemEvidence (α : Type) where
  subject : α
  relevant : Evidence := .unknown
  accuratelyDisclosed : Evidence := .unknown
  deriving Repr

def ItemEvidence.checked {α : Type} [BEq α] (list : List (ItemEvidence α)) (ks : α)
    (label source : String) (alwaysRequired : Bool := false) : Guard :=
  match list.filter (·.subject == ks) with
  | [e] =>
    if alwaysRequired then fact source (label ++ " vollständig und zutreffend mitgeteilt") e.accuratelyDisclosed
    else .any [
      .deny (fact source (label ++ " ist für diesen Fall einschlägig") e.relevant),
      fact source (label ++ " vollständig und zutreffend mitgeteilt") e.accuratelyDisclosed]
  | [] => gap source (label ++ " ist für den geprüften Umfang einzeln beurteilt")
  | _ => fact source (label ++ " hat mehrere nicht zusammengeführte Befunde") .disputed

def precontractItems (items : List (ItemEvidence Topic)) (source : String) : Guard :=
  .all (Topic.all.map fun t => ItemEvidence.checked items t t.label source)

def confirmationItems (items : List (ItemEvidence CopyTopic)) (source : String) : Guard :=
  .all (CopyTopic.all.map fun t =>
    ItemEvidence.checked items t t.label source
      ([.responsibilityAndAssistance,.localContacts,.defectNotice,.transferRight].contains t))

structure PresentationQuality where
  clear : Evidence := .unknown
  understandable : Evidence := .unknown
  prominent : Evidence := .unknown
  written : Evidence := .unknown
  readable : Evidence := .unknown
  deriving Repr

def PresentationQuality.explained (q : PresentationQuality) (source : String) : Guard := .all [
  fact source "Angaben sind klar" q.clear,
  fact source "Angaben sind verständlich" q.understandable,
  fact source "Angaben sind in hervorgehobener Weise mitgeteilt" q.prominent,
  .any [.deny (fact source "Unterrichtung erfolgte schriftlich" q.written),
    fact source "Schriftlich erteilte Angaben sind leserlich" q.readable]]

inductive Annex where
  | standard11 | guestSchool12 | linked13
  deriving BEq, Repr

inductive NoticeDelivery where
  | standardSheet (annex : Annex) (correctlyCompletedAndProvided : Evidence)
  | readByTelephone (annex : Annex) (contentCompletelySuppliedOnCall : Evidence)
      (contractIntendedToBeConcludedByPhone : Evidence)
  | absent | unknown | disputed
  deriving Repr

def NoticeDelivery.sufficient (d : NoticeDelivery) (a : Annex) (source : String) : Guard :=
  match d with
  | .standardSheet used complete => .all [.check "Das einschlägige Formblatt ist verwendet" (used == a),
      fact source "Das einschlägige Formblatt wurde zutreffend ausgefüllt und zur Verfügung gestellt" complete]
  | .readByTelephone used complete byPhone => .all [
      .check "Die Ausnahme für telefonische Unterrichtung erfasst die Formblätter nach Art. 250 § 2 Abs. 1 und 2"
        (a != .linked13),
      .check "Telefonisch vermittelte Angaben entsprechen dem einschlägigen Formblatt" (used == a),
      fact source "Der Pauschalreisevertrag soll telefonisch geschlossen werden" byPhone,
      fact source "Die Angaben des einschlägigen Formblatts wurden telefonisch vollständig mitgeteilt" complete]
  | .absent => fact source "Das einschlägige Formblatt oder die gesetzlich zugelassene telefonische Unterrichtung liegt vor" .no
  | .unknown => gap source "Verwendung des Formblatts oder zugelassene Telefonunterrichtung"
  | .disputed => fact source "Formblatt oder telefonische Unterrichtung ist streitig" .disputed

inductive DurableDelivery where
  | paper (isPaperProvided : Evidence)
  | other (document : Form.DeclarationFacts)
  | absent | unknown | disputed
  deriving Repr

def DurableDelivery.medium (d : DurableDelivery) (source : String) : Guard :=
  match d with
  | .paper e => fact source "Papier wurde zur Verfügung gestellt" e
  | .other document => .all [
    fact source "Die konkrete Unterlage befindet sich auf dem geprüften Datenträger" document.declarationOnMedium,
    Form.retention "Unternehmer" document,Form.reproduction "Unternehmer" document]
  | .absent => fact source "Unterlage ist auf einem dauerhaften Datenträger bereitgestellt" .no
  | .unknown => gap source "Dauerhaft bereitgestellter Datenträger"
  | .disputed => fact source "Bereitgestellter Datenträger ist streitig" .disputed

structure PaperEntitlement where
  simultaneousPhysicalPresence : Evidence := .unknown
  outsideBusinessPremises : Evidence := .unknown
  agreedToOtherDurableMedium : Evidence := .unknown
  deriving Repr

def PaperEntitlement.applies (p : PaperEntitlement) : Guard := .any [
  fact copySource "Vertrag ist bei gleichzeitiger körperlicher Anwesenheit geschlossen" p.simultaneousPhysicalPresence,
  .all [fact copySource "Vertrag ist außerhalb von Geschäftsräumen geschlossen" p.outsideBusinessPremises,
    .deny (fact copySource "Reisender stimmt einem anderen dauerhaften Datenträger zu"
      p.agreedToOtherDurableMedium)]]

def PaperEntitlement.mediumAcceptable (p : PaperEntitlement) (d : DurableDelivery) : Guard :=
  .all [d.medium copySource,match d with
    | .paper _ => .top
    | .other _ => .deny p.applies
    | _ => gap copySource "Bei Papieranspruch wird dieser tatsächlich erfüllt"]

end GermanLegalLean.BGB.PackageTravelInformationContents
