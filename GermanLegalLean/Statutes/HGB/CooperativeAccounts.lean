import GermanLegalLean.Statutes.BGB.AvoidanceGrounds
import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.HGB.CooperativeAccounts

open BGB (Branch Package PackageCase)
open BGB.AvoidanceGrounds (Moment)

abbrev draftSource := "hgb.336.1.1.board-extends-accounts-by-notes-and-prepares-management-report"
abbrev fiveSource := "hgb.336.1.2.accounts-and-report-prepared-in-first-five-months"
abbrev fourSource := "hgb.336.1.3.four-months-for-capital-market-cooperatives"
abbrev section264Source := "hgb.336.2.1.1.section-264-parts-apply"
abbrev section265Source := "hgb.336.2.1.2.sections-265-to-289e-apply-except-277-3-and-285-17"
abbrev section289fSource := "hgb.336.2.1.3.section-289f-4-applies-under-cooperative-act"
abbrev microReliefSource := "hgb.336.2.3.micro-cooperatives-use-micro-reliefs-of-337-4-and-338-4"
abbrev creditsSource := "hgb.337.1.1.member-credits-instead-of-subscribed-capital"
abbrev leavingSource := "hgb.337.1.2.credits-of-leaving-members-stated-separately"
abbrev arrearsAssetSource := "hgb.337.1.3.arrears-shown-as-credits-appear-as-asset-item"
abbrev arrearsNoteSource := "hgb.337.1.4.arrears-not-shown-as-credits-noted-at-credits"
abbrev nominalSource := "hgb.337.1.5.arrears-at-nominal-value"
abbrev minCapitalSource := "hgb.337.1.6.statutory-minimum-capital-stated-separately"
abbrev reservesSource := "hgb.337.2.1.result-reserves-instead-of-profit-reserves"
abbrev legalReserveSource := "hgb.337.2.1.1.legal-reserve"
abbrev otherReservesSource := "hgb.337.2.1.2.other-result-reserves-with-note"
abbrev carriedInSource := "hgb.337.3.1.amounts-placed-by-assembly-from-prior-profit"
abbrev addedSource := "hgb.337.3.2.amounts-placed-from-annual-surplus"
abbrev withdrawnSource := "hgb.337.3.3.amounts-withdrawn-for-the-year"
abbrev microEquitySource := "hgb.337.4.1.micro-cooperatives-show-credits-and-legal-reserve-as-davon"
abbrev memberCountSource := "hgb.338.1.1.notes-state-member-numbers"
abbrev creditChangeSource := "hgb.338.1.2.notes-state-changes-in-credits-and-liability-sums"
abbrev associationSource := "hgb.338.2.1.1.notes-name-audit-association"
abbrev organsSource := "hgb.338.2.1.2.notes-name-board-and-supervisory-members"
abbrev receivablesSource := "hgb.338.3.1.only-receivables-against-organ-members-instead-of-285-9"
abbrev groupedSource := "hgb.338.3.2.receivables-may-be-summed-per-organ"
abbrev microNotesSource := "hgb.338.4.1.micro-cooperatives-may-omit-notes-if-stated-under-balance-sheet"
abbrev transmitSource := "hgb.339.1.1.board-transmits-to-company-register-within-twelve-months"
abbrev certificateSource := "hgb.339.1.2.audit-certificate-transmitted-with-accounts-refusal-noted-and-signed"
abbrev laterCertificateSource := "hgb.339.1.3.audit-certificate-transmitted-without-delay-after-audit"
abbrev amendedSource := "hgb.339.1.4.amended-version-transmitted"
abbrev disclosureProvisionsSource := "hgb.339.2.1.sections-325-and-326-to-329-apply"
abbrev fineBoardSource := "hgb.339.3.1.fine-proceedings-against-board-members-on-application"
abbrev fineCooperativeSource := "hgb.339.3.2.fine-proceedings-may-also-run-against-the-cooperative"

private def branch (subject : String) (t : Option Tick) (id : String) (sources : List String) (outcome : String)
    (g : Guard) : Branch String :=
  ⟨id, sources, subject, outcome, g, if g.established then t else none⟩

private def sameYear (d : BGB.Deadlines.Date) (n : Nat) : BGB.Deadlines.Date :=
  (d.addDays 1).addMonthsClip (.ofNat n)

/-- Der Tag liegt vor dem Tag, der `n` Monate nach dem Beginn des auf den Abschlussstichtag folgenden Geschäftsjahrs liegt. -/
def withinMonths (balanceDate day : BGB.Deadlines.Date) (n : Nat) : Bool :=
  compare day (sameYear balanceDate n) == .lt

inductive Actor where
  | board | other
  deriving BEq, DecidableEq, Repr

/-! ### § 336 Absatz 1: Aufstellung und Fristen -/

structure Draft where
  name : String
  atTime : Moment
  balanceDate : BGB.Deadlines.Date
  preparedOn : BGB.Deadlines.Date
  preparer : Actor
  cooperative : Evidence := .unknown
  /-- Der Anhang bildet mit Bilanz und Gewinn- und Verlustrechnung eine Einheit. -/
  notesAdded : Evidence := .unknown
  managementReport : Evidence := .unknown
  capitalMarket : Evidence := .unknown
  /-- Die Genossenschaft begibt ausschließlich die von § 327a erfassten Schuldtitel. -/
  onlyDebt327a : Evidence := .unknown
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Draft.scope (a : Draft) (source : String) : Guard := .all [
  .check "Die Aufstellung ist bezeichnet" (!a.name.isEmpty),
  .fact "Der ausgewiesene HGB-Stand gilt für den geprüften Zeitpunkt" a.pinnedVersionApplies [source],
  .fact "Es handelt sich um eine Genossenschaft" a.cooperative [source]]

def Draft.duty (a : Draft) : Guard := .all [
  a.scope draftSource,
  .check "Der Vorstand stellt auf" (a.preparer == .board),
  .fact "Der Jahresabschluss ist um einen mit Bilanz und Gewinn- und Verlustrechnung einheitlichen Anhang erweitert" a.notesAdded [draftSource],
  .fact "Ein Lagebericht ist aufgestellt" a.managementReport [draftSource]]

def Draft.shortDeadlineApplies (a : Draft) : Guard := .all [
  .fact "Die Genossenschaft ist kapitalmarktorientiert im Sinne des § 264d" a.capitalMarket [fourSource],
  .deny (.fact "Sie begibt ausschließlich die von § 327a erfassten Schuldtitel" a.onlyDebt327a [fourSource])]

def Draft.fiveMonths (a : Draft) : Guard := .all [
  a.scope fiveSource,
  .deny a.shortDeadlineApplies,
  .check "Aufstellung innerhalb der ersten fünf Monate des folgenden Geschäftsjahrs"
    (withinMonths a.balanceDate a.preparedOn 5)]

def Draft.fourMonths (a : Draft) : Guard := .all [
  a.scope fourSource,
  a.shortDeadlineApplies,
  .check "Aufstellung innerhalb der ersten vier Monate des folgenden Geschäftsjahrs"
    (withinMonths a.balanceDate a.preparedOn 4)]

def Draft.findings (a : Draft) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "duty" [draftSource]
     "Der Vorstand hat den Jahresabschluss um einen Anhang erweitert und einen Lagebericht aufgestellt" a.duty,
   b "five" [fiveSource] "Aufstellung innerhalb der Regelfrist von fünf Monaten" a.fiveMonths,
   b "four" [fourSource] "Aufstellung innerhalb der verkürzten Frist von vier Monaten bei Kapitalmarktorientierung" a.fourMonths]

/-! ### § 336 Absatz 2 und § 339 Absatz 2: entsprechend anzuwendende Vorschriften -/

structure Provision where
  paragraph : Nat
  letter : String := ""
  absatz : String := ""
  satz : Nat := 0
  halbsatz : Nat := 0
  nummer : Nat := 0
  deriving Repr

/-- Nummer 1: § 264 Absatz 1 Satz 4 erster Halbsatz sowie Absätze 1a und 2. -/
def Provision.nr1 (p : Provision) : Bool :=
  p.paragraph == 264 && ((p.absatz == "1" && p.satz == 4 && p.halbsatz == 1) || p.absatz == "1a" || p.absatz == "2")

/-- Nummer 2: §§ 265 bis 289e, ausgenommen § 277 Absatz 3 Satz 1 und § 285 Nummer 17. -/
def Provision.nr2 (p : Provision) : Bool :=
  (((265 ≤ p.paragraph && p.paragraph ≤ 288) && p.letter == "") ||
    (p.paragraph == 289 && ["", "a", "b", "c", "d", "e"].contains p.letter)) &&
  !(p.paragraph == 277 && p.absatz == "3" && p.satz == 1) && !(p.paragraph == 285 && p.nummer == 17)

/-- Nummer 3: § 289f Absatz 4. -/
def Provision.nr3 (p : Provision) : Bool := p.paragraph == 289 && p.letter == "f" && p.absatz == "4"

/-- § 339 Absatz 2: § 325 Absätze 2a, 2b, 4 und 6 sowie §§ 326 bis 329. -/
def Provision.disclosure (p : Provision) : Bool :=
  (p.paragraph == 325 && ["2a", "2b", "4", "6"].contains p.absatz) || (326 ≤ p.paragraph && p.paragraph ≤ 329 && p.letter == "")

inductive Relief where
  | section337Abs4 | section338Abs4 | other
  deriving BEq, DecidableEq, Repr

structure Application where
  name : String
  atTime : Moment
  provision : Provision
  relief : Relief
  /-- Die Genossenschaft erfüllt die Merkmale des § 267a Absatz 1. -/
  micro : Evidence := .unknown
  /-- Dieser Abschnitt bestimmt für die Vorschrift etwas anderes. -/
  sectionDiffers : Evidence := .unknown
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Application.scope (a : Application) (source : String) : Guard := .all [
  .check "Die Vorschrift ist bezeichnet" (a.provision.paragraph > 0),
  .fact "Der ausgewiesene HGB-Stand gilt für den geprüften Zeitpunkt" a.pinnedVersionApplies [source]]

def Application.applies (a : Application) (source : String) (listed : Bool) : Guard := .all [
  a.scope source,
  .check "Die Vorschrift gehört zu den entsprechend anzuwendenden" listed,
  .deny (.fact "Dieser Abschnitt bestimmt etwas anderes" a.sectionDiffers [source])]

def Application.relieved (a : Application) : Guard := .all [
  a.scope microReliefSource,
  .fact "Die Genossenschaft erfüllt die Merkmale für Kleinstkapitalgesellschaften nach § 267a Absatz 1" a.micro [microReliefSource],
  .check "Die Erleichterung ist die des § 337 Absatz 4 oder des § 338 Absatz 4"
    (a.relief == .section337Abs4 || a.relief == .section338Abs4)]

def Application.findings (a : Application) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "nr1" [section264Source] "§ 264 Absatz 1 Satz 4 erster Halbsatz, Absätze 1a und 2 sind entsprechend anzuwenden"
     (a.applies section264Source a.provision.nr1),
   b "nr2" [section265Source] "Die Vorschrift der §§ 265 bis 289e ist entsprechend anzuwenden"
     (a.applies section265Source a.provision.nr2),
   b "nr3" [section289fSource] "§ 289f Absatz 4 ist nach Maßgabe des Genossenschaftsgesetzes entsprechend anzuwenden"
     (a.applies section289fSource a.provision.nr3),
   b "micro" [microReliefSource] "Die Kleinstgenossenschaft darf die Erleichterung für Kleinstkapitalgesellschaften anwenden" a.relieved,
   b "disclosure" [disclosureProvisionsSource] "Die Offenlegungsvorschrift ist nach § 339 Absatz 2 entsprechend anzuwenden"
     (a.applies disclosureProvisionsSource a.provision.disclosure)]

/-! ### § 337: Bilanz -/

inductive Arrears where
  | none | inCredits | notInCredits
  deriving BEq, DecidableEq, Repr

inductive Place where
  | balanceSheet | notes | nowhere
  deriving BEq, DecidableEq, Repr

def Place.stated : Place → Bool
  | .nowhere => false
  | _ => true

structure Balance where
  name : String
  atTime : Moment
  creditsShown : Evidence := .unknown
  subscribedCapitalShown : Evidence := .unknown
  leavingShown : Evidence := .unknown
  arrears : Arrears := .none
  arrearsAssetItem : Evidence := .unknown
  arrearsNoted : Evidence := .unknown
  arrearsAtNominal : Evidence := .unknown
  statuteMinimum : Evidence := .unknown
  minimumShown : Evidence := .unknown
  resultReserves : Evidence := .unknown
  profitReservesShown : Evidence := .unknown
  legalReserve : Evidence := .unknown
  otherReserves : Evidence := .unknown
  reserve73 : Evidence := .unknown
  reserve73Noted : Evidence := .unknown
  carriedIn : Place := .nowhere
  added : Place := .nowhere
  withdrawn : Place := .nowhere
  micro : Evidence := .unknown
  usesRelief : Evidence := .unknown
  davonShown : Evidence := .unknown
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Balance.scope (a : Balance) (source : String) : Guard := .all [
  .check "Die Bilanz ist bezeichnet" (!a.name.isEmpty),
  .fact "Der ausgewiesene HGB-Stand gilt für den geprüften Zeitpunkt" a.pinnedVersionApplies [source]]

def Balance.credits (a : Balance) : Guard := .all [
  a.scope creditsSource,
  .fact "Die Geschäftsguthaben der Mitglieder sind ausgewiesen" a.creditsShown [creditsSource],
  .deny (.fact "Gezeichnetes Kapital ist ausgewiesen" a.subscribedCapitalShown [creditsSource])]

def Balance.leaving (a : Balance) : Guard := .all [
  a.scope leavingSource, .fact "Die Guthaben der ausgeschiedenen Mitglieder sind gesondert angegeben" a.leavingShown [leavingSource]]

def Balance.arrearsAsset (a : Balance) : Guard := .all [
  a.scope arrearsAssetSource,
  .any [.check "Rückstände sind nicht als Geschäftsguthaben ausgewiesen" (a.arrears != .inCredits),
        .fact "Der Betrag steht aktivisch unter „Rückständige fällige Einzahlungen auf Geschäftsanteile“" a.arrearsAssetItem [arrearsAssetSource]]]

def Balance.arrearsNote (a : Balance) : Guard := .all [
  a.scope arrearsNoteSource,
  .any [.check "Rückstände sind als Geschäftsguthaben ausgewiesen oder fehlen" (a.arrears != .notInCredits),
        .fact "Der Betrag ist beim Posten „Geschäftsguthaben“ vermerkt" a.arrearsNoted [arrearsNoteSource]]]

def Balance.nominal (a : Balance) : Guard := .all [
  a.scope nominalSource,
  .any [.check "Es bestehen keine rückständigen Einzahlungen" (a.arrears == .none),
        .fact "Der Betrag ist mit dem Nennwert angesetzt" a.arrearsAtNominal [nominalSource]]]

def Balance.minimum (a : Balance) : Guard := .all [
  a.scope minCapitalSource,
  .any [.deny (.fact "Die Satzung bestimmt ein Mindestkapital" a.statuteMinimum [minCapitalSource]),
        .fact "Das Mindestkapital ist gesondert angegeben" a.minimumShown [minCapitalSource]]]

def Balance.reserves (a : Balance) : Guard := .all [
  a.scope reservesSource,
  .fact "Ergebnisrücklagen sind ausgewiesen" a.resultReserves [reservesSource],
  .deny (.fact "Gewinnrücklagen sind ausgewiesen" a.profitReservesShown [reservesSource])]

def Balance.legalReserveItem (a : Balance) : Guard := .all [
  a.reserves, a.scope legalReserveSource, .fact "Die gesetzliche Rücklage ist gesondert aufgegliedert" a.legalReserve [legalReserveSource]]

def Balance.otherReserveItem (a : Balance) : Guard := .all [
  a.reserves, a.scope otherReservesSource,
  .fact "Die anderen Ergebnisrücklagen sind gesondert aufgegliedert" a.otherReserves [otherReservesSource],
  .any [.deny (.fact "Es besteht eine Ergebnisrücklage nach § 73 Absatz 3 des Genossenschaftsgesetzes" a.reserve73 [otherReservesSource]),
        .fact "Die Rücklage und die auszuzahlenden Beträge sind vermerkt" a.reserve73Noted [otherReservesSource]]]

def Balance.placed (a : Balance) (p : Place) (source : String) : Guard := .all [
  a.scope source, .check "Der Betrag ist in der Bilanz oder im Anhang gesondert aufgeführt" p.stated]

def Balance.microEquity (a : Balance) : Guard := .all [
  a.scope microEquitySource,
  .any [.deny (.fact "Die Erleichterung nach § 266 Absatz 1 Satz 4 wird genutzt" a.usesRelief [microEquitySource]),
        .all [.fact "Die Genossenschaft ist eine Kleinstgenossenschaft" a.micro [microEquitySource],
              .fact "Geschäftsguthaben und gesetzliche Rücklage stehen als „Davon“-Vermerk im Passivposten A" a.davonShown [microEquitySource]]]]

def Balance.findings (a : Balance) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "credits" [creditsSource] "Die Geschäftsguthaben sind an Stelle des gezeichneten Kapitals ausgewiesen" a.credits,
   b "leaving" [leavingSource] "Die Guthaben ausgeschiedener Mitglieder sind gesondert angegeben" a.leaving,
   b "arrears-asset" [arrearsAssetSource] "Rückstände im Geschäftsguthaben stehen auf der Aktivseite" a.arrearsAsset,
   b "arrears-note" [arrearsNoteSource] "Rückstände außerhalb des Geschäftsguthabens sind vermerkt" a.arrearsNote,
   b "nominal" [nominalSource] "Rückstände sind mit dem Nennwert angesetzt" a.nominal,
   b "minimum" [minCapitalSource] "Das satzungsmäßige Mindestkapital ist gesondert angegeben" a.minimum,
   b "reserves" [reservesSource] "Ergebnisrücklagen sind an Stelle der Gewinnrücklagen ausgewiesen" a.reserves,
   b "legal-reserve" [legalReserveSource] "Die gesetzliche Rücklage ist aufgegliedert" a.legalReserveItem,
   b "other-reserves" [otherReservesSource] "Die anderen Ergebnisrücklagen sind aufgegliedert und vermerkt" a.otherReserveItem,
   b "carried-in" [carriedInSource] "Die von der Generalversammlung eingestellten Beträge sind aufgeführt" (a.placed a.carriedIn carriedInSource),
   b "added" [addedSource] "Die aus dem Jahresüberschuss eingestellten Beträge sind aufgeführt" (a.placed a.added addedSource),
   b "withdrawn" [withdrawnSource] "Die entnommenen Beträge sind aufgeführt" (a.placed a.withdrawn withdrawnSource),
   b "micro-equity" [microEquitySource] "Die Kleinstgenossenschaft weist Geschäftsguthaben und gesetzliche Rücklage als „Davon“-Posten aus" a.microEquity]

/-! ### § 338: Anhang -/

structure Notes where
  name : String
  atTime : Moment
  memberCounts : Evidence := .unknown
  creditChanges : Evidence := .unknown
  liabilitySum : Evidence := .unknown
  associationNamed : Evidence := .unknown
  organMembersNamed : Evidence := .unknown
  hasSupervisoryChair : Evidence := .unknown
  chairMarked : Evidence := .unknown
  onlyReceivables : Evidence := .unknown
  groupedPerOrgan : Evidence := .unknown
  micro : Evidence := .unknown
  notesOmitted : Evidence := .unknown
  statedUnderBalanceSheet : Evidence := .unknown
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Notes.scope (a : Notes) (source : String) : Guard := .all [
  .check "Der Anhang ist bezeichnet" (!a.name.isEmpty),
  .fact "Der ausgewiesene HGB-Stand gilt für den geprüften Zeitpunkt" a.pinnedVersionApplies [source]]

def Notes.members (a : Notes) : Guard := .all [
  a.scope memberCountSource,
  .fact "Eingetretene, ausgeschiedene und am Schluss vorhandene Mitglieder sind angegeben" a.memberCounts [memberCountSource]]

def Notes.credits (a : Notes) : Guard := .all [
  a.scope creditChangeSource,
  .fact "Veränderung der Geschäftsguthaben und Haftsummen ist angegeben" a.creditChanges [creditChangeSource],
  .fact "Die Gesamthaftsumme am Jahresschluss ist angegeben" a.liabilitySum [creditChangeSource]]

def Notes.association (a : Notes) : Guard := .all [
  a.scope associationSource, .fact "Name und Anschrift des Prüfungsverbands sind angegeben" a.associationNamed [associationSource]]

def Notes.organs (a : Notes) : Guard := .all [
  a.scope organsSource,
  .fact "Alle Mitglieder von Vorstand und Aufsichtsrat sind mit Familiennamen und Vornamen genannt" a.organMembersNamed [organsSource],
  .any [.deny (.fact "Es gibt einen Vorsitzenden des Aufsichtsrats" a.hasSupervisoryChair [organsSource]),
        .fact "Der Vorsitzende ist als solcher bezeichnet" a.chairMarked [organsSource]]]

def Notes.receivables (a : Notes) : Guard := .all [
  a.scope receivablesSource,
  .fact "Angegeben sind lediglich die Forderungen gegen Mitglieder von Vorstand oder Aufsichtsrat" a.onlyReceivables [receivablesSource]]

def Notes.grouped (a : Notes) : Guard := .all [
  a.receivables, a.scope groupedSource,
  .fact "Die Beträge sind je Organ in einer Summe zusammengefasst" a.groupedPerOrgan [groupedSource]]

def Notes.microOmission (a : Notes) : Guard := .all [
  a.scope microNotesSource,
  .any [.deny (.fact "Der Anhang entfällt" a.notesOmitted [microNotesSource]),
        .all [.fact "Die Genossenschaft ist eine Kleinstgenossenschaft" a.micro [microNotesSource],
              .fact "Die Angaben stehen unter der Bilanz" a.statedUnderBalanceSheet [microNotesSource]]]]

def Notes.findings (a : Notes) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "members" [memberCountSource] "Die Mitgliederzahlen sind im Anhang angegeben" a.members,
   b "credits" [creditChangeSource] "Veränderungen der Guthaben und Haftsummen sind im Anhang angegeben" a.credits,
   b "association" [associationSource] "Der Prüfungsverband ist im Anhang genannt" a.association,
   b "organs" [organsSource] "Die Organmitglieder sind im Anhang genannt" a.organs,
   b "receivables" [receivablesSource] "Angegeben sind nur die Forderungen gegen Organmitglieder" a.receivables,
   b "grouped" [groupedSource] "Die Forderungen sind je Organ zusammengefasst" a.grouped,
   b "micro" [microNotesSource] "Der Anhang darf bei der Kleinstgenossenschaft entfallen" a.microOmission]

/-! ### § 339: Offenlegung -/

structure Disclosure where
  name : String
  atTime : Moment
  balanceDate : BGB.Deadlines.Date
  transmittedOn : BGB.Deadlines.Date
  sender : Actor
  electronic : Evidence := .unknown
  german : Evidence := .unknown
  documentsComplete : Evidence := .unknown
  withoutDelay : Evidence := .unknown
  certificateRequired : Evidence := .unknown
  auditComplete : Evidence := .unknown
  certificateWithAccounts : Evidence := .unknown
  refused : Evidence := .unknown
  refusalNoted : Evidence := .unknown
  refusalSigned : Evidence := .unknown
  certificateLater : Evidence := .unknown
  amended : Evidence := .unknown
  amendedTransmitted : Evidence := .unknown
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Disclosure.scope (a : Disclosure) (source : String) : Guard := .all [
  .check "Die Offenlegung ist bezeichnet" (!a.name.isEmpty),
  .fact "Der ausgewiesene HGB-Stand gilt für den geprüften Zeitpunkt" a.pinnedVersionApplies [source]]

def Disclosure.transmitted (a : Disclosure) : Guard := .all [
  a.scope transmitSource,
  .check "Der Vorstand übermittelt" (a.sender == .board),
  .fact "Die Unterlagen sind elektronisch an die das Unternehmensregister führende Stelle übermittelt" a.electronic [transmitSource],
  .fact "Die Unterlagen sind in deutscher Sprache" a.german [transmitSource],
  .fact "Jahresabschluss, Lagebericht, Erklärungen und Bericht des Aufsichtsrats sind vollständig" a.documentsComplete [transmitSource],
  .fact "Die Übermittlung folgt unverzüglich nach der Generalversammlung" a.withoutDelay [transmitSource],
  .check "Die Übermittlung erfolgt vor Ablauf des zwölften Monats des folgenden Geschäftsjahrs"
    (withinMonths a.balanceDate a.transmittedOn 12)]

def Disclosure.certificate (a : Disclosure) : Guard := .all [
  a.scope certificateSource,
  .any [.deny (.fact "Ein Bestätigungsvermerk ist vorgeschrieben" a.certificateRequired [certificateSource]),
        .deny (.fact "Die Prüfung ist bei der Übermittlung abgeschlossen" a.auditComplete [certificateSource]),
        .all [.fact "Der Bestätigungsvermerk ist mit dem Jahresabschluss übermittelt" a.certificateWithAccounts [certificateSource],
              .any [.deny (.fact "Der Prüfungsverband hat die Bestätigung versagt" a.refused [certificateSource]),
                    .all [.fact "Die Versagung ist auf dem Jahresabschluss vermerkt" a.refusalNoted [certificateSource],
                          .fact "Der Vermerk ist vom Prüfungsverband unterschrieben" a.refusalSigned [certificateSource]]]]]]

def Disclosure.laterCertificate (a : Disclosure) : Guard := .all [
  a.scope laterCertificateSource,
  .any [.deny (.fact "Ein Bestätigungsvermerk ist vorgeschrieben" a.certificateRequired [laterCertificateSource]),
        .fact "Die Prüfung ist bei der Übermittlung abgeschlossen" a.auditComplete [laterCertificateSource],
        .fact "Der Vermerk wird unverzüglich nach Abschluss der Prüfung übermittelt" a.certificateLater [laterCertificateSource]]]

def Disclosure.amendment (a : Disclosure) : Guard := .all [
  a.scope amendedSource,
  .any [.deny (.fact "Jahresabschluss oder Lagebericht sind nach der Übermittlung geändert" a.amended [amendedSource]),
        .fact "Die geänderte Fassung ist übermittelt" a.amendedTransmitted [amendedSource]]]

def Disclosure.findings (a : Disclosure) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "transmitted" [transmitSource] "Die Unterlagen sind rechtzeitig an das Unternehmensregister übermittelt" a.transmitted,
   b "certificate" [certificateSource] "Der Bestätigungsvermerk ist mit dem Jahresabschluss übermittelt, eine Versagung vermerkt und unterschrieben" a.certificate,
   b "later" [laterCertificateSource] "Der Bestätigungsvermerk wird nach Abschluss der Prüfung unverzüglich nachgereicht" a.laterCertificate,
   b "amended" [amendedSource] "Eine geänderte Fassung ist ebenfalls übermittelt" a.amendment]

inductive Applicant where
  | auditAssociation | member | creditor | employee | other
  deriving BEq, DecidableEq, Repr

def Applicant.entitled : Applicant → Bool
  | .other => false
  | _ => true

inductive Target where
  | boardMember | cooperative | other
  deriving BEq, DecidableEq, Repr

structure Fine where
  name : String
  atTime : Moment
  breach : Evidence := .unknown
  target : Target
  applicant : Applicant
  applied : Evidence := .unknown
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Fine.admissible (a : Fine) (t : Target) (source : String) : Guard := .all [
  .check "Das Verfahren ist bezeichnet" (!a.name.isEmpty),
  .fact "Der ausgewiesene HGB-Stand gilt für den geprüften Zeitpunkt" a.pinnedVersionApplies [source],
  .fact "Eine Pflicht nach § 339 Absatz 1 ist nicht erfüllt" a.breach [source],
  .check "Das Verfahren richtet sich gegen den maßgeblichen Adressaten" (a.target == t),
  .check "Antragsberechtigt sind Prüfungsverband, Mitglied, Gläubiger und Arbeitnehmer" a.applicant.entitled,
  .fact "Der Antrag ist gestellt" a.applied [source]]

def Fine.findings (a : Fine) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "board" [fineBoardSource] "Das Ordnungsgeldverfahren kann gegen die Vorstandsmitglieder durchgeführt werden"
     (a.admissible .boardMember fineBoardSource),
   b "cooperative" [fineCooperativeSource] "Das Ordnungsgeldverfahren kann auch gegen die Genossenschaft durchgeführt werden"
     (a.admissible .cooperative fineCooperativeSource)]

namespace Examples

def evaluation : Moment := ⟨date("2026-12-10"), 0⟩

def draft : Draft :=
  { name := "Jahresabschluss 2025 der Beispielgenossenschaft eG", atTime := evaluation,
    balanceDate := date("2025-12-31"), preparedOn := date("2026-05-20"), preparer := .board,
    cooperative := .yes, notesAdded := .yes, managementReport := .yes, capitalMarket := .no, onlyDebt327a := .no, pinnedVersionApplies := .yes }

theorem preparation_deadline_is_five_months_or_four_for_capital_market :
    draft.duty.established ∧ draft.fiveMonths.established ∧ draft.fourMonths.established false ∧
    ({ draft with preparedOn := date("2026-05-31") } : Draft).fiveMonths.established ∧
    ({ draft with preparedOn := date("2026-06-01") } : Draft).fiveMonths.established false ∧
    ({ draft with capitalMarket := .yes, preparedOn := date("2026-04-15") } : Draft).fourMonths.established ∧
    ({ draft with capitalMarket := .yes, preparedOn := date("2026-04-15") } : Draft).fiveMonths.established false ∧
    ({ draft with capitalMarket := .yes, onlyDebt327a := .yes } : Draft).fiveMonths.established ∧
    ({ draft with capitalMarket := .yes } : Draft).fourMonths.established false ∧
    ({ draft with preparer := .other } : Draft).duty.established false ∧
    !({ draft with capitalMarket := .unknown, onlyDebt327a := .unknown } : Draft).fiveMonths.established := by
  decide +kernel

def application : Application :=
  { name := "§ 285 Nummer 16", atTime := evaluation, provision := { paragraph := 285, nummer := 16 },
    relief := .section337Abs4, micro := .yes, sectionDiffers := .no, pinnedVersionApplies := .yes }

theorem named_provisions_apply_except_277_3_sentence_1_and_285_17 :
    (application.applies section265Source application.provision.nr2).established ∧
    (({ application with provision := { paragraph := 277, absatz := "3", satz := 2 } } : Application).applies
      section265Source (Provision.nr2 { paragraph := 277, absatz := "3", satz := 2 })).established ∧
    !(Provision.nr2 { paragraph := 277, absatz := "3", satz := 1 }) ∧
    !(Provision.nr2 { paragraph := 285, nummer := 17 }) ∧
    !(Provision.nr2 { paragraph := 264 }) ∧ !(Provision.nr2 { paragraph := 290 }) ∧
    Provision.nr2 { paragraph := 289, letter := "e" } ∧ !(Provision.nr2 { paragraph := 289, letter := "f" }) ∧
    Provision.nr1 { paragraph := 264, absatz := "1", satz := 4, halbsatz := 1 } ∧
    !(Provision.nr1 { paragraph := 264, absatz := "1", satz := 4, halbsatz := 2 }) ∧
    Provision.nr1 { paragraph := 264, absatz := "1a" } ∧ !(Provision.nr1 { paragraph := 264, absatz := "3" }) ∧
    Provision.nr3 { paragraph := 289, letter := "f", absatz := "4" } ∧
    Provision.disclosure { paragraph := 325, absatz := "2a" } ∧ !(Provision.disclosure { paragraph := 325, absatz := "1" }) ∧
    Provision.disclosure { paragraph := 329 } ∧ !(Provision.disclosure { paragraph := 330 }) ∧
    application.relieved.established ∧
    ({ application with relief := .other } : Application).relieved.established false ∧
    ({ application with micro := .no } : Application).relieved.established false ∧
    (({ application with sectionDiffers := .yes } : Application).applies section265Source true).established false := by
  decide +kernel

def balance : Balance :=
  { name := "Bilanz zum 31.12.2025", atTime := evaluation, creditsShown := .yes, subscribedCapitalShown := .no,
    leavingShown := .yes, arrears := .inCredits, arrearsAssetItem := .yes, arrearsAtNominal := .yes,
    statuteMinimum := .yes, minimumShown := .yes, resultReserves := .yes, profitReservesShown := .no,
    legalReserve := .yes, otherReserves := .yes, reserve73 := .yes, reserve73Noted := .yes,
    carriedIn := .balanceSheet, added := .notes, withdrawn := .notes, micro := .no, usesRelief := .no,
    pinnedVersionApplies := .yes }

theorem balance_shows_credits_result_reserves_and_arrears_correctly :
    balance.credits.established ∧ balance.arrearsAsset.established ∧ balance.nominal.established ∧
    balance.otherReserveItem.established ∧ (balance.placed .notes withdrawnSource).established ∧
    ({ balance with subscribedCapitalShown := .yes } : Balance).credits.established false ∧
    ({ balance with arrearsAssetItem := .no } : Balance).arrearsAsset.established false ∧
    ({ balance with arrears := .notInCredits, arrearsNoted := .no } : Balance).arrearsNote.established false ∧
    ({ balance with arrears := .notInCredits, arrearsNoted := .yes } : Balance).arrearsNote.established ∧
    ({ balance with arrearsAtNominal := .no } : Balance).nominal.established false ∧
    ({ balance with minimumShown := .no } : Balance).minimum.established false ∧
    ({ balance with reserve73Noted := .no } : Balance).otherReserveItem.established false ∧
    ({ balance with profitReservesShown := .yes } : Balance).reserves.established false ∧
    (balance.placed .nowhere addedSource).established false ∧
    ({ balance with usesRelief := .yes, micro := .yes, davonShown := .yes } : Balance).microEquity.established ∧
    ({ balance with usesRelief := .yes, micro := .no, davonShown := .yes } : Balance).microEquity.established false ∧
    !({ balance with arrearsAtNominal := .unknown } : Balance).nominal.established := by
  decide +kernel

def notes : Notes :=
  { name := "Anhang 2025", atTime := evaluation, memberCounts := .yes, creditChanges := .yes, liabilitySum := .yes,
    associationNamed := .yes, organMembersNamed := .yes, hasSupervisoryChair := .yes, chairMarked := .yes,
    onlyReceivables := .yes, groupedPerOrgan := .yes, micro := .no, notesOmitted := .no, pinnedVersionApplies := .yes }

theorem notes_state_members_organs_and_receivables_and_micro_cooperatives_may_omit_them :
    notes.members.established ∧ notes.credits.established ∧ notes.organs.established ∧ notes.grouped.established ∧
    notes.microOmission.established ∧
    ({ notes with chairMarked := .no } : Notes).organs.established false ∧
    ({ notes with hasSupervisoryChair := .no, chairMarked := .no } : Notes).organs.established ∧
    ({ notes with onlyReceivables := .no } : Notes).receivables.established false ∧
    ({ notes with liabilitySum := .no } : Notes).credits.established false ∧
    ({ notes with notesOmitted := .yes, micro := .yes, statedUnderBalanceSheet := .yes } : Notes).microOmission.established ∧
    ({ notes with notesOmitted := .yes, micro := .no, statedUnderBalanceSheet := .yes } : Notes).microOmission.established false ∧
    ({ notes with notesOmitted := .yes, micro := .yes, statedUnderBalanceSheet := .no } : Notes).microOmission.established false := by
  decide +kernel

def disclosure : Disclosure :=
  { name := "Offenlegung 2025", atTime := evaluation, balanceDate := date("2025-12-31"),
    transmittedOn := date("2026-11-30"), sender := .board, electronic := .yes, german := .yes,
    documentsComplete := .yes, withoutDelay := .yes, certificateRequired := .yes, auditComplete := .yes,
    certificateWithAccounts := .yes, refused := .no, amended := .no, pinnedVersionApplies := .yes }

def fine : Fine :=
  { name := "Ordnungsgeldverfahren", atTime := evaluation, breach := .yes, target := .boardMember,
    applicant := .auditAssociation, applied := .yes, pinnedVersionApplies := .yes }

theorem disclosure_is_due_within_twelve_months_with_the_certificate_and_fines_need_an_application :
    disclosure.transmitted.established ∧ disclosure.certificate.established ∧ disclosure.laterCertificate.established ∧
    disclosure.amendment.established ∧
    ({ disclosure with transmittedOn := date("2026-12-31") } : Disclosure).transmitted.established ∧
    ({ disclosure with transmittedOn := date("2027-01-01") } : Disclosure).transmitted.established false ∧
    ({ disclosure with sender := .other } : Disclosure).transmitted.established false ∧
    ({ disclosure with refused := .yes, refusalNoted := .yes, refusalSigned := .no } : Disclosure).certificate.established false ∧
    ({ disclosure with refused := .yes, refusalNoted := .yes, refusalSigned := .yes } : Disclosure).certificate.established ∧
    ({ disclosure with auditComplete := .no, certificateLater := .yes } : Disclosure).laterCertificate.established ∧
    ({ disclosure with auditComplete := .no, certificateLater := .no } : Disclosure).laterCertificate.established false ∧
    ({ disclosure with amended := .yes, amendedTransmitted := .no } : Disclosure).amendment.established false ∧
    (fine.admissible .boardMember fineBoardSource).established ∧
    (fine.admissible .cooperative fineCooperativeSource).established false ∧
    (({ fine with target := .cooperative } : Fine).admissible .cooperative fineCooperativeSource).established ∧
    (({ fine with applicant := .other } : Fine).admissible .boardMember fineBoardSource).established false ∧
    (({ fine with applied := .no } : Fine).admissible .boardMember fineBoardSource).established false := by
  decide +kernel

private def draftCase (id description : String) (a : Draft) : PackageCase :=
  ⟨"hgb-cooperative-accounts-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Geprüft sind Pflicht und Frist der Aufstellung nach § 336 Absatz 1. Fristen sind in Monaten nach dem Beginn des folgenden Geschäftsjahrs gerechnet; Kapitalmarktorientierung wird als Beleg eingegeben."]⟩

private def applicationCase (id description : String) (a : Application) : PackageCase :=
  ⟨"hgb-cooperative-accounts-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Geprüft ist, ob die bezeichnete Vorschrift nach § 336 Absatz 2, § 339 Absatz 2 entsprechend anzuwenden ist und ob die Kleinstgenossenschaft die Erleichterung nutzen darf."]⟩

private def balanceCase (id description : String) (a : Balance) : PackageCase :=
  ⟨"hgb-cooperative-accounts-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Geprüft sind die Besonderheiten der Genossenschaftsbilanz nach § 337; Inhalt und Höhe der Posten werden als Belege eingegeben."]⟩

private def notesCase (id description : String) (a : Notes) : PackageCase :=
  ⟨"hgb-cooperative-accounts-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Geprüft sind die Pflichtangaben im Anhang nach § 338; deren Richtigkeit wird nicht geprüft."]⟩

private def disclosureCase (id description : String) (a : Disclosure) : PackageCase :=
  ⟨"hgb-cooperative-accounts-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Geprüft sind Übermittlung und Frist nach § 339 Absatz 1. Der Tag der Generalversammlung wird nicht geprüft; die Unverzüglichkeit ist ein Beleg."]⟩

private def fineCase (id description : String) (a : Fine) : PackageCase :=
  ⟨"hgb-cooperative-accounts-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Geprüft ist nur die Zulässigkeit des Ordnungsgeldverfahrens nach § 339 Absatz 3; Höhe und Verfahren nach §§ 335, 335a werden nicht modelliert."]⟩

def cases : List PackageCase := [
  draftCase "draft-in-time" "Der Vorstand stellt den Abschluss mit Anhang und Lagebericht im Mai auf." draft,
  draftCase "draft-too-late" "Die Aufstellung erfolgt erst im Juni."
    { draft with preparedOn := date("2026-06-15") },
  draftCase "draft-capital-market-in-time" "Eine kapitalmarktorientierte Genossenschaft stellt im April auf."
    { draft with capitalMarket := .yes, preparedOn := date("2026-04-15") },
  draftCase "draft-capital-market-late" "Die kapitalmarktorientierte Genossenschaft stellt erst im Mai auf."
    { draft with capitalMarket := .yes },
  draftCase "draft-debt-only" "Die kapitalmarktorientierte Genossenschaft begibt nur Schuldtitel nach § 327a; es bleibt bei fünf Monaten."
    { draft with capitalMarket := .yes, onlyDebt327a := .yes },
  applicationCase "application-285-16" "§ 285 Nummer 16 ist entsprechend anzuwenden." application,
  applicationCase "application-285-17-excluded" "§ 285 Nummer 17 ist ausgenommen."
    { application with provision := { paragraph := 285, nummer := 17 } },
  applicationCase "application-277-3-sentence-1" "§ 277 Absatz 3 Satz 1 ist ausgenommen; die Kleinstgenossenschaft nutzt eine fremde Erleichterung."
    { application with provision := { paragraph := 277, absatz := "3", satz := 1 }, relief := .other },
  applicationCase "application-264-1a" "§ 264 Absatz 1a ist entsprechend anzuwenden."
    { application with provision := { paragraph := 264, absatz := "1a" } },
  applicationCase "application-289f-4" "§ 289f Absatz 4 ist nach Maßgabe des Genossenschaftsgesetzes anzuwenden."
    { application with provision := { paragraph := 289, letter := "f", absatz := "4" } },
  applicationCase "application-325-2a" "§ 325 Absatz 2a gilt über § 339 Absatz 2 entsprechend."
    { application with provision := { paragraph := 325, absatz := "2a" } },
  balanceCase "balance-arrears-in-credits" "Rückstände sind im Geschäftsguthaben ausgewiesen und aktivisch gegengebucht." balance,
  balanceCase "balance-arrears-outside-credits" "Rückstände sind nicht im Geschäftsguthaben ausgewiesen, aber vermerkt."
    { balance with arrears := .notInCredits, arrearsNoted := .yes, arrearsAssetItem := .unknown },
  balanceCase "balance-subscribed-capital" "Die Bilanz weist gezeichnetes Kapital, kein Mindestkapital und keinen § 73-Vermerk aus."
    { balance with subscribedCapitalShown := .yes, minimumShown := .no, reserve73Noted := .no, added := .nowhere },
  notesCase "notes-complete" "Der Anhang enthält alle Pflichtangaben." notes,
  notesCase "notes-micro-omitted" "Die Kleinstgenossenschaft verzichtet auf den Anhang und gibt alles unter der Bilanz an."
    { notes with micro := .yes, notesOmitted := .yes, statedUnderBalanceSheet := .yes },
  notesCase "notes-incomplete" "Der Vorsitzende des Aufsichtsrats ist nicht bezeichnet; Bezüge werden angegeben."
    { notes with chairMarked := .no, onlyReceivables := .no },
  disclosureCase "disclosure-in-time" "Der Vorstand übermittelt im November mit Bestätigungsvermerk." disclosure,
  disclosureCase "disclosure-late" "Die Übermittlung erfolgt im Januar 2027."
    { disclosure with transmittedOn := date("2027-01-10") },
  disclosureCase "disclosure-refusal-unsigned" "Der Prüfungsverband hat versagt; der Vermerk ist nicht unterschrieben."
    { disclosure with refused := .yes, refusalNoted := .yes, refusalSigned := .no },
  disclosureCase "disclosure-audit-open" "Die Prüfung ist offen; der Vermerk wird nachgereicht."
    { disclosure with auditComplete := .no, certificateLater := .yes },
  fineCase "fine-board" "Der Prüfungsverband beantragt Ordnungsgeld gegen den Vorstand." fine,
  fineCase "fine-cooperative" "Ein Gläubiger beantragt das Verfahren gegen die Genossenschaft selbst."
    { fine with target := .cooperative, applicant := .creditor },
  fineCase "fine-cooperative-no-application" "Gegen die Genossenschaft läuft ein Verfahren ohne Antrag."
    { fine with target := .cooperative, applied := .no },
  fineCase "fine-other-applicant" "Ein Dritter ohne Antragsrecht beantragt das Verfahren."
    { fine with applicant := .other }
]

end Examples

def package : Package := ⟨"cooperative-accounts", "Rechnungslegung der Genossenschaften nach §§ 336–339 HGB", Examples.cases⟩

end GermanLegalLean.HGB.CooperativeAccounts
