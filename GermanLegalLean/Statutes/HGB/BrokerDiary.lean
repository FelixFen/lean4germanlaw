import GermanLegalLean.Statutes.HGB.BrokerClosingNote

namespace GermanLegalLean.HGB.BrokerDiary

open BGB.AvoidanceGrounds (Moment)
open BGB.Deadlines (Date)

abbrev dutySource := "hgb.100.1.1.keep-broker-diary"
abbrev dailySource := "hgb.100.1.1.record-every-concluded-transaction-daily"
abbrev orderSource := "hgb.100.1.2.enter-transactions-in-chronological-order"
abbrev contentSource := "hgb.100.1.2.record-closing-note-particulars"
abbrev signatureSource := "hgb.100.1.3.sign-daily-handwritten-or-qualified-electronically"
abbrev booksSource := "hgb.100.2.1.apply-bookkeeping-and-retention-rules"

def endOfDay (d : Date) : Moment := ⟨d,86399⟩

def sameMoment (a b : Moment) : Bool := a.day == b.day && a.second == b.second

def dutyFor (s : BrokerStatus.Review) : Guard :=
  .all [s.hasBrokerStatus,.deny s.retailGoods,.deny s.insuranceOrSavings]

structure ClosedDeal where
  id : String
  status : BrokerStatus.Review
  closedAt : Moment
  contents : BrokerClosingNote.Deal
  deriving Repr

structure Entry where
  transactionId : String
  broker : String
  firstParty : String
  secondParty : String
  closedAt : Moment
  enteredAt : Moment
  terms : List (String × String)
  deriving Repr

def Entry.matchesDeal (e : Entry) (d : ClosedDeal) : Bool :=
  !d.id.isEmpty && e.transactionId == d.id && e.broker == d.status.assessment.subject &&
    sameMoment e.closedAt d.closedAt

def Entry.containsParticulars (e : Entry) (d : ClosedDeal) : Bool :=
  let expected := [("Gegenstand",d.contents.subject),("Bedingungen",d.contents.terms)] ++
    match d.contents.sale with
    | none => []
    | some s => [("Gattung",s.kind),("Menge",s.quantity),("Preis",s.price),("Lieferzeit",s.deliveryTime)]
  e.matchesDeal d && d.contents.complete && e.firstParty == d.contents.left && e.secondParty == d.contents.right &&
    expected.all (fun kv => e.terms.filter (fun item => item.1 == kv.1) == [kv])

def Entry.identical (a b : Entry) : Bool :=
  a.transactionId == b.transactionId && a.broker == b.broker && a.firstParty == b.firstParty &&
    a.secondParty == b.secondParty && sameMoment a.closedAt b.closedAt && sameMoment a.enteredAt b.enteredAt &&
    a.terms == b.terms

inductive SignatureKind where
  | handwritten (authentic : Evidence)
  | electronic (addedName : String) (qualifiedSignature : Evidence)
  | other
  deriving Repr

structure Signature where
  broker : String
  signedAt : Moment
  signedEntries : List Entry
  form : SignatureKind
  deriving Repr

def Signature.covers (s : Signature) (broker : String) (entry : Entry) (ledger : List Entry) : Guard := .all [
  .check "Die Tagessignatur des Maklers erfasst diese Eintragung nach deren Vornahme"
    (s.broker == broker && s.signedAt.day == entry.enteredAt.day &&
      s.signedEntries.any (fun e => e.identical entry) &&
      s.signedEntries.all (fun e => e.broker == broker && e.enteredAt.day == s.signedAt.day &&
        e.enteredAt.noLaterThan s.signedAt && ledger.any (fun item => item.identical e))),
  match s.form with
  | .handwritten authentic => .fact "Namensunterschrift des Maklers ist echt" authentic [signatureSource]
  | .electronic name qualified => .all [
    .check "Der Makler hat dem elektronischen Dokument seinen Namen hinzugefügt" (name == broker),
    .fact "Das Tagesdokument trägt die qualifizierte elektronische Signatur des Maklers" qualified [signatureSource]]
  | .other => .bottom]

inductive Storage where
  | paperOriginal | printout | digitalCopy
  deriving BEq, Repr

structure Bookkeeping where
  livingLanguage : Evidence
  symbolsUnambiguous : Evidence
  completeAccurateTimelyOrdered : Evidence
  originalAndChangesTraceable : Evidence
  organised : Evidence
  digitalBook : Bool
  looseFiling : Bool
  storage : Storage
  compliantProcedure : Evidence
  faithfulReproduction : Evidence
  digitalDataReadableDuringKeeping : Evidence
  availableAndReadable : Evidence
  stillRetained : Evidence
  deriving Repr

structure Review where
  status : BrokerStatus.Review
  through : Date
  diaryKept : Evidence
  inventoryComplete : Evidence
  deals : List ClosedDeal
  entries : List Entry
  signatures : List Signature
  bookkeeping : Bookkeeping
  deriving Repr

def Review.mustKeepDiary (r : Review) : Guard :=
  let assigned := r.deals.filter (fun d => d.status.assessment.subject == r.status.assessment.subject &&
    d.closedAt.noLaterThan r.status.assessment.asOf)
  .all [r.status.assessment.scope dutySource,
    .any [dutyFor r.status, .any (assigned.map (fun d => dutyFor d.status)),
      if r.inventoryComplete == .yes then .bottom else
        .fact "Weitere eintragungspflichtige Abschlüsse sind bei unvollständigem Bestand offen" .unknown [dutySource]]]

def Review.omitsRequiredDiary (r : Review) : Guard := .all [
  r.mustKeepDiary,
  .deny (.fact "Der Makler führt ein Tagebuch" r.diaryKept [dutySource])]

def Review.auditScope (r : Review) : Guard := .all [
  r.mustKeepDiary,
  .check "Der zu prüfende Tagesabschluss liegt spätestens am Stichtag"
    ((endOfDay r.through).noLaterThan r.status.assessment.asOf),
  .fact "Der Makler führt ein Tagebuch" r.diaryKept [dutySource]]

def Review.inventoryKnown (r : Review) (source : String) : Guard :=
  .fact "Der relevante Bestand ist lückenlos belegt"
    (if r.inventoryComplete == .yes then .yes else .unknown) [source]

def Review.recordFound (r : Review) (test : Guard) (source : String) : Guard :=
  .any [test, .deny (r.inventoryKnown source)]

def Review.inPeriod (r : Review) : List Entry :=
  r.entries.filter (fun e => e.enteredAt.noLaterThan (endOfDay r.through))

def Review.forRequiredDeals (r : Review) (test : ClosedDeal → Guard) : Guard :=
  .all ((r.deals.filter (fun d => d.status.assessment.subject == r.status.assessment.subject &&
    d.closedAt.noLaterThan (endOfDay r.through))).map (fun d => .any [.deny (dutyFor d.status),test d]))

def Review.everyDealOnTime (r : Review) : Guard := .all [
  r.inventoryKnown dailySource,
  r.forRequiredDeals (fun d => r.recordFound
    (.check "Das abgeschlossene Geschäft steht spätestens am Abschlusstag im Tagebuch"
      (r.inPeriod.any (fun e => e.matchesDeal d && e.enteredAt.day == d.closedAt.day && d.closedAt.noLaterThan e.enteredAt)))
    dailySource)]

def Review.chronological (r : Review) : Guard :=
  let entries := r.inPeriod
  .all [r.inventoryKnown orderSource,
    .check "Die Einträge des geprüften Maklers stehen im Tagebuch in der Reihenfolge der Geschäftsabschlüsse"
    (entries.all (fun e => e.broker == r.status.assessment.subject) &&
      (entries.zip (entries.drop 1)).all (fun (a,b) => a.closedAt.noLaterThan b.closedAt))]

def Review.allParticulars (r : Review) : Guard := .all [
  r.inventoryKnown contentSource,
  r.forRequiredDeals (fun d =>
    let records := r.inPeriod.filter (fun e => e.broker == d.status.assessment.subject && e.transactionId == d.id)
    .all [r.recordFound (.check "Eine Eintragung des Geschäfts ist belegt" (!records.isEmpty)) contentSource,
      .check "Jede belegte Eintragung enthält beide Parteien, Gegenstand, Bedingungen und die einschlägigen Verkaufsangaben"
        (records.all (fun e => e.containsParticulars d))])]

def Review.everyDaySigned (r : Review) : Guard :=
  let entries := r.inPeriod
  .all [r.inventoryKnown signatureSource,
    .all (entries.map (fun e => r.recordFound
      (.any (r.signatures.map (fun s => s.covers r.status.assessment.subject e entries))) signatureSource))]

def Review.defectiveDiary (r : Review) : Guard := .all [
  r.auditScope,
  .deny (.all [r.everyDealOnTime,r.chronological,r.allParticulars,r.everyDaySigned])]

def Review.lastEntry? (r : Review) : Option Moment :=
  let entered := (r.entries.filter (fun e => e.broker == r.status.assessment.subject &&
    e.enteredAt.noLaterThan r.status.assessment.asOf)).map Entry.enteredAt
  entered.foldl (init := none) (fun found moment =>
    some (match found with | none => moment | some old => if moment.noLaterThan old then old else moment))

/-- Letzte Sekunde des zehnten Kalenderjahres nach dem Jahr der letzten Eintragung. -/
def Review.retentionEnd? (r : Review) : Option Moment := r.lastEntry?.map (fun last =>
  endOfDay ((Std.Time.PlainDate.ofYearMonthDayClip last.day.year 12 31).addMonthsClip (Std.Time.Month.Offset.ofNat 120)))

/-- Erhaltung des vorhandenen Buchs auch zwischen der letzten Eintragung und dem Jahresende. -/
def Review.mustPreserveAt (r : Review) (t : Moment) : Guard := .all [
  r.mustKeepDiary,
  r.inventoryKnown booksSource,
  match r.lastEntry?, r.retentionEnd? with
  | some last, some finalMoment =>
    .check "Zeitpunkt liegt zwischen letzter Eintragung und Ablauf der zehnjährigen Frist"
      (last.noLaterThan t && t.noLaterThan finalMoment)
  | _, _ => .fact "Die letzte Eintragung für den Beginn der Aufbewahrungsfrist ist ungeklärt" .unknown [booksSource]]

/-- Formeller Fristlauf nach dem Schluss des Kalenderjahrs der letzten Eintragung (§ 257 Abs. 5). -/
def Review.retentionRunsAt (r : Review) (t : Moment) : Guard := .all [
  r.mustPreserveAt t,
  match r.lastEntry? with
  | some last =>
    let yearEnd := endOfDay (Std.Time.PlainDate.ofYearMonthDayClip last.day.year 12 31)
    .check "Das Kalenderjahr der letzten Eintragung ist abgelaufen" (!t.noLaterThan yearEnd)
  | none => .fact "Das Kalenderjahr der letzten Eintragung steht nicht fest" .unknown [booksSource]]

def Review.bookkeepingMet (r : Review) : Guard :=
  let b := r.bookkeeping
  .all [r.mustKeepDiary,
    .fact "Der Makler führt ein Tagebuch" r.diaryKept [dutySource,booksSource],
    .fact "Tagebuch wird in einer lebenden Sprache geführt" b.livingLanguage [booksSource],
    .fact "Verwendete Zeichen, Ziffern und Abkürzungen sind eindeutig" b.symbolsUnambiguous [booksSource],
    .fact "Eintragungen sind vollständig, richtig, zeitgerecht und geordnet" b.completeAccurateTimelyOrdered [booksSource],
    .fact "Ursprünglicher Inhalt und nachträgliche Änderungen bleiben erkennbar" b.originalAndChangesTraceable [booksSource],
    .fact "Das Tagebuch ist geordnet geführt und aufbewahrt" b.organised [booksSource],
    if b.digitalBook || b.looseFiling || b.storage == .digitalCopy then
      .fact "Das Verfahren entspricht den Grundsätzen ordnungsmäßiger Buchführung" b.compliantProcedure [booksSource]
    else .top,
    .check "Einen Ausdruck anstelle des Datenträgers erlaubt § 257 Abs. 3 bei elektronisch hergestellten Unterlagen"
      (b.storage != .printout || b.digitalBook),
    if b.storage == .digitalCopy || b.storage == .printout then
      .fact "Die lesbare Wiedergabe stimmt inhaltlich mit dem Tagebuch überein" b.faithfulReproduction [booksSource]
    else .top,
    if b.digitalBook then
      .fact "Bei der Führung auf Datenträgern sind die Daten verfügbar und jederzeit binnen angemessener Frist lesbar"
        b.digitalDataReadableDuringKeeping [booksSource] else .top,
    if b.storage == .digitalCopy then
      .fact "Die auf Datenträgern aufbewahrte Wiedergabe bleibt verfügbar und jederzeit binnen angemessener Frist lesbar"
        b.availableAndReadable [booksSource] else .top,
    .any [.deny (r.mustPreserveAt r.status.assessment.asOf),
      .fact "Das Tagebuch wird während der gesetzlichen Aufbewahrungsfrist aufbewahrt" b.stillRetained [booksSource]]]

end GermanLegalLean.HGB.BrokerDiary
