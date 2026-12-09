import Std

namespace GermanLegalLean.BGB.Inventory

inductive RecordKind where
  | document | contents | book | heading | paragraph | range
  deriving BEq, Repr

inductive Coverage where
  | structure | source | interface | dependency | mvp
  deriving BEq, Repr

inductive SourceStatus where
  | structure | text | repealed | notice
  deriving BEq, Repr

structure Header where
  sourceId : String
  builddate : String
  xmlSha256 : String
  count : Nat
  deriving Repr

structure Record where
  ordinal : Nat
  xmlId : String
  kind : RecordKind
  book : Nat
  label : String
  paragraphKey : String
  divisionCode : String
  title : String
  text : String
  footnotes : String
  coverage : Coverage
  sourceStatus : SourceStatus
  deriving Repr

/-- Geprüfte Struktur eines TSV-Inventars. XML-Abgleich und zeitliche
    Anwendbarkeit sind eigene Prüfaufgaben. -/
structure CheckedInventory where
  private mk ::
  header : Header
  records : Array Record

private def allDigits (s : String) : Bool :=
  !s.isEmpty && s.toList.all Char.isDigit

private def hexDigit (c : Char) : Bool :=
  c.isDigit || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

private def parseHeader (expected : String) (line : String) : Except String Header := do
  match line.splitOn "\t" with
  | ["gll-bgb-v1", sourceId, builddate, sha, countText] =>
    if expected.isEmpty || sourceId != expected then
      throw "Abweichende Quellen-ID im Inventarkopf"
    if builddate.length != 14 || !allDigits builddate then
      throw "Ungültiger XML-Erstellungsstand im Inventarkopf"
    if sha.length != 64 || !sha.toList.all hexDigit then
      throw "Ungültige SHA-256-Angabe im Inventarkopf"
    let some count := countText.toNat? | throw "Ungültige Datensatzanzahl im Inventarkopf"
    return ⟨sourceId, builddate, sha, count⟩
  | _ => throw "Ungültiger Inventarkopf"

private def parseKind : String → Option RecordKind
  | "document" => some .document
  | "contents" => some .contents
  | "book" => some .book
  | "heading" => some .heading
  | "paragraph" => some .paragraph
  | "range" => some .range
  | _ => none

private def parseCoverage : String → Option Coverage
  | "structure" => some .structure
  | "source" => some .source
  | "interface" => some .interface
  | "dependency" => some .dependency
  | "mvp" => some .mvp
  | _ => none

private def parseStatus : String → Option SourceStatus
  | "structure" => some .structure
  | "text" => some .text
  | "repealed" => some .repealed
  | "notice" => some .notice
  | _ => none

private def rowError (expected : Nat) (message : String) : String :=
  s!"Datensatz {expected} · {message}"

private def parseRecord (expected : Nat) (line : String) : Except String Record := do
  match line.splitOn "\t" with
  | [ordinal, xmlId, rawKind, rawBook, label, key, division, title, text, notes, rawCoverage,
      rawStatus] =>
    if ordinal.toNat? != some expected then
      throw (rowError expected "Falscher Datensatzindex")
    if xmlId.isEmpty || xmlId.toList.any Char.isWhitespace then
      throw (rowError expected "Ungültige XML-ID")
    let some kind := parseKind rawKind | throw (rowError expected "Unbekannte Datensatzart")
    let some book := rawBook.toNat? | throw (rowError expected "Ungültige Buchnummer")
    let some coverage := parseCoverage rawCoverage | throw (rowError expected "Unbekannte Abdeckung")
    let some status := parseStatus rawStatus | throw (rowError expected "Unbekannter Quellenstatus")
    return ⟨expected, xmlId, kind, book, label, key, division, title, text, notes, coverage, status⟩
  | _ => throw (rowError expected "Erwartet werden zwölf durch Tabs getrennte Felder")

private def validParagraphKey (key : String) : Bool :=
  let (digits, suffix) := key.toList.span Char.isDigit
  match digits with
  | [] | '0' :: _ => false
  | _ => suffix.all fun c => 'a' ≤ c && c ≤ 'z'

private def consistentClass (row : Record) : Bool :=
  let structural := row.coverage == .structure && row.sourceStatus == .structure
  let fullyRepealed := row.title == "(weggefallen)" || row.text == "(weggefallen)"
  match row.kind with
  | .document | .contents => structural && row.paragraphKey.isEmpty && row.divisionCode.isEmpty
  | .book | .heading => structural && row.paragraphKey.isEmpty && allDigits row.divisionCode
  | .paragraph =>
    row.divisionCode.isEmpty && validParagraphKey row.paragraphKey &&
    row.label == "§ " ++ row.paragraphKey &&
    match row.sourceStatus with
    | .structure => false
    | .text => row.coverage != .structure && !fullyRepealed && !row.text.isEmpty
    | .repealed => row.coverage == .source && fullyRepealed
    | .notice =>
      row.coverage == .source && !fullyRepealed && !row.title.isEmpty && row.text.isEmpty
  | .range =>
    !row.label.isEmpty && row.paragraphKey.isEmpty && row.divisionCode.isEmpty &&
    row.coverage == .source && row.sourceStatus == .repealed && fullyRepealed

private def bookDivisionCode (book : Nat) : String := s!"0{book}0"

private def nextBook (row : Record) (current : Nat) : Except String Nat := do
  let failOrder := rowError row.ordinal "Ungültige Reihenfolge von Vorspann und Büchern"
  match row.kind with
  | .document =>
    if row.ordinal == 1 && row.book == 0 then return current else throw failOrder
  | .contents =>
    if row.ordinal == 2 && row.book == 0 then return current else throw failOrder
  | .book =>
    if row.ordinal ≥ 3 && current < 5 && row.book == current + 1 &&
      row.label == s!"Buch {row.book}" && row.divisionCode == bookDivisionCode row.book then
      return row.book
    else
      throw failOrder
  | .heading =>
    if current > 0 && row.book == current && row.divisionCode.startsWith (bookDivisionCode current) &&
      row.divisionCode.length > 3 && row.divisionCode.length % 3 == 0 then
      return current
    else
      throw failOrder
  | .paragraph | .range =>
    if current > 0 && row.book == current then return current else throw failOrder

def checkText (expectedSourceId : String) (data : String) : Except String CheckedInventory := do
  if data.contains '\r' then
    throw "Inventar muss LF-Zeilentrenner verwenden"
  let headerLine :: recordLines := data.splitOn "\n" | throw "Inventarkopf fehlt"
  let header ← parseHeader expectedSourceId headerLine
  let recordLines := if recordLines.getLast? == some "" then recordLines.dropLast else recordLines
  if recordLines.length != header.count then
    throw "Datensatzanzahl stimmt nicht mit dem Inventarkopf überein"
  let mut records : Array Record := #[]
  let mut xmlIds : Std.HashSet String := {}
  let mut paragraphKeys : Std.HashSet String := {}
  let mut divisionCodes : Std.HashSet String := {}
  let mut book := 0
  for line in recordLines do
    let row ← parseRecord (records.size + 1) line
    if !consistentClass row then
      throw (rowError row.ordinal "Datensatzart, Schlüssel oder Quellenstatus passen nicht zusammen")
    book ← nextBook row book
    if xmlIds.contains row.xmlId then
      throw (rowError row.ordinal "Doppelte XML-ID")
    xmlIds := xmlIds.insert row.xmlId
    if row.kind == .paragraph then
      if paragraphKeys.contains row.paragraphKey then
        throw (rowError row.ordinal "Doppelter Paragraphenschlüssel")
      paragraphKeys := paragraphKeys.insert row.paragraphKey
    if row.kind == .book || row.kind == .heading then
      if divisionCodes.contains row.divisionCode then
        throw (rowError row.ordinal "Doppelte Gliederungskennung")
      if row.kind == .heading then
        let parent := String.mk (row.divisionCode.toList.take (row.divisionCode.length - 3))
        if !divisionCodes.contains parent then
          throw (rowError row.ordinal "Übergeordnete Gliederung fehlt")
      divisionCodes := divisionCodes.insert row.divisionCode
    records := records.push row
  if book != 5 then
    throw "Inventar umfasst den Vorspann und fünf Bücher nur unvollständig"
  return ⟨header, records⟩

def numberingInputs (inv : CheckedInventory) : Array String × Array String :=
  inv.records.foldl (init := (#[], #[])) fun (keys, ranges) row =>
    match row.kind with
    | .paragraph => (keys.push row.paragraphKey, ranges)
    | .range => (keys, ranges.push row.label)
    | _ => (keys, ranges)

private def bookSummary (inv : CheckedInventory) (book : Nat) : String :=
  let rows := inv.records.filter (·.book == book)
  let count (p : Record → Bool) := rows.countP p
  let counts := [
    book, rows.size, count (·.kind == .paragraph), count (·.kind == .range),
    count (fun row => !row.footnotes.isEmpty), count (·.coverage == .mvp),
    count (·.coverage == .dependency), count (·.coverage == .interface),
    count (·.coverage == .source), count (·.sourceStatus == .repealed),
    count (·.sourceStatus == .notice)]
  String.intercalate "\t" (counts.map toString)

def summaryTsv (inv : CheckedInventory) : String :=
  let header := inv.header
  let head := String.intercalate "\t"
    ["gll-bgb-checked-v1", header.sourceId, header.builddate, header.xmlSha256,
     toString inv.records.size]
  String.intercalate "\n" (head :: (List.range 6).map (bookSummary inv))

private def fixture : String :=
  let checksum := String.mk (List.replicate 64 '0')
  String.intercalate "\n" [
    s!"gll-bgb-v1\tbeispiel\t20261202090500\t{checksum}\t14",
    "1\tdocument\tdocument\t0\t\t\t\tBürgerliches Gesetzbuch\t\tQuellenhinweis\tstructure\tstructure",
    "2\tcontents\tcontents\t0\tInhaltsübersicht\t\t\t\tBuch 1\t\tstructure\tstructure",
    "3\tbook1\tbook\t1\tBuch 1\t\t010\tAllgemeiner Teil\t\t\tstructure\tstructure",
    "4\tsection\theading\t1\tAbschnitt 3\t\t010030\tRechtsgeschäfte\t\t\tstructure\tstructure",
    "5\tcapacity\tparagraph\t1\t§ 104\t104\t\tGeschäftsunfähigkeit\tNormtext\tHinweis\tmvp\ttext",
    "6\tconsent\tparagraph\t1\t§ 182\t182\t\tZustimmung\tNormtext\t\tdependency\ttext",
    "7\taccess\tparagraph\t1\t§ 130\t130\t\tWirksamwerden\tAuch ein Teil kann (weggefallen) sein.\t\tinterface\ttext",
    "8\trepeals\trange\t1\t(XXXX) §§ 114 und 115\t\t\t(weggefallen)\t\t\tsource\trepealed",
    "9\tbook2\tbook\t2\tBuch 2\t\t020\tRecht der Schuldverhältnisse\t\t\tstructure\tstructure",
    "10\tredirect\tparagraph\t2\t§ 651\t651\t\t(jetzt § 650)\t\t\tsource\tnotice",
    "11\trepealed\tparagraph\t2\t§ 514\t514\t\t\t(weggefallen)\t\tsource\trepealed",
    "12\tbook3\tbook\t3\tBuch 3\t\t030\tSachenrecht\t\t\tstructure\tstructure",
    "13\tbook4\tbook\t4\tBuch 4\t\t040\tFamilienrecht\t\t\tstructure\tstructure",
    "14\tbook5\tbook\t5\tBuch 5\t\t050\tErbrecht\t\t\tstructure\tstructure"]

private def fixtureSummary : String :=
  let checksum := String.mk (List.replicate 64 '0')
  String.intercalate "\n" [
    s!"gll-bgb-checked-v1\tbeispiel\t20261202090500\t{checksum}\t14",
    "0\t2\t0\t0\t1\t0\t0\t0\t0\t0\t0",
    "1\t6\t3\t1\t1\t1\t1\t1\t1\t1\t0",
    "2\t3\t2\t0\t0\t0\t0\t0\t2\t1\t1",
    "3\t1\t0\t0\t0\t0\t0\t0\t0\t0\t0",
    "4\t1\t0\t0\t0\t0\t0\t0\t0\t0\t0",
    "5\t1\t0\t0\t0\t0\t0\t0\t0\t0\t0"]

private def checkSummary (data : String) : Except String String :=
  (checkText "beispiel" data).map summaryTsv

private def summaryMatches (data : String) (expected : Except String String) : Bool :=
  match checkSummary data, expected with
  | .ok value, .ok wanted | .error value, .error wanted => value == wanted
  | _, _ => false

#guard summaryMatches fixture (.ok fixtureSummary)
#guard summaryMatches (fixture.replace "10\tredirect\t" "10\tcapacity\t")
  (.error "Datensatz 10 · Doppelte XML-ID")
#guard summaryMatches (fixture.replace "§ 651\t651" "§ 104\t104")
  (.error "Datensatz 10 · Doppelter Paragraphenschlüssel")
#guard summaryMatches (fixture.replace "\t010030\t" "\t020030\t")
  (.error "Datensatz 4 · Ungültige Reihenfolge von Vorspann und Büchern")
#guard summaryMatches (fixture.replace "\t(weggefallen)\t\tsource\trepealed"
  "\t(weggefallen)\t\tsource\ttext")
  (.error "Datensatz 11 · Datensatzart, Schlüssel oder Quellenstatus passen nicht zusammen")

theorem fullRepealNotClassedAsText (row : Record) (kind : row.kind = .paragraph)
    (status : row.sourceStatus = .text) (marker : row.text = "(weggefallen)") :
    consistentClass row = false := by
  simp [consistentClass, kind, status, marker]

theorem headingPreservesBook (row : Record) (current next : Nat) (kind : row.kind = .heading)
    (admitted : nextBook row current = .ok next) : next = current ∧ row.book = current := by
  simp only [nextBook, kind] at admitted
  split at admitted
  · rename_i agrees
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at agrees
    exact ⟨(Except.ok.inj admitted).symm, agrees.1.1.1.2⟩
  · contradiction

end GermanLegalLean.BGB.Inventory
