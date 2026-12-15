import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.WEG.BegruendungBegriffe

open BGB (Branch Package PackageCase)

abbrev absatz1Source := "weg.1.1.wohnungseigentum-und-teileigentum-begruendung"
abbrev wohnungseigentumSource := "weg.1.2.wohnungseigentum-definition"
abbrev teileigentumSource := "weg.1.3.teileigentum-definition"
abbrev gemeinschaftlichesEigentumSource := "weg.1.5.gemeinschaftliches-eigentum"
abbrev artenSource := "weg.2.1.arten-der-begruendung"
abbrev vertraglicheEinraeumungSource := "weg.3.1.vertragliche-einraeumung"
abbrev abgeschlossenheitSource := "weg.3.3.abgeschlossenheit-und-aufteilungsplan"
abbrev einigungEintragungSource := "weg.4.1.einigung-und-eintragung"
abbrev keineBedingungSource := "weg.4.2.keine-bedingung-oder-zeitbestimmung"
abbrev gegenstandSource := "weg.5.1.gegenstand-des-sondereigentums"
abbrev nichtGegenstandSource := "weg.5.2.nicht-gegenstand-des-sondereigentums"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]

/-! ## §§ 1 bis 3 Begriffsbestimmungen und Begründung -/

/-- Ob eine Einheit eine Wohnung oder ein nicht zu Wohnzwecken dienender Raum ist. -/
inductive RaumArt where
  | wohnung
  | nichtWohnung
  | unbestimmt
  deriving Repr, BEq, DecidableEq

/-- Die Art der Begründung nach § 2. -/
inductive Begruendungsart where
  | vertraglicheEinraeumung
  | teilung
  | sonstige
  deriving Repr, BEq, DecidableEq

structure Einheit where
  bezeichnung : String
  raumArt : RaumArt
  begruendungsart : Begruendungsart
  miteigentuemerAnzahl : Nat := 0
  gebaeudeErridtetOderZuErridten : Bool := false
  istStellplatz : Bool := false
  sondereigentumAnRaum : Evidence := .unknown
  miteigentumsanteilVerbund : Evidence := .unknown
  vertragDerMiteigentuemer : Evidence := .unknown
  raumBestimmt : Evidence := .unknown
  deriving Repr

/-- § 1 Abs. 1: Wohnungseigentum an Wohnungen, Teileigentum an nicht zu Wohnzwecken dienenden Räumen. -/
def Einheit.begruendbarNachAbsatz1 (e : Einheit) : Guard := .all [
  .check "Die Einheit ist bezeichnet" !e.bezeichnung.isEmpty,
  .check "Die Einheit ist eine Wohnung oder ein nicht zu Wohnzwecken dienender Raum eines Gebäudes"
    (e.raumArt != .unbestimmt)]

/-- § 1 Abs. 2: Wohnungseigentum. -/
def Einheit.wohnungseigentumDefinition (e : Einheit) : Guard := .all [
  .check "Die Einheit ist eine Wohnung" (e.raumArt == .wohnung),
  fact wohnungseigentumSource "Sondereigentum an einer Wohnung" e.sondereigentumAnRaum,
  fact wohnungseigentumSource
    "In Verbindung mit dem Miteigentumsanteil an dem gemeinschaftlichen Eigentum, zu dem es gehört"
    e.miteigentumsanteilVerbund]

/-- § 1 Abs. 3: Teileigentum. -/
def Einheit.teileigentumDefinition (e : Einheit) : Guard := .all [
  .check "Die Einheit ist ein nicht zu Wohnzwecken dienender Raum eines Gebäudes"
    (e.raumArt == .nichtWohnung),
  fact teileigentumSource
    "Sondereigentum an nicht zu Wohnzwecken dienenden Räumen eines Gebäudes"
    e.sondereigentumAnRaum,
  fact teileigentumSource
    "In Verbindung mit dem Miteigentumsanteil an dem gemeinschaftlichen Eigentum, zu dem es gehört"
    e.miteigentumsanteilVerbund]

/-- § 2: Wohnungseigentum wird durch vertragliche Einräumung (§ 3) oder durch Teilung (§ 8) begründet. -/
def Einheit.artenDerBegruendung (e : Einheit) : Guard := .all [
  .check "Die Einheit ist eine Wohnung" (e.raumArt == .wohnung),
  .any [
    .check "Begründung durch die vertragliche Einräumung von Sondereigentum (§ 3)"
      (e.begruendungsart == .vertraglicheEinraeumung),
    .check "Begründung durch Teilung (§ 8)" (e.begruendungsart == .teilung)]]

/-- § 3 Abs. 1: vertragliche Einräumung von Sondereigentum; Stellplätze gelten als Räume. -/
def Einheit.vertraglicheEinraeumung (e : Einheit) : Guard := .all [
  .check "Die Einheit ist bezeichnet" !e.bezeichnung.isEmpty,
  .check "Mindestens ein Miteigentümer ist bezeichnet" (e.miteigentuemerAnzahl > 0),
  .check "Die Einheit ist eine Wohnung, ein nicht zu Wohnzwecken dienender Raum oder ein Stellplatz"
    (e.raumArt != .unbestimmt || e.istStellplatz),
  .check "Das Gebäude ist auf dem Grundstück errichtet oder zu errichten"
    e.gebaeudeErridtetOderZuErridten,
  fact vertraglicheEinraeumungSource "Vertrag der Miteigentümer" e.vertragDerMiteigentuemer,
  fact vertraglicheEinraeumungSource
    "Eigentum an einer bestimmten Wohnung oder an nicht zu Wohnzwecken dienenden bestimmten Räumen (Sondereigentum)"
    e.raumBestimmt]

/-- Ein Grundstücks- oder Gebäudeteil im Sinne des § 1 Abs. 5. -/
structure Gemeinschaftsteil where
  bezeichnung : String
  grundstueckOderGebaeude : Bool := false
  imSondereigentum : Bool := false
  imEigentumDritten : Bool := false
  deriving Repr

/-- § 1 Abs. 5: gemeinschaftliches Eigentum, soweit nicht Sondereigentum oder Eigentum eines Dritten. -/
def Gemeinschaftsteil.istGemeinschaftlichesEigentum (t : Gemeinschaftsteil) : Guard := .all [
  .check "Der Teil ist bezeichnet" !t.bezeichnung.isEmpty,
  .check "Der Teil ist das Grundstück oder das Gebäude" t.grundstueckOderGebaeude,
  .check "Der Teil steht nicht im Sondereigentum" !t.imSondereigentum,
  .check "Der Teil steht nicht im Eigentum eines Dritten" !t.imEigentumDritten]

/-- Die Voraussetzungen des § 3 Abs. 3 (Abgeschlossenheit und Aufteilungsplan). -/
structure AbgeschlossenheitFall where
  bezeichnung : String
  raeumeAbgeschlossen : Evidence := .unknown
  aufteilungsplanBestimmt : Evidence := .unknown
  deriving Repr

/-- § 3 Abs. 3: Sondereigentum soll nur eingeräumt werden, wenn die Räume abgeschlossen sind
    und Stellplätze sowie außerhalb liegende Grundstücksteile im Aufteilungsplan bestimmt sind. -/
def AbgeschlossenheitFall.sollErfuellt (f : AbgeschlossenheitFall) : Guard := .all [
  .check "Die Einheit ist bezeichnet" !f.bezeichnung.isEmpty,
  fact abgeschlossenheitSource
    "Die Wohnungen oder sonstigen Räume sind in sich abgeschlossen" f.raeumeAbgeschlossen,
  fact abgeschlossenheitSource
    "Stellplätze sowie außerhalb des Gebäudes liegende Teile des Grundstücks sind durch Maßangaben im Aufteilungsplan bestimmt"
    f.aufteilungsplanBestimmt]

/-! ## § 4 Formvorschriften -/

/-- Ob ein Vorgang die Einräumung oder die Aufhebung von Sondereigentum betrifft. -/
inductive Handlungsart where
  | einraeumung
  | aufhebung
  | sonstige
  deriving Repr, BEq, DecidableEq

structure FormFall where
  bezeichnung : String
  handlungsart : Handlungsart
  einigung : Evidence := .unknown
  eintragung : Evidence := .unknown
  unterBedingungOderZeitbestimmung : Evidence := .unknown
  deriving Repr

/-- § 4 Abs. 1: Einigung und Eintragung sind erforderlich. -/
def FormFall.einigungUndEintragungErforderlich (f : FormFall) : Guard := .all [
  .check "Der Vorgang ist die Einräumung oder die Aufhebung des Sondereigentums"
    (f.handlungsart != .sonstige),
  fact einigungEintragungSource
    "Einigung der Beteiligten über den Eintritt der Rechtsänderung" f.einigung,
  fact einigungEintragungSource "Eintragung in das Grundbuch" f.eintragung]

/-- § 4 Abs. 2 Satz 2: keine Bedingung oder Zeitbestimmung. -/
def FormFall.keineBedingungOderZeitbestimmung (f : FormFall) : Guard := .all [
  .check "Der Vorgang ist die Einräumung oder die Aufhebung des Sondereigentums"
    (f.handlungsart != .sonstige),
  .deny (fact keineBedingungSource
    "Das Sondereigentum wird unter einer Bedingung oder einer Zeitbestimmung eingeräumt oder aufgehoben"
    f.unterBedingungOderZeitbestimmung)]

/-! ## § 5 Gegenstand des Sondereigentums -/

structure BestandteilFall where
  bezeichnung : String
  bestimmterRaumOderZugehoerigerBestandteil : Evidence := .unknown
  veraenderbarOhneBeeintraechtigung : Evidence := .unknown
  fuerBestandOderSicherheitErforderlich : Evidence := .unknown
  gemeinschaftlichemGebrauchDienend : Evidence := .unknown
  deriving Repr

/-- § 5 Abs. 1: Gegenstand des Sondereigentums. -/
def BestandteilFall.gegenstandNachAbsatz1 (f : BestandteilFall) : Guard := .all [
  .check "Der Bestandteil ist bezeichnet" !f.bezeichnung.isEmpty,
  fact gegenstandSource
    "Gemäß § 3 Absatz 1 Satz 1 bestimmter Raum oder zu diesem Raum gehörender Bestandteil des Gebäudes"
    f.bestimmterRaumOderZugehoerigerBestandteil,
  fact gegenstandSource
    "Verändert, beseitigt oder eingefügt werden kann, ohne dass gemeinschaftliches Eigentum oder ein Recht eines anderen Wohnungseigentümers über das bei einem geordneten Zusammenleben unvermeidliche Maß hinaus beeinträchtigt oder die äußere Gestaltung des Gebäudes verändert wird"
    f.veraenderbarOhneBeeintraechtigung]

/-- § 5 Abs. 2: nicht Gegenstand des Sondereigentums. -/
def BestandteilFall.nichtGegenstandNachAbsatz2 (f : BestandteilFall) : Guard := .any [
  fact nichtGegenstandSource
    "Teil des Gebäudes, der für dessen Bestand oder Sicherheit erforderlich ist"
    f.fuerBestandOderSicherheitErforderlich,
  fact nichtGegenstandSource
    "Anlage oder Einrichtung, die dem gemeinschaftlichen Gebrauch der Wohnungseigentümer dient"
    f.gemeinschaftlichemGebrauchDienend]

/-! ## Fallbefunde -/

def Einheit.findings (e : Einheit) : List (Branch String) :=
  let artText := match e.raumArt with
    | .wohnung => "Wohnungseigentum"
    | .nichtWohnung => "Teileigentum"
    | .unbestimmt => "weder Wohnungseigentum noch Teileigentum"
  [⟨"weg-1-1-begruendbar", [absatz1Source], e.bezeichnung,
     s!"An der Einheit kann {artText} nach § 1 Abs. 1 begründet werden",
     e.begruendbarNachAbsatz1, none⟩,
   ⟨"weg-1-2-wohnungseigentum-definition", [wohnungseigentumSource], e.bezeichnung,
     "Die Einheit ist Wohnungseigentum: Sondereigentum an einer Wohnung in Verbindung mit dem Miteigentumsanteil an dem gemeinschaftlichen Eigentum",
     e.wohnungseigentumDefinition, none⟩,
   ⟨"weg-1-3-teileigentum-definition", [teileigentumSource], e.bezeichnung,
     "Die Einheit ist Teileigentum: Sondereigentum an nicht zu Wohnzwecken dienenden Räumen in Verbindung mit dem Miteigentumsanteil an dem gemeinschaftlichen Eigentum",
     e.teileigentumDefinition, none⟩,
   ⟨"weg-2-arten-der-begruendung", [artenSource], e.bezeichnung,
     "Wohnungseigentum wird durch die vertragliche Einräumung von Sondereigentum (§ 3) oder durch Teilung (§ 8) begründet",
     e.artenDerBegruendung, none⟩,
   ⟨"weg-3-1-vertragliche-einraeumung", [vertraglicheEinraeumungSource], e.bezeichnung,
     "Das Miteigentum kann durch Vertrag der Miteigentümer dahin beschränkt werden, dass jedem Miteigentümer das Eigentum an einer bestimmten Wohnung oder an bestimmten Räumen (Sondereigentum) eingeräumt wird",
     e.vertraglicheEinraeumung, none⟩]

def Gemeinschaftsteil.findings (t : Gemeinschaftsteil) : List (Branch String) :=
  [⟨"weg-1-5-gemeinschaftliches-eigentum", [gemeinschaftlichesEigentumSource], t.bezeichnung,
     "Das Grundstück und das Gebäude sind insoweit gemeinschaftliches Eigentum, als sie nicht im Sondereigentum oder im Eigentum eines Dritten stehen",
     t.istGemeinschaftlichesEigentum, none⟩]

def AbgeschlossenheitFall.findings (f : AbgeschlossenheitFall) : List (Branch String) :=
  [⟨"weg-3-3-abgeschlossenheit-und-aufteilungsplan", [abgeschlossenheitSource], f.bezeichnung,
     "Sondereigentum soll nur eingeräumt werden, wenn die Räume in sich abgeschlossen sind und Stellplätze sowie außerhalb des Gebäudes liegende Grundstücksteile durch Maßangaben im Aufteilungsplan bestimmt sind",
     f.sollErfuellt, none⟩]

def FormFall.findings (f : FormFall) : List (Branch String) :=
  [⟨"weg-4-1-einigung-und-eintragung", [einigungEintragungSource], f.bezeichnung,
     "Zur Einräumung und zur Aufhebung des Sondereigentums sind die Einigung der Beteiligten über den Eintritt der Rechtsänderung und die Eintragung in das Grundbuch erforderlich",
     f.einigungUndEintragungErforderlich, none⟩,
   ⟨"weg-4-2-keine-bedingung-oder-zeitbestimmung", [keineBedingungSource], f.bezeichnung,
     "Sondereigentum kann nicht unter einer Bedingung oder Zeitbestimmung eingeräumt oder aufgehoben werden",
     f.keineBedingungOderZeitbestimmung, none⟩]

def BestandteilFall.findings (f : BestandteilFall) : List (Branch String) :=
  [⟨"weg-5-1-gegenstand-des-sondereigentums", [gegenstandSource], f.bezeichnung,
     "Der bezeichnete Raum oder Bestandteil ist Gegenstand des Sondereigentums",
     f.gegenstandNachAbsatz1, none⟩,
   ⟨"weg-5-2-nicht-gegenstand-des-sondereigentums", [nichtGegenstandSource], f.bezeichnung,
     "Der bezeichnete Teil ist nicht Gegenstand des Sondereigentums",
     f.nichtGegenstandNachAbsatz2, none⟩]

namespace Examples

def wohnung : Einheit :=
  ⟨"Wohnung 1", .wohnung, .vertraglicheEinraeumung, 3, true, false, .yes, .yes, .yes, .yes⟩

def buero : Einheit :=
  ⟨"Büroeinheit B1", .nichtWohnung, .vertraglicheEinraeumung, 3, true, false, .yes, .yes, .yes, .yes⟩

def unbestimmteEinheit : Einheit :=
  { wohnung with bezeichnung := "Unbestimmte Einheit", raumArt := .unbestimmt, begruendungsart := .sonstige }

def teilungWohnung : Einheit :=
  { wohnung with bezeichnung := "Wohnung 2 (Teilung)", begruendungsart := .teilung, vertragDerMiteigentuemer := .no }

def grundstuecksteil : Gemeinschaftsteil :=
  ⟨"Grundstück Flurstück 12", true, false, false⟩

def sondereigentumsteil : Gemeinschaftsteil :=
  ⟨"Gebäudeteil in Sondereigentum", true, true, false⟩

def abgeschlosseneEinheit : AbgeschlossenheitFall :=
  ⟨"Wohnung 1 mit Stellplatz", .yes, .yes⟩

def nichtAbgeschlosseneEinheit : AbgeschlossenheitFall :=
  { abgeschlosseneEinheit with raeumeAbgeschlossen := .no }

def formOk : FormFall :=
  ⟨"Einräumung Wohnung 1", .einraeumung, .yes, .yes, .no⟩

def formMitBedingung : FormFall :=
  { formOk with bezeichnung := "Einräumung unter Bedingung", unterBedingungOderZeitbestimmung := .yes }

def formOhneEintragung : FormFall :=
  { formOk with bezeichnung := "Einräumung ohne Eintragung", eintragung := .no }

def trennwand : BestandteilFall :=
  ⟨"Innenwand der Wohnung 1", .yes, .yes, .no, .no⟩

def tragendeWand : BestandteilFall :=
  ⟨"Tragende Außenwand", .yes, .no, .yes, .no⟩

theorem absatz1_folgt_der_raumart :
    wohnung.begruendbarNachAbsatz1.established ∧
    buero.begruendbarNachAbsatz1.established ∧
    unbestimmteEinheit.begruendbarNachAbsatz1.established false := by decide

theorem definitionen_folgen_der_raumart :
    wohnung.wohnungseigentumDefinition.established ∧
    wohnung.teileigentumDefinition.established false ∧
    buero.teileigentumDefinition.established ∧
    buero.wohnungseigentumDefinition.established false := by decide

theorem arten_und_vertragliche_einraeumung :
    wohnung.artenDerBegruendung.established ∧
    teilungWohnung.artenDerBegruendung.established ∧
    buero.artenDerBegruendung.established false ∧
    wohnung.vertraglicheEinraeumung.established ∧
    teilungWohnung.vertraglicheEinraeumung.established false ∧
    unbestimmteEinheit.vertraglicheEinraeumung.established false := by decide

theorem gemeinschaftliches_eigentum_ausserhalb_von_sondereigentum_und_dritteigentum :
    grundstuecksteil.istGemeinschaftlichesEigentum.established ∧
    sondereigentumsteil.istGemeinschaftlichesEigentum.established false := by decide

theorem abgeschlossenheit_und_aufteilungsplan :
    abgeschlosseneEinheit.sollErfuellt.established ∧
    nichtAbgeschlosseneEinheit.sollErfuellt.established false ∧
    ({ abgeschlosseneEinheit with raeumeAbgeschlossen := .unknown } :
      AbgeschlossenheitFall).sollErfuellt.established = false ∧
    ({ abgeschlosseneEinheit with raeumeAbgeschlossen := .unknown } :
      AbgeschlossenheitFall).sollErfuellt.established false = false := by decide

theorem einigung_und_eintragung_und_keine_bedingung :
    formOk.einigungUndEintragungErforderlich.established ∧
    formOk.keineBedingungOderZeitbestimmung.established ∧
    formOhneEintragung.einigungUndEintragungErforderlich.established false ∧
    formMitBedingung.keineBedingungOderZeitbestimmung.established false := by decide

theorem gegenstand_und_nichtgegenstand :
    trennwand.gegenstandNachAbsatz1.established ∧
    trennwand.nichtGegenstandNachAbsatz2.established false ∧
    tragendeWand.nichtGegenstandNachAbsatz2.established ∧
    tragendeWand.gegenstandNachAbsatz1.established false := by decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"weg-" ++ id, description, findings, none, [],
    ["Qualitative Merkmale (Abgeschlossenheit, Einigung, Eintragung, Veränderbarkeit ohne Beeinträchtigung) sind als Evidence festgestellt; Zahlen und Zuordnungen sind Bool- bzw. Nat-Prüfungen."]⟩

def cases : List PackageCase := [
  demo "1-wohnung" "Eine Wohnung wird durch vertragliche Einräumung der drei Miteigentümer als Wohnungseigentum begründet."
    wohnung.findings,
  demo "1-teil" "Eine Büroeinheit wird durch vertragliche Einräumung als Teileigentum begründet."
    buero.findings,
  demo "1-unbestimmt" "Eine Einheit ist weder als Wohnung noch als nicht zu Wohnzwecken dienender Raum bestimmt."
    unbestimmteEinheit.findings,
  demo "2-teilung" "Eine Wohnung wird durch Teilung begründet; ein Vertrag der Miteigentümer liegt nicht vor."
    teilungWohnung.findings,
  demo "1-5-gemeinschaftlich" "Das Grundstück steht weder im Sondereigentum noch im Eigentum eines Dritten."
    grundstuecksteil.findings,
  demo "1-5-sondereigentum" "Ein Gebäudeteil steht im Sondereigentum."
    sondereigentumsteil.findings,
  demo "3-3-abgeschlossen" "Die Wohnung ist in sich abgeschlossen; Stellplatz und Außenfläche sind im Aufteilungsplan bestimmt."
    abgeschlosseneEinheit.findings,
  demo "3-3-nicht-abgeschlossen" "Die Räume sind nicht in sich abgeschlossen."
    nichtAbgeschlosseneEinheit.findings,
  demo "4-einigung-eintragung" "Einigung und Eintragung liegen vor; eine Bedingung ist nicht festgesetzt."
    formOk.findings,
  demo "4-bedingung" "Die Einräumung ist unter einer Bedingung festgesetzt."
    formMitBedingung.findings,
  demo "4-ohne-eintragung" "Die Eintragung in das Grundbuch fehlt."
    formOhneEintragung.findings,
  demo "5-gegenstand" "Eine Innenwand der Wohnung kann ohne Beeinträchtigung anderer verändert werden."
    trennwand.findings,
  demo "5-nicht-gegenstand" "Eine tragende Außenwand ist für Bestand und Sicherheit des Gebäudes erforderlich."
    tragendeWand.findings
]

end Examples

def package : Package :=
  ⟨"begruendung-begriffe", "Begriffsbestimmungen, Arten der Begründung, vertragliche Einräumung, Formvorschriften und Gegenstand des Sondereigentums (§§ 1–5 WEG)",
    Examples.cases⟩

end GermanLegalLean.WEG.BegruendungBegriffe
