import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.WEG.GrundbuchGemeinschaft

open BGB (Branch Package PackageCase)

abbrev unselbstaendigkeitSource := "weg.6.1.unselbstaendigkeit-des-sondereigentums"
abbrev rechteAmAnteilSource := "weg.6.2.rechte-am-miteigentumsanteil"
abbrev wohnungsgrundbuchSource := "weg.7.1.wohnungsgrundbuch-von-amts-wegen"
abbrev ausdruecklicheEintragungSource := "weg.7.3.ausdrueckliche-eintragung"
abbrev teilungSource := "weg.8.1.teilung-durch-erklaerung-gegenueber-grundbuchamt"
abbrev schliessungSource := "weg.9.1.schliessung-der-wohnungsgrundbuecher"
abbrev rechtsfaehigkeitSource := "weg.9a.1.rechtsfaehigkeit-der-gemeinschaft"
abbrev einheitlicheSource := "weg.9a.2.einheitliche-rechtsverfolgung"
abbrev haftungSource := "weg.9a.4.haftung-nach-miteigentumsanteil"
abbrev insolvenzSource := "weg.9a.5.keine-insolvenz-ueber-gemeinschaftsvermoegen"
abbrev vertretungSource := "weg.9b.1.vertretung-durch-verwalter"
abbrev beschlussVertretungSource := "weg.9b.1.grundstueckskauf-und-darlehen-nur-mit-beschluss"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]

inductive Verfuegung where
  | veraeusserung
  | belastung
  | sonstige
  deriving Repr, BEq, DecidableEq

inductive Vertragsart where
  | grundstueckskauf
  | darlehen
  | sonstiger
  deriving Repr, BEq, DecidableEq

inductive Eintragungsart where
  | veraeusserungsbeschraenkung
  | sonderhaftungGeldschulden
  | sonstigeBezeichnung
  deriving Repr, BEq, DecidableEq

/-- Sachverhalt zu §§ 6–9b WEG. Qualitative Voraussetzungen (Erklärung gegenüber
    dem Grundbuchamt, Aufhebung, Vereinigung, Zugehörigkeit, Verwalter, Beschluss)
    sind als `Evidence` zu belegen; Anteile und Beträge sind Nat-Größen. -/
structure Sachverhalt where
  grundstueck : String := "Grundstück G"
  sonderBezeichnung : String := "Wohnung W1"
  miteigentumsanteil : String := "40/1000"
  glaubiger : String := "Gläubiger G1"
  verfuegung : Verfuegung := .sonstige
  mitMiteigentumsanteilVerbunden : Bool := false
  rechtAmMiteigentumsanteil : Evidence := .unknown
  eintragungsart : Eintragungsart := .sonstigeBezeichnung
  ausdruecklichEingetragen : Bool := false
  erklaerungGegenueberGrundbuchamt : Evidence := .unknown
  teilungMitSondereigentumJeAnteil : Evidence := .unknown
  fallPar3Abs1 : Evidence := .unknown
  anzahlMiteigentumsanteile : Nat := 0
  anzahlWohnungsgrundbuchblaetter : Nat := 0
  wohnungsgrundbuecherAngelegt : Evidence := .unknown
  sondereigentumsrechteAufgehoben : Evidence := .unknown
  vereinigungInEinerPerson : Evidence := .unknown
  antragDesEigentuemers : Bool := false
  gemeinschaftlichesEigentumBetroffen : Evidence := .unknown
  einheitlicheRechtsverfolgungErforderlich : Evidence := .unknown
  schuldBetragEuro : Nat := 0
  anteilNum : Nat := 0
  gesamtAnteil : Nat := 0
  zugehoerigkeitImZeitraum : Evidence := .unknown
  gemeinschaftsvermoegenBezeichnet : Bool := false
  verwalterVorhanden : Evidence := .unknown
  verwalterName : String := ""
  beschlussVorhanden : Evidence := .unknown
  vertragsart : Vertragsart := .sonstiger
  deriving Repr

/-- Haftungsanteil nach dem Miteigentumsanteil, als Nat-Bruch
    (Schuld · Anteil / Gesamtanteil, abgerundet). -/
def Sachverhalt.haftungsAnteil (s : Sachverhalt) : Nat :=
  if s.gesamtAnteil == 0 then 0
  else s.schuldBetragEuro * s.anteilNum / s.gesamtAnteil

def Sachverhalt.bezeichnungenVorhanden (s : Sachverhalt) : Guard := .check
  "Grundstück, Sondereigentum, Miteigentumsanteil und Gläubiger sind bezeichnet"
  (!s.grundstueck.isEmpty && !s.sonderBezeichnung.isEmpty &&
    !s.miteigentumsanteil.isEmpty && !s.glaubiger.isEmpty)

/-- § 6 Abs. 1: Sondereigentum ohne den zugehörenden Miteigentumsanteil. -/
def sonderOhneAnteil (s : Sachverhalt) : Branch String :=
  ⟨"weg-6-1-ohne-anteil-unzulaessig", [unselbstaendigkeitSource], s.sonderBezeichnung,
    "Das Sondereigentum kann ohne den Miteigentumsanteil, zu dem es gehört, nicht veräußert oder belastet werden",
    .all [
      s.bezeichnungenVorhanden,
      .check "Die Verfügung ist eine Veräußerung oder Belastung"
        (s.verfuegung == .veraeusserung || s.verfuegung == .belastung),
      .check "Die Verfügung erfolgt ohne den Miteigentumsanteil"
        !s.mitMiteigentumsanteilVerbunden],
    none⟩

/-- § 6 Abs. 2: Rechte am Miteigentumsanteil erstrecken sich auf das Sondereigentum. -/
def rechteAmMiteigentumsanteil (s : Sachverhalt) : Branch String :=
  ⟨"weg-6-2-rechte-am-anteil", [rechteAmAnteilSource], s.sonderBezeichnung,
    "Rechte an dem Miteigentumsanteil erstrecken sich auf das zu ihm gehörende Sondereigentum",
    .all [
      s.bezeichnungenVorhanden,
      .check "Sondereigentum und Miteigentumsanteil sind verschieden bezeichnet"
        (s.sonderBezeichnung != s.miteigentumsanteil),
      fact rechteAmAnteilSource "Ein Recht an dem Miteigentumsanteil besteht"
        s.rechtAmMiteigentumsanteil],
    none⟩

/-- § 7 Abs. 1: Wohnungsgrundbuch für jeden Miteigentumsanteil von Amts wegen. -/
def wohnungsgrundbuchVonAmtsWegen (s : Sachverhalt) : Branch String :=
  ⟨"weg-7-1-wohnungsgrundbuch-von-amts-wegen", [wohnungsgrundbuchSource], s.grundstueck,
    "Für jeden Miteigentumsanteil wird von Amts wegen ein besonderes Grundbuchblatt (Wohnungsgrundbuch) angelegt",
    .all [
      s.bezeichnungenVorhanden,
      fact wohnungsgrundbuchSource "Es liegt ein Fall des § 3 Absatz 1 vor" s.fallPar3Abs1,
      .check "Für jeden Miteigentumsanteil ist genau ein Wohnungsgrundbuchblatt vorhanden"
        (decide (0 < s.anzahlMiteigentumsanteile) &&
          s.anzahlWohnungsgrundbuchblaetter == s.anzahlMiteigentumsanteile)],
    none⟩

/-- § 7 Abs. 3 Satz 2: Veräußerungsbeschränkungen und Sondernachfolgerhaftung
    sind ausdrücklich einzutragen. -/
def ausdruecklicheEintragung (s : Sachverhalt) : Branch String :=
  ⟨"weg-7-3-ausdruecklich-einzutragen", [ausdruecklicheEintragungSource], s.grundstueck,
    "Veräußerungsbeschränkungen und die Haftung von Sondernachfolgern für Geldschulden sind ausdrücklich einzutragen",
    .all [
      s.bezeichnungenVorhanden,
      .check "Es geht um eine Veräußerungsbeschränkung oder um die Haftung von Sondernachfolgern für Geldschulden"
        (s.eintragungsart == .veraeusserungsbeschraenkung ||
          s.eintragungsart == .sonderhaftungGeldschulden)],
    none⟩

/-- § 8 Abs. 1: Teilung durch Erklärung gegenüber dem Grundbuchamt. -/
def teilungDurchErklaerung (s : Sachverhalt) : Branch String :=
  ⟨"weg-8-1-teilung-durch-erklaerung", [teilungSource], s.grundstueck,
    "Der Eigentümer kann durch Erklärung gegenüber dem Grundbuchamt das Eigentum in Miteigentumsanteile teilen, mit denen jeweils Sondereigentum verbunden ist",
    .all [
      s.bezeichnungenVorhanden,
      fact teilungSource "Die Teilung erfolgt durch Erklärung gegenüber dem Grundbuchamt"
        s.erklaerungGegenueberGrundbuchamt,
      fact teilungSource "Mit jedem Miteigentumsanteil ist Sondereigentum verbunden"
        s.teilungMitSondereigentumJeAnteil],
    none⟩

/-- § 9 Abs. 1 Nr. 1: Schließung von Amts wegen bei Aufhebung der Sondereigentumsrechte. -/
def schliessungVonAmtsWegen (s : Sachverhalt) : Branch String :=
  ⟨"weg-9-1-schliessung-von-amts-wegen", [schliessungSource], s.grundstueck,
    "Die Wohnungsgrundbücher werden von Amts wegen geschlossen, wenn die Sondereigentumsrechte aufgehoben werden",
    .all [
      s.bezeichnungenVorhanden,
      fact schliessungSource "Die Sondereigentumsrechte sind gemäß § 4 aufgehoben"
        s.sondereigentumsrechteAufgehoben],
    none⟩

/-- § 9 Abs. 1 Nr. 2: Schließung auf Antrag bei Vereinigung in einer Person. -/
def schliessungAufAntrag (s : Sachverhalt) : Branch String :=
  ⟨"weg-9-1-schliessung-auf-antrag", [schliessungSource], s.grundstueck,
    "Die Wohnungsgrundbücher werden auf Antrag des Eigentümers geschlossen, wenn sich sämtliche Wohnungseigentumsrechte in einer Person vereinigen",
    .all [
      s.bezeichnungenVorhanden,
      fact schliessungSource "Sämtliche Wohnungseigentumsrechte vereinigen sich in einer Person"
        s.vereinigungInEinerPerson,
      .check "Der Eigentümer stellt den Antrag auf Schließung" s.antragDesEigentuemers],
    none⟩

/-- § 9a Abs. 1: Rechtsfähigkeit der Gemeinschaft der Wohnungseigentümer. -/
def rechtsfaehigkeitDerGemeinschaft (s : Sachverhalt) : Branch String :=
  ⟨"weg-9a-1-rechtsfaehigkeit", [rechtsfaehigkeitSource], s.grundstueck,
    "Die Gemeinschaft der Wohnungseigentümer kann Rechte erwerben und Verbindlichkeiten eingehen, vor Gericht klagen und verklagt werden",
    .all [
      s.bezeichnungenVorhanden,
      fact rechtsfaehigkeitSource "Die Wohnungsgrundbücher sind angelegt"
        s.wohnungsgrundbuecherAngelegt],
    none⟩

/-- § 9a Abs. 2: Ausübung der Rechte, die einheitliche Rechtsverfolgung erfordern. -/
def einheitlicheRechtsverfolgung (s : Sachverhalt) : Branch String :=
  ⟨"weg-9a-2-einheitliche-rechtsverfolgung", [einheitlicheSource], s.grundstueck,
    "Die Gemeinschaft übt die sich aus dem gemeinschaftlichen Eigentum ergebenden Rechte und die Rechte aus, die eine einheitliche Rechtsverfolgung erfordern, und nimmt die entsprechenden Pflichten wahr",
    .all [
      s.bezeichnungenVorhanden,
      .any [
        fact einheitlicheSource
          "Die Rechte ergeben sich aus dem gemeinschaftlichen Eigentum"
          s.gemeinschaftlichesEigentumBetroffen,
        fact einheitlicheSource
          "Die Rechtsverfolgung erfordert eine einheitliche Wahrnehmung"
          s.einheitlicheRechtsverfolgungErforderlich]],
    none⟩

/-- § 9a Abs. 4 Satz 1: Haftung jedes Wohnungseigentümers nach seinem
    Miteigentumsanteil für in seiner Zugehörigkeit entstandene oder fällig
    gewordene Verbindlichkeiten. Der Anteil wird als Nat-Bruch berechnet. -/
def haftungNachMiteigentumsanteil (s : Sachverhalt) : Branch String :=
  ⟨"weg-9a-4-haftung-nach-anteil", [haftungSource], s.glaubiger,
    s!"Jeder Wohnungseigentümer haftet dem Gläubiger nach dem Verhältnis seines Miteigentumsanteils ({s.anteilNum}/{s.gesamtAnteil}) mit {s.haftungsAnteil} Euro von {s.schuldBetragEuro} Euro Schuld",
    .all [
      s.bezeichnungenVorhanden,
      .check "Anteil und Gesamtanteil sind positive Zahlen und der Anteil übersteigt den Gesamtanteil nicht"
        (decide (0 < s.anteilNum ∧ s.anteilNum ≤ s.gesamtAnteil ∧ 0 < s.schuldBetragEuro)),
      .check "Der Haftungsanteil übersteigt die Schuld nicht"
        (decide (s.haftungsAnteil ≤ s.schuldBetragEuro)),
      fact haftungSource
        "Die Verbindlichkeit ist während der Zugehörigkeit entstanden oder während dieses Zeitraums fällig geworden"
        s.zugehoerigkeitImZeitraum],
    none⟩

/-- § 9a Abs. 5: Kein Insolvenzverfahren über das Gemeinschaftsvermögen. -/
def keineInsolvenzUeberGemeinschaftsvermoegen (s : Sachverhalt) : Branch String :=
  ⟨"weg-9a-5-keine-insolvenz", [insolvenzSource], s.grundstueck,
    "Ein Insolvenzverfahren über das Gemeinschaftsvermögen findet nicht statt",
    .all [
      s.bezeichnungenVorhanden,
      .check "Das Gemeinschaftsvermögen ist bezeichnet" s.gemeinschaftsvermoegenBezeichnet],
    none⟩

/-- § 9b Abs. 1 Satz 1, erster Teil: Vertretung durch den Verwalter.
    Nicht bei Grundstückskauf- oder Darlehensverträgen; dafür gilt die
    Beschluss-Branch. -/
def vertretungDurchVerwalter (s : Sachverhalt) : Branch String :=
  ⟨"weg-9b-1-vertretung-durch-verwalter", [vertretungSource], s.grundstueck,
    "Die Gemeinschaft der Wohnungseigentümer wird durch den Verwalter gerichtlich und außergerichtlich vertreten",
    .all [
      s.bezeichnungenVorhanden,
      .check "Der Verwalter ist namentlich bezeichnet" !s.verwalterName.isEmpty,
      fact vertretungSource "Die Gemeinschaft hat einen Verwalter" s.verwalterVorhanden,
      .check "Es geht nicht um einen Grundstückskauf- oder Darlehensvertrag"
        (s.vertragsart == .sonstiger)],
    none⟩

/-- § 9b Abs. 1 Satz 2: Gemeinschaftliche Vertretung, wenn kein Verwalter vorhanden ist. -/
def gemeinschaftlicheVertretungOhneVerwalter (s : Sachverhalt) : Branch String :=
  ⟨"weg-9b-1-gemeinschaftliche-vertretung", [vertretungSource], s.grundstueck,
    "Hat die Gemeinschaft keinen Verwalter, wird sie durch die Wohnungseigentümer gemeinschaftlich vertreten",
    .all [
      s.bezeichnungenVorhanden,
      .check "Kein Verwalter ist namentlich bezeichnet" s.verwalterName.isEmpty,
      Guard.deny (fact vertretungSource "Die Gemeinschaft hat einen Verwalter"
        s.verwalterVorhanden)],
    none⟩

/-- § 9b Abs. 1 Satz 1, zweiter Teil: Grundstückskauf- und Darlehensverträge
    durch den Verwalter nur aufgrund eines Beschlusses. -/
def vertretungGrundstueckskaufNurMitBeschluss (s : Sachverhalt) : Branch String :=
  ⟨"weg-9b-1-grundstueckskauf-nur-mit-beschluss", [beschlussVertretungSource, vertretungSource], s.grundstueck,
    "Beim Abschluss eines Grundstückskauf- oder Darlehensvertrags vertritt der Verwalter die Gemeinschaft nur aufgrund eines Beschlusses der Wohnungseigentümer",
    .all [
      s.bezeichnungenVorhanden,
      .check "Der Verwalter ist namentlich bezeichnet" !s.verwalterName.isEmpty,
      .check "Es geht um einen Grundstückskauf- oder Darlehensvertrag"
        (s.vertragsart == .grundstueckskauf || s.vertragsart == .darlehen),
      fact vertretungSource "Die Gemeinschaft hat einen Verwalter" s.verwalterVorhanden,
      fact beschlussVertretungSource "Ein Beschluss der Wohnungseigentümer liegt vor"
        s.beschlussVorhanden],
    none⟩

def Sachverhalt.findings (s : Sachverhalt) : List (Branch String) :=
  [sonderOhneAnteil s,
    rechteAmMiteigentumsanteil s,
    wohnungsgrundbuchVonAmtsWegen s,
    ausdruecklicheEintragung s,
    teilungDurchErklaerung s,
    schliessungVonAmtsWegen s,
    schliessungAufAntrag s,
    rechtsfaehigkeitDerGemeinschaft s,
    einheitlicheRechtsverfolgung s,
    haftungNachMiteigentumsanteil s,
    keineInsolvenzUeberGemeinschaftsvermoegen s,
    vertretungDurchVerwalter s,
    gemeinschaftlicheVertretungOhneVerwalter s,
    vertretungGrundstueckskaufNurMitBeschluss s]

namespace Examples

def basis : Sachverhalt where
  grundstueck := "Grundstück G"
  sonderBezeichnung := "Wohnung W1"
  miteigentumsanteil := "40/1000"
  glaubiger := "Gläubiger G1"
  verfuegung := .veraeusserung
  mitMiteigentumsanteilVerbunden := false
  rechtAmMiteigentumsanteil := .yes
  eintragungsart := .veraeusserungsbeschraenkung
  ausdruecklichEingetragen := true
  erklaerungGegenueberGrundbuchamt := .yes
  teilungMitSondereigentumJeAnteil := .yes
  fallPar3Abs1 := .yes
  anzahlMiteigentumsanteile := 3
  anzahlWohnungsgrundbuchblaetter := 3
  wohnungsgrundbuecherAngelegt := .yes
  sondereigentumsrechteAufgehoben := .no
  vereinigungInEinerPerson := .no
  antragDesEigentuemers := false
  gemeinschaftlichesEigentumBetroffen := .yes
  einheitlicheRechtsverfolgungErforderlich := .yes
  schuldBetragEuro := 10000
  anteilNum := 40
  gesamtAnteil := 1000
  zugehoerigkeitImZeitraum := .yes
  gemeinschaftsvermoegenBezeichnet := true
  verwalterVorhanden := .yes
  verwalterName := "Verwalter V"
  beschlussVorhanden := .yes
  vertragsart := .sonstiger

def veraeusserungOhneAnteil : Sachverhalt := basis

def belastungMitAnteil : Sachverhalt :=
  { basis with verfuegung := .belastung, mitMiteigentumsanteilVerbunden := true }

def haftungsFall : Sachverhalt := basis

def nichtZugehoerig : Sachverhalt := { basis with zugehoerigkeitImZeitraum := .no }

def ohneVerwalter : Sachverhalt :=
  { basis with verwalterVorhanden := .no, verwalterName := "", beschlussVorhanden := .no }

def grundstueckskaufOhneBeschluss : Sachverhalt :=
  { basis with vertragsart := .grundstueckskauf, beschlussVorhanden := .no }

def grundstueckskaufMitBeschluss : Sachverhalt :=
  { basis with vertragsart := .grundstueckskauf, beschlussVorhanden := .yes }

def darlehenMitBeschluss : Sachverhalt :=
  { basis with vertragsart := .darlehen, beschlussVorhanden := .yes }

def schliessungAufgehoben : Sachverhalt :=
  { basis with sondereigentumsrechteAufgehoben := .yes }

def schliessungVereinigung : Sachverhalt :=
  { basis with vereinigungInEinerPerson := .yes, antragDesEigentuemers := true }

def ohneWohnungsgrundbuecher : Sachverhalt :=
  { basis with wohnungsgrundbuecherAngelegt := .no }

def sonstigeBezeichnungFall : Sachverhalt :=
  { basis with eintragungsart := .sonstigeBezeichnung, ausdruecklichEingetragen := false }

theorem sonderohneanteil_nicht_veraeusserbar :
    (sonderOhneAnteil veraeusserungOhneAnteil).supported = true ∧
    (sonderOhneAnteil belastungMitAnteil).supported = false ∧
    (sonderOhneAnteil { basis with verfuegung := .sonstige }).supported = false := by decide

theorem rechte_am_anteil_erstrecken_sich_aufs_sondereigentum :
    (rechteAmMiteigentumsanteil basis).supported = true ∧
    (rechteAmMiteigentumsanteil { basis with rechtAmMiteigentumsanteil := .no }).supported = false := by decide

theorem wohnungsgrundbuch_fuer_jeden_anteil_von_amts_wegen :
    (wohnungsgrundbuchVonAmtsWegen basis).supported = true ∧
    (wohnungsgrundbuchVonAmtsWegen { basis with anzahlWohnungsgrundbuchblaetter := 2 }).supported = false ∧
    (wohnungsgrundbuchVonAmtsWegen { basis with fallPar3Abs1 := .no }).supported = false := by decide

theorem veraeusserungsbeschraenkung_und_sondernachfolgerhaftung_ausdruecklich :
    (ausdruecklicheEintragung basis).supported = true ∧
    (ausdruecklicheEintragung { basis with eintragungsart := .sonderhaftungGeldschulden }).supported = true ∧
    (ausdruecklicheEintragung sonstigeBezeichnungFall).supported = false := by decide

theorem teilung_durch_erklaerung_gegenueber_grundbuchamt :
    (teilungDurchErklaerung basis).supported = true ∧
    (teilungDurchErklaerung { basis with erklaerungGegenueberGrundbuchamt := .no }).supported = false ∧
    (teilungDurchErklaerung { basis with teilungMitSondereigentumJeAnteil := .no }).supported = false := by decide

theorem schliessung_bei_aufhebung_und_bei_vereinigung_auf_antrag :
    (schliessungVonAmtsWegen schliessungAufgehoben).supported = true ∧
    (schliessungVonAmtsWegen basis).supported = false ∧
    (schliessungAufAntrag schliessungVereinigung).supported = true ∧
    (schliessungAufAntrag { schliessungVereinigung with antragDesEigentuemers := false }).supported = false := by decide

theorem gemeinschaft_entsteht_mit_anlegung_der_wohnungsgrundbuecher :
    (rechtsfaehigkeitDerGemeinschaft basis).supported = true ∧
    (rechtsfaehigkeitDerGemeinschaft ohneWohnungsgrundbuecher).supported = false := by decide

theorem einheitliche_rechtsverfolgung_durch_die_gemeinschaft :
    (einheitlicheRechtsverfolgung basis).supported = true ∧
    (einheitlicheRechtsverfolgung
      { basis with gemeinschaftlichesEigentumBetroffen := .yes, einheitlicheRechtsverfolgungErforderlich := .no }).supported = true ∧
    (einheitlicheRechtsverfolgung
      { basis with gemeinschaftlichesEigentumBetroffen := .no, einheitlicheRechtsverfolgungErforderlich := .no }).supported = false := by decide

theorem haftung_nach_miteigentumsanteil :
    (haftungNachMiteigentumsanteil haftungsFall).supported = true ∧
    haftungsFall.haftungsAnteil = 400 ∧
    ({ haftungsFall with schuldBetragEuro := 8000, anteilNum := 25 } : Sachverhalt).haftungsAnteil = 200 ∧
    (haftungNachMiteigentumsanteil nichtZugehoerig).supported = false ∧
    (haftungNachMiteigentumsanteil { haftungsFall with anteilNum := 1001 }).supported = false := by decide

theorem keine_insolvenz_ueber_das_gemeinschaftsvermoegen :
    (keineInsolvenzUeberGemeinschaftsvermoegen basis).supported = true ∧
    (keineInsolvenzUeberGemeinschaftsvermoegen
      { basis with gemeinschaftsvermoegenBezeichnet := false }).supported = false := by decide

theorem vertretung_durch_verwalter_oder_gemeinschaftlich_ohne_verwalter :
    (vertretungDurchVerwalter basis).supported = true ∧
    (vertretungDurchVerwalter ohneVerwalter).supported = false ∧
    (gemeinschaftlicheVertretungOhneVerwalter ohneVerwalter).supported = true ∧
    (gemeinschaftlicheVertretungOhneVerwalter basis).supported = false ∧
    (vertretungDurchVerwalter { basis with verwalterVorhanden := .unknown }).guard.established false = false := by decide

theorem grundstueckskauf_und_darlehen_nur_mit_beschluss :
    (vertretungGrundstueckskaufNurMitBeschluss grundstueckskaufMitBeschluss).supported = true ∧
    (vertretungGrundstueckskaufNurMitBeschluss darlehenMitBeschluss).supported = true ∧
    (vertretungGrundstueckskaufNurMitBeschluss grundstueckskaufOhneBeschluss).supported = false ∧
    (vertretungGrundstueckskaufNurMitBeschluss basis).supported = false ∧
    (vertretungDurchVerwalter grundstueckskaufOhneBeschluss).supported = false := by decide

private def demo (id description : String) (s : Sachverhalt) : PackageCase :=
  ⟨"weg-" ++ id, description, s.findings, none, [],
    ["Anteile, Beträge, Verwalter, Beschluss, Zugehörigkeit und die übrigen qualitativen Voraussetzungen sind als Feststellungen im Sachverhalt erfasst."]⟩

def cases : List PackageCase := [
  demo "6-veraeusserung-ohne-anteil" "Eine Wohnung soll ohne den zugehörenden Miteigentumsanteil veräußert werden."
    veraeusserungOhneAnteil,
  demo "6-belastung-mit-anteil" "Die Wohnung wird samt Miteigentumsanteil belastet."
    belastungMitAnteil,
  demo "7-wohnungsgrundbuchblaetter" "Im Fall des § 3 Absatz 1 sind für drei Miteigentumsanteile drei Wohnungsgrundbuchblätter angelegt; eine Veräußerungsbeschränkung ist ausdrücklich eingetragen."
    basis,
  demo "7-3-sonstige-bezeichnung" "Es geht nur um eine sonstige Bezeichnung des Sondereigentums, nicht um eine Veräußerungsbeschränkung oder Sondernachfolgerhaftung."
    sonstigeBezeichnungFall,
  demo "8-teilungserklaerung" "Der Eigentümer teilt das Grundstück durch Erklärung gegenüber dem Grundbuchamt in Anteile mit Sondereigentum."
    { basis with erklaerungGegenueberGrundbuchamt := .yes, teilungMitSondereigentumJeAnteil := .yes },
  demo "9-schliessung-aufgehoben" "Sämtliche Sondereigentumsrechte sind aufgehoben."
    schliessungAufgehoben,
  demo "9-schliessung-vereinigung-antrag" "Sämtliche Wohnungseigentumsrechte vereinigen sich in einer Person und der Eigentümer beantragt die Schließung."
    schliessungVereinigung,
  demo "9a-haftung-nach-anteil" "Eine Schuld von 10000 Euro ist während der Zugehörigkeit des Wohnungseigentümers mit einem Anteil von 40/1000 entstanden."
    haftungsFall,
  demo "9a-haftung-nicht-zugehoerig" "Die Schuld ist nicht während der Zugehörigkeit des in Anspruch Genommenen entstanden oder fällig geworden."
    nichtZugehoerig,
  demo "9a-ohne-wohnungsgrundbuecher" "Die Wohnungsgrundbücher sind noch nicht angelegt."
    ohneWohnungsgrundbuecher,
  demo "9b-verwalter-sonstiger-vertrag" "Ein bestellter Verwalter vertritt die Gemeinschaft bei einem sonstigen Vertrag."
    basis,
  demo "9b-ohne-verwalter" "Die Gemeinschaft hat keinen Verwalter."
    ohneVerwalter,
  demo "9b-grundstueckskauf-ohne-beschluss" "Der vorhandene Verwalter will einen Grundstückskauf ohne Beschluss der Wohnungseigentümer abschließen."
    grundstueckskaufOhneBeschluss,
  demo "9b-darlehen-mit-beschluss" "Ein Darlehensvertrag wird durch den Verwalter aufgrund eines Beschlusses geschlossen."
    darlehenMitBeschluss
]

end Examples

def package : Package :=
  ⟨"grundbuch-gemeinschaft", "Sondereigentum, Grundbuch und Gemeinschaft (§§ 6–9b WEG)", Examples.cases⟩

end GermanLegalLean.WEG.GrundbuchGemeinschaft
