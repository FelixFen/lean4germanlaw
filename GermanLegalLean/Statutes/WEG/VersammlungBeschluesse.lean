import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.WEG.VersammlungBeschluesse

open BGB (Branch Package PackageCase)

abbrev verwaltungObliegtSource := "weg.18.1.verwaltung-obliegt-gemeinschaft"
abbrev verlangenOrdnungsgemaessSource := "weg.18.2.ordnungsmaessige-verwaltung-verlangen"
abbrev beschlussOrdnungsgemaessSource := "weg.19.1.beschluss-ordnungsmaessige-verwaltung"
abbrev ausnahmeZertifiziertSource := "weg.19.2.zertifizierter-verwalter-ausnahme"
abbrev begriffSource := "weg.20.1.bauliche-veraenderung-begriff"
abbrev angemessenVerlangenSource := "weg.20.2.angemessene-veraenderungen-verlangen"
abbrev einverstaendnisAllerSource := "weg.20.3.einverstaendnis-aller-betroffenen"
abbrev verbotenSource := "weg.20.4.grundlegende-umgestaltung-verboten"
abbrev kostenZweiDrittelSource := "weg.21.2.kosten-bei-zwei-dritteln-und-haelfte"
abbrev wiederaufbauSource := "weg.22.1.wiederaufbau-ueber-haelfte-ausgeschlossen"
abbrev virtuellSource := "weg.23.1a.virtuelle-versammlung"
abbrev ohneVersammlungSource := "weg.23.3.beschluss-ohne-versammlung"
abbrev nichtigkeitSource := "weg.23.4.nichtigkeit-des-beschlusses"
abbrev jaehrlichSource := "weg.24.1.mindestens-einmal-jaehrlich"
abbrev viertelVerlangenSource := "weg.24.2.einberufung-auf-verlangen-eines-viertels"
abbrev fristSource := "weg.24.4.einberufungsfrist-drei-wochen"
abbrev mehrheitSource := "weg.25.1.mehrheit-der-abgegebenen-stimmen"
abbrev eineStimmeSource := "weg.25.2.jede-person-eine-stimme"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]

/-! ## §§ 18, 19 Verwaltung und Benutzung -/

structure Verwaltung where
  subject : String := "Wohnungseigentümergemeinschaft"
  verwaltungObliegtGemeinschaft : Evidence := .unknown
  verlangtOrdnungsgemaesseVerwaltung : Evidence := .unknown
  entsprichtBilligemErmessenUndRegeln : Evidence := .unknown
  nichtDurchVereinbarungGeregelt : Evidence := .unknown
  ordnungsgemaesseVerwaltungBeschlossen : Evidence := .unknown
  sondereigentumsrechte : Nat := 0
  gesamtPersonen : Nat := 0
  verlangendePersonen : Nat := 0
  eigentuemerZumVerwalterBestellt : Evidence := .unknown
  deriving Repr

def Verwaltung.obliegtGuard (v : Verwaltung) : Guard := .all [
  .check "Die Gemeinschaft ist bezeichnet" !v.subject.isEmpty,
  fact verwaltungObliegtSource
    "Die Verwaltung des gemeinschaftlichen Eigentums obliegt der Gemeinschaft der Wohnungseigentümer"
    v.verwaltungObliegtGemeinschaft]

def Verwaltung.verlangenGuard (v : Verwaltung) : Guard := .all [
  .check "Die Gemeinschaft ist bezeichnet" !v.subject.isEmpty,
  fact verlangenOrdnungsgemaessSource
    "Der Wohnungseigentümer verlangt eine Verwaltung oder Benutzung nach billigem Ermessen"
    v.verlangtOrdnungsgemaesseVerwaltung,
  fact verlangenOrdnungsgemaessSource
    "Die verlangte Verwaltung oder Benutzung entspricht dem Interesse der Gesamtheit nach billigem Ermessen und den gesetzlichen Regelungen, Vereinbarungen und Beschlüssen"
    v.entsprichtBilligemErmessenUndRegeln]

def Verwaltung.beschlussGuard (v : Verwaltung) : Guard := .all [
  .check "Die Wohnungseigentümer sind bezeichnet" !v.subject.isEmpty,
  fact beschlussOrdnungsgemaessSource
    "Die Verwaltung und Benutzung sind nicht durch Vereinbarung der Wohnungseigentümer geregelt"
    v.nichtDurchVereinbarungGeregelt,
  fact beschlussOrdnungsgemaessSource
    "Die Wohnungseigentümer beschließen eine ordnungsmäßige Verwaltung und Benutzung"
    v.ordnungsgemaesseVerwaltungBeschlossen]

/-- § 19 Abs. 2 Nr. 6 Ausnahme: weniger als neun Sondereigentumsrechte,
    ein Eigentümer ist Verwalter, und weniger als ein Drittel verlangt einen
    zertifizierten Verwalter (`verlangende * 3 < gesamt`). -/
def Verwaltung.ausnahmeGuard (v : Verwaltung) : Guard := .all [
  .check "Es bestehen weniger als neun Sondereigentumsrechte" (v.sondereigentumsrechte < 9),
  fact ausnahmeZertifiziertSource
    "Ein Wohnungseigentümer wurde zum Verwalter bestellt"
    v.eigentuemerZumVerwalterBestellt,
  .check "Weniger als ein Drittel der Wohnungseigentümer verlangt die Bestellung eines zertifizierten Verwalters"
    (v.verlangendePersonen * 3 < v.gesamtPersonen)]

def Verwaltung.findings (v : Verwaltung) : List (Branch String) :=
  [⟨"weg-18-1", [verwaltungObliegtSource], v.subject,
      "Die Verwaltung des gemeinschaftlichen Eigentums obliegt der Gemeinschaft der Wohnungseigentümer.",
      v.obliegtGuard, none⟩,
   ⟨"weg-18-2", [verlangenOrdnungsgemaessSource], v.subject,
      "Jeder Wohnungseigentümer kann eine ordnungsmäßige Verwaltung und Benutzung verlangen.",
      v.verlangenGuard, none⟩,
   ⟨"weg-19-1", [beschlussOrdnungsgemaessSource], v.subject,
      "Die Wohnungseigentümer beschließen eine ordnungsmäßige Verwaltung und Benutzung.",
      v.beschlussGuard, none⟩,
   ⟨"weg-19-2", [ausnahmeZertifiziertSource], v.subject,
      "Ausnahmsweise gehört die Bestellung eines zertifizierten Verwalters nicht zur ordnungsmäßigen Verwaltung und Benutzung.",
      v.ausnahmeGuard, none⟩]

/-! ## §§ 20–22 Bauliche Veränderungen, Kosten, Wiederaufbau -/

structure Bau where
  subject : String := "Bauliche Veränderung B1"
  ueberOrdnungsmaessigeErhaltungHinaus : Evidence := .unknown
  beschlossenOderGestattet : Evidence := .unknown
  angemesseneVeraenderung : Evidence := .unknown
  dientEinemListenzweckAbs2 : Evidence := .unknown
  alleBetroffenenEinverstanden : Evidence := .unknown
  betroffeneRechteUeberUnvermeidlichesMass : Evidence := .unknown
  grundlegendUmgestalten : Evidence := .unknown
  unbilligOhneEinverstaendnisBenachteiligt : Evidence := .unknown
  jaStimmen : Nat := 0
  abgegebeneStimmen : Nat := 0
  jaAnteil : Nat := 0
  gesamtAnteil : Nat := 0
  kostenUnverhaeltnismassig : Evidence := .unknown
  zerstoertWert : Nat := 0
  gesamtWert : Nat := 0
  schadenGedeckt : Evidence := .unknown
  deriving Repr

def Bau.begriffGuard (b : Bau) : Guard := .all [
  .check "Die bauliche Veränderung ist bezeichnet" !b.subject.isEmpty,
  fact begriffSource
    "Die Maßnahme geht über die ordnungsmäßige Erhaltung des gemeinschaftlichen Eigentums hinaus"
    b.ueberOrdnungsmaessigeErhaltungHinaus,
  fact begriffSource
    "Die bauliche Veränderung kann beschlossen oder einem Wohnungseigentümer durch Beschluss gestattet werden"
    b.beschlossenOderGestattet]

def Bau.angemessenVerlangenGuard (b : Bau) : Guard := .all [
  .check "Die bauliche Veränderung ist bezeichnet" !b.subject.isEmpty,
  fact angemessenVerlangenSource
    "Es handelt sich um eine angemessene bauliche Veränderung"
    b.angemesseneVeraenderung,
  fact angemessenVerlangenSource
    "Die bauliche Veränderung dient einem Zweck des § 20 Abs. 2 Nr. 1 bis 5"
    b.dientEinemListenzweckAbs2]

def Bau.einverstaendnisGuard (b : Bau) : Guard := .all [
  .check "Die bauliche Veränderung ist bezeichnet" !b.subject.isEmpty,
  fact einverstaendnisAllerSource
    "Alle Wohnungseigentümer, deren Rechte über das unvermeidliche Maß hinaus beeinträchtigt werden, sind einverstanden"
    b.alleBetroffenenEinverstanden,
  fact einverstaendnisAllerSource
    "Mindestens ein betroffener Wohnungseigentümer ist über das bei geordnetem Zusammenleben unvermeidliche Maß hinaus beeinträchtigt"
    b.betroffeneRechteUeberUnvermeidlichesMass]

def Bau.verbotenGuard (b : Bau) : Guard := .all [
  .check "Die bauliche Veränderung ist bezeichnet" !b.subject.isEmpty,
  .any [
    fact verbotenSource
      "Die bauliche Veränderung gestaltet die Wohnanlage grundlegend um"
      b.grundlegendUmgestalten,
    fact verbotenSource
      "Die bauliche Veränderung benachteiligt einen Wohnungseigentümer ohne sein Einverständnis gegenüber anderen unbillig"
      b.unbilligOhneEinverstaendnisBenachteiligt]]

/-- § 21 Abs. 2 Nr. 1: mehr als zwei Drittel der abgegebenen Stimmen
    (`ja * 3 > abgegebene * 2`) und mehr als die Hälfte aller
    Miteigentumsanteile (`jaAnteil * 2 > gesamtAnteil`); das `mehr als` wird
    als Modellprämisse auf beide Teile übertragen (siehe JSON limits).
    Die Unverhältnismäßigkeit der Kosten ist als `Evidence.no` festzustellen
    (hier über `deny`). -/
def Bau.kostenGuard (b : Bau) : Guard := .all [
  .check "Die bauliche Veränderung ist bezeichnet" !b.subject.isEmpty,
  .check "Mehr als zwei Drittel der abgegebenen Stimmen stimmen zu"
    (b.jaStimmen * 3 > b.abgegebeneStimmen * 2),
  .check "Mehr als die Hälfte aller Miteigentumsanteile stimmt zu"
    (b.jaAnteil * 2 > b.gesamtAnteil),
  .deny (fact kostenZweiDrittelSource
    "Die bauliche Veränderung ist mit unverhältnismäßigen Kosten verbunden"
    b.kostenUnverhaeltnismassig)]

/-- § 22: mehr als die Hälfte des Wertes zerstört (`zerstoert * 2 > gesamt`)
    und der Schaden ist nicht gedeckt (`schadenGedeckt = .no`, über `deny`). -/
def Bau.wiederaufbauGuard (b : Bau) : Guard := .all [
  .check "Die bauliche Veränderung ist bezeichnet" !b.subject.isEmpty,
  .check "Das Gebäude ist zu mehr als der Hälfte seines Wertes zerstört"
    (b.zerstoertWert * 2 > b.gesamtWert),
  .deny (fact wiederaufbauSource
    "Der Schaden ist durch eine Versicherung oder in anderer Weise gedeckt"
    b.schadenGedeckt)]

def Bau.findings (b : Bau) : List (Branch String) :=
  [⟨"weg-20-1", [begriffSource], b.subject,
      "Die Maßnahme ist eine bauliche Veränderung und kann beschlossen oder einem Wohnungseigentümer durch Beschluss gestattet werden.",
      b.begriffGuard, none⟩,
   ⟨"weg-20-2", [angemessenVerlangenSource], b.subject,
      "Jeder Wohnungseigentümer kann die angemessene bauliche Veränderung verlangen.",
      b.angemessenVerlangenGuard, none⟩,
   ⟨"weg-20-3", [einverstaendnisAllerSource], b.subject,
      "Dem Wohnungseigentümer ist die bauliche Veränderung auf Verlangen zu gestatten.",
      b.einverstaendnisGuard, none⟩,
   ⟨"weg-20-4", [verbotenSource], b.subject,
      "Die bauliche Veränderung darf nicht beschlossen oder gestattet und nicht verlangt werden.",
      b.verbotenGuard, none⟩,
   ⟨"weg-21-2", [kostenZweiDrittelSource], b.subject,
      "Alle Wohnungseigentümer tragen die Kosten der baulichen Veränderung nach dem Verhältnis ihrer Anteile.",
      b.kostenGuard, none⟩,
   ⟨"weg-22-1", [wiederaufbauSource], b.subject,
      "Der Wiederaufbau kann nicht beschlossen oder verlangt werden.",
      b.wiederaufbauGuard, none⟩]

/-! ## §§ 23–25 Versammlung, Einberufung, Beschlussfassung -/

structure Versammlung where
  subject : String := "Wohnungseigentümerversammlung"
  jaStimmen : Nat := 0
  abgegebeneStimmen : Nat := 0
  jahreVirtuelleVersammlung : Nat := 0
  vergleichbarMitPraesenzversammlung : Evidence := .unknown
  alleZustimmungTextform : Evidence := .unknown
  verstossGegenNichtVerzichtbareRechtsvorschrift : Evidence := .unknown
  versammlungenProJahr : Nat := 0
  verlangendePersonen : Nat := 0
  gesamtPersonen : Nat := 0
  inTextformMitZweckUndGruendenVerlangt : Evidence := .unknown
  wochenFrist : Nat := 0
  dringlicherFall : Evidence := .unknown
  jaStimmenMehrheit : Nat := 0
  neinStimmen : Nat := 0
  jederEigentuemerHatEineStimme : Evidence := .unknown
  deriving Repr

/-- § 23 Abs. 1a: mindestens drei Viertel der abgegebenen Stimmen
    (`ja * 4 >= abgegebene * 3`) und ein Zeitraum von längstens drei Jahren. -/
def Versammlung.virtuellGuard (v : Versammlung) : Guard := .all [
  .check "Die Wohnungseigentümerversammlung ist bezeichnet" !v.subject.isEmpty,
  .check "Mindestens drei Viertel der abgegebenen Stimmen stimmen zu"
    (v.jaStimmen * 4 >= v.abgegebeneStimmen * 3),
  .check "Der Zeitraum beträgt längstens drei Jahre" (v.jahreVirtuelleVersammlung <= 3),
  fact virtuellSource
    "Die virtuelle Wohnungseigentümerversammlung ist hinsichtlich der Teilnahme und Rechteausübung mit einer Präsenzversammlung vergleichbar"
    v.vergleichbarMitPraesenzversammlung]

def Versammlung.ohneVersammlungGuard (v : Versammlung) : Guard := .all [
  .check "Die Wohnungseigentümerversammlung ist bezeichnet" !v.subject.isEmpty,
  fact ohneVersammlungSource
    "Alle Wohnungseigentümer erklären ihre Zustimmung zu dem Beschluss in Textform"
    v.alleZustimmungTextform]

def Versammlung.nichtigkeitGuard (v : Versammlung) : Guard := .all [
  .check "Der Beschluss ist bezeichnet" !v.subject.isEmpty,
  fact nichtigkeitSource
    "Der Beschluss verstößt gegen eine Rechtsvorschrift, auf deren Einhaltung rechtswirksam nicht verzichtet werden kann"
    v.verstossGegenNichtVerzichtbareRechtsvorschrift]

def Versammlung.jaehrlichGuard (v : Versammlung) : Guard := .all [
  .check "Die Wohnungseigentümerversammlung ist bezeichnet" !v.subject.isEmpty,
  .check "Die Versammlung wird mindestens einmal im Jahr einberufen"
    (v.versammlungenProJahr >= 1)]

def Versammlung.viertelVerlangenGuard (v : Versammlung) : Guard := .all [
  .check "Die Wohnungseigentümerversammlung ist bezeichnet" !v.subject.isEmpty,
  .check "Mehr als ein Viertel der Wohnungseigentümer verlangt die Einberufung"
    (v.verlangendePersonen * 4 > v.gesamtPersonen),
  fact viertelVerlangenSource
    "Die Einberufung wird in Textform unter Angabe des Zwecks und der Gründe verlangt"
    v.inTextformMitZweckUndGruendenVerlangt]

def Versammlung.fristGuard (v : Versammlung) : Guard := .all [
  .check "Die Wohnungseigentümerversammlung ist bezeichnet" !v.subject.isEmpty,
  .any [
    .check "Die Einberufungsfrist beträgt mindestens drei Wochen" (v.wochenFrist >= 3),
    fact fristSource
      "Es liegt ein Fall besonderer Dringlichkeit vor"
      v.dringlicherFall]]

/-- § 25 Abs. 1: Mehrheit der abgegebenen Stimmen als `ja > nein`;
    modelliert wird, dass die abgegebenen Stimmen `ja + nein` sind
    (siehe JSON limits). -/
def Versammlung.mehrheitGuard (v : Versammlung) : Guard := .all [
  .check "Die Wohnungseigentümerversammlung ist bezeichnet" !v.subject.isEmpty,
  .check "Die Ja-Stimmen sind mehr als die Nein-Stimmen"
    (v.jaStimmenMehrheit > v.neinStimmen)]

def Versammlung.eineStimmeGuard (v : Versammlung) : Guard := .all [
  .check "Die Wohnungseigentümerversammlung ist bezeichnet" !v.subject.isEmpty,
  fact eineStimmeSource
    "Jeder Wohnungseigentümer hat eine Stimme"
    v.jederEigentuemerHatEineStimme]

def Versammlung.findings (v : Versammlung) : List (Branch String) :=
  [⟨"weg-23-1a", [virtuellSource], v.subject,
      "Die Wohnungseigentümer können eine virtuelle Wohnungseigentümerversammlung beschließen.",
      v.virtuellGuard, none⟩,
   ⟨"weg-23-3", [ohneVersammlungSource], v.subject,
      "Der Beschluss ist auch ohne Versammlung gültig.",
      v.ohneVersammlungGuard, none⟩,
   ⟨"weg-23-4", [nichtigkeitSource], v.subject,
      "Der Beschluss ist nichtig.",
      v.nichtigkeitGuard, none⟩,
   ⟨"weg-24-1", [jaehrlichSource], v.subject,
      "Die Versammlung ist mindestens einmal im Jahr einzuberufen.",
      v.jaehrlichGuard, none⟩,
   ⟨"weg-24-2", [viertelVerlangenSource], v.subject,
      "Die Versammlung ist einzuberufen.",
      v.viertelVerlangenGuard, none⟩,
   ⟨"weg-24-4", [fristSource], v.subject,
      "Die Einberufungsfrist genügt § 24 Abs. 4 Satz 2.",
      v.fristGuard, none⟩,
   ⟨"weg-25-1", [mehrheitSource], v.subject,
      "Der Beschluss ist mit Mehrheit der abgegebenen Stimmen gefasst.",
      v.mehrheitGuard, none⟩,
   ⟨"weg-25-2", [eineStimmeSource], v.subject,
      "Jeder Wohnungseigentümer hat eine Stimme.",
      v.eineStimmeGuard, none⟩]

namespace Examples

def verwaltungOK : Verwaltung := {
  subject := "Wohnungseigentümergemeinschaft G"
  verwaltungObliegtGemeinschaft := .yes
  verlangtOrdnungsgemaesseVerwaltung := .yes
  entsprichtBilligemErmessenUndRegeln := .yes
  nichtDurchVereinbarungGeregelt := .yes
  ordnungsgemaesseVerwaltungBeschlossen := .yes
  sondereigentumsrechte := 12
  gesamtPersonen := 10
  verlangendePersonen := 5
  eigentuemerZumVerwalterBestellt := .no }

def verwaltungNichtOrdnungsgemaess : Verwaltung :=
  { verwaltungOK with entsprichtBilligemErmessenUndRegeln := .no, nichtDurchVereinbarungGeregelt := .no, ordnungsgemaesseVerwaltungBeschlossen := .no }

def ausnahme8 : Verwaltung :=
  { verwaltungOK with sondereigentumsrechte := 8, gesamtPersonen := 4, verlangendePersonen := 1, eigentuemerZumVerwalterBestellt := .yes }

def ausnahme9 : Verwaltung := { ausnahme8 with sondereigentumsrechte := 9 }

def ausnahmeExaktDrittel : Verwaltung := { ausnahme8 with gesamtPersonen := 3 }

theorem verwaltungCases :
    verwaltungOK.obliegtGuard.established ∧
    verwaltungOK.verlangenGuard.established ∧
    verwaltungNichtOrdnungsgemaess.verlangenGuard.established false ∧
    verwaltungOK.beschlussGuard.established ∧
    verwaltungNichtOrdnungsgemaess.beschlussGuard.established false := by decide

theorem ausnahmeCases :
    ausnahme8.ausnahmeGuard.established ∧
    ausnahme9.ausnahmeGuard.established false ∧
    ausnahmeExaktDrittel.ausnahmeGuard.established false ∧
    ({ ausnahme8 with eigentuemerZumVerwalterBestellt := .no } : Verwaltung).ausnahmeGuard.established false := by decide

def bauOK : Bau := {
  subject := "Bauliche Veränderung B1"
  ueberOrdnungsmaessigeErhaltungHinaus := .yes
  beschlossenOderGestattet := .yes
  angemesseneVeraenderung := .yes
  dientEinemListenzweckAbs2 := .yes
  alleBetroffenenEinverstanden := .yes
  betroffeneRechteUeberUnvermeidlichesMass := .yes
  grundlegendUmgestalten := .no
  unbilligOhneEinverstaendnisBenachteiligt := .no
  jaStimmen := 7
  abgegebeneStimmen := 9
  jaAnteil := 3
  gesamtAnteil := 5
  kostenUnverhaeltnismassig := .no
  zerstoertWert := 3
  gesamtWert := 5
  schadenGedeckt := .no }

theorem baulicheVeraenderungCases :
    bauOK.begriffGuard.established ∧
    ({ bauOK with ueberOrdnungsmaessigeErhaltungHinaus := .no } : Bau).begriffGuard.established false ∧
    bauOK.angemessenVerlangenGuard.established ∧
    ({ bauOK with angemesseneVeraenderung := .no } : Bau).angemessenVerlangenGuard.established false ∧
    bauOK.einverstaendnisGuard.established ∧
    ({ bauOK with alleBetroffenenEinverstanden := .no } : Bau).einverstaendnisGuard.established false := by decide

theorem verbotenCases :
    ({ bauOK with grundlegendUmgestalten := .yes } : Bau).verbotenGuard.established ∧
    ({ bauOK with unbilligOhneEinverstaendnisBenachteiligt := .yes } : Bau).verbotenGuard.established ∧
    bauOK.verbotenGuard.established false := by decide

theorem kostenCases :
    bauOK.kostenGuard.established ∧
    ({ bauOK with jaStimmen := 2, abgegebeneStimmen := 3 } : Bau).kostenGuard.established false ∧
    ({ bauOK with jaAnteil := 1, gesamtAnteil := 2 } : Bau).kostenGuard.established false ∧
    ({ bauOK with kostenUnverhaeltnismassig := .yes } : Bau).kostenGuard.established false := by decide

theorem wiederaufbauCases :
    bauOK.wiederaufbauGuard.established ∧
    ({ bauOK with zerstoertWert := 1, gesamtWert := 2 } : Bau).wiederaufbauGuard.established false ∧
    ({ bauOK with schadenGedeckt := .yes } : Bau).wiederaufbauGuard.established false := by decide

def versammlungOK : Versammlung := {
  subject := "Wohnungseigentümerversammlung"
  jaStimmen := 3
  abgegebeneStimmen := 4
  jahreVirtuelleVersammlung := 3
  vergleichbarMitPraesenzversammlung := .yes
  alleZustimmungTextform := .yes
  verstossGegenNichtVerzichtbareRechtsvorschrift := .no
  versammlungenProJahr := 1
  verlangendePersonen := 2
  gesamtPersonen := 7
  inTextformMitZweckUndGruendenVerlangt := .yes
  wochenFrist := 3
  dringlicherFall := .no
  jaStimmenMehrheit := 3
  neinStimmen := 2
  jederEigentuemerHatEineStimme := .yes }

theorem virtuelleCases :
    versammlungOK.virtuellGuard.established ∧
    ({ versammlungOK with jahreVirtuelleVersammlung := 4 } : Versammlung).virtuellGuard.established false ∧
    ({ versammlungOK with jaStimmen := 2 } : Versammlung).virtuellGuard.established false ∧
    ({ versammlungOK with vergleichbarMitPraesenzversammlung := .no } : Versammlung).virtuellGuard.established false := by decide

theorem versammlungBeschlussCases :
    versammlungOK.ohneVersammlungGuard.established ∧
    ({ versammlungOK with alleZustimmungTextform := .no } : Versammlung).ohneVersammlungGuard.established false ∧
    ({ versammlungOK with verstossGegenNichtVerzichtbareRechtsvorschrift := .yes } : Versammlung).nichtigkeitGuard.established ∧
    versammlungOK.nichtigkeitGuard.established false := by decide

theorem einberufungCases :
    versammlungOK.jaehrlichGuard.established ∧
    ({ versammlungOK with versammlungenProJahr := 0 } : Versammlung).jaehrlichGuard.established false ∧
    versammlungOK.viertelVerlangenGuard.established ∧
    ({ versammlungOK with verlangendePersonen := 1, gesamtPersonen := 4 } : Versammlung).viertelVerlangenGuard.established false ∧
    ({ versammlungOK with inTextformMitZweckUndGruendenVerlangt := .no } : Versammlung).viertelVerlangenGuard.established false := by decide

theorem fristCases :
    versammlungOK.fristGuard.established ∧
    ({ versammlungOK with wochenFrist := 2 } : Versammlung).fristGuard.established false ∧
    ({ versammlungOK with wochenFrist := 2, dringlicherFall := .yes } : Versammlung).fristGuard.established := by decide

theorem abstimmungCases :
    versammlungOK.mehrheitGuard.established ∧
    ({ versammlungOK with jaStimmenMehrheit := 2, neinStimmen := 2 } : Versammlung).mehrheitGuard.established false ∧
    versammlungOK.eineStimmeGuard.established ∧
    ({ versammlungOK with jederEigentuemerHatEineStimme := .no } : Versammlung).eineStimmeGuard.established false := by decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"weg-" ++ id, description, findings, none, [], []⟩

def cases : List PackageCase := [
  demo "18-1-verwaltung-obliegt" "Die Verwaltung obliegt der Gemeinschaft; eine ordnungsmäßige Verwaltung wird verlangt und beschlossen."
    verwaltungOK.findings,
  demo "18-2-nicht-ordnungsmaessig" "Die verlangte Verwaltung entspricht nicht billigem Ermessen; die Verwaltung ist durch Vereinbarung geregelt."
    verwaltungNichtOrdnungsgemaess.findings,
  demo "19-2-ausnahme-acht-rechte" "Acht Sondereigentumsrechte, ein Eigentümer ist Verwalter, einer von vier verlangt einen zertifizierten Verwalter."
    ausnahme8.findings,
  demo "19-2-ausnahme-neun-rechte" "Neun Sondereigentumsrechte: die Ausnahme des § 19 Abs. 2 Nr. 6 greift nicht."
    ausnahme9.findings,
  demo "19-2-ausnahme-exakt-ein-drittel" "Genau ein Drittel verlangt einen zertifizierten Verwalter: weniger als ein Drittel liegt nicht vor."
    ausnahmeExaktDrittel.findings,
  demo "20-bauliche-veraenderung-ok" "Angemessene bauliche Veränderung mit Einverständnis aller Betroffenen; mehr als zwei Drittel und mehr als die Hälfte stimmen zu; mehr als die Hälfte des Gebäudes ist ungedeckt zerstört."
    bauOK.findings,
  demo "20-2-nicht-angemessen" "Die bauliche Veränderung ist nicht angemessen."
    ({ bauOK with angemesseneVeraenderung := .no } : Bau).findings,
  demo "20-3-nicht-einverstanden" "Nicht alle betroffenen Wohnungseigentümer sind einverstanden."
    ({ bauOK with alleBetroffenenEinverstanden := .no } : Bau).findings,
  demo "20-4-grundlegend-verboten" "Die bauliche Veränderung gestaltet die Wohnanlage grundlegend um."
    ({ bauOK with grundlegendUmgestalten := .yes } : Bau).findings,
  demo "21-2-exakt-zwei-drittel" "Genau zwei Drittel der abgegebenen Stimmen stimmen zu: mehr als zwei Drittel liegt nicht vor."
    ({ bauOK with jaStimmen := 2, abgegebeneStimmen := 3 } : Bau).findings,
  demo "21-2-exakt-haelfte-anteile" "Genau die Hälfte der Miteigentumsanteile stimmt zu: mehr als die Hälfte liegt nicht vor."
    ({ bauOK with jaAnteil := 1, gesamtAnteil := 2 } : Bau).findings,
  demo "22-exakt-haelfte-zerstoert" "Genau die Hälfte des Gebäudewertes ist zerstört: mehr als die Hälfte liegt nicht vor."
    ({ bauOK with zerstoertWert := 1, gesamtWert := 2 } : Bau).findings,
  demo "22-schaden-gedeckt" "Der Schaden ist durch eine Versicherung gedeckt."
    ({ bauOK with schadenGedeckt := .yes } : Bau).findings,
  demo "23-1a-virtuell" "Drei Viertel der Stimmen beschließen eine virtuelle Versammlung für drei Jahre."
    versammlungOK.findings,
  demo "23-1a-zeitraum-vier-jahre" "Der Zeitraum der virtuellen Versammlung beträgt vier Jahre."
    ({ versammlungOK with jahreVirtuelleVersammlung := 4 } : Versammlung).findings,
  demo "23-3-nicht-alle-zustimmung" "Nicht alle Wohnungseigentümer stimmen dem Beschluss in Textform zu."
    ({ versammlungOK with alleZustimmungTextform := .no } : Versammlung).findings,
  demo "23-4-nichtig" "Der Beschluss verstößt gegen eine Rechtsvorschrift, auf deren Einhaltung nicht verzichtet werden kann."
    ({ versammlungOK with verstossGegenNichtVerzichtbareRechtsvorschrift := .yes } : Versammlung).findings,
  demo "24-1-keine-versammlung" "In diesem Jahr wird keine Versammlung einberufen."
    ({ versammlungOK with versammlungenProJahr := 0 } : Versammlung).findings,
  demo "24-2-exakt-ein-viertel" "Genau ein Viertel verlangt die Einberufung: mehr als ein Viertel liegt nicht vor."
    ({ versammlungOK with verlangendePersonen := 1, gesamtPersonen := 4 } : Versammlung).findings,
  demo "24-4-zwei-wochen" "Die Einberufungsfrist beträgt zwei Wochen; besondere Dringlichkeit liegt nicht vor."
    ({ versammlungOK with wochenFrist := 2 } : Versammlung).findings,
  demo "24-4-zwei-wochen-dringlich" "Die Einberufungsfrist beträgt zwei Wochen, aber ein Fall besonderer Dringlichkeit liegt vor."
    ({ versammlungOK with wochenFrist := 2, dringlicherFall := .yes } : Versammlung).findings,
  demo "25-1-stimmengleichheit" "Ja- und Nein-Stimmen sind gleich."
    ({ versammlungOK with jaStimmenMehrheit := 2, neinStimmen := 2 } : Versammlung).findings,
  demo "25-2-nicht-jeder-eine-stimme" "Festgestellt ist, dass nicht jeder Wohnungseigentümer eine Stimme hat."
    ({ versammlungOK with jederEigentuemerHatEineStimme := .no } : Versammlung).findings,
  demo "24-2-mehr-als-viertel" "Zwei von sieben Wohnungseigentümern verlangen die Einberufung in Textform."
    versammlungOK.findings
]

end Examples

def package : Package :=
  ⟨"versammlung-beschluesse",
    "Versammlung und Beschlussfassung der Wohnungseigentümer (§§ 18–25 WEG)",
    Examples.cases⟩

end GermanLegalLean.WEG.VersammlungBeschluesse
