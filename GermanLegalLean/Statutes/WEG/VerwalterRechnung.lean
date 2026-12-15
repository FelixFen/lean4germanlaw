import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.WEG.VerwalterRechnung

open BGB (Branch Package PackageCase)

abbrev bestellungSource := "weg.26.1.bestellung-und-abberufung-beschliessen"
abbrev fuenfJahreSource := "weg.26.2.bestellung-hoechstens-fuenf-jahre"
abbrev ersteBestellungSource := "weg.26.2.erste-bestellung-hoechstens-drei-jahre"
abbrev wiederbestellungSource := "weg.26.2.wiederbestellung-fruehestens-ein-jahr-vor-ablauf"
abbrev abberufungSource := "weg.26.3.jederzeit-abberufbar"
abbrev vertragsendeSource := "weg.26.3.vertrag-endet-sechs-monate-nach-abberufung"
abbrev zertifiziertSource := "weg.26a.1.zertifizierter-verwalter-durch-pruefung"
abbrev untergeordnetSource := "weg.27.1.verwalter-untergeordnete-bedeutung"
abbrev fristSource := "weg.27.1.verwalter-fristwahrung-oder-nachteilsabwendung"
abbrev wirtschaftsplanSource := "weg.28.1.wirtschaftsplan-fuer-ein-kalenderjahr"
abbrev jahresabrechnungSource := "weg.28.2.jahresabrechnung-nach-ablauf-des-kalenderjahres"
abbrev vermoegensberichtSource := "weg.28.4.vermoegensbericht-nach-ablauf-eines-kalenderjahres"
abbrev beiratSource := "weg.29.2.beirat-unterstuetzt-und-ueberwacht-verwalter"
abbrev beiratHaftungSource := "weg.29.3.unentgeltlich-nur-vorsatz-und-grobe-fahrlaessigkeit"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]

/-- Bestellung des Verwalters (§ 26 Abs. 1, 2). Die Abstände zur Wiederbestellung
    sind als Nat-Felder festgestellt: `monateVorAblauf <= 12` und
    `jahreVorAblauf <= 1` bedeuten, dass der Beschluss frühestens ein Jahr vor
    Ablauf gefasst wird; 13 Monate vor Ablauf sind zu früh. -/
structure Appointment where
  subject : String := "Verwalter V"
  bestelljahre : Nat := 3
  ersteBestellung : Bool := false
  ownersResolved : Evidence := .unknown
  wiederholung : Bool := false
  monateVorAblauf : Nat := 12
  jahreVorAblauf : Nat := 1
  renewedResolved : Evidence := .unknown
  deriving Repr

def Appointment.eigentuemerBeschliessen (a : Appointment) : Guard := .all [
  .check "Der Verwalter ist bezeichnet" !a.subject.isEmpty,
  fact bestellungSource "Die Wohnungseigentümer beschließen über die Bestellung und Abberufung des Verwalters"
    a.ownersResolved]

def Appointment.hoechstensFuenfJahre (a : Appointment) : Guard := .all [
  .check "Der Verwalter ist bezeichnet" !a.subject.isEmpty,
  .check "Die Bestellung wird auf höchstens fünf Jahre vorgenommen" (decide (a.bestelljahre <= 5))]

def Appointment.ersteBestellungHoechstensDreiJahre (a : Appointment) : Guard := .all [
  .check "Der Verwalter ist bezeichnet" !a.subject.isEmpty,
  .check "Die erste Bestellung wird auf höchstens drei Jahre vorgenommen"
    (!a.ersteBestellung || decide (a.bestelljahre <= 3))]

def Appointment.wiederbestellungRechtzeitig (a : Appointment) : Guard := .all [
  .check "Der Verwalter ist bezeichnet" !a.subject.isEmpty,
  fact wiederbestellungSource "Die wiederholte Bestellung bedarf eines erneuten Beschlusses der Wohnungseigentümer"
    a.renewedResolved,
  .check "Der Beschluss wird frühestens ein Jahr vor Ablauf der Bestellungszeit gefasst"
    (!a.wiederholung || (decide (a.monateVorAblauf <= 12) && decide (a.jahreVorAblauf <= 1)))]

def Appointment.findings (a : Appointment) : List (Branch String) :=
  [⟨"weg-26-1-bestellung-und-abberufung", [bestellungSource], a.subject,
      "Die Wohnungseigentümer beschließen über die Bestellung und Abberufung des Verwalters",
      a.eigentuemerBeschliessen, none⟩,
   ⟨"weg-26-2-fuenf-jahre", [fuenfJahreSource], a.subject,
      "Die Bestellung kann auf höchstens fünf Jahre vorgenommen werden",
      a.hoechstensFuenfJahre, none⟩,
   ⟨"weg-26-2-erste-bestellung", [ersteBestellungSource, fuenfJahreSource], a.subject,
      "Die erste Bestellung nach der Begründung von Wohnungseigentum kann auf höchstens drei Jahre vorgenommen werden",
      a.ersteBestellungHoechstensDreiJahre, none⟩,
   ⟨"weg-26-2-wiederbestellung", [wiederbestellungSource], a.subject,
      "Die wiederholte Bestellung bedarf eines erneuten Beschlusses, der frühestens ein Jahr vor Ablauf der Bestellungszeit gefasst werden kann",
      a.wiederbestellungRechtzeitig, none⟩]

/-- Abberufung und Vertragsende (§ 26 Abs. 3). -/
structure Recall where
  subject : String := "Verwalter V"
  istVerwalter : Evidence := .unknown
  monateNachAbberufung : Nat := 6
  deriving Repr

def Recall.jederzeitAbberufbar (r : Recall) : Guard := .all [
  .check "Der Verwalter ist bezeichnet" !r.subject.isEmpty,
  fact abberufungSource "Die bezeichnete Person ist Verwalter" r.istVerwalter]

def Recall.vertragEndetNachAbberufung (r : Recall) : Guard := .all [
  .check "Der Verwalter ist bezeichnet" !r.subject.isEmpty,
  .check "Der Vertrag endet spätestens sechs Monate nach der Abberufung"
    (decide (r.monateNachAbberufung <= 6))]

def Recall.findings (r : Recall) : List (Branch String) :=
  [⟨"weg-26-3-jederzeit-abberufbar", [abberufungSource], r.subject,
      "Der Verwalter kann jederzeit abberufen werden", r.jederzeitAbberufbar, none⟩,
   ⟨"weg-26-3-vertrag-ende", [vertragsendeSource, abberufungSource], r.subject,
      "Ein Vertrag mit dem Verwalter endet spätestens sechs Monate nach dessen Abberufung",
      r.vertragEndetNachAbberufung, none⟩]

/-- Zertifizierter Verwalter (§ 26a Abs. 1). -/
structure Certified where
  subject : String := "Verwalterin V"
  pruefungNachgewiesen : Evidence := .unknown
  kenntnisseNachgewiesen : Evidence := .unknown
  deriving Repr

def Certified.zertifiziert (c : Certified) : Guard := .all [
  .check "Die Person ist bezeichnet" !c.subject.isEmpty,
  fact zertifiziertSource "Die Prüfung vor einer Industrie- und Handelskammer ist nachgewiesen"
    c.pruefungNachgewiesen,
  fact zertifiziertSource "Die notwendigen rechtlichen, kaufmännischen und technischen Kenntnisse sind nachgewiesen"
    c.kenntnisseNachgewiesen]

def Certified.findings (c : Certified) : List (Branch String) :=
  [⟨"weg-26a-1-zertifiziert", [zertifiziertSource], c.subject,
      "Als zertifizierter Verwalter darf sich bezeichnen, wer die Prüfung vor einer Industrie- und Handelskammer nachgewiesen hat",
      c.zertifiziert, none⟩]

/-- Maßnahmen des Verwalters (§ 27 Abs. 1). -/
structure Measure where
  subject : String := "Maßnahme M"
  ordnungsmaessig : Evidence := .unknown
  untergeordnetEv : Evidence := .unknown
  erheblicheVerpflichtungen : Evidence := .unknown
  fristOderNachteilEv : Evidence := .unknown
  deriving Repr

def Measure.untergeordnet (m : Measure) : Guard := .all [
  .check "Die Maßnahme ist bezeichnet" !m.subject.isEmpty,
  fact untergeordnetSource "Die Maßnahme ordnungsmäßiger Verwaltung ist festgestellt" m.ordnungsmaessig,
  fact untergeordnetSource "Die Maßnahme hat untergeordnete Bedeutung" m.untergeordnetEv,
  .deny (fact untergeordnetSource "Die Maßnahme führt zu erheblichen Verpflichtungen"
    m.erheblicheVerpflichtungen)]

def Measure.fristOderNachteil (m : Measure) : Guard := .all [
  .check "Die Maßnahme ist bezeichnet" !m.subject.isEmpty,
  fact fristSource "Die Maßnahme ordnungsmäßiger Verwaltung ist festgestellt" m.ordnungsmaessig,
  fact fristSource "Die Maßnahme ist zur Wahrung einer Frist oder zur Abwendung eines Nachteils erforderlich"
    m.fristOderNachteilEv]

def Measure.findings (m : Measure) : List (Branch String) :=
  [⟨"weg-27-1-untergeordnet", [untergeordnetSource], m.subject,
      "Der Verwalter ist zu Maßnahmen ordnungsmäßiger Verwaltung verpflichtet und berechtigt, die untergeordnete Bedeutung haben und nicht zu erheblichen Verpflichtungen führen",
      m.untergeordnet, none⟩,
   ⟨"weg-27-1-frist-nachteil", [fristSource], m.subject,
      "Der Verwalter ist zu Maßnahmen berechtigt und verpflichtet, die zur Wahrung einer Frist oder zur Abwendung eines Nachteils erforderlich sind",
      m.fristOderNachteil, none⟩]

/-- Wirtschaftsplan, Jahresabrechnung und Vermögensbericht (§ 28).
    Kalenderjahre sind Nat-Indizes; die Gleichheit des betroffenen Jahres mit dem
    Bezugs- beziehungsweise abgelaufenen Kalenderjahr ist eine Nat-Prüfung. -/
structure Accounting where
  subject : String := "Gemeinschaft G"
  planKalenderjahr : Nat := 2026
  bezugsKalenderjahr : Nat := 2026
  planAufgestellt : Evidence := .unknown
  abrechnungKalenderjahr : Nat := 2026
  abgelaufenKalenderjahr : Nat := 2026
  abrechnungAufgestellt : Evidence := .unknown
  vermoegensKalenderjahr : Nat := 2026
  vermoegensErstellt : Evidence := .unknown
  vermoegensZugestellt : Evidence := .unknown
  deriving Repr

def Accounting.wirtschaftsplanKalenderjahr (a : Accounting) : Guard := .all [
  .check "Die Gemeinschaft ist bezeichnet" !a.subject.isEmpty,
  .check "Der Wirtschaftsplan gilt jeweils für ein Kalenderjahr"
    (decide (a.planKalenderjahr = a.bezugsKalenderjahr)),
  fact wirtschaftsplanSource "Der Verwalter hat einen Wirtschaftsplan aufgestellt" a.planAufgestellt]

def Accounting.jahresabrechnungNachAblauf (a : Accounting) : Guard := .all [
  .check "Die Gemeinschaft ist bezeichnet" !a.subject.isEmpty,
  .check "Die Jahresabrechnung erfolgt nach Ablauf des Kalenderjahres"
    (decide (a.abrechnungKalenderjahr = a.abgelaufenKalenderjahr)),
  fact jahresabrechnungSource "Der Verwalter hat eine Abrechnung über den Wirtschaftsplan (Jahresabrechnung) aufgestellt"
    a.abrechnungAufgestellt]

def Accounting.vermoegensberichtNachAblauf (a : Accounting) : Guard := .all [
  .check "Die Gemeinschaft ist bezeichnet" !a.subject.isEmpty,
  .check "Der Vermögensbericht erfolgt nach Ablauf eines Kalenderjahres"
    (decide (a.vermoegensKalenderjahr = a.abgelaufenKalenderjahr)),
  fact vermoegensberichtSource "Der Verwalter hat einen Vermögensbericht erstellt" a.vermoegensErstellt,
  fact vermoegensberichtSource "Der Vermögensbericht ist jedem Wohnungseigentümer zur Verfügung gestellt"
    a.vermoegensZugestellt]

def Accounting.findings (a : Accounting) : List (Branch String) :=
  [⟨"weg-28-1-wirtschaftsplan", [wirtschaftsplanSource], a.subject,
      "Der Verwalter hat jeweils für ein Kalenderjahr einen Wirtschaftsplan aufzustellen",
      a.wirtschaftsplanKalenderjahr, none⟩,
   ⟨"weg-28-2-jahresabrechnung", [jahresabrechnungSource], a.subject,
      "Nach Ablauf des Kalenderjahres hat der Verwalter eine Jahresabrechnung aufzustellen",
      a.jahresabrechnungNachAblauf, none⟩,
   ⟨"weg-28-4-vermoegensbericht", [vermoegensberichtSource], a.subject,
      "Der Verwalter hat nach Ablauf eines Kalenderjahres einen Vermögensbericht zu erstellen",
      a.vermoegensberichtNachAblauf, none⟩]

/-- Verwaltungsbeirat (§ 29 Abs. 2, 3). -/
structure Board where
  subject : String := "Verwaltungsbeirat B"
  unterstuetztUeberwachtEv : Evidence := .unknown
  unentgeltlich : Evidence := .unknown
  deriving Repr

def Board.unterstuetztUeberwacht (b : Board) : Guard := .all [
  .check "Der Verwaltungsbeirat ist bezeichnet" !b.subject.isEmpty,
  fact beiratSource "Der Verwaltungsbeirat unterstützt und überwacht den Verwalter bei der Durchführung seiner Aufgaben"
    b.unterstuetztUeberwachtEv]

def Board.unentgeltlicheHaftung (b : Board) : Guard := .all [
  .check "Der Verwaltungsbeirat ist bezeichnet" !b.subject.isEmpty,
  fact beiratHaftungSource "Die Mitglieder des Verwaltungsbeirats sind unentgeltlich tätig" b.unentgeltlich]

def Board.findings (b : Board) : List (Branch String) :=
  [⟨"weg-29-2-beirat-aufgaben", [beiratSource], b.subject,
      "Der Verwaltungsbeirat unterstützt und überwacht den Verwalter bei der Durchführung seiner Aufgaben",
      b.unterstuetztUeberwacht, none⟩,
   ⟨"weg-29-3-unentgeltlich-haftung", [beiratHaftungSource], b.subject,
      "Sind Mitglieder des Verwaltungsbeirats unentgeltlich tätig, haben sie nur Vorsatz und grobe Fahrlässigkeit zu vertreten",
      b.unentgeltlicheHaftung, none⟩]

namespace Examples

def appointmentOk : Appointment :=
  ⟨"Verwalter V", 5, false, .yes, true, 12, 1, .yes⟩

def appointmentFirstThree : Appointment :=
  { appointmentOk with bestelljahre := 3, ersteBestellung := true }

def appointmentFirstFour : Appointment :=
  { appointmentOk with bestelljahre := 4, ersteBestellung := true }

def appointmentSixYears : Appointment :=
  { appointmentOk with bestelljahre := 6 }

def appointmentEarlyRenewal : Appointment :=
  { appointmentOk with monateVorAblauf := 13 }

def recallOk : Recall := ⟨"Verwalter V", .yes, 6⟩

def recallSevenMonths : Recall := { recallOk with monateNachAbberufung := 7 }

def certifiedOk : Certified := ⟨"Verwalterin V", .yes, .yes⟩

def measureMinor : Measure := ⟨"Kleinreparatur M", .yes, .yes, .no, .no⟩

def measureFrist : Measure := ⟨"Fristmaßnahme F", .yes, .no, .no, .yes⟩

def measureErheblich : Measure := ⟨"Großauftrag G", .yes, .yes, .yes, .no⟩

def accountingOk : Accounting :=
  ⟨"Gemeinschaft G", 2026, 2026, .yes, 2026, 2026, .yes, 2026, .yes, .yes⟩

def boardOk : Board := ⟨"Verwaltungsbeirat B", .yes, .yes⟩

theorem eigentuemer_beschliessen_und_fuenf_jahre_grenze :
    appointmentOk.eigentuemerBeschliessen.established ∧
    appointmentOk.hoechstensFuenfJahre.established ∧
    ({ appointmentOk with ownersResolved := .no } : Appointment).eigentuemerBeschliessen.established false ∧
    appointmentSixYears.hoechstensFuenfJahre.established false := by decide

theorem erste_bestellung_drei_jahre_grenze :
    appointmentFirstThree.ersteBestellungHoechstensDreiJahre.established ∧
    appointmentFirstFour.ersteBestellungHoechstensDreiJahre.established false ∧
    appointmentFirstFour.hoechstensFuenfJahre.established := by decide

theorem wiederbestellung_fruehestens_ein_jahr_vor_ablauf :
    appointmentOk.wiederbestellungRechtzeitig.established ∧
    appointmentEarlyRenewal.wiederbestellungRechtzeitig.established false ∧
    ({ appointmentOk with monateVorAblauf := 6, jahreVorAblauf := 0 } : Appointment).wiederbestellungRechtzeitig.established := by decide

theorem abberufung_jederzeit_und_vertrag_sechs_monate :
    recallOk.jederzeitAbberufbar.established ∧
    recallOk.vertragEndetNachAbberufung.established ∧
    recallSevenMonths.vertragEndetNachAbberufung.established false ∧
    recallSevenMonths.jederzeitAbberufbar.established := by decide

theorem zertifizierter_verwalter_durch_pruefung :
    certifiedOk.zertifiziert.established ∧
    ({ certifiedOk with pruefungNachgewiesen := .no } : Certified).zertifiziert.established false := by decide

theorem verwalter_massnahmen_grenzen :
    measureMinor.untergeordnet.established ∧
    measureErheblich.untergeordnet.established false ∧
    measureErheblich.fristOderNachteil.established false ∧
    measureFrist.fristOderNachteil.established := by decide

theorem rechnung_kalenderjahre :
    accountingOk.wirtschaftsplanKalenderjahr.established ∧
    accountingOk.jahresabrechnungNachAblauf.established ∧
    accountingOk.vermoegensberichtNachAblauf.established ∧
    ({ accountingOk with planKalenderjahr := 2027 } : Accounting).wirtschaftsplanKalenderjahr.established false ∧
    ({ accountingOk with abrechnungKalenderjahr := 2025 } : Accounting).jahresabrechnungNachAblauf.established false := by decide

theorem beirat_aufgaben_und_haftung :
    boardOk.unterstuetztUeberwacht.established ∧
    boardOk.unentgeltlicheHaftung.established ∧
    ({ boardOk with unentgeltlich := .no } : Board).unentgeltlicheHaftung.established false := by decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"weg-" ++ id, description, findings, none, [], []⟩

def cases : List PackageCase := [
  demo "26-bestellung-5-jahre" "Die Wohnungseigentümer bestellen den Verwalter für fünf Jahre und beschließen die Wiederbestellung zwölf Monate vor Ablauf."
    appointmentOk.findings,
  demo "26-bestellung-6-jahre" "Die Bestellung wird für sechs Jahre vorgenommen."
    appointmentSixYears.findings,
  demo "26-erste-bestellung-3-jahre" "Die erste Bestellung nach der Begründung von Wohnungseigentum wird für drei Jahre vorgenommen."
    appointmentFirstThree.findings,
  demo "26-erste-bestellung-4-jahre" "Die erste Bestellung wird für vier Jahre vorgenommen."
    appointmentFirstFour.findings,
  demo "26-wiederbestellung-12-monate" "Der Beschluss über die wiederholte Bestellung wird zwölf Monate vor Ablauf gefasst."
    appointmentOk.findings,
  demo "26-wiederbestellung-13-monate" "Der Beschluss über die wiederholte Bestellung wird dreizehn Monate vor Ablauf, also zu früh, gefasst."
    appointmentEarlyRenewal.findings,
  demo "26-kein-eigentuemer-beschluss" "Ein Beschluss der Wohnungseigentümer über die Bestellung liegt nicht vor."
    (Appointment.findings { appointmentOk with ownersResolved := .no }),
  demo "26-abberufung-vertrag-6-monate" "Der Verwalter wird abberufen; der Vertrag endet sechs Monate danach."
    recallOk.findings,
  demo "26-vertrag-7-monate" "Der Vertrag mit dem Verwalter soll sieben Monate nach der Abberufung enden."
    recallSevenMonths.findings,
  demo "26a-zertifiziert" "Die Verwalterin hat die Prüfung vor einer Industrie- und Handelskammer nachgewiesen."
    certifiedOk.findings,
  demo "26a-ohne-pruefung" "Ein Nachweis der Prüfung vor einer Industrie- und Handelskammer fehlt."
    (Certified.findings { certifiedOk with pruefungNachgewiesen := .no }),
  demo "27-untergeordnet" "Der Verwalter trifft eine geringfügige Maßnahme ohne erhebliche Verpflichtungen."
    measureMinor.findings,
  demo "27-erhebliche-verpflichtungen" "Die Maßnahme des Verwalters führt zu erheblichen Verpflichtungen."
    measureErheblich.findings,
  demo "27-fristwahrung" "Die Maßnahme ist zur Wahrung einer Frist erforderlich."
    measureFrist.findings,
  demo "28-kalenderjahr" "Wirtschaftsplan und Jahresabrechnung betreffen das abgelaufene beziehungsweise bezogene Kalenderjahr 2026; der Vermögensbericht ist erstellt und zugestellt."
    accountingOk.findings,
  demo "28-falsches-kalenderjahr" "Der Wirtschaftsplan betrifft 2027 statt des Bezugsjahres 2026 und die Jahresabrechnung ein anderes Jahr als das abgelaufene."
    (Accounting.findings { accountingOk with planKalenderjahr := 2027, abrechnungKalenderjahr := 2025 }),
  demo "29-beirat" "Der Verwaltungsbeirat unterstützt und überwacht den Verwalter; seine Mitglieder sind unentgeltlich tätig."
    boardOk.findings,
  demo "29-entgeltliches-mitglied" "Ein Mitglied des Verwaltungsbeirats ist entgeltlich tätig."
    (Board.findings { boardOk with unentgeltlich := .no })
]

end Examples

def package : Package :=
  ⟨"verwalter-rechnung", "Bestellung, Abberufung, Aufgaben und Rechnungslegung des Verwalters (§§ 26–29 WEG)", Examples.cases⟩

end GermanLegalLean.WEG.VerwalterRechnung
