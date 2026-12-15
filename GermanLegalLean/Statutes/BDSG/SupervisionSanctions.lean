import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.BDSG.SupervisionSanctions

open BGB (Branch Package PackageCase)

abbrev noticeSource := "bdsg.16.1.2.mitteilung-und-stellungnahme-an-rechts-oder-fachaufsicht"
abbrev exceptionSource := "bdsg.16.1.3.ausnahme-gefahr-im-verzug-oder-oeffentliches-interesse"
abbrev stateSource := "bdsg.40.1.1.laender-aufsicht-nichtoeffentliche-stellen"
abbrev recallSource := "bdsg.40.6.2.abberufungsverlangen-dsb"
abbrev landgerichtSource := "bdsg.41.1.3.landgericht-bei-geldbusse-ueber-100000"
abbrev criminal1Source := "bdsg.42.1.1.freiheitsstrafe-bis-drei-jahre-gewerbsmaessig"
abbrev criminal2Source := "bdsg.42.2.1.freiheitsstrafe-bis-zwei-jahre-entgelt-oder-absicht"
abbrev antragSource := "bdsg.42.3.2.antragsberechtigte"
abbrev fineSource := "bdsg.43.2.1.geldbusse-bis-50000-euro"
abbrev noFineSource := "bdsg.43.3.1.keine-geldbusse-gegen-behoerden"

def maxFineEuros : Nat := 50000

/-- § 43 Abs. 2 BDSG: Geldbuße bis zu fünfzigtausend Euro. -/
def validFine (fineEuros : Nat) : Bool := fineEuros ≤ maxFineEuros

/-- § 41 Abs. 1 Satz 3 BDSG: Landgericht entscheidet nur oberhalb von 100000 Euro. -/
def landgerichtZustaendig (fineEuros : Nat) : Bool := fineEuros > 100000

def maxYears1 : Nat := 3

def maxYears2 : Nat := 2

structure Matter where
  subject : String
  /-- § 16 Abs. 1: BfDI nimmt die Befugnisse nach Artikel 58 DSGVO wahr (Bool-Eingabe). -/
  bfdiArticle58 : Bool := false
  violationFound : Evidence := .unknown
  hearingGiven : Bool := false
  dangerInDelay : Evidence := .unknown
  publicInterestImmediate : Evidence := .unknown
  compellingPublicInterest : Evidence := .unknown
  /-- § 40 Abs. 1: Aufsicht der Länder bei nichtöffentlichen Stellen. -/
  nonPublic : Bool := false
  landAuthorityCompetent : Bool := false
  /-- § 40 Abs. 6 Satz 2: Abberufungsverlangen gegenüber dem DSB. -/
  dsbLacksExpertise : Evidence := .unknown
  dsbConflict : Evidence := .unknown
  /-- § 41 Abs. 1 Satz 1 und 2 als Bool-Checks. -/
  owiAnalogous : Bool := false
  owiParagraphsExcluded : Bool := false
  festgesetzteFineEuros : Nat := 0
  /-- § 43 Abs. 2 und Abs. 3. -/
  fineEuros : Nat := 0
  publicAuthority : Bool := false
  /-- § 42 Abs. 1 und Abs. 2: Tatbestandsmerkmale als Evidence-Eingaben. -/
  knowing : Evidence := .unknown
  notGenerallyAccessible : Evidence := .unknown
  largeNumber : Evidence := .unknown
  unauthorizedTransmission : Evidence := .unknown
  transmitsOrDiscloses : Evidence := .unknown
  commercial : Evidence := .unknown
  unauthorizedOrObtained : Evidence := .unknown
  feeOrIntent : Evidence := .unknown
  /-- § 42 Abs. 3: Antrag durch einen Antragsberechtigten (Bool-Check). -/
  antragVonBerechtigtem : Bool := false
  imprisonmentYears1 : Nat := 0
  imprisonmentYears2 : Nat := 0
  deriving Repr

/-- § 16 Abs. 1 Satz 2 und 3: Mitteilung und Gelegenheit zur Stellungnahme,
    entbehrlich nur bei Gefahr im Verzug, öffentlichem Interesse oder zwingendem öffentlichem Interesse. -/
def Matter.noticeHearing (m : Matter) : Guard := .all [
  .check "Die betroffene Stelle ist bezeichnet" !m.subject.isEmpty,
  .check "Die oder der Bundesbeauftragte nimmt die Befugnisse gemäß Artikel 58 der Verordnung (EU) 2016/679 wahr" m.bfdiArticle58,
  .fact "Es liegen Verstöße gegen Vorschriften über den Datenschutz oder sonstige Mängel bei der Verarbeitung personenbezogener Daten vor" m.violationFound [noticeSource],
  .any [
    .check "Vor der Ausübung der Befugnisse wurde der zuständigen Rechts- oder Fachaufsichtsbehörde Gelegenheit zur Stellungnahme innerhalb einer angemessenen Frist gegeben" m.hearingGiven,
    .any [
      .fact "Eine sofortige Entscheidung ist wegen Gefahr im Verzug notwendig" m.dangerInDelay [exceptionSource],
      .fact "Eine sofortige Entscheidung ist im öffentlichen Interesse notwendig" m.publicInterestImmediate [exceptionSource],
      .fact "Ein zwingendes öffentliches Interesse steht der Einräumung der Gelegenheit entgegen" m.compellingPublicInterest [exceptionSource]]]]

/-- § 40 Abs. 1 Satz 1: Zuständigkeit der Landesbehörden nur bei nichtöffentlichen Stellen. -/
def Matter.stateSupervision (m : Matter) : Guard := .all [
  .check "Die betroffene Stelle ist bezeichnet" !m.subject.isEmpty,
  .check "Die Behörde ist nach Landesrecht zuständig" m.landAuthorityCompetent,
  .check "Die Stelle ist nichtöffentlich" m.nonPublic]

/-- § 40 Abs. 6 Satz 2: Abberufung des DSB bei fehlender Fachkunde oder schwerwiegendem Interessenkonflikt. -/
def Matter.dsbRecall (m : Matter) : Guard := .all [
  .check "Die betroffene Stelle ist bezeichnet" !m.subject.isEmpty,
  .any [
    .fact "Die oder der Datenschutzbeauftragte besitzt die zur Erfüllung der Aufgaben erforderliche Fachkunde nicht" m.dsbLacksExpertise [recallSource],
    .fact "Ein schwerwiegender Interessenkonflikt im Fall des Artikels 38 Absatz 6 der Verordnung (EU) 2016/679 liegt vor" m.dsbConflict [recallSource]]]

/-- § 41 Abs. 1 Satz 3: Landgerichtszuständigkeit oberhalb von einhunderttausend Euro. -/
def Matter.landgericht (m : Matter) : Guard := .all [
  .check "Die betroffene Stelle ist bezeichnet" !m.subject.isEmpty,
  .check "Die Vorschriften des Gesetzes über Ordnungswidrigkeiten gelten sinngemäß" m.owiAnalogous,
  .check "Die §§ 17, 35 und 36 des Gesetzes über Ordnungswidrigkeiten finden keine Anwendung" m.owiParagraphsExcluded,
  .check "Die festgesetzte Geldbuße übersteigt den Betrag von einhunderttausend Euro" (landgerichtZustaendig m.festgesetzteFineEuros)]

/-- § 42 Abs. 1: Freiheitsstrafe bis zu drei Jahren oder Geldstrafe bei gewerbsmäßiger Übermittlung. -/
def Matter.criminal1 (m : Matter) : Guard := .all [
  .check "Die betroffene Person ist bezeichnet" !m.subject.isEmpty,
  .fact "Die Person handelt wissentlich" m.knowing [criminal1Source],
  .fact "Die personenbezogenen Daten sind nicht allgemein zugänglich" m.notGenerallyAccessible [criminal1Source],
  .fact "Die Daten betreffen eine große Zahl von Personen" m.largeNumber [criminal1Source],
  .fact "Die Person ist hierzu nicht berechtigt" m.unauthorizedTransmission [criminal1Source],
  .fact "Die Daten werden einem Dritten übermittelt oder auf andere Art und Weise zugänglich gemacht" m.transmitsOrDiscloses [criminal1Source],
  .fact "Die Person handelt hierbei gewerbsmäßig" m.commercial [criminal1Source],
  .check "Die Tat wird nur auf Antrag eines Antragsberechtigten verfolgt" m.antragVonBerechtigtem,
  .check "Die Freiheitsstrafe bleibt bis zu drei Jahren" (m.imprisonmentYears1 ≤ maxYears1)]

/-- § 42 Abs. 2: Freiheitsstrafe bis zu zwei Jahren bei unbefugter Verarbeitung oder Erschleichung gegen Entgelt oder in Bereicherungs- oder Schädigungsabsicht. -/
def Matter.criminal2 (m : Matter) : Guard := .all [
  .check "Die betroffene Person ist bezeichnet" !m.subject.isEmpty,
  .fact "Die personenbezogenen Daten sind nicht allgemein zugänglich" m.notGenerallyAccessible [criminal2Source],
  .fact "Die Daten werden ohne Berechtigung verarbeitet oder durch unrichtige Angaben erschlichen" m.unauthorizedOrObtained [criminal2Source],
  .fact "Die Person handelt gegen Entgelt oder in der Absicht, sich oder einen anderen zu bereichern oder einen anderen zu schädigen" m.feeOrIntent [criminal2Source],
  .check "Die Tat wird nur auf Antrag eines Antragsberechtigten verfolgt" m.antragVonBerechtigtem,
  .check "Die Freiheitsstrafe bleibt bis zu zwei Jahren" (m.imprisonmentYears2 ≤ maxYears2)]

/-- § 42 Abs. 3 Satz 2: Antragsberechtigt sind die betroffene Person, der Verantwortliche,
    die oder der Bundesbeauftragte und die Aufsichtsbehörde; zusammengefasst als Bool-Check. -/
def Matter.prosecutableOnApplication (m : Matter) : Guard := .all [
  .check "Die betroffene Person ist bezeichnet" !m.subject.isEmpty,
  .check "Antrag von Berechtigtem (betroffene Person, Verantwortlicher, Bundesbeauftragte oder Aufsichtsbehörde)" m.antragVonBerechtigtem]

/-- § 43 Abs. 2: Geldbuße bis zu fünfzigtausend Euro, nicht gegen Behörden nach § 2 Abs. 1. -/
def Matter.fineImposed (m : Matter) : Guard := .all [
  .check "Die betroffene Stelle ist bezeichnet" !m.subject.isEmpty,
  .check "Es ist eine Geldbuße festgesetzt" (m.fineEuros > 0),
  .check "Die Geldbuße bleibt bis zu fünfzigtausend Euro" (validFine m.fineEuros),
  .deny (.check "Behörde oder sonstige öffentliche Stelle im Sinne des § 2 Absatz 1" m.publicAuthority)]

/-- § 43 Abs. 3: Gegen Behörden und sonstige öffentliche Stellen im Sinne des § 2 Abs. 1 werden keine Geldbußen verhängt. -/
def Matter.noFineAgainstAuthority (m : Matter) : Guard := .all [
  .check "Die betroffene Stelle ist bezeichnet" !m.subject.isEmpty,
  .check "Behörde oder sonstige öffentliche Stelle im Sinne des § 2 Absatz 1" m.publicAuthority]

def Matter.findings (m : Matter) : List (Branch String) :=
  [⟨"bdsg-16-notice-and-hearing", [noticeSource, exceptionSource], m.subject,
     "BfDI teilt Verstöße der zuständigen Rechts- oder Fachaufsichtsbehörde mit und gibt Gelegenheit zur Stellungnahme innerhalb angemessener Frist; die Gelegenheit entfällt nur bei Gefahr im Verzug, öffentlichem oder zwingendem öffentlichem Interesse", m.noticeHearing, none⟩,
   ⟨"bdsg-40-state-supervision", [stateSource], m.subject,
     "Die nach Landesrecht zuständige Behörde überwacht bei der nichtöffentlichen Stelle die Anwendung der Vorschriften über den Datenschutz", m.stateSupervision, none⟩,
   ⟨"bdsg-40-dsb-recall", [recallSource], m.subject,
     "Die Aufsichtsbehörde kann die Abberufung der oder des Datenschutzbeauftragten verlangen", m.dsbRecall, none⟩,
   ⟨"bdsg-41-landgericht", [landgerichtSource], m.subject,
     s!"Das Landgericht entscheidet, weil die festgesetzte Geldbuße von {m.festgesetzteFineEuros} Euro den Betrag von einhunderttausend Euro übersteigt", m.landgericht, none⟩,
   ⟨"bdsg-42-criminal-1", [criminal1Source, antragSource], m.subject,
     s!"Strafbarkeit nach § 42 Abs. 1 BDSG; Freiheitsstrafe bis zu {maxYears1} Jahren oder Geldstrafe", m.criminal1, none⟩,
   ⟨"bdsg-42-criminal-2", [criminal2Source, antragSource], m.subject,
     s!"Strafbarkeit nach § 42 Abs. 2 BDSG; Freiheitsstrafe bis zu {maxYears2} Jahren oder Geldstrafe", m.criminal2, none⟩,
   ⟨"bdsg-42-on-application", [antragSource], m.subject,
     "Die Tat wird nur auf Antrag einer antragsberechtigten Person, des Verantwortlichen, der oder des Bundesbeauftragten oder der Aufsichtsbehörde verfolgt", m.prosecutableOnApplication, none⟩,
   ⟨"bdsg-43-fine", [fineSource], m.subject,
     s!"Geldbuße von {m.fineEuros} Euro nach § 43 Abs. 2 BDSG", m.fineImposed, none⟩,
   ⟨"bdsg-43-no-fine-authority", [noFineSource], m.subject,
     "Gegen eine Behörde oder sonstige öffentliche Stelle im Sinne des § 2 Absatz 1 wird keine Geldbuße verhängt", m.noFineAgainstAuthority, none⟩]

namespace Examples

def base : Matter := { subject := "Muster-Verantwortlicher" }

def criminal1Matter : Matter :=
  { base with knowing := .yes, notGenerallyAccessible := .yes, largeNumber := .yes, unauthorizedTransmission := .yes, transmitsOrDiscloses := .yes, commercial := .yes, antragVonBerechtigtem := true, imprisonmentYears1 := 3 }

def criminal2Matter : Matter :=
  { base with notGenerallyAccessible := .yes, unauthorizedOrObtained := .yes, feeOrIntent := .yes, antragVonBerechtigtem := true, imprisonmentYears2 := 2 }

theorem fine_up_to_50000_only :
    validFine 50000 ∧ ¬ validFine 50001 ∧
    ({ base with fineEuros := 50000 } : Matter).fineImposed.established ∧
    ({ base with fineEuros := 50001 } : Matter).fineImposed.established = false := by decide

theorem landgericht_only_above_100000 :
    ¬ landgerichtZustaendig 100000 ∧ landgerichtZustaendig 100001 ∧
    ({ base with owiAnalogous := true, owiParagraphsExcluded := true, festgesetzteFineEuros := 100000 } : Matter).landgericht.established = false ∧
    ({ base with owiAnalogous := true, owiParagraphsExcluded := true, festgesetzteFineEuros := 100001 } : Matter).landgericht.established := by decide

theorem no_fine_against_public_authority :
    ({ base with fineEuros := 10000, publicAuthority := true } : Matter).fineImposed.established = false ∧
    ({ base with fineEuros := 10000, publicAuthority := true } : Matter).noFineAgainstAuthority.established ∧
    ({ base with fineEuros := 10000 } : Matter).fineImposed.established := by decide

theorem criminal_frames_three_and_two_years :
    maxYears1 = 3 ∧ maxYears2 = 2 ∧ criminal1Matter.criminal1.established ∧
    ({ criminal1Matter with imprisonmentYears1 := 4 } : Matter).criminal1.established = false ∧
    criminal2Matter.criminal2.established ∧
    ({ criminal2Matter with imprisonmentYears2 := 3 } : Matter).criminal2.established = false := by decide

theorem hearing_or_exception_required :
    ({ base with bfdiArticle58 := true, violationFound := .yes, hearingGiven := true } : Matter).noticeHearing.established ∧
    ({ base with bfdiArticle58 := true, violationFound := .yes, dangerInDelay := .yes } : Matter).noticeHearing.established ∧
    ({ base with bfdiArticle58 := true, violationFound := .yes, compellingPublicInterest := .yes } : Matter).noticeHearing.established ∧
    ({ base with bfdiArticle58 := true, violationFound := .yes } : Matter).noticeHearing.established = false := by decide

theorem state_supervision_and_dsb_recall :
    ({ base with landAuthorityCompetent := true, nonPublic := true } : Matter).stateSupervision.established ∧
    ({ base with landAuthorityCompetent := true, nonPublic := false } : Matter).stateSupervision.established = false ∧
    ({ base with dsbLacksExpertise := .yes } : Matter).dsbRecall.established ∧
    ({ base with dsbConflict := .yes } : Matter).dsbRecall.established ∧
    base.dsbRecall.established = false := by decide

private def demo (id description : String) (m : Matter) : PackageCase :=
  ⟨"bdsg-sanction-" ++ id, description, m.findings, none, [],
    ["Verstoß, Zuständigkeit, Beträge, Antrag und Tatbestandsmerkmale sind festgestellt."]⟩

def cases : List PackageCase := [
  demo "16-hearing" "BfDI stellt Verstöße fest und gibt der Fachaufsicht Gelegenheit zur Stellungnahme."
    { base with bfdiArticle58 := true, violationFound := .yes, hearingGiven := true },
  demo "16-exception" "Stellungnahme entfällt wegen Gefahr im Verzugs."
    { base with bfdiArticle58 := true, violationFound := .yes, dangerInDelay := .yes },
  demo "40-state-nonpublic" "Landesbehörde und nichtöffentliche Stelle."
    { base with landAuthorityCompetent := true, nonPublic := true },
  demo "40-dsb-recall" "Schwerwiegender Interessenkonflikt des DSB."
    { base with dsbConflict := .yes },
  demo "41-landgericht-100001" "Festgesetzte Geldbuße von 100001 Euro übersteigt einhunderttausend Euro."
    { base with owiAnalogous := true, owiParagraphsExcluded := true, festgesetzteFineEuros := 100001 },
  demo "41-landgericht-100000" "Festgesetzte Geldbuße von genau 100000 Euro übersteigt die Grenze nicht."
    { base with owiAnalogous := true, owiParagraphsExcluded := true, festgesetzteFineEuros := 100000 },
  demo "43-fine-50000" "Geldbuße von 50000 Euro liegt im Rahmen des § 43 Abs. 2."
    { base with fineEuros := 50000 },
  demo "43-fine-50001" "Geldbuße von 50001 Euro überschreitet § 43 Abs. 2."
    { base with fineEuros := 50001 },
  demo "43-no-fine-authority" "Geldbuße von 10000 Euro gegen eine Behörde nach § 2 Abs. 1."
    { base with fineEuros := 10000, publicAuthority := true },
  demo "42-criminal-1" "Gewerbsmäßige Übermittlung nicht allgemein zugänglicher Daten einer großen Zahl, Antrag eines Berechtigten."
    criminal1Matter,
  demo "42-criminal-2" "Unbefugte Verarbeitung nicht allgemein zugänglicher Daten gegen Entgelt, Antrag eines Berechtigten."
    criminal2Matter,
  demo "42-no-application" "Merkmale des § 42 Abs. 1 liegen vor, aber kein Antrag eines Berechtigten."
    { criminal1Matter with antragVonBerechtigtem := false }
]

end Examples

def package : Package := ⟨"supervision-sanctions", "Aufsicht und Sanktionen nach §§ 16, 40, 41, 42, 43 BDSG", Examples.cases⟩

end GermanLegalLean.BDSG.SupervisionSanctions
