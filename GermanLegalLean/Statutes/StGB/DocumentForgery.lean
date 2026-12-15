import GermanLegalLean.Statutes.StGB.Mitigation

namespace GermanLegalLean.StGB.DocumentForgery

open BGB (Branch Package PackageCase)
open Mitigation (Range)

-- § 269
abbrev s269A1a := "stgb.269.1.1.storing-or-altering-evidential-data-so-that-a-forged-document-would-result"
abbrev s269A1b := "stgb.269.1.1.using-data-so-stored-or-altered"
abbrev s269R1 := "stgb.269.1.1.punishment-for-forging-evidential-data"
abbrev s269A2 := "stgb.269.2.1.attempt-punishable"
abbrev s269A3r := "stgb.269.3.1.regular-examples-of-especially-serious-cases-by-reference"
abbrev s269A3s := "stgb.269.3.1.especially-serious-case-by-reference"
abbrev s269A3q := "stgb.269.3.1.commercial-gang-qualification-by-reference"
abbrev s269A3m := "stgb.269.3.1.less-serious-gang-case-by-reference"
-- § 270
abbrev s270A := "stgb.270.1.data-processing-equated-with-deception"
-- § 271
abbrev s271A1 := "stgb.271.1.1.causing-a-false-recording-in-public-records"
abbrev s271R1 := "stgb.271.1.1.punishment-for-indirect-false-recording"
abbrev s271A2 := "stgb.271.2.1.using-a-false-recording-to-deceive"
abbrev s271A3 := "stgb.271.3.1.paid-or-enriching-or-harming-case"
abbrev s271A4 := "stgb.271.4.1.attempt-is-punishable"
-- § 273
abbrev s273A1 := "stgb.273.1.1.deceiving-in-legal-relations-with-an-official-id"
abbrev s273N1 := "stgb.273.1.1.1.removing-or-obscuring-an-entry-or-a-page"
abbrev s273N2 := "stgb.273.1.1.2.using-an-id-so-altered"
abbrev s273R1 := "stgb.273.1.1.punishment-if-not-covered-by-paragraph-267-or-274"
abbrev s273A2 := "stgb.273.2.1.attempt-is-punishable"
-- § 274
abbrev s274N1 := "stgb.274.1.1.1.destroying-a-document-or-technical-record"
abbrev s274N2 := "stgb.274.1.1.2.erasing-or-altering-evidential-data"
abbrev s274N3 := "stgb.274.1.1.3.moving-a-boundary-marker"
abbrev s274R1 := "stgb.274.1.1.punishment-for-suppressing-documents"
abbrev s274A2 := "stgb.274.2.1.attempt-is-punishable"
-- § 275
abbrev s275N1 := "stgb.275.1.1.1.devices-suitable-for-the-offence"
abbrev s275N2 := "stgb.275.1.1.2.paper-resembling-secured-paper"
abbrev s275N3 := "stgb.275.1.1.3.blank-forms-for-official-ids"
abbrev s275A1 := "stgb.275.1.1.preparing-a-forgery-of-official-ids"
abbrev s275A1v := "stgb.275.1.1.dealing-with-the-means-of-forgery"
abbrev s275R1 := "stgb.275.1.1.punishment-for-preparing-a-forgery"
abbrev s275B1 := "stgb.275.1a.1.preparing-an-incorrect-vaccination-pass"
abbrev s275BR := "stgb.275.1a.1.punishment-for-preparing-a-vaccination-pass"
abbrev s275A2 := "stgb.275.2.1.commercial-or-gang-qualification"
abbrev s275A3 := "stgb.275.3.1.voluntary-withdrawal-by-reference-to-section-149"
-- § 276
abbrev s276A1o := "stgb.276.1.1.false-official-id-as-object"
abbrev s276N1 := "stgb.276.1.1.1.importing-or-exporting"
abbrev s276N2 := "stgb.276.1.1.2.obtaining-or-keeping-to-enable-use"
abbrev s276R1 := "stgb.276.1.1.punishment-for-procuring-false-ids"
abbrev s276A2 := "stgb.276.2.1.commercial-or-gang-qualification"
-- § 276a
abbrev s276aA := "stgb.276a.1.sections-275-and-276-apply-to-further-papers"
abbrev s276aR := "stgb.276a.1.residence-papers"
abbrev s276aV := "stgb.276a.1.vehicle-papers"
-- § 277
abbrev s277A1 := "stgb.277.1.1.issuing-a-health-certificate-under-a-false-professional-title"
abbrev s277R1 := "stgb.277.1.1.punishment-if-not-punished-more-severely-elsewhere"
abbrev s277S1 := "stgb.277.2.1.especially-serious-case"
abbrev s277S2 := "stgb.277.2.2.regular-example-commercial-or-gang-with-vaccination-certificates"
-- § 278
abbrev s278A1 := "stgb.278.1.1.issuing-an-incorrect-health-certificate"
abbrev s278R1 := "stgb.278.1.1.punishment-for-incorrect-health-certificates"
abbrev s278S1 := "stgb.278.2.1.especially-serious-case"
abbrev s278S2 := "stgb.278.2.2.regular-example-commercial-or-gang-with-vaccination-certificates"
-- § 279
abbrev s279A1 := "stgb.279.1.using-a-health-certificate-to-deceive"
abbrev s279R1 := "stgb.279.1.punishment-for-using-health-certificates"
-- § 281
abbrev s281A1a := "stgb.281.1.1.using-an-id-issued-for-another-person"
abbrev s281A1b := "stgb.281.1.1.handing-over-an-id-not-issued-for-the-recipient"
abbrev s281R1 := "stgb.281.1.1.punishment-for-misuse-of-id-papers"
abbrev s281S2 := "stgb.281.1.2.attempt-punishable"
abbrev s281A2 := "stgb.281.2.1.certificates-equated-with-id-papers"

/-- Strafrahmen in Monaten Freiheitsstrafe, gegebenenfalls mit Geldstrafe. -/
def fiveYearsOrFine : Range := { maxMonths := 60, fineMaxRates := some 360 }
def threeYearsOrFine : Range := { maxMonths := 36, fineMaxRates := some 360 }
def twoYearsOrFine : Range := { maxMonths := 24, fineMaxRates := some 360 }
def oneYearOrFine : Range := { maxMonths := 12, fineMaxRates := some 360 }
/-- § 267 Abs. 3 (entsprechend § 269 Abs. 3): sechs Monate bis zehn Jahre. -/
def sixMonthsToTen : Range := { minMonths := 6, maxMonths := 120 }
/-- § 267 Abs. 4: ein Jahr bis zehn Jahre. -/
def oneToTen : Range := { minMonths := 12, maxMonths := 120 }
/-- § 267 Abs. 4 minder schwerer Fall: sechs Monate bis fünf Jahre. -/
def sixMonthsToFive : Range := { minMonths := 6, maxMonths := 60 }
/-- §§ 271 Abs. 3, 275 Abs. 2, 276 Abs. 2, 277 Abs. 2, 278 Abs. 2: drei Monate bis fünf Jahre. -/
def threeMonthsToFive : Range := { minMonths := 3, maxMonths := 60 }

structure Act where
  actor : String
  /-- Vorsatz hinsichtlich der Tat. -/
  intent : Evidence := .unknown
  /-- Zur Täuschung im Rechtsverkehr. -/
  deception : Evidence := .unknown
  /-- Fälschliche Beeinflussung einer Datenverarbeitung im Rechtsverkehr (§ 270). -/
  dataInfluence : Evidence := .unknown
  -- Versuch
  aims : Evidence := .unknown
  begun : Evidence := .unknown
  completed : Evidence := .unknown
  -- besonders schwerer Fall, Bande (§ 267 Abs. 3 und 4)
  severeCase : Evidence := .unknown
  minor : Evidence := .unknown
  commercial : Evidence := .unknown
  gangMember : Evidence := .unknown
  gangFraud : Evidence := .unknown
  gangQual : Evidence := .unknown
  hugeLoss : Evidence := .unknown
  manyDocs : Evidence := .unknown
  endangers : Evidence := .unknown
  abuseOffice : Evidence := .unknown
  -- § 269
  evData : Evidence := .unknown
  stores : Evidence := .unknown
  alters : Evidence := .unknown
  wouldForge : Evidence := .unknown
  usesData : Evidence := .unknown
  -- § 271
  causes : Evidence := .unknown
  legallyRelevant : Evidence := .unknown
  publicRecord : Evidence := .unknown
  recorded : Evidence := .unknown
  notOccurred : Evidence := .unknown
  otherwise : Evidence := .unknown
  wrongCapacity : Evidence := .unknown
  otherPerson : Evidence := .unknown
  falseRecord : Evidence := .unknown
  usesFalseRecord : Evidence := .unknown
  forPay : Evidence := .unknown
  enrich : Evidence := .unknown
  harmOther : Evidence := .unknown
  -- § 273
  officialId : Evidence := .unknown
  alterEntry : Evidence := .unknown
  removesPage : Evidence := .unknown
  alteredId : Evidence := .unknown
  usesAltered : Evidence := .unknown
  coveredElsewhere : Evidence := .unknown
  -- § 274
  docOrRecord : Evidence := .unknown
  notOwn : Evidence := .unknown
  harmIntent : Evidence := .unknown
  destroysDoc : Evidence := .unknown
  noDispose : Evidence := .unknown
  manipulatesData : Evidence := .unknown
  boundaryMark : Evidence := .unknown
  movesMark : Evidence := .unknown
  -- §§ 275, 276, 276a
  residencePaper : Evidence := .unknown
  vehiclePaper : Evidence := .unknown
  devices : Evidence := .unknown
  paper : Evidence := .unknown
  forms : Evidence := .unknown
  preparesForgery : Evidence := .unknown
  handles : Evidence := .unknown
  preparesVaccPass : Evidence := .unknown
  documentsFakeVacc : Evidence := .unknown
  completedBlank : Evidence := .unknown
  gangId : Evidence := .unknown
  voluntary : Evidence := .unknown
  givesUp : Evidence := .unknown
  meansDestroyed : Evidence := .unknown
  fakeId : Evidence := .unknown
  falseRecordId : Evidence := .unknown
  importExport : Evidence := .unknown
  enablesUse : Evidence := .unknown
  obtains : Evidence := .unknown
  -- §§ 277 bis 279
  falseTitle : Evidence := .unknown
  issuesCert : Evidence := .unknown
  physician : Evidence := .unknown
  incorrectCert : Evidence := .unknown
  vaccCert : Evidence := .unknown
  gangHealth : Evidence := .unknown
  heavierElsewhere : Evidence := .unknown
  usesHealthCert : Evidence := .unknown
  -- § 281
  idPaper : Evidence := .unknown
  healthCert : Evidence := .unknown
  usedAsId : Evidence := .unknown
  issuedForAnother : Evidence := .unknown
  usesPaper : Evidence := .unknown
  handsOver : Evidence := .unknown
  notForRecipient : Evidence := .unknown
  deriving Repr

private def f (label : String) (e : Evidence) (src : String) : Guard := Guard.fact label e [src]

def Act.vors (h : Act) (s : String) : Guard := f "Vorsatz" h.intent s
def Act.minorCase (h : Act) (s : String) : Guard := f "Minder schwerer Fall" h.minor s
/-- „Zur Täuschung im Rechtsverkehr“, dem die fälschliche Beeinflussung einer Datenverarbeitung gleichsteht (§ 270). -/
def Act.deceive (h : Act) (s : String) : Guard := .any [
  f "Zur Täuschung im Rechtsverkehr" h.deception s,
  f "Fälschliche Beeinflussung einer Datenverarbeitung im Rechtsverkehr (§ 270)" h.dataInfluence s]
def Act.attempt (h : Act) (s : String) : Guard := .all [h.vors s,
  f "Der Täter will die Tat begehen" h.aims s,
  f "Setzt nach seiner Vorstellung unmittelbar dazu an" h.begun s,
  .neg (f "Die Tat ist vollendet" h.completed s)]

-- § 267 Abs. 3 und 4, entsprechend anwendbar nach § 269 Abs. 3
def Act.reg1 (h : Act) (s : String) : Guard := .any [
  f "Handelt gewerbsmäßig" h.commercial s,
  .all [f "Handelt als Mitglied einer Bande" h.gangMember s,
        f "Die Bande hat sich zur fortgesetzten Begehung von Betrug oder Urkundenfälschung verbunden" h.gangFraud s]]
def Act.reg2 (h : Act) (s : String) : Guard := f "Führt einen Vermögensverlust großen Ausmaßes herbei" h.hugeLoss s
def Act.reg3 (h : Act) (s : String) : Guard := .all [
  f "Eine große Zahl von unechten oder verfälschten Urkunden" h.manyDocs s,
  f "Gefährdet dadurch die Sicherheit des Rechtsverkehrs erheblich" h.endangers s]
def Act.reg4 (h : Act) (s : String) : Guard :=
  f "Missbraucht seine Befugnisse oder seine Stellung als Amtsträger oder Europäischer Amtsträger" h.abuseOffice s
def Act.regular (h : Act) (base : Guard) (s : String) : Guard :=
  .all [base, .any [h.reg1 s, h.reg2 s, h.reg3 s, h.reg4 s]]
def Act.severe (h : Act) (base : Guard) (s : String) : Guard :=
  .all [base, f "Besonders schwerer Fall nach der Gesamtwürdigung" h.severeCase s]
def Act.qual (h : Act) (base : Guard) (s : String) : Guard := .all [base,
  f "Mitglied einer Bande" h.gangMember s,
  f "Die Bande hat sich zur fortgesetzten Begehung von Straftaten nach den §§ 263 bis 264 oder 267 bis 269 verbunden" h.gangQual s,
  f "Begeht die Tat gewerbsmäßig" h.commercial s]
def Act.qualMild (h : Act) (base : Guard) (s : String) : Guard := .all [h.qual base s, h.minorCase s]

-- § 269
def Act.alt1_269 (h : Act) (s : String) : Guard := .all [h.vors s, h.deceive s,
  f "Beweiserhebliche Daten" h.evData s,
  .any [f "Speichert die Daten" h.stores s, f "Verändert die Daten" h.alters s],
  f "Bei ihrer Wahrnehmung läge eine unechte oder verfälschte Urkunde vor" h.wouldForge s]
def Act.alt2_269 (h : Act) (s : String) : Guard := .all [h.vors s, h.deceive s,
  f "Beweiserhebliche Daten" h.evData s,
  f "Bei ihrer Wahrnehmung läge eine unechte oder verfälschte Urkunde vor" h.wouldForge s,
  f "Gebraucht derart gespeicherte oder veränderte Daten" h.usesData s]
def Act.abs1_269 (h : Act) (s : String) : Guard := .any [h.alt1_269 s, h.alt2_269 s]

-- § 271
def Act.content271 (h : Act) (s : String) : Guard := .all [
  f "Erklärungen, Verhandlungen oder Tatsachen von Erheblichkeit für Rechte oder Rechtsverhältnisse" h.legallyRelevant s,
  f "In öffentlichen Urkunden, Büchern, Dateien oder Registern" h.publicRecord s,
  f "Als abgegeben oder geschehen beurkundet oder gespeichert" h.recorded s]
def Act.untrue271 (h : Act) (s : String) : Guard := .any [
  f "Sie sind überhaupt nicht geschehen" h.notOccurred s,
  f "Sie sind in anderer Weise geschehen" h.otherwise s,
  f "Sie sind von einer Person in einer ihr nicht zustehenden Eigenschaft abgegeben" h.wrongCapacity s,
  f "Sie sind von einer anderen Person abgegeben" h.otherPerson s]
def Act.abs1_271 (h : Act) (s : String) : Guard := .all [h.vors s,
  f "Bewirkt die Beurkundung oder Speicherung" h.causes s, h.content271 s, h.untrue271 s]
def Act.abs2_271 (h : Act) (s : String) : Guard := .all [h.vors s,
  f "Falsche Beurkundung oder Datenspeicherung der in Absatz 1 bezeichneten Art" h.falseRecord s,
  f "Gebraucht sie" h.usesFalseRecord s, h.deceive s]
def Act.abs3_271 (h : Act) (s : String) : Guard := .all [.any [h.abs1_271 s, h.abs2_271 s],
  .any [f "Handelt gegen Entgelt" h.forPay s,
        f "Handelt in der Absicht, sich oder einen Dritten zu bereichern" h.enrich s,
        f "Handelt in der Absicht, eine andere Person zu schädigen" h.harmOther s]]

-- § 273
def Act.n1_273 (h : Act) (s : String) : Guard := .all [f "Amtlicher Ausweis" h.officialId s,
  .any [f "Entfernt, macht unkenntlich, überdeckt oder unterdrückt eine Eintragung" h.alterEntry s,
        f "Entfernt eine einzelne Seite" h.removesPage s]]
def Act.n2_273 (h : Act) (s : String) : Guard := .all [f "Amtlicher Ausweis" h.officialId s,
  f "Der Ausweis ist derart verändert" h.alteredId s, f "Gebraucht ihn" h.usesAltered s]
def Act.abs1_273 (h : Act) (s : String) : Guard := .all [h.vors s, h.deceive s, .any [h.n1_273 s, h.n2_273 s],
  .neg (f "Die Tat ist in § 267 oder § 274 mit Strafe bedroht" h.coveredElsewhere s)]

-- § 274
def Act.n1_274 (h : Act) (s : String) : Guard := .all [
  f "Urkunde oder technische Aufzeichnung" h.docOrRecord s,
  f "Sie gehört ihm überhaupt nicht oder nicht ausschließlich" h.notOwn s,
  f "In der Absicht, einem anderen Nachteil zuzufügen" h.harmIntent s,
  f "Vernichtet, beschädigt oder unterdrückt sie" h.destroysDoc s]
def Act.n2_274 (h : Act) (s : String) : Guard := .all [
  f "Beweiserhebliche Daten" h.evData s,
  f "Er darf über sie nicht oder nicht ausschließlich verfügen" h.noDispose s,
  f "In der Absicht, einem anderen Nachteil zuzufügen" h.harmIntent s,
  f "Löscht, unterdrückt, macht unbrauchbar oder verändert sie" h.manipulatesData s]
def Act.n3_274 (h : Act) (s : String) : Guard := .all [
  f "Grenzstein oder anderes zur Bezeichnung einer Grenze oder eines Wasserstandes bestimmtes Merkmal" h.boundaryMark s,
  f "In der Absicht, einem anderen Nachteil zuzufügen" h.harmIntent s,
  f "Nimmt weg, vernichtet, macht unkenntlich, verrückt oder setzt es fälschlich" h.movesMark s]
def Act.abs1_274 (h : Act) (s : String) : Guard := .all [h.vors s, .any [h.n1_274 s, h.n2_274 s, h.n3_274 s]]

-- §§ 275, 276, 276a
/-- Amtlicher Ausweis, durch § 276a erweitert auf aufenthaltsrechtliche Papiere und Fahrzeugpapiere. -/
def Act.idLike (h : Act) (s : String) : Guard := .any [
  f "Amtlicher Ausweis" h.officialId s,
  f "Aufenthaltsrechtliches Papier (§ 276a)" h.residencePaper s,
  f "Fahrzeugpapier (§ 276a)" h.vehiclePaper s]
def Act.n1_275 (h : Act) (s : String) : Guard := .all [h.idLike s,
  f "Platten, Formen, Drucksätze, Druckstöcke, Negative, Matrizen oder ähnliche Vorrichtungen, die zur Tat geeignet sind" h.devices s]
def Act.n2_275 (h : Act) (s : String) : Guard := .all [h.idLike s,
  f "Papier, das der gegen Nachahmung gesicherten Papierart gleicht oder zum Verwechseln ähnlich ist" h.paper s]
def Act.n3_275 (h : Act) (s : String) : Guard := .all [h.idLike s, f "Vordrucke für amtliche Ausweise" h.forms s]
def Act.abs1_275 (h : Act) (s : String) : Guard := .all [h.vors s,
  f "Bereitet eine Fälschung von amtlichen Ausweisen vor" h.preparesForgery s,
  .any [h.n1_275 s, h.n2_275 s, h.n3_275 s],
  f "Stellt her, verschafft, hält feil, verwahrt, überlässt oder unternimmt Ein- oder Ausfuhr" h.handles s]
def Act.abs1a_275 (h : Act) (s : String) : Guard := .all [h.vors s,
  f "Bereitet die Herstellung eines unrichtigen Impfausweises vor" h.preparesVaccPass s,
  .any [f "Dokumentiert in einem Blankett-Impfausweis eine nicht durchgeführte Schutzimpfung" h.documentsFakeVacc s,
        .all [f "Ein auf derartige Weise ergänzter Blankett-Impfausweis" h.completedBlank s,
              f "Verschafft, hält feil, verwahrt, überlässt oder unternimmt Ein- oder Ausfuhr" h.handles s]]]
def Act.repent275 (h : Act) (s : String) : Guard := .all [
  f "Freiwillig" h.voluntary s,
  f "Gibt die Ausführung der vorbereiteten Tat auf und wendet die Gefahr ab oder verhindert die Vollendung" h.givesUp s,
  f "Vernichtet oder liefert die noch brauchbaren Fälschungsmittel ab" h.meansDestroyed s]
def Act.pun275 (h : Act) (s : String) : Guard := .all [h.abs1_275 s, .neg (h.repent275 s)]
def Act.pun275a (h : Act) (s : String) : Guard := .all [h.abs1a_275 s, .neg (h.repent275 s)]
def Act.gangOrCommercialId (h : Act) (s : String) : Guard := .any [
  f "Handelt gewerbsmäßig" h.commercial s,
  .all [f "Handelt als Mitglied einer Bande" h.gangMember s,
        f "Die Bande hat sich zur fortgesetzten Begehung der Straftaten verbunden" h.gangId s]]
def Act.abs2_275 (h : Act) (s : String) : Guard := .all [.any [h.abs1_275 s, h.abs1a_275 s], h.gangOrCommercialId s]
def Act.exempt275 (h : Act) (s : String) : Guard := .all [.any [h.abs1_275 s, h.abs1a_275 s], h.repent275 s]

def Act.object276 (h : Act) (s : String) : Guard := .all [
  .any [f "Unechter oder verfälschter amtlicher Ausweis" h.fakeId s,
        f "Amtlicher Ausweis mit falscher Beurkundung der in den §§ 271 und 348 bezeichneten Art" h.falseRecordId s],
  h.idLike s]
def Act.n1_276 (h : Act) (s : String) : Guard := .all [h.object276 s, f "Unternimmt die Einfuhr oder Ausfuhr" h.importExport s]
def Act.n2_276 (h : Act) (s : String) : Guard := .all [h.object276 s,
  f "In der Absicht, dessen Gebrauch zur Täuschung im Rechtsverkehr zu ermöglichen" h.enablesUse s,
  f "Verschafft sich oder einem anderen, verwahrt oder überlässt einem anderen" h.obtains s]
def Act.abs1_276 (h : Act) (s : String) : Guard := .all [h.vors s, .any [h.n1_276 s, h.n2_276 s]]
def Act.abs2_276 (h : Act) (s : String) : Guard := .all [h.abs1_276 s, h.gangOrCommercialId s]
def Act.res276a (h : Act) (s : String) : Guard := .all [
  f "Aufenthaltsrechtliches Papier, namentlich Aufenthaltstitel oder Duldung" h.residencePaper s,
  .any [h.abs1_275 s, h.abs1_276 s]]
def Act.veh276a (h : Act) (s : String) : Guard := .all [
  f "Fahrzeugpapier, namentlich Fahrzeugschein oder Fahrzeugbrief" h.vehiclePaper s,
  .any [h.abs1_275 s, h.abs1_276 s]]

-- §§ 277 bis 279
def Act.abs1_277 (h : Act) (s : String) : Guard := .all [h.vors s, h.deceive s,
  f "Unter der ihm nicht zustehenden Bezeichnung als Arzt oder als andere approbierte Medizinalperson" h.falseTitle s,
  f "Stellt ein Zeugnis über seinen oder eines anderen Gesundheitszustand aus" h.issuesCert s]
def Act.notHeavier (h : Act) (s : String) : Guard :=
  .neg (f "Die Tat ist in anderen Vorschriften dieses Abschnitts mit schwererer Strafe bedroht" h.heavierElsewhere s)
def Act.pun277 (h : Act) (s : String) : Guard := .all [h.abs1_277 s, h.notHeavier s]
def Act.gangHealthCert (h : Act) (s : String) : Guard := .all [
  .any [f "Handelt gewerbsmäßig" h.commercial s,
        .all [f "Handelt als Mitglied einer Bande" h.gangMember s,
              f "Die Bande hat sich zur fortgesetzten Begehung des Ausstellens von Gesundheitszeugnissen verbunden" h.gangHealth s]],
  f "Stellt Impfnachweise oder Testzertifikate betreffend übertragbare Krankheiten aus" h.vaccCert s]
def Act.abs1_278 (h : Act) (s : String) : Guard := .all [h.vors s, h.deceive s,
  f "Als Arzt oder andere approbierte Medizinalperson" h.physician s,
  f "Stellt ein unrichtiges Zeugnis über den Gesundheitszustand eines Menschen aus" h.incorrectCert s]
def Act.abs1_279 (h : Act) (s : String) : Guard := .all [h.vors s, h.deceive s,
  f "Macht von einem Gesundheitszeugnis der in den §§ 277 und 278 bezeichneten Art Gebrauch" h.usesHealthCert s]
def Act.pun279 (h : Act) (s : String) : Guard := .all [h.abs1_279 s, h.notHeavier s]

-- § 281
def Act.paper281 (h : Act) (s : String) : Guard := .any [
  f "Ausweispapier" h.idPaper s,
  f "Gesundheitszeugnis" h.healthCert s,
  f "Zeugnis oder andere Urkunde, die im Verkehr als Ausweis verwendet wird" h.usedAsId s]
def Act.a1_281 (h : Act) (s : String) : Guard := .all [h.vors s, h.deceive s, h.paper281 s,
  f "Das Papier ist für einen anderen ausgestellt" h.issuedForAnother s, f "Gebraucht es" h.usesPaper s]
def Act.a2_281 (h : Act) (s : String) : Guard := .all [h.vors s, h.deceive s, h.paper281 s,
  f "Überlässt das Papier einem anderen" h.handsOver s, f "Es ist nicht für diesen ausgestellt" h.notForRecipient s]
def Act.abs1_281 (h : Act) (s : String) : Guard := .any [h.a1_281 s, h.a2_281 s]
def Act.equated281 (h : Act) (s : String) : Guard := .any [
  f "Gesundheitszeugnis" h.healthCert s,
  f "Zeugnis oder andere Urkunde, die im Verkehr als Ausweis verwendet wird" h.usedAsId s]

def Act.findings (h : Act) : List (Branch String) :=
  let b := fun (id src : String) (out : String) (g : Guard) => (⟨id, [src], h.actor, out, g, none⟩ : Branch String)
  let t := fun (name : String) (r : Range) => s!"{name}: {r.text}"
  [b "stgb-269-1a" s269A1a "Speichern oder Verändern beweiserheblicher Daten zur Täuschung" (h.alt1_269 s269A1a),
   b "stgb-269-1b" s269A1b "Gebrauch derart gespeicherter oder veränderter Daten" (h.alt2_269 s269A1b),
   b "stgb-269-r1" s269R1 (t "Fälschung beweiserheblicher Daten" fiveYearsOrFine) (h.abs1_269 s269R1),
   b "stgb-269-2" s269A2 "Der Versuch ist strafbar" (h.attempt s269A2),
   b "stgb-269-3r" s269A3r "Regelbeispiel für einen besonders schweren Fall (§ 267 Abs. 3)" (h.regular (h.abs1_269 s269A3r) s269A3r),
   b "stgb-269-3s" s269A3s (t "Besonders schwerer Fall" sixMonthsToTen) (h.severe (h.abs1_269 s269A3s) s269A3s),
   b "stgb-269-3q" s269A3q (t "Gewerbsmäßige Bandentat" oneToTen) (h.qual (h.abs1_269 s269A3q) s269A3q),
   b "stgb-269-3m" s269A3m (t "Minder schwerer Fall der Bandentat" sixMonthsToFive) (h.qualMild (h.abs1_269 s269A3m) s269A3m),
   b "stgb-270-a" s270A "Der Täuschung im Rechtsverkehr steht die fälschliche Beeinflussung einer Datenverarbeitung gleich" (h.deceive s270A),
   b "stgb-271-1" s271A1 "Mittelbare Falschbeurkundung" (h.abs1_271 s271A1),
   b "stgb-271-r1" s271R1 (t "Mittelbare Falschbeurkundung" threeYearsOrFine) (h.abs1_271 s271R1),
   b "stgb-271-2" s271A2 (t "Gebrauch einer falschen Beurkundung" threeYearsOrFine) (h.abs2_271 s271A2),
   b "stgb-271-3" s271A3 (t "Falschbeurkundung gegen Entgelt oder mit Bereicherungs- oder Schädigungsabsicht" threeMonthsToFive) (h.abs3_271 s271A3),
   b "stgb-271-4" s271A4 "Der Versuch ist strafbar" (h.attempt s271A4),
   b "stgb-273-1" s273A1 "Zur Täuschung im Rechtsverkehr" (h.deceive s273A1),
   b "stgb-273-n1" s273N1 "Entfernen, Unkenntlichmachen oder Unterdrücken einer Eintragung oder Seite" (h.n1_273 s273N1),
   b "stgb-273-n2" s273N2 "Gebrauch eines derart veränderten amtlichen Ausweises" (h.n2_273 s273N2),
   b "stgb-273-r1" s273R1 (t "Verändern von amtlichen Ausweisen" threeYearsOrFine) (h.abs1_273 s273R1),
   b "stgb-273-2" s273A2 "Der Versuch ist strafbar" (h.attempt s273A2),
   b "stgb-274-n1" s274N1 "Vernichten, Beschädigen oder Unterdrücken einer Urkunde oder technischen Aufzeichnung" (h.n1_274 s274N1),
   b "stgb-274-n2" s274N2 "Löschen, Unterdrücken oder Verändern beweiserheblicher Daten" (h.n2_274 s274N2),
   b "stgb-274-n3" s274N3 "Beseitigen oder Verändern einer Grenzbezeichnung" (h.n3_274 s274N3),
   b "stgb-274-r1" s274R1 (t "Urkundenunterdrückung" fiveYearsOrFine) (h.abs1_274 s274R1),
   b "stgb-274-2" s274A2 "Der Versuch ist strafbar" (h.attempt s274A2),
   b "stgb-275-n1" s275N1 "Vorrichtungen, die zur Fälschung geeignet sind" (h.n1_275 s275N1),
   b "stgb-275-n2" s275N2 "Papier der gesicherten Papierart" (h.n2_275 s275N2),
   b "stgb-275-n3" s275N3 "Vordrucke für amtliche Ausweise" (h.n3_275 s275N3),
   b "stgb-275-1" s275A1 "Vorbereitung der Fälschung von amtlichen Ausweisen" (.all [h.vors s275A1, f "Bereitet eine Fälschung von amtlichen Ausweisen vor" h.preparesForgery s275A1]),
   b "stgb-275-1v" s275A1v "Herstellen, Verschaffen, Feilhalten, Verwahren, Überlassen oder Ein- und Ausfuhr der Fälschungsmittel" (f "Stellt her, verschafft, hält feil, verwahrt, überlässt oder unternimmt Ein- oder Ausfuhr" h.handles s275A1v),
   b "stgb-275-r1" s275R1 (t "Vorbereitung der Fälschung von amtlichen Ausweisen" twoYearsOrFine) (h.pun275 s275R1),
   b "stgb-275-1a" s275B1 "Vorbereitung der Herstellung eines unrichtigen Impfausweises" (h.abs1a_275 s275B1),
   b "stgb-275-1ar" s275BR (t "Vorbereitung eines unrichtigen Impfausweises" twoYearsOrFine) (h.pun275a s275BR),
   b "stgb-275-2" s275A2 (t "Gewerbsmäßige oder bandenmäßige Vorbereitung" threeMonthsToFive) (h.abs2_275 s275A2),
   b "stgb-275-3" s275A3 "Nicht strafbar bei freiwilliger Aufgabe und Vernichtung der Fälschungsmittel (§ 149 Abs. 2 und 3)" (h.exempt275 s275A3),
   b "stgb-276-1o" s276A1o "Unechter oder verfälschter amtlicher Ausweis" (h.object276 s276A1o),
   b "stgb-276-n1" s276N1 "Einfuhr oder Ausfuhr eines falschen amtlichen Ausweises" (h.n1_276 s276N1),
   b "stgb-276-n2" s276N2 "Verschaffen, Verwahren oder Überlassen in der Absicht, den Gebrauch zur Täuschung zu ermöglichen" (h.n2_276 s276N2),
   b "stgb-276-r1" s276R1 (t "Verschaffen von falschen amtlichen Ausweisen" twoYearsOrFine) (h.abs1_276 s276R1),
   b "stgb-276-2" s276A2 (t "Gewerbsmäßiges oder bandenmäßiges Verschaffen" threeMonthsToFive) (h.abs2_276 s276A2),
   b "stgb-276a-a" s276aA "§§ 275 und 276 gelten auch für aufenthaltsrechtliche Papiere und Fahrzeugpapiere" (.any [h.res276a s276aA, h.veh276a s276aA]),
   b "stgb-276a-res" s276aR "Aufenthaltsrechtliche Papiere" (h.res276a s276aR),
   b "stgb-276a-veh" s276aV "Fahrzeugpapiere" (h.veh276a s276aV),
   b "stgb-277-1" s277A1 "Ausstellen eines Gesundheitszeugnisses unter falscher Berufsbezeichnung" (h.abs1_277 s277A1),
   b "stgb-277-r1" s277R1 (t "Unbefugtes Ausstellen von Gesundheitszeugnissen" oneYearOrFine) (h.pun277 s277R1),
   b "stgb-277-s1" s277S1 (t "Besonders schwerer Fall" threeMonthsToFive) (h.severe (h.abs1_277 s277S1) s277S1),
   b "stgb-277-s2" s277S2 "Regelbeispiel: gewerbsmäßig oder als Bandenmitglied unbefugt Impfnachweise oder Testzertifikate ausgestellt" (.all [h.abs1_277 s277S2, h.gangHealthCert s277S2]),
   b "stgb-278-1" s278A1 "Ausstellen eines unrichtigen Gesundheitszeugnisses" (h.abs1_278 s278A1),
   b "stgb-278-r1" s278R1 (t "Ausstellen unrichtiger Gesundheitszeugnisse" twoYearsOrFine) (h.abs1_278 s278R1),
   b "stgb-278-s1" s278S1 (t "Besonders schwerer Fall" threeMonthsToFive) (h.severe (h.abs1_278 s278S1) s278S1),
   b "stgb-278-s2" s278S2 "Regelbeispiel: gewerbsmäßig oder als Bandenmitglied unrichtig Impfnachweise oder Testzertifikate ausgestellt" (.all [h.abs1_278 s278S2, h.gangHealthCert s278S2]),
   b "stgb-279-1" s279A1 "Gebrauch eines Gesundheitszeugnisses der in den §§ 277 und 278 bezeichneten Art" (h.abs1_279 s279A1),
   b "stgb-279-r1" s279R1 (t "Gebrauch unrichtiger Gesundheitszeugnisse" oneYearOrFine) (h.pun279 s279R1),
   b "stgb-281-1a" s281A1a "Gebrauch eines für einen anderen ausgestellten Ausweispapiers" (h.a1_281 s281A1a),
   b "stgb-281-1b" s281A1b "Überlassen eines nicht für den anderen ausgestellten Ausweispapiers" (h.a2_281 s281A1b),
   b "stgb-281-r1" s281R1 (t "Missbrauch von Ausweispapieren" oneYearOrFine) (h.abs1_281 s281R1),
   b "stgb-281-2s" s281S2 "Der Versuch ist strafbar" (h.attempt s281S2),
   b "stgb-281-2" s281A2 "Gesundheitszeugnisse und als Ausweis verwendete Zeugnisse stehen einem Ausweispapier gleich" (h.equated281 s281A2)]

namespace Examples

def base : Act := { actor := "Anna Meier" }
/-- Der Täter speichert beweiserhebliche Daten so, dass eine unechte Urkunde vorläge. -/
def dataForgery : Act := { base with intent := .yes, deception := .yes, dataInfluence := .no, evData := .yes, stores := .yes, alters := .no, wouldForge := .yes, usesData := .no, aims := .yes, begun := .yes, completed := .yes, severeCase := .no, minor := .no, commercial := .no, gangMember := .no, gangFraud := .no, gangQual := .no, hugeLoss := .no, manyDocs := .no, endangers := .no, abuseOffice := .no }
def recording : Act := { base with intent := .yes, deception := .yes, causes := .yes, legallyRelevant := .yes, publicRecord := .yes, recorded := .yes, notOccurred := .yes, otherwise := .no, wrongCapacity := .no, otherPerson := .no, falseRecord := .no, usesFalseRecord := .no, forPay := .no, enrich := .no, harmOther := .no, aims := .yes, begun := .yes, completed := .yes }
def idChange : Act := { base with intent := .yes, deception := .yes, dataInfluence := .no, officialId := .yes, alterEntry := .yes, removesPage := .no, alteredId := .no, usesAltered := .no, coveredElsewhere := .no, aims := .yes, begun := .yes, completed := .yes }
def suppress : Act := { base with intent := .yes, docOrRecord := .yes, notOwn := .yes, harmIntent := .yes, destroysDoc := .yes, evData := .no, noDispose := .no, manipulatesData := .no, boundaryMark := .no, movesMark := .no, aims := .yes, begun := .yes, completed := .yes }
def prepare : Act := { base with intent := .yes, officialId := .yes, residencePaper := .no, vehiclePaper := .no, devices := .yes, paper := .no, forms := .no, preparesForgery := .yes, handles := .yes, preparesVaccPass := .no, documentsFakeVacc := .no, completedBlank := .no, commercial := .no, gangMember := .no, gangId := .no, voluntary := .no, givesUp := .no, meansDestroyed := .no }
def procure : Act := { base with intent := .yes, fakeId := .yes, falseRecordId := .no, officialId := .yes, residencePaper := .no, vehiclePaper := .no, importExport := .yes, enablesUse := .no, obtains := .no, commercial := .no, gangMember := .no, gangId := .no }
def doctor : Act := { base with intent := .yes, deception := .yes, dataInfluence := .no, falseTitle := .yes, issuesCert := .yes, physician := .no, incorrectCert := .no, heavierElsewhere := .no, commercial := .no, gangMember := .no, gangHealth := .no, vaccCert := .no, severeCase := .no, usesHealthCert := .no }
def misuse : Act := { base with intent := .yes, deception := .yes, dataInfluence := .no, idPaper := .yes, healthCert := .no, usedAsId := .no, issuedForAnother := .yes, usesPaper := .yes, handsOver := .no, notForRecipient := .no, aims := .yes, begun := .yes, completed := .yes }

theorem data_forgery_needs_evidential_data_a_forged_document_and_deception_and_the_regular_examples_raise_the_range :
    (dataForgery.abs1_269 s269R1).established ∧
    (dataForgery.alt1_269 s269A1a).established ∧
    (({ dataForgery with deception := .no, dataInfluence := .yes } : Act).abs1_269 s269R1).established ∧
    (({ dataForgery with deception := .no } : Act).abs1_269 s269R1).established == false ∧
    (({ dataForgery with deception := .unknown, dataInfluence := .unknown } : Act).abs1_269 s269R1).established == false ∧
    (({ dataForgery with evData := .no } : Act).abs1_269 s269R1).established == false ∧
    (({ dataForgery with wouldForge := .no } : Act).abs1_269 s269R1).established == false ∧
    (({ dataForgery with stores := .no } : Act).alt1_269 s269A1a).established == false ∧
    (({ dataForgery with stores := .no, alters := .yes } : Act).alt1_269 s269A1a).established ∧
    (({ dataForgery with intent := .no } : Act).abs1_269 s269R1).established == false ∧
    (({ dataForgery with stores := .no, usesData := .yes } : Act).alt2_269 s269A1b).established ∧
    (({ dataForgery with usesData := .no } : Act).alt2_269 s269A1b).established == false ∧
    (({ dataForgery with completed := .no } : Act).attempt s269A2).established ∧
    (dataForgery.attempt s269A2).established == false ∧
    (({ dataForgery with completed := .unknown } : Act).attempt s269A2).established == false ∧
    (({ dataForgery with hugeLoss := .yes } : Act).regular (dataForgery.abs1_269 s269A3r) s269A3r).established ∧
    (dataForgery.regular (dataForgery.abs1_269 s269A3r) s269A3r).established == false ∧
    (({ dataForgery with gangMember := .yes, gangFraud := .no, commercial := .no } : Act).regular (dataForgery.abs1_269 s269A3r) s269A3r).established == false ∧
    (({ dataForgery with commercial := .yes } : Act).regular (dataForgery.abs1_269 s269A3r) s269A3r).established ∧
    (({ dataForgery with severeCase := .yes } : Act).severe (dataForgery.abs1_269 s269A3s) s269A3s).established ∧
    (dataForgery.severe (dataForgery.abs1_269 s269A3s) s269A3s).established == false ∧
    (({ dataForgery with gangMember := .yes, gangQual := .yes, commercial := .yes } : Act).qual (dataForgery.abs1_269 s269A3q) s269A3q).established ∧
    (({ dataForgery with gangMember := .yes, gangQual := .no, commercial := .yes } : Act).qual (dataForgery.abs1_269 s269A3q) s269A3q).established == false ∧
    (({ dataForgery with gangMember := .yes, gangQual := .yes, commercial := .no } : Act).qual (dataForgery.abs1_269 s269A3q) s269A3q).established == false ∧
    (({ dataForgery with gangMember := .yes, gangQual := .yes, commercial := .yes, minor := .yes } : Act).qualMild (dataForgery.abs1_269 s269A3m) s269A3m).established ∧
    (({ dataForgery with gangMember := .yes, gangQual := .yes, commercial := .yes, minor := .no } : Act).qualMild (dataForgery.abs1_269 s269A3m) s269A3m).established == false ∧
    (({ dataForgery with deception := .no, dataInfluence := .yes } : Act).deceive s270A).established ∧
    (({ dataForgery with deception := .no, dataInfluence := .no } : Act).deceive s270A).established == false ∧
    fiveYearsOrFine.valid ∧ sixMonthsToTen.valid ∧ oneToTen.valid ∧ sixMonthsToFive.valid := by
  decide +kernel

theorem indirect_false_recording_needs_the_untrue_content_in_public_records_and_the_qualification_needs_pay_or_intent :
    (recording.abs1_271 s271R1).established ∧
    (({ recording with notOccurred := .no, otherPerson := .yes } : Act).abs1_271 s271A1).established ∧
    (({ recording with notOccurred := .no, wrongCapacity := .yes } : Act).abs1_271 s271A1).established ∧
    (({ recording with notOccurred := .no } : Act).abs1_271 s271A1).established == false ∧
    (({ recording with notOccurred := .no, otherwise := .yes } : Act).abs1_271 s271A1).established ∧
    (({ recording with causes := .no } : Act).abs1_271 s271A1).established == false ∧
    (({ recording with publicRecord := .no } : Act).abs1_271 s271A1).established == false ∧
    (({ recording with legallyRelevant := .no } : Act).abs1_271 s271A1).established == false ∧
    (({ recording with recorded := .unknown } : Act).abs1_271 s271A1).established == false ∧
    (({ recording with intent := .no } : Act).abs1_271 s271A1).established == false ∧
    (({ recording with causes := .no, falseRecord := .yes, usesFalseRecord := .yes } : Act).abs2_271 s271A2).established ∧
    (({ recording with causes := .no, falseRecord := .yes, usesFalseRecord := .yes, deception := .no } : Act).abs2_271 s271A2).established == false ∧
    (({ recording with causes := .no, falseRecord := .yes, usesFalseRecord := .yes, deception := .no, dataInfluence := .yes } : Act).abs2_271 s271A2).established ∧
    (({ recording with causes := .no, falseRecord := .no, usesFalseRecord := .yes } : Act).abs2_271 s271A2).established == false ∧
    (({ recording with forPay := .yes } : Act).abs3_271 s271A3).established ∧
    (({ recording with enrich := .yes } : Act).abs3_271 s271A3).established ∧
    (({ recording with harmOther := .yes } : Act).abs3_271 s271A3).established ∧
    (recording.abs3_271 s271A3).established == false ∧
    (({ recording with forPay := .yes, causes := .no } : Act).abs3_271 s271A3).established == false ∧
    (({ recording with completed := .no } : Act).attempt s271A4).established ∧
    (recording.attempt s271A4).established == false ∧
    threeYearsOrFine.valid ∧ threeMonthsToFive.valid := by
  decide +kernel

theorem altering_official_ids_is_subsidiary_and_suppression_needs_the_intent_to_harm_and_another_documents_ownership :
    (idChange.abs1_273 s273R1).established ∧
    (idChange.n1_273 s273N1).established ∧
    (({ idChange with alterEntry := .no, removesPage := .yes } : Act).n1_273 s273N1).established ∧
    (({ idChange with alterEntry := .no } : Act).n1_273 s273N1).established == false ∧
    (({ idChange with officialId := .no } : Act).n1_273 s273N1).established == false ∧
    (({ idChange with alterEntry := .no, alteredId := .yes, usesAltered := .yes } : Act).n2_273 s273N2).established ∧
    (({ idChange with alterEntry := .no, alteredId := .yes, usesAltered := .no } : Act).abs1_273 s273R1).established == false ∧
    (({ idChange with coveredElsewhere := .yes } : Act).abs1_273 s273R1).established == false ∧
    (({ idChange with coveredElsewhere := .unknown } : Act).abs1_273 s273R1).established == false ∧
    (({ idChange with deception := .no } : Act).abs1_273 s273R1).established == false ∧
    (({ idChange with deception := .no, dataInfluence := .yes } : Act).abs1_273 s273R1).established ∧
    (({ idChange with completed := .no } : Act).attempt s273A2).established ∧
    (suppress.abs1_274 s274R1).established ∧
    (suppress.n1_274 s274N1).established ∧
    (({ suppress with notOwn := .no } : Act).n1_274 s274N1).established == false ∧
    (({ suppress with harmIntent := .no } : Act).abs1_274 s274R1).established == false ∧
    (({ suppress with destroysDoc := .no } : Act).abs1_274 s274R1).established == false ∧
    (({ suppress with docOrRecord := .no } : Act).abs1_274 s274R1).established == false ∧
    (({ suppress with intent := .no } : Act).abs1_274 s274R1).established == false ∧
    (({ suppress with docOrRecord := .no, evData := .yes, noDispose := .yes, manipulatesData := .yes } : Act).n2_274 s274N2).established ∧
    (({ suppress with docOrRecord := .no, evData := .yes, noDispose := .no, manipulatesData := .yes } : Act).abs1_274 s274R1).established == false ∧
    (({ suppress with docOrRecord := .no, boundaryMark := .yes, movesMark := .yes } : Act).n3_274 s274N3).established ∧
    (({ suppress with docOrRecord := .no, boundaryMark := .yes, movesMark := .unknown } : Act).abs1_274 s274R1).established == false ∧
    (({ suppress with completed := .no } : Act).attempt s274A2).established ∧
    threeYearsOrFine.valid ∧ fiveYearsOrFine.valid := by
  decide +kernel

theorem preparing_and_procuring_false_ids_need_the_object_the_dealing_and_the_extension_to_residence_and_vehicle_papers :
    (prepare.pun275 s275R1).established ∧
    (prepare.n1_275 s275N1).established ∧
    (({ prepare with devices := .no, paper := .yes } : Act).n2_275 s275N2).established ∧
    (({ prepare with devices := .no, forms := .yes } : Act).n3_275 s275N3).established ∧
    (({ prepare with devices := .no } : Act).abs1_275 s275R1).established == false ∧
    (({ prepare with handles := .no } : Act).abs1_275 s275R1).established == false ∧
    (({ prepare with preparesForgery := .no } : Act).abs1_275 s275R1).established == false ∧
    (({ prepare with officialId := .no } : Act).abs1_275 s275R1).established == false ∧
    (({ prepare with officialId := .no, residencePaper := .yes } : Act).abs1_275 s275R1).established ∧
    (({ prepare with officialId := .no, vehiclePaper := .yes } : Act).abs1_275 s275R1).established ∧
    (({ prepare with officialId := .no, residencePaper := .yes } : Act).res276a s276aR).established ∧
    (({ prepare with officialId := .no, vehiclePaper := .yes } : Act).veh276a s276aV).established ∧
    (({ prepare with officialId := .no, residencePaper := .yes } : Act).veh276a s276aV).established == false ∧
    (({ prepare with officialId := .no, residencePaper := .no, vehiclePaper := .no } : Act).abs1_275 s275R1).established == false ∧
    (({ prepare with intent := .no } : Act).abs1_275 s275R1).established == false ∧
    (({ prepare with voluntary := .yes, givesUp := .yes, meansDestroyed := .yes } : Act).exempt275 s275A3).established ∧
    (({ prepare with voluntary := .yes, givesUp := .yes, meansDestroyed := .yes } : Act).pun275 s275R1).established == false ∧
    (({ prepare with voluntary := .no } : Act).exempt275 s275A3).established == false ∧
    (({ prepare with voluntary := .unknown, givesUp := .unknown, meansDestroyed := .unknown } : Act).pun275 s275R1).established == false ∧
    (({ prepare with devices := .no, documentsFakeVacc := .yes, preparesVaccPass := .yes } : Act).abs1a_275 s275B1).established ∧
    (({ prepare with devices := .no, preparesVaccPass := .yes, completedBlank := .yes } : Act).abs1a_275 s275B1).established ∧
    (({ prepare with preparesVaccPass := .yes, completedBlank := .yes, handles := .no } : Act).abs1a_275 s275B1).established == false ∧
    (({ prepare with preparesVaccPass := .no, completedBlank := .yes } : Act).abs1a_275 s275B1).established == false ∧
    (({ prepare with commercial := .yes } : Act).abs2_275 s275A2).established ∧
    (({ prepare with gangMember := .yes, gangId := .yes } : Act).abs2_275 s275A2).established ∧
    (({ prepare with gangMember := .yes, gangId := .no } : Act).abs2_275 s275A2).established == false ∧
    (prepare.abs2_275 s275A2).established == false ∧
    (procure.abs1_276 s276R1).established ∧
    (procure.n1_276 s276N1).established ∧
    (({ procure with importExport := .no } : Act).abs1_276 s276R1).established == false ∧
    (({ procure with importExport := .no, enablesUse := .yes, obtains := .yes } : Act).n2_276 s276N2).established ∧
    (({ procure with importExport := .no, enablesUse := .no, obtains := .yes } : Act).abs1_276 s276R1).established == false ∧
    (({ procure with fakeId := .no, falseRecordId := .yes } : Act).object276 s276A1o).established ∧
    (({ procure with fakeId := .no, falseRecordId := .no } : Act).abs1_276 s276R1).established == false ∧
    (({ procure with officialId := .no } : Act).abs1_276 s276R1).established == false ∧
    (({ procure with officialId := .no, vehiclePaper := .yes } : Act).abs1_276 s276R1).established ∧
    (({ procure with commercial := .yes } : Act).abs2_276 s276A2).established ∧
    (procure.abs2_276 s276A2).established == false ∧
    twoYearsOrFine.valid ∧ threeMonthsToFive.valid := by
  decide +kernel

theorem health_certificates_and_id_misuse_need_the_title_the_untruth_the_use_and_subsidiarity :
    (doctor.pun277 s277R1).established ∧
    (({ doctor with falseTitle := .no } : Act).abs1_277 s277A1).established == false ∧
    (({ doctor with issuesCert := .no } : Act).abs1_277 s277A1).established == false ∧
    (({ doctor with deception := .no, dataInfluence := .no } : Act).abs1_277 s277A1).established == false ∧
    (({ doctor with heavierElsewhere := .yes } : Act).pun277 s277R1).established == false ∧
    (({ doctor with heavierElsewhere := .unknown } : Act).pun277 s277R1).established == false ∧
    (({ doctor with severeCase := .yes } : Act).severe (doctor.abs1_277 s277S1) s277S1).established ∧
    (doctor.severe (doctor.abs1_277 s277S1) s277S1).established == false ∧
    (({ doctor with commercial := .yes, vaccCert := .yes } : Act).gangHealthCert s277S2).established ∧
    (({ doctor with commercial := .yes, vaccCert := .no } : Act).gangHealthCert s277S2).established == false ∧
    (({ doctor with gangMember := .yes, gangHealth := .yes, vaccCert := .yes } : Act).gangHealthCert s277S2).established ∧
    (({ doctor with gangMember := .yes, gangHealth := .no, vaccCert := .yes } : Act).gangHealthCert s277S2).established == false ∧
    (({ doctor with falseTitle := .no, physician := .yes, incorrectCert := .yes } : Act).abs1_278 s278R1).established ∧
    (({ doctor with falseTitle := .no, physician := .yes, incorrectCert := .no } : Act).abs1_278 s278R1).established == false ∧
    (({ doctor with falseTitle := .no, physician := .no, incorrectCert := .yes } : Act).abs1_278 s278R1).established == false ∧
    (({ doctor with usesHealthCert := .yes } : Act).pun279 s279R1).established ∧
    (({ doctor with usesHealthCert := .yes, heavierElsewhere := .yes } : Act).pun279 s279R1).established == false ∧
    (({ doctor with usesHealthCert := .no } : Act).abs1_279 s279A1).established == false ∧
    (misuse.abs1_281 s281R1).established ∧
    (misuse.a1_281 s281A1a).established ∧
    (({ misuse with issuedForAnother := .no } : Act).abs1_281 s281R1).established == false ∧
    (({ misuse with usesPaper := .no } : Act).abs1_281 s281R1).established == false ∧
    (({ misuse with deception := .no } : Act).abs1_281 s281R1).established == false ∧
    (({ misuse with issuedForAnother := .no, usesPaper := .no, handsOver := .yes, notForRecipient := .yes } : Act).a2_281 s281A1b).established ∧
    (({ misuse with issuedForAnother := .no, usesPaper := .no, handsOver := .yes, notForRecipient := .no } : Act).abs1_281 s281R1).established == false ∧
    (({ misuse with idPaper := .no } : Act).abs1_281 s281R1).established == false ∧
    (({ misuse with idPaper := .no, healthCert := .yes } : Act).abs1_281 s281R1).established ∧
    (({ misuse with idPaper := .no, usedAsId := .yes } : Act).equated281 s281A2).established ∧
    (misuse.equated281 s281A2).established == false ∧
    (({ misuse with completed := .no } : Act).attempt s281S2).established ∧
    (misuse.attempt s281S2).established == false ∧
    oneYearOrFine.valid ∧ twoYearsOrFine.valid ∧ threeMonthsToFive.valid := by
  decide +kernel

private def demo (id description : String) (h : Act) : PackageCase :=
  ⟨"stgb-" ++ id, description, h.findings, none, [],
    ["Vorsatz, Täuschungsabsicht, Eigenschaft der Daten, Urkunden und Ausweise, Handlungsformen, Gewerbsmäßigkeit, Bandenzweck, Gesamtwürdigung und minder schwerer Fall sind festgestellt."]⟩

def cases : List PackageCase := [
  demo "269-store" "Der Täter speichert beweiserhebliche Daten zur Täuschung so, dass bei ihrer Wahrnehmung eine unechte Urkunde vorläge." dataForgery,
  demo "269-alter" "Der Täter verändert gespeicherte beweiserhebliche Daten." { dataForgery with stores := .no, alters := .yes },
  demo "269-use" "Der Täter gebraucht derart gespeicherte Daten zur Täuschung." { dataForgery with stores := .no, usesData := .yes },
  demo "269-data-processing" "Der Täter beeinflusst fälschlich eine Datenverarbeitung im Rechtsverkehr." { dataForgery with deception := .no, dataInfluence := .yes },
  demo "269-no-deception" "Es fehlt die Täuschung im Rechtsverkehr." { dataForgery with deception := .no },
  demo "269-not-evidential" "Die Daten sind nicht beweiserheblich." { dataForgery with evData := .no },
  demo "269-no-document" "Bei Wahrnehmung läge keine unechte oder verfälschte Urkunde vor." { dataForgery with wouldForge := .no },
  demo "269-attempt" "Der Täter setzt zur Tat an, sie wird nicht vollendet." { dataForgery with completed := .no },
  demo "269-regular-example" "Die Tat führt einen Vermögensverlust großen Ausmaßes herbei." { dataForgery with hugeLoss := .yes },
  demo "269-severe" "Vermögensverlust großen Ausmaßes, besonders schwerer Fall nach der Gesamtwürdigung." { dataForgery with hugeLoss := .yes, severeCase := .yes },
  demo "269-gang" "Der Täter handelt gewerbsmäßig als Mitglied einer Bande, die auf Urkundenfälschung gerichtet ist." { dataForgery with commercial := .yes, gangMember := .yes, gangQual := .yes },
  demo "269-gang-minor" "Die gewerbsmäßige Bandentat ist ein minder schwerer Fall." { dataForgery with commercial := .yes, gangMember := .yes, gangQual := .yes, minor := .yes },
  demo "270-data-processing" "Der Täter beeinflusst fälschlich eine Datenverarbeitung im Rechtsverkehr." { dataForgery with deception := .no, dataInfluence := .yes },
  demo "270-neither" "Weder Täuschung noch fälschliche Datenbeeinflussung." { dataForgery with deception := .no, dataInfluence := .no },
  demo "271-recording" "Der Täter bewirkt, dass ein nicht geschehener Vorgang in einem öffentlichen Register beurkundet wird." recording,
  demo "271-other-person" "Die Erklärung ist von einer anderen Person abgegeben." { recording with notOccurred := .no, otherPerson := .yes },
  demo "271-no-untruth" "Die beurkundete Tatsache ist wahr." { recording with notOccurred := .no },
  demo "271-private" "Die Eintragung steht nicht in einer öffentlichen Urkunde." { recording with publicRecord := .no },
  demo "271-use" "Der Täter gebraucht eine falsche Beurkundung zur Täuschung." { recording with causes := .no, falseRecord := .yes, usesFalseRecord := .yes },
  demo "271-use-no-deception" "Der Täter gebraucht die falsche Beurkundung ohne Täuschung im Rechtsverkehr." { recording with causes := .no, falseRecord := .yes, usesFalseRecord := .yes, deception := .no },
  demo "271-paid" "Der Täter handelt gegen Entgelt." { recording with forPay := .yes },
  demo "271-enrich" "Der Täter will sich bereichern." { recording with enrich := .yes },
  demo "271-attempt" "Der Täter setzt an, die Beurkundung zu bewirken, sie unterbleibt." { recording with completed := .no },
  demo "273-removal" "Der Täter macht eine Eintragung in einem Reisepass unkenntlich." idChange,
  demo "273-page" "Der Täter entfernt eine Seite aus dem Pass." { idChange with alterEntry := .no, removesPage := .yes },
  demo "273-use" "Der Täter gebraucht einen derart veränderten Ausweis." { idChange with alterEntry := .no, alteredId := .yes, usesAltered := .yes },
  demo "273-covered" "Die Tat ist in § 267 mit Strafe bedroht." { idChange with coveredElsewhere := .yes },
  demo "273-no-deception" "Es fehlt die Täuschung im Rechtsverkehr." { idChange with deception := .no },
  demo "273-no-id" "Das Dokument ist kein amtlicher Ausweis." { idChange with officialId := .no },
  demo "273-attempt" "Der Täter setzt an, die Eintragung unkenntlich zu machen." { idChange with completed := .no },
  demo "274-document" "Der Täter vernichtet eine fremde Urkunde, um dem Eigentümer zu schaden." suppress,
  demo "274-own" "Die Urkunde gehört dem Täter ausschließlich." { suppress with notOwn := .no },
  demo "274-no-harm-intent" "Dem Täter fehlt die Nachteilszufügungsabsicht." { suppress with harmIntent := .no },
  demo "274-data" "Der Täter löscht Daten, über die er nicht verfügen darf." { suppress with docOrRecord := .no, evData := .yes, noDispose := .yes, manipulatesData := .yes },
  demo "274-boundary" "Der Täter verrückt einen Grenzstein." { suppress with docOrRecord := .no, boundaryMark := .yes, movesMark := .yes },
  demo "274-attempt" "Der Täter setzt an, die Urkunde zu vernichten." { suppress with completed := .no },
  demo "275-devices" "Der Täter verschafft sich Druckplatten für amtliche Ausweise." prepare,
  demo "275-paper" "Der Täter verwahrt gesichertes Papier für amtliche Ausweise." { prepare with devices := .no, paper := .yes },
  demo "275-forms" "Der Täter hält Vordrucke für amtliche Ausweise feil." { prepare with devices := .no, forms := .yes },
  demo "275-no-object" "Es handelt sich um keine der genannten Fälschungsmittel." { prepare with devices := .no },
  demo "275-residence" "Der Täter bereitet die Fälschung aufenthaltsrechtlicher Papiere vor." { prepare with officialId := .no, residencePaper := .yes },
  demo "275-withdrawal" "Der Täter gibt freiwillig auf und vernichtet die Fälschungsmittel." { prepare with voluntary := .yes, givesUp := .yes, meansDestroyed := .yes },
  demo "275-vaccination" "Der Täter dokumentiert in einem Blankett-Impfausweis eine nicht erfolgte Impfung." { prepare with devices := .no, handles := .no, preparesForgery := .no, preparesVaccPass := .yes, documentsFakeVacc := .yes },
  demo "275-completed-blank" "Der Täter verschafft sich einen ausgefüllten Blankett-Impfausweis." { prepare with devices := .no, preparesForgery := .no, preparesVaccPass := .yes, completedBlank := .yes },
  demo "275-commercial" "Der Täter handelt gewerbsmäßig." { prepare with commercial := .yes },
  demo "275-gang" "Der Täter ist Mitglied einer auf diese Taten gerichteten Bande." { prepare with gangMember := .yes, gangId := .yes },
  demo "276-import" "Der Täter führt einen unechten amtlichen Ausweis ein." procure,
  demo "276-obtain" "Der Täter verschafft sich einen unechten Ausweis, um ihn gebrauchen zu lassen." { procure with importExport := .no, enablesUse := .yes, obtains := .yes },
  demo "276-no-intent-to-enable" "Dem Täter fehlt die Absicht, den Gebrauch zu ermöglichen." { procure with importExport := .no, enablesUse := .no, obtains := .yes },
  demo "276-genuine" "Der Ausweis ist weder unecht noch verfälscht." { procure with fakeId := .no },
  demo "276-vehicle" "Der Täter führt gefälschte Fahrzeugpapiere ein." { procure with officialId := .no, vehiclePaper := .yes },
  demo "276-commercial" "Der Täter handelt gewerbsmäßig." { procure with commercial := .yes },
  demo "276a-residence" "Ein gefälschter Aufenthaltstitel wird eingeführt." { procure with officialId := .no, residencePaper := .yes },
  demo "276a-vehicle" "Ein gefälschter Fahrzeugschein wird eingeführt." { procure with officialId := .no, vehiclePaper := .yes },
  demo "276a-neither" "Weder aufenthaltsrechtliches Papier noch Fahrzeugpapier." { procure with officialId := .no },
  demo "277-title" "Der Täter stellt unter der Bezeichnung als Arzt ein Gesundheitszeugnis aus." doctor,
  demo "277-no-title" "Der Täter führt keine falsche Bezeichnung." { doctor with falseTitle := .no },
  demo "277-heavier" "Die Tat ist anderweitig mit schwererer Strafe bedroht." { doctor with heavierElsewhere := .yes },
  demo "277-severe" "Besonders schwerer Fall nach der Gesamtwürdigung." { doctor with severeCase := .yes },
  demo "277-vaccination" "Der Täter stellt gewerbsmäßig Impfnachweise unbefugt aus." { doctor with commercial := .yes, vaccCert := .yes },
  demo "277-commercial-no-certificate" "Gewerbsmäßig, aber keine Impfnachweise." { doctor with commercial := .yes, vaccCert := .no },
  demo "278-incorrect" "Ein Arzt stellt ein unrichtiges Zeugnis aus." { doctor with falseTitle := .no, physician := .yes, incorrectCert := .yes },
  demo "278-correct" "Das Zeugnis ist richtig." { doctor with falseTitle := .no, physician := .yes, incorrectCert := .no },
  demo "278-no-physician" "Der Aussteller ist keine approbierte Medizinalperson." { doctor with falseTitle := .no, physician := .no, incorrectCert := .yes },
  demo "278-severe" "Besonders schwerer Fall nach der Gesamtwürdigung." { doctor with falseTitle := .no, physician := .yes, incorrectCert := .yes, severeCase := .yes },
  demo "278-vaccination" "Der Täter stellt gewerbsmäßig unrichtige Impfnachweise aus." { doctor with falseTitle := .no, physician := .yes, incorrectCert := .yes, commercial := .yes, vaccCert := .yes },
  demo "279-use" "Der Täter gebraucht ein unrichtiges Gesundheitszeugnis." { doctor with usesHealthCert := .yes },
  demo "279-heavier" "Die Tat ist anderweitig mit schwererer Strafe bedroht." { doctor with usesHealthCert := .yes, heavierElsewhere := .yes },
  demo "279-no-use" "Der Täter gebraucht das Zeugnis nicht." { doctor with usesHealthCert := .no },
  demo "281-use" "Der Täter legt den Ausweis eines anderen zur Täuschung vor." misuse,
  demo "281-hand-over" "Der Täter überlässt einem anderen einen nicht für diesen ausgestellten Ausweis." { misuse with issuedForAnother := .no, usesPaper := .no, handsOver := .yes, notForRecipient := .yes },
  demo "281-own-id" "Der Ausweis ist für den Täter selbst ausgestellt." { misuse with issuedForAnother := .no },
  demo "281-no-deception" "Es fehlt die Täuschung im Rechtsverkehr." { misuse with deception := .no },
  demo "281-health-certificate" "Der Täter gebraucht ein fremdes Gesundheitszeugnis wie einen Ausweis." { misuse with idPaper := .no, healthCert := .yes },
  demo "281-used-as-id" "Ein Zeugnis wird im Verkehr als Ausweis verwendet." { misuse with idPaper := .no, usedAsId := .yes },
  demo "281-attempt" "Der Täter setzt an, den Ausweis zu gebrauchen." { misuse with completed := .no }
]

end Examples

def package : Package := ⟨"document-forgery",
  "Fälschung beweiserheblicher Daten, mittelbare Falschbeurkundung, Verändern von Ausweisen, Urkundenunterdrückung, Fälschungsvorbereitung, falsche Ausweise, Gesundheitszeugnisse und Missbrauch von Ausweispapieren nach §§ 269 bis 281 StGB",
  Examples.cases⟩

end GermanLegalLean.StGB.DocumentForgery
