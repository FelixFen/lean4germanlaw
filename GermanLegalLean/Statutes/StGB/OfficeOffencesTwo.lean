import GermanLegalLean.Statutes.StGB.Mitigation

namespace GermanLegalLean.StGB.OfficeOffencesTwo

open BGB (Branch Package PackageCase)
open Mitigation (Range)

abbrev s353b_1_secret := "stgb.353b.1.1.secret-entrusted-or-otherwise-become-known"
abbrev s353b_1n1 := "stgb.353b.1.1.1.public-official-holding-the-secret"
abbrev s353b_1n2 := "stgb.353b.1.1.2.person-especially-obliged-for-the-public-service"
abbrev s353b_1n3 := "stgb.353b.1.1.3.person-exercising-staff-representation-functions"
abbrev s353b_1n4 := "stgb.353b.1.1.4.european-public-official"
abbrev s353b_1_disc := "stgb.353b.1.1.disclosing-without-authority"
abbrev s353b_1_end := "stgb.353b.1.1.thereby-endangering-important-public-interests"
abbrev s353b_1_pun := "stgb.353b.1.1.punishment-for-breach-of-official-secrecy"
abbrev s353b_1s2_act := "stgb.353b.1.2.negligent-endangering-of-important-public-interests"
abbrev s353b_1s2_pun := "stgb.353b.1.2.punishment-for-negligent-endangering"
abbrev s353b_2_apart := "stgb.353b.2.1.apart-from-the-cases-of-paragraph-1"
abbrev s353b_2_item := "stgb.353b.2.1.disclosing-an-item-or-a-message-without-authority"
abbrev s353b_2n1 := "stgb.353b.2.1.1.bound-by-a-resolution-of-a-legislative-body"
abbrev s353b_2n2 := "stgb.353b.2.1.2.formally-bound-by-another-official-body"
abbrev s353b_2_pass := "stgb.353b.2.1.letting-reach-another-or-making-public"
abbrev s353b_2_end := "stgb.353b.2.1.thereby-endangering-important-public-interests"
abbrev s353b_2_pun := "stgb.353b.2.1.punishment-for-breach-of-a-special-duty-of-secrecy"
abbrev s353b_3 := "stgb.353b.3.1.attempt-punishable"
abbrev s353b_3a_person := "stgb.353b.3a.1.aid-by-a-person-named-in-section-53-code-of-criminal-procedure"
abbrev s353b_3a_limit := "stgb.353b.3a.1.limited-to-receipt-evaluation-or-publication"
abbrev s353b_3a_eff := "stgb.353b.3a.1.aid-is-not-unlawful"
abbrev s353b_4_1 := "stgb.353b.4.1.prosecution-only-with-authorisation"
abbrev s353b_4_2 := "stgb.353b.4.2.authorisation-is-granted-by-the-competent-body"
abbrev s353b_4_2n1 := "stgb.353b.4.2.1.president-of-the-legislative-body"
abbrev s353b_4_2n1a := "stgb.353b.4.2.1.a.paragraph-1-secret-learned-in-legislative-service"
abbrev s353b_4_2n1b := "stgb.353b.4.2.1.b.paragraph-2-number-1"
abbrev s353b_4_2n2 := "stgb.353b.4.2.2.highest-federal-authority"
abbrev s353b_4_2n2a := "stgb.353b.4.2.2.a.paragraph-1-secret-learned-at-a-federal-body"
abbrev s353b_4_2n2b := "stgb.353b.4.2.2.b.paragraph-2-number-2-bound-by-a-federal-body"
abbrev s353b_4_2n3 := "stgb.353b.4.2.3.federal-government-for-european-officials"
abbrev s353b_4_2n4 := "stgb.353b.4.2.4.highest-state-authority-in-all-other-cases"
abbrev s353b_4_3 := "stgb.353b.4.3.request-of-the-european-service-is-also-required"
abbrev s353d_pun := "stgb.353d.1.punishment-for-forbidden-reports-on-court-hearings"
abbrev s353d_n1 := "stgb.353d.1.1.public-report-against-a-statutory-ban"
abbrev s353d_n2 := "stgb.353d.1.2.disclosure-against-a-court-imposed-duty-of-silence"
abbrev s353d_n3 := "stgb.353d.1.3.verbatim-publication-of-documents-before-public-discussion"
abbrev s355_1_unauth := "stgb.355.1.1.without-authority"
abbrev s355_1n1 := "stgb.355.1.1.1.personal-data-learned-as-an-official"
abbrev s355_1n1a := "stgb.355.1.1.1.a.tax-administrative-audit-or-court-proceeding"
abbrev s355_1n1b := "stgb.355.1.1.1.b.criminal-or-fine-proceeding-concerning-tax"
abbrev s355_1n1c := "stgb.355.1.1.1.c.further-processing-or-other-official-occasion"
abbrev s355_1n2 := "stgb.355.1.1.2.trade-or-business-secret-learned-as-an-official"
abbrev s355_1_act := "stgb.355.1.1.disclosing-or-exploiting"
abbrev s355_pun := "stgb.355.1.1.punishment-for-breach-of-tax-secrecy"
abbrev s355_1s2 := "stgb.355.1.2.data-retrieved-without-authority-count-as-learned-in-the-proceeding"
abbrev s355_1s3 := "stgb.355.1.3.information-on-deceased-persons-and-entities-equals-personal-data"
abbrev s355_2 := "stgb.355.2.1.persons-equated-with-officials"
abbrev s355_2n1 := "stgb.355.2.1.1.persons-especially-obliged-for-the-public-service"
abbrev s355_2n2 := "stgb.355.2.1.2.experts-called-in-officially"
abbrev s355_2n3 := "stgb.355.2.1.3.holders-of-church-offices"
abbrev s355_3s1 := "stgb.355.3.1.prosecution-only-upon-application-of-the-superior-or-the-injured-person"
abbrev s355_3s2 := "stgb.355.3.2.head-of-the-authority-may-also-apply-for-acts-of-experts"
abbrev s356_1_subj := "stgb.356.1.1.lawyer-or-other-legal-counsel"
abbrev s356_1_matters := "stgb.356.1.1.in-the-matters-entrusted-to-him-in-that-capacity"
abbrev s356_1_act := "stgb.356.1.1.serving-both-parties-in-breach-of-duty"
abbrev s356_1_pun := "stgb.356.1.1.punishment-for-breach-of-duty-to-a-party"
abbrev s356_2_act := "stgb.356.2.1.acting-with-the-consent-of-the-opponent-to-the-detriment-of-his-party"
abbrev s356_2_pun := "stgb.356.2.1.punishment-for-collusive-breach-of-duty"
abbrev s357_1_subj := "stgb.357.1.1.superior-and-subordinates"
abbrev s357_1_induce := "stgb.357.1.1.inducing-or-attempting-to-induce-an-unlawful-act-in-office"
abbrev s357_1_allow := "stgb.357.1.1.allowing-such-an-unlawful-act-to-happen"
abbrev s357_1_pun := "stgb.357.1.1.forfeiting-the-penalty-threatened-for-that-act"
abbrev s357_2_subj := "stgb.357.2.1.official-charged-with-supervision-or-control"
abbrev s357_2_cond := "stgb.357.2.1.act-concerns-the-business-under-supervision"
abbrev s357_2_eff := "stgb.357.2.1.same-provision-applies-to-the-supervising-official"
abbrev s358_sentence := "stgb.358.1.custodial-sentence-of-at-least-six-months"
abbrev s358_offences := "stgb.358.1.conviction-for-a-listed-offence"
abbrev s358_eff := "stgb.358.1.court-may-deny-the-capacity-to-hold-public-office"

/-- Strafrahmen in Monaten Freiheitsstrafe, gegebenenfalls mit Geldstrafe. -/
def oneYearOrFine : Range := { maxMonths := 12, fineMaxRates := some 360 }
/-- § 355 Abs. 1. -/
def twoYearsOrFine : Range := { maxMonths := 24, fineMaxRates := some 360 }
/-- § 353b Abs. 2. -/
def threeYearsOrFine : Range := { maxMonths := 36, fineMaxRates := some 360 }
/-- § 353b Abs. 1 Satz 1. -/
def fiveYearsOrFine : Range := { maxMonths := 60, fineMaxRates := some 360 }
/-- § 356 Abs. 1: drei Monate bis fünf Jahre. -/
def threeMonthsToFive : Range := { minMonths := 3, maxMonths := 60 }
/-- § 356 Abs. 2: ein Jahr bis fünf Jahre. -/
def oneToFive : Range := { minMonths := 12, maxMonths := 60 }

/-- Die Straftat, auf der eine Verurteilung beruht (für § 358). -/
inductive Conviction where
  | s332 | s335 | s339 | s340 | s343 | s344 | s345Abs1 | s345Abs2 | s345Abs3 | s348
  | s352 | s353 | s353a | s353bAbs1 | s353bAbs2 | s353d | s355 | s356 | s357 | other
  deriving BEq, DecidableEq, Repr

/-- Die in § 358 aufgezählten Taten: §§ 332, 335, 339, 340, 343, 344, 345 Abs. 1 und 3, §§ 348, 352 bis 353b Abs. 1, §§ 355 und 357. -/
def Conviction.listed : Conviction → Bool
  | .s332 | .s335 | .s339 | .s340 | .s343 | .s344 | .s345Abs1 | .s345Abs3 | .s348
  | .s352 | .s353 | .s353a | .s353bAbs1 | .s355 | .s357 => true
  | _ => false

structure Act where
  actor : String
  /-- Vorsatz hinsichtlich aller Merkmale der Tat. -/
  intent : Evidence := .unknown
  aims : Evidence := .unknown
  begun : Evidence := .unknown
  completed : Evidence := .unknown
  -- § 353b: Träger des Geheimnisses
  /-- Amtsträger nach § 11 Abs. 1 Nr. 2. -/
  official : Evidence := .unknown
  obligedPublic : Evidence := .unknown
  personnel : Evidence := .unknown
  euOfficial : Evidence := .unknown
  isSecret : Evidence := .unknown
  entrusted : Evidence := .unknown
  discloses : Evidence := .unknown
  unauthorised : Evidence := .unknown
  endangers : Evidence := .unknown
  negligentEndangers : Evidence := .unknown
  intentOnDisclosure : Evidence := .unknown
  -- § 353b Abs. 2
  caseAbs1 : Evidence := .unknown
  isItem : Evidence := .unknown
  obligedLegis : Evidence := .unknown
  obligedFormally : Evidence := .unknown
  warnedCriminal : Evidence := .unknown
  letsReach : Evidence := .unknown
  publishes : Evidence := .unknown
  -- § 353b Abs. 3a
  aidsAct : Evidence := .unknown
  pressPerson : Evidence := .unknown
  limitedToReceipt : Evidence := .unknown
  -- § 353b Abs. 4
  authorised : Evidence := .unknown
  grantorLegis : Evidence := .unknown
  grantorFederal : Evidence := .unknown
  grantorGov : Evidence := .unknown
  grantorState : Evidence := .unknown
  knownLegis : Evidence := .unknown
  knownFederal : Evidence := .unknown
  knownEU : Evidence := .unknown
  caseAbs2n1 : Evidence := .unknown
  caseAbs2n2 : Evidence := .unknown
  boundByFederal : Evidence := .unknown
  strafverlangen : Evidence := .unknown
  -- § 353d
  lawBan : Evidence := .unknown
  closedHearing : Evidence := .unknown
  docContent : Evidence := .unknown
  publicComm : Evidence := .unknown
  courtDuty : Evidence := .unknown
  learnedClosed : Evidence := .unknown
  indictment : Evidence := .unknown
  verbatimPublic : Evidence := .unknown
  discussedPublic : Evidence := .unknown
  concluded : Evidence := .unknown
  -- § 355
  /-- Offenbarungs- oder Verwertungsbefugnis (§ 30 Abs. 4 und 5 AO). -/
  permitted : Evidence := .unknown
  expert : Evidence := .unknown
  churchOffice : Evidence := .unknown
  personalData : Evidence := .unknown
  deceasedInfo : Evidence := .unknown
  tradeSecret : Evidence := .unknown
  procTax : Evidence := .unknown
  procCrim : Evidence := .unknown
  otherOccasion : Evidence := .unknown
  hadAccess : Evidence := .unknown
  retrievedUnauth : Evidence := .unknown
  exploits : Evidence := .unknown
  appSuperior : Evidence := .unknown
  appInjured : Evidence := .unknown
  appHead : Evidence := .unknown
  -- § 356
  lawyer : Evidence := .unknown
  counsel : Evidence := .unknown
  entrustedMatters : Evidence := .unknown
  sameCase : Evidence := .unknown
  servesBoth : Evidence := .unknown
  breachDuty : Evidence := .unknown
  consentOpponent : Evidence := .unknown
  detriment : Evidence := .unknown
  -- § 357
  superior : Evidence := .unknown
  induces : Evidence := .unknown
  attemptsInduce : Evidence := .unknown
  allows : Evidence := .unknown
  inOfficeOffence : Evidence := .unknown
  supervises : Evidence := .unknown
  concernsSupervised : Evidence := .unknown
  -- § 358
  sentenceMonths : Option Nat := none
  conviction : Conviction := .other
  deriving Repr

private def f (label : String) (e : Evidence) (src : String) : Guard := Guard.fact label e [src]

def Act.vors (h : Act) (s : String) : Guard := f "Vorsatz" h.intent s
/-- Versuch: Tatentschluss, unmittelbares Ansetzen und festgestelltes Fehlen der Vollendung. -/
def Act.attemptOf (h : Act) (subject : Guard) (s : String) : Guard := .all [subject, h.vors s,
  f "Der Täter will die Tat begehen" h.aims s,
  f "Setzt nach seiner Vorstellung unmittelbar dazu an" h.begun s,
  .neg (f "Die Tat ist vollendet" h.completed s)]

-- § 353b Abs. 1
def Act.secret353b (h : Act) (s : String) : Guard := .all [
  f "Geheimnis" h.isSecret s,
  f "Ist dem Täter in dieser Eigenschaft anvertraut worden oder sonst bekanntgeworden" h.entrusted s]
def Act.n1_353b (h : Act) (s : String) : Guard := .all [f "Amtsträger (§ 11 Abs. 1 Nr. 2)" h.official s, h.secret353b s]
def Act.n2_353b (h : Act) (s : String) : Guard := .all [
  f "Für den öffentlichen Dienst besonders Verpflichteter" h.obligedPublic s, h.secret353b s]
def Act.n3_353b (h : Act) (s : String) : Guard := .all [
  f "Person, die Aufgaben oder Befugnisse nach dem Personalvertretungsrecht wahrnimmt" h.personnel s, h.secret353b s]
def Act.n4_353b (h : Act) (s : String) : Guard := .all [f "Europäischer Amtsträger" h.euOfficial s, h.secret353b s]
def Act.bearer353b (h : Act) (s : String) : Guard := .any [h.n1_353b s, h.n2_353b s, h.n3_353b s, h.n4_353b s]
def Act.disclose353b (h : Act) (s : String) : Guard := .all [
  f "Offenbart das Geheimnis" h.discloses s, f "Handelt unbefugt" h.unauthorised s]
def Act.endanger353b (h : Act) (s : String) : Guard :=
  f "Gefährdet dadurch wichtige öffentliche Interessen" h.endangers s
def Act.abs1_353b (h : Act) (s : String) : Guard := .all [h.vors s, h.bearer353b s, h.disclose353b s, h.endanger353b s]
def Act.negligent353b (h : Act) (s : String) : Guard :=
  f "Gefährdet wichtige öffentliche Interessen nur fahrlässig" h.negligentEndangers s
/-- Satz 2: vorsätzliches Offenbaren, aber nur fahrlässige Gefährdung (kein Vorsatz zur Tat insgesamt). -/
def Act.s2_353b (h : Act) (s : String) : Guard := .all [h.bearer353b s, h.disclose353b s,
  f "Vorsatz hinsichtlich des Offenbarens" h.intentOnDisclosure s, h.negligent353b s, .neg (h.vors s)]

-- § 353b Abs. 2
def Act.apart353b (h : Act) (s : String) : Guard := .neg (f "Fall des Absatzes 1" h.caseAbs1 s)
def Act.item353b (h : Act) (s : String) : Guard := .all [
  f "Handelt unbefugt" h.unauthorised s, f "Gegenstand oder Nachricht" h.isItem s]
def Act.n1_353b2 (h : Act) (s : String) : Guard :=
  f "Zur Geheimhaltung auf Grund des Beschlusses eines Gesetzgebungsorgans des Bundes oder eines Landes oder eines seiner Ausschüsse verpflichtet" h.obligedLegis s
def Act.n2_353b2 (h : Act) (s : String) : Guard := .all [
  f "Von einer anderen amtlichen Stelle förmlich verpflichtet worden" h.obligedFormally s,
  f "Unter Hinweis auf die Strafbarkeit der Verletzung der Geheimhaltungspflicht" h.warnedCriminal s]
def Act.duty353b2 (h : Act) (s : String) : Guard := .any [h.n1_353b2 s, h.n2_353b2 s]
def Act.pass353b (h : Act) (s : String) : Guard := .any [
  f "Lässt den Gegenstand oder die Nachricht an einen anderen gelangen" h.letsReach s,
  f "Macht den Gegenstand oder die Nachricht öffentlich bekannt" h.publishes s]
def Act.abs2_353b (h : Act) (s : String) : Guard := .all [h.vors s, h.apart353b s, h.item353b s,
  h.duty353b2 s, h.pass353b s, h.endanger353b s]
def Act.subj353b2 (h : Act) (s : String) : Guard := .all [h.apart353b s, h.item353b s, h.duty353b2 s]
/-- Versuchsstrafbarkeit gilt für Absatz 1 Satz 1 und Absatz 2, nicht für die Fahrlässigkeitsgefährdung. -/
def Act.att353b (h : Act) (s : String) : Guard := h.attemptOf (.any [h.bearer353b s, h.subj353b2 s]) s

-- § 353b Abs. 3a
def Act.aid353b (h : Act) (s : String) : Guard := .all [
  f "Beihilfehandlung zu einer Tat nach § 353b" h.aidsAct s,
  f "Person im Sinne von § 53 Abs. 1 Satz 1 Nr. 5 StPO" h.pressPerson s]
def Act.limit353b (h : Act) (s : String) : Guard :=
  f "Beschränkt sich auf Entgegennahme, Auswertung oder Veröffentlichung" h.limitedToReceipt s
def Act.justified353b (h : Act) (s : String) : Guard := .all [h.aid353b s, h.limit353b s]

-- § 353b Abs. 4
def Act.offence353b (h : Act) (s : String) : Guard := .any [h.abs1_353b s, h.s2_353b s, h.abs2_353b s]
def Act.consent353b (h : Act) (s : String) : Guard := .all [h.offence353b s,
  f "Ermächtigung liegt vor" h.authorised s]
def Act.sit1a (h : Act) (s : String) : Guard := .all [f "Fall des Absatzes 1" h.caseAbs1 s,
  f "Geheimnis ist bei oder für ein Gesetzgebungsorgan des Bundes oder eines Landes bekanntgeworden" h.knownLegis s]
def Act.sit1b (h : Act) (s : String) : Guard := f "Fall des Absatzes 2 Nr. 1" h.caseAbs2n1 s
def Act.sit2a (h : Act) (s : String) : Guard := .all [f "Fall des Absatzes 1" h.caseAbs1 s,
  f "Geheimnis ist sonst bei oder für eine Behörde oder amtliche Stelle des Bundes bekanntgeworden" h.knownFederal s]
def Act.sit2b (h : Act) (s : String) : Guard := .all [f "Fall des Absatzes 2 Nr. 2" h.caseAbs2n2 s,
  f "Von einer amtlichen Stelle des Bundes verpflichtet worden" h.boundByFederal s]
def Act.sit3 (h : Act) (s : String) : Guard := .all [f "Fall des Absatzes 1" h.caseAbs1 s,
  f "Europäischer Amtsträger" h.euOfficial s,
  f "Geheimnis ist bei einer Dienststelle der Europäischen Union bekanntgeworden" h.knownEU s]
def Act.g1a (h : Act) (s : String) : Guard := .all [h.sit1a s,
  f "Ermächtigung durch den Präsidenten des Gesetzgebungsorgans" h.grantorLegis s]
def Act.g1b (h : Act) (s : String) : Guard := .all [h.sit1b s,
  f "Ermächtigung durch den Präsidenten des Gesetzgebungsorgans" h.grantorLegis s]
def Act.g1 (h : Act) (s : String) : Guard := .any [h.g1a s, h.g1b s]
def Act.g2a (h : Act) (s : String) : Guard := .all [h.sit2a s,
  f "Ermächtigung durch die oberste Bundesbehörde" h.grantorFederal s]
def Act.g2b (h : Act) (s : String) : Guard := .all [h.sit2b s,
  f "Ermächtigung durch die oberste Bundesbehörde" h.grantorFederal s]
def Act.g2 (h : Act) (s : String) : Guard := .any [h.g2a s, h.g2b s]
def Act.g3 (h : Act) (s : String) : Guard := .all [h.sit3 s,
  f "Ermächtigung durch die Bundesregierung" h.grantorGov s]
def Act.g4 (h : Act) (s : String) : Guard := .all [
  f "Ermächtigung durch die oberste Landesbehörde" h.grantorState s,
  .any [f "Fall des Absatzes 1" h.caseAbs1 s, f "Fall des Absatzes 2 Nr. 2" h.caseAbs2n2 s],
  .neg (h.sit1a s), .neg (h.sit1b s), .neg (h.sit2a s), .neg (h.sit2b s), .neg (h.sit3 s)]
def Act.grant353b (h : Act) (s : String) : Guard := .any [h.g1 s, h.g2 s, h.g3 s, h.g4 s]
def Act.demand353b (h : Act) (s : String) : Guard := .all [h.g3 s,
  f "Strafverlangen der Dienststelle liegt vor" h.strafverlangen s]

-- § 353d
def Act.n1_353d (h : Act) (s : String) : Guard := .all [
  f "Entgegen einem gesetzlichen Verbot" h.lawBan s,
  .any [f "Über eine Gerichtsverhandlung, bei der die Öffentlichkeit ausgeschlossen war" h.closedHearing s,
        f "Über den Inhalt eines die Sache betreffenden amtlichen Dokuments" h.docContent s],
  f "Macht öffentlich eine Mitteilung" h.publicComm s]
def Act.n2_353d (h : Act) (s : String) : Guard := .all [
  f "Entgegen einer vom Gericht auf Grund eines Gesetzes auferlegten Schweigepflicht" h.courtDuty s,
  f "Offenbart Tatsachen" h.discloses s, f "Handelt unbefugt" h.unauthorised s,
  f "Die Tatsachen sind durch eine nichtöffentliche Gerichtsverhandlung oder ein amtliches Dokument zur Kenntnis gelangt" h.learnedClosed s]
def Act.n3_353d (h : Act) (s : String) : Guard := .all [
  f "Anklageschrift oder anderes amtliches Dokument eines Straf-, Bußgeld- oder Disziplinarverfahrens" h.indictment s,
  f "Ganz oder in wesentlichen Teilen im Wortlaut öffentlich mitgeteilt" h.verbatimPublic s,
  .neg (f "Das Dokument ist in öffentlicher Verhandlung erörtert worden" h.discussedPublic s),
  .neg (f "Das Verfahren ist abgeschlossen" h.concluded s)]
def Act.abs_353d (h : Act) (s : String) : Guard := .all [h.vors s, .any [h.n1_353d s, h.n2_353d s, h.n3_353d s]]

-- § 355
def Act.unauth355 (h : Act) (s : String) : Guard :=
  .neg (f "Offenbarungs- oder Verwertungsbefugnis liegt vor (§ 30 Abs. 4 und 5 AO)" h.permitted s)
def Act.o1_355 (h : Act) (s : String) : Guard := f "Für den öffentlichen Dienst besonders Verpflichteter" h.obligedPublic s
def Act.o2_355 (h : Act) (s : String) : Guard := f "Amtlich zugezogener Sachverständiger" h.expert s
def Act.o3_355 (h : Act) (s : String) : Guard :=
  f "Träger eines Amtes einer Kirche oder anderen Religionsgesellschaft des öffentlichen Rechts" h.churchOffice s
def Act.equated355 (h : Act) (s : String) : Guard := .any [h.o1_355 s, h.o2_355 s, h.o3_355 s]
def Act.actor355 (h : Act) (s : String) : Guard := .any [f "Amtsträger (§ 11 Abs. 1 Nr. 2)" h.official s, h.equated355 s]
def Act.personal355 (h : Act) (s : String) : Guard := .any [
  f "Personenbezogene Daten eines anderen" h.personalData s,
  f "Informationen über identifizierte oder identifizierbare Verstorbene, Körperschaften, Personenvereinigungen oder Vermögensmassen" h.deceasedInfo s]
def Act.deceased355 (h : Act) (s : String) : Guard :=
  f "Informationen über identifizierte oder identifizierbare Verstorbene, Körperschaften, Personenvereinigungen oder Vermögensmassen" h.deceasedInfo s
def Act.a_355 (h : Act) (s : String) : Guard :=
  f "In einem Verwaltungs-, Rechnungsprüfungs- oder gerichtlichen Verfahren in Steuersachen bekannt geworden" h.procTax s
def Act.b_355 (h : Act) (s : String) : Guard :=
  f "In einem Strafverfahren wegen einer Steuerstraftat oder Bußgeldverfahren wegen einer Steuerordnungswidrigkeit bekannt geworden" h.procCrim s
def Act.c_355 (h : Act) (s : String) : Guard :=
  f "Bei Weiterverarbeitung nach § 29c AO oder aus anderem dienstlichen Anlass bekannt geworden" h.otherOccasion s
def Act.retrieval355 (h : Act) (s : String) : Guard := .all [
  f "Der Täter hatte Zugang zu den Daten" h.hadAccess s, f "Er hat sie unbefugt abgerufen" h.retrievedUnauth s]
def Act.n1_355 (h : Act) (s : String) : Guard := .all [h.personal355 s, h.actor355 s,
  .any [h.a_355 s, h.b_355 s, h.c_355 s, h.retrieval355 s]]
def Act.n2_355 (h : Act) (s : String) : Guard := .all [f "Fremdes Betriebs- oder Geschäftsgeheimnis" h.tradeSecret s,
  h.actor355 s, .any [h.a_355 s, h.b_355 s, h.retrieval355 s]]
def Act.act355 (h : Act) (s : String) : Guard := .any [
  f "Offenbart" h.discloses s, f "Verwertet" h.exploits s]
def Act.abs1_355 (h : Act) (s : String) : Guard := .all [h.vors s, h.unauth355 s,
  .any [h.n1_355 s, h.n2_355 s], h.act355 s]
def Act.fiction355 (h : Act) (s : String) : Guard := .all [
  .any [f "Personenbezogene Daten eines anderen" h.personalData s,
        f "Fremdes Betriebs- oder Geschäftsgeheimnis" h.tradeSecret s],
  h.actor355 s, h.retrieval355 s]
def Act.app355 (h : Act) (s : String) : Guard := .all [h.abs1_355 s, .any [
  f "Antrag des Dienstvorgesetzten" h.appSuperior s, f "Antrag des Verletzten" h.appInjured s]]
def Act.appExpert355 (h : Act) (s : String) : Guard := .all [h.abs1_355 s, h.o2_355 s,
  f "Antrag des Leiters der Behörde, deren Verfahren betroffen ist" h.appHead s]

-- § 356
def Act.subj356 (h : Act) (s : String) : Guard := .any [
  f "Anwalt" h.lawyer s, f "Anderer Rechtsbeistand" h.counsel s]
def Act.matters356 (h : Act) (s : String) : Guard :=
  f "In dieser Eigenschaft anvertraute Angelegenheiten" h.entrustedMatters s
def Act.act356 (h : Act) (s : String) : Guard := .all [
  f "In derselben Rechtssache" h.sameCase s, f "Dient beiden Parteien durch Rat oder Beistand" h.servesBoth s,
  f "Pflichtwidrig" h.breachDuty s]
def Act.abs1_356 (h : Act) (s : String) : Guard := .all [h.vors s, h.subj356 s, h.matters356 s, h.act356 s]
def Act.act2_356 (h : Act) (s : String) : Guard := .all [
  f "Handelt im Einverständnis mit der Gegenpartei" h.consentOpponent s,
  f "Handelt zum Nachteil seiner Partei" h.detriment s]
def Act.abs2_356 (h : Act) (s : String) : Guard := .all [h.abs1_356 s, h.act2_356 s]

-- § 357
def Act.induce357 (h : Act) (s : String) : Guard := .any [
  f "Verleitet Untergebene zu einer rechtswidrigen Tat im Amt" h.induces s,
  f "Unternimmt es, Untergebene zu einer rechtswidrigen Tat im Amt zu verleiten" h.attemptsInduce s]
def Act.allow357 (h : Act) (s : String) : Guard :=
  f "Lässt eine solche rechtswidrige Tat seiner Untergebenen geschehen" h.allows s
def Act.forms357 (h : Act) (s : String) : Guard := .any [h.induce357 s, h.allow357 s]
def Act.subj357 (h : Act) (s : String) : Guard := f "Vorgesetzter" h.superior s
def Act.offence357 (h : Act) (s : String) : Guard := f "Rechtswidrige Tat im Amt" h.inOfficeOffence s
def Act.abs1_357 (h : Act) (s : String) : Guard := .all [h.vors s, h.subj357 s, h.forms357 s, h.offence357 s]
def Act.subj357b (h : Act) (s : String) : Guard := .all [f "Amtsträger" h.official s,
  f "Aufsicht oder Kontrolle über die Dienstgeschäfte eines anderen Amtsträgers übertragen" h.supervises s]
def Act.cond357b (h : Act) (s : String) : Guard :=
  f "Die Tat des anderen Amtsträgers betrifft die zur Aufsicht oder Kontrolle gehörenden Geschäfte" h.concernsSupervised s
def Act.abs2_357 (h : Act) (s : String) : Guard := .all [h.vors s, h.subj357b s, h.forms357 s, h.offence357 s,
  h.cond357b s]

-- § 358
def Act.sentence358 (h : Act) (s : String) : Guard := .check "Freiheitsstrafe von mindestens sechs Monaten"
  (match h.sentenceMonths with | some m => decide (6 ≤ m) | none => false)
def Act.listed358 (h : Act) (s : String) : Guard :=
  .check "Verurteilung wegen einer in § 358 genannten Straftat" h.conviction.listed
def Act.may358 (h : Act) (s : String) : Guard := .all [h.sentence358 s, h.listed358 s]

def Act.findings (h : Act) : List (Branch String) :=
  let b := fun (id src : String) (out : String) (g : Guard) => (⟨id, [src], h.actor, out, g, none⟩ : Branch String)
  let t := fun (name : String) (r : Range) => s!"{name}: {r.text}"
  [b "stgb-353b-1-secret" s353b_1_secret ("Geheimnis, das dem Täter in seiner Eigenschaft anvertraut oder sonst bekannt geworden ist") (h.secret353b s353b_1_secret),
   b "stgb-353b-1n1" s353b_1n1 ("Amtsträger als Träger des Geheimnisses") (h.n1_353b s353b_1n1),
   b "stgb-353b-1n2" s353b_1n2 ("Für den öffentlichen Dienst besonders Verpflichteter als Träger des Geheimnisses") (h.n2_353b s353b_1n2),
   b "stgb-353b-1n3" s353b_1n3 ("Person mit Aufgaben nach dem Personalvertretungsrecht als Träger des Geheimnisses") (h.n3_353b s353b_1n3),
   b "stgb-353b-1n4" s353b_1n4 ("Europäischer Amtsträger als Träger des Geheimnisses") (h.n4_353b s353b_1n4),
   b "stgb-353b-1-disc" s353b_1_disc ("Unbefugtes Offenbaren des Geheimnisses") (h.disclose353b s353b_1_disc),
   b "stgb-353b-1-end" s353b_1_end ("Gefährdung wichtiger öffentlicher Interessen durch das Offenbaren") (h.endanger353b s353b_1_end),
   b "stgb-353b-1-pun" s353b_1_pun (t "Verletzung des Dienstgeheimnisses" fiveYearsOrFine) (h.abs1_353b s353b_1_pun),
   b "stgb-353b-1s2-act" s353b_1s2_act ("Fahrlässige Gefährdung wichtiger öffentlicher Interessen") (h.negligent353b s353b_1s2_act),
   b "stgb-353b-1s2-pun" s353b_1s2_pun (t "Fahrlässige Gefährdung bei vorsätzlichem Offenbaren" oneYearOrFine) (h.s2_353b s353b_1s2_pun),
   b "stgb-353b-2-apart" s353b_2_apart ("Kein Fall des Absatzes 1") (h.apart353b s353b_2_apart),
   b "stgb-353b-2-item" s353b_2_item ("Unbefugter Umgang mit einem Gegenstand oder einer Nachricht, deren Geheimhaltung verlangt ist") (h.item353b s353b_2_item),
   b "stgb-353b-2n1" s353b_2n1 ("Zur Geheimhaltung durch Beschluss eines Gesetzgebungsorgans verpflichtet") (h.n1_353b2 s353b_2n1),
   b "stgb-353b-2n2" s353b_2n2 ("Von einer amtlichen Stelle unter Hinweis auf die Strafbarkeit förmlich verpflichtet") (h.n2_353b2 s353b_2n2),
   b "stgb-353b-2-pass" s353b_2_pass ("Gelangenlassen an einen anderen oder öffentliches Bekanntmachen") (h.pass353b s353b_2_pass),
   b "stgb-353b-2-end" s353b_2_end ("Gefährdung wichtiger öffentlicher Interessen durch die Weitergabe") (h.endanger353b s353b_2_end),
   b "stgb-353b-2-pun" s353b_2_pun (t "Verletzung einer besonderen Geheimhaltungspflicht" threeYearsOrFine) (h.abs2_353b s353b_2_pun),
   b "stgb-353b-3" s353b_3 ("Der Versuch ist strafbar") (h.att353b s353b_3),
   b "stgb-353b-3a-person" s353b_3a_person ("Beihilfehandlung einer in § 53 Abs. 1 Satz 1 Nr. 5 StPO genannten Person") (h.aid353b s353b_3a_person),
   b "stgb-353b-3a-limit" s353b_3a_limit ("Beschränkung auf Entgegennahme, Auswertung oder Veröffentlichung") (h.limit353b s353b_3a_limit),
   b "stgb-353b-3a-eff" s353b_3a_eff ("Die Beihilfehandlung ist nicht rechtswidrig") (h.justified353b s353b_3a_eff),
   b "stgb-353b-4-1" s353b_4_1 ("Die Tat wird nur mit Ermächtigung verfolgt") (h.consent353b s353b_4_1),
   b "stgb-353b-4-2" s353b_4_2 ("Die Ermächtigung ist von der zuständigen Stelle erteilt") (h.grant353b s353b_4_2),
   b "stgb-353b-4-2n1" s353b_4_2n1 ("Ermächtigung durch den Präsidenten des Gesetzgebungsorgans") (h.g1 s353b_4_2n1),
   b "stgb-353b-4-2n1a" s353b_4_2n1a ("Absatz 1, Geheimnis bei einem Gesetzgebungsorgan bekannt geworden: Präsident") (h.g1a s353b_4_2n1a),
   b "stgb-353b-4-2n1b" s353b_4_2n1b ("Absatz 2 Nr. 1: Präsident") (h.g1b s353b_4_2n1b),
   b "stgb-353b-4-2n2" s353b_4_2n2 ("Ermächtigung durch die oberste Bundesbehörde") (h.g2 s353b_4_2n2),
   b "stgb-353b-4-2n2a" s353b_4_2n2a ("Absatz 1, Geheimnis bei einer Bundesstelle bekannt geworden: oberste Bundesbehörde") (h.g2a s353b_4_2n2a),
   b "stgb-353b-4-2n2b" s353b_4_2n2b ("Absatz 2 Nr. 2, vom Bund verpflichtet: oberste Bundesbehörde") (h.g2b s353b_4_2n2b),
   b "stgb-353b-4-2n3" s353b_4_2n3 ("Europäischer Amtsträger, Geheimnis bei einer Dienststelle der Union bekannt geworden: Bundesregierung") (h.g3 s353b_4_2n3),
   b "stgb-353b-4-2n4" s353b_4_2n4 ("Alle übrigen Fälle: oberste Landesbehörde") (h.g4 s353b_4_2n4),
   b "stgb-353b-4-3" s353b_4_3 ("Zusätzlich verlangt: Strafverlangen der Dienststelle der Union") (h.demand353b s353b_4_3),
   b "stgb-353d-pun" s353d_pun (t "Verbotene Mitteilung über Gerichtsverhandlungen" oneYearOrFine) (h.abs_353d s353d_pun),
   b "stgb-353d-n1" s353d_n1 ("Öffentliche Mitteilung entgegen einem gesetzlichen Verbot") (h.n1_353d s353d_n1),
   b "stgb-353d-n2" s353d_n2 ("Offenbaren entgegen einer gerichtlich auferlegten Schweigepflicht") (h.n2_353d s353d_n2),
   b "stgb-353d-n3" s353d_n3 ("Wörtliche öffentliche Mitteilung der Anklageschrift vor öffentlicher Erörterung") (h.n3_353d s353d_n3),
   b "stgb-355-1-unauth" s355_1_unauth ("Unbefugt: keine Offenbarungs- oder Verwertungsbefugnis") (h.unauth355 s355_1_unauth),
   b "stgb-355-1n1" s355_1n1 ("Personenbezogene Daten, die dem Amtsträger bekannt geworden sind") (h.n1_355 s355_1n1),
   b "stgb-355-1n1a" s355_1n1a ("Bekannt geworden in einem Verfahren in Steuersachen") (h.a_355 s355_1n1a),
   b "stgb-355-1n1b" s355_1n1b ("Bekannt geworden in einem Steuerstraf- oder Steuerbußgeldverfahren") (h.b_355 s355_1n1b),
   b "stgb-355-1n1c" s355_1n1c ("Bekannt geworden bei Weiterverarbeitung oder aus anderem dienstlichen Anlass") (h.c_355 s355_1n1c),
   b "stgb-355-1n2" s355_1n2 ("Fremdes Betriebs- oder Geschäftsgeheimnis, das dem Amtsträger bekannt geworden ist") (h.n2_355 s355_1n2),
   b "stgb-355-1-act" s355_1_act ("Offenbaren oder Verwerten") (h.act355 s355_1_act),
   b "stgb-355-pun" s355_pun (t "Verletzung des Steuergeheimnisses" twoYearsOrFine) (h.abs1_355 s355_pun),
   b "stgb-355-1s2" s355_1s2 ("Unbefugt abgerufene Daten gelten als im Verfahren bekannt geworden") (h.fiction355 s355_1s2),
   b "stgb-355-1s3" s355_1s3 ("Informationen über Verstorbene und Personenvereinigungen stehen personenbezogenen Daten gleich") (h.deceased355 s355_1s3),
   b "stgb-355-2" s355_2 ("Gleichstellung mit dem Amtsträger (Absatz 2)") (h.equated355 s355_2),
   b "stgb-355-2n1" s355_2n1 ("Für den öffentlichen Dienst besonders Verpflichteter steht gleich") (h.o1_355 s355_2n1),
   b "stgb-355-2n2" s355_2n2 ("Amtlich zugezogener Sachverständiger steht gleich") (h.o2_355 s355_2n2),
   b "stgb-355-2n3" s355_2n3 ("Träger eines Kirchenamtes steht gleich") (h.o3_355 s355_2n3),
   b "stgb-355-3s1" s355_3s1 ("Verfolgung nur auf Antrag des Dienstvorgesetzten oder des Verletzten") (h.app355 s355_3s1),
   b "stgb-355-3s2" s355_3s2 ("Bei amtlich zugezogenen Sachverständigen ist auch der Behördenleiter antragsberechtigt") (h.appExpert355 s355_3s2),
   b "stgb-356-1-subj" s356_1_subj ("Anwalt oder anderer Rechtsbeistand") (h.subj356 s356_1_subj),
   b "stgb-356-1-matters" s356_1_matters ("In den ihm in dieser Eigenschaft anvertrauten Angelegenheiten") (h.matters356 s356_1_matters),
   b "stgb-356-1-act" s356_1_act ("Pflichtwidriger Dienst für beide Parteien in derselben Rechtssache") (h.act356 s356_1_act),
   b "stgb-356-1-pun" s356_1_pun (t "Parteiverrat" threeMonthsToFive) (h.abs1_356 s356_1_pun),
   b "stgb-356-2-act" s356_2_act ("Handeln im Einverständnis mit der Gegenpartei zum Nachteil der eigenen Partei") (h.act2_356 s356_2_act),
   b "stgb-356-2-pun" s356_2_pun (t "Parteiverrat im Einverständnis mit der Gegenpartei" oneToFive) (h.abs2_356 s356_2_pun),
   b "stgb-357-1-subj" s357_1_subj ("Vorgesetzter gegenüber seinen Untergebenen") (h.subj357 s357_1_subj),
   b "stgb-357-1-induce" s357_1_induce ("Verleiten oder Unternehmen des Verleitens zu einer rechtswidrigen Tat im Amt") (h.induce357 s357_1_induce),
   b "stgb-357-1-allow" s357_1_allow ("Geschehenlassen einer solchen Tat der Untergebenen") (h.allow357 s357_1_allow),
   b "stgb-357-1-pun" s357_1_pun ("Der Vorgesetzte hat die für die Tat angedrohte Strafe verwirkt (Strafrahmen der Haupttat)") (h.abs1_357 s357_1_pun),
   b "stgb-357-2-subj" s357_2_subj ("Amtsträger mit Aufsicht oder Kontrolle über die Dienstgeschäfte eines anderen Amtsträgers") (h.subj357b s357_2_subj),
   b "stgb-357-2-cond" s357_2_cond ("Die Tat betrifft die beaufsichtigten Geschäfte") (h.cond357b s357_2_cond),
   b "stgb-357-2-eff" s357_2_eff ("Dieselbe Bestimmung gilt für den Aufsicht führenden Amtsträger") (h.abs2_357 s357_2_eff),
   b "stgb-358-sentence" s358_sentence ("Freiheitsstrafe von mindestens sechs Monaten") (h.sentence358 s358_sentence),
   b "stgb-358-offences" s358_offences ("Verurteilung wegen einer der genannten Straftaten") (h.listed358 s358_offences),
   b "stgb-358-eff" s358_eff ("Das Gericht kann die Amtsfähigkeit aberkennen (Ermessen; hier nur die Voraussetzungen)") (h.may358 s358_eff)]

namespace Examples

def base : Act := { actor := "Anna Meier" }
/-- Amtsträger offenbart ein bei einer Bundesbehörde bekanntgewordenes Geheimnis und gefährdet wichtige öffentliche Interessen. -/
def secret : Act := { base with intent := .yes, official := .yes, obligedPublic := .no, personnel := .no, euOfficial := .no, isSecret := .yes, entrusted := .yes, discloses := .yes, unauthorised := .yes, endangers := .yes, negligentEndangers := .no, intentOnDisclosure := .yes, caseAbs1 := .yes, aims := .yes, begun := .yes, completed := .yes }
/-- Fahrlässige Gefährdung bei vorsätzlichem Offenbaren (Absatz 1 Satz 2). -/
def negl : Act := { secret with intent := .no, endangers := .no, negligentEndangers := .yes }
/-- Absatz 2: Beschluss eines Gesetzgebungsorgans, Weitergabe an einen anderen. -/
def gagged : Act := { base with intent := .yes, official := .no, caseAbs1 := .no, isItem := .yes, unauthorised := .yes, obligedLegis := .yes, obligedFormally := .no, warnedCriminal := .no, letsReach := .yes, publishes := .no, endangers := .yes, aims := .yes, begun := .yes, completed := .yes }
def pressAid : Act := { base with aidsAct := .yes, pressPerson := .yes, limitedToReceipt := .yes }
/-- Absatz 1 mit Ermächtigung, aber noch ohne bestimmte Stelle und ohne Sonderfall. -/
def secretAuth : Act := { secret with authorised := .yes, grantorLegis := .no, grantorFederal := .no, grantorGov := .no, grantorState := .no, knownLegis := .no, knownFederal := .no, knownEU := .no, caseAbs2n1 := .no, caseAbs2n2 := .no, boundByFederal := .no, strafverlangen := .no }
def authLegis : Act := { secretAuth with knownLegis := .yes, grantorLegis := .yes }
def authFederal : Act := { secretAuth with knownFederal := .yes, grantorFederal := .yes }
def authEU : Act := { secretAuth with official := .no, euOfficial := .yes, knownEU := .yes, grantorGov := .yes, strafverlangen := .yes }
def authState : Act := { secretAuth with grantorState := .yes }
def authGagLegis : Act := { gagged with authorised := .yes, caseAbs2n1 := .yes, grantorLegis := .yes }
def authGagFederal : Act := { gagged with obligedLegis := .no, obligedFormally := .yes, warnedCriminal := .yes, authorised := .yes, caseAbs2n2 := .yes, boundByFederal := .yes, grantorFederal := .yes }

def court : Act := { base with intent := .yes, lawBan := .yes, closedHearing := .yes, docContent := .no, publicComm := .yes, courtDuty := .no, discloses := .no, unauthorised := .no, learnedClosed := .no, indictment := .no, verbatimPublic := .no, discussedPublic := .no, concluded := .no }
def courtGag : Act := { court with closedHearing := .no, lawBan := .no, publicComm := .no, courtDuty := .yes, discloses := .yes, unauthorised := .yes, learnedClosed := .yes }
def courtIndict : Act := { court with closedHearing := .no, lawBan := .no, publicComm := .no, indictment := .yes, verbatimPublic := .yes }

def tax : Act := { base with intent := .yes, official := .yes, obligedPublic := .no, expert := .no, churchOffice := .no, personalData := .yes, deceasedInfo := .no, tradeSecret := .no, procTax := .yes, procCrim := .no, otherOccasion := .no, hadAccess := .no, retrievedUnauth := .no, discloses := .yes, exploits := .no, permitted := .no, appSuperior := .yes, appInjured := .no, appHead := .no }

def lawyerBoth : Act := { base with intent := .yes, lawyer := .yes, counsel := .no, entrustedMatters := .yes, sameCase := .yes, servesBoth := .yes, breachDuty := .yes, consentOpponent := .no, detriment := .no }

def chief : Act := { base with intent := .yes, official := .yes, superior := .yes, induces := .yes, attemptsInduce := .no, allows := .no, inOfficeOffence := .yes, supervises := .no, concernsSupervised := .no }

def verdict : Act := { base with sentenceMonths := some 8, conviction := .s339 }

theorem secret_keeping_needs_a_bearer_a_disclosure_and_the_endangering_of_public_interests :
    (secret.abs1_353b s353b_1_pun).established ∧
    (secret.n1_353b s353b_1n1).established ∧
    (secret.bearer353b s353b_1_secret).established ∧
    (({ secret with endangers := .no } : Act).abs1_353b s353b_1_pun).established == false ∧
    (({ secret with endangers := .unknown } : Act).abs1_353b s353b_1_pun).established == false ∧
    (({ secret with unauthorised := .no } : Act).abs1_353b s353b_1_pun).established == false ∧
    (({ secret with intent := .no } : Act).abs1_353b s353b_1_pun).established == false ∧
    (({ secret with official := .no } : Act).bearer353b s353b_1_secret).established == false ∧
    (({ secret with official := .no, personnel := .yes } : Act).n3_353b s353b_1n3).established ∧
    (({ secret with official := .no, euOfficial := .yes } : Act).n4_353b s353b_1n4).established ∧
    (({ secret with entrusted := .no } : Act).n1_353b s353b_1n1).established == false ∧
    (negl.s2_353b s353b_1s2_pun).established ∧
    (negl.abs1_353b s353b_1_pun).established == false ∧
    (({ negl with intent := .yes } : Act).s2_353b s353b_1s2_pun).established == false ∧
    (({ negl with negligentEndangers := .no } : Act).s2_353b s353b_1s2_pun).established == false ∧
    (gagged.abs2_353b s353b_2_pun).established ∧
    (({ gagged with caseAbs1 := .yes } : Act).abs2_353b s353b_2_pun).established == false ∧
    (({ gagged with obligedLegis := .no } : Act).abs2_353b s353b_2_pun).established == false ∧
    (({ gagged with obligedLegis := .no, obligedFormally := .yes, warnedCriminal := .yes } : Act).n2_353b2 s353b_2n2).established ∧
    (({ gagged with obligedLegis := .no, obligedFormally := .yes, warnedCriminal := .no } : Act).n2_353b2 s353b_2n2).established == false ∧
    (({ gagged with letsReach := .no } : Act).pass353b s353b_2_pass).established == false ∧
    (({ secret with completed := .no } : Act).att353b s353b_3).established ∧
    (secret.att353b s353b_3).established == false ∧
    (({ secret with completed := .no, aims := .no } : Act).att353b s353b_3).established == false := by
  decide +kernel

theorem aiding_by_press_persons_is_justified_only_within_receipt_and_the_competent_body_must_authorise :
    (pressAid.justified353b s353b_3a_eff).established ∧
    (({ pressAid with limitedToReceipt := .no } : Act).justified353b s353b_3a_eff).established == false ∧
    (({ pressAid with pressPerson := .no } : Act).justified353b s353b_3a_eff).established == false ∧
    (({ pressAid with aidsAct := .unknown } : Act).justified353b s353b_3a_eff).established == false ∧
    (authLegis.consent353b s353b_4_1).established ∧
    (authLegis.g1a s353b_4_2n1a).established ∧
    (({ authLegis with authorised := .no } : Act).consent353b s353b_4_1).established == false ∧
    (({ authLegis with authorised := .unknown } : Act).consent353b s353b_4_1).established == false ∧
    (({ authLegis with grantorLegis := .no, grantorState := .yes } : Act).grant353b s353b_4_2).established == false ∧
    (authGagLegis.g1b s353b_4_2n1b).established ∧
    (authFederal.g2a s353b_4_2n2a).established ∧
    (authGagFederal.g2b s353b_4_2n2b).established ∧
    (({ authGagFederal with boundByFederal := .no } : Act).g2b s353b_4_2n2b).established == false ∧
    (authEU.g3 s353b_4_2n3).established ∧
    (authEU.demand353b s353b_4_3).established ∧
    (({ authEU with strafverlangen := .no } : Act).demand353b s353b_4_3).established == false ∧
    (({ authEU with grantorGov := .no } : Act).g3 s353b_4_2n3).established == false ∧
    (authState.g4 s353b_4_2n4).established ∧
    (({ authState with knownLegis := .yes } : Act).g4 s353b_4_2n4).established == false ∧
    (({ authState with knownLegis := .unknown } : Act).g4 s353b_4_2n4).established == false := by
  decide +kernel

theorem forbidden_reports_on_court_hearings_need_the_ban_the_closed_hearing_and_the_premature_quotation :
    (court.abs_353d s353d_pun).established ∧
    (court.n1_353d s353d_n1).established ∧
    (({ court with lawBan := .no } : Act).n1_353d s353d_n1).established == false ∧
    (({ court with publicComm := .no } : Act).n1_353d s353d_n1).established == false ∧
    (({ court with closedHearing := .no } : Act).n1_353d s353d_n1).established == false ∧
    (({ court with closedHearing := .no, docContent := .yes } : Act).n1_353d s353d_n1).established ∧
    (courtGag.n2_353d s353d_n2).established ∧
    (({ courtGag with unauthorised := .no } : Act).n2_353d s353d_n2).established == false ∧
    (({ courtGag with courtDuty := .unknown } : Act).n2_353d s353d_n2).established == false ∧
    (courtIndict.n3_353d s353d_n3).established ∧
    (({ courtIndict with discussedPublic := .yes } : Act).n3_353d s353d_n3).established == false ∧
    (({ courtIndict with concluded := .yes } : Act).n3_353d s353d_n3).established == false ∧
    (({ courtIndict with concluded := .unknown } : Act).n3_353d s353d_n3).established == false ∧
    (({ courtIndict with verbatimPublic := .no } : Act).n3_353d s353d_n3).established == false ∧
    (({ court with intent := .no } : Act).abs_353d s353d_pun).established == false := by
  decide +kernel

theorem tax_secrecy_needs_the_status_the_knowledge_in_the_proceeding_and_the_lack_of_a_permission :
    (tax.abs1_355 s355_pun).established ∧
    (tax.n1_355 s355_1n1).established ∧
    (tax.a_355 s355_1n1a).established ∧
    (({ tax with permitted := .yes } : Act).abs1_355 s355_pun).established == false ∧
    (({ tax with permitted := .unknown } : Act).abs1_355 s355_pun).established == false ∧
    (({ tax with discloses := .no } : Act).abs1_355 s355_pun).established == false ∧
    (({ tax with discloses := .no, exploits := .yes } : Act).abs1_355 s355_pun).established ∧
    (({ tax with official := .no } : Act).abs1_355 s355_pun).established == false ∧
    (({ tax with official := .no, expert := .yes } : Act).abs1_355 s355_pun).established ∧
    (({ tax with procTax := .no } : Act).n1_355 s355_1n1).established == false ∧
    (({ tax with procTax := .no, otherOccasion := .yes } : Act).n1_355 s355_1n1).established ∧
    (({ tax with personalData := .no, tradeSecret := .yes } : Act).n2_355 s355_1n2).established ∧
    (({ tax with personalData := .no, tradeSecret := .yes, procTax := .no, otherOccasion := .yes } : Act).n2_355 s355_1n2).established == false ∧
    (({ tax with procTax := .no, hadAccess := .yes, retrievedUnauth := .yes } : Act).fiction355 s355_1s2).established ∧
    (({ tax with procTax := .no, hadAccess := .yes, retrievedUnauth := .no } : Act).fiction355 s355_1s2).established == false ∧
    (({ tax with personalData := .no, deceasedInfo := .yes } : Act).n1_355 s355_1n1).established ∧
    (({ tax with personalData := .no } : Act).n1_355 s355_1n1).established == false ∧
    (tax.app355 s355_3s1).established ∧
    (({ tax with appSuperior := .no } : Act).app355 s355_3s1).established == false ∧
    (({ tax with appSuperior := .no, appInjured := .yes } : Act).app355 s355_3s1).established ∧
    (({ tax with official := .no, expert := .yes, appSuperior := .no, appHead := .yes } : Act).appExpert355 s355_3s2).established ∧
    (({ tax with appHead := .yes } : Act).appExpert355 s355_3s2).established == false := by
  decide +kernel

theorem party_betrayal_and_incitement_need_their_status_and_act_and_the_forfeiture_of_office_needs_a_listed_offence :
    (lawyerBoth.abs1_356 s356_1_pun).established ∧
    (({ lawyerBoth with lawyer := .no, counsel := .yes } : Act).subj356 s356_1_subj).established ∧
    (({ lawyerBoth with lawyer := .no } : Act).abs1_356 s356_1_pun).established == false ∧
    (({ lawyerBoth with sameCase := .no } : Act).abs1_356 s356_1_pun).established == false ∧
    (({ lawyerBoth with breachDuty := .no } : Act).abs1_356 s356_1_pun).established == false ∧
    (({ lawyerBoth with consentOpponent := .yes, detriment := .yes } : Act).abs2_356 s356_2_pun).established ∧
    (({ lawyerBoth with consentOpponent := .yes, detriment := .no } : Act).abs2_356 s356_2_pun).established == false ∧
    (chief.abs1_357 s357_1_pun).established ∧
    (({ chief with induces := .no, attemptsInduce := .yes } : Act).induce357 s357_1_induce).established ∧
    (({ chief with induces := .no } : Act).abs1_357 s357_1_pun).established == false ∧
    (({ chief with induces := .no, allows := .yes } : Act).abs1_357 s357_1_pun).established ∧
    (({ chief with inOfficeOffence := .no } : Act).abs1_357 s357_1_pun).established == false ∧
    (({ chief with superior := .no } : Act).abs1_357 s357_1_pun).established == false ∧
    (({ chief with superior := .no, supervises := .yes, concernsSupervised := .yes } : Act).abs2_357 s357_2_eff).established ∧
    (({ chief with superior := .no, supervises := .yes, concernsSupervised := .no } : Act).abs2_357 s357_2_eff).established == false ∧
    (verdict.may358 s358_eff).established ∧
    (({ verdict with sentenceMonths := some 5 } : Act).may358 s358_eff).established == false ∧
    (({ verdict with sentenceMonths := none } : Act).may358 s358_eff).established == false ∧
    (({ verdict with conviction := .s353bAbs2 } : Act).may358 s358_eff).established == false ∧
    (({ verdict with conviction := .s353bAbs1 } : Act).may358 s358_eff).established ∧
    (({ verdict with conviction := .s345Abs2 } : Act).may358 s358_eff).established == false ∧
    (({ verdict with conviction := .s345Abs3, sentenceMonths := some 6 } : Act).may358 s358_eff).established := by
  decide +kernel

private def demo (id description : String) (h : Act) : PackageCase :=
  ⟨"stgb-" ++ id, description, h.findings, none, [],
    ["Vorsatz, Amtsträger- und sonstige Trägereigenschaft, Geheimnis, Offenbarung, Gefährdung, Ermächtigung, Strafantrag, Rechtsbeistand, Vorgesetzteneigenschaft und Verurteilung sind festgestellt."]⟩

def cases : List PackageCase := [
  demo "353b-official" "Ein Amtsträger offenbart ein dienstliches Geheimnis unbefugt und gefährdet wichtige öffentliche Interessen." secret,
  demo "353b-obliged-person" "Ein besonders Verpflichteter offenbart das ihm anvertraute Geheimnis." { secret with official := .no, obligedPublic := .yes },
  demo "353b-personnel-representative" "Ein Mitglied des Personalrats offenbart ein Geheimnis." { secret with official := .no, personnel := .yes },
  demo "353b-european-official" "Ein Europäischer Amtsträger offenbart ein Geheimnis." { secret with official := .no, euOfficial := .yes },
  demo "353b-no-endangering" "Die Offenbarung gefährdet keine wichtigen öffentlichen Interessen." { secret with endangers := .no },
  demo "353b-permitted" "Die Offenbarung war befugt." { secret with unauthorised := .no },
  demo "353b-open-endangering" "Ob wichtige öffentliche Interessen gefährdet wurden, ist offen." { secret with endangers := .unknown },
  demo "353b-negligent-endangering" "Der Täter offenbart vorsätzlich, gefährdet aber nur fahrlässig wichtige öffentliche Interessen." negl,
  demo "353b-negligent-but-intent" "Der Täter hat auch die Gefährdung gewollt." { negl with intent := .yes },
  demo "353b-legislature-secret" "Ein Gegenstand, dessen Geheimhaltung ein Gesetzgebungsorgan beschlossen hat, wird weitergegeben." gagged,
  demo "353b-formal-obligation" "Der Täter ist von einer amtlichen Stelle förmlich unter Hinweis auf die Strafbarkeit verpflichtet und macht die Nachricht öffentlich." { gagged with obligedLegis := .no, obligedFormally := .yes, warnedCriminal := .yes, letsReach := .no, publishes := .yes },
  demo "353b-no-warning" "Die förmliche Verpflichtung erfolgte ohne Hinweis auf die Strafbarkeit." { gagged with obligedLegis := .no, obligedFormally := .yes, warnedCriminal := .no },
  demo "353b-covered-by-paragraph-1" "Der Fall fällt bereits unter Absatz 1." { gagged with caseAbs1 := .yes },
  demo "353b-attempt" "Der Täter setzt zur Offenbarung an, ohne die Tat zu vollenden." { secret with completed := .no, endangers := .no },
  demo "353b-attempt-no-aim" "Der Täter wollte die Tat nicht begehen." { secret with completed := .no, aims := .no },
  demo "353b-press-aid" "Eine Journalistin nimmt das Geheimnis nur entgegen und wertet es aus." pressAid,
  demo "353b-press-beyond-receipt" "Die Beihilfehandlung geht über Entgegennahme, Auswertung und Veröffentlichung hinaus." { pressAid with limitedToReceipt := .no },
  demo "353b-press-not-protected" "Der Gehilfe gehört nicht zu den Berufsgeheimnisträgern nach § 53 Abs. 1 Satz 1 Nr. 5 StPO." { pressAid with pressPerson := .no },
  demo "353b-authorisation-legislature" "Der Präsident des Gesetzgebungsorgans ermächtigt; das Geheimnis wurde bei der Tätigkeit für das Gesetzgebungsorgan bekannt." authLegis,
  demo "353b-authorisation-legislature-resolution" "Der Präsident ermächtigt in einem Fall des Absatzes 2 Nr. 1." authGagLegis,
  demo "353b-authorisation-federal" "Die oberste Bundesbehörde ermächtigt; das Geheimnis wurde bei einer Bundesbehörde bekannt." authFederal,
  demo "353b-authorisation-federal-obligation" "Die oberste Bundesbehörde ermächtigt in einem Fall des Absatzes 2 Nr. 2 bei Verpflichtung durch den Bund." authGagFederal,
  demo "353b-authorisation-eu" "Die Bundesregierung ermächtigt, die Dienststelle der Union verlangt die Strafverfolgung." authEU,
  demo "353b-authorisation-eu-no-request" "Die Bundesregierung ermächtigt, ein Strafverlangen der Dienststelle fehlt." { authEU with strafverlangen := .no },
  demo "353b-authorisation-state" "Die oberste Landesbehörde ermächtigt in einem übrigen Fall." authState,
  demo "353b-authorisation-wrong-body" "Die oberste Landesbehörde ermächtigt, obwohl das Geheimnis bei einem Gesetzgebungsorgan bekannt wurde." { secretAuth with knownLegis := .yes, grantorState := .yes },
  demo "353b-no-authorisation" "Es liegt keine Ermächtigung vor." { authFederal with authorised := .no },
  demo "353d-closed-hearing" "Über eine Verhandlung unter Ausschluss der Öffentlichkeit wird entgegen einem Verbot öffentlich berichtet." court,
  demo "353d-official-document" "Über den Inhalt eines amtlichen Dokuments wird entgegen einem gesetzlichen Verbot öffentlich berichtet." { court with closedHearing := .no, docContent := .yes },
  demo "353d-no-statutory-ban" "Es gibt kein gesetzliches Verbot." { court with lawBan := .no },
  demo "353d-not-public" "Die Mitteilung erfolgt nicht öffentlich." { court with publicComm := .no },
  demo "353d-court-gag-order" "Ein Verfahrensbeteiligter offenbart entgegen einer gerichtlichen Schweigepflicht Tatsachen aus nichtöffentlicher Verhandlung." courtGag,
  demo "353d-court-gag-order-permitted" "Die Offenbarung war befugt." { courtGag with unauthorised := .no },
  demo "353d-indictment" "Die Anklageschrift wird im Wortlaut veröffentlicht, bevor sie in öffentlicher Verhandlung erörtert wurde." courtIndict,
  demo "353d-indictment-discussed" "Die Anklageschrift wurde bereits in öffentlicher Verhandlung erörtert." { courtIndict with discussedPublic := .yes },
  demo "353d-indictment-concluded" "Das Verfahren ist abgeschlossen." { courtIndict with concluded := .yes },
  demo "353d-no-intent" "Dem Täter fehlt der Vorsatz." { court with intent := .no },
  demo "355-disclosure" "Ein Amtsträger offenbart personenbezogene Daten aus einem Steuerverwaltungsverfahren unbefugt." tax,
  demo "355-criminal-proceeding" "Die Daten wurden in einem Strafverfahren wegen einer Steuerstraftat bekannt." { tax with procTax := .no, procCrim := .yes },
  demo "355-other-occasion" "Die Daten wurden aus anderem dienstlichen Anlass bekannt." { tax with procTax := .no, otherOccasion := .yes },
  demo "355-trade-secret" "Der Amtsträger offenbart ein fremdes Betriebsgeheimnis." { tax with personalData := .no, tradeSecret := .yes },
  demo "355-exploitation" "Der Amtsträger verwertet die Daten für sich." { tax with discloses := .no, exploits := .yes },
  demo "355-retrieval" "Die Daten wurden unbefugt abgerufen und gelten als im Verfahren bekannt geworden." { tax with procTax := .no, hadAccess := .yes, retrievedUnauth := .yes },
  demo "355-deceased-person" "Die Information betrifft eine verstorbene Person." { tax with personalData := .no, deceasedInfo := .yes },
  demo "355-permitted" "Eine Offenbarungsbefugnis nach der Abgabenordnung liegt vor." { tax with permitted := .yes },
  demo "355-open-permission" "Ob eine Offenbarungsbefugnis besteht, ist offen." { tax with permitted := .unknown },
  demo "355-obliged-person" "Ein für den öffentlichen Dienst besonders Verpflichteter steht dem Amtsträger gleich." { tax with official := .no, obligedPublic := .yes },
  demo "355-expert" "Ein amtlich zugezogener Sachverständiger; der Behördenleiter stellt Antrag." { tax with official := .no, expert := .yes, appSuperior := .no, appHead := .yes },
  demo "355-church-office" "Der Träger eines Kirchenamtes steht dem Amtsträger gleich." { tax with official := .no, churchOffice := .yes },
  demo "355-no-status" "Der Täter ist weder Amtsträger noch gleichgestellt." { tax with official := .no },
  demo "355-no-application" "Es fehlt ein Strafantrag." { tax with appSuperior := .no },
  demo "355-injured-application" "Der Verletzte stellt Strafantrag." { tax with appSuperior := .no, appInjured := .yes },
  demo "355-expert-head-without-application" "Der Behördenleiter hat keinen Antrag gestellt." { tax with official := .no, expert := .yes },
  demo "355-no-intent" "Dem Täter fehlt der Vorsatz." { tax with intent := .no },
  demo "356-lawyer-serves-both" "Ein Anwalt dient in derselben Rechtssache beiden Parteien pflichtwidrig." lawyerBoth,
  demo "356-legal-counsel" "Ein anderer Rechtsbeistand dient beiden Parteien." { lawyerBoth with lawyer := .no, counsel := .yes },
  demo "356-different-case" "Es handelt sich um verschiedene Rechtssachen." { lawyerBoth with sameCase := .no },
  demo "356-dutiful" "Der Anwalt handelt nicht pflichtwidrig." { lawyerBoth with breachDuty := .no },
  demo "356-not-lawyer" "Der Täter ist weder Anwalt noch Rechtsbeistand." { lawyerBoth with lawyer := .no },
  demo "356-with-consent" "Der Anwalt handelt im Einverständnis mit der Gegenpartei zum Nachteil seiner Partei." { lawyerBoth with consentOpponent := .yes, detriment := .yes },
  demo "356-consent-without-detriment" "Die Partei erleidet keinen Nachteil." { lawyerBoth with consentOpponent := .yes, detriment := .no },
  demo "357-induces" "Ein Vorgesetzter verleitet seine Untergebenen zu einer rechtswidrigen Tat im Amt." chief,
  demo "357-attempts-to-induce" "Der Vorgesetzte unternimmt es, Untergebene zu verleiten." { chief with induces := .no, attemptsInduce := .yes },
  demo "357-allows" "Der Vorgesetzte lässt die rechtswidrige Tat geschehen." { chief with induces := .no, allows := .yes },
  demo "357-no-offence-in-office" "Die Tat ist keine rechtswidrige Tat im Amt." { chief with inOfficeOffence := .no },
  demo "357-not-a-superior" "Der Täter ist kein Vorgesetzter." { chief with superior := .no },
  demo "357-supervisor" "Ein aufsichtführender Amtsträger lässt die Tat in den beaufsichtigten Geschäften geschehen." { chief with superior := .no, induces := .no, allows := .yes, supervises := .yes, concernsSupervised := .yes },
  demo "357-supervisor-other-business" "Die Tat betrifft nicht die beaufsichtigten Geschäfte." { chief with superior := .no, supervises := .yes, concernsSupervised := .no },
  demo "358-listed-offence" "Acht Monate Freiheitsstrafe wegen Rechtsbeugung." verdict,
  demo "358-short-sentence" "Nur fünf Monate Freiheitsstrafe." { verdict with sentenceMonths := some 5 },
  demo "358-unlisted-offence" "Verurteilung wegen Verletzung des Dienstgeheimnisses nach Absatz 2." { verdict with conviction := .s353bAbs2 },
  demo "358-section-353b-paragraph-1" "Verurteilung nach § 353b Abs. 1." { verdict with conviction := .s353bAbs1 },
  demo "358-open-sentence" "Die Höhe der Strafe ist offen." { verdict with sentenceMonths := none }
]

end Examples

def package : Package := ⟨"office-offences-two",
  "Verletzung des Dienstgeheimnisses, verbotene Mitteilungen über Gerichtsverhandlungen, Verletzung des Steuergeheimnisses, Parteiverrat, Verleitung eines Untergebenen und Nebenfolgen nach §§ 353b bis 358 StGB",
  Examples.cases⟩

end GermanLegalLean.StGB.OfficeOffencesTwo
