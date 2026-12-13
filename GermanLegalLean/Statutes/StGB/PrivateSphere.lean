import GermanLegalLean.Statutes.StGB.Mitigation

namespace GermanLegalLean.StGB.PrivateSphere

open BGB (Branch Package PackageCase)
open Mitigation (Range)

-- § 201a
abbrev s201aR1 := "stgb.201a.1.1.punishment-for-image-offences-against-the-personal-sphere"
abbrev s201aN1 := "stgb.201a.1.1.1.image-of-a-person-in-a-dwelling-or-protected-room"
abbrev s201aN2 := "stgb.201a.1.1.2.image-showing-the-helplessness-of-a-person"
abbrev s201aN3 := "stgb.201a.1.1.3.image-showing-a-deceased-person-in-a-grossly-offensive-way"
abbrev s201aN4 := "stgb.201a.1.1.4.using-or-passing-on-an-image-made-by-an-offence"
abbrev s201aN5 := "stgb.201a.1.1.5.passing-on-a-lawfully-made-image-without-authority"
abbrev s201aA2a := "stgb.201a.2.1.passing-on-an-image-damaging-the-reputation"
abbrev s201aA2b := "stgb.201a.2.2.same-for-an-image-of-a-deceased-person"
abbrev s201aA3 := "stgb.201a.3.1.punishment-for-nude-images-of-minors-for-payment"
abbrev s201aA3n1 := "stgb.201a.3.1.1.producing-or-offering-for-payment"
abbrev s201aA3n2 := "stgb.201a.3.1.2.obtaining-for-payment"
abbrev s201aA4 := "stgb.201a.4.1.acts-in-pursuit-of-overriding-legitimate-interests"
abbrev s201aA5 := "stgb.201a.5.1.confiscation-of-image-carriers-and-devices"
-- § 202b
abbrev s202bT := "stgb.202b.1.interception-of-data-not-meant-for-oneself"
abbrev s202bR := "stgb.202b.1.punishment-for-interception-of-data"
abbrev s202bS := "stgb.202b.1.subsidiary-to-offences-with-a-heavier-punishment"
-- § 202c
abbrev s202cT := "stgb.202c.1.1.preparing-an-offence-under-section-202a-or-202b"
abbrev s202cN1 := "stgb.202c.1.1.1.passwords-or-security-codes"
abbrev s202cN2 := "stgb.202c.1.1.2.computer-programs-for-such-an-offence"
abbrev s202cH := "stgb.202c.1.1.handling-by-producing-obtaining-selling-or-passing-on"
abbrev s202cR := "stgb.202c.1.1.punishment-for-preparing-data-offences"
-- § 202d
abbrev s202dD := "stgb.202d.1.1.data-not-generally-accessible-obtained-by-an-unlawful-act"
abbrev s202dH := "stgb.202d.1.1.procuring-or-passing-on-the-data"
abbrev s202dA := "stgb.202d.1.1.intent-to-enrich-or-to-harm"
abbrev s202dR := "stgb.202d.1.1.punishment-for-data-handling"
abbrev s202dA2 := "stgb.202d.2.1.punishment-not-heavier-than-for-the-prior-offence"
abbrev s202dA3 := "stgb.202d.3.1.not-for-acts-fulfilling-lawful-official-or-professional-duties"
abbrev s202dA3b := "stgb.202d.3.2.examples-of-such-duties"
abbrev s202dN1 := "stgb.202d.3.2.1.authorities-feeding-data-into-official-proceedings"
abbrev s202dN2 := "stgb.202d.3.2.2.professional-acts-of-persons-under-section-53-stpo"
-- § 204
abbrev s204Z := "stgb.204.1.1.exploiting-a-secret-without-authority"
abbrev s204B := "stgb.204.1.1.trade-or-business-secret-as-an-example"
abbrev s204V := "stgb.204.1.1.bound-to-secrecy-under-section-203"
abbrev s204R := "stgb.204.1.1.punishment-for-exploiting-secrets"
abbrev s204A2 := "stgb.204.2.1.also-after-the-death-of-the-person-concerned"
-- § 205
abbrev s205A1a := "stgb.205.1.1.complaint-required-for-sections-201-202-203-and-204"
abbrev s205A1b := "stgb.205.1.2.complaint-or-special-public-interest-for-201a-202a-202b-202d"
abbrev s205A2a := "stgb.205.2.1.right-passes-to-relatives-on-death"
abbrev s205A2b := "stgb.205.2.2.right-passes-to-heirs-for-secrets-outside-the-private-sphere"
abbrev s205A2c := "stgb.205.2.3.disclosure-or-exploitation-after-death"
abbrev s205A2d := "stgb.205.2.4.relatives-hold-the-right-for-images-of-the-deceased"
-- § 206
abbrev s206T1 := "stgb.206.1.1.disclosing-facts-covered-by-post-or-telecommunications-secrecy"
abbrev s206R1 := "stgb.206.1.1.punishment-for-disclosing-secrecy-protected-facts"
abbrev s206R2 := "stgb.206.2.1.same-punishment-for-insiders-handling-consigned-items"
abbrev s206N1 := "stgb.206.2.1.1.opening-a-sealed-item-or-learning-its-contents"
abbrev s206N2 := "stgb.206.2.1.2.suppressing-a-consigned-item"
abbrev s206N3 := "stgb.206.2.1.3.permitting-or-furthering-such-acts"
abbrev s206A3 := "stgb.206.3.1.extension-to-supervisors-contractors-and-plant-builders"
abbrev s206A3n1 := "stgb.206.3.1.1.supervising-the-enterprise"
abbrev s206A3n2 := "stgb.206.3.1.2.entrusted-with-providing-the-services"
abbrev s206A3n3 := "stgb.206.3.1.3.entrusted-with-building-or-working-on-installations"
abbrev s206A4 := "stgb.206.4.1.disclosing-facts-learned-by-an-official-through-an-intrusion"
abbrev s206R4 := "stgb.206.4.1.punishment-for-disclosure-by-an-official"
abbrev s206A5a := "stgb.206.5.1.postal-secrecy-covers-circumstances-and-contents"
abbrev s206A5b := "stgb.206.5.2.telecommunications-secrecy-covers-contents-and-circumstances"
abbrev s206A5c := "stgb.206.5.3.telecommunications-secrecy-covers-failed-connection-attempts"

def upTo (months : Nat) : Range := { maxMonths := months, fineMaxRates := some 360 }

/-- Strafrahmen nach § 201a Abs. 1 und 3, § 202b, § 202c, § 204 Abs. 1 und § 206 Abs. 4: bis zu zwei Jahre oder Geldstrafe. -/
def twoYears : Range := upTo 24
def threeYears : Range := upTo 36
def fiveYears : Range := upTo 60

/-- Die Tat, für die der Strafantrag nach § 205 geprüft wird (Eingabe). -/
inductive Offence where
  | o201 | o201a | o201aNr3 | o201aDead | o202 | o202a | o202b | o202d | o203 | o204 | other
  deriving BEq, DecidableEq, Repr

structure Act where
  actor : String
  offence : Offence := .other
  /-- Höchstmaß der Freiheitsstrafe der Vortat in Monaten (§ 202d Abs. 2), falls bekannt. -/
  priorMax : Option Nat := none
  intent : Evidence := .unknown
  authorised : Evidence := .unknown
  -- § 201a
  inSpace : Evidence := .unknown
  makesImage : Evidence := .unknown
  coreViolated : Evidence := .unknown
  helplessShown : Evidence := .unknown
  deceasedShown : Evidence := .unknown
  madeByOffence : Evidence := .unknown
  usedOrShared : Evidence := .unknown
  lawfulImage : Evidence := .unknown
  knowing : Evidence := .unknown
  shareAuthorised : Evidence := .unknown
  imageNr3 : Evidence := .unknown
  imageNr23 : Evidence := .unknown
  shares : Evidence := .unknown
  damaging : Evidence := .unknown
  personDeceased : Evidence := .unknown
  nudeMinor : Evidence := .unknown
  producesOffers : Evidence := .unknown
  forPayment : Evidence := .unknown
  obtainsForPay : Evidence := .unknown
  overriding : Evidence := .unknown
  usedByOffender : Evidence := .unknown
  -- § 202b
  notIntended : Evidence := .unknown
  tech : Evidence := .unknown
  nonpublic : Evidence := .unknown
  emission : Evidence := .unknown
  obtained : Evidence := .unknown
  heavier : Evidence := .unknown
  -- § 202c
  prepares : Evidence := .unknown
  credentials : Evidence := .unknown
  programs : Evidence := .unknown
  handles202c : Evidence := .unknown
  -- § 202d
  isData : Evidence := .unknown
  notPublic : Evidence := .unknown
  unlawfulOrigin : Evidence := .unknown
  handles202d : Evidence := .unknown
  enrichHarm : Evidence := .unknown
  dutyOnly : Evidence := .unknown
  officialUse : Evidence := .unknown
  pressWork : Evidence := .unknown
  -- § 204
  foreignSecret : Evidence := .unknown
  businessSecret : Evidence := .unknown
  obliged : Evidence := .unknown
  exploits : Evidence := .unknown
  afterDeath : Evidence := .unknown
  -- § 205
  complaint : Evidence := .unknown
  publicInterest : Evidence := .unknown
  injuredDied : Evidence := .unknown
  outsideSphere : Evidence := .unknown
  -- § 206
  communicates : Evidence := .unknown
  learnedAsHolder : Evidence := .unknown
  holder : Evidence := .unknown
  postContent : Evidence := .unknown
  postCirc : Evidence := .unknown
  telContent : Evidence := .unknown
  telCirc : Evidence := .unknown
  failedTries : Evidence := .unknown
  opens : Evidence := .unknown
  suppresses : Evidence := .unknown
  permits : Evidence := .unknown
  supervises : Evidence := .unknown
  entrusted : Evidence := .unknown
  plantBuilder : Evidence := .unknown
  officialOutside : Evidence := .unknown
  learnedByIntrusion : Evidence := .unknown
  deriving Repr

private def f (label : String) (e : Evidence) (src : String) : Guard := Guard.fact label e [src]
private def ev (b : Bool) : Evidence := if b then .yes else .no

def Act.unb (h : Act) (s : String) : Guard := .neg (f "Der Täter ist zur Handlung befugt (Einwilligung oder Rechtfertigung)" h.authorised s)
def Act.shareUnb (h : Act) (s : String) : Guard :=
  .neg (f "Das Zugänglichmachen ist befugt (Einwilligung oder Rechtfertigung)" h.shareAuthorised s)
def Act.vors (h : Act) (s : String) : Guard := f "Vorsatz" h.intent s

-- § 201a
def Act.overriding201a (h : Act) (s : String) : Guard :=
  f "Handlung in Wahrnehmung überwiegender berechtigter Interessen (Kunst, Wissenschaft, Forschung, Lehre, Berichterstattung oder ähnliche Zwecke)" h.overriding s
def Act.exempt23 (h : Act) (s : String) : Guard :=
  .all [h.overriding201a s, f "Die Aufnahme ist von der in Nr. 2 oder 3 bezeichneten Art" h.imageNr23 s]
def Act.n1_201a (h : Act) (s : String) : Guard := .all [h.vors s,
  f "Die Person befindet sich in einer Wohnung oder einem gegen Einblick besonders geschützten Raum" h.inSpace s,
  f "Stellt eine Bildaufnahme her oder überträgt sie" h.makesImage s, h.unb s,
  f "Verletzt dadurch den höchstpersönlichen Lebensbereich der abgebildeten Person" h.coreViolated s]
def Act.n2b_201a (h : Act) (s : String) : Guard := .all [h.vors s,
  f "Die Bildaufnahme stellt die Hilflosigkeit einer anderen Person zur Schau" h.helplessShown s,
  f "Stellt die Bildaufnahme her oder überträgt sie" h.makesImage s, h.unb s,
  f "Verletzt dadurch den höchstpersönlichen Lebensbereich der abgebildeten Person" h.coreViolated s]
def Act.n2_201a (h : Act) (s : String) : Guard := .all [h.n2b_201a s, .neg (h.overriding201a s)]
def Act.n3b_201a (h : Act) (s : String) : Guard := .all [h.vors s,
  f "Die Bildaufnahme stellt in grob anstößiger Weise eine verstorbene Person zur Schau" h.deceasedShown s,
  f "Stellt die Bildaufnahme her oder überträgt sie" h.makesImage s, h.unb s]
def Act.n3_201a (h : Act) (s : String) : Guard := .all [h.n3b_201a s, .neg (h.overriding201a s)]
def Act.n4b_201a (h : Act) (s : String) : Guard := .all [h.vors s,
  f "Die Bildaufnahme ist durch eine Tat nach den Nummern 1 bis 3 hergestellt" h.madeByOffence s,
  f "Gebraucht die Aufnahme oder macht sie einer dritten Person zugänglich" h.usedOrShared s]
def Act.n4_201a (h : Act) (s : String) : Guard := .all [h.n4b_201a s, .neg (h.exempt23 s)]
def Act.n5b_201a (h : Act) (s : String) : Guard := .all [h.vors s,
  f "Die Bildaufnahme der in den Nummern 1 bis 3 bezeichneten Art ist befugt hergestellt" h.lawfulImage s,
  f "Wissentlich" h.knowing s, f "Macht die Aufnahme einer dritten Person zugänglich" h.shares s, h.shareUnb s,
  .any [f "Die Aufnahme ist von der in Nr. 3 bezeichneten Art (verstorbene Person)" h.imageNr3 s,
    f "Verletzt dadurch den höchstpersönlichen Lebensbereich der abgebildeten Person" h.coreViolated s]]
def Act.n5_201a (h : Act) (s : String) : Guard := .all [h.n5b_201a s, .neg (h.exempt23 s)]
def Act.abs1_201a (h : Act) (s : String) : Guard :=
  .any [h.n1_201a s, h.n2_201a s, h.n3_201a s, h.n4_201a s, h.n5_201a s]
def Act.abs2b_201a (h : Act) (s : String) : Guard := .all [h.vors s,
  f "Die Bildaufnahme ist geeignet, dem Ansehen der abgebildeten Person erheblich zu schaden" h.damaging s,
  f "Macht die Aufnahme einer dritten Person zugänglich" h.shares s, h.shareUnb s]
def Act.abs2a_201a (h : Act) (s : String) : Guard :=
  .all [h.abs2b_201a s, .neg (f "Die abgebildete Person ist verstorben" h.personDeceased s), .neg (h.overriding201a s)]
def Act.abs2d_201a (h : Act) (s : String) : Guard :=
  .all [h.abs2b_201a s, f "Die abgebildete Person ist verstorben" h.personDeceased s, .neg (h.overriding201a s)]
def Act.abs3b_201a (h : Act) (s : String) : Guard := .all [h.vors s,
  f "Die Bildaufnahme hat die Nacktheit einer Person unter achtzehn Jahren zum Gegenstand" h.nudeMinor s]
def Act.abs3n1_201a (h : Act) (s : String) : Guard := .all [h.abs3b_201a s,
  f "Stellt die Aufnahme her oder bietet sie an" h.producesOffers s,
  f "Um sie einer dritten Person gegen Entgelt zu verschaffen" h.forPayment s, .neg (h.overriding201a s)]
def Act.abs3n2_201a (h : Act) (s : String) : Guard := .all [h.abs3b_201a s,
  f "Verschafft sich oder einer dritten Person die Aufnahme gegen Entgelt" h.obtainsForPay s, .neg (h.overriding201a s)]
def Act.abs3_201a (h : Act) (s : String) : Guard := .any [h.abs3n1_201a s, h.abs3n2_201a s]
def Act.any201a (h : Act) (s : String) : Guard :=
  .any [h.abs1_201a s, h.abs2a_201a s, h.abs2d_201a s, h.abs3_201a s]
def Act.privileged201a (h : Act) (s : String) : Guard := .all [h.overriding201a s,
  .any [h.n2b_201a s, h.n3b_201a s, h.abs2b_201a s, h.abs3n1_201a s, h.abs3n2_201a s,
    .all [h.n4b_201a s, f "Die Aufnahme ist von der in Nr. 2 oder 3 bezeichneten Art" h.imageNr23 s],
    .all [h.n5b_201a s, f "Die Aufnahme ist von der in Nr. 2 oder 3 bezeichneten Art" h.imageNr23 s]]]
def Act.confiscate201a (h : Act) (s : String) : Guard := .all [h.any201a s,
  f "Täter oder Teilnehmer hat den Bildträger, das Bildaufnahmegerät oder ein anderes technisches Mittel verwendet" h.usedByOffender s]

-- § 202b
def Act.act202b (h : Act) (s : String) : Guard := .all [h.vors s, h.unb s,
  f "Die Daten sind nicht für den Täter bestimmt" h.notIntended s,
  f "Unter Anwendung von technischen Mitteln" h.tech s,
  f "Verschafft die Daten sich oder einem anderen" h.obtained s,
  .any [f "Aus einer nichtöffentlichen Datenübermittlung" h.nonpublic s,
    f "Aus der elektromagnetischen Abstrahlung einer Datenverarbeitungsanlage" h.emission s]]
def Act.heavier202b (h : Act) (s : String) : Guard :=
  f "Die Tat ist in anderen Vorschriften mit schwererer Strafe bedroht" h.heavier s
def Act.punish202b (h : Act) (s : String) : Guard := .all [h.act202b s, .neg (h.heavier202b s)]
def Act.displaced202b (h : Act) (s : String) : Guard := .all [h.act202b s, h.heavier202b s]

-- § 202c
def Act.n1_202c (h : Act) (s : String) : Guard :=
  f "Passwörter oder sonstige Sicherungscodes, die den Zugang zu Daten ermöglichen" h.credentials s
def Act.n2_202c (h : Act) (s : String) : Guard :=
  f "Computerprogramme, deren Zweck die Begehung einer Tat nach § 202a oder § 202b ist" h.programs s
def Act.act202c (h : Act) (s : String) : Guard := .all [h.vors s,
  f "Bereitet eine Straftat nach § 202a oder § 202b vor" h.prepares s,
  .any [h.n1_202c s, h.n2_202c s],
  f "Stellt her, verschafft sich oder einem anderen, verkauft, überlässt, verbreitet oder macht sonst zugänglich" h.handles202c s]
def Act.handling202c (h : Act) (s : String) : Guard :=
  f "Stellt her, verschafft sich oder einem anderen, verkauft, überlässt, verbreitet oder macht sonst zugänglich" h.handles202c s

-- § 202d
def Act.dutyN1 (h : Act) (s : String) : Guard := .all [
  f "Handlung eines Amtsträgers oder seines Beauftragten" h.officialUse s,
  f "Die Daten sollen ausschließlich in einem Besteuerungs-, Straf- oder Ordnungswidrigkeitenverfahren verwertet werden" h.dutyOnly s]
def Act.dutyN2 (h : Act) (s : String) : Guard := .all [
  f "Berufliche Handlung einer Person nach § 53 Abs. 1 Satz 1 Nr. 5 StPO" h.pressWork s,
  f "Die Daten werden entgegengenommen, ausgewertet oder veröffentlicht" h.dutyOnly s]
def Act.duty202d (h : Act) (s : String) : Guard :=
  f "Die Handlung dient ausschließlich der Erfüllung rechtmäßiger dienstlicher oder beruflicher Pflichten" h.dutyOnly s
def Act.data202d (h : Act) (s : String) : Guard := .all [
  f "Daten im Sinne des § 202a Abs. 2" h.isData s,
  f "Die Daten sind nicht allgemein zugänglich" h.notPublic s,
  f "Ein anderer hat die Daten durch eine rechtswidrige Tat erlangt" h.unlawfulOrigin s]
def Act.aim202d (h : Act) (s : String) : Guard :=
  f "Um sich oder einen Dritten zu bereichern oder einen anderen zu schädigen" h.enrichHarm s
def Act.handling202d (h : Act) (s : String) : Guard :=
  f "Verschafft die Daten sich oder einem anderen, überlässt sie, verbreitet sie oder macht sie sonst zugänglich" h.handles202d s
def Act.exempt202d (h : Act) (s : String) : Guard := .any [h.duty202d s, h.dutyN1 s, h.dutyN2 s]
def Act.act202d (h : Act) (s : String) : Guard := .all [h.vors s, h.data202d s, h.handling202d s, h.aim202d s]
def Act.punish202d (h : Act) (s : String) : Guard := .all [h.act202d s, .neg (h.exempt202d s)]
def Act.cap202d (h : Act) : Range := upTo (match h.priorMax with | some m => min 36 m | none => 36)

-- § 204
def Act.business204 (h : Act) (s : String) : Guard :=
  f "Das Geheimnis ist ein Betriebs- oder Geschäftsgeheimnis" h.businessSecret s
def Act.bound204 (h : Act) (s : String) : Guard :=
  f "Der Täter ist nach § 203 zur Geheimhaltung verpflichtet" h.obliged s
def Act.act204 (h : Act) (s : String) : Guard := .all [h.vors s, h.unb s,
  f "Fremdes Geheimnis" h.foreignSecret s, h.bound204 s, f "Verwertet das Geheimnis" h.exploits s]
def Act.afterDeath204 (h : Act) (s : String) : Guard :=
  .all [h.act204 s, f "Der Täter verwertet das Geheimnis nach dem Tod des Betroffenen" h.afterDeath s]

-- § 205
def Act.kind1_205 (h : Act) (s : String) : Guard :=
  f "Tat nach § 201 Abs. 1 oder 2, § 202, § 203 oder § 204"
    (ev (h.offence == .o201 || h.offence == .o202 || h.offence == .o203 || h.offence == .o204)) s
def Act.kind2_205 (h : Act) (s : String) : Guard :=
  f "Tat nach § 201a, § 202a, § 202b oder § 202d"
    (ev (h.offence == .o201a || h.offence == .o201aNr3 || h.offence == .o201aDead || h.offence == .o202a ||
      h.offence == .o202b || h.offence == .o202d)) s
def Act.secretKind205 (h : Act) (s : String) : Guard :=
  f "Tat nach § 203 oder § 204" (ev (h.offence == .o203 || h.offence == .o204)) s
def Act.applied1 (h : Act) (s : String) : Guard :=
  .all [h.kind1_205 s, f "Strafantrag liegt vor" h.complaint s]
def Act.applied2 (h : Act) (s : String) : Guard := .all [h.kind2_205 s,
  .any [f "Strafantrag liegt vor" h.complaint s,
    f "Die Strafverfolgungsbehörde hält wegen des besonderen öffentlichen Interesses ein Einschreiten von Amts wegen für geboten" h.publicInterest s]]
def Act.relatives205 (h : Act) (s : String) : Guard := .all [
  .any [h.kind1_205 s, h.kind2_205 s],
  f "Der Verletzte ist gestorben" h.injuredDied s,
  .neg (f "Tat nach § 202a, § 202b oder § 202d"
    (ev (h.offence == .o202a || h.offence == .o202b || h.offence == .o202d)) s)]
def Act.heirs205 (h : Act) (s : String) : Guard := .all [h.secretKind205 s,
  f "Der Verletzte ist gestorben" h.injuredDied s,
  f "Das Geheimnis gehört nicht zum persönlichen Lebensbereich des Verletzten" h.outsideSphere s]
def Act.later205 (h : Act) (s : String) : Guard := .all [h.secretKind205 s,
  f "Der Täter offenbart oder verwertet das Geheimnis nach dem Tod des Betroffenen" h.afterDeath s]
def Act.images205 (h : Act) (s : String) : Guard :=
  f "Tat nach § 201a Abs. 1 Nr. 3 oder Abs. 2 Satz 2"
    (ev (h.offence == .o201aNr3 || h.offence == .o201aDead)) s

-- § 206
def Act.secret206 (h : Act) (s : String) : Guard := .any [
  f "Nähere Umstände des Postverkehrs bestimmter Personen" h.postCirc s,
  f "Inhalt von Postsendungen" h.postContent s,
  f "Inhalt der Telekommunikation" h.telContent s,
  f "Nähere Umstände der Telekommunikation" h.telCirc s,
  f "Nähere Umstände erfolgloser Verbindungsversuche" h.failedTries s]
def Act.post206 (h : Act) (s : String) : Guard := .any [
  f "Nähere Umstände des Postverkehrs bestimmter Personen" h.postCirc s,
  f "Inhalt von Postsendungen" h.postContent s]
def Act.tel206 (h : Act) (s : String) : Guard := .any [
  f "Inhalt der Telekommunikation" h.telContent s,
  f "Nähere Umstände der Telekommunikation" h.telCirc s]
def Act.insider206 (h : Act) (s : String) : Guard :=
  f "Inhaber oder Beschäftigter eines Unternehmens, das geschäftsmäßig Post- oder Telekommunikationsdienste erbringt" h.holder s
def Act.n1_206 (h : Act) (s : String) : Guard :=
  f "Öffnet eine anvertraute verschlossene Sendung oder verschafft sich unter Anwendung technischer Mittel Kenntnis von ihrem Inhalt" h.opens s
def Act.n2_206 (h : Act) (s : String) : Guard :=
  f "Unterdrückt eine dem Unternehmen anvertraute Sendung" h.suppresses s
def Act.n3_206 (h : Act) (s : String) : Guard :=
  f "Gestattet oder fördert eine Handlung nach Absatz 1 oder Nr. 1 oder 2" h.permits s
def Act.p1_206 (h : Act) (s : String) : Guard :=
  f "Nimmt Aufgaben der Aufsicht über das Unternehmen wahr" h.supervises s
def Act.p2_206 (h : Act) (s : String) : Guard :=
  f "Ist vom Unternehmen oder mit dessen Ermächtigung mit dem Erbringen der Dienste betraut" h.entrusted s
def Act.p3_206 (h : Act) (s : String) : Guard :=
  f "Ist mit der Herstellung einer dem Betrieb dienenden Anlage oder mit Arbeiten daran betraut" h.plantBuilder s
def Act.ext206 (h : Act) (s : String) : Guard := .any [h.p1_206 s, h.p2_206 s, h.p3_206 s]
def Act.core1_206 (h : Act) (person : Guard) (s : String) : Guard := .all [h.vors s, h.unb s, person,
  f "Macht einer anderen Person eine Mitteilung über Tatsachen" h.communicates s,
  h.secret206 s, f "Die Tatsachen sind dem Täter als Inhaber oder Beschäftigtem des Unternehmens bekanntgeworden" h.learnedAsHolder s]
def Act.core2_206 (h : Act) (person : Guard) (s : String) : Guard :=
  .all [h.vors s, h.unb s, person, .any [h.n1_206 s, h.n2_206 s, h.n3_206 s]]
def Act.abs1_206 (h : Act) (s : String) : Guard := h.core1_206 (h.insider206 s) s
def Act.abs2_206 (h : Act) (s : String) : Guard := h.core2_206 (h.insider206 s) s
def Act.abs3_206 (h : Act) (s : String) : Guard :=
  .any [h.core1_206 (h.ext206 s) s, h.core2_206 (h.ext206 s) s]
def Act.abs4_206 (h : Act) (s : String) : Guard := .all [h.vors s, h.unb s,
  f "Außerhalb des Post- oder Telekommunikationsbereichs tätiger Amtsträger" h.officialOutside s,
  f "Macht einer anderen Person eine Mitteilung über Tatsachen" h.communicates s,
  f "Die Tatsachen sind durch einen befugten oder unbefugten Eingriff in das Post- oder Fernmeldegeheimnis bekanntgeworden" h.learnedByIntrusion s]

def Act.findings (h : Act) : List (Branch String) :=
  let b := fun (id src : String) (out : String) (g : Guard) => (⟨id, [src], h.actor, out, g, none⟩ : Branch String)
  let t := fun (name : String) (r : Range) => s!"{name}: {r.text}"
  [b "stgb-201a-r1" s201aR1 (t "Verletzung des höchstpersönlichen Lebensbereichs durch Bildaufnahmen" twoYears) (h.abs1_201a s201aR1),
   b "stgb-201a-n1" s201aN1 "Bildaufnahme einer Person in Wohnung oder geschütztem Raum" (h.n1_201a s201aN1),
   b "stgb-201a-n2" s201aN2 "Bildaufnahme, die die Hilflosigkeit einer Person zur Schau stellt" (h.n2_201a s201aN2),
   b "stgb-201a-n3" s201aN3 "Bildaufnahme, die eine verstorbene Person in grob anstößiger Weise zur Schau stellt" (h.n3_201a s201aN3),
   b "stgb-201a-n4" s201aN4 "Gebrauch oder Zugänglichmachen einer durch eine Tat hergestellten Bildaufnahme" (h.n4_201a s201aN4),
   b "stgb-201a-n5" s201aN5 "Unbefugtes wissentliches Zugänglichmachen einer befugt hergestellten Bildaufnahme" (h.n5_201a s201aN5),
   b "stgb-201a-2a" s201aA2a (t "Zugänglichmachen einer rufschädigenden Bildaufnahme" twoYears) (h.abs2a_201a s201aA2a),
   b "stgb-201a-2b" s201aA2b (t "Zugänglichmachen einer rufschädigenden Bildaufnahme einer verstorbenen Person" twoYears) (h.abs2d_201a s201aA2b),
   b "stgb-201a-3" s201aA3 (t "Bildaufnahme der Nacktheit einer Person unter achtzehn Jahren gegen Entgelt" twoYears) (h.abs3_201a s201aA3),
   b "stgb-201a-3n1" s201aA3n1 "Herstellen oder Anbieten, um die Aufnahme gegen Entgelt zu verschaffen" (h.abs3n1_201a s201aA3n1),
   b "stgb-201a-3n2" s201aA3n2 "Sich oder einer dritten Person die Aufnahme gegen Entgelt verschaffen" (h.abs3n2_201a s201aA3n2),
   b "stgb-201a-4" s201aA4 "Nicht strafbar: Wahrnehmung überwiegender berechtigter Interessen" (h.privileged201a s201aA4),
   b "stgb-201a-5" s201aA5 "Einziehung von Bildträgern und Geräten im Ermessen möglich" (h.confiscate201a s201aA5),
   b "stgb-202b-t" s202bT "Abfangen von Daten" (h.act202b s202bT),
   b "stgb-202b-r" s202bR (t "Abfangen von Daten" twoYears) (h.punish202b s202bR),
   b "stgb-202b-s" s202bS "§ 202b tritt hinter die Vorschrift mit schwererer Strafdrohung zurück" (h.displaced202b s202bS),
   b "stgb-202c-t" s202cT "Vorbereiten einer Straftat nach § 202a oder § 202b durch Passwörter oder Programme" (h.act202c s202cT),
   b "stgb-202c-n1" s202cN1 "Passwörter oder Sicherungscodes als Tatmittel" (h.n1_202c s202cN1),
   b "stgb-202c-n2" s202cN2 "Computerprogramme zur Begehung einer solchen Tat als Tatmittel" (h.n2_202c s202cN2),
   b "stgb-202c-h" s202cH "Tathandlung: herstellen, verschaffen, verkaufen, überlassen, verbreiten oder zugänglich machen" (h.handling202c s202cH),
   b "stgb-202c-r" s202cR (t "Vorbereiten des Ausspähens und Abfangens von Daten" twoYears) (h.act202c s202cR),
   b "stgb-202d-d" s202dD "Nicht allgemein zugängliche Daten, die ein anderer durch eine rechtswidrige Tat erlangt hat" (h.data202d s202dD),
   b "stgb-202d-h" s202dH "Verschaffen, Überlassen, Verbreiten oder Zugänglichmachen der Daten" (h.handling202d s202dH),
   b "stgb-202d-a" s202dA "Bereicherungs- oder Schädigungsabsicht" (h.aim202d s202dA),
   b "stgb-202d-r" s202dR (t "Datenhehlerei" threeYears) (h.punish202d s202dR),
   b "stgb-202d-2" s202dA2 s!"Strafe darf nicht schwerer sein als die der Vortat: {h.cap202d.text}" (h.punish202d s202dA2),
   b "stgb-202d-3" s202dA3 "Nicht strafbar: ausschließlich Erfüllung rechtmäßiger dienstlicher oder beruflicher Pflichten" (h.exempt202d s202dA3),
   b "stgb-202d-3b" s202dA3b "Dazu gehören insbesondere die Handlungen nach Nr. 1 und 2" (.any [h.dutyN1 s202dA3b, h.dutyN2 s202dA3b]),
   b "stgb-202d-n1" s202dN1 "Handlungen von Amtsträgern zur Verwertung in einem Besteuerungs-, Straf- oder Ordnungswidrigkeitenverfahren" (h.dutyN1 s202dN1),
   b "stgb-202d-n2" s202dN2 "Berufliche Handlungen der in § 53 Abs. 1 Satz 1 Nr. 5 StPO genannten Personen" (h.dutyN2 s202dN2),
   b "stgb-204-z" s204Z (t "Verwertung fremder Geheimnisse" twoYears) (h.act204 s204Z),
   b "stgb-204-b" s204B "Betriebs- oder Geschäftsgeheimnis als Beispiel eines fremden Geheimnisses" (.all [h.business204 s204B, f "Fremdes Geheimnis" h.foreignSecret s204B]),
   b "stgb-204-v" s204V "Zur Geheimhaltung nach § 203 verpflichtet" (h.bound204 s204V),
   b "stgb-204-r" s204R (t "Verwertung fremder Geheimnisse" twoYears) (h.act204 s204R),
   b "stgb-204-2" s204A2 "Auch strafbar, wenn das Geheimnis nach dem Tod des Betroffenen verwertet wird (§ 203 Abs. 5)" (h.afterDeath204 s204A2),
   b "stgb-205-1a" s205A1a "Die Tat wird nur auf Antrag verfolgt" (h.applied1 s205A1a),
   b "stgb-205-1b" s205A1b "Verfolgung auf Antrag oder bei besonderem öffentlichem Interesse von Amts wegen" (h.applied2 s205A1b),
   b "stgb-205-2a" s205A2a "Das Antragsrecht geht auf die Angehörigen nach § 77 Abs. 2 über" (h.relatives205 s205A2a),
   b "stgb-205-2b" s205A2b "Das Antragsrecht geht auf die Erben über" (h.heirs205 s205A2b),
   b "stgb-205-2c" s205A2c "Die Sätze 1 und 2 gelten sinngemäß für Taten nach dem Tod des Betroffenen" (h.later205 s205A2c),
   b "stgb-205-2d" s205A2d "Das Antragsrecht steht den Angehörigen nach § 77 Abs. 2 zu" (h.images205 s205A2d),
   b "stgb-206-t1" s206T1 "Verletzung des Post- oder Fernmeldegeheimnisses durch Mitteilung geschützter Tatsachen" (h.abs1_206 s206T1),
   b "stgb-206-r1" s206R1 (t "Verletzung des Post- oder Fernmeldegeheimnisses" fiveYears) (h.abs1_206 s206R1),
   b "stgb-206-r2" s206R2 (t "Handlungen mit anvertrauten Sendungen" fiveYears) (h.abs2_206 s206R2),
   b "stgb-206-n1" s206N1 "Öffnen einer verschlossenen Sendung oder Kenntnisverschaffung unter Anwendung technischer Mittel" (.all [h.insider206 s206N1, h.unb s206N1, h.n1_206 s206N1]),
   b "stgb-206-n2" s206N2 "Unterdrücken einer anvertrauten Sendung" (.all [h.insider206 s206N2, h.unb s206N2, h.n2_206 s206N2]),
   b "stgb-206-n3" s206N3 "Gestatten oder Fördern solcher Handlungen" (.all [h.insider206 s206N3, h.unb s206N3, h.n3_206 s206N3]),
   b "stgb-206-3" s206A3 "Die Absätze 1 und 2 gelten auch für Aufsichtspersonen, Betraute und Anlagenhersteller" (h.abs3_206 s206A3),
   b "stgb-206-3n1" s206A3n1 "Person, die Aufgaben der Aufsicht über das Unternehmen wahrnimmt" (h.p1_206 s206A3n1),
   b "stgb-206-3n2" s206A3n2 "Person, die mit dem Erbringen der Dienste betraut ist" (h.p2_206 s206A3n2),
   b "stgb-206-3n3" s206A3n3 "Person, die mit Herstellung oder Arbeiten an einer Anlage betraut ist" (h.p3_206 s206A3n3),
   b "stgb-206-4" s206A4 "Mitteilung von Tatsachen aus einem Eingriff in das Post- oder Fernmeldegeheimnis durch einen Amtsträger" (h.abs4_206 s206A4),
   b "stgb-206-r4" s206R4 (t "Mitteilung durch einen außerhalb des Post- oder Telekommunikationsbereichs tätigen Amtsträger" twoYears) (h.abs4_206 s206R4),
   b "stgb-206-5a" s206A5a "Dem Postgeheimnis unterliegen" (h.post206 s206A5a),
   b "stgb-206-5b" s206A5b "Dem Fernmeldegeheimnis unterliegen" (h.tel206 s206A5b),
   b "stgb-206-5c" s206A5c "Das Fernmeldegeheimnis erstreckt sich auf erfolglose Verbindungsversuche" (f "Nähere Umstände erfolgloser Verbindungsversuche" h.failedTries s206A5c)]

namespace Examples

def base : Act := { actor := "Anna Meier" }
def photo : Act := { base with intent := .yes, inSpace := .yes, makesImage := .yes, authorised := .no, coreViolated := .yes, overriding := .no, imageNr23 := .no }
def helpless : Act := { photo with inSpace := .no, helplessShown := .yes }
def deceased : Act := { photo with inSpace := .no, coreViolated := .no, deceasedShown := .yes, imageNr23 := .yes }
def passOn : Act := { base with intent := .yes, madeByOffence := .yes, usedOrShared := .yes, overriding := .no, imageNr23 := .no }
def lawfulPass : Act := { base with intent := .yes, lawfulImage := .yes, knowing := .yes, shares := .yes, shareAuthorised := .no, coreViolated := .yes, overriding := .no, imageNr23 := .no }
def reputation : Act := { base with intent := .yes, damaging := .yes, shares := .yes, shareAuthorised := .no, personDeceased := .no, overriding := .no }
def nude : Act := { base with intent := .yes, nudeMinor := .yes, producesOffers := .yes, forPayment := .yes, obtainsForPay := .no, overriding := .no }
def intercept : Act := { base with intent := .yes, authorised := .no, notIntended := .yes, tech := .yes, obtained := .yes, nonpublic := .yes, emission := .no, heavier := .no }
def prepare : Act := { base with intent := .yes, prepares := .yes, credentials := .yes, programs := .no, handles202c := .yes }
def handling : Act := { base with intent := .yes, isData := .yes, notPublic := .yes, unlawfulOrigin := .yes, handles202d := .yes, enrichHarm := .yes, dutyOnly := .no, officialUse := .no, pressWork := .no }
def exploit : Act := { base with intent := .yes, authorised := .no, foreignSecret := .yes, obliged := .yes, exploits := .yes, businessSecret := .yes, afterDeath := .no }
def application : Act := { base with offence := .o202, complaint := .yes }
def disclosure : Act := { base with intent := .yes, authorised := .no, holder := .yes, communicates := .yes, telContent := .yes, learnedAsHolder := .yes }
def sealed : Act := { base with intent := .yes, authorised := .no, holder := .yes, opens := .yes }
def official : Act := { base with intent := .yes, authorised := .no, officialOutside := .yes, communicates := .yes, learnedByIntrusion := .yes }

theorem image_offences_need_authority_lack_core_violation_and_yield_to_overriding_interests :
    (photo.n1_201a s201aN1).established ∧
    (photo.abs1_201a s201aR1).established ∧
    (({ photo with inSpace := .no } : Act).n1_201a s201aN1).established == false ∧
    (({ photo with intent := .no } : Act).n1_201a s201aN1).established == false ∧
    (({ photo with authorised := .yes } : Act).n1_201a s201aN1).established == false ∧
    (({ photo with authorised := .unknown } : Act).n1_201a s201aN1).established == false ∧
    (({ photo with coreViolated := .no } : Act).n1_201a s201aN1).established == false ∧
    (helpless.n2_201a s201aN2).established ∧
    (({ helpless with overriding := .yes, imageNr23 := .yes } : Act).n2_201a s201aN2).established == false ∧
    (({ helpless with overriding := .yes, imageNr23 := .yes } : Act).privileged201a s201aA4).established ∧
    (({ helpless with overriding := .unknown } : Act).n2_201a s201aN2).established == false ∧
    (deceased.n3_201a s201aN3).established ∧
    (({ deceased with deceasedShown := .no } : Act).n3_201a s201aN3).established == false ∧
    (passOn.n4_201a s201aN4).established ∧
    (({ passOn with madeByOffence := .no } : Act).n4_201a s201aN4).established == false ∧
    (({ passOn with overriding := .yes, imageNr23 := .yes } : Act).n4_201a s201aN4).established == false ∧
    (({ passOn with overriding := .yes, imageNr23 := .no } : Act).n4_201a s201aN4).established ∧
    (lawfulPass.n5_201a s201aN5).established ∧
    (({ lawfulPass with knowing := .no } : Act).n5_201a s201aN5).established == false ∧
    (({ lawfulPass with coreViolated := .no, imageNr3 := .yes } : Act).n5_201a s201aN5).established ∧
    (({ lawfulPass with coreViolated := .no, imageNr3 := .no } : Act).n5_201a s201aN5).established == false ∧
    (reputation.abs2a_201a s201aA2a).established ∧
    (({ reputation with damaging := .no } : Act).abs2a_201a s201aA2a).established == false ∧
    (({ reputation with personDeceased := .yes } : Act).abs2d_201a s201aA2b).established ∧
    (({ reputation with personDeceased := .yes } : Act).abs2a_201a s201aA2a).established == false ∧
    (({ reputation with overriding := .yes } : Act).abs2a_201a s201aA2a).established == false ∧
    (nude.abs3n1_201a s201aA3n1).established ∧
    (({ nude with producesOffers := .no, obtainsForPay := .yes } : Act).abs3n2_201a s201aA3n2).established ∧
    (({ nude with nudeMinor := .no } : Act).abs3_201a s201aA3).established == false ∧
    (({ nude with forPayment := .no } : Act).abs3n1_201a s201aA3n1).established == false ∧
    (({ photo with usedByOffender := .yes } : Act).confiscate201a s201aA5).established ∧
    (({ photo with usedByOffender := .no } : Act).confiscate201a s201aA5).established == false := by
  decide +kernel

theorem interception_is_displaced_by_a_heavier_offence_and_preparation_needs_a_means_and_a_handling :
    (intercept.act202b s202bT).established ∧
    (intercept.punish202b s202bR).established ∧
    (intercept.displaced202b s202bS).established == false ∧
    (({ intercept with heavier := .yes } : Act).punish202b s202bR).established == false ∧
    (({ intercept with heavier := .yes } : Act).displaced202b s202bS).established ∧
    (({ intercept with heavier := .unknown } : Act).punish202b s202bR).established == false ∧
    (({ intercept with nonpublic := .no, emission := .yes } : Act).act202b s202bT).established ∧
    (({ intercept with nonpublic := .no } : Act).act202b s202bT).established == false ∧
    (({ intercept with notIntended := .no } : Act).act202b s202bT).established == false ∧
    (({ intercept with tech := .no } : Act).act202b s202bT).established == false ∧
    (({ intercept with authorised := .yes } : Act).act202b s202bT).established == false ∧
    (prepare.act202c s202cT).established ∧
    (({ prepare with credentials := .no, programs := .yes } : Act).act202c s202cT).established ∧
    (({ prepare with credentials := .no } : Act).act202c s202cT).established == false ∧
    (({ prepare with prepares := .no } : Act).act202c s202cT).established == false ∧
    (({ prepare with handles202c := .no } : Act).act202c s202cT).established == false ∧
    (({ prepare with intent := .no } : Act).act202c s202cT).established == false := by
  decide +kernel

theorem data_handling_needs_unlawful_origin_and_aim_and_yields_to_duties_and_the_prior_penalty :
    (handling.punish202d s202dR).established ∧
    (handling.data202d s202dD).established ∧
    (({ handling with unlawfulOrigin := .no } : Act).punish202d s202dR).established == false ∧
    (({ handling with notPublic := .no } : Act).punish202d s202dR).established == false ∧
    (({ handling with enrichHarm := .no } : Act).punish202d s202dR).established == false ∧
    (({ handling with handles202d := .no } : Act).punish202d s202dR).established == false ∧
    (({ handling with dutyOnly := .yes } : Act).exempt202d s202dA3).established ∧
    (({ handling with dutyOnly := .yes } : Act).punish202d s202dR).established == false ∧
    (({ handling with dutyOnly := .unknown } : Act).punish202d s202dR).established == false ∧
    (({ handling with officialUse := .yes, dutyOnly := .yes } : Act).dutyN1 s202dN1).established ∧
    (({ handling with officialUse := .no, dutyOnly := .yes } : Act).dutyN1 s202dN1).established == false ∧
    (({ handling with pressWork := .yes, dutyOnly := .yes } : Act).dutyN2 s202dN2).established ∧
    (handling.cap202d == threeYears) ∧
    (({ handling with priorMax := some 12 } : Act).cap202d == upTo 12) ∧
    (({ handling with priorMax := some 60 } : Act).cap202d == threeYears) := by
  decide +kernel

theorem exploitation_needs_obligation_and_the_complaint_follows_the_kind_of_offence :
    (exploit.act204 s204Z).established ∧
    (exploit.bound204 s204V).established ∧
    (({ exploit with obliged := .no } : Act).act204 s204Z).established == false ∧
    (({ exploit with foreignSecret := .no } : Act).act204 s204Z).established == false ∧
    (({ exploit with authorised := .yes } : Act).act204 s204Z).established == false ∧
    (({ exploit with exploits := .no } : Act).act204 s204Z).established == false ∧
    (({ exploit with afterDeath := .yes } : Act).afterDeath204 s204A2).established ∧
    (exploit.afterDeath204 s204A2).established == false ∧
    (application.applied1 s205A1a).established ∧
    (({ application with complaint := .no } : Act).applied1 s205A1a).established == false ∧
    (({ application with offence := .o202a } : Act).applied1 s205A1a).established == false ∧
    (({ application with offence := .o202a, complaint := .no, publicInterest := .yes } : Act).applied2 s205A1b).established ∧
    (({ application with offence := .o202a, complaint := .no, publicInterest := .no } : Act).applied2 s205A1b).established == false ∧
    (({ application with offence := .o202, complaint := .no, publicInterest := .yes } : Act).applied1 s205A1a).established == false ∧
    (({ application with injuredDied := .yes } : Act).relatives205 s205A2a).established ∧
    (({ application with offence := .o202a, injuredDied := .yes } : Act).relatives205 s205A2a).established == false ∧
    (({ application with offence := .o203, injuredDied := .yes, outsideSphere := .yes } : Act).heirs205 s205A2b).established ∧
    (({ application with offence := .o203, injuredDied := .yes, outsideSphere := .no } : Act).heirs205 s205A2b).established == false ∧
    (({ application with offence := .o204, afterDeath := .yes } : Act).later205 s205A2c).established ∧
    (({ application with offence := .o201aNr3 } : Act).images205 s205A2d).established ∧
    (({ application with offence := .o201a } : Act).images205 s205A2d).established == false := by
  decide +kernel

theorem secrecy_breach_needs_an_insider_a_protected_subject_and_the_extension_reaches_supervisors :
    (disclosure.abs1_206 s206T1).established ∧
    (({ disclosure with telContent := .no, postContent := .yes } : Act).abs1_206 s206T1).established ∧
    (({ disclosure with telContent := .no } : Act).abs1_206 s206T1).established == false ∧
    (({ disclosure with holder := .no } : Act).abs1_206 s206T1).established == false ∧
    (({ disclosure with authorised := .yes } : Act).abs1_206 s206T1).established == false ∧
    (({ disclosure with communicates := .no } : Act).abs1_206 s206T1).established == false ∧
    (({ disclosure with learnedAsHolder := .unknown } : Act).abs1_206 s206T1).established == false ∧
    (({ disclosure with holder := .no, supervises := .yes } : Act).abs3_206 s206A3).established ∧
    (({ disclosure with holder := .no } : Act).abs3_206 s206A3).established == false ∧
    (sealed.abs2_206 s206R2).established ∧
    (({ sealed with opens := .no, suppresses := .yes } : Act).abs2_206 s206R2).established ∧
    (({ sealed with opens := .no } : Act).abs2_206 s206R2).established == false ∧
    (({ sealed with holder := .no } : Act).abs2_206 s206R2).established == false ∧
    (official.abs4_206 s206A4).established ∧
    (({ official with officialOutside := .no } : Act).abs4_206 s206A4).established == false ∧
    (({ official with learnedByIntrusion := .no } : Act).abs4_206 s206A4).established == false ∧
    (({ base with postCirc := .yes } : Act).post206 s206A5a).established ∧
    (({ base with telCirc := .yes } : Act).tel206 s206A5b).established ∧
    (({ base with failedTries := .yes } : Act).secret206 s206T1).established ∧
    (base.secret206 s206T1).established == false := by
  decide +kernel

private def demo (id description : String) (h : Act) : PackageCase :=
  ⟨"stgb-" ++ id, description, h.findings, none, [],
    ["Vorsatz, Unbefugtheit, Schutzbereich, Tatmittel, Handlung, Absicht, Wahrnehmung berechtigter Interessen, Subsidiarität, Pflichtenlage, Täterkreis, Strafantrag und Todesfolge sind festgestellt."]⟩

def cases : List PackageCase := [
  demo "201a-photo" "Der Täter fotografiert gegen den Willen der Frau in ihrer Wohnung und verletzt ihren höchstpersönlichen Lebensbereich." photo,
  demo "201a-public-place" "Die Person befindet sich auf offener Straße." { photo with inSpace := .no },
  demo "201a-consent" "Die Person willigt in die Aufnahme ein." { photo with authorised := .yes },
  demo "201a-core-intact" "Der höchstpersönliche Lebensbereich wird nicht verletzt." { photo with coreViolated := .no },
  demo "201a-no-intent" "Der Täter handelt ohne Vorsatz." { photo with intent := .no },
  demo "201a-helpless" "Der Täter filmt eine hilflose Person und verletzt damit deren höchstpersönlichen Lebensbereich." helpless,
  demo "201a-helpless-press" "Die Aufnahme der Hilflosen dient der Berichterstattung über ein Zeitgeschehen." { helpless with overriding := .yes, imageNr23 := .yes },
  demo "201a-helpless-open" "Ob überwiegende berechtigte Interessen vorliegen, ist offen." { helpless with overriding := .unknown },
  demo "201a-deceased" "Der Täter stellt eine Verstorbene in grob anstößiger Weise zur Schau." deceased,
  demo "201a-deceased-art" "Die Aufnahme der Verstorbenen dient einem Kunstwerk." { deceased with overriding := .yes },
  demo "201a-pass-on" "Der Täter macht eine durch eine Tat hergestellte Aufnahme einem Dritten zugänglich." passOn,
  demo "201a-pass-on-lawful-origin" "Die Aufnahme ist nicht durch eine Tat hergestellt." { passOn with madeByOffence := .no },
  demo "201a-pass-on-research" "Die Weitergabe einer Aufnahme der Art Nr. 1 dient der Forschung." { passOn with overriding := .yes, imageNr23 := .no },
  demo "201a-pass-on-research-nr23" "Die Weitergabe einer Aufnahme der Art Nr. 2 oder 3 dient der Forschung." { passOn with overriding := .yes, imageNr23 := .yes },
  demo "201a-lawful-pass" "Der Täter gibt eine befugt hergestellte Aufnahme wissentlich unbefugt weiter und verletzt den höchstpersönlichen Lebensbereich." lawfulPass,
  demo "201a-lawful-pass-unknowing" "Der Täter weiß nicht, dass die Weitergabe unbefugt ist." { lawfulPass with knowing := .no },
  demo "201a-reputation" "Der Täter macht eine rufschädigende Aufnahme einem Dritten zugänglich." reputation,
  demo "201a-reputation-harmless" "Die Aufnahme schadet dem Ansehen nicht erheblich." { reputation with damaging := .no },
  demo "201a-reputation-deceased" "Die abgebildete Person ist verstorben." { reputation with personDeceased := .yes },
  demo "201a-nude" "Der Täter stellt Nacktaufnahmen einer Siebzehnjährigen her, um sie gegen Entgelt zu verschaffen." nude,
  demo "201a-nude-obtain" "Der Täter verschafft sich Nacktaufnahmen einer Minderjährigen gegen Entgelt." { nude with producesOffers := .no, obtainsForPay := .yes },
  demo "201a-nude-adult" "Die abgebildete Person ist volljährig." { nude with nudeMinor := .no },
  demo "201a-confiscate" "Der Täter hat sein Mobiltelefon für die Aufnahme verwendet." { photo with usedByOffender := .yes },
  demo "202b-intercept" "Der Täter fängt mit einem Analysegerät Daten aus einer nichtöffentlichen Übermittlung ab." intercept,
  demo "202b-emission" "Der Täter fängt die elektromagnetische Abstrahlung eines Rechners ab." { intercept with nonpublic := .no, emission := .yes },
  demo "202b-no-source" "Die Daten stammen weder aus einer nichtöffentlichen Übermittlung noch aus einer Abstrahlung." { intercept with nonpublic := .no },
  demo "202b-own-data" "Die Daten sind für den Täter bestimmt." { intercept with notIntended := .no },
  demo "202b-no-tech" "Der Täter hört ohne technische Mittel mit." { intercept with tech := .no },
  demo "202b-heavier" "Die Tat ist zugleich in einer anderen Vorschrift mit schwererer Strafe bedroht." { intercept with heavier := .yes },
  demo "202b-heavier-open" "Ob eine schwerere Vorschrift eingreift, ist offen." { intercept with heavier := .unknown },
  demo "202b-authorised" "Der Täter ist zum Abfangen befugt." { intercept with authorised := .yes },
  demo "202c-passwords" "Der Täter verkauft gestohlene Passwörter, um Ausspähen zu ermöglichen." prepare,
  demo "202c-programs" "Der Täter verbreitet ein Programm, dessen Zweck das Ausspähen von Daten ist." { prepare with credentials := .no, programs := .yes },
  demo "202c-no-means" "Der Täter handelt weder mit Passwörtern noch mit Programmen dieser Art." { prepare with credentials := .no },
  demo "202c-no-preparation" "Es wird keine Straftat nach § 202a oder § 202b vorbereitet." { prepare with prepares := .no },
  demo "202c-no-handling" "Der Täter hat die Mittel nur im Besitz und gibt sie nicht weiter." { prepare with handles202c := .no },
  demo "202d-handling" "Der Täter kauft gestohlene Kundendaten, um sie gewinnbringend weiterzugeben." handling,
  demo "202d-lawful-origin" "Die Daten sind nicht durch eine rechtswidrige Tat erlangt." { handling with unlawfulOrigin := .no },
  demo "202d-public" "Die Daten sind allgemein zugänglich." { handling with notPublic := .no },
  demo "202d-no-aim" "Der Täter handelt ohne Bereicherungs- oder Schädigungsabsicht." { handling with enrichHarm := .no },
  demo "202d-duty" "Der Täter handelt ausschließlich in Erfüllung dienstlicher Pflichten." { handling with dutyOnly := .yes },
  demo "202d-tax" "Ein Amtsträger führt die Daten ausschließlich einem Steuerverfahren zu." { handling with officialUse := .yes, dutyOnly := .yes },
  demo "202d-press" "Eine Journalistin wertet die Daten beruflich aus." { handling with pressWork := .yes, dutyOnly := .yes },
  demo "202d-duty-open" "Ob die Handlung ausschließlich dienstlichen Pflichten dient, ist offen." { handling with dutyOnly := .unknown },
  demo "202d-prior-lighter" "Die Vortat ist nur mit Freiheitsstrafe bis zu einem Jahr bedroht." { handling with priorMax := some 12 },
  demo "204-exploit" "Der Rechtsanwalt verwertet das Geschäftsgeheimnis eines Mandanten für eigene Zwecke." exploit,
  demo "204-not-bound" "Der Täter ist nicht zur Geheimhaltung nach § 203 verpflichtet." { exploit with obliged := .no },
  demo "204-own-secret" "Das Geheimnis ist kein fremdes." { exploit with foreignSecret := .no },
  demo "204-consent" "Der Betroffene willigt in die Verwertung ein." { exploit with authorised := .yes },
  demo "204-after-death" "Der Täter verwertet das Geheimnis nach dem Tod des Mandanten." { exploit with afterDeath := .yes },
  demo "205-letter" "Die Verletzte stellt Strafantrag wegen Verletzung des Briefgeheimnisses." application,
  demo "205-no-complaint" "Es liegt kein Strafantrag vor." { application with complaint := .no },
  demo "205-data" "Wegen Ausspähens von Daten wird kein Antrag gestellt, die Staatsanwaltschaft bejaht das besondere öffentliche Interesse." { application with offence := .o202a, complaint := .no, publicInterest := .yes },
  demo "205-data-no-interest" "Kein Antrag, und die Staatsanwaltschaft bejaht das öffentliche Interesse nicht." { application with offence := .o202a, complaint := .no, publicInterest := .no },
  demo "205-death" "Die Verletzte stirbt; die Angehörigen erben das Antragsrecht." { application with injuredDied := .yes },
  demo "205-death-data" "Der Verletzte des Ausspähens von Daten stirbt." { application with offence := .o202a, injuredDied := .yes },
  demo "205-heirs" "Das ausgespähte Geheimnis liegt außerhalb des persönlichen Lebensbereichs; die Erben beantragen." { application with offence := .o203, injuredDied := .yes, outsideSphere := .yes },
  demo "205-heirs-private" "Das Geheimnis gehört zum persönlichen Lebensbereich." { application with offence := .o203, injuredDied := .yes, outsideSphere := .no },
  demo "205-after-death" "Der Täter verwertet das Geheimnis erst nach dem Tod des Betroffenen." { application with offence := .o204, afterDeath := .yes },
  demo "205-images-deceased" "Der Verstorbene wird grob anstößig abgebildet; die Angehörigen sind antragsberechtigt." { application with offence := .o201aNr3 },
  demo "205-images-living" "Die abgebildete Person lebt." { application with offence := .o201a },
  demo "206-disclosure" "Der Telekommunikationsmitarbeiter teilt einem Dritten mit, wer wen angerufen hat." disclosure,
  demo "206-post" "Der Postbeschäftigte teilt den Inhalt einer Postsendung mit." { disclosure with telContent := .no, postContent := .yes },
  demo "206-no-secret" "Die mitgeteilten Tatsachen unterliegen nicht dem Fernmeldegeheimnis." { disclosure with telContent := .no },
  demo "206-outsider" "Der Täter ist weder Inhaber noch Beschäftigter noch eine Person nach Absatz 3." { disclosure with holder := .no },
  demo "206-supervisor" "Der Täter ist Mitarbeiter der Aufsichtsbehörde." { disclosure with holder := .no, supervises := .yes },
  demo "206-consent" "Der Betroffene willigt in die Mitteilung ein." { disclosure with authorised := .yes },
  demo "206-sealed" "Der Postbeschäftigte öffnet einen verschlossenen Brief." sealed,
  demo "206-suppress" "Der Postbeschäftigte unterdrückt eine Sendung." { sealed with opens := .no, suppresses := .yes },
  demo "206-no-act" "Der Beschäftigte öffnet, unterdrückt und fördert nichts." { sealed with opens := .no },
  demo "206-permit" "Der Beschäftigte gestattet einem anderen das Öffnen einer Sendung." { sealed with opens := .no, permits := .yes },
  demo "206-entrusted" "Der Täter ist vom Unternehmen mit dem Erbringen der Dienste betraut." { disclosure with holder := .no, entrusted := .yes },
  demo "206-plant" "Der Täter arbeitet an einer Anlage des Unternehmens." { disclosure with holder := .no, plantBuilder := .yes },
  demo "206-official" "Ein Amtsträger der Polizei gibt Tatsachen aus einer unbefugten Telekommunikationsüberwachung weiter." official,
  demo "206-official-no-intrusion" "Die Tatsachen stammen nicht aus einem Eingriff in das Fernmeldegeheimnis." { official with learnedByIntrusion := .no },
  demo "206-postal-circumstances" "Die Anschrift und der Zeitpunkt der Sendung bestimmter Personen sind betroffen." { base with postCirc := .yes },
  demo "206-failed-call" "Betroffen ist nur ein erfolgloser Verbindungsversuch." { base with failedTries := .yes },
  demo "206-telecom-circumstances" "Betroffen ist die Tatsache, dass jemand an einem Telekommunikationsvorgang beteiligt war." { base with telCirc := .yes }
]

end Examples

def package : Package := ⟨"private-sphere",
  "Bildaufnahmen im höchstpersönlichen Lebensbereich, Abfangen und Vorbereiten des Ausspähens von Daten, Datenhehlerei, Verwertung fremder Geheimnisse, Strafantrag und Verletzung des Post- und Fernmeldegeheimnisses nach §§ 201a, 202b bis 206 StGB",
  Examples.cases⟩

end GermanLegalLean.StGB.PrivateSphere
