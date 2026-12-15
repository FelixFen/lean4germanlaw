import GermanLegalLean.Statutes.StGB.Mitigation

namespace GermanLegalLean.StGB.SexualOffencesFour

open BGB (Branch Package PackageCase)
open Mitigation (Range)

abbrev s184a_1 := "stgb.184a.1.violent-or-animal-pornographic-content-distributed-or-prepared-up-to-three-years-or-fine"
abbrev s184a_1n1 := "stgb.184a.1.1.distributing-or-making-publicly-available"
abbrev s184a_1n2 := "stgb.184a.1.2.preparing-a-use-under-number-one"
abbrev s184a_2 := "stgb.184a.2.attempt-is-punishable-in-the-case-of-number-one"
abbrev s184b_1h := "stgb.184b.1.1.child-pornographic-content-six-months-to-ten-years"
abbrev s184b_1n1 := "stgb.184b.1.1.1.distributing-or-making-publicly-available"
abbrev s184b_1n1d := "stgb.184b.1.1.1.definition-of-child-pornographic-content"
abbrev s184b_1n1a := "stgb.184b.1.1.1.a.sexual-acts-of-on-or-before-a-person-under-fourteen"
abbrev s184b_1n1b := "stgb.184b.1.1.1.b.depiction-of-an-unclothed-child-in-a-sexually-suggestive-pose"
abbrev s184b_1n1c := "stgb.184b.1.1.1.c.sexually-suggestive-depiction-of-the-unclothed-genitals-or-buttocks-of-a-child"
abbrev s184b_1n2 := "stgb.184b.1.1.2.attempting-to-make-accessible-or-to-procure-possession"
abbrev s184b_1n3 := "stgb.184b.1.1.3.producing-content-showing-an-actual-event"
abbrev s184b_1n4 := "stgb.184b.1.1.4.preparing-a-use-unless-punishable-under-number-three"
abbrev s184b_1s2 := "stgb.184b.1.2.no-actual-or-realistic-event-three-months-to-five-years"
abbrev s184b_2 := "stgb.184b.2.1.commercial-or-gang-with-an-actual-or-realistic-event-not-under-two-years"
abbrev s184b_3 := "stgb.184b.3.1.retrieving-or-possessing-content-with-an-actual-or-realistic-event"
abbrev s184b_4 := "stgb.184b.4.1.attempt-in-the-cases-of-numbers-one-and-three"
abbrev s184b_5h := "stgb.184b.5.1.paragraph-one-number-two-and-paragraph-three-do-not-apply-to-lawful-fulfilment"
abbrev s184b_5n1 := "stgb.184b.5.1.1.state-tasks"
abbrev s184b_5n2 := "stgb.184b.5.1.2.tasks-under-agreements-with-a-competent-state-body"
abbrev s184b_5n3 := "stgb.184b.5.1.3.official-or-professional-duties"
abbrev s184b_6h := "stgb.184b.6.1.numbers-one-two-and-four-and-sentence-two-do-not-apply-to-official-investigative-acts"
abbrev s184b_6n1 := "stgb.184b.6.1.1.content-without-an-actual-event-and-not-made-from-an-image"
abbrev s184b_6n2 := "stgb.184b.6.1.2.clarification-otherwise-hopeless-or-substantially-harder"
abbrev s184b_7s1 := "stgb.184b.7.1.objects-of-the-offence-are-confiscated"
abbrev s184b_7s2 := "stgb.184b.7.2.section-74a-applies"
abbrev s184c_1h := "stgb.184c.1.1.youth-pornographic-content-up-to-three-years-or-fine"
abbrev s184c_1n1 := "stgb.184c.1.1.1.distributing-or-making-publicly-available"
abbrev s184c_1n1d := "stgb.184c.1.1.1.definition-of-youth-pornographic-content"
abbrev s184c_1n1a := "stgb.184c.1.1.1.a.sexual-acts-of-on-or-before-a-person-aged-fourteen-to-seventeen"
abbrev s184c_1n1b := "stgb.184c.1.1.1.b.depiction-of-an-unclothed-young-person-in-a-sexually-suggestive-pose"
abbrev s184c_1n1c := "stgb.184c.1.1.1.c.sexually-suggestive-depiction-of-the-unclothed-genitals-or-buttocks-of-a-young-person"
abbrev s184c_1n2 := "stgb.184c.1.1.2.attempting-to-make-accessible-or-to-procure-possession"
abbrev s184c_1n3 := "stgb.184c.1.1.3.producing-content-showing-an-actual-event"
abbrev s184c_1n4 := "stgb.184c.1.1.4.preparing-a-use-unless-punishable-under-number-three"
abbrev s184c_2 := "stgb.184c.2.1.commercial-or-gang-with-an-actual-or-realistic-event-three-months-to-five-years"
abbrev s184c_3 := "stgb.184c.3.1.retrieving-or-possessing-content-showing-an-actual-event"
abbrev s184c_4 := "stgb.184c.4.1.number-three-and-paragraph-three-do-not-apply-to-content-made-for-personal-use-with-consent"
abbrev s184c_5 := "stgb.184c.5.1.attempt-is-punishable-except-for-number-two-four-and-paragraph-three"
abbrev s184c_6 := "stgb.184c.6.1.section-184b-paragraphs-five-to-seven-apply-accordingly"
abbrev s184e_1s1 := "stgb.184e.1.1.organising-a-child-pornographic-performance-is-punished-under-section-184b"
abbrev s184e_1s2 := "stgb.184e.1.2.organising-a-youth-pornographic-performance-is-punished-under-section-184c"
abbrev s184e_2s1 := "stgb.184e.2.1.attending-a-child-pornographic-performance-is-punished-under-section-184b"
abbrev s184e_2s2 := "stgb.184e.2.2.attending-a-youth-pornographic-performance-is-punished-under-section-184c"
abbrev s184e_2s3 := "stgb.184e.2.3.section-184b-paragraph-five-numbers-one-and-three-apply-accordingly"
abbrev s184f := "stgb.184f.1.persistently-violating-a-prostitution-ban-up-to-six-months-or-fine"
abbrev s184g_h := "stgb.184g.1.pursuing-prostitution"
abbrev s184g_n1 := "stgb.184g.1.1.near-a-school-or-a-place-intended-for-persons-under-eighteen"
abbrev s184g_n2 := "stgb.184g.1.2.in-a-house-where-persons-under-eighteen-live"
abbrev s184g_t := "stgb.184g.1.endangering-morally-up-to-one-year-or-fine"
abbrev s184h_h := "stgb.184h.1.definitions-for-the-whole-act"
abbrev s184h_n1 := "stgb.184h.1.1.sexual-acts-only-those-of-some-significance"
abbrev s184h_n2 := "stgb.184h.1.2.sexual-acts-before-another-person-only-those-perceived-by-that-person"
abbrev s184i_1 := "stgb.184i.1.1.sexual-harassment-by-touching-up-to-two-years-or-fine"
abbrev s184i_2s1 := "stgb.184i.2.1.especially-serious-cases-three-months-to-five-years"
abbrev s184i_2s2 := "stgb.184i.2.2.rule-example-offence-committed-jointly-by-several"
abbrev s184i_3 := "stgb.184i.3.1.prosecution-only-on-request-or-public-interest"
abbrev s184j := "stgb.184j.1.promoting-an-offence-by-taking-part-in-a-group-up-to-two-years-or-fine"
abbrev s184k_1h := "stgb.184k.1.1.intimate-image-offences-up-to-two-years-or-fine"
abbrev s184k_1n1 := "stgb.184k.1.1.1.making-or-transmitting-an-image-of-protected-intimate-areas"
abbrev s184k_1n2 := "stgb.184k.1.1.2.using-or-making-accessible-an-image-made-by-an-offence-under-number-one"
abbrev s184k_1n3 := "stgb.184k.1.1.3.knowingly-making-an-authorised-image-accessible-without-authority"
abbrev s184k_2 := "stgb.184k.2.1.prosecution-only-on-request-or-public-interest"
abbrev s184k_3 := "stgb.184k.3.1.paragraph-one-does-not-apply-to-acts-serving-overriding-legitimate-interests"
abbrev s184k_4s1 := "stgb.184k.4.1.image-carriers-and-devices-may-be-confiscated"
abbrev s184k_4s2 := "stgb.184k.4.2.section-74a-applies"
abbrev s184l_1h := "stgb.184l.1.1.child-replicas-up-to-five-years-or-fine"
abbrev s184l_1n1 := "stgb.184l.1.1.1.producing-offering-or-advertising-a-replica"
abbrev s184l_1n2 := "stgb.184l.1.1.2.trading-in-or-bringing-a-replica-into-the-territory"
abbrev s184l_1n3 := "stgb.184l.1.1.3.disposing-of-a-replica-without-trading"
abbrev s184l_1s2 := "stgb.184l.1.2.sentence-one-does-not-apply-if-section-184b-threatens-a-heavier-penalty"
abbrev s184l_2s1 := "stgb.184l.2.1.acquiring-possessing-or-bringing-in-a-replica-up-to-three-years-or-fine"
abbrev s184l_2s2 := "stgb.184l.2.2.paragraph-one-sentence-two-applies-accordingly"
abbrev s184l_3 := "stgb.184l.3.1.attempt-is-punishable-in-the-cases-of-numbers-two-and-three"
abbrev s184l_4 := "stgb.184l.4.1.number-three-and-paragraph-two-do-not-apply-to-lawful-fulfilment-of-state-tasks-or-duties"
abbrev s184l_5s1 := "stgb.184l.5.1.objects-of-the-offence-are-confiscated"
abbrev s184l_5s2 := "stgb.184l.5.2.section-74a-applies"

structure Act where
  actor : String
  -- Gemeinsame Merkmale
  intent : Evidence := .unknown
  intentWillful : Evidence := .unknown
  knowing : Evidence := .unknown
  resolve : Evidence := .unknown
  immediate : Evidence := .unknown
  completed : Evidence := .unknown
  complaint : Evidence := .unknown
  publicInterest : Evidence := .unknown
  heavierElsewhere : Evidence := .unknown
  indicationRebutted : Evidence := .unknown
  -- Pornographische Inhalte (§§ 184a bis 184c, 184e)
  pornContent : Evidence := .unknown
  violentOrAnimal : Evidence := .unknown
  distributes : Evidence := .unknown
  offersAccess : Evidence := .unknown
  produces : Evidence := .unknown
  tradePrep : Evidence := .unknown
  prepPurpose : Evidence := .unknown
  retrieves : Evidence := .unknown
  possesses : Evidence := .unknown
  depictedAge : Option Nat := none
  depictsActs : Evidence := .unknown
  depictsPose : Evidence := .unknown
  depictsGenitals : Evidence := .unknown
  actualEvent : Evidence := .unknown
  realisticEvent : Evidence := .unknown
  commercial : Evidence := .unknown
  gang : Evidence := .unknown
  madeFromImage : Evidence := .unknown
  officialInvestigation : Evidence := .unknown
  investigationHopeless : Evidence := .unknown
  exclusiveDuty : Evidence := .unknown
  stateTasks : Evidence := .unknown
  agreedTasks : Evidence := .unknown
  dutyTasks : Evidence := .unknown
  personalUse : Evidence := .unknown
  consentDepicted : Evidence := .unknown
  objectConnected : Evidence := .unknown
  conf74a : Evidence := .unknown
  -- § 184e
  childShow : Evidence := .unknown
  youthShow : Evidence := .unknown
  organizes : Evidence := .unknown
  attends : Evidence := .unknown
  -- §§ 184f bis 184h
  prostitutionBan : Evidence := .unknown
  violatesBan : Evidence := .unknown
  persistent : Evidence := .unknown
  pursuesProstitution : Evidence := .unknown
  nearSchool : Evidence := .unknown
  minorsHouse : Evidence := .unknown
  morallyEndangers : Evidence := .unknown
  significant : Evidence := .unknown
  actBeforeOther : Evidence := .unknown
  perceivedByOther : Evidence := .unknown
  -- §§ 184i und 184j
  touches : Evidence := .unknown
  harasses : Evidence := .unknown
  especiallySevere : Evidence := .unknown
  jointly : Evidence := .unknown
  inGroup : Evidence := .unknown
  groupPressures : Evidence := .unknown
  promotesCrime : Evidence := .unknown
  participantCrime : Evidence := .unknown
  -- § 184k
  imageIntimate : Evidence := .unknown
  unauthorized : Evidence := .unknown
  makesImage : Evidence := .unknown
  areaProtected : Evidence := .unknown
  imageFromN1 : Evidence := .unknown
  usesImage : Evidence := .unknown
  authorizedImage : Evidence := .unknown
  sharesUnauth : Evidence := .unknown
  overridingInterest : Evidence := .unknown
  toolsUsed : Evidence := .unknown
  -- § 184l
  childReplica : Evidence := .unknown
  producesOffers : Evidence := .unknown
  tradesOrImports : Evidence := .unknown
  disposesNoTrade : Evidence := .unknown
  acquiresPossesses : Evidence := .unknown
  heavier184b : Evidence := .unknown
  deriving Repr

private def f (label : String) (e : Evidence) (src : String) : Guard := Guard.fact label e [src]

/-- Alter in Jahren unter der Grenze; ohne Angabe nie erfüllt. -/
def below (limit : Nat) (age : Option Nat) : Bool := match age with | some a => decide (a < limit) | none => false
/-- Alter in vollendeten Jahren mindestens an der Grenze; ohne Angabe nie erfüllt. -/
def atLeast (limit : Nat) (age : Option Nat) : Bool := match age with | some a => decide (limit ≤ a) | none => false

/-- Strafrahmen: bis zu sechs Monaten oder Geldstrafe bis zu 180 Tagessätzen (§ 184f). -/
def rangeUpTo6Months : Range := { minMonths := 1, maxMonths := 6, fineMaxRates := some 180 }
/-- Strafrahmen: bis zu einem Jahr oder Geldstrafe (§ 184g). -/
def rangeUpTo1Year : Range := { minMonths := 1, maxMonths := 12, fineMaxRates := some 360 }
/-- Strafrahmen: bis zu zwei Jahren oder Geldstrafe (§ 184c Abs. 3, §§ 184i, 184j, 184k). -/
def rangeUpTo2Years : Range := { minMonths := 1, maxMonths := 24, fineMaxRates := some 360 }
/-- Strafrahmen: bis zu drei Jahren oder Geldstrafe (§§ 184a, 184c Abs. 1, 184l Abs. 2). -/
def rangeUpTo3Years : Range := { minMonths := 1, maxMonths := 36, fineMaxRates := some 360 }
/-- Strafrahmen: bis zu fünf Jahren oder Geldstrafe (§ 184l Abs. 1). -/
def rangeUpTo5Years : Range := { minMonths := 1, maxMonths := 60, fineMaxRates := some 360 }
/-- Strafrahmen: drei Monate bis fünf Jahre (§ 184b Abs. 1 Satz 2 und Abs. 3, § 184c Abs. 2, § 184i Abs. 2). -/
def range3to60 : Range := { minMonths := 3, maxMonths := 60 }
/-- Strafrahmen: sechs Monate bis zehn Jahre (§ 184b Abs. 1 Satz 1). -/
def range6to120 : Range := { minMonths := 6, maxMonths := 120 }
/-- Strafrahmen: nicht unter zwei Jahren (§ 184b Abs. 2), Höchstmaß 15 Jahre nach § 38 Abs. 2. -/
def rangeFrom2y : Range := { minMonths := 24 }

/-! ## Gemeinsame Bausteine -/

def Act.intentF (h : Act) (s : String) : Guard := f "Der Täter handelt vorsätzlich" h.intent s
def Act.attempt (h : Act) (s : String) : Guard := .all [
  f "Der Täter fasst den Tatentschluss" h.resolve s,
  f "Der Täter setzt zur Tat unmittelbar an" h.immediate s,
  .neg (f "Die Tat ist vollendet" h.completed s)]
def Act.requestOrInterest (h : Act) (s : String) : Guard := .any [
  f "Ein Strafantrag liegt vor" h.complaint s,
  f "Die Strafverfolgungsbehörde hält wegen des besonderen öffentlichen Interesses ein Einschreiten von Amts wegen für geboten" h.publicInterest s]
def Act.notHeavier (h : Act) (s : String) : Guard :=
  .neg (f "Die Tat ist in anderen Vorschriften mit schwererer Strafe bedroht" h.heavierElsewhere s)
def Act.porn (h : Act) (s : String) : Guard :=
  f "Es liegt ein pornographischer Inhalt im Sinne des § 11 Abs. 3 vor" h.pornContent s
def Act.actual (h : Act) (s : String) : Guard := f "Der Inhalt gibt ein tatsächliches Geschehen wieder" h.actualEvent s
def Act.realEvent (h : Act) (s : String) : Guard := .any [h.actual s,
  f "Der Inhalt gibt ein wirklichkeitsnahes Geschehen wieder" h.realisticEvent s]
def Act.distributesF (h : Act) (s : String) : Guard :=
  f "Der Täter verbreitet den Inhalt oder macht ihn der Öffentlichkeit zugänglich" h.distributes s
def Act.offersF (h : Act) (s : String) : Guard :=
  f "Der Täter unternimmt es, einer anderen Person den Inhalt zugänglich zu machen oder den Besitz daran zu verschaffen" h.offersAccess s
def Act.producesF (h : Act) (s : String) : Guard := f "Der Täter stellt den Inhalt her" h.produces s
def Act.tradeF (h : Act) (s : String) : Guard := .all [
  f "Der Täter stellt den Inhalt her, bezieht, liefert, hält ihn vorrätig, bietet ihn an, bewirbt ihn oder unternimmt es, ihn ein- oder auszuführen" h.tradePrep s,
  f "Der Täter handelt, um den Inhalt zu verwenden oder einer anderen Person eine solche Verwendung zu ermöglichen" h.prepPurpose s]
def Act.obtainsF (h : Act) (s : String) : Guard := .any [
  f "Der Täter unternimmt es, den Inhalt abzurufen oder sich den Besitz daran zu verschaffen" h.retrieves s,
  f "Der Täter besitzt den Inhalt" h.possesses s]
def Act.gainful (h : Act) (s : String) : Guard := .any [
  f "Der Täter handelt gewerbsmäßig" h.commercial s,
  f "Der Täter handelt als Mitglied einer Bande, die sich zur fortgesetzten Begehung solcher Taten verbunden hat" h.gang s]
def Act.detA (h : Act) (s : String) : Guard :=
  f "Der Inhalt hat sexuelle Handlungen von, an oder vor der dargestellten Person zum Gegenstand" h.depictsActs s
def Act.detB (h : Act) (s : String) : Guard :=
  f "Der Inhalt gibt die ganz oder teilweise unbekleidete Person in aufreizend geschlechtsbetonter Körperhaltung wieder" h.depictsPose s
def Act.detC (h : Act) (s : String) : Guard :=
  f "Der Inhalt gibt sexuell aufreizend die unbekleideten Genitalien oder das unbekleidete Gesäß der Person wieder" h.depictsGenitals s
def Act.exclusively (h : Act) (s : String) : Guard :=
  f "Die Handlung dient ausschließlich der rechtmäßigen Erfüllung der genannten Aufgaben oder Pflichten" h.exclusiveDuty s

/-! ## § 184a -/

def Act.violent_184a (h : Act) (s : String) : Guard := .all [h.porn s,
  f "Der Inhalt hat Gewalttätigkeiten oder sexuelle Handlungen von Menschen mit Tieren zum Gegenstand" h.violentOrAnimal s]
def Act.a1n1_184a (h : Act) (s : String) : Guard := h.distributesF s
def Act.a1n2_184a (h : Act) (s : String) : Guard := h.tradeF s
def Act.a1_184a (h : Act) (s : String) : Guard := .all [h.intentF s, h.violent_184a s, .any [h.a1n1_184a s, h.a1n2_184a s]]
def Act.a2_184a (h : Act) (s : String) : Guard := .all [h.attempt s, h.violent_184a s, h.a1n1_184a s]

/-! ## § 184b -/

def Act.childAge (h : Act) : Guard :=
  .check "Die dargestellte Person ist unter vierzehn Jahre alt" (below 14 h.depictedAge)
def Act.cpA_184b (h : Act) (s : String) : Guard := .all [h.detA s, h.childAge]
def Act.cpB_184b (h : Act) (s : String) : Guard := .all [h.detB s, h.childAge]
def Act.cpC_184b (h : Act) (s : String) : Guard := .all [h.detC s, h.childAge]
def Act.cpDef_184b (h : Act) (s : String) : Guard := .all [h.porn s, .any [h.cpA_184b s, h.cpB_184b s, h.cpC_184b s]]
def Act.ex5n1_184b (h : Act) (s : String) : Guard := f "Die Handlung dient staatlichen Aufgaben" h.stateTasks s
def Act.ex5n2_184b (h : Act) (s : String) : Guard :=
  f "Die Handlung dient Aufgaben, die sich aus Vereinbarungen mit einer zuständigen staatlichen Stelle ergeben" h.agreedTasks s
def Act.ex5n3_184b (h : Act) (s : String) : Guard := f "Die Handlung dient dienstlichen oder beruflichen Pflichten" h.dutyTasks s
def Act.ex5_184b (h : Act) (s : String) : Guard := .all [h.exclusively s, .any [h.ex5n1_184b s, h.ex5n2_184b s, h.ex5n3_184b s]]
def Act.ex6n1_184b (h : Act) (s : String) : Guard := .all [
  .neg (h.actual s),
  .neg (f "Der Inhalt ist unter Verwendung einer Bildaufnahme eines Kindes oder Jugendlichen hergestellt worden" h.madeFromImage s)]
def Act.ex6n2_184b (h : Act) (s : String) : Guard :=
  f "Die Aufklärung des Sachverhalts wäre auf andere Weise aussichtslos oder wesentlich erschwert" h.investigationHopeless s
def Act.ex6_184b (h : Act) (s : String) : Guard := .all [
  f "Es liegt eine dienstliche Handlung im Rahmen eines strafrechtlichen Ermittlungsverfahrens vor" h.officialInvestigation s,
  h.ex6n1_184b s, h.ex6n2_184b s]
def Act.a1n1_184b (h : Act) (s : String) : Guard := .all [h.cpDef_184b s, h.distributesF s, .neg (h.ex6_184b s)]
def Act.a1n2_184b (h : Act) (s : String) : Guard := .all [h.cpDef_184b s, h.realEvent s, h.offersF s,
  .neg (h.ex5_184b s), .neg (h.ex6_184b s)]
def Act.a1n3_184b (h : Act) (s : String) : Guard := .all [h.cpDef_184b s, h.actual s, h.producesF s]
def Act.a1n4_184b (h : Act) (s : String) : Guard := .all [h.cpDef_184b s, h.tradeF s,
  .neg (h.a1n3_184b s), .neg (h.ex6_184b s)]
def Act.a1_184b (h : Act) (s : String) : Guard := .all [h.intentF s,
  .any [h.a1n1_184b s, h.a1n2_184b s, h.a1n3_184b s, h.a1n4_184b s]]
def Act.a1s2_184b (h : Act) (s : String) : Guard := .all [h.intentF s,
  .any [h.a1n1_184b s, h.a1n4_184b s], .neg (h.realEvent s)]
def Act.a2_184b (h : Act) (s : String) : Guard := .all [h.intentF s, h.gainful s,
  .any [h.a1n3_184b s, .all [.any [h.a1n1_184b s, h.a1n2_184b s, h.a1n4_184b s], h.realEvent s]]]
def Act.a3_184b (h : Act) (s : String) : Guard := .all [h.intentF s, h.cpDef_184b s, h.realEvent s, h.obtainsF s,
  .neg (h.ex5_184b s)]
def Act.a4_184b (h : Act) (s : String) : Guard := .all [h.attempt s, .any [h.a1n1_184b s, h.a1n3_184b s]]
def Act.conf1_184b (h : Act) (s : String) : Guard := .all [
  .any [.all [h.intentF s, h.a1n2_184b s], .all [h.intentF s, h.a1n3_184b s], h.a3_184b s],
  f "Der Gegenstand bezieht sich auf die Straftat" h.objectConnected s]
def Act.conf2_184b (h : Act) (s : String) : Guard := .all [h.conf1_184b s,
  f "Die Voraussetzungen des § 74a für die Einziehung auch gegenüber einem Dritten liegen vor" h.conf74a s]

/-! ## § 184c -/

def Act.youthAge (h : Act) : Guard := .all [
  .check "Die dargestellte Person ist mindestens vierzehn Jahre alt" (atLeast 14 h.depictedAge),
  .check "Die dargestellte Person ist noch nicht achtzehn Jahre alt" (below 18 h.depictedAge)]
def Act.ypA_184c (h : Act) (s : String) : Guard := .all [h.detA s, h.youthAge]
def Act.ypB_184c (h : Act) (s : String) : Guard := .all [h.detB s, h.youthAge]
def Act.ypC_184c (h : Act) (s : String) : Guard := .all [h.detC s, h.youthAge]
def Act.ypDef_184c (h : Act) (s : String) : Guard := .all [h.porn s, .any [h.ypA_184c s, h.ypB_184c s, h.ypC_184c s]]
def Act.ex4_184c (h : Act) (s : String) : Guard := .all [
  f "Der Täter hat den Inhalt ausschließlich zum persönlichen Gebrauch hergestellt" h.personalUse s,
  f "Die dargestellten Personen haben in die Herstellung eingewilligt" h.consentDepicted s]
def Act.a1n1_184c (h : Act) (s : String) : Guard := .all [h.ypDef_184c s, h.distributesF s, .neg (h.ex6_184b s)]
def Act.a1n2_184c (h : Act) (s : String) : Guard := .all [h.ypDef_184c s, h.realEvent s, h.offersF s,
  .neg (h.ex5_184b s), .neg (h.ex6_184b s)]
def Act.t3_184c (h : Act) (s : String) : Guard := .all [h.ypDef_184c s, h.actual s, h.producesF s]
def Act.a1n3_184c (h : Act) (s : String) : Guard := .all [h.t3_184c s, .neg (h.ex4_184c s)]
def Act.a1n4_184c (h : Act) (s : String) : Guard := .all [h.ypDef_184c s, h.tradeF s,
  .neg (h.t3_184c s), .neg (h.ex6_184b s)]
def Act.a1_184c (h : Act) (s : String) : Guard := .all [h.intentF s,
  .any [h.a1n1_184c s, h.a1n2_184c s, h.a1n3_184c s, h.a1n4_184c s]]
def Act.a2_184c (h : Act) (s : String) : Guard := .all [h.intentF s, h.gainful s,
  .any [h.a1n3_184c s, .all [.any [h.a1n1_184c s, h.a1n2_184c s, h.a1n4_184c s], h.realEvent s]]]
def Act.a3_184c (h : Act) (s : String) : Guard := .all [h.intentF s, h.ypDef_184c s, h.actual s, h.obtainsF s,
  .neg (h.ex4_184c s), .neg (h.ex5_184b s)]
def Act.a5_184c (h : Act) (s : String) : Guard := .all [h.attempt s, .any [h.a1n1_184c s, h.a1n3_184c s]]
def Act.conf_184c (h : Act) (s : String) : Guard := .all [
  .any [.all [h.intentF s, h.a1n2_184c s], .all [h.intentF s, h.a1n3_184c s], h.a3_184c s],
  f "Der Gegenstand bezieht sich auf die Straftat" h.objectConnected s]
def Act.a6_184c (h : Act) (s : String) : Guard := .any [h.ex5_184b s, h.ex6_184b s, h.conf_184c s]

/-! ## § 184e -/

def Act.ex513_184e (h : Act) (s : String) : Guard := .all [h.exclusively s, .any [h.ex5n1_184b s, h.ex5n3_184b s]]
def Act.a1s1_184e (h : Act) (s : String) : Guard := .all [h.intentF s,
  f "Es liegt eine kinderpornographische Darbietung vor" h.childShow s,
  f "Der Täter veranstaltet die Darbietung" h.organizes s]
def Act.a1s2_184e (h : Act) (s : String) : Guard := .all [h.intentF s,
  f "Es liegt eine jugendpornographische Darbietung vor" h.youthShow s,
  f "Der Täter veranstaltet die Darbietung" h.organizes s]
def Act.a2s1_184e (h : Act) (s : String) : Guard := .all [h.intentF s,
  f "Es liegt eine kinderpornographische Darbietung vor" h.childShow s,
  f "Der Täter besucht die Darbietung" h.attends s, .neg (h.ex513_184e s)]
def Act.a2s2_184e (h : Act) (s : String) : Guard := .all [h.intentF s,
  f "Es liegt eine jugendpornographische Darbietung vor" h.youthShow s,
  f "Der Täter besucht die Darbietung" h.attends s, .neg (h.ex513_184e s)]

/-! ## §§ 184f bis 184h -/

def Act.a_184f (h : Act) (s : String) : Guard := .all [h.intentF s,
  f "Es besteht ein durch Rechtsverordnung erlassenes Verbot, der Prostitution an bestimmten Orten oder zu bestimmten Tageszeiten nachzugehen" h.prostitutionBan s,
  f "Der Täter handelt dem Verbot zuwider" h.violatesBan s,
  f "Der Täter handelt beharrlich" h.persistent s]
def Act.n1_184g (h : Act) (s : String) : Guard :=
  f "Der Täter geht der Prostitution in der Nähe einer Schule oder einer anderen zum Besuch durch Personen unter achtzehn Jahren bestimmten Örtlichkeit nach" h.nearSchool s
def Act.n2_184g (h : Act) (s : String) : Guard :=
  f "Der Täter geht der Prostitution in einem Haus nach, in dem Personen unter achtzehn Jahren wohnen" h.minorsHouse s
def Act.h_184g (h : Act) (s : String) : Guard :=
  f "Der Täter geht der Prostitution nach" h.pursuesProstitution s
def Act.a_184g (h : Act) (s : String) : Guard := .all [h.intentF s, h.h_184g s, .any [h.n1_184g s, h.n2_184g s],
  f "Der Täter geht der Prostitution in einer Weise nach, die diese Personen sittlich gefährdet" h.morallyEndangers s]
def Act.n1_184h (h : Act) (s : String) : Guard :=
  f "Die Handlung ist im Hinblick auf das jeweils geschützte Rechtsgut von einiger Erheblichkeit" h.significant s
def Act.n2_184h (h : Act) (s : String) : Guard := .all [
  f "Die sexuelle Handlung wird vor einer anderen Person vorgenommen" h.actBeforeOther s,
  f "Die andere Person nimmt den Vorgang wahr" h.perceivedByOther s]
def Act.h_184h (h : Act) (s : String) : Guard := .any [h.n1_184h s, h.n2_184h s]

/-! ## §§ 184i und 184j -/

def Act.a1_184i (h : Act) (s : String) : Guard := .all [h.intentF s,
  f "Der Täter berührt eine andere Person in sexuell bestimmter Weise körperlich" h.touches s,
  f "Der Täter belästigt die Person dadurch" h.harasses s, h.notHeavier s]
def Act.a2s1_184i (h : Act) (s : String) : Guard := .all [h.a1_184i s,
  f "Es liegt ein besonders schwerer Fall vor" h.especiallySevere s]
def Act.a2s2_184i (h : Act) (s : String) : Guard := .all [h.a1_184i s,
  f "Die Tat wird von mehreren gemeinschaftlich begangen" h.jointly s,
  .neg (f "Die Indizwirkung des Regelbeispiels ist entkräftet" h.indicationRebutted s)]
def Act.a3_184i (h : Act) (s : String) : Guard := .all [h.a1_184i s, h.requestOrInterest s]
def Act.a_184j (h : Act) (s : String) : Guard := .all [h.intentF s,
  f "Der Täter beteiligt sich an einer Personengruppe" h.inGroup s,
  f "Die Gruppe bedrängt eine andere Person zur Begehung einer Straftat an ihr" h.groupPressures s,
  f "Der Täter fördert dadurch eine Straftat" h.promotesCrime s,
  f "Von einem Beteiligten der Gruppe wird eine Straftat nach § 177 oder § 184i begangen" h.participantCrime s,
  h.notHeavier s]

/-! ## § 184k -/

def Act.ex3_184k (h : Act) (s : String) : Guard :=
  f "Die Handlung erfolgt in Wahrnehmung überwiegender berechtigter Interessen, namentlich der Kunst, der Wissenschaft, der Forschung, der Lehre oder der Berichterstattung" h.overridingInterest s
def Act.a1n1_184k (h : Act) (s : String) : Guard := .all [
  f "Der Täter handelt absichtlich oder wissentlich" h.intentWillful s,
  f "Die Aufnahme zeigt die Genitalien, das Gesäß, die weibliche Brust oder die diese Körperteile bedeckende Unterwäsche einer anderen Person" h.imageIntimate s,
  f "Der Täter handelt unbefugt" h.unauthorized s,
  f "Der Täter stellt die Bildaufnahme her oder überträgt sie" h.makesImage s,
  f "Die Bereiche sind gegen Anblick geschützt" h.areaProtected s, .neg (h.ex3_184k s)]
def Act.a1n2_184k (h : Act) (s : String) : Guard := .all [
  f "Die Bildaufnahme ist durch eine Tat nach Nummer 1 hergestellt worden" h.imageFromN1 s,
  f "Der Täter gebraucht die Bildaufnahme oder macht sie einer dritten Person zugänglich" h.usesImage s, .neg (h.ex3_184k s)]
def Act.a1n3_184k (h : Act) (s : String) : Guard := .all [
  f "Es liegt eine befugt hergestellte Bildaufnahme der in Nummer 1 bezeichneten Art vor" h.authorizedImage s,
  f "Der Täter handelt wissentlich" h.knowing s,
  f "Der Täter macht die Bildaufnahme unbefugt einer dritten Person zugänglich" h.sharesUnauth s, .neg (h.ex3_184k s)]
def Act.a1_184k (h : Act) (s : String) : Guard := .all [h.intentF s, .any [h.a1n1_184k s, h.a1n2_184k s, h.a1n3_184k s]]
def Act.a2_184k (h : Act) (s : String) : Guard := .all [h.a1_184k s, h.requestOrInterest s]
def Act.a4s1_184k (h : Act) (s : String) : Guard := .all [h.a1_184k s,
  f "Der Täter oder Teilnehmer hat die Bildträger, Bildaufnahmegeräte oder anderen technischen Mittel verwendet" h.toolsUsed s]
def Act.a4s2_184k (h : Act) (s : String) : Guard := .all [h.a4s1_184k s,
  f "Die Voraussetzungen des § 74a für die Einziehung auch gegenüber einem Dritten liegen vor" h.conf74a s]

/-! ## § 184l -/

def Act.repl_184l (h : Act) (s : String) : Guard :=
  f "Es liegt eine körperliche Nachbildung eines Kindes oder eines Körperteiles eines Kindes vor, die nach ihrer Beschaffenheit zur Vornahme sexueller Handlungen bestimmt ist" h.childReplica s
def Act.heavier_184l (h : Act) (s : String) : Guard :=
  f "Die Tat ist nach § 184b mit schwererer Strafe bedroht" h.heavier184b s
def Act.ex4_184l (h : Act) (s : String) : Guard := .all [h.exclusively s, .any [h.ex5n1_184b s, h.ex5n3_184b s]]
def Act.a1n1_184l (h : Act) (s : String) : Guard := .all [h.repl_184l s,
  f "Der Täter stellt die Nachbildung her, bietet sie an oder bewirbt sie" h.producesOffers s]
def Act.a1n2_184l (h : Act) (s : String) : Guard := .all [h.repl_184l s,
  f "Der Täter treibt mit der Nachbildung Handel oder verbringt sie hierzu in oder durch den Geltungsbereich" h.tradesOrImports s]
def Act.a1n3_184l (h : Act) (s : String) : Guard := .all [h.repl_184l s,
  f "Der Täter veräußert die Nachbildung ohne Handel zu treiben, gibt sie ab oder bringt sie sonst in Verkehr" h.disposesNoTrade s,
  .neg (h.ex4_184l s)]
def Act.a1_184l (h : Act) (s : String) : Guard := .all [h.intentF s,
  .any [h.a1n1_184l s, h.a1n2_184l s, h.a1n3_184l s], .neg (h.heavier_184l s)]
def Act.a2_184l (h : Act) (s : String) : Guard := .all [h.intentF s, h.repl_184l s,
  f "Der Täter erwirbt oder besitzt die Nachbildung oder verbringt sie in oder durch den Geltungsbereich" h.acquiresPossesses s,
  .neg (h.heavier_184l s), .neg (h.ex4_184l s)]
def Act.a3_184l (h : Act) (s : String) : Guard := .all [h.attempt s, .any [h.a1n2_184l s, h.a1n3_184l s]]
def Act.conf_184l (h : Act) (s : String) : Guard := .all [.any [h.a1_184l s, h.a2_184l s],
  f "Der Gegenstand bezieht sich auf die Straftat" h.objectConnected s]
def Act.conf2_184l (h : Act) (s : String) : Guard := .all [h.conf_184l s,
  f "Die Voraussetzungen des § 74a für die Einziehung auch gegenüber einem Dritten liegen vor" h.conf74a s]

def Act.findings (h : Act) : List (Branch String) :=
  let b := fun (id src : String) (out : String) (g : Guard) => (⟨id, [src], h.actor, out, g, none⟩ : Branch String)
  [b "stgb-184a-1" s184a_1 (s!"Verbreitung gewalt- oder tierpornographischer Inhalte: {rangeUpTo3Years.text}") (h.a1_184a s184a_1),
   b "stgb-184a-1n1" s184a_1n1 ("Verbreiten oder der Öffentlichkeit Zugänglichmachen des Inhalts") (h.a1n1_184a s184a_1n1),
   b "stgb-184a-1n2" s184a_1n2 ("Herstellen, Beziehen, Liefern, Vorrätighalten, Anbieten, Bewerben oder Ein- und Ausführen, um den Inhalt nach Nummer 1 zu verwenden") (h.a1n2_184a s184a_1n2),
   b "stgb-184a-2" s184a_2 (s!"Der Versuch ist in den Fällen der Nummer 1 strafbar; Milderung nach § 23 Abs. 2, § 49 Abs. 1 möglich: {(Mitigation.mandatory rangeUpTo3Years).text}") (h.a2_184a s184a_2),
   b "stgb-184b-1h" s184b_1h (s!"Verbreitung, Erwerb und Besitz kinderpornographischer Inhalte: {range6to120.text}") (h.a1_184b s184b_1h),
   b "stgb-184b-1n1" s184b_1n1 ("Verbreiten oder der Öffentlichkeit Zugänglichmachen eines kinderpornographischen Inhalts") (h.a1n1_184b s184b_1n1),
   b "stgb-184b-1n1d" s184b_1n1d ("Begriff des kinderpornographischen Inhalts") (h.cpDef_184b s184b_1n1d),
   b "stgb-184b-1n1a" s184b_1n1a ("Sexuelle Handlungen von, an oder vor einer Person unter vierzehn Jahren") (h.cpA_184b s184b_1n1a),
   b "stgb-184b-1n1b" s184b_1n1b ("Wiedergabe eines unbekleideten Kindes in aufreizend geschlechtsbetonter Körperhaltung") (h.cpB_184b s184b_1n1b),
   b "stgb-184b-1n1c" s184b_1n1c ("Sexuell aufreizende Wiedergabe unbekleideter Körperteile eines Kindes") (h.cpC_184b s184b_1n1c),
   b "stgb-184b-1n2" s184b_1n2 ("Zugänglichmachen oder Besitzverschaffen eines Inhalts mit tatsächlichem oder wirklichkeitsnahem Geschehen, außer bei Ausnahmen der Absätze 5 und 6") (h.a1n2_184b s184b_1n2),
   b "stgb-184b-1n3" s184b_1n3 ("Herstellen eines Inhalts, der ein tatsächliches Geschehen wiedergibt") (h.a1n3_184b s184b_1n3),
   b "stgb-184b-1n4" s184b_1n4 ("Vorbereitende Handlungen, soweit die Tat nicht nach Nummer 3 mit Strafe bedroht ist") (h.a1n4_184b s184b_1n4),
   b "stgb-184b-1s2" s184b_1s2 (s!"Kein tatsächliches oder wirklichkeitsnahes Geschehen in den Fällen der Nummern 1 und 4: {range3to60.text}") (h.a1s2_184b s184b_1s2),
   b "stgb-184b-2" s184b_2 (s!"Gewerbsmäßige oder bandenmäßige Begehung: {rangeFrom2y.text}") (h.a2_184b s184b_2),
   b "stgb-184b-3" s184b_3 (s!"Abrufen, Besitzverschaffen oder Besitz kinderpornographischer Inhalte: {range3to60.text}") (h.a3_184b s184b_3),
   b "stgb-184b-4" s184b_4 (s!"Der Versuch ist strafbar; Milderung nach § 23 Abs. 2, § 49 Abs. 1 möglich: {(Mitigation.mandatory range6to120).text} (Absatz 1 Satz 1), {(Mitigation.mandatory range3to60).text} (Absatz 1 Satz 2)") (h.a4_184b s184b_4),
   b "stgb-184b-5h" s184b_5h ("Ausnahme für Handlungen, die ausschließlich der rechtmäßigen Erfüllung staatlicher Aufgaben, vereinbarter Aufgaben oder beruflicher Pflichten dienen") (h.ex5_184b s184b_5h),
   b "stgb-184b-5n1" s184b_5n1 ("Staatliche Aufgaben") (h.ex5n1_184b s184b_5n1),
   b "stgb-184b-5n2" s184b_5n2 ("Aufgaben aus Vereinbarungen mit einer zuständigen staatlichen Stelle") (h.ex5n2_184b s184b_5n2),
   b "stgb-184b-5n3" s184b_5n3 ("Dienstliche oder berufliche Pflichten") (h.ex5n3_184b s184b_5n3),
   b "stgb-184b-6h" s184b_6h ("Ausnahme für dienstliche Handlungen im Rahmen von strafrechtlichen Ermittlungsverfahren") (h.ex6_184b s184b_6h),
   b "stgb-184b-6n1" s184b_6n1 ("Inhalt ohne tatsächliches Geschehen und ohne Verwendung einer Bildaufnahme") (h.ex6n1_184b s184b_6n1),
   b "stgb-184b-6n2" s184b_6n2 ("Aufklärung auf andere Weise aussichtslos oder wesentlich erschwert") (h.ex6n2_184b s184b_6n2),
   b "stgb-184b-7s1" s184b_7s1 ("Die Gegenstände, auf die sich die Straftat bezieht, werden eingezogen") (h.conf1_184b s184b_7s1),
   b "stgb-184b-7s2" s184b_7s2 ("Die Einziehung ist unter den Voraussetzungen des § 74a auch gegenüber Dritten möglich") (h.conf2_184b s184b_7s2),
   b "stgb-184c-1h" s184c_1h (s!"Verbreitung, Erwerb und Besitz jugendpornographischer Inhalte: {rangeUpTo3Years.text}") (h.a1_184c s184c_1h),
   b "stgb-184c-1n1" s184c_1n1 ("Verbreiten oder der Öffentlichkeit Zugänglichmachen eines jugendpornographischen Inhalts") (h.a1n1_184c s184c_1n1),
   b "stgb-184c-1n1d" s184c_1n1d ("Begriff des jugendpornographischen Inhalts") (h.ypDef_184c s184c_1n1d),
   b "stgb-184c-1n1a" s184c_1n1a ("Sexuelle Handlungen von, an oder vor einer vierzehn, aber noch nicht achtzehn Jahre alten Person") (h.ypA_184c s184c_1n1a),
   b "stgb-184c-1n1b" s184c_1n1b ("Wiedergabe einer unbekleideten Person von vierzehn bis siebzehn Jahren in aufreizend geschlechtsbetonter Körperhaltung") (h.ypB_184c s184c_1n1b),
   b "stgb-184c-1n1c" s184c_1n1c ("Sexuell aufreizende Wiedergabe unbekleideter Körperteile einer Person von vierzehn bis siebzehn Jahren") (h.ypC_184c s184c_1n1c),
   b "stgb-184c-1n2" s184c_1n2 ("Zugänglichmachen oder Besitzverschaffen eines Inhalts mit tatsächlichem oder wirklichkeitsnahem Geschehen, außer bei Ausnahmen des § 184b Abs. 5 und 6") (h.a1n2_184c s184c_1n2),
   b "stgb-184c-1n3" s184c_1n3 ("Herstellen eines Inhalts, der ein tatsächliches Geschehen wiedergibt, außer zum persönlichen Gebrauch mit Einwilligung") (h.a1n3_184c s184c_1n3),
   b "stgb-184c-1n4" s184c_1n4 ("Vorbereitende Handlungen, soweit die Tat nicht nach Nummer 3 mit Strafe bedroht ist") (h.a1n4_184c s184c_1n4),
   b "stgb-184c-2" s184c_2 (s!"Gewerbsmäßige oder bandenmäßige Begehung: {range3to60.text}") (h.a2_184c s184c_2),
   b "stgb-184c-3" s184c_3 (s!"Abrufen, Besitzverschaffen oder Besitz jugendpornographischer Inhalte: {rangeUpTo2Years.text}") (h.a3_184c s184c_3),
   b "stgb-184c-4" s184c_4 ("Ausnahme für Inhalte, die ausschließlich zum persönlichen Gebrauch mit Einwilligung der dargestellten Personen hergestellt wurden") (h.ex4_184c s184c_4),
   b "stgb-184c-5" s184c_5 (s!"Der Versuch ist in den Fällen des Absatzes 1 Nummer 1 und 3 strafbar; Milderung nach § 23 Abs. 2, § 49 Abs. 1 möglich: {(Mitigation.mandatory rangeUpTo3Years).text}") (h.a5_184c s184c_5),
   b "stgb-184c-6" s184c_6 ("Die Ausnahmen und die Einziehung nach § 184b Abs. 5 bis 7 gelten entsprechend") (h.a6_184c s184c_6),
   b "stgb-184e-1s1" s184e_1s1 (s!"Veranstalten einer kinderpornographischen Darbietung, bestraft nach § 184b Abs. 1: {range6to120.text}") (h.a1s1_184e s184e_1s1),
   b "stgb-184e-1s2" s184e_1s2 (s!"Veranstalten einer jugendpornographischen Darbietung, bestraft nach § 184c Abs. 1: {rangeUpTo3Years.text}") (h.a1s2_184e s184e_1s2),
   b "stgb-184e-2s1" s184e_2s1 (s!"Besuchen einer kinderpornographischen Darbietung, bestraft nach § 184b Abs. 3: {range3to60.text}") (h.a2s1_184e s184e_2s1),
   b "stgb-184e-2s2" s184e_2s2 (s!"Besuchen einer jugendpornographischen Darbietung, bestraft nach § 184c Abs. 3: {rangeUpTo2Years.text}") (h.a2s2_184e s184e_2s2),
   b "stgb-184e-2s3" s184e_2s3 ("Ausnahme für staatliche Aufgaben und dienstliche oder berufliche Pflichten beim Besuch") (h.ex513_184e s184e_2s3),
   b "stgb-184f" s184f (s!"Ausübung der verbotenen Prostitution: {rangeUpTo6Months.text}") (h.a_184f s184f),
   b "stgb-184g-h" s184g_h ("Ausübung der Prostitution") (h.h_184g s184g_h),
   b "stgb-184g-n1" s184g_n1 ("In der Nähe einer Schule oder einer zum Besuch durch Minderjährige bestimmten Örtlichkeit") (h.n1_184g s184g_n1),
   b "stgb-184g-n2" s184g_n2 ("In einem Haus, in dem Minderjährige wohnen") (h.n2_184g s184g_n2),
   b "stgb-184g-t" s184g_t (s!"Jugendgefährdende Prostitution: {rangeUpTo1Year.text}") (h.a_184g s184g_t),
   b "stgb-184h-h" s184h_h ("Begriffsbestimmung nach § 184h erfüllt") (h.h_184h s184h_h),
   b "stgb-184h-n1" s184h_n1 ("Sexuelle Handlung von einiger Erheblichkeit") (h.n1_184h s184h_n1),
   b "stgb-184h-n2" s184h_n2 ("Sexuelle Handlung vor einer anderen Person, die den Vorgang wahrnimmt") (h.n2_184h s184h_n2),
   b "stgb-184i-1" s184i_1 (s!"Sexuelle Belästigung: {rangeUpTo2Years.text}") (h.a1_184i s184i_1),
   b "stgb-184i-2s1" s184i_2s1 (s!"Besonders schwerer Fall: {range3to60.text}") (h.a2s1_184i s184i_2s1),
   b "stgb-184i-2s2" s184i_2s2 (s!"Regelbeispiel gemeinschaftlicher Begehung, sofern die Indizwirkung nicht entkräftet ist: {range3to60.text}") (h.a2s2_184i s184i_2s2),
   b "stgb-184i-3" s184i_3 ("Verfolgbar nur auf Strafantrag oder bei besonderem öffentlichen Interesse") (h.a3_184i s184i_3),
   b "stgb-184j" s184j (s!"Straftaten aus Gruppen: {rangeUpTo2Years.text}") (h.a_184j s184j),
   b "stgb-184k-1h" s184k_1h (s!"Verletzung des Intimbereichs durch Bildaufnahmen: {rangeUpTo2Years.text}") (h.a1_184k s184k_1h),
   b "stgb-184k-1n1" s184k_1n1 ("Unbefugtes Herstellen oder Übertragen einer Bildaufnahme geschützter Intimbereiche") (h.a1n1_184k s184k_1n1),
   b "stgb-184k-1n2" s184k_1n2 ("Gebrauchen oder Zugänglichmachen einer nach Nummer 1 hergestellten Bildaufnahme") (h.a1n2_184k s184k_1n2),
   b "stgb-184k-1n3" s184k_1n3 ("Wissentlich unbefugtes Zugänglichmachen einer befugt hergestellten Bildaufnahme") (h.a1n3_184k s184k_1n3),
   b "stgb-184k-2" s184k_2 ("Verfolgbar nur auf Strafantrag oder bei besonderem öffentlichen Interesse") (h.a2_184k s184k_2),
   b "stgb-184k-3" s184k_3 ("Ausnahme für Handlungen in Wahrnehmung überwiegender berechtigter Interessen") (h.ex3_184k s184k_3),
   b "stgb-184k-4s1" s184k_4s1 ("Kann-Vorschrift: Bildträger, Bildaufnahmegeräte und andere technische Mittel können eingezogen werden") (h.a4s1_184k s184k_4s1),
   b "stgb-184k-4s2" s184k_4s2 ("Die Einziehung ist unter den Voraussetzungen des § 74a auch gegenüber Dritten möglich") (h.a4s2_184k s184k_4s2),
   b "stgb-184l-1h" s184l_1h (s!"Inverkehrbringen von Sexpuppen mit kindlichem Erscheinungsbild: {rangeUpTo5Years.text}") (h.a1_184l s184l_1h),
   b "stgb-184l-1n1" s184l_1n1 ("Herstellen, Anbieten oder Bewerben einer Nachbildung") (h.a1n1_184l s184l_1n1),
   b "stgb-184l-1n2" s184l_1n2 ("Handeltreiben oder Verbringen einer Nachbildung") (h.a1n2_184l s184l_1n2),
   b "stgb-184l-1n3" s184l_1n3 ("Veräußern, Abgeben oder Inverkehrbringen einer Nachbildung ohne Handeltreiben, außer bei der Ausnahme des Absatzes 4") (h.a1n3_184l s184l_1n3),
   b "stgb-184l-1s2" s184l_1s2 ("Subsidiarität gegenüber § 184b") (h.heavier_184l s184l_1s2),
   b "stgb-184l-2s1" s184l_2s1 (s!"Erwerb, Besitz oder Verbringen einer Nachbildung: {rangeUpTo3Years.text}") (h.a2_184l s184l_2s1),
   b "stgb-184l-2s2" s184l_2s2 ("Subsidiarität gegenüber § 184b") (h.heavier_184l s184l_2s2),
   b "stgb-184l-3" s184l_3 (s!"Der Versuch ist strafbar; Milderung nach § 23 Abs. 2, § 49 Abs. 1 möglich: {(Mitigation.mandatory rangeUpTo5Years).text}") (h.a3_184l s184l_3),
   b "stgb-184l-4" s184l_4 ("Ausnahme für die ausschließlich rechtmäßige Erfüllung staatlicher Aufgaben oder dienstlicher oder beruflicher Pflichten") (h.ex4_184l s184l_4),
   b "stgb-184l-5s1" s184l_5s1 ("Die Gegenstände, auf die sich die Straftat bezieht, werden eingezogen") (h.conf_184l s184l_5s1),
   b "stgb-184l-5s2" s184l_5s2 ("Die Einziehung ist unter den Voraussetzungen des § 74a auch gegenüber Dritten möglich") (h.conf2_184l s184l_5s2)]

namespace Examples

/-- Alle Tatsachen festgestellt, die dargestellte Person unter vierzehn Jahre alt, die Tat vollendet, keine Ausnahme einschlägig. -/
def full : Act := {
  actor := "Täter A", intent := .yes, intentWillful := .yes, knowing := .yes, resolve := .yes, immediate := .yes,
  completed := .yes, complaint := .yes, publicInterest := .yes, heavierElsewhere := .no, indicationRebutted := .no,
  pornContent := .yes, violentOrAnimal := .yes, distributes := .yes, offersAccess := .yes, produces := .yes, tradePrep := .yes,
  prepPurpose := .yes, retrieves := .yes, possesses := .yes, depictedAge := some 12, depictsActs := .yes, depictsPose := .yes,
  depictsGenitals := .yes, actualEvent := .yes, realisticEvent := .yes, commercial := .yes, gang := .yes, madeFromImage := .no,
  officialInvestigation := .no, investigationHopeless := .no, exclusiveDuty := .no, stateTasks := .no, agreedTasks := .no,
  dutyTasks := .no, personalUse := .no, consentDepicted := .no, objectConnected := .yes, conf74a := .yes, childShow := .yes,
  youthShow := .yes, organizes := .yes, attends := .yes, prostitutionBan := .yes, violatesBan := .yes, persistent := .yes,
  pursuesProstitution := .yes, nearSchool := .yes, minorsHouse := .yes, morallyEndangers := .yes, significant := .yes,
  actBeforeOther := .yes, perceivedByOther := .yes, touches := .yes, harasses := .yes, especiallySevere := .yes, jointly := .yes,
  inGroup := .yes, groupPressures := .yes, promotesCrime := .yes, participantCrime := .yes, imageIntimate := .yes,
  unauthorized := .yes, makesImage := .yes, areaProtected := .yes, imageFromN1 := .yes, usesImage := .yes, authorizedImage := .yes,
  sharesUnauth := .yes, overridingInterest := .no, toolsUsed := .yes, childReplica := .yes, producesOffers := .yes,
  tradesOrImports := .yes, disposesNoTrade := .yes, acquiresPossesses := .yes, heavier184b := .no }

/-- Wie `full`, die dargestellte Person ist sechzehn Jahre alt (jugendpornographischer Inhalt). -/
def youth : Act := { full with depictedAge := some 16 }

theorem violent_or_animal_content_needs_the_content_one_form_and_intent :
    (full.a1_184a s184a_1).established ∧
    (({ full with intent := .unknown } : Act).a1_184a s184a_1).established == false ∧
    (({ full with pornContent := .no } : Act).a1_184a s184a_1).established == false ∧
    (({ full with violentOrAnimal := .unknown } : Act).a1_184a s184a_1).established == false ∧
    (({ full with violentOrAnimal := .disputed } : Act).a1_184a s184a_1).established == false ∧
    (({ full with distributes := .no, tradePrep := .no } : Act).a1_184a s184a_1).established == false ∧
    (({ full with tradePrep := .no } : Act).a1_184a s184a_1).established ∧
    (({ full with distributes := .no } : Act).a1_184a s184a_1).established ∧
    (({ full with distributes := .no, prepPurpose := .no } : Act).a1_184a s184a_1).established == false ∧
    (full.violent_184a s184a_1).established ∧
    (({ full with violentOrAnimal := .no } : Act).violent_184a s184a_1).established == false ∧
    (full.a1n1_184a s184a_1n1).established ∧
    (({ full with distributes := .no } : Act).a1n1_184a s184a_1n1).established == false ∧
    (({ full with distributes := .unknown } : Act).a1n1_184a s184a_1n1).established == false ∧
    (full.a1n2_184a s184a_1n2).established ∧
    (({ full with prepPurpose := .no } : Act).a1n2_184a s184a_1n2).established == false ∧
    (({ full with tradePrep := .unknown } : Act).a1n2_184a s184a_1n2).established == false ∧
    (({ full with completed := .no } : Act).a2_184a s184a_2).established ∧
    (full.a2_184a s184a_2).established == false ∧
    (({ full with completed := .no, immediate := .no } : Act).a2_184a s184a_2).established == false ∧
    (({ full with completed := .no, resolve := .unknown } : Act).a2_184a s184a_2).established == false ∧
    (({ full with completed := .no, distributes := .no } : Act).a2_184a s184a_2).established == false ∧
    (({ full with completed := .no, violentOrAnimal := .no } : Act).a2_184a s184a_2).established == false := by
  decide +kernel

theorem child_pornography_needs_the_definition_and_one_form_of_distribution :
    (full.a1_184b s184b_1h).established ∧
    (({ full with intent := .unknown } : Act).a1_184b s184b_1h).established == false ∧
    (({ full with pornContent := .no } : Act).a1_184b s184b_1h).established == false ∧
    (({ full with depictedAge := some 14 } : Act).a1_184b s184b_1h).established == false ∧
    (({ full with depictedAge := none } : Act).a1_184b s184b_1h).established == false ∧
    (({ full with depictsActs := .no, depictsPose := .no, depictsGenitals := .no } : Act).a1_184b s184b_1h).established == false ∧
    (({ full with depictsActs := .no, depictsPose := .no } : Act).a1_184b s184b_1h).established ∧
    (({ full with distributes := .no, offersAccess := .no, produces := .no, tradePrep := .no } : Act).a1_184b s184b_1h).established == false ∧
    (full.a1n1_184b s184b_1n1).established ∧
    (({ full with distributes := .no } : Act).a1n1_184b s184b_1n1).established == false ∧
    (({ full with actualEvent := .no, realisticEvent := .no } : Act).a1n1_184b s184b_1n1).established ∧
    (({ full with actualEvent := .no, realisticEvent := .no, officialInvestigation := .yes, investigationHopeless := .yes } : Act).a1n1_184b s184b_1n1).established == false ∧
    (({ full with actualEvent := .no, officialInvestigation := .unknown, investigationHopeless := .yes } : Act).a1n1_184b s184b_1n1).established == false ∧
    (({ full with actualEvent := .no, officialInvestigation := .yes, investigationHopeless := .no } : Act).a1n1_184b s184b_1n1).established ∧
    (({ full with actualEvent := .no, officialInvestigation := .yes, investigationHopeless := .yes, madeFromImage := .yes } : Act).a1n1_184b s184b_1n1).established ∧
    (full.cpDef_184b s184b_1n1d).established ∧
    (({ full with pornContent := .unknown } : Act).cpDef_184b s184b_1n1d).established == false ∧
    (({ full with depictedAge := some 14 } : Act).cpDef_184b s184b_1n1d).established == false ∧
    (({ full with depictsActs := .no, depictsPose := .no, depictsGenitals := .no } : Act).cpDef_184b s184b_1n1d).established == false ∧
    (full.cpA_184b s184b_1n1a).established ∧
    (({ full with depictsActs := .no } : Act).cpA_184b s184b_1n1a).established == false ∧
    (({ full with depictedAge := some 15 } : Act).cpA_184b s184b_1n1a).established == false ∧
    (({ full with depictedAge := none } : Act).cpA_184b s184b_1n1a).established == false ∧
    (full.cpB_184b s184b_1n1b).established ∧
    (({ full with depictsPose := .no } : Act).cpB_184b s184b_1n1b).established == false ∧
    (full.cpC_184b s184b_1n1c).established ∧
    (({ full with depictsGenitals := .unknown } : Act).cpC_184b s184b_1n1c).established == false := by
  decide +kernel

theorem child_pornography_supply_production_and_the_reduced_range_need_their_elements :
    (full.a1n2_184b s184b_1n2).established ∧
    (({ full with offersAccess := .no } : Act).a1n2_184b s184b_1n2).established == false ∧
    (({ full with actualEvent := .no, realisticEvent := .no } : Act).a1n2_184b s184b_1n2).established == false ∧
    (({ full with actualEvent := .no } : Act).a1n2_184b s184b_1n2).established ∧
    (({ full with exclusiveDuty := .yes, stateTasks := .yes } : Act).a1n2_184b s184b_1n2).established == false ∧
    (({ full with exclusiveDuty := .yes, stateTasks := .unknown } : Act).a1n2_184b s184b_1n2).established == false ∧
    (({ full with exclusiveDuty := .yes } : Act).a1n2_184b s184b_1n2).established ∧
    (({ full with exclusiveDuty := .unknown } : Act).a1n2_184b s184b_1n2).established ∧
    (({ full with exclusiveDuty := .unknown, agreedTasks := .yes } : Act).a1n2_184b s184b_1n2).established == false ∧
    (({ full with officialInvestigation := .yes, actualEvent := .no, investigationHopeless := .yes } : Act).a1n2_184b s184b_1n2).established == false ∧
    (full.a1n3_184b s184b_1n3).established ∧
    (({ full with produces := .no } : Act).a1n3_184b s184b_1n3).established == false ∧
    (({ full with actualEvent := .no } : Act).a1n3_184b s184b_1n3).established == false ∧
    (({ full with officialInvestigation := .yes, investigationHopeless := .yes } : Act).a1n3_184b s184b_1n3).established ∧
    (({ full with exclusiveDuty := .yes, stateTasks := .yes } : Act).a1n3_184b s184b_1n3).established ∧
    (full.a1n4_184b s184b_1n4).established == false ∧
    (({ full with produces := .no } : Act).a1n4_184b s184b_1n4).established ∧
    (({ full with actualEvent := .no } : Act).a1n4_184b s184b_1n4).established ∧
    (({ full with produces := .no, tradePrep := .no } : Act).a1n4_184b s184b_1n4).established == false ∧
    (({ full with produces := .no, prepPurpose := .unknown } : Act).a1n4_184b s184b_1n4).established == false ∧
    (({ full with produces := .no, officialInvestigation := .yes, actualEvent := .no, investigationHopeless := .yes } : Act).a1n4_184b s184b_1n4).established == false ∧
    (({ full with produces := .unknown } : Act).a1n4_184b s184b_1n4).established == false ∧
    (full.a1s2_184b s184b_1s2).established == false ∧
    (({ full with actualEvent := .no, realisticEvent := .no } : Act).a1s2_184b s184b_1s2).established ∧
    (({ full with actualEvent := .no, realisticEvent := .unknown } : Act).a1s2_184b s184b_1s2).established == false ∧
    (({ full with actualEvent := .no, realisticEvent := .no, distributes := .no, tradePrep := .no } : Act).a1s2_184b s184b_1s2).established == false ∧
    (({ full with actualEvent := .no, realisticEvent := .no, distributes := .no } : Act).a1s2_184b s184b_1s2).established ∧
    (({ full with actualEvent := .no, realisticEvent := .no, intent := .unknown } : Act).a1s2_184b s184b_1s2).established == false ∧
    (({ full with actualEvent := .no, realisticEvent := .no, pornContent := .no } : Act).a1s2_184b s184b_1s2).established == false := by
  decide +kernel

theorem child_pornography_qualification_possession_and_attempt_need_their_elements :
    (full.a2_184b s184b_2).established ∧
    (({ full with commercial := .no, gang := .no } : Act).a2_184b s184b_2).established == false ∧
    (({ full with commercial := .no } : Act).a2_184b s184b_2).established ∧
    (({ full with commercial := .unknown, gang := .no } : Act).a2_184b s184b_2).established == false ∧
    (({ full with intent := .unknown } : Act).a2_184b s184b_2).established == false ∧
    (({ full with distributes := .no, offersAccess := .no, tradePrep := .no } : Act).a2_184b s184b_2).established ∧
    (({ full with produces := .no, actualEvent := .no, realisticEvent := .no } : Act).a2_184b s184b_2).established == false ∧
    (({ full with produces := .no, actualEvent := .no } : Act).a2_184b s184b_2).established ∧
    (({ full with depictedAge := some 14 } : Act).a2_184b s184b_2).established == false ∧
    (full.a3_184b s184b_3).established ∧
    (({ full with retrieves := .no, possesses := .no } : Act).a3_184b s184b_3).established == false ∧
    (({ full with retrieves := .no } : Act).a3_184b s184b_3).established ∧
    (({ full with actualEvent := .no, realisticEvent := .no } : Act).a3_184b s184b_3).established == false ∧
    (({ full with actualEvent := .no } : Act).a3_184b s184b_3).established ∧
    (({ full with exclusiveDuty := .yes, dutyTasks := .yes } : Act).a3_184b s184b_3).established == false ∧
    (({ full with pornContent := .no } : Act).a3_184b s184b_3).established == false ∧
    (({ full with intent := .unknown } : Act).a3_184b s184b_3).established == false ∧
    (({ full with completed := .no } : Act).a4_184b s184b_4).established ∧
    (full.a4_184b s184b_4).established == false ∧
    (({ full with completed := .no, immediate := .no } : Act).a4_184b s184b_4).established == false ∧
    (({ full with completed := .no, distributes := .no } : Act).a4_184b s184b_4).established ∧
    (({ full with completed := .no, distributes := .no, produces := .no } : Act).a4_184b s184b_4).established == false ∧
    (({ full with completed := .no, resolve := .unknown } : Act).a4_184b s184b_4).established == false := by
  decide +kernel

theorem child_pornography_exceptions_and_confiscation_need_their_conditions :
    (({ full with exclusiveDuty := .yes, stateTasks := .yes } : Act).ex5_184b s184b_5h).established ∧
    (full.ex5_184b s184b_5h).established == false ∧
    (({ full with exclusiveDuty := .no, stateTasks := .yes } : Act).ex5_184b s184b_5h).established == false ∧
    (({ full with exclusiveDuty := .yes, agreedTasks := .yes } : Act).ex5_184b s184b_5h).established ∧
    (({ full with exclusiveDuty := .yes, dutyTasks := .yes } : Act).ex5_184b s184b_5h).established ∧
    (({ full with exclusiveDuty := .yes } : Act).ex5_184b s184b_5h).established == false ∧
    (({ full with stateTasks := .yes } : Act).ex5n1_184b s184b_5n1).established ∧
    (full.ex5n1_184b s184b_5n1).established == false ∧
    (({ full with agreedTasks := .yes } : Act).ex5n2_184b s184b_5n2).established ∧
    (({ full with agreedTasks := .unknown } : Act).ex5n2_184b s184b_5n2).established == false ∧
    (({ full with dutyTasks := .yes } : Act).ex5n3_184b s184b_5n3).established ∧
    (full.ex5n3_184b s184b_5n3).established == false ∧
    (({ full with officialInvestigation := .yes, actualEvent := .no, investigationHopeless := .yes } : Act).ex6_184b s184b_6h).established ∧
    (full.ex6_184b s184b_6h).established == false ∧
    (({ full with officialInvestigation := .yes, actualEvent := .no, investigationHopeless := .no } : Act).ex6_184b s184b_6h).established == false ∧
    (({ full with officialInvestigation := .yes, actualEvent := .no, investigationHopeless := .yes, madeFromImage := .yes } : Act).ex6_184b s184b_6h).established == false ∧
    (({ full with officialInvestigation := .unknown, actualEvent := .no, investigationHopeless := .yes } : Act).ex6_184b s184b_6h).established == false ∧
    (({ full with actualEvent := .no } : Act).ex6n1_184b s184b_6n1).established ∧
    (full.ex6n1_184b s184b_6n1).established == false ∧
    (({ full with actualEvent := .no, madeFromImage := .yes } : Act).ex6n1_184b s184b_6n1).established == false ∧
    (({ full with actualEvent := .no, madeFromImage := .unknown } : Act).ex6n1_184b s184b_6n1).established == false ∧
    (({ full with investigationHopeless := .yes } : Act).ex6n2_184b s184b_6n2).established ∧
    (full.ex6n2_184b s184b_6n2).established == false ∧
    (full.conf1_184b s184b_7s1).established ∧
    (({ full with objectConnected := .no } : Act).conf1_184b s184b_7s1).established == false ∧
    (({ full with offersAccess := .no, produces := .no, retrieves := .no, possesses := .no } : Act).conf1_184b s184b_7s1).established == false ∧
    (({ full with offersAccess := .no, produces := .no } : Act).conf1_184b s184b_7s1).established ∧
    (({ full with intent := .unknown, retrieves := .no, possesses := .no } : Act).conf1_184b s184b_7s1).established == false ∧
    (full.conf2_184b s184b_7s2).established ∧
    (({ full with conf74a := .no } : Act).conf2_184b s184b_7s2).established == false ∧
    (({ full with objectConnected := .unknown } : Act).conf2_184b s184b_7s2).established == false := by
  decide +kernel

theorem youth_pornography_needs_the_definition_and_one_form_of_supply :
    (youth.a1_184c s184c_1h).established ∧
    (full.a1_184c s184c_1h).established == false ∧
    (({ youth with intent := .unknown } : Act).a1_184c s184c_1h).established == false ∧
    (({ youth with pornContent := .no } : Act).a1_184c s184c_1h).established == false ∧
    (({ youth with depictedAge := some 18 } : Act).a1_184c s184c_1h).established == false ∧
    (({ youth with depictedAge := some 13 } : Act).a1_184c s184c_1h).established == false ∧
    (({ youth with depictsActs := .no, depictsPose := .no, depictsGenitals := .no } : Act).a1_184c s184c_1h).established == false ∧
    (youth.a1n1_184c s184c_1n1).established ∧
    (({ youth with distributes := .no } : Act).a1n1_184c s184c_1n1).established == false ∧
    (({ youth with actualEvent := .no, officialInvestigation := .yes, investigationHopeless := .yes } : Act).a1n1_184c s184c_1n1).established == false ∧
    (youth.ypDef_184c s184c_1n1d).established ∧
    (full.ypDef_184c s184c_1n1d).established == false ∧
    (({ youth with pornContent := .unknown } : Act).ypDef_184c s184c_1n1d).established == false ∧
    (youth.ypA_184c s184c_1n1a).established ∧
    (({ youth with depictsActs := .no } : Act).ypA_184c s184c_1n1a).established == false ∧
    (({ youth with depictedAge := some 18 } : Act).ypA_184c s184c_1n1a).established == false ∧
    (({ youth with depictedAge := none } : Act).ypA_184c s184c_1n1a).established == false ∧
    (youth.ypB_184c s184c_1n1b).established ∧
    (({ youth with depictsPose := .no } : Act).ypB_184c s184c_1n1b).established == false ∧
    (youth.ypC_184c s184c_1n1c).established ∧
    (({ youth with depictsGenitals := .no } : Act).ypC_184c s184c_1n1c).established == false ∧
    (({ youth with depictedAge := some 14 } : Act).ypC_184c s184c_1n1c).established ∧
    (youth.a1n2_184c s184c_1n2).established ∧
    (({ youth with offersAccess := .no } : Act).a1n2_184c s184c_1n2).established == false ∧
    (({ youth with actualEvent := .no, realisticEvent := .no } : Act).a1n2_184c s184c_1n2).established == false ∧
    (({ youth with actualEvent := .no } : Act).a1n2_184c s184c_1n2).established ∧
    (({ youth with exclusiveDuty := .yes, stateTasks := .yes } : Act).a1n2_184c s184c_1n2).established == false ∧
    (youth.a1n3_184c s184c_1n3).established ∧
    (({ youth with produces := .no } : Act).a1n3_184c s184c_1n3).established == false ∧
    (({ youth with actualEvent := .no } : Act).a1n3_184c s184c_1n3).established == false ∧
    (({ youth with personalUse := .yes, consentDepicted := .yes } : Act).a1n3_184c s184c_1n3).established == false ∧
    (({ youth with personalUse := .yes, consentDepicted := .unknown } : Act).a1n3_184c s184c_1n3).established == false ∧
    (({ youth with personalUse := .yes, consentDepicted := .no } : Act).a1n3_184c s184c_1n3).established ∧
    (youth.a1n4_184c s184c_1n4).established == false ∧
    (({ youth with produces := .no } : Act).a1n4_184c s184c_1n4).established ∧
    (({ youth with actualEvent := .no } : Act).a1n4_184c s184c_1n4).established ∧
    (({ youth with produces := .no, prepPurpose := .no } : Act).a1n4_184c s184c_1n4).established == false ∧
    (({ youth with personalUse := .yes, consentDepicted := .yes } : Act).a1n4_184c s184c_1n4).established == false := by
  decide +kernel

theorem youth_pornography_qualification_possession_exceptions_and_attempt_need_their_elements :
    (youth.a2_184c s184c_2).established ∧
    (({ youth with commercial := .no, gang := .no } : Act).a2_184c s184c_2).established == false ∧
    (({ youth with gang := .no } : Act).a2_184c s184c_2).established ∧
    (({ youth with produces := .no, actualEvent := .no, realisticEvent := .no } : Act).a2_184c s184c_2).established == false ∧
    (({ youth with produces := .no, actualEvent := .no } : Act).a2_184c s184c_2).established ∧
    (full.a2_184c s184c_2).established == false ∧
    (youth.a3_184c s184c_3).established ∧
    (({ youth with actualEvent := .no } : Act).a3_184c s184c_3).established == false ∧
    (({ youth with retrieves := .no, possesses := .no } : Act).a3_184c s184c_3).established == false ∧
    (({ youth with retrieves := .no } : Act).a3_184c s184c_3).established ∧
    (({ youth with personalUse := .yes, consentDepicted := .yes } : Act).a3_184c s184c_3).established == false ∧
    (({ youth with exclusiveDuty := .yes, dutyTasks := .yes } : Act).a3_184c s184c_3).established == false ∧
    (({ youth with exclusiveDuty := .yes, agreedTasks := .yes } : Act).a3_184c s184c_3).established == false ∧
    (({ youth with personalUse := .yes, consentDepicted := .yes } : Act).ex4_184c s184c_4).established ∧
    (youth.ex4_184c s184c_4).established == false ∧
    (({ youth with personalUse := .yes } : Act).ex4_184c s184c_4).established == false ∧
    (({ youth with consentDepicted := .yes } : Act).ex4_184c s184c_4).established == false ∧
    (({ youth with personalUse := .yes, consentDepicted := .unknown } : Act).ex4_184c s184c_4).established == false ∧
    (({ youth with completed := .no } : Act).a5_184c s184c_5).established ∧
    (youth.a5_184c s184c_5).established == false ∧
    (({ youth with completed := .no, immediate := .no } : Act).a5_184c s184c_5).established == false ∧
    (({ youth with completed := .no, distributes := .no } : Act).a5_184c s184c_5).established ∧
    (({ youth with completed := .no, distributes := .no, produces := .no } : Act).a5_184c s184c_5).established == false ∧
    (youth.a6_184c s184c_6).established ∧
    (({ youth with objectConnected := .no } : Act).a6_184c s184c_6).established == false ∧
    (({ youth with objectConnected := .no, exclusiveDuty := .yes, stateTasks := .yes } : Act).a6_184c s184c_6).established ∧
    (({ youth with objectConnected := .no, officialInvestigation := .yes, actualEvent := .no, investigationHopeless := .yes } : Act).a6_184c s184c_6).established := by
  decide +kernel

theorem performances_need_the_show_the_act_and_no_exception :
    (full.a1s1_184e s184e_1s1).established ∧
    (({ full with organizes := .no } : Act).a1s1_184e s184e_1s1).established == false ∧
    (({ full with childShow := .no } : Act).a1s1_184e s184e_1s1).established == false ∧
    (({ full with childShow := .unknown } : Act).a1s1_184e s184e_1s1).established == false ∧
    (({ full with intent := .unknown } : Act).a1s1_184e s184e_1s1).established == false ∧
    (({ full with youthShow := .no } : Act).a1s1_184e s184e_1s1).established ∧
    (full.a1s2_184e s184e_1s2).established ∧
    (({ full with youthShow := .no } : Act).a1s2_184e s184e_1s2).established == false ∧
    (({ full with organizes := .unknown } : Act).a1s2_184e s184e_1s2).established == false ∧
    (({ full with childShow := .no } : Act).a1s2_184e s184e_1s2).established ∧
    (full.a2s1_184e s184e_2s1).established ∧
    (({ full with attends := .no } : Act).a2s1_184e s184e_2s1).established == false ∧
    (({ full with childShow := .no } : Act).a2s1_184e s184e_2s1).established == false ∧
    (({ full with exclusiveDuty := .yes, stateTasks := .yes } : Act).a2s1_184e s184e_2s1).established == false ∧
    (({ full with exclusiveDuty := .yes, dutyTasks := .yes } : Act).a2s1_184e s184e_2s1).established == false ∧
    (({ full with exclusiveDuty := .yes, agreedTasks := .yes } : Act).a2s1_184e s184e_2s1).established ∧
    (({ full with exclusiveDuty := .yes, stateTasks := .unknown } : Act).a2s1_184e s184e_2s1).established == false ∧
    (({ full with organizes := .no } : Act).a2s1_184e s184e_2s1).established ∧
    (full.a2s2_184e s184e_2s2).established ∧
    (({ full with attends := .no } : Act).a2s2_184e s184e_2s2).established == false ∧
    (({ full with youthShow := .no } : Act).a2s2_184e s184e_2s2).established == false ∧
    (({ full with exclusiveDuty := .yes, dutyTasks := .yes } : Act).a2s2_184e s184e_2s2).established == false ∧
    (({ full with exclusiveDuty := .yes, agreedTasks := .yes } : Act).a2s2_184e s184e_2s2).established ∧
    (({ full with exclusiveDuty := .yes, stateTasks := .yes } : Act).ex513_184e s184e_2s3).established ∧
    (({ full with exclusiveDuty := .yes, dutyTasks := .yes } : Act).ex513_184e s184e_2s3).established ∧
    (({ full with exclusiveDuty := .yes, agreedTasks := .yes } : Act).ex513_184e s184e_2s3).established == false ∧
    (full.ex513_184e s184e_2s3).established == false ∧
    (({ full with stateTasks := .yes } : Act).ex513_184e s184e_2s3).established == false := by
  decide +kernel

theorem prostitution_offences_and_definitions_need_their_elements :
    (full.a_184f s184f).established ∧
    (({ full with intent := .unknown } : Act).a_184f s184f).established == false ∧
    (({ full with prostitutionBan := .no } : Act).a_184f s184f).established == false ∧
    (({ full with violatesBan := .no } : Act).a_184f s184f).established == false ∧
    (({ full with persistent := .no } : Act).a_184f s184f).established == false ∧
    (({ full with persistent := .unknown } : Act).a_184f s184f).established == false ∧
    (full.h_184g s184g_h).established ∧
    (({ full with pursuesProstitution := .no } : Act).h_184g s184g_h).established == false ∧
    (full.n1_184g s184g_n1).established ∧
    (({ full with nearSchool := .no } : Act).n1_184g s184g_n1).established == false ∧
    (full.n2_184g s184g_n2).established ∧
    (({ full with minorsHouse := .no } : Act).n2_184g s184g_n2).established == false ∧
    (full.a_184g s184g_t).established ∧
    (({ full with morallyEndangers := .no } : Act).a_184g s184g_t).established == false ∧
    (({ full with morallyEndangers := .unknown } : Act).a_184g s184g_t).established == false ∧
    (({ full with nearSchool := .no, minorsHouse := .no } : Act).a_184g s184g_t).established == false ∧
    (({ full with nearSchool := .no } : Act).a_184g s184g_t).established ∧
    (({ full with minorsHouse := .no } : Act).a_184g s184g_t).established ∧
    (({ full with pursuesProstitution := .no } : Act).a_184g s184g_t).established == false ∧
    (({ full with intent := .unknown } : Act).a_184g s184g_t).established == false ∧
    (full.h_184h s184h_h).established ∧
    (({ full with significant := .no, perceivedByOther := .no } : Act).h_184h s184h_h).established == false ∧
    (({ full with significant := .no } : Act).h_184h s184h_h).established ∧
    (full.n1_184h s184h_n1).established ∧
    (({ full with significant := .no } : Act).n1_184h s184h_n1).established == false ∧
    (({ full with significant := .disputed } : Act).n1_184h s184h_n1).established == false ∧
    (full.n2_184h s184h_n2).established ∧
    (({ full with perceivedByOther := .no } : Act).n2_184h s184h_n2).established == false ∧
    (({ full with actBeforeOther := .no } : Act).n2_184h s184h_n2).established == false ∧
    (({ full with perceivedByOther := .unknown } : Act).n2_184h s184h_n2).established == false := by
  decide +kernel

theorem harassment_and_group_offences_need_touch_request_and_group_elements :
    (full.a1_184i s184i_1).established ∧
    (({ full with intent := .unknown } : Act).a1_184i s184i_1).established == false ∧
    (({ full with touches := .no } : Act).a1_184i s184i_1).established == false ∧
    (({ full with harasses := .no } : Act).a1_184i s184i_1).established == false ∧
    (({ full with heavierElsewhere := .yes } : Act).a1_184i s184i_1).established == false ∧
    (({ full with heavierElsewhere := .unknown } : Act).a1_184i s184i_1).established == false ∧
    (full.a2s1_184i s184i_2s1).established ∧
    (({ full with especiallySevere := .no } : Act).a2s1_184i s184i_2s1).established == false ∧
    (({ full with touches := .no } : Act).a2s1_184i s184i_2s1).established == false ∧
    (({ full with especiallySevere := .unknown } : Act).a2s1_184i s184i_2s1).established == false ∧
    (full.a2s2_184i s184i_2s2).established ∧
    (({ full with jointly := .no } : Act).a2s2_184i s184i_2s2).established == false ∧
    (({ full with indicationRebutted := .yes } : Act).a2s2_184i s184i_2s2).established == false ∧
    (({ full with indicationRebutted := .unknown } : Act).a2s2_184i s184i_2s2).established == false ∧
    (({ full with harasses := .no } : Act).a2s2_184i s184i_2s2).established == false ∧
    (full.a3_184i s184i_3).established ∧
    (({ full with complaint := .no } : Act).a3_184i s184i_3).established ∧
    (({ full with publicInterest := .no } : Act).a3_184i s184i_3).established ∧
    (({ full with complaint := .no, publicInterest := .no } : Act).a3_184i s184i_3).established == false ∧
    (({ full with complaint := .unknown, publicInterest := .unknown } : Act).a3_184i s184i_3).established == false ∧
    (({ full with touches := .no } : Act).a3_184i s184i_3).established == false ∧
    (full.a_184j s184j).established ∧
    (({ full with inGroup := .no } : Act).a_184j s184j).established == false ∧
    (({ full with groupPressures := .no } : Act).a_184j s184j).established == false ∧
    (({ full with promotesCrime := .no } : Act).a_184j s184j).established == false ∧
    (({ full with participantCrime := .no } : Act).a_184j s184j).established == false ∧
    (({ full with participantCrime := .unknown } : Act).a_184j s184j).established == false ∧
    (({ full with heavierElsewhere := .yes } : Act).a_184j s184j).established == false ∧
    (({ full with intent := .unknown } : Act).a_184j s184j).established == false := by
  decide +kernel

theorem intimate_images_need_the_image_the_act_and_no_overriding_interest :
    (full.a1_184k s184k_1h).established ∧
    (({ full with intent := .unknown } : Act).a1_184k s184k_1h).established == false ∧
    (({ full with imageIntimate := .no, authorizedImage := .no, imageFromN1 := .no } : Act).a1_184k s184k_1h).established == false ∧
    (({ full with makesImage := .no, usesImage := .no } : Act).a1_184k s184k_1h).established ∧
    (full.a1n1_184k s184k_1n1).established ∧
    (({ full with intentWillful := .unknown } : Act).a1n1_184k s184k_1n1).established == false ∧
    (({ full with imageIntimate := .no } : Act).a1n1_184k s184k_1n1).established == false ∧
    (({ full with unauthorized := .no } : Act).a1n1_184k s184k_1n1).established == false ∧
    (({ full with makesImage := .no } : Act).a1n1_184k s184k_1n1).established == false ∧
    (({ full with areaProtected := .no } : Act).a1n1_184k s184k_1n1).established == false ∧
    (({ full with overridingInterest := .yes } : Act).a1n1_184k s184k_1n1).established == false ∧
    (({ full with overridingInterest := .unknown } : Act).a1n1_184k s184k_1n1).established == false ∧
    (full.a1n2_184k s184k_1n2).established ∧
    (({ full with imageFromN1 := .no } : Act).a1n2_184k s184k_1n2).established == false ∧
    (({ full with usesImage := .no } : Act).a1n2_184k s184k_1n2).established == false ∧
    (({ full with overridingInterest := .yes } : Act).a1n2_184k s184k_1n2).established == false ∧
    (full.a1n3_184k s184k_1n3).established ∧
    (({ full with authorizedImage := .no } : Act).a1n3_184k s184k_1n3).established == false ∧
    (({ full with knowing := .unknown } : Act).a1n3_184k s184k_1n3).established == false ∧
    (({ full with sharesUnauth := .no } : Act).a1n3_184k s184k_1n3).established == false ∧
    (({ full with overridingInterest := .yes } : Act).a1n3_184k s184k_1n3).established == false ∧
    (full.a2_184k s184k_2).established ∧
    (({ full with complaint := .no } : Act).a2_184k s184k_2).established ∧
    (({ full with complaint := .no, publicInterest := .no } : Act).a2_184k s184k_2).established == false ∧
    (({ full with touches := .no, imageIntimate := .no, authorizedImage := .no, imageFromN1 := .no } : Act).a2_184k s184k_2).established == false ∧
    (({ full with overridingInterest := .yes } : Act).ex3_184k s184k_3).established ∧
    (full.ex3_184k s184k_3).established == false ∧
    (({ full with overridingInterest := .unknown } : Act).ex3_184k s184k_3).established == false ∧
    (full.a4s1_184k s184k_4s1).established ∧
    (({ full with toolsUsed := .no } : Act).a4s1_184k s184k_4s1).established == false ∧
    (({ full with overridingInterest := .yes } : Act).a4s1_184k s184k_4s1).established == false ∧
    (({ full with intent := .unknown } : Act).a4s1_184k s184k_4s1).established == false ∧
    (full.a4s2_184k s184k_4s2).established ∧
    (({ full with conf74a := .no } : Act).a4s2_184k s184k_4s2).established == false ∧
    (({ full with toolsUsed := .unknown } : Act).a4s2_184k s184k_4s2).established == false := by
  decide +kernel

theorem child_replicas_need_the_replica_one_form_and_no_exception :
    (full.a1_184l s184l_1h).established ∧
    (({ full with intent := .unknown } : Act).a1_184l s184l_1h).established == false ∧
    (({ full with childReplica := .no } : Act).a1_184l s184l_1h).established == false ∧
    (({ full with producesOffers := .no, tradesOrImports := .no, disposesNoTrade := .no } : Act).a1_184l s184l_1h).established == false ∧
    (({ full with producesOffers := .no, tradesOrImports := .no } : Act).a1_184l s184l_1h).established ∧
    (({ full with heavier184b := .yes } : Act).a1_184l s184l_1h).established == false ∧
    (({ full with heavier184b := .unknown } : Act).a1_184l s184l_1h).established == false ∧
    (full.a1n1_184l s184l_1n1).established ∧
    (({ full with producesOffers := .no } : Act).a1n1_184l s184l_1n1).established == false ∧
    (({ full with childReplica := .unknown } : Act).a1n1_184l s184l_1n1).established == false ∧
    (full.a1n2_184l s184l_1n2).established ∧
    (({ full with tradesOrImports := .no } : Act).a1n2_184l s184l_1n2).established == false ∧
    (full.a1n3_184l s184l_1n3).established ∧
    (({ full with disposesNoTrade := .no } : Act).a1n3_184l s184l_1n3).established == false ∧
    (({ full with exclusiveDuty := .yes, stateTasks := .yes } : Act).a1n3_184l s184l_1n3).established == false ∧
    (({ full with exclusiveDuty := .yes, dutyTasks := .unknown, stateTasks := .unknown } : Act).a1n3_184l s184l_1n3).established == false ∧
    (({ full with exclusiveDuty := .yes, agreedTasks := .yes } : Act).a1n3_184l s184l_1n3).established ∧
    (({ full with heavier184b := .yes } : Act).heavier_184l s184l_1s2).established ∧
    (full.heavier_184l s184l_1s2).established == false ∧
    (({ full with heavier184b := .unknown } : Act).heavier_184l s184l_1s2).established == false ∧
    (full.a2_184l s184l_2s1).established ∧
    (({ full with acquiresPossesses := .no } : Act).a2_184l s184l_2s1).established == false ∧
    (({ full with heavier184b := .yes } : Act).a2_184l s184l_2s1).established == false ∧
    (({ full with exclusiveDuty := .yes, dutyTasks := .yes } : Act).a2_184l s184l_2s1).established == false ∧
    (({ full with childReplica := .no } : Act).a2_184l s184l_2s1).established == false ∧
    (({ full with heavier184b := .yes } : Act).heavier_184l s184l_2s2).established ∧
    (({ full with completed := .no } : Act).a3_184l s184l_3).established ∧
    (full.a3_184l s184l_3).established == false ∧
    (({ full with completed := .no, immediate := .no } : Act).a3_184l s184l_3).established == false ∧
    (({ full with completed := .no, tradesOrImports := .no } : Act).a3_184l s184l_3).established ∧
    (({ full with completed := .no, tradesOrImports := .no, disposesNoTrade := .no } : Act).a3_184l s184l_3).established == false ∧
    (({ full with completed := .no, childReplica := .no } : Act).a3_184l s184l_3).established == false ∧
    (({ full with exclusiveDuty := .yes, stateTasks := .yes } : Act).ex4_184l s184l_4).established ∧
    (({ full with exclusiveDuty := .yes, dutyTasks := .yes } : Act).ex4_184l s184l_4).established ∧
    (({ full with exclusiveDuty := .yes, agreedTasks := .yes } : Act).ex4_184l s184l_4).established == false ∧
    (full.ex4_184l s184l_4).established == false ∧
    (full.conf_184l s184l_5s1).established ∧
    (({ full with objectConnected := .no } : Act).conf_184l s184l_5s1).established == false ∧
    (({ full with childReplica := .no } : Act).conf_184l s184l_5s1).established == false ∧
    (full.conf2_184l s184l_5s2).established ∧
    (({ full with conf74a := .no } : Act).conf2_184l s184l_5s2).established == false := by
  decide +kernel

private def demo (id description : String) (h : Act) : PackageCase :=
  ⟨"stgb-" ++ id, description, h.findings, none, [],
    ["Vorsatz, Alter der dargestellten Person, Inhalt, Begehungsform, Ausnahmen, Anträge und Folgen sind festgestellt; Tatbestandsmerkmale werden nur aus den festgestellten Tatsachen geprüft."]⟩
def cases : List PackageCase := [
  demo "184a-all-facts" "Alle Merkmale der Vorschriften sind festgestellt." full,
  demo "184a-no-violent-content" "Der Inhalt hat weder Gewalttätigkeiten noch Tiere zum Gegenstand." ({ full with violentOrAnimal := .no } : Act),
  demo "184a-unknown-content" "Ob der Inhalt Gewalttätigkeiten zum Gegenstand hat, ist nicht festgestellt." ({ full with violentOrAnimal := .unknown } : Act),
  demo "184a-prepared-only" "Der Täter bereitet die Verbreitung vor, ohne selbst zu verbreiten." ({ full with distributes := .no } : Act),
  demo "184a-distributed-only" "Der Täter verbreitet den Inhalt, ohne eine Vorbereitung zu treffen." ({ full with tradePrep := .no } : Act),
  demo "184a-no-form" "Weder Verbreiten noch Vorbereiten liegen vor." ({ full with distributes := .no, tradePrep := .no } : Act),
  demo "184a-attempt" "Der Täter setzt zum Verbreiten unmittelbar an; die Tat wird nicht vollendet." ({ full with completed := .no } : Act),
  demo "184a-attempt-preparation-only" "Der Täter setzt an, doch es liegt nur eine Vorbereitungshandlung vor." ({ full with completed := .no, distributes := .no } : Act),
  demo "184b-no-real-event" "Der Inhalt gibt weder ein tatsächliches noch ein wirklichkeitsnahes Geschehen wieder." ({ full with actualEvent := .no, realisticEvent := .no } : Act),
  demo "184b-realistic-event-only" "Der Inhalt gibt ein wirklichkeitsnahes, aber kein tatsächliches Geschehen wieder." ({ full with actualEvent := .no } : Act),
  demo "184b-preparation-only" "Der Täter bereitet die Verwendung vor, ohne selbst herzustellen." ({ full with produces := .no } : Act),
  demo "184b-no-real-event-preparation-only" "Der Täter bereitet die Verwendung vor; der Inhalt gibt kein tatsächliches oder wirklichkeitsnahes Geschehen wieder." ({ full with actualEvent := .no, realisticEvent := .no, distributes := .no } : Act),
  demo "184b-age-fourteen" "Die dargestellte Person ist vierzehn Jahre alt." ({ full with depictedAge := some 14 } : Act),
  demo "184b-age-unknown" "Das Alter der dargestellten Person ist nicht festgestellt." ({ full with depictedAge := none } : Act),
  demo "184b-not-pornographic" "Der Inhalt ist nicht pornographisch." ({ full with pornContent := .no } : Act),
  demo "184b-gang" "Der Täter handelt als Mitglied einer Bande, nicht gewerbsmäßig." ({ full with commercial := .no } : Act),
  demo "184b-single-act" "Der Täter handelt weder gewerbsmäßig noch als Mitglied einer Bande." ({ full with commercial := .no, gang := .no } : Act),
  demo "184b-possession-only" "Der Täter besitzt den Inhalt; Verbreiten, Zugänglichmachen und Herstellen liegen nicht vor." ({ full with distributes := .no, offersAccess := .no, produces := .no, tradePrep := .no } : Act),
  demo "184b-possession-official-duty" "Der Besitz dient ausschließlich dienstlichen Pflichten." ({ full with distributes := .no, offersAccess := .no, produces := .no, tradePrep := .no, exclusiveDuty := .yes, dutyTasks := .yes } : Act),
  demo "184b-state-tasks" "Das Zugänglichmachen dient ausschließlich staatlichen Aufgaben." ({ full with exclusiveDuty := .yes, stateTasks := .yes } : Act),
  demo "184b-agreed-tasks" "Die Handlung dient ausschließlich Aufgaben aus einer Vereinbarung mit einer staatlichen Stelle." ({ full with exclusiveDuty := .yes, agreedTasks := .yes } : Act),
  demo "184b-duty-unclear" "Ob die Handlung ausschließlich staatlichen Aufgaben dient, ist offen." ({ full with exclusiveDuty := .yes, stateTasks := .unknown } : Act),
  demo "184b-investigation" "Eine dienstliche Ermittlungshandlung betrifft einen Inhalt ohne tatsächliches Geschehen." ({ full with officialInvestigation := .yes, actualEvent := .no, investigationHopeless := .yes } : Act),
  demo "184b-investigation-from-image" "Der Inhalt ist unter Verwendung einer Bildaufnahme hergestellt worden." ({ full with officialInvestigation := .yes, actualEvent := .no, madeFromImage := .yes, investigationHopeless := .yes } : Act),
  demo "184b-investigation-not-hopeless" "Die Aufklärung wäre auf andere Weise möglich." ({ full with officialInvestigation := .yes, actualEvent := .no, investigationHopeless := .no } : Act),
  demo "184b-attempt" "Der Täter setzt unmittelbar an; die Tat wird nicht vollendet." ({ full with completed := .no } : Act),
  demo "184b-attempt-preparation-only" "Der Täter setzt an; es liegen nur Zugänglichmachen und Vorbereitung vor." ({ full with completed := .no, distributes := .no, produces := .no } : Act),
  demo "184b-confiscation-no-third-party" "Die Voraussetzungen des § 74a liegen nicht vor." ({ full with conf74a := .no } : Act),
  demo "184b-object-unconnected" "Der Gegenstand bezieht sich nicht auf die Tat." ({ full with objectConnected := .no } : Act),
  demo "184c-all-facts" "Die dargestellte Person ist sechzehn Jahre alt; alle Merkmale sind festgestellt." youth,
  demo "184c-age-eighteen" "Die dargestellte Person ist achtzehn Jahre alt." ({ youth with depictedAge := some 18 } : Act),
  demo "184c-age-thirteen" "Die dargestellte Person ist dreizehn Jahre alt." ({ youth with depictedAge := some 13 } : Act),
  demo "184c-no-real-event" "Der Inhalt gibt weder ein tatsächliches noch ein wirklichkeitsnahes Geschehen wieder." ({ youth with actualEvent := .no, realisticEvent := .no } : Act),
  demo "184c-realistic-event-only" "Der Inhalt gibt ein wirklichkeitsnahes, aber kein tatsächliches Geschehen wieder." ({ youth with actualEvent := .no } : Act),
  demo "184c-preparation-only" "Der Täter bereitet die Verwendung vor, ohne selbst herzustellen." ({ youth with produces := .no } : Act),
  demo "184c-gang" "Der Täter handelt als Mitglied einer Bande, nicht gewerbsmäßig." ({ youth with commercial := .no } : Act),
  demo "184c-single-act" "Der Täter handelt weder gewerbsmäßig noch als Mitglied einer Bande." ({ youth with commercial := .no, gang := .no } : Act),
  demo "184c-personal-use" "Der Inhalt ist ausschließlich zum persönlichen Gebrauch mit Einwilligung der dargestellten Personen hergestellt." ({ youth with personalUse := .yes, consentDepicted := .yes } : Act),
  demo "184c-personal-use-no-consent" "Der Inhalt ist zum persönlichen Gebrauch hergestellt, eine Einwilligung liegt nicht vor." ({ youth with personalUse := .yes, consentDepicted := .no } : Act),
  demo "184c-possession-only" "Der Täter besitzt den Inhalt; Verbreiten, Zugänglichmachen und Herstellen liegen nicht vor." ({ youth with distributes := .no, offersAccess := .no, produces := .no, tradePrep := .no } : Act),
  demo "184c-possession-realistic-event-only" "Der Besitzer hat einen Inhalt, der nur ein wirklichkeitsnahes Geschehen wiedergibt." ({ youth with distributes := .no, offersAccess := .no, produces := .no, tradePrep := .no, actualEvent := .no } : Act),
  demo "184c-possession-agreed-tasks" "Der Besitz dient Aufgaben aus einer Vereinbarung mit einer staatlichen Stelle." ({ youth with distributes := .no, offersAccess := .no, produces := .no, tradePrep := .no, exclusiveDuty := .yes, agreedTasks := .yes } : Act),
  demo "184c-possession-official-duty" "Der Besitz dient ausschließlich dienstlichen Pflichten." ({ youth with exclusiveDuty := .yes, dutyTasks := .yes } : Act),
  demo "184c-state-tasks" "Die Handlung dient ausschließlich staatlichen Aufgaben." ({ youth with objectConnected := .no, exclusiveDuty := .yes, stateTasks := .yes } : Act),
  demo "184c-investigation" "Eine dienstliche Ermittlungshandlung betrifft einen Inhalt ohne tatsächliches Geschehen." ({ youth with objectConnected := .no, officialInvestigation := .yes, actualEvent := .no, investigationHopeless := .yes } : Act),
  demo "184c-attempt" "Der Täter setzt unmittelbar an; die Tat wird nicht vollendet." ({ youth with completed := .no } : Act),
  demo "184c-attempt-preparation-only" "Der Täter setzt an; es liegt nur ein Zugänglichmachen vor." ({ youth with completed := .no, distributes := .no, produces := .no } : Act),
  demo "184c-object-unconnected" "Der Gegenstand bezieht sich nicht auf die Tat." ({ youth with objectConnected := .no } : Act),
  demo "184e-organiser" "Die Person veranstaltet eine pornographische Darbietung." full,
  demo "184e-visitor-duty" "Der Besuch dient ausschließlich dienstlichen Pflichten." ({ full with exclusiveDuty := .yes, dutyTasks := .yes } : Act),
  demo "184e-visitor-state-tasks" "Der Besuch dient ausschließlich staatlichen Aufgaben." ({ full with exclusiveDuty := .yes, stateTasks := .yes } : Act),
  demo "184e-visitor-agreed-tasks" "Der Besuch dient Aufgaben aus einer Vereinbarung; die entsprechende Anwendung betrifft nur Nummer 1 und 3." ({ full with exclusiveDuty := .yes, agreedTasks := .yes } : Act),
  demo "184e-no-child-show" "Es liegt keine kinderpornographische Darbietung vor." ({ full with childShow := .no } : Act),
  demo "184e-no-youth-show" "Es liegt keine jugendpornographische Darbietung vor." ({ full with youthShow := .no } : Act),
  demo "184e-neither-organises-nor-attends" "Die Person veranstaltet die Darbietung nicht und besucht sie nicht." ({ full with organizes := .no, attends := .no } : Act),
  demo "184e-attends-only" "Die Person besucht die Darbietung, ohne sie zu veranstalten." ({ full with organizes := .no } : Act),
  demo "184f-ban-violated" "Ein Verbot der Prostitution an bestimmten Orten besteht und wird beharrlich missachtet." full,
  demo "184f-not-persistent" "Das Verbot wird nicht beharrlich missachtet." ({ full with persistent := .no } : Act),
  demo "184f-no-ban" "Ein Verbot durch Rechtsverordnung besteht nicht." ({ full with prostitutionBan := .no } : Act),
  demo "184f-no-violation" "Die Person handelt dem Verbot nicht zuwider." ({ full with violatesBan := .no } : Act),
  demo "184g-near-school" "Die Prostitution wird in einer Weise ausgeübt, die Minderjährige sittlich gefährdet." full,
  demo "184g-house-only" "Die Prostitution wird nur in einem Haus mit minderjährigen Bewohnern ausgeübt." ({ full with nearSchool := .no } : Act),
  demo "184g-school-only" "Die Prostitution wird nur in der Nähe einer Schule ausgeübt." ({ full with minorsHouse := .no } : Act),
  demo "184g-no-endangerment" "Eine sittliche Gefährdung liegt nicht vor." ({ full with morallyEndangers := .no } : Act),
  demo "184g-no-place" "Weder die Nähe einer Schule noch ein Haus mit Minderjährigen liegen vor." ({ full with nearSchool := .no, minorsHouse := .no } : Act),
  demo "184g-no-prostitution" "Die Person geht der Prostitution nicht nach." ({ full with pursuesProstitution := .no } : Act),
  demo "184h-significant-act" "Die sexuelle Handlung ist von einiger Erheblichkeit und wird vor einer anderen Person wahrgenommen." full,
  demo "184h-insignificant" "Die Handlung ist nicht von einiger Erheblichkeit." ({ full with significant := .no } : Act),
  demo "184h-not-perceived" "Die andere Person nimmt den Vorgang nicht wahr." ({ full with perceivedByOther := .no } : Act),
  demo "184h-no-other-person" "Die Handlung wird nicht vor einer anderen Person vorgenommen." ({ full with actBeforeOther := .no } : Act),
  demo "184i-touch" "Eine Person wird in sexuell bestimmter Weise berührt und dadurch belästigt." full,
  demo "184i-no-touch" "Eine körperliche Berührung liegt nicht vor." ({ full with touches := .no } : Act),
  demo "184i-not-harassed" "Die Berührung belästigt die Person nicht." ({ full with harasses := .no } : Act),
  demo "184i-heavier-elsewhere" "Die Tat ist in einer anderen Vorschrift des Abschnitts mit schwererer Strafe bedroht." ({ full with heavierElsewhere := .yes } : Act),
  demo "184i-not-serious" "Das Gericht nimmt keinen besonders schweren Fall an." ({ full with especiallySevere := .no } : Act),
  demo "184i-single-actor" "Die Tat wird nicht gemeinschaftlich begangen." ({ full with jointly := .no } : Act),
  demo "184i-rule-rebutted" "Das Regelbeispiel liegt vor, die Indizwirkung ist aber entkräftet." ({ full with indicationRebutted := .yes } : Act),
  demo "184i-no-request" "Weder Strafantrag noch besonderes öffentliches Interesse liegen vor." ({ full with complaint := .no, publicInterest := .no } : Act),
  demo "184i-public-interest" "Es liegt kein Strafantrag vor, aber ein besonderes öffentliches Interesse." ({ full with complaint := .no } : Act),
  demo "184j-group" "Eine Person fördert eine Straftat durch Beteiligung an einer bedrängenden Personengruppe." full,
  demo "184j-no-group" "Die Person beteiligt sich nicht an der Gruppe." ({ full with inGroup := .no } : Act),
  demo "184j-no-pressing" "Die Gruppe bedrängt niemanden." ({ full with groupPressures := .no } : Act),
  demo "184j-no-participant-offence" "Von keinem Beteiligten wird eine Straftat nach § 177 oder § 184i begangen." ({ full with participantCrime := .no } : Act),
  demo "184j-heavier-elsewhere" "Die Tat ist in anderen Vorschriften mit schwererer Strafe bedroht." ({ full with heavierElsewhere := .yes } : Act),
  demo "184j-no-promotion" "Die Person fördert keine Straftat." ({ full with promotesCrime := .no } : Act),
  demo "184k-image" "Eine Bildaufnahme geschützter Intimbereiche wird unbefugt hergestellt." full,
  demo "184k-open-area" "Die Bereiche sind nicht gegen Anblick geschützt." ({ full with areaProtected := .no, imageFromN1 := .no, authorizedImage := .no } : Act),
  demo "184k-use-of-image" "Eine unbefugt hergestellte Aufnahme wird zugänglich gemacht; selbst hergestellt hat der Täter sie nicht." ({ full with makesImage := .no, authorizedImage := .no } : Act),
  demo "184k-authorised-image-shared" "Eine befugt hergestellte Aufnahme wird wissentlich unbefugt weitergegeben." ({ full with unauthorized := .no, makesImage := .no, imageFromN1 := .no, usesImage := .no } : Act),
  demo "184k-overriding-interest" "Die Handlung erfolgt in Wahrnehmung überwiegender berechtigter Interessen." ({ full with overridingInterest := .yes } : Act),
  demo "184k-interest-unclear" "Ob überwiegende berechtigte Interessen vorliegen, ist offen." ({ full with overridingInterest := .unknown } : Act),
  demo "184k-no-request" "Weder Strafantrag noch besonderes öffentliches Interesse liegen vor." ({ full with complaint := .no, publicInterest := .no } : Act),
  demo "184k-no-tools" "Es wurden keine Bildträger oder Geräte verwendet." ({ full with toolsUsed := .no } : Act),
  demo "184k-no-third-party-confiscation" "Die Voraussetzungen des § 74a liegen nicht vor." ({ full with conf74a := .no } : Act),
  demo "184k-not-wilful" "Absicht oder Wissentlichkeit sind nicht festgestellt." ({ full with intentWillful := .unknown, knowing := .unknown } : Act),
  demo "184l-replica-offered" "Eine Nachbildung wird angeboten, gehandelt und abgegeben." full,
  demo "184l-no-replica" "Es liegt keine Nachbildung im Sinne der Vorschrift vor." ({ full with childReplica := .no } : Act),
  demo "184l-acquisition-only" "Der Täter erwirbt die Nachbildung und besitzt sie." ({ full with producesOffers := .no, tradesOrImports := .no, disposesNoTrade := .no } : Act),
  demo "184l-heavier-184b" "Die Tat ist nach § 184b mit schwererer Strafe bedroht." ({ full with heavier184b := .yes } : Act),
  demo "184l-official-duty" "Die Handlung dient ausschließlich dienstlichen Pflichten." ({ full with exclusiveDuty := .yes, dutyTasks := .yes } : Act),
  demo "184l-agreed-tasks" "Die Handlung dient Aufgaben aus einer Vereinbarung mit einer staatlichen Stelle." ({ full with exclusiveDuty := .yes, agreedTasks := .yes } : Act),
  demo "184l-attempt" "Der Täter setzt unmittelbar an; die Tat wird nicht vollendet." ({ full with completed := .no } : Act),
  demo "184l-attempt-offer-only" "Der Täter setzt an; es liegt nur ein Anbieten vor." ({ full with completed := .no, tradesOrImports := .no, disposesNoTrade := .no } : Act),
  demo "184l-object-unconnected" "Der Gegenstand bezieht sich nicht auf die Tat." ({ full with objectConnected := .no } : Act),
  demo "184l-no-third-party-confiscation" "Die Voraussetzungen des § 74a liegen nicht vor." ({ full with conf74a := .no } : Act)
]

end Examples

def package : Package := ⟨"sexual-offences-four",
  "Pornographische Inhalte, Darbietungen, verbotene und jugendgefährdende Prostitution, sexuelle Belästigung, Straftaten aus Gruppen, Intimbereichsaufnahmen und Nachbildungen nach §§ 184a bis 184l StGB",
  Examples.cases⟩

end GermanLegalLean.StGB.SexualOffencesFour
