import GermanLegalLean.Statutes.StGB.Mitigation

namespace GermanLegalLean.StGB.Abduction

open BGB (Branch Package PackageCase)
open Mitigation (Range)

abbrev s234Source := "stgb.234.1.1.abduction-to-expose-or-military-service"
abbrev s234LessSource := "stgb.234.2.1.less-serious-case"
abbrev s234aSource := "stgb.234a.1.1.abduction-to-political-persecution"
abbrev s234aLessSource := "stgb.234a.2.1.less-serious-case"
abbrev s234aPrepSource := "stgb.234a.3.1.preparation"
abbrev nr1Source := "stgb.235.1.1.1.minor-by-force-threat-or-guile"
abbrev nr2Source := "stgb.235.1.1.2.child-by-non-relative"
abbrev abroadSource := "stgb.235.2.1.1.deprivation-to-take-abroad"
abbrev withheldSource := "stgb.235.2.1.2.withholding-abroad"
abbrev attemptSource := "stgb.235.3.1.attempt-punishable"
abbrev dangerSource := "stgb.235.4.1.1.danger-to-victim"
abbrev gainSource := "stgb.235.4.1.2.for-payment-or-enrichment"
abbrev deathSource := "stgb.235.5.1.death-caused"
abbrev lessSource := "stgb.235.6.1.less-serious-case"
abbrev complaintSource := "stgb.235.7.1.prosecution-on-complaint"
abbrev traffic1Source := "stgb.236.1.1.leaving-child-for-payment"
abbrev traffic2Source := "stgb.236.1.2.taking-in-child-for-payment"
abbrev trafficGainSource := "stgb.236.4.1.1.commercial-or-gang"
abbrev trafficDangerSource := "stgb.236.4.1.2.danger-to-development"

/-- § 235 Abs. 1, § 236 Abs. 1: Freiheitsstrafe bis fünf Jahre oder Geldstrafe. -/
def basicRange : Range := { maxMonths := 60, fineMaxRates := some 360 }
/-- § 234 Abs. 1; § 235 Abs. 4: ein Jahr bis zehn Jahre. -/
def qualifiedRange : Range := { minMonths := 12, maxMonths := 120 }
/-- § 234 Abs. 2, § 235 Abs. 6 Alt. 1: sechs Monate bis fünf Jahre. -/
def lessRange : Range := { minMonths := 6, maxMonths := 60 }
/-- § 234a Abs. 1: nicht unter einem Jahr. -/
def persecutionRange : Range := { minMonths := 12 }
def persecutionLessRange : Range := { minMonths := 3, maxMonths := 60 }
/-- § 235 Abs. 5: nicht unter drei Jahren. -/
def deathRange : Range := { minMonths := 36 }
def trafficAggravatedRange : Range := { minMonths := 6, maxMonths := 120 }

structure Taking where
  actor : String
  intent : Evidence := .yes
  force : Evidence := .no
  threat : Evidence := .no
  guile : Evidence := .no
  -- § 234
  seized : Evidence := .no
  helplessIntent : Evidence := .no
  militaryIntent : Evidence := .no
  -- § 234a
  movedAbroad : Evidence := .no
  inducedAbroad : Evidence := .no
  preventedReturn : Evidence := .no
  persecutionDanger : Evidence := .no
  prepared : Evidence := .no
  -- § 235, § 236
  /-- Alter des Opfers in Jahren. -/
  age : Nat := 8
  relative : Evidence := .no
  fromCustodian : Evidence := .yes
  deprived : Evidence := .no
  attempted : Evidence := .no
  abroadIntent : Evidence := .no
  withheldAbroad : Evidence := .no
  endangered : Evidence := .no
  forPay : Evidence := .no
  deathCaused : Evidence := .no
  lessSevere : Evidence := .no
  complaint : Evidence := .no
  publicInterest : Evidence := .no
  ownCharge : Evidence := .no
  grossNeglect : Evidence := .no
  handedOver : Evidence := .no
  takenIn : Evidence := .no
  paidForTaking : Evidence := .no
  commercial : Evidence := .no
  deriving Repr

def Taking.means (h : Taking) (src : String) : Guard := .any [
  .fact "Gewalt" h.force [src],
  .fact "Drohung mit einem empfindlichen Übel" h.threat [src],
  .fact "List" h.guile [src]]

def Taking.abduction234 (h : Taking) : Guard := .all [
  .fact "Vorsatz" h.intent [s234Source],
  .fact "Der Täter bemächtigt sich einer anderen Person" h.seized [s234Source],
  h.means s234Source,
  .any [.fact "Absicht, sie in hilfloser Lage auszusetzen" h.helplessIntent [s234Source],
        .fact "Absicht, sie dem Dienst in einer militärischen Einrichtung im Ausland zuzuführen" h.militaryIntent [s234Source]]]

def Taking.persecution (h : Taking) : Guard := .all [
  .fact "Vorsatz" h.intent [s234aSource],
  h.means s234aSource,
  .any [.fact "Verbringen in ein Gebiet außerhalb des Geltungsbereichs" h.movedAbroad [s234aSource],
        .fact "Veranlassen, sich dorthin zu begeben" h.inducedAbroad [s234aSource],
        .fact "Abhalten von der Rückkehr" h.preventedReturn [s234aSource]],
  .fact "Gefahr politischer Verfolgung mit Schaden an Leib oder Leben, Freiheitsberaubung oder empfindlicher Beeinträchtigung" h.persecutionDanger [s234aSource]]

def Taking.lessOf (h : Taking) (b : Guard) (src : String) : Guard := .all [
  b, .fact "Minder schwerer Fall" h.lessSevere [src]]

def Taking.preparation (h : Taking) : Guard := .all [
  .fact "Vorsatz" h.intent [s234aPrepSource],
  .fact "Der Täter bereitet eine Tat nach Abs. 1 vor" h.prepared [s234aPrepSource]]

/-- Abs. 1 Nr. 1; `d` ist das Entziehen oder Vorenthalten (bzw. dessen Versuch). -/
def Taking.nr1 (h : Taking) (d : Guard) : Guard := .all [
  .fact "Vorsatz" h.intent [nr1Source],
  .check "Das Opfer ist unter achtzehn Jahre alt" (decide (h.age < 18)),
  h.means nr1Source,
  .fact "Entzogen wird den Eltern, einem Elternteil, dem Vormund oder dem Pfleger" h.fromCustodian [nr1Source],
  d]

/-- Abs. 1 Nr. 2: Kind (unter vierzehn), Täter nicht Angehöriger, keine Tatmittel nötig. -/
def Taking.nr2 (h : Taking) (d : Guard) : Guard := .all [
  .fact "Vorsatz" h.intent [nr2Source],
  .check "Das Opfer ist ein Kind (unter vierzehn Jahre)" (decide (h.age < 14)),
  .neg (.fact "Der Täter ist Angehöriger des Kindes" h.relative [nr2Source]),
  .fact "Entzogen wird den Eltern, einem Elternteil, dem Vormund oder dem Pfleger" h.fromCustodian [nr2Source],
  d]

def Taking.abroad (h : Taking) (d : Guard) : Guard := .all [
  .fact "Vorsatz" h.intent [abroadSource],
  .check "Das Opfer ist ein Kind (unter vierzehn Jahre)" (decide (h.age < 14)),
  .fact "Entzogen wird den Eltern, einem Elternteil, dem Vormund oder dem Pfleger" h.fromCustodian [abroadSource],
  d,
  .fact "Entziehen, um das Kind in das Ausland zu verbringen" h.abroadIntent [abroadSource]]

def Taking.withheld (h : Taking) : Guard := .all [
  .fact "Vorsatz" h.intent [withheldSource],
  .check "Das Opfer ist ein Kind (unter vierzehn Jahre)" (decide (h.age < 14)),
  .fact "Vorenthalten gegenüber den Eltern, einem Elternteil, dem Vormund oder dem Pfleger" h.fromCustodian [withheldSource],
  .fact "Das Kind wird im Ausland vorenthalten, nachdem es dorthin verbracht wurde oder sich dorthin begeben hat" h.withheldAbroad [withheldSource]]

def Taking.completed (h : Taking) : Guard :=
  let d : Guard := .fact "Der Täter entzieht oder enthält vor" h.deprived [nr1Source]
  .any [h.nr1 d, h.nr2 d, h.abroad d, h.withheld]

/-- Abs. 3: Versuch nur bei Abs. 1 Nr. 2 und Abs. 2 Nr. 1. -/
def Taking.attempt (h : Taking) : Guard :=
  let d : Guard := .fact "Der Täter setzt zum Entziehen unmittelbar an (Versuch)" h.attempted [attemptSource]
  .any [h.nr2 d, h.abroad d]

def Taking.punishable (h : Taking) : Guard := .any [h.completed, h.attempt]

def Taking.endangerment (h : Taking) : Guard := .all [
  h.completed,
  .fact "Das Opfer wird in die Gefahr des Todes, einer schweren Gesundheitsschädigung oder erheblichen Entwicklungsschädigung gebracht" h.endangered [dangerSource]]

def Taking.forPayment (h : Taking) : Guard := .all [
  h.completed,
  .fact "Die Tat geschieht gegen Entgelt oder in Bereicherungsabsicht" h.forPay [gainSource]]

def Taking.qualified (h : Taking) : Guard := .any [h.endangerment, h.forPayment]

def Taking.death (h : Taking) : Guard := .all [
  h.completed,
  .fact "Der Täter verursacht durch die Tat den Tod des Opfers" h.deathCaused [deathSource]]

def Taking.lessQualified (h : Taking) : Guard := .all [
  .any [h.qualified, h.death],
  .fact "Minder schwerer Fall" h.lessSevere [lessSource]]

/-- Abs. 7: Verfolgung nur auf Antrag oder bei bejahtem besonderen öffentlichen Interesse. -/
def Taking.prosecutable (h : Taking) : Guard := .all [
  h.punishable,
  .any [.fact "Strafantrag gestellt" h.complaint [complaintSource],
        .fact "Die Strafverfolgungsbehörde hält wegen besonderen öffentlichen Interesses ein Einschreiten von Amts wegen für geboten" h.publicInterest [complaintSource]]]

def Taking.leaving (h : Taking) : Guard := .all [
  .fact "Vorsatz" h.intent [traffic1Source],
  .check "Das Kind, der Mündel oder Pflegling ist unter achtzehn Jahre alt" (decide (h.age < 18)),
  .fact "Eigenes Kind, Mündel oder Pflegling" h.ownCharge [traffic1Source],
  .fact "Grobe Vernachlässigung der Fürsorge- oder Erziehungspflicht" h.grossNeglect [traffic1Source],
  .fact "Überlassen auf Dauer" h.handedOver [traffic1Source],
  .fact "Handeln gegen Entgelt oder in Bereicherungsabsicht" h.forPay [traffic1Source]]

def Taking.takingIn (h : Taking) : Guard := .all [
  .fact "Vorsatz" h.intent [traffic2Source],
  .check "Das Kind ist unter achtzehn Jahre alt" (decide (h.age < 18)),
  .fact "Aufnahme auf Dauer bei sich" h.takenIn [traffic2Source],
  .fact "Der Täter gewährt dafür ein Entgelt" h.paidForTaking [traffic2Source]]

def Taking.trafficking (h : Taking) : Guard := .any [h.leaving, h.takingIn]

def Taking.trafficCommercial (h : Taking) : Guard := .all [
  h.trafficking,
  .fact "Aus Gewinnsucht, gewerbsmäßig oder als Bandenmitglied" h.commercial [trafficGainSource]]

def Taking.trafficDanger (h : Taking) : Guard := .all [
  h.trafficking,
  .fact "Das Kind wird in die Gefahr einer erheblichen Schädigung der körperlichen oder seelischen Entwicklung gebracht" h.endangered [trafficDangerSource]]

def Taking.range235 (h : Taking) : Range :=
  if h.deathCaused == .yes then (if h.lessSevere == .yes then qualifiedRange else deathRange)
  else if h.endangered == .yes || h.forPay == .yes then (if h.lessSevere == .yes then lessRange else qualifiedRange)
  else basicRange

def Taking.findings (h : Taking) : List (Branch String) :=
  [⟨"stgb-234-1-abduction", [s234Source], h.actor, s!"Menschenraub: {qualifiedRange.text}", h.abduction234, none⟩,
   ⟨"stgb-234-2-less", [s234LessSource], h.actor, s!"Menschenraub, minder schwerer Fall: {lessRange.text}",
     h.lessOf h.abduction234 s234LessSource, none⟩,
   ⟨"stgb-234a-1-persecution", [s234aSource], h.actor, s!"Verschleppung: {persecutionRange.text}", h.persecution, none⟩,
   ⟨"stgb-234a-2-less", [s234aLessSource], h.actor, s!"Verschleppung, minder schwerer Fall: {persecutionLessRange.text}",
     h.lessOf h.persecution s234aLessSource, none⟩,
   ⟨"stgb-234a-3-preparation", [s234aPrepSource], h.actor, s!"Vorbereitung einer Verschleppung: {basicRange.text}", h.preparation, none⟩,
   ⟨"stgb-235-1-1-minor", [nr1Source], h.actor, s!"Entziehung Minderjähriger: {basicRange.text}",
     h.nr1 (.fact "Der Täter entzieht oder enthält vor" h.deprived [nr1Source]), none⟩,
   ⟨"stgb-235-1-2-child", [nr2Source], h.actor, s!"Entziehung Minderjähriger: {basicRange.text}",
     h.nr2 (.fact "Der Täter entzieht oder enthält vor" h.deprived [nr2Source]), none⟩,
   ⟨"stgb-235-2-1-abroad", [abroadSource], h.actor, s!"Entziehung zur Verbringung ins Ausland: {basicRange.text}",
     h.abroad (.fact "Der Täter entzieht" h.deprived [abroadSource]), none⟩,
   ⟨"stgb-235-2-2-withheld", [withheldSource], h.actor, s!"Vorenthalten im Ausland: {basicRange.text}", h.withheld, none⟩,
   ⟨"stgb-235-3-attempt", [attemptSource], h.actor, "Der Versuch ist strafbar", h.attempt, none⟩,
   ⟨"stgb-235-4-1-danger", [dangerSource], h.actor, s!"Entziehung Minderjähriger mit Gefährdung: {qualifiedRange.text}", h.endangerment, none⟩,
   ⟨"stgb-235-4-2-gain", [gainSource], h.actor, s!"Entziehung Minderjähriger gegen Entgelt: {qualifiedRange.text}", h.forPayment, none⟩,
   ⟨"stgb-235-5-death", [deathSource], h.actor, s!"Entziehung Minderjähriger mit Todesfolge: {deathRange.text}", h.death, none⟩,
   ⟨"stgb-235-6-less", [lessSource], h.actor, "Minder schwerer Fall des Abs. 4 (sechs Monate bis fünf Jahre) oder des Abs. 5 (ein Jahr bis zehn Jahre)",
     h.lessQualified, none⟩,
   ⟨"stgb-235-7-complaint", [complaintSource], h.actor, "Die Tat ist verfolgbar (Antrag oder besonderes öffentliches Interesse)", h.prosecutable, none⟩,
   ⟨"stgb-236-1-1-leaving", [traffic1Source], h.actor, s!"Kinderhandel: {basicRange.text}", h.leaving, none⟩,
   ⟨"stgb-236-1-2-taking-in", [traffic2Source], h.actor, s!"Kinderhandel (Aufnahme gegen Entgelt): {basicRange.text}", h.takingIn, none⟩,
   ⟨"stgb-236-4-1-commercial", [trafficGainSource], h.actor, s!"Kinderhandel, gewerbsmäßig oder als Bande: {trafficAggravatedRange.text}", h.trafficCommercial, none⟩,
   ⟨"stgb-236-4-2-danger", [trafficDangerSource], h.actor, s!"Kinderhandel mit Entwicklungsgefahr: {trafficAggravatedRange.text}", h.trafficDanger, none⟩]

namespace Examples

/-- Elternteil entzieht das achtjährige Kind dem anderen Sorgeberechtigten mit List. -/
def parentGuile : Taking := { actor := "Mark Voss", relative := .yes, guile := .yes, deprived := .yes }
def stranger : Taking := { actor := "Tom Ruda", deprived := .yes }
def toAbroad : Taking := { actor := "Mark Voss", relative := .yes, deprived := .yes, abroadIntent := .yes }
def kidnapper : Taking :=
  { actor := "Ina Kraus", seized := .yes, force := .yes, helplessIntent := .yes }
def deporter : Taking :=
  { actor := "Ina Kraus", guile := .yes, movedAbroad := .yes, persecutionDanger := .yes }
def trader : Taking :=
  { actor := "Eva Lenz", age := 3, ownCharge := .yes, grossNeglect := .yes, handedOver := .yes, forPay := .yes }

theorem parent_needs_means_for_minor :
    parentGuile.completed.established ∧ parentGuile.punishable.established ∧
    ({ parentGuile with guile := .no } : Taking).punishable.established false ∧
    ({ parentGuile with age := 18 } : Taking).completed.established false ∧
    ({ parentGuile with fromCustodian := .no } : Taking).completed.established false := by decide

theorem stranger_needs_no_means_but_child :
    stranger.completed.established ∧
    ({ stranger with age := 16 } : Taking).completed.established false ∧
    ({ stranger with age := 16, force := .yes } : Taking).completed.established ∧
    ({ stranger with relative := .yes } : Taking).completed.established false := by decide

theorem abroad_variants_need_child_and_purpose :
    toAbroad.completed.established ∧ ({ toAbroad with abroadIntent := .no } : Taking).completed.established false ∧
    ({ toAbroad with age := 15 } : Taking).completed.established false ∧
    ({ toAbroad with deprived := .no, abroadIntent := .no, withheldAbroad := .yes } : Taking).completed.established := by decide

theorem attempt_only_for_child_and_abroad_cases :
    ({ stranger with deprived := .no, attempted := .yes } : Taking).attempt.established ∧
    ({ toAbroad with deprived := .no, attempted := .yes } : Taking).attempt.established ∧
    ({ parentGuile with deprived := .no, attempted := .yes } : Taking).attempt.established false ∧
    ({ stranger with age := 16, force := .yes, deprived := .no, attempted := .yes } : Taking).attempt.established false := by decide

theorem complaint_or_public_interest :
    ({ parentGuile with complaint := .yes } : Taking).prosecutable.established ∧
    ({ parentGuile with publicInterest := .yes } : Taking).prosecutable.established ∧
    parentGuile.prosecutable.established false ∧
    ({ stranger with complaint := .yes, deprived := .no } : Taking).prosecutable.established false := by decide

theorem qualification_death_and_ranges :
    ({ stranger with forPay := .yes } : Taking).qualified.established ∧
    ({ stranger with endangered := .yes } : Taking).qualified.established ∧
    stranger.qualified.established false ∧
    ({ stranger with deathCaused := .yes } : Taking).death.established ∧
    ({ stranger with forPay := .yes, lessSevere := .yes } : Taking).lessQualified.established ∧
    ({ stranger with lessSevere := .yes } : Taking).lessQualified.established false ∧
    stranger.range235 = basicRange ∧ ({ stranger with forPay := .yes } : Taking).range235 = qualifiedRange ∧
    ({ stranger with forPay := .yes, lessSevere := .yes } : Taking).range235 = lessRange ∧
    ({ stranger with deathCaused := .yes } : Taking).range235 = deathRange := by decide

theorem abduction_needs_means_and_purpose :
    kidnapper.abduction234.established ∧
    ({ kidnapper with force := .no } : Taking).abduction234.established false ∧
    ({ kidnapper with helplessIntent := .no } : Taking).abduction234.established false ∧
    ({ kidnapper with helplessIntent := .no, militaryIntent := .yes, guile := .yes, force := .no } : Taking).abduction234.established ∧
    ({ kidnapper with seized := .no } : Taking).abduction234.established false := by decide

theorem deportation_needs_persecution_danger :
    deporter.persecution.established ∧
    ({ deporter with persecutionDanger := .no } : Taking).persecution.established false ∧
    ({ deporter with guile := .no } : Taking).persecution.established false ∧
    ({ deporter with movedAbroad := .no, preventedReturn := .yes } : Taking).persecution.established ∧
    ({ deporter with prepared := .yes } : Taking).preparation.established := by decide

theorem trafficking_needs_payment_and_permanence :
    trader.leaving.established ∧ ({ trader with forPay := .no } : Taking).leaving.established false ∧
    ({ trader with handedOver := .no } : Taking).leaving.established false ∧
    ({ trader with age := 18 } : Taking).leaving.established false ∧
    ({ trader with takenIn := .yes, paidForTaking := .yes, ownCharge := .no, grossNeglect := .no, handedOver := .no, forPay := .no } : Taking).takingIn.established ∧
    ({ trader with commercial := .yes } : Taking).trafficCommercial.established ∧
    trader.trafficCommercial.established false ∧
    ({ trader with endangered := .yes } : Taking).trafficDanger.established := by decide

private def demo (id description : String) (h : Taking) : PackageCase :=
  ⟨"stgb-" ++ id, description, h.findings, none, [],
    ["Vorsatz, Tatmittel, Alter, Verwandtschaft, Entziehen, Auslandsbezug, Gefährdung, Antrag und Entgelt sind festgestellt."]⟩

def cases : List PackageCase := [
  demo "235-parent-guile" "Der Vater lockt das achtjährige Kind mit einer Lüge vom Wohnsitz der Mutter fort und behält es bei sich." parentGuile,
  demo "235-parent-no-means" "Der Vater holt das Kind ohne Gewalt, Drohung oder List ab und behält es." { parentGuile with guile := .no },
  demo "235-stranger-child" "Ein Fremder nimmt das achtjährige Kind ohne Täuschung mit und enthält es den Eltern vor." stranger,
  demo "235-teen-no-means" "Ein Fremder nimmt die Sechzehnjährige, die freiwillig mitgeht, ohne Gewalt, Drohung oder List bei sich auf." { stranger with age := 16 },
  demo "235-abroad" "Der Vater entzieht das Kind der Mutter, um es ins Ausland zu bringen." toAbroad,
  demo "235-abroad-teen" "Der Vater bringt den Fünfzehnjährigen ins Ausland; ein Kind im Sinne der Vorschrift ist er nicht." { toAbroad with age := 15 },
  demo "235-withheld-abroad" "Der Vater behält das ins Ausland gebrachte Kind dort zurück, nachdem es dorthin verbracht worden ist."
    { toAbroad with deprived := .no, abroadIntent := .no, withheldAbroad := .yes },
  demo "235-attempt-nr2" "Ein Fremder greift nach dem Kind, scheitert aber am Eingreifen der Mutter." { stranger with deprived := .no, attempted := .yes },
  demo "235-attempt-nr1" "Der Vater versucht, das Kind mit List fortzulocken, scheitert aber; Versuch nach Nr. 1 ist nicht strafbar."
    { parentGuile with deprived := .no, attempted := .yes },
  demo "235-complaint-missing" "Die Mutter stellt keinen Strafantrag; die Behörde bejaht auch kein besonderes öffentliches Interesse." parentGuile,
  demo "235-complaint-filed" "Die Mutter stellt rechtzeitig Strafantrag." { parentGuile with complaint := .yes },
  demo "235-public-interest" "Die Mutter stellt keinen Antrag, die Behörde bejaht aber das besondere öffentliche Interesse."
    { parentGuile with publicInterest := .yes },
  demo "235-danger" "Der Täter lässt das Kind tagelang in einem kalten Keller; es erleidet eine schwere Gesundheitsschädigung."
    { stranger with endangered := .yes },
  demo "235-gain" "Der Täter entzieht das Kind den Eltern gegen Bezahlung." { stranger with forPay := .yes },
  demo "235-death" "Das entzogene Kind stirbt in der Gewalt des Täters." { stranger with deathCaused := .yes },
  demo "235-less-qualified" "Der Täter handelt gegen Entgelt, die Umstände sind außergewöhnlich entlastend." { stranger with forPay := .yes, lessSevere := .yes },
  demo "234-abduction" "Die Täterin überwältigt ein Opfer, um es in hilfloser Lage auszusetzen." kidnapper,
  demo "234-no-purpose" "Die Täterin überwältigt ein Opfer ohne die erforderliche Absicht." { kidnapper with helplessIntent := .no },
  demo "234-less" "Die Täterin gibt das überwältigte Opfer nach kurzer Zeit frei, minder schwerer Fall." { kidnapper with lessSevere := .yes },
  demo "234a-persecution" "Die Täterin täuscht ein Opfer und bringt es in einen Staat, in dem ihm politische Verfolgung droht." deporter,
  demo "234a-no-danger" "Die Täterin bringt ein Opfer mit List in einen Staat, in dem keine politische Verfolgung droht." { deporter with persecutionDanger := .no },
  demo "234a-less" "Die Täterin bringt ein Opfer in einen Staat mit geringer Verfolgungsgefahr, minder schwerer Fall." { deporter with lessSevere := .yes },
  demo "234a-preparation" "Die Täterin beschafft Papiere für eine Verschleppung." { deporter with prepared := .yes },
  demo "236-leaving" "Die Mutter überlässt ihr Kind unter grober Vernachlässigung der Fürsorgepflicht auf Dauer gegen Geld einem Fremden." trader,
  demo "236-no-payment" "Die Mutter überlässt ihr Kind ohne Entgelt auf Dauer einer Bekannten." { trader with forPay := .no },
  demo "236-taking-in" "Das Paar nimmt ein Kind auf Dauer bei sich auf und zahlt dafür Geld."
    { trader with takenIn := .yes, paidForTaking := .yes, ownCharge := .no, grossNeglect := .no, handedOver := .no, forPay := .no },
  demo "236-commercial" "Der Täter handelt gewerbsmäßig im Kinderhandel." { trader with commercial := .yes },
  demo "236-danger" "Das Kind gerät durch die Weggabe in die Gefahr einer erheblichen Entwicklungsschädigung." { trader with endangered := .yes }
]

end Examples

def package : Package := ⟨"abduction","Menschenraub, Verschleppung, Entziehung Minderjähriger und Kinderhandel nach §§ 234, 234a, 235, 236 StGB",Examples.cases⟩

end GermanLegalLean.StGB.Abduction
