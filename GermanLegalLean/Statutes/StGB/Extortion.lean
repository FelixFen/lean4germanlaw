import GermanLegalLean.Statutes.StGB.Mitigation
import GermanLegalLean.Statutes.StGB.Robbery

namespace GermanLegalLean.StGB.Extortion

open BGB (Branch Package PackageCase)
open Mitigation (Range)

abbrev extortionSource := "stgb.253.1.1.extortion"
abbrev reprehensibleSource := "stgb.253.2.1.reprehensible-means-end"
abbrev attemptSource := "stgb.253.3.1.attempt-punishable"
abbrev severeRangeSource := "stgb.253.4.1.especially-serious-case-range"
abbrev severeExamplesSource := "stgb.253.4.2.regular-examples"
abbrev likeRobberSource := "stgb.255.1.like-a-robber"
abbrev receivingSource := "stgb.259.1.1.receiving"
abbrev complaintSource := "stgb.259.2.1.sections-247-248a-apply"
abbrev receivingAttemptSource := "stgb.259.3.1.attempt-punishable"

/-- § 253 Abs. 1 und § 259 Abs. 1: Freiheitsstrafe bis zu fünf Jahren oder Geldstrafe. -/
def basicRange : Range := { maxMonths := 60, fineMaxRates := some 360 }
/-- § 253 Abs. 4: besonders schwerer Fall, Freiheitsstrafe nicht unter einem Jahr. -/
def severeRange : Range := { minMonths := 12 }

structure Extortion where
  actor : String
  force : Evidence := .no
  /-- Drohung mit einem empfindlichen Übel. -/
  threat : Evidence := .no
  /-- Handlung, Duldung oder Unterlassung des Genötigten. -/
  compelled : Evidence := .yes
  /-- Vermögensnachteil des Genötigten oder eines anderen. -/
  disadvantage : Evidence := .yes
  /-- Absicht, sich oder einen Dritten zu Unrecht zu bereichern. -/
  enrichment : Evidence := .yes
  /-- § 253 Abs. 2: Mittel und Zweck stehen in einer verwerflichen Beziehung. -/
  reprehensible : Evidence := .yes
  completed : Bool := true
  commercial : Evidence := .no
  /-- Mitglied einer Bande, die sich zur fortgesetzten Begehung von Erpressungen verbunden hat. -/
  gang : Evidence := .no
  ruleRebutted : Evidence := .no
  /-- § 255: Gewalt gegen eine Person. -/
  violenceAgainstPerson : Evidence := .no
  /-- § 255: Drohung mit gegenwärtiger Gefahr für Leib oder Leben. -/
  threatToLife : Evidence := .no
  /-- Minder schwerer Fall nach § 249 Abs. 2 (über § 255). -/
  lessSevere : Evidence := .no
  deriving Repr

def Extortion.elements (e : Extortion) : Guard := .all [
  .any [.fact "Gewalt" e.force [extortionSource],
        .fact "Drohung mit einem empfindlichen Übel" e.threat [extortionSource]],
  .any [.all [.fact "Handlung, Duldung oder Unterlassung des Genötigten" e.compelled [extortionSource],
              .fact "Vermögensnachteil" e.disadvantage [extortionSource]],
        .check "Versuch (Abs. 3)" !e.completed],
  .fact "Bereicherungsabsicht zu Unrecht" e.enrichment [extortionSource],
  .fact "Gewalt oder Drohung ist zu dem angestrebten Zweck verwerflich (Abs. 2)" e.reprehensible [reprehensibleSource]]

def Extortion.severeCase (e : Extortion) : Guard := .all [
  e.elements,
  .any [.fact "Gewerbsmäßig (Abs. 4 Satz 2)" e.commercial [severeExamplesSource],
        .fact "Mitglied einer Erpresserbande (Abs. 4 Satz 2)" e.gang [severeExamplesSource]],
  .deny (.fact "Die Regelwirkung ist widerlegt" e.ruleRebutted [severeExamplesSource])]

def Extortion.range (e : Extortion) : Range :=
  if e.severeCase.established then severeRange else basicRange

def Extortion.likeRobber (e : Extortion) : Guard := .all [
  e.elements,
  .any [.fact "Gewalt gegen eine Person" e.violenceAgainstPerson [likeRobberSource],
        .fact "Drohung mit gegenwärtiger Gefahr für Leib oder Leben" e.threatToLife [likeRobberSource]]]

/-- § 255: Strafrahmen des Räubers (§ 249 Abs. 1, bei minder schwerem Fall Abs. 2). -/
def Extortion.robberRange (e : Extortion) : Range :=
  if e.lessSevere == .yes then Robbery.lessSevereRange else Robbery.basicRange

def Extortion.findings (e : Extortion) : List (Branch String) :=
  [⟨"stgb-253-extortion", [extortionSource, reprehensibleSource, attemptSource], e.actor,
     s!"{if e.completed then "Erpressung" else "Versuchte Erpressung"}: {basicRange.text}", e.elements, none⟩,
   ⟨"stgb-253-4-severe", [severeRangeSource, severeExamplesSource], e.actor,
     s!"Besonders schwerer Fall der Erpressung: {severeRange.text}", e.severeCase, none⟩,
   ⟨"stgb-255-like-robber", [likeRobberSource], e.actor,
     s!"Räuberische Erpressung, gleich einem Räuber zu bestrafen: {e.robberRange.text}", e.likeRobber, none⟩]

structure Receiving where
  actor : String
  /-- Die Sache hat ein anderer gestohlen oder durch eine rechtswidrige Tat erlangt. -/
  fromOther : Evidence := .yes
  /-- Die Vortat richtet sich gegen fremdes Vermögen. -/
  againstProperty : Evidence := .yes
  /-- Ankaufen oder sich oder einem Dritten verschaffen. -/
  acquired : Evidence := .yes
  /-- Absetzen oder Absetzen helfen. -/
  resold : Evidence := .no
  enrichment : Evidence := .yes
  completed : Bool := true
  petty : Evidence := .no
  /-- § 247: Verletzter ist Angehöriger, Vormund, Betreuer oder lebt in häuslicher Gemeinschaft. -/
  family : Evidence := .no
  publicInterest : Evidence := .no
  deriving Repr

def Receiving.elements (r : Receiving) : Guard := .all [
  .fact "Die Sache hat ein anderer erlangt" r.fromOther [receivingSource],
  .fact "Durch eine gegen fremdes Vermögen gerichtete rechtswidrige Tat" r.againstProperty [receivingSource],
  .any [.fact "Ankaufen oder sich oder einem Dritten verschaffen" r.acquired [receivingSource],
        .fact "Absetzen oder Absetzen helfen" r.resold [receivingSource],
        .check "Versuch (Abs. 3)" !r.completed],
  .fact "Bereicherungsabsicht" r.enrichment [receivingSource]]

def Receiving.complaintRequired (r : Receiving) : Guard := .all [
  r.elements,
  .any [.fact "Angehörigen- oder Hausgemeinschaft (§ 247)" r.family [complaintSource],
        .all [.fact "Die Sache ist geringwertig (§ 248a)" r.petty [complaintSource],
              .deny (.fact "Besonderes öffentliches Interesse an der Verfolgung" r.publicInterest [complaintSource])]]]

def Receiving.findings (r : Receiving) : List (Branch String) :=
  [⟨"stgb-259-receiving", [receivingSource, receivingAttemptSource], r.actor,
     s!"{if r.completed then "Hehlerei" else "Versuchte Hehlerei"}: {basicRange.text}", r.elements, none⟩,
   ⟨"stgb-259-complaint", [complaintSource], r.actor,
     "Die Tat wird nur auf Antrag verfolgt", r.complaintRequired, none⟩]

namespace Examples

def threatOfDisclosure : Extortion := { actor := "Kai Brand", threat := .yes }
def beating : Extortion :=
  { actor := "Olaf Wirth", force := .yes, violenceAgainstPerson := .yes }
def deathThreat : Extortion :=
  { actor := "Uwe Lang", threat := .yes, threatToLife := .yes }
def fence : Receiving := { actor := "Hans Pohl" }

theorem reprehensibility_decides_unlawfulness :
    threatOfDisclosure.elements.established ∧
    ({ threatOfDisclosure with reprehensible := .no } : Extortion).elements.established false ∧
    ({ threatOfDisclosure with enrichment := .no } : Extortion).elements.established false ∧
    ({ threatOfDisclosure with threat := .no } : Extortion).elements.established false := by decide

theorem attempt_needs_no_compulsion_or_loss :
    ({ threatOfDisclosure with compelled := .no, disadvantage := .no } : Extortion).elements.established false ∧
    ({ threatOfDisclosure with compelled := .no, disadvantage := .no, completed := false } : Extortion).elements.established := by decide

theorem severe_case_needs_commercial_or_gang_and_no_rebuttal :
    threatOfDisclosure.range = basicRange ∧
    ({ threatOfDisclosure with commercial := .yes } : Extortion).severeCase.established ∧
    ({ threatOfDisclosure with gang := .yes } : Extortion).range = severeRange ∧
    ({ threatOfDisclosure with commercial := .yes, ruleRebutted := .yes } : Extortion).severeCase.established false := by decide

theorem robber_like_punishment_needs_violence_or_threat_to_life :
    threatOfDisclosure.likeRobber.established false ∧
    beating.likeRobber.established ∧ deathThreat.likeRobber.established ∧
    beating.robberRange = Robbery.basicRange ∧
    ({ beating with lessSevere := .yes } : Extortion).robberRange = Robbery.lessSevereRange ∧
    ({ beating with reprehensible := .no } : Extortion).likeRobber.established false := by decide

theorem receiving_needs_property_offence_and_enrichment :
    fence.elements.established ∧
    ({ fence with againstProperty := .no } : Receiving).elements.established false ∧
    ({ fence with enrichment := .no } : Receiving).elements.established false ∧
    ({ fence with fromOther := .no } : Receiving).elements.established false ∧
    ({ fence with acquired := .no, resold := .yes } : Receiving).elements.established ∧
    ({ fence with acquired := .no } : Receiving).elements.established false := by decide

theorem receiving_complaint_for_relatives_and_petty_things :
    fence.complaintRequired.established false ∧
    ({ fence with family := .yes, publicInterest := .yes } : Receiving).complaintRequired.established ∧
    ({ fence with petty := .yes } : Receiving).complaintRequired.established ∧
    ({ fence with petty := .yes, publicInterest := .yes } : Receiving).complaintRequired.established false := by decide

private def demoE (id description : String) (e : Extortion) : PackageCase :=
  ⟨"stgb-" ++ id, description, e.findings, none, [],
    ["Vorsatz, Tatbestandsmerkmale, Verwerflichkeit und Regelwirkung sind festgestellt."]⟩

private def demoR (id description : String) (r : Receiving) : PackageCase :=
  ⟨"stgb-" ++ id, description, r.findings, none, [],
    ["Vorsatz, Vortat und Bereicherungsabsicht sind festgestellt."]⟩

def cases : List PackageCase := [
  demoE "253-threat" "Der Täter droht, intime Fotos zu veröffentlichen, wenn das Opfer nicht 5.000 Euro zahlt." threatOfDisclosure,
  demoE "253-not-reprehensible" "Der Mieter droht mit Strafanzeige, um die Rückzahlung einer zu Unrecht einbehaltenen Kaution zu erreichen; die Drohung ist nicht verwerflich."
    { threatOfDisclosure with reprehensible := .no },
  demoE "253-no-enrichment" "Der Täter erzwingt eine Zahlung, die ihm zusteht; eine Bereicherung zu Unrecht fehlt."
    { threatOfDisclosure with enrichment := .no },
  demoE "253-attempt" "Das Opfer lässt sich vom Drohbrief nicht beeindrucken und zahlt nicht."
    { threatOfDisclosure with compelled := .no, disadvantage := .no, completed := false },
  demoE "253-4-commercial" "Der Täter erpresst fortlaufend mehrere Ladenbesitzer, um sich eine dauerhafte Einnahmequelle zu verschaffen."
    { threatOfDisclosure with commercial := .yes },
  demoE "253-4-rebutted" "Ein Gewerbetreibender erpresst einmal einen Bekannten; die Umstände entkräften die Regelwirkung."
    { threatOfDisclosure with commercial := .yes, ruleRebutted := .yes },
  demoE "255-violence" "Der Täter prügelt auf das Opfer ein, bis es die Geheimzahl der Karte herausgibt und er Geld abhebt."
    beating,
  demoE "255-threat-to-life" "Der Täter droht, das Opfer zu erschießen, wenn es nicht zahlt." deathThreat,
  demoE "255-only-253" "Der Täter droht nur mit der Veröffentlichung von Fotos; Gefahr für Leib oder Leben besteht nicht."
    threatOfDisclosure,
  demoE "255-less-severe" "Ein Jugendlicher schlägt einen Mitschüler leicht und erpresst so zehn Euro, minder schwerer Fall."
    { beating with lessSevere := .yes },
  demoR "259-buys" "Der Händler kauft ein Autoradio, das er als gestohlen erkennt." fence,
  demoR "259-sells" "Der Täter verkauft für den Dieb gestohlene Fahrräder weiter."
    { fence with acquired := .no, resold := .yes },
  demoR "259-no-enrichment" "Der Täter nimmt gestohlenes Gut an, um es dem Eigentümer zurückzugeben."
    { fence with enrichment := .no },
  demoR "259-not-property-offence" "Der Täter kauft eine Waffe, die der Verkäufer unerlaubt besaß; eine Tat gegen fremdes Vermögen liegt nicht vor."
    { fence with againstProperty := .no },
  demoR "259-attempt" "Der Käufer wird festgenommen, bevor er die Ware übernimmt."
    { fence with acquired := .no, completed := false },
  demoR "259-relative" "Der Sohn kauft von seinem diebischen Bruder Waren, die dem gemeinsamen Vater gehören."
    { fence with family := .yes },
  demoR "259-petty" "Der Täter kauft eine gestohlene Schachtel Zigaretten, die Staatsanwaltschaft sieht kein öffentliches Interesse."
    { fence with petty := .yes }
]

end Examples

def package : Package := ⟨"extortion","Erpressung, räuberische Erpressung und Hehlerei nach §§ 253, 255, 259 StGB",Examples.cases⟩

end GermanLegalLean.StGB.Extortion
