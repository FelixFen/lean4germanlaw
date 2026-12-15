import GermanLegalLean.Statutes.StGB.Mitigation

namespace GermanLegalLean.StGB.Gambling

open BGB (Branch Package PackageCase)
open Mitigation (Range)

abbrev organiseSource := "stgb.284.1.1.unlicensed-gambling"
abbrev clubSource := "stgb.284.2.1.closed-society-counts-as-public"
abbrev commercialSource := "stgb.284.3.1.1.commercial"
abbrev gangSource := "stgb.284.3.1.2.gang"
abbrev adSource := "stgb.284.4.1.advertising-gambling"
abbrev participateSource := "stgb.285.1.participation"
abbrev mandatorySource := "stgb.286.1.mandatory-confiscation"
abbrev discretionarySource := "stgb.286.2.discretionary-confiscation"
abbrev lotterySource := "stgb.287.1.1.unlicensed-lottery"
abbrev lotteryAdSource := "stgb.287.2.1.advertising-lottery"

/-- § 284 Abs. 1: Freiheitsstrafe bis zu zwei Jahren oder Geldstrafe. -/
def basicRange : Range := { maxMonths := 24, fineMaxRates := some 360 }
/-- § 284 Abs. 3: Freiheitsstrafe von drei Monaten bis zu fünf Jahren. -/
def aggravatedRange : Range := { minMonths := 3, maxMonths := 60 }
/-- § 284 Abs. 4 und § 287 Abs. 2: bis zu einem Jahr oder Geldstrafe. -/
def advertisingRange : Range := { maxMonths := 12, fineMaxRates := some 360 }
/-- § 285: bis zu sechs Monaten oder Geldstrafe bis zu 180 Tagessätzen. -/
def participantRange : Range := { maxMonths := 6, fineMaxRates := some 180 }

structure Game where
  actor : String
  intent : Evidence := .yes
  /-- Die Entscheidung über Gewinn und Verlust hängt überwiegend vom Zufall ab. -/
  chance : Evidence := .yes
  /-- Es fehlt die behördliche Erlaubnis. -/
  noPermit : Evidence := .yes
  /-- Der Teilnehmerkreis ist öffentlich. -/
  publicGame : Evidence := .yes
  closedClub : Evidence := .no
  habitual : Evidence := .no
  /-- Veranstalten oder Halten des Spiels. -/
  organised : Evidence := .no
  /-- Bereitstellen der Einrichtungen. -/
  equipmentProvided : Evidence := .no
  advertised : Evidence := .no
  participated : Evidence := .no
  commercial : Evidence := .no
  gang : Evidence := .no
  /-- § 287: Lotterie oder Ausspielung, Veranstalten, Anbieten oder Annehmen von Spielverträgen, Werben. -/
  lottery : Evidence := .no
  lotteryOrganised : Evidence := .no
  lotteryAdvertised : Evidence := .no
  /-- § 286: Spieleinrichtung oder Geld auf Spieltisch oder in der Bank. -/
  gameItem : Evidence := .no
  /-- Die Sache gehört dem Täter oder Teilnehmer zur Zeit der Entscheidung. -/
  ownedByActor : Evidence := .no
  deriving Repr

def Game.chanceGame (g : Game) (src : String) : Guard := .all [
  .fact "Vorsatz" g.intent [src],
  .fact "Der Ausgang hängt überwiegend vom Zufall ab (Glücksspiel)" g.chance [src],
  .fact "Eine behördliche Erlaubnis fehlt" g.noPermit [src]]

/-- Abs. 2: Vereine und geschlossene Gesellschaften mit gewohnheitsmäßigem Spiel gelten als öffentlich. -/
def Game.publicForm (g : Game) (src : String) : Guard := .any [
  .fact "Das Spiel ist öffentlich" g.publicGame [src],
  .all [.fact "Spiel in einem Verein oder einer geschlossenen Gesellschaft" g.closedClub [clubSource],
        .fact "Glücksspiele werden dort gewohnheitsmäßig veranstaltet" g.habitual [clubSource]]]

def Game.organising (g : Game) : Guard := .all [
  g.chanceGame organiseSource, g.publicForm organiseSource,
  .any [.fact "Der Täter veranstaltet oder hält das Spiel" g.organised [organiseSource],
        .fact "Der Täter stellt die Einrichtungen bereit" g.equipmentProvided [organiseSource]]]

def Game.clubFiction (g : Game) : Guard := .all [
  g.chanceGame clubSource,
  .fact "Spiel in einem Verein oder einer geschlossenen Gesellschaft" g.closedClub [clubSource],
  .fact "Glücksspiele werden dort gewohnheitsmäßig veranstaltet" g.habitual [clubSource],
  .any [.fact "Der Täter veranstaltet oder hält das Spiel" g.organised [clubSource],
        .fact "Der Täter stellt die Einrichtungen bereit" g.equipmentProvided [clubSource]]]

def Game.advertising (g : Game) : Guard := .all [
  .fact "Vorsatz" g.intent [adSource],
  .fact "Glücksspiel" g.chance [adSource],
  g.publicForm adSource,
  .fact "Eine behördliche Erlaubnis fehlt" g.noPermit [adSource],
  .fact "Der Täter wirbt für das Spiel" g.advertised [adSource]]

def Game.participation (g : Game) : Guard := .all [
  g.chanceGame participateSource, g.publicForm participateSource,
  .fact "Der Täter beteiligt sich als Spieler" g.participated [participateSource]]

def Game.aggravated (g : Game) (n : Guard) (src : String) : Guard := .all [
  g.organising, n, .fact "Vorsatz" g.intent [src]]

def Game.lottery_ (g : Game) : Guard := .all [
  .fact "Vorsatz" g.intent [lotterySource],
  .fact "Lotterie oder Ausspielung" g.lottery [lotterySource],
  .fact "Das Angebot ist öffentlich" g.publicGame [lotterySource],
  .fact "Eine behördliche Erlaubnis fehlt" g.noPermit [lotterySource],
  .fact "Der Täter veranstaltet, bietet Spielverträge an oder nimmt Angebote an" g.lotteryOrganised [lotterySource]]

def Game.lotteryAd (g : Game) : Guard := .all [
  .fact "Vorsatz" g.intent [lotteryAdSource],
  .fact "Lotterie oder Ausspielung" g.lottery [lotteryAdSource],
  .fact "Das Angebot ist öffentlich" g.publicGame [lotteryAdSource],
  .fact "Eine behördliche Erlaubnis fehlt" g.noPermit [lotteryAdSource],
  .fact "Der Täter wirbt für die Lotterie" g.lotteryAdvertised [lotteryAdSource]]

/-- Taten nach §§ 284, 285 als Voraussetzung der Einziehung. -/
def Game.baseOffence (g : Game) : Guard := .any [g.organising, g.participation]

def Game.mandatory (g : Game) : Guard := .all [
  g.baseOffence,
  .fact "Spieleinrichtung oder Geld auf Spieltisch oder in der Bank" g.gameItem [mandatorySource],
  .fact "Die Sache gehört dem Täter oder Teilnehmer zur Zeit der Entscheidung" g.ownedByActor [mandatorySource]]

def Game.discretionary (g : Game) : Guard := .all [
  g.baseOffence,
  .fact "Spieleinrichtung oder Geld auf Spieltisch oder in der Bank" g.gameItem [discretionarySource],
  .deny (.fact "Die Sache gehört dem Täter oder Teilnehmer zur Zeit der Entscheidung" g.ownedByActor [discretionarySource])]

def Game.range (g : Game) : Range :=
  if g.commercial == .yes || g.gang == .yes then aggravatedRange else basicRange

def Game.findings (g : Game) : List (Branch String) :=
  [⟨"stgb-284-1-organise", [organiseSource], g.actor,
     s!"Unerlaubtes Glücksspiel: {basicRange.text}", g.organising, none⟩,
   ⟨"stgb-284-2-club", [clubSource, organiseSource], g.actor,
     s!"Glücksspiel in Verein oder geschlossener Gesellschaft gilt als öffentlich: {basicRange.text}", g.clubFiction, none⟩,
   ⟨"stgb-284-3-commercial", [commercialSource], g.actor,
     s!"Gewerbsmäßiges unerlaubtes Glücksspiel: {aggravatedRange.text}",
     g.aggravated (.fact "Der Täter handelt gewerbsmäßig" g.commercial [commercialSource]) commercialSource, none⟩,
   ⟨"stgb-284-3-gang", [gangSource], g.actor,
     s!"Unerlaubtes Glücksspiel als Bandenmitglied: {aggravatedRange.text}",
     g.aggravated (.fact "Der Täter handelt als Mitglied einer Bande, die sich zur fortgesetzten Begehung solcher Taten verbunden hat" g.gang [gangSource]) gangSource, none⟩,
   ⟨"stgb-284-4-advertising", [adSource], g.actor,
     s!"Werben für öffentliches Glücksspiel: {advertisingRange.text}", g.advertising, none⟩,
   ⟨"stgb-285-participation", [participateSource], g.actor,
     s!"Beteiligung am unerlaubten Glücksspiel: {participantRange.text}", g.participation, none⟩,
   ⟨"stgb-286-mandatory", [mandatorySource], g.actor,
     "Spieleinrichtungen und Spielgeld werden eingezogen", g.mandatory, none⟩,
   ⟨"stgb-286-discretionary", [discretionarySource], g.actor,
     "Einziehung nur nach Ermessen, § 74a ist anzuwenden", g.discretionary, none⟩,
   ⟨"stgb-287-1-lottery", [lotterySource], g.actor,
     s!"Unerlaubte Lotterie oder Ausspielung: {basicRange.text}", g.lottery_, none⟩,
   ⟨"stgb-287-2-advertising", [lotteryAdSource], g.actor,
     s!"Werben für öffentliche Lotterie: {advertisingRange.text}", g.lotteryAd, none⟩]

namespace Examples

def operator : Game := { actor := "Karl Berg", organised := .yes }
def player : Game := { actor := "Lena Roth", participated := .yes }
def lotteryOp : Game := { actor := "Tom Falk", lottery := .yes, lotteryOrganised := .yes }

theorem skill_or_permit_excludes_gambling :
    operator.organising.established ∧
    ({ operator with chance := .no } : Game).organising.established false ∧
    ({ operator with noPermit := .no } : Game).organising.established false ∧
    ({ operator with organised := .no } : Game).organising.established false := by decide

theorem closed_club_counts_as_public_only_if_habitual :
    ({ operator with publicGame := .no, closedClub := .yes, habitual := .yes } : Game).organising.established ∧
    ({ operator with publicGame := .no, closedClub := .yes } : Game).organising.established false ∧
    ({ operator with publicGame := .no } : Game).organising.established false := by decide

theorem player_is_not_organiser :
    player.participation.established ∧ player.organising.established false ∧
    operator.participation.established false ∧
    ({ player with noPermit := .no } : Game).participation.established false := by decide

theorem aggravation_needs_commercial_or_gang :
    (({ operator with commercial := .yes } : Game).aggravated (.fact "gewerbsmäßig" (.yes) []) "x").established ∧
    operator.range = basicRange ∧ ({ operator with commercial := .yes } : Game).range = aggravatedRange ∧
    ({ operator with gang := .yes } : Game).range = aggravatedRange := by decide

theorem lottery_and_advertising_need_no_permit :
    lotteryOp.lottery_.established ∧
    ({ lotteryOp with noPermit := .no } : Game).lottery_.established false ∧
    ({ lotteryOp with lotteryOrganised := .no, lotteryAdvertised := .yes } : Game).lotteryAd.established ∧
    lotteryOp.lotteryAd.established false := by decide

theorem confiscation_depends_on_ownership :
    ({ operator with gameItem := .yes, ownedByActor := .yes } : Game).mandatory.established ∧
    ({ operator with gameItem := .yes } : Game).mandatory.established false ∧
    ({ operator with gameItem := .yes, ownedByActor := .no } : Game).discretionary.established ∧
    ({ operator with gameItem := .yes, ownedByActor := .yes } : Game).discretionary.established false := by decide

private def demo (id description : String) (g : Game) : PackageCase :=
  ⟨"stgb-" ++ id, description, g.findings, none, [],
    ["Vorsatz, Zufallscharakter, fehlende Erlaubnis, Öffentlichkeit, Tätigkeit, Gewerbs- oder Bandenmäßigkeit und Eigentum an den Spielsachen sind festgestellt."]⟩

def cases : List PackageCase := [
  demo "284-roulette" "Der Täter betreibt in seiner Gaststätte ohne Erlaubnis ein Roulette für jedermann." operator,
  demo "284-skill-game" "Der Täter veranstaltet ein Schachturnier um Geldpreise; das Ergebnis hängt von Geschick ab."
    { operator with chance := .no },
  demo "284-licensed" "Der Betreiber einer Spielbank veranstaltet Roulette mit behördlicher Erlaubnis."
    { operator with noPermit := .no },
  demo "284-closed-habitual" "In einem Verein mit geschlossenem Mitgliederkreis wird jeden Freitag um Geld gepokert; der Vorsitzende stellt den Tisch."
    { operator with publicGame := .no, closedClub := .yes, habitual := .yes, organised := .no, equipmentProvided := .yes },
  demo "284-private-evening" "Fünf Freunde spielen einmalig zu Hause um Geld; der Gastgeber hält das Spiel."
    { operator with publicGame := .no },
  demo "284-commercial" "Der Täter betreibt ohne Erlaubnis dauerhaft Spielautomaten, um sich eine Einnahmequelle zu verschaffen."
    { operator with commercial := .yes },
  demo "284-gang" "Drei Täter betreiben als verabredete Gruppe fortgesetzt illegale Spielrunden."
    { operator with gang := .yes },
  demo "284-ad" "Der Täter wirbt mit Plakaten für ein nicht erlaubtes öffentliches Pokerturnier um Geld."
    { operator with organised := .no, advertised := .yes },
  demo "285-player" "Die Spielerin setzt in einem nicht erlaubten öffentlichen Glücksspiel Geld ein." player,
  demo "285-player-licensed" "Die Spielerin spielt in einer erlaubten Spielbank." { player with noPermit := .no },
  demo "286-own-items" "Das Gericht entscheidet über den dem Täter gehörenden Spieltisch samt Bankgeld."
    { operator with gameItem := .yes, ownedByActor := .yes },
  demo "286-third-party-items" "Der Spieltisch gehört einem gutgläubigen Verleiher."
    { operator with gameItem := .yes },
  demo "287-lottery" "Der Täter verkauft ohne Erlaubnis öffentlich Lose einer Tombola mit Geldpreisen." lotteryOp,
  demo "287-lottery-licensed" "Der Verein veranstaltet eine Tombola mit behördlicher Erlaubnis."
    { lotteryOp with noPermit := .no },
  demo "287-lottery-ad" "Der Täter wirbt öffentlich für die nicht erlaubte Lotterie eines anderen."
    { lotteryOp with lotteryOrganised := .no, lotteryAdvertised := .yes }
]

end Examples

def package : Package := ⟨"gambling","Unerlaubtes Glücksspiel und Lotterie nach §§ 284 bis 287 StGB",Examples.cases⟩

end GermanLegalLean.StGB.Gambling
