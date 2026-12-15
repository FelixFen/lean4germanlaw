import GermanLegalLean.Statutes.StGB.Mitigation

namespace GermanLegalLean.StGB.MoneyLaundering

open BGB (Branch Package PackageCase)
open Mitigation (Range)

abbrev originSource := "stgb.261.1.1.object-from-unlawful-act"
abbrev penaltySource := "stgb.261.1.1.laundering-penalty"
abbrev hideSource := "stgb.261.1.1.1.concealing"
abbrev exchangeSource := "stgb.261.1.1.2.exchange-to-frustrate-tracing"
abbrev obtainSource := "stgb.261.1.1.3.procuring"
abbrev useSource := "stgb.261.1.1.4.keeping-or-using"
abbrev innocentSource := "stgb.261.1.2.innocent-prior-acquirer"
abbrev counselSource := "stgb.261.1.3.defence-counsel-fee"
abbrev factsSource := "stgb.261.2.1.concealing-facts"
abbrev attemptSource := "stgb.261.3.1.attempt"
abbrev obligedSource := "stgb.261.4.1.obliged-entity"
abbrev severeSource := "stgb.261.5.1.especially-severe-cases"
abbrev ruleSource := "stgb.261.5.2.rule-examples"
abbrev recklessSource := "stgb.261.6.1.reckless-ignorance"
abbrev recklessCounselSource := "stgb.261.6.2.defence-counsel-exempt"
abbrev selfSource := "stgb.261.7.1.self-laundering"
abbrev reueSource := "stgb.261.8.1.no-punishment"
abbrev reportSource := "stgb.261.8.1.1.voluntary-report"
abbrev securedSource := "stgb.261.8.1.2.securing"
abbrev foreignSource := "stgb.261.9.1.foreign-origin"
abbrev placeSource := "stgb.261.9.1.1.punishable-at-place"
abbrev euSource := "stgb.261.9.1.2.eu-obligation"

def baseRange : Range := { maxMonths := 60, fineMaxRates := some 360 }
def obligedRange : Range := { minMonths := 3, maxMonths := 60 }
def severeRange : Range := { minMonths := 6, maxMonths := 120 }
def recklessRange : Range := { maxMonths := 24, fineMaxRates := some 360 }

/-- Herrühren und Vortat sind Eingaben; Abs. 1 bis 9 werden nicht aus dem Recht der Vortat hergeleitet. -/
structure Launderer where
  actor : String
  /-- Vorsatz, auch bezüglich der Herkunft des Gegenstands. -/
  intent : Evidence := .yes
  /-- Der Gegenstand rührt aus einer im Inland rechtswidrigen Tat her. -/
  fromWrongfulAct : Evidence := .yes
  /-- Abs. 9: Der Gegenstand rührt aus einer im Ausland begangenen Tat her. -/
  fromForeignAct : Evidence := .no
  wrongfulIfGerman : Evidence := .no
  punishableAtPlace : Evidence := .no
  euObligation : Evidence := .no
  /-- Abs. 1 Nr. 1 bis 4. -/
  hides : Evidence := .no
  exchanges : Evidence := .no
  frustrates : Evidence := .no
  obtains : Evidence := .no
  uses : Evidence := .no
  knewOriginAtAcquisition : Evidence := .no
  /-- Abs. 1 Satz 2: Ein Dritter erlangte den Gegenstand zuvor, ohne eine rechtswidrige Tat zu begehen. -/
  priorAcquirerInnocent : Evidence := .no
  /-- Abs. 1 Satz 3: Der Täter nimmt als Strafverteidiger ein Honorar an. -/
  counselFee : Evidence := .no
  certainKnowledge : Evidence := .no
  /-- Abs. 2. -/
  concealsFacts : Evidence := .no
  factsRelevant : Evidence := .yes
  /-- Abs. 3: unmittelbares Ansetzen. -/
  attemptStart : Evidence := .no
  /-- Abs. 4: Verpflichteter nach § 2 GwG. -/
  obliged : Evidence := .no
  /-- Abs. 5 Satz 2. -/
  commercial : Evidence := .no
  band : Evidence := .no
  ruleRebutted : Evidence := .no
  /-- Abs. 6: leichtfertiges Nichterkennen der Herkunft. -/
  reckless : Evidence := .no
  /-- Abs. 7. -/
  participant : Evidence := .no
  marketing : Evidence := .no
  concealsOrigin : Evidence := .no
  /-- Abs. 8. -/
  reported : Evidence := .no
  discovered : Evidence := .no
  awareOfDiscovery : Evidence := .no
  secured : Evidence := .no
  deriving Repr

/-- Abs. 1 Satz 1 und Abs. 9: inländische rechtswidrige Tat oder gleichgestellte Auslandstat. -/
def Launderer.origin (l : Launderer) : Guard := .any [
  .fact "Der Gegenstand rührt aus einer rechtswidrigen Tat her" l.fromWrongfulAct [originSource],
  .all [.fact "Der Gegenstand rührt aus einer im Ausland begangenen Tat her" l.fromForeignAct [foreignSource],
        .fact "Die Tat wäre nach deutschem Strafrecht rechtswidrig" l.wrongfulIfGerman [foreignSource],
        .any [.fact "Die Tat ist am Tatort mit Strafe bedroht" l.punishableAtPlace [placeSource],
              .fact "Die Tat ist nach den genannten EU-Vorgaben mit Strafe zu bedrohen" l.euObligation [euSource]]]]

def Launderer.foreignOrigin (l : Launderer) : Guard := .all [
  .fact "Der Gegenstand rührt aus einer im Ausland begangenen Tat her" l.fromForeignAct [foreignSource],
  .fact "Die Tat wäre nach deutschem Strafrecht rechtswidrig" l.wrongfulIfGerman [foreignSource],
  .any [.fact "Die Tat ist am Tatort mit Strafe bedroht" l.punishableAtPlace [placeSource],
        .fact "Die Tat ist nach den genannten EU-Vorgaben mit Strafe zu bedrohen" l.euObligation [euSource]]]

def Launderer.hideAct (l : Launderer) : Guard := .fact "Verbergen (Nr. 1)" l.hides [hideSource]

def Launderer.exchangeAct (l : Launderer) : Guard := .all [
  .fact "Umtauschen, Übertragen oder Verbringen (Nr. 2)" l.exchanges [exchangeSource],
  .fact "Absicht, Auffinden, Einziehung oder Herkunftsermittlung zu vereiteln" l.frustrates [exchangeSource]]

/-- Nr. 3 vorsätzlich: Satz 2 (gutgläubiger Vorerwerb) und Satz 3 (Strafverteidiger, sichere Kenntnis). -/
def Launderer.obtainAct (l : Launderer) : Guard := .all [
  .fact "Verschaffen (Nr. 3)" l.obtains [obtainSource],
  .deny (.fact "Ein Dritter erlangte den Gegenstand zuvor ohne rechtswidrige Tat" l.priorAcquirerInnocent [innocentSource]),
  .any [.deny (.fact "Annahme eines Honorars als Strafverteidiger" l.counselFee [counselSource]),
        .fact "Sichere Kenntnis der Herkunft bei Annahme des Honorars" l.certainKnowledge [counselSource]]]

def Launderer.useAct (l : Launderer) : Guard := .all [
  .fact "Verwahren oder Verwenden (Nr. 4)" l.uses [useSource],
  .fact "Kenntnis der Herkunft bei Erlangung" l.knewOriginAtAcquisition [useSource],
  .deny (.fact "Ein Dritter erlangte den Gegenstand zuvor ohne rechtswidrige Tat" l.priorAcquirerInnocent [innocentSource]),
  .any [.deny (.fact "Annahme eines Honorars als Strafverteidiger" l.counselFee [counselSource]),
        .fact "Sichere Kenntnis der Herkunft bei Annahme des Honorars" l.certainKnowledge [counselSource]]]

def Launderer.factsAct (l : Launderer) : Guard := .all [
  .fact "Verheimlichen oder Verschleiern von Tatsachen" l.concealsFacts [factsSource],
  .fact "Die Tatsachen können für Auffinden, Einziehung oder Herkunftsermittlung bedeutsam sein" l.factsRelevant [factsSource]]

def Launderer.abs1Core (l : Launderer) : Guard := .all [
  .fact "Vorsatz" l.intent [penaltySource], l.origin,
  .any [l.hideAct, l.exchangeAct, l.obtainAct, l.useAct]]

def Launderer.abs2Core (l : Launderer) : Guard := .all [
  .fact "Vorsatz" l.intent [factsSource], l.origin, l.factsAct]

/-- Abs. 7: Beteiligte an der Vortat nur bei Inverkehrbringen mit Verschleiern der Herkunft. -/
def Launderer.selfRule (l : Launderer) : Guard := .any [
  .deny (.fact "Wegen Beteiligung an der Vortat strafbar" l.participant [selfSource]),
  .all [.fact "Der Gegenstand wird in den Verkehr gebracht" l.marketing [selfSource],
        .fact "Dabei wird die rechtswidrige Herkunft verschleiert" l.concealsOrigin [selfSource]]]

/-- Abs. 8: freiwillige Anzeige; für Abs. 1 und 2 zusätzlich Sicherstellung. -/
def Launderer.repentance (l : Launderer) (needSecuring : Bool) : Guard := .all ([
  .fact "Freiwillige Anzeige bei der zuständigen Behörde oder Veranlassung der Anzeige" l.reported [reportSource],
  .deny (.all [.fact "Die Tat war bereits ganz oder zum Teil entdeckt" l.discovered [reportSource],
               .fact "Der Täter wusste dies oder musste damit rechnen" l.awareOfDiscovery [reportSource]])] ++
  (if needSecuring then [.fact "Sicherstellung des Gegenstandes bewirkt" l.secured [securedSource]] else []))

def Launderer.laundering (l : Launderer) : Guard := .all [
  .any [l.abs1Core, l.abs2Core], l.selfRule, .deny (l.repentance true)]

def Launderer.concealingFacts (l : Launderer) : Guard := .all [l.abs2Core, l.selfRule, .deny (l.repentance true)]

def Launderer.attemptGuard (l : Launderer) : Guard := .all [
  .fact "Vorsatz" l.intent [attemptSource],
  .fact "Unmittelbares Ansetzen zur Tat" l.attemptStart [attemptSource],
  .deny (.any [l.abs1Core, l.abs2Core]), l.selfRule, .deny (l.repentance false)]

def Launderer.obligedGuard (l : Launderer) : Guard := .all [
  l.laundering, .fact "Täter ist Verpflichteter nach § 2 GwG" l.obliged [obligedSource]]

def Launderer.ruleExample (l : Launderer) : Guard := .any [
  .fact "Gewerbsmäßiges Handeln" l.commercial [ruleSource],
  .fact "Mitglied einer zur fortgesetzten Geldwäsche verbundenen Bande" l.band [ruleSource]]

def Launderer.severe (l : Launderer) : Guard := .all [
  l.laundering, l.ruleExample, .deny (.fact "Die Regelwirkung ist widerlegt" l.ruleRebutted [ruleSource])]

/-- Abs. 6: leichtfertiges Nichterkennen statt Vorsatz; Strafverteidiger sind bei Nr. 3 und 4 ausgenommen. -/
def Launderer.recklessGuard (l : Launderer) : Guard := .all [
  l.origin,
  .fact "Leichtfertiges Nichterkennen der Herkunft" l.reckless [recklessSource],
  .deny (.fact "Vorsatz" l.intent [recklessSource]),
  .any [l.hideAct, l.exchangeAct, l.factsAct,
        .all [.any [.fact "Verschaffen (Nr. 3)" l.obtains [obtainSource], .fact "Verwahren oder Verwenden (Nr. 4)" l.uses [useSource]],
              .deny (.fact "Ein Dritter erlangte den Gegenstand zuvor ohne rechtswidrige Tat" l.priorAcquirerInnocent [innocentSource]),
              .deny (.fact "Annahme eines Honorars als Strafverteidiger" l.counselFee [recklessCounselSource])]],
  l.selfRule, .deny (l.repentance false)]

def Launderer.selfLaundering (l : Launderer) : Guard := .all [
  .any [l.abs1Core, l.abs2Core],
  .fact "Wegen Beteiligung an der Vortat strafbar" l.participant [selfSource],
  .deny (.all [.fact "Der Gegenstand wird in den Verkehr gebracht" l.marketing [selfSource],
               .fact "Dabei wird die rechtswidrige Herkunft verschleiert" l.concealsOrigin [selfSource]])]

def Launderer.noPunishment (l : Launderer) : Guard := .all [
  .any [l.abs1Core, l.abs2Core], l.selfRule, l.repentance true]

def Launderer.findings (l : Launderer) : List (Branch String) :=
  [⟨"stgb-261-1-laundering", [originSource, penaltySource, hideSource, exchangeSource, obtainSource, useSource, innocentSource, counselSource,
      factsSource, selfSource, reueSource, reportSource, securedSource, foreignSource, placeSource, euSource], l.actor,
     s!"Geldwäsche: {baseRange.text}", l.laundering, none⟩,
   ⟨"stgb-261-3-attempt", [attemptSource], l.actor, s!"Versuchte Geldwäsche: {baseRange.text}", l.attemptGuard, none⟩,
   ⟨"stgb-261-4-obliged", [obligedSource], l.actor, s!"Geldwäsche durch Verpflichteten: {obligedRange.text}", l.obligedGuard, none⟩,
   ⟨"stgb-261-5-severe", [severeSource, ruleSource], l.actor, s!"Besonders schwerer Fall der Geldwäsche: {severeRange.text}", l.severe, none⟩,
   ⟨"stgb-261-6-reckless", [recklessSource, recklessCounselSource], l.actor,
     s!"Leichtfertige Geldwäsche: {recklessRange.text}", l.recklessGuard, none⟩,
   ⟨"stgb-261-7-self-laundering", [selfSource], l.actor,
     "Selbstgeldwäsche: keine Bestrafung nach Abs. 1 bis 6, solange der Gegenstand nicht verschleiert in den Verkehr gebracht wird", l.selfLaundering, none⟩,
   ⟨"stgb-261-8-repentance", [reueSource, reportSource, securedSource], l.actor,
     "Tätige Reue: keine Bestrafung nach Abs. 1 bis 6", l.noPunishment, none⟩,
   ⟨"stgb-261-9-foreign-origin", [foreignSource, placeSource, euSource], l.actor,
     "Auslandstat steht der inländischen rechtswidrigen Tat als Vortat gleich", l.foreignOrigin, none⟩]

namespace Examples

def washer : Launderer := { actor := "Dirk Maier", hides := .yes }

theorem origin_is_an_input_and_abroad_it_needs_double_criminality :
    washer.laundering.established ∧
    ({ washer with fromWrongfulAct := .no } : Launderer).laundering.established false ∧
    ({ washer with fromWrongfulAct := .no, fromForeignAct := .yes, wrongfulIfGerman := .yes, punishableAtPlace := .yes } : Launderer).laundering.established ∧
    ({ washer with fromWrongfulAct := .no, fromForeignAct := .yes, wrongfulIfGerman := .yes, euObligation := .yes } : Launderer).laundering.established ∧
    ({ washer with fromWrongfulAct := .no, fromForeignAct := .yes, wrongfulIfGerman := .yes } : Launderer).laundering.established false ∧
    ({ washer with fromWrongfulAct := .no, fromForeignAct := .yes, punishableAtPlace := .yes } : Launderer).laundering.established false := by decide

theorem acts_need_their_special_elements :
    ({ washer with hides := .no, exchanges := .yes } : Launderer).laundering.established false ∧
    ({ washer with hides := .no, exchanges := .yes, frustrates := .yes } : Launderer).laundering.established ∧
    ({ washer with hides := .no, uses := .yes } : Launderer).laundering.established false ∧
    ({ washer with hides := .no, uses := .yes, knewOriginAtAcquisition := .yes } : Launderer).laundering.established ∧
    ({ washer with hides := .no, obtains := .yes } : Launderer).laundering.established ∧
    ({ washer with hides := .no, obtains := .yes, priorAcquirerInnocent := .yes } : Launderer).laundering.established false ∧
    ({ washer with hides := .no, obtains := .yes, counselFee := .yes } : Launderer).laundering.established false ∧
    ({ washer with hides := .no, obtains := .yes, counselFee := .yes, certainKnowledge := .yes } : Launderer).laundering.established ∧
    ({ washer with counselFee := .yes } : Launderer).laundering.established := by decide

theorem facts_attempt_and_obliged_entities :
    ({ washer with hides := .no, concealsFacts := .yes } : Launderer).concealingFacts.established ∧
    ({ washer with hides := .no, concealsFacts := .yes, factsRelevant := .no } : Launderer).concealingFacts.established false ∧
    ({ washer with hides := .no, attemptStart := .yes } : Launderer).attemptGuard.established ∧
    washer.attemptGuard.established false ∧
    ({ washer with attemptStart := .yes } : Launderer).attemptGuard.established false ∧
    ({ washer with hides := .no, fromWrongfulAct := .no, attemptStart := .yes } : Launderer).attemptGuard.established ∧
    ({ washer with obliged := .yes } : Launderer).obligedGuard.established ∧
    washer.obligedGuard.established false ∧
    obligedRange.minMonths = 3 ∧ obligedRange.maxMonths = 60 ∧ baseRange.maxMonths = 60 := by decide

theorem rule_examples_raise_the_range_unless_rebutted :
    ({ washer with commercial := .yes } : Launderer).severe.established ∧
    ({ washer with band := .yes } : Launderer).severe.established ∧
    ({ washer with commercial := .yes, ruleRebutted := .yes } : Launderer).severe.established false ∧
    washer.severe.established false ∧
    ({ washer with commercial := .yes, fromWrongfulAct := .no } : Launderer).severe.established false ∧
    severeRange.minMonths = 6 ∧ severeRange.maxMonths = 120 := by decide

theorem recklessness_replaces_intent_but_not_for_defence_counsel :
    ({ washer with intent := .no, reckless := .yes } : Launderer).recklessGuard.established ∧
    ({ washer with intent := .no, reckless := .yes } : Launderer).laundering.established false ∧
    washer.recklessGuard.established false ∧
    ({ washer with intent := .no } : Launderer).recklessGuard.established false ∧
    ({ washer with hides := .no, obtains := .yes, intent := .no, reckless := .yes } : Launderer).recklessGuard.established ∧
    ({ washer with hides := .no, obtains := .yes, intent := .no, reckless := .yes, counselFee := .yes } : Launderer).recklessGuard.established false ∧
    recklessRange.maxMonths = 24 := by decide

theorem self_laundering_and_repentance_exclude_punishment :
    ({ washer with participant := .yes } : Launderer).laundering.established false ∧
    ({ washer with participant := .yes } : Launderer).selfLaundering.established ∧
    ({ washer with participant := .yes, marketing := .yes, concealsOrigin := .yes } : Launderer).laundering.established ∧
    ({ washer with participant := .yes, marketing := .yes } : Launderer).laundering.established false ∧
    ({ washer with reported := .yes, secured := .yes } : Launderer).laundering.established false ∧
    ({ washer with reported := .yes, secured := .yes } : Launderer).noPunishment.established ∧
    ({ washer with reported := .yes } : Launderer).laundering.established ∧
    ({ washer with reported := .yes, secured := .yes, discovered := .yes, awareOfDiscovery := .yes } : Launderer).laundering.established ∧
    ({ washer with reported := .yes, secured := .yes, discovered := .yes } : Launderer).laundering.established false := by decide

private def demo (id description : String) (l : Launderer) : PackageCase :=
  ⟨"stgb-" ++ id, description, l.findings, none, [],
    ["Herkunft aus einer rechtswidrigen Tat, Vorsatz, Tathandlung und Ausschlussgründe sind festgestellt."]⟩

def cases : List PackageCase := [
  demo "261-1-hiding" "Dirk Maier versteckt 80.000 Euro aus einem Drogenverkauf in einem Schließfach." washer,
  demo "261-1-lawful-object" "Dirk Maier versteckt Geld, das aus einer Erbschaft stammt; der Gegenstand rührt aus keiner rechtswidrigen Tat her."
    { washer with fromWrongfulAct := .no },
  demo "261-1-exchange-intent" "Dirk Maier tauscht das Geld in Kryptowerte, um die Herkunft zu verschleiern."
    { washer with hides := .no, exchanges := .yes, frustrates := .yes },
  demo "261-1-exchange-no-intent" "Dirk Maier wechselt das Geld ohne die Absicht, Auffinden oder Herkunft zu vereiteln."
    { washer with hides := .no, exchanges := .yes },
  demo "261-1-procuring" "Dirk Maier lässt sich von einem Dieb eine gestohlene Uhr schenken und weiß, woher sie stammt."
    { washer with hides := .no, obtains := .yes },
  demo "261-1-innocent-prior" "Dirk Maier erwirbt die Uhr von einem gutgläubigen Käufer, der sie zuvor ohne Straftat erlangt hat."
    { washer with hides := .no, obtains := .yes, priorAcquirerInnocent := .yes },
  demo "261-1-keeping" "Dirk Maier verwahrt das Geld seines Bruders und kannte die Herkunft schon bei Erhalt."
    { washer with hides := .no, uses := .yes, knewOriginAtAcquisition := .yes },
  demo "261-1-keeping-later" "Dirk Maier erfährt von der Herkunft erst, nachdem er das Geld verwahrt hat."
    { washer with hides := .no, uses := .yes },
  demo "261-1-counsel-fee" "Ein Strafverteidiger nimmt ein Honorar an und vermutet nur, dass es aus Straftaten stammt."
    { washer with hides := .no, obtains := .yes, counselFee := .yes },
  demo "261-1-counsel-certain" "Ein Strafverteidiger nimmt ein Honorar an und weiß sicher, dass es aus Straftaten stammt."
    { washer with hides := .no, obtains := .yes, counselFee := .yes, certainKnowledge := .yes },
  demo "261-2-facts" "Dirk Maier verschleiert in Büchern, woher das Geld stammt."
    { washer with hides := .no, concealsFacts := .yes },
  demo "261-3-attempt" "Dirk Maier setzt zum Einzahlen des Geldes an; die Bank bricht den Vorgang ab."
    { washer with hides := .no, attemptStart := .yes },
  demo "261-3-attempt-unsuitable" "Dirk Maier hält legales Geld für Verbrecherlohn und setzt zur Verschleierung an."
    { washer with hides := .no, fromWrongfulAct := .no, attemptStart := .yes },
  demo "261-4-obliged" "Ein Bankmitarbeiter als Verpflichteter nach dem Geldwäschegesetz verbirgt die Herkunft eines Betrags."
    { washer with obliged := .yes },
  demo "261-5-commercial" "Dirk Maier wäscht auf Dauer gegen Provision das Geld mehrerer Auftraggeber." { washer with commercial := .yes },
  demo "261-5-rebutted" "Dirk Maier handelt gewerbsmäßig, doch der Betrag ist gering und die Regelwirkung entfällt."
    { washer with commercial := .yes, ruleRebutted := .yes },
  demo "261-6-reckless" "Dirk Maier nimmt einen Barbetrag ohne jede Rückfrage an, obwohl sich die Herkunft aufdrängt."
    { washer with intent := .no, reckless := .yes },
  demo "261-6-reckless-counsel" "Ein Strafverteidiger nimmt leichtfertig ein Honorar aus Straftaten an."
    { washer with hides := .no, obtains := .yes, intent := .no, reckless := .yes, counselFee := .yes },
  demo "261-7-self-hiding" "Dirk Maier hat die Vortat mitbegangen und versteckt die Beute nur bei sich."
    { washer with participant := .yes },
  demo "261-7-self-marketing" "Dirk Maier ist Mittäter der Vortat und bringt die Beute über eine Scheinfirma verschleiert in den Verkehr."
    { washer with participant := .yes, marketing := .yes, concealsOrigin := .yes },
  demo "261-8-repentance" "Dirk Maier zeigt die Tat freiwillig an und bewirkt die Sicherstellung des Geldes."
    { washer with reported := .yes, secured := .yes },
  demo "261-8-too-late" "Dirk Maier zeigt die Tat an, nachdem die Polizei ermittelt und er davon wusste."
    { washer with reported := .yes, secured := .yes, discovered := .yes, awareOfDiscovery := .yes },
  demo "261-8-not-secured" "Dirk Maier zeigt die Tat an, das Geld bleibt aber verschwunden."
    { washer with reported := .yes },
  demo "261-9-foreign" "Das Geld stammt aus Steuerbetrug im Ausland, der auch dort strafbar und im Inland rechtswidrig wäre."
    { washer with fromWrongfulAct := .no, fromForeignAct := .yes, wrongfulIfGerman := .yes, punishableAtPlace := .yes },
  demo "261-9-foreign-eu" "Das Geld stammt aus Menschenhandel im Ausland; die Tat ist dort straflos, aber nach EU-Vorgaben mit Strafe zu bedrohen."
    { washer with fromWrongfulAct := .no, fromForeignAct := .yes, wrongfulIfGerman := .yes, euObligation := .yes },
  demo "261-9-foreign-unpunished" "Das Geld stammt aus einer Auslandstat, die am Tatort straflos ist und keine EU-Vorgabe erfasst."
    { washer with fromWrongfulAct := .no, fromForeignAct := .yes, wrongfulIfGerman := .yes }
]

end Examples

def package : Package := ⟨"money-laundering", "Geldwäsche nach § 261 StGB", Examples.cases⟩

end GermanLegalLean.StGB.MoneyLaundering
