import GermanLegalLean.Statutes.StGB.Mitigation

namespace GermanLegalLean.StGB.PropertyOffencesTwo

open BGB (Branch Package PackageCase)
open Mitigation (Range)

abbrev s244a_1_pun := "stgb.244a.1.1.punishment-for-aggravated-gang-theft"
abbrev s244a_1_basis := "stgb.244a.1.1.aggravating-circumstances-of-section-243-or-section-244"
abbrev s244a_1_band := "stgb.244a.1.1.as-a-member-of-a-gang-of-robbery-or-theft"
abbrev s244a_1_coop := "stgb.244a.1.1.with-the-cooperation-of-another-gang-member"
abbrev s244a_2 := "stgb.244a.2.1.less-serious-cases"
abbrev s245_1 := "stgb.245.1.supervision-may-be-ordered-after-theft"
abbrev s248c_1_pun := "stgb.248c.1.1.punishment-for-withdrawing-electrical-energy"
abbrev s248c_1_conduct := "stgb.248c.1.1.withdrawal-by-an-improper-conductor"
abbrev s248c_1_intent := "stgb.248c.1.1.intention-of-unlawful-appropriation"
abbrev s248c_2 := "stgb.248c.2.1.attempt-punishable"
abbrev s248c_3 := "stgb.248c.3.1.sections-247-and-248a-apply-accordingly"
abbrev s248c_4s1 := "stgb.248c.4.1.intention-of-harming-another"
abbrev s248c_4s2 := "stgb.248c.4.2.prosecution-only-on-complaint"
abbrev s256_1 := "stgb.256.1.supervision-may-be-ordered-after-robbery-and-extortion"
abbrev s260_1_pun := "stgb.260.1.1.punishment-for-commercial-or-gang-handling"
abbrev s260_1n1 := "stgb.260.1.1.1.commercial-handling"
abbrev s260_1n2 := "stgb.260.1.1.2.as-a-member-of-a-gang-of-robbery-theft-or-handling"
abbrev s260_2 := "stgb.260.2.1.attempt-punishable"
abbrev s260a_1_pun := "stgb.260a.1.1.punishment-for-commercial-gang-handling"
abbrev s260a_1_band := "stgb.260a.1.1.as-a-member-of-a-gang-of-robbery-theft-or-handling"
abbrev s260a_1_comm := "stgb.260a.1.1.commits-the-handling-commercially"
abbrev s260a_2 := "stgb.260a.2.1.less-serious-cases"
abbrev s262_1 := "stgb.262.1.supervision-may-be-ordered-after-handling-and-laundering"

/-- Strafrahmen in Monaten Freiheitsstrafe, gegebenenfalls mit Geldstrafe. -/
def fiveYearsOrFine : Range := { maxMonths := 60, fineMaxRates := some 360 }
/-- § 248c Abs. 4: bis zu zwei Jahren oder Geldstrafe. -/
def twoYearsOrFine : Range := { maxMonths := 24, fineMaxRates := some 360 }
/-- §§ 244a Abs. 2, 260a Abs. 2: sechs Monate bis fünf Jahre. -/
def sixMonthsToFive : Range := { minMonths := 6, maxMonths := 60 }
/-- § 260 Abs. 1: sechs Monate bis zehn Jahre. -/
def sixMonthsToTen : Range := { minMonths := 6, maxMonths := 120 }
/-- §§ 244a Abs. 1, 260a Abs. 1: ein Jahr bis zehn Jahre. -/
def oneToTen : Range := { minMonths := 12, maxMonths := 120 }

/-- Vorschriften, bei deren Verurteilung eine Führungsaufsicht nach §§ 245, 256, 262 in Betracht kommt. -/
inductive Norm where
  | s242 | s243 | s244 | s244a | s246 | s249 | s250 | s251 | s252 | s253 | s255 | s257
  | s259 | s260 | s260a | s261
  deriving BEq, DecidableEq, Repr

structure Act where
  actor : String
  /-- Vorsatz hinsichtlich aller Merkmale der Tat. -/
  intent : Evidence := .unknown
  aims : Evidence := .unknown
  begun : Evidence := .unknown
  completed : Evidence := .unknown
  -- § 244a
  theft : Evidence := .unknown
  rule243 : Evidence := .unknown
  n1_244 : Evidence := .unknown
  n3_244 : Evidence := .unknown
  bandT : Evidence := .unknown
  cooperates : Evidence := .unknown
  /-- Minder schwerer Fall (Gesamtwürdigung). -/
  lesser : Evidence := .unknown
  -- §§ 245, 256, 262
  convictedOf : Option Norm := none
  sentenceMonths : Option Nat := none
  danger : Evidence := .unknown
  -- § 248c
  facility : Evidence := .unknown
  foreignEnergy : Evidence := .unknown
  withdraws : Evidence := .unknown
  wrongConductor : Evidence := .unknown
  appropriates : Evidence := .unknown
  unlawfulApprop : Evidence := .unknown
  harmAim : Evidence := .unknown
  relative : Evidence := .unknown
  lowValue : Evidence := .unknown
  applied : Evidence := .unknown
  publicInterest : Evidence := .unknown
  -- §§ 259 bis 260a
  stolen : Evidence := .unknown
  acquires : Evidence := .unknown
  sells : Evidence := .unknown
  enriches : Evidence := .unknown
  commercial : Evidence := .unknown
  bandH : Evidence := .unknown
  deriving Repr

private def f (label : String) (e : Evidence) (src : String) : Guard := Guard.fact label e [src]

def Act.vors (h : Act) (s : String) : Guard := f "Vorsatz" h.intent s
/-- Versuch: Tatentschluss, unmittelbares Ansetzen und festgestelltes Fehlen der Vollendung. -/
def Act.attemptOf (h : Act) (subject : Guard) (s : String) : Guard := .all [subject, h.vors s,
  f "Der Täter will die Tat begehen" h.aims s,
  f "Setzt nach seiner Vorstellung unmittelbar dazu an" h.begun s,
  .neg (f "Die Tat ist vollendet" h.completed s)]

-- § 244a
def Act.basis244a (h : Act) (s : String) : Guard := .any [
  f "Diebstahl unter den Voraussetzungen des § 243 Abs. 1 Satz 2" h.rule243 s,
  f "Fall des § 244 Abs. 1 Nr. 1 (Waffe, gefährliches Werkzeug oder Werkzeug oder Mittel gegen Widerstand)" h.n1_244 s,
  f "Fall des § 244 Abs. 1 Nr. 3 (Wohnungseinbruchdiebstahl)" h.n3_244 s]
def Act.band244a (h : Act) (s : String) : Guard :=
  f "Mitglied einer Bande, die sich zur fortgesetzten Begehung von Raub oder Diebstahl verbunden hat" h.bandT s
def Act.coop244a (h : Act) (s : String) : Guard := f "Unter Mitwirkung eines anderen Bandenmitglieds" h.cooperates s
def Act.abs1_244a (h : Act) (s : String) : Guard := .all [h.vors s, f "Diebstahl" h.theft s,
  h.basis244a s, h.band244a s, h.coop244a s]
def Act.abs2_244a (h : Act) (s : String) : Guard := .all [h.abs1_244a s, f "Minder schwerer Fall" h.lesser s]

-- §§ 245, 256, 262: Kann-Vorschriften, hier nur die Voraussetzungen des § 68 Abs. 1
def Act.supervision (h : Act) (norms : List Norm) (s : String) : Guard := .all [
  .check "Verurteilung wegen einer Tat nach den verzeichneten Vorschriften"
    (match h.convictedOf with | some n => norms.contains n | none => false),
  .check "Zeitige Freiheitsstrafe von mindestens sechs Monaten"
    (match h.sentenceMonths with | some m => decide (6 ≤ m) | none => false),
  f "Gefahr, dass er weitere Straftaten begehen wird" h.danger s]
def Act.may245 (h : Act) (s : String) : Guard := h.supervision [.s242, .s243, .s244, .s244a] s
def Act.may256 (h : Act) (s : String) : Guard := h.supervision [.s249, .s250, .s251, .s252, .s253, .s255] s
def Act.may262 (h : Act) (s : String) : Guard := h.supervision [.s259, .s260, .s260a, .s261] s

-- § 248c
def Act.conduct248c (h : Act) (s : String) : Guard := .all [h.vors s,
  f "Elektrische Anlage oder Einrichtung" h.facility s,
  f "Fremde elektrische Energie" h.foreignEnergy s,
  f "Entzieht die Energie mittels eines Leiters" h.withdraws s,
  f "Der Leiter ist zur ordnungsmäßigen Entnahme von Energie aus der Anlage oder Einrichtung nicht bestimmt" h.wrongConductor s]
def Act.apprAim (h : Act) (s : String) : Guard :=
  f "Absicht, die elektrische Energie sich oder einem Dritten zuzueignen" h.appropriates s
def Act.appr248c (h : Act) (s : String) : Guard := .all [h.apprAim s,
  f "Die beabsichtigte Zueignung ist rechtswidrig" h.unlawfulApprop s]
def Act.abs1_248c (h : Act) (s : String) : Guard := .all [h.conduct248c s, h.appr248c s]
def Act.att248c (h : Act) (s : String) : Guard := h.attemptOf (h.abs1_248c s) s
def Act.rel247 (h : Act) (s : String) : Guard :=
  f "Angehöriger, Vormund oder Betreuer verletzt oder häusliche Gemeinschaft (§ 247)" h.relative s
def Act.low248a (h : Act) (s : String) : Guard := f "Geringwertige Sache (§ 248a)" h.lowValue s
/-- §§ 247, 248a entsprechend: Antrag erforderlich und gestellt; bei Geringwertigkeit genügt das besondere öffentliche Interesse. -/
def Act.complaint248c (h : Act) (s : String) : Guard := .all [h.abs1_248c s,
  .any [h.rel247 s, h.low248a s],
  .any [.neg (h.rel247 s), f "Strafantrag liegt vor" h.applied s],
  .any [.neg (h.low248a s), .any [f "Strafantrag liegt vor" h.applied s,
    f "Die Strafverfolgungsbehörde hält wegen des besonderen öffentlichen Interesses ein Einschreiten von Amts wegen für geboten" h.publicInterest s]]]
/-- Absatz 4: Tat in Schädigungsabsicht, ohne Zueignungsabsicht (sonst Absatz 1). -/
def Act.abs4_248c (h : Act) (s : String) : Guard := .all [h.conduct248c s,
  f "Absicht, einem anderen rechtswidrig Schaden zuzufügen" h.harmAim s, .neg (h.apprAim s)]
def Act.complaint248c4 (h : Act) (s : String) : Guard := .all [h.abs4_248c s, f "Strafantrag liegt vor" h.applied s]

-- §§ 259, 260, 260a
def Act.handling (h : Act) (s : String) : Guard := .all [h.vors s,
  f "Sache, die ein anderer gestohlen oder sonst durch eine gegen fremdes Vermögen gerichtete rechtswidrige Tat erlangt hat" h.stolen s,
  .any [f "Kauft die Sache an oder verschafft sie sich oder einem Dritten" h.acquires s,
        f "Setzt die Sache ab oder hilft beim Absetzen" h.sells s],
  f "Um sich oder einen Dritten zu bereichern" h.enriches s]
def Act.n1_260 (h : Act) (s : String) : Guard := f "Gewerbsmäßig" h.commercial s
def Act.n2_260 (h : Act) (s : String) : Guard :=
  f "Mitglied einer Bande, die sich zur fortgesetzten Begehung von Raub, Diebstahl oder Hehlerei verbunden hat" h.bandH s
def Act.abs1_260 (h : Act) (s : String) : Guard := .all [h.handling s, .any [h.n1_260 s, h.n2_260 s]]
def Act.att260 (h : Act) (s : String) : Guard := h.attemptOf (h.abs1_260 s) s
def Act.abs1_260a (h : Act) (s : String) : Guard := .all [h.handling s, h.n2_260 s, h.n1_260 s]
def Act.abs2_260a (h : Act) (s : String) : Guard := .all [h.abs1_260a s, f "Minder schwerer Fall" h.lesser s]

def Act.findings (h : Act) : List (Branch String) :=
  let b := fun (id src : String) (out : String) (g : Guard) => (⟨id, [src], h.actor, out, g, none⟩ : Branch String)
  let t := fun (name : String) (r : Range) => s!"{name}: {r.text}"
  [b "stgb-244a-1-pun" s244a_1_pun (t "Schwerer Bandendiebstahl" oneToTen) (h.abs1_244a s244a_1_pun),
   b "stgb-244a-1-basis" s244a_1_basis ("Diebstahl unter den Voraussetzungen des § 243 Abs. 1 Satz 2 oder in den Fällen des § 244 Abs. 1 Nr. 1 oder 3") (h.basis244a s244a_1_basis),
   b "stgb-244a-1-band" s244a_1_band ("Mitglied einer Bande, die sich zu Raub oder Diebstahl verbunden hat") (h.band244a s244a_1_band),
   b "stgb-244a-1-coop" s244a_1_coop ("Unter Mitwirkung eines anderen Bandenmitglieds") (h.coop244a s244a_1_coop),
   b "stgb-244a-2" s244a_2 (t "Minder schwerer Fall des schweren Bandendiebstahls" sixMonthsToFive) (h.abs2_244a s244a_2),
   b "stgb-245-1" s245_1 ("Das Gericht kann Führungsaufsicht anordnen (Ermessen; hier nur die Voraussetzungen)") (h.may245 s245_1),
   b "stgb-248c-1-pun" s248c_1_pun (t "Entziehung elektrischer Energie" fiveYearsOrFine) (h.abs1_248c s248c_1_pun),
   b "stgb-248c-1-conduct" s248c_1_conduct ("Fremde elektrische Energie wird mittels eines nicht zur ordnungsmäßigen Entnahme bestimmten Leiters entzogen") (h.conduct248c s248c_1_conduct),
   b "stgb-248c-1-intent" s248c_1_intent ("Absicht rechtswidriger Zueignung der Energie") (h.appr248c s248c_1_intent),
   b "stgb-248c-2" s248c_2 ("Der Versuch der Entziehung elektrischer Energie ist strafbar") (h.att248c s248c_2),
   b "stgb-248c-3" s248c_3 ("Verfolgbar trotz Strafantragserfordernis nach § 247 oder § 248a") (h.complaint248c s248c_3),
   b "stgb-248c-4s1" s248c_4s1 (t "Entziehung elektrischer Energie in Schädigungsabsicht" twoYearsOrFine) (h.abs4_248c s248c_4s1),
   b "stgb-248c-4s2" s248c_4s2 ("Die Tat in Schädigungsabsicht ist nur mit Strafantrag verfolgbar; er liegt vor") (h.complaint248c4 s248c_4s2),
   b "stgb-256-1" s256_1 ("Das Gericht kann Führungsaufsicht anordnen (Ermessen; hier nur die Voraussetzungen)") (h.may256 s256_1),
   b "stgb-260-1-pun" s260_1_pun (t "Gewerbsmäßige Hehlerei oder Bandenhehlerei" sixMonthsToTen) (h.abs1_260 s260_1_pun),
   b "stgb-260-1n1" s260_1n1 ("Gewerbsmäßig") (h.n1_260 s260_1n1),
   b "stgb-260-1n2" s260_1n2 ("Mitglied einer Bande, die sich zu Raub, Diebstahl oder Hehlerei verbunden hat") (h.n2_260 s260_1n2),
   b "stgb-260-2" s260_2 ("Der Versuch der gewerbsmäßigen Hehlerei oder Bandenhehlerei ist strafbar") (h.att260 s260_2),
   b "stgb-260a-1-pun" s260a_1_pun (t "Gewerbsmäßige Bandenhehlerei" oneToTen) (h.abs1_260a s260a_1_pun),
   b "stgb-260a-1-band" s260a_1_band ("Mitglied einer Bande, die sich zu Raub, Diebstahl oder Hehlerei verbunden hat") (h.n2_260 s260a_1_band),
   b "stgb-260a-1-comm" s260a_1_comm ("Begeht die Hehlerei gewerbsmäßig") (h.n1_260 s260a_1_comm),
   b "stgb-260a-2" s260a_2 (t "Minder schwerer Fall der gewerbsmäßigen Bandenhehlerei" sixMonthsToFive) (h.abs2_260a s260a_2),
   b "stgb-262-1" s262_1 ("Das Gericht kann Führungsaufsicht anordnen (Ermessen; hier nur die Voraussetzungen)") (h.may262 s262_1)]

namespace Examples

def base : Act := { actor := "Anna Meier" }
/-- Diebstahl durch Einbruch (Regelbeispiel des § 243) als Bandenmitglied mit Mitwirkung eines anderen. -/
def bandTheft : Act := { base with
    intent := .yes, theft := .yes, rule243 := .yes, n1_244 := .no, n3_244 := .no,
    bandT := .yes, cooperates := .yes, lesser := .no }
def supTheft : Act := { base with convictedOf := some .s244a, sentenceMonths := some 12, danger := .yes }
def supRobbery : Act := { base with convictedOf := some .s250, sentenceMonths := some 36, danger := .yes }
def supHandling : Act := { base with convictedOf := some .s261, sentenceMonths := some 18, danger := .yes }
def energy : Act := { base with
    intent := .yes, aims := .yes, begun := .yes, completed := .yes,
    facility := .yes, foreignEnergy := .yes, withdraws := .yes, wrongConductor := .yes,
    appropriates := .yes, unlawfulApprop := .yes, harmAim := .no,
    relative := .no, lowValue := .no, applied := .no, publicInterest := .no }
def harm : Act := { energy with appropriates := .no, harmAim := .yes, applied := .yes }
def dealer : Act := { base with
    intent := .yes, aims := .yes, begun := .yes, completed := .yes,
    stolen := .yes, acquires := .yes, sells := .no, enriches := .yes,
    commercial := .yes, bandH := .no, lesser := .no }
def bandDealer : Act := { dealer with bandH := .yes }

theorem aggravated_gang_theft_needs_the_basic_aggravation_the_gang_and_a_cooperating_member :
    (bandTheft.abs1_244a s244a_1_pun).established ∧
    (bandTheft.basis244a s244a_1_basis).established ∧
    (bandTheft.band244a s244a_1_band).established ∧
    (bandTheft.coop244a s244a_1_coop).established ∧
    (({ bandTheft with rule243 := .no, n1_244 := .yes } : Act).basis244a s244a_1_basis).established ∧
    (({ bandTheft with rule243 := .no, n3_244 := .yes } : Act).abs1_244a s244a_1_pun).established ∧
    (({ bandTheft with rule243 := .no } : Act).abs1_244a s244a_1_pun).established == false ∧
    (({ bandTheft with rule243 := .unknown } : Act).basis244a s244a_1_basis).established == false ∧
    (({ bandTheft with bandT := .no } : Act).abs1_244a s244a_1_pun).established == false ∧
    (({ bandTheft with bandT := .unknown } : Act).band244a s244a_1_band).established == false ∧
    (({ bandTheft with cooperates := .no } : Act).abs1_244a s244a_1_pun).established == false ∧
    (({ bandTheft with theft := .no } : Act).abs1_244a s244a_1_pun).established == false ∧
    (({ bandTheft with intent := .no } : Act).abs1_244a s244a_1_pun).established == false ∧
    (({ bandTheft with intent := .unknown } : Act).abs1_244a s244a_1_pun).established == false ∧
    oneToTen.valid ∧ sixMonthsToFive.valid ∧
    (({ bandTheft with lesser := .yes } : Act).abs2_244a s244a_2).established ∧
    (bandTheft.abs2_244a s244a_2).established == false ∧
    (({ bandTheft with lesser := .yes, bandT := .no } : Act).abs2_244a s244a_2).established == false := by
  decide +kernel

theorem supervision_orders_need_a_listed_offence_six_months_and_a_danger_of_further_offences :
    (supTheft.may245 s245_1).established ∧
    (({ supTheft with convictedOf := some .s243 } : Act).may245 s245_1).established ∧
    (({ supTheft with convictedOf := some .s246 } : Act).may245 s245_1).established == false ∧
    (({ supTheft with sentenceMonths := some 5 } : Act).may245 s245_1).established == false ∧
    (({ supTheft with sentenceMonths := some 6 } : Act).may245 s245_1).established ∧
    (({ supTheft with sentenceMonths := none } : Act).may245 s245_1).established == false ∧
    (({ supTheft with danger := .no } : Act).may245 s245_1).established == false ∧
    (({ supTheft with danger := .unknown } : Act).may245 s245_1).established == false ∧
    (supRobbery.may256 s256_1).established ∧
    (({ supRobbery with convictedOf := some .s253 } : Act).may256 s256_1).established ∧
    (({ supRobbery with convictedOf := some .s244a } : Act).may256 s256_1).established == false ∧
    (({ supRobbery with sentenceMonths := some 4 } : Act).may256 s256_1).established == false ∧
    (({ supRobbery with danger := .disputed } : Act).may256 s256_1).established == false ∧
    (supHandling.may262 s262_1).established ∧
    (({ supHandling with convictedOf := some .s260a } : Act).may262 s262_1).established ∧
    (({ supHandling with convictedOf := some .s249 } : Act).may262 s262_1).established == false ∧
    (({ supHandling with sentenceMonths := some 5 } : Act).may262 s262_1).established == false ∧
    (({ supHandling with convictedOf := some .s244a } : Act).may245 s245_1).established := by
  decide +kernel

theorem withdrawing_electrical_energy_needs_foreign_energy_an_improper_conductor_and_the_intent_to_appropriate :
    (energy.abs1_248c s248c_1_pun).established ∧
    (energy.conduct248c s248c_1_conduct).established ∧
    (energy.appr248c s248c_1_intent).established ∧
    fiveYearsOrFine.valid ∧
    (({ energy with foreignEnergy := .no } : Act).abs1_248c s248c_1_pun).established == false ∧
    (({ energy with wrongConductor := .no } : Act).abs1_248c s248c_1_pun).established == false ∧
    (({ energy with facility := .no } : Act).abs1_248c s248c_1_pun).established == false ∧
    (({ energy with withdraws := .unknown } : Act).abs1_248c s248c_1_pun).established == false ∧
    (({ energy with appropriates := .no } : Act).abs1_248c s248c_1_pun).established == false ∧
    (({ energy with unlawfulApprop := .no } : Act).abs1_248c s248c_1_pun).established == false ∧
    (({ energy with intent := .no } : Act).abs1_248c s248c_1_pun).established == false ∧
    (({ energy with wrongConductor := .no } : Act).conduct248c s248c_1_conduct).established == false ∧
    (({ energy with unlawfulApprop := .unknown } : Act).appr248c s248c_1_intent).established == false := by
  decide +kernel

theorem attempt_complaint_requirements_and_harm_intent_of_electricity_withdrawal_need_their_own_features :
    (({ energy with completed := .no } : Act).att248c s248c_2).established ∧
    (energy.att248c s248c_2).established == false ∧
    (({ energy with completed := .no, aims := .no } : Act).att248c s248c_2).established == false ∧
    (({ energy with completed := .no, begun := .no } : Act).att248c s248c_2).established == false ∧
    (({ energy with completed := .no, appropriates := .no } : Act).att248c s248c_2).established == false ∧
    (({ energy with relative := .yes, applied := .yes } : Act).complaint248c s248c_3).established ∧
    (({ energy with relative := .yes, applied := .no, publicInterest := .yes } : Act).complaint248c s248c_3).established == false ∧
    (({ energy with lowValue := .yes, applied := .yes } : Act).complaint248c s248c_3).established ∧
    (({ energy with lowValue := .yes, applied := .no, publicInterest := .yes } : Act).complaint248c s248c_3).established ∧
    (({ energy with lowValue := .yes, applied := .no, publicInterest := .no } : Act).complaint248c s248c_3).established == false ∧
    (energy.complaint248c s248c_3).established == false ∧
    (harm.abs4_248c s248c_4s1).established ∧
    twoYearsOrFine.valid ∧
    (energy.abs4_248c s248c_4s1).established == false ∧
    (({ harm with appropriates := .yes } : Act).abs4_248c s248c_4s1).established == false ∧
    (({ harm with wrongConductor := .no } : Act).abs4_248c s248c_4s1).established == false ∧
    (harm.complaint248c4 s248c_4s2).established ∧
    (({ harm with applied := .no } : Act).complaint248c4 s248c_4s2).established == false ∧
    (({ harm with applied := .no, publicInterest := .yes } : Act).complaint248c4 s248c_4s2).established == false := by
  decide +kernel

theorem commercial_or_gang_handling_needs_the_handling_and_one_of_the_two_features :
    (dealer.abs1_260 s260_1_pun).established ∧
    (dealer.n1_260 s260_1n1).established ∧
    (dealer.n2_260 s260_1n2).established == false ∧
    (({ dealer with commercial := .no, bandH := .yes } : Act).abs1_260 s260_1_pun).established ∧
    (({ dealer with commercial := .no, bandH := .yes } : Act).n2_260 s260_1n2).established ∧
    (({ dealer with commercial := .no } : Act).abs1_260 s260_1_pun).established == false ∧
    (({ dealer with commercial := .unknown } : Act).abs1_260 s260_1_pun).established == false ∧
    (({ dealer with acquires := .no, sells := .yes } : Act).abs1_260 s260_1_pun).established ∧
    (({ dealer with acquires := .no } : Act).abs1_260 s260_1_pun).established == false ∧
    (({ dealer with stolen := .no } : Act).abs1_260 s260_1_pun).established == false ∧
    (({ dealer with enriches := .no } : Act).abs1_260 s260_1_pun).established == false ∧
    (({ dealer with intent := .no } : Act).abs1_260 s260_1_pun).established == false ∧
    sixMonthsToTen.valid ∧
    (({ dealer with completed := .no } : Act).att260 s260_2).established ∧
    (dealer.att260 s260_2).established == false ∧
    (({ dealer with completed := .no, aims := .no } : Act).att260 s260_2).established == false ∧
    (({ dealer with completed := .no, commercial := .no } : Act).att260 s260_2).established == false := by
  decide +kernel

theorem commercial_gang_handling_needs_both_features_and_less_serious_cases_a_judgment :
    (bandDealer.abs1_260a s260a_1_pun).established ∧
    (bandDealer.n2_260 s260a_1_band).established ∧
    (bandDealer.n1_260 s260a_1_comm).established ∧
    oneToTen.valid ∧ sixMonthsToFive.valid ∧
    (({ bandDealer with bandH := .no } : Act).abs1_260a s260a_1_pun).established == false ∧
    (({ bandDealer with commercial := .no } : Act).abs1_260a s260a_1_pun).established == false ∧
    (({ bandDealer with commercial := .unknown } : Act).abs1_260a s260a_1_pun).established == false ∧
    (({ bandDealer with stolen := .no } : Act).abs1_260a s260a_1_pun).established == false ∧
    (({ bandDealer with intent := .no } : Act).abs1_260a s260a_1_pun).established == false ∧
    (({ bandDealer with lesser := .yes } : Act).abs2_260a s260a_2).established ∧
    (bandDealer.abs2_260a s260a_2).established == false ∧
    (({ bandDealer with lesser := .yes, commercial := .no } : Act).abs2_260a s260a_2).established == false := by
  decide +kernel

private def demo (id description : String) (h : Act) : PackageCase :=
  ⟨"stgb-" ++ id, description, h.findings, none, [],
    ["Vorsatz und die jeweils geprüften Merkmale (Diebstahl, Bande, Gewerbsmäßigkeit, Bereicherungs- und Zueignungsabsicht, Strafantrag, Verurteilung, Gefahr weiterer Straftaten) sind festgestellt."]⟩

def cases : List PackageCase := [
  demo "244a-gang-burglary-theft" "Ein Bandenmitglied stiehlt unter Mitwirkung eines anderen Mitglieds durch Einbruch (Regelbeispiel des § 243)." (bandTheft),
  demo "244a-gang-theft-with-weapon" "Ein Bandenmitglied stiehlt mit einer Waffe unter Mitwirkung eines anderen Mitglieds." ({ bandTheft with rule243 := .no, n1_244 := .yes }),
  demo "244a-gang-dwelling-burglary" "Ein Bandenmitglied begeht mit einem anderen Mitglied einen Wohnungseinbruchdiebstahl." ({ bandTheft with rule243 := .no, n3_244 := .yes }),
  demo "244a-less-serious-case" "Minder schwerer Fall des schweren Bandendiebstahls." ({ bandTheft with lesser := .yes }),
  demo "244a-no-aggravation" "Weder ein Regelbeispiel des § 243 noch ein Fall des § 244 Abs. 1 Nr. 1 oder 3 liegt vor." ({ bandTheft with rule243 := .no }),
  demo "244a-not-a-gang-member" "Der Täter ist kein Mitglied einer solchen Bande." ({ bandTheft with bandT := .no }),
  demo "244a-no-cooperation" "Kein anderes Bandenmitglied wirkt mit." ({ bandTheft with cooperates := .no }),
  demo "244a-no-intent" "Der Täter handelt ohne Vorsatz." ({ bandTheft with intent := .no }),
  demo "244a-no-theft" "Es liegt kein Diebstahl vor." ({ bandTheft with theft := .no }),
  demo "244a-open-gang" "Ob eine Bande besteht, ist offen." ({ bandTheft with bandT := .unknown }),
  demo "245-supervision-after-aggravated-gang-theft" "Zwölf Monate Freiheitsstrafe wegen schweren Bandendiebstahls bei Gefahr weiterer Straftaten." (supTheft),
  demo "245-exactly-six-months" "Genau sechs Monate Freiheitsstrafe wegen Diebstahls." ({ supTheft with convictedOf := some .s242, sentenceMonths := some 6 }),
  demo "245-sentence-too-short" "Nur fünf Monate Freiheitsstrafe." ({ supTheft with sentenceMonths := some 5 }),
  demo "245-no-danger" "Es besteht keine Gefahr weiterer Straftaten." ({ supTheft with danger := .no }),
  demo "245-embezzlement-not-listed" "Die Verurteilung betrifft eine Unterschlagung (§ 246)." ({ supTheft with convictedOf := some .s246 }),
  demo "245-open-sentence" "Die Höhe der Strafe ist offen." ({ supTheft with sentenceMonths := none }),
  demo "248c-tapping-the-mains" "Der Täter zapft mit einem unzulässigen Kabel fremden Strom ab, um ihn für sich zu verbrauchen." (energy),
  demo "248c-intended-connection" "Der Leiter ist zur ordnungsmäßigen Entnahme bestimmt." ({ energy with wrongConductor := .no }),
  demo "248c-own-energy" "Die Energie ist nicht fremd." ({ energy with foreignEnergy := .no }),
  demo "248c-no-appropriation" "Der Täter will sich die Energie nicht zueignen." ({ energy with appropriates := .no }),
  demo "248c-appropriation-lawful" "Die beabsichtigte Zueignung ist nicht rechtswidrig." ({ energy with unlawfulApprop := .no }),
  demo "248c-no-intent" "Der Täter handelt ohne Vorsatz." ({ energy with intent := .no }),
  demo "248c-attempt" "Der Täter setzt zum Abzapfen an, vollendet es aber nicht." ({ energy with completed := .no }),
  demo "248c-attempt-without-resolve" "Der Täter wollte die Tat nicht begehen." ({ energy with completed := .no, aims := .no }),
  demo "248c-relative-with-complaint" "Verletzt ist ein Angehöriger, der Strafantrag liegt vor." ({ energy with relative := .yes, applied := .yes }),
  demo "248c-relative-without-complaint" "Verletzt ist ein Angehöriger, es fehlt der Strafantrag; öffentliches Interesse hilft nicht." ({ energy with relative := .yes, applied := .no, publicInterest := .yes }),
  demo "248c-low-value-with-complaint" "Geringwertige Energie, Strafantrag liegt vor." ({ energy with lowValue := .yes, applied := .yes }),
  demo "248c-low-value-public-interest" "Geringwertige Energie, kein Antrag, aber besonderes öffentliches Interesse." ({ energy with lowValue := .yes, applied := .no, publicInterest := .yes }),
  demo "248c-low-value-without-complaint" "Geringwertige Energie, weder Antrag noch öffentliches Interesse." ({ energy with lowValue := .yes, applied := .no, publicInterest := .no }),
  demo "248c-harm-intent-with-complaint" "Der Täter entzieht Energie in der Absicht, einem anderen zu schaden; der Antrag liegt vor." (harm),
  demo "248c-harm-intent-without-complaint" "Schädigungsabsicht, aber kein Strafantrag." ({ harm with applied := .no }),
  demo "248c-harm-and-appropriation" "Der Täter will sich die Energie auch zueignen." ({ harm with appropriates := .yes }),
  demo "256-supervision-after-robbery" "Drei Jahre Freiheitsstrafe wegen schweren Raubs bei Gefahr weiterer Straftaten." (supRobbery),
  demo "256-supervision-after-extortion" "Zwei Jahre Freiheitsstrafe wegen Erpressung." ({ supRobbery with convictedOf := some .s253, sentenceMonths := some 24 }),
  demo "256-sentence-too-short" "Nur vier Monate Freiheitsstrafe." ({ supRobbery with sentenceMonths := some 4 }),
  demo "256-theft-not-listed" "Die Verurteilung betrifft einen Diebstahl (§ 244a)." ({ supRobbery with convictedOf := some .s244a }),
  demo "256-open-danger" "Ob Gefahr weiterer Straftaten besteht, ist offen." ({ supRobbery with danger := .unknown }),
  demo "260-commercial-handling" "Der Täter kauft gewerbsmäßig gestohlene Sachen an, um sich zu bereichern." (dealer),
  demo "260-gang-handling" "Der Täter handelt als Mitglied einer Bande, nicht gewerbsmäßig." ({ dealer with commercial := .no, bandH := .yes }),
  demo "260-neither-commercial-nor-gang" "Weder gewerbsmäßig noch als Bandenmitglied." ({ dealer with commercial := .no }),
  demo "260-open-commercial" "Ob der Täter gewerbsmäßig handelt, ist offen." ({ dealer with commercial := .unknown }),
  demo "260-selling" "Der Täter setzt die gestohlene Sache für den Dieb ab." ({ dealer with acquires := .no, sells := .yes }),
  demo "260-no-enrichment" "Der Täter handelt ohne Bereicherungsabsicht." ({ dealer with enriches := .no }),
  demo "260-no-prior-offence" "Die Sache stammt aus keiner gegen fremdes Vermögen gerichteten Tat." ({ dealer with stolen := .no }),
  demo "260-attempt" "Der Täter setzt zum Ankauf an, vollendet ihn aber nicht." ({ dealer with completed := .no }),
  demo "260-attempt-without-resolve" "Der Täter wollte die Tat nicht begehen." ({ dealer with completed := .no, aims := .no }),
  demo "260a-commercial-gang-handling" "Ein Bandenmitglied begeht die Hehlerei gewerbsmäßig." (bandDealer),
  demo "260a-only-commercial" "Der Täter handelt gewerbsmäßig, aber nicht als Bandenmitglied." ({ bandDealer with bandH := .no }),
  demo "260a-only-gang" "Der Täter ist Bandenmitglied, handelt aber nicht gewerbsmäßig." ({ bandDealer with commercial := .no }),
  demo "260a-less-serious-case" "Minder schwerer Fall der gewerbsmäßigen Bandenhehlerei." ({ bandDealer with lesser := .yes }),
  demo "260a-no-handling" "Die Sache stammt aus keiner gegen fremdes Vermögen gerichteten Tat." ({ bandDealer with stolen := .no }),
  demo "262-supervision-after-laundering" "Achtzehn Monate Freiheitsstrafe wegen Geldwäsche bei Gefahr weiterer Straftaten." (supHandling),
  demo "262-supervision-after-gang-handling" "Drei Jahre Freiheitsstrafe wegen gewerbsmäßiger Bandenhehlerei." ({ supHandling with convictedOf := some .s260a, sentenceMonths := some 36 }),
  demo "262-robbery-not-listed" "Die Verurteilung betrifft einen Raub (§ 249)." ({ supHandling with convictedOf := some .s249 }),
  demo "262-sentence-too-short" "Nur fünf Monate Freiheitsstrafe." ({ supHandling with sentenceMonths := some 5 }),
  demo "262-no-danger" "Es besteht keine Gefahr weiterer Straftaten." ({ supHandling with danger := .no })
]

end Examples

def package : Package := ⟨"property-offences-two",
  "Schwerer Bandendiebstahl, Führungsaufsicht, Entziehung elektrischer Energie, gewerbsmäßige Hehlerei und gewerbsmäßige Bandenhehlerei nach §§ 244a, 245, 248c, 256, 260, 260a und 262 StGB",
  Examples.cases⟩

end GermanLegalLean.StGB.PropertyOffencesTwo
