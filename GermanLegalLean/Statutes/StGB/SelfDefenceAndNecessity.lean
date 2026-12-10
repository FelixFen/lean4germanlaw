import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.StGB.SelfDefenceAndNecessity

open BGB (Branch Package PackageCase)

abbrev commandedSource := "stgb.32.1.act-commanded-by-self-defence-is-not-unlawful"
abbrev selfDefenceSource := "stgb.32.2.necessary-defence-against-present-unlawful-attack"
abbrev excessSource := "stgb.33.1.excess-from-confusion-fear-or-terror-is-not-punished"
abbrev justifyingSource := "stgb.34.1.substantially-outweighing-interest-justifies"
abbrev adequateMeansSource := "stgb.34.2.act-must-be-adequate-means"
abbrev excusingSource := "stgb.35.1.1.excusing-necessity-for-life-limb-or-liberty"
abbrev acceptanceSource := "stgb.35.1.2.no-excuse-where-accepting-the-danger-is-reasonable"
abbrev mistakeSource := "stgb.35.2.1.only-avoidable-mistake-about-excusing-circumstances-is-punished"
abbrev mistakeMitigationSource := "stgb.35.2.2.mandatory-mitigation-after-avoidable-mistake"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]

structure Act where
  id : String
  actor : String
  deriving BEq, Repr

def Act.named (a : Act) : Guard :=
  .check "Tat und Täter sind bezeichnet" (!a.id.isEmpty && !a.actor.isEmpty)

def Act.subject (a : Act) : String := a.actor ++ " · " ++ a.id

/-! ## §§ 32, 33 Notwehr und Notwehrüberschreitung -/

structure SelfDefence where
  act : Act
  attack : Evidence := .unknown
  present : Evidence := .unknown
  unlawful : Evidence := .unknown
  defence : Evidence := .unknown
  necessary : Evidence := .unknown
  commanded : Evidence := .unknown
  deriving Repr

def SelfDefence.situation (s : SelfDefence) : Guard := .all [
  s.act.named,
  fact selfDefenceSource "Ein Angriff auf Rechtsgüter des Täters oder eines anderen liegt vor" s.attack,
  fact selfDefenceSource "Der Angriff ist gegenwärtig" s.present,
  fact selfDefenceSource "Der Angriff ist rechtswidrig" s.unlawful]

def SelfDefence.defending (s : SelfDefence) : Guard := .all [
  s.situation,
  fact selfDefenceSource "Die Tat ist Verteidigung, um den Angriff abzuwenden" s.defence]

def SelfDefence.selfDefence (s : SelfDefence) : Guard := .all [
  s.defending,
  fact selfDefenceSource "Die Verteidigung ist zur Abwendung des Angriffs erforderlich" s.necessary]

def SelfDefence.justified (s : SelfDefence) : Guard := .all [
  s.selfDefence,
  fact commandedSource "Die Tat ist durch Notwehr geboten" s.commanded]

structure Excess where
  defence : SelfDefence
  affect : Evidence := .unknown
  causedByAffect : Evidence := .unknown
  deriving Repr

/-- Erfasst ist das Überschreiten der Erforderlichkeit bei bestehender Notwehrlage. -/
def Excess.exceeds (e : Excess) : Guard := .all [
  e.defence.defending,
  .deny (fact selfDefenceSource "Die Verteidigung ist zur Abwendung des Angriffs erforderlich" e.defence.necessary)]

def Excess.notPunished (e : Excess) : Guard := .all [
  e.exceeds,
  fact excessSource "Der Täter handelt in Verwirrung, Furcht oder Schrecken" e.affect,
  fact excessSource "Die Überschreitung geschieht aus diesem Zustand" e.causedByAffect]

/-! ## § 34 Rechtfertigender Notstand -/

structure JustifyingNecessity where
  act : Act
  danger : Evidence := .unknown
  present : Evidence := .unknown
  notOtherwiseAvertable : Evidence := .unknown
  toAvert : Evidence := .unknown
  substantiallyOutweighs : Evidence := .unknown
  adequateMeans : Evidence := .unknown
  deriving Repr

def JustifyingNecessity.balance (n : JustifyingNecessity) : Guard := .all [
  n.act.named,
  fact justifyingSource "Eine Gefahr für ein Rechtsgut des Täters oder eines anderen besteht" n.danger,
  fact justifyingSource "Die Gefahr ist gegenwärtig" n.present,
  fact justifyingSource "Die Gefahr ist nicht anders abwendbar" n.notOtherwiseAvertable,
  fact justifyingSource "Der Täter handelt, um die Gefahr abzuwenden" n.toAvert,
  fact justifyingSource "Nach Abwägung überwiegt das geschützte Interesse das beeinträchtigte wesentlich"
    n.substantiallyOutweighs]

def JustifyingNecessity.justified (n : JustifyingNecessity) : Guard := .all [
  n.balance,
  fact adequateMeansSource "Die Tat ist ein angemessenes Mittel, die Gefahr abzuwenden" n.adequateMeans]

/-! ## § 35 Entschuldigender Notstand -/

structure ExcusingNecessity where
  act : Act
  unlawfulAct : Evidence := .unknown
  dangerToLifeLimbOrLiberty : Evidence := .unknown
  present : Evidence := .unknown
  notOtherwiseAvertable : Evidence := .unknown
  closePerson : Evidence := .unknown
  toAvert : Evidence := .unknown
  reasonableToAccept : Evidence := .unknown
  specialLegalRelationship : Evidence := .unknown
  deriving Repr

def ExcusingNecessity.situation (n : ExcusingNecessity) : Guard := .all [
  n.act.named,
  fact excusingSource "Der Täter begeht eine rechtswidrige Tat" n.unlawfulAct,
  fact excusingSource "Es besteht eine Gefahr für Leben, Leib oder Freiheit" n.dangerToLifeLimbOrLiberty,
  fact excusingSource "Die Gefahr ist gegenwärtig" n.present,
  fact excusingSource "Die Gefahr ist nicht anders abwendbar" n.notOtherwiseAvertable,
  fact excusingSource "Die Gefahr droht dem Täter, einem Angehörigen oder einer ihm nahestehenden Person"
    n.closePerson,
  fact excusingSource "Der Täter handelt, um die Gefahr abzuwenden" n.toAvert]

def ExcusingNecessity.acceptance (n : ExcusingNecessity) : Guard :=
  fact acceptanceSource "Dem Täter ist nach den Umständen zuzumuten, die Gefahr hinzunehmen" n.reasonableToAccept

def ExcusingNecessity.excused (n : ExcusingNecessity) : Guard := .all [n.situation, .deny n.acceptance]

def ExcusingNecessity.mitigationAvailable (n : ExcusingNecessity) : Guard := .all [
  n.situation, n.acceptance,
  .deny (fact acceptanceSource "Die Hinnahme ist mit Rücksicht auf ein besonderes Rechtsverhältnis zu erwarten"
    n.specialLegalRelationship)]

/-- `imagined` beschreibt die Umstände so, wie der Täter sie annahm. -/
structure PutativeNecessity where
  imagined : ExcusingNecessity
  mistaken : Evidence := .unknown
  avoidable : Evidence := .unknown
  deriving Repr

def PutativeNecessity.wouldExcuse (p : PutativeNecessity) : Guard := .all [
  p.imagined.excused,
  fact mistakeSource "Der Täter nimmt diese Umstände bei Begehung der Tat irrig an" p.mistaken]

def PutativeNecessity.notPunished (p : PutativeNecessity) : Guard := .all [
  p.wouldExcuse, .deny (fact mistakeSource "Der Täter konnte den Irrtum vermeiden" p.avoidable)]

def PutativeNecessity.punishedWithMitigation (p : PutativeNecessity) : Guard := .all [
  p.wouldExcuse, fact mistakeMitigationSource "Der Täter konnte den Irrtum vermeiden" p.avoidable]

/-! ## Fallbefunde -/

def SelfDefence.findings (s : SelfDefence) : List (Branch String) :=
  [⟨"stgb-32-justified", [commandedSource, selfDefenceSource], s.act.subject,
     "Die Tat ist durch Notwehr gerechtfertigt und nicht rechtswidrig", s.justified, none⟩]

def Excess.findings (e : Excess) : List (Branch String) :=
  e.defence.findings ++
  [⟨"stgb-33-not-punished", [excessSource], e.defence.act.subject,
     "Der Täter wird wegen Überschreitung der Notwehr aus Verwirrung, Furcht oder Schrecken nicht bestraft",
     e.notPunished, none⟩]

def JustifyingNecessity.findings (n : JustifyingNecessity) : List (Branch String) :=
  [⟨"stgb-34-justified", [justifyingSource, adequateMeansSource], n.act.subject,
     "Die Tat ist durch Notstand gerechtfertigt und nicht rechtswidrig", n.justified, none⟩]

def ExcusingNecessity.findings (n : ExcusingNecessity) : List (Branch String) :=
  [⟨"stgb-35-excused", [excusingSource, acceptanceSource], n.act.subject,
     "Der Täter handelt nach § 35 Abs. 1 ohne Schuld", n.excused, none⟩,
   ⟨"stgb-35-mitigation-available", [acceptanceSource], n.act.subject,
     "Die Strafe kann nach § 49 Abs. 1 gemildert werden", n.mitigationAvailable, none⟩]

def PutativeNecessity.findings (p : PutativeNecessity) : List (Branch String) :=
  [⟨"stgb-35-2-not-punished", [mistakeSource], p.imagined.act.subject,
     "Der Täter wird wegen unvermeidbaren Irrtums über entschuldigende Umstände nicht bestraft",
     p.notPunished, none⟩,
   ⟨"stgb-35-2-mandatory-mitigation", [mistakeSource, mistakeMitigationSource], p.imagined.act.subject,
     "Der Täter wird bestraft, die Strafe ist nach § 49 Abs. 1 zu mildern", p.punishedWithMitigation, none⟩]

namespace Examples

def punch : SelfDefence :=
  ⟨⟨"Faustschlag gegen Angreifer","Anna Berg"⟩,.yes,.yes,.yes,.yes,.yes,.yes⟩

def panickedKnife : Excess :=
  ⟨{ punch with act := ⟨"Messerstich gegen Angreifer","Anna Berg"⟩, necessary := .no }, .yes, .yes⟩

def brokenWindow : JustifyingNecessity :=
  ⟨⟨"Einschlagen einer Autoscheibe zur Rettung eines Hundes","Jonas Weber"⟩,.yes,.yes,.yes,.yes,.yes,.yes⟩

def flood : ExcusingNecessity :=
  ⟨⟨"Wegstoßen eines Dritten vom einzigen Rettungsboot","Mira Stein"⟩,.yes,.yes,.yes,.yes,.yes,.yes,.no,.no⟩

def firefighter : ExcusingNecessity :=
  { flood with act := ⟨"Verlassen eines Einsatzorts unter Gefahr","Paul Roth"⟩,
               reasonableToAccept := .yes, specialLegalRelationship := .yes }

def selfCaused : ExcusingNecessity :=
  { flood with act := ⟨"Wegstoßen nach selbst verursachter Kenterung","Lea Kurz"⟩,
               reasonableToAccept := .yes, specialLegalRelationship := .no }

def imaginedFlood : PutativeNecessity := ⟨flood,.yes,.no⟩

theorem present_unlawful_attack_and_necessary_commanded_defence_justify :
    punch.justified.established := by decide

theorem each_element_of_self_defence_is_required :
    ({ punch with present := .no } : SelfDefence).justified.established false ∧
    ({ punch with unlawful := .no } : SelfDefence).justified.established false ∧
    ({ punch with necessary := .no } : SelfDefence).justified.established false ∧
    ({ punch with commanded := .no } : SelfDefence).justified.established false := by decide

theorem open_necessity_leaves_self_defence_open :
    let open_ : SelfDefence := { punch with necessary := .unknown }
    !open_.justified.established ∧ !open_.justified.established false := by decide

theorem excess_from_fear_is_not_punished_but_remains_unlawful :
    panickedKnife.notPunished.established ∧ panickedKnife.defence.justified.established false := by decide

theorem excess_requires_affect_and_an_actual_excess :
    ({ panickedKnife with affect := .no } : Excess).notPunished.established false ∧
    ({ panickedKnife with defence := punch } : Excess).notPunished.established false ∧
    ({ panickedKnife with defence := { panickedKnife.defence with present := .no } } : Excess).notPunished.established false
    := by decide

theorem outweighing_interest_and_adequate_means_justify :
    brokenWindow.justified.established := by decide

theorem outweighing_interest_alone_does_not_justify :
    let inadequate : JustifyingNecessity := { brokenWindow with adequateMeans := .no }
    inadequate.balance.established ∧ inadequate.justified.established false ∧
    ({ brokenWindow with substantiallyOutweighs := .no } : JustifyingNecessity).justified.established false
    := by decide

theorem excusing_necessity_excuses_without_mitigation_branch :
    flood.excused.established ∧ flood.mitigationAvailable.established false := by decide

theorem excusing_necessity_covers_only_life_limb_liberty_and_close_persons :
    ({ flood with dangerToLifeLimbOrLiberty := .no } : ExcusingNecessity).excused.established false ∧
    ({ flood with closePerson := .no } : ExcusingNecessity).excused.established false := by decide

theorem special_legal_relationship_excludes_excuse_and_mitigation :
    firefighter.excused.established false ∧ firefighter.mitigationAvailable.established false := by decide

theorem self_caused_danger_excludes_excuse_but_allows_mitigation :
    selfCaused.excused.established false ∧ selfCaused.mitigationAvailable.established := by decide

theorem unavoidable_mistake_is_not_punished_avoidable_mistake_is_mitigated :
    let avoidable : PutativeNecessity := { imaginedFlood with avoidable := .yes }
    imaginedFlood.notPunished.established ∧ imaginedFlood.punishedWithMitigation.established false ∧
    avoidable.notPunished.established false ∧ avoidable.punishedWithMitigation.established := by decide

theorem mistake_about_non_excusing_circumstances_does_not_help :
    let p : PutativeNecessity := { imaginedFlood with imagined := selfCaused }
    p.notPunished.established false ∧ p.punishedWithMitigation.established false := by decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"stgb-" ++ id, description, findings, none, [],
    ["Tatbestand, Vorsatz und Irrtümer außerhalb des § 35 Abs. 2 sind nicht Teil des Pakets."]⟩

def cases : List PackageCase := [
  demo "32-self-defence" "Ein gegenwärtiger rechtswidriger Angriff wird durch einen erforderlichen und gebotenen Faustschlag abgewehrt."
    punch.findings,
  demo "32-not-present" "Der Angriff ist bereits beendet, als der Täter zuschlägt."
    (SelfDefence.findings { punch with present := .no }),
  demo "32-necessity-open" "Ob ein milderes gleich wirksames Mittel zur Verfügung stand, ist nicht festgestellt."
    (SelfDefence.findings { punch with necessary := .unknown }),
  demo "32-not-commanded" "Die erforderliche Verteidigung ist nach den Umständen nicht geboten."
    (SelfDefence.findings { punch with commanded := .no }),
  demo "33-excess-from-fear" "Aus Furcht verteidigt sich der Täter mit einem nicht erforderlichen Messerstich."
    panickedKnife.findings,
  demo "33-excess-from-anger" "Der Täter überschreitet die Erforderlichkeit aus Wut, nicht aus Verwirrung, Furcht oder Schrecken."
    (Excess.findings { panickedKnife with affect := .no }),
  demo "34-justified" "Zur Rettung eines Hundes aus einem überhitzten Auto wird die Scheibe eingeschlagen."
    brokenWindow.findings,
  demo "34-inadequate-means" "Das geschützte Interesse überwiegt wesentlich, die Tat ist aber kein angemessenes Mittel."
    (JustifyingNecessity.findings { brokenWindow with adequateMeans := .no }),
  demo "34-otherwise-avertable" "Die Gefahr hätte sich auf andere Weise abwenden lassen."
    (JustifyingNecessity.findings { brokenWindow with notOtherwiseAvertable := .no }),
  demo "35-excused" "Um das eigene Leben zu retten, stößt die Täterin einen Dritten vom einzigen Rettungsboot."
    flood.findings,
  demo "35-property-only" "Die Gefahr droht nur dem Eigentum der Täterin."
    (ExcusingNecessity.findings { flood with dangerToLifeLimbOrLiberty := .no }),
  demo "35-special-relationship" "Ein Feuerwehrmann hat die Gefahr aufgrund seines Dienstverhältnisses hinzunehmen."
    firefighter.findings,
  demo "35-self-caused" "Die Täterin hat die Gefahr selbst verursacht und hätte sie hinnehmen müssen."
    selfCaused.findings,
  demo "35-2-unavoidable-mistake" "Die Täterin nimmt eine Rettungslage unvermeidbar irrig an."
    imaginedFlood.findings,
  demo "35-2-avoidable-mistake" "Die Täterin hätte bei gebotener Prüfung erkannt, dass keine Gefahr bestand."
    (PutativeNecessity.findings { imaginedFlood with avoidable := .yes })
]

end Examples

def package : Package := ⟨"self-defence-and-necessity","Notwehr und Notstand nach §§ 32–35 StGB",Examples.cases⟩

end GermanLegalLean.StGB.SelfDefenceAndNecessity
