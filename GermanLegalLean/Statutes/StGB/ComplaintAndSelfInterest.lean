import GermanLegalLean.Statutes.StGB.Mitigation

namespace GermanLegalLean.StGB.ComplaintAndSelfInterest

open BGB (Branch Package PackageCase)

abbrev s77a_1 := "stgb.77a.1.1.supervisor-at-the-time-of-the-act-may-file"
abbrev s77a_2s1 := "stgb.77a.2.1.judicial-supervisor-for-professional-judges"
abbrev s77a_2s2 := "stgb.77a.2.2.disciplinary-superior-of-soldiers"
abbrev s77a_3s1 := "stgb.77a.3.1.agency-may-file-without-a-superior"
abbrev s77a_3s2 := "stgb.77a.3.2.supervisory-authority-for-the-head-of-the-agency"
abbrev s77a_4 := "stgb.77a.4.1.government-for-its-members"
abbrev s77c_1 := "stgb.77c.1.right-to-file-lapses-with-the-last-word"
abbrev s77c_2 := "stgb.77c.2.complaint-possible-despite-expired-period"
abbrev s77e_1 := "stgb.77e.1.sections-77-and-77d-apply-accordingly"
abbrev s294_1 := "stgb.294.1.prosecution-only-on-complaint"
abbrev s295_1 := "stgb.295.1.hunting-and-fishing-gear-and-animals-may-be-confiscated"
abbrev s295_2 := "stgb.295.2.section-74a-applies"

/-- Stellung des Betroffenen in § 77a. -/
inductive Position where
  | official | judge | soldier | agencyHead | federalMinister | stateMinister
  deriving BEq, DecidableEq, Repr
/-- Wer den Antrag stellt (§ 77a). -/
inductive Claimant where
  | superior | agency | supervisoryAuthority | federalGovernment | stateGovernment
  deriving BEq, DecidableEq, Repr
/-- Gegenstand der Einziehung nach § 295 Satz 1. -/
inductive Item where
  | huntingGear | fishingGear | dog | otherAnimal
  deriving BEq, DecidableEq, Repr

structure Act where
  actor : String
  -- § 77a
  position : Option Position := none
  claimant : Option Claimant := none
  servant : Evidence := .unknown
  needsSuperior : Evidence := .unknown
  subordinate : Evidence := .unknown
  judicialSupervision : Evidence := .unknown
  disciplinary : Evidence := .unknown
  noSuperior : Evidence := .unknown
  workedFor : Evidence := .unknown
  -- § 77c (Tage als Zählung, hier nur verglichen)
  recip : Evidence := .unknown
  otherFiled : Evidence := .unknown
  ownFiledDay : Option Nat := none
  lastWordDay : Option Nat := none
  -- § 77e
  needsAuth : Evidence := .unknown
  authGiven : Evidence := .unknown
  authEntitled : Evidence := .unknown
  withdrawnDay : Option Nat := none
  finalDay : Option Nat := none
  renewed : Evidence := .unknown
  -- §§ 294, 295
  s292_1 : Evidence := .unknown
  s292_2 : Evidence := .unknown
  s293 : Evidence := .unknown
  relative : Evidence := .unknown
  limitedPlace : Evidence := .unknown
  injuredFiled : Evidence := .unknown
  itemKind : Option Item := none
  carried : Evidence := .unknown
  thirdParty : Evidence := .unknown
  negligent : Evidence := .unknown
  reprehensible : Evidence := .unknown
  deriving Repr

private def f (label : String) (e : Evidence) (src : String) : Guard := Guard.fact label e [src]

-- § 77a
def Act.ofServant (h : Act) (s : String) : Guard := .all [
  f "Tat von einem Amtsträger, einem für den öffentlichen Dienst besonders Verpflichteten oder einem Soldaten oder gegen ihn begangen" h.servant s,
  f "Die Tat ist nur auf Antrag des Dienstvorgesetzten verfolgbar" h.needsSuperior s]
def Act.pos (h : Act) (label : String) (ps : List Position) : Guard :=
  .check label (match h.position with | some p => ps.contains p | none => false)
def Act.by (h : Act) (label : String) (c : Claimant) : Guard :=
  .check label (match h.claimant with | some x => x == c | none => false)
def Act.abs1_77a (h : Act) (s : String) : Guard := .all [h.ofServant s,
  h.pos "Der Betreffende ist Amtsträger, besonders Verpflichteter, Richter oder Soldat" [.official, .judge, .soldier],
  h.by "Der Antragsteller ist der Dienstvorgesetzte" .superior,
  f "Der Betreffende war dem Antragsteller zur Zeit der Tat unterstellt" h.subordinate s]
def Act.abs2s1_77a (h : Act) (s : String) : Guard := .all [h.abs1_77a s,
  h.pos "Der Betreffende ist Berufsrichter" [.judge],
  f "Der Antragsteller führt die Dienstaufsicht über den Richter" h.judicialSupervision s]
def Act.abs2s2_77a (h : Act) (s : String) : Guard := .all [h.abs1_77a s,
  h.pos "Der Betreffende ist Soldat" [.soldier],
  f "Der Antragsteller ist Disziplinarvorgesetzter" h.disciplinary s]
def Act.noSup (h : Act) (s : String) : Guard :=
  f "Der Betreffende hat keinen Dienstvorgesetzten und hatte keinen" h.noSuperior s
def Act.abs3s1_77a (h : Act) (s : String) : Guard := .all [h.ofServant s, h.noSup s,
  h.pos "Der Betreffende ist Amtsträger oder besonders Verpflichteter" [.official],
  h.by "Der Antragsteller ist die Dienststelle" .agency,
  f "Die Dienststelle ist die, für die er tätig war" h.workedFor s]
def Act.abs3s2_77a (h : Act) (s : String) : Guard := .all [h.ofServant s, h.noSup s,
  h.pos "Der Betreffende leitet die Dienststelle selbst" [.agencyHead],
  h.by "Der Antragsteller ist die staatliche Aufsichtsbehörde" .supervisoryAuthority]
def Act.abs4_77a (h : Act) (s : String) : Guard := .all [h.ofServant s, .any [
  .all [h.pos "Der Betreffende ist Mitglied der Bundesregierung" [.federalMinister],
        h.by "Der Antragsteller ist die Bundesregierung" .federalGovernment],
  .all [h.pos "Der Betreffende ist Mitglied einer Landesregierung" [.stateMinister],
        h.by "Der Antragsteller ist die Landesregierung" .stateGovernment]]]

-- § 77c
def Act.pair77c (h : Act) (s : String) : Guard := .all [
  f "Wechselseitig begangene, zusammenhängende, nur auf Antrag verfolgbare Taten" h.recip s,
  f "Ein Berechtigter hat die Strafverfolgung des anderen beantragt" h.otherFiled s]
/-- Satz 1: Das erste Rechtszug ist mit dem letzten Wort beendet, ohne dass der andere bis dahin den Antrag gestellt hat. -/
def Act.lapsed77c (h : Act) (s : String) : Guard := .all [h.pair77c s,
  .check "Das letzte Wort im ersten Rechtszug ist beendet" h.lastWordDay.isSome,
  .check "Der andere hat seinen Antrag nicht bis zur Beendigung des letzten Wortes gestellt"
    (match h.lastWordDay, h.ownFiledDay with
     | some l, some d => decide (l < d)
     | some _, none => true
     | none, _ => false)]
/-- Satz 2: Antrag bis zur Beendigung des letzten Wortes, auch wenn die Antragsfrist schon verstrichen ist. -/
def Act.late77c (h : Act) (s : String) : Guard := .all [h.pair77c s,
  .check "Der andere stellt seinen Antrag spätestens bis zur Beendigung des letzten Wortes"
    (match h.ownFiledDay, h.lastWordDay with
     | some d, some l => decide (d ≤ l)
     | some _, none => true
     | none, _ => false)]

-- § 77e
def Act.withdrawn (h : Act) : Bool :=
  match h.withdrawnDay, h.finalDay with
  | some w, some r => decide (w ≤ r)
  | some _, none => true
  | none, _ => false
def Act.prosecutable77e (h : Act) (s : String) : Guard := .all [
  f "Die Tat ist nur mit Ermächtigung oder auf Strafverlangen verfolgbar" h.needsAuth s,
  f "Die Ermächtigung ist erteilt oder das Strafverlangen gestellt" h.authGiven s,
  f "Von einem Berechtigten (§ 77 entsprechend)" h.authEntitled s,
  .neg (.check "Zurücknahme bis zum rechtskräftigen Abschluss (§ 77d entsprechend)" h.withdrawn),
  .neg (f "Nach der Zurücknahme erneut erteilt oder gestellt" h.renewed s)]

-- § 294
def Act.complaint294 (h : Act) (s : String) : Guard := .all [
  .any [f "Jagdwilderei nach § 292 Abs. 1" h.s292_1 s, f "Fischwilderei nach § 293" h.s293 s],
  .any [f "Von einem Angehörigen begangen" h.relative s,
        f "An einem Ort begangen, wo der Täter die Jagd oder die Fischerei in beschränktem Umfang ausüben durfte" h.limitedPlace s],
  f "Der Verletzte hat Strafantrag gestellt" h.injuredFiled s]

-- § 295
def Act.may295 (h : Act) (s : String) : Guard := .all [
  .any [f "Jagdwilderei nach § 292 Abs. 1" h.s292_1 s, f "Besonders schwerer Fall der Jagdwilderei nach § 292 Abs. 2" h.s292_2 s,
        f "Fischwilderei nach § 293" h.s293 s],
  .check "Gegenstand ist ein Jagd- oder Fischereigerät, ein Hund oder ein anderes Tier" h.itemKind.isSome,
  f "Vom Täter oder Teilnehmer bei der Tat mitgeführt oder verwendet" h.carried s]
def Act.third295 (h : Act) (s : String) : Guard := .all [h.may295 s,
  f "Der Gegenstand gehört einem Dritten" h.thirdParty s,
  .any [f "Der Dritte hat mindestens leichtfertig zur Verwendung als Tatmittel beigetragen" h.negligent s,
        f "Der Dritte hat den Gegenstand in Kenntnis der Umstände in verwerflicher Weise erworben" h.reprehensible s]]

def Act.findings (h : Act) : List (Branch String) :=
  let b := fun (id src : String) (out : String) (g : Guard) => (⟨id, [src], h.actor, out, g, none⟩ : Branch String)
  [b "stgb-77a-1" s77a_1 "Der Dienstvorgesetzte, dem der Betreffende zur Zeit der Tat unterstellt war, ist antragsberechtigt" (h.abs1_77a s77a_1),
   b "stgb-77a-2s1" s77a_2s1 "Bei Berufsrichtern ist antragsberechtigt, wer die Dienstaufsicht führt" (h.abs2s1_77a s77a_2s1),
   b "stgb-77a-2s2" s77a_2s2 "Bei Soldaten ist Dienstvorgesetzter der Disziplinarvorgesetzte" (h.abs2s2_77a s77a_2s2),
   b "stgb-77a-3s1" s77a_3s1 "Ohne Dienstvorgesetzten kann die Dienststelle den Antrag stellen" (h.abs3s1_77a s77a_3s1),
   b "stgb-77a-3s2" s77a_3s2 "Leitet der Betreffende die Dienststelle selbst, ist die staatliche Aufsichtsbehörde antragsberechtigt" (h.abs3s2_77a s77a_3s2),
   b "stgb-77a-4" s77a_4 "Die Regierung ist für ihre Mitglieder antragsberechtigt" (h.abs4_77a s77a_4),
   b "stgb-77c-1" s77c_1 "Das Antragsrecht des anderen erlischt mit der Beendigung des letzten Wortes im ersten Rechtszug" (h.lapsed77c s77c_1),
   b "stgb-77c-2" s77c_2 "Der Antrag kann noch bis zur Beendigung des letzten Wortes gestellt werden, auch nach verstrichener Antragsfrist" (h.late77c s77c_2),
   b "stgb-77e-1" s77e_1 "Die Tat ist mit Ermächtigung oder auf Strafverlangen verfolgbar; §§ 77 und 77d gelten entsprechend" (h.prosecutable77e s77e_1),
   b "stgb-294-1" s294_1 "Die Tat wird nur auf Antrag des Verletzten verfolgt; der Antrag liegt vor" (h.complaint294 s294_1),
   b "stgb-295-1" s295_1 "Das Gericht kann den Gegenstand einziehen (Ermessen; hier nur die Voraussetzungen)" (h.may295 s295_1),
   b "stgb-295-2" s295_2 "Die Einziehung ist nach § 74a auch bei einem Dritten möglich (Ermessen; hier nur die Voraussetzungen)" (h.third295 s295_2)]

namespace Examples

def base : Act := { actor := "Anna Meier" }
def clerk : Act := { base with
    position := some .official, claimant := some .superior,
    servant := .yes, needsSuperior := .yes, subordinate := .yes, judicialSupervision := .no, disciplinary := .no }
def judge : Act := { clerk with position := some .judge, judicialSupervision := .yes }
def soldier : Act := { clerk with position := some .soldier, disciplinary := .yes }
def orphan : Act := { clerk with claimant := some .agency, subordinate := .no, noSuperior := .yes, workedFor := .yes }
def chief : Act := { orphan with position := some .agencyHead, claimant := some .supervisoryAuthority }
def federal : Act := { clerk with position := some .federalMinister, claimant := some .federalGovernment }
def state : Act := { clerk with position := some .stateMinister, claimant := some .stateGovernment }
def recip : Act := { base with recip := .yes, otherFiled := .yes, ownFiledDay := some 40, lastWordDay := some 90 }
def auth : Act := { base with needsAuth := .yes, authGiven := .yes, authEntitled := .yes, renewed := .no }
def poach : Act := { base with s292_1 := .yes, s292_2 := .no, s293 := .no, relative := .yes, limitedPlace := .no, injuredFiled := .yes }
def gear : Act := { base with
    s292_1 := .yes, s292_2 := .no, s293 := .no, itemKind := some .huntingGear,
    carried := .yes, thirdParty := .no, negligent := .no, reprehensible := .no }

theorem supervisor_complaints_follow_the_position_the_claimant_and_the_subordination :
    (clerk.abs1_77a s77a_1).established ∧
    (judge.abs1_77a s77a_1).established ∧
    (({ clerk with claimant := some .agency } : Act).abs1_77a s77a_1).established == false ∧
    (({ clerk with claimant := none } : Act).abs1_77a s77a_1).established == false ∧
    (({ clerk with subordinate := .no } : Act).abs1_77a s77a_1).established == false ∧
    (({ clerk with needsSuperior := .no } : Act).abs1_77a s77a_1).established == false ∧
    (({ clerk with servant := .unknown } : Act).abs1_77a s77a_1).established == false ∧
    (({ clerk with position := some .agencyHead } : Act).abs1_77a s77a_1).established == false ∧
    (judge.abs2s1_77a s77a_2s1).established ∧
    (({ judge with judicialSupervision := .no } : Act).abs2s1_77a s77a_2s1).established == false ∧
    (({ clerk with judicialSupervision := .yes } : Act).abs2s1_77a s77a_2s1).established == false ∧
    (soldier.abs2s2_77a s77a_2s2).established ∧
    (({ soldier with disciplinary := .no } : Act).abs2s2_77a s77a_2s2).established == false ∧
    (({ soldier with claimant := some .agency } : Act).abs2s2_77a s77a_2s2).established == false ∧
    (({ soldier with disciplinary := .unknown } : Act).abs2s2_77a s77a_2s2).established == false := by
  decide +kernel

theorem agency_and_government_complaints_need_the_missing_superior_and_the_right_body :
    (orphan.abs3s1_77a s77a_3s1).established ∧
    (({ orphan with noSuperior := .no } : Act).abs3s1_77a s77a_3s1).established == false ∧
    (({ orphan with workedFor := .no } : Act).abs3s1_77a s77a_3s1).established == false ∧
    (({ orphan with claimant := some .supervisoryAuthority } : Act).abs3s1_77a s77a_3s1).established == false ∧
    (({ orphan with position := some .agencyHead } : Act).abs3s1_77a s77a_3s1).established == false ∧
    (chief.abs3s2_77a s77a_3s2).established ∧
    (({ chief with claimant := some .agency } : Act).abs3s2_77a s77a_3s2).established == false ∧
    (({ chief with position := some .official } : Act).abs3s2_77a s77a_3s2).established == false ∧
    (({ chief with noSuperior := .unknown } : Act).abs3s2_77a s77a_3s2).established == false ∧
    (federal.abs4_77a s77a_4).established ∧
    (state.abs4_77a s77a_4).established ∧
    (({ federal with claimant := some .stateGovernment } : Act).abs4_77a s77a_4).established == false ∧
    (({ state with claimant := some .federalGovernment } : Act).abs4_77a s77a_4).established == false ∧
    (({ federal with needsSuperior := .no } : Act).abs4_77a s77a_4).established == false := by
  decide +kernel

theorem the_right_to_file_in_mutual_offences_lapses_with_the_last_word_unless_filed_by_then :
    (({ recip with ownFiledDay := none } : Act).lapsed77c s77c_1).established ∧
    (({ recip with ownFiledDay := some 91 } : Act).lapsed77c s77c_1).established ∧
    (recip.lapsed77c s77c_1).established == false ∧
    (({ recip with ownFiledDay := some 90 } : Act).lapsed77c s77c_1).established == false ∧
    (({ recip with ownFiledDay := none, lastWordDay := none } : Act).lapsed77c s77c_1).established == false ∧
    (({ recip with ownFiledDay := none, recip := .no } : Act).lapsed77c s77c_1).established == false ∧
    (({ recip with ownFiledDay := none, otherFiled := .no } : Act).lapsed77c s77c_1).established == false ∧
    (recip.late77c s77c_2).established ∧
    (({ recip with ownFiledDay := some 90 } : Act).late77c s77c_2).established ∧
    (({ recip with ownFiledDay := some 20, lastWordDay := none } : Act).late77c s77c_2).established ∧
    (({ recip with ownFiledDay := some 91 } : Act).late77c s77c_2).established == false ∧
    (({ recip with ownFiledDay := none } : Act).late77c s77c_2).established == false ∧
    (({ recip with recip := .unknown } : Act).late77c s77c_2).established == false ∧
    (({ recip with otherFiled := .no } : Act).late77c s77c_2).established == false := by
  decide +kernel

theorem authorisation_and_request_for_prosecution_work_like_a_complaint_with_withdrawal_until_finality :
    (auth.prosecutable77e s77e_1).established ∧
    (({ auth with withdrawnDay := some 12, finalDay := some 10 } : Act).prosecutable77e s77e_1).established ∧
    (({ auth with withdrawnDay := some 5, finalDay := some 10 } : Act).prosecutable77e s77e_1).established == false ∧
    (({ auth with withdrawnDay := some 10, finalDay := some 10 } : Act).prosecutable77e s77e_1).established == false ∧
    (({ auth with withdrawnDay := some 5, finalDay := none } : Act).prosecutable77e s77e_1).established == false ∧
    (({ auth with withdrawnDay := some 5, finalDay := none, renewed := .yes } : Act).prosecutable77e s77e_1).established == false ∧
    (({ auth with renewed := .unknown } : Act).prosecutable77e s77e_1).established == false ∧
    (({ auth with authGiven := .no } : Act).prosecutable77e s77e_1).established == false ∧
    (({ auth with authEntitled := .no } : Act).prosecutable77e s77e_1).established == false ∧
    (({ auth with needsAuth := .no } : Act).prosecutable77e s77e_1).established == false ∧
    (({ auth with authGiven := .unknown } : Act).prosecutable77e s77e_1).established == false := by
  decide +kernel

theorem poaching_needs_a_complaint_in_the_family_or_limited_hunting_case_and_confiscation_the_gear_used :
    (poach.complaint294 s294_1).established ∧
    (({ poach with relative := .no, limitedPlace := .yes } : Act).complaint294 s294_1).established ∧
    (({ poach with s292_1 := .no, s293 := .yes } : Act).complaint294 s294_1).established ∧
    (({ poach with injuredFiled := .no } : Act).complaint294 s294_1).established == false ∧
    (({ poach with injuredFiled := .unknown } : Act).complaint294 s294_1).established == false ∧
    (({ poach with relative := .no } : Act).complaint294 s294_1).established == false ∧
    (({ poach with s292_1 := .no } : Act).complaint294 s294_1).established == false ∧
    (gear.may295 s295_1).established ∧
    (({ gear with s292_1 := .no, s292_2 := .yes, itemKind := some .dog } : Act).may295 s295_1).established ∧
    (({ gear with s292_1 := .no, s293 := .yes, itemKind := some .fishingGear } : Act).may295 s295_1).established ∧
    (({ gear with itemKind := none } : Act).may295 s295_1).established == false ∧
    (({ gear with carried := .no } : Act).may295 s295_1).established == false ∧
    (({ gear with s292_1 := .no } : Act).may295 s295_1).established == false ∧
    (gear.third295 s295_2).established == false ∧
    (({ gear with thirdParty := .yes, negligent := .yes } : Act).third295 s295_2).established ∧
    (({ gear with thirdParty := .yes, reprehensible := .yes } : Act).third295 s295_2).established ∧
    (({ gear with thirdParty := .yes } : Act).third295 s295_2).established == false ∧
    (({ gear with thirdParty := .yes, negligent := .yes, carried := .no } : Act).third295 s295_2).established == false := by
  decide +kernel

private def demo (id description : String) (h : Act) : PackageCase :=
  ⟨"stgb-" ++ id, description, h.findings, none, [],
    ["Die jeweils geprüften Merkmale (Stellung des Betroffenen, Antragsteller, Zählung der Tage, Ermächtigung, Antragsdelikt, Gegenstand) sind festgestellt."]⟩

def cases : List PackageCase := [
  demo "77a-clerk-and-superior" "Ein Amtsträger wird von dem Dienstvorgesetzten angezeigt, dem er zur Tatzeit unterstellt war." (clerk),
  demo "77a-wrong-claimant" "Antragsteller ist nicht der Dienstvorgesetzte." ({ clerk with claimant := some .agency }),
  demo "77a-not-subordinate" "Der Betreffende war dem Antragsteller zur Tatzeit nicht unterstellt." ({ clerk with subordinate := .no }),
  demo "77a-no-superior-complaint-offence" "Die Tat ist nicht auf Antrag des Dienstvorgesetzten verfolgbar." ({ clerk with needsSuperior := .no }),
  demo "77a-judge-with-supervision" "Der Antrag wird von dem gestellt, der die Dienstaufsicht über den Berufsrichter führt." (judge),
  demo "77a-judge-without-supervision" "Der Antragsteller führt nicht die Dienstaufsicht über den Richter." ({ judge with judicialSupervision := .no }),
  demo "77a-soldier-disciplinary-superior" "Der Antrag kommt vom Disziplinarvorgesetzten des Soldaten." (soldier),
  demo "77a-soldier-not-disciplinary-superior" "Der Antragsteller ist nicht Disziplinarvorgesetzter." ({ soldier with disciplinary := .no }),
  demo "77a-agency-without-superior" "Der Betreffende hat keinen Dienstvorgesetzten; die Dienststelle, für die er tätig war, stellt den Antrag." (orphan),
  demo "77a-agency-has-a-superior" "Der Betreffende hat doch einen Dienstvorgesetzten." ({ orphan with noSuperior := .no }),
  demo "77a-other-agency" "Der Antrag kommt nicht von der Dienststelle, für die er tätig war." ({ orphan with workedFor := .no }),
  demo "77a-head-of-agency" "Der Betreffende leitet die Dienststelle selbst; die staatliche Aufsichtsbehörde stellt den Antrag." (chief),
  demo "77a-head-claimed-by-agency" "Den Antrag stellt die Dienststelle statt der Aufsichtsbehörde." ({ chief with claimant := some .agency }),
  demo "77a-federal-minister" "Ein Mitglied der Bundesregierung; die Bundesregierung stellt den Antrag." (federal),
  demo "77a-state-minister" "Ein Mitglied einer Landesregierung; die Landesregierung stellt den Antrag." (state),
  demo "77a-minister-wrong-government" "Den Antrag für das Mitglied der Bundesregierung stellt die Landesregierung." ({ federal with claimant := some .stateGovernment }),
  demo "77c-complaint-filed-before-the-last-word" "Der andere stellt am 40. Tag den Antrag; das letzte Wort ist am 90. Tag." (recip),
  demo "77c-complaint-on-the-day-of-the-last-word" "Der andere stellt den Antrag am Tag des letzten Wortes." ({ recip with ownFiledDay := some 90 }),
  demo "77c-no-complaint-by-the-last-word" "Der andere hat bis zum letzten Wort keinen Antrag gestellt." ({ recip with ownFiledDay := none }),
  demo "77c-complaint-after-the-last-word" "Der andere stellt den Antrag erst am 91. Tag." ({ recip with ownFiledDay := some 91 }),
  demo "77c-trial-not-concluded" "Das erste Rechtszug dauert an; der andere hat noch keinen Antrag gestellt." ({ recip with ownFiledDay := none, lastWordDay := none }),
  demo "77c-not-mutual" "Die Taten sind nicht wechselseitig begangen." ({ recip with recip := .no }),
  demo "77c-no-first-complaint" "Kein Berechtigter hat die Strafverfolgung des anderen beantragt." ({ recip with otherFiled := .no }),
  demo "77e-authorised" "Die Ermächtigung ist erteilt und nicht zurückgenommen." (auth),
  demo "77e-withdrawn-before-judgment" "Die Ermächtigung wird vor dem rechtskräftigen Abschluss zurückgenommen." ({ auth with withdrawnDay := some 5, finalDay := some 10 }),
  demo "77e-withdrawn-in-open-proceedings" "Das Verfahren läuft noch, die Ermächtigung wird zurückgenommen." ({ auth with withdrawnDay := some 5, finalDay := none }),
  demo "77e-withdrawal-after-judgment" "Die Zurücknahme kommt nach dem rechtskräftigen Abschluss und ist wirkungslos." ({ auth with withdrawnDay := some 12, finalDay := some 10 }),
  demo "77e-renewed-after-withdrawal" "Nach der Zurücknahme wird die Ermächtigung erneut erteilt." ({ auth with withdrawnDay := some 5, finalDay := none, renewed := .yes }),
  demo "77e-not-entitled" "Die Ermächtigung stammt nicht von einem Berechtigten." ({ auth with authEntitled := .no }),
  demo "77e-not-given" "Die Ermächtigung ist nicht erteilt." ({ auth with authGiven := .no }),
  demo "77e-no-authorisation-needed" "Die Tat ist ohne Ermächtigung verfolgbar." ({ auth with needsAuth := .no }),
  demo "294-relative-with-complaint" "Jagdwilderei durch einen Angehörigen; der Verletzte stellt Strafantrag." (poach),
  demo "294-limited-hunting-place" "Jagdwilderei an einem Ort, an dem der Täter beschränkt jagen durfte; der Verletzte stellt Strafantrag." ({ poach with relative := .no, limitedPlace := .yes }),
  demo "294-fishing-with-complaint" "Fischwilderei durch einen Angehörigen; der Verletzte stellt Strafantrag." ({ poach with s292_1 := .no, s293 := .yes }),
  demo "294-without-complaint" "Der Verletzte stellt keinen Strafantrag." ({ poach with injuredFiled := .no }),
  demo "294-open-complaint" "Ob der Verletzte Strafantrag stellt, ist offen." ({ poach with injuredFiled := .unknown }),
  demo "294-neither-relative-nor-limited-place" "Weder ein Angehöriger noch ein Ort beschränkter Jagdbefugnis." ({ poach with relative := .no }),
  demo "294-other-offence" "Die Tat ist weder Jagd- noch Fischwilderei." ({ poach with s292_1 := .no }),
  demo "295-hunting-gear" "Die Jagdwaffe, die der Täter bei der Jagdwilderei führte, kann eingezogen werden." (gear),
  demo "295-dog" "Der Hund wurde bei besonders schwerer Jagdwilderei verwendet." ({ gear with s292_1 := .no, s292_2 := .yes, itemKind := some .dog }),
  demo "295-fishing-gear" "Das Angelgerät wurde bei der Fischwilderei verwendet." ({ gear with s292_1 := .no, s293 := .yes, itemKind := some .fishingGear }),
  demo "295-other-object" "Der Gegenstand ist weder Jagd- und Fischereigerät noch Tier." ({ gear with itemKind := none }),
  demo "295-not-carried" "Der Gegenstand wurde bei der Tat nicht mitgeführt oder verwendet." ({ gear with carried := .no }),
  demo "295-not-poaching" "Die Tat ist keine Jagd- oder Fischwilderei." ({ gear with s292_1 := .no }),
  demo "295-third-party-negligent" "Der Gegenstand gehört einem Dritten, der leichtfertig zur Verwendung beitrug (§ 74a)." ({ gear with thirdParty := .yes, negligent := .yes }),
  demo "295-third-party-reprehensible" "Ein Dritter erwarb den Gegenstand in Kenntnis der Umstände in verwerflicher Weise (§ 74a)." ({ gear with thirdParty := .yes, reprehensible := .yes }),
  demo "295-third-party-innocent" "Der Dritte trifft kein Vorwurf." ({ gear with thirdParty := .yes, negligent := .no, reprehensible := .no }),
  demo "295-offender-owned" "Der Gegenstand gehört dem Täter; § 74a ist nicht nötig." (gear)
]

end Examples

def package : Package := ⟨"complaint-and-self-interest",
  "Antragsberechtigung bei Amtsträgern, wechselseitige Taten, Ermächtigung und Strafverlangen sowie Strafantrag und Einziehung bei Wilderei nach §§ 77a, 77c, 77e, 294 und 295 StGB",
  Examples.cases⟩

end GermanLegalLean.StGB.ComplaintAndSelfInterest
