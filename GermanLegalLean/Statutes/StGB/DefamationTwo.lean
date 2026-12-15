import GermanLegalLean.Statutes.StGB.Mitigation

namespace GermanLegalLean.StGB.DefamationTwo

open BGB (Branch Package PackageCase)
open Mitigation (Range)

-- § 188
abbrev s188A1p := "stgb.188.1.1.insult-against-a-person-in-political-life-in-public"
abbrev s188A1m := "stgb.188.1.1.motive-linked-to-the-public-position"
abbrev s188A1e := "stgb.188.1.1.suited-to-make-public-work-considerably-harder"
abbrev s188A1r := "stgb.188.1.1.punishment-for-political-insult"
abbrev s188A1s := "stgb.188.1.2.political-life-reaches-down-to-the-communal-level"
abbrev s188A2n := "stgb.188.2.1.punishment-for-political-defamation"
abbrev s188A2v := "stgb.188.2.1.punishment-for-political-slander"
-- § 189
abbrev s189A := "stgb.189.1.disparaging-the-memory-of-a-deceased-person"
abbrev s189R := "stgb.189.1.punishment-for-disparaging-the-memory"
-- § 190
abbrev s190A := "stgb.190.1.truth-proven-by-final-conviction"
abbrev s190B := "stgb.190.2.proof-of-truth-excluded-after-final-acquittal"
-- § 192
abbrev s192 := "stgb.192.1.insult-despite-proof-of-truth"
-- § 192a
abbrev s192aA := "stgb.192a.1.content-suited-to-attack-human-dignity"
abbrev s192aB := "stgb.192a.1.abusing-a-group-or-a-member-of-it"
abbrev s192aC := "stgb.192a.1.reaching-a-member-without-request"
abbrev s192aR := "stgb.192a.1.punishment-for-inciting-insult"
-- § 193
abbrev s193A := "stgb.193.1.critical-judgements-on-scientific-artistic-or-commercial-work"
abbrev s193B := "stgb.193.1.statements-under-section-192a-for-legitimate-interests"
abbrev s193C := "stgb.193.1.reprimands-of-superiors-to-subordinates"
abbrev s193D := "stgb.193.1.official-reports-and-judgements-of-an-official"
abbrev s193E := "stgb.193.1.similar-defence-cases"
abbrev s193F := "stgb.193.1.punishable-only-if-form-or-circumstances-show-an-insult"
-- § 199
abbrev s199A := "stgb.199.1.insult-retorted-on-the-spot"
abbrev s199B := "stgb.199.1.judge-may-declare-both-or-one-exempt"
-- § 200
abbrev s200A1c := "stgb.200.1.1.public-or-spread-insult-with-a-conviction"
abbrev s200A1r := "stgb.200.1.1.publication-ordered-on-application"
abbrev s200A2a := "stgb.200.2.1.manner-fixed-in-the-judgment"
abbrev s200A2b := "stgb.200.2.2.same-manner-where-possible-after-spreading-content"

/-- Strafrahmen in Monaten Freiheitsstrafe, gegebenenfalls mit Geldstrafe. -/
def oneYearOrFine : Range := { maxMonths := 12, fineMaxRates := some 360 }
def twoYearsOrFine : Range := { maxMonths := 24, fineMaxRates := some 360 }
def threeYearsOrFine : Range := { maxMonths := 36, fineMaxRates := some 360 }
/-- § 188 Abs. 2: üble Nachrede, drei Monate bis fünf Jahre. -/
def threeMonthsToFive : Range := { minMonths := 3, maxMonths := 60 }
/-- § 188 Abs. 2: Verleumdung, sechs Monate bis fünf Jahre. -/
def sixMonthsToFive : Range := { minMonths := 6, maxMonths := 60 }

structure Act where
  actor : String
  /-- Vorsatz. -/
  intent : Evidence := .unknown
  -- §§ 185 bis 187 als Grundlage
  /-- Kundgabe von Missachtung oder Nichtachtung (§ 185). -/
  disrespect : Evidence := .unknown
  /-- Tatsachenbehauptung (nicht bloßes Werturteil). -/
  statementOfFact : Evidence := .unknown
  aboutOther : Evidence := .unknown
  degrades : Evidence := .unknown
  untrue : Evidence := .unknown
  knowingly : Evidence := .unknown
  -- Form der Äußerung
  publicly : Evidence := .unknown
  inAssembly : Evidence := .unknown
  spreadsContent : Evidence := .unknown
  -- § 188
  politicalLevel : Evidence := .unknown
  communalLevel : Evidence := .unknown
  motiveLinked : Evidence := .unknown
  hindersWork : Evidence := .unknown
  -- § 189
  deceased : Evidence := .unknown
  disparagesMemory : Evidence := .unknown
  -- § 190
  factIsOffence : Evidence := .unknown
  convicted : Evidence := .unknown
  acquitted : Evidence := .unknown
  acquittedBefore : Evidence := .unknown
  provenTrue : Evidence := .unknown
  -- §§ 192, 193
  insultingForm : Evidence := .unknown
  insultingCircumstances : Evidence := .unknown
  criticismOfWork : Evidence := .unknown
  isSection192a : Evidence := .unknown
  legitimateInterest : Evidence := .unknown
  superiorReprimand : Evidence := .unknown
  officialReport : Evidence := .unknown
  similarCase : Evidence := .unknown
  -- § 192a
  isContent : Evidence := .unknown
  suitedToAttackDignity : Evidence := .unknown
  protectedGroup : Evidence := .unknown
  attacksGroup : Evidence := .unknown
  attacksMember : Evidence := .unknown
  abuses : Evidence := .unknown
  despises : Evidence := .unknown
  slanders : Evidence := .unknown
  reachesMember : Evidence := .unknown
  requested : Evidence := .unknown
  -- § 199
  firstInsult : Evidence := .unknown
  retortOnTheSpot : Evidence := .unknown
  retortIsInsult : Evidence := .unknown
  -- § 200
  sentenced : Evidence := .unknown
  applicationByEntitled : Evidence := .unknown
  sameWayPossible : Evidence := .unknown
  deriving Repr

private def f (label : String) (e : Evidence) (src : String) : Guard := Guard.fact label e [src]

def Act.vors (h : Act) (s : String) : Guard := f "Vorsatz" h.intent s

-- §§ 185 bis 187 als Grundlage der §§ 188, 192
def Act.insult185 (h : Act) (s : String) : Guard := .all [h.vors s,
  f "Kundgabe von Missachtung oder Nichtachtung (Beleidigung nach § 185)" h.disrespect s]

-- § 190 und Wahrheitsbeweis
def Act.convicted190 (h : Act) (s : String) : Guard := .all [
  f "Die behauptete oder verbreitete Tatsache ist eine Straftat" h.factIsOffence s,
  f "Der Beleidigte ist wegen dieser Tat rechtskräftig verurteilt" h.convicted s]
def Act.excluded190 (h : Act) (s : String) : Guard := .all [
  f "Die behauptete oder verbreitete Tatsache ist eine Straftat" h.factIsOffence s,
  f "Der Beleidigte ist rechtskräftig freigesprochen" h.acquitted s,
  f "Der Freispruch liegt vor der Behauptung oder Verbreitung" h.acquittedBefore s]
/-- Wahrheitsbeweis erbracht: durch rechtskräftige Verurteilung (Satz 1) oder anderweitig, solange er nicht nach Satz 2 ausgeschlossen ist. -/
def Act.truth (h : Act) (s : String) : Guard := .any [h.convicted190 s,
  .all [f "Die Wahrheit der Tatsache ist anderweitig bewiesen" h.provenTrue s, .neg (h.excluded190 s)]]

def Act.defamation186 (h : Act) (s : String) : Guard := .all [h.vors s,
  f "Tatsachenbehauptung oder -verbreitung (kein bloßes Werturteil)" h.statementOfFact s,
  f "In Beziehung auf einen anderen" h.aboutOther s,
  f "Geeignet, ihn verächtlich zu machen oder in der öffentlichen Meinung herabzuwürdigen" h.degrades s,
  .neg (h.truth s)]
def Act.slander187 (h : Act) (s : String) : Guard := .all [h.vors s,
  f "Tatsachenbehauptung oder -verbreitung (kein bloßes Werturteil)" h.statementOfFact s,
  f "In Beziehung auf einen anderen" h.aboutOther s,
  f "Geeignet, ihn verächtlich zu machen oder in der öffentlichen Meinung herabzuwürdigen" h.degrades s,
  f "Die Tatsache ist unwahr" h.untrue s,
  f "Wider besseres Wissen" h.knowingly s]

-- § 188
def Act.politicalPerson (h : Act) (s : String) : Guard := .any [
  f "Person im politischen Leben des Volkes (Bundes-, Landes- oder Europaebene)" h.politicalLevel s,
  f "Person im politischen Leben des Volkes auf kommunaler Ebene (Absatz 1 Satz 2)" h.communalLevel s]
def Act.form188 (h : Act) (s : String) : Guard := .any [
  f "Öffentlich" h.publicly s, f "In einer Versammlung" h.inAssembly s,
  f "Durch Verbreiten eines Inhalts (§ 11 Abs. 3)" h.spreadsContent s]
def Act.person188 (h : Act) (s : String) : Guard := .all [h.politicalPerson s, h.form188 s]
def Act.motive188 (h : Act) (s : String) : Guard :=
  f "Beweggründe hängen mit der Stellung des Beleidigten im öffentlichen Leben zusammen" h.motiveLinked s
def Act.hinders188 (h : Act) (s : String) : Guard :=
  f "Die Tat ist geeignet, sein öffentliches Wirken erheblich zu erschweren" h.hindersWork s
def Act.qual188 (h : Act) (s : String) : Guard := .all [h.person188 s, h.motive188 s, h.hinders188 s]
def Act.abs1_188 (h : Act) (s : String) : Guard := .all [h.insult185 s, h.qual188 s]
def Act.defamation188 (h : Act) (s : String) : Guard := .all [h.defamation186 s, h.qual188 s]
def Act.slander188 (h : Act) (s : String) : Guard := .all [h.slander187 s, h.qual188 s]

-- § 189
def Act.memory189 (h : Act) (s : String) : Guard := .all [h.vors s,
  f "Verstorbener" h.deceased s, f "Verunglimpft sein Andenken" h.disparagesMemory s]

-- § 192, § 193
def Act.formInsult (h : Act) (s : String) : Guard := .any [
  f "Beleidigung geht aus der Form der Behauptung, Verbreitung oder Äußerung hervor" h.insultingForm s,
  f "Beleidigung geht aus den Umständen hervor, unter denen sie geschah" h.insultingCircumstances s]
def Act.insult192 (h : Act) (s : String) : Guard := .all [h.vors s, h.truth s, h.formInsult s]

-- § 192a
def Act.content192a (h : Act) (s : String) : Guard := .all [
  f "Inhalt (§ 11 Abs. 3)" h.isContent s,
  f "Geeignet, die Menschenwürde anderer anzugreifen" h.suitedToAttackDignity s]
def Act.abuse192a (h : Act) (s : String) : Guard := .all [
  .any [.all [f "Durch Herkunft, Weltanschauung, Behinderung oder sexuelle Orientierung bestimmte Gruppe" h.protectedGroup s,
              f "Gruppe wird angegriffen" h.attacksGroup s],
        f "Einzelner wird wegen seiner Zugehörigkeit zu einer solchen Gruppe angegriffen" h.attacksMember s],
  .any [f "Beschimpft" h.abuses s, f "Macht böswillig verächtlich" h.despises s, f "Verleumdet" h.slanders s]]
def Act.reach192a (h : Act) (s : String) : Guard := .all [
  f "Lässt den Inhalt an eine Person gelangen, die zu einer der Gruppen gehört" h.reachesMember s,
  .neg (f "Diese Person hat dazu aufgefordert" h.requested s)]
def Act.offence192a (h : Act) (s : String) : Guard :=
  .all [h.vors s, h.content192a s, h.abuse192a s, h.reach192a s]

-- § 193
def Act.work193 (h : Act) (s : String) : Guard :=
  f "Tadelndes Urteil über wissenschaftliche, künstlerische oder gewerbliche Leistungen" h.criticismOfWork s
def Act.s192a193 (h : Act) (s : String) : Guard := .all [
  f "Äußerung oder Tathandlung nach § 192a" h.isSection192a s,
  f "Zur Ausführung oder Verteidigung von Rechten oder zur Wahrnehmung berechtigter Interessen" h.legitimateInterest s]
def Act.superior193 (h : Act) (s : String) : Guard :=
  f "Vorhaltung oder Rüge eines Vorgesetzten gegen einen Untergebenen" h.superiorReprimand s
def Act.official193 (h : Act) (s : String) : Guard :=
  f "Dienstliche Anzeige oder Urteil von seiten eines Beamten" h.officialReport s
def Act.similar193 (h : Act) (s : String) : Guard := f "Ähnlicher Fall" h.similarCase s
def Act.privileged193 (h : Act) (s : String) : Guard :=
  .any [h.work193 s, h.s192a193 s, h.superior193 s, h.official193 s, h.similar193 s]
/-- Die privilegierte Äußerung bleibt strafbar, weil die Beleidigung aus Form oder Umständen hervorgeht. -/
def Act.punishable193 (h : Act) (s : String) : Guard := .all [h.vors s, h.privileged193 s, h.formInsult s]
/-- Die privilegierte Äußerung ist straflos, weil sich eine Beleidigung weder aus Form noch aus Umständen ergibt. -/
def Act.exempt193 (h : Act) (s : String) : Guard := .all [h.privileged193 s, .neg (h.formInsult s)]

-- § 199
def Act.retort199 (h : Act) (s : String) : Guard := .all [
  f "Eine Beleidigung ist begangen" h.firstInsult s,
  f "Die Beleidigung wird auf der Stelle erwidert" h.retortOnTheSpot s,
  f "Die Erwiderung ist ihrerseits eine Beleidigung" h.retortIsInsult s]

-- § 200
def Act.publicInsult200 (h : Act) (s : String) : Guard := .all [
  .any [f "Öffentlich" h.publicly s, f "Durch Verbreiten eines Inhalts (§ 11 Abs. 3)" h.spreadsContent s],
  f "Es wird wegen der Beleidigung auf Strafe erkannt" h.sentenced s]
def Act.publication200 (h : Act) (s : String) : Guard := .all [h.publicInsult200 s,
  f "Antrag des Verletzten oder eines sonst zum Strafantrag Berechtigten" h.applicationByEntitled s]
def Act.sameWay200 (h : Act) (s : String) : Guard := .all [h.publication200 s,
  f "Die Beleidigung ist durch Verbreiten eines Inhalts begangen" h.spreadsContent s,
  f "Bekanntmachung auf dieselbe Art ist möglich" h.sameWayPossible s]

def Act.findings (h : Act) : List (Branch String) :=
  let b := fun (id src : String) (out : String) (g : Guard) => (⟨id, [src], h.actor, out, g, none⟩ : Branch String)
  let t := fun (name : String) (r : Range) => s!"{name}: {r.text}"
  [b "stgb-188-1p" s188A1p "Beleidigung gegen eine Person des politischen Lebens in öffentlicher Form" (.all [h.insult185 s188A1p, h.person188 s188A1p]),
   b "stgb-188-1m" s188A1m "Beweggründe hängen mit der Stellung im öffentlichen Leben zusammen" (h.motive188 s188A1m),
   b "stgb-188-1e" s188A1e "Tat ist geeignet, das öffentliche Wirken erheblich zu erschweren" (h.hinders188 s188A1e),
   b "stgb-188-1r" s188A1r (t "Politische Beleidigung" threeYearsOrFine) (h.abs1_188 s188A1r),
   b "stgb-188-1s" s188A1s "Das politische Leben des Volkes reicht bis zur kommunalen Ebene" (f "Person im politischen Leben auf kommunaler Ebene" h.communalLevel s188A1s),
   b "stgb-188-2n" s188A2n (t "Politische üble Nachrede" threeMonthsToFive) (h.defamation188 s188A2n),
   b "stgb-188-2v" s188A2v (t "Politische Verleumdung" sixMonthsToFive) (h.slander188 s188A2v),
   b "stgb-189-a" s189A "Verunglimpfung des Andenkens eines Verstorbenen" (h.memory189 s189A),
   b "stgb-189-r" s189R (t "Verunglimpfung des Andenkens Verstorbener" twoYearsOrFine) (h.memory189 s189R),
   b "stgb-190-1" s190A "Der Beweis der Wahrheit gilt als erbracht" (h.convicted190 s190A),
   b "stgb-190-2" s190B "Der Beweis der Wahrheit ist ausgeschlossen" (h.excluded190 s190B),
   b "stgb-192" s192 (t "Beleidigung trotz Wahrheitsbeweises, Bestrafung nach § 185" oneYearOrFine) (h.insult192 s192),
   b "stgb-192a-a" s192aA "Inhalt, der geeignet ist, die Menschenwürde anderer anzugreifen" (h.content192a s192aA),
   b "stgb-192a-b" s192aB "Beschimpfen, böswillig Verächtlichmachen oder Verleumden einer Gruppe oder eines Mitglieds" (h.abuse192a s192aB),
   b "stgb-192a-c" s192aC "Gelangenlassen an ein Mitglied der Gruppe ohne dessen Aufforderung" (h.reach192a s192aC),
   b "stgb-192a-r" s192aR (t "Verhetzende Beleidigung" twoYearsOrFine) (h.offence192a s192aR),
   b "stgb-193-a" s193A "Tadelndes Urteil über wissenschaftliche, künstlerische oder gewerbliche Leistungen" (h.work193 s193A),
   b "stgb-193-b" s193B "Äußerung nach § 192a zur Wahrnehmung berechtigter Interessen" (h.s192a193 s193B),
   b "stgb-193-c" s193C "Vorhaltung oder Rüge eines Vorgesetzten gegen Untergebene" (h.superior193 s193C),
   b "stgb-193-d" s193D "Dienstliche Anzeige oder Urteil eines Beamten" (h.official193 s193D),
   b "stgb-193-e" s193E "Ähnlicher Fall" (h.similar193 s193E),
   b "stgb-193-fp" s193F "Strafbar, weil die Beleidigung aus Form oder Umständen hervorgeht" (h.punishable193 s193F),
   b "stgb-193-fx" s193F "Straflos, weil sich keine Beleidigung aus Form oder Umständen ergibt" (h.exempt193 s193F),
   b "stgb-199-a" s199A "Eine Beleidigung wird auf der Stelle mit einer Beleidigung erwidert" (h.retort199 s199A),
   b "stgb-199-b" s199B "Der Richter kann beide Beleidiger oder einen von ihnen für straffrei erklären (Ermessen)" (h.retort199 s199B),
   b "stgb-200-1c" s200A1c "Öffentliche oder durch Verbreiten begangene Beleidigung, auf Strafe erkannt" (h.publicInsult200 s200A1c),
   b "stgb-200-1r" s200A1r "Öffentliche Bekanntmachung der Verurteilung ist anzuordnen" (h.publication200 s200A1r),
   b "stgb-200-2a" s200A2a "Die Art der Bekanntmachung ist im Urteil zu bestimmen" (h.publication200 s200A2a),
   b "stgb-200-2b" s200A2b "Die Bekanntmachung soll auf dieselbe Art wie die Verbreitung erfolgen" (h.sameWay200 s200A2b)]

namespace Examples

def base : Act := { actor := "Katja Lorenz" }
/-- Öffentliche Beleidigung eines Bundestagsabgeordneten aus politischen Gründen. -/
def political : Act := { base with intent := .yes, disrespect := .yes, statementOfFact := .no, aboutOther := .yes, degrades := .yes, untrue := .no, knowingly := .no, provenTrue := .no, factIsOffence := .no, convicted := .no, acquitted := .no, acquittedBefore := .no, publicly := .yes, inAssembly := .no, spreadsContent := .no, politicalLevel := .yes, communalLevel := .no, motiveLinked := .yes, hindersWork := .yes }
def memory : Act := { base with intent := .yes, deceased := .yes, disparagesMemory := .yes }
/-- Der Täter behauptet eine Straftat des Beleidigten, der deswegen rechtskräftig verurteilt wurde. -/
def truthClaim : Act := { base with intent := .yes, statementOfFact := .yes, aboutOther := .yes, degrades := .yes, untrue := .no, knowingly := .no, factIsOffence := .yes, convicted := .yes, acquitted := .no, acquittedBefore := .no, provenTrue := .no, insultingForm := .no, insultingCircumstances := .no }
def hate : Act := { base with intent := .yes, isContent := .yes, suitedToAttackDignity := .yes, protectedGroup := .yes, attacksGroup := .yes, attacksMember := .no, abuses := .yes, despises := .no, slanders := .no, reachesMember := .yes, requested := .no }
def critic : Act := { base with intent := .yes, criticismOfWork := .yes, isSection192a := .no, legitimateInterest := .no, superiorReprimand := .no, officialReport := .no, similarCase := .no, insultingForm := .no, insultingCircumstances := .no }
def retort : Act := { base with firstInsult := .yes, retortOnTheSpot := .yes, retortIsInsult := .yes }
def judgment : Act := { base with publicly := .yes, spreadsContent := .no, sentenced := .yes, applicationByEntitled := .yes, sameWayPossible := .no }

theorem political_insult_needs_a_person_the_form_the_motive_and_the_suitability_and_fact_or_value_decides_the_range :
    (political.abs1_188 s188A1r).established ∧
    (political.defamation188 s188A2n).established == false ∧
    (({ political with statementOfFact := .yes } : Act).defamation188 s188A2n).established ∧
    (({ political with statementOfFact := .yes } : Act).slander188 s188A2v).established == false ∧
    (({ political with statementOfFact := .yes, untrue := .yes, knowingly := .yes } : Act).slander188 s188A2v).established ∧
    (({ political with statementOfFact := .yes, provenTrue := .yes } : Act).defamation188 s188A2n).established == false ∧
    (({ political with statementOfFact := .yes, provenTrue := .unknown } : Act).defamation188 s188A2n).established == false ∧
    (({ political with politicalLevel := .no } : Act).abs1_188 s188A1r).established == false ∧
    (({ political with politicalLevel := .no, communalLevel := .yes } : Act).abs1_188 s188A1r).established ∧
    (({ political with publicly := .no } : Act).abs1_188 s188A1r).established == false ∧
    (({ political with publicly := .no, inAssembly := .yes } : Act).abs1_188 s188A1r).established ∧
    (({ political with motiveLinked := .no } : Act).abs1_188 s188A1r).established == false ∧
    (({ political with hindersWork := .unknown } : Act).abs1_188 s188A1r).established == false ∧
    (({ political with disrespect := .no } : Act).abs1_188 s188A1r).established == false ∧
    threeYearsOrFine.valid ∧ threeMonthsToFive.valid ∧ sixMonthsToFive.valid := by
  decide +kernel

theorem a_final_conviction_proves_the_truth_a_prior_acquittal_excludes_it_and_proven_truth_does_not_shield_an_insulting_form :
    (truthClaim.convicted190 s190A).established ∧
    (truthClaim.truth s190A).established ∧
    (truthClaim.defamation186 s190A).established == false ∧
    (({ truthClaim with convicted := .no } : Act).convicted190 s190A).established == false ∧
    (({ truthClaim with factIsOffence := .no } : Act).convicted190 s190A).established == false ∧
    (({ truthClaim with convicted := .no, acquitted := .yes, acquittedBefore := .yes } : Act).excluded190 s190B).established ∧
    (({ truthClaim with convicted := .no, acquitted := .yes, acquittedBefore := .no } : Act).excluded190 s190B).established == false ∧
    (({ truthClaim with convicted := .no, acquitted := .yes, acquittedBefore := .yes, provenTrue := .yes } : Act).truth s190A).established == false ∧
    (({ truthClaim with convicted := .no, provenTrue := .yes } : Act).truth s190A).established ∧
    (({ truthClaim with insultingForm := .yes } : Act).insult192 s192).established ∧
    (({ truthClaim with insultingForm := .no, insultingCircumstances := .yes } : Act).insult192 s192).established ∧
    (truthClaim.insult192 s192).established == false ∧
    (({ truthClaim with insultingForm := .yes, convicted := .no } : Act).insult192 s192).established == false ∧
    (({ truthClaim with insultingForm := .yes, intent := .no } : Act).insult192 s192).established == false ∧
    oneYearOrFine.valid := by
  decide +kernel

theorem the_memory_of_a_deceased_and_group_insult_need_every_element_and_a_request_by_the_recipient_removes_the_offence :
    (memory.memory189 s189A).established ∧
    (({ memory with deceased := .no } : Act).memory189 s189A).established == false ∧
    (({ memory with disparagesMemory := .no } : Act).memory189 s189A).established == false ∧
    (({ memory with intent := .unknown } : Act).memory189 s189A).established == false ∧
    (hate.offence192a s192aR).established ∧
    (({ hate with isContent := .no } : Act).offence192a s192aR).established == false ∧
    (({ hate with suitedToAttackDignity := .no } : Act).offence192a s192aR).established == false ∧
    (({ hate with protectedGroup := .no } : Act).offence192a s192aR).established == false ∧
    (({ hate with protectedGroup := .no, attacksGroup := .no, attacksMember := .yes } : Act).offence192a s192aR).established ∧
    (({ hate with abuses := .no } : Act).offence192a s192aR).established == false ∧
    (({ hate with abuses := .no, despises := .yes } : Act).offence192a s192aR).established ∧
    (({ hate with reachesMember := .no } : Act).offence192a s192aR).established == false ∧
    (({ hate with requested := .yes } : Act).offence192a s192aR).established == false ∧
    (({ hate with requested := .unknown } : Act).offence192a s192aR).established == false ∧
    twoYearsOrFine.valid := by
  decide +kernel

theorem privileged_statements_are_only_punishable_if_the_form_or_the_circumstances_show_an_insult :
    (critic.exempt193 s193F).established ∧
    (critic.punishable193 s193F).established == false ∧
    (({ critic with insultingForm := .yes } : Act).punishable193 s193F).established ∧
    (({ critic with insultingForm := .yes } : Act).exempt193 s193F).established == false ∧
    (({ critic with insultingCircumstances := .yes } : Act).punishable193 s193F).established ∧
    (({ critic with insultingCircumstances := .unknown } : Act).exempt193 s193F).established == false ∧
    (({ critic with criticismOfWork := .no } : Act).exempt193 s193F).established == false ∧
    (({ critic with criticismOfWork := .no, isSection192a := .yes, legitimateInterest := .yes } : Act).exempt193 s193F).established ∧
    (({ critic with criticismOfWork := .no, isSection192a := .yes, legitimateInterest := .no } : Act).exempt193 s193F).established == false ∧
    (({ critic with criticismOfWork := .no, superiorReprimand := .yes } : Act).exempt193 s193F).established ∧
    (({ critic with criticismOfWork := .no, officialReport := .yes } : Act).exempt193 s193F).established ∧
    (({ critic with criticismOfWork := .no, similarCase := .yes } : Act).exempt193 s193F).established := by
  decide +kernel

theorem a_retort_on_the_spot_and_a_publicised_conviction_need_their_conditions :
    (retort.retort199 s199B).established ∧
    (({ retort with retortOnTheSpot := .no } : Act).retort199 s199B).established == false ∧
    (({ retort with firstInsult := .no } : Act).retort199 s199B).established == false ∧
    (({ retort with retortIsInsult := .no } : Act).retort199 s199B).established == false ∧
    (({ retort with retortOnTheSpot := .unknown } : Act).retort199 s199B).established == false ∧
    (judgment.publication200 s200A1r).established ∧
    (({ judgment with sentenced := .no } : Act).publication200 s200A1r).established == false ∧
    (({ judgment with applicationByEntitled := .no } : Act).publication200 s200A1r).established == false ∧
    (({ judgment with publicly := .no, inAssembly := .yes } : Act).publication200 s200A1r).established == false ∧
    (({ judgment with publicly := .no, spreadsContent := .yes } : Act).publication200 s200A1r).established ∧
    (judgment.sameWay200 s200A2b).established == false ∧
    (({ judgment with spreadsContent := .yes, sameWayPossible := .yes } : Act).sameWay200 s200A2b).established ∧
    (({ judgment with spreadsContent := .yes, sameWayPossible := .no } : Act).sameWay200 s200A2b).established == false := by
  decide +kernel

private def demo (id description : String) (h : Act) : PackageCase :=
  ⟨"stgb-" ++ id, description, h.findings, none, [],
    ["Vorsatz, Tatsachenbehauptung oder Werturteil, Wahrheit, Form und Umstände der Äußerung, Stellung der Person und Antrag sind festgestellt."]⟩

def cases : List PackageCase := [
  demo "188-insult" "Ein Täter beleidigt öffentlich einen Bundestagsabgeordneten wegen seines Amtes; die Tat erschwert dessen Wirken erheblich." political,
  demo "188-defamation" "Der Täter behauptet öffentlich eine nicht erweislich wahre Tatsache über einen Abgeordneten aus politischen Beweggründen." { political with statementOfFact := .yes },
  demo "188-slander" "Der Täter behauptet öffentlich wider besseres Wissen eine unwahre Tatsache über einen Abgeordneten." { political with statementOfFact := .yes, untrue := .yes, knowingly := .yes },
  demo "188-communal" "Ein Gemeinderatsmitglied wird in einer Versammlung beleidigt." { political with politicalLevel := .no, communalLevel := .yes, publicly := .no, inAssembly := .yes },
  demo "188-no-motive" "Die Beleidigung hat private Beweggründe ohne Bezug zum Amt." { political with motiveLinked := .no },
  demo "188-no-effect" "Die Tat ist nicht geeignet, das öffentliche Wirken zu erschweren." { political with hindersWork := .no },
  demo "188-private" "Die Beleidigung fällt unter vier Augen." { political with publicly := .no },
  demo "188-proven" "Die behauptete Tatsache ist erweislich wahr; eine üble Nachrede liegt nicht vor." { political with statementOfFact := .yes, provenTrue := .yes },
  demo "189-memory" "Der Täter verunglimpft das Andenken einer Verstorbenen." memory,
  demo "189-living" "Die verunglimpfte Person lebt." { memory with deceased := .no },
  demo "189-value" "Die Äußerung verunglimpft das Andenken nicht." { memory with disparagesMemory := .no },
  demo "190-conviction" "Der Täter behauptet eine Straftat des Beleidigten, der deshalb rechtskräftig verurteilt ist." truthClaim,
  demo "190-acquittal" "Der Beleidigte wurde vor der Behauptung wegen der Tat rechtskräftig freigesprochen." { truthClaim with convicted := .no, acquitted := .yes, acquittedBefore := .yes },
  demo "190-no-conviction" "Der Beleidigte ist wegen der Tat nicht verurteilt." { truthClaim with convicted := .no },
  demo "190-no-offence" "Die behauptete Tatsache ist keine Straftat." { truthClaim with factIsOffence := .no },
  demo "192-form" "Die behauptete Tatsache ist wahr; die Beleidigung ergibt sich aus der Form der Behauptung." { truthClaim with insultingForm := .yes },
  demo "192-circumstances" "Die behauptete Tatsache ist wahr; die Beleidigung ergibt sich aus den Umständen der Äußerung." { truthClaim with insultingCircumstances := .yes },
  demo "192-plain" "Die Wahrheit ist erwiesen, Form und Umstände sind sachlich." truthClaim,
  demo "192-untrue" "Die Wahrheit der Tatsache ist nicht erwiesen." { truthClaim with convicted := .no, provenTrue := .no, insultingForm := .yes },
  demo "192a-content" "Der Täter lässt einem Gruppenmitglied einen Inhalt zukommen, der die Gruppe beschimpft." hate,
  demo "192a-member" "Der Täter beschimpft einen Einzelnen wegen seiner Zugehörigkeit zu einer Gruppe." { hate with attacksGroup := .no, attacksMember := .yes },
  demo "192a-requested" "Das Mitglied der Gruppe hat den Inhalt angefordert." { hate with requested := .yes },
  demo "192a-not-reached" "Der Inhalt gelangt an kein Mitglied der Gruppe." { hate with reachesMember := .no },
  demo "192a-no-dignity" "Der Inhalt ist nicht geeignet, die Menschenwürde anzugreifen." { hate with suitedToAttackDignity := .no },
  demo "193-criticism" "Ein Kritiker verfasst ein scharfes, aber sachliches Urteil über eine wissenschaftliche Leistung." { critic with criticismOfWork := .yes },
  demo "193-form" "Das tadelnde Urteil enthält eine beleidigende Form." { critic with insultingForm := .yes },
  demo "193-192a" "Eine Äußerung nach § 192a dient der Verteidigung von Rechten." { critic with criticismOfWork := .no, isSection192a := .yes, legitimateInterest := .yes },
  demo "193-no-interest" "Eine Äußerung nach § 192a erfolgt ohne berechtigtes Interesse." { critic with criticismOfWork := .no, isSection192a := .yes, legitimateInterest := .no },
  demo "193-superior" "Ein Vorgesetzter rügt einen Untergebenen." { critic with criticismOfWork := .no, superiorReprimand := .yes },
  demo "193-official" "Ein Beamter erstattet eine dienstliche Anzeige." { critic with criticismOfWork := .no, officialReport := .yes },
  demo "193-similar" "Ein dem Gesetz ähnlicher Fall berechtigter Interessenwahrnehmung." { critic with criticismOfWork := .no, similarCase := .yes },
  demo "199-retort" "Eine Beleidigung wird auf der Stelle mit einer Beleidigung erwidert." retort,
  demo "199-later" "Die Beleidigung wird erst nach Tagen erwidert." { retort with retortOnTheSpot := .no },
  demo "199-no-insult" "Die Erwiderung ist sachlich." { retort with retortIsInsult := .no },
  demo "200-public" "Eine öffentliche Beleidigung wird bestraft; der Verletzte beantragt die Bekanntmachung." judgment,
  demo "200-spread" "Die Beleidigung wurde durch Verbreiten eines Inhalts begangen; die gleiche Art der Bekanntmachung ist möglich." { judgment with publicly := .no, spreadsContent := .yes, sameWayPossible := .yes },
  demo "200-no-application" "Niemand beantragt die Bekanntmachung." { judgment with applicationByEntitled := .no },
  demo "200-assembly-only" "Die Beleidigung fiel nur in einer Versammlung." { judgment with publicly := .no, inAssembly := .yes },
  demo "200-acquitted" "Es wird nicht auf Strafe erkannt." { judgment with sentenced := .no }
]

end Examples

def package : Package := ⟨"defamation-two",
  "Beleidigung gegen Personen des politischen Lebens, Verunglimpfung Verstorbener, Wahrheitsbeweis, verhetzende Beleidigung, berechtigte Interessen, wechselseitige Beleidigung und Bekanntgabe der Verurteilung nach §§ 188, 189, 190, 192, 192a, 193, 199 und 200 StGB",
  Examples.cases⟩

end GermanLegalLean.StGB.DefamationTwo
