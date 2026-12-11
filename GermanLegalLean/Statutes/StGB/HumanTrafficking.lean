import GermanLegalLean.Statutes.StGB.Mitigation

namespace GermanLegalLean.StGB.HumanTrafficking

open BGB (Branch Package PackageCase)
open Mitigation (Range)

abbrev s232Basic := "stgb.232.1.1.trafficking-for-exploitation"
abbrev s232Exploit := "stgb.232.1.2.exploitative-employment"
abbrev s232Means := "stgb.232.2.1.means-or-abduction"
abbrev s232Qual1 := "stgb.232.3.1.qualified-abs1"
abbrev s232Qual2 := "stgb.232.3.2.qualified-abs2"
abbrev s232Attempt := "stgb.232.4.1.attempt-punishable"
abbrev s232a1 := "stgb.232a.1.1.inducing-prostitution"
abbrev s232a2 := "stgb.232a.2.1.attempt-punishable"
abbrev s232a3 := "stgb.232a.3.1.inducing-by-means"
abbrev s232a4 := "stgb.232a.4.1.qualified"
abbrev s232a5 := "stgb.232a.5.1.less-serious-case"
abbrev s232b1 := "stgb.232b.1.1.inducing-forced-labour"
abbrev s232b2 := "stgb.232b.2.1.attempt-punishable"
abbrev s232b3 := "stgb.232b.3.1.inducing-by-means"
abbrev s232b4 := "stgb.232b.4.1.qualified-or-less"
abbrev s2331 := "stgb.233.1.1.exploitation-of-labour"
abbrev s2332 := "stgb.233.2.1.qualified"
abbrev s2333 := "stgb.233.3.1.attempt-punishable"
abbrev s2334 := "stgb.233.4.1.less-serious-case"
abbrev s2335 := "stgb.233.5.1.promoting"
abbrev s2335b := "stgb.233.5.2.subsidiarity"
abbrev s233a1 := "stgb.233a.1.1.exploitation-while-confined"
abbrev s233a2 := "stgb.233a.2.1.attempt-punishable"
abbrev s233a3 := "stgb.233a.3.1.qualified"
abbrev s233a4 := "stgb.233a.4.1.less-serious-case"

/-- § 232 Abs. 1: sechs Monate bis fünf Jahre. -/
def range6to60 : Range := { minMonths := 6, maxMonths := 60 }
/-- § 232 Abs. 2, 3 S. 1; § 232a Abs. 1; § 233 Abs. 2; § 233a Abs. 1: sechs Monate bis zehn Jahre. -/
def range6to120 : Range := { minMonths := 6, maxMonths := 120 }
/-- § 232 Abs. 3 S. 2; § 232a Abs. 3, 4: ein Jahr bis zehn Jahre. -/
def range12to120 : Range := { minMonths := 12, maxMonths := 120 }
/-- § 232a Abs. 4 (Fälle des Abs. 3): nicht unter einem Jahr. -/
def range12up : Range := { minMonths := 12 }
/-- Minder schwere Fälle: drei Monate bis fünf Jahre. -/
def range3to60 : Range := { minMonths := 3, maxMonths := 60 }
/-- § 233 Abs. 1: Freiheitsstrafe bis zu drei Jahren oder Geldstrafe. -/
def basic233 : Range := { maxMonths := 36, fineMaxRates := some 360 }
/-- § 233 Abs. 4: Freiheitsstrafe bis zu zwei Jahren oder Geldstrafe. -/
def less233 : Range := { maxMonths := 24, fineMaxRates := some 360 }

structure Trafficking where
  actor : String
  intent : Evidence := .yes
  /-- Alter des Opfers in Jahren. -/
  age : Nat := 30
  plight : Evidence := .no
  recruits : Evidence := .no
  attempted : Evidence := .no
  sexual : Evidence := .no
  employment : Evidence := .no
  ruthless : Evidence := .no
  disproportion : Evidence := .no
  begging : Evidence := .no
  crimes : Evidence := .no
  slavery : Evidence := .no
  organ : Evidence := .no
  force : Evidence := .no
  threat : Evidence := .no
  guile : Evidence := .no
  abducted : Evidence := .no
  abused : Evidence := .no
  endangered : Evidence := .no
  commercial : Evidence := .no
  gang : Evidence := .no
  lessSevere : Evidence := .no
  induced : Evidence := .no
  prostitution : Evidence := .no
  sexActs : Evidence := .no
  exploits : Evidence := .no
  withheldPay : Evidence := .no
  needy : Evidence := .no
  needWorsened : Evidence := .no
  brokered : Evidence := .no
  rentedBusiness : Evidence := .no
  rentedHousing : Evidence := .no
  fostersEmployment : Evidence := .no
  harsherElsewhere : Evidence := .no
  confined : Evidence := .no
  exploitedInConfinement : Evidence := .no
  deriving Repr

def Trafficking.state (h : Trafficking) (src : String) : Guard := .any [
  .fact "Ausnutzung persönlicher oder wirtschaftlicher Zwangslage oder Hilflosigkeit, die mit dem Aufenthalt in einem fremden Land verbunden ist" h.plight [src],
  .check "Das Opfer ist unter einundzwanzig Jahre alt" (decide (h.age < 21))]

def Trafficking.means (h : Trafficking) (src : String) : Guard := .any [
  .fact "Gewalt" h.force [src],
  .fact "Drohung mit einem empfindlichen Übel" h.threat [src],
  .fact "List" h.guile [src]]

/-- § 232 Abs. 1 S. 2: ausbeuterische Beschäftigung. -/
def Trafficking.exploitative (h : Trafficking) (src : String) : Guard := .all [
  .fact "Beschäftigung" h.employment [src],
  .fact "Aus rücksichtslosem Gewinnstreben" h.ruthless [src],
  .fact "Arbeitsbedingungen in auffälligem Missverhältnis zu vergleichbaren Beschäftigungen" h.disproportion [src]]

def Trafficking.purpose (h : Trafficking) (src : String) : Guard := .any [
  .any [.fact "Ausbeutung bei Prostitution oder sexuellen Handlungen" h.sexual [src],
        h.exploitative src,
        .fact "Ausbeutung bei der Bettelei" h.begging [src],
        .fact "Ausbeutung bei der Begehung strafbarer Handlungen" h.crimes [src]],
  .fact "Haltung in Sklaverei, Leibeigenschaft, Schuldknechtschaft oder ähnlichen Verhältnissen" h.slavery [src],
  .fact "Rechtswidrige Organentnahme" h.organ [src]]

def Trafficking.recruiting (h : Trafficking) (src : String) : Guard :=
  .fact "Anwerben, Befördern, Weitergeben, Beherbergen oder Aufnehmen" h.recruits [src]
def Trafficking.tryOf (h : Trafficking) (src : String) : Guard :=
  .fact "Der Täter setzt zur Tat unmittelbar an (Versuch)" h.attempted [src]

def Trafficking.t1 (h : Trafficking) (d : Guard) : Guard := .all [
  .fact "Vorsatz" h.intent [s232Basic], h.state s232Basic, d, h.purpose s232Basic]

def Trafficking.t2 (h : Trafficking) (d e : Guard) : Guard := .all [
  .fact "Vorsatz" h.intent [s232Means], h.purpose s232Means,
  .any [.all [h.means s232Means, d], e]]

def Trafficking.qual (h : Trafficking) (src : String) : Guard := .any [
  .check "Das Opfer ist unter achtzehn Jahre alt" (decide (h.age < 18)),
  .fact "Körperlich schwere Misshandlung" h.abused [src],
  .fact "Wenigstens leichtfertige Gefahr des Todes oder einer schweren Gesundheitsschädigung" h.endangered [src],
  .fact "Gewerbsmäßiges Handeln" h.commercial [src],
  .fact "Handeln als Mitglied einer Bande" h.gang [src]]

def Trafficking.qual232_1 (h : Trafficking) : Guard := .all [h.t1 (h.recruiting s232Qual1), h.qual s232Qual1]
def Trafficking.qual232_2 (h : Trafficking) : Guard :=
  .all [h.t2 (h.recruiting s232Qual2) (.fact "Entführen oder Bemächtigen" h.abducted [s232Qual2]), h.qual s232Qual2]
def Trafficking.basic232 (h : Trafficking) : Guard := h.t1 (h.recruiting s232Basic)
def Trafficking.means232 (h : Trafficking) : Guard :=
  h.t2 (h.recruiting s232Means) (.fact "Entführen oder Bemächtigen" h.abducted [s232Means])
def Trafficking.attempt232 (h : Trafficking) : Guard := .any [
  h.t1 (h.tryOf s232Attempt),
  h.t2 (h.tryOf s232Attempt) (h.tryOf s232Attempt)]

-- § 232a, § 232b
def Trafficking.inducing (h : Trafficking) (src : String) : Guard :=
  .fact "Veranlassen" h.induced [src]

def Trafficking.prost (h : Trafficking) (src : String) : Guard := .any [
  .fact "Aufnahme oder Fortsetzung der Prostitution" h.prostitution [src],
  .fact "Sexuelle Handlungen, durch die das Opfer ausgebeutet wird" h.sexActs [src]]

def Trafficking.p1 (h : Trafficking) (d : Guard) : Guard := .all [
  .fact "Vorsatz" h.intent [s232a1], h.state s232a1, d, h.prost s232a1]
def Trafficking.prost1 (h : Trafficking) : Guard := h.p1 (h.inducing s232a1)
def Trafficking.p3 (h : Trafficking) : Guard := .all [
  .fact "Vorsatz" h.intent [s232a3], h.means s232a3, h.inducing s232a3, h.prost s232a3]
def Trafficking.p4 (h : Trafficking) : Guard :=
  .all [.any [h.p1 (h.inducing s232a4), h.p3], h.qual s232a4]
def Trafficking.p5 (h : Trafficking) : Guard :=
  .all [.any [h.p1 (h.inducing s232a5), h.p3, h.p4], .fact "Minder schwerer Fall" h.lessSevere [s232a5]]

def Trafficking.labour (h : Trafficking) (src : String) : Guard := .any [
  h.exploitative src,
  .fact "Sich in Sklaverei, Leibeigenschaft, Schuldknechtschaft oder ähnliche Verhältnisse begeben" h.slavery [src],
  .fact "Aufnahme oder Fortsetzung der Bettelei, bei der das Opfer ausgebeutet wird" h.begging [src]]

def Trafficking.w1 (h : Trafficking) (d : Guard) : Guard := .all [
  .fact "Vorsatz" h.intent [s232b1], h.state s232b1, d, h.labour s232b1]
def Trafficking.labour1 (h : Trafficking) : Guard := h.w1 (h.inducing s232b1)
def Trafficking.w3 (h : Trafficking) : Guard := .all [
  .fact "Vorsatz" h.intent [s232b3], h.means s232b3, h.inducing s232b3, h.labour s232b3]
def Trafficking.w4 (h : Trafficking) : Guard := .any [
  .all [.any [h.w1 (h.inducing s232b4), h.w3], h.qual s232b4],
  .all [.any [h.w1 (h.inducing s232b4), h.w3], .fact "Minder schwerer Fall" h.lessSevere [s232b4]]]

-- § 233
def Trafficking.e1 (h : Trafficking) (d : Guard) : Guard := .all [
  .fact "Vorsatz" h.intent [s2331], h.state s2331, d,
  .any [h.exploitative s2331,
        .fact "Ausbeutung bei der Ausübung der Bettelei" h.begging [s2331],
        .fact "Ausbeutung bei der Begehung strafbarer Handlungen" h.crimes [s2331]]]
def Trafficking.exploiting (h : Trafficking) (src : String) : Guard :=
  .fact "Der Täter beutet die Person aus" h.exploits [src]
def Trafficking.exploit233 (h : Trafficking) : Guard := h.e1 (h.exploiting s2331)
def Trafficking.e2 (h : Trafficking) : Guard := .all [
  h.e1 (h.exploiting s2332),
  .any [.check "Das Opfer ist unter achtzehn Jahre alt" (decide (h.age < 18)),
        .fact "Körperlich schwere Misshandlung" h.abused [s2332],
        .fact "Wenigstens leichtfertige Gefahr des Todes oder einer schweren Gesundheitsschädigung" h.endangered [s2332],
        .all [.fact "Vorenthalten der üblichen Gegenleistung" h.withheldPay [s2332],
              .any [.fact "Wirtschaftliche Not des Opfers" h.needy [s2332],
                    .fact "Erhebliche Vergrößerung vorhandener wirtschaftlicher Not" h.needWorsened [s2332]]],
        .fact "Handeln als Mitglied einer Bande" h.gang [s2332]]]
def Trafficking.e4 (h : Trafficking) : Guard := .all [
  .any [h.e1 (h.exploiting s2334), h.e2], .fact "Minder schwerer Fall" h.lessSevere [s2334]]
def Trafficking.promoting (h : Trafficking) : Guard := .all [
  .fact "Vorsatz" h.intent [s2335],
  .fact "Vorschubleisten einer Tat nach Abs. 1 Nr. 1" h.fostersEmployment [s2335],
  .any [.fact "Vermittlung einer ausbeuterischen Beschäftigung" h.brokered [s2335],
        .fact "Vermietung von Geschäftsräumen" h.rentedBusiness [s2335],
        .fact "Vermietung von Räumen zum Wohnen an die auszubeutende Person" h.rentedHousing [s2335]]]
def Trafficking.promotingPunishable (h : Trafficking) : Guard := .all [
  h.promoting,
  .neg (.fact "Die Tat ist nach anderen Vorschriften mit schwererer Strafe bedroht" h.harsherElsewhere [s2335b])]
def Trafficking.promotingExcluded (h : Trafficking) : Guard := .all [
  h.promoting,
  .fact "Die Tat ist nach anderen Vorschriften mit schwererer Strafe bedroht" h.harsherElsewhere [s2335b]]

-- § 233a
def Trafficking.c1 (h : Trafficking) (d : Guard) : Guard := .all [
  .fact "Vorsatz" h.intent [s233a1], d,
  .any [.fact "Ausbeutung bei der Ausübung der Prostitution" h.prostitution [s233a1],
        h.exploitative s233a1,
        .fact "Ausbeutung bei der Ausübung der Bettelei" h.begging [s233a1],
        .fact "Ausbeutung bei der Begehung strafbarer Handlungen" h.crimes [s233a1]]]
def Trafficking.confining (h : Trafficking) (src : String) : Guard :=
  .fact "Der Täter sperrt das Opfer ein oder beraubt es auf andere Weise der Freiheit" h.confined [src]
def Trafficking.confExploit (h : Trafficking) (src : String) : Guard := .all [
  h.confining src, .fact "Der Täter beutet das Opfer in dieser Lage aus" h.exploitedInConfinement [src]]
def Trafficking.conf1 (h : Trafficking) : Guard := h.c1 (h.confExploit s233a1)
def Trafficking.c3 (h : Trafficking) : Guard := .all [
  h.c1 (h.confExploit s233a3),
  .any [.check "Das Opfer ist unter achtzehn Jahre alt" (decide (h.age < 18)),
        .fact "Körperlich schwere Misshandlung" h.abused [s233a3],
        .fact "Wenigstens leichtfertige Gefahr des Todes oder einer schweren Gesundheitsschädigung" h.endangered [s233a3],
        .all [.fact "Vorenthalten der üblichen Gegenleistung" h.withheldPay [s233a3],
              .any [.fact "Wirtschaftliche Not des Opfers" h.needy [s233a3],
                    .fact "Erhebliche Vergrößerung vorhandener wirtschaftlicher Not" h.needWorsened [s233a3]]],
        .fact "Handeln als Mitglied einer Bande" h.gang [s233a3]]]
def Trafficking.c4 (h : Trafficking) : Guard := .all [
  .any [h.c1 (h.confExploit s233a4), h.c3], .fact "Minder schwerer Fall" h.lessSevere [s233a4]]

-- Rechtsfolgenrahmen (Eingaben als Bool)
def Trafficking.byMeans (h : Trafficking) : Bool :=
  h.force == .yes || h.threat == .yes || h.guile == .yes || h.abducted == .yes
def Trafficking.aggravated (h : Trafficking) : Bool :=
  h.age < 18 || h.abused == .yes || h.endangered == .yes || h.commercial == .yes || h.gang == .yes
def Trafficking.aggravated233 (h : Trafficking) : Bool :=
  h.age < 18 || h.abused == .yes || h.endangered == .yes || h.gang == .yes ||
  (h.withheldPay == .yes && (h.needy == .yes || h.needWorsened == .yes))

def Trafficking.range232 (h : Trafficking) : Range :=
  if h.byMeans then (if h.aggravated then range12to120 else range6to120)
  else (if h.aggravated then range6to120 else range6to60)

/-- § 232a, § 232b: Abs. 1, 3, 4, 5. -/
def Trafficking.rangeForced (h : Trafficking) : Range :=
  if h.byMeans then (if h.lessSevere == .yes then range6to120 else if h.aggravated then range12up else range12to120)
  else if h.aggravated then (if h.lessSevere == .yes then range6to120 else range12to120)
  else (if h.lessSevere == .yes then range3to60 else range6to120)

def Trafficking.range233 (h : Trafficking) : Range :=
  if h.aggravated233 then (if h.lessSevere == .yes then range3to60 else range6to120)
  else (if h.lessSevere == .yes then less233 else basic233)

def Trafficking.range233a (h : Trafficking) : Range :=
  if h.aggravated233 then (if h.lessSevere == .yes then range6to120 else range12to120)
  else (if h.lessSevere == .yes then range3to60 else range6to120)

def Trafficking.findings (h : Trafficking) : List (Branch String) :=
  [⟨"stgb-232-1-trafficking", [s232Basic], h.actor, s!"Menschenhandel: {range6to60.text}",
     h.basic232, none⟩,
   ⟨"stgb-232-1-2-exploitative", [s232Exploit], h.actor, "Ausbeuterische Beschäftigung im Sinne des Abs. 1 Satz 1 Nr. 1 Buchstabe b",
     h.exploitative s232Exploit, none⟩,
   ⟨"stgb-232-2-means", [s232Means], h.actor, s!"Menschenhandel mit Gewalt, Drohung, List oder Entführung: {range6to120.text}",
     h.means232, none⟩,
   ⟨"stgb-232-3-1-qualified", [s232Qual1], h.actor, s!"Menschenhandel, Qualifikation: {range6to120.text}", h.qual232_1, none⟩,
   ⟨"stgb-232-3-2-qualified", [s232Qual2], h.actor, s!"Menschenhandel nach Abs. 2, Qualifikation: {range12to120.text}", h.qual232_2, none⟩,
   ⟨"stgb-232-4-attempt", [s232Attempt], h.actor, "Der Versuch ist strafbar", h.attempt232, none⟩,
   ⟨"stgb-232a-1-prostitution", [s232a1], h.actor, s!"Zwangsprostitution: {range6to120.text}", h.prost1, none⟩,
   ⟨"stgb-232a-2-attempt", [s232a2], h.actor, "Der Versuch ist strafbar", h.p1 (h.tryOf s232a2), none⟩,
   ⟨"stgb-232a-3-means", [s232a3], h.actor, s!"Zwangsprostitution mit Gewalt, Drohung oder List: {range12to120.text}", h.p3, none⟩,
   ⟨"stgb-232a-4-qualified", [s232a4], h.actor,
     s!"Zwangsprostitution, Qualifikation: {range12to120.text} (Abs. 1) beziehungsweise {range12up.text} (Abs. 3)", h.p4, none⟩,
   ⟨"stgb-232a-5-less", [s232a5], h.actor,
     s!"Zwangsprostitution, minder schwerer Fall: {range3to60.text} (Abs. 1) beziehungsweise {range6to120.text}", h.p5, none⟩,
   ⟨"stgb-232b-1-labour", [s232b1], h.actor, s!"Zwangsarbeit: {range6to120.text}", h.labour1, none⟩,
   ⟨"stgb-232b-2-attempt", [s232b2], h.actor, "Der Versuch ist strafbar", h.w1 (h.tryOf s232b2), none⟩,
   ⟨"stgb-232b-3-means", [s232b3], h.actor, s!"Zwangsarbeit mit Gewalt, Drohung oder List: {range12to120.text}", h.w3, none⟩,
   ⟨"stgb-232b-4-reference", [s232b4], h.actor, "Qualifikation oder minder schwerer Fall nach § 232a Abs. 4 und 5", h.w4, none⟩,
   ⟨"stgb-233-1-exploitation", [s2331], h.actor, s!"Ausbeutung der Arbeitskraft: {basic233.text}", h.exploit233, none⟩,
   ⟨"stgb-233-2-qualified", [s2332], h.actor, s!"Ausbeutung der Arbeitskraft, Qualifikation: {range6to120.text}", h.e2, none⟩,
   ⟨"stgb-233-3-attempt", [s2333], h.actor, "Der Versuch ist strafbar", h.e1 (h.tryOf s2333), none⟩,
   ⟨"stgb-233-4-less", [s2334], h.actor,
     s!"Minder schwerer Fall: {less233.text} (Abs. 1) beziehungsweise {range3to60.text} (Abs. 2)", h.e4, none⟩,
   ⟨"stgb-233-5-promoting", [s2335], h.actor, s!"Vorschubleisten: Freiheitsstrafe bis zu zwei Jahren oder Geldstrafe",
     h.promotingPunishable, none⟩,
   ⟨"stgb-233-5-2-subsidiarity", [s2335b], h.actor, "Satz 1 gilt nicht: die Tat ist anderweitig mit schwererer Strafe bedroht",
     h.promotingExcluded, none⟩,
   ⟨"stgb-233a-1-confinement", [s233a1], h.actor, s!"Ausbeutung unter Ausnutzung einer Freiheitsberaubung: {range6to120.text}",
     h.conf1, none⟩,
   ⟨"stgb-233a-2-attempt", [s233a2], h.actor, "Der Versuch ist strafbar", h.c1 (.all [h.confining s233a2, h.tryOf s233a2]), none⟩,
   ⟨"stgb-233a-3-qualified", [s233a3], h.actor, s!"Qualifikation: {range12to120.text}", h.c3, none⟩,
   ⟨"stgb-233a-4-less", [s233a4], h.actor,
     s!"Minder schwerer Fall: {range3to60.text} (Abs. 1) beziehungsweise {range6to120.text} (Abs. 3)", h.c4, none⟩]

namespace Examples

def sexTrade : Trafficking := { actor := "Ivo Marek", plight := .yes, recruits := .yes, sexual := .yes }
def labourTrade : Trafficking :=
  { actor := "Ivo Marek", plight := .yes, recruits := .yes, employment := .yes, ruthless := .yes, disproportion := .yes }
def prostForced : Trafficking := { actor := "Ivo Marek", plight := .yes, induced := .yes, prostitution := .yes }
def labourForced : Trafficking :=
  { actor := "Ivo Marek", plight := .yes, induced := .yes, employment := .yes, ruthless := .yes, disproportion := .yes }
def exploiter : Trafficking :=
  { actor := "Ivo Marek", plight := .yes, exploits := .yes, employment := .yes, ruthless := .yes, disproportion := .yes }
def jailer : Trafficking :=
  { actor := "Ivo Marek", confined := .yes, exploitedInConfinement := .yes, prostitution := .yes }

theorem trafficking_needs_state_act_and_purpose :
    sexTrade.basic232.established ∧
    ({ sexTrade with plight := .no } : Trafficking).basic232.established false ∧
    ({ sexTrade with plight := .no, age := 20 } : Trafficking).basic232.established ∧
    ({ sexTrade with plight := .no, age := 21 } : Trafficking).basic232.established false ∧
    ({ sexTrade with recruits := .no } : Trafficking).basic232.established false ∧
    ({ sexTrade with sexual := .no } : Trafficking).basic232.established false ∧
    ({ sexTrade with sexual := .no, organ := .yes } : Trafficking).basic232.established ∧
    ({ sexTrade with intent := .no } : Trafficking).basic232.established false := by decide +kernel

theorem exploitative_employment_needs_ruthlessness_and_disproportion :
    (labourTrade.exploitative s232Exploit).established ∧
    (({ labourTrade with ruthless := .no } : Trafficking).exploitative s232Exploit).established false ∧
    (({ labourTrade with disproportion := .no } : Trafficking).exploitative s232Exploit).established false ∧
    (({ labourTrade with employment := .no } : Trafficking).exploitative s232Exploit).established false ∧
    (exploiter.exploit233).established ∧
    (({ exploiter with disproportion := .no } : Trafficking).exploit233).established false ∧
    (({ exploiter with exploits := .no } : Trafficking).exploit233).established false ∧
    (({ exploiter with employment := .no, begging := .yes } : Trafficking).exploit233).established := by decide +kernel

theorem means_qualification_and_attempt_of_232 :
    ({ sexTrade with force := .yes } : Trafficking).means232.established ∧
    sexTrade.means232.established false ∧
    ({ sexTrade with recruits := .no, abducted := .yes } : Trafficking).means232.established ∧
    ({ sexTrade with age := 16 } : Trafficking).qual232_1.established ∧
    sexTrade.qual232_1.established false ∧
    ({ sexTrade with recruits := .no, attempted := .yes } : Trafficking).attempt232.established ∧
    ({ sexTrade with recruits := .no } : Trafficking).attempt232.established false ∧
    sexTrade.range232 = range6to60 ∧ ({ sexTrade with force := .yes } : Trafficking).range232 = range6to120 ∧
    ({ sexTrade with age := 16 } : Trafficking).range232 = range6to120 ∧
    ({ sexTrade with age := 16, guile := .yes } : Trafficking).range232 = range12to120 := by decide +kernel

theorem forced_prostitution_and_labour_need_inducement_and_means_for_abs3 :
    (prostForced.prost1).established ∧
    (({ prostForced with induced := .no } : Trafficking).prost1).established false ∧
    (({ prostForced with prostitution := .no } : Trafficking).prost1).established false ∧
    (({ prostForced with plight := .no, guile := .yes } : Trafficking).p3).established ∧
    (({ prostForced with plight := .no, age := 30 } : Trafficking).prost1).established false ∧
    (({ prostForced with guile := .no } : Trafficking).p3).established false ∧
    (({ prostForced with gang := .yes } : Trafficking).p4).established ∧
    prostForced.p4.established false ∧
    (labourForced.labour1).established ∧
    (({ labourForced with employment := .no, begging := .yes } : Trafficking).labour1).established ∧
    (({ labourForced with ruthless := .no } : Trafficking).labour1).established false ∧
    (({ labourForced with force := .yes } : Trafficking).w3).established ∧
    (labourForced.w3).established false := by decide +kernel

theorem labour_exploitation_qualifications_and_promoting :
    exploiter.e2.established false ∧
    ({ exploiter with age := 17 } : Trafficking).e2.established ∧
    ({ exploiter with withheldPay := .yes, needy := .yes } : Trafficking).e2.established ∧
    ({ exploiter with withheldPay := .yes } : Trafficking).e2.established false ∧
    ({ exploiter with commercial := .yes } : Trafficking).e2.established false ∧
    ({ exploiter with gang := .yes } : Trafficking).e2.established ∧
    ({ exploiter with age := 17, lessSevere := .yes } : Trafficking).e4.established ∧
    ({ exploiter with lessSevere := .yes } : Trafficking).e4.established ∧
    exploiter.e4.established false ∧
    ({ actor := "Eva Lenz", brokered := .yes, fostersEmployment := .yes } : Trafficking).promotingPunishable.established ∧
    ({ actor := "Eva Lenz", brokered := .yes, fostersEmployment := .yes, harsherElsewhere := .yes } : Trafficking).promotingPunishable.established false ∧
    ({ actor := "Eva Lenz", brokered := .yes, fostersEmployment := .yes, harsherElsewhere := .yes } : Trafficking).promotingExcluded.established ∧
    ({ actor := "Eva Lenz", brokered := .yes } : Trafficking).promoting.established false := by decide +kernel

theorem confinement_exploitation_needs_deprivation_and_exploitation :
    (jailer.conf1).established ∧
    (({ jailer with confined := .no } : Trafficking).conf1).established false ∧
    (({ jailer with exploitedInConfinement := .no } : Trafficking).conf1).established false ∧
    (({ jailer with prostitution := .no } : Trafficking).conf1).established false ∧
    (({ jailer with prostitution := .no, crimes := .yes } : Trafficking).conf1).established ∧
    (({ jailer with age := 15 } : Trafficking).c3).established ∧
    jailer.c3.established false ∧
    (({ jailer with age := 15, lessSevere := .yes } : Trafficking).c4).established ∧
    jailer.c4.established false := by decide +kernel

theorem ranges_and_mitigation :
    prostForced.rangeForced = range6to120 ∧
    ({ prostForced with lessSevere := .yes } : Trafficking).rangeForced = range3to60 ∧
    ({ prostForced with gang := .yes } : Trafficking).rangeForced = range12to120 ∧
    ({ prostForced with guile := .yes } : Trafficking).rangeForced = range12to120 ∧
    ({ prostForced with guile := .yes, gang := .yes } : Trafficking).rangeForced = range12up ∧
    ({ prostForced with guile := .yes, lessSevere := .yes } : Trafficking).rangeForced = range6to120 ∧
    exploiter.range233 = basic233 ∧ ({ exploiter with lessSevere := .yes } : Trafficking).range233 = less233 ∧
    ({ exploiter with gang := .yes } : Trafficking).range233 = range6to120 ∧
    ({ exploiter with gang := .yes, lessSevere := .yes } : Trafficking).range233 = range3to60 ∧
    jailer.range233a = range6to120 ∧ ({ jailer with age := 12 } : Trafficking).range233a = range12to120 ∧
    ({ jailer with lessSevere := .yes } : Trafficking).range233a = range3to60 := by decide +kernel

private def demo (id description : String) (h : Trafficking) : PackageCase :=
  ⟨"stgb-" ++ id, description, h.findings, none, [],
    ["Vorsatz, Zwangslage, Alter, Tathandlung, Ausbeutungszweck, Tatmittel, Qualifikation, Freiheitsentziehung und minder schwerer Fall sind festgestellt."]⟩

def cases : List PackageCase := [
  demo "232-sexual" "Der Täter holt eine Frau in einer Notlage im Ausland zu sich, damit sie der Prostitution nachgeht." sexTrade,
  demo "232-labour" "Der Täter bringt die Arbeiter in einer Notlage in Unterkünfte, damit sie zu Hungerlöhnen arbeiten." labourTrade,
  demo "232-not-ruthless" "Der Täter vermittelt Arbeiter zu ortsüblichen, wenn auch niedrigen Löhnen ohne Gewinnstreben." { labourTrade with ruthless := .no },
  demo "232-adult-no-plight" "Die erwachsene Frau handelt freiwillig und ohne Zwangslage." { sexTrade with plight := .no },
  demo "232-no-purpose" "Der Täter beherbergt die Frau in einer Notlage ohne Ausbeutungsabsicht." { sexTrade with sexual := .no },
  demo "232-young-victim" "Das Opfer ist zwanzig Jahre alt und befindet sich in keiner Zwangslage." { sexTrade with plight := .no, age := 20 },
  demo "232-force" "Der Täter zwingt die Frau mit Gewalt in seine Obhut, damit sie der Prostitution nachgeht." { sexTrade with force := .yes },
  demo "232-abduction" "Der Täter entführt die Frau, damit sie der Prostitution nachgeht." { sexTrade with recruits := .no, abducted := .yes },
  demo "232-minor" "Das Opfer ist sechzehn Jahre alt." { sexTrade with age := 16 },
  demo "232-gang-force" "Die Bande wirbt das Opfer mit List an." { sexTrade with guile := .yes, gang := .yes },
  demo "232-attempt" "Der Täter versucht, die Frau in seine Wohnung zu bringen, scheitert aber." { sexTrade with recruits := .no, attempted := .yes },
  demo "232a-prostitution" "Der Täter veranlasst die Frau in einer Notlage, der Prostitution nachzugehen." prostForced,
  demo "232a-attempt" "Der Täter versucht erfolglos, die Frau zur Prostitution zu veranlassen." { prostForced with induced := .no, attempted := .yes },
  demo "232a-no-inducement" "Die Frau geht aus eigenem Entschluss der Prostitution nach." { prostForced with induced := .no },
  demo "232a-guile" "Der Täter täuscht die erwachsene Frau über ihre Arbeit und veranlasst sie zur Prostitution." { prostForced with plight := .no, guile := .yes },
  demo "232a-gang" "Eine Bande veranlasst die Frau zur Prostitution." { prostForced with gang := .yes },
  demo "232a-less" "Der Täter veranlasst die Frau zur Prostitution, die Umstände sind außergewöhnlich entlastend." { prostForced with lessSevere := .yes },
  demo "232b-labour" "Der Täter veranlasst den Arbeiter in einer Notlage zu einer ausbeuterischen Beschäftigung." labourForced,
  demo "232b-attempt" "Der Täter versucht erfolglos, den Arbeiter zur Arbeit zu veranlassen." { labourForced with induced := .no, attempted := .yes },
  demo "232b-not-ruthless" "Die Arbeitsbedingungen sind nicht auffällig schlechter als üblich." { labourForced with disproportion := .no },
  demo "232b-force-begging" "Der Täter zwingt den erwachsenen Mann mit Gewalt zur Bettelei, bei der er ausgebeutet wird."
    { actor := "Ivo Marek", force := .yes, induced := .yes, begging := .yes },
  demo "232b-minor-less" "Der Täter veranlasst die Sechzehnjährige zu ausbeuterischer Arbeit; der Fall ist minder schwer." { labourForced with age := 16, lessSevere := .yes },
  demo "233-exploitation" "Der Täter lässt den Arbeiter in einer Notlage zu Hungerlöhnen arbeiten." exploiter,
  demo "233-no-disproportion" "Der Täter lässt den Arbeiter zu ortsüblichen Bedingungen arbeiten." { exploiter with disproportion := .no },
  demo "233-withheld" "Der Täter hält dem Arbeiter den Lohn vor und stürzt ihn in wirtschaftliche Not." { exploiter with withheldPay := .yes, needy := .yes },
  demo "233-withheld-no-need" "Der Täter hält dem Arbeiter den Lohn kurz zurück, ohne ihn in Not zu bringen." { exploiter with withheldPay := .yes },
  demo "233-minor" "Der Arbeiter ist siebzehn Jahre alt." { exploiter with age := 17 },
  demo "233-attempt" "Der Täter versucht erfolglos, den Arbeiter auszubeuten." { exploiter with exploits := .no, attempted := .yes },
  demo "233-less" "Der Täter beutet den Arbeiter in einem minder schweren Fall aus." { exploiter with lessSevere := .yes },
  demo "233-promoting" "Die Vermittlerin vermittelt eine ausbeuterische Beschäftigung." { actor := "Eva Lenz", brokered := .yes, fostersEmployment := .yes },
  demo "233-promoting-harsher" "Die Vermittlerin vermittelt eine ausbeuterische Beschäftigung; die Tat ist bereits anderweitig schwerer bedroht."
    { actor := "Eva Lenz", brokered := .yes, fostersEmployment := .yes, harsherElsewhere := .yes },
  demo "233a-confinement" "Der Täter sperrt die Frau ein und lässt sie der Prostitution nachgehen." jailer,
  demo "233a-no-confinement" "Die Frau ist nicht eingesperrt und geht der Prostitution nach." { jailer with confined := .no },
  demo "233a-attempt" "Der Täter versucht erfolglos, die Eingesperrte auszubeuten." { jailer with exploitedInConfinement := .no, attempted := .yes },
  demo "233a-minor" "Die eingesperrte Ausgebeutete ist fünfzehn Jahre alt." { jailer with age := 15 },
  demo "233a-less" "Der Täter beutet die eingesperrte Fünfzehnjährige in einem minder schweren Fall aus." { jailer with age := 15, lessSevere := .yes }
]

end Examples

def package : Package := ⟨"human-trafficking","Menschenhandel, Zwangsprostitution, Zwangsarbeit, Ausbeutung der Arbeitskraft und Ausbeutung unter Ausnutzung einer Freiheitsberaubung nach §§ 232 bis 233a StGB",Examples.cases⟩

end GermanLegalLean.StGB.HumanTrafficking
