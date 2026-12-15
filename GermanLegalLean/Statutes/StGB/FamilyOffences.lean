import GermanLegalLean.Statutes.StGB.Mitigation

namespace GermanLegalLean.StGB.FamilyOffences

open BGB (Branch Package PackageCase)
open Mitigation (Range)

abbrev s169Source := "stgb.169.1.1.civil-status-forgery"
abbrev s169AttemptSource := "stgb.169.2.1.attempt-punishable"
abbrev s170Source := "stgb.170.1.1.evading-maintenance"
abbrev s170PregnantSource := "stgb.170.2.1.withholding-from-pregnant"
abbrev s171Source := "stgb.171.1.neglect-of-duty"
abbrev s172Source := "stgb.172.1.married-person"
abbrev s172Nr1Source := "stgb.172.1.1.marriage-with-third"
abbrev s172Nr2Source := "stgb.172.1.2.partnership-declaration"
abbrev s172Satz2Source := "stgb.172.2.third-party-bound"
abbrev s173DescendantSource := "stgb.173.1.1.with-descendant"
abbrev s173AscendantSource := "stgb.173.2.1.with-ascendant"
abbrev s173SiblingSource := "stgb.173.2.2.siblings"
abbrev s173MinorSource := "stgb.173.3.1.minors-exempt"

/-- §§ 169, 173 Abs. 2: bis zwei Jahre oder Geldstrafe. -/
def upToTwoYears : Range := { maxMonths := 24, fineMaxRates := some 360 }
/-- §§ 170 Abs. 1, 171, 172, 173 Abs. 1: bis drei Jahre oder Geldstrafe. -/
def upToThreeYears : Range := { maxMonths := 36, fineMaxRates := some 360 }
/-- § 170 Abs. 2: bis fünf Jahre oder Geldstrafe. -/
def upToFiveYears : Range := { maxMonths := 60, fineMaxRates := some 360 }

structure Act where
  actor : String
  intent : Evidence := .yes
  -- § 169
  substitution : Evidence := .no
  falseDeclaration : Evidence := .no
  suppression : Evidence := .no
  competentAuthority : Evidence := .no
  attempted : Evidence := .no
  -- § 170
  maintenanceDuty : Evidence := .no
  evades : Evidence := .no
  endangered : Evidence := .no
  endangeredWithoutHelp : Evidence := .no
  pregnantObligor : Evidence := .no
  withheldReprehensibly : Evidence := .no
  causedAbortion : Evidence := .no
  -- § 171
  careDuty : Evidence := .no
  protegeAge : Nat := 10
  grossBreach : Evidence := .no
  dangerDevelopment : Evidence := .no
  dangerCriminal : Evidence := .no
  dangerProstitution : Evidence := .no
  -- § 172
  married : Evidence := .no
  partnership : Evidence := .no
  concludesMarriage : Evidence := .no
  declaresPartnership : Evidence := .no
  thirdBound : Evidence := .no
  -- § 173
  intercourse : Evidence := .no
  descendant : Evidence := .no
  ascendant : Evidence := .no
  relationExists : Evidence := .yes
  relationEnded : Evidence := .no
  siblings : Evidence := .no
  actorAge : Nat := 30
  deriving Repr

-- § 169
def Act.civilStatusActs (h : Act) (src : String) : Guard :=
  let authority := Guard.fact "Gegenüber einer zuständigen Personenstands- oder Feststellungsbehörde" h.competentAuthority [src]
  .any [.fact "Kind unterschoben" h.substitution [src],
        .all [.fact "Personenstand eines anderen falsch angegeben" h.falseDeclaration [src], authority],
        .all [.fact "Personenstand eines anderen unterdrückt" h.suppression [src], authority]]
def Act.civilStatus (h : Act) : Guard := .all [.fact "Vorsatz" h.intent [s169Source], h.civilStatusActs s169Source]
def Act.civilStatusAttempt (h : Act) : Guard := .all [
  .fact "Vorsatz" h.intent [s169AttemptSource], h.civilStatusActs s169AttemptSource,
  .fact "Unmittelbares Ansetzen" h.attempted [s169AttemptSource]]

-- § 170
def Act.maintenanceEvasion (h : Act) : Guard := .all [
  .fact "Vorsatz" h.intent [s170Source],
  .fact "Gesetzliche Unterhaltspflicht" h.maintenanceDuty [s170Source],
  .fact "Sich der Pflicht entzogen" h.evades [s170Source],
  .any [.fact "Lebensbedarf des Unterhaltsberechtigten gefährdet" h.endangered [s170Source],
        .fact "Lebensbedarf ohne die Hilfe anderer gefährdet" h.endangeredWithoutHelp [s170Source]]]
def Act.pregnantMaintenance (h : Act) : Guard := .all [
  .fact "Vorsatz" h.intent [s170PregnantSource],
  .fact "Einer Schwangeren zum Unterhalt verpflichtet" h.pregnantObligor [s170PregnantSource],
  .fact "Unterhalt in verwerflicher Weise vorenthalten" h.withheldReprehensibly [s170PregnantSource],
  .fact "Dadurch den Schwangerschaftsabbruch bewirkt" h.causedAbortion [s170PregnantSource]]

-- § 171
def Act.dutyNeglect (h : Act) : Guard := .all [
  .fact "Vorsatz" h.intent [s171Source],
  .fact "Fürsorge- oder Erziehungspflicht" h.careDuty [s171Source],
  .check "Schutzbefohlener unter sechzehn Jahren" (h.protegeAge < 16),
  .fact "Gröbliche Verletzung der Pflicht" h.grossBreach [s171Source],
  .any [.fact "Gefahr erheblicher Schädigung der körperlichen oder psychischen Entwicklung" h.dangerDevelopment [s171Source],
        .fact "Gefahr eines kriminellen Lebenswandels" h.dangerCriminal [s171Source],
        .fact "Gefahr, der Prostitution nachzugehen" h.dangerProstitution [s171Source]]]

-- § 172
def Act.bondIntro (h : Act) : Guard := .all [
  .fact "Vorsatz" h.intent [s172Source],
  .any [.fact "Verheiratet" h.married [s172Source], .fact "Führt eine Lebenspartnerschaft" h.partnership [s172Source]]]
def Act.bigamyMarriage (h : Act) : Guard := .all [
  h.bondIntro, .fact "Schließt mit einer dritten Person eine Ehe" h.concludesMarriage [s172Nr1Source]]
def Act.bigamyPartnership (h : Act) : Guard := .all [
  h.bondIntro, .fact "Erklärt, mit einer dritten Person eine Lebenspartnerschaft führen zu wollen" h.declaresPartnership [s172Nr2Source]]
def Act.thirdBoundCase (h : Act) : Guard := .all [
  .fact "Vorsatz" h.intent [s172Satz2Source],
  .fact "Die dritte Person ist verheiratet oder führt eine Lebenspartnerschaft" h.thirdBound [s172Satz2Source],
  .any [.fact "Schließt mit ihr die Ehe" h.concludesMarriage [s172Satz2Source],
        .fact "Erklärt, mit ihr eine Lebenspartnerschaft führen zu wollen" h.declaresPartnership [s172Satz2Source]]]
def Act.bigamy (h : Act) : Guard := .any [h.bigamyMarriage, h.bigamyPartnership, h.thirdBoundCase]

-- § 173
def Act.intercourseWith (h : Act) (src : String) (relation : Guard) : Guard := .all [
  .fact "Vorsatz" h.intent [src], .fact "Beischlaf vollzogen" h.intercourse [src], relation]
def Act.withDescendant (h : Act) : Guard :=
  h.intercourseWith s173DescendantSource (.fact "Leiblicher Abkömmling" h.descendant [s173DescendantSource])
def Act.withAscendant (h : Act) : Guard :=
  h.intercourseWith s173AscendantSource (.all [
    .fact "Leiblicher Verwandter aufsteigender Linie" h.ascendant [s173AscendantSource],
    .any [.fact "Verwandtschaftsverhältnis besteht" h.relationExists [s173AscendantSource],
          .fact "Verwandtschaftsverhältnis erloschen" h.relationEnded [s173AscendantSource]]])
def Act.withSibling (h : Act) : Guard :=
  h.intercourseWith s173SiblingSource (.fact "Leibliche Geschwister" h.siblings [s173SiblingSource])
def Act.underEighteen (h : Act) : Guard := .check "Zur Zeit der Tat noch nicht achtzehn Jahre alt" (h.actorAge < 18)
/-- Abs. 3 nimmt Abkömmlinge und Geschwister aus; der Täter nach Abs. 1 ist der Verwandte aufsteigender Linie. -/
def Act.minorExempt (h : Act) : Guard := .all [.any [h.withAscendant, h.withSibling], h.underEighteen]
def Act.incestPunishable (h : Act) : Guard :=
  .any [h.withDescendant, .all [.any [h.withAscendant, h.withSibling], .neg h.underEighteen]]

def Act.findings (h : Act) : List (Branch String) :=
  let b := fun (id src : String) (out : String) (g : Guard) => (⟨id, [src], h.actor, out, g, none⟩ : Branch String)
  [b "stgb-169-1" s169Source s!"Personenstandsfälschung: {upToTwoYears.text}" h.civilStatus,
   b "stgb-169-2" s169AttemptSource "Der Versuch der Personenstandsfälschung ist strafbar" h.civilStatusAttempt,
   b "stgb-170-1" s170Source s!"Verletzung der Unterhaltspflicht: {upToThreeYears.text}" h.maintenanceEvasion,
   b "stgb-170-2" s170PregnantSource s!"Unterhaltsvorenthaltung gegenüber Schwangerer mit Abbruch: {upToFiveYears.text}" h.pregnantMaintenance,
   b "stgb-171" s171Source s!"Verletzung der Fürsorge- oder Erziehungspflicht: {upToThreeYears.text}" h.dutyNeglect,
   b "stgb-172-1" s172Source "Täter ist verheiratet oder führt eine Lebenspartnerschaft" h.bondIntro,
   b "stgb-172-1-1" s172Nr1Source s!"Doppelehe: {upToThreeYears.text}" h.bigamyMarriage,
   b "stgb-172-1-2" s172Nr2Source s!"Doppelte Lebenspartnerschaft: {upToThreeYears.text}" h.bigamyPartnership,
   b "stgb-172-2" s172Satz2Source s!"Verbindung mit einer gebundenen dritten Person: {upToThreeYears.text}" h.thirdBoundCase,
   b "stgb-173-1" s173DescendantSource s!"Beischlaf mit leiblichem Abkömmling: {upToThreeYears.text}" h.withDescendant,
   b "stgb-173-2-1" s173AscendantSource s!"Beischlaf mit leiblichem Verwandten aufsteigender Linie: {upToTwoYears.text}" h.withAscendant,
   b "stgb-173-2-2" s173SiblingSource s!"Beischlaf zwischen leiblichen Geschwistern: {upToTwoYears.text}" h.withSibling,
   b "stgb-173-3" s173MinorSource "Straflos: Abkömmling oder Geschwister unter achtzehn Jahren" h.minorExempt]

namespace Examples

def substituter : Act := { actor := "Berta Lang", substitution := .yes }
def declarer : Act := { actor := "Karl Pohl", falseDeclaration := .yes, competentAuthority := .yes }
def payer : Act := { actor := "Dirk Arnold", maintenanceDuty := .yes, evades := .yes, endangered := .yes }
def pregnantPayer : Act := { actor := "Jonas Reif", pregnantObligor := .yes, withheldReprehensibly := .yes, causedAbortion := .yes }
def carer : Act := { actor := "Rita Sommer", careDuty := .yes, protegeAge := 12, grossBreach := .yes, dangerDevelopment := .yes }
def spouse : Act := { actor := "Max Heinz", married := .yes, concludesMarriage := .yes }
def parent : Act := { actor := "Olaf Brand", intercourse := .yes, descendant := .yes }

theorem civil_status_needs_act_and_authority :
    substituter.civilStatus.established ∧ declarer.civilStatus.established ∧
    ({ declarer with suppression := .yes, falseDeclaration := .no } : Act).civilStatus.established ∧
    ({ declarer with competentAuthority := .no } : Act).civilStatus.established false ∧
    ({ substituter with substitution := .no } : Act).civilStatus.established false ∧
    ({ substituter with intent := .no } : Act).civilStatus.established false ∧
    ({ substituter with attempted := .yes } : Act).civilStatusAttempt.established ∧
    substituter.civilStatusAttempt.established false ∧ upToTwoYears.maxMonths = 24 := by decide +kernel

theorem maintenance_needs_duty_evasion_and_endangerment :
    payer.maintenanceEvasion.established ∧
    ({ payer with endangered := .no, endangeredWithoutHelp := .yes } : Act).maintenanceEvasion.established ∧
    ({ payer with endangered := .no } : Act).maintenanceEvasion.established false ∧
    ({ payer with maintenanceDuty := .no } : Act).maintenanceEvasion.established false ∧
    ({ payer with evades := .no } : Act).maintenanceEvasion.established false ∧
    pregnantPayer.pregnantMaintenance.established ∧
    ({ pregnantPayer with causedAbortion := .no } : Act).pregnantMaintenance.established false ∧
    ({ pregnantPayer with withheldReprehensibly := .no } : Act).pregnantMaintenance.established false ∧
    ({ pregnantPayer with pregnantObligor := .no } : Act).pregnantMaintenance.established false := by decide +kernel

theorem duty_neglect_needs_under_sixteen_and_danger :
    carer.dutyNeglect.established ∧
    ({ carer with dangerDevelopment := .no, dangerCriminal := .yes } : Act).dutyNeglect.established ∧
    ({ carer with dangerDevelopment := .no, dangerProstitution := .yes } : Act).dutyNeglect.established ∧
    ({ carer with protegeAge := 15 } : Act).dutyNeglect.established ∧
    ({ carer with protegeAge := 16 } : Act).dutyNeglect.established false ∧
    ({ carer with grossBreach := .no } : Act).dutyNeglect.established false ∧
    ({ carer with dangerDevelopment := .no } : Act).dutyNeglect.established false ∧
    ({ carer with careDuty := .no } : Act).dutyNeglect.established false := by decide +kernel

theorem bigamy_needs_bond_and_new_union :
    spouse.bigamyMarriage.established ∧
    ({ spouse with married := .no, partnership := .yes, concludesMarriage := .no, declaresPartnership := .yes } : Act).bigamyPartnership.established ∧
    ({ spouse with married := .no, thirdBound := .yes } : Act).thirdBoundCase.established ∧
    ({ spouse with married := .no } : Act).bigamy.established false ∧
    ({ spouse with concludesMarriage := .no } : Act).bigamy.established false ∧
    ({ spouse with married := .no, concludesMarriage := .no, thirdBound := .yes } : Act).bigamy.established false := by decide +kernel

theorem incest_needs_relation_and_adult_actor :
    parent.withDescendant.established ∧ parent.incestPunishable.established ∧
    ({ parent with descendant := .no, ascendant := .yes } : Act).incestPunishable.established ∧
    ({ parent with descendant := .no, ascendant := .yes, relationExists := .no, relationEnded := .yes } : Act).withAscendant.established ∧
    ({ parent with descendant := .no, siblings := .yes } : Act).incestPunishable.established ∧
    ({ parent with descendant := .no, ascendant := .yes, actorAge := 17 } : Act).minorExempt.established ∧
    ({ parent with descendant := .no, ascendant := .yes, actorAge := 17 } : Act).incestPunishable.established false ∧
    ({ parent with descendant := .no, siblings := .yes, actorAge := 18 } : Act).incestPunishable.established ∧
    ({ parent with intercourse := .no } : Act).incestPunishable.established false ∧
    ({ parent with descendant := .no } : Act).incestPunishable.established false := by decide +kernel

private def demo (id description : String) (h : Act) : PackageCase :=
  ⟨"stgb-" ++ id, description, h.findings, none, [],
    ["Vorsatz, Personenstandsverhältnisse, Unterhaltspflicht, Gefährdung des Lebensbedarfs, Verwandtschaft, Ehe- oder Partnerschaftsbestand und Alter sind festgestellt."]⟩

def cases : List PackageCase := [
  demo "169-substitution" "Die Mutter schiebt der Familie ein fremdes Kind als eigenes unter." substituter,
  demo "169-false-declaration" "Der Vater gibt dem Standesamt einen falschen Personenstand des Kindes an." declarer,
  demo "169-no-authority" "Die falsche Angabe über den Personenstand wird nur gegenüber Nachbarn gemacht." { declarer with competentAuthority := .no },
  demo "169-attempt" "Der Täter setzt zur Falschangabe beim Standesamt an, wird aber gestoppt." { substituter with attempted := .yes },
  demo "170-evasion" "Der Vater zahlt seit Monaten keinen Kindesunterhalt; das Kind ist ohne Hilfe nicht versorgt." payer,
  demo "170-without-help" "Die Großeltern springen ein; ohne sie wäre der Lebensbedarf gefährdet." { payer with endangered := .no, endangeredWithoutHelp := .yes },
  demo "170-no-endangerment" "Der Vater zahlt zu wenig, der Bedarf ist aber auch ohne Hilfe gedeckt." { payer with endangered := .no },
  demo "170-no-duty" "Es besteht keine gesetzliche Unterhaltspflicht." { payer with maintenanceDuty := .no },
  demo "170-pregnant-abortion" "Der Unterhaltspflichtige verweigert der Schwangeren verwerflich den Unterhalt; sie bricht die Schwangerschaft ab." pregnantPayer,
  demo "170-pregnant-no-causation" "Die Schwangere bricht aus anderen Gründen ab." { pregnantPayer with causedAbortion := .no },
  demo "171-neglect" "Die Mutter vernachlässigt ihr zwölfjähriges Kind gröblich; seine Entwicklung ist erheblich gefährdet." carer,
  demo "171-prostitution" "Die Erziehungsberechtigte duldet, dass die Fünfzehnjährige der Prostitution nachgeht." { carer with protegeAge := 15, dangerDevelopment := .no, dangerProstitution := .yes },
  demo "171-sixteen" "Das Kind ist bereits sechzehn Jahre alt." { carer with protegeAge := 16 },
  demo "171-no-gross-breach" "Die Pflichtverletzung ist nicht gröblich." { carer with grossBreach := .no },
  demo "171-no-danger" "Das Kind ist nicht gefährdet." { carer with dangerDevelopment := .no },
  demo "172-bigamy" "Der Verheiratete schließt mit einer weiteren Person die Ehe." spouse,
  demo "172-partnership-declaration" "Der in Lebenspartnerschaft Lebende erklärt gegenüber der zuständigen Stelle, mit einer dritten Person eine Lebenspartnerschaft führen zu wollen." { spouse with married := .no, partnership := .yes, concludesMarriage := .no, declaresPartnership := .yes },
  demo "172-third-bound" "Der Ledige heiratet eine Person, die bereits verheiratet ist." { spouse with married := .no, thirdBound := .yes },
  demo "172-not-bound" "Der Ledige heiratet eine ebenfalls ungebundene Person." { spouse with married := .no },
  demo "172-no-new-bond" "Der Verheiratete schließt keine neue Ehe." { spouse with concludesMarriage := .no },
  demo "173-descendant" "Der Vater vollzieht den Beischlaf mit seiner leiblichen Tochter." parent,
  demo "173-ascendant" "Der erwachsene Sohn vollzieht den Beischlaf mit seiner leiblichen Mutter." { parent with descendant := .no, ascendant := .yes },
  demo "173-ascendant-ended" "Das rechtliche Verwandtschaftsverhältnis ist durch Adoption erloschen, die leibliche Verwandtschaft besteht." { parent with descendant := .no, ascendant := .yes, relationExists := .no, relationEnded := .yes },
  demo "173-siblings" "Leibliche erwachsene Geschwister vollziehen den Beischlaf." { parent with descendant := .no, siblings := .yes },
  demo "173-minor-descendant" "Die sechzehnjährige Tochter vollzieht den Beischlaf mit ihrem leiblichen Vater." { parent with descendant := .no, ascendant := .yes, actorAge := 16 },
  demo "173-no-intercourse" "Vater und Tochter vollziehen keinen Beischlaf." { parent with intercourse := .no },
  demo "173-not-relative" "Der Beischlaf wird mit einer nicht verwandten Person vollzogen." { parent with descendant := .no }
]

end Examples

def package : Package := ⟨"family-offences","Personenstandsfälschung, Verletzung der Unterhaltspflicht, Verletzung der Fürsorge- oder Erziehungspflicht, Doppelehe und Beischlaf zwischen Verwandten nach §§ 169 bis 173 StGB",Examples.cases⟩

end GermanLegalLean.StGB.FamilyOffences
