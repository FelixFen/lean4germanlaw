import GermanLegalLean.Statutes.BGB.RelativeSupport

namespace GermanLegalLean.BGB.MaintenanceOutsideMarriage

open RelativeSupport (AtClaim Review)
open FamilySupport (fact gap)
open Obligations (Datum)

abbrev applicabilitySource := "bgb.1615a.0.1.general-rules-where-marital-filiation-and-parents-marriage-absent"
abbrev exceptionSource := "bgb.1615a.0.1.subsequent-special-maintenance-provisions-prevail"

structure FamilyKey where
  child : String
  mother : String
  father : String
  familyFile : String
  deriving BEq, Repr

structure FamilyScope where
  context : AtClaim
  family : FamilyKey
  noFatherByMarriageAtBirthUnder1592NumberOne : Evidence := .unknown
  noFatherByDeathOfSpouseUnder1593 : Evidence := .unknown
  parentsDidNotConceiveThisChildDuringTheirMarriage : Evidence := .unknown
  parentsDidNotMarryEachOtherAfterTheBirth : Evidence := .unknown
  thisMaintenanceQuestionConcernsPreciselyThisFamily : Evidence := .unknown
  deriving Repr

def FamilyScope.applies (p : FamilyScope) (r : Review) : Guard :=
  let s := applicabilitySource
  if !p.context.matches r then gap s "Gesondert geprüfte familiäre Lage betrifft genau diesen Unterhaltsanspruch und Zeitpunkt"
  else .all [r.bound s,
    .check "Kind sowie konkrete Eltern sind je bestimmt und betreffen genau die erfasste Familienakte"
      (!p.family.child.isEmpty && !p.family.mother.isEmpty && !p.family.father.isEmpty && !p.family.familyFile.isEmpty &&
        p.family.child != p.family.mother && p.family.child != p.family.father && p.family.mother != p.family.father),
    fact s "Die konkret geprüfte Unterhaltsfrage gehört zum Kind und zu genau dieser erfassten Elternbeziehung"
      p.thisMaintenanceQuestionConcernsPreciselyThisFamily,
    fact s "Vaterschaft einer mit der Mutter bei der Geburt verheirateten Person nach § 1592 Nr. 1 besteht in dieser Familienakte nicht"
      p.noFatherByMarriageAtBirthUnder1592NumberOne,
    fact s "Vaterschaft nach Auflösung einer Ehe durch Tod gemäß § 1593 besteht bei diesem Kind nicht"
      p.noFatherByDeathOfSpouseUnder1593,
    fact s "Die beurteilten Eltern haben dieses Kind nicht während ihrer miteinander bestehenden Ehe gezeugt"
      p.parentsDidNotConceiveThisChildDuringTheirMarriage,
    fact s "Die konkret beurteilten Eltern haben auch nach der Geburt im rechtlich geprüften Zeitraum nicht miteinander geheiratet"
      p.parentsDidNotMarryEachOtherAfterTheBirth]

inductive SpecialProvision where | birthMaintenance | mothersFuneral | preservedBeforeBirth
  deriving BEq, Repr

structure RuleSelection where
  forFamily : FamilyKey
  context : AtClaim
  legallyDifferentProvision : Datum (Option SpecialProvision)
  actuallyModifiesThisQuestion : Evidence := .unknown
  allOtherPotentialDeviationsExamined : Evidence := .unknown
  deriving Repr

private def RuleSelection.noDeviation (a : RuleSelection) : Guard :=
  if a.actuallyModifiesThisQuestion == .yes || a.actuallyModifiesThisQuestion == .disputed then
    fact exceptionSource "Die Akte verzeichnet zugleich keine Sonderregel und einen positiven oder streitigen Abweichungsbefund" .disputed
  else if a.allOtherPotentialDeviationsExamined == .yes then
    fact exceptionSource "Die rechtlich vollständige Prüfung ergibt für genau diesen Anspruchsteil keine abweichende Sonderregel" .yes
  else if a.allOtherPotentialDeviationsExamined == .disputed then
    fact exceptionSource "Vollständigkeit der Prüfung möglicher abweichender Sondervorschriften ist streitig" .disputed
  else gap exceptionSource "Es ist noch offen, ob die konkret einschlägigen Sondervorschriften vollständig geprüft sind"

def RuleSelection.generalRulesApply (a : RuleSelection) (p : FamilyScope) (r : Review) : Guard :=
  if a.forFamily != p.family || !a.context.matches r then gap exceptionSource "Vorrangprüfung ist genau diesem Familienverhältnis und der Unterhaltsfrage zugeordnet"
  else .all [p.applies r,
    a.legallyDifferentProvision.checked "Geprüfter Vorrang einer konkret einschlägigen Sondervorschrift" [exceptionSource] fun
      | none => a.noDeviation
      | some _ =>
        let applies := fact exceptionSource "Die konkret zugeordnete Sondervorschrift sieht für diesen Teil eine abweichende Rechtsfolge vor"
          a.actuallyModifiesThisQuestion
        if applies.established false then .all [.deny applies,
          fact exceptionSource "Andere möglicherweise abweichende Sondervorschriften sind für genau diesen Teil geprüft und greifen nicht"
            (if a.allOtherPotentialDeviationsExamined == .no then .unknown else a.allOtherPotentialDeviationsExamined)]
        else .deny applies]

def RuleSelection.priorityOf (a : RuleSelection) (p : FamilyScope) (r : Review) (queried : SpecialProvision) : Guard :=
  if a.forFamily != p.family || !a.context.matches r then gap exceptionSource "Geprüfter Vorrang betrifft genau die konkret bezeichnete Familie und Unterhaltsfrage"
  else .all [p.applies r,
    a.legallyDifferentProvision.checked "Eine für diese konkret geprüfte Frage rechtlich abweichende Sondervorschrift" [exceptionSource] fun
      | none => .deny a.noDeviation
      | some found => .all [
        .check "Die mit ihrer besonderen Rechtsfolge erfasste Vorschrift entspricht der konkret abgefragten" (found == queried),
        fact exceptionSource "Diese Sondervorschrift verdrängt im ausgewiesenen Umfang die allgemeinen Vorschriften" a.actuallyModifiesThisQuestion]]

end GermanLegalLean.BGB.MaintenanceOutsideMarriage
