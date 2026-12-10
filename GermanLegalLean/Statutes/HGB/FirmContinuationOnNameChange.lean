import GermanLegalLean.Statutes.HGB.CompanyRegister

namespace GermanLegalLean.HGB.FirmContinuationOnNameChange

open BGB (PackageCase)
open BGB.AvoidanceGrounds (Moment Observation)
open CompanyRegister (Assessment)

abbrev source := "hgb.21.1.continuation-after-name-change-of-same-person"

inductive NamedRole where
  | owner | partner | unrelated | unresolved
  deriving Repr

def NamedRole.covered (r : NamedRole) : Guard :=
  match r with
  | .owner | .partner =>
    .fact "Die namensgebende Person ist Geschäftsinhaber oder Gesellschafter" .yes [source]
  | .unrelated => .fact "Die namensgebende Person ist Geschäftsinhaber oder Gesellschafter" .no [source]
  | .unresolved => .fact "Die Stellung der namensgebenden Person im Unternehmen ist ungeklärt" .unknown [source]

structure NameChange where
  assessment : Assessment
  business : String
  firmBefore : String
  continuedFirm : String
  namedRole : NamedRole
  personBefore : String
  personAfter : String
  formerName : String
  updatedName : String
  priorFirmUse : Observation
  effectiveChange : Observation
  formerNameIsPartOfFirm : Evidence := .unknown
  derivesFromLegalNameChange : Evidence := .unknown
  sameBusinessContinues : Evidence := .unknown
  deriving Repr

def NameChange.sameNameBearer (a : NameChange) : Guard := .all [
  a.namedRole.covered,
  .check "Die namensgebende Person ist über den Namenswechsel hinweg dieselbe"
    (!a.personBefore.isEmpty && a.personBefore == a.personAfter),
  .check "Früherer und geänderter Name sind bezeichnet und unterscheiden sich"
    (!a.formerName.isEmpty && !a.updatedName.isEmpty && a.formerName != a.updatedName),
  .fact "Es handelt sich um eine rechtlich wirksame Änderung des Namens dieser Person"
    a.derivesFromLegalNameChange [source]]

def NameChange.previousFirm (a : NameChange) : Guard := .all [
  .check "Der fortgeführte Betrieb und seine bisherige Firma sind bestimmt"
    (!a.business.isEmpty && !a.firmBefore.isEmpty && a.continuedFirm == a.firmBefore),
  .fact "Die bisherige Firma enthält den früheren Namen dieser Person" a.formerNameIsPartOfFirm [source],
  .fact "Es handelt sich weiterhin um denselben Betrieb" a.sameBusinessContinues [source],
  a.priorFirmUse.seen a.assessment.asOf "Die bisherige Firma wurde bereits geführt" [source],
  a.effectiveChange.seen a.assessment.asOf "Die Änderung des Namens ist am Prüfungsstichtag wirksam" [source],
  match a.priorFirmUse.when?, a.effectiveChange.when? with
  | some usedAt, some changedAt => .check "Der Betrieb führte die bisherige Firma bereits vor der Namensänderung"
      (!changedAt.noLaterThan usedAt)
  | _, _ => .fact "Die zeitliche Reihenfolge von Firmenführung und Namensänderung ist belegt" .unknown [source]]

def NameChange.continuationAllowed (a : NameChange) : Guard :=
  .all [a.assessment.scope source, a.sameNameBearer, a.previousFirm]

namespace Examples

def assessment : Assessment :=
  ⟨"Firmensache · Werth",CommercialBusiness.Examples.evaluation,.yes⟩
def firmUsed : Moment := ⟨date("2026-03-01"),0⟩
def changeEffective : Moment := ⟨date("2026-05-01"),0⟩
def newCivilName : NameChange :=
  ⟨assessment,"Maschinenbau Werth","Werth Maschinenbau e.K.","Werth Maschinenbau e.K.",.owner,
    "Person 17","Person 17","Werth","Sievers",.occurred firmUsed,.occurred changeEffective,.yes,.yes,.yes⟩
def renamedPartner : NameChange :=
  { newCivilName with
    namedRole := .partner
    firmBefore := "Werth Maschinenbau OHG"
    continuedFirm := "Werth Maschinenbau OHG" }
def differentPerson : NameChange := { newCivilName with personAfter := "Person 18" }
def unrelatedPerson : NameChange := { newCivilName with namedRole := .unrelated }
def unwrittenName : NameChange :=
  { newCivilName with
    firmBefore := "Nordstern Maschinenbau e.K."
    continuedFirm := "Nordstern Maschinenbau e.K."
    formerNameIsPartOfFirm := .no }
def noNameChange : NameChange := { newCivilName with updatedName := newCivilName.formerName }
def nameNotEffective : NameChange :=
  { newCivilName with effectiveChange := .occurred ⟨date("2027-01-03"),0⟩ }
def firstUseAfterChange : NameChange :=
  { newCivilName with priorFirmUse := .occurred ⟨date("2026-05-02"),0⟩ }
def previouslyUsedTimingUnknown : NameChange := { newCivilName with priorFirmUse := .unknown }
def differentFirm : NameChange := { newCivilName with continuedFirm := "Nordstern Maschinenbau e.K." }
def differentBusiness : NameChange := { newCivilName with sameBusinessContinues := .no }

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem a_previously_used_firm_may_continue_on_a_proved_name_change_of_the_same_owner_or_partner :
    newCivilName.continuationAllowed.established ∧ renamedPartner.continuationAllowed.established ∧
    differentPerson.continuationAllowed.established false ∧ unrelatedPerson.continuationAllowed.established false ∧
    unwrittenName.continuationAllowed.established false ∧ noNameChange.continuationAllowed.established false ∧
    nameNotEffective.continuationAllowed.established false ∧ firstUseAfterChange.continuationAllowed.established false ∧
    differentFirm.continuationAllowed.established false ∧ differentBusiness.continuationAllowed.established false ∧
    !(previouslyUsedTimingUnknown.continuationAllowed.established ||
      previouslyUsedTimingUnknown.continuationAllowed.established false) := by decide

private def row (id details : String) (a : NameChange) : PackageCase :=
  ⟨"hgb-firm-rename-" ++ id,details,
    [a.assessment.finding source [source] "Die bisherige Firma darf nach der Namensänderung fortgeführt werden" a.continuationAllowed],
    a.assessment.asOf.tick?,[],[]⟩

def cases : List PackageCase := [
  row "same-owner-changes-name" "Die Einzelkauffrau führt nach Änderung ihres Familiennamens die bestehende Firma weiter." newCivilName,
  row "same-partner-changes-name" "Der in der OHG-Firma benannte Gesellschafter führt einen geänderten Familiennamen." renamedPartner,
  row "new-owner" "Der Name wechselt, weil eine andere Person Inhaberin des Geschäfts wird." differentPerson,
  row "third-person-changes-name" "Die Namensänderung betrifft eine Person außerhalb des Unternehmens und seines Gesellschafterkreises." unrelatedPerson,
  row "old-name-not-in-firm" "Der frühere Familienname ist in der bisherigen Firma nicht enthalten." unwrittenName,
  row "no-change" "Der behauptete neue Name stimmt mit dem früheren Namen überein." noNameChange,
  row "change-in-future" "Die Änderung wird erst nach dem Stichtag wirksam." nameNotEffective,
  row "firm-first-used-after-change" "Die Bezeichnung wurde erstmals nach der Namensänderung als Firma geführt." firstUseAfterChange,
  row "firm-age-open" "Ob die Firma vor der Namensänderung bereits geführt wurde, bleibt offen." previouslyUsedTimingUnknown,
  row "different-trading-name" "Unter Berufung auf § 21 soll eine gänzlich andere Firma angenommen werden." differentFirm,
  row "different-business" "Die Nutzung der bisherigen Firma ist für einen anderen Betrieb vorgesehen." differentBusiness
]

end Examples

def package : BGB.Package :=
  ⟨"firm-continuation-on-name-change","Firmenfortführung bei Namensänderung nach § 21 HGB",Examples.cases⟩

end GermanLegalLean.HGB.FirmContinuationOnNameChange
