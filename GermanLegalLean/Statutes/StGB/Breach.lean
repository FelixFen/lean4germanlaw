import GermanLegalLean.Statutes.StGB.Fraud

namespace GermanLegalLean.StGB.Breach

open BGB (Branch Package PackageCase)
open Mitigation (Range)

abbrev abuseSource := "stgb.266.1.1.abuse-of-authority"
abbrev breachSource := "stgb.266.1.1.breach-of-fiduciary-duty"
abbrev seriousSource := "stgb.266.2.1.serious-case-by-reference"
abbrev complaintSource := "stgb.266.2.1.petty-value-and-complaint-apply"

structure Conduct where
  actor : String
  /-- Vermögensbetreuungspflicht: Hauptpflicht von einigem Gewicht mit Raum für Selbständigkeit; die bloße Schuldnerstellung genügt nicht. -/
  fiduciaryDuty : Evidence := .yes
  /-- Missbrauchstatbestand: Befugnis aus Gesetz, behördlichem Auftrag oder Rechtsgeschäft, über fremdes Vermögen zu verfügen oder zu verpflichten. -/
  authority : Evidence := .no
  authorityAbused : Evidence := .no
  /-- Treubruchstatbestand: Pflichtverletzung. -/
  dutyBreached : Evidence := .no
  /-- Einverständnis des Geschäftsherrn nimmt der Handlung die Pflichtwidrigkeit. -/
  principalConsent : Evidence := .no
  /-- Vermögensnachteil beim Betreuten (Gesamtsaldierung). -/
  disadvantage : Evidence := .yes
  /-- Der Nachteil trifft den, dessen Vermögensinteressen der Täter zu betreuen hat. -/
  disadvantageToPrincipal : Evidence := .yes
  intent : Evidence := .yes
  /-- Regelbeispiele nach § 263 Abs. 3 Satz 2 Nr. 1 bis 5 (entsprechend). -/
  regularExamples : List Nat := []
  regularEffectRebutted : Evidence := .no
  petty : Evidence := .no
  relative : Evidence := .no
  publicInterest : Evidence := .no
  deriving Repr

def basicRange : Range := Fraud.basicRange
def seriousRange : Range := Fraud.seriousRange

def Conduct.common (c : Conduct) (source : String) : List Guard := [
  .fact "Vermögensbetreuungspflicht gegenüber dem Betreuten" c.fiduciaryDuty [source],
  .deny (.fact "Der Betreute ist mit dem Verhalten einverstanden" c.principalConsent [source]),
  .fact "Dem Betreuten entsteht ein Vermögensnachteil" c.disadvantage [source],
  .fact "Der Nachteil trifft den, dessen Vermögensinteressen der Täter zu betreuen hat" c.disadvantageToPrincipal [source],
  .fact "Vorsatz" c.intent [source]]

def Conduct.abuse (c : Conduct) : Guard := .all (c.common abuseSource ++ [
  .fact "Eingeräumte Befugnis, über fremdes Vermögen zu verfügen oder zu verpflichten" c.authority [abuseSource],
  .fact "Die Befugnis wird mißbraucht" c.authorityAbused [abuseSource]])

def Conduct.breach (c : Conduct) : Guard := .all (c.common breachSource ++ [
  .fact "Die Pflicht, fremde Vermögensinteressen wahrzunehmen, wird verletzt" c.dutyBreached [breachSource]])

def Conduct.breachOfTrust (c : Conduct) : Guard := .any [c.abuse, c.breach]

/-- § 263 Abs. 3 und § 243 Abs. 2 entsprechend. -/
def Conduct.seriousCase (c : Conduct) : Guard := .all [
  c.breachOfTrust,
  .check "Ein Regelbeispiel des § 263 Abs. 3 Satz 2 ist verwirklicht" (c.regularExamples.any (fun n => 1 ≤ n && n ≤ 5)),
  .deny (.fact "Die Tat bezieht sich auf einen geringwertigen Vermögenswert (§ 243 Abs. 2 entsprechend)" c.petty [seriousSource]),
  .deny (.fact "Die Regelwirkung ist widerlegt" c.regularEffectRebutted [seriousSource])]

def Conduct.complaintRequired (c : Conduct) : Guard := .all [
  c.breachOfTrust,
  .any [
    .fact "Angehöriger, Vormund, Betreuer oder häusliche Gemeinschaft (§ 247 entsprechend)" c.relative [complaintSource],
    .all [.fact "Der Vermögenswert ist geringwertig (§ 248a entsprechend)" c.petty [complaintSource],
          .deny (.fact "Die Strafverfolgungsbehörde bejaht das besondere öffentliche Interesse"
            c.publicInterest [complaintSource])]]]

def Conduct.findings (c : Conduct) : List (Branch String) :=
  [⟨"stgb-266-abuse", [abuseSource], c.actor,
     s!"Untreue (Mißbrauchstatbestand): {basicRange.text}", c.abuse, none⟩,
   ⟨"stgb-266-breach", [breachSource], c.actor,
     s!"Untreue (Treubruchstatbestand): {basicRange.text}", c.breach, none⟩,
   ⟨"stgb-266-serious", [seriousSource], c.actor,
     s!"Besonders schwerer Fall der Untreue: {seriousRange.text}", c.seriousCase, none⟩,
   ⟨"stgb-266-complaint", [complaintSource], c.actor,
     "Die Tat wird nur auf Antrag verfolgt", c.complaintRequired, none⟩]

namespace Examples

def attorney : Conduct := { actor := "Dirk Maurer", authority := .yes, authorityAbused := .yes }
def manager : Conduct := { actor := "Ines Vogt", dutyBreached := .yes }

theorem abuse_of_authority_needs_a_fiduciary_duty :
    attorney.abuse.established ∧
    ({ attorney with fiduciaryDuty := .no } : Conduct).abuse.established false ∧
    ({ attorney with authority := .no } : Conduct).abuse.established false := by decide

theorem breach_of_duty_fails_with_consent_or_without_disadvantage :
    manager.breach.established ∧
    ({ manager with principalConsent := .yes } : Conduct).breach.established false ∧
    ({ manager with disadvantage := .no } : Conduct).breach.established false := by decide

theorem large_scale_loss_is_especially_serious_unless_petty :
    ({ manager with regularExamples := [2] } : Conduct).seriousCase.established ∧
    ({ manager with regularExamples := [2], petty := .yes } : Conduct).seriousCase.established false ∧
    ({ manager with regularExamples := [] } : Conduct).seriousCase.established false ∧
    seriousRange.minMonths = 6 := by decide

theorem relatives_and_petty_losses_need_a_complaint :
    ({ manager with relative := .yes } : Conduct).complaintRequired.established ∧
    ({ manager with relative := .yes, publicInterest := .yes } : Conduct).complaintRequired.established ∧
    ({ manager with petty := .yes, publicInterest := .yes } : Conduct).complaintRequired.established false ∧
    manager.complaintRequired.established false := by decide

private def demo (id description : String) (c : Conduct) : PackageCase :=
  ⟨"stgb-" ++ id, description, c.findings, none, [],
    ["Betreuungspflicht, Befugnis, Pflichtverletzung, Einverständnis, Nachteil und Regelbeispiele sind festgestellt."]⟩

def cases : List PackageCase := [
  demo "266-attorney" "Dirk Maurer überweist als Generalbevollmächtigter Vermögen seines Auftraggebers auf ein eigenes Konto." attorney,
  demo "266-manager" "Ines Vogt, Geschäftsführerin, zahlt Gesellschaftsgeld für private Zwecke aus." manager,
  demo "266-ordinary-debtor" "Dirk Maurer zahlt eine Kaufpreisschuld nicht; er ist bloßer Vertragsschuldner ohne Betreuungspflicht."
    { attorney with fiduciaryDuty := .no, authorityAbused := .no },
  demo "266-no-disadvantage" "Ines Vogt entnimmt Geld, legt aber den vollen Gegenwert sofort zurück; es entsteht kein Nachteil."
    { manager with disadvantage := .no },
  demo "266-consent" "Alle Gesellschafter haben der Auszahlung zugestimmt." { manager with principalConsent := .yes },
  demo "266-large-scale" "Ines Vogt verursacht einen Vermögensverlust großen Ausmaßes bei der Gesellschaft."
    { manager with regularExamples := [2] },
  demo "266-petty-no-serious" "Ein Regelbeispiel läge vor, der Schaden ist aber geringwertig; die Strafzumessungsregel entfällt."
    { manager with regularExamples := [2], petty := .yes },
  demo "266-relative" "Ines Vogt schädigt das Vermögen ihrer Mutter, die sie als Betreuerin vertritt."
    { manager with relative := .yes },
  demo "266-petty-complaint" "Geringwertiger Nachteil; die Staatsanwaltschaft verneint das öffentliche Interesse."
    { manager with petty := .yes },
  demo "266-no-authority" "Dirk Maurer handelt ohne Vertretungsmacht; die Befugnis fehlt, und eine Pflichtverletzung ist nicht festgestellt."
    { attorney with authority := .no }
]

end Examples

def package : Package := ⟨"breach-of-trust","Untreue nach § 266 StGB",Examples.cases⟩

end GermanLegalLean.StGB.Breach
