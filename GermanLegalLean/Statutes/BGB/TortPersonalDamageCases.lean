import GermanLegalLean.Statutes.BGB.TortPersonalDamage
import GermanLegalLean.Statutes.BGB.TortFoundationsCases

namespace GermanLegalLean.BGB.TortPersonalDamageCases

open TortFoundations TortSpecialGrounds TortAccountability
open TortFoundationsCases (event asOf)
open TortMultipleDebtors (Loss)
open TortPersonalDamage
open AnnuityPeriods (Period LifeEvidence)

def bodilyKey : IncidentKey := ⟨"Vorfall Werkbühne","Fehlerhafte Freigabe","Runa","Lea","Folgen der Handverletzung"⟩
def bodilyHarm : Harm :=
  ⟨bodilyKey,event bodilyKey.conductId 100,event "Wirtschaftliche Verletzungsfolgen" 112,.yes,.yes,.yes⟩
def bodilyEvent := event "Konkrete Handverletzung" 105
def bodilyWrong : RightInjury := ⟨bodilyKey,.body,bodilyEvent,.yes,.yes,.yes,.yes,.yes⟩
private def fault : Fault := ⟨bodilyKey,.right .body,100,.no,.yes⟩
private def responsible : Accountability :=
  ⟨⟨bodilyKey,100,.no,.no,.no⟩,.disproved .yes,⟨bodilyKey,100,.found 26,.establishedOtherwise .yes,.yes⟩⟩
def harmKey : InjuryKey := ⟨.fromHarm bodilyHarm,bodilyEvent.name,bodilyKey.injured,bodilyKey.responsible⟩
def harmed : TortInjury := .fromOrdinary harmKey bodilyEvent .body (.right bodilyHarm bodilyWrong fault) responsible asOf .yes .yes
private def lostEarnings : CareerLoss :=
  ⟨harmKey,"Verdienstausfall im Atelier",.lossOfEarnings,event "Konkreter Erwerbsnachteil" 114,.yes,.yes,.found 5800,"EUR"⟩
private def lostAdvancement : CareerLoss :=
  {lostEarnings with expense := "Versagte Beförderung",kind := .lostAdvancement,occurred := event "Entscheidung über die Beförderung" 118}
private def earnsLess : InjuryPension :=
  ⟨harmKey,"Rente für reduzierte Erwerbsfähigkeit",.earningCapacityReduced,event "Verringerte Erwerbsfähigkeit" 112,.yes,.yes⟩
private def needsCare : InjuryPension :=
  ⟨harmKey,"Gesonderter Pflegebedarf",.needsIncreased,event "Pflegebedürftigkeit nach der Verletzung" 115,.yes,.yes⟩
private def pension := earnsLess.position harmed asOf
private def quarter : Period := ⟨pension.key,"Erster Rentenabschnitt",120,220,.money "EUR" .yes,.found 8700⟩
private def deceasedAfterStart : LifeEvidence := .establishedDeath bodilyKey.injured (event "Lea stirbt" 131) .unknown
private def security : SecurityReview := ⟨pension.key,asOf,.yes,"Bankbürgschaft",.yes,.found 9000,.yes⟩
private def capital : CapitalReview := ⟨pension.key,asOf,.yes⟩
private def family : OtherMaintenance := ⟨pension.key,"Emmi",asOf,.yes⟩
private def isOpen (guard : Guard) : Bool := !guard.established && !guard.established false

theorem economic_loss_requires_the_personal_tort_and_a_causally_linked_consequence :
    lostEarnings.compensableAmount harmed asOf = .found 5800 ∧
    (lostAdvancement.compensation harmed asOf).established ∧
    (lostEarnings.compensation {harmed with kind := .property} asOf).established false ∧
    isOpen ({lostAdvancement with legallyCausedByThisTort := .unknown}.compensation harmed asOf) := by
  refine ⟨rfl, ?_, ?_, ?_⟩ <;> decide

theorem the_two_pension_interests_have_separate_grounds_and_a_legally_timed_period :
    (earnsLess.basis harmed asOf).established ∧
    (needsCare.basis harmed asOf).established ∧
    (pension.cashPeriod quarter asOf).established ∧
    (pension.cashPeriod {quarter with startingAt := 99} asOf).established false ∧
    pension.moneyForPeriod quarter deceasedAfterStart asOf = .found 8700 := by
  refine ⟨?_, ?_, ?_, ?_, rfl⟩ <;> decide

theorem security_capital_and_third_party_maintenance_change_different_questions :
    (security.specificSecurity pension asOf).established ∧
    ({security with securityRequiredInTheCircumstances := .no}.specificSecurity pension asOf).established false ∧
    (capital.mayDemandInstead pension asOf).established ∧
    isOpen ({capital with importantReason := .unknown}.mayDemandInstead pension asOf) ∧
    (family.coexists pension asOf).established ∧
    pension.basis.established := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private def row (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"tort-personal-" ++ id,description,findings,some asOf,[],[]⟩

private def finding (id source subject result : String) (guard : Guard) (atTime := bodilyEvent.atTime) : Branch String :=
  ⟨id,[source],subject,result,guard,some atTime⟩

private def disadvantage (loss : CareerLoss) (injury : TortInjury) : Branch String :=
  let effect := match loss.compensableAmount injury asOf with
    | .found n => s!"Die konkret geprüfte Erwerbs- oder Fortkommensposition ist in Höhe von {n} Cent ersatzfähig."
    | _ => "Die konkret geprüfte Erwerbs- oder Fortkommensposition ist ersatzfähig."
  finding "career-disadvantage" careerSource loss.expense effect (loss.compensation injury asOf) loss.occurred.atTime

private def annuity (claim : InjuryPension) (injury : TortInjury) : Branch String :=
  finding claim.reason.source claim.reason.source claim.component "Die Folgen der konkret geprüften Verletzung tragen eine Geldrente."
    (claim.basis injury asOf) claim.consequence.atTime

private def periodFinding (interval : Period) : Branch String :=
  let effect := match pension.moneyForPeriod interval deceasedAfterStart asOf with
    | .found n => s!"Der Anspruch für den nach § 760 geprüften ganzen Abschnitt beträgt {n} Cent."
    | _ => "Die Rente wird nach der Regel zum rechtlich bestimmten Abschnitt in § 760 geprüft."
  finding "annuity-period" periodSource interval.interval effect (pension.cashPeriod interval asOf) interval.startingAt

private def modalities (guarantee : SecurityReview) (lump : CapitalReview) : List (Branch String) := [
  finding "security" securitySource pension.key.entitlement
    "Sicherungsart und Betrag sind für diese Rente nach den Umständen festgestellt."
    (guarantee.specificSecurity pension asOf),
  finding "capital-instead" capitalSource pension.key.entitlement
    "Wegen eines wichtigen Grundes kann die betroffene Person eine Kapitalabfindung anstelle der Rente verlangen."
    (lump.mayDemandInstead pension asOf),
  finding "other-maintenance" otherSupportSource pension.key.entitlement
    "Rentenanspruch und Pflicht einer anderen Person, Unterhalt zu leisten, bestehen nebeneinander."
    (family.coexists pension asOf)]

def package : Package := ⟨"tort-personal-damage","Erwerbsnachteil und Geldrente nach §§ 842–843 BGB",[
  row "lost-earnings" "Die Handverletzung verursacht einen belegten Verdienstausfall von 58 Euro."
    [disadvantage lostEarnings harmed,annuity earnsLess harmed],
  row "career-causation-open" "Das Ausbleiben der Beförderung ist belegt. Die Ursache dafür ist im Fall offen."
    [disadvantage {lostAdvancement with legallyCausedByThisTort := .unknown} harmed],
  row "unrelated-property-damage" "Die geltend gemachte Erwerbsposition beruht allein auf einer Sachbeschädigung."
    [disadvantage lostEarnings {harmed with kind := .property},
      annuity earnsLess {harmed with kind := .property},annuity needsCare {harmed with kind := .property}],
  row "increased-needs" "Die Verletzung führt zu einem selbständig erfassten Pflegebedarf."
    [annuity needsCare harmed],
  row "full-annuity-period" "Der Zahlungsabschnitt beginnt nach der Minderung der Erwerbsfähigkeit. Die Gläubigerin stirbt nach Beginn des Abschnitts."
    [periodFinding quarter],
  row "too-early-period" "Der Zahlungsabschnitt soll noch vor dem Schadensvorgang und der Minderung der Erwerbsfähigkeit beginnen."
    [periodFinding {quarter with startingAt := 99}],
  row "security-and-capital" "Die Akte bewertet eine konkrete Sicherheit und belegt einen wichtigen Grund für eine Kapitalabfindung."
    (modalities security capital),
  row "security-disproved-and-capital-open" "Eine Sicherheit ist ausdrücklich entbehrlich. Der wichtige Grund für Kapitalabfindung bleibt offen."
    (modalities {security with securityRequiredInTheCircumstances := .no} {capital with importantReason := .unknown}),
  row "capital-ground-absent" "Ein wichtiger Grund für eine Kapitalabfindung ist nach der geprüften Fallakte ausgeschlossen."
    (modalities security {capital with importantReason := .no})
]⟩

end GermanLegalLean.BGB.TortPersonalDamageCases
