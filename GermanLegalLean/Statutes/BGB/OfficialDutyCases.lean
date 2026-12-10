import GermanLegalLean.Statutes.BGB.OfficialDutyLiability
import GermanLegalLean.Statutes.BGB.TortFoundationsCases

namespace GermanLegalLean.BGB.OfficialDutyCases

open TortFoundations
open TortFoundationsCases (event asOf)
open OfficialDutyLiability

private def key : IncidentKey := ⟨"Verfahren zum Hofzugang","Pflichtwidrige Sperre","Hedi","Milo","Kosten für Ersatzzufahrt"⟩
private def harm : Harm := ⟨key,event key.conductId 80,event "Ersatzkosten entstehen" 110,.yes,.unknown,.yes⟩
private def duty : DutyAtOffice := ⟨key,"Entscheidung über Hofzugang","Entscheidung vor der Sperre",80,.yes,.yes,.yes,.yes⟩
private def base : OfficialClaim :=
  ⟨harm,duty,⟨key,duty.relevantDuty,80,.no,.yes⟩,⟨key,asOf,.no⟩,
    ⟨key,duty.relevantDuty,.otherOfficeAct .yes⟩,⟨key,duty.relevantDuty,"Geprüfter Straftatbestand",.no⟩,
    ⟨key,asOf,[],.yes⟩⟩
private def otherRecovery : OfficialClaim := {base with alternative.legallyObtainableForThisSameLoss := .yes}
private def judgment : OfficialClaim :=
  {base with judicial.function := .judgment "Verfahren Hofzufahrt" harm.conduct .yes}
private def delay : OfficialClaim := {base with judicial.function := .refusalOrDelay .yes}
private def remedy : LegalRemedy := ⟨key,key.injured,"Antrag auf vorläufige Freigabe",.yes,.yes,.yes,.yes⟩
private def contradicted : LegalRemedy := {remedy with wouldHaveAvertedThisDamage := .no}
private def alternateRemedy : LegalRemedy := {remedy with remedy := "Separater sofortiger Rechtsbehelf"}
private def allocation : EntrustedPublicOffice := ⟨key,key.responsible,duty.office,"Stadt Südpark",80,.yes,.yes⟩
private def crimeForDifferentDuty : CriminalOfficialBreach :=
  ⟨key,"Andere Pflicht",base.offence.qualification,.yes⟩

private def isOpen (guard : Guard) : Bool := !guard.established && !guard.established false

theorem available_other_compensation_excludes_only_the_negligence_route :
    (base.compensation asOf).established ∧
    (otherRecovery.compensation asOf).established false ∧
    ({otherRecovery with fault.intent := .yes}.compensation asOf).established ∧
    isOpen ({base with alternative.legallyObtainableForThisSameLoss := .unknown}.compensation asOf) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

theorem the_criminal_exception_is_scoped_to_the_duty_but_qualified_delay_has_no_judgment_privilege :
    (judgment.compensation asOf).established false ∧
    ({judgment with offence.theConcreteDutyBreachConstitutesACriminalOffence := .yes}.compensation asOf).established ∧
    isOpen ({judgment with offence := crimeForDifferentDuty}.compensation asOf) ∧
    (delay.compensation asOf).established := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

theorem conflicting_prevention_evidence_cannot_suppress_a_claim_without_an_independent_remedy :
    ({base with remedies.candidates := [remedy]}.compensation asOf).established false ∧
    ({base with remedies.candidates := [contradicted]}.compensation asOf).established ∧
    isOpen ({base with remedies.candidates := [remedy,contradicted]}.compensation asOf) ∧
    ({base with remedies.candidates := [remedy,contradicted,alternateRemedy]}.compensation asOf).established false := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

theorem exercise_of_the_public_office_has_a_distinct_external_debtor :
    (allocation.publicEntityLiability base asOf).established ∧
    (allocation.directPersonalLiability base asOf).established false ∧
    isOpen ({allocation with authorityAtConduct := 81}.publicEntityLiability base asOf) ∧
    isOpen ({allocation with publicAuthorityIsLegallyResponsibleForThatOffice := .unknown}.publicEntityLiability base asOf) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

private def finding (id source debtor consequence : String) (guard : Guard) : Branch String :=
  ⟨id,[source],debtor,consequence,guard,some harm.conduct.atTime⟩

private def row (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"official-duty-" ++ id,description,findings,some asOf,[],[]⟩

private def claims (claim : OfficialClaim) : List (Branch String) := [
  finding "statutory-ground" breachedDutySource key.responsible
    "Die konkret geprüfte Amtspflichtverletzung trägt den Haftungsgrund nach § 839 BGB." (claim.compensation asOf),
  finding "negligence-without-other-recovery" subsidiaritySource key.responsible
    "Fahrlässigkeit und ein belegter Ausfall anderweitigen Ersatzes eröffnen den Haftungsweg."
    (claim.negligenceWithoutOtherRecovery asOf),
  finding "omitted-remedy" remedySource key.injured
    "Schuldhaftes Unterlassen eines nachgewiesen schadensabwendenden Rechtsmittels schließt den Ersatz aus."
    (claim.remedies.precludes claim.harm asOf)]

private def judgmentException (claim : OfficialClaim) : Branch String :=
  finding "criminal-duty-breach" decisionsSource key.responsible
    "Für die Pflichtverletzung bei einer gerichtlichen Entscheidung greift die strafrechtliche Ausnahme."
    (.all [claim.judicial.privileged claim.duty claim.harm asOf,claim.offence.exception claim.duty claim.harm])

def package : Package := ⟨"official-duty-liability","Amtspflichtverletzung und gerichtliche Privilegien nach § 839 BGB",[
  row "negligence-without-other-recovery" "Eine fahrlässige drittbezogene Amtspflichtverletzung verursacht Kosten. Anderweitiger Ersatz ist ausgeschlossen."
    (claims base),
  row "available-other-recovery" "Für genau dieselbe Schadensposition steht nachweislich eine andere realisierbare Ersatzquelle zur Verfügung."
    (claims otherRecovery),
  row "intent-despite-other-recovery" "Dieselbe Amtspflichtverletzung war vorsätzlich. Die andere Ersatzquelle bleibt vorhanden."
    (claims {otherRecovery with fault.intent := .yes}),
  row "ordinary-judgment" "Die Amtspflichtverletzung geschah bei einem Urteil. Eine Straftat dieser Pflichtverletzung ist ausdrücklich ausgeschlossen."
    (claims judgment ++ [judgmentException judgment]),
  row "criminal-duty-breach" "Bei der richterlichen Entscheidung erfüllt gerade die Pflichtverletzung den konkret geprüften Straftatbestand."
    (let crime := {judgment with offence.theConcreteDutyBreachConstitutesACriminalOffence := .yes}
     claims crime ++ [judgmentException crime]),
  row "delay" "Die fahrlässig verzögerte Entscheidung ist als pflichtwidriges Unterlassen festgestellt."
    (claims delay ++ [finding "delay-exception" delaySource key.responsible
      "Bei Verweigerung oder Verzögerung der Amtsausübung greift das Urteilsprivileg nicht."
      (.deny (delay.judicial.privileged delay.duty delay.harm asOf))]),
  row "missed-remedy" "Milo hat schuldhaft ein konkretes Rechtsmittel versäumt, das die Ersatzkosten vermieden hätte."
    (claims {base with remedies.candidates := [remedy]}),
  row "disputed-remedy" "Für dasselbe versäumte Rechtsmittel widersprechen sich die Befunde, ob es den Schaden abgewendet hätte."
    (claims {base with remedies.candidates := [remedy,contradicted]}),
  row "public-duty" "Die zugeordnete Amtsperson handelte im konkret anvertrauten öffentlichen Amt. Die Körperschaft ist festgestellt."
    [finding "public-entity" authoritySource allocation.authority
      "Die nach Art. 34 Satz 1 GG grundsätzlich verantwortliche Körperschaft ist als Anspruchsgegnerin zugeordnet."
      (allocation.publicEntityLiability base asOf),
     finding "personal-debt" authoritySource allocation.actor
      "Eine unmittelbare persönliche Haftungszuordnung ist nach der geprüften Amtszuordnung gegeben."
      (allocation.directPersonalLiability base asOf)]
]⟩

end GermanLegalLean.BGB.OfficialDutyCases
