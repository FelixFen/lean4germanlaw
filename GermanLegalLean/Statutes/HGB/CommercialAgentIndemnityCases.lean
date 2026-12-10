import GermanLegalLean.Statutes.HGB.CommercialAgentIndemnity

namespace GermanLegalLean.HGB.CommercialAgentIndemnity.Examples

open BGB.Deadlines (Date)
open BGB.AvoidanceGrounds (Moment Observation)
open Std.Time

def baseReview : Review := {
  assessment := ⟨"Vertreterausgleich",⟨date("2026-03-20"),0⟩,.yes⟩
  qualifyingAgency := .yes
  sector := .commercial
  acquisition := .customer
  newBusinessAcquiredByAgent := .yes
  expandedByAgent := .no
  expansionEconomicallyEquivalent := .no
  significantContinuingBenefits := .yes
  equitableAmountAfterAllCircumstances := .yes
  equitableCents := 200000
  claimedCents := 100000
  remuneration := ⟨7,1,500000,.yes⟩
  contractEnd := .occurred ⟨date("2025-02-25"),0⟩
  endedBy := .other
  principalGaveJustifiedCause := .no
  ageMakesContinuationUnreasonable := .no
  illnessMakesContinuationUnreasonable := .no
  importantGroundDueToAgentFaultCausedDismissal := .no
  successorAgreement := .absent
  partiesAgreedSubstitution := .no
  thirdTookPlaceOfAgent := .absent
  exclusionAgreed := .absent
  assertedToPrincipal := .occurred ⟨date("2026-02-25"),86399⟩
  annualDeadline := .ordinary .yes }
def expanded := { baseReview with newBusinessAcquiredByAgent := .no, expandedByAgent := .yes, expansionEconomicallyEquivalent := .yes }
def insignificant := { expanded with expansionEconomicallyEquivalent := .no }
def noBenefits := { baseReview with significantContinuingBenefits := .no }
def unfair := { baseReview with equitableCents := 99999 }
def overCap := { baseReview with claimedCents := 100001 }
def shortTerm := { baseReview with remuneration := ⟨1,2,50000,.yes⟩ }
def shortOver := { shortTerm with claimedCents := 100001 }
def insurance := { expanded with sector := .insurance, acquisition := .policy, claimedCents := 300000, equitableCents := 300000 }
def tooHigh := { insurance with claimedCents := 300001 }
def wrongAsset := { insurance with acquisition := .customer }
def savings := { insurance with sector := .buildingSociety, acquisition := .savingsContract }
def resignation := { baseReview with endedBy := .agent }
def provoked := { resignation with principalGaveJustifiedCause := .yes }
def age := { resignation with ageMakesContinuationUnreasonable := .yes }
def illness := { resignation with illnessMakesContinuationUnreasonable := .yes }
def dismissal := { baseReview with endedBy := .principal, importantGroundDueToAgentFaultCausedDismissal := .yes }
def otherDismissal := { dismissal with importantGroundDueToAgentFaultCausedDismissal := .no }
def transfer := { baseReview with successorAgreement := .occurred ⟨date("2025-02-25"),1⟩, partiesAgreedSubstitution := .yes, thirdTookPlaceOfAgent := .occurred ⟨date("2025-03-01"),0⟩ }
def earlyTransfer := { transfer with successorAgreement := .occurred ⟨date("2025-02-24"),0⟩ }
def onlyAgreement := { transfer with thirdTookPlaceOfAgent := .absent }
def waived := { baseReview with exclusionAgreed := .occurred ⟨date("2024-01-01"),0⟩ }
def late := { baseReview with assertedToPrincipal := .occurred ⟨date("2026-02-26"),0⟩ }
def uncertain := { baseReview with equitableAmountAfterAllCircumstances := .unknown }
def unresolvedEnd := { late with annualDeadline := .disputed }

set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem entitlement_and_limits :
    baseReview.payable.established ∧ unfair.fairAmount.established false ∧ overCap.payable.established false ∧ noBenefits.payable.established false ∧ !(uncertain.payable.established || uncertain.payable.established false) := by decide

theorem customer_or_equivalent :
    baseReview.continuingBenefits.established ∧ expanded.equivalentExpansion.established ∧ expanded.continuingBenefits.established ∧ insignificant.continuingBenefits.established false := by decide

theorem average_and_ceiling :
    baseReview.commercialCap.established ∧ shortTerm.commercialCap.established ∧ shortOver.commercialCap.established false ∧ overCap.commercialCap.established false := by decide

theorem resignation_exceptions :
    resignation.agentExclusion.established ∧ provoked.payable.established ∧ age.payable.established ∧ illness.payable.established := by decide

theorem dismissal_causation :
    dismissal.principalExclusion.established ∧ dismissal.payable.established false ∧ otherDismissal.payable.established := by decide

theorem substitution_requires_timing_and_entry :
    transfer.successorExclusion.established ∧ earlyTransfer.prematureSubstitution.established ∧ earlyTransfer.successorExclusion.established false ∧ onlyAgreement.successorExclusion.established false := by decide

theorem early_waiver_and_deadline :
    waived.advanceExclusionIneffective.established ∧ waived.payable.established ∧ baseReview.timelyAssertion.established ∧ late.timelyAssertion.established false ∧ !(unresolvedEnd.timelyAssertion.established || unresolvedEnd.timelyAssertion.established false) := by decide

theorem special_agents_and_contracts :
    insurance.insuranceBusiness.established ∧ insurance.insuranceCap.established ∧ tooHigh.insuranceCap.established false ∧ wrongAsset.insuranceBusiness.established false ∧ savings.savingsBusiness.established ∧ savings.savingsCap.established := by decide

private def row (id details : String) (r : Review) : BGB.PackageCase :=
  ⟨"hgb-agent-indemnity-" ++ id,details,[
    r.assessment.finding claimSource [claimSource] "Der verlangte Teilbetrag des Ausgleichs ist gedeckt" r.payable,
    r.assessment.finding benefitsSource [benefitsSource] "Die Kunden- oder Vertragsverbindung begründet erhebliche fortwirkende Vorteile" r.continuingBenefits,
    r.assessment.finding equitySource [equitySource] "Der angesetzte Teilbetrag ist vom Billigkeitsbetrag gedeckt" r.fairAmount,
    r.assessment.finding expansionSource [expansionSource] "Die wesentliche Erweiterung steht der Neuwerbung gleich" r.equivalentExpansion,
    r.assessment.finding capSource [capSource] "Der Betrag hält die Höchstgrenze von einer Jahresvergütung ein" r.commercialCap,
    r.assessment.finding ownSource [ownSource] "Der Anspruch ist wegen Eigenkündigung ausgeschlossen" r.agentExclusion,
    r.assessment.finding faultSource [faultSource] "Der Anspruch ist wegen der begründeten Unternehmerkündigung ausgeschlossen" r.principalExclusion,
    r.assessment.finding successorSource [successorSource] "Der vereinbarte Eintritt eines Dritten schließt den Anspruch aus" r.successorExclusion,
    r.assessment.finding successorTimeSource [successorTimeSource] "Die Eintrittsvereinbarung ist verfrüht" r.prematureSubstitution,
    r.assessment.finding mandatorySource [mandatorySource] "Der vereinbarte Vorausverzicht ist unwirksam" r.advanceExclusionIneffective,
    r.assessment.finding annualSource [annualSource] "Der Ausgleich ist innerhalb der Jahresfrist geltend gemacht" r.timelyAssertion,
    r.assessment.finding insuranceSource [insuranceSource] "Es liegt ein neuer oder gleichwertig erweiterter Versicherungsvertrag vor" r.insuranceBusiness,
    r.assessment.finding insuranceCapSource [insuranceCapSource] "Die Forderung hält den dreifachen Höchstbetrag des Versicherungsvertreters ein" r.insuranceCap,
    r.assessment.finding savingsSource [savingsSource] "Beim Bauspargeschäft liegt ein Neuabschluss oder wirtschaftlich gleichwertiger Ausbau vor" r.savingsBusiness,
    r.assessment.finding savingsCapSource [savingsCapSource] "Die Forderung hält den dreifachen Höchstbetrag der Bausparkassenvertretung ein" r.savingsCap],
    r.assessment.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "baseReview" "Nach sieben Tätigkeitsjahren wird genau eine durchschnittliche Jahresvergütung am Jahrestag der Beendigung verlangt." baseReview,
  row "expanded" "Die bestehende Kundenverbindung wurde wirtschaftlich wie eine Neuwerbung erweitert." expanded,
  row "insignificant" "Der Ausbau des Bestandskunden ist wirtschaftlich nicht einer Neuwerbung gleichwertig." insignificant,
  row "noBenefits" "Nach Vertragsende verbleiben dem Unternehmer keine erheblichen Vorteile." noBenefits,
  row "unfair" "Der geforderte Betrag überschreitet den nach Billigkeit ermittelten Betrag um einen Cent." unfair,
  row "overCap" "Die Forderung liegt um einen Cent über der allgemeinen Höchstgrenze." overCap,
  row "shortTerm" "Ein halbes Tätigkeitsjahr mit 500 Euro Gesamtvergütung ergibt 1.000 Euro Jahresdurchschnitt." shortTerm,
  row "shortOver" "Beim Halbjahresvertrag übersteigt die Forderung die Jahresobergrenze um einen Cent." shortOver,
  row "insurance" "Die einem Neuabschluss gleichwertige Erweiterung eines Versicherungsvertrags trägt einen Ausgleich bis zum dreifachen Jahresdurchschnitt." insurance,
  row "tooHigh" "Der Versicherungsvertreter verlangt einen Cent mehr als drei Jahresvergütungen." tooHigh,
  row "wrongAsset" "Der Versicherungsvertreter verweist allein auf die Werbung eines Kunden ohne neuen oder gleichwertig erweiterten Vertrag." wrongAsset,
  row "savings" "Die Bausparvertreterin hat einen vorhandenen Bausparvertrag wirtschaftlich wie einen Neuabschluss erweitert." savings,
  row "resignation" "Der Handelsvertreter kündigt aus freien Stücken." resignation,
  row "provoked" "Der Unternehmer hat berechtigten Anlass zur Eigenkündigung gegeben." provoked,
  row "age" "Eine Fortsetzung ist dem Vertreter aufgrund seines Alters nicht mehr zumutbar." age,
  row "illness" "Krankheit macht die Fortsetzung der Tätigkeit unzumutbar." illness,
  row "dismissal" "Der Unternehmer kündigt gerade wegen eines wichtigen Grundes aus schuldhaftem Verhalten des Vertreters." dismissal,
  row "otherDismissal" "Für die Unternehmerkündigung fehlt der auf schuldhaftem Verhalten beruhende wichtige Grund." otherDismissal,
  row "transfer" "Nach Vertragsende vereinbaren beide Parteien den vollzogenen Eintritt eines Dritten." transfer,
  row "earlyTransfer" "Die Eintrittsvereinbarung wurde bereits vor Vertragsende geschlossen." earlyTransfer,
  row "onlyAgreement" "Der vereinbarte Eintritt des Dritten ist nicht erfolgt." onlyAgreement,
  row "waived" "Der Vertrag enthält einen lange vor Vertragsende vereinbarten Ausschluss des Ausgleichs." waived,
  row "late" "Die erstmalige Geltendmachung geht am Tag nach Fristablauf zu." late,
  row "uncertain" "Die für den geltend gemachten Betrag erforderliche Billigkeitswürdigung ist ungeklärt." uncertain,
  row "unresolvedEnd" "Die maßgebliche Verschiebung des Fristendes ist streitig." unresolvedEnd
]

end GermanLegalLean.HGB.CommercialAgentIndemnity.Examples

namespace GermanLegalLean.HGB.CommercialAgentIndemnity

def package : BGB.Package := ⟨"agent-indemnity","Ausgleichsanspruch nach § 89b HGB",Examples.cases⟩

end GermanLegalLean.HGB.CommercialAgentIndemnity
