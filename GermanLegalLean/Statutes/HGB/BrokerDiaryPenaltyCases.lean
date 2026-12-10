import GermanLegalLean.Statutes.HGB.BrokerDiaryPenalty
import GermanLegalLean.Statutes.HGB.BrokerDiaryCases

namespace GermanLegalLean.HGB.BrokerDiaryPenalty
namespace Examples

open BGB.AvoidanceGrounds (Moment)

def ordinary := BrokerDiary.Examples.compliant
def omitted : Review := ⟨BrokerDiary.Examples.noDiary,BrokerDiary.Examples.noDiary.status.assessment.asOf,.omit,.intentional,.yes,.yes⟩
def negligent : Review := { omitted with fault := .negligent }
def noFault : Review := { omitted with fault := .neither }
def noBlame : Review := { omitted with unlawfulAndReproachable := .no }
def noDiaryBreach : Review := { omitted with diary := ordinary }
def late : Review := ⟨BrokerDiary.Examples.late,BrokerDiary.Examples.late.status.assessment.asOf,.keepIrregularly,.negligent,.yes,.yes⟩
def missingSignature : Review := ⟨BrokerDiary.Examples.noSignature,BrokerDiary.Examples.noSignature.status.assessment.asOf,.keepIrregularly,.intentional,.yes,.yes⟩
def documentedPriceDefect : Review := { missingSignature with diary := BrokerDiary.Examples.observedDefect }
def incompleteSignatureEvidence : Review := { missingSignature with diary := BrokerDiary.Examples.missingEvidence }
def orderly : Review := { omitted with diary := ordinary, conduct := .keepIrregularly }
def lastRetained : Moment := ordinary.retentionEnd?.getD ordinary.status.assessment.asOf
def followingDay : Moment := ⟨lastRetained.day.addDays 1,0⟩
def destruction : Destruction := ⟨.occurred lastRetained,.yes,.no⟩
def destroyed : Review := ⟨ordinary,lastRetained,.destroy destruction,.intentional,.yes,.yes⟩
def inEntryYear : Moment := ⟨date("2026-06-13"),43200⟩
def afterYearEnd : Moment := ⟨date("2027-01-01"),0⟩
def destroyedInEntryYear : Review :=
  { destroyed with asOf := ordinary.status.assessment.asOf, conduct := .destroy { destruction with occurred := .occurred inEntryYear } }
def destroyedAfterYearEnd : Review :=
  { destroyed with asOf := afterYearEnd, conduct := .destroy { destruction with occurred := .occurred afterYearEnd } }
def negligentDestruction : Review := { destroyed with fault := .negligent }
def expired : Review :=
  { destroyed with asOf := followingDay, conduct := .destroy { destruction with occurred := .occurred followingDay } }
def preservedCopy : Review := { destroyed with conduct := .destroy { destruction with lawfulSubstituteRetained := .yes } }
def noCausation : Review := { destroyed with conduct := .destroy { destruction with brokerDestroyedDiary := .no } }
def unknownTime : Review := { destroyed with conduct := .destroy { destruction with occurred := .unknown } }
def versionOpen : Review := { destroyed with penaltyVersionApplies := .unknown }
def lastEntryOpen : Review := { destroyed with diary := { ordinary with inventoryComplete := .unknown } }
def faultOpen : Review := { omitted with fault := .unresolved }

set_option maxHeartbeats 800000
set_option maxRecDepth 8192

theorem omission_requires_at_least_negligence_and_an_existing_duty :
    omitted.omission.established ∧ negligent.omission.established ∧ noFault.omission.established false ∧
    noBlame.omission.established false ∧ noDiaryBreach.omission.established false ∧
    !(faultOpen.omission.established || faultOpen.omission.established false) := by decide

theorem keeping_offence_depends_on_actual_paragraph_one_defect :
    late.irregularKeeping.established ∧ missingSignature.irregularKeeping.established ∧ orderly.irregularKeeping.established false ∧
    omitted.irregularKeeping.established false ∧ documentedPriceDefect.irregularKeeping.established ∧
    !(incompleteSignatureEvidence.irregularKeeping.established ||
      incompleteSignatureEvidence.irregularKeeping.established false) := by decide

theorem destruction_requires_intent_and_loss_before_expiry :
    destroyed.earlyDestruction.established ∧ negligentDestruction.earlyDestruction.established false ∧
    expired.earlyDestruction.established false ∧ preservedCopy.earlyDestruction.established false ∧
    noCausation.earlyDestruction.established false ∧
    !(unknownTime.earlyDestruction.established || unknownTime.earlyDestruction.established false) ∧
    !(lastEntryOpen.earlyDestruction.established || lastEntryOpen.earlyDestruction.established false) ∧
    !(versionOpen.earlyDestruction.established || versionOpen.earlyDestruction.established false) := by decide

theorem destruction_after_last_entry_is_premature_on_both_sides_of_year_end :
    (ordinary.retentionRunsAt inEntryYear).established false ∧
    destroyedInEntryYear.earlyDestruction.established ∧
    (ordinary.retentionRunsAt afterYearEnd).established ∧ destroyedAfterYearEnd.earlyDestruction.established := by decide

theorem ordinary_fine_range_and_economic_gain_exception_preserve_distinct_bounds :
    (omitted.withinOrdinaryFineRange 5000).established ∧ (omitted.withinOrdinaryFineRange 5001).established false ∧
    (negligent.withinOrdinaryFineRange 2500).established ∧ (negligent.withinOrdinaryFineRange 2501).established false ∧
    (negligent.withinOrdinaryFineRange 4).established false ∧ (negligent.withinOrdinaryFineRange 5).established ∧
    (negligent.gainAllowsExceedingMaximum (some 2500)).established ∧
    (negligent.gainAllowsExceedingMaximum (some 2499)).established false := by decide

private def row (id details : String) (r : Review) (amount : Nat := 5000) (gain : Option Nat := some 0) : BGB.PackageCase :=
  let a := { r.diary.status.assessment with asOf := r.asOf }
  ⟨"hgb-broker-diary-penalty-" ++ id,details,[
    a.finding omissionSource [omissionSource] "Die schuldhafte Unterlassung der Tagebuchführung erfüllt den Tatbestand" r.omission,
    a.finding irregularSource [irregularSource] "Die schuldhaft dem § 100 Abs. 1 widersprechende Führung erfüllt den Tatbestand" r.irregularKeeping,
    a.finding destructionSource [destructionSource] "Die vorsätzliche vorzeitige Vernichtung erfüllt den Tatbestand" r.earlyDestruction,
    a.finding fineSource [fineSource] "Der geprüfte Eurobetrag liegt im gesetzlichen Regelbußgeldrahmen" (r.withinOrdinaryFineRange amount),
    a.finding "economic-benefit" [fineSource] "Ein wirtschaftlicher Vorteil kann eine Überschreitung des Regelhöchstmaßes tragen"
      (r.gainAllowsExceedingMaximum gain)],a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "intentional-omission" "Der Makler unterlässt die gebotene Tagebuchführung vorsätzlich. Geprüft werden 5.000 Euro." omitted,
  row "above-regular-maximum" "Die vorsätzliche Unterlassung wird auf einen Regelbetrag von 5.001 Euro geprüft." omitted 5001,
  row "negligent-omission" "Der Makler versäumt die Führung fahrlässig. Geprüft werden 2.500 Euro." negligent 2500,
  row "above-negligence-limit" "Bei fahrlässiger Begehung werden 2.501 Euro als Regelbetrag geprüft." negligent 2501,
  row "below-minimum" "Der in Aussicht genommene Betrag beträgt vier Euro." negligent 4,
  row "minimum" "Für den schuldhaften Verstoß wird der Mindestbetrag von fünf Euro geprüft." negligent 5,
  row "gain-equals-ceiling" "Der aus der fahrlässigen Tat gezogene Vorteil erreicht das Regelhöchstmaß." negligent 2500 (some 2500),
  row "gain-below-ceiling" "Das reguläre Höchstmaß übersteigt den festgestellten Vorteil um einen Euro." negligent 2500 (some 2499),
  row "no-fault" "Die fehlende Führung beruht weder auf Vorsatz noch auf Fahrlässigkeit." noFault,
  row "no-blame" "Der Pflichtverstoß ist dem Handelnden nicht vorwerfbar." noBlame,
  row "diary-exists" "Der Makler führt das gebotene Tagebuch." noDiaryBreach,
  row "late-entry" "Der Makler hat die Geschäfte fahrlässig verspätet eingetragen." late 2500,
  row "missing-signature" "Die vorgeschriebene Tagesunterzeichnung unterbleibt vorsätzlich." missingSignature,
  row "known-defect-with-incomplete-evidence" "Beim vorhandenen Eintrag fehlt vorsätzlich der Preis. Weitere Tagebuchunterlagen fehlen." documentedPriceDefect,
  row "incomplete-signature-evidence" "Der Bestand ist lückenhaft. Ob der Makler überhaupt unterschrieben hat, ist offen." incompleteSignatureEvidence,
  row "orderly" "Das vorhandene Tagebuch genügt § 100 Abs. 1 HGB." orderly,
  row "destruction-in-entry-year" "Das Tagebuch wird im Juni nach der letzten Eintragung vorsätzlich vernichtet. Der Vorfall wird zwei Tage später beurteilt." destroyedInEntryYear,
  row "destruction-after-year-end" "Der Makler vernichtet dasselbe Tagebuch am ersten Tag des formellen Fristlaufs." destroyedAfterYearEnd,
  row "intentional-destruction" "Am letzten noch aufbewahrungspflichtigen Tag wird das Tagebuch vorsätzlich vernichtet." destroyed,
  row "negligent-destruction" "Die vorzeitige Vernichtung geschieht fahrlässig." negligentDestruction,
  row "after-expiry" "Der Makler vernichtet es nach Ablauf der gesetzlichen Aufbewahrungsfrist." expired,
  row "lawful-replacement" "Nach zulässiger vollständiger Ersatzaufbewahrung wird der ursprüngliche Träger beseitigt." preservedCopy,
  row "external-destruction" "Das Tagebuch wurde ohne Vernichtungshandlung des Maklers zerstört." noCausation,
  row "uncertain-time" "Der Zeitpunkt der Vernichtung ist ungeklärt." unknownTime,
  row "uncertain-penalty-version" "Bei einer späteren Vernichtung ist die nach Tatzeit und zwischenzeitlichen Änderungen anwendbare Bußgeldvorschrift ungeklärt." versionOpen,
  row "uncertain-retention" "Die letzte Eintragung ist angesichts lückenhafter Tagebuchunterlagen ungeklärt." lastEntryOpen,
  row "uncertain-fault" "Der subjektive Tatbestand der fehlenden Tagebuchführung ist ungeklärt." faultOpen
]

end Examples

def package : BGB.Package :=
  ⟨"broker-diary-penalty","Ordnungswidrigkeiten wegen der Führung und Aufbewahrung des Maklertagebuchs nach § 103 HGB",Examples.cases⟩

end GermanLegalLean.HGB.BrokerDiaryPenalty
