import GermanLegalLean.Statutes.HGB.StorageDepositorDuties
import GermanLegalLean.Statutes.HGB.StorageContractCases

namespace GermanLegalLean.HGB.StorageDepositorDuties
namespace Examples

def fulfilled : Requirement := ⟨.yes,.yes⟩
def omitted : Requirement := ⟨.yes,.no⟩
def unnecessary : Requirement := ⟨.no,.no⟩

def professional : Review :=
  ⟨StorageContract.Examples.commercial,.no,.yes,.yes,.yes,.yes,.yes,
    fulfilled,fulfilled,fulfilled,unnecessary,unnecessary,fulfilled,fulfilled,.no,unnecessary⟩
def privateDepositor : Review :=
  { professional with
    consumer := .yes
    inTextForm := .no
    specificDangerDisclosed := .no
    warehousePackaging := fulfilled
    warehouseMarking := fulfilled
    consumerAdvisedOnDangerDuty := .yes
    officialRulesAdvice := fulfilled }
def noTextForm : Review := { professional with inTextForm := .no }
def noPrecautions : Review := { professional with precautions := omitted }
def precautionsUnneeded : Review := { professional with precautions := unnecessary }
def noOfficialAdvice : Review := { privateDepositor with officialRulesAdvice := omitted }
def noWarehousePack : Review := { privateDepositor with warehousePackaging := omitted }
def careDocumentsMissing : Review := { professional with careDocuments := omitted }
def goodsSafe : Review := { professional with dangerousGoods := .no }
def consumerStatusOpen : Review := { professional with consumer := .unknown }
def generalWarningOmitted : Review := { privateDepositor with generalDangerDisclosed := .no }

def packagingDefect : Review := { professional with depositorPackaging := omitted }
def packagingLoss : Loss := ⟨packagingDefect,.inadequatePackagingOrMarking,.yes,.no,.no,.yes,some 12000,.no,.none⟩
def irrelevantCause : Loss := { packagingLoss with cause := .other }
def dangerLoss : Loss := { packagingLoss with review := noTextForm, cause := .omittedDangerNotice }
def nonCausalDangerLoss : Loss := { dangerLoss with provenCausalLink := .no }
def paperworkLoss : Loss :=
  { packagingLoss with
    cause := .deficientOfficialDocuments
    owedOfficialDocumentsOrInformation := .yes
    officialDocumentsOrInformationDeficient := .yes }
def housekeepingLoss : Loss := { paperworkLoss with owedOfficialDocumentsOrInformation := .no }
def contributed : Loss := { packagingLoss with warehouseContribution := .share 2500 }
def onlyWarehouse : Loss := { packagingLoss with warehouseContribution := .share 10000 }
def contributionOpen : Loss := { packagingLoss with warehouseContribution := .unknown }
def consumerFault : Loss :=
  { dangerLoss with review := generalWarningOmitted, depositorFault := .yes }
def consumerNoFault : Loss := { consumerFault with depositorFault := .no }
def consumerFaultOpen : Loss := { consumerFault with depositorFault := .disputed }
def consumerNoPackingDuty : Loss :=
  { packagingLoss with review := privateDepositor, attributablePackagingOrMarking := .no, depositorFault := .yes }

set_option maxHeartbeats 850000

theorem commercial_notice_requires_text_form_timeliness_and_needed_precautions :
    professional.properDetailedNotice.established ∧ noTextForm.properDetailedNotice.established false ∧
    noPrecautions.properDetailedNotice.established false ∧ precautionsUnneeded.properDetailedNotice.established ∧
    goodsSafe.requiredDetailedNotice.established false := by decide

theorem role_determines_preparation_and_consumer_warning_duties :
    professional.preparedByDepositor.established ∧ careDocumentsMissing.preparedByDepositor.established false ∧
    privateDepositor.preparedByDepositor.established false ∧ privateDepositor.preparedByWarehouse.established ∧
    noWarehousePack.preparedByWarehouse.established false ∧ privateDepositor.properConsumerNotice.established ∧
    generalWarningOmitted.properConsumerNotice.established false ∧ privateDepositor.consumerWasAdvised.established ∧
    noOfficialAdvice.consumerWasAdvised.established false := by decide

theorem only_listed_causal_failures_support_section_468_compensation :
    packagingLoss.recoverable.established ∧ dangerLoss.recoverable.established ∧ paperworkLoss.recoverable.established ∧
    irrelevantCause.recoverable.established false ∧ nonCausalDangerLoss.recoverable.established false ∧
    housekeepingLoss.recoverable.established false ∧ consumerNoPackingDuty.recoverable.established false := by decide

theorem liability_accounts_for_contribution_and_consumer_fault :
    contributed.contributionAdjustment.established ∧ contributed.recoverableFractionOfCent = some (90000000,10000) ∧
    onlyWarehouse.recoverable.established false ∧
    !(contributionOpen.recoverable.established || contributionOpen.recoverable.established false) ∧
    consumerFault.consumerLiability.established ∧ consumerNoFault.consumerLiability.established false ∧
    !(consumerFaultOpen.consumerLiability.established || consumerFaultOpen.consumerLiability.established false) := by decide

private def row (id details : String) (r : Review) (l : Loss) : BGB.PackageCase :=
  let check := r.contract.assessment
  ⟨"hgb-storage-depositor-duties-" ++ id,details,[
    check.finding dangerSource [dangerSource] "Die Mitteilung über gefährliches Gut genügt den gewerblichen Anforderungen" r.properDetailedNotice,
    check.finding preparationSource [preparationSource] "Der Einlagerer erfüllt die auf ihn entfallenden Vorbereitungs- und Auskunftspflichten" r.preparedByDepositor,
    check.finding consumerPreparationSource [consumerPreparationSource] "Der Lagerhalter erfüllt die Verpackungs- und Kennzeichnungspflicht gegenüber dem Verbraucher" r.preparedByWarehouse,
    check.finding consumerDangerSource [consumerDangerSource] "Der Verbraucher hat den Lagerhalter allgemein über die Gefahr unterrichtet" r.properConsumerNotice,
    check.finding adviceSource [adviceSource] "Der Lagerhalter hat den Verbraucher über seine Pflicht und die einschlägigen Verwaltungsvorschriften unterrichtet" r.consumerWasAdvised,
    check.finding packagingLossSource [packagingLossSource] "Der Lagerhalter kann Ersatz wegen ungenügender Verpackung oder Kennzeichnung verlangen"
      (l.appliesGround .inadequatePackagingOrMarking),
    check.finding dangerLossSource [dangerLossSource] "Der Lagerhalter kann Ersatz wegen unterlassener gebotener Gefahrmitteilung verlangen"
      (l.appliesGround .omittedDangerNotice),
    check.finding documentationLossSource [documentationLossSource] "Der Lagerhalter kann Ersatz wegen Mängeln erforderlicher amtlicher Unterlagen oder Auskünfte verlangen"
      (l.appliesGround .deficientOfficialDocuments),
    check.finding contributionSource [contributionSource] "Eine Mitverursachung durch den Lagerhalter beeinflusst Grund oder Umfang des Ersatzes" l.contributionAdjustment,
    check.finding faultSource [faultSource] "Der Verbraucher haftet wegen eines von ihm zu vertretenden Fehlers" l.consumerLiability],check.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "professional" "Der gewerblich handelnde Einlagerer warnt rechtzeitig und erfüllt die erforderlichen Vorbereitungen."
    professional irrelevantCause,
  row "packaging-loss" "Eine unzureichende Verpackung aus dem Pflichtenkreis des Einlagerers verursacht einen Schaden."
    packagingDefect packagingLoss,
  row "oral-professional" "Der beruflich handelnde Einlagerer meldet die genaue Gefahr lediglich mündlich. Das Defizit verursacht Aufwendungen." noTextForm dangerLoss,
  row "precautions-missing" "Der Einlagerer meldet die konkrete Gefahr in Textform, nennt die erforderlichen Vorsichtsmaßnahmen aber nicht."
    noPrecautions { dangerLoss with review := noPrecautions },
  row "precautions-unnecessary" "Neben der konkreten Gefahr sind keine besonderen Vorsichtsmaßnahmen mitzuteilen."
    precautionsUnneeded { dangerLoss with review := precautionsUnneeded },
  row "consumer-verbal" "Der Verbraucher warnt allgemein und mündlich. Der Lagerhalter verpackt, kennzeichnet und belehrt ihn."
    privateDepositor consumerNoPackingDuty,
  row "warehouse-missing-packaging" "Der Lagerhalter sorgt bei der Verbrauchereinlagerung nicht für die erforderliche Verpackung."
    noWarehousePack { consumerNoPackingDuty with review := noWarehousePack },
  row "warehouse-missing-advice" "Der Lagerhalter weist den Verbraucher nicht auf die zu beachtenden amtlichen Vorschriften hin."
    noOfficialAdvice { consumerNoPackingDuty with review := noOfficialAdvice },
  row "official-paperwork-loss" "Eine geschuldete Unterlage für die amtliche Behandlung fehlt und verursacht Kosten."
    careDocumentsMissing { paperworkLoss with review := careDocumentsMissing },
  row "internal-document-only" "Das fehlende Dokument gehört nur zu internen Aufzeichnungen und war für die amtliche Behandlung nicht erforderlich."
    professional housekeepingLoss,
  row "safe-goods" "Die Ware gibt keinen Anlass zu einer Gefahrmitteilung." goodsSafe { dangerLoss with review := goodsSafe },
  row "consumer-status-open" "Der Zweck des Vertrags und damit die Verbrauchereigenschaft sind ungeklärt."
    consumerStatusOpen { packagingLoss with review := consumerStatusOpen },
  row "unrelated-loss" "Die unterlassene Mitteilung war für die entstandenen Kosten nachweislich unerheblich." noTextForm nonCausalDangerLoss,
  row "warehouse-quarter" "Dem Verhalten des Lagerhalters ist ein Viertel des Schadens zuzurechnen." packagingDefect contributed,
  row "warehouse-full" "Der Schaden geht vollständig auf das Verhalten des Lagerhalters zurück." packagingDefect onlyWarehouse,
  row "contribution-open" "Der eigene Schadensbeitrag des Lagerhalters bleibt ungeklärt." packagingDefect contributionOpen,
  row "consumer-fault" "Der Verbraucher unterlässt schuldhaft eine gebotene allgemeine Warnung." generalWarningOmitted consumerFault,
  row "consumer-no-fault" "Der Verbraucher hat die unterlassene Warnung nicht zu vertreten." generalWarningOmitted consumerNoFault,
  row "consumer-fault-open" "Die Vorwerfbarkeit der unterbliebenen Warnung ist streitig." generalWarningOmitted consumerFaultOpen
]

end Examples

def package : BGB.Package :=
  ⟨"storage-depositor-duties","Gefahrgut, Behandlungspflichten und Einlagererhaftung nach § 468 HGB",Examples.cases⟩

end GermanLegalLean.HGB.StorageDepositorDuties
