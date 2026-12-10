import GermanLegalLean.Statutes.BGB.ConsumerConstructionWithdrawal
import GermanLegalLean.Statutes.BGB.ConsumerConstructionCases

namespace GermanLegalLean.BGB.ConsumerConstructionWithdrawalCases

open ConsumerConstructionWithdrawal
open ConsumerConstructionCases (project consumerDeclaration inText tick access)

private abbrev BuildContext := ConsumerConstructionContracts.Context
private abbrev Declaration := ConsumerBuildingDescription.ConsumerDeclaration

private def concluding : NotarialFile :=
  ⟨project.contract.id,project.contract.business,project.contract.customer,.conclusion project.contract.atTime,.no⟩

private def beforeDeclaration : NotarialFile :=
  {concluding with occasion := .proposedCourse consumerDeclaration.made.name consumerDeclaration.made.atTime}

private def possibleAgreement : BuildContext :=
  {project with asOf := tick 6, contract := {project.contract with atTime := tick 3,concluded := .no}}

private def declarationPending : Declaration :=
  {consumerDeclaration with made.established := .no}

private def custom : IndividualNotice := {
  clearlyDesigned := .yes,rightsClearInTheSelectedMedium := .yes,explainsRightToWithdraw := .yes,
  explainsStatementToBuilderAndNoReasons := .yes,statesAddresseeName := .yes,statesAddressForService := .yes,
  statesPhoneNumber := .yes,fax := ⟨.no,.unknown⟩,email := ⟨.yes,.yes⟩,explainsDurationAndStart := .yes,
  explainsTimelyDispatch := .yes,explainsValueCompensationWhenReturnImpossible := .yes }

private def model : ModelNotice := ⟨.yes,.yes⟩
private def noticeId := "Widerrufsbelehrung RH7-W4"

private def notice : NoticeFile :=
  ⟨project.contract.id,noticeId,project.contract.business,project.contract.customer,
    some (access noticeId project.contract.customer 4),inText,.individual custom⟩

private def startsLate : NoticeFile :=
  {notice with access := some (access noticeId project.contract.customer 9)}

private def openIssue (g : Guard) : Bool := !(g.established || g.established false)

set_option maxRecDepth 8192
set_option maxHeartbeats 14000000

theorem the_special_withdrawal_right_has_distinct_notarial_and_developer_exclusions :
    (rightAttaches project concluding).established ∧
    (notarialException project concluding).established false ∧
    (notarialException project {concluding with notarisation := .yes}).established ∧
    (rightAttaches project {concluding with notarisation := .yes}).established false ∧
    (rightAttaches {project with landComponent := .ownershipTransfer .yes} concluding).established false ∧
    openIssue (rightAttaches project beforeDeclaration) ∧
    openIssue (rightAttaches project {concluding with notarisation := .unknown}) :=
  by decide

theorem prospective_notice_duty_precedes_the_act_required_for_its_timing_check :
    (noticeOwed possibleAgreement declarationPending beforeDeclaration).established ∧
    (noticeOwed project consumerDeclaration {beforeDeclaration with notarisation := .yes}).established false ∧
    openIssue (noticeOwed project consumerDeclaration concluding) ∧
    (notice.complies project consumerDeclaration beforeDeclaration).established ∧
    (startsLate.complies project consumerDeclaration beforeDeclaration).established false ∧
    (rightAttaches project concluding).established ∧
    openIssue ({notice with access := some (access noticeId project.contract.customer 8)}.complies
      project consumerDeclaration beforeDeclaration) :=
  by decide

theorem compliant_individual_notice_and_statutory_model_are_independent_routes :
    (notice.complies project consumerDeclaration beforeDeclaration).established ∧
    ({notice with content := .individual {custom with explainsTimelyDispatch := .no}}.complies
      project consumerDeclaration beforeDeclaration).established false ∧
    ({notice with content := .individual {custom with email.statedCorrectly := .no}}.complies
      project consumerDeclaration beforeDeclaration).established false ∧
    ({notice with content := .model model}.complies project consumerDeclaration beforeDeclaration).established ∧
    ({notice with content := .model {model with completedForThisContractAndAddressee := .no}}.complies
      project consumerDeclaration beforeDeclaration).established false ∧
    ({notice with content := .model model,communicationForm.readable := .no}.complies
      project consumerDeclaration beforeDeclaration).established false ∧
    ({notice with content := .both custom {model with matchesAnnexTen := .no}}.complies
      project consumerDeclaration beforeDeclaration).established ∧
    openIssue ({notice with content := .both {custom with explainsRightToWithdraw := .no} model}.complies
      project consumerDeclaration beforeDeclaration) :=
  by decide

private def casePrefix := "consumer-construction-withdrawal-"

private def result (id source statement : String) (condition : Guard)
    (atTime : Option Tick := none) : Branch String :=
  ⟨casePrefix ++ id,[source],project.contract.id,statement,condition,atTime⟩

private def exampleCase (id description : String) (c : BuildContext := project)
    (actual : NotarialFile := concluding) (intended : NotarialFile := beforeDeclaration)
    (n : NoticeFile := notice) (e : Declaration := consumerDeclaration) : PackageCase :=
  ⟨casePrefix ++ id,description,[
    result "statutory-right" rightSource "Der bezeichnete Verbraucherbauvertrag eröffnet das besondere Widerrufsrecht nach § 650l Satz 1."
      (rightAttaches c actual) (some c.contract.atTime),
    result "notarial-exception" notarialSource "Die notarielle Beurkundung des bezeichneten Vertrags löst die Ausnahme des § 650l Satz 1 aus."
      (notarialException c actual) (some c.contract.atTime),
    result "inform" noticeSource "Die Baufirma schuldet in der bezeichneten Anbahnung eine Widerrufsbelehrung."
      (noticeOwed c e intended),
    result "informed" noticeSource "Diese Widerrufsbelehrung erfüllt Inhalt, Textform und Bereitstellung vor Abgabe der Verbrauchererklärung."
      (n.complies c e intended) (n.delivered c).2],some c.asOf,[],[]⟩

def package : Package := ⟨"consumer-construction-withdrawal","Widerruf und Widerrufsbelehrung beim Verbraucherbauvertrag nach § 650l BGB",[
  exampleCase "right-and-notice" "Der Bauvertrag wird ohne notarielle Beurkundung geschlossen. Die zugeordnete Individualbelehrung in Textform trifft vor Abgabe der Verbrauchererklärung ein.",
  exampleCase "notarial" "Für die bezeichnete Erklärung ist der notarielle Abschluss vorgesehen. Der Vertrag wird tatsächlich notariell beurkundet."
    (actual := {concluding with notarisation := .yes}) (intended := {beforeDeclaration with notarisation := .yes}),
  exampleCase "uncertain-notarial-act" "Die Aussage zum geplanten Vorgehen liegt vor. Die Akte enthält für den tatsächlich geschlossenen Vertrag keinen beurteilten notariellen Befund."
    (actual := {concluding with notarisation := .unknown}),
  exampleCase "mismatched-notarial-act" "Der einzige vorgelegte notarielle Befund betrifft einen anderen Bauvertrag."
    (actual := {concluding with contract := "Fremder Bauvertrag",notarisation := .yes}),
  exampleCase "developer-excluded" "Die Baufirma übernimmt neben der Errichtung des Wohnhauses auch die Übertragung des Grundstücks."
    (c := {project with landComponent := .ownershipTransfer .yes}),
  exampleCase "duty-before-signing" "Das Bauangebot ist in Vorbereitung. Der konkret bezeichnete Verbraucherakt wurde in der bewerteten Anbahnung am 6. April noch nicht abgegeben."
    (c := possibleAgreement) (e := declarationPending),
  exampleCase "late-notice" "Die Erklärung des Verbrauchers wurde bereits am 8. April abgegeben. Die zugeordnete Belehrung geht erst am 9. April ein."
    (n := startsLate),
  exampleCase "same-mark" "Belehrung und Verbrauchererklärung haben dieselbe Zeitmarke. Die Akte gibt ihre Reihenfolge nicht an."
    (n := {notice with access := some (access noticeId project.contract.customer 8)}),
  exampleCase "email-omitted" "Die E-Mail-Adresse ist als verfügbar belegt. Die Individualbelehrung enthält sie nachweislich nicht."
    (n := {notice with content := .individual {custom with email.statedCorrectly := .no}}),
  exampleCase "model-valid" "Das gesetzliche Formular aus Anlage 10 wurde zutreffend ausgefüllt vor Abgabe in Textform übermittelt."
    (n := {notice with content := .model model}),
  exampleCase "wrong-model-fields" "Das gesetzliche Formular ist für den bezeichneten Vertrag fehlerhaft ausgefüllt."
    (n := {notice with content := .model {model with completedForThisContractAndAddressee := .no}}),
  exampleCase "model-unreadable" "Das zutreffend ausgefüllte Formular wurde in einer nachweislich unlesbaren Form übermittelt."
    (n := {notice with content := .model model,communicationForm.readable := .no}),
  exampleCase "contradictory-content" "Die Akte gibt für dasselbe Dokument das zutreffend ausgefüllte gesetzliche Formular an und verneint den darin enthaltenen Hinweis auf das Widerrufsrecht."
    (n := {notice with content := .both {custom with explainsRightToWithdraw := .no} model})
]⟩

end GermanLegalLean.BGB.ConsumerConstructionWithdrawalCases
