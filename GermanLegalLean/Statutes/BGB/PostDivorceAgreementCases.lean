import GermanLegalLean.Statutes.BGB.PostDivorceAgreement

namespace GermanLegalLean.BGB.PostDivorceAgreementCases

open PostDivorceAgreement
open MarriageImpediments (Key)

private def marriage : Key := ⟨"Ehe AD25","Savina Götz","Leiko Arslan"⟩
private def context : PostDivorceAgreement.Context := ⟨marriage,72,620,.yes⟩
private def court : DivorceRequirements.Case := ⟨marriage,"FG SA14","Amtsgericht",72,600,.no,.yes⟩
private def petition : DivorceRequirements.Petition := ⟨marriage,court.proceeding,"Antrag D8",marriage.first,.known 210,.yes,.yes⟩
private def ruling : DivorceRequirements.Decision :=
  ⟨marriage,court.proceeding,court.familyCourt,petition.petition,"Scheidung SA14",.known 390,.known 420,.yes,.unknown,.unknown⟩
private def final : DivorceTiming := .confirmed court petition ruling
private def notFinalYet : DivorceTiming := .notFinalThrough marriage 300 .yes
private def subject : AgreementKey := ⟨marriage,"Unterhaltsabrede A85","Fester Anteil TE3"⟩
private def contract : Agreement := ⟨subject,.known 290,.yes,.unknown,.unknown⟩
private def beforeMarriage : Agreement := {contract with concludedAt := .known 60}
private def qualifiedAnticipation := {beforeMarriage with prospectivelyAndLawfullyAgreedForThisLaterMarriage := .yes}
private def afterFinal : Agreement := {contract with concludedAt := .known 450}
private def sameTick : Agreement := {contract with concludedAt := .known 420}
private def earlyProof : NotarialRecording := ⟨subject,"Urkunde U4",.known 290,.yes⟩
private def lateProof : NotarialRecording := {earlyProof with recording := .known 300}
private def noForm : FormReview := ⟨none,none,.yes⟩
private def properForm : FormReview := ⟨some earlyProof,none,.yes⟩
private def tooLate : FormReview := ⟨some lateProof,none,.yes⟩
private def protocol : CourtRecord :=
  ⟨subject,court.proceeding,court.familyCourt,"Niederschrift J8",.divorce,.known 290,.yes,.no,.yes,.yes,.unknown⟩
private def earlierProtocol : CourtRecord := {protocol with recorded := .known 275}
private def connectedEarlyProtocol : CourtRecord := {earlierProtocol with earlierRecordedDeclarationsLegallyUsedUnchangedAtConclusion := .yes}
private def laterProtocol : CourtRecord := {connectedEarlyProtocol with recorded := .known 310}
private def invalidProtocol : CourtRecord := {protocol with legallyAdequateZPOProtocol := .no}
private def notProven : CourtRecord := {protocol with legallyAdequateZPOProtocol := .unknown}
private def differentSubject : CourtRecord := {protocol with key := {subject with portion := "Andere Unterhaltsklausel"}}
private def civilSettlement : CourtRecord := {protocol with
  kind := .regularSettlement
  court := "Ordentliches Gericht zu Akte C14"
  actualJudicialSettlement := .yes}
private def unrelated : CourtRecord := {protocol with kind := .unrelated}
private def fromProtocol (a : CourtRecord) : FormReview := ⟨none,some a,.yes⟩
private def pendingClock : DivorceTiming := .confirmed court petition {ruling with legallyEffectiveFinality := ⟨.no,none⟩}
private def openTest (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 40000
set_option maxHeartbeats 235000000

theorem only_the_scoped_pre_finality_agreement_needs_this_particular_form :
    (contract.relates context).established ∧ (contract.scope context).established ∧
    (contract.formRequired context final).established ∧ (contract.formRequired context notFinalYet).established ∧
    openTest (beforeMarriage.scope context) ∧ (qualifiedAnticipation.formRequired context final).established ∧
    (afterFinal.formRequired context final).established false ∧
    (noForm.adequate afterFinal context final).established ∧
    openTest (sameTick.formRequired context final) ∧
    ({sameTick with concludedBeforeFinalityWithinSameTick := .yes}.formRequired context final).established ∧
    ({sameTick with concludedBeforeFinalityWithinSameTick := .no}.formRequired context final).established false ∧
    openTest (noForm.adequate contract context pendingClock) := by decide

theorem exact_timely_notarial_record_witnesses_form_even_when_finality_is_unknown :
    (earlyProof.covers contract context).established ∧
    (properForm.adequate contract context .unknown).established ∧
    (tooLate.defective contract context final).established ∧
    (noForm.defective contract context final).established ∧
    openTest (({} : FormReview).defective contract context final) := by decide

theorem qualifying_family_court_record_and_ordinary_settlement_replace_but_wrong_proceeding_or_clause_does_not :
    (protocol.replaces contract context).established ∧
    (civilSettlement.replaces contract context).established ∧
    openTest (earlierProtocol.replaces contract context) ∧ (connectedEarlyProtocol.replaces contract context).established ∧
    (laterProtocol.replaces contract context).established false ∧
    ((fromProtocol protocol).adequate contract context final).established ∧
    ((fromProtocol invalidProtocol).defective contract context final).established ∧
    (unrelated.replaces contract context).established false ∧
    openTest (notProven.replaces contract context) ∧
    openTest (differentSubject.replaces contract context) :=
  by decide

private def demo (name story : String) (results : List (Branch String)) : PackageCase :=
  ⟨"UNTERHALTSABREDE-" ++ name,story,results,some 620,[],[]⟩

def cases : List PackageCase := [
  demo "ABSCHLUSS-VOR-NACH-UND-BEI-RECHTSKRAFT"
    "Der Unterhaltsvertrag wird vor Abschluss der Scheidung, danach oder innerhalb einer nicht geordneten Rechtskraftmarke geprüft. Die Befugnis zur Vereinbarung nach Satz 1 besteht bereits während der Ehe."
    (contract.rules context final noForm ++ contract.rules context notFinalYet noForm ++
      afterFinal.rules context final noForm ++ sameTick.rules context final noForm ++
      beforeMarriage.rules context final noForm ++ qualifiedAnticipation.rules context final noForm),
  demo "RECHTZEITIGE-URKUNDE-UND-OFFENER-FORMNACHWEIS"
    "Vollständige rechtzeitige Beurkundung wahrt die Formfrage auch bei noch ungeklärter Rechtskraft. Erst später aufgenommene Erklärungen betreffen den geprüften früheren Vertrag allein noch nicht rechtzeitig."
    (contract.rules context .unknown properForm ++ contract.rules context final tooLate ++ contract.rules context final {}),
  demo "FAMILIENGERICHTLICHES-PROTOKOLL-UND-VERGLEICH"
    "Eine vollständige ordnungsgemäße Niederschrift beim Prozessgericht in einer Ehesache und der reguläre gerichtliche Vergleich werden getrennt geprüft. Angehörigkeit der Urkunde zu einer anderen Klausel, unzureichendes oder nicht nachgewiesenes Protokoll bestimmen Gegenfälle."
    ([protocol,earlierProtocol,connectedEarlyProtocol,laterProtocol,civilSettlement,invalidProtocol,notProven,differentSubject,unrelated].flatMap
      (fun proof => contract.rules context final (fromProtocol proof)))]

def package : Package := ⟨"post-divorce-agreement","Vereinbarungen über nachehelichen Unterhalt nach § 1585c BGB",cases⟩

end GermanLegalLean.BGB.PostDivorceAgreementCases
