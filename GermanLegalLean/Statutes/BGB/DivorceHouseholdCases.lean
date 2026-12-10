import GermanLegalLean.Statutes.BGB.DivorceHousehold

namespace GermanLegalLean.BGB.DivorceHouseholdCases

open DivorceHousehold
open DivorceDwelling (Request RequestKey Balance)
open MarriageImpediments (Key)

private def spouses : Key := ⟨"Ehe F19","Alina Lemke","Aydin Krämer"⟩
private def divorce : DivorceRequirements.Case := ⟨spouses,"Scheidung C6","Familiengericht",100,550,.no,.yes⟩
private def question : RequestKey := ⟨spouses,divorce.proceeding,"Waschmaschine M20",spouses.first,spouses.second⟩
private def request : Request := ⟨divorce,question,.yes⟩
private def good : Good := ⟨question,.yes⟩
private def need : Balance := ⟨question,550,.yes,.yes,.no⟩
private def title : TitleAtReview := ⟨question,550,.completelyExaminedWithoutEstablishedSoleSpousalTitle .yes⟩
private def acquire : Purchase := ⟨question,.known 225,.yes,.yes⟩
private def treatedAsJoint : Division := ⟨request,good,need,title,some acquire⟩
private def shared : Division := {treatedAsJoint with title.position := .bothSpouses .yes, purchase := none}
private def sole : Division := {treatedAsJoint with title.position := .oneSpouse question.other .yes}
private def other : Division := {treatedAsJoint with title.position := .thirdParty "Leasinganbieter J6" .yes}
private def openTitle : Division := {treatedAsJoint with title.position := .unknown}
private def beforeWedding : Division := {treatedAsJoint with purchase := some {acquire with tookPlace := .known 90}}
private def notHousehold := {treatedAsJoint with good.wasHouseholdGoodForThisSpousalHousehold := .no}
private def equitable := {treatedAsJoint with interests := ⟨question,550,.unknown,.no,.yes⟩}
private def handover : Implementation := ⟨question,"Zuordnung Z8",question.other,question.asks,.known 535,.known 540,.yes,.yes,.yes⟩
private def deliveredOnly : Implementation := {handover with titleActuallyTransferred := ⟨.no,none⟩}
private def compensated : Compensation :=
  ⟨handover,some ⟨question,handover.allocation,540,550,19600,.yes⟩⟩
private def convertedTitle : Division := {treatedAsJoint with title.position := .oneSpouse question.asks .yes}
private def unmeasured : Compensation := {compensated with amount := none}
private def fromSeparateAct : Compensation := {compensated with act.allocation := "Fremdvorgang H25"}
private def wrongTransferor : Implementation := {handover with transferorHadTitleOfThisGoodImmediatelyBefore := .no}
private def reversedByTheActualAllocation : Compensation := {compensated with
  act.transferor := question.asks
  act.recipient := question.other}
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 24000
set_option maxHeartbeats 130000000

theorem only_the_eligible_good_with_the_fairness_ground_can_be_claimed :
    treatedAsJoint.claims.established ∧ shared.claims.established ∧ equitable.claims.established ∧
    notHousehold.claims.established false ∧ sole.claims.established false ∧ other.claims.established false ∧
    openGuard openTitle.claims ∧
    ({treatedAsJoint with interests := ⟨question,550,.yes,.no,.no⟩} : Division).claims.established false :=
  by decide

theorem matrimonial_acquisition_fiction_depends_on_no_established_sole_title :
    treatedAsJoint.fiction.established ∧ openGuard shared.fiction ∧ (sole.title.provedSoleSpouse request).established ∧
    sole.fiction.established false ∧ other.fiction.established false ∧ openGuard openTitle.fiction ∧
    beforeWedding.fiction.established false ∧
    ({treatedAsJoint with purchase := some {acquire with acquiredForThisJointHousehold := .no}} : Division).fiction.established false :=
  by decide

theorem actual_conveyance_independently_causes_compensation_even_with_open_amount :
    (handover.delivered treatedAsJoint).established ∧ (handover.conveyed treatedAsJoint).established ∧
    (deliveredOnly.delivered treatedAsJoint).established ∧ (deliveredOnly.conveyed treatedAsJoint).established false ∧
    (compensated.owed convertedTitle).established ∧ (compensated.quantified convertedTitle).established ∧
    (unmeasured.owed convertedTitle).established ∧ openGuard (unmeasured.quantified convertedTitle) ∧
    (fromSeparateAct.owed convertedTitle).established ∧ openGuard (fromSeparateAct.quantified convertedTitle) ∧
    (reversedByTheActualAllocation.owed convertedTitle).established false ∧
    (({compensated with act := wrongTransferor} : Compensation).owed treatedAsJoint).established false :=
  by decide

private def demo (id story : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"EHH-" ++ id,story,findings,some 550,[],[]⟩

def cases : List PackageCase := [
  demo "WASCHMASCHINE-AUS-GEMEINSAMEM-HAUSHALT" "Die Maschine wurde während der Ehe für den gemeinsamen Haushalt angeschafft. Belegte andere Billigkeitsgründe können den Anspruch auch ohne festgestellten Mehrbedarf tragen. Bei gesichertem gemeinsamen Rechtstitel reicht dieser ohne entsprechenden Anschaffungsnachweis."
    (treatedAsJoint.rules ++ shared.rules ++ equitable.rules),
  demo "ALLEINEIGENTUM-ODER-UNGEKLAERTE-AKTE" "Die Behandlung als gemeinsames Eigentum ist auf die Verteilungsfrage beschränkt. Feststehendes Alleineigentum eines Ehegatten, ein nachweislich ausschließlich berechtigter Dritter und ungeklärtes Eigentum führen zu unterschiedlichen Befunden."
    (sole.rules ++ other.rules ++ openTitle.rules ++ beforeWedding.rules ++ notHousehold.rules),
  demo "UEBEREIGNUNG-UND-VERGUETUNG" "Nutzung ab Marke 535 und Eigentumsübertragung ab 540 sind getrennt. Erst die wirksame Übertragung im Zuge der Verteilung trägt den Anspruch auf angemessenen Geldausgleich. Die identisch zugeordnete Höhe liegt einmal bei 19600 Cent und bleibt ohne passenden Wertbeleg offen."
    (handover.rules treatedAsJoint ++ deliveredOnly.rules treatedAsJoint ++ compensated.rules convertedTitle ++
      unmeasured.rules convertedTitle ++ fromSeparateAct.rules convertedTitle ++ reversedByTheActualAllocation.rules convertedTitle)]

def package : Package := ⟨"divorce-household-goods","Verteilung von Haushaltsgegenständen bei Scheidung nach § 1568b BGB",cases⟩

end GermanLegalLean.BGB.DivorceHouseholdCases
