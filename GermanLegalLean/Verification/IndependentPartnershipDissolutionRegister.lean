import GermanLegalLean.Statutes.BGB.PartnershipDissolutionRegister

namespace GermanLegalLean.Verification.IndependentPartnershipDissolutionRegister

open GermanLegalLean GermanLegalLean.BGB PartnershipFormationAndSeat
open PartnershipDissolutionGrounds PartnershipDissolutionRegister
open PartnershipRegistration (Filing FilingParticipation)
open PerformanceBreach (Occurrence)
open Obligations (Datum)

set_option maxRecDepth 17000
set_option maxHeartbeats 115000000

private def unresolved (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := unresolved g && g.gaps.any (·.evidence == Evidence.disputed)
private def r : Ref := ⟨"Elsternweg-Atelier-GbR","Vertrag A09 der drei Mitglieder"⟩
private def e (label : String) (atTime : Tick) : Occurrence := ⟨label,atTime,.yes⟩
private def formed : Formation := ⟨r,e "Rechtlich wirksamer Gesellschaftsvertrag" 73,["Greta","Matteo","Nasir"],
  "Betrieb eines gemeinsamen Textilateliers",350,.yes,.yes,.yes⟩
private def will : ActualWill := ⟨r,e "Alle wollen als diese Gesellschaft nach außen teilnehmen" 85,.yes,.unknown,.yes,.no,.unknown⟩
private def c : Company := ⟨formed,.found (some will),.found none⟩
private def entry : Registration := ⟨r,.society,"Registergericht des Ateliersitzes","GsR 319",
  e "Tatsächlich eingetragen" 103,.yes,.found 350,.yes,.yes,.unknown⟩
private def term : GroundEvidence := .expiration ⟨⟨r,e "Ablauf der verbindlich vereinbarten Vertragsdauer" 133,.unknown⟩,"Ateliervertrag Nummer 13",.yes⟩
private def openCompany : Opening := ⟨⟨r,e "Tatsächliche Eröffnung über das Gesellschaftsvermögen" 139,.unknown⟩,
  "Insolvenzgericht Rechtssitz","14 IN 37",r,.yes⟩
private def dies : AdditionalGround := ⟨⟨r,e "Tatsächlich dokumentierter Tod von Greta" 138,.unknown⟩,
  "Konkret wirksame Todesfall-Auflösungsklausel",.death "Greta" .yes,.yes,.yes⟩
private def personalInsolvency : AdditionalGround := ⟨⟨r,e "Tatsächliche Eröffnung über Gretas Privatvermögen" 140,.unknown⟩,
  "Geltende Vertragsklausel über Privatinsolvenz",.memberInsolvency "Greta" .yes,.yes,.yes⟩
private def matter (d : GroundEvidence) : RegisterMatter := ⟨⟨c,.externalFacts d,.yes⟩,.entered entry,211⟩
private def ordinary := matter term
private def companyOpening := matter (.opening openCompany)
private def personalOpening := matter (.additional personalInsolvency)
private def office : OfficeEntry := ⟨companyOpening.dissolution.key,entry.court,entry.number,
  e "Konkret amtlich vollzogene Eintragung" 199,.yes,.yes,.yes,.unknown⟩

private def anotherGroundKey := {companyOpening.dissolution.key with event := "Eine andere Grundakte"}

theorem only_the_company_insolvency_route_assigns_the_court_to_record_the_reason_and_dissolution :
    ordinary.partnersOweFiling.established ∧ ordinary.courtMustEnter.established false ∧
    companyOpening.courtMustEnter.established ∧ companyOpening.membersExcusedInInsolvencyRoute.established ∧
    companyOpening.partnersOweFiling.established false ∧
    personalOpening.partnersOweFiling.established ∧ personalOpening.courtMustEnter.established false ∧
    (office.performed companyOpening).established ∧
    ({office with recordsIndividuallyIdentifiedGround := .no}.performed companyOpening).established false ∧
    ({office with dissolution := anotherGroundKey}.performed companyOpening).established false :=
  by decide +kernel

private def filing : Filing := ⟨r,"Anmeldung R52",entry.court,210,.found (some (e "Zugang der Anmeldung an Gericht" 210))⟩
private def actor (who : String) : FilingParticipation :=
  ⟨r,filing.identity,who,e ("Individuell wirksame Anmeldungshandlung " ++ who) 194,.yes,.unknown⟩
private def dossier : FilingRecord := ⟨filing,.dissolution ordinary.dissolution.key,
  ⟨r,filing.identity,210,formed.founders,[],.yes⟩,formed.founders.map actor,.yes,.yes,.unknown⟩
private def contradictedActor := {actor "Nasir" with legallyActsForPartyHere := .no}

theorem a_filing_under_the_general_route_needs_all_members_and_respects_proven_legal_absence :
    (ordinary.partnersFiled dossier).established ∧
    (ordinary.partnersFiled {dossier with participations := [actor "Greta",actor "Matteo"]}).established false ∧
    unresolved (ordinary.partnersFiled {dossier with
      participations := [actor "Greta",actor "Matteo"], recordOfRelevantParticipantActsIsComplete := .unknown}) ∧
    ({ordinary with registered := .notEntered r .society 211 .yes}.partnersOweFiling).established false :=
  by decide +kernel

private def credibleAlternative := {actor "Nasir" with acted := e "Späterer tatsächlich unabhängig wirksamer Mitwirkungsakt für Nasir" 196}
private def conflictingPapers := dossier.participations ++ [contradictedActor]

theorem same_filing_action_disputed_but_a_distinct_proven_participation_for_that_person_still_counts :
    disputed (ordinary.partnersFiled {dossier with participations := conflictingPapers}) ∧
    (ordinary.partnersFiled {dossier with participations := conflictingPapers ++ [credibleAlternative]}).established :=
  by decide +kernel

private def bereaved := matter (.additional dies)
private def survivors := ["Matteo","Nasir"]
private def omitted : FilingRecord := {dossier with
  concerns := .dissolution bereaved.dissolution.key
  roster := ⟨r,filing.identity,210,survivors,["Ada als wirkliche Erbin"],.yes⟩
  participations := survivors.map actor}
private def impediment : HeirObstacle := ⟨bereaved.dissolution.key,"Greta",filing.identity,["Ada als wirkliche Erbin"],.yes⟩

theorem special_obstacles_dispense_only_with_the_identified_heirs_for_the_correct_dissolution_filing :
    (impediment.mayOmit bereaved omitted).established ∧
    (bereaved.filedWithoutHeirs omitted impediment).established ∧
    (bereaved.partnersFiled omitted).established false ∧
    (bereaved.filedWithoutHeirs {omitted with participations := [actor "Matteo"]} impediment).established false ∧
    (bereaved.filedWithoutHeirs omitted {impediment with affectedHeirs := ["Fremder Erbe"]}).established false :=
  by decide +kernel

#print axioms only_the_company_insolvency_route_assigns_the_court_to_record_the_reason_and_dissolution
#print axioms a_filing_under_the_general_route_needs_all_members_and_respects_proven_legal_absence
#print axioms same_filing_action_disputed_but_a_distinct_proven_participation_for_that_person_still_counts
#print axioms special_obstacles_dispense_only_with_the_identified_heirs_for_the_correct_dissolution_filing

end GermanLegalLean.Verification.IndependentPartnershipDissolutionRegister
