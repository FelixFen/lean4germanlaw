import GermanLegalLean.Statutes.BGB.PartnershipFormationAndSeat

namespace GermanLegalLean.BGB.PartnershipFormationAndSeatCases

open PartnershipFormationAndSeat
open PerformanceBreach (Occurrence)
open Obligations (Datum)

def time (marker : String) (atTime : Tick) : Occurrence := ⟨marker,atTime,.yes⟩
def subject : Ref := ⟨"Dienstleistungsprojekt-1","Gesellschaftsvertrag V-1"⟩
def formation : Formation := ⟨subject,time "Wirksamer Gesellschaftsvertrag" 10,["Alma","Béa","Caro"],"Gemeinsamer Betrieb eines Reparaturdienstes",50,.yes,.yes,.yes⟩
def foundingMembers (atTime : Tick) : Members := ⟨subject,atTime,formation.founders,.yes⟩
def outward : ActualWill := ⟨subject,formation.founded,.yes,.unknown,.yes,.no,.unknown⟩
def inward : ActualWill := {outward with participationAsSociety := .no,servesOnlyRelationsAmongMembers := .yes}
def enterprise : EnterprisePurpose := ⟨subject,formation.founded,.found "Werkzeugdienst",.yes,.yes,.yes,.unknown,.unknown⟩
def active : Company := ⟨formation,.found (some outward),.unknown⟩
def presumed : Company := ⟨formation,.unknown,.found (some enterprise)⟩
def rebutted := {presumed with actual := .found (some inward)}
def noKnownMode : Company := ⟨formation,.unknown,.unknown⟩

def lyon : Location := ⟨"Lyon",.other "Frankreich"⟩
def cologne : Location := ⟨"Köln",.germany⟩
def judgement : AgreedLocation := ⟨subject,cologne,time "Köln wird wirksam als Rechtssitz vereinbart" 15,.yes,.unknown,.unknown,.unknown,.unknown⟩
def administration (atTime : Tick) : ManagementLocation := ⟨subject,lyon,atTime,.yes⟩
def entered : Registration := ⟨subject,.society,"Amtsgericht Köln","GsR 18",
  time "Eintragung im Gesellschaftsregister vollzogen" 25,.yes,.found 50,.yes,.unknown,.unknown⟩
def seats (atTime : Tick) : SeatReview := ⟨.found (administration atTime),.found (some judgement),.entered entered⟩
def placeIs (expected actual : Location) : Guard := .check "Der für diese Gesellschaft abgeleitete Sitz ist die konkret geprüfte Gemeinde"
  (expected == actual)
def acted : PublicParticipation := ⟨subject,time "Die Gesellschaft tritt für einen Auftrag selbst auf" 20,foundingMembers 20,.yes,.yes,.unknown⟩
def isOpen (g : Guard) : Bool := !(g.established || g.established false)

private def nonEnterprise := {presumed with enterprise := .found (some {enterprise with operatingAnEnterpriseIsCommonPurpose := .no})}

set_option maxRecDepth 24000
set_option maxHeartbeats 90000000

theorem the_agreement_creates_the_society_before_any_public_appearance :
    (formation.existsAt 10).established ∧ (formation.existsAt 9).established false ∧
    ({formation with founders := ["Alma","Alma"]}.existsAt 10).established false ∧
    ({formation with boundToFurtherCommonPurposeAsAgreed := .no}.existsAt 10).established false ∧
    isOpen ({formation with concludedEffectiveSocietyAgreement := .unknown}.existsAt 10) ∧
    (active.canHoldRightsAndDebts 16).established ∧
    (active.existsOutwardlyBy (.found none) (.notEntered subject .society 16 .yes) 16).established false ∧
    (active.existsOutwardlyBy (.found (some acted)) (.notEntered subject .society 20 .yes) 20).established ∧
    (active.existsOutwardlyBy (.found none) (.entered entered) 26).established := by decide +kernel

theorem common_name_presumption_yields_to_actually_proven_internal_will :
    (presumed.presumesParticipation 30).established ∧ (presumed.canHoldRightsAndDebts 30).established ∧
    (rebutted.presumesParticipation 30).established ∧ (rebutted.presumptionRebutted 30).established ∧
    (rebutted.canHoldRightsAndDebts 30).established false ∧ (rebutted.internalOnly 30).established ∧
    isOpen (noKnownMode.internalOnly 30) ∧ (noKnownMode.memberRulesApply 30).established ∧
    (nonEnterprise.presumesParticipation 30).established false ∧
    isOpen ({presumed with actual := .found (some {inward with participationAsSociety := .yes})}.canHoldRightsAndDebts 30) := by decide +kernel

private def priorWill := {outward with establishedIn := time "Gemeinsamer früherer Teilnahme-Wille" 8,earlierCommonWillAdoptedInThisAgreement := .yes}
private def priorPurpose := {enterprise with statedIn := time "Gemeinsamer früherer Unternehmenszweck" 7,earlierPurposeAdoptedInThisAgreement := .yes}

private def foreignAgreement := {judgement with location := lyon}
private def laterDisputed := {entered with noPriorEffectiveEntry := .unknown}
private def laterSeatAgreement := {judgement with agreed := time "Erst später vorgelegte Sitzvereinbarung" 29}
private def preFoundingAgreement := {judgement with agreed := time "Gemeinsame Sitzabrede vor dem Abschluss" 8}
private def earlyAdoptedOffice := {seats 26 with agreement := .found (some {preFoundingAgreement with earlierAgreementAdoptedInThisCompany := .yes})}
private def earlyUnprovenOffice := {seats 26 with agreement := .found (some preFoundingAgreement)}
private def earlierSeatUnresolved := {seats 26 with agreement := .found (some laterSeatAgreement)}
private def earlierSeatExcluded := {seats 26 with agreement := .found (some {laterSeatAgreement with noEarlierEffectiveSeatAgreement := .yes})}

theorem priority_for_agreed_domestic_seat_requires_effective_registration_at_that_time :
    ((seats 23).withAdministrativeSeat active 23 (placeIs lyon)).established ∧
    ((seats 23).withContractSeat active 23 (placeIs cologne)).established false ∧
    isOpen ((seats 25).withSeat active 25 (placeIs cologne)) ∧
    ((seats 26).withContractSeat active 26 (placeIs cologne)).established ∧
    ((seats 26).withAdministrativeSeat active 26 (placeIs lyon)).established false ∧
    isOpen ({seats 23 with registration := .entered laterDisputed}.withSeat active 23 (placeIs lyon)) ∧
    isOpen (earlierSeatUnresolved.withSeat active 26 (placeIs lyon)) ∧
    (earlierSeatExcluded.withSeat active 26 (placeIs lyon)).established ∧
    (earlyAdoptedOffice.withSeat active 26 (placeIs cologne)).established ∧
    isOpen (earlyUnprovenOffice.withSeat active 26 (placeIs cologne)) ∧
    ({seats 26 with agreement := .found (some foreignAgreement)}.withSeat active 26 (placeIs lyon)).established := by decide +kernel

theorem early_joint_decisions_require_adoption_into_the_actual_partnership_agreement :
    ({active with actual := .found (some priorWill)}.canHoldRightsAndDebts 30).established ∧
    isOpen ({active with actual := .found (some {priorWill with earlierCommonWillAdoptedInThisAgreement := .unknown})}.canHoldRightsAndDebts 30) ∧
    ({presumed with enterprise := .found (some priorPurpose)}.presumesParticipation 30).established := by decide +kernel

private def result (id label : String) (sources : List String) (guard : Guard) : Branch String :=
  ⟨id,sources,subject.company,label,guard,none⟩

private def demo (id desc : String) (atTime : Tick) (results : List (Branch String)) : PackageCase :=
  ⟨id,desc,results,some atTime,[],[]⟩

def cases : List PackageCase := [
  demo "705-GESELLSCHAFTSVERTRAG" "Drei Personen verpflichten sich um Zeitpunkt 10 wirksam zur Förderung eines gemeinsamen Zwecks. Vor diesem Zeitpunkt wurde keine wirksame Gründung festgestellt." 16 [
    result "errichtet" "Der wirksam geschlossene Gesellschaftsvertrag errichtet die Gesellschaft" [formationSource] (formation.existsAt 10),
    result "vor-dem-vertrag" "Vor ihrem wirksamen Gesellschaftsvertrag ist die Gesellschaft bereits zu Zeitpunkt 9 errichtet" [formationSource]
      (formation.existsAt 9),
    result "rechtsfähigkeit" "Der erklärte Teilnahme-Wille trägt die Fähigkeit der Gesellschaft, selbst Rechte und Pflichten zu haben"
      [externalSource] (active.canHoldRightsAndDebts 16),
    result "außenverhältnis" "Die Gesellschaft ist gegenüber Dritten bereits ohne Auftreten und ohne Eintragung entstanden"
      [externalSource] (active.existsOutwardlyBy (.found none) (.notEntered subject .society 16 .yes) 16)],
  demo "705-UNTERNEHMENSZWECK-UND-INNENGESELLSCHAFT" "Ein Unternehmen unter gemeinschaftlichem Namen ist als Gesellschaftszweck bestätigt. Eine separate Variante enthält einen tatsächlich festgestellten gegenteiligen gemeinsamen Willen." 30 [
    result "vermutete-teilnahme" "Der gemeinsam festgelegte Unternehmensbetrieb unter dem gemeinsamen Namen trägt die Vermutung"
      [presumptionSource] (presumed.presumesParticipation 30),
    result "ohne-gegenbeleg" "Die Rechtsfähigkeit wird im Rahmen der belegten Vermutung gestützt" [externalSource,presumptionSource]
      (presumed.canHoldRightsAndDebts 30),
    result "widerlegte-vermutung" "Die festgestellte gemeinsame Ausgestaltung widerlegt die Vermutung für diese Gesellschaft"
      [presumptionSource,internalSource] (rebutted.presumptionRebutted 30),
    result "innenverhältnis" "Die Gesellschaft dient nach dem festgestellten gemeinsamen Willen den Rechtsverhältnissen der Beteiligten untereinander"
      [internalSource] (rebutted.internalOnly 30),
    result "ohne-feststellung" "Ohne Belege über den gemeinsamen Willen liegt eine bloße Innengesellschaft vor"
      [internalSource] (noKnownMode.internalOnly 30)],
  demo "706-SITZ-ZU-DREI-ZEITPUNKTEN" "Die Geschäfte werden tatsächlich in Lyon geführt. Köln ist als inländischer Vertragssitz vereinbart. Die einmalige Registereintragung ist bei Zeitmarke 25 erfolgt, ohne geklärte Reihenfolge zum in derselben Marke geprüften Vorgang." 26 [
    result "verwaltungsort" "Vor der ersten wirksamen Eintragung ist Lyon Verwaltungssitz" [managementSeatSource]
      ((seats 23).withAdministrativeSeat active 23 (placeIs lyon)),
    result "gleichzeitiger-vorgang" "Auch für den zeitlich nicht eingeordneten Vorgang bei Marke 25 ist Köln als Vertragssitz belegt" [agreedSeatSource]
      ((seats 25).withContractSeat active 25 (placeIs cologne)),
    result "vertragssitz" "Nach der wirksamen Eintragung geht der vereinbarte inländische Sitz in Köln vor" [agreedSeatSource]
      ((seats 26).withContractSeat active 26 (placeIs cologne)),
    result "verdrängung" "Nach dem Wechsel der Sitzgrundlage ist weiterhin Lyon der Verwaltungssitz im Sinne des § 706 Satz 1" [managementSeatSource]
      ((seats 26).withAdministrativeSeat active 26 (placeIs lyon))]]

def package : Package := ⟨"partnership-formation-and-seat","Errichtung, Rechtsfähigkeit und Sitz nach §§ 705 und 706 BGB",cases⟩

end GermanLegalLean.BGB.PartnershipFormationAndSeatCases
