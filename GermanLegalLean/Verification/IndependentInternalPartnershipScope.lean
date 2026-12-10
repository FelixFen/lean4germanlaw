import GermanLegalLean.Statutes.BGB.PartnershipInternalScope

namespace GermanLegalLean.Verification.IndependentInternalPartnershipScope

open GermanLegalLean GermanLegalLean.BGB
open PartnershipFormationAndSeat PartnershipLiquidationBasis PartnershipMemberContributions PartnershipInternalScope
open PerformanceBreach (Occurrence)

private def unresolved (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := unresolved g && g.gaps.any (·.evidence == Evidence.disputed)
private def event (id : String) (atTime : Tick) : Occurrence := ⟨id,atTime,.yes⟩
private def ada := "Ada Lenz"
private def berit := "Berit Haye"
private def can := "Can Mert"
private def neighbors : Ref := ⟨"Innenverhältnis An der Allee", "Private gemeinschaftliche Pflegeabrede A6"⟩
private def created : Formation := ⟨neighbors,event "Wirksame Pflegeabrede" 30,[ada,berit,can],
  "Abrechnung gemeinsamer Ausgaben für alle sieben Bäume zwischen den drei Nachbarn",106,.yes,.yes,.yes⟩
private def internalWill : ActualWill := ⟨neighbors,event "Festgestellter ausschließlich interner Zweck der Pflegeabrede" 32,
  .yes,.unknown,.no,.yes,.unknown⟩
private def internalCompany : Company := ⟨created,.found (some internalWill),.found none⟩
private def assessed : InternalContext := ⟨neighbors,88,.notEntered neighbors .society 88 .yes,.yes,.yes⟩
private def item (holder : Holding) : AssetAssignment := ⟨assessed,"Konkret beurteilte Heckenschere X4",
  event "Untersuchung der tatsächlich bestehenden Eigentumszuordnung" 79,holder⟩
private def initialRegistry : Registration := ⟨neighbors,.society,"Registergericht des tatsächlich festgestellten Orts","GsR 6",
  event "Wirksame Eintragung derselben Gesellschaft" 77,.yes,.found 90,.yes,.yes,.unknown⟩

theorem an_internal_partnership_cannot_hold_its_own_assets_and_private_titles_are_evaluated_separately :
    (assessed.lacksOwnAssets internalCompany).established ∧
    ((item .claimedCompanyOwnership).qualifiesAsOwnCompanyAsset internalCompany).established false ∧
    unresolved ((item .claimedCompanyOwnership).withPrivateOwner internalCompany ada) ∧
    ((item (.fractional [ada,berit] .yes)).withPrivateOwner internalCompany berit).established ∧
    ((item (.trusteeship ada [berit,can] .yes)).withPrivateOwner internalCompany ada).established ∧
    ((item (.trusteeship ada [berit,can] .yes)).withPrivateOwner internalCompany berit).established false ∧
    unresolved ((item (.individual ada .unknown)).withPrivateOwner internalCompany ada) ∧
    disputed ({assessed with registration := .entered initialRegistry}.lacksOwnAssets internalCompany) ∧
    unresolved (assessed.lacksOwnAssets {internalCompany with actual := .unknown}) := by decide +kernel

private def relationship : InternalRelationship := ⟨assessed,⟨neighbors,ada,88,.yes⟩,⟨neighbors,berit,88,.yes⟩,
  "Rechtsbeziehung der beiden beteiligten Nachbarinnen untereinander",.yes⟩
private def includedByStatute : List ChapterProvision := [.section708,.section709,.section710,.section711,.section711a,.section712,
  .section714,.section715,.section715a,.section716,.section717Paragraph1,.section718]
private def omittedByStatute : List ChapterProvision := [.section712a,.section713,.section715b,.section717Remaining]

theorem the_statutory_cross_reference_has_a_specific_list_and_stays_between_proven_members :
    includedByStatute.all (fun provision => (relationship.corresponding internalCompany provision).established) ∧
    omittedByStatute.all (fun provision => (relationship.corresponding internalCompany provision).established false) ∧
    (InternalRelationship.corresponding {relationship with otherParticipant := ⟨neighbors,"Dritte Person ohne Mitgliedsstellung",88,.no⟩}
      internalCompany .section717Paragraph1).established false ∧
    unresolved (InternalRelationship.corresponding {relationship with otherParticipant.legalMembershipAtMarker := .unknown}
      internalCompany .section717Paragraph1) ∧
    ({relationship with concernsOnlyTheirInternalRelationship := .no}.corresponding internalCompany .section716).established false :=
  by decide +kernel

#print axioms an_internal_partnership_cannot_hold_its_own_assets_and_private_titles_are_evaluated_separately
#print axioms the_statutory_cross_reference_has_a_specific_list_and_stays_between_proven_members

end GermanLegalLean.Verification.IndependentInternalPartnershipScope
