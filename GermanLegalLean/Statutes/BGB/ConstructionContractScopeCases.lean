import GermanLegalLean.Statutes.BGB.ConstructionContractScope

namespace GermanLegalLean.BGB.ConstructionContractScopeCases

open ConstructionContractScope
open WorkContracts (Review WorkRef)
open WorkContracts.Examples (day)

private def r : Review :=
  ⟨⟨"BV 22","Bauwerk Eder GmbH","Immobilienkreis Höhner","Sanierung des Entwässerungswerks H2"⟩,
    day 2030 7 3,.occurred (day 2030 5 6),.yes,.yes,.yes⟩
private def part : Site :=
  ⟨"Tragwerk des Durchlasses T8",.part "Entwässerungsbauwerk H2" .buildingOrStructure .yes,.yes⟩
private def outdoor : Site := ⟨"Drainageanlage G7",.main .outdoorFacility,.yes⟩
private def conversions : WorkScope := ⟨r.ref,part,.conversion,.yes⟩
private def maintenance : WorkScope := {conversions with kind := .maintenance}
private def significance : UpkeepImportance := ⟨r.ref,part.id,"Entwässerungsbauwerk H2",.no,.no,.yes⟩
private def slight : UpkeepImportance := {significance with forIntendedUse := .no}

theorem four_operations_can_qualify_for_a_structure_an_outdoor_facility_or_an_identified_part :
    (conversions.directConstruction r).established ∧
    ({conversions with target := outdoor,kind := .creation}.directConstruction r).established ∧
    ({conversions with kind := .restoration}.directConstruction r).established ∧
    ({conversions with target := outdoor,kind := .removal}.directConstruction r).established ∧
    ({conversions with target.relation := .part "Entwässerungsbauwerk eines anderen Bestellers" .buildingOrStructure .no}.directConstruction r).established false ∧
    ({conversions with contract.id := "BV 10"}.directConstruction r).established false :=
  by decide

theorem significant_maintenance_has_one_of_three_distinct_grounds_and_remains_object_specific :
    (maintenance.maintenanceConstruction r significance).established ∧
    (maintenance.maintenanceConstruction r {slight with forConstruction := .yes}).established ∧
    (maintenance.maintenanceConstruction r {slight with forExistence := .yes}).established ∧
    (maintenance.maintenanceConstruction r slight).established false ∧
    ({maintenance with target := outdoor}.maintenanceConstruction r
      {significance with targetId := outdoor.id,mainStructureId := outdoor.id}).established false ∧
    ({maintenance with target.relation := .part "Entwässerungsbauwerk K9" .buildingOrStructure .yes}.maintenanceConstruction r
      significance).established false ∧
    (maintenance.maintenanceConstruction r {significance with targetId := "anderes Bauwerk"}).established false :=
  by decide

theorem chapter_follows_either_qualifying_route_and_keeps_undetermined_importance_open :
    (conversions.chapterApplies r slight).established ∧
    (maintenance.chapterApplies r significance).established ∧
    (maintenance.chapterApplies r slight).established false ∧
    let unresolved := maintenance.chapterApplies r {slight with forExistence := .unknown}
    !unresolved.established && !unresolved.established false :=
  by decide

private def branch (id source subject text : String) (guard : Guard) : Branch String :=
  ⟨"construction-contract-" ++ id,[source],subject,text,guard,r.concluded.when?.bind AvoidanceGrounds.Moment.tick?⟩

private def demo (id description : String) (w : WorkScope) (i : UpkeepImportance) : PackageCase :=
  ⟨"construction-contract-" ++ id,description,[
    branch "direct" constructionSource (r.ref.subject ++ " · " ++ w.target.id)
      "Die zugesagte Bauleistung ist ein Bauvertrag nach § 650a Abs. 1 Satz 1."
      (w.directConstruction r),
    branch "important-maintenance" maintenanceSource (r.ref.subject ++ " · " ++ w.target.id)
      "Wesentliche Instandhaltung des konkreten Bauwerks begründet einen Bauvertrag."
      (w.maintenanceConstruction r i),
    branch "chapter" chapterSource (r.ref.subject ++ " · " ++ w.target.id)
      "Die ergänzenden Bauvertragsvorschriften der §§ 650b–650h sind für diese Vertragsart eröffnet."
      (w.chapterApplies r i)],r.asOf.tick?,[],[]⟩

def package : Package :=
  ⟨"construction-contract-scope","Begriff und Anwendungsbereich des Bauvertrags nach § 650a BGB",[
    demo "conversion-of-part" "Der Werkvertrag betrifft den nachweislich zugeordneten Umbau eines Teils des Bauwerks." conversions significance,
    demo "outdoor-creation" "Die Herstellung der konkret bestimmten Außenanlage ist geschuldet."
      {conversions with target := outdoor,kind := .creation} significance,
    demo "outdoor-removal" "Die Beseitigung gerade dieser Außenanlage ist geschuldet."
      {conversions with target := outdoor,kind := .removal} significance,
    demo "material-use" "Die Instandhaltung ist für den bestimmungsgemäßen Gebrauch des Bauwerks wesentlich."
      maintenance significance,
    demo "material-structure" "Nur die Bedeutung für die Konstruktion des Bauwerks ist positiv belegt."
      maintenance {slight with forConstruction := .yes},
    demo "not-material" "Die Instandhaltung ist in keinem der drei gesetzlich bezeichneten Bezüge wesentlich."
      maintenance slight,
    demo "maintaining-outdoor-facility" "Die Instandhaltung betrifft eine nachweislich als Außenanlage eingeordnete Anlage."
      {maintenance with target := outdoor} {significance with targetId := outdoor.id,mainStructureId := outdoor.id},
    demo "importance-for-another-main-structure" "Der Bedeutungstest aus Bauwerk H2 wurde für denselben Teilnamen im Bauwerk K9 beigefügt."
      {maintenance with target.relation := .part "Entwässerungsbauwerk K9" .buildingOrStructure .yes} significance,
    demo "importance-open" "Die Bedeutung für den Bestand ist ungeklärt."
      maintenance {slight with forExistence := .unknown},
    demo "different-main-structure" "Die behauptete Zuordnung des umgebauten Teils zu dem bezeichneten Bauwerk ist widerlegt."
      {conversions with target.relation := .part "anderes Bauwerk" .buildingOrStructure .no} significance
  ]⟩

end GermanLegalLean.BGB.ConstructionContractScopeCases
