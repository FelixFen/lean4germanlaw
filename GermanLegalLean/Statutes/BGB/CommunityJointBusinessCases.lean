import GermanLegalLean.Statutes.BGB.CommunityJointBusiness

namespace GermanLegalLean.BGB.CommunityJointBusinessCases

open FamilySupport MarriageContracts MarriageContractCare MarriageContractEffects
open CommunityAssetHoldings CommunityJointManagement CommunityJointBusiness
open CommunitySoleExceptionalPowers (BusinessAction RestrictiveAct ExternalOpposition)
open KinshipAndParentage (Event)
open MarriageImpediments (Key)

private def spouses : Key := ⟨"Ehe E58","Liv Bartels","Jona Wolf"⟩
private def couple : Couple := ⟨spouses,155,690,.yes,.yes,.no⟩
private def contract : MarriageContracts.Contract :=
  ⟨spouses,"Ehevertrag H34",.known 155,690,.existing couple,.yes,.yes⟩
private def terms : Terms := ⟨contract.id,"Gütergemeinschaft K11",.yes,[.chooseCommunity],.yes⟩
private def record : JointRecording := ⟨contract.id,"Termin J8","Notar Z50","Urkunde M3",
  ⟨spouses.first,spouses.first,"Termin J8",.known 155,.yes⟩,⟨spouses.second,spouses.second,"Termin J8",.known 155,.yes⟩,.yes⟩
private def participates (person : String) : SpouseParticipation :=
  ⟨person,person,.personally,⟨some 34,.no,.no,.no,.no,.no⟩,.noneApplicable .yes⟩
private def agreement : OperativeAgreement := ⟨contract,terms,.jointNotarial record,participates spouses.first,participates spouses.second,
  .noRestrictiveReferrals .yes,.known 190,.yes,.yes,.yes⟩
private def jointAt (date : Tick) : JointManagement := ⟨⟨agreement,date,.yes⟩,.joint "Gemeinsame Verwaltung T27" .yes⟩

private def venture : JointEnterprise :=
  ⟨jointAt 350,"Betrieb P36","Tischlerei R8",spouses.second,spouses.first,.known 220,.yes⟩
private def permission : SpousalConsent := ⟨spouses.first,venture.id,"Einwilligung Z10",.known 205,.yes⟩
private def knowledge : SpousalKnowledge := ⟨spouses.first,venture.id,.known 245,.yes⟩
private def permitted : BusinessReview :=
  {enterprise := venture, caseReview := 600, permission := some permission,
   permissionFileComplete := .yes, restrictionFileComplete := .yes}
private def tacit : BusinessReview := {permitted with permission := none,awareness := some knowledge}
private def customer := "Baubeschaffung Monheim GmbH"
private def purchase : BusinessAction := ⟨venture.id,venture.operator,customer,"Holzbeschaffung J6",.transaction,.yes⟩
private def lawsuit : BusinessAction := {purchase with id := "Streit aus Holzlieferung M9",matter := .litigation}
private def declaration : BusinessAction := {purchase with id := "Einseitige Geschäftserklärung F7",matter := .unilateral venture.operator}
private def objection : RestrictiveAct := ⟨venture.id,venture.other,"Einspruch X12",.objection,.known 300,.yes⟩
private def revocation : RestrictiveAct := {objection with id := "Widerruf E18",kind := .revocation}
private def adverse : ExternalOpposition :=
  ⟨objection.id,customer,purchase.id,.transaction purchase.id (.known 350) .yes,.checked 350 .yes .no,.excluded .yes,.yes⟩
private def ignorant : ExternalOpposition := {adverse with knowledge := .checked 350 .no .no}
private def atPendency : ExternalOpposition := {adverse with
  action := lawsuit.id,
  externalSubject := .judgment lawsuit.id "Aktenzeichen V7" (.known 350) (.known 495) (.known 505) .yes}
private def opposed : BusinessReview := {tacit with restrictions := [objection],publicity := [adverse]}
private def revoked : BusinessReview :=
  {permitted with restrictions := [revocation],publicity := [{adverse with restriction := revocation.id}]}
private def reinstated : BusinessReview := {revoked with
  permission := some {permission with declaration := "Neue Einwilligung U20",effective := .known 320}}
private def reverseRoles : BusinessReview := {permitted with
  enterprise := {venture with operator := spouses.first,other := spouses.second}
  permission := some {permission with spouse := spouses.second}}

private def actId := "Einzelgeschäft V57"
private def lacked : UnapprovedAct :=
  ⟨jointAt 360,actId,spouses.second,spouses.first,.known 360,.yes,.otherTransaction .yes .no⟩
private def claim : RestitutionEvidence :=
  ⟨actId,contract.id,"Fräse V5","Gläubigerin L46",500,.returnAsset "Fräse V5" .yes⟩
private def enriched : PoolGain := ⟨lacked,claim.claimant,claim.item,.known 380,500,.yes,.yes,some claim,.recorded 500 .yes⟩
private def valueClaim : PoolGain := {enriched with restitution := some {claim with review := .compensateValue 12500 .yes}}
private def independentRight : Classification := ⟨(jointAt 360).community,
  ⟨spouses,contract.id,"Forderung X15",spouses.second,"Gemeinsame Forderung",.initial .yes,.yes,.yes,.yes⟩,[],.yes⟩
private def disposal : CommunityJointApproval.Disposition :=
  ⟨jointAt 360,actId,independentRight,spouses.second,spouses.first,.known 360,
    .reviewed actId spouses.first 360 .no,.yes,.yes⟩
private def enrichmentFromDisposition : PoolGain := {enriched with transaction.consent := .disposition disposal}

private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def supported (findings : List (Branch String)) (id : String) : Bool :=
  findings.any (fun finding => finding.id == id && finding.supported)

set_option maxRecDepth 34000
set_option maxHeartbeats 60000000

theorem actual_independent_business_and_the_specific_affair_are_required_in_either_spousal_role :
    (permitted.dispenses purchase).established ∧ (permitted.dispenses lawsuit).established ∧
    (reverseRoles.dispenses {purchase with operator := spouses.first}).established ∧
    (permitted.dispenses {purchase with arisesOutOfThisBusinessOperation := .no}).established false ∧
    ({permitted with enterprise.independentlyOperated := .no}.dispenses purchase).established false ∧
    ({permitted with enterprise.management.arrangement := .sole spouses.first "Alleinverwaltung" .yes}.dispenses purchase).established false ∧
    openGuard ({permitted with permission := some {permission with business := "Anderer Betrieb"},permissionFileComplete := .unknown}.dispenses purchase) :=
  by decide

theorem unilateral_action_keeps_address_rule_and_correct_address_separate :
    (permitted.addressFits declaration).established ∧
    (permitted.addressFits {declaration with matter := .unilateral spouses.first}).established false ∧
    openGuard (permitted.addressFits {declaration with matter := .unilateral ""}) ∧
    supported (permitted.rules {declaration with matter := .unilateral spouses.first})
      "betriebliches-einseitiges-geschaeft-ist-an-betreibenden-ehegatten-zu-richten" := by decide

theorem tacit_consent_depends_on_same_operation_actual_knowledge_and_reviewed_no_objection :
    tacit.tacit.established ∧ (tacit.dispenses purchase).established ∧
    ({tacit with awareness := some {knowledge with acquired := .known 400}}.tacit).established false ∧
    ({tacit with awareness := some {knowledge with knowsThisIndependentOperation := .no}}.tacit).established false ∧
    openGuard ({tacit with awareness := some {knowledge with business := "Fremde Werkstatt"}}.tacit) ∧
    openGuard ({tacit with restrictionFileComplete := .unknown}.tacit) ∧
    opposed.tacit.established false := by decide

theorem internal_opposition_and_revocation_lose_external_permission_only_for_protected_context :
    (opposed.publicEffect purchase).established ∧ (opposed.dispenses purchase).established false ∧
    (revoked.dispenses purchase).established false ∧
    ({opposed with publicity := [ignorant]}.dispenses purchase).established ∧
    ({opposed with publicity := [ignorant]}.dispenses {purchase with third := spouses.first}).established false ∧
    openGuard ({opposed with publicity := [{ignorant with legacy := .unknown}]}.publicEffect purchase) ∧
    openGuard (opposed.dispenses {purchase with third := "Zweite Kundin"}) ∧
    openGuard ({opposed with publicity := [{adverse with knowledge := .checked 360 .yes .no}]}.dispenses purchase) := by decide

theorem later_effective_consent_removes_the_linked_earlier_restriction_at_the_action :
    (revoked.publicEffect purchase).established ∧
    (reinstated.publicEffect purchase).established false ∧ (reinstated.dispenses purchase).established ∧
    openGuard ({reinstated with permission := some {permission with effective := .known 300}}.dispenses purchase) ∧
    openGuard ({revoked with permissionFileComplete := .unknown}.publicEffect purchase) ∧
    ({reinstated with permission := some {permission with effective := .known 370}}.publicEffect purchase).established :=
  by decide

theorem litigation_uses_pendency_not_judgment_and_current_finality_is_relevant :
    ({opposed with publicity := [atPendency]}.publicEffect lawsuit).established ∧
    ({opposed with publicity := [atPendency]}.dispenses lawsuit).established false ∧
    openGuard ({opposed with publicity := [atPendency],caseReview := 480}.dispenses lawsuit) ∧
    openGuard ({opposed with publicity := [atPendency]}.dispenses {lawsuit with matter := .transaction}) ∧
    openGuard ({opposed with publicity := [{atPendency with knowledge := .checked 505 .yes .no}]}.dispenses lawsuit) :=
  by decide

theorem enrichment_presupposes_a_linked_unauthorized_act_and_a_gain_for_this_pool :
    enriched.basis.established ∧ enrichmentFromDisposition.restoration.established ∧
    ({enriched with transaction.consent := .otherTransaction .no .no}.basis).established false ∧
    ({enriched with transaction.consent := .otherTransaction .yes .yes}.basis).established false ∧
    ({enriched with advantageEnteredThisPool := .no}.basis).established false ∧
    ({enriched with received := .known 330}.basis).established false ∧
    openGuard ({enriched with advantageCausedByThisAct := .unknown}.basis) ∧
    openGuard ({enrichmentFromDisposition with transaction.consent := .disposition {disposal with transaction := "Fremde Verfügung"}}.basis) :=
  by decide

theorem restitution_uses_separate_typed_restitution_evidence_for_item_or_value :
    enriched.restoration.established ∧ valueClaim.restoration.established ∧
    ({enriched with restitution := some {claim with review := .noRestitution .yes}}.restoration).established false ∧
    openGuard ({enriched with restitution := some {claim with assessedAt := 510}}.restoration) ∧
    openGuard ({enriched with restitution := some {claim with claimant := "Andere Person"}}.restoration) ∧
    openGuard ({enriched with restitution := none}.restoration) ∧
    ({enriched with ratification := .recorded 500 .no}.basis).established ∧
    ({enriched with ratification := .recorded 500 .no}.restoration).established false ∧
    openGuard ({enriched with ratification := .recorded 480 .yes}.restoration) := by decide

private def demo (id description : String) (rules : List (Branch String)) (assessment : Tick := 600) : PackageCase :=
  ⟨"UE-" ++ id,description,rules,some assessment,[],[]⟩

def cases : List PackageCase := [
  demo "HOLZBESCHAFFUNG-MIT-EINWILLIGUNG" "Die andere Eheperson hat dem selbständigen Betrieb der Tischlerei zugestimmt. Die konkret zugeordnete Holzbestellung dient diesem Betrieb."
    (permitted.rules purchase),
  demo "RECHTSSTREIT-AUS-DER-TISCHLEREI" "Der Rechtsstreit betrifft eine Lieferung für die Tischlerei, in deren selbständigen Betrieb wirksam eingewilligt wurde."
    (permitted.rules lawsuit),
  demo "PRIVATKAUF-OHNE-ZUSAMMENHANG" "Die Bestellung wurde für den Privatbedarf vorgenommen. Ein rechtlicher Zusammenhang mit der Tischlerei ist ausgeschlossen."
    (permitted.rules {purchase with arisesOutOfThisBusinessOperation := .no}),
  demo "EINWILLIGUNG-FUER-ANDEREN-BETRIEB" "Die vorgelegte Einwilligung betrifft einen anderen Betrieb. Die für diese Tischlerei einschlägige Einwilligung ist nicht abschließend geprüft."
    ({permitted with permission := some {permission with business := "Anderer Betrieb"}, permissionFileComplete := .unknown}.rules purchase),
  demo "EINSEITIGES-GESCHAEFT-AN-BETREIBER" "Ein einschlägiges einseitiges Geschäft wurde an die Person gerichtet, welche die Tischlerei selbständig betreibt."
    (permitted.rules declaration),
  demo "EINSEITIGES-GESCHAEFT-AN-ANDERE-PERSON" "Das betriebliche einseitige Geschäft war an den selbständig tätigen Ehegatten zu richten. Die Erklärung ging an den anderen Ehegatten."
    (permitted.rules {declaration with matter := .unilateral spouses.first}),
  demo "BETRIEB-BEKANNT-KEIN-EINSPRUCH" "Die Kenntnis vom Betrieb der Tischlerei war beim Geschäft belegt. Die vollständige fallbezogene Akte schließt einen Einspruch aus."
    (tacit.rules purchase),
  demo "EINSPRUCHSAKTE-NICHT-VOLLSTAENDIG" "Die Kenntnis vom Betrieb steht fest, aber die Einspruchsakte ist nicht abgeschlossen."
    ({tacit with restrictionFileComplete := .unknown}.rules purchase),
  demo "SPAETERE-KENNTNIS" "Die Eheperson erlangte erst nach dem Geschäft erstmals Kenntnis davon, dass die andere Eheperson die Tischlerei selbständig betreibt."
    ({tacit with awareness := some {knowledge with acquired := .known 400}}.rules purchase),
  demo "KENNTNIS-VON-ANDEREM-BETRIEB" "Die Kenntnisfeststellung betrifft eine andere Werkstatt. Die Kenntnis von dieser Tischlerei ist weiterhin ungeklärt."
    ({tacit with awareness := some {knowledge with business := "Andere Werkstatt"}}.rules purchase),
  demo "DRITTE-KENNT-EINSPRUCH" "Der konkrete Einspruch ist wirksam erklärt. Das am Holzgeschäft beteiligte Unternehmen kannte ihn bei dessen Vornahme."
    (opposed.rules purchase),
  demo "DRITTE-KENNT-EINSPRUCH-NICHT" "Der Einspruch war dem beteiligten Unternehmen beim Holzgeschäft ohne grobe Fahrlässigkeit unbekannt. Eine Altregisterwirkung ist ausgeschlossen."
    ({opposed with publicity := [ignorant]}.rules purchase),
  demo "WIDERRUF-ZUM-HOLZGESCHAEFT" "Die frühere Einwilligung wurde wirksam widerrufen. Das am Holzgeschäft beteiligte Unternehmen kannte den Widerruf beim Geschäft."
    (revoked.rules purchase),
  demo "ERNEUTE-EINWILLIGUNG-NACH-WIDERRUF" "Der frühere Widerruf ist dem Kunden bekannt. Der andere Ehegatte hat vor dem Geschäft erneut rechtlich wirksam in den Betrieb eingewilligt."
    (reinstated.rules purchase),
  demo "KEIN-BELEG-FUER-ZWEITEN-KUNDEN" "Die Kenntnis des ersten Kunden ist belegt. Für eine zweite Kundin liegt noch keine zum konkreten Geschäft gehörende Drittprüfung vor."
    (opposed.rules {purchase with third := "Zweite Kundin"}),
  demo "EINSPRUCH-IM-RECHTSKRAEFTIGEN-VERFAHREN" "Das Urteil ist rechtskräftig. Für das konkret zugeordnete Verfahren ist Kenntnis des Einspruchs beim Eintritt der Rechtshängigkeit belegt."
    ({opposed with publicity := [atPendency]}.rules lawsuit),
  demo "KEIN-RECHTSKRAEFTIGES-URTEIL-ZUM-PRUEFTERMIN" "Der konkrete Rechtsstreit war beim Prüftermin anhängig. Das bezeichnete Urteil wird erst später rechtskräftig."
    ({opposed with publicity := [atPendency],caseReview := 480}.rules lawsuit) 480,
  demo "ALTREGISTERFORTWIRKUNG-OFFEN" "Die betroffene Kundin kannte den Einspruch nicht. Eine fallbezogene Prüfung zur etwaigen Altregisterwirkung steht noch aus."
    ({opposed with publicity := [{ignorant with legacy := .unknown}]}.rules purchase),
  demo "BEREICHERUNG-HERAUSGABE-IN-NATUR" "Ein einzeln vorgenommenes Rechtsgeschäft bereichert das Gesamtgut um eine Fräse. Die erforderliche Zustimmung fehlt. Der Rückgabeanspruch ist für diese Fräse geprüft."
    enriched.rules 500,
  demo "BEREICHERUNG-WERTERSATZ" "Die §§ 812 ff. tragen für denselben konkret zugeordneten Vorteil die Rückleistung von 125 Euro aus dem Gesamtgut."
    valueClaim.rules 500,
  demo "MIT-BEGRUENDETER-FEHLENDER-ZUSTIMMUNG-ZUR-VERFUEGUNG" "Die nach § 1453 erforderliche Zustimmung zur Verfügung über eine zugeordnete Forderung fehlt auch zur Bewertung. Das Gesamtgut erlangt daraus einen konkret zugeordneten Vorteil."
    enrichmentFromDisposition.rules 500,
  demo "BEREICHERUNG-IM-PRIVATVERMOEGEN" "Der Vorgang hat nachweislich das Privatvermögen einer Person bereichert. Die Wirkung auf das konkret bezeichnete Gesamtgut ist ausgeschlossen."
    ({enriched with advantageEnteredThisPool := .no}.rules) 500,
  demo "BEREICHERUNG-NACH-WIRKSAMER-GENEHMIGUNG" "Die für das konkrete Geschäft rechtlich wirksame spätere Genehmigung ist belegt. Die besondere Rückgabe nach § 1457 wird bewertet."
    ({enriched with ratification := .recorded 500 .no}.rules) 500,
  demo "GENEHMIGUNGSSTAND-ZUM-PRUEFTERMIN-OFFEN" "Dass eine Genehmigung fehlte, ist nur am früheren Prüftermin festgestellt worden. Die Frage zum aktuellen Prüftermin ist offen."
    ({enriched with ratification := .recorded 480 .yes}.rules) 500,
  demo "BEREICHERUNG-OHNE-RUECKGABE" "Die bereicherungsrechtliche Prüfung ergibt für den Vorteil aus dem konkreten Geschäft keine Pflicht zur Rückgabe."
    ({enriched with restitution := some {claim with review := .noRestitution .yes}}.rules) 500,
  demo "BEREICHERUNGSRECHTLICHER-ANSPRUCH-OFFEN" "Die konkret zugeordnete Bereicherung des Gesamtguts ist belegt. Der Bestand eines Anspruchs nach §§ 812 ff. wurde noch nicht entschieden."
    ({enriched with restitution := none}.rules) 500]

def package : Package :=
  ⟨"community-joint-business","Selbständiges Erwerbsgeschäft und Bereicherung bei gemeinschaftlicher Verwaltung (§§ 1456–1457 BGB)",cases⟩

end GermanLegalLean.BGB.CommunityJointBusinessCases
