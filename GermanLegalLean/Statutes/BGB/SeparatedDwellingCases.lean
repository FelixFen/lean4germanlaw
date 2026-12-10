import GermanLegalLean.Statutes.BGB.SeparatedDwelling
import GermanLegalLean.Statutes.BGB.SeparatedPossessions

namespace GermanLegalLean.BGB.SeparatedDwellingCases

open FamilySupport SeparatedDwelling SeparatedPossessions
open MarriageImpediments (Key)

private def spouses : Key := ⟨"Ehe D44","Noor Nielsen","Andreas Wolf"⟩
private def apart : Couple := ⟨spouses,300,340,.yes,.yes,.yes⟩
private def together : Couple := {apart with liveApart := .no}
private def home : DwellingRef := ⟨spouses,"Wohnung W18","Flurstück F20",.yes⟩
private def lowerFloor := Area.part "Untergeschoss"

private def appliance : HouseholdObject := ⟨spouses,"Waschmaschine G44",300,.yes,.sole spouses.first⟩
private def returnItem : ReturnReview :=
  ⟨appliance,spouses.first,spouses.second,"Herausgabe H4","Nutzung für die nächsten Wochen",.yes,.no,.yes⟩

private def joint : HouseholdObject := {appliance with id := "Trockner G45",title := .jointSpouses}
private def allocation : CommonAllocation := ⟨joint,"Verteilung V5",spouses.second,"Nutzung im getrennten Haushalt",.yes⟩
private def court : CourtReview := ⟨joint,"Aktenzeichen V6","Amtsgericht Ufer","Verwendung des Trockners",.yes,.yes⟩
private def compensation : UseCompensation :=
  ⟨spouses,joint.id,court.docket,spouses.second,spouses.first,"Entgelt für zwei Nutzungsmonate",.yes⟩
private def title : TitleReview := ⟨joint,"Rechtswirksam erfolgte Zuteilung Z19",.yes,.no⟩

private def claim : DwellingClaim := ⟨home,"Wohnungsbegehren A70",spouses.first,spouses.second,300,lowerFloor,.no⟩
private def child : ChildWelfareFinding :=
  ⟨spouses,home.home,claim.request,"Levin",300,.yes,.yes,.yes⟩

private def hardship : HardshipReview := ⟨claim,.no,.assessed child,.yes⟩
private def deed : DwellingTitle := ⟨spouses,home.home,home.parcel,spouses.second,.usufruct,.alone,300,.yes⟩

private def violence : ViolenceReview :=
  ⟨{claim with area := .whole},"Begutachteter Vorfall V82",spouses.second,spouses.first,.known 200,
    .injury .health .yes .yes,.yes,.no,.yes⟩

private def use : UseGrant := ⟨home,"Überlassung G91",lowerFloor,spouses.first,spouses.second,.known 280,.yes⟩
private def interference : UseInterference :=
  ⟨spouses,home.home,use.grant,"Beeinträchtigung B82",spouses.second,lowerFloor,.yes⟩
private def charge : UseCharge :=
  ⟨spouses,home.home,use.grant,spouses.second,spouses.first,"Monatliche Vergütung für Teilnutzung",.yes⟩

private def departure : Departure :=
  ⟨home,"Auszug X41",spouses.second,spouses.first,.known 110,.known 119,.yes,some 270,.yes,.noneWithinDeadline .yes⟩
private def notice : ReturnNotice :=
  ⟨spouses,home.home,departure.file,spouses.second,spouses.first,.known 237,.yes⟩

private def item : PresumptionObject :=
  ⟨spouses,"Sache S37",300,.movable,.singleSpouse spouses.second,.sharedOrNotPersonal⟩
private def creditor : CreditorClaim := ⟨spouses,"F14",item.id,"Michaela Beck",spouses.first,spouses.second,300,.yes⟩

private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 13000
set_option maxHeartbeats 9000000

theorem own_property_may_be_reclaimed_only_subject_to_the_equitable_use_reservation :
    let needed := {returnItem with itemNeededInOtherSpousesSeparateHousehold := .yes}
    (returnItem.returnBasis apart).established ∧
    (returnItem.mayDemandWithoutUseReservation apart).established ∧
    (needed.returnBasis apart).established ∧
    (needed.useOwed apart).established ∧
    (needed.mayDemandWithoutUseReservation apart).established false ∧
    ({needed with equitableToAllowUseInThisExtent := .no}.mayDemandWithoutUseReservation apart).established ∧
    openGuard ({needed with equitableToAllowUseInThisExtent := .unknown}.mayDemandWithoutUseReservation apart) ∧
    ({returnItem with object.title := .jointSpouses}.returnBasis apart).established false := by decide

theorem common_allocation_court_competence_and_fee_have_separate_prerequisites :
    (allocation.applies apart).established ∧
    ({allocation with object.title := .sole spouses.first}.applies apart).established false ∧
    (court.competent apart).established ∧
    (compensation.maySet court apart).established ∧
    ({compensation with appropriatePaymentForThisUse := .no}.maySet court apart).established false ∧
    ({court with noAgreementInThisHouseholdDispute := .no}.competent apart).established false ∧
    ({compensation with docket := "anderes Verfahren"}.maySet court apart).established false := by decide

theorem use_allocation_leaves_title_unaffected_unless_an_independent_agreement_applies :
    (title.rules apart).any (fun row => row.sources.contains unchangedTitleSource && row.supported) ∧
    ({title with validDifferentAgreementOverTitle := .yes}.rules apart).any
      (fun row => row.sources.contains otherTitleAgreementSource && row.supported) ∧
    ({title with validDifferentAgreementOverTitle := .unknown}.rules apart).all (fun row => openGuard row.guard) := by decide

theorem child_welfare_and_separate_intent_are_relevant_without_bypassing_necessity :
    (child.relevant claim apart).established ∧
    (hardship.proven apart).established ∧
    ({hardship with matter.aSpouseLegallyWantsToLiveApart := .yes}.proven together).established ∧
    ({hardship with necessaryAfterBalancingRespondentsInterests := .no}.proven apart).established false ∧
    ({hardship with childWelfare := .noRelevantImpairment .yes}.proven apart).established false ∧
    openGuard ({hardship with childWelfare := .unknown}.proven apart) ∧
    ({child with childLivesInHousehold := .no}.relevant claim apart).established false := by decide

theorem special_regard_depends_on_the_named_home_the_property_right_and_the_holding :
    let eligible : List TitleKind := [.ownership,.hereditaryBuildingRight,.usufruct,.condominium,.permanentOccupancy,.proprietaryResidence]
    eligible.all (fun k => ({deed with kind := k}.specialRegardIsDue claim apart).established) ∧
    ({deed with holding := .withThirdParty "Sven Bertram"}.specialRegardIsDue claim apart).established ∧
    ({deed with holding := .withOtherSpouse}.specialRegardIsDue claim apart).established false ∧
    ({deed with parcel := "anderes Flurstück"}.specialRegardIsDue claim apart).established false := by decide

theorem violence_rule_separates_qualifying_act_no_risk_and_severe_exception :
    let harmlessLater := {violence with moreViolationsOrThreatsAnticipated := .no}
    let grave := {harmlessLater with severityMakesCohabitationUnreasonable := .yes}
    (violence.entitledToWhole apart).established ∧
    ({violence with kind := .threat .life .yes}.entitledToWhole apart).established ∧
    ({violence with kind := .injury .health .yes .no}.entitledToWhole apart).established false ∧
    ({violence with caseId.area := lowerFloor}.entitledToWhole apart).established false ∧
    (harmlessLater.removedClaim apart).established ∧ (harmlessLater.entitledToWhole apart).established false ∧
    (grave.severityRetainsClaim apart).established ∧ (grave.removedClaim apart).established false ∧
    (grave.entitledToWhole apart).established ∧
    openGuard ({harmlessLater with severityMakesCohabitationUnreasonable := .unknown}.entitledToWhole apart) := by decide

theorem interference_duty_and_equitable_payment_are_limited_to_the_valid_granted_use :
    (interference.duty use apart).established ∧ (charge.payable use apart).established ∧
    ({interference with affectedArea := .part "Zugangsbereich"}.duty use apart).established ∧
    ({interference with grant := "anderes Nutzungsrecht"}.duty use apart).established false ∧
    ({interference with aptToImpedeOrPreventExerciseOfUse := .no}.duty use apart).established false ∧
    ({charge with equitableForThisUse := .no}.payable use apart).established false ∧
    ({charge with claimant := spouses.first}.payable use apart).established false ∧
    (charge.payable {use with effective := .known 301} apart).established false := by decide

theorem departure_presumption_needs_expiry_after_separation_and_no_timely_serious_notice :
    (departure.presumed apart).established ∧
    (departure.presumed {apart with atTime := 270}).established false ∧
    ({departure with movedOut := .known 108}.presumed apart).established false ∧
    ({departure with intent := .known notice .yes}.presumed apart).established false ∧
    ({departure with intent := .known {notice with noticed := .known 270} .yes}.presumed apart).established false ∧
    ({departure with intent := .known {notice with noticed := .known 280} .yes}.presumed apart).established ∧
    openGuard ({departure with intent := .known {notice with noticed := .known 280} .unknown}.presumed apart) ∧
    openGuard ({departure with legalSixMonthEndFromDeparture := .unknown}.presumed apart) := by decide

theorem a_proven_foreign_recipient_differs_from_an_unassigned_or_unknown_recipient :
    let wrongRecipient := {notice with forSpouse := "Vermieter R5"}
    (departure.noticeCovers wrongRecipient 270).established false ∧
    ({departure with intent := .known wrongRecipient .yes}.presumed apart).established ∧
    openGuard ({departure with intent := .known wrongRecipient .unknown}.presumed apart) ∧
    openGuard ({departure with intent := .known {notice with forSpouse := ""} .yes}.presumed apart) ∧
    openGuard ({departure with intent := .known {wrongRecipient with departure := "anderer Auszug"} .yes}.presumed apart) := by decide

theorem creditor_presumption_uses_the_possessor_after_separation_and_the_exact_type_of_instrument :
    (creditor.debtorPresumption item together).established ∧
    (creditor.separationException item apart).established ∧
    (creditor.debtorPresumption item apart).established false ∧
    (creditor.debtorPresumption {item with possession := .singleSpouse spouses.first} apart).established ∧
    openGuard (creditor.debtorPresumption {item with possession := .bothSpouses .unknown} apart) ∧
    (creditor.debtorPresumption {item with kind := .bearerInstrument} together).established ∧
    (creditor.debtorPresumption {item with kind := .orderInstrument .yes} together).established ∧
    (creditor.debtorPresumption {item with kind := .orderInstrument .no} together).established false := by decide

theorem special_personal_use_presumption_displaces_only_the_incompatible_general_presumption :
    let forOther := {item with personalUse := .exclusively spouses.second .yes}
    let forDebtor := {item with personalUse := .exclusively spouses.first .yes}
    (forOther.betweenSpouses together spouses.second).established ∧
    (creditor.debtorBasis forOther together).established ∧
    (creditor.personalPresumption forOther together spouses.second).established ∧
    (creditor.debtorPresumption forOther together).established false ∧
    (creditor.personalPresumption forDebtor together spouses.first).established ∧
    (creditor.debtorPresumption forDebtor together).established ∧
    openGuard (creditor.debtorPresumption {item with personalUse := .unknown} together) := by decide

theorem creditor_findings_distinguish_the_claim_and_the_creditor_for_the_same_thing :
    let second := {creditor with id := "F39",creditor := "Alexander Eberl"}
    (creditor.debtorPresumption item together).established ∧ (second.debtorPresumption item together).established ∧
    (creditor.rules item together).all (fun row => row.subject == "Sache S37 · Forderung F14 · Gläubiger Michaela Beck") ∧
    (second.rules item together).all (fun row => row.subject == "Sache S37 · Forderung F39 · Gläubiger Alexander Eberl") := by decide

private def demo (id description : String) (rows : List (Branch String)) : PackageCase :=
  ⟨"SD-" ++ id,description,rows,some apart.asOf,[],[]⟩

def cases : List PackageCase := [
  demo "OWN-HOUSEHOLD-ITEM" "Der andere Ehegatte besitzt die Waschmaschine, die nachweislich dem Antragsteller allein gehört."
    (returnItem.rules apart),
  demo "OWN-ITEM-NEEDED-BY-OTHER" "Der nichtberechtigte Ehegatte benötigt denselben Gegenstand für seinen abgesonderten Haushalt. Die konkrete Überlassung entspricht der Billigkeit."
    ({returnItem with itemNeededInOtherSpousesSeparateHousehold := .yes}.rules apart),
  demo "USE-EXCEPTION-OPEN" "Der konkrete Gegenstand wird im getrennten Haushalt benötigt. Ob die Überlassung billig ist, bleibt offen."
    ({returnItem with itemNeededInOtherSpousesSeparateHousehold := .yes,equitableToAllowUseInThisExtent := .unknown}.rules apart),
  demo "COMMON-ITEM-EQUITABLE" "Beide Ehegatten sind Miteigentümer des konkret verteilten Haushaltsgegenstands."
    [allocation.rule apart],
  demo "COMMON-ITEM-COURT-AND-PAYMENT" "Bei der Verteilung des Trockners konnten sich die Ehegatten nicht einigen. Das zuständige Gericht prüft eine angemessene Nutzungsvergütung."
    [court.rule apart,compensation.rule court apart],
  demo "AGREEMENT-RENDERS-COURT-ROUTE-UNNECESSARY" "Für denselben Gegenstand und diesen Umfang ist eine Einigung festgestellt."
    [{court with noAgreementInThisHouseholdDispute := .no}.rule apart,
     compensation.rule {court with noAgreementInThisHouseholdDispute := .no} apart],
  demo "OWNERSHIP-UNAFFECTED" "Die Zuteilung des Gegenstands ist erfolgt. Eine abweichende Eigentumsvereinbarung fehlt nachweislich."
    (title.rules apart),
  demo "OTHER-OWNERSHIP-AGREEMENT" "Die Ehegatten haben für denselben Gegenstand wirksam eine abweichende Eigentumsvereinbarung getroffen."
    ({title with validDifferentAgreementOverTitle := .yes}.rules apart),
  demo "CHILD-WELFARE-AND-PART-OF-DWELLING" "Die Kindeswohlbeeinträchtigung ist im selben Haushalt festgestellt. Zur Vermeidung der unbilligen Härte ist eine Teilzuteilung erforderlich."
    [hardship.rule apart,child.rule claim apart],
  demo "NECESSITY-REFUTED-AFTER-BALANCING" "Trotz festgestellter Beeinträchtigung ist die beantragte Teilzuteilung unter Berücksichtigung des anderen Ehegatten nicht erforderlich."
    [{hardship with necessaryAfterBalancingRespondentsInterests := .no}.rule apart,child.rule claim apart],
  demo "TITLES-TO-THE-HOME" "Ein Ehegatte ist alleiniger Nießbraucher. Daneben wird derselbe Fall mit einem dinglichen Wohnrecht und einer mitberechtigten dritten Person geprüft."
    [deed.rule claim apart,{deed with kind := .proprietaryResidence,holding := .withThirdParty "Sven Bertram"}.rule claim apart],
  demo "TITLE-OF-ANOTHER-PROPERTY" "Der Nachweis über das Recht betrifft ein anderes Grundstück."
    [{deed with parcel := "anderes Flurstück"}.rule claim apart,
     {deed with parcel := "anderes Flurstück",kind := .permanentOccupancy}.rule claim apart],
  demo "INTENTIONAL-INJURY-AND-RISK" "Die vorsätzliche widerrechtliche Gesundheitsverletzung und das Risiko weiterer Verletzungen in der Ehe sind als Fallprämissen belegt."
    (violence.rules apart),
  demo "NO-RISK-WITHOUT-SEVERITY" "Weitere Verletzungen oder Drohungen sind ausgeschlossen. Die Tat erreicht keine Schwere, die ein weiteres Zusammenleben unzumutbar macht."
    ({violence with moreViolationsOrThreatsAnticipated := .no}.rules apart),
  demo "NO-RISK-BUT-UNREASONABLE-COHABITATION" "Weitere Verletzungen oder Drohungen sind ausgeschlossen. Die Tat ist so schwer, dass weiteres Zusammenleben unzumutbar ist."
    ({violence with moreViolationsOrThreatsAnticipated := .no,severityMakesCohabitationUnreasonable := .yes}.rules apart),
  demo "INTERFERENCE-AND-EQUITABLE-CHARGE" "Das Verhalten kann das rechtlich zugesprochene Teilnutzungsrecht beeinträchtigen. Zusätzlich ist eine angemessene Nutzungsvergütung begründet."
    [interference.rule use apart,charge.rule use apart],
  demo "INTERFERENCE-AND-CHARGE-REFUTED" "Der Befund über eine Beeinträchtigung betrifft ein fremdes Nutzungsrecht. Eine Vergütung ist für den beurteilten Umfang unbillig."
    [{interference with grant := "anderes Nutzungsrecht"}.rule use apart,{charge with equitableForThisUse := .no}.rule use apart],
  demo "DEPARTURE-PRESUMPTION" "Der Ehegatte ist nach der rechtlich festgestellten Trennung ausgezogen. Sechs Monate verstrichen ohne ernstliche Rückkehrbekundung."
    [departure.rule apart],
  demo "TIMELY-RETURN-NOTICE" "Der ausgezogene Ehegatte hat dem verbliebenen Ehegatten innerhalb der Frist ernstlich seine Rückkehrabsicht bekundet."
    [{departure with intent := .known notice .yes}.rule apart],
  demo "LATE-RETURN-NOTICE" "Die ernstliche Rückkehrabsicht wurde erst nach Ablauf der kalenderrechtlich bestimmten Frist bekundet."
    [{departure with intent := .known {notice with noticed := .known 280} .yes}.rule apart],
  demo "RETURN-NOTICE-HISTORY-OPEN" "Eine vorhandene Bekundung ist verspätet. Ob weitere Bekundungen rechtzeitig vorlagen, bleibt offen."
    [{departure with intent := .known {notice with noticed := .known 280} .unknown}.rule apart],
  demo "KNOWN-WRONG-RETURN-NOTICE-RECIPIENT" "Die einzige fristgerechte Bekundung wurde rechtlich ausschließlich gegenüber dem Vermieter erklärt. Der in der Ehewohnung verbliebene Ehegatte war kein Erklärungsempfänger."
    [{departure with intent := .known {notice with forSpouse := "Vermieter R5"} .yes}.rule apart],
  demo "CREDITOR-GENERAL-PRESUMPTION" "Die bezeichnete Sache wird von einem Ehegatten besessen. Der Gläubiger hat eine Forderung gegen den anderen Ehegatten, während die Ehegatten zusammenleben."
    (creditor.rules item together),
  demo "TWO-CREDITORS-SAME-THING" "Zwei Gläubiger haben getrennte Forderungen gegen denselben Ehegatten. Der Bericht ordnet jede Vermutung ihrer Forderung zu."
    (creditor.rules item together ++ {creditor with id := "F39",creditor := "Alexander Eberl"}.rules item together),
  demo "CREDITOR-APART-NONDEBTOR-POSSESSION" "Die Ehegatten leben getrennt. Besitzer der Sache ist der nicht schuldende Ehegatte."
    (creditor.rules item apart),
  demo "CREDITOR-QUALIFYING-INSTRUMENTS" "Inhaberpapier und mit Blankoindossament versehenes Orderpapier stehen der beweglichen Sache gleich."
    (creditor.rules {item with kind := .bearerInstrument} together ++ creditor.rules {item with kind := .orderInstrument .yes} together),
  demo "ORDER-INSTRUMENT-WITHOUT-BLANK-INDORSEMENT" "Das Orderpapier trägt ausdrücklich kein Blankoindossament."
    (creditor.rules {item with kind := .orderInstrument .no} together),
  let personally := {item with personalUse := .exclusively spouses.second .yes}
  demo "PERSONAL-USE-AND-CREDITOR" "Die Sache ist ausschließlich zum persönlichen Gebrauch des nicht schuldenden Ehegatten bestimmt. Der Fall unterscheidet die Eigentumsvermutungen zwischen Ehegatten und gegenüber dem Gläubiger."
    (personally.spousesRule together spouses.second :: creditor.rules personally together),
  demo "PERSONAL-USE-UNDETERMINED" "Die Akte klärt nicht, ob die Sache ausschließlich zum persönlichen Gebrauch eines Ehegatten bestimmt wurde."
    ({item with personalUse := .unknown}.spousesRule together spouses.second ::
       creditor.rules {item with personalUse := .unknown} together)]

def package : Package := ⟨"separated-dwelling-and-possessions","Wohnung, Haushaltsgegenstände und Eigentumsvermutung (§§ 1361a, 1361b und 1362 BGB)",cases⟩

end GermanLegalLean.BGB.SeparatedDwellingCases
