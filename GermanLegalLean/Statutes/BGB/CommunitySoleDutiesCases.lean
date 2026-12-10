import GermanLegalLean.Statutes.BGB.CommunitySpousesIndividualRights
import GermanLegalLean.Statutes.BGB.CommunitySoleDuties

namespace GermanLegalLean.BGB.CommunitySoleDutiesCases

open FamilySupport MarriageContracts MarriageContractCare MarriageContractEffects
open CommunityAssetHoldings CommunitySoleManagement CommunitySoleApproval
open CommunitySpousesIndividualRights CommunitySoleDuties
open AdultCareAppointment
open AdultCareDutiesAndWishes (Matter)
open KinshipAndParentage (Event)
open MarriageImpediments (Key)

private def spouses : Key := ⟨"Ehe GP14","Samira Winter","Kirill Brandt"⟩
private def couple : Couple := ⟨spouses,210,630,.yes,.yes,.no⟩
private def maritalAgreement : MarriageContracts.Contract :=
  ⟨spouses,"Ehevertrag R89",.known 210,630,.existing couple,.yes,.yes⟩
private def terms : Terms := ⟨maritalAgreement.id,"Gütergemeinschaft V38",.yes,[.chooseCommunity],.yes⟩
private def instrument : JointRecording := ⟨maritalAgreement.id,"Termin B17","Notariat H4","Urkunde M43",
  ⟨spouses.first,spouses.first,"Termin B17",.known 210,.yes⟩,
  ⟨spouses.second,spouses.second,"Termin B17",.known 210,.yes⟩,.yes⟩
private def participation (name : String) : SpouseParticipation :=
  ⟨name,name,.personally,⟨some 46,.no,.no,.no,.no,.no⟩,.noneApplicable .yes⟩
private def agreement : OperativeAgreement :=
  ⟨maritalAgreement,terms,.jointNotarial instrument,participation spouses.first,participation spouses.second,
    .noRestrictiveReferrals .yes,.known 220,.yes,.yes,.yes⟩
private def community : Community := ⟨agreement,400,.yes⟩
private def manager : SoleManagement :=
  ⟨community,.sole spouses.first "Verwaltungszuordnung A11" .yes,spouses.first,spouses.second⟩

private def matter (right : String) : PersonalMatter := ⟨right,spouses.second,.known 270,.yes⟩
private def decideFor (act : PersonalRight) : PersonalDecision := ⟨manager,spouses.second,act,.yes⟩
private def takeInheritance := decideFor (.succession .inheritance .acceptance (matter "Erbschaft M7"))
private def rejectLegacy := decideFor (.succession .legacy .renunciation (matter "Vermächtnis S18"))
private def futureInheritance :=
  decideFor (.succession .inheritance .acceptance {matter "Künftige Erbschaft" with accrual := .known 460})
private def legacyUncertain :=
  decideFor (.succession .legacy .renunciation {matter "Vermächtnis S18" with allocatedToThisHolder := .unknown})
private def waivePortion := decideFor (.waiveCompulsoryShare (matter "Pflichtteil N64"))
private def waiveGain := decideFor (.waiveAccruedGains (matter "Zugewinnausgleich F98"))
private def refuseOffer := decideFor (.refuseOffer (matter "Vertragsantrag H93"))
private def refuseGift := decideFor (.refuseGift (matter "Schenkung V27"))
private def inventory := decideFor (.recordInventory .inheritance (matter "Erbschaft M7"))
private def inventoryLegacy := decideFor (.recordInventory .legacy (matter "Vermächtnis S18"))

private def pending : PendingProceeding :=
  ⟨manager,spouses.second,"Rechtsstreit X86",.known 207,.yes,.unknown,.yes⟩

private def land : Classification := ⟨community,
  ⟨spouses,maritalAgreement.id,"Grundstück P27",spouses.first,"Grundstück des Gesamtguts",.initial .yes,.yes,.yes,.yes⟩,
  [],.yes⟩
private def conveyance : Transaction := ⟨manager,"Verfügung Z7","Grundstücksakte X12",land.asset.id,.disposition,.no,
  .land land .yes,.excludesGiftFromPool .yes,.yes⟩
private def withoutConsent : UnapprovedTransaction :=
  ⟨manager,conveyance.id,spouses.first,.known 400,450,.managerTransaction conveyance (.expresslyMissing .yes) .yes,.yes⟩
private def priorAssent : PriorAssent := ⟨spouses,conveyance.id,spouses.second,.known 390,.yes⟩
private def gain : PoolGain :=
  ⟨withoutConsent,"Rückgewährgläubiger H31","Juwel G49",.known 415,.yes,.yes,.returnAsset "Juwel G49" .yes⟩
private def gainByOther : PoolGain := {gain with
  transaction.actor := spouses.second
  transaction.id := "Rechtsgeschäft L6 des anderen Ehegatten"
  transaction.basis := .otherSpousesTransaction .yes .no .yes
  restitution := .compensateValue 11900 .yes}
private def gainWithConsent : PoolGain := {gain with
  transaction.basis := .managerTransaction conveyance (.given priorAssent) .yes}

private def demand : InformationDemand :=
  ⟨"Auskunftsverlangen A43",maritalAgreement.id,spouses.second,spouses.first,.known 355,
    .manager {manager with community.reviewedAt := 355},.yes,.yes⟩
private def duties : DutiesReview := ⟨manager,.request demand⟩

private def preceding : PoolValue := ⟨maritalAgreement.id,"Nettovermögen der Gütergemeinschaft",380,100000,.yes⟩
private def remaining : PoolValue := ⟨maritalAgreement.id,preceding.valuationSubject,435,70000,.yes⟩
private def loss : LossReview := ⟨manager,conveyance.id,preceding.valuationSubject,preceding,remaining,450,
  .entirePool .yes,.yes,.yes,.no,.causedByAct withoutConsent,.unknown⟩
private def culpable : LossReview :=
  {loss with action := "Unterlassene Sicherung U22",managerCulpableForLoss := .yes,legalTransaction := .notCausedByAnyTransaction .yes}
private def bothGrounds : LossReview := {loss with managerCulpableForLoss := .yes}
private def offsetLoss : LossReview := {loss with measure := .localized 5000 .yes}
private def coveredByConsideration : LossReview := {loss with measure := .localized 42000 .yes}
private def laterApproved : UnapprovedTransaction := {withoutConsent with
  basis := .managerTransaction conveyance (.expresslyMissing .yes) .no}
private def lossAfterApproval : LossReview := {loss with legalTransaction := .causedByAct laterApproved}
private def formerManagement : SoleManagement := {manager with
  community.reviewedAt := 355
  arrangement := .joint "Frühere gemeinsame Verwaltung" .yes}
private def earlierJointManagement : InformationDemand := {demand with addresseeAtReceipt := .manager formerManagement}

private def court := "Betreuungsgericht T7"
private def careContext : CaseRef := ⟨"Betreuungsverfahren L77",spouses.first,400⟩
private def managementArea : Area := .ordinary "Vermögensverwaltung dieser Gütergemeinschaft"
private def courtEvent (id receiving subject : String) (t : Tick) : CaseEvent :=
  ⟨careContext.docket,careContext.person,id,court,receiving,subject,Event.known t,.yes⟩
private def appointment (person : String) : AdultCareAppointment.CourtOrder := {
  context := careContext, court := court, reference := "Bestellungsbeschluss V95", holder := person,
  issued := courtEvent "Erlass W21" "Akte" "Bestellungsbeschluss V95" 314,
  appointsThisHolderInThisCase := .yes,
  notice := .ordinary (courtEvent "Bekanntgabe U1" person "Bestellungsbeschluss V95" 320) }
private def careOffice (person : String) : AdultCareAppointment.Scope.Facts := {
  order := appointment person,
  assignments := [⟨managementArea,.yes,.no⟩],
  completeAssignmentList := .yes,
  effectBasis := .ordinary ⟨{careContext with asOf := 314},court,"Bestellungsbeschluss V95","Erlass W21",some 46,.yes⟩,
  stillOperativeInThisCase := .yes }
private def carer (holder : String) : CarerRepresentation :=
  ⟨manager,⟨careOffice holder,managementArea,"Führung des Gesamtgutsverfahrens D7","",.yes⟩,maritalAgreement.id,.yes⟩
private def spouseCarer := carer spouses.second
private def outsideCarer := carer "Jana Cohn"

private def row (findings : List (Branch String)) (id : String) : Bool :=
  findings.any (fun finding => finding.id == id && finding.supported)
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 31500
set_option maxHeartbeats 50000000

theorem personal_inheritance_and_legacy_decisions_belong_to_non_managing_beneficiary :
    takeInheritance.independent.established ∧ rejectLegacy.independent.established ∧
    row takeInheritance.rules "keine-verwalterzustimmung-zur-erbrechtlichen-entscheidung" ∧
    ({takeInheritance with principal := spouses.first}.independent).established false ∧
    futureInheritance.independent.established false ∧ openGuard legacyUncertain.independent := by decide

theorem waivers_and_rejections_follow_own_role_and_an_inventory_requires_inheritance :
    waivePortion.independent.established ∧ waiveGain.independent.established ∧
    refuseOffer.independent.established ∧ refuseGift.independent.established ∧
    inventory.independent.established ∧ inventoryLegacy.independent.established false ∧
    ({refuseGift with action := .refuseGift {matter "Fremde Schenkung" with holder := "Dritte Person"}}.independent).established false := by decide

theorem pending_litigation_uses_the_effective_start_of_this_community :
    pending.independent.established ∧
    ({pending with pendingBegan := .known 221}.independent).established false ∧
    ({pending with stillSamePendingProceeding := .no}.independent).established false ∧
    openGuard ({pending with pendingBegan := .known 220}.independent) ∧
    ({pending with pendingBegan := .known 220,pendingWhenCommunityBeganIfSameTick := .yes}.independent).established := by decide

theorem restitution_uses_pool_enrichment_attributable_to_an_unapproved_act :
    gain.basis.established ∧ gain.restoration.established ∧ gainByOther.restoration.established ∧
    gainWithConsent.basis.established false ∧
    ({gain with receivedForSamePool := .no}.basis).established false ∧
    ({gain with restitution := .noRestitution .yes}.restoration).established false ∧
    openGuard ({gain with restitution := .unknown}.restoration) ∧
    openGuard ({gain with transaction.basis := .managerTransaction conveyance .unknown .yes}.basis) := by decide

theorem proper_management_and_notice_duties_hold_independently_of_an_information_request :
    duties.mustAnswer.established ∧
    ({duties with informationRequest := .noRequest .yes}.mustAnswer).established false ∧
    openGuard ({duties with informationRequest := .unknown}.mustAnswer) ∧
    row ({duties with informationRequest := .unknown}.rules) "gesamtgut-ist-ordnungsgemaess-zu-verwalten" ∧
    row ({duties with informationRequest := .noRequest .yes}.rules) "verwalter-hat-anderen-ehegatten-zu-unterrichten" ∧
    ({duties with informationRequest := .request {demand with received := .known 215}}.mustAnswer).established false ∧
    ({duties with informationRequest := .request earlierJointManagement}.mustAnswer).established false ∧
    openGuard ({duties with informationRequest := .request {earlierJointManagement with addresseeAtReceipt := .priorArrangement .unknown}}.mustAnswer) ∧
    ({duties with informationRequest := .request {earlierJointManagement with addresseeAtReceipt := .priorArrangement .yes}}.mustAnswer).established := by decide

theorem fault_and_unauthorized_act_are_independent_grounds_for_the_same_calculated_loss :
    loss.decrease = 30000 ∧ loss.culpable.established false ∧ loss.unauthorized.established ∧
    culpable.culpable.established ∧ culpable.unauthorized.established false ∧
    bothGrounds.culpable.established ∧ bothGrounds.unauthorized.established ∧ bothGrounds.rule.supported ∧
    ({loss with after.netCents := 120000}.unauthorized).established false ∧
    ({loss with after.netCents := -5000}.decrease) = 105000 ∧
    ({loss with after.valuationSubject := "Nicht vergleichbarer Gegenstand"}.unauthorized).established false ∧
    openGuard ({loss with valuationsComparable := .unknown}.unauthorized) ∧
    openGuard ({loss with measure := .isolatedGrossValuation}.unauthorized) ∧
    offsetLoss.decrease = 25000 ∧ offsetLoss.unauthorized.established ∧
    coveredByConsideration.decrease = 0 ∧ coveredByConsideration.unauthorized.established false := by decide

theorem equal_or_higher_net_value_means_no_calculated_loss (r : LossReview)
    (h : r.before.netCents ≤ r.after.netCents) : r.decrease = 0 := by
  apply Int.toNat_of_nonpos
  omega

theorem approval_after_the_act_and_its_effect_on_compensation_are_separate :
    (laterApproved.atUndertaking unauthorizedLossSource).established ∧
    (laterApproved.qualified enrichmentSource).established false ∧ openGuard lossAfterApproval.unauthorized ∧
    ({lossAfterApproval with anyLaterApprovalLeavesSpecialRedressIntact := .yes}.unauthorized).established ∧
    ({lossAfterApproval with anyLaterApprovalLeavesSpecialRedressIntact := .no}.unauthorized).established false := by decide

theorem carer_duty_follows_an_effective_and_assigned_scope_even_for_the_other_spouse :
    spouseCarer.applies.established ∧ outsideCarer.applies.established ∧
    row spouseCarer.rules "vertretungspflicht-gilt-auch-fuer-den-anderen-ehegatten-als-betreuer" ∧
    !(row outsideCarer.rules "vertretungspflicht-gilt-auch-fuer-den-anderen-ehegatten-als-betreuer") ∧
    ({spouseCarer with matter.area := .ordinary "Andere Vermögensangelegenheit"}.applies).established false ∧
    openGuard ({spouseCarer with matter.office.stillOperativeInThisCase := .unknown}.applies) := by decide

private def demo (id description : String) (rules : List (Branch String)) : PackageCase :=
  ⟨"GI-" ++ id,description,rules,some maritalAgreement.asOf,[],[]⟩

def cases : List PackageCase := [
  demo "ERBSCHAFT-ANNAHME-DURCH-NICHTVERWALTENDEN-EHEGATTEN" "Dem nicht verwaltenden Ehegatten ist die Erbschaft angefallen. Das Modell prüft seine Befugnis zur Annahme."
    takeInheritance.rules,
  demo "VERMAECHTNIS-AUSSCHLAGUNG-DURCH-NICHTVERWALTENDEN-EHEGATTEN" "Der nicht verwaltende Ehegatte will das ihm angefallene Vermächtnis ausschlagen."
    rejectLegacy.rules,
  demo "VERWALTER-WILL-ERBSCHAFT-SEINES-EHEGATTEN-ANNEHMEN" "Der Verwalter will aus eigener Rechtsstellung die dem anderen Ehegatten angefallene Erbschaft annehmen."
    ({takeInheritance with principal := spouses.first}.rules),
  demo "VERZICHT-AUF-PFLICHTTEIL" "Der nicht verwaltende Ehegatte prüft den Verzicht auf den konkret bezeichneten Pflichtteil."
    waivePortion.rules,
  demo "VERZICHT-AUF-ZUGEWINNAUSGLEICH" "Der nicht verwaltende Ehegatte prüft den Verzicht auf den erfassten Zugewinnausgleich."
    waiveGain.rules,
  demo "VERTRAGSANTRAG-ABLEHNEN" "Der nicht verwaltende Ehegatte will einen an ihn gerichteten Vertragsvorschlag ablehnen."
    refuseOffer.rules,
  demo "SCHENKUNG-ABLEHNEN" "Der nicht verwaltende Ehegatte will die ihm angebotene Schenkung ablehnen."
    refuseGift.rules,
  demo "INVENTAR-DER-ANGEFALLENEN-ERBSCHAFT" "Der nicht verwaltende Ehegatte will ohne Zustimmung für seine angefallene Erbschaft ein Inventar errichten."
    inventory.rules,
  demo "INVENTAR-ZU-BLOSSEM-VERMAECHTNIS" "Dem Ehegatten ist ein Vermächtnis angefallen. Er beruft sich auf die Vorschrift zur Inventarerrichtung für eine Erbschaft."
    inventoryLegacy.rules,
  demo "BEREITS-ANHAENGIGER-RECHTSSTREIT" "Der bezeichnete Rechtsstreit war schon bei Beginn der Gütergemeinschaft anhängig und besteht fort."
    [pending.rule],
  demo "ERST-SPAETER-ANHAENGIGER-RECHTSSTREIT" "Der Rechtsstreit wurde erst nach Eintritt in die Gütergemeinschaft anhängig."
    [{pending with pendingBegan := .known 221}.rule],
  demo "ANHAENGIGKEIT-AN-DERSELBEN-ZEITMARKE-OFFEN" "Anhängigkeit und Beginn der Gütergemeinschaft haben dieselbe Zeitmarke. Ihre Reihenfolge ist offen."
    [{pending with pendingBegan := .known 220}.rule],
  demo "BEREICHERUNG-NACH-UNGENEHMIGTER-VERFUEGUNG" "Das zustimmungsbedürftige Grundstücksgeschäft hat dem Gesamtgut einen Gegenstand eingebracht. Die Herausgabepflicht nach Bereicherungsrecht ist gesondert festgestellt."
    gain.rules,
  demo "GELDWERTERSATZ-NACH-GESCHAEFT-DES-ANDEREN-EHEGATTEN" "Das beurteilte Geschäft des anderen Ehegatten hat das Gesamtgut ohne die erforderliche Zustimmung des Verwalters bereichert. Der Wertersatz ist beziffert."
    gainByOther.rules,
  demo "BEREICHERUNG-BEI-ERTEILTER-EINWILLIGUNG" "Dem Grundstücksgeschäft war eine wirksame Einwilligung vorausgegangen."
    gainWithConsent.rules,
  demo "BEREICHERUNGSRECHTLICHER-UMFANG-OFFEN" "Die Bereicherung durch das Geschäft ohne Zustimmung ist belegt. Umfang und Rechtsgrund der Herausgabe werden noch geprüft."
    ({gain with restitution := .unknown}.rules),
  demo "AUSKUNFT-NACH-KONKRETEM-VERLANGEN" "Der andere Ehegatte verlangt wirksam Auskunft über den Stand der Gesamtgutsverwaltung."
    duties.rules,
  demo "VERWALTUNGSPFLICHTEN-OHNE-AUSKUNFTSVERLANGEN" "Die Verwaltungs- und Unterrichtungspflichten werden bei ausdrücklich fehlendem Auskunftsverlangen geprüft."
    ({duties with informationRequest := .noRequest .yes}.rules),
  demo "VERWALTUNGSPFLICHTEN-BEI-OFFENEM-VERLANGEN" "Die Verwaltung ist zugeordnet. Ob der andere Ehegatte ein maßgebliches Auskunftsverlangen gestellt hat, bleibt offen."
    ({duties with informationRequest := .unknown}.rules),
  demo "AUSKUNFTSVERLANGEN-BEI-FRUEHERER-GEMEINSAMER-VERWALTUNG" "Das Verlangen ging während der damaligen gemeinsamen Verwaltung zu. Seine Fortwirkung nach dem Wechsel zur Alleinverwaltung ist offen."
    ({duties with informationRequest := .request {earlierJointManagement with addresseeAtReceipt := .priorArrangement .unknown}}.rules),
  demo "SCHULDHAFT-VERURSACHTER-VERLUST" "Der Verwalter hat eine Sicherung schuldhaft unterlassen. Die vergleichbaren Bewertungen ergeben 300 Euro Verlust."
    [culpable.rule],
  demo "VERLUST-DURCH-GESCHAEFT-OHNE-ZUSTIMMUNG" "Der Verlust von 300 Euro geht auf die zustimmungsbedürftige Verfügung ohne wirksame Zustimmung zurück. Ein Verschulden ist für diesen Fall ausdrücklich ausgeschlossen."
    [loss.rule],
  demo "BEIDE-ERSATZGRUENDE-FUER-DENSELBEN-VERLUST" "Verschulden und zustimmungswidriges Geschäft führen zu demselben einmal erfassten Verlust von 300 Euro."
    [bothGrounds.rule],
  demo "VERLUSTBEWERTUNG-NOCH-OFFEN" "Der Vorgang ist zugeordnet. Die Vergleichbarkeit der beiden Bewertungen ist noch nicht beurteilt."
    [{loss with valuationsComparable := .unknown}.rule],
  demo "EINZELSACHWERT-OHNE-BELEG-ZU-GEGENWERTEN" "Ein betroffener Teilbestand hat an Wert verloren. Eine Gesamtgutbilanz und die Prüfung zugeflossener Gegenwerte fehlen."
    [{loss with measure := .isolatedGrossValuation}.rule],
  demo "GEGENWERTE-MINDERN-VERLUST" "Der Teilbestand ist um 300 Euro gesunken. Hinzu kommen 50 Euro separat zugeflossener Gegenwerte."
    [offsetLoss.rule],
  demo "GEGENWERTE-DECKEN-RUECKGANG-DES-TEILBESTANDS" "Der Teilbestand ist um 300 Euro gesunken. Weitere 420 Euro sind dem Gesamtgut zugeflossen."
    [coveredByConsideration.rule],
  demo "SPAETERE-GENEHMIGUNG-WIRKUNG-AUF-ERSATZ-OFFEN" "Die spätere Genehmigung des ursprünglich nicht genehmigten Geschäfts steht fest. Ihre Wirkung auf die mögliche Pflicht zum Innenersatz bleibt offen."
    [lossAfterApproval.rule],
  demo "SPAETERE-GENEHMIGUNG-BESTAETIGTER-INNENERSATZ" "Das ohne Einwilligung vorgenommene Geschäft wurde später genehmigt. Der Fortbestand der konkreten Pflicht zum Innenersatz ist für das Beispiel eigenständig bejaht."
    [{lossAfterApproval with anyLaterApprovalLeavesSpecialRedressIntact := .yes}.rule],
  demo "BETREUUNG-DURCH-DEN-ANDEREN-EHEGATTEN" "Der andere Ehegatte ist wirksam mit dem ausdrücklich erfassten Aufgabenbereich der Gesamtgutsverwaltung zum Betreuer bestellt."
    spouseCarer.rules,
  demo "BETREUUNG-DURCH-DRITTE-PERSON" "Eine dritte Person ist wirksam als Betreuerin mit dem zugeordneten Aufgabenbereich bestellt."
    outsideCarer.rules,
  demo "BETREUER-OHNE-MASSGEBLICHEN-AUFGABENKREIS" "Die Bestellung umfasst den geprüften Aufgabenbereich der Gesamtgutsverwaltung nicht."
    ({spouseCarer with matter.area := .ordinary "Andere Vermögensangelegenheit"}.rules)]

def package : Package :=
  ⟨"community-sole-duties","Eigene Rechte der Ehegatten und Pflichten aus der Alleinverwaltung (§§ 1432–1436 BGB)",cases⟩

end GermanLegalLean.BGB.CommunitySoleDutiesCases
