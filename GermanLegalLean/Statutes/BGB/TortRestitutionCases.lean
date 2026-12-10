import GermanLegalLean.Statutes.BGB.TortRestitutionAfterLimitation
import GermanLegalLean.Statutes.BGB.TortPropertyDamageCases
import GermanLegalLean.Statutes.BGB.EnrichmentScope

namespace GermanLegalLean.BGB.TortRestitutionCases

open TortRestitutionAfterLimitation
open TortFoundationsCases (key harm event asOf)
open TortPropertyDamageCases (personalGround capacity liability)
open TortMultipleDebtors (LiabilityPosition Loss)
open TortOrganizationalLiability (DutyKey AssignedTask AssignmentCare DueCareDefence)
open EnrichmentClaims (Benefit)
open EnrichmentScope (RestitutionItem BalanceAtReview Valuation)

private def cashGain : Benefit :=
  ⟨⟨key.incident,"Erlös aus Verwertung J4",key.injured,key.responsible⟩,
    .money "EUR" (.found 4200),event "Erlös geht zu" 111,.yes,.yes⟩
private def gain : TortGain := ⟨.ordinary personalGround capacity,cashGain,.yes,.yes⟩
private def damageExpiry : DamageClaimLimitation := ⟨liability.loss,harm.conduct.name,key.responsible,asOf,.yes⟩
private def tenth : RestitutionDeadline :=
  ⟨cashGain.key,.accrual (event "Entstehung dieses Herausgabeanspruchs" 111) .yes,.found 151,.yes⟩
private def thirtieth : RestitutionDeadline :=
  ⟨cashGain.key,.wrong,.found 198,.yes⟩
private def surviving : SurvivingRestitution := ⟨gain,damageExpiry,tenth,thirtieth⟩
private def missingBoundary : SurvivingRestitution := {surviving with
  ordinaryPeriod.legallyDeterminedForThisTrigger := .no
  absolutePeriod.legallyDeterminedForThisTrigger := .no}
private def tenExpired : SurvivingRestitution := {surviving with ordinaryPeriod.firstBarredAt := .found 140}
private def thirtyExpired : SurvivingRestitution := {surviving with absolutePeriod.firstBarredAt := .found 140}
private def endOfAbsoluteUnknown := {tenExpired with absolutePeriod.firstBarredAt := .unknown}

private def enrichmentItem : RestitutionItem := .original (.survivingTortRestitution surviving)
private def remaining : BalanceAtReview := ⟨cashGain.key,asOf,.yes,.yes,.amount "EUR" 1900⟩
private def fullValue : Valuation := ⟨cashGain.key,"EUR",event "Wertnachweis Erlös" 129,111,.found 4200,.yes⟩
private def isOpen (condition : Guard) : Bool := !condition.established && !condition.established false

private def demandBenefit : Benefit :=
  ⟨⟨key.incident,"Forderung J4",key.injured,key.responsible⟩,.legalPosition,event "Erlangung der Forderung J4" 112,.yes,.yes⟩
private def demand : AcquiredDemand :=
  ⟨⟨.ordinary personalGround capacity,demandBenefit,.yes,.yes⟩,demandBenefit.key.subject,
    key.responsible,key.injured,.yes,.yes,.actedPersonally⟩
private def annulledTime : RemovalLimitation := ⟨demand.demand,demand.debtor,demand.creditor,asOf,.yes⟩
private def taskKey : DutyKey := ⟨key,"Dana","Übertragene Verrichtung J4",100⟩
private def task : AssignedTask := ⟨taskKey,"Arbeiten für Dana",event "Bestellung durch Dana" 94,.yes,.yes,.yes⟩
private def unexcused : AssignmentCare := ⟨taskKey,.no,⟨.no,.unknown⟩,⟨.no,.unknown⟩⟩
private def businessPrincipal : LiabilityPosition := .assignedTask task unexcused ⟨taskKey,.no⟩ harm asOf
private def differentCreditor : AcquiredDemand := {demand with
  creditor := taskKey.obliged
  gain.ground := .independentlyAssessed businessPrincipal harm.conduct .yes
  gain.gained.key.recipient := taskKey.obliged}

theorem the_actual_gain_survives_one_limit_and_remains_subject_to_both_independent_expiry_periods :
    (surviving.current asOf).established ∧
    (tenExpired.current asOf).established false ∧
    (thirtyExpired.current asOf).established false ∧
    (endOfAbsoluteUnknown.current asOf).established false ∧
    isOpen (missingBoundary.current asOf) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem only_the_reviewed_remaining_enrichment_is_recovered_for_this_original_gain :
    (enrichmentItem.established asOf).established ∧
    remaining.cappedValue enrichmentItem fullValue asOf = .found 1900 ∧
    ({remaining with remains := .exhausted}.cappedValue enrichmentItem fullValue asOf = .found 0) ∧
    ({remaining with item.subject := "Anderer Zufluss"}.cappedValue enrichmentItem fullValue asOf = .unknown) := by
  refine ⟨?_, rfl, rfl, rfl⟩
  decide

theorem the_obligor_may_refuse_the_tortiously_acquired_demand_including_after_its_removal_is_time_barred :
    (demand.mayWithhold asOf).established ∧
    (demand.mayWithholdDespiteLimitation annulledTime asOf).established ∧
    isOpen (demand.mayWithholdDespiteLimitation {annulledTime with demand := "Andere Forderung"} asOf) ∧
    businessPrincipal.responsibility.established ∧
    (differentCreditor.mayWithhold asOf).established false := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

private def row (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"tort-limitation-" ++ id,description,findings,some asOf,[],[]⟩

private def restitution (record : SurvivingRestitution) (extent : BalanceAtReview := remaining) : List (Branch String) :=
  let item : RestitutionItem := .original (.survivingTortRestitution record)
  let effect := match extent.cappedValue item fullValue asOf with
    | .found n => s!"Nach deliktischem Ausgangsanspruch und entsprechender Bereicherungsprüfung verbleiben {n} Cent."
    | _ => "Der Herausgabeanspruch aus der unerlaubten Handlung wurde anhand seiner eigenen Verjährungsgrenzen geprüft."
  [
    ⟨"surviving-restitution",[restitutionSource],record.gain.gained.key.subject,effect,
      record.current asOf,some record.gain.gained.received.atTime⟩,
    ⟨"ten-year-limitation",[tenYearsSource],record.gain.gained.key.subject,
      "Die gesetzliche Zehnjahresfrist ab Entstehung dieses Herausgabeanspruchs ist verstrichen.",
      record.ordinaryPeriod.expired record.gain asOf true,none⟩,
    ⟨"absolute-limit",[thirtyYearsSource],record.gain.gained.key.subject,
      "Die unabhängige Dreißigjahresgrenze ist erreicht.",
      record.absolutePeriod.expired record.gain asOf false,none⟩
  ]

private def defence (claim : AcquiredDemand) (expiry : RemovalLimitation) : List (Branch String) := [
  ⟨"performance-may-be-refused",[defenceSource],claim.demand,
    "Der Verletzte kann die Erfüllung dieser durch das Delikt erlangten Forderung verweigern.",
    claim.mayWithhold asOf,some claim.gain.gained.received.atTime⟩,
  ⟨"withholding-despite-expiry",[defenceSource],claim.demand,
    "Die Verjährung des konkret zugeordneten Aufhebungsanspruchs lässt die Verweigerungsbefugnis bestehen.",
    claim.mayWithholdDespiteLimitation expiry asOf,none⟩]

def package : Package := ⟨"tort-restitution-after-limitation","Herausgabe und Erfüllungsverweigerung nach §§ 852–853 BGB",[
  row "remaining-enrichment" "Der ursprüngliche Schadensersatzanspruch ist verjährt. Der erlangte Erlös betrug 42 Euro. 19 Euro sind als Restbereicherung festgestellt."
    (restitution surviving),
  row "no-more-enrichment" "Der Erwerbsgrund und die Fristen sind unverändert. Die fortbestehende Bereicherung ist nachweislich erschöpft."
    (restitution surviving {remaining with remains := .exhausted}),
  row "ten-year-limit" "Die rechtlich bestimmte Zehnjahresfrist endete. Die Dreißigjahresgrenze liegt weiter in der Zukunft."
    (restitution tenExpired),
  row "thirty-year-limit" "Die rechtlich bestimmte Dreißigjahresgrenze ist bereits eingetreten."
    (restitution thirtyExpired),
  row "invalid-deadline-evidence" "Die vorgelegten Angaben zur Berechnung beider Fristen sind für diesen Anspruch ausdrücklich widerlegt."
    (restitution missingBoundary),
  row "defence-after-limitation" "Die Forderungsinhaberin hat ihre Forderung durch die selbst begangene unerlaubte Handlung erlangt. Der Aufhebungsanspruch ist verjährt."
    (defence demand annulledTime),
  row "formation-of-other-defence" "Die vorgelegte Verjährungsakte betrifft eine andere Forderung. Der konkrete deliktische Erwerb steht fest."
    (defence demand {annulledTime with demand := "Andere Forderung"}),
  row "principal-not-perpetrator" "Die aktuelle Forderungsinhaberin haftet für einen Verrichtungsgehilfen. Eine eigene Täterschaft ist ausgeschlossen."
    (defence differentCreditor {annulledTime with defendant := differentCreditor.creditor})
]⟩

end GermanLegalLean.BGB.TortRestitutionCases
