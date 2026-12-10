import GermanLegalLean.Statutes.BGB.AccruedGainsAssetOrder

namespace GermanLegalLean.BGB.AccruedGainsReliefCases

open FamilySupport MaritalPropertyAdministration AccruedGainsValuation AccruedGainsAccounting
open AccruedGainsClaim AccruedGainsJudicialRelief AccruedGainsAssetOrder
open MarriageImpediments (Key)
open Std.Internal (mkRat)

private def key : Key := ⟨"Ehe T06","Hannah Lorenz","Jörg Maas"⟩
private def marriage : Couple := ⟨key,130,560,.yes,.yes,.no⟩
private def regime : Regime := ⟨marriage,100,130,.noEffectiveDifferentAgreement .yes⟩
private def ending : EndOfRegime := ⟨key,"Ende T11",.known 420,.yes⟩
private def schedule (person : String) : Schedule :=
  ⟨⟨key,person,"Vergleichseuro"⟩,regime,ending,100,.yes,.termination .yes⟩

private def position (s : Schedule) (id : String) (t value : Nat) : Position :=
  ⟨s.scope,id,.asset (.ordinary ⟨t,s.scope.comparisonUnit,some value,.yes⟩),.yes⟩
private def gain (s : Schedule) (first last : Nat) : GainFile :=
  let t := s.closingAt.getD 420
  ⟨s,⟨s.scope,"Anfang",[position s "Konto A" 100 first],.yes⟩,[],.yes,
    ⟨s.scope,"Ende",[position s "Konto E" t last],.yes⟩,[],.yes,none⟩

private def claim : ClaimBase := .basic ⟨"Forderung F27",
  gain (schedule key.first) 1000 3000,gain (schedule key.second) 1000 1300,
  .terminationWhileBothLiving ⟨ending,.yes⟩,.clearCasesOnly⟩
private def part : Portion := ⟨claim.review.id,"Teil der Forderung von 250",mkRat 250 1,.yes⟩
private def fairness : GrossInequity := ⟨part,key.first,.unknown,.yes,.yes⟩
private def filed : Motion := ⟨part,"Stundungsantrag S12",key.first,"Verfahren V43",.known 450,.yes⟩
private def litigation : Litigation := .pending claim.review.id part.label "Verfahren V43" (.known 438) .yes
private def child : ChildReview := ⟨"Sophie Maas",.yes,.housing .yes⟩
private def timing : StayReview := ⟨filed,litigation,.yes,.yes,.no,[child],.yes⟩
private def court : StayOrder := ⟨part,"Stundungsbeschluss G81",.known 470,"Familiengericht Berg",.yes,.yes⟩
private def security : SecurityMotion := ⟨⟨part,"Sicherungsantrag D7",key.second,"Verfahren V43",.known 475,.yes⟩,court.id,.yes⟩
private def amendment : ChangedCircumstances :=
  ⟨court.id,.known 490,⟨part,"Änderungsantrag M19",key.first,"Verfahren V43",.known 525,.yes⟩,.known 501,.yes,.yes⟩

private def piano : TransferAsset := ⟨"Klavier K42",key.first,.yes⟩
private def van : TransferAsset := ⟨"Transporter M36",key.first,.yes⟩
private def transfer : TransferMotion := ⟨⟨part,"Übertragungsantrag A5",key.second,"Verfahren V43",.known 450,.yes⟩,
  [piano],.yes,litigation,.yes,.yes⟩
private def order : TransferOrder :=
  ⟨transfer.motion.id,"Beschluss K51",.known 470,[piano.id],some (mkRat 200 1),.yes,.unknown,.unknown,.yes⟩

private def divorceProof : DivorceCutoff := ⟨key,"Scheidungsantrag V3",ending.docket,.known 390,.known 420,.yes⟩
private def divorceSchedule (person : String) : Schedule :=
  {schedule person with cutoff := .divorceProceeding 390 .yes}
private def unclassified (person : String) : Schedule :=
  {schedule person with cutoff := .unknown}
private def divorceReview : Option ClaimReview := do
  let payer ← divorceProof.effectiveSchedule (unclassified key.first)
  let other ← divorceProof.effectiveSchedule (unclassified key.second)
  return {claim.review with debtor := gain payer 1000 3100,creditor := gain other 1000 1300}

private def rejectedStay : PriorDecision :=
  ⟨part,court.id,court.decided,court.court,.deferment false,.yes⟩
private def lateLitigation : Litigation :=
  .pending claim.review.id part.label "Verfahren V43" (.known 455) .no
private def inconsistentLitigation : Litigation :=
  .pending claim.review.id part.label "Verfahren V43" (.known 455) .yes

private def supported (rows : List (Branch String)) (id : String) : Bool :=
  rows.any (fun row => row.id == id && row.supported)
private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def openRow (rows : List (Branch String)) (id : String) : Bool :=
  rows.any (fun row => row.id == id && openGuard row.guard)

set_option maxRecDepth 26000
set_option maxHeartbeats 33000000

theorem neglect_indicates_possible_gross_inequity_without_a_conclusive_refusal :
    (fairness.indication claim).established ∧ openGuard (fairness.refusal claim) ∧
    ({fairness with grosslyUnfairInThisExtent := .yes}.refusal claim).established ∧
    ({fairness with neglectWasCulpable := .no}.indication claim).established false ∧
    ({fairness with debtor := key.second}.indication claim).established false ∧
    ({fairness with debtor := key.second}.refusal claim).established false := by decide

theorem housing_or_other_lasting_harm_to_joint_children_can_support_stay_without_assuming_a_disputed_amount :
    (timing.childGround claim).established ∧
    (timing.available claim).established ∧
    ({timing with children := [{child with harm := .otherLivingConditions "Kitaweg" .yes}]}.available claim).established ∧
    ({timing with children := [{child with jointChildOfBothSpouses := .no}]}.available claim).established false ∧
    ({timing with undisputedByDebtorToThisExtent := .no}.available claim).established false ∧
    ({timing with creditorInterestsConsidered := .unknown}.available claim).established ∧
    openGuard ({timing with
      creditorInterestsConsidered := .unknown
      children := []
      paymentOtherwiseUntimely := .yes}.available claim) ∧
    ({timing with children := [],paymentOtherwiseUntimely := .yes}.available claim).established ∧
    openGuard ({timing with children := [],affectedChildrenReviewed := .unknown}.available claim) := by decide

theorem during_litigation_the_equivalent_procedure_requirement_is_bound_to_the_same_portion :
    (litigation.procedureFits filed litigationSource).established ∧
    (litigation.procedureFits {filed with procedure := "Andere Akte"} litigationSource).established false ∧
    openGuard (Litigation.procedureFits
      (.pending claim.review.id "Anderer Anspruchsteil" "Verfahren V43" (.known 438) .yes) filed litigationSource) ∧
    openGuard (Litigation.procedureFits (.pending claim.review.id part.label "Verfahren V43" (.known 438) .unknown)
      {filed with procedure := "Andere Akte"} litigationSource) ∧
    (transfer.authorized claim).established ∧
    ({transfer with motion.procedure := "Andere Akte"}.authorized claim).established false := by decide

theorem contested_or_inconsistent_chronology_does_not_release_the_procedural_requirement :
    let otherCourt := {filed with procedure := "Anderes Verfahren"}
    (lateLitigation.procedureFits otherCourt litigationSource).established ∧
    (inconsistentLitigation.procedureFits otherCourt litigationSource).gaps.any (·.evidence == .disputed) ∧
    (Litigation.procedureFits
      (.pending claim.review.id part.label "Verfahren V43" ⟨.disputed,some 455⟩ .no)
      otherCourt litigationSource).gaps.any (·.evidence == .disputed) ∧
    openGuard ({timing with litigation := inconsistentLitigation}.available claim) ∧
    openGuard ({transfer with litigation := inconsistentLitigation}.authorized claim) := by decide

theorem interest_and_security_depend_on_an_effective_stay_and_a_separate_security_motion :
    supported (court.rules claim) "gestundete-forderung-zu-verzinsen" ∧
    supported (court.rules claim) "familiengericht-bestimmt-zins-und-faelligkeit" ∧
    supported (security.rules court claim) "familiengericht-kann-sicherheit-fuer-stundung-anordnen" ∧
    supported (security.rules court claim) "familiengericht-bestimmt-art-und-umfang-der-sicherheit" ∧
    !(supported ({court with legallyEffectiveDefermentOfThisPortion := .no}.rules claim) "gestundete-forderung-zu-verzinsen") ∧
    ({security with stayOrder := "Andere Entscheidung"}.available court claim).established false := by decide

theorem changing_a_final_decision_requires_an_identified_binding_prior_order_and_later_material_change :
    (amendment.available court claim).established ∧
    ({amendment with change := .known 465}.available court claim).established false ∧
    ({amendment with materiallyDifferentFollowingDecision := .no}.available court claim).established false ∧
    (amendment.available {court with legallyEffectiveDefermentOfThisPortion := .no} claim).established false ∧
    openGuard ({amendment with priorFinal := ⟨.unknown,none⟩}.available court claim) := by decide

theorem changes_may_concern_rejected_deferment_interest_or_security :
    (amendment.availableDecision rejectedStay claim).established ∧
    (amendment.availableDecision {rejectedStay with kind := .interest} claim).established ∧
    (amendment.availableDecision {rejectedStay with kind := .security} claim).established ∧
    ({amendment with originatingOrder := "Fremde Entscheidung"}.availableDecision rejectedStay claim).established false ∧
    openGuard ({amendment with priorFinal := ⟨.unknown,none⟩}.availableDecision rejectedStay claim) := by decide

theorem credit_is_to_be_set_in_the_order_even_if_the_amount_record_is_missing :
    (order.credit transfer claim).established ∧
    supported (order.rules transfer claim) "wirksame-anordnung-verpflichtet-zur-gegenstandsuebertragung" ∧
    supported ({order with amountCredited := none}.rules transfer claim) "anrechnungsbetrag-im-beschluss-festzusetzen" ∧
    openRow ({order with amountCredited := none}.rules transfer claim) "gerichtlicher-uebertragungsbeschluss-setzt-anrechnungsbetrag-fest" ∧
    ({order with specificAssets := ["Nicht beantragter Gegenstand"]}.credit transfer claim).established false := by decide

theorem specified_assets_reasonableness_and_a_lawfully_limited_partial_order_are_distinct :
    let largeRequest := {transfer with assets := [piano,van],canReasonablyBeExpectedOfDebtor := .no}
    let partialOrder := {order with partialTransferNecessary := .yes,partialTransferReasonable := .yes}
    (transfer.identifies claim).established ∧
    ({transfer with assets := []}.identifies claim).established false ∧
    (largeRequest.authorized claim).established false ∧
    (partialOrder.issued largeRequest claim).established ∧
    openGuard ({partialOrder with partialTransferReasonable := .unknown}.issued largeRequest claim) := by decide

theorem both_divorce_calculations_use_the_same_relevant_pending_date_and_a_real_divorce :
    let debtor := divorceSchedule key.first
    let creditor := divorceSchedule key.second
    let recalculated := {claim.review with debtor := gain debtor 1000 3100,creditor := gain creditor 1000 1300}
    (divorceProof.applies debtor).established ∧
    (divorceProof.applies creditor).established ∧
    ({divorceProof with terminationFile := "Andere Beendigung"}.applies debtor).established false ∧
    ({divorceProof with pending := .known 405}.applies debtor).gaps.any (·.evidence == Evidence.disputed) ∧
    ({divorceProof with sameDivorceAndLegallyEffective := .no}.applies debtor).established false ∧
    recalculated.payable = some (mkRat 900 1) ∧
    (recalculated.rules.any fun r => r.id == "entstehung-der-ausgleichsforderung" && r.eventAt == some 420 && r.supported) := by decide

theorem divorce_events_derive_the_unset_cutoff_used_by_the_actual_calculation :
    (unclassified key.first).closingAt = none ∧
    (divorceReview.bind (·.debtor.schedule.closingAt)) = some 390 ∧
    (divorceReview.bind ClaimReview.payable) = some (mkRat 900 1) ∧
    (divorceReview.any fun c => c.rules.any fun r =>
      r.id == "entstehung-der-ausgleichsforderung" && r.eventAt == some 420 && r.supported) ∧
    ({divorceProof with pending := .known 87}.effectiveSchedule (unclassified key.first)).isNone ∧
    ({divorceProof with pending := ⟨.unknown,none⟩}.effectiveSchedule (unclassified key.first)).isNone := by decide

private def demo (id description : String) (rules : List (Branch String)) : PackageCase :=
  ⟨"ZAR-" ++ id,description,rules,some marriage.asOf,[],[]⟩

def cases : List PackageCase := [
  demo "ANHALTSPUNKT-GROBE-UNBILLIGKEIT" "Längerfristige wirtschaftliche Pflichtverletzung ist festgestellt. Eine grobe Unbilligkeit ist noch zu beurteilen."
    (fairness.rules claim),
  demo "ERFUELLUNG-TEILWEISE-VERWEIGERBAR" "Grobes Missverhältnis ist im eindeutig bestimmten Umfang der Ausgleichsforderung festgestellt."
    ({fairness with grosslyUnfairInThisExtent := .yes}.rules claim),
  demo "STUNDUNG-ZUR-UNZEIT-BEI-KINDESWOHNVERHAELTNISSEN" "Sofortige Zahlung würde die Wohnverhältnisse eines gemeinschaftlichen Kindes nachhaltig verschlechtern."
    (timing.rules claim),
  demo "STUNDUNG-BESTRITTENER-TEIL" "Der Schuldner bestreitet den vom Stundungsantrag erfassten Teil der Forderung ausdrücklich."
    ({timing with undisputedByDebtorToThisExtent := .no}.rules claim),
  demo "STUNDUNG-FALSCHES-VERFAHREN" "Der Antrag wird trotz anhängigen Rechtsstreits in einer anderen Akte gestellt."
    ({timing with motion.procedure := "Fehlzugeordnete Akte"}.rules claim),
  demo "STUNDUNG-WIDERSPRUCH-ZUR-ANHAENGIGKEIT" "Die Rechtsstreitakte belegt eine spätere Zeitmarke als die Stundungsantragstellung. Zugleich ist Anhängigkeit bereits zum Antrag angegeben."
    ({timing with litigation := inconsistentLitigation}.rules claim),
  demo "VERZINSUNG-UND-SICHERHEIT" "Ein wirksamer Stundungsbeschluss liegt vor. Ein gesonderter Antrag auf Sicherheitsleistung wurde wirksam gestellt."
    (court.rules claim ++ security.rules court claim),
  demo "WESENTLICHE-AENDERUNG-NACH-RECHTSKRAFT" "Die für die ursprüngliche Entscheidung maßgebenden Verhältnisse verändern sich später wesentlich."
    [amendment.rule court claim],
  demo "VERAENDERUNG-SCHON-VOR-ENTSCHEIDUNG" "Der angeführte Umstand war bereits vor dem zu ändernden Beschluss eingetreten."
    [{amendment with change := .known 465}.rule court claim],
  demo "AENDERUNG-NACH-FRUEHERER-ABLEHNUNG" "Die rechtskräftige Entscheidung versagte eine Stundung. Eine spätere wesentliche Änderung und ein folgender Antrag sind belegt."
    [amendment.decisionRule rejectedStay claim],
  demo "GEGENSTAND-UND-ANRECHNUNG" "Der Gläubiger bezeichnet den Gegenstand im zugeordneten Verfahren. Das Gericht ordnet die Übertragung an und setzt den Anrechnungsbetrag fest."
    (transfer.rules claim ++ order.rules transfer claim),
  demo "BETRAGSFESTSETZUNG-OFFEN" "Es liegt ein identifizierter Übertragungsbeschluss vor. Die bezifferte Anrechnung ist noch nicht ermittelt."
    ({order with amountCredited := none}.rules transfer claim),
  demo "UEBERTRAGUNGSANTRAG-FALSCHES-VERFAHREN" "Der zuständige Rechtsstreit über denselben Forderungsteil ist anhängig. Der Gläubiger reicht den Antrag in einer anderen Akte ein."
    ({transfer with motion.procedure := "Andere Akte"}.rules claim),
  demo "SCHEIDUNG-RECHTSHAENGIGKEIT-UND-ENDE" "Die Rechtshängigkeit des bezeichneten Antrags liegt vor dem wirksamen Ende der Ehe. Der Berechnungsstichtag ist beiden Wirkungsbereichen zugeordnet."
    (divorceProof.rules (unclassified key.first) ++ (divorceReview.map (·.rules)).getD []),
  demo "SCHEIDUNG-VERGLEICH-FREMDER-ANTRAG" "Der vorgelegte Antrag betrifft eine andere Akte als der Scheidungsbeschluss für diese Ehe."
    ({divorceProof with terminationFile := "Fremde Akte"}.rules (divorceSchedule key.first)),
  demo "SCHEIDUNG-WIDERSPRECHENDER-STICHTAG" "Zwei geprüfte Datumsangaben für die Rechtshängigkeit desselben Antrags widersprechen sich."
    ({divorceProof with pending := .known 405}.rules (divorceSchedule key.first))]

def package : Package :=
  ⟨"accrued-gains-judicial-relief","Leistungsverweigerung, Stundung, Gegenstandsübertragung und Stichtag (§§ 1381–1384 BGB)",cases⟩

end GermanLegalLean.BGB.AccruedGainsReliefCases
