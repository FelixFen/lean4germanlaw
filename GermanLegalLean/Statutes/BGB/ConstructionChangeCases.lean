import GermanLegalLean.Statutes.BGB.ConstructionChanges

namespace GermanLegalLean.BGB.ConstructionChangeCases

open Std.Time
open AvoidanceGrounds (Moment)
open WorkContracts (Review WorkRef)
open ConstructionContractScope (Site WorkScope UpkeepImportance)
open ConstructionChanges
open WorkContracts.Examples (day)

def date (m : Month.Ordinal) (d : Day.Ordinal) : Moment := day 2032 m d
def tick (m : Month.Ordinal) (d : Day.Ordinal) : Tick := (date m d).tick?.getD 0
private def target : Site :=
  ⟨"Wasserturm H9",.main .buildingOrStructure,.yes⟩
private def work : WorkRef :=
  ⟨"Bauvertrag H9","Baugenossenschaft Eschen","Wasserwerke Westrand","Umbau des Wasserturms H9"⟩
private def review : Review := ⟨work,date 3 25,.occurred (date 1 12),.yes,.yes,.yes⟩
def project : Project :=
  ⟨review,⟨work,target,.conversion,.yes⟩,⟨work,target.id,target.id,.no,.no,.no⟩,.no⟩
private def requestId := "Änderungsverlangen H9-44"
def request : Request :=
  ⟨⟨work,requestId,work.customer,work.contractor,.occurred (date 1 30),some (.assessed
      ⟨requestId,work.contractor,⟨tick 1 30,tick 1 31,.yes,.yes⟩,.yes⟩)⟩,
    "Zusätzlicher Überlauf im nördlichen Teil",.alterAgreedResult .yes,.yes,.yes⟩
def necessary : Request := {request with kind := .necessaryForAgreedResult .yes}
def planning : Planning := ⟨work,requestId,.no,.no⟩
private def customerPlanning : Planning := {planning with customerResponsible := .yes}
def contractorPlanning : Planning := {planning with contractorOwesPlanning := .yes}
private def feasible : Feasibility := ⟨work,requestId,.yes⟩
private def difficult : Feasibility := {feasible with reasonablyExecutableByContractor := .no}
private def drawing : Drawing :=
  ⟨⟨work,"Nutzbarer Plan H9-45",work.customer,work.contractor,.occurred (date 2 3),some (.assessed
      ⟨"Nutzbarer Plan H9-45",work.contractor,⟨tick 2 3,tick 2 4,.yes,.yes⟩,.yes⟩)⟩,
    requestId,"Plan H9-P44",.yes⟩
private def attachedDrawing : Drawing := {drawing with notice := request.contact}
private def conflictingAttachment : Drawing := {attachedDrawing with notice := {drawing.notice with
  id := requestId, access := some (.assessed
    ⟨requestId,work.contractor,⟨tick 2 3,tick 2 4,.yes,.yes⟩,.yes⟩)}}
def window : NegotiationWindow := ⟨requestId,date 1 31,.statutoryDays .yes⟩
private def orderId := "Anordnung H9-54"
private def text : Form.DeclarationFacts := {
  readable := .yes, declarantNamed := .yes, declarationOnMedium := .yes,
  personallyAddressed := .yes, sufficientlyAccessibleRetention := .yes, unchangedReproduction := .yes }
private def ordered (m : Month.Ordinal) (d : Day.Ordinal) : Order :=
  ⟨⟨work,orderId,work.customer,work.contractor,.occurred (date m d),some (.assessed
      ⟨orderId,work.contractor,⟨tick m d,tick m d,.yes,.yes⟩,.yes⟩)⟩,
    requestId,request.modifiedWork,.yes,text,.yes,.yes⟩
def order := ordered 3 5
def noAgreement : NegotiationFile := ⟨work,requestId,[],some (tick 3 20),.yes⟩
private def settlement (m : Month.Ordinal) (d : Day.Ordinal) : Settlement :=
  ⟨work,requestId,⟨"Einigung H9-51",tick m d,.yes⟩,.yes,.yes⟩
private def settled (m : Month.Ordinal) (d : Day.Ordinal) : NegotiationFile :=
  {noAgreement with recorded := [settlement m d]}
private def collidingSettlement : NegotiationFile :=
  {noAgreement with recorded := [⟨work,requestId,⟨requestId,tick 3 1,.yes⟩,.yes,.yes⟩]}
private def collidingOrder : NegotiationFile :=
  {noAgreement with recorded := [{(settlement 3 1) with reached.name := orderId}]}
private def divergentSettlement : NegotiationFile :=
  let record := settlement 3 1
  {noAgreement with recorded := [record,{record with agreementOnChange := .no}]}
private def objection : InternalObjection :=
  ⟨work,requestId,none,work.contractor,"Stilllegung eines bezeichneten Montagegeräts",.occurred (date 2 25),.yes⟩
private def objectToOrder : InternalObjection :=
  {objection with order := some orderId, raised := .occurred (date 3 6)}
private def opened (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

theorem offers_distinguish_planning_from_feasibility_and_the_necessary_change_exception :
    (request.mustMakeOffer project planning feasible .noneAfterReview).established ∧
    (request.mustMakeOffer project planning difficult .noneAfterReview).established false ∧
    (necessary.mustMakeOffer project planning difficult .noneAfterReview).established ∧
    (request.mustMakeOffer project customerPlanning feasible .noneAfterReview).established false ∧
    (request.mustMakeOffer project customerPlanning feasible (.filed drawing)).established ∧
    (request.mustMakeOffer project customerPlanning feasible (.filed attachedDrawing)).established ∧
    opened (request.mustMakeOffer project customerPlanning feasible (.filed conflictingAttachment)) ∧
    (necessary.aimAtAgreement project).established ∧
    (contractorPlanning.noIncreasedCompensation necessary project).established ∧
    (necessary.includePrice project contractorPlanning).established false ∧
    (necessary.mustMakeOffer project contractorPlanning feasible .noneAfterReview).established false ∧
    opened (necessary.includePrice project {contractorPlanning with requestId := "fremde Planung"}) :=
  by decide

theorem access_calculates_the_thirtieth_day_and_records_the_earliest_order :
    window.ordinaryLastDay = some (date 3 1).day ∧
    (window.ends request project).2 = some (tick 3 2) ∧
    ((ordered 3 1).effective request project planning window noAgreement).established false ∧
    ((ordered 3 2).effective request project planning window noAgreement).established ∧
    opened (order.effective request project planning {window with rule := .unknown} noAgreement) :=
  by decide

theorem order_requires_text_and_lack_of_an_agreement_for_this_change :
    (order.effective request project planning window noAgreement).established ∧
    (order.effective request project planning window (settled 3 1)).established false ∧
    (order.effective request project planning window (settled 3 3)).established false ∧
    opened (order.effective request project planning window (settled 3 5)) ∧
    opened (order.effective request project planning window collidingSettlement) ∧
    opened (order.effective request project planning window collidingOrder) ∧
    opened (order.effective request project planning window divergentSettlement) ∧
    (order.effective request project planning window (settled 3 6)).established ∧
    (order.effective request {project with developerContract := .yes} planning window noAgreement).established false ∧
    opened (order.effective request {project with developerContract := .unknown} planning window noAgreement) ∧
    opened (order.effective request project planning window {noAgreement with confirmedThrough := some (tick 3 1)}) ∧
    ({order with declaration.readable := .no}.effective request project planning window noAgreement).established false ∧
    ({order with affectedWorkStillOwedOnReceipt := .no}.effective request project planning window noAgreement).established false :=
  by decide

theorem permission_to_order_and_obligation_to_perform_have_separate_conditions :
    (order.effective request project planning window noAgreement).established ∧
    (order.mustPerform request project planning window noAgreement feasible).established ∧
    (order.mustPerform request project planning window noAgreement difficult).established false ∧
    (order.mustPerform necessary project contractorPlanning window noAgreement difficult).established ∧
    (objection.burden request project none internalBurdenSource).established ∧
    ({objection with raised := .occurred (date 1 11)}.burden request project none internalBurdenSource).established false ∧
    (objection.burden necessary project none internalBurdenSource).established false ∧
    (order.internalBurden request project planning window noAgreement objectToOrder).established ∧
    (order.internalBurden request project planning window noAgreement
      {objectToOrder with raised := .occurred (date 2 25)}).established false ∧
    (order.internalBurden request project planning window noAgreement objection).established false :=
  by decide


private def stem := "construction-changes-"
private def finding (id source text : String) (guard : Guard) (time : Option Tick := none) : Branch String :=
  ⟨stem ++ id,[source],work.subject ++ " · " ++ request.modifiedWork,text,guard,time⟩
private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨stem ++ id,description,findings,review.asOf.tick?,[],[]⟩

private def offerCase (id description : String) (q : Request) (p : Planning) (difficulty : Feasibility)
    (plans : DrawingFile) : PackageCase :=
  demo id description [
    finding "agreed-result" goalChangeSource "Das Verlangen betrifft eine Änderung des vereinbarten Werkerfolgs."
      (.all [q.current project goalChangeSource,q.kind.supported false]),
    finding "necessary-change" necessarySource "Die bezeichnete Anpassung ist zur Erreichung des vereinbarten Werkerfolgs notwendig."
      (.all [q.current project necessarySource,q.kind.supported true]),
    finding "seek-agreement" negotiationSource "Die Beteiligten streben Einvernehmen über die bezeichnete Änderung an."
      (q.aimAtAgreement project),
    finding "include-price" negotiationSource "Das Einvernehmen betrifft auch die Mehr- oder Mindervergütung."
      (q.includePrice project p),
    finding "provide-planning" planningSource "Die Planungsverantwortung des Bestellers oder die bereitgestellte Planung lässt ein Angebot zu."
      (p.priceOfferCondition q project plans),
    finding "change-only" changeOnlySource "Die Einigungsbemühung betrifft allein die Änderung. Die Pflicht zum Vergütungsangebot entfällt im bezeichneten Planungsfall."
      (p.noIncreasedCompensation q project),
    finding "make-offer" offerSource "Der Unternehmer ist zum Angebot über die Änderung der Vergütung verpflichtet."
      (q.mustMakeOffer project p difficulty plans),
    finding "internal-proof" internalBurdenSource "Der Unternehmer trägt die Beweislast für die konkret angeführten betriebsinternen Vorgänge."
      (objection.burden q project none internalBurdenSource)]

private def orderCase (id description : String) (o : Order) (q : Request) (p : Planning)
    (w : NegotiationWindow) (file : NegotiationFile) (f : Feasibility) (site : Project := project) : PackageCase :=
  let applies := o.effective q site p w file
  let when := if applies.established then (o.notice.receipt site true orderSource).2 else none
  demo id description [
    finding "order" orderSource "Die in Textform erklärte Anordnung für die bezeichnete Änderung ist wirksam." applies when,
    finding "order-performance" performanceSource "Der Unternehmer muss der geprüften Anordnung nachkommen."
      (o.mustPerform q site p w file f) when,
    finding "order-proof" carryBurdenSource "Für die nach der Anordnung geltend gemachten betriebsinternen Vorgänge besteht die entsprechende Beweislast."
      (o.internalBurden q site p w file objectToOrder) when]

def package : Package :=
  ⟨"construction-changes","Änderungsbegehren und Anordnungsrecht beim Bauvertrag nach § 650b BGB",[
    offerCase "agreement-on-amendment" "Der Besteller verlangt eine zumutbare Änderung des vereinbarten Werkerfolgs." request planning feasible .noneAfterReview,
    offerCase "unreasonable-alteration" "Die begehrte Änderung des vereinbarten Werkerfolgs ist dem Unternehmer nachweislich unzumutbar."
      request planning difficult .noneAfterReview,
    offerCase "necessary-amendment" "Die bezeichnete Änderung ist zur Erreichung des vereinbarten Werks notwendig. Die Zumutbarkeit des Änderungswunsches ist verneint."
      necessary planning difficult .noneAfterReview,
    offerCase "customer-plan-missing" "Der Besteller trägt die einschlägige Planungsverantwortung. Die notwendige Planung wurde nachweislich noch nicht bereitgestellt."
      request customerPlanning feasible .noneAfterReview,
    offerCase "customer-plan-made-available" "Der Besteller trägt die einschlägige Planungsverantwortung und hat seine bezeichnete Planung für die Änderung bereitgestellt."
      request customerPlanning feasible (.filed drawing),
    offerCase "plan-in-the-same-notice" "Die zugeordnete erstellte Planung befindet sich in derselben beim Unternehmer zugegangenen Mitteilung wie das Änderungsverlangen."
      request customerPlanning feasible (.filed attachedDrawing),
    offerCase "contradictory-plan-timing" "Die Planakte und das Änderungsverlangen tragen dieselbe Kennung und widersprechen sich in ihren Zeitpunkten."
      request customerPlanning feasible (.filed conflictingAttachment),
    offerCase "contractor-plans-necessary-change" "Der Unternehmer schuldet auch die Planung. Die bezeichnete Änderung ist zur Erreichung des vereinbarten Erfolgs notwendig."
      necessary contractorPlanning feasible .noneAfterReview,
    offerCase "plan-duties-open" "Für die notwendige Änderung fehlt die zugeordnete Feststellung zur Planungsverantwortung des Unternehmers."
      necessary {contractorPlanning with requestId := "anderes Verlangen"} feasible .unknown,
    orderCase "end-of-negotiation-window" "Zugang des Verlangens am 31. Januar 2032. Am ersten Tag nach Ablauf der dreißig Tage geht die Anordnung in Textform zu."
      (ordered 3 2) request planning window noAgreement feasible,
    orderCase "order-too-early" "Am 1. März 2032 läuft die Frist noch. Die Anordnung geht an diesem Tag zu."
      (ordered 3 1) request planning window noAgreement feasible,
    orderCase "missing-calendar-review" "Ein bestimmter Zugang liegt vor. Die rechtliche Berechnung des Fristablaufs bleibt offen."
      order request planning {window with rule := .unknown} noAgreement feasible,
    orderCase "agreement-before-end" "Die Parteien einigen sich auf Änderung und Vergütung am letzten Tag der Verhandlungsfrist."
      order request planning window (settled 3 1) feasible,
    orderCase "late-agreement-before-order" "Die Parteien einigen sich nach Fristablauf und vor Zugang der Anordnung."
      order request planning window (settled 3 3) feasible,
    orderCase "agreement-same-time" "Einigung und Zugang der Anordnung sind mit derselben Zeitmarke erfasst."
      order request planning window (settled 3 5) feasible,
    orderCase "duplicate-declaration-and-agreement" "Ein späterer angeblicher Einigungsbefund verwendet die Ereigniskennung des ursprünglichen Änderungsverlangens."
      order request planning window collidingSettlement feasible,
    orderCase "duplicate-order-and-agreement" "Ein angeblich früherer Einigungsbefund verwendet dieselbe Ereigniskennung wie die spätere Anordnung."
      order request planning window collidingOrder feasible,
    orderCase "contradictory-settlement-record" "Zwei Feststellungen zur selben Einigungsakte bejahen und verneinen die Einigung über dieselbe Änderung."
      order request planning window divergentSettlement feasible,
    orderCase "developer-excluded" "Für die nötige Änderung liegt ein Baustellenbegehren vor. Der Bauvertrag umfasst auch die Pflicht zur Grundstücksübertragung nach § 650u."
      order request planning window noAgreement feasible {project with developerContract := .yes},
    orderCase "developer-status-open" "Die Zustellung und die Frist sind belegt. Ob der Vertrag eine Pflicht zur Grundstücksübertragung im Sinne des § 650u umfasst, ist offen."
      order request planning window noAgreement feasible {project with developerContract := .unknown},
    orderCase "incomplete-negotiation-history" "Der geprüfte Zeitraum der Einigungsakte endet schon am 1. März."
      order request planning window {noAgreement with confirmedThrough := some (tick 3 1)} feasible,
    orderCase "text-form-fails" "Die bezeichnete Erklärung ist nachweislich unlesbar."
      {order with declaration.readable := .no} request planning window noAgreement feasible,
    orderCase "performance-unreasonable" "Nach der Anordnung ist die zum gewünschten neuen Werkerfolg erforderliche Ausführung dem Unternehmer nachweislich unzumutbar."
      order request planning window noAgreement difficult,
    orderCase "necessary-order" "Die Änderung ist zur Erreichung des vereinbarten Werkerfolgs notwendig. Der Unternehmer schuldet auch dessen Planung."
      order necessary contractorPlanning window noAgreement difficult
  ]⟩

end GermanLegalLean.BGB.ConstructionChangeCases
