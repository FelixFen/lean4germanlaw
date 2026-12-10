import GermanLegalLean.Statutes.BGB.ConsumerWithdrawalBasics
import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.BGB.ConsumerWithdrawalBasicsCases

open Std.Time
open AvoidanceGrounds (Moment)
open ConsumerWithdrawalBasics

set_option maxRecDepth 16000
set_option maxHeartbeats 30000000

def instant (m : Month.Ordinal) (d : Day.Ordinal) (second : Fin 86400 := 0) : Moment :=
  { WorkContracts.Examples.day 2034 m d with second }
def tick (m : Month.Ordinal) (d : Day.Ordinal) (second : Fin 86400 := 0) : Tick :=
  ((instant m d second).tick?).getD 0

def contract : ConsumerContractScope.Contract :=
  ⟨"Kaufvertrag Keramik K64","A. West","Werkstatt Nordlicht",tick 5 5 43200,
    .yes,.yes,.given .yes,.given .yes,.yes⟩
def context : ConsumerWithdrawalBasics.Context :=
  ⟨contract,tick 6 12,⟨"Antrag zum Kaufvertrag K64",tick 5 3,.yes⟩,.yes⟩
def startingRight : RightBasis :=
  .separatelyAssessed ⟨contract.id,contract.customer,contract.business,"§ 312g Absatz 1 BGB",
    context.asOf,.yes⟩
def ordinary : Deadline :=
  ⟨contract.id,.fourteenDays (.conclusion (instant 5 5 43200) .yes) (.ordinaryEnd .yes) .yes⟩

def noticeAt (made dispatched received : Tick) (c : ConsumerWithdrawalBasics.Context := context) : Notice :=
  let id := "Widerruf · " ++ c.contract.id
  ⟨c.contract.id,c.originalDeclaration.name,⟨id,made,.yes⟩,c.contract.customer,c.contract.business,.yes,.no,
    some (.assessed ⟨id,c.contract.business,⟨made,received,.yes,.yes⟩,.yes⟩),
    some ⟨id,c.contract.customer,c.contract.business,⟨"Einwurf · " ++ c.contract.id,dispatched,.yes⟩⟩⟩
def timely : Notice := noticeAt (tick 5 19 43200) (tick 5 19 57600) (tick 5 22)
def late : Notice := noticeAt (tick 5 21 43200) (tick 5 21 57600) (tick 5 22)
def earlyReceipt : Notice := {noticeAt (tick 5 18) (tick 5 18 3600) (tick 5 19) with dispatch := none}
def conflictingNotice : Notice := noticeAt (tick 5 18) (tick 5 21) (tick 5 19)
def openIssue (g : Guard) : Bool := !(g.established || g.established false)
def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

def receivedGoods : PerformanceReceipt :=
  ⟨contract.id,"Keramik-Set K64",contract.customer,contract.business,⟨"Empfang Sendung K64",tick 5 11,.yes⟩,.yes,.yes⟩
def paidMoney : PerformanceReceipt :=
  ⟨contract.id,"Bezahlter Kaufpreis K64",contract.business,contract.customer,
    ⟨"Geldeingang K64",tick 5 6,.yes⟩,.yes,.no⟩
def customerDeadline : ReturnDeadline :=
  ⟨contract.id,.consumer,"§ 357 Absatz 1 BGB",.yes,some (tick 5 19 43200),some (tick 6 2 86399),.yes⟩
def businessDeadline : ReturnDeadline :=
  ⟨contract.id,.business,"§ 357 Absatz 1 BGB",.yes,some (tick 5 22),some (tick 6 5 86399),.yes⟩
def sentBack : GoodsReturn :=
  ⟨contract.id,receivedGoods.item,contract.customer,contract.business,⟨"Rücksendung K64",tick 6 2 7200,.yes⟩,.yes⟩

theorem effective_withdrawal_requires_established_access (n : Notice)
    (c : ConsumerWithdrawalBasics.Context) (right : RightBasis) (f : Deadline)
    (recognized : (n.relief c right f).established = true) :
    (n.received c).1.established = true := by
  simp [Notice.relief, Guard.all, Guard.established] at recognized
  exact recognized.2.2.1

theorem timely_dispatch_and_effective_access_are_independent :
    (timely.timelyDispatch context startingRight ordinary).established ∧
    (timely.received context).2 = some (tick 5 22) ∧
    (timely.relief context startingRight ordinary).established ∧
    ({timely with delivery := none}.timelyDispatch context startingRight ordinary).established ∧
    openIssue ({timely with delivery := none}.relief context startingRight ordinary) ∧
    (earlyReceipt.relief context startingRight ordinary).established ∧
    (late.timelyDispatch context startingRight ordinary).established false ∧
    (late.relief context startingRight ordinary).established false ∧
    disputed (conflictingNotice.relief context startingRight ordinary) :=
  by decide

theorem exact_addressee_unambiguous_intention_and_not_reasons_determine_effect :
    (timely.withoutReasons context startingRight ordinary).established ∧
    ({timely with gaveReasons := .yes}.relief context startingRight ordinary).established ∧
    (timely.relief context startingRight ordinary).established ∧
    ({timely with business := "Fremder Einzelhändler"}.relief context startingRight ordinary).established false ∧
    ({timely with sourceDeclaration := "Andere Willenserklärung"}.relief context startingRight ordinary).established false ∧
    ({timely with clearlyWithdrawsThisDeclaration := .no}.relief context startingRight ordinary).established false ∧
    openIssue ({timely with clearlyWithdrawsThisDeclaration := .unknown}.relief context startingRight ordinary) :=
  by decide

def specialStart : Deadline :=
  ⟨contract.id,.fourteenDays (.special (instant 5 9) "§ 356e Satz 1 BGB, gesondert beurteilt" .yes)
    (.ordinaryEnd .yes) .yes⟩
def closeOnSixth : ConsumerWithdrawalBasics.Context := {context with contract.atTime := tick 5 6 43200}
def calendarPostponed : Deadline :=
  ⟨contract.id,.fourteenDays (.conclusion (instant 5 6 43200) .yes)
    (.postponed (instant 5 22).day .yes) .yes⟩
def calendarMismatch : Deadline :=
  ⟨contract.id,.fourteenDays (.conclusion (instant 5 6 43200) .yes) (.ordinaryEnd .yes) .yes⟩

theorem fourteen_day_default_and_explicit_legal_timing_changes :
    (ordinary.bound context).2 = some (tick 5 19 86399) ∧
    (specialStart.bound context).2 = some (tick 5 23 86399) ∧
    (late.relief context startingRight specialStart).established ∧
    (calendarPostponed.bound closeOnSixth).2 = some (tick 5 22 86399) ∧
    disputed (calendarMismatch.bound context).1 ∧
    openIssue ({ordinary with interpretation := .unknown}.bound context).1 :=
  by decide

def uncertainCalendar : Deadline :=
  ⟨contract.id,.fourteenDays (.conclusion (instant 5 5 43200) .yes) .unknown .yes⟩

theorem ordinary_minimum_resolves_early_withdrawals_despite_unknown_calendar_extension :
    (uncertainCalendar.bound context).2 = none ∧
    (timely.relief context startingRight uncertainCalendar).established ∧
    (earlyReceipt.relief context startingRight uncertainCalendar).established ∧
    openIssue (late.relief context startingRight uncertainCalendar) :=
  by decide

def wrongDeadline : Deadline := {ordinary with contract := "Fremder Kauf"}
def defaultDoesNotApply : Deadline :=
  ⟨contract.id,.fourteenDays (.conclusion (instant 5 5 43200) .no) (.ordinaryEnd .yes) .yes⟩
def unconfirmedPostponement : Deadline :=
  ⟨contract.id,.fourteenDays (.conclusion (instant 5 5 43200) .yes)
    (.postponed (instant 5 22).day .unknown) .yes⟩
def contradictoryPostponement : Deadline :=
  ⟨contract.id,.fourteenDays (.conclusion (instant 5 5 43200) .yes)
    (.postponed (instant 5 18).day .yes) .yes⟩
def unrelatedAccess : Notice := {timely with
  delivery := some (.assessed ⟨"Andere Erklärung","Andere Werkstatt",⟨tick 5 4,tick 5 5,.yes,.yes⟩,.yes⟩)}
def inconsistentGoodsReceipt : PerformanceReceipt := {receivedGoods with arrival.name := timely.made.name}

theorem incomplete_or_inconsistent_deadline_evidence_does_not_refute_timeliness :
    openIssue (timely.relief context startingRight wrongDeadline) ∧
    openIssue (timely.relief context startingRight defaultDoesNotApply) ∧
    disputed (timely.relief context startingRight contradictoryPostponement) ∧
    (timely.relief context startingRight unconfirmedPostponement).established ∧
    openIssue (late.relief context startingRight unconfirmedPostponement) :=
  by decide

theorem timing_comparisons_use_only_matched_access_records_and_consistent_receipt_events :
    openIssue ((unrelatedAccess.received context).1) ∧
    !(disputed ((unrelatedAccess.received context).1)) ∧
    (unrelatedAccess.timelyDispatch context startingRight ordinary).established ∧
    disputed (inconsistentGoodsReceipt.returnWithoutUndueDelay context .consumer timely startingRight ordinary) ∧
    disputed (sentBack.meetsDeadlineByDispatch inconsistentGoodsReceipt customerDeadline context timely startingRight ordinary) ∧
    disputed (inconsistentGoodsReceipt.businessBearsReturnRisk context timely startingRight ordinary) :=
  by decide

def buildingContext : ConsumerWithdrawalBasics.Context :=
  let house := {contract with id := "Verbraucherbauvertrag Haus am Kai H65"}
  {context with contract := house,originalDeclaration.name := "Vertragserklärung zur Errichtung H65"}
def construction : ConsumerConstructionContracts.Context :=
  ⟨buildingContext.contract,buildingContext.asOf,⟨"Wohnhaus am Kai H65",.main .buildingOrStructure,.yes⟩,
    "Errichtung des gesamten Hauses",.newBuilding .yes,.yes,.workOnly⟩
def notarisation (status : Evidence) : ConsumerConstructionWithdrawal.NotarialFile :=
  let c := buildingContext.contract
  ⟨c.id,c.business,c.customer,.conclusion c.atTime,status⟩
def buildingNotice : Notice := noticeAt (tick 5 19 43200) (tick 5 19 57600) (tick 5 22) buildingContext
def buildingDeadline : Deadline := {ordinary with contract := buildingContext.contract.id}

theorem consumer_construction_requires_its_own_established_statutory_withdrawal_right :
    (buildingNotice.relief buildingContext (.consumerConstruction construction (notarisation .no))
      buildingDeadline).established ∧
    (buildingNotice.relief buildingContext (.consumerConstruction construction (notarisation .yes))
      buildingDeadline).established false ∧
    openIssue (buildingNotice.relief buildingContext (.consumerConstruction construction (notarisation .unknown))
      buildingDeadline) ∧
    openIssue (buildingNotice.relief buildingContext
      (.consumerConstruction {construction with contract.id := "Fremder Vertrag"} (notarisation .no)) buildingDeadline) :=
  by decide

theorem return_duties_require_actual_receipt_and_start_at_different_times :
    (receivedGoods.returnWithoutUndueDelay context .consumer timely startingRight ordinary).established ∧
    (paidMoney.returnWithoutUndueDelay context .business timely startingRight ordinary).established ∧
    (paidMoney.returnWithoutUndueDelay context .consumer timely startingRight ordinary).established false ∧
    ({receivedGoods with arrival.established := .no}.returnWithoutUndueDelay context
      .consumer timely startingRight ordinary).established false ∧
    (receivedGoods.returnWithoutUndueDelay context .consumer late startingRight ordinary).established false ∧
    (customerDeadline.starts context timely startingRight ordinary).2 = some (tick 5 19 43200) ∧
    (businessDeadline.starts context timely startingRight ordinary).2 = some (tick 5 22) ∧
    ({businessDeadline with appliesToThisReturn := .unknown}.starts context timely startingRight ordinary).2 = none :=
  by decide

theorem consumer_return_dispatch_and_business_risk_are_distinct :
    (sentBack.meetsDeadlineByDispatch receivedGoods customerDeadline context timely startingRight ordinary).established ∧
    ({sentBack with sent.atTime := tick 6 3}.meetsDeadlineByDispatch receivedGoods customerDeadline
      context timely startingRight ordinary).established false ∧
    ({sentBack with item := "Andere Ware"}.meetsDeadlineByDispatch receivedGoods customerDeadline
      context timely startingRight ordinary).established false ∧
    disputed (sentBack.meetsDeadlineByDispatch receivedGoods {customerDeadline with recordedStart := some (tick 5 22)}
      context timely startingRight ordinary) ∧
    (receivedGoods.businessBearsReturnRisk context timely startingRight ordinary).established ∧
    ({receivedGoods with isGoods := .no}.businessBearsReturnRisk context timely startingRight ordinary).established false :=
  by decide

private def finding (c : ConsumerWithdrawalBasics.Context) (id : String) (sources : List String) (description : String)
    (guard : Guard) (time : Option Tick := none) : Branch String :=
  ⟨id,sources,c.contract.id,description,guard,time⟩

private def declarationCase (id description : String) (notice : Notice) (right : RightBasis)
    (f : Deadline := ordinary) (c : ConsumerWithdrawalBasics.Context := context) : PackageCase :=
  let result := notice.relief c right f
  let received := if result.established then (notice.received c).2 else none
  let starts := match f.interpretation with
    | .fourteenDays start _ _ => start.checked c
    | _ => (WorkContracts.gap startSource "Der Beginn der gesondert beurteilten Frist ist in dieser Akte offen",none)
  ⟨id,description,[
    finding c "withdrawal-addressed" [recipientSource] "Die bezeichnete Erklärung richtet sich an den Unternehmer."
      (notice.addressed c),
    finding c "unambiguous-withdrawal" [claritySource] "Die Erklärung gibt den Widerruf eindeutig zu erkennen."
      (notice.statement c),
    finding c "dispatch-preserves-time" [dispatchSource] "Die Absendung wahrt die Widerrufsfrist."
      (notice.timelyDispatch c right f),
    finding c "release-from-declarations" [releaseSource] "Die Bindung an die auf Vertragsschluss gerichteten Erklärungen entfällt."
      result received,
    finding c "reasons-unnecessary" [reasonsSource] "Der konkrete Widerruf entfaltet seine Wirkung ohne mitgeteilte Begründung."
      (notice.withoutReasons c right f),
    finding c "calendar-start" [startSource] "Der gesetzliche Beginn der Widerrufsfrist ist dem Vertrag zugeordnet."
      starts.1 (starts.2.bind Moment.tick?),
    finding c "calendar-deadline" [durationSource]
      "Der letzte zulässige Zeitpunkt der Widerrufsfrist ist für den Fall bestimmt."
      (f.bound c).1 (f.bound c).2],some c.asOf,[],[]⟩

private def restitutionCase (id description : String) (notice : Notice) (goods : PerformanceReceipt)
    (returned : GoodsReturn) (customerLimit : ReturnDeadline := customerDeadline) : PackageCase :=
  let customerStart := customerLimit.starts context notice startingRight ordinary
  let businessStart := businessDeadline.starts context notice startingRight ordinary
  ⟨id,description,[
    finding context "return-of-goods" [returnSource] "Der Verbraucher hat die empfangene Vertragsleistung unverzüglich zurückzugewähren."
      (goods.returnWithoutUndueDelay context .consumer notice startingRight ordinary),
    finding context "return-of-price" [returnSource] "Der Unternehmer hat die empfangene Zahlung unverzüglich zurückzugewähren."
      (paidMoney.returnWithoutUndueDelay context .business notice startingRight ordinary),
    finding context "consumer-return-period-start" [returnStartSource] "Die gesetzliche Höchstfrist des Verbrauchers beginnt mit der Abgabe."
      customerStart.1 customerStart.2,
    finding context "business-return-period-start" [returnStartSource] "Die gesetzliche Höchstfrist des Unternehmers beginnt mit dem Zugang."
      businessStart.1 businessStart.2,
    finding context "return-dispatch" [returnDispatchSource] "Die tatsächliche Absendung der Ware wahrt die Höchstfrist des Verbrauchers."
      (returned.meetsDeadlineByDispatch goods customerLimit context notice startingRight ordinary),
    finding context "business-risk" [riskSource] "Der Unternehmer trägt die Gefahr der Rücksendung dieser Ware."
      (goods.businessBearsReturnRisk context notice startingRight ordinary)],some context.asOf,[],[]⟩

def package : Package :=
  ⟨"consumer-withdrawal-basics","Widerruf, Fristwahrung und Rückgewähr nach § 355 BGB",[
    declarationCase "355-TIMELY-DISPATCH-ACCESS-LATER" "Ein Verbraucher kauft ein vorgefertigtes Keramik-Set im Fernabsatz. Er sendet den Widerruf am letzten Tag ohne Begründung ab. Zugang bei der Werkstatt am 22. Mai."
      timely startingRight,
    declarationCase "355-ACCESS-UNPROVEN" "Rechtzeitige Absendung ist belegt. Der Zugang ist noch ungeklärt."
      {timely with delivery := none} startingRight,
    declarationCase "355-DELIVERY-WITHIN-PERIOD" "Zugang am letzten Tag ist belegt. Ein eigener Absendungsbeleg fehlt."
      earlyReceipt startingRight,
    declarationCase "355-LATE-DECLARATION" "Sowohl Absendung als auch Zugang liegen nach dem gewöhnlichen Fristende."
      late startingRight,
    declarationCase "355-TRANSMISSION-CONFLICT" "Für dieselbe Übermittlung liegt die belegte Absendung nach dem festgestellten Zugang."
      conflictingNotice startingRight,
    declarationCase "355-WRONG-RECIPIENT" "Die Erklärung richtet sich an einen anderen Unternehmer."
      {timely with business := "Fremder Einzelhändler"} startingRight,
    declarationCase "355-NOT-A-WITHDRAWAL" "Der Erklärungsinhalt lässt nach ausdrücklicher Feststellung keinen Entschluss zum Widerruf erkennen."
      {timely with clearlyWithdrawsThisDeclaration := .no} startingRight,
    declarationCase "355-UNCLEAR-INTENTION" "Die rechtliche Einordnung des Inhalts bleibt offen."
      {timely with clearlyWithdrawsThisDeclaration := .unknown} startingRight,
    declarationCase "355-SPECIAL-START" "Ein späterer gesetzlicher Fristbeginn ist als rechtlich geprüfte Fallprämisse vorgegeben."
      late startingRight specialStart,
    declarationCase "355-OPEN-EXTENSION-ORDINARY-LIMIT-SUFFICIENT"
      "Eine mögliche Verschiebung des letzten Tages ist offen. Die Absendung liegt auch ohne Verschiebung sicher in der Frist."
      timely startingRight uncertainCalendar,
    declarationCase "355-OPEN-EXTENSION-DECISIVE"
      "Die Absendung liegt nach dem gewöhnlichen letzten Tag. Ob der Termin rechtlich verschoben ist, bleibt offen."
      late startingRight uncertainCalendar,
    declarationCase "355-CALENDAR-POSTPONEMENT" "Der nächste rechtlich maßgebliche Werktag ist für diesen Fall als geprüfte Kalenderprämisse vorgegeben."
      late startingRight calendarPostponed closeOnSixth,
    declarationCase "355-OTHER-CONTRACT-DEADLINE" "Die einzige vorliegende Fristakte gehört zu einem anderen Kauf. Der Ablauf der Frist dieses Kaufs bleibt offen."
      timely startingRight wrongDeadline,
    declarationCase "355-INAPPLICABLE-DEFAULT-START" "Der Vertragsschluss löst die Frist für diesen Vertrag nachweislich nicht aus. Der gesetzliche Sonderbeginn ist noch offen."
      timely startingRight defaultDoesNotApply,
    declarationCase "355-CONTRADICTORY-CALENDAR-EXTENSION" "Ein früherer Tag als das gewöhnliche Fristende wird für dieselbe Frist als Verschiebung bezeichnet."
      timely startingRight contradictoryPostponement,
    declarationCase "355-UNCONFIRMED-CALENDAR-EXTENSION" "Eine Verschiebung auf den 22. Mai ist nicht gesichert. Der gewöhnliche letzte Tag genügt hier zur positiven Prüfung."
      timely startingRight unconfirmedPostponement,
    declarationCase "355-UNRELATED-ACCESS" "Der Absendungsbeleg ist zugeordnet. Der einzige Zugangsbeleg betrifft einen anderen Unternehmer und eine andere Erklärung."
      unrelatedAccess startingRight,
    declarationCase "355-CONSUMER-CONSTRUCTION-RIGHT" "Die Ausübung wird für ein qualifiziertes Verbraucherbauvorhaben mit bestätigter nichtnotarieller Abrede geprüft."
      buildingNotice (.consumerConstruction construction (notarisation .no)) buildingDeadline buildingContext,
    declarationCase "355-CONSUMER-CONSTRUCTION-NOTARY" "Der konkrete Verbraucherbauvertrag wurde notariell beurkundet."
      buildingNotice (.consumerConstruction construction (notarisation .yes)) buildingDeadline buildingContext,
    restitutionCase "355-RETURN-DIFFERENT-STARTS" "Die Parteien haben Ware und Kaufpreis empfangen. Abgabe am 19. Mai und Zugang am 22. Mai führen zu unterschiedlichen Fristbeginnterminen. Die Ware wird am letzten geprüften Tag abgesandt."
      timely receivedGoods sentBack,
    restitutionCase "355-RETURN-LATE" "Die Ware wird erst am Tag nach Ablauf der geprüften Rückgewährfrist abgesandt."
      timely receivedGoods {sentBack with sent.atTime := tick 6 3},
    restitutionCase "355-RETURN-NOT-RECEIVED" "Die Ware wurde dem Verbraucher nach ausdrücklicher Feststellung nicht geliefert."
      timely {receivedGoods with arrival.established := .no} sentBack,
    restitutionCase "355-RETURN-RECEIPT-ID-CONFLICT" "Der Warenerhalt und die spätere Widerrufserklärung haben dieselbe Ereigniskennung und verschiedene Zeiten."
      timely inconsistentGoodsReceipt sentBack,
    restitutionCase "355-RETURN-DEADLINE-OPEN" "Der rechtliche Fristbeginn ist als Rechtsfolge Prüfgegenstand. Die gesonderte Berechnung des letzten Rücksendetags ist noch offen."
      timely receivedGoods sentBack {customerDeadline with lastCalculatedForStart := .unknown}
  ]⟩

end GermanLegalLean.BGB.ConsumerWithdrawalBasicsCases
