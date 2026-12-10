import GermanLegalLean.Statutes.BGB.AdultCareRemuneration

namespace GermanLegalLean.BGB.AdultCareExpenseBasis

open AdultCareAppointment
open AdultCareRemuneration (PaymentKey PaymentReview)
open AdultCareApprovalProcedure (before)
open AdultCareDepositBlocking (verifiedAt verifiedEvent)
open AdultCareTransactionApprovals (fact gap report)
open KinshipAndParentage (Event)
open Obligations (Datum)

abbrev advanceId := "bgb.1877.1.1.advance-for-required-expenses"
abbrev recoveryId := "bgb.1877.1.1.recovery-of-justifiably-incurred-expenses"
abbrev travelId := "bgb.1877.1.2.travel-costs-at-jveg-expert-rates"
abbrev insuranceId := "bgb.1877.2.1.reasonable-insurance-counts"
abbrev residentInsuranceId := "bgb.1877.2.1.1.insurance-for-injury-to-resident"
abbrev thirdPartyInsuranceId := "bgb.1877.2.1.2.insurance-for-caretakers-liability-to-third-party"
abbrev carInsuranceId := "bgb.1877.2.2.vehicle-owners-liability-insurance-excluded"
abbrev professionalServiceId := "bgb.1877.3.1.own-professional-services-count"

structure ExpenseKey where
  payment : PaymentKey
  position : String
  deriving BEq, Repr

structure InsuranceReview where
  position : ExpenseKey
  policy : String
  reasonableInsuranceForThisCare : Evidence := .unknown
  coversHarmCausedByCaretakerToResident : Evidence := .unknown
  coversCaretakersThirdPartyLiabilityFromThisCare : Evidence := .unknown
  premiumIsVehicleOwnersLiabilityInsurance : Evidence := .unknown
  deriving Repr

def InsuranceReview.coverage (i : InsuranceReview) : Guard :=
  .any [fact residentInsuranceId "Police erfasst mögliche Schädigung der betreuten Person durch den Betreuer"
       i.coversHarmCausedByCaretakerToResident,
    fact thirdPartyInsuranceId "Police erfasst mögliche Haftung des Betreuers gegenüber Dritten wegen dieser Amtsführung"
       i.coversCaretakersThirdPartyLiabilityFromThisCare]

def InsuranceReview.carExclusion (i : InsuranceReview) : Guard :=
  fact carInsuranceId "Der geprüfte Beitrag ist Kraftfahrzeughalter-Haftpflichtversicherung"
    i.premiumIsVehicleOwnersLiabilityInsurance

def InsuranceReview.qualifies (i : InsuranceReview) (k : ExpenseKey) : Guard :=
  if i.position != k then gap insuranceId "Police und Beitragsbeleg gehören zur konkret geprüften Auslage"
  else .all [.check "Die dem Beitrag zugeordnete konkrete Police ist bezeichnet" !i.policy.isEmpty,
    fact insuranceId "Versicherung und konkreter Beitragsumfang sind für diese Betreuung angemessen"
      i.reasonableInsuranceForThisCare,
    i.coverage,.deny i.carExclusion]

inductive VehicleRate where
  | scheduledService (actualCents equivalentRailFirstClassCents : Nat)
  | ownOrFreeCar (distanceKm additionalCashCents : Nat) (allowanceNotAlreadyClaimed : Evidence)
  | otherMotorVehicle (distanceKm actualCents borneAdditionalCashCents : Nat)
  deriving Repr

def VehicleRate.baseCents : VehicleRate → Nat
  | .scheduledService actual rail => min actual rail
  | .ownOrFreeCar km cash unclaimed => (if unclaimed == .yes then 42 * km else 0) + cash
  | .otherMotorVehicle km actual cash => min actual (42 * km) + cash

def VehicleRate.hasCompleteAllowanceEvidence : VehicleRate → Guard
  | .ownOrFreeCar _ _ e =>
    .any [fact travelId "Kilometerpauschale für dieselbe Fahrt ist noch nicht anderweitig geltend gemacht" e,
      .deny (fact travelId "Kilometerpauschale für dieselbe Fahrt ist noch nicht anderweitig geltend gemacht" e)]
  | _ => .top

inductive ExceptionalJourney where
  | higherCosts (extraSavedOrNecessary : Evidence)
  | journeysDuringAppointment (savesAdditionalRemuneration : Evidence)
  | deviatingDepartureOrReturn (specialCircumstancesAndEquity : Evidence)
  deriving Repr

def ExceptionalJourney.basis : ExceptionalJourney → Guard
  | .higherCosts e => fact travelId "JVEG § 5 Absatz 3: Mehrkosten sparen Vergütung oder Entschädigung oder sind aus besonderen Umständen notwendig" e
  | .journeysDuringAppointment e => fact travelId "JVEG § 5 Absatz 4: Fahrt während des Termins erspart belegte Mehrvergütung oder Mehrentschädigung" e
  | .deviatingDepartureOrReturn e => fact travelId "JVEG § 5 Absatz 5: Fahrt zu einem abweichenden Ort beruht auf besonderen Umständen und die Mehrkosten sind nach Billigkeit geprüft" e

inductive TravelRate where
  | ordinary (base : VehicleRate) (ordinaryRateApplies : Evidence)
  | exceptional (facts : List ExceptionalJourney) (approvedCents : Nat) (amountForAllApplicableCaps : Evidence)
  | unknown
  | disputed
  deriving Repr

structure TravelReview where
  position : ExpenseKey
  journey : String
  attributableToThisExpense : Evidence
  rate : TravelRate
  deriving Repr

def TravelReview.identified (t : TravelReview) (k : ExpenseKey) : Guard :=
  if t.position != k then gap travelId "Fahrt, Auslagen und Berechnung betreffen dieselbe Aufwendungsposition"
  else .all [.check "Die betreffende Fahrt ist eigenständig bezeichnet" !t.journey.isEmpty,
    fact travelId "Entfernung oder Kostenbelege sind genau dieser Fahrt zugeordnet" t.attributableToThisExpense]

def TravelReview.assessed (t : TravelReview) (k : ExpenseKey) : Guard :=
  .all [t.identified k,
    match t.rate with
    | .ordinary base ordinary => .all [base.hasCompleteAllowanceEvidence,
      fact travelId "Der zugrunde gelegte Regelsatz gilt für diese Fahrt ohne abweichenden Sonderfall nach § 5 Absätze 3 bis 5 JVEG" ordinary]
    | .exceptional facts _ complete =>
      .all [.check "Mindestens eine besondere gesetzliche Fallgruppe ist bezeichnet" !facts.isEmpty,
        .all (facts.map (·.basis)),
        fact travelId "Der Betrag wahrt die Rechtsfolgen und Grenzen aller auf diese Fahrt anwendbaren Sonderregeln" complete]
    | .unknown => gap travelId "Fahrtkostenregel für genau diese Fahrt ist festgestellt"
    | .disputed => fact travelId "Fahrtkostenregel für genau diese Fahrt ist streitig" .disputed]

def TravelReview.cents (t : TravelReview) (k : ExpenseKey) : Option Nat :=
  if (t.assessed k).established then
    match t.rate with
    | .ordinary base _ => some base.baseCents
    | .exceptional _ cents _ => some cents
    | _ => none
  else none

inductive ExpenseKind where
  | itemsOrThirdPartyServices
  | insurance (policy : InsuranceReview)
  | ownOccupationalService (occupation : String) (belongsToCaretakersTradeOrProfession : Evidence)
  | travel (basis : TravelReview)
  deriving Repr

structure ExpenseReview where
  payment : PaymentReview
  position : String
  area : Area
  kind : ExpenseKind
  partOfPerformingThisCare : Evidence := .unknown
  incurred : CaseEvent := {}
  legallyOwnOutlay : Evidence := .unknown
  couldReasonablyConsiderNecessary : Evidence := .unknown
  certifiedAmount : Datum Nat := .unknown
  deriving Repr

def ExpenseReview.key (r : ExpenseReview) : ExpenseKey := ⟨r.payment.key,r.position⟩

def ExpenseReview.scope (r : ExpenseReview) (source : String) : Guard := .all [
  r.payment.regime .volunteerBgb,.check "Eine einzelne Ausgabe oder eigene Dienstleistung ist bezeichnet" !r.position.isEmpty,
  r.payment.office.assignment r.area source,
  fact source "Die bezeichnete Ausgabe oder Dienstleistung dient der Ausführung dieses zugewiesenen Betreuungsgeschäfts"
    r.partOfPerformingThisCare]

def ExpenseReview.kindRecognized (r : ExpenseReview) : Guard :=
  match r.kind with
  | .itemsOrThirdPartyServices => .top
  | .insurance i => i.qualifies r.key
  | .ownOccupationalService occupation qualifies =>
    .all [.check "Gewerbe oder Beruf des Betreuers ist konkret bezeichnet" !occupation.isEmpty,
      fact professionalServiceId "Der geprüfte Dienst gehört zum Gewerbe oder Beruf des Betreuers" qualifies]
  | .travel t => t.identified r.key

def ExpenseReview.incurredForThisPosition (r : ExpenseReview) (source : String) : Guard :=
  let c := r.payment.care.context
  (verifiedEvent r.incurred).forSubject c r.payment.office.order.holder r.position source
    "Aufwendung wurde getätigt oder die konkret zugeordnete eigene berufliche Leistung erbracht" c.asOf

def ExpenseReview.recorded (r : ExpenseReview) : Guard := .all [
    r.incurredForThisPosition recoveryId,
    (match verifiedAt r.incurred with
    | some t => .check "Aufwendung oder Leistung gehört zur Amtsführung im genau geprüften Zeitpunkt"
      (t == r.payment.office.order.context.asOf)
    | none => gap recoveryId "Entstehungszeitpunkt der tatsächlichen Aufwendung oder Leistung ist belegt"),
    match r.kind with
    | .ownOccupationalService .. => .top
    | _ => fact recoveryId "Betreuer hat die Auslage für die Betreuung mit eigenen Mitteln getragen oder haftet selbst dafür"
      r.legallyOwnOutlay]

private def ExpenseReview.amountKnown (r : ExpenseReview) : Option Nat :=
  match r.kind with
  | .travel t => t.cents r.key
  | _ => r.certifiedAmount.value?

def ExpenseReview.recoverable (r : ExpenseReview) : Guard := .all [
  r.scope recoveryId,r.kindRecognized,r.recorded,
  (match r.amountKnown with
  | some cents => .check "Der bereits bestimmte ersatzfähige Aufwand ist positiv" (0 < cents)
  | none => .top),
  fact recoveryId "Betreuer durfte den konkreten Aufwand zur Ausführung des Geschäfts den Umständen nach für erforderlich halten"
    r.couldReasonablyConsiderNecessary]

def ExpenseReview.cents (r : ExpenseReview) : Option Nat :=
  if r.recoverable.established then r.amountKnown else none

structure AdvanceDemand where
  position : ExpenseKey
  communicated : CaseEvent
  requestedCents : Nat
  verifiedNecessaryCents : Datum Nat := .unknown
  expenseRequiredForExecution : Evidence := .unknown
  expenditureStillProspectiveWhenRequested : Evidence := .unknown
  deriving Repr

def AdvanceDemand.owed (a : AdvanceDemand) (r : ExpenseReview) : Guard :=
  let c := r.payment.care.context
  if a.position != r.key then gap advanceId "Vorschussverlangen betrifft genau diese für die Betreuung erforderliche Ausgabe"
  else .all [r.scope advanceId,r.kindRecognized,
    .check "Der Vorschuss wird in positiver Höhe verlangt" (0 < a.requestedCents),
    (verifiedEvent a.communicated).forSubject c r.payment.office.order.holder r.position advanceId
      "Konkretes Vorschussverlangen des Betreuers ist nachgewiesen" c.asOf,
    a.communicated.forRecipient c.person advanceId,
    before advanceId "Vorschussverlangen liegt beim oder nach Beginn des konkret bezeichneten Amts"
      r.payment.office.effectTime (verifiedAt a.communicated) true,
    (if (r.incurredForThisPosition advanceId).established then
      if a.communicated.eventId == r.incurred.eventId then
        fact advanceId "Vorschussverlangen und Aufwendung beanspruchen für verschiedene Vorgänge dieselbe Ereigniskennung" .disputed
      else
        let prospective := before advanceId "Das Verlangen wurde vor der bereits nachgewiesenen Aufwendung erhoben"
          (verifiedAt a.communicated) (verifiedAt r.incurred)
        if prospective.established false && a.expenditureStillProspectiveWhenRequested == .yes then
          fact advanceId "Für dieselbe Kostenposition widerspricht die belegte frühere Aufwendung der Angabe, der Aufwand stehe noch bevor" .disputed
        else prospective
    else .top),
    (match a.verifiedNecessaryCents with
    | .found cents => .check "Der bereits bestimmte erforderliche Vorschuss ist positiv" (0 < cents)
    | _ => .top),
    fact advanceId "Für die konkret begehrte Kostenposition steht die Ausgabe bei diesem Verlangen noch bevor"
      a.expenditureStillProspectiveWhenRequested,
    fact advanceId "Die geplante Aufwendung ist für die Ausführung des konkret zugeordneten Betreuungsgeschäfts erforderlich"
      a.expenseRequiredForExecution]

def AdvanceDemand.cents (a : AdvanceDemand) (r : ExpenseReview) : Option Nat :=
  if (a.owed r).established then a.verifiedNecessaryCents.value?.map (min a.requestedCents) else none

def ExpenseReview.findings (r : ExpenseReview) (a : AdvanceDemand) : List (Branch String) :=
  let emit := report "adult-care-expense-basis" r.position
  let amount (v : Option Nat) := v.elim "Betrag offen" (fun cents => toString cents ++ " Cent")
  [emit "expense-advance" [advanceId]
     ("Vorschuss für die bezeichnete erforderliche Aufwendung kann verlangt werden · " ++ amount (a.cents r))
     (a.owed r) (verifiedAt a.communicated),
   emit "expense-recovery" [recoveryId]
     ("Die bezeichnete Aufwendung begründet nach § 1877 den Ersatzanspruch · " ++ amount r.cents)
     r.recoverable (verifiedAt r.incurred)] ++
  (match r.kind with
  | .travel t => [emit "travel-expense-rate" [travelId]
      ("Fahrtkosten für dieselbe Fahrt nach entsprechender Anwendung der Sachverständigenregeln des JVEG · " ++ amount (t.cents r.key))
      (.all [r.scope travelId,r.recorded,t.assessed r.key]) (verifiedAt r.incurred)]
  | .insurance i =>
    [emit "insurance-classification" [insuranceId,residentInsuranceId,thirdPartyInsuranceId,carInsuranceId]
      "Der genau bezeichnete Versicherungsbeitrag gehört zu den Aufwendungen nach § 1877 Absatz 2."
      (.all [r.scope insuranceId,r.recorded,i.qualifies r.key]) (verifiedAt r.incurred)]
  | .ownOccupationalService .. => [emit "occupational-service-classification" [professionalServiceId]
      "Die eigene in der Betreuung erbrachte berufliche Dienstleistung ist als Aufwendung eingeordnet."
      (.all [r.scope professionalServiceId,r.recorded,r.kindRecognized]) (verifiedAt r.incurred)]
  | _ => [])

namespace Examples

open AdultCareTermination (CareReview)
open AdultCareJudicialOversight (OfficeKey)
open AdultCareRemuneration (Category)

def context : CaseRef := ⟨"XVII 731","Fenna Beck",160⟩
def court := "Betreuungsgericht Hochdorf"
def holder := "Mirko Rabe"
def care : CareReview := ⟨context,court,"Betreuung J31",.yes⟩
private def area : Area := .ordinary "Vermögenssorge"

def event (name actor recipient subject : String) (t : Tick) : CaseEvent :=
  ⟨context.docket,context.person,name,actor,recipient,subject,Event.known t,.yes⟩

private def office : Scope.Facts :=
  let c := {context with asOf := 78}
  let order : CourtOrder := {
    context := c
    court
    reference := "Bestellung B43"
    holder
    issued := event "E B43" court "Gerichtsakte" "Bestellung B43" 14
    appointsThisHolderInThisCase := .yes
    notice := .ordinary (event "B B43" court holder "Bestellung B43" 17) }
  ⟨order,[⟨area,.yes,.no⟩],.yes,
    .ordinary ⟨{c with asOf := 14},court,order.reference,order.issued.eventId,some 54,.yes⟩,.yes⟩

private def payment (category : Category) : PaymentReview :=
  ⟨care,office,"Abrechnung wirtschaftlicher Angelegenheiten",
    .documented ⟨care.key,OfficeKey.of office,78,category,.yes⟩ .yes⟩

def standard : ExpenseReview := ⟨payment .volunteer,"Unterlagenversand Z31",area,.itemsOrThirdPartyServices,.yes,
  event "Auslage U56" holder "Kurier P14" "Unterlagenversand Z31" 78,.yes,.yes,.found 1800⟩

private def ask (r : ExpenseReview) : AdvanceDemand :=
  ⟨r.key,event "Vorschuss D25" holder context.person r.position 61,3000,.found 1800,.yes,.yes⟩
private def demand := ask standard
private def noDemand (r : ExpenseReview) : AdvanceDemand :=
  ⟨r.key,{event "Verlangen unbestätigt" holder context.person r.position 62 with qualified := .no},1500,.unknown,.yes,.unknown⟩
private def insurancePremium : ExpenseReview := {standard with
  position := "Haftpflichtprämie Z12"
  incurred := event "Beitrag H88 bezahlt" holder "Versicherungsverein" "Haftpflichtprämie Z12" 78 }
private def insured : InsuranceReview := ⟨insurancePremium.key,"Haftpflicht Z12",.yes,.yes,.no,.no⟩
private def thirdPartyLiability : InsuranceReview :=
  {insured with coversHarmCausedByCaretakerToResident := .no,coversCaretakersThirdPartyLiabilityFromThisCare := .yes}
private def ownService : ExpenseReview :=
  {standard with
    position := "Eigene Hilfe in der Buchhaltung A63"
    incurred := event "Buchhaltung A63 erledigt" holder context.person "Eigene Hilfe in der Buchhaltung A63" 78
    kind := .ownOccupationalService "Steuerberatung" .yes
    legallyOwnOutlay := .no
    certifiedAmount := .found 6200 }
private def byTravel (fare : TravelRate) : ExpenseReview :=
  let journey := {standard with
    position := "Fahrtkosten F15"
    incurred := event "Fahrt zum Kreditinstitut F15" holder "Kreditinstitut" "Fahrtkosten F15" 78 }
  {journey with
    kind := .travel ⟨journey.key,"Fahrt zum Kreditinstitut, Beleg F15",.yes,fare⟩
    certifiedAmount := .unknown}

private def no (g : Guard) : Bool := g.established false
private def opened (g : Guard) : Bool := !g.established && !g.established false

theorem advance_requires_a_prospective_necessary_expense_and_is_capped_at_what_is_needed :
    let late := {demand with
      communicated := event "Zu spät verlangter Vorschuss" holder context.person standard.position 85
      expenditureStillProspectiveWhenRequested := .no}
    let beforeExpense := {standard with incurred := {}}
    let outside := {standard with partOfPerformingThisCare := .no}
    (demand.owed beforeExpense).established ∧ demand.cents beforeExpense = some 1800 ∧
    no (late.owed standard) ∧ no (demand.owed outside) ∧
    opened ({demand with expenditureStillProspectiveWhenRequested := .unknown}.owed beforeExpense) ∧
    no ({demand with expenseRequiredForExecution := .no}.owed beforeExpense) := by decide

theorem earlier_occurrence_is_relevant_even_without_established_legal_outlay :
    let disputedExpense := {standard with legallyOwnOutlay := .unknown}
    let late := {demand with communicated := event "Widersprüchliches Verlangen" holder context.person standard.position 85}
    let change := {late with communicated := {late.communicated with subject := "Anderer Vorgang"}}
    let early := demand.owed disputedExpense
    let chronology := late.owed disputedExpense
    opened disputedExpense.recorded ∧ opened chronology ∧ chronology.gaps.any (·.evidence == .disputed) ∧
    late.cents disputedExpense = none ∧ early.established ∧ no (change.owed disputedExpense) := by decide

theorem recovery_requires_an_incurred_outlay_and_justifiable_necessity_for_this_office :
    let notMade := {standard with incurred := {standard.incurred with qualified := .no}}
    let otherRole := {standard with payment := payment .independentProfessional}
    let earlier := {standard with incurred := event "Andere Tätigkeit" holder "Kurier P14" standard.position 14}
    standard.recoverable.established ∧ standard.cents = some 1800 ∧
    no notMade.recoverable ∧ no otherRole.recoverable ∧ no earlier.recoverable ∧
    no ({standard with couldReasonablyConsiderNecessary := .no}.recoverable) ∧
    opened ({standard with couldReasonablyConsiderNecessary := .unknown}.recoverable) := by decide

theorem proper_insurance_for_either_risk_can_be_an_expense_and_motor_vehicle_insurance_is_excluded :
    let motor := {insured with premiumIsVehicleOwnersLiabilityInsurance := .yes}
    let unsupported := {insured with coversHarmCausedByCaretakerToResident := .no}
    let possibleCarPolicy := {insured with premiumIsVehicleOwnersLiabilityInsurance := .unknown}
    let excluded := {insurancePremium with kind := .insurance motor}
    (insured.qualifies insurancePremium.key).established ∧ (thirdPartyLiability.qualifies insurancePremium.key).established ∧
    {insurancePremium with kind := .insurance insured}.recoverable.established ∧
    no excluded.recoverable ∧ no ((ask excluded).owed excluded) ∧
    no (unsupported.qualifies insurancePremium.key) ∧ opened (possibleCarPolicy.qualifies insurancePremium.key) ∧
    opened ({standard with kind := .insurance insured}.recoverable) ∧
    no ({insured with reasonableInsuranceForThisCare := .no}.qualifies insurancePremium.key) := by decide

theorem own_care_services_in_the_caretakers_occupation_do_not_require_an_external_payment :
    let unrelated := {ownService with kind := .ownOccupationalService "Steuerberatung" .no}
    let uncertain := {ownService with kind := .ownOccupationalService "Steuerberatung" .unknown}
    ownService.recoverable.established ∧ ownService.cents = some 6200 ∧
    no unrelated.recoverable ∧ opened uncertain.recoverable := by decide

theorem travel_uses_the_expert_rate_and_a_vehicle_allowance_is_paid_only_once :
    let rail := byTravel (.ordinary (.scheduledService 2370 2000) .yes)
    let owner := byTravel (.ordinary (.ownOrFreeCar 23 400 .yes) .yes)
    let shared := byTravel (.ordinary (.ownOrFreeCar 23 400 .no) .yes)
    let rental := byTravel (.ordinary (.otherMotorVehicle 23 1300 400) .yes)
    let uncertain := byTravel (.ordinary (.ownOrFreeCar 23 400 .unknown) .yes)
    let significant := byTravel (.exceptional [.higherCosts .yes] 5250 .yes)
    let wrongStop := byTravel (.exceptional [.deviatingDepartureOrReturn .no] 5250 .no)
    rail.cents = some 2000 ∧ owner.cents = some 1366 ∧ shared.cents = some 400 ∧
    rental.cents = some 1366 ∧ uncertain.cents = none ∧ significant.cents = some 5250 ∧
    wrongStop.cents = none ∧ uncertain.recoverable.established := by decide

private def row (id description : String) (r : ExpenseReview) (a : AdvanceDemand := noDemand r) : PackageCase :=
  ⟨"BETREUUNGSAUFWAND-" ++ id,description,r.findings a,some context.asOf,[],[]⟩

def cases : List PackageCase := [
  row "ADVANCE-BEFORE-OUTLAY" "Der benötigte Versand steht noch bevor. Der geltend gemachte Betrag ist höher als der erforderliche Betrag." {standard with incurred := {}} demand,
  row "ADVANCE-AFTER-OUTLAY" "Der nachgewiesene Versand ist vor dem Vorschussverlangen bereits bezahlt." standard
    {demand with
      communicated := event "Spätes Verlangen" holder context.person standard.position 85
      expenditureStillProspectiveWhenRequested := .no},
  row "ADVANCE-CHRONOLOGY-DISPUTED" "Die belegte Ausgabe liegt vor dem Vorschussverlangen. Die Angabe zum noch bevorstehenden Aufwand widerspricht der belegten Reihenfolge. Die rechtliche Kostentragung bleibt offen."
    {standard with legallyOwnOutlay := .unknown}
    {demand with communicated := event "Widersprüchliches Verlangen" holder context.person standard.position 85},
  row "ADVANCE-PURPOSE-OPEN" "Ob der geplante Versand zur Durchführung der übertragenen Angelegenheit notwendig ist, ist ungeklärt." {standard with incurred := {}}
    {demand with expenseRequiredForExecution := .unknown},
  row "ACTUAL-ORDINARY-EXPENSE" "Die beauftragte Sendung zur Betreuung wurde bezahlt. Die Ausgabe durfte für erforderlich gehalten werden." standard,
  row "UNJUSTIFIED-EXPENSE" "Der getätigte Aufwand durfte im konkreten Fall nicht für erforderlich gehalten werden."
    {standard with couldReasonablyConsiderNecessary := .no},
  row "PROFESSIONAL-REGIME-NEEDED" "Die Ausgabe fiel bei nachweislich beruflich geführter Betreuung an. Die Anspruchsgrundlage des VBVG wird gesondert geprüft."
    {standard with payment := payment .independentProfessional},
  row "REASONABLE-INSURANCE-RESIDENT" "Die angemessene Police versichert das Risiko, die betreute Person bei der Amtsführung zu schädigen." {insurancePremium with kind := .insurance insured},
  row "REASONABLE-INSURANCE-CAREGIVER" "Die angemessene Police versichert Ersatzpflichten des Betreuers gegenüber Dritten wegen gerade dieser Betreuung."
    {insurancePremium with kind := .insurance thirdPartyLiability},
  row "VEHICLE-OWNERS-LIABILITY" "Der Beitrag gehört zur Kraftfahrzeughalter-Haftpflichtversicherung."
    {insurancePremium with kind := .insurance {insured with premiumIsVehicleOwnersLiabilityInsurance := .yes}},
  row "OWN-OCCUPATIONAL-SERVICE" "Die persönlich erbrachte und bewertete Hilfe gehört nachweislich zum Beruf des Betreuers." ownService,
  row "OWN-SERVICE-NOT-OCCUPATIONAL" "Der eigene Aufwand gehört im geprüften Fall nicht zum Beruf des Betreuers."
    {ownService with kind := .ownOccupationalService "Steuerberatung" .no},
  row "SCHEDULED-PUBLIC-TRANSPORT" "Im Linienverkehr war die Fahrt teurer als die festgestellte vergleichbare erste Bahnklasse."
    (byTravel (.ordinary (.scheduledService 2370 2000) .yes)),
  row "OWN-VEHICLE-EXPERT-RATE" "Die Fahrstrecke mit eigenem Auto und persönlich getragene Parkgebühr sind belegt."
    (byTravel (.ordinary (.ownOrFreeCar 23 400 .yes) .yes)),
  row "SHARED-VEHICLE-ALLOWANCE-ALREADY-CLAIMED" "Ein Mitfahrer hat die Pauschale für dieselbe Fahrt schon geltend gemacht. Eigene Parkkosten bleiben getrennt."
    (byTravel (.ordinary (.ownOrFreeCar 23 400 .no) .yes)),
  row "OTHER-MOTOR-VEHICLE-CAP" "Bei einem entgeltlich überlassenen Fahrzeug ist der tatsächliche Fahrpreis höher als der Kilometersatz."
    (byTravel (.ordinary (.otherMotorVehicle 23 1300 400) .yes)),
  row "HIGHER-TRAVEL-COSTS-QUALIFIED" "Erhöhte Kosten sind aus besonderen Umständen nötig. Der einschlägige Betrag ist für diese Fahrt festgestellt."
    (byTravel (.exceptional [.higherCosts .yes] 5250 .yes)),
  row "TRAVEL-ALLOWANCE-UNCERTAIN" "Ob die Pauschale für die konkrete Fahrt schon anderweitig geltend gemacht wurde, ist offen."
    (byTravel (.ordinary (.ownOrFreeCar 23 400 .unknown) .yes))
]

end Examples

def package : Package := ⟨"adult-care-expense-basis","Vorschuss, Ersatz und Arten von Betreuungsaufwendungen nach § 1877 Absätze 1–3 BGB",Examples.cases⟩

end GermanLegalLean.BGB.AdultCareExpenseBasis
