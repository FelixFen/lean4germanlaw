import GermanLegalLean.Statutes.BGB.WorkRemuneration

namespace GermanLegalLean.BGB.WorkRemunerationCases

open AvoidanceGrounds (Moment)
open WorkContracts (WorkRef Review)
open WorkAcceptance (Scope Acceptance ActualAcceptance)
open WorkRemuneration
open Std.Time

private def time (day : Day.Ordinal) (second : Fin 86400 := 28000) : Moment :=
  ⟨PlainDate.ofYearMonthDayClip 2026 10 day,second⟩
private def subject : WorkRef := ⟨"Werkvertrag E-51","elektro Klee","Konzertwerk Solms","Neuer Schaltschrank mit Leitungen"⟩
private def review : Review := ⟨subject,time 25,.occurred (time 2),.yes,.yes,.yes⟩
private def scope : Scope := ⟨review,.whole,.unknown⟩
private def part : Scope := ⟨review,.identified "Schaltschrank",.yes⟩
private def fee : Fee := ⟨scope.key,"Werklohn 51/09",.yes,.unknown,.yes,.found 600000⟩
private def partFee : Fee := ⟨part.key,"Gesonderter Werklohn für Schaltschrank",.yes,.yes,.yes,.found 360000⟩
private def actual : ActualAcceptance :=
  ⟨scope.key,"Abnahme 51-E",subject.customer,.occurred (time 18),.yes⟩
private def accepted : Acceptance := .actual actual
private def partAccepted : Acceptance := .actual {actual with key := part.key,id := "Teilabnahme 51-T"}
private def downstream : DownstreamPromise :=
  ⟨scope.key,"Weiterer Werkvertrag SB-92",subject.customer,"Bühne Nord",.occurred (time 4),.yes⟩
private def payment : DownstreamEvent := ⟨scope.key,downstream.id,.occurred (time 14),.yes,.yes,.yes,.found 120000⟩
private def acceptance := {payment with occurred := .occurred (time 15),relatedFeeCents := .found 160000}
private def inquiry : InformationRequest :=
  ⟨scope.key,downstream.id,"Auskunftsfrist 75-A",subject.contractor,subject.customer,.occurred (time 12),
    .found (time 21 0),.yes,.yes,.yes⟩
private def requiredSecurity : Security :=
  ⟨scope.key,downstream.id,"Mängelsicherheit MS-5","Sicherheit Montage S-2",.occurred (time 17),.yes,.yes⟩
private def noSecurity : SecurityRequirement := ⟨scope.key,downstream.id,payment.occurred,.found none,.unknown⟩
private def securityMet : SecurityRequirement :=
  {noSecurity with
    securityGivenByCustomerToThirdForPossibleDefects := .found (some "Mängelsicherheit MS-5")
    equivalent := .found (some requiredSecurity)}
private def securityMissing := {securityMet with equivalent := .found none}
private def accrued := fee.onAcceptance scope accepted
private def withheld : Withholding :=
  ⟨scope.key,fee.id,"Unzureichende Absicherung des konkret bezeichneten Stromkreises",.yes,
    .found 90000,.found 250000,.regularDouble .yes⟩
private def interest : InterestReview := ⟨scope.key,fee.id,.yes,.no⟩
private def unresolved (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

theorem actual_and_partial_acceptance_bind_only_the_relevant_remuneration :
    accrued.guard.established ∧ accrued.payableBy.bind Moment.tick? = (time 18).tick? ∧
    (partFee.onAcceptance part partAccepted).guard.established ∧
    (partFee.onAcceptance part accepted).guard.established false ∧
    ({partFee with partPriceDeterminedSeparately := .no}.onAcceptance part partAccepted).guard.established false ∧
    (fee.onAcceptance {scope with context.asOf := time 17} accepted).guard.established false :=
  by decide

theorem downstream_payment_acceptance_and_unsuccessful_information_have_distinct_triggers :
    let onPayment := fee.accelerated scope downstream (.thirdPaid payment) noSecurity
    let onAcceptance := fee.accelerated scope downstream (.thirdAccepted acceptance .yes)
      {noSecurity with assessedAt := acceptance.occurred}
    let beyondDeadline := fee.accelerated scope downstream (.informationExpired inquiry)
      {noSecurity with assessedAt := .occurred (time 21 0)}
    onPayment.guard.established ∧ onPayment.appliesToFeeCents = some 120000 ∧
    onAcceptance.guard.established ∧ onAcceptance.appliesToFeeCents = some 160000 ∧
    beyondDeadline.guard.established ∧ beyondDeadline.appliesToFeeCents = some 600000 ∧
    (fee.accelerated scope downstream (.thirdPaid {payment with promiseId := "Anderes Herstellungsversprechen"})
      noSecurity).guard.established false ∧
    (fee.accelerated scope downstream (.informationExpired {inquiry with fullyReviewedFailureToProvideInformation := .no})
      {noSecurity with assessedAt := .occurred (time 21 0)}).guard.established false :=
  by decide

theorem matching_security_is_required_and_may_follow_the_downstream_payment :
    let valid := fee.accelerated scope downstream (.thirdPaid payment) securityMet
    let noEquivalent := fee.accelerated scope downstream (.thirdPaid payment) securityMissing
    let unmatched := fee.accelerated scope downstream (.thirdPaid payment)
      {securityMet with equivalent := .found (some {requiredSecurity with identifiedThirdPartySecurity := "Fremde Sicherheit"})}
    let reviewTooEarly := fee.accelerated {scope with context.asOf := time 15} downstream (.thirdPaid payment) securityMet
    valid.guard.established ∧ valid.payableBy.bind Moment.tick? = (time 17).tick? ∧
    noEquivalent.guard.established false ∧ unmatched.guard.established false ∧ reviewTooEarly.guard.established false ∧
    unresolved (fee.accelerated scope downstream (.thirdPaid payment)
      {securityMet with equivalent := .unknown}).guard :=
  by decide

theorem maturity_requires_a_concluded_contract_and_does_not_depend_on_a_numerical_amount :
    let laterScope := {scope with context.concluded := .occurred (time 16)}
    let priorPayment := fee.accelerated laterScope downstream (.thirdPaid payment)
      {noSecurity with assessedAt := .occurred (time 16)}
    let futurePromise := {downstream with agreedAt := .occurred (time 24)}
    let tooEarly := fee.accelerated scope futurePromise (.informationExpired inquiry)
      {noSecurity with assessedAt := .occurred (time 21 0)}
    let unquantified := {fee with amountCents := .unknown}.accelerated scope downstream (.informationExpired inquiry)
      {noSecurity with assessedAt := .occurred (time 21 0)}
    priorPayment.guard.established ∧ priorPayment.payableBy.bind Moment.tick? = (time 16).tick? ∧
    tooEarly.guard.established false ∧ unquantified.guard.established ∧ unquantified.appliesToFeeCents.isNone :=
  by decide

theorem withholding_depends_on_due_payment_and_calculates_only_the_appropriate_outstanding_amount :
    withheld.allowedCents accrued scope = some 180000 ∧
    ({withheld with remainingMatureFeeCents := .found 100000}.allowedCents accrued scope) = some 100000 ∧
    ({withheld with defectRemovalClaimAvailable := .no}.eligible accrued scope).established false ∧
    ({withheld with remainingMatureFeeCents := .found 0}.eligible accrued scope).established false ∧
    ({withheld with measure := .specificallyDetermined (.found 150000) .yes}.allowedCents accrued scope) = some 150000 ∧
    withheld.allowedCents (fee.onAcceptance {scope with context.asOf := time 17} accepted)
      {scope with context.asOf := time 17} = none :=
  by decide

theorem interest_at_acceptance_requires_money_unpaid_and_no_deferral :
    (interest.fromAcceptance fee scope accepted).established ∧
    ({interest with paymentDeferredAtAcceptance := .yes}.fromAcceptance fee scope accepted).established false ∧
    ({interest with stillUnpaidAtAcceptance := .no}.fromAcceptance fee scope accepted).established false ∧
    (interest.fromAcceptance {fee with fixedInMoney := .no} scope accepted).established false ∧
    unresolved ({interest with paymentDeferredAtAcceptance := .unknown}.fromAcceptance fee scope accepted) :=
  by decide

private def finding (id statement source : String) (s : Scope) (g : Guard)
    (when : Option Moment := none) : Branch String :=
  ⟨"work-remuneration-" ++ id,[source],s.subject,statement,g,when.bind Moment.tick?⟩

private def demo (id description : String) (s : Scope) (results : List (Branch String)) : PackageCase :=
  ⟨"work-remuneration-" ++ id,description,results,s.context.asOf.tick?,[],[]⟩

private def ordinary (id description : String) (fee : Fee) (s : Scope) (basis : Acceptance) : PackageCase :=
  let m := fee.onAcceptance s basis
  let source := match s.part with | .whole => paymentSource | .identified _ => partPaymentSource
  demo id description s [finding "ordinary-payability" "Die konkrete Vergütung wird mit Abnahme des bezeichneten Werkgegenstands fällig."
    source s m.guard m.payableBy]

private def accelerated (id description : String) (a : Acceleration) (security : SecurityRequirement)
    (s : Scope := scope) (f : Fee := fee) (p : DownstreamPromise := downstream) : PackageCase :=
  let m := f.accelerated s p a security
  let statement := m.appliesToFeeCents.elim "Die Vergütung wird spätestens zum festgestellten Zeitpunkt fällig. Der Betrag bleibt offen."
    (fun amount => s!"Die werkvertragliche Vergütung von {amount} Cent wird spätestens zum festgestellten Zeitpunkt fällig.")
  demo id description s [
    finding "accelerated-payability" statement a.source s m.guard m.payableBy,
    finding "security" "Geprüft wird die zur konkreten Beschleunigungsfrage einschlägige Mängelsicherheit."
      securitySource s (security.met p s a) m.payableBy]

private def retention (id description : String) (w : Withholding) : PackageCase :=
  let amount := w.allowedCents accrued scope
  let assertion := amount.elim "Der angemessene Einbehalt ist noch nicht beziffert."
    (fun n => s!"Der bezifferte Einbehalt beträgt {n} Cent.")
  let regular := match w.measure with | .regularDouble evidence => evidence | _ => .no
  demo id description scope [
    finding "right-to-withhold" "Der Besteller kann einen angemessenen Teil der fälligen Vergütung zurückhalten."
      withheldSource scope (w.eligible accrued scope),
    finding "regular-double-cost" assertion doubleCostSource scope (.all [w.eligible accrued scope,
      .fact "Die gesetzliche Regelbewertung mit doppelten erforderlichen Mängelbeseitigungskosten ist einschlägig"
        regular [doubleCostSource],
      match amount with
      | some _ => .top
      | none => .fact "Der angemessene Teil ist angesichts der offenen Vergütung und der Beseitigungskosten beziffert"
          .unknown [doubleCostSource]])]

private def interestCase (id description : String) (x : InterestReview) : PackageCase :=
  demo id description scope [
    finding "interest-from-acceptance" "Die Verzinsung der offenen Geldvergütung setzt mit Abnahme ein."
      interestSource scope (x.fromAcceptance fee scope accepted) accepted.at?]

def package : Package := ⟨"work-remuneration","Fälligkeit, Mängeleinbehalt und Verzinsung des Werklohns (§ 641 BGB)",[
  ordinary "accepted" "Das Werk wurde mit einem zugeordneten Abnahmeprotokoll abgenommen." fee scope accepted,
  ordinary "not-yet-accepted" "Die nachgewiesene Abnahme liegt nach dem gegenwärtigen Bewertungszeitpunkt."
    fee {scope with context.asOf := time 17} accepted,
  ordinary "individual-priced-part" "Eine Teilabnahme ist gesondert vereinbart und der Werklohn für den Schaltschrank festgelegt."
    partFee part partAccepted,
  ordinary "price-not-separately-set" "Der abgenommene Teil wurde im Vertrag ohne gesondert bestimmte Vergütung vereinbart."
    {partFee with partPriceDeterminedSeparately := .no} part partAccepted,
  accelerated "third-party-payment" "Der Dritte zahlt an den Besteller für gerade dieses versprochene Werk. Der Werklohnumfang ist zugeordnet."
    (.thirdPaid payment) noSecurity,
  accelerated "third-payment-for-another-order" "Die zugrunde gelegte Zahlung betrifft ein anderes Herstellungsversprechen."
    (.thirdPaid {payment with promiseId := "Nicht zugeordneter Auftrag"}) noSecurity,
  accelerated "payment-before-work-contract" "Die Zahlung des Dritten liegt vor dem Vertragsschluss mit dem Unternehmer. Der Werklohn kann erst mit seiner Begründung fällig werden."
    (.thirdPaid payment) {noSecurity with assessedAt := .occurred (time 16)} {scope with context.concluded := .occurred (time 16)},
  accelerated "third-party-acceptance" "Das Werk gilt im Verhältnis zwischen Besteller und Drittem als angenommen. Der Umfang steht fest."
    (.thirdAccepted acceptance .yes) {noSecurity with assessedAt := acceptance.occurred},
  accelerated "not-accepted-by-third" "Eine tatsächliche oder fiktive Abnahme durch den Dritten ist ausdrücklich verneint."
    (.thirdAccepted acceptance .no) {noSecurity with assessedAt := acceptance.occurred},
  accelerated "information-expired" "Die zugeordnete Auskunftsfrist ist angemessen und ohne ausreichende Antwort abgelaufen."
    (.informationExpired inquiry) {noSecurity with assessedAt := .occurred (time 21 0)},
  accelerated "requested-information-provided" "Die Werklohnakte belegt rechtzeitige Antwort auf das Auskunftsverlangen."
    (.informationExpired {inquiry with fullyReviewedFailureToProvideInformation := .no})
    {noSecurity with assessedAt := .occurred (time 21 0)},
  accelerated "request-before-downstream-promise" "Die Auskunft soll ein Versprechen betreffen, das erst nach dem abgelaufenen Auskunftszeitraum begründet wurde."
    (.informationExpired inquiry) {noSecurity with assessedAt := .occurred (time 21 0)}
    scope fee {downstream with agreedAt := .occurred (time 24)},
  accelerated "information-expired-amount-unquantified" "Die erfolglose Auskunftsfrist ist belegt. Die Vergütung ist dem Werk zugeordnet und ihre genaue Höhe noch nicht beziffert."
    (.informationExpired inquiry) {noSecurity with assessedAt := .occurred (time 21 0)}
    scope {fee with amountCents := .unknown},
  accelerated "matching-security-after-trigger" "Die zugeschnittene Sicherheit wird nach dem vergütungsrelevanten Vorgang geleistet."
    (.thirdPaid payment) securityMet,
  accelerated "upstream-security-missing" "Der Besteller hat für Mängel Sicherheit geleistet. Die entsprechende Sicherheit des Unternehmers fehlt."
    (.thirdPaid payment) securityMissing,
  accelerated "upstream-security-open" "Die Bestellersicherheit ist belegt. Ob ihr eine gleichwertige Sicherheit des Unternehmers entspricht, bleibt offen."
    (.thirdPaid payment) {securityMet with equivalent := .unknown},
  retention "double-necessary-repair-costs" "Für den Mangel bestehen Abhilfeanspruch und fällige Restvergütung. Der Regelbetrag ist einschlägig." withheld,
  retention "remaining-fee-caps-retention" "Die offene Vergütung ist niedriger als das Doppelte der notwendigen Mängelbeseitigungskosten."
    {withheld with remainingMatureFeeCents := .found 100000},
  retention "defect-removal-right-absent" "Der Besteller kann Beseitigung gerade dieses Mangels nachweislich nicht verlangen."
    {withheld with defectRemovalClaimAvailable := .no},
  retention "fee-already-fully-paid" "Die gesamte Vergütung ist bezahlt. Eine Einrede gegen die Zahlung wirkt nur auf einen offenen Betrag."
    {withheld with remainingMatureFeeCents := .found 0},
  interestCase "accrues-on-acceptance" "Die Geldvergütung ist bei Abnahme offen und nachweislich nicht gestundet." interest,
  interestCase "no-interest-on-deferred-fee" "Bei der Abnahme liegt eine Stundung dieser Vergütung vor."
    {interest with paymentDeferredAtAcceptance := .yes}
]⟩

end GermanLegalLean.BGB.WorkRemunerationCases
