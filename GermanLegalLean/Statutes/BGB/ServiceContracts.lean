import GermanLegalLean.Statutes.BGB.AvoidanceGrounds
import GermanLegalLean.Statutes.BGB.Obligations

namespace GermanLegalLean.BGB.ServiceContracts

open AvoidanceGrounds (Moment Observation)
open Obligations (Datum)

abbrev servicesSource := "bgb.611.1.1.promised-services-owed"
abbrev payerSource := "bgb.611.1.1.other-party-owes-agreed-remuneration"
abbrev anyServiceSource := "bgb.611.2.1.services-of-any-kind"
abbrev impliedSource := "bgb.612.1.1.deemed-remuneration-if-objectively-expected"
abbrev tariffSource := "bgb.612.2.1.applicable-tariff-determines-unagreed-amount"
abbrev usualSource := "bgb.612.2.1.usual-pay-in-absence-of-an-applicable-tariff"
abbrev personalSource := "bgb.613.1.service-provider-personally-obliged-in-doubt"
abbrev assignmentSource := "bgb.613.2.service-claim-nontransferable-in-doubt"

private def premise (source label : String) (value : Evidence) : Guard := .fact label value [source]
private def missing (source label : String) : Guard := premise source label .unknown

structure ServiceRef where
  agreement : String
  provider : String
  recipient : String
  service : String
  deriving Repr, BEq

def ServiceRef.subject (r : ServiceRef) : String := r.agreement ++ " · " ++ r.service

structure ServiceAgreement where
  ref : ServiceRef
  asOf : Moment
  concluded : Observation
  contractBetweenTheseParties : Evidence := .unknown
  ordinaryServiceContractRegimeApplies : Evidence := .unknown
  pinnedSectionApplicable : Evidence := .unknown
  deriving Repr

def ServiceAgreement.scope (a : ServiceAgreement) (source : String) : Guard := .all [
  .check "Dienstvertrag, dienstverpflichtete Person, Dienstberechtigter und Dienst sind bezeichnet"
    (!a.ref.agreement.isEmpty && !a.ref.provider.isEmpty && !a.ref.recipient.isEmpty && !a.ref.service.isEmpty &&
      a.ref.provider != a.ref.recipient),
  a.concluded.seen a.asOf "Der konkrete Dienstvertrag ist geschlossen" [source],
  premise source "Der Vertrag wurde zwischen genau diesen Beteiligten geschlossen" a.contractBetweenTheseParties,
  premise source "Für diese Rechtsfrage gilt das Dienstvertragsrecht" a.ordinaryServiceContractRegimeApplies,
  premise source "Für den beurteilten Vertrag ist der gepinnte Normenstand einschlägig" a.pinnedSectionApplicable]

def ServiceAgreement.inCase (a : ServiceAgreement) (ref : ServiceRef) (source : String) (facts : Guard) : Guard :=
  if ref == a.ref then .all [a.scope source,facts]
  else missing source "Befund ist für denselben Dienstvertrag und die konkret bezeichnete Dienstleistung erhoben"

structure Promise where
  ref : ServiceRef
  promisedBy : String
  beneficiary : String
  item : String
  legallyClassifiedAsProvisionOfService : Evidence := .unknown
  providerActuallyPromisedThisService : Evidence := .unknown
  deriving Repr

def Promise.assignsService (p : Promise) (a : ServiceAgreement) (src : String) : Guard := .all [
  .check "Der Inhalt des Leistungsversprechens betrifft den bezeichneten Dienst zwischen diesen Beteiligten"
    (p.ref == a.ref && p.promisedBy == a.ref.provider && p.beneficiary == a.ref.recipient &&
      p.item == a.ref.service && !p.item.isEmpty),
  premise src "Die vereinbarte Tätigkeit ist als Dienstleistung rechtlich eingeordnet"
    p.legallyClassifiedAsProvisionOfService]

def Promise.serviceOwed (p : Promise) (a : ServiceAgreement) : Guard := .all [
  a.scope servicesSource,p.assignsService a servicesSource,
  premise servicesSource "Die dienstverpflichtete Person hat den bezeichneten Dienst zugesagt" p.providerActuallyPromisedThisService]

def Promise.typeCanBeSubject (p : Promise) (a : ServiceAgreement) : Guard := .all [
  p.assignsService a anyServiceSource,
  premise anyServiceSource "Für die konkrete Einordnung gilt der gepinnte Normenstand" a.pinnedSectionApplicable]

inductive AmountTerm where
  | agreed (cents : Datum Nat) (legallyDeterminedForThisService : Evidence)
  | notDetermined (amountLeftOpen : Evidence)
  | unknown | disputed
  deriving Repr

def AmountTerm.missingFromAgreement (amount : AmountTerm) (source : String) : Guard :=
  match amount with
  | .agreed _ .yes => .bottom
  | .notDetermined full => premise source "Die Parteien haben die Höhe der Vergütung rechtlich offengelassen" full
  | .disputed | .agreed _ .disputed => premise source "Ob die Vergütungshöhe bestimmt ist, ist streitig" .disputed
  | _ => missing source "Feststellung dazu, ob die Höhe vereinbart ist"

inductive FeeAgreement where
  | express (id : String) (amount : AmountTerm) (effectiveForTheseServices : Evidence)
  | noExpressTerm (absenceOfExpressTerm : Evidence)
  | gratuitous (validSeparateAgreement : Evidence)
  | unknown | disputed
  deriving Repr

structure FeeExpectation where
  ref : ServiceRef
  occasion : String
  onlyExpectedAgainstPaymentInTheseCircumstances : Evidence := .unknown
  deriving Repr

def FeeExpectation.applies (e : FeeExpectation) (a : ServiceAgreement) : Guard :=
  if e.ref != a.ref || e.occasion.isEmpty then missing impliedSource "Der Vergütungserwartung zugrunde liegende Dienst und seine Umstände"
  else premise impliedSource "Unter den bezeichneten Umständen ist dieser Dienst rechtlich nur gegen Vergütung zu erwarten"
    e.onlyExpectedAgainstPaymentInTheseCircumstances

inductive TariffReview where
  | applicable (authority : String) (cents : Datum Nat) (appliesToThisService : Evidence)
  | absent (noTariffApplies : Evidence)
  | unknown | disputed
  deriving Repr

structure FeeReview where
  ref : ServiceRef
  payer : String
  payee : String
  term : FeeAgreement
  expectation : Option FeeExpectation := none
  amountWhenImplied : AmountTerm := .unknown
  tariff : TariffReview := .unknown
  customaryAmountCents : Datum Nat := .unknown
  customaryAmountMatchesThisService : Evidence := .unknown
  deriving Repr

def FeeReview.scope (f : FeeReview) (a : ServiceAgreement) (source : String) : Guard := a.inCase f.ref source
  (.check "Vergütung betrifft dieselben Leistungen und den richtigen Zahlungspflichtigen"
    (f.payer == a.ref.recipient && f.payee == a.ref.provider))

def FeeReview.expressOwed (f : FeeReview) (a : ServiceAgreement) : Guard := .all [f.scope a payerSource,
  match f.term with
  | .express id _ effective => .all [.check "Vergütungsabrede ist bezeichnet" !id.isEmpty,
      premise payerSource "Diese Vergütungsabrede ist für die konkret bezeichneten Dienste wirksam getroffen" effective]
  | .gratuitous .yes | .noExpressTerm .yes => .bottom
  | .disputed | .gratuitous .disputed | .noExpressTerm .disputed => premise payerSource "Vergütungsabrede ist streitig" .disputed
  | _ => missing payerSource "Ob für die Dienste eine ausdrückliche Vergütungsabrede geschlossen wurde"]

def FeeReview.implied (f : FeeReview) (a : ServiceAgreement) : Guard := .all [f.scope a impliedSource,
  match f.term with
  | .noExpressTerm full => premise impliedSource "Eine ausdrückliche Vergütungs- oder Unentgeltlichkeitsabrede fehlt nach Prüfung" full
  | .express _ _ .yes | .gratuitous .yes => .bottom
  | .disputed | .gratuitous .disputed | .express _ _ .disputed => premise impliedSource "Die Vergütungsabrede ist streitig" .disputed
  | _ => missing impliedSource "Ob bereits eine ausdrücklich einschlägige Abrede vorliegt",
  match f.expectation with
  | some e => e.applies a
  | none => missing impliedSource "Vergütungserwartung für die konkrete Leistung und ihre Umstände"]

def FeeReview.amountIsOpenForSubstitution (f : FeeReview) (a : ServiceAgreement) (source : String) : Guard :=
  match f.term with
  | .express _ amount _ => .all [f.expressOwed a,amount.missingFromAgreement source]
  | .noExpressTerm .yes => .all [f.implied a,f.amountWhenImplied.missingFromAgreement source]
  | .gratuitous .yes => .bottom
  | .disputed => premise source "Vergütungsvereinbarung und Höhe sind streitig" .disputed
  | _ => missing source "Vergütungshöhe im konkreten Dienstvertrag festgestellt oder offengelassen"

def FeeReview.byTariff (f : FeeReview) (a : ServiceAgreement) : Guard := .all [
  f.amountIsOpenForSubstitution a tariffSource,
  match f.tariff with
  | .applicable authority amount applies => .all [.check "Die maßgebliche Taxe ist bezeichnet" !authority.isEmpty,
      premise tariffSource "Die Taxe erfasst genau diese Leistung im einschlägigen Zeitraum" applies,
      amount.checked "Nachgewiesene taxmäßige Vergütung" [tariffSource] (fun n => premise tariffSource s!"In der Taxe sind {n} Cent ermittelt" .yes)]
  | .absent .yes => .bottom
  | .disputed => premise tariffSource "Bestehen einer einschlägigen Taxe ist streitig" .disputed
  | _ => missing tariffSource "Rechtlich einschlägige Taxe und bestimmbarer Betrag für den Dienst"]

def FeeReview.byCustom (f : FeeReview) (a : ServiceAgreement) : Guard := .all [
  f.amountIsOpenForSubstitution a usualSource,
  match f.tariff with
  | .absent completed => premise usualSource "Das Fehlen einer einschlägigen Taxe ist für diesen Dienst festgestellt" completed
  | .applicable _ _ .yes => .bottom
  | .disputed | .applicable _ _ .disputed => premise usualSource "Bestehen einer einschlägigen Taxe ist streitig" .disputed
  | _ => missing usualSource "Ob eine einschlägige Taxe besteht",
  premise usualSource "Der ermittelte übliche Betrag betrifft dieselbe Art und denselben Umfang der Dienste"
    f.customaryAmountMatchesThisService,
  f.customaryAmountCents.checked "Übliche Vergütung in Cent" [usualSource] (fun n => premise usualSource s!"Als üblicher Betrag sind {n} Cent ermittelt" .yes)]

inductive FeeAmount where
  | express (cents : Nat) | implied (cents : Nat) | byTariff (cents : Nat) | byCustom (cents : Nat)
  deriving Repr, BEq, DecidableEq

def FeeReview.amount (f : FeeReview) (a : ServiceAgreement) : Option FeeAmount :=
  match f.term,f.amountWhenImplied,f.tariff with
  | .express _ (.agreed (.found cents) .yes) _, _, _ =>
    if (f.expressOwed a).established then some (.express cents) else none
  | .noExpressTerm .yes, .agreed (.found cents) .yes, _ =>
    if (f.implied a).established then some (.implied cents) else none
  | _, _, .applicable _ (.found cents) .yes =>
    if (f.byTariff a).established then some (.byTariff cents) else none
  | _, _, .absent .yes =>
    if (f.byCustom a).established then f.customaryAmountCents.value?.map .byCustom else none
  | _, _, _ => none

inductive DefaultQuestion where
  | genuineDoubtAfterInterpretation (doubtPersistsAfterLegalInterpretation : Evidence)
  | otherwiseDetermined (identifiedArrangement : String) (determinationEstablished : Evidence)
  | unknown | disputed
  deriving Repr

def DefaultQuestion.applies (d : DefaultQuestion) (src question : String) : Guard :=
  match d with
  | .genuineDoubtAfterInterpretation reviewed => premise src (question ++ " bleibt nach einschlägiger Auslegung zweifelhaft") reviewed
  | .otherwiseDetermined id .yes => if id.isEmpty then missing src (question ++ " und die konkret festgestellte abweichende Bestimmung") else .bottom
  | .disputed | .otherwiseDetermined _ .disputed => premise src (question ++ " ist streitig") .disputed
  | _ => missing src (question ++ " und Stand der rechtlichen Auslegung")

structure PerformanceDefault where
  ref : ServiceRef
  underlyingPromise : Promise
  question : DefaultQuestion := .unknown
  deriving Repr

def PerformanceDefault.personal (d : PerformanceDefault) (a : ServiceAgreement) : Guard := a.inCase d.ref personalSource
  (.all [d.underlyingPromise.serviceOwed a,
    d.question.applies personalSource "Persönliche Erbringung des Dienstes"])

structure AssignmentDefault where
  ref : ServiceRef
  claimId : String
  claimant : String
  proposedAssignee : String
  claimIsForTheServices : Evidence := .unknown
  question : DefaultQuestion := .unknown
  deriving Repr

def AssignmentDefault.nontransferable (d : AssignmentDefault) (a : ServiceAgreement) : Guard := a.inCase d.ref assignmentSource
  (.all [.check "Der bezeichnete Dienstanspruch und der beabsichtigte Erwerber sind zugeordnet"
      (!d.claimId.isEmpty && d.claimant == a.ref.recipient && !d.proposedAssignee.isEmpty && d.proposedAssignee != d.claimant),
    premise assignmentSource "Der konkret bezeichnete Anspruch ist auf die Dienste selbst gerichtet" d.claimIsForTheServices,
    d.question.applies assignmentSource "Übertragbarkeit des Dienstanspruchs"])

private def record (id description : String) (a : ServiceAgreement) (sources : List String) (check : Guard) : Branch String :=
  ⟨"service-contract-" ++ id,sources,a.ref.subject,description,check,if check.established then a.asOf.tick? else none⟩

def Promise.findings (p : Promise) (a : ServiceAgreement) : List (Branch String) :=
  [record "promised-service-must-be-provided" "Die dienstverpflichtete Person schuldet die konkret versprochenen Dienste."
      a [servicesSource] (p.serviceOwed a),
   record "eligible-type-of-service" "Die eingeordnete Dienstleistung kann Gegenstand eines Dienstvertrags sein."
      a [anyServiceSource] (p.typeCanBeSubject a)]

def FeeReview.findings (f : FeeReview) (a : ServiceAgreement) : List (Branch String) :=
  let byTariff := match f.tariff with
    | .applicable _ (.found n) _ => s!"Die taxmäßige Vergütung für den geprüften Dienst beträgt {n} Cent."
    | _ => "Der für die bestimmte Dienstleistung maßgebliche Taxenbetrag ist zu prüfen."
  let byCustom := match f.customaryAmountCents with
    | .found n => s!"Die übliche Vergütung für den geprüften Dienst beträgt {n} Cent."
    | _ => "Der für die bestimmte Dienstleistung übliche Betrag ist zu prüfen."
  [record "recipient-owes-agreed-pay" "Der Dienstberechtigte schuldet die für den versprochenen Dienst vereinbarte Vergütung."
      a [payerSource] (.any [f.expressOwed a,f.implied a]),
   record "pay-deemed-agreed-from-circumstances" "Die Vergütung für den Dienst gilt nach den festgestellten Umständen als stillschweigend vereinbart."
      a [impliedSource] (f.implied a),
   record "tariff-sets-unagreed-amount" byTariff a [tariffSource] (f.byTariff a),
   record "customary-amount-without-tariff" byCustom a [usualSource] (f.byCustom a)]

def PerformanceDefault.finding (d : PerformanceDefault) (a : ServiceAgreement) : Branch String :=
  record "doubt-means-personal-performance" "Im nach Auslegung verbleibenden Zweifel sind diese Dienste persönlich zu erbringen."
    a [personalSource] (d.personal a)

def AssignmentDefault.finding (d : AssignmentDefault) (a : ServiceAgreement) : Branch String :=
  record "service-claim-nontransferable-in-doubt" "Der Anspruch auf die konkret bezeichneten Dienste ist im nach Auslegung verbleibenden Zweifel nicht übertragbar."
    a [assignmentSource] (d.nontransferable a)

namespace Examples

open Std.Time

private def day (d : Day.Ordinal) : Moment := ⟨PlainDate.ofYearMonthDayClip 2027 8 d, 0⟩
private def key : ServiceRef := ⟨"Dienstvertrag T8","Leonie","Carla","Drei Stunden Unterricht in Fotografie"⟩
private def a : ServiceAgreement := ⟨key,day 18,.occurred (day 2),.yes,.yes,.yes⟩
private def lesson : Promise := ⟨key,key.provider,key.recipient,key.service,.yes,.yes⟩
private def expecting : FeeExpectation := ⟨key,"Unterricht bei gewerblich angebotenen Kursstunden",.yes⟩
private def amountUnknown : FeeReview := {
  ref := key
  payer := key.recipient
  payee := key.provider
  term := .noExpressTerm .yes
  expectation := some expecting
  amountWhenImplied := .notDetermined .yes
  customaryAmountCents := .found 9500
  customaryAmountMatchesThisService := .yes
}
private def priced : FeeReview := {amountUnknown with term := .express "Abrede über das Honorar" (.agreed (.found 8800) .yes) .yes}
private def tariff : FeeReview := {amountUnknown with tariff := .applicable "Fiktive einschlägige Taxe T81" (.found 10200) .yes}
private def customary : FeeReview := {amountUnknown with tariff := .absent .yes}
private def self : PerformanceDefault := ⟨key,lesson,.genuineDoubtAfterInterpretation .yes⟩
private def noTransfer : AssignmentDefault := ⟨key,"Anspruch auf Unterricht A8",key.recipient,"Milan",.yes,.genuineDoubtAfterInterpretation .yes⟩
private def openBy (g : Guard) : Bool := !g.established && !g.established false

set_option maxHeartbeats 9000000
set_option maxRecDepth 8192

theorem promised_and_possible_are_distinct_questions :
  (lesson.typeCanBeSubject a).established = true ∧ (lesson.serviceOwed a).established = true ∧
  (lesson.typeCanBeSubject {a with concluded := .absent}).established = true ∧
  (lesson.serviceOwed {a with concluded := .absent}).established false = true ∧
  ({lesson with providerActuallyPromisedThisService := .no}.serviceOwed a).established false = true := by decide

theorem agreed_payment_and_hypothetical_pay_require_different_facts :
  (priced.expressOwed a).established = true ∧ (priced.implied a).established false = true ∧
  (amountUnknown.implied a).established = true ∧
  ({amountUnknown with expectation := some {expecting with onlyExpectedAgainstPaymentInTheseCircumstances := .no}}.implied a).established false = true ∧
  openBy ({amountUnknown with expectation := none}.implied a) = true ∧
  ({amountUnknown with term := .gratuitous .yes}.implied a).established false = true := by decide

theorem known_amount_wins_and_only_a_certified_applicable_tariff_displaces_custom :
  priced.amount a = some (.express 8800) ∧
  ({priced with tariff := tariff.tariff}.byTariff a).established false = true ∧
  tariff.amount a = some (.byTariff 10200) ∧ (tariff.byCustom a).established false = true ∧
  customary.amount a = some (.byCustom 9500) ∧
  ({customary with amountWhenImplied := .unknown}.amount a) = none ∧
  amountUnknown.amount a = none ∧ openBy (amountUnknown.byCustom a) = true := by decide

theorem remaining_doubt_is_distinct_from_an_unexamined_case_on_each_question :
  (self.personal a).established = true ∧ (noTransfer.nontransferable a).established = true ∧
  ({self with question := .otherwiseDetermined "Vertraglich zugelassener Ersatzdozent" .yes}.personal a).established false = true ∧
  ({self with underlyingPromise := {lesson with providerActuallyPromisedThisService := .no}}.personal a).established false = true ∧
  openBy ({self with question := .unknown}.personal a) = true ∧
  ({noTransfer with claimIsForTheServices := .no}.nontransferable a).established false = true ∧
  openBy ({noTransfer with question := .unknown}.nontransferable a) = true := by decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"service-contract-" ++ id,description,findings,a.asOf.tick?,[],[]⟩

def cases : List PackageCase := [
  demo "identified-lessons-promised" "Die Dozentin hat die bezeichneten Fotografie-Kursstunden zugesagt." (lesson.findings a),
  demo "eligible-service-without-concluded-contract" "Die geplante Tätigkeit ist als Dienst eingeordnet. Ein Vertrag ist ausdrücklich noch nicht geschlossen."
    (lesson.findings {a with concluded := .absent}),
  demo "specified-remuneration" "Die Vertragsparteien haben für die Kursstunden 88 Euro vereinbart." (priced.findings a),
  demo "expectation-of-payment" "Nach den belegten Umständen ist die gewerblich angebotene Dienstleistung nur gegen Vergütung zu erwarten. Die eingehend geprüfte Akte enthält keine ausdrückliche Abrede dazu."
    (amountUnknown.findings a),
  demo "gratuitous-term" "Die Akte belegt eine besondere wirksame Vereinbarung über Unentgeltlichkeit für genau diese Leistung."
    ({amountUnknown with term := .gratuitous .yes}.findings a),
  demo "expectation-left-open" "Die Umstände, aus denen eine Vergütungserwartung folgen könnte, sind noch nicht festgestellt."
    ({amountUnknown with expectation := none}.findings a),
  demo "tariff-determines-amount" "Bei bestehender Vergütungspflicht fehlt die Bestimmung der Höhe. Die fiktive einschlägige Taxe ergibt 102 Euro."
    (tariff.findings a),
  demo "no-tariff-and-customary-pay" "Eine einschlägige Taxe fehlt erwiesenermaßen. Für den konkreten Dienst sind 95 Euro als üblicher Betrag festgestellt."
    (customary.findings a),
  demo "amount-arrangement-unresolved" "Ob eine Vergütungshöhe bereits festgelegt ist, bleibt offen. Eine Taxe ist nachgewiesen."
    ({tariff with amountWhenImplied := .unknown}.findings a),
  demo "legal-doubt-about-provider-and-assignment" "Nach der rechtlichen Auslegung verbleiben für die persönliche Dienstleistung und die Übertragbarkeit dieses Dienstanspruchs jeweils Zweifel."
    [self.finding a,noTransfer.finding a],
  demo "permitted-substitute-and-unexamined-assignability" "Die Auslegung erlaubt einen Ersatzdozenten. Zur Übertragbarkeit fehlt die rechtliche Auswertung."
    [{self with question := .otherwiseDetermined "Vertraglich zugelassener Ersatzdozent" .yes}.finding a,
     {noTransfer with question := .unknown}.finding a],
  demo "no-obligation-for-this-service" "Trotz eines bestehenden Dienstvertrags ist die konkret bezeichnete Zusatzleistung ausdrücklich nicht versprochen."
    [{self with underlyingPromise := {lesson with providerActuallyPromisedThisService := .no}}.finding a],
  demo "claim-for-pay-instead-of-services" "Die angegebene Forderung ist ein Vergütungsanspruch. Der Zweig zur Übertragbarkeit eines Anspruchs auf Dienste ist dafür geprüft."
    [{noTransfer with claimIsForTheServices := .no}.finding a]]

end Examples

def package : Package := ⟨"service-contracts", "Dienste, Vergütung und persönliche Leistung nach §§ 611, 612 und 613 BGB", Examples.cases⟩

end GermanLegalLean.BGB.ServiceContracts
