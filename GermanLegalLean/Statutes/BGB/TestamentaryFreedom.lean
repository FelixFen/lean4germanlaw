import GermanLegalLean.Statutes.BGB.InheritanceContractChallenge

namespace GermanLegalLean.BGB.TestamentaryFreedom

open InheritanceContractDispositions (ReviewedContract)
open PerformanceBreach (Occurrence)
open TestamentaryDesignations (Evaluation)

abbrev nullitySource := "bgb.2302.1.void-agreement-to-make-maintain-revoke-or-refrain-from-a-testamentary-disposition"

private def fact (label : String) (e : Evidence) : Guard := .fact label e [nullitySource]
private def gap (label : String) : Guard := fact label .unknown
private def emit (id subject outcome : String) (guard : Guard) (time : Option Tick := none) : Branch String :=
  ⟨id,[nullitySource],subject,outcome,guard,if guard.established then time else none⟩

structure AgreementInstrument where
  review : Evaluation
  agreement : String
  original : String
  first : String
  second : String
  formation : Occurrence
  otherwiseAgreedWithThisLegalContent : Evidence := .unknown
  deriving Repr

def AgreementInstrument.bound (i : AgreementInstrument) : Guard := .all [
  i.review.guard,
  .check "Verpflichtungsvertrag, Urkunde, beteiligte Personen und der Abschluss sind einzeln bezeichnet"
    (!i.agreement.isEmpty && !i.original.isEmpty && !i.formation.name.isEmpty && !i.first.isEmpty &&
      !i.second.isEmpty && i.first != i.second),
  i.formation.observed i.review.asOf "Abschluss der konkret bezeichneten Vereinbarung" [nullitySource],
  fact "Der konkret geprüfte Vertragsinhalt wurde nach den außerhalb dieser Nichtigkeitsfrage geltenden Regeln vereinbart"
    i.otherwiseAgreedWithThisLegalContent]

structure Part where
  caseId : String
  agreement : String
  original : String
  formation : String
  clause : String
  legalScope : String
  deriving BEq, Repr

def Part.bound (p : Part) (i : AgreementInstrument) : Guard :=
  .check "Der rechtlich abgegrenzte Inhalt gehört zur bezeichneten Fallakte und demselben konkreten Abschluss"
    (p.caseId == i.review.caseId && p.agreement == i.agreement && p.original == i.original &&
      p.formation == i.formation.name && !p.clause.isEmpty && !p.legalScope.isEmpty)

inductive Action where
  | make | refrainFromMaking | revoke | refrainFromRevoking
  deriving BEq, Repr

def Action.description : Action → String
  | .make => "eine Verfügung von Todes wegen zu errichten"
  | .refrainFromMaking => "eine Verfügung von Todes wegen nicht zu errichten"
  | .revoke => "eine Verfügung von Todes wegen aufzuheben"
  | .refrainFromRevoking => "eine Verfügung von Todes wegen nicht aufzuheben"

structure Undertaking where
  part : Part
  promisingParty : String
  otherContractingParty : String
  testamentaryAct : String
  intendedAction : Action
  thereIsAPositiveContractualDutyToActOrRefrain : Evidence := .unknown
  concernsADispositionOnDeath : Evidence := .unknown
  deriving Repr

def Undertaking.bindingObligation (u : Undertaking) (i : AgreementInstrument) : Guard := .all [
  i.bound,u.part.bound i,
  .check "Die zu verpflichtende Person und die andere Seite sind die konkret bezeichneten Vertragsparteien"
    (((u.promisingParty == i.first && u.otherContractingParty == i.second) ||
      (u.promisingParty == i.second && u.otherContractingParty == i.first)) && !u.testamentaryAct.isEmpty),
  fact ("Die konkrete Vereinbarung soll die bezeichnete Person rechtlich verpflichten, " ++ u.intendedAction.description)
    u.thereIsAPositiveContractualDutyToActOrRefrain,
  fact "Die bezeichnete Verpflichtung betrifft rechtlich eine Verfügung von Todes wegen"
    u.concernsADispositionOnDeath]

def Undertaking.voidAgreement (u : Undertaking) (i : AgreementInstrument) : Guard := u.bindingObligation i

structure ActualDisposition where
  part : Part
  evaluated : ReviewedContract
  disposition : InheritanceContractDispositions.Disposition
  scopeDoesNotAlsoCreateAFutureTestamentaryDuty : Evidence := .unknown
  deriving Repr

def ActualDisposition.alreadyMade (a : ActualDisposition) (i : AgreementInstrument) : Guard :=
  let c := a.evaluated.document
  .all [i.bound,a.part.bound i,
    .check "Die bereits getroffene Verfügung gehört zu dieser Erbvertragsurkunde, den Parteien und demselben Abschluss"
      (c.caseId == i.review.caseId && c.id == i.agreement && c.asOf == i.review.asOf &&
        c.concluded.name == i.formation.name && c.concluded.atTime == i.formation.atTime &&
        ((c.first.person == i.first && c.second.person == i.second) ||
         (c.first.person == i.second && c.second.person == i.first)) &&
        a.disposition.clause == a.part.clause),
    a.disposition.contractual a.evaluated nullitySource]

def ActualDisposition.outsideSeparateUndertaking (a : ActualDisposition) (i : AgreementInstrument) : Guard := .all [
  a.alreadyMade i,
  fact "Der rechtlich abgegrenzte Inhalt der getroffenen Verfügung begründet keine zusätzliche Verpflichtung zu einem künftigen Testierakt"
    a.scopeDoesNotAlsoCreateAFutureTestamentaryDuty]

inductive ClassifiedContent where
  | promised (u : Undertaking)
  | alreadyMade (a : ActualDisposition)
  | nonbinding (part : Part) (establishedAbsenceOfALegalDuty : Evidence)
  | unknown (part : Part)
  | disputed (part : Part)
  deriving Repr

def ClassifiedContent.part : ClassifiedContent → Part
  | .promised u => u.part
  | .alreadyMade a => a.part
  | .nonbinding p _ | .unknown p | .disputed p => p

def ClassifiedContent.voidForThisClause (c : ClassifiedContent) (i : AgreementInstrument) : Guard :=
  match c with
  | .promised u => u.voidAgreement i
  | .alreadyMade a =>
    if (a.outsideSeparateUndertaking i).established then
      .deny (a.outsideSeparateUndertaking i)
    else if (a.outsideSeparateUndertaking i).gaps.any (·.evidence == .disputed) then
      fact "Die Abgrenzung des bereits getroffenen Inhalts und der möglicherweise versprochenen Handlung ist streitig" .disputed
    else gap "Für diesen genau bezeichneten Inhalt bleibt eine zusätzliche Testierverpflichtung gesondert zu klären"
  | .nonbinding p proved => .all [i.bound,p.bound i,
      if proved == .yes then .deny (fact "Der konkret beurteilte Inhalt begründet ausdrücklich keine Rechtspflicht" .yes)
      else if proved == .disputed then fact "Rechtsbindungswille zum bezeichneten künftigen Verhalten ist streitig" .disputed
      else gap "Eine stattdessen rechtlich übernommene Testierverpflichtung ist gesondert zu klären"]
  | .unknown p => .all [i.bound,p.bound i,gap "Die rechtliche Einordnung des konkret bezeichneten Inhalts ist geprüft"]
  | .disputed p => .all [i.bound,p.bound i,fact "Die rechtliche Einordnung des konkret bezeichneten Inhalts ist streitig" .disputed]

def ClassifiedContent.findings (c : ClassifiedContent) (i : AgreementInstrument) : List (Branch String) :=
  let subject := i.agreement ++ " · " ++ c.part.clause ++ " · " ++ c.part.legalScope
  [emit "2302-the-identified-agreement-to-perform-or-refrain-from-a-testamentary-act-is-void" subject
    "Der konkret bezeichnete Verpflichtungsvertrag über einen Testierakt ist in der untersuchten rechtlichen Abgrenzung nichtig."
    (c.voidForThisClause i) (some i.formation.atTime),
   emit "2302-the-current-contractual-disposition-itself-is-distinct-from-a-promise-of-a-later-act" subject
    "Im geprüften Umfang ist bereits eine konkrete vertragsmäßige Verfügung getroffen. Für diesen Inhalt ist eine zusätzliche Testierverpflichtung ausgeschlossen."
    (match c with
     | .alreadyMade a => a.outsideSeparateUndertaking i
     | .unknown p => .all [i.bound,p.bound i,gap "Eine bereits getroffene, wirksam errichtete Erbvertragsverfügung ist zugeordnet"]
     | .disputed p => .all [i.bound,p.bound i,fact "Die rechtliche Abgrenzung des konkreten Vertragsinhalts ist streitig" .disputed]
     | _ => .bottom) (some i.formation.atTime)]

namespace Examples

open InheritanceContractChallenge.Examples (syntheticAttempt)

private def matter := (syntheticAttempt 185 230 231 995).matter
private def original := matter.agreement.document
private def instrument : AgreementInstrument := ⟨⟨original.caseId,"Reichweite der vertraglichen Testierfreiheit",original.asOf,.yes⟩,
  original.id,"Urkunde B75",original.first.person,original.second.person,original.concluded,.yes⟩
private def textPart : Part := ⟨instrument.review.caseId,instrument.agreement,instrument.original,instrument.formation.name,
  "Klausel T78","Konkrete versprochene Testierhandlung über den bezeichneten Garten"⟩
private def pledge (a : Action) : Undertaking := ⟨textPart,instrument.first,instrument.second,
  "Einsetzung einer Person für das Grundstück G",a,.yes,.yes⟩
private def presentlyDisposed : Part := {
  textPart with
  clause := matter.disposition.clause
  legalScope := "Die in der notariellen Urkunde bereits getroffene Verfügung" }
private def disposition : ActualDisposition := ⟨presentlyDisposed,matter.agreement,matter.disposition,.yes⟩
private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def isDisputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

set_option maxRecDepth 18000
set_option maxHeartbeats 45000000

theorem all_four_statutory_undertakings_are_void_when_a_concrete_binding_agreement_is_proved :
    ((pledge .make).voidAgreement instrument).established &&
    ((pledge .refrainFromMaking).voidAgreement instrument).established &&
    ((pledge .revoke).voidAgreement instrument).established &&
    ((pledge .refrainFromRevoking).voidAgreement instrument).established &&
    ({pledge .make with promisingParty := "Unbeteiligte Dritte"}.voidAgreement instrument).established false &&
    ({pledge .make with concernsADispositionOnDeath := .no}.voidAgreement instrument).established false &&
    ({pledge .revoke with part.original := "Andere Urkunde"}.voidAgreement instrument).established false := by decide

theorem the_separately_proved_current_disposition_and_the_promised_later_act_have_independent_results :
    (disposition.alreadyMade instrument).established &&
    (ClassifiedContent.voidForThisClause (.alreadyMade disposition) instrument).established false &&
    (ClassifiedContent.voidForThisClause (.promised (pledge .revoke)) instrument).established &&
    openGuard (ClassifiedContent.voidForThisClause
      (.alreadyMade {disposition with scopeDoesNotAlsoCreateAFutureTestamentaryDuty := .unknown}) instrument) &&
    ({disposition with part.formation := "Anderer Vertragsabschluss"}.alreadyMade instrument).established false := by decide

theorem an_unenforceable_intent_and_an_unresolved_or_disputed_obligation_are_not_interchangeable :
    (ClassifiedContent.voidForThisClause (.nonbinding textPart .yes) instrument).established false &&
    openGuard (ClassifiedContent.voidForThisClause (.nonbinding textPart .no) instrument) &&
    openGuard ({pledge .make with thereIsAPositiveContractualDutyToActOrRefrain := .unknown}.voidAgreement instrument) &&
    openGuard (ClassifiedContent.voidForThisClause (.unknown textPart) instrument) &&
    isDisputed (ClassifiedContent.voidForThisClause (.disputed textPart) instrument) := by decide

private def row (id description : String) (results : List (Branch String)) : PackageCase :=
  ⟨"TFB-" ++ id,description,results,some instrument.review.asOf,[],
    ["Gegenstand sind konkrete Verpflichtungsvereinbarung, Vertragsparteien und die abgegrenzte Testierhandlung."]⟩

def cases : List PackageCase := [
  row "REQUIRED-TO-MAKE-WILL" "Die konkrete Vereinbarung verpflichtet eine tatsächliche Vertragspartei, eine Verfügung von Todes wegen zu errichten."
    ((ClassifiedContent.promised (pledge .make)).findings instrument),
  row "REQUIRED-NOT-TO-MAKE-WILL" "Die bezeichnete Partei verpflichtet sich vertraglich, die konkrete Verfügung von Todes wegen nicht zu errichten."
    ((ClassifiedContent.promised (pledge .refrainFromMaking)).findings instrument),
  row "REQUIRED-TO-REVOKE" "Die bezeichnete Partei verpflichtet sich vertraglich, eine bestimmte schon bestehende Verfügung von Todes wegen aufzuheben."
    ((ClassifiedContent.promised (pledge .revoke)).findings instrument),
  row "REQUIRED-NOT-TO-REVOKE" "Die bezeichnete Partei verspricht vertraglich, die konkrete Verfügung von Todes wegen aufrechtzuerhalten."
    ((ClassifiedContent.promised (pledge .refrainFromRevoking)).findings instrument),
  row "TWO-LEGAL-OBJECTS" "Eine vertragsmäßige Verfügung wurde in der notariellen Urkunde sofort getroffen. Dieselbe Urkunde enthält eine davon eigenständig bezeichnete Verpflichtung für eine spätere Testierhandlung."
    ((ClassifiedContent.alreadyMade disposition).findings instrument ++
     (ClassifiedContent.promised (pledge .revoke)).findings instrument),
  row "NONBINDING-STATEMENT" "Die Person erläutert eine Absicht zum Testieren. Für die bezeichnete Klausel ist eine rechtliche Verpflichtung ausgeschlossen."
    ((ClassifiedContent.nonbinding textPart .yes).findings instrument),
  row "SUBJECT-OF-A-LIFETIME-TRANSACTION" "Die konkrete bindende Verpflichtung betrifft laut Fallprämisse eine Verfügung unter Lebenden."
    ((ClassifiedContent.promised {pledge .make with concernsADispositionOnDeath := .no}).findings instrument),
  row "UNCLEAR-DUTY" "Aus dem bekannten Inhalt ist noch offen, ob die andere Partei eine Rechtspflicht zum künftigen Testierakt vereinbart hat."
    ((ClassifiedContent.promised {pledge .make with thereIsAPositiveContractualDutyToActOrRefrain := .unknown}).findings instrument),
  row "DISPUTED-CLASSIFICATION" "Zeugen und Vertragsunterlagen belegen einander widersprechende rechtliche Einordnungsprämissen."
    ((ClassifiedContent.disputed textPart).findings instrument)]

end Examples

def package : Package := ⟨"testamentary-freedom",
  "Nichtigkeit von Verpflichtungen zu Testierhandlungen nach § 2302 BGB",Examples.cases⟩

end GermanLegalLean.BGB.TestamentaryFreedom
