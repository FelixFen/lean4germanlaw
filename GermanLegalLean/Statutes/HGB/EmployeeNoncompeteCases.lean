import GermanLegalLean.Statutes.HGB.EmployeeNoncompete
import GermanLegalLean.Statutes.HGB.CommercialFirmCases

namespace GermanLegalLean.HGB.EmployeeNoncompete
namespace Examples

def relationship : CommercialEmployeeTerms.Relationship :=
  ⟨CommercialFirm.Examples.adopted.operation,.ordinary,"Eva Brandt",.yes,.yes,.yes⟩
def signed : BGB.Form.DeclarationFacts := { actualDocument := .yes, handwrittenNameSignature := .yes }
def agreement : BGB.Form.Facts := { declarations := .bilateral signed signed, samePaperDocument := .yes }
def complete : Review :=
  ⟨relationship,.yes,agreement,relationship.employee,.yes,.yes,.yes,.yes,.yes,[⟨60000,30000⟩,⟨60000,30000⟩],.yes⟩
def unsigned : Review := { complete with form := { agreement with declarations := .single signed } }
def notDelivered : Review := { complete with delivered := .no }
def partialTerms : Review := { complete with containsAgreedTerms := .no }
def noPromise : Review := { complete with compensationPromised := .no }
def shortPromise : Review := { complete with coversWholeDuration := .no }
def secondYearShort : Review := { complete with periods := [⟨60000,40000⟩,⟨60000,20000⟩] }
def deliveryOpen : Review := { complete with delivered := .unknown }
def inService : Review := { complete with restrictsCommercialActivityAfterEnd := .no }

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem agreement_and_complete_signed_instrument_are_distinct :
    complete.inWriting.established ∧ unsigned.inWriting.established false ∧
    notDelivered.inWriting.established ∧ notDelivered.instrumentDelivered.established false ∧
    partialTerms.instrumentDelivered.established false := by decide

theorem missing_promise_differs_from_insufficient_compensation :
    noPromise.voidForMissingPromise.established ∧ noPromise.employeeMayElectPerformance.established false ∧
    secondYearShort.employeeMayElectPerformance.established ∧ notDelivered.employeeMayElectPerformance.established := by decide

theorem annual_half_threshold_applies_to_each_period_separately :
    complete.employerCanInvokeUnder74.established ∧ secondYearShort.satisfiesMinimum.established false ∧
    shortPromise.promiseThroughout.established false := by decide

private def row (id description : String) (r : Review) : BGB.PackageCase :=
  let a := r.assessment
  ⟨"hgb-employee-noncompete-" ++ id,description,[
    a.finding writingSource [writingSource] "Das nachvertragliche Wettbewerbsverbot ist schriftlich vereinbart" (r.inWriting),
    a.finding deliverySource [deliverySource] "Die Urkunde wurde dem Gehilfen vollständig und unterschrieben ausgehändigt" (r.instrumentDelivered),
    a.finding promiseSource [promiseSource] "Für die gesamte Dauer ist eine Entschädigung zugesagt" (r.promiseThroughout),
    a.finding minimumSource [minimumSource] "Die Entschädigung erreicht in jedem Vergleichszeitraum die gesetzliche Hälfte" (r.satisfiesMinimum),
    a.finding "void-without-promise" [promiseSource] "Das Wettbewerbsverbot ist wegen fehlender Entschädigungszusage nichtig" (r.voidForMissingPromise),
    a.finding "employee-election" [deliverySource, minimumSource] "Der Gehilfe kann die ansonsten wirksame Abrede durch Wettbewerbsenthaltung erfüllen" (r.employeeMayElectPerformance)],a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "signed-and-delivered" "Die gegenseitig unterzeichnete Vereinbarung wird ausgehändigt. In beiden Jahren erreicht die Zusage die Hälfte der Bezugsgröße." complete,
  row "one-declaration" "Der Beleg enthält nur eine einzelne Erklärung statt des formgerechten Vertrags beider Seiten." unsigned,
  row "no-delivery" "Die wirksame schriftliche Vereinbarung wurde dem Gehilfen nicht ausgehändigt." notDelivered,
  row "incomplete-copy" "Die ausgehändigte Urkunde lässt vereinbarte Wettbewerbsbestimmungen aus." partialTerms,
  row "no-promise" "Es ist überhaupt keine Karenzentschädigung zugesagt." noPromise,
  row "short-promise" "Die Zusage endet vor Ablauf der Karenzzeit." shortPromise,
  row "second-year-short" "Eine überhöhte Zahlung im ersten Jahr gleicht die Unterdeckung des zweiten rechnerisch aus." secondYearShort,
  row "delivery-open" "Die Aushändigung ist ungeklärt." deliveryOpen,
  row "during-service-only" "Die Abrede betrifft nur den bestehenden Dienstvertrag." inService
]

end Examples

def package : BGB.Package :=
  ⟨"employee-noncompete","Form und Pflichtentschädigung des Wettbewerbsverbots nach § 74 HGB",Examples.cases⟩

end GermanLegalLean.HGB.EmployeeNoncompete
