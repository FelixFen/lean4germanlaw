import GermanLegalLean.Statutes.BGB.ConsumerProgressSecurity

namespace GermanLegalLean.BGB.ConsumerProgressSecurityCases

open ConsumerProgressSecurity
open Obligations (Datum)
open PerformanceBreach (Occurrence)

def contractId := "Verbraucherbauvertrag U7"
def consumer := "Cem"
def contractor := "Baugeschäft Alpe"

def context : ConstructionContext := ⟨
  ⟨contractId,consumer,contractor,100,.yes,.yes,.given .yes,.given .yes,.yes⟩,
  190,⟨"Haus H7",.main .buildingOrStructure,.yes⟩,"Bau des schlüsselfertigen Hauses",.newBuilding .yes,.yes,.workOnly⟩

def developer : ConstructionContext := {context with landComponent := .ownershipTransfer .yes}
def event (name : String) (atTime : Tick) : Occurrence := ⟨name,atTime,.yes⟩
def remuneration : Compensation := ⟨contractId,event "Preisvereinbarung P2" 100,.found 10000000,.yes⟩
def demand : Demand := ⟨contractId,event "Abschlagsforderung F5" 160,.yes⟩
def aggregate : AggregateDemand := ⟨demand,remuneration,.found 1000000,.found 9900000,.yes,.yes⟩
def first : Instalment := ⟨contractId,event "Erster Abschlag A1" 120,.found 2000000,.yes⟩
def next : Instalment := ⟨contractId,event "Nächster Abschlag A2" 170,.found 800000,.yes⟩
def initialSecurity : FirstSecurity := ⟨first,remuneration,.yes⟩
def addedSecurity : AdditionalSecurity := ⟨
  contractId,event "Anordnung N2" 143,.consumerOrder .yes,remuneration,.found 1300000,.yes,next,.yes⟩
def retention : Retention := ⟨
  contractId,event "Einbehaltsverlangen V3" 157,.yes,next,[.first initialSecurity,.additional addedSecurity],
  .found 300000,.yes⟩
def smallPayment : Retention := {retention with instalment.cents := .found 100000}
def guarantee : Instrument := ⟨
  contractId,event "Garantie S3" 115,consumer,(Entitlement.first initialSecurity).id,.guarantee,
  "Kreditbank Sonnenberg",.creditInstitution,.yes,.yes⟩
def insurerPromise : Instrument := {guarantee with
  kind := .otherPaymentPromise
  issuer := "Kreditversicherer Elbe"
  issuerKind := .creditInsurer}
def agreements : AgreedInstalments := ⟨contractId,event "Teilzahlungsabrede A4" 100,.yes⟩
def baselessDemand : Demand := {demand with invokesSection632a := .no}
def noAgreement : AgreedInstalments := {agreements with effectiveAgreementOnInstalments := .no}
def clause : ConsumerSecurityAgreement := ⟨
  contractId,event "Sicherungsabrede K12" 100,.yes,.found 2100000,.found baselessDemand,.found agreements,
  ⟨contractId,next.occasion.name,next.cents,.yes⟩,remuneration⟩
def openIssue (g : Guard) : Bool := !(g.established || g.established false)

set_option maxRecDepth 4096
set_option maxHeartbeats 10000000

theorem aggregate_ceiling_includes_additions_and_respects_developer_exception :
    aggregate.ceilingNumerator context = some 990000000 ∧
    (aggregate.exceedsCeiling context).established false ∧
    ({aggregate with aggregateDemandedCents := .found 9900001}.exceedsCeiling context).established ∧
    ({aggregate with aggregateDemandedCents := .found 9900001}.exceedsCeiling developer).established false ∧
    openIssue ({aggregate with section650cSupplementCents := .unknown}.exceedsCeiling context) ∧
    ({aggregate with demand := baselessDemand}.applies context).established false := by decide

theorem initial_and_additional_security_distinguish_percentages_causes_and_payment_order :
    initialSecurity.numerator context = some 50000000 ∧
    initialSecurity.numerator developer = some 50000000 ∧
    ({initialSecurity with noEarlierInstalment := .no}.owed context).established false ∧
    addedSecurity.numerator context = some 6500000 ∧
    ({addedSecurity with additionalCents := .found 1000000}.owed context).established false ∧
    ({addedSecurity with kind := .contractualSupplement .yes}.owed context).established ∧
    ({addedSecurity with kind := .other}.owed context).established false ∧
    ({addedSecurity with noInterveningInstalment := .no}.owed context).established false ∧
    (addedSecurity.owed {context with asOf := 165}).established false ∧
    (addedSecurity.owed developer).established false ∧
    ({addedSecurity with kind := .contractualSupplement .yes}.owed developer).established ∧
    openIssue ({addedSecurity with nextInstalment.occasion.name := addedSecurity.increase.name}.owed context) ∧
    openIssue ({addedSecurity with nextInstalment.occasion.atTime := addedSecurity.increase.atTime}.owed context) :=
  by decide

theorem requested_retention_covers_only_outstanding_security_and_only_from_this_instalment :
    (retention.byWithholding context).established ∧
    retention.numeratorForThisInstalment context = some 26500000 ∧
    smallPayment.numeratorForThisInstalment context = some 10000000 ∧
    ({retention with actualRequestByContractor := .no}.byWithholding context).established false ∧
    ({retention with securedCentsBeforeThisInstalment := .found 565000}.byWithholding context).established false ∧
    openIssue ({retention with request.name := next.occasion.name}.byWithholding context) ∧
    openIssue ({retention with securedCentsBeforeThisInstalment := .unknown}.byWithholding context) :=
  by decide

theorem retention_cannot_exceed_the_current_instalment (r : Retention)
    (c : ConstructionContext) (instalment withheld : Nat)
    (current : r.instalment.cents = .found instalment)
    (calculated : r.numeratorForThisInstalment c = some withheld) :
    withheld ≤ 100 * instalment := by
  unfold Retention.numeratorForThisInstalment at calculated
  cases outstanding : r.outstanding c with
  | none => simp [outstanding] at calculated
  | some gross =>
    simp [outstanding,current,Datum.value?] at calculated
    rw [← calculated]
    exact Nat.min_le_right _ _

theorem guarantee_and_credit_insurer_promise_must_be_authorized_and_serve_the_consumer :
    (guarantee.qualifies (.first initialSecurity) context).established ∧
    (insurerPromise.qualifies (.first initialSecurity) context).established ∧
    ({insurerPromise with authorizedInTerritorialScope := .no}.qualifies (.first initialSecurity) context).established false ∧
    ({guarantee with beneficiary := contractor}.qualifies (.first initialSecurity) context).established false ∧
    (guarantee.qualifies (.additional addedSecurity) context).established false := by decide

theorem reverse_security_profiles_distinguish_separate_limits_and_independent_triggers :
    (clause.invalid context).established ∧
    ({clause with demand := .found demand, agreementOnInstalments := .found noAgreement}.invalid context).established ∧
    ({clause with agreementOnInstalments := .found noAgreement}.invalid context).established false ∧
    let flat := {clause with securityCents := .found 2000000}
    (flat.exceedsNextInstalment context).established ∧
    (flat.invalid context .legislativeMaterial).established false ∧
    (flat.invalid context .disjunctiveWording).established ∧
    openIssue (flat.invalid context) ∧
    let nextBound := {clause with next.cents := .found 2100000}
    (nextBound.exceedsTwentyPercent context).established ∧
    (nextBound.invalid context .legislativeMaterial).established false ∧
    (nextBound.invalid context .disjunctiveWording).established ∧
    openIssue (nextBound.invalid context) ∧
    ({clause with securityCents := .found 799999}.invalid context).established false ∧
    openIssue ({clause with next.cents := .unknown}.invalid context) := by decide

private def result (c : ConstructionContext) (id : String) (sources : List String) (outcome : String)
    (guard : Guard) (atTime : Option Tick := none) : Branch String :=
  ⟨id,sources,c.contract.id,outcome,guard,atTime⟩

private def case (c : ConstructionContext) (id description : String) (findings : List (Branch String)) : PackageCase :=
  {id,description,findings,asOf := some c.asOf}

private def cap (id description : String) (a : AggregateDemand) (c : ConstructionContext := context) : PackageCase :=
  case c id description [
    result c "ninety-percent-cap-applies" [capSource] "Die gesetzliche Gesamtgrenze gilt für diese Abschlagsforderungen."
      (a.applies c),
    result c "ninety-percent-cap-exceeded" [capSource]
      (a.ceilingNumerator c |>.elim "Die Überschreitung der Gesamtgrenze wird geprüft."
        (fun amount => s!"Die Abschlagsforderungen überschreiten die Gesamtgrenze von {amount}/100 Cent."))
      (a.exceedsCeiling c)]

private def initial (id description : String) (s : FirstSecurity) : PackageCase := case context id description [
  result context "first-installment-security" [firstSource]
    (s.numerator context |>.elim "Bei der ersten Abschlagszahlung ist gesetzliche Sicherheit zu leisten."
      (fun amount => s!"Bei der ersten Zahlung ist Sicherheit von {amount}/100 Cent zu leisten."))
    (s.owed context) (if (s.owed context).established then some s.instalment.occasion.atTime else none)]

private def additional (id description : String) (s : AdditionalSecurity) (c : ConstructionContext := context) : PackageCase :=
  case c id description [
    result c "increase-over-ten-percent" [additionalSource]
      "Die bezeichnete Erhöhung des Vergütungsanspruchs übersteigt die Zehnprozentschwelle." (s.passesThreshold c),
    result c "additional-security-at-next-installment" [additionalSource]
      (s.numerator c |>.elim "Eine weitere Sicherheit wird bei der nächsten Abschlagszahlung fällig."
        (fun amount => s!"Bei der nächsten Zahlung ist zusätzliche Sicherheit von {amount}/100 Cent zu leisten."))
      (s.owed c) (if (s.owed c).established then some s.nextInstalment.occasion.atTime else none)]

private def withheld (id description : String) (r : Retention) : PackageCase := case context id description [
  result context "retention-to-provide-security" [retentionSource]
    (r.numeratorForThisInstalment context |>.elim "Auf das Verlangen des Unternehmers wird die Sicherheit durch Einbehalt erbracht."
      (fun amount => s!"Aus diesem Abschlag wird Sicherheit in Höhe von {amount}/100 Cent einbehalten."))
    (r.byWithholding context)]

private def issued (id description : String) (i : Instrument) : PackageCase := case context id description [
  result context "qualified-financial-security" [instrumentSource]
    "Das bezeichnete Zahlungsinstrument ist für die Sicherheit des Verbrauchers nach Absatz 2 geeignet."
    (i.qualifies (.first initialSecurity) context)]

private def limit (id description : String) (a : ConsumerSecurityAgreement) : PackageCase := case context id description [
  result context "consumer-security-agreement-with-installments" [ceilingSource,agreedSource]
    "Die bezeichnete Verbrauchersicherheit unterliegt wegen der Abschlagszahlungen den Schwellen des Absatzes 4."
    (a.applies context),
  result context "security-exceeds-next-installment" [ceilingSource]
    "Die vereinbarte Verbrauchersicherheit übersteigt die nächste Abschlagszahlung."
    (a.exceedsNextInstalment context),
  result context "security-exceeds-fifth-of-remuneration" [ceilingSource]
    "Die vereinbarte Verbrauchersicherheit übersteigt 20 Prozent der Vergütung."
    (a.exceedsTwentyPercent context),
  result context "consumer-security-agreement-invalid" [ceilingSource,agreedSource]
    "Beide Lesarten tragen denselben Befund zur Unwirksamkeit der bezeichneten Verbrauchersicherheit."
    (a.invalid context),
  result context "security-agreement-invalid-in-wording-profile" [ceilingSource]
    "Im Wortlautprofil genügt eine überschrittene Grenze für die Unwirksamkeit."
    (a.invalid context .disjunctiveWording),
  result context "security-agreement-invalid-in-materials-profile" [ceilingSource]
    "Im Materialienprofil führt erst die Überschreitung beider alternativen Grenzen zur Unwirksamkeit."
    (a.invalid context .legislativeMaterial)]

def cases : List PackageCase := [
  cap "650m-NEUNZIG-PROZENT" "Mit Nachtragsvergütung ist die 90-Prozent-Grenze genau erreicht." aggregate,
  cap "650m-UEBER-NEUNZIG-PROZENT" "Die Summe der geforderten Abschläge überschreitet die Grenze um einen Cent."
    {aggregate with aggregateDemandedCents := .found 9900001},
  cap "650m-NACHTRAG-OFFEN" "Die vollständig einzubeziehende Nachtragsvergütung ist noch offen."
    {aggregate with section650cSupplementCents := .unknown},
  cap "650m-BAUTRAEGER-AUSNAHME" "Beim Bauträgervertrag ist die sonst einschlägige 90-Prozent-Grenze ausgenommen."
    {aggregate with aggregateDemandedCents := .found 9900001} developer,
  initial "650m-ERSTER-ABSCHLAG" "Zur Abwicklung des ersten Abschlags ist Sicherheit für den Verbraucher zu leisten." initialSecurity,
  initial "650m-NICHT-ERSTER-ABSCHLAG" "Bei dieser Zahlung ist die Prämisse des ersten Abschlags widerlegt."
    {initialSecurity with noEarlierInstalment := .no},
  additional "650m-NACHTRAG-DREIZEHN-PROZENT" "Die wirksame Anordnung erhöht die Vergütung um 13 Prozent." addedSecurity,
  additional "650m-NACHTRAG-GENAU-ZEHN-PROZENT" "Die Erhöhung um genau 10 Prozent genügt für die weitere Sicherheit nicht."
    {addedSecurity with additionalCents := .found 1000000},
  additional "650m-NACHTRAG-NAECHSTE-ZAHLUNG" "Die Schwelle ist überschritten. Der nächste Abschlag steht noch aus." addedSecurity
    {context with asOf := 165},
  additional "650m-BAUTRAEGER-ANORDNUNG-AUSGESCHLOSSEN" "§ 650u Abs. 2 schließt die behauptete Anordnung nach §§ 650b und 650c aus."
    addedSecurity developer,
  additional "650m-BAUTRAEGER-SONSTIGE-ERGAENZUNG" "Die zusätzliche Sicherheit beruht auf einer wirksamen Ergänzung des Bauträgervertrags."
    {addedSecurity with kind := .contractualSupplement .yes} developer,
  additional "650m-ERHOEHUNG-ZAHLUNG-KENNUNG-WIDERSPRUCH" "Akten nennen dieselbe Ereigniskennung für die Erhöhung und einen späteren Abschlag."
    {addedSecurity with nextInstalment.occasion.name := addedSecurity.increase.name},
  withheld "650m-EINBEHALT" "Der Unternehmer verlangt den Einbehalt. Ein Teil der Sicherheit besteht bereits." retention,
  withheld "650m-EINBEHALT-VERLANGEN-OFFEN" "Das Verlangen nach Einbehalt ist nicht festgestellt."
    {retention with actualRequestByContractor := .unknown},
  withheld "650m-EINBEHALT-ZAHLUNG-KENNUNG-WIDERSPRUCH" "Das Verlangen hat dieselbe Kennung wie ein zeitlich späterer Abschlag."
    {retention with request.name := next.occasion.name},
  issued "650m-KREDITVERSICHERER" "Der zugelassene Kreditversicherer hat ein zugeordnetes sonstiges Zahlungsversprechen abgegeben."
    insurerPromise,
  issued "650m-AUSSTELLER-NICHT-BEFUGT" "Die Befugnis des Ausstellers im Geltungsbereich des BGB fehlt."
    {guarantee with authorizedInTerritorialScope := .no},
  limit "650m-UEBER-BEIDEN-GRENZEN" "Die Abschläge sind vereinbart. Die Sicherheit liegt über der nächsten Zahlung und über 20 Prozent der Vergütung."
    clause,
  limit "650m-NAECHSTER-ABSCHLAG-ALS-GRENZE" "Der gesetzliche Abschlag wurde verlangt. Die Sicherheit fällt in Höhe der nächsten Rate an."
    {clause with next.cents := .found 2100000,demand := .found demand,agreementOnInstalments := .found noAgreement},
  limit "650m-PAUSCHAL-IN-GRENZE" "Die Sicherheit übersteigt den nächsten Abschlag und erreicht genau 20 Prozent der Vergütung."
    {clause with securityCents := .found 2000000},
  limit "650m-NAECHSTER-BETRAG-OFFEN" "Der Betrag des nächsten Abschlags ist offen. Die Sicherheit übersteigt die 20-Prozent-Grenze."
    {clause with next.cents := .unknown},
  limit "650m-ABSCHLAEGE-AUSGESCHLOSSEN" "Abschläge sind weder nach § 632a verlangt noch vertraglich vereinbart."
    {clause with agreementOnInstalments := .found noAgreement}]

def package : Package := ⟨"consumer-progress-security","Abschlagszahlungen und Sicherheiten im Verbraucherbauvertrag nach § 650m BGB",cases⟩

end GermanLegalLean.BGB.ConsumerProgressSecurityCases
