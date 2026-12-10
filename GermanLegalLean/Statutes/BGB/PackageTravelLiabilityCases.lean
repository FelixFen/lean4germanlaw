import GermanLegalLean.Statutes.BGB.PackageTravelLiability
import GermanLegalLean.Statutes.BGB.PackageTravelReductionCases

namespace GermanLegalLean.BGB.PackageTravelLiabilityCases

open PackageTravelContracts (caseFor finding)
open PackageTravelContractCases (tick event rider openIssue)
open PackageTravelUnilateralChangesCases (expedition booking)
open PackageTravelDefectsCases (hotelDue)
open PackageTravelCureCases (problem)
open PackageTravelDefectNotification (DefectRef AffectedPart ReportingWindow NoticeHistory Exclusion)
open PackageTravelReduction (cents)
open PackageTravelReductionCases (defectPeriod values assessedNotice payment)
open PackageTravelLiability

private def add (caption : String) (seconds : Nat) := event caption (hotelDue + seconds)
private def reference := DefectRef.ofCase booking problem
private def part : AffectedPart := ⟨reference,"Erster beeinträchtigter Abend",tick (hotelDue + 600),tick (hotelDue + 7200)⟩
private def window : ReportingWindow :=
  ⟨reference,add "Belegter Zeitpunkt der Mangelkenntnis" 60,.yes,.found (tick (hotelDue + 360)),.yes⟩
private def record : NoticeHistory := ⟨reference,[],.found expedition.asOf,.yes⟩
private def excludesNoCure : Exclusion := ⟨window,record,.no,⟨part,.no,.no,.yes⟩⟩
private def causeFile : PackageTravelDamages.Grounds := ⟨reference,.no,[],.yes,[],.yes⟩
private def damagesCase : PackageTravelDamages.Case := {
  booking := booking
  trip := expedition
  defect := problem
  grounds := causeFile
  failureToNotify := .found excludesNoCure}
private def documentedLoss : PackageTravelDamages.Loss :=
  ⟨part,add "Verlust aus eigener Ersatzbeschaffung" 840,.yes,.yes,.yes,.found 185000,.yes⟩
private def damageKey : ClaimKey := ⟨rider.id,expedition.traveller,"Schadensersatzposten D61"⟩
private def damage : DamageDemand := ⟨damageKey,damagesCase,.loss documentedLoss,.yes⟩
private def eligibleAgreement : CapAgreement := ⟨damageKey,rider.organiser,"Individuelle Vereinbarung V7",.yes,.no,.no,.yes⟩
private def providerLimit : ProviderDefence := ⟨damageKey,reference.service,"Konkret beauftragter Leistungserbringer",
  .lawBasedOnTreaty "Im Beispielsfall angegebener gesetzlicher Haftungstatbestand" "Im Beispielsfall zugrunde gelegtes Übereinkommen",
  .limitForAccrual "Haftungsumfang für den genau bezeichneten Ersatzposten",.yes,.yes,.yes⟩
private def reductionKey : ClaimKey := ⟨rider.id,expedition.traveller,"§ 651m Überzahlung A3"⟩
private def reductionClaim : PackageDemand := .reductionRefund
  ⟨reductionKey,defectPeriod,values,assessedNotice,payment,.yes⟩ booking expedition
private def externalKey : ClaimKey := ⟨rider.id,expedition.traveller,"Bezeichneter Beförderungsanspruch A4"⟩
private def passenger (regulation : PassengerRegulation) : ExternalDemand :=
  ⟨externalKey,"Rechtlich benannter Beförderer",.compensation,.passenger regulation,.yes,.found (cents 9000)⟩
private def air : ExternalDemand := passenger .air261
private def commonEvent := add "Dieselbe haftungsbegründende Leistungsstörung E13" 180
private def events (key : ClaimKey) : ComparedEvents := ⟨⟨key,commonEvent,.yes,.unknown⟩,⟨externalKey,commonEvent,.yes,.unknown⟩⟩
private def otherEvent : ComparedEvents := {(events reductionKey) with
  externalEvent.event := add "Andere Leistungsstörung derselben Reise" 180}
private def externalPayment : ReceivedPayment := ⟨externalKey,air.debtor,expedition.traveller,
  add "Der externe Ersatzbetrag ist eingegangen" 950,.yes,.unknown,.found (cents 750),.yes,.found ⟨reductionKey,cents 750,.yes⟩⟩
private def packagePayment : ReceivedPayment := ⟨reductionKey,rider.organiser,expedition.traveller,
  add "Der Veranstalter erstattete den geminderten Preisanteil" 960,.yes,.unknown,.found (cents 2000),.yes,.found ⟨externalKey,cents 2000,.yes⟩⟩
private def externalForDamages := {externalPayment with allocation := .found ⟨damageKey,cents 750,.yes⟩}
private def largePayment := {externalPayment with
  amountReceived := .found (cents 9000)
  allocation := .found ⟨reductionKey,cents 9000,.yes⟩}
private def priorEvent := event "Fremde Leistungsstörung vor Vertragsschluss" 40
private def priorEvents : ComparedEvents := ⟨⟨damageKey,priorEvent,.yes,.unknown⟩,⟨externalKey,priorEvent,.yes,.unknown⟩⟩
private def priorPayment := {externalForDamages with receipt := event "Zahlung schon vor Abschluss dieser Pauschalreise" 115}

set_option maxRecDepth 5000
set_option maxHeartbeats 60000000

theorem triple_cap_requires_agreement_non_bodily_and_non_culpably_caused_damage :
    (damage.owed agreementSource).established ∧
    eligibleAgreement.amountLimit damage = some 174000 ∧ eligibleAgreement.cappedAmount damage = some 174000 ∧
    ({eligibleAgreement with bodilyInjury := .yes}.canLimit damage).established false ∧
    ({eligibleAgreement with culpableCausation := .yes}.canLimit damage).established false ∧
    ({eligibleAgreement with bothPartiesEffectivelyAgreedToTriplePriceLimitForThisClaim := .no}.canLimit damage).established false ∧
    openIssue ({eligibleAgreement with culpableCausation := .unknown}.canLimit damage) := by decide

theorem an_international_restriction_belongs_to_the_same_provider_service_and_causal_scope :
    (providerLimit.invocable damage).established ∧
    ({providerLimit with basis := .notInternationallyBased}.invocable damage).established false ∧
    ({providerLimit with service := "Andere Leistung desselben Vertrags"}.invocable damage).established false ∧
    openIssue ({providerLimit with legallyCoversTheCausationAtIssue := .unknown}.invocable damage) := by decide

theorem payment_for_the_same_event_is_credited_in_either_direction_using_actual_receipts :
    ((events reductionKey).creditToPackage reductionClaim air externalPayment).creditedCents = some (cents 750) ∧
    ((events reductionKey).creditToPackage reductionClaim air externalPayment).remainingCents = some (Std.Internal.mkRat 3850 3) ∧
    ((events reductionKey).creditToExternal reductionClaim air packagePayment).remainingCents = some (cents 7000) ∧
    ((events reductionKey).creditToPackage reductionClaim {air with
      remunerationIsLegallyDueUnderThisExactInstrument := .unknown} externalPayment).applies.established ∧
    openIssue ((events reductionKey).creditToPackage reductionClaim air {externalPayment with receipt.established := .unknown}).applies ∧
    ((events reductionKey).creditToExternal reductionClaim air externalPayment).applies.established false ∧
    (otherEvent.creditToPackage reductionClaim air externalPayment).applies.established false := by decide

theorem listed_instruments_and_a_treaty_are_independent_routes_and_credit_cannot_exceed_the_target :
    (((events damageKey).creditToPackage (.damages damage) (passenger .rail782) externalForDamages).remainingCents = some (cents 184250)) ∧
    (((events reductionKey).creditToPackage reductionClaim (passenger .sea1177) largePayment).remainingCents = some (cents 0)) ∧
    ((events reductionKey).creditToPackage reductionClaim (passenger .seaLiability392) externalPayment).applies.established ∧
    ((events reductionKey).creditToPackage reductionClaim (passenger .bus181) externalPayment).applies.established ∧
    ((events reductionKey).creditToPackage reductionClaim {air with basis := .international (.treaty "Bezeichnetes internationales Übereinkommen")}
      externalPayment).applies.established ∧
    ((events reductionKey).creditToPackage reductionClaim {air with basis := .other} externalPayment).applies.established false := by decide

theorem earlier_events_and_each_paid_share_need_separate_assignment_to_the_selected_target :
    openIssue (priorEvents.creditToPackage (.damages damage) air priorPayment).applies ∧
    ({priorEvents with packageEvent.priorEventLegallyGroundsThisLaterPackageClaim := .no}.creditToPackage
      (.damages damage) air priorPayment).applies.established false ∧
    ({priorEvents with packageEvent.priorEventLegallyGroundsThisLaterPackageClaim := .yes}.creditToPackage
      (.damages damage) air priorPayment).remainingCents = some (cents 184250) ∧
    ((events damageKey).creditToPackage (.damages damage) air externalPayment).applies.established false ∧
    openIssue ((events damageKey).creditToPackage (.damages damage) air {externalForDamages with allocation := .unknown}).applies ∧
    ((events reductionKey).creditToPackage reductionClaim air {externalPayment with
      allocation := .found ⟨reductionKey,cents 700,.yes⟩}).creditedCents = some (cents 700) := by decide

private def liabilityCase (id description : String) (cap : CapAgreement) (p : ProviderDefence) : PackageCase :=
  caseFor expedition id description [
    finding expedition "threefold-price-limit-applicable" [agreementSource,bodilySource,faultSource]
      ((cap.cappedAmount damage).elim "Die vereinbarte Haftungsbeschränkung auf den dreifachen Reisepreis greift für diesen Schadensposten."
        (fun amount => s!"Der gedeckelte Schadensbetrag beträgt {amount} Cent.")) (cap.canLimit damage),
    finding expedition "specific-external-provider-limitation-available" [providerSource]
      "Der Veranstalter kann für diese Leistung dieselbe nachgewiesene Anspruchsbeschränkung geltend machen wie der Leistungserbringer."
      (p.invocable damage)]

private def offsetCase (id description : String) (e : ComparedEvents) (p : PackageDemand) (x : ExternalDemand)
    (paidExternal paidPackage : ReceivedPayment) (basis : List String := []) : PackageCase :=
  let forward := e.creditToPackage p x paidExternal
  let reversed := e.creditToExternal p x paidPackage
  caseFor expedition id description [
    finding expedition "charge-external-receipt-against-package-right" (forwardSource :: basis)
      (forward.remainingCents.elim "Bereits erhaltener Betrag ist auf den Paketanspruch anzurechnen."
        (fun remaining => s!"Nach dieser einzelnen Anrechnung verbleiben {remaining} Cent aus dem Paketanspruch.")) forward.applies,
    finding expedition "charge-package-receipt-against-external-right" (reverseSource :: basis)
      (reversed.remainingCents.elim "Bereits vom Veranstalter erhaltener Betrag wird für denselben Vorfall auf den weiteren Anspruch angerechnet."
        (fun remaining => s!"Nach dieser einzelnen Anrechnung verbleiben {remaining} Cent aus der externen Grundlage.")) reversed.applies]

def cases : List PackageCase := [
  liabilityCase "651p-HAFTUNGSBEGRENZUNG" "Veranstalter und Reisender haben die Dreifachgrenze wirksam vereinbart. Der nachgewiesene Schaden ist kein Körperschaden und wurde nicht schuldhaft herbeigeführt." eligibleAgreement providerLimit,
  liabilityCase "651p-KOERPERSCHADEN" "Für einen Körperschaden greift die vereinbarte gesetzliche Dreifachgrenze nicht." {eligibleAgreement with bodilyInjury := .yes} providerLimit,
  liabilityCase "651p-VERSCHULDEN" "Einfache Fahrlässigkeit ist positiv festgestellt. Die Dreifachgrenze greift nicht." {eligibleAgreement with culpableCausation := .yes}
    {providerLimit with service := "Andere Reiseleistung"},
  liabilityCase "651p-VERTRAGSABREDE-OFFEN" "Die behauptete Vereinbarung und internationale Kausalzuordnung sind nicht belegt."
    {eligibleAgreement with bothPartiesEffectivelyAgreedToTriplePriceLimitForThisClaim := .unknown}
    {providerLimit with legallyCoversTheCausationAtIssue := .unknown},
  offsetCase "651p-FLUG-MINDERUNG-BEIDE-RICHTUNGEN" "Zwei getrennte Vergleichsrichtungen belegen erhaltene Ausgleichsleistung und erfolgte Erstattung jeweils für dasselbe Ereignis."
    (events reductionKey) reductionClaim air externalPayment packagePayment [airSource],
  offsetCase "651p-BAHN-SCHADEN" "Ein tatsächlich empfangener Betrag aus dem bezeichneten Eisenbahnanspruch wird für denselben Vorfall vom Schadensersatz abgezogen."
    (events damageKey) (.damages damage) (passenger .rail782) externalForDamages {packagePayment with claim := damageKey} [railSource],
  offsetCase "651p-SEE-UNFALL" "Der rechtlich zugeordnete Betrag aus der Haftung des Beförderers auf See betrifft denselben Vorfall."
    (events reductionKey) reductionClaim (passenger .seaLiability392) externalPayment packagePayment [seaAccidentSource],
  offsetCase "651p-SEE-FAHRGASTRECHTE" "Der bereits empfangene Betrag aus einem bezeichneten Schifffahrtsanspruch übersteigt den Paketanspruch."
    (events reductionKey) reductionClaim (passenger .sea1177) largePayment packagePayment [seaSource],
  offsetCase "651p-BUS-FAHRGASTRECHTE" "Die tatsächlich erlangte Zahlung für denselben Vorfall ist dem Anspruch aus der Bus-Fahrgastrechteverordnung zugeordnet."
    (events reductionKey) reductionClaim (passenger .bus181) externalPayment packagePayment [busSource],
  offsetCase "651p-RECHT-ABER-ZAHLUNG-OFFEN" "Ein weiterer Anspruch steht fest. Eine tatsächliche Entschädigungszahlung ist nicht bestätigt."
    (events reductionKey) reductionClaim air {externalPayment with receipt.established := .unknown} packagePayment [airSource],
  offsetCase "651p-ZWEI-VERSCHIEDENE-EREIGNISSE" "Gleiche Pauschalreise und gleiche Zeitmarken betreffen zwei getrennte Haftungsereignisse."
    otherEvent reductionClaim air externalPayment packagePayment [airSource],
  offsetCase "651p-AUSZAHLUNG-VOR-VERTRAGSSCHLUSS" "Schon vor dem Vertrag wurde aus einem anderen Vorfall gezahlt. Eine Wirkung als Haftungsgrund gerade des späteren Paketanspruchs ist ungeklärt."
    priorEvents (.damages damage) air priorPayment {packagePayment with claim := damageKey} [airSource],
  offsetCase "651p-ZAHLUNGSANTEIL-ANDERER-ZIELANSPRUCH" "Der als Anrechnung herangezogene Zufluss wurde einem anderen Zielanspruch zugeordnet."
    (events damageKey) (.damages damage) air externalPayment {packagePayment with claim := damageKey} [airSource],
  offsetCase "651p-UEBEREINKOMMEN" "Im Beispiel ist die bereits erhaltene Entschädigung für dasselbe Ereignis einer einschlägigen internationalen Übereinkunft zugeordnet."
    (events reductionKey) reductionClaim {air with basis := .international (.treaty "Im Beispiel bestätigtes Übereinkommen")} externalPayment packagePayment]

def package : Package := ⟨"package-travel-liability","Haftungsbeschränkung und Anrechnung nach § 651p BGB",cases⟩

end GermanLegalLean.BGB.PackageTravelLiabilityCases
