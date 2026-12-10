import GermanLegalLean.Statutes.BGB.ResidentialLeaseSuccession
import GermanLegalLean.Statutes.BGB.LeaseSecurity

namespace GermanLegalLean.BGB.ResidentialLeaseSuccessionClaims

open AvoidanceGrounds (Moment Observation)
open LeaseObligationsAndRentReduction (LeaseRef)
open Obligations (Datum)
open ResidentialLeaseSuccession (SuccessorFile HeirReview fact gap issue order samePersons)
open LeaseSecurity (SecurityCommitment MonthlyRentReview PrincipalReview)

abbrev jointDebtSource := "bgb.563b.1.1.liability-as-joint-debtors-with-heir-for-pre-death-obligations"
abbrev internalSource := "bgb.563b.1.2.heir-alone-liable-internal-relationship-unless-otherwise-provided"
abbrev advanceSource := "bgb.563b.2.1.transfer-post-death-benefit-of-prepaid-rent-to-heir"
abbrev securitySource := "bgb.563b.3.1.landlord-may-demand-security-under-551-if-none-was-provided"

inductive ContinuationRole where
  | entrant | survivingTenant
  deriving Repr

structure ContinuingParty where
  lease : LeaseRef
  deathId : String
  person : String
  role : ContinuationRole
  deriving Repr

def ContinuingParty.bound (c : ContinuingParty) (r : SuccessorFile) (source : String) : Guard :=
  if c.lease != r.death.lease.key || c.deathId != r.death.id || c.person.isEmpty then
    gap source "Eingetretene oder fortsetzende Partei desselben Mietverhältnisses und Todesfalls"
  else match c.role with
  | .entrant => r.enters c.person
  | .survivingTenant => r.continuesForJointTenant c.person

structure EarlierDebt where
  lease : LeaseRef
  deathId : String
  id : String
  raisedByLandlord : String
  tenantWhoOwedTheDebt : String
  aroseAt : Observation
  confirmedLiabilityOfThisLease : Evidence := .unknown
  deriving Repr

def EarlierDebt.beforeDeath (c : EarlierDebt) (r : SuccessorFile) : Guard :=
  if c.lease != r.death.lease.key || c.deathId != r.death.id || c.id.isEmpty ||
      c.raisedByLandlord != r.death.lease.key.landlord || c.tenantWhoOwedTheDebt != r.death.lease.key.tenant then
    gap jointDebtSource "Verbindlichkeit des verstorbenen Mieters aus dem konkret bezeichneten Mietverhältnis"
  else .all [r.death.scope jointDebtSource,
    c.aroseAt.seen r.death.evaluated "Rechtliche Entstehung dieser Verbindlichkeit ist festgehalten" [jointDebtSource],
    (match c.aroseAt.when?.bind Moment.tick? with
     | some arose => .check "Verbindlichkeit entstand seit Abschluss des Mietvertrags" (r.death.lease.formation.atTime ≤ arose)
     | none => gap jointDebtSource "Die Entstehung der Verbindlichkeit ist ihrem Mietvertrag zeitlich zugeordnet"),
    order c.aroseAt r.death.death jointDebtSource "Verbindlichkeit entstand bis zum Tod des Mieters",
    fact jointDebtSource "Die Verbindlichkeit wurde aus genau diesem Mietverhältnis vom verstorbenen Mieter geschuldet"
      c.confirmedLiabilityOfThisLease]

structure LiabilityReview where
  party : ContinuingParty
  debt : EarlierDebt
  heir : String
  otherInternalAllocationExists : Evidence := .unknown
  deriving Repr

def LiabilityReview.externalJointDebt (a : LiabilityReview) (r : SuccessorFile) (h : HeirReview) : Guard := .all [
  a.party.bound r jointDebtSource,a.debt.beforeDeath r,h.bound r.death,
  .check "Gerade der benannte Erbe haftet neben der hiervon verschiedenen fortsetzenden Partei"
    (h.persons.contains a.heir && a.party.person != a.heir)]

def LiabilityReview.internalHeirAlone (a : LiabilityReview) (r : SuccessorFile) (h : HeirReview) : Guard :=
  .all [a.externalJointDebt r h,
    .deny (fact internalSource "Für dieselbe Schuld gilt eine andere rechtliche Bestimmung des Innenausgleichs"
      a.otherInternalAllocationExists)]

structure PrepaidRent where
  lease : LeaseRef
  deathId : String
  id : String
  payer : String
  landlord : String
  paid : Observation
  laterPeriodBegins : Moment
  laterPeriodEndsBefore : Moment
  partLegallyPaidForThisPostDeathPeriod : Evidence := .unknown
  deriving Repr

def PrepaidRent.paidBeyondDeath (p : PrepaidRent) (r : SuccessorFile) : Guard :=
  if p.lease != r.death.lease.key || p.deathId != r.death.id || p.id.isEmpty || p.payer != r.death.lease.key.tenant ||
      p.landlord != r.death.lease.key.landlord then gap advanceSource "Mietvorauszahlung des Verstorbenen für denselben Mietvertrag"
  else .all [r.death.scope advanceSource,p.paid.seen r.death.evaluated "Tatsächliche Vorauszahlung durch den Verstorbenen" [advanceSource],
    order p.paid r.death.death advanceSource "Die Zahlung durch den Verstorbenen erfolgte bis zu seinem Tod",
    order r.death.death (.occurred p.laterPeriodBegins) advanceSource "Die zugeordnete Mietzeit liegt seit dem Tod",
    .check "Der zeitlich zugeordnete, vorausbezahlte Mietabschnitt hat eine positive Dauer"
      (p.laterPeriodBegins.noLaterThan p.laterPeriodEndsBefore && !p.laterPeriodEndsBefore.noLaterThan p.laterPeriodBegins),
    fact advanceSource "Die Vorausentrichtung ist genau diesem nach dem Tod liegenden Mietanteil rechtlich zuzuordnen"
      p.partLegallyPaidForThisPostDeathPeriod]

inductive AdvanceRecipient where
  | allHeirs (persons : List String)
  | authorizedRecipient (person : String) (entitledToReceiveOnBehalfOfAllHeirs : Evidence)
  deriving Repr

def AdvanceRecipient.canReceive (p : AdvanceRecipient) (h : HeirReview) : Guard :=
  match p with
  | .allHeirs persons => .check "Die Herausgabe erfolgt gemeinsam an alle festgestellten Erben"
      (samePersons persons h.persons)
  | .authorizedRecipient person authority => .all [
    .check "Die zur Entgegennahme für die Erben benannte Person ist bezeichnet" !person.isEmpty,
    fact advanceSource "Die Person darf den gesamten Vorteil für alle festgestellten Erben in Empfang nehmen" authority]

structure AdvanceBenefit where
  party : ContinuingParty
  payment : PrepaidRent
  payee : AdvanceRecipient
  resultingSavingOrGainCents : Datum Nat := .unknown
  benefitProvenToFollowFromThisPayment : Evidence := .unknown
  deriving Repr

def AdvanceBenefit.mustHandOver (a : AdvanceBenefit) (r : SuccessorFile) (h : HeirReview) : Guard :=
  let heirship := h.bound r.death
  .all [a.party.bound r advanceSource,a.payment.paidBeyondDeath r,heirship,
    (if heirship.established then .all [
      .check "Die verpflichtete Person ist nicht zugleich einziger Erbe" (h.persons != [a.party.person]),
      a.payee.canReceive h]
     else .top),
    fact advanceSource "Diese Partei erspart oder erhält den angegebenen Betrag infolge derselben Mietvorausentrichtung"
      a.benefitProvenToFollowFromThisPayment,
    a.resultingSavingOrGainCents.checked "Rechtlich zugeordnete Ersparnis oder erlangter Betrag" [advanceSource]
      (fun amount => .check "Der Vorteil aus der Mietvorausentrichtung ist positiv" (0 < amount))]

structure SecurityDemand where
  party : ContinuingParty
  security : SecurityCommitment
  monthlyRent : MonthlyRentReview
  overallAmount : PrincipalReview
  deceasedHadProvidedAnySecurity : Evidence := .unknown
  requestAppliesToThisSuccession : Evidence := .unknown
  respectsOtherRequirementsOfSection551 : Evidence := .unknown
  deriving Repr

def SecurityDemand.permitted (a : SecurityDemand) (r : SuccessorFile) : Guard := .all [
  a.party.bound r securitySource,r.death.scope securitySource,
  .deny (fact securitySource "Der verstorbene Mieter hat für dasselbe Mietverhältnis bereits Sicherheit geleistet"
    a.deceasedHadProvidedAnySecurity),
  fact securitySource "Die Sicherheit wird für genau diese nach dem Tod fortgesetzte oder übernommene Mieterstellung verlangt"
    a.requestAppliesToThisSuccession,
  fact securitySource "Die übrigen auf die konkrete verlangte Sicherheit anwendbaren Bedingungen des § 551 sind geprüft"
    a.respectsOtherRequirementsOfSection551,
  match r.death.evaluated.tick? with
  | some time => a.overallAmount.withinCap a.security r.death.lease time a.monthlyRent
  | none => gap securitySource "Miete und Sicherheitsverlangen sind demselben rechtlichen Bewertungszeitpunkt zugeordnet"]

def LiabilityReview.findings (a : LiabilityReview) (r : SuccessorFile) (h : HeirReview) : List (Branch String) :=
  let subject := r.death.lease.key.subject ++ " · " ++ a.debt.id ++ " · " ++ a.party.person
  let time := r.death.evaluated.tick?
  [issue "563b-joint-liability" [jointDebtSource] subject
    "Die eingetretene oder fortsetzende Person haftet neben dem Erben als Gesamtschuldner für diese bis zum Tod entstandene Verbindlichkeit."
    (a.externalJointDebt r h) time,
   issue "563b-heir-alone-internally" [internalSource] subject
    "Im konkret geprüften Innenverhältnis haftet ohne eine andere Bestimmung der Erbe allein."
    (a.internalHeirAlone r h) time]

def AdvanceBenefit.finding (a : AdvanceBenefit) (r : SuccessorFile) (h : HeirReview) : Branch String :=
  issue "563b-transfer-prepayment-benefit" [advanceSource] (r.death.lease.key.subject ++ " · " ++ a.payment.id)
    (match a.resultingSavingOrGainCents.value? with
     | some n => s!"Den festgestellten Empfangsberechtigten sind aus der Vorauszahlung {n} Cent Vorteil herauszugeben."
     | none => "Die geschuldete Herausgabe bemisst sich nach dem für diesen Mietabschnitt festgestellten Vorteil.")
    (a.mustHandOver r h) r.death.evaluated.tick?

def SecurityDemand.finding (a : SecurityDemand) (r : SuccessorFile) : Branch String :=
  issue "563b-security-if-none-furnished" [securitySource] (r.death.lease.key.subject ++ " · " ++ a.party.person)
    "Der Vermieter kann die geprüfte Sicherheit im nach § 551 zulässigen Umfang verlangen."
    (a.permitted r) r.death.evaluated.tick?

namespace Examples

open ResidentialLeaseSuccession.Examples (child spouse key review time tick withoutSpouse survivors heirs)

private def entrant : ContinuingParty := ⟨key,review.id,child.person,.entrant⟩
private def survivingTenant : ContinuingParty := ⟨key,review.id,spouse.person,.survivingTenant⟩
private def earlier : EarlierDebt := ⟨key,review.id,"Rückständige Miete F45",key.landlord,key.tenant,.occurred (time 2027 2 9),.yes⟩
private def liability : LiabilityReview := ⟨entrant,earlier,"Birgit",.no⟩
private def laterDebt : LiabilityReview := {liability with debt := {earlier with aroseAt := .occurred (time 2027 3 9)}}
private def otherAllocation : LiabilityReview := {liability with otherInternalAllocationExists := .yes}
private def survivorLiability : LiabilityReview := {liability with party := survivingTenant}

private def rentInAdvance : PrepaidRent := ⟨key,review.id,"Vorauszahlung F13",key.tenant,key.landlord,
  .occurred (time 2026 12 20),time 2027 4 1,time 2027 5 1,.yes⟩
private def benefit : AdvanceBenefit := ⟨entrant,rentInAdvance,.allHeirs ["Birgit"],.found 80000,.yes⟩
private def unknownBenefit : AdvanceBenefit := {benefit with resultingSavingOrGainCents := .unknown}
private def priorMonth : AdvanceBenefit := {benefit with
  payment := {rentInAdvance with laterPeriodBegins := time 2027 2 1,laterPeriodEndsBefore := time 2027 3 1}}
private def benefitToOtherPerson : AdvanceBenefit := {benefit with payee := .allHeirs [spouse.person]}
private def twoHeirs : HeirReview := {heirs with persons := ["Birgit","Fatma"]}
private def benefitToBoth : AdvanceBenefit := {benefit with payee := .allHeirs ["Fatma","Birgit"]}
private def benefitToRepresentative : AdvanceBenefit := {benefit with payee := .authorizedRecipient "Birgit" .yes}

private def security : SecurityCommitment := ⟨⟨key,"Kaution J18"⟩,.money,.yes⟩
private def assessment : Tick := tick review.evaluated
private def demand : SecurityDemand := ⟨entrant,security,
  ⟨security.ref,assessment,.found 96000,.found (.separatelyDeclared 16000),.yes⟩,
  ⟨security.ref,assessment,.found 240000,.yes⟩,.no,.yes,.yes⟩
private def amountTooHigh : SecurityDemand := {demand with overallAmount := {demand.overallAmount with totalRequiredCents := .found 240001}}
private def priorSecurity : SecurityDemand := {demand with deceasedHadProvidedAnySecurity := .yes}
private def securityUnknown : SecurityDemand := {demand with deceasedHadProvidedAnySecurity := .unknown}
private def openBy (g : Guard) : Bool := !g.established && !g.established false

set_option maxHeartbeats 22000000
set_option maxRecDepth 8192

theorem earlier_lease_debt_and_internal_allocation_are_separate :
    (liability.externalJointDebt withoutSpouse heirs).established = true ∧
    (survivorLiability.externalJointDebt survivors heirs).established = true ∧
    (liability.internalHeirAlone withoutSpouse heirs).established = true ∧
    (otherAllocation.externalJointDebt withoutSpouse heirs).established = true ∧
    (otherAllocation.internalHeirAlone withoutSpouse heirs).established false = true ∧
    (laterDebt.externalJointDebt withoutSpouse heirs).established false = true ∧
    openBy ({liability with otherInternalAllocationExists := .unknown}.internalHeirAlone withoutSpouse heirs) = true := by decide

theorem advancement_covers_only_the_particular_benefit_beyond_death :
    (benefit.mustHandOver withoutSpouse heirs).established = true ∧
    openBy (unknownBenefit.mustHandOver withoutSpouse heirs) = true ∧
    (priorMonth.mustHandOver withoutSpouse heirs).established false = true ∧
    (benefitToOtherPerson.mustHandOver withoutSpouse heirs).established false = true ∧
    ({benefit with resultingSavingOrGainCents := .found 0}.mustHandOver withoutSpouse heirs).established false = true := by decide

theorem prepayment_benefit_is_surrendered_to_all_coheirs_or_to_their_authorized_recipient :
    (benefit.mustHandOver withoutSpouse twoHeirs).established false = true ∧
    (benefitToBoth.mustHandOver withoutSpouse twoHeirs).established = true ∧
    (benefitToRepresentative.mustHandOver withoutSpouse twoHeirs).established = true ∧
    openBy ({benefit with payee := .authorizedRecipient "Birgit" .unknown}.mustHandOver withoutSpouse twoHeirs) = true := by decide

theorem fresh_security_requires_known_absence_of_existing_security_and_satisfies_section_551 :
    (demand.permitted withoutSpouse).established = true ∧
    (amountTooHigh.permitted withoutSpouse).established false = true ∧
    (priorSecurity.permitted withoutSpouse).established false = true ∧
    openBy (securityUnknown.permitted withoutSpouse) = true ∧
    openBy ({demand with respectsOtherRequirementsOfSection551 := .unknown}.permitted withoutSpouse) = true := by decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"RLSC-" ++ id,description,findings,review.evaluated.tick?,[],[]⟩

def cases : List PackageCase := [
  demo "ALTE-MIETSCHULD-BEIM-EINTRITT" "Die neue Mietpartei und die Erbin sind verschiedene Personen. Die genau zugeordnete Februarmiete war bereits vor dem Tod zu zahlen."
    (liability.findings withoutSpouse heirs),
  demo "ALTE-MIETSCHULD-BEIM-MITMIETER" "Eine bereits mitmietende Person führt den Mietvertrag fort. Der Rückstand der verstorbenen Partei war vor dem Tod entstanden."
    (survivorLiability.findings survivors heirs),
  demo "SCHULD-ERST-NACH-DEM-TOD" "Die im sonst gleichen Vorgang geprüfte Verbindlichkeit ist nachweislich erst nach dem Tod entstanden."
    (laterDebt.findings withoutSpouse heirs),
  demo "ANDERE-BESTIMMUNG-FUER-DEN-INNENAUSGLEICH" "Für den internen Ausgleich gilt eine andere rechtliche Bestimmung. Die Gesamtschuld bleibt nach außen bestehen."
    (otherAllocation.findings withoutSpouse heirs),
  demo "ERSPARNIS-AUS-VORAUSZAHLUNG" "Der Verstorbene hatte die Miete für April im Voraus bezahlt. Die neu eingetretene Person erspart genau 800 Euro und schuldet sie der Erbin."
    [benefit.finding withoutSpouse heirs],
  demo "VORTEIL-NOCH-OFFEN" "Die Vorauszahlung für April ist belegt. Wie viel die eingetretene Person dadurch erspart oder erhalten hat, ist ungeklärt."
    [unknownBenefit.finding withoutSpouse heirs],
  demo "VORAUSZAHLUNG-FUER-FEBRUAR" "Der geprüfte Vorauszahlungsanteil betrifft ausschließlich Februar. Der Mieter verstarb erst im März."
    [priorMonth.finding withoutSpouse heirs],
  demo "VORTEIL-AN-EINEN-MITERBEN" "Zwei Erbinnen sind festgestellt. Die Herausgabe des gesamten Vorteils soll allein an eine der beiden erfolgen."
    [benefit.finding withoutSpouse twoHeirs],
  demo "VORTEIL-AN-ALLE-MITERBEN" "Die Herausgabe des gesamten Vorteils soll an beide festgestellten Miterbinnen gemeinschaftlich erfolgen."
    [benefitToBoth.finding withoutSpouse twoHeirs],
  demo "VORTEIL-AN-EMPFANGSBERECHTIGTE-MITERBIN" "Eine der beiden Erbinnen ist rechtlich zum Empfang des gesamten Vorteils für alle Erben berechtigt."
    [benefitToRepresentative.finding withoutSpouse twoHeirs],
  demo "SICHERHEIT-BIS-ZUR-OBERGRENZE" "Der verstorbene Mieter hatte keine Sicherheit geleistet. Die neue Forderung beträgt genau das Dreifache der Miete nach Abzug ausgewiesener Betriebskosten."
    [demand.finding withoutSpouse],
  demo "SICHERHEIT-EIN-CENT-ZU-HOCH" "Gegenüber dem Eintrittsberechtigten werden insgesamt 2400 Euro und ein Cent verlangt. Die Höchstgrenze beträgt 2400 Euro."
    [amountTooHigh.finding withoutSpouse],
  demo "VORGAENGER-HATTE-SICHERHEIT-GELEISTET" "Der verstorbene Mieter hatte bereits Sicherheit für dieses Mietverhältnis geleistet."
    [priorSecurity.finding withoutSpouse],
  demo "FRUEHERE-SICHERHEIT-UNGEKLAERT" "Ob der verstorbene Mieter Sicherheit für das Mietverhältnis geleistet hatte, ist ungeklärt."
    [securityUnknown.finding withoutSpouse]
]

end Examples

def package : Package := ⟨"residential-lease-succession-claims", "Haftung, Mietvorauszahlung und Sicherheit nach Tod des Mieters § 563b BGB", Examples.cases⟩

end GermanLegalLean.BGB.ResidentialLeaseSuccessionClaims
