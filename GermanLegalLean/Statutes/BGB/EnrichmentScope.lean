import GermanLegalLean.Statutes.BGB.UnauthorizedEnrichment
import GermanLegalLean.Statutes.BGB.ProhibitedRestitution
import GermanLegalLean.Statutes.BGB.BusinessManagementBenefits
import GermanLegalLean.Statutes.BGB.TortRestitutionAfterLimitation

namespace GermanLegalLean.BGB.EnrichmentScope

open EnrichmentClaims (Benefit BenefitKey)
open EnrichmentDefences (RecoveryReview RecoveryBasis)
open UnauthorizedEnrichment (Disposition DispositionGain DirectLegalGain PaymentToNoncreditor)
open ProhibitedRestitution (ProhibitedPerformance UndertakingConnection)
open PerformanceBreach (Occurrence)
open PaidBusinessManagement (chronology)
open SuretyAgreement (fact gap)
open Obligations (Datum)

abbrev yieldsSource := "bgb.818.1.1.actual-yields-are-included-in-restitution"
abbrev rightsSource := "bgb.818.1.1.what-is-acquired-under-the-obtained-right-is-included"
abbrev replacementSource := "bgb.818.1.1.replacement-for-destruction-damage-or-deprivation-is-included"
abbrev natureSource := "bgb.818.2.1.value-replaces-return-impossible-by-the-nature-of-the-benefit"
abbrev anotherReasonSource := "bgb.818.2.1.value-replaces-return-when-the-recipient-cannot-restore-for-another-reason"
abbrev balanceSource := "bgb.818.3.1.restitution-and-value-are-excluded-to-the-extent-enrichment-is-gone"

inductive RestitutionBasis where
  | enrichment (review : RecoveryReview) (basis : RecoveryBasis)
  | disposal (record : Disposition) (gain : DispositionGain)
  | gratuitousDisposal (record : Disposition) (gain : DirectLegalGain)
  | paidToNoncreditor (payment : PaymentToNoncreditor)
  | prohibitedAcceptance (record : ProhibitedPerformance) (connection : UndertakingConnection)
  | managementWithoutMandate (record : BusinessManagementBenefits.Restitution)
  | survivingTortRestitution (record : TortRestitutionAfterLimitation.SurvivingRestitution)
  deriving Repr

def RestitutionBasis.original : RestitutionBasis → Benefit
  | .enrichment review _ => review.enrichment.benefit
  | .disposal _ gain => gain.obtained
  | .gratuitousDisposal _ gain => gain.benefit.obtained
  | .paidToNoncreditor payment => payment.received
  | .prohibitedAcceptance record _ => record.acceptance.enrichment.benefit
  | .managementWithoutMandate record => record.benefit
  | .survivingTortRestitution record => record.gain.gained

def RestitutionBasis.established : RestitutionBasis → Tick → Guard
  | .enrichment review basis,asOf => review.recovery basis asOf
  | .disposal record gain,asOf => gain.disposerMustSurrender record asOf
  | .gratuitousDisposal record gain,asOf => gain.beneficiaryMustSurrender record asOf
  | .paidToNoncreditor payment,asOf => payment.recipientMustSurrender asOf
  | .prohibitedAcceptance record connection,asOf => record.recovery connection asOf
  | .managementWithoutMandate record,asOf => record.surrender asOf
  | .survivingTortRestitution record,asOf => record.current asOf

inductive ReplacementCause where
  | destruction | damage | deprivation
  deriving BEq, Repr

def ReplacementCause.text : ReplacementCause → String
  | .destruction => "Zerstörung"
  | .damage => "Beschädigung"
  | .deprivation => "Entziehung"

inductive FurtherBenefitKind where
  | yield (fruitOrUse : String) (actualYieldFromOriginal : Evidence)
  | fromObtainedRight (origin : BenefitKey) (identifiedRight : String) (fromThisRight : Evidence)
  | replacement (reason : ReplacementCause) (affected : BenefitKey) (event : Occurrence)
      (compensationFromThatOccurrence : Evidence)
  deriving Repr

structure FurtherBenefit where
  original : BenefitKey
  acquired : Benefit
  kind : FurtherBenefitKind
  deriving Repr

def FurtherBenefit.source (extra : FurtherBenefit) : String :=
  match extra.kind with
  | .yield .. => yieldsSource
  | .fromObtainedRight .. => rightsSource
  | .replacement .. => replacementSource

def FurtherBenefit.included (extra : FurtherBenefit) (basis : RestitutionBasis) (asOf : Tick) : Guard :=
  let original := basis.original
  let source := extra.source
  if extra.original != original.key || extra.acquired.key == original.key ||
      extra.acquired.key.claimant != original.key.claimant || extra.acquired.key.recipient != original.key.recipient then
    gap source "Erlangte Nutzung oder Ersatz gerade für den bezeichneten Ausgangsvorteil und dieselben Beteiligten"
  else .all [basis.established asOf,extra.acquired.acquired asOf source,
    chronology source [original.received,extra.acquired.received],
    .check "Der weitere Vorteil entstand aus dem bereits empfangenen Ausgangsvorteil"
      (original.received.atTime ≤ extra.acquired.received.atTime),
    match extra.kind with
    | .yield use actual => .all [.check "Die konkrete Nutzung ist bezeichnet" !use.isEmpty,
        fact source ("Tatsächlich gezogene Nutzung aus dem empfangenen Vorteil " ++ use) actual]
    | .fromObtainedRight key right derived =>
      if key != original.key || right.isEmpty then gap source "Bezeichnung des zugeordneten erlangten Rechts"
      else fact source ("Der weitere Vorteil wurde auf Grund des erlangten Rechts erworben " ++ right) derived
    | .replacement reason affected event compensation =>
      if affected != original.key then gap source "Das ersatzauslösende Ereignis betrifft den ursprünglich erworbenen Gegenstand"
      else .all [event.observed asOf (reason.text ++ " des konkret erlangten Gegenstands") [source],
        chronology source [original.received,event,extra.acquired.received],
        .check "Erwerb des Gegenstands, Ersatzereignis und Zufluss des Ersatzes folgen einander"
          (original.received.atTime ≤ event.atTime && event.atTime ≤ extra.acquired.received.atTime),
        fact source ("Zufluss gerade als Ersatz für " ++ reason.text ++ " des bezeichneten Gegenstands") compensation]]

inductive RestitutionItem where
  | original (basis : RestitutionBasis)
  | further (basis : RestitutionBasis) (benefit : FurtherBenefit)
  deriving Repr

def RestitutionItem.benefit : RestitutionItem → Benefit
  | .original basis => basis.original
  | .further _ extra => extra.acquired

def RestitutionItem.established : RestitutionItem → Tick → Guard
  | .original basis,time => basis.established time
  | .further basis extra,time => extra.included basis time

inductive InabilityGround where | nature | other
  deriving BEq, Repr

structure AbilityAtReview where
  item : BenefitKey
  testedAt : Tick
  capableOfReturn : Evidence := .unknown
  impossibleByNature : Evidence := .unknown
  cannotReturnForAnotherReason : Evidence := .unknown
  otherReason : String := ""
  deriving Repr

def AbilityAtReview.valueInstead (ability : AbilityAtReview) (item : RestitutionItem)
    (basis : InabilityGround) (asOf : Tick) : Guard :=
  let (source,condition) := match basis with
    | .nature => (natureSource,ability.impossibleByNature)
    | .other => (anotherReasonSource,ability.cannotReturnForAnotherReason)
  if ability.item != item.benefit.key || ability.testedAt != asOf then
    gap source "Konkrete Rückgabemöglichkeit des zugeordneten Vorteils am maßgeblichen Stichtag"
  else .all [item.established asOf,
    if ability.capableOfReturn == .disputed || (ability.capableOfReturn == .yes && condition == .yes) then
      fact source "Belege zur tatsächlichen Möglichkeit der gegenständlichen Herausgabe widersprechen sich" .disputed
    else if ability.capableOfReturn == .yes then .bottom
    else .all [fact source "Die bezeichnete gesetzliche Ursache hindert die Herausgabe des konkreten Vorteils" condition,
      match basis with
      | .nature => .top
      | .other => .check "Der andere konkrete Grund ist bezeichnet" !ability.otherReason.isEmpty]]

inductive RemainingExtent where
  | full | exhausted
  | amount (currency : String) (remainingMinorUnits : Nat)
  | unknown | disputed
  deriving Repr

structure BalanceAtReview where
  item : BenefitKey
  determinedAt : Tick
  entireRelevantBalanceAccountedFor : Evidence := .unknown
  subjectToTheResidualEnrichmentRule : Evidence := .unknown
  remains : RemainingExtent
  deriving Repr

def BalanceAtReview.appliesTo (balance : BalanceAtReview) (item : BenefitKey) (asOf : Tick) : Guard :=
  if balance.item != item || balance.determinedAt != asOf then
    gap balanceSource "Feststellung der fortbestehenden Bereicherung für gerade diesen Vorteil und Stichtag"
  else .all [
    fact balanceSource "Die rechtlich verbliebene Bereicherung bestimmt den Umfang der hier geprüften Herausgabepflicht"
      balance.subjectToTheResidualEnrichmentRule,
    fact balanceSource "Die rechtlich weiter vorhandene Bereicherung aus genau diesem Vorteil wurde vollständig bewertet"
      balance.entireRelevantBalanceAccountedFor]

def BalanceAtReview.applicable (balance : BalanceAtReview) (item : RestitutionItem) (asOf : Tick) : Guard :=
  .all [item.established asOf,balance.appliesTo item.benefit.key asOf]

def RemainingExtent.cap (balance : RemainingExtent) (currency : String) (full : Nat) : Datum Nat :=
  match balance with
  | .full => .found full
  | .exhausted => .found 0
  | .amount localCurrency units => if localCurrency != currency then .unknown else .found (min units full)
  | .disputed => .disputed
  | .unknown => .unknown

structure Valuation where
  item : BenefitKey
  currency : String
  assessment : Occurrence
  valueAsOf : Tick
  fullValue : Datum Nat
  usesLegallyRelevantBasis : Evidence := .unknown
  deriving Repr

def Valuation.applies (valuation : Valuation) (item : RestitutionItem) (asOf : Tick) : Guard :=
  if valuation.item != item.benefit.key || valuation.currency.isEmpty then
    gap balanceSource "Rechtlich maßgebliche Wertermittlung genau des erfassten Vorteils und seiner Währung"
  else .all [valuation.assessment.observed asOf "Vorliegender Nachweis der Wertermittlung" [balanceSource],
    .check s!"Maßgeblicher Wert bezieht sich auf t={valuation.valueAsOf}" (valuation.valueAsOf ≤ asOf),
    fact balanceSource "Die Wertersatzbewertung nutzt die rechtlich maßgebliche Grundlage und den maßgeblichen Stichtag"
      valuation.usesLegallyRelevantBasis]

def BalanceAtReview.limitsRestitution (balance : BalanceAtReview) (item : RestitutionItem)
    (valuation : Valuation) (asOf : Tick) : Guard :=
  .all [balance.applicable item asOf,match balance.remains with
    | .full => .bottom
    | .exhausted => .top
    | .amount currency amount =>
      if currency != valuation.currency || currency.isEmpty then gap balanceSource "Vergleichbare Bewertung in derselben Währung"
      else .all [valuation.applies item asOf,
        match valuation.fullValue with
        | .found full => .check "Die belegte Restbereicherung ist geringer als der vollständig ermittelte Wert" (amount < full)
        | .disputed => fact balanceSource "Der vollständige Wert des erlangten Vorteils ist streitig" .disputed
        | .unknown => gap balanceSource "Vollständiger Wert des erlangten Vorteils zur Prüfung einer bezifferten Kürzung"]
    | .unknown => gap balanceSource "Vollständig oder teilweise verbliebener Vermögensvorteil"
    | .disputed => fact balanceSource "Der Umfang der noch vorhandenen Bereicherung ist streitig" .disputed]

def BalanceAtReview.cappedValue (balance : BalanceAtReview) (item : RestitutionItem) (valuation : Valuation)
    (asOf : Tick) : Datum Nat :=
  if !(balance.applicable item asOf).established then .unknown
  else if let .exhausted := balance.remains then .found 0
  else if !(valuation.applies item asOf).established then .unknown
  else
    match balance.remains,valuation.fullValue with
    | extent,.found full => extent.cap valuation.currency full
    | .disputed,_ | _,.disputed => .disputed
    | _,_ => .unknown

def BalanceAtReview.replacementAmount (balance : BalanceAtReview) (ability : AbilityAtReview)
    (item : RestitutionItem) (valuation : Valuation) (asOf : Tick) : Datum Nat :=
  let grounds := Guard.any [ability.valueInstead item .nature asOf,ability.valueInstead item .other asOf]
  if grounds.established then balance.cappedValue item valuation asOf else .unknown

end GermanLegalLean.BGB.EnrichmentScope
