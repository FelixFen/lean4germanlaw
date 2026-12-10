import GermanLegalLean.Statutes.BGB.TortPersonalDamage

namespace GermanLegalLean.BGB.TortThirdPartyDamage

open TortPersonalDamage (TortInjury InjuryKey PensionPosition)
open AnnuityPeriods (AnnuityKey Period LifeEvidence)
open Obligations (Datum)
open PerformanceBreach (Occurrence)
open PaidBusinessManagement (chronology)
open SuretyAgreement (fact gap)

abbrev funeralSource := "bgb.844.1.1.funeral_costs_are_replaced_for_the_person_obliged_to_pay"
abbrev supportSource := "bgb.844.2.1.cash_annuity_for_deprivation_of_maintenance_during_the_probable_remaining_life"
abbrev supportTermsSource := "bgb.844.2.1.sections_843_2_to_4_apply_correspondingly_to_the_support_annuity"
abbrev unbornSource := "bgb.844.2.2.a_conceived_but_unborn_beneficiary_is_included"
abbrev sufferingSource := "bgb.844.3.1.compensation_for_mental_suffering_of_a_person_in_a_particular_close_relationship"
abbrev relationshipSource := "bgb.844.3.2.the_listed_family_relationships_establish_a_rebuttable_presumption_of_closeness"
abbrev servicesSource := "bgb.845.1.cash_annuity_to_a_third_party_for_lost_legally_required_services"
abbrev servicesTermsSource := "bgb.845.2.sections_843_2_to_4_apply_correspondingly_to_the_services_annuity"

structure DeathRecord where
  injury : InjuryKey
  death : Occurrence
  deathCausedByThisInjury : Evidence := .unknown
  deriving Repr

def DeathRecord.established (fatal : DeathRecord) (injury : TortInjury) (asOf : Tick) (source : String) : Guard :=
  if fatal.injury != injury.key then gap source "Tod derselben ursprünglich verletzten Person aus dem geprüften Haftungsereignis"
  else .all [injury.established asOf source,
    fatal.death.observed asOf "Festgestellter Tod der konkret verletzten Person" [source],
    chronology source [fatal.death,injury.causingAct,injury.injury,injury.underlying.damage],
    .check "Der Todeszeitpunkt liegt zeitlich bei oder nach der ursprünglichen Verletzung" (injury.injury.atTime ≤ fatal.death.atTime),
    fact source "Gerade die festgestellte Verletzung führte zum Tod der betroffenen Person" fatal.deathCausedByThisInjury]

structure ThirdPartyKey where
  injury : InjuryKey
  claimant : String
  component : String
  deriving BEq, Repr

def ThirdPartyKey.matches (key : ThirdPartyKey) (injury : TortInjury) : Bool :=
  key.injury == injury.key && !key.component.isEmpty && !key.claimant.isEmpty &&
    key.claimant != injury.key.injured && key.claimant != injury.key.debtor

def ThirdPartyKey.asAnnuity (key : ThirdPartyKey) : AnnuityKey :=
  ⟨key.component,key.injury.debtor,key.claimant⟩

inductive FuneralDuty where
  | heir (heirOfThisDeceased : Evidence)
  | otherBasis (law : String) (owesTheExactCostsUnderThisLaw : Evidence)
  | unknown | disputed
  deriving Repr

structure FuneralCost where
  key : ThirdPartyKey
  charge : String
  costWasForTheConcreteBurial : Evidence := .unknown
  legallyRequiredToBearCosts : FuneralDuty := .unknown
  amount : Datum Nat := .unknown
  deriving Repr

def FuneralCost.compensation (record : FuneralCost) (injury : TortInjury) (fatal : DeathRecord) (asOf : Tick) : Guard :=
  if !record.key.matches injury then gap funeralSource "Kostenträger und Kosten der Beerdigung gerade der konkret getöteten Person"
  else .all [fatal.established injury asOf funeralSource,
    .check "Die konkrete Beerdigungskostenposition ist bezeichnet" !record.charge.isEmpty,
    fact funeralSource "Die Position gehört zur Beerdigung der im Schadensfall getöteten Person"
      record.costWasForTheConcreteBurial,
    match record.legallyRequiredToBearCosts with
    | .heir heir => fact funeralSource "Die fordernde Person trägt als nachgewiesener Erbe nach § 1968 die konkreten Kosten" heir
    | .otherBasis law established => .all [
      .check "Die anderweitige Kostentragungspflicht ist rechtlich bezeichnet" !law.isEmpty,
      fact funeralSource "Die fordernde Person trägt nach der bezeichneten Rechtsgrundlage diese Kosten" established]
    | .unknown => gap funeralSource "Rechtliche Kostentragungspflicht der fordernden Person"
    | .disputed => fact funeralSource "Die rechtliche Kostentragungspflicht der fordernden Person ist streitig" .disputed]

inductive BeneficiaryAtInjury where
  | alreadyBorn (person : String) (birth : Occurrence) (alreadyBornAtSameMark : Evidence)
  | conceivedUnborn (person : String) (conception : Occurrence) (alreadyConceivedAtSameMark : Evidence)
      (stillUnbornAtInjury : Evidence)
  | unknown | disputed
  deriving Repr

def BeneficiaryAtInjury.eligible (status : BeneficiaryAtInjury) (claimant : String) (injury : TortInjury) (asOf : Tick) : Guard :=
  match status with
  | .alreadyBorn person birth sameMark =>
    if person != claimant then gap supportSource "Festgestellte Geburtszeit gerade der unterhaltsberechtigten Person"
    else .all [birth.observed asOf "Festgestellte Geburt der unterhaltsberechtigten Person" [supportSource],
      chronology supportSource [birth,injury.injury],
      if birth.atTime == injury.injury.atTime then
        fact supportSource "Zum Zeitpunkt der Verletzung war die berechtigte Person bereits geboren" sameMark
      else .check "Die Geburt ging der Verletzung voraus" (birth.atTime < injury.injury.atTime)]
  | .conceivedUnborn person conception sameMark unborn =>
    if person != claimant then gap unbornSource "Belegte Zeugung gerade der unterhaltsberechtigten Person"
    else .all [
    conception.observed asOf "Belegter Zeitpunkt der Zeugung der unterhaltsberechtigten Person" [unbornSource],
    chronology unbornSource [conception,injury.injury],
    if conception.atTime == injury.injury.atTime then
      fact unbornSource "Zum Zeitpunkt der Verletzung war das Kind bereits gezeugt" sameMark
    else .check "Die Zeugung ging der Verletzung voraus" (conception.atTime < injury.injury.atTime),
    fact unbornSource "Bei der Verletzung war das gezeugte Kind noch nicht geboren" unborn]
  | .unknown => gap supportSource "Zeitbezogene Stellung der unterhaltsberechtigten Person"
  | .disputed => fact supportSource "Stellung der unterhaltsberechtigten Person ist streitig" .disputed

structure LostMaintenance where
  key : ThirdPartyKey
  relationship : String
  relationAt : Tick
  lifeStatus : BeneficiaryAtInjury
  relationshipExistedAtInjury : Evidence := .unknown
  owedStatutorySupportUnderThisRelationship : Evidence := .unknown
  mightLaterOweStatutorySupportUnderThisRelationship : Evidence := .unknown
  lostEntitlementToSupportBecauseOfThisDeath : Evidence := .unknown
  wouldOweMaintenanceDuringProbableLifetime : Evidence := .unknown
  earliestSupportPeriod : Datum Tick := .unknown
  deriving Repr

def LostMaintenance.basis (record : LostMaintenance) (injury : TortInjury) (fatal : DeathRecord) (asOf : Tick) : Guard :=
  if !record.key.matches injury || record.relationAt != injury.injury.atTime then
    gap supportSource "Unterhaltsverhältnis der konkret benannten Person zum Getöteten bei der Verletzung"
  else .all [fatal.established injury asOf supportSource,
    .check "Das konkrete gesetzliche Unterhaltsverhältnis ist bezeichnet" !record.relationship.isEmpty,
    record.lifeStatus.eligible record.key.claimant injury asOf,
    fact supportSource "Die Beziehung zum Getöteten bestand bei der Verletzung" record.relationshipExistedAtInjury,
    .any [fact supportSource "Der Getötete schuldete kraft Gesetzes bereits Unterhalt aus dieser Beziehung"
        record.owedStatutorySupportUnderThisRelationship,
      fact supportSource "Die bereits bestehende Beziehung konnte später eine gesetzliche Unterhaltspflicht begründen"
        record.mightLaterOweStatutorySupportUnderThisRelationship],
    fact supportSource "Durch gerade diese Tötung wurde das Recht auf Unterhalt entzogen"
      record.lostEntitlementToSupportBecauseOfThisDeath,
    fact supportSource "Während der mutmaßlichen Lebensdauer des Getöteten wäre der Unterhalt rechtlich geschuldet"
      record.wouldOweMaintenanceDuringProbableLifetime]

def LostMaintenance.position (record : LostMaintenance) (injury : TortInjury) (fatal : DeathRecord) (asOf : Tick) :
    PensionPosition :=
  let start := match record.earliestSupportPeriod with
    | .found first => if fatal.death.atTime ≤ first then .found first else .disputed
    | other => other
  ⟨record.key.asAnnuity,record.basis injury fatal asOf,asOf,start,injury.underlying.maximum.map (⟨injury.key.loss,·⟩)⟩

structure MaintenanceProjection where
  claim : ThirdPartyKey
  interval : String
  starts : Tick
  ends : Tick
  reviewedAt : Tick
  expectedEndOfLifeWithoutTheInjury : Datum Tick := .unknown
  uniformMonthlyAmount : Datum Nat := .unknown
  wholeMonthsWithStatutorySupport : Datum Nat := .unknown
  hypotheticalSupportAmountsAndMonthsAreFullyAssessed : Evidence := .unknown
  deriving Repr

def MaintenanceProjection.projectedSubtotal (projection : MaintenanceProjection) (record : LostMaintenance)
    (pension : PensionPosition) (period : Period) (asOf : Tick) : Datum Nat :=
  if projection.claim != record.key || projection.interval != period.interval || projection.reviewedAt != asOf ||
      projection.starts != period.startingAt || projection.ends != period.endingAt ||
      !(pension.cashPeriod period asOf supportTermsSource).established then .unknown
  else match projection.expectedEndOfLifeWithoutTheInjury with
  | .disputed => .disputed
  | .unknown => .unknown
  | .found projectedEnd =>
    if projectedEnd ≤ period.startingAt then .found 0
    else if projection.hypotheticalSupportAmountsAndMonthsAreFullyAssessed == .disputed then .disputed
    else if projection.hypotheticalSupportAmountsAndMonthsAreFullyAssessed != .yes then .unknown
    else match projection.uniformMonthlyAmount,projection.wholeMonthsWithStatutorySupport with
    | .found monthly,.found months =>
      if months > 3 || (months == 3 && period.endingAt > projectedEnd) then .disputed else .found (monthly * months)
    | .disputed,_ | _,.disputed => .disputed
    | _,_ => .unknown

def LostMaintenance.moneyForPeriod (record : LostMaintenance) (injury : TortInjury) (fatal : DeathRecord)
    (period : Period) (projection : MaintenanceProjection) (life : LifeEvidence) (asOf : Tick)
    (balance : Option TortPersonalDamage.LiabilityLimitReview := none) : Datum Nat :=
  let pension := record.position injury fatal asOf
  let total := projection.projectedSubtotal record pension period asOf
  pension.moneyForPeriod {period with totalMoneyForThePeriod := total} life asOf balance supportTermsSource

inductive CloseRelationKind where
  | spouse | registeredPartner | parent | child | other
  deriving BEq, Repr

def CloseRelationKind.presumed : CloseRelationKind → Bool
  | .spouse | .registeredPartner | .parent | .child => true
  | .other => false

structure PersonalRelation where
  key : ThirdPartyKey
  assessedAtInjury : Tick
  kind : CloseRelationKind
  statusAtInjuryConfirmed : Evidence := .unknown
  independentProofOfParticularCloseness : Evidence := .unknown
  legalPresumptionRebutted : Evidence := .unknown
  deriving Repr

def PersonalRelation.presumption (relation : PersonalRelation) (key : ThirdPartyKey) (injury : TortInjury) : Guard :=
  if relation.key != key || relation.assessedAtInjury != injury.injury.atTime then
    gap relationshipSource "Familienstand gerade der bezeichneten Person bei der ursprünglichen Verletzung"
  else .all [.check "Die Beziehung gehört zu den vier gesetzlich benannten Familienpositionen" relation.kind.presumed,
    fact relationshipSource "Die konkrete Familienposition zum Getöteten bestand bei der Verletzung"
      relation.statusAtInjuryConfirmed]

def PersonalRelation.closeness (relation : PersonalRelation) (key : ThirdPartyKey) (injury : TortInjury) : Guard :=
  if relation.key != key || relation.assessedAtInjury != injury.injury.atTime then
    gap sufferingSource "Persönliches Näheverhältnis zum Getöteten bei der ursprünglichen Verletzung"
  else
    let explicit := relation.independentProofOfParticularCloseness
    let presumed := relation.presumption key injury
    let rebutted := if presumed.established false then .no else relation.legalPresumptionRebutted
    if explicit == .disputed || (explicit == .yes && rebutted == .yes) then
      fact sufferingSource "Widersprechende Belege zum besonderen persönlichen Näheverhältnis" .disputed
    else if explicit == .no || rebutted == .yes then
      fact sufferingSource "Das besondere persönliche Näheverhältnis ist widerlegt" .no
    else .any [fact sufferingSource "Das besondere persönliche Näheverhältnis ist eigenständig nachgewiesen" explicit,
      .all [presumed,.deny (fact relationshipSource "Die gesetzliche Vermutung wurde rechtlich wirksam widerlegt" rebutted)]]

structure BereavementCompensation where
  key : ThirdPartyKey
  relationship : PersonalRelation
  actualMentalSufferingFromThisDeath : Evidence := .unknown
  proportionateSum : Datum Nat := .unknown
  appropriateSumAssessed : Evidence := .unknown
  deriving Repr

def BereavementCompensation.basis (record : BereavementCompensation) (injury : TortInjury) (fatal : DeathRecord)
    (asOf : Tick) : Guard :=
  if !record.key.matches injury then gap sufferingSource "Hinterbliebene Person und genau bezeichnetes Leid aus dieser Tötung"
  else .all [fatal.established injury asOf sufferingSource,record.relationship.closeness record.key injury,
    fact sufferingSource "Die konkret hinterbliebene Person hat durch diese Tötung seelisches Leid erlitten"
      record.actualMentalSufferingFromThisDeath]

def BereavementCompensation.appropriateAmount (record : BereavementCompensation) (injury : TortInjury) (fatal : DeathRecord)
    (asOf : Tick) : Datum Nat :=
  if (record.basis injury fatal asOf).established && record.appropriateSumAssessed == .yes then record.proportionateSum
  else .unknown

inductive ServiceSetting where | household | business
  deriving BEq, Repr

structure FamilyServiceDuty where
  key : ThirdPartyKey
  assessedWhenInjured : Tick
  parentChildRelation : Evidence := .unknown
  childBelongsToParentsHousehold : Evidence := .unknown
  raisedByClaimant : Evidence := .unknown
  maintainedByClaimant : Evidence := .unknown
  servicesAppropriateToStrengthAndPosition : Evidence := .unknown
  deriving Repr

def FamilyServiceDuty.established (duty : FamilyServiceDuty) (key : ThirdPartyKey) (injury : TortInjury) : Guard :=
  if duty.key != key || duty.assessedWhenInjured != injury.injury.atTime then
    gap servicesSource "Eltern-Kind-Verhältnis und Dienstpflicht für diesen Haushalt bei der Verletzung"
  else .all [
    fact servicesSource "Die unter den konkreten Umständen diensterwartende Person ist Elternteil der verletzten Person"
      duty.parentChildRelation,
    fact servicesSource "Das Kind gehört zum elterlichen Haushalt" duty.childBelongsToParentsHousehold,
    .any [fact servicesSource "Das Kind wird von der fordernden Elternperson erzogen" duty.raisedByClaimant,
      fact servicesSource "Das Kind wird von der fordernden Elternperson unterhalten" duty.maintainedByClaimant],
    fact servicesSource "Die konkret geschuldeten Dienste in Hauswesen oder Geschäft entsprechen Kräften und Lebensstellung des Kindes"
      duty.servicesAppropriateToStrengthAndPosition]

inductive ServiceDuty where
  | family (relation : FamilyServiceDuty)
  | otherStatute (law : String) (owesByLaw : Evidence)
  | agreementOnly | voluntary | unknown | disputed
  deriving Repr

inductive ServiceInjury where
  | fatal (death : DeathRecord)
  | nonfatal
  deriving Repr

structure LostServices where
  key : ThirdPartyKey
  legallyDemandedService : String
  duties : ServiceDuty
  setting : ServiceSetting
  assessedAtInjury : Tick
  cause : ServiceInjury
  lostAt : Occurrence
  dutyInThisCreditorsHouseholdOrBusiness : Evidence := .unknown
  servicesLostBecauseOfThisInjury : Evidence := .unknown
  deriving Repr

def LostServices.legalDuty (record : LostServices) (injury : TortInjury) : Guard :=
  match record.duties with
  | .family relation => relation.established record.key injury
  | .otherStatute law proved => .all [
    .check "Die gesetzliche Grundlage der Dienstpflicht ist bezeichnet" !law.isEmpty,
    fact servicesSource "Die verletzte Person war gerade der fordernden Person kraft dieser Vorschrift zu den Diensten verpflichtet" proved]
  | .agreementOnly | .voluntary => .bottom
  | .unknown => gap servicesSource "Gesetzliche Pflicht zu den konkret verlorenen Diensten"
  | .disputed => fact servicesSource "Gesetzliche Pflicht zu den Diensten ist streitig" .disputed

def LostServices.basis (record : LostServices) (injury : TortInjury) (asOf : Tick) : Guard :=
  if !record.key.matches injury || record.assessedAtInjury != injury.injury.atTime then
    gap servicesSource "Dienste der konkret verletzten Person für dieselbe begünstigte Person bei der Verletzung"
  else .all [record.legalDuty injury,
    match record.cause with
    | .fatal death => .all [death.established injury asOf servicesSource,
        chronology servicesSource [record.lostAt,death.death],
        .check "Die konkret verlorenen Dienste wären nach der Tötung erbracht worden" (death.death.atTime ≤ record.lostAt.atTime)]
    | .nonfatal => .all [injury.established asOf servicesSource,
        .check "Die Verletzung betrifft Körper, Gesundheit oder Freiheit"
          (injury.kind == .body || injury.kind == .health || injury.kind == .deprivationOfLiberty),
        .check "Die konkret verlorenen Dienste wären nach der Verletzung erbracht worden"
          (injury.injury.atTime ≤ record.lostAt.atTime)],
    .check "Der konkrete Dienst ist bezeichnet" !record.legallyDemandedService.isEmpty,
    fact servicesSource (match record.setting with
      | .household => "Die geschuldeten Dienste betrafen das Hauswesen der berechtigten Person"
      | .business => "Die geschuldeten Dienste betrafen das Gewerbe der berechtigten Person")
      record.dutyInThisCreditorsHouseholdOrBusiness,
    record.lostAt.observed asOf "Feststehender Entgang der geschuldeten Tätigkeit" [servicesSource],
    chronology servicesSource [record.lostAt,injury.injury,injury.causingAct],
    fact servicesSource "Die geschuldeten Dienste sind gerade aufgrund dieser Verletzung oder Tötung entgangen"
      record.servicesLostBecauseOfThisInjury]

def LostServices.position (record : LostServices) (injury : TortInjury) (asOf : Tick) : PensionPosition :=
  ⟨record.key.asAnnuity,record.basis injury asOf,asOf,.found record.lostAt.atTime,
    injury.underlying.maximum.map (⟨injury.key.loss,·⟩)⟩

end GermanLegalLean.BGB.TortThirdPartyDamage
