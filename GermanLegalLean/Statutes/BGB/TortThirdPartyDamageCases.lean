import GermanLegalLean.Statutes.BGB.TortThirdPartyDamage
import GermanLegalLean.Statutes.BGB.TortPersonalDamageCases

namespace GermanLegalLean.BGB.TortThirdPartyDamageCases

open TortPersonalDamage (PensionPosition SecurityReview CapitalReview OtherMaintenance)
open TortPersonalDamageCases (harmed harmKey)
open TortFoundationsCases (event asOf)
open TortThirdPartyDamage
open AnnuityPeriods (Period LifeEvidence)

def fatal : DeathRecord := ⟨harmKey,event "Lea stirbt an der Verletzung" 125,.yes⟩
def funeral : FuneralCost := ⟨⟨harmKey,"Hans","Kosten der Beerdigung von Lea"⟩,"Bestattungsleistung",.yes,.heir .yes,.found 3400⟩
private def unbornKey : ThirdPartyKey := ⟨harmKey,"Kai","Unterhaltsverlust Kai"⟩
private def lostSupport : LostMaintenance :=
  ⟨unbornKey,"Gesetzlicher Unterhalt eines Kindes",105,.conceivedUnborn "Kai" (event "Festgestellte Zeugung Kai" 90) .unknown .yes,
    .yes,.no,.yes,.yes,.yes,.found 125⟩
private def conceivedLater : LostMaintenance :=
  {lostSupport with lifeStatus := .conceivedUnborn "Kai" (event "Spätere Zeugung" 110) .unknown .yes}
private def anotherChild : LostMaintenance :=
  {lostSupport with lifeStatus := .conceivedUnborn "Jona" (event "Zeugung Jona" 90) .unknown .yes}
private def supportPension := lostSupport.position harmed fatal asOf
private def quarter : Period := ⟨supportPension.key,"Erster Unterhaltsabschnitt",125,210,.money "EUR" .yes,.unknown⟩
private def projection : MaintenanceProjection :=
  ⟨unbornKey,quarter.interval,125,210,asOf,.found 320,.found 4200,.found 3,.yes⟩
private def survived : LifeEvidence := .observedAtStart "Kai" quarter.interval 125 .yes
private def quarterCap : CapitalReview := ⟨supportPension.key,asOf,.yes⟩
private def supportSecurity : SecurityReview := ⟨supportPension.key,asOf,.yes,"Bürgschaft",.yes,.found 12000,.yes⟩
private def concurrentSupport : OtherMaintenance := ⟨supportPension.key,"Zweites Elternteil",asOf,.yes⟩

def bereave : BereavementCompensation :=
  let key : ThirdPartyKey := ⟨harmKey,"Robin","Seelisches Leid nach Leas Tod"⟩
  ⟨key,⟨key,105,.spouse,.yes,.unknown,.no⟩,.yes,.found 3000,.yes⟩
private def separatelyClose : BereavementCompensation := {bereave with
  relationship.kind := .other
  relationship.independentProofOfParticularCloseness := .yes}

private def parentKey : ThirdPartyKey := ⟨harmKey,"Maja","Entgangene häusliche Dienste"⟩
private def household : FamilyServiceDuty := ⟨parentKey,105,.yes,.yes,.no,.yes,.yes⟩
def services : LostServices :=
  ⟨parentKey,"Mithilfe im Haushalt",.family household,.household,105,.nonfatal,
    event "Häusliche Hilfe fällt konkret aus" 117,.yes,.yes⟩
private def servicePension := services.position harmed asOf
private def serviceQuarter : Period := ⟨servicePension.key,"Erster Diensteabschnitt",117,205,.money "EUR" .yes,.found 1500⟩
private def serviceCap : CapitalReview := ⟨servicePension.key,asOf,.yes⟩
private def serviceSecurity : SecurityReview := ⟨servicePension.key,asOf,.yes,"Garantie",.yes,.found 2000,.yes⟩
private def serviceMaintenance : OtherMaintenance := ⟨servicePension.key,"Juri",asOf,.yes⟩
private def isOpen (guard : Guard) : Bool := !guard.established && !guard.established false

theorem the_funeral_claim_belongs_to_the_legally_obliged_payer :
    (funeral.compensation harmed fatal asOf).established ∧
    ({funeral with legallyRequiredToBearCosts := .heir .no}.compensation harmed fatal asOf).established false ∧
    isOpen ({funeral with legallyRequiredToBearCosts := .unknown}.compensation harmed fatal asOf) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

theorem support_of_a_conceived_child_and_the_counterfactual_pension_have_separate_evidence :
    (lostSupport.basis harmed fatal asOf).established ∧
    lostSupport.moneyForPeriod harmed fatal quarter projection survived asOf = .found 12600 ∧
    (conceivedLater.basis harmed fatal asOf).established false ∧
    isOpen (anotherChild.basis harmed fatal asOf) ∧
    (quarterCap.mayDemandInstead supportPension asOf supportTermsSource).established ∧
    (supportSecurity.specificSecurity supportPension asOf supportTermsSource).established ∧
    (concurrentSupport.coexists supportPension asOf supportTermsSource).established := by
  refine ⟨?_, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem closeness_can_be_separately_established_or_presumed_until_rebutted :
    bereave.appropriateAmount harmed fatal asOf = .found 3000 ∧
    (separatelyClose.basis harmed fatal asOf).established ∧
    ({bereave with relationship.legalPresumptionRebutted := .yes}.basis harmed fatal asOf).established false ∧
    isOpen ({bereave with relationship.assessedAtInjury := 125}.basis harmed fatal asOf) := by
  refine ⟨rfl, ?_, ?_, ?_⟩ <;> decide

theorem lost_services_require_a_legal_duty_and_have_their_own_qualified_annuity :
    (services.basis harmed asOf).established ∧
    (services.basis {harmed with kind := .deprivationOfLiberty} asOf).established ∧
    ({services with duties := .agreementOnly}.basis harmed asOf).established false ∧
    (servicePension.cashPeriod serviceQuarter asOf servicesTermsSource).established ∧
    (serviceSecurity.specificSecurity servicePension asOf servicesTermsSource).established ∧
    (serviceCap.mayDemandInstead servicePension asOf servicesTermsSource).established ∧
    (serviceMaintenance.coexists servicePension asOf servicesTermsSource).established := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

private def row (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"tort-third-party-" ++ id,description,findings,some asOf,[],[]⟩

private def finding (id source subject boundary : String) (guard : Guard) (atTime := fatal.death.atTime) : Branch String :=
  ⟨id,[source],subject,boundary,guard,some atTime⟩

private def burial (cost : FuneralCost) : Branch String :=
  finding "burial-compensation" funeralSource cost.key.claimant "Die konkret rechtlich kostentragungspflichtige Person erhält Ersatz für die Beerdigung."
    (cost.compensation harmed fatal asOf)

private def supportFindings (claim : LostMaintenance) : List (Branch String) :=
  let annuity := claim.position harmed fatal asOf
  let amount := claim.moneyForPeriod harmed fatal quarter projection survived asOf
  let outcome := match amount with
    | .found n => s!"Der ermittelte Unterhaltsersatz für den geprüften Rentenabschnitt beträgt {n} Cent."
    | _ => "Der nach § 844 Abs. 2 erfasste Verlust von Unterhalt trägt eine Geldrente."
  [
    finding "lost-maintenance" supportSource claim.key.claimant outcome (claim.basis harmed fatal asOf),
    finding "unborn-entitlement" unbornSource claim.key.claimant
      "Die bei der Verletzung bereits gezeugte, noch ungeborene Person ist im nachgewiesenen Unterhaltsverhältnis einbezogen."
      (match claim.lifeStatus with
        | .conceivedUnborn .. => claim.basis harmed fatal asOf
        | _ => .bottom),
    finding "support-annuity-terms" supportTermsSource claim.key.claimant
      "Vorauszahlungsabschnitt, Sicherheit, Abfindungsbefugnis und daneben bestehender Unterhalt wurden entsprechend geprüft."
      (.all [annuity.cashPeriod quarter asOf supportTermsSource,
        quarterCap.mayDemandInstead annuity asOf supportTermsSource,
        supportSecurity.specificSecurity annuity asOf supportTermsSource,
        concurrentSupport.coexists annuity asOf supportTermsSource])
  ]

private def sufferingFindings (claim : BereavementCompensation) : List (Branch String) := [
  finding "bereavement-compensation" sufferingSource claim.key.claimant
    "Der konkret betroffenen nahestehenden Person steht eine angemessene Entschädigung für seelisches Leid zu."
    (claim.basis harmed fatal asOf),
  finding "presumption" relationshipSource claim.key.claimant
    "Die konkret belegte Angehörigenstellung trägt die gesetzliche Vermutung eines Näheverhältnisses."
    (claim.relationship.presumption claim.key harmed)]

private def serviceFindings (claim : LostServices) : List (Branch String) :=
  let pension := claim.position harmed asOf
  [
    finding "services" servicesSource claim.key.claimant
      "Der konkrete Entgang gesetzlich geschuldeter Dienste trägt eine Geldrente."
      (claim.basis harmed asOf) claim.lostAt.atTime,
    finding "services-annuity-terms" servicesTermsSource claim.key.claimant
      "Vorauszahlungsabschnitt, Sicherheit, Abfindungsbefugnis und daneben bestehender Unterhalt wurden entsprechend geprüft."
      (.all [pension.cashPeriod serviceQuarter asOf servicesTermsSource,
        serviceSecurity.specificSecurity pension asOf servicesTermsSource,
        serviceCap.mayDemandInstead pension asOf servicesTermsSource,
        serviceMaintenance.coexists pension asOf servicesTermsSource]) claim.lostAt.atTime
  ]

def package : Package := ⟨"tort-third-party-damage","Ersatz eigener Schäden Dritter nach §§ 844–845 BGB",[
  row "legally-burial-payer" "Lea stirbt infolge der Verletzung. Hans ist Erbe und trägt die belegten Kosten der Beerdigung."
    [burial funeral],
  row "voluntary-burial-payer" "Ein Angehöriger bezahlt die Beerdigungsvorbereitung. Eine eigene Rechtspflicht zur Kostentragung ist ausgeschlossen."
    [burial {funeral with legallyRequiredToBearCosts := .heir .no}],
  row "unborn-support" "Kai war bei der Verletzung bereits gezeugt. Sein gesetzlicher Unterhaltsanspruch geht durch die spätere Tötung verloren."
    (supportFindings lostSupport),
  row "born-support" "Bei der Verletzung war Kai bereits geboren. Lea schuldete ihm kraft Gesetzes Unterhalt."
    (supportFindings {lostSupport with
      lifeStatus := .alreadyBorn "Kai" (event "Frühere Geburt von Kai" 88) .unknown
      owedStatutorySupportUnderThisRelationship := .yes
      mightLaterOweStatutorySupportUnderThisRelationship := .no}),
  row "later-conception" "Bei Leas Verletzung war Kai noch nicht gezeugt."
    (supportFindings conceivedLater),
  row "wrong-child" "Die vorgelegte Bestätigung der Zeugung betrifft ein anderes Kind."
    (supportFindings anotherChild),
  row "bereaved-spouse" "Robin war bei der Verletzung mit Lea verheiratet. Seelisches Leid durch Leas Tod ist belegt."
    (sufferingFindings bereave),
  row "proved-nonmarital-closeness" "Eine eigenständig nachgewiesene enge persönliche Beziehung bestand bereits bei der Verletzung."
    (sufferingFindings separatelyClose),
  row "rebutted-relationship" "Die gesetzliche Vermutung aufgrund der Ehe ist für den konkreten Fall rechtlich widerlegt."
    (sufferingFindings {bereave with relationship.legalPresumptionRebutted := .yes}),
  row "legal-household-services" "Die verletzte Person war im elterlichen Haushalt kraft Gesetzes zu bestimmten Diensten verpflichtet."
    (serviceFindings services),
  row "only-contractual-services" "Die Dienstleistung war allein aufgrund eines Vertrags geschuldet."
    (serviceFindings {services with duties := .agreementOnly})
]⟩

end GermanLegalLean.BGB.TortThirdPartyDamageCases
