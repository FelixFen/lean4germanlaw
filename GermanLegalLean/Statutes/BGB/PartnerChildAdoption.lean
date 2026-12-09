import GermanLegalLean.Statutes.BGB.AdoptionStatusAndName

namespace GermanLegalLean.BGB.PartnerChildAdoption

open AdoptionConsentsAndProcedure (SpouseConsentFacts)
open AdoptionEligibilityAndChildConsent (ApplicantComposition)
open AdoptionStatusAndName (AdoptionContext)

private def correspondingId := "bgb.1766a.1.1.corresponding-partner-child-adoption"
private def fourYearsId := "bgb.1766a.2.1.1.four-years-marriage-like-cohabitation"
private def sharedChildId := "bgb.1766a.2.1.2.common-child-marriage-like-household"
private def thirdMarriageId := "bgb.1766a.2.2.third-party-marriage-regular-negative"
private def soleAdoptionId := "bgb.1766a.3.1.adopting-partner-married-to-third-party-adopts-alone"
private def thirdConsentId := "bgb.1766a.3.2.third-party-spouse-consent"
private def correspondingConsentId := "bgb.1766a.3.3.corresponding-spouse-consent-exceptions"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]
private def absent (source label : String) (value : Evidence) : Guard := .deny (fact source label value)

inductive DurabilityAssessment where
  | settledOnLegalReview | notSettledOnLegalReview | assessRegularPresumptions | unknown | disputed
  deriving BEq, DecidableEq, Repr

structure PartnershipFacts where
  adopter : String
  partner : String
  child : String
  assessedAt : Tick
  childIsExactlyOtherPartnersChild : Evidence := .unknown
  minorAdoptionScope : Evidence := .unknown
  commonHousehold : Evidence := .unknown
  livingTogetherLikeSpouses : Evidence := .unknown
  completedYearsOfQualifyingCohabitation : Option Nat := none
  partnersAreParentsOfSameAdditionalChild : Evidence := .unknown
  sharedChild : String := ""
  bothLiveWithThatCommonChild : Evidence := .unknown
  adoptingPartnerMarriedThirdPerson : Evidence := .unknown
  otherPartnerMarriedThirdPerson : Evidence := .unknown
  durabilityAssessment : DurabilityAssessment := .unknown
  applicationMode : ApplicantComposition := .unknown
  thirdSpouse : String := ""
  thisIsAdoptersSpouseFromAssessedMarriage : Evidence := .unknown
  thirdPartyConsent : SpouseConsentFacts := {}
  deriving Repr

def caseParties (f : PartnershipFacts) : Guard :=
  .check "Annehmender, Partner und anzunehmendes Kind sind als drei verschiedene Personen bezeichnet"
    (!f.adopter.isEmpty && !f.partner.isEmpty && !f.child.isEmpty &&
      f.adopter != f.partner && f.adopter != f.child && f.partner != f.child)

def sharedHome (f : PartnershipFacts) : Guard :=
  fact correspondingId "Die beiden bezeichneten Partner leben im gemeinsamen Haushalt" f.commonHousehold

def marriageLikeCohabitation (f : PartnershipFacts) (source : String) : Guard :=
  .all [caseParties f, sharedHome f,
    fact source "Das bezeichnete Zusammenleben der Partner ist eheähnlich" f.livingTogetherLikeSpouses]

def regularlySettledThroughFourYears (f : PartnershipFacts) : Guard :=
  .all [marriageLikeCohabitation f fourYearsId,
    match f.completedYearsOfQualifyingCohabitation with
    | some years => .check s!"Das rechtlich maßgebliche eheähnliche Zusammenleben erreicht vier Jahre ({years} ≥ 4)" (4 ≤ years)
    | none => fact fourYearsId "Vollendete Jahre dieses eheähnlichen Zusammenlebens sind rechtlich bestimmt" .unknown]

def regularlySettledThroughCommonChild (f : PartnershipFacts) : Guard :=
  .all [marriageLikeCohabitation f sharedChildId,
    .check "Das weitere gemeinsame Kind ist als eigene Person bezeichnet"
      (!f.sharedChild.isEmpty && f.sharedChild != f.adopter && f.sharedChild != f.partner && f.sharedChild != f.child),
    fact sharedChildId "Beide Partner sind Eltern gerade des einen bezeichneten gemeinsamen Kindes"
      f.partnersAreParentsOfSameAdditionalChild,
    fact sharedChildId "Beide Partner leben mit ihrem gemeinsamen Kind zusammen" f.bothLiveWithThatCommonChild]

def adoptingPartnersThirdMarriage (f : PartnershipFacts) : Guard :=
  fact thirdMarriageId "Annehmender Partner ist mit einer dritten Person verheiratet" f.adoptingPartnerMarriedThirdPerson

def regularlyNotSettledThroughThirdMarriage (f : PartnershipFacts) : Guard :=
  .all [caseParties f,
    .any [adoptingPartnersThirdMarriage f,
      fact thirdMarriageId "Der andere Partner ist mit einer dritten Person verheiratet" f.otherPartnerMarriedThirdPerson]]

def positiveRegularPresumption (f : PartnershipFacts) : Guard :=
  .any [regularlySettledThroughFourYears f, regularlySettledThroughCommonChild f]

def simultaneousOppositePresumptions (f : PartnershipFacts) : Guard :=
  .all [positiveRegularPresumption f, regularlyNotSettledThroughThirdMarriage f]

def legallySettledPartnership (f : PartnershipFacts) : Guard :=
  .all [caseParties f, sharedHome f,
    match f.durabilityAssessment with
    | .settledOnLegalReview => fact correspondingId
        "Die verfestigte Lebensgemeinschaft ist nach individueller rechtlicher Prüfung bejaht" .yes
    | .notSettledOnLegalReview => fact correspondingId
        "Die verfestigte Lebensgemeinschaft ist nach individueller rechtlicher Prüfung verneint" .no
    | .assessRegularPresumptions =>
      let positive := positiveRegularPresumption f
      let negative := regularlyNotSettledThroughThirdMarriage f
      if positive.established && negative.established false then .all [positive, .deny negative]
      else if positive.established false && negative.established then
        .deny (.all [.deny positive, negative])
      else
        fact correspondingId "Die Regelannahmen tragen allein keine eindeutige Einordnung. Die fallbezogene Beurteilung einer verfestigten Lebensgemeinschaft bleibt offen" .unknown
    | .unknown => fact correspondingId "Die rechtliche Feststellung einer verfestigten Lebensgemeinschaft steht aus" .unknown
    | .disputed => fact correspondingId "Die rechtliche Feststellung einer verfestigten Lebensgemeinschaft ist widersprüchlich" .disputed]

def correspondingPartnerChildScope (f : PartnershipFacts) : Guard :=
  .all [legallySettledPartnership f,
    fact correspondingId "Das konkrete Kind ist rechtlich gerade Kind des anderen Partners"
      f.childIsExactlyOtherPartnersChild,
    fact correspondingId "Geprüft wird die Annahme eines Kindes im Minderjährigenuntertitel"
      f.minorAdoptionScope]

def adopterAppliesAlone (f : PartnershipFacts) : Guard :=
  fact soleAdoptionId "Der Annehmende beantragt die Annahme des Kindes seines Partners allein"
    (match f.applicationMode with
      | .single => .yes | .joint | .other => .no | .unknown => .unknown | .disputed => .disputed)

def thirdMarriageRequiresSingleAdoption (f : PartnershipFacts) : Guard :=
  .all [correspondingPartnerChildScope f, adoptingPartnersThirdMarriage f]

private def preciseThirdSpouse (f : PartnershipFacts) : Guard :=
  .all [.check "Dritter Ehegatte ist als von Annehmendem, Partner und Kind verschiedene Person bezeichnet"
      (!f.thirdSpouse.isEmpty && f.thirdSpouse != f.adopter && f.thirdSpouse != f.partner && f.thirdSpouse != f.child),
    fact thirdConsentId "Dritter ist der Ehegatte des Annehmenden gerade in der hierfür beurteilten Ehe"
      f.thisIsAdoptersSpouseFromAssessedMarriage]

def thirdSpouseConsentRequired (f : PartnershipFacts) : Guard :=
  .all [thirdMarriageRequiresSingleAdoption f, adopterAppliesAlone f, preciseThirdSpouse f,
    AdoptionConsentsAndProcedure.spouseConsentStillRequired f.thirdPartyConsent]

def thirdSpouseConsentDispensable (f : PartnershipFacts) : Guard :=
  .all [thirdMarriageRequiresSingleAdoption f, adopterAppliesAlone f, preciseThirdSpouse f,
    AdoptionConsentsAndProcedure.spouseConsentDispensable f.thirdPartyConsent]

def thirdSpouseConsentReplaceable (f : PartnershipFacts) : Guard :=
  .all [thirdMarriageRequiresSingleAdoption f, adopterAppliesAlone f, preciseThirdSpouse f,
    AdoptionConsentsAndProcedure.courtMayReplaceSpouseConsent f.thirdPartyConsent f.assessedAt]

def correspondingThirdConsentConditionMet (f : PartnershipFacts) : Guard :=
  .all [thirdMarriageRequiresSingleAdoption f, adopterAppliesAlone f, preciseThirdSpouse f,
    AdoptionConsentsAndProcedure.spouseConsentRequirementsMet f.thirdPartyConsent f.assessedAt]

def partnerAdoptionGateway (f : PartnershipFacts) : Guard :=
  .all [correspondingPartnerChildScope f, adopterAppliesAlone f,
    .any [.deny (adoptingPartnersThirdMarriage f), correspondingThirdConsentConditionMet f]]

private def qualifiedAnnouncedPartnerAdoption (f : PartnershipFacts) (c : AdoptionContext) : Guard :=
  .all [partnerAdoptionGateway f,
    .check "Die rechtlich geprüfte Lebensgemeinschaft gehört zu den Parteien gerade dieses Beschlusses"
      (c.adopter == f.adopter && c.secondParent == some f.partner && c.child == f.child),
    AdoptionStatusAndName.familyForm c (· == .adoptionOfPartnersChild) correspondingId
      "Der gerichtliche Beschluss betrifft eine Annahme des Kindes des anderen Partners",
    c.procedure.courtPronouncement.by correspondingId "Der konkrete gerichtliche Ausspruch der Annahme ist festgestellt" f.assessedAt,
    match c.procedure.courtPronouncement.occurs.time with
    | some atTime => .check "Die fallbezogene Partnerprüfung ist gerade dem Ausspruchszeitpunkt zugeordnet" (atTime == f.assessedAt)
    | none => fact correspondingId "Ausspruchszeitpunkt steht für die Zuordnung des Falles fest" .unknown]

def attachPartnerCondition (f : PartnershipFacts) (c : AdoptionContext) (result : Branch α) : Branch α :=
  { result with
    sources := (correspondingId :: result.sources).eraseDups,
    guard := .all [qualifiedAnnouncedPartnerAdoption f c, result.guard] }

theorem attachPartnerConditionRequiresGateway (f : PartnershipFacts) (c : AdoptionContext) (result : Branch α) :
    (attachPartnerCondition f c result).supported = true →
    (partnerAdoptionGateway f).Holds true ∧ result.guard.Holds true := by
  intro supported
  have holds := (Branch.supported_iff _).1 supported
  change ((partnerAdoptionGateway f).Holds true ∧ _) ∧ result.guard.Holds true at holds
  exact ⟨holds.1.1, holds.2⟩

def correspondingStatusBranches (f : PartnershipFacts) (c : AdoptionContext) (t : Tick) : List (Branch String) :=
  let qualified := { c with partnerChildCaseQualifiesUnder1766a := .yes }
  (AdoptionStatusAndName.adoptiveStatusBranches qualified t).map (attachPartnerCondition f c)

def correspondingNameBranches (f : PartnershipFacts) (n : AdoptionStatusAndName.BirthNameFacts) (t : Tick) : List (Branch String) :=
  let qualified := { n with context := { n.context with partnerChildCaseQualifiesUnder1766a := .yes } }
  (AdoptionStatusAndName.birthNameBranches qualified t).map (attachPartnerCondition f n.context)

def correspondingKinshipBranches (f : PartnershipFacts) (k : AdoptionStatusAndName.PriorKinshipFacts) (t : Tick) : List (Branch String) :=
  let qualified := { k with context := { k.context with partnerChildCaseQualifiesUnder1766a := .yes } }
  (AdoptionStatusAndName.kinshipEffectBranches qualified t).map (attachPartnerCondition f k.context)

private def branch (subject id : String) (sources : List String) (outcome : String) (guard : Guard) : Branch String :=
  { id, sources, subject, outcome, guard }

def partnerAdoptionBranches (f : PartnershipFacts) : List (Branch String) :=
  [branch f.child "rules-for-spouses-child-apply-correspondingly" [correspondingId]
      "Die Voraussetzungen des Partnerkindfalls tragen die entsprechende Anwendung der Stiefkindvorschriften dieses Untertitels."
      (correspondingPartnerChildScope f),
    branch f.child "regular-presumption-four-years" [fourYearsId]
      "Das mindestens vierjährige eheähnliche Zusammenleben erfüllt den ersten gesetzlichen Regeltatbestand."
      (regularlySettledThroughFourYears f),
    branch f.child "regular-presumption-common-child" [sharedChildId]
      "Das eheähnliche Zusammenleben als Eltern desselben Kindes mit genau diesem Kind erfüllt den zweiten gesetzlichen Regeltatbestand."
      (regularlySettledThroughCommonChild f),
    branch f.child "third-marriage-counter-presumption" [thirdMarriageId]
      "Die Ehe mindestens eines Partners mit einem Dritten begründet die gesetzliche Regelannahme gegen die Verfestigung."
      (regularlyNotSettledThroughThirdMarriage f),
    branch f.child "both-positive-and-negative-presumptions" [fourYearsId, sharedChildId, thirdMarriageId]
      "Gesetzliche Regelindizien in beide Richtungen sind belegt. Die entsprechende Anwendung richtet sich nach der fallbezogenen rechtlichen Einordnung."
      (simultaneousOppositePresumptions f),
    branch f.child "third-marriage-only-allows-single-applicant" [soleAdoptionId]
      "Der mit einem Dritten verheiratete Annehmende kann in diesem Partnerkindfall nur allein annehmen."
      (thirdMarriageRequiresSingleAdoption f),
    branch f.thirdSpouse "third-spouses-consent-required" [thirdConsentId]
      "Für die Einzelannahme ist im bezeichneten Dritt-Ehegattenfall grundsätzlich die Einwilligung dieses Ehegatten erforderlich."
      (thirdSpouseConsentRequired f),
    branch f.thirdSpouse "corresponding-spouse-consent-replacement-possible" [correspondingConsentId]
      "Die Voraussetzungen einer möglichen gerichtlichen Ersetzung der Dritt-Ehegatteneinwilligung liegen vor."
      (thirdSpouseConsentReplaceable f),
    branch f.thirdSpouse "corresponding-spouse-consent-dispensable" [correspondingConsentId]
      "Die Dritt-Ehegatteneinwilligung ist im entsprechend anwendbaren Ausnahmefall entbehrlich."
      (thirdSpouseConsentDispensable f),
    branch f.thirdSpouse "corresponding-third-spouse-consent-condition-met" [thirdConsentId, correspondingConsentId]
      "Die geprüfte Dritt-Ehegattenposition ist durch wirksame Einwilligung, Ersetzung oder Entbehrlichkeit gedeckt."
      (correspondingThirdConsentConditionMet f),
    branch f.child "partner-adoption-specific-gateway-established" [correspondingId, soleAdoptionId, thirdConsentId]
      "Der Partnerkindfall, die Einzelannahme und der anwendbare Zweig der Dritt-Ehegatteneinwilligung sind für diesen Sachverhalt geprüft."
      (partnerAdoptionGateway f)]

private def verifiedAct (t : Tick) : AdoptionEligibilityAndChildConsent.RelatedAct := ⟨KinshipAndParentage.Event.known t, .yes⟩
private def absentAct : AdoptionEligibilityAndChildConsent.RelatedAct := ⟨{ occurred := .no }, .no⟩

private def partners : PartnershipFacts := {
  adopter := "A", partner := "B", child := "K", assessedAt := 20,
  childIsExactlyOtherPartnersChild := .yes, minorAdoptionScope := .yes, commonHousehold := .yes,
  livingTogetherLikeSpouses := .yes, completedYearsOfQualifyingCohabitation := some 4,
  partnersAreParentsOfSameAdditionalChild := .no, bothLiveWithThatCommonChild := .no,
  adoptingPartnerMarriedThirdPerson := .no, otherPartnerMarriedThirdPerson := .no,
  durabilityAssessment := .assessRegularPresumptions, applicationMode := .single }

private def coparents : PartnershipFacts := {
  partners with
  completedYearsOfQualifyingCohabitation := some 2, partnersAreParentsOfSameAdditionalChild := .yes,
  sharedChild := "J", bothLiveWithThatCommonChild := .yes }

private def relatedSpouseConsent : SpouseConsentFacts := {
  legallySingleAdopterInMarriage := .yes, thisIsTheOtherSpouse := .yes, permanentlyUnableToDeclare := .no,
  whereaboutsPermanentlyUnknown := .no, applicationByAdopter := verifiedAct 8, legitimateInterestsOpposeAdoption := .no,
  consent := {
    consent := {
      declaration := {
        made := KinshipAndParentage.Event.known 9, actor := .person, capacity := .capable,
        conditional := .no, fixedTerm := .no },
      notariallyRecorded := .yes, receiptByFamilyCourt := verifiedAct 12 },
    attemptedRevocation := absentAct, withdrawalOrDenialOfThisAdoption := absentAct },
  replacement := { issuance := absentAct } }

private def thirdParty : PartnershipFacts := {
  partners with
  adoptingPartnerMarriedThirdPerson := .yes, durabilityAssessment := .settledOnLegalReview,
  thirdSpouse := "E", thisIsAdoptersSpouseFromAssessedMarriage := .yes, thirdPartyConsent := relatedSpouseConsent }

private def noThirdConsent : SpouseConsentFacts := {
  relatedSpouseConsent with
  consent := {
    consent := { declaration := { made := { occurred := .no } }, receiptByFamilyCourt := absentAct },
    withdrawalOrDenialOfThisAdoption := absentAct } }

private def replacesConsent : SpouseConsentFacts := {
  noThirdConsent with
  replacement := { issuance := verifiedAct 13, mode := .uponFinality, finality := verifiedAct 17 } }

private def partnerAdoption : AdoptionContext := {
  child := "K", adopter := "A", secondParent := some "B", subjectToMinorAdoptionRules := .yes,
  form := .adoptionOfPartnersChild, procedure := {
    courtPronouncement := verifiedAct 20, serviceOfPronouncement := verifiedAct 25,
    adopterDied := absentAct, serviceRecipient := .adopter } }

private def coupleNames : AdoptionStatusAndName.BirthNameFacts := {
  context := partnerAdoption, adoptersName := some ⟨"West", ["West"]⟩, secondParentsName := some ⟨"Ost", ["Ost"]⟩,
  commonMarriedNameExists := .no, namesLegallyRelevantToExactAct := .yes,
  determination := .chooseDouble .adopter "West" "Ost" .no, determinationBeforeFamilyCourt := verifiedAct 14,
  bothAffectedParentsDeclared := .yes, afterCertificationOfBirth := .yes,
  declarationPubliclyCertified := .yes, childAssent := { ageAtDeclaration := some 4 } }

private def priorPartnerKinship : AdoptionStatusAndName.PriorKinshipFacts := {
  context := partnerAdoption, previousSubject := "K", oldRelative := "R", subjectRole := .adoptee, relationship := .otherRelative,
  legallyEstablishedPriorLink := .yes, priorLine := .continuingParentsSide, proximityOfProspectiveAdopters := .noKinshipOrAffinity,
  proximityVerifiedForActualAdoptersAndChild := .yes, displacedParentHadCustody := .no, displacedParentDied := absentAct }

private def yes (g : Guard) : Prop := g.established true = true
private def no (g : Guard) : Prop := g.established false = true
private def unresolved (g : Guard) : Prop := g.established true = false ∧ g.established false = false
private instance (g : Guard) : Decidable (yes g) := inferInstanceAs (Decidable (g.established true = true))
private instance (g : Guard) : Decidable (no g) := inferInstanceAs (Decidable (g.established false = true))
private instance (g : Guard) : Decidable (unresolved g) :=
  inferInstanceAs (Decidable (g.established true = false ∧ g.established false = false))

private def hasSupported (findings : List (Branch String)) (id : String) : Bool :=
  findings.any (fun finding => finding.id == id && finding.supported)

theorem positivePresumptionsAreIndependentAndHouseholdIsRequired :
    yes (regularlySettledThroughFourYears partners) ∧
    no (regularlySettledThroughFourYears coparents) ∧
    yes (regularlySettledThroughCommonChild coparents) ∧
    yes (partnerAdoptionGateway coparents) ∧
    no (regularlySettledThroughCommonChild { coparents with bothLiveWithThatCommonChild := .no }) ∧
    no (regularlySettledThroughCommonChild { coparents with sharedChild := "K" }) ∧
    unresolved (correspondingPartnerChildScope { partners with completedYearsOfQualifyingCohabitation := some 3 }) ∧
    yes (correspondingPartnerChildScope { partners with
      completedYearsOfQualifyingCohabitation := some 3, durabilityAssessment := .settledOnLegalReview }) ∧
    no (correspondingPartnerChildScope { partners with commonHousehold := .no, durabilityAssessment := .settledOnLegalReview }) := by decide

theorem contradictoryPresumptionsDoNotResolveThemselves :
    yes (simultaneousOppositePresumptions { partners with otherPartnerMarriedThirdPerson := .yes }) ∧
    unresolved (correspondingPartnerChildScope { partners with otherPartnerMarriedThirdPerson := .yes }) ∧
    no (correspondingPartnerChildScope { partners with
      completedYearsOfQualifyingCohabitation := some 3, otherPartnerMarriedThirdPerson := .yes }) ∧
    yes (partnerAdoptionGateway { partners with
      otherPartnerMarriedThirdPerson := .yes, durabilityAssessment := .settledOnLegalReview }) ∧
    no (thirdMarriageRequiresSingleAdoption { partners with
      otherPartnerMarriedThirdPerson := .yes, durabilityAssessment := .settledOnLegalReview }) ∧
    no (partnerAdoptionGateway { thirdParty with durabilityAssessment := .notSettledOnLegalReview }) := by decide

theorem thirdSpouseConsentTiedToAdopterAndSpecificMarriage :
    yes (thirdMarriageRequiresSingleAdoption thirdParty) ∧
    yes (thirdSpouseConsentRequired thirdParty) ∧
    yes (partnerAdoptionGateway thirdParty) ∧
    no (partnerAdoptionGateway { thirdParty with applicationMode := .joint }) ∧
    no (partnerAdoptionGateway { thirdParty with thirdSpouse := "B" }) ∧
    no (partnerAdoptionGateway { thirdParty with thirdPartyConsent := noThirdConsent }) ∧
    no (correspondingThirdConsentConditionMet { thirdParty with thirdPartyConsent := replacesConsent, assessedAt := 16 }) ∧
    yes (correspondingThirdConsentConditionMet { thirdParty with thirdPartyConsent := replacesConsent }) ∧
    yes (thirdSpouseConsentReplaceable { thirdParty with thirdPartyConsent := replacesConsent }) ∧
    no (thirdSpouseConsentReplaceable { thirdParty with thirdPartyConsent := {
      noThirdConsent with legitimateInterestsOpposeAdoption := .yes } }) ∧
    yes (partnerAdoptionGateway { thirdParty with thirdPartyConsent := { noThirdConsent with whereaboutsPermanentlyUnknown := .yes } }) := by decide

theorem effectsRequireTheMatchedEffectiveAdoption :
    hasSupported (correspondingStatusBranches partners partnerAdoption 24) "shared-adoptive-child-status" = false ∧
    hasSupported (correspondingStatusBranches partners partnerAdoption 25) "shared-adoptive-child-status" = true ∧
    hasSupported (correspondingStatusBranches partners partnerAdoption 25) "adoption-creates-joint-custody" = true ∧
    hasSupported (correspondingStatusBranches partners { partnerAdoption with child := "Other" } 25)
      "shared-adoptive-child-status" = false ∧
    hasSupported (correspondingStatusBranches { partners with assessedAt := 19 } partnerAdoption 25)
      "shared-adoptive-child-status" = false ∧
    hasSupported (correspondingStatusBranches { thirdParty with thirdPartyConsent := noThirdConsent } partnerAdoption 25)
      "shared-adoptive-child-status" = false ∧
    hasSupported (correspondingNameBranches partners coupleNames 25) "joint-birth-name-validly-chosen" = true ∧
    hasSupported (correspondingKinshipBranches partners priorPartnerKinship 25)
      "stepchild-maintains-continuing-parent-line" = true := by decide

private def demo (id description : String) (f : PartnershipFacts) : PackageCase :=
  { id := "PARTNERKIND-" ++ id, description, findings := partnerAdoptionBranches f, asOf := some f.assessedAt }

private def statusDemo (id description : String) (t : Tick) (f : PartnershipFacts) (c : AdoptionContext) : PackageCase :=
  { id := "PARTNERKIND-" ++ id, description, asOf := some t,
    findings := partnerAdoptionBranches f ++ correspondingStatusBranches f c t }

def cases : List PackageCase := [
  demo "FOUR-YEARS" "Eheähnliches Zusammenleben im gemeinsamen Haushalt seit vier vollendeten Jahren. Dritt-Ehen sind ausdrücklich ausgeschlossen." partners,
  demo "THREE-YEARS" "Seit drei vollendeten Jahren leben dieselben Personen eheähnlich zusammen. Ein gemeinsames Kind und sonstige rechtliche Beurteilung sind ausgeschlossen beziehungsweise fehlen."
    { partners with completedYearsOfQualifyingCohabitation := some 3 },
  demo "NO-SHARED-HOME" "Eine verfestigtere Bindung wurde ausdrücklich festgestellt, die beiden Personen leben jedoch nicht im gemeinsamen Haushalt."
    { partners with commonHousehold := .no, durabilityAssessment := .settledOnLegalReview },
  demo "COMMON-CHILD" "Beide Eltern leben seit zwei Jahren eheähnlich mit ihrem gemeinsamen Kind J zusammen. Der Antrag betrifft ein anderes Kind des Partners." coparents,
  demo "COMMON-CHILD-ELSEWHERE" "Die gemeinsamen Eltern leben im Haushalt ohne das gemeinsame Kind."
    { coparents with bothLiveWithThatCommonChild := .no },
  demo "OTHER-PARTNER-MARRIED" "Der nicht annehmende Partner ist mit einer dritten Person verheiratet. Ein positiver Regeltatbestand ist ausgeschlossen."
    { partners with completedYearsOfQualifyingCohabitation := some 3, otherPartnerMarriedThirdPerson := .yes },
  demo "BOTH-PRESUMPTIONS" "Die Vierjahresvoraussetzung und die Dritt-Ehe eines Partners sind belegt. Eine rechtliche Entscheidung über diese atypischen Umstände steht aus."
    { partners with otherPartnerMarriedThirdPerson := .yes },
  demo "BOTH-PRESUMPTIONS-REVIEWED" "Trotz Dritt-Ehe des nicht annehmenden Partners ist die Verfestigung für den konkreten Fall rechtlich bejaht."
    { partners with otherPartnerMarriedThirdPerson := .yes, durabilityAssessment := .settledOnLegalReview },
  demo "ADOPTER-MARRIED-SINGLE" "Der Annehmende ist selbst mit einem Dritten verheiratet, beantragt allein und hat die wirksame Einwilligung dieses Ehegatten." thirdParty,
  demo "ADOPTER-MARRIED-JOINT" "Der mit einem Dritten verheiratete Annehmende beantragt die Annahme gemeinschaftlich."
    { thirdParty with applicationMode := .joint },
  demo "ADOPTER-MARRIED-INCORRECT-PERSON" "Die angegebene Einwilligung betrifft laut Fallbezeichnung den anderen Partner statt den Ehegatten der Dritt-Ehe."
    { thirdParty with thirdSpouse := "B" },
  demo "THIRD-CONSENT-MISSING" "Der Dritt-Ehegatte ist erreichbar und die Einwilligung erforderlich. Sie wurde weder erteilt noch wirksam ersetzt."
    { thirdParty with thirdPartyConsent := noThirdConsent },
  demo "THIRD-CONSENT-REPLACED" "Das Familiengericht hat die erforderliche Dritt-Ehegatteneinwilligung durch einen rechtzeitig rechtskräftigen Beschluss ersetzt."
    { thirdParty with thirdPartyConsent := replacesConsent },
  demo "THIRD-CONSENT-REPLACEMENT-NOT-FINAL" "Der Ersetzungsbeschluss liegt vor. Bei t=16 fehlt noch die erst bei t=17 eintretende Rechtskraft."
    { thirdParty with thirdPartyConsent := replacesConsent, assessedAt := 16 },
  demo "THIRD-CONSENT-BARRED" "Rechtlich einschlägige berechtigte Interessen stehen der Ersetzung entgegen."
    { thirdParty with thirdPartyConsent := { noThirdConsent with legitimateInterestsOpposeAdoption := .yes } },
  demo "THIRD-CONSENT-UNAVAILABLE" "Der Aufenthalt des dritten Ehegatten ist dauernd unbekannt. Die Einwilligung ist im entsprechend anwendbaren Ausnahmefall entbehrlich."
    { thirdParty with thirdPartyConsent := { noThirdConsent with whereaboutsPermanentlyUnknown := .yes } },
  statusDemo "STATUS-BEFORE-SERVICE" "Die entsprechende Anwendung ist belegt. Der gerichtliche Ausspruch bei t=20 ist noch nicht wirksam zugestellt." 24 partners partnerAdoption,
  statusDemo "STATUS-EFFECTIVE" "Der bei t=20 qualifiziert geprüfte Partnerkindfall und die wirksame Zustellung bei t=25 führen zur gemeinschaftlichen Elternstellung und Sorge." 25 partners partnerAdoption,
  statusDemo "STATUS-WRONG-CHILD" "Der vorgelegte Ausspruch betrifft ein anderes Kind als die geprüfte Lebensgemeinschaft." 25
    partners { partnerAdoption with child := "F" },
  statusDemo "STATUS-WRONG-TIME" "Der qualifizierte Lebensgemeinschaftsbefund gilt für t=19, der gerichtliche Ausspruch erfolgte bei t=20." 25
    { partners with assessedAt := 19 } partnerAdoption,
  statusDemo "STATUS-CONSENT-UNSATISFIED" "Die gesondert prüfbare Herleitung im Partnerkindfall scheitert an fehlender gesetzlich erforderlicher Dritt-Ehegatteneinwilligung." 25
    { thirdParty with thirdPartyConsent := noThirdConsent } partnerAdoption,
  { id := "PARTNERKIND-NAME-AND-RELATIONSHIP", asOf := some 25,
    description := "Die entsprechend anwendbaren Namens- und Verwandtschaftsregeln werden am zugestellten Annahmebeschluss für dieselben Beteiligten ausgewertet.",
    findings := partnerAdoptionBranches partners ++ correspondingNameBranches partners coupleNames 25 ++
      correspondingKinshipBranches partners priorPartnerKinship 25 }]

def package : Package :=
  ⟨"partner-child-adoption", "Annahme des Kindes eines Partners und entsprechende Rechtsfolgen (§ 1766a BGB)", cases⟩

end GermanLegalLean.BGB.PartnerChildAdoption
