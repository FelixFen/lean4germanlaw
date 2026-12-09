import GermanLegalLean.Statutes.BGB.KinshipAndParentage

namespace GermanLegalLean.BGB.AdoptionEligibilityAndChildConsent

open KinshipAndParentage (Actor Capacity Declaration Event)

private def childWelfareId := "bgb.1741.1.1.child-welfare"
private def predictedBondId := "bgb.1741.1.1.expected-parent-child-relationship"
private def unlawfulPlacementId := "bgb.1741.1.2.involvement-in-improper-placement"
private def heightenedWelfareId := "bgb.1741.1.2.enhanced-child-welfare-requirement"
private def unmarriedAloneId := "bgb.1741.2.1.unmarried-adoption-alone"
private def jointSpousesId := "bgb.1741.2.2.spouses-adopt-jointly"
private def stepchildId := "bgb.1741.2.3.spouse-child-adoption-alone"
private def spouseUnableId := "bgb.1741.2.4.spouse-incapability-or-age-exception"
private def priorAdoptionId := "bgb.1742.1.existing-adoption-and-surviving-adoptive-parent"
private def baseAgeId := "bgb.1743.1.general-age-twenty-five"
private def stepAgeId := "bgb.1743.1.spouse-child-age-twenty-one"
private def jointAgeId := "bgb.1743.2.married-joint-ages"
private def careTrialId := "bgb.1744.1.adequate-trial-care"
private def opposingInterestsId := "bgb.1745.1.overriding-interests-of-children"
private def endangermentId := "bgb.1745.1.endangerment-by-adopters-children"
private def propertyWeightId := "bgb.1745.2.financial-interests-typically-not-decisive"
private def childConsentRequiredId := "bgb.1746.1.1.child-consent-required"
private def childRepresentativeId := "bgb.1746.1.2.representative-only-under-fourteen-or-incapable"
private def childPersonalId := "bgb.1746.1.3.older-child-declares-personally"
private def childApprovalId := "bgb.1746.1.3.statutory-representative-approval"
private def childRevocationId := "bgb.1746.2.1.revocation-until-effective-adoption"
private def revocationFormId := "bgb.1746.2.2.public-recording-of-revocation"
private def revocationNoApprovalId := "bgb.1746.2.3.no-approval-for-revocation"
private def replaceGuardianId := "bgb.1746.3.1.replacement-of-guardian-or-custodian-consent"
private def parentalWaiverId := "bgb.1746.3.1.no-duplicate-parental-declaration"

private def fact (source label : String) (evidence : Evidence) : Guard := .fact label evidence [source]
private def absent (source label : String) (evidence : Evidence) : Guard := .deny (fact source label evidence)
private def noEvent : Event := { occurred := .no }

private def hasAge (years : Option Nat) (threshold : Nat) (source label : String) : Guard :=
  match years with
  | some completed => .check s!"{label}: {completed} vollendete Lebensjahre erreichen die Grenze {threshold}" (threshold ≤ completed)
  | none => fact source (label ++ " · rechtlich ermitteltes vollendetes Lebensalter") .unknown

private def precedesOrCoincides (first second : Event) (source label : String) : Guard :=
  match first.time, second.time with
  | some firstAt, some secondAt =>
    if firstAt ≤ secondAt then .check label true else fact source (label ++ " · widersprüchliche Reihenfolge") .disputed
  | _, _ => fact source label .unknown

structure MeritsContext where
  child : String
  applicant : String
  childIsMinorInThisProceeding : Evidence := .unknown
  childAndApplicantBelongToThisProposal : Evidence := .unknown
  deriving Repr

def minorAdoptionContext (c : MeritsContext) (source : String) : Guard :=
  .all [.check "Kind und Annehmender sind bezeichnet und verschieden"
      (!c.child.isEmpty && !c.applicant.isEmpty && c.child != c.applicant),
    fact source "Befunde betreffen dieses minderjährige Kind und die konkret vorgeschlagene Annahme"
      c.childAndApplicantBelongToThisProposal,
    fact source "Die Annahme eines minderjährigen Kindes ist Gegenstand des Verfahrens" c.childIsMinorInThisProceeding]

structure PlacementInvolvement where
  applicantAndChildMatched : Evidence := .unknown
  placementForAdoption : Evidence := .unknown
  unlawfulOrImmoralMediation : Evidence := .unknown
  unlawfulOrImmoralTransfer : Evidence := .unknown
  tookPart : Evidence := .unknown
  askedSomeoneElseToDoIt : Evidence := .unknown
  rewardedSomeoneForIt : Evidence := .unknown
  deriving Repr

def improperInvolvementInAdoption (f : PlacementInvolvement) : Guard :=
  .all [fact unlawfulPlacementId "Vorgang betrifft diese beantragte Annahme und einen Annehmenden" f.applicantAndChildMatched,
    fact unlawfulPlacementId "Betrachteter Vorgang geschah zum Zwecke der Annahme" f.placementForAdoption,
    .any [fact unlawfulPlacementId "Gesetzes- oder sittenwidrige Vermittlung ist rechtlich festgestellt" f.unlawfulOrImmoralMediation,
      fact unlawfulPlacementId "Gesetzes- oder sittenwidrige Verbringung ist rechtlich festgestellt" f.unlawfulOrImmoralTransfer],
    .any [fact unlawfulPlacementId "Annehmender hat mitgewirkt" f.tookPart,
      fact unlawfulPlacementId "Annehmender hat einen Dritten beauftragt" f.askedSomeoneElseToDoIt,
      fact unlawfulPlacementId "Annehmender hat einen Dritten hierfür belohnt" f.rewardedSomeoneForIt]]

structure WelfareMerits where
  servesChildsWelfare : Evidence := .unknown
  parentChildRelationshipExpected : Evidence := .unknown
  involvementAssessments : List PlacementInvolvement := []
  participationInquiryComplete : Evidence := .unknown
  adoptionNecessaryForChildWelfare : Evidence := .unknown
  qualifiedAtypicalException : Evidence := .unknown
  deriving Repr

def stricterWelfareThresholdInvoked (w : WelfareMerits) : Guard :=
  .any (w.involvementAssessments.map improperInvolvementInAdoption ++
    [.all [absent unlawfulPlacementId "Die Klärung der beurteilten Vorgänge ist vollständig" w.participationInquiryComplete,
      fact unlawfulPlacementId "Für die übrigen Annehmenden oder Vorgänge bleibt die Mitwirkung ungeklärt" .unknown]])

def stricterWelfareThresholdMet (w : WelfareMerits) : Guard :=
  .any [.deny (stricterWelfareThresholdInvoked w),
    fact heightenedWelfareId "Gerade diese Annahme ist zum Wohl dieses Kindes erforderlich" w.adoptionNecessaryForChildWelfare,
    .all [stricterWelfareThresholdInvoked w,
      fact heightenedWelfareId "Rechtlich tragfähige atypische Abweichung vom Soll-Maßstab ist konkret festgestellt"
        w.qualifiedAtypicalException]]

def welfareRequirements (w : WelfareMerits) : Guard :=
  .all [fact childWelfareId "Die Annahme dient dem Wohl des Kindes" w.servesChildsWelfare,
    fact predictedBondId "Das Entstehen eines Eltern-Kind-Verhältnisses wird im konkreten Fall erwartet"
      w.parentChildRelationshipExpected,
    stricterWelfareThresholdMet w]

inductive ApplicantComposition where
  | single | joint | other | unknown | disputed
  deriving BEq, DecidableEq, Repr

inductive MaritalStatus where
  | unmarried | married | unknown | disputed
  deriving BEq, DecidableEq, Repr

structure FamilyConfiguration where
  composition : ApplicantComposition := .unknown
  maritalStatus : MaritalStatus := .unknown
  jointCandidatesAreMutualSpouses : Evidence := .unknown
  childOfTheSpouse : Evidence := .unknown
  assessedOtherSpouseBelongsToThisMarriage : Evidence := .unknown
  spouseCapacity : Capacity := .unknown
  completedAgeOfApplicant : Option Nat := none
  completedAgeOfJointCandidateOrUnavailableSpouse : Option Nat := none
  qualifiedPartnerChildContextUnder1766a : Evidence := .unknown
  deriving Repr

private def compositionIs (f : FamilyConfiguration) (expected : ApplicantComposition) (source label : String) : Guard :=
  fact source label (match f.composition with
    | .unknown => .unknown | .disputed => .disputed | actual => if actual == expected then .yes else .no)

private def marriageIs (f : FamilyConfiguration) (expected : MaritalStatus) (source label : String) : Guard :=
  fact source label (match f.maritalStatus with
    | .unknown => .unknown | .disputed => .disputed | actual => if actual == expected then .yes else .no)

def unmarriedMayAdoptAlone (f : FamilyConfiguration) : Guard :=
  .all [compositionIs f .single unmarriedAloneId "Genau eine Person will das Kind annehmen",
    marriageIs f .unmarried unmarriedAloneId "Der Annehmende ist nicht verheiratet"]

def spousesMayAdoptJointly (f : FamilyConfiguration) : Guard :=
  .all [compositionIs f .joint jointSpousesId "Zwei Personen möchten dieses Kind gemeinschaftlich annehmen",
    marriageIs f .married jointSpousesId "Der Annehmende ist verheiratet",
    fact jointSpousesId "Die beiden konkret benannten Annehmenden sind miteinander verheiratet"
      f.jointCandidatesAreMutualSpouses]

def spouseMayAdoptStepchildAlone (f : FamilyConfiguration) : Guard :=
  .all [compositionIs f .single stepchildId "Die Annahme wird von einem einzigen Annehmenden begehrt",
    marriageIs f .married stepchildId "Der Annehmende ist verheiratet",
    fact stepchildId "Anzunehmendes Kind ist das Kind gerade seines Ehegatten" f.childOfTheSpouse]

def spouseMayAdoptAloneIfOtherCannot (f : FamilyConfiguration) : Guard :=
  .all [compositionIs f .single spouseUnableId "Ein Ehegatte will das Kind allein annehmen",
    marriageIs f .married spouseUnableId "Der Annehmende ist verheiratet",
    fact spouseUnableId "Alter und Geschäftsfähigkeit beziehen sich auf den anderen Ehegatten in dieser Ehe"
      f.assessedOtherSpouseBelongsToThisMarriage,
    .any [KinshipAndParentage.capacityIs spouseUnableId "Der andere Ehegatte ist geschäftsunfähig" f.spouseCapacity [.incapable],
      .deny (hasAge f.completedAgeOfJointCandidateOrUnavailableSpouse 21 spouseUnableId "Alter des anderen Ehegatten")]]

def correspondingPartnerChildAdoption (f : FamilyConfiguration) : Guard :=
  .all [compositionIs f .single stepchildId "Ein Lebensgefährte will allein ein Kind des anderen annehmen",
    fact stepchildId "Der konkrete Fall ist rechtlich nach § 1766a im entsprechend anwendbaren Stiefkindzweig eingeordnet"
      f.qualifiedPartnerChildContextUnder1766a]

def normalMinimumAge (f : FamilyConfiguration) : Guard :=
  hasAge f.completedAgeOfApplicant 25 baseAgeId "Alter des Annehmenden"

def stepchildMinimumAge (f : FamilyConfiguration) : Guard :=
  hasAge f.completedAgeOfApplicant 21 stepAgeId "Alter des Annehmenden im Stiefkindzweig"

def spousesJointMinimumAges (f : FamilyConfiguration) : Guard :=
  let first21 := hasAge f.completedAgeOfApplicant 21 jointAgeId "Alter des ersten Ehegatten"
  let first25 := hasAge f.completedAgeOfApplicant 25 jointAgeId "Alter des ersten Ehegatten"
  let second21 := hasAge f.completedAgeOfJointCandidateOrUnavailableSpouse 21 jointAgeId "Alter des zweiten Ehegatten"
  let second25 := hasAge f.completedAgeOfJointCandidateOrUnavailableSpouse 25 jointAgeId "Alter des zweiten Ehegatten"
  .any [.all [first25, second21], .all [first21, second25]]

def familyFormAndAgePermitAdoption (f : FamilyConfiguration) : Guard :=
  .any [.all [unmarriedMayAdoptAlone f, normalMinimumAge f],
    .all [spousesMayAdoptJointly f, spousesJointMinimumAges f],
    .all [spouseMayAdoptStepchildAlone f, stepchildMinimumAge f],
    .all [spouseMayAdoptAloneIfOtherCannot f, normalMinimumAge f],
    .all [correspondingPartnerChildAdoption f, stepchildMinimumAge f]]

structure EarlierAdoption where
  actualEarlierAdoption : Event := {}
  concernsThisChildAndEarlierAdopter : Evidence := .unknown
  earlierRelationshipEnded : Event := {}
  earlierAdopterDied : Event := {}
  singleApplicantMarriedToThisEarlierAdopter : Evidence := .unknown
  singlePartnerRouteConcernsThisEarlierAdopter : Evidence := .unknown
  deriving Repr

structure EarlierAdoptionRecord where
  earlierAdoptions : List EarlierAdoption := []
  allEarlierAdoptionsDetermined : Evidence := .unknown
  deriving Repr

def earlierAdoptionIsLive (e : EarlierAdoption) (t : Tick) : Guard :=
  .all [fact priorAdoptionId "Frühere Annahme betrifft dieses Kind und einen konkret bezeichneten Annehmenden"
      e.concernsThisChildAndEarlierAdopter,
    e.actualEarlierAdoption.byCutoff priorAdoptionId "Die frühere Annahme ist wirksam geworden" t,
    .deny (e.earlierRelationshipEnded.byCutoff priorAdoptionId "Das frühere Annahmeverhältnis ist beendet" t),
    .deny (e.earlierAdopterDied.byCutoff priorAdoptionId "Der frühere Annehmende ist gestorben" t)]

def earlierAdoptionBarsProposal (f : FamilyConfiguration) (e : EarlierAdoption) (t : Tick) : Guard :=
  let exception := .any [.all [compositionIs f .single priorAdoptionId "Nur eine weitere Person will das Kind annehmen",
      fact priorAdoptionId "Diese Person ist Ehegatte des noch lebenden früheren Annehmenden" e.singleApplicantMarriedToThisEarlierAdopter],
    .all [correspondingPartnerChildAdoption f,
      fact priorAdoptionId "Der nach § 1766a entsprechend eingeordnete Fall betrifft genau diesen früheren Annehmenden"
        e.singlePartnerRouteConcernsThisEarlierAdopter]]
  .all [earlierAdoptionIsLive e t, .deny exception]

def knownEarlierAdoptionBars (f : FamilyConfiguration) (record : EarlierAdoptionRecord) (t : Tick) : Guard :=
  .any (record.earlierAdoptions.map fun prior => earlierAdoptionBarsProposal f prior t)

def earlierAdoptionRequirements (f : FamilyConfiguration) (record : EarlierAdoptionRecord) (t : Tick) : Guard :=
  .all [fact priorAdoptionId "Alle für den konkreten Fall in Betracht kommenden früheren Annahmen sind erfasst"
      record.allEarlierAdoptionsDetermined, .deny (knownEarlierAdoptionBars f record t)]

structure CareTrialFacts where
  applicantOrJointApplicantsCaredForThisChild : Evidence := .unknown
  careBegan : Event := {}
  accruedDurationAdequate : Evidence := .unknown
  legallyJustifiedExceptionFromTrialCare : Evidence := .unknown
  deriving Repr

def adequateTrialCare (f : CareTrialFacts) (t : Tick) : Guard :=
  .all [fact careTrialId "Das Kind war beim Annehmenden beziehungsweise bei den gemeinsam Annehmenden in Pflege"
      f.applicantOrJointApplicantsCaredForThisChild,
    f.careBegan.byCutoff careTrialId "Die Pflege begann vor oder im maßgeblichen Prüfzeitpunkt" t,
    fact careTrialId "Bis zum geprüften Ausspruch ist nach rechtlicher Einzelfallprüfung eine angemessene Pflegezeit erreicht"
      f.accruedDurationAdequate]

def trialCareRequirement (f : CareTrialFacts) (t : Tick) : Guard :=
  .any [adequateTrialCare f t,
    fact careTrialId "Eine rechtlich begründete Ausnahme von der Regel der angemessenen Pflegezeit ist festgestellt"
      f.legallyJustifiedExceptionFromTrialCare]

inductive FinancialWeight where
  | notDecisive | decisive | unknown | disputed
  deriving BEq, DecidableEq, Repr

structure InterestGround where
  legallyAssessedCircumstances : Evidence := .unknown
  financialWeight : FinancialWeight := .unknown
  legallyQualifiedExceptionToFinancialWeight : Evidence := .unknown
  deriving Repr

structure ChildInterestFacts where
  interestsOfApplicantsChildren : InterestGround := {}
  interestsOfAdopteesChildren : InterestGround := {}
  riskToAdopteeFromApplicantsChildren : InterestGround := {}
  deriving Repr

def permissibleWeightOfInterest (g : InterestGround) : Guard :=
  .any [fact propertyWeightId "Vermögensinteressen sind für diesen Befund nicht ausschlaggebend" (match g.financialWeight with
      | .notDecisive => .yes | .decisive => .no | .unknown => .unknown | .disputed => .disputed),
    .all [fact propertyWeightId "Vermögensinteressen wären für diesen Befund ausschlaggebend"
        (match g.financialWeight with
          | .decisive => .yes | .notDecisive => .no | .unknown => .unknown | .disputed => .disputed),
      fact propertyWeightId "Atypisch ausschlaggebende Bedeutung von Vermögensinteressen ist rechtlich begründet"
        g.legallyQualifiedExceptionToFinancialWeight]]

def verifiedInterestGround (g : InterestGround) (source label : String) : Guard :=
  .all [fact source label g.legallyAssessedCircumstances, permissibleWeightOfInterest g]

def childrenOpposeAdoption (f : ChildInterestFacts) : Guard :=
  .any [verifiedInterestGround f.interestsOfApplicantsChildren opposingInterestsId
      "Überwiegende Interessen der Kinder des Annehmenden stehen der Annahme entgegen",
    verifiedInterestGround f.interestsOfAdopteesChildren opposingInterestsId
      "Überwiegende Interessen der Kinder des Anzunehmenden stehen der Annahme entgegen"]

def childrenEndangerAdopteesInterests (f : ChildInterestFacts) : Guard :=
  verifiedInterestGround f.riskToAdopteeFromApplicantsChildren endangermentId
    "Kinder des Annehmenden gefährden nach der festgestellten Prognose Interessen des Anzunehmenden"

structure AdoptionMerits where
  context : MeritsContext
  welfare : WelfareMerits := {}
  family : FamilyConfiguration := {}
  earlierAdoption : EarlierAdoptionRecord := {}
  trialCare : CareTrialFacts := {}
  childInterests : ChildInterestFacts := {}
  deriving Repr

def requirementsBeforeChildConsent (f : AdoptionMerits) (t : Tick) : Guard :=
  .all [minorAdoptionContext f.context childWelfareId, welfareRequirements f.welfare,
    familyFormAndAgePermitAdoption f.family, earlierAdoptionRequirements f.family f.earlierAdoption t,
    trialCareRequirement f.trialCare t, .deny (childrenOpposeAdoption f.childInterests),
    .deny (childrenEndangerAdopteesInterests f.childInterests)]

structure RelatedAct where
  occurs : Event := {}
  concernsThisAdoptionAndLegalQuestion : Evidence := .unknown
  deriving Repr

def RelatedAct.by (e : RelatedAct) (source label : String) (t : Tick) : Guard :=
  .all [e.occurs.byCutoff source label t,
    fact source "Ereignis gehört rechtlich zu dieser Annahme und genau der geprüften Erklärung oder Rolle"
      e.concernsThisAdoptionAndLegalQuestion]

structure FormalConsent where
  declaration : Declaration := {}
  notariallyRecorded : Evidence := .unknown
  receiptByFamilyCourt : RelatedAct := {}
  deriving Repr

def formalChildConsent (d : FormalConsent) (actor : Actor) (source : String) (t : Tick) : Guard :=
  .all [d.declaration.made.byCutoff source "Einwilligungserklärung wurde abgegeben" t,
    KinshipAndParentage.actorIs source "Die Einwilligung wurde von der nach diesem Zweig verlangten Person erklärt" d.declaration.actor actor,
    KinshipAndParentage.unconditional d.declaration source,
    fact source "Die Einwilligung ist im Sinne des § 1750 notariell beurkundet" d.notariallyRecorded,
    d.receiptByFamilyCourt.by source "Die Einwilligung ging im Rechtssinne beim Familiengericht zu" t,
    precedesOrCoincides d.declaration.made d.receiptByFamilyCourt.occurs source
      "Die Erklärung lag bei Zugang bereits vor"]

inductive RepresentativeRole where
  | parents | guardian | custodian | otherStatutoryRepresentative | none | unknown | disputed
  deriving BEq, DecidableEq, Repr

inductive RepresentativeContribution where
  | consentInsteadOfChild | approvalOfChildsOwnConsent | other | unknown | disputed
  deriving BEq, DecidableEq, Repr

structure ParentShare where
  parent : String
  declarationCoversThisRequiredShare : Evidence := .unknown
  declaredConsentForChild : FormalConsent := {}
  approvedChildsOwnConsent : RelatedAct := {}
  irrevocableOwnAdoptionConsent : RelatedAct := {}
  irrevocableOwnConsentStillInForce : Evidence := .unknown
  effectiveCourtReplacementOfOwnConsent : RelatedAct := {}
  replacementOfOwnConsentStillInForce : Evidence := .unknown
  deriving Repr

structure RepresentativeResponse where
  contribution : RepresentativeContribution := .unknown
  acts : RelatedAct := {}
  deriving Repr

structure ChildRepresentativeFacts where
  role : RepresentativeRole := .unknown
  legalAuthorizationForExactMatter : Evidence := .unknown
  representativesConsent : FormalConsent := {}
  approvalOfPersonalConsent : RelatedAct := {}
  parents : List ParentShare := []
  allRequiredParentSharesDetermined : Evidence := .unknown
  refused : RepresentativeResponse := {}
  soundReasonForRefusal : Evidence := .unknown
  replacedByCourt : RepresentativeResponse := {}
  deriving Repr

private def parentRepresentative (f : ChildRepresentativeFacts) (source : String) : Guard :=
  fact source "Der beurteilte Erklärungsanteil wäre von den gesetzlichen Elternvertretungen zu leisten"
    (match f.role with
      | .parents => .yes | .unknown => .unknown | .disputed => .disputed | _ => .no)

private def otherRepresentative (f : ChildRepresentativeFacts) (source : String) : Guard :=
  fact source "Der betreffende gesetzliche Vertreter ist Vormund, Pfleger oder sonstiger gesetzlicher Vertreter"
    (match f.role with
      | .guardian | .custodian | .otherStatutoryRepresentative => .yes
      | .unknown => .unknown | .disputed => .disputed | _ => .no)

private def guardianOrCustodian (f : ChildRepresentativeFacts) : Guard :=
  fact replaceGuardianId "Verweigernder gesetzlicher Vertreter ist gerade der zuständige Vormund oder Pfleger"
    (match f.role with
      | .guardian | .custodian => .yes | .unknown => .unknown | .disputed => .disputed | _ => .no)

def parentShareExempted (p : ParentShare) (t : Tick) : Guard :=
  .all [fact parentalWaiverId "Dieser Elternteil und sein eigener Elternanteil sind der konkreten Annahme zugeordnet"
      p.declarationCoversThisRequiredShare,
    .any [.all [p.irrevocableOwnAdoptionConsent.by parentalWaiverId
          "Unwiderrufliche eigene Einwilligung des Elternteils nach §§ 1747 und 1750 ist wirksam geworden" t,
        fact parentalWaiverId "Diese Einwilligung besteht im Bewertungszeitpunkt unter Beachtung von § 1750 Absatz 4 fort"
          p.irrevocableOwnConsentStillInForce],
      .all [p.effectiveCourtReplacementOfOwnConsent.by parentalWaiverId "Eigene Einwilligung des Elternteils wurde nach § 1748 wirksam ersetzt" t,
        fact parentalWaiverId "Die zugeordnete Ersetzung entfaltet im Bewertungszeitpunkt weiter Wirkung"
          p.replacementOfOwnConsentStillInForce]]]

private def contributionSource : RepresentativeContribution → String
  | .consentInsteadOfChild => childRepresentativeId
  | _ => childApprovalId

private def parentShareOrdinarilySatisfied (p : ParentShare) (k : RepresentativeContribution) (t : Tick) : Guard :=
  let source := contributionSource k
  .all [fact source "Der rechtlich verlangte Elternanteil ist durch diese Erklärung abgedeckt" p.declarationCoversThisRequiredShare,
    match k with
    | .consentInsteadOfChild => formalChildConsent p.declaredConsentForChild .legalRepresentative source t
    | .approvalOfChildsOwnConsent => p.approvedChildsOwnConsent.by source
        "Der Elternteil hat der konkreten eigenen Einwilligung des Kindes rechtlich wirksam zugestimmt" t
    | _ => .bottom]

private def parentSharesComplete (f : ChildRepresentativeFacts) : Guard :=
  .all [fact parentalWaiverId "Alle für den konkreten Vertretungszweig nötigen Elternanteile sind einzeln bestimmt"
      f.allRequiredParentSharesDetermined,
    .check "Mindestens ein tatsächlich zu prüfender Elternanteil ist bezeichnet" !f.parents.isEmpty,
    .check "Die bezeichneten Elternanteile haben eindeutige personenspezifische Zuordnungen"
      (decide (f.parents.map (·.parent)).Nodup && f.parents.all (fun p => !p.parent.isEmpty))]

def parentDeclarationsAccountedFor (f : ChildRepresentativeFacts) (k : RepresentativeContribution) (t : Tick) : Guard :=
  .all [parentRepresentative f (contributionSource k),
    match k with
    | .consentInsteadOfChild | .approvalOfChildsOwnConsent => .top
    | .other => .bottom
    | .unknown => fact parentalWaiverId "Art der benötigten Erklärung ist bestimmt" .unknown
    | .disputed => fact parentalWaiverId "Art der benötigten Erklärung ist widersprüchlich eingegeben" .disputed,
    fact (contributionSource k) "Elternvertretung ist für den konkret erforderlichen Erklärungsanteil rechtlich festgestellt"
      f.legalAuthorizationForExactMatter,
    parentSharesComplete f,
    .all (f.parents.map fun parent => .any [parentShareOrdinarilySatisfied parent k t, parentShareExempted parent t])]

private def otherRepresentativeContribution (f : ChildRepresentativeFacts) (k : RepresentativeContribution) (t : Tick) : Guard :=
  let source := contributionSource k
  .all [otherRepresentative f source,
    fact source "Gesetzlicher Vertreter ist zur Erklärung gerade in dieser Angelegenheit befugt"
      f.legalAuthorizationForExactMatter,
    match k with
    | .consentInsteadOfChild => formalChildConsent f.representativesConsent .legalRepresentative source t
    | .approvalOfChildsOwnConsent => f.approvalOfPersonalConsent.by source
        "Zustimmung zur eigenen Einwilligung des Kindes ist vom gesetzlichen Vertreter wirksam erteilt" t
    | _ => .bottom]

private def representativeContributionIs (observed expected : RepresentativeContribution) (source label : String) : Guard :=
  fact source label (match observed with
    | .unknown => .unknown | .disputed => .disputed | mode => if mode == expected then .yes else .no)

def courtMayReplaceGuardianContribution (f : ChildRepresentativeFacts) (k : RepresentativeContribution) (t : Tick) : Guard :=
  .all [guardianOrCustodian f,
    fact replaceGuardianId "Vormund oder Pfleger ist für den fraglichen Erklärungsanteil zuständig"
      f.legalAuthorizationForExactMatter,
    representativeContributionIs f.refused.contribution k replaceGuardianId "Weigerung betrifft genau die erforderliche Einwilligung oder Zustimmung",
    f.refused.acts.by replaceGuardianId "Vormund oder Pfleger verweigerte die konkret erforderliche Erklärung" t,
    absent replaceGuardianId "Ein triftiger Grund für die Weigerung liegt vor" f.soundReasonForRefusal]

def effectiveCourtReplacement (f : ChildRepresentativeFacts) (k : RepresentativeContribution) (t : Tick) : Guard :=
  .all [guardianOrCustodian f,
    fact replaceGuardianId "Ersetzter Vormund oder Pfleger war für genau diesen Erklärungsanteil zuständig"
      f.legalAuthorizationForExactMatter,
    representativeContributionIs f.replacedByCourt.contribution k replaceGuardianId "Wirksame Entscheidung ersetzt genau die betrachtete Erklärung",
    f.replacedByCourt.acts.by replaceGuardianId "Ersetzung durch das Familiengericht ist im maßgeblichen Verfahren wirksam" t,
    match f.refused.acts.occurs.occurred with
    | .yes => precedesOrCoincides f.refused.acts.occurs f.replacedByCourt.acts.occurs replaceGuardianId
        "Wirksame Ersetzung folgt auf die dokumentierte Weigerung"
    | .no | .unknown => .top
    | .disputed => fact replaceGuardianId "Die dem Ersetzungsverfahren zugeordnete Weigerung ist widersprüchlich eingegeben" .disputed]

def representativeConsentComponent (f : ChildRepresentativeFacts) (k : RepresentativeContribution) (t : Tick) : Guard :=
  .any [parentDeclarationsAccountedFor f k t, otherRepresentativeContribution f k t, effectiveCourtReplacement f k t]

structure AdoptionPronouncement where
  pronounced : RelatedAct := {}
  validServiceInThisProceeding : RelatedAct := {}
  reachedStatutorilyRelevantRecipient : Evidence := .unknown
  deriving Repr

def adoptionEffectAt (d : AdoptionPronouncement) (t : Tick) : Guard :=
  .all [d.pronounced.by childRevocationId "Familiengericht hat die Annahme ausgesprochen" t,
    d.validServiceInThisProceeding.by childRevocationId "Rechtlich wirksame Zustellung des Beschlusses nach § 197 Absatz 2 FamFG" t,
    fact childRevocationId "Zustellung erreichte den für diesen Ausspruch gesetzlich maßgeblichen Empfänger"
      d.reachedStatutorilyRelevantRecipient,
    precedesOrCoincides d.pronounced.occurs d.validServiceInThisProceeding.occurs childRevocationId
      "Zustellung folgt auf den Ausspruch der Annahme"]

structure ChildRevocation where
  ageAtRevocation : Option Nat := none
  capacityAtRevocation : Capacity := .unknown
  actor : Actor := .unknown
  recordedPublicly : Evidence := .unknown
  earlierConsentDeclaration : RelatedAct := {}
  givenToFamilyCourt : RelatedAct := {}
  concernsThisChildConsent : Evidence := .unknown
  deriving Repr

def childRevocationEffective (r : ChildRevocation) (d : AdoptionPronouncement) (t : Tick) : Guard :=
  .all [hasAge r.ageAtRevocation 14 childRevocationId "Alter des Kindes beim Widerruf",
    KinshipAndParentage.capacityIs childRevocationId "Kind war beim Widerruf nicht geschäftsunfähig"
      r.capacityAtRevocation [.capable, .limited],
    KinshipAndParentage.actorIs childRevocationId "Das Kind hat den Widerruf persönlich erklärt" r.actor .person,
    fact revocationFormId "Widerruf ist öffentlich beurkundet" r.recordedPublicly,
    r.earlierConsentDeclaration.by childRevocationId "Die widerrufene Einwilligungserklärung wurde davor abgegeben" t,
    r.givenToFamilyCourt.by childRevocationId "Widerruf wurde dem Familiengericht gegenüber rechtlich wirksam erklärt" t,
    fact childRevocationId "Erklärung widerruft gerade die hier geprüfte Einwilligung" r.concernsThisChildConsent,
    precedesOrCoincides r.earlierConsentDeclaration.occurs r.givenToFamilyCourt.occurs childRevocationId
      "Die Einwilligungserklärung lag beim Widerruf bereits vor",
    match r.givenToFamilyCourt.occurs.time with
    | some revokedAt => .deny (adoptionEffectAt d revokedAt)
    | none => fact childRevocationId "Zeitpunkt des Widerrufs gegenüber dem Familiengericht ist bestimmt" .unknown]

structure ChildConsentFacts where
  completedAgeAtDeclaration : Option Nat := none
  childCapacityAtDeclaration : Capacity := .unknown
  personalDeclaration : FormalConsent := {}
  representative : ChildRepresentativeFacts := {}
  revocation : ChildRevocation := {}
  pronouncement : AdoptionPronouncement := {}
  applicationWithdrawnOrDenied : RelatedAct := {}
  deriving Repr

def childRequiresRepresentation (f : ChildConsentFacts) : Guard :=
  .any [.deny (hasAge f.completedAgeAtDeclaration 14 childRepresentativeId "Alter des Kindes bei der Einwilligung"),
    KinshipAndParentage.capacityIs childRepresentativeId "Kind ist bei der Einwilligung geschäftsunfähig"
      f.childCapacityAtDeclaration [.incapable]]

def childMustConsentPersonally (f : ChildConsentFacts) : Guard :=
  .all [hasAge f.completedAgeAtDeclaration 14 childPersonalId "Alter des Kindes bei der Einwilligung",
    KinshipAndParentage.capacityIs childPersonalId "Kind ist bei der Einwilligung nicht geschäftsunfähig"
      f.childCapacityAtDeclaration [.capable, .limited]]

def childConsentInitiallyEstablished (f : ChildConsentFacts) (t : Tick) : Guard :=
  .any [.all [childRequiresRepresentation f, representativeConsentComponent f.representative .consentInsteadOfChild t],
    .all [childMustConsentPersonally f, formalChildConsent f.personalDeclaration .person childPersonalId t,
      representativeConsentComponent f.representative .approvalOfChildsOwnConsent t]]

def revocationOfEstablishedConsent (f : ChildConsentFacts) (t : Tick) : Guard :=
  let r := f.revocation
  let personallyDeclared := f.personalDeclaration.declaration.made
  let matchingPersonalDeclaration := match personallyDeclared.time, r.earlierConsentDeclaration.occurs.time, r.givenToFamilyCourt.occurs.time with
    | some personalAt, some earlierAt, some revokedAt => .all [
      if personalAt == earlierAt then .top else
        fact childRevocationId "Widerrufsbezug und Abgabezeit der persönlich geprüften Einwilligung widersprechen sich" .disputed,
      .check "Persönlich geprüfte Einwilligung war beim Widerruf bereits erklärt" (personalAt ≤ revokedAt)]
    | _, _, _ => fact childRevocationId "Bezugszeitpunkt der konkreten persönlichen Erklärung ist bestimmt" .unknown
  .all [childRevocationEffective r f.pronouncement t,
    .any [childRequiresRepresentation f,
      .all [childMustConsentPersonally f,
        fact childRevocationId "Widerruf und persönliche Einwilligung betreffen die rechtlich zugeordnete Annahme"
          f.personalDeclaration.receiptByFamilyCourt.concernsThisAdoptionAndLegalQuestion,
        matchingPersonalDeclaration]]]

def childConsentRequirements (c : MeritsContext) (f : ChildConsentFacts) (t : Tick) : Guard :=
  .all [minorAdoptionContext c childConsentRequiredId, childConsentInitiallyEstablished f t,
    .deny (revocationOfEstablishedConsent f t),
    .deny (f.applicationWithdrawnOrDenied.by childConsentRequiredId
      "Annahmeantrag wurde zurückgenommen oder Annahme versagt" t)]

def assessedMinorAdoptionRequirements (m : AdoptionMerits) (f : ChildConsentFacts) (t : Tick) : Guard :=
  .all [requirementsBeforeChildConsent m t, childConsentRequirements m.context f t]

private def branch (subject id : String) (sources : List String) (outcome : String) (guard : Guard)
    (atTime : Option Tick := none) : Branch String := { id, sources, subject, outcome, guard, eventAt := atTime }

private def purelyFinancialGroundDoesNotControl (g : InterestGround) : Guard :=
  .all [fact propertyWeightId "Ohne das Vermögensinteresse würde der bezeichnete Einwand nicht ausschlagen"
      (match g.financialWeight with
        | .decisive => .yes | .notDecisive => .no | .unknown => .unknown | .disputed => .disputed),
    fact propertyWeightId "Ein konkret beurteiltes Interesse wurde vorgebracht" g.legallyAssessedCircumstances,
    absent propertyWeightId "Atypisch ausschlaggebende Bedeutung ist rechtlich bestätigt" g.legallyQualifiedExceptionToFinancialWeight]

def meritsBranches (f : AdoptionMerits) (t : Tick) : List (Branch String) :=
  let s := f.context.child
  let w := f.welfare
  let family := f.family
  [branch s "adoption-serves-child-welfare" [childWelfareId]
      "Die Annahme dient dem Wohl des Kindes"
      (fact childWelfareId "Die Annahme dient dem Wohl gerade dieses Kindes" w.servesChildsWelfare),
    branch s "parent-child-bond-expected" [predictedBondId]
      "Das Entstehen eines Eltern-Kind-Verhältnisses wird im Fall erwartet"
      (fact predictedBondId "Prognose zum Eltern-Kind-Verhältnis ist positiv" w.parentChildRelationshipExpected),
    branch s "improper-placement-triggers-higher-threshold" [unlawfulPlacementId]
      "Festgestellte Mitwirkung, Beauftragung oder Belohnung löst den erhöhten Regelmaßstab aus"
      (stricterWelfareThresholdInvoked w),
    branch s "enhanced-child-welfare-necessity-or-exception" [heightenedWelfareId]
      "Für den ausgelösten erhöhten Maßstab ist Erforderlichkeit oder eine begründete atypische Ausnahme festgestellt"
      (.all [stricterWelfareThresholdInvoked w, stricterWelfareThresholdMet w]),
    branch s "unmarried-adoption-alone" [unmarriedAloneId] "Die gewählte Einzelannahme entspricht der Regel für Unverheiratete"
      (unmarriedMayAdoptAlone family),
    branch s "joint-adoption-by-married-couple" [jointSpousesId] "Die Annehmenden sind Ehegatten und nehmen gemeinschaftlich an"
      (spousesMayAdoptJointly family),
    branch s "stepchild-adoption-alone" [stepchildId] "Die Einzelannahme betrifft das Kind des anderen Ehegatten"
      (spouseMayAdoptStepchildAlone family),
    branch s "partner-child-adoption-correspondingly" [stepchildId, stepAgeId]
      "Die Stiefkinderregeln sind für den rechtlich qualifizierten Fall nach § 1766a entsprechend anwendbar"
      (correspondingPartnerChildAdoption family),
    branch s "adoption-alone-if-the-other-spouse-cannot" [spouseUnableId] "Die bezeichnete alters- oder kapazitätsbedingte Ausnahme für Einzelannahme liegt vor"
      (spouseMayAdoptAloneIfOtherCannot family),
    branch s "ordinary-minimum-age-reached" [baseAgeId] "Allgemeine Altersgrenze von 25 vollendeten Lebensjahren ist erreicht"
      (.all [.any [unmarriedMayAdoptAlone family, spouseMayAdoptAloneIfOtherCannot family], normalMinimumAge family]),
    branch s "stepchild-minimum-age-reached" [stepAgeId] "Im Stiefkindzweig ist die Altersgrenze von 21 vollendeten Lebensjahren erreicht"
      (.all [.any [spouseMayAdoptStepchildAlone family, correspondingPartnerChildAdoption family], stepchildMinimumAge family]),
    branch s "joint-minimum-ages-reached" [jointAgeId] "Bei gemeinsam annehmenden Ehegatten sind beide gesetzlichen Altersgrenzen erfüllt"
      (.all [spousesMayAdoptJointly family, spousesJointMinimumAges family]),
    branch s "earlier-adoption-restriction-cleared" [priorAdoptionId] "Ein früheres Annahmeverhältnis sperrt die vorliegende Annahme im geprüften Umfang nicht"
      (earlierAdoptionRequirements family f.earlierAdoption t),
    branch s "earlier-adoption-bars-proposal" [priorAdoptionId] "Das bisherige Annahmeverhältnis und der noch lebende Annehmende sperren diese weitere Annahme"
      (knownEarlierAdoptionBars family f.earlierAdoption t),
    branch s "trial-care-rule-met" [careTrialId] "Angemessene Pflegezeit oder rechtlich begründete Ausnahme sind belegt"
      (trialCareRequirement f.trialCare t),
    branch s "children-have-overriding-opposing-interests" [opposingInterestsId] "Überwiegende Interessen der bezeichneten Kinder stehen der Annahme entgegen"
      (childrenOpposeAdoption f.childInterests),
    branch s "children-of-adopter-threaten-adoptee-interests" [endangermentId] "Relevante Gefährdung der Interessen des Kindes durch Kinder des Annehmenden ist festgestellt"
      (childrenEndangerAdopteesInterests f.childInterests),
    branch s "financial-interest-does-not-control" [propertyWeightId]
      "Der bezeichnete Vermögenseinwand erhält ohne belegte rechtliche Ausnahme kein ausschlaggebendes Gewicht"
      (.any [purelyFinancialGroundDoesNotControl f.childInterests.interestsOfApplicantsChildren,
        purelyFinancialGroundDoesNotControl f.childInterests.interestsOfAdopteesChildren,
        purelyFinancialGroundDoesNotControl f.childInterests.riskToAdopteeFromApplicantsChildren]),
    branch s "initial-adoption-merits-met" [childWelfareId, priorAdoptionId, careTrialId, opposingInterestsId]
      "Die erfassten materiellen Voraussetzungen aus §§ 1741–1745 BGB sind für diesen Sachverhalt erfüllt"
      (requirementsBeforeChildConsent f t)]

def childConsentBranches (m : AdoptionMerits) (f : ChildConsentFacts) (t : Tick) : List (Branch String) :=
  let s := m.context.child
  let rep := f.representative
  let required := minorAdoptionContext m.context childConsentRequiredId
  let replacementCases action := Guard.any [
    .all [childRequiresRepresentation f, action rep .consentInsteadOfChild t],
    .all [childMustConsentPersonally f, action rep .approvalOfChildsOwnConsent t]]
  let revoked := revocationOfEstablishedConsent f t
  [branch s "child-consent-statutory-requirement" [childConsentRequiredId] "Die Annahme fällt in den Anwendungsbereich der gesetzlich erforderlichen Einwilligung des Kindes"
      required,
    branch s "representative-alone-must-consent-for-child" [childRepresentativeId]
      "Wegen Alter oder Geschäftsunfähigkeit ist für das Kind allein der gesetzliche Vertreter erklärungsbefugt"
      (.all [required, childRequiresRepresentation f]),
    branch s "representative-child-consent-established" [childRepresentativeId]
      "Die Vertretungseinwilligung oder eine gesetzlich gleichwirkende Lösung ist für den bezeichneten minderjährigen Anzunehmenden nachgewiesen"
      (.all [required, childRequiresRepresentation f, representativeConsentComponent rep .consentInsteadOfChild t]),
    branch s "child-must-consent-personally" [childPersonalId]
      "Das mindestens vierzehnjährige und nicht geschäftsunfähige Kind muss die Einwilligung selbst erklären"
      (.all [required, childMustConsentPersonally f]),
    branch s "personal-child-consent-received" [childPersonalId] "Die formgerechte eigene Einwilligung des Kindes ist beim Familiengericht eingegangen"
      (.all [required, childMustConsentPersonally f, formalChildConsent f.personalDeclaration .person childPersonalId t])
      f.personalDeclaration.receiptByFamilyCourt.occurs.time,
    branch s "child-personal-consent-representative-approval" [childApprovalId]
      "Der gesetzlich notwendige Zustimmungsanteil zur eigenen Einwilligung des Kindes ist rechtlich gedeckt"
      (.all [required, childMustConsentPersonally f, representativeConsentComponent rep .approvalOfChildsOwnConsent t]),
    branch s "family-court-replacement-available" [replaceGuardianId]
      "Das Familiengericht kann die ohne triftigen Grund verweigerte Erklärung des Vormunds oder Pflegers ersetzen"
      (.all [required, replacementCases courtMayReplaceGuardianContribution]),
    branch s "family-court-replacement-effective" [replaceGuardianId] "Die gerichtliche Ersetzung des konkret erforderlichen Erklärungsanteils ist wirksam"
      (.all [required, replacementCases effectiveCourtReplacement]) rep.replacedByCourt.acts.occurs.time,
    branch s "parental-share-needs-no-extra-declaration" [parentalWaiverId]
      "Die zusätzliche Erklärung entfällt für den Elternanteil mit wirksam unwiderruflicher Einwilligung oder gerichtlicher Ersetzung"
      (.all [required, parentRepresentative rep parentalWaiverId, parentSharesComplete rep,
        .any (rep.parents.map fun parent => parentShareExempted parent t)]),
    branch s "child-revocation-before-effective-adoption" [childRevocationId, revocationFormId, revocationNoApprovalId]
      "Das Kind hat vor Wirksamwerden des Ausspruchs öffentlich beurkundet gegenüber dem Familiengericht widerrufen. Vertreterzustimmung ist für den Widerruf entbehrlich"
      (.all [required, revoked]) f.revocation.givenToFamilyCourt.occurs.time,
    branch s "adoption-pronounced-by-court" [childRevocationId] "Der Annahmebeschluss wurde ausgesprochen"
      (f.pronouncement.pronounced.by childRevocationId "Ausspruch ist erfolgt" t) f.pronouncement.pronounced.occurs.time,
    branch s "adoption-pronouncement-effective" [childRevocationId]
      "Der ausgesprochene Beschluss ist mit der gesetzlich maßgeblichen Zustellung wirksam geworden"
      (adoptionEffectAt f.pronouncement t) f.pronouncement.validServiceInThisProceeding.occurs.time,
    branch s "child-consent-effective" [childConsentRequiredId] "Die Erfordernisse der Einwilligung des Kindes sind am Bezugszeitpunkt erfüllt"
      (childConsentRequirements m.context f t),
    branch s "requirements-of-selected-child-adoption-fragment-met" [childConsentRequiredId, childWelfareId]
      "Die in §§ 1741 bis 1746 BGB geprüften Anforderungen sind unter den bezeichneten Befunden erfüllt"
      (assessedMinorAdoptionRequirements m f t)]

private def actAt (t : Tick) : RelatedAct := ⟨Event.known t, .yes⟩
private def noAct : RelatedAct := ⟨noEvent, .no⟩
private def unresolved (g : Guard) : Bool := !g.established && !g.established false

private def scope : MeritsContext := ⟨"Kind K", "Annehmender A", .yes, .yes⟩
private def normalWelfare : WelfareMerits := {
  servesChildsWelfare := .yes, parentChildRelationshipExpected := .yes, participationInquiryComplete := .yes,
  adoptionNecessaryForChildWelfare := .no, qualifiedAtypicalException := .no }
private def legallyImproperPlacement : PlacementInvolvement := {
  applicantAndChildMatched := .yes, placementForAdoption := .yes, unlawfulOrImmoralMediation := .yes,
  unlawfulOrImmoralTransfer := .no, tookPart := .no, askedSomeoneElseToDoIt := .yes, rewardedSomeoneForIt := .no }
private def withIllegalPlacement : WelfareMerits := { normalWelfare with involvementAssessments := [legallyImproperPlacement] }
private def soleUnmarried : FamilyConfiguration := {
  composition := .single, maritalStatus := .unmarried, completedAgeOfApplicant := some 25,
  jointCandidatesAreMutualSpouses := .no, childOfTheSpouse := .no, qualifiedPartnerChildContextUnder1766a := .no }
private def marriedPair : FamilyConfiguration := {
  soleUnmarried with
  composition := .joint, maritalStatus := .married, jointCandidatesAreMutualSpouses := .yes,
  completedAgeOfApplicant := some 21, completedAgeOfJointCandidateOrUnavailableSpouse := some 25 }
private def singleSpouseWithUnavailablePartner : FamilyConfiguration := {
  soleUnmarried with
  maritalStatus := .married, assessedOtherSpouseBelongsToThisMarriage := .yes,
  spouseCapacity := .capable, completedAgeOfJointCandidateOrUnavailableSpouse := some 20 }
private def stepchildCase : FamilyConfiguration := {
  singleSpouseWithUnavailablePartner with childOfTheSpouse := .yes, completedAgeOfApplicant := some 21 }
private def earlier : EarlierAdoption := {
  actualEarlierAdoption := Event.known 3, concernsThisChildAndEarlierAdopter := .yes,
  earlierRelationshipEnded := noEvent, earlierAdopterDied := noEvent,
  singleApplicantMarriedToThisEarlierAdopter := .no, singlePartnerRouteConcernsThisEarlierAdopter := .no }
private def ordinaryTrial : CareTrialFacts := {
  applicantOrJointApplicantsCaredForThisChild := .yes, careBegan := Event.known 4,
  accruedDurationAdequate := .yes, legallyJustifiedExceptionFromTrialCare := .no }
private def noInterestGround : InterestGround := ⟨.no, .notDecisive, .no⟩
private def weightyInterest : InterestGround := ⟨.yes, .notDecisive, .no⟩
private def purelyFinancialInterest : InterestGround := ⟨.yes, .decisive, .no⟩
private def normalMerits : AdoptionMerits := {
  context := scope, welfare := normalWelfare, family := soleUnmarried,
  earlierAdoption := ⟨[], .yes⟩, trialCare := ordinaryTrial,
  childInterests := ⟨noInterestGround, noInterestGround, noInterestGround⟩ }

private def notarialConsent (actor : Actor) : FormalConsent := {
  declaration := { made := Event.known 6, actor, conditional := .no, fixedTerm := .no },
  notariallyRecorded := .yes, receiptByFamilyCourt := actAt 8 }
private def noConsent : FormalConsent := { declaration := { made := noEvent }, receiptByFamilyCourt := noAct }
private def noRevocation : ChildRevocation := { givenToFamilyCourt := noAct }
private def noPronouncement : AdoptionPronouncement := { pronounced := noAct, validServiceInThisProceeding := noAct }
private def guardian : ChildRepresentativeFacts := {
  role := .guardian, legalAuthorizationForExactMatter := .yes,
  representativesConsent := notarialConsent .legalRepresentative, approvalOfPersonalConsent := actAt 9,
  refused := { acts := noAct }, replacedByCourt := { acts := noAct } }
private def thirteen : ChildConsentFacts := {
  completedAgeAtDeclaration := some 13, childCapacityAtDeclaration := .limited,
  personalDeclaration := noConsent, representative := guardian, revocation := noRevocation,
  pronouncement := noPronouncement, applicationWithdrawnOrDenied := noAct }
private def fourteen : ChildConsentFacts := {
  thirteen with
  completedAgeAtDeclaration := some 14, personalDeclaration := notarialConsent .person,
  representative := { guardian with representativesConsent := noConsent } }
private def eventualPronouncement : AdoptionPronouncement := {
  pronounced := actAt 12, validServiceInThisProceeding := actAt 20, reachedStatutorilyRelevantRecipient := .yes }
private def legallyRevoked : ChildRevocation := {
  ageAtRevocation := some 14, capacityAtRevocation := .limited, actor := .person,
  recordedPublicly := .yes, earlierConsentDeclaration := actAt 6, givenToFamilyCourt := actAt 16,
  concernsThisChildConsent := .yes }
private def revokedAfterPronouncement : ChildConsentFacts := {
  fourteen with revocation := legallyRevoked, pronouncement := eventualPronouncement }
private def refusedByGuardian : ChildRepresentativeFacts := {
  guardian with
  representativesConsent := noConsent, approvalOfPersonalConsent := noAct,
  refused := ⟨.approvalOfChildsOwnConsent, actAt 10⟩, soundReasonForRefusal := .no }
private def courtReplacesApproval : ChildRepresentativeFacts := {
  refusedByGuardian with replacedByCourt := ⟨.approvalOfChildsOwnConsent, actAt 18⟩ }
private def courtReplacesConsent : ChildRepresentativeFacts := {
  refusedByGuardian with
  refused := ⟨.consentInsteadOfChild, actAt 10⟩, replacedByCourt := ⟨.consentInsteadOfChild, actAt 18⟩ }
private def parentWithOwnConsent : ParentShare := {
  parent := "N", declarationCoversThisRequiredShare := .yes,
  declaredConsentForChild := noConsent, approvedChildsOwnConsent := noAct,
  irrevocableOwnAdoptionConsent := actAt 7, irrevocableOwnConsentStillInForce := .yes,
  effectiveCourtReplacementOfOwnConsent := noAct, replacementOfOwnConsentStillInForce := .no }
private def otherParentAccepted : ParentShare := {
  parentWithOwnConsent with
  parent := "M", irrevocableOwnAdoptionConsent := noAct, approvedChildsOwnConsent := actAt 9 }
private def remainingParent : ChildRepresentativeFacts := {
  guardian with
  role := .parents, parents := [parentWithOwnConsent], allRequiredParentSharesDetermined := .yes,
  representativesConsent := noConsent, approvalOfPersonalConsent := noAct }
private def latePersonalConsentDespiteEarlierRevocation : ChildConsentFacts := {
  fourteen with
  personalDeclaration := { fourteen.personalDeclaration with
    declaration := { fourteen.personalDeclaration.declaration with made := Event.known 22 }, receiptByFamilyCourt := actAt 23 },
  representative := { fourteen.representative with approvalOfPersonalConsent := actAt 24 },
  revocation := legallyRevoked }

/-- Die Erforderlichkeit im erhöhten Zweig ist ein eigener Befund. -/
theorem ordinaryAndHeightenedWelfareCases :
    (welfareRequirements normalWelfare).established = true ∧
    (welfareRequirements { normalWelfare with parentChildRelationshipExpected := .no }).established false = true ∧
    (stricterWelfareThresholdInvoked withIllegalPlacement).established = true ∧
    (welfareRequirements withIllegalPlacement).established false = true ∧
    (welfareRequirements { withIllegalPlacement with adoptionNecessaryForChildWelfare := .yes }).established = true ∧
    (welfareRequirements { withIllegalPlacement with qualifiedAtypicalException := .yes }).established = true ∧
    unresolved (welfareRequirements { normalWelfare with participationInquiryComplete := .unknown }) = true := by decide

theorem distinctMarriageAndAgePaths :
    (familyFormAndAgePermitAdoption soleUnmarried).established = true ∧
    (familyFormAndAgePermitAdoption { soleUnmarried with completedAgeOfApplicant := some 24 }).established false = true ∧
    (familyFormAndAgePermitAdoption { soleUnmarried with composition := .joint }).established false = true ∧
    (familyFormAndAgePermitAdoption marriedPair).established = true ∧
    (familyFormAndAgePermitAdoption { marriedPair with
      completedAgeOfApplicant := some 25, completedAgeOfJointCandidateOrUnavailableSpouse := some 21 }).established = true ∧
    (familyFormAndAgePermitAdoption { marriedPair with
      completedAgeOfApplicant := some 24, completedAgeOfJointCandidateOrUnavailableSpouse := some 24 }).established false = true ∧
    (spouseMayAdoptAloneIfOtherCannot stepchildCase).established = true ∧
    (normalMinimumAge stepchildCase).established false = true ∧
    (familyFormAndAgePermitAdoption stepchildCase).established = true ∧
    (familyFormAndAgePermitAdoption singleSpouseWithUnavailablePartner).established = true ∧
    (familyFormAndAgePermitAdoption { singleSpouseWithUnavailablePartner with completedAgeOfApplicant := some 24 }).established false = true ∧
    (familyFormAndAgePermitAdoption { soleUnmarried with
      completedAgeOfApplicant := some 21, qualifiedPartnerChildContextUnder1766a := .yes }).established = true := by decide

theorem furtherAdoptionAndCareTrialCases :
    (knownEarlierAdoptionBars soleUnmarried ⟨[earlier], .yes⟩ 20).established = true ∧
    (earlierAdoptionRequirements stepchildCase ⟨[{ earlier with singleApplicantMarriedToThisEarlierAdopter := .yes }], .yes⟩
      20).established = true ∧
    (earlierAdoptionRequirements soleUnmarried ⟨[{ earlier with earlierAdopterDied := Event.known 17 }], .yes⟩
      17).established = true ∧
    (earlierAdoptionRequirements soleUnmarried ⟨[{ earlier with earlierRelationshipEnded := Event.known 13 }], .yes⟩
      20).established = true ∧
    unresolved (earlierAdoptionRequirements soleUnmarried ⟨[], .unknown⟩ 20) = true ∧
    (trialCareRequirement ordinaryTrial 20).established = true ∧
    (trialCareRequirement { ordinaryTrial with accruedDurationAdequate := .no } 20).established false = true ∧
    (trialCareRequirement { ordinaryTrial with
      accruedDurationAdequate := .no, legallyJustifiedExceptionFromTrialCare := .yes } 20).established = true := by decide

theorem childInterestObjectionCases :
    (requirementsBeforeChildConsent normalMerits 20).established = true ∧
    (childrenOpposeAdoption ⟨weightyInterest, noInterestGround, noInterestGround⟩).established = true ∧
    (childrenOpposeAdoption ⟨noInterestGround, weightyInterest, noInterestGround⟩).established = true ∧
    (childrenOpposeAdoption ⟨purelyFinancialInterest, noInterestGround, noInterestGround⟩).established false = true ∧
    (childrenEndangerAdopteesInterests ⟨purelyFinancialInterest, noInterestGround, weightyInterest⟩).established = true ∧
    (requirementsBeforeChildConsent { normalMerits with childInterests :=
      ⟨purelyFinancialInterest, noInterestGround, weightyInterest⟩ } 20).established false = true := by decide

theorem childDeclarationAndCapabilityCases :
    (childConsentRequirements scope thirteen 20).established = true ∧
    (childMustConsentPersonally thirteen).established false = true ∧
    (childConsentRequirements scope fourteen 20).established = true ∧
    (childConsentRequirements scope { fourteen with
      representative := { fourteen.representative with approvalOfPersonalConsent := noAct } } 20).established false = true ∧
    (childConsentRequirements scope { thirteen with
      completedAgeAtDeclaration := some 16, childCapacityAtDeclaration := .incapable } 20).established = true ∧
    (childConsentRequirements scope { fourteen with
      personalDeclaration := { fourteen.personalDeclaration with declaration :=
        { fourteen.personalDeclaration.declaration with conditional := .yes } } } 20).established false = true ∧
    (childConsentRequirements scope fourteen 7).established false = true := by decide

theorem revocationBetweenPronouncementAndServiceCases :
    (adoptionEffectAt eventualPronouncement 16).established false = true ∧
    (childRevocationEffective legallyRevoked eventualPronouncement 16).established = true ∧
    (childConsentRequirements scope revokedAfterPronouncement 16).established false = true ∧
    (adoptionEffectAt eventualPronouncement 20).established = true ∧
    (childRevocationEffective { legallyRevoked with givenToFamilyCourt := actAt 20 } eventualPronouncement 20).established false = true ∧
    (childRevocationEffective { legallyRevoked with recordedPublicly := .no } eventualPronouncement 16).established false = true ∧
    (childConsentRequirements scope { thirteen with revocation := legallyRevoked } 16).established false = true ∧
    (revocationOfEstablishedConsent latePersonalConsentDespiteEarlierRevocation 25).established false = true ∧
    (childConsentRequirements scope latePersonalConsentDespiteEarlierRevocation 25).established = true ∧
    (childConsentRequirements scope { fourteen with applicationWithdrawnOrDenied := actAt 16 } 16).established false = true := by decide

theorem guardianReplacementNeedsOwnEffectiveEvent :
    (courtMayReplaceGuardianContribution refusedByGuardian .approvalOfChildsOwnConsent 10).established = true ∧
    (courtMayReplaceGuardianContribution { refusedByGuardian with soundReasonForRefusal := .yes }
      .approvalOfChildsOwnConsent 10).established false = true ∧
    (courtMayReplaceGuardianContribution { refusedByGuardian with role := .parents }
      .approvalOfChildsOwnConsent 10).established false = true ∧
    (childConsentRequirements scope { fourteen with representative := courtReplacesApproval } 17).established false = true ∧
    (childConsentRequirements scope { fourteen with representative := courtReplacesApproval } 18).established = true ∧
    (childConsentRequirements scope { thirteen with representative := courtReplacesConsent } 18).established = true := by decide

theorem parentalWaiverDoesNotReplaceChildsOwnDeclaration :
    (childConsentRequirements scope { fourteen with representative := remainingParent } 20).established = true ∧
    (childConsentRequirements scope { fourteen with representative := remainingParent, personalDeclaration := noConsent }
      20).established false = true ∧
    (childConsentRequirements scope { thirteen with representative := remainingParent } 20).established = true ∧
    (childConsentRequirements scope { fourteen with representative := { remainingParent with parents :=
      [parentWithOwnConsent, { otherParentAccepted with approvedChildsOwnConsent := noAct }] } } 20).established false = true ∧
    (childConsentRequirements scope { fourteen with representative := { remainingParent with parents :=
      [parentWithOwnConsent, otherParentAccepted] } } 20).established = true ∧
    (parentShareExempted { parentWithOwnConsent with irrevocableOwnConsentStillInForce := .no } 20).established false = true ∧
    unresolved (parentShareExempted { parentWithOwnConsent with irrevocableOwnConsentStillInForce := .unknown } 20) = true ∧
    (parentShareExempted { parentWithOwnConsent with
      irrevocableOwnAdoptionConsent := noAct, effectiveCourtReplacementOfOwnConsent := actAt 19,
      replacementOfOwnConsentStillInForce := .yes } 20).established = true := by decide

private def demo (id description : String) (findings : List (Branch String)) (t : Tick) : PackageCase :=
  let premises := (findings.flatMap (·.guard.premises)).eraseDups
  { id := "ANNAHME-" ++ id, description, findings, asOf := some t, premises,
    issues := ((premises.filter (·.evidence == .disputed)).map (·.label)).eraseDups }

private def meritsCase (id description : String) (m : AdoptionMerits) (t : Tick := 20) : PackageCase :=
  demo id description (meritsBranches m t) t

private def consentCase (id description : String) (f : ChildConsentFacts) (t : Tick := 20)
    (m : AdoptionMerits := normalMerits) : PackageCase :=
  demo id description (childConsentBranches m f t) t

def package : Package := {
  id := "adoption-eligibility-and-child-consent", title := "Zulässigkeit und Einwilligung des Kindes nach §§ 1741–1746 BGB", cases := [
    meritsCase "UNMARRIED-TWENTY-FIVE" "Der nicht verheiratete Annehmende hat das 25. Lebensjahr vollendet. Die gesetzlichen Ausgangsvoraussetzungen und Regelpflege sind bestätigt."
      normalMerits,
    meritsCase "UNMARRIED-TWENTY-FOUR" "Der nicht verheiratete Annehmende hat das 24. Lebensjahr vollendet. Andere familienbezogene Wege sind nicht einschlägig."
      { normalMerits with family := { soleUnmarried with completedAgeOfApplicant := some 24 } },
    meritsCase "UNMARRIED-COMMON-ADOPTION" "Zwei nicht miteinander verheiratete Personen wollen gemeinschaftlich annehmen."
      { normalMerits with family := { soleUnmarried with composition := .joint } },
    meritsCase "MARRIED-AGES-TWENTY-ONE-AND-TWENTY-FIVE" "Ein Ehepaar beantragt die gemeinschaftliche Annahme. Der erste Ehegatte ist 21, der andere 25."
      { normalMerits with family := marriedPair },
    meritsCase "MARRIED-AGES-BOTH-TWENTY-FOUR" "Gemeinschaftlich annehmende Ehegatten sind beide 24 Jahre alt."
      { normalMerits with family := { marriedPair with
        completedAgeOfApplicant := some 24, completedAgeOfJointCandidateOrUnavailableSpouse := some 24 } },
    meritsCase "STEPCHILD-TWENTY-ONE" "Der 21-jährige Ehegatte will das Kind des anderen Ehegatten allein annehmen. Auch der einzige andere Ehegatte ist noch unter 21."
      { normalMerits with family := stepchildCase },
    meritsCase "OTHER-SPOUSE-UNDER-TWENTY-ONE" "Ein 25-jähriger Ehegatte will allein annehmen. Der andere Ehegatte ist unter 21. Das Kind ist kein Kind des Ehegatten."
      { normalMerits with family := singleSpouseWithUnavailablePartner },
    meritsCase "OTHER-SPOUSE-INCAPABLE" "Ein 25-jähriger Ehegatte will allein annehmen. Der andere Ehegatte ist über 21 und rechtlich geschäftsunfähig."
      { normalMerits with family := { singleSpouseWithUnavailablePartner with
        spouseCapacity := .incapable, completedAgeOfJointCandidateOrUnavailableSpouse := some 22 } },
    meritsCase "OTHER-SPOUSE-UNDER-TWENTY-ONE-AGE-FAIL" "Der andere Ehegatte ist unter 21 und beteiligt sich nicht. Für die bezeichnete Einzelannahme hat der 24-jährige Annehmende die allgemeine Altersgrenze noch nicht erreicht."
      { normalMerits with family := { singleSpouseWithUnavailablePartner with completedAgeOfApplicant := some 24 } },
    meritsCase "PARTNER-STEPCHILD-CORRESPONDENCE" "Eine Einzelannahme ist rechtlich als Partnerkindfall nach § 1766a qualifiziert. Der Annehmende ist 21."
      { normalMerits with family := { soleUnmarried with
        completedAgeOfApplicant := some 21, qualifiedPartnerChildContextUnder1766a := .yes } },
    meritsCase "CHILD-PARENT-BOND-MISSING" "Die Annahme dient dem Kindeswohl. Eine Eltern-Kind-Beziehung ist nach der Fallprognose nicht zu erwarten."
      { normalMerits with welfare := { normalWelfare with parentChildRelationshipExpected := .no } },
    meritsCase "PLACEMENT-ONLY-BENEFICIAL" "Eine gesetzes- oder sittenwidrige Vermittlung ist rechtlich qualifiziert. Der Annehmende hat einen Dritten beauftragt. Die Annahme dient dem Kindeswohl, ist aber ausdrücklich nicht erforderlich."
      { normalMerits with welfare := withIllegalPlacement },
    meritsCase "PLACEMENT-REQUIRED" "Missbilligte Mitwirkung ist festgestellt. Die Annahme ist zum Wohl des Kindes erforderlich."
      { normalMerits with welfare := { withIllegalPlacement with adoptionNecessaryForChildWelfare := .yes } },
    meritsCase "PLACEMENT-ATYPICAL-EXCEPTION" "Der erhöhte Soll-Maßstab greift. Eine rechtlich tragfähige atypische Abweichung ist ausdrücklich festgestellt."
      { normalMerits with welfare := { withIllegalPlacement with qualifiedAtypicalException := .yes } },
    meritsCase "PLACEMENT-REVIEW-OPEN" "Ob eine rechtlich missbilligte Mitwirkung konkret vorliegt, ist noch ungeklärt. Die strengere Erforderlichkeit ist nicht festgestellt."
      { normalMerits with welfare := { normalWelfare with participationInquiryComplete := .unknown } },
    meritsCase "EARLIER-ADOPTION-STILL-LIVE" "Das frühere Annahmeverhältnis besteht fort. Der frühere Annehmende lebt. Der allein neue Annehmende ist nicht dessen Ehegatte."
      { normalMerits with earlierAdoption := ⟨[earlier], .yes⟩ },
    meritsCase "EARLIER-ADOPTION-SPOUSE" "Ein früheres Annahmeverhältnis besteht fort. Der lebende frühere Annehmende ist der Ehegatte des neuen Bewerbers."
      { normalMerits with
        family := stepchildCase, earlierAdoption := ⟨[{ earlier with singleApplicantMarriedToThisEarlierAdopter := .yes }], .yes⟩ },
    meritsCase "EARLIER-ADOPTER-DEATH" "Das frühere Annahmeverhältnis ist belegt. Der bisherige Annehmende starb bei t17. Geprüft wird die Sperre am Zeitpunkt t17."
      { normalMerits with earlierAdoption := ⟨[{ earlier with earlierAdopterDied := Event.known 17 }], .yes⟩ } 17,
    meritsCase "EARLIER-ADOPTION-TERMINATED" "Die frühere Annahme ist trotz fortbestehenden Lebens des früheren Annehmenden seit t13 beendet."
      { normalMerits with earlierAdoption := ⟨[{ earlier with earlierRelationshipEnded := Event.known 13 }], .yes⟩ },
    meritsCase "EARLIER-ADOPTION-UNKNOWN" "Ob ein weiteres früheres Annahmeverhältnis zu berücksichtigen ist, bleibt offen."
      { normalMerits with earlierAdoption := ⟨[], .unknown⟩ },
    meritsCase "INADEQUATE-TRIAL-CARE" "Die bereits begonnene Pflegezeit reicht nach der rechtlichen Fallbeurteilung für den erwogenen Ausspruch noch nicht aus. Eine atypische Ausnahme ist verneint."
      { normalMerits with trialCare := { ordinaryTrial with accruedDurationAdequate := .no } },
    meritsCase "TRIAL-CARE-ATYPICAL-EXCEPTION" "Die bisherige Pflegezeit ist unzureichend. Eine rechtlich anerkannte Ausnahmesituation ist für diesen Fall belegt."
      { normalMerits with trialCare := { ordinaryTrial with
        accruedDurationAdequate := .no, legallyJustifiedExceptionFromTrialCare := .yes } },
    meritsCase "OPPOSING-CHILDREN-OF-ADOPTER" "Überwiegende, nicht vom Vermögensinteresse abhängige Interessen der Kinder des Annehmenden stehen der Annahme entgegen."
      { normalMerits with childInterests := ⟨weightyInterest, noInterestGround, noInterestGround⟩ },
    meritsCase "OPPOSING-CHILDREN-OF-ADOPTEE" "Überwiegende Interessen der Kinder des Anzunehmenden stehen entgegen. Die Interessen der Kinder des Annehmenden werden getrennt beurteilt."
      { normalMerits with childInterests := ⟨noInterestGround, weightyInterest, noInterestGround⟩ },
    meritsCase "INTERESTS-THREATENED-BY-ADOPTERS-CHILDREN" "Interessen des Anzunehmenden sind durch Kinder des Annehmenden nach der Fallprognose gefährdet."
      { normalMerits with childInterests := ⟨noInterestGround, noInterestGround, weightyInterest⟩ },
    meritsCase "FINANCIAL-INTEREST-ALONE" "Die Kinder des Annehmenden erheben einen Vermögenseinwand ohne rechtlich begründete atypische Ausnahme."
      { normalMerits with childInterests := ⟨purelyFinancialInterest, noInterestGround, noInterestGround⟩ },
    meritsCase "FINANCIAL-INTEREST-AND-INDEPENDENT-RISK" "Der Vermögenseinwand trägt allein nicht. Eine davon unabhängige Gefährdung der Interessen des Anzunehmenden ist festgestellt."
      { normalMerits with childInterests := ⟨purelyFinancialInterest, noInterestGround, weightyInterest⟩ },
    demo "THIRTEEN-REPRESENTATIVE-CONSENT" "Das Kind ist 13 Jahre alt. Der gesetzlich befugte Vormund erklärt die Einwilligung notariell. Zugang beim Familiengericht ist t8."
      (meritsBranches normalMerits 20 ++ childConsentBranches normalMerits thirteen 20) 20,
    consentCase "FOURTEEN-PERSONAL-CONSENT" "Das Kind hat das 14. Lebensjahr vollendet und ist nicht geschäftsunfähig. Eigene notarielle Einwilligung ist eingegangen, wirksame Zustimmung des Vormunds ist belegt."
      fourteen,
    consentCase "FOURTEEN-MISSING-APPROVAL" "Die formgültige Einwilligung des Kindes ging ein. Der Vormund hat ausdrücklich nicht zugestimmt und gerichtliche Ersetzung liegt nicht vor."
      { fourteen with representative := { fourteen.representative with approvalOfPersonalConsent := noAct } },
    consentCase "FOURTEEN-APPROVAL-OPEN" "Die eigene Einwilligung ist belegt. Ob die notwendige Vertreterzustimmung wirksam erteilt wurde, ist offen."
      { fourteen with representative := { fourteen.representative with approvalOfPersonalConsent := {} } },
    consentCase "SIXTEEN-INCAPABLE-REPRESENTATIVE" "Das nach rechtlichem Befund geschäftsunfähige Kind ist 16. Der befugte Vormund erklärt die Einwilligung für das Kind."
      { thirteen with completedAgeAtDeclaration := some 16, childCapacityAtDeclaration := .incapable },
    consentCase "CHILD-CONSENT-BEFORE-RECEIPT" "Eigene Einwilligung wurde bei t6 erklärt. Der Zugang beim Familiengericht tritt erst t8 ein."
      fourteen 7,
    consentCase "CONDITIONAL-PERSONAL-CONSENT" "Der ältere Minderjährige hat seine notarielle Einwilligung unter einer ausdrücklichen Bedingung erklärt."
      { fourteen with personalDeclaration := { fourteen.personalDeclaration with declaration :=
        { fourteen.personalDeclaration.declaration with conditional := .yes } } },
    consentCase "REVOKED-AFTER-PRONOUNCEMENT" "Beschluss ist bei t12 ausgesprochen. Das Kind widerruft bei t16 formwirksam gegenüber dem Familiengericht. Die maßgebliche Zustellung erfolgt erst bei t20."
      revokedAfterPronouncement 16,
    consentCase "REVOKED-AT-EFFECTIVE-SERVICE" "Der erklärte Widerruf trifft bei t20 im Zeitpunkt der rechtlich wirksamen Zustellung ein. Ein zeitlicher Vorrang des Widerrufs ist ausgeschlossen."
      { revokedAfterPronouncement with revocation := { legallyRevoked with givenToFamilyCourt := actAt 20 } } 20,
    consentCase "REVOKED-WITHOUT-RECORDING" "Kind erklärt den Widerruf vor wirksamer Zustellung beim Familiengericht. Öffentliche Beurkundung ist ausdrücklich nicht erfolgt."
      { revokedAfterPronouncement with revocation := { legallyRevoked with recordedPublicly := .no } } 16,
    consentCase "EARLIER-REVOCATION-MISMATCHES-NEW-CONSENT" "Der Widerruf bei t16 wird fälschlich der erst bei t22 erklärten persönlichen Einwilligung zugeordnet. Die neue Erklärung und ihre Zustimmung sind wirksam nachgewiesen."
      latePersonalConsentDespiteEarlierRevocation 25,
    consentCase "TURNED-FOURTEEN-AND-REVOKED" "Bei der ursprünglichen Vertretungseinwilligung war das Kind 13. Beim formgerechten Widerruf ist es 14 und nicht geschäftsunfähig."
      { thirteen with revocation := legallyRevoked } 16,
    consentCase "COURT-REPLACEMENT-BEFORE-EFFECT" "Vormund verweigert ohne triftigen Grund. Ersetzungsentscheidung wird erst bei t18 wirksam."
      { fourteen with representative := courtReplacesApproval } 17,
    consentCase "COURT-REPLACEMENT-APPROVAL-EFFECTIVE" "Die gerichtliche Ersetzung der Zustimmung des Vormunds zur eigenen Einwilligung des Kindes ist bei t18 wirksam."
      { fourteen with representative := courtReplacesApproval } 18,
    consentCase "COURT-REPLACEMENT-UNDER-FOURTEEN" "Gericht ersetzt bei t18 die verweigerte Vertretungseinwilligung des Vormunds für das dreizehnjährige Kind."
      { thirteen with representative := courtReplacesConsent } 18,
    consentCase "GUARDIAN-HAS-SOUND-REASON" "Der gesetzliche Vormund hat einen triftigen Grund zur Weigerung."
      { fourteen with representative := { refusedByGuardian with soundReasonForRefusal := .yes } },
    consentCase "REFUSAL-BY-PARENT-NOT-GUARDIAN" "Die Weigerung stammt aus der gesetzlichen Elternvertretung. Der Ersetzungszweig für Vormund oder Pfleger wird nur für die konkret bezeichnete Erklärung geprüft."
      { fourteen with representative := { refusedByGuardian with role := .parents } },
    consentCase "PARENT-WAIVER-WITH-PERSONAL-CHILD-CONSENT" "Der weiterhin zur Vertretung berechtigte Elternteil hat bereits nach §§ 1747 und 1750 unwiderruflich eingewilligt. Das vierzehnjährige Kind hat seine eigene Einwilligung formwirksam erklärt."
      { fourteen with representative := remainingParent } 20 { normalMerits with family := stepchildCase },
    consentCase "PARENT-WAIVER-CANNOT-SUBSTITUTE-CHILD" "Dem elterlichen Erklärungsanteil ist durch die eigene Einwilligung des Elternteils genügt. Die erforderliche persönliche Einwilligung des vierzehnjährigen Kindes fehlt ausdrücklich."
      { fourteen with representative := remainingParent, personalDeclaration := noConsent } 20 { normalMerits with family := stepchildCase },
    consentCase "PARENT-WAIVER-UNDER-FOURTEEN" "Die gesetzlich zuständige Elternvertretung hat unwiderruflich als Elternteil in die Annahme des unter vierzehnjährigen Kindes eingewilligt. Die Reichweite der Ausnahme ist belegt."
      { thirteen with representative := remainingParent } 20 { normalMerits with family := stepchildCase },
    consentCase "ONLY-ONE-PARENT-SHARE-SATISFIED" "Für zwei gesetzlich erforderliche Elternanteile ist nur bei einem eine Ausnahme festgestellt. Die andere Zustimmung fehlt."
      { fourteen with representative := { remainingParent with parents :=
        [parentWithOwnConsent, { otherParentAccepted with approvedChildsOwnConsent := noAct }] } },
    consentCase "PARENT-REPLACEMENT-AS-SEPARATE-BASIS" "Die Einwilligung des betreffenden Elternteils ist nach § 1748 wirksam ersetzt. Geprüft wird nur der zugeordnete Erklärungsanteil."
      { fourteen with representative := { remainingParent with parents := [{ parentWithOwnConsent with
        irrevocableOwnAdoptionConsent := noAct, effectiveCourtReplacementOfOwnConsent := actAt 19,
        replacementOfOwnConsentStillInForce := .yes }] } } 20 { normalMerits with family := stepchildCase },
    consentCase "PARENTAL-OWN-CONSENT-HAS-LAPSED" "Der Elternteil hatte unwiderruflich eingewilligt. Der spätere Kraftverlust nach § 1750 Absatz 4 ist für den Bezugszeitpunkt rechtlich festgestellt."
      { fourteen with representative := { remainingParent with parents :=
        [{ parentWithOwnConsent with irrevocableOwnConsentStillInForce := .no }] } } 20 { normalMerits with family := stepchildCase },
    consentCase "APPLICATION-WITHDRAWN" "Eine formwirksame und nicht widerrufene Einwilligung ist belegt. Der Annahmeantrag wurde bei t16 zurückgenommen."
      { fourteen with applicationWithdrawnOrDenied := actAt 16 } 16 ] }

end GermanLegalLean.BGB.AdoptionEligibilityAndChildConsent
