import GermanLegalLean.Statutes.BGB.AdoptionDissolution

namespace GermanLegalLean.BGB.AdultAdoption

open KinshipAndParentage (Actor Capacity Declaration Event)
open AdoptionEligibilityAndChildConsent (RelatedAct)
open AdoptionConsentsAndProcedure (AdoptionApplication AdoptionProcedureFacts SpouseConsentFacts)
open AdoptionStatusAndName (AdoptionContext FamilyForm RecordedFamilyName)
open AdoptionDissolution (DefectGround OriginalDeclarationFacts ConfirmationFacts SpecialFraudFacts)

private def justifiedId := "bgb.1767.1.1.sittliche-rechtfertigung"
private def formedBondId := "bgb.1767.1.1.existing-parent-child-relationship"
private def correspondsId := "bgb.1767.2.1.corresponding-minor-adoption-rules"
private def birthNameObjectionId := "bgb.1767.3.1.1.objection-to-change-of-birth-name"
private def combinedBirthNameId := "bgb.1767.3.1.2.combined-adoptee-adopter-birth-name"
private def excludedNameOrderId := "bgb.1767.3.2.no-old-surname-order-under-1757-three"
private def adoptedSpouseConsentId := "bgb.1767.4.1.consent-of-adoptees-spouse"
private def marriedNameJoinId := "bgb.1767.4.2.married-name-only-with-spouse-joining"
private def publicCertificationId := "bgb.1767.5.1.public-certification-before-family-court"
private def twoApplicationsId := "bgb.1768.1.1.both-applications-and-court-pronouncement"
private def minorRulesExcludedId := "bgb.1768.1.2.excluded-minor-provisions"
private def representativeApplicationId := "bgb.1768.2.1.incapable-adoptee-needs-legal-representative"
private def childrenInterestsId := "bgb.1769.1.overriding-interests-of-either-partys-children"
private def weakRelativesId := "bgb.1770.1.1.no-extension-to-adopters-relatives"
private def weakAffinityId := "bgb.1770.1.2.no-affinity-to-designated-spouses-or-partners"
private def weakPriorRelationsId := "bgb.1770.2.1.prior-family-rights-and-duties-preserved"
private def weakSupportId := "bgb.1770.3.1.adopter-has-support-priority"
private def mutualDissolutionId := "bgb.1771.1.joint-petition-on-important-ground"
private def analogousDissolutionId := "bgb.1771.2.only-adapted-1760-otherwise"
private def applicationSubstitutionId := "bgb.1771.3.adoptee-application-in-place-of-child-consent"
private def strongOrderId := "bgb.1772.1.1.strong-effects-on-both-applications-at-the-order"
private def strongSiblingId := "bgb.1772.1.1.a.adoption-of-a-minor-sibling"
private def strongReceivedId := "bgb.1772.1.1.b.received-into-adopters-family-as-minor"
private def strongStepparentId := "bgb.1772.1.1.c.child-of-the-adopters-spouse"
private def strongMinorOnFilingId := "bgb.1772.1.1.d.minor-when-adoption-petition-filed"
private def parentsInterestsId := "bgb.1772.1.2.overriding-interests-of-adoptees-parents"
private def strongDissolutionId := "bgb.1772.2.1.only-analogous-1760-dissolution"
private def strongApplicationSubstitutionId := "bgb.1772.2.2.adoptee-application-in-place-of-child-consent"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]
private def absent (source label : String) (value : Evidence) : Guard := .deny (fact source label value)

private def ageAtLeast (years : Option Nat) (least : Nat) (source label : String) : Guard :=
  match years with
  | some age => .check s!"{label} ({age} ≥ {least})" (least ≤ age)
  | none => fact source label .unknown

private def ordered (a b : Event) (source label : String) (strict : Bool := false) : Guard :=
  match a.time, b.time with
  | some earlier, some later => .check label (if strict then earlier < later else earlier ≤ later)
  | _, _ => fact source label .unknown

private def consistentOrder (a b : Event) (source label : String) : Guard :=
  match a.time, b.time with
  | some earlier, some later =>
    if earlier ≤ later then .top else fact source (label ++ " · widersprüchliche Reihenfolge") .disputed
  | _, _ => fact source label .unknown

inductive MoralReview where
  | legallyAffirmed | legallyRejected | applyExistingBondExample | unknown | disputed
  deriving BEq, DecidableEq, Repr

inductive EffectSpecification where
  | ordinary | strong | unknown | disputed
  deriving BEq, DecidableEq, Repr

structure AdoptandApplication where
  adoptand : String := ""
  declaration : Declaration := {}
  notariallyRecorded : Evidence := .unknown
  filedAtCourt : RelatedAct := {}
  representativeHasLegalAuthorityForExactApplication : Evidence := .unknown
  deriving Repr

structure AdditionalApplication where
  applicant : String
  declaration : AdoptionApplication
  deriving Repr

structure AdultContext where
  adopter : String
  adoptand : String
  secondParent : Option String := none
  family : FamilyForm := .unknown
  partnerChildQualification : Evidence := .unknown
  completedAgeAtPronouncement : Option Nat := none
  reviewedPronouncementAt : Tick
  procedure : AdoptionProcedureFacts := {}
  adoptandsApplication : AdoptandApplication := {}
  secondAdoptersApplication : Option AdditionalApplication := none
  effectSpecification : EffectSpecification := .unknown
  deriving Repr

def partiesAndAdultScope (c : AdultContext) : Guard :=
  .all [.check "Annehmender und Anzunehmender sind als verschiedene Personen bezeichnet"
      (!c.adopter.isEmpty && !c.adoptand.isEmpty && c.adopter != c.adoptand),
    ageAtLeast c.completedAgeAtPronouncement 18 justifiedId "Der Anzunehmende war beim benannten Ausspruch volljährig"]

def asFamilyContext (c : AdultContext) : AdoptionContext :=
  { child := c.adoptand, adopter := c.adopter, secondParent := c.secondParent, form := c.family,
    subjectToMinorAdoptionRules := .no, partnerChildCaseQualifiesUnder1766a := c.partnerChildQualification,
    procedure := c.procedure }

def familyKind (c : AdultContext) (p : FamilyForm → Bool) (source label : String) : Guard :=
  AdoptionStatusAndName.familyForm (asFamilyContext c) p source label

def actualPronouncementMatches (c : AdultContext) (t : Tick) : Guard :=
  .all [partiesAndAdultScope c,
    c.procedure.courtPronouncement.by twoApplicationsId "Familiengericht hat genau die betrachtete Annahme eines Volljährigen ausgesprochen" t,
    match c.procedure.courtPronouncement.occurs.time with
    | some actualAt => .check "Tatsächlicher Ausspruch und rechtlich geprüfter Ausspruchszeitpunkt decken sich"
        (actualAt == c.reviewedPronouncementAt)
    | none => fact twoApplicationsId "Der tatsächliche Ausspruch ist dem rechtlich geprüften Zeitpunkt zugeordnet" .unknown]

def effectiveAdultAdoption (c : AdultContext) (t : Tick) : Guard :=
  .all [actualPronouncementMatches c t, AdoptionConsentsAndProcedure.adoptionEffectiveByService c.procedure t]

def declaredEffectScope (c : AdultContext) (effect : EffectSpecification) (source : String) : Guard :=
  fact source "Gerichtlicher Beschluss bestimmt den bezeichneten Wirkungsumfang"
    (match c.effectSpecification with
      | .unknown => .unknown | .disputed => .disputed | actual => if actual == effect then .yes else .no)

def ordinaryEffects (c : AdultContext) (t : Tick) : Guard :=
  .all [effectiveAdultAdoption c t, declaredEffectScope c .ordinary weakRelativesId]

structure MeritsFacts where
  context : AdultContext
  alreadyFormedBond : Evidence := .unknown
  justifiedOnLegalReview : MoralReview := .unknown
  overridingInterestsOfAdoptersChildren : Evidence := .unknown
  overridingInterestsOfAdopteesChildren : Evidence := .unknown
  otherApplicableCorrespondingConditionsVerified : Evidence := .unknown
  individualAdoptionByMarriedPerson : Evidence := .unknown
  adopterSpouse : Option String := none
  adopterSpouseConsentMatchesMarriage : Evidence := .unknown
  adopterSpouseConsent : SpouseConsentFacts := {}
  deriving Repr

def formedParentChildBond (f : MeritsFacts) : Guard :=
  .all [partiesAndAdultScope f.context,
    fact formedBondId "Eltern-Kind-Verhältnis zwischen genau diesen Personen ist bereits entstanden" f.alreadyFormedBond]

def morallyJustified (f : MeritsFacts) : Guard :=
  .all [partiesAndAdultScope f.context,
    match f.justifiedOnLegalReview with
    | .legallyAffirmed => fact justifiedId "Die sittliche Rechtfertigung wurde für genau diese Annahme rechtlich bejaht" .yes
    | .legallyRejected => fact justifiedId "Die sittliche Rechtfertigung wurde für genau diese Annahme rechtlich verneint" .no
    | .applyExistingBondExample =>
      if (formedParentChildBond f).established then formedParentChildBond f
      else fact justifiedId "Ohne das gesetzliche Regelbeispiel bedarf die sittliche Rechtfertigung einer eigenen Beurteilung" .unknown
    | .unknown => fact justifiedId "Rechtliche Einordnung der sittlichen Rechtfertigung bleibt offen" .unknown
    | .disputed => fact justifiedId "Die rechtliche Feststellung zum gesetzlich erforderlichen Merkmal ist widersprüchlich" .disputed]

def overridingInterestsBarPronouncement (f : MeritsFacts) : Guard :=
  .all [partiesAndAdultScope f.context,
    .any [fact childrenInterestsId "Überwiegende Interessen der Kinder des Annehmenden stehen der Annahme entgegen"
        f.overridingInterestsOfAdoptersChildren,
      fact childrenInterestsId "Überwiegende Interessen der Kinder des Anzunehmenden stehen entgegen"
        f.overridingInterestsOfAdopteesChildren]]

def relatedRulesApplyWithinTheirScope (c : AdultContext) : Guard :=
  partiesAndAdultScope c

def individuallyAdoptingSpouse (f : MeritsFacts) : Guard :=
  let declared := f.individualAdoptionByMarriedPerson
  let normalized := match f.context.family with
    | .adoptionOfSpousesChild => if declared == .no || declared == .disputed then .disputed else .yes
    | .adoptionBySpouses => if declared == .yes || declared == .disputed then .disputed else .no
    | _ => declared
  fact correspondsId "Ein Ehegatte nimmt für genau diese Annahme allein an" normalized

def adopterSpouseCondition (f : MeritsFacts) : Guard :=
  .any [.deny (individuallyAdoptingSpouse f),
    .all [individuallyAdoptingSpouse f,
      match f.adopterSpouse with
      | some spouse => .all [
          .check "Ehegatte des Annehmenden ist als verschiedene Person bezeichnet"
            (!spouse.isEmpty && spouse != f.context.adopter && spouse != f.context.adoptand),
          if f.context.family == .adoptionOfSpousesChild then
            .check "Ehegatte ist im bezeichneten Stiefkindfall genau der bereits bestehende Elternteil"
              (f.context.secondParent == some spouse)
          else .top]
      | none => fact correspondsId "Ehegatte des Annehmenden ist bezeichnet" .unknown,
      fact correspondsId "Ehegatteneinwilligung nach § 1749 bezieht sich genau auf diese Ehe und Annahme"
        f.adopterSpouseConsentMatchesMarriage,
      AdoptionConsentsAndProcedure.spouseConsentRequirementsMet f.adopterSpouseConsent f.context.reviewedPronouncementAt]]

def genuineAdoptandRequest (c : AdultContext) : Guard :=
  let f := c.adoptandsApplication
  let t := c.reviewedPronouncementAt
  let name := f.declaration
  let incapable := KinshipAndParentage.capacityIs representativeApplicationId
    "Anzunehmender ist bei Abgabe rechtlich geschäftsunfähig" name.capacity [.incapable]
  .all [if f.adoptand.isEmpty then fact twoApplicationsId "Person des Antrags für den Anzunehmenden ist identifiziert" .unknown
    else .check "Antrag gehört genau zur Position des Anzunehmenden" (c.adoptand == f.adoptand),
    name.made.byCutoff twoApplicationsId "Antragserklärung für den Anzunehmenden liegt vor" t,
    KinshipAndParentage.unconditional name twoApplicationsId,
    fact twoApplicationsId "Notarielle Beurkundung des Annahmeantrags des Anzunehmenden ist belegt" f.notariallyRecorded,
    f.filedAtCourt.by twoApplicationsId "Gerichtlich eingereichter Antrag ist derselben Annahme zugeordnet" t,
    consistentOrder name.made f.filedAtCourt.occurs twoApplicationsId "Einreichung folgt der Antragserklärung",
    .any [.all [.deny incapable, KinshipAndParentage.actorIs twoApplicationsId "Anzunehmender hat persönlich erklärt" name.actor .person],
      .all [incapable, KinshipAndParentage.actorIs representativeApplicationId "Zuständiger gesetzlicher Vertreter hat erklärt"
        name.actor .legalRepresentative,
        fact representativeApplicationId "Gesetzlicher Vertreter ist zur Stellung dieses konkreten Antrags befugt"
          f.representativeHasLegalAuthorityForExactApplication]]]

def representativeAdoptandApplication (c : AdultContext) : Guard :=
  .all [genuineAdoptandRequest c,
    KinshipAndParentage.actorIs representativeApplicationId "Antrag für den Anzunehmenden stammt vom gesetzlichen Vertreter"
      c.adoptandsApplication.declaration.actor .legalRepresentative]

def bothApplicationsEstablished (c : AdultContext) : Guard :=
  .all [partiesAndAdultScope c,
    AdoptionConsentsAndProcedure.adoptionApplicationProper c.procedure.application c.reviewedPronouncementAt,
    KinshipAndParentage.capacityIs twoApplicationsId "Annehmender war bei Abgabe seines eigenen Antrags nicht geschäftsunfähig"
      c.procedure.application.declaration.capacity [.capable, .limited],
    genuineAdoptandRequest c,
    match c.family with
    | .adoptionBySpouses => .all [
        match c.secondParent with
        | some second => .check "Gemeinschaftlich annehmender Ehegatte ist als andere Person bezeichnet"
            (!second.isEmpty && second != c.adopter && second != c.adoptand)
        | none => fact twoApplicationsId "Zweiter gemeinsam Annehmender ist festgestellt" .unknown,
        match c.secondAdoptersApplication with
        | some secondRequest => .all [
          .check "Der weitere Antrag stammt vom zweiten bezeichneten Annehmenden"
            (c.secondParent == some secondRequest.applicant),
          AdoptionConsentsAndProcedure.adoptionApplicationProper secondRequest.declaration c.reviewedPronouncementAt,
          KinshipAndParentage.capacityIs twoApplicationsId "Der zweite Annehmende war nicht geschäftsunfähig"
            secondRequest.declaration.declaration.capacity [.capable, .limited]]
        | none => fact twoApplicationsId "Zugeordneter eigener Antrag des zweiten Annehmenden ist erfasst" .unknown]
    | .unknown => fact twoApplicationsId "Einzel- oder Gemeinschaftsannahme ist bestimmt" .unknown
    | .disputed => fact twoApplicationsId "Einzel- oder Gemeinschaftsannahme ist widersprüchlich" .disputed
    | _ => .top]

structure CertifiedCourtDeclaration where
  byPerson : String := ""
  filed : RelatedAct := {}
  publiclyCertified : Evidence := .unknown
  legallyCompetentActorAndDeclaration : Evidence := .unknown
  deriving Repr

def declarationFormBeforePronouncement (c : AdultContext) (f : CertifiedCourtDeclaration)
    (source label : String) (t : Tick) : Guard :=
  .all [if f.byPerson.isEmpty then fact source "Erklärende Position ist bestimmt" .unknown else .top,
    f.filed.by source label (min t c.reviewedPronouncementAt),
    match f.filed.occurs.time with
    | some givenAt => .check "Öffentlich beglaubigte Erklärung wurde vor dem Ausspruch abgegeben"
        (givenAt < c.reviewedPronouncementAt)
    | none => fact publicCertificationId "Zeitpunkt der Erklärung vor dem Familiengericht ist festgestellt" .unknown,
    fact publicCertificationId "Genau diese Erklärung wurde öffentlich beglaubigt" f.publiclyCertified,
    fact source "Konkrete Erklärungsbefugnis und Inhalt sind rechtlich für diesen Vorgang geprüft"
      f.legallyCompetentActorAndDeclaration]

structure AdoptandsMarriage where
  marriedAtPronouncement : Evidence := .unknown
  spouse : String := ""
  spouseBelongsToThisMarriage : Evidence := .unknown
  spouseConsentToAdoption : CertifiedCourtDeclaration := {}
  spouseJoinsChangeOfMarriedName : CertifiedCourtDeclaration := {}
  deriving Repr

private def sameSpouse (c : AdultContext) (f : AdoptandsMarriage) (d : CertifiedCourtDeclaration)
    (source : String) : Guard :=
  .all [if f.spouse.isEmpty || d.byPerson.isEmpty then fact source "Ehegatte und erklärende Person sind identifiziert" .unknown
      else .check "Erklärung stammt von dem bezeichneten Ehegatten des Anzunehmenden"
        (f.spouse == d.byPerson && f.spouse != c.adoptand),
    fact source "Erklärende Person ist Ehegatte des Anzunehmenden in der konkret betroffenen Ehe"
      f.spouseBelongsToThisMarriage]

def adoptedSpouseConsent (c : AdultContext) (f : AdoptandsMarriage) (t : Tick) : Guard :=
  .all [fact adoptedSpouseConsentId "Anzunehmender ist im maßgeblichen Zeitpunkt verheiratet" f.marriedAtPronouncement,
    sameSpouse c f f.spouseConsentToAdoption adoptedSpouseConsentId,
    declarationFormBeforePronouncement c f.spouseConsentToAdoption adoptedSpouseConsentId
      "Der Ehegatte hat der bezeichneten Annahme gegenüber dem Familiengericht wirksam zugestimmt" t]

def acceptedSpousePosition (c : AdultContext) (f : AdoptandsMarriage) (t : Tick) : Guard :=
  .any [absent adoptedSpouseConsentId "Anzunehmender ist im maßgeblichen Zeitpunkt verheiratet" f.marriedAtPronouncement,
    adoptedSpouseConsent c f t]

def ownStatutoryRequirementsForPronouncement (f : MeritsFacts) (m : AdoptandsMarriage) (t : Tick) : Guard :=
  let c := f.context
  .all [.check "Gegenstand ist der bis zum Bezugszeitpunkt geprüfte Ausspruch" (c.reviewedPronouncementAt ≤ t),
    morallyJustified f, bothApplicationsEstablished c, .deny (overridingInterestsBarPronouncement f),
    adopterSpouseCondition f, acceptedSpousePosition c m t,
    fact correspondsId "Weitere hier anwendbare entsprechende Annahmevoraussetzungen wurden für den Fall rechtlich geprüft"
      f.otherApplicableCorrespondingConditionsVerified]

structure SiblingAdoptionFacts where
  sibling : String := ""
  adoptedBy : String := ""
  exactlyThisPersonsSibling : Evidence := .unknown
  minorForStatutorySiblingCriterion : Evidence := .unknown
  legalEarlierAdoption : RelatedAct := {}
  jointlyPronouncedSiblingAdoption : RelatedAct := {}
  deriving Repr

structure FamilyAdmissionFacts where
  admittedIntoSameAdoptersFamily : RelatedAct := {}
  legallyCompletedAgeAtAdmission : Option Nat := none
  deriving Repr

structure StrongFacts where
  context : AdultContext
  requestsByAdopter : RelatedAct := {}
  requestsByAdoptand : RelatedAct := {}
  requestsBySecondAdopter : RelatedAct := {}
  siblingAdoption : SiblingAdoptionFacts := {}
  familyAdmission : FamilyAdmissionFacts := {}
  statutorilyRelevantApplicationFiling : RelatedAct := {}
  legallyCompletedAgeAtApplicationFiling : Option Nat := none
  overridingInterestsOfAdopteesParents : Evidence := .unknown
  determinationWithinAdoptionOrder : RelatedAct := {}
  deriving Repr

def strongByMinorSibling (f : StrongFacts) : Guard :=
  let c := f.context
  let k := f.siblingAdoption
  .all [partiesAndAdultScope c,
    fact strongSiblingId "Die bezeichnete Person ist Bruder oder Schwester gerade des Anzunehmenden"
      k.exactlyThisPersonsSibling,
    (if k.sibling.isEmpty || k.adoptedBy.isEmpty then fact strongSiblingId "Geschwister und rechtlich einschlägiger Annehmender sind identifiziert" .unknown
      else .check "Das minderjährige Geschwister und sein Annehmender sind fallbezogen identifiziert"
        (k.sibling != c.adoptand && k.sibling != c.adopter && k.adoptedBy == c.adopter)),
    fact strongSiblingId "Minderjährigkeit des Geschwisters ist nach dem maßgeblichen gesetzlichen Zeitpunkt festgestellt"
      k.minorForStatutorySiblingCriterion,
    .any [.all [k.legalEarlierAdoption.by strongSiblingId "Dasselbe Geschwister wurde vom bezeichneten Annehmenden bereits wirksam angenommen" c.reviewedPronouncementAt,
        match k.legalEarlierAdoption.occurs.time with
        | some earlierAt => .check "Wirksamkeit der Geschwisterannahme geht dem Ausspruch voraus" (earlierAt < c.reviewedPronouncementAt)
        | none => fact strongSiblingId "Die frühere Annahme des Geschwisters ist datiert" .unknown],
      .all [k.jointlyPronouncedSiblingAdoption.by strongSiblingId
          "Annahme des Geschwisters wird mit der Erwachsenenannahme durch den bezeichneten Annehmenden gleichzeitig ausgesprochen"
          c.reviewedPronouncementAt,
        match k.jointlyPronouncedSiblingAdoption.occurs.time with
        | some siblingAt => .check "Die beiden gleichzeitig ergehenden Aussprüche liegen zur selben Zeit vor"
            (siblingAt == c.reviewedPronouncementAt)
        | none => fact strongSiblingId "Die Gleichzeitigkeit beider Annahmen ist festgestellt" .unknown]]]

private def beforeAdultPronouncement (c : AdultContext) (e : Event) (source : String) : Guard :=
  match e.time with
  | some eventAt =>
    if eventAt == c.reviewedPronouncementAt then
      fact source "Bei gleicher Zeitmarke ist die Reihenfolge zwischen dem Minderjährigenereignis und dem Ausspruch als Volljähriger offen" .unknown
    else .check "Das Minderjährigenereignis liegt zeitlich vor dem Ausspruch als Volljähriger" (eventAt < c.reviewedPronouncementAt)
  | none => fact source "Zeitlicher Bezug des Minderjährigenereignisses zum Ausspruch ist festgestellt" .unknown

def strongByAdmissionAsMinor (f : StrongFacts) : Guard :=
  .all [partiesAndAdultScope f.context,
    f.familyAdmission.admittedIntoSameAdoptersFamily.by strongReceivedId
      "Anzunehmender wurde bereits in die Familie gerade des Annehmenden aufgenommen" f.context.reviewedPronouncementAt,
    beforeAdultPronouncement f.context f.familyAdmission.admittedIntoSameAdoptersFamily.occurs strongReceivedId,
    .deny (ageAtLeast f.familyAdmission.legallyCompletedAgeAtAdmission 18 strongReceivedId
      "Anzunehmender hatte bei der familiären Aufnahme das achtzehnte Lebensjahr vollendet")]

def strongByStepchild (f : StrongFacts) : Guard :=
  .all [partiesAndAdultScope f.context,
    familyKind f.context (· == .adoptionOfSpousesChild) strongStepparentId "Anzunehmender ist das Kind gerade des Ehegatten des Annehmenden",
    AdoptionStatusAndName.stepchildAdoption (asFamilyContext f.context) strongStepparentId]

def strongByFilingAsMinor (f : StrongFacts) : Guard :=
  .all [partiesAndAdultScope f.context,
    f.statutorilyRelevantApplicationFiling.by strongMinorOnFilingId
      "Der für diese Annahme gesetzlich maßgebliche Antrag ist beim Familiengericht eingereicht" f.context.reviewedPronouncementAt,
    beforeAdultPronouncement f.context f.statutorilyRelevantApplicationFiling.occurs strongMinorOnFilingId,
    .deny (ageAtLeast f.legallyCompletedAgeAtApplicationFiling 18 strongMinorOnFilingId
      "Anzunehmender war bei der rechtlich maßgeblichen Einreichung bereits volljährig")]

def parentsInterestsBarStrongDetermination (f : StrongFacts) : Guard :=
  .all [partiesAndAdultScope f.context,
    fact parentsInterestsId "Überwiegende Interessen der Eltern des Anzunehmenden stehen gerade der starken Wirkung entgegen"
      f.overridingInterestsOfAdopteesParents]

def mayOrderStrongEffects (f : StrongFacts) : Guard :=
  let c := f.context
  .all [partiesAndAdultScope c,
    f.requestsByAdopter.by strongOrderId "Der Annehmende hat die Bestimmung starker Wirkungen für diese Annahme beantragt" c.reviewedPronouncementAt,
    f.requestsByAdoptand.by strongOrderId "Der dem Anzunehmenden rechtlich zugeordnete Antrag auf starke Wirkungen liegt vor"
      c.reviewedPronouncementAt,
    (match c.family with
      | .adoptionBySpouses => f.requestsBySecondAdopter.by strongOrderId "Der weitere Annehmende hat die starke Wirkung ebenfalls beantragt"
          c.reviewedPronouncementAt
      | .unknown => fact strongOrderId "Umfang der Annehmenden und ihrer Anträge ist bestimmt" .unknown
      | .disputed => fact strongOrderId "Angaben zum Umfang der Annehmenden sind widersprüchlich" .disputed
      | _ => .top),
    .any [strongByMinorSibling f, strongByAdmissionAsMinor f, strongByStepchild f, strongByFilingAsMinor f],
    .deny (parentsInterestsBarStrongDetermination f)]

def effectiveStrongEffects (f : StrongFacts) (t : Tick) : Guard :=
  let c := f.context
  .all [mayOrderStrongEffects f, effectiveAdultAdoption c t,
    declaredEffectScope c .strong strongOrderId,
    f.determinationWithinAdoptionOrder.by strongOrderId "Familiengericht hat starke Wirkungen in der konkreten Annahme bestimmt" t,
    match f.determinationWithinAdoptionOrder.occurs.time with
    | some determinedAt => .check "Die gerichtliche Bestimmung wurde mit dem Ausspruch getroffen"
        (determinedAt == c.reviewedPronouncementAt)
    | none => fact strongOrderId "Zeitpunkt der gerichtlichen Bestimmung ist festgestellt" .unknown]

def strongJointChildStatus (f : StrongFacts) (t : Tick) : Guard :=
  .all [effectiveStrongEffects f t,
    AdoptionStatusAndName.twoParentAdoption (asFamilyContext f.context) strongOrderId]

def strongSoleChildStatus (f : StrongFacts) (t : Tick) : Guard :=
  .all [effectiveStrongEffects f t, familyKind f.context (· == .otherSoleAdoption) strongOrderId
    "Die starken Wirkungen betreffen eine sonstige Einzelannahme nach § 1754 Absatz 2"]

structure RelationInquiry where
  context : AdultContext
  subject : String
  counterpart : String
  subjectIsAdoptandsDescendant : Evidence := .unknown
  counterpartIsAdoptersRelative : Evidence := .unknown
  counterpartIsAdoptersSpouseOrLifePartner : Evidence := .unknown
  counterpartIsAdoptandsSpouseOrLifePartner : Evidence := .unknown
  counterpartIsAdoptandsBiologicalRelative : Evidence := .unknown
  deriving Repr

private def distinctRelationInquiry (f : RelationInquiry) : Guard :=
  .check "Die beiden Personen der konkret geprüften Beziehung sind verschieden und bezeichnet"
    (!f.subject.isEmpty && !f.counterpart.isEmpty && f.subject != f.counterpart)

private def adoptandOrTheirDescendant (f : RelationInquiry) (source : String) : Guard :=
  .any [.check "Bezeichnete Person ist der Angenommene" (f.subject == f.context.adoptand),
    fact source "Bezeichnete Person ist ein Abkömmling gerade des Angenommenen" f.subjectIsAdoptandsDescendant]

def ordinaryEffectsDoNotExtendToAdoptersRelatives (f : RelationInquiry) (t : Tick) : Guard :=
  .all [ordinaryEffects f.context t, distinctRelationInquiry f, adoptandOrTheirDescendant f weakRelativesId,
    fact weakRelativesId "Andere Person ist Verwandter gerade des Annehmenden" f.counterpartIsAdoptersRelative]

def ordinaryEffectsDoNotEstablishFirstAffinity (f : RelationInquiry) (t : Tick) : Guard :=
  .all [ordinaryEffects f.context t, distinctRelationInquiry f,
    .check "Als Bezugsperson ist gerade der Angenommene erfasst" (f.subject == f.context.adoptand),
    fact weakAffinityId "Andere Person ist Ehegatte oder Lebenspartner des Annehmenden" f.counterpartIsAdoptersSpouseOrLifePartner]

def ordinaryEffectsDoNotEstablishSecondAffinity (f : RelationInquiry) (t : Tick) : Guard :=
  .all [ordinaryEffects f.context t, distinctRelationInquiry f,
    .check "Als Bezugsperson ist gerade der Annehmende erfasst" (f.subject == f.context.adopter),
    fact weakAffinityId "Andere Person ist Ehegatte oder Lebenspartner des Angenommenen" f.counterpartIsAdoptandsSpouseOrLifePartner]

def ordinaryAdopterSupportPriority (f : RelationInquiry) (t : Tick) : Guard :=
  .all [ordinaryEffects f.context t, distinctRelationInquiry f, adoptandOrTheirDescendant f weakSupportId,
    fact weakSupportId "Der konkret verglichene Unterhaltspflichtige ist leiblicher Verwandter des Angenommenen"
      f.counterpartIsAdoptandsBiologicalRelative]

structure PriorFamilyEffects where
  strong : StrongFacts
  previous : AdoptionStatusAndName.PriorKinshipFacts
  sameOriginalDecisionAndPriorRelationship : Evidence := .unknown
  otherStatuteDisplacesOrdinaryPreservation : Evidence := .unknown
  deriving Repr

private def matchedPriorKinship (f : PriorFamilyEffects) (source : String) : Guard :=
  let c := f.strong.context
  let other := f.previous.context
  .all [.check "Dokumentierter Verwandtschaftslink gehört zu Kind, Annehmenden und Beteiligten gerade dieser Erwachsenenannahme"
      (other.child == c.adoptand && other.adopter == c.adopter && other.secondParent == c.secondParent && other.form == c.family &&
       other.procedure.courtPronouncement.occurs.time == c.procedure.courtPronouncement.occurs.time &&
       other.procedure.serviceOfPronouncement.occurs.time == c.procedure.serviceOfPronouncement.occurs.time),
    fact source "Identität der Annahmeentscheidung und ihrer früheren Verwandtschaftsbeziehung ist überprüft"
      f.sameOriginalDecisionAndPriorRelationship,
    AdoptionStatusAndName.priorKinshipLink f.previous]

def ordinaryPreservesPriorRelations (f : PriorFamilyEffects) (t : Tick) : Guard :=
  .all [ordinaryEffects f.strong.context t, matchedPriorKinship f weakPriorRelationsId,
    absent weakPriorRelationsId "Ein anderes Gesetz ordnet für genau diese bestehenden Rechte und Pflichten eine Abweichung an"
      f.otherStatuteDisplacesOrdinaryPreservation]

def strongPriorRelationshipWithinExtinctionScope (f : PriorFamilyEffects) (t : Tick) : Guard :=
  let c := asFamilyContext f.strong.context
  .all [effectiveStrongEffects f.strong t, matchedPriorKinship f strongOrderId,
    .any [AdoptionStatusAndName.displacedParentLine f.previous strongOrderId,
      .deny (AdoptionStatusAndName.stepchildAdoption c strongOrderId)]]

def strongPriorRelationshipProtectedByCloseAdoption (f : PriorFamilyEffects) : Guard :=
  .all [AdoptionStatusAndName.closeKinOrAffinity f.previous,
    AdoptionStatusAndName.parentRelativeRole f.previous .otherRelative strongOrderId
      "Der bisherige Verwandte ist kein Elternteil des Angenommenen"]

def strongPriorRelationshipProtectedByDeath (f : PriorFamilyEffects) (t : Tick) : Guard :=
  let c := f.strong.context
  let previous := f.previous
  .all [strongPriorRelationshipWithinExtinctionScope f t,
    AdoptionStatusAndName.stepchildAdoption (asFamilyContext c) strongOrderId,
    AdoptionStatusAndName.displacedParentLine previous strongOrderId,
    AdoptionStatusAndName.parentRelativeRole previous .otherRelative strongOrderId
      "Der Verwandtschaftslink betrifft Verwandte des anderen Elternteils",
    fact strongOrderId "Der andere Elternteil hatte die elterliche Sorge für den Angenommenen"
      previous.displacedParentHadCustody,
    match c.procedure.serviceOfPronouncement.occurs.time with
    | some effectiveAt =>
      previous.displacedParentDied.by strongOrderId "Zugeordneter anderer Elternteil war bei wirksamer Annahme bereits verstorben" effectiveAt
    | none => fact strongOrderId "Rechtlicher Wirkungszeitpunkt der Annahme ist festgestellt" .unknown]

def strongPriorRelationshipExtinguished (f : PriorFamilyEffects) (t : Tick) : Guard :=
  .all [strongPriorRelationshipWithinExtinctionScope f t,
    .deny (strongPriorRelationshipProtectedByCloseAdoption f), .deny (strongPriorRelationshipProtectedByDeath f t)]

def strongPriorRelationshipPreservedByScopeOrException (f : PriorFamilyEffects) (t : Tick) : Guard :=
  .all [effectiveStrongEffects f.strong t, matchedPriorKinship f strongOrderId,
    .any [strongPriorRelationshipProtectedByCloseAdoption f,
      strongPriorRelationshipProtectedByDeath f t,
      .all [AdoptionStatusAndName.stepchildAdoption (asFamilyContext f.strong.context) strongOrderId,
        .deny (AdoptionStatusAndName.displacedParentLine f.previous strongOrderId)]]]

structure StrongClaimInquiry where
  family : PriorFamilyEffects
  claim : String
  holderIsExactlyAdoptedAdult : Evidence := .unknown
  derivesFromPriorLink : Evidence := .unknown
  kind : AdoptionStatusAndName.PriorClaimKind := .unknown
  arose : RelatedAct := {}
  deriving Repr

def existingClaimBeforeStrongEffects (f : StrongClaimInquiry) (t : Tick) : Guard :=
  .all [effectiveStrongEffects f.family.strong t, matchedPriorKinship f.family strongOrderId,
    .check "Konkret beanspruchte Rechtsfolge ist bezeichnet" !f.claim.isEmpty,
    fact strongOrderId "Volljähriger Angenommener ist Inhaber gerade dieses Anspruchs" f.holderIsExactlyAdoptedAdult,
    fact strongOrderId "Anspruch folgt aus dem bezeichneten früheren Verwandtschaftslink" f.derivesFromPriorLink,
    match f.family.strong.context.procedure.serviceOfPronouncement.occurs.time with
    | some adoptionAt => f.arose.by strongOrderId "Anspruch ist bis zum Wirksamwerden der Annahme entstanden" adoptionAt
    | none => fact strongOrderId "Wirksamwerden der Annahme ist datiert" .unknown]

def strongClaimClassifiedAsMaintenance (f : StrongClaimInquiry) : Guard :=
  AdoptionStatusAndName.claimIsMaintenance
    { kinship := f.family.previous, claim := f.claim, kind := f.kind }

def strongExistingClaimPreserved (f : StrongClaimInquiry) (t : Tick) : Guard :=
  .all [existingClaimBeforeStrongEffects f t, .deny (strongClaimClassifiedAsMaintenance f)]

def strongExistingMaintenanceLost (f : StrongClaimInquiry) (t : Tick) : Guard :=
  .all [existingClaimBeforeStrongEffects f t, strongClaimClassifiedAsMaintenance f,
    strongPriorRelationshipExtinguished f.family t]

inductive CombinedNameOrder where
  | priorNameFirst | adopterNameFirst
  deriving BEq, DecidableEq, Repr

structure DoubleNameChoice where
  priorNamePart : String
  adopterNamePart : String
  order : CombinedNameOrder
  withoutHyphen : Evidence := .unknown
  declaration : CertifiedCourtDeclaration := {}
  deriving Repr

structure CorrespondingNameChoice where
  newBirthName : String
  qualifyingDeclaration : CertifiedCourtDeclaration := {}
  legallyEstablishedUnderOtherApplicableRoute : Evidence := .unknown
  deriving Repr

structure AdultNames where
  context : AdultContext
  previousBirthName : Option RecordedFamilyName := none
  adoptersFamilyName : Option RecordedFamilyName := none
  defaultSurnameRouteUnder1757One : Evidence := .unknown
  namesAreLegallyRelevantToThisOrder : Evidence := .unknown
  adoptandsObjection : CertifiedCourtDeclaration := {}
  doubleName : Option DoubleNameChoice := none
  doubleNameDeclarationsCompletelyKnown : Evidence := .unknown
  otherChoice : Option CorrespondingNameChoice := none
  otherDeclarationsCompletelyKnown : Evidence := .unknown
  courtOldNameOrderAttempt : Evidence := .unknown
  marriage : AdoptandsMarriage := {}
  marriedNameOriginatesFromThisBirthName : Evidence := .unknown
  nameJoinedBySpouse : Option String := none
  deriving Repr

def properAdultBirthNameObjection (f : AdultNames) (t : Tick) : Guard :=
  .all [fact birthNameObjectionId "Geprüft ist der gesetzliche Ausgangszweig nach § 1757 Absatz 1" f.defaultSurnameRouteUnder1757One,
    (if f.adoptandsObjection.byPerson.isEmpty then fact birthNameObjectionId "Position der widersprechenden Person ist identifiziert" .unknown
      else .check "Widerspruch ist der Rechtsposition gerade des Angenommenen zugeordnet"
        (f.adoptandsObjection.byPerson == f.context.adoptand)),
    declarationFormBeforePronouncement f.context f.adoptandsObjection birthNameObjectionId
      "Der Angenommene hat der Namensänderung wirksam widersprochen" t]

private def namePartBelongsTo (name : Option RecordedFamilyName) (part : String) (source label : String) : Guard :=
  match name with
  | some recorded => .check label (!part.isEmpty && recorded.components.contains part)
  | none => fact source label .unknown

def adultDoubleDisplay (f : DoubleNameChoice) : Option String :=
  let first := if f.order == .priorNameFirst then f.priorNamePart else f.adopterNamePart
  let second := if f.order == .priorNameFirst then f.adopterNamePart else f.priorNamePart
  AdoptionStatusAndName.selectedBirthName (.chooseDouble .adopter first second f.withoutHyphen)

def adultDoubleNameValidlyChosen (f : AdultNames) (t : Tick) : Guard :=
  match f.doubleName with
  | some d => .all [
      fact combinedBirthNameId "Namen gehören zum Angenommenen und zum bezeichneten Annehmenden zum einschlägigen Zeitpunkt"
        f.namesAreLegallyRelevantToThisOrder,
      namePartBelongsTo f.previousBirthName d.priorNamePart combinedBirthNameId
        "Genau ein Name des bisherigen Familiennamens des Angenommenen wurde gewählt",
      namePartBelongsTo f.adoptersFamilyName d.adopterNamePart combinedBirthNameId
        "Genau ein Name aus dem Familiennamen des Annehmenden wurde gewählt",
      match adultDoubleDisplay d with
      | some value => .check "Schreibweise mit oder ohne Bindestrich nach Maßgabe der Erklärung ist bestimmt" !value.isEmpty
      | none => fact combinedBirthNameId "Entscheidung über eine etwaige Erklärung ohne Bindestrich ist belegt" .unknown,
      (if d.declaration.byPerson.isEmpty then fact combinedBirthNameId "Person in der Erklärung zur Doppelnamenswahl ist zugeordnet" .unknown
        else .check "Die Erklärung ist einer der vorgesehenen Parteien dieser Namenswahl zugeordnet"
          (d.declaration.byPerson == f.context.adoptand || d.declaration.byPerson == f.context.adopter ||
            (f.context.family == .adoptionBySpouses && f.context.secondParent == some d.declaration.byPerson))),
      declarationFormBeforePronouncement f.context d.declaration combinedBirthNameId
        "Doppelname wurde in der zutreffenden Personenrolle dem Familiengericht gegenüber bestimmt" t]
  | none => .deny (fact combinedBirthNameId "Alle vorhandenen Erklärungen zur Doppelnamenswahl sind vollständig erfasst"
      f.doubleNameDeclarationsCompletelyKnown)

def effectiveCorrespondingNameChoice (f : AdultNames) (t : Tick) : Guard :=
  match f.otherChoice with
  | some d => .all [.check "Rechtlich anderweitig bestimmter Geburtsname ist angegeben" !d.newBirthName.isEmpty,
      fact correspondsId "Der ausgewählte Weg nach § 1757 gilt für diese Annahme in entsprechend angepasster Weise"
        d.legallyEstablishedUnderOtherApplicableRoute,
      declarationFormBeforePronouncement f.context d.qualifyingDeclaration correspondsId
        "Die entsprechende Namensbestimmung wurde für genau diese Personen und Annahme erklärt" t]
  | none => .deny (fact correspondsId "Alle möglichen Erklärungen in den entsprechend anwendbaren Namenswegen sind vollständig erfasst"
      f.otherDeclarationsCompletelyKnown)

def incompatibleValidNameChoices (f : AdultNames) (t : Tick) : Guard :=
  .all [adultDoubleNameValidlyChosen f t, effectiveCorrespondingNameChoice f t,
    match f.doubleName.bind adultDoubleDisplay, f.otherChoice.map (·.newBirthName) with
    | some double, some other => .check "Beide der Annahme zugeordneten Namensbestimmungen geben verschiedene Geburtsnamen an"
        (double != other)
    | _, _ => fact combinedBirthNameId "Die beiden Angaben werden auf denselben Geburtsnamen bezogen" .unknown]

private def uniqueNameDetermination (f : AdultNames) (t : Tick) : Guard :=
  if (incompatibleValidNameChoices f t).established then
    fact combinedBirthNameId "Die Fallunterlagen weisen zwei verschiedene rechtlich bestätigte Namensbestimmungen aus" .disputed
  else .deny (incompatibleValidNameChoices f t)

def effectiveDefaultBirthName (f : AdultNames) (t : Tick) : Guard :=
  .all [effectiveAdultAdoption f.context t,
    fact birthNameObjectionId "Der Geburtsname wäre der Familienname des Annehmenden nach § 1757 Absatz 1"
      f.defaultSurnameRouteUnder1757One,
    fact birthNameObjectionId "Der Familienname des Annehmenden ist dem relevanten Zeitpunkt zugeordnet"
      f.namesAreLegallyRelevantToThisOrder,
    (match f.adoptersFamilyName with
      | some name => .check "Familienname des Annehmenden ist bezeichnet" !name.display.isEmpty
      | none => fact birthNameObjectionId "Familienname des Annehmenden liegt vor" .unknown),
    .deny (properAdultBirthNameObjection f t),
    .deny (adultDoubleNameValidlyChosen f t),
    .deny (effectiveCorrespondingNameChoice f t)]

def effectiveCombinedBirthName (f : AdultNames) (t : Tick) : Guard :=
  .all [effectiveAdultAdoption f.context t, adultDoubleNameValidlyChosen f t, uniqueNameDetermination f t]

def effectiveOtherBirthName (f : AdultNames) (t : Tick) : Guard :=
  .all [effectiveAdultAdoption f.context t, effectiveCorrespondingNameChoice f t, uniqueNameDetermination f t]

def birthNamePreservedByAdultObjection (f : AdultNames) (t : Tick) : Guard :=
  .all [effectiveAdultAdoption f.context t, properAdultBirthNameObjection f t,
    .deny (adultDoubleNameValidlyChosen f t), .deny (effectiveCorrespondingNameChoice f t)]

def courtCannotUseOldNameComponentOrder (f : AdultNames) : Guard :=
  .all [partiesAndAdultScope f.context,
    fact excludedNameOrderId "Der beabsichtigte Namensbeschluss beruht gerade auf § 1757 Absatz 3 Satz 1 Nummer 2"
      f.courtOldNameOrderAttempt]

private def newBirthNameFromActualDecision (f : AdultNames) (t : Tick) (name : String) : Guard :=
  .any [.all [effectiveDefaultBirthName f t,
      .check "Betroffener neuer Geburtsname entspricht dem Familiennamen des Annehmenden"
        ((f.adoptersFamilyName.map (·.display)) == some name)],
    .all [effectiveCombinedBirthName f t,
      .check "Betroffener neuer Geburtsname entspricht dem wirksam bestimmten Doppelnamen"
        ((f.doubleName.bind adultDoubleDisplay) == some name)],
    .all [effectiveOtherBirthName f t,
      .check "Betroffener neuer Geburtsname entspricht der anderweitig wirksamen Namensbestimmung"
        ((f.otherChoice.map (·.newBirthName)) == some name)]]

def namedMarriedNameChange (f : AdultNames) (t : Tick) : Guard :=
  .all [fact marriedNameJoinId "Ehe und anzupassender Ehename des Angenommenen sind rechtlich festgestellt"
      f.marriage.marriedAtPronouncement,
    fact marriedNameJoinId "Der geprüfte Ehename ist dem bisherigen Geburtsnamen des Angenommenen rechtlich zugeordnet"
      f.marriedNameOriginatesFromThisBirthName,
    sameSpouse f.context f.marriage f.marriage.spouseJoinsChangeOfMarriedName marriedNameJoinId,
    declarationFormBeforePronouncement f.context f.marriage.spouseJoinsChangeOfMarriedName marriedNameJoinId
      "Der Ehegatte hat sich der konkreten Änderung des Namens wirksam angeschlossen" t,
    match f.nameJoinedBySpouse, f.previousBirthName with
    | some newName, some oldName => .all [
      .check "Namensänderung betrifft einen anderen als den bisherigen Geburtsnamen" (newName != oldName.display),
      newBirthNameFromActualDecision f t newName]
    | _, _ => fact marriedNameJoinId "Bisheriger Geburtsname und genau die von der Anschließung erfasste neue Namensform sind bestimmt" .unknown]

def marriedNameUnchangedForLackOfJoining (f : AdultNames) (t : Tick) : Guard :=
  let defaultCandidate := f.adoptersFamilyName.map (·.display)
  let doubleCandidate := f.doubleName.bind adultDoubleDisplay
  let otherCandidate := f.otherChoice.map (·.newBirthName)
  .all [fact marriedNameJoinId "Ehe des Angenommenen besteht im maßgeblichen Zeitpunkt" f.marriage.marriedAtPronouncement,
    fact marriedNameJoinId "Betroffener Ehename ist dem bisherigen Geburtsnamen des Angenommenen rechtlich zugeordnet"
      f.marriedNameOriginatesFromThisBirthName,
    (match f.previousBirthName with
      | some old => .any (([defaultCandidate, doubleCandidate, otherCandidate].filterMap id).map
          (fun name => .all [.check "Der tatsächlich zu bestimmende Geburtsname ändert sich" (name != old.display),
            newBirthNameFromActualDecision f t name]))
      | none => fact marriedNameJoinId "Zum Vergleich ist der frühere Geburtsname festgestellt" .unknown),
    .deny (namedMarriedNameChange f t)]

inductive ApplicationParty where
  | adopter | otherJointAdopter | adoptand | other | unknown | disputed
  deriving BEq, DecidableEq, Repr

structure AdaptedDeclarationDefect where
  party : ApplicationParty := .unknown
  defect : DefectGround := .unknown
  original : OriginalDeclarationFacts
  deriving Repr

private def affectedApplicationIdentity (c : AdultContext) (f : AdaptedDeclarationDefect) (source : String) : Guard :=
  .all [fact source "Erklärungsbeitrag war ein für genau diese Erwachsenenannahme erforderlicher Antrag"
      f.original.necessaryDeclarationForThisAdoption,
    match f.party with
    | .adoptand => .check "Betroffener Antrag ist der Antrag des Anzunehmenden gerade dieser Annahme"
        (f.original.concernedPerson == c.adoptand)
    | .adopter => .check "Betroffener Antrag ist der Antrag gerade des Annehmenden"
        (f.original.concernedPerson == c.adopter)
    | .otherJointAdopter => .all [
        familyKind c (· == .adoptionBySpouses) source "Betroffener zweiter Annehmender hat gemeinsam angenommen",
        .check "Betroffene Person ist der zweite bezeichnete Annehmende"
          (c.secondParent == some f.original.concernedPerson)]
    | .other => .bottom
    | .unknown => fact source "Betroffener Annehmender oder Anzunehmender ist bestimmt" .unknown
    | .disputed => fact source "Betroffene Antragstellerrolle ist widersprüchlich eingegeben" .disputed]

def adaptedInvalidAdultAdoptionApplication (c : AdultContext) (f : AdaptedDeclarationDefect) : Guard :=
  let d := f.original
  .all [affectedApplicationIdentity c f applicationSubstitutionId,
    d.initialStatement.by analogousDissolutionId "Der konkret beanstandete Annahmeantrag lag beim Ausspruch vor" c.reviewedPronouncementAt,
    match f.defect with
    | .unconsciousness => fact analogousDissolutionId "Bei Antragstellung lag rechtlich festgestellte Bewusstlosigkeit vor" d.personWasUnconscious
    | .temporaryDisturbance => fact analogousDissolutionId "Bei Antragstellung lag der gesetzlich bezeichnete vorübergehende Zustand vor"
        d.qualifyingTemporaryDisturbance
    | .adopterIncapacity => .all [
        .check "Geschäftsunfähigkeit betrifft in diesem Zweig einen Annehmenden" (f.party == .adopter || f.party == .otherJointAdopter),
        KinshipAndParentage.capacityIs analogousDissolutionId "Der Annehmende war zum Zeitpunkt seines Antrags geschäftsunfähig"
          d.legalCapacityAtStatement [.incapable]]
    | .childPersonalIncapacityOrAge => .all [
        .check "Der unwirksame Eigenantrag ist der Antrag des Anzunehmenden" (f.party == .adoptand),
        fact analogousDissolutionId "Der Anzunehmende beantragte die Annahme selbst" d.personallyDeclared,
        KinshipAndParentage.capacityIs representativeApplicationId "Der selbst erklärende Anzunehmende war geschäftsunfähig"
          d.legalCapacityAtStatement [.incapable]]
    | .unawareOfAdoption => absent analogousDissolutionId "Antragsteller wusste, dass es um eine Annahme als Kind ging" d.knewTheSubjectWasAdoption
    | .unintendedDeclaration => .all [
        fact analogousDissolutionId "Antragsteller wusste, dass es um eine Annahme als Kind ging" d.knewTheSubjectWasAdoption,
        absent analogousDissolutionId "Antragsteller wollte den vorliegenden Annahmeantrag abgeben" d.intendedThatApplicationOrConsent]
    | .wrongAdopterOrChild => fact analogousDissolutionId "Irrtum über die Identität des jeweils anderen Annehmenden oder Anzunehmenden ist belegt"
        d.mistakenAboutIdentityOfOther
    | .fraud => .all [
        fact analogousDissolutionId "Arglistige Täuschung betrifft wesentliche Umstände des genau bezeichneten Antrags"
          d.fraudulentDeceptionAboutEssentialCircumstances,
        fact analogousDissolutionId "Täuschung hat den Antragsteller zur Abgabe des Antrags bestimmt" d.declarationCausedByFraud]
    | .unlawfulThreat => .all [
        fact analogousDissolutionId "Drohung ist in Bezug auf diesen Antrag rechtlich als widerrechtlich eingeordnet" d.threatLegallyUnlawful,
        fact analogousDissolutionId "Drohung bestimmte gerade diesen Antragsteller zur Abgabe" d.declarationCausedByThreat]
    | .missingDeclaration | .mistakenParentalDispensation | .prematureParentConsent => .bottom
    | .unknown => fact analogousDissolutionId "Rechtlich einschlägiger Fehler des Erwachsenenannahmeantrags bleibt offen" .unknown
    | .disputed => fact analogousDissolutionId "Angaben zum rechtlichen Fehler sind widersprüchlich" .disputed]

def adaptedGroundEstablished (c : AdultContext) (f : AdaptedDeclarationDefect) (t : Tick) : Guard :=
  .all [effectiveAdultAdoption c t,
    match f.defect with
    | .missingDeclaration => .all [affectedApplicationIdentity c f applicationSubstitutionId,
        fact applicationSubstitutionId "Der rechtlich gebotene Antrag dieser Person fehlte beim Ausspruch" f.original.declarationOmitted]
    | _ => adaptedInvalidAdultAdoptionApplication c f]

private def adaptedFraudExcluded (c : AdultContext) (f : AdaptedDeclarationDefect) (d : SpecialFraudFacts) : Guard :=
  AdoptionDissolution.excludedFraudGround ⟨asFamilyContext c, f.defect, f.original⟩ d

private def adultConfirmationConduct (c : ConfirmationFacts) : Guard :=
  fact analogousDissolutionId "Rechtlich zurechenbare nachholende Antragstellung oder sonstige Aufrechterhaltungsbekundung liegt vor"
    (match c.conduct with
      | .suppliesDeclaration | .expresslyOrOtherwisePreservesRelationship => .yes
      | .other => .no | .unknown => .unknown | .disputed => .disputed)

private def adaptedConfirmationMode (f : AdaptedDeclarationDefect) (c : ConfirmationFacts) : Guard :=
  .any [.all [KinshipAndParentage.actorIs analogousDissolutionId "Betroffener Antragsteller hat die spätere Erklärung selbst abgegeben"
      c.actor .person,
    KinshipAndParentage.capacityIs analogousDissolutionId "Betroffener Antragsteller war bei Abgabe nicht geschäftsunfähig"
      c.capacityAtConduct [.capable, .limited]],
    .all [.check "Gesetzlicher Vertreter erklärt im gesetzlich zugelassenen Fall für den Anzunehmenden" (f.party == .adoptand),
      KinshipAndParentage.capacityIs representativeApplicationId "Anzunehmender ist bei Abgabe geschäftsunfähig"
        c.capacityAtConduct [.incapable],
      KinshipAndParentage.actorIs representativeApplicationId "Der gesetzliche Vertreter gibt die spätere Erklärung ab"
        c.actor .legalRepresentative,
      fact representativeApplicationId "Vertretungsbefugnis umfasst gerade diese spätere Erklärung"
        c.statutoryRepresentativeAuthorized]]

def adaptedLaterConfirmationBarsGround (c : AdultContext) (f : AdaptedDeclarationDefect)
    (confirmation : ConfirmationFacts) (t : Tick) : Guard :=
  .all [adaptedInvalidAdultAdoptionApplication c f,
    AdoptionDissolution.appropriateConfirmationTrigger f.defect confirmation.qualifyingChange,
    confirmation.changeOccurred.by analogousDissolutionId "Gesetzlich maßgeblicher Wegfall oder Kenntniserwerb ist eingetreten" t,
    consistentOrder f.original.initialStatement.occurs confirmation.changeOccurred.occurs analogousDissolutionId
      "Rechtlich maßgebliches Ereignis folgt auf den beanstandeten Antrag",
    confirmation.conductOccurred.by analogousDissolutionId "Spätere rechtlich zugeordnete Bestätigung ist abgegeben" t,
    adultConfirmationConduct confirmation,
    ordered confirmation.changeOccurred.occurs confirmation.conductOccurred.occurs analogousDissolutionId
      "Spätere Bestätigung folgt dem rechtlich maßgeblichen Ereignis" true,
    adaptedConfirmationMode f confirmation]

structure AdultDissolutionFacts where
  context : AdultContext
  reviewedDecisionAt : Tick
  requestByAdopter : RelatedAct := {}
  requestByAdopted : RelatedAct := {}
  requestByOtherAdopter : RelatedAct := {}
  legallySufficientJointProcedure : Evidence := .unknown
  importantReason : Evidence := .unknown
  declarationDefect : AdaptedDeclarationDefect
  adaptedPetition : RelatedAct := {}
  adaptedPetitionerIsAffectedPerson : Evidence := .unknown
  legallyApplicableFormTimingAndOtherObstaclesChecked : Evidence := .unknown
  laterConfirmation : ConfirmationFacts := {}
  fraudExceptions : SpecialFraudFacts := {}
  courtDissolution : RelatedAct := {}
  finality : RelatedAct := {}
  deriving Repr

def mayDissolveOrdinaryAdultAdoptionByCommonPetition (f : AdultDissolutionFacts) (t : Tick) : Guard :=
  let c := f.context
  .all [ordinaryEffects c t, .check "Der geprüfte Termin der Aufhebung liegt bis zum Bewertungszeitpunkt" (f.reviewedDecisionAt ≤ t),
    f.requestByAdopter.by mutualDissolutionId "Der Annehmende hat die gerichtliche Aufhebung für diese Annahme beantragt" f.reviewedDecisionAt,
    f.requestByAdopted.by mutualDissolutionId "Der Angenommene hat die gerichtliche Aufhebung für diese Annahme beantragt" f.reviewedDecisionAt,
    (match c.family with
      | .adoptionBySpouses => f.requestByOtherAdopter.by mutualDissolutionId
          "Der weitere gemeinsame Annehmende hat den Antrag ebenfalls gestellt" f.reviewedDecisionAt
      | .unknown => fact mutualDissolutionId "Zuordnung aller annehmenden Personen und Anträge ist vollständig" .unknown
      | .disputed => fact mutualDissolutionId "Zuordnung der Annehmenden ist widersprüchlich" .disputed
      | _ => .top),
    fact mutualDissolutionId "Form, gerichtlicher Verfahrensbezug und Antragstellung sind rechtlich geprüft"
      f.legallySufficientJointProcedure,
    fact mutualDissolutionId "Wichtiger Grund für die gerichtliche Aufhebung ist rechtlich festgestellt" f.importantReason]

def mayDissolveUsingAdapted1760 (f : AdultDissolutionFacts) (t : Tick) : Guard :=
  .all [.check "Der geprüfte Entscheidungszeitpunkt liegt spätestens bei der Bewertung" (f.reviewedDecisionAt ≤ t),
    adaptedGroundEstablished f.context f.declarationDefect f.reviewedDecisionAt,
    f.adaptedPetition.by analogousDissolutionId "Der auf den bezeichneten fehlenden oder unwirksamen Erklärungsbeitrag bezogene Aufhebungsantrag liegt vor"
      f.reviewedDecisionAt,
    fact analogousDissolutionId "Aufhebungsantrag wird der Person des gerade betroffenen früheren Antrags zugeordnet"
      f.adaptedPetitionerIsAffectedPerson,
    .deny (adaptedFraudExcluded f.context f.declarationDefect f.fraudExceptions),
    .deny (adaptedLaterConfirmationBarsGround f.context f.declarationDefect f.laterConfirmation f.reviewedDecisionAt),
    fact analogousDissolutionId "Entsprechend anwendbare Antrags-, Frist- und weitere Aufhebungshindernisse sind rechtlich beurteilt"
      f.legallyApplicableFormTimingAndOtherObstaclesChecked]

def actualAdultDissolutionEffective (f : AdultDissolutionFacts) (t : Tick) : Guard :=
  .all [effectiveAdultAdoption f.context t,
    .any [mayDissolveOrdinaryAdultAdoptionByCommonPetition f t, mayDissolveUsingAdapted1760 f t],
    f.courtDissolution.by analogousDissolutionId "Gerichtlicher Aufhebungsbeschluss betrifft genau die wirksame Annahme" t,
    consistentOrder f.context.procedure.serviceOfPronouncement.occurs f.courtDissolution.occurs analogousDissolutionId
      "Gerichtliche Aufhebung folgt der wirksamen Annahme",
    match f.courtDissolution.occurs.time with
    | some orderedAt => .check "Der tatsächliche Beschluss ist dem geprüften Aufhebungsentscheidungszeitpunkt zugeordnet" (orderedAt == f.reviewedDecisionAt)
    | none => fact analogousDissolutionId "Tatsächlicher Aufhebungsbeschluss ist datiert" .unknown,
    f.finality.by analogousDissolutionId "Rechtskraft des gerichtlichen Aufhebungsbeschlusses ist festgestellt" t,
    consistentOrder f.courtDissolution.occurs f.finality.occurs analogousDissolutionId "Rechtskraft folgt dem Beschluss"]

private def branch (subject id : String) (sources : List String) (outcome : String) (guard : Guard)
    (eventAt : Option Tick := none) : Branch String := { id, sources, subject, outcome, guard, eventAt }

private def effectiveAt (c : AdultContext) : Option Tick := c.procedure.serviceOfPronouncement.occurs.time

def meritsBranches (f : MeritsFacts) (m : AdoptandsMarriage) (t : Tick) : List (Branch String) :=
  let person := f.context.adoptand
  [branch person "adult-adoption-morally-justified" [justifiedId]
      "Die beantragte Erwachsenenannahme ist im bezeichneten Fall sittlich gerechtfertigt."
      (morallyJustified f),
    branch person "already-formed-parent-child-bond" [formedBondId]
      "Ein Eltern-Kind-Verhältnis dieser Personen ist bereits entstanden und trägt das gesetzliche Regelbeispiel."
      (formedParentChildBond f),
    branch person "remaining-minor-adoption-rules-correspond" [correspondsId]
      "Vorschriften zur Minderjährigenannahme sind insoweit entsprechend anzuwenden, wie die Erwachsenenannahmeregeln keine Abweichung vorsehen."
      (relatedRulesApplyWithinTheirScope f.context),
    branch person "adopter-spouse-position-under-corresponding-1749" [correspondsId]
      "Bei einschlägiger Einzelannahme ist die Ehegattenposition des Annehmenden nach der entsprechend anwendbaren Regel geprüft."
      (.all [individuallyAdoptingSpouse f, adopterSpouseCondition f]),
    branch person "listed-minor-provisions-excluded" [minorRulesExcludedId]
      "Die in § 1768 Absatz 1 Satz 2 bezeichneten Minderjährigenvorschriften sind für diese Erwachsenenannahme ausgenommen."
      (partiesAndAdultScope f.context),
    branch person "overriding-interests-of-children-bar-pronouncement" [childrenInterestsId]
      "Überwiegende Interessen von Kindern des Annehmenden oder des Anzunehmenden sperren den Ausspruch."
      (overridingInterestsBarPronouncement f),
    branch person "both-adult-adoption-applications-established" [twoApplicationsId]
      "Der Annehmende und der Anzunehmende haben in der geprüften gesetzlich erforderlichen Form beantragt."
      (.all [.check "Ausspruchsprüfung liegt bis zum Bewertungszeitpunkt" (f.context.reviewedPronouncementAt ≤ t),
        bothApplicationsEstablished f.context]),
    branch person "legally-authorized-representative-applied-for-incapable-adoptand" [representativeApplicationId]
      "Der gesetzliche Vertreter des geschäftsunfähigen Anzunehmenden hat den ihm rechtlich zugeordneten Antrag gestellt."
      (.all [.check "Ausspruchsprüfung liegt bis zum Bewertungszeitpunkt" (f.context.reviewedPronouncementAt ≤ t),
        representativeAdoptandApplication f.context]) f.context.adoptandsApplication.filedAtCourt.occurs.time,
    branch m.spouse "adoptands-spouse-consent-required" [adoptedSpouseConsentId]
      "Zur Annahme des verheirateten Anzunehmenden ist die Einwilligung seines Ehegatten erforderlich."
      (.all [partiesAndAdultScope f.context,
        fact adoptedSpouseConsentId "Anzunehmender ist zum maßgeblichen Zeitpunkt verheiratet" m.marriedAtPronouncement]),
    branch m.spouse "adoptands-spouse-consented-in-time" [adoptedSpouseConsentId, publicCertificationId]
      "Der Ehegatte des Anzunehmenden hat in der vorgeschriebenen Form rechtzeitig eingewilligt."
      (adoptedSpouseConsent f.context m t) m.spouseConsentToAdoption.filed.occurs.time,
    branch person "statutory-requirements-for-adult-pronouncement" [twoApplicationsId, justifiedId, childrenInterestsId]
      "Die geprüften Voraussetzungen des Ausspruchs sind für diese Erwachsenenannahme belegt."
      (ownStatutoryRequirementsForPronouncement f m t),
    branch person "adult-adoption-effective-by-service" [twoApplicationsId]
      "Der gerichtlich ausgesprochene Beschluss über die Annahme des Volljährigen ist wirksam geworden."
      (effectiveAdultAdoption f.context t) (effectiveAt f.context)]

def nameBranches (f : AdultNames) (t : Tick) : List (Branch String) :=
  let person := f.context.adoptand
  let old := (f.previousBirthName.map (·.display)).getD "bisherige Namensform"
  let standard := (f.adoptersFamilyName.map (·.display)).getD "gesetzlich einschlägiger Familienname"
  let double := (f.doubleName.bind adultDoubleDisplay).getD "geprüfte Namensform"
  let other := (f.otherChoice.map (·.newBirthName)).getD "entsprechende Namensform"
  [branch person "valid-adult-objection-to-default-birth-name" [birthNameObjectionId, publicCertificationId]
      "Die öffentlich beglaubigte und rechtzeitige Widerspruchserklärung sperrt den gesetzlichen Namenswechsel nach § 1757 Absatz 1."
      (properAdultBirthNameObjection f t) f.adoptandsObjection.filed.occurs.time,
    branch person "default-adopters-surname-taken" [birthNameObjectionId]
      s!"Der Geburtsname lautet aufgrund des gesetzlichen Namenswechsels {standard}."
      (effectiveDefaultBirthName f t) (effectiveAt f.context),
    branch person "existing-birth-name-preserved-by-objection" [birthNameObjectionId]
      s!"Aufgrund des wirksamen Widerspruchs bleibt der bisherige Geburtsname {old} bestehen."
      (birthNamePreservedByAdultObjection f t) (effectiveAt f.context),
    branch person "combined-adult-birth-name-valid-declaration" [combinedBirthNameId, publicCertificationId]
      "Die Erklärung zur Wahl eines Doppelnamens verbindet zulässige Bestandteile beider Familiennamen."
      (adultDoubleNameValidlyChosen f t) (f.doubleName.bind fun d => d.declaration.filed.occurs.time),
    branch person "combined-adult-birth-name-effective" [combinedBirthNameId]
      s!"Mit wirksamer Annahme ist {double} der bestimmte Doppelgeburtsname."
      (effectiveCombinedBirthName f t) (effectiveAt f.context),
    branch person "other-corresponding-birth-name-effective" [correspondsId]
      s!"Die entsprechend anwendbare anderweitige Namensbestimmung führt zu {other}."
      (effectiveOtherBirthName f t) (effectiveAt f.context),
    branch person "incompatible-formally-valid-name-choices" [combinedBirthNameId, correspondsId]
      "Die Fallunterlagen enthalten zwei rechtlich bestätigte verschiedene Geburtsnamensbestimmungen zum selben Bezugspunkt."
      (incompatibleValidNameChoices f t),
    branch person "court-former-surname-order-not-available" [excludedNameOrderId]
      "Die gerichtliche Anordnung zur Voranstellung oder Anfügung des bisherigen Familiennamens nach § 1757 Absatz 3 Satz 1 Nummer 2 ist ausgeschlossen."
      (courtCannotUseOldNameComponentOrder f),
    branch person "married-name-follows-birth-name-with-spouses-joining" [marriedNameJoinId, publicCertificationId]
      "Die wirksame Geburtsnamensänderung erstreckt sich aufgrund der zugeordneten Anschlusserklärung auf den Ehenamen."
      (namedMarriedNameChange f t) (effectiveAt f.context),
    branch person "married-name-unchanged-for-lack-of-spouses-joining" [marriedNameJoinId]
      "Der Ehename folgt der Geburtsnamensänderung ohne wirksame Anschließung des Ehegatten nicht."
      (marriedNameUnchangedForLackOfJoining f t) (effectiveAt f.context)]

def strongBranches (f : StrongFacts) (t : Tick) : List (Branch String) :=
  let person := f.context.adoptand
  [branch person "qualifying-adoption-of-minor-sibling" [strongSiblingId]
      "Ein minderjähriges Geschwister wurde vom Annehmenden bereits oder wird gleichzeitig angenommen."
      (strongByMinorSibling f),
    branch person "qualifying-prior-admission-into-adopters-family" [strongReceivedId]
      "Der Anzunehmende wurde bereits als Minderjähriger in die Familie des Annehmenden aufgenommen."
      (strongByAdmissionAsMinor f) f.familyAdmission.admittedIntoSameAdoptersFamily.occurs.time,
    branch person "qualifying-adoption-of-spouses-child" [strongStepparentId]
      "Der Annehmende nimmt das Kind gerade seines Ehegatten an."
      (strongByStepchild f),
    branch person "qualifying-filing-during-minority" [strongMinorOnFilingId]
      "Bei der gesetzlich maßgeblichen Einreichung beim Familiengericht war der Anzunehmende noch nicht volljährig."
      (strongByFilingAsMinor f) f.statutorilyRelevantApplicationFiling.occurs.time,
    branch person "parents-overriding-interests-bar-strong-order" [parentsInterestsId]
      "Überwiegende Interessen der Eltern sperren gerade die Bestimmung starker Wirkungen."
      (parentsInterestsBarStrongDetermination f),
    branch person "court-may-order-strong-effects" [strongOrderId]
      "Das Familiengericht kann bei Ausspruch aufgrund der gesetzlich qualifizierten Anträge die starken Wirkungen bestimmen."
      (mayOrderStrongEffects f),
    branch person "strong-effects-operate-with-effective-adoption" [strongOrderId]
      "Mit dem wirksamen Beschluss greifen die zugeordneten Wirkungen nach §§ 1754 bis 1756."
      (effectiveStrongEffects f t) (effectiveAt f.context),
    branch person "joint-child-status-by-strong-order" [strongOrderId]
      "Die wirksam bestimmte starke Annahme vermittelt die Stellung eines gemeinschaftlichen Kindes nach § 1754 Absatz 1."
      (strongJointChildStatus f t) (effectiveAt f.context),
    branch person "sole-child-status-by-strong-order" [strongOrderId]
      "Die wirksam bestimmte starke Annahme vermittelt die Stellung eines Kindes des Annehmenden nach § 1754 Absatz 2."
      (strongSoleChildStatus f t) (effectiveAt f.context)]

def ordinaryRelationBranches (f : RelationInquiry) (t : Tick) : List (Branch String) :=
  let subject := f.subject ++ " zu " ++ f.counterpart
  [branch subject "ordinary-adult-adoption-does-not-extend-to-adopters-relatives" [weakRelativesId]
      "Die gewöhnlichen Annahmewirkungen erstrecken sich in dieser Beziehung nicht auf Verwandte des Annehmenden."
      (ordinaryEffectsDoNotExtendToAdoptersRelatives f t) (effectiveAt f.context),
    branch subject "no-affinity-from-adopters-marriage-or-life-partnership" [weakAffinityId]
      "Der Ehegatte oder Lebenspartner des Annehmenden wird in dieser Beziehung nicht mit dem Angenommenen verschwägert."
      (ordinaryEffectsDoNotEstablishFirstAffinity f t) (effectiveAt f.context),
    branch subject "no-affinity-from-adoptands-marriage-or-life-partnership" [weakAffinityId]
      "Der Ehegatte oder Lebenspartner des Angenommenen wird in dieser Beziehung nicht mit dem Annehmenden verschwägert."
      (ordinaryEffectsDoNotEstablishSecondAffinity f t) (effectiveAt f.context),
    branch subject "ordinary-adopter-has-support-priority" [weakSupportId]
      "Die Unterhaltspflicht des Annehmenden gegenüber dem Angenommenen oder dessen Abkömmling geht im Rang der Pflicht des konkret verglichenen leiblichen Verwandten vor."
      (ordinaryAdopterSupportPriority f t) (effectiveAt f.context)]

def priorFamilyEffectBranches (f : PriorFamilyEffects) (t : Tick) : List (Branch String) :=
  let subject := f.previous.previousSubject ++ " zu " ++ f.previous.oldRelative
  [branch subject "ordinary-preserves-prior-kinship-rights-and-duties" [weakPriorRelationsId]
      "Rechte und Pflichten aus dieser bisherigen Verwandtschaft des Angenommenen oder seiner Abkömmlinge bleiben bei gewöhnlicher Annahme unberührt."
      (ordinaryPreservesPriorRelations f t) (effectiveAt f.strong.context),
    branch subject "strong-adoption-extinguishes-specific-prior-link" [strongOrderId]
      "Die starke Annahme lässt den bestimmten bisherigen Verwandtschaftslink und die daraus folgenden Rechte und Pflichten erlöschen. Bereits entstandene Ansprüche werden gesondert geprüft."
      (strongPriorRelationshipExtinguished f t) (effectiveAt f.strong.context),
    branch subject "relationship-preserved-under-strong-adoption-exceptions" [strongOrderId]
      "Der konkret bezeichnete Verwandtschaftslink bleibt auch bei starker Annahme wegen ihres gesetzlichen Umfangs oder einer Ausnahme erhalten."
      (strongPriorRelationshipPreservedByScopeOrException f t) (effectiveAt f.strong.context)]

def strongClaimBranches (f : StrongClaimInquiry) (t : Tick) : List (Branch String) :=
  [branch f.claim "accrued-claim-preserved-in-strong-adoption" [strongOrderId]
      "Der bis zur starken Annahme bereits entstandene Anspruch bleibt im entsprechenden Anwendungsbereich des § 1755 Absatz 1 Satz 2 bestehen."
      (strongExistingClaimPreserved f t) (effectiveAt f.family.strong.context),
    branch f.claim "maintenance-excluded-from-accrued-claim-protection-in-strong-adoption" [strongOrderId]
      "Der bezeichnete Unterhaltsanspruch ist vom Schutz der vorher entstandenen Ansprüche ausgenommen."
      (.all [existingClaimBeforeStrongEffects f t, strongClaimClassifiedAsMaintenance f]) (effectiveAt f.family.strong.context),
    branch f.claim "maintenance-lost-with-specific-link-in-strong-adoption" [strongOrderId]
      "Der bisherige Unterhaltsanspruch entfällt im geprüften Modell bei erlöschendem Verwandtschaftslink."
      (strongExistingMaintenanceLost f t) (effectiveAt f.family.strong.context)]

def dissolutionBranches (f : AdultDissolutionFacts) (t : Tick) : List (Branch String) :=
  let c := f.context
  [branch c.adoptand "common-petition-on-important-ground" [mutualDissolutionId]
      "Die gewöhnliche Erwachsenenannahme kann auf gemeinsamen Antrag aus wichtigem Grund aufgehoben werden."
      (mayDissolveOrdinaryAdultAdoptionByCommonPetition f t),
    branch c.adoptand "adapted-1760-petition-supports-dissolution" [analogousDissolutionId]
      "Die gesetzlichen Voraussetzungen im entsprechend angepassten § 1760-Weg sind für den bezeichneten Aufhebungsantrag geprüft."
      (mayDissolveUsingAdapted1760 f t),
    branch c.adoptand "adoptands-application-supplies-substituted-reference" [applicationSubstitutionId]
      "Die Prüfung des fehlenden oder unwirksamen Erklärungsbeitrags richtet sich für den Angenommenen nach seinem eigenen zugeordneten Antrag."
      (.all [.check "Geprüft ist der Antrag des Anzunehmenden" (f.declarationDefect.party == .adoptand),
        adaptedGroundEstablished c f.declarationDefect t]),
    branch c.adoptand "strong-adoption-only-adapted-1760" [strongDissolutionId]
      "Bei der gerichtlich bestimmten starken Erwachsenenannahme steht nur der entsprechend anwendbare Aufhebungsweg nach § 1760 Absatz 1 bis 5 zur Verfügung."
      (.all [effectiveAdultAdoption c t, declaredEffectScope c .strong strongDissolutionId]),
    branch c.adoptand "strong-application-substituted-for-minor-consent" [strongApplicationSubstitutionId]
      "Auch bei starker Erwachsenenannahme ist der konkret betroffene Antrag des Anzunehmenden der Gegenstand der Prüfung nach § 1760."
      (.all [declaredEffectScope c .strong strongDissolutionId, .check "Geprüft ist der Antrag des Anzunehmenden"
        (f.declarationDefect.party == .adoptand), adaptedGroundEstablished c f.declarationDefect t]),
    branch c.adoptand "adult-adoption-dissolution-effective" [mutualDissolutionId, analogousDissolutionId, strongDissolutionId]
      "Der auf einem im Fall geprüften gesetzlichen Weg ergangene Aufhebungsbeschluss ist rechtskräftig und wirkt."
      (actualAdultDissolutionEffective f t) f.finality.occurs.time]

private def verifiedAct (t : Tick) : RelatedAct := ⟨Event.known t, .yes⟩
private def absentAct : RelatedAct := ⟨{ occurred := .no }, .no⟩
private def personalStatement (t : Tick) : Declaration :=
  { made := Event.known t, actor := .person, capacity := .capable, conditional := .no, fixedTerm := .no }

private def requestAdopter : AdoptionApplication := {
  declaration := personalStatement 5, notariallyRecorded := .yes, declarationMatchesProposedAdoption := .yes,
  pendingApplicationAtFamilyCourt := verifiedAct 8, filedByAdopterPersonally := verifiedAct 8 }

private def requestAdoptand : AdoptandApplication := {
  adoptand := "V", declaration := personalStatement 7, notariallyRecorded := .yes,
  filedAtCourt := verifiedAct 9, representativeHasLegalAuthorityForExactApplication := .no }

private def ordinary : AdultContext := {
  adopter := "A", adoptand := "V", family := .otherSoleAdoption, completedAgeAtPronouncement := some 29,
  reviewedPronouncementAt := 20, effectSpecification := .ordinary, adoptandsApplication := requestAdoptand,
  procedure := {
    application := requestAdopter, courtPronouncement := verifiedAct 20, serviceOfPronouncement := verifiedAct 24,
    adopterDied := absentAct, serviceRecipient := .adopter } }

private def ordinaryMarriedAdoptand : AdoptandsMarriage := {
  marriedAtPronouncement := .yes, spouse := "E", spouseBelongsToThisMarriage := .yes,
  spouseConsentToAdoption := ⟨"E", verifiedAct 15, .yes, .yes⟩,
  spouseJoinsChangeOfMarriedName := ⟨"E", absentAct, .no, .no⟩ }

private def unmarriedAdoptand : AdoptandsMarriage := { marriedAtPronouncement := .no }

private def merits : MeritsFacts := {
  context := ordinary, alreadyFormedBond := .yes, justifiedOnLegalReview := .applyExistingBondExample,
  overridingInterestsOfAdoptersChildren := .no, overridingInterestsOfAdopteesChildren := .no,
  otherApplicableCorrespondingConditionsVerified := .yes, individualAdoptionByMarriedPerson := .no }

private def representedAdoptand : AdultContext := {
  ordinary with adoptandsApplication := {
    requestAdoptand with
    declaration := { requestAdoptand.declaration with actor := .legalRepresentative, capacity := .incapable },
    representativeHasLegalAuthorityForExactApplication := .yes } }

private def familyFull : FamilyAdmissionFacts := ⟨verifiedAct 1, some 17⟩

private def strongAdmission : StrongFacts := {
  context := { ordinary with effectSpecification := .strong },
  requestsByAdopter := verifiedAct 11, requestsByAdoptand := verifiedAct 12,
  siblingAdoption := { legalEarlierAdoption := absentAct, jointlyPronouncedSiblingAdoption := absentAct },
  familyAdmission := familyFull,
  statutorilyRelevantApplicationFiling := absentAct, legallyCompletedAgeAtApplicationFiling := some 29,
  overridingInterestsOfAdopteesParents := .no, determinationWithinAdoptionOrder := verifiedAct 20 }

private def earlierSibling : StrongFacts := {
  strongAdmission with
  familyAdmission := ⟨absentAct, some 19⟩,
  siblingAdoption := {
    sibling := "G", adoptedBy := "A", exactlyThisPersonsSibling := .yes, minorForStatutorySiblingCriterion := .yes,
    legalEarlierAdoption := verifiedAct 14, jointlyPronouncedSiblingAdoption := absentAct } }

private def simultaneousSibling : StrongFacts := {
  earlierSibling with siblingAdoption := {
    earlierSibling.siblingAdoption with legalEarlierAdoption := absentAct, jointlyPronouncedSiblingAdoption := verifiedAct 20 } }

private def spouseChild : StrongFacts := {
  strongAdmission with
  familyAdmission := ⟨absentAct, some 19⟩,
  context := { strongAdmission.context with family := .adoptionOfSpousesChild, secondParent := some "P" } }

private def stepchildMerits : MeritsFacts := {
  merits with
  context := { spouseChild.context with effectSpecification := .ordinary },
  individualAdoptionByMarriedPerson := .yes, adopterSpouse := some "P", adopterSpouseConsentMatchesMarriage := .yes,
  adopterSpouseConsent := {
    legallySingleAdopterInMarriage := .yes, thisIsTheOtherSpouse := .yes, permanentlyUnableToDeclare := .yes } }

private def filedAsMinor : StrongFacts := {
  strongAdmission with
  context := { strongAdmission.context with completedAgeAtPronouncement := some 18 },
  familyAdmission := ⟨absentAct, some 19⟩,
  statutorilyRelevantApplicationFiling := verifiedAct 9, legallyCompletedAgeAtApplicationFiling := some 17 }

private def relative : RelationInquiry := {
  context := ordinary, subject := "V", counterpart := "R", subjectIsAdoptandsDescendant := .no,
  counterpartIsAdoptersRelative := .yes, counterpartIsAdoptersSpouseOrLifePartner := .no,
  counterpartIsAdoptandsSpouseOrLifePartner := .no, counterpartIsAdoptandsBiologicalRelative := .no }

private def firstAffinity : RelationInquiry :=
  { relative with counterpart := "X", counterpartIsAdoptersSpouseOrLifePartner := .yes }

private def secondAffinity : RelationInquiry :=
  { relative with subject := "A", counterpart := "Y", counterpartIsAdoptandsSpouseOrLifePartner := .yes }

private def maintenance : RelationInquiry :=
  { relative with subject := "N", subjectIsAdoptandsDescendant := .yes, counterpartIsAdoptandsBiologicalRelative := .yes }

private def priorKinshipFor (f : StrongFacts) : PriorFamilyEffects := {
  strong := f, sameOriginalDecisionAndPriorRelationship := .yes, otherStatuteDisplacesOrdinaryPreservation := .no,
  previous := {
     context := asFamilyContext f.context, previousSubject := "V", oldRelative := "R", subjectRole := .adoptee,
     relationship := .otherRelative, legallyEstablishedPriorLink := .yes, priorLine := .anotherLegalLink,
     proximityOfProspectiveAdopters := .noKinshipOrAffinity, proximityVerifiedForActualAdoptersAndChild := .yes,
     displacedParentHadCustody := .no, displacedParentDied := absentAct } }

private def strongOldLink : PriorFamilyEffects := priorKinshipFor strongAdmission
private def oldLink : PriorFamilyEffects := priorKinshipFor { strongAdmission with context := ordinary }
private def stepOldLink : PriorFamilyEffects := priorKinshipFor spouseChild

private def priorPension : StrongClaimInquiry := {
  family := strongOldLink, claim := "Rentenanspruch V1", holderIsExactlyAdoptedAdult := .yes,
  derivesFromPriorLink := .yes, kind := .pension, arose := verifiedAct 17 }

private def adultNames : AdultNames := {
  context := ordinary, previousBirthName := some ⟨"Farn-West", ["Farn", "West"]⟩,
  adoptersFamilyName := some ⟨"Nord-Ost", ["Nord", "Ost"]⟩, defaultSurnameRouteUnder1757One := .yes,
  namesAreLegallyRelevantToThisOrder := .yes,
  adoptandsObjection := ⟨"V", absentAct, .no, .no⟩,
  doubleNameDeclarationsCompletelyKnown := .yes, otherDeclarationsCompletelyKnown := .yes, courtOldNameOrderAttempt := .no,
  marriage := ordinaryMarriedAdoptand, marriedNameOriginatesFromThisBirthName := .yes }

private def objected : AdultNames :=
  { adultNames with adoptandsObjection := ⟨"V", verifiedAct 13, .yes, .yes⟩ }

private def doubleName : DoubleNameChoice :=
  ⟨"West", "Nord", .priorNameFirst, .no, ⟨"V", verifiedAct 14, .yes, .yes⟩⟩

private def combined : AdultNames := { adultNames with doubleName := some doubleName }
private def joinedName : AdultNames := {
  combined with
  marriage := { ordinaryMarriedAdoptand with spouseJoinsChangeOfMarriedName := ⟨"E", verifiedAct 17, .yes, .yes⟩ },
  nameJoinedBySpouse := some "West-Nord" }

private def contradictoryNames : AdultNames := {
  combined with otherChoice := some ⟨"Linde", ⟨"V", verifiedAct 16, .yes, .yes⟩, .yes⟩ }

private def absentAdultRequest : AdaptedDeclarationDefect := {
  party := .adoptand, defect := .missingDeclaration,
  original := { concernedPerson := "V", necessaryDeclarationForThisAdoption := .yes, declarationOmitted := .yes } }

private def fraudDefect : AdaptedDeclarationDefect := {
  party := .adoptand, defect := .fraud,
  original := {
    concernedPerson := "V", necessaryDeclarationForThisAdoption := .yes, initialStatement := verifiedAct 7,
    fraudulentDeceptionAboutEssentialCircumstances := .yes, declarationCausedByFraud := .yes } }

private def noFraudException : SpecialFraudFacts := {
  concernedAdopterOrChildFinancialCircumstances := .no,
  deceiverEligibleToApply := .yes, deceiverEligibleToConsent := .no, deceiverAuthorizedToMediate := .no,
  eligiblePersonKnewOfFraud := .no }

private def mutualDissolution : AdultDissolutionFacts := {
  context := ordinary, reviewedDecisionAt := 40,
  requestByAdopter := verifiedAct 31, requestByAdopted := verifiedAct 32, legallySufficientJointProcedure := .yes,
  importantReason := .yes, declarationDefect := absentAdultRequest, adaptedPetition := absentAct,
  adaptedPetitionerIsAffectedPerson := .no, legallyApplicableFormTimingAndOtherObstaclesChecked := .no,
  laterConfirmation := { changeOccurred := absentAct, conductOccurred := absentAct },
  fraudExceptions := noFraudException, courtDissolution := verifiedAct 40, finality := verifiedAct 44 }

private def adaptedDissolution : AdultDissolutionFacts := {
  mutualDissolution with
  requestByAdopter := absentAct, requestByAdopted := absentAct, importantReason := .no,
  context := { ordinary with adoptandsApplication := {
    requestAdoptand with declaration := { made := { occurred := .no } }, filedAtCourt := absentAct } },
  adaptedPetition := verifiedAct 32, adaptedPetitionerIsAffectedPerson := .yes,
  legallyApplicableFormTimingAndOtherObstaclesChecked := .yes }

private def dissolutionForFraud : AdultDissolutionFacts :=
  { adaptedDissolution with context := ordinary, declarationDefect := fraudDefect }

private def yes (g : Guard) : Prop := g.established true = true
private def no (g : Guard) : Prop := g.established false = true
private def unresolved (g : Guard) : Prop := g.established true = false ∧ g.established false = false
private instance (g : Guard) : Decidable (yes g) := inferInstanceAs (Decidable (g.established true = true))
private instance (g : Guard) : Decidable (no g) := inferInstanceAs (Decidable (g.established false = true))
private instance (g : Guard) : Decidable (unresolved g) :=
  inferInstanceAs (Decidable (g.established true = false ∧ g.established false = false))

theorem existingBondOrIndependentJustificationAndChildInterests :
    yes (formedParentChildBond merits) ∧
    yes (morallyJustified merits) ∧
    unresolved (morallyJustified { merits with alreadyFormedBond := .no }) ∧
    yes (morallyJustified { merits with alreadyFormedBond := .no, justifiedOnLegalReview := .legallyAffirmed }) ∧
    yes (ownStatutoryRequirementsForPronouncement merits unmarriedAdoptand 20) ∧
    no (ownStatutoryRequirementsForPronouncement { merits with overridingInterestsOfAdoptersChildren := .yes } unmarriedAdoptand 20) ∧
    no (ownStatutoryRequirementsForPronouncement { merits with overridingInterestsOfAdopteesChildren := .yes } unmarriedAdoptand 20) ∧
    unresolved (ownStatutoryRequirementsForPronouncement { merits with overridingInterestsOfAdopteesChildren := .unknown } unmarriedAdoptand 20) := by decide

theorem twoApplicationsAndLimitedRepresentationAreRequired :
    yes (bothApplicationsEstablished ordinary) ∧
    no (bothApplicationsEstablished { ordinary with adoptandsApplication := { requestAdoptand with filedAtCourt := absentAct } }) ∧
    unresolved (bothApplicationsEstablished { ordinary with adoptandsApplication := {} }) ∧
    no (bothApplicationsEstablished { ordinary with adoptandsApplication := { requestAdoptand with adoptand := "F" } }) ∧
    yes (representativeAdoptandApplication representedAdoptand) ∧
    no (genuineAdoptandRequest { representedAdoptand with adoptandsApplication := {
      representedAdoptand.adoptandsApplication with declaration := {
        representedAdoptand.adoptandsApplication.declaration with actor := .person } } }) ∧
    no (genuineAdoptandRequest { representedAdoptand with adoptandsApplication := {
      representedAdoptand.adoptandsApplication with declaration := {
        representedAdoptand.adoptandsApplication.declaration with capacity := .capable } } }) ∧
    yes (adopterSpouseCondition stepchildMerits) ∧
    no (adopterSpouseCondition { stepchildMerits with adopterSpouse := some "F" }) ∧
    unresolved (adopterSpouseCondition { stepchildMerits with individualAdoptionByMarriedPerson := .no }) ∧
    no (effectiveAdultAdoption ordinary 23) ∧
    yes (effectiveAdultAdoption ordinary 24) := by decide

theorem adultBirthNameAndSpousePermissionsAreDifferent :
    yes (adoptedSpouseConsent ordinary ordinaryMarriedAdoptand 20) ∧
    no (adoptedSpouseConsent ordinary { ordinaryMarriedAdoptand with spouseConsentToAdoption := ⟨"E", verifiedAct 20, .yes, .yes⟩ } 20) ∧
    no (adoptedSpouseConsent ordinary { ordinaryMarriedAdoptand with spouseConsentToAdoption := ⟨"E", verifiedAct 15, .no, .yes⟩ } 20) ∧
    yes (effectiveDefaultBirthName adultNames 24) ∧
    unresolved (effectiveDefaultBirthName { adultNames with adoptandsObjection := {} } 24) ∧
    yes (birthNamePreservedByAdultObjection objected 24) ∧
    no (effectiveDefaultBirthName objected 24) ∧
    yes (effectiveCombinedBirthName combined 24) ∧
    yes (effectiveCombinedBirthName { objected with doubleName := some doubleName } 24) ∧
    no (effectiveCombinedBirthName { combined with doubleName := some { doubleName with priorNamePart := "Farn-West" } } 24) ∧
    adultDoubleDisplay { doubleName with withoutHyphen := .yes, order := .adopterNameFirst } = some "Nord West" ∧
    yes (incompatibleValidNameChoices contradictoryNames 24) ∧
    unresolved (effectiveCombinedBirthName contradictoryNames 24) ∧
    yes (marriedNameUnchangedForLackOfJoining combined 24) ∧
    yes (namedMarriedNameChange joinedName 24) ∧
    no (namedMarriedNameChange { joinedName with nameJoinedBySpouse := some "Nord-Ost" } 24) ∧
    yes (courtCannotUseOldNameComponentOrder { adultNames with courtOldNameOrderAttempt := .yes }) := by decide

theorem strongEffectsRequireActualOrderAndAnyEligiblePath :
    yes (strongByMinorSibling earlierSibling) ∧
    yes (strongByMinorSibling simultaneousSibling) ∧
    no (strongByMinorSibling { earlierSibling with siblingAdoption := { earlierSibling.siblingAdoption with adoptedBy := "F" } }) ∧
    yes (strongByAdmissionAsMinor strongAdmission) ∧
    unresolved (strongByAdmissionAsMinor { strongAdmission with familyAdmission := ⟨verifiedAct 20, some 17⟩ }) ∧
    no (strongByAdmissionAsMinor { strongAdmission with familyAdmission := ⟨verifiedAct 21, some 17⟩ }) ∧
    no (strongByAdmissionAsMinor { strongAdmission with familyAdmission := ⟨verifiedAct 1, some 18⟩ }) ∧
    yes (strongByStepchild spouseChild) ∧
    no (strongByStepchild { spouseChild with context := { spouseChild.context with family := .adoptionOfPartnersChild } }) ∧
    yes (strongByFilingAsMinor filedAsMinor) ∧
    unresolved (strongByFilingAsMinor { filedAsMinor with statutorilyRelevantApplicationFiling := verifiedAct 20 }) ∧
    no (strongByFilingAsMinor { filedAsMinor with statutorilyRelevantApplicationFiling := verifiedAct 21 }) ∧
    no (strongByFilingAsMinor { filedAsMinor with legallyCompletedAgeAtApplicationFiling := some 18 }) ∧
    no (mayOrderStrongEffects { strongAdmission with requestsByAdoptand := absentAct }) ∧
    no (mayOrderStrongEffects { strongAdmission with overridingInterestsOfAdopteesParents := .yes }) ∧
    unresolved (mayOrderStrongEffects { strongAdmission with overridingInterestsOfAdopteesParents := .unknown }) ∧
    no (effectiveStrongEffects strongAdmission 23) ∧
    yes (effectiveStrongEffects strongAdmission 24) ∧
    yes (strongJointChildStatus spouseChild 24) ∧
    no (effectiveStrongEffects { strongAdmission with determinationWithinAdoptionOrder := verifiedAct 21 } 24) := by decide

theorem ordinaryAndStrongFamilyEffectsAreBoundToTheirParties :
    yes (ordinaryEffectsDoNotExtendToAdoptersRelatives relative 24) ∧
    yes (ordinaryEffectsDoNotEstablishFirstAffinity firstAffinity 24) ∧
    yes (ordinaryEffectsDoNotEstablishSecondAffinity secondAffinity 24) ∧
    yes (ordinaryAdopterSupportPriority maintenance 24) ∧
    no (ordinaryAdopterSupportPriority { maintenance with subjectIsAdoptandsDescendant := .no } 24) ∧
    no (ordinaryAdopterSupportPriority { maintenance with context := strongAdmission.context } 24) ∧
    yes (ordinaryPreservesPriorRelations oldLink 24) ∧
    no (ordinaryPreservesPriorRelations { oldLink with otherStatuteDisplacesOrdinaryPreservation := .yes } 24) ∧
    yes (strongPriorRelationshipExtinguished strongOldLink 24) ∧
    no (strongPriorRelationshipExtinguished { strongOldLink with previous := {
      strongOldLink.previous with context := { strongOldLink.previous.context with child := "F" } } } 24) ∧
    no (ordinaryPreservesPriorRelations strongOldLink 24) ∧
    yes (strongPriorRelationshipPreservedByScopeOrException { strongOldLink with previous := {
      strongOldLink.previous with proximityOfProspectiveAdopters := .related 3 } } 24) ∧
    yes (strongPriorRelationshipPreservedByScopeOrException { stepOldLink with previous := {
      stepOldLink.previous with
      priorLine := .displacedParentSide, displacedParentHadCustody := .yes,
      displacedParentDied := verifiedAct 19 } } 24) := by decide

theorem priorClaimsUnderStrongAdoptionKeepTheirIndependentProtection :
    yes (strongPriorRelationshipExtinguished priorPension.family 24) ∧
    yes (strongExistingClaimPreserved priorPension 24) ∧
    no (strongExistingClaimPreserved { priorPension with kind := .maintenance } 24) ∧
    yes (strongExistingMaintenanceLost { priorPension with kind := .maintenance } 24) ∧
    no (strongExistingMaintenanceLost { priorPension with kind := .maintenance, family := {
      strongOldLink with previous := {
        strongOldLink.previous with proximityOfProspectiveAdopters := .related 3 } } } 24) ∧
    no (strongExistingClaimPreserved { priorPension with arose := verifiedAct 25 } 25) := by decide

theorem adultDissolutionDistinguishesCommonPetitionAndAdapted1760 :
    yes (mayDissolveOrdinaryAdultAdoptionByCommonPetition mutualDissolution 40) ∧
    no (mayDissolveOrdinaryAdultAdoptionByCommonPetition { mutualDissolution with requestByAdopted := absentAct } 40) ∧
    no (mayDissolveOrdinaryAdultAdoptionByCommonPetition { mutualDissolution with context := strongAdmission.context } 40) ∧
    no (actualAdultDissolutionEffective mutualDissolution 43) ∧
    yes (actualAdultDissolutionEffective mutualDissolution 44) ∧
    yes (mayDissolveUsingAdapted1760 adaptedDissolution 40) ∧
    yes (mayDissolveUsingAdapted1760 { adaptedDissolution with context := strongAdmission.context } 40) ∧
    no (mayDissolveUsingAdapted1760 { adaptedDissolution with declarationDefect := {
      absentAdultRequest with original := { absentAdultRequest.original with concernedPerson := "F" } } } 40) ∧
    no (adaptedInvalidAdultAdoptionApplication ordinary { fraudDefect with defect := .prematureParentConsent }) ∧
    yes (mayDissolveUsingAdapted1760 dissolutionForFraud 40) ∧
    no (mayDissolveUsingAdapted1760 { dissolutionForFraud with fraudExceptions := {
      noFraudException with concernedAdopterOrChildFinancialCircumstances := .yes } } 40) ∧
    unresolved (mayDissolveUsingAdapted1760 { adaptedDissolution with legallyApplicableFormTimingAndOtherObstaclesChecked := .unknown } 40) := by decide

private def demo (id description : String) (t : Tick) (findings : List (Branch String)) : PackageCase :=
  { id := "VOLLJAEHRIGENANNAHME-" ++ id, description, findings, asOf := some t }

private def meritsDemo (id description : String) (f : MeritsFacts)
    (m : AdoptandsMarriage := unmarriedAdoptand) (t : Tick := 20) : PackageCase :=
  demo id description t (meritsBranches f m t)

private def namesDemo (id description : String) (f : AdultNames) : PackageCase :=
  demo id description 24 (nameBranches f 24)

private def strongDemo (id description : String) (f : StrongFacts) (t : Tick := 24) : PackageCase :=
  demo id description t (strongBranches f t)

private def dissolutionDemo (id description : String) (f : AdultDissolutionFacts) (t : Tick := 44) : PackageCase :=
  demo id description t (dissolutionBranches f t)

def cases : List PackageCase := [
  meritsDemo "MORAL-FORMED-BOND" "Zwischen beiden Beteiligten ist bereits das gesetzlich bezeichnete Eltern-Kind-Verhältnis entstanden." merits,
  meritsDemo "MORAL-OPEN" "Ein bereits entstandenes Eltern-Kind-Verhältnis ist ausdrücklich nicht festgestellt. Die weitere sittliche Rechtfertigung bleibt offen."
    { merits with alreadyFormedBond := .no },
  meritsDemo "MORAL-OTHER" "Ein bestehendes Eltern-Kind-Verhältnis fehlt. Die Annahme ist aufgrund einer eigenständigen rechtlichen Prüfung sittlich gerechtfertigt."
    { merits with alreadyFormedBond := .no, justifiedOnLegalReview := .legallyAffirmed },
  meritsDemo "CHILDREN-OF-ADOPTER-OBJECT" "Überwiegende Interessen der Kinder des Annehmenden stehen der Annahme entgegen."
    { merits with overridingInterestsOfAdoptersChildren := .yes },
  meritsDemo "CHILDREN-OF-ADOPTAND-OBJECT" "Überwiegende Interessen der Kinder des Anzunehmenden stehen entgegen."
    { merits with overridingInterestsOfAdopteesChildren := .yes },
  meritsDemo "CHILDREN-INTERESTS-OPEN" "Interessen der Kinder des Annehmenden sind geprüft. Die Abwägung auf der anderen Seite bleibt offen."
    { merits with overridingInterestsOfAdopteesChildren := .unknown },
  meritsDemo "APPLICATIONS-BOTH" "Der Annehmende und der Anzunehmende haben in der gesetzlich zugeordneten Form beantragt." merits,
  meritsDemo "APPLICATIONS-FILED-BY-OTHER-ADULT" "Die eingegangene Erklärung des designierten Anzunehmenden betrifft eine andere Person."
    { merits with context := { ordinary with adoptandsApplication := { requestAdoptand with adoptand := "F" } } },
  meritsDemo "APPLICATIONS-MISSING" "Der Annehmende hat beantragt. Der für dieses Verfahren notwendige Antrag des Anzunehmenden fehlt."
    { merits with context := { ordinary with adoptandsApplication := { requestAdoptand with filedAtCourt := absentAct } } },
  meritsDemo "APPLICATIONS-OPEN" "Die Akte enthält noch keine Feststellung zur Antragserklärung des Anzunehmenden."
    { merits with context := { ordinary with adoptandsApplication := {} } },
  meritsDemo "REPRESENTATIVE-AUTHORIZED" "Für den geschäftsunfähigen Anzunehmenden handelt der für den Antrag zuständige gesetzliche Vertreter."
    { merits with context := representedAdoptand },
  meritsDemo "REPRESENTATIVE-APPLICATION-PERSONAL" "Der geschäftsunfähige Anzunehmende gab den Antrag selbst ohne gesetzlichen Vertreter ab."
    { merits with context := { representedAdoptand with adoptandsApplication := {
      representedAdoptand.adoptandsApplication with declaration := {
        representedAdoptand.adoptandsApplication.declaration with actor := .person } } } },
  meritsDemo "REPRESENTATIVE-UNPROVEN" "Die Geschäftsunfähigkeit ist rechtlich festgestellt. Ob der Vertreter diesen Antrag wirksam stellen durfte, ist offen."
    { merits with context := { representedAdoptand with adoptandsApplication := {
      representedAdoptand.adoptandsApplication with representativeHasLegalAuthorityForExactApplication := .unknown } } },
  meritsDemo "SPOUSE-OF-ADOPTAND" "Der Ehegatte des Anzunehmenden willigt öffentlich beglaubigt und vor dem Ausspruch gegenüber dem Familiengericht ein."
    merits ordinaryMarriedAdoptand,
  meritsDemo "SPOUSE-OF-ADOPTAND-AT-PRONOUNCEMENT" "Die Erklärung geht bei t=20 und damit nicht vor dem Ausspruch ein."
    merits { ordinaryMarriedAdoptand with spouseConsentToAdoption := ⟨"E", verifiedAct 20, .yes, .yes⟩ },
  meritsDemo "SPOUSE-OF-ADOPTAND-WITHOUT-FORM" "Die Einwilligung des anderen Ehegatten ist nicht öffentlich beglaubigt."
    merits { ordinaryMarriedAdoptand with spouseConsentToAdoption := ⟨"E", verifiedAct 15, .no, .yes⟩ },
  meritsDemo "SPOUSE-OF-ADOPTER-CORRESPONDING" "Ein Ehegatte nimmt allein an. Für dessen Ehegatten sind die Voraussetzungen der entsprechend geltenden Ausnahme des § 1749 Absatz 2 rechtlich festgestellt."
    { merits with
      individualAdoptionByMarriedPerson := .yes, adopterSpouse := some "P", adopterSpouseConsentMatchesMarriage := .yes,
      adopterSpouseConsent := { legallySingleAdopterInMarriage := .yes, thisIsTheOtherSpouse := .yes, permanentlyUnableToDeclare := .yes } },
  meritsDemo "SPOUSE-OF-ADOPTER-MISMATCHED" "Der belegte Stiefkindfall betrifft den Ehegatten P. Die zusätzlich angegebene Ehegattenstellung betrifft eine andere Person."
    { stepchildMerits with adopterSpouse := some "F" },
  meritsDemo "SPOUSE-OF-ADOPTER-CONTRADICTORY-SCOPE" "Die Akte bezeichnet den Fall als alleinige Annahme eines Ehegattenkindes, verneint aber die Einzelannahme durch einen Ehegatten."
    { stepchildMerits with individualAdoptionByMarriedPerson := .no },
  meritsDemo "COURT-BEFORE-SERVICE" "Ausspruch bei t=20 und spätere wirksame Zustellung bei t=24 werden getrennt geprüft." merits unmarriedAdoptand 23,
  meritsDemo "COURT-EFFECTIVE" "Der Ausspruch der Erwachsenenannahme wurde bereits wirksam zugestellt." merits unmarriedAdoptand 24,
  namesDemo "NAME-DEFAULT" "Der gesetzliche Namenswechsel nach § 1757 Absatz 1 ist einschlägig. Es gibt keine wirksame abweichende Erklärung." adultNames,
  namesDemo "NAME-OBJECTION" "Der Angenommene hat dem angenommenen Standardnamenswechsel vor dem Ausspruch formgerecht widersprochen." objected,
  namesDemo "NAME-OBJECTION-TOO-LATE" "Die Widerspruchserklärung geht erst nach dem Ausspruch ein."
    { objected with adoptandsObjection := ⟨"V", verifiedAct 21, .yes, .yes⟩ },
  namesDemo "NAME-OBJECTION-OPEN" "Es ist nicht festgestellt, ob der Angenommene formgerecht widersprochen hat."
    { adultNames with adoptandsObjection := {} },
  namesDemo "NAME-DUAL-COMPONENTS" "Aus dem bisherigen Familiennamen und dem Familiennamen des Annehmenden wurde je ein zulässiger Bestandteil gewählt." combined,
  namesDemo "NAME-DUAL-NO-HYPHEN" "Die formgerechte Wahl bestimmt einen Doppelnamen ohne Bindestrich und mit der gewählten Reihenfolge."
    { combined with doubleName := some { doubleName with withoutHyphen := .yes, order := .adopterNameFirst } },
  namesDemo "NAME-DUAL-TOO-MANY-COMPONENTS" "Der aus mehreren Bestandteilen bestehende bisherige Name wurde insgesamt für die Doppelbildung ausgewählt."
    { combined with doubleName := some { doubleName with priorNamePart := "Farn-West" } },
  namesDemo "NAME-EXCLUDED-COURT-OLD-NAME" "Beantragt ist ein gerichtlicher Beschluss nach § 1757 Absatz 3 Satz 1 Nummer 2 über die Anfügung des alten Familiennamens."
    { adultNames with courtOldNameOrderAttempt := .yes },
  namesDemo "NAME-COMPETING-DECLARATIONS" "Zwei als rechtlich wirksam eingestufte Erklärungen für denselben Zeitpunkt nennen verschiedene neue Geburtsnamen." contradictoryNames,
  namesDemo "NAME-MARRIED-NO-JOIN" "Der Ehegatte hat der Annahme zugestimmt. Eine Anschließung an die konkrete Namensänderung ist ausdrücklich ausgeblieben." combined,
  namesDemo "NAME-MARRIED-JOINED" "Der Ehegatte hat sich vor dem Ausspruch formgerecht der konkreten Änderung zum Doppelgeburtsnamen angeschlossen." joinedName,
  namesDemo "NAME-MARRIED-DIFFERENT-CHOICE" "Die Anschließung benennt einen anderen Familiennamen als den wirksam bestimmten Geburtsnamen."
    { joinedName with nameJoinedBySpouse := some "Nord-Ost" },
  strongDemo "STRONG-PREVIOUS-SIBLING" "Ein minderjähriges Geschwister ist von demselben Annehmenden vor dem gerichtlichen Ausspruch rechtswirksam angenommen worden." earlierSibling,
  strongDemo "STRONG-SIMULTANEOUS-SIBLING" "Das minderjährige Geschwister wird vom selben Annehmenden gleichzeitig als Kind angenommen." simultaneousSibling,
  strongDemo "STRONG-WRONG-SIBLING-ADOPTER" "Die frühere Annahme des minderjährigen Geschwisters betrifft einen anderen Annehmenden."
    { earlierSibling with siblingAdoption := { earlierSibling.siblingAdoption with adoptedBy := "F" } },
  strongDemo "STRONG-ADMISSION-AS-MINOR" "Der Anzunehmende wurde als Minderjähriger in die Familie des Annehmenden aufgenommen." strongAdmission,
  strongDemo "STRONG-ADMISSION-AT-EIGHTEEN" "Die Aufnahme in die Familie erfolgte erst nach Vollendung des achtzehnten Lebensjahrs."
    { strongAdmission with familyAdmission := ⟨verifiedAct 1, some 18⟩ },
  strongDemo "STRONG-ADMISSION-SAME-MARK" "Aufnahme als Minderjähriger und Ausspruch als Volljähriger sind mit derselben Zeitmarke t=20 erfasst. Ihre Reihenfolge ist offen."
    { strongAdmission with familyAdmission := ⟨verifiedAct 20, some 17⟩ },
  strongDemo "STRONG-SPOUSES-CHILD" "Der Annehmende nimmt das Kind gerade seines Ehegatten an, beide haben die starken Wirkungen beantragt." spouseChild,
  strongDemo "STRONG-PARTNER-NOT-SPOUSE" "Allein eine Partnerschaft zum Elternteil ist belegt. Der Wortlauttatbestand des Ehegattenkindes wird dadurch nicht erfüllt."
    { spouseChild with context := { spouseChild.context with family := .adoptionOfPartnersChild } },
  strongDemo "STRONG-PETITION-AS-MINOR" "Bei der gesetzlich maßgeblichen Einreichung war der Anzunehmende siebzehn, beim gerichtlichen Ausspruch achtzehn." filedAsMinor,
  strongDemo "STRONG-PETITION-LATE" "Bei der gesetzlich maßgeblichen Einreichung war der Anzunehmende bereits volljährig."
    { filedAsMinor with legallyCompletedAgeAtApplicationFiling := some 18 },
  strongDemo "STRONG-PETITION-SAME-MARK" "Einreichung als Minderjähriger und Ausspruch als Volljähriger haben dieselbe Zeitmarke. Welche Handlung früher lag, ist nicht geklärt."
    { filedAsMinor with statutorilyRelevantApplicationFiling := verifiedAct 20 },
  strongDemo "STRONG-APPLICATION-MISSING" "Der Antrag des Annehmenden liegt vor. Ein eigenständiger Antrag des Anzunehmenden auf starke Wirkungen fehlt."
    { strongAdmission with requestsByAdoptand := absentAct },
  strongDemo "STRONG-PARENTS-BAR" "Der Tatbestand ist belegt. Überwiegende Interessen der Eltern stehen allerdings gerade dem Antrag auf starke Wirkungen entgegen."
    { strongAdmission with overridingInterestsOfAdopteesParents := .yes },
  strongDemo "STRONG-PARENTS-OPEN" "Die für die starke Annahme maßgebliche rechtliche Bewertung der Elterninteressen fehlt."
    { strongAdmission with overridingInterestsOfAdopteesParents := .unknown },
  strongDemo "STRONG-ORDER-LATE" "Die dokumentierte Bestimmung starker Wirkungen wurde erst nach dem Ausspruch getroffen."
    { strongAdmission with determinationWithinAdoptionOrder := verifiedAct 21 },
  strongDemo "STRONG-BEFORE-SERVICE" "Die starke Wirkung ist mit dem Ausspruch bei t=20 bestimmt, die wirksame Zustellung erfolgt jedoch erst bei t=24." strongAdmission 23,
  demo "FAMILY-NO-EXTENSION-TO-ADOPTERS-RELATIVES" "Gewöhnliche Erwachsenenannahme. Die andere Person ist Verwandter gerade des Annehmenden." 24
    (ordinaryRelationBranches relative 24),
  demo "FAMILY-NO-AFFINITY-FIRST" "Der Ehegatte oder Lebenspartner des Annehmenden wird bei gewöhnlicher Annahme durch sie nicht mit dem Angenommenen verschwägert." 24
    (ordinaryRelationBranches firstAffinity 24),
  demo "FAMILY-NO-AFFINITY-SECOND" "Der Ehegatte oder Lebenspartner des Angenommenen wird durch die gewöhnliche Annahme nicht mit dem Annehmenden verschwägert." 24
    (ordinaryRelationBranches secondAffinity 24),
  demo "FAMILY-MAINTENANCE-TO-DESCENDANT" "Der Annehmende schuldet einem belegten Abkömmling des Angenommenen Unterhalt vor dem beurteilten leiblichen Verwandten." 24
    (ordinaryRelationBranches maintenance 24),
  demo "FAMILY-ORDINARY-PRESERVATION" "Im gewöhnlichen Zweig bleiben die Rechte und Pflichten des bezeichneten früheren Verwandtschaftslinks bestehen." 24
    (priorFamilyEffectBranches oldLink 24),
  demo "FAMILY-ORDINARY-OTHER-STATUTE" "Ein anderer rechtlich qualifizierter gesetzlicher Tatbestand verändert den konkret bezeichneten früheren Verwandtschaftslink." 24
    (priorFamilyEffectBranches { oldLink with otherStatuteDisplacesOrdinaryPreservation := .yes } 24),
  demo "FAMILY-STRONG-EXTINCTION" "Die wirksam angeordnete starke Annahme lässt den bisher belegten Verwandtschaftslink nach Maßgabe der §§ 1755 und 1756 erlöschen." 24
    (priorFamilyEffectBranches strongOldLink 24),
  demo "FAMILY-STRONG-RELATIVE-EXCEPTION" "Bei starker Annahme sind die Annehmenden mit dem Angenommenen für den Ausnahmefall dritten Grades verwandt. Der bezeichnete Verwandte ist kein Elternteil." 24
    (priorFamilyEffectBranches { strongOldLink with previous := {
      strongOldLink.previous with proximityOfProspectiveAdopters := .related 3 } } 24),
  demo "FAMILY-STRONG-MISMATCHED-CASE" "Die gespeicherten Angaben zur Verwandtschaft gehören zu einer Annahme eines anderen Erwachsenen." 24
    (priorFamilyEffectBranches { strongOldLink with previous := {
      strongOldLink.previous with context := { strongOldLink.previous.context with child := "F" } } } 24),
  demo "FAMILY-STRONG-RIGHT-RETAINED" "Ein bereits vor der Erwachsenenannahme entstandener Rentenanspruch bleibt bestehen, obwohl der frühere Verwandtschaftslink erlischt." 24
    (priorFamilyEffectBranches strongOldLink 24 ++ strongClaimBranches priorPension 24),
  demo "FAMILY-STRONG-MAINTENANCE-EXCEPTION" "Der bereits entstandene Anspruch aus der konkret erlöschenden Linie ist als Unterhalt eingeordnet." 24
    (strongClaimBranches { priorPension with claim := "Vorheriger Unterhaltsanspruch", kind := .maintenance } 24),
  dissolutionDemo "DISSOLUTION-JOINT-IMPORTANT-REASON" "Beide Beteiligten beantragten die Aufhebung der gewöhnlichen Annahme. Der wichtige Grund und die Rechtskraft sind belegt." mutualDissolution,
  dissolutionDemo "DISSOLUTION-ONE-PETITION-MISSING" "Der Annehmende beantragte die Aufhebung aus wichtigem Grund allein."
    { mutualDissolution with requestByAdopted := absentAct },
  dissolutionDemo "DISSOLUTION-IMPORTANT-REASON-OPEN" "Der gemeinsame Antrag liegt vor. Ob ein wichtiger Grund besteht, wurde nicht entschieden."
    { mutualDissolution with importantReason := .unknown },
  dissolutionDemo "DISSOLUTION-JOINT-WRONG-STRONG-SCOPE" "Beide beantragen die Aufhebung aus wichtigem Grund. Das ursprüngliche Verhältnis hat starke Wirkungen."
    { mutualDissolution with context := strongAdmission.context },
  dissolutionDemo "DISSOLUTION-ADAPTED-MISSING-PETITION" "Der bei Annahme gesetzlich erforderliche Antrag des Anzunehmenden fehlte. Ein zugeordneter Aufhebungsantrag nach § 1760 liegt vor."
    adaptedDissolution,
  dissolutionDemo "DISSOLUTION-STRONG-ADAPTED-PETITION" "Bei starker Annahme wird die sinngemäße Aufhebung wegen des fehlenden Antrags der betroffenen erwachsenen Person geprüft."
    { adaptedDissolution with context := { adaptedDissolution.context with effectSpecification := .strong } },
  dissolutionDemo "DISSOLUTION-FRAUD" "Die beanstandete Annahmeerklärung des später Angenommenen wurde durch rechtlich qualifizierte arglistige Täuschung veranlasst."
    dissolutionForFraud,
  dissolutionDemo "DISSOLUTION-FRAUD-FINANCIAL-EXCLUSION" "Die einzig beanstandete Täuschung betrifft Vermögensverhältnisse des Angenommenen."
    { dissolutionForFraud with fraudExceptions := { noFraudException with concernedAdopterOrChildFinancialCircumstances := .yes } },
  dissolutionDemo "DISSOLUTION-ADAPTED-TIMING-OPEN" "Der materielle Aufhebungsgrund ist festgestellt. Die entsprechend anwendbare Antrags- oder Fristvoraussetzung bleibt offen."
    { adaptedDissolution with legallyApplicableFormTimingAndOtherObstaclesChecked := .unknown },
  dissolutionDemo "DISSOLUTION-COURT-BEFORE-FINALITY" "Die gerichtliche Aufhebung wurde ausgesprochen. Rechtskraft tritt erst bei t=44 ein."
    mutualDissolution 43]

def package : Package :=
  ⟨"adult-adoption", "Annahme Volljähriger, Namensrecht, Wirkungen und Aufhebung (§§ 1767–1772 BGB)", cases⟩

end GermanLegalLean.BGB.AdultAdoption
