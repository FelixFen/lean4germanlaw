import GermanLegalLean.Statutes.BGB.AdoptionConsentsAndProcedure

namespace GermanLegalLean.BGB.AdoptionStatusAndName

open KinshipAndParentage (Actor Capacity Event)
open AdoptionEligibilityAndChildConsent (RepresentativeRole RelatedAct)

private def jointStatusId := "bgb.1754.1.1.shared-child-status"
private def soleStatusId := "bgb.1754.2.1.sole-adoptive-child-status"
private def custodyId := "bgb.1754.3.1.custody-follows-adoptive-status"
private def formerKinshipId := "bgb.1755.1.1.extinction-of-prior-kinship"
private def priorClaimsId := "bgb.1755.1.2.preexisting-claims-preserved"
private def maintenanceExceptionId := "bgb.1755.1.2.maintenance-exception-to-preservation"
private def stepchildKinshipId := "bgb.1755.2.1.stepchild-other-parent-line"
private def closeRelationshipId := "bgb.1756.1.1.kin-or-affinity-of-second-or-third-degree"
private def deceasedCustodialParentId := "bgb.1756.2.1.deceased-custodial-parents-relatives"
private def primaryBirthNameId := "bgb.1757.1.1.adopters-family-name"
private def partsOfFamilyNameId := "bgb.1757.1.2.components-from-adopters-family-name"
private def jointNameChoiceId := "bgb.1757.2.1.designation-without-common-married-name"
private def childNameJoinId := "bgb.1757.2.2.child-must-join-from-age-five"
private def courtNameGatewayId := "bgb.1757.3.1.application-consent-and-order-at-pronouncement"
private def givenNamesId := "bgb.1757.3.1.1.change-or-add-given-names"
private def previousNameId := "bgb.1757.3.1.2.keep-previous-family-name-as-component"
private def childNameModeId := "bgb.1757.3.2.corresponding-child-and-guardianship-rules"
private def specialNameId := "bgb.1757.4.1.corresponding-naming-routes"
private def secrecyId := "bgb.1758.1.1.prohibit-disclosure-and-investigation"
private def secrecyConsentId := "bgb.1758.1.1.consent-of-adopter-and-child"
private def publicInterestId := "bgb.1758.1.1.special-public-interest-exception"
private def preAdoptionConsentId := "bgb.1758.2.1.protection-after-required-parental-consent"
private def preAdoptionOrderId := "bgb.1758.2.2.order-on-pending-consent-replacement"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]
private def absent (source label : String) (value : Evidence) : Guard := .deny (fact source label value)

inductive FamilyForm where
  | adoptionBySpouses | adoptionOfSpousesChild | adoptionOfPartnersChild | otherSoleAdoption | unknown | disputed
  deriving BEq, DecidableEq, Repr

structure AdoptionContext where
  child : String
  adopter : String
  subjectToMinorAdoptionRules : Evidence := .unknown
  secondParent : Option String := none
  form : FamilyForm := .unknown
  partnerChildCaseQualifiesUnder1766a : Evidence := .unknown
  procedure : AdoptionConsentsAndProcedure.AdoptionProcedureFacts := {}
  deriving Repr

def caseParties (c : AdoptionContext) : Guard :=
  .all [.check "Annehmender und angenommenes Kind sind als verschiedene Personen bezeichnet"
    (!c.child.isEmpty && !c.adopter.isEmpty && c.child != c.adopter),
    fact jointStatusId "Die Annahme gehört rechtlich zum Untertitel über die Annahme Minderjähriger"
      c.subjectToMinorAdoptionRules]

def familyForm (c : AdoptionContext) (p : FamilyForm → Bool) (source label : String) : Guard :=
  fact source label (match c.form with
    | .unknown => .unknown | .disputed => .disputed | form => if p form then .yes else .no)

private def distinctSecondParent (c : AdoptionContext) (source : String) : Guard :=
  match c.secondParent with
  | some name => .check "Der zweite künftige Elternteil ist als eigene Person bezeichnet"
      (!name.isEmpty && name != c.child && name != c.adopter)
  | none => fact source "Der zweite künftige rechtliche Elternteil ist bezeichnet" .unknown

def stepchildAdoption (c : AdoptionContext) (source : String) : Guard :=
  .all [distinctSecondParent c source,
    .any [familyForm c (· == .adoptionOfSpousesChild) source "Annehmender nimmt das Kind gerade seines Ehegatten an",
      .all [familyForm c (· == .adoptionOfPartnersChild) source "Annehmender nimmt das Kind seines Partners an",
        fact source "Entsprechende Anwendung ist im konkreten Partnerkindfall nach § 1766a rechtlich bestätigt"
          c.partnerChildCaseQualifiesUnder1766a]]]

def twoParentAdoption (c : AdoptionContext) (source : String) : Guard :=
  .any [.all [familyForm c (· == .adoptionBySpouses) source "Das bezeichnete Ehepaar nimmt das Kind gemeinsam an",
      distinctSecondParent c source], stepchildAdoption c source]

def effectiveAdoption (c : AdoptionContext) (t : Tick) : Guard :=
  .all [caseParties c, AdoptionConsentsAndProcedure.adoptionEffectiveByService c.procedure t]

def sharedAdoptiveChildStatus (c : AdoptionContext) (t : Tick) : Guard :=
  .all [effectiveAdoption c t, twoParentAdoption c jointStatusId]

def soleAdoptiveChildStatus (c : AdoptionContext) (t : Tick) : Guard :=
  .all [effectiveAdoption c t,
    familyForm c (· == .otherSoleAdoption) soleStatusId "Bezeichneter Fall gehört zu den übrigen Einzelannahmen"]

def sharedAdoptiveCustody (c : AdoptionContext) (t : Tick) : Guard :=
  .all [effectiveAdoption c t, twoParentAdoption c custodyId]

def soleAdoptiveCustody (c : AdoptionContext) (t : Tick) : Guard :=
  .all [effectiveAdoption c t,
    familyForm c (· == .otherSoleAdoption) custodyId "Bezeichneter Fall gehört zu den übrigen Einzelannahmen"]

inductive PriorSubject where
  | adoptee | descendant | other | unknown | disputed
  deriving BEq, DecidableEq, Repr

inductive PriorRelationship where
  | parentOfAdoptee | otherRelative | unrelated | unknown | disputed
  deriving BEq, DecidableEq, Repr

inductive ParentalLine where
  | displacedParentSide | continuingParentsSide | anotherLegalLink | unknown | disputed
  deriving BEq, DecidableEq, Repr

inductive Proximity where
  | related (degree : Nat) | byAffinity (degree : Nat) | noKinshipOrAffinity | unknown | disputed
  deriving BEq, DecidableEq, Repr

structure PriorKinshipFacts where
  context : AdoptionContext
  previousSubject : String
  oldRelative : String
  subjectRole : PriorSubject := .unknown
  descendantOfThisAdoptee : Evidence := .unknown
  relationship : PriorRelationship := .unknown
  legallyEstablishedPriorLink : Evidence := .unknown
  priorLine : ParentalLine := .unknown
  proximityOfProspectiveAdopters : Proximity := .unknown
  proximityVerifiedForActualAdoptersAndChild : Evidence := .unknown
  displacedParentHadCustody : Evidence := .unknown
  displacedParentDied : RelatedAct := {}
  deriving Repr

def priorKinshipLink (f : PriorKinshipFacts) : Guard :=
  .all [.check "Bisherige Verwandtschaft betrifft zwei verschiedene bezeichnete Personen"
      (!f.previousSubject.isEmpty && !f.oldRelative.isEmpty && f.previousSubject != f.oldRelative),
    match f.subjectRole with
    | .adoptee => .check "Betroffene Person ist das angenommene Kind" (f.context.child == f.previousSubject)
    | .descendant => .all [.check "Abkömmling ist vom adoptierten Kind verschieden" (f.context.child != f.previousSubject),
        fact formerKinshipId "Die bezeichnete Person ist Abkömmling gerade dieses Kindes" f.descendantOfThisAdoptee]
    | .other => .bottom
    | .unknown => fact formerKinshipId "Das Kind oder ein Abkömmling ist betroffen" .unknown
    | .disputed => fact formerKinshipId "Einordnung als Kind oder Abkömmling ist widersprüchlich" .disputed,
    fact formerKinshipId "Die konkrete bisherige familiäre Beziehung ist rechtlich belegt" f.legallyEstablishedPriorLink,
    fact formerKinshipId "Bisherige rechtliche Verwandtschaft ist festgestellt" (match f.relationship with
      | .parentOfAdoptee | .otherRelative => .yes | .unrelated => .no | .unknown => .unknown | .disputed => .disputed)]

def displacedParentLine (f : PriorKinshipFacts) (source : String) : Guard :=
  fact source "Der geprüfte Link führt zum anderen Elternteil oder über genau dessen Verwandtschaft"
    (match f.priorLine with
      | .displacedParentSide => .yes | .continuingParentsSide | .anotherLegalLink => .no
      | .unknown => .unknown | .disputed => .disputed)

def parentRelativeRole (f : PriorKinshipFacts) (requested : PriorRelationship) (source label : String) : Guard :=
  fact source label (match f.relationship with
    | .unknown => .unknown | .disputed => .disputed | actual => if actual == requested then .yes else .no)

def closeKinOrAffinity (f : PriorKinshipFacts) : Guard :=
  .all [fact closeRelationshipId "Grad und Art der Beziehung sind für genau diesen Kreis der Annehmenden und das Kind festgestellt"
      f.proximityVerifiedForActualAdoptersAndChild,
    fact closeRelationshipId "Annehmende sind im zweiten oder dritten Grad verwandt oder verschwägert"
      (match f.proximityOfProspectiveAdopters with
        | .related n | .byAffinity n => if n == 2 || n == 3 then .yes else .no
        | .noKinshipOrAffinity => .no | .unknown => .unknown | .disputed => .disputed)]

def stepchildRelationshipWithinDisplacedSide (f : PriorKinshipFacts) (t : Tick) : Guard :=
  .all [effectiveAdoption f.context t, priorKinshipLink f, stepchildAdoption f.context stepchildKinshipId,
    displacedParentLine f stepchildKinshipId]

def stepchildContinuedLineProtected (f : PriorKinshipFacts) (t : Tick) : Guard :=
  .all [effectiveAdoption f.context t, priorKinshipLink f, stepchildAdoption f.context stepchildKinshipId,
    .deny (displacedParentLine f stepchildKinshipId)]

def priorKinshipPreservedByCloseAdoption (f : PriorKinshipFacts) (t : Tick) : Guard :=
  .all [effectiveAdoption f.context t, priorKinshipLink f, closeKinOrAffinity f,
    parentRelativeRole f .otherRelative closeRelationshipId "Betroffener Verwandter ist kein Elternteil des angenommenen Kindes"]

def deceasedParentsOtherRelativesProtected (f : PriorKinshipFacts) (t : Tick) : Guard :=
  .all [stepchildRelationshipWithinDisplacedSide f t,
    parentRelativeRole f .otherRelative deceasedCustodialParentId "Betroffen sind die Verwandten des anderen Elternteils",
    fact deceasedCustodialParentId "Dieser andere Elternteil hatte die elterliche Sorge" f.displacedParentHadCustody,
    match f.context.procedure.serviceOfPronouncement.occurs.time with
    | some effectAt => f.displacedParentDied.by deceasedCustodialParentId
        "Gerade dieser andere Elternteil war bei Wirksamwerden der Annahme verstorben" effectAt
    | none => fact deceasedCustodialParentId "Wirksamkeitszeitpunkt der Annahme ist festgestellt" .unknown]

def defaultPriorKinshipExtinction (f : PriorKinshipFacts) (t : Tick) : Guard :=
  .all [effectiveAdoption f.context t, priorKinshipLink f,
    .any [displacedParentLine f stepchildKinshipId, .deny (stepchildAdoption f.context stepchildKinshipId)]]

def priorKinshipExtinguished (f : PriorKinshipFacts) (t : Tick) : Guard :=
  .all [defaultPriorKinshipExtinction f t, .deny (priorKinshipPreservedByCloseAdoption f t),
    .deny (deceasedParentsOtherRelativesProtected f t)]

inductive PriorClaimKind where
  | pension | orphanBenefit | comparableRecurringPayment | maintenance | other | unknown | disputed
  deriving BEq, DecidableEq, Repr

structure ExistingClaimFacts where
  kinship : PriorKinshipFacts
  claim : String
  heldByThisAdoptee : Evidence := .unknown
  arose : RelatedAct := {}
  derivesFromThisPriorKinship : Evidence := .unknown
  kind : PriorClaimKind := .unknown
  deriving Repr

def claimIsMaintenance (f : ExistingClaimFacts) : Guard :=
  fact maintenanceExceptionId "Es handelt sich um den bezeichneten Unterhaltsanspruch"
    (match f.kind with | .maintenance => .yes | .unknown => .unknown | .disputed => .disputed | _ => .no)

def existingClaimBeforeAdoption (f : ExistingClaimFacts) (t : Tick) : Guard :=
  .all [effectiveAdoption f.kinship.context t, priorKinshipLink f.kinship,
    .check "Der konkret geprüfte Anspruch ist bezeichnet" !f.claim.isEmpty,
    fact priorClaimsId "Der Anspruch steht gerade dem Kind zu" f.heldByThisAdoptee,
    fact priorClaimsId "Der festgestellte Anspruch leitet sich aus der konkret geprüften früheren Verwandtschaft her"
      f.derivesFromThisPriorKinship,
    match f.kinship.context.procedure.serviceOfPronouncement.occurs.time with
    | some effectAt => f.arose.by priorClaimsId "Der Anspruch war bei Wirksamwerden der Annahme bereits entstanden" effectAt
    | none => fact priorClaimsId "Zeitpunkt wirksamer Annahme ist festgestellt" .unknown]

def existingClaimPreserved (f : ExistingClaimFacts) (t : Tick) : Guard :=
  .all [existingClaimBeforeAdoption f t, .deny (claimIsMaintenance f)]

def maintenanceOutsidePreservation (f : ExistingClaimFacts) (t : Tick) : Guard :=
  .all [existingClaimBeforeAdoption f t, claimIsMaintenance f]

def maintenanceLostWithPriorKinship (f : ExistingClaimFacts) (t : Tick) : Guard :=
  .all [maintenanceOutsidePreservation f t, priorKinshipExtinguished f.kinship t]

inductive NameParent where
  | adopter | secondParent
  deriving BEq, DecidableEq, Repr

structure RecordedFamilyName where
  display : String
  components : List String
  deriving Repr

inductive NameDetermination where
  | chooseFrom (holder : NameParent) (components : List String) (name : String)
  | chooseDouble (firstHolder : NameParent) (adoptersPart secondParentsPart : String) (withoutHyphen : Evidence)
  | none | unknown | disputed
  deriving Repr

structure NameAssent where
  ageAtDeclaration : Option Nat := none
  capacity : Capacity := .unknown
  actor : Actor := .unknown
  legalRepresentativeApproved : Evidence := .unknown
  otherDeclarationModeLegallyEstablished : Evidence := .unknown
  publiclyCertified : Evidence := .unknown
  beforeFamilyCourt : RelatedAct := {}
  deriving Repr

structure BirthNameFacts where
  context : AdoptionContext
  adoptersName : Option RecordedFamilyName := none
  secondParentsName : Option RecordedFamilyName := none
  commonMarriedNameExists : Evidence := .unknown
  commonMarriedName : Option RecordedFamilyName := none
  namesLegallyRelevantToExactAct : Evidence := .unknown
  determination : NameDetermination := .unknown
  determinationBeforeFamilyCourt : RelatedAct := {}
  bothAffectedParentsDeclared : Evidence := .unknown
  soleAdopterDeclared : Evidence := .unknown
  afterCertificationOfBirth : Evidence := .unknown
  declarationPubliclyCertified : Evidence := .unknown
  chosenSpellingLegallyConforms : Evidence := .unknown
  childAssent : NameAssent := {}
  furtherChild : String := ""
  furtherChildIsTheirJointChild : Evidence := .unknown
  laterChildBirth : RelatedAct := {}
  deriving Repr

private def certifiedName (source label : String) (given : Option RecordedFamilyName) : Guard :=
  match given with
  | some name => .check label (!name.display.isEmpty && !name.components.isEmpty && name.components.all (!·.isEmpty))
  | none => fact source label .unknown

private def beforePronouncement (c : AdoptionContext) (a : RelatedAct) (source label : String) (t : Tick) : Guard :=
  .all [a.by source label t, match a.occurs.time, c.procedure.courtPronouncement.occurs.time with
    | some receivedAt, some pronouncedAt => .check "Die Erklärung ist dem Familiengericht vor dem Ausspruch zugegangen" (receivedAt < pronouncedAt)
    | _, _ => fact source "Erklärung und Ausspruch sind für die gesetzliche Reihenfolge datiert" .unknown]

private def ageAtLeast (years : Option Nat) (least : Nat) (source label : String) : Guard :=
  match years with
  | some age => .check s!"{label} ({age} ≥ {least})" (least ≤ age)
  | none => fact source label .unknown

private def nameAssentIfRequired (c : AdoptionContext) (a : NameAssent) (source : String)
    (needsPublicCertification : Bool) (t : Tick) : Guard :=
  let five := ageAtLeast a.ageAtDeclaration 5 source "Kind hat für die Namensbestimmung fünf Jahre vollendet"
  let personally := Guard.all [ageAtLeast a.ageAtDeclaration 14 source "Kind hat vierzehn Jahre vollendet",
    KinshipAndParentage.capacityIs source "Kind ist in der Geschäftsfähigkeit beschränkt" a.capacity [.limited]]
  .any [.deny five, .all [five,
    beforePronouncement c a.beforeFamilyCourt source "Die dem konkreten Namen zugeordnete Kindeserklärung ging beim Familiengericht ein" t,
    if needsPublicCertification then fact source "Für diese Kindeserklärung ist öffentliche Beglaubigung festgestellt"
      a.publiclyCertified else .top,
    .any [.all [personally, KinshipAndParentage.actorIs source "Das Kind hat persönlich zugestimmt" a.actor .person,
        fact source "Der gesetzliche Vertreter hat der persönlichen Namensbestimmung zugestimmt" a.legalRepresentativeApproved],
      .all [.deny personally, fact source "Befugnis und Form der Erklärung für das Kind sind im anderen Alters- oder Geschäftsfähigkeitszweig rechtlich festgestellt"
        a.otherDeclarationModeLegallyEstablished]]]]

private def qualifiedNameForm (f : BirthNameFacts) (source : String) : Guard :=
  .any [absent source "Erklärung folgte auf die Beurkundung der Geburt" f.afterCertificationOfBirth,
    fact source "Bezeichnungserklärung wurde öffentlich beglaubigt" f.declarationPubliclyCertified]

private def chosenFamilyName (f : BirthNameFacts) : NameParent → Option RecordedFamilyName
  | .adopter => f.adoptersName
  | .secondParent => f.secondParentsName

private def eligibleComponents (selected all : List String) : Bool :=
  !selected.isEmpty && selected.all (fun component => selected.count component ≤ all.count component)

private def oneParentsNameChoice (f : BirthNameFacts) (source : String) (holder : NameParent)
    (parts : List String) (display : String) (strictSubset : Bool) : Guard :=
  match chosenFamilyName f holder with
  | some given => .all [.check "Vorgesehene Bestandteile gehören zum zur Erklärung geführten Namen des bezeichneten Elternteils"
      (eligibleComponents parts given.components),
      .check "Dieser Zweig wählt nur einen Teil eines bereits mehrteiligen Familiennamens"
        (!strictSubset || parts.length < given.components.length),
      match parts with
      | [single] =>
        .check "Ein einziger ausgewählter Namensteil wird unverändert geführt" (single == display)
      | _ =>
        if parts == given.components then .check "Der vollständig gewählte Familienname hat seine feststehende Schreibweise"
          (display == given.display)
        else fact source "Wiedergabe der ausgewählten Namensbestandteile ist namensrechtlich zulässig" f.chosenSpellingLegallyConforms]
  | none => fact source "Rechtlich relevanter Name des bezeichneten Elternteils ist bestimmt" .unknown

private def componentMembership (source label : String) (part : String) (name : Option RecordedFamilyName) : Guard :=
  match name with
  | some recorded => .check label (!part.isEmpty && recorded.components.contains part)
  | none => fact source label .unknown

private def allowedNameDetermination (f : BirthNameFacts) (source : String) (joint : Bool) : Guard :=
  .all [fact source "Erfasste Familiennamen gelten für den gesetzlich maßgeblichen Zeitpunkt und die bezeichneten Personen"
      f.namesLegallyRelevantToExactAct,
    match f.determination with
    | .chooseFrom holder parts display => .all [
        .check "Bei der Einzelannahme kann nur aus dem Namen des Annehmenden gewählt werden" (joint || holder == .adopter),
        oneParentsNameChoice f source holder parts display !joint]
    | .chooseDouble _first adoptersPart otherPart withoutHyphen => .all [
        .check "Die gesetzliche Wahl eines Doppelnamens aus beiden Elternnamen betrifft den gemeinsamen Namenszweig" joint,
        componentMembership source "Genau ein Name des Annehmenden wird für den Doppelnamen ausgewählt" adoptersPart f.adoptersName,
        componentMembership source "Genau ein Name des anderen Elternteils wird für den Doppelnamen ausgewählt" otherPart f.secondParentsName,
        fact source "Die Erklärung zur Verbindung mit oder ohne Bindestrich ist bestimmt"
          (match withoutHyphen with | .yes | .no => .yes | other => other)]
    | .none => .bottom
    | .unknown => fact source "Namensbestimmung ist noch offen" .unknown
    | .disputed => fact source "Namensbestimmung ist widersprüchlich belegt" .disputed]

def selectedBirthName (d : NameDetermination) : Option String :=
  match d with
  | .chooseFrom _ _ display => some display
  | .chooseDouble first adoptersPart secondPart .yes =>
    some (if first == .adopter then adoptersPart ++ " " ++ secondPart else secondPart ++ " " ++ adoptersPart)
  | .chooseDouble first adoptersPart secondPart .no =>
    some (if first == .adopter then adoptersPart ++ "-" ++ secondPart else secondPart ++ "-" ++ adoptersPart)
  | _ => none

def soleNameComponentsChosen (f : BirthNameFacts) (t : Tick) : Guard :=
  .all [soleAdoptiveChildStatus f.context t,
    allowedNameDetermination f partsOfFamilyNameId false,
    beforePronouncement f.context f.determinationBeforeFamilyCourt partsOfFamilyNameId
      "Der Annehmende hat die Namenswahl wirksam gegenüber dem Familiengericht erklärt" t,
    fact partsOfFamilyNameId "Der Annehmende hat die konkrete Namenswahl selbst erklärt" f.soleAdopterDeclared,
    qualifiedNameForm f partsOfFamilyNameId,
    nameAssentIfRequired f.context f.childAssent partsOfFamilyNameId true t]

def birthNameBySoleAdopter (f : BirthNameFacts) (t : Tick) : Guard :=
  .all [soleAdoptiveChildStatus f.context t, .deny (soleNameComponentsChosen f t),
    fact primaryBirthNameId "Der Name des Annehmenden ist am gesetzlichen Bezugspunkt festgestellt" f.namesLegallyRelevantToExactAct,
    certifiedName primaryBirthNameId "Gesetzlicher Familienname des Annehmenden liegt vor" f.adoptersName]

def birthNameBySharedMarriedName (f : BirthNameFacts) (t : Tick) : Guard :=
  .all [sharedAdoptiveChildStatus f.context t,
    fact primaryBirthNameId "Die beiden künftigen Elternteile führen einen gemeinsamen Ehenamen" f.commonMarriedNameExists,
    fact primaryBirthNameId "Der gemeinsame Ehename ist dem rechtlich maßgeblichen Zeitpunkt zugeordnet" f.namesLegallyRelevantToExactAct,
    certifiedName primaryBirthNameId "Gemeinsamer Ehename ist festgestellt" f.commonMarriedName]

def jointNameChoiceApplicable (f : BirthNameFacts) (t : Tick) : Guard :=
  .all [sharedAdoptiveChildStatus f.context t,
    absent jointNameChoiceId "Ehegatten führen einen gemeinsamen Ehenamen" f.commonMarriedNameExists]

def jointNameBeforeChildAssent (f : BirthNameFacts) (t : Tick) : Guard :=
  .all [jointNameChoiceApplicable f t, allowedNameDetermination f jointNameChoiceId true,
    beforePronouncement f.context f.determinationBeforeFamilyCourt jointNameChoiceId
      "Die konkrete Namensbestimmung wurde gegenüber dem Familiengericht abgegeben" t,
    fact jointNameChoiceId "Beide künftigen Elternteile haben dieselbe Namensbestimmung erklärt" f.bothAffectedParentsDeclared,
    qualifiedNameForm f jointNameChoiceId]

def jointBirthNameValidlyChosen (f : BirthNameFacts) (t : Tick) : Guard :=
  .all [jointNameBeforeChildAssent f t,
    nameAssentIfRequired f.context f.childAssent childNameJoinId false t]

def jointNameCarriesToFurtherChild (f : BirthNameFacts) (t : Tick) : Guard :=
  .all [jointBirthNameValidlyChosen f t,
    .check "Das weitere betroffene Kind ist eine andere bezeichnete Person"
      (!f.furtherChild.isEmpty && f.furtherChild != f.context.child),
    fact jointNameChoiceId "Das weitere Kind ist ein gemeinsames Kind genau dieser Eltern" f.furtherChildIsTheirJointChild,
    f.laterChildBirth.by jointNameChoiceId "Geburt des weiteren gemeinsamen Kindes ist festgestellt" t,
    match f.context.procedure.serviceOfPronouncement.occurs.time, f.laterChildBirth.occurs.time with
    | some adoptionAt, some birthAt =>
      .check "Der geprüfte Geschwisterfall betrifft ein Kind, das nach Wirksamwerden der Annahme geboren wurde" (adoptionAt < birthAt)
    | _, _ => fact jointNameChoiceId "Maßgebliche Zeitpunkte für die Geschwisterbindung sind bestimmt" .unknown]

inductive NameModification where
  | replaceGiven | addGiven | prependPreviousFamilyName | appendPreviousFamilyName | unknown | disputed
  deriving BEq, DecidableEq, Repr

structure NameOrderConsent where
  childAge : Option Nat := none
  childCapacity : Capacity := .unknown
  representativeRole : RepresentativeRole := .unknown
  representativeHasAuthorityForExactName : Evidence := .unknown
  representativeDeclared : RelatedAct := {}
  ownConsent : RelatedAct := {}
  representativeApproved : RelatedAct := {}
  representativeRefused : RelatedAct := {}
  refusalHadSufficientReason : Evidence := .unknown
  qualifyingCourtReplacement : RelatedAct := {}
  deriving Repr

structure NameOrderFacts where
  context : AdoptionContext
  request : NameModification := .unknown
  selectedName : String := ""
  addedGivenNames : List String := []
  appliedByAdopter : RelatedAct := {}
  consent : NameOrderConsent := {}
  givesChildWelfareBenefit : Evidence := .unknown
  importantReasonsMakeNecessaryForChildWelfare : Evidence := .unknown
  concernsExactlyPreviousFamilyName : Evidence := .unknown
  courtModificationOrder : RelatedAct := {}
  deriving Repr

private def nameRepresentativeReplacement (f : NameOrderConsent) (t : Tick) : Guard :=
  .all [fact childNameModeId "Die Verweigerung stammt vom Vormund oder Pfleger für diesen Bereich"
    (match f.representativeRole with
      | .guardian | .custodian => .yes | .unknown => .unknown | .disputed => .disputed | _ => .no),
    fact childNameModeId "Die Vertretungsbefugnis der verweigernden Person betrifft gerade diesen Namensantrag"
      f.representativeHasAuthorityForExactName,
    f.representativeRefused.by childNameModeId "Der zuständige Vormund oder Pfleger hat den Beitrag zu dieser Namensänderung verweigert" t,
    absent childNameModeId "Ein triftiger Grund liegt für gerade diese Verweigerung vor" f.refusalHadSufficientReason,
    f.qualifyingCourtReplacement.by childNameModeId "Die entsprechende gerichtliche Ersetzung ist rechtlich wirksam und deckt diesen Beitrag" t,
    match f.representativeRefused.occurs.time, f.qualifyingCourtReplacement.occurs.time with
    | some refusedAt, some replacedAt =>
      if refusedAt < replacedAt then .top
      else if replacedAt < refusedAt then fact childNameModeId
        "Die wirksame gerichtliche Ersetzung wird vor der zugehörigen Verweigerung eingeordnet" .disputed
      else fact childNameModeId "Ob die Verweigerung der Ersetzung bei gleicher Zeitmarke vorausging, ist offen" .unknown
    | _, _ => fact childNameModeId "Reihenfolge der Verweigerung und wirksamen gerichtlichen Ersetzung ist bestimmt" .unknown]

def consentToNameOrder (f : NameOrderConsent) (t : Tick) : Guard :=
  let fourteen := ageAtLeast f.childAge 14 childNameModeId "Kind hat vierzehn Jahre vollendet"
  let capable := KinshipAndParentage.capacityIs childNameModeId "Kind ist geschäftsfähig oder beschränkt geschäftsfähig"
    f.childCapacity [.capable, .limited]
  let authority := fact childNameModeId "Vertretungsbefugnis betrifft gerade diese Namensänderung" f.representativeHasAuthorityForExactName
  let replaced := nameRepresentativeReplacement f t
  .any [.all [.any [.deny fourteen, .deny capable],
      .any [.all [authority, f.representativeDeclared.by childNameModeId
        "Gesetzlicher Vertreter erklärt die Einwilligung in die Namensänderung für das Kind" t], replaced]],
    .all [fourteen, capable,
      f.ownConsent.by childNameModeId "Kind willigt selbst in diese Namensänderung ein" t,
      .any [.all [authority, f.representativeApproved.by childNameModeId
        "Gesetzlicher Vertreter hat diese selbst erklärte Einwilligung des Kindes gebilligt" t], replaced]]]

private def nameOrderAtPronouncement (f : NameOrderFacts) (t : Tick) : Guard :=
  .all [caseParties f.context,
    match f.context.procedure.courtPronouncement.occurs.time with
    | some pronouncedAt => .all [
        f.appliedByAdopter.by courtNameGatewayId "Zugeordneter Antrag des Annehmenden lag beim Ausspruch vor" (min t pronouncedAt),
        consentToNameOrder f.consent (min t pronouncedAt)]
    | none => fact courtNameGatewayId "Maßgeblicher Ausspruchszeitpunkt für den Namensantrag ist bestimmt" .unknown]

private def namingRequestIs (f : NameOrderFacts) (p : NameModification → Bool) (source label : String) : Guard :=
  fact source label (match f.request with
    | .unknown => .unknown | .disputed => .disputed | actual => if p actual then .yes else .no)

def courtMayAlterGivenName (f : NameOrderFacts) (t : Tick) : Guard :=
  .all [nameOrderAtPronouncement f t,
    .any [.all [namingRequestIs f (· == .replaceGiven) givenNamesId "Antrag betrifft die Änderung eines Vornamens",
        .check "Beantragte Form des geänderten Vornamens ist bezeichnet" !f.selectedName.isEmpty],
      .all [namingRequestIs f (· == .addGiven) givenNamesId "Antrag betrifft die Beigabe neuer Vornamen",
        .check "Ein oder mehrere zusätzlich beantragte Vornamen sind bezeichnet"
          (!f.addedGivenNames.isEmpty && f.addedGivenNames.all (!·.isEmpty))]],
    fact givenNamesId "Gerade diese Vornamensänderung entspricht dem Kindeswohl" f.givesChildWelfareBenefit]

def courtMayPlacePreviousName (f : NameOrderFacts) (t : Tick) : Guard :=
  .all [nameOrderAtPronouncement f t,
    namingRequestIs f (fun name => name == .prependPreviousFamilyName || name == .appendPreviousFamilyName) previousNameId
      "Antrag betrifft Voranstellung oder Anfügung des bisherigen Familiennamens",
    .check "Bisheriger Familienname ist bezeichnet" !f.selectedName.isEmpty,
    fact previousNameId "Bezeichneter Name ist genau der bisher geführte Familienname" f.concernsExactlyPreviousFamilyName,
    fact previousNameId "Namensverbindung ist aus schwerwiegenden Gründen zum Kindeswohl erforderlich"
      f.importantReasonsMakeNecessaryForChildWelfare]

def qualifyingNameOrderIssued (f : NameOrderFacts) (t : Tick) : Guard :=
  .all [effectiveAdoption f.context t, .any [courtMayAlterGivenName f t, courtMayPlacePreviousName f t],
    f.courtModificationOrder.by courtNameGatewayId "Familiengericht hat genau diese Namensänderung ausgesprochen" t,
    match f.context.procedure.courtPronouncement.occurs.time, f.courtModificationOrder.occurs.time with
    | some pronouncedAt, some changedAt => .check "Namensänderung wurde mit dem Ausspruch der Annahme beschlossen" (pronouncedAt == changedAt)
    | _, _ => fact courtNameGatewayId "Zeitliche Verbindung des Namensbeschlusses mit dem Annahmeausspruch ist festgestellt" .unknown]

inductive SpecialNameRoute where
  | genderAdaptation | frisianTradition | danishMinority | other | unknown | disputed
  deriving BEq, DecidableEq, Repr

structure SpecialNameFacts where
  context : AdoptionContext
  route : SpecialNameRoute := .unknown
  requestedName : String := ""
  qualifyingMembershipOrNameOrigin : Evidence := .unknown
  qualifiedNameFormationForSelectedRoute : Evidence := .unknown
  applicableAuthorityConsentFormAndTimingLegallyVerified : Evidence := .unknown
  deriving Repr

def specialAdoptiveNameRoute (f : SpecialNameFacts) (route : SpecialNameRoute) (t : Tick) : Guard :=
  .all [effectiveAdoption f.context t, .check "Geprüfte Namensform ist bezeichnet" !f.requestedName.isEmpty,
    .check "Geprüft ist eine der drei gesetzlich verwiesenen Namensregeln"
      (route == .genderAdaptation || route == .frisianTradition || route == .danishMinority),
    fact specialNameId "Die konkret gewählte Regel trägt zu dieser Namensform bei" (match f.route with
      | .unknown => .unknown | .disputed => .disputed | actual => if actual == route then .yes else .no),
    fact specialNameId "Zugehörigkeits- oder Herkunftsmerkmal des einschlägigen Namensrechts ist rechtlich festgestellt"
      f.qualifyingMembershipOrNameOrigin,
    fact specialNameId "Namensbildung entspricht der gewählten gesetzlichen Regel"
      f.qualifiedNameFormationForSelectedRoute,
    fact specialNameId "Genau für dieses Kind und diesen Namenszweig sind Befugnis, Zustimmung, Form und Zeit geprüft"
      f.applicableAuthorityConsentFormAndTimingLegallyVerified]

inductive InformationAct where
  | disclose | investigate | other | unknown | disputed
  deriving BEq, DecidableEq, Repr

structure InformationScopeFacts where
  context : AdoptionContext
  information : String
  act : InformationAct := .unknown
  suitableToRevealQualifyingAdoptionOrCircumstances : Evidence := .unknown
  requiredParentalConsentGiven : RelatedAct := {}
  parentalConsentsStillQualifiedForThisProtection : Evidence := .unknown
  applicationToReplaceParentalConsent : RelatedAct := {}
  protectionOrderedByCourt : RelatedAct := {}
  protectionOrderStillInForce : Evidence := .unknown
  allRelevantAdoptersConsentedToThisAct : Evidence := .unknown
  childConsentedToThisAct : Evidence := .unknown
  specialPublicInterestReason : Evidence := .unknown
  publicInterestRequiresExactlyThisAct : Evidence := .unknown
  deriving Repr

def confidentialityAfterRequiredParentConsent (f : InformationScopeFacts) (t : Tick) : Guard :=
  .all [caseParties f.context,
    f.requiredParentalConsentGiven.by preAdoptionConsentId "Die nach § 1747 erforderliche elterliche Einwilligung wurde für diese Annahme tatsächlich erteilt" t,
    fact preAdoptionConsentId "Die Einwilligung erfüllt die Voraussetzungen dieses vorgezogenen Schutzes im Bezugszeitpunkt"
      f.parentalConsentsStillQualifiedForThisProtection]

def courtMayOrderEarlyProtection (f : InformationScopeFacts) (t : Tick) : Guard :=
  .all [caseParties f.context,
    f.applicationToReplaceParentalConsent.by preAdoptionOrderId "Ein Antrag auf Ersetzung der betroffenen Elterneinwilligung ist für diese Annahme gestellt" t]

def earlyProtectionByCourtOrder (f : InformationScopeFacts) (t : Tick) : Guard :=
  .all [courtMayOrderEarlyProtection f t,
    f.protectionOrderedByCourt.by preAdoptionOrderId "Das Familiengericht hat den vorgezogenen Schutz für diese Annahme wirksam angeordnet" t,
    fact preAdoptionOrderId "Gerichtlicher Schutz gilt für genau den Prüfzeitpunkt und Umfang" f.protectionOrderStillInForce,
    match f.applicationToReplaceParentalConsent.occurs.time, f.protectionOrderedByCourt.occurs.time with
    | some askedAt, some orderedAt =>
      if askedAt ≤ orderedAt then .top else fact preAdoptionOrderId "Schutzanordnung wurde vor dem angeblich zugehörigen Ersetzungsantrag erlassen" .disputed
    | _, _ => fact preAdoptionOrderId "Ersetzungsantrag und Schutzanordnung sind rechtlich datiert" .unknown]

def confidentialityAppliesToAct (f : InformationScopeFacts) (t : Tick) : Guard :=
  .all [.check "Gegenstand der Offenbarung oder Ausforschung ist bestimmt" !f.information.isEmpty,
    fact secrecyId "Zu beurteilender Vorgang ist eine Offenbarung oder Ausforschung" (match f.act with
      | .disclose | .investigate => .yes | .other => .no | .unknown => .unknown | .disputed => .disputed),
    fact secrecyId "Die Tatsache ist geeignet, die Annahme und ihre Umstände im gesetzlichen Sinne aufzudecken"
      f.suitableToRevealQualifyingAdoptionOrCircumstances,
    .any [effectiveAdoption f.context t, confidentialityAfterRequiredParentConsent f t, earlyProtectionByCourtOrder f t]]

def bothInformationConsents (f : InformationScopeFacts) : Guard :=
  .all [fact secrecyConsentId "Betroffene Annehmende haben genau diesem Informationsvorgang rechtlich wirksam zugestimmt"
      f.allRelevantAdoptersConsentedToThisAct,
    fact secrecyConsentId "Das Kind hat genau diesem Informationsvorgang rechtlich wirksam zugestimmt" f.childConsentedToThisAct]

def publicInterestException (f : InformationScopeFacts) : Guard :=
  .all [fact publicInterestId "Besondere Gründe des öffentlichen Interesses sind für die zu beurteilende Frage rechtlich festgestellt"
      f.specialPublicInterestReason,
    fact publicInterestId "Gerade dieser Informationsvorgang wird durch solche Gründe rechtlich erfordert"
      f.publicInterestRequiresExactlyThisAct]

def adoptionInformationActProhibited (f : InformationScopeFacts) (t : Tick) : Guard :=
  .all [confidentialityAppliesToAct f t, .deny (bothInformationConsents f), .deny (publicInterestException f)]

private def branch (subject id : String) (sources : List String) (outcome : String) (guard : Guard)
    (eventAt : Option Tick := none) : Branch String := { id, sources, subject, outcome, guard, eventAt }

private def effectiveAt (c : AdoptionContext) : Option Tick := c.procedure.serviceOfPronouncement.occurs.time

def adoptiveStatusBranches (c : AdoptionContext) (t : Tick) : List (Branch String) :=
  [branch c.child "shared-adoptive-child-status" [jointStatusId]
      ("Das Kind erlangt die rechtliche Stellung eines gemeinschaftlichen Kindes von " ++ c.adopter ++ " und " ++ c.secondParent.getD "der weiteren Elternposition" ++ ".")
      (sharedAdoptiveChildStatus c t) (effectiveAt c),
    branch c.child "sole-adoptive-child-status" [soleStatusId] s!"Das Kind erhält die rechtliche Stellung eines Kindes von {c.adopter}."
      (soleAdoptiveChildStatus c t) (effectiveAt c),
    branch c.child "adoption-creates-joint-custody" [custodyId]
      "Die beiden künftigen Elternteile haben in diesem Fall aufgrund der wirksamen Annahme die elterliche Sorge gemeinsam."
      (sharedAdoptiveCustody c t) (effectiveAt c),
    branch c.child "adoption-creates-sole-custody" [custodyId] s!"Die elterliche Sorge steht aufgrund der wirksamen Annahme allein {c.adopter} zu."
      (soleAdoptiveCustody c t) (effectiveAt c)]

def kinshipEffectBranches (f : PriorKinshipFacts) (t : Tick) : List (Branch String) :=
  let subject := f.previousSubject ++ " zu " ++ f.oldRelative
  [branch subject "general-extinction-candidate" [formerKinshipId, stepchildKinshipId]
      "Für den bezeichneten früheren Verwandtschaftslink liegt die allgemeine Erlöschensgrundlage vor."
      (defaultPriorKinshipExtinction f t) (effectiveAt f.context),
    branch subject "prior-kinship-and-derived-rights-end" [formerKinshipId, stepchildKinshipId, closeRelationshipId, deceasedCustodialParentId]
      "Der bezeichnete frühere Verwandtschaftslink und seine Rechte und Pflichten erlöschen im geprüften Bereich. Bereits entstandene Einzelansprüche werden gesondert beurteilt."
      (priorKinshipExtinguished f t) (effectiveAt f.context),
    branch subject "stepchild-maintains-continuing-parent-line" [stepchildKinshipId]
      "Durch die Stiefkindannahme bleibt der andere, nicht dem fortfallenden Elternteil zugeordnete Verwandtschaftslink bestehen."
      (stepchildContinuedLineProtected f t) (effectiveAt f.context),
    branch subject "stepchild-extinction-within-displaced-parent-line" [stepchildKinshipId]
      "Die betrachtete Beziehung betrifft den anderen Elternteil oder dessen Verwandte und fällt damit in den Erlöschensbereich des § 1755 Absatz 2."
      (stepchildRelationshipWithinDisplacedSide f t) (effectiveAt f.context),
    branch subject "close-kinship-or-affinity-preserves-nonparent-link" [closeRelationshipId]
      "Die Ausnahme für Annehmende im zweiten oder dritten Verwandtschafts- oder Schwägerschaftsgrad erhält den bezeichneten Link zu Nichteltern."
      (priorKinshipPreservedByCloseAdoption f t) (effectiveAt f.context),
    branch subject "deceased-custodial-parents-relatives-retain-kinship" [deceasedCustodialParentId]
      "Der bezeichnete Verwandtschaftslink zur Familie des verstorbenen früher Sorgeberechtigten bleibt bestehen."
      (deceasedParentsOtherRelativesProtected f t) (effectiveAt f.context)]

def claimEffectBranches (f : ExistingClaimFacts) (t : Tick) : List (Branch String) :=
  [branch f.claim "accrued-child-claim-preserved" [priorClaimsId]
      "Die Annahme berührt diesen bereits entstandenen Anspruch des angenommenen Kindes nicht."
      (existingClaimPreserved f t) (effectiveAt f.kinship.context),
    branch f.claim "maintenance-excluded-from-accrued-claims-preservation" [maintenanceExceptionId]
      "Die gesetzliche Erhaltung bereits entstandener Ansprüche erfasst den bezeichneten Unterhaltsanspruch nicht."
      (maintenanceOutsidePreservation f t) (effectiveAt f.kinship.context),
    branch f.claim "maintenance-lost-with-terminating-kinship" [maintenanceExceptionId, formerKinshipId]
      "Dieser Unterhaltsanspruch entfällt im Modell mit der konkret erlöschenden früheren Verwandtschaft."
      (maintenanceLostWithPriorKinship f t) (effectiveAt f.kinship.context)]

def birthNameBranches (f : BirthNameFacts) (t : Tick) : List (Branch String) :=
  let picked := (selectedBirthName f.determination).getD "offene Namensbestimmung"
  let primary := f.adoptersName.map (·.display) |>.getD "offener Familienname"
  let common := f.commonMarriedName.map (·.display) |>.getD "offener Ehename"
  [branch f.context.child "sole-adopters-family-name-is-birth-name" [primaryBirthNameId]
      s!"Der Geburtsname des/der Angenommenen lautet {primary}." (birthNameBySoleAdopter f t) (effectiveAt f.context),
    branch f.context.child "common-married-name-is-birth-name" [primaryBirthNameId]
      s!"Der gemeinsame Familienname {common} wird Geburtsname des Kindes." (birthNameBySharedMarriedName f t) (effectiveAt f.context),
    branch f.context.child "sole-adopter-selects-name-components" [partsOfFamilyNameId]
      s!"Die zulässige Auswahl aus dem Familiennamen des Annehmenden führt zum Geburtsnamen {picked}."
      (soleNameComponentsChosen f t) (effectiveAt f.context),
    branch f.context.child "joint-name-determination-form-and-content" [jointNameChoiceId]
      "Die Bestimmung in der gemeinsamen Namensspur ist rechtzeitig und erfüllt deren Anforderungen an Auswahl, Erklärung und Form."
      (jointNameBeforeChildAssent f t) f.determinationBeforeFamilyCourt.occurs.time,
    branch f.context.child "joint-birth-name-validly-chosen" [jointNameChoiceId, childNameJoinId]
      s!"Die Bestimmung unter den Voraussetzungen der gesetzlichen Kindesanschließung führt zum Geburtsnamen {picked}."
      (jointBirthNameValidlyChosen f t) (effectiveAt f.context),
    branch f.context.child "child-must-join-determination-from-age-five" [childNameJoinId]
      "Wegen Vollendung des fünften Lebensjahres bedarf die konkrete Bestimmung der rechtzeitigen Kindesanschließung."
      (.all [jointNameChoiceApplicable f t, ageAtLeast f.childAssent.ageAtDeclaration 5 childNameJoinId
        "Kind hat für die Namensbestimmung fünf Jahre vollendet"]),
    branch f.context.child "joint-birth-name-determination-not-established" [jointNameChoiceId, childNameJoinId]
      "Der im gemeinsamen Zweig erforderliche Nachweis einer wirksamen Geburtsnamensbestimmung ist nachweislich noch nicht erbracht."
      (.all [jointNameChoiceApplicable f t, .deny (jointBirthNameValidlyChosen f t)]),
    branch (if f.furtherChild.isEmpty then "Weiteres gemeinsames Kind" else f.furtherChild)
      "joint-selected-name-governs-further-common-child" [jointNameChoiceId]
      s!"Der bestimmte Geburtsname {picked} gilt ebenso für dieses weitere gemeinsame Kind."
      (jointNameCarriesToFurtherChild f t) f.laterChildBirth.occurs.time]

def nameOrderBranches (f : NameOrderFacts) (t : Tick) : List (Branch String) :=
  let given := if f.request == .addGiven then String.intercalate ", " f.addedGivenNames else f.selectedName
  [branch f.context.child "application-and-required-name-consent-established" [courtNameGatewayId, childNameModeId]
      "Der zugeordnete Antrag und die nach Alter und Geschäftsfähigkeit erforderliche Einwilligung zur Namensänderung liegen vor."
      (nameOrderAtPronouncement f t),
    branch f.context.child "court-may-change-or-add-given-name" [givenNamesId]
      s!"Das Gericht darf im Ausspruch der Annahme die beantragte Änderung oder Beigabe von Vornamen mit der angegebenen Form {given} vornehmen."
      (courtMayAlterGivenName f t),
    branch f.context.child "court-may-prepend-or-append-previous-family-name" [previousNameId]
      s!"Das Gericht darf den bisherigen Familiennamen {f.selectedName} mit dem gesetzlichen neuen Familiennamen verbinden."
      (courtMayPlacePreviousName f t),
    branch f.context.child "court-name-order-issued-with-adoption" [courtNameGatewayId]
      "Die konkrete Namensänderung ist mit dem Ausspruch der Annahme beschlossen und die Annahme ist wirksam geworden."
      (qualifyingNameOrderIssued f t) (effectiveAt f.context)]

def specialNameBranches (f : SpecialNameFacts) (t : Tick) : List (Branch String) :=
  [branch f.context.child "corresponding-gender-adaptation" [specialNameId]
      "Die gesetzlich qualifizierte Namensanpassung nach § 1617f ist im Annahmefall entsprechend belegt."
      (specialAdoptiveNameRoute f .genderAdaptation t),
    branch f.context.child "corresponding-frisian-name" [specialNameId]
      "Der gesetzlich qualifizierte Namenszweig der friesischen Tradition nach § 1617g ist im Annahmefall entsprechend belegt."
      (specialAdoptiveNameRoute f .frisianTradition t),
    branch f.context.child "corresponding-danish-name" [specialNameId]
      "Der gesetzlich qualifizierte Namenszweig der dänischen Minderheit nach § 1617h ist im Annahmefall entsprechend belegt."
      (specialAdoptiveNameRoute f .danishMinority t)]

def informationBranches (f : InformationScopeFacts) (t : Tick) : List (Branch String) :=
  [branch f.information "adoption-information-act-prohibited" [secrecyId, secrecyConsentId, publicInterestId]
      "Diese Offenbarung oder Ausforschung ist nach § 1758 untersagt."
      (adoptionInformationActProhibited f t),
    branch f.information "information-consents-remove-specific-prohibition" [secrecyConsentId]
      "Die nach § 1758 erforderlichen Zustimmungen zu diesem Vorgang sind belegt."
      (.all [confidentialityAppliesToAct f t, bothInformationConsents f]),
    branch f.information "public-interest-removes-specific-prohibition" [publicInterestId]
      "Das gesetzlich besonders qualifizierte öffentliche Interesse trägt die Ausnahme für diesen Vorgang."
      (.all [confidentialityAppliesToAct f t, publicInterestException f]),
    branch f.information "early-confidentiality-by-parental-consent" [preAdoptionConsentId]
      "Mit der hierfür nach § 1747 erforderlichen wirksamen Einwilligung greift der Schutz entsprechend bereits im Vorfeld."
      (confidentialityAfterRequiredParentConsent f t) f.requiredParentalConsentGiven.occurs.time,
    branch f.information "court-may-order-early-confidentiality" [preAdoptionOrderId]
      "Der rechtlich zugeordnete Ersetzungsantrag eröffnet dem Familiengericht die Anordnung des vorgezogenen Schutzes."
      (courtMayOrderEarlyProtection f t) f.applicationToReplaceParentalConsent.occurs.time,
    branch f.information "early-confidentiality-in-force-by-court-order" [preAdoptionOrderId]
      "Die wirksame gerichtliche Anordnung begründet den vorgezogenen Schutz."
      (earlyProtectionByCourtOrder f t) f.protectionOrderedByCourt.occurs.time]

private def verifiedAct (t : Tick) : RelatedAct := ⟨Event.known t, .yes⟩
private def absentAct : RelatedAct := ⟨{ occurred := .no }, .no⟩

private def adopted : AdoptionContext := {
  child := "K", adopter := "A", subjectToMinorAdoptionRules := .yes, form := .otherSoleAdoption,
  procedure := {
    courtPronouncement := verifiedAct 20, serviceOfPronouncement := verifiedAct 25,
    adopterDied := absentAct, serviceRecipient := .adopter } }

private def joint : AdoptionContext :=
  { adopted with form := .adoptionBySpouses, secondParent := some "B" }

private def continuedParent : AdoptionContext :=
  { joint with form := .adoptionOfSpousesChild }

private def partnerChild : AdoptionContext :=
  { joint with form := .adoptionOfPartnersChild, partnerChildCaseQualifiesUnder1766a := .yes }

private def oldKin : PriorKinshipFacts := {
  context := adopted, previousSubject := "K", oldRelative := "R", subjectRole := .adoptee, relationship := .otherRelative,
  legallyEstablishedPriorLink := .yes, priorLine := .anotherLegalLink, proximityOfProspectiveAdopters := .noKinshipOrAffinity,
  proximityVerifiedForActualAdoptersAndChild := .yes, displacedParentHadCustody := .no, displacedParentDied := absentAct }

private def formerLine : PriorKinshipFacts :=
  { oldKin with context := continuedParent, priorLine := .displacedParentSide }

private def retainedLine : PriorKinshipFacts :=
  { formerLine with priorLine := .continuingParentsSide }

private def deceasedParent : PriorKinshipFacts :=
  { formerLine with displacedParentHadCustody := .yes, displacedParentDied := verifiedAct 17 }

private def relativeClaim : ExistingClaimFacts := {
  kinship := oldKin, claim := "Anspruch K1", heldByThisAdoptee := .yes,
  arose := verifiedAct 19, derivesFromThisPriorKinship := .yes, kind := .orphanBenefit }

private def soleNames : BirthNameFacts := {
  context := adopted, adoptersName := some ⟨"Nord-West", ["Nord", "West"]⟩,
  namesLegallyRelevantToExactAct := .yes, determination := .none, determinationBeforeFamilyCourt := absentAct,
  afterCertificationOfBirth := .yes, declarationPubliclyCertified := .yes, childAssent := { ageAtDeclaration := some 4 } }

private def ownSelectedNames : BirthNameFacts := {
  soleNames with
  determination := .chooseFrom .adopter ["West"] "West",
  determinationBeforeFamilyCourt := verifiedAct 15, soleAdopterDeclared := .yes }

private def commonNames : BirthNameFacts := {
  soleNames with context := joint, commonMarriedNameExists := .yes, commonMarriedName := some ⟨"Hain", ["Hain"]⟩ }

private def commonWithoutMarriedName : BirthNameFacts := {
  soleNames with
  context := joint, secondParentsName := some ⟨"Ost", ["Ost"]⟩, commonMarriedNameExists := .no,
  determination := .chooseDouble .adopter "West" "Ost" .no, determinationBeforeFamilyCourt := verifiedAct 14,
  bothAffectedParentsDeclared := .yes, furtherChild := "J", furtherChildIsTheirJointChild := .yes,
  laterChildBirth := verifiedAct 30 }

private def childAgrees : NameAssent := {
  ageAtDeclaration := some 5, capacity := .incapable, actor := .legalRepresentative,
  otherDeclarationModeLegallyEstablished := .yes, publiclyCertified := .yes, beforeFamilyCourt := verifiedAct 16 }

private def fourteenAgrees : NameAssent := {
  ageAtDeclaration := some 14, capacity := .limited, actor := .person, legalRepresentativeApproved := .yes,
  beforeFamilyCourt := verifiedAct 16 }

private def nameOrder : NameOrderFacts := {
  context := adopted, request := .addGiven, addedGivenNames := ["Ari", "Jona"], appliedByAdopter := verifiedAct 11,
  consent := {
    childAge := some 10, childCapacity := .limited, representativeRole := .guardian,
    representativeHasAuthorityForExactName := .yes, representativeDeclared := verifiedAct 14,
    representativeRefused := absentAct, qualifyingCourtReplacement := absentAct },
  givesChildWelfareBenefit := .yes, importantReasonsMakeNecessaryForChildWelfare := .no,
  concernsExactlyPreviousFamilyName := .no, courtModificationOrder := verifiedAct 20 }

private def nameOrderWithReplacement : NameOrderFacts := {
  nameOrder with consent := {
    nameOrder.consent with
    representativeDeclared := absentAct, representativeRefused := verifiedAct 14,
    refusalHadSufficientReason := .no, qualifyingCourtReplacement := verifiedAct 18 } }

private def retainName : NameOrderFacts := {
  nameOrder with
  request := .appendPreviousFamilyName, selectedName := "Pappel",
  concernsExactlyPreviousFamilyName := .yes, importantReasonsMakeNecessaryForChildWelfare := .yes }

private def special : SpecialNameFacts := {
  context := adopted, route := .genderAdaptation, requestedName := "Bezeichnung X", qualifyingMembershipOrNameOrigin := .yes,
  qualifiedNameFormationForSelectedRoute := .yes, applicableAuthorityConsentFormAndTimingLegallyVerified := .yes }

private def classified : InformationScopeFacts := {
  context := adopted, information := "Tatsache T", act := .disclose,
  suitableToRevealQualifyingAdoptionOrCircumstances := .yes, requiredParentalConsentGiven := absentAct,
  parentalConsentsStillQualifiedForThisProtection := .no, applicationToReplaceParentalConsent := absentAct,
  protectionOrderedByCourt := absentAct, protectionOrderStillInForce := .no,
  allRelevantAdoptersConsentedToThisAct := .no, childConsentedToThisAct := .no, specialPublicInterestReason := .no,
  publicInterestRequiresExactlyThisAct := .no }

private def consented : InformationScopeFacts := {
  classified with allRelevantAdoptersConsentedToThisAct := .yes, childConsentedToThisAct := .yes }

private def preConsented : InformationScopeFacts := {
  classified with requiredParentalConsentGiven := verifiedAct 13, parentalConsentsStillQualifiedForThisProtection := .yes }

private def earlyOrder : InformationScopeFacts := {
  classified with
  applicationToReplaceParentalConsent := verifiedAct 14,
  protectionOrderedByCourt := verifiedAct 16, protectionOrderStillInForce := .yes, act := .investigate }

private def yes (g : Guard) : Prop := g.established true = true
private def no (g : Guard) : Prop := g.established false = true
private def openQuestion (g : Guard) : Prop := g.established true = false ∧ g.established false = false
private instance (g : Guard) : Decidable (yes g) := inferInstanceAs (Decidable (g.established true = true))
private instance (g : Guard) : Decidable (no g) := inferInstanceAs (Decidable (g.established false = true))
private instance (g : Guard) : Decidable (openQuestion g) :=
  inferInstanceAs (Decidable (g.established true = false ∧ g.established false = false))

theorem statusSubjectAndEffectiveTime :
    no (sharedAdoptiveChildStatus joint 24) ∧
    yes (sharedAdoptiveChildStatus joint 25) ∧
    yes (sharedAdoptiveCustody joint 25) ∧
    yes (sharedAdoptiveChildStatus continuedParent 25) ∧
    no (soleAdoptiveCustody continuedParent 25) ∧
    yes (soleAdoptiveChildStatus adopted 25) ∧
    yes (soleAdoptiveCustody adopted 25) ∧
    no (soleAdoptiveChildStatus { adopted with subjectToMinorAdoptionRules := .no } 25) ∧
    openQuestion (soleAdoptiveChildStatus { adopted with subjectToMinorAdoptionRules := .unknown } 25) ∧
    no (sharedAdoptiveCustody adopted 25) ∧
    yes (sharedAdoptiveChildStatus partnerChild 25) ∧
    openQuestion (sharedAdoptiveChildStatus { partnerChild with partnerChildCaseQualifiesUnder1766a := .unknown } 25) := by decide

theorem extinctLinksAndBothStatutoryPreservations :
    yes (priorKinshipExtinguished oldKin 25) ∧
    yes (priorKinshipExtinguished { oldKin with
      subjectRole := .descendant, previousSubject := "D", descendantOfThisAdoptee := .yes } 25) ∧
    no (priorKinshipExtinguished { oldKin with
      subjectRole := .descendant, previousSubject := "D", descendantOfThisAdoptee := .no } 25) ∧
    yes (stepchildRelationshipWithinDisplacedSide formerLine 25) ∧
    yes (priorKinshipExtinguished formerLine 25) ∧
    yes (stepchildContinuedLineProtected retainedLine 25) ∧
    no (priorKinshipExtinguished retainedLine 25) ∧
    yes (priorKinshipPreservedByCloseAdoption { oldKin with proximityOfProspectiveAdopters := .related 2 } 25) ∧
    yes (priorKinshipPreservedByCloseAdoption { oldKin with proximityOfProspectiveAdopters := .byAffinity 3 } 25) ∧
    yes (priorKinshipExtinguished { oldKin with proximityOfProspectiveAdopters := .related 4 } 25) ∧
    openQuestion (priorKinshipExtinguished { oldKin with proximityOfProspectiveAdopters := .unknown } 25) ∧
    yes (priorKinshipExtinguished { oldKin with
      relationship := .parentOfAdoptee, proximityOfProspectiveAdopters := .related 3 } 25) ∧
    yes (deceasedParentsOtherRelativesProtected deceasedParent 25) ∧
    no (priorKinshipExtinguished deceasedParent 25) ∧
    yes (priorKinshipExtinguished { deceasedParent with displacedParentHadCustody := .no } 25) ∧
    yes (priorKinshipExtinguished { deceasedParent with displacedParentDied := verifiedAct 26 } 27) := by decide

theorem existingRightsAreNotOneUndifferentiatedLink :
    yes (priorKinshipExtinguished relativeClaim.kinship 25) ∧
    yes (existingClaimPreserved relativeClaim 25) ∧
    no (existingClaimPreserved { relativeClaim with arose := verifiedAct 26 } 27) ∧
    no (existingClaimPreserved { relativeClaim with kind := .maintenance } 25) ∧
    yes (maintenanceOutsidePreservation { relativeClaim with kind := .maintenance, kinship := retainedLine } 25) ∧
    no (maintenanceLostWithPriorKinship { relativeClaim with kind := .maintenance, kinship := retainedLine } 25) ∧
    yes (maintenanceLostWithPriorKinship { relativeClaim with kind := .maintenance } 25) ∧
    openQuestion (existingClaimPreserved { relativeClaim with kind := .unknown } 25) := by decide

theorem familyNamesUseOnlyTheOperativeStatutoryRoutes :
    yes (birthNameBySoleAdopter soleNames 25) ∧
    yes (soleNameComponentsChosen ownSelectedNames 25) ∧
    no (birthNameBySoleAdopter ownSelectedNames 25) ∧
    no (soleNameComponentsChosen { ownSelectedNames with declarationPubliclyCertified := .no } 25) ∧
    yes (birthNameBySharedMarriedName commonNames 25) ∧
    yes (jointBirthNameValidlyChosen commonWithoutMarriedName 25) ∧
    selectedBirthName commonWithoutMarriedName.determination = some "West-Ost" ∧
    selectedBirthName (.chooseDouble .secondParent "West" "Ost" .yes) = some "Ost West" ∧
    no (jointBirthNameValidlyChosen { commonWithoutMarriedName with
      determination := .chooseDouble .adopter "Nord-West" "Ost" .no } 25) ∧
    no (jointBirthNameValidlyChosen { commonWithoutMarriedName with determination := .none } 25) ∧
    no (birthNameBySharedMarriedName commonWithoutMarriedName 25) ∧
    yes (jointNameCarriesToFurtherChild commonWithoutMarriedName 30) ∧
    no (jointNameCarriesToFurtherChild { commonWithoutMarriedName with laterChildBirth := verifiedAct 18 } 30) := by decide

theorem childAssentAndPronouncementAreSeparateNameConditions :
    yes (jointBirthNameValidlyChosen { commonWithoutMarriedName with childAssent := childAgrees } 25) ∧
    no (jointBirthNameValidlyChosen { commonWithoutMarriedName with
      childAssent := { childAgrees with beforeFamilyCourt := absentAct } } 25) ∧
    no (jointBirthNameValidlyChosen { commonWithoutMarriedName with
      childAssent := { childAgrees with beforeFamilyCourt := verifiedAct 22 } } 25) ∧
    yes (jointBirthNameValidlyChosen { commonWithoutMarriedName with childAssent := fourteenAgrees } 25) ∧
    no (jointBirthNameValidlyChosen { commonWithoutMarriedName with childAssent := {
      fourteenAgrees with legalRepresentativeApproved := .no, otherDeclarationModeLegallyEstablished := .yes } } 25) ∧
    no (jointBirthNameValidlyChosen { commonWithoutMarriedName with childAssent := {
      fourteenAgrees with actor := .legalRepresentative, otherDeclarationModeLegallyEstablished := .yes } } 25) ∧
    openQuestion (jointBirthNameValidlyChosen { commonWithoutMarriedName with childAssent := {} } 25) ∧
    no (soleNameComponentsChosen { ownSelectedNames with childAssent := { childAgrees with publiclyCertified := .no } } 25) := by decide

theorem courtNameChangesRespectConsentAndDegreeOfChildWelfare :
    yes (courtMayAlterGivenName nameOrder 20) ∧
    no (courtMayAlterGivenName { nameOrder with addedGivenNames := [] } 20) ∧
    yes (courtMayAlterGivenName { nameOrder with request := .replaceGiven, selectedName := "Ari" } 20) ∧
    yes (courtMayAlterGivenName nameOrderWithReplacement 20) ∧
    no (courtMayAlterGivenName { nameOrderWithReplacement with consent := {
      nameOrderWithReplacement.consent with representativeRole := .parents } } 20) ∧
    no (courtMayAlterGivenName { nameOrderWithReplacement with consent := {
      nameOrderWithReplacement.consent with refusalHadSufficientReason := .yes } } 20) ∧
    no (courtMayAlterGivenName { nameOrderWithReplacement with consent := {
      nameOrderWithReplacement.consent with representativeHasAuthorityForExactName := .no } } 20) ∧
    openQuestion (courtMayAlterGivenName { nameOrderWithReplacement with consent := {
      nameOrderWithReplacement.consent with representativeRefused := verifiedAct 19 } } 20) ∧
    openQuestion (qualifyingNameOrderIssued { nameOrderWithReplacement with consent := {
      nameOrderWithReplacement.consent with representativeRefused := verifiedAct 18 } } 25) ∧
    yes (courtMayPlacePreviousName retainName 20) ∧
    no (courtMayPlacePreviousName { retainName with importantReasonsMakeNecessaryForChildWelfare := .no } 20) ∧
    no (qualifyingNameOrderIssued nameOrder 24) ∧
    yes (qualifyingNameOrderIssued nameOrder 25) ∧
    no (qualifyingNameOrderIssued { nameOrder with courtModificationOrder := verifiedAct 22 } 25) := by decide

theorem specialNameReferencesEachRequireTheQualifiedCase :
    yes (specialAdoptiveNameRoute special .genderAdaptation 25) ∧
    yes (specialAdoptiveNameRoute { special with route := .frisianTradition } .frisianTradition 25) ∧
    yes (specialAdoptiveNameRoute { special with route := .danishMinority } .danishMinority 25) ∧
    no (specialAdoptiveNameRoute special .danishMinority 25) ∧
    no (specialAdoptiveNameRoute { special with route := .other } .other 25) ∧
    openQuestion (specialAdoptiveNameRoute { special with
      applicableAuthorityConsentFormAndTimingLegallyVerified := .unknown } .genderAdaptation 25) := by decide

theorem disclosureAndInvestigationProtectionRequiresScopeAndPreservesExceptions :
    yes (adoptionInformationActProhibited classified 25) ∧
    yes (adoptionInformationActProhibited { classified with act := .investigate } 25) ∧
    no (adoptionInformationActProhibited { classified with suitableToRevealQualifyingAdoptionOrCircumstances := .no } 25) ∧
    yes (adoptionInformationActProhibited { classified with allRelevantAdoptersConsentedToThisAct := .yes } 25) ∧
    no (adoptionInformationActProhibited consented 25) ∧
    openQuestion (adoptionInformationActProhibited { consented with childConsentedToThisAct := .unknown } 25) ∧
    no (adoptionInformationActProhibited { classified with
      specialPublicInterestReason := .yes, publicInterestRequiresExactlyThisAct := .yes } 25) ∧
    yes (adoptionInformationActProhibited { classified with
      specialPublicInterestReason := .yes, publicInterestRequiresExactlyThisAct := .no } 25) := by decide

theorem confidentialityBeforeAdoptionDistinguishesConsentPetitionAndOrder :
    no (adoptionInformationActProhibited classified 20) ∧
    yes (adoptionInformationActProhibited preConsented 20) ∧
    yes (courtMayOrderEarlyProtection earlyOrder 14) ∧
    no (adoptionInformationActProhibited earlyOrder 15) ∧
    yes (adoptionInformationActProhibited earlyOrder 16) ∧
    openQuestion (adoptionInformationActProhibited { earlyOrder with protectionOrderedByCourt := verifiedAct 12 } 20) := by decide

private def demo (id description : String) (t : Tick) (findings : List (Branch String)) : PackageCase :=
  { id := "ANNAHME-FOLGEN-" ++ id, description, asOf := some t, findings }

private def relativeDemo (id description : String) (f : PriorKinshipFacts) (t : Tick := 25) : PackageCase :=
  demo id description t (kinshipEffectBranches f t)

private def birthNameDemo (id description : String) (f : BirthNameFacts) (t : Tick := 25) : PackageCase :=
  demo id description t (birthNameBranches f t)

private def nameOrderDemo (id description : String) (f : NameOrderFacts) (t : Tick := 25) : PackageCase :=
  demo id description t (nameOrderBranches f t)

private def secretDemo (id description : String) (f : InformationScopeFacts) (t : Tick := 25) : PackageCase :=
  demo id description t (informationBranches f t)

def cases : List PackageCase := [
  demo "STATUS-BEFORE-SERVICE" "Das Ehepaar hat K angenommen. Der Beschluss ist bei t=20 ausgesprochen und wird bei t=25 wirksam zugestellt." 24
    (adoptiveStatusBranches joint 24),
  demo "STATUS-JOINT-SPOUSES" "Die gemeinschaftliche Annahme durch A und B wird mit der Zustellung bei t=25 wirksam." 25
    (adoptiveStatusBranches joint 25),
  demo "STATUS-SPOUSES-CHILD" "Der bei t=25 wirksame Beschluss nimmt das rechtliche Kind des anderen Ehegatten an." 25
    (adoptiveStatusBranches continuedParent 25),
  demo "STATUS-SOLE" "Die wirksame Einzelannahme gehört nicht zu einem Stiefkindfall." 25
    (adoptiveStatusBranches adopted 25),
  { (demo "STATUS-ADULT-SCOPE" "Die Annahme fällt ausdrücklich in die Volljährigenannahme." 25
      (adoptiveStatusBranches { adopted with subjectToMinorAdoptionRules := .no } 25)) with
    issues := ["Für die Rechtsfolgen dieser Volljährigenannahme müssen die §§ 1767 ff. gesondert geprüft werden."] },
  demo "STATUS-AGE-SCOPE-OPEN" "Ob diese Entscheidung rechtlich unter den Abschnitt der Minderjährigenannahme fällt, ist im Fall offen." 25
    (adoptiveStatusBranches { adopted with subjectToMinorAdoptionRules := .unknown } 25),
  demo "STATUS-QUALIFIED-PARTNER" "Der Partnerkindfall ist für diese Annahme rechtlich nach § 1766a qualifiziert." 25
    (adoptiveStatusBranches partnerChild 25),
  demo "STATUS-PARTNER-OPEN" "Ob im konkreten Partnerkindfall die Voraussetzungen des § 1766a greifen, ist offen." 25
    (adoptiveStatusBranches { partnerChild with partnerChildCaseQualifiesUnder1766a := .unknown } 25),
  relativeDemo "KINSHIP-GENERAL" "Mit wirksamer Einzelannahme fällt der belegte bisherige Verwandtschaftslink des Kindes fort." oldKin,
  relativeDemo "KINSHIP-DESCENDANT" "Der andere Gegenstand betrifft den Link eines festgestellten Abkömmlings von K zum früheren Verwandten R."
    { oldKin with previousSubject := "D", subjectRole := .descendant, descendantOfThisAdoptee := .yes },
  relativeDemo "KINSHIP-STEP-DISPLACED" "Bei Stiefkindannahme betrifft der bisherige Verwandtschaftslink gerade die Seite des anderen Elternteils." formerLine,
  relativeDemo "KINSHIP-STEP-CONTINUING" "Bei Stiefkindannahme betrifft der bisherige Verwandtschaftslink die Seite des Ehegatten, dessen Kind angenommen wird." retainedLine,
  relativeDemo "KINSHIP-SECOND-DEGREE" "Die Annehmenden sind mit K zweiten Grades verwandt. Der bezeichnete frühere Verwandte ist kein Elternteil."
    { oldKin with proximityOfProspectiveAdopters := .related 2 },
  relativeDemo "KINSHIP-THIRD-AFFINITY" "Die Annehmenden sind mit K dritten Grades verschwägert. Der bezeichnete Verwandte ist kein Elternteil."
    { oldKin with proximityOfProspectiveAdopters := .byAffinity 3 },
  relativeDemo "KINSHIP-FOURTH-DEGREE" "Belegt ist Verwandtschaft vierten Grades. Die Ausnahme für den zweiten oder dritten Grad greift dadurch nicht."
    { oldKin with proximityOfProspectiveAdopters := .related 4 },
  relativeDemo "KINSHIP-CLOSE-OPEN" "Der Grad der maßgeblichen Beziehung ist rechtlich noch nicht bestimmt."
    { oldKin with proximityOfProspectiveAdopters := .unknown },
  relativeDemo "KINSHIP-PARENT-DESPITE-CLOSE" "Das konkret betroffene Verwandtschaftsverhältnis besteht zu einem Elternteil. Der Annehmende ist dritten Grades verwandt."
    { oldKin with relationship := .parentOfAdoptee, oldRelative := "P", proximityOfProspectiveAdopters := .related 3 },
  relativeDemo "KINSHIP-DECEASED-PARENT" "Bei wirksamer Stiefkindannahme war der andere, ehemals sorgeberechtigte Elternteil verstorben. Der Link betrifft dessen Verwandte." deceasedParent,
  relativeDemo "KINSHIP-DECEASED-NO-CUSTODY" "Der andere Elternteil war bei der Stiefkindannahme verstorben, hatte aber keine elterliche Sorge."
    { deceasedParent with displacedParentHadCustody := .no },
  relativeDemo "KINSHIP-DEATH-AFTER-ADOPTION" "Der andere Elternteil war bei Wirksamwerden der Stiefkindannahme bei t=25 am Leben und verstarb erst bei t=26."
    { deceasedParent with displacedParentDied := verifiedAct 26 } 27,
  demo "CLAIM-EARLIER-BENEFIT" "Das Kind hat bereits bei t=19 einen Anspruch auf Waisengeld erworben. Die bisherige Verwandtschaft zu R erlischt bei t=25." 25
    (kinshipEffectBranches oldKin 25 ++ claimEffectBranches relativeClaim 25),
  demo "CLAIM-LATER-BENEFIT" "Der angebotene Beleg datiert die Anspruchsentstehung auf t=26 nach wirksamer Annahme." 27
    (claimEffectBranches { relativeClaim with arose := verifiedAct 26 } 27),
  demo "CLAIM-MAINTENANCE-EXTINGUISHED" "Der frühere Unterhaltsanspruch leitet sich aus einer mit der Annahme erlöschenden Verwandtschaft her." 25
    (claimEffectBranches { relativeClaim with kind := .maintenance } 25),
  demo "CLAIM-MAINTENANCE-CONTINUING-LINE" "Die Ausnahme für bereits entstandene Ansprüche greift nicht. Dieser Unterhaltsanspruch stammt aber von der fortbestehenden Linie." 25
    (claimEffectBranches { relativeClaim with kind := .maintenance, kinship := retainedLine } 25),
  demo "CLAIM-KIND-OPEN" "Der Anspruch entstand belegtermaßen vor der Annahme. Ob es sich um Unterhalt handelt, bleibt offen." 25
    (claimEffectBranches { relativeClaim with kind := .unknown } 25),
  birthNameDemo "NAME-SOLE-DEFAULT" "Die Einzelannahme führt zum Familiennamen des Annehmenden. Eine abweichende Auswahl wurde nicht erklärt." soleNames,
  birthNameDemo "NAME-SOLE-SUBSET" "Bei mehrteiligem Familiennamen wählt der Annehmende den Bestandteil West vor dem Ausspruch formgerecht aus." ownSelectedNames,
  birthNameDemo "NAME-SOLE-PUBLIC-FORM-MISSING" "Die Auswahl wurde nach der Beurkundung der Geburt erklärt und ist nicht öffentlich beglaubigt."
    { ownSelectedNames with declarationPubliclyCertified := .no },
  birthNameDemo "NAME-SOLE-CHILD-CERTIFICATION" "Das fünfjährige Kind stimmt in zulässigem Modus zu. Für diese entsprechende Anwendung fehlt die verlangte öffentliche Beglaubigung."
    { ownSelectedNames with childAssent := { childAgrees with publiclyCertified := .no } },
  birthNameDemo "NAME-COMMON-MARRIED" "Der gemeinsame Ehename der Annehmenden lautet Hain." commonNames,
  birthNameDemo "NAME-DOUBLE-WITH-HYPHEN" "Die gemeinsam sorgeberechtigte Familie führt keinen Ehenamen. Die Erklärenden wählen zwei zulässige Bestandteile mit Bindestrich." commonWithoutMarriedName,
  birthNameDemo "NAME-DOUBLE-WITHOUT-HYPHEN" "Der Teil des anderen Elternteils soll zuerst geführt werden. Beide Eltern haben die nach dem Gesetz mögliche Verbindung ohne Bindestrich bestimmt."
    { commonWithoutMarriedName with determination := .chooseDouble .secondParent "West" "Ost" .yes },
  birthNameDemo "NAME-DOUBLE-TOO-MANY-COMPONENTS" "Aus dem mehrteiligen Namen des Annehmenden wurde für die Doppelbildung der ganze Name gewählt."
    { commonWithoutMarriedName with determination := .chooseDouble .adopter "Nord-West" "Ost" .no },
  birthNameDemo "NAME-JOINT-SELECTION-REQUIRED" "Das Ehepaar hat keinen Ehenamen und keine Namensbestimmung abgegeben."
    { commonWithoutMarriedName with determination := .none },
  birthNameDemo "NAME-FURTHER-CHILD" "Ein weiteres gemeinsames Kind dieser Eltern wird bei t=30 geboren. Die frühere Namensbestimmung liegt vor."
    commonWithoutMarriedName 30,
  birthNameDemo "NAME-CHILD-FIVE-ASSENTS" "Das fünfjährige Kind schließt sich der Namensbestimmung in der nachgewiesenen Erklärungsform vor dem Ausspruch an."
    { commonWithoutMarriedName with childAssent := childAgrees },
  birthNameDemo "NAME-CHILD-FIVE-MISSING" "Das Kind ist bereits fünf Jahre alt. Eine Anschließung fehlt ausdrücklich."
    { commonWithoutMarriedName with childAssent := { childAgrees with beforeFamilyCourt := absentAct } },
  birthNameDemo "NAME-CHILD-ASSENT-TOO-LATE" "Die Anschließung geht bei t=22 nach Ausspruch bei t=20 ein. Zustellung der Annahme erfolgt erst bei t=25."
    { commonWithoutMarriedName with childAssent := { childAgrees with beforeFamilyCourt := verifiedAct 22 } },
  birthNameDemo "NAME-CHILD-FOURTEEN-PERSONAL" "Ein beschränkt geschäftsfähiges vierzehnjähriges Kind schließt sich persönlich mit Vertreterzustimmung an."
    { commonWithoutMarriedName with childAssent := fourteenAgrees },
  birthNameDemo "NAME-CHILD-FOURTEEN-APPROVAL-MISSING" "Das beschränkt geschäftsfähige vierzehnjährige Kind schließt sich persönlich an. Sein gesetzlicher Vertreter hat nicht zugestimmt."
    { commonWithoutMarriedName with childAssent := { fourteenAgrees with legalRepresentativeApproved := .no } },
  birthNameDemo "NAME-CHILD-AGE-OPEN" "Das rechtlich maßgebliche Alter für die Kindesanschließung ist offen."
    { commonWithoutMarriedName with childAssent := {} },
  nameOrderDemo "NAME-COURT-GIVEN-MULTIPLE" "Der auf zwei neue Vornamen bezogene Antrag und die Einwilligung liegen vor. Die Ergänzung ist dem Kindeswohl entsprechend beurteilt und mit dem Ausspruch beschlossen." nameOrder,
  nameOrderDemo "NAME-COURT-GIVEN-CHANGE" "Ein vorhandener Vorname soll mit gerichtlichem Ausspruch geändert werden."
    { nameOrder with request := .replaceGiven, selectedName := "Ari" },
  nameOrderDemo "NAME-COURT-PRIOR-FAMILY" "Gerichtlich festgestellt sind schwerwiegende, zum Kindeswohl eine Anfügung des bisherigen Familiennamens erfordernde Gründe." retainName,
  nameOrderDemo "NAME-COURT-PRIOR-FAMILY-WEIGHT" "Für die Anfügung des bisherigen Namens ist die besondere Erforderlichkeit zum Kindeswohl ausdrücklich verneint."
    { retainName with importantReasonsMakeNecessaryForChildWelfare := .no },
  nameOrderDemo "NAME-COURT-REPLACED-ASSENT" "Der zuständige Vormund verweigert ohne triftigen Grund. Die gerichtlich ersetzte Erklärung ist dem Antrag zugeordnet." nameOrderWithReplacement,
  nameOrderDemo "NAME-COURT-REPLACEMENT-BEFORE-REFUSAL" "Die Akte ordnet eine Verweigerung bei t=19 einer bereits bei t=18 wirksamen Ersetzung zu."
    { nameOrderWithReplacement with consent := {
      nameOrderWithReplacement.consent with representativeRefused := verifiedAct 19 } },
  nameOrderDemo "NAME-COURT-REPLACEMENT-ORDER-OPEN" "Verweigerung und wirksame Ersetzung sind mit t=18 erfasst. Ihre genaue Reihenfolge bleibt offen."
    { nameOrderWithReplacement with consent := {
      nameOrderWithReplacement.consent with representativeRefused := verifiedAct 18 } },
  nameOrderDemo "NAME-COURT-DIFFERENT-DATE" "Die isolierte Namensentscheidung datiert auf t=22 und ist damit nicht mit dem Adoptionsausspruch bei t=20 ergangen."
    { nameOrder with courtModificationOrder := verifiedAct 22 },
  demo "NAME-SPECIAL-GENDER" "Die entsprechende Einordnung und die Voraussetzungen der konkret gewählten Namensanpassung sind rechtlich festgestellt." 25
    (specialNameBranches special 25),
  demo "NAME-SPECIAL-FRISIAN" "Für diesen Namensantrag ist der besondere Tatbestand der friesischen Tradition rechtlich belegt." 25
    (specialNameBranches { special with route := .frisianTradition } 25),
  demo "NAME-SPECIAL-DANISH" "Für diesen Namensantrag ist der besondere Tatbestand der dänischen Minderheit rechtlich belegt." 25
    (specialNameBranches { special with route := .danishMinority } 25),
  demo "NAME-SPECIAL-OPEN" "Herkunft und gewählte Namensform sind festgestellt. Zur rechtlich erforderlichen Zustimmung oder Form liegt keine vollständige Feststellung vor." 25
    (specialNameBranches { special with applicableAuthorityConsentFormAndTimingLegallyVerified := .unknown } 25),
  secretDemo "SECRECY-DISCLOSURE" "Eine Tatsache zur wirksamen Annahme und ihren Umständen soll offengelegt werden. Zustimmungen und besondere öffentliche Gründe sind ausdrücklich verneint." classified,
  secretDemo "SECRECY-INVESTIGATION" "Der geprüfte Vorgang wäre eine Ausforschung der qualifizierten Tatsache."
    { classified with act := .investigate },
  secretDemo "SECRECY-NEUTRAL-FACT" "Die Tatsache ist ausdrücklich ungeeignet, die Annahme im gesetzlichen Sinne aufzudecken."
    { classified with suitableToRevealQualifyingAdoptionOrCircumstances := .no },
  secretDemo "SECRECY-ONE-CONSENT" "Nur die Annehmenden haben ihre Zustimmung gegeben. Die Zustimmung des Kindes fehlt ausdrücklich."
    { classified with allRelevantAdoptersConsentedToThisAct := .yes },
  secretDemo "SECRECY-BOTH-CONSENTS" "Die Annehmenden und das Kind haben gerade der bezeichneten Offenbarung wirksam zugestimmt." consented,
  secretDemo "SECRECY-CONSENT-OPEN" "Zustimmung der Annehmenden liegt vor. Die Zustimmung des Kindes ist offen."
    { consented with childConsentedToThisAct := .unknown },
  secretDemo "SECRECY-PUBLIC-INTEREST" "Besondere Gründe des öffentlichen Interesses erfordern genau die zu prüfende Offenbarung."
    { classified with specialPublicInterestReason := .yes, publicInterestRequiresExactlyThisAct := .yes },
  secretDemo "SECRECY-PUBLIC-INTEREST-INSUFFICIENT" "Die besonderen Gründe des öffentlichen Interesses sind festgestellt. Sie erfordern diese konkrete Offenbarung nicht."
    { classified with specialPublicInterestReason := .yes, publicInterestRequiresExactlyThisAct := .no },
  secretDemo "SECRECY-PRECONSENT" "Die notwendige Elterneinwilligung ist seit t=13 wirksam erteilt. Die Adoption ist noch nicht wirksam." preConsented 20,
  secretDemo "SECRECY-ORDER-PENDING" "Der Ersetzungsantrag liegt vor. Die gerichtliche Geheimschutzanordnung wird erst bei t=16 wirksam." earlyOrder 15,
  secretDemo "SECRECY-ORDER-OPERATIVE" "Für die Annahme liegt eine seit t=16 wirksame gerichtliche Geheimschutzanordnung vor." earlyOrder 16,
  secretDemo "SECRECY-ORDER-REVERSED-HISTORY" "Die Akte ordnet eine bei t=12 erlassene Schutzanordnung einem erst bei t=14 gestellten Ersetzungsantrag zu."
    { earlyOrder with protectionOrderedByCourt := verifiedAct 12 } 20]

def package : Package :=
  ⟨"adoption-status-and-name", "Rechtsstellung, Verwandtschaft, Name und Schutz von Annahmeinformationen (§§ 1754–1758 BGB)", cases⟩

end GermanLegalLean.BGB.AdoptionStatusAndName
