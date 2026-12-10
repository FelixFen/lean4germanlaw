import GermanLegalLean.Statutes.BGB.SuretyAgreement

namespace GermanLegalLean.BGB.InspectionRights

open SuretyAgreement (fact gap)

abbrev inspectionSource := "bgb.809.1.thing-inspection-on-concrete-interest-in-claim-or-clarification"
abbrev applicantInterestSource := "bgb.810.1.document-prepared-in-applicants-interest"
abbrev legalRelationshipSource := "bgb.810.1.document-records-applicants-legal-relationship"
abbrev negotiationSource := "bgb.810.1.document-records-direct-negotiations-or-negotiations-with-common-intermediary"

structure InspectionKey where
  subject : String
  applicant : String
  possessor : String
  inquiry : String
  deriving BEq, Repr

def InspectionKey.identified (key : InspectionKey) : Bool :=
  !key.subject.isEmpty && !key.applicant.isEmpty && !key.possessor.isEmpty && !key.inquiry.isEmpty &&
    key.applicant != key.possessor

structure InspectionScope where
  key : InspectionKey
  possessionAt : Tick
  exactObjectIsInTheNamedPersonsPossession : Evidence := .unknown
  pinnedLawApplies : Evidence := .unknown
  deriving Repr

def InspectionScope.established (scope : InspectionScope) (asOf : Tick) (source : String) : Guard :=
  if !scope.key.identified || scope.possessionAt != asOf then
    gap source "Gegenstand, Antragsteller und tatsächlich besitzende andere Person zum maßgeblichen Zeitpunkt"
  else .all [
    fact source "Die andere Person besitzt den bezeichneten Gegenstand im maßgeblichen Zeitpunkt"
      scope.exactObjectIsInTheNamedPersonsPossession,
    fact source "Die geprüfte Fassung gilt für das konkrete Vorlegungs- oder Besichtigungsverlangen"
      scope.pinnedLawApplies]

structure ClaimInRespectOfThing where
  key : InspectionKey
  claim : String
  deriving Repr

inductive ThingGround where
  | existingClaim (identity : ClaimInRespectOfThing) (established inspectionInterest : Evidence)
  | toVerifyClaim (identity : ClaimInRespectOfThing) (inquiryConcernsThisPotentialClaim inspectionInterest : Evidence)
  | unknown | disputed
  deriving Repr

def ThingGround.established (ground : ThingGround) (key : InspectionKey) : Guard :=
  let verifyIdentity := fun (claim : ClaimInRespectOfThing) =>
    if claim.key != key || claim.claim.isEmpty then
      gap inspectionSource "Anspruch gegen diesen Besitzer in Ansehung genau der geprüften Sache"
    else Guard.top
  let relevance := fun supported =>
    fact inspectionSource "Für genau diesen Anspruch oder diese Klärungsfrage besteht ein Interesse an der Besichtigung" supported
  match ground with
  | .existingClaim claim supported interest => .all [verifyIdentity claim,
    fact inspectionSource "Der bezeichnete Anspruch gegen den Besitzer ist in Ansehung der Sache festgestellt" supported,
    relevance interest]
  | .toVerifyClaim claim supported interest => .all [verifyIdentity claim,
    fact inspectionSource "Der Antragsteller will Gewissheit gerade über diesen möglichen Anspruch gegen den Besitzer erlangen" supported,
    relevance interest]
  | .unknown => gap inspectionSource "Konkreter Anspruch oder auf ihn bezogene Klärungsfrage"
  | .disputed => fact inspectionSource "Zuordnung der Besichtigung zum Anspruch oder zur Klärungsfrage ist streitig" .disputed

structure ThingReview where
  scope : InspectionScope
  physicalThing : Evidence := .unknown
  grounds : List ThingGround := []
  otherGroundsFullyExamined : Evidence := .unknown
  deriving Repr

def ThingReview.mayRequireInspection (review : ThingReview) (asOf : Tick) : Guard :=
  let additional := fact inspectionSource "Eine weitere einschlägige Anspruchs- oder Klärungsgrundlage kommt in Betracht"
    (match review.otherGroundsFullyExamined with
      | .yes => .no
      | .disputed => .disputed
      | _ => .unknown)
  .all [review.scope.established asOf inspectionSource,
    fact inspectionSource "Der Gegenstand ist als Sache im Sinn dieser Regel eingeordnet" review.physicalThing,
    .any (review.grounds.map (·.established review.scope.key) ++ [additional])]

inductive NegotiationPair where
  | direct (otherParty : String)
  | withCommonIntermediary (otherParty partyInTalks mediator : String) (commonRoleEstablished : Evidence)
  deriving Repr

def NegotiationPair.supports (pair : NegotiationPair) (key : InspectionKey) : Guard :=
  match pair with
  | .direct other =>
    .check "Verhandlung erfasst den Antragsteller und eine bezeichnete andere Partei"
      (!other.isEmpty && other != key.applicant)
  | .withCommonIntermediary other active mediator common =>
    .all [.check "Die dokumentierte Verhandlung wurde von einer der beiden Parteien mit ihrem gemeinsamen Vermittler geführt"
        (!other.isEmpty && !mediator.isEmpty && other != key.applicant && mediator != other &&
          mediator != key.applicant && (active == other || active == key.applicant)),
      fact negotiationSource "Der Vermittler war in genau diesem Rechtsgeschäft gemeinschaftlicher Vermittler beider Parteien" common]

inductive DocumentGround where
  | preparedInApplicantsInterest (key : InspectionKey) (provedForThisDocument : Evidence)
  | recordsLegalRelationship (key : InspectionKey) (counterparty relationship : String) (provedForThisDocument : Evidence)
  | containsNegotiations (key : InspectionKey) (transaction : String) (parties : NegotiationPair)
      (provedForThisDocument : Evidence)
  deriving Repr

def DocumentGround.evaluate (ground : DocumentGround) (key : InspectionKey) : String × Guard :=
  match ground with
  | .preparedInApplicantsInterest observed proof =>
    (applicantInterestSource,
      if observed != key then gap applicantInterestSource "Errichtung genau dieser Urkunde im Interesse des Antragstellers"
      else fact applicantInterestSource "Die konkret bezeichnete Urkunde wurde im Interesse des Antragstellers errichtet" proof)
  | .recordsLegalRelationship observed other relation proof =>
    (legalRelationshipSource,
      if observed != key then gap legalRelationshipSource "In genau dieser Urkunde bezeichnetes Rechtsverhältnis"
      else .all [
        .check "Das dokumentierte Rechtsverhältnis liegt zwischen dem Antragsteller und einer anderen Partei"
          (!other.isEmpty && other != key.applicant && !relation.isEmpty),
        fact legalRelationshipSource "Genau dieses Rechtsverhältnis ist in der bezeichneten Urkunde beurkundet" proof])
  | .containsNegotiations observed transaction participants proof =>
    (negotiationSource,
      if observed != key || transaction.isEmpty then gap negotiationSource "Konkrete Verhandlungen in dieser Urkunde über das bezeichnete Rechtsgeschäft"
      else .all [participants.supports key,
        fact negotiationSource "Die belegten Verhandlungen über das konkret bezeichnete Rechtsgeschäft sind in der Urkunde enthalten" proof])

structure DocumentReview where
  scope : InspectionScope
  exactObjectClassifiedAsDocument : Evidence := .unknown
  applicantHasLegalInterestInInspection : Evidence := .unknown
  grounds : List DocumentGround := []
  completeDocumentBasisExamined : Evidence := .unknown
  deriving Repr

def DocumentReview.qualifies (review : DocumentReview) (asOf : Tick) (source : String) : Guard :=
  .all [review.scope.established asOf source,
    fact source "Der konkrete Gegenstand ist als Urkunde eingeordnet" review.exactObjectClassifiedAsDocument,
    fact source "Der Antragsteller hat ein rechtliches Interesse an der Einsicht in diese Urkunde"
      review.applicantHasLegalInterestInInspection]

def DocumentReview.mayRequireAccess (review : DocumentReview) (asOf : Tick) : Guard :=
  let grounds := review.grounds.map fun entry =>
    let (source,condition) := entry.evaluate review.scope.key
    Guard.all [review.qualifies asOf source,condition]
  let omitted := fact applicantInterestSource "Nach dem vollständigen Abgleich kommt keine weitere in § 810 bezeichnete Grundlage in Betracht"
    (if review.completeDocumentBasisExamined == .no then .unknown else review.completeDocumentBasisExamined)
  .any (grounds ++ [.all [review.qualifies asOf applicantInterestSource,.deny omitted]])

end GermanLegalLean.BGB.InspectionRights
