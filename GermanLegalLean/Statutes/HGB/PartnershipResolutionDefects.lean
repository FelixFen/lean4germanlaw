import GermanLegalLean.Statutes.HGB.GeneralPartnership

namespace GermanLegalLean.HGB.PartnershipResolutionDefects

open BGB.AvoidanceGrounds (Moment Observation)

abbrev challengeSource := "hgb.110.1.1.challenge-for-violation-of-law"
abbrev mandatorySource := "hgb.110.2.1.1.content-violates-mandatory-law"
abbrev judgmentSource := "hgb.110.2.1.2.final-judgment-after-challenge"
abbrev assertionSource := "hgb.110.2.2.nullity-can-be-raised-without-declaratory-action"

structure Resolution where
  company : GeneralPartnership.Company
  id : String
  adopted : Observation
  validlyAgreedDifferentDefectRegime : Evidence
  deriving Repr

def Resolution.adoptedInScope (r : Resolution) (source : String) : Guard := .all [
  .check "Der betreffende Beschluss ist bezeichnet" (!r.id.isEmpty),
  r.adopted.seen r.company.business.atTime "Der betreffende Beschluss wurde gefasst" [source],
  match r.adopted.when? with
  | some time => ({ r.company with business := { r.company.business with atTime := time } } :
      GeneralPartnership.Company).isGeneralPartnership
  | none => .fact "Status der Gesellschaft bei Beschlussfassung ist ungeklärt" .unknown [source]]

def Resolution.inStatutoryRegime (r : Resolution) (source : String) : Guard := .all [
  r.adoptedInScope source,
  .deny (.fact "Ein wirksam vereinbartes anderes Beschlussmängelregime erfasst den Beschluss"
    r.validlyAgreedDifferentDefectRegime [source])]

structure Defect where
  resolutionId : String
  concernsContent : Evidence
  violatesApplicableLaw : Evidence
  complianceNotWaivable : Evidence
  deriving Repr

def Defect.violation (d : Defect) (r : Resolution) (source : String) : Guard := .all [
  .check "Die Verletzung betrifft genau den bezeichneten Beschluss" (d.resolutionId == r.id),
  .fact "Der Beschluss verletzt eine einschlägige Rechtsvorschrift" d.violatesApplicableLaw [source]]

def Defect.mandatoryContent (d : Defect) (r : Resolution) : Guard := .all [
  d.violation r mandatorySource,
  .fact "Die Verletzung liegt im Inhalt des Beschlusses" d.concernsContent [mandatorySource],
  .fact "Die Gesellschafter können auf die Einhaltung der Vorschrift nicht verzichten"
    d.complianceNotWaivable [mandatorySource]]

structure Judgment where
  companyId : String
  resolutionId : String
  afterAvoidanceAction : Evidence
  declaresResolutionVoid : Evidence
  becameFinal : Observation
  deriving Repr

def Judgment.annuls (j : Judgment) (r : Resolution) : Guard := .all [
  .check "Das Urteil betrifft denselben Beschluss dieser Gesellschaft"
    (j.resolutionId == r.id && j.companyId == r.company.business.business.id),
  .fact "Das Urteil wurde auf eine Anfechtungsklage hin erlassen" j.afterAvoidanceAction [judgmentSource],
  .fact "Das Urteil erklärt den Beschluss für nichtig" j.declaresResolutionVoid [judgmentSource],
  j.becameFinal.seen r.company.business.atTime "Das Urteil ist bis zum Prüfzeitpunkt rechtskräftig"
    [judgmentSource],
  match r.adopted.when?, j.becameFinal.when? with
  | some adopted, some final => .check "Die Rechtskraft liegt nicht vor der Beschlussfassung" (adopted.noLaterThan final)
  | _, _ => .fact "Die zeitliche Reihenfolge von Beschluss und Urteil steht nicht fest" .unknown [judgmentSource]]

structure Review where
  resolution : Resolution
  defects : List Defect
  judgment : Option Judgment
  deriving Repr

def Review.nullByContent (r : Review) : Guard := .all [
  r.resolution.adoptedInScope mandatorySource,
  .any (r.defects.map (·.mandatoryContent r.resolution))]

def Review.nullByJudgment (r : Review) : Guard := .all [
  r.resolution.inStatutoryRegime judgmentSource,
  (r.judgment.map (·.annuls r.resolution)).getD .bottom]

def Review.nullFromAdoption (r : Review) : Guard := .any [r.nullByContent,r.nullByJudgment]

def Review.canBeChallenged (r : Review) : Guard := .all [
  r.resolution.inStatutoryRegime challengeSource,
  .deny r.nullFromAdoption,
  .any (r.defects.map (·.violation r.resolution challengeSource))]

def Review.nullityCanBeRaisedOutsideDeclaratoryAction (r : Review) (inRelevantLegalContext : Evidence) : Guard := .all [
  r.nullFromAdoption,
  .fact "Die Nichtigkeit dieses Beschlusses ist im konkreten Zusammenhang rechtlich erheblich"
    inRelevantLegalContext [assertionSource]]

end GermanLegalLean.HGB.PartnershipResolutionDefects
