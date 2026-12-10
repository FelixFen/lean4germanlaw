import GermanLegalLean.Statutes.HGB.CommercialFirm

namespace GermanLegalLean.HGB.FirmNameCriteria

open CompanyRegister (Assessment)

abbrev identifyingSource := "hgb.18.1.1.capacity-to-identify-merchant"
abbrev distinctSource := "hgb.18.1.1.inherent-distinctiveness"
abbrev misleadingSource := "hgb.18.2.1.materially-misleading-statement-in-firm"
abbrev apparentSource := "hgb.18.2.2.apparent-misleading-capacity-before-register-court"

inductive DistinctiveContent where
  | individualised (distinguishesInTheCourseOfTrade : Evidence)
  | purelyDescriptive
  | domain (distinctiveSecondLevel : Evidence)
  | unresolved
  deriving Repr

def DistinctiveContent.distinguishes (content : DistinctiveContent) : Guard :=
  match content with
  | .individualised evidence =>
    .fact "Der Firmenkern individualisiert den Unternehmensträger gegenüber anderen Unternehmen" evidence [distinctSource]
  | .purelyDescriptive =>
    .fact "Der reine Gattungs- oder Branchenbegriff hat originäre Unterscheidungskraft" .no [distinctSource]
  | .domain core =>
    .fact "Der Teil der Domain vor der Top-Level-Domain besitzt eigene Unterscheidungskraft" core [distinctSource]
  | .unresolved =>
    .fact "Originäre Unterscheidungskraft der Gesamtbezeichnung ist festgestellt" .unknown [distinctSource]

structure FirmCandidate where
  assessment : Assessment
  firm : String
  legalHolder : String
  canBeArticulated : Evidence := .unknown
  content : DistinctiveContent := .unresolved
  deriving Repr

def FirmCandidate.scope (a : FirmCandidate) (source : String) : Guard := .all [
  a.assessment.scope source,
  .check "Die untersuchte Gesamtfirma und der Unternehmensträger sind bezeichnet"
    (!a.firm.toList.all Char.isWhitespace && !a.legalHolder.toList.all Char.isWhitespace)]

def FirmCandidate.identifying (a : FirmCandidate) : Guard := .all [
  a.scope identifyingSource,
  .fact "Die Gesamtbezeichnung ist im Sprachverkehr als Name artikulierbar"
    a.canBeArticulated [identifyingSource]]

def FirmCandidate.distinctive (a : FirmCandidate) : Guard :=
  .all [a.scope distinctSource, a.content.distinguishes]

structure Representation where
  firm : String
  audience : String
  statement : String
  conveyedToAverageRecipient : Evidence := .unknown
  concernsBusinessAffairs : Evidence := .unknown
  accurate : Evidence := .unknown
  importantToAudience : Evidence := .unknown
  apparentToRegisterCourt : Evidence := .unknown
  deriving Repr

def Representation.materiallyMisleads (r : Representation) (a : FirmCandidate) : Guard := .all [
  .check "Die Angabe ist dieser Gesamtfirma und einem konkreten Verkehrskreis zugeordnet"
    (r.firm == a.firm && !r.audience.isEmpty && !r.statement.isEmpty),
  .fact "Die Gesamtfirma vermittelt dem durchschnittlichen Angehörigen des Verkehrskreises die konkrete Angabe"
    r.conveyedToAverageRecipient [misleadingSource],
  .fact "Die Angabe betrifft geschäftliche Verhältnisse des Unternehmens" r.concernsBusinessAffairs [misleadingSource],
  .deny (.fact "Die vermittelte geschäftliche Angabe trifft zu" r.accurate [misleadingSource]),
  .fact "Die geschäftliche Angabe ist für den angesprochenen Verkehrskreis wesentlich"
    r.importantToAudience [misleadingSource]]

def Representation.apparentlyMisleads (r : Representation) (a : FirmCandidate) : Guard := .all [
  r.materiallyMisleads a,
  .fact "Die Täuschungseignung ist für das Registergericht ersichtlich"
    r.apparentToRegisterCourt [apparentSource]]

structure NameReview where
  candidate : FirmCandidate
  representations : List Representation
  completeExamination : Evidence := .unknown
  deriving Repr

def NameReview.remainingIssues (r : NameReview) (source : String) : Guard :=
  match r.completeExamination with
  | .yes => .bottom
  | .disputed => .fact "Vollständigkeit der Prüfung einschlägiger Firmenangaben ist streitig" .disputed [source]
  | _ => .fact "Weitere irreführende Angaben der Firma sind mit den vorgelegten Feststellungen nicht geklärt"
    .unknown [source]

def NameReview.materialProhibition (r : NameReview) : Guard := .all [
  r.candidate.scope misleadingSource,
  .any (r.representations.map (·.materiallyMisleads r.candidate) ++ [r.remainingIssues misleadingSource])]

def NameReview.registerBarForMisleadingName (r : NameReview) : Guard := .all [
  r.candidate.scope apparentSource,
  .any (r.representations.map (·.apparentlyMisleads r.candidate) ++ [r.remainingIssues apparentSource])]

def NameReview.meetsSectionAtRegister (r : NameReview) : Guard := .all [
  r.candidate.identifying,
  r.candidate.distinctive,
  .deny r.registerBarForMisleadingName]

end GermanLegalLean.HGB.FirmNameCriteria
