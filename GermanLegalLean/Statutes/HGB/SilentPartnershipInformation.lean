import GermanLegalLean.Statutes.HGB.CompanyRegister

namespace GermanLegalLean.HGB.SilentPartnershipInformation

open CompanyRegister (Assessment)

abbrev copySource := "hgb.233.1.annual-financial-statements-copy"
abbrev inspectionSource := "hgb.233.1.inspect-supporting-business-records"
abbrev informationSource := "hgb.233.1.information-needed-for-membership-rights"
abbrev mandatorySource := "hgb.233.1.contractual-exclusion-or-limitation-ineffective"

structure Relationship where
  assessment : Assessment
  businessOwner : String
  silentPartner : String
  entitlementFromParticipation : Evidence
  deriving Repr

def Relationship.scope (r : Relationship) (claimant respondent source : String) : Guard :=
  .all [
    r.assessment.scope source,
    .check "Der Antragsteller und der Inhaber des Handelsgeschäfts sind richtig bezeichnet"
      (!r.silentPartner.isEmpty && !r.businessOwner.isEmpty && r.silentPartner != r.businessOwner &&
        claimant == r.silentPartner && respondent == r.businessOwner),
    .fact "Die Informationsberechtigung folgt aus der stillen Beteiligung" r.entitlementFromParticipation [source]]

structure Request where
  relationship : Relationship
  claimant : String
  respondent : String
  deriving Repr

structure Accounts where
  relevantAnnualStatements : Evidence
  deriving Repr

def Request.annualCopy (r : Request) (a : Accounts) : Guard :=
  .all [
    r.relationship.scope r.claimant r.respondent copySource,
    .fact "Die verlangte Abschrift betrifft den einschlägigen handelsrechtlichen Jahresabschluss aus Bilanz und Gewinn- und Verlustrechnung"
      a.relevantAnnualStatements [copySource]]

def Request.inspectSupportingRecords (r : Request) (a : Accounts)
    (recordsForVerifyingStatements : Evidence) : Guard :=
  .all [
    r.relationship.scope r.claimant r.respondent inspectionSource,
    .fact "Die Prüfung betrifft den einschlägigen handelsrechtlichen Jahresabschluss"
      a.relevantAnnualStatements [inspectionSource],
    .fact "Die verlangten Geschäftsunterlagen gehören zur Überprüfung dieses Jahresabschlusses"
      recordsForVerifyingStatements [inspectionSource]]

inductive MembershipNeed where
  | ordinary (requiredForSpecificRight : Evidence)
  | investigateMismanagement (reasonableGrounds : Evidence) (neededForInquiry : Evidence)
  deriving Repr

def MembershipNeed.required : MembershipNeed → Guard
  | .ordinary required =>
    .fact "Die verlangte Auskunft ist zur Wahrnehmung eines konkreten Mitgliedschaftsrechts erforderlich"
      required [informationSource]
  | .investigateMismanagement grounds needed =>
    .all [
      .fact "Es besteht Grund zur Annahme unredlicher Geschäftsführung" grounds [informationSource],
      .fact "Die verlangte Auskunft ist zur Prüfung dieses Verdachts erforderlich" needed [informationSource]]

def Request.managementInformation (r : Request) (concernsPartnership : Evidence)
    (need : MembershipNeed) : Guard :=
  .all [
    r.relationship.scope r.claimant r.respondent informationSource,
    .fact "Die Auskunft betrifft Angelegenheiten der stillen Gesellschaft" concernsPartnership [informationSource],
    need.required]

inductive ProtectedRight where
  | annualCopy | inspection | managementInformation
  deriving Repr

structure Clause where
  agreedInPartnershipContract : Evidence
  right : ProtectedRight
  excludesRight : Evidence
  impermissiblyRestrictsRight : Evidence
  deriving Repr

def Clause.ineffective (c : Clause) (r : Request) : Guard :=
  let namedRight := match c.right with
    | .annualCopy => "Abschrift des Jahresabschlusses"
    | .inspection => "Einsicht zur Überprüfung des Jahresabschlusses"
    | .managementInformation => "erforderliche Auskunft über Gesellschaftsangelegenheiten"
  .all [
    r.relationship.scope r.claimant r.respondent mandatorySource,
    .fact "Die Klausel ist im Gesellschaftsvertrag vereinbart" c.agreedInPartnershipContract [mandatorySource],
    .any [
      .fact ("Die Klausel schließt das Recht aus: " ++ namedRight) c.excludesRight [mandatorySource],
      .fact ("Die Klausel beschränkt das Recht entgegen § 166 HGB: " ++ namedRight)
        c.impermissiblyRestrictsRight [mandatorySource]]]

end GermanLegalLean.HGB.SilentPartnershipInformation
