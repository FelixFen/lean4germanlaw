import GermanLegalLean.Statutes.HGB.CompanyRegister

namespace GermanLegalLean.HGB.FirmContinuationOnPartnerChange

open BGB (PackageCase)
open BGB.AvoidanceGrounds (Moment Observation)
open CompanyRegister (Assessment)

abbrev continuitySource := "hgb.24.1.1.continuation-after-admission-entry-or-departure"
abbrev consentSource := "hgb.24.2.1.named-departing-partner-or-heirs-must-expressly-consent"

inductive ConsentBy where
  | partner (person : String)
  | heirs (ofPerson : String) (authorised : Evidence)
  | other | unresolved
  deriving Repr

def ConsentBy.matches (consentBy : ConsentBy) (person : String) : Guard :=
  match consentBy with
  | .partner declarant =>
    .check "Die Einwilligung stammt vom ausscheidenden Gesellschafter" (person == declarant)
  | .heirs deceased authorised => .all [
    .check "Die Einwilligung stammt von Erben genau des ausgeschiedenen Gesellschafters" (person == deceased),
    .fact "Die Erben oder ihre Vertretung können wirksam über die Fortführung entscheiden" authorised [consentSource]]
  | .other => .bottom
  | .unresolved => .fact "Berechtigung der erklärenden Person zur Einwilligung" .unknown [consentSource]

structure Consent where
  actor : ConsentBy
  business : String
  firm : String
  expresslyAllowsContinuation : Evidence := .unknown
  effectiveAt : Observation := .unknown
  deriving Repr

def Consent.covers (c : Consent) (person business firm : String) (atTime : Moment) : Guard := .all [
  c.actor.matches person,
  .check "Die Einwilligung bezieht sich auf dieses Handelsgeschäft und seine bisherige Firma"
    (c.business == business && c.firm == firm),
  .fact "Die Fortführung ist ausdrücklich gestattet" c.expresslyAllowsContinuation [consentSource],
  c.effectiveAt.seen atTime "Die Einwilligung ist im maßgeblichen Zeitpunkt wirksam" [consentSource]]

inductive MembershipKind where
  | admissionToCommercialBusiness
  | joinsCommercialPartnership
  | departsCommercialPartnership (ownNameInFirm : Evidence) (consent : Option Consent)
  | unrelated | unresolved
  deriving Repr

structure MembershipChange where
  business : String
  partner : String
  kind : MembershipKind
  changedAt : Observation
  effective : Evidence := .unknown
  deriving Repr

def MembershipChange.belongs (e : MembershipChange) (business : String) (atTime : Moment) (source : String) : Guard :=
  .all [
    .check "Die konkrete Veränderung betrifft einen Gesellschafter des bezeichneten Unternehmens"
      (e.business == business && !e.partner.isEmpty),
    .fact "Die Änderung des Gesellschafterbestands ist wirksam" e.effective [source],
    e.changedAt.seen atTime "Die Veränderung ist am Beurteilungsstichtag bereits eingetreten" [source]]

def MembershipChange.coveredEvent (e : MembershipChange) (business : String) (atTime : Moment) : Guard := .all [
  e.belongs business atTime continuitySource,
  match e.kind with
  | .admissionToCommercialBusiness | .joinsCommercialPartnership | .departsCommercialPartnership _ _ => .top
  | .unrelated => .bottom
  | .unresolved => .fact "Aufnahme, Eintritt oder Ausscheiden eines Gesellschafters" .unknown [continuitySource]]

structure PartnerChangeContinuation where
  assessment : Assessment
  business : String
  priorFirm : String
  priorNameCore : String
  continuedNameCore : String
  continuingHolder : String
  businessContinues : Evidence := .unknown
  priorFirmUsed : Evidence := .unknown
  changes : List MembershipChange := []
  changesFullyDocumented : Evidence := .unknown
  deriving Repr

def PartnerChangeContinuation.scope (a : PartnerChangeContinuation) (source : String) : Guard := .all [
  a.assessment.scope source,
  .check "Das Handelsgeschäft und seine bisherige Firma sind eindeutig bezeichnet"
    (!a.business.isEmpty && !a.priorFirm.isEmpty && !a.priorNameCore.isEmpty && !a.continuingHolder.isEmpty),
  .fact "Das Handelsgeschäft wird nach der Veränderung fortgeführt" a.businessContinues [source],
  .fact "Die bezeichnete Firma wurde vorher für dieses Handelsgeschäft geführt" a.priorFirmUsed [source],
  .check "Die fortgeführte Firma behält ihren bisherigen Firmenkern" (a.priorNameCore == a.continuedNameCore)]

def PartnerChangeContinuation.groundForContinuation (a : PartnerChangeContinuation) : Guard := .all [
  a.scope continuitySource,
  .any (a.changes.map (·.coveredEvent a.business a.assessment.asOf) ++
    [match a.changesFullyDocumented with
    | .yes => .bottom
    | .disputed => .fact "Vollständigkeit der Veränderungen im Gesellschafterbestand ist streitig" .disputed [continuitySource]
    | _ => .fact "Weitere Änderungen des Gesellschafterbestands sind ungeklärt" .unknown [continuitySource]])]

def MembershipChange.consentRequired (e : MembershipChange) (a : PartnerChangeContinuation) : Guard := .all [
  e.belongs a.business a.assessment.asOf consentSource,
  match e.kind with
  | .departsCommercialPartnership inFirm _ =>
    .fact "Der Name des ausscheidenden Gesellschafters ist in der fortgeführten Firma enthalten" inFirm [consentSource]
  | .unresolved => .fact "Ausscheiden eines in der Firma bezeichneten Gesellschafters" .unknown [consentSource]
  | _ => .bottom]

def MembershipChange.consentSatisfied (e : MembershipChange) (a : PartnerChangeContinuation) : Guard :=
  .any [
    .deny (e.consentRequired a),
    match e.kind with
    | .departsCommercialPartnership _ (some consent) =>
      consent.covers e.partner a.business a.priorFirm a.assessment.asOf
    | .departsCommercialPartnership _ none =>
      .fact "Für diesen namentlich erfassten Gesellschafter liegt eine Einwilligung vor" .no [consentSource]
    | .unresolved => .fact "Für die noch ungeklärte Veränderung liegt eine erforderliche Einwilligung vor" .unknown [consentSource]
    | _ => .bottom]

def PartnerChangeContinuation.allowed (a : PartnerChangeContinuation) : Guard := .all [
  a.groundForContinuation,
  .fact "Die für die Fortführung relevanten Veränderungen im Gesellschafterbestand sind vollständig erfasst"
    (if a.changesFullyDocumented == .no then .unknown else a.changesFullyDocumented) [consentSource],
  .all (a.changes.map (·.consentSatisfied a))]

namespace Examples

def review : Assessment :=
  ⟨"Firmensache · Wechsel im Gesellschafterbestand",CommercialBusiness.Examples.evaluation,.yes⟩
def changeDate : Moment := ⟨date("2026-03-01"),0⟩
def laterDate : Moment := ⟨date("2027-01-03"),0⟩
def business := "Kern Handel 24"
def original := "Kern Handelsgesellschaft OHG"
def stated : Consent := ⟨.partner "Partner A",business,original,.yes,.occurred changeDate⟩
def departure : MembershipChange :=
  ⟨business,"Partner A",.departsCommercialPartnership .yes (some stated),.occurred changeDate,.yes⟩
def namedLeaves : PartnerChangeContinuation :=
  ⟨review,business,original,"Kern Handelsgesellschaft","Kern Handelsgesellschaft","OHG",.yes,.yes,[departure],.yes⟩
def onePartnerRemains : PartnerChangeContinuation :=
  { namedLeaves with continuingHolder := "Verbleibender Gesellschafter als Einzelkaufmann" }
def joining : MembershipChange := ⟨business,"Partner C",.joinsCommercialPartnership,.occurred changeDate,.yes⟩
def admitted : PartnerChangeContinuation :=
  { namedLeaves with changes := [{ joining with kind := .admissionToCommercialBusiness }] }
def partnerJoins : PartnerChangeContinuation := { namedLeaves with changes := [joining] }
def notAPartner : PartnerChangeContinuation :=
  { namedLeaves with changes := [{ joining with kind := .unrelated }] }
def laterChange : PartnerChangeContinuation :=
  { namedLeaves with changes := [{ joining with changedAt := .occurred laterDate }] }
def newBusiness : PartnerChangeContinuation := { namedLeaves with businessContinues := .no }
def differentCore : PartnerChangeContinuation := { namedLeaves with continuedNameCore := "Andere Firma" }
def noName : PartnerChangeContinuation :=
  { namedLeaves with changes := [{ departure with kind := .departsCommercialPartnership .no none }] }
def heirsConsent : PartnerChangeContinuation :=
  { namedLeaves with changes := [{ departure with
      kind := .departsCommercialPartnership .yes (some { stated with actor := .heirs "Partner A" .yes }) }] }
def differentHeirs : PartnerChangeContinuation :=
  { namedLeaves with changes := [{ departure with
      kind := .departsCommercialPartnership .yes (some { stated with actor := .heirs "Partner B" .yes }) }] }
def missingNamedConsent : PartnerChangeContinuation :=
  { namedLeaves with changes := [{ departure with kind := .departsCommercialPartnership .yes none }] }
def merelyTacit : PartnerChangeContinuation :=
  { namedLeaves with changes := [{ departure with
      kind := .departsCommercialPartnership .yes (some { stated with expresslyAllowsContinuation := .no }) }] }
def nameConnectionOpen : PartnerChangeContinuation :=
  { namedLeaves with changes := [{ departure with kind := .departsCommercialPartnership .unknown none }] }
def simultaneousJoinAndExit : PartnerChangeContinuation :=
  { missingNamedConsent with changes := joining :: missingNamedConsent.changes }
def twoNamedDepartures : PartnerChangeContinuation :=
  { namedLeaves with changes := [departure,{ departure with partner := "Partner B" }] }

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem a_covered_partnership_change_allows_the_previous_firm_to_continue_in_principle :
    admitted.groundForContinuation.established ∧ partnerJoins.groundForContinuation.established ∧
    namedLeaves.groundForContinuation.established ∧ onePartnerRemains.groundForContinuation.established ∧
    notAPartner.groundForContinuation.established false ∧ laterChange.groundForContinuation.established false ∧
    differentCore.groundForContinuation.established false ∧ newBusiness.groundForContinuation.established false := by decide

theorem every_departing_partner_named_in_the_continued_firm_must_expressly_consent_or_be_represented_by_heirs :
    namedLeaves.allowed.established ∧ noName.allowed.established ∧ heirsConsent.allowed.established ∧
    differentHeirs.allowed.established false ∧ missingNamedConsent.allowed.established false ∧
    merelyTacit.allowed.established false ∧ simultaneousJoinAndExit.allowed.established false ∧
    twoNamedDepartures.allowed.established false ∧
    !(nameConnectionOpen.allowed.established || nameConnectionOpen.allowed.established false) := by decide

private def row (id details source finding : String) (a : PartnerChangeContinuation) (guard : Guard) : PackageCase :=
  ⟨"hgb-partner-change-" ++ id,details,
    [a.assessment.finding source [source] finding guard],a.assessment.asOf.tick?,[],[]⟩

private def grounds (id details : String) (a : PartnerChangeContinuation) : PackageCase :=
  row id details continuitySource "Die Veränderung trägt die Fortführung der bisherigen Firma grundsätzlich" a a.groundForContinuation

private def permission (id details : String) (a : PartnerChangeContinuation) : PackageCase :=
  row id details consentSource "Die Firma darf unter Wahrung der Zustimmungsvoraussetzungen fortgeführt werden" a a.allowed

def cases : List PackageCase := [
  grounds "admission-into-existing-business" "Eine Person wird als Gesellschafter in ein bestehendes Handelsgeschäft aufgenommen." admitted,
  grounds "joinder-to-company" "Eine Person tritt in eine fortbestehende Handelsgesellschaft ein." partnerJoins,
  grounds "partner-departs" "Ein Gesellschafter scheidet aus der fortbestehenden Handelsgesellschaft aus." namedLeaves,
  grounds "last-other-partner-leaves" "Der verbleibende Partner einer zweigliedrigen Gesellschaft führt das Handelsgeschäft ohne Liquidation weiter." onePartnerRemains,
  grounds "unrelated-change" "Die Veränderung betrifft eine Angestellte und den Gesellschafterbestand nicht." notAPartner,
  grounds "future-entry" "Der verabredete Eintritt wird erst nach dem Stichtag wirksam." laterChange,
  grounds "different-firm-core" "Nach dem Wechsel soll eine Firma mit anderem prägenden Kern gebildet werden." differentCore,
  grounds "business-discontinued" "Der bisherige Geschäftsbetrieb wird nach der Veränderung nicht fortgeführt." newBusiness,
  permission "named-partner-agrees" "Der namentlich genannte ausgeschiedene Partner stimmt ausdrücklich zu." namedLeaves,
  permission "departing-partner-not-named" "Der ausgeschiedene Partner ist nicht in der Firma bezeichnet." noName,
  permission "authorised-heirs-agree" "Die befugten Erben des ausgeschiedenen namensgebenden Partners stimmen ausdrücklich zu." heirsConsent,
  permission "heirs-of-another-person" "Die Erklärung stammt von Erben einer anderen Person." differentHeirs,
  permission "permission-absent" "Ein namensgebender Partner scheidet ohne Zustimmung zur Fortführung aus." missingNamedConsent,
  permission "permission-only-implied" "Die Fortführung wird lediglich geduldet." merelyTacit,
  permission "named-status-open" "Ob der Name des ausscheidenden Partners in der Firma enthalten ist, steht noch nicht fest." nameConnectionOpen,
  permission "new-partner-cannot-displace-objection" "Neben dem Eintritt eines neuen Partners bleibt die Einwilligung des gleichzeitig ausscheidenden namensgebenden Partners erforderlich." simultaneousJoinAndExit,
  permission "two-named-partners-one-consent" "Zwei namensgebende Gesellschafter scheiden aus, die Erklärung stammt nur von einem." twoNamedDepartures
]

end Examples

def package : BGB.Package :=
  ⟨"firm-continuation-on-partner-change","Firmenfortführung bei Gesellschafterwechsel nach § 24 HGB",Examples.cases⟩

end GermanLegalLean.HGB.FirmContinuationOnPartnerChange
