import GermanLegalLean.Statutes.HGB.ProcurationGrant
import GermanLegalLean.Statutes.HGB.CommercialFirmCases

namespace GermanLegalLean.HGB.ProcurationGrant

namespace Examples

def owner := CommercialFirm.Examples.adopted.operation.business.operator

def direct : Grant :=
  ⟨CommercialFirm.Examples.adopted.operation,.ordinary,.owner owner,.expresslyGrantsProcuration,.representative,
    .occurred ⟨date("2026-03-05"),0⟩,.individual "Eva Brandt",.yes⟩

def statutory : Grant :=
  { direct with grantor := .statutoryRepresentative "Lea Bock" owner .yes }
def otherOwner : Grant := { direct with grantor := .owner "Anderer Inhaber" }
def otherMandate : Grant := { direct with grantor := .statutoryRepresentative "Lea Bock" "Anderer Inhaber" .yes }
def insufficientAuthority : Grant := { direct with grantor := .statutoryRepresentative "Lea Bock" owner .no }
def authorityOpen : Grant := { direct with grantor := .statutoryRepresentative "Lea Bock" owner .unknown }
def byProcurist : Grant := { direct with grantor := .contractualRepresentative }
def nonMerchant : Grant := { direct with merchantBasis := .excluded }
def thirdParty : Grant := { direct with recipient := .selectedThird }
def unrelatedRecipient : Grant := { direct with recipient := .other }
def tacit : Grant := { direct with content := .tacitConduct }
def registrationOnly : Grant := { direct with content := .registerEntryAlone }
def generalAuthority : Grant := { direct with content := .ordinaryCommercialAuthority }
def notReceived : Grant := { direct with received := .absent }
def receivedLater : Grant := { direct with received := .occurred ⟨date("2027-01-01"),0⟩ }
def collective : Grant := { direct with mode := .collective ["Eva Brandt","Franz Linden"] }
def singleInGroup : Grant := { direct with mode := .collective ["Eva Brandt"] }
def repeatedPerson : Grant := { direct with mode := .collective ["Eva Brandt","Eva Brandt"] }
def includesOwner : Grant := { direct with mode := .collective ["Eva Brandt",owner] }
def wrongGrantees : Grant := { collective with authorisedRecipients := .no }
def unclearGrantMode : Grant := { direct with mode := .unresolved }

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem grant_is_reserved_to_the_merchant_and_the_proper_statutory_representative :
    direct.mayGrant.established ∧ statutory.mayGrant.established ∧ otherOwner.mayGrant.established false ∧
    otherMandate.mayGrant.established false ∧ insufficientAuthority.mayGrant.established false ∧
    byProcurist.mayGrant.established false ∧ nonMerchant.mayGrant.established false ∧
    !(authorityOpen.mayGrant.established || authorityOpen.mayGrant.established false) := by decide

theorem express_grant_is_communicated_to_the_representative_or_selected_third_party :
    direct.effective.established ∧ statutory.effective.established ∧ thirdParty.effective.established ∧
    unrelatedRecipient.effective.established false ∧ tacit.effective.established false ∧ registrationOnly.effective.established false ∧
    generalAuthority.effective.established false ∧ notReceived.effective.established false ∧ receivedLater.effective.established false := by decide

theorem collective_grant_needs_distinct_grantees_and_does_not_grant_individual_authority :
    collective.collectivelyGranted.established ∧ direct.collectivelyGranted.established false ∧
    (direct.appointsIndividually "Eva Brandt").established ∧ (collective.appointsIndividually "Eva Brandt").established false ∧
    singleInGroup.collectivelyGranted.established false ∧ repeatedPerson.collectivelyGranted.established false ∧
    includesOwner.collectivelyGranted.established false ∧ wrongGrantees.collectivelyGranted.established false ∧
    !(unclearGrantMode.collectivelyGranted.established || unclearGrantMode.collectivelyGranted.established false) := by decide

private def row (id details : String) (g : Grant) : BGB.PackageCase :=
  let operation := g.operation
  let a : CompanyRegister.Assessment := ⟨operation.business.operator,operation.atTime,operation.pinnedVersionApplies⟩
  ⟨"hgb-procuration-grant-" ++ id,details,[
    a.finding grantorSource [grantorSource] "Die erklärende Person ist zur Prokuraerteilung befugt" g.mayGrant,
    a.finding expressSource [expressSource] "Die Prokura wurde ausdrücklich und wirksam erteilt" g.effective,
    a.finding collectiveSource [collectiveSource] "Die bezeichneten Personen haben Gesamtprokura erhalten" g.collectivelyGranted,
    a.finding (collectiveSource ++ ".individual") [collectiveSource]
      "Die bezeichnete Prokuristin ist einzeln bestellt" (g.appointsIndividually "Eva Brandt")],
    a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "owner" "Der Kaufmann erteilt ausdrücklich Einzelprokura." direct,
  row "statutory-representative" "Die hierzu befugte gesetzliche Vertreterin des Inhabers erteilt Prokura." statutory,
  row "different-owner" "Ein anderer Kaufmann erklärt die Prokuraerteilung für das bezeichnete Handelsgeschäft." otherOwner,
  row "other-principal" "Die gesetzliche Vertretung betrifft den Inhaber eines anderen Geschäfts." otherMandate,
  row "authority-insufficient" "Die gesetzliche Vertreterin darf diese Prokura nicht erteilen." insufficientAuthority,
  row "authority-open" "Der Umfang der gesetzlichen Vertretungsbefugnis ist ungeklärt." authorityOpen,
  row "contractual-representative" "Ein bereits bestellter Prokurist will selbst Prokura erteilen." byProcurist,
  row "not-a-merchant" "Der Unternehmensträger ist kein Kaufmann." nonMerchant,
  row "declared-to-third-party" "Der Inhaber erklärt die Prokura gegenüber dem Dritten, dem gegenüber die Vertretung stattfinden soll." thirdParty,
  row "unrelated-recipient" "Die Erklärung geht nur einer unbeteiligten Person zu." unrelatedRecipient,
  row "tacit" "Der Inhaber duldet Vertretungshandlungen, eine ausdrückliche Erteilung liegt nicht vor." tacit,
  row "registration-only" "Es ist nur ein Registereintrag ohne ausdrückliche Erteilung belegt." registrationOnly,
  row "general-authority" "Der Inhaber erklärt lediglich die Erteilung einer allgemeinen Handlungsvollmacht." generalAuthority,
  row "not-communicated" "Eine vorgesehene Erklärung ist nicht zugegangen." notReceived,
  row "future-communication" "Die ausdrückliche Erklärung geht erst nach dem Stichtag zu." receivedLater,
  row "collective-grant" "Der Kaufmann bestellt zwei verschiedene Personen ausdrücklich gemeinschaftlich." collective,
  row "only-one-grantee" "Die als gemeinschaftlich bezeichnete Erteilung erfasst nur eine Person." singleInGroup,
  row "same-name-repeated" "Die Erklärung nennt zweimal dieselbe Person als gemeinschaftlich bestellt." repeatedPerson,
  row "owner-in-list" "Die gemeinsam zu bestellende Gruppe bezeichnet den Inhaber selbst als Prokuristen." includesOwner,
  row "grantee-ineligible" "Die bestellten Personen erfüllen eine gesetzliche Voraussetzung für die Bestellung nicht." wrongGrantees,
  row "mode-unresolved" "Ob die Erklärung Einzel- oder Gesamtprokura erteilt, bleibt offen." unclearGrantMode
]

end Examples

def package : BGB.Package :=
  ⟨"procuration-grant","Erteilung von Einzelprokura und Gesamtprokura nach § 48 HGB",Examples.cases⟩

end GermanLegalLean.HGB.ProcurationGrant
