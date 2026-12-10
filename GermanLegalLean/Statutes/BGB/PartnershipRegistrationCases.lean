import GermanLegalLean.Statutes.BGB.PartnershipRegistration
import GermanLegalLean.Statutes.BGB.PartnershipFormationAndSeatCases

namespace GermanLegalLean.BGB.PartnershipRegistrationCases

open PartnershipFormationAndSeat PartnershipRegistration
open PartnershipFormationAndSeatCases (subject formation time active cologne lyon entered foundingMembers isOpen)
open PerformanceBreach (Occurrence)
open Std.Time (PlainDate)

def initial : Filing := ⟨subject,"AN-11","Amtsgericht Köln",21,.found (some (time "Erste Anmeldung beim Registergericht" 21))⟩
def initialEntry : RegisterReview := .notEntered subject .society initial.atTime .yes
def initialSeat : SeatReview := ⟨.found ⟨subject,cologne,initial.atTime,.yes⟩,.found none,initialEntry⟩
def court : CourtDistrict := ⟨subject,initial.identity,initial.court,cologne,.yes,.yes,.no⟩

def frankfurt : Location := ⟨"Frankfurt am Main",.germany⟩
def brussels : Location := ⟨"Brüssel",.other "Belgien"⟩
def bern : Location := ⟨"Bern",.other "Schweiz"⟩
def birth : Deadlines.Date := PlainDate.ofYearMonthDayClip 1984 4 12
def natural (first last : String) : NaturalPartnerFields := ⟨last,first,.found birth,cologne,.yes⟩
def entity : EntityPartnerFields := ⟨"Werkhof GmbH","GmbH",frankfurt,.legallyRequired "Handelsregister Frankfurt am Main" "HRB 2684" .yes,.yes⟩
def address : StreetAddress := ⟨"Rue de l'Essai 15",brussels,.yes,.yes⟩
def disclosure : Disclosure := ⟨subject,initial.identity,.found "Werkzeug GbR",.found cologne,.found address,
  foundingMembers initial.atTime,[⟨"Alma",.naturalPerson (natural "Alma" "Thal")⟩,⟨"Béa",.naturalPerson (natural "Béa" "Blum")⟩,⟨"Caro",.entity entity⟩],
  [⟨"Alma","gemeinsam mit weiterer Berechtigter",.yes⟩,⟨"Béa","gemeinsam mit weiterer Berechtigter",.yes⟩,⟨"Caro","von Vertretung ausgeschlossen",.yes⟩],.yes⟩

def changeFiling : Filing := ⟨subject,"AN-39","Amtsgericht Köln",32,.found (some (time "Änderungsanmeldung geht ein" 32))⟩
def currentRegister : RegisterReview := .entered entered
def changedName : Change := ⟨subject,time "Ein neuer Gesellschaftsname gilt" 30,.companyName "Vorheriger Name" "Anderer Name",.yes⟩
def onlyAddress : Change := ⟨subject,time "Die tatsächliche Anschrift wird verlegt" 27,.address "Brüssel, früherer Standort" "Brüssel, neuer Standort",.yes⟩
def cDied : Change := ⟨subject,time "Caro scheidet durch feststehenden Todesfall aus" 29,.departure "Caro" .yes,.yes⟩
def dDied : Change := ⟨subject,time "Dani scheidet durch gesonderten Todesfall aus" 30,.departure "Dani" .yes,.yes⟩
def addressReason : FilingReason := .changes ⟨[onlyAddress],.yes⟩
def nameAndAddressReason : FilingReason := .changes ⟨[changedName,onlyAddress],.yes⟩
def oneDeathReason : FilingReason := .changes ⟨[cDied],.yes⟩
def twoDeathsReason : FilingReason := .changes ⟨[cDied,dDied],.yes⟩

def signer (who : String) (atTime : Tick) : FilingParticipation :=
  ⟨subject,changeFiling.identity,who,time (who ++ " bewirkt die konkrete Registeranmeldung") atTime,.yes,.unknown⟩
def almaSigned := signer "Alma" 31
def beaSigned := signer "Béa" 30
def companyActed := signer subject.company 31
def activeMembers : Members := {foundingMembers changeFiling.atTime with people := ["Alma","Béa"]}
def order : Dispensation := ⟨changeFiling.court,time "Gericht verzichtet nach Prüfung auf die Mitwirkung der Erben" 34,.yes⟩
def obstacles : DeathFilingReview := ⟨subject,"Caro",changeFiling.identity,["Edda"],.yes,.yes,.no,.found (some order)⟩
def filingActors : FilingActors := ⟨activeMembers,[almaSigned,beaSigned,companyActed],.yes,.found [obstacles],.unknown⟩
def noDispensation : FilingActors := {filingActors with deaths := .found [{obstacles with courtDispensation := .unknown}]}
def continuedForHeirs : FilingActors := {filingActors with deaths := .found [{obstacles with continuesWithAllHeirs := .yes}]}
def cLeft : Change := ⟨subject,time "Caro scheidet lebend zum angegebenen Zeitpunkt aus" 29,.departure "Caro" .no,.yes⟩
def voluntaryReason : FilingReason := .changes ⟨[cLeft],.yes⟩
def livingReview : DepartureFilingReview := ⟨subject,changeFiling.identity,"Caro",.yes⟩
def livingActors := {filingActors with livingDepartures := .found [livingReview]}
private def ambiguousOrder := {order with granted := time cDied.happened.name 34}
private def ambiguousHeirReview := {obstacles with courtDispensation := .found (some ambiguousOrder)}
def ambiguousDispensation : FilingActors := {filingActors with deaths := .found [ambiguousHeirReview]}
def ambiguousSignatures : FilingActors := {filingActors with participants := [almaSigned,{beaSigned with acted := time almaSigned.acted.name 30}]}
def foreignMember := {disclosure with partners := [⟨"Caro",.entity {entity with registeredAs := .unknown}⟩]}
def nonEu := {disclosure with address := .found {address with place := bern,countryWasEuMemberAtFiling := .no}}
def noBirth := {disclosure with partners := [⟨"Alma",.naturalPerson {natural "Alma" "Thal" with dateOfBirth := .unknown}⟩]}

set_option maxRecDepth 26000
set_option maxHeartbeats 100000000

theorem application_jurisdiction_depends_on_the_legal_seat_and_the_register_court :
    (court.forFiling initial active initialSeat).established ∧
    ({court with localSeat := lyon}.forFiling initial active initialSeat).established false ∧
    isOpen ({court with courtLegallyKeepsThisRegisterForDistrict := .unknown}.forFiling initial active initialSeat) ∧
    isOpen ({court with initialApplicationForDifferingSeatRequiresSeparateReview := .yes}.forFiling initial active initialSeat) := by decide +kernel

theorem the_required_disclosures_cover_each_kind_of_member_and_the_particular_address :
    (disclosure.completeOrdinaryFiling initial active initialSeat).established ∧
    (disclosure.detailsFor initial active "Alma").established ∧ (disclosure.detailsFor initial active "Caro").established ∧
    isOpen (noBirth.detailsFor initial active "Alma") ∧ isOpen (foreignMember.detailsFor initial active "Caro") ∧
    (nonEu.statesAddress initial active).established false ∧
    ({disclosure with assuranceNoPriorCommercialOrPartnershipRegistration := .no}.completeOrdinaryFiling initial active initialSeat).established false := by decide +kernel

theorem actual_changes_require_registration_but_each_filing_has_its_own_actor_requirement :
    (changedName.mustRegister active currentRegister).established ∧ (cDied.mustRegister active currentRegister).established ∧
    (changedName.mustRegister active (.notEntered subject .society 30 .yes)).established false ∧
    isOpen ({changedName with happened := time entered.entered.name 30}.mustRegister active currentRegister) ∧
    (addressReason.companyRequiredForAddress changeFiling active currentRegister).established ∧
    (addressReason.membersRequired changeFiling active currentRegister).established false ∧
    (nameAndAddressReason.membersRequired changeFiling active currentRegister).established ∧
    (filingActors.companyFilesAddress changeFiling active nameAndAddressReason currentRegister).established false ∧
    (filingActors.companyFilesAddress changeFiling active addressReason currentRegister).established := by decide +kernel

theorem heirs_exceptions_and_signatures_must_be_established_separately_for_each_filing :
    (filingActors.membersFile changeFiling active oneDeathReason currentRegister).established ∧
    (filingActors.heirsMayBeOmitted changeFiling active oneDeathReason currentRegister "Caro").established ∧
    isOpen (filingActors.membersFile changeFiling active twoDeathsReason currentRegister) ∧
    isOpen (ambiguousSignatures.membersFile changeFiling active oneDeathReason currentRegister) ∧
    isOpen (ambiguousDispensation.membersFile changeFiling active oneDeathReason currentRegister) ∧
    (noDispensation.heirsMayBeOmitted changeFiling active oneDeathReason currentRegister "Caro").established ∧
    isOpen (noDispensation.membersFile changeFiling active oneDeathReason currentRegister) ∧
    (continuedForHeirs.heirsMayBeOmitted changeFiling active oneDeathReason currentRegister "Caro").established false ∧
    isOpen (filingActors.membersFile changeFiling active voluntaryReason currentRegister) ∧
    (livingActors.membersFile changeFiling active voluntaryReason currentRegister).established false ∧
    ({livingActors with participants := [almaSigned,beaSigned,signer "Caro" 30]}.membersFile changeFiling active voluntaryReason currentRegister).established ∧
    ({filingActors with participants := [almaSigned]}.membersFile changeFiling active oneDeathReason currentRegister).established false := by decide +kernel

private def result (id label : String) (sources : List String) (guard : Guard) : Branch String :=
  ⟨id,sources,subject.company,label,guard,none⟩
private def demo (id desc : String) (atTime : Tick) (findings : List (Branch String)) : PackageCase :=
  ⟨id,desc,findings,some atTime,[],[]⟩

def cases : List PackageCase := [
  demo "707-ERSTE-ANMELDUNG-UND-ANGABEN" "Die Beteiligten bereiten die erste Anmeldung der Gesellschaft mit tatsächlichem Sitz in Köln vor. Ihre bestätigte Zustellanschrift befindet sich unabhängig vom Sitz in Brüssel. Ein Gesellschafter ist eine GmbH." 21 [
    result "zuständig" "Das gewählte Gericht ist für die Anmeldung im Bezirk des maßgeblichen Sitzes zuständig" [applySource]
      (court.forFiling initial active initialSeat),
    result "name" "Der Name der genau bezeichneten Gesellschaft ist enthalten" [nameSource] (disclosure.namesCompany initial active),
    result "sitz" "Die Angaben nennen den tatsächlichen rechtlichen Sitz in Köln" [seatSource] (disclosure.statesSeat initial active initialSeat),
    result "anschrift" "Die bestätigte Anschrift liegt in einem EU-Mitgliedstaat" [addressSource] (disclosure.statesAddress initial active),
    result "daten-natürliche-person" "Name, Vornamen, Geburtsdatum und Wohnort von Alma sind konkret angegeben" [naturalPersonSource]
      (disclosure.detailsFor initial active "Alma"),
    result "daten-rechtsträger" "Firma, Rechtsform, Sitz und erforderliche Registerangaben des rechtlich beteiligten Rechtsträgers liegen vor" [entitySource]
      (disclosure.detailsFor initial active "Caro"),
    result "vertretung" "Vertretungsbefugnisse aller geprüften Gesellschafter sind enthalten" [authoritySource]
      (disclosure.statesRepresentatives initial active),
    result "versicherung" "Der Normalanmeldung ist die erforderliche konkrete Versicherung beigefügt" [assuranceSource]
      (disclosure.containsAssurance initial active),
    result "stichtag-offen" "Die Anmeldeakte enthält auch ein bestimmtes Geburtsdatum" [naturalPersonSource]
      (noBirth.detailsFor initial active "Alma"),
    result "drittstaat" "Die bestätigte Anschrift in Bern genügt für diese Anmeldung" [addressSource] (nonEu.statesAddress initial active)],
  demo "707-ÄNDERUNG-UND-GESELLSCHAFT" "Die Gesellschaft ist mit wirksamem Eintrag identifiziert. Eine Änderung des Namens, ein Mitgliedschaftsereignis und eine nur die Anschrift betreffende Anmeldung werden separat geprüft." 32 [
    result "namensänderung" "Der tatsächlich wirksam geänderte Name ist zur Eintragung anzumelden" [updateCompanySource]
      (changedName.mustRegister active currentRegister),
    result "ausscheiden" "Das rechtlich belegte Ausscheiden ist zur Eintragung anzumelden" [updateMembershipSource]
      (cDied.mustRegister active currentRegister),
    result "änderung-mitglieder" "Bei einer Namensänderung zusammen mit einer Anschriftänderung bleibt die Mitwirkung der Gesellschafter erforderlich"
      [allMembersSource] (nameAndAddressReason.membersRequired changeFiling active currentRegister),
    result "nur-anschrift" "Die Gesellschaft hat die nur ihre Anschrift betreffende Änderung selbst anzumelden" [addressActorSource]
      (addressReason.companyRequiredForAddress changeFiling active currentRegister),
    result "falsche-rolle-bei-namensänderung" "Bei kombinierter Namens- und Adressänderung genügt die alleinige Handlung der Gesellschaft"
      [addressActorSource] (filingActors.companyFilesAddress changeFiling active nameAndAddressReason currentRegister)],
  demo "707-TODESFALL-BESONDERE-HINDERNISSE" "Zwei aktuelle Gesellschafter wirken tatsächlich mit. Der Tod eines früheren Gesellschafters ist belegt, für seine Erben stehen der Mitwirkung besondere Hindernisse entgegen. Die Variante mit zwei Todesfällen enthält nur eine Erbenakte." 32 [
    result "satz-zwei-ausnahme" "Bei den gerade für Caros Erben festgestellten besonderen Hindernissen darf ohne sie angemeldet werden" [deathSource]
      (filingActors.heirsMayBeOmitted changeFiling active oneDeathReason currentRegister "Caro"),
    result "mitglieder" "Die tatsächlich handelnden Mitglieder genügen unter der belegten Erbenausnahme für diese Anmeldung" [allMembersSource,deathSource]
      (filingActors.membersFile changeFiling active oneDeathReason currentRegister),
    result "unvollständige-erbenprüfung" "Das Hindernis bei Caros Erben trägt die vollständige Anmeldung auch für Danis Ausscheiden" [deathSource,allMembersSource]
      (filingActors.membersFile changeFiling active twoDeathsReason currentRegister),
    result "befreiung-noch-offen" "Besondere Hindernisse allein bestätigen auch ohne festgestellte gerichtliche Entscheidung die tatsächlich ausreichende Mitwirkung"
      [deathSource,allMembersSource] (noDispensation.membersFile changeFiling active oneDeathReason currentRegister),
    result "ausgeschiedener-muss-mitwirken" "Die übrigen Beteiligten genügen trotz nachgewiesen erforderlicher Mitwirkung des lebend ausgeschiedenen Gesellschafters"
      [allMembersSource] (livingActors.membersFile changeFiling active voluntaryReason currentRegister),
    result "streitige-zeichnungsdaten" "Identische Mitwirkungskennung mit zwei verschiedenen tatsächlichen Daten trägt diese Anmeldung" [allMembersSource]
      (ambiguousSignatures.membersFile changeFiling active oneDeathReason currentRegister)]]

def package : Package := ⟨"partnership-registration","Anmeldung der Gesellschaft zum Gesellschaftsregister nach § 707 BGB",cases⟩

end GermanLegalLean.BGB.PartnershipRegistrationCases
