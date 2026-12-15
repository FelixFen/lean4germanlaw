import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.ZPO.PartyCapacity

open BGB (Branch Package PackageCase)

abbrev partySource := "zpo.50.1.party-capacity-follows-legal-capacity"
abbrev civilDeterminationSource := "zpo.51.1.1.capacity-and-representation-under-civil-law"
abbrev representativeFaultSource := "zpo.51.2.1.statutory-representative-fault-equals-party-fault"
abbrev contractCapacitySource := "zpo.52.1.process-capacity-to-the-extent-of-contractual-capacity"
abbrev betreuerGeneralSource := "zpo.53.1.1.capacity-of-person-with-betreuer-under-general-rules"
abbrev exclusivitySource := "zpo.53.2.2.exclusivity-declaration-equates-to-incapacity"
abbrev specialActSource := "zpo.54.1.special-authorisation-not-required-if-general-permission"
abbrev foreignSource := "zpo.55.1.foreign-party-capacity-under-court-law"
abbrev exOfficioSource := "zpo.56.1.1.court-considers-defects-ex-officio"
abbrev provisionalSource := "zpo.56.2.1.provisional-admission-if-delay-dangerous"
abbrev pflegerSource := "zpo.57.1.1.prozesspfleger-for-unrepresented-incapable-defendant"

structure Party where
  person : String
  legallyCapable : Evidence := .unknown
  canBindByContract : Evidence := .unknown
  statutoryRepresentativeAtFault : Evidence := .unknown
  betreuerAppointed : Evidence := .unknown
  exclusivityDeclarationReceived : Evidence := .unknown
  specialAuthorisationRequired : Evidence := .unknown
  generalAuthorisationGranted : Evidence := .unknown
  generalConductWithoutAuthorisationPermitted : Evidence := .unknown
  foreignLacksHomeCapacity : Evidence := .unknown
  courtLawGrantsCapacity : Evidence := .unknown
  capacityDefectPresent : Evidence := .unknown
  dangerInDelay : Evidence := .unknown
  provisionalAdmissionRequested : Evidence := .unknown
  toBeSuedAsNonProcessCapable : Evidence := .unknown
  hasStatutoryRepresentative : Evidence := .unknown
  pflegerApplicationMade : Evidence := .unknown
  deriving Repr

def Party.parteifaehig (p : Party) : Guard := .all [
  .check "Die Partei ist bezeichnet" !p.person.isEmpty,
  .fact "Die Partei ist rechtsfähig" p.legallyCapable [partySource]]

def Party.prozessfaehig (p : Party) : Guard := .all [
  .check "Die Partei ist bezeichnet" !p.person.isEmpty,
  .fact "Die Partei kann sich nach bürgerlichem Recht durch Verträge verpflichten (Anschluss: BGB-Geschäftsfähigkeit als Prämisse)"
    p.canBindByContract [civilDeterminationSource, contractCapacitySource]]

def Party.representativeFaultEquals (p : Party) : Guard := .all [
  .fact "Ein gesetzlicher Vertreter hat sich ein Verschulden zuziehen lassen" p.statutoryRepresentativeAtFault
    [representativeFaultSource, civilDeterminationSource]]

def Party.betreuerGeneralRules (p : Party) : Guard := .all [
  .fact "Für die Partei ist ein Betreuer bestellt" p.betreuerAppointed [betreuerGeneralSource]]

def Party.exclusivityEffect (p : Party) : Guard := .all [
  .fact "Für die Partei ist ein Betreuer bestellt" p.betreuerAppointed [betreuerGeneralSource],
  .fact "Die Ausschließlichkeitserklärung des Betreuers ist beim Prozessgericht eingegangen"
    p.exclusivityDeclarationReceived [exclusivitySource]]

def Party.specialActValid (p : Party) : Guard := .all [
  .fact "Für die Prozesshandlung ist nach bürgerlichem Recht eine besondere Ermächtigung erforderlich"
    p.specialAuthorisationRequired [specialActSource, civilDeterminationSource],
  .any [
    .fact "Die Ermächtigung zur Prozessführung ist im Allgemeinen erteilt" p.generalAuthorisationGranted [specialActSource],
    .fact "Die Prozessführung ist auch ohne besondere Ermächtigung im Allgemeinen statthaft"
      p.generalConductWithoutAuthorisationPermitted [specialActSource]]]

def Party.foreignCapacityEquals (p : Party) : Guard := .all [
  .check "Die Partei ist bezeichnet" !p.person.isEmpty,
  .fact "Der Partei fehlt nach dem Recht ihres Landes die Prozessfähigkeit" p.foreignLacksHomeCapacity [foreignSource],
  .fact "Der Partei steht nach dem Recht des Prozessgerichts die Prozessfähigkeit zu" p.courtLawGrantsCapacity [foreignSource]]

def Party.courtConsidersExOfficio (p : Party) : Guard := .all [
  .fact "Ein Mangel der Parteifähigkeit, Prozessfähigkeit, Legitimation eines gesetzlichen Vertreters oder erforderlichen Ermächtigung liegt vor"
    p.capacityDefectPresent [exOfficioSource]]

def Party.provisionalAdmission (p : Party) : Guard := .all [
  .fact "Mit dem Verzug ist Gefahr für die Partei verbunden" p.dangerInDelay [provisionalSource],
  .fact "Zulassung mit Vorbehalt der Beseitigung des Mangels wird begehrt" p.provisionalAdmissionRequested [provisionalSource]]

def Party.prozesspfleger (p : Party) : Guard := .all [
  .fact "Die nicht prozessfähige Partei soll verklagt werden" p.toBeSuedAsNonProcessCapable [pflegerSource],
  .deny (.fact "Die Partei hat einen gesetzlichen Vertreter" p.hasStatutoryRepresentative [pflegerSource]),
  .fact "Mit dem Verzug ist Gefahr verbunden" p.dangerInDelay [pflegerSource],
  .fact "Die Bestellung eines besonderen Vertreters ist beantragt" p.pflegerApplicationMade [pflegerSource]]

def Party.findings (p : Party) : List (Branch String) := [
  ⟨"party-capacity", [partySource], p.person, "Die Partei ist parteifähig", p.parteifaehig, none⟩,
  ⟨"process-capacity", [civilDeterminationSource, contractCapacitySource], p.person,
    "Die Partei ist insoweit prozessfähig, als sie sich durch Verträge verpflichten kann", p.prozessfaehig, none⟩,
  ⟨"representative-fault", [representativeFaultSource, civilDeterminationSource], p.person,
    "Das Verschulden des gesetzlichen Vertreters steht dem Verschulden der Partei gleich", p.representativeFaultEquals, none⟩,
  ⟨"betreuer-general", [betreuerGeneralSource], p.person,
    "Die Prozessfähigkeit richtet sich nach den allgemeinen Vorschriften", p.betreuerGeneralRules, none⟩,
  ⟨"exclusivity-effect", [betreuerGeneralSource, exclusivitySource], p.person,
    "Der Betreute steht für den weiteren Rechtsstreit einer nicht prozessfähigen Person gleich", p.exclusivityEffect, none⟩,
  ⟨"special-act", [specialActSource, civilDeterminationSource], p.person,
    "Die einzelne Prozesshandlung ist ohne besondere Ermächtigung gültig", p.specialActValid, none⟩,
  ⟨"foreign-capacity", [foreignSource], p.person,
    "Die ausländische Partei gilt als prozessfähig", p.foreignCapacityEquals, none⟩,
  ⟨"ex-officio", [exOfficioSource], p.person,
    "Das Gericht berücksichtigt den Mangel von Amts wegen", p.courtConsidersExOfficio, none⟩,
  ⟨"provisional-admission", [provisionalSource], p.person,
    "Zulassung zur Prozessführung mit Vorbehalt der Beseitigung des Mangels", p.provisionalAdmission, none⟩,
  ⟨"prozesspfleger", [pflegerSource], p.person,
    "Bestellung eines besonderen Vertreters bis zum Eintritt des gesetzlichen Vertreters", p.prozesspfleger, none⟩]

namespace Examples

def capableAdult : Party := { person := "Anna Aktiv", legallyCapable := .yes, canBindByContract := .yes }
def incapableParty : Party := { capableAdult with person := "Ben Bindungslos", canBindByContract := .no }
def foreignParty : Party := { capableAdult with person := "Clara Ausland", foreignLacksHomeCapacity := .yes, courtLawGrantsCapacity := .yes }
def betreuterParty : Party := { capableAdult with person := "Dora Betreut", betreuerAppointed := .yes, exclusivityDeclarationReceived := .yes, canBindByContract := .unknown }
def specialActParty : Party := { capableAdult with person := "Egon Ermächtigt", specialAuthorisationRequired := .yes, generalAuthorisationGranted := .yes }
def defectParty : Party := { capableAdult with person := "Fritz Mangel", capacityDefectPresent := .yes, dangerInDelay := .yes, provisionalAdmissionRequested := .yes, canBindByContract := .unknown }
def pflegerParty : Party := { capableAdult with person := "Greta Vertretenlos", toBeSuedAsNonProcessCapable := .yes, hasStatutoryRepresentative := .no, dangerInDelay := .yes, pflegerApplicationMade := .yes, canBindByContract := .no }
def repFaultParty : Party := { capableAdult with person := "Hans Vertreter", statutoryRepresentativeAtFault := .yes }

theorem capacityBasicsChecked :
    capableAdult.parteifaehig.established ∧ capableAdult.prozessfaehig.established ∧
    incapableParty.parteifaehig.established ∧ incapableParty.prozessfaehig.established = false ∧
    foreignParty.foreignCapacityEquals.established ∧
    ({ capableAdult with courtLawGrantsCapacity := .no } : Party).foreignCapacityEquals.established = false := by
  decide

theorem representationLimitsChecked :
    betreuterParty.betreuerGeneralRules.established ∧ betreuterParty.exclusivityEffect.established ∧
    specialActParty.specialActValid.established ∧ repFaultParty.representativeFaultEquals.established ∧
    ({ specialActParty with generalAuthorisationGranted := .no, generalConductWithoutAuthorisationPermitted := .no } : Party).specialActValid.established = false := by
  decide

theorem courtDutyAndPflegerChecked :
    defectParty.courtConsidersExOfficio.established ∧ defectParty.provisionalAdmission.established ∧
    pflegerParty.prozesspfleger.established ∧
    ({ pflegerParty with hasStatutoryRepresentative := .yes } : Party).prozesspfleger.established = false := by
  decide

private def demo (id description : String) (p : Party) : PackageCase :=
  ⟨"zpo-" ++ id, description, p.findings, none, [],
    ["Rechtsfähigkeit, BGB-Geschäftsfähigkeit und Vertretungsverhältnisse sind als Prämissen festgestellt."]⟩

def cases : List PackageCase := [
  demo "party-capable" "Rechtsfähige und vertragsfähige Partei." capableAdult,
  demo "party-incapable" "Rechtsfähig, aber nach der BGB-Prämisse nicht vertragsfähig." incapableParty,
  demo "party-foreign" "Ausländerin ohne Heimat-Prozessfähigkeit, mit Prozessfähigkeit nach Gerichtsortsrecht." foreignParty,
  demo "party-betreuer" "Betreute Partei nach Eingang der Ausschließlichkeitserklärung." betreuterParty,
  demo "party-special-act" "Prozesshandlung mit allgemeiner Ermächtigung." specialActParty,
  demo "party-defect" "Behebbarer Mangel bei Gefahr im Verzug." defectParty,
  demo "party-pfleger" "Nicht prozessfähige Beklagtenseite ohne gesetzlichen Vertreter." pflegerParty,
  demo "party-rep-fault" "Verschulden eines gesetzlichen Vertreters." repFaultParty
]

end Examples

def package : Package := ⟨"party-capacity",
  "Parteifähigkeit, Prozessfähigkeit und Vertretung (§§ 50–57 ZPO)", Examples.cases⟩

end GermanLegalLean.ZPO.PartyCapacity
