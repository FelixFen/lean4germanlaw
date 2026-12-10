import GermanLegalLean.Statutes.BGB.PartnershipDissolutionRegister
import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.BGB.PartnershipDissolutionRegisterCases

open PartnershipFormationAndSeat (Company Ref Registration)
open PartnershipDissolutionGrounds (CompanyEvent GroundEvidence PartnerStructure)
open PartnershipDissolutionRegister
open PartnershipRegistration (Filing FilingParticipation)
open PerformanceBreach (Occurrence)
open Obligations (Datum)

def event (name : String) (time : Tick) : Occurrence := ⟨name,time,.yes⟩

def company : Company :=
  let ref : Ref := ⟨"Bootshaus GbR","Bootshausgesellschaft G9"⟩
  let origin := event "Wirksamer Vertragsabschluss G9" 100
  ⟨⟨ref,origin,["Hafen GmbH","Boot GmbH","Ada"],"Betrieb des Bootshauses",900,.yes,.yes,.yes⟩,
    .found (some ⟨ref,origin,.yes,.unknown,.yes,.no,.unknown⟩),.found none⟩

def entry (when : Tick := 110) : Registration := ⟨company.formation.ref,.society,"Amtsgericht Hafen","GsR 250",event "Registrierung GsR 250" when,
  .yes,.found 800,.yes,.yes,.unknown⟩

private def point (name : String) (time : Tick) : CompanyEvent := ⟨company.formation.ref,event name time,.unknown⟩

def termDissolution : Dissolution := ⟨company,.externalFacts (.expiration ⟨point "Ablauf der aktuellen Laufzeit L1" 240,"Laufzeitklausel L1",.yes⟩),.yes⟩

def opened : Dissolution := ⟨company,.externalFacts (.opening ⟨point "Insolvenzeröffnung 5 IN 49" 230,"Insolvenzgericht Hafen","5 IN 49",company.formation.ref,.yes⟩),.yes⟩

private def corporations (time : Tick) : PartnerStructure :=
  ⟨⟨company.formation.ref,time,[⟨"Hafen GmbH",.legalEntity,.yes,.yes⟩,⟨"Boot GmbH",.legalEntity,.yes,.yes⟩],.yes⟩,[]⟩

private def refusal : Dissolution :=
  let denied := point "Abweisung mangels Masse 8 IN 8" 180
  let final := point "Rechtskraft der Abweisung 8 IN 8" 210
  let reason := GroundEvidence.finalRefusal ⟨denied,"Beschluss 8 IN 8","8 IN 8","Insolvenzgericht Hafen",company.formation.ref,final,
      .yes,.unknown,.yes,.unknown,.unknown⟩ (corporations 210)
  ⟨company,.externalFacts reason,.yes⟩

private def erased : Dissolution :=
  let reason := GroundEvidence.deletion ⟨point "Tatsächliche Löschung GsR 250" 250,entry 110,"Amtsgericht Hafen","Löschungsverfügung 250 B",.yes,.yes,.unknown,.unknown⟩ (corporations 250)
  ⟨company,.externalFacts reason,.yes⟩

private def deceased : Dissolution :=
  ⟨company,.externalFacts (.additional ⟨point "Tatsächlicher Tod von Ada" 235,"Auflösungsklausel § 18 G9",.death "Ada" .yes,.yes,.yes⟩),.yes⟩

private def matter (d : Dissolution) : RegisterMatter := ⟨d,.entered (entry 110),d.key.time⟩

private def receivedApplication (id : String) (atTime : Tick) : Filing :=
  ⟨company.formation.ref,id,"Amtsgericht Hafen",atTime,.found (some (event s!"Gerichtlicher Eingang {id}" atTime))⟩

private def participant (a : Filing) (who : String) : FilingParticipation :=
  ⟨a.ref,a.identity,who,event s!"Mitwirkung {who} für {a.identity}" (a.atTime - 3),.yes,.unknown⟩

def registerFiling (id : String) (when : Tick) (subject : FilingSubject) (nonHeirs : List String) (heirs : List String := []) : FilingRecord :=
  let filing := receivedApplication id when
  ⟨filing,subject,⟨filing.ref,filing.identity,filing.atTime,nonHeirs,heirs,.yes⟩,
    (nonHeirs ++ heirs).map (participant filing),.yes,.yes,.unknown⟩

private def filed (d : Dissolution) : FilingRecord := registerFiling "A 251" 320 (.dissolution d.key) ["Hafen GmbH","Boot GmbH","Ada"]

private def conflictingFiling : FilingRecord :=
  let a := filed termDissolution
  let denied := {participant a.act "Hafen GmbH" with legallyActsForPartyHere := .no}
  {a with participations := denied :: a.participations}

private def withoutHeirs (d : Dissolution) : FilingRecord :=
  let record := registerFiling "A H 252" 330 (.dissolution d.key) ["Hafen GmbH","Boot GmbH"] ["Dana"]
  {record with participations := record.participations.filter (·.forParty != "Dana")}

private def specialObstacle (d : Dissolution) : HeirObstacle := ⟨d.key,"Ada",(withoutHeirs d).act.identity,["Dana"],.yes⟩

private def official (d : Dissolution) : OfficeEntry :=
  ⟨d.key,"Amtsgericht Hafen","GsR 250",event "Deklaratorische Eintragung von Amts wegen" 310,.yes,.yes,.yes,.unknown⟩

private def emit (id subject answer source : String) (guard : Guard) (time : Tick) : Branch String :=
  ⟨id,[source],subject,answer,guard,if guard.established then some time else none⟩

private def review (name description : String) (m : RegisterMatter) (a : FilingRecord)
    (officialRecord : Datum OfficeEntry) (exempt : Datum HeirObstacle) : PackageCase :=
  let d := m.dissolution
  let scope := m.company.formation.ref.company ++ " · " ++ d.key.event
  let officeStatus := officialRecord.checked "Tatsächliche amtliche Eintragung" [insolventSource] (·.performed m)
  let filingTime := a.act.atTime
  let acted := exempt.checked "Konkretes besonderes Hindernis bei der Erbenmitwirkung" [noHeirsSource] (fun x => m.filedWithoutHeirs a x)
  ⟨"V733-" ++ name,description,[
    emit "733-all-partners-owe-application-in-the-ordinary-route" scope
      "Die Auflösung ist von sämtlichen Gesellschaftern zum Gesellschaftsregister anzumelden." ordinarySource m.partnersOweFiling m.assessedAt,
    emit "733-application-was-received-with-all-required-actors" (scope ++ " · " ++ a.act.identity)
      "Die tatsächlich eingegangene Anmeldung belegt die rechtlich wirksame Mitwirkung sämtlicher erforderlicher Gesellschafter." ordinarySource
      (m.partnersFiled a) filingTime,
    emit "733-members-do-not-need-to-file-on-the-insolvency-route" scope
      "Für diese Auflösung auf dem Gesellschaftsinsolvenzweg entfällt die Anmeldung durch die Gesellschafter." insolvencyExceptionSource
      m.membersExcusedInInsolvencyRoute m.assessedAt,
    emit "733-authority-must-enter-dissolution-and-cause-ex-officio" scope
      "Das zuständige Registergericht muss sowohl die Auflösung als auch den konkret zugeordneten Auflösungsgrund von Amts wegen eintragen." insolventSource
      m.courtMustEnter m.assessedAt,
    ⟨"733-authority-actually-entered-dissolution-and-cause",[insolventSource],scope,
      "Der zugeordnete amtliche Eintrag enthält tatsächlich die Auflösung und ihren geprüften Grund.",officeStatus,
      if officeStatus.established then officialRecord.value?.map (·.entered.atTime) else none⟩,
    emit "733-dissolution-record-is-dispensed-with-on-deletion" scope
      "Nach der wirksamen Löschung wegen Vermögenslosigkeit entfällt die eigene Eintragung der Auflösung." noRecordSource m.entryDispensedWith d.key.time,
    ⟨"733-application-may-omit-the-exact-necessary-heirs",[noHeirsSource],scope ++ " · " ++ a.act.identity,
      "Die konkrete Anmeldung darf wegen der festgestellten besonderen Hindernisse ohne Mitwirkung der betroffenen Erben erfolgen.",
      exempt.checked "Konkretes besonderes Hindernis bei der Erbenmitwirkung" [noHeirsSource] (fun x => x.mayOmit m a),none⟩,
    emit "733-application-was-valid-without-heirs" (scope ++ " · " ++ a.act.identity)
      "Die wirksam eingegangene Anmeldung erfüllt die Anforderungen bei erlaubter fehlender Erbenmitwirkung." noHeirsSource acted filingTime
  ],some m.company.formation.asOf,[],[
    "Auflösungswirkung und Inhalt des für diese Gesellschaft betroffenen Registereintrags stammen aus jeweils bezeichneten Akten. Der gerichtliche Eingang und die rechtliche Mitwirkung werden gesondert geprüft."]⟩

set_option maxRecDepth 17000
set_option maxHeartbeats 1350000

theorem ordinary_application_requires_assigned_register_and_all_required_partners :
    let m := matter termDissolution
    let a := filed termDissolution
    m.partnersOweFiling.established = true ∧
    (m.partnersFiled a).established = true ∧
    (m.partnersFiled {a with participations := a.participations.tail}).established false = true ∧
    ({m with registered := .notEntered company.formation.ref .society m.assessedAt .yes}.partnersOweFiling).established false = true := by decide +kernel

theorem identical_act_cannot_be_used_when_its_legal_allocation_is_disputed :
    let m := matter termDissolution
    let separate := {participant conflictingFiling.act "Hafen GmbH" with acted := event "Selbständige wirksame zweite Mitwirkung" 318}
    (m.partnersFiled conflictingFiling).established = false ∧
    (m.partnersFiled conflictingFiling).established false = false ∧
    (m.partnersFiled conflictingFiling).premises.any (fun p => p.evidence == Evidence.disputed) = true ∧
    (m.partnersFiled {conflictingFiling with participations := separate :: conflictingFiling.participations}).established = true ∧
    (m.partnersOweFiling).established = true := by decide +kernel

theorem insolvency_requires_ex_officio_registration_of_both_dissolution_and_its_exact_cause :
    let m := matter opened
    let actual := official opened
    m.courtMustEnter.established = true ∧
    m.partnersOweFiling.established false = true ∧
    m.membersExcusedInInsolvencyRoute.established = true ∧
    (actual.performed m).established = true ∧
    ({actual with recordsIndividuallyIdentifiedGround := .no}.performed m).established false = true ∧
    ({actual with dissolution := refusal.key}.performed m).established false = true ∧
    (matter refusal).courtMustEnter.established = true := by decide +kernel

theorem completed_deletion_needs_no_distinct_dissolution_entry :
    let m := {matter erased with registered := .unknown}
    m.entryDispensedWith.established = true ∧
    m.partnersOweFiling.established false = true ∧
    m.courtMustEnter.established false = true := by decide +kernel

theorem omitting_heirs_needs_this_death_and_the_particular_obstacle :
    let m := matter deceased
    let a := withoutHeirs deceased
    let exception := specialObstacle deceased
    (m.partnersFiled a).established false = true ∧
    (m.filedWithoutHeirs a exception).established = true ∧
    (m.filedWithoutHeirs a {exception with specialObstaclesForAllTheseHeirsAtFiling := .no}).established false = true ∧
    (m.filedWithoutHeirs a {exception with affectedHeirs := ["Fremder Erbe"]}).established false = true ∧
    ((matter termDissolution).filedWithoutHeirs (withoutHeirs termDissolution) (specialObstacle termDissolution)).established false = true := by decide +kernel

def package : Package := ⟨"partnership-dissolution-register","Anmeldung der Auflösung einer eingetragenen GbR",[
  review "eingetragene-gbr-alle-melden" "Der vereinbarte Zeitraum endet. Die prüfbare Registeranmeldung trägt die Mitwirkung aller Gesellschafter." (matter termDissolution) (filed termDissolution) .unknown .unknown,
  (let a := filed termDissolution
   review "ein-gesellschafter-fehlt" "Die beurteilte vollständige Anmeldeakte lässt eine erforderliche Person unbeteiligt." (matter termDissolution) {a with participations := a.participations.tail} .unknown .unknown),
  review "mitwirkung-derselben-person-streitig" "Zwei Belege bewerten dieselbe Handlung der Hafen GmbH für genau diese Anmeldung gegensätzlich. Die gesetzliche Pflicht zur Anmeldung bleibt bestehen." (matter termDissolution) conflictingFiling .unknown .unknown,
  (let m := matter termDissolution
   review "gbr-nicht-eingetragen" "Die Auflösung ist bewirkt. Ein Eintrag im Gesellschaftsregister ist zum maßgeblichen Zeitpunkt ausdrücklich ausgeschlossen." {m with registered := .notEntered company.formation.ref .society m.assessedAt .yes} (filed termDissolution) .unknown .unknown),
  review "gesellschaftsinsolvenz-amtlicher-vollzug" "Das Registergericht hat nach der konkret wirksamen Insolvenzeröffnung von Amts wegen sowohl Auflösung als auch ihren zugeordneten Grund eingetragen." (matter opened) (filed opened) (.found (official opened)) .unknown,
  review "amtlicher-eintrag-ohne-aufloesungsgrund" "Der Registerzusatz von Amts wegen ist belegt, inhaltlich fehlt jedoch der geprüfte Grund." (matter opened) (filed opened) (.found {official opened with recordsIndividuallyIdentifiedGround := .no}) .unknown,
  review "abweisung-mangels-masse-rechtskraeftig" "Die Auflösung beruht auf der rechtskräftigen Abweisung der Gesellschaftsinsolvenz mangels Masse. Das Registergericht muss von Amts wegen tätig werden." (matter refusal) (filed refusal) (.found (official refusal)) .unknown,
  review "loeschung-statt-eigenem-aufloesungseintrag" "Die wirksame Löschung wegen Vermögenslosigkeit ist belegt. Eine weitere Eintragung der Auflösung entfällt." {matter erased with registered := .unknown} (filed erased) .unknown .unknown,
  review "tod-besonderes-hindernis" "Die vertraglich todabhängige Auflösung ist eingetreten. Bei der bezeichneten Erbin besteht ein besonderes Hindernis. Beide anderen Gesellschafter haben die richtige Anmeldung abgegeben." (matter deceased) (withoutHeirs deceased) .unknown (.found (specialObstacle deceased)),
  review "tod-kein-besonderes-hindernis" "Dieselbe Erbin fehlt, obwohl ihr nach rechtlicher Prüfung kein besonderes Hindernis entgegensteht." (matter deceased) (withoutHeirs deceased) .unknown (.found {specialObstacle deceased with specialObstaclesForAllTheseHeirsAtFiling := .no}),
  review "tod-hindernis-fremder-erbe" "Das festgestellte Hindernis betrifft einen anderen Erben als diejenige Person, deren Mitwirkung hier erforderlich wäre." (matter deceased) (withoutHeirs deceased) .unknown (.found {specialObstacle deceased with affectedHeirs := ["Fremder Erbe"]})
]⟩

end GermanLegalLean.BGB.PartnershipDissolutionRegisterCases
