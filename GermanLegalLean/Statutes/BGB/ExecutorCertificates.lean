import GermanLegalLean.Statutes.BGB.InheritanceCertificateReliance
import GermanLegalLean.Statutes.BGB.TestamentaryExecutorHeirRelation

namespace GermanLegalLean.BGB.ExecutorCertificates

open CompulsoryShareBasics (fact gap emit)
open CompulsoryShareDeprivation (strictlyBefore)
open PerformanceBreach (Occurrence)
open InheritanceCertificates (Estate Certificate DocumentKey ErrorReview LifeOfCertificate Possession DecisionStatus)
open InheritanceCertificateReliance (TrafficAct Knowledge OrderReview)
open TestamentaryExecutorAssumption (AppointmentRef)
open TestamentaryExecutorDuties (OfficeState)

abbrev issueSource := "bgb.2368.1.executor-can-request-a-certificate-of-the-specific-appointment"
abbrev analogySource := "bgb.2368.2.inheritance-certificate-rules-apply-correspondingly"
abbrev expirySource := "bgb.2368.2.certificate-loses-effect-on-termination-of-the-specific-office"

def officeConnectedWith (o : OfficeState) (e : Estate) : Bool :=
  o.context.key.caseId == e.caseId && o.context.estate == e.estate && o.context.will.testator == e.decedent &&
  o.context.probateCourt == e.probateCourt && o.context.asOf == e.asOf

structure Application where
  estate : Estate
  office : OfficeState
  applicant : String
  applicationId : String
  received : Occurrence
  filedByOrForThisExecutor : Evidence := .unknown
  applicationAndProofRequirementsUnderFamFG354Met : Evidence := .unknown

def Application.eligible (a : Application) : Guard := .all [
  a.estate.competent issueSource,a.office.operative [issueSource],
  .check "Das ausgeübte Amt ist genau der Person und dem Nachlass zugeordnet und bei diesem Antrag festgestellt"
    (officeConnectedWith a.office a.estate && a.office.atTime == a.received.atTime &&
      a.applicant == a.office.accepted.person && !a.received.name.isEmpty && !a.applicationId.isEmpty),
  a.received.observed a.estate.asOf "Antrag dieses Testamentsvollstreckers auf Zeugnis über die konkrete Ernennung" [issueSource],
  fact issueSource "Der vorliegende Antrag wurde wirksam von oder für den konkret amtierenden Testamentsvollstrecker gestellt" a.filedByOrForThisExecutor,
  fact issueSource "Die anwendbaren FamFG-Anforderungen an den Antrag über dieses Amt sind geprüft" a.applicationAndProofRequirementsUnderFamFG354Met]

structure Issuance where
  application : Application
  certificate : Certificate
  order : InheritanceCertificates.IssuanceDecision
  appointmentExtentAccuratelyReportedIncludingRequiredLimitations : Evidence := .unknown
  officeAtIssue : Option OfficeState := none

def Issuance.readyAndIssued (r : Issuance) : Guard :=
  let a := r.application
  let c := r.certificate
  let plan : InheritanceCertificates.Application := ⟨a.estate,a.applicant,a.applicant,a.applicationId,a.received,
    .unknown,.unknown,.unknown,.estate,.unknown⟩
  .all [a.eligible,r.order.ready plan,c.existedBy a.estate.asOf analogySource,c.decoded analogySource,
    .check "Zeugnis gibt genau die beantragte, für diese Person und diesen Nachlass konkret bezeichnete Ernennung wieder"
      (officeConnectedWith a.office c.estate && c.issuedTo == a.applicant && c.identifiesOffice a.office.ref),
    r.officeAtIssue.elim (gap analogySource "Fortbestand genau dieses Amts bei tatsächlicher Erteilung ist getrennt festgestellt") (fun office => .all [
      .check "Die Fortbestandsakte prüft die genau beantragte Amtsstellung zum Zeitpunkt der dokumentierten Erteilung"
        (office.ref == a.office.ref && officeConnectedWith office c.estate && office.atTime == c.issued.atTime),
      office.operative [analogySource]]),
    (match r.order.status with
     | .common _ => strictlyBefore r.order.ruling c.issued analogySource "Ausgabe des Zeugnisses folgt dem konkreten Beschluss"
     | .inOpposition final _ => strictlyBefore final c.issued analogySource "Ausgabe des Zeugnisses folgt der Rechtskraft im konkreten Verfahren"
     | _ => gap analogySource "Maßgeblicher Beschluss ist beim geltenden Zeitbezug festgestellt"),
    fact analogySource "Umfang der Ernennung einschließlich der nach § 354 Absatz 2 FamFG nötigen Angaben ist im konkreten Zeugnis bestätigt"
      r.appointmentExtentAccuratelyReportedIncludingRequiredLimitations]

def Issuance.findings (r : Issuance) : List (Branch String) :=
  let a := r.application
  let c := r.certificate
  let subject := a.estate.estate ++ " · " ++ a.applicant ++ " · " ++ a.office.ref.id ++ " · " ++ a.applicationId
  [emit "2368-incumbent-can-demand-a-certificate-of-this-appointment" subject
    "Der konkret amtierende Testamentsvollstrecker kann auf seinen zugeordneten Antrag ein Zeugnis über diese Ernennung verlangen."
    issueSource a.eligible,
   emit "2368-corresponding-rules-on-issuance-and-the-specific-certificate-content" (subject ++ " · " ++ c.version)
    "Die tatsächliche Erteilung gerade dieses Zeugnisses ist unter entsprechender Anwendung der Erbscheinvorschriften zum Beschluss und zum Zeugnisinhalt ausgewertet."
    analogySource r.readyAndIssued (some c.issued.atTime)]

structure Termination where
  document : DocumentKey
  ending : TestamentaryExecutorHeirRelation.OfficeEnd
  deriving Repr

def Termination.endsOffice (t : Termination) (c : Certificate) (when : Tick) : Guard :=
  if t.document != c.key || !c.identifiesOffice t.ending.office then
    gap expirySource "Das mögliche Amtsende ist genau dem im Zeugnis ausgewiesenen Amt zugeordnet"
  else .all [
    .check "Person und tatsächliches Ende der konkret bezeichneten Ernennung sind eindeutig zugeordnet"
      (t.ending.formerExecutor == t.ending.office.person && t.ending.office.key.estate == c.estate.estate &&
        t.ending.office.key.caseId == c.estate.caseId && t.ending.office.key.testator == c.estate.decedent &&
        !t.ending.event.name.isEmpty && when ≤ c.estate.asOf),
    (if c.issued.established == .yes && t.ending.event.established == .yes && c.issued.name == t.ending.event.name then
      fact expirySource "Erteilung und Amtsende sind widersprüchlich unter derselben Ereigniskennung eingetragen" .disputed
     else .top),
    t.ending.event.observed when "Beendigung der konkret ausgewiesenen Ernennung" [expirySource],
    fact expirySource "Die Maßnahme oder das Ereignis hat diese Amtsstellung rechtlich beendet" t.ending.legallyEndsExactlyThisOffice]

def Termination.expires (t : Termination) (c : Certificate) (when : Tick) : Guard := .all [
  c.existedBy when expirySource,t.endsOffice c when,
  strictlyBefore c.issued t.ending.event expirySource "Zeugnis war vor seinem Kraftloswerden bereits tatsächlich erteilt"]

inductive Amtsdauer where
  | ended (t : Termination)
  | noEndForThisAppointment (d : DocumentKey) (office : AppointmentRef) (checkedThrough : Tick) (basedOnCompleteRecord : Evidence)
  | unknown | disputed
  deriving Repr

def Amtsdauer.operative (h : Amtsdauer) (c : Certificate) (when : Tick) : Guard :=
  match h with
  | .ended t =>
    let verified := t.endsOffice c c.estate.asOf
    if verified.established then .atom ⟨"Das konkrete Amt endet erst nach dem für das Zeugnis geprüften Zeitzeichen",
      if when < t.ending.event.atTime then .yes else .no,.comparison,[expirySource]⟩
    else if verified.gaps.any (·.evidence == .disputed) then fact expirySource "Beendigung dieses konkreten Amts ist streitig" .disputed
    else gap expirySource "Zeitliche Geltung des Testamentsvollstreckerzeugnisses ist geklärt"
  | .noEndForThisAppointment d o checked complete =>
    if d == c.key && c.identifiesOffice o && when ≤ checked && checked ≤ c.estate.asOf then
      fact expirySource "Rechtlich erhebliche Beendigungsereignisse dieses konkreten Amts sind bis zum geprüften Stichtag ausgeschlossen" complete
    else gap expirySource "Verlaufsakte ist genau dieser Ernennung und dem konkreten Prüfzeitpunkt zugeordnet"
  | .unknown => gap expirySource "Der zeitliche Verlauf des konkret bescheinigten Amts ist für diesen Zeitpunkt ermittelt"
  | .disputed => fact expirySource "Zeitliche Geltung der konkret ausgewiesenen Ernennung ist streitig" .disputed

structure OfficeCertificate where
  certificate : Certificate
  certificateLife : LifeOfCertificate
  officeLife : Amtsdauer
  deriving Repr

def OfficeCertificate.available (v : OfficeCertificate) (when : Tick) : Guard :=
  let c := v.certificate
  .all [.check "Es ist tatsächlich ein Zeugnis über eine konkret bezeichnete Testamentsvollstreckerernennung"
      (c.contents.kind == .executorship),
    c.decoded analogySource,v.certificateLife.available c when analogySource,v.officeLife.operative c when]

def OfficeCertificate.termination (v : OfficeCertificate) : Guard := match v.officeLife with
  | .ended t => t.expires v.certificate v.certificate.estate.asOf
  | .unknown => gap expirySource "Für die bezeugte Ernennung ist ein konkret wirksames Amtsende festgestellt"
  | .disputed => fact expirySource "Amtsende der konkret ausgewiesenen Ernennung ist streitig" .disputed
  | .noEndForThisAppointment d o when known =>
    if d == v.certificate.key && v.certificate.identifiesOffice o && when == v.certificate.estate.asOf then
      .deny (fact expirySource "Ein die konkrete Ernennung beendender Vorgang ist für den hier maßgeblichen Zeitpunkt ausgeschlossen" known)
    else gap expirySource "Prüfung eines Amtsendes betrifft genau dieses Zeugnis und den ausgewerteten Zeitpunkt"

def OfficeCertificate.statusFindings (v : OfficeCertificate) : List (Branch String) :=
  let c := v.certificate
  let subject := c.estate.estate ++ " · " ++ c.version ++ " · " ++ String.intercalate ", " c.contents.holders
  let time := match v.officeLife with | .ended t => some t.ending.event.atTime | _ => none
  [emit "2368-the-specific-certificate-loses-effect-on-termination-of-office" subject
    "Das Zeugnis über dieses genau bezeichnete Amt ist mit dessen wirksamer Beendigung kraftlos."
    expirySource v.termination time,
   emit "2368-corresponding-presumption-follows-the-current-certificate" subject
    "Der konkret ausgewiesene Umfang dieses noch geltenden Zeugnisses trägt die entsprechende widerlegbare Vermutung für die ausgewiesene Testamentsvollstreckerstellung."
    analogySource (v.available c.estate.asOf) (some c.estate.asOf)]

structure IncorrectCertificate where
  document : Certificate
  error : ErrorReview
  possessor : Option Possession := none
  claimant : String := ""
  legalStandingForCorrespondingReturn : Evidence := .unknown
  legalStandingForCorrespondingInformation : Evidence := .unknown

def IncorrectCertificate.established (v : IncorrectCertificate) : Guard := .all [
  .check "Die Einziehung wird entsprechend für ein Testamentsvollstreckerzeugnis geprüft"
    (v.document.contents.kind == .executorship),
  v.error.incorrect v.document analogySource]

def IncorrectCertificate.dutyToRecall (v : IncorrectCertificate) : Guard := .all [
  v.document.estate.competent analogySource,v.established]

def IncorrectCertificate.returnClaim (v : IncorrectCertificate) : Guard := .all [
  v.established,
  fact analogySource "Die bezeichnete Person ist für diesen konkret entsprechenden Herausgabeweg rechtlich berechtigt" v.legalStandingForCorrespondingReturn,
  v.possessor.elim (gap analogySource "Tatsächlicher Besitzer des konkret unrichtigen Zeugnisses ist bestimmt") (fun p => .all [
    p.returnSubject v.document v.document.estate.asOf analogySource,
    .check "Berechtigte Person und tatsächlicher Besitzer sind bestimmt und verschieden" (!v.claimant.isEmpty && v.claimant != p.currentHolder)])]

def IncorrectCertificate.informationClaim (v : IncorrectCertificate) : Guard := .all [
  v.established,
  .check "Die für diesen Anspruch bezeichnete Person und der ursprüngliche Erteilungsempfänger sind verschieden"
    (!v.claimant.isEmpty && v.claimant != v.document.issuedTo),
  fact analogySource "Die bezeichnete Person ist für diesen konkret entsprechenden Auskunftsweg rechtlich berechtigt"
    v.legalStandingForCorrespondingInformation]

def IncorrectCertificate.findings (v : IncorrectCertificate) : List (Branch String) :=
  let c := v.document
  let context := c.estate.estate ++ " · " ++ c.version ++ " · " ++ v.claimant
  [emit "2368-corresponding-withdrawal-rule-for-the-specific-inaccurate-certificate" (context ++ " · " ++ c.estate.probateCourt)
    "Das Nachlassgericht muss das konkret unrichtige Testamentsvollstreckerzeugnis unter entsprechender Anwendung der Einziehungsregel einziehen."
    analogySource v.dutyToRecall,
   emit "2368-corresponding-return-claim-against-the-specified-holder" (context ++ " · " ++ v.possessor.elim "" (·.currentHolder))
    "Unter der hier belegten entsprechenden Anspruchsberechtigung wird Herausgabe der Urkunde an das Nachlassgericht verlangt."
    analogySource v.returnClaim,
   emit "2368-corresponding-information-claim-against-the-original-recipient" (context ++ " · " ++ c.issuedTo)
    "Unter der hier belegten entsprechenden Anspruchsberechtigung hat die Stelle des ursprünglichen Erteilungsempfängers Auskunft zu geben."
    analogySource v.informationClaim]

structure Reliance where
  viewed : OfficeCertificate
  act : TrafficAct
  orders : OrderReview
  knowledge : Knowledge
  checkedScopeOfAnActPossibleThroughThisTypeOfExecutorOffice : Evidence := .unknown
  deriving Repr

def Reliance.common (r : Reliance) : Guard :=
  let c := r.viewed.certificate
  let a := r.act
  .all [r.viewed.available a.transaction.atTime,a.target.within c analogySource,
    .check "Zeugnis und Vorgang betreffen den Nachlass desselben Erblassers und die darin tatsächlich ausgewiesene Person"
      (c.estate.decedent == a.estate.decedent && c.estate.asOf == a.estate.asOf && c.contents.holders == [a.apparent]),
    strictlyBefore c.issued a.transaction analogySource "Das ausgegebene Testamentsvollstreckerzeugnis liegt vor dem konkret getrennten Rechtsgeschäft",
    r.orders.compatible c a analogySource,r.knowledge.admits c a,
    fact analogySource "Der konkret geprüfte Vorgang kann der im Zeugnis ausgewiesenen Amtsart und den dafür einschlägigen Regeln unterfallen"
      r.checkedScopeOfAnActPossibleThroughThisTypeOfExecutorOffice]

def Reliance.protected (r : Reliance) : Guard := .all [r.common,r.act.covered]

def Reliance.finding (r : Reliance) : Branch String :=
  let c := r.viewed.certificate
  let a := r.act
  emit "2368-corresponding-public-reliance-for-the-specified-executor-act"
    (c.version ++ " · " ++ a.other ++ " · " ++ a.apparent ++ " · " ++ a.target.id ++ " · " ++ a.direction.description)
    "Im konkret geprüften Vorgang gilt zugunsten des Dritten der bezeugte Umfang der Testamentsvollstreckerstellung entsprechend den Erbscheinvorschriften."
    analogySource r.protected (some a.transaction.atTime)

namespace Examples

open InheritanceCertificates.Examples (estate courtEvent acceptedOffice)

def hired : OfficeState := acceptedOffice 172
def applied : Application := ⟨estate,hired,hired.accepted.person,"Antrag des ernannten Vollstreckers A26",
  courtEvent "Zugang des Antrags A26" hired.atTime,.yes,.yes⟩
def record : Certificate := ⟨estate,"Testamentsvollstreckerzeugnis V32",courtEvent "Ausfertigung von V32" 320,
  hired.accepted.person,.executor ⟨hired.accepted.person,hired.ref⟩,.estate,[],.yes,.yes⟩
private def courtOrder : InheritanceCertificates.IssuanceDecision := ⟨estate.estate,estate.probateCourt,applied.applicationId,
  courtEvent "Gerichtlicher Beschlusszeugnis V32" 275,.yes,.yes,.common .yes⟩
private def issuance : Issuance := ⟨applied,record,courtOrder,.yes,some (acceptedOffice 320)⟩
private def noProvedOfficeAtIssue : Issuance := {issuance with officeAtIssue := none}
private def endedByDelivery : Issuance := {issuance with officeAtIssue := some {acceptedOffice 320 with stillHoldsThisOfficeAtTime := .no}}

private def noWithdrawal : LifeOfCertificate := .noInvalidationFoundThroughout record.key estate.asOf .yes
private def endOfThisOffice : Termination := ⟨record.key,⟨hired.ref,hired.accepted.person,.otherThanRevocation,
  courtEvent "Festgestellte Beendigung dieses Amts" 565,.yes⟩⟩
private def terminated : OfficeCertificate := ⟨record,noWithdrawal,.ended endOfThisOffice⟩
private def ongoing : OfficeCertificate := ⟨record,noWithdrawal,.noEndForThisAppointment record.key hired.ref estate.asOf .yes⟩
private def foreignOffice : OfficeCertificate :=
  let other := {endOfThisOffice with ending.office.id := "Erneute gesonderte Ernennung"}
  {terminated with officeLife := .ended other}
private def copiedIssue : OfficeCertificate := {terminated with officeLife := .ended {endOfThisOffice with ending.event.name := record.issued.name}}
private def certificateNamesAlienAppointment : OfficeCertificate :=
  let office := {hired.ref with key.caseId := "Fremde Nachlassakte",key.estate := "Nicht der geprüfte Nachlass"}
  {ongoing with certificate.contents := .executor ⟨hired.accepted.person,office⟩}

private def transaction (when : Tick) : TrafficAct :=
  let first := InheritanceCertificateReliance.Examples.act
  {first with apparent := hired.accepted.person,transaction := courtEvent "Abwicklung dieses Amtsgeschäfts" when}
private def timing (v : OfficeCertificate) (when : Tick) : Reliance :=
  let a := transaction when
  ⟨v,a,⟨v.certificate.key,a.key,[]⟩,⟨v.certificate.key,a.key,.no,.noneKnownAfterExamination .yes⟩,.yes⟩

private def incorrect : IncorrectCertificate :=
  let error : ErrorReview := ⟨record.key,435,.legallyDetermined "Feststellung zur materiell falschen Angabe über den Amtsumfang"
    (courtEvent "Gerichtliche Prüfung der erstmaligen Ausfertigung" 430) .yes⟩
  let holder : Possession := ⟨record.key,"Späterer Besitzer Bennet",estate.asOf,.yes⟩
  ⟨record,error,some holder,"Die für diesen Anspruch berechtigte Beate",.yes,.yes⟩

set_option maxHeartbeats 70000000
set_option maxRecDepth 18000

theorem executor_certificate_requires_that_the_appointment_exists_at_both_application_and_issue :
    applied.eligible.established && issuance.readyAndIssued.established &&
    !noProvedOfficeAtIssue.readyAndIssued.established && !noProvedOfficeAtIssue.readyAndIssued.established false &&
    endedByDelivery.readyAndIssued.established false := by decide +kernel

theorem certificate_terminates_on_the_linked_office_ending_without_physical_collection :
    terminated.termination.established && (timing terminated 480).protected.established &&
    (timing terminated 707).protected.established false && !foreignOffice.termination.established &&
    copiedIssue.termination.gaps.any (·.evidence == .disputed) &&
    (timing certificateNamesAlienAppointment 480).protected.established false := by decide +kernel

theorem corresponding_return_and_information_use_distinct_proven_parties_and_requirements :
    incorrect.dutyToRecall.established && incorrect.returnClaim.established && incorrect.informationClaim.established &&
    ({incorrect with legalStandingForCorrespondingReturn := .no}).returnClaim.established false &&
    ({incorrect with possessor := none}).informationClaim.established := by decide +kernel

private def row (label description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"ICEX-" ++ label,description,findings,some estate.asOf,[],
    ["Entscheidung über die Erteilung, aktuelles genau bezeichnetes Amt, Urkundeninhalt, Verkehrsakt und etwaige Einziehung werden zeitlich getrennt geprüft."]⟩

def cases : List PackageCase := [
  row "CURRENT-EXECUTOR-REQUESTS-AND-RECEIVES-CERTIFICATE" "Bei Eingang des Antrags und bei Erteilung ist genau dasselbe Amt in diesem Nachlass tatsächlich wirksam." issuance.findings,
  row "OFFICE-AT-CERTIFICATE-ISSUE-OPEN" "Die Antragsberechtigung ist belegt. Eine am Erteilungszeitpunkt laufende konkrete Ernennung ist noch ungeklärt." noProvedOfficeAtIssue.findings,
  row "OFFICE-ALREADY-ENDED-AT-ISSUE" "Die Ausfertigung wird tatsächlich erst nach einem feststehenden Ende des Amts ausgegeben." endedByDelivery.findings,
  row "AUTOMATIC-EXPIRY-ON-ENDING-THE-APPOINTMENT" "Die festgestellte Beendigung erfasst exakt die bezeugte Ernennung. Eine körperliche Einziehung ist für die Zeit bis zur Bewertung ausdrücklich ausgeschlossen." terminated.statusFindings,
  row "THIRD-PARTY-ACT-BEFORE-OFFICE-ENDED" "Die konkrete Verkehrshandlung liegt vor dem Ende der im Zeugnis ausgewiesenen Amtsstellung." [ (timing terminated 480).finding ],
  row "THIRD-PARTY-ACT-AFTER-OFFICE-ENDED" "Die konkret zugeordnete Vollstreckung ist bereits beendet, als die betreffende Person über den Nachlassgegenstand zu verfügen versucht." [ (timing terminated 707).finding ],
  row "END-OF-ANOTHER-APPOINTMENT" "Eine andere Ernennung derselben Person endet. Diese Akte klärt den zeitlichen Bestand der in der konkreten Urkunde ausgewiesenen Stellung noch nicht." foreignOffice.statusFindings,
  row "FOREIGN-DESIGNATION-IN-CERTIFICATE" "Die vorgelegte Ernennung gehört inhaltlich zu einer anderen Nachlassakte." [ (timing certificateNamesAlienAppointment 480).finding ],
  row "CORRESPONDING-WITHDRAWAL-AND-HOLDER-REMEDIES" "Die Ausfertigung ist materiell fehlerhaft. Die Aufgabe des Nachlassgerichts und Herausgabe- und Auskunftsanspruch gegen verschiedene Personen sind separat belegt." incorrect.findings]

end Examples

def package : Package := ⟨"executor-certificates","Testamentsvollstreckerzeugnis und das Ende genau der ausgewiesenen Ernennung",Examples.cases⟩

end GermanLegalLean.BGB.ExecutorCertificates
