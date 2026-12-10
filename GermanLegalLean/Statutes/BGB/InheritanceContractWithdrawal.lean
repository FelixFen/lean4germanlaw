import GermanLegalLean.Statutes.BGB.InheritanceContractPriority
import GermanLegalLean.Statutes.BGB.Receipt

namespace GermanLegalLean.BGB.InheritanceContractWithdrawal

open InheritanceContractChallenge (strictlyAfter)
open InheritanceContractDispositions (ReviewedContract)
open JointTestamentForms (Originator)
open PerformanceBreach (Occurrence)
open TestamentaryDesignations (Will)

abbrev reservationSource := "bgb.2293.1.testator-may-exercise-contractually-reserved-withdrawal"
abbrev misconductSource := "bgb.2294.1.withdrawal-for-misconduct-permitting-loss-of-compulsory-share"
abbrev maintenanceSource := "bgb.2295.1.withdrawal-when-contemplated-lifelong-recurring-obligation-is-ended"
abbrev personalSource := "bgb.2296.1.1.withdrawal-cannot-be-made-by-representative"
abbrev accessSource := "bgb.2296.2.1.withdrawal-declared-to-the-other-contracting-party"
abbrev formSource := "bgb.2296.2.2.withdrawal-declaration-needs-notarial-recording"
abbrev testamentSource := "bgb.2297.1.withdrawal-right-enables-testamentary-cancellation-after-other-partys-death"
abbrev specialProofSource := "bgb.2297.2.section-2336-two-and-three-apply-for-misconduct"

private def fact (source label : String) (e : Evidence) : Guard := .fact label e [source]
private def gap (source label : String) : Guard := fact source label .unknown
private def emit (id subject outcome source : String) (guard : Guard) (t : Option Tick := none) : Branch String :=
  ⟨id,[source],subject,outcome,guard,if guard.established then t else none⟩

inductive Target where
  | entireContract
  | singleDisposition (disposition : InheritanceContractDispositions.Disposition)
  deriving Repr

def Target.name : Target → String
  | .entireContract => "ganzer Erbvertrag"
  | .singleDisposition d => d.clause

structure RightCase where
  agreement : ReviewedContract
  actor : Originator
  target : Target
  appliesAt : Tick
  rightNotOtherwiseExcludedAtThatTime : Evidence := .unknown
  deriving Repr

def RightCase.testator (r : RightCase) : String := (r.agreement.party r.actor).person
def RightCase.otherParty (r : RightCase) : String := (r.agreement.party r.actor.other).person
def RightCase.subject (r : RightCase) : String := r.agreement.document.id ++ " · " ++ r.target.name ++ " · " ++ r.testator

def RightCase.bound (r : RightCase) (source : String) : Guard := .all [
  r.agreement.qualifies source,(r.agreement.party r.actor).testatorRole source,
  .check "Der konkret beurteilte Zeitpunkt liegt beim oder vor dem Bewertungsstand"
    (r.appliesAt ≤ r.agreement.document.asOf),
  strictlyAfter r.appliesAt r.agreement.document.concluded.atTime source,
  fact source "Weitere Schranken und etwaiges Erlöschen des konkret geprüften Rücktrittsrechts sind zum maßgeblichen Zeitpunkt geprüft"
    r.rightNotOtherwiseExcludedAtThatTime,
  match r.target with
  | .entireContract => .top
  | .singleDisposition d => .all [d.contractual r.agreement source,
      .check "Die einzelne Vertragsverfügung stammt vom zurücktretenden Erblasser" (d.declarant == r.testator)]]

structure Reservation where
  contract : String
  recordedProvision : String
  reservesWithdrawalInThisScopeAtExercise : Evidence := .unknown
  deriving Repr

def Reservation.permits (p : Reservation) (r : RightCase) : Guard := .all [r.bound reservationSource,
  .check "Rücktrittsvorbehalt und seine Urkunde sind im konkret beurteilten Erbvertrag bezeichnet"
    (p.contract == r.agreement.document.id && !p.recordedProvision.isEmpty),
  fact reservationSource "Der Erblasser hat sich im Erbvertrag ein fortbestehendes Rücktrittsrecht für diesen Umfang vorbehalten"
    p.reservesWithdrawalInThisScopeAtExercise]

inductive CompulsoryShareRelation where
  | entitled (legallyEntitledForThisTestator : Evidence)
  | outside (nonEntitlementEstablished : Evidence)
  | unknown | disputed
  deriving Repr

inductive StatutoryMisconductKind where
  | attacksLife | seriousIntentionalOffence | wilfulSupportViolation | criminalConvictionOrConfinement
  | other | unknown | disputed
  deriving Repr

structure Misconduct where
  clause : String
  beneficiary : String
  cause : String
  act : Occurrence
  position : CompulsoryShareRelation
  kind : StatutoryMisconductKind
  personIsBeneficiaryOfThisDisposition : Evidence := .unknown
  materiallyQualifiesForForfeitureUnder2333 : Evidence := .unknown
  deriving Repr

def Misconduct.permits (m : Misconduct) (r : RightCase) : Guard := .all [r.bound misconductSource,
  (match r.target with
   | .singleDisposition d => .check "Verfehlung ist genau dem Bedachten der bezeichneten Vertragsverfügung zugeordnet"
       (m.clause == d.clause && !m.beneficiary.isEmpty && !m.cause.isEmpty && !m.act.name.isEmpty)
   | .entireContract => .bottom),
  fact misconductSource "Die Person ist durch genau diese Vertragsverfügung bedacht" m.personIsBeneficiaryOfThisDisposition,
  m.act.observed r.appliesAt "Festgestellte Verfehlung des konkret Bedachten" [misconductSource],
  (match m.position with
   | .entitled e => fact misconductSource "Der Bedachte ist für diesen Erblasser tatsächlich pflichtteilsberechtigt" e
   | .outside e => fact misconductSource "Der Bedachte besitzt kein tatsächliches Pflichtteilsrecht. Geprüft wird der Fall seiner hypothetischen Abkömmlingseigenschaft" e
   | .unknown => gap misconductSource "Tatsächliche Pflichtteilsberechtigung oder die gesetzliche hypothetische Betrachtung ist eingeordnet"
   | .disputed => fact misconductSource "Die Rolle des Bedachten in der Pflichtteilsprüfung ist streitig" .disputed),
  (match m.kind with
   | .attacksLife | .seriousIntentionalOffence | .wilfulSupportViolation | .criminalConvictionOrConfinement => .top
   | .other => .bottom
   | .unknown => gap misconductSource "Die konkrete Verfehlung ist einer gesetzlichen Tatbestandsart nach § 2333 zugeordnet"
   | .disputed => fact misconductSource "Die gesetzliche Einordnung gerade dieser Verfehlung ist streitig" .disputed),
  fact misconductSource "Alle für diese Tatbestandsart erforderlichen Umstände der Pflichtteilsentziehung sind für die konkrete Person rechtlich beurteilt"
    m.materiallyQualifiesForForfeitureUnder2333]

structure LifetimeObligation where
  clause : String
  beneficiaryDebtor : String
  testatorCreditor : String
  agreement : String
  abolished : Occurrence
  belongsToThisBeneficiary : Evidence := .unknown
  wasLegallyBindingForLifetimeRecurringPerformance : Evidence := .unknown
  thisContractualDispositionWasMadeInConsiderationOfObligation : Evidence := .unknown
  legallyEndedByThisOccurrence : Evidence := .unknown
  testatorAliveWhenAbolished : Evidence := .unknown
  deriving Repr

def LifetimeObligation.permits (f : LifetimeObligation) (r : RightCase) : Guard := .all [r.bound maintenanceSource,
  (match r.target with
   | .singleDisposition d => .check "Die rechtsgeschäftliche Verpflichtung gehört zum Erblasser und zur bezeichneten Vertragsverfügung"
       (f.clause == d.clause && f.testatorCreditor == r.testator && !f.beneficiaryDebtor.isEmpty && !f.agreement.isEmpty &&
        !f.abolished.name.isEmpty)
   | .entireContract => .bottom),
  fact maintenanceSource "Genau der bezeichnete Bedachte schuldete die Leistung an den Erblasser" f.belongsToThisBeneficiary,
  fact maintenanceSource "Dieser Bedachte war rechtsgeschäftlich zu wiederkehrenden Leistungen für das Leben des Erblassers verpflichtet"
    f.wasLegallyBindingForLifetimeRecurringPerformance,
  fact maintenanceSource "Gerade wegen dieser Pflicht wurde die konkrete vertragsmäßige Verfügung getroffen"
    f.thisContractualDispositionWasMadeInConsiderationOfObligation,
  f.abolished.observed r.appliesAt "Aufhebung der zugeordneten Leistungspflicht ist tatsächlich erfolgt" [maintenanceSource],
  if f.abolished.name == r.agreement.document.concluded.name && f.abolished.established == .yes &&
      r.agreement.document.concluded.established == .yes then
    fact maintenanceSource "Errichtung und nachträgliche Aufhebung der Dauerpflicht sind unter derselben Ereigniskennung belegt" .disputed
  else .check "Die Aufhebung ist als eigener Vorgang bezeichnet" (f.abolished.name != f.agreement),
  strictlyAfter f.abolished.atTime r.agreement.document.concluded.atTime maintenanceSource,
  fact maintenanceSource "Die konkret bezeichnete rechtsgeschäftliche Verpflichtung endete durch dieses Ereignis"
    f.legallyEndedByThisOccurrence,
  fact maintenanceSource "Bei der Aufhebung lebte der verpflichtungsberechtigte Erblasser" f.testatorAliveWhenAbolished]

inductive Ground where
  | retained (r : Reservation)
  | misconduct (m : Misconduct)
  | ceasedLifetimeObligation (o : LifetimeObligation)
  | unknown | disputed
  deriving Repr

def Ground.permits (g : Ground) (r : RightCase) : Guard :=
  match g with
  | .retained p => p.permits r
  | .misconduct m => m.permits r
  | .ceasedLifetimeObligation o => o.permits r
  | .unknown => .all [r.bound reservationSource,gap reservationSource "Konkreter gesetzlicher oder vertraglich vorbehaltener Rücktrittsgrund ist festgestellt"]
  | .disputed => .all [r.bound reservationSource,fact reservationSource "Konkreter Rücktrittsgrund ist streitig" .disputed]

def Ground.finding (g : Ground) (r : RightCase) : Branch String :=
  let (source,outcome) := match g with
    | .retained _ => (reservationSource,"Der Erblasser besitzt in diesem Umfang ein wirksam im Erbvertrag vorbehaltenes Rücktrittsrecht.")
    | .misconduct _ => (misconductSource,"Die Verfehlung des Bedachten eröffnet den Rücktritt gerade von der bezeichneten vertragsmäßigen Verfügung.")
    | .ceasedLifetimeObligation _ => (maintenanceSource,"Die bei Errichtung vorausgesetzte lebenslange wiederkehrende Leistungspflicht ist zu Lebzeiten des Erblassers aufgehoben. Der Rücktritt von dieser Verfügung ist eröffnet.")
    | _ => (reservationSource,"Der gesetzliche oder vertragliche Rücktrittsgrund für diese Verfügung wird eigenständig geprüft.")
  emit "2293-to-2295-a-specific-ground-for-withdrawal-is-established" r.subject outcome source (g.permits r) (some r.appliesAt)

inductive Access where
  | receipt (file : Receipt.Case)
  | separatelyExamined (declaration other : String) (delivered : Occurrence) (legalAccess : Evidence)
  | unknown | disputed
  deriving Repr

def Access.byTheCounterparty (a : Access) (r : RightCase) (issued : Occurrence) : Guard :=
  match a with
  | .receipt c => .all [
      .check "Die Zugangsakte betrifft genau die bezeichnete Erklärung und die andere Vertragspartei"
        (c.declaration == issued.name && c.addressee == r.otherParty && c.madeAt == issued.atTime && c.asOf == r.agreement.document.asOf),
      (match c.recipient with
       | .agency => fact accessSource "Die andere natürliche Vertragspartei wird in der Zugangsakte als Behörde geführt" .disputed
       | _ => .top),
      (match c.toStamp? issued.name r.otherParty with
       | some s => .all [c.firstAccessGuard s.time,.check "Der wirksame Zugang ist dem richtigen Prüfzeitpunkt zugeordnet" (s.time == r.appliesAt)]
       | none => gap accessSource "Rechtlich erheblicher Zugang beim anderen Teil nach §§ 130 und 131 ist bezeichnet")]
  | .separatelyExamined declaration other delivered e => .all [
      .check "Geprüfter Zugang betrifft exakt die Erklärung, den anderen Vertragschließenden und den maßgeblichen Zeitpunkt"
        (declaration == issued.name && other == r.otherParty && delivered.atTime == r.appliesAt &&
          !delivered.name.isEmpty),
      delivered.observed r.agreement.document.asOf "Tatsächlich festgestellter Zugang dieser Rücktrittserklärung" [accessSource],
      if delivered.established == .yes &&
          ((delivered.name == r.agreement.document.concluded.name && r.agreement.document.concluded.established == .yes) ||
            (delivered.name == issued.name && issued.established == .yes)) then
        fact accessSource "Der belegte Zugang teilt seine Kennung mit einem anderen konkret belegten Rechtsakt" .disputed
      else .check "Der Zugang ist als eigener Vorgang bezeichnet" (delivered.name != issued.name),
      fact accessSource "Für genau diese Erklärung ist gegenüber dem anderen Teil der rechtlich erhebliche Zugang geprüft" e]
  | .unknown => gap accessSource "Empfänger, Zugang und Zeitpunkt der Erklärung sind geklärt"
  | .disputed => fact accessSource "Rechtlich erheblicher Zugang beim anderen Vertragschließenden ist streitig" .disputed

structure PersonalNotice where
  person : String
  declared : Occurrence
  personallyDeclared : Evidence := .unknown
  capacityAtDeclarationLegallyEstablished : Evidence := .unknown
  noticeExactlyExercisesTheIdentifiedRight : Evidence := .unknown
  notarization : Form.Facts := {}
  notarialRecordOfThatDeclaration : Evidence := .unknown
  access : Access := .unknown
  recipientCouldReceiveInTheOrdinaryLivingRoute : Evidence := .unknown
  deriving Repr

def PersonalNotice.personal (n : PersonalNotice) (r : RightCase) : Guard := .all [r.bound personalSource,
  .check "Die konkret bezeichnete Erklärung stammt vom Erblasser und ist zeitlich dem Rücktritt zugeordnet"
    (n.person == r.testator && !n.declared.name.isEmpty && n.declared.name != r.agreement.document.concluded.name &&
      n.declared.atTime ≤ r.appliesAt),
  strictlyAfter n.declared.atTime r.agreement.document.concluded.atTime personalSource,
  n.declared.observed r.agreement.document.asOf "Konkrete Rücktrittserklärung wurde abgegeben" [personalSource],
  fact personalSource "Der Erblasser erklärt in eigener Person" n.personallyDeclared,
  fact personalSource "Für genau diese Erklärung liegt die rechtliche Fähigkeit im Abgabezeitpunkt vor" n.capacityAtDeclarationLegallyEstablished]

def PersonalNotice.notarial (n : PersonalNotice) (r : RightCase) : Guard := .all [r.bound formSource,
  .check "Die Formprüfung ist einer einseitigen Erklärung zugeordnet" !n.notarization.declarations.isContract,
  fact formSource "Der Urkundennachweis betrifft genau diese Rücktrittserklärung" n.notarialRecordOfThatDeclaration,
  match n.access with
  | .receipt c =>
    if c.declaration == n.declared.name && c.addressee == r.otherParty && c.madeAt == n.declared.atTime &&
        (match n.notarization.jointNotarialRecording,c.notariallyRecorded with
         | .yes,.no | .no,.yes => true
         | _,_ => false) then
      fact formSource "Zugangsakte und Urkundennachweis widersprechen sich zu dieser notariellen Beurkundung" .disputed
    else Form.notarialForm n.notarization
  | _ => Form.notarialForm n.notarization]

def PersonalNotice.correctlyReceived (n : PersonalNotice) (r : RightCase) : Guard := .all [r.bound accessSource,
  .check "Zeitpunkt des rechtlich erheblichen Zugangs liegt beim oder nach der Abgabe" (n.declared.atTime ≤ r.appliesAt),
  n.access.byTheCounterparty r n.declared,
  fact accessSource "Der konkret andere Vertragschließende konnte im geprüften rechtlichen Zugangsfall auf dem Lebzeitweg erreicht werden"
    n.recipientCouldReceiveInTheOrdinaryLivingRoute]

def PersonalNotice.effective (n : PersonalNotice) (r : RightCase) (g : Ground) : Guard := .all [
  g.permits r,n.personal r,n.notarial r,n.correctlyReceived r,
  fact personalSource "Der konkrete Erklärungsinhalt übt genau dieses Rücktrittsrecht aus" n.noticeExactlyExercisesTheIdentifiedRight]

def PersonalNotice.findings (n : PersonalNotice) (r : RightCase) (g : Ground) : List (Branch String) :=
  [g.finding r,
   emit "2296-testator-made-withdrawal-personally" r.subject
    "Der Erblasser hat die konkrete Rücktrittserklärung persönlich abgegeben." personalSource (n.personal r) (some n.declared.atTime),
   emit "2296-withdrawal-declaration-received-by-the-other-contracting-party" r.subject
    "Die konkret bezeichnete Rücktrittserklärung ist rechtlich dem anderen Vertragsschließenden gegenüber erfolgt."
    accessSource (n.correctlyReceived r) (some r.appliesAt),
   emit "2296-the-specific-withdrawal-declaration-is-notarially-recorded" r.subject
    "Gerade diese Rücktrittserklärung erfüllt die vorgeschriebene notarielle Form." formSource (n.notarial r) (some n.declared.atTime),
   emit "2296-the-identified-withdrawal-right-has-been-effectively-exercised" r.subject
    "Das konkret bezeichnete Rücktrittsrecht ist im geprüften Umfang wirksam ausgeübt."
    accessSource (n.effective r g) (some r.appliesAt)]

structure ReasonGiven where
  clause : String
  cause : String
  claimant : String
  materiallySufficientStatementInTheWill : Evidence := .unknown
  provedByThisClaimant : Evidence := .unknown
  criminalActAndIntolerabilityExistedAndWereGiven : Evidence := .unknown
  deriving Repr

def ReasonGiven.forMisconduct (proof : ReasonGiven) (m : Misconduct) (r : RightCase) : Guard := .all [
  .check "Angegebener und nachgewiesener Grund ist genau derselben Verfehlung und Vertragsverfügung zugeordnet"
    (proof.clause == m.clause && proof.cause == m.cause && !proof.claimant.isEmpty),
  m.act.observed r.appliesAt "Gesetzlicher Grund ist bis zum Errichtungszeitpunkt festgestellt" [specialProofSource],
  strictlyAfter r.appliesAt m.act.atTime specialProofSource,
  fact specialProofSource "Der Grund ist im gerade geprüften Testament rechtlich ausreichend angegeben" proof.materiallySufficientStatementInTheWill,
  fact specialProofSource "Der Grund ist durch die konkrete Person bewiesen, die ihn geltend macht" proof.provedByThisClaimant,
  match m.kind with
  | .criminalConvictionOrConfinement => fact specialProofSource
      "Tat und Unzumutbarkeitsgrund lagen bei Errichtung vor und wurden rechtlich ausreichend angegeben"
      proof.criminalActAndIntolerabilityExistedAndWereGiven
  | _ => .top]

structure WithdrawalByWill where
  otherContractingParty : String
  otherDeath : Occurrence
  testament : Will
  act : String
  cancelsThisDisposition : Evidence := .unknown
  legallySufficientTestament : Evidence := .unknown
  reason : Option ReasonGiven := none
  cancelledExtentForPriority : Option String := none
  deriving Repr

def WithdrawalByWill.bound (w : WithdrawalByWill) (r : RightCase) : Guard := .all [
  r.bound testamentSource,w.testament.guard [testamentSource],
  (match r.target with | .singleDisposition _ => .top | .entireContract => .bottom),
  .check "Tod und späteres Testament betreffen den anderen Vertragschließenden, denselben Erblasser und dieselbe Vertragsakte"
    (w.otherContractingParty == r.otherParty && w.testament.testator == r.testator && !w.act.isEmpty &&
      w.testament.review.caseId == r.agreement.document.caseId && w.testament.review.asOf == r.agreement.document.asOf &&
      w.testament.id != r.agreement.document.id && w.testament.executed.time == some r.appliesAt && !w.otherDeath.name.isEmpty),
  w.otherDeath.observed r.agreement.document.asOf "Tod des konkret anderen Vertragschließenden ist erfolgt" [testamentSource],
  if w.otherDeath.established == .yes && (w.otherDeath.name == w.act || w.otherDeath.name == r.agreement.document.concluded.name) then
    fact testamentSource "Der belegte Tod und ein davon getrenntes rechtsgeschäftliches Ereignis teilen eine Kennung" .disputed
  else .top,
  if w.act == r.agreement.document.concluded.name && w.testament.executed.time.isSome then
    fact testamentSource "Ursprünglicher Vertragsschluss und spätere belegte Aufhebung teilen eine Ereigniskennung" .disputed
  else .top,
  strictlyAfter w.otherDeath.atTime r.agreement.document.concluded.atTime testamentSource,
  strictlyAfter r.appliesAt w.otherDeath.atTime testamentSource,
  fact testamentSource "Das konkret bezeichnete Testament ist formgerecht und mit der notwendigen persönlichen Fähigkeit errichtet"
    w.legallySufficientTestament,
  fact testamentSource "Die spätere testamentarische Anordnung hebt gerade die konkret bezeichnete frühere Vertragsverfügung auf"
    w.cancelsThisDisposition]

def WithdrawalByWill.reasonCheck (w : WithdrawalByWill) (r : RightCase) (g : Ground) : Guard :=
  let compatible := fun (groundEvent : Occurrence) =>
    if groundEvent.established == .yes && ((groundEvent.name == w.otherDeath.name && w.otherDeath.established == .yes) ||
        (groundEvent.name == w.act && w.testament.executed.occurred == .yes)) then
      fact testamentSource "Der belegte Rücktrittsgrund und ein davon getrennter Todes- oder Errichtungsakt teilen eine Ereigniskennung" .disputed
    else .top
  match g with
  | .misconduct m => .all [compatible m.act,
      w.reason.elim (gap specialProofSource "Die konkrete Angabe und der Beweis des Grundes nach § 2336 sind geprüft")
        (·.forMisconduct m r)]
  | .ceasedLifetimeObligation o => compatible o.abolished
  | _ => .top

def WithdrawalByWill.effective (w : WithdrawalByWill) (r : RightCase) (g : Ground) : Guard := .all [
  w.bound r,g.permits r,w.reasonCheck r g]

def WithdrawalByWill.forPriority (w : WithdrawalByWill) (r : RightCase) (g : Ground)
    (p : InheritanceContractPriority.Comparison) : InheritanceContractPriority.ReservedWithdrawal :=
  let extent := w.cancelledExtentForPriority.getD ""
  let found := Guard.all [w.effective r g,
    .check "Aufhebungsprüfung gehört zu derselben Vertragsurkunde, diesem Testament und diesem Prüfzeitpunkt"
      (p.right.contract.document.id == r.agreement.document.id && p.right.contract.document.caseId == r.agreement.document.caseId &&
        p.right.contract.document.asOf == r.agreement.document.asOf && p.other.will.id == w.testament.id &&
        p.other.will.executed.time == w.testament.executed.time && p.other.will.testator == w.testament.testator &&
        p.other.eventId == w.act && p.right.disposition.clause == r.target.name),
    (match w.cancelledExtentForPriority with
     | some name => .check "Der nachgewiesene Aufhebungsumfang ist der verglichene Ausschnitt" (!name.isEmpty && name == p.right.extent)
     | none => gap testamentSource "Der konkret aufgehobene Umfang ist für den Folgefall ausdrücklich bezeichnet")]
  let evidence := if found.established then Evidence.yes else if found.established false then .no
    else if found.gaps.any (·.evidence == .disputed) then .disputed else .unknown
  ⟨r.agreement.document.id,r.target.name,w.testament.id,p.other.clause,w.act,
    "Prüfung des Rücktrittsgrundes und der Aufhebung nach § 2297",w.otherContractingParty,w.otherDeath,evidence,
    extent,r.appliesAt,r.agreement.document.caseId⟩

def WithdrawalByWill.findings (w : WithdrawalByWill) (r : RightCase) (g : Ground) : List (Branch String) :=
  [g.finding r,
   emit "2297-testamentary-cancellation-of-exact-contractual-disposition-after-death" r.subject
    "Der Erblasser hat die bezeichnete Vertragsverfügung nach dem Tod der anderen Vertragspartei wirksam durch Testament aufgehoben."
    testamentSource (w.effective r g) (some r.appliesAt)] ++
  (match g with
   | .misconduct _ => [emit "2297-statement-and-proof-of-the-misconduct-ground-are-established" r.subject
       "Für den konkreten Verfehlungsgrund sind Grundangabe und Beweis nach der entsprechenden Anwendung des § 2336 erfüllt."
       specialProofSource (.all [w.bound r,g.permits r,w.reasonCheck r g]) (some r.appliesAt)]
   | _ => [])

namespace Examples

open InheritanceContractChallenge.Examples (syntheticAttempt)
open InheritanceAcceptance (Observed)

private def base := (syntheticAttempt 230 260 261 950).matter
private def contract := base.agreement.document
private def heirAppointment : InheritanceContractDispositions.Disposition := {
  base.disposition with
  kind := .heirAppointment
  clause := "Vertragserbeinsetzung Nils Klaus" }
private def right : RightCase := ⟨base.agreement,.first,.singleDisposition heirAppointment,470,.yes⟩
private def retained : Ground := .retained ⟨contract.id,"Rücktrittsvorbehalt R16",.yes⟩
private def noReservation : Ground := .retained ⟨contract.id,"Rücktrittsvorbehalt R16",.no⟩
private def offence : Misconduct :=
  ⟨heirAppointment.clause,"Nils Klaus","Rechtlich gewichtige Verfehlung V44",⟨"Festgestellte Verfehlung V43",350,.yes⟩,
    .outside .yes,.criminalConvictionOrConfinement,.yes,.yes⟩
private def lifetime : LifetimeObligation :=
  ⟨heirAppointment.clause,"Nils Klaus",right.testator,"Lebenslanger monatlicher Unterhalt U5",
    ⟨"Wirksame Aufhebung des Unterhalts U77",410,.yes⟩,.yes,.yes,.yes,.yes,.yes⟩
private def issued : Occurrence := ⟨"Notarielle Erklärung X7",450,.yes⟩
private def access : Receipt.Case := {
  id := contract.caseId,description := "Rechtlicher Zugang der Rücktrittserklärung",declaration := issued.name,
  addressee := right.otherParty,madeAt := issued.atTime,asOf := contract.asOf,applicableText := .yes,
  addressedDeclaration := .yes,declarationMade := .yes,inAbsence := .yes,recipient := .capable,
  notariallyRecorded := .yes,deliveries := [⟨470,.addressee,.declaration,.yes,.yes,.yes,.unknown⟩],
  deliveryHistoryClosed := .yes,countermandHistoryClosed := .yes }
private def notice : PersonalNotice := ⟨right.testator,issued,.yes,.yes,.yes,
  {jointNotarialRecording := .yes,judicialSettlement := .no},.yes,.receipt access,.yes⟩
private def aliasedAccess : Access :=
  .separatelyExamined issued.name right.otherParty ⟨contract.concluded.name,right.appliesAt,.yes⟩ .yes
private def byWillRight : RightCase := {right with appliesAt := 740}
private def latest : Will := ⟨⟨contract.caseId,"Aufhebung durch Testament nach dem Tod",contract.asOf,.yes⟩,
  "Testament A44",right.testator,Observed.at byWillRight.appliesAt⟩
private def byWill : WithdrawalByWill := ⟨right.otherParty,⟨"Gesicherter Tod der anderen Partei T28",680,.yes⟩,
  latest,"Testamentarische Aufhebung A45",.yes,.yes,none,some "Einzige Erbenposition"⟩
private def statedReason : ReasonGiven := ⟨heirAppointment.clause,offence.cause,"Person mit bewiesenem Recht P6",.yes,.yes,.yes⟩
private def provenMisconduct : WithdrawalByWill := {byWill with reason := some statedReason}
private def relatedComparison : InheritanceContractPriority.Comparison :=
  ⟨⟨base.agreement,heirAppointment,"Nils Klaus","Nachlass der Erblasserin","Einzige Erbenposition",.yes⟩,
   ⟨latest,"Spätere Aufhebung der Erbeinsetzung",byWill.act,.testament .yes,"Nachlass der Erblasserin","Einzige Erbenposition",none,.yes⟩,
   .legallyAssessed .yes⟩
private def linkedPriority : InheritanceContractPriority.LaterReview := ⟨relatedComparison,
  .documented (byWill.forPriority byWillRight retained relatedComparison),.excludedAfterReview,none⟩
private def differentLinkedScope : InheritanceContractPriority.LaterReview := {
  linkedPriority with
  comparison.right.extent := "Andere Erbenposition derselben Klausel"
  comparison.other.extentToCompare := "Andere Erbenposition derselben Klausel" }
private def unresolved (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

set_option maxRecDepth 24000
set_option maxHeartbeats 57500000

theorem reservation_misconduct_and_eliminated_recurring_obligation_each_have_distinct_requirements :
    (retained.permits right).established && (noReservation.permits right).established false &&
    (offence.permits right).established &&
    ({offence with materiallyQualifiesForForfeitureUnder2333 := .no}.permits right).established false &&
    (lifetime.permits right).established &&
    ({lifetime with wasLegallyBindingForLifetimeRecurringPerformance := .no}.permits right).established false &&
    ({lifetime with testatorAliveWhenAbolished := .no}.permits right).established false &&
    disputed ({lifetime with abolished.name := contract.concluded.name}.permits right) &&
    unresolved ({lifetime with legallyEndedByThisOccurrence := .unknown}.permits right) := by decide

theorem personal_notarial_and_addressed_notice_are_separate_conditions_of_exercise :
    (notice.effective right retained).established &&
    ({notice with personallyDeclared := .no}.effective right retained).established false &&
    ({
      notice with
      notarization.jointNotarialRecording := .no
      access := .receipt {access with notariallyRecorded := .no}}.effective right retained).established false &&
    unresolved ({notice with access := .unknown}.effective right retained) &&
    disputed ({notice with access := .receipt {access with recipient := .agency}}.effective right retained) &&
    disputed ({notice with access := aliasedAccess}.effective right retained) &&
    disputed ({notice with access := .receipt {access with notariallyRecorded := .no}}.effective right retained) := by decide

theorem after_death_testament_requires_a_subsisting_right_and_statutory_proof_of_the_misconduct_ground :
    (byWill.effective byWillRight retained).established &&
    (byWill.effective byWillRight noReservation).established false &&
    ({byWill with otherDeath.atTime := 800}.effective byWillRight retained).established false &&
    unresolved (byWill.effective byWillRight (.misconduct offence)) &&
    (provenMisconduct.effective byWillRight (.misconduct offence)).established &&
    disputed ({provenMisconduct with otherDeath.name := offence.act.name}.effective byWillRight (.misconduct offence)) &&
    ({provenMisconduct with reason := some {statedReason with criminalActAndIntolerabilityExistedAndWereGiven := .no}}.effective
      byWillRight (.misconduct offence)).established false &&
    (linkedPriority.comparison.laterCandidate).established && linkedPriority.withdrawalException.established &&
    linkedPriority.ineffective.established false && unresolved differentLinkedScope.withdrawalException := by decide

private def row (id description : String) (results : List (Branch String)) : PackageCase :=
  ⟨"ICW-" ++ id,description,results,some contract.asOf,[],
    ["Geprüft sind der konkret bezeichnete Rücktrittsgrund und der angewandte persönliche Erklärungsweg."]⟩

def cases : List PackageCase := [
  row "NOTARIAL-RESERVED-WITHDRAWAL" "Der Erblasser hat das Rücktrittsrecht im Vertrag vorbehalten und erklärt seinen Rücktritt persönlich notariell gegenüber der anderen Vertragspartei."
    (notice.findings right retained),
  row "RESERVATION-EXCLUDED" "Der Erbvertrag enthält für diese Verfügung ausdrücklich keinen Rücktrittsvorbehalt."
    (notice.findings right noReservation),
  row "LEGAL-MISCONDUCT" "Eine Verfehlung des nicht pflichtteilsberechtigten Bedachten erfüllt im hypothetischen Vergleich die gesetzlichen Voraussetzungen der Pflichtteilsentziehung."
    [Ground.finding (.misconduct offence) right],
  row "LIFELONG-OBLIGATION-ABOLISHED" "Der Bedachte war zum lebenslangen wiederkehrenden Unterhalt verpflichtet. Die maßgebliche Verpflichtung ist zu Lebzeiten der Erblasserin wirksam aufgehoben."
    [Ground.finding (.ceasedLifetimeObligation lifetime) right],
  row "OBLIGATION-NOT-LIFELONG" "Die aufgehobene Zusage betrifft keine rechtsgeschäftliche Verpflichtung zu wiederkehrender Leistung für die Lebenszeit."
    [Ground.finding (.ceasedLifetimeObligation {lifetime with wasLegallyBindingForLifetimeRecurringPerformance := .no}) right],
  row "REPRESENTATIVE-WITHDRAWAL" "Eine Vertreterin hat den Rücktritt erklärt. Die Erblasserin hat ihn nicht selbst abgegeben."
    (({notice with personallyDeclared := .no}).findings right retained),
  row "NO-RECEIPT-PROOF" "Persönliche Abgabe und Beurkundung sind belegt. Der Zugang bei der konkret anderen Vertragspartei bleibt offen."
    (({notice with access := .unknown}).findings right retained),
  row "INCONSISTENT-RECORDING" "Die notarielle Urkunde ist belegt. Die andere Akte verneint die Beurkundung derselben Erklärung."
    (({notice with access := .receipt {access with notariallyRecorded := .no}}).findings right retained),
  row "POST-DEATH-WILL" "Die verfügende Vertragspartei war noch rücktrittsberechtigt und hebt nach dem Tod der anderen Partei durch Testament auf."
    (byWill.findings byWillRight retained ++ linkedPriority.findings),
  row "WILL-BEFORE-OTHER-PARTY-DEATH" "Die Aufhebungsverfügung liegt zeitlich vor dem Tod der anderen Vertragspartei."
    (({byWill with otherDeath.atTime := 810}).findings byWillRight retained),
  row "MISCONDUCT-REASON-AND-PROOF" "Bei Aufhebung wegen Verfehlung sind Grundangabe, Beweis und die besonderen Tatsachen zum strafbezogenen Grund vorhanden."
    (provenMisconduct.findings byWillRight (.misconduct offence)),
  row "MISCONDUCT-REASON-OPEN" "Die Verfehlung ist eingeordnet. Grundangabe und Beweis im konkreten Aufhebungsweg sind noch nicht abschließend belegt."
    (byWill.findings byWillRight (.misconduct offence))]

end Examples

def package : Package := ⟨"inheritance-contract-withdrawal",
  "Rücktritt und testamentarische Aufhebung nach §§ 2293–2297 BGB",Examples.cases⟩

end GermanLegalLean.BGB.InheritanceContractWithdrawal
