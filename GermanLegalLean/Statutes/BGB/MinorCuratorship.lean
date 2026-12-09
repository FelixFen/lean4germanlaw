import GermanLegalLean.Statutes.BGB.GuardianshipReplacementAndClose
import GermanLegalLean.Statutes.BGB.CareAdministration

namespace GermanLegalLean.BGB.MinorCuratorship

open GuardianshipAppointment (WardCase CaseAct CareMatter LegalLimit)
open GuardianshipDutiesAndCare (WardOffice activeOffice MatterAct)
open GuardianshipSelectionAndOfficial (DemandForReadiness noReadinessAfterFourWeeks)
open CareAdministration (AcquisitionSource DirectionOrigin)
open KinshipAndParentage (Event)

private def obstacleId := "bgb.1809.1.1.custodian-for-care-obstacle"
private def mandateId := "bgb.1809.1.2.custodian-duty-and-authority"
private def notifyId := "bgb.1809.2.1.prompt-notice-to-family-court"
private def prenatalId := "bgb.1810.1.prenatal-custodian-for-future-rights"
private def birthId := "bgb.1810.2.ends-at-birth"
private def giftAcquisitionId := "bgb.1811.1.1.1.acquisition-by-minor"
private def giftExclusionId := "bgb.1811.1.1.2.asset-excluded-from-ordinary-administration"
private def nomineeId := "bgb.1811.2.1.1.donor-can-name-custodian"
private def donorExemptionId := "bgb.1811.2.1.2.donor-can-exempt-from-enumerated-restrictions"
private def bypassId := "bgb.1811.2.2.corresponding-review-of-nomination"
private def overviewId := "bgb.1811.2.3.corresponding-annual-asset-overview"
private def jeopardyId := "bgb.1811.3.1.lift-exemption-for-substantial-risk"
private def donorConsentId := "bgb.1811.3.2.living-donor-consent-necessary-and-sufficient"
private def substituteConsentId := "bgb.1811.3.3.court-replaces-consent-under-exception"
private def rateId := "bgb.1811.4.1.hourly-rate-according-to-skills-scope-and-difficulty"
private def recourseId := "bgb.1811.4.2.corresponding-statutory-transfer-and-estate-limit"
private def cancelId := "bgb.1812.1.1.revocation-on-loss-of-original-ground"
private def parentEndId := "bgb.1812.2.1.ends-with-terminating-custody-or-guardianship"
private def matterEndId := "bgb.1812.2.1.ends-on-completion-of-individual-matter"
private def correspondenceId := "bgb.1813.1.1.corresponding-guardianship-rules"
private def obstacleExceptionId := "bgb.1813.2.1.nomination-rules-inapplicable-to-obstacle-custody"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]
private def gap (source label : String) : Guard := fact source label .unknown
private def absent (source label : String) (value : Evidence) : Guard := .deny (fact source label value)

private def sameCase (a b : WardCase) : Bool := a.ward == b.ward && a.docket == b.docket

private def supportedMatter (m : CareMatter) (source : String) : Guard :=
  match m with
  | .individual id | .category id => .check "Angelegenheit oder Aufgabenbereich ist bestimmt" !id.isEmpty
  | .allCareMatters => .bottom
  | .unknown => gap source "Genauer Umfang der Pflegschaft ist bestimmt"
  | .disputed => fact source "Umfang der Pflegschaft ist streitig" .disputed

private def before (a b : Option Tick) (source label : String) : Guard :=
  match a, b with
  | some x, some y =>
    if x == y then gap source (label ++ ". Reihenfolge an derselben Zeitmarke ist offen.")
    else .check label (x < y)
  | _, _ => gap source (label ++ ". Die Ereigniszeitpunkte sind belegt.")

private def atOrBefore (a b : Option Tick) (source label : String) : Guard :=
  match a, b with
  | some x, some y => .check label (x ≤ y)
  | _, _ => gap source label

private def branch (subject id : String) (sources : List String) (outcome : String) (guard : Guard)
    (eventAt : Option Tick := none) : Branch String :=
  ⟨"curatorship-" ++ id, sources, subject, outcome, guard, if guard.established then eventAt else none⟩

inductive Basis where
  | obstacle | prenatal | gift | unknown | disputed
  deriving BEq, Repr

inductive CareKind where
  | parental | guardianship | unknown | disputed
  deriving BEq, Repr

structure CareLink where
  id : String
  kind : CareKind
  deriving BEq, Repr

structure Office where
  case : WardCase
  id : String
  curator : String
  matter : CareMatter
  basis : Basis
  basisReference : String := ""
  underlyingCare : Option CareLink := none
  issued : CaseAct := {}
  effective : CaseAct := {}
  appointedForThisPersonAndScope : Evidence := .unknown
  continuesAtReview : Evidence := .unknown
  deriving Repr

def Office.hasBasis (f : Office) (expected : Basis) (source : String) : Guard :=
  fact source "Ernannte Pflegschaft hat die bezeichnete gesetzliche Grundlage"
    (match f.basis with | .unknown => .unknown | .disputed => .disputed | kind => if kind == expected then .yes else .no)

def Office.identified (f : Office) (source : String) : Guard :=
  .all [.check "Bestellung, Pfleger, Kind und Verfahren sind unterscheidbar bezeichnet"
    (!f.id.isEmpty && !f.curator.isEmpty && !f.case.ward.isEmpty && !f.case.docket.isEmpty && f.curator != f.case.ward),
    supportedMatter f.matter source]

def Office.operativeAt (f : Office) (t : Tick) (source : String) : Guard := .all [
  f.identified source,
  .check "Geprüftes Wirksamwerden liegt bis zum Bewertungszeitpunkt" (t ≤ f.case.asOf),
  f.issued.by f.case source "Beschluss dieser Pflegschaft ist erlassen" t,
  f.effective.by f.case source "Der bezeichnete Beschluss ist rechtlich wirksam geworden" t,
  atOrBefore f.issued.event.time f.effective.event.time source "Wirksamwerden liegt bei oder nach Erlass desselben Beschlusses",
  fact source "Beschluss und Wirksamkeit betreffen den bezeichneten Pfleger, das Kind und den zugeordneten Aufgabenbereich"
    f.appointedForThisPersonAndScope]

def Office.isCurrent (f : Office) (source : String) : Guard := .all [
  f.operativeAt f.case.asOf source,
  fact source "Diese Pflegschaft besteht zum angegebenen Zeitpunkt fort" f.continuesAtReview]

namespace Obstacle

inductive CareEvidence where
  | parents (knownLegallyResponsible : List String) (custodyInThisMatter : Evidence) (completeRoster : Evidence)
  | guardian (officeAtAssessment : WardOffice) (responsibleApartFromObstacle : Evidence)
  | unknown | disputed
  deriving Repr

def CareEvidence.holders : CareEvidence → List String
  | .parents parties _ _ => parties
  | .guardian office _ => [office.holder.id]
  | _ => []

structure Facts where
  case : WardCase
  linkage : CareLink
  matter : CareMatter
  incident : String
  assessmentAt : Tick
  care : CareEvidence := .unknown
  allLegallyQualifiedCaregiversPrevented : Evidence := .unknown
  requiredFrom : CaseAct := {}
  deriving Repr

def Facts.currentCare (f : Facts) : Guard :=
  let source := obstacleId
  .all [.check "Grundverhältnis und Zeitpunkt der Hindernisprüfung sind bezeichnet"
      (!f.linkage.id.isEmpty && !f.incident.isEmpty && f.assessmentAt ≤ f.case.asOf),
    supportedMatter f.matter source,
    match f.care with
    | .parents parties custody roster => .all [
      .check "Vertretungszuständiger Elternkreis ist für dieses Grundverhältnis bezeichnet"
        (f.linkage.kind == .parental && parties.length == parties.eraseDups.length &&
          parties.all (fun p => !p.isEmpty && p != f.case.ward)),
      fact source "Die bezeichneten Eltern wären für diese Angelegenheit ohne Hindernis rechtlich zuständig" custody,
      match roster with
      | .yes => .check "Vollständig erhobener Elternkreis enthält Sorgeberechtigte" !parties.isEmpty
      | .no | .unknown => gap source "Vollständiger Kreis der zuständigen Eltern ist festgestellt"
      | .disputed => fact source "Vollständigkeit des Kreises der Sorgeberechtigten ist streitig" .disputed]
    | .guardian office permitted => .all [
      .check "Historische Vormundschaft betrifft denselben Mündel und genau den Hinderniszeitpunkt"
        (f.linkage.kind == .guardianship && sameCase f.case office.case && f.assessmentAt == office.case.asOf),
      activeOffice office source,
      fact source "Vormund wäre für genau diese Angelegenheit zuständig, wenn das Hindernis entfiele" permitted]
    | .unknown => gap source "Rechtlich einschlägiges elterliches Sorgeverhältnis oder Vormundschaft ist zeitbezogen geklärt"
    | .disputed => fact source "Grundverhältnis der Pflegeangelegenheit ist streitig" .disputed]

def Facts.custodianRequired (f : Facts) : Guard := .all [f.currentCare,
  f.requiredFrom.by f.case obstacleId "Das konkrete Vertretungs- oder Besorgungshindernis ist eingetreten" f.assessmentAt,
  fact obstacleId "Der gesamte zuständige Elternkreis oder der zuständige Vormund ist gerade an dieser Angelegenheit verhindert"
    f.allLegallyQualifiedCaregiversPrevented]

def Facts.noticeOwed (f : Facts) : Guard := f.custodianRequired

structure Exercise where
  obstacle : Facts
  office : Office
  reviewedMatter : CareMatter
  appointmentCoversReviewedMatter : Evidence := .unknown
  deriving Repr

def Exercise.dutyAndAuthority (f : Exercise) : Guard := .all [
  f.obstacle.custodianRequired, f.office.hasBasis .obstacle mandateId, f.office.isCurrent mandateId,
  .check "Bestellung betrifft diese Verhinderung, dieselbe Angelegenheit und dasselbe Grundverhältnis"
    (sameCase f.obstacle.case f.office.case && f.obstacle.case.asOf == f.office.case.asOf &&
     f.obstacle.matter == f.office.matter && f.office.underlyingCare == some f.obstacle.linkage &&
     f.office.basisReference == f.obstacle.incident &&
     !(f.obstacle.care.holders.contains f.office.curator)),
  atOrBefore f.obstacle.requiredFrom.event.time f.office.effective.event.time mandateId
    "Wirksame Pflegschaft liegt bei oder nach dem zugeordneten Hindernis",
  supportedMatter f.reviewedMatter mandateId,
  (match f.office.matter with
  | .individual _ => .check "Einzelauftrag und geprüfte Angelegenheit stimmen überein" (f.office.matter == f.reviewedMatter)
  | _ => .top),
  fact mandateId "Gerade die geprüfte Angelegenheit liegt im übertragenen Aufgabenbereich"
    f.appointmentCoversReviewedMatter]

structure Notification where
  obstacle : Facts
  notification : MatterAct := {}
  familyCourtReceivedThisNotice : Evidence := .unknown
  givenWithoutUndueDelay : Evidence := .unknown
  deriving Repr

def Notification.performedPromptly (f : Notification) : Guard := .all [f.obstacle.noticeOwed,
  .check "Anzeige stammt aus dem rechtlich zuständigen Elternkreis oder vom zuständigen Vormund"
    (f.obstacle.care.holders.contains f.notification.party),
  f.notification.by f.obstacle.case f.notification.party f.obstacle.incident notifyId
    "Anzeige betrifft die konkret erforderlich gewordene Pflegschaft",
  atOrBefore f.obstacle.requiredFrom.event.time f.notification.act.event.time notifyId
    "Anzeige folgt dem Eintritt des Hindernisses",
  fact notifyId "Diese Anzeige ist dem zuständigen Familiengericht zugegangen" f.familyCourtReceivedThisNotice,
  fact notifyId "Die Anzeige wurde unter den festgestellten Umständen unverzüglich erstattet" f.givenWithoutUndueDelay]

def Exercise.findings (f : Exercise) : List (Branch String) :=
  [branch f.office.id "obstacle-custody-required" [obstacleId]
     "Für den bezeichneten Aufgabenbereich erhält der Mündel einen Pfleger." f.obstacle.custodianRequired f.obstacle.requiredFrom.event.time,
   branch f.office.id "specific-obstacle-curator-duty" [mandateId]
     "Der bestellte Pfleger hat den übertragenen Bereich im Interesse des Pfleglings zu dessen Wohl zu besorgen." f.dutyAndAuthority f.office.effective.event.time,
   branch f.office.id "specific-obstacle-curator-authority" [mandateId]
     "Der bestellte Pfleger darf den übertragenen Bereich besorgen und den Pflegling darin vertreten." f.dutyAndAuthority f.office.effective.event.time]

def Notification.findings (f : Notification) : List (Branch String) :=
  [branch f.obstacle.incident "family-court-notification-owed" [notifyId]
     "Die Eltern oder der Vormund haben die konkret erforderlich gewordene Pflegschaft unverzüglich dem Familiengericht anzuzeigen."
     f.obstacle.noticeOwed f.obstacle.requiredFrom.event.time,
   branch f.obstacle.incident "family-court-promptly-notified" [notifyId]
     "Der zugeordnete Sorgeverantwortliche hat das zuständige Familiengericht im belegten Fall unverzüglich unterrichtet."
     f.performedPromptly f.notification.act.event.time]

end Obstacle

namespace Prenatal

structure Facts where
  case : WardCase
  matter : CareMatter
  assessmentAt : Tick
  alreadyConceivedAtAssessment : Evidence := .unknown
  lackedBirthAtAssessment : Evidence := .unknown
  futureRightNeedsProtection : Evidence := .unknown
  parentsWouldBePreventedIfBorn : Evidence := .unknown
  birth : CaseAct := {}
  appointment : Option Office := none
  deriving Repr

def Facts.beforeBirth (f : Facts) (atTime : Tick) : Guard :=
  let source := prenatalId
  .all [.check "Vorgeburtliche Einordnung liegt bis zum Bewertungszeitpunkt" (atTime ≤ f.case.asOf),
    (match f.birth.event.occurred with
    | .yes => .all [f.birth.by f.case source "Geburtsereignis gehört zu dem konkret bezeichneten Kind" f.case.asOf,
      match f.birth.event.time with
      | some t =>
        if atTime == t then gap source "Reihenfolge der Geburt und des Rechtsvorgangs bei gleicher Zeitmarke ist geklärt"
        else if atTime < t then
          if atTime == f.assessmentAt && f.lackedBirthAtAssessment == .no then
            fact source "Vorgeburtliche Einordnung und belegte Geburt widersprechen sich" .disputed
          else .top
        else if atTime == f.assessmentAt && f.lackedBirthAtAssessment == .yes then
          fact source "Die ausgewiesene Geburt liegt bereits vor dem als vorgeburtlich eingeordneten Zeitpunkt" .disputed
        else .bottom
      | none => gap source "Geburtszeitpunkt ist bestimmt"]
    | .no => .all [f.birth.matches f.case source,
        if f.birth.event.time.isSome || atTime == f.assessmentAt && f.lackedBirthAtAssessment == .no then
          fact source "Explizit ausgebliebene Geburt widerspricht dem Geburtsbefund in der vorgeburtlichen Prüfung" .disputed
        else .top]
    | .unknown =>
      if atTime ≤ f.assessmentAt then fact source "Kind war zum geprüften Zeitpunkt noch ungeboren"
        f.lackedBirthAtAssessment
      else gap source "Geburtsstand im späteren Zeitpunkt ist belegt"
    | .disputed => fact source "Geburtsereignis oder vorgeburtlicher Bezug sind streitig" .disputed)]

def Facts.canAppoint (f : Facts) : Guard := .all [supportedMatter f.matter prenatalId,
  f.beforeBirth f.assessmentAt,
  fact prenatalId "Rechtlicher Fallbefund betrifft ein bereits gezeugtes Kind" f.alreadyConceivedAtAssessment,
  fact prenatalId "Die bezeichneten zukünftigen Rechte des Kindes sind zu wahren" f.futureRightNeedsProtection,
  fact prenatalId "Die Eltern wären hinsichtlich dieser Rechte an der Sorge gehindert, wenn das Kind bereits geboren wäre"
    f.parentsWouldBePreventedIfBorn]

def Facts.wasAppointedPrenatally (f : Facts) : Guard := .all [f.canAppoint,
  match f.appointment with
  | some office => .all [
      .check "Vorgeburtliche Bestellung betrifft denselben Fall und genau die künftigen Rechte"
        (sameCase f.case office.case && f.case.asOf == office.case.asOf && f.matter == office.matter),
      office.hasBasis .prenatal prenatalId, office.operativeAt f.case.asOf prenatalId,
      atOrBefore (some f.assessmentAt) office.issued.event.time prenatalId
        "Der bestätigte vorgeburtliche Bedarf lag beim Erlass der zugeordneten Entscheidung vor",
      match office.effective.event.time with
      | some t => f.beforeBirth t
      | none => gap prenatalId "Zeitpunkt der wirksam gewordenen vorgeburtlichen Bestellung ist geklärt"]
  | none => gap prenatalId "Gerichtliche Bestellung des Pflegers und ihr Wirksamwerden sind belegt"]

def Facts.endsAtBirth (f : Facts) : Guard := .all [f.wasAppointedPrenatally,
  f.birth.by f.case birthId "Geburt genau dieses Kindes ist eingetreten" f.case.asOf]

def Facts.findings (f : Facts) : List (Branch String) :=
  [branch f.case.ward "prenatal-curator-permitted" [prenatalId]
     "Zur verfahrensbezogen festgestellten Wahrung der künftigen Rechte kann vor der Geburt ein Pfleger bestellt werden."
     f.canAppoint (some f.assessmentAt),
   branch f.case.ward "prenatal-curator-appointed" [prenatalId]
     "Die zugeordnete Pflegschaft ist vor der Geburt gerichtlich wirksam angeordnet."
     f.wasAppointedPrenatally (f.appointment.bind fun o => o.effective.event.time),
   branch f.case.ward "prenatal-curatorship-ended-at-birth" [birthId]
     "Die vorgeburtliche Pflegschaft endet mit der Geburt dieses Kindes."
     f.endsAtBirth f.birth.event.time]

end Prenatal

namespace Gift

structure Acquisition where
  case : WardCase
  asset : String
  donor : String
  directiveId : String
  underlyingCare : CareLink
  acquisition : AcquisitionSource
  dispositionForm : DirectionOrigin
  directive : MatterAct := {}
  propertyTransfer : MatterAct := {}
  minorAtTransfer : Evidence := .unknown
  propertyActuallyAcquired : Evidence := .unknown
  underlyingCareCoversThisAsset : Evidence := .unknown
  exclusionCoversAllOtherwiseCompetent : Evidence := .unknown
  otherParentRetainsManagement : Evidence := .unknown
  dispositionLegallyAssignedToThisAsset : Evidence := .unknown
  deriving Repr

def Acquisition.origin (f : Acquisition) (source : String) : Guard :=
  fact source "Erwerb erfolgt aus einem der gesetzlich bezeichneten Gründe"
    (match f.acquisition with
      | .succession | .gratuitousOnDeath | .gratuitousLifetime => .yes
      | .other => .no | .unknown => .unknown | .disputed => .disputed)

def Acquisition.form (f : Acquisition) (source : String) : Guard := .all [
  .check "Zuwendender, begünstigtes Kind, Anordnung und Vermögensposition sind eindeutig bezeichnet"
    (!f.asset.isEmpty && !f.donor.isEmpty && !f.directiveId.isEmpty && !f.case.ward.isEmpty && f.donor != f.case.ward),
  fact source "Der Erblasser ordnet letztwillig an oder der Zuwendende trifft die Anordnung bei der Zuwendung"
    (match f.acquisition, f.dispositionForm with
      | .disputed, _ | _, .disputed => .disputed
      | .unknown, _ | _, .unknown => .unknown
      | .succession, .testament | .gratuitousOnDeath, .givenAtTransfer | .gratuitousLifetime, .givenAtTransfer => .yes
      | _, _ => .no),
  f.directive.by f.case f.donor f.asset source "Die rechtlich einschlägige Anordnung dieses Erblassers oder Zuwendenden ist dokumentiert",
  fact source "Die Anordnung betrifft genau dieses Kind und dieselbe Vermögensposition" f.dispositionLegallyAssignedToThisAsset]

def Acquisition.received (f : Acquisition) : Guard := .all [f.origin giftAcquisitionId,
  f.propertyTransfer.by f.case f.case.ward f.asset giftAcquisitionId "Erwerb ist der bezeichneten Person und dem Vermögen zugeordnet",
  fact giftAcquisitionId "Das bezeichnete Vermögen wurde rechtlich tatsächlich erworben" f.propertyActuallyAcquired,
  fact giftAcquisitionId "Die empfangende Person war im Zeitpunkt dieses Erwerbs minderjährig" f.minorAtTransfer]

def Acquisition.requiresCustodian (f : Acquisition) : Guard := .all [f.received, f.form giftExclusionId,
  atOrBefore f.directive.act.event.time f.propertyTransfer.act.event.time giftExclusionId
    "Die maßgebliche Anordnung liegt bei oder vor dem ihr zugeordneten Erwerb",
  .check "Grundverhältnis der sonstigen Vermögensverwaltung ist bezeichnet" !f.underlyingCare.id.isEmpty,
  fact giftExclusionId "Die bezeichnete elterliche Sorge oder Vormundschaft würde dieses Vermögen ohne die Verfügung erfassen"
    f.underlyingCareCoversThisAsset,
  fact giftExclusionId "Die Anordnung schließt den sonst für dieses Vermögen zuständigen Elternkreis oder Vormund von der Verwaltung aus"
    f.exclusionCoversAllOtherwiseCompetent,
  match f.underlyingCare.kind with
  | .parental => absent giftExclusionId
      "Ein verbleibender Elternteil übt nach § 1638 Absatz 3 die Verwaltung und Vertretung für genau dieses Vermögen aus"
      f.otherParentRetainsManagement
  | .guardianship => .top
  | .unknown => gap giftExclusionId "Sonstige Vermögensverwaltung durch Eltern oder Vormund ist eingeordnet"
  | .disputed => fact giftExclusionId "Sonstige Vermögensverwaltung durch Eltern oder Vormund ist streitig" .disputed]

structure Award where
  acquisition : Acquisition
  office : Office
  minorAtAppointment : Evidence := .unknown
  deriving Repr

def Award.appointed (f : Award) : Guard :=
  let a := f.acquisition
  let office := f.office
  .all [a.requiresCustodian, office.hasBasis .gift giftExclusionId, office.operativeAt a.case.asOf giftExclusionId,
    .check "Gerichtliche Zuwendungspflegschaft betrifft genau denselben Erwerb"
      (sameCase a.case office.case && a.case.asOf == office.case.asOf && office.matter == .individual a.asset &&
        office.underlyingCare == some a.underlyingCare && office.basisReference == a.directiveId),
    atOrBefore a.propertyTransfer.act.event.time office.effective.event.time giftExclusionId
      "Wirksame Bestellung ist dem bereits eingetretenen Erwerb zeitlich zugeordnet",
    fact giftExclusionId "Die geschützte Person war bei dieser Bestellung weiterhin minderjährig" f.minorAtAppointment]

def Award.findings (f : Award) : List (Branch String) :=
  [branch f.acquisition.asset "qualified-minor-acquisition" [giftAcquisitionId]
      "Der minderjährige Pflegling hat das zugeordnete Vermögen durch einen der bezeichneten Erwerbsgründe erlangt."
      f.acquisition.received f.acquisition.propertyTransfer.act.event.time,
   branch f.acquisition.asset "gift-custodian-required" [giftAcquisitionId, giftExclusionId]
      "Der Erwerb und der wirksam angeordnete Ausschluss der sonst Zuständigen tragen die Zuwendungspflegschaft."
      f.acquisition.requiresCustodian f.acquisition.propertyTransfer.act.event.time,
   branch f.acquisition.asset "gift-custodian-actually-appointed" [giftExclusionId]
      "Für genau diesen Erwerb ist die gerichtliche Bestellung des Zuwendungspflegers wirksam geworden."
      f.appointed f.office.effective.event.time]

structure Nomination where
  acquisition : Acquisition
  nominee : String
  selectionId : String
  directiveNamesNominee : Evidence := .unknown
  minorInThisSelection : Evidence := .unknown
  consentToBypass : MatterAct := {}
  disqualifiedUnderCorresponding1784 : Evidence := .unknown
  appointmentContraryToWelfare : Evidence := .unknown
  completedAge : Option Nat := none
  objection : MatterAct := {}
  objectionConcernsNominee : String := ""
  legalImpediment : Evidence := .unknown
  factualImpediment : Evidence := .unknown
  demand : DemandForReadiness := {}
  deriving Repr

def Nomination.named (f : Nomination) : Guard := .all [f.acquisition.form nomineeId,
  .check "Benannter Zuwendungspfleger ist bestimmt und vom Begünstigten verschieden"
    (!f.nominee.isEmpty && f.nominee != f.acquisition.case.ward),
  fact nomineeId "Die genau zugeordnete Anordnung benennt diese Person als Zuwendungspfleger"
    f.directiveNamesNominee]

private def ageAtLeast14 (years : Option Nat) : Guard :=
  match years with
  | some age => .check "Pflegling hat zum maßgeblichen Zeitpunkt das vierzehnte Lebensjahr vollendet" (14 ≤ age)
  | none => gap bypassId "Rechtlich bestimmtes vollendetes Lebensalter des Pfleglings ist festgestellt"

def Nomination.bypass (f : Nomination) : Guard :=
  let c := f.acquisition.case
  .all [f.named, f.acquisition.requiresCustodian,
    .check "Die Auswahl für das zugewandte Vermögen ist bezeichnet" !f.selectionId.isEmpty,
    fact bypassId "Der Begünstigte war in der geprüften Auswahl minderjährig" f.minorInThisSelection,
    .any [f.consentToBypass.by c f.nominee f.selectionId bypassId
            "Die benannte Person hat dem Übergehen bei dieser Auswahl zugestimmt",
      fact bypassId "§ 1784 schließt genau diese Person in entsprechender Anwendung aus oder begründet ein einschlägiges Soll-Hindernis"
        f.disqualifiedUnderCorresponding1784,
      fact bypassId "Die Bestellung dieser Person zum Zuwendungspfleger würde dem Wohl des Pfleglings widersprechen"
        f.appointmentContraryToWelfare,
      .all [ageAtLeast14 f.completedAge,
        fact bypassId "Der Widerspruch betrifft genau die Bestellung der konkret benannten Person"
          (if f.objectionConcernsNominee.isEmpty then .unknown
            else if f.objectionConcernsNominee == f.nominee then .yes else .no),
        f.objection.by c c.ward f.selectionId bypassId
          "Der Pflegling widerspricht der Bestellung des konkret Benannten in diesem Auswahlverfahren"],
      fact bypassId "Die benannte Person ist aus rechtlichen Gründen an der Übernahme verhindert" f.legalImpediment,
      fact bypassId "Die benannte Person ist aus tatsächlichen Gründen an der Übernahme verhindert" f.factualImpediment,
      .all [fact bypassId "Die Aufforderung ist der konkreten Auswahl zugeordnet"
              (if f.demand.selectionId.isEmpty then .unknown else if f.demand.selectionId == f.selectionId then .yes else .no),
        noReadinessAfterFourWeeks f.demand c f.nominee]]]

def Nomination.findings (f : Nomination) : List (Branch String) :=
  [branch f.nominee "donor-nominee-named" [nomineeId] "Genau diese Person ist in der zugeordneten Anordnung als Zuwendungspfleger benannt."
      f.named f.acquisition.directive.act.event.time,
   branch f.nominee "nomination-bypass-under-corresponding-1783" [bypassId]
      "Die Voraussetzungen eines Übergehens der benannten Person sind in entsprechender Anwendung des § 1783 geprüft."
      f.bypass]

structure NomineeReplacement where
  nomination : Nomination
  incumbent : Award
  temporarilyPreventedAndBypassed : Evidence := .unknown
  originalImpedimentHasCeased : Evidence := .unknown
  minorAtReplacementReview : Evidence := .unknown
  bypassAct : MatterAct := {}
  appointmentStartingThePeriod : CaseAct := {}
  deadline : LegalLimit := {}
  application : MatterAct := {}
  dismissalContraryToWelfare : Evidence := .unknown
  wardAgeAtDecision : Option Nat := none
  rulingOutExactWardObjection : Evidence := .unknown
  deriving Repr

def NomineeReplacement.appointmentRequired (f : NomineeReplacement) : Guard :=
  let n := f.nomination
  let a := f.incumbent
  let c := n.acquisition.case
  .all [n.named, a.appointed, a.office.isCurrent bypassId,
    .check "Der neue Antrag betrifft dieselbe Vermögensposition und eine vom bisherigen Pfleger verschiedene Person"
      (sameCase c a.acquisition.case && c.asOf == a.acquisition.case.asOf &&
        n.acquisition.asset == a.acquisition.asset && n.nominee != a.office.curator &&
        n.acquisition.donor == a.acquisition.donor &&
        n.acquisition.directiveId == a.acquisition.directiveId &&
        n.acquisition.directive.act.event.time == a.acquisition.directive.act.event.time),
    f.bypassAct.by c n.nominee a.office.id bypassId
      "Die nominierte Person wurde im konkreten Verfahren bei der bisherigen Bestellung übergangen",
    fact bypassId "Anfängliche rechtliche oder tatsächliche Verhinderung lag vor und war vorübergehend"
      f.temporarilyPreventedAndBypassed,
    fact bypassId "Das ursprüngliche Hindernis ist im Zeitpunkt der erneuten gerichtlichen Prüfung entfallen"
      f.originalImpedimentHasCeased,
    fact bypassId "Die geschützte Person ist bei der Prüfung der Ersatzbestellung weiterhin minderjährig"
      f.minorAtReplacementReview,
    atOrBefore f.bypassAct.act.event.time a.office.issued.event.time bypassId
      "Übergehen liegt bei oder vor der Bestellung des Amtsinhabers",
    f.appointmentStartingThePeriod.by c bypassId
      "Rechtlich fristauslösende Bestellung betrifft genau diese Bestellung des bisherigen Pflegers" c.asOf,
    atOrBefore a.office.issued.event.time f.appointmentStartingThePeriod.event.time bypassId
      "Der zugeordnete Fristbeginn liegt bei oder nach Erlass",
    atOrBefore f.appointmentStartingThePeriod.event.time a.office.effective.event.time bypassId
      "Der zugeordnete Fristbeginn liegt spätestens beim Wirksamwerden",
    f.application.by c n.nominee a.office.id bypassId
      "Die benannte Person beantragt ihre Bestellung anstelle dieses bisherigen Pflegers",
    fact bypassId "Die sechsmonatige Frist ist für die bezeichnete Bestellung rechtlich bestimmt" f.deadline.legallyDetermined,
    (match f.deadline.anchoredTo, f.deadline.firstExcluded, f.appointmentStartingThePeriod.event.time, f.application.act.event.time with
    | some start, some cutoff, some relevant, some application =>
      if start != relevant || start ≥ cutoff then
        fact bypassId "Fristbeleg und zeitlich zugeordnete Bestellung widersprechen einander" .disputed
      else .check "Antrag liegt in der rechtlich bestimmten Sechsmonatsfrist" (start ≤ application && application < cutoff)
    | _, _, _, _ => gap bypassId "Fristgrenze und Eingang des zugeordneten Antrags sind bestimmt"),
    absent bypassId "Entlassung des bisherigen Pflegers würde dem Wohl des Pfleglings widersprechen"
      f.dismissalContraryToWelfare,
    .any [.deny (ageAtLeast14 f.wardAgeAtDecision),
      fact bypassId "Ein Widerspruch des Pfleglings gerade gegen die Entlassung dieses Pflegers ist zum Entscheidungszeitpunkt ausgeschlossen"
        f.rulingOutExactWardObjection]]

def NomineeReplacement.findings (f : NomineeReplacement) : List (Branch String) :=
  [branch f.nomination.nominee "replace-incumbent-after-temporary-prevention" [bypassId]
    "Der benannte Zuwendungspfleger ist unter den festgestellten Voraussetzungen anstelle des bisherigen Pflegers zu bestellen."
    f.appointmentRequired]

inductive Restriction where
  | section1843 | section1845 | section1846 | section1848
  | section1849First (number : Nat) | section1849SecondSentence | section1865
  | other | unknown | disputed
  deriving BEq, Repr

def Restriction.covered (r : Restriction) : Guard :=
  fact donorExemptionId "Die ausgewählte Vermögensbeschränkung gehört zum gesetzlichen Befreiungskatalog"
    (match r with
     | .section1843 | .section1845 | .section1846 | .section1848 | .section1849SecondSentence | .section1865 => .yes
     | .section1849First n => if n == 1 || n == 2 then .yes else .no
     | .other => .no | .unknown => .unknown | .disputed => .disputed)

structure Exemption where
  award : Award
  id : String
  restriction : Restriction
  donorExemptionCoversThisCuratorAndRestriction : Evidence := .unknown
  remainsEffectiveBeforeChange : Evidence := .unknown
  deriving Repr

def Exemption.directed (f : Exemption) : Guard := .all [
  f.award.acquisition.form donorExemptionId, f.restriction.covered,
  .check "Befreiung ist für den bestellten Pfleger und das zugewandte Vermögen eindeutig bezeichnet" !f.id.isEmpty,
  fact donorExemptionId "Die vom Zuwendenden wirksam getroffene Befreiung erfasst diesen Zuwendungspfleger und genau diese Beschränkung"
    f.donorExemptionCoversThisCuratorAndRestriction]

def Exemption.granted (f : Exemption) : Guard := .all [f.award.appointed, f.directed]

def Exemption.current (f : Exemption) : Guard := .all [f.granted, f.award.office.isCurrent donorExemptionId,
  fact donorExemptionId "Befreiung galt im rechtlich maßgeblichen Prüfzeitpunkt vor der fraglichen Änderung"
    f.remainsEffectiveBeforeChange]

structure OverviewSchedule where
  exemption : Exemption
  longerPeriod : Option Nat := none
  courtDeterminedPeriod : MatterAct := {}
  intervalLegallyDetermined : Evidence := .unknown
  longerPeriodLegallyExcluded : Evidence := .unknown
  deriving Repr

def OverviewSchedule.extended (f : OverviewSchedule) : Guard :=
  let e := f.exemption
  .all [e.current, match f.longerPeriod with
    | some years => .all [
      .check "Längerer gerichtlich bestimmter Übersichtsabstand übersteigt ein Jahr und beträgt höchstens fünf Jahre" (1 < years && years ≤ 5),
      f.courtDeterminedPeriod.by e.award.acquisition.case e.award.office.curator e.id overviewId
        "Gericht hat für diesen Pfleger den längeren Übersichtsabstand wirksam bestimmt",
      fact overviewId "Dauer und Kalendertakt der gerichtlichen Anordnung sind eingeordnet" f.intervalLegallyDetermined]
    | none => match f.longerPeriodLegallyExcluded with
      | .yes => .bottom
      | .disputed => fact overviewId "Längerer gerichtlicher Übersichtsabstand ist streitig" .disputed
      | _ => gap overviewId "Längerer gerichtlicher Übersichtsabstand ist vollständig geprüft"]

def OverviewSchedule.annual (f : OverviewSchedule) : Guard := .all [f.exemption.current, .deny f.extended]

def OverviewSchedule.findings (f : OverviewSchedule) : List (Branch String) :=
  let name := f.exemption.id
  [branch name "specific-donor-exemption-directed" [donorExemptionId]
     "Die Testaments- oder Zuwendungsanordnung bezeichnet die Befreiung für gerade diesen Pfleger im gesetzlichen Katalog."
     f.exemption.directed f.exemption.award.acquisition.directive.act.event.time,
   branch name "specific-donor-exemption" [donorExemptionId]
     "Die wirksame Befreiung erfasst den konkret bezeichneten Pfleger und die ausgewiesene Beschränkung."
     f.exemption.granted,
   branch name "annual-overview-owed" [overviewId]
     "In entsprechender Anwendung des § 1859 Absatz 1 Satz 2 ist jährlich eine Vermögensübersicht einzureichen." f.annual,
   branch name "longer-overview-interval-determined" [overviewId]
     "Der gerichtliche Übersichtsabstand im geprüften Bereich beträgt höchstens fünf Jahre." f.extended f.courtDeterminedPeriod.act.event.time]

structure ExemptionChange where
  exemption : Exemption
  significantRiskToProtectedAssets : Evidence := .unknown
  donorAlive : Evidence := .unknown
  donorPermanentlyUnable : Evidence := .unknown
  donorPermanentlyUnlocatable : Evidence := .unknown
  consent : MatterAct := {}
  replacement : MatterAct := {}
  liftOrder : MatterAct := {}
  deriving Repr

def ExemptionChange.riskRequiresLift (f : ExemptionChange) : Guard := .all [f.exemption.current,
  fact jeopardyId "Fortgeltung genau dieser Befreiung gefährdet das Vermögen dieses Pfleglings erheblich"
    f.significantRiskToProtectedAssets]

def ExemptionChange.relevantDonorConsent (f : ExemptionChange) : Guard :=
  let e := f.exemption
  let a := e.award.acquisition
  .all [e.current, fact donorConsentId "Der Zuwendende lebt bei der geprüften Abweichung" f.donorAlive,
    f.consent.by a.case a.donor e.id donorConsentId "Dieser Zuwendende stimmt der konkreten Abweichung wirksam zu",
    atOrBefore a.directive.act.event.time f.consent.act.event.time donorConsentId
      "Zustimmung betrifft eine bereits getroffene Befreiung"]

def ExemptionChange.replacementRequired (f : ExemptionChange) : Guard := .all [f.riskRequiresLift,
  fact substituteConsentId "Der Zuwendende lebt" f.donorAlive,
  .any [fact substituteConsentId "Zuwendender kann dauerhaft keine Erklärung abgeben" f.donorPermanentlyUnable,
    fact substituteConsentId "Aufenthalt des Zuwendenden ist dauerhaft unbekannt" f.donorPermanentlyUnlocatable]]

def ExemptionChange.courtActAfterExemption (f : ExemptionChange) (event : MatterAct) (source : String) : Guard :=
  let e := f.exemption
  let atTime := event.act.event.time
  .all [atOrBefore e.award.acquisition.directive.act.event.time atTime source
      "Die Befreiungsanordnung liegt bei oder vor dem wirksamen gerichtlichen Änderungsakt",
    atOrBefore e.award.office.effective.event.time atTime source
      "Die konkrete Befreiung des bestellten Pflegers wirkt spätestens beim gerichtlichen Änderungsakt"]

def ExemptionChange.replaced (f : ExemptionChange) : Guard :=
  let e := f.exemption
  .all [f.replacementRequired, e.award.office.isCurrent substituteConsentId,
    f.replacement.by e.award.acquisition.case e.award.office.curator e.id substituteConsentId
      "Das Gericht hat die Zustimmung gerade zur Änderung dieser Befreiung wirksam ersetzt",
    f.courtActAfterExemption f.replacement substituteConsentId]

def ExemptionChange.courtLiftEffective (f : ExemptionChange) : Guard :=
  let e := f.exemption
  .all [f.riskRequiresLift,
    f.liftOrder.by e.award.acquisition.case e.award.office.curator e.id jeopardyId
      "Die gerichtliche Aufhebung der konkret bezeichneten Befreiung ist wirksam geworden",
    f.courtActAfterExemption f.liftOrder jeopardyId,
    .any [absent donorConsentId "Der Zuwendende lebt" f.donorAlive,
      .all [f.relevantDonorConsent, atOrBefore f.consent.act.event.time f.liftOrder.act.event.time donorConsentId
        "Wirksame Zustimmung liegt bei oder vor der gerichtlichen Aufhebung"],
      .all [f.replaced, atOrBefore f.replacement.act.event.time f.liftOrder.act.event.time substituteConsentId
        "Wirksame gerichtliche Ersetzung liegt bei oder vor der Aufhebung"]]]

def ExemptionChange.findings (f : ExemptionChange) : List (Branch String) :=
  let name := f.exemption.id
  [branch name "substantial-risk-requires-exemption-removal" [jeopardyId]
     "Bei erheblicher Gefährdung des Vermögens greift die gesetzliche Aufhebungsanforderung. Der Zustimmungsweg ist gesondert."
     f.riskRequiresLift,
   branch name "living-donor-consent-allows-deviation" [donorConsentId]
     "Die konkret zugeordnete Zustimmung des lebenden Zuwendenden ist für die Abweichung erforderlich und genügend."
     f.relevantDonorConsent f.consent.act.event.time,
   branch name "court-must-replace-living-donor-consent" [substituteConsentId]
     "Bei dauerhafter Verhinderung oder dauerhaft unbekanntem Aufenthalt hat das Gericht die Zustimmung für die belegte Gefährdungslage zu ersetzen."
     f.replacementRequired,
   branch name "court-replaced-living-donor-consent" [substituteConsentId]
     "Der gerichtliche Ersatz der Zustimmung zur konkret bezeichneten Befreiung wurde wirksam."
     f.replaced f.replacement.act.event.time,
   branch name "court-exemption-removal-effective" [jeopardyId, donorConsentId, substituteConsentId]
     "Die gerichtliche Aufhebung der Befreiung ist mit dem rechtlich festgestellten Zustimmungsweg wirksam geworden."
     f.courtLiftEffective f.liftOrder.act.event.time]

structure Compensation where
  award : Award
  claim : String
  protectedPersonImpecunious : Evidence := .unknown
  usableSkillsLegallyAssessed : Evidence := .unknown
  scopeAndDifficultyLegallyAssessed : Evidence := .unknown
  hourlyRateCents : Option Nat := none
  estimatedRateLegallyAppropriate : Evidence := .unknown
  deriving Repr

def Compensation.rateBasis (f : Compensation) : Guard := .all [f.award.appointed,
  .check "Vergütungsposition ist bezeichnet" !f.claim.isEmpty,
  absent rateId "Pflegling ist für den Ausgang der Vergütungsprüfung mittellos" f.protectedPersonImpecunious,
  fact rateId "Vorhandensein und Nutzen von Fachkenntnissen dieser Person für die konkreten Aufgaben sind eingeordnet"
    f.usableSkillsLegallyAssessed,
  fact rateId "Umfang und Schwierigkeit der konkreten Angelegenheiten wurden eingeordnet" f.scopeAndDifficultyLegallyAssessed]

def Compensation.rateDetermined (f : Compensation) : Guard := .all [f.rateBasis,
  match f.hourlyRateCents with
  | some _ => fact rateId "Dieser ausgewiesene Stundensatz ist im konkreten Fall rechtlich eingeordnet"
      f.estimatedRateLegallyAppropriate
  | none => gap rateId "Rechtlich festgestellte Höhe des Stundensatzes"]

def Compensation.findings (f : Compensation) : List (Branch String) :=
  [branch f.claim "hourly-rate-criteria-apply" [rateId] "Bei verneinter Mittellosigkeit richtet sich der Satz nach Fachkenntnissen, Umfang und Schwierigkeit."
     f.rateBasis,
   branch f.claim "hourly-rate-determined-from-reviewed-factors" [rateId]
     (match f.hourlyRateCents with
       | some c => s!"Der rechtlich bestimmte Stundensatz beträgt für diese Aufgaben {c} Cent."
       | none => "Die rechtliche Feststellung eines Stundensatzes bleibt offen.") f.rateDetermined]

structure Recourse where
  award : Award
  claim : String
  judiciallyConfirmedUnderlyingClaim : Evidence := .unknown
  treasuryPayment : MatterAct := {}
  paidCents : Option Nat := none
  legallyPaidInSatisfaction : Evidence := .unknown
  deathOfProtectedPerson : MatterAct := {}
  heir : String := ""
  heirOfThisProtectedPerson : Evidence := .unknown
  estateValueAtDeathLegallyDetermined : Evidence := .unknown
  estateValueBelowCorrespondingBase : Evidence := .unknown
  estateValueBelowCareAllowance : Evidence := .unknown
  qualifyingHouseholdCareByRelativeOrPartnerUntilDeath : Evidence := .unknown
  exceptionalHardship : Evidence := .unknown
  claimExtinguishedUnderCorrespondingDeadline : Evidence := .unknown
  claimElapsed : MatterAct := {}
  deriving Repr

def Recourse.treasurySubrogation (f : Recourse) : Guard := .all [f.award.appointed,
  .check "Befriedigte Vergütungsforderung ist bestimmt" !f.claim.isEmpty,
  fact recourseId "Dieser Anspruch des Pflegers gegen den Pflegling ist rechtlich festgestellt"
    f.judiciallyConfirmedUnderlyingClaim,
  f.treasuryPayment.by f.award.acquisition.case f.award.office.curator f.claim recourseId
    "Die Staatskasse hat den Pfleger wegen genau dieser Forderung befriedigt",
  atOrBefore f.award.office.effective.event.time f.treasuryPayment.act.event.time recourseId
    "Befriedigung dieser Vergütungsforderung liegt bei oder nach dem zugeordneten Wirksamwerden",
  match f.paidCents with
  | some amount => .check "Umfang der Befriedigung ist positiv bestimmt" (amount > 0)
  | none => gap recourseId "Der tatsächlich von der Staatskasse bezahlte Umfang ist geklärt",
  fact recourseId "Die Zahlung ist rechtlich als Befriedigung gerade dieses Anspruchs eingeordnet" f.legallyPaidInSatisfaction]

def Recourse.heirLiabilityLimited (f : Recourse) : Guard := .all [f.treasurySubrogation,
  .check "Der bezeichnete Erbe ist vom Pflegling verschieden" (!f.heir.isEmpty && f.heir != f.award.acquisition.case.ward),
  fact recourseId "Diese Person ist die rechtlich bestätigte Erbin oder der Erbe des Pfleglings" f.heirOfThisProtectedPerson,
  f.deathOfProtectedPerson.by f.award.acquisition.case f.award.acquisition.case.ward f.claim recourseId
    "Tod des bezeichneten Pfleglings ist festgestellt",
  atOrBefore f.award.office.effective.event.time f.deathOfProtectedPerson.act.event.time recourseId
    "Der Tod des Pfleglings liegt bei oder nach Beginn der zugeordneten Pflegschaft"]

def Recourse.heirLiabilityCapMeasured (f : Recourse) : Guard := .all [f.heirLiabilityLimited,
  fact recourseId "Maßgeblicher Wert des Nachlasses im Zeitpunkt des Erbfalls ist rechtlich geprüft"
    f.estateValueAtDeathLegallyDetermined]

def Recourse.heirClaimRestricted (f : Recourse) : Guard := .all [f.heirLiabilityLimited,
  .any [fact recourseId "Der geprüfte Umfang liegt unter der entsprechenden Grenze des dreifachen Grundbetrags" f.estateValueBelowCorrespondingBase,
    .all [fact recourseId "Der geprüfte Nachlassumfang liegt unter dem Betrag von 15.340 Euro" f.estateValueBelowCareAllowance,
      fact recourseId "Verwandter, Ehegatte oder Lebenspartner lebte nicht nur vorübergehend bis zum Tod mit dem Pflegling im Haushalt und pflegte ihn"
        f.qualifyingHouseholdCareByRelativeOrPartnerUntilDeath],
    fact recourseId "Inanspruchnahme im geprüften Umfang würde im konkreten Fall eine besondere Härte bedeuten"
      f.exceptionalHardship]]

def Recourse.heirClaimExtinguished (f : Recourse) : Guard := .all [f.heirLiabilityLimited,
  fact recourseId "Die entsprechende Erlöschensfrist ist ausgehend vom zugeordneten Todesfall unter Berücksichtigung von § 103 Absatz 3 Satz 2 und 3 SGB XII rechtlich abgelaufen"
    f.claimExtinguishedUnderCorrespondingDeadline,
  f.claimElapsed.by f.award.acquisition.case f.heir f.claim recourseId
    "Der Ablauf betrifft den bezeichneten Anspruch gegen diesen Erben",
  before f.deathOfProtectedPerson.act.event.time f.claimElapsed.act.event.time recourseId
    "Der rechtlich bestimmte Ablauf liegt nach dem bezeichneten Todesfall"]

def Recourse.heirLiabilityTime (f : Recourse) : Option Tick :=
  match f.deathOfProtectedPerson.act.event.time, f.treasuryPayment.act.event.time with
  | some death, some payment => some (max death payment)
  | _, _ => none

def Recourse.findings (f : Recourse) : List (Branch String) :=
  [branch f.claim "paid-claim-transfers-to-public-treasury" [recourseId]
     (match f.paidCents with
      | some amount => s!"Der Anspruch geht im Umfang der Befriedigung durch die Staatskasse in Höhe von {amount} Cent auf diese über."
      | none => "Der Umfang des Forderungsübergangs entspricht dem Umfang der Befriedigung durch die Staatskasse.")
     f.treasurySubrogation f.treasuryPayment.act.event.time,
   branch f.claim "heir-liability-limited-to-estate-value" [recourseId]
     "Die Haftung des Erben ist auf den maßgeblichen Nachlasswert begrenzt. § 102 Absatz 3 und 4 SGB XII gilt entsprechend. § 1880 Absatz 2 ist auf den Erben nicht anzuwenden."
     f.heirLiabilityLimited f.heirLiabilityTime,
   branch f.claim "estate-value-at-death-determined-for-cap" [recourseId]
     "Für die Haftungsgrenze ist der rechtlich maßgebliche Rechenwert des beim Erbfall vorhandenen Nachlasses festgestellt."
     f.heirLiabilityCapMeasured f.deathOfProtectedPerson.act.event.time,
   branch f.claim "heir-claim-cannot-be-enforced-in-reviewed-scope" [recourseId]
     "Im konkret geprüften Umfang wird der Anspruch gegen den Erben gemäß § 102 Absatz 3 SGB XII entsprechend nicht geltend gemacht."
     f.heirClaimRestricted,
   branch f.claim "heir-claim-extinguished-after-legally-determined-period" [recourseId]
     "Der zugeordnete Anspruch gegen den Erben ist nach entsprechender Anwendung von § 102 Absatz 4 SGB XII erloschen."
     f.heirClaimExtinguished f.claimElapsed.act.event.time]

end Gift

namespace Ending

structure Revocation where
  office : Office
  lostOriginalGround : CaseAct := {}
  lossConcernsOriginalGroundAndExactScope : Evidence := .unknown
  revoked : MatterAct := {}
  existedImmediatelyBeforeLoss : Evidence := .unknown
  existedImmediatelyBeforeRevocation : Evidence := .unknown
  deriving Repr

def Revocation.required (f : Revocation) : Guard := .all [
  f.office.operativeAt f.office.case.asOf cancelId,
  f.lostOriginalGround.by f.office.case cancelId "Der ursprüngliche Anordnungsgrund ist weggefallen" f.office.case.asOf,
  before f.office.effective.event.time f.lostOriginalGround.event.time cancelId
    "Verlust des konkreten Anordnungsgrundes folgt auf Beginn der Pflegschaft",
  fact cancelId "Die konkrete Pflegschaft bestand unmittelbar vor dem Wegfall" f.existedImmediatelyBeforeLoss,
  fact cancelId "Wegfall betrifft gerade den Grund und den sachlichen Umfang dieser Anordnung"
    f.lossConcernsOriginalGroundAndExactScope]

def Revocation.effective (f : Revocation) : Guard := .all [f.required,
  f.revoked.by f.office.case f.office.curator f.office.id cancelId
    "Der gerichtliche Aufhebungsbeschluss ist für diese konkrete Pflegschaft wirksam",
  fact cancelId "Diese Pflegschaft bestand unmittelbar vor der Aufhebung"
    f.existedImmediatelyBeforeRevocation,
  atOrBefore f.lostOriginalGround.event.time f.revoked.act.event.time cancelId
    "Wirksame Aufhebung liegt bei oder nach Verlust des ursprünglichen Grundes"]

def Revocation.findings (f : Revocation) : List (Branch String) :=
  [branch f.office.id "court-must-revoke-after-loss-of-ground" [cancelId]
     "Beim festgestellten Wegfall des ursprünglichen Grundes hat das Gericht diese Pflegschaft aufzuheben."
     f.required f.lostOriginalGround.event.time,
   branch f.office.id "revocation-of-specific-curatorship-effective" [cancelId]
     "Die Aufhebung dieser Pflegschaft ist rechtlich wirksam geworden."
     f.effective f.revoked.act.event.time]

inductive AttachmentEnd where
  | parental (link : CareLink) (ended : CaseAct)
  | guardianship (link : CareLink) (ended : GuardianshipReplacementAndClose.Ending.Facts)
  | unknown | disputed
  deriving Repr

structure AutomaticClose where
  office : Office
  careEnded : AttachmentEnd := .unknown
  completedMatter : Option CareMatter := none
  completion : CaseAct := {}
  existedImmediatelyBeforeCareEnded : Evidence := .unknown
  existedImmediatelyBeforeCompletion : Evidence := .unknown
  deriving Repr

def AutomaticClose.careEndTime (f : AutomaticClose) : Option Tick :=
  match f.careEnded with | .parental _ e => e.event.time | .guardianship _ e => e.change.event.time | _ => none

def AutomaticClose.underlyingEndTrigger (f : AutomaticClose) : Guard := .all [
  f.office.operativeAt f.office.case.asOf parentEndId,
  before f.office.effective.event.time f.careEndTime parentEndId
    "Das Ende des Grundverhältnisses folgt auf die Bestellung zu dieser Pflegschaft",
  match f.careEnded with
  | .parental link ended => .all [
      .check "Die beendete elterliche Sorge ist das Grundverhältnis gerade dieser Pflegschaft"
        (link.kind == .parental && !link.id.isEmpty && f.office.underlyingCare == some link),
      ended.by f.office.case parentEndId "Ende der zugeordneten elterlichen Sorge ist festgestellt" f.office.case.asOf]
  | .guardianship link ended => .all [
      .check "Die vollständig beendete Vormundschaft gehört zu dieser Pflegschaft und derselben Akte"
        (link.kind == .guardianship && !link.id.isEmpty && f.office.underlyingCare == some link &&
          sameCase ended.case f.office.case && ended.case.asOf == f.office.case.asOf),
      ended.ends]
  | .unknown => gap parentEndId "Beendigung der konkreten elterlichen Sorge oder Vormundschaft ist geklärt"
  | .disputed => fact parentEndId "Ende des Grundverhältnisses ist streitig" .disputed]

def AutomaticClose.singleMatterTrigger (f : AutomaticClose) : Guard := .all [
  f.office.operativeAt f.office.case.asOf matterEndId,
  match f.office.matter, f.completedMatter with
  | .individual id, some (.individual finished) =>
    .check "Erledigt ist die einzige der Pflegschaft zugewiesene Angelegenheit" (!id.isEmpty && id == finished)
  | .individual _, none => gap matterEndId "Erledigte Angelegenheit ist genau diesem Pflegschaftsauftrag zugeordnet"
  | .unknown, _ => gap matterEndId "Auftrag ist als einzelne Angelegenheit rechtlich eingeordnet"
  | .disputed, _ => fact matterEndId "Auftragsumfang ist streitig" .disputed
  | _, _ => .bottom,
  f.completion.by f.office.case matterEndId "Erledigung der bezeichneten Angelegenheit ist festgestellt" f.office.case.asOf,
  before f.office.effective.event.time f.completion.event.time matterEndId
    "Erledigung liegt nach Beginn dieser Pflegschaft"]

private def noEarlierAutomaticEnd (other : Guard) (otherTime thisTime : Option Tick)
    (priorOffice : Evidence) (source : String) : Guard :=
  if other.established then
    match otherTime, thisTime with
    | some earlier, some current =>
      if earlier < current && priorOffice == .yes then
        fact source "Fortbestand vor diesem Ereignis widerspricht einem schon früher festgestellten gesetzlichen Ende" .disputed
      else .top
    | _, _ => gap source "Reihenfolge der beiden einschlägigen gesetzlichen Endereignisse ist bestimmt"
  else .top

def AutomaticClose.underlyingEnded (f : AutomaticClose) : Guard := .all [f.underlyingEndTrigger,
  fact parentEndId "Die bezeichnete Pflegschaft bestand unmittelbar vor dem Ende ihres Grundverhältnisses"
    f.existedImmediatelyBeforeCareEnded,
  noEarlierAutomaticEnd f.singleMatterTrigger f.completion.event.time f.careEndTime
    f.existedImmediatelyBeforeCareEnded parentEndId]

def AutomaticClose.singleMatterCompleted (f : AutomaticClose) : Guard := .all [f.singleMatterTrigger,
  fact matterEndId "Die bezeichnete Pflegschaft bestand unmittelbar vor der Erledigung ihrer einzelnen Angelegenheit"
    f.existedImmediatelyBeforeCompletion,
  noEarlierAutomaticEnd f.underlyingEndTrigger f.careEndTime f.completion.event.time
    f.existedImmediatelyBeforeCompletion matterEndId]

def AutomaticClose.findings (f : AutomaticClose) : List (Branch String) :=
  [branch f.office.id "automatic-end-when-attached-care-ends" [parentEndId]
     "Die Pflegschaft endet mit der rechtlich festgestellten Beendigung ihres konkreten Grundverhältnisses."
     f.underlyingEnded f.careEndTime,
   branch f.office.id "automatic-end-when-single-matter-finished" [matterEndId]
     "Die auf diese einzelne Angelegenheit begrenzte Pflegschaft endet mit deren Erledigung."
     f.singleMatterCompleted f.completion.event.time]

end Ending

namespace Correspondence

inductive Stage where
  | selection (pertinentNeed : Evidence)
  | current
  | historical (trigger : CaseAct)
  | unknown | disputed
  deriving Repr

structure Facts where
  office : Office
  guardianshipParagraph : Nat
  exactRule : String
  specialStatutoryProvision : Evidence := .unknown
  analogousRequirementsLegallyReviewed : Evidence := .unknown
  stage : Stage := .current
  deriving Repr

def Facts.stageMatches (f : Facts) (source : String) : Guard :=
  let o := f.office
  match f.stage with
  | .selection need => .all [o.identified source,
      fact source "Planung betrifft die konkret einschlägige Art und Reichweite der Pflegschaft" need]
  | .current => o.isCurrent source
  | .historical trigger => .all [o.operativeAt o.case.asOf source,
      trigger.by o.case source "Der bezeichnete Vorgang betrifft die frühere Pflegschaft" o.case.asOf,
      atOrBefore o.effective.event.time trigger.event.time source
        "Vorgang liegt beim oder nach dem Wirksamwerden der zugeordneten Bestellung"]
  | .unknown => gap source "Relevante Phase der Pflegschaft ist rechtlich eingeordnet"
  | .disputed => fact source "Relevante Phase der Pflegschaft ist streitig" .disputed

def Facts.nominationException (f : Facts) : Guard := .all [
  f.stageMatches obstacleExceptionId, f.office.hasBasis .obstacle obstacleExceptionId,
  .check "Ausnahme betrifft genau § 1782 oder § 1783" (f.guardianshipParagraph == 1782 || f.guardianshipParagraph == 1783)]

def Facts.analogous (f : Facts) : Guard := .all [
  f.stageMatches correspondenceId,
  .any [f.office.hasBasis .obstacle correspondenceId, f.office.hasBasis .prenatal correspondenceId,
    f.office.hasBasis .gift correspondenceId],
  .check "Konkret benannte Vormundschaftsregel fällt in den geprüften Katalog der §§ 1773 bis 1808"
    (!f.exactRule.isEmpty && 1773 ≤ f.guardianshipParagraph && f.guardianshipParagraph ≤ 1808),
  .deny f.nominationException,
  absent correspondenceId "Eine gesetzliche Sonderregel verdrängt gerade diesen Teil der entsprechenden Anwendung"
    f.specialStatutoryProvision,
  fact correspondenceId "Diese Regel der Vormundschaft ist im bezeichneten Umfang und für diese Pflegschaft entsprechend geprüft"
    f.analogousRequirementsLegallyReviewed]

def Facts.findings (f : Facts) : List (Branch String) :=
  [branch f.office.id "corresponding-identified-guardianship-rule" [correspondenceId]
      s!"§ {f.guardianshipParagraph} BGB ist im konkret bezeichneten Ausschnitt auf diese Pflegschaft entsprechend anzuwenden."
      f.analogous,
   branch f.office.id "obstacle-custody-excludes-1782-and-1783" [obstacleExceptionId]
      "Die konkret geprüfte Benennungsregel greift bei dieser Pflegschaft wegen Verhinderung nicht ein."
      f.nominationException]

end Correspondence

namespace Examples

open GuardianshipAppointment (GuardianshipNeed)

private def ward : WardCase := ⟨"Fam C-72", "Iris", 98⟩
private def caseAct (t : Tick) : CaseAct := ⟨ward.docket, ward.ward, Event.known t, .yes⟩
private def noEvent : CaseAct := ⟨ward.docket, ward.ward, { occurred := .no }, .no⟩
private def act (person matter : String) (t : Tick) : MatterAct := ⟨person, matter, caseAct t⟩
private def parentLink : CareLink := ⟨"Elterliche Sorge Q7", .parental⟩
private def guardianLink : CareLink := ⟨"Vormundschaft W12", .guardianship⟩

private def obstacle : Obstacle.Facts := {
  case := ward, linkage := parentLink, matter := .individual "Vertretung G2",
  incident := "Verhinderung J5", assessmentAt := 20,
  care := .parents ["Maris", "Jens"] .yes .yes,
  allLegallyQualifiedCaregiversPrevented := .yes, requiredFrom := caseAct 18 }

private def obstacleOffice : Office := {
  case := ward, id := "Bestellung B21", curator := "Samir", matter := obstacle.matter, basis := .obstacle,
  basisReference := obstacle.incident,
  underlyingCare := some parentLink, issued := caseAct 24, effective := caseAct 28,
  appointedForThisPersonAndScope := .yes, continuesAtReview := .yes }

private def delegated : Obstacle.Exercise := ⟨obstacle, obstacleOffice, obstacle.matter, .yes⟩
private def timelyNotice : Obstacle.Notification := ⟨obstacle, act "Maris" obstacle.incident 22, .yes, .yes⟩

private def unbornMatter : CareMatter := .individual "Sicherung künftiges Recht P4"
private def unborn : Prenatal.Facts := {
  case := ward, matter := unbornMatter, assessmentAt := 11,
  alreadyConceivedAtAssessment := .yes, lackedBirthAtAssessment := .yes,
  futureRightNeedsProtection := .yes, parentsWouldBePreventedIfBorn := .yes, birth := caseAct 44,
  appointment := some { obstacleOffice with
    id := "Vorgeburtliche Bestellung U3", matter := unbornMatter, basis := .prenatal,
    underlyingCare := none, issued := caseAct 18, effective := caseAct 20, continuesAtReview := .no } }

private def received : Gift.Acquisition := {
  case := ward, asset := "Vermögensposition V8", donor := "Helene", directiveId := "Verfügung H3", underlyingCare := parentLink,
  acquisition := .succession, dispositionForm := .testament,
  directive := act "Helene" "Vermögensposition V8" 8,
  propertyTransfer := act ward.ward "Vermögensposition V8" 41, minorAtTransfer := .yes,
  propertyActuallyAcquired := .yes, underlyingCareCoversThisAsset := .yes,
  exclusionCoversAllOtherwiseCompetent := .yes, otherParentRetainsManagement := .no,
  dispositionLegallyAssignedToThisAsset := .yes }

private def giftAward (a : Gift.Acquisition) : Gift.Award := ⟨a, { obstacleOffice with
  id := "Zuwendungspflegschaft Z81", curator := "Eva", matter := .individual a.asset, basis := .gift,
  basisReference := a.directiveId, underlyingCare := some a.underlyingCare,
  issued := caseAct 50, effective := caseAct 54 }, .yes⟩

private def donatedInLife : Gift.Acquisition := { received with
  acquisition := .gratuitousLifetime, dispositionForm := .givenAtTransfer,
  directive := act received.donor received.asset 41 }

private def selected : Gift.Nomination := {
  acquisition := received, nominee := "Nino", selectionId := "Auswahl Z81", directiveNamesNominee := .yes,
  minorInThisSelection := .yes,
  consentToBypass := ⟨"Nino", "Auswahl Z81", noEvent⟩, disqualifiedUnderCorresponding1784 := .no,
  appointmentContraryToWelfare := .no, completedAge := some 14,
  objection := act ward.ward "Auswahl Z81" 43, objectionConcernsNominee := "Nino",
  legalImpediment := .no, factualImpediment := .no }

private def replacement : Gift.NomineeReplacement := {
  nomination := selected, incumbent := giftAward received, temporarilyPreventedAndBypassed := .yes,
  originalImpedimentHasCeased := .yes, minorAtReplacementReview := .yes,
  bypassAct := act selected.nominee (giftAward received).office.id 49,
  appointmentStartingThePeriod := caseAct 54, deadline := ⟨some 54, some 83, .yes⟩,
  application := act selected.nominee (giftAward received).office.id 77, dismissalContraryToWelfare := .no,
  wardAgeAtDecision := some 15, rulingOutExactWardObjection := .yes }

private def exemption : Gift.Exemption :=
  ⟨giftAward received, "Befreiung BE17", .section1849First 2, .yes, .yes⟩
private def yearly : Gift.OverviewSchedule := {
  exemption := exemption, longerPeriodLegallyExcluded := .yes }
private def everyFiveYears : Gift.OverviewSchedule := {
  exemption := exemption, longerPeriod := some 5, courtDeterminedPeriod := act exemption.award.office.curator exemption.id 60,
  intervalLegallyDetermined := .yes, longerPeriodLegallyExcluded := .no }

private def withConsent : Gift.ExemptionChange := {
  exemption := exemption, significantRiskToProtectedAssets := .yes, donorAlive := .yes,
  donorPermanentlyUnable := .no, donorPermanentlyUnlocatable := .no,
  consent := act received.donor exemption.id 63, liftOrder := act exemption.award.office.curator exemption.id 76 }
private def withReplacedConsent : Gift.ExemptionChange := { withConsent with
  donorPermanentlyUnable := .yes, consent := ⟨received.donor, exemption.id, noEvent⟩,
  replacement := act exemption.award.office.curator exemption.id 70 }
private def beforeTheExemption : Gift.ExemptionChange := { withReplacedConsent with
  replacement := act exemption.award.office.curator exemption.id 3,
  liftOrder := act exemption.award.office.curator exemption.id 6 }
private def beforeTheAppointment : Gift.ExemptionChange := { withReplacedConsent with
  replacement := act exemption.award.office.curator exemption.id 51,
  liftOrder := act exemption.award.office.curator exemption.id 53 }

private def remuneration : Gift.Compensation := {
  award := giftAward received, claim := "Vergütung R4", protectedPersonImpecunious := .no,
  usableSkillsLegallyAssessed := .yes, scopeAndDifficultyLegallyAssessed := .yes,
  hourlyRateCents := some 5300, estimatedRateLegallyAppropriate := .yes }
private def paid : Gift.Recourse := {
  award := remuneration.award, claim := remuneration.claim, judiciallyConfirmedUnderlyingClaim := .yes,
  treasuryPayment := act remuneration.award.office.curator remuneration.claim 68,
  paidCents := some 37000, legallyPaidInSatisfaction := .yes,
  deathOfProtectedPerson := act ward.ward remuneration.claim 80, heir := "Juna", heirOfThisProtectedPerson := .yes,
  estateValueAtDeathLegallyDetermined := .yes, estateValueBelowCorrespondingBase := .no,
  estateValueBelowCareAllowance := .yes, qualifyingHouseholdCareByRelativeOrPartnerUntilDeath := .yes,
  exceptionalHardship := .no, claimExtinguishedUnderCorrespondingDeadline := .no }
private def expired : Gift.Recourse := { paid with
  claimExtinguishedUnderCorrespondingDeadline := .yes,
  claimElapsed := act paid.heir paid.claim 95 }
private def paidAfterDeath : Gift.Recourse := { paid with
  treasuryPayment := act remuneration.award.office.curator remuneration.claim 86 }

private def revoked : Ending.Revocation := {
  office := obstacleOffice, lostOriginalGround := caseAct 58, lossConcernsOriginalGroundAndExactScope := .yes,
  revoked := act obstacleOffice.curator obstacleOffice.id 61,
  existedImmediatelyBeforeLoss := .yes, existedImmediatelyBeforeRevocation := .yes }
private def close : Ending.AutomaticClose := {
  office := obstacleOffice, careEnded := .parental parentLink (caseAct 72),
  completedMatter := some obstacle.matter, completion := caseAct 62,
  existedImmediatelyBeforeCareEnded := .no, existedImmediatelyBeforeCompletion := .yes }
private def closeWithParentalCare : Ending.AutomaticClose := { close with
  office := { obstacleOffice with matter := .category "Vermögen" },
  completedMatter := none, completion := noEvent, existedImmediatelyBeforeCareEnded := .yes }
private def priorNeed (t : Tick) : GuardianshipNeed := {
  case := { ward with asOf := t }, bornMinor := .yes, parentalCustodyExists := .no, priorToBirthAtReview := .no }
private def entireGuardianshipEnded : GuardianshipReplacementAndClose.Ending.Facts := {
  case := ward, priorNeed := priorNeed 55, afterChange := { priorNeed 80 with bornMinor := .no }, change := caseAct 80,
  endedBy := .majorityOrOtherLegalChange, guardianshipPreviouslyInForce := .yes, causeEstablishedForThisWard := .yes }
private def closedWithUnderlyingGuardian : Ending.AutomaticClose := {
  office := { obstacleOffice with underlyingCare := some guardianLink },
  careEnded := .guardianship guardianLink entireGuardianshipEnded, existedImmediatelyBeforeCareEnded := .yes }

private def general : Correspondence.Facts := ⟨obstacleOffice, 1785, "Bereitschaft zur Übernahme", .no, .yes, .current⟩
private def nominationExcluded : Correspondence.Facts :=
  ⟨obstacleOffice, 1783, "Übergehen einer benannten Person", .no, .yes, .current⟩
private def nominationOtherwise : Correspondence.Facts :=
  { nominationExcluded with office := (giftAward received).office }
private def planned : Correspondence.Facts := { nominationExcluded with
  office := { obstacleOffice with issued := {}, effective := {}, continuesAtReview := .no }, stage := .selection .yes }

private def yes (g : Guard) : Prop := g.established true = true
private def no (g : Guard) : Prop := g.established false = true
private def openBy (g : Guard) : Prop := g.established true = false ∧ g.established false = false
private def disputed (g : Guard) : Prop := Guard.premises g |>.any (·.evidence == .disputed)
private instance (g : Guard) : Decidable (yes g) := inferInstanceAs (Decidable (g.established true = true))
private instance (g : Guard) : Decidable (no g) := inferInstanceAs (Decidable (g.established false = true))
private instance (g : Guard) : Decidable (openBy g) := inferInstanceAs (Decidable (g.established true = false ∧ g.established false = false))
private instance (g : Guard) : Decidable (disputed g) := inferInstanceAs (Decidable ((Guard.premises g |>.any (·.evidence == .disputed)) = true))

theorem the_obstacle_is_specific_and_the_order_and_notification_are_independent :
    yes obstacle.custodianRequired ∧ yes delegated.dutyAndAuthority ∧ yes timelyNotice.performedPromptly ∧
    yes ({ timelyNotice with notification := {} } : Obstacle.Notification).obstacle.noticeOwed ∧
    openBy ({ timelyNotice with familyCourtReceivedThisNotice := .unknown } : Obstacle.Notification).performedPromptly ∧
    no ({ timelyNotice with notification := act "Maris" "Verhinderung Andere" 22 } : Obstacle.Notification).performedPromptly ∧
    no ({ timelyNotice with notification := act "Maris" obstacle.incident 16 } : Obstacle.Notification).performedPromptly ∧
    no ({ delegated with reviewedMatter := .individual "Andere Angelegenheit" } : Obstacle.Exercise).dutyAndAuthority ∧
    no ({ delegated with office := { obstacleOffice with basisReference := "Andere Verhinderung" } } : Obstacle.Exercise).dutyAndAuthority ∧
    openBy ({ obstacle with care := .parents ["Maris"] .yes .unknown } : Obstacle.Facts).custodianRequired ∧
    openBy ({ obstacle with care := .parents ["Maris"] .yes .no } : Obstacle.Facts).custodianRequired ∧
    openBy ({ obstacle with care := .parents [] .yes .no } : Obstacle.Facts).custodianRequired ∧
    disputed ({ obstacle with care := .parents ["Maris"] .yes .disputed } : Obstacle.Facts).custodianRequired ∧
    no ({ obstacle with allLegallyQualifiedCaregiversPrevented := .no } : Obstacle.Facts).custodianRequired := by decide

theorem prenatal_appointment_and_automatic_end_follow_the_assigned_birth :
    yes unborn.canAppoint ∧ yes unborn.wasAppointedPrenatally ∧ yes unborn.endsAtBirth ∧
    openBy ({ unborn with appointment := none } : Prenatal.Facts).wasAppointedPrenatally ∧
    no ({ unborn with parentsWouldBePreventedIfBorn := .no } : Prenatal.Facts).canAppoint ∧
    yes ({ unborn with birth := noEvent } : Prenatal.Facts).wasAppointedPrenatally ∧
    no ({ unborn with birth := noEvent } : Prenatal.Facts).endsAtBirth ∧
    openBy ({ unborn with birth := caseAct 20 } : Prenatal.Facts).wasAppointedPrenatally ∧
    openBy ({ unborn with birth := caseAct 9 } : Prenatal.Facts).canAppoint ∧
    disputed ({ unborn with birth := caseAct 9 } : Prenatal.Facts).canAppoint ∧
    no ({ unborn with birth := { caseAct 44 with ward := "Other" } } : Prenatal.Facts).endsAtBirth := by decide

theorem classified_acquisition_and_exclusion_are_needed_for_an_asset_custodian :
    yes received.received ∧ yes received.requiresCustodian ∧ yes (giftAward received).appointed ∧
    yes (giftAward donatedInLife).appointed ∧
    yes (giftAward { donatedInLife with acquisition := .gratuitousOnDeath }).appointed ∧
    no ({ received with otherParentRetainsManagement := .yes } : Gift.Acquisition).requiresCustodian ∧
    openBy ({ received with otherParentRetainsManagement := .unknown } : Gift.Acquisition).requiresCustodian ∧
    yes ({ received with underlyingCare := guardianLink, otherParentRetainsManagement := .unknown } : Gift.Acquisition).requiresCustodian ∧
    no ({ received with directive := act received.donor "Anderes Vermögen" 8 } : Gift.Acquisition).requiresCustodian ∧
    no ({ donatedInLife with minorAtTransfer := .no } : Gift.Acquisition).received ∧
    no ({ giftAward received with minorAtAppointment := .no } : Gift.Award).appointed ∧
    yes (({ received with propertyActuallyAcquired := .no } : Gift.Acquisition).form nomineeId) := by decide

theorem donor_nomination_and_later_replacement_are_separately_decided :
    yes selected.named ∧ yes selected.bypass ∧ yes replacement.appointmentRequired ∧
    no ({ selected with completedAge := some 13, demand := { selectionId := "Andere Auswahl" } } : Gift.Nomination).bypass ∧
    yes ({ selected with
      completedAge := some 13, consentToBypass := act selected.nominee selected.selectionId 44 } : Gift.Nomination).bypass ∧
    no ({ selected with
      objectionConcernsNominee := "Andere Person", demand := { selectionId := "Andere Auswahl" } } : Gift.Nomination).bypass ∧
    openBy ({ selected with completedAge := none } : Gift.Nomination).bypass ∧
    no ({ replacement with application := act selected.nominee (giftAward received).office.id 83 } : Gift.NomineeReplacement).appointmentRequired ∧
    no ({ replacement with rulingOutExactWardObjection := .no } : Gift.NomineeReplacement).appointmentRequired ∧
    no ({ replacement with incumbent := giftAward { received with directiveId := "Zweite Verfügung zur gleichen Zeit" } } :
      Gift.NomineeReplacement).appointmentRequired ∧
    yes ({ replacement with wardAgeAtDecision := some 13, rulingOutExactWardObjection := .no } : Gift.NomineeReplacement).appointmentRequired ∧
    openBy ({ replacement with temporarilyPreventedAndBypassed := .unknown } : Gift.NomineeReplacement).appointmentRequired := by decide

theorem exemptions_respect_the_enumeration_and_retain_the_correct_reporting_period :
    yes yearly.exemption.granted ∧ yes yearly.annual ∧ yes everyFiveYears.extended ∧ no everyFiveYears.annual ∧
    no ({ everyFiveYears with longerPeriod := some 6 } : Gift.OverviewSchedule).extended ∧
    openBy ({ yearly with longerPeriodLegallyExcluded := .unknown } : Gift.OverviewSchedule).annual ∧
    no ({ exemption with restriction := .section1849First 3 } : Gift.Exemption).directed ∧
    yes ({ exemption with restriction := .section1849SecondSentence } : Gift.Exemption).directed ∧
    yes ({ exemption with award := giftAward { received with propertyActuallyAcquired := .no } } : Gift.Exemption).directed ∧
    no ({ exemption with award := giftAward { received with propertyActuallyAcquired := .no } } : Gift.Exemption).granted := by decide

theorem substantial_risk_and_the_living_donors_consent_route_are_distinct :
    yes withConsent.riskRequiresLift ∧ yes withConsent.relevantDonorConsent ∧ yes withConsent.courtLiftEffective ∧
    yes withReplacedConsent.replacementRequired ∧ yes withReplacedConsent.replaced ∧ yes withReplacedConsent.courtLiftEffective ∧
    no ({ withReplacedConsent with significantRiskToProtectedAssets := .no } : Gift.ExemptionChange).replacementRequired ∧
    no ({ withConsent with consent := act "Other" exemption.id 63 } : Gift.ExemptionChange).courtLiftEffective ∧
    openBy ({ withConsent with donorAlive := .unknown } : Gift.ExemptionChange).courtLiftEffective ∧
    yes ({ withConsent with donorAlive := .no, consent := {} } : Gift.ExemptionChange).courtLiftEffective ∧
    yes beforeTheExemption.replacementRequired ∧ no beforeTheExemption.replaced ∧ no beforeTheExemption.courtLiftEffective ∧
    no beforeTheAppointment.replaced ∧ no beforeTheAppointment.courtLiftEffective ∧
    no ({ beforeTheAppointment with donorAlive := .no } : Gift.ExemptionChange).courtLiftEffective ∧
    no ({ withReplacedConsent with replacement := act exemption.award.office.curator exemption.id 79 } : Gift.ExemptionChange).courtLiftEffective := by decide

theorem hourly_rate_public_payment_estate_cap_and_heir_defences_remain_separate :
    yes remuneration.rateDetermined ∧ openBy ({ remuneration with hourlyRateCents := none } : Gift.Compensation).rateDetermined ∧
    no ({ remuneration with protectedPersonImpecunious := .yes } : Gift.Compensation).rateBasis ∧
    yes paid.treasurySubrogation ∧ yes paid.heirLiabilityCapMeasured ∧ yes paid.heirClaimRestricted ∧ no paid.heirClaimExtinguished ∧
    no ({ paid with qualifyingHouseholdCareByRelativeOrPartnerUntilDeath := .no } : Gift.Recourse).heirClaimRestricted ∧
    yes ({ paid with qualifyingHouseholdCareByRelativeOrPartnerUntilDeath := .no, exceptionalHardship := .yes } : Gift.Recourse).heirClaimRestricted ∧
    no ({ paid with treasuryPayment := act exemption.award.office.curator paid.claim 52 } : Gift.Recourse).treasurySubrogation ∧
    yes ({ paid with deathOfProtectedPerson := act ward.ward paid.claim 66 } : Gift.Recourse).heirLiabilityLimited ∧
    yes expired.heirClaimExtinguished ∧
    no ({ expired with claimElapsed := act paid.heir paid.claim 75 } : Gift.Recourse).heirClaimExtinguished ∧
    openBy ({ paid with claimExtinguishedUnderCorrespondingDeadline := .unknown } : Gift.Recourse).heirClaimExtinguished := by decide

theorem later_payment_does_not_move_the_estates_valuation_date :
    ((paidAfterDeath.findings.find? (·.id == "curatorship-heir-liability-limited-to-estate-value")).bind (·.eventAt)) = some 86 ∧
    ((paidAfterDeath.findings.find? (·.id == "curatorship-estate-value-at-death-determined-for-cap")).bind (·.eventAt)) = some 80 := by decide

theorem revocation_and_automatic_closure_keep_the_required_legal_event :
    yes revoked.required ∧ yes revoked.effective ∧ openBy ({ revoked with revoked := {} } : Ending.Revocation).effective ∧
    no ({ revoked with revoked := act obstacleOffice.curator obstacleOffice.id 56 } : Ending.Revocation).effective ∧
    no close.underlyingEnded ∧ yes close.singleMatterCompleted ∧
    yes closeWithParentalCare.underlyingEnded ∧ yes closedWithUnderlyingGuardian.underlyingEnded ∧
    disputed ({ close with existedImmediatelyBeforeCareEnded := .yes } : Ending.AutomaticClose).underlyingEnded ∧
    no ({ closeWithParentalCare with careEnded := .parental ⟨"Anderes Sorgerecht", .parental⟩ (caseAct 72) } : Ending.AutomaticClose).underlyingEnded ∧
    no ({ close with office := { obstacleOffice with matter := .category "Vermögen" } } : Ending.AutomaticClose).singleMatterCompleted ∧
    openBy ({ close with completion := caseAct 28 } : Ending.AutomaticClose).singleMatterCompleted := by decide

theorem the_general_correspondence_rule_yields_to_the_precise_statutory_exception :
    yes general.analogous ∧ yes nominationExcluded.nominationException ∧ no nominationExcluded.analogous ∧
    yes ({ nominationExcluded with guardianshipParagraph := 1782 } : Correspondence.Facts).nominationException ∧
    no nominationOtherwise.nominationException ∧ yes nominationOtherwise.analogous ∧
    yes planned.nominationException ∧ no planned.analogous ∧
    yes ({ planned with guardianshipParagraph := 1785 } : Correspondence.Facts).analogous ∧
    no ({ general with specialStatutoryProvision := .yes } : Correspondence.Facts).analogous ∧
    openBy ({ general with specialStatutoryProvision := .unknown } : Correspondence.Facts).analogous := by decide

private def caseRow (id description : String) (findings : List (Branch String))
    (issues : List String := []) : PackageCase :=
  ⟨"PFLEGSCHAFT-" ++ id, description, findings, some ward.asOf, [], issues⟩

def cases : List PackageCase := [
  caseRow "OBSTACLE-AND-EXACT-APPOINTMENT" "Beide Zuständigen sind seit t18 für G2 verhindert. Wirksame Bestellung ab t28."
    delegated.findings,
  caseRow "ANOTHER-TASK-OUTSIDE-MANDATE" "Das Einzelmandat für G2 wird für eine anders bezeichnete Angelegenheit geltend gemacht."
    ({ delegated with reviewedMatter := .individual "Andere Angelegenheit" } : Obstacle.Exercise).findings,
  caseRow "SAME-TASK-OTHER-OBSTACLE" "Die Bestellung betrifft dieselbe Angelegenheit, aber ein anderes Hindernis innerhalb derselben Akte."
    ({ delegated with office := { obstacleOffice with basisReference := "Andere Verhinderung" } } : Obstacle.Exercise).findings,
  caseRow "ROSTER-OPEN" "Ob weitere vertretungsberechtigte Eltern einzubeziehen sind, ist offen."
    ({ delegated with obstacle := { obstacle with care := .parents ["Maris"] .yes .unknown } } : Obstacle.Exercise).findings,
  caseRow "ROSTER-VERIFIED-INCOMPLETE" "Die Akte nennt einen Elternteil. Der Beleg bestätigt, dass weitere Sorgeberechtigte noch nicht vollständig erfasst wurden."
    ({ delegated with obstacle := { obstacle with care := .parents ["Maris"] .yes .no } } : Obstacle.Exercise).findings,
  caseRow "NOTIFIED-PROMPTLY" "Zugeordnete Anzeige eines zuständigen Elternteils nach Eintritt des Hindernisses. Zugang und Unverzüglichkeit sind belegt."
    timelyNotice.findings,
  caseRow "WRONG-INCIDENT-NOTICE" "Der zugegangene Hinweis betrifft eine andere Verhinderung."
    ({ timelyNotice with notification := act "Maris" "Verhinderung Andere" 22 } : Obstacle.Notification).findings,
  caseRow "NOTICE-RECEIPT-OPEN" "Eine Anzeige ist belegt. Ihr Zugang beim zuständigen Familiengericht bleibt offen."
    ({ timelyNotice with familyCourtReceivedThisNotice := .unknown } : Obstacle.Notification).findings,
  caseRow "PRENATAL-ORDER-AND-BIRTH" "Eignung bei t11, vorgeburtliches Wirksamwerden t20 und Geburt t44."
    unborn.findings,
  caseRow "PRENATAL-PARENTAL-IMPAIRMENT-REFUTED" "Die Eltern wären bei der Geburt in den fraglichen Rechten nicht an der Sorge gehindert."
    ({ unborn with parentsWouldBePreventedIfBorn := .no } : Prenatal.Facts).findings,
  caseRow "PRENATAL-ORDER-ABSENT-FROM-RECORD" "Der vorgeburtliche Bedarf ist festgestellt. Ob vor der Geburt ein wirksamer Beschluss erging, bleibt offen."
    ({ unborn with appointment := none } : Prenatal.Facts).findings,
  caseRow "PRENATAL-SAME-MARK" "Geburt und Wirksamwerden sind an derselben Zeitmarke verzeichnet."
    ({ unborn with birth := caseAct 20 } : Prenatal.Facts).findings,
  caseRow "PRENATAL-CHRONOLOGY-DISPUTED" "Eine als vorgeburtlich eingeordnete Prüfung bei t11 steht einer festgestellten Geburt t9 gegenüber."
    ({ unborn with birth := caseAct 9 } : Prenatal.Facts).findings ["Die beiden Angaben zum Geburtsstand bei t11 widersprechen einander."] ,
  caseRow "TESTAMENTARY-ACQUISITION" "Der Minderjährige erwirbt aus dem Erbfall bei t41. Ausschluss des sonst zuständigen Elternkreises und gerichtliche Bestellung sind belegt."
    (giftAward received).findings,
  caseRow "GIFTS-ON-DEATH-AND-IN-LIFETIME" "Die alternativen unentgeltlichen Erwerbsarten werden für die vorgesehenen Zuwendungen jeweils geprüft."
    ((giftAward donatedInLife).findings ++ (giftAward { donatedInLife with
      asset := "Zuwendung T84", acquisition := .gratuitousOnDeath,
      directive := act donatedInLife.donor "Zuwendung T84" 41, propertyTransfer := act ward.ward "Zuwendung T84" 41 }).findings),
  caseRow "ONE-PARENT-RETAINS-MANAGEMENT" "Ein Elternteil behält nach der gerichtlichen Einordnung für genau V8 die Verwaltung nach § 1638 Absatz 3."
    (giftAward { received with otherParentRetainsManagement := .yes }).findings,
  caseRow "OTHER-PARENT-MANAGEMENT-OPEN" "Ausschluss der bisherigen Verwaltung ist geltend gemacht. Die Stellung eines anderen Elternteils bleibt offen."
    (giftAward { received with otherParentRetainsManagement := .unknown }).findings,
  caseRow "GUARDIANSHIP-BASE" "Die frühere Zuständigkeit für V8 beruhte auf Vormundschaft. Der Ausschluss erfasst den zuständigen Vormund."
    (giftAward { received with underlyingCare := guardianLink, otherParentRetainsManagement := .unknown }).findings,
  caseRow "NAMED-NOMINEE-WARD-OBJECTS" "Die Benennung ist belegt. Der vierzehnjährige Pflegling widerspricht gerade dieser Bestellung."
    selected.findings,
  caseRow "NAMED-NOMINEE-AGE-OPEN" "Die Benennung und der Widerspruch sind belegt. Das rechtlich vollendete Lebensalter bleibt offen."
    ({ selected with completedAge := none } : Gift.Nomination).findings,
  caseRow "OBJECTION-AGAINST-ANOTHER-NOMINEE" "Der Widerspruch im selben Auswahlverfahren betrifft eine andere Person."
    ({ selected with
      objectionConcernsNominee := "Andere Person", demand := { selectionId := "Andere Auswahl" } } : Gift.Nomination).findings,
  caseRow "REINSTATEMENT-AFTER-TEMPORARY-OBSTACLE" "Der früher nur vorübergehend verhinderte Benannte stellt nach der Bestellung des bisherigen Pflegers den rechtzeitigen Antrag."
    replacement.findings,
  caseRow "REINSTATEMENT-OUTSIDE-LEGAL-WINDOW" "Der Antrag liegt an der als erster Ausschlusszeitpunkt belegten Grenze t83."
    ({ replacement with application := act selected.nominee (giftAward received).office.id 83 } : Gift.NomineeReplacement).findings,
  caseRow "EXEMPTION-WITH-ANNUAL-OVERVIEW" "Die bezeichnete Befreiung fällt unter § 1849 Absatz 1 Satz 1 Nummer 2. Die Akte schließt eine Verlängerung aus."
    yearly.findings,
  caseRow "EXEMPTION-OUTSIDE-ENUMERATION" "Es wird eine Befreiung zu § 1849 Absatz 1 Satz 1 Nummer 3 beansprucht."
    ({ yearly with exemption := { exemption with restriction := .section1849First 3 } } : Gift.OverviewSchedule).findings,
  caseRow "EXTENDED-OVERVIEW" "Gerichtlich bestimmter fünfjähriger Übersichtsabstand für die zugeordnete Befreiung."
    everyFiveYears.findings,
  caseRow "EXTENDED-OVERVIEW-TOO-LONG" "Sechs Jahre überschreiten den gesetzlichen Umfang der gerichtlichen Anordnung."
    ({ everyFiveYears with longerPeriod := some 6 } : Gift.OverviewSchedule).findings,
  caseRow "OVERVIEW-INTERVAL-OPEN" "Die wirksame Befreiung ist belegt. Ob das Gericht einen längeren Abstand bestimmt hat, bleibt offen."
    ({ yearly with longerPeriodLegallyExcluded := .unknown } : Gift.OverviewSchedule).findings,
  caseRow "RISK-AND-CONSENT" "Erhebliche Gefahr und wirksame Zustimmung des lebenden Zuwendenden t63 vor Aufhebung t76."
    withConsent.findings,
  caseRow "RISK-AND-COURT-SUBSTITUTION" "Die Voraussetzungen der dauerhaften Verhinderung sind festgestellt. Gerichtlicher Zustimmungsersatz t70, Aufhebung t76."
    withReplacedConsent.findings,
  caseRow "ORDERS-PREDATE-DONOR-DIRECTIVE" "Der spätere Bedarf an Zustimmungsersatz steht fest. Als Ersatz und Aufhebung werden Beschlüsse t3 und t6 vor der maßgeblichen Zuwendungsanordnung t8 beansprucht."
    beforeTheExemption.findings,
  caseRow "ORDERS-PREDATE-EXEMPT-GIFT-OFFICE" "Die Anordnung des Zuwendenden liegt vor. Die angeführten Gerichtsakte t51 und t53 liegen nach Erlass der Bestellung t50, aber vor deren Wirksamwerden t54."
    beforeTheAppointment.findings,
  caseRow "SUBSTITUTION-REQUIRES-RISK" "Der Zuwendende kann dauerhaft keine Erklärung abgeben. Erhebliche Vermögensgefährdung ist ausgeschlossen."
    ({ withReplacedConsent with significantRiskToProtectedAssets := .no } : Gift.ExemptionChange).findings,
  caseRow "DONOR-STATUS-OPEN" "Das Fortleben des Zuwendenden bei der Abweichung ist offen."
    ({ withConsent with donorAlive := .unknown } : Gift.ExemptionChange).findings,
  caseRow "COURT-REMOVES-AFTER-DONORS-DEATH" "Erhebliche Gefahr besteht. Der Tod des Zuwendenden vor Aufhebung ist rechtlich festgestellt."
    ({ withConsent with donorAlive := .no, consent := {} } : Gift.ExemptionChange).findings,
  caseRow "HOURLY-RATE-DETERMINED" "Festgestellte Berechnungsfaktoren und rechtlich eingeordneter Stundensatz im synthetischen Einzelfall."
    remuneration.findings,
  caseRow "HOURLY-RATE-OPEN" "Die Kriterien des Satzes sind geprüft. Der rechtlich bestimmte Betrag bleibt offen."
    ({ remuneration with hourlyRateCents := none } : Gift.Compensation).findings,
  caseRow "HEIR-LIABILITY-AFTER-TREASURY-PAYMENT" "Festgestellte Befriedigung der konkreten Forderung t68. Tod t80 und geprüfter Nachlasswert sowie Qualifikation der Haushaltsgemeinschaft."
    paid.findings,
  caseRow "TREASURY-PAYS-AFTER-DEATH" "Der bereits beim Tod t80 zu bewertende Nachlass begrenzt die Haftung des Erben gegenüber der Staatskasse, die die Forderung erst t86 begleicht."
    paidAfterDeath.findings,
  caseRow "HEIR-LEGAL-LIMIT-OPEN" "Anspruchsübergang und Nachlassdeckel sind aus demselben Aktenstand herleitbar. Erlöschen nach SGB XII bleibt offen."
    ({ paid with claimExtinguishedUnderCorrespondingDeadline := .unknown } : Gift.Recourse).findings,
  caseRow "HEIR-CLAIM-EXTINGUISHED" "Der rechtlich bestimmte Ablauf der entsprechend geltenden Frist nach dem Todesfall steht fest."
    expired.findings,
  caseRow "PAYMENT-PREDATES-APPOINTMENT" "Die vorgebrachte Zahlung t52 liegt vor dem Wirksamwerden der Bestellung t54."
    ({ paid with treasuryPayment := act exemption.award.office.curator paid.claim 52 } : Gift.Recourse).findings,
  caseRow "ORIGINAL-GROUND-LOST" "Bestellung t28, Wegfall des ursprünglichen Grundes t58 und wirksame Aufhebung t61."
    revoked.findings,
  caseRow "REVOCATION-ORDER-OPEN" "Wegfall des Grundes ist belegt. Ob die Pflegschaft wirksam aufgehoben wurde, bleibt offen."
    ({ revoked with revoked := {} } : Ending.Revocation).findings,
  caseRow "EARLIER-COMPLETION-ENDS-SINGLE-ASSIGNMENT" "Die Einzelangelegenheit ist t62 erledigt. Beim späteren Ende der elterlichen Sorge t72 ist die Pflegschaft bereits beendet."
    close.findings,
  caseRow "END-WITH-UNDERLYING-PARENTAL-CARE" "Die fortbestehende Pflegschaft ist einer Angelegenheitenart gewidmet. Ihre rechtliche Grundlage endet t72."
    closeWithParentalCare.findings,
  caseRow "EARLIER-COMPLETION-AND-DISPUTED-CONTINUATION" "Feststehende Erledigung t62 und behaupteter Fortbestand bis zum Ende der elterlichen Sorge t72."
    ({ close with existedImmediatelyBeforeCareEnded := .yes } : Ending.AutomaticClose).findings
    ["Die dokumentierten Angaben über Fortbestand und frühere Erledigung sind unvereinbar."],
  caseRow "END-OF-THE-UNDERLYING-GUARDIANSHIP" "Die nach § 1773 erforderliche Vormundschaft endete im bezeichneten Fall zur geprüften Volljährigkeit t80."
    closedWithUnderlyingGuardian.findings,
  caseRow "OTHER-CARE-AND-ONGOING-CATEGORY" "Eine andere elterliche Sorge endet. Der eigene Auftrag umfasst eine Angelegenheitenart."
    ({ closeWithParentalCare with careEnded := .parental ⟨"Anderes Sorgerecht", .parental⟩ (caseAct 72) } : Ending.AutomaticClose).findings,
  caseRow "CORRESPONDING-RULE" "Die entsprechende Anwendung der konkret bezeichneten Vormundschaftsregel auf die Pflegschaft ist rechtlich belegt."
    general.findings,
  caseRow "OBSTACLE-EXCLUDES-1783" "Bei Pflegschaft wegen Verhinderung ist § 1783 trotz geltend gemachter entsprechender Voraussetzungen gesperrt."
    nominationExcluded.findings,
  caseRow "PRE-APPOINTMENT-EXCEPTION" "Für die konkret anstehende Verhinderungspflegschaft ist die Prüfung einer Benennung nach § 1783 bereits im Auswahlstadium ausgeschlossen."
    planned.findings,
  caseRow "SPECIAL-STATUTORY-BASIS-OPEN" "Es bleibt offen, ob eine gesetzliche Sonderregel die entsprechende Anwendung im betreffenden Umfang verdrängt."
    ({ general with specialStatutoryProvision := .unknown } : Correspondence.Facts).findings]

end Examples

def package : Package := ⟨"minor-curatorship", "Pflegschaft für Minderjährige nach §§ 1809–1813 BGB", Examples.cases⟩

end GermanLegalLean.BGB.MinorCuratorship
