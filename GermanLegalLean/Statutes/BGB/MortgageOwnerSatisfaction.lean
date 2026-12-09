import GermanLegalLean.Statutes.BGB.MortgageDefensesAndRegister
import GermanLegalLean.Statutes.BGB.MortgageOnMultipleParcels

namespace GermanLegalLean.BGB.MortgageOwnerSatisfaction

open AvoidanceGrounds (Moment Observation)
open FindCompletion (Deadline)
open MortgageEstablishmentAndScope (Money MortgageRef)
open MortgageDefensesAndRegister (MortgageRegime)
open MortgageOnMultipleParcels (WholeMortgage)

abbrev noticeSource := "bgb.1141.1.1.notice-between-creditor-and-owner"
abbrev registerOwnerSource := "bgb.1141.1.2.registered-owner-in-creditors-favour"
abbrev representativeSource := "bgb.1141.2.1.court-appointed-owner-representative"
abbrev paymentPowerSource := "bgb.1142.1.1.owner-may-satisfy-creditor"
abbrev depositSource := "bgb.1142.2.1.satisfaction-by-deposit"
abbrev setoffSource := "bgb.1142.2.1.satisfaction-by-setoff"
abbrev subrogationSource := "bgb.1143.1.1.claim-passes-to-paying-third-owner"
abbrev creditorPrioritySource := "bgb.1143.1.2.creditor-priority-and-internal-defenses"
abbrev jointReferenceSource := "bgb.1143.2.1.joint-mortgage-refers-to-1173"
abbrev returnLetterSource := "bgb.1144.1.delivery-of-letter-against-satisfaction"
abbrev returnRecordsSource := "bgb.1144.1.delivery-of-register-documents"
abbrev noReturnOnPartSource := "bgb.1145.1.1.no-letter-delivery-on-partial-satisfaction"
abbrev endorsementSource := "bgb.1145.1.2.note-partial-payment-on-letter"
abbrev registerPresentationSource := "bgb.1145.1.2.presentation-for-correction-or-deletion"
abbrev partialCertificateSource := "bgb.1145.1.2.presentation-for-partial-letter"
abbrev quarterSource := "bgb.1145.2.1.quarter-limit-for-interest-and-ancillary-payments"
abbrev pursuitCostsSource := "bgb.1145.2.2.no-endorsement-rule-for-1118-costs"
abbrev delayInterestSource := "bgb.1146.1.owner-delay-interest-out-of-parcel"
abbrev suretyPrioritySource := "bgb.774.1.2.no-transfer-prejudice-to-creditor"
abbrev suretyInternalSource := "bgb.774.1.3.debtors-internal-objections-unaffected"
abbrev jointEffectsSource := "bgb.1173.1.1.satisfying-owner-gets-own-and-releases-other-security"
abbrev jointRecourseSource := "bgb.1173.2.1.recourse-preserves-and-transfers-other-security"

private def premise (label : String) (value : Evidence) (refs : List String) : Guard := .fact label value refs
private def openFact (label : String) (refs : List String) : Guard := premise label .unknown refs
private def asTick (event : Observation) : Option Tick := event.when?.bind Moment.tick?
private def branch (id : String) (refs : List String) (subject outcome : String) (guard : Guard)
    (event : Observation := .unknown) : Branch String := ⟨id, refs, subject, outcome, guard, asTick event⟩

private def ordered (earlier later : Observation) (strict : Bool) (refs : List String) : Guard :=
  let label := if strict then "Vorgang geht dem Bezugsvorgang voraus" else "Vorgang liegt spätestens beim Bezugsvorgang vor"
  match earlier, later with
  | .occurred a, .occurred b =>
    if strict && a.noLaterThan b && b.noLaterThan a then openFact (label ++ ". Reihenfolge bei gleicher Zeitmarke ist offen") refs
    else .check label (a.noLaterThan b)
  | .disputed, _ | _, .disputed => premise label .disputed refs
  | .absent, _ | _, .absent => premise label .no refs
  | _, _ => openFact label refs

structure OwnerCase where
  mortgage : MortgageRef
  personalDebtor : String
  regime : MortgageRegime := .unknown
  actualPartiesAndSecurityAtRelevantEvent : Evidence := .unknown
  deriving Repr

def OwnerCase.guard (s : OwnerCase) : Guard := .all [s.mortgage.guard,
  premise "Dingliches Sicherungsverhältnis und Zuordnung der Rollen für den geprüften zeitlichen Ausschnitt sind festgestellt"
    s.actualPartiesAndSecurityAtRelevantEvent [noticeSource, paymentPowerSource]]

private def OwnerCase.noticeRegime (s : OwnerCase) : Guard :=
  premise "Die Kündigungsvorschrift des § 1141 ist auf das bezeichnete Grundpfandrecht anwendbar"
    (match s.regime with | .ordinary => .yes | .securityMortgage => .no | .unknown => .unknown | .disputed => .disputed)
    [noticeSource, representativeSource]

inductive ServiceObstacle where
  | noDomesticDomicile (proved : Evidence)
  | unknownResidence (proved : Evidence)
  | identityUnknownWithoutNegligence (proved : Evidence)
  | none | unknown | disputed
  deriving Repr

structure RepresentativeRequest where
  id : String
  mortgage : String
  land : String
  court : String
  requester : String
  forOwner : String
  filed : Observation := .unknown
  obstacle : ServiceObstacle := .unknown
  courtInDistrictOfLand : Evidence := .unknown
  procedurallyEffectiveRequest : Evidence := .unknown
  deriving Repr

def RepresentativeRequest.qualifies (s : OwnerCase) (r : RepresentativeRequest) : Guard :=
  let m := s.mortgage
  let refs := [representativeSource]
  let ground := match r.obstacle with
    | .noDomesticDomicile given => premise "Der Eigentümer hat keinen Wohnsitz im Inland" given refs
    | .unknownResidence given => premise "Der Aufenthalt des konkreten Erklärungsempfängers ist unbekannt (§ 132 Absatz 2)" given refs
    | .identityUnknownWithoutNegligence given => premise "Nicht fahrlässige Unkenntnis der Person des Erklärungsempfängers (§ 132 Absatz 2)" given refs
    | .none => .bottom
    | .unknown => openFact "Fehlender Inlandswohnsitz oder maßgeblicher Zustellungsgrund aus § 132 Absatz 2" refs
    | .disputed => premise "Bestellungsgrund ist streitig" .disputed refs
  .all [s.guard, s.noticeRegime,
    .check "Antrag stammt von diesem Gläubiger und betrifft den bezeichneten Eigentümer und genau dieses Grundstück"
      (!r.id.isEmpty && r.mortgage == m.id && r.land == m.land.id && r.requester == m.creditor && r.forOwner == m.owner && !r.court.isEmpty),
    r.filed.seen m.asOf "Antrag des Hypothekengläubigers auf Bestellung ist tatsächlich gestellt" refs,
    premise "Gericht ist das Amtsgericht, in dessen Bezirk das Grundstück liegt" r.courtInDistrictOfLand refs,
    premise "Gläubigerantrag ist in diesem Verfahren rechtlich wirksam auf die Bestellung gerichtet" r.procedurallyEffectiveRequest refs,
    ground]

structure RepresentativeAppointment where
  request : RepresentativeRequest
  representative : String
  court : String
  owner : String
  appointment : Observation := .unknown
  matchesThisRequest : Evidence := .unknown
  authorizedAtReceipt : Evidence := .unknown
  deriving Repr

private def RepresentativeAppointment.permitsReceipt (a : RepresentativeAppointment) (s : OwnerCase)
    (recipient : String) (noticeTime : Observation) : Guard :=
  let refs := [representativeSource]
  .all [a.request.qualifies s,
    .check "Empfänger ist der im einschlägigen Amtsgerichtsvorgang bestellte Vertreter des konkreten Eigentümers"
      (!recipient.isEmpty && recipient == a.representative && a.court == a.request.court && a.owner == s.mortgage.owner),
    ordered a.request.filed a.appointment false refs,
    a.appointment.seen s.mortgage.asOf "Vertreter ist durch das zuständige Amtsgericht tatsächlich bestellt" refs,
    ordered a.appointment noticeTime false refs,
    premise "Bestellung gehört zu genau diesem Antrag und erfasst die Kündigungsentgegennahme" a.matchesThisRequest refs,
    premise "Vertretungsbefugnis besteht im für den Zugang maßgeblichen Zeitpunkt" a.authorizedAtReceipt refs]

inductive NoticeParties where
  | creditorToActualOwner (ownershipAtReceipt : Evidence)
  | creditorToRegisteredOwner (registeredName : String) (appearsAsOwnerAtReceipt : Evidence)
  | creditorToCourtRepresentative (a : RepresentativeAppointment)
  | ownerToCreditor (actualOwnershipAtDeclaration : Evidence)
  | registeredOwnerToCreditor (registeredName : String) (appearsAsOwnerAtRelevantMoment : Evidence)
      (legallyInCreditorsFavour : Evidence)
  | outside | unknown | disputed
  deriving Repr

structure MortgageNotice where
  id : String
  mortgage : String
  claim : String
  land : String
  sender : String
  recipient : String
  received : Observation := .unknown
  roles : NoticeParties := .unknown
  maturityDependsOnNotice : Evidence := .unknown
  legalReceiptEstablished : Evidence := .unknown
  identificationAndOtherValidity : Evidence := .unknown
  noBarUnder1160 : Evidence := .unknown
  deriving Repr

private def MortgageNotice.directOwner (n : MortgageNotice) (s : OwnerCase) : Guard :=
  match n.roles with
  | .creditorToActualOwner belongs => .all [.check "Der Gläubiger erklärt die Kündigung gegenüber dem Eigentümer"
        (n.sender == s.mortgage.creditor && n.recipient == s.mortgage.owner),
      premise "Die Person ist beim Zugang tatsächlich Eigentümer des belasteten Grundstücks" belongs [noticeSource]]
  | .unknown => openFact "Kündigung ging vom Gläubiger an den tatsächlichen Eigentümer" [noticeSource]
  | .disputed => premise "Tatsächliche Eigentümerstellung des Kündigungsempfängers ist streitig" .disputed [noticeSource]
  | _ => .bottom

private def MortgageNotice.registeredOwner (n : MortgageNotice) (s : OwnerCase) : Guard :=
  match n.roles with
  | .creditorToRegisteredOwner name qualified => .all [
      .check "Kündigender Gläubiger nimmt gerade den konkret eingetragenen Empfänger in Anspruch"
        (n.sender == s.mortgage.creditor && n.recipient == name && !name.isEmpty),
      premise "Genau diese Person ist beim rechtlich maßgeblichen Zugang als Eigentümer dieses Grundstücks eingetragen"
        qualified [registerOwnerSource]]
  | .unknown => openFact "Eingetragener Eigentümer ist der Empfänger einer Kündigung des Gläubigers" [registerOwnerSource]
  | .disputed => premise "Auf die Kündigung bezogener Eintrag ist streitig" .disputed [registerOwnerSource]
  | _ => .bottom

private def MortgageNotice.creditorReliesOnNotice (n : MortgageNotice) (s : OwnerCase) : Guard :=
  match n.roles with
  | .registeredOwnerToCreditor name registered benefit => .all [
      .check "Die eingetragene Person erklärt die Kündigung gegenüber dem zuständigen Gläubiger"
        (n.sender == name && n.recipient == s.mortgage.creditor && !name.isEmpty),
      premise "Die erklärende Person ist im rechtlich maßgeblichen Zeitpunkt als Eigentümer dieses Grundstücks eingetragen"
        registered [registerOwnerSource],
      premise "Die Behandlung der Kündigung als Eigentümerkündigung wirkt in der konkreten Prüfung rechtlich zugunsten des Gläubigers"
        benefit [registerOwnerSource]]
  | .unknown => openFact "Kündigung der eingetragenen Person kann im konkreten Zusammenhang zugunsten des Gläubigers wirken" [registerOwnerSource]
  | .disputed => premise "Heranziehen des Eigentümereintrags zugunsten des Gläubigers ist streitig" .disputed [registerOwnerSource]
  | _ => .bottom

private def MortgageNotice.byOwner (n : MortgageNotice) (s : OwnerCase) : Guard :=
  match n.roles with
  | .ownerToCreditor belongs => .all [.check "Tatsächlicher Eigentümer erklärt dem zuständigen Gläubiger die Kündigung"
        (n.sender == s.mortgage.owner && n.recipient == s.mortgage.creditor),
      premise "Erklärende Person ist beim maßgeblichen Vorgang materiell Eigentümer" belongs [noticeSource]]
  | .unknown => openFact "Tatsächlicher Eigentümer kündigt gegenüber dem Gläubiger" [noticeSource]
  | .disputed => premise "Eigentümerstellung und Kündigungsadressat sind streitig" .disputed [noticeSource]
  | _ => .bottom

private def MortgageNotice.viaRepresentative (n : MortgageNotice) (s : OwnerCase) : Guard :=
  match n.roles with
  | .creditorToCourtRepresentative appointment => .all [
      .check "Der Hypothekengläubiger erklärt die Kündigung gegenüber dem Vertreter" (n.sender == s.mortgage.creditor),
      appointment.permitsReceipt s n.recipient n.received]
  | .unknown => openFact "Bestellter Vertreter ist der Empfänger der Gläubigerkündigung" [representativeSource]
  | .disputed => premise "Vertretungsbefugnis ist streitig" .disputed [representativeSource]
  | _ => .bottom

private def MortgageNotice.formulation (n : MortgageNotice) (s : OwnerCase) : Guard :=
  let m := s.mortgage
  let refs := [noticeSource]
  .all [s.guard, s.noticeRegime,
    .check "Kündigung bezeichnet die Hypothek, die gesicherte Forderung und das konkrete Grundstück"
      (!n.id.isEmpty && n.mortgage == m.id && n.claim == m.securedClaim && n.land == m.land.id && !n.sender.isEmpty && !n.recipient.isEmpty),
    n.received.seen m.asOf "Diese Kündigung ist dem zugeordneten Empfänger tatsächlich zugegangen" refs,
    premise "Fälligkeit für diesen rechtlich beurteilten Vorgang hängt von einer Kündigung ab" n.maturityDependsOnNotice refs,
    premise "Zugang und Zugangswirkung sind im konkreten Fall rechtlich bestätigt" n.legalReceiptEstablished refs,
    premise "Die Erklärung erfüllt im Übrigen die rechtlichen Voraussetzungen der Kündigung dieses Sicherungsverhältnisses"
      n.identificationAndOtherValidity refs,
    if n.sender == m.creditor then
      premise "Kein einschlägiger Unwirksamkeitsgrund wegen mangelnder Urkundenvorlage und rechtzeitiger Zurückweisung nach § 1160"
        n.noBarUnder1160 refs
    else .top]

def MortgageNotice.effective (n : MortgageNotice) (s : OwnerCase) : Guard :=
  .all [n.formulation s, .any [n.directOwner s, n.registeredOwner s, n.byOwner s,
    n.creditorReliesOnNotice s, n.viaRepresentative s]]

def appointmentRule (s : OwnerCase) (r : RepresentativeRequest) : Branch String :=
  branch "1141-court-must-appoint-representative-on-creditors-request" [representativeSource] r.court
    "Das Amtsgericht des Grundstücksbezirks hat auf den wirksamen Antrag des Gläubigers einen Vertreter zur Entgegennahme der Kündigung zu bestellen."
    (r.qualifies s) r.filed

def noticeRules (s : OwnerCase) (n : MortgageNotice) : List (Branch String) :=
  [branch "1141-notice-effective-for-mortgage" [noticeSource] n.id
      "Die Kündigung ist im konkret bezeichneten Hypothekenverhältnis wirksam."
      (n.effective s) n.received,
   branch "1141-creditor-can-use-registered-owner-as-recipient" [registerOwnerSource] n.id
      "Im Hypothekenverhältnis steht dem kündigenden Gläubiger der eingetragene Eigentümer als Erklärungsempfänger zur Verfügung."
      (.all [n.formulation s, n.registeredOwner s]) n.received,
   branch "1141-creditor-can-rely-on-notice-from-registered-owner" [registerOwnerSource] n.id
      "Der Gläubiger kann sich unter den bezeichneten Voraussetzungen zu seinen Gunsten auf die Kündigung der eingetragenen Person stützen."
      (.all [n.formulation s, n.creditorReliesOnNotice s]) n.received,
   branch "1141-notice-to-appointed-representative" [representativeSource] n.id
      "Der wirksam bestellte Vertreter des Eigentümers kann die Kündigung des Gläubigers entgegennehmen."
      (.all [n.formulation s, n.viaRepresentative s]) n.received]

inductive MortgageMaturity where
  | dueTowardOwner (since : Observation) (legallyDueForThisOwner : Evidence)
  | afterNotice (notice : MortgageNotice) (firstDueAt : Observation) (legalMaturityDerived : Evidence)
  | notYetDue | unknown | disputed
  deriving Repr

def MortgageMaturity.byTime (due : MortgageMaturity) (s : OwnerCase) (asOf : Moment) : Guard :=
  let refs := [paymentPowerSource]
  match due with
  | .dueTowardOwner since valid => .all [since.seen asOf "Gesicherte Forderung ist gegenüber dem Eigentümer fällig geworden" refs,
      premise "Forderung ist im Verhältnis zu genau diesem Grundstückseigentümer rechtlich fällig" valid refs]
  | .afterNotice n first derived => .all [n.effective s, ordered n.received first false refs,
      first.seen asOf "Aus der einschlägigen Kündigung folgende Fälligkeit gegenüber dem Eigentümer ist erreicht" refs,
      premise "Eintritt der Fälligkeit aus dieser Kündigung und gegebenenfalls laufender Frist ist rechtlich bestimmt" derived refs]
  | .notYetDue => .bottom
  | .unknown => openFact "Fälligkeit gegenüber dem Eigentümer am konkret geprüften Zeitpunkt" refs
  | .disputed => premise "Fälligkeit gegenüber dem Eigentümer ist streitig" .disputed refs

structure DebtorMayPerform where
  person : String
  claim : String
  entitledAtReview : Evidence := .unknown
  entitlementAppliesFrom : Observation := .unknown
  deriving Repr

def DebtorMayPerform.atTime (p : DebtorMayPerform) (s : OwnerCase) (time : Moment) : Guard := .all [
  .check "Befugnis betrifft den echten persönlichen Schuldner und die identische gesicherte Forderung"
    (!s.personalDebtor.isEmpty && p.person == s.personalDebtor && p.claim == s.mortgage.securedClaim),
  p.entitlementAppliesFrom.seen time "Persönlicher Schuldner ist seit dem festgestellten Zeitpunkt zur Leistung berechtigt" [paymentPowerSource],
  premise "Die Leistungsbefugnis des Schuldners gilt für den im Prüfzeitraum bezeichneten Leistungsumfang" p.entitledAtReview [paymentPowerSource]]

structure PaymentBasis where
  maturity : MortgageMaturity := .unknown
  personalEntitlement : DebtorMayPerform
  deriving Repr

def PaymentBasis.allows (p : PaymentBasis) (s : OwnerCase) (time : Moment) : Guard :=
  .all [s.guard, .check "Beurteilungszeitpunkt liegt spätestens am Bewertungszeitpunkt" (time.noLaterThan s.mortgage.asOf),
    .any [p.maturity.byTime s time, p.personalEntitlement.atTime s time]]

def paymentPowerRules (s : OwnerCase) (p : PaymentBasis) : List (Branch String) :=
  let m := s.mortgage
  [branch "1142-owner-may-satisfy-on-maturity" [paymentPowerSource] m.id
      "Der Eigentümer darf den Gläubiger wegen der ihm gegenüber fälligen Forderung befriedigen."
      (.all [s.guard, p.maturity.byTime s m.asOf]),
   branch "1142-owner-may-satisfy-on-debtors-entitlement" [paymentPowerSource] m.id
      "Der Eigentümer darf den Gläubiger wegen der Leistungsbefugnis des persönlichen Schuldners befriedigen."
      (.all [s.guard, p.personalEntitlement.atTime s m.asOf])]

inductive SettlementMethod where
  | performance (actuallyEffectiveForThisClaim : Evidence)
  | deposit (authorisedOffice : String) (depositPermitted : Evidence) (actuallyDeposited : Evidence)
      (returnExcludedOrEffectivelyLiberating : Evidence)
  | setoff (counterclaim counterCreditor counterDebtor : String) (validCounterclaimAndSetoffSituation : Evidence)
      (effectivelyAsserted : Evidence) (legallyEffectiveFrom : Observation)
  | unknown | disputed
  deriving Repr

structure OwnerSettlement where
  id : String
  mortgage : String
  claim : String
  land : String
  payer : String
  receiver : String
  event : Observation := .unknown
  ownerAtEventEstablished : Evidence := .unknown
  amountSettled : Money
  dueAmountBeforeSettlement : Money
  creditedToThisClaim : Evidence := .unknown
  method : SettlementMethod := .unknown
  deriving Repr

private def OwnerSettlement.attribution (a : OwnerSettlement) (s : OwnerCase) : Guard :=
  let m := s.mortgage
  let refs := [paymentPowerSource]
  .all [.check "Befriedigung betrifft diese Hypothek, diese Forderung sowie Grundstückseigentümer und Gläubiger"
      (!a.id.isEmpty && a.mortgage == m.id && a.claim == m.securedClaim && a.land == m.land.id &&
        a.payer == m.owner && a.receiver == m.creditor),
    a.event.seen m.asOf "Bezeichneter Befriedigungsvorgang ist zeitlich festgestellt" refs,
    premise "Leistende Person ist in diesem abzugrenzenden Zeitpunkt Eigentümer des bezeichneten Grundstücks"
      a.ownerAtEventEstablished refs,
    .check "Angerechneter Betrag und offene Forderung sind in derselben positiven Geldeinheit bestimmt und passen zusammen"
      (a.amountSettled.positive && a.dueAmountBeforeSettlement.positive && a.amountSettled.currencyUnit == a.dueAmountBeforeSettlement.currencyUnit &&
        a.amountSettled.units ≤ a.dueAmountBeforeSettlement.units),
    premise "Bestimmter Betrag ist gerade auf die konkret geprüfte Forderung anzurechnen"
      a.creditedToThisClaim refs]

private def OwnerSettlement.mode (a : OwnerSettlement) (s : OwnerCase) : Guard :=
  match a.method with
  | .performance effective => premise "Diese Leistung hat den Gläubiger hinsichtlich der geprüften Forderung tatsächlich befriedigt"
      effective [paymentPowerSource]
  | .deposit office permissible completed release => .all [
      .check "Zuständige Hinterlegungsstelle ist bezeichnet" !office.isEmpty,
      premise "Rechtlich einschlägiger Hinterlegungsgrund, geeigneter Gegenstand und Zuständigkeit liegen vor" permissible [depositSource],
      premise "Die Hinterlegung ist für gerade diesen Gläubiger und diese gesicherte Forderung vollzogen" completed [depositSource],
      premise "Ausschluss der Rücknahme oder anderweitige nachgewiesene Befreiungswirkung der Hinterlegung" release [depositSource]]
  | .setoff claim counterCreditor counterDebtor permissible asserted first => .all [
      .check "Die anrechenbare Gegenforderung gehört dem Eigentümer gegen diesen Gläubiger"
        (!claim.isEmpty && claim != a.claim && counterCreditor == s.mortgage.owner && counterDebtor == s.mortgage.creditor),
      premise "Aufrechnungslage für diese Gegenforderung und diesen Betrag ist rechtlich festgestellt" permissible [setoffSource],
      premise "Der Eigentümer hat sich im konkreten Fall wirksam auf Aufrechnung berufen" asserted [setoffSource],
      ordered first a.event false [setoffSource]]
  | .unknown => openFact "Rechtlich bewirkter Befriedigungsweg ist offen" [paymentPowerSource]
  | .disputed => premise "Rechtlich bewirkter Befriedigungsweg ist streitig" .disputed [paymentPowerSource]

def OwnerSettlement.completed (a : OwnerSettlement) (s : OwnerCase) (p : PaymentBasis) : Guard :=
  .all [a.attribution s, a.mode s, match a.event.when? with
    | some actual => p.allows s actual
    | none => openFact "Leistungsbefugnis im Zeitpunkt der gewählten Befriedigung" [paymentPowerSource]]

def OwnerSettlement.effectiveFrom (a : OwnerSettlement) : Observation :=
  match a.method with | .setoff _ _ _ _ _ first => first | _ => a.event

def settlementRules (s : OwnerCase) (p : PaymentBasis) (a : OwnerSettlement) : List (Branch String) :=
  let done := a.completed s p
  let selected := match a.method with
    | .performance _ => ("1142-satisfaction-by-performance", paymentPowerSource, "tatsächliche Leistung")
    | .deposit .. => ("1142-satisfaction-by-effective-deposit", depositSource, "wirksame Hinterlegung")
    | .setoff .. => ("1142-satisfaction-by-effective-setoff", setoffSource, "wirksame Aufrechnung")
    | _ => ("1142-satisfaction-method-unresolved", paymentPowerSource, "rechtlich einschlägige Befriedigung")
  let (id, ref, description) := selected
  [branch id [ref] a.id
      s!"Die Befriedigung durch {description} betrifft {a.amountSettled.units} {a.amountSettled.currencyUnit} der gesicherten Forderung."
      done a.event,
   branch "1142-effective-setoff-begins-with-setoff-situation" [setoffSource] a.id
      "Die wirksam erklärte Aufrechnung wird im deckungsgleichen Umfang mit dem rechtlich festgestellten Beginn der Aufrechnungslage berücksichtigt."
      (.all [done, match a.method with | .setoff .. => .top | _ => .bottom]) a.effectiveFrom]

inductive SecurityExtent where
  | single | joint (whole : WholeMortgage) | unknown | disputed
  deriving Repr

private def jointBeforeSettlement (whole : WholeMortgage) (s : OwnerCase) (a : OwnerSettlement) : Guard :=
  let m := s.mortgage
  let refs := [jointReferenceSource]
  .all [whole.scope,
    .check "Gesamthypothek betrifft dieselbe Forderung und denselben Gläubiger in der Geldeinheit des Prüfungsfalls"
      (whole.creditor == m.creditor && whole.singleClaim == m.securedClaim && whole.outstanding == a.dueAmountBeforeSettlement),
    ordered (.occurred whole.asOf) a.event false refs,
    match whole.parcel m.land.id with
    | some member => .check "Hypothek des befriedigenden Eigentümers gehört zu genau dieser Gesamthypothek"
        (member.security.mortgage.id == m.id && member.security.mortgage.owner == m.owner)
    | none => openFact "Bezeichnetes Grundstück und Hypothek müssen im Portfolio der Gesamthypothek verknüpft sein" refs]

def subrogationRules (s : OwnerCase) (p : PaymentBasis) (a : OwnerSettlement) (extent : SecurityExtent) : List (Branch String) :=
  let m := s.mortgage
  let done := a.completed s p
  let ownerNotDebtor := if s.personalDebtor.isEmpty then
      openFact "Identität des persönlichen Schuldners ist für die Abgrenzung zum Eigentümer offen" [subrogationSource]
    else Guard.check "Eigentümer und persönlicher Schuldner sind verschieden" (m.owner != s.personalDebtor)
  let transfer := Guard.all [done, ownerNotDebtor]
  let joint := match extent with
    | .joint whole => jointBeforeSettlement whole s a
    | .single => .bottom
    | .unknown => openFact "Die gesicherte Forderung kann durch eine konkret zugeordnete Gesamthypothek gesichert sein" [jointReferenceSource]
    | .disputed => premise "Gesamthypothek und Zuordnung der Grundstücke sind streitig" .disputed [jointReferenceSource]
  [branch "1143-personal-claim-passes-to-paying-third-owner" [subrogationSource] m.securedClaim
      s!"Die persönliche Forderung geht im befriedigten Umfang von {a.amountSettled.units} {a.amountSettled.currencyUnit} auf den leistenden Eigentümer {m.owner} über."
      transfer a.event,
   branch "1143-original-creditors-residual-claim-is-protected" [creditorPrioritySource, suretyPrioritySource] m.securedClaim
      s!"Der Teilübergang kann nicht zum Nachteil des Gläubigers hinsichtlich des offenen Restbetrags von {a.dueAmountBeforeSettlement.units - a.amountSettled.units} {a.amountSettled.currencyUnit} geltend gemacht werden."
      (.all [transfer, .check "Eine dem bisherigen Gläubiger zustehende Restforderung bleibt offen"
        (a.amountSettled.units < a.dueAmountBeforeSettlement.units)]) a.event,
   branch "1143-internal-objections-against-new-claimant-unaffected" [creditorPrioritySource, suretyInternalSource] m.securedClaim
      "Einwendungen des persönlichen Schuldners aus dem Rechtsverhältnis zum in die Forderung eintretenden Eigentümer bleiben unberührt."
      transfer a.event,
   branch "1143-joint-mortgage-requires-1173-effects" [jointReferenceSource] m.id
      "Für die zugeordnete Gesamthypothek ist beim Befriedigungsvorgang § 1173 maßgeblich."
      (.all [done, joint]) a.event]

inductive RegressPosition where
  | noRecourse (checked : Evidence)
  | recourse (against : String) (money : Money) (againstOwnerOrPredecessor : Evidence)
      (existingForThisPayment : Evidence)
  | unknown | disputed
  deriving Repr

structure JointRegress where
  parcel : String
  mortgage : String
  result : RegressPosition := .unknown
  deriving Repr

structure JointSettlementDocket where
  whole : WholeMortgage
  snapshotImmediatelyBeforeSettlement : Evidence := .unknown
  applicableRegardlessOfPossiblePersonalDebtorRole : Evidence := .unknown
  recourse : List JointRegress := []
  deriving Repr

/-- Dieser Anschluss prüft die Vollbefriedigung eines Eigentümers nach § 1173 mit belegtem Portfolio.
    Teilbefriedigung, Gläubigerübergang und Vereinigung von Forderung und Schuld sind eigene Eingangskonstellationen. -/
def jointMortgageOnFullSatisfaction (s : OwnerCase) (p : PaymentBasis) (a : OwnerSettlement)
    (d : JointSettlementDocket) : List (Branch String) :=
  let refs := [jointReferenceSource]
  let whole := d.whole
  let m := s.mortgage
  let base := Guard.all [a.completed s p, jointBeforeSettlement whole s a,
    .check "Der Haftungsbetrag der Gesamthypothek ist durch diesen konkret geprüften Vorgang vollständig befriedigt"
      (a.amountSettled == a.dueAmountBeforeSettlement),
    premise "Portfolio bezeichnet die Rechtslage unmittelbar vor der vollständigen Befriedigung"
      d.snapshotImmediatelyBeforeSettlement refs,
    premise "Voraussetzungen der § 1173-Konstellation sind auch im Hinblick auf einen etwaigen persönlichen Schuldner geprüft"
      d.applicableRegardlessOfPossiblePersonalDebtorRole refs]
  [branch "1143-1173-paying-owner-acquires-mortgage-on-own-parcel" [jointReferenceSource, jointEffectsSource] m.land.id
      "Der vollständig befriedigende Eigentümer erwirbt die Hypothek an seinem bezeichneten Grundstück."
      base a.event] ++
  (whole.parcels.filter (fun member => member.security.mortgage.land.id != m.land.id)).flatMap fun member =>
    let other := member.security.mortgage
    let relevant := d.recourse.filter (fun record => record.parcel == other.land.id && record.mortgage == other.id)
    let recourse := match relevant with
      | [single] => single.result
      | [] => RegressPosition.unknown
      | _ => RegressPosition.disputed
    let (release, retain, text) := match recourse with
      | .noRecourse checked => (premise "Ersatzanspruch gegen den Eigentümer dieses Grundstücks oder seinen Rechtsvorgänger ist ausdrücklich ausgeschlossen" checked refs,
          Guard.bottom, "Die Hypothek erlischt an dem anderen Grundstück ohne Ersatzanspruch.")
      | .recourse against amount eligible legally =>
        let earned := Guard.all [.check "Ersatzforderung hat bezeichneten Gegner und einen Betrag im Umfang der gezahlten Forderung"
              (!against.isEmpty && amount.positive && amount.currencyUnit == a.amountSettled.currencyUnit && amount.units ≤ a.amountSettled.units),
            premise "Der Verpflichtete ist Eigentümer dieses Grundstücks oder sein rechtlich relevanter Rechtsvorgänger" eligible refs,
            premise "Ersatzanspruch betrifft diese vollständige Befriedigung und ist rechtlich im bezeichneten Betrag entstanden" legally refs]
        (Guard.all [earned, .check "Ein überschießender Umfang des früheren Rechts bleibt außerhalb des Ersatzanspruchs"
          (amount.units < a.amountSettled.units)], earned,
          s!"Am anderen Grundstück erlischt der Haftungsumfang oberhalb des Ersatzanspruchs von {amount.units} {amount.currencyUnit}.")
      | .unknown => (openFact "Ersatzanspruch betreffend dieses andere Grundstück ist offen" refs,
          openFact "Ersatzanspruch betreffend dieses andere Grundstück ist offen" refs, "Der Haftungsumfang ohne einschlägigen Ersatzanspruch erlischt.")
      | .disputed => (premise "Ersatzanspruch betreffend dieses andere Grundstück ist streitig" .disputed refs,
          premise "Ersatzanspruch betreffend dieses andere Grundstück ist streitig" .disputed refs, "Der überschießende Haftungsumfang erlischt.")
    [branch "1143-1173-other-parcel-liability-ends-outside-recourse" [jointReferenceSource, jointEffectsSource, jointRecourseSource]
       other.land.id text (.all [base, release]) a.event,
     branch "1143-1173-other-parcel-lien-passes-in-recourse-amount" [jointReferenceSource, jointRecourseSource] other.land.id
       "Im Umfang des Ersatzanspruchs geht die Hypothek an diesem anderen Grundstück über und bleibt mit der Hypothek am eigenen Grundstück Gesamthypothek."
       (.all [base, retain]) a.event]

inductive FullSatisfactionForDocs where
  | completed (settlement : OwnerSettlement)
  | concurrentOffer (amount owed : Money) (legallySufficientOfferForExchange : Evidence)
  | partialOnly | unknown | disputed
  deriving Repr

inductive WantedDocument where
  | mortgageLetter (letter : String) (existsForThisMortgage : Evidence)
  | otherDocument (id : String) (neededForCorrectionOrDeletion : Evidence)
  | unknown | disputed
  deriving Repr

structure DocumentDemand where
  id : String
  mortgage : String
  land : String
  claimant : String
  against : String
  requested : Observation := .unknown
  entitledOwnerInReview : Evidence := .unknown
  ground : FullSatisfactionForDocs
  document : WantedDocument
  deriving Repr

private def DocumentDemand.byFullSatisfaction (d : DocumentDemand) (s : OwnerCase) (p : PaymentBasis) : Guard :=
  let refs := [returnLetterSource, returnRecordsSource]
  match d.ground with
  | .completed a => .all [a.completed s p, ordered a.event d.requested false refs,
      .check "Die wirksame Befriedigung ist für die Aushändigung vollständig" (a.amountSettled == a.dueAmountBeforeSettlement)]
  | .concurrentOffer amount owed adequate => .all [
      .check "Gegenleistung umfasst die gesamte bezifferte Forderung in der richtigen Geldeinheit"
        (amount.positive && amount == owed),
      premise "Bezeichnetes vollständiges Leistungsangebot trägt die gleichzeitige Aushändigung" adequate refs,
      match d.requested.when? with
      | some atTime => p.allows s atTime
      | none => openFact "Leistungsbefugnis beim Angebot" refs]
  | .partialOnly => .bottom
  | .unknown => openFact "Vollbefriedigung oder rechtlich ausreichendes vollständiges Zug-um-Zug-Angebot ist offen" refs
  | .disputed => premise "Vollbefriedigung oder vollständiges Zug-um-Zug-Angebot ist streitig" .disputed refs

def documentDemandRules (s : OwnerCase) (p : PaymentBasis) (d : DocumentDemand) : List (Branch String) :=
  let m := s.mortgage
  let refs := [returnLetterSource, returnRecordsSource]
  let basis := Guard.all [s.guard,
    .check "Verlangen betrifft Hypothek, Gläubiger, Grundstück und richtigen Eigentümer"
      (!d.id.isEmpty && d.mortgage == m.id && d.land == m.land.id && d.claimant == m.owner && d.against == m.creditor),
    d.requested.seen m.asOf "Eigentümer verlangt Aushändigung der bestimmten Urkunde" refs,
    premise "Eigentümerstellung und Berechtigung am konkreten Aushändigungsanspruch sind zum Vorgang festgestellt"
      d.entitledOwnerInReview refs, d.byFullSatisfaction s p]
  let letter := match d.document with
    | .mortgageLetter id issued => .all [.check "Betroffener Hypothekenbrief ist konkret identifiziert" !id.isEmpty,
        premise "Vorhandener Brief gehört zu genau dieser Hypothek" issued [returnLetterSource]]
    | .unknown => openFact "Ein tatsächlich einschlägiger Hypothekenbrief ist noch zuzuordnen" [returnLetterSource]
    | .disputed => premise "Einschlägiger Hypothekenbrief ist streitig" .disputed [returnLetterSource]
    | _ => .bottom
  let paper := match d.document with
    | .otherDocument id necessary => .all [.check "Sonstige Urkunde ist konkret bezeichnet" !id.isEmpty,
        premise "Diese Urkunde ist zur Grundbuchberichtigung oder Hypothekenlöschung erforderlich" necessary [returnRecordsSource]]
    | .unknown => openFact "Urkunde und Erforderlichkeit im Berichtigungs- oder Löschungsverfahren" [returnRecordsSource]
    | .disputed => premise "Erforderliche Registerurkunde ist streitig" .disputed [returnRecordsSource]
    | _ => .bottom
  [branch "1144-delivery-of-mortgage-letter-against-full-satisfaction" [returnLetterSource] d.id
      "Der Eigentümer kann gegen die volle Befriedigung die Aushändigung des konkreten Hypothekenbriefs verlangen."
      (.all [basis, letter]) d.requested,
   branch "1144-delivery-of-required-register-documents-against-satisfaction" [returnRecordsSource] d.id
      "Der Eigentümer kann gegen die volle Befriedigung die zur Berichtigung oder Löschung erforderliche Urkunde verlangen."
      (.all [basis, paper]) d.requested]

inductive PaidComponent where
  | principal
  | interestOrOtherAccessory (due : Observation) (reallyThisPayablePart : Evidence)
  | costsSecuredBy1118
  | unknown | disputed
  deriving Repr

inductive PresentationPurpose where
  | correction (registry : String) (correctRegistryAndPurpose : Evidence)
  | deletion (registry : String) (correctRegistryAndPurpose : Evidence)
  | partialCertificate (authority : String) (competentAuthorityOrNotary : Evidence)
  | unknown | disputed
  deriving Repr

inductive SettlementQuarterAnchor where
  | outcomeEventIsDecisive
  | legalSetoffTimeIsDecisive
  | unknown | disputed
  deriving Repr

structure PartialDocumentation where
  settlement : String
  mortgage : String
  land : String
  letter : String
  letterIssuedAndStillRelevant : Evidence := .unknown
  specificallyExaminedPart : PaidComponent
  componentMatchesThisSettlement : Evidence := .unknown
  purpose : PresentationPurpose
  quarterAnchor : SettlementQuarterAnchor := .unknown
  deriving Repr

private def quarterSerial (date : Deadlines.Date) : Int :=
  let monthIndex := date.month.val.toNat - 1
  4 * date.year.toInt + Int.ofNat (monthIndex / 3)

def afterFollowingQuarter (paymentDue componentDue : Deadlines.Date) : Bool :=
  (compare (quarterSerial paymentDue + 1) (quarterSerial componentDue)).isLT

private def PartialDocumentation.paymentForQuarter (d : PartialDocumentation) (a : OwnerSettlement) : Observation :=
  match d.quarterAnchor with
  | .outcomeEventIsDecisive => a.event
  | .legalSetoffTimeIsDecisive => match a.method with | .setoff .. => a.effectiveFrom | _ => .disputed
  | .unknown => match a.method with | .performance _ | .deposit .. => a.event | _ => .unknown
  | .disputed => .disputed

private def PaidComponent.needsEndorsement (kind : PaidComponent) (payment : Observation) : Guard :=
  match kind with
  | .principal => .top
  | .costsSecuredBy1118 => .bottom
  | .interestOrOtherAccessory due actual => .all [
      premise "Es geht gerade um den bezahlten Teil der Zinsen oder einer anderen Nebenleistung" actual [quarterSource],
      match payment, due with
      | .occurred paid, .occurred payable => .check "Fälligkeit liegt später als im Zahlungsquartal und dem folgenden Kalendervierteljahr"
          (afterFollowingQuarter paid.day payable.day)
      | .disputed, _ | _, .disputed => premise "Bezug zwischen Zahlungs- und Fälligkeitsquartal ist streitig" .disputed [quarterSource]
      | _, _ => openFact "Rechtlich maßgeblicher Zahlungsvorgang und Fälligkeit für diesen Nebenleistungsteil" [quarterSource]]
  | .unknown => openFact "Gezahlter Ausschnitt ist Hauptleistung, Nebenleistung oder § 1118-Kosten" [quarterSource, pursuitCostsSource]
  | .disputed => premise "Art des bezeichneten bezahlten Teils ist streitig" .disputed [quarterSource, pursuitCostsSource]

def partialDocumentationRules (s : OwnerCase) (p : PaymentBasis) (a : OwnerSettlement) (d : PartialDocumentation) : List (Branch String) :=
  let m := s.mortgage
  let refs := [noReturnOnPartSource, endorsementSource]
  let part := Guard.all [a.completed s p,
    .check "Akte betrifft denselben Brief, Befriedigungsvorgang und dieselbe Hypothek"
      (!d.letter.isEmpty && a.id == d.settlement && d.mortgage == m.id && d.land == m.land.id),
    premise "Einschlägiger Hypothekenbrief ist tatsächlich erteilt und für den Vorgang maßgeblich"
      d.letterIssuedAndStillRelevant refs,
    .check "Der Gläubiger wurde nach der festgestellten Anrechnung nur teilweise befriedigt"
      (a.amountSettled.units < a.dueAmountBeforeSettlement.units)]
  let component := premise "Bezeichneter Teil von Hauptforderung, Nebenforderung oder Kosten gehört zur tatsächlichen Teilbefriedigung"
    d.componentMatchesThisSettlement [endorsementSource]
  let requiresMark := Guard.all [part, component, d.specificallyExaminedPart.needsEndorsement (d.paymentForQuarter a)]
  let toOffice := match d.purpose with
    | .correction office verified | .deletion office verified => .all [.check "Bezogenes Grundbuchamt ist bestimmt" !office.isEmpty,
        premise "Zuständiges Grundbuchamt und Zweck der Berichtigung oder Löschung sind rechtlich bestätigt" verified [registerPresentationSource]]
    | .unknown => openFact "Vorlage beim Grundbuchamt für Berichtigung oder Löschung" [registerPresentationSource]
    | .disputed => premise "Grundbuchamt oder Vorlagezweck ist streitig" .disputed [registerPresentationSource]
    | _ => .bottom
  let partialLetter := match d.purpose with
    | .partialCertificate office verified => .all [.check "Behörde oder Notar ist bezeichnet" !office.isEmpty,
        premise "Behörde oder Notar ist für Herstellung des Teilhypothekenbriefs des Eigentümers zuständig" verified [partialCertificateSource]]
    | .unknown => openFact "Vorlage zur Herstellung eines Teilhypothekenbriefs" [partialCertificateSource]
    | .disputed => premise "Zuständigkeit für den Teilhypothekenbrief ist streitig" .disputed [partialCertificateSource]
    | _ => .bottom
  [branch "1145-partial-payment-no-delivery-of-original-letter" [noReturnOnPartSource] d.letter
      "Bei nur teilweiser Befriedigung hat der Eigentümer keinen Anspruch auf Aushändigung des ursprünglichen Briefes."
      part a.event,
   branch "1145-partial-satisfaction-must-be-endorsed" [endorsementSource] d.letter
      "Der Gläubiger hat diese Teilbefriedigung am Hypothekenbrief zu vermerken."
      requiresMark a.event,
   branch "1145-letter-to-register-for-correction-or-cancellation" [registerPresentationSource] d.letter
      "Der Gläubiger hat den Brief dem zuständigen Grundbuchamt zur bezeichneten Berichtigung oder Löschung vorzulegen."
      (.all [requiresMark, toOffice]) a.event,
   branch "1145-letter-for-creation-of-partial-certificate" [partialCertificateSource] d.letter
      "Der Gläubiger hat den Brief der zuständigen Stelle zur Herstellung eines Teilhypothekenbriefs für den Eigentümer vorzulegen."
      (.all [requiresMark, partialLetter]) a.event,
   branch "1145-interest-or-ancillary-depends-on-following-quarter" [quarterSource] d.letter
      "Auf diesen später fälligen Teil der Zinsen oder anderen Nebenleistungen ist die Vermerk- und Vorlageregel anwendbar."
      (.all [requiresMark, match d.specificallyExaminedPart with | .interestOrOtherAccessory .. => .top | _ => .bottom]) a.event,
   branch "1145-1118-costs-excluded-from-endorsement-obligation" [pursuitCostsSource] d.letter
      "Für diese nach § 1118 aus dem Grundstück gesicherten Kosten greift die Vermerk- und Vorlageregel nicht ein."
      (.all [part, component, match d.specificallyExaminedPart with | .costsSecuredBy1118 => .top | _ => .bottom]) a.event]

structure OwnerDelayCase where
  mortgage : String
  land : String
  claim : String
  analogue : PerformanceBreach.Facts
  classificationForThisOwner : Evidence := .unknown
  noBarUnder1160 : Evidence := .unknown
  deriving Repr

def ownerDelayInterestRule (s : OwnerCase) (f : OwnerDelayCase) : Branch String :=
  let m := s.mortgage
  let refs := [delayInterestSource]
  let asOf := m.asOf.tick?
  let gate := Guard.all [s.guard,
    .check "Die Verzugsprüfung betrifft genau diese Forderung gegenüber dem Eigentümer und demselben Gläubiger"
      (f.mortgage == m.id && f.claim == m.securedClaim && f.land == m.land.id && f.analogue.obligation == f.claim &&
        f.analogue.creditor == m.creditor && f.analogue.debtor == m.owner),
    premise "Die Prüfung vergleicht die gesetzlich maßgeblichen Verzugsmerkmale im dinglichen Verhältnis gegenüber diesem Eigentümer"
      f.classificationForThisOwner refs,
    match asOf with
    | some t => .all [.check "Dingliche und entsprechend angewandte Verzugsprüfung haben denselben Zeitbezug" (f.analogue.asOf == t),
        .any (PerformanceBreach.triggers.map (fun path => .all [f.analogue.defaultBy path t,
          match path with
          | .reminder => premise "Der Beurteilung dieser Mahnung steht die Urkundenregel nach § 1160 nicht entgegen"
              f.noBarUnder1160 refs
          | _ => .top]))]
    | none => openFact "Einheitlicher Zeitpunkt der dinglichen Verzugsprüfung" refs]
  branch "1146-default-interest-payable-out-of-land" refs m.land.id
    "Die gegenüber dem Eigentümer erfüllten Verzugsmerkmale tragen Verzugszinsen aus dem Grundstück."
    gate (.occurred m.asOf)

private def has (rules : List (Branch String)) (id : String) : Bool :=
  rules.any fun b => b.id == id && b.supported

private def refuted (rules : List (Branch String)) (id : String) : Bool :=
  rules.any fun b => b.id == id && b.guard.established false

private def openBy (rules : List (Branch String)) (id : String) : Bool :=
  rules.any fun b => b.id == id && !b.supported && !(b.guard.established false)

private def day (month : Std.Time.Month.Ordinal) (date : Std.Time.Day.Ordinal) : Moment :=
  ⟨Std.Time.PlainDate.ofYearMonthDayClip 2026 month date, 0⟩

private def happened (month : Std.Time.Month.Ordinal) (date : Std.Time.Day.Ordinal) : Observation :=
  .occurred (day month date)

private def tick (m : Moment) : Tick := m.tick?.getD 0
private def money (cents : Nat) : Money := ⟨cents, "EUR-Cent"⟩

private def land : MortgageRef := ⟨"Hypothek K", ⟨"Grundstück A", .land⟩, "Berta", "Gabriel", "Forderung F", .yes, day 6 25⟩
private def ownerCase : OwnerCase := ⟨land, "Mira", .ordinary, .yes⟩
private def applicant : RepresentativeRequest := ⟨"Antrag A", land.id, land.land.id, "Amtsgericht Standort A", land.creditor,
  land.owner, happened 2 3, .noDomesticDomicile .yes, .yes, .yes⟩
private def appointed : RepresentativeAppointment := ⟨applicant, "Vertreter St", applicant.court, land.owner,
  happened 2 7, .yes, .yes⟩
private def notice : MortgageNotice := ⟨"Kündigung N", land.id, land.securedClaim, land.land.id, land.creditor, land.owner,
  happened 2 12, .creditorToActualOwner .yes, .yes, .yes, .yes, .yes⟩
private def registeredOwner : MortgageNotice := { notice with
  recipient := "Eingetragener Emil"
  roles := .creditorToRegisteredOwner "Eingetragener Emil" .yes }
private def sentByOwner : MortgageNotice := { notice with
  sender := land.owner
  recipient := land.creditor
  roles := .ownerToCreditor .yes }
private def claimedByRegisteredOwner : MortgageNotice := { sentByOwner with
  sender := registeredOwner.recipient
  roles := .registeredOwnerToCreditor registeredOwner.recipient .yes .no }
private def reliedOnByCreditor : MortgageNotice := { claimedByRegisteredOwner with
  roles := .registeredOwnerToCreditor registeredOwner.recipient .yes .yes }
private def toRepresentative : MortgageNotice := { notice with
  recipient := appointed.representative
  roles := .creditorToCourtRepresentative appointed }
private def beforeAppointment : MortgageNotice := { toRepresentative with
  roles := .creditorToCourtRepresentative { appointed with appointment := happened 2 14 } }

private def personalCannotPay : DebtorMayPerform := ⟨ownerCase.personalDebtor, land.securedClaim, .no, .absent⟩
private def due : PaymentBasis := ⟨.afterNotice notice (happened 3 12) .yes, personalCannotPay⟩
private def dueIndependently : PaymentBasis := ⟨.dueTowardOwner (happened 3 12) .yes, personalCannotPay⟩
private def earlyAllowed : PaymentBasis := ⟨.notYetDue, ⟨ownerCase.personalDebtor, land.securedClaim, .yes, happened 3 1⟩⟩
private def paidPart : OwnerSettlement := ⟨"Zahlung Z", land.id, land.securedClaim, land.land.id, land.owner, land.creditor,
  happened 4 5, .yes, money 4000, money 10000, .yes, .performance .yes⟩
private def paidAll : OwnerSettlement := { paidPart with amountSettled := money 10000 }
private def deposited : OwnerSettlement := { paidPart with method := .deposit "Hinterlegungsstelle H" .yes .yes .yes }
private def retainedReturn : OwnerSettlement := { deposited with method := .deposit "Hinterlegungsstelle H" .yes .yes .no }
private def setoff : OwnerSettlement := { paidPart with
  method := .setoff "Gegenforderung G" land.owner land.creditor .yes .yes (happened 3 20) }
private def wrongSetoff : OwnerSettlement := { setoff with
  method := .setoff "Gegenforderung G" ownerCase.personalDebtor land.creditor .yes .yes (happened 3 20) }
private def otherParcel : MortgageRef := { land with
  id := "Hypothek Q"
  land := ⟨"Grundstück B", .land⟩
  owner := "Helga"
  asOf := day 4 5 }
private def whole : WholeMortgage := {
  id := "Gesamthypothek A und B"
  creditor := land.creditor
  singleClaim := land.securedClaim
  asOf := day 4 5
  outstanding := paidAll.dueAmountBeforeSettlement
  debtAmountLegallyDetermined := .yes
  parcels := [⟨⟨{ land with asOf := day 4 5 }, happened 2 1, .yes, .yes⟩, "Gesamthypothek A und B", .yes⟩,
    ⟨⟨otherParcel, happened 2 1, .yes, .yes⟩, "Gesamthypothek A und B", .yes⟩]
  parcelsComplete := .yes }
private def noRegress : JointSettlementDocket := ⟨whole, .yes, .yes,
  [⟨otherParcel.land.id, otherParcel.id, .noRecourse .yes⟩]⟩
private def limitedRegress : JointSettlementDocket := { noRegress with
  recourse := [⟨otherParcel.land.id, otherParcel.id, .recourse otherParcel.owner (money 3500) .yes .yes⟩] }

private def letterDemand : DocumentDemand := ⟨"Aushändigung A", land.id, land.land.id, land.owner, land.creditor,
  happened 4 8, .yes, .completed paidAll, .mortgageLetter "Brief B" .yes⟩
private def simultaneousOffer : DocumentDemand := { letterDemand with
  ground := .concurrentOffer (money 10000) (money 10000) .yes }
private def correctionDocs : DocumentDemand := { letterDemand with
  document := .otherDocument "Löschungsbewilligung L" .yes }
private def presentation : PartialDocumentation := ⟨paidPart.id, land.id, land.land.id, "Brief B", .yes, .principal, .yes,
  .correction "Grundbuchamt A" .yes, .unknown⟩
private def notaryPresentation : PartialDocumentation := { presentation with
  purpose := .partialCertificate "Notarin N" .yes }
private def nextQuarterOnLastDay : PartialDocumentation := { presentation with
  specificallyExaminedPart := .interestOrOtherAccessory (happened 9 30) .yes }
private def followingQuarterPassed : PartialDocumentation := { presentation with
  specificallyExaminedPart := .interestOrOtherAccessory (happened 10 1) .yes }
private def recoveryCosts : PartialDocumentation := { presentation with specificallyExaminedPart := .costsSecuredBy1118 }

private def defaultReview : PerformanceBreach.Facts := {
  asOf := tick land.asOf
  obligation := land.securedClaim
  creditor := land.creditor
  debtor := land.owner
  aroseAt := tick (day 2 1)
  textApplicable := .yes
  ordinaryRegime := .yes
  obligationExists := .yes
  dutyExists := .yes
  breach := .yes
  breachAt := some (tick (day 3 15))
  attributableBreach := .yes
  due := ⟨some (tick (day 3 12)), .yes, .yes⟩
  performance := { PerformanceBreach.Examples.nonperformance with fromTime := tick (day 3 12) }
  cure := PerformanceBreach.Examples.noCure
  delay := { PerformanceBreach.Examples.noDelayTrigger with
    reminder := PerformanceBreach.Examples.recorded
      (PerformanceBreach.Examples.occurred "Mahnung gegenüber Eigentümerin" (tick (day 3 18))) } }
private def ownerDelay : OwnerDelayCase := ⟨land.id, land.land.id, land.securedClaim, defaultReview, .yes, .yes⟩
private def ownerDelayByCalendar : OwnerDelayCase := { ownerDelay with
  noBarUnder1160 := .unknown
  analogue := { defaultReview with delay := { PerformanceBreach.Examples.noDelayTrigger with
    calendarDue := PerformanceBreach.Examples.recorded (PerformanceBreach.Examples.endAt (tick (day 3 15))) } } }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem noticeRecipientRegistryFictionAndCourtAppointmentStayDistinct :
    has (noticeRules ownerCase notice) "1141-notice-effective-for-mortgage" = true ∧
    has (noticeRules ownerCase registeredOwner) "1141-creditor-can-use-registered-owner-as-recipient" = true ∧
    has (noticeRules ownerCase sentByOwner) "1141-notice-effective-for-mortgage" = true ∧
    refuted (noticeRules ownerCase claimedByRegisteredOwner) "1141-notice-effective-for-mortgage" = true ∧
    has (noticeRules ownerCase reliedOnByCreditor) "1141-creditor-can-rely-on-notice-from-registered-owner" = true ∧
    has (noticeRules ownerCase { sentByOwner with noBarUnder1160 := .unknown }) "1141-notice-effective-for-mortgage" = true ∧
    (appointmentRule ownerCase applicant).supported = true ∧
    (appointmentRule ownerCase { applicant with obstacle := .identityUnknownWithoutNegligence .yes }).supported = true ∧
    has (noticeRules ownerCase toRepresentative) "1141-notice-to-appointed-representative" = true ∧
    refuted (noticeRules ownerCase beforeAppointment) "1141-notice-to-appointed-representative" = true ∧
    refuted (noticeRules { ownerCase with regime := .securityMortgage } notice) "1141-notice-effective-for-mortgage" = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem ownerRightAndActualSettlementYieldSeparateFindings :
    has (paymentPowerRules ownerCase due) "1142-owner-may-satisfy-on-maturity" = true ∧
    has (paymentPowerRules ownerCase earlyAllowed) "1142-owner-may-satisfy-on-debtors-entitlement" = true ∧
    has (settlementRules ownerCase dueIndependently paidPart) "1142-satisfaction-by-performance" = true ∧
    refuted (settlementRules ownerCase due { paidPart with event := happened 3 3 }) "1142-satisfaction-by-performance" = true ∧
    has (settlementRules ownerCase due deposited) "1142-satisfaction-by-effective-deposit" = true ∧
    refuted (settlementRules ownerCase due retainedReturn) "1142-satisfaction-by-effective-deposit" = true ∧
    has (settlementRules ownerCase due setoff) "1142-satisfaction-by-effective-setoff" = true ∧
    has (settlementRules ownerCase due setoff) "1142-effective-setoff-begins-with-setoff-situation" = true ∧
    refuted (settlementRules ownerCase due wrongSetoff) "1142-satisfaction-by-effective-setoff" = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem ownerSubrogationProtectsResidualCreditorAndJointRegress :
    has (subrogationRules ownerCase due paidPart .single) "1143-personal-claim-passes-to-paying-third-owner" = true ∧
    has (subrogationRules ownerCase due paidPart .single) "1143-original-creditors-residual-claim-is-protected" = true ∧
    has (subrogationRules ownerCase due paidPart .single) "1143-internal-objections-against-new-claimant-unaffected" = true ∧
    refuted (subrogationRules { ownerCase with personalDebtor := land.owner } due paidPart .single)
      "1143-personal-claim-passes-to-paying-third-owner" = true ∧
    has (subrogationRules ownerCase due paidAll (.joint whole)) "1143-joint-mortgage-requires-1173-effects" = true ∧
    has (jointMortgageOnFullSatisfaction ownerCase due paidAll noRegress) "1143-1173-paying-owner-acquires-mortgage-on-own-parcel" = true ∧
    has (jointMortgageOnFullSatisfaction ownerCase due paidAll noRegress) "1143-1173-other-parcel-liability-ends-outside-recourse" = true ∧
    has (jointMortgageOnFullSatisfaction ownerCase due paidAll limitedRegress) "1143-1173-other-parcel-lien-passes-in-recourse-amount" = true ∧
    openBy (jointMortgageOnFullSatisfaction ownerCase due paidAll { noRegress with recourse := [] })
      "1143-1173-other-parcel-liability-ends-outside-recourse" = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem documentExchangeAndQuarterGateDistinguishTheObligations :
    has (documentDemandRules ownerCase due letterDemand) "1144-delivery-of-mortgage-letter-against-full-satisfaction" = true ∧
    has (documentDemandRules ownerCase due simultaneousOffer) "1144-delivery-of-mortgage-letter-against-full-satisfaction" = true ∧
    has (documentDemandRules ownerCase due correctionDocs) "1144-delivery-of-required-register-documents-against-satisfaction" = true ∧
    refuted (documentDemandRules ownerCase due { letterDemand with ground := .completed paidPart })
      "1144-delivery-of-mortgage-letter-against-full-satisfaction" = true ∧
    has (partialDocumentationRules ownerCase due paidPart presentation) "1145-partial-payment-no-delivery-of-original-letter" = true ∧
    has (partialDocumentationRules ownerCase due paidPart presentation) "1145-letter-to-register-for-correction-or-cancellation" = true ∧
    has (partialDocumentationRules ownerCase due paidPart notaryPresentation) "1145-letter-for-creation-of-partial-certificate" = true ∧
    refuted (partialDocumentationRules ownerCase due paidPart nextQuarterOnLastDay) "1145-partial-satisfaction-must-be-endorsed" = true ∧
    has (partialDocumentationRules ownerCase due paidPart followingQuarterPassed) "1145-interest-or-ancillary-depends-on-following-quarter" = true ∧
    openBy (partialDocumentationRules ownerCase due setoff nextQuarterOnLastDay) "1145-partial-satisfaction-must-be-endorsed" = true ∧
    has (partialDocumentationRules ownerCase due setoff { nextQuarterOnLastDay with quarterAnchor := .legalSetoffTimeIsDecisive })
      "1145-interest-or-ancillary-depends-on-following-quarter" = true ∧
    has (partialDocumentationRules ownerCase due paidPart recoveryCosts) "1145-1118-costs-excluded-from-endorsement-obligation" = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem calendarQuarterComparisonIncludesYearBoundary :
    afterFollowingQuarter (day 4 5).day (day 9 30).day = false ∧
    afterFollowingQuarter (day 4 5).day (day 10 1).day = true ∧
    afterFollowingQuarter (day 10 1).day (Std.Time.PlainDate.ofYearMonthDayClip 2027 3 31) = false ∧
    afterFollowingQuarter (day 10 1).day (Std.Time.PlainDate.ofYearMonthDayClip 2027 4 1) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem onlyAnalogousOwnerDelaySupportsInterestOutOfLand :
    (ownerDelayInterestRule ownerCase ownerDelay).supported = true ∧
    (ownerDelayInterestRule ownerCase { ownerDelay with analogue := { defaultReview with debtor := ownerCase.personalDebtor } }).supported = false ∧
    (ownerDelayInterestRule ownerCase { ownerDelay with noBarUnder1160 := .no }).supported = false ∧
    (ownerDelayInterestRule ownerCase ownerDelayByCalendar).supported = true ∧
    (ownerDelayInterestRule ownerCase { ownerDelay with
      analogue := { defaultReview with delay := { defaultReview.delay with attributableNonperformance := .no } } }).supported = false := by decide

private def demo (id description : String) (findings : List (Branch String)) (issues : List String := []) : PackageCase :=
  { id := "HE-" ++ id, description, findings, asOf := land.asOf.tick?, issues }

def package : Package where
  id := "mortgage-owner-satisfaction"
  title := "Kündigung, Befriedigung und Urkundenrechte des Eigentümers (§§ 1141–1146 BGB)"
  cases := [
    demo "1141-CREDITOR-TO-ACTUAL-OWNER" "Die Fälligkeit im Hypothekenverhältnis hängt von einer Kündigung ab. Die Erklärung des Gläubigers geht der tatsächlichen Eigentümerin rechtlich wirksam zu."
      (noticeRules ownerCase notice),
    demo "1141-ACTUAL-OWNER-TO-CREDITOR" "Die wirkliche Eigentümerin erklärt die eindeutige Kündigung dem beteiligten Gläubiger."
      (noticeRules ownerCase sentByOwner),
    demo "1141-CREDITOR-RELYING-ON-REGISTERED-OWNER" "Die Kündigung des Gläubigers geht Emil zu, der im für den Zugang maßgeblichen Zeitpunkt als Eigentümer eingetragen ist."
      (noticeRules ownerCase registeredOwner),
    demo "1141-NO-FICTION-IN-REGISTERED-SENDERS-OWN-FAVOUR" "Emil ist eingetragen, während Berta die tatsächliche Eigentümerin ist. Emil beruft sich allein im eigenen Interesse auf seine Kündigung."
      (noticeRules ownerCase claimedByRegisteredOwner),
    demo "1141-CREDITOR-RELYING-ON-NOTICE-OF-REGISTERED-OWNER" "Für die Kündigung der eingetragenen Person ist ausdrücklich rechtlich belegt, dass die Berufung auf den Eintrag zugunsten des Gläubigers wirkt."
      (noticeRules ownerCase reliedOnByCreditor),
    demo "1141-ACTUAL-OWNER-AT-RECEIPT-OPEN" "Der Zugang ist festgestellt. Ob die Adressatin bei Zugang tatsächliche Eigentümerin war, ist ungeklärt."
      (noticeRules ownerCase { notice with roles := .creditorToActualOwner .unknown }),
    demo "1141-DOES-NOT-APPLY-TO-SECURITY-MORTGAGE" "Die geprüfte Hypothek ist eine Sicherungshypothek. Der spezielle Kündigungstatbestand und ein eigener, bereits fälliger Befriedigungsweg werden getrennt geprüft."
      (noticeRules { ownerCase with regime := .securityMortgage } notice ++
        paymentPowerRules { ownerCase with regime := .securityMortgage } dueIndependently),
    demo "1141-DOCUMENT-OBSTACLE" "Die Kündigung ist zugegangen, aber ein rechtlich einschlägiger Unwirksamkeitsgrund nach § 1160 wegen Urkundenbezug und rechtzeitiger Zurückweisung ist festgestellt."
      (noticeRules ownerCase { notice with noBarUnder1160 := .no }),
    demo "1141-COURT-APPOINTMENT-NO-DOMESTIC-DOMICILE" "Die Eigentümerin hat keinen Wohnsitz im Inland. Beim Amtsgericht des Grundstücksbezirks geht der wirksame Antrag des Gläubigers ein."
      [appointmentRule ownerCase applicant],
    demo "1141-COURT-APPOINTMENT-UNKNOWN-DOMICILE" "Der Aufenthalt der Empfängerin ist in der für § 132 Absatz 2 rechtlich erheblichen Weise unbekannt. Das zuständige Amtsgericht hat einen wirksamen Antrag erhalten."
      [appointmentRule ownerCase { applicant with obstacle := .unknownResidence .yes }],
    demo "1141-COURT-APPOINTMENT-UNKNOWN-IDENTITY" "Der Erklärende kennt die Person der Eigentümerin aus einem nicht fahrlässigen Grund nicht. Ein rechtlich wirksamer gerichtlicher Antrag liegt vor."
      [appointmentRule ownerCase { applicant with obstacle := .identityUnknownWithoutNegligence .yes }],
    demo "1141-CREDITOR-NOTICE-TO-APPOINTED-REPRESENTATIVE" "Das Amtsgericht hat die Vertretung tatsächlich angeordnet. Die Bestellung umfasst die Entgegennahme der konkret zugegangenen Kündigung und besteht fort."
      (noticeRules ownerCase toRepresentative),
    demo "1141-NOTICE-BEFORE-APPOINTMENT" "Die Bestellung des Vertreters erfolgte erst nach Zugang der Kündigung. Eine andere Vertretungsbefugnis ist für diesen Vorgang nicht festgestellt."
      (noticeRules ownerCase beforeAppointment),
    demo "1142-FALLEN-DUE-TO-OWNER" "Die Kündigung ist im Hypothekenverhältnis wirksam. Die im konkreten Fall rechtlich bestimmte Fälligkeit gegenüber Berta ist eingetreten."
      (paymentPowerRules ownerCase due),
    demo "1142-DEBTOR-MAY-PERFORM-EARLY" "Die Forderung ist gegenüber der Eigentümerin noch nicht fällig. Die persönliche Schuldnerin ist nach der Fallprämisse bereits zur Leistung berechtigt."
      (paymentPowerRules ownerCase earlyAllowed),
    demo "1142-ACTUAL-PAYMENT" "Die befugte Eigentümerin zahlt 4.000 Cent an den Gläubiger. Die Anrechnung auf genau die gesicherte Forderung ist belegt."
      (settlementRules ownerCase dueIndependently paidPart),
    demo "1142-PAYMENT-TOO-EARLY" "Der Zahlungsvorgang liegt vor dinglicher Fälligkeit gegenüber der Eigentümerin. Eine Leistungsbefugnis der persönlichen Schuldnerin ist verneint."
      (settlementRules ownerCase due { paidPart with event := happened 3 3 }),
    demo "1142-AUTHORIZED-DEPOSIT-RELEASES" "Die Eigentümerin hinterlegt im gesetzlich zugelassenen Fall wirksam für diesen Gläubiger. Die Befreiungswirkung der Hinterlegung steht fest."
      (settlementRules ownerCase due deposited),
    demo "1142-DEPOSIT-CAN-BE-TAKEN-BACK" "Ein Gegenstand wurde bei der Hinterlegungsstelle hinterlegt. Eine für diesen Gläubiger befreiende Wirkung ist ausdrücklich verneint."
      (settlementRules ownerCase due retainedReturn),
    demo "1142-OWNER-SETS-OFF-COUNTERCLAIM" "Die Eigentümerin erklärt wirksam Aufrechnung mit ihrer eigenen fälligen Gegenforderung. Der rechtlich festgestellte Beginn der Aufrechnungslage liegt vor der Erklärung."
      (settlementRules ownerCase due setoff),
    demo "1142-COUNTERCLAIM-BELONGS-TO-DEBTOR" "Die zur Aufrechnung bezeichnete Gegenforderung gehört der persönlichen Schuldnerin. Eine eigene Gegenforderung der Grundstückseigentümerin ist nicht belegt."
      (settlementRules ownerCase due wrongSetoff),
    demo "1143-THIRD-OWNER-PAYS-IN-PART" "Berta ist Grundstückseigentümerin und eine andere Person als die persönliche Schuldnerin. Sie befriedigt 4.000 von 10.000 Cent der gesicherten Forderung."
      (subrogationRules ownerCase due paidPart .single),
    demo "1143-PERSONAL-DEBTOR-IS-OWNER" "In der Vergleichsakte ist Berta sowohl Schuldnerin als auch Eigentümerin. Sie zahlt denselben Betrag."
      (subrogationRules { ownerCase with personalDebtor := land.owner } due paidPart .single),
    demo "1143-PERSONAL-DEBTOR-IDENTITY-OPEN" "Die Zahlung der Eigentümerin ist belegt. Ob sie selbst persönliche Schuldnerin ist, bleibt offen."
      (settlementRules { ownerCase with personalDebtor := "" } due paidPart ++
        subrogationRules { ownerCase with personalDebtor := "" } due paidPart .single),
    demo "1143-1173-JOINT-NO-RECOURSE" "Die andere Grundstückseigentümerin und ihr Rechtsvorgänger schulden der voll befriedigenden Eigentümerin nach rechtlicher Prüfung keinen Ersatz."
      (subrogationRules ownerCase due paidAll (.joint whole) ++ jointMortgageOnFullSatisfaction ownerCase due paidAll noRegress),
    demo "1143-1173-JOINT-RECOURSE" "Die voll befriedigende Eigentümerin hat einen rechtlich festgestellten Ersatzanspruch von 3.500 Cent gegen die Eigentümerin des anderen Grundstücks."
      (jointMortgageOnFullSatisfaction ownerCase due paidAll limitedRegress),
    demo "1143-1173-RECOURSE-OPEN" "Vollbefriedigung und zugehörige Grundstücke sind belegt. Ob ein Ersatzanspruch wegen des anderen Grundstücks besteht, bleibt offen."
      (jointMortgageOnFullSatisfaction ownerCase due paidAll { noRegress with recourse := [] }),
    demo "1144-FULL-PAYMENT-LETTER-DEMAND" "Nach belegter Vollbefriedigung verlangt die Eigentümerin den einschlägigen Hypothekenbrief."
      (documentDemandRules ownerCase due letterDemand),
    demo "1144-SUFFICIENT-CONCURRENT-OFFER" "Die Eigentümerin bietet die rechtlich vollständige Gegenleistung zur gleichzeitigen Übergabe des Hypothekenbriefs an. Tatsächliche Bewirkung ist eine eigene Frage."
      (documentDemandRules ownerCase due simultaneousOffer),
    demo "1144-DOCUMENT-NECESSARY-FOR-REGISTER" "Die Eigentümerin verlangt die zur bezeichneten Löschung erforderliche Urkunde gegen volle Befriedigung."
      (documentDemandRules ownerCase due correctionDocs),
    demo "1144-ONLY-PART-OF-DEBT-SETTLED" "Der Antrag auf Aushändigung des Briefs folgt einer bloßen Teilbefriedigung. Ein vollständiges Gegenangebot ist nicht belegt."
      (documentDemandRules ownerCase due { letterDemand with ground := .completed paidPart }),
    demo "1145-CORRECTION-AFTER-PARTIAL-PAYMENT" "Nach Teilbefriedigung der Hauptforderung werden Vermerk und Vorlage zur Grundbuchberichtigung beim zuständigen Amt geprüft."
      (partialDocumentationRules ownerCase due paidPart presentation),
    demo "1145-PARTIAL-CERTIFICATE-NOTARY" "Die zuständige Notarin soll für die Eigentümerin einen Teilhypothekenbrief herstellen. Die geprüfte Zahlung betrifft einen Teil der Hauptforderung."
      (partialDocumentationRules ownerCase due paidPart notaryPresentation),
    demo "1145-LAST-DAY-OF-FOLLOWING-QUARTER" "Gezahlt wird im April. Die bezeichneten Zinsen sind nach Fallprämisse am letzten Tag des nächsten Kalendervierteljahrs fällig."
      (partialDocumentationRules ownerCase due paidPart nextQuarterOnLastDay),
    demo "1145-FIRST-DAY-AFTER-FOLLOWING-QUARTER" "Gezahlt wird im April. Die Zinsen sind am ersten Tag nach Ablauf des folgenden Kalendervierteljahrs fällig."
      (partialDocumentationRules ownerCase due paidPart followingQuarterPassed),
    demo "1145-SETTLEMENT-QUARTER-ANCHOR-OPEN" "Aufrechnungserklärung und rechtlicher Beginn der Aufrechnungslage liegen in verschiedenen Quartalen. Welcher Zeitbezug für § 1145 maßgeblich ist, ist ungeklärt."
      (partialDocumentationRules ownerCase due setoff nextQuarterOnLastDay),
    demo "1145-EARLIER-SETOFF-TIME-QUALIFIED" "Für diesen Fall ist der rechtliche Beginn der Aufrechnungslage im März als maßgeblicher Quartalsanker ausdrücklich belegt."
      (partialDocumentationRules ownerCase due setoff { nextQuarterOnLastDay with quarterAnchor := .legalSetoffTimeIsDecisive }),
    demo "1145-RECOVERY-COSTS-UNDER-1118" "Die Teilbefriedigung betraf nach § 1118 gesicherte Kosten der Rechtsverfolgung."
      (partialDocumentationRules ownerCase due paidPart recoveryCosts),
    demo "1146-OWNER-DEFAULT-AFTER-REMINDER" "Die im dinglichen Verhältnis gegenüber der Grundstückseigentümerin erforderlichen Verzugsmerkmale einschließlich wirksamer Mahnung sind belegt."
      [ownerDelayInterestRule ownerCase ownerDelay],
    demo "1146-OWNER-DEFAULT-CALENDAR-TERM" "Die gegenüber der Eigentümerin fällige Leistung bleibt nach dem rechtlich festgelegten Kalendertag in zu vertretender Weise aus. Eine gesonderte Mahnung ist für diesen Weg nicht erforderlich."
      [ownerDelayInterestRule ownerCase ownerDelayByCalendar],
    demo "1146-ONLY-PERSONAL-DEBTOR-IN-DEFAULT" "Die Verzugsakte betrifft unmittelbar nur die persönliche Schuldnerin, die eine andere Person als die Grundstückseigentümerin ist."
      [ownerDelayInterestRule ownerCase { ownerDelay with analogue := { defaultReview with debtor := ownerCase.personalDebtor } }],
    demo "1146-REMINDER-DOCUMENT-BAR" "Die maßgebliche Mahnung erweist sich nach der Vorprüfung wegen fehlender Urkundenvorlage und rechtzeitiger Zurückweisung als unwirksam."
      [ownerDelayInterestRule ownerCase { ownerDelay with noBarUnder1160 := .no }]]

end GermanLegalLean.BGB.MortgageOwnerSatisfaction
