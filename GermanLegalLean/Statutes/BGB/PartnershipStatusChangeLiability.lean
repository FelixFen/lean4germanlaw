import GermanLegalLean.Statutes.BGB.PartnershipStatusChange
import GermanLegalLean.Statutes.BGB.MortgageEstablishmentAndScope

namespace GermanLegalLean.BGB.PartnershipStatusChangeLiability

open PartnershipFormationAndSeat (Ref)
open PartnershipStatusChange (Key Form NewEntry Procedure Stage)
open PaidBusinessManagement (chronology fact gap ordered)
open PerformanceBreach (Occurrence)
open Obligations (Datum)
open MortgageEstablishmentAndScope (Money)

abbrev priorSource := "bgb.707c.5.1.apply-728b-to-debts-founded-at-limited-partner-registration"
abbrev managementSource := "bgb.707c.5.2.management-does-not-displace-transitional-limit"
abbrev limitedSource := "bgb.707c.5.3.limited-partner-liability-remains"

private def selected (d : Datum (Option α)) (source label : String) (f : α → Guard) : Guard :=
  d.checked label [source] fun item => item.elim .bottom f

structure PersonKey where
  statusChange : Key
  partner : String
  deriving BEq, Repr

structure ClaimKey where
  person : PersonKey
  creditor : String
  obligation : String
  deriving BEq, Repr

structure MembershipChange where
  key : PersonKey
  operativeTransition : Occurrence
  identityOfCompanyAndContinuingMembership : Evidence := .unknown
  wasPersonallyLiableMemberImmediatelyBefore : Evidence := .unknown
  becameLimitedPartnerThroughThisChange : Evidence := .unknown
  deriving Repr

structure PartnerEntry where
  key : PersonKey
  stage : Stage
  companyNumber : String
  personEnteredAsLimitedPartner : Evidence := .unknown
  afterMembershipChangeAtSharedTime : Evidence := .unknown
  afterCompanyEntryAtSharedTime : Evidence := .unknown
  deriving Repr

structure PartnerReview where
  procedure : Procedure
  change : MembershipChange
  entry : PartnerEntry
  deriving Repr

def PartnerReview.memberCurrentlyRecorded (p : PartnerReview) : Guard :=
  let m := p.procedure.matter
  let key := p.entry.key
  .all [p.procedure.completed,
    .check "Der fortgesetzte Rechtsträger ist als Kommanditgesellschaft im Handelsregister eingetragen"
      (m.continuingForm == .limitedCommercial && m.key.destination.register == .commercial),
    .check "Der bezeichnete Gesellschafter ist derselben Gesellschaft, Mitgliedschaft und Statuswechselakte zugeordnet"
      (key.statusChange == m.key && key == p.change.key && !key.partner.isEmpty),
    p.change.operativeTransition.observed m.asOf "Änderung gerade dieser Gesellschafterstellung" [priorSource],
    m.company.formation.existsAt p.change.operativeTransition.atTime,
    fact priorSource "Die dokumentierte Mitgliedschaft geht im konkreten Statuswechsel in die Stellung als Kommanditist über"
      p.change.identityOfCompanyAndContinuingMembership,
    fact priorSource "Die bezeichnete Person wurde rechtlich im selben Vorgang Kommanditist"
      p.change.becameLimitedPartnerThroughThisChange,
    p.entry.stage.confirmed m m.destination priorSource "Persönliche Eintragung als Kommanditist im Handelsregister",
    fact priorSource "Die Handelsregistereintragung bezeichnet gerade diese Person als Kommanditisten"
      p.entry.personEnteredAsLimitedPartner,
    chronology priorSource [p.change.operativeTransition,p.entry.stage.act],
    PartnershipFormationAndSeat.followsOrSameEvent priorSource "Persönliche Eintragung erfolgt beim rechtlichen Rollenwechsel oder danach"
      p.change.operativeTransition p.entry.stage.act p.entry.afterMembershipChangeAtSharedTime,
    selected p.procedure.entered priorSource "Handelsregisterakte der identischen Gesellschaft" fun company => .all [
      .check "Persönliche Eintragung gehört unter derselben Registernummer zu dieser KG" (p.entry.companyNumber == company.registration.number),
      PartnershipFormationAndSeat.followsOrSameEvent priorSource "Persönliche Eintragung erfolgt bei der Eintragung der KG oder danach"
        company.registration.entered p.entry.stage.act p.entry.afterCompanyEntryAtSharedTime]]

inductive PriorLiabilityBasis where
  | personallyLiableWithoutSeparatePublication (verified : Evidence)
  | limitedRoleNotYetOpposableUnderSection15Hgb (verified : Evidence)
  | unknown | disputed
  deriving Repr

def PriorLiabilityBasis.established (b : PriorLiabilityBasis) : Guard :=
  match b with
  | .personallyLiableWithoutSeparatePublication e =>
    fact priorSource "Bisherige persönliche Haftung gegenüber diesem Gläubiger für diese Verbindlichkeit ist bestätigt" e
  | .limitedRoleNotYetOpposableUnderSection15Hgb e =>
    fact priorSource "Die noch nicht wirksam publik gemachte Haftungsbeschränkung kann diesem Gläubiger für diese konkrete Forderung nicht entgegengehalten werden" e
  | .unknown => gap priorSource "Konkrete frühere persönliche Haftung gegenüber diesem Gläubiger"
  | .disputed => fact priorSource "Konkrete frühere persönliche Haftung ist streitig" .disputed

structure BreachReview where
  dutyBreach : Occurrence
  isCauseOfThisIdentifiedClaim : Evidence := .unknown
  legallyRelevantAnalogyBoundaryIsTheMembershipChange : Evidence := .unknown
  alreadyBeforeChangeAtSharedTime : Evidence := .unknown
  deriving Repr

inductive ClaimKind where
  | ordinary | publicLaw | damages (breach : BreachReview) | unknown | disputed
  deriving Repr

structure Debt where
  key : ClaimKey
  created : Occurrence
  kind : ClaimKind
  incurredLegallyByThisCompany : Evidence := .unknown
  existedByPartnerEntryAtSharedTime : Evidence := .unknown
  priorPersonalLiability : PriorLiabilityBasis := .unknown
  deriving Repr

def Debt.identified (d : Debt) (p : PartnerReview) (source : String) : Guard :=
  let formation := p.procedure.matter.company.formation
  .all [
  .check "Konkrete Gesellschaftsverbindlichkeit, Gläubiger und betroffene Person sind genau derselben Akte zugeordnet"
    (d.key.person == p.entry.key && !d.key.obligation.isEmpty && !d.key.creditor.isEmpty && !d.created.name.isEmpty),
  d.created.observed p.procedure.matter.asOf "Begründung der konkret zugeordneten Gesellschaftsverbindlichkeit" [source],
  chronology source [formation.founded,d.created,p.entry.stage.act],
  (if d.incurredLegallyByThisCompany == .yes && d.created.established == .yes && formation.founded.established == .yes &&
      d.created.atTime < formation.founded.atTime then
    fact source "Die als eigene Verbindlichkeit dieser Gesellschaft belegte Begründung liegt vor ihrem wirksamen Gesellschaftsvertrag" .disputed
  else formation.existsAt d.created.atTime),
  fact source "Die Verbindlichkeit wurde rechtlich gerade durch diese Gesellschaft begründet" d.incurredLegallyByThisCompany]

def Debt.preExisting (d : Debt) (p : PartnerReview) : Guard := .all [d.identified p priorSource,
  ordered priorSource "Die Verbindlichkeit war bei der persönlichen Handelsregistereintragung bereits begründet"
    d.created p.entry.stage.act d.existedByPartnerEntryAtSharedTime,
  fact priorSource "Der Gesellschafter haftete vor dem konkreten Rollenwechsel persönlich"
    p.change.wasPersonallyLiableMemberImmediatelyBefore,
  d.priorPersonalLiability.established]

def Debt.breachCondition (d : Debt) (p : PartnerReview) : Guard :=
  match d.kind with
  | .ordinary | .publicLaw => .top
  | .damages review => .all [
    review.dutyBreach.observed p.procedure.matter.asOf "Für den Schadensersatz kausale Pflichtverletzung" [priorSource],
    chronology priorSource [d.created,review.dutyBreach,p.change.operativeTransition,p.entry.stage.act],
    fact priorSource "Die Pflichtverletzung begründet genau diese konkrete Schadensersatzverbindlichkeit" review.isCauseOfThisIdentifiedClaim,
    fact priorSource "Für die konkrete Analogie ist der tatsächliche Mitgliedschaftswechsel als Vergleichsstichtag des Pflichtverstoßes rechtlich bestätigt"
      review.legallyRelevantAnalogyBoundaryIsTheMembershipChange,
    ordered priorSource "Pflichtverletzung lag vor dem für die Analogie maßgeblichen Rollenwechsel"
      review.dutyBreach p.change.operativeTransition review.alreadyBeforeChangeAtSharedTime]
  | .unknown => gap priorSource "Rechtsnatur der Verbindlichkeit für den gesetzlichen Schadensersatzvorbehalt"
  | .disputed => fact priorSource "Rechtsnatur der Verbindlichkeit ist streitig" .disputed

structure Awareness where
  forClaim : ClaimKey
  knowledge : Occurrence
  creditorKnewActualChange : Evidence := .unknown
  alreadyEffectiveAtSharedTime : Evidence := .unknown
  noEarlierKnowledge : Evidence := .unknown
  deriving Repr

inductive Adjustment where
  | proceedings204 | forceMajeure206 | representation210 | estate211 | renewed212
  deriving BEq, Repr

structure Clock where
  forClaim : ClaimKey
  startEvent : String
  startedAt : Tick
  ordinaryFirstExcluded : Tick
  actualFirstExcluded : Tick
  adjustments : List Adjustment := []
  ordinaryFiveYearEndLegallyDetermined : Evidence := .unknown
  fullLegalReviewOfAdjustmentsAndBoundary : Evidence := .unknown
  deriving Repr

structure DueDate where
  forClaim : ClaimKey
  dueAt : Tick
  legallyDueOnThisDate : Evidence := .unknown
  deriving Repr

inductive PreservationKind where
  | finalDetermination | enforceableSettlementOrInstrument | insolvencyDetermination
  | enforcementPerformed | enforcementRequested | publicAssessment | writtenAcknowledgment
  deriving Repr

structure Preservation where
  forClaim : ClaimKey
  kind : PreservationKind
  act : Occurrence
  effectForIdentifiedClaimAndPartner : Evidence := .unknown
  deriving Repr

structure ClosedHistory where
  forClaim : ClaimKey
  reviewedThrough : Tick
  allRelevantActsReviewed : Evidence := .unknown
  deriving Repr

structure DeadlineReview where
  awareness : Datum (Option Awareness) := .unknown
  dueDate : Datum DueDate := .unknown
  clock : Datum Clock := .unknown
  protection : List Preservation := []
  history : Datum ClosedHistory := .unknown
  deriving Repr

def DeadlineReview.withStart (r : DeadlineReview) (d : Debt) (p : PartnerReview) (f : Occurrence → Guard) : Guard :=
  let register := p.entry.stage.act
  let change := p.change.operativeTransition
  match r.awareness with
  | .unknown =>
    if register.name == change.name && !register.name.isEmpty && register.atTime == change.atTime &&
        register.established == .yes && change.established == .yes then
      .all [.check "Wirksamer Rollenwechsel und persönliche Eintragung sind ein einziger tatsächlicher Vorgang. Kenntnis des wirksamen Wechsels kann diesem Eintrag nicht vorausgehen" true,
        f register]
    else gap priorSource "Protokollierte Kenntnis des Gläubigers vom wirksamen Wechsel ist zeitlich nicht geklärt"
  | _ => r.awareness.checked "Protokollierte Kenntnis dieses Gläubigers vom wirksamen Wechsel" [priorSource] fun observation =>
    match observation with
    | none => f register
    | some awareness => .all [
      .check "Kenntnis betrifft den rechtlich wirksamen Wechsel dieses persönlich haftenden Gesellschafters für dieselbe Schuld"
        (awareness.forClaim == d.key && !awareness.knowledge.name.isEmpty),
      awareness.knowledge.observed p.procedure.matter.asOf "Tatsächliche Kenntnis des maßgeblichen Gläubigers" [priorSource],
      fact priorSource "Der konkrete Gläubiger wusste von der wirksamen Änderung seiner Haftungslage" awareness.creditorKnewActualChange,
      fact priorSource "Frühere Kenntnis desselben Gläubigers für diese Haftung ist nach Prüfung ausgeschlossen" awareness.noEarlierKnowledge,
      (if awareness.creditorKnewActualChange == .yes && awareness.knowledge.established == .yes &&
          change.established == .yes && awareness.knowledge.atTime < change.atTime then
        fact priorSource "Festgestellte Kenntnis des bereits wirksamen Wechsels ist früher als der bestätigte Rollenwechsel datiert" .disputed
      else ordered priorSource "Tatsächliche Kenntnis setzt den wirksamen Mitgliedschaftswechsel voraus"
        change awareness.knowledge awareness.alreadyEffectiveAtSharedTime),
      chronology priorSource [register,awareness.knowledge],
      f (if awareness.knowledge.atTime < register.atTime then awareness.knowledge else register)]

def Clock.qualified (c : Clock) (d : Debt) (start : Occurrence) : Guard := .all [
  .check "Berechnung betrifft genau die Forderung und ihr Fristanlaufereignis"
    (c.forClaim == d.key && c.startEvent == start.name && c.startedAt == start.atTime),
  .check "Fristansatz beginnt vor dem gesetzlichen Ende und Hemmung beziehungsweise Anpassung verschiebt es nicht nach vorne"
    (c.startedAt < c.ordinaryFirstExcluded &&
      (if c.adjustments.isEmpty then c.actualFirstExcluded == c.ordinaryFirstExcluded
       else c.ordinaryFirstExcluded ≤ c.actualFirstExcluded)),
  fact priorSource "Der gewöhnliche Fünfjahreszeitraum ist als rechtlicher Fristwert bestimmt"
    c.ordinaryFiveYearEndLegallyDetermined,
  fact priorSource "Die Auswirkungen von §§ 204, 206, 210, 211 und 212 Abs. 2 und 3 BGB auf diese Frist sind vollständig geklärt"
    c.fullLegalReviewOfAdjustmentsAndBoundary]

def DueDate.timely (date : DueDate) (d : Debt) (c : Clock) : Guard := .all [
  .check "Fälligkeit wurde für dieselbe konkrete Gesellschaftsverbindlichkeit geprüft" (date.forClaim == d.key),
  fact priorSource "Fälligkeit für genau diese konkrete Verbindlichkeit ist rechtlich datiert" date.legallyDueOnThisDate,
  if date.legallyDueOnThisDate == .yes && d.created.established == .yes && date.dueAt < d.created.atTime then
    fact priorSource "Die bestätigte Fälligkeit liegt vor der positiv datierten Begründung derselben Verbindlichkeit" .disputed
  else .check "Fälligkeit tritt vor dem rechtlich geprüften Fristablauf ein" (date.dueAt < c.actualFirstExcluded)]

def Preservation.effectiveFor (action : Preservation) (d : Debt) (p : PartnerReview) (c : Clock) : Guard := .all [
  .check "Feststellung, Vollstreckung, Verwaltungsakt oder Anerkenntnis betrifft gerade den Anspruch gegen diesen Gesellschafter"
    (action.forClaim == d.key && !action.act.name.isEmpty),
  action.act.observed p.procedure.matter.asOf "Maßgeblicher Feststellungs-, Vollstreckungs- oder Anerkenntnisvorgang" [priorSource],
  .check "Sicherungsereignis liegt vor dem rechtlich bestimmten Fristablauf und zeitlich nach Begründung der Schuld"
    (d.created.atTime ≤ action.act.atTime && action.act.atTime < c.actualFirstExcluded),
  chronology priorSource [action.act,d.created,p.entry.stage.act],
  fact priorSource "Die gewählte Feststellungs-, Vollstreckungs- oder Anerkenntnisform ist anspruchsbezogen rechtlich verifiziert"
    action.effectForIdentifiedClaimAndPartner,
  match action.kind with
  | .publicAssessment => match d.kind with
    | .publicLaw => .top
    | .ordinary | .damages _ => .bottom
    | .unknown => gap priorSource "Öffentlich-rechtliche Verbindlichkeit als Grundlage des Verwaltungsakts"
    | .disputed => fact priorSource "Öffentlich-rechtliche Art der durch Verwaltungsakt erfassten Schuld ist streitig" .disputed
  | _ => .top]

def DeadlineReview.preserved (r : DeadlineReview) (d : Debt) (p : PartnerReview) (c : Clock) : Guard :=
  let closed := r.history.checked "Vollständigkeit der gesichteten fristwahrenden Vorgänge zum maßgeblichen Zeitpunkt" [priorSource]
    fun history =>
      if history.forClaim == d.key && c.actualFirstExcluded ≤ history.reviewedThrough && history.reviewedThrough ≤ p.procedure.matter.asOf then
        match history.allRelevantActsReviewed with
        | .yes => .bottom
        | .disputed => fact priorSource "Vollständigkeit der geprüften Sicherungsakte ist streitig" .disputed
        | _ => gap priorSource "Der Aktenbestand erlaubt keine Aussage über das Fehlen weiterer Sicherungsvorgänge"
      else gap priorSource "Eine negative Aussage setzt einen vollständigen Aktenbestand bis zum tatsächlichen Fristende voraus"
  .all [chronology priorSource (r.protection.filter (·.forClaim == d.key) |>.map (·.act)),
    .any ((r.protection.map (·.effectiveFor d p c)) ++ [closed])]

inductive ManagementLocation where
  | withinThisCompany
  | withinMemberEnterprise (enterprise : Ref) (properlyParticipatesAsPartner : Evidence)
  | unrelated | unknown | disputed
  deriving Repr

structure Management where
  key : PersonKey
  takesPlace : Occurrence
  context : ManagementLocation
  actuallyManagesInThatCapacity : Evidence := .unknown
  deriving Repr

def Management.confirmed (m : Management) (p : PartnerReview) : Guard := .all [
  .check "Geschäftsführende Person ist gerade derselbe eingetragene Kommanditist" (m.key == p.entry.key && !m.takesPlace.name.isEmpty),
  m.takesPlace.observed p.procedure.matter.asOf "Konkrete geschäftsführende Tätigkeit" [managementSource],
  chronology managementSource [m.takesPlace,p.change.operativeTransition,p.entry.stage.act],
  .check "Die Geschäftsführung findet in der konkret geprüften neuen Stellung statt"
    (p.change.operativeTransition.atTime ≤ m.takesPlace.atTime),
  fact managementSource "Diese Person ist gerade in der bezeichneten Rolle tatsächlich geschäftsführend tätig" m.actuallyManagesInThatCapacity,
  match m.context with
  | .withinThisCompany => .top
  | .withinMemberEnterprise enterprise e => .all [enterprise.identified,
    .check "Unternehmen und am Statuswechsel beteiligte Gesellschaft sind gesondert bestimmt"
      (enterprise != p.entry.key.statusChange.company),
    fact managementSource "Das bezeichnete Unternehmen gehört im ausgewerteten Zeitpunkt gerade als Gesellschafter dieser Gesellschaft an" e]
  | .unrelated => .bottom
  | .unknown => gap managementSource "Gesellschaftsbezug der tatsächlich ausgeübten Geschäftsführung"
  | .disputed => fact managementSource "Gesellschaftsbezug der Geschäftsführung ist streitig" .disputed]

structure LimitedExposure where
  claim : ClaimKey
  partnerEntry : String
  assessedAt : Tick
  registeredLiabilitySum : Money
  legallyCreditablePaidContribution : Money
  unpaidDebtBalance : Money
  registeredAmountEstablished : Evidence := .unknown
  creditAndRestitutionLegallyAssessed : Evidence := .unknown
  enforceableBalanceLegallyAssessed : Evidence := .unknown
  deriving Repr

def LimitedExposure.qualified (x : LimitedExposure) (d : Debt) (p : PartnerReview) : Guard := .all [
  p.memberCurrentlyRecorded,d.identified p limitedSource,
  .check "Rechnung betrifft denselben Gläubigeranspruch, denselben Eintrag und denselben Bewertungszeitpunkt"
    (x.claim == d.key && x.partnerEntry == p.entry.stage.act.name && x.assessedAt == p.procedure.matter.asOf),
  .check "Haftsumme, rechtlich anzurechnende Einlage und offener Saldo verwenden dieselbe Rechnungseinheit"
    (!x.registeredLiabilitySum.currencyUnit.isEmpty && x.registeredLiabilitySum.currencyUnit == x.legallyCreditablePaidContribution.currencyUnit &&
      x.registeredLiabilitySum.currencyUnit == x.unpaidDebtBalance.currencyUnit),
  fact limitedSource "Haftsumme aus genau diesem konkreten Handelsregistereintrag ist belegt" x.registeredAmountEstablished,
  fact limitedSource "Anrechenbare Einlage wurde einschließlich möglicher Rückgewähr rechtlich bestimmt" x.creditAndRestitutionLegallyAssessed,
  fact limitedSource "Noch offene konkret zugeordnete Gesellschaftsverbindlichkeit ist beziffert" x.enforceableBalanceLegallyAssessed]

def LimitedExposure.cap (x : LimitedExposure) : Nat :=
  min x.unpaidDebtBalance.units (x.registeredLiabilitySum.units - x.legallyCreditablePaidContribution.units)

structure Assessment where
  partner : PartnerReview
  debt : Debt
  period : DeadlineReview := {}
  management : Datum (Option Management) := .unknown
  exposure : Datum (Option LimitedExposure) := .unknown
  deriving Repr

def Assessment.applicable (a : Assessment) : Guard := .all [a.partner.memberCurrentlyRecorded,
  a.debt.preExisting a.partner]

def Assessment.continuingPriorLiability (a : Assessment) : Guard := .all [a.applicable,a.debt.breachCondition a.partner,
  a.period.withStart a.debt a.partner fun initial =>
    a.period.clock.checked "Für diese Verbindlichkeit geltender Fristbeginn und Endpunkt einschließlich gesetzlicher Anpassungen" [priorSource]
      fun clock => .all [clock.qualified a.debt initial,
        a.period.dueDate.checked "Rechtlicher Fälligkeitszeitpunkt für dieselbe Verbindlichkeit" [priorSource] (·.timely a.debt clock),
        a.period.preserved a.debt a.partner clock]]

def Assessment.includesManagement (a : Assessment) : Guard := .all [a.applicable,
  selected a.management managementSource "Tatsächlich geschäftsführende Tätigkeit" (·.confirmed a.partner)]

def Assessment.independentLimitedRole (a : Assessment) : Guard := .all [
  a.partner.memberCurrentlyRecorded,a.debt.identified a.partner limitedSource]

def Assessment.liabilityCap (a : Assessment) : Option Money := do
  let x ← a.exposure.value?.join
  if (x.qualified a.debt a.partner).established then some ⟨x.cap,x.registeredLiabilitySum.currencyUnit⟩ else none

theorem Assessment.amount_requires_independent_claim_and_matching_personal_entry (a : Assessment)
    (x : LimitedExposure) (found : a.exposure = .found (some x)) (amount : Money)
    (calculated : a.liabilityCap = some amount) : (x.qualified a.debt a.partner).Holds true := by
  apply (Guard.established_iff _ _).mp
  cases qualification : (x.qualified a.debt a.partner).established with
  | false => simp [Assessment.liabilityCap, found, Datum.value?, qualification] at calculated
  | true => rfl

end GermanLegalLean.BGB.PartnershipStatusChangeLiability
