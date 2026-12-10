import GermanLegalLean.Statutes.BGB.PartnershipExitAccounting
import GermanLegalLean.Statutes.BGB.PartnershipStatusChangeLiability

namespace GermanLegalLean.BGB.PartnershipSubsequentLiability

open PartnershipExitAccounting (AccountKey SettlementParty)
open PartnershipMemberExit (Review)
open PartnershipMembershipTermination (MemberKey)
open PartnershipPartnerLiability (ClaimKey Matter Debt Exposure)
open PartnershipFormationAndSeat (Registration)
open PaidBusinessManagement (fact gap ordered chronology)
open PerformanceBreach (Occurrence)
open MortgageEstablishmentAndScope (Money)
open Obligations (Datum)

abbrev debtSource := "bgb.728b.1.1.continued-liability-for-existing-debt-due-within-five-years"
abbrev determinationSource := "bgb.728b.1.1.determination-under-section-197-1-3-to-5"
abbrev enforcementSource := "bgb.728b.1.1.requested-or-performed-judicial-or-official-enforcement"
abbrev publicSource := "bgb.728b.1.1.administrative-act-sufficient-for-public-law-debt"
abbrev damageSource := "bgb.728b.1.2.causative-duty-breach-before-departure"
abbrev startSource := "bgb.728b.1.3.knowledge-or-registration-starts-the-period"
abbrev adjustmentSource := "bgb.728b.1.4.corresponding-application-of-specified-limitation-rules"
abbrev acknowledgmentSource := "bgb.728b.2.1.written-acknowledgment-replaces-determination-in-that-extent"

structure FormerClaimKey where
  account : AccountKey
  debt : ClaimKey
  deriving BEq, Repr

inductive LiabilityPortion where
  | entire
  | amountPart (identity : String) (value : Money)
  deriving BEq, Repr

def LiabilityPortion.description : LiabilityPortion → String
  | .entire => "geprüfter Gesamtanspruch"
  | .amountPart label amount => s!"{label} · {amount.units} {amount.currencyUnit}"

def LiabilityPortion.isValid : LiabilityPortion → Bool
  | .entire => true
  | .amountPart label amount => !label.isEmpty && amount.positive

def LiabilityPortion.covers (a b : LiabilityPortion) : Bool :=
  a.isValid && b.isValid && match a,b with
    | .entire,_ => true
    | .amountPart name amount,.amountPart queriedName queriedAmount =>
      name == queriedName && amount.currencyUnit == queriedAmount.currencyUnit && queriedAmount.units ≤ amount.units
    | .amountPart ..,.entire => false

structure DamageCondition where
  claim : FormerClaimKey
  breach : Occurrence
  duty : String
  breachOfLegalOrContractualDuty : Evidence := .unknown
  causedThisClaim : Evidence := .unknown
  alreadyOccurredAtSharedMarker : Evidence := .unknown
  deriving Repr

inductive DebtNature where
  | ordinary
  | publicLaw
  | damages (observation : DamageCondition)
  | publicDamages (observation : DamageCondition)
  | unknown | disputed
  deriving Repr

structure PriorPersonalScope where
  exposure : Exposure
  provenAt : Tick
  stillPersonallyOwedInPreciselyThisExtent : Evidence := .unknown
  existedAtDepartureSharedMarker : Evidence := .unknown
  deriving Repr

structure RegisteredDeparture where
  claim : FormerClaimKey
  sourceRegister : Registration
  newEntry : Occurrence
  sameRegisterCourtAndNumber : Evidence := .unknown
  publishesThisPreciselyIdentifiedDeparture : Evidence := .unknown
  firstEffectiveDepartureEntry : Evidence := .unknown
  afterDepartureAtSharedMarker : Evidence := .unknown
  deriving Repr

inductive Publication where
  | registered (proof : RegisteredDeparture)
  | absentThrough (key : FormerClaimKey) (through : Tick) (registerHistoryExcludesEarlierPublication : Evidence)
  | unknown | disputed
  deriving Repr

inductive Passage where
  | ordinary (exit : Review) (prior : PriorPersonalScope) (publication : Publication) (postExit : SettlementParty)
  | statusChange (partner : PartnershipStatusChangeLiability.PartnerReview)
      (legacyDebt : PartnershipStatusChangeLiability.Debt)
      (affectedEpisode : MemberKey)
      (liabilityForTheSameConcreteExtent : Evidence)
  deriving Repr

def Passage.sources (p : Passage) (primary : String) : List String :=
  match p with
  | .ordinary _ _ _ postExit => postExit.sources primary
  | .statusChange .. => [primary,PartnershipStatusChangeLiability.priorSource]

def Passage.withBoundary (p : Passage) (key : FormerClaimKey) (d : Debt) (m : Matter)
    (next : Occurrence → Occurrence → Guard) : Guard :=
  let a := key.account
  let s := debtSource
  match p with
  | .ordinary exit prior _ postExit =>
    .all [
      postExit.assigned a exit m .continuingLiability key.debt.subject s,
      .check "Gesellschafter, persönliche Haftungsakte, Forderung und konkret geprüfter Umfang bezeichnen denselben Anspruch"
        (prior.exposure.party == a.membership.member && prior.exposure.debt.key == d.key &&
          prior.exposure.debt.created.name == d.created.name && prior.exposure.debt.created.atTime == d.created.atTime),
      (if prior.provenAt == a.departureTime then
        fact s "Die konkrete persönliche Haftung bestand bei gleicher Zeitmarke unmittelbar vor dem Ausscheiden"
          prior.existedAtDepartureSharedMarker
      else .check "Die konkret belegte persönliche Haftung bestand vor dem Ausscheiden" (prior.provenAt < a.departureTime)),
      prior.exposure.at m prior.provenAt,
      fact s "Die persönliche Haftung für genau diesen geltend gemachten Umfang besteht, vorbehaltlich der hier geprüften Nachhaftungsgrenze"
        prior.stillPersonallyOwedInPreciselyThisExtent,
      exit.cause.endpoint m fun atTime => next atTime atTime]
  | .statusChange p proved k scope =>
    let analogy := PartnershipStatusChangeLiability.priorSource
    .all [
      .check "Analoger §-707c-Weg bezieht sich auf genau denselben fortgeführten Rechtsträger, Rollenwechsel, die konkrete Mitgliedschaft und denselben Anspruch"
        (k == a.membership && p.entry.key.partner == a.membership.member &&
          p.entry.key.statusChange.company == a.membership.society &&
          p.change.operativeTransition.name == a.departed &&
          p.change.operativeTransition.atTime == a.departureTime && p.procedure.matter.asOf == m.asOf &&
          proved.key.person == p.entry.key && proved.key.creditor == key.debt.creditor &&
          proved.key.obligation == key.debt.obligation && proved.created.name == d.created.name &&
          proved.created.atTime == d.created.atTime),
      p.memberCurrentlyRecorded,
      proved.preExisting p,
      fact analogy "Die konkret abgegrenzte noch offene persönliche Vorhaftung im Übergangszeitraum ist für denselben Leistungsumfang bestätigt" scope,
      next p.change.operativeTransition p.entry.stage.act]

structure KnowledgeRecord where
  claim : FormerClaimKey
  knownAt : Occurrence
  creditorKnewThisEffectiveChange : Evidence := .unknown
  noEarlierKnowledgeByThisCreditor : Evidence := .unknown
  whenSameMarkerTheChangeHadAlreadyTakenEffect : Evidence := .unknown
  deriving Repr

inductive ActualKnowledge where
  | first (record : KnowledgeRecord)
  | absentThrough (claim : FormerClaimKey) (through : Tick) (historyConfirmsNoEarlierKnowledge : Evidence)
  | unknown | disputed
  deriving Repr

def KnowledgeRecord.confirmed (a : KnowledgeRecord) (k : FormerClaimKey) (m : Matter) (operative : Occurrence) : Guard :=
  let s := startSource
  .all [
    .check "Kenntniserlangung bezieht sich auf diesen Gläubiger und genau den wirksamen Mitgliedschaftsvorgang"
      (a.claim == k && !a.knownAt.name.isEmpty),
    a.knownAt.observed m.asOf "Festgestellte Kenntnis des genau bezeichneten Gläubigers" [s],
    fact s "Dieser Gläubiger kannte das tatsächlich wirksame Ausscheiden beziehungsweise die geprüfte Rollenänderung"
      a.creditorKnewThisEffectiveChange,
    fact s "Früheres Wissen dieses Gläubigers ist für diesen konkret bezeichneten Vorgang ausgeschlossen" a.noEarlierKnowledgeByThisCreditor,
    (if a.creditorKnewThisEffectiveChange == .yes && a.knownAt.established == .yes &&
        operative.established == .yes && a.knownAt.atTime < operative.atTime then
      fact s "Die behauptete Kenntnis des vollzogenen Vorgangs liegt vor seinem feststehenden Eintritt" .disputed
    else ordered s "Kenntnis des tatsächlich eingetretenen Vorgangs setzt dessen Eintritt voraus"
        operative a.knownAt a.whenSameMarkerTheChangeHadAlreadyTakenEffect)]

def RegisteredDeparture.confirmed (a : RegisteredDeparture) (k : FormerClaimKey) (m : Matter)
    (operative : Occurrence) : Guard :=
  let s := startSource
  .all [
    .check "Veröffentlichung betrifft genau den hier beurteilten Austritt dieser Mitgliedschaft"
      (a.claim == k && !a.newEntry.name.isEmpty),
    a.sourceRegister.identified m.company.formation .society s,
    ordered s "Die neu eingetragene Änderung setzt die Eintragung des Rechtsträgers in dieses Register voraus"
      a.sourceRegister.entered a.newEntry .unknown,
    a.newEntry.observed m.asOf "Ausscheiden ist im Gesellschaftsregister tatsächlich wirksam eingetragen" [s],
    fact s "Beide Registerereignisse betreffen dasselbe Gesellschaftsregister, Gericht und dieselbe Registernummer" a.sameRegisterCourtAndNumber,
    fact s "Eintragung bezeichnet genau diese Person und den ausgewerteten wirksamen Austritt"
      a.publishesThisPreciselyIdentifiedDeparture,
    fact s "Die Akte benennt die erste wirksame Eintragung dieses tatsächlichen Ausscheidens" a.firstEffectiveDepartureEntry,
    PartnershipFormationAndSeat.followsOrSameEvent s "Eintragung betrifft einen tatsächlich erfolgten Austritt"
      operative a.newEntry a.afterDepartureAtSharedMarker,
    chronology s [operative,a.newEntry,a.sourceRegister.entered]]

private def closure (atTime : Tick) (target : FormerClaimKey) (checked : FormerClaimKey) (through : Tick)
    (asOf : Tick) (what : String) (e : Evidence) : Guard :=
  if target != checked || through < atTime || asOf < through then
    gap startSource "Ein anderer Anspruch oder eine nur teilweise geprüfte Ereignisgeschichte lässt einen früheren maßgeblichen Fristanlauf offen"
  else fact startSource what (if e == .no then .unknown else e)

private def firstOf (key : FormerClaimKey) (m : Matter) (operative published : Occurrence)
    (publicationValid : Guard) (knowledge : ActualKnowledge) (next : Occurrence → Guard) : Guard :=
  let s := startSource
  .all [publicationValid,
    match knowledge with
    | .first a => .all [
      a.confirmed key m operative,
      chronology s [operative,published,a.knownAt],
      if a.knownAt.atTime < published.atTime then next a.knownAt
      else if published.atTime < a.knownAt.atTime || published.name == a.knownAt.name then next published
      else gap s "Gleich datierte selbständige Kenntnis und Eintragung sind für den konkreten Fristbeginn rechtlich zuzuordnen"]
    | .absentThrough k t verified => .all [
      closure published.atTime key k t m.asOf "Keine frühere tatsächliche Kenntnis dieses Gläubigers ist bis zum maßgeblichen Eintrag festgestellt" verified,
      next published]
    | .unknown =>
      if published.name == operative.name && published.atTime == operative.atTime then
        next published
      else gap s "Erste Kenntnis genau dieses Gläubigers kann dem bestätigten Eintrag noch vorangegangen sein"
    | .disputed => fact s "Tatsächliche Kenntnis des maßgeblichen Gläubigers ist streitig" .disputed]

def Passage.withStart (p : Passage) (k : FormerClaimKey) (m : Matter) (operative : Occurrence)
    (knowledge : ActualKnowledge) (next : Occurrence → Guard) : Guard :=
  match p with
  | .ordinary _ _ (.registered r) _ =>
    firstOf k m operative r.newEntry (r.confirmed k m operative) knowledge next
  | .ordinary _ _ (.absentThrough scope checked ended) _ =>
    match knowledge with
    | .first a => .all [a.confirmed k m operative,
      closure a.knownAt.atTime k scope checked m.asOf "Ein früherer einschlägiger Gesellschaftsregistereintrag ist ausgeschlossen" ended,
      next a.knownAt]
    | .disputed => fact startSource "Tatsächliche Kenntnis des maßgeblichen Gläubigers ist streitig" .disputed
    | _ => gap startSource "Für den Fristbeginn ist tatsächliche Kenntnis oder wirksame Registereintragung nachgewiesen"
  | .ordinary _ _ .unknown _ => gap startSource "Wirksame Eintragung des konkreten Ausscheidens und ihr möglicher zeitlicher Vorrang sind zu klären"
  | .ordinary _ _ .disputed _ => fact startSource "Publikation des konkret beurteilten Ausscheidens im Gesellschaftsregister ist streitig" .disputed
  | .statusChange p .. =>
    firstOf k m operative p.entry.stage.act p.memberCurrentlyRecorded knowledge next

inductive AdjustmentKind where
  | proceedings204 | forceMajeure206 | representation210 | estate211 | ineffectiveRestart212IIorIII
  deriving BEq, Repr

def AdjustmentKind.text : AdjustmentKind → String
  | .proceedings204 => "§ 204 BGB"
  | .forceMajeure206 => "§ 206 BGB"
  | .representation210 => "§ 210 BGB"
  | .estate211 => "§ 211 BGB"
  | .ineffectiveRestart212IIorIII => "§ 212 Abs. 2 oder 3 BGB"

structure PeriodAdjustment where
  claim : FormerClaimKey
  sourceEvent : String
  legalKind : AdjustmentKind
  appliesWithThisConcretelyReviewedTemporalEffect : Evidence := .unknown
  deriving Repr

structure Clock where
  claim : FormerClaimKey
  startEvent : String
  startTime : Tick
  usualFirstExcluded : Tick
  actualFirstExcluded : Tick
  usualFiveYearsLegallyDated : Evidence := .unknown
  adjustments : List PeriodAdjustment
  fullCorrespondingAdjustmentReview : Evidence := .unknown
  deriving Repr

def Clock.bound (c : Clock) (target : FormerClaimKey) (start : Occurrence) : Guard := .all [
  .check "Kontrollierte Fünfjahresgrenze hängt an genau diesem Gläubigeranspruch und dem ausgewerteten Fristbeginn"
    (c.claim == target && c.startEvent == start.name && c.startTime == start.atTime && start.atTime < c.usualFirstExcluded),
  fact debtSource "Die gewöhnliche Fünfjahresgrenze wurde für diesen tatsächlichen Start rechtlich bestimmt"
    c.usualFiveYearsLegallyDated,
  .check "Die tatsächliche Grenze ist mit überprüften Anpassungen konsistent und liegt frühestens am gewöhnlichen Fristende"
    (if c.adjustments.isEmpty then c.usualFirstExcluded == c.actualFirstExcluded
     else c.usualFirstExcluded ≤ c.actualFirstExcluded),
  .all (c.adjustments.map fun each => .all [
    .check "Beurteilte Anpassung identifiziert einen Rechtsvorgang für genau diesen Anspruch"
      (each.claim == target && !each.sourceEvent.isEmpty),
    fact adjustmentSource ("Konkrete entsprechende Fristauswirkung des " ++ each.legalKind.text ++ " ist rechtlich geprüft")
      each.appliesWithThisConcretelyReviewedTemporalEffect]),
  fact adjustmentSource "Vollständige Wirkung der §§ 204, 206, 210, 211 und 212 Abs. 2, 3 auf genau diese Frist ist rechtlich geklärt"
    c.fullCorrespondingAdjustmentReview]

structure DueDate where
  claim : FormerClaimKey
  whenDue : Tick
  legallyDueOnThisDate : Evidence := .unknown
  deriving Repr

def DueDate.timely (r : DueDate) (k : FormerClaimKey) (d : Debt) (m : Matter) (c : Clock) : Guard := .all [
  .check "Fälligkeit ist genau zum konkret geprüften Anspruch bestimmt" (r.claim == k),
  fact debtSource "Fälligkeitsdatum ist für die beurteilte Gesellschaftsverbindlichkeit rechtlich bestimmt" r.legallyDueOnThisDate,
  (if r.legallyDueOnThisDate == .yes && d.created.established == .yes && r.whenDue < d.created.atTime then
    fact debtSource "Positive datierte Fälligkeit liegt vor der bestätigten Begründung derselben Gesellschaftsschuld" .disputed
  else .check "Fälligkeit liegt vor der maßgeblichen Fünfjahresgrenze" (r.whenDue < c.actualFirstExcluded)),
  .check "Die rechtlich datierte Fälligkeit ist im gewählten Bewertungszeitpunkt bereits eingetreten" (r.whenDue ≤ m.asOf)]

inductive PreservationKind where
  | finalJudgment | enforceableSettlementOrRecord | insolventDetermination
  | courtOrAuthorityEnforcementPerformed | courtOrAuthorityEnforcementRequested
  | administrativeAct | writtenAcknowledgment
  deriving BEq, Repr

def PreservationKind.source : PreservationKind → String
  | .finalJudgment | .enforceableSettlementOrRecord | .insolventDetermination => determinationSource
  | .courtOrAuthorityEnforcementPerformed | .courtOrAuthorityEnforcementRequested => enforcementSource
  | .administrativeAct => publicSource
  | .writtenAcknowledgment => acknowledgmentSource

structure Preservation where
  claim : FormerClaimKey
  kind : PreservationKind
  act : Occurrence
  extent : LiabilityPortion
  correctEffectAgainstThisPersonForThisClaimAndExtent : Evidence := .unknown
  deriving Repr

structure ProtectedHistory where
  claim : FormerClaimKey
  checkedThrough : Tick
  completeInAllLegallyRelevantPaths : Evidence := .unknown
  deriving Repr

structure OutstandingBalance where
  claim : FormerClaimKey
  assessedAt : Tick
  amount : Money
  legallyOwedInThatScopeAtThatTime : Evidence := .unknown
  deriving Repr

structure Assessment where
  claim : FormerClaimKey
  debt : Debt
  nature : DebtNature
  passage : Passage
  knowledge : ActualKnowledge := .unknown
  clock : Datum Clock := .unknown
  due : Datum DueDate := .unknown
  preservation : List Preservation := []
  protectedHistory : Datum ProtectedHistory := .unknown
  requestedExtent : LiabilityPortion := .entire
  monetaryBalance : Datum OutstandingBalance := .unknown
  debtAlreadyEstablishedAtSharedBoundary : Evidence := .unknown
  deriving Repr

def Assessment.identity (a : Assessment) (m : Matter) : Guard := .all [
  a.claim.account.membership.inSociety m,
  .check "Nachhaftungsakte und Schuld passen zum selben korrespondierenden Gläubiger, Leistungsumfang und Rechtsträger"
    (a.claim.debt == a.debt.key && a.debt.key.creditor != a.claim.account.membership.member &&
      !a.claim.account.departed.isEmpty && a.requestedExtent.isValid),
  (match a.requestedExtent with
   | .entire => .top
   | .amountPart _ x => a.monetaryBalance.checked "Tatsächlich noch offener Gesamtumfang der konkret bezifferten Gesellschaftsschuld" [debtSource]
       fun balance => .all [
         .check "Teilbetrag und bestätigter offener Gesamtbetrag betreffen diese Gesellschaftsschuld, Rechnungseinheit und Bewertungszeit"
           (balance.claim == a.claim && balance.assessedAt == m.asOf && balance.amount.currencyUnit == x.currencyUnit &&
             x.units ≤ balance.amount.units),
         fact debtSource "Die konkrete Höhe des noch offenen Anspruchs ist für dieselbe Forderung und Zeit rechtlich bestätigt"
           balance.legallyOwedInThatScopeAtThatTime]),
  a.debt.establishedFor m debtSource]

def Assessment.withExistingDebt (a : Assessment) (m : Matter) (next : Occurrence → Occurrence → Guard) : Guard :=
  .all [a.identity m,a.passage.withBoundary a.claim a.debt m fun operative cutoff => .all [
    chronology debtSource [operative,cutoff,a.debt.created],
    PartnershipFormationAndSeat.followsOrSameEvent debtSource
      "Eigenständige Gesellschaftsschuld wurde bis zum einschlägigen Ende der vorherigen persönlichen Haftungsrolle begründet"
      a.debt.created cutoff a.debtAlreadyEstablishedAtSharedBoundary,
    next operative cutoff]]

def Assessment.breachCondition (a : Assessment) (m : Matter) (event : Occurrence) : Guard :=
  let s := damageSource
  match a.nature with
  | .ordinary | .publicLaw => .top
  | .damages d | .publicDamages d => .all [
    .check "Individueller vertraglicher oder gesetzlicher Pflichtverstoß betrifft genau denselben Schadensersatzanspruch"
      (d.claim == a.claim && !d.breach.name.isEmpty && !d.duty.isEmpty),
    d.breach.observed m.asOf "Die konkrete ursächliche Pflichtverletzung ist tatsächlich eingetreten" [s],
    chronology s [d.breach,a.debt.created,event],
    ordered s "Die ursächliche Pflichtverletzung liegt vor dem Ausscheiden oder dem analog beurteilten Rollenwechsel"
      d.breach event d.alreadyOccurredAtSharedMarker,
    fact s "Diese Pflichtverletzung ist rechtlich eine vertragliche oder gesetzliche Verletzung" d.breachOfLegalOrContractualDuty,
    fact s "Die Handlung hat den konkret geprüften Schadensersatzanspruch verursacht" d.causedThisClaim]
  | .unknown => gap s "Die Rechtsnatur der Gesellschaftsverbindlichkeit ist für den Schadensersatzvorbehalt zu bestimmen"
  | .disputed => fact s "Rechtsnatur der Gesellschaftsverbindlichkeit ist streitig" .disputed

def Assessment.withPeriod (a : Assessment) (m : Matter) (next : Occurrence → Occurrence → Clock → Guard) : Guard :=
  a.withExistingDebt m fun operative _ =>
    a.passage.withStart a.claim m operative a.knowledge fun start =>
      a.clock.checked "Gebundene rechtliche Berechnung ab dem ersten belegten Fristanlauf" [debtSource,adjustmentSource]
        fun c => .all [chronology startSource [a.debt.created,operative,start],c.bound a.claim start,next operative start c]

private def opposedEvidence (a b : Evidence) : Bool :=
  (a == .yes && (b == .no || b == .disputed)) || (b == .yes && (a == .no || a == .disputed))

private def opposedEffectInExtent (positive negative : Preservation) (checked : LiabilityPortion) : Bool :=
  let affirmative := positive.correctEffectAgainstThisPersonForThisClaimAndExtent
  let contrary := negative.correctEffectAgainstThisPersonForThisClaimAndExtent
  positive.kind == negative.kind && positive.act.established == .yes && negative.act.established == .yes &&
    affirmative == .yes && (contrary == .no || contrary == .disputed) && positive.extent.covers negative.extent &&
    (positive.extent == negative.extent || checked.covers negative.extent)

def Preservation.hasConflictingEvidence (p : Preservation) (filed : List Preservation)
    (checked : LiabilityPortion) : Bool :=
  filed.any fun q =>
    p.claim == q.claim && p.act.name == q.act.name && p.act.atTime == q.act.atTime &&
      (opposedEvidence p.act.established q.act.established ||
        opposedEffectInExtent p q checked || opposedEffectInExtent q p checked)

def Preservation.qualifies (p : Preservation) (a : Assessment) (m : Matter)
    (operative start : Occurrence) (clock : Clock) : Guard := .all [
  .check "Der fristwahrende Akt richtet sich bezüglich genau dieser Forderung und dieses erfassten Teilumfangs gegen dieselbe Person"
    (p.claim == a.claim && p.extent.covers a.requestedExtent && !p.act.name.isEmpty),
  p.act.observed m.asOf "Rechtlich konkret eingeordneter Feststellungs-, Vollstreckungs- oder Anerkenntnisakt ist erfolgt" [p.kind.source],
  .check "Der konkret nachgewiesene Akt liegt vor der bestätigten Ausschlussgrenze und nicht vor Entstehung der Schuld"
    (a.debt.created.atTime ≤ p.act.atTime && p.act.atTime < clock.actualFirstExcluded),
  chronology p.kind.source [a.debt.created,operative,start,p.act],
  if p.hasConflictingEvidence a.preservation a.requestedExtent then
    fact p.kind.source "Für denselben fristwahrenden Rechtsakt und genau diesen Umfang widersprechen sich die Tatsachen- oder Wirkungsbelege" .disputed
  else fact p.kind.source "Der bezeichnete Rechtsakt erfüllt für Anspruch, früheren Gesellschafter und Umfang tatsächlich die konkret ausgewählte gesetzliche Voraussetzung"
    p.correctEffectAgainstThisPersonForThisClaimAndExtent,
  match p.kind with
  | .administrativeAct => match a.nature with
    | .publicLaw | .publicDamages _ => .top
    | .ordinary | .damages _ => .bottom
    | .unknown => gap publicSource "Der Verwaltungsvorgang betrifft gerade eine öffentlich-rechtliche Verbindlichkeit"
    | .disputed => fact publicSource "Öffentlich-rechtliche Natur der durch Verwaltungsakt festgestellten Verbindlichkeit ist streitig" .disputed
  | _ => .top]

def Assessment.preserved (a : Assessment) (m : Matter) (operative start : Occurrence) (clock : Clock) : Guard :=
  let pertinent := a.preservation.filter (·.claim == a.claim)
  .all [
    chronology debtSource (a.debt.created :: operative :: start :: pertinent.map (·.act)),
    .any (pertinent.map (·.qualifies a m operative start clock) ++ [
      a.protectedHistory.checked "Vollständig gesichtete Feststellungs-, Vollstreckungs- und Anerkenntnisakte" [debtSource]
        fun h => if h.claim == a.claim && clock.actualFirstExcluded ≤ h.checkedThrough && h.checkedThrough ≤ m.asOf then
          .deny (fact debtSource "Das vollständige Aktenregister enthält bis zum Fristende keinen weiteren für diesen Umfang passenden Rechtsakt"
            (if h.completeInAllLegallyRelevantPaths == .no then .unknown else h.completeInAllLegallyRelevantPaths))
        else gap debtSource "Fehlen einer Fristwahrung erfordert die zum vollständigen Fristende gesichtete konkrete Anspruchsakte"])]

def Assessment.continues (a : Assessment) (m : Matter) : Guard :=
  a.withPeriod m fun operative start c => .all [
    a.breachCondition m operative,
    a.due.checked "Tatsächliche Fälligkeit der konkret bezeichneten Schuld" [debtSource] (·.timely a.claim a.debt m c),
    a.preserved m operative start c]

private def branch (a : Assessment) (id source description : String) (g : Guard) (atTime : Option Tick) :
    Branch String :=
  ⟨id,a.passage.sources source,a.claim.debt.subject ++ " · " ++ a.claim.account.membership.subject ++
    " · " ++ a.requestedExtent.description,description,g,if g.established then atTime else none⟩

def Assessment.findings (a : Assessment) (m : Matter) : List (Branch String) :=
  let actual := a.withExistingDebt m
  let events := [
    branch a "728b-continuing-personal-liability-for-this-scope" debtSource
      "Die persönliche Haftung dieses früheren Gesellschafters dauert für den konkret belegten Umfang der Gesellschaftsverbindlichkeit fort."
      (a.continues m) (some m.asOf),
    branch a "728b-actual-first-knowledge-or-register-date-controls" startSource
      "Der Fristanlauf ist durch die zuerst rechtlich belegte Kenntnis oder die einschlägige wirksame Eintragung bestimmt."
      (actual (fun operative _ => a.passage.withStart a.claim m operative a.knowledge (fun _ => .top))) none,
    branch a "728b-corresponding-limitation-adjustments-are-accounted-for" adjustmentSource
      "Die bezeichnete Fristberechnung berücksichtigt die konkret beurteilten entsprechend anwendbaren Vorschriften."
      (a.withPeriod m (fun _ _ _ => .top)) none]
  let damages := match a.nature with
    | .damages b | .publicDamages b =>
      [branch a "728b-causal-duty-breach-precedes-the-exit" damageSource
        "Die konkret kausale Pflichtverletzung ist vor dem rechtlich erfassten Ausscheiden oder Rollenwechsel eingetreten."
        (actual (fun operative _ => a.breachCondition m operative)) (some b.breach.atTime)]
    | _ => []
  events ++ damages ++ a.preservation.map fun p =>
    branch a ("728b-preservation-" ++ p.act.name) p.kind.source
      "Der konkret bezeichnete Rechtsakt erfüllt die Fristwahrung im hier geprüften Anspruchsumfang."
      (a.withPeriod m fun operative start c => p.qualifies a m operative start c) (some p.act.atTime)

end GermanLegalLean.BGB.PartnershipSubsequentLiability
