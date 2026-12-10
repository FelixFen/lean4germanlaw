import GermanLegalLean.Statutes.BGB.CompulsoryShareDoneeRecovery
import GermanLegalLean.Statutes.BGB.CompulsoryShareClaimSuccession
import GermanLegalLean.Statutes.BGB.Limitation

namespace GermanLegalLean.BGB.CompulsoryShareLimitation

open CompulsoryShareBasics (ClaimKey EligibleClaimant fact gap emit)
open CompulsoryShareElections (HeirElection Legatee)
open ClaimReleaseAndAssignment (ClaimRef)
open PerformanceBreach (Occurrence)
open GiftAgreementAndForm (GiftRef)
open AvoidanceGrounds (Moment)
open Limitation (Date Finding Start)

abbrev startSource := "bgb.2332.1.1.donee-recovery-limitation-starts-at-the-inheritance-opening"
abbrev shareSource := "bgb.2332.2.1.compulsory-share-limitation-is-not-suspended-by-the-need-to-disclaim"
abbrev doneeSource := "bgb.2332.2.1.donee-recovery-limitation-is-not-suspended-by-the-need-to-disclaim"

inductive Identity where
  | share (holder : ClaimKey) (right : ClaimRef)
  | donee (holder : ClaimKey) (shortfall remedy : String) (gift : GiftRef)
  deriving BEq, Repr

inductive Claim where
  | compulsory (right : CompulsoryShareClaimSuccession.Claim) (day : Moment)
  | recovery (right : CompulsoryShareDoneeRecovery.Review)

def Claim.id : Claim → String
  | .compulsory c _ => c.identity.id
  | .recovery r => r.remedy.completeReturnCase

def Claim.claimant : Claim → EligibleClaimant
  | .compulsory c _ => c.claimant
  | .recovery r => r.claim.supplement.assessment.claimant

def Claim.opening : Claim → Moment
  | .compulsory _ day => day
  | .recovery r => r.claim.supplement.assessment.death

def Claim.identity : Claim → Identity
  | .compulsory c _ => .share c.claimant.key c.identity
  | .recovery r => .donee r.claim.supplement.assessment.claimant.key r.claim.caseId r.remedy.completeReturnCase r.gift.gift.ref

def Claim.subject : Claim → String
  | .compulsory c _ => c.subject
  | .recovery r => r.remedy.completeReturnCase ++ " · " ++ r.claim.holder ++ " · " ++ r.gift.gift.ref.donee

def Claim.scope (c : Claim) : Guard := .all [
  match c.opening.tick? with
  | some time => .check "Der benannte Kalendertag ist demselben Erbfall zugeordnet" (time == c.claimant.estate.fallAt)
  | none => gap startSource "Der konkret belegte Erbfall kann im unterstützten Kalender zugeordnet werden",
  match c with
  | .compulsory r _ => r.arises
  | .recovery r => r.entitled]

def Claim.specialStart (c : Claim) : Guard := match c with
  | .compulsory .. => .bottom
  | .recovery _ => c.scope

inductive Election where
  | inheritance (review : HeirElection)
  | legacy (review : Legatee)
  | unknown | disputed

structure ElectionDelay where
  claim : Identity
  election : Election
  claimOnlyEnforceableFollowingThisElection : Evidence := .unknown

def ElectionDelay.applies (d : ElectionDelay) (c : Claim) (source : String) : Guard := .all [c.scope,
  .check "Die Geltendmachungshürde betrifft den identischen Anspruch, denselben Gläubiger und denselben Erbfall"
    (d.claim == c.identity),
  fact source "Die Forderung kann rechtlich erst nach Ausschlagung gerade dieser Position geltend gemacht werden"
    d.claimOnlyEnforceableFollowingThisElection,
  match d.election with
  | .inheritance e => .all [e.bound,
      .check "Die belastete Erbenberufung betrifft denselben Pflichtteilsberechtigten im selben Erbfall" (e.claimant.key == c.claimant.key),
      match c with
      | .compulsory r _ => match r.basis with
        | .afterHeirDisclaimer origin => .check "Hürde und Rechtsgrund beruhen auf derselben belasteten Erbenposition"
            (e.appointment.instrument == origin.appointment.instrument && e.appointment.heirClause == origin.appointment.heirClause &&
              e.appointment.callingGround == origin.appointment.callingGround && e.appointment.affectedExtent == origin.appointment.affectedExtent &&
              e.appointment.burdenClause == origin.appointment.burdenClause)
        | _ => .bottom
      | .recovery _ => .top]
  | .legacy l => .all [l.bound,
      .check "Die auszuschlagende konkrete Zuwendung betrifft denselben Pflichtteilsberechtigten"
        (l.claimant.key == c.claimant.key),
      match c with
      | .compulsory r _ => match r.basis with
        | .afterLegacyDisclaimer origin .. => .check "Hürde und Rechtsgrund betreffen dasselbe Vermächtnis"
            (l.grant.key == origin.grant.key)
        | _ => .bottom
      | .recovery _ => .top]
  | .unknown => gap source "Der gesetzlich erhebliche Erbteil oder das konkrete Vermächtnis ist zugeordnet"
  | .disputed => fact source "Wirkung der konkret zugeordneten Ausschlagung ist streitig" .disputed]

structure CalendarReview where
  claim : Claim
  calendarFor : Identity
  base : Limitation.Claim

private def Date.sameDay (a b : Date) : Bool := compare a b == .eq

def CalendarReview.consistent (r : CalendarReview) : Guard :=
  if r.calendarFor != r.claim.identity || r.base.id != r.claim.id then
    .check "Die Verjährungsakte gehört zum genau geprüften Anspruch und Schuldner" false
  else .all [
    if r.base.inheritanceCause == .no || r.base.inheritanceCause == .disputed then
      fact startSource "Die Zugehörigkeit genau dieses Anspruchs zum Erbfall widerspricht dem Verjährungsbefund" .disputed
    else .top,
    match r.base.content with
    | .known .omission | .absent | .disputed =>
      fact startSource "Für den konkreten Leistungsanspruch verneint die Verjährungsakte eine entsprechende Forderung" .disputed
    | _ => .top,
    match r.claim with
    | .compulsory .. =>
      match r.base.creation with
      | .known date => if Date.sameDay date r.claim.opening.day then .top
          else fact shareSource "Anspruchsentstehung im geprüften Erbfall und derselbe Kalenderbefund widersprechen sich" .disputed
      | .disputed | .absent => fact shareSource "Entstehung genau dieses Pflichtteilsanspruchs ist im Kalender widersprüchlich" .disputed
      | .unknown => .top
    | .recovery _ =>
      match r.base.otherStart with
      | .known (.event date) => if Date.sameDay date r.claim.opening.day then .top
        else fact startSource "Für denselben §-2329-Anspruch ist ein anderer Spezialbeginn dokumentiert" .disputed
      | .known (.atDayStart _) | .absent | .disputed => fact startSource
          "Die festgestellte Art des Spezialbeginns und die Verjährungsakte sind unvereinbar" .disputed
      | .unknown => .top]

private def beyondCutoff (asOf : Tick) (when : Date) : Bool :=
  when.toDaysSinceUNIXEpoch.val > Int.ofNat (asOf / 86400)

private def knowledgeAt (asOf : Tick) (finding : Finding Date) : Finding Date :=
  if finding.value?.any (beyondCutoff asOf) then .absent else finding

def CalendarReview.replay (r : CalendarReview) : Limitation.Claim :=
  match r.claim with
  | .compulsory .. =>
    let cutoff := r.claim.claimant.estate.asOf
    {r.base with
      content := .known .action
      creation := .known r.claim.opening.day
      inheritanceCause := .yes
      knowledge := knowledgeAt cutoff r.base.knowledge
      negligentIgnorance := knowledgeAt cutoff r.base.negligentIgnorance}
  | .recovery _ => {r.base with content := .known .action,otherStart := .known (.event r.claim.opening.day),inheritanceCause := .yes}

def CalendarReview.regularTerm (r : CalendarReview) : Option Limitation.Term :=
  match (Limitation.durationBranches r.replay).filter (·.guard.established) with
  | [term] => if term.outcome.path == .regular then some term.outcome else none
  | _ => none

def CalendarReview.start (r : CalendarReview) : Finding Start :=
  if r.consistent.gaps.any (·.evidence == .disputed) then .disputed
  else if !r.claim.scope.established || !r.consistent.established then .unknown
  else match r.claim with
  | .recovery _ => .known (.event r.claim.opening.day)
  | .compulsory .. => match r.regularTerm with
    | some term =>
      let result := (Limitation.startFor r.replay term.path).date
      let cutoff := r.claim.claimant.estate.asOf
      if result == .absent && [r.base.knowledge,r.base.negligentIgnorance].any (fun v => v.value?.any (beyondCutoff cutoff)) then
        .unknown
      else result
    | none => .unknown

def CalendarReview.regularLastDayBeforeAdjustments (r : CalendarReview) : Finding Date :=
  match r.regularTerm with
  | some term => Limitation.calendarEnd r.start term.years
  | none => .unknown

def CalendarReview.regularSources (r : CalendarReview) : List String :=
  let common := [Limitation.regularSource,Deadlines.monthsSource,Deadlines.clipSource]
  match r.claim with
  | .recovery _ => startSource :: Deadlines.eventSource :: common
  | .compulsory .. =>
    match r.base.otherStart with
    | .known (.event _) => Limitation.specialStartSource :: Deadlines.eventSource :: common
    | .known (.atDayStart _) => Limitation.specialStartSource :: Deadlines.dayStartSource :: common
    | _ => [Limitation.annualSource,Limitation.knowledgeSource,Deadlines.dayStartSource] ++ common

def CalendarReview.findings (r : CalendarReview) (delay : Option ElectionDelay := none) : List (Branch String) :=
  let subject := r.claim.subject
  let date := Deadlines.dateText r.claim.opening.day
  let asOf := some r.claim.claimant.estate.asOf
  let (reason,delayId) := match r.claim with
    | .compulsory .. => (shareSource,"2332-ordinary-claim-needs-no-tolling-because-of-disclaimer")
    | .recovery _ => (doneeSource,"2332-donee-claim-needs-no-tolling-because-of-disclaimer")
  let last := r.regularLastDayBeforeAdjustments
  [emit "2332-start-of-limitation-at-this-inheritance-opening" subject
    s!"Die Verjährungsfrist der konkret geprüften Herausgabeforderung gegen den Beschenkten beginnt beim Erbfall am {date}."
    startSource (.all [r.claim.specialStart,r.consistent]) r.claim.opening.tick?,
   emit delayId subject
    "Dass diese konkret geprüfte Forderung erst nach Ausschlagung geltend gemacht werden kann, hemmt die Verjährung für sich genommen gemäß § 2332 Abs. 2 nicht."
    reason (delay.elim (gap reason "Ob die Geltendmachung gerade von einer Ausschlagung abhängt, ist für den Anspruch festgestellt")
      (fun d => d.applies r.claim reason)) asOf,
   ⟨"2332-unadjusted-last-day-of-regular-limitation",r.regularSources,subject,
    last.value?.elim "Der rechnerische letzte Tag der regelmäßigen Verjährungsfrist ist festgestellt."
      (fun day => s!"Ohne sonstige rechtlich erhebliche Fristeinflüsse endet diese regelmäßige Frist mit Ablauf des {Deadlines.dateText day}."),
    .all [r.claim.scope,r.consistent,.fact "Normpfad, Ausgangstag und unmodifizierte Kalendergrenze sind ermittelt"
      last.evidence [Limitation.regularSource]],asOf⟩]

namespace Examples

open CompulsoryShareGiftSupplement.Examples (day death claimant fresh ordinaryLedger probate otherHeir)
open CompulsoryShareSupplementDefense.Examples (account appraise)
open CompulsoryShareBasics.Examples (anna heir q)

private abbrev fixture := GermanLegalLean.Examples.CompulsoryShareBurdenElectionFixtures.legatee

private def action := "Herausgabe der konkreten Schenkung S40"
private def recover : CompulsoryShareDoneeRecovery.Review :=
  ⟨⟨.giftLedger ordinaryLedger,"Ergänzung aus Q51",account,.soleHeir claimant.beneficiary.id .yes,.yes⟩,
   fresh,⟨fresh.gift.ref,action,.giftInKind .yes,appraise action fresh.gift.ref.donee 145000,.yes⟩,[],.yes⟩
private def beneficiary : Claim := .recovery recover
private def file : CalendarReview :=
  ⟨beneficiary,beneficiary.identity,{(Limitation.Claim.synthetic action) with otherStart := .unknown,inheritanceCause := .unknown}⟩
private def laterKnowledge : CalendarReview := {file with base.knowledge := .known (day 2029 1 1).day}
private def contradictory : CalendarReview := {file with base.otherStart := .known (.event (day 2026 6 22).day)}
private def notEntitled : Claim := .recovery {recover with claim.access := .unknown}
private def incomplete : CalendarReview := {file with claim := notEntitled}
private def will : CompulsoryShareBasics.ExclusionByDisposition := ⟨claimant.key,"Testament YY","Klausel 7",.yes⟩
private def money : CompulsoryShareClaimSuccession.Claim := ⟨claimant,otherHeir,
  ⟨"Pflichtteilsforderung Q51", "§ 2303 · Testament YY · Klausel 7",otherHeir.person,claimant.beneficiary.id⟩,
  ⟨"Tod Karl in Akte D77",probate.fallAt,.yes⟩,.excluded will⟩
private def ordinary : Claim := .compulsory money death
private def annual : CalendarReview := ⟨ordinary,ordinary.identity,
  {(Limitation.Claim.synthetic ordinary.id) with knowledge := .known (day 2026 7 1).day,inheritanceCause := .unknown}⟩
private def unknownKnowledge : CalendarReview := {annual with base.knowledge := .unknown}
private def futureKnowledge : CalendarReview := {annual with base.knowledge := .known (day 2027 1 29).day}
private def wrongCalendarCategory : CalendarReview := {file with base.content := .known .omission}
private def inexact : CalendarReview := {file with calendarFor := ordinary.identity}
private def legacyCandidate : Legatee :=
  {fixture with entitlement := .ordinary ⟨anna.key,"Testament W18","Ausschluss E3",.yes⟩}
private def legacyRenounced : CompulsoryShareElections.ElectionFile :=
  {actualRenunciation := some (GermanLegalLean.Examples.CompulsoryShareBurdenElectionFixtures.act .renunciation)}
private def lowTickOpening : Moment := ⟨(day 1970 1 1).day,160⟩
private def legacyShare : Claim := .compulsory ⟨anna,heir,
  ⟨"Pflichtteilsforderung nach Ausschlagung W18","§ 2307 · " ++ legacyCandidate.grant.legacy.scope.subject,heir.person,anna.beneficiary.id⟩,
  ⟨"Todesfeststellung für Nachlass H19",160,.yes⟩,.afterLegacyDisclaimer legacyCandidate legacyRenounced q⟩ lowTickOpening
private def legacyCalendar : CalendarReview := ⟨legacyShare,legacyShare.identity,
  {(Limitation.Claim.synthetic legacyShare.id) with knowledge := .known lowTickOpening.day,inheritanceCause := .yes}⟩
private def legacyDelay : ElectionDelay := ⟨legacyShare.identity,.legacy legacyCandidate,.yes⟩
private def giftCandidate : Legatee :=
  let f := fixture.grant.legacy.scope
  let original := f.gift.will
  let will : TestamentaryDesignations.Will := {
    original with
    review := {original.review with caseId := probate.id,asOf := probate.asOf}
    testator := probate.decedent
    executed := .at (probate.fallAt - 200)}
  let gift := {f.gift with will,estate := probate.estate,deathAt := probate.fallAt}
  ⟨claimant,⟨⟨{f with gift},.yes⟩,claimant.beneficiary.id,.yes⟩,.unknown⟩
private def giftDelay : ElectionDelay := ⟨beneficiary.identity,.legacy giftCandidate,.yes⟩
private def encumbered : CompulsoryShareElections.BurdenedAppointment := ⟨claimant.key,"Testament T71","Einsetzung E23",
  "Anfall aus T71","Der beschwerte Erbteil","Testamentsvollstreckung F19",.namesExecutor,.yes⟩
private def hearing : InheritanceAcceptance.Facts :=
  ⟨⟨probate.id,"Belegter Erbfall zum betroffenen Erbteil",probate.decedent,probate.estate,claimant.beneficiary.id,
      probate.fallAt,probate.asOf,.yes,.yes⟩,[],.yes,.no,[],.unknown⟩
private def heirCandidate : HeirElection := ⟨claimant,encumbered,hearing,
  ⟨claimant.key,encumbered.callingGround,encumbered.instrument,encumbered.burdenClause,encumbered.affectedExtent,
    ⟨"Kenntnis der konkreten Beschränkung",probate.fallAt + 70,.yes⟩,.yes⟩,"Ausschlagung F73"⟩
private def heirDelay : ElectionDelay := ⟨beneficiary.identity,.inheritance heirCandidate,.yes⟩
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxHeartbeats 80000000
set_option maxRecDepth 16000

theorem a_concrete_donee_uses_the_death_day_despite_later_knowledge_while_the_ordinary_claim_uses_year_end :
    file.claim.specialStart.established && (file.start == .known (.event death.day)) &&
    (file.regularLastDayBeforeAdjustments == .known (day 2029 6 20).day) &&
    (laterKnowledge.regularLastDayBeforeAdjustments == .known (day 2029 6 20).day) &&
    annual.claim.specialStart.established false &&
    (annual.regularLastDayBeforeAdjustments == .known (day 2029 12 31).day) &&
    annual.regularSources.contains Deadlines.dayStartSource && !(annual.regularSources.contains Deadlines.eventSource) &&
    annual.regularSources.contains Limitation.annualSource && file.regularSources.contains Deadlines.eventSource := by decide +kernel

theorem an_incomplete_recovery_or_a_different_claim_file_cannot_supply_the_special_start :
    openGuard incomplete.claim.specialStart && (incomplete.start == .unknown) &&
    (contradictory.start == .disputed) && (inexact.start == .unknown) &&
    (unknownKnowledge.start == .unknown) && (futureKnowledge.start == .unknown) &&
    (wrongCalendarCategory.start == .disputed) := by decide +kernel

theorem no_suspension_for_the_bound_disclaimer_applies_to_both_claims_without_restarting_the_clock :
    (legacyDelay.applies legacyShare shareSource).established &&
    (legacyCalendar.regularLastDayBeforeAdjustments == .known (day 1973 12 31).day) &&
    (giftDelay.applies beneficiary doneeSource).established &&
    (heirDelay.applies beneficiary doneeSource).established &&
    (file.regularLastDayBeforeAdjustments == .known (day 2029 6 20).day) &&
    (legacyDelay.applies beneficiary doneeSource).established false &&
    openGuard (({heirDelay with claimOnlyEnforceableFollowingThisElection := .unknown}).applies beneficiary doneeSource) := by decide +kernel

private def row (id description : String) (r : CalendarReview) (delay : Option ElectionDelay := none) : PackageCase :=
  ⟨"CSLM-" ++ id,description,r.findings delay,some r.claim.claimant.estate.asOf,[],
   ["Eine gegebenenfalls berechnete Tagesgrenze gilt für den regelmäßigen Lauf vor der Prüfung anderer Hemmungen, des Neubeginns und der Anwendbarkeit des § 193."]⟩

def cases : List PackageCase := [
  row "DONEE-STARTS-AT-DEATH" "Der konkret begründete Anspruch auf Herausgabe gegen die Beschenkte folgt der gesetzlichen Frist ab 20. Juni 2026." file,
  row "DONEE-LATE-KNOWLEDGE" "Der früheste festgestellte Kenntniszeitpunkt liegt später. Der gesetzliche Ausgangspunkt gegenüber der Beschenkten bleibt der Erbfall." laterKnowledge,
  row "ORDINARY-YEAR-END" "Der konkrete Pflichtteil gegen die Erbin benutzt bei festgestelltem Kenntniserwerb im Jahr 2026 den regelmäßigen Jahresendbeginn." annual,
  row "ORDINARY-KNOWLEDGE-OPEN" "Der Pflichtteilsanspruch ist begründet, doch eine hierfür hinreichende Kenntnis ist noch nicht ermittelt." unknownKnowledge,
  row "FUTURE-KNOWLEDGE-NOT-AT-SNAPSHOT" "Die vollständige Fallgeschichte erfasst die für den Pflichtteil erhebliche Kenntnis erst im nächsten Jahr. Für den früheren Prüfzeitpunkt bleibt der Jahresendbeginn offen." futureKnowledge,
  row "CONTRARY-CLAIM-PURPOSE" "Die Kalenderakte weist den konkreten positiv bestätigten Herausgabeanspruch gegen die Beschenkte ausdrücklich als Unterlassungsanspruch aus." wrongCalendarCategory,
  row "INCOMPLETE-DONEE-REMEDY" "Der Erbfall ist nachgewiesen. Die Anspruchsgrundlage gegen die konkret Beschenkte ist ungeklärt." incomplete,
  row "CONTRARY-CALENDAR-ENTRY" "Ein zweites Kalenderblatt weist für denselben Anspruch einen abweichenden gesetzlichen Beginn aus." contradictory,
  row "OTHER-RIGHTS-FILE" "Ein Kalenderblatt zum Pflichtteil gegen die Erbin wird für den eigenständigen Anspruch gegen die Beschenkte vorgelegt." inexact,
  row "LEGACY-DISCLAIMER-DOES-NOT-SUSPEND-ORDINARY-CLAIM" "Das exakt zugeordnete Vermächtnis wurde wirksam ausgeschlagen. Diese Voraussetzung der Geltendmachung verschiebt den Lauf der Pflichtteilsverjährung für sich genommen nicht." legacyCalendar (some legacyDelay),
  row "LEGACY-DISCLAIMER-DOES-NOT-SUSPEND-DONEE-CLAIM" "Die konkret begründete Herausgabeforderung gegen die Beschenkte kann erst nach Ausschlagung des bezeichneten Vermächtnisses geltend gemacht werden." file (some giftDelay),
  row "HEIR-DISCLAIMER-DOES-NOT-SUSPEND-DONEE-CLAIM" "Für die Geltendmachung dieses Anspruchs ist statt eines Vermächtnisses der genau bezeichnete beschwerte Erbteil auszuschlagen." file (some heirDelay),
  row "ELECTION-BELONGS-TO-ANOTHER-CLAIM" "Die Ausschlagungsakte weist für den konkret geprüften Anspruch gegen die Beschenkte einen ganz anderen Anspruch aus." file (some legacyDelay),
  row "LEGAL-DEPENDENCE-ON-DISCLAIMER-OPEN" "Der bezeichnete beschwerte Erbteil ist festgestellt. Die Auswirkung der Ausschlagung auf die Geltendmachung genau dieses Anspruchs bleibt unbewertet."
    file (some {heirDelay with claimOnlyEnforceableFollowingThisElection := .unknown})]

end Examples

def package : Package := ⟨"compulsory-share-limitation","Verjährung des Pflichtteils und der Herausgabeforderung nach § 2332 BGB",Examples.cases⟩

end GermanLegalLean.BGB.CompulsoryShareLimitation
