import GermanLegalLean.Statutes.BGB.PaidBusinessManagement
import GermanLegalLean.Statutes.BGB.MortgageEstablishmentAndScope

namespace GermanLegalLean.BGB.GameAndLotteryContracts

open PaidBusinessManagement (fact gap ordered chronology)
open PerformanceBreach (Occurrence)
open MortgageEstablishmentAndScope (Money)
open Obligations (Datum)

abbrev gameSource := "bgb.762.1.1.no-debt-is-created-by-game-or-wager"
abbrev recoverySource := "bgb.762.1.2.no-recovery-merely-for-absence-of-debt"
abbrev successorSource := "bgb.762.2.1.same-rules-for-liability-assumed-to-settle-game-or-wager"
abbrev approvalSource := "bgb.763.0.1.state-approved-lottery-or-raffle-is-binding"
abbrev fallbackSource := "bgb.763.0.2.section-762-applies-without-state-approval"

inductive Kind where
  | game | wager | lottery | raffle | outside | unknown | disputed
  deriving BEq, Repr

def Kind.publicApprovalRelevant (kind : Kind) : Bool := kind == .lottery || kind == .raffle

structure Activity where
  name : String
  terms : String
  occurrence : String
  organizer : String
  territory : String
  kind : Kind
  deriving BEq, Repr

structure AgreementKey where
  id : String
  activity : Activity
  otherParticipant : String
  deriving BEq, Repr

def AgreementKey.subject (k : AgreementKey) : String :=
  k.id ++ " · " ++ k.activity.name ++ " · " ++ k.activity.organizer ++ " / " ++ k.otherParticipant

def AgreementKey.includesParty (k : AgreementKey) (who : String) : Bool :=
  !who.isEmpty && (who == k.activity.organizer || who == k.otherParticipant)

structure Agreement where
  key : AgreementKey
  concluded : Occurrence
  asOf : Tick
  actualAgreementOfIdentifiedParties : Evidence := .unknown
  classificationOfThisActivity : Evidence := .unknown
  pinnedLawApplies : Evidence := .unknown
  deriving Repr

def Agreement.scope (a : Agreement) (source : String) : Guard := .all [
  .check "Beteiligte, Vertrag, Regelfassung, Spielereignis und räumlicher Bezug sind konkret bestimmt"
    (![a.key.id,a.key.activity.name,a.key.activity.terms,a.key.activity.occurrence,a.key.activity.organizer,
      a.key.activity.territory,a.key.otherParticipant,a.concluded.name].any String.isEmpty &&
        a.key.otherParticipant != a.key.activity.organizer),
  a.concluded.observed a.asOf "Der konkrete Vertragsschluss wurde festgestellt" [source],
  fact source "Diese Beteiligten haben die konkret beschriebene Spielvereinbarung tatsächlich getroffen"
    a.actualAgreementOfIdentifiedParties,
  fact source "Der gepinnte Rechtsstand gilt im konkret beurteilten Vorgang" a.pinnedLawApplies]

def Agreement.qualifiedAs (a : Agreement) (test : Kind → Bool) (source : String) : Guard := .all [
  a.scope source,
  match a.key.activity.kind with
  | .unknown => gap source "Rechtliche Einordnung genau der beschriebenen Spielhandlung"
  | .disputed => fact source "Rechtliche Einordnung der konkreten Handlung ist streitig" .disputed
  | candidate => .all [
    .check "Der konkret ausgewählte Veranstaltungstyp ist gesetzlich einschlägig" (test candidate),
    fact source "Dieser Typ ist für genau die bezeichnete Vereinbarung rechtlich festgestellt" a.classificationOfThisActivity]]

structure Permit where
  activity : Activity
  instrument : String
  authority : String
  grant : Occurrence
  legallyEffectiveFrom : Tick
  expiresAt : Datum (Option Tick)
  competentAuthorityAndStateApprovalOfThisOccurrence : Evidence := .unknown
  restrictionsCoverThisSpecificContract : Evidence := .unknown
  operativeAtContractWhenSameMarker : Evidence := .unknown
  legallyExtendsToThisEarlierContract : Evidence := .unknown
  deriving Repr

def Permit.checked (p : Permit) (a : Agreement) : Guard :=
  if p.activity != a.key.activity then
    gap approvalSource "Genehmigungsurkunde betrifft eine andere Veranstaltung, Regelfassung, Person oder örtliche Reichweite"
  else .all [
    .check "Staatliche Stelle, Genehmigungsurkunde und tatsächlicher Erteilungsakt sind konkret bezeichnet"
      (![p.authority,p.instrument,p.grant.name].any String.isEmpty),
    p.grant.observed a.asOf "Tatsächliche Erteilung durch die bezeichnete Stelle" [approvalSource],
    chronology approvalSource [p.grant,a.concluded],
    fact approvalSource "Die rechtlich zuständige staatliche Stelle hat gerade diese Lotterie oder Ausspielung genehmigt"
      p.competentAuthorityAndStateApprovalOfThisOccurrence,
    fact approvalSource "Die Bedingungen der konkret erfassten Genehmigung decken Vertrag und räumlichen Bereich ab"
      p.restrictionsCoverThisSpecificContract,
    .check "Der Vertrag liegt nicht vor dem rechtlich bestätigten Beginn der Genehmigung"
      (p.legallyEffectiveFrom ≤ a.concluded.atTime),
    (if p.grant.atTime < a.concluded.atTime then .top
     else if p.grant.atTime == a.concluded.atTime then
       fact approvalSource "Bei gleicher Zeitmarke bestand die Genehmigung bereits für diesen Vertrag" p.operativeAtContractWhenSameMarker
     else fact approvalSource "Die später erteilte Genehmigung deckt diesen früheren Vertrag rechtlich ausdrücklich ab"
       p.legallyExtendsToThisEarlierContract),
    p.expiresAt.checked "Rechtlicher Ablauf der Genehmigung" [approvalSource] fun expiry =>
      match expiry with
      | none => .top
      | some limit =>
        .check "Der konkrete Vertrag liegt vor dem beurteilten Ablauf der Genehmigung" (a.concluded.atTime < limit)]

structure NoApplicableApproval where
  agreement : AgreementKey
  assessedContractEvent : String
  assessedContractAt : Tick
  completeEvidentiaryReview : Evidence := .unknown
  noLegallyOperativeStateAuthorizationForThisTransaction : Evidence := .unknown
  deriving Repr

def NoApplicableApproval.confirmed (q : NoApplicableApproval) (a : Agreement) : Guard :=
  if q.agreement != a.key || q.assessedContractEvent != a.concluded.name || q.assessedContractAt != a.concluded.atTime then
    gap fallbackSource "Negativprüfung muss denselben Vertrag, dieselbe Veranstaltung und die maßgebliche Zeit bezeichnen"
  else .all [
    fact fallbackSource "Relevanter Genehmigungsbestand für den Vertrag ist rechtlich vollständig geprüft"
      (if q.completeEvidentiaryReview == .no then .unknown else q.completeEvidentiaryReview),
    fact fallbackSource "Für den geprüften Vertrag ist eine einschlägige staatliche Genehmigung ausdrücklich ausgeschlossen"
      q.noLegallyOperativeStateAuthorizationForThisTransaction]

structure ApprovalReview where
  document : Datum (Option Permit) := .unknown
  negativeReview : Datum NoApplicableApproval := .unknown
  deriving Repr

def ApprovalReview.applies (r : ApprovalReview) (a : Agreement) : Guard :=
  let permit := r.document.checked "Genehmigungsurkunde dieser Veranstaltung" [approvalSource] fun
    | some p => p.checked a
    | none => gap approvalSource "Fehlende Urkunde in der vorliegenden Akte entscheidet über die staatliche Genehmigung noch nicht"
  let ruledOut := r.negativeReview.checked "Abschließende rechtliche Prüfung des Genehmigungsbestands" [fallbackSource]
    (·.confirmed a)
  if (permit.established && ruledOut.established) ||
      permit.gaps.any (·.evidence == .disputed) || ruledOut.gaps.any (·.evidence == .disputed) then
    .fact "Genehmigungsbefunde für diese Veranstaltung und Zeit sind streitig" .disputed [approvalSource,fallbackSource]
  else if permit.established then permit
  else if ruledOut.established then .deny ruledOut
  else gap approvalSource "Wirksame Genehmigung oder vollständiger Negativbefund für Veranstaltung und Zeit fehlen"

structure Review where
  agreement : Agreement
  approval : ApprovalReview := {}
  deriving Repr

def Review.stateApprovedContract (r : Review) : Guard :=
  .all [r.agreement.qualifiedAs Kind.publicApprovalRelevant approvalSource,r.approval.applies r.agreement]

def Review.appliesGameRuleToLottery (r : Review) : Guard :=
  .all [r.agreement.qualifiedAs Kind.publicApprovalRelevant fallbackSource,.deny (r.approval.applies r.agreement)]

def Review.noDebt (r : Review) : Guard :=
  .any [r.agreement.qualifiedAs (fun kind => kind == .game || kind == .wager) gameSource,
    r.appliesGameRuleToLottery]

structure GameOutcome where
  agreement : AgreementKey
  resolved : Occurrence
  winner : String
  loser : String
  thisGameLegallyHasThisOutcome : Evidence := .unknown
  resultLegallyDeterminedAfterAgreementAtSharedMarker : Evidence := .unknown
  deriving Repr

def GameOutcome.determined (o : GameOutcome) (r : Review) : Guard :=
  if o.agreement != r.agreement.key then gap successorSource "Gewinn und Verlust betreffen das konkret ausgewertete ursprüngliche Spiel"
  else .all [
    .check "Gewinnende und verlierende Person sind die zwei unterschiedlichen Beteiligten dieses Spiels"
      (o.winner != o.loser && o.agreement.includesParty o.winner && o.agreement.includesParty o.loser && !o.resolved.name.isEmpty),
    o.resolved.observed r.agreement.asOf "Ergebnis des konkret bezeichneten Spiels ist festgestellt" [successorSource],
    ordered successorSource "Die für die Beteiligten maßgebliche Feststellung des Ausgangs folgt ihrer Vereinbarung"
      r.agreement.concluded o.resolved o.resultLegallyDeterminedAfterAgreementAtSharedMarker,
    fact successorSource "Ausgang und Rechtsrollen dieser Beteiligten sind für das konkrete Spiel festgestellt" o.thisGameLegallyHasThisOutcome]

inductive SettlementKind where
  | acknowledgment | undertaking
  deriving BEq, Repr

structure Settlement where
  underlying : AgreementKey
  document : String
  agreementAct : Occurrence
  debtor : String
  creditor : String
  kind : SettlementKind
  actuallyAgreedToEnterThisLiability : Evidence := .unknown
  purposeWasToSettleThisVeryGameOrWager : Evidence := .unknown
  outcomeAlreadyKnownAtSharedMarker : Evidence := .unknown
  deriving Repr

def Settlement.subject (s : Settlement) : String := s.document ++ " · " ++ s.debtor ++ " → " ++ s.creditor

def Settlement.carriesNoDebt (s : Settlement) (outcome : GameOutcome) (r : Review) : Guard := .all [
  r.noDebt,outcome.determined r,
  .check "Die spätere Vereinbarung betrifft dieselbe Spielschuld zwischen Verlierer und Gewinner"
    (s.underlying == r.agreement.key && s.creditor == outcome.winner && s.debtor == outcome.loser &&
      !s.document.isEmpty && !s.agreementAct.name.isEmpty),
  s.agreementAct.observed r.agreement.asOf "Die gesonderte Verpflichtungsvereinbarung wurde tatsächlich getroffen" [successorSource],
  chronology successorSource [r.agreement.concluded,outcome.resolved,s.agreementAct],
  ordered successorSource "Die gesonderte Vereinbarung folgt dem konkret festgestellten Spielergebnis"
    outcome.resolved s.agreementAct s.outcomeAlreadyKnownAtSharedMarker,
  fact successorSource "Die konkret erklärte Vereinbarung sollte ihrem Inhalt nach eine Verbindlichkeit eingehen"
    s.actuallyAgreedToEnterThisLiability,
  fact successorSource "Gerade diese Vereinbarung diente der Erfüllung der konkreten Spiel- oder Wettschuld"
    s.purposeWasToSettleThisVeryGameOrWager]

inductive PerformanceBasis where
  | directGamePerformance
  | performanceOfSettlement (settlement : Settlement) (gameResult : GameOutcome)
  | unrelated | unknown | disputed
  deriving Repr

inductive PerformanceObject where
  | money (amount : Money)
  | other (exactlyIdentifiedObject : String)
  deriving Repr

def PerformanceObject.identified : PerformanceObject → Bool
  | .money amount => amount.positive
  | .other description => !description.isEmpty

structure ProvidedPerformance where
  activityAgreement : AgreementKey
  transferId : String
  transfer : Occurrence
  payer : String
  recipient : String
  object : PerformanceObject
  legalBasis : PerformanceBasis
  thisExactPerformanceActuallyProvidedForThisPurpose : Evidence := .unknown
  basisAlreadyOperativeAtSharedMarker : Evidence := .unknown
  deriving Repr

def ProvidedPerformance.qualified (p : ProvidedPerformance) (r : Review) : Guard :=
  let t := r.agreement
  let s := recoverySource
  .all [
    .check "Die konkrete Leistung stammt von den bezeichneten Beteiligten desselben Spiels"
      (p.activityAgreement == t.key && t.key.includesParty p.payer && t.key.includesParty p.recipient &&
        p.payer != p.recipient && !p.transferId.isEmpty && !p.transfer.name.isEmpty && p.object.identified),
    p.transfer.observed t.asOf "Konkret zugeordnete Leistung wurde tatsächlich erbracht" [s],
    fact s "Genau diese Leistung wurde zur Erfüllung der ausgewerteten Spielschuld oder Erfüllungsvereinbarung erbracht"
      p.thisExactPerformanceActuallyProvidedForThisPurpose,
    match p.legalBasis with
    | .directGamePerformance => .all [
      r.noDebt,
      ordered s "Die tatsächliche Leistung folgt der konkreten Spielvereinbarung"
        t.concluded p.transfer p.basisAlreadyOperativeAtSharedMarker]
    | .performanceOfSettlement settlement outcome => .all [
      settlement.carriesNoDebt outcome r,
      .check "Leistung erfasst dieselbe Erfüllungsvereinbarung zwischen genau diesem Verlierer und Gewinner"
        (p.payer == settlement.debtor && p.recipient == settlement.creditor),
      chronology s [t.concluded,outcome.resolved,settlement.agreementAct,p.transfer],
      ordered s "Die Leistung erfolgt auf die konkret abgeschlossene Erfüllungsvereinbarung"
        settlement.agreementAct p.transfer p.basisAlreadyOperativeAtSharedMarker]
    | .unrelated => .bottom
    | .unknown => gap s "Zuordnung der Leistung zum konkreten Spiel oder einer späteren Erfüllungsvereinbarung"
    | .disputed => fact s "Maßgeblicher Grund dieser Leistung ist streitig" .disputed]

inductive RecoveryReason where
  | onlyAbsenceOfGameDebt
  | separatelyInvokedGround (description : String)
  | unknown | disputed
  deriving Repr

structure RecoveryRequest where
  game : AgreementKey
  transferId : String
  transferEvent : String
  transferAt : Tick
  claimant : String
  respondent : String
  reason : RecoveryReason
  deriving Repr

def RecoveryRequest.matchesPerformance (q : RecoveryRequest) (p : ProvidedPerformance) (r : Review) : Guard :=
  .check "Rückforderung betrifft dieselbe Leistung, denselben Leistenden und denselben Empfänger"
    (q.game == r.agreement.key && q.game == p.activityAgreement && q.transferId == p.transferId &&
      q.transferEvent == p.transfer.name && q.transferAt == p.transfer.atTime &&
      q.claimant == p.payer && q.respondent == p.recipient)

def RecoveryRequest.barredForThisReason (q : RecoveryRequest) (p : ProvidedPerformance) (r : Review) : Guard :=
  .all [q.matchesPerformance p r,p.qualified r,
    match q.reason with
    | .onlyAbsenceOfGameDebt =>
      fact recoverySource "Genau das fehlende Bestehen der Spiel- oder Wettschuld wird als Rückforderungsgrund geltend gemacht" .yes
    | .separatelyInvokedGround _ => .bottom
    | .unknown => gap recoverySource "Konkret geltend gemachter rechtlicher Rückforderungsgrund"
    | .disputed => fact recoverySource "Geltend gemachter Rückforderungsgrund ist streitig" .disputed]

private def legalSources (r : Review) (source : String) : List String :=
  if r.agreement.key.activity.kind.publicApprovalRelevant then [source,fallbackSource] else [source]

private def result (id : String) (sources : List String) (subject description : String) (g : Guard)
    (t : Option Tick := none) : Branch String :=
  ⟨id,sources.eraseDups,subject,description,g,if g.established then t else none⟩

def Review.findings (r : Review) : List (Branch String) :=
  let a := r.agreement
  let when := some a.concluded.atTime
  let primary := result "762-direct-game-or-wager-debt-does-not-arise" (legalSources r gameSource) a.key.subject
    "Die konkret ausgewertete Spiel- oder Wettvereinbarung begründet die geprüfte Verbindlichkeit nicht."
    r.noDebt when
  if a.key.activity.kind.publicApprovalRelevant then
    [result "763-exact-state-authorized-lottery-or-raffle-contract-is-binding" [approvalSource] a.key.subject
      "Die staatliche Genehmigung erfasst diese Lotterie oder Ausspielung. Der bezeichnete Vertrag ist nach Maßgabe des § 763 Satz 1 verbindlich."
      r.stateApprovedContract when,
     result "763-section-762-applies-to-this-unapproved-lottery-or-raffle" [fallbackSource] a.key.subject
      "Das Fehlen einer einschlägigen staatlichen Genehmigung ist für diesen Vertrag nachgewiesen. § 762 findet Anwendung."
      r.appliesGameRuleToLottery when,primary]
  else [primary]

def Settlement.finding (s : Settlement) (o : GameOutcome) (r : Review) : Branch String :=
  result "762-no-debt-from-the-precisely-linked-settlement-agreement" (legalSources r successorSource) s.subject
    (match s.kind with
     | .acknowledgment => "Aus dem konkret zur Erfüllung abgeschlossenen Anerkenntnis wird nach § 762 Abs. 2 keine Verbindlichkeit begründet."
     | .undertaking => "Die gesondert eingegangene Verpflichtung zur Erfüllung dieser Spielschuld begründet die geprüfte Verbindlichkeit nicht.")
    (s.carriesNoDebt o r) (some s.agreementAct.atTime)

def RecoveryRequest.findings (q : RecoveryRequest) (p : ProvidedPerformance) (r : Review) : List (Branch String) :=
  let subject := r.agreement.key.subject ++ " · Leistung " ++ p.transferId
  let denied := result "762-the-exact-payment-cannot-be-reclaimed-merely-because-the-debt-did-not-exist"
    (legalSources r recoverySource) subject
    "Die konkret erbrachte Leistung kann wegen des bloßen Fehlens der Spiel- oder Wettschuld nicht zurückgefordert werden."
    (q.barredForThisReason p r)
  match q.reason with
  | .separatelyInvokedGround label =>
    [denied,result "other-recovery-ground-requires-own-legal-review" [] subject
      ("Die eigenständig geltend gemachte Anspruchsgrundlage bleibt gesondert zu prüfen: " ++ label ++ ".")
      (.all [q.matchesPerformance p r,p.transfer.observed r.agreement.asOf "Die konkret herausverlangte Leistung ist erfolgt" [],
        .check "Eigenständiger behaupteter Anspruch ist konkret bezeichnet" !label.isEmpty,
        gap recoverySource "§ 762 Abs. 1 Satz 2 prüft nur den hier ausdrücklich genannten Rückforderungsgrund"])]
  | _ => [denied]

end GermanLegalLean.BGB.GameAndLotteryContracts
