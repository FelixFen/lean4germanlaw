import GermanLegalLean.Statutes.BGB.ContinuedCommunityDistribution

namespace GermanLegalLean.BGB.ContinuedCommunityOffsets

open FamilySupport ContinuedCommunityAssets ContinuedCommunitySuccession ContinuedCommunitySettlement ContinuedCommunityDistribution
open KinshipAndParentage (Event)
open ContinuedCommunityEntry (descendanceEvidence)
open CommunityLiquidationBalances (DebtKey awaitedAmount)

abbrev formerDebtSource := "bgb.1500.1.1.former-sole-debt-debited-insofar-as-no-heir-coverage"
abbrev formerReplacementSource := "bgb.1500.2.1.former-replacement-debited-in-same-way"
abbrev restoresPoolSource := "bgb.1501.1.1.pool-paid-waiver-compensation-included-in-pool"
abbrev descendentDebitSource := "bgb.1501.1.1.pool-paid-waiver-compensation-debited-to-descendant-half"
abbrev departureSource := "bgb.1501.2.1.survivor-and-remaining-descendants-may-agree-otherwise-before-end"
abbrev notarialSource := "bgb.1501.2.2.agreement-requires-notarial-record"
abbrev laterMembersSource := "bgb.1501.2.2.agreement-also-binds-descendants-who-join-later"

def sameContinuation (a b : ActiveContinuation) : Bool :=
  let x := a.review.death
  let y := b.review.death
  a.continuedPool == b.continuedPool && x.former.marriage == y.former.marriage &&
    x.former.agreement.contract.id == y.former.agreement.contract.id && x.estateId == y.estateId &&
    x.whoDied == y.whoDied && x.survivor == y.survivor && x.died.time == y.died.time

inductive FormerChargeKey where
  | debt (key : DebtKey)
  | replacement (claim : String) (legalBasis : String)
  deriving BEq, Repr

inductive DeceasedChargeKind where
  | individualDebt (debt : DebtKey) (soleFormerInternalBurden : Evidence)
  | replacementOwedToFormerPool (claim : String) (legalBasis : String) (dueToExactlyThisPool : Evidence)
  deriving Repr

def DeceasedChargeKind.key : DeceasedChargeKind → FormerChargeKey
  | .individualDebt debt _ => .debt debt
  | .replacementOwedToFormerPool claim basis _ => .replacement claim basis

def DeceasedChargeKind.id : DeceasedChargeKind → String
  | .individualDebt debt _ => debt.id
  | .replacementOwedToFormerPool claim _ _ => claim

def DeceasedChargeKind.source : DeceasedChargeKind → String
  | .individualDebt .. => formerDebtSource
  | .replacementOwedToFormerPool .. => formerReplacementSource

structure FormerChargedAmount where
  origin : DeceasedChargeKind
  person : String
  originalAgreement : String
  earlierInternalAssessment : Event
  legallyPrecededDeathWithinSameTick : Evidence := .unknown
  amount : MeasuredAmount
  amountStillRelevantAfterIndependentPerformance : Evidence := .unknown
  deriving Repr

def FormerChargedAmount.belongs (p : FormerChargedAmount) (r : Distribution) : Guard :=
  let initial := r.phase.original.review.death
  let source := p.origin.source
  if p.person != initial.whoDied || p.originalAgreement != initial.former.agreement.contract.id then
    gap source "Der konkrete Altanspruch betrifft den zuerst Verstorbenen und die wirklich vorangegangene eheliche Gütergemeinschaft"
  else .all [
    p.earlierInternalAssessment.byCutoff source "Die frühere Innenzuordnung dieser Belastung ist bis zur Bewertung rechtlich und zeitlich belegt" r.point.atTime,
    (match p.earlierInternalAssessment.time,initial.died.time,initial.former.agreement.begins.time with
     | some charged,some died,some began =>
       .all [
         .check "Die frühere Belastung fällt in den hier zu prüfenden Zeitraum der ursprünglichen Gütergemeinschaft"
           (began ≤ charged && charged ≤ died),
         (if charged == died then
            fact source "Die frühere Belastung war innerhalb derselben Zeitmarke bereits vor dem Tod der Person entstanden"
              p.legallyPrecededDeathWithinSameTick
          else .top)]
     | _,_,_ => gap source "Die zeitliche Zuordnung der Belastung zur ursprünglichen Gütergemeinschaft ist geprüft"),
    (match p.origin with
     | .individualDebt debt solely =>
       .all [.check "Der Verstorbene und der Gläubiger der konkreten eigenen Verbindlichkeit sind bestimmt"
           (debt.debtor == initial.whoDied && !debt.id.isEmpty && !debt.creditor.isEmpty),
         fact source "Die bezeichnete Schuld wurde im damaligen Innenverhältnis rechtlich allein dem Verstorbenen zugerechnet" solely]
     | .replacementOwedToFormerPool claim basis owed =>
       .all [.check "Der Ersatzanspruch des früheren Gesamtguts und die rechtliche Grundlage sind bezeichnet"
           (!claim.isEmpty && !basis.isEmpty),
         fact source "Der Verstorbene war dem früheren Gesamtgut zur konkret bezeichneten Leistung von Ersatz verpflichtet" owed])]

structure EstateCoverage where
  formerEstate : String
  recoverySoughtBy : String
  againstHeirOrProperEstateParty : String
  charge : FormerChargeKey
  atReview : Tick
  legallyCorrectHeirOrEstateCounterparty : Evidence := .unknown
  exactCoverageObtainedOrObtainable : MeasuredAmount
  exhaustedLegalScopeOfCoverageIsKnown : Evidence := .unknown
  deriving Repr

structure DeceasedOffset where
  distribution : Distribution
  former : FormerChargedAmount
  estate : EstateCoverage
  deriving Repr

def DeceasedOffset.scope (a : DeceasedOffset) : Guard :=
  let r := a.distribution
  let source := a.former.origin.source
  let start := r.phase.original.review.death
  let estate := a.estate
  .all [
    r.pending source,a.former.belongs r,
    (if estate.formerEstate != start.estateId || estate.recoverySoughtBy != start.survivor ||
        estate.charge != a.former.origin.key || estate.atReview != r.point.atTime then
      gap source "Deckung wurde für genau diese ursprüngliche Belastung, bei der richtigen Nachlassseite und durch den Überlebenden geprüft"
     else .all [
       .check "Der festgestellte Erbe oder die rechtlich verantwortliche Nachlassseite ist bezeichnet"
         !estate.againstHeirOrProperEstateParty.isEmpty,
       fact source "Der konkret geprüfte Anspruch wurde gegenüber der für diese Nachlassverbindlichkeit zuständigen Nachlassseite beurteilt"
         estate.legallyCorrectHeirOrEstateCounterparty,
       fact source "Rechtlich mögliche und tatsächlich bereits erhaltene Deckung für genau diesen Anspruch sind zusammen vollständig festgestellt"
         estate.exhaustedLegalScopeOfCoverageIsKnown])]

def DeceasedOffset.uncoveredCents (a : DeceasedOffset) : Nat :=
  a.former.amount.cents - a.estate.exactCoverageObtainedOrObtainable.cents

def DeceasedOffset.quantified (a : DeceasedOffset) : Guard :=
  let source := a.former.origin.source
  let amounts := Guard.all [
    a.scope,
    a.former.amount.checked source "Der für die ursprüngliche Eigenlast oder Ersatzpflicht noch maßgebliche Betrag ist ermittelt",
    fact source "Unabhängig von der bezeichneten Erbendeckung sind auf diese Forderung bereits erbrachte andere Leistungen im Betrag berücksichtigt"
      a.former.amountStillRelevantAfterIndependentPerformance,
    a.estate.exactCoverageObtainedOrObtainable.checked source "Die genaue rechtlich verfügbare Deckung durch den Erben ist beziffert"]
  if amounts.established && a.former.amount.cents < a.estate.exactCoverageObtainedOrObtainable.cents then
    fact source "Für genau dieselbe Forderung ist eine Deckung oberhalb des bezifferten Anspruchs widersprüchlich angesetzt" .disputed
  else amounts

def DeceasedOffset.applies (a : DeceasedOffset) : Guard :=
  awaitedAmount a.quantified "Ein Teil der konkreten Belastung bleibt trotz Prüfung der Erbendeckung ungedeckt" (0 < a.uncoveredCents)

def DeceasedOffset.matches (a : DeceasedOffset) (s : Surplus) : Guard :=
  let original := a.distribution
  let supplied := s.ledger.distribution
  .all [a.applies,s.determined,
    .check "Angerechnet wird auf die konkret bestimmte Hälfte derselben Auseinandersetzung und Bewertung"
      (sameContinuation original.phase.original supplied.phase.original && original.point.atTime == supplied.point.atTime &&
        original.phase.ending.formal.effectsAt.time == supplied.phase.ending.formal.effectsAt.time)]

def DeceasedOffset.creditHalfCents (a : DeceasedOffset) (s : Surplus) : Nat :=
  min (2 * a.uncoveredCents) s.halfInHalfCents

def DeceasedOffset.rules (a : DeceasedOffset) (s : Surplus) : List (Branch String) :=
  let source := a.former.origin.source
  let r := a.distribution
  let subject := r.subject ++ " / " ++ a.former.origin.id
  let date := some r.point.atTime
  [emit "nur-ungedeckte-urspruengliche-belastung-der-abkoemmlingsseite-zurechnen" subject
    (if a.quantified.established then s!"Nach Berücksichtigung der rechtlich verfügbaren Deckung bleiben {a.uncoveredCents} Cent anzurechnen."
     else "Der auf die Gruppe der Anteilsberechtigten anzurechnende Betrag richtet sich nach dem durch den Erben nicht deckbaren Teil.")
    [source] a.applies date,
   emit "ungedeckte-belastung-auf-konkrete-haelfte-angerechnet" subject
    (if (a.matches s).established then s!"Auf die konkret verfügbare Hälfte sind {halfCentsLabel (a.creditHalfCents s)} anzurechnen."
     else "Die Anrechnung auf die tatsächlich festgestellte Hälfte setzt einen bestätigten ungedeckten Betrag voraus.")
    [source] (awaitedAmount (a.matches s) "Auf die ermittelte Hälfte kann ein positiver Betrag angerechnet werden"
      (0 < a.creditHalfCents s)) date]

structure WaiverPayment where
  amount : MeasuredAmount
  payment : String
  whenPaid : Event
  toWhom : String
  pool : String
  toSettleThisWaiver : Evidence := .unknown
  actuallyGrantedFromPreciselyThisPool : Evidence := .unknown
  afterEntryWithinSameTick : Evidence := .unknown
  deriving Repr

structure WaiverCompensation where
  distribution : Distribution
  waiver : WaiverReview
  payment : WaiverPayment
  deriving Repr

def WaiverCompensation.subject (r : WaiverCompensation) : String :=
  r.distribution.subject ++ " / " ++ r.payment.payment

def WaiverCompensation.applies (r : WaiverCompensation) : Guard :=
  let c := r.distribution.phase.original
  let x := r.waiver.exit
  let p := r.payment
  .all [
    r.distribution.pending restoresPoolSource,
    .check "Zahlung, Empfänger, ausscheidende Person und fortgesetzte Vermögensmasse sind einander zugeordnet"
      (!p.payment.isEmpty && sameContinuation x.context c && p.toWhom == x.previous.person && p.pool == c.continuedPool),
    r.waiver.effective,
    x.triggered.byCutoff restoresPoolSource "Der Verzicht war für die konkret bezeichnete Anteilsposition bis zur Abrechnung wirksam" r.distribution.point.atTime,
    p.whenPaid.byCutoff restoresPoolSource "Die Zuwendung wurde zugunsten der konkret verzichtenden Person tatsächlich erbracht" r.distribution.point.atTime,
    (match c.review.death.died.time,p.whenPaid.time with
     | some entered,some paid =>
       if entered == paid then fact restoresPoolSource "Die Leistung wurde innerhalb derselben Marke nach Eintritt dieser Fortsetzung erbracht"
         p.afterEntryWithinSameTick
       else .check "Die Leistung erfolgte nach Entstehung der konkret bezeichneten fortgesetzten Masse" (entered < paid)
     | _,_ => gap restoresPoolSource "Entstehung der fortgesetzten Masse und konkrete Auszahlung sind zeitlich zugeordnet"),
    fact restoresPoolSource "Die Leistung ist konkret als Abfindung für den wirksamen Verzicht auf diesen Anteil belegt" p.toSettleThisWaiver,
    fact restoresPoolSource "Die Zahlung ist aus dem bezeichneten Gesamtgut gewährt worden" p.actuallyGrantedFromPreciselyThisPool]

inductive CompensationEffect where
  | includeInPool | debitDescendants
  deriving BEq, Repr

def CompensationEffect.label : CompensationEffect → String
  | .includeInPool => "Einrechnung in das Gesamtgut"
  | .debitDescendants => "Anrechnung auf die Abkömmlingshälfte"

def CompensationEffect.source : CompensationEffect → String
  | .includeInPool => restoresPoolSource
  | .debitDescendants => descendentDebitSource

structure AlteredEffects where
  effects : List CompensationEffect
  listCoversThisAgreementCompletely : Evidence := .unknown
  deriving Repr

def AlteredEffects.covers (a : AlteredEffects) (e : CompensationEffect) : Guard :=
  if a.effects.contains e then .top
  else if a.listCoversThisAgreementCompletely == .yes then .bottom
  else if a.listCoversThisAgreementCompletely == .disputed then
    fact departureSource ("Ob die Abrede die " ++ e.label ++ " erfasst, ist streitig") .disputed
  else gap departureSource ("Ob die Abrede die " ++ e.label ++ " erfasst, ist geprüft")

structure CompensationAgreement where
  agreement : String
  pool : String
  payment : String
  closed : Event
  others : InterestRoster
  signatures : List WaiverSignature
  acceptedBySurvivor : Evidence := .unknown
  actuallyNotarized : Evidence := .unknown
  legalDepartureForThisPayment : Evidence := .unknown
  permittedVariation : AlteredEffects
  predecessorEntryWithinSharedTickAlreadyOccurred : Evidence := .unknown
  signedBeforeEndWithinSameTick : Evidence := .unknown
  deriving Repr

def CompensationAgreement.signed (a : CompensationAgreement) (person : String) (atTime : Tick) : Guard :=
  let selected := a.signatures.filter fun s => s.participant == person && s.document == a.agreement &&
    s.atTime ≤ atTime && !s.individualNotarialInstrument.isEmpty
  if selected.isEmpty then gap departureSource "Rechtlich wirksame Mitwirkung dieses übrigen Abkömmlings ist notariell zugeordnet"
  else fact departureSource "Für die konkret noch beteiligte Person war ihre zugeordnete notarielle Erklärung bei Abschluss bindend"
    (descendanceEvidence (selected.map (·.boundAtConclusion)))

def CompensationAgreement.bound (a : CompensationAgreement) (cmp : WaiverCompensation) : Guard :=
  let d := cmp.distribution
  let x := cmp.waiver.exit
  let c := d.phase.original
  let source := departureSource
  let others := a.others.people.filter (· != x.previous.person)
  .all [d.pending source,
    .check "Die notarielle Abrede betrifft genau diese Abfindung und dieselbe fortgesetzte Gütergemeinschaft"
      (!a.agreement.isEmpty && a.pool == d.subject && a.payment == cmp.payment.payment),
    a.closed.byCutoff source "Die auf diese Abfindung bezogene notarielle Abrede ist bis zur Abrechnung abgeschlossen"
      d.point.atTime,
    fact source "Der Überlebende hat der bezeichneten Abrede rechtswirksam zugestimmt" a.acceptedBySurvivor,
    fact notarialSource "Die Abrede mit diesem geprüften Anwendungsumfang wurde notariell beurkundet" a.actuallyNotarized,
    fact source "Die konkrete Abweichung von den gesetzlichen Verrechnungsregeln betrifft genau diese Abfindung"
      a.legalDepartureForThisPayment,
    fact source "Alle bei Abschluss übrigen anteilsberechtigten Abkömmlinge dieser Gütergemeinschaft sind vollständig identifiziert"
      a.others.allRemainingLegallyIdentified,
    (match c.review.death.died.time,a.closed.time,d.phase.ending.formal.effectsAt.time with
     | some entered,some closed,some ended =>
       .all [
         (if entered == closed then fact source "Die Abrede folgte innerhalb der Anfangsmarke auf den Eintritt der Fortsetzung"
            a.predecessorEntryWithinSharedTickAlreadyOccurred
          else .check "Der konkret abgeschlossene Vertrag folgt dem ersten Todesfall und Eintritt der Fortsetzung" (entered < closed)),
         (if closed == ended then fact source "Die Abrede wurde innerhalb derselben Zeitmarke vor der rechtlichen Aufhebung wirksam abgeschlossen"
            a.signedBeforeEndWithinSameTick
          else .check "Der konkret abgeschlossene Vertrag liegt vor der Beendigung der fortgesetzten Gütergemeinschaft" (closed < ended)),
         (if others.isEmpty then
            if a.others.allRemainingLegallyIdentified == .yes then .bottom
            else gap source "Der weitere konkret am Vertrag beteiligte Abkömmling ist bestimmt"
          else .all (others.map fun person =>
            .all [a.others.forPerson c x.previous.person closed person source,a.signed person closed]))]
     | _,_,_ => gap source "Eintritt der Fortsetzung, früherer Vertragsschluss und tatsächliche Beendigung sind zeitlich zugeordnet")]

def CompensationAgreement.followingMember (a : CompensationAgreement) (cmp : WaiverCompensation)
    (other : ContinuedInterest) (laterWithinSameTick beforeEndWithinSameTick : Evidence) : Guard :=
  let r := cmp.distribution
  let source := laterMembersSource
  .all [a.bound cmp,
    .check "Die spätere Anteilsposition ist von der konkret verzichtenden Person verschieden" (other.person != cmp.waiver.exit.previous.person),
    (match a.closed.time,r.phase.ending.formal.effectsAt.time,other.origin with
     | some closed,some endDate,.earlierReplacement _ arrived _ =>
       .all [other.qualified r.phase.original endDate source,
         (match arrived.time with
          | some added => .all [
            (if closed == added then fact source "Der rechtlich zugeordnete Abkömmling trat erst nach Abschluss innerhalb derselben Zeitmarke ein"
               laterWithinSameTick
             else .check "Der konkrete Eintritt in diese Fortsetzung erfolgte nach Abschluss der notariellen Abrede" (closed < added)),
            (if added == endDate then fact source "Der Abkömmling trat innerhalb der Endmarke noch vor Beendigung bei" beforeEndWithinSameTick
             else .check "Der Eintritt liegt noch im Zeitraum der fortgesetzten Gütergemeinschaft" (added < endDate))]
          | none => gap source "Eintritt des konkreten Abkömmlings in die fortgesetzte Gütergemeinschaft ist zeitlich bestimmt")]
     | _,_,.atFirstDeath => .bottom
     | _,_,.disputed => fact source "Der zeitliche Zugang des konkreten Abkömmlings ist streitig" .disputed
     | _,_,_ => gap source "Notarieller Vertrag und konkreter späterer Eintritt sind zeitlich zugeordnet")]

def CompensationAgreement.rules (a : CompensationAgreement) (cmp : WaiverCompensation)
    (later : ContinuedInterest) (laterWithinSameTick beforeEndWithinSameTick : Evidence := .unknown) : List (Branch String) :=
  let title := cmp.subject ++ " / " ++ a.agreement
  [emit "notarielle-abfindungsabrede-vor-aufhebung" title
    "Der Überlebende und die konkret übrigen Anteilsberechtigten haben vor Aufhebung eine wirksame abweichende Abfindungsabrede getroffen."
    [departureSource,notarialSource] (a.bound cmp) a.closed.time,
   emit "abweichende-abfindungsabrede-bindet-spaeter-eingetretenen-abkoemmling" (title ++ " / " ++ later.person)
    "Die wirksame frühere Abrede gilt auch für den konkret später eingetretenen anteilsberechtigten Abkömmling."
    [laterMembersSource] (a.followingMember cmp later laterWithinSameTick beforeEndWithinSameTick)
    (match later.origin with | .earlierReplacement _ arrived _ => arrived.time | _ => none)]

structure SeparatelyQualifiedSettlementAgreement where
  deed : String
  pool : String
  compensation : String
  effects : AlteredEffects
  applicableLegalBasis : String
  legallyOverridesTheSpecifiedEffects : Evidence := .unknown
  deriving Repr

def SeparatelyQualifiedSettlementAgreement.operativeEffect (a : SeparatelyQualifiedSettlementAgreement)
    (cmp : WaiverCompensation) (e : CompensationEffect) : Guard := .all [
  .check "Die auf eigenständiger Grundlage geprüfte Abrede bezeichnet dieselbe Masse und dieselbe Abfindung"
    (!a.deed.isEmpty && !a.applicableLegalBasis.isEmpty && a.pool == cmp.distribution.subject && a.compensation == cmp.payment.payment),
  fact departureSource "Die konkret geprüfte Auseinandersetzungsabrede wirkt nach ihrem eigenen Rechtsgrund auf diesen Posten ein"
    a.legallyOverridesTheSpecifiedEffects,
  a.effects.covers e]

inductive CompensationPlan where
  | noDeparture (fullyEstablishedAbsenceOfOperativeAlternativeForThisPosition : Evidence)
  | notarialDeparture (agreement : CompensationAgreement) (completeForThisSpecificPosition : Evidence)
  | separatelyReviewedSettlement (agreement : SeparatelyQualifiedSettlementAgreement)
  | unknown | disputed
  deriving Repr

def CompensationPlan.displacement (p : CompensationPlan) (cmp : WaiverCompensation) (effect : CompensationEffect) : Guard :=
  match p with
  | .noDeparture .yes => .bottom
  | .noDeparture .disputed => fact departureSource "Das Fehlen der behaupteten wirksamen Abrede ist streitig" .disputed
  | .noDeparture _ => gap departureSource "Eine wirksame und auf diese Abfindung bezogene abweichende Abrede ist gesondert festgestellt"
  | .notarialDeparture a complete =>
    let closingAfterEnd : Bool :=
      match a.closed.time,cmp.distribution.phase.ending.formal.effectsAt.time with
      | some closed,some ended => decide (ended < closed)
      | _,_ => false
    let review := Guard.all [a.bound cmp,a.permittedVariation.covers effect]
    if closingAfterEnd then gap departureSource "Die spätere Abrede ist außerhalb der vorgezogenen Regelung auf eigener Rechtsgrundlage zu prüfen"
    else if review.established || complete == .yes || !review.established false then review
    else if complete == .disputed then fact departureSource "Die Ausschließlichkeit der geprüften Vertragsakte ist streitig" .disputed
    else gap departureSource "Für diese Wirkung ist keine abschließend geprüfte abweichende Abrede festgestellt"
  | .separatelyReviewedSettlement a => a.operativeEffect cmp effect
  | .unknown => gap departureSource "Ein abweichender für diese Abfindung wirksamer Vertrag ist geprüft"
  | .disputed => fact departureSource "Eine abweichende Regelung gerade dieser Abfindung ist streitig" .disputed

structure RestatedSurplus where
  compensation : WaiverCompensation
  withoutPriorCompensation : Surplus
  plan : CompensationPlan
  alreadyPaidAmountNotYetInLedger : Evidence := .unknown
  deriving Repr

def RestatedSurplus.scope (r : RestatedSurplus) : Guard :=
  let s := r.withoutPriorCompensation.ledger.distribution
  let d := r.compensation.distribution
  .all [r.compensation.applies,
    .check "Die Abfindung und die Abrechnung betreffen dieselbe nach Beendigung abzurechnende Masse"
      (sameContinuation s.phase.original d.phase.original && s.point.atTime == d.point.atTime &&
        s.phase.ending.formal.effectsAt.time == d.phase.ending.formal.effectsAt.time)]

def RestatedSurplus.statutoryFor (r : RestatedSurplus) (effect : CompensationEffect) : Guard :=
  .all [r.scope,.deny (r.plan.displacement r.compensation effect)]

def RestatedSurplus.amountsReady (r : RestatedSurplus) : Guard := .all [
  r.scope,r.withoutPriorCompensation.determined,
  r.compensation.payment.amount.positive restoresPoolSource "Der konkrete Abfindungsbetrag ist festgestellt",
  fact restoresPoolSource "Die tatsächlich gewährte Abfindung ist vor der gesetzlichen Hinzurechnung in der vorgelegten Basis noch nicht enthalten"
    r.alreadyPaidAmountNotYetInLedger]

def RestatedSurplus.statutory (r : RestatedSurplus) : Guard :=
  .all [r.statutoryFor .includeInPool,r.statutoryFor .debitDescendants,r.amountsReady]

def RestatedSurplus.reconstructedCents (r : RestatedSurplus) : Nat :=
  r.withoutPriorCompensation.halfInHalfCents + r.compensation.payment.amount.cents

def RestatedSurplus.descendantNetHalfCents (r : RestatedSurplus) : Nat :=
  r.reconstructedCents - 2 * r.compensation.payment.amount.cents

def RestatedSurplus.uncoveredDebitHalfCents (r : RestatedSurplus) : Nat :=
  2 * r.compensation.payment.amount.cents - r.reconstructedCents

def RestatedSurplus.departureRule (r : RestatedSurplus) (effect : CompensationEffect) : Branch String :=
  let subject := r.compensation.subject ++ " / " ++ effect.label
  let sources := match r.plan with
    | .notarialDeparture .. => [effect.source,departureSource,notarialSource]
    | _ => [effect.source,departureSource]
  emit "abweichende-abrede-verdraengt-diese-rechenoperation" subject
    "Die nachgewiesene Abrede greift für diese konkrete Verrechnungswirkung in dem geprüften Umfang."
    sources (.all [r.scope,r.plan.displacement r.compensation effect]) (some r.compensation.distribution.point.atTime)

def RestatedSurplus.rules (r : RestatedSurplus) : List (Branch String) :=
  let subject := r.compensation.subject
  let time := some r.compensation.distribution.point.atTime
  let included := Guard.all [r.statutoryFor .includeInPool,r.amountsReady]
  [emit "abfindung-fuer-verzicht-in-gesamtgut-einrechnen" subject
    "Die konkret gewährte Abfindung wird bei gesetzlicher Abrechnung dem Gesamtgut hinzugerechnet."
    [restoresPoolSource] (r.statutoryFor .includeInPool) time,
   emit "abfindung-auf-die-haelfte-der-abkoemmlinge-anrechnen" subject
    "Die aus der Masse gezahlte Abfindung wird auf die gemeinsame Hälfte der Anteilsberechtigten angerechnet."
    [descendentDebitSource] (r.statutoryFor .debitDescendants) time,
   emit "um-abfindung-ergaenzter-gesamtwert-beziffert" subject
    (if included.established then s!"Nach Hinzurechnung der ausgezahlten Abfindung beträgt der rechnerische Gesamtwert {r.reconstructedCents} Cent."
     else "Die Einrechnung bis zum genauen Gesamtwert setzt die bezifferte Abfindung und die bestätigte Ausgangsmasse voraus.")
    [restoresPoolSource] included time,
   emit "rest-der-abkoemmlingshaelfte-nach-anrechnung-beziffert" subject
    (if r.statutory.established then s!"Nach Hinzurechnung und Anrechnung erhält die Gruppe noch {halfCentsLabel r.descendantNetHalfCents} aus dieser Hälfte."
     else "Die Resthöhe hängt vom endgültigen Halbanteil und der anrechenbaren Höhe der ausgezahlten Abfindung ab.")
    [descendentDebitSource] r.statutory time,
   r.departureRule .includeInPool, r.departureRule .debitDescendants,
   emit "abfindung-uebersteigt-die-errechnete-abkoemmlingshaelfte" subject
    (if r.statutory.established then
      s!"Ein rechnerischer Anrechnungsüberhang von {halfCentsLabel r.uncoveredDebitHalfCents} bleibt. Seine weitere rechtliche Behandlung ist offen."
     else "Ein Überhang kann erst aus dem bestätigten rechnerischen Halbanteil und der bezifferten Abfindung bestimmt werden.")
    [descendentDebitSource]
    (awaitedAmount r.statutory "Die Abfindung übersteigt den für die Gruppe errechneten Halbanteil" (0 < r.uncoveredDebitHalfCents)) time]

end GermanLegalLean.BGB.ContinuedCommunityOffsets
