import GermanLegalLean.Statutes.BGB.PartnershipFormationAndSeat

namespace GermanLegalLean.BGB.PartnershipMemberContributions

open PartnershipFormationAndSeat
open PaidBusinessManagement (fact gap chronology ordered)
open PerformanceBreach (Occurrence)
open Obligations (Datum)
open Std.Internal (Rat mkRat)

abbrev deviationSource := "bgb.708.0.1.partner-agreement-may-deviate-within-chapter-subject-to-statute"
abbrev possibleContributionSource := "bgb.709.1.1.any-promotion-including-services-can-be-contribution"
abbrev equalContributionSource := "bgb.709.2.1.equal-contribution-in-residual-doubt"
abbrev stakeSource := "bgb.709.3.1.voting-profit-and-loss-by-agreed-participation"
abbrev valuesSource := "bgb.709.3.2.by-agreed-contribution-values-if-no-stakes-agreed"
abbrev equalSource := "bgb.709.3.3.equal-proportions-if-no-stakes-or-values-agreed"
abbrev increaseSource := "bgb.710.0.1.no-contribution-increase-without-member-consent"
abbrev exitDeficitSource := "bgb.710.0.2.exit-deficit-remains-unaffected"
abbrev liquidationDeficitSource := "bgb.710.0.2.liquidation-deficit-remains-unaffected"

inductive ChapterProvision where
  | section708 | section709 | section710 | section711 | section711a | section712 | section712a | section713
  | section714 | section715 | section715a | section715b | section716 | section717Paragraph1 | section717Remaining | section718
  deriving BEq, Repr

def ChapterProvision.appliesInEitherForm : ChapterProvision → Bool
  | .section712a | .section713 | .section715b | .section717Remaining => false
  | _ => true

inductive AllocationIssue where | voting | profit | loss
  deriving BEq, Repr

def AllocationIssue.text : AllocationIssue → String
  | .voting => "Stimmkraft" | .profit => "Gewinnanteil" | .loss => "Verlustanteil"

inductive DeviationIssue where
  | chapter (provision : ChapterProvision) | allocation (issue : AllocationIssue) | increaseWithoutConsent
  | excludeEmergencyManagement | denyPartnershipAction | restrictMemberInformation | excludeManagerReporting
  deriving BEq, Repr

def DeviationIssue.provision : DeviationIssue → ChapterProvision
  | .chapter r => r
  | .allocation _ => .section709
  | .increaseWithoutConsent => .section710
  | .excludeEmergencyManagement => .section715a
  | .denyPartnershipAction => .section715b
  | .restrictMemberInformation => .section717Paragraph1
  | .excludeManagerReporting => .section717Remaining

inductive StatutoryLimit where
  | noApplicableLimit (affirmativelyAssessed : Evidence)
  | precluded (citation : String) (appliesHere : Evidence)
  | unknown | disputed
  deriving Repr

def StatutoryLimit.permits (l : StatutoryLimit) : Guard :=
  match l with
  | .noApplicableLimit known =>
    if known == .yes then fact deviationSource "Keine gesetzliche Grenze steht genau dieser vertraglichen Abweichung entgegen" .yes
    else if known == .disputed then fact deviationSource "Gesetzliche Grenze dieser Vertragsabweichung ist streitig" known
    else gap deviationSource "Gesetzlicher Rahmen der konkret geprüften Vertragsabweichung"
  | .precluded cite known =>
    if cite.isEmpty then gap deviationSource "Die behauptete gesetzliche Grenze muss konkret bezeichnet sein"
    else if known == .yes then .deny (fact deviationSource s!"Die in {cite} bezeichnete gesetzliche Grenze erfasst diese Vertragsabweichung" known)
    else if known == .disputed then fact deviationSource s!"Reichweite der gesetzlichen Grenze aus {cite} ist streitig" known
    else gap deviationSource "Der vorgelegte einzelne Befund entscheidet noch nicht abschließend über die Dispositivität"
  | .unknown => gap deviationSource "Gesetzliche Grenze für die konkret betroffene Regel einschließlich zwingenden Rechts"
  | .disputed => fact deviationSource "Zulässigkeit dieser Vertragsabweichung ist streitig" .disputed

structure Deviation where
  ref : Ref
  issue : DeviationIssue
  clause : String
  adopted : Occurrence
  legallyAgreedForThisIssue : Evidence := .unknown
  remainsOperativeAtEvaluation : Evidence := .unknown
  afterFormationAtSameMarker : Evidence := .unknown
  effectiveAtEvaluationSharedMarker : Evidence := .unknown
  limit : StatutoryLimit := .unknown
  clausePreviouslyAgreedButAdoptedInThisContract : Evidence := .unknown
  informationNeededForTheMembersOwnRights : Evidence := .unknown
  deriving Repr

def Deviation.statutoryBoundary (a : Deviation) : Guard :=
  let prohibited := fun (label : String) => .deny (fact deviationSource label .yes)
  match a.issue with
  | .increaseWithoutConsent => .deny (fact increaseSource "Zur Erhöhung des konkret betroffenen Beitrags ist rechtlich wirksame Zustimmung erforderlich" .yes)
  | .excludeEmergencyManagement => prohibited "§ 715a Satz 2 erklärt eine Abrede unwirksam, die die gesetzliche Notgeschäftsführungsbefugnis ausschließt"
  | .denyPartnershipAction => prohibited "§ 715b Abs. 2 erklärt den Ausschluss oder eine gesetzwidrige Beschränkung des gesetzlichen Klagerechts für unwirksam"
  | .excludeManagerReporting => prohibited "§ 717 Abs. 2 Satz 2 erklärt den Ausschluss der Informations- und Rechenschaftspflichten der Geschäftsführenden für unwirksam"
  | .restrictMemberInformation =>
    let needed := fact deviationSource "Ausgeschlossene Information ist zur Wahrnehmung der eigenen Mitgliedschaftsrechte konkret erforderlich"
      a.informationNeededForTheMembersOwnRights
    if needed.established then .deny needed
    else if needed.established false then a.limit.permits
    else needed
  | .chapter .section715a | .chapter .section715b | .chapter .section717Paragraph1 | .chapter .section717Remaining =>
    gap deviationSource "Die konkret betroffene gesetzlich geschützte Befugnis beziehungsweise Pflicht muss in der Abweichungsakte bezeichnet werden"
  | _ => a.limit.permits

def Deviation.permitted (a : Deviation) (c : Company) (q : DeviationIssue) (atTime : Tick) : Guard :=
  if a.ref != c.formation.ref || a.issue != q then gap deviationSource "Abweichende Vereinbarung gehört zu genau dieser Gesellschaft und Rechtsfrage"
  else .all [
    (if q.provision.appliesInEitherForm then c.memberRulesApply atTime else c.canHoldRightsAndDebts atTime),
    .check "Abweichende gesellschaftsvertragliche Regelung und tatsächlicher Vereinbarungsvorgang sind bezeichnet"
      (!a.clause.isEmpty && !a.adopted.name.isEmpty),
    a.adopted.observed atTime "Die abweichende Vereinbarung ist tatsächlich gesellschaftsvertraglich getroffen" [deviationSource],
    chronology deviationSource [c.formation.founded,a.adopted],
    (if a.adopted.atTime < c.formation.founded.atTime then
      fact deviationSource "Die frühere Regelung wurde wirksam in genau diesen Gesellschaftsvertrag übernommen"
        a.clausePreviouslyAgreedButAdoptedInThisContract
    else followsOrSameEvent deviationSource "Abweichung gehört zur konkret geschlossenen Gesellschaftsvereinbarung"
      c.formation.founded a.adopted a.afterFormationAtSameMarker),
    (if atTime == a.adopted.atTime && a.adopted.name != c.formation.founded.name then
      fact deviationSource "Abweichung war im geprüften Moment bei gleicher Zeitmarke bereits wirksam" a.effectiveAtEvaluationSharedMarker else .top),
    fact deviationSource "Auslegung und Zustandekommen der Abrede tragen die konkret geprüfte Abweichung" a.legallyAgreedForThisIssue,
    fact deviationSource "Die abweichende Klausel galt für die konkrete Frage zum Prüfzeitpunkt" a.remainsOperativeAtEvaluation,
    a.statutoryBoundary]

inductive DefaultReview where
  | noOperativeDeviation (ref : Ref) (issue : DeviationIssue) (atTime : Tick) (reviewedHere : Evidence)
  | contractualDeviation (agreement : Deviation)
  | unknown | disputed
  deriving Repr

def DefaultReview.statutory (f : DefaultReview) (c : Company) (q : DeviationIssue) (atTime : Tick) : Guard :=
  match f with
  | .noOperativeDeviation ref issue reviewed known =>
    if ref != c.formation.ref || issue != q || reviewed != atTime then
      gap deviationSource "Vertragsprüfung gehört zur konkreten Gesellschaft, Rechtsfrage und zum maßgeblichen Zeitpunkt"
    else if known == .yes then fact deviationSource "Für diese Rechtsfrage gilt mangels wirksamer Abweichung die gesetzliche Ausgangsregel" known
    else if known == .disputed then fact deviationSource "Wirksame Abweichung vom gesetzlichen Maßstab ist streitig" known
    else gap deviationSource "Wirkung möglicher gesetzlicher Abweichung bei dieser konkreten Frage"
  | .contractualDeviation agreement =>
    let permitted := agreement.permitted c q atTime
    if permitted.established then .deny permitted
    else if permitted.established false then gap deviationSource "Unwirksamkeit einer einzelnen Abrede entscheidet noch nicht abschließend über die gesetzliche Ausgangsregel"
    else permitted
  | .unknown => gap deviationSource "Prüfung einer wirksamen gesellschaftsvertraglichen Abweichung zu dieser konkreten Frage"
  | .disputed => fact deviationSource "Geltung der gesetzlichen Ausgangsregel ist für diese Rechtsfrage streitig" .disputed

inductive ContributionKind where
  | money (currency : String) | asset (asset : String) | services (activity : String) | other (promotion : String)
  deriving Repr

def ContributionKind.identifiesContribution : ContributionKind → Bool
  | .money currency => !currency.isEmpty
  | .asset specification | .services specification | .other specification => !specification.isEmpty

structure Contribution where
  ref : Ref
  member : String
  agreed : Occurrence
  kind : ContributionKind
  jointlyAdvancesSpecifiedPurpose : Evidence := .unknown
  obligationLegallyAgreedInThisForm : Evidence := .unknown
  afterFormationAtSharedMarker : Evidence := .unknown
  deriving Repr

def Contribution.canBeOwed (o : Contribution) (c : Company) (m : Members) (atTime : Tick) : Guard := .all [
  m.matches c.formation atTime possibleContributionSource,
  .check "Beitragsart und verpflichtete Person gehören eindeutig zu dieser Gesellschaft"
    (o.ref == c.formation.ref && m.people.contains o.member && o.kind.identifiesContribution && !o.agreed.name.isEmpty),
  o.agreed.observed atTime "Konkrete Beitragspflicht ist tatsächlich vereinbart" [possibleContributionSource],
  chronology possibleContributionSource [c.formation.founded,o.agreed],
  followsOrSameEvent possibleContributionSource "Beitrag wurde im konkret wirksamen Gesellschaftsvertrag oder später vereinbart"
    c.formation.founded o.agreed o.afterFormationAtSharedMarker,
  fact possibleContributionSource "Genau diese Geld-, Sach-, Dienst- oder andere Leistung fördert den gemeinsamen Gesellschaftszweck"
    o.jointlyAdvancesSpecifiedPurpose,
  fact possibleContributionSource "Die bestätigte Pflicht zur bezeichneten Leistung gehört wirksam zu diesem Gesellschaftsverhältnis"
    o.obligationLegallyAgreedInThisForm]

structure ContributionEquality where
  membership : Members
  atTime : Tick
  contractReview : DefaultReview
  adoptedObligations : List Contribution
  comparableKindForThisEqualization : Evidence := .unknown
  genuineResidualDoubtHowMuchMembersOwe : Evidence := .unknown
  deriving Repr

def ContributionEquality.owesEqualContributions (r : ContributionEquality) (c : Company) : Guard := .all [
  r.membership.matches c.formation r.atTime equalContributionSource,
  r.contractReview.statutory c (.chapter .section709) r.atTime,
  .check "Gleichheit betrifft genau die Mitglieder, die bereits eine konkret bezeichnete Beitragspflicht übernommen haben"
    (distinctPeople (r.adoptedObligations.map (·.member)) && r.adoptedObligations.length == r.membership.people.length &&
      r.membership.people.all (fun person => r.adoptedObligations.any (·.member == person))),
  .all (r.adoptedObligations.map (fun duty => duty.canBeOwed c r.membership r.atTime)),
  fact equalContributionSource "Zur geprüften Beitragsgleichheit sind die bereits übernommenen Pflichten qualitativ als gleichartig zu beurteilen"
    r.comparableKindForThisEqualization,
  fact equalContributionSource "Nach Auslegung besteht der rechtlich erhebliche Zweifel über die Beiträge der konkret bezeichneten Mitglieder"
    r.genuineResidualDoubtHowMuchMembersOwe]

structure Weight where
  byMember : String
  recordedAmount : Datum Rat
  deriving Repr

structure WeightTable where
  ref : Ref
  agreed : Occurrence
  rows : List Weight
  legallyAppliesToThisAllocation : Evidence := .unknown
  weightsAreComparableForThisPurpose : Evidence := .unknown
  afterFormationAtSharedMarker : Evidence := .unknown
  alreadyAppliesAtEvaluationSharedMarker : Evidence := .unknown
  deriving Repr

def WeightTable.amounts (t : WeightTable) : Option (List (String × Rat)) :=
  t.rows.mapM fun row => match row.recordedAmount with
    | .found number => some (row.byMember,number)
    | _ => none

def WeightTable.bindingAt (t : WeightTable) (c : Company) (atTime : Tick) (source : String) : Guard :=
  if t.ref != c.formation.ref then gap source "Vereinbarte Werte betreffen eine andere Gesellschaft"
  else .all [
    .check "Vorgang, in dem die Gesellschafter Beteiligungsverhältnisse oder Beitragswerte vereinbarten, ist bezeichnet" !t.agreed.name.isEmpty,
    t.agreed.observed atTime "Maßgebliche Beteiligungsverhältnisse oder Beitragswerte sind bei dieser Verteilung bereits vereinbart" [source],
    chronology source [c.formation.founded,t.agreed],
    followsOrSameEvent source "Werte sind bei Gründung oder später zu diesem Gesellschaftsvertrag festgelegt"
      c.formation.founded t.agreed t.afterFormationAtSharedMarker,
    (if atTime == t.agreed.atTime && t.agreed.name != c.formation.founded.name then
      fact source "Die Werte sind für den konkreten Vorgang bei gleicher Zeitmarke bereits wirksam" t.alreadyAppliesAtEvaluationSharedMarker else .top),
    fact source "Vereinbarung bindet die konkret geprüfte Verteilung" t.legallyAppliesToThisAllocation]

def WeightTable.withRatio (t : WeightTable) (c : Company) (members : Members) (atTime : Tick) (member source : String)
    (next : Rat → Guard) : Guard :=
  let inputs := Guard.all [members.matches c.formation atTime source,
    t.bindingAt c atTime source,
    .check "Gewichte sind eindeutig genau dem bestätigten vollständigen Mitgliederkreis zugeordnet"
      (distinctPeople (t.rows.map (·.byMember)) && t.rows.length == members.people.length &&
        members.people.all (fun who => t.rows.any (·.byMember == who)) && members.people.contains member),
    fact source "Die festgestellten Gewichte sind für diese rechtliche Vergleichsfrage tatsächlich vergleichbar" t.weightsAreComparableForThisPurpose,
    .all (t.rows.map (fun w => w.recordedAmount.checked s!"Vergleichswert für den Gesellschafter {w.byMember}" [source] fun n =>
      .check "Gewicht ist nicht negativ" (n ≥ 0)))]
  if !inputs.established then inputs
  else .all [inputs,
    match t.amounts with
    | none => gap source "Sämtliche Bezugsgewichte für die konkret erfassten Gesellschafter"
    | some rows =>
      let denominator := rows.foldl (fun n row => n + row.2) 0
      if denominator ≤ 0 then .check "Die Summe der vereinbarten Bezugsgrößen ist positiv" false
      else match rows.find? (fun row => row.1 == member) with
        | none => .bottom
        | some (_,weight) => next (weight / denominator)]

private def withoutApplicableWeights (d : Datum (Option WeightTable)) (c : Company) (atTime : Tick)
    (source description : String) (otherwise : Unit → Guard) : Guard :=
  d.checked description [source] fun
    | none => otherwise ()
    | some table =>
      let applies := table.bindingAt c atTime source
      if applies.established then .deny applies
      else if applies.established false then gap source "Eine spätere oder unzureichende einzelne Vereinbarung klärt frühere oder andere Vereinbarungen nicht"
      else applies

structure QuotaReview where
  membership : Members
  atTime : Tick
  issue : AllocationIssue
  deviation : DefaultReview
  stakeAgreement : Datum (Option WeightTable)
  agreedContributionValues : Datum (Option WeightTable)
  deriving Repr

def QuotaReview.bound (q : QuotaReview) (c : Company) (member source : String) : Guard := .all [
  q.membership.matches c.formation q.atTime source,
  .check s!"Geprüfte Frage {q.issue.text} betrifft ein tatsächlich beteiligtes Mitglied" (q.membership.people.contains member),
  q.deviation.statutory c (.allocation q.issue) q.atTime]

def QuotaReview.byStakes (q : QuotaReview) (c : Company) (member : String) (next : Rat → Guard) : Guard := .all [
  q.bound c member stakeSource,
  q.stakeAgreement.checked "Vereinbarte Beteiligungsverhältnisse für die konkrete Verteilung" [stakeSource] fun
    | none => .bottom
    | some table => table.withRatio c q.membership q.atTime member stakeSource next]

def QuotaReview.byValues (q : QuotaReview) (c : Company) (member : String) (next : Rat → Guard) : Guard := .all [
  q.bound c member valuesSource,
  withoutApplicableWeights q.stakeAgreement c q.atTime valuesSource "Keine vereinbarten Beteiligungsverhältnisse im rechtlich geprüften Vertragsstand" fun _ =>
    q.agreedContributionValues.checked "Vereinbarte vergleichbare Werte der Beiträge" [valuesSource] fun
      | none => .bottom
      | some table => table.withRatio c q.membership q.atTime member valuesSource next]

def QuotaReview.equal (q : QuotaReview) (c : Company) (member : String) (next : Rat → Guard) : Guard := .all [
  q.bound c member equalSource,
  withoutApplicableWeights q.stakeAgreement c q.atTime equalSource "Geprüftes Fehlen vereinbarter Beteiligungsverhältnisse" fun _ =>
    withoutApplicableWeights q.agreedContributionValues c q.atTime equalSource "Geprüftes Fehlen vereinbarter Beitragswerte" fun _ =>
      next (mkRat 1 q.membership.people.length)]

def QuotaReview.withStatutoryQuota (q : QuotaReview) (c : Company) (member : String) (next : Rat → Guard) : Guard :=
  .any [q.byStakes c member next,q.byValues c member next,q.equal c member next]

structure Increase where
  ref : Ref
  member : String
  proposal : String
  assertedAt : Occurrence
  genuinelyIncreasesThatPersonsExistingObligation : Evidence := .unknown
  legallyCreatesIncreasedObligationWithNecessaryConsent : Evidence := .unknown
  deriving Repr

structure IncreaseConsent where
  ref : Ref
  member : String
  proposal : String
  tookEffect : Occurrence
  legallyCoversThisIndividualIncrease : Evidence := .unknown
  givenBeforeEffectAtSharedMarker : Evidence := .unknown
  deriving Repr

def IncreaseConsent.matches (r : IncreaseConsent) (m : Increase) (c : Company) : Guard :=
  if r.ref != m.ref || r.member != m.member || r.proposal != m.proposal then
    gap increaseSource "Zustimmung gehört nicht zu diesem Gesellschafter und genau der konkret geprüften Beitragserhöhung"
  else .all [
    .check "Rechtlich wirksame Zustimmung ist einem tatsächlichen Vorgang zugeordnet" !r.tookEffect.name.isEmpty,
    r.tookEffect.observed c.formation.asOf "Zustimmung des konkret betroffenen Gesellschafters ist wirksam geworden" [increaseSource],
    chronology increaseSource [c.formation.founded,m.assertedAt,r.tookEffect],
    followsOrSameEvent increaseSource "Zustimmung wirkt spätestens im Zeitpunkt des behaupteten Wirksamwerdens der Beitragserhöhung"
      r.tookEffect m.assertedAt r.givenBeforeEffectAtSharedMarker,
    fact increaseSource "Die bestätigte Zustimmung erfasst rechtlich genau diese konkrete Beitragserhöhung" r.legallyCoversThisIndividualIncrease]

def Increase.requiresConsent (m : Increase) (c : Company) (members : Members) : Guard := .all [
  members.matches c.formation m.assertedAt.atTime increaseSource,
  .check "Erhöhungsmaßnahme betrifft eine konkrete Beitragspflicht eines Mitglieds in genau dieser Gesellschaft"
    (m.ref == c.formation.ref && members.people.contains m.member && !m.proposal.isEmpty && !m.assertedAt.name.isEmpty),
  m.assertedAt.observed c.formation.asOf "Konkrete Beitragserhöhung wird für diesen Zeitpunkt beansprucht" [increaseSource],
  chronology increaseSource [c.formation.founded,m.assertedAt],
  fact increaseSource "Maßnahme erhöht die tatsächlich schon bestehende Beitragspflicht dieses Gesellschafters"
    m.genuinelyIncreasesThatPersonsExistingObligation]

def Increase.effectiveWithConsent (m : Increase) (c : Company) (members : Members) (r : Datum (Option IncreaseConsent)) : Guard := .all [
  m.requiresConsent c members,
  r.checked "Wirksame tatsächlich erteilte Zustimmung des betroffenen Gesellschafters" [increaseSource] fun
    | none => .bottom
    | some consent => consent.matches m c,
  fact increaseSource "Die konkret eingeordnete Maßnahme kann bei wirksamer Zustimmung die Beitragspflicht tatsächlich erhöhen"
    m.legallyCreatesIncreasedObligationWithNecessaryConsent]

inductive DeficitKind where | onExit | inLiquidation
  deriving BEq, Repr

structure DeficitReview where
  ref : Ref
  affectedPartner : String
  lossId : String
  ground : DeficitKind
  occurred : Occurrence
  actuallyQualifiesUnderTheIdentifiedDeficitStatute : Evidence := .unknown
  deriving Repr

def DeficitReview.unaffectedByIncreaseRule (p : DeficitReview) (c : Company) (expected : DeficitKind) : Guard :=
  let source := if expected == .onExit then exitDeficitSource else liquidationDeficitSource
  .all [c.canHoldRightsAndDebts p.occurred.atTime,
    .check "Fehlbetrag nach Ausscheiden oder in Liquidation betrifft den konkreten Gesellschafter in dieser Gesellschaft"
      (p.ref == c.formation.ref && p.ground == expected && !p.affectedPartner.isEmpty && !p.lossId.isEmpty && !p.occurred.name.isEmpty),
    p.occurred.observed c.formation.asOf "Eigenständiger maßgeblicher Zeitpunkt des konkret geprüften Fehlbetrags" [source],
    chronology source [c.formation.founded,p.occurred],
    fact source "Die Voraussetzungen der konkret bezeichneten Fehlbetragsnorm sind für diese Person und diesen Betrag eigenständig beurteilt"
      p.actuallyQualifiesUnderTheIdentifiedDeficitStatute]

end GermanLegalLean.BGB.PartnershipMemberContributions
