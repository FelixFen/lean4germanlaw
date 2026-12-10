import GermanLegalLean.Statutes.HGB.SilentPartnership

namespace GermanLegalLean.HGB.SilentPartnershipTermination

open BGB.AvoidanceGrounds (Moment Observation)
open SilentPartnership (Participation)

abbrev memberSource := "hgb.234.1.1.termination-by-partner"
abbrev creditorSource := "hgb.234.1.1.termination-by-silent-partners-creditor"
abbrev deathSource := "hgb.234.2.1.silent-partners-death-does-not-dissolve"

inductive Duration where
  | indefinite | fixed (endAt : Moment) | forLife | unresolved
  deriving Repr

structure Notice where
  participation : Participation
  actor : String
  delivered : Observation
  declarationEffective : Evidence
  deliveredToRequiredRecipient : Evidence
  participationInForceAtDelivery : Evidence
  deriving Repr

def Notice.scope (n : Notice) (source : String) : Guard :=
  .all [
    n.participation.inScope source,
    .check "Die kündigende Person ist bestimmt" (!n.actor.isEmpty),
    .fact "Eine wirksame, auf diese stille Gesellschaft bezogene Kündigungserklärung liegt vor"
      n.declarationEffective [source],
    .fact "Die Erklärung ist an den für diese stille Beteiligung erforderlichen Empfänger gerichtet"
      n.deliveredToRequiredRecipient [source],
    .fact "Die stille Gesellschaft bestand bei Zugang der Kündigung"
      n.participationInForceAtDelivery [source],
    n.delivered.seen n.participation.operation.atTime "Der Zugang der Kündigung ist bis zum Prüfzeitpunkt erfolgt"
      [source]]

def Notice.byPartner (n : Notice) : Guard :=
  .all [
    n.scope memberSource,
    .check "Die Erklärung stammt vom Geschäftsinhaber oder vom stillen Gesellschafter"
      (n.actor == n.participation.operation.business.operator || n.actor == n.participation.partner)]

structure FiscalEnd where
  day : BGB.Deadlines.Date
  isActualFiscalYearEnd : Evidence
  deriving Repr

private def withinCalendarMonths
    (start endAt : Moment) (months : Nat) (source : String) : Guard :=
  match BGB.Deadlines.periodEnd start.day .event (.months months) with
  | .ok bound => .check ("Das Ereignis liegt innerhalb der Monatsfrist bis einschließlich " ++
        BGB.Deadlines.dateText bound.lastDay)
      (start.noLaterThan endAt && (compare endAt.day bound.lastDay).isLE)
  | .error _ => .fact "Die maßgebliche Monatsfrist konnte nicht bestimmt werden" .unknown [source]

def Notice.sixMonthsToFiscalEnd (n : Notice) (target : FiscalEnd) (source : String) : Guard :=
  .all [
    .fact "Der bezeichnete Kalendertag ist das Geschäftsjahresende" target.isActualFiscalYearEnd [source],
    match n.delivered.when? with
    | none => .fact "Das Zugangsdatum ist nicht festgestellt" .unknown [source]
    | some received =>
      match BGB.Deadlines.periodEnd received.day .event (.months 6) with
      | .ok endAt => .check ("Die sechsmonatige Kündigungsfrist endet spätestens am Geschäftsjahresende. Fristende: " ++
          BGB.Deadlines.dateText endAt.lastDay)
          ((compare endAt.lastDay target.day).isLE)
      | .error _ => .fact "Die sechsmonatige Kündigungsfrist konnte nicht bestimmt werden" .unknown [source]]

def Notice.ordinaryTermination (n : Notice) (duration : Duration) (target : FiscalEnd)
    (statutoryDefaultApplies : Evidence) : Guard :=
  .all [
    n.byPartner,
    .fact "Die gesetzliche Regelung der ordentlichen Kündigung gilt im konkreten Fall"
      statutoryDefaultApplies [memberSource],
    match duration with
    | .indefinite => .top
    | .fixed _ | .forLife => .bottom
    | .unresolved => .fact "Die Dauer der stillen Gesellschaft steht nicht fest" .unknown [memberSource],
    n.sixMonthsToFiscalEnd target memberSource]

def FiscalEnd.reached (target : FiscalEnd) (asOf : Moment) : Guard :=
  .check "Das Geschäftsjahresende ist bis zum Prüfzeitpunkt abgelaufen"
    ((compare target.day asOf.day).isLT)

def Notice.ordinaryDissolution (n : Notice) (duration : Duration) (target : FiscalEnd)
    (statutoryDefaultApplies : Evidence) : Guard :=
  .all [n.ordinaryTermination duration target statutoryDefaultApplies, target.reached n.participation.operation.atTime]

inductive ImportantGround where
  | culpableBreach (anotherPartnersEssentialDuty : Evidence) (intentOrGrossNegligence : Evidence)
  | impossiblePerformance (anotherPartnersEssentialDuty : Evidence) (performanceImpossible : Evidence)
  | other (importantForTermination : Evidence) (immediateTerminationJustified : Evidence)
  | none
  deriving Repr

def ImportantGround.establishes : ImportantGround → Guard
  | .culpableBreach essential fault => .all [
      .fact "Der andere Gesellschafter hat eine wesentliche gesellschaftsvertragliche Pflicht verletzt"
        essential [memberSource],
      .fact "Es liegt Vorsatz oder grobe Fahrlässigkeit vor" fault [memberSource]]
  | .impossiblePerformance essential impossible => .all [
      .fact "Ein anderer Gesellschafter schuldet eine wesentliche gesellschaftsvertragliche Pflicht"
        essential [memberSource],
      .fact "Die Erfüllung dieser Pflicht ist unmöglich geworden" impossible [memberSource]]
  | .other important _ => .fact "Ein anderer wichtiger Grund für die Kündigung besteht" important [memberSource]
  | .none => .bottom

def Notice.forImportantGround (n : Notice) (duration : Duration) (ground : ImportantGround) : Guard :=
  .all [
    n.byPartner,
    ground.establishes,
    match duration, n.delivered.when? with
    | .fixed endAt, some delivered =>
      .check "Die Kündigung ist vor Ablauf der vereinbarten Vertragsdauer zugegangen"
        (!endAt.noLaterThan delivered)
    | .indefinite, _ | .forLife, _ => .top
    | _, _ => .fact "Ob die Kündigung vor Ablauf vereinbarter Zeit zugegangen ist, bleibt offen"
        .unknown [memberSource]]

def Notice.immediateForImportantGround (n : Notice) (duration : Duration) (ground : ImportantGround) : Guard :=
  .all [
    n.forImportantGround duration ground,
    match ground with
    | .other _ justified => .fact "Im Einzelfall trägt der sonstige wichtige Grund die fristlose Kündigung"
        justified [memberSource]
    | _ => .top]

structure ComingOfAge where
  majorityReached : Observation
  membershipKnownOrShouldHaveBeenKnown : Observation
  authorisedUnderBgb112ForSubject : Evidence
  solePurposePersonalNeeds : Evidence
  correspondingRightApplies : Evidence
  declarationPlace : Option String
  deriving Repr

private def exerciseWindow (start received : Moment) (m : ComingOfAge)
    (holidays : BGB.Deadlines.Holidays) : Guard :=
  let preliminary := withinCalendarMonths start received 3 memberSource
  let extended := (BGB.Deadlines.evaluate .statute
    (.period start.day .event (.months 3) (.declaration m.declarationPlace)) holidays).lastDay?
  .any [
    preliminary,
    .all [
      .check "Der Zugang liegt am oder nach dem maßgeblichen Fristbeginn" (start.noLaterThan received),
      match extended with
      | some boundary => .check ("Die Erklärungsfrist endet spätestens am " ++ BGB.Deadlines.dateText boundary)
        ((compare received.day boundary).isLE)
      | none => .fact "Eine Verschiebung des Fristendes nach § 193 BGB ist ungeklärt" .unknown [memberSource]]]

def Notice.whenComingOfAge (n : Notice) (m : ComingOfAge) (holidays : BGB.Deadlines.Holidays := []) : Guard :=
  .all [
    n.byPartner,
    .fact "Das Sonderkündigungsrecht ist auf diese Beteiligung entsprechend anwendbar"
      m.correspondingRightApplies [memberSource],
    .deny (.fact "Es bestand eine Ermächtigung nach § 112 BGB für den Gesellschaftsgegenstand"
      m.authorisedUnderBgb112ForSubject [memberSource]),
    .deny (.fact "Die Gesellschaft diente allein den persönlichen Bedürfnissen des Kündigenden"
      m.solePurposePersonalNeeds [memberSource]),
    match m.majorityReached.when?, m.membershipKnownOrShouldHaveBeenKnown.when?, n.delivered.when? with
    | some majority, some known, some delivered =>
      exerciseWindow (if majority.noLaterThan known then known else majority) delivered m holidays
    | _, _, _ => .fact "Eintritt der Volljährigkeit, Kenntnis oder Zugang sind zeitlich nicht geklärt"
        .unknown [memberSource]]

structure ImproperTiming where
  validTermination : Evidence
  atInopportuneTime : Evidence
  importantReasonForTiming : Evidence
  consequentDamage : Evidence
  deriving Repr

def Notice.damagesForImproperTiming (n : Notice) (t : ImproperTiming) : Guard :=
  .all [
    n.byPartner,
    .fact "Ein Kündigungsrecht wurde im konkreten Fall wirksam ausgeübt" t.validTermination [memberSource],
    .fact "Die Kündigung erfolgte zur Unzeit" t.atInopportuneTime [memberSource],
    .deny (.fact "Ein wichtiger Grund rechtfertigte gerade die unzeitige Kündigung"
      t.importantReasonForTiming [memberSource]),
    .fact "Aus der unzeitigen Kündigung entstand ein Schaden" t.consequentDamage [memberSource]]

inductive RestrictedTermination where
  | ordinary | importantGround | comingOfAge
  deriving Repr

def Notice.restrictionIneffective (n : Notice) (kind : RestrictedTermination)
    (impermissibleContractualRestriction : Evidence) : Guard :=
  .all [
    n.participation.inScope memberSource,
    match kind with
    | .ordinary => .bottom
    | .importantGround | .comingOfAge => .top,
    .fact "Der Gesellschaftsvertrag schließt das geschützte Recht aus oder beschränkt es entgegen der Norm"
      impermissibleContractualRestriction [memberSource]]

structure CreditorEnforcement where
  debtor : String
  personalCreditorOfDebtor : Evidence
  unsuccessfulMovablesEnforcement : Observation
  effectiveAttachmentForEnforceableTitle : Observation
  attachmentCoversThisInterest : Evidence
  titleMoreThanProvisionallyEnforceable : Evidence
  deriving Repr

def Notice.creditorTermination (n : Notice) (c : CreditorEnforcement) (target : FiscalEnd) : Guard :=
  .all [
    n.scope creditorSource,
    .check "Vollstreckungsschuldner ist der stille Gesellschafter und der Gläubiger kündigt als Dritter"
      (c.debtor == n.participation.partner && n.actor != c.debtor &&
        n.actor != n.participation.operation.business.operator),
    .fact "Der Kündigende ist Privatgläubiger des stillen Gesellschafters"
      c.personalCreditorOfDebtor [creditorSource],
    .fact "Die Pfändung erfasst die Forderung aus genau dieser stillen Beteiligung"
      c.attachmentCoversThisInterest [creditorSource],
    .fact "Die Pfändung beruht auf einem nicht bloß vorläufig vollstreckbaren Schuldtitel"
      c.titleMoreThanProvisionallyEnforceable [creditorSource],
    c.unsuccessfulMovablesEnforcement.seen n.participation.operation.atTime
      "Eine erfolglose Mobiliarvollstreckung ist festgestellt" [creditorSource],
    c.effectiveAttachmentForEnforceableTitle.seen n.participation.operation.atTime
      "Der vollstreckbare Titel trägt die wirksame Pfändung" [creditorSource],
    match c.unsuccessfulMovablesEnforcement.when?, c.effectiveAttachmentForEnforceableTitle.when?,
        n.delivered.when? with
    | some attempt, some attachment, some delivered => .all [
        withinCalendarMonths attempt attachment 6 creditorSource,
        .check "Die Pfändung auf vollstreckbarer Grundlage liegt bei Kündigungszugang bereits vor"
          (attachment.noLaterThan delivered)]
    | _, _, _ => .fact "Die zeitliche Reihenfolge von Vollstreckung, Pfändung und Kündigung ist ungeklärt"
        .unknown [creditorSource],
    n.sixMonthsToFiscalEnd target creditorSource]

def Notice.creditorDissolution (n : Notice) (c : CreditorEnforcement) (target : FiscalEnd) : Guard :=
  .all [n.creditorTermination c target, target.reached n.participation.operation.atTime]

structure DeathReview where
  participation : Participation
  deceased : String
  died : Observation
  inForceAtDeath : Evidence
  effectiveDissolutionClause : Evidence
  deriving Repr

def DeathReview.noDissolutionByDeath (d : DeathReview) : Guard :=
  .all [
    d.participation.inScope deathSource,
    .check "Verstorben ist der stille Gesellschafter" (d.deceased == d.participation.partner),
    d.died.seen d.participation.operation.atTime "Der Tod des stillen Gesellschafters ist eingetreten" [deathSource],
    .fact "Die stille Gesellschaft bestand beim Tod des stillen Gesellschafters" d.inForceAtDeath [deathSource],
    .deny (.fact "Eine wirksame Vertragsklausel knüpft die Auflösung an diesen Tod"
      d.effectiveDissolutionClause [deathSource])]

end GermanLegalLean.HGB.SilentPartnershipTermination
