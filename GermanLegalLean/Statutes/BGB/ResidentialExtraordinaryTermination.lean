import GermanLegalLean.Statutes.BGB.ResidentialTerminationForm
import GermanLegalLean.Statutes.BGB.LeaseExtraordinaryTermination
import GermanLegalLean.Statutes.BGB.ModernisationFollowUp
import GermanLegalLean.Statutes.BGB.LeaseSecurity
import GermanLegalLean.Statutes.BGB.LeaseTermEndAndRenewal

namespace GermanLegalLean.BGB.ResidentialExtraordinaryTermination

open AvoidanceGrounds (Moment)
open LeaseObligationsAndRentReduction (LeaseRef LeaseContext)
open LeaseExtraordinaryTermination (GroundRef TerminationContext GeneralCause ConsecutiveArrears ImmediateNotice)
open LeaseTermEndAndRenewal (CivilOccurrence)
open LeaseEnforcementAndDuration (LeaseParty)
open ResidentialTerminationForm (Notice fact gap emit)
open ModernisationFollowUp (CalendarPolicy DeadlineWindow)
open PerformanceBreach (Occurrence)
open Obligations (Datum)

abbrev healthSource := "bgb.569.1.1.serious-health-hazard-as-important-ground"
abbrev healthProtectionSource := "bgb.569.1.2.prior-knowledge-and-waiver-do-not-bar-health-ground"
abbrev peaceSource := "bgb.569.2.1.persistent-disturbance-of-domestic-peace"
abbrev depositSource := "bgb.569.2a.1.security-arrears-equal-to-two-monthly-rents"
abbrev netSource := "bgb.569.2a.2.identified-operating-costs-excluded"
abbrev noWarningSource := "bgb.569.2a.3.no-remedy-period-or-warning-needed-for-security-arrears"
abbrev depositCureSource := "bgb.569.2a.4.corresponding-post-notice-satisfaction"
abbrev depositPriorSource := "bgb.569.2a.4.corresponding-prior-satisfaction"
abbrev thresholdSource := "bgb.569.3.1.1.consecutive-partial-arrears-exceed-one-months-rent"
abbrev temporarySource := "bgb.569.3.1.2.temporary-residence-excluded-from-fixed-threshold"
abbrev cureSource := "bgb.569.3.2.1.timely-satisfaction-or-public-undertaking-undoes-notice"
abbrev repeatSource := "bgb.569.3.2.2.prior-cured-notice-in-last-two-years-excludes-repeat"
abbrev judgmentSource := "bgb.569.3.3.1.two-month-bar-after-final-rent-increase-judgment"
abbrev judgmentExceptionSource := "bgb.569.3.3.1.arrears-in-previous-rent-can-independently-justify-notice"
abbrev reasonsSource := "bgb.569.4.1.written-notice-specifies-important-ground"
abbrev deviationSource := "bgb.569.5.1.adverse-departure-from-protected-termination-rules-ineffective"
abbrev extraGroundSource := "bgb.569.5.2.agreed-additional-landlord-ground-ineffective"

def inScope (c : TerminationContext) (src : String) : Guard :=
  .all [c.inScope src,c.lease.residential src]

structure HealthReview where
  ref : GroundRef
  detected : Occurrence
  arisesFromThisDwellingsCondition : Evidence := .unknown
  significantHealthRiskFromUse : Evidence := .unknown
  tenantKnewConditionAtFormation : Evidence := .unknown
  tenantWaivedRightsForThisCondition : Evidence := .unknown
  deriving Repr

def HealthReview.qualifies (h : HealthReview) (c : TerminationContext) : Guard := .all [
  inScope c healthSource,
  .check "Die Gesundheitsgefahr betrifft die Kündigungsprüfung des konkret betroffenen Wohnraummieters"
    (h.ref == c.reason && c.party == .tenant && !h.detected.name.isEmpty),
  h.detected.observed c.decisionAt "Die zur Kündigung führende gesundheitliche Gefährdung ist festgestellt" [healthSource],
  fact healthSource "Der gesundheitliche Befund beruht auf der Beschaffenheit gerade dieses Mietwohnraums"
    h.arisesFromThisDwellingsCondition,
  fact healthSource "Die bestimmungsgemäße Benutzung dieser Wohnung bringt eine erhebliche Gesundheitsgefahr mit sich"
    h.significantHealthRiskFromUse]

def HealthReview.retainedDespiteKnowledgeOrWaiver (h : HealthReview) (c : TerminationContext) : Guard := .all [
  h.qualifies c,.any [
    fact healthProtectionSource "Der Mieter kannte die gefährdende Beschaffenheit schon bei Vertragsschluss"
      h.tenantKnewConditionAtFormation,
    fact healthProtectionSource "Der Mieter verzichtete auf die Rechte wegen derselben gefährdenden Beschaffenheit"
      h.tenantWaivedRightsForThisCondition]]

def HealthReview.findings (h : HealthReview) (c : TerminationContext) : List (Branch String) :=
  [emit "569-important-health-ground" [healthSource] c.subject
     "Die erhebliche Gesundheitsgefährdung ist ein wichtiger Kündigungsgrund für den Mieter."
     (h.qualifies c) (some c.decisionAt),
   emit "569-health-ground-despite-knowledge-or-waiver" [healthProtectionSource] c.subject
     "Der wichtige Kündigungsgrund bleibt trotz Kenntnis bei Vertragsschluss oder Verzicht erhalten."
     (h.retainedDespiteKnowledgeOrWaiver c) (some c.decisionAt)]

structure DomesticPeaceReview where
  weighing : GeneralCause
  disturbanceBy : LeaseParty
  lastingDomesticDisturbanceAttributableToThisParty : Evidence := .unknown
  deriving Repr

def DomesticPeaceReview.qualifies (d : DomesticPeaceReview) (c : TerminationContext) : Guard := .all [
  inScope c peaceSource,d.weighing.qualifies c,
  .check "Die fortdauernde Störung wird der anderen Vertragspartei zugeordnet"
    (d.disturbanceBy == LeaseExtraordinaryTermination.otherParty c.party),
  fact peaceSource "Die konkret bezeichnete Partei hat den Hausfrieden nachhaltig gestört"
    d.lastingDomesticDisturbanceAttributableToThisParty]

def DomesticPeaceReview.finding (d : DomesticPeaceReview) (c : TerminationContext) : Branch String :=
  emit "569-domestic-peace-ground" [peaceSource] c.subject
    "Die nachhaltige Störung des Hausfriedens ist nach der konkreten Interessenabwägung ein wichtiger Kündigungsgrund."
    (d.qualifies c) (some c.decisionAt)

structure SecurityArrears where
  ref : GroundRef
  security : LeaseSecurity.SecurityCommitment
  monthlyRent : LeaseSecurity.MonthlyRentReview
  enforceablePrincipal : LeaseSecurity.PrincipalReview
  amountOverdueCents : Datum Nat := .unknown
  amountsDueAndInDefaultForThisSecurity : Evidence := .unknown
  isInitialSecurityObligation : Evidence := .unknown
  deriving Repr

def securityRuleAppliesTo (l : LeaseContext) (source : String) : Guard :=
  let first : Moment := ⟨Std.Time.PlainDate.ofYearMonthDayClip 2013 5 1,0⟩
  match first.tick? with
  | some earliest => .check "Das Mietverhältnis ist am 1. Mai 2013 oder danach entstanden"
      (earliest ≤ l.formation.atTime)
  | none => gap source "Übergangsgrenze nach Art. 229 § 29 Abs. 2 EGBGB ist kalendarisch bestimmt"

def SecurityArrears.scope (a : SecurityArrears) (c : TerminationContext) : Guard := .all [
  inScope c depositSource,
  securityRuleAppliesTo c.lease depositSource,
  .check "Der Sicherheitsrückstand ist der konkret geprüften Vermieterkündigung zugeordnet"
    (a.ref == c.reason && c.party == .landlord),
  a.enforceablePrincipal.withinCap a.security c.lease c.decisionAt a.monthlyRent,
  fact depositSource "Rückstand betrifft die ursprünglich geschuldete Sicherheitsleistung" a.isInitialSecurityObligation,
  fact depositSource "Die Beträge betreffen die wirksam geschuldete, fällige und im Verzug befindliche Sicherheitsleistung nach § 551"
    a.amountsDueAndInDefaultForThisSecurity]

def SecurityArrears.threshold (a : SecurityArrears) (c : TerminationContext) : Guard := .all [
  a.scope c,
  a.monthlyRent.net a.security c.lease c.decisionAt fun net =>
    a.amountOverdueCents.checked "Rechtlich bestimmter Sicherheitsrückstand in Cent" [depositSource] fun outstanding =>
      a.enforceablePrincipal.totalRequiredCents.checked "Rechtlich insgesamt geschuldete Sicherheit in Cent" [depositSource] fun principal =>
        .check "Der Sicherheitsrückstand erreicht mindestens zwei Nettomonatsmieten"
          (0 < net && 2 * net ≤ outstanding && outstanding ≤ principal)]

def SecurityArrears.findings (a : SecurityArrears) (c : TerminationContext) : List (Branch String) :=
  [emit "569-security-default-ground" [depositSource,netSource] c.subject
     "Der Sicherheitsrückstand erreicht die Schwelle von zwei Monatsmieten nach Abzug der ausgewiesenen Betriebskosten."
     (a.threshold c) (some c.decisionAt),
   emit "569-no-warning-for-security-default" [noWarningSource] c.subject
     "Der qualifizierte Sicherheitsrückstand erfordert weder Abhilfefrist noch Abmahnung."
     (a.threshold c) (some c.decisionAt)]

structure TwoDateReview where
  arrears : ConsecutiveArrears
  housing : ResidentialLeaseScope.Review
  relevantMonthlyRentCents : Datum Nat := .unknown
  deriving Repr

def TwoDateReview.bound (a : TwoDateReview) (c : TerminationContext) : Guard := .all [
  inScope c thresholdSource,
  .check "Wohnraumakte, Mietzinsrückstand und beide Prüfungstage sind derselben Vermieterkündigung zugeordnet"
    (a.housing.lease.key == c.lease.key && a.housing.lease.formation.atTime == c.lease.formation.atTime &&
      a.housing.atTime == c.decisionAt && a.arrears.earlier.ref == c.reason && a.arrears.later.ref == c.reason &&
      a.arrears.amountUnit == "Cent" && c.party == .landlord)]

def TwoDateReview.temporaryException (a : TwoDateReview) (c : TerminationContext) : Guard :=
  .all [a.bound c,a.housing.temporaryCondition]

def TwoDateReview.materialPartialDefault (a : TwoDateReview) (c : TerminationContext) : Guard := .all [
  a.bound c,.deny a.housing.temporaryCondition,
  .deny (.all [
    fact thresholdSource "Ganze erste Zahlung ist im Rückstand" a.arrears.earlier.wholePaymentStillInDefault,
    fact thresholdSource "Ganze zweite Zahlung ist im Rückstand" a.arrears.later.wholePaymentStillInDefault]),
  {a.arrears with threshold := .residential a.relevantMonthlyRentCents .yes}.qualifies c]

def TwoDateReview.findings (a : TwoDateReview) (c : TerminationContext) : List (Branch String) :=
  [emit "569-two-date-significant-partial-default" [thresholdSource] c.subject
     "Der Rückstand aus den beiden aufeinanderfolgenden Zahlungsterminen überschreitet eine Monatsmiete."
     (a.materialPartialDefault c) (some c.decisionAt),
   emit "569-short-let-no-fixed-threshold" [temporarySource] c.subject
     "Für den ausschließlich vorübergehend vermieteten Wohnraum gilt der feste Schwellenwert des § 569 Abs. 3 Nr. 1 nicht."
     (a.temporaryException c) (some c.decisionAt)]

inductive ArrearsKind where
  | rent | security
  deriving BEq, Repr

inductive ArrearsBasis where
  | assessed (kind : ArrearsKind) (otherwiseEffective : Evidence)
  | rentFacts (proof : LeaseExtraordinaryTermination.Facts)
  | securityFacts (proof : SecurityArrears) (otherInitialConditions : Evidence)
  deriving Repr

def ArrearsBasis.kind : ArrearsBasis → ArrearsKind
  | .assessed kind _ => kind
  | .rentFacts _ => .rent
  | .securityFacts .. => .security

structure ArrearsNotice where
  declaration : ImmediateNotice
  basis : ArrearsBasis
  deriving Repr

def ArrearsNotice.initiallyOperative (n : ArrearsNotice) (c : TerminationContext) : Guard := .all [
  inScope c cureSource,.check "Die geprüfte Rückstandskündigung stammt vom Vermieter" (c.party == .landlord),
  n.declaration.effectivelyDeclared c,
  (if c.lease.period.endsBefore == some c.decisionAt then
    gap cureSource "Ob das Mietverhältnis schon vor dem Zugang oder gerade durch diese Kündigung endet"
   else c.lease.during c.decisionAt cureSource),
  match n.basis with
  | .assessed _ proof => fact cureSource "Der erfasste Zahlungsrückstand trägt die Kündigung bei Zugang vor Anwendung der Schonregel" proof
  | .rentFacts f => .all [
    .check "Die §-543-Akte betrifft dieselbe Kündigung aus Mietrückstand"
      (f.context.reason == c.reason && f.context.decisionAt == c.decisionAt && f.context.party == c.party &&
        f.context.asOf ≤ c.asOf && f.ground.isRentArrears),
    (match f.declaration.selected with
     | some prior => .check "Die in beiden Prüfungen zugeordnete Kündigung hat dieselben Abgabe- und Zugangsdaten"
         (prior.sent.name == n.declaration.sent.name && prior.received.name == n.declaration.received.name &&
           prior.sent.atTime == n.declaration.sent.atTime && prior.received.atTime == n.declaration.received.atTime)
     | none => gap cureSource "Ursprüngliche Kündigungserklärung in der §-543-Akte ist belegt"),
    f.initialEffect]
  | .securityFacts s other => .all [s.threshold c,
    fact depositCureSource "Die Kündigung wegen Kautionsrückstands ist bei Zugang vor Anwendung der Schonregel rechtlich wirksam" other]]

inductive SettlementRoute where
  | payment (legallySatisfiesLandlord : Evidence)
  | publicUndertaking (publicBody : String) (bindingSatisfactionPromise : Evidence)
  | unknown | disputed
  deriving Repr

inductive Coverage where
  | rent (allDueRent : Evidence) (allDueUseCompensation : Evidence)
  | security (allDueSecurity : Evidence)
  deriving Repr

structure Settlement where
  ref : GroundRef
  notice : String
  landlord : String
  performed : CivilOccurrence
  route : SettlementRoute
  coverage : Coverage
  deriving Repr

def Settlement.bound (s : Settlement) (n : ArrearsNotice) (c : TerminationContext) (src : String) : Guard := .all [
  inScope c src,
  .check "Befriedigung betrifft denselben Vermieter, Mietvertrag, Kündigungsgrund und dieselbe Kündigung"
    (s.ref == c.reason && s.notice == n.declaration.sent.name && !s.notice.isEmpty && s.landlord == c.lease.key.landlord &&
      c.lease.formation.atTime ≤ s.performed.event.atTime),
  s.performed.verifiedThrough c.asOf src "Befriedigung oder Verpflichtung der öffentlichen Stelle ist festgestellt",
  match s.coverage,n.basis.kind with
  | .rent rent compensation,.rent => .all [
    fact src "Für die Schonfrist ist die gesamte fällige Miete erfasst" rent,
    fact src "Auch die gesamte fällige Entschädigung nach § 546a Abs. 1 ist erfasst" compensation]
  | .security complete,.security => .all [securityRuleAppliesTo c.lease src,
      fact src "Die für diesen Sicherungsrückstand fällige Sicherheitsleistung ist vollständig erfasst" complete]
  | _,_ => .bottom]

def Settlement.paidBeforeSecurityNotice (s : Settlement) (n : ArrearsNotice) (c : TerminationContext) : Guard := .all [
  s.bound n c depositPriorSource,.check "Die entsprechende Vorschrift betrifft die Kündigung wegen Kautionsrückstands"
    (n.basis.kind == .security),
  (match s.route with
   | .payment full => fact depositPriorSource "Der Vermieter ist wegen dieser fälligen Sicherheit tatsächlich befriedigt" full
   | .publicUndertaking .. => .bottom
   | .unknown => gap depositPriorSource "Art der Befriedigung vor der Kündigung"
   | .disputed => fact depositPriorSource "Befriedigung vor der Kündigung ist streitig" .disputed),
  AssignmentDebtorProtection.precedes s.performed.event.atTime c.decisionAt .unknown
    "Die Befriedigung lag schon vor Zugang der Kündigung vor" depositPriorSource]

def monthsWindow (start : Moment) (months : Nat) (calendar : CalendarPolicy) : Option DeadlineWindow := do
  let finish ← (Deadlines.periodEnd start.day .event (.months months)).toOption
  pure ⟨finish,calendar⟩

inductive EvictionProceeding where
  | notYetPending (verifiedForThisNotice : Evidence)
  | pending (ref : GroundRef) (notice : String) (lawsuit : String) (began : CivilOccurrence)
      (lawfullyPendingForThisClaim : Evidence) (calendar : CalendarPolicy)
  | unknown | disputed
  deriving Repr

def EvictionProceeding.accepts (p : EvictionProceeding) (s : Settlement) (n : ArrearsNotice)
    (c : TerminationContext) (src : String) : Guard :=
  match p with
  | .notYetPending verified =>
    fact src "Die Räumungsklage für diese Kündigung ist noch nicht rechtshängig" verified
  | .pending ref notice lawsuit began verified calendar => .all [
    .check "Rechtshängigkeit gehört zum konkreten Räumungsanspruch aus dieser Kündigung"
      (ref == c.reason && notice == n.declaration.sent.name && !lawsuit.isEmpty && c.decisionAt ≤ began.event.atTime),
    began.verifiedThrough c.asOf src "Der konkrete Räumungsanspruch wurde rechtshängig",
    fact src "Eintritt der Rechtshängigkeit ist für diesen Räumungsanspruch rechtlich belegt" verified,
    match monthsWindow began.civil 2 calendar with
    | some w => w.timely s.performed.civil src
    | none => gap src "Rechtlich bestimmbarer Ablauf von zwei Monaten seit Rechtshängigkeit"]
  | .unknown => gap src "Rechtshängigkeit und Beginn der Schonfrist sind für diese Kündigung bestimmt"
  | .disputed => fact src "Die Rechtshängigkeit zum behaupteten Zeitpunkt ist streitig" .disputed

structure EarlierCuredNotice where
  lease : LeaseRef
  formationAt : Tick
  notice : String
  received : CivilOccurrence
  renderedIneffectiveUnderNo2Sentence1 : Evidence := .unknown
  deriving Repr

def EarlierCuredNotice.blocks (old : EarlierCuredNotice) (n : ArrearsNotice) (c : TerminationContext)
    (currentReceipt : Moment) : Guard :=
  if old.lease != c.lease.key || old.formationAt != c.lease.formation.atTime || old.notice == n.declaration.sent.name then .bottom
  else
    match old.received.event.established,(Deadlines.periodEnd old.received.civil.day .event (.years 2)).toOption with
    | .no,_ => .bottom
    | .unknown,_ => gap repeatSource "Zugang einer für die Wiederholungssperre möglichen früheren Kündigung"
    | .disputed,_ => fact repeatSource "Zugang der möglicherweise einschlägigen früheren Kündigung ist streitig" .disputed
    | .yes,some last =>
      if old.received.civil.tick? != some old.received.event.atTime then
        fact repeatSource "Datum und Zeitmarke der früheren Kündigung widersprechen einander" .disputed
      else if c.decisionAt < old.received.event.atTime || (compare last.lastDay currentReceipt.day).isLT then .bottom
      else .all [
        .check "Frühere und jetzige Kündigung sind eindeutig demselben Wohnraummietvertrag zugeordnet"
          (!old.notice.isEmpty && c.lease.formation.atTime ≤ old.received.event.atTime &&
            currentReceipt.tick? == some c.decisionAt),
        old.received.verifiedThrough c.asOf repeatSource "Zugang der früheren Kündigung ist festgestellt",
        AssignmentDebtorProtection.precedes old.received.event.atTime c.decisionAt .unknown
          "Weiterer Kündigung ging die nach § 569 unwirksame Kündigung voraus" repeatSource,
        fact repeatSource "Die frühere Kündigung wurde konkret nach § 569 Abs. 3 Nr. 2 Satz 1 unwirksam"
          old.renderedIneffectiveUnderNo2Sentence1]
    | .yes,none => gap repeatSource "Kalendarische Zweijahresgrenze seit früherer Kündigung"

structure GraceReview where
  settlement : Settlement
  proceeding : EvictionProceeding := .unknown
  currentReceipt : Moment
  earlier : List EarlierCuredNotice := []
  completeCureHistory : Evidence := .unknown
  settledAfterAccessAtSameTick : Evidence := .unknown
  deriving Repr

def GraceReview.repeated (g : GraceReview) (n : ArrearsNotice) (c : TerminationContext) : Guard := .all [
  .check "Wiederholungssperre bezieht sich auf eine Kündigung wegen Mietrückstands" (n.basis.kind == .rent),
  .check "Der behauptete zweite Kündigungszugang gehört zur Zeitmarke der geprüften Kündigung"
    (g.currentReceipt.tick? == some c.decisionAt),
  .any (g.earlier.map (·.blocks n c g.currentReceipt) ++ [
    fact repeatSource "Weitere nach § 569 unwirksam gewordene Kündigungen kommen in Betracht" (absentEvidence g.completeCureHistory)])]

def GraceReview.undone (g : GraceReview) (n : ArrearsNotice) (c : TerminationContext) : Guard :=
  let src := if n.basis.kind == .rent then cureSource else depositCureSource
  .all [n.initiallyOperative c,g.settlement.bound n c src,
    AssignmentDebtorProtection.precedes c.decisionAt g.settlement.performed.event.atTime g.settledAfterAccessAtSameTick
      "Befriedigung oder Verpflichtung folgt dieser Kündigung" src,
    (match g.settlement.route with
     | .payment verified => fact src "Der Vermieter ist im nachgewiesenen Umfang befriedigt" verified
     | .publicUndertaking body verified => .all [
       .check "Die zur Befriedigung verpflichtete öffentliche Stelle ist bezeichnet" !body.isEmpty,
       fact src "Die öffentliche Stelle ist für die bezeichneten fälligen Beträge wirksam zur Befriedigung verpflichtet" verified]
     | .unknown => gap src "Zahlung oder wirksame Verpflichtung einer öffentlichen Stelle"
     | .disputed => fact src "Art der behaupteten Befriedigung ist streitig" .disputed),
    g.proceeding.accepts g.settlement n c src,.deny (g.repeated n c)]

def GraceReview.findings (g : GraceReview) (n : ArrearsNotice) (c : TerminationContext) : List (Branch String) :=
  let src := if n.basis.kind == .rent then cureSource else depositCureSource
  [emit "569-notice-undone-by-timely-satisfaction" [src] c.subject
     "Die Kündigung ist infolge der nach dem anwendbaren Schonrecht geprüften Befriedigung unwirksam geworden."
     (g.undone n c) (some g.settlement.performed.event.atTime),
   emit "569-repeat-bars-cure" [repeatSource] c.subject
     "Die Wiederholungssperre wegen einer bereits nach der Schonregel unwirksam gewordenen Kündigung greift."
     (.all [n.initiallyOperative c,g.repeated n c]) (some c.decisionAt),
   emit "569-security-satisfied-before-notice" [depositPriorSource] c.subject
     "Die nachgewiesene vollständige Befriedigung vor Zugang schließt die Kündigung wegen Kautionsrückstands aus."
     (g.settlement.paidBeforeSecurityNotice n c) (some c.decisionAt)]

inductive JudgmentGround where
  | comparativeRent | modernization | operatingCosts | other | unknown | disputed
  deriving Repr

structure FinalRentJudgment where
  ref : GroundRef
  lawsuit : String
  judgment : String
  becameFinal : CivilOccurrence
  prescribedIncrease : JudgmentGround
  legallyFinalJudgmentForTheseArrears : Evidence := .unknown
  defaultIsReasonForThisNotice : Evidence := .unknown
  previousRentArrearsAloneJustifyImmediateTermination : Evidence := .unknown
  receipt : Moment
  deriving Repr

def FinalRentJudgment.withinRestriction (j : FinalRentJudgment) (c : TerminationContext) : Guard := .all [
  inScope c judgmentSource,
  .check "Rechtskräftiges Urteil und Kündigung betreffen denselben Wohnungsmietvertrag und Rückstand"
    (j.ref == c.reason && c.party == .landlord && !j.lawsuit.isEmpty && !j.judgment.isEmpty &&
      j.receipt.tick? == some c.decisionAt),
  j.becameFinal.verifiedThrough c.asOf judgmentSource "Zeitpunkt der Rechtskraft des Urteils ist festgestellt",
  .check "Beurteilte Kündigung erfolgt seit Rechtskraft" (j.becameFinal.event.atTime ≤ c.decisionAt),
  fact judgmentSource "Der konkret festgestellte Zahlungsrückstand ist Kündigungsgrund" j.defaultIsReasonForThisNotice,
  fact judgmentSource "Das rechtlich verknüpfte Urteil über die erhöhte Miete ist rechtskräftig" j.legallyFinalJudgmentForTheseArrears,
  (match j.prescribedIncrease with
   | .comparativeRent | .modernization | .operatingCosts => .top
   | .other => .bottom
   | .unknown => gap judgmentSource "Urteil betrifft eine Mieterhöhung nach §§ 558 bis 560"
   | .disputed => fact judgmentSource "Gesetzliche Erhöhungsgrundlage ist streitig" .disputed),
  match monthsWindow j.becameFinal.civil 2 (.unadjusted .yes) with
  | some w => w.timely j.receipt judgmentSource
  | none => gap judgmentSource "Zweimonatsgrenze seit Rechtskraft ist kalendarisch bestimmt"]

def FinalRentJudgment.oldRentException (j : FinalRentJudgment) (c : TerminationContext) : Guard := .all [
  j.withinRestriction c,
  fact judgmentExceptionSource "Die schon bisher geschuldete Miete trägt allein die Voraussetzungen der fristlosen Kündigung"
    j.previousRentArrearsAloneJustifyImmediateTermination]

def FinalRentJudgment.bars (j : FinalRentJudgment) (c : TerminationContext) : Guard := .all [
  j.withinRestriction c,
  .deny (fact judgmentExceptionSource "Schon bisher geschuldete Miete genügt allein zur fristlosen Kündigung"
    j.previousRentArrearsAloneJustifyImmediateTermination)]

def FinalRentJudgment.findings (j : FinalRentJudgment) (c : TerminationContext) : List (Branch String) :=
  [emit "569-final-rent-judgment-bars-notice" [judgmentSource] c.subject
     "Vor Ablauf von zwei Monaten seit Rechtskraft ist die Kündigung wegen dieses Zahlungsverzugs ausgeschlossen."
     (j.bars c) (some c.decisionAt),
   emit "569-earlier-rent-arrears-exception" [judgmentExceptionSource] c.subject
     "Der Rückstand in der bisherigen Miete trägt den wichtigen Grund unabhängig von der ausgeurteilten Erhöhung."
     (j.oldRentException c) (some c.decisionAt)]

structure GroundInWriting where
  ref : GroundRef
  notice : Notice
  delivery : ImmediateNotice
  reasonsDescribeThisGroundAdequately : Evidence := .unknown
  deriving Repr

def GroundInWriting.specified (f : GroundInWriting) (c : TerminationContext) : Guard := .all [
  inScope c reasonsSource,
  .check "Schriftstück und Begründung bezeichnen die konkrete fristlose Kündigung und ihren wichtigen Grund"
    (f.ref == c.reason && f.notice.made.name == f.delivery.sent.name && f.notice.made.atTime == f.delivery.sent.atTime &&
      f.notice.partyGivingNotice == c.party.identify c.lease && f.notice.otherParty == f.delivery.addressedTo),
  f.notice.meetsWrittenForm c.lease c.asOf,f.delivery.effectivelyDeclared c,
  fact reasonsSource "Der zur Kündigung führende wichtige Grund ist im bezeichneten Schreiben rechtlich ausreichend angegeben"
    f.reasonsDescribeThisGroundAdequately]

def GroundInWriting.finding (f : GroundInWriting) (c : TerminationContext) : Branch String :=
  emit "569-important-ground-specified-in-writing" [reasonsSource] c.subject
    "Der maßgebliche wichtige Grund ist im Kündigungsschreiben angegeben."
    (f.specified c) (some c.decisionAt)

structure ProtectiveClause where
  lease : LeaseRef
  formulation : Occurrence
  agreedForThisLease : Evidence := .unknown
  adverselyDepartsFromProtectedRules : Evidence := .unknown
  purportsToGiveLandlordExtraImmediateGround : Evidence := .unknown
  deriving Repr

def ProtectiveClause.bound (a : ProtectiveClause) (l : LeaseContext) (when : Tick) (src : String) : Guard := .all [
  l.contract when src,l.residential src,
  .check "Die Vereinbarung ist diesem Wohnraummietvertrag eindeutig zugeordnet"
    (a.lease == l.key && !a.formulation.name.isEmpty),
  a.formulation.observed when "Die konkret geprüfte Vereinbarung ist getroffen" [src],
  fact src "Die Klausel ist Teil gerade dieser mietvertraglichen Abrede" a.agreedForThisLease]

def ProtectiveClause.deviationIneffective (a : ProtectiveClause) (l : LeaseContext) (when : Tick) : Guard :=
  .all [a.bound l when deviationSource,
    fact deviationSource "Die Abrede weicht von § 569 Abs. 1 bis 3 oder § 543 zum Nachteil des Mieters ab"
      a.adverselyDepartsFromProtectedRules]

def ProtectiveClause.extraGroundIneffective (a : ProtectiveClause) (l : LeaseContext) (when : Tick) : Guard :=
  .all [a.bound l when extraGroundSource,
    fact extraGroundSource "Der Vermieter soll aufgrund dieser Klausel aus einem gesetzlich nicht zugelassenen Grund fristlos kündigen können"
      a.purportsToGiveLandlordExtraImmediateGround]

def ProtectiveClause.findings (a : ProtectiveClause) (l : LeaseContext) (when : Tick) : List (Branch String) :=
  [emit "569-adverse-termination-clause-ineffective" [deviationSource] l.key.subject
    "Eine für den Mieter nachteilige Abweichung von den gesetzlich geschützten Kündigungsregeln ist unwirksam."
    (a.deviationIneffective l when),
   emit "569-extra-landlord-ground-ineffective" [extraGroundSource] l.key.subject
    "Die Vereinbarung eines zusätzlichen, gesetzlich nicht vorgesehenen Grundes zur fristlosen Vermieterkündigung ist unwirksam."
    (a.extraGroundIneffective l when)]

namespace Examples

open Std.Time
open LeaseExtraordinaryTermination (RentPeriod)

private def day (year : Year.Offset) (month : Month.Ordinal) (date : Day.Ordinal) : Moment :=
  ⟨PlainDate.ofYearMonthDayClip year month date,0⟩
private def mark (m : Moment) : Tick := m.tick?.getD 0
private def evt (id : String) (when : Moment) : Occurrence := ⟨id,mark when,.yes⟩
private def timed (id : String) (when : Moment) : CivilOccurrence := ⟨evt id when,when⟩
private def asOf := mark (day 2028 9 20)
private def lease : LeaseContext := ⟨⟨"W613","Wohnung F6, Marktplatz 35","Orhan Tekin","Lara Hajek"⟩,
  evt "Vertrag W613" (day 2024 1 2),⟨mark (day 2024 1 8),none,asOf,.yes⟩,asOf,.residential,.yes,.yes,.yes⟩
private def context (party : LeaseParty) (date : Moment) : TerminationContext :=
  ⟨lease,⟨lease.key,lease.formation.atTime,"Kündigungsgrund F6","Wohnung F6",mark date⟩,party,mark date,asOf,.yes⟩
private def access := day 2028 3 11
private def landlordCase := context .landlord access
private def tenantCase := context .tenant access
private def health : HealthReview := ⟨tenantCase.reason,evt "Gesundheitsbericht H31" (day 2028 3 9),.yes,.yes,.yes,.no⟩
private def domestic : DomesticPeaceReview := ⟨⟨landlordCase.reason,.landlord,
  evt "Wiederholte erhebliche Störungen im Treppenhaus" (day 2028 3 8),.yes,.yes,.yes,.yes⟩,.tenant,.yes⟩
private def security : LeaseSecurity.SecurityCommitment := ⟨⟨lease.key,"Kaution K30"⟩,.money,.yes⟩
private def securityArrears : SecurityArrears := ⟨landlordCase.reason,security,
  ⟨security.ref,landlordCase.decisionAt,.found 92000,.found (.separatelyDeclared 12000),.yes⟩,
  ⟨security.ref,landlordCase.decisionAt,.found 240000,.yes⟩,.found 160000,.yes,.yes⟩
private def firstRent : RentPeriod := ⟨landlordCase.reason,"Miete Januar",1,mark (day 2028 1 4),landlordCase.decisionAt,
  .found 40000,"Cent",.yes,.no,.assessed .yes⟩
private def secondRent : RentPeriod := ⟨landlordCase.reason,"Miete Februar",2,mark (day 2028 2 4),landlordCase.decisionAt,
  .found 40001,"Cent",.yes,.no,.assessed .yes⟩
private def home : ResidentialLeaseScope.Review := ⟨lease,landlordCase.decisionAt,⟨none,.yes⟩,⟨none,.yes⟩,⟨none,.yes⟩,⟨none,.yes⟩⟩
private def partialRent : TwoDateReview := ⟨⟨landlordCase.decisionAt,firstRent,secondRent,"Cent",.yes,.unknown,.yes⟩,home,.found 80000⟩
private def exactMonth : TwoDateReview := {partialRent with arrears := {partialRent.arrears with
  later := {secondRent with overdueBalance := .found 40000}}}
private def shortTerm : TwoDateReview := {partialRent with housing := {home with
  temporary := ⟨some ⟨⟨lease.key,landlordCase.decisionAt⟩,.yes⟩,.yes⟩}}

private def sent := evt "Fristlose Kündigung E45" (day 2028 3 10)
private def statement : ImmediateNotice :=
  ⟨landlordCase.reason,.landlord,lease.key.tenant,sent,evt "Kündigung E45 zugegangen" access,.yes,.yes,.yes⟩
private def rentNotice : ArrearsNotice := ⟨statement,.assessed .rent .yes⟩
private def depositNotice : ArrearsNotice := ⟨statement,.securityFacts securityArrears .yes⟩
private def docket : EvictionProceeding := .pending landlordCase.reason sent.name "Räumung R510"
  (timed "Räumungsklage rechtshängig" (day 2028 3 22)) .yes (.unadjusted .yes)
private def repayment : Settlement := ⟨landlordCase.reason,sent.name,lease.key.landlord,
  timed "Gesamte Rückstände beglichen" (day 2028 5 22),.payment .yes,.rent .yes .yes⟩
private def rentGrace : GraceReview := ⟨repayment,docket,access,[],.yes,.unknown⟩
private def previous : EarlierCuredNotice := ⟨lease.key,lease.formation.atTime,"Kündigung B75",
  timed "Frühere Kündigung zugegangen" (day 2026 3 11),.yes⟩
private def repeatGrace : GraceReview := {rentGrace with earlier := [previous]}
private def lateGrace : GraceReview := {rentGrace with settlement := {repayment with
  performed := timed "Zahlung nach Ablauf der Schonfrist" (day 2028 5 23)}}
private def publicGrace : GraceReview := {rentGrace with settlement := {repayment with
  route := .publicUndertaking "Jobcenter Auental" .yes}}
private def depositGrace : GraceReview := {repeatGrace with settlement := {repayment with coverage := .security .yes}}
private def alreadyPaid : GraceReview := {depositGrace with settlement := {depositGrace.settlement with
  performed := timed "Kündigungsrückstand vollständig getilgt" (day 2028 3 10)}}

private def judgment : FinalRentJudgment := ⟨landlordCase.reason,"Mieterhöhung 45 C 19/27","Urteil U91",
  timed "Rechtskraft U91" (day 2028 2 11),.comparativeRent,.yes,.yes,.no,access⟩
private def oldRent : FinalRentJudgment := {judgment with previousRentArrearsAloneJustifyImmediateTermination := .yes}
private def signed : Form.Facts := {declarations := .single {actualDocument := .yes,handwrittenNameSignature := .yes}}
private def writtenCause : GroundInWriting := ⟨landlordCase.reason,
  ⟨lease.key,lease.formation.atTime,sent,lease.key.landlord,lease.key.tenant,.yes,.yes,signed⟩,statement,.yes⟩
private def bothProhibitions : ProtectiveClause := ⟨lease.key,evt "Kündigungsklauseln G26" (day 2024 1 2),.yes,.yes,.yes⟩
private def openBy (g : Guard) : Bool := !g.established && !g.established false

set_option maxHeartbeats 21000000
set_option maxRecDepth 8192

theorem hazardous_dwelling_and_persistent_disturbance_are_separate_important_grounds :
    let waived := {health with tenantKnewConditionAtFormation := .no,tenantWaivedRightsForThisCondition := .yes}
    (health.qualifies tenantCase).established = true ∧
    (health.retainedDespiteKnowledgeOrWaiver tenantCase).established = true ∧
    (waived.retainedDespiteKnowledgeOrWaiver tenantCase).established = true ∧
    ({health with significantHealthRiskFromUse := .no}.qualifies tenantCase).established false = true ∧
    (domestic.qualifies landlordCase).established = true ∧
    ({domestic with lastingDomesticDisturbanceAttributableToThisParty := .no}.qualifies landlordCase).established false = true ∧
    openBy ({domestic with weighing := {domestic.weighing with respectiveInterestsWeighed := .unknown}}.qualifies landlordCase) = true :=
  by decide

theorem security_threshold_is_two_net_rents_while_rent_partial_arrears_require_strictly_more_than_one :
    let fixed := {lease with formation := evt "Mietrechtlicher Altvertrag" (day 2013 4 30)}
    let transition := {lease with formation := evt "Mietvertrag am Stichtag" (day 2013 5 1)}
    (securityArrears.threshold landlordCase).established = true ∧
    (securityRuleAppliesTo fixed depositSource).established false = true ∧
    (securityRuleAppliesTo transition depositSource).established = true ∧
    ({securityArrears with isInitialSecurityObligation := .no}.threshold landlordCase).established false = true ∧
    ({securityArrears with amountOverdueCents := .found 159999}.threshold landlordCase).established false = true ∧
    ({securityArrears with amountOverdueCents := .found 240001}.threshold landlordCase).established false = true ∧
    openBy ({securityArrears with amountsDueAndInDefaultForThisSecurity := .unknown}.threshold landlordCase) = true ∧
    (partialRent.materialPartialDefault landlordCase).established = true ∧
    (exactMonth.materialPartialDefault landlordCase).established false = true ∧
    (shortTerm.temporaryException landlordCase).established = true ∧
    (shortTerm.materialPartialDefault landlordCase).established false = true := by decide

theorem the_cure_window_checks_both_due_balances_and_a_cured_notice_in_the_last_two_years :
    let historical := {previous with
      received := timed "Frühere Kündigung sicher außerhalb" (day 2026 3 10)
      renderedIneffectiveUnderNo2Sentence1 := .unknown}
    let shortPayment := {rentGrace with settlement := {repayment with coverage := .rent .yes .no}}
    let beforeAction := {rentGrace with proceeding := .notYetPending .yes}
    (rentGrace.undone rentNotice landlordCase).established = true ∧
    (publicGrace.undone rentNotice landlordCase).established = true ∧
    (lateGrace.undone rentNotice landlordCase).established false = true ∧
    (repeatGrace.undone rentNotice landlordCase).established false = true ∧
    (repeatGrace.repeated rentNotice landlordCase).established = true ∧
    ({rentGrace with earlier := [historical]}.undone rentNotice landlordCase).established = true ∧
    (shortPayment.undone rentNotice landlordCase).established false = true ∧
    (beforeAction.undone rentNotice landlordCase).established = true := by decide

theorem collateral_cure_uses_sentence_one_without_the_rent_repeat_bar_and_prior_payment_is_distinct :
    let earlierEnd := {landlordCase with lease := {landlordCase.lease with
      period := {landlordCase.lease.period with endsBefore := some (landlordCase.decisionAt - 1)}}}
    let sameTime := {landlordCase with lease := {landlordCase.lease with
      period := {landlordCase.lease.period with endsBefore := some landlordCase.decisionAt}}}
    (depositGrace.undone depositNotice landlordCase).established = true ∧
    (depositGrace.repeated depositNotice landlordCase).established false = true ∧
    (alreadyPaid.settlement.paidBeforeSecurityNotice depositNotice landlordCase).established = true ∧
    (alreadyPaid.undone depositNotice landlordCase).established false = true ∧
    (depositGrace.settlement.paidBeforeSecurityNotice depositNotice landlordCase).established false = true ∧
    (depositNotice.initiallyOperative earlierEnd).established false = true ∧
    (depositGrace.undone depositNotice earlierEnd).established false = true ∧
    openBy (depositNotice.initiallyOperative sameTime) = true := by decide

theorem the_rent_judgment_waiting_period_and_the_formal_requirements_attach_to_the_relevant_notice :
    let afterPeriod := context .landlord (day 2028 4 12)
    let afterJudgment := {judgment with ref := afterPeriod.reason,receipt := day 2028 4 12}
    (judgment.bars landlordCase).established = true ∧
    (oldRent.oldRentException landlordCase).established = true ∧
    (oldRent.bars landlordCase).established false = true ∧
    (afterJudgment.bars afterPeriod).established false = true ∧
    (writtenCause.specified landlordCase).established = true ∧
    ({writtenCause with reasonsDescribeThisGroundAdequately := .no}.specified landlordCase).established false = true ∧
    (bothProhibitions.deviationIneffective lease asOf).established = true ∧
    (bothProhibitions.extraGroundIneffective lease asOf).established = true := by decide

private def demo (id desc : String) (rows : List (Branch String)) : PackageCase :=
  ⟨"RET-" ++ id,desc,rows,some asOf,[],[]⟩

def cases : List PackageCase := [
  demo "GESUNDHEITSGEFAHR-TROTZ-KENNTNIS" "Der Gesundheitsbericht bestätigt eine erhebliche Gefahr durch die Nutzung der Wohnung. Dem Mieter war der Zustand bei Vertragsschluss bekannt."
    (health.findings tenantCase),
  demo "HAUSFRIEDEN-NACHHALTIG-GESTOERT" "Nachhaltige Störungen im Treppenhaus und die konkrete umfassende Interessenabwägung tragen den wichtigen Grund des Vermieters."
    [domestic.finding landlordCase],
  demo "KAUTION-ZWEI-NETTOMONATSMIETEN" "Der fällige Sicherheitsrückstand beträgt genau zwei Monatsmieten ohne die ausgewiesenen Betriebskosten."
    (securityArrears.findings landlordCase),
  demo "KAUTION-EIN-CENT-UNTER-SCHWELLE" "Die wirksam geschuldete und rückständige Kaution unterschreitet die Schwelle um einen Cent."
    ({securityArrears with amountOverdueCents := .found 159999}.findings landlordCase),
  demo "TEILRUECKSTAND-UEBER-MONATSMIETE" "Der rechtlich bestimmte Teilrückstand aus zwei aufeinanderfolgenden Zahlungsterminen liegt einen Cent über der Monatsmiete."
    (partialRent.findings landlordCase),
  demo "TEILRUECKSTAND-GENAU-MONATSMIETE" "Der Teilrückstand aus den beiden Zahlungsterminen erreicht genau eine Monatsmiete."
    (exactMonth.findings landlordCase),
  demo "NUR-ZUM-VORUEBERGEHENDEN-GEBRAUCH" "Die Wohnung wurde ausschließlich vorübergehend vermietet. Der feste Schwellenwert für den Teilrückstand ist für diesen Mietvertrag ausgeschlossen."
    (shortTerm.findings landlordCase),
  demo "SCHONFRIST-BEZAHLT-AM-LETZTEN-TAG" "Fällige Miete und Entschädigung sind am letzten Tag der Schonfrist vollständig bezahlt."
    (rentGrace.findings rentNotice landlordCase),
  demo "OEFFENTLICHE-STELLE-VERPFLICHTET-SICH" "Eine öffentliche Stelle verpflichtet sich rechtzeitig zur vollständigen Befriedigung bezüglich fälliger Miete und Entschädigung."
    (publicGrace.findings rentNotice landlordCase),
  demo "ZAHLUNG-NACH-SCHONFRIST" "Die Zahlung erfolgt erst am ersten Tag nach dem Ablauf der Schonfrist."
    (lateGrace.findings rentNotice landlordCase),
  demo "ERNEUTE-SCHONFRISTZAHLUNG" "Der Kündigung ging vor zwei Jahren bereits eine nach Zahlung in der Schonfrist unwirksame Kündigung voraus."
    (repeatGrace.findings rentNotice landlordCase),
  demo "KAUTION-NACH-KUENDIGUNG-BEFRIEDIGT" "Der Sicherheitsrückstand wurde in der Schonfrist vollständig befriedigt. Die frühere unwirksame Kündigung betraf Mietrückstände."
    (depositGrace.findings depositNotice landlordCase),
  demo "KAUTION-VOR-KUENDIGUNGSZUGANG-BEFRIEDIGT" "Der Vermieter wurde wegen des einschlägigen Sicherheitsrückstands schon vor Zugang der Kündigung vollständig befriedigt."
    (alreadyPaid.findings depositNotice landlordCase),
  demo "ZWEI-MONATE-SEIT-RECHTSKRAFT" "Der Kündigung liegt ein Zahlungsrückstand nach einem rechtskräftigen Urteil über die erhöhte Miete zugrunde. Zwei Monate sind noch nicht abgelaufen."
    (judgment.findings landlordCase),
  demo "BISHERIGE-MIETE-TRAEGT-DEN-GRUND" "Der Rückstand aus der schon bisher geschuldeten Miete trägt für sich die Voraussetzungen der fristlosen Kündigung."
    (oldRent.findings landlordCase),
  demo "GRUND-IM-KUENDIGUNGSSCHREIBEN" "Das unterschriebene, zugegangene Kündigungsschreiben bezeichnet den wichtigen Grund rechtlich ausreichend."
    [writtenCause.finding landlordCase],
  demo "NACHTEILIGE-KUENDIGUNGSABREDEN" "Eine Klausel beschränkt gesetzliche Rechte des Mieters und eröffnet einen zusätzlichen gesetzlichen Vorschriften widersprechenden Kündigungsgrund für den Vermieter."
    (bothProhibitions.findings lease asOf)
]

end Examples

def package : Package :=
  ⟨"residential-extraordinary-termination","Besondere Gründe und Schutzregeln für die fristlose Wohnraummietkündigung (§ 569 BGB)",Examples.cases⟩

end GermanLegalLean.BGB.ResidentialExtraordinaryTermination
