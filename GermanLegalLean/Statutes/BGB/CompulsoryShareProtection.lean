import GermanLegalLean.Statutes.BGB.CompulsoryShareDeprivation

namespace GermanLegalLean.BGB.CompulsoryShareProtection

open Std.Internal (Rat)
open CompulsoryShareBasics (ClaimKey fact gap emit positiveDifference)
open CompulsoryShareDeprivation (Matter ProofAssertion strictlyBefore)
open PerformanceBreach (Occurrence)

abbrev riskSource := "bgb.2338.1.1.serious-risk-to-a-descendants-anticipated-acquisition"
abbrev successorSource := "bgb.2338.1.1.descendants-statutory-heirs-succeed-on-death-by-their-legal-shares"
abbrev legacySource := "bgb.2338.1.1.descendants-statutory-heirs-take-subsequent-legacies-on-death-by-their-legal-shares"
abbrev administrationSource := "bgb.2338.1.2.executor-may-administer-the-property-for-the-descendants-lifetime"
abbrev returnSource := "bgb.2338.1.2.descendant-has-a-right-to-the-annual-net-return"
abbrev correspondingSource := "bgb.2338.2.1.corresponding-form-reasons-and-burden-of-proof"
abbrev reformedSource := "bgb.2338.2.2.persistent-reform-from-wasteful-life-invalidates-the-order-at-opening"
abbrev dischargedSource := "bgb.2338.2.2.relevant-overindebtedness-ended-at-opening-invalidates-the-order"

structure ClauseKey where
  claim : ClaimKey
  document : String
  provision : String
  extent : String
  execution : String
  atExecution : Tick
  deriving BEq, Repr

def clauseKey (w : CompulsoryShareDeprivation.Disposition) : ClauseKey := ⟨w.claim,w.document,w.clause,w.extent,w.executed.name,w.executed.atTime⟩

inductive RiskKind where
  | wastefulness | overIndebtedness | other | unknown | disputed
  deriving BEq, Repr

def RiskKind.covered : RiskKind → Guard
  | .wastefulness | .overIndebtedness => .top
  | .other => .bottom
  | .unknown => gap riskSource "Die konkret festgestellte Gefährdung beruht auf Verschwendung oder Überschuldung"
  | .disputed => fact riskSource "Der gesetzlich erhebliche Gefährdungsgrund ist streitig" .disputed

structure Risk where
  clause : ClauseKey
  cause : String
  kind : RiskKind
  establishedAtExecution : Evidence := .unknown
  causesSeriousRiskToThisAcquisition : Evidence := .unknown
  statedInThisClause : Evidence := .unknown
  deriving Repr

def descendant (m : Matter) : Guard :=
  .all [m.beforeDeprivation,match m.claimant.relation with
    | .descendant .. => .top
    | .parent _ | .survivingSpouse _ | .other => .bottom
    | .unknown => gap riskSource "Die rechtliche Stellung als Abkömmling des Erblassers ist festgestellt"
    | .disputed => fact riskSource "Abstammung vom konkreten Erblasser ist streitig" .disputed]

def Risk.applies (r : Risk) (w : CompulsoryShareDeprivation.Disposition) (m : Matter) : Guard := .all [descendant m,w.bound m riskSource,
  .check "Der konkret bezeichnete Gefährdungsgrund betrifft genau diese Verfügung, Errichtung und den von ihr erfassten Erwerb"
    (r.clause == clauseKey w && !r.cause.isEmpty),
  r.kind.covered,
  fact riskSource "Die einschlägig eingeordnete Verschwendung oder Überschuldung besteht bei Errichtung im festgestellten Maß"
    r.establishedAtExecution,
  fact riskSource "Gerade dieses Verhalten beziehungsweise dieser Schuldenstand gefährdet den konkret bezeichneten späteren Erwerb erheblich"
    r.causesSeriousRiskToThisAcquisition]

def Risk.inWill (r : Risk) (w : CompulsoryShareDeprivation.Disposition) (m : Matter) : Guard := .all [r.applies w m,w.testamentaryForm m,
  fact correspondingSource "Der bei Errichtung im konkret belegten Maß bestehende Gefährdungsgrund ist in derselben Verfügung angegeben"
    r.statedInThisClause]

inductive StateAtOpening where
  | lastingChangeFromWastefulness (established : Evidence)
  | specificOverIndebtednessCeased (established : Evidence)
  | unknown | disputed
  deriving Repr

structure OpeningReview where
  clause : ClauseKey
  cause : String
  event : Occurrence
  circumstances : StateAtOpening
  deriving Repr

def OpeningReview.sameOpening (o : OpeningReview) (r : Risk) (m : Matter) (src : String) : Guard := .all [
  .check "Der spätere Befund betrifft dieselbe Schutzanordnung, ihren Grund und genau den Erbfall"
    (o.clause == r.clause && o.cause == r.cause && o.event.name == m.opening.name),
  if o.event.name == m.opening.name && o.event.established == .yes && m.opening.established == .yes &&
      o.event.atTime != m.opening.atTime then
    fact src "Demselben ausdrücklich bestätigten Erbfall sind widersprüchlich zwei Zeitpunkte zugeordnet" .disputed
  else .check "Das Fortbestehen oder der Wegfall wird zum tatsächlich belegten Erbfall beurteilt"
    (o.event.atTime == m.opening.atTime),
  o.event.observed m.claimant.estate.asOf "Zustand beim Erbfall und derselbe Tod sind festgestellt" [src]]

def OpeningReview.noLongerApplies (o : OpeningReview) (r : Risk) (m : Matter) : Guard :=
  match r.kind,o.circumstances with
  | .wastefulness,.lastingChangeFromWastefulness e => .all [o.sameOpening r m reformedSource,
      fact reformedSource "Der Abkömmling hat sich bei diesem Erbfall dauerhaft vom konkret verschwenderischen Leben abgewendet" e]
  | .overIndebtedness,.specificOverIndebtednessCeased e => .all [o.sameOpening r m dischargedSource,
      fact dischargedSource "Die konkret für die Errichtung maßgebliche Überschuldung besteht beim Erbfall nicht mehr" e]
  | _,.disputed => fact correspondingSource "Der Fortbestand des bei Errichtung konkret angegebenen Grundes ist streitig" .disputed
  | _,_ => gap correspondingSource "Der Fortbestand genau der für diese Anordnung bezeichneten Gefährdung ist beim Erbfall geprüft"

def OpeningReview.remains (o : OpeningReview) (r : Risk) (m : Matter) : Guard := .all [
  o.sameOpening r m correspondingSource,.deny (o.noLongerApplies r m)]

inductive ProtectedProperty where
  | propertyLeftToTheDescendant (subject : String) (legallyWithinThisProtectedAcquisition : Evidence)
  | compulsoryShare (identity : ClaimKey) (subject : String) (legallyWithinThisProtectedAcquisition : Evidence)
  | unknown | disputed
  deriving Repr

def ProtectedProperty.subject : ProtectedProperty → String
  | .propertyLeftToTheDescendant subject _ | .compulsoryShare _ subject _ => subject
  | _ => "geschützter Gegenstand"

def ProtectedProperty.bound (p : ProtectedProperty) (m : Matter) (src : String) : Guard :=
  match p with
  | .propertyLeftToTheDescendant subject confirmed => .all [
      .check "Der nachgelassene Gegenstand oder Ausschnitt ist bezeichnet" !subject.isEmpty,
      fact src "Der bezeichnete Gegenstand wurde dem Abkömmling im gesetzlichen Sinn hinterlassen" confirmed]
  | .compulsoryShare identity subject confirmed => .all [
      .check "Der bezeichnete Anspruch betrifft den Pflichtteil dieses Abkömmlings für exakt diesen Nachlass"
        (identity == m.scope && !subject.isEmpty),
      fact src "Der bezeichnete Ausschnitt gehört zum tatsächlich gebührenden Pflichtteil dieses Abkömmlings" confirmed]
  | .unknown => gap src "Hinterlassener Gegenstand oder gebührender Pflichtteil ist für diesen Ausschnitt festgestellt"
  | .disputed => fact src "Gegenstand der konkreten Anordnung oder des Pflichtteils ist streitig" .disputed

inductive SuccessionMode where
  | subsequentHeirs | subsequentLegatees | different | unknown | disputed
  deriving BEq, Repr

def SuccessionMode.source : SuccessionMode → String
  | .subsequentLegatees => legacySource
  | _ => successorSource

structure TransferPlan where
  clause : ClauseKey
  property : ProtectedProperty
  mode : SuccessionMode
  transfersOnlyAfterThisDescendantDies : Evidence := .unknown
  distributesToTheirStatutoryHeirsUsingThoseShares : Evidence := .unknown
  deriving Repr

def TransferPlan.qualified (p : TransferPlan) (w : CompulsoryShareDeprivation.Disposition) (m : Matter) : Guard := .all [
  .check "Die konkrete Anordnung ist genau der Urkunde, Klausel und Errichtung zugeordnet" (p.clause == clauseKey w),
  p.property.bound m p.mode.source,
  match p.mode with
  | .subsequentHeirs | .subsequentLegatees => .top
  | .different => .bottom
  | .unknown => gap successorSource "Die konkrete Anordnung verwendet Nacherben oder Nachvermächtnisnehmer"
  | .disputed => fact successorSource "Rechtliche Art der auf den Tod des Abkömmlings bezogenen Verfügung ist streitig" .disputed,
  fact p.mode.source "Der gesetzlich bezeichnete Übergang ist an den Tod des bezeichneten Abkömmlings geknüpft"
    p.transfersOnlyAfterThisDescendantDies,
  fact p.mode.source "Die Anordnung bestimmt gerade die gesetzlichen Erben dieses Abkömmlings nach ihren gesetzlichen Erbteilen"
    p.distributesToTheirStatutoryHeirsUsingThoseShares]

structure Management where
  clause : ClauseKey
  property : ProtectedProperty
  executor : String
  assignment : String
  isExerciseOfThisProtectiveAdministration : Evidence := .unknown
  extendsToLifeOfThisDescendant : Evidence := .unknown
  deriving Repr

def Management.qualified (a : Management) (w : CompulsoryShareDeprivation.Disposition) (m : Matter) : Guard := .all [
  .check "Verwaltung und konkret eingesetzter Testamentsvollstrecker sind derselben Schutzklausel zugeordnet"
    (a.clause == clauseKey w && !a.executor.isEmpty && !a.assignment.isEmpty && a.executor != w.testator),
  a.property.bound m administrationSource,
  fact administrationSource "Die testamentarische Verwaltung dieses Ausschnitts ist genau diesem Testamentsvollstrecker zugewiesen"
    a.isExerciseOfThisProtectiveAdministration,
  fact administrationSource "Die zugeordnete Verwaltung ist für die Lebenszeit des konkret geschützten Abkömmlings angeordnet"
    a.extendsToLifeOfThisDescendant]

structure SuccessorMatter where
  transfer : ClauseKey
  scopeOfProperty : String
  laterDeath : Occurrence
  statutorySuccession : IntestateSuccession.Facts
  exactAssignmentStillAppliesAtThisDeath : Evidence := .unknown
  deriving Repr

def SuccessorMatter.bound (s : SuccessorMatter) (p : TransferPlan) (m : Matter) : Guard :=
  let context := s.statutorySuccession.context
  .all [context.death,
    .check "Zweiter Erbfall und sein gesetzlicher Erbenstand gehören zum geschützten Abkömmling und demselben Übergangsausschnitt"
      (s.transfer == p.clause && s.scopeOfProperty == p.property.subject && context.decedent == m.claimant.beneficiary.id &&
        context.id != m.claimant.estate.id && context.estate != m.claimant.estate.estate && context.asOf == m.claimant.estate.asOf &&
        context.fallAt == s.laterDeath.atTime && !s.laterDeath.name.isEmpty),
    s.laterDeath.observed context.asOf "Der Tod des durch die Anordnung geschützten Abkömmlings" [p.mode.source],
    strictlyBefore m.opening s.laterDeath p.mode.source "Der Erbfall des Abkömmlings folgt auf den Erbfall des ersten Erblassers",
    fact p.mode.source "Die konkrete Anordnung gilt für genau diesen nachfolgenden Erwerb noch"
      s.exactAssignmentStillAppliesAtThisDeath]

def SuccessorMatter.asStatutoryComparison (s : SuccessorMatter) : IntestateSuccession.Facts :=
  {s.statutorySuccession with context.intestacyApplies := .yes}

structure AnnualAccount where
  management : ClauseKey
  scopeOfProperty : String
  executor : String
  assignment : String
  paymentYear : String
  fromTime : Tick
  throughTime : Tick
  currency : String
  realizedYield : Rat
  deductibleExpenses : Rat
  accountsForAnEntireLegalYearOfAdministration : Evidence := .unknown
  descendantEntitledForThisTime : Evidence := .unknown
  deriving Repr

def AnnualAccount.bound (y : AnnualAccount) (a : Management) (m : Matter) : Guard := .all [
  .check "Die vollständige Jahresabrechnung betrifft dieselbe Verwaltung, insbesondere ihre Person, Vermögensmasse, Währung und Laufzeit"
    (y.management == a.clause && y.scopeOfProperty == a.property.subject && y.executor == a.executor && y.assignment == a.assignment &&
      !y.paymentYear.isEmpty && !y.currency.isEmpty && m.opening.atTime ≤ y.fromTime && y.fromTime < y.throughTime &&
      y.throughTime ≤ m.claimant.estate.asOf && 0 ≤ y.realizedYield && 0 ≤ y.deductibleExpenses),
  fact returnSource "Die zu berücksichtigenden Erträge und nach Gesetz abziehbaren Kosten sind für das genaue Abrechnungsjahr vollständig festgestellt"
    y.accountsForAnEntireLegalYearOfAdministration,
  fact returnSource "Diese Jahresabrechnung gehört vollständig zum rechtlich relevanten Lebens- und Anspruchszeitraum des Abkömmlings"
    y.descendantEntitledForThisTime]

structure Review where
  matter : Matter
  disposition : CompulsoryShareDeprivation.Disposition
  risk : Risk
  opening : OpeningReview
  transfer : Option TransferPlan := none
  management : Option Management := none
  proof : Option ProofAssertion := none

def Review.initial (r : Review) : Guard := r.risk.inWill r.disposition r.matter

def Review.atOpening (r : Review) : Guard := .all [r.initial,r.opening.remains r.risk r.matter]

def Review.transferRule (r : Review) (p : TransferPlan) : Guard := .all [r.atOpening,p.qualified r.disposition r.matter]

def Review.annualRight (r : Review) (a : Management) : Guard := .all [r.atOpening,a.qualified r.disposition r.matter]

def Review.successorScope (r : Review) (s : SuccessorMatter) (p : TransferPlan) : Guard := .all [
  r.transferRule p,s.bound p r.matter,
  strictlyBefore r.disposition.executed s.laterDeath p.mode.source "Der spätere Erbfall folgt auf die Errichtung der Schutzanordnung"]

def Review.successors (r : Review) (s : SuccessorMatter) : Option (List IntestateSuccession.Share) := do
  let p ← r.transfer
  if (r.successorScope s p).established then s.asStatutoryComparison.shares else none

theorem Review.successors_sum_to_one (r : Review) (s : SuccessorMatter) (ratios : List IntestateSuccession.Share)
    (computed : r.successors s = some ratios) : IntestateSuccession.shareSum ratios = 1 := by
  cases h : r.transfer with
  | none => simp [successors,h] at computed
  | some p =>
    by_cases ok : (r.successorScope s p).established = true
    · have result : s.asStatutoryComparison.shares = some ratios := by
        simpa [successors,h,ok] using computed
      exact s.asStatutoryComparison.shares_sum_one ratios result
    · simp [successors,h,ok] at computed

def Review.annualMeasure (r : Review) (y : AnnualAccount) (a : Management) (later : Option SuccessorMatter) : Guard :=
  let afterDeath := match later with
    | some s =>
      let second := s.statutorySuccession.context
      if second.decedent == r.matter.claimant.beneficiary.id && second.fallAt == s.laterDeath.atTime &&
          s.laterDeath.established == .yes && second.deathEstablished == .yes &&
          s.laterDeath.atTime < y.throughTime && y.descendantEntitledForThisTime == .yes then
        fact returnSource "Eine nachweisliche Lebenszeitgrenze widerspricht dem zugeordneten angeblichen Jahresabrechnungszeitraum" .disputed
      else .top
    | none => .top
  .all [r.annualRight a,y.bound a r.matter,afterDeath]

def Review.amountFor (r : Review) (y : AnnualAccount) (later : Option SuccessorMatter := none) : Option Rat := do
  let a ← r.management
  if (r.annualMeasure y a later).established then
    some (positiveDifference y.realizedYield y.deductibleExpenses)
  else none

def Review.proofBurden (r : Review) : Guard :=
  r.proof.elim (gap correspondingSource "Der auf die Schutzanordnung gestützte konkrete Antragsteller ist bezeichnet")
    (·.applies r.disposition r.matter r.risk.cause)

structure CauseCoverage where
  clause : ClauseKey
  cause : String
  affectedExtentDependsExclusivelyOnThisCause : Evidence := .unknown
  deriving Repr

def CauseCoverage.applies (c : CauseCoverage) (r : Review) : Guard := .all [
  .check "Die Beurteilung der Klauselwirkung gehört zum selben Grund und konkret bezeichneten Ausschnitt"
    (c.clause == clauseKey r.disposition && c.cause == r.risk.cause),
  fact correspondingSource "Die konkrete Anordnung in diesem Ausschnitt beruht rechtsentscheidend allein auf diesem Schutzgrund"
    c.affectedExtentDependsExclusivelyOnThisCause]

def Review.findings (r : Review) (successors : Option SuccessorMatter := none)
    (year : Option AnnualAccount := none) (coverage : Option CauseCoverage := none) : List (Branch String) :=
  let subject := r.matter.subject ++ " · " ++ r.disposition.document ++ " · " ++ r.disposition.clause ++ " · " ++ r.disposition.extent
  let cause := subject ++ " · " ++ r.risk.cause
  let atTime := some r.matter.opening.atTime
  let affected := r.transfer.elim subject (fun p => subject ++ " · " ++ p.property.subject)
  let administered := r.management.elim subject (fun a => subject ++ " · " ++ a.property.subject ++ " · " ++ a.executor)
  let arrangement (mode : SuccessionMode) := r.transfer.elim (gap mode.source "Die konkret angeordnete Weitergabe ist festgestellt")
    (fun p => .all [r.transferRule p,.check "Die bezeichnete Schutzanordnung verwendet gerade diese Rechtsfolge" (p.mode == mode)])
  let income := r.management.elim (gap returnSource "Die konkret eingerichtete lebenslange Verwaltung ist festgestellt") (r.annualRight ·)
  let applied := r.proof.elim "Die konkret geltend machende Person" (·.person)
  let protectionSpecified := Guard.any [
    r.transfer.elim (gap successorSource "Eine konkrete Anordnung nach dem Tod des Abkömmlings ist vorgesehen") (·.qualified r.disposition r.matter),
    r.management.elim (gap administrationSource "Eine konkrete Verwaltung für die Lebenszeit des Abkömmlings ist vorgesehen") (·.qualified r.disposition r.matter)]
  let ended (kind : RiskKind) := .all [r.initial,
    .check "Der konkret bezeichnete anfängliche Schutzgrund fällt unter diesen gesetzlichen Wegfall" (r.risk.kind == kind),
    protectionSpecified,r.opening.noLongerApplies r.risk r.matter]
  let invalidation (kind : RiskKind) := .all [ended kind,
    coverage.elim (gap correspondingSource "Die konkrete Schutzanordnung stützt sich im geprüften Umfang auf genau diesen Grund") (·.applies r)]
  let shares := successors.bind (r.successors ·)
  let value := year.bind (fun accounts => r.amountFor accounts successors)
  let accountGuard := match year,r.management with
    | some y,some a => r.annualMeasure y a successors
    | _,_ => gap returnSource "Jahreszeitraum, Erträge und abzugsfähige Kosten sind rechtlich bestimmt"
  let successorGuard := match successors,r.transfer with
    | some s,some p => r.successorScope s p
    | _,_ => gap successorSource "Der weitere Erbfall ist der konkret bezeichneten Anordnung zugeordnet"
  [emit "2338-concrete-risk-from-wastefulness-or-overindebtedness-reaches-the-legal-threshold" cause
    "Die konkret festgestellte Verschwendung oder Überschuldung gefährdet den späteren Erwerb des Abkömmlings erheblich."
    riskSource (r.risk.applies r.disposition r.matter) (some r.disposition.executed.atTime),
   emit "2338-appropriately-stated-protective-order-has-the-required-testamentary-form" subject
    "Die konkrete Schutzanordnung steht in einer wirksamen letztwilligen Verfügung und gibt den bei Errichtung bestehenden Grund an."
    correspondingSource r.initial (some r.disposition.executed.atTime),
   emit "2338-person-asserting-the-protective-ground-has-the-burden-of-proof" subject
    s!"{applied} trägt für den konkret geltend gemachten Schutzgrund die Beweislast."
    correspondingSource r.proofBurden (r.proof.map (·.asserted.atTime)),
   emit "2338-subsequent-heirs-derive-from-the-descendants-statutory-heirs" affected
    "Die konkret geprüfte Beschränkung setzt für die Zeit nach dem Tod des Abkömmlings dessen gesetzliche Erben als Nacherben zu ihren gesetzlichen Anteilen ein."
    successorSource (arrangement .subsequentHeirs) atTime,
   emit "2338-subsequent-legatees-derive-from-the-descendants-statutory-heirs" affected
    "Die konkret geprüfte Beschränkung setzt für die Zeit nach dem Tod des Abkömmlings dessen gesetzliche Erben als Nachvermächtnisnehmer zu ihren gesetzlichen Anteilen ein."
    legacySource (arrangement .subsequentLegatees) atTime,
   emit "2338-lifetime-administration-is-assigned-to-the-named-executor" administered
    "Der Erblasser hat die Verwaltung des bezeichneten Ausschnitts für die Lebenszeit des Abkömmlings dem bezeichneten Testamentsvollstrecker übertragen."
    administrationSource income atTime,
   emit "2338-descendant-has-the-annual-net-return-right" administered
    "Für die wirksame Verwaltung hat der Abkömmling Anspruch auf den jährlichen Reinertrag des konkret erfassten Ausschnitts."
    returnSource income atTime,
   emit "2338-the-specified-wastefulness-ended-at-the-opening" cause
    "Der Abkömmling hat sich bei Erbfall dauerhaft vom konkret als Schutzgrund bezeichneten verschwenderischen Leben abgewendet."
    reformedSource (ended .wastefulness) atTime,
   emit "2338-the-specified-overindebtedness-ended-at-the-opening" cause
    "Die konkret als Schutzgrund angegebene Überschuldung besteht beim Erbfall nicht mehr."
    dischargedSource (ended .overIndebtedness) atTime,
   emit "2338-lastingly-reformed-wastefulness-invalidates-this-order" subject
    "Die Anordnung ist unwirksam, weil sich der Abkömmling bei Erbfall dauerhaft vom konkret verschwenderischen Leben abgewendet hat."
    reformedSource (invalidation .wastefulness) atTime,
   emit "2338-overindebtedness-has-ended-and-invalidates-this-order" subject
    "Die Anordnung ist unwirksam, weil die bei Errichtung konkret maßgebliche Überschuldung bei Erbfall nicht mehr besteht."
    dischargedSource (invalidation .overIndebtedness) atTime,
   emit "2338-exact-annual-net-return-payable-for-the-stated-period" administered
    (value.elim "Der Reinertrag im konkret bezeichneten Abrechnungsjahr ist beziffert."
      (fun v => year.elim "Der Reinertrag des geprüften Jahres ist beziffert."
        (fun y => s!"Reinertrag für {y.paymentYear}: {v} kleinere Währungseinheiten ({y.currency}).")))
    returnSource accountGuard
    (year.map (·.throughTime)),
   emit "2338-specified-successors-and-their-shares-on-this-descendants-death" affected
    (shares.elim "Die gesetzlichen Erben des Abkömmlings und ihre gesetzlichen Quoten sind für seinen tatsächlichen Erbfall bestimmt."
      (fun allocated => "Gesetzliche Beteiligung im geprüften Umfang: " ++ String.intercalate ", "
        (allocated.map fun s => s.person ++ " mit Quote " ++ toString s.quota)))
    (r.transfer.elim successorSource (·.mode.source))
    (.all [successorGuard,if shares.isSome then .top else gap successorSource "Die konkret maßgebliche gesetzliche Erbfolge ist für diesen Übergang geklärt"])
    (successors.map (·.laterDeath.atTime))]

namespace Examples

open Std.Internal (mkRat)
open CompulsoryShareBasics.Examples (living)
open CompulsoryShareDeprivation.Examples (reviewed)

private def caseMatter := reviewed.matter
private def protection : CompulsoryShareDeprivation.Disposition := {reviewed.disposition with clause := "Schutzanordnung K91",extent := "Erwerb aus dem bezeichneten Pflichtteil"}
private def marker := clauseKey protection
private def wealthRisk : Risk := ⟨marker,"Belegt wiederkehrende Vermögensverschwendung P21",.wastefulness,.yes,.yes,.yes⟩
private def stable : OpeningReview := ⟨marker,wealthRisk.cause,caseMatter.opening,.lastingChangeFromWastefulness .no⟩
private def legacyProperty : ProtectedProperty := .compulsoryShare caseMatter.scope "Nachlassgebundener Pflichtteil K77" .yes
private def transferPlan : TransferPlan := ⟨marker,legacyProperty,.subsequentHeirs,.yes,.yes⟩
private def legacyPlan : TransferPlan := {transferPlan with mode := .subsequentLegatees}
private def administration : Management := ⟨marker,legacyProperty,"Linus","Testamentsvollstreckung V91",.yes,.yes⟩
private def asserted : ProofAssertion := ⟨caseMatter.scope,protection.document,protection.clause,protection.extent,
  wealthRisk.cause,"Die gesetzliche Erbin",⟨"Geltendmachung der Beschränkung D20",210,.yes⟩,.yes,.unknown⟩
private def ordinary : Review := ⟨caseMatter,protection,wealthRisk,stable,some transferPlan,some administration,some asserted⟩
private def debt : Risk := ⟨marker,"Bekannte Überschuldung aus Akten T45",.overIndebtedness,.yes,.yes,.yes⟩
private def discharged : Review := {
  ordinary with
  risk := debt
  opening := {stable with cause := debt.cause,circumstances := .specificOverIndebtednessCeased .yes} }
private def reformed : Review := {ordinary with opening.circumstances := .lastingChangeFromWastefulness .yes}
private def unverifiedChange : Review := {ordinary with opening.circumstances := .lastingChangeFromWastefulness .unknown}
private def discrepantEvents : Review := {ordinary with opening.event.atTime := caseMatter.opening.atTime + 1}
private def noLegalQuotas : TransferPlan := {transferPlan with distributesToTheirStatutoryHeirsUsingThoseShares := .no}
private def unrelated : Review := {ordinary with opening.cause := "Nur eine andere Verschuldung"}
private def laterEstate : IntestateSuccession.Context :=
  ⟨"Nachlass E31","Konkreter zweiter Erbfall",caseMatter.claimant.beneficiary.id,"Nachlass der Abkömmlingin",
    323,caseMatter.claimant.estate.asOf,.yes,.yes,.no⟩
private def group : IntestateSuccession.Family := {
  people := [living "Beate",living "Claudia"]
  legalRelationshipsReviewed := .yes
  descendants := ⟨[.line "Beate" .yes .yes [],.line "Claudia" .yes .yes []],.yes⟩ }
private def later : SuccessorMatter := ⟨marker,legacyProperty.subject,⟨"Späterer Tod D32",323,.yes⟩,
  ⟨laterEstate,group,none,.yes,[],[]⟩,.yes⟩
private def laterAlias : SuccessorMatter := {later with laterDeath.name := protection.executed.name}
private def laterTestate : SuccessorMatter := {later with statutorySuccession.context.intestacyApplies := .no}
private def yearA : AnnualAccount := ⟨marker,legacyProperty.subject,administration.executor,administration.assignment,"Zugeordnetes Wirtschaftsjahr A62",
  190,310,"EUR",40000,13000,.yes,.yes⟩
private def deficit : AnnualAccount := {yearA with deductibleExpenses := 48000}
private def throughAnotherDeath : AnnualAccount := {yearA with throughTime := 346}
private def otherAppointment : Review := {ordinary with management := some {administration with assignment := "Anderweitige Ernennung V92"}}
private def soleWastefulness : CauseCoverage := ⟨marker,wealthRisk.cause,.yes⟩
private def soleDebt : CauseCoverage := ⟨marker,debt.cause,.yes⟩
private def otherReasonStands : CauseCoverage := {soleDebt with affectedExtentDependsExclusivelyOnThisCause := .no}
private def findingSupported (r : Review) (src : String) (coverage : Option CauseCoverage) : Bool :=
  (r.findings none none coverage).any (fun f => f.id == src && f.supported)
private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

set_option maxHeartbeats 95000000
set_option maxRecDepth 18000

theorem statutory_successor_modes_have_their_own_scope_and_actual_ratios :
    (ordinary.transferRule transferPlan).established && (ordinary.transferRule legacyPlan).established &&
    (ordinary.transferRule noLegalQuotas).established false &&
    (ordinary.successors later).map (fun shares => shares.map (fun s => (s.person,s.quota))) ==
      some [("Beate",mkRat 1 2),("Claudia",mkRat 1 2)] &&
    ordinary.successors laterTestate == ordinary.successors later &&
    (ordinary.successors laterAlias).isNone && disputed (ordinary.successorScope laterAlias transferPlan) := by decide +kernel

theorem the_annual_net_return_depends_on_an_effective_management_and_an_independent_account :
    (ordinary.annualRight administration).established && ordinary.amountFor yearA == some 27000 &&
    ordinary.amountFor deficit == some 0 && (ordinary.amountFor throughAnotherDeath (some later)).isNone &&
    disputed (ordinary.annualMeasure throughAnotherDeath administration (some later)) &&
    (otherAppointment.amountFor yearA).isNone &&
    (ordinary.amountFor {yearA with accountsForAnEntireLegalYearOfAdministration := .unknown}).isNone := by decide +kernel

theorem risk_removal_and_missing_form_and_proof_inputs_have_distinct_results :
    (reformed.opening.noLongerApplies reformed.risk reformed.matter).established && reformed.atOpening.established false &&
    (discharged.opening.noLongerApplies discharged.risk discharged.matter).established && discharged.atOpening.established false &&
    openGuard unverifiedChange.atOpening && unrelated.successors later == none &&
    disputed discrepantEvents.atOpening && ({ordinary with risk.statedInThisClause := .no}.initial).established false &&
    ordinary.proofBurden.established := by decide +kernel

theorem the_loss_of_a_single_reason_does_not_invalidate_a_separately_grounded_extent :
    findingSupported discharged "2338-the-specified-overindebtedness-ended-at-the-opening" (some otherReasonStands) &&
    !(findingSupported discharged "2338-overindebtedness-has-ended-and-invalidates-this-order" (some otherReasonStands)) &&
    findingSupported discharged "2338-overindebtedness-has-ended-and-invalidates-this-order" (some soleDebt) &&
    findingSupported reformed "2338-lastingly-reformed-wastefulness-invalidates-this-order" (some soleWastefulness) := by decide +kernel

private def row (id description : String) (r : Review) (s : Option SuccessorMatter := none) (y : Option AnnualAccount := none)
    (coverage : Option CauseCoverage := none) : PackageCase :=
  ⟨"CSPT-" ++ id,description,r.findings s y coverage,some r.matter.claimant.estate.asOf,[],
   ["Die rechtliche Beurteilung des Gefährdungsmaßes, der Schutzanordnung und des Abrechnungsjahres ist für den jeweils konkret bezeichneten Zeitraum und Umfang zugeordnet."]⟩

def cases : List PackageCase := [
  row "STATUTORY-HEIRS-RECEIVE-THE-SHARES" "Die auf den genau bezeichneten Pflichtteil gerichtete Schutzanordnung setzt die gesetzlichen Erben des Abkömmlings als Nacherben ein. Der zweite Erbfall und zwei gleiche gesetzliche Quoten sind festgestellt." ordinary (some later),
  row "DESCENDANTS-OWN-WILL-LEAVES-REFERENCE-SHARES-UNCHANGED" "Der Abkömmling hat ein eigenes Testament. Für den von der früheren Schutzanordnung erfassten Ausschnitt werden die dadurch verwendeten hypothetischen gesetzlichen Quoten ermittelt." ordinary (some laterTestate),
  row "SUBSEQUENT-LEGATEES-RECEIVE-THE-SHARES" "Im Vergleichsfall werden die gesetzlichen Erben desselben Abkömmlings rechtlich als Nachvermächtnisnehmer eingesetzt." {ordinary with transfer := some legacyPlan} (some later),
  row "DISTRIBUTION-DOES-NOT-FOLLOW-STATUTORY-SHARES" "Das konkret bezeichnete Testament will die Weitergabe abweichend von den gesetzlichen Erbteilen ordnen." {ordinary with transfer := some noLegalQuotas,management := none} (some later),
  row "ANNUAL-NET-YIELD" "Die Verwaltung des bezeichneten Zuwendungsausschnitts ist für die Lebenszeit bestimmt. Im vollständig belegten rechtlichen Abrechnungsjahr fallen 40000 Cent Ertrag und 13000 Cent abzugsfähige Kosten an." ordinary none (some yearA),
  row "ANNUAL-COSTS-EXCEED-YIELD" "Die ausdrücklich festgestellten abzugsfähigen Kosten liegen über dem Ertrag des einschlägigen Abrechnungsjahrs." ordinary none (some deficit),
  row "ANNUAL-FILE-EXTENDS-BEYOND-DEATH" "Die als zu Lebzeiten bezogene Jahresabrechnung reicht über den am gleichen Fall belegten tatsächlichen zweiten Erbfall hinaus." ordinary (some later) (some throughAnotherDeath),
  row "ANNUAL-FILE-BELONGS-TO-ANOTHER-ASSIGNMENT" "Die Person des Vollstreckers ist dieselbe, doch die Jahresakte gehört zu einer anderen konkret bezeichneten Ernennung." otherAppointment none (some yearA),
  row "LATER-DEATH-AND-WILL-SHARE-AN-ID" "Späterer Erbfall und Errichtung der konkreten Schutzanordnung verwenden dieselbe Ereigniskennung mit verschieden belegter Zeit." ordinary (some laterAlias),
  row "ENDURING-REFORM-FROM-WASTEFULNESS" "Beim ersten Erbfall hat sich der Abkömmling nach den konkret gebundenen Feststellungen dauerhaft vom früheren verschwenderischen Leben abgewendet." reformed none none (some soleWastefulness),
  row "SPECIFIC-OVERINDEBTEDNESS-ENDED" "Die konkret im Schutztestament angegebene und bei Errichtung erhebliche Überschuldung ist beim Erbfall beseitigt." discharged none none (some soleDebt),
  row "OTHER-INDEPENDENT-GROUND-MAINTAINS-THE-EXTENT" "Die Überschuldung besteht nicht mehr. Ein weiterer rechtlich eigenständig tragender Schutzgrund ist im bezeichneten Ausschnitt festgestellt." discharged none none (some otherReasonStands),
  row "DURABLE-CHANGE-UNKNOWN" "Die frühere Gefährdung ist festgestellt, die Dauerhaftigkeit eines späteren Verhaltenswechsels bleibt zur Zeit des Erbfalls offen." unverifiedChange,
  row "OTHER-CAUSE-CEASED" "Der beim Erbfall geprüfte Wegfall betrifft nach seiner Kennung eine andere Ursache als die Schutzanordnung." unrelated,
  row "SAME-DEATH-WITH-TWO-DATES" "Die Unterlagen weisen für denselben konkret bezeichneten Erbfall zwei nachgewiesene Zeitmarken aus." discrepantEvents,
  row "GROUND-NOT-STATED-IN-WILL" "Die erhebliche Gefährdung ist belegt. Das konkrete Testament enthält ihren Grund nach den Feststellungen nicht." {ordinary with risk.statedInThisClause := .no}]

end Examples

def package : Package := ⟨"compulsory-share-protection","Pflichtteilsbeschränkung nach § 2338 BGB",Examples.cases⟩

end GermanLegalLean.BGB.CompulsoryShareProtection
