import GermanLegalLean.Statutes.BGB.SubsidisedHeatingRent

namespace GermanLegalLean.BGB.SimplifiedModernisationRent

open AvoidanceGrounds (Moment Observation)
open Deadlines (Date dateText)
open LeaseObligationsAndRentReduction (LeaseRef ProjectRef)
open ModernisationRentDeclaration (Declaration PreviousAnnouncement firstChargedDay)
open ModernisationRentIncrease (Works Increase FundingLedger CostLedger cents before noLater announcedVariance noticeDossierBound)
open Obligations (Datum)
open ResidentialRentAgreements (Scope ProtectedRentClause)
open Std.Internal (Rat mkRat)

abbrev ceilingSource := "bgb.559c.1.1.simplified-procedure-ten-thousand-euros-before-flat-deduction"
abbrev deductionSource := "bgb.559c.1.2.thirty-percent-flat-maintenance-deduction"
abbrev hardshipExcludedSource := "bgb.559c.1.3.no-financial-hardship-balancing-in-ordinary-simplified-procedure"
abbrev interestExcludedSource := "bgb.559c.1.3.no-interest-benefit-deduction-under-559a-2-sentences-1-to-3"
abbrev heatingExceptionSource := "bgb.559c.1.3.heating-work-retains-financial-hardship-balancing"
abbrev budgetSource := "bgb.559c.2.1.previous-claimed-modernisation-costs-reduce-five-year-budget"
abbrev declarationSource := "bgb.559c.3.1.corresponding-application-of-559b-to-the-simplified-procedure"
abbrev explicitSource := "bgb.559c.3.2.the-declaration-identifies-the-simplified-procedure"
abbrev lockSource := "bgb.559c.4.1.five-year-bar-on-regular-or-subsidised-increases-after-simplified-demand"
abbrev mandatedSource := "bgb.559c.4.2.1.exception-for-previously-unforeseeable-statutory-work"
abbrev ownersSource := "bgb.559c.4.2.2.exception-for-condominium-resolution-at-least-two-years-after-receipt"
abbrev specialSource := "bgb.559e.4.1.corresponding-simplified-procedure-calculation-and-lock"

private def fact (source msg : String) (e : Evidence) : Guard := .fact msg e [source]
private def gap (source msg : String) : Guard := fact source msg .unknown
private def mark (id subject label : String) (refs : List String) (g : Guard) (atTime : Option Tick := none) : Branch String :=
  ⟨id,refs,subject,label,g,if g.established then atTime else none⟩
private def nonnegative (n : Rat) : Rat := if n < 0 then 0 else n

private def beforeMoment (a b : Moment) (source message : String) : Guard :=
  if a.noLaterThan b && b.noLaterThan a then gap source message
  else .check message (a.noLaterThan b)

private def opposed (a b : Evidence) : Bool :=
  a == .disputed || b == .disputed || (a == .yes && b == .no) || (a == .no && b == .yes)

private def inconsistentTimes : Observation → Observation → Bool
  | .disputed,_ | _,.disputed | .occurred _,.absent | .absent,.occurred _ => true
  | .occurred a,.occurred b => !(a.noLaterThan b && b.noLaterThan a)
  | _,_ => false

inductive EarlierRoute where
  | simplified559c | ordinary559 | subsidised559e | other | unknown | disputed
  deriving BEq, Repr

structure EarlierCosts where
  lease : LeaseRef
  claim : String
  route : EarlierRoute
  actualIncreaseAt : Observation
  previouslyClaimedModernisationCents : Datum Nat := .unknown
  legallyIncreasedThisRent : Evidence := .unknown
  costsBelongToTheBoundIncreaseBeforeTheFlatDeduction : Evidence := .unknown
  deriving Repr

structure FiveYearBudget where
  lease : LeaseRef
  currentDemand : String
  reference : Moment
  startExclusive : Date
  legallyDeterminedLookbackForThisDemand : Evidence := .unknown
  prior : List EarlierCosts := []
  allPotentiallyRelevantIncreasesRecorded : Evidence := .unknown
  deriving Repr

def EarlierCosts.counted (h : EarlierCosts) (b : FiveYearBudget) (s : Scope) : Guard × Option Nat :=
  if h.lease != b.lease || h.claim.isEmpty || h.claim == b.currentDemand then
    (gap budgetSource "Die frühere Erhöhung ist konkret für dieselbe Wohnung und als eigenständige Erklärung zugeordnet",none)
  else
    match h.route,h.actualIncreaseAt with
    | .other,_ => (.top,some 0)
    | _,.absent =>
      if h.legallyIncreasedThisRent == .yes then
        (fact budgetSource "Die frühere wirksame Erhöhung und das Fehlen eines Erhöhungsereignisses sind widersprüchlich" .disputed,none)
      else (.top,some 0)
    | .unknown,_ | _,.unknown => (gap budgetSource "Rechtsgrund und Zeitpunkt der früheren Bestandserhöhung sind geklärt",none)
    | .disputed,_ | _,.disputed => (fact budgetSource "Früherer Erhöhungsgrund oder Beginn ist streitig" .disputed,none)
    | _,.occurred time =>
      if !before b.startExclusive time.day || !time.noLaterThan b.reference then (.top,some 0)
      else if h.legallyIncreasedThisRent == .no then (.top,some 0)
      else
        let inLease := s.during h.actualIncreaseAt budgetSource
        let test := Guard.all [
          beforeMoment time b.reference budgetSource "Die frühere Erhöhung war bereits vor dieser Erhöhungsakte wirksam",
          if inLease.established false && h.legallyIncreasedThisRent == .yes then
            fact budgetSource "Die behauptete wirksame Erhöhung liegt außerhalb des ihr zugeordneten Mietverhältnisses" .disputed
          else inLease,
          fact budgetSource "Diese Miete wurde im maßgeblichen Zeitraum durch eine frühere Erhöhung nach § 559, § 559c oder § 559e tatsächlich erhöht"
            h.legallyIncreasedThisRent,
          fact budgetSource "Erfasst ist der im früheren Verfahren für Modernisierung geltend gemachte Kostenbetrag vor dem Abzug"
            h.costsBelongToTheBoundIncreaseBeforeTheFlatDeduction,
          h.previouslyClaimedModernisationCents.checked "Früher geltend gemachte Modernisierungskosten" [budgetSource] (fun _ => .top)]
        (test,if test.established then h.previouslyClaimedModernisationCents.value? else none)

def EarlierCosts.contradicts (a b : EarlierCosts) : Bool :=
  (a.route != .unknown && b.route != .unknown && a.route != b.route) ||
  inconsistentTimes a.actualIncreaseAt b.actualIncreaseAt ||
  opposed a.legallyIncreasedThisRent b.legallyIncreasedThisRent ||
  opposed a.costsBelongToTheBoundIncreaseBeforeTheFlatDeduction b.costsBelongToTheBoundIncreaseBeforeTheFlatDeduction ||
  (match a.previouslyClaimedModernisationCents,b.previouslyClaimedModernisationCents with
   | .found left,.found right => left != right
   | .disputed,_ | _,.disputed => true
   | _,_ => false)

def EarlierCosts.consolidated (group : List EarlierCosts) (b : FiveYearBudget) (s : Scope) : Guard × Option Nat :=
  if group.any (fun a => group.any (fun other => a.contradicts other)) then
    (fact budgetSource "Die Angaben zur selben früheren Erhöhung widersprechen sich" .disputed,none)
  else
    let checked := group.map (·.counted b s)
    if (checked.any (fun entry : Guard × Option Nat => entry.2 == some 0)) &&
        (checked.any (fun entry => (entry.2.getD 0) > 0)) then
      (fact budgetSource "Der Kostenansatz derselben früheren Erhöhung ist zugleich ausgeschlossen und positiv belegt" .disputed,none)
    else
      match checked.find? (fun entry => entry.2.isSome) with
      | some available => available
      | none => (.any (checked.map (·.1)),none)

structure BudgetAssessment where
  scope : Guard
  entries : List (Guard × Option Nat)
  completeness : Guard

def BudgetAssessment.knownMinimum (a : BudgetAssessment) : Nat :=
  (a.entries.map (fun entry => entry.2.getD 0)).sum

def BudgetAssessment.exact (a : BudgetAssessment) : Guard × Option Nat :=
  let guard := Guard.all [a.scope,a.completeness,.all (a.entries.map (·.1))]
  let amounts : Option (List Nat) := a.entries.mapM (·.2)
  (guard,if guard.established then amounts.map (·.sum) else none)

def FiveYearBudget.assess (b : FiveYearBudget) (i : Increase) (s : Scope) : BudgetAssessment :=
  if b.lease != i.project.lease || b.lease != s.lease.key || b.currentDemand != i.id then
    ⟨gap budgetSource "Fünfjahresakte betrifft genau diese Miete und die weitere Erhöhung",[],.top⟩
  else
    let scope := Guard.all [
      s.rentRules budgetSource,
      if before b.startExclusive b.reference.day && b.reference.noLaterThan s.atTime then .top
      else fact budgetSource "Bestätigter Fünfjahreszeitraum und rechtlicher Prüfzeitpunkt sind zeitlich unvereinbar" .disputed,
      fact budgetSource "Der gesetzlich maßgebliche Fünfjahresbezug der weiteren Erhöhung ist kalendarisch rechtlich bestimmt"
        b.legallyDeterminedLookbackForThisDemand]
    let relevant := b.prior.filter (·.lease == b.lease)
    let assessed := (relevant.map (·.claim)).eraseDups.map (fun id =>
      EarlierCosts.consolidated (relevant.filter (·.claim == id)) b s)
    ⟨scope,assessed,fact budgetSource "Die einschlägige Akte früherer tatsächlicher Erhöhungen wurde vollständig geprüft"
      (if b.allPotentiallyRelevantIncreasesRecorded == .no then .unknown else b.allPotentiallyRelevantIncreasesRecorded)⟩

def FiveYearBudget.used (b : FiveYearBudget) (i : Increase) (s : Scope) : Guard × Option Nat :=
  (b.assess i s).exact

inductive HeatingCalculation where
  | flatThirty (correspondingFlatRateLegallySelected : Evidence)
  | retain559eDeduction (specificMaintenanceCalculationPreservedInThisCorrespondence : Evidence)
  | openInterpretation
  deriving Repr

inductive Route where
  | ordinary
  | correspondingHeating (original : SubsidisedHeatingRent.Review) (calculation : HeatingCalculation)
  deriving Repr

structure Review where
  base : ModernisationRentIncrease.Review
  route : Route
  budget : FiveYearBudget
  claimedGrossCents : Datum Nat := .unknown
  claimedCostsAreEligibleCostsForThisDwellingBeforeFlatDeduction : Evidence := .unknown
  simplifiedProcedureChosenForThisDemand : Evidence := .unknown
  fundingBelongsToTheseClaimedCosts : Evidence := .unknown
  deriving Repr

def Review.specialFundingSufficient (e : SubsidisedHeatingRent.Review) (s : Scope) : Guard :=
  let chosen := e.funding.components.filter (fun entry =>
    (e.funding.components.filter (·.id == entry.id)).length == 1)
  let singleConfirmed := chosen.any (fun entry =>
    (entry.adjustment e.works e.costs.raw).any (fun (covered,annual) => decide (0 < covered || 0 < annual)))
  .any [e.usesSpecialRoute s,.all [e.grants.drawn e.works,e.grants.consistent e.works e.funding e.costs.raw,
    .check "Der nachgewiesene Förderposten steht in der Akte des konkreten Vorhabens" (e.funding.project == e.works.project),
    .check "Ein eigenständig geprüfter Förderposten bestätigt die tatsächliche Inanspruchnahme" singleConfirmed]]

def Review.heatingBound (a : Review) (e : SubsidisedHeatingRent.Review) (s : Scope) : Guard :=
  if e.works.measure.ref != a.base.works.measure.ref || e.increase.project != a.base.increase.project ||
      e.increase.id != a.base.increase.id || e.increase.rentComponent != a.base.increase.rentComponent ||
      e.increase.effectiveDay != a.base.increase.effectiveDay ||
      e.increase.monthlyCents.value? != a.base.increase.monthlyCents.value? then
    gap specialSource "Förderfall und vereinfachte Erhöhung betreffen dasselbe Heizungsprojekt, dieselbe Wohnung und Forderung"
  else .all [a.base.works.completed s,Review.specialFundingSufficient e s,e.corresponds s .simplified559c,
    .check "Die Bestätigung des Abschlusses betrifft dieselbe Ausführung"
      ((e.works.completion.when?.bind Moment.tick?) == (a.base.works.completion.when?.bind Moment.tick?)),
    match e.costs.raw.share?,a.base.costs.share? with
    | some special,some ordinary =>
      if special.spentShareCents == ordinary.spentShareCents then .top
      else fact specialSource "Beide Akten nennen verschiedene Gesamtaufwendungen für denselben Wohnungsanteil desselben Heizungsprojekts" .disputed
    | _,_ => gap specialSource "Gesamtaufwendungen für dieselbe Wohnung sind in beiden verknüpften Akten belegt"]

def Review.routeFits (r : Review) (s : Scope) : Guard :=
  match r.route with
  | .ordinary => r.base.works.permits s
  | .correspondingHeating special _ => r.heatingBound special s

def Review.qualifiedWorks (r : Review) : Works :=
  match r.route with
  | .ordinary => r.base.works
  | .correspondingHeating special _ => special.works

def Review.gross (r : Review) (s : Scope) : Guard := .all [
  r.base.increase.bound r.base.works,r.routeFits s,r.base.costs.assigned r.base.works,
  fact ceilingSource "Der Vermieter hat dieses vereinfachte Verfahren für die bezeichnete Erhöhung gewählt"
    r.simplifiedProcedureChosenForThisDemand,
  fact ceilingSource "Die geltend gemachten Kosten sind der Wohnung als vor der Pauschale rechtlich maßgebliche Modernisierungskosten zugeordnet"
    r.claimedCostsAreEligibleCostsForThisDwellingBeforeFlatDeduction,
  match r.base.costs.share? with
  | some apartment =>
    r.claimedGrossCents.checked "Der für diese Wohnung geltend gemachte Kostenbetrag vor der Pauschale" [ceilingSource] fun claimed =>
      .all [.check "Die beanspruchten Kosten überschreiten die tatsächlich zugeordneten Aufwendungen nicht"
        (claimed ≤ apartment.spentShareCents),
        .check "Der ungekürzte Wohnungsbetrag überschreitet die gesetzliche Grenze von 10.000 Euro nicht" (claimed ≤ 1000000)]
  | none => gap ceilingSource "Kostenanteil der bezeichneten Wohnung vor Erhaltungspauschale"]

def Review.costRoom (r : Review) (s : Scope) : Guard × Option Nat :=
  let stock := r.budget.assess r.base.increase s
  let (prior,spent) := stock.exact
  let room := spent.map (1000000 - ·)
  (.all [r.gross s,prior,
    r.claimedGrossCents.checked "Für die weitere Maßnahme beanspruchte Vorkosten" [budgetSource] fun claimed =>
      .all [Guard.deny (.all [stock.scope,
          .check s!"Schon die sicher erfassten {stock.knownMinimum} Cent und die beanspruchten Kosten übersteigen zusammen 10.000 Euro"
            (1000000 < stock.knownMinimum + claimed)]),
        match spent,room with
        | some previous,some available => .check s!"Die ungekürzten Kosten halten den verbleibenden Rahmen von {available} Cent ein"
            (previous + claimed ≤ 1000000)
        | _,_ => gap budgetSource "Verbleibender Kostenrahmen im konkreten Fünfjahreszeitraum"]],room)

def Review.entireSpecialShare (r : Review) (special : SubsidisedHeatingRent.Review) : Guard :=
  let quantified := (special.costs.raw.share?).map (·.spentShareCents)
  if quantified.isSome && quantified == r.claimedGrossCents.value? then .top
  else gap specialSource "Die gewählte Berechnung erfasst den vollständigen zugeordneten Wohnungsaufwand. Eine abweichende Teilposition ist gesondert zu bestimmen."

def Review.specialCostsBeforeFlat (r : Review) (special : SubsidisedHeatingRent.Review) (s : Scope) : Guard × Option Rat :=
  let c := special.costs
  match c.raw.share?,c.gasShare.relatedToSection43Cents.value? with
  | some share,some gas =>
    let (pump,adjusted) := c.pumpShare.adjustedGross special.works s share.spentShareCents gas
    let checked := Guard.all [r.entireSpecialShare special,
      c.raw.assigned special.works,c.gasShare.separated special.works share.spentShareCents,pump]
    (checked,if checked.established then adjusted else none)
  | _,_ => (gap specialSource "Relevanter Wohnungsaufwand und eigener §-43-Anteil sind vor der Pauschale abgegrenzt",none)

def Review.baseAfterMaintenance (r : Review) (s : Scope) : Guard × Option Rat :=
  let range := (r.costRoom s).1
  let reduced := r.claimedGrossCents.value?.map (fun amount => cents amount * mkRat 70 100)
  match r.route with
  | .ordinary => (range,if range.established then reduced else none)
  | .correspondingHeating special profile =>
    match profile with
    | .flatThirty evidence =>
      let (verified,base) := r.specialCostsBeforeFlat special s
      let proof := Guard.all [range,verified,
        .assumed "In diesem entsprechend angewandten Modell gilt für die geprüfte Kostenposition die Pauschale des § 559c statt des besonderen Erhaltungsabzugs."
          true [specialSource,deductionSource],
        fact specialSource "Die Anwendung der vereinfachten Pauschale ist für diese konkrete Heizungsakte rechtlich zugrunde gelegt" evidence]
      (proof,if proof.established then base.map (· * mkRat 70 100) else none)
    | .retain559eDeduction evidence =>
      let (verified,base) := special.costs.eligibleAmount special.works s
      let proof := Guard.all [range,verified,r.entireSpecialShare special,
        .assumed "In diesem entsprechend angewandten Modell bleibt die gesonderte Erhaltungskostenberechnung des § 559e Abs. 2 bestehen."
          true [specialSource,SubsidisedHeatingRent.maintenanceSource],
        fact specialSource "Die spezielle Erhaltungskostenberechnung bleibt in dieser konkreten Rechtsanwendung gewahrt" evidence]
      (proof,if proof.established then base else none)
    | .openInterpretation => (.all [range,gap specialSource "Zusammenspiel der 30-Prozent-Pauschale und des besonderen Erhaltungsabzugs ist rechtlich eingeordnet"],none)

def FundingLedger.withoutInterest (f : FundingLedger) : Option FundingLedger :=
  let (interest,retained) := f.components.partition (fun entry =>
    match entry.kind with | .subsidisedInterest _ => true | _ => false)
  let retainedIds := retained.map (·.id)
  if interest.any (fun excluded => retainedIds.contains excluded.id) then none
  else some {f with components := retained}

def Review.annualQuote (r : Review) (s : Scope) : Option Rat := do
  let eligible ← (r.baseAfterMaintenance s).2
  if r.fundingBelongsToTheseClaimedCosts != .yes then none else
  let (funding,costs,rate) := match r.route with
    | .ordinary => (r.base.funding,r.base.costs,mkRat 8 100)
    | .correspondingHeating special _ => (special.funding,special.costs.raw,mkRat 10 100)
  let ledger ← FundingLedger.withoutInterest funding
  let (covered,running) ← ledger.adjustments r.qualifiedWorks costs
  some (nonnegative ((eligible - covered) * rate - running))

def Review.hardshipApplies (r : Review) (s : Scope) : Guard := .all [(r.costRoom s).1,r.qualifiedWorks.heating s]
def Review.hardshipDisplaced (r : Review) (s : Scope) : Guard := .all [(r.costRoom s).1,.deny (r.qualifiedWorks.heating s)]
def Review.hardshipCleared (r : Review) (s : Scope) : Guard :=
  .any [r.hardshipDisplaced s,
    .all [r.hardshipApplies s,r.base.hardship.permits r.base.increase r.qualifiedWorks s]]

structure SimplifiedDeclaration where
  original : Declaration
  saysCalculatedUsingSimplifiedProcedure : Evidence := .unknown
  explainsCostsAndMethodUnderCorrectSimplifiedRoute : Evidence := .unknown
  deriving Repr

def SimplifiedDeclaration.formallyComplies (d : SimplifiedDeclaration) (r : Review) (s : Scope) : Guard := .all [
  d.original.complies r.base s,
  fact declarationSource "Die konkret erklärte Berechnung erläutert die für dieses vereinfachte Verfahren maßgeblichen Kosten und Rechenschritte"
    d.explainsCostsAndMethodUnderCorrectSimplifiedRoute,
  fact explicitSource "Der Vermieter gibt in genau dieser Erhöhungserklärung an, dass er das vereinfachte Verfahren verwendet"
    d.saysCalculatedUsingSimplifiedProcedure]

def Review.noticeComplies (r : Review) (a : PreviousAnnouncement) (s : Scope) : Guard :=
  let dossier := r.base.hardship.dossier
  .all [noticeDossierBound dossier r.base.works s declarationSource,
    .any [dossier.review.minorException s.lease,
      .all [dossier.review.simplifiedNotice s.lease,a.complied r.base s,
        match dossier.announcement with
        | .recorded original =>
          .all [original.original.simplifiedNotice s.lease,original.notice.content.simplifiedUse]
        | _ => .top]]]

def Review.extendsDeclarationPeriod (r : Review) (a : PreviousAnnouncement) (s : Scope) : Guard := .all [
  noticeDossierBound r.base.hardship.dossier r.base.works s declarationSource,
  .any [.deny (r.noticeComplies a s),
    announcedVariance r.base.increase r.base.hardship.dossier r.base.works s
      ModernisationRentDeclaration.excessSource]]

def SimplifiedDeclaration.commencement (d : SimplifiedDeclaration) (notice : PreviousAnnouncement)
    (r : Review) (s : Scope) : Option Date := do
  if !(d.formallyComplies r s).established then none else
    let receipt ← (d.original.receipt r.base s).2
    let extended := r.extendsDeclarationPeriod notice s
    if extended.established then some (firstChargedDay receipt.day true)
    else if extended.established false then some (firstChargedDay receipt.day false)
    else none

structure PreviousSimplifiedDemand where
  lease : LeaseRef
  id : String
  access : Observation
  previouslyAssertedInSimplifiedProcedureAtThisReceipt : Evidence := .unknown
  deriving Repr

structure NewDemand where
  project : ProjectRef
  id : String
  route : EarlierRoute
  asserted : Observation
  deriving Repr

def NewDemand.withinSubject (q : NewDemand) (s : Scope) : Guard := .all [
  s.rentRules lockSource,
  .check "Die neue Erhöhungsakte und die konkret geprüfte Wohnung sind bezeichnet"
    (q.project.lease == s.lease.key && !q.project.works.isEmpty && !q.id.isEmpty),
  s.during q.asserted lockSource,q.asserted.seen s.atTime "Der konkret geprüfte neue Erhöhungsanspruch wird geltend gemacht" [lockSource],
  match q.route with
  | .ordinary559 | .subsidised559e => .top
  | .unknown => gap lockSource "Die neue Erhöhung wird nach § 559 oder § 559e geltend gemacht"
  | .disputed => fact lockSource "Der Rechtsgrund der neu verlangten Erhöhung ist streitig" .disputed
  | _ => .check "Die Sperre des Absatzes 4 betrifft die neuen Erhöhungen nach § 559 oder § 559e" false]

def firstDayAfter (d : Date) (months : Nat) : Option Date :=
  ((Deadlines.periodEnd d .event (.months months)).toOption).map (·.lastDay.addDays 1)

def PreviousSimplifiedDemand.activeBar (e : PreviousSimplifiedDemand) (q : NewDemand) (s : Scope) : Guard :=
  if e.lease != q.project.lease || q.project.lease != s.lease.key || e.id.isEmpty || q.id.isEmpty || e.id == q.id then
    gap lockSource "Frühere vereinfachte Erklärung und neu beanspruchte Erhöhung gehören zu genau dieser Miete"
  else .all [
    q.withinSubject s,s.during e.access lockSource,
    e.access.seen s.atTime "Die konkret früher geltend gemachte vereinfachte Erklärung ist dem Mieter zugegangen" [lockSource],
    fact lockSource "Die frühere Erhöhung wurde bei diesem belegten Zugang rechtlich im vereinfachten Verfahren geltend gemacht"
      e.previouslyAssertedInSimplifiedProcedureAtThisReceipt,
    match e.access.when?,q.asserted.when? with
    | some received,some current =>
      match firstDayAfter received.day 60 with
      | some available => .all [
          beforeMoment received current lockSource "Die neue Geltendmachung erfolgt nach Zugang der früheren vereinfachten Erklärung",
          .check "Die neue Forderung liegt tageweise noch in der Fünfjahressperrzeit" (before current.day available)]
      | none => gap lockSource "Die fünfjährige Mindestwartezeit ist kalendarisch bestimmbar"
    | _,_ => gap lockSource "Früherer Zugang und Geltendmachung der neuen Erhöhung sind zeitlich bestimmt"]

structure MandatoryException where
  previousDemand : String
  project : ProjectRef
  requiredByLawWithinThisSpecificFiveYearWindow : Evidence := .unknown
  landlordKnewTheRequirementWhenMakingEarlierDemand : Evidence := .unknown
  landlordOughtToHaveKnownAtEarlierDemand : Evidence := .unknown
  deriving Repr

def MandatoryException.fits (m : MandatoryException) (p : PreviousSimplifiedDemand) (q : NewDemand) : Guard :=
  if m.previousDemand != p.id || m.project != q.project then
    gap mandatedSource "Gesetzliche Pflicht und Unkenntnis gehören zur neuen Maßnahme und zu genau dieser früheren Erklärung"
  else .all [
    fact mandatedSource "Die konkrete Modernisierung ist aufgrund gesetzlicher Verpflichtung in diesem Zeitraum durchzuführen"
      m.requiredByLawWithinThisSpecificFiveYearWindow,
    .deny (fact mandatedSource "Bei Geltendmachung der früheren vereinfachten Erhöhung kannte der Vermieter die konkrete Verpflichtung"
      m.landlordKnewTheRequirementWhenMakingEarlierDemand),
    .deny (fact mandatedSource "Der Vermieter musste diese Verpflichtung bereits bei der früheren Geltendmachung kennen"
      m.landlordOughtToHaveKnownAtEarlierDemand)]

structure OwnersException where
  previousDemand : String
  project : ProjectRef
  resolution : String
  adopted : Observation
  workIsBasedOnThisOwnersResolution : Evidence := .unknown
  deriving Repr

def OwnersException.fits (a : OwnersException) (p : PreviousSimplifiedDemand) (q : NewDemand) (s : Scope) : Guard :=
  if a.previousDemand != p.id || a.project != q.project || a.resolution.isEmpty then
    gap ownersSource "Beschluss der Wohnungseigentümer, konkretes Modernisierungsvorhaben und frühere Erklärung sind verbunden"
  else .all [
    a.adopted.seen s.atTime "Der konkret zugeordnete Beschluss der Wohnungseigentümer wurde tatsächlich gefasst" [ownersSource],
    fact ownersSource "Die Modernisierungsmaßnahme wird aufgrund genau dieses Beschlusses durchgeführt"
      a.workIsBasedOnThisOwnersResolution,
    match p.access.when?,a.adopted.when?,q.asserted.when? with
    | some receipt,some decision,some current =>
      match firstDayAfter receipt.day 24 with
      | some earliest => .all [
          .check "Der Beschluss wurde frühestens nach zwei Jahren seit Zugang gefasst" (noLater earliest decision.day),
          beforeMoment decision current ownersSource "Der Beschluss wurde vor der neuen Geltendmachung gefasst"]
      | none => gap ownersSource "Der erste Kalendertag nach zwei Jahren seit diesem Zugang steht fest"
    | _,_,_ => gap ownersSource "Zugang der früheren Erklärung, Zeitpunkt des Beschlusses und neue Geltendmachung sind belegt"]

structure BarRecord where
  previous : PreviousSimplifiedDemand
  mandated : Option MandatoryException := none
  owners : Option OwnersException := none
  noOtherApplicableExceptionEstablished : Evidence := .unknown
  deriving Repr

def BarRecord.exception (e : BarRecord) (q : NewDemand) (s : Scope) : Guard :=
  let rest := match e.noOtherApplicableExceptionEstablished with
    | .yes => .check "Beide gesetzlichen Ausnahmetatbestände sind für diese Erhöhung abschließend geprüft" false
    | .disputed => fact lockSource "Die Prüfung der möglichen Sperrausnahmen ist streitig" .disputed
    | _ => gap lockSource "Eine weitere rechtlich taugliche Ausnahme ist offen"
  .any (e.mandated.toList.map (·.fits e.previous q) ++
    e.owners.toList.map (·.fits e.previous q s) ++ [rest])

def BarRecord.blocks (e : BarRecord) (q : NewDemand) (s : Scope) : Guard :=
  .all [e.previous.activeBar q s,.deny (e.exception q s)]

structure BarFile where
  lease : LeaseRef
  entries : List BarRecord
  completeForAllPotentiallyBlockingSimplifiedDemands : Evidence := .unknown
  deriving Repr

def BarFile.forLease (f : BarFile) : List BarRecord :=
  f.entries.filter (fun e => e.previous.lease == f.lease)

def BarRecord.contradicts (a b : BarRecord) : Bool :=
  inconsistentTimes a.previous.access b.previous.access ||
  opposed a.previous.previouslyAssertedInSimplifiedProcedureAtThisReceipt
    b.previous.previouslyAssertedInSimplifiedProcedureAtThisReceipt

private def sameDemandDisputed (records : List BarRecord) : Bool :=
  records.any (fun a => records.any (·.contradicts a))

def BarRecord.consolidated (records : List BarRecord) (q : NewDemand) (s : Scope) : Guard :=
  let checked := records.map (·.blocks q s)
  if sameDemandDisputed records ||
      (checked.any (·.established) && checked.any (·.established false)) ||
      checked.any (fun g => g.gaps.any (·.evidence == .disputed)) then
    fact lockSource "Zugang, frühere vereinfachte Geltendmachung oder rechtliche Sperrwirkung derselben Erklärung sind streitig" .disputed
  else .any checked

def BarFile.blocks (f : BarFile) (q : NewDemand) (s : Scope) : Guard :=
  if f.lease != q.project.lease || f.lease != s.lease.key then
    gap lockSource "Die Sperrakte ist demselben Mietverhältnis und der konkret bezeichneten Wohnung zugeordnet"
  else
    let available := f.forLease
    let prior := (available.map (·.previous.id)).eraseDups.map (fun id =>
      BarRecord.consolidated (available.filter (·.previous.id == id)) q s)
    .all [q.withinSubject s,.any (prior ++ [
      match f.completeForAllPotentiallyBlockingSimplifiedDemands with
      | .yes => .check "Weitere frühere vereinfachte Erhöhungserklärungen sind im maßgeblichen Zeitraum ausgeschlossen" false
      | .disputed => fact lockSource "Die Vollständigkeit der einschlägigen früheren Erklärungen ist streitig" .disputed
      | _ => gap lockSource "Ob eine weitere frühere vereinfachte Erhöhungserklärung im Sperrzeitraum zugegangen ist, bleibt offen"])]

def Review.rules (r : Review) (s : Scope) (declaration : Option SimplifiedDeclaration := none)
    (announcement : Option PreviousAnnouncement := none) : List (Branch String) :=
  let name := r.base.increase.id
  let when := s.atTime.tick?
  let (allowed,room) := r.costRoom s
  let (deduction,_) := r.baseAfterMaintenance s
  let (refs,target) : List String × Guard := match r.route with
    | .ordinary => ([],.top)
    | .correspondingHeating special _ => ([specialSource],r.heatingBound special s)
  [mark "simplified-modernisation-costs-within-the-legal-effective-budget" name
    (match room with
     | some amount => s!"Die geltend gemachten Vorkosten halten den verbliebenen Rahmen von {amount} Cent ein."
     | none => "Die geltend gemachten Vorkosten halten den gesetzlichen Fünfjahresrahmen ein.")
    ([ceilingSource,budgetSource] ++ refs) allowed when,
   mark "maintenance-deduction-in-the-selected-simplified-route" name
    "Die Erhaltungskosten werden im konkret geprüften vereinfachten Berechnungsweg berücksichtigt."
    ([deductionSource] ++ refs) deduction when,
   mark "simplified-procedure-excludes-interest-deduction" name
    "Die Zinsermäßigung nach § 559a Abs. 2 Satz 1 bis 3 wird hier aus der Berechnung herausgenommen."
    ([interestExcludedSource] ++ refs) allowed when,
   mark "simplified-procedure-ordinary-economic-hardship-displaced" name
    "Das gewöhnliche Verfahren der wirtschaftlichen Härteabwägung gilt in diesem Fall des vereinfachten Verfahrens nicht."
    ([hardshipExcludedSource] ++ refs) (r.hardshipDisplaced s) when,
   mark "simplified-heating-retains-economic-hardship" name
    "Bei dieser qualifizierten Heizungsmodernisierung bleibt die wirtschaftliche Härteabwägung erforderlich."
    ([heatingExceptionSource] ++ refs) (r.hardshipApplies s) when,
   mark "simplified-heating-economic-hardship-review-cleared" name
    "Die dokumentierte wirtschaftliche Härteabwägung lässt diese beanspruchte Erhöhung insoweit zu."
    ([heatingExceptionSource] ++ refs)
    (.all [r.hardshipApplies s,r.base.hardship.permits r.base.increase r.qualifiedWorks s]) when,
   mark "simplified-annual-cost-based-quote-before-other-limits" name
    (match r.annualQuote s with
     | some n => s!"Der aus den geprüften Kosten berechnete Jahresbetrag vor weiteren Schranken beträgt {n} Cent."
     | none => "Ein vollständig ermittelter Kostenbetrag nach Pauschale und berücksichtigungsfähigen Fördermitteln ist offen.")
    ([ceilingSource,deductionSource,budgetSource,interestExcludedSource,
      ModernisationRentIncrease.coveredCostSource,ModernisationRentIncrease.runningSupportSource] ++ refs)
    (.all [deduction,
      fact ceilingSource "Die Drittmittel gehören zu den für die Erhöhung geltend gemachten Kosten" r.fundingBelongsToTheseClaimedCosts,
      if (r.annualQuote s).isSome then .top else gap ceilingSource "Vollständige und wirksam zugeordnete Drittmittelakte"])
    when] ++
  (if refs.isEmpty then [] else [mark "special-heating-corresponding-simplified-route" name
    "Der Förderfall verweist für den geprüften Anspruch auf die entsprechenden Regeln des vereinfachten Verfahrens."
    refs target when]) ++
  declaration.toList.flatMap (fun (d : SimplifiedDeclaration) =>
    [mark "corresponding-declaration-with-distinct-simplified-procedure-disclosure" name
      "Die geprüfte Erklärung erfüllt die konkreten Form- und Erläuterungsmerkmale für das vereinfachte Verfahren."
      ([declarationSource,explicitSource] ++ refs) (d.formallyComplies r s) (d.original.claimedReceipt.when?.bind Moment.tick?)] ++
    announcement.toList.flatMap (fun a =>
      let commencement := d.commencement a r s
      [mark "corresponding-simplified-modernisation-announcement" name
        "Die konkret zugeordnete Ankündigungsakte erfüllt die Anforderungen für die vereinfachte Erhöhung."
        ([declarationSource,ModernisationNotice.simplifiedNoticeSource] ++ refs) (r.noticeComplies a s) none,
       mark "corresponding-formal-commencement-of-the-simplified-increase" name
        (match commencement with
         | some day => s!"Die geprüfte Erklärungsfrist führt zum möglichen Beginn am {dateText day}."
         | none => "Beginn aus Zugang, Ankündigungsakte und gesetzlicher Erklärungsfrist ist offen.")
        ([declarationSource] ++ refs)
        (if commencement.isSome then .top else gap declarationSource "Gesetzlicher Beginn aus der konkret geprüften Erklärungsfrist")
        (commencement.bind (fun date => (Moment.mk date 0).tick?))]))

def Review.protectedClause (r : Review) (p : ProtectedRentClause) (s : Scope) : Branch String :=
  let ordinary := ModernisationRentDeclaration.protectedClause p s
  mark "adverse-departure-from-the-simplified-declaration-rules" ordinary.subject
    "Die zum Nachteil des Mieters abweichende Abrede über Erklärung oder Frist ist unwirksam."
    [declarationSource,ModernisationRentDeclaration.protectionSource]
    (.all [r.base.increase.bound r.base.works,
      .check "Abrede und Erhöhungsakte betreffen dieselbe Wohnung und Mietposition"
        (p.agreement.lease == r.base.increase.project.lease && p.agreement.component == r.base.increase.rentComponent),
      fact explicitSource "Das vereinfachte Verfahren wurde für diese Erhöhung gewählt" r.simplifiedProcedureChosenForThisDemand,
      ordinary.guard]) s.atTime.tick?

def BarFile.rules (f : BarFile) (q : NewDemand) (s : Scope) : List (Branch String) :=
  let t := q.asserted.when?.bind Moment.tick?
  let subject := q.project.lease.subject ++ " · " ++ q.project.works ++ " · " ++ q.id
  [mark "five-year-bar-against-ordinary-or-subsidised-rent-increases" subject
    "Die nach Zugang ausgelöste Fünfjahressperre greift für diese neue Erhöhung nach § 559 oder § 559e."
    [lockSource] (f.blocks q s) t] ++
  f.forLease.flatMap (fun e =>
    let historical := if sameDemandDisputed (f.forLease.filter (·.previous.id == e.previous.id)) then
        fact lockSource "Der konkrete Zugang der früheren vereinfachten Erklärung ist widersprüchlich" .disputed
      else e.previous.activeBar q s
    let applicable := subject ++ " · frühere Erklärung " ++ e.previous.id
    e.mandated.toList.map (fun m =>
      mark "five-year-bar-exception-for-unforeseeable-mandatory-work" applicable
        "Die gesetzliche Verpflichtung war beim alten Erhöhungsverlangen weder bekannt noch erkennbar."
        [mandatedSource,lockSource] (.all [historical,m.fits e.previous q]) t) ++
    e.owners.toList.map (fun m =>
      mark "five-year-bar-exception-for-later-owners-resolution" applicable
        "Der maßgebliche Beschluss der Wohnungseigentümer wurde frühestens nach zwei Jahren gefasst."
        [ownersSource,lockSource] (.all [historical,m.fits e.previous q s]) t))

end GermanLegalLean.BGB.SimplifiedModernisationRent
