import GermanLegalLean.Statutes.BGB.RelativeSupport

namespace GermanLegalLean.BGB.RelativeNeedsAndHardship

open FamilySupport RelativeSupport
open KinshipAndParentage (Event)

abbrev standardSource := "bgb.1610.1.1.appropriate-maintenance-according-to-recipients-station-in-life"
abbrev livingSource := "bgb.1610.2.1.includes-the-whole-living-need"
abbrev trainingSource := "bgb.1610.2.1.includes-appropriate-preparation-for-a-profession"
abbrev upbringingSource := "bgb.1610.2.1.includes-upbringing-costs-if-the-person-requires-upbringing"
abbrev socialSource := "bgb.1610a.1.injury-related-expenses-presumed-at-least-social-benefit-amount"
abbrev faultSource := "bgb.1611.1.1.need-resulting-from-the-creditors-own-moral-fault"
abbrev neglectSource := "bgb.1611.1.1.creditors-gross-neglect-of-support-duty-to-current-debtor"
abbrev wrongSource := "bgb.1611.1.1.intentional-serious-wrongdoing-against-debtor-or-close-relative"
abbrev equitySource := "bgb.1611.1.1.only-an-equitable-contribution"
abbrev grossSource := "bgb.1611.1.2.full-extinction-if-claiming-support-would-be-grossly-inequitable"
abbrev minorSource := "bgb.1611.2.1.no-hardship-reduction-for-a-parent-against-a-minor-child"
abbrev noShiftSource := "bgb.1611.3.1.no-recourse-to-other-debtors-for-the-restricted-part"

inductive NeedKind where
  | generalLiving | professionalPreparation | upbringing
  deriving BEq, Repr

def NeedKind.source : NeedKind → String
  | .generalLiving => livingSource
  | .professionalPreparation => trainingSource
  | .upbringing => upbringingSource

structure LivingStandard where
  context : AtClaim
  basisDescription : String
  legallyAppraisedStationOfThisRecipient : Evidence := .unknown
  deriving Repr

def LivingStandard.bound (s : LivingStandard) (k : Kinship) (r : Review) : Guard :=
  if !s.context.matches r || s.basisDescription.isEmpty then
    gap standardSource "Die angemessene Lebensstellung ist für genau diese unterhaltsberechtigte Person und Zeit ermittelt"
  else .all [k.lineal r,
    fact standardSource "Die tatsächlichen Lebensumstände wurden für diese Person und diesen Unterhaltsbedarf rechtlich gewürdigt"
      s.legallyAppraisedStationOfThisRecipient]

structure Cost where
  context : AtClaim
  position : String
  kind : NeedKind
  necessaryForThisStandardOrOtherSpecifiedNeed : Evidence := .unknown
  trainingAppropriateOrUpbringingNeededAsApplicable : Evidence := .unknown
  amount : Option Measured := none
  deriving Repr

def Cost.includes (c : Cost) (r : Review) : Guard :=
  let source := c.kind.source
  if !c.context.matches r || c.position.isEmpty then gap source "Die Unterhaltsposition ist dem konkreten Bedarf und Zeitpunkt zugeordnet"
  else .all [
    fact source "Gerade diese Kostenposition gehört nach ihrer rechtlichen Würdigung zum konkreten erforderlichen Lebensbedarf"
      c.necessaryForThisStandardOrOtherSpecifiedNeed,
    match c.kind with
    | .generalLiving => .top
    | .professionalPreparation =>
      fact source "Die konkrete Vorbildung für einen Beruf ist angemessen" c.trainingAppropriateOrUpbringingNeededAsApplicable
    | .upbringing =>
      fact source "Die nach diesem Anspruch zu versorgende Person bedarf der Erziehung im konkret beurteilten Umfang"
        c.trainingAppropriateOrUpbringingNeededAsApplicable]

def Cost.account (c : Cost) (r : Review) : Guard × Option Nat :=
  let supported := c.includes r
  if supported.established false then (.top,some 0)
  else if supported.established then
    match c.amount with
    | some money =>
      let qualified := money.checked r c.kind.source "Rechtlich bestimmter Betrag genau dieser Lebensbedarfsposition"
      (qualified,if qualified.established then some money.cents else none)
    | none => (gap c.kind.source "Der Betrag dieser einschlägigen Unterhaltsposition ist noch nicht beziffert",none)
  else (supported,none)

structure NeedBudget where
  standard : LivingStandard
  entries : List Cost
  fullAssessmentOfAllRelevantLivingNeeds : Evidence := .unknown
  deriving Repr

def NeedBudget.groups (b : NeedBudget) (r : Review) : List (String × List Cost) :=
  let eligible := b.entries.filter (fun entry => entry.context.matches r)
  (eligible.map (·.position)).eraseDups.map (fun name => (name,eligible.filter (·.position == name)))

def NeedBudget.computePosition (r : Review) (entries : List Cost) : Guard × Option Nat :=
  let values := (entries.filterMap (fun e => (e.account r).2)).eraseDups
  let legallyIncluded := entries.any (fun e => (e.includes r).established)
  let legallyExcluded := entries.any (fun e => (e.includes r).established false)
  let categories := (entries.filter (fun e => (e.includes r).established)).map (·.kind) |>.eraseDups
  if (legallyIncluded && legallyExcluded) || 1 < values.length || 1 < categories.length ||
    entries.any (fun e => (e.account r).1.gaps.any (·.evidence == .disputed)) then
    (fact livingSource "Für dieselbe Bedarfsposition liegen widersprüchliche Angaben zu Rechtsgrund oder Betrag vor" .disputed,none)
  else
    match values with
    | [value] => (.top,some value)
    | _ => (.any (entries.map (fun e => (e.account r).1)),none)

def NeedBudget.floorCents (b : NeedBudget) (k : Kinship) (r : Review) : Option Nat :=
  if !(b.standard.bound k r).established then none
  else some ((b.groups r).foldl (fun total entry =>
    total + ((NeedBudget.computePosition r entry.2).2.getD 0)) 0)

def NeedBudget.exactCents (b : NeedBudget) (k : Kinship) (r : Review) : Option Nat :=
  if b.fullAssessmentOfAllRelevantLivingNeeds != .yes then none
  else if (b.groups r).all (fun e => (NeedBudget.computePosition r e.2).2.isSome) then b.floorCents k r
  else none

def NeedBudget.assessedGross (b : NeedBudget) (k : Kinship) (r : Review) : Option Measured :=
  (b.exactCents k r).map (fun cents => ⟨r.context,cents,.yes⟩)

def NeedBudget.rules (b : NeedBudget) (k : Kinship) (r : Review) : List (Branch String) :=
  let time := some r.claimedAt
  let base := b.standard.bound k r
  let target := r.key.portion
  [emit "appropriate-legal-need-from-recipients-station-in-life" target
    "Der angemessene Unterhalt bemisst sich nach der rechtlich zugeordneten Lebensstellung der bedürftigen Person."
    [standardSource] base time] ++
  (b.groups r).flatMap (fun (name,records) =>
    let (measured,value) := NeedBudget.computePosition r records
    let sources := (records.map (·.kind.source)).eraseDups
    let dispute := measured.gaps.any (·.evidence == .disputed)
    [emit "consideration-of-a-specific-statutory-living-cost" name
      "Die konkret zugeordnete Kostenposition gehört im geprüften Umfang zum gesetzlichen Lebensbedarf."
      sources (.all [base,if dispute then measured else .any (records.map (·.includes r))]) time,
    emit "relative-maintenance-living-cost-is-legally-measured" name
      (match value with
       | some n => s!"Die zugeordnete Position trägt {n} Cent zum Unterhaltsbedarf bei."
       | none => "Die unterhaltsrechtlich zu berücksichtigende Position ist einzeln beziffert.")
      sources (.all [base,measured]) time]) ++
  [emit "legally-assessed-total-living-needs" target
    (match b.exactCents k r with
     | some n => s!"Der rechtlich vollständig geprüfte Bedarf umfasst {n} Cent."
     | none => "Die genaue Summe des gesamten rechtlich geprüften Lebensbedarfs ist bestimmt.")
    [standardSource,livingSource] (.all [base,
      if (b.exactCents k r).isSome then .top else gap livingSource "Alle rechtlich relevanten Bedarfspositionen sind erfasst und bewertet"])
    time]

structure InjuryExpense where
  context : AtClaim
  position : String
  injuryOrHealthDamageLegallyEstablished : Evidence := .unknown
  thisExpenseArisesLegallyFromThatDamage : Evidence := .unknown
  socialPaymentUsedForThisExpense : Evidence := .unknown
  socialPayment : Measured
  actualCosts : Option Measured := none
  contraryCostEstablishedAsFullLegalProof : Evidence := .unknown
  deriving Repr

def InjuryExpense.base (a : InjuryExpense) (r : Review) : Guard :=
  if !a.context.matches r || a.position.isEmpty then gap socialSource "Der Gesundheitsschaden, Aufwand und Sozialleistung sind derselben Unterhaltsposition zuzuordnen"
  else .all [r.bound socialSource,
    fact socialSource "Ein konkret zugeordneter Körper- oder Gesundheitsschaden ist festgestellt" a.injuryOrHealthDamageLegallyEstablished,
    fact socialSource "Diese Aufwendung ist rechtlich durch den festgestellten Schaden verursacht" a.thisExpenseArisesLegallyFromThatDamage,
    fact socialSource "Für diese identifizierte Aufwendung werden tatsächlich Sozialleistungen in Anspruch genommen" a.socialPaymentUsedForThisExpense,
    a.socialPayment.checked r socialSource "Höhe der konkret in Anspruch genommenen Sozialleistung"]

def InjuryExpense.rebutted (a : InjuryExpense) (r : Review) : Guard :=
  let legal := fact socialSource "Der rechtlich maßgebliche Gegenbeweis für geringere Aufwendungen ist geführt"
    a.contraryCostEstablishedAsFullLegalProof
  .all [a.base r,
    match a.actualCosts with
    | some costs =>
      match costs.optional r socialSource "Rechtlich nachgewiesener tatsächlicher Aufwandsbetrag" with
      | some actual =>
        if actual < a.socialPayment.cents then legal
        else if legal.established || a.contraryCostEstablishedAsFullLegalProof == .disputed then
          fact socialSource "Bewiesene Kosten sind nicht geringer als die Sozialleistung, trotz behauptetem Gegenbeweis" .disputed
        else .check "Der konkrete Betrag widerlegt die Mindestvermutung nicht" false
      | none =>
        if legal.established false then legal
        else gap socialSource "Der Gegenbeweis betrifft den rechtlich bezifferten Aufwand derselben Position"
    | none =>
      if legal.established then gap socialSource "Der behauptete Gegenbeweis braucht eine Beurteilung des tatsächlichen Betrags"
      else legal]

def InjuryExpense.presumed (a : InjuryExpense) (r : Review) : Guard := .all [a.base r,
  match a.actualCosts with
  | some costs =>
    match costs.optional r socialSource "Tatsächlicher Aufwand, soweit für dieselbe Position bewiesen" with
    | some actual =>
      if actual < a.socialPayment.cents then .deny (a.rebutted r)
      else if a.contraryCostEstablishedAsFullLegalProof == .yes ||
          a.contraryCostEstablishedAsFullLegalProof == .disputed then a.rebutted r
      else .top
    | none =>
      if a.contraryCostEstablishedAsFullLegalProof == .yes ||
          a.contraryCostEstablishedAsFullLegalProof == .disputed then .deny (a.rebutted r)
      else .top
  | none =>
    if a.contraryCostEstablishedAsFullLegalProof == .yes ||
        a.contraryCostEstablishedAsFullLegalProof == .disputed then .deny (a.rebutted r)
    else .top]

def InjuryExpense.lowerBound (a : InjuryExpense) (r : Review) : Option Nat :=
  if (a.presumed r).established then some a.socialPayment.cents else none

def InjuryExpense.rules (a : InjuryExpense) (r : Review) : List (Branch String) :=
  let time := some r.claimedAt
  [emit "health-damage-costs-presumed-at-least-equal-to-the-social-benefit" a.position
    s!"Für die konkret zugeordnete Aufwendung wird eine Mindesthöhe von {a.socialPayment.cents} Cent vermutet."
    [socialSource] (a.presumed r) time,
   emit "health-damage-cost-presumption-rebutted-for-the-specific-expense" a.position
     "Der für diese Aufwendung rechtlich geführte Beweis geringerer Kosten widerlegt die Mindestvermutung."
     [socialSource] (a.rebutted r) time]

inductive Victim where
  | debtor
  | closeRelative (person : String) (familyRelationLegallyCloseToThisDebtor : Evidence)
  | other
  deriving Repr

inductive HardshipGround where
  | selfCausedNeed (cause : String) (moralFault needAtIssueCausedByThisFault : Evidence)
  | grossNeglect (formerReciprocalDuty : AtClaim) (stillOwedAtThatEarlierTime : Evidence)
      (legallyGrosslyNeglectedThisDuty : Evidence)
  | severeWrong (identifiedAct : String) (act : Event) (target : Victim)
      (committedByThisCreditor intentional legallySevere : Evidence)
  deriving Repr

def HardshipGround.source : HardshipGround → String
  | .selfCausedNeed .. => faultSource
  | .grossNeglect .. => neglectSource
  | .severeWrong .. => wrongSource

def HardshipGround.holds (a : HardshipGround) (r : Review) : Guard :=
  match a with
  | .selfCausedNeed affair fault caused => .all [
      (if affair.isEmpty then gap faultSource "Die konkret beurteilte Ursache der Bedürftigkeit ist bezeichnet" else .top),
      fact faultSource "Der konkret bezeichnete Sachverhalt begründet sittliches Verschulden des Unterhaltsberechtigten" fault,
      fact faultSource "Die jetzt rechtlich zu prüfende Bedürftigkeit wurde durch dieses konkrete Verschulden verursacht" caused]
  | .grossNeglect former owed neglected => .all [
      .check "Die frühere eigene Verpflichtung des jetzigen Gläubigers bestand gegenüber dem jetzigen Schuldner"
        (former.key.creditor == r.key.debtor && former.key.debtor == r.key.creditor &&
          !former.key.caseId.isEmpty && !former.key.portion.isEmpty && former.atTime < r.claimedAt),
      fact neglectSource "Die bezeichnete frühere gesetzliche Unterhaltspflicht bestand im damaligen Zeitraum" owed,
      fact neglectSource "Der Unterhaltsberechtigte hat genau diese eigene Pflicht gröblich vernachlässigt" neglected]
  | .severeWrong name date victim acted intent severe => .all [
      (if name.isEmpty then gap wrongSource "Die konkret schwerwiegende Verfehlung ist bezeichnet" else .top),
      date.byCutoff wrongSource "Die konkrete Verfehlung liegt spätestens im dafür maßgeblichen Unterhaltszeitraum" r.claimedAt,
      fact wrongSource "Die Verfehlung ist dem konkret Unterhaltsberechtigten zurechenbar" acted,
      fact wrongSource "Die konkrete rechtlich beurteilte Verfehlung wurde vorsätzlich begangen" intent,
      fact wrongSource "Die konkrete Verfehlung ist rechtlich schwerwiegend" severe,
      match victim with
      | .debtor => .top
      | .closeRelative person related => .all [
        .check "Die von der Verfehlung betroffene andere Person ist identifiziert"
          (!person.isEmpty && person != r.key.creditor && person != r.key.debtor),
        fact wrongSource "Diese andere Person ist ein naher Angehöriger des Unterhaltspflichtigen" related]
      | .other => .check "Die konkret betroffene Person gehört nicht zum gesetzlich bezeichneten Kreis" false]

inductive HardshipKey where
  | selfCausedNeed (matter : String)
  | grossNeglect (prior : AtClaim)
  | severeWrong (matter : String)
  deriving BEq

def HardshipGround.identity : HardshipGround → HardshipKey
  | .selfCausedNeed ref .. => .selfCausedNeed ref
  | .grossNeglect prior .. => .grossNeglect prior
  | .severeWrong ref .. => .severeWrong ref

def HardshipKey.describe : HardshipKey → String
  | .selfCausedNeed ref | .severeWrong ref => ref
  | .grossNeglect prior => prior.key.caseId ++ " / " ++ prior.key.portion

structure HardshipReview where
  context : AtClaim
  originalRightBeforeLimitationIsPositivelyEstablished : Evidence := .unknown
  originalPayable : Option Measured := none
  ageOfCreditor : Option AgeEvidence := none
  grounds : List HardshipGround := []
  legallyRelevantGroundsFullyReviewed : Evidence := .unknown
  claimingSupportWouldBeGrosslyUnfair : Evidence := .unknown
  actualContributionEquitablyDetermined : Evidence := .unknown
  contribution : Option Measured := none
  sameClaimActuallyRestrictedUnderThisHardshipProvision : Evidence := .unknown
  deriving Repr

def HardshipReview.parentException (h : HardshipReview) (k : Kinship) (r : Review) : Guard := .all [
  k.parentDebtor r minorSource,
  match h.ageOfCreditor with
  | some age => age.minor r minorSource
  | none => gap minorSource "Minderjährigkeit des unterhaltsberechtigten Kindes ist rechtlich belegt"]

def HardshipReview.scope (h : HardshipReview) (k : Kinship) (r : Review) : Guard :=
  if !h.context.matches r then gap equitySource "Die Härteprüfung ist derselben gesetzlichen Unterhaltsposition zugeordnet"
  else .all [k.lineal r,
    let evidence := h.originalRightBeforeLimitationIsPositivelyEstablished
    let original := h.originalPayable.bind (·.optional r equitySource "Ursprünglicher Betrag vor der Härteprüfung")
    match original with
    | some amount =>
      if evidence == .disputed || (evidence == .yes && amount == 0) || (evidence == .no && 0 < amount) then
        fact equitySource "Betragsfeststellung und rechtliche Beurteilung widersprechen sich für den ursprünglichen Anspruch" .disputed
      else .check "Vor der Härteprüfung besteht eine positive gesetzliche Unterhaltspflicht" (0 < amount)
    | none => fact equitySource "Vor Prüfung der besonderen Beschränkung besteht im konkreten Umfang ein gesetzlicher Unterhaltsanspruch" evidence]

def HardshipReview.groundGroups (h : HardshipReview) : List ((String × HardshipKey) × List HardshipGround) :=
  let keys := (h.grounds.map (fun g => (g.source,g.identity))).eraseDups
  keys.map (fun key => (key,h.grounds.filter (fun g => (g.source,g.identity) == key)))

def HardshipReview.reconciled (group : List HardshipGround) (r : Review) : Guard :=
  let outcomes := group.map (·.holds r)
  if outcomes.any (·.established) && outcomes.any (·.established false) then
    fact equitySource "Für denselben Härtegrund enthält die Akte gegenläufige Belege" .disputed
  else .any outcomes

def HardshipReview.base (h : HardshipReview) (k : Kinship) (r : Review) : Guard :=
  let remaining := match h.legallyRelevantGroundsFullyReviewed with
    | .yes => .check "Die drei gesetzlichen Härtegründe sind im konkreten Fall vollständig geprüft" false
    | .disputed => fact equitySource "Die Prüfung weiterer gesetzlicher Härtegründe ist streitig" .disputed
    | _ => gap equitySource "Weitere gesetzliche Härtegründe sind noch nicht vollständig geprüft"
  .all [h.scope k r,.deny (h.parentException k r),.any (h.groundGroups.map (fun g => HardshipReview.reconciled g.2 r) ++ [remaining])]

def HardshipReview.gross (h : HardshipReview) (r : Review) : Guard :=
  if !h.context.matches r then gap grossSource "Die grobe Unbilligkeit gehört zu dieser konkret begehrten Leistung"
  else fact grossSource "Die konkrete Inanspruchnahme wäre nach der rechtlichen Gesamtwürdigung grob unbillig"
    h.claimingSupportWouldBeGrosslyUnfair

def HardshipReview.eliminated (h : HardshipReview) (k : Kinship) (r : Review) : Guard := .all [h.base k r,h.gross r]

def HardshipReview.equity (h : HardshipReview) (k : Kinship) (r : Review) : Guard := .all [
  h.base k r,.deny (h.gross r),
  fact equitySource "Der bestimmte Beitrag entspricht nach der konkreten rechtlichen Würdigung der Billigkeit"
    h.actualContributionEquitablyDetermined,
  let assessed := h.contribution.bind (·.optional r equitySource "Rechtlich bestimmter billiger Beitrag")
  let original := h.originalPayable.bind (·.optional r equitySource "Ohne die Härteregel bestehender Unterhaltsbetrag")
  (match assessed,original with
  | some 0,_ => fact equitySource "Ein Nullbeitrag widerspricht dem bestätigten verbleibenden Pflichtbeitrag ohne grobe Unbilligkeit" .disputed
  | some now,some old =>
    if old < now then fact equitySource "Der behauptete billige Beitrag übersteigt den ursprünglichen Anspruch" .disputed else .top
  | _,_ => .top)]

def HardshipReview.amount (h : HardshipReview) (k : Kinship) (r : Review) : Option Nat :=
  if (h.eliminated k r).established then some 0
  else if (h.equity k r).established then h.contribution.bind (·.optional r equitySource "Rechtlich bestimmter billiger Beitrag")
  else none

def HardshipReview.reduced (h : HardshipReview) (k : Kinship) (r : Review) : Guard :=
  let original := h.originalPayable.bind (·.optional r noShiftSource "Ursprünglicher Betrag des eingeschränkten Anspruchs")
  let measured := Guard.any [h.eliminated k r,.all [h.equity k r,
    match h.amount k r,original with
    | some limited,some full => .check "Der ursprüngliche Anspruch wird nach § 1611 tatsächlich beziffert beschränkt" (limited < full)
    | _,_ => gap noShiftSource "Die tatsächliche Beschränkung wird im konkret bezeichneten Anspruchsteil beziffert"]]
  let status := h.sameClaimActuallyRestrictedUnderThisHardshipProvision
  let separate := fact noShiftSource "Die betreffende Unterhaltsforderung ist im konkreten Teil wegen der gesetzlichen Härteregel rechtlich beschränkt" status
  .all [h.base k r,
    if status == .disputed || measured.gaps.any (·.evidence == .disputed) ||
        (separate.established && measured.established false) ||
        (separate.established false && measured.established) then
      fact noShiftSource "Die anderweit festgestellte Beschränkung widerspricht der konkreten Betrags- oder Erlöschensprüfung" .disputed
    else if status == .unknown then measured else separate]

structure ProposedRecourse where
  context : AtClaim
  otherDebtor : String
  actuallyOnlyProposedOnAccountOfThisRestriction : Evidence := .unknown
  deriving Repr

def ProposedRecourse.blocked (a : ProposedRecourse) (h : HardshipReview) (k : Kinship) (r : Review) : Guard :=
  if !a.context.matches r || a.otherDebtor.isEmpty || a.otherDebtor == r.key.debtor || a.otherDebtor == r.key.creditor then
    gap noShiftSource "Der anderweitige Schuldner ist für den genau betroffenen Teil des beschränkten Anspruchs bezeichnet"
  else .all [h.reduced k r,
    fact noShiftSource "Der neue Zugriff soll gerade wegen der konkreten Beschränkung nach § 1611 erfolgen"
      a.actuallyOnlyProposedOnAccountOfThisRestriction]

def HardshipReview.rules (h : HardshipReview) (k : Kinship) (r : Review)
    (recourse : Option ProposedRecourse := none) : List (Branch String) :=
  let time := some r.claimedAt
  let target := r.key.portion
  (h.groundGroups.map fun ((source,identity),group) =>
    emit "certain-statutory-hardship-ground-in-relative-maintenance" (target ++ " / " ++ identity.describe)
      "Der konkret bezeichnete gesetzliche Grund einer möglichen Beschränkung ist im vorliegenden Anspruch nachgewiesen."
      [source] (.all [h.scope k r,HardshipReview.reconciled group r]) time) ++
  [emit "parent-minor-child-exception-to-the-hardship-reduction" target
    "Gegenüber dem minderjährigen Kind findet die besondere Beschränkung auf diese elterliche Unterhaltspflicht keine Anwendung."
    [minorSource] (.all [h.scope k r,h.parentException k r]) time,
   emit "relative-maintenance-requires-only-the-equitable-contribution" target
    (match h.amount k r with
     | some amount => s!"Der rechtlich beurteilte billige Beitrag beträgt {amount} Cent."
     | none => "Im belegten Härtefall wird nur der rechtlich billige Beitrag geschuldet.")
    [equitySource] (h.equity k r) time,
   emit "relative-maintenance-duty-eliminated-for-gross-inequity" target
    "Die nach dem konkreten Härtegrund geprüfte Unterhaltspflicht entfällt wegen grober Unbilligkeit ganz."
    [grossSource] (h.eliminated k r) time] ++
  recourse.toList.map (fun a =>
    emit "no-substitution-of-another-relative-because-of-the-same-hardship-reduction" a.otherDebtor
      "Die andere Person kann wegen genau dieser Beschränkung nicht anstelle des ursprünglichen Verpflichteten in Anspruch genommen werden."
      [noShiftSource] (a.blocked h k r) time)

end GermanLegalLean.BGB.RelativeNeedsAndHardship
