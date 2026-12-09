import GermanLegalLean.Statutes.BGB.MortgageEstablishmentAndScope
import GermanLegalLean.Statutes.BGB.LandRegisterCorrection
import GermanLegalLean.Statutes.BGB.LimitationEffects

namespace GermanLegalLean.BGB.MortgageDefensesAndRegister

open AvoidanceGrounds (Moment Observation)
open FindCompletion (Deadline)
open MortgageEstablishmentAndScope (ActiveSecurity MortgageRef)
open PerformanceBreach (Occurrence Record)
open LandRegisterPresumptions (Acquisition BookSnapshot CorrectionCase MaterialPosition OtherDisposition PerformanceCase Reliance)

abbrev debtorDefenseSource := "bgb.1137.1.1.personal-debtors-defenses"
abbrev suretyDefenseSource := "bgb.1137.1.1.surety-defenses-under-770"
abbrev heirSource := "bgb.1137.1.2.no-defense-from-limited-heir-liability"
abbrev waiverSource := "bgb.1137.2.1.personal-debtors-waiver"
abbrev avoidSource := "bgb.770.1.1.debtors-existing-avoidance-right"
abbrev setoffSource := "bgb.770.2.1.creditors-setoff-against-mature-counterclaim"
abbrev claimRegisterSource := "bgb.1138.1.extends-register-rules-to-secured-claim"
abbrev defenseRegisterSource := "bgb.1138.1.extends-register-rules-to-1137-defenses"
abbrev applicationSource := "bgb.1139.1.owner-application-for-undisbursed-loan"
abbrev retroactiveObjectionSource := "bgb.1139.2.timely-entry-relates-back"
abbrev letterIncorrectSource := "bgb.1140.1.letter-discloses-inaccuracy"
abbrev letterObjectionSource := "bgb.1140.2.letter-objection-equivalent-to-register"

private def premise (label : String) (value : Evidence) (refs : List String) : Guard := .fact label value refs
private def openFact (label : String) (refs : List String) : Guard := premise label .unknown refs
private def branch (id : String) (refs : List String) (subject outcome : String) (guard : Guard)
    (eventAt : Option Tick := none) : Branch String := ⟨id, refs, subject, outcome, guard, eventAt⟩

private def asTick (event : Observation) : Option Tick := event.when?.bind Moment.tick?

private def ordered (earlier later : Observation) (strict : Bool) (refs : List String) : Guard :=
  let label := if strict then "Vorgang geht dem Bezugsvorgang voraus" else "Vorgang liegt spätestens beim Bezugsvorgang vor"
  match earlier, later with
  | .occurred a, .occurred b =>
    if strict && a.noLaterThan b && b.noLaterThan a then openFact (label ++ ". Reihenfolge bei gleicher Zeitmarke ist offen") refs
    else .check label (a.noLaterThan b)
  | .disputed, _ | _, .disputed => premise label .disputed refs
  | .absent, _ | _, .absent => premise label .no refs
  | _, _ => openFact label refs

structure DefenseContext where
  security : ActiveSecurity
  debtor : String
  personalDebtorForThisClaim : Evidence := .unknown
  ownerAtAssessmentEstablished : Evidence := .unknown
  deriving Repr

def DefenseContext.guard (c : DefenseContext) : Guard :=
  let refs := [debtorDefenseSource]
  .all [c.security.guard, .check "Persönlicher Schuldner ist bezeichnet" !c.debtor.isEmpty,
    premise "Diese Person ist der persönliche Schuldner der bezeichneten gesicherten Forderung" c.personalDebtorForThisClaim refs,
    premise "Die durch § 1137 geschützte Person ist im Bewertungszeitpunkt tatsächlich Eigentümer" c.ownerAtAssessmentEstablished refs]

structure AvoidanceRight where
  underlyingTransaction : String
  entitledDebtor : String
  securedClaim : String
  rightAvailableWithoutExercise : Evidence := .unknown
  underlyingTransactionOfThatDebt : Evidence := .unknown
  deriving Repr

def AvoidanceRight.guard (a : AvoidanceRight) (c : DefenseContext) : Guard :=
  let refs := [avoidSource, suretyDefenseSource]
  .all [.check "Anfechtungsrecht betrifft das bezeichnete Grundgeschäft dieser Schuld und ist dem persönlichen Schuldner zugeordnet"
      (!a.underlyingTransaction.isEmpty && a.securedClaim == c.security.mortgage.securedClaim && a.entitledDebtor == c.debtor),
    premise "Rechtsgeschäft liegt gerade der gesicherten Verbindlichkeit zugrunde" a.underlyingTransactionOfThatDebt refs,
    premise "Der persönliche Schuldner ist zu seiner Anfechtung weiterhin berechtigt" a.rightAvailableWithoutExercise refs]

structure CreditorSetoff where
  claimOfDebtor : String
  counterCreditor : String
  counterDebtor : String
  securedClaim : String
  due : Observation := .unknown
  readyAndLegallyPossibleByCreditor : Evidence := .unknown
  deriving Repr

def CreditorSetoff.guard (a : CreditorSetoff) (c : DefenseContext) : Guard :=
  let refs := [setoffSource, suretyDefenseSource]
  let m := c.security.mortgage
  .all [.check "Fällige Gegenforderung gehört dem persönlichen Schuldner und richtet sich gegen den Hypothekengläubiger"
      (!a.claimOfDebtor.isEmpty && a.claimOfDebtor != m.securedClaim && a.counterCreditor == c.debtor &&
        a.counterDebtor == m.creditor && a.securedClaim == m.securedClaim),
    a.due.seen m.asOf "Fälligkeit gerade der Gegenforderung des persönlichen Schuldners" refs,
    premise "Die Voraussetzungen der konkret möglichen Aufrechnung durch den Gläubiger sind gesondert bestätigt"
      a.readyAndLegallyPossibleByCreditor refs]

inductive DefenseBasis where
  | otherPersonalDefense (basis : String) (legallyAvailableToDebtorApartFromWaiver : Evidence)
  | limitation (claim : LimitationEffects.Claim) (interestOrOtherRecurring : Evidence)
  | avoidance (right : AvoidanceRight)
  | setoff (conditions : CreditorSetoff)
  | heirLimitedLiability (death : Observation) (heirsCircumstancesEstablished : Evidence)
  | separateOwnerCreditorPact (agreement : String) (relationshipOfMortgageHolderAndOwner : Evidence)
  | unknown | disputed
  deriving Repr

structure Waiver where
  defense : String
  debtor : String
  claim : String
  event : Observation := .unknown
  legallyEffectiveForThisDefense : Evidence := .unknown
  ownerAtEvent : Option String := none
  ownershipAtEventEstablished : Evidence := .unknown
  deriving Repr

structure DefenseDossier where
  id : String
  mortgage : String
  claim : String
  debtor : String
  arose : Observation := .unknown
  legallyContinuesApartFromWaiver : Evidence := .unknown
  basis : DefenseBasis := .unknown
  waiver : Record Waiver := {}
  sameOwnerFromDefenseToAssessment : Evidence := .unknown
  deriving Repr

private def DefenseDossier.common (d : DefenseDossier) (c : DefenseContext) : Guard :=
  let m := c.security.mortgage
  let refs := [debtorDefenseSource, waiverSource]
  .all [c.guard,
    .check "Einrede derselben Hypothek, Forderung und des persönlichen Schuldners ist bezeichnet"
      (!d.id.isEmpty && d.mortgage == m.id && d.claim == m.securedClaim && d.debtor == c.debtor),
    d.arose.seen m.asOf "Originärer Entstehungszeitpunkt der Einrede oder der rechtlichen Einredelage ist belegt" refs,
    premise "Der rechtlich relevante Einredegrund besteht im geprüften Umfang unabhängig vom behaupteten Verzicht fort"
      d.legallyContinuesApartFromWaiver refs]

private def DefenseDossier.normalPersonal (d : DefenseDossier) (c : DefenseContext) : Guard :=
  let refs := [debtorDefenseSource]
  match d.basis with
  | .otherPersonalDefense basis available => .all [.check "Einredefundstelle oder vertraglicher Ursprung ist bestimmt" !basis.isEmpty,
      premise "Die konkret zugeordnete andere Einrede steht dem persönlichen Schuldner gegen diese Forderung zu"
        available refs]
  | .limitation claim recurring => .all [
      .check "Verjährungsbefund betrifft dieselbe gesicherte Forderung" (claim.id == d.claim),
      (LimitationEffects.refusalRule claim).guard,
      (LimitationEffects.recurringSecurityException claim c.security.mortgage.land.id c.security.existsForThisClaim recurring).guard]
  | .heirLimitedLiability .. | .separateOwnerCreditorPact .. | .avoidance _ | .setoff _ => .bottom
  | .unknown => openFact "Auf die persönliche Forderung bezogener Einredegrund ist noch zuzuordnen" refs
  | .disputed => premise "Auf die persönliche Forderung bezogener Einredegrund ist streitig" .disputed refs

private def DefenseDossier.avoidance (d : DefenseDossier) (c : DefenseContext) : Guard :=
  match d.basis with
  | .avoidance right => right.guard c
  | .unknown => openFact "Rechtlich noch bestehendes Anfechtungsrecht des persönlichen Schuldners" [avoidSource]
  | .disputed => premise "Anfechtungsberechtigung ist streitig" .disputed [avoidSource]
  | _ => .bottom

private def DefenseDossier.setoff (d : DefenseDossier) (c : DefenseContext) : Guard :=
  match d.basis with
  | .setoff right => right.guard c
  | .unknown => openFact "Aufrechnungsmöglichkeit des Gläubigers gegen eine fällige Schuldnerforderung" [setoffSource]
  | .disputed => premise "Einschlägige Aufrechnungsmöglichkeit ist streitig" .disputed [setoffSource]
  | _ => .bottom

private def DefenseDossier.waiverApplied (d : DefenseDossier) (c : DefenseContext) : Guard :=
  let refs := [waiverSource]
  d.waiver.guard "Einschlägiger Einredeverzicht des persönlichen Schuldners" refs (fun w => .all [
    .check "Verzicht stammt vom persönlichen Schuldner und betrifft diese Einrede und gesicherte Forderung"
      (w.defense == d.id && w.debtor == c.debtor && w.claim == d.claim),
    w.event.seen c.security.mortgage.asOf "Verzicht ist im Bewertungszeitraum tatsächlich erfolgt" refs,
    ordered d.arose w.event false refs,
    premise "Der persönliche Schuldner hat auf genau diese Einrede rechtlich wirksam verzichtet"
      w.legallyEffectiveForThisDefense refs])

private def DefenseDossier.retainedByIndependentOwner (d : DefenseDossier) (c : DefenseContext) : Guard :=
  let refs := [waiverSource]
  let owner := c.security.mortgage.owner
  if owner == c.debtor then .bottom else
    let continuity := premise "Dieselbe vom Schuldner verschiedene Person war seit Entstehung der Einrede durchgehend Grundstückseigentümer"
      (if d.sameOwnerFromDefenseToAssessment == .no then .unknown else d.sameOwnerFromDefenseToAssessment) refs
    let actualWaiver := d.waiverApplied c
    match actualWaiver.established, d.waiver.selected with
    | true, some w => match w.ownershipAtEventEstablished, w.ownerAtEvent with
      | .yes, some previous =>
        if previous == owner then .top
        else if d.sameOwnerFromDefenseToAssessment == .yes then
          premise "Eigentümer beim Verzicht und behauptete durchgehende Eigentümerschaft widersprechen einander" .disputed refs
        else if previous == c.debtor then .bottom
        else openFact "Übergang einer erhaltenen Einrede vom damaligen Eigentümer auf den jetzigen Eigentümer" refs
      | .disputed, _ => premise "Eigentumsstellung im Zeitpunkt des Verzichts ist streitig" .disputed refs
      | _, _ => continuity
    | _, _ => continuity

private def DefenseDossier.effectDespiteWaiver (d : DefenseDossier) (c : DefenseContext) : Guard :=
  .any [.deny (d.waiverApplied c), d.retainedByIndependentOwner c]

def ownerDefenseRules (c : DefenseContext) (d : DefenseDossier) : List (Branch String) :=
  let m := c.security.mortgage
  let base := d.common c
  let personal := d.normalPersonal c
  let avoid := d.avoidance c
  let setoff := d.setoff c
  let applicable := Guard.all [base, d.effectDespiteWaiver c]
  let limit := match d.basis with
    | .limitation claim recurring => .all [.check "Verjährung betrifft die identische Hauptforderung" (claim.id == d.claim),
        (LimitationEffects.securityRule claim .mortgage m.land.id c.security.existsForThisClaim recurring).guard]
    | _ => .bottom
  let heir := match d.basis with
    | .heirLimitedLiability death qualified => .all [death.seen m.asOf "Persönlicher Schuldner ist gestorben" [heirSource],
        premise "Einrede beruht gerade auf beschränkter Haftung seines Erben" qualified [heirSource]]
    | .unknown => openFact "Einrede beruft sich auf beschränkte Erbenhaftung nach dem Tod des Schuldners" [heirSource]
    | .disputed => premise "Herkunft der behaupteten Einrede aus beschränkter Erbenhaftung ist streitig" .disputed [heirSource]
    | _ => .bottom
  let outOf1137 := match d.basis with
    | .separateOwnerCreditorPact agreement legally => .all [.check "Eigenständiges Rechtsverhältnis des Eigentümers und Gläubigers ist bezeichnet" !agreement.isEmpty,
        premise "Dinglich bezogene Einrede entstammt eigenständigem Eigentümer-Gläubiger-Verhältnis und ist gesondert nach § 1157 oder der eigentlichen Anspruchsgrundlage zu prüfen"
          legally [debtorDefenseSource]]
    | _ => .bottom
  [branch "1137-owner-can-invoke-personal-debt-defense" [debtorDefenseSource] d.id
      "Der Grundstückseigentümer kann diese auf die persönliche Forderung bezogene Einrede gegen die Hypothek geltend machen."
      (.all [applicable, personal]),
   branch "1137-owner-can-invoke-debtors-avoidance-right" [suretyDefenseSource, avoidSource] d.id
      "Der Eigentümer kann wegen des fortbestehenden Anfechtungsrechts des persönlichen Schuldners die Befriedigung verweigern."
      (.all [applicable, avoid]),
   branch "1137-owner-can-invoke-creditors-setoff-opportunity" [suretyDefenseSource, setoffSource] d.id
      "Der Eigentümer kann die Befriedigung verweigern, solange der Gläubiger sich durch Aufrechnung gegen diese fällige Schuldnerforderung befriedigen kann."
      (.all [applicable, setoff]),
   branch "1137-limited-heir-liability-does-not-carry-over" [heirSource] d.id
      "Die beschränkte Haftung des Erben des verstorbenen Schuldners kann der Grundstückseigentümer der Hypothek aus diesem Grund nicht entgegenhalten."
      (.all [base, heir]),
   branch "1137-distinct-owner-retains-defense-after-debtors-waiver" [waiverSource] d.id
      "Der vom persönlichen Schuldner verschiedene Eigentümer behält diese Einrede trotz dessen Verzicht."
      (.all [base, .any [personal, avoid, setoff], d.retainedByIndependentOwner c, d.waiverApplied c])
      (d.waiver.selected.bind (fun w => asTick w.event)),
   branch "1137-personal-limitation-does-not-bar-mortgage-realization" [debtorDefenseSource, LimitationEffects.encumbranceSource] d.id
      "Die Verjährung der gesicherten Hauptforderung hindert nach § 216 Absatz 1 die Befriedigung aus diesem belasteten Grundstück aus diesem Grund nicht."
      (.all [base, limit]),
   branch "1137-owner-creditor-agreement-needs-separate-defense-review" [debtorDefenseSource] d.id
      "Für die Einrede aus dem Eigentümer-Gläubiger-Verhältnis ist eine gesonderte Prüfung, insbesondere nach § 1157, erforderlich."
      (.all [base, outOf1137])]

inductive MortgageRegime where
  | ordinary | securityMortgage | unknown | disputed
  deriving Repr

structure RegisterMortgage where
  mortgage : MortgageRef
  registry : String
  regime : MortgageRegime := .unknown
  deriving Repr

private def RegisterMortgage.subject (r : RegisterMortgage) : LandRegisterPresumptions.Subject :=
  .landRight r.mortgage.land.id r.mortgage.id
private def RegisterMortgage.basic (r : RegisterMortgage) : Guard :=
  .all [r.mortgage.guard, .check "Für die Hypothek ist ein bestimmtes zuständiges Grundbuchamt zugeordnet" !r.registry.isEmpty]

private def RegisterMortgage.inOrdinaryRegime (r : RegisterMortgage) (ref : String) : Guard :=
  premise "Das Prüfverhältnis betrifft eine Hypothek, auf die der Verweisungs- oder Darlehenswiderspruchstatbestand anwendbar ist"
    (match r.regime with | .ordinary => .yes | .securityMortgage => .no | .unknown => .unknown | .disputed => .disputed) [ref]

structure LoanOwnerApplication where
  id : String
  mortgage : String
  claim : String
  land : String
  filedBy : String
  registry : String
  received : Observation := .unknown
  refersToAllegedNonDisbursement : Evidence := .unknown
  procedurallyValidOtherwise : Evidence := .unknown
  filedByOwnerAtSubmission : Evidence := .unknown
  deriving Repr

structure LoanObjectionEntry where
  id : String
  linkedApplication : String
  mortgage : String
  claim : String
  registry : String
  entered : Observation := .unknown
  entryEffectivelyConcernsMarkedClaim : Evidence := .unknown
  deriving Repr

structure LoanObjectionCase where
  registerMortgage : RegisterMortgage
  agreementWasForALoan : Evidence := .unknown
  bookMortgageAtConstitution : Evidence := .unknown
  initialRegistration : Observation := .unknown
  initialEntryPertainsToThisMortgage : Evidence := .unknown
  filingPurpose : Deadlines.Purpose := .unknown
  filingHolidays : Deadlines.Holidays := []
  application : LoanOwnerApplication
  entry : LoanObjectionEntry
  deriving Repr

private def deadline (startingEvent : Observation) (purpose : Deadlines.Purpose) (holidays : Deadlines.Holidays := []) : Deadline :=
  match startingEvent with
  | .occurred t => match (Deadlines.evaluate .statute (.period t.day .event (.months 1) purpose) holidays).firstAfter? with
    | some day => .known day
    | none => match purpose with | .disputed => .disputed | _ => .unknown
  | .disputed => .disputed
  | .absent | .unknown => .unknown

private def LoanObjectionCase.basis (f : LoanObjectionCase) : Guard :=
  let r := f.registerMortgage
  let m := r.mortgage
  .all [r.basic, r.inOrdinaryRegime applicationSource,
    premise "Die bezeichnete Hypothek wurde für ein Darlehen bestellt" f.agreementWasForALoan [applicationSource],
    premise "Erteilung des Hypothekenbriefs war schon bei Bestellung wirksam ausgeschlossen"
      f.bookMortgageAtConstitution [applicationSource],
    f.initialRegistration.seen m.asOf "Maßgebliche Eintragung der konkret bezeichneten Hypothek" [applicationSource],
    premise "Eintragungszeitpunkt gehört zur identischen Darlehenshypothek und zur richtigen Eintragung"
      f.initialEntryPertainsToThisMortgage [applicationSource]]

private def LoanObjectionCase.filing (f : LoanObjectionCase) : Guard :=
  let r := f.registerMortgage
  let m := r.mortgage
  let a := f.application
  let refs := [applicationSource]
  .all [f.basis, .check "Eigentümerantrag ist an dasselbe zuständige Grundbuchamt und zur konkreten Darlehenshypothek gerichtet"
      (!a.id.isEmpty && !a.filedBy.isEmpty && a.mortgage == m.id && a.claim == m.securedClaim &&
        a.land == m.land.id && a.registry == r.registry),
    ordered f.initialRegistration a.received false refs,
    premise s!"Die antragstellende Person {a.filedBy} war bei Antragstellung Eigentümer dieses Grundstücks"
      a.filedByOwnerAtSubmission refs,
    premise "Antrag stützt den Widerspruch gerade auf behauptete unterbliebene Darlehenshingabe"
      a.refersToAllegedNonDisbursement refs,
    premise "Antrag genügt den sonstigen verfahrensrechtlichen Anforderungen"
      a.procedurallyValidOtherwise refs,
    (deadline f.initialRegistration f.filingPurpose f.filingHolidays).before a.received m.asOf
      "Antrag des Eigentümers ist beim Grundbuchamt eingegangen" refs]

private def LoanObjectionCase.registered (f : LoanObjectionCase) : Guard :=
  let r := f.registerMortgage
  let m := r.mortgage
  let a := f.application
  let e := f.entry
  let refs := [retroactiveObjectionSource]
  .all [f.filing, e.entered.seen m.asOf "Widerspruch ist tatsächlich im Grundbuch eingetragen" refs,
    .check "Widerspruchseintrag gehört zu Antrag, Amt und konkreter Darlehensforderung"
      (!e.id.isEmpty && e.linkedApplication == a.id && e.mortgage == m.id && e.claim == m.securedClaim && e.registry == r.registry),
    ordered a.received e.entered false refs,
    premise "Die wirkliche Eintragung enthält den einschlägigen wirksamen Widerspruch"
      e.entryEffectivelyConcernsMarkedClaim refs]

def LoanObjectionCase.retroactive (f : LoanObjectionCase) : Guard :=
  .all [f.registered, (deadline f.initialRegistration .other).before f.entry.entered
    f.registerMortgage.mortgage.asOf "Widerspruch wurde innerhalb des für die Rückwirkung maßgeblichen Monats eingetragen"
    [retroactiveObjectionSource]]

def loanObjectionRules (f : LoanObjectionCase) : List (Branch String) :=
  let m := f.registerMortgage.mortgage
  [branch "1139-owner-application-is-sufficient-registration-basis" [applicationSource] m.id
      "Der rechtzeitig eingegangene Antrag des Eigentümers genügt als Grundlage für die Eintragung dieses Widerspruchs."
      f.filing (asTick f.application.received),
   branch "1139-loan-objection-actually-entered" [applicationSource] m.id
      "Der besondere Darlehenswiderspruch wurde auf den einschlägigen Antrag tatsächlich eingetragen."
      f.registered (asTick f.entry.entered),
   branch "1139-loan-objection-has-equivalent-effect-since-initial-entry" [retroactiveObjectionSource] m.id
      "Der innerhalb des Monats eingetragene Widerspruch wirkt im bezeichneten Umfang wie bei gleichzeitiger Eintragung mit der Hypothek."
      f.retroactive (asTick f.initialRegistration)]

inductive RegisterAxis where
  | securedClaim (claim : String)
  | ownerDefense (claim defense : String)
  | independentPact (claim agreement : String)
  | unknown | disputed
  deriving BEq, Repr

structure RegisterScope where
  registerMortgage : RegisterMortgage
  axis : RegisterAxis
  preciselyAttributedRegisterContent : Evidence := .unknown
  ownerDefenseDerivedFrom1137 : Evidence := .unknown
  deriving Repr

def RegisterScope.source (s : RegisterScope) : String :=
  match s.axis with | .ownerDefense .. => defenseRegisterSource | _ => claimRegisterSource

private def RegisterScope.applicable (s : RegisterScope) : Guard :=
  let r := s.registerMortgage
  let ref := s.source
  let target := match s.axis with
    | .securedClaim claim => .check "Buchinhalt betrifft genau die für diese Hypothek bezeichnete Forderung"
        (claim == r.mortgage.securedClaim)
    | .ownerDefense claim id => .all [.check "Einrede zur genau gesicherten Forderung ist bezeichnet"
        (claim == r.mortgage.securedClaim && !id.isEmpty),
        premise "Einrede des Grundstückseigentümers stammt aus der Rechtsanwendung von § 1137"
          s.ownerDefenseDerivedFrom1137 [defenseRegisterSource]]
    | .independentPact .. => .bottom
    | .unknown => openFact "Diese Forderungsposition oder eine aus § 1137 folgende Einrede ist konkret zu bestimmen" [ref]
    | .disputed => premise "Forderungs- oder Einredenbezug der Grundbuchwirkung ist streitig" .disputed [ref]
  .all [r.basic, r.inOrdinaryRegime ref, target,
    premise "Geprüfter Buchinhalt ist genau dieser dinglich erheblichen Forderungs- oder Einredenposition zuzuordnen"
      s.preciselyAttributedRegisterContent [ref]]

private def RegisterScope.matches (s : RegisterScope) (subject : LandRegisterPresumptions.Subject) (registry : String) : Guard :=
  .check "Sämtliche Registerbefunde beziehen sich auf dieselbe Hypothek, dasselbe Grundstück und Amt"
    (subject == s.registerMortgage.subject && registry == s.registerMortgage.registry)

private def RegisterScope.timeMatches (s : RegisterScope) (time : Tick) : Guard :=
  match s.registerMortgage.mortgage.asOf.tick? with
  | some t => .check "Grundbuch- und Hypothekenprüfung verwenden denselben Bewertungszeitpunkt" (t == time)
  | none => openFact "Zeitachsen der beiden Grundbuchprüfungen sind noch nicht zugeordnet" [s.source]

private def RegisterScope.routed (s : RegisterScope) (base : Branch String) (qualifies : Guard) : Branch String :=
  { base with sources := s.source :: base.sources, guard := .all [s.applicable, qualifies, base.guard] }

def presumptionRules (s : RegisterScope) (b : BookSnapshot) (time : Tick)
    (rebuttal : Option (MaterialPosition × Evidence) := none) : List (Branch String) :=
  let scope := Guard.all [s.matches b.subject b.registry, s.timeMatches time]
  let original := [LandRegisterPresumptions.registeredPresumptionRule b time, LandRegisterPresumptions.deletedPresumptionRule b time]
  let rebutted := match rebuttal with
    | some (p, proved) => [LandRegisterPresumptions.rebuttedPresumptionRule b p proved time]
    | none => []
  (original ++ rebutted).map (fun finding => s.routed finding scope)

inductive CorrectionUse where
  | consent (correction : CorrectionCase)
  | priorEntry (request : LandRegisterCorrection.PriorEntryRequest)
  | certificate (request : LandRegisterCorrection.CertificateRequest)
  | costs (charges : LandRegisterCorrection.CorrectionCosts)
  | limitation (demand : LandRegisterCorrection.CorrectionDemand)
  | objection (dossier : LandRegisterCorrection.ObjectionCase)
  deriving Repr

private def RegisterScope.matchesCorrection (s : RegisterScope) (c : CorrectionCase) : Guard :=
  .all [s.matches c.book.subject c.book.registry, s.timeMatches c.asOf]

private def RegisterScope.matchesPlan (s : RegisterScope) (plan : LandRegisterCorrection.CorrectionPlan) : Guard :=
  s.matches plan.subject plan.registry

def correctionRules (s : RegisterScope) (use : CorrectionUse) : List (Branch String) :=
  match use with
  | .consent c => [s.routed (LandRegisterPresumptions.correctionClaimRule c) (s.matchesCorrection c)]
  | .priorEntry p => [s.routed (LandRegisterCorrection.preEntryDutyRule p) (s.matchesCorrection p.correction)]
  | .certificate b => [s.routed (LandRegisterCorrection.presentationClaimRule b)
      (.all [s.matchesPlan b.plan, s.timeMatches b.asOf])]
  | .costs costs => [s.routed (LandRegisterCorrection.defaultCostRule costs) (s.matchesPlan costs.plan),
      s.routed (LandRegisterCorrection.alternateCostRule costs) (s.matchesPlan costs.plan)]
  | .limitation route =>
    let correctScope := match route with
      | .consent c => s.matchesCorrection c
      | .priorEntry p => s.matchesCorrection p.correction
      | .presentation b => Guard.all [s.matchesPlan b.plan, s.timeMatches b.asOf]
    [s.routed (LandRegisterCorrection.correctionUnprescribableRule route) correctScope]
  | .objection o =>
    let correctScope := Guard.all [s.matches o.correction.book.subject o.correction.book.registry, s.timeMatches o.asOf]
    [LandRegisterCorrection.objectionOptionRule o, LandRegisterCorrection.objectionOrderRule o,
     LandRegisterCorrection.objectionAuthorizationRule o, LandRegisterCorrection.objectionDangerExemptionRule o,
     LandRegisterCorrection.registeredObjectionRule o].map (fun finding => s.routed finding correctScope)

inductive PaperPart where
  | body | endorsement (id : String)
  deriving Repr

inductive PaperMatter where
  | apparentInaccuracy | apparentObjection
  deriving BEq, Repr

structure PaperNote where
  id : String
  paper : String
  mortgage : String
  axis : RegisterAxis
  part : PaperPart
  kind : PaperMatter
  firstApparent : Occurrence
  textLegallyRevealsThisMatter : Evidence := .unknown
  stillApplicableAtCompletion : Evidence := .unknown
  deriving Repr

structure PaperHistory where
  paper : String
  upTo : Tick
  issuedForThisMortgageAndAvailableAsRelevantPaper : Evidence := .unknown
  entries : List PaperNote := []
  reviewedAllRelevant : Evidence := .unknown
  deriving Repr

inductive PaperStatus where
  | bookForm (legallyExcludesLetter : Evidence)
  | letterForm (history : PaperHistory)
  | unknown | disputed
  deriving Repr

private def PaperNote.apparent (n : PaperNote) (h : PaperHistory) (s : RegisterScope)
    (time : Tick) (kind : PaperMatter) (ref : String) : Guard :=
  let part := match n.part with | .body => true | .endorsement id => !id.isEmpty
  .all [.check "Notiz befindet sich auf genau diesem Hypothekenbrief oder einem bestimmten Vermerk und betrifft dieselbe Forderungs- oder Einredenposition"
      (!n.id.isEmpty && n.paper == h.paper && n.mortgage == s.registerMortgage.mortgage.id && n.axis == s.axis && n.kind == kind && part),
    n.firstApparent.observed time "Befund ging rechtzeitig aus dem zugeordneten Hypothekenbrief hervor" [ref],
    premise "Unrichtigkeit oder Widerspruch geht in der geprüften Reichweite tatsächlich aus dem Brief oder Vermerk hervor"
      n.textLegallyRevealsThisMatter [ref],
    premise "Befund ist in dieser konkreten Reichweite bei Vollendung noch einschlägig" n.stillApplicableAtCompletion [ref]]

private def PaperStatus.matter (data : PaperStatus) (s : RegisterScope) (time : Tick) (kind : PaperMatter) : Guard :=
  let ref := match kind with | .apparentInaccuracy => letterIncorrectSource | .apparentObjection => letterObjectionSource
  match data with
  | .bookForm direct => match direct with
    | .yes => .bottom
    | .disputed => premise "Bestehen eines einschlägigen Hypothekenbriefs ist streitig" .disputed [ref]
    | _ => openFact "Ob und welcher Hypothekenbrief in dieser Sache einschlägig ist" [ref]
  | .letterForm h =>
    let knownThrough := Guard.all [.check "Authentischer Brief und Bewertungszeitpunkt sind bezeichnet" (!h.paper.isEmpty && h.upTo == time),
      premise "Genau dieser Hypothekenbrief ist dem dinglichen Vorgang rechtlich zugeordnet"
        h.issuedForThisMortgageAndAvailableAsRelevantPaper [ref]]
    let incomplete := Guard.all [.deny (premise "Alle rechtlich maßgeblichen Briefbefunde sind für diesen Zeitpunkt geprüft"
        h.reviewedAllRelevant [ref]), openFact "Weiterer einschlägiger Befund auf dem Brief oder in einem Vermerk" [ref]]
    if knownThrough.established then
      .all [knownThrough, .any (incomplete :: h.entries.map (fun n => n.apparent h s time kind ref))]
    else match h.issuedForThisMortgageAndAvailableAsRelevantPaper with
      | .disputed => premise "Zuordnung des Hypothekenbriefs zum maßgeblichen Zeitpunkt ist streitig" .disputed [ref]
      | _ => openFact "Geprüfter Brief oder sein Zustand zum maßgeblichen Zeitpunkt ist nicht hinreichend zugeordnet" [ref]
  | .unknown => openFact "Relevanter Zustand des Hypothekenbriefs zum maßgeblichen Zeitpunkt" [ref]
  | .disputed => premise "Relevanter Zustand des Hypothekenbriefs ist streitig" .disputed [ref]

inductive TrustUse where
  | acquisition (a : Acquisition)
  | performance (p : PerformanceCase)
  | disposition (d : OtherDisposition)
  deriving Repr

private def TrustUse.reliance : TrustUse → Reliance
  | .acquisition a => a.reliance | .performance p => p.reliance | .disposition d => d.reliance

private def TrustUse.inScope : TrustUse → Guard
  | .acquisition a => a.inScope LandRegisterPresumptions.faithSource
  | .performance p => p.inScope | .disposition d => d.inScope

private def acquisitionConcernsMortgage (s : RegisterScope) (a : Acquisition) : Guard :=
  let m := s.registerMortgage.mortgage
  .check "Erworben wird genau die bezeichnete Hypothek oder ein Recht an ihr" (match a.acquired with
    | .landRight parcel id => parcel == m.land.id && id == m.id
    | .rightOnLandRight parcel base _ => parcel == m.land.id && base == m.id
    | .restriction .. => false)

private def TrustUse.inTheOrdinaryCase : TrustUse → Branch String
  | .acquisition a => LandRegisterPresumptions.acquisitionGoodFaithRule a
  | .performance p => LandRegisterPresumptions.performanceGoodFaithRule p
  | .disposition d => LandRegisterPresumptions.otherDispositionGoodFaithRule d

structure ContinuedLoanObjection where
  evidence : LoanObjectionCase
  effectiveAtTransaction : Evidence := .unknown
  deriving Repr

private def ContinuedLoanObjection.applies (proof : ContinuedLoanObjection) (s : RegisterScope) (u : Reliance) : Guard :=
  let f := proof.evidence
  let r := f.registerMortgage
  let refs := [retroactiveObjectionSource]
  let same := match s.axis with | .securedClaim claim => claim == r.mortgage.securedClaim | _ => false
  let deadlineApplied (o : Observation) : Guard := match asTick o with
    | some time => .check "Rechtlich maßgeblicher Beginn des Widerspruchsschutzes liegt spätestens bei Vollendung" (time ≤ u.completion.atTime)
    | none => openFact "Maßgeblicher Rechtswirkungsbeginn des Darlehenswiderspruchs" refs
  .all [.check "Der Widerspruch betrifft genau den geprüften Darlehensanspruch und dieselbe Hypothek"
      (same && r.subject == s.registerMortgage.subject && r.registry == s.registerMortgage.registry),
    s.timeMatches (r.mortgage.asOf.tick?.getD 0),
    premise "Spezieller Widerspruch ist im konkret bezeichneten Vorgang rechtlich weiterhin beachtlich" proof.effectiveAtTransaction refs,
    .any [.all [f.registered, deadlineApplied f.entry.entered], .all [f.retroactive, deadlineApplied f.initialRegistration]]]

structure RelianceCase where
  scope : RegisterScope
  usedFor : TrustUse
  paper : PaperStatus := .unknown
  loanObjections : List ContinuedLoanObjection := []
  allRelevantLoanObjectionsChecked : Evidence := .unknown
  deriving Repr

private def RelianceCase.loanObjection (f : RelianceCase) : Guard :=
  match f.scope.axis with
  | .securedClaim _ =>
    let ref := retroactiveObjectionSource
    let further := Guard.all [.deny (premise "Alle für den konkreten Darlehensanspruch maßgeblichen Widersprüche sind geprüft"
        f.allRelevantLoanObjectionsChecked [ref]),
      openFact "Weiterer einschlägiger Darlehenswiderspruch mit tatsächlicher oder rückbezogener Wirkung" [ref]]
    .any (f.loanObjections.map (fun b => b.applies f.scope f.usedFor.reliance) ++ [further])
  | _ => .bottom

def registerRelianceRules (f : RelianceCase) : List (Branch String) :=
  let s := f.scope
  let u := f.usedFor.reliance
  let ordinary := f.usedFor.inTheOrdinaryCase
  let qualifies := Guard.all [s.matches u.book.subject u.book.registry, s.timeMatches u.asOf,
    match f.usedFor with | .acquisition a => acquisitionConcernsMortgage s a | _ => .top]
  let world := Guard.all [s.applicable, qualifies, f.usedFor.inScope]
  let incorrect := f.paper.matter s u.completion.atTime .apparentInaccuracy
  let letterObjection := f.paper.matter s u.completion.atTime .apparentObjection
  let specificRegisterObjection := f.loanObjection
  let checks := Guard.all [qualifies, .deny incorrect, .deny letterObjection, .deny specificRegisterObjection]
  let adapted := { ordinary with
    outcome := "Die zugeordnete Buchlage gilt für den konkret bezeichneten Vorgang im dinglichen Hypothekenverhältnis."
    sources := ordinary.sources ++ [letterIncorrectSource, letterObjectionSource] }
  [s.routed adapted checks,
   branch "1138-loan-objection-excludes-reliance-for-this-claim" [s.source, retroactiveObjectionSource] u.id
      "Der tatsächlich einschlägige Darlehenswiderspruch hindert den Gutglaubensschutz für diese Forderung."
      (.all [world, specificRegisterObjection]) (some u.completion.atTime),
   branch "1140-brief-inaccuracy-blocks-register-reliance" [letterIncorrectSource] u.id
      "Die konkret erkennbare Unrichtigkeit im Brief oder Vermerk schließt eine Berufung auf §§ 892 und 893 in diesem Umfang aus."
      (.all [world, incorrect]) (some u.completion.atTime),
   branch "1140-brief-objection-equivalent-to-register-objection" [letterObjectionSource] u.id
      "Der konkret erkennbare Widerspruch im Brief oder Vermerk wirkt in dieser Reichweite wie ein eingetragener Widerspruch."
      (.all [world, letterObjection]) (some u.completion.atTime)]

def registerRestrictionRules (s : RegisterScope) (c : LandRegisterPresumptions.RestrictionCase) (paper : PaperStatus) :
    List (Branch String) :=
  let u := c.acquisition.reliance
  let identified := Guard.all [s.matches u.book.subject u.book.registry, s.timeMatches u.asOf,
    acquisitionConcernsMortgage s c.acquisition]
  let paperQuiet := Guard.all [.deny (paper.matter s u.completion.atTime .apparentInaccuracy),
    .deny (paper.matter s u.completion.atTime .apparentObjection)]
  [s.routed (LandRegisterPresumptions.restrictiveEffectRule c) identified,
   s.routed (LandRegisterPresumptions.hiddenRestrictionRule c) (.all [identified, paperQuiet])]

private def has (rules : List (Branch String)) (id : String) : Bool :=
  rules.any fun b => b.id == id && b.supported

private def refuted (rules : List (Branch String)) (id : String) : Bool :=
  rules.any fun b => b.id == id && b.guard.established false

private def openBy (rules : List (Branch String)) (id : String) : Bool :=
  rules.any fun b => b.id == id && !b.supported && !(b.guard.established false)

private def day (month : Std.Time.Month.Ordinal) (date : Std.Time.Day.Ordinal) : Moment :=
  ⟨Std.Time.PlainDate.ofYearMonthDayClip 2026 month date, 0⟩

private def happened (month : Std.Time.Month.Ordinal) (date : Std.Time.Day.Ordinal) : Observation :=
  .occurred (day month date)

private def tick (m : Moment) : Tick := m.tick?.getD 0

private def record (entry : α) : Record α := ⟨some entry, .yes⟩
private def emptyRecord : Record α := ⟨none, .yes⟩

private def site : MortgageRef := ⟨"Hypothek P", ⟨"Grundstück A", .land⟩, "Olga", "Gustav", "Darlehensforderung F", .yes, day 6 20⟩
private def registerMortgage : RegisterMortgage := ⟨site, "Grundbuchamt A", .ordinary⟩
private def context : DefenseContext := ⟨⟨site, happened 2 12, .yes, .yes⟩, "Persönlicher Schuldner D", .yes, .yes⟩
private def personal : DefenseDossier := ⟨"Einrede E", site.id, site.securedClaim, context.debtor, happened 2 20,
  .yes, .otherPersonalDefense "Rechtlich vereinbartes Leistungsverweigerungsrecht gegenüber der persönlichen Forderung" .yes, emptyRecord, .yes⟩
private def limitation : DefenseDossier := { personal with basis := .limitation ⟨site.securedClaim, .yes⟩ .no }
private def recurring : DefenseDossier := { personal with basis := .limitation ⟨site.securedClaim, .yes⟩ .yes }
private def voidable : DefenseDossier := { personal with
  basis := .avoidance ⟨"Darlehensvertrag V", context.debtor, site.securedClaim, .yes, .yes⟩ }
private def counterclaim : CreditorSetoff := ⟨"Forderung des D gegen Gustav", context.debtor, site.creditor,
  site.securedClaim, happened 3 2, .yes⟩
private def canSetOff : DefenseDossier := { personal with basis := .setoff counterclaim }
private def heir : DefenseDossier := { personal with basis := .heirLimitedLiability (happened 3 10) .yes }
private def pactDefense : DefenseDossier := { personal with basis := .separateOwnerCreditorPact "Separater Sicherungsvertrag S" .yes }
private def waived : DefenseDossier := { personal with
  waiver := record ⟨personal.id, context.debtor, personal.claim, happened 3 1, .yes, some site.owner, .yes⟩ }
private def waivedByOriginalOwner : DefenseDossier := { waived with
  sameOwnerFromDefenseToAssessment := .no
  waiver := record ⟨personal.id, context.debtor, personal.claim, happened 3 1, .yes, some context.debtor, .yes⟩ }
private def ownershipWhenWaivedOpen : DefenseDossier := { waived with
  sameOwnerFromDefenseToAssessment := .unknown
  waiver := record ⟨personal.id, context.debtor, personal.claim, happened 3 1, .yes, none, .unknown⟩ }
private def ownerIsDebtor : DefenseContext := { context with debtor := site.owner }
private def ownWaiver : DefenseDossier := { personal with
  debtor := site.owner
  waiver := record ⟨personal.id, site.owner, personal.claim, happened 3 1, .yes, some site.owner, .yes⟩ }

private def ownerFiling : LoanOwnerApplication := ⟨"Antrag G", site.id, site.securedClaim, site.land.id, site.owner,
  registerMortgage.registry, happened 2 20, .yes, .yes, .yes⟩
private def specialRegisterEntry : LoanObjectionEntry := ⟨"Widerspruch G", ownerFiling.id, site.id, site.securedClaim,
  registerMortgage.registry, happened 3 5, .yes⟩
private def loanObjection : LoanObjectionCase := ⟨registerMortgage, .yes, .yes, happened 2 12, .yes,
  .other, [], ownerFiling, specialRegisterEntry⟩
private def ownershipChangedAfterFiling : LoanObjectionCase := { loanObjection with
  registerMortgage := { registerMortgage with mortgage := { site with owner := "Neue Eigentümerin Klara" } } }
private def lateEntry : LoanObjectionCase := { loanObjection with entry := { specialRegisterEntry with entered := happened 3 13 } }
private def lateFiling : LoanObjectionCase := { lateEntry with application := { ownerFiling with received := happened 3 13 } }

private def claimScope : RegisterScope := ⟨registerMortgage, .securedClaim site.securedClaim, .yes, .unknown⟩
private def defenseScope : RegisterScope := { claimScope with axis := .ownerDefense site.securedClaim personal.id, ownerDefenseDerivedFrom1137 := .yes }
private def pactScope : RegisterScope := { claimScope with axis := .independentPact site.securedClaim "Separater Sicherungsvertrag S" }
private def securedVariant (scope : RegisterScope) : RegisterScope :=
  { scope with registerMortgage := { registerMortgage with regime := .securityMortgage } }
private def buyer := "Greta"
private def registeredAt (time : Moment) : BookSnapshot :=
  ⟨registerMortgage.subject, registerMortgage.registry, ⟨"Buchstand A", tick time, .yes⟩, tick time,
    .entered site.creditor "Hypothek P für die bezeichnete Forderung", .yes⟩
private def datedKnowledge (person : String) (time : Moment) (evidence : Evidence) : LandRegisterPresumptions.Knowledge :=
  ⟨registerMortgage.subject, person, .inaccuracy, tick time, evidence⟩
private def reliance (time knowledgeTime : Moment) (person : String) : Reliance :=
  ⟨"Erwerbs- oder Leistungsverhältnis M", person, registeredAt time,
    ⟨"Rechtsgeschäft ist vollendet", tick time, .yes⟩, .yes, emptyRecord, [datedKnowledge person knowledgeTime .no], tick site.asOf⟩
private def filedWay (u : Reliance) : LandRegisterPresumptions.AcquisitionTiming :=
  .registration (record ⟨⟨"Antrag eingereicht", tick (day 2 20), .yes⟩, u.id, u.book.registry, .yes⟩)
    (.required (record ⟨⟨"Dingliche Einigung", tick (day 2 21), .yes⟩, u.id, .yes⟩))
private def bookPurchase (time : Moment) : Acquisition :=
  let u := reliance time (day 2 21) buyer
  ⟨u, registerMortgage.subject, .legalTransaction, filedWay u, .yes, .yes, .yes⟩
private def paperPurchase : Acquisition :=
  let u := reliance (day 2 25) (day 2 25) buyer
  ⟨u, registerMortgage.subject, .legalTransaction, .withoutRegistration, .yes, .yes, .yes⟩
private def bookCase : RelianceCase := ⟨claimScope, .acquisition (bookPurchase (day 2 25)), .bookForm .yes, [], .yes⟩
private def retroCase : RelianceCase := { bookCase with loanObjections := [⟨loanObjection, .yes⟩] }
private def noRetroCase : RelianceCase := { bookCase with loanObjections := [⟨lateEntry, .yes⟩] }
private def authenticPaper : PaperHistory := ⟨"Hypothekenbrief H", tick (day 2 25), .yes, [], .yes⟩
private def printedMisstatement : PaperNote := ⟨"Textnotiz", authenticPaper.paper, site.id, claimScope.axis,
  .body, .apparentInaccuracy, ⟨"Urkundentext", tick (day 2 12), .yes⟩, .yes, .yes⟩
private def endorsedObjection : PaperNote := { printedMisstatement with
  id := "Vermerk W"
  part := .endorsement "W"
  kind := .apparentObjection
  firstApparent := ⟨"Vermerk angebracht", tick (day 2 19), .yes⟩ }
private def paperCase : RelianceCase := ⟨claimScope, .acquisition paperPurchase, .letterForm authenticPaper, [], .yes⟩
private def withNote (note : PaperNote) (inCase : RelianceCase := paperCase) : RelianceCase :=
  { inCase with paper := .letterForm { authenticPaper with entries := [note] } }
private def paying : PerformanceCase := ⟨reliance (day 2 25) (day 2 25) "Leistende P", site.creditor, .yes, .yes⟩
private def ordinaryDeal : OtherDisposition := ⟨reliance (day 2 25) (day 2 25) "Verfügende B", site.creditor,
  .withoutRegistration, .yes, .yes, .yes⟩
private def generalObjection : LandRegisterPresumptions.ObjectionEntry := ⟨registerMortgage.subject, registerMortgage.registry,
  ⟨"Allgemeiner Widerspruch", tick (day 2 23), .yes⟩, .yes⟩
private def generalObjectionCase : RelianceCase := { paperCase with usedFor := .acquisition { paperPurchase with
  reliance := { paperPurchase.reliance with objections := record generalObjection } } }
private def clericalRestriction : LandRegisterPresumptions.RestrictionCase := ⟨paperPurchase,
  .restriction site.land.id site.id "Beschränkung K" "Betroffene Person P", .yes, .yes⟩

private def currentSnapshot : BookSnapshot := registeredAt site.asOf
private def realSituation : MaterialPosition := ⟨registerMortgage.subject, tick site.asOf, .absent, .yes⟩
private def defectToCorrect : CorrectionCase := ⟨currentSnapshot, realSituation, site.owner, site.creditor,
  .nonexistentBurden, .yes, .yes, .no, .yes, tick site.asOf⟩
private def priorEntry : LandRegisterCorrection.PriorEntryRequest := ⟨defectToCorrect, site.owner, site.creditor,
  .rightOnLandRight site.land.id site.id "Voreinzutragendes Recht", ⟨"Verlangte Voreintragung", tick site.asOf, .yes⟩, .yes, .yes⟩
private def plan : LandRegisterCorrection.CorrectionPlan := ⟨"Berichtigung G", registerMortgage.subject, site.owner,
  registerMortgage.registry, .yes⟩
private def certificateRequest : LandRegisterCorrection.CertificateRequest := ⟨plan, .mortgage, authenticPaper.paper,
  "Briefbesitzer H", .yes, .yes, tick site.asOf⟩
private def costs : LandRegisterCorrection.CorrectionCosts := ⟨plan, site.owner, site.creditor, .requiredDeclaration,
  .yes, .yes, .noDifferentAllocation⟩
private def objectionDossier : LandRegisterCorrection.ObjectionCase := {
  id := "Widerspruch zu Berichtigung G"
  correction := defectToCorrect
  entry := record ⟨⟨"Eingetragener Widerspruch", tick site.asOf, .yes⟩, "Widerspruch zu Berichtigung G", registerMortgage.subject,
    registerMortgage.registry, .yes⟩
  order := record ⟨⟨"Einstweilige Verfügung", tick (day 6 18), .yes⟩, "Widerspruch zu Berichtigung G", registerMortgage.subject,
    "Aktenzeichen A", .yes, .no⟩
  authorization := emptyRecord
  correctionBasisContinuesAtEntry := .yes
  asOf := tick site.asOf }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem personalDefenseExceptionsAndWaiverKeepTheirScopes :
    has (ownerDefenseRules context personal) "1137-owner-can-invoke-personal-debt-defense" = true ∧
    has (ownerDefenseRules context limitation) "1137-personal-limitation-does-not-bar-mortgage-realization" = true ∧
    refuted (ownerDefenseRules context limitation) "1137-owner-can-invoke-personal-debt-defense" = true ∧
    has (ownerDefenseRules context recurring) "1137-owner-can-invoke-personal-debt-defense" = true ∧
    has (ownerDefenseRules context heir) "1137-limited-heir-liability-does-not-carry-over" = true ∧
    refuted (ownerDefenseRules context heir) "1137-owner-can-invoke-personal-debt-defense" = true ∧
    has (ownerDefenseRules context waived) "1137-distinct-owner-retains-defense-after-debtors-waiver" = true ∧
    refuted (ownerDefenseRules ownerIsDebtor ownWaiver) "1137-owner-can-invoke-personal-debt-defense" = true ∧
    refuted (ownerDefenseRules context waivedByOriginalOwner) "1137-distinct-owner-retains-defense-after-debtors-waiver" = true ∧
    openBy (ownerDefenseRules context ownershipWhenWaivedOpen) "1137-distinct-owner-retains-defense-after-debtors-waiver" = true ∧
    has (ownerDefenseRules context pactDefense) "1137-owner-creditor-agreement-needs-separate-defense-review" = true ∧
    refuted (ownerDefenseRules context pactDefense) "1137-owner-can-invoke-personal-debt-defense" = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem suretyAnaloguesRequireAnExistingRightOrFittingMatureClaim :
    has (ownerDefenseRules context voidable) "1137-owner-can-invoke-debtors-avoidance-right" = true ∧
    refuted (ownerDefenseRules context { voidable with basis := .avoidance ⟨"Darlehensvertrag V", context.debtor,
        site.securedClaim, .no, .yes⟩ }) "1137-owner-can-invoke-debtors-avoidance-right" = true ∧
    has (ownerDefenseRules context canSetOff) "1137-owner-can-invoke-creditors-setoff-opportunity" = true ∧
    refuted (ownerDefenseRules context { canSetOff with basis := .setoff { counterclaim with counterCreditor := "Andere Person" } })
      "1137-owner-can-invoke-creditors-setoff-opportunity" = true ∧
    refuted (ownerDefenseRules context { canSetOff with basis := .setoff { counterclaim with due := happened 6 21 } })
      "1137-owner-can-invoke-creditors-setoff-opportunity" = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem mortgageRegisterReferralsBindToTheirOwnSubjectAndRegime :
    has (presumptionRules claimScope currentSnapshot (tick site.asOf)) "land-presumption-registered" = true ∧
    has (presumptionRules defenseScope currentSnapshot (tick site.asOf)) "land-presumption-registered" = true ∧
    has (presumptionRules claimScope { currentSnapshot with state := .deleted } (tick site.asOf)) "land-presumption-deleted" = true ∧
    has (presumptionRules claimScope currentSnapshot (tick site.asOf) (some (realSituation, .yes))) "land-presumption-rebutted" = true ∧
    refuted (presumptionRules (securedVariant claimScope) currentSnapshot (tick site.asOf)) "land-presumption-registered" = true ∧
    refuted (presumptionRules pactScope currentSnapshot (tick site.asOf)) "land-presumption-registered" = true ∧
    has (correctionRules defenseScope (.consent defectToCorrect)) "land-correction-consent" = true ∧
    has (correctionRules claimScope (.priorEntry priorEntry)) "land-prior-entry-duty" = true ∧
    has (correctionRules claimScope (.certificate certificateRequest)) "land-certificate-presentation" = true ∧
    has (correctionRules claimScope (.costs costs)) "land-correction-cost-requester" = true ∧
    has (correctionRules claimScope (.limitation (.consent defectToCorrect))) "land-correction-claim-unprescribable" = true ∧
    has (correctionRules claimScope (.objection objectionDossier)) "land-correction-objection-entered" = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2200000 in
theorem timelyOwnerFilingAndTimelyEntryHaveSeparateEffects :
    has (loanObjectionRules loanObjection) "1139-owner-application-is-sufficient-registration-basis" = true ∧
    has (loanObjectionRules loanObjection) "1139-loan-objection-has-equivalent-effect-since-initial-entry" = true ∧
    has (loanObjectionRules lateEntry) "1139-owner-application-is-sufficient-registration-basis" = true ∧
    refuted (loanObjectionRules lateEntry) "1139-loan-objection-has-equivalent-effect-since-initial-entry" = true ∧
    refuted (loanObjectionRules lateFiling) "1139-owner-application-is-sufficient-registration-basis" = true ∧
    refuted (loanObjectionRules { loanObjection with application := { ownerFiling with filedByOwnerAtSubmission := .no } })
      "1139-owner-application-is-sufficient-registration-basis" = true ∧
    openBy (loanObjectionRules { loanObjection with application := { ownerFiling with filedByOwnerAtSubmission := .unknown } })
      "1139-owner-application-is-sufficient-registration-basis" = true ∧
    has (loanObjectionRules ownershipChangedAfterFiling)
      "1139-owner-application-is-sufficient-registration-basis" = true ∧
    has (loanObjectionRules ownershipChangedAfterFiling)
      "1139-loan-objection-has-equivalent-effect-since-initial-entry" = true ∧
    refuted (loanObjectionRules { loanObjection with registerMortgage := (securedVariant claimScope).registerMortgage })
      "1139-owner-application-is-sufficient-registration-basis" = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2200000 in
theorem paperDisclosureAndRetroactiveEntryBlockOnlyTheirReliance :
    has (registerRelianceRules paperCase) "land-public-faith-acquisition" = true ∧
    has (registerRelianceRules (withNote printedMisstatement)) "1140-brief-inaccuracy-blocks-register-reliance" = true ∧
    refuted (registerRelianceRules (withNote printedMisstatement)) "land-public-faith-acquisition" = true ∧
    has (registerRelianceRules (withNote endorsedObjection)) "1140-brief-objection-equivalent-to-register-objection" = true ∧
    refuted (registerRelianceRules (withNote endorsedObjection)) "land-public-faith-acquisition" = true ∧
    has (registerRelianceRules (withNote { endorsedObjection with axis := defenseScope.axis })) "land-public-faith-acquisition" = true ∧
    has (registerRelianceRules (withNote { endorsedObjection with firstApparent := ⟨"Späterer Vermerk", tick (day 3 10), .yes⟩ }))
      "land-public-faith-acquisition" = true ∧
    openBy (registerRelianceRules { paperCase with paper := .letterForm { authenticPaper with reviewedAllRelevant := .no } })
      "land-public-faith-acquisition" = true ∧
    refuted (registerRelianceRules retroCase) "land-public-faith-acquisition" = true ∧
    has (registerRelianceRules noRetroCase) "land-public-faith-acquisition" = true ∧
    refuted (registerRelianceRules generalObjectionCase) "land-public-faith-acquisition" = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem otherRegisterRelianceAndVisibleRestrictionStaySpecific :
    has (registerRelianceRules { paperCase with usedFor := .performance paying }) "land-public-faith-performance" = true ∧
    refuted (registerRelianceRules (withNote printedMisstatement { paperCase with usedFor := .performance paying }))
      "land-public-faith-performance" = true ∧
    has (registerRelianceRules { paperCase with usedFor := .disposition ordinaryDeal }) "land-public-faith-other-disposition" = true ∧
    has (registerRestrictionRules claimScope clericalRestriction (.letterForm authenticPaper)) "land-visible-or-known-restriction" = true ∧
    refuted (registerRelianceRules { paperCase with
      usedFor := .acquisition { paperPurchase with acquired := .landRight site.land.id "Andere Dienstbarkeit" } })
      "land-public-faith-acquisition" = true := by decide

private def demo (id description : String) (findings : List (Branch String)) (issues : List String := []) : PackageCase :=
  { id := "HD-" ++ id, description, findings, asOf := site.asOf.tick?, issues }

def package : Package where
  id := "mortgage-defenses-and-register"
  title := "Einreden und Grundbuchwirkungen der Hypothek (§§ 1137–1140 BGB)"
  cases := [
    demo "1137-DEBTORS-CONTRACTUAL-DEFENSE" "Die persönliche Forderung unterliegt einem rechtlich fortbestehenden Leistungsverweigerungsrecht. Die Eigentümerin macht die Einrede gegen die Hypothek geltend."
      (ownerDefenseRules context personal),
    demo "1137-LIMITED-HEIR-LIABILITY" "Der persönliche Schuldner ist verstorben. Gegen die Hypothek wird nur die beschränkte Haftung seines Erben angeführt."
      (ownerDefenseRules context heir),
    demo "1137-DISTINCT-OWNER-KEEPS-DEFENSE" "Der persönliche Schuldner verzichtet wirksam auf die Einrede. Die Eigentümerin ist eine andere Person."
      (ownerDefenseRules context waived),
    demo "1137-OWNER-AND-DEBTOR-ARE-SAME" "Die Eigentümerin ist selbst persönliche Schuldnerin und erklärt wirksam den Verzicht auf die konkret geprüfte Einrede."
      (ownerDefenseRules ownerIsDebtor ownWaiver),
    demo "1137-OWNER-ACQUIRED-AFTER-WAIVER" "Der persönliche Schuldner hatte das Grundstück selbst, als er auf die Einrede verzichtete. Die heutige Eigentümerin erwarb das Grundstück erst danach."
      (ownerDefenseRules context waivedByOriginalOwner),
    demo "1137-OWNERSHIP-AT-WAIVER-OPEN" "Der Verzicht des persönlichen Schuldners ist belegt. Ob die heutige Eigentümerin zu diesem Zeitpunkt schon Eigentum hatte, bleibt offen."
      (ownerDefenseRules context ownershipWhenWaivedOpen),
    demo "1137-WAIVER-UNKNOWN-INDEPENDENT-OWNER" "Bei unverändert verschiedenen Rollen ist der Verzicht des persönlichen Schuldners unbekannt. Das fortbestehende Leistungsverweigerungsrecht ist im Übrigen festgestellt."
      (ownerDefenseRules context { personal with waiver := {} }),
    demo "1137-PRINCIPAL-LIMITATION-PRESERVES-SECURITY" "Die gesicherte Hauptforderung ist verjährt. Die aufrechterhaltene Hypothek sichert gerade diese Forderung."
      (ownerDefenseRules context limitation),
    demo "1137-RECURRING-INTEREST-LIMITATION" "Die konkret verjährte gesicherte Forderung betrifft eine wiederkehrende Leistung."
      (ownerDefenseRules context recurring),
    demo "1137-OWNER-CREDITOR-PACT" "Die angeführte Einrede stammt aus einem eigenständigen Sicherungsvertrag zwischen Eigentümerin und Gläubiger."
      (ownerDefenseRules context pactDefense ++ presumptionRules pactScope currentSnapshot (tick site.asOf))
      ["Die in § 1157 geregelte Einredenwirkung und ihr Verhältnis zum Erwerber sind eigene Prüfungen."],
    demo "770-ACTUAL-RIGHT-OF-AVOIDANCE" "Der persönliche Schuldner kann das seiner Verbindlichkeit zugrunde liegende Geschäft weiterhin wirksam anfechten."
      (ownerDefenseRules context voidable),
    demo "770-AVOIDANCE-NOT-STILL-AVAILABLE" "Ein Anfechtungsgrund ist denkbar. Das Anfechtungsrecht selbst besteht nach bejahter Vorprüfung nicht mehr."
      (ownerDefenseRules context { voidable with basis := .avoidance ⟨"Darlehensvertrag V", context.debtor, site.securedClaim, .no, .yes⟩ }),
    demo "770-CREDITOR-CAN-SET-OFF" "Die Gegenforderung des persönlichen Schuldners gegen den Gläubiger ist fällig und kann vom Gläubiger rechtlich zur Aufrechnung genutzt werden."
      (ownerDefenseRules context canSetOff),
    demo "770-COUNTERCLAIM-NOT-DUE" "Die Gegenforderung des persönlichen Schuldners gegen den Gläubiger wird erst nach dem Bewertungszeitpunkt fällig."
      (ownerDefenseRules context { canSetOff with basis := .setoff { counterclaim with due := happened 6 21 } }),
    demo "770-FOREIGN-COUNTERCLAIM" "Die angeführte Gegenforderung gehört einer anderen Person als dem persönlichen Schuldner."
      (ownerDefenseRules context { canSetOff with basis := .setoff { counterclaim with counterCreditor := "Andere Person" } }),
    demo "1138-RECORDED-AND-DELETED-PRESUMPTIONS" "Je gesondert geprüft werden die Eintragung der konkret gesicherten Forderungsposition und die Hypothese ihrer anschließenden Löschung."
      (presumptionRules claimScope currentSnapshot (tick site.asOf) ++
        presumptionRules claimScope { currentSnapshot with state := .deleted } (tick site.asOf)),
    demo "1138-REBUTTED-PRESUMPTION" "Der Grundbuchinhalt begründet eine gesetzliche Vermutung. Ein eigenständig belegter tatsächlicher Gegenbefund und genügender Gegenbeweis sind vorhanden."
      (presumptionRules claimScope currentSnapshot (tick site.asOf) (some (realSituation, .yes))),
    demo "1138-NO-REFERRAL-FOR-SECURITY-MORTGAGE" "Das Recht ist als Sicherungshypothek eingeordnet. Der geltend gemachte öffentliche Glaube bezüglich der gesicherten Forderung wird am ausgeschlossenen Verweis geprüft."
      (presumptionRules (securedVariant claimScope) currentSnapshot (tick site.asOf) ++
        registerRelianceRules { bookCase with scope := securedVariant claimScope }),
    demo "1138-GOOD-FAITH-MORTGAGE-CLAIM-AXIS" "Greta erwirbt die Hypothek durch Rechtsgeschäft. Ein konkreter Kenntnis- oder Widerspruchsbefund steht dem Schutz bezüglich der bezeichneten Forderung im Prüfzeitraum nicht entgegen."
      (registerRelianceRules bookCase),
    demo "1138-GOOD-FAITH-OWNER-DEFENSE-AXIS" "Greta erwirbt die Hypothek. Der gesetzlich zugeordnete Buchinhalt und die Kenntnisprüfung betreffen genau die Eigentümereinrede nach § 1137."
      (registerRelianceRules { paperCase with scope := defenseScope }),
    demo "1138-DIFFERENT-RIGHT-SAME-PARCEL" "Die Erwerbsperson erwirbt eine andere Dienstbarkeit auf demselben Grundstück. Der fragliche Buchbefund betrifft nur die Hypothek."
      (registerRelianceRules { paperCase with
        usedFor := .acquisition { paperPurchase with acquired := .landRight site.land.id "Andere Dienstbarkeit" } }),
    demo "1138-OBSERVED-GENERAL-OBJECTION" "Vor Vollendung des Erwerbs ist der allgemeine Widerspruch für genau die gesicherte Forderungsposition wirksam eingetragen."
      (registerRelianceRules generalObjectionCase),
    demo "1138-PERFORMANCE-OR-OTHER-DISPOSITION" "Gesondert geprüft werden die Leistung an den für die Hypothek Eingetragenen und eine andere wirksame Verfügung im Sinne des § 893."
      (registerRelianceRules { paperCase with usedFor := .performance paying } ++
        registerRelianceRules { paperCase with usedFor := .disposition ordinaryDeal }),
    demo "1138-REGISTER-RESTRICTION" "Eine bestimmte personenbezogene Verfügungsbeschränkung des eingetragenen Rechts ist bei Vollendung sichtbar."
      (registerRestrictionRules claimScope clericalRestriction (.letterForm authenticPaper)),
    demo "1138-CORRECTION-FOR-OWNER-DEFENSE" "Der im Umfang der bezeichneten Eigentümereinrede unzutreffende Registerinhalt ist konkret zu berichtigen. Materieller Befund, Beeinträchtigung und notwendige Mitwirkung sind für diese Prüfposition festgestellt."
      (correctionRules defenseScope (.consent defectToCorrect)),
    demo "1138-PRIOR-ENTRY-AND-CERTIFICATE" "Für die Berichtigung der zugeordneten Registerposition sind vorherige Eintragung und Vorlage des Hypothekenbriefs bei der Behörde rechtlich erforderlich."
      (correctionRules claimScope (.priorEntry priorEntry) ++ correctionRules claimScope (.certificate certificateRequest)),
    demo "1138-CORRECTION-COST-AND-LIMITATION" "Die konkrete Berichtigung wird verlangt. Ein anders zuordnendes Kostenrechtsverhältnis fehlt ausdrücklich. Außerdem wird die Verjährbarkeit des Berichtigungsanspruchs geprüft."
      (correctionRules claimScope (.costs costs) ++ correctionRules claimScope (.limitation (.consent defectToCorrect))),
    demo "1138-OBJECTION-UNDER-899" "Ein wirksamer gerichtlicher Beschluss trägt die tatsächlich vollzogene Eintragung eines Widerspruchs für das geprüfte Registerproblem."
      (correctionRules claimScope (.objection objectionDossier)),
    demo "1139-TIMELY-BOTH" "Bei Bestellung der Darlehenshypothek ist die Erteilung des Briefs ausgeschlossen. Die Eigentümerin beantragt rechtzeitig Widerspruch wegen behaupteter unterbliebener Darlehenshingabe. Auch die Eintragung erfolgt innerhalb eines Monats."
      (loanObjectionRules loanObjection),
    demo "1139-TIMELY-APPLICATION-LATE-ENTRY" "Der Eigentümerantrag ist rechtzeitig eingegangen. Der Widerspruch wird erst nach Ablauf des für die Rückwirkung maßgeblichen Monats eingetragen."
      (loanObjectionRules lateEntry),
    demo "1139-LATE-APPLICATION" "Der Eigentümerantrag wird erst an der ersten nicht mehr fristgerechten Tagesgrenze gestellt."
      (loanObjectionRules lateFiling),
    demo "1139-APPLICANT-FORMER-OWNER" "Die im früheren Vorgang bezeichnete Person ist bei Antragstellung nachweislich keine Grundstückseigentümerin mehr."
      (loanObjectionRules { loanObjection with application := { ownerFiling with filedByOwnerAtSubmission := .no } }),
    demo "1139-OWNERSHIP-AFTER-FILING-CHANGED" "Die Antragstellerin war im Februar bei Antragstellung Eigentümerin. Auf die rechtzeitige Widerspruchseintragung folgt ein Eigentümerwechsel bis zur Bewertung im Juni."
      (loanObjectionRules ownershipChangedAfterFiling),
    demo "1139-OWNERSHIP-AT-FILING-OPEN" "Die heute bezeichnete Eigentümerin hat den Antrag gestellt. Ihre Eigentümerstellung am Tag der Antragstellung bleibt offen."
      (loanObjectionRules { loanObjection with application := { ownerFiling with filedByOwnerAtSubmission := .unknown } }),
    demo "1139-CONSTITUTION-LETTER-EXCLUSION-OPEN" "Ob die Brieferteilung gerade bei Bestellung der Darlehenshypothek ausgeschlossen war, ist ungeklärt."
      (loanObjectionRules { loanObjection with bookMortgageAtConstitution := .unknown }),
    demo "1139-RETROACTIVE-OBJECTION-BLOCKS-SAME-CLAIM" "Der tatsächlich erst nach dem Erwerb eingetragene Darlehenswiderspruch liegt innerhalb der Monatsfrist und betrifft genau die erworbene Haftungsposition."
      (registerRelianceRules retroCase),
    demo "1139-LATE-ENTRY-DOES-NOT-REWRITE-PRIOR-TRANSACTION" "Die Eintragung des Widerspruchs erfolgt nach Ablauf der Monatsfrist und nach Vollendung des bezeichneten Erwerbs."
      (registerRelianceRules noRetroCase),
    demo "1140-BODY-DISCLOSES-INACCURACY" "Die geprüfte Unrichtigkeit geht aus dem rechtzeitig vorhandenen Hypothekenbrief selbst hervor. Positive Kenntnis der Unrichtigkeit ist verneint."
      (registerRelianceRules (withNote printedMisstatement)),
    demo "1140-MARKED-OBJECTION-BLOCKS-RELIANCE" "Ein rechtzeitig angebrachter Widerspruch geht aus einem zugeordneten Vermerk auf dem Hypothekenbrief hervor."
      (registerRelianceRules (withNote endorsedObjection)),
    demo "1140-OTHER-ENTRY-OR-LATER-ANNOTATION" "Ein Vermerk betrifft eine andere Einredenposition. In einer zweiten Variante wird der passende Vermerk erst nach Vollendung angebracht."
      (registerRelianceRules (withNote { endorsedObjection with axis := defenseScope.axis }) ++
        registerRelianceRules (withNote { endorsedObjection with firstApparent := ⟨"Späterer Vermerk", tick (day 3 10), .yes⟩ })),
    demo "1140-BRIEF-REVIEW-INCOMPLETE" "Die Notizen des zugeordneten Briefs sind nicht vollständig geprüft. Weitere Einschlägigkeit bleibt offen."
      (registerRelianceRules { paperCase with paper := .letterForm { authenticPaper with reviewedAllRelevant := .no } }),
    demo "1140-BODY-BLOCKS-893-PERFORMANCE" "Die Unrichtigkeit ist aus dem Brief ersichtlich. Die Prüfperson beruft sich für eine Leistung nach § 893 auf die falsche Registerlage."
      (registerRelianceRules (withNote printedMisstatement { paperCase with usedFor := .performance paying }))]

end GermanLegalLean.BGB.MortgageDefensesAndRegister
