import GermanLegalLean.Statutes.BGB.PartnershipChangesAndAssets
import GermanLegalLean.Statutes.BGB.PartnershipExternalRepresentation
import GermanLegalLean.Statutes.BGB.MultipleObligors
import GermanLegalLean.Statutes.BGB.MortgageEstablishmentAndScope

namespace GermanLegalLean.BGB.PartnershipPartnerLiability

open PartnershipFormationAndSeat (Ref Company RegisterReview PublicParticipation Members)
open PartnershipChangesAndAssets (AssetPosition Continuance obligationsSource)
open PartnershipExternalRepresentation (OutwardHistory)
open PaidBusinessManagement (fact gap ordered chronology)
open PerformanceBreach (Occurrence)
open Obligations (Datum)
open MortgageEstablishmentAndScope (Money)

abbrev personalSource := "bgb.721.0.1.partners-personally-liable-as-joint-debtors"
abbrev externalAgreementSource := "bgb.721.0.2.private-exclusion-ineffective-towards-third-parties"
abbrev accessionSource := "bgb.721a.0.1.accession-liability-for-prior-company-debts"
abbrev accessionAgreementSource := "bgb.721a.0.2.agreement-on-accession-ineffective-towards-third-parties"
abbrev defenceSource := "bgb.721b.1.1.partner-may-raise-company-defences-in-same-extent"
abbrev withholdingSource := "bgb.721b.2.1.partner-may-withhold-while-company-gestaltungsrecht-subsists"
abbrev companyTitleSource := "bgb.722.1.1.title-against-company-required-for-enforcement-against-company-assets"
abbrev personalTitleSource := "bgb.722.2.1.company-title-does-not-allow-enforcement-against-personal-assets"

structure HistoricalCoverage where
  firstQualifyingParticipation : Evidence := .unknown
  participationCheckedThrough : Datum Tick := .unknown
  registrationCheckedThrough : Datum Tick := .unknown
  deriving Repr

structure Matter where
  company : Company
  participation : Datum (Option PublicParticipation) := .unknown
  registration : RegisterReview := .unknown
  historicalCoverage : HistoricalCoverage := {}
  deriving Repr

def Matter.ref (m : Matter) : Ref := m.company.formation.ref
def Matter.asOf (m : Matter) : Tick := m.company.formation.asOf

def Matter.outwardHistory (m : Matter) : OutwardHistory :=
  ⟨m.ref,m.participation,m.registration,m.historicalCoverage.firstQualifyingParticipation,
    m.historicalCoverage.participationCheckedThrough,m.historicalCoverage.registrationCheckedThrough⟩

def Matter.hadOutwardExistence (m : Matter) (when : Tick) : Guard :=
  m.outwardHistory.existsBy m.company when

structure ClaimKey where
  company : Ref
  obligation : String
  creditor : String
  scope : String
  deriving BEq, Repr

def ClaimKey.subject (k : ClaimKey) : String :=
  k.company.company ++ " · " ++ k.creditor ++ " · " ++ k.obligation ++ " · " ++ k.scope

structure Debt where
  key : ClaimKey
  createdPosition : AssetPosition
  continuanceAtCreation : Continuance
  deriving Repr

def Debt.created (d : Debt) : Occurrence := d.createdPosition.recognized

def Debt.establishedFor (d : Debt) (m : Matter) (source : String) : Guard := .all [
  let position := d.createdPosition
  .check "Rechtsposition ist mit genau dieser Gesellschaft, Verbindlichkeit und Leistungsreichweite verknüpft"
    (d.key.company == m.ref && position.ref == m.ref && d.key.obligation == position.id &&
      !d.key.obligation.isEmpty && !d.key.scope.isEmpty && !d.created.name.isEmpty),
  m.hadOutwardExistence d.created.atTime,
  (match d.createdPosition.origin with
   | .debtAgainstCompany creditor owed => .all [
     .check "Die Position bezeichnet dieselbe Gläubigerperson in ihrer Rolle als Gesellschaftsgläubiger"
       (creditor == d.key.creditor && !creditor.isEmpty && creditor != m.ref.company),
     fact obligationsSource "Dieser konkret bezeichnete Vorgang begründet rechtlich eine Schuld der Gesellschaft" owed]
   | _ => .bottom),
  d.continuanceAtCreation.operatesAt m.company d.created.atTime,
  d.created.observed m.asOf "Die konkrete Verbindlichkeit der Gesellschaft wurde wirksam begründet" [source,obligationsSource],
  chronology obligationsSource (d.created :: m.outwardHistory.concreteEvents m.company),
  PartnershipFormationAndSeat.followsOrSameEvent obligationsSource "Die Verbindlichkeit begründet eine Rechtsposition der bereits errichteten Gesellschaft"
    m.company.formation.founded d.created d.createdPosition.afterFormationAtSharedMarker,
  (if d.created.name != m.company.formation.founded.name then
      fact obligationsSource "Die konkrete Schuld ist für den geprüften Begründungszeitpunkt mit Eintritt in das Gesellschaftsvermögen festgestellt"
        d.createdPosition.includedBeforeEvaluationAtSharedMarker
    else .top),
  fact obligationsSource "Die konkrete Schuld trifft den selbständigen Rechtsträger" d.createdPosition.actuallyAffectsThisLegalPerson,
  fact obligationsSource "Die konkrete Schuld besteht im bezeichneten Entstehungszeitpunkt" d.createdPosition.remainsAnAssetOrDebtAtEvaluation]

structure Outstanding where
  key : ClaimKey
  assessedAt : Tick
  stillLegallyOwedInThisExtent : Evidence := .unknown
  deriving Repr

def Outstanding.confirmed (o : Outstanding) (d : Debt) (when : Tick) (source : String) : Guard :=
  if o.key != d.key || o.assessedAt != when then
    gap source "Der aktuelle Bestand der Verbindlichkeit ist für genau diese Forderung, Reichweite und Zeit ermittelt"
  else fact source "Die festgestellte Gesellschaftsverbindlichkeit besteht zum Bewertungszeitpunkt im konkret geprüften Umfang fort"
    o.stillLegallyOwedInThisExtent

structure MemberAt where
  company : Ref
  member : String
  atTime : Tick
  actualMembershipAsLegallyAssessed : Evidence := .unknown
  deriving Repr

def MemberAt.encompasses (r : MemberAt) (m : Matter) (person : String) (when : Tick) (source : String) : Guard :=
  if r.company != m.ref || r.member != person || r.atTime != when || person.isEmpty then
    gap source "Mitgliedschaftsbefund betrifft genau diese Person, Gesellschaft und den rechtlich geprüften Zeitpunkt"
  else .all [m.company.formation.existsAt when,
    fact source "Die konkrete Person ist im geprüften Moment in der Rechtsform der Gesellschaft bürgerlichen Rechts als Gesellschafter beteiligt"
      r.actualMembershipAsLegallyAssessed]

def MemberAt.ofRoster (records : Members) (m : Matter) (person : String)
    (legallyTheGbRMembershipRosterAtThisTime : Evidence) : MemberAt :=
  let checked : Guard := .all [records.matches m.company.formation records.atTime personalSource,
    fact personalSource "Die Mitgliederakte erfasst die GbR-Stellung zu diesem Zeitpunkt" legallyTheGbRMembershipRosterAtThisTime]
  let e := if checked.established then if records.people.contains person then .yes else .no
    else if checked.gaps.any (·.evidence == .disputed) then .disputed else .unknown
  ⟨records.ref,person,records.atTime,e⟩

structure Accession where
  company : Ref
  entrant : String
  joined : Occurrence
  operativeMembershipAccession : Evidence := .unknown
  stateImmediatelyBefore : MemberAt
  stateOnAccession : MemberAt
  existingCompanyImmediatelyBeforeAccession : Evidence := .unknown
  earlierDebtAtSharedTime : Evidence := .unknown
  deriving Repr

def Accession.established (a : Accession) (m : Matter) (person : String) : Guard :=
  let s := accessionSource
  .all [.check "Wirklicher Eintrittsvorgang, Gesellschafter und Gesellschaft sind genau bezeichnet"
          (a.company == m.ref && a.entrant == person && !person.isEmpty && !a.joined.name.isEmpty),
    a.joined.observed m.asOf "Tatsächliche Vornahme des konkreten Beitritts" [s],
    chronology s [m.company.formation.founded,a.joined],
    fact s "Die betreffende Gesellschaft bestand rechtlich bereits unmittelbar vor diesem Beitritt"
      a.existingCompanyImmediatelyBeforeAccession,
    fact s "Im bezeichneten Vorgang ist die rechtliche Mitgliedschaft dieser Person tatsächlich entstanden"
      a.operativeMembershipAccession,
    .check "Akte vor dem gesondert geprüften Eintritt stammt aus dem rechtlich vorausgehenden Zeitpunkt"
      (a.stateImmediatelyBefore.atTime < a.joined.atTime),
    .deny (a.stateImmediatelyBefore.encompasses m person a.stateImmediatelyBefore.atTime s),
    a.stateOnAccession.encompasses m person a.joined.atTime s]

inductive Route where
  | existingMember (atCreation : MemberAt)
  | entrant (acc : Accession)
  deriving Repr

def Route.source : Route → String
  | .existingMember _ => personalSource
  | .entrant _ => accessionSource

def Route.agreementSource : Route → String
  | .existingMember _ => externalAgreementSource
  | .entrant _ => accessionAgreementSource

def Route.events : Route → List Occurrence
  | .existingMember _ => []
  | .entrant a => [a.joined]

structure CreditorAgreement where
  key : ClaimKey
  partner : String
  agreement : Occurrence
  assessedAt : Tick
  creditorDirectlyBoundForPreciselyThisClaim : Evidence := .unknown
  thisExactExtentRemainsPersonallyOwed : Evidence := .unknown
  deriving Repr

inductive ExtentBasis where
  | statutory (noApplicableCreditorAgreement : Evidence)
  | creditorAgreement (agreement : CreditorAgreement)
  | unknown | disputed
  deriving Repr

structure Exposure where
  debt : Debt
  party : String
  current : MemberAt
  route : Route
  outstanding : Outstanding
  extentBasis : ExtentBasis := .unknown
  deriving Repr

def Exposure.personallyWithin (e : Exposure) (m : Matter) (when : Tick) : Guard :=
  let s := e.route.source
  .all [e.debt.establishedFor m s,
    .check "Die konkret geltend gemachte persönliche Haftung betrifft eine von Gläubiger und Gesellschaft verschiedene Person"
      (!e.party.isEmpty && e.party != e.debt.key.creditor && e.party != m.ref.company),
    e.current.encompasses m e.party when s,
    match e.route with
    | .existingMember asBefore => asBefore.encompasses m e.party e.debt.created.atTime s
    | .entrant entry => .all [entry.established m e.party,
      entry.joined.observed when "Beitritt des in Anspruch genommenen Gesellschafters ist spätestens bei Bewertung wirksam" [s],
      ordered s "Die konkrete Verbindlichkeit war bereits vor dem Beitritt begründet"
        e.debt.created entry.joined entry.earlierDebtAtSharedTime]]

def Exposure.statutoryOutstanding (e : Exposure) (m : Matter) (when : Tick) : Guard :=
  .all [e.personallyWithin m when,e.outstanding.confirmed e.debt when e.route.source]

def Exposure.extentAfterCreditorAgreement (e : Exposure) (when : Tick) : Guard :=
  let s := e.route.agreementSource
  match e.extentBasis with
  | .statutory excluded => fact s "Eine diesen konkreten Haftungsumfang wirksam bestimmende Abrede mit dem Gläubiger ist nach Prüfung ausgeschlossen" excluded
  | .creditorAgreement a =>
    if a.key != e.debt.key || a.partner != e.party || a.assessedAt != when then
      gap s "Vereinbarung mit dem Gläubiger ist genau dieser Person, Forderung, Leistungsumfang und Zeit zugeordnet"
    else .all [
      a.agreement.observed when "Die im Außenverhältnis bezeichnete Vereinbarung wurde tatsächlich getroffen" [s],
      chronology s (e.debt.created :: a.agreement :: e.route.events),
      fact s "Dieser Gläubiger ist durch die Vereinbarung für diese konkrete Forderung und in diesem Umfang rechtlich gebunden"
        a.creditorDirectlyBoundForPreciselyThisClaim,
      fact s "Der hier geprüfte Umfang wird auch nach Anwendung der konkreten Außenvereinbarung persönlich geschuldet"
        a.thisExactExtentRemainsPersonallyOwed]
  | .unknown => gap s "Mögliche wirksame Begrenzung im Verhältnis zum konkret bezeichneten Gläubiger ist zu ermitteln"
  | .disputed => fact s "Konkrete Vereinbarung im Außenverhältnis und ihre Reichweite sind streitig" .disputed

def Exposure.at (e : Exposure) (m : Matter) (when : Tick) : Guard :=
  .all [e.statutoryOutstanding m when,e.extentAfterCreditorAgreement when]

private def emit (id subject text : String) (refs : List String) (g : Guard) (when : Tick) : Branch String :=
  ⟨id,refs.eraseDups,subject,text,g,if g.established then some when else none⟩

def Exposure.finding (e : Exposure) (m : Matter) (when : Tick) : Branch String :=
  let entering := match e.route with | .entrant _ => true | _ => false
  emit (if entering then "721a-remaining-liability-of-an-actual-entrant" else "721-personal-joint-liability-for-the-exact-company-debt")
    (e.debt.key.subject ++ " · " ++ e.party)
    (if entering then
       "Die wirksam eingetretene Person haftet für die konkret vor ihrem Beitritt begründete Gesellschaftsverbindlichkeit persönlich wie die anderen Gesellschafter."
     else "Der Gesellschafter haftet dem genau bezeichneten Gläubiger für die konkrete Gesellschaftsverbindlichkeit als Gesamtschuldner persönlich.")
    ([e.route.source,MultipleObligors.definitionSource] ++ if entering then [personalSource] else [])
    (e.at m when) when

def Exposure.statutoryFinding (e : Exposure) (m : Matter) (when : Tick) : Branch String :=
  emit "721-statutory-personal-liability-before-review-of-external-agreements"
    (e.debt.key.subject ++ " · " ++ e.party)
    "Die konkret bezeichnete persönliche Haftung besteht dem gesetzlichen Ausgangspunkt nach. Dazu wird der konkrete Umfang möglicher Vereinbarungen im Außenverhältnis eigenständig geprüft."
    [e.route.source] (e.statutoryOutstanding m when) when

structure PrivateExclusion where
  key : ClaimKey
  party : String
  clauseId : String
  excludesOrLimitsExternalLiability : Evidence := .unknown
  creditorIsThirdPartyToTheClause : Evidence := .unknown
  deriving Repr

def PrivateExclusion.ineffectiveFor (p : PrivateExclusion) (e : Exposure) (m : Matter) (when : Tick) : Guard :=
  let s := e.route.agreementSource
  .all [e.statutoryOutstanding m when,
    .check "Vereinbarung betrifft genau dieselbe Person, Verbindlichkeit und haftungsrechtliche Reichweite"
      (p.key == e.debt.key && p.party == e.party && !p.clauseId.isEmpty),
    fact s "Die konkret bezeichnete Vereinbarung soll dem Gläubiger gegenüber die persönliche Haftung beschränken"
      p.excludesOrLimitsExternalLiability,
    fact s "Der konkrete Gläubiger steht gegenüber dieser Vereinbarung in der Rolle eines Dritten"
      p.creditorIsThirdPartyToTheClause]

def PrivateExclusion.finding (p : PrivateExclusion) (e : Exposure) (m : Matter) (when : Tick) : Branch String :=
  emit "721-agreed-exclusion-does-not-bind-the-identified-third-party"
    (p.key.subject ++ " · " ++ e.party ++ " · " ++ p.clauseId)
    "Der konkret bezeichnete vereinbarte Haftungsausschluss steht dem Anspruch dieses Dritten gegen den Gesellschafter nicht entgegen."
    [e.route.agreementSource] (p.ineffectiveFor e m when) when

structure JointAccount where
  debt : Debt
  positions : List Exposure
  checkedAt : Tick
  completeForTheseObligors : Evidence := .unknown
  deriving Repr

def JointAccount.verified (j : JointAccount) (m : Matter) : Guard :=
  let parties := j.positions.map (·.party)
  .all [.check "Gemeinsame Leistung und mindestens zwei verschiedene persönlich verpflichtete Personen sind bestimmt"
          (parties.length ≥ 2 && PartnershipFormationAndSeat.distinctPeople parties &&
            j.positions.all (fun e => e.debt.key == j.debt.key && e.debt.created.name == j.debt.created.name &&
              e.debt.created.atTime == j.debt.created.atTime)),
    j.debt.establishedFor m personalSource,.all (j.positions.map (·.personallyWithin m j.checkedAt))]

def JointAccount.jointDebt (j : JointAccount) (m : Matter) : Option MultipleObligors.JointDebt :=
  if (j.verified m).established then
    some ⟨j.debt.key.obligation,j.debt.key.creditor,j.positions.map (·.party),
      j.debt.key.scope,j.debt.created,j.checkedAt,.yes,j.completeForTheseObligors,.yes,.yes⟩
  else none

structure AccountingPayment where
  key : ClaimKey
  transaction : MultipleObligors.Satisfaction
  debtorAtLegalEvent : MemberAt
  deriving Repr

def AccountingPayment.applied (p : AccountingPayment) (j : JointAccount) (m : Matter) (currency : String) : Guard :=
  let s := MultipleObligors.performanceSource
  let payment := p.transaction
  .all [.check "Die Tilgung ist dieser Gesellschaftsverbindlichkeit und ihrer genauen Beitragsreichweite zugeordnet"
          (p.key == j.debt.key),
    (j.jointDebt m).elim (gap s "Gesamtschuldner der Gesellschaftsverbindlichkeit sind nach den §§ 721 und 721a für die Zahlung bestimmt")
      (fun joint => payment.qualified joint j.checkedAt),
    p.debtorAtLegalEvent.encompasses m payment.payingDebtor payment.event.atTime s,
    (match payment.scopeOfDischarge with
     | .whole => .top
     | .part q unit => .check "Der Teilbetrag ist positiv und in der für diese Leistung bezeichneten Rechnungseinheit erfasst"
         (q > 0 && unit == currency)
     | .unknown => gap s "Wirkungsumfang der Tilgung für die gemeinsame Leistung ist ermittelt"
     | .disputed => fact s "Wirkungsumfang der Tilgung für die gemeinsame Leistung ist streitig" .disputed),
    chronology s [j.debt.created,payment.event]]

structure BalanceReview where
  joint : JointAccount
  principal : Money
  payments : List AccountingPayment
  originalAmountForExactlyThisClaim : Evidence := .unknown
  paymentsThroughThisTimeCompletelyExamined : Evidence := .unknown
  deriving Repr

def BalanceReview.partAmounts (b : BalanceReview) : List Nat :=
  b.payments.filterMap fun p =>
    match p.transaction.scopeOfDischarge with
    | .part quantity _ => some quantity
    | _ => none

def AccountingPayment.isWhole (p : AccountingPayment) : Bool :=
  match p.transaction.scopeOfDischarge with | .whole => true | _ => false

def BalanceReview.totalSettlement (b : BalanceReview) : Nat :=
  if b.payments.any (·.isWhole) then b.principal.units else b.partAmounts.sum

def BalanceReview.coherentWholeSettlement (b : BalanceReview) : Guard :=
  let s := MultipleObligors.performanceSource
  match b.payments.filter (·.isWhole) with
  | [] => .top
  | [final] =>
    if b.partAmounts.sum ≥ b.principal.units then
      fact s "Eine eigenständige Volltilgung steht einer bereits vollständig verbuchten Teiltilgung entgegen" .disputed
    else .all ((b.payments.filter (fun p => !p.isWhole)).map fun prior =>
      match prior.transaction.legalEffectAt.value?,final.transaction.legalEffectAt.value? with
      | some first,some last =>
        if first == last then gap s "Die Reihenfolge von Teiltilgung und abschließender Gesamttilgung bei gleicher Zeitmarke ist geklärt"
        else if first < last then .top
        else fact s "Eine belegt wirksame Teiltilgung wurde erst nach der Volltilgung derselben Schuld verbucht" .disputed
      | _,_ => gap s "Rechtlicher Wirkungsbeginn von Teiltilgung und Volltilgung ist geklärt")
  | _ => fact s "Dieselbe Gesellschaftsschuld kann innerhalb derselben vollständigen Rechnung nur einmal vollständig getilgt werden" .disputed

def BalanceReview.matchesOutstanding (b : BalanceReview) : Guard :=
  let s := MultipleObligors.performanceSource
  let exhausted := b.totalSettlement == b.principal.units
  let contradictory := b.joint.positions.any fun p =>
    p.outstanding.key == b.joint.debt.key && p.outstanding.assessedAt == b.joint.checkedAt &&
      p.outstanding.stillLegallyOwedInThisExtent == (if exhausted then .yes else .no)
  if contradictory then fact s
    "Bestätigte Bestandsakte und vollständige Tilgungsrechnung widersprechen sich für dieselbe Forderung und Zeit" .disputed
  else .top

def BalanceReview.accounted (b : BalanceReview) (m : Matter) : Guard :=
  let s := MultipleObligors.performanceSource
  let tx := b.payments.map (·.transaction)
  .all [b.joint.verified m,
    .check "Bestimmter ursprünglicher Forderungsbetrag und Rechnungseinheit sind positiv belegt"
      b.principal.positive,
    fact s "Ausgangsbetrag ist für genau diese Gesellschaftsverbindlichkeit geprüft" b.originalAmountForExactlyThisClaim,
    fact s "Alle bis zum maßgeblichen Zeitpunkt wirksamen Tilgungen sind für die beurteilte gemeinsame Forderung erfasst"
      b.paymentsThroughThisTimeCompletelyExamined,
    (if (tx.map (·.id)).eraseDups.length == tx.length &&
         (tx.map (·.event.name)).eraseDups.length == tx.length then .top
     else fact s "Ein bestätigter Tilgungsvorgang ist in der Rechnung mehrfach erfasst" .disputed),
    .all (b.payments.map (·.applied b.joint m b.principal.currencyUnit)),
    (if b.partAmounts.sum ≤ b.principal.units then .top
     else fact s "Bestätigte Teiltilgungen überschreiten in der Rechnung die gemeinsame Ausgangsschuld" .disputed),
    b.coherentWholeSettlement,b.matchesOutstanding]

def BalanceReview.remaining (b : BalanceReview) (m : Matter) : Option Money :=
  if (b.accounted m).established then
    some ⟨b.principal.units - b.totalSettlement,b.principal.currencyUnit⟩
  else none

def BalanceReview.finding (b : BalanceReview) (m : Matter) : Branch String :=
  let g := b.accounted m
  let message := match b.remaining m with
    | some rest => s!"Für die geprüfte gemeinsame Leistung verbleiben insgesamt {rest.units} {rest.currencyUnit}. Der Gläubiger kann den Rest insgesamt nur einmal erhalten."
    | none => "Die Tilgungsrechnung für die konkret gemeinsam geschuldete Leistung bleibt im bezeichneten Ausschnitt zu prüfen."
  emit "721-computed-remaining-joint-debt" b.joint.debt.key.subject message
    [personalSource,MultipleObligors.definitionSource,MultipleObligors.performanceSource] g b.joint.checkedAt

structure Demand where
  debt : ClaimKey
  requestedFrom : String
  invocation : Occurrence
  evaluatesAt : Tick
  actuallyClaimsThisExactLiability : Evidence := .unknown
  deriving Repr

def Demand.authorizedContext (d : Demand) (e : Exposure) (m : Matter) (source : String) : Guard := .all [
  .check "Konkrete Inanspruchnahme betrifft denselben Anspruch und die persönlich haftende Person"
    (d.debt == e.debt.key && d.requestedFrom == e.party && !d.invocation.name.isEmpty && d.evaluatesAt ≤ m.asOf),
  e.personallyWithin m d.evaluatesAt,
  chronology source (e.debt.created :: d.invocation :: e.route.events),
  ordered source "Inanspruchnahme betrifft die bereits zuvor entstandene Verbindlichkeit" e.debt.created d.invocation .unknown,
  d.invocation.observed d.evaluatesAt "Tatsächlich dokumentierte Inanspruchnahme der bezeichneten Person" [source],
  fact source "Der Gläubiger nimmt im nachgewiesenen Umfang gerade diese Person für die Gesellschaftsverbindlichkeit in Anspruch"
    d.actuallyClaimsThisExactLiability]

inductive DefenceKind where
  | objection | defence | unknown | disputed
  deriving BEq, Repr

structure CompanyDefence where
  claim : ClaimKey
  id : String
  person : String
  assessedAt : Tick
  kind : DefenceKind
  independentOfThatPersonsPrivateStatus : Evidence := .unknown
  companyMayRaiseItInThisExtent : Evidence := .unknown
  deriving Repr

def CompanyDefence.usable (x : CompanyDefence) (d : Demand) (e : Exposure) (m : Matter) : Guard :=
  let s := defenceSource
  .all [d.authorizedContext e m s,
    .check "Einwendung oder Einrede ist an konkrete Inanspruchnahme, Anspruchsausschnitt und Zeit gebunden"
      (x.claim == d.debt && x.person == d.requestedFrom && x.assessedAt == d.evaluatesAt && !x.id.isEmpty),
    (match x.kind with
     | .objection | .defence => .top
     | .unknown => gap s "Rechtliche Einordnung als Einwendung oder Einrede ist ermittelt"
     | .disputed => fact s "Rechtliche Einordnung der Abwehrposition ist streitig" .disputed),
    fact s "Die Abwehrposition beruht im genau bezeichneten Umfang auf einem von der Person des Gesellschafters unabhängigen Grund"
      x.independentOfThatPersonsPrivateStatus,
    fact s "Der Gesellschaft steht dieselbe Abwehrposition im beurteilten Anspruchs- und Zeitumfang zu"
      x.companyMayRaiseItInThisExtent]

def CompanyDefence.finding (x : CompanyDefence) (d : Demand) (e : Exposure) (m : Matter) : Branch String :=
  emit "721b-partner-can-raise-the-exact-company-defence" (d.debt.subject ++ " · " ++ d.requestedFrom ++ " · " ++ x.id)
    "Der in Anspruch genommene Gesellschafter kann die der Gesellschaft in demselben Umfang zustehende Abwehrposition geltend machen."
    [defenceSource,e.route.source] (x.usable d e m) d.evaluatesAt

inductive CompanyPowerKind where
  | avoidance | setOff | other (title : String) (companyCouldWithholdAfterExercise : Evidence)
  | unknown | disputed
  deriving Repr

structure CompanyPower where
  claim : ClaimKey
  rightId : String
  holder : Ref
  assessedAt : Tick
  kind : CompanyPowerKind
  stillExistsInAnsehungOfThisExactDebt : Evidence := .unknown
  deriving Repr

def CompanyPower.partnerMayWithhold (x : CompanyPower) (d : Demand) (e : Exposure) (m : Matter) : Guard :=
  let s := withholdingSource
  .all [d.authorizedContext e m s,
    .check "Gestaltungsrecht wird von derselben Gesellschaft für dieselbe Verbindlichkeit im fraglichen Zeitpunkt geprüft"
      (x.claim == d.debt && x.holder == m.ref && x.assessedAt == d.evaluatesAt && !x.rightId.isEmpty),
    fact s "Das konkret zugeordnete Gestaltungsrecht steht der Gesellschaft zu diesem Zeitpunkt tatsächlich noch zu"
      x.stillExistsInAnsehungOfThisExactDebt,
    match x.kind with
    | .avoidance | .setOff => .top
    | .other name allowsRefusal => .all [
      .check "Sonstiges Gestaltungsrecht ist bestimmt" !name.isEmpty,
      fact s "Die Ausübung gerade dieses Rechts würde die Gesellschaft für den geprüften Anspruch zur Leistungsverweigerung berechtigen"
        allowsRefusal]
    | .unknown => gap s "Maßgebliches Gestaltungsrecht wurde eingeordnet"
    | .disputed => fact s "Einordnung des maßgeblichen Gestaltungsrechts ist streitig" .disputed]

def CompanyPower.finding (x : CompanyPower) (d : Demand) (e : Exposure) (m : Matter) : Branch String :=
  emit "721b-partner-may-withhold-while-the-companys-power-still-exists"
    (d.debt.subject ++ " · " ++ d.requestedFrom ++ " · " ++ x.rightId)
    "Der Gesellschafter darf die Befriedigung in diesem Umfang verweigern, solange das ausgewertete Gestaltungsrecht der Gesellschaft noch zusteht."
    [withholdingSource,e.route.source] (x.partnerMayWithhold d e m) d.evaluatesAt

inductive PropertyOwner where
  | company (ref : Ref)
  | partner (ref : Ref) (person : String)
  | unknown | disputed
  deriving BEq, Repr

def PropertyOwner.description : PropertyOwner → String
  | .company ref => ref.company
  | .partner _ person => person
  | .unknown => "Vermögenszuordnung offen"
  | .disputed => "Vermögenszuordnung streitig"

structure Title where
  claim : ClaimKey
  document : String
  directedAgainst : PropertyOwner
  occurred : Occurrence
  enforceableAtEvaluation : Evidence := .unknown
  deriving Repr

structure EnforcementQuestion where
  claim : ClaimKey
  target : PropertyOwner
  asset : String
  evaluatedAt : Tick
  ownershipForThisTarget : Evidence := .unknown
  attempted : Datum (Option Title) := .unknown
  deriving Repr

def EnforcementQuestion.sameClaim (q : EnforcementQuestion) (title : Title) (m : Matter)
    (source : String) : Guard := .all [
  .check "Der titulierte Anspruch und sein Umfang betreffen genau die geprüfte Gesellschaftsverbindlichkeit"
    (q.claim.company == m.ref && title.claim == q.claim && !title.document.isEmpty && !title.occurred.name.isEmpty),
  .check "Frage ist im Bewertungszeitraum der konkreten Gesellschaft und für das bezeichnete Vermögensstück gestellt"
    (q.evaluatedAt ≤ m.asOf && !q.asset.isEmpty),
  title.occurred.observed q.evaluatedAt "Der konkret vorgelegte Titel ist entstanden" [source],
  fact source "Das bezeichnete Vermögensstück ist dem ausgewerteten Vollstreckungsziel rechtlich zugeordnet" q.ownershipForThisTarget]

def EnforcementQuestion.companyTitleRequirementMet (q : EnforcementQuestion) (m : Matter) : Guard :=
  let s := companyTitleSource
  .all [match q.target with
    | .company ref => .check "Vollstreckungsziel ist das Vermögen genau dieser Gesellschaft" (ref == m.ref)
    | .unknown => gap s "Der Rechtsträger des Vollstreckungsziels ist festgestellt"
    | .disputed => fact s "Zuordnung des zu vollstreckenden Vermögens ist streitig" .disputed
    | .partner .. => .bottom,
   q.attempted.checked "Für diese Vollstreckung konkret vorgelegter Titel" [s] fun filed =>
     filed.elim .bottom fun t => .all [q.sameClaim t m s,
       fact s "Der Titel ist für den konkret erfassten Anspruch vollstreckbar" t.enforceableAtEvaluation,
       match t.directedAgainst with
       | .company ref => .check "Der Titel richtet sich gegen diese Gesellschaft" (ref == m.ref)
       | .unknown => gap s "Im Titel bezeichnete verpflichtete Person ist ermittelt"
       | .disputed => fact s "Im Titel bezeichnete verpflichtete Person ist streitig" .disputed
       | .partner .. => .bottom]]

def EnforcementQuestion.companyTitleCannotReachPartner (q : EnforcementQuestion) (m : Matter) :
    Guard :=
  let s := personalTitleSource
  .all [match q.target with
    | .partner ref person =>
      .check "Vollstreckungsziel ist ein bestimmter Gesellschafter und sein persönlich zugeordnetes Vermögen"
        (ref == m.ref && !person.isEmpty && person != m.ref.company)
    | .unknown => gap s "Die konkret angesprochene Person des Vollstreckungsziels ist identifiziert"
    | .disputed => fact s "Persönliche Zuordnung des Vollstreckungsziels ist streitig" .disputed
    | .company _ => .bottom,
   q.attempted.checked "Für die Frage der persönlichen Vollstreckung konkret vorgelegter Titel" [s] fun filed =>
     filed.elim .bottom fun t => .all [q.sameClaim t m s,
       match t.directedAgainst with
       | .company ref => .check "Der vorgelegte Titel richtet sich gegen genau diese Gesellschaft" (ref == m.ref)
       | .unknown => gap s "Im genau bezeichneten Titel angegebener Schuldner ist ermittelt"
       | .disputed => fact s "Im Titel angegebener Schuldner ist streitig" .disputed
       | .partner .. => .bottom]]

def EnforcementQuestion.findings (q : EnforcementQuestion) (m : Matter) : List (Branch String) :=
  let subject := q.claim.subject ++ " · " ++ q.asset ++ " · " ++ q.target.description
  [emit "722-company-title-requirement-for-company-assets" subject
    "Für die Zwangsvollstreckung in das Gesellschaftsvermögen ist das Titelerfordernis nach § 722 Abs. 1 erfüllt."
    [companyTitleSource] (q.companyTitleRequirementMet m) q.evaluatedAt,
   emit "722-company-title-cannot-support-enforcement-against-the-individual-partner" subject
    "Aus dem vorgelegten Titel gegen die Gesellschaft findet gegen diesen Gesellschafter keine Zwangsvollstreckung statt."
    [personalTitleSource] (q.companyTitleCannotReachPartner m) q.evaluatedAt]

theorem JointAccount.generatedViewRequiresLegallyEstablishedJointAccount (j : JointAccount) (m : Matter)
    (model : MultipleObligors.JointDebt) (checked : j.jointDebt m = some model) :
    (j.verified m).Holds true := by
  have proof : (j.verified m).established = true := by
    cases verified : (j.verified m).established with
    | false => simp [JointAccount.jointDebt,verified] at checked
    | true => rfl
  exact (Guard.established_iff _ _).mp proof

end GermanLegalLean.BGB.PartnershipPartnerLiability
