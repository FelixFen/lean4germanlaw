import GermanLegalLean.Statutes.BGB.PartnershipManagement
import GermanLegalLean.Statutes.BGB.ReimbursementAndRemoval

namespace GermanLegalLean.BGB.PartnershipManagementReimbursement

open PartnershipFormationAndSeat
open PaidBusinessManagement (fact gap chronology ordered)
open PerformanceBreach (Occurrence)
open Obligations (Datum)

abbrev expenseSource := "bgb.716.1.1.reimbursement-of-reasonably-necessary-management-expenses"
abbrev lossSource := "bgb.716.1.1.compensation-for-direct-management-losses"
abbrev advanceSource := "bgb.716.2.1.requested-advance-of-necessary-expenses"
abbrev surrenderSource := "bgb.716.3.1.manager-must-surrender-what-is-obtained-from-management"
abbrev selfUseInterestSource := "bgb.716.4.1.interest-from-private-use-of-money-due-to-be-surrendered"
abbrev expenseInterestSource := "bgb.716.4.2.interest-on-recoverable-expenses"
abbrev lossInterestSource := "bgb.716.4.2.interest-on-recoverable-losses"

inductive Relationship where
  | toCapableSociety
  | internalMembers (debtorOrRecipient : String) (legallyAssignedInInternalRelationship : Evidence)
  | unknown | disputed
  deriving Repr

def Relationship.withCounterparty (r : Relationship) (c : Company) (atTime : Tick) (source : String)
    (next : String → Guard) : Guard :=
  match r with
  | .toCapableSociety => .all [c.canHoldRightsAndDebts atTime,next c.formation.ref.company]
  | .internalMembers who allocated => .all [c.internalOnly atTime,
    .check "Die konkrete Person im Innenverhältnis ist als Rechtsträger bestimmt" !who.isEmpty,
    fact source "Rechte oder Pflichten sind bei entsprechender Anwendung nach § 740 Abs. 2 konkret dieser Person im Innenverhältnis zugeordnet"
      allocated,next who]
  | .unknown => gap source "Gesellschaft als eigener Rechtsträger oder gesonderte Rechtszuordnung im reinen Innenverhältnis"
  | .disputed => fact source "Anspruchsbeziehung im konkreten Gesellschaftsverhältnis ist streitig" .disputed

structure Service where
  ref : Ref
  matter : String
  agent : String
  members : Members
  atTime : Tick
  scope : Relationship
  legallyManagementForThisCompany : Evidence := .unknown
  firstActualActivity : Datum Occurrence := .unknown
  activityBeforeFormationLegallyAssumedByThisSociety : Evidence := .unknown
  deriving Repr

def Service.activityBy (s : Service) (c : Company) (event : Occurrence) (source : String) (shared : Evidence) : Guard :=
  s.firstActualActivity.checked "Tatsächlich aufgenommene Tätigkeit in genau der bezeichneten Geschäftsbesorgung" [source] fun started => .all [
    .check "Aufnahme der konkreten Geschäftsbesorgung wird durch einen eindeutigen Wirklichkeitsbeleg getragen" !started.name.isEmpty,
    started.observed c.formation.asOf "Tatsächlich für dieses Geschäft aufgenommene Tätigkeit ist nachgewiesen" [source],
    chronology source [c.formation.founded,started,event],
    (if started.atTime < c.formation.founded.atTime then
      fact source "Die vorher aufgenommene Tätigkeit wurde dieser Gesellschaft bei ihrer späteren Entstehung rechtlich wirksam zugeordnet"
        s.activityBeforeFormationLegallyAssumedByThisSociety else .top),
    followsOrSameEvent source "Das konkrete Folgeereignis ist der bereits aufgenommenen Geschäftsbesorgung zeitlich zugeordnet" started event shared]

def Service.scopeAt (s : Service) (c : Company) (source : String) (answer : String → Guard) : Guard := .all [
  s.members.matches c.formation s.atTime source,
  .check "Konkret handelnde Person, Vorgang und Gesellschaft sind eindeutig zugeordnet"
    (s.ref == c.formation.ref && s.members.people.contains s.agent && !s.matter.isEmpty),
  fact source "Konkrete Geschäftsbesorgung oder ihr vorbereitender Aufwand erfolgt rechtlich für diese Gesellschaft"
    s.legallyManagementForThisCompany,
  s.scope.withCounterparty c s.atTime source fun counterparty => .all [
    .check "Das Anspruchsverhältnis unterscheidet das konkret handelnde Mitglied und die Gegenpartei" (s.agent != counterparty),
    answer counterparty]]

structure Expense where
  ref : Ref
  matter : String
  claim : String
  advancedBy : String
  actuallySpent : Occurrence
  expendedForThisSpecificService : Evidence := .unknown
  reasonablyThoughtNecessaryInCircumstances : Evidence := .unknown
  securedAmountCents : Datum Nat := .unknown
  earlierOutlayLegallyAssumedBySameSociety : Evidence := .unknown
  deriving Repr

def Expense.eligible (e : Expense) (s : Service) (c : Company) : Guard := .all [
  s.scopeAt c expenseSource (fun _ => .top),
  .check "Tatsächliche Aufwendung ist dem konkreten Mitglied und dieser Geschäftsbesorgung zugeordnet"
    (e.ref == s.ref && e.matter == s.matter && e.advancedBy == s.agent && !e.claim.isEmpty && !e.actuallySpent.name.isEmpty),
  e.actuallySpent.observed c.formation.asOf "Die Aufwendung ist tatsächlich aus dem Vermögen des handelnden Gesellschafters gemacht" [expenseSource],
  chronology expenseSource [c.formation.founded,e.actuallySpent],
  (if e.actuallySpent.atTime < c.formation.founded.atTime then
    fact expenseSource "Vor Gründung getätigte Aufwendung ist im konkreten Fall der späteren Gesellschaft rechtlich zugeordnet worden"
      e.earlierOutlayLegallyAssumedBySameSociety else .top),
  fact expenseSource "Gerade diese tatsächliche Aufwendung ist für diesen Gesellschaftszweck erfolgt" e.expendedForThisSpecificService,
  fact expenseSource "Der Gesellschafter durfte genau diese Aufwendung nach den Umständen für erforderlich halten"
    e.reasonablyThoughtNecessaryInCircumstances,
  match e.securedAmountCents with
  | .found 0 => fact expenseSource "Positiv behauptete Aufwendung widerspricht dem konkret für sie festgestellten Nullbetrag" .disputed
  | .disputed => fact expenseSource "Umfang des konkret für diese Aufwendung aufgewendeten Betrags ist streitig" .disputed
  | _ => .top]

def Expense.reimbursableAmount (e : Expense) (s : Service) (c : Company) (next : Nat → Guard) : Guard := .all [e.eligible s c,
  e.securedAmountCents.checked "Rechtlich der Aufwendung zugeordnete Höhe in Euro-Cent" [expenseSource] fun amount =>
    .all [.check "Konkret aufgewendeter Betrag ist positiv" (0 < amount),next amount]]

structure ExpenseDebt where
  expenseId : String
  ref : Ref
  matter : String
  debt : ReimbursementAndRemoval.OutstandingDebt
  reasonablyThoughtRequiredToIncurThisDebt : Evidence := .unknown
  deriving Repr

def ExpenseDebt.releaseOwed (e : ExpenseDebt) (s : Service) (c : Company) : Guard := .all [
  .check "Verbindlichkeit ist gerade der maßgeblichen Geschäftsbesorgung zugeordnet"
    (e.ref == s.ref && e.matter == s.matter && !e.expenseId.isEmpty),
  chronology expenseSource [c.formation.founded,e.debt.assumption],
  fact expenseSource "Gesellschafter durfte das Eingehen genau dieser Verbindlichkeit für die Geschäftsbesorgung für erforderlich halten"
    e.reasonablyThoughtRequiredToIncurThisDebt,
  s.scopeAt c expenseSource fun debtor =>
    let release : ReimbursementAndRemoval.ReleaseCase :=
      ⟨⟨e.expenseId,s.agent,debtor,s.matter⟩,c.formation.asOf,c.formation.lawApplies,.yes,e.debt,{}⟩
    release.release]

structure Loss where
  ref : Ref
  matter : String
  claim : String
  sufferedBy : String
  suffered : Occurrence
  directLossFromThisManagement : Evidence := .unknown
  causedAsImmediateConsequence : Evidence := .unknown
  measuredCents : Datum Nat := .unknown
  activityAlreadyBegunAtEqualMarker : Evidence := .unknown
  earlierLossLegallyAssumedByThisSociety : Evidence := .unknown
  deriving Repr

def Loss.reimbursable (l : Loss) (s : Service) (c : Company) : Guard := .all [
  s.scopeAt c lossSource (fun _ => .top),
  .check "Verlust und konkrete Geschäftsbesorgung sind dem betroffenen Mitglied eindeutig zugeordnet"
    (l.ref == s.ref && l.matter == s.matter && l.sufferedBy == s.agent && !l.claim.isEmpty && !l.suffered.name.isEmpty),
  l.suffered.observed c.formation.asOf "Genau dieser Verlust ist dem Gesellschafter tatsächlich entstanden" [lossSource],
  s.activityBy c l.suffered lossSource l.activityAlreadyBegunAtEqualMarker,
  (if l.suffered.atTime < c.formation.founded.atTime then
    fact lossSource "Der vor Gründung erlittene Verlust wurde genau dieser später gegründeten Gesellschaft rechtlich zugeordnet"
      l.earlierLossLegallyAssumedByThisSociety else .top),
  fact lossSource "Der konkret erfasste Vermögensverlust beruht auf dem tatsächlich bezeichneten Geschäft" l.directLossFromThisManagement,
  fact lossSource "Der Verlust ist im rechtlichen Sinne unmittelbare Folge dieser konkreten Geschäftsbesorgung"
    l.causedAsImmediateConsequence,
  match l.measuredCents with
  | .found 0 => fact lossSource "Behaupteter positiver Vermögensverlust und konkret festgestellte Höhe von null widersprechen sich" .disputed
  | .disputed => fact lossSource "Konkret erfasste Höhe des Verlusts ist streitig" .disputed
  | _ => .top]

def Loss.reimbursableAmount (l : Loss) (s : Service) (c : Company) (next : Nat → Guard) : Guard := .all [l.reimbursable s c,
  l.measuredCents.checked "Rechtlich der Verlustposition zugeordnete Höhe in Euro-Cent" [lossSource] fun amount =>
    .all [.check "Festgestellter Verlustbetrag ist positiv" (0 < amount),next amount]]

structure AdvanceRequest where
  ref : Ref
  matter : String
  requestedBy : String
  forExactOutlay : String
  reached : Occurrence
  dueAt : String
  legallyEffectiveRequest : Evidence := .unknown
  actuallyNecessitatedForPlannedManagement : Evidence := .unknown
  needStillProspectiveAndUnfunded : Evidence := .unknown
  deriving Repr

def AdvanceRequest.owed (a : AdvanceRequest) (s : Service) (c : Company) : Guard := .all [
  .check "Vorschussverlangen betrifft das konkret geschäftsbesorgende Mitglied und seine bezeichnete geplante Aufwendung"
    (a.ref == s.ref && a.matter == s.matter && a.requestedBy == s.agent && !a.forExactOutlay.isEmpty && !a.reached.name.isEmpty),
  s.scopeAt c advanceSource (fun counterparty => .check "Vorschussverlangen ist beim rechtlich zuständigen Empfänger angekommen" (a.dueAt == counterparty)),
  a.reached.observed c.formation.asOf "Konkretes Verlangen eines Vorschusses ist rechtlich wirksam zugegangen" [advanceSource],
  chronology advanceSource [c.formation.founded,a.reached],
  (if a.reached.atTime < c.formation.founded.atTime then
    fact advanceSource "Ein wirksamer Zugang an den für diese Gesellschaft bezeichneten Anspruchsgegner ist vor Gründung widersprüchlich datiert"
      .disputed else .top),
  fact advanceSource "Rechtlich wirksames Verlangen betrifft genau den noch erforderlichen Vorschuss" a.legallyEffectiveRequest,
  fact advanceSource "Die geplante Aufwendung ist gerade für die bezeichnete Geschäftsbesorgung erforderlich" a.actuallyNecessitatedForPlannedManagement,
  fact advanceSource "Konkreter Betrag betrifft noch bevorstehenden, nicht schon anderweitig gedeckten Aufwand" a.needStillProspectiveAndUnfunded]

inductive AcquiredKind where
  | money (currency : String) (totalCents : Datum Nat) | other (asset : String) | unknown | disputed
  deriving Repr

structure Acquired where
  ref : Ref
  matter : String
  benefit : String
  acquiredBy : String
  obtained : Occurrence
  kind : AcquiredKind
  directlyAcquiredByThisMemberFromService : Evidence := .unknown
  notYetSurrenderedAsOfAssessment : Evidence := .unknown
  activityAlreadyBegunAtEqualMarker : Evidence := .unknown
  earlierAcquisitionLegallyAssignedToThisSociety : Evidence := .unknown
  deriving Repr

def Acquired.fromManagement (a : Acquired) (s : Service) (c : Company) : Guard := .all [
  s.scopeAt c surrenderSource (fun _ => .top),
  .check "Erlangtes ist diesem konkret von dem Gesellschafter besorgten Geschäft zugeordnet"
    (a.ref == s.ref && a.matter == s.matter && a.acquiredBy == s.agent && !a.benefit.isEmpty && !a.obtained.name.isEmpty),
  a.obtained.observed c.formation.asOf "Gesellschafter hat die konkret bezeichnete Position tatsächlich selbst erlangt" [surrenderSource],
  s.activityBy c a.obtained surrenderSource a.activityAlreadyBegunAtEqualMarker,
  (if a.obtained.atTime < c.formation.founded.atTime then
    fact surrenderSource "Vor Gründung erlangte Position ist im konkreten Fall der späteren Gesellschaft wirksam zugeordnet"
      a.earlierAcquisitionLegallyAssignedToThisSociety else .top),
  fact surrenderSource "Die konkret erlangte Position kommt gerade aus dieser Geschäftsbesorgung" a.directlyAcquiredByThisMemberFromService]

def Acquired.toBeSurrendered (a : Acquired) (s : Service) (c : Company) : Guard := .all [a.fromManagement s c,
  fact surrenderSource "Die aus diesem Geschäft folgende konkrete Herausgabeposition ist am Prüfzeitpunkt noch nicht erfüllt"
    a.notYetSurrenderedAsOfAssessment]

structure PrivateUse where
  ref : Ref
  matter : String
  benefit : String
  byMember : String
  used : Occurrence
  usedPartCents : Datum Nat
  usedForThemself : Evidence := .unknown
  wasBoundToSurrenderAtUse : Evidence := .unknown
  afterObtainingAtSharedMarker : Evidence := .unknown
  deriving Repr

def PrivateUse.interestSince (u : PrivateUse) (a : Acquired) (s : Service) (c : Company) (next : Tick → Guard) : Guard := .all [
  a.fromManagement s c,
  .check "Verwendung betrifft den konkreten Geldbestand aus derselben Geschäftsbesorgung und denselben Gesellschafter"
    (u.ref == s.ref && a.ref == s.ref && u.matter == s.matter && a.matter == s.matter && u.benefit == a.benefit && !u.benefit.isEmpty &&
      u.byMember == s.agent && a.acquiredBy == s.agent && !u.used.name.isEmpty && !a.obtained.name.isEmpty),
  u.used.observed c.formation.asOf "Mitglied hat das konkret erfasste Geld tatsächlich für sich verwendet" [selfUseInterestSource],
  a.obtained.observed c.formation.asOf "Aus der Geschäftsbesorgung erlangte Position war tatsächlich in der Verfügung des Gesellschafters" [selfUseInterestSource],
  chronology selfUseInterestSource ([c.formation.founded,a.obtained,u.used] ++ (match s.firstActualActivity with
    | .found activity => [activity]
    | _ => [])),
  followsOrSameEvent selfUseInterestSource "Eigennutzung betrifft genau das schon aus der Geschäftsbesorgung erlangte Geld"
    a.obtained u.used u.afterObtainingAtSharedMarker,
  fact selfUseInterestSource "Geld war im Zeitpunkt der tatsächlichen Eigennutzung gerade an diese Gesellschaft herauszugeben"
    u.wasBoundToSurrenderAtUse,
  fact selfUseInterestSource "Die tatsächliche Verwendung erfolgte zu eigenen Zwecken dieses Gesellschafters" u.usedForThemself,
  (match a.kind with
  | .money currency held => .all [.check "Währung des herauszugebenden Geldbestandes ist angegeben" !currency.isEmpty,
    (match u.usedPartCents,held with
    | _,.found 0 => fact selfUseInterestSource "Behauptete Verwendung aus genau diesem Geldbestand widerspricht dessen festgestellter Höhe von null" .disputed
    | .found used,.found total => .check "Konkreter verwendeter Geldteil ist positiv und bleibt innerhalb des erlangten Geldbestands"
        (0 < used && used ≤ total)
    | .found 0,_ => .bottom
    | .disputed,_ | _,.disputed => fact selfUseInterestSource "Umfang der konkret nachgewiesenen Geldverwendung ist widersprüchlich" .disputed
    | _,_ => .top)]
  | .other _ => .check "Erlangte Position ist konkret aus dieser Geschäftsbesorgung herauszugebendes Geld" false
  | .unknown => gap selfUseInterestSource "Rechtliche Eigenschaft des konkret verwendeten Bestands als Geld"
  | .disputed => fact selfUseInterestSource "Geldeigenschaft genau des erlangten und verwendeten Bestands ist streitig" .disputed),
  next u.used.atTime]

def Expense.interestSince (e : Expense) (s : Service) (c : Company) (next : Tick → Guard) : Guard := .all [
  e.eligible s c,
  fact expenseInterestSource "Verzinsung der konkret erstattungsfähigen Aufwendung beginnt mit ihrer tatsächlichen Erbringung" .yes,
  next e.actuallySpent.atTime]

def Loss.interestSince (l : Loss) (s : Service) (c : Company) (next : Tick → Guard) : Guard := .all [
  l.reimbursable s c,
  fact lossInterestSource "Verzinsung des konkret ersatzfähigen unmittelbaren Verlustes beginnt mit seinem tatsächlichen Eintritt" .yes,
  next l.suffered.atTime]

end GermanLegalLean.BGB.PartnershipManagementReimbursement
