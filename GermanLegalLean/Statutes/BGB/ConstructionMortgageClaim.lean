import GermanLegalLean.Statutes.BGB.ConstructionContractScope
import GermanLegalLean.Statutes.BGB.WorkRiskAndEnding
import GermanLegalLean.Statutes.BGB.MortgageReplacementAndSecurity

namespace GermanLegalLean.BGB.ConstructionMortgageClaim

open AvoidanceGrounds (Moment Observation)
open ConstructionContractScope (WorkScope UpkeepImportance)
open MortgageEstablishmentAndScope (Formation ParcelPortion)
open MortgageReplacementAndSecurity (SecurityMortgageCase SecurityMortgageDesignation)
open Obligations (Datum)
open PerformanceBreach (Record)
open WorkContracts (Review WorkRef caseFor fact finding gap)
open WorkRiskAndEnding (PriorWorkCosts)

abbrev demandSource := "bgb.650e.1.claim-to-construction-security-mortgage"
abbrev unfinishedSource := "bgb.650e.2.before-completion-rendered-work-and-separate-expenses"

private def sameTime (a b : Moment) : Bool := a.noLaterThan b && b.noLaterThan a

inductive ConstructionBasis where
  | building (work : WorkScope) (importance : UpkeepImportance)
  | architecture (contract : WorkRef) (target : String) (correspondingApplicationUnder650q : Evidence)
      (targetOfPlanningOrSupervision : Evidence)
  | unknown | disputed
  deriving Repr

def ConstructionBasis.target : ConstructionBasis → Option String
  | .building work _ => some work.target.id
  | .architecture _ id _ _ => some id
  | _ => none

def ConstructionBasis.applies (b : ConstructionBasis) (r : Review) : Guard :=
  match b with
  | .building work importance => work.chapterApplies r importance
  | .architecture contract target agreement linked => .all [
      r.inCase contract demandSource,
      .check "Bauvorhaben des Architekten- oder Ingenieurvertrags ist bezeichnet" !target.isEmpty,
      fact demandSource "Für den geprüften Architekten- oder Ingenieurvertrag gilt § 650e nach § 650q Absatz 1 entsprechend"
        agreement,
      fact demandSource "Das Grundstücksvorhaben gehört zu den vereinbarten Planungs- oder Überwachungsleistungen" linked]
  | .unknown => gap demandSource "Bauvertrag oder erfasster Architekten- oder Ingenieurvertrag ist eingeordnet"
  | .disputed => fact demandSource "Vertragstyp für die Sicherungshypothek ist streitig" .disputed

inductive ExtentId where
  | whole | share (id : String) | specialShare (id : String)
  deriving BEq, Repr

private def extentId : ParcelPortion → Option ExtentId
  | .whole => some .whole
  | .coOwnerShare id _ => some (.share id)
  | .speciallyBookedShare id _ => some (.specialShare id)
  | _ => none

inductive Ownership where
  | reviewed (owner : String) (titleToThisExtent : Evidence)
  | unknown | disputed
  deriving Repr

structure SiteParcel where
  contract : WorkRef
  target : String
  land : Possession.Thing
  portion : ParcelPortion
  examinedAt : Moment
  title : Ownership
  legallyTheConstructionParcel : Evidence := .unknown
  deriving Repr

def SiteParcel.relevant (p : SiteParcel) (b : ConstructionBasis) (r : Review) : Guard := .all [
  r.inCase p.contract demandSource,p.land.identified,p.land.isKind .land demandSource,p.portion.guard,
  .check "Das Grundstück ist dem bezeichneten Bauvorhaben des Werkvertrags zugeordnet"
    (b.target == some p.target && !p.target.isEmpty),
  fact demandSource "Es handelt sich um das Baugrundstück dieses Vorhabens" p.legallyTheConstructionParcel]

def SiteParcel.belongsToCustomer (p : SiteParcel) (b : ConstructionBasis) (r : Review) : Guard := .all [
  p.relevant b r,
  (if sameTime p.examinedAt r.asOf then .top
   else gap demandSource "Eigentum im Umfang der begehrten Belastung ist für den maßgeblichen Zeitpunkt geprüft"),
  (match p.title with
  | .reviewed owner .yes =>
    .check "Das Baugrundstück oder der genau bezeichnete belastbare Anteil gehört rechtlich dem Besteller"
      (!owner.isEmpty && owner == r.ref.customer)
  | .reviewed _ .disputed | .disputed => fact demandSource "Eigentum am bezeichneten Baugrundstück und Umfang ist streitig" .disputed
  | _ => gap demandSource "Eigentum am Baugrundstück oder belastbaren Anteil ist geprüft")]

structure WorkDebt where
  contract : WorkRef
  id : String
  currentClaimFromThisContract : Evidence := .unknown
  currentCents : Datum Nat := .unknown
  deriving Repr

def WorkDebt.identified (d : WorkDebt) (r : Review) : Guard := .all [
  r.inCase d.contract demandSource,
  .check "Die zu sichernde Forderung des Unternehmers ist bezeichnet" !d.id.isEmpty,
  fact demandSource "Forderung des Unternehmers gegen den Besteller besteht für diesen Zeitpunkt aus dem bezeichneten Vertrag"
    d.currentClaimFromThisContract]

structure ProgressFile where
  contract : WorkRef
  target : String
  examinedAt : Moment
  complete : Evidence := .unknown
  deriving Repr

def ProgressFile.stage (p : ProgressFile) (b : ConstructionBasis) (r : Review) (finished : Bool) : Guard :=
  let source := if finished then demandSource else unfinishedSource
  if p.contract != r.ref || b.target != some p.target || !sameTime p.examinedAt r.asOf then
    gap source "Stand der Vollendung betrifft gerade dieses Werk am Zeitpunkt der Forderungsprüfung"
  else
    let complete := fact source "Das bezeichnete Werk ist im maßgeblichen Zeitpunkt vollendet" p.complete
    if finished then complete else .deny complete

structure AllocatedPayment where
  contract : WorkRef
  claim : String
  id : String
  paid : Observation
  cents : Nat
  attributableToThisPerformedWorkOrExpenses : Evidence := .unknown
  deriving Repr

def AllocatedPayment.qualified (p : AllocatedPayment) (d : WorkDebt) (r : Review) : Guard :=
  match p.paid with
  | .occurred stamp =>
    if stamp.noLaterThan r.asOf then .all [
      .check s!"Zahlung am {stamp.display} ist dieser Forderung und diesem Werkvertrag zugeordnet"
        (p.contract == r.ref && p.claim == d.id && !p.id.isEmpty),
      fact unfinishedSource "Zahlung ist im rechtlich bestätigten Umfang der erbrachten Arbeit oder den gesonderten Auslagen zugeordnet"
        p.attributableToThisPerformedWorkOrExpenses]
    else fact unfinishedSource s!"Zahlung am {stamp.display} liegt nach dem Prüfzeitpunkt und bleibt für diesen Stichtag außer Ansatz" .yes
  | .disputed => fact unfinishedSource "Zeitpunkt der Zahlung ist streitig" .disputed
  | _ => gap unfinishedSource "Tatsächliche Zahlung ist zeitlich bestimmt"

structure CompletedWorkAccount where
  debt : String
  examinedAt : Moment
  amount : PriorWorkCosts
  tracksPerformedWorkAtAssessment : Evidence := .unknown
  payments : List AllocatedPayment := []
  paymentAllocationComplete : Evidence := .unknown
  deriving Repr

def CompletedWorkAccount.allocated (a : CompletedWorkAccount) (d : WorkDebt) (r : Review) : Guard :=
  if a.debt != d.id || a.amount.key.contract != r.ref || a.amount.key.part != .whole || !sameTime a.examinedAt r.asOf then
    gap unfinishedSource "Abrechnung betrifft genau die Forderung und den für sie maßgeblichen Stand des Werks"
  else .all [
    fact unfinishedSource "Der ermittelte Vergütungsteil entspricht genau der bis zum Prüfzeitpunkt geleisteten Arbeit"
      a.tracksPerformedWorkAtAssessment,
    fact unfinishedSource "Zahlungen auf genau diese Arbeit und gesonderten Auslagen sind vollständig und überschneidungsfrei zugeordnet"
      a.paymentAllocationComplete,
    .check "Jeder Zahlungsvorgang ist nur einmal erfasst"
      ((a.payments.map (·.id)).length == (a.payments.map (·.id)).eraseDups.length),
    .all (a.payments.map (·.qualified d r))]

def CompletedWorkAccount.paidThrough (a : CompletedWorkAccount) (r : Review) : Nat :=
  ((a.payments.filter fun p => p.paid.when?.any (·.noLaterThan r.asOf)).map (·.cents)).sum

inductive SecurityRoute where
  | under650fOne | under650fTwo
  deriving Repr

structure ObtainedSecurity where
  contract : WorkRef
  claim : String
  id : String
  route : SecurityRoute
  obtained : Observation
  activeAndLegallyObtainedUnderRoute : Evidence := .unknown
  coversThisRemunerationSlice : Evidence := .unknown
  coveredCentsWithoutOverlap : Datum Nat := .unknown
  deriving Repr

inductive SecurityHistory where
  | reviewedNoSecurity (thisClaim : String) (closed : Evidence)
  | obtained (security : ObtainedSecurity)
  | unknown | disputed
  deriving Repr

def SecurityHistory.coverage (h : SecurityHistory) (d : WorkDebt) (r : Review) : Guard × Option Nat :=
  let label := "Nach § 650f Absatz 1 oder 2 tatsächlich erlangte Sicherheit für genau diese Vergütung ist geprüft"
  match h with
  | .unknown => (gap demandSource label,none)
  | .disputed => (fact demandSource label .disputed,none)
  | .reviewedNoSecurity claim reviewed =>
    if claim == d.id && reviewed == .yes then (fact demandSource "Weitere Sicherheit ist für diese Forderung nach abgeschlossener Prüfung nicht erlangt" .yes,some 0)
    else if reviewed == .disputed then (fact demandSource label .disputed,none)
    else (gap demandSource label,none)
  | .obtained s =>
    if s.claim != d.id || s.contract != r.ref || s.id.isEmpty then (gap demandSource label,none)
    else
      let origin := match s.route with
        | .under650fOne => "Sicherheit nach § 650f Absatz 1 ist für die geprüfte Vergütung wirksam erlangt"
        | .under650fTwo => "Sicherheit nach § 650f Absatz 2 ist für die geprüfte Vergütung wirksam erlangt"
      let credit := Guard.all [
        s.obtained.seen r.asOf "Die zugeordnete Sicherheitsleistung ist eingegangen" [demandSource],
        r.onOrAfterConclusion s.obtained demandSource,
        fact demandSource origin s.activeAndLegallyObtainedUnderRoute,
        fact demandSource "Die nach § 650f erhaltene Sicherheit erfasst gerade den betroffenen Vergütungsumfang"
          s.coversThisRemunerationSlice,
        s.coveredCentsWithoutOverlap.checked "Tatsächlich gesicherter Teil des Vergütungsanspruchs ist überschneidungsfrei beziffert"
          [demandSource] (fun _ => .top)]
      if credit.established then (credit,s.coveredCentsWithoutOverlap.value?)
      else if credit.established false then (gap demandSource "Ein nicht verwertbarer Sicherungsbeleg schließt weitere Sicherheit nicht aus",none)
      else (credit,none)

structure GrantReview where
  contract : WorkRef
  parcel : String
  claim : String
  extent : ExtentId
  examinedAt : Moment
  wholeRequestedExtentStillUnfulfilled : Evidence := .unknown
  deriving Repr

def GrantReview.outstanding (g : GrantReview) (p : SiteParcel) (d : WorkDebt) (r : Review) : Guard :=
  if g.contract != r.ref || g.parcel != p.land.id || g.claim != d.id ||
      some g.extent != extentId p.portion || !sameTime g.examinedAt r.asOf then
    gap demandSource "Erfüllungsprüfung betrifft gerade diesen Einräumungsanspruch beim Bewertungszeitpunkt"
  else fact demandSource "Der geprüfte Einräumungsanspruch ist im gesamten noch verlangten Umfang unerfüllt"
    g.wholeRequestedExtentStillUnfulfilled

structure Demand where
  basis : ConstructionBasis
  developerContract : Evidence := .unknown
  parcel : SiteParcel
  debt : WorkDebt
  progress : ProgressFile
  previousWork : CompletedWorkAccount
  otherSecurity : SecurityHistory
  grant : GrantReview
  deriving Repr

def Demand.base (d : Demand) (r : Review) : Guard := .all [
  d.basis.applies r,
  .deny (fact demandSource "Bauträgervertrag nach § 650u Absatz 2 schließt den Anspruch aus § 650e aus"
    d.developerContract),
  d.parcel.belongsToCustomer d.basis r,d.debt.identified r]

def Demand.completedAmount (d : Demand) (r : Review) : Option Nat := do
  if !(.all [d.base r,d.progress.stage d.basis r true] : Guard).established then none
  else d.debt.currentCents.value?

def Demand.priorWorkNet (d : Demand) (r : Review) : Option Nat := do
  let gross ← d.previousWork.amount.amount ⟨r,.whole,.unknown⟩ unfinishedSource
    (.all [d.base r,d.progress.stage d.basis r false,d.previousWork.allocated d.debt r])
  return gross - d.previousWork.paidThrough r

def Demand.priorWorkFitsOutstanding (d : Demand) (r : Review) : Guard :=
  match d.priorWorkNet r,d.debt.currentCents with
  | some earned,.found outstanding =>
    if earned ≤ outstanding then .top
    else fact unfinishedSource "Der als offen ausgewiesene Teilbetrag übersteigt die belegte gesamte Restforderung" .disputed
  | some _,.unknown => .top
  | _,.disputed => fact unfinishedSource "Die gesamte Restforderung ist streitig" .disputed
  | none,_ => gap unfinishedSource "Vergütungsanteil und Auslagen sind nach zugeordneten Zahlungen als offener Teilbetrag beziffert"

def Demand.partialAmount (d : Demand) (r : Review) : Option Nat :=
  if (d.priorWorkFitsOutstanding r).established then d.priorWorkNet r else none

def Demand.beforeOtherSecurity (d : Demand) (r : Review) : Option Nat :=
  d.completedAmount r <|> d.partialAmount r

def Demand.remainingAmount (d : Demand) (r : Review) : Option Nat := do
  if !(d.grant.outstanding d.parcel d.debt r).established then none else
    let gross ← d.beforeOtherSecurity r
    let covered ← (d.otherSecurity.coverage d.debt r).2
    let remaining := gross - covered
    if remaining > 0 then some remaining else none

private theorem Demand.grossBoundedByKnownOutstanding (d : Demand) (r : Review) (gross outstanding : Nat)
    (hGross : d.beforeOtherSecurity r = some gross) (hOutstanding : d.debt.currentCents = .found outstanding) :
    gross ≤ outstanding := by
  unfold beforeOtherSecurity at hGross
  cases completed : d.completedAmount r with
  | some amount =>
    have amountEq : gross = amount := by simpa [completed] using hGross.symm
    have completedEq : amount = outstanding := by
      by_cases permitted : (Guard.all [d.base r,d.progress.stage d.basis r true]).established = true
      · simpa [completedAmount, permitted, hOutstanding, Datum.value?] using completed.symm
      · simp [completedAmount, permitted] at completed
    exact Nat.le_of_eq (amountEq.trans completedEq)
  | none =>
    have partialEq : d.partialAmount r = some gross := by simpa [completed] using hGross
    unfold partialAmount at partialEq
    split at partialEq
    · rename_i checked
      by_cases bounded : gross ≤ outstanding
      · exact bounded
      · simp [priorWorkFitsOutstanding, partialEq, hOutstanding, bounded, fact, Guard.established, Guard.fact] at checked
    · simp at partialEq

theorem Demand.remainingBoundedByKnownOutstanding (d : Demand) (r : Review) (net outstanding : Nat)
    (hNet : d.remainingAmount r = some net) (hOutstanding : d.debt.currentCents = .found outstanding) :
    net ≤ outstanding := by
  cases gross : d.beforeOtherSecurity r with
  | none => simp [remainingAmount, gross] at hNet
  | some full =>
    cases credit : (d.otherSecurity.coverage d.debt r).2 with
    | none => simp [remainingAmount, gross, credit] at hNet
    | some covered =>
      by_cases grant : (d.grant.outstanding d.parcel d.debt r).established = true
      · simp [remainingAmount, gross, credit, grant] at hNet
        rw [← hNet.2]
        exact Nat.le_trans (Nat.sub_le _ _) (d.grossBoundedByKnownOutstanding r full outstanding gross hOutstanding)
      · simp [remainingAmount, grant] at hNet

def Demand.calculationEvidence (d : Demand) (r : Review) : Guard :=
  let evidenced := Guard.any [
    .all [d.progress.stage d.basis r true,
      d.debt.currentCents.checked "Sicherungsfähige Forderung nach Vollendung ist beziffert" [demandSource] (fun _ => .top)],
    .all [d.progress.stage d.basis r false,d.previousWork.allocated d.debt r,
      d.previousWork.amount.feesForPriorWorkCents.checked "Vergütung für bisher geleistete Arbeit ist beziffert" [unfinishedSource]
        (fun _ => .top),
      d.previousWork.amount.separateExpensesCents.checked "Noch nicht inbegriffene Auslagen sind beziffert" [unfinishedSource]
        (fun _ => .top),
      fact unfinishedSource "Vergütungsanteil und gesonderte Auslagen sind überschneidungsfrei ermittelt"
        d.previousWork.amount.bothCalculatedWithoutOverlap,d.priorWorkFitsOutstanding r]]
  if evidenced.established false then gap demandSource "Die vorgelegte Aufstellung trägt die Bezifferung des Sicherungsbetrags noch nicht"
  else evidenced

def Demand.claimToGrant (d : Demand) (r : Review) : Guard := .all [
  d.base r,d.calculationEvidence r,(d.otherSecurity.coverage d.debt r).1,d.grant.outstanding d.parcel d.debt r,
  match d.beforeOtherSecurity r,(d.otherSecurity.coverage d.debt r).2 with
  | some gross,some covered =>
    .check "Nach dem Ausschluss im tatsächlich gesicherten Umfang verbleibt ein positiver Sicherungsbetrag"
      (covered < gross)
  | _,_ => gap demandSource "Gesicherter und noch sicherungsfähiger Forderungsbetrag sind nach der Vollendungsprüfung beziffert"]

def Demand.claimForPriorWork (d : Demand) (r : Review) : Guard := .all [
  d.claimToGrant r,d.progress.stage d.basis r false,d.previousWork.allocated d.debt r]

def Demand.excludedByObtainedSecurity (d : Demand) (r : Review) : Guard := .all [
  d.base r,d.calculationEvidence r,(d.otherSecurity.coverage d.debt r).1,
  match d.beforeOtherSecurity r,(d.otherSecurity.coverage d.debt r).2 with
  | some gross,some covered => .check "Für den Anspruch ist die nach § 650f erlangte Sicherheit im gesamten sicherungsfähigen Umfang belegt"
      (0 < gross && gross ≤ covered)
  | _,_ => gap demandSource "Der Umfang eines Ausschlusses durch bereits erlangte Sicherheit ist geklärt"]

structure MortgageFile where
  contract : WorkRef
  formation : Formation
  designation : Record SecurityMortgageDesignation := {}
  originalAgreementConcernsSecurityMortgage : Evidence := .unknown
  legalContinuationAfterFormation : Evidence := .unknown
  deriving Repr

def MortgageFile.regularBasis (m : MortgageFile) (d : Demand) (r : Review) : Guard :=
  let mortgage := m.formation.mortgage
  .all [r.inCase m.contract demandSource,
    .check "Bestellung betrifft das bezeichnete Grundstück und die Forderung aus diesem Werkvertrag"
      (mortgage.land.id == d.parcel.land.id && mortgage.owner == r.ref.customer &&
        mortgage.creditor == r.ref.contractor && mortgage.securedClaim == d.debt.id &&
        m.formation.claim.debtor == r.ref.customer && extentId m.formation.portion == extentId d.parcel.portion),
    .check "Bestandsprüfung und Registerakte haben denselben Prüfzeitpunkt" (sameTime mortgage.asOf r.asOf),
    m.formation.registeredBasis]

def MortgageFile.designated (m : MortgageFile) : Guard :=
  let form := m.formation
  let comp : SecurityMortgageCase := {
    mortgage := form.mortgage, registry := form.transaction.matter.registry, designation := m.designation}
  .all [comp.labelGuard,
    m.designation.guard "Bezeichnung der ursprünglichen Sicherungshypothek" [demandSource] fun mark => .all [
      .check "Grundbuchbezeichnung betrifft den Gläubiger aus der ursprünglichen Bestellung"
        (mark.mortgage == form.mortgage.id && mark.registeredHolder == form.mortgage.creditor),
      match mark.entered.when?.bind Moment.tick?,form.transaction.registration.selected with
      | some time,some registry =>
        .check "Bezeichnung als Sicherungshypothek gehört zum Eintrag der geprüften Bestellung"
          (time == registry.observation.atTime)
      | _,_ => gap demandSource "Eintragung und Bezeichnung als Sicherungshypothek sind zeitlich zugeordnet"],
    fact demandSource "Gerade die gesetzlich bestimmte Art der Sicherungshypothek ist Gegenstand der dinglichen Einigung"
      m.originalAgreementConcernsSecurityMortgage]

def MortgageFile.currentRight (m : MortgageFile) (d : Demand) (r : Review) : Guard := .all [
  m.regularBasis d r,m.designated,
  m.formation.claim.arisen.seen r.asOf "Die gesicherte Forderung ist tatsächlich entstanden" [demandSource],
  fact demandSource "Die genau bezeichnete gesicherte Forderung besteht am Prüfzeitpunkt fort"
    m.formation.claim.continuesAtAssessment,
  fact demandSource "Spätere bestands- und inhaberrelevante Vorgänge sind für das fortbestehende Recht geprüft"
    m.legalContinuationAfterFormation]


namespace Examples

open Std.Time
open WorkContracts.Examples (day)
open MortgageEstablishmentAndScope (MortgageRef SecuredClaim RegistrationDetails)
open LandRegisterTransactions (AgreementFacts Operation)
open PerformanceBreach (Occurrence)

def date (n : Day.Ordinal) : Moment := day 2031 5 n
def tick (n : Day.Ordinal) : Tick := (date n).tick?.getD 0
def reference : WorkRef := ⟨"Bauvertrag K35","Bauunternehmen Noll","Kris Bauer","Bau der Werkhalle M15"⟩
def review : Review := ⟨reference,date 29,.occurred (date 3),.yes,.yes,.yes⟩
def work : WorkScope := ⟨reference,⟨"Werkhalle M15",.main .buildingOrStructure,.yes⟩,.creation,.yes⟩
def upkeep : UpkeepImportance := ⟨reference,work.target.id,work.target.id,.no,.no,.no⟩
def land : Possession.Thing := ⟨"Flurstück 72/14",.land⟩
def plot : SiteParcel := ⟨reference,work.target.id,land,.whole,review.asOf,.reviewed reference.customer .yes,.yes⟩
def debt : WorkDebt := ⟨reference,"Bauvergütung W53",.yes,.found 930000⟩
def progress : ProgressFile := ⟨reference,work.target.id,review.asOf,.no⟩
def priced : CompletedWorkAccount := ⟨debt.id,review.asOf,⟨⟨reference,.whole⟩,.found 582000,.found 28000,.yes⟩,.yes,[],.yes⟩
def unfulfilledGrant : GrantReview := ⟨reference,land.id,debt.id,.whole,review.asOf,.yes⟩
def demand : Demand := ⟨.building work upkeep,.no,plot,debt,progress,priced,.reviewedNoSecurity debt.id .yes,unfulfilledGrant⟩
def shareDemand : Demand := {demand with
  parcel.portion := .coOwnerShare "Rechtlich bestimmter Anteil des Bestellers an Flurstück 72/14" .yes
  grant.extent := .share "Rechtlich bestimmter Anteil des Bestellers an Flurstück 72/14"}
def partSecurity : ObtainedSecurity :=
  ⟨reference,debt.id,"Bankgarantie L5",.under650fTwo,.occurred (date 25),.yes,.yes,.found 120000⟩

def partiallyPaid : Demand := {demand with
  debt.currentCents := .found 140000
  previousWork.amount.feesForPriorWorkCents := .found 210000
  previousWork.amount.separateExpensesCents := .found 0
  previousWork.payments := [⟨reference,debt.id,"Bezifferte Zahlung P7",.occurred (date 24),70000,.yes⟩]}

def paidAndSecured : Demand := {partiallyPaid with
  otherSecurity := .obtained {partSecurity with coveredCentsWithoutOverlap := .found 140000}}

def observed (description : String) (d : Day.Ordinal) : Occurrence := ⟨description,tick d,.yes⟩
def known (actual : α) : Record α := ⟨some actual,.yes⟩
def mortgage : MortgageRef := ⟨"Sicherungshypothek F81",land,reference.customer,reference.contractor,debt.id,.yes,review.asOf⟩
def secured : SecuredClaim := {
  id := debt.id
  creditor := reference.contractor
  debtor := reference.customer
  principal := ⟨610000,"EUR-Cent"⟩
  stageAtConstitution := .current
  identifiedMonetaryClaimEstablished := .yes
  arisen := .occurred (date 13)
  continuesAtAssessment := .yes
  interest := .none
  sideCharges := .none }
def registeredAction : AgreementFacts := {
  matter := ⟨"Bestellung B411",land.id,reference.customer,reference.contractor,"Grundbuchamt Nord",.yes,tick 29⟩
  operation := .burdenLand mortgage.id
  agreement := known ⟨observed "Einigung über Sicherungshypothek" 18,"Bestellung B411",.burdenLand mortgage.id,
    reference.customer,reference.contractor,.yes,.yes⟩
  registration := known ⟨observed "Eintragung der Sicherungshypothek" 20,"Bestellung B411","Grundbuchamt Nord",.entry,.yes⟩
  statuteOtherwiseProvides := .no
  agreementContinuingAtCompletion := .yes }
def entry : RegistrationDetails := {
  entryMatter := registeredAction.matter.id
  creditor := .stated reference.contractor
  principal := .stated secured.principal
  interest := .absent
  description := .directly debt.id }
def marked : SecurityMortgageDesignation :=
  ⟨mortgage.id,land.id,reference.contractor,registeredAction.matter.registry,.occurred (date 20),.yes,.yes⟩
def registration : MortgageFile :=
  ⟨reference,⟨mortgage,.whole,secured,registeredAction,entry,.unknown⟩,known marked,.yes,.yes⟩
def withoutEntry : MortgageFile := {registration with
  formation.transaction.registration := ⟨none,.yes⟩
  designation := ⟨none,.yes⟩}
def satisfied : Demand := {demand with grant.wholeRequestedExtentStillUnfulfilled := .no}
def ownershipChanged : Demand := {demand with parcel.title := .reviewed "Neue Eigentümerin Nele Büttner" .yes}
def openIssue (g : Guard) : Bool := !(g.established || g.established false)

set_option maxRecDepth 8192
set_option maxHeartbeats 22000000

theorem mortgage_claim_needs_the_customers_construction_parcel_and_the_same_contractual_debt :
    (demand.claimToGrant review).established ∧
    (shareDemand.claimToGrant review).established ∧
    ({demand with parcel.portion := .physicalArea}.claimToGrant review).established false ∧
    (ownershipChanged.claimToGrant review).established false ∧
    ({demand with parcel.legallyTheConstructionParcel := .no}.claimToGrant review).established false ∧
    openIssue ({demand with parcel.title := .unknown}.claimToGrant review) ∧
    ({demand with debt.currentClaimFromThisContract := .no}.claimToGrant review).established false ∧
    ({demand with developerContract := .yes}.claimToGrant review).established false ∧
    ({demand with basis := .architecture reference work.target.id .yes .yes}.claimToGrant review).established :=
  by decide

theorem prior_work_and_nonincluded_costs_limit_the_claim_before_completion :
    (demand.claimForPriorWork review).established ∧ demand.remainingAmount review = some 610000 ∧
    ({demand with progress.complete := .yes}.remainingAmount review) = some 930000 ∧
    ({demand with progress.complete := .yes}.claimForPriorWork review).established false ∧
    openIssue ({demand with progress.complete := .unknown}.claimToGrant review) ∧
    openIssue ({demand with previousWork.amount.bothCalculatedWithoutOverlap := .no}.claimToGrant review) ∧
    ({demand with previousWork.amount.separateExpensesCents := .found 0}.remainingAmount review) = some 582000 :=
  by decide

theorem actually_obtained_security_displaces_only_its_assigned_scope :
    let securedInPart := {demand with otherSecurity := .obtained partSecurity}
    let securedInWhole := {demand with otherSecurity := .obtained {partSecurity with coveredCentsWithoutOverlap := .found 610000}}
    securedInPart.remainingAmount review = some 490000 ∧
    (securedInPart.claimToGrant review).established ∧
    (securedInWhole.excludedByObtainedSecurity review).established ∧
    (securedInWhole.claimToGrant review).established false ∧
    openIssue ({demand with otherSecurity := .obtained {partSecurity with claim := "Andere Forderung"}}.claimToGrant review) ∧
    openIssue ({demand with otherSecurity := .unknown}.claimToGrant review) := by decide

theorem payments_reduce_prior_work_before_obtained_security_and_inconsistent_totals_remain_open :
    partiallyPaid.partialAmount review = some 140000 ∧
    partiallyPaid.remainingAmount review = some 140000 ∧
    (paidAndSecured.excludedByObtainedSecurity review).established ∧
    (paidAndSecured.claimToGrant review).established false ∧
    openIssue ({partiallyPaid with previousWork.payments := []}.claimToGrant review) ∧
    ({partiallyPaid with previousWork.payments := []}.claimToGrant review).gaps.any
      (fun (p : Premise) => p.evidence == Evidence.disputed) ∧
    openIssue ({partiallyPaid with previousWork.payments :=
      [⟨reference,debt.id,"Nicht eindeutig zugeordnete Zahlung",.occurred (date 24),70000,.unknown⟩]}.claimToGrant review) ∧
    ({partiallyPaid with debt.currentCents := .found 210000, previousWork.payments :=
      [⟨reference,debt.id,"Spätere Zahlung",.occurred (date 31),70000,.unknown⟩]}.remainingAmount review) =
      some 210000 := by decide

theorem grant_claim_and_current_registered_mortgage_require_separate_events :
    (demand.claimToGrant review).established ∧
    openIssue ({demand with grant.wholeRequestedExtentStillUnfulfilled := .unknown}.claimToGrant review) ∧
    (withoutEntry.currentRight demand review).established false ∧
    (satisfied.claimToGrant review).established false ∧
    (registration.currentRight satisfied review).established ∧
    ({registration with designation := known {marked with registeredHolder := "Fremder Gläubiger"}}.currentRight
      demand review).established false ∧
    ({registration with formation.claim.continuesAtAssessment := .no}.currentRight demand review).established false ∧
    openIssue ({registration with legalContinuationAfterFormation := .unknown}.currentRight demand review) ∧
    (registration.currentRight ownershipChanged review).established := by decide

private def exampleCase (id description : String) (d : Demand) (m : MortgageFile := withoutEntry) : PackageCase :=
  let amount := d.remainingAmount review
  caseFor id description review [
    finding review "full-basis-of-construction-security-claim" [demandSource]
      "Der zugeordnete Bauvertrag, das Baugrundstück des Bestellers und die Vertragsforderung sind festgestellt."
      (d.base review),
    finding review "may-demand-grant-of-security-mortgage" [demandSource]
      (amount.elim "Anspruch auf Einräumung einer Sicherungshypothek im ermittelten Umfang."
        (fun cents => s!"Der Unternehmer kann die Einräumung einer Sicherungshypothek für {cents} Cent verlangen."))
      (d.claimToGrant review),
    finding review "prior-rendered-work-and-separate-expenses" [unfinishedSource]
      "Vor Vollendung beschränkt sich der Anspruch auf geleistete Arbeit und gesonderte Auslagen im sicherungsfähigen Umfang."
      (d.claimForPriorWork review),
    finding review "other-security-excludes-further-grant" [demandSource]
      "Rechtlich zugeordnete Sicherheit nach § 650f deckt den gesamten sicherungsfähigen Umfang ab."
      (d.excludedByObtainedSecurity review),
    finding review "registered-security-mortgage-exists" [demandSource]
      "Die gesonderte dingliche Prüfung belegt den Bestand dieser eingetragenen Sicherungshypothek."
      (m.currentRight d review)]

def cases : List PackageCase := [
  exampleCase "650e-ANSPRUCH-UNVOLLENDETES-WERK" "Für geleistete Arbeit und gesonderte Auslagen kann Sicherheit verlangt werden. Eine Hypothek wurde noch nicht eingetragen."
    demand,
  exampleCase "650e-TEILVERGUETUNG-SCHON-BEZAHLT" "Von 210.000 Cent bereits erarbeiteter Vergütung wurden 70.000 Cent nachweislich gezahlt."
    partiallyPaid,
  exampleCase "650e-RESTFORDERUNG-VOLL-GESICHERT" "Die bereits erlangte Bauhandwerkersicherheit deckt die verbliebenen 140.000 Cent vollständig."
    paidAndSecured,
  exampleCase "650e-WIDERSPRUCH-RESTBETRAG" "Der eingereichte Teilbetrag nach Zahlungen ist höher als die bekannte Restforderung."
    {partiallyPaid with previousWork.payments := []},
  exampleCase "650e-ANSPRUCH-NACH-VOLLENDUNG" "Nach Vollendung ist der bezifferte Gesamtanspruch in die Sicherungsprüfung einbezogen."
    {demand with progress.complete := .yes},
  exampleCase "650e-FREMDES-GRUNDSTUECK" "Grundstückseigentümer ist eine dritte Person."
    ownershipChanged,
  exampleCase "650e-MITEIGENTUMSANTEIL" "Die verlangte Sicherheit beschränkt sich auf den rechtlich belastbaren Anteil des Bestellers."
    shareDemand,
  exampleCase "650e-EIGENTUM-OFFEN" "Wem das betreffende Grundstück gehört, ist ungeklärt."
    {demand with parcel.title := .unknown},
  exampleCase "650e-BAUTRAEGER" "§ 650e ist beim bezeichneten Bauträgervertrag ausgeschlossen."
    {demand with developerContract := .yes},
  exampleCase "650e-ARCHITEKT-ENTSPRECHEND" "Der festgestellte Architektenvertrag fällt für das bezeichnete Vorhaben unter § 650q Abs. 1."
    {demand with basis := .architecture reference work.target.id .yes .yes},
  exampleCase "650e-ANDERE-SICHERHEIT-TEILWEISE" "Eine tatsächlich erlangte Garantie deckt 120.000 Cent des sicherungsfähigen Teils."
    {demand with otherSecurity := .obtained partSecurity},
  exampleCase "650e-ANDERE-SICHERHEIT-VOLL" "Die wirksam erlangte Garantie deckt den gesamten sicherungsfähigen Umfang."
    {demand with otherSecurity := .obtained {partSecurity with coveredCentsWithoutOverlap := .found 610000}},
  exampleCase "650e-ANDERE-SICHERHEIT-FREMD" "Der vorgelegte Sicherungsbeleg betrifft eine andere Forderung. Ein zugeordneter Beleg fehlt."
    {demand with otherSecurity := .obtained {partSecurity with claim := "Andere Forderung"}},
  exampleCase "650e-AUSLAGEN-DOPPELT" "Auslagen sind in der eingereichten Rechnung bereits im Werklohn enthalten."
    {demand with previousWork.amount.bothCalculatedWithoutOverlap := .no},
  exampleCase "650e-HYPOTHEK-EINGETRAGEN" "Die dingliche Einigung und die als Sicherungshypothek bezeichnete Eintragung sind zugeordnet."
    satisfied registration,
  exampleCase "650e-ERFUELLUNG-OFFEN" "Ob der verlangte Umfang der Sicherheit bereits eingeräumt wurde, ist ungeklärt."
    {demand with grant.wholeRequestedExtentStillUnfulfilled := .unknown},
  exampleCase "650e-HYPOTHEK-BESTAND-NACH-VERKAUF" "Das Grundstück gehört inzwischen einer dritten Person. Die früher bestellte Hypothek besteht nach dem Register- und Forderungsbefund fort."
    ownershipChanged registration,
  exampleCase "650e-REGISTRIERTE-FORDERUNG-ERLOSCHEN" "Eintragung besteht als historische Angabe. Die gesicherte Forderung besteht nach dem eigenständigen Befund nicht mehr fort."
    {satisfied with debt.currentClaimFromThisContract := .no} {registration with formation.claim.continuesAtAssessment := .no}
]

end Examples

def package : Package :=
  ⟨"construction-mortgage-claim","Anspruch auf Bauhandwerkersicherungshypothek nach § 650e BGB",Examples.cases⟩

end GermanLegalLean.BGB.ConstructionMortgageClaim
