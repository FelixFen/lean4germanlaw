import GermanLegalLean.Statutes.BGB.ModernisationFollowUp
import GermanLegalLean.Statutes.BGB.LeaseObligationsAndRentReduction
import GermanLegalLean.Statutes.BGB.Obligations

namespace GermanLegalLean.BGB.LandlordLien

open AvoidanceGrounds (Moment Observation)
open Deadlines (Date dateText)
open LeaseObligationsAndRentReduction (LeaseContext LeaseRef)
open ModernisationFollowUp (CalendarPolicy DeadlineWindow)
open Obligations (Datum)

abbrev lienSource := "bgb.562.1.1.landlords-lien-for-lease-claims-on-introduced-tenant-items"
abbrev seizureSource := "bgb.562.1.2.unattachable-things-excluded"
abbrev futureSource := "bgb.562.2.1.future-compensation-not-enforceable"
abbrev rentYearSource := "bgb.562.2.1.rent-beyond-current-and-following-lease-year-not-enforceable"
abbrev removalSource := "bgb.562a.1.removal-extinguishes-lien"
abbrev unawareSource := "bgb.562a.1.removal-without-knowledge-preserves-lien"
abbrev objectionSource := "bgb.562a.1.removal-despite-valid-objection-preserves-lien"
abbrev ordinarySource := "bgb.562a.2.no-objection-to-ordinary-removal"
abbrev remainsSource := "bgb.562a.2.no-objection-if-remaining-items-plainly-suffice"
abbrev preventSource := "bgb.562b.1.1.prevent-removal-without-court-if-entitled-to-object"
abbrev takeSource := "bgb.562b.1.2.possession-on-tenants-moving-out"
abbrev recoverySource := "bgb.562b.2.1.reclaim-for-return-to-property"
abbrev movedOutSource := "bgb.562b.2.1.claim-possession-after-tenant-moved-out"
abbrev monthSource := "bgb.562b.2.2.lien-expires-one-month-after-knowledge-without-court-claim"
abbrev litigationSource := "bgb.562b.2.2.timely-judicial-assertion-preserves-lien"
abbrev avertSource := "bgb.562c.1.security-averts-enforcement-of-the-lien"
abbrev releaseSource := "bgb.562c.2.security-equal-to-value-releases-individual-item"
abbrev outsideCreditorSource := "bgb.562d.1.older-rent-enforcement-bar-against-levying-creditor"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]
private def gap (source label : String) : Guard := fact source label .unknown

private def issue (id : String) (sources : List String) (subject outcome : String) (guard : Guard)
    (atTime : Option Tick := none) : Branch String :=
  ⟨"landlord-lien-" ++ id,sources,subject,outcome,guard,if guard.established then atTime else none⟩

private def atOrBefore (a b : Date) : Bool := (compare a b).isLE
private def before (a b : Date) : Bool := (compare a b).isLT
private def sameMoment (a b : Moment) : Bool := a.noLaterThan b && b.noLaterThan a

private def order (earlier later : Observation) (source label : String) : Guard :=
  match earlier,later with
  | .occurred first,.occurred second => .check label (first.noLaterThan second)
  | .disputed,_ | _,.disputed => fact source label .disputed
  | _,_ => gap source label

structure ItemRef where
  lease : LeaseRef
  item : String
  introduction : String
  deriving BEq, Repr

def ItemRef.subject (i : ItemRef) : String := i.lease.subject ++ " · " ++ i.item ++ " · " ++ i.introduction

structure SecuredItem where
  ref : ItemRef
  introduced : Observation
  broughtToThesePremises : Evidence := .unknown
  belongsToTenantWhenLienArises : Evidence := .unknown
  attachableInThisState : Evidence := .unknown
  deriving Repr

structure RentPeriod where
  first : Date
  firstExcluded : Date
  legallyAssignedToThisRent : Evidence := .unknown
  deriving Repr

def RentPeriod.checked (p : RentPeriod) (source : String) : Guard := .all [
  .check "Die bezeichnete Mietzeit hat eine positive Dauer" (before p.first p.firstExcluded),
  fact source "Der Zeitraum gehört zur bezeichneten Mietforderung und ihren Mietanteilen" p.legallyAssignedToThisRent]

inductive ClaimKind where
  | rent (period : RentPeriod)
  | compensation (alreadyAccrued : Evidence)
  | otherLeaseClaim (legallyClassified : Evidence)
  | unknown | disputed
  deriving Repr

structure SecuredClaim where
  lease : LeaseRef
  id : String
  creditor : String
  debtor : String
  kind : ClaimKind
  legallyArisesFromThisLease : Evidence := .unknown
  deriving Repr

def SecuredClaim.bound (c : SecuredClaim) (i : ItemRef) : Guard :=
  if c.lease != i.lease || c.id.isEmpty || c.creditor != i.lease.landlord || c.debtor != i.lease.tenant then
    gap lienSource "Bezeichnete Mietforderung dieses Vermieters gegen diesen Mieter aus demselben Vertrag"
  else fact lienSource "Diese Forderung stammt rechtlich aus dem konkret bezeichneten Mietverhältnis"
    c.legallyArisesFromThisLease

def SecuredClaim.futureCompensation (c : SecuredClaim) : Guard :=
  match c.kind with
  | .compensation accrued => .deny (fact futureSource "Die Entschädigungsforderung ist bereits entstanden" accrued)
  | .rent _ | .otherLeaseClaim .yes => .bottom
  | .disputed | .otherLeaseClaim .disputed => fact futureSource "Die Forderungsart und die Entstehung sind streitig" .disputed
  | _ => gap futureSource "Ob es sich um eine künftige Entschädigungsforderung handelt"

structure Lien where
  lease : LeaseContext
  assessed : Moment
  leaseOfPremisesWithinStatutoryScope : Evidence := .unknown
  item : SecuredItem
  claim : SecuredClaim
  deriving Repr

def Lien.scope (p : Lien) (source : String) : Guard := .all [
  .check "Mietgegenstand, Grundstück und Parteien sind genau diesem Vorgang zugeordnet"
    (p.item.ref.lease == p.lease.key && !p.item.ref.item.isEmpty && !p.item.ref.introduction.isEmpty),
  (match p.assessed.tick? with
   | some time => p.lease.contract time source
   | none => gap source "Bewertungszeitpunkt und Vertragsakte sind zugeordnet"),
  fact source "Auf das nach Gegenstand und Zeit eingeordnete Mietverhältnis sind die Vermieterpfandregeln anwendbar"
    p.leaseOfPremisesWithinStatutoryScope]

def Lien.arose (p : Lien) : Guard := .all [p.scope lienSource,p.claim.bound p.item.ref,
  p.item.introduced.seen p.assessed "Einbringung des konkret bezeichneten Gegenstandes" [lienSource],
  (match p.item.introduced.when?.bind Moment.tick? with
   | some time => p.lease.during time lienSource
   | none => gap lienSource "Einbringung in den rechtlich zugeordneten Mietzeitraum"),
  fact lienSource "Die konkrete Sache gehört im maßgeblichen Zeitpunkt dem Mieter" p.item.belongsToTenantWhenLienArises,
  fact lienSource "Sie wurde auf das Grundstück dieses Mietverhältnisses eingebracht" p.item.broughtToThesePremises,
  fact seizureSource "Die Sache unterliegt nach rechtlicher Prüfung der Pfändung" p.item.attachableInThisState]

structure LeaseYearReview where
  lease : LeaseRef
  claim : String
  currentYearBegan : Datum Date := .unknown
  legallyMeasuredForThisAssertion : Evidence := .unknown
  deriving Repr

def leaseYearBoundary (yearStart : Date) (years : Nat) : Option Date :=
  (Deadlines.periodEnd yearStart .dayStart (.years years)).toOption.map (·.lastDay.addDays 1)

def LeaseYearReview.inAllowedYears (y : LeaseYearReview) (p : Lien) (rent : RentPeriod) : Guard :=
  if y.lease != p.lease.key || y.claim != p.claim.id then
    gap rentYearSource "Laufendes und folgendes Mietjahr für genau diese Geltendmachung"
  else .all [rent.checked rentYearSource,
    fact rentYearSource "Der rechtlich maßgebliche Beginn des laufenden Mietjahrs ist für den Prüfzeitpunkt ermittelt"
      y.legallyMeasuredForThisAssertion,
    y.currentYearBegan.checked "Beginn des bei Geltendmachung laufenden Mietjahrs" [rentYearSource] fun start =>
      match leaseYearBoundary start 1,leaseYearBoundary start 2 with
      | some following,some boundary =>
        if !(atOrBefore start p.assessed.day && before p.assessed.day following) then
          fact rentYearSource "Das bezeichnete laufende Mietjahr widerspricht dem belegten Bewertungszeitpunkt" .disputed
        else if atOrBefore rent.firstExcluded boundary then
          .check s!"Mietzeit endet vor dem Beginn des übernächsten Mietjahrs am {dateText boundary}" true
        else if atOrBefore boundary rent.first then .check "Die Mietforderung betrifft vollständig die spätere Zeit" false
        else gap rentYearSource "Vor und nach der Zweijahresgrenze liegende Mietanteile sind einzeln zugeordnet"
      | _,_ => gap rentYearSource "Kalendarisches Ende des laufenden oder folgenden Mietjahrs"]

def Lien.mayEnforceClaim (p : Lien) (years : Option LeaseYearReview) : Guard := .all [p.arose,
  match p.claim.kind with
  | .rent period => match years with
    | some dates => dates.inAllowedYears p period
    | none => gap rentYearSource "Kalendarischer Bezug der Mietforderung zum laufenden und folgenden Mietjahr"
  | .compensation _ => .deny p.claim.futureCompensation
  | .otherLeaseClaim verified => fact lienSource "Die Forderung ist ein anderer rechtlich eingeordneter Anspruch aus dem Mietverhältnis" verified
  | .unknown => gap futureSource "Rechtliche Forderungsart und Entstehung für den konkreten Verwertungszeitpunkt"
  | .disputed => fact lienSource "Einordnung der bezeichneten Forderung ist streitig" .disputed]

structure Removal where
  item : ItemRef
  id : String
  takingFromThisPlot : Evidence := .unknown
  completed : Observation := .unknown
  alreadyKnownByLandlordAtRemoval : Evidence := .unknown
  effectiveObjectionCommunicated : Evidence := .unknown
  consistentWithOrdinaryLife : Evidence := .unknown
  itemsRemainingPlainlyEnough : Evidence := .unknown
  movingOutEvent : Observation := .unknown
  takingPossessionBelongsToThisMoveOut : Evidence := .unknown
  deriving Repr

def Removal.assigned (r : Removal) (p : Lien) (source : String) : Guard :=
  if r.item != p.item.ref || r.id.isEmpty then gap source "Maßnahme betrifft die konkret eingebrachte Pfandsache und dieses Grundstück"
  else fact source "Die Maßnahme besteht in der tatsächlichen oder bevorstehenden Entfernung von genau diesem Grundstück"
    r.takingFromThisPlot

def Removal.taken (r : Removal) (p : Lien) : Guard := .all [p.arose,r.assigned p removalSource,
  r.completed.seen p.assessed "Die bezeichnete Sache wurde vom Grundstück entfernt" [removalSource],
  order p.item.introduced r.completed removalSource "Die Entfernung liegt seit dieser konkreten Einbringung vor"]

def Removal.ordinary (r : Removal) : Guard :=
  fact ordinarySource "Die Entfernung entspricht den gewöhnlichen Lebensverhältnissen" r.consistentWithOrdinaryLife

def Removal.enoughRemains (r : Removal) : Guard :=
  fact remainsSource "Die zurückbleibenden Sachen reichen zur Sicherung offenbar aus" r.itemsRemainingPlainlyEnough

def Removal.mayObject (r : Removal) (p : Lien) : Guard :=
  .all [p.arose,r.assigned p objectionSource,.deny (.any [r.ordinary,r.enoughRemains])]

def Removal.unaware (r : Removal) : Guard :=
  .deny (fact unawareSource "Die rechtlich maßgebliche Kenntnis des Vermieters von dieser Entfernung liegt vor"
    r.alreadyKnownByLandlordAtRemoval)

def Removal.opposed (r : Removal) (p : Lien) : Guard := .all [r.mayObject p,
  fact objectionSource "Der Vermieter hat der konkret bezeichneten Entfernung wirksam widersprochen" r.effectiveObjectionCommunicated]

def Removal.preserves (r : Removal) (p : Lien) : Guard := .all [r.taken p,.any [r.unaware,r.opposed p]]

def Removal.extinguishes (r : Removal) (p : Lien) : Guard := .all [r.taken p,.deny (.any [r.unaware,r.opposed p])]

structure SecurityDeposit where
  item : ItemRef
  secureClaim : String
  document : String
  furnishedBy : String
  furnishedFor : String
  delivered : Observation := .unknown
  legallyRecognisedSecurityForThisLien : Evidence := .unknown
  deriving Repr

inductive SecurityPurpose where
  | entireAssertion (sufficientForThisEnforcement : Evidence)
  | particularItem (valuePosted itemValue : Datum Nat) (valuesLegallyComparable : Evidence)
  | unknown | disputed
  deriving Repr

structure AlternativeSecurity where
  deposit : SecurityDeposit
  purpose : SecurityPurpose
  deriving Repr

def SecurityDeposit.given (d : SecurityDeposit) (p : Lien) (source : String) : Guard :=
  if d.item != p.item.ref || d.secureClaim != p.claim.id || d.document.isEmpty || d.furnishedBy != p.lease.key.tenant ||
      d.furnishedFor != p.lease.key.landlord then gap source "Sicherheitsleistung des Mieters für genau dieses Pfandrecht"
  else .all [p.arose,d.delivered.seen p.assessed "Diese Sicherheit ist tatsächlich geleistet worden" [source],
    order p.item.introduced d.delivered source "Sicherheitsleistung liegt nach der bezeichneten Einbringung vor",
    fact source "Die geleistete Sicherheit ist für dieses Pfandrecht rechtlich wirksam zugeordnet"
      d.legallyRecognisedSecurityForThisLien]

def AlternativeSecurity.averts (a : AlternativeSecurity) (p : Lien) : Guard := .all [a.deposit.given p avertSource,
  match a.purpose with
  | .entireAssertion verified => fact avertSource "Die Sicherheit wendet diese Geltendmachung des Pfandrechts rechtlich ab" verified
  | .particularItem .. => .bottom
  | .unknown => gap avertSource "Ausreichende Deckung der konkret betroffenen Geltendmachung"
  | .disputed => fact avertSource "Deckung dieses Pfandrechts durch die Sicherheit ist streitig" .disputed]

def AlternativeSecurity.releases (a : AlternativeSecurity) (p : Lien) : Guard := .all [a.deposit.given p releaseSource,
  match a.purpose with
  | .particularItem posted value comparable => .all [
    fact releaseSource "Wert der einzelnen Sache und Wert der konkreten Sicherheit sind rechtlich vergleichbar" comparable,
    posted.checked "Bewerteter Betrag der konkret geleisteten Sicherheit" [releaseSource] fun secured =>
      value.checked "Festgestellter Wert der einzelnen Sache" [releaseSource] fun worth =>
        .check "Die Sicherheit deckt den Wert der einzelnen Sache" (worth ≤ secured)]
  | .entireAssertion _ => .bottom
  | .unknown => gap releaseSource "Sicherheit in Höhe des rechtlich bewerteten Einzelgegenstands"
  | .disputed => fact releaseSource "Einzelsicherheit für gerade diesen Gegenstand ist streitig" .disputed]

inductive SecurityReview where
  | posted (security : AlternativeSecurity)
  | conclusivelyAbsent (noSecurityForThisEnforcement : Evidence)
  | unknown | disputed
  deriving Repr

def SecurityReview.doesNotBar (r : SecurityReview) (p : Lien) : Guard :=
  match r with
  | .posted security => .deny (.any [security.averts p,security.releases p])
  | .conclusivelyAbsent .yes => fact avertSource "Geltendmachung ist nicht durch Sicherheit abgewendet" .yes
  | .conclusivelyAbsent .disputed | .disputed => fact avertSource "Beachtliche Sicherheitsleistung ist streitig" .disputed
  | _ => gap avertSource "Etwaige Sicherheitsleistung für gerade dieses Pfandrecht"

def Removal.mayPrevent (r : Removal) (p : Lien) (years : Option LeaseYearReview) (security : SecurityReview) : Guard := .all [
  p.mayEnforceClaim years,r.mayObject p,security.doesNotBar p,
  .deny (r.completed.seen p.assessed "Die Entfernung ist bereits abgeschlossen" [preventSource])]

def Removal.mayTakeAtExit (r : Removal) (p : Lien) (years : Option LeaseYearReview) (security : SecurityReview) : Guard := .all [
  p.mayEnforceClaim years,r.assigned p takeSource,security.doesNotBar p,
  .deny (r.completed.seen p.assessed "Die Pfandsache wurde bereits vom Grundstück entfernt" [takeSource]),
  r.movingOutEvent.seen p.assessed "Der Mieter zieht aus dem konkreten Mietobjekt aus" [takeSource],
  (match p.item.introduced.when?,r.movingOutEvent.when? with
   | some introduced,some movingOut =>
     if sameMoment introduced movingOut then gap takeSource "Reihenfolge von Einbringung und maßgeblichem Auszug bei gleicher Zeitmarke"
     else .check "Die konkrete Sache wurde bereits vor dem für die Inbesitznahme maßgeblichen Auszug eingebracht"
       (introduced.noLaterThan movingOut)
   | _,_ => gap takeSource "Pfandbegründende Einbringung vor diesem konkreten Auszug ist belegt"),
  fact takeSource "Die Inbesitznahme gehört zu gerade diesem Auszug" r.takingPossessionBelongsToThisMoveOut]

structure JudicialAssertion where
  item : ItemRef
  removal : String
  securingClaim : String
  applicant : String
  judicialRecord : String
  made : Observation
  legallyAssertedThisRecoveryInCourt : Evidence := .unknown
  deriving Repr

def JudicialAssertion.bound (a : JudicialAssertion) (r : Removal) (p : Lien) : Guard :=
  if a.item != p.item.ref || a.removal != r.id || a.securingClaim != p.claim.id || a.applicant != p.lease.key.landlord ||
      a.judicialRecord.isEmpty then gap litigationSource "Gerichtliche Geltendmachung des Rückführungs- oder Besitzanspruchs wegen genau dieser Entfernung"
  else .all [a.made.seen p.assessed "Rechtlich maßgebliche gerichtliche Geltendmachung für die bezeichnete Sache" [litigationSource],
    order r.completed a.made litigationSource "Der gerichtlich geltend gemachte Anspruch knüpft an die bereits erfolgte Entfernung an",
    fact litigationSource "Der gerichtliche Vorgang ist rechtlich als Geltendmachung dieses Anspruchs eingeordnet"
      a.legallyAssertedThisRecoveryInCourt]

structure RecoveryWindow where
  item : ItemRef
  removal : String
  landlordFirstLearned : Observation := .unknown
  legallyCountsAsKnowledgeOfThisRemoval : Evidence := .unknown
  calendar : CalendarPolicy := .unknown
  assertion : Option JudicialAssertion := none
  allQualifyingCourtAssertionsEvaluated : Evidence := .unknown
  deriving Repr

def RecoveryWindow.knowledge (w : RecoveryWindow) (r : Removal) (p : Lien) : Guard :=
  if w.item != p.item.ref || w.removal != r.id then gap monthSource "Fristakte gehört genau zu dieser Entfernung"
  else
    let conflict := match r.alreadyKnownByLandlordAtRemoval,w.landlordFirstLearned,r.completed.when? with
      | .yes,.absent,_ => true
      | .yes,.occurred learned,some removed => !sameMoment removed learned
      | .no,.occurred learned,some removed => learned.noLaterThan removed
      | _,.occurred learned,some removed => !removed.noLaterThan learned
      | _,_,_ => false
    if conflict then fact monthSource "Die Entfernungsakte und zeitliche Kenntnisakte widersprechen einander" .disputed
    else .all [w.landlordFirstLearned.seen p.assessed "Kenntnis des Vermieters gerade von dieser Entfernung" [monthSource],
      order r.completed w.landlordFirstLearned monthSource "Erste rechtlich erhebliche Kenntnis betrifft die bereits erfolgte Entfernung",
      fact monthSource "Der festgestellte Vorgang vermittelt die rechtlich erhebliche erste Kenntnis von genau dieser Entfernung"
        (if w.legallyCountsAsKnowledgeOfThisRemoval == .no then .unknown else w.legallyCountsAsKnowledgeOfThisRemoval)]

def RecoveryWindow.deadline (w : RecoveryWindow) : Option DeadlineWindow := do
  let knowledge ← w.landlordFirstLearned.when?
  let last ← (Deadlines.periodEnd knowledge.day .event (.months 1)).toOption
  return ⟨last,w.calendar⟩

def RecoveryWindow.assertedOnTime (w : RecoveryWindow) (r : Removal) (p : Lien) : Guard :=
  match w.assertion with
  | some a => .all [a.bound r p,
    match a.made.when?,w.deadline with
    | some time,some deadline => deadline.timely time litigationSource
    | _,_ => gap litigationSource "Gerichtlicher Zeitpunkt und kalendarisches Fristende dieses Rückholanspruchs"]
  | none => match w.allQualifyingCourtAssertionsEvaluated with
    | .yes => fact litigationSource "Der konkrete Anspruch ist gerichtlich geltend gemacht worden" .no
    | .disputed => fact litigationSource "Gerichtliche Geltendmachung dieses Anspruchs ist streitig" .disputed
    | _ => gap litigationSource "Vollständiger Befund zur gerichtlichen Geltendmachung dieses Anspruchs"

def RecoveryWindow.supersededByLapse (w : RecoveryWindow) (r : Removal) (p : Lien) : Guard :=
  let knowledge := w.knowledge r p
  let earliestPossibleLastDay := r.completed.when?.bind (fun time =>
    (Deadlines.periodEnd time.day .event (.months 1)).toOption.map (·.lastDay))
  .all [r.preserves p,
    if earliestPossibleLastDay.any (atOrBefore p.assessed.day) then
      .check "Ein voller Monat kann seit der Entfernung selbst noch nicht abgelaufen sein" false
    else if knowledge.established then .all [knowledge,
      (match w.deadline with
       | some deadline => deadline.elapsed p.assessed monthSource
       | none => gap monthSource "Monatsfrist ab nachgewiesener Kenntnis von der Entfernung"),
      .deny (w.assertedOnTime r p)]
    else knowledge]

def RecoveryWindow.preservingLitigation (w : RecoveryWindow) (r : Removal) (p : Lien) : Guard :=
  .all [r.preserves p,w.knowledge r p,w.assertedOnTime r p]

def Removal.mayRecover (r : Removal) (p : Lien) (w : RecoveryWindow) (years : Option LeaseYearReview)
    (security : SecurityReview) : Guard := .all [p.mayEnforceClaim years,r.preserves p,
  (if w.item == p.item.ref && w.removal == r.id then .top
   else gap recoverySource "Fristakte für denselben Herausgabeanspruch"),
  security.doesNotBar p,.deny (w.supersededByLapse r p)]

def Removal.mayDemandPossession (r : Removal) (p : Lien) (w : RecoveryWindow) (years : Option LeaseYearReview)
    (security : SecurityReview) : Guard := .all [r.mayRecover p w years security,
  r.movingOutEvent.seen p.assessed "Der Mieter ist aus dem konkreten Mietobjekt ausgezogen" [movedOutSource]]

structure CreditorLevy where
  item : ItemRef
  creditor : String
  enforcementFile : String
  levied : Observation
  seizureLegallyEffectiveForThisCreditor : Evidence := .unknown
  lienBurdenedThisItemWhenLevied : Evidence := .unknown
  boundaryLegallyDeterminedByCalendarYear : Evidence := .unknown
  deriving Repr

def CreditorLevy.bound (l : CreditorLevy) (p : Lien) : Guard :=
  if l.item != p.item.ref || l.creditor.isEmpty || l.creditor == p.lease.key.landlord ||
      l.creditor == p.lease.key.tenant || l.enforcementFile.isEmpty then
    gap outsideCreditorSource "Pfändung der exakt bezeichneten Sache für einen anderen Vollstreckungsgläubiger"
  else .all [p.arose,l.levied.seen p.assessed "Die Pfändung für diesen Drittgläubiger ist tatsächlich erfolgt" [outsideCreditorSource],
    order p.item.introduced l.levied outsideCreditorSource "Die Pfändung liegt zeitlich seit dieser Pfandbindung",
    fact outsideCreditorSource "Pfändung ist für den konkret bezeichneten Gläubiger rechtlich wirksam"
      l.seizureLegallyEffectiveForThisCreditor,
    fact outsideCreditorSource "Genau diese Sache unterlag bei der Pfändung dem Pfandrecht des Vermieters"
      l.lienBurdenedThisItemWhenLevied]

def CreditorLevy.blocksEarlierRent (l : CreditorLevy) (p : Lien) : Guard := .all [l.bound p,
  match p.claim.kind with
  | .rent period => .all [period.checked outsideCreditorSource,
    fact outsideCreditorSource "Die Jahresgrenze für diese Pfändung knüpft an den rechtlich maßgeblichen Pfändungstag an"
      l.boundaryLegallyDeterminedByCalendarYear,
    match l.levied.when? with
    | some seized =>
      let boundary := seized.day.subYearsClip 1
      .check s!"Die behauptete Mietforderung erfasst Miete für Zeit vor dem {dateText boundary}"
        (before period.first boundary)
    | none => gap outsideCreditorSource "Zeitpunkt der Pfändung durch diesen Gläubiger"]
  | .otherLeaseClaim .yes | .compensation .yes => .bottom
  | .disputed => fact outsideCreditorSource "Einordnung der konkreten Forderung als Miete ist streitig" .disputed
  | _ => gap outsideCreditorSource "Erfasster Mietzeitraum der geltend gemachten Forderung"]

def Lien.findings (p : Lien) (years : Option LeaseYearReview) : List (Branch String) :=
  let subject := p.item.ref.subject ++ " · " ++ p.claim.id
  let time := p.assessed.tick?
  [issue "attached" [lienSource,seizureSource] subject
    "Für die bezeichnete Forderung aus dem Mietverhältnis ist die zugeordnete pfändbare Sache mit dem Vermieterpfandrecht belastet."
    p.arose time,
   issue "eligible-item" [seizureSource] subject "Die bezeichnete Sache ist der Pfändung zugänglich."
    (.all [p.scope seizureSource,fact seizureSource "Pfändbarkeit derselben Sache ist rechtlich beurteilt" p.item.attachableInThisState]) time,
   issue "future-compensation-excluded" [futureSource] subject "Diese künftige Entschädigungsforderung kann über das Pfandrecht nicht geltend gemacht werden."
    (.all [p.arose,p.claim.futureCompensation]) time,
   issue "later-rental-year-excluded" [rentYearSource] subject "Das Pfandrecht kann für die dem übernächsten oder einem späteren Mietjahr zugeordnete Forderung nicht geltend gemacht werden."
    (.all [p.arose,
      match p.claim.kind,years with
      | .rent period,some dates => .all [period.checked rentYearSource,.deny (dates.inAllowedYears p period)]
      | .compensation _,_ | .otherLeaseClaim .yes,_ => .bottom
      | _,_ => gap rentYearSource "Anspruch auf Miete für eine spätere Zeit als das laufende und folgende Mietjahr"]) time,
   issue "claim-can-be-enforced" [futureSource,rentYearSource] subject
    "Weder der Ausschluss künftiger Entschädigung noch die Grenze der Mietjahre sperrt die Geltendmachung für diese Forderung."
    (p.mayEnforceClaim years) time]

def Removal.findings (r : Removal) (p : Lien) (w : RecoveryWindow) (years : Option LeaseYearReview)
    (security : SecurityReview) : List (Branch String) :=
  let subject := p.item.ref.subject ++ " · " ++ r.id
  let now := p.assessed.tick?
  let transition := r.completed.when?.bind Moment.tick?
  [issue "lost-on-removal" [removalSource] subject "Die Entfernung vom Grundstück hat das Vermieterpfandrecht zum Erlöschen gebracht."
    (r.extinguishes p) transition,
   issue "preserved-removal-without-knowledge" [unawareSource] subject "Die Entfernung geschah ohne die rechtlich maßgebliche Kenntnis des Vermieters."
    (.all [r.taken p,r.unaware]) transition,
   issue "preserved-despite-objection" [objectionSource] subject "Die Sache wurde trotz eines rechtlich wirksamen Widerspruchs entfernt."
    (.all [r.taken p,r.opposed p]) transition,
   issue "ordinary-removal-precludes-objection" [ordinarySource] subject "Der Vermieter kann dieser den gewöhnlichen Lebensverhältnissen entsprechenden Entfernung nicht widersprechen."
    (.all [r.assigned p ordinarySource,r.ordinary]) now,
   issue "sufficient-items-preclude-objection" [remainsSource] subject "Ein Widerspruch ist bei offenbar ausreichenden verbleibenden Sachen ausgeschlossen."
    (.all [r.assigned p remainsSource,r.enoughRemains]) now,
   issue "prevent-removal" [preventSource] subject "Der Vermieter darf die bevorstehende Entfernung verhindern, soweit er ihr rechtlich widersprechen darf."
    (r.mayPrevent p years security) now,
   issue "take-possession-during-exit" [takeSource] subject "Der Vermieter darf die dem Pfandrecht unterliegende Sache beim konkreten Auszug in Besitz nehmen."
    (r.mayTakeAtExit p years security) (r.movingOutEvent.when?.bind Moment.tick?),
   issue "reclaim-for-return" [recoverySource] subject "Der Vermieter kann die Sache zur Zurückschaffung auf das Grundstück herausverlangen."
    (r.mayRecover p w years security) now,
   issue "possession-after-exit" [movedOutSource] subject "Der Vermieter kann nach Auszug Besitz an der entfernten Sache verlangen."
    (r.mayDemandPossession p w years security) now,
   issue "lapse-after-one-month" [monthSource] subject "Seit rechtlich erheblicher Kenntnis ist die Monatsfrist ohne rechtzeitige gerichtliche Geltendmachung abgelaufen."
    (w.supersededByLapse r p) now,
   issue "timely-court-assertion" [litigationSource] subject "Der Anspruch wegen der konkret bezeichneten Entfernung wurde innerhalb der Monatsfrist gerichtlich geltend gemacht."
    (w.preservingLitigation r p) (w.assertion.bind (·.made.when?) |>.bind Moment.tick?)]

def AlternativeSecurity.findings (a : AlternativeSecurity) (p : Lien) : List (Branch String) :=
  let subject := p.item.ref.subject ++ " · " ++ a.deposit.document
  let time := a.deposit.delivered.when?.bind Moment.tick?
  [issue "security-averts-enforcement" [avertSource] subject "Die geleistete Sicherheit wendet die Geltendmachung des konkret geprüften Pfandrechts ab."
    (a.averts p) time,
   issue "security-releases-item" [releaseSource] subject "Die geleistete Sicherheit hat diese einzelne Sache in Höhe des rechtlich festgestellten Werts freigegeben."
    (a.releases p) time]

def CreditorLevy.finding (l : CreditorLevy) (p : Lien) : Branch String :=
  issue "older-rent-bar-against-levying-creditor" [outsideCreditorSource] (p.item.ref.subject ++ " · " ++ l.enforcementFile)
    "Gegenüber diesem pfändenden Gläubiger kann das Pfandrecht für den Mietteil vor dem letzten Jahr vor der Pfändung nicht geltend gemacht werden."
    (l.blocksEarlierRent p) (l.levied.when?.bind Moment.tick?)

namespace Examples

open Std.Time

private def day (y : Year.Offset) (m : Month.Ordinal) (d : Day.Ordinal) : Date := PlainDate.ofYearMonthDayClip y m d
private def point (y : Year.Offset) (m : Month.Ordinal) (d : Day.Ordinal) (sec : Fin 86400 := 0) : Moment := ⟨day y m d,sec⟩
private def tick (moment : Moment) : Tick := moment.tick?.getD 0
private def key : LeaseRef := ⟨"Wohnraummiete A66","Wohnung P4 auf Flurstück Z12","Irina","Leif"⟩
private def lease : LeaseContext :=
  ⟨key,⟨"Vertrag A66",tick (point 2025 9 12),.yes⟩,⟨tick (point 2025 10 1),none,tick (point 2030 9 30),.yes⟩,
    tick (point 2030 9 30),.residential,.yes,.yes,.yes⟩
private def item : ItemRef := ⟨key,"Werkbank F21","Einbringung E5"⟩
private def held : SecuredItem := ⟨item,.occurred (point 2025 10 3),.yes,.yes,.yes⟩
private def rentPeriod : RentPeriod := ⟨day 2027 1 1,day 2027 2 1,.yes⟩
private def rent : SecuredClaim := ⟨key,"Miete R1",key.landlord,key.tenant,.rent rentPeriod,.yes⟩
private def ordinary : Lien := ⟨lease,point 2027 1 15,.yes,held,rent⟩
private def protectedItem : Lien := {ordinary with item := {held with attachableInThisState := .no}}
private def notOwned : Lien := {ordinary with item := {held with belongsToTenantWhenLienArises := .no}}
private def futureCompensation : Lien := {ordinary with claim := {rent with kind := .compensation .no}}
private def beyondYears : Lien := {ordinary with claim := {rent with kind := .rent ⟨day 2028 10 1,day 2028 11 1,.yes⟩}}
private def lastMonthOfFollowing := {ordinary with claim := {rent with kind := .rent ⟨day 2028 9 1,day 2028 10 1,.yes⟩}}
private def mixedYears := {ordinary with claim := {rent with kind := .rent ⟨day 2028 9 1,day 2028 11 1,.yes⟩}}
private def years : Option LeaseYearReview := some ⟨key,rent.id,.found (day 2026 10 1),.yes⟩
private def noSecurity : SecurityReview := .conclusivelyAbsent .yes
private def removed := point 2027 1 8 36000
private def firstKnown := point 2027 1 10 46800
private def secret : Removal := ⟨item,"Entfernung R26",.yes,.occurred removed,.no,.no,.no,.no,.absent,.no⟩
private def seenAndAllowed : Removal := {secret with alreadyKnownByLandlordAtRemoval := .yes}
private def opposed : Removal := {seenAndAllowed with effectiveObjectionCommunicated := .yes}
private def ordinaryShopping : Removal := {opposed with consistentWithOrdinaryLife := .yes}
private def enoughLeft : Removal := {opposed with itemsRemainingPlainlyEnough := .yes}
private def threatened : Removal := {secret with completed := .absent}
private def exiting : Removal := {threatened with
  movingOutEvent := .occurred (point 2027 1 15)
  takingPossessionBelongsToThisMoveOut := .yes}
private def broughtAfterExit : Lien := {ordinary with
  assessed := point 2027 1 17
  item := {held with introduced := .occurred (point 2027 1 16)}}
private def broughtAtSameTime : Lien := {ordinary with item := {held with introduced := exiting.movingOutEvent}}
private def exited : Removal := {secret with movingOutEvent := .occurred (point 2027 1 9)}
private def window : RecoveryWindow := ⟨item,secret.id,.occurred firstKnown,.yes,.unadjusted .yes,none,.yes⟩
private def expireReview : Lien := {ordinary with assessed := point 2027 2 11}
private def litigation (made : Moment) : JudicialAssertion :=
  ⟨item,secret.id,rent.id,key.landlord,"Amtsgericht 8 C 12/27",.occurred made,.yes⟩
private def timely : RecoveryWindow := {window with assertion := some (litigation (point 2027 2 10 86399))}
private def lateFiling : RecoveryWindow := {window with assertion := some (litigation (point 2027 2 11))}
private def contradictoryKnowledge : RecoveryWindow := {window with landlordFirstLearned := .occurred (point 2027 1 22)}
private def disputedFiling : RecoveryWindow := {window with
  assertion := some {litigation (point 2027 2 4) with removal := "Andere Entfernung"}}
private def marchDeadline : RecoveryWindow := {window with
  landlordFirstLearned := .occurred (point 2027 1 31)
  calendar := .section193 (some "Fiktivstadt") [⟨day 2027 3 1,"Fiktivstadt",.no⟩]
  assertion := some (litigation (point 2027 3 1))}
private def deposit : SecurityDeposit :=
  ⟨item,rent.id,"Hinterlegung H3",key.tenant,key.landlord,.occurred (point 2027 1 10),.yes⟩
private def totalDeposit : AlternativeSecurity := ⟨deposit,.entireAssertion .yes⟩
private def itemDeposit : AlternativeSecurity := ⟨deposit,.particularItem (.found 42000) (.found 42000) .yes⟩
private def littleDeposit : AlternativeSecurity := ⟨deposit,.particularItem (.found 41999) (.found 42000) .yes⟩
private def levy : CreditorLevy :=
  ⟨item,"Bank F","Pfändungsakte P8",.occurred (point 2027 1 11),.yes,.yes,.yes⟩
private def pastRent : Lien := {ordinary with claim := {rent with kind := .rent ⟨day 2026 1 10,day 2026 1 11,.yes⟩}}
private def currentRent : Lien := {ordinary with claim := {rent with kind := .rent ⟨day 2026 1 11,day 2026 1 12,.yes⟩}}
private def mixedRent : Lien := {ordinary with claim := {rent with kind := .rent ⟨day 2026 1 1,day 2026 2 1,.yes⟩}}
private def openBy (g : Guard) : Bool := !g.established && !g.established false

set_option maxHeartbeats 13000000
set_option maxRecDepth 8192

theorem creation_is_distinct_from_claim_enforcement_and_uses_lease_years :
    ordinary.arose.established = true ∧ protectedItem.arose.established false = true ∧ notOwned.arose.established false = true ∧
    futureCompensation.arose.established = true ∧ (futureCompensation.mayEnforceClaim years).established false = true ∧
    (lastMonthOfFollowing.mayEnforceClaim years).established = true ∧
    (beyondYears.mayEnforceClaim years).established false = true ∧
    openBy (mixedYears.mayEnforceClaim years) = true := by decide

theorem removal_without_knowledge_or_valid_objection_differs_from_ordinary_removal :
    (seenAndAllowed.extinguishes ordinary).established = true ∧
    (secret.preserves ordinary).established = true ∧ (opposed.preserves ordinary).established = true ∧
    (ordinaryShopping.mayObject ordinary).established false = true ∧
    (ordinaryShopping.extinguishes ordinary).established = true ∧
    (enoughLeft.mayObject ordinary).established false = true ∧ (enoughLeft.extinguishes ordinary).established = true ∧
    openBy ({secret with item := {item with introduction := "Andere Einbringung"}}.preserves ordinary) = true := by decide

theorem self_help_and_recovery_require_the_same_item_and_actual_move_out :
    (threatened.mayPrevent ordinary years noSecurity).established = true ∧
    ({threatened with consistentWithOrdinaryLife := .yes}.mayPrevent ordinary years noSecurity).established false = true ∧
    (exiting.mayTakeAtExit ordinary years noSecurity).established = true ∧
    ({exiting with takingPossessionBelongsToThisMoveOut := .no}.mayTakeAtExit ordinary years noSecurity).established false = true ∧
    (exiting.mayTakeAtExit broughtAfterExit years noSecurity).established false = true ∧
    openBy (exiting.mayTakeAtExit broughtAtSameTime years noSecurity) = true ∧
    (secret.mayRecover ordinary window years noSecurity).established = true ∧
    (secret.mayDemandPossession ordinary window years noSecurity).established false = true ∧
    (exited.mayDemandPossession ordinary window years noSecurity).established = true := by decide

theorem knowledge_court_assertion_and_month_end_are_separate :
    (window.deadline.map (fun deadline => deadline.raw.lastDay)) = some (day 2027 2 10) ∧
    (window.supersededByLapse secret expireReview).established = true ∧
    (timely.preservingLitigation secret expireReview).established = true ∧
    (secret.mayRecover expireReview timely years noSecurity).established = true ∧
    (lateFiling.supersededByLapse secret expireReview).established = true ∧
    (secret.mayRecover expireReview lateFiling years noSecurity).established false = true ∧
    openBy (disputedFiling.supersededByLapse secret expireReview) = true ∧
    openBy (opposed.mayRecover expireReview contradictoryKnowledge years noSecurity) = true ∧
    (marchDeadline.preservingLitigation secret {ordinary with assessed := point 2027 3 2}).established = true := by decide

theorem security_distinguishes_avoidance_and_release_of_the_particular_item :
    (totalDeposit.averts ordinary).established = true ∧ (totalDeposit.releases ordinary).established false = true ∧
    (itemDeposit.releases ordinary).established = true ∧ (itemDeposit.averts ordinary).established false = true ∧
    (littleDeposit.releases ordinary).established false = true ∧
    (threatened.mayPrevent ordinary years (.posted totalDeposit)).established false = true ∧
    (secret.mayRecover ordinary window years (.posted itemDeposit)).established false = true := by decide

theorem levy_limit_applies_only_to_earlier_rent_against_the_levying_creditor :
    (levy.blocksEarlierRent pastRent).established = true ∧
    (levy.blocksEarlierRent currentRent).established false = true ∧
    (levy.blocksEarlierRent mixedRent).established = true ∧
    openBy ({levy with item := {item with item := "Andere Sache"}}.blocksEarlierRent pastRent) = true ∧
    (levy.blocksEarlierRent {pastRent with claim := {rent with kind := .compensation .yes}}).established false =
      true := by decide

private def demo (id description : String) (p : Lien) (findings : List (Branch String)) : PackageCase :=
  ⟨"LL-" ++ id,description,findings,p.assessed.tick?,[],[]⟩

private def removalDemo (id description : String) (r : Removal) (w : RecoveryWindow := window)
    (p : Lien := ordinary) : PackageCase :=
  demo id description p (r.findings p w years noSecurity)

def cases : List PackageCase := [
  demo "EINGEBRACHTE-PFAENDBARE-SACHE" "Die Werkbank gehört der Mieterin und steht seit der dokumentierten Einbringung auf dem bezeichneten Grundstück. Die Mietforderung ist zugeordnet." ordinary (ordinary.findings years),
  demo "UNPFAENDBARE-SACHE" "Die eingebrachte Sache unterliegt nach rechtlicher Einstufung der Pfändung nicht." protectedItem (protectedItem.findings years),
  demo "DRITTEIGENTUM" "Die besprochene Werkbank wurde eingebracht, steht jedoch im festgestellten Eigentum eines Dritten." notOwned (notOwned.findings years),
  demo "KUENFTIGE-ENTSCHAEDIGUNG" "Die bezeichnete Forderung beruht auf dem Mietverhältnis und ist als künftige Entschädigungsforderung eingeordnet." futureCompensation (futureCompensation.findings years),
  demo "LETZTER-MONAT-DES-FOLGENDEN-MIETJAHRS" "Das Mietjahr beginnt am 1. Oktober. Die geprüfte Miete ist dem letzten Monat des folgenden Mietjahrs zugeordnet." lastMonthOfFollowing (lastMonthOfFollowing.findings years),
  demo "SPAETER-ALS-FOLGENDES-MIETJAHR" "Die geprüfte Forderung betrifft eine Miete erst ab dem übernächsten Mietjahr." beyondYears (beyondYears.findings years),
  removalDemo "ENTFERNUNG-MIT-KENNTNIS" "Die Werkbank wird mit rechtlich erheblicher Kenntnis des Vermieters und ohne wirksamen Widerspruch vom Grundstück entfernt." seenAndAllowed,
  removalDemo "ENTFERNUNG-OHNE-KENNTNIS" "Die Werkbank wird ohne Wissen des Vermieters vom Grundstück entfernt. Bei nachträglicher Kenntnis wird der Anspruch zur Zurückschaffung geprüft." secret,
  removalDemo "ENTFERNUNG-TROTZ-WIDERSPRUCH" "Die gewöhnlichen Lebensverhältnisse und die übrigen Sachen hindern einen Widerspruch nicht. Der wirksam erklärte Widerspruch geht der Entfernung voraus." opposed
    {window with landlordFirstLearned := .occurred removed},
  removalDemo "GEWOEHNLICHER-LEBENSVERLAUF" "Die mit rechtlich maßgeblicher Kenntnis erfolgte Entfernung entspricht den gewöhnlichen Lebensverhältnissen. Es wird dennoch Widerspruch erhoben." ordinaryShopping,
  removalDemo "OFFENBAR-AUSREICHENDE-SACHEN" "Auf dem Grundstück verbleiben offenbar ausreichende andere Sachen. Der Vermieter kennt die Entfernung und widerspricht." enoughLeft,
  removalDemo "BEVORSTEHENDE-ENTFERNUNG" "Die bezeichnete Entfernung steht noch bevor und der Vermieter wäre berechtigt, der Entfernung zu widersprechen." threatened,
  removalDemo "BESITZNAHME-BEIM-AUSZUG" "Die Sache steht noch auf dem Grundstück. Die geprüfte Inbesitznahme gehört unmittelbar zum rechtlich festgestellten Auszug." exiting,
  removalDemo "ERST-NACH-AUSZUG-EINGEBRACHT" "Die Werkbank wird erst nach dem maßgeblichen Auszug eingebracht. Die Akte ordnet die beanspruchte Inbesitznahme gleichwohl dem früheren Auszug zu." exiting window broughtAfterExit,
  removalDemo "EINBRINGUNG-UND-AUSZUG-GLEICHZEITIG-ERFASST" "Einbringung und Auszug haben in der Akte dieselbe Zeitmarke. Ihre rechtliche Reihenfolge ist noch ungeklärt." exiting window broughtAtSameTime,
  removalDemo "BESITZANSPRUCH-NACH-AUSZUG" "Nach geheimem Abtransport zieht die Mieterin aus; der Vermieter verlangt die Überlassung des Besitzes innerhalb der Frist." exited,
  removalDemo "MONAT-ABGELAUFEN" "Am 10. Januar erlangt der Vermieter Kenntnis. Am 11. Februar ist nach dem vollständigen Befund kein Anspruch gerichtlich geltend gemacht worden." secret window expireReview,
  removalDemo "GERICHTLICH-AM-LETZTEN-TAG" "Die zur selben Entfernung gestellte gerichtliche Geltendmachung erfolgt am 10. Februar, dem letzten Tag des Monatszeitraums." secret timely expireReview,
  removalDemo "GERICHTLICH-NACH-FRISTABLAUF" "Die gerichtliche Geltendmachung erfolgt erst am 11. Februar. Die Frist war am Vortag abgelaufen." secret lateFiling expireReview,
  removalDemo "WIDERSPRUECHLICHE-KENNTNIS" "Die Entfernungsakte belegt Wissen bei der Entfernung am 8. Januar, die Fristakte ordnet die erste Kenntnis erst dem 22. Januar zu." opposed contradictoryKnowledge expireReview,
  removalDemo "MONATSLETZTER-SONNTAG" "Kenntnis besteht am 31. Januar. Der Monatsletzte im Februar fällt auf Sonntag, und die rechtlich zugeordnete gerichtliche Geltendmachung erfolgt am nächsten festgestellten Werktag." secret marchDeadline
    {ordinary with assessed := point 2027 3 2},
  demo "GESAMTSICHERHEIT" "Die geleistete und rechtlich zugeordnete Sicherheit deckt die konkret beabsichtigte Geltendmachung." ordinary (totalDeposit.findings ordinary),
  demo "EINZELSICHERHEIT-IN-WERTHOEHE" "Der Wert der Werkbank ist mit 420 EUR festgestellt und durch genau diesen Sicherheitsbetrag gedeckt." ordinary (itemDeposit.findings ordinary),
  demo "EINZELSICHERHEIT-EIN-CENT-ZU-NIEDRIG" "Die Sicherheit liegt einen Cent unter dem rechtlich festgestellten Sachwert." ordinary (littleDeposit.findings ordinary),
  demo "DRITTPFAENDUNG-AELTERE-MIETE" "Für die Bank erfolgt die Pfändung am 11. Januar 2027. Die geltend gemachte Miete betrifft den Tag vor Beginn des letzten Jahres vor der Pfändung." pastRent [levy.finding pastRent],
  demo "DRITTPFAENDUNG-JAHRESGRENZE" "Die Miete betrifft den ersten Tag des letzten Jahres vor der Pfändung für die Bank." currentRent [levy.finding currentRent],
  demo "DRITTPFAENDUNG-ANTEIL-AELTERER-MIETE" "Die Mietforderung erstreckt sich über die Jahresgrenze hinweg. Gegenüber diesem Gläubiger ist der ältere Mietanteil gesondert betroffen." mixedRent [levy.finding mixedRent]
]

end Examples

def package : Package := ⟨"landlord-lien", "Umfang, Erlöschen, Sicherung und Drittpfändung beim Vermieterpfandrecht §§ 562–562d BGB", Examples.cases⟩

end GermanLegalLean.BGB.LandlordLien
