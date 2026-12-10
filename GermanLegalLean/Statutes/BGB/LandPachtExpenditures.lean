import GermanLegalLean.Statutes.BGB.LandPachtUseChanges
import GermanLegalLean.Statutes.BGB.LeaseRecoveryLimitation

namespace GermanLegalLean.BGB.LandPachtExpenditures

open AvoidanceGrounds (Moment Observation)
open PachtContracts (PachtEnding fact gap relate sameMoment branch)
open LandPachtUseChanges (MatterRef LandMatter RelatedAct JudicialRequest before)
open LeaseRecoveryLimitation (EndDayBasis CalendarTreatment OriginalClock)

abbrev necessarySource := "bgb.590b.1.1.reimburse-necessary-expenditure"
abbrev increaseSource := "bgb.591.1.1.reimburse-approved-persistent-value"
abbrev substituteSource := "bgb.591.2.1.court-may-replace-refused-approval"
abbrev excludedSource := "bgb.591.2.2.notice-or-less-than-three-years-excludes-replacement"
abbrev qualifiedSource := "bgb.591.2.3.conditions-and-requirements-on-replacement"
abbrev valueSource := "bgb.591.3.1.court-may-fix-added-value"
abbrev instalmentsSource := "bgb.591.3.2.court-may-require-instalments-with-conditions"
abbrev extensionSource := "bgb.591.3.3.continue-on-existing-terms-until-value-compensated"
abbrev extensionCourtSource := "bgb.591.3.4.court-decides-disputed-continuation"
abbrev removeSource := "bgb.591a.1.1.tenant-may-remove-installed-fixture"
abbrev buyoutSource := "bgb.591a.1.2.compensation-unless-tenant-legitimate-interest"
abbrev exclusionSource := "bgb.591a.1.3.exclusion-effective-only-with-adequate-compensation"
abbrev sixMonthsSource := "bgb.591b.1.1.six-month-period-for-specified-claims"
abbrev recoverySource := "bgb.591b.2.1.landlord-period-starts-with-possession-return"
abbrev tenantStartSource := "bgb.591b.2.2.tenant-period-starts-with-pacht-end"
abbrev dependentSource := "bgb.591b.3.1.landlord-claims-barred-with-return-claim"

structure Expenditure where
  link : LandMatter
  spentAt : Observation
  madeByTenantOnPachtProperty : Evidence := .unknown
  necessary : Evidence := .unknown
  reimbursableCostCents : Option Nat := none
  deriving Repr

def Expenditure.incurred (x : Expenditure) (src : String) : Guard := .all [x.link.scope src,
  x.spentAt.seen x.link.lease.asOf "Verwendung ist tatsächlich vorgenommen" [src],
  relate x.link.lease.interval.begins x.spentAt Moment.noLaterThan src "Verwendung liegt seit Beginn der Pacht vor",
  match x.link.lease.interval.ended with
  | some endPoint => before x.spentAt (.occurred endPoint) src "Die Verwendung liegt zeitlich vor dem rechtlichen Pachtende"
  | none => .top,
  fact src "Der Pächter hat die Verwendung auf die genau bezeichnete Pachtsache vorgenommen" x.madeByTenantOnPachtProperty]

def Expenditure.necessaryReimbursement (x : Expenditure) : Guard := .all [x.incurred necessarySource,
  fact necessarySource "Die konkrete Verwendung ist ihrem Gegenstand und Umfang nach notwendig" x.necessary]

structure CourtConsent where
  key : MatterRef
  court : String
  orderId : String
  issued : Observation
  operativeIncludingConditions : Evidence := .unknown
  deriving Repr

inductive Consent where
  | landlord (permission : RelatedAct)
  | substituted (courtOrder : CourtConsent)
  | noneEstablished (completedInquiry : Evidence)
  | unknown | disputed
  deriving Repr

def Consent.applies (c : Consent) (f : LandMatter) (src : String) : Guard := match c with
  | .landlord a => a.applies f f.lease.ref.landlord f.lease.ref.tenant src "Zustimmung des Verpächters zu dieser Verwendung"
  | .substituted o =>
    if o.key != f.matter then gap src "Wirksame Zustimmungsersetzung für dieselbe Verwendung"
    else .all [.check "Ersetzender Beschluss und Landwirtschaftsgericht sind bezeichnet" (!o.orderId.isEmpty && !o.court.isEmpty),
      o.issued.seen f.lease.asOf "Beschluss zur Zustimmungsersetzung liegt vor" [substituteSource],
      fact substituteSource "Der das konkrete Vorhaben erfassende Beschluss ist einschließlich seiner Bedingungen wirksam"
        o.operativeIncludingConditions]
  | .noneEstablished .yes => .bottom
  | .noneEstablished .disputed | .disputed => fact src "Zustimmung oder deren Ersetzung ist streitig" .disputed
  | _ => gap src "Zustimmung zu genau dieser Verwendung oder einschlägiger Ersetzungsbeschluss"

def Expenditure.courtBasis (x : Expenditure) (q : JudicialRequest) : Guard := .all [
  q.considered x.link substituteSource,
  .deny (fact substituteSource "Die betreffende Verwendung ist notwendig" x.necessary)]

def Expenditure.courtMayReplace (x : Expenditure) (q : JudicialRequest) : Guard :=
  .all [x.courtBasis q,.deny (q.excluded x.link excludedSource)]

structure RetainedValue where
  key : MatterRef
  examinedAt : Moment
  referenceEnd : Moment
  legallyRelevantEndWithoutContinuation : Evidence := .unknown
  increaseCausedByThisWorkBeyondPacht : Evidence := .unknown
  increasedValueCents : Nat := 0
  deriving Repr

def RetainedValue.established (v : RetainedValue) (x : Expenditure) (src : String) : Guard :=
  let f := x.link
  if v.key != f.matter || !sameMoment v.examinedAt f.lease.asOf then
    gap src "Mehrwertprüfung ist zeitlich derselben Verwendung zugeordnet"
  else .all [fact src "Rechtlich einschlägiger Endpunkt der Pacht ohne die geprüfte Fortsetzung ist festgestellt"
      v.legallyRelevantEndWithoutContinuation,
    fact src "Gerade diese Verwendung erhöht den Wert der Pachtsache über die Pachtzeit hinaus"
      v.increaseCausedByThisWorkBeyondPacht,
    .check s!"Belegter Mehrwert beträgt {v.increasedValueCents} Cent" (0 < v.increasedValueCents)]

def Expenditure.valueBasis (x : Expenditure) (permission : Consent) (v : RetainedValue) (src : String) : Guard := .all [
  x.incurred src,.deny (fact src "Die kausale Verwendung ist notwendig" x.necessary),
  permission.applies x.link src,v.established x src]

structure PaymentAssessment where
  key : MatterRef
  assessmentTime : Moment
  referenceEnd : Moment
  fullPaymentReasonable : Evidence := .unknown
  instalmentsReasonable : Evidence := .unknown
  deriving Repr

def PaymentAssessment.unreasonableEvenInParts (p : PaymentAssessment) (x : Expenditure) (v : RetainedValue) : Guard :=
  if p.key != x.link.matter || !sameMoment p.assessmentTime x.link.lease.asOf || !sameMoment p.referenceEnd v.referenceEnd then
    gap extensionSource "Zumutbarkeit für den Verpächter betrifft Ersatz desselben Mehrwerts zum bezeichneten rechtlichen Ende"
  else .all [
    .deny (fact extensionSource "Voller Mehrwertersatz bei Ende ist dem Verpächter zumutbar" p.fullPaymentReasonable),
    .deny (fact extensionSource "Ersatz des Mehrwerts in Teilbeträgen ist dem Verpächter zumutbar" p.instalmentsReasonable)]

private def consistentLegalEnd (e : PachtEnding) (f : LandMatter) (src : String) : Guard :=
  let ending := e.proven f.lease src
  if !ending.established then ending
  else
    match f.lease.interval.ended,e.ended.when? with
    | some inPachtFile,some inEndFile =>
      if sameMoment inPachtFile inEndFile then ending
      else fact src s!"Die Akten bestimmen dasselbe rechtliche Pachtende widersprüchlich mit {inPachtFile.display} und {inEndFile.display}" .disputed
    | _,_ => ending

def Expenditure.valueReimbursement (x : Expenditure) (permission : Consent) (v : RetainedValue)
    (payment : PaymentAssessment) (ending : PachtEnding) : Guard :=
  let endProven := consistentLegalEnd ending x.link increaseSource
  .all [x.valueBasis permission v increaseSource,endProven,
    if endProven.established then .all [
      relate x.spentAt ending.ended (fun spent endAt => !endAt.noLaterThan spent)
        increaseSource "Verwendung wurde vor dem rechtlichen Pachtende vorgenommen",
      match ending.ended.when? with
      | some t => if sameMoment t v.referenceEnd then .top else gap increaseSource "Mehrwert ist für das konkret festgestellte Pachtende bewertet"
      | none => gap increaseSource "Rechtlich maßgeblicher Zeitpunkt für die Mehrwertprüfung"]
    else .top,
    .deny (payment.unreasonableEvenInParts x v)]

def Expenditure.continuation (x : Expenditure) (permission : Consent) (v : RetainedValue)
    (payment : PaymentAssessment) : Guard := .all [
  x.valueBasis permission v extensionSource,payment.unreasonableEvenInParts x v]

structure ValuationApplication where
  made : RelatedAct
  court : String
  continuationAgreementReached : Evidence := .unknown
  deriving Repr

def ValuationApplication.mayDetermine (a : ValuationApplication) (x : Expenditure) (permission : Consent)
    (v : RetainedValue) : Guard := .all [
  .check "Landwirtschaftsgericht und Antragsteller sind bezeichnet" (!a.court.isEmpty && !a.made.actor.isEmpty),
  a.made.applies x.link a.made.actor a.court valueSource "Antrag auf Mehrwertbestimmung oder Modalitäten des Ersatzes",
  x.valueBasis permission v valueSource]

def ValuationApplication.mayOrderInstalments (a : ValuationApplication) (x : Expenditure) (permission : Consent)
    (v : RetainedValue) (p : PaymentAssessment) : Guard := .all [
  a.mayDetermine x permission v,.deny (p.unreasonableEvenInParts x v)]

def ValuationApplication.mayDecideContinuation (a : ValuationApplication) (x : Expenditure) (permission : Consent)
    (v : RetainedValue) (p : PaymentAssessment) : Guard := .all [
  .check "Landwirtschaftsgericht und Antragsteller sind bezeichnet" (!a.court.isEmpty && !a.made.actor.isEmpty),
  a.made.applies x.link a.made.actor a.court extensionCourtSource "Rechtlich einschlägiger Antrag zur Fortsetzung dieses Pachtverhältnisses",
  .deny (fact extensionCourtSource "Die Parteien haben sich über die konkrete Fortsetzung geeinigt" a.continuationAgreementReached),
  x.continuation permission v p]

structure Fixture where
  link : LandMatter
  installed : Observation
  tenantEquippedPachtProperty : Evidence := .unknown
  legitimateRemovalInterest : Evidence := .unknown
  deriving Repr

def Fixture.removalRight (f : Fixture) : Guard := .all [f.link.scope removeSource,
  f.installed.seen f.link.lease.asOf "Einrichtung ist angebracht" [removeSource],
  (match f.installed.when? with
   | some t => f.link.lease.interval.includes t removeSource
   | none => gap removeSource "Einrichtung wurde während des rechtlich maßgeblichen Pachtzeitraums angebracht"),
  fact removeSource "Der Pächter hat die Pachtsache mit genau dieser Einrichtung versehen" f.tenantEquippedPachtProperty]

structure FixturePayment where
  made : RelatedAct
  adequateForThisFixture : Evidence := .unknown
  deriving Repr

def FixturePayment.averts (p : FixturePayment) (f : Fixture) : Guard := .all [f.removalRight,
  p.made.applies f.link f.link.lease.ref.landlord f.link.lease.ref.tenant buyoutSource "Angemessene Entschädigung ist tatsächlich gezahlt",
  relate f.installed p.made.event Moment.noLaterThan buyoutSource "Entschädigung gehört zur bereits angebrachten Einrichtung",
  fact buyoutSource "Die tatsächlich gezahlte Entschädigung ist für diese Einrichtung angemessen" p.adequateForThisFixture,
  .deny (fact buyoutSource "Der Pächter hat ein berechtigtes Interesse an der Wegnahme" f.legitimateRemovalInterest)]

structure RemovalExclusion where
  key : MatterRef
  agreement : Observation
  concludedBetweenPresentParties : Evidence := .unknown
  adequateCompensationProvided : Evidence := .unknown
  deriving Repr

def RemovalExclusion.effectiveInThisRespect (a : RemovalExclusion) (f : Fixture) : Guard :=
  if a.key != f.link.matter then gap exclusionSource "Ausschlussvereinbarung betrifft genau das Wegnahmerecht für diese Einrichtung"
  else .all [f.link.scope exclusionSource,
    a.agreement.seen f.link.lease.asOf "Ausschlussvereinbarung liegt vor" [exclusionSource],
    fact exclusionSource "Parteien vereinbarten den Ausschluss des konkret bezeichneten Wegnahmerechts" a.concludedBetweenPresentParties,
    fact exclusionSource "Die Vereinbarung sieht einen für dieses Wegnahmerecht angemessenen Ausgleich vor" a.adequateCompensationProvided]

def Fixture.mayExerciseRemoval (f : Fixture) (payment : FixturePayment) (agreement : RemovalExclusion) : Guard := .all [
  f.removalRight,.deny (payment.averts f),.deny (agreement.effectiveInThisRespect f)]

inductive ClaimKind where
  | landlordAlterationOrDeterioration (legallyClassified : Evidence)
  | tenantExpenditure (legallyClassified : Evidence)
  | tenantPermissionToRemoveFixture (legallyClassified : Evidence)
  | outside (legallyClassified : Evidence)
  | unknown | disputed
  deriving Repr

structure LimitationClaim where
  link : LandMatter
  holder : String
  opposing : String
  kind : ClaimKind
  aroseInPreciselyThisScope : Evidence := .unknown
  deriving Repr

def LimitationClaim.landlordClaim (c : LimitationClaim) : Guard :=
  let r := c.link.lease
  match c.kind with
  | .landlordAlterationOrDeterioration classification => .all [c.link.scope sixMonthsSource,
      .check "Verpächter ist Gläubiger, Pächter ist Schuldner" (c.holder == r.ref.landlord && c.opposing == r.ref.tenant),
      fact sixMonthsSource "Der konkrete Ersatzanspruch betrifft Änderungen oder Verschlechterungen der Pachtsache" classification,
      fact sixMonthsSource "Der Anspruch ist in diesem Umfang entstanden" c.aroseInPreciselyThisScope]
  | .unknown => gap sixMonthsSource "Einordnung als Ersatzanspruch wegen Änderung oder Verschlechterung"
  | .disputed => fact sixMonthsSource "Anspruchsart ist streitig" .disputed
  | _ => .bottom

def LimitationClaim.tenantClaim (c : LimitationClaim) : Guard :=
  let r := c.link.lease
  match c.kind with
  | .tenantExpenditure classification | .tenantPermissionToRemoveFixture classification => .all [c.link.scope sixMonthsSource,
      .check "Pächter ist Gläubiger, Verpächter ist Schuldner" (c.holder == r.ref.tenant && c.opposing == r.ref.landlord),
      fact sixMonthsSource "Aufwendungsersatz oder Gestattung der Wegnahme einer Einrichtung ist rechtlich eingeordnet" classification,
      fact sixMonthsSource "Der Anspruch ist in diesem Umfang entstanden" c.aroseInPreciselyThisScope]
  | .unknown => gap sixMonthsSource "Einordnung als Anspruch des Pächters auf Verwendungsersatz oder Gestattung der Wegnahme"
  | .disputed => fact sixMonthsSource "Anspruchsart ist streitig" .disputed
  | _ => .bottom

structure PossessionRecovery where
  key : MatterRef
  possessionRestored : Observation
  actualReceiver : String
  entitledToReceiveForLandlord : Evidence := .unknown
  firstLegalRecoveryOfThisPachtProperty : Evidence := .unknown
  deriving Repr

def PossessionRecovery.established (p : PossessionRecovery) (c : LimitationClaim) : Guard :=
  if p.key != c.link.matter then gap recoverySource "Tatsächlicher Rückerhalt dieser Pachtsache für diesen Ersatzanspruch"
  else .all [c.landlordClaim,
    p.possessionRestored.seen c.link.lease.asOf "Tatsächlicher Besitzrückerhalt der Pachtsache" [recoverySource],
    relate c.link.lease.interval.begins p.possessionRestored Moment.noLaterThan recoverySource "Besitzrückerhalt liegt seit Beginn der Pacht vor",
    if p.actualReceiver == c.link.lease.ref.landlord then .top else
      .all [.check "Empfangsperson ist bezeichnet" !p.actualReceiver.isEmpty,
        fact recoverySource "Die Person ist gerade zur Entgegennahme dieser Pachtsache für den Verpächter befugt" p.entitledToReceiveForLandlord],
    fact recoverySource "Erster rechtlich maßgeblicher Rückerhalt der konkret bezeichneten Pachtsache"
      p.firstLegalRecoveryOfThisPachtProperty]

structure ExpiryClock where
  key : MatterRef
  evaluatedAt : Moment
  calendar : CalendarTreatment
  noEffectiveAdjustment : Evidence := .unknown
  adjustedBoundary : Option (Tick × Moment) := none
  adjustedBoundaryLegallyDetermined : Evidence := .unknown
  deriving Repr

def ExpiryClock.elapsed (p : ExpiryClock) (c : LimitationClaim) (o : OriginalClock) : Guard :=
  if p.key != c.link.matter || !sameMoment p.evaluatedAt c.link.lease.asOf then
    gap sixMonthsSource "Anpassungen und Prüfungstag gehören zur Verjährung dieses einzelnen Anspruchs"
  else .all [p.calendar.confirmed sixMonthsSource,
    match o.firstLate p.calendar,(c.link.lease.asOf.tick?) with
    | some regular,some assessed =>
      if regular > assessed then .bottom
      else
        match p.adjustedBoundary with
        | none => fact sixMonthsSource "Hemmung, Neubeginn und andere wirksame Fristverlängerungen sind vollständig geklärt"
            (match p.noEffectiveAdjustment with | .yes => .yes | .disputed => .disputed | _ => .unknown)
        | some (prior,adjusted) =>
          if prior != regular then gap sixMonthsSource "Fristanpassung bezieht sich auf den exakt berechneten regulären Ablauf"
          else if p.noEffectiveAdjustment == .yes then
            fact sixMonthsSource "Nachweis der Anpassung und Befund ohne Rechtsänderung widersprechen sich" .disputed
          else match adjusted.tick? with
            | some changed =>
              if changed < regular then gap sixMonthsSource "Die eingetragene Verlängerung darf die reguläre Grenze nicht vorverlegen"
              else .all [fact sixMonthsSource "Maßgeblicher Ablauf einschließlich konkret einschlägiger Fristanpassungen rechtlich festgestellt"
                  p.adjustedBoundaryLegallyDetermined,
                .check s!"Belegte geänderte Verjährungsgrenze {adjusted.display} ist erreicht" (changed ≤ assessed)]
            | none => gap sixMonthsSource "Rechtlich angepasste kalendarische Grenze"
    | _,_ => gap sixMonthsSource "Kalendarischer Sechsmonatsablauf und genau zugeordneter Bewertungszeitpunkt"]

def LimitationClaim.landlordElapsed (c : LimitationClaim) (p : PossessionRecovery) (clock : ExpiryClock) : Guard := .all [
  p.established c,
  match p.possessionRestored.when? with
  | some t => clock.elapsed c ⟨c.link.matter.subject,t.day,.event⟩
  | none => gap recoverySource "Kalendarischer Anker des Rückerhalts der Pachtsache"]

def legalEndClock (c : LimitationClaim) (e : PachtEnding) (basis : EndDayBasis) : Guard × Option OriginalClock :=
  let id := c.link.matter.subject
  let source := tenantStartSource
  let ending := Guard.all [c.tenantClaim,consistentLegalEnd e c.link source]
  if !ending.established then (ending,none)
  else
    let (g,o) := match e.ended.when?,basis with
      | some t,.afterLegalLastDay last measured =>
        (.all [.check "Tagesablauf und erste Zeitmarke nach Beendigung stimmen überein" (t.second.val == 0 && last.addDays 1 == t.day),
          fact source "Ablauf des bezeichneten letzten Tages ist kalendarisch maßgeblich" measured],some ⟨id,last,.event⟩)
      | some t,.beginsAtMidnight measured =>
        (.all [.check "Rechtlich einschlägiges Pachtende liegt am Tagesbeginn" (t.second.val == 0),
          fact source "Tagesbeginn ist rechtlich maßgeblich" measured],some ⟨id,t.day,.dayStart⟩)
      | some t,.terminationEvent measured =>
        (fact source "Beendigungsereignis ist Ausgangspunkt im Sinne des § 187 Absatz 1" measured,some ⟨id,t.day,.event⟩)
      | _,.disputed => (fact source "Rechtlicher Anker des Pachtendes ist streitig" .disputed,none)
      | _,_ => (gap source "Kalendarischer Anker und rechtliche Einordnung des Pachtendes",none)
    (.all [ending,g],o)

def LimitationClaim.tenantElapsed (c : LimitationClaim) (e : PachtEnding) (basis : EndDayBasis) (clock : ExpiryClock) : Guard :=
  let (g,o) := legalEndClock c e basis
  .all [g,match o with | some legal => clock.elapsed c legal | none => gap tenantStartSource "Anker der Sechsmonatsfrist"]

structure ReturnLimitation where
  linkedDamages : MatterRef
  distinctReturnClaim : MatterRef
  assessedAt : Moment
  isLegallyTimeBarred : Evidence := .unknown
  expiry : Observation := .unknown
  deriving Repr

def ReturnLimitation.alsoBars (b : ReturnLimitation) (c : LimitationClaim) : Guard :=
  if b.linkedDamages != c.link.matter || b.distinctReturnClaim == c.link.matter ||
    b.distinctReturnClaim.pacht != c.link.lease.ref || b.distinctReturnClaim.subject.isEmpty ||
    !sameMoment b.assessedAt c.link.lease.asOf then
    gap dependentSource "Rückgabeanspruch muss zur selben Pachtsache, demselben Anspruchspaar und Bewertungstag gehören"
  else .all [c.landlordClaim,
    fact dependentSource "Der eigene Anspruch des Verpächters auf Rückgabe dieser Pachtsache ist verjährt" b.isLegallyTimeBarred,
    b.expiry.seen c.link.lease.asOf "Verjährungszeitpunkt des konkret bezeichneten Rückgabeanspruchs" [dependentSource],
    relate c.link.lease.conclusion b.expiry Moment.noLaterThan dependentSource "Verjährung liegt seit Abschluss dieses Vertrags vor"]

def expenditureFindings (x : Expenditure) (c : Consent) (v : RetainedValue) (p : PaymentAssessment)
    (e : PachtEnding) (q : JudicialRequest) (a : ValuationApplication) : List (Branch String) :=
  let r := x.link.lease
  let emit := fun id text sources g => branch "land-expense" id text r sources g
  let replace := x.courtMayReplace q
  let cost := match x.reimbursableCostCents with
    | some cents => s!"Der Verpächter schuldet Ersatz der notwendigen Verwendung im zugeordneten Betrag von {cents} Cent."
    | none => "Der Verpächter schuldet Ersatz der notwendigen Verwendung. Die Höhe bleibt offen."
  [emit "necessary" cost [necessarySource] x.necessaryReimbursement,
   emit "retained-value" s!"Bei Beendigung schuldet der Verpächter im geprüften Weg Ersatz des fortbestehenden Mehrwerts von {v.increasedValueCents} Cent."
      [increaseSource,extensionSource] (x.valueReimbursement c v p e),
   emit "replacement-of-consent" "Das Landwirtschaftsgericht kann die verweigerte Zustimmung auf Antrag des Pächters ersetzen."
      [substituteSource,excludedSource] replace,
   emit "replacement-excluded" "Kündigung oder Ende in weniger als drei Jahren schließt die Ersetzung dieser Zustimmung aus."
      [excludedSource] (.all [x.courtBasis q,q.excluded x.link excludedSource]),
   emit "terms-on-replacement" "Das Landwirtschaftsgericht kann den ersetzenden Beschluss mit Bedingungen und Auflagen versehen."
      [qualifiedSource] replace,
   emit "determination-of-value" "Das Landwirtschaftsgericht kann den Mehrwert der konkreten Verwendung auf Antrag bestimmen und festsetzen."
      [valueSource] (a.mayDetermine x c v),
   emit "instalments" "Das Gericht kann Teilbeträge zum Mehrwertersatz und Bedingungen ihrer Bewilligung bestimmen."
      [instalmentsSource,extensionSource] (a.mayOrderInstalments x c v p),
   emit "continuation-for-value" "Der Pächter kann Fortsetzung zu den bisherigen Bedingungen bis zur Abgeltung des Mehrwerts verlangen."
      [extensionSource] (x.continuation c v p),
   emit "court-decides-continuation" "Ohne Einigung entscheidet das Landwirtschaftsgericht auf einschlägigen Antrag über die Fortsetzung."
      [extensionCourtSource] (a.mayDecideContinuation x c v p)]

def fixtureFindings (f : Fixture) (p : FixturePayment) (a : RemovalExclusion) : List (Branch String) :=
  let r := f.link.lease
  [branch "land-expense" "removal-base" "Der Pächter hat für die von ihm angebrachte Einrichtung ein Wegnahmerecht."
     r [removeSource] f.removalRight,
   branch "land-expense" "removal-averted" "Der Verpächter wendet die Ausübung für diese Einrichtung durch angemessene tatsächliche Entschädigung ab."
     r [buyoutSource] (p.averts f) (p.made.event.when?.bind (·.tick?)),
   branch "land-expense" "removal-exclusion" "Der vereinbarte Ausschluss ist im Umfang der Angemessenheitsanforderung wirksam."
     r [exclusionSource] (a.effectiveInThisRespect f),
   branch "land-expense" "removal-exercisable" "Das Wegnahmerecht kann im konkret geprüften Fall ausgeübt werden."
     r [removeSource,buyoutSource,exclusionSource] (f.mayExerciseRemoval p a)]

def limitationFindings (c : LimitationClaim) (p : PossessionRecovery) (e : PachtEnding) (basis : EndDayBasis)
    (clock : ExpiryClock) (b : ReturnLimitation) : List (Branch String) :=
  let r := c.link.lease
  [branch "land-expense" "six-months-class" "Der bezeichnete Anspruch gehört zur gesetzlichen Sechsmonatsfrist."
    r [sixMonthsSource] (.any [c.landlordClaim,c.tenantClaim]),
   branch "land-expense" "possession-anchors-clock" "Die Frist für den Ersatzanspruch des Verpächters beginnt mit dem rechtlich maßgeblichen Rückerhalt."
    r [recoverySource] (p.established c) (p.possessionRestored.when?.bind (·.tick?)),
   branch "land-expense" "tenant-end-anchors-clock" "Die Frist für den Anspruch des Pächters beginnt mit der rechtlichen Beendigung der Pacht."
    r [tenantStartSource] (legalEndClock c e basis).1 (e.ended.when?.bind (·.tick?)),
   branch "land-expense" "landlord-period-elapsed" "Die Sechsmonatsfrist ab Besitzrückerhalt ist für den Ersatzanspruch des Verpächters abgelaufen."
    r [sixMonthsSource,recoverySource] (c.landlordElapsed p clock),
   branch "land-expense" "tenant-period-elapsed" "Die Sechsmonatsfrist ab Beendigung ist für diesen Anspruch des Pächters abgelaufen."
    r [sixMonthsSource,tenantStartSource] (c.tenantElapsed e basis clock),
   branch "land-expense" "dependent-limitation" "Mit der Verjährung des Rückgabeanspruchs verjährt auch dieser Ersatzanspruch des Verpächters."
    r [dependentSource] (b.alsoBars c) (b.expiry.when?.bind (·.tick?))]

namespace Examples
open PachtContracts.Examples (day parcel review)
open LandPachtUseChanges.Examples (link landlordAct petition request openBy)

private def afterEnd := {review with asOf := day 24,interval := {review.interval with ended := some (day 21)}}
private def termination : PachtEnding := ⟨parcel,.occurred (day 21),"Ablauf ohne Fortsetzung im konkreten Fall",.yes⟩
private def work : Expenditure := ⟨link "Drainage N73" afterEnd,.occurred (day 7),.yes,.no,some 80000⟩
private def consentAct := landlordAct work.link (.occurred (day 5))
private def consent : Consent := .landlord consentAct
private def value : RetainedValue := ⟨work.link.matter,afterEnd.asOf,day 21,.yes,.yes,60000⟩
private def reasonable : PaymentAssessment := ⟨work.link.matter,afterEnd.asOf,day 21,.yes,.yes⟩
private def stillRunning := {work with link := link "Drainage N73"}
private def requestToReplace := request stillRunning.link
private def applicableValue := {value with examinedAt := review.asOf}
private def stillReasonable := {reasonable with assessmentTime := review.asOf}
private def unaffordable := {stillReasonable with fullPaymentReasonable := .no,instalmentsReasonable := .no}
private def askedOfCourt (f : LandMatter) (agreement : Evidence := .no) : ValuationApplication :=
  ⟨petition f (.occurred (day 17)),"Landwirtschaftsgericht West",agreement⟩
private def fixture : Fixture := ⟨link "Lüftungsanlage L19" afterEnd,.occurred (day 9),.yes,.no⟩
private def actualPayment : FixturePayment := ⟨landlordAct fixture.link (.occurred (day 22)),.yes⟩
private def noExclusion : RemovalExclusion := ⟨fixture.link.matter,.absent,.no,.unknown⟩
private def inadequateExclusion : RemovalExclusion := ⟨fixture.link.matter,.occurred (day 5),.yes,.no⟩
private def date (d : Std.Time.Day.Ordinal) : Moment := ⟨Std.Time.PlainDate.ofYearMonthDayClip 2027 6 d,0⟩
private def later (whenAt : Moment) := {afterEnd with asOf := whenAt}
private def landlordClaim (t : Moment) : LimitationClaim :=
  ⟨link "Flurschaden C14" (later t),parcel.landlord,parcel.tenant,.landlordAlterationOrDeterioration .yes,.yes⟩
private def tenantClaim (t : Moment) : LimitationClaim :=
  ⟨link "Verwendungsersatz N73" (later t),parcel.tenant,parcel.landlord,.tenantExpenditure .yes,.yes⟩
private def recovered : PossessionRecovery := ⟨(landlordClaim (date 22)).link.matter,.occurred (day 22),parcel.landlord,.unknown,.yes⟩
private def regularClock (c : LimitationClaim) : ExpiryClock :=
  ⟨c.link.matter,c.link.lease.asOf,.noWorkingDayShift .yes,.yes,none,.unknown⟩
private def lapse (c : LimitationClaim) : ReturnLimitation :=
  ⟨c.link.matter,⟨parcel,"Rückgabeanspruch K25"⟩,c.link.lease.asOf,.yes,.occurred (date 21)⟩

set_option maxHeartbeats 8500000
set_option maxRecDepth 8192

theorem necessaryExpensesAndPersistentAddedValueHaveDifferentConditions :
    {work with necessary := .yes}.necessaryReimbursement.established = true ∧
    work.necessaryReimbursement.established false = true ∧
    (work.valueReimbursement consent value reasonable termination).established = true ∧
    ({work with necessary := .yes}.valueReimbursement consent value reasonable termination).established false = true ∧
    (work.valueReimbursement (.noneEstablished .yes) value reasonable termination).established false = true ∧
    openBy (work.valueReimbursement consent {value with increaseCausedByThisWorkBeyondPacht := .unknown} reasonable termination) = true := by decide

theorem courtReplacementAndPaymentModalitiesHaveSeparateConsequences :
    (stillRunning.courtMayReplace requestToReplace).established = true ∧
    (stillRunning.courtMayReplace {requestToReplace with terminationNoticeOperative := .yes}).established false = true ∧
    ((askedOfCourt stillRunning.link).mayDetermine stillRunning consent applicableValue).established = true ∧
    ((askedOfCourt stillRunning.link).mayOrderInstalments stillRunning consent applicableValue stillReasonable).established = true ∧
    ((askedOfCourt stillRunning.link).mayOrderInstalments stillRunning consent applicableValue unaffordable).established false = true ∧
    (stillRunning.continuation consent applicableValue unaffordable).established = true ∧
    ((askedOfCourt stillRunning.link .yes).mayDecideContinuation stillRunning consent applicableValue unaffordable).established false = true ∧
    ((askedOfCourt stillRunning.link).mayDecideContinuation stillRunning consent applicableValue unaffordable).established = true ∧
    openBy (stillRunning.continuation consent applicableValue {unaffordable with instalmentsReasonable := .unknown}) = true := by decide

theorem actualPaymentAndContractualExclusionAreIndependentLimitsOnFixtureRemoval :
    fixture.removalRight.established = true ∧
    (actualPayment.averts fixture).established = true ∧
    (actualPayment.averts {fixture with legitimateRemovalInterest := .yes}).established false = true ∧
    (inadequateExclusion.effectiveInThisRespect fixture).established false = true ∧
    ({inadequateExclusion with adequateCompensationProvided := .yes}.effectiveInThisRespect fixture).established = true ∧
    ({fixture with legitimateRemovalInterest := .yes}.mayExerciseRemoval actualPayment noExclusion).established = true ∧
    openBy ({fixture with legitimateRemovalInterest := .unknown}.mayExerciseRemoval actualPayment noExclusion) = true := by decide

theorem sameSixMonthPeriodRunsFromDifferentAnchors :
    let tenant := tenantClaim (date 22)
    let landlord := landlordClaim (date 22)
    let laterLandlord := landlordClaim (date 23)
    (tenant.tenantElapsed termination (.terminationEvent .yes) (regularClock tenant)).established = true ∧
    (landlord.landlordElapsed recovered (regularClock landlord)).established false = true ∧
    (laterLandlord.landlordElapsed recovered (regularClock laterLandlord)).established = true ∧
    openBy (laterLandlord.landlordElapsed {recovered with possessionRestored := .unknown} (regularClock laterLandlord)) = true ∧
    ((lapse landlord).alsoBars landlord).established = true := by decide

theorem fixtureAndExpenditureMustPrecedeAnUnambiguousPachtEnd :
    let c := tenantClaim (date 22)
    let conflicting := {termination with ended := .occurred (day 6)}
    let differentValue := {value with referenceEnd := day 6}
    let differentPayment := {reasonable with referenceEnd := day 6}
    let eval := c.tenantElapsed conflicting (.terminationEvent .yes) (regularClock c)
    let conflictingCompensation := work.valueReimbursement consent differentValue differentPayment conflicting
    let consistentFile := {work with link.lease.interval.ended := none}
    {fixture with installed := .occurred (day 21)}.removalRight.established false = true ∧
    {fixture with installed := .occurred (day 22)}.removalRight.established false = true ∧
    openBy eval = true ∧ eval.gaps.any (·.evidence == .disputed) = true ∧
    openBy conflictingCompensation = true ∧ conflictingCompensation.gaps.any (·.evidence == .disputed) = true ∧
    (consistentFile.valueReimbursement consent differentValue differentPayment conflicting).established false = true := by decide

private def demo (id description : String) (f : LandMatter) (findings : List (Branch String)) : PackageCase :=
  ⟨"LNA-" ++ id,description,findings,f.lease.asOf.tick?,[],
    ["Notwendigkeit, Mehrwert, Zumutbarkeit sowie Fristbezüge sind ausdrücklich bezeichnete fallbezogene Beurteilungen."]⟩

private def costCase (id description : String) (x : Expenditure) (c : Consent)
    (v : RetainedValue) (p : PaymentAssessment) (q : JudicialRequest) (a : ValuationApplication) : PackageCase :=
  demo id description x.link (expenditureFindings x c v p termination q a)

def cases : List PackageCase := [
  costCase "NOTWENDIGE-VERWENDUNG" "Eine notwendige Verwendung durch den Pächter ist belegt." {work with necessary := .yes}
     .unknown value reasonable requestToReplace (askedOfCourt work.link),
  costCase "MEHRWERT-BEI-ENDE" "Die nicht notwendige Drainage wurde genehmigt und lässt beim Pachtende einen belegten Mehrwert zurück."
     work consent value reasonable requestToReplace (askedOfCourt work.link),
  demo "MEHRWERT-ENDDATEN-STREITIG" "Pachtakte und Beendigungsnachweis geben verschiedene rechtliche Endzeitpunkte an. Der Ersatzanspruch bleibt wegen dieses Widerspruchs offen."
     work.link (expenditureFindings work consent {value with referenceEnd := day 6} {reasonable with referenceEnd := day 6}
       {termination with ended := .occurred (day 6)} requestToReplace (askedOfCourt work.link)),
  costCase "MEHRWERT-OFFEN" "Der Verpächter hat zugestimmt. Fortwirkender Mehrwert ist ungeklärt."
     work consent {value with increaseCausedByThisWorkBeyondPacht := .unknown} reasonable requestToReplace (askedOfCourt work.link),
  costCase "ZUSTIMMUNG-ERSETZBAR" "Der Antrag des Pächters und die Verweigerung sind belegt. Rentabilität und Zumutbarkeit sprechen für gerichtliche Ersetzung."
     stillRunning (.noneEstablished .yes) applicableValue stillReasonable requestToReplace (askedOfCourt stillRunning.link),
  costCase "ZUSTIMMUNG-NACH-KUENDIGUNG" "Die Pacht ist bereits gekündigt."
     stillRunning (.noneEstablished .yes) applicableValue stillReasonable {requestToReplace with terminationNoticeOperative := .yes}
     (askedOfCourt stillRunning.link),
  costCase "NUR-FORTSETZUNG" "Mehrwertersatz ist auch in Teilbeträgen unzumutbar. Über die Fortsetzung wurde keine Einigung erzielt."
     stillRunning consent applicableValue unaffordable requestToReplace (askedOfCourt stillRunning.link),
  costCase "EINIGUNG-UEBER-FORTSETZUNG" "Die Voraussetzungen der Fortsetzung sind belegt. Parteien haben sich über die Fortsetzung geeinigt."
     stillRunning consent applicableValue unaffordable requestToReplace (askedOfCourt stillRunning.link .yes),
  demo "WEGNAHME-ABGEWENDET" "Der Verpächter hat angemessene Entschädigung gezahlt. Berechtigtes Wegnahmeinteresse ist ausgeschlossen."
     fixture.link (fixtureFindings fixture actualPayment noExclusion),
  demo "BERECHTIGTES-WEGNAHMEINTERESSE" "Die Entschädigung ist gezahlt, aber der Pächter hat ein berechtigtes Interesse an der Wegnahme."
     fixture.link (fixtureFindings {fixture with legitimateRemovalInterest := .yes} actualPayment inadequateExclusion),
  demo "AUSSCHLUSS-GEGEN-AUSGLEICH" "Der Vertrag sieht beim Ausschluss der Wegnahme einen angemessenen Ausgleich vor."
     fixture.link (fixtureFindings fixture {actualPayment with made := {actualPayment.made with event := .absent}}
       {inadequateExclusion with adequateCompensationProvided := .yes}),
  demo "WEGNAHME-NACH-PACHTENDE" "Der ehemalige Pächter hat die Einrichtung erst nach dem rechtlich feststehenden Pachtende eingebaut."
     fixture.link (fixtureFindings {fixture with installed := .occurred (day 22)} actualPayment noExclusion),
  demo "WEGNAHMEINTERESSE-OFFEN" "Entschädigung ist gezahlt, berechtigtes Interesse des Pächters ist ungeklärt."
     fixture.link (fixtureFindings {fixture with legitimateRemovalInterest := .unknown} actualPayment noExclusion),
  let c := landlordClaim (date 22)
  demo "VERPAECHTERFRIST-LAEUFT" "Der Rückerhalt lag am Tag nach Beendigung. Für den Verpächter ist am ausgewiesenen Stichtag die Sechsmonatsfrist noch offen."
     c.link (limitationFindings c recovered termination (.terminationEvent .yes) (regularClock c) {(lapse c) with isLegallyTimeBarred := .no,expiry := .absent}),
  let c := tenantClaim (date 22)
  demo "PAECHTERFRIST-ABGELAUFEN" "Für den Anspruch des Pächters ist die Sechsmonatsfrist bereits abgelaufen. Anknüpfungspunkt ist das Pachtende."
     c.link (limitationFindings c recovered termination (.terminationEvent .yes) (regularClock c) (lapse c)),
  let c := tenantClaim (date 22)
  demo "PAECHTERFRIST-ENDDATEN-STREITIG" "Die Pachtakte und der Beendigungsnachweis nennen verschiedene Zeitpunkte für das Ende derselben Pacht."
     c.link (limitationFindings c recovered {termination with ended := .occurred (day 6)} (.terminationEvent .yes) (regularClock c) (lapse c)),
  let c := landlordClaim (date 23)
  demo "VERPAECHTERFRIST-ABGELAUFEN" "Rückerhalt der Pachtsache und Ablauf der Sechsmonatsfrist sind im konkreten Fall belegt."
     c.link (limitationFindings c recovered termination (.terminationEvent .yes) (regularClock c) {(lapse c) with isLegallyTimeBarred := .no,expiry := .absent}),
  let c := landlordClaim (date 23)
  demo "RUECKERHALT-OFFEN" "Der maßgebliche Besitzrückerhalt ist nicht bekannt."
     c.link (limitationFindings c {recovered with possessionRestored := .unknown} termination (.terminationEvent .yes)
       (regularClock c) {(lapse c) with isLegallyTimeBarred := .unknown,expiry := .unknown}),
  let c := landlordClaim (date 22)
  demo "RUECKGABEANSPRUCH-VERJAEHRT" "Der Rückgabeanspruch des Verpächters ist nach getrenntem Nachweis verjährt."
     c.link (limitationFindings c {recovered with possessionRestored := .unknown} termination (.terminationEvent .yes) (regularClock c) (lapse c))]

end Examples

def package : Package := ⟨"land-pacht-expenditures","Verwendungen, Einrichtungen und Verjährung nach §§ 590b–591b BGB",Examples.cases⟩

end GermanLegalLean.BGB.LandPachtExpenditures
