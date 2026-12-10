import GermanLegalLean.Statutes.BGB.MarriageImpediments
import GermanLegalLean.Statutes.BGB.Deadlines

namespace GermanLegalLean.BGB.ForeignMinorMarriages

open MarriageImpediments (Key)

abbrev scopeSource := "bgb.1305.1.1.foreign-marriage-and-under-sixteen-beneficiary"
abbrev familySource := "bgb.1305.1.1.1.family-maintenance-while-cohabiting"
abbrev shortSource := "bgb.1305.1.1.2.maintenance-before-three-years-apart"
abbrev longSource := "bgb.1305.1.1.3.maintenance-after-three-years-or-judicial-determination"
abbrev equivalentDatesSource := "bgb.1305.1.2.corresponding-divorce-dates"
abbrev successionSource := "bgb.1305.1.3.maintenance-on-debtor-death"
abbrev ranksSource := "bgb.1305.1.4.maintenance-priority-regimes"
abbrev bothMinorsSource := "bgb.1305.1.5.no-maintenance-analogy-if-both-under-sixteen"
abbrev cureSource := "bgb.1305.2.1.cure-by-domestic-remarriage"
abbrev certificateSource := "bgb.1305.2.2.no-marriage-eligibility-certificate"
abbrev retroSource := "bgb.1305.2.3.effects-date-back-to-original-wedding"
abbrev thirdMarriageSource := "bgb.1305.2.4.1.interim-marriage-blocks-retroactivity"
abbrev decisionSource := "bgb.1305.2.4.2.judicial-determination-blocks-retroactivity"
abbrev paternitySource := "bgb.1305.3.marital-paternity-after-retroactive-cure"
abbrev childDecisionSource := "bgb.1305.3.1.final-paternity-or-adoption-decision"
abbrev recognitionSource := "bgb.1305.3.2.effective-recognition-of-paternity"
abbrev furtherGroundSource := "bgb.1305.4.additional-invalidity-excludes-all-preceding-paragraphs"

private def fact (refs : List String) (label : String) (e : Evidence) : Guard := .fact label e refs

private def emit (id subject outcome : String) (refs : List String) (g : Guard)
    (atTime : Tick) : Branch String :=
  ⟨id, refs.eraseDups, subject, outcome, g, if g.established then some atTime else none⟩

private def precedes (label : String) (refs : List String) (a b : Tick) : Guard :=
  if a == b then fact refs (label ++ " · Reihenfolge am gleichen Zeitpunkt ist offen") .unknown
  else .check label (a < b)

structure IntroductoryActTransition where
  bornBefore22July1999 : Evidence := .unknown
  foreignMarriageValidAndMaintainedUntilAdulthood : Evidence := .unknown
  neitherHadHabitualResidenceInGermanyBeforeThatAdulthood : Evidence := .unknown
  deriving Repr

def IntroductoryActTransition.excludesInvalidity (t : IntroductoryActTransition) (refs : List String) : Guard :=
  .any [fact refs "Die minderjährige Person wurde vor dem 22. Juli 1999 geboren (Art. 229 § 44 Abs. 4 Nr. 1 EGBGB)"
    t.bornBefore22July1999,
    .all [
      fact refs "Die nach ausländischem Recht wirksame Ehe wurde bis zur Volljährigkeit dieser Person geführt"
        t.foreignMarriageValidAndMaintainedUntilAdulthood,
      fact refs "Seit Eheschließung hatte bis dahin keiner gewöhnlichen Aufenthalt in Deutschland (Art. 229 § 44 Abs. 4 Nr. 2 EGBGB)"
        t.neitherHadHabitualResidenceInGermanyBeforeThatAdulthood]]

inductive InvalidityGround where
  | underBgb | underIntroductoryAct
  | underIntroductoryActWithTransitionReview (first second : IntroductoryActTransition)
  | outside | unknown | disputed
  deriving Repr

structure ForeignMarriage where
  initial : MarriageImpediments.Case
  celebratedAbroad : Evidence := .unknown
  firstAgeAtWedding : Option Nat := none
  secondAgeAtWedding : Option Nat := none
  ageBasedInvalidity : InvalidityGround := .unknown
  independentlyInvalid : Evidence := .unknown
  deriving Repr

def ForeignMarriage.firstUnderSixteen (m : ForeignMarriage) : Guard :=
  PersonFacts.ageTest {completedAge := m.firstAgeAtWedding} m.initial.atTime "erste Person unter sechzehn" (· < 16)

def ForeignMarriage.secondUnderSixteen (m : ForeignMarriage) : Guard :=
  PersonFacts.ageTest {completedAge := m.secondAgeAtWedding} m.initial.atTime "zweite Person unter sechzehn" (· < 16)

def ForeignMarriage.basics (m : ForeignMarriage) (refs : List String) : Guard := .all [
  m.initial.scope refs,
  fact refs "Die ursprüngliche Eheschließung fand im Ausland statt" m.celebratedAbroad,
  .any [m.firstUnderSixteen, m.secondUnderSixteen],
  match m.ageBasedInvalidity with
  | .underBgb | .underIntroductoryAct => .top
  | .underIntroductoryActWithTransitionReview first second => .any [
      .all [m.firstUnderSixteen, .deny (first.excludesInvalidity refs)],
      .all [m.secondUnderSixteen, .deny (second.excludesInvalidity refs)]]
  | .outside => .bottom
  | .unknown => fact refs "Genau diese Ehe ist nach § 1303 Satz 2 BGB oder Art. 13 Abs. 3 Nr. 1 EGBGB unwirksam" .unknown
  | .disputed => fact refs "Der genannte altersbezogene Unwirksamkeitsgrund ist streitig" .disputed]

def ForeignMarriage.scope (m : ForeignMarriage) (refs : List String) : Guard :=
  .all [m.basics refs, .deny (fact [furtherGroundSource]
    "Genau diese Ehe ist auch aus einem anderen Grund unwirksam" m.independentlyInvalid)]

def ForeignMarriage.exclusionRule (m : ForeignMarriage) : Branch String :=
  emit "1305-further-invalidity-excludes-the-remedial-regime" m.initial.key.marriage
    "Der zusätzliche Unwirksamkeitsgrund schließt die Anwendung von § 1305 Absätzen 1 bis 3 aus."
    [furtherGroundSource]
    (.all [m.basics [furtherGroundSource], fact [furtherGroundSource]
      "Genau diese Ehe ist auch aus einem anderen Grund unwirksam" m.independentlyInvalid]) m.initial.atTime

structure History (α : Type) where
  entries : List α := []
  completeForTheIssueAndCutoff : Evidence := .unknown
  deriving Repr

private def History.existsEstablished (h : History α) (test : α → Guard)
    (refs : List String) : Guard :=
  .any (h.entries.map test ++ [fact refs "Die zugeordnete Ereignisliste schließt weitere einschlägige Ereignisse aus"
    (absentEvidence h.completeForTheIssueAndCutoff)])

structure CourtDecision where
  marriage : Key
  id : String
  effectiveAt : Tick
  judiciallyDeterminedInvalidityOfThisMarriage : Evidence := .unknown
  deriving Repr

private def CourtDecision.qualifies (d : CourtDecision) (m : ForeignMarriage)
    (refs : List String) : Guard := .all [
  .check "Entscheidung und konkret bezeichnete ursprüngliche Ehe stimmen überein"
    (d.marriage == m.initial.key && !d.id.isEmpty),
  precedes "Die Entscheidung folgt der ursprünglichen Eheschließung" refs m.initial.atTime d.effectiveAt,
  fact refs "Eine beachtliche gerichtliche Feststellung der Unwirksamkeit genau dieser Ehe ist wirksam"
    d.judiciallyDeterminedInvalidityOfThisMarriage]

inductive LivingSituation where
  | cohabiting (likeMarried : Evidence)
  | apart (separatedAt : Tick) (stillContinuouslyApart : Evidence)
      (threeYearPoint : Option Tick) (legallyCalculatedPoint : Evidence)
  | other | unknown | disputed
  deriving Repr

structure MaintenanceReview where
  marriage : Key
  claimant : String
  checkedAt : Tick
  life : LivingSituation
  court : History CourtDecision := {}
  partiesWereNotValidlyMarriedToEachOtherAtTheCheckedTime : Evidence := .unknown
  deriving Repr

def MaintenanceReview.scope (r : MaintenanceReview) (m : ForeignMarriage) : Guard :=
  let refs := [scopeSource, bothMinorsSource, furtherGroundSource]
  .all [m.scope refs,
    .check "Unterhaltsprüfung gehört zu derselben Ehe und einem erfassten Zeitpunkt"
      (r.marriage == m.initial.key && m.initial.atTime ≤ r.checkedAt && r.checkedAt ≤ m.initial.asOf),
    fact refs "Die Beteiligten waren zum beurteilten Zeitpunkt weiterhin nicht wirksam miteinander verheiratet"
      r.partiesWereNotValidlyMarriedToEachOtherAtTheCheckedTime,
    .any [
      .all [.check "Die erste Person ist anspruchstellend" (r.claimant == m.initial.key.first),
        m.firstUnderSixteen, .deny m.secondUnderSixteen],
      .all [.check "Die zweite Person ist anspruchstellend" (r.claimant == m.initial.key.second),
        m.secondUnderSixteen, .deny m.firstUnderSixteen]]]

def MaintenanceReview.courtByReview (r : MaintenanceReview) (m : ForeignMarriage) : Guard :=
  let refs := [longSource, equivalentDatesSource]
  r.court.existsEstablished (fun d => .all [d.qualifies m refs,
    .check "Gerichtliche Feststellung war im geprüften Zeitpunkt bereits wirksam" (d.effectiveAt ≤ r.checkedAt)]) refs

private def MaintenanceReview.courtBefore (r : MaintenanceReview) (m : ForeignMarriage) (cutoff : Tick) : Guard :=
  let refs := [equivalentDatesSource]
  r.court.existsEstablished (fun d => .all [d.qualifies m refs,
    .check "Gerichtliche Feststellung war bereits vor diesem Zeitpunkt wirksam" (d.effectiveAt < cutoff)]) refs

private def MaintenanceReview.apartSince (r : MaintenanceReview) (m : ForeignMarriage)
    (start : Tick) (continuous : Evidence) : Guard := .all [
  .check "Trennung liegt im geprüften Zeitraum" (m.initial.atTime ≤ start && start ≤ r.checkedAt),
  fact [shortSource, longSource] "Ununterbrochenes Getrenntleben seit dem bezeichneten Zeitpunkt" continuous]

private def MaintenanceReview.reachedThreeYearPoint (r : MaintenanceReview) (m : ForeignMarriage)
    (cutoff : Tick) (includeCutoff : Bool) : Guard :=
  let refs := [longSource]
  match r.life with
  | .apart start continuous deadline legal => .all [
      r.apartSince m start continuous,
      match deadline, legal with
      | some t, .yes =>
        if start < t then .check
          (if includeCutoff then "Der Dreijahreszeitraum war bis zum Vergleichszeitpunkt vollendet"
            else "Der Dreijahreszeitraum war vor dem Vergleichszeitpunkt vollendet")
          (if includeCutoff then t ≤ cutoff else t < cutoff)
        else fact refs "Rechtlich nachvollziehbarer Dreijahresablauf nach Beginn der Trennung" .unknown
      | _, .disputed => fact refs "Kalendermäßiger Dreijahresablauf ist streitig" .disputed
      | _, _ => fact refs "Rechtlich festgestellter kalendermäßiger Dreijahresablauf" .unknown]
  | .cohabiting _ | .other => .bottom
  | .unknown => fact refs "Lebenssituation in Bezug auf dreijähriges Getrenntleben" .unknown
  | .disputed => fact refs "Lebenssituation in Bezug auf dreijähriges Getrenntleben" .disputed

def MaintenanceReview.threeYears (r : MaintenanceReview) (m : ForeignMarriage) : Guard :=
  r.reachedThreeYearPoint m r.checkedAt true

def MaintenanceReview.separated (r : MaintenanceReview) (m : ForeignMarriage) : Guard :=
  match r.life with
  | .apart start continuous _ _ => r.apartSince m start continuous
  | .cohabiting _ | .other => .bottom
  | .unknown => fact [shortSource] "Getrenntleben" .unknown
  | .disputed => fact [shortSource] "Getrenntleben" .disputed

def MaintenanceReview.family (r : MaintenanceReview) (m : ForeignMarriage) : Guard :=
  .all [r.scope m, .deny (r.courtByReview m),
    match r.life with
    | .cohabiting proof => fact [familySource] "Zusammenleben wie in ehelicher Lebensgemeinschaft" proof
    | .apart .. | .other => .bottom
    | .unknown => fact [familySource] "Zusammenleben wie in ehelicher Lebensgemeinschaft" .unknown
    | .disputed => fact [familySource] "Zusammenleben wie in ehelicher Lebensgemeinschaft" .disputed]

def MaintenanceReview.short (r : MaintenanceReview) (m : ForeignMarriage) : Guard :=
  .all [r.scope m, r.separated m, .deny (r.threeYears m), .deny (r.courtByReview m)]

def MaintenanceReview.long (r : MaintenanceReview) (m : ForeignMarriage) : Guard :=
  .all [r.scope m, .any [r.threeYears m, r.courtByReview m]]

def maintenanceRules (m : ForeignMarriage) (r : MaintenanceReview) : List (Branch String) :=
  let early := .any [r.family m, r.short m]
  [
    emit "1305-family-maintenance-regime" r.claimant
      "Die §§ 1360 bis 1360b über Familienunterhalt sind entsprechend anzuwenden."
      [scopeSource, familySource] (r.family m) r.checkedAt,
    emit "1305-short-separation-maintenance-regime" r.claimant
      "Die §§ 1361 und 1586 über Trennungsunterhalt und seine Beendigung sind entsprechend anzuwenden."
      [scopeSource, shortSource] (r.short m) r.checkedAt,
    emit "1305-post-marital-maintenance-regime" r.claimant
      "Die §§ 1569 bis 1583 sowie 1585 bis 1586b über nachehelichen Unterhalt sind entsprechend anzuwenden."
      [scopeSource, longSource] (r.long m) r.checkedAt,
    emit "1305-family-or-short-separation-priorities" r.claimant
      "Die Haftungsrangfolgen der §§ 1608 und 1609 gelten entsprechend."
      [ranksSource] early r.checkedAt,
    emit "1305-post-marital-maintenance-priorities" r.claimant
      "Die Haftungsrangfolge des § 1584 gilt entsprechend."
      [ranksSource] (r.long m) r.checkedAt,
    emit "1305-both-were-under-sixteen-excludes-maintenance-analogy" m.initial.key.marriage
      "Bei zwei ursprünglich unter sechzehnjährigen Personen greift die Unterhaltsanalogie des § 1305 Absatz 1 Satz 1 nicht."
      [bothMinorsSource] (.all [m.scope [bothMinorsSource], m.firstUnderSixteen, m.secondUnderSixteen]) m.initial.atTime]

def equivalentDates (m : ForeignMarriage) (r : MaintenanceReview) : List (Branch String) :=
  let refs := [equivalentDatesSource]
  let courtDates := r.court.entries.map fun d =>
    emit "1305-judicial-determination-equivalent-to-divorce" d.id
      "Die gerichtliche Feststellung ist das früheste hier einschlägige Ereignis, das für den Unterhalt der Scheidung gleichsteht."
      refs (.all [r.scope m, d.qualifies m refs,
        .check "Gerichtliche Feststellung liegt bis zum Prüfzeitpunkt" (d.effectiveAt ≤ r.checkedAt),
        .deny (r.courtBefore m d.effectiveAt),
        .deny (r.reachedThreeYearPoint m d.effectiveAt false)]) d.effectiveAt
  let separationDates := match r.life with
    | .apart start continuous boundary _ =>
      let filing := emit "1305-separation-equivalent-to-divorce-pendency" r.claimant
        "Der Zeitpunkt der Trennung entspricht dem Eintritt der Rechtshängigkeit des Scheidungsantrags."
        refs (.all [r.scope m, r.apartSince m start continuous, .deny (r.courtBefore m start)]) start
      match boundary with
      | some t => [filing, emit "1305-three-year-point-equivalent-to-divorce" r.claimant
          "Der Ablauf des Dreijahreszeitraums ist das früheste hier einschlägige Ereignis, das für den Unterhalt der Scheidung gleichsteht."
          refs (.all [r.scope m, r.threeYears m, .deny (r.courtBefore m t)]) t]
      | none => [filing]
    | _ => []
  separationDates ++ courtDates

structure MaintenanceDebtorDeath where
  marriage : Key
  debtor : String
  occurredAt : Tick
  actualDeathOfThisDebtor : Evidence := .unknown
  maintenanceObligationAtDeath : Evidence := .unknown
  deriving Repr

def deathRule (m : ForeignMarriage) (r : MaintenanceReview) (d : MaintenanceDebtorDeath) :
    Branch String :=
  let refs := [successionSource]
  let scope := .all [
    .any [r.family m, r.short m, r.long m],
    .check "Der verstorbene Unterhaltsschuldner ist der andere Beteiligte; sein Tod liegt im geprüften Zeitraum"
      (d.marriage == m.initial.key && m.initial.key.contains d.debtor && d.debtor != r.claimant &&
        r.checkedAt ≤ d.occurredAt && d.occurredAt ≤ m.initial.asOf),
    fact refs "Der bezeichnete Unterhaltsverpflichtete ist gestorben" d.actualDeathOfThisDebtor,
    fact refs "Die konkrete Unterhaltspflicht gegenüber der bezeichneten Person bestand beim Tod"
      d.maintenanceObligationAtDeath]
  emit "1305-debtor-death-applies-1586b-excludes-1615" r.claimant
    "Für den Tod des Unterhaltspflichtigen gilt § 1586b. § 1615 findet auf diesen Fall keine Anwendung."
    refs scope d.occurredAt

structure RenewalPlan where
  original : Key
  intended : Key
  scheduledAt : Tick
  intendedInGermany : Evidence := .unknown
  firstAge : PersonFacts := {}
  secondAge : PersonFacts := {}
  ageFactsConcernTheTwoPartiesAtRenewal : Evidence := .unknown
  deriving Repr

def RenewalPlan.qualifies (p : RenewalPlan) (m : ForeignMarriage) : Guard :=
  let refs := [cureSource, certificateSource, furtherGroundSource]
  .all [m.scope refs,
    .check "Die erneute Eheschließung betrifft dieselben beiden Personen und liegt nach der ersten Eheschließung"
      (p.original == m.initial.key && p.intended.marriage != m.initial.key.marriage && !p.intended.marriage.isEmpty &&
        m.initial.key.contains p.intended.first && m.initial.key.contains p.intended.second &&
        p.intended.first != p.intended.second && m.initial.atTime < p.scheduledAt),
    fact refs "Die erneute Eheschließung soll im Inland stattfinden" p.intendedInGermany,
    fact refs "Vollendetes Alter ist den beiden Beteiligten für den vorgesehenen Zeitpunkt zugeordnet"
      p.ageFactsConcernTheTwoPartiesAtRenewal,
    p.firstAge.adult p.scheduledAt, p.secondAge.adult p.scheduledAt]

def certificateRule (m : ForeignMarriage) (p : RenewalPlan) : Branch String :=
  emit "1305-no-marriage-eligibility-certificate-for-renewal" p.intended.marriage
    "Für die so vorbereitete erneute Eheschließung sind die Beteiligten vom Ehefähigkeitszeugnis befreit."
    [certificateSource] (p.qualifies m) m.initial.asOf

structure Renewal where
  plan : RenewalPlan
  validMarriageActuallyCelebratedAsPlanned : Evidence := .unknown
  deriving Repr

def Renewal.cures (r : Renewal) (m : ForeignMarriage) : Guard := .all [
  r.plan.qualifies m,
  .check "Die erneute Eheschließung fand bis zum Beurteilungszeitpunkt statt" (r.plan.scheduledAt ≤ m.initial.asOf),
  fact [cureSource] "Die erneute Eheschließung ist genau wie bezeichnet wirksam im Inland erfolgt"
    r.validMarriageActuallyCelebratedAsPlanned]

structure ThirdMarriage where
  original : Key
  wedding : String
  member : String
  thirdParty : String
  occurredAt : Tick
  legallyCelebratedMarriage : Evidence := .unknown
  deriving Repr

def ThirdMarriage.qualifies (t : ThirdMarriage) (m : ForeignMarriage) (r : Renewal) : Guard :=
  let refs := [thirdMarriageSource]
  .all [
    .check "Die Zwischenheirat verknüpft einen Beteiligten mit einer dritten Person"
      (t.original == m.initial.key && m.initial.key.contains t.member && !t.thirdParty.isEmpty &&
        !m.initial.key.contains t.thirdParty && !t.wedding.isEmpty &&
        t.wedding != m.initial.key.marriage && t.wedding != r.plan.intended.marriage),
    precedes "Die Zwischenheirat folgt auf die ursprüngliche Eheschließung" refs m.initial.atTime t.occurredAt,
    precedes "Die Zwischenheirat liegt vor der erneuten Eheschließung" refs t.occurredAt r.plan.scheduledAt,
    fact refs "Einer der Beteiligten hat mit der dritten Person die bezeichnete Ehe geschlossen"
      t.legallyCelebratedMarriage]

structure RetroactivityReview where
  interimMarriages : History ThirdMarriage := {}
  court : History CourtDecision := {}
  deriving Repr

def RetroactivityReview.interimMarriage (q : RetroactivityReview) (m : ForeignMarriage) (r : Renewal) : Guard :=
  q.interimMarriages.existsEstablished (·.qualifies m r) [thirdMarriageSource]

def RetroactivityReview.priorDecision (q : RetroactivityReview) (m : ForeignMarriage) (r : Renewal) : Guard :=
  let refs := [decisionSource]
  q.court.existsEstablished (fun d => .all [d.qualifies m refs,
    precedes "Gerichtliche Feststellung liegt vor der erneuten Eheschließung" refs d.effectiveAt r.plan.scheduledAt]) refs

def RetroactivityReview.retroactive (q : RetroactivityReview) (m : ForeignMarriage) (r : Renewal) : Guard :=
  .all [r.cures m, .deny (q.interimMarriage m r), .deny (q.priorDecision m r)]

def renewalRules (m : ForeignMarriage) (r : Renewal) (q : RetroactivityReview) : List (Branch String) :=
  let subject := m.initial.key.marriage
  let newTime := r.plan.scheduledAt
  [
    emit "1305-domestic-renewal-cures-initial-marriage" subject
      "Die Ehe wurde durch die wirksame erneute Eheschließung im Inland geheilt."
      [cureSource] (r.cures m) newTime,
    emit "1305-effects-date-back-to-original-wedding" subject
      "Für die Rechtsfolgen der Ehe ist vorbehaltlich besonderer Grenzen der Tag der ersten, unwirksamen Eheschließung maßgeblich."
      [retroSource] (q.retroactive m r) m.initial.atTime,
    emit "1305-interim-marriage-excludes-retroactivity" subject
      "Die zwischenzeitliche Eheschließung mit einer dritten Person schließt die Rückwirkung auch bei späterer Auflösung aus."
      [thirdMarriageSource] (.all [r.cures m, q.interimMarriage m r]) newTime,
    emit "1305-judicial-determination-excludes-retroactivity" subject
      "Die gerichtliche Feststellung der Unwirksamkeit schließt die Rückwirkung aus."
      [decisionSource] (.all [r.cures m, q.priorDecision m r]) newTime]

inductive InterimPropertyAct where
  | dispositionOfAssetsAsAWhole | obligationToDisposeOfAssetsAsAWhole
  | dispositionOfHouseholdGoods | obligationToDisposeOfHouseholdGoods
  | other | unknown | disputed
  deriving Repr

def InterimPropertyAct.qualifies (a : InterimPropertyAct) : Guard :=
  let refs := [retroSource]
  match a with
  | .dispositionOfAssetsAsAWhole | .obligationToDisposeOfAssetsAsAWhole
  | .dispositionOfHouseholdGoods | .obligationToDisposeOfHouseholdGoods => .top
  | .other => .bottom
  | .unknown => fact refs "Gegenstand und rechtliche Art des Geschäfts nach Art. 229 § 68 EGBGB sind geprüft" .unknown
  | .disputed => fact refs "Gegenstand oder rechtliche Art des Geschäfts nach Art. 229 § 68 EGBGB sind streitig" .disputed

structure PreReformTransaction where
  marriage : Key
  actor : String
  id : String
  performedAt : Tick
  legalDate : Deadlines.Date
  kind : InterimPropertyAct
  performedByThisPartyWhileStillNotValidlyMarried : Evidence := .unknown
  dateLegallyEstablishedForThisAct : Evidence := .unknown
  deriving Repr

def PreReformTransaction.qualifies (a : PreReformTransaction) (m : ForeignMarriage) (r : Renewal) : Guard :=
  let refs := [retroSource, cureSource]
  let transitionDay := Std.Time.PlainDate.ofYearMonthDayClip 2024 7 1
  .all [r.cures m,
    .check "Das Geschäft ist einem Beteiligten und genau der später geheilten Ehe zugeordnet"
      (a.marriage == m.initial.key && m.initial.key.contains a.actor && !a.id.isEmpty),
    precedes "Das Geschäft folgt auf die unwirksame Eheschließung" refs m.initial.atTime a.performedAt,
    precedes "Das Geschäft liegt vor der erneuten Eheschließung" refs a.performedAt r.plan.scheduledAt,
    fact refs "Das Geschäft ist vom bezeichneten Beteiligten eingegangen worden, als er noch nicht wirksam verheiratet war"
      a.performedByThisPartyWhileStillNotValidlyMarried,
    a.kind.qualifies,
    match a.dateLegallyEstablishedForThisAct with
    | .yes => .check "Das Geschäft ist vor dem 1. Juli 2024 erfolgt" (compare a.legalDate transitionDay == .lt)
    | .disputed => fact refs "Kalendertag des Geschäfts ist streitig" .disputed
    | _ => fact refs "Kalendertag des Geschäfts ist rechtlich zugeordnet" .unknown]

def preReformTransactionRule (m : ForeignMarriage) (r : Renewal) (a : PreReformTransaction) : Branch String :=
  emit "1305-article-229-section-68-excludes-1365-and-1369-for-protected-transaction" a.id
    "Art. 229 § 68 EGBGB schließt nach der Heilung die Anwendung der §§ 1365 und 1369 auf dieses Altgeschäft aus."
    [retroSource, cureSource] (a.qualifies m r) a.performedAt

inductive ChildStatusKind where
  | finalPaternityDecision | finalAdoptionDecision | effectiveAcknowledgment | other | unknown | disputed
  deriving BEq, Repr

structure ChildStatus where
  child : String
  record : String
  effectiveAt : Tick
  kind : ChildStatusKind
  acquiredThisLegalEffect : Evidence := .unknown
  deriving Repr

structure ChildReview where
  child : String
  marriage : Key
  mother : String
  potentialLegalFather : String
  bornAt : Tick
  identifiedBirthAndMaternity : Evidence := .unknown
  requirementsOfMaritalPaternityApartFromMarriage : Evidence := .unknown
  earlierStatuses : History ChildStatus := {}
  deriving Repr

def ChildReview.scope (c : ChildReview) (m : ForeignMarriage) (r : Renewal) : Guard :=
  let refs := [paternitySource]
  .all [
    .check "Geburt und beide bezeichneten Personen gehören zum geprüften Anwendungsfall"
      (!c.child.isEmpty && c.marriage == m.initial.key && m.initial.key.contains c.mother &&
        m.initial.key.contains c.potentialLegalFather && c.mother != c.potentialLegalFather),
    .check "Geburt liegt ab dem Tag der ursprünglichen Eheschließung" (m.initial.atTime ≤ c.bornAt),
    precedes "Geburt folgt zeitlich vor der erneuten Eheschließung" refs c.bornAt r.plan.scheduledAt,
    fact refs "Geburt und rechtliche Mutterschaft der bezeichneten Person sind festgestellt" c.identifiedBirthAndMaternity,
    fact refs "Weitere Voraussetzungen der Vaterschaft nach § 1592 Nr. 1 sind geprüft"
      c.requirementsOfMaritalPaternityApartFromMarriage]

def ChildReview.priorStatus (c : ChildReview) (r : Renewal)
    (kinds : List ChildStatusKind) (refs : List String) : Guard :=
  c.earlierStatuses.existsEstablished (fun s => .all [
    .check "Der frühere Vorgang betrifft genau dieses Kind" (s.child == c.child && !s.record.isEmpty),
    precedes "Rechtskraft bzw. Wirksamkeit liegt vor der erneuten Eheschließung" refs
      s.effectiveAt r.plan.scheduledAt,
    fact refs "Der bezeichnete Vorgang hat für dieses Kind die rechtliche Wirkung erlangt"
      s.acquiredThisLegalEffect,
    match s.kind with
    | .unknown => fact refs "Art des früheren Vorgangs" .unknown
    | .disputed => fact refs "Art des früheren Vorgangs" .disputed
    | known => .check "Art des früheren Vorgangs entspricht dem Ausschlussgrund" (kinds.contains known)]) refs

def paternityRules (m : ForeignMarriage) (r : Renewal) (q : RetroactivityReview) (c : ChildReview) :
    List (Branch String) :=
  let basis := .all [c.scope m r, q.retroactive m r]
  let decision := c.priorStatus r [.finalPaternityDecision, .finalAdoptionDecision] [childDecisionSource]
  let recognition := c.priorStatus r [.effectiveAcknowledgment] [recognitionSource]
  [
    emit "1305-marital-paternity-from-retroactive-cure" c.child
      "Die Vaterschaft folgt für dieses Kind aus § 1592 Nr. 1 aufgrund der rückwirkend geheilten Ehe."
      [paternitySource] (.all [basis, .deny decision, .deny recognition]) c.bornAt,
    emit "1305-final-paternity-or-adoption-decision-blocks-marital-paternity" c.child
      "Für dieses Kind schließt die bereits rechtskräftige Vaterschafts- oder Annahmeentscheidung die Vaterschaft aufgrund rückwirkender Heilung aus."
      [childDecisionSource] (.all [basis, decision]) r.plan.scheduledAt,
    emit "1305-effective-acknowledgment-blocks-marital-paternity" c.child
      "Für dieses Kind schließt die bereits wirksame Vaterschaftsanerkennung die Vaterschaft aufgrund rückwirkender Heilung aus."
      [recognitionSource] (.all [basis, recognition]) r.plan.scheduledAt]

namespace Examples

private def closed (entries : List α := []) : History α := ⟨entries, .yes⟩
private def marriage : ForeignMarriage :=
  ⟨⟨⟨"Auslandsehe A", "Noa", "Levi"⟩, 10, 200, .yes, .yes⟩, .yes, some 15, some 20, .underIntroductoryAct, .no⟩
private def review (life : LivingSituation) (asOf : Tick := 100)
    (court : History CourtDecision := closed []) : MaintenanceReview :=
  ⟨marriage.initial.key, marriage.initial.key.first, asOf, life, court, .yes⟩
private def livingTogether := review (.cohabiting .yes)
private def separate (atTime : Tick) := review (.apart 50 .yes (some 120) .yes) atTime
private def finding : CourtDecision := ⟨marriage.initial.key, "Feststellung B", 90, .yes⟩
private def courtBeforeThreeYears : MaintenanceReview := {separate 100 with court := closed [finding]}
private def death : MaintenanceDebtorDeath := ⟨marriage.initial.key, marriage.initial.key.second, 102, .yes, .yes⟩
private def plan : RenewalPlan :=
  ⟨marriage.initial.key, ⟨"Inlandsehe C", "Levi", "Noa"⟩, 160, .yes,
    {completedAge := some 24}, {completedAge := some 19}, .yes⟩
private def renewed : Renewal := ⟨plan, .yes⟩
private def clearForRetroactivity : RetroactivityReview := ⟨closed [], closed []⟩
private def intervening : ThirdMarriage :=
  ⟨marriage.initial.key, "Zwischenehe D", "Levi", "Kaya", 110, .yes⟩
private def transaction : PreReformTransaction :=
  ⟨marriage.initial.key, marriage.initial.key.first, "Verpflichtung T1", 115,
    Std.Time.PlainDate.ofYearMonthDayClip 2024 6 30, .obligationToDisposeOfHouseholdGoods, .yes, .yes⟩
private def child : ChildReview :=
  ⟨"Kind F", marriage.initial.key, "Noa", "Levi", 85, .yes, .yes, closed []⟩
private def statusEvent (kind : ChildStatusKind) : ChildStatus :=
  ⟨child.child, "Statusbeleg S", 130, kind, .yes⟩

private def holds (rows : List (Branch String)) (id : String) (polarity : Bool := true) : Bool :=
  rows.any fun row => row.id == id && row.guard.established polarity

private def datesAt (rows : List (Branch String)) (id : String) (time : Tick) : Bool :=
  rows.any fun row => row.id == id && row.eventAt == some time

private def undecided (g : Guard) : Bool := !g.established && !g.established false

set_option maxHeartbeats 8500000
set_option maxRecDepth 12000

theorem the_qualified_under_sixteen_party_uses_the_maintenance_regime_for_the_proven_stage :
    (livingTogether.family marriage).established = true ∧
    ((separate 119).short marriage).established = true ∧
    ((separate 120).short marriage).established false = true ∧
    ((separate 120).long marriage).established = true ∧
    (courtBeforeThreeYears.long marriage).established = true ∧
    (courtBeforeThreeYears.short marriage).established false = true ∧
    ({livingTogether with claimant := marriage.initial.key.second}.scope marriage).established false = true ∧
    let unknownThreshold := review (.apart 50 .yes (some 120) .no)
    (unknownThreshold.short marriage).established = false ∧
    (unknownThreshold.short marriage).established false = false := by decide

theorem dates_ranks_and_the_debtor_death_follow_the_article_one_regimes :
    datesAt (equivalentDates marriage (separate 120)) "1305-separation-equivalent-to-divorce-pendency" 50 = true ∧
    datesAt (equivalentDates marriage (separate 120)) "1305-three-year-point-equivalent-to-divorce" 120 = true ∧
    datesAt (equivalentDates marriage courtBeforeThreeYears) "1305-judicial-determination-equivalent-to-divorce" 90 = true ∧
    holds (maintenanceRules marriage (separate 119)) "1305-family-or-short-separation-priorities" = true ∧
    holds (maintenanceRules marriage (separate 120)) "1305-post-marital-maintenance-priorities" = true ∧
    (deathRule marriage livingTogether death).supported = true ∧
    (deathRule marriage (separate 100) death).supported = true ∧
    (deathRule marriage livingTogether {death with debtor := marriage.initial.key.first}).guard.established false = true := by decide

theorem the_earlier_applicable_judicial_or_three_year_event_determines_the_divorce_equivalent :
    let courtRef := "1305-judicial-determination-equivalent-to-divorce"
    let elapsedRef := "1305-three-year-point-equivalent-to-divorce"
    let earlyCourt := {separate 150 with court := closed [finding]}
    let lateCourt := {separate 150 with court := closed [{finding with effectiveAt := 130}]}
    datesAt (equivalentDates marriage earlyCourt) courtRef 90 = true ∧
    holds (equivalentDates marriage earlyCourt) elapsedRef false = true ∧
    datesAt (equivalentDates marriage lateCourt) elapsedRef 120 = true ∧
    holds (equivalentDates marriage lateCourt) courtRef false = true := by decide

theorem two_originally_underage_parties_exclude_maintenance_and_another_ground_excludes_all_remedies :
    let both := {marriage with secondAgeAtWedding := some 14}
    let extra := {marriage with independentlyInvalid := .yes}
    (livingTogether.scope both).established false = true ∧
    (renewed.cures both).established = true ∧
    (livingTogether.scope extra).established false = true ∧
    (certificateRule extra plan).guard.established false = true ∧
    (renewed.cures extra).established false = true ∧
    holds (paternityRules extra renewed clearForRetroactivity child)
      "1305-marital-paternity-from-retroactive-cure" false = true := by decide

theorem certificate_exemption_precedes_cure_and_the_domestic_renewal_requires_adulthood :
    let pending := {marriage with initial.asOf := 150}
    let tooYoung := {plan with secondAge := {completedAge := some 17}}
    (certificateRule pending plan).supported = true ∧
    (renewed.cures pending).established false = true ∧
    ({renewed with plan := tooYoung}.cures marriage).established false = true ∧
    ({renewed with plan.intendedInGermany := .no}.cures marriage).established false = true ∧
    (renewed.cures {marriage with ageBasedInvalidity := .underBgb}).established = true := by decide

theorem retroactivity_anchors_to_the_original_wedding_and_has_separate_exceptions :
    let third := {clearForRetroactivity with interimMarriages := closed [intervening]}
    let court := {clearForRetroactivity with court := closed [finding]}
    let other := {clearForRetroactivity with court := closed [{finding with marriage.marriage := "Andere Ehe"}]}
    let ambiguous := {clearForRetroactivity with
      interimMarriages := closed [{intervening with occurredAt := marriage.initial.atTime}]}
    datesAt (renewalRules marriage renewed clearForRetroactivity) "1305-effects-date-back-to-original-wedding" 10 = true ∧
    (third.retroactive marriage renewed).established false = true ∧
    (court.retroactive marriage renewed).established false = true ∧
    (other.retroactive marriage renewed).established = true ∧
    (renewed.cures marriage).established = true ∧
    undecided (ambiguous.retroactive marriage renewed) ∧
    (({} : RetroactivityReview).retroactive marriage renewed).established = false ∧
    (({} : RetroactivityReview).retroactive marriage renewed).established false = false := by decide

theorem article_229_protects_only_its_pre_reform_transactions_after_a_qualifying_cure :
    let checked : IntroductoryActTransition := ⟨.no, .yes, .no⟩
    let exemptFromInvalidity := {checked with neitherHadHabitualResidenceInGermanyBeforeThatAdulthood := .yes}
    let exemptByAge := {checked with bornBefore22July1999 := .yes}
    let eligible := {marriage with ageBasedInvalidity := .underIntroductoryActWithTransitionReview checked checked}
    let excepted := {marriage with ageBasedInvalidity := .underIntroductoryActWithTransitionReview exemptFromInvalidity checked}
    let earlyBirth := {marriage with ageBasedInvalidity := .underIntroductoryActWithTransitionReview exemptByAge checked}
    let cut := Std.Time.PlainDate.ofYearMonthDayClip 2024 7 1
    (preReformTransactionRule eligible renewed transaction).supported = true ∧
    (preReformTransactionRule excepted renewed transaction).guard.established false = true ∧
    (preReformTransactionRule earlyBirth renewed transaction).guard.established false = true ∧
    (preReformTransactionRule eligible renewed {transaction with legalDate := cut}).guard.established false = true ∧
    (preReformTransactionRule eligible renewed {transaction with kind := .other}).guard.established false = true ∧
    undecided (preReformTransactionRule eligible renewed {transaction with dateLegallyEstablishedForThisAct := .unknown}).guard := by
  decide

theorem previous_child_status_blocks_marital_paternity_only_for_that_child_and_when_effective :
    let id := "1305-marital-paternity-from-retroactive-cure"
    let rows (statuses : List ChildStatus) :=
      paternityRules marriage renewed clearForRetroactivity {child with earlierStatuses := closed statuses}
    datesAt (rows []) id 85 = true ∧
    holds (rows [statusEvent .finalPaternityDecision]) id false = true ∧
    holds (rows [statusEvent .finalAdoptionDecision]) id false = true ∧
    holds (rows [statusEvent .effectiveAcknowledgment]) id false = true ∧
    holds (rows [{statusEvent .effectiveAcknowledgment with child := "Anderes Kind"}]) id = true ∧
    holds (rows [{statusEvent .finalAdoptionDecision with acquiredThisLegalEffect := .no}]) id = true ∧
    holds (rows [{statusEvent .finalAdoptionDecision with effectiveAt := 170}]) id = true := by decide

private def demo (id text : String) (rows : List (Branch String))
    (m : ForeignMarriage := marriage) : PackageCase :=
  ⟨"FMM-" ++ id, text, rows, some m.initial.asOf, [], []⟩

def cases : List PackageCase := [
  demo "COHABITATION" "Die allein ursprünglich unter sechzehnjährige Person lebt weiter in eheähnlicher Gemeinschaft."
    (maintenanceRules marriage livingTogether),
  demo "SEPARATION-BEFORE-THREE-YEARS" "Die ununterbrochene Trennung hat die kalendermäßige Dreijahresgrenze noch nicht erreicht."
    (maintenanceRules marriage (separate 119) ++ equivalentDates marriage (separate 119)),
  demo "THREE-YEAR-BOUNDARY" "Die Dreijahresgrenze ist am geprüften Zeitpunkt erreicht."
    (maintenanceRules marriage (separate 120) ++ equivalentDates marriage (separate 120)),
  demo "JUDICIAL-DETERMINATION" "Die Unwirksamkeit ist schon vor Abschluss des Dreijahreszeitraums festgestellt."
    (maintenanceRules marriage courtBeforeThreeYears ++ equivalentDates marriage courtBeforeThreeYears),
  demo "EARLIER-DIVORCE-EQUIVALENT" "Die gerichtliche Feststellung war vor dem inzwischen ebenfalls belegten Dreijahresablauf wirksam."
    (equivalentDates marriage {separate 150 with court := closed [finding]}),
  demo "DEATH-WHILE-DUTY-EXISTS" "Der andere Beteiligte stirbt bei fortbestehender Unterhaltspflicht aus einer Lebensgemeinschaft oder kurzer Trennung."
    [deathRule marriage livingTogether death, deathRule marriage (separate 100) death],
  let m := {marriage with secondAgeAtWedding := some 14}
  demo "BOTH-UNDER-SIXTEEN" "Beide Beteiligten waren ursprünglich unter sechzehn und sind bei der erneuten Eheschließung volljährig."
    (maintenanceRules m livingTogether ++ renewalRules m renewed clearForRetroactivity) m,
  let m := {marriage with initial.asOf := 150}
  demo "PROSPECTIVE-RENEWAL" "Die Voraussetzungen der geplanten Inlandseheschließung sind geprüft. Die erneute Eheschließung steht zeitlich noch aus."
    (certificateRule m plan :: renewalRules m renewed clearForRetroactivity) m,
  demo "RETROACTIVE-RENEWAL" "Die erneute Eheschließung ist wirksam. Beide Ausschlusstatbestände der Rückwirkung sind überprüft."
    (renewalRules marriage renewed clearForRetroactivity ++ paternityRules marriage renewed clearForRetroactivity child),
  demo "INTERIM-MARRIAGE" "Einer der Beteiligten ging zwischen den Eheschließungen eine mittlerweile beendete Ehe mit einer dritten Person ein."
    (renewalRules marriage renewed {clearForRetroactivity with interimMarriages := closed [intervening]}),
  demo "INTERIM-MARRIAGE-SAME-TIME" "Die Eheschließung mit einer dritten Person und die ursprüngliche Ehe tragen im Befund dieselbe Zeitmarke."
    (renewalRules marriage renewed {clearForRetroactivity with
      interimMarriages := closed [{intervening with occurredAt := marriage.initial.atTime}]}),
  demo "PROTECTED-PRE-REFORM-TRANSACTION" "Vor dem 1. Juli 2024 ging ein damals nicht wirksam Verheirateter eine Verpflichtung zur Verfügung über Haushaltsgegenstände ein."
    [preReformTransactionRule marriage renewed transaction],
  demo "ON-REFORM-DATE" "Die gleichartige Verpflichtung erfolgte am 1. Juli 2024."
    [preReformTransactionRule marriage renewed
      {transaction with legalDate := Std.Time.PlainDate.ofYearMonthDayClip 2024 7 1}],
  let d : IntroductoryActTransition := ⟨.no, .yes, .yes⟩
  let m := {marriage with ageBasedInvalidity := .underIntroductoryActWithTransitionReview d d}
  demo "TRANSITION-EXCLUDES-INVALIDITY" "Die nach ausländischem Recht wirksame Ehe wurde ohne gewöhnlichen Aufenthalt in Deutschland bis zur Volljährigkeit geführt."
    (preReformTransactionRule m renewed transaction :: maintenanceRules m livingTogether) m,
  demo "NO-RETROACTIVITY-AFTER-DETERMINATION" "Die gerichtliche Feststellung der Unwirksamkeit lag schon vor der wirksamen erneuten Eheschließung."
    (renewalRules marriage renewed {clearForRetroactivity with court := closed [finding]}),
  demo "FINAL-DETERMINATION-OR-ADOPTION" "Für dasselbe Kind liegt vor der erneuten Eheschließung eine rechtskräftige gerichtliche Statusentscheidung vor."
    (paternityRules marriage renewed clearForRetroactivity {child with earlierStatuses := closed [statusEvent .finalAdoptionDecision]}),
  demo "RECOGNITION-OF-PATERNITY" "Die Vaterschaftsanerkennung für das bezeichnete Kind wurde bereits vor der erneuten Eheschließung wirksam."
    (paternityRules marriage renewed clearForRetroactivity {child with earlierStatuses := closed [statusEvent .effectiveAcknowledgment]}),
  let m := {marriage with independentlyInvalid := .yes}
  demo "FURTHER-INVALIDITY" "Ein zusätzlicher eigener Unwirksamkeitsgrund betrifft dieselbe Ehe."
    (m.exclusionRule :: (maintenanceRules m livingTogether ++ renewalRules m renewed clearForRetroactivity)) m,
  demo "UNVERIFIED-SEPARATION-BOUNDARY" "Die Trennung ist nachgewiesen. Das Ende des Dreijahreszeitraums ist rechtlich noch nicht festgestellt."
    (maintenanceRules marriage (review (.apart 50 .yes (some 120) .no)))]

end Examples

def package : Package :=
  ⟨"foreign-minor-marriages", "Folgen und Heilung unwirksamer Minderjährigenehen (§ 1305 BGB)", Examples.cases⟩

end GermanLegalLean.BGB.ForeignMinorMarriages
