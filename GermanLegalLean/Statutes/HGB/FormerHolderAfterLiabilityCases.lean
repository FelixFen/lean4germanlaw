import GermanLegalLean.Statutes.HGB.FormerHolderAfterLiability
import GermanLegalLean.Statutes.HGB.AcquirerLiabilityOnFirmContinuationCases

namespace GermanLegalLean.HGB.FormerHolderAfterLiability.Examples

open BGB (PackageCase)
open BGB.AvoidanceGrounds (Moment)
open CompanyRegister (Assessment)
open BGB.LimitationEffects (MinimumCause)


def review : Assessment := ⟨"Nachhaftung des früheren Inhabers",⟨date("2033-12-10"),0⟩,.yes⟩
def registeredAt : Moment := ⟨date("2026-03-10"),3600⟩
def lastOfTerm : Moment := ⟨date("2031-03-10"),86399⟩
def firstAfterTerm : Moment := ⟨date("2031-03-11"),0⟩
def early : Moment := ⟨date("2030-09-10"),0⟩
def inExtendedPeriod : Moment := ⟨date("2031-04-01"),0⟩
def stepArose : Moment := ⟨date("2030-10-10"),0⟩

def acquisition :=
  { AcquirerLiabilityOnFirmContinuation.Examples.takeover with
    assessment := review
    takeoverAt := .occurred registeredAt }
def debt := AcquirerLiabilityOnFirmContinuation.Examples.debt
def debtReview : ClaimReview := ⟨review,debt.id,acquisition.oldHolder,.occurred early,.no⟩
def publicDebt := { debtReview with publicLaw := .yes }
def registration : MainRegisterEntry :=
  ⟨acquisition.newHolder,acquisition.business,"Amtsgericht Kiel","Amtsgericht Kiel",.occurred registeredAt,.yes⟩
def judgment : Protection := ⟨.finalJudgment,debt.id,acquisition.oldHolder,.occurred stepArose,.yes⟩
def normalHistory : DeadlineHistory := { complete := .yes }
def ordinary : FormerHolderReview :=
  ⟨acquisition,debt,.firmContinuation .noAgreement registration,debtReview,normalHistory,[judgment],.yes⟩
def withSteps (steps : List Protection) : FormerHolderReview := { ordinary with protection := steps }
def noSteps := withSteps []
def noRegister : FormerHolderReview :=
  { ordinary with basis := .firmContinuation .noAgreement { registration with entered := .absent } }
def wrongCourt : FormerHolderReview :=
  { ordinary with basis := .firmContinuation .noAgreement { registration with court := "Amtsgericht Lübeck" } }
def wrongHolder : FormerHolderReview :=
  { ordinary with basis := .firmContinuation .noAgreement { registration with incomingHolder := "Fremder Käufer" } }
def announced : FormerHolderReview :=
  { ordinary with
    takeover := { acquisition with publicContinuityOfFirm := .no }
    basis := .customaryAnnouncement acquisition.newHolder debt.id .yes (.occurred registeredAt) }
def announcedBySeller : FormerHolderReview :=
  { announced with basis := .customaryAnnouncement acquisition.oldHolder debt.id .yes (.occurred registeredAt) }
def notCustomary : FormerHolderReview :=
  { announced with basis := .customaryAnnouncement acquisition.newHolder debt.id .no (.occurred registeredAt) }

def reachedOnLastDay : FormerHolderReview :=
  { (withSteps [{ judgment with atTime := .occurred lastOfTerm }]) with
    claim := { debtReview with dueAt := .occurred lastOfTerm } }
def lateMaturity : FormerHolderReview := { ordinary with claim := { debtReview with dueAt := .occurred firstAfterTerm } }
def latePreservation := withSteps [{ judgment with atTime := .occurred firstAfterTerm }]
def againstBuyer := withSteps [{ judgment with concernsHolder := acquisition.newHolder }]
def forOtherClaim := withSteps [{ judgment with claimId := "Andere Forderung" }]
def settlement := withSteps [{ judgment with kind := .enforceableSettlement }]
def instrument := withSteps [{ judgment with kind := .enforceableInstrument }]
def insolvencyTitle := withSteps [{ judgment with kind := .enforceableInsolvencyDetermination }]
def application := withSteps [{ judgment with kind := .enforcementApplication none .yes }]
def act := withSteps [{ judgment with kind := .enforcementAct none .yes }]
def cancellation (reason : BGB.LimitationEffects.CancellationReason) : BGB.LimitationEffects.Cancellation :=
  ⟨inExtendedPeriod.tick?.getD 0,.yes,reason,.yes⟩
def deniedEnforcementApplication :=
  withSteps [{ judgment with kind := .enforcementApplication (some (cancellation .notGranted)) .yes }]
def withdrawnApplication :=
  withSteps [{ judgment with kind := .enforcementApplication (some (cancellation .withdrawnBeforeAct)) .yes }]
def quashedAct :=
  withSteps [{ judgment with kind := .enforcementAct (some (cancellation .quashedForMissingLegalRequirements)) .yes }]
def unconfirmedCancellation := withSteps [{ judgment with kind := .enforcementAct none .unknown }]

def administrativeAct := { judgment with kind := .administrativeAct }
def publicWithAct : FormerHolderReview :=
  { (withSteps [administrativeAct]) with claim := publicDebt }
def privateWithAct := withSteps [administrativeAct]
def adminAgainstBuyer := { administrativeAct with concernsHolder := acquisition.newHolder }
def publicActLate := { administrativeAct with atTime := .occurred firstAfterTerm }
def acknowledged := { judgment with kind := .writtenAcknowledgment }
def oralOnly := { acknowledged with legalQualification := .no }
def lateAcknowledgment := { acknowledged with atTime := .occurred firstAfterTerm }
def acknowledgmentWrongClaim := { acknowledged with claimId := "Andere Forderung" }
def beforeExpiry (r : FormerHolderReview) : FormerHolderReview :=
  let earlier : Assessment := { review with asOf := early }
  { r with takeover := { r.takeover with assessment := earlier }, claim := { r.claim with assessment := earlier } }

def lawsuit : Suspension := .pursuit acquisition.oldHolder debt.id .yes
  (.direct .performanceSuit (.known date("2030-10-10"))) (.finalDecision (.known date("2031-04-10")))
def wrongLawsuit : Suspension := .pursuit acquisition.newHolder debt.id .yes
  (.direct .performanceSuit (.known date("2030-10-10"))) (.finalDecision (.known date("2031-04-10")))
def force : Suspension :=
  .forceMajeure (.known date("2031-02-01")) (.known date("2031-03-21")) (.known date("2030-09-10")) .yes .yes
def earlyForce : Suspension :=
  .forceMajeure (.known date("2027-01-01")) (.known date("2027-02-01")) (.known date("2030-09-10")) .yes .no
def capacityLimit : MinimumCause :=
  .capacity .limited .yes .no (.known date("2031-02-15")) .absentThroughAssessment
def proceduralCapacity : MinimumCause :=
  .capacity .limited .yes .yes (.known date("2031-02-15")) .absentThroughAssessment
def estateMinimum : MinimumCause :=
  .estate .yes (.known date("2031-08-01")) .absentThroughAssessment .absentThroughAssessment

def withHistory (pauses : List Suspension := []) (floors : List MinimumCause := []) : DeadlineHistory :=
  { complete := .yes, suspensions := pauses, floors := floors }
def lawsuitHistory := withHistory [lawsuit]
def forceHistory := withHistory [force]
def capacityHistory := withHistory [] [capacityLimit]
def estateHistory := withHistory [] [estateMinimum]
def withLateTitle (history : DeadlineHistory) : FormerHolderReview :=
  { (withSteps [{ judgment with atTime := .occurred inExtendedPeriod }]) with history }
def scopeOpen : FormerHolderReview := { ordinary with history := { complete := .unknown } }

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem the_deadline_requires_maturity_and_protection_before_the_end_of_the_last_day :
    ordinary.liabilityPreserved.established ∧ reachedOnLastDay.liabilityPreserved.established ∧
    lateMaturity.limitReleases.established ∧ latePreservation.limitReleases.established ∧
    noSteps.limitReleases.established ∧ (beforeExpiry noSteps).limitReleases.established false ∧
    againstBuyer.limitReleases.established ∧ forOtherClaim.limitReleases.established ∧
    settlement.liabilityPreserved.established ∧ instrument.liabilityPreserved.established ∧
    insolvencyTitle.liabilityPreserved.established ∧ application.liabilityPreserved.established ∧
    act.liabilityPreserved.established := by decide

theorem the_registered_successor_at_the_main_office_starts_the_continuation_period :
    ordinary.starts.established ∧ noRegister.starts.established false ∧
    noRegister.limitReleases.established false ∧ wrongCourt.starts.established false ∧
    wrongHolder.starts.established false := by decide

theorem only_the_acquirers_customary_announcement_starts_the_alternative_period :
    announced.starts.established ∧ announced.liabilityPreserved.established ∧
    announcedBySeller.starts.established false ∧ notCustomary.starts.established false := by decide

theorem an_administrative_act_can_preserve_only_the_public_law_claim_against_the_former_holder :
    publicWithAct.liabilityPreserved.established ∧ privateWithAct.limitReleases.established ∧
    (publicWithAct.window.hasTimelyProtection Protection.administrative publicSource).established ∧
    (privateWithAct.window.hasTimelyProtection Protection.administrative publicSource).established false ∧
    (({ publicWithAct with protection := [adminAgainstBuyer] }).window.hasTimelyProtection Protection.administrative publicSource).established false ∧
    (({ publicWithAct with protection := [publicActLate] }).window.hasTimelyProtection Protection.administrative publicSource).established false := by decide

theorem written_acknowledgment_replaces_title_but_does_not_replace_maturity :
    (withSteps [acknowledged]).liabilityPreserved.established ∧
    (withSteps [oralOnly]).limitReleases.established ∧
    (withSteps [lateAcknowledgment]).limitReleases.established ∧
    (withSteps [acknowledgmentWrongClaim]).limitReleases.established ∧
    ({ lateMaturity with protection := [acknowledged] }).limitReleases.established := by decide

theorem qualifying_litigation_and_force_majeure_can_move_the_end_of_the_period :
    (lawsuitHistory.changedBoundary debtReview registeredAt.day).established ∧
    (forceHistory.changedBoundary debtReview registeredAt.day).established ∧
    ((withHistory [wrongLawsuit]).changedBoundary debtReview registeredAt.day).established false ∧
    ((withHistory [earlyForce]).changedBoundary debtReview registeredAt.day).established false ∧
    (withLateTitle lawsuitHistory).liabilityPreserved.established ∧
    (withLateTitle forceHistory).liabilityPreserved.established := by decide

theorem lack_of_representation_and_estate_minima_apply_and_vacated_enforcement_does_not :
    (withLateTitle capacityHistory).liabilityPreserved.established ∧
    (withLateTitle estateHistory).liabilityPreserved.established ∧
    (withLateTitle (withHistory [] [proceduralCapacity])).limitReleases.established ∧
    deniedEnforcementApplication.limitReleases.established ∧ withdrawnApplication.limitReleases.established ∧
    quashedAct.limitReleases.established ∧
    !(unconfirmedCancellation.limitReleases.established || unconfirmedCancellation.limitReleases.established false) ∧
    !(scopeOpen.limitReleases.established || scopeOpen.limitReleases.established false) := by decide

private def row (id details source finding : String) (guard : Guard) : PackageCase :=
  ⟨"hgb-former-holder-" ++ id,details,
    [review.finding source [source] finding guard],review.asOf.tick?,[],[]⟩

private def timely (id details : String) (r : FormerHolderReview) : PackageCase :=
  row id details deadlineSource "Die Voraussetzungen für die Nachhaftung über die Frist hinaus liegen vor" r.liabilityPreserved

private def registerStart (id details : String) (r : FormerHolderReview) : PackageCase :=
  row id details registerSource "Die Eintragung setzt die Nachhaftungsfrist in Lauf" r.starts

private def announcementStart (id details : String) (r : FormerHolderReview) : PackageCase :=
  row id details noticeSource "Die öffentliche Kundmachung durch den Erwerber setzt die Frist in Lauf" r.starts

private def administration (id details : String) (r : FormerHolderReview) : PackageCase :=
  row id details publicSource "Ein rechtzeitiger Verwaltungsakt erhält die öffentlich-rechtliche Forderung"
    (r.window.hasTimelyProtection Protection.administrative publicSource)

private def acknowledgment (id details : String) (r : FormerHolderReview) : PackageCase :=
  row id details writtenSource "Rechtzeitige Fälligkeit und schriftliches Anerkenntnis erhalten die Haftung"
    (.all [r.window.maturityInTime,r.window.hasTimelyProtection Protection.acknowledgment writtenSource])

private def moved (id details : String) (h : DeadlineHistory) : PackageCase :=
  row id details adjustmentSource "Die nach § 26 Abs. 1 Satz 3 HGB angepasste Frist läuft später ab"
    (h.changedBoundary debtReview registeredAt.day)

private def enforcement (id details : String) (r : FormerHolderReview) : PackageCase :=
  row id details adjustmentSource "Die Vollstreckungsmaßnahme wirkt weiter gegen den früheren Inhaber" r.liabilityPreserved

def cases : List PackageCase := [
  timely "final-title-and-due" "Für die während der Frist fällige Schuld liegt ein rechtskräftiger Titel gegen den Vorinhaber vor." ordinary,
  timely "last-second" "Die Forderung wird am letzten Tag fällig und rechtzeitig tituliert." reachedOnLastDay,
  timely "later-maturity" "Die Forderung wird erst nach Fristablauf fällig." lateMaturity,
  timely "later-title" "Das Gericht stellt den Anspruch erst nach Fristablauf ohne Hemmung fest." latePreservation,
  timely "collection-not-pursued" "Für die fällige Schuld liegen keinerlei fristwahrende Maßnahmen vor." noSteps,
  timely "against-acquirer" "Nur gegen den Erwerber liegt ein Titel vor." againstBuyer,
  timely "different-claim" "Die Maßnahme betrifft eine andere Forderung." forOtherClaim,
  timely "enforceable-settlement" "Der fristgerechte Vergleich ist vollstreckbar." settlement,
  timely "enforceable-instrument" "Die Forderung ist rechtzeitig in vollstreckbarer Urkunde festgestellt." instrument,
  timely "enforceable-insolvency-determination" "Die Feststellung im Insolvenzverfahren hat die Forderung rechtzeitig vollstreckbar gemacht." insolvencyTitle,
  timely "nonreversed-enforcement-application" "Ein rechtzeitiger, nicht zurückgenommener Vollstreckungsantrag liegt vor." application,
  timely "nonreversed-enforcement-act" "Eine rechtzeitige Vollstreckungshandlung liegt vor und ist wirksam geblieben." act,
  registerStart "new-holder-main-register" "Der Erwerber ist für die Firma beim Registergericht der Hauptniederlassung eingetragen." ordinary,
  registerStart "no-registration" "Der Erwerber wurde dort noch nicht eingetragen." noRegister,
  registerStart "branch-court" "Nur ein anderes Registergericht hat die Eintragung vorgenommen." wrongCourt,
  registerStart "different-holder" "Der Eintrag betrifft einen anderen Erwerber." wrongHolder,
  announcementStart "announcement-by-buyer" "Der Erwerber gibt die Schuldübernahme bei geänderter Firma handelsüblich bekannt." announced,
  announcementStart "announcement-by-seller" "Nur der Veräußerer gibt eine Schuldübernahme bekannt." announcedBySeller,
  announcementStart "noncustomary-announcement" "Die Bekanntgabe erfolgt außerhalb der handelsüblichen Form." notCustomary,
  administration "public-law-act" "Die Behörde erlässt rechtzeitig einen Verwaltungsakt über die öffentliche Verbindlichkeit des Vorinhabers." publicWithAct,
  administration "private-claim-not-enough" "Die Forderung ist privatrechtlich." privateWithAct,
  administration "administrative-act-against-new-holder" "Der Verwaltungsakt richtet sich nur gegen den neuen Inhaber."
    { publicWithAct with protection := [adminAgainstBuyer] },
  administration "administrative-act-after-expiry" "Der Verwaltungsakt wird erst nach Ablauf der Frist erlassen."
    { publicWithAct with protection := [publicActLate] },
  acknowledgment "recognized-in-writing" "Der frühere Inhaber erkennt die fällige Forderung rechtzeitig schriftlich an." (withSteps [acknowledged]),
  acknowledgment "recognized-orally" "Das Anerkenntnis hat keine Schriftform." (withSteps [oralOnly]),
  acknowledgment "recognition-late" "Das schriftliche Anerkenntnis liegt erst nach Fristablauf vor." (withSteps [lateAcknowledgment]),
  acknowledgment "different-claim-acknowledged" "Der Wortlaut des Anerkenntnisses betrifft eine andere Forderung." (withSteps [acknowledgmentWrongClaim]),
  acknowledgment "recognition-with-late-maturity" "Das schriftliche Anerkenntnis liegt vor, doch die Forderung wird verspätet fällig."
    { lateMaturity with protection := [acknowledged] },
  moved "litigation-suspension" "Ein rechtzeitig eingeleitetes Verfahren gegen den früheren Inhaber hemmt den Fristlauf." lawsuitHistory,
  moved "litigation-against-buyer" "Ein allein gegen den Erwerber betriebenes Verfahren hemmt diese Frist nicht." (withHistory [wrongLawsuit]),
  moved "force-majeure-final-six-months" "Höhere Gewalt verhindert die Rechtsverfolgung im maßgeblichen letzten Sechsmonatszeitraum." forceHistory,
  moved "force-majeure-too-early" "Das Hindernis endet vor den letzten sechs Monaten." (withHistory [earlyForce]),
  moved "capacity-minimum" "Die beschränkt geschäftsfähige Person erhält erst kurz vor Fristablauf eine Vertretung." capacityHistory,
  moved "procedural-capacity" "Für die Forderung besteht Prozessfähigkeit, sodass die Ablaufhemmung nicht greift." (withHistory [] [proceduralCapacity]),
  moved "estate-minimum" "Die Annahme der Erbschaft setzt eine gesonderte Mindestdauer vor dem Ablauf." estateHistory,
  moved "suspension-history-open" "Die Hemmungsgeschichte ist noch nicht ausreichend festgestellt." scopeOpen.history,
  enforcement "valid-enforcement" "Eine rechtzeitige Vollstreckungshandlung bleibt wirksam." act,
  enforcement "denied-enforcement-application" "Dem Vollstreckungsantrag wurde nicht stattgegeben." deniedEnforcementApplication,
  enforcement "withdrawn-enforcement-application" "Der Antrag wurde vor der Vollstreckung zurückgenommen." withdrawnApplication,
  enforcement "quashed-enforcement-act" "Eine Vollstreckungsmaßnahme wurde wegen fehlender Voraussetzungen aufgehoben." quashedAct,
  enforcement "enforcement-cancellation-open" "Die mögliche Aufhebung der Vollstreckung ist nicht abschließend geklärt." unconfirmedCancellation
]

end GermanLegalLean.HGB.FormerHolderAfterLiability.Examples

namespace GermanLegalLean.HGB.FormerHolderAfterLiability

def package : BGB.Package :=
  ⟨"former-holder-after-liability","Nachhaftung des früheren Geschäftsinhabers nach § 26 HGB",Examples.cases⟩

end GermanLegalLean.HGB.FormerHolderAfterLiability
