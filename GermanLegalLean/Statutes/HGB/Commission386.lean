import GermanLegalLean.Statutes.HGB.Commission384

namespace GermanLegalLean.HGB.Commission386

open BGB.AvoidanceGrounds (Observation)

abbrev rejectionSource := "hgb.386.1.1.prompt-rejection-after-execution-notice"
abbrev deemedApprovalSource := "hgb.386.1.1.approved-without-prompt-rejection"
abbrev coverSource := "hgb.386.2.1.rejection-barred-by-simultaneous-cover"
abbrev excessLossSource := "hgb.386.2.2.excess-damages-preserved"

structure Review where
  execution : Commission384.Execution
  notice : Commission384.Notice
  priceNoticeSufficient : Evidence
  bindingPriceLimit : Evidence
  pricesComparable : Evidence
  limitCents : Nat
  actualCents : Nat
  rejection : Observation
  rejectionMatchesTransaction : Evidence
  rejectionPrompt : Evidence
  sufficientTimeToRejectPassed : Evidence
  offerAccompaniesNotice : Evidence
  offeredCents : Nat
  damagesEstablished : Evidence
  damageCents : Nat
  deriving Repr

def Review.shortfall (r : Review) : Nat :=
  match r.execution.commission.direction with
  | .purchase => r.actualCents - r.limitCents
  | .sale => r.limitCents - r.actualCents
  | _ => 0

def Review.priceViolation (r : Review) : Guard := .all [
  r.execution.scope rejectionSource,
  .fact "Die Preisbestimmung des Kommittenten ist wirksam und anwendbar" r.bindingPriceLimit [rejectionSource],
  .fact "Die Preise beziehen sich auf dieselbe Währung, Bezugsmenge und Berechnungsgrundlage"
    r.pricesComparable [rejectionSource],
  .check "Das Geschäft überschreitet das Einkaufslimit oder unterschreitet das Verkaufslimit" (r.shortfall > 0)]

def Review.priceNotice (r : Review) (source : String) : Guard := .all [
  r.notice.valid r.execution source,
  .fact "Die Anzeige ermöglicht die Prüfung der Preisabweichung" r.priceNoticeSufficient [source]]

def Review.promptRejection (r : Review) : Guard := .all [
  r.priceNotice rejectionSource,
  r.rejection.seen r.execution.commission.assessment.asOf "Die Zurückweisung ist erklärt" [rejectionSource],
  Commission384.noEarlier r.notice.received r.rejection rejectionSource,
  .fact "Der Kommittent weist dieses Geschäft als nicht für seine Rechnung abgeschlossen zurück"
    r.rejectionMatchesTransaction [rejectionSource],
  .fact "Die Zurückweisung erfolgt unverzüglich auf die Anzeige" r.rejectionPrompt [rejectionSource]]

def Review.coverBarsRejection (r : Review) : Guard := .all [
  r.priceViolation, r.priceNotice coverSource,
  .fact "Das verbindliche Angebot begleitet die Ausführungsanzeige" r.offerAccompaniesNotice [coverSource],
  .check "Das Angebot deckt den vollständigen Preisunterschied" (r.offeredCents ≥ r.shortfall)]

def Review.rejected (r : Review) : Guard :=
  .all [r.priceViolation,r.promptRejection,.deny r.coverBarsRejection]

def Review.deemedApproved (r : Review) : Guard := .all [
  r.priceViolation, r.priceNotice deemedApprovalSource,
  .fact "Die Beurteilung einer unverzüglichen Reaktion ist für den Prüfzeitpunkt abgeschlossen"
    r.sufficientTimeToRejectPassed [deemedApprovalSource],
  .deny r.promptRejection]

def Review.excessDamagesPreserved (r : Review) : Guard := .all [
  r.coverBarsRejection,
  .fact "Ein eigenständig begründeter Schadensersatzanspruch besteht" r.damagesEstablished [excessLossSource],
  .check "Der festgestellte Schaden übersteigt den Preisunterschied" (r.damageCents > r.shortfall)]

end GermanLegalLean.HGB.Commission386
