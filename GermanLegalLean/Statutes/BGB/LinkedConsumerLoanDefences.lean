import GermanLegalLean.Statutes.BGB.LinkedConsumerLoanContracts

namespace GermanLegalLean.BGB.LinkedConsumerLoanDefences

open LinkedConsumerLoanContracts (LinkReview)
open Obligations (Datum)
open PerformanceBreach (Occurrence)
open WorkContracts (fact gap)

abbrev defenceSource := "bgb.359.1.1.withhold-matching-part-of-loan-repayment"
abbrev amendmentSource := "bgb.359.1.2.exclude-amendment-after-loan-agreement"
abbrev cureSource := "bgb.359.1.3.wait-for-failure-of-available-cure"
abbrev instrumentsSource := "bgb.359.2.1.exclude-financing-of-financial-instruments"

structure Amendment where
  supply : String
  parties : String × String
  event : Occurrence
  thisObjectionCreatedByAmendment : Evidence := .unknown
  afterSupplyConclusionAtSharedMark : Evidence := .unknown
  amendmentAfterLoanAtSharedMark : Evidence := .unknown
  deriving Repr

inductive Origin where
  | originalTerms (proved : Evidence)
  | amendment (change : Amendment)
  | unknown | disputed
  deriving Repr

def Origin.laterAgreement (origin : Origin) (f : LinkReview) : Guard := match origin with
  | .originalTerms actual => .deny (fact amendmentSource "Einwendung beruht bereits auf dem ursprünglichen Vertrag"
      (if actual == .no then .unknown else actual))
  | .amendment change =>
    let supplier := f.pair.supply.contract
    let loan := f.pair.loan.contract
    if change.supply != supplier.id || change.parties != (supplier.customer,supplier.business) || change.event.name.isEmpty then
      gap amendmentSource "Vertragsänderung betraf den konkreten finanzierten Vertrag und seine Beteiligten"
    else if change.event.established == .yes && change.event.atTime < supplier.atTime then
      fact amendmentSource "Die als Vertragsänderung erfasste Vereinbarung liegt vor Abschluss des bezeichneten Vertrags" .disputed
    else .all [
      change.event.observed f.pair.supply.asOf "Später vereinbarte Vertragsänderung" [amendmentSource],
      fact amendmentSource "Gerade die geprüfte Einwendung beruht auf der bezeichneten Vertragsänderung" change.thisObjectionCreatedByAmendment,
      if change.event.atTime == supplier.atTime then
        fact amendmentSource "Der Liefervertrag war innerhalb derselben Zeitmarke bei der Änderung bereits geschlossen"
          change.afterSupplyConclusionAtSharedMark
      else .top,
      if change.event.atTime == loan.atTime then
        fact amendmentSource "Die Vertragsänderung wurde bei gleicher Zeitmarke tatsächlich nach dem Darlehensabschluss vereinbart"
          change.amendmentAfterLoanAtSharedMark
      else .check "Die Vertragsänderung wurde nach Darlehensabschluss vereinbart" (loan.atTime < change.event.atTime)]
  | .unknown => gap amendmentSource "Ursprung und Zeitpunkt der die Einwendung tragenden Vertragsregel"
  | .disputed => fact amendmentSource "Ursprung und Zeitpunkt der Einwendung sind streitig" .disputed

structure FailureOfCure where
  supply : String
  item : String
  failure : Occurrence
  failedAsRequiredForThisObjection : Evidence := .unknown
  afterSupplyConclusionAtSharedMark : Evidence := .unknown
  deriving Repr

inductive CureAssessment where
  | noClaim (confirmed : Evidence)
  | claimExists (failure : Option FailureOfCure) (provedCureClaim : Evidence)
  | unknown | disputed
  deriving Repr

def CureAssessment.permitsDefence (a : CureAssessment) (f : LinkReview) (item : String) : Guard :=
  match a with
  | .noClaim proof => fact cureSource "Ein Anspruch auf Nacherfüllung steht für diese Einwendung nicht zur Verfügung"
      (if proof == .no then .unknown else proof)
  | .claimExists documented claim => .all [fact cureSource "Verbraucher kann im bezeichneten Leistungsstreit Nacherfüllung verlangen" claim,
      match documented with
      | none => gap cureSource "Rechtlich maßgebliches Fehlschlagen der geschuldeten Nacherfüllung"
      | some d => .all [.check "Fehlschlagen gehört zu demselben Vertrag und betroffenen Leistungsgegenstand"
          (d.supply == f.pair.supply.contract.id && d.item == item && !d.failure.name.isEmpty),
        d.failure.observed f.pair.supply.asOf "Fehlschlagen der zugeordneten Nacherfüllung" [cureSource],
        if d.failure.atTime == f.pair.supply.contract.atTime then
          fact cureSource "Die Nacherfüllung schlug innerhalb derselben Zeitmarke erst nach Abschluss des Liefervertrags fehl"
            d.afterSupplyConclusionAtSharedMark
        else .check "Die Nacherfüllung schlug nach Abschluss des Liefervertrags fehl"
          (f.pair.supply.contract.atTime < d.failure.atTime),
        fact cureSource "Nacherfüllung ist im erforderlichen gesetzlichen Sinne für diese Einwendung fehlgeschlagen"
          d.failedAsRequiredForThisObjection]]
  | .unknown => gap cureSource "Anspruch auf Nacherfüllung und Stand seiner Erfüllung"
  | .disputed => fact cureSource "Nacherfüllungsanspruch oder Fehlschlagen ist streitig" .disputed

structure Objection where
  loan : String
  supply : String
  item : String
  responseToSeller : String
  allowsRefusalAgainstThisSupplier : Evidence := .unknown
  extentCents : Datum Nat := .unknown
  unpaidLoanCents : Datum Nat := .unknown
  origin : Origin := .unknown
  cure : CureAssessment := .unknown
  outstandingRepaymentOtherwiseEstablished : Evidence := .unknown
  deriving Repr

def Objection.individuallyApplicable (o : Objection) (f : LinkReview) : Guard := .all [
  f.linked,f.scopeFor defenceSource .linked359,
  .check "Einwendung betrifft die konkret geschuldete Leistung des Lieferunternehmers und genau das aktuelle Darlehen"
    (o.loan == f.pair.loan.contract.id && o.supply == f.pair.supply.contract.id &&
      !o.item.isEmpty && o.responseToSeller == f.pair.supply.contract.business),
  f.pair.matchesPerformance defenceSource o.item,
  fact defenceSource "Verbraucher könnte seine Leistung aufgrund dieser Einwendung gegenüber seinem Lieferunternehmer verweigern"
    o.allowsRefusalAgainstThisSupplier]

def Objection.amendmentExcludes (o : Objection) (f : LinkReview) : Guard :=
  .all [o.individuallyApplicable f,o.origin.laterAgreement f]

def Objection.waitsForCure (o : Objection) (f : LinkReview) : Guard :=
  match o.cure with
  | .claimExists _ proof => .all [o.individuallyApplicable f,fact cureSource "Der Verbraucher hat einen Anspruch auf Nacherfüllung" proof]
  | .noClaim proof => .all [o.individuallyApplicable f,.deny (fact cureSource "Kein Nacherfüllungsanspruch ist bestätigt"
      (if proof == .no then .unknown else proof))]
  | .unknown => gap cureSource "Nacherfüllungsanspruch des Verbrauchers im konkreten Leistungsstreit"
  | .disputed => fact cureSource "Nacherfüllungsanspruch ist streitig" .disputed

def Objection.excludedByFinancialInstrumentPurchase (o : Objection) (f : LinkReview) : Guard := .all [
  o.individuallyApplicable f,
  fact instrumentsSource "Genau dieses Darlehen finanziert den Erwerb von Finanzinstrumenten" f.pair.purchasesFinancialInstruments]

def Objection.repaysOutstandingAmount (o : Objection) : Guard :=
  match o.unpaidLoanCents with
  | .found amount => .check "Von der konkret geschuldeten Darlehensrückzahlung steht ein positiver Betrag aus" (0 < amount)
  | .unknown => fact defenceSource "Ein positiver Rückzahlungsbetrag ist trotz offener Höhe noch geschuldet"
      o.outstandingRepaymentOtherwiseEstablished
  | .disputed => fact defenceSource "Der ausstehende Rückzahlungsbetrag ist widersprüchlich belegt" .disputed

def Objection.canWithhold (o : Objection) (f : LinkReview) : Guard := .all [
  o.individuallyApplicable f,o.repaysOutstandingAmount,
  .check "Der rechtlich geprüfte Einwendungsumfang ist gegebenenfalls positiv" (o.extentCents.value?.all (0 < ·)),
  .deny (o.amendmentExcludes f),o.cure.permitsDefence f o.item,
  .deny (o.excludedByFinancialInstrumentPurchase f)]

def Objection.withheldAmount (o : Objection) (f : LinkReview) : Guard × Option Nat :=
  let checked := Guard.all [o.canWithhold f,
    o.extentCents.checked "Wert des ganz oder teilweise abwehrbaren Betrags in Cent" [defenceSource] (fun amount =>
    o.unpaidLoanCents.checked "Verbleibende konkret geprüfte Darlehensforderung in Cent" [defenceSource] (fun outstanding =>
      .check "Geschuldeter Darlehensbetrag und abwehrbarer Umfang sind positiv" (0 < min amount outstanding)))]
  (checked,if checked.established then min <$> o.extentCents.value? <*> o.unpaidLoanCents.value? else none)

end GermanLegalLean.BGB.LinkedConsumerLoanDefences
