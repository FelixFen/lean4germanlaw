import GermanLegalLean.Statutes.BGB.SuccessiveInheritanceAdministration
import GermanLegalLean.Statutes.BGB.UsufructDutiesAndEnd
import GermanLegalLean.Statutes.BGB.PerformanceStandards

namespace GermanLegalLean.BGB.SuccessiveInheritanceProtection

open InheritanceAcceptance (Observed)
open SuccessiveInheritance (Link Matter)
open SuccessiveInheritanceAssets (Estate Asset AssetKind)

private def extraordinaryId := "bgb.2126.1.extraordinary-capital-burdens-not-borne-by-initial-heir"
private def extraordinaryCrossId := "bgb.2126.2.corresponding-reimbursement-under-2124"
private def extraordinaryOutlayRef := "bgb.2124.2.2.reimbursement-on-successive-fall-for-own-funds"
private def informationId := "bgb.2127.1.information-on-estate-where-serious-violation-suspected"
private def securityId := "bgb.2128.1.1.security-on-risk-of-serious-impairment"
private def substituteId := "bgb.2128.2.1.corresponding-security-administration-under-1052"
private def titleId := "bgb.1052.1.1.administration-instead-of-security"
private def periodId := "bgb.1052.1.2.court-period-and-timely-security"
private def timelyId := "bgb.1052.1.2.timely-security-bars-order"
private def superviseId := "bgb.1052.2.1.court-supervision"
private def eligibleId := "bgb.1052.2.2.owner-eligible-as-administrator"
private def liftId := "bgb.1052.3.1.lift-after-late-security"
private def lossId := "bgb.2129.1.1.withdrawal-of-administration-removes-disposition-power"
private def trafficId := "bgb.2129.2.1.protection-of-derivation-from-unauthorized-person"
private def debtorId := "bgb.2129.2.2.withdrawal-opposable-to-debtor-on-knowledge-or-service"
private def reversalId := "bgb.2129.2.3.same-conditions-for-reversal-opposability"
private def surrenderId := "bgb.2130.1.1.surrender-estate-in-properly-managed-condition"
private def farmId := "bgb.2130.1.2.farm-and-agricultural-estate-return-analogies"
private def accountId := "bgb.2130.2.1.accounting-on-demand"
private def fruitValueRef := "bgb.596a.1.1.fruit-value-reference-for-successive-inheritance"
private def harvestRiskRef := "bgb.596a.1.2.harvest-risk-reference-for-successive-inheritance"
private def fruitOutlayRef := "bgb.596a.2.1.seasonal-cost-reference-for-successive-inheritance"
private def timberValueRef := "bgb.596a.3.1.standing-wood-reference-for-successive-inheritance"
private def excessTimberRef := "bgb.596a.3.2.excess-felling-reference-for-successive-inheritance"
private def remainingDamageRef := "bgb.596a.3.3.further-loss-reference-for-successive-inheritance"
private def leaveStockRef := "bgb.596b.1.1.retaining-supplies-reference-for-successive-inheritance"
private def stockValueRef := "bgb.596b.2.1.additional-stock-value-reference-for-successive-inheritance"
private def careId := "bgb.2131.1.personal-standard-of-care-in-estate-management"
private def grossNegligenceRef := "bgb.277.1.gross-negligence"
private def wearId := "bgb.2132.1.ordinary-use-wear-not-attributable"
private def exemptionRef := "bgb.2136.1.testamentary-exemption-for-specified-limits-reference"
private def surrenderLimitRef := "bgb.2138.1.1.remaining-assets-reference-for-surrender"

private def fact (label : String) (value : Evidence) (refs : List String) : Guard := .fact label value refs
private def gap (label : String) (refs : List String) (value : Evidence := .unknown) : Guard :=
  fact label (if value == .disputed then .disputed else .unknown) refs
private def order (a b : Option Tick) (strict : Bool) (label : String) (refs : List String) : Guard :=
  match a, b with
  | some early, some late => if strict && early == late then gap (label ++ " · Reihenfolge an gemeinsamer Zeitmarke ist geklärt") refs
      else .check s!"{label}, t={early}, t={late}" (if strict then early < late else early ≤ late)
  | _, _ => gap label refs
private def branch (id subject outcome : String) (refs : List String) (guard : Guard)
    (time : Option Tick := none) : Branch String := ⟨id, refs, subject, outcome, guard, if guard.established then time else none⟩

inductive ExemptionArea where
  | information | securityAndAdministration | accounting | managementCare
  deriving Repr, BEq

structure Exemption where
  link : Link
  actor : String
  area : ExemptionArea
  subject : String
  atTime : Tick
  established : Evidence := .unknown
  deriving Repr

def Exemption.within (record : Option Exemption) (e : Estate) (area : ExemptionArea) (id : String) (t : Tick) : Guard :=
  match record with
  | some r =>
    if r.link == e.matter.link && r.actor == e.holder && r.area == area && r.subject == id && r.atTime == t then
      fact "Testamentarische Befreiung ist für den bezeichneten Vorerben und diese Vorschrift sachlich und zeitlich festgestellt"
        r.established [exemptionRef]
    else gap "Befreiungsbefund gehört zu genau diesem Nachlass, Pflichten- und Zeitabschnitt" [exemptionRef] r.established
  | none => gap "Eine mögliche Befreiung von der konkret untersuchten Verpflichtung ist geprüft" [exemptionRef]

structure ProcessKey where
  link : Link
  id : String
  initial : String
  successor : String
  extent : String
  deriving Repr, BEq

def ProcessKey.bound (k : ProcessKey) (e : Estate) : Guard := .check
  "Verfahrensgegenstand und Beteiligte gehören zu genau diesem Nachlass und dem bezeichneten Umfang"
  (k.link == e.matter.link && k.initial == e.holder && k.successor == e.position.nominee && !k.id.isEmpty && !k.extent.isEmpty)

structure Step where
  key : ProcessKey
  id : String
  actor : String
  addressee : String
  happened : Observed := {}
  qualified : Evidence := .unknown
  deriving Repr

def Step.matches (r : Step) (k : ProcessKey) (actor addressee : String) (t : Tick)
    (label : String) (refs : List String) : Guard := .all [
  .check "Vorgang, Beteiligte und Rechtsposition sind dem bezeichneten Verfahren zugeordnet"
    (r.key == k && !r.id.isEmpty && r.actor == actor && r.addressee == addressee && !actor.isEmpty && !addressee.isEmpty),
  r.happened.byTime label t refs,
  fact "Der konkrete Vorgang ist in der erfassten rechtlichen Bedeutung geprüft" r.qualified refs]

namespace Extraordinary

open SuccessiveInheritanceAdministration.Expenditure (Item SurrenderEvidence)

structure Facts where
  item : Item
  extraordinaryBurden : Evidence := .unknown
  encumbersCapitalValueOfSpecificAsset : Evidence := .unknown
  appropriateToPayFromEstate : Evidence := .unknown
  surrender : Option SurrenderEvidence := none
  deriving Repr

def Facts.capitalBurden (f : Facts) : Guard :=
  let refs := [extraordinaryId]
  .all [f.item.scope refs,
    fact "Es handelt sich um eine außerordentliche Last des bezeichneten Erbschaftsgegenstands" f.extraordinaryBurden refs,
    fact "Die Last ruht im konkret beurteilten Umfang auf dem Stammwert des Nachlassgegenstands"
      f.encumbersCapitalValueOfSpecificAsset refs]

def Facts.estateFunds (f : Facts) : Guard := .all [f.capitalBurden,
  fact "Die Zahlung genau dieser außerordentlichen Last ist nach der entsprechenden Prüfung für diesen Umfang gerechtfertigt"
    f.appropriateToPayFromEstate [extraordinaryCrossId]]

def Facts.ownReimbursement (f : Facts) : Guard := .all [f.estateFunds,
  f.item.payment true [extraordinaryCrossId, extraordinaryOutlayRef],
  f.item.afterFall f.surrender [extraordinaryCrossId, extraordinaryOutlayRef]]

def Facts.findings (f : Facts) : List (Branch String) :=
  let item := f.item
  [branch "2126-no-internal-burden-on-initial-heir-for-extraordinary-capital-charge" item.id
    "Die außerordentliche Stammwertlast trägt der Vorerbe im Verhältnis zum Nacherben in diesem Umfang nicht."
    [extraordinaryId] f.capitalBurden (some item.nominationAt),
   branch "2126-payment-of-capital-charge-from-estate-permitted" item.id
    "Diese außerordentliche Last darf bei belegter Erforderlichkeit im ausgewiesenen Umfang aus der Erbschaft bestritten werden."
    [extraordinaryCrossId] f.estateFunds (some item.nominationAt),
   branch "2126-reimbursement-of-capital-charge-paid-from-own-funds-on-fall" item.id
    "Im geprüften Umfang ist die tatsächlich aus dem Eigenvermögen bestrittene außerordentliche Stammwertlast beim Nacherbfall zu ersetzen."
    [extraordinaryCrossId, extraordinaryOutlayRef] f.ownReimbursement item.estate.fall]

end Extraordinary

namespace Information

structure Facts where
  estate : Estate
  key : ProcessKey
  atTime : Tick
  managedConduct : String
  attributableToInitialHeirInAdministration : Evidence := .unknown
  groundsToAssumeSubstantialViolation : Evidence := .unknown
  exemption : Option Exemption := none
  demanded : Option Step := none
  supplied : Option Step := none
  deriving Repr

def Facts.right (f : Facts) : Guard :=
  let refs := [informationId]
  .all [f.key.bound f.estate, f.estate.atAct f.atTime refs,
    .check "Verwaltungsverhalten und Gegenstand der Auskunft sind individuell bezeichnet" !f.managedConduct.isEmpty,
    fact "Das konkret beanstandete Verhalten gehört zur Verwaltung der Erbschaft durch den Vorerben"
      f.attributableToInitialHeirInAdministration refs,
    fact "Für die Annahme der erheblichen Verletzung des bezeichneten Nacherbenrechts besteht ein rechtlich relevanter Grund"
      f.groundsToAssumeSubstantialViolation refs,
    .deny (Exemption.within f.exemption f.estate .information f.key.id f.atTime)]

def Facts.requested (f : Facts) : Guard := .all [f.right,
  match f.demanded with
  | some r => r.matches f.key f.key.successor f.key.initial f.atTime "Das konkrete Auskunftsverlangen ist dem Vorerben zugegangen" [informationId]
  | none => gap "Wirksam geltend gemachtes Auskunftsverlangen in dieser Sache ist geprüft" [informationId]]

def Facts.given (f : Facts) : Guard := .all [f.requested,
  match f.supplied, f.demanded with
  | some a, some r => .all [a.matches f.key f.key.initial f.key.successor f.atTime
      "Die in diesem Umfang ausreichende Auskunft über den Nachlassbestand ist tatsächlich erteilt" [informationId],
      order r.happened.time a.happened.time false "Auskunft gehört zum konkret geltend gemachten Verlangen" [informationId]]
  | _, _ => gap "Getrennter Befund über die tatsächliche, ausreichende Auskunft liegt vor" [informationId]]

def Facts.findings (f : Facts) : List (Branch String) := [
  branch "2127-successive-heir-may-demand-information-on-estate" f.key.id
    "Der Nacherbe ist im konkret bezeichneten Umfang berechtigt, Auskunft über den Bestand der Erbschaft zu verlangen."
    [informationId] f.right (some f.atTime),
  branch "2127-information-claimed-for-the-designated-estate" f.key.id
    "Die berechtigte Auskunft über den Nachlassbestand wurde vom Nacherben wirksam verlangt."
    [informationId] f.requested (f.demanded.bind (·.happened.time)),
  branch "2127-matching-information-provided" f.key.id
    "Der Vorerbe hat die zum geprüften Auskunftsverlangen gehörende Auskunft tatsächlich erteilt."
    [informationId] f.given (f.supplied.bind (·.happened.time))]

end Information

namespace Security

inductive RiskOrigin where
  | conduct (act : String) (relatesToHolder : Evidence)
  | adverseFinances (snapshot : String) (relatesToHolder : Evidence)
  | other | unclear | disputed
  deriving Repr

structure Concern where
  estate : Estate
  key : ProcessKey
  atTime : Tick
  origin : RiskOrigin
  raisesSeriousRiskToSuccessor : Evidence := .unknown
  exemption : Option Exemption := none
  demand : Option Step := none
  deriving Repr

def Concern.right (f : Concern) : Guard :=
  let refs := [securityId]
  .all [f.key.bound f.estate, f.estate.atAct f.atTime refs,
    match f.origin with
    | .conduct id linked | .adverseFinances id linked => .all [
        .check "Das konkrete Verhalten oder die ungünstige Vermögenslage ist einzeln bezeichnet" !id.isEmpty,
        fact "Die festgestellte Gefahrquelle gehört zur konkret betroffenen Person und zum maßgeblichen Prüfzeitpunkt" linked refs]
    | .other => .bottom
    | .unclear => gap "Verhalten oder ungünstige Vermögenslage des Vorerben ist im einschlägigen Umfang geprüft" refs
    | .disputed => fact "Art der Gefahrquelle ist streitig" .disputed refs,
    fact "Durch diese konkrete Gefahrquelle besteht Besorgnis einer erheblichen Verletzung des bezeichneten Nacherbenrechts"
      f.raisesSeriousRiskToSuccessor refs,
    .deny (Exemption.within f.exemption f.estate .securityAndAdministration f.key.id f.atTime)]

def Concern.requested (f : Concern) : Guard := .all [f.right,
  match f.demand with
  | some a => a.matches f.key f.key.successor f.key.initial f.atTime "Verlangen nach dieser Sicherheit ist tatsächlich geltend gemacht" [securityId]
  | none => gap "Eigenständiges Verlangen nach Sicherheit ist geprüft" [securityId]]

def Concern.findings (f : Concern) : List (Branch String) := [
  branch "2128-successive-heir-may-demand-security" f.key.id
    "Die geprüfte Besorgnis einer erheblichen Rechtsverletzung gibt dem Nacherben das Recht, ausreichende Sicherheit zu verlangen."
    [securityId] f.right (some f.atTime),
  branch "2128-successive-heir-has-demanded-matching-security" f.key.id
    "Für die konkret betroffene Rechtsposition ist das Sicherungsverlangen wirksam geltend gemacht."
    [securityId] f.requested (f.demand.bind (·.happened.time))]

structure Payment where
  key : ProcessKey
  id : String
  forObligor : String
  securedPerson : String
  fulfilled : Observed := {}
  amountsToSufficientLegalSecurity : Evidence := .unknown
  deriving Repr

structure PaymentFile where
  payments : List Payment := []
  completenessThrough : Option Tick := none
  complete : Evidence := .unknown
  deriving Repr

def PaymentFile.furnishedBy (f : PaymentFile) (k : ProcessKey) (cutoff reviewedAt : Tick) (refs : List String) : Guard :=
  let eligible := f.payments.filter fun p => p.key == k && p.forObligor == k.initial && p.securedPerson == k.successor
  let paid : Guard := .any (eligible.map fun p => .all [
      .check "Der konkret zurechenbare Sicherungsakt ist bezeichnet" !p.id.isEmpty,
      p.fulfilled.byTime "Sicherheitsleistung ist für diese Sicherungsakte bis zum maßgeblichen Zeitpunkt tatsächlich bewirkt" cutoff refs,
      fact "Leistung ist in genau diesem Umfang rechtlich wirksam und ausreichend" p.amountsToSufficientLegalSecurity refs])
  if paid.established then paid
  else if f.complete == .yes && f.completenessThrough.any (fun through => cutoff ≤ through && through ≤ reviewedAt) then paid
  else .any [paid, gap "Sicherungsleistungen in diesem Verfahren sind bis zum maßgeblichen Zeitpunkt vollständig geprüft" refs f.complete]

structure Period where
  requestToSet : Step
  setByCourt : Step
  firstTooLate : Option Tick
  legallyDeterminedDeadlineForThisSecurity : Evidence := .unknown
  deriving Repr

structure Proceedings where
  estate : Estate
  key : ProcessKey
  court : String
  examinedAt : Tick
  finalTitle : Step
  insteadOfSecurity : Step
  period : Period
  payment : PaymentFile
  analogyAppliesToThisTitle : Evidence := .unknown
  deriving Repr

def Proceedings.titleBy (f : Proceedings) (t : Tick) : Guard :=
  let refs := [substituteId, titleId]
  .all [f.key.bound f.estate, f.estate.atAct t refs,
    f.finalTitle.matches f.key f.court f.key.initial t
      "Gerichtliche Verurteilung dieses Vorerben zu der genau bezeichneten Sicherheit ist rechtskräftig" refs,
    fact "Die Wirkungen des § 1052 sind entsprechend gerade für diesen Sicherungstitel geprüft"
      f.analogyAppliesToThisTitle refs]

def Proceedings.noSatisfaction (f : Proceedings) (t : Tick) : Guard :=
  .deny (f.payment.furnishedBy f.key t f.estate.position.asOf [substituteId, titleId])

def Proceedings.canRequestAdministration (f : Proceedings) (t : Tick) : Guard := .all [f.titleBy t, f.noSatisfaction t]

def Proceedings.demandedSubstitute (f : Proceedings) (t : Tick) : Guard :=
  let refs := [substituteId, titleId]
  .all [f.insteadOfSecurity.matches f.key f.key.successor f.court t
      "Nacherbe hat an Stelle der Sicherheit eine gerichtlich bestellte Verwaltung verlangt" refs,
    order f.finalTitle.happened.time f.insteadOfSecurity.happened.time false
      "Verlangen nach Verwaltung liegt frühestens bei Rechtskraft des Sicherheitstitels" refs]

def Proceedings.periodQualified (f : Proceedings) (t : Tick) : Guard :=
  let p := f.period
  let refs := [substituteId, periodId]
  .all [p.requestToSet.matches f.key f.key.successor f.court t "Antrag auf Bestimmung der gerichtlichen Sicherheitsfrist" refs,
    p.setByCourt.matches f.key f.court f.key.initial t "Frist ist dem Vorerben durch das Gericht wirksam gesetzt" refs,
    order p.requestToSet.happened.time p.setByCourt.happened.time false "Gerichtliche Fristsetzung folgt auf den zugeordneten Antrag" refs,
    order p.setByCourt.happened.time p.firstTooLate true "Erste ausgeschlossene Zeitmarke folgt auf die Fristbestimmung" refs,
    fact "Gerichtliche Frist und erste ausgeschlossene Zeitmarke sind für genau diese Sicherheit rechtlich bestimmt"
      p.legallyDeterminedDeadlineForThisSecurity refs]

def Proceedings.timely (f : Proceedings) (t : Tick) : Guard :=
  let refs := [substituteId, timelyId]
  .all [f.periodQualified t, match f.period.firstTooLate with
    | some (Nat.succ latestAllowed) => f.payment.furnishedBy f.key (min latestAllowed t) f.estate.position.asOf refs
    | some 0 => .bottom
    | none => gap "Der maßgebliche letzte mögliche Leistungszeitpunkt ist bestimmt" refs]

def Proceedings.mayOrderAt (f : Proceedings) (t : Tick) : Guard :=
  let refs := [substituteId, periodId]
  .all [f.canRequestAdministration t, f.demandedSubstitute t, f.periodQualified t,
    order f.period.firstTooLate (some t) false "Gerichtlich bestimmte Frist ist im Anordnungszeitpunkt abgelaufen" refs,
    .deny (f.timely t)]

def Proceedings.findings (f : Proceedings) : List (Branch String) := [
  branch "2128-1052-successor-may-request-administration-instead-of-security" f.key.id
    "Der Nacherbe kann nach Rechtskraft des bezeichneten Titels an Stelle der ausstehenden Sicherheit gerichtlich bestellte Verwaltung für Rechnung des Vorerben verlangen."
    [substituteId, titleId] (f.canRequestAdministration f.examinedAt) (some f.examinedAt),
  branch "2128-1052-court-may-order-after-qualified-period-without-security" f.key.id
    "Nach dem qualifizierten Verlangen, Rechtskraft und Fristablauf liegen die geprüften zeitlichen und sachlichen Voraussetzungen der gerichtlichen Anordnung vor."
    [substituteId, periodId] (f.mayOrderAt f.examinedAt) (some f.examinedAt),
  branch "2128-1052-timely-sufficient-security-bars-administration" f.key.id
    "Die ausreichende Sicherung innerhalb der gerichtlichen Frist schließt die Anordnung der Verwaltung über diesen Rechtsweg aus."
    [substituteId, timelyId] (f.timely f.examinedAt) f.period.firstTooLate]

end Security

namespace Administration

inductive Coverage where
  | wholeEstate | specifiedObjects (items : List String) | unclear | disputed
  deriving Repr

def Coverage.contains (c : Coverage) (id : String) : Guard := match c with
  | .wholeEstate => .top
  | .specifiedObjects items => .check "Der konkrete Nachlassgegenstand fällt in den geregelten Umfang der Verwaltung" (items.contains id)
  | .unclear => gap "Der Umfang der Verwaltungsanordnung ist für genau diesen Nachlassgegenstand geprüft" [lossId]
  | .disputed => fact "Der erfasste Umfang der Verwaltung ist streitig" .disputed [lossId]

structure Order where
  key : ProcessKey
  id : String
  court : String
  manager : String
  issued : Observed := {}
  effective : Observed := {}
  concernsActualWithdrawalOn1052Grounds : Evidence := .unknown
  throughoutCoverage : Evidence := .unknown
  coverage : Coverage := .unclear
  deriving Repr

structure Reversal where
  key : ProcessKey
  id : String
  original : String
  court : String
  issued : Observed := {}
  effective : Observed := {}
  legallyEndsThisAdministration : Evidence := .unknown
  deriving Repr

inductive StatusFile where
  | reversed (followup : Reversal)
  | noReversalThrough (through : Tick) (complete : Evidence)
  | unclear | disputed
  deriving Repr

structure Office where
  estate : Estate
  key : ProcessKey
  original : Order
  status : StatusFile := .unclear
  deriving Repr

def Office.started (f : Office) (t : Tick) (refs : List String) : Guard :=
  let r := f.original
  .all [f.key.bound f.estate,
    .check "Gerichtliche Übertragung und Verwalter sind demselben Verfahren zugeordnet"
      (r.key == f.key && !r.id.isEmpty && !r.court.isEmpty && !r.manager.isEmpty),
    r.issued.byTime "Gerichtliche Anordnung der Verwaltung ist erlassen" t refs,
    r.effective.byTime "Gerichtliche Anordnung der Verwaltung ist im maßgeblichen Zeitpunkt wirksam" t refs,
    order r.issued.time r.effective.time false "Wirksamwerden der Verwaltungsanordnung folgt auf ihren Erlass" refs,
    f.estate.stage r.effective refs,
    fact "Es liegt die tatsächliche, nach § 1052 entsprechend wirksame Entziehung der Verwaltung vor"
      r.concernsActualWithdrawalOn1052Grounds refs,
    fact "Der durch die gerichtliche Verwaltungsanordnung erfasste Umfang ist rechtlich festgestellt" r.throughoutCoverage refs]

def Office.reversalApplies (f : Office) (r : Reversal) (t : Tick) (refs : List String) : Guard :=
  if r.key == f.key && r.original == f.original.id && !r.court.isEmpty && !r.id.isEmpty then
    .all [r.issued.byTime "Gericht hat die Aufhebung dieser Entziehung tatsächlich beschlossen" t refs,
      r.effective.byTime "Aufhebung dieser Verwaltung ist bis zum relevanten Zeitpunkt wirksam" t refs,
      order r.issued.time r.effective.time false "Aufhebungsbeschluss geht seinem Wirksamwerden voraus" refs,
      order f.original.effective.time r.effective.time true "Aufhebung betrifft die vorher bestehende wirksame Verwaltung" refs,
      fact "Die im bezeichneten Umfang zuständige gerichtliche Aufhebung beendet die konkrete Verwaltung"
        r.legallyEndsThisAdministration refs]
  else gap "Aufhebung ist derselben Verwaltungsanordnung und demselben Nachlassausschnitt zugeordnet" refs
    r.legallyEndsThisAdministration

def Office.reversedBy (f : Office) (t : Tick) (refs : List String) : Guard :=
  match f.status with
  | .reversed r => f.reversalApplies r t refs
  | .noReversalThrough limit checked =>
    if checked == .yes && t ≤ limit && limit ≤ f.estate.position.asOf then
      .deny (fact "Für die konkrete Verwaltung ist bis zum Prüfzeitpunkt das Ausbleiben einer wirksamen Aufhebung belegt" .yes refs)
    else gap "Aufhebungen dieser Verwaltung sind bis zum beurteilten Zeitpunkt vollständig geprüft" refs checked
  | .unclear => gap "Eine mögliche wirksame Aufhebung genau dieser Verwaltung ist geprüft" refs
  | .disputed => fact "Eine rechtlich wirksame Aufhebung der Verwaltung ist streitig" .disputed refs

def Office.active (f : Office) (t : Tick) (refs : List String) : Guard := .all [
  f.estate.atAct t refs, f.started t refs, .deny (f.reversedBy t refs)]

structure Review where
  office : Office
  asOf : Tick
  courtSupervisionEstablished : Evidence := .unknown
  proposedSuccessorAdministratorSuitable : Evidence := .unknown
  payments : Security.PaymentFile := {}
  deriving Repr

def Review.lateSecurity (f : Review) : Guard :=
  let refs := [substituteId, liftId]
  let k := f.office.key
  let r := f.office.original
  let points := f.payments.payments.filter fun p => p.key == k && p.forObligor == k.initial && p.securedPerson == k.successor
  let furnished : Guard := .any (points.map fun p => .all [
    .check "Die genügende nachträgliche Sicherheit ist als konkreter Vorgang bezeichnet" !p.id.isEmpty,
    p.fulfilled.byTime "Sicherheitsleistung ist nach der Verwaltungsanordnung tatsächlich bewirkt" f.asOf refs,
    order r.effective.time p.fulfilled.time true "Vollzug der Sicherheit folgt auf die wirksame Verwaltungsanordnung" refs,
    fact "Nachträgliche Sicherheit deckt genau die rechtlich geschuldete Sicherheit ab" p.amountsToSufficientLegalSecurity refs])
  if furnished.established || (f.payments.complete == .yes &&
      f.payments.completenessThrough.any (fun through => f.asOf ≤ through && through ≤ f.office.estate.position.asOf)) then furnished
  else .any [furnished, gap "Sicherheitsleistungen nach der tatsächlichen Verwaltungsanordnung sind vollständig geprüft" refs f.payments.complete]

def Review.mustLift (f : Review) : Guard := .all [f.office.active f.asOf [substituteId, liftId], f.lateSecurity]

def Review.findings (f : Review) : List (Branch String) :=
  let r := f.office.original
  [branch "2128-1052-actual-administration-is-operative" f.office.key.id
    "Die gerichtlich bestellte Verwaltung ist im geprüften Zeitraum tatsächlich wirksam und besteht noch."
    [substituteId] (f.office.active f.asOf [substituteId]) r.effective.time,
   branch "2128-1052-administrator-subject-to-court-supervision" r.manager
    "Der bestellte Verwalter steht unter gerichtlicher Aufsicht entsprechend der Aufsicht bei der Zwangsverwaltung eines Grundstücks."
    [substituteId, superviseId] (f.office.active f.asOf [substituteId, superviseId]) (some f.asOf),
   branch "2128-1052-supervision-in-actual-case-established" r.manager
    "Die entsprechende gerichtliche Aufsicht über die bezeichnete Verwaltung ist auch tatsächlich belegt."
    [substituteId, superviseId] (.all [f.office.active f.asOf [substituteId, superviseId],
      fact "Gerichtliche Aufsicht steht für genau diese Verwaltung fest" f.courtSupervisionEstablished [superviseId]]) (some f.asOf),
   branch "2128-1052-successive-heir-eligible-for-administrator-appointment" f.office.key.successor
    "Der Nacherbe ist im konkret geprüften Fall als Verwalter bestellbar. Die tatsächliche Bestellung ist gesondert."
    [substituteId, eligibleId] (.all [f.office.started f.asOf [substituteId, eligibleId],
      fact "Sonstige Voraussetzungen der Bestellung des bezeichneten Nacherben als Verwalter sind rechtlich geprüft"
        f.proposedSuccessorAdministratorSuitable [eligibleId]]) (some f.asOf),
   branch "2128-1052-later-security-obliges-court-to-lift-administration" f.office.key.id
    "Die nach der wirksamen Anordnung geleistete vollständige Sicherheit verpflichtet zur gerichtlichen Aufhebung."
    [substituteId, liftId] f.mustLift (some f.asOf),
   branch "2129-actual-termination-of-withdrawal-established" f.office.key.id
    "Die konkret bezeichnete Entziehung wurde im festgestellten Umfang tatsächlich und wirksam aufgehoben."
    [reversalId, liftId] (.all [f.office.started f.asOf [reversalId], f.office.reversedBy f.asOf [reversalId]])
    (match f.office.status with | .reversed a => a.effective.time | _ => none)]

structure Disposition where
  office : Office
  subject : Asset
  checkedAt : Tick
  actor : String
  deriving Repr

def Disposition.lossOfPower (f : Disposition) : Guard :=
  let refs := [lossId]
  .all [f.office.active f.checkedAt refs, f.subject.membership f.office.estate.matter (some f.checkedAt) refs,
    .check "Beschränkte Verfügungsmacht ist für genau diesen Vorerben geprüft" (f.actor == f.office.key.initial),
    f.office.original.coverage.contains f.subject.id]

def Disposition.findings (f : Disposition) : List (Branch String) := [
  branch "2129-initial-heir-loses-power-over-matching-nachlass-asset" f.subject.id
    "Die wirksame Entziehung der Verwaltung lässt die Verfügungsmacht des Vorerben über den bezeichneten Nachlassgegenstand entfallen."
    [lossId] f.lossOfPower f.office.original.effective.time]

structure Derivation where
  disposition : Disposition
  acquisition : SuccessiveInheritanceAssets.Disposition.Scope
  traffic : SuccessiveInheritanceAssets.Disposition.Protection := .unclear
  deriving Repr

def Derivation.protected (f : Derivation) : Guard :=
  let a := f.acquisition
  let d := f.disposition
  let refs := [trafficId]
  .all [d.lossOfPower,
    .check "Verkehrsschutz erfasst dieselbe Verfügung, den verfügenden Vorerben und genau den betroffenen Gegenstand"
      (a.estate.matter.link == d.office.estate.matter.link && a.estate.holder == d.actor &&
        a.estate.position.nominee == d.office.estate.position.nominee && a.asset.id == d.subject.id &&
        a.asset.kind == d.subject.kind && a.asset.extent == d.subject.extent && a.performed.time == some d.checkedAt),
    a.base refs, f.traffic.preserves a]

def Derivation.findings (f : Derivation) : List (Branch String) := f.disposition.findings ++ [
  branch "2129-traffic-protects-matching-acquisition-despite-withdrawal" f.acquisition.acquiredRight
    "Die entsprechend anzuwendende Vorschrift zum Erwerb vom Nichtberechtigten schützt das bezeichnete Recht trotz Entziehung der Verwaltung."
    [trafficId] f.protected f.acquisition.performed.time]

structure Disclosure where
  subjectOrder : String
  delivery : Step
  deriving Repr

inductive Channel where
  | established (event : Disclosure)
  | noEventThrough (through : Tick) (complete : Evidence)
  | unclear | disputed
  deriving Repr

structure Notice where
  formalOrder : String
  knowledge : Channel := .unclear
  service : Channel := .unclear
  deriving Repr

structure DebtorReview where
  office : Office
  claim : Asset
  debtor : String
  asOf : Tick
  originalNotice : Notice
  reversalNotice : Option Notice := none
  deriving Repr

def DebtorReview.bound (f : DebtorReview) : Guard := .all [
  f.office.estate.atAct f.asOf [debtorId],
  f.claim.membership f.office.estate.matter (some f.asOf) [debtorId],
  .check "Der geprüfte Schuldner schuldet genau die Forderung des bezeichneten Nachlasses"
    (!f.debtor.isEmpty && f.claim.kind.payer == some f.debtor),
  f.office.original.coverage.contains f.claim.id]

def DebtorReview.disclosed (f : DebtorReview) (r : Notice) (orderId : String) (issued : Option Tick)
    (refs : List String) : Guard :=
  if r.formalOrder != orderId then gap "Kenntnis und Zustellung sind genau der geprüften Anordnung zugeordnet" refs
  else
    let checkChannel := fun (channel : Channel) (actor : Option String) (label : String) => match channel with
      | .established a =>
        let e := a.delivery
        if a.subjectOrder == orderId && e.key == f.office.key && !e.id.isEmpty && !e.actor.isEmpty &&
            actor.all (· == e.actor) && e.addressee == f.debtor then
          .all [e.happened.byTime label f.asOf refs,
            order issued e.happened.time false "Der Informationsvorgang folgt frühestens auf den Erlass dieser Anordnung" refs,
            fact "Die Aufzeichnung trägt den bezeichneten tatsächlichen Informationsweg rechtlich" e.qualified refs]
        else gap "Die Informationsakte betrifft genau diese Anordnung, diesen Schuldner und denselben Vorgang" refs
      | .noEventThrough limit evidence =>
        if evidence == .yes && f.asOf ≤ limit && limit ≤ f.office.estate.position.asOf then
          .deny (fact ("Die vollständige Akte belegt das Ausbleiben dieses Informationswegs · " ++ label) .yes refs)
        else gap ("Die Akte ist für diesen Informationsweg bis zum Prüfzeitpunkt vollständig · " ++ label) refs evidence
      | .unclear => gap label refs
      | .disputed => fact label .disputed refs
    .any [checkChannel r.knowledge (some f.debtor) "Der Schuldner hat tatsächlich von dieser Anordnung Kenntnis erlangt",
      checkChannel r.service none "Dem Schuldner ist die Mitteilung von dieser Anordnung zugestellt worden"]

def DebtorReview.withdrawalCanBeOpposed (f : DebtorReview) : Guard :=
  let refs := [debtorId]
  .all [f.bound, f.office.started f.asOf refs,
    f.disclosed f.originalNotice f.office.original.id f.office.original.issued.time refs]

def DebtorReview.reversalCanBeOpposed (f : DebtorReview) : Guard :=
  let refs := [reversalId]
  .all [f.bound, f.office.started f.asOf refs, f.office.reversedBy f.asOf refs,
    match f.office.status, f.reversalNotice with
    | .reversed a, some seen => f.disclosed seen a.id a.issued.time refs
    | .reversed _, none => gap "Kenntnis oder Zustellung für die konkrete Aufhebung ist geprüft" refs
    | _, _ => gap "Zuordenbare Bekanntgabeakte zur Aufhebung dieser Verwaltungsanordnung ist geprüft" refs]

def DebtorReview.withdrawalStillAppliesToDebtor (f : DebtorReview) : Guard :=
  .all [f.withdrawalCanBeOpposed, .deny f.reversalCanBeOpposed]

def DebtorReview.findings (f : DebtorReview) : List (Branch String) := [
  branch "2129-withdrawal-opposable-to-this-debtor-on-knowledge-or-service" f.claim.id
    "Kenntnis oder Zustellung dieser ursprünglich wirksamen Entziehung ist für den bezeichneten Schuldner bis zum Prüfzeitpunkt belegt."
    [debtorId] f.withdrawalCanBeOpposed (some f.asOf),
  branch "2129-reversal-opposable-to-this-debtor-on-knowledge-or-service" f.claim.id
    "Die wirksame Aufhebung der Entziehung ist durch Kenntnis oder Zustellung demselben Schuldner gegenüber wirksam geworden."
    [reversalId] f.reversalCanBeOpposed (some f.asOf),
  branch "2129-withdrawal-remains-effectively-opposable-to-debtor-at-assessment" f.claim.id
    "Zum bewerteten Zeitpunkt ist dem Schuldner im konkreten Forderungsausschnitt die Entziehung der Verwaltung entgegenhaltbar."
    [debtorId, reversalId] f.withdrawalStillAppliesToDebtor (some f.asOf)]

end Administration

namespace Surrender

structure Remaining where
  link : Link
  asset : String
  atFall : Tick
  testamentaryLimitationAppliesToThisAsset : Evidence := .unknown
  stillPresentWithInitialHeir : Evidence := .unknown
  deriving Repr

inductive Treatment where
  | ordinary (ordinaryDutyNotRestricted : Evidence)
  | limitedToRemaining (assessment : Remaining)
  | separatelyExcluded (legallyExcluded : Evidence)
  | unclear | disputed
  deriving Repr

structure Delivered where
  act : Step
  object : String
  stateAt : Option Tick := none
  stateCorrespondsToProperManagementContinuedToDelivery : Evidence := .unknown
  deriving Repr

structure Facts where
  estate : Estate
  key : ProcessKey
  property : Asset
  treatment : Treatment := .unclear
  actual : Option Delivered := none
  deriving Repr

def Facts.scope (f : Facts) : Guard :=
  let refs := [surrenderId]
  .all [f.key.bound f.estate, f.estate.operativeFall refs, f.property.membership f.estate.matter f.estate.fall refs]

def Facts.fullStandard (f : Facts) : Guard := .all [f.scope, match f.treatment with
  | .ordinary confirmed => fact "Gesonderte testamentarische Begrenzung greift für diesen Rückgabeumfang nicht" confirmed [surrenderId, exemptionRef]
  | .limitedToRemaining r =>
    if f.property.id == r.asset && f.estate.matter.link == r.link && f.estate.fall == some r.atFall then
      .deny (fact "Für diesen Teilumfang greift die Begrenzung der Herausgabepflicht nach § 2138 Absatz 1" r.testamentaryLimitationAppliesToThisAsset
        [surrenderLimitRef, exemptionRef])
    else gap "Testamentarische Herausgabebegrenzung bezieht sich auf genau diesen Gegenstand beim Nacherbfall" [surrenderLimitRef]
  | .separatelyExcluded .yes => .bottom
  | .separatelyExcluded checked => gap "Besondere Beschränkung der Rückgabepflicht ist für diesen Umfang geprüft" [surrenderId] checked
  | .unclear => gap "Umfang der testamentarisch verbleibenden Herausgabepflicht ist geklärt" [surrenderId]
  | .disputed => fact "Umfang der Herausgabepflicht ist streitig" .disputed [surrenderId]]

def Facts.remainingAtFall (f : Facts) : Guard := .all [f.scope, match f.treatment with
  | .limitedToRemaining r =>
    if f.property.id == r.asset && f.estate.matter.link == r.link && f.estate.fall == some r.atFall then
      .all [fact "Testamentarische Begrenzung nach § 2137 trifft diesen Nachlassausschnitt" r.testamentaryLimitationAppliesToThisAsset
        [surrenderLimitRef, exemptionRef],
        fact "Genau dieser Gegenstand war bei Eintritt der Nacherbfolge beim Vorerben noch vorhanden"
          r.stillPresentWithInitialHeir [surrenderLimitRef]]
    else gap "Vorhandener Gegenstand und gesetzlich maßgeblicher Nacherbfall sind passend zugeordnet" [surrenderLimitRef]
  | .ordinary .yes | .separatelyExcluded .yes => .bottom
  | .disputed => fact "Vorhandene Gegenstände im testamentarisch begrenzten Nachlass sind streitig" .disputed [surrenderLimitRef]
  | _ => gap "Ein eigenständiger Herausgabegrund für noch vorhandene Gegenstände ist geprüft" [surrenderLimitRef]]

def Facts.owesReturn (f : Facts) : Guard := .any [f.fullStandard, f.remainingAtFall]

def Facts.actuallyReturned (f : Facts) : Guard :=
  let refs := [surrenderId]
  .all [f.owesReturn, match f.actual with
  | some d => .all [.check "Herausgabe erfasst genau den bezeichneten Nachlassgegenstand" (d.object == f.property.id),
      d.act.matches f.key f.key.initial f.key.successor f.estate.position.asOf
        "Der bezeichnete Gegenstand wurde tatsächlich herausgegeben" refs,
      order f.estate.fall d.act.happened.time false "Herausgabe wird für den Zeitraum nach Nacherbfall bewertet" refs]
  | none => gap "Tatsächliche Herausgabe des bezeichneten Gegenstands ist geprüft" refs]

def Facts.conditionMet (f : Facts) : Guard :=
  let refs := [surrenderId]
  .all [f.fullStandard, f.actuallyReturned, match f.actual with
  | some a => .all [
      .check "Zustandsprüfung ist der tatsächlichen Übergabezeit des Gegenstands zugeordnet"
        (a.act.happened.time.isSome && a.stateAt == a.act.happened.time),
      fact "Herausgegebener Zustand entspricht ordnungsmäßig bis zur Herausgabe fortgesetzter Verwaltung"
        a.stateCorrespondsToProperManagementContinuedToDelivery refs]
  | none => gap "Der Zustand zum tatsächlichen Herausgabezeitpunkt ist geprüft" refs]

def Facts.findings (f : Facts) : List (Branch String) := [
  branch "2130-surrender-due-in-condition-of-properly-continued-administration" f.property.id
    "Der Vorerbe hat den Gegenstand nach dem Nacherbfall im Zustand ordnungsmäßig bis zur Herausgabe fortgesetzter Verwaltung herauszugeben."
    [surrenderId] f.fullStandard f.estate.fall,
  branch "2130-2138-remaining-asset-must-be-surrendered-in-limited-estate" f.property.id
    "Trotz gesetzlicher Beschränkung der Herausgabepflicht ist dieser beim Nacherbfall noch vorhandene Nachlassgegenstand herauszugeben."
    [surrenderId, surrenderLimitRef] f.remainingAtFall f.estate.fall,
  branch "2130-designated-estate-asset-actually-surrendered" f.property.id
    "Die tatsächliche Herausgabe genau des Gegenstands an den bezeichneten Nacherben ist festgestellt."
    [surrenderId] f.actuallyReturned (f.actual.bind (·.act.happened.time)),
  branch "2130-return-condition-matches-proper-management-through-delivery" f.property.id
    "Der Zustand bei Herausgabe entspricht im geprüften Umfang ordnungsmäßig fortgesetzter Verwaltung bis zu diesem Zeitpunkt."
    [surrenderId] f.conditionMet (f.actual.bind (·.act.happened.time))]

structure Accounting where
  estate : Estate
  key : ProcessKey
  asOf : Tick
  demand : Option Step := none
  receivedStatement : Option Step := none
  exemption : Option Exemption := none
  preFallDemandLegallyContinues : Evidence := .unknown
  deriving Repr

def Accounting.owes (f : Accounting) : Guard :=
  let refs := [accountId]
  .all [f.key.bound f.estate, f.estate.operativeFall refs,
    .check "Bewertungszeitpunkt der Rechenschaft ist vom Nacherbfall bis zur Aktenprüfung zugeordnet"
      (f.asOf ≤ f.estate.position.asOf),
    order f.estate.fall (some f.asOf) false "Rechenschaft wird zeitlich nach Eintritt der Nacherbfolge beurteilt" refs,
    .deny (Exemption.within f.exemption f.estate .accounting f.key.id f.asOf),
    match f.demand with
    | some a => .all [a.matches f.key f.key.successor f.key.initial f.asOf
        "Auf die konkrete Nachlassverwaltung bezogenes Rechenschaftsverlangen ist zugegangen" refs,
        match f.estate.fall, a.happened.time with
        | some inheritedAt, some askedAt =>
          if inheritedAt ≤ askedAt then .top else
            fact "Das frühere Rechenschaftsverlangen wirkt für den bezeichneten Zeitraum nach dem Nacherbfall rechtlich fort"
              f.preFallDemandLegallyContinues refs
        | _, _ => gap "Geltendmachung und Nacherbfall sind zeitlich zugeordnet" refs]
    | none => gap "Der Nacherbe hat bezogen auf diesen Verwaltungsausschnitt nachweisbar Rechenschaft verlangt" refs]

def Accounting.completed (f : Accounting) : Guard :=
  let refs := [accountId]
  .all [f.owes, match f.demand, f.receivedStatement with
    | some original, some delivered => .all [
        delivered.matches f.key f.key.initial f.key.successor f.asOf "Ausreichende Rechenschaft zum konkreten Verlangen ist erteilt" refs,
        order original.happened.time delivered.happened.time false "Erteilung gehört zum zeitlich vorangehenden Verlangen" refs]
    | _, _ => gap "Die tatsächliche und inhaltlich hinreichende Rechenschaft ist im Prüfungsausschnitt geprüft" refs]

def Accounting.findings (f : Accounting) : List (Branch String) := [
  branch "2130-account-owed-on-specific-demand-after-fall" f.key.id
    "Der Vorerbe hat auf das für diesen Verwaltungsausschnitt wirksame Verlangen Rechenschaft abzulegen."
    [accountId] f.owes (do let fall ← f.estate.fall; let demand ← f.demand.bind (·.happened.time); return max fall demand),
  branch "2130-account-actually-given-to-the-successor" f.key.id
    "Der Vorerbe hat die für das konkrete Verlangen hinreichende Rechenschaft tatsächlich erteilt."
    [accountId] f.completed (f.receivedStatement.bind (·.happened.time))]

end Surrender

namespace Agriculture

inductive Category where
  | farmland | agriculturalEstate | other | unclear | disputed
  deriving Repr, BEq

structure Facts where
  returned : Surrender.Facts
  category : Category := .unclear
  classifiedInThisScope : Evidence := .unknown
  qualifiesForCorrespondingLeaseReturnRules : Evidence := .unknown
  deriving Repr

def Facts.farm (f : Facts) : Guard :=
  let refs := [farmId]
  .all [f.returned.owesReturn,
    fact "Der konkret identifizierte Gegenstand ist landwirtschaftliches Grundstück oder Landgut im maßgeblichen Sinne"
      (match f.category with
       | .farmland | .agriculturalEstate => f.classifiedInThisScope
       | .other => .no | .unclear => .unknown | .disputed => .disputed) refs,
    fact "Die entsprechende Anwendung der landpachtrechtlichen Rückgaberegeln ist für dieses konkrete Herausgabeverhältnis festgestellt"
      f.qualifiesForCorrespondingLeaseReturnRules refs]

def Facts.agriculturalEstate (f : Facts) : Guard := .all [f.farm,
  fact "Herausgabe betrifft ein Landgut im Sinne des zusätzlichen Vorratsschutzes"
    (match f.category with
     | .agriculturalEstate => .yes | .farmland | .other => .no | .unclear => .unknown | .disputed => .disputed) [farmId, leaveStockRef]]

structure Season where
  key : ProcessKey
  property : String
  starts : Tick
  firstFollowingYear : Tick
  referenceTime : Tick
  legallyDeterminedStartEndAndReferenceTime : Evidence := .unknown
  deriving Repr

def Season.midyear (s : Season) (f : Facts) (refs : List String) : Guard := .all [f.farm,
  .check "Wirtschaftsjahr und Eintritt der Nacherbfolge betreffen dasselbe landwirtschaftliche Herausgabeverhältnis"
    (s.key == f.returned.key && s.property == f.returned.property.id && some s.referenceTime == f.returned.estate.fall &&
      s.starts < s.referenceTime && s.referenceTime < s.firstFollowingYear),
  fact "Rechtlich maßgeblicher Stichtag und Grenzen des entsprechenden landwirtschaftlichen Jahres sind vorgeprüft"
    s.legallyDeterminedStartEndAndReferenceTime refs]

inductive ProduceKind where
  | annualFruit (unseparated : Evidence) (ordinarilySeparatedBeforeEndOfYear : Evidence)
  | standingTimber (plannedForFelling : Evidence) (notYetFelled : Evidence)
  | other | unclear | disputed
  deriving Repr

inductive Valuation where
  | verifiedAmount (value : Nat) (harvestRisksAccountedFor : Evidence)
  | cannotValueForSeasonalReasons (verified : Evidence)
  | cannotValueForOtherReasons (verified : Evidence)
  | unclear | disputed
  deriving Repr

structure Produce where
  farm : Facts
  season : Season
  lot : String
  statusAt : Tick
  kind : ProduceKind
  valuation : Valuation := .unclear
  reimbursableGrowingExpenses : Option Nat := none
  expensesConsistentWithOrderlyManagement : Evidence := .unknown
  deriving Repr

def Produce.eligible (f : Produce) : Guard :=
  let refs := [farmId, fruitValueRef, timberValueRef]
  .all [f.season.midyear f.farm refs,
    .check "Art und Zustand dieser Früchte oder Holzpartie sind zum maßgeblichen Stichtag bezeichnet"
      (!f.lot.isEmpty && f.statusAt == f.season.referenceTime),
    match f.kind with
    | .annualFruit separate appropriate => .all [
        fact "Die konkrete Frucht war beim maßgeblichen Übergang noch nicht getrennt" separate [fruitValueRef],
        fact "Die Frucht wäre nach ordnungsmäßiger Bewirtschaftung vor Ende des rechtlich maßgeblichen Wirtschaftsjahrs zu trennen"
          appropriate [fruitValueRef]]
    | .standingTimber planned standing => .all [
        fact "Das konkrete Holz ist nach dem maßgeblichen Wirtschaftsbefund zum Einschlag vorgesehen" planned [timberValueRef],
        fact "Das bezeichnete Holz ist beim maßgeblichen Übergang noch nicht eingeschlagen" standing [timberValueRef]]
    | .other => .bottom
    | .unclear => gap "Frucht- oder Holzart und einschlägiger Zustand sind geprüft" refs
    | .disputed => fact "Frucht- oder Holzart und einschlägiger Zustand sind streitig" .disputed refs]

def Produce.valueOwed (f : Produce) : Guard := .all [f.eligible, match f.valuation with
  | .verifiedAmount amount risk => .all [
      .check "Der vorgeprüfte Wert dieser ungetrennten Früchte oder des stehenden Holzes ist positiv" (0 < amount),
      fact "Das rechtlich zu berücksichtigende Ernterisiko ist in dieser konkreten Bewertung angemessen einbezogen"
        risk [harvestRiskRef]]
  | .cannotValueForSeasonalReasons .yes | .cannotValueForOtherReasons .yes => .bottom
  | .disputed => fact "Maßgebliche Bewertung ist streitig" .disputed [fruitValueRef]
  | _ => gap "Rechtlich maßgeblicher Wert ist festgestellt" [fruitValueRef]]

def Produce.expensesOwed (f : Produce) : Guard :=
  let refs := [fruitOutlayRef]
  .all [f.eligible,
    match f.kind with
    | .annualFruit .. => .top
    | .unclear => gap "Jahreszeitlich betroffene Früchte sind zugeordnet" refs
    | .disputed => fact "Art der betroffenen Früchte ist streitig" .disputed refs
    | _ => .bottom,
    match f.valuation with
    | .cannotValueForSeasonalReasons e => fact "Wert lässt sich nachweislich aus jahreszeitlich bedingten Gründen nicht feststellen" e refs
    | .verifiedAmount .. | .cannotValueForOtherReasons .yes => .bottom
    | .disputed => fact "Grund der mangelnden Bewertbarkeit ist streitig" .disputed refs
    | _ => gap "Jahreszeitbedingter Ausfall der Wertbestimmung ist geprüft" refs,
    fact "Tatsächliche Aufwendungen auf diese Früchte entsprechen in dem bezeichneten Umfang ordnungsmäßiger Bewirtschaftung"
      f.expensesConsistentWithOrderlyManagement refs,
    match f.reimbursableGrowingExpenses with
    | some amount => .check "Festgestellte Aufwendungen im geprüften Umfang sind positiv" (0 < amount)
    | none => gap "Ersatzfähiger Wert der Aufwendungen ist bestimmt" refs]

def Produce.findings (f : Produce) : List (Branch String) :=
  let refs := if (match f.kind with | .standingTimber .. => true | _ => false) then [farmId, timberValueRef, harvestRiskRef]
    else [farmId, fruitValueRef, harvestRiskRef]
  [branch "2130-596a-value-of-eligible-fruit-or-standing-timber" f.lot
    (match f.valuation with
      | .verifiedAmount amount _ => s!"Für die bezeichneten Früchte oder das stehende Holz sind {amount} Werteinheiten unter Berücksichtigung des Ernterisikos zu ersetzen."
      | _ => "Der entsprechende Wertersatz ist für den ausgewiesenen Ausschnitt nach der konkreten Wertfeststellung zu beurteilen.")
    refs f.valueOwed f.farm.returned.estate.fall,
   branch "2130-596a-qualifying-fruit-expenses-if-season-prevents-valuation" f.lot
    (match f.reimbursableGrowingExpenses with
      | some amount => s!"Wegen jahreszeitlich unmöglicher Bewertung sind die zugeordneten Bewirtschaftungsaufwendungen von {amount} Werteinheiten zu ersetzen."
      | none => "Aufwendungsersatz richtet sich nach den tatsächlich nachgewiesenen und rechtlich einschlägigen Aufwendungen.")
    [farmId, fruitOutlayRef] f.expensesOwed f.farm.returned.estate.fall]

structure Felling where
  farm : Facts
  link : Link
  property : String
  timberLot : String
  periodEnd : Option Tick := none
  ordinarilyPermitted : Nat
  actuallyFelled : Nat
  measuresLegallyComparable : Evidence := .unknown
  volumeAndLegallyQualifiedManagementPeriodEstablished : Evidence := .unknown
  valueOfExcess : Option Nat := none
  valueLegallyAssessedForThisExcess : Evidence := .unknown
  deriving Repr

def Felling.excess (f : Felling) : Guard :=
  let refs := [farmId, excessTimberRef]
  .all [f.farm.farm,
    .check "Einschlagsvergleich gehört zum selben Grundstück, betroffenen Holz und rechtlich maßgeblichen Zeitraum"
      (f.link == f.farm.returned.estate.matter.link && f.property == f.farm.returned.property.id && !f.timberLot.isEmpty &&
        f.periodEnd.isSome && f.periodEnd == f.farm.returned.estate.fall),
    fact "Tatsächliche und ordnungsmäßig zulässige Holzmenge sind rechtlich und rechnerisch vergleichbar"
      f.measuresLegallyComparable refs,
    fact "Tatsächlich eingeschlagene Menge und rechtlich relevanter Nutzungszeitraum sind festgestellt"
      f.volumeAndLegallyQualifiedManagementPeriodEstablished refs,
    .check "Der tatsächliche Holzeinschlag übersteigt den im gleichen Zeitraum ordnungsmäßig zulässigen Einschlag"
      (f.ordinarilyPermitted < f.actuallyFelled)]

def Felling.oweValue (f : Felling) : Guard := .all [f.excess,
  match f.valueOfExcess with
  | some rate => .check "Der zugeschnittene Wert für die konkret überhöhte Holzmenge ist positiv" (0 < rate)
  | none => gap "Wert gerade der über die ordnungsmäßige Nutzung hinausgehenden Menge ist bestimmt" [excessTimberRef],
  fact "Bewertung betrifft ausschließlich die im maßgeblichen Zeitraum überhöhte Holzmenge"
    f.valueLegallyAssessedForThisExcess [excessTimberRef]]

def Felling.findings (f : Felling) : List (Branch String) := [
  branch "2130-596a-value-of-excess-timber-felling" f.timberLot
    s!"In diesem Ausschnitt ist der Wert der Überschussmenge von {f.actuallyFelled - f.ordinarilyPermitted} Einheiten zu ersetzen."
    [farmId, excessTimberRef] f.oweValue f.farm.returned.estate.fall,
  branch "2130-596a-additional-damages-separate-from-excess-timber-value" f.timberLot
    "Ein möglicher weiterer Schaden ist in den dafür maßgeblichen eigenen Voraussetzungen gesondert prüfbar."
    [farmId, remainingDamageRef] f.excess f.farm.returned.estate.fall]

structure Stock where
  farm : Facts
  link : Link
  property : String
  lot : String
  balanceAt : Option Tick := none
  originallyReceived : Nat
  present : Nat
  essentialUntilNextHarvest : Nat
  piecesComparableAndAgriculturalProduce : Evidence := .unknown
  quantitiesEstablished : Evidence := .unknown
  requiredToLeaveHigherQuality : Evidence := .unknown
  additionalValue : Option Nat := none
  legallyAssessedOnlyForDifference : Evidence := .unknown
  deriving Repr

def Stock.toLeave (f : Stock) : Nat := min f.present f.essentialUntilNextHarvest

def Stock.requirements (f : Stock) : Guard :=
  let refs := [farmId, leaveStockRef]
  .all [f.farm.agriculturalEstate,
    .check "Bestandsvergleich erfasst dasselbe Landgut und den bei Übergang zugeordneten Vorrat"
      (f.link == f.farm.returned.estate.matter.link && f.property == f.farm.returned.property.id && !f.lot.isEmpty &&
        f.balanceAt.isSome && f.balanceAt == f.farm.returned.estate.fall),
    fact "Die bezeichnete Partie besteht aus entsprechend vergleichbaren landwirtschaftlichen Erzeugnissen"
      f.piecesComparableAndAgriculturalProduce refs,
    fact "Vorhandene Menge und tatsächlich zur Fortführung bis zur nächsten Ernte benötigter Vorrat sind ermittelt"
      f.quantitiesEstablished refs,
    .check "Es gibt einen konkret zurückzulassenden positiven Vorrat" (0 < f.toLeave)]

def Stock.additional (f : Stock) : Guard := .all [f.requirements,
  .any [.check "Mehr Erzeugnisse sind zurückzulassen als bei Beginn übernommen"
      (f.originallyReceived < f.toLeave),
    fact "Der zurückzulassende Bestand ist nachweislich von besserer Beschaffenheit als der entsprechend übernommene"
      f.requiredToLeaveHigherQuality [stockValueRef]],
  match f.additionalValue with
  | some val => .check "Der berechnete Mehrwert ist positiv" (0 < val)
  | none => gap "Wert des Mehrbestands oder der besseren Beschaffenheit ist ermittelt" [stockValueRef],
  fact "Der geprüfte Ersatzbetrag umfasst allein die rechtlich festgestellte Mehrmenge oder bessere Qualität"
    f.legallyAssessedOnlyForDifference [stockValueRef]]

def Stock.findings (f : Stock) : List (Branch String) := [
  branch "2130-596b-existing-necessary-agricultural-stock-must-be-left" f.lot
    s!"Aus dem vorhandenen Vorrat sind im geprüften Ausschnitt {f.toLeave} Einheiten zur Wirtschaftsfortführung bis zur nächsten Ernte zurückzulassen."
    [farmId, leaveStockRef] f.requirements f.farm.returned.estate.fall,
  branch "2130-596b-additional-stock-quantity-or-quality-compensated" f.lot
    (match f.additionalValue with
      | some val => s!"Die festgestellte Mehrmenge oder bessere Qualität trägt den ermittelten Wertersatz von {val} Werteinheiten."
      | none => "Eine mögliche Mehrmenge oder bessere Qualität ist in ihrem eigenen Wertumfang zu beurteilen.")
    [farmId, stockValueRef] f.additional f.farm.returned.estate.fall]

end Agriculture

namespace ManagementCare

inductive Subject where
  | administration (act : String)
  | deteriorationOf (act : String) (asset : Asset)
  | unclear | disputed
  deriving Repr

def Subject.id : Subject → String
  | .administration id | .deteriorationOf id _ => id
  | .unclear | .disputed => "offene Verwaltungshandlung"

structure Wear where
  action : String
  caseLink : Link
  asset : String
  changed : Observed := {}
  conditionActuallyChangedOrWorsened : Evidence := .unknown
  attributableToProperUseInThisExtent : Evidence := .unknown
  deriving Repr

structure Facts where
  estate : Estate
  subject : Subject
  handled : Observed
  actualManagementInTheRelevantRelationship : Evidence := .unknown
  exemption : Option Exemption := none
  usualOwnCareNotObserved : Evidence := .unknown
  intent : Evidence := .unknown
  grossNegligence : Evidence := .unknown
  generalCapacityToBeResponsible : Evidence := .unknown
  wear : Option Wear := none
  deriving Repr

def Facts.scope (f : Facts) : Guard :=
  let refs := [careId, wearId]
  .all [f.estate.stage f.handled refs,
    fact "Das konkrete Verhalten gehört zur Verwaltung der Erbschaft durch den Vorerben in diesem Verhältnis zum Nacherben"
      f.actualManagementInTheRelevantRelationship refs,
    match f.subject with
    | .administration id => .check "Verwaltungsvorgang und Verantwortlichkeitsausschnitt sind bezeichnet" !id.isEmpty
    | .deteriorationOf id asset => .all [.check "Die Nutzungshandlung ist im bezeichneten Umfang individuell bestimmt" !id.isEmpty,
        asset.membership f.estate.matter f.handled.time refs]
    | .unclear => gap "Konkrete Verwaltungshandlung ist bezeichnet" refs
    | .disputed => fact "Konkrete Verwaltungshandlung ist streitig" .disputed refs]

def Facts.personalMeasure (f : Facts) : Guard := .all [f.scope, match f.handled.time with
  | some t => .deny (Exemption.within f.exemption f.estate .managementCare f.subject.id t)
  | none => gap "Anwendbarkeit des eigenüblichen Sorgfaltsmaßstabs an der bezeichneten Zeitmarke ist geklärt" [careId]]

def Facts.properUse (f : Facts) : Guard :=
  let refs := [wearId]
  match f.subject, f.wear with
  | .deteriorationOf id asset, some w =>
    if w.caseLink == f.estate.matter.link && w.action == id && w.asset == asset.id then
      .all [w.changed.byTime "Veränderung oder Verschlechterung dieser Sache ist zeitlich festgehalten" f.estate.position.asOf refs,
        order f.handled.time w.changed.time false "Der Verlust an Zustand gehört zu der geprüften Nutzungshandlung" refs,
        fact "Die Erbschaftssache ist im bezeichneten Umfang tatsächlich verändert oder verschlechtert"
          w.conditionActuallyChangedOrWorsened refs,
        fact "Die konkrete Veränderung oder Verschlechterung im geprüften Umfang ist durch ordnungsmäßige Benutzung verursacht"
          w.attributableToProperUseInThisExtent refs]
    else gap "Zustands- und Nutzungsbefund betrifft dieselbe Handlung und denselben Erbschaftsgegenstand" refs
  | .deteriorationOf .., none => gap "Der Rechtsgrund der konkreten Veränderung oder Verschlechterung ist geprüft" refs
  | .administration _, _ => .bottom
  | .unclear, _ => gap "Nutzung, Bezug zur Sache und mögliche Zustandsänderung sind geprüft" refs
  | .disputed, _ => fact "Nutzung, Bezug zur Sache und mögliche Zustandsänderung sind streitig" .disputed refs

def Facts.grossCare (f : Facts) : Guard :=
  let rules := PerformanceStandards.responsibilityRules {
    debtor := f.estate.holder
    obligationEstablished := f.actualManagementInTheRelevantRelationship
    ownCareStandard := .yes
    grossNegligence := f.grossNegligence }
  match rules.find? (·.id == "own-care-does-not-excuse-gross-negligence") with
  | some r => r.guard
  | none => gap "Ergebnis des gesetzlichen Anschlusses zur groben Fahrlässigkeit liegt vor" [grossNegligenceRef]

def Facts.intentional (f : Facts) : Guard := fact "Vorsätzliche Pflichtverletzung ist für die konkrete Verwaltungshandlung belegt"
  f.intent [careId, PerformanceStandards.faultSource]

def Facts.ordinaryDeviation (f : Facts) : Guard :=
  fact "Der Vorerbe hat die Sorgfalt, die er in entsprechenden eigenen Angelegenheiten üblicherweise anwendet, unterschritten"
    f.usualOwnCareNotObserved [careId]

def Facts.inputConsistent (f : Facts) : Guard :=
  if f.properUse.established && (f.grossCare.established || f.intentional.established) then
    fact "Belege zur ordnungsmäßigen Benutzung und zu pflichtwidrigem Verhalten gerade im selben ursächlichen Umfang widersprechen sich"
      .disputed [careId, wearId]
  else .top

def Facts.attributable (f : Facts) : Guard :=
  if !f.inputConsistent.established then f.inputConsistent
  else .all [f.personalMeasure, .deny f.properUse,
    fact "Verantwortlichkeitsfähigkeit ist für diese konkrete Handlung rechtlich eingeordnet"
      f.generalCapacityToBeResponsible [PerformanceStandards.capacitySource],
    .any [f.ordinaryDeviation, f.grossCare, f.intentional]]

def Facts.lackOfFaultDespiteOrdinaryMeasure (f : Facts) : Guard := .all [f.personalMeasure,
  .deny (.any [f.ordinaryDeviation, f.grossCare, f.intentional])]

def Facts.notResponsibleForWear (f : Facts) : Guard := .all [f.scope, f.properUse, f.inputConsistent]

def Facts.findings (f : Facts) : List (Branch String) :=
  let id := f.subject.id
  [branch "2131-own-ordinary-care-standard-applies" id
     "Im konkreten Verwaltungsverhältnis gilt die Sorgfalt, die der Vorerbe in eigenen Angelegenheiten anzuwenden pflegt."
     [careId] f.personalMeasure f.handled.time,
   branch "2131-277-gross-negligence-not-excused-by-own-usual-care" id
     "Bei der konkret geprüften Verwaltungshandlung bietet die eigenübliche Sorgfalt für grobe Fahrlässigkeit keine Entlastung."
     [careId, grossNegligenceRef] (.all [f.personalMeasure, f.grossCare, f.inputConsistent]) f.handled.time,
   branch "2131-standard-of-care-supports-responsibility-for-the-act" id
     "Die konkret bezeichnete Verwaltungshandlung ist nach dem geprüften Maßstab zu vertreten. Ein Schadensersatzanspruch verlangt weitere eigene Voraussetzungen."
     [careId, grossNegligenceRef] f.attributable f.handled.time,
   branch "2131-no-fault-under-applicable-standard-for-designated-act" id
     "Im konkret beurteilten Verhalten liegt kein Verstoß gegen die eigenübliche Sorgfalt, grobe Fahrlässigkeit oder Vorsatz vor."
     [careId, grossNegligenceRef] f.lackOfFaultDespiteOrdinaryMeasure f.handled.time,
   branch "2132-ordinary-use-changes-or-wear-not-attributable" id
     "Die konkret bezeichnete Veränderung oder Verschlechterung aus ordnungsmäßiger Benutzung hat der Vorerbe nicht zu vertreten."
     [wearId] f.notResponsibleForWear (f.wear.bind (·.changed.time))]

end ManagementCare

structure Case where
  estate : Estate
  charges : Option Extraordinary.Facts := none
  information : Option Information.Facts := none
  risk : Option Security.Concern := none
  proceedings : Option Security.Proceedings := none
  administration : Option Administration.Review := none
  disposition : Option Administration.Disposition := none
  derivation : Option Administration.Derivation := none
  debtor : Option Administration.DebtorReview := none
  returned : Option Surrender.Facts := none
  accounts : Option Surrender.Accounting := none
  produce : Option Agriculture.Produce := none
  timber : Option Agriculture.Felling := none
  stock : Option Agriculture.Stock := none
  management : Option ManagementCare.Facts := none
  deriving Repr

def Case.findings (f : Case) : List (Branch String) :=
  f.charges.elim [] Extraordinary.Facts.findings ++ f.information.elim [] Information.Facts.findings ++
    f.risk.elim [] Security.Concern.findings ++ f.proceedings.elim [] Security.Proceedings.findings ++
    f.administration.elim [] Administration.Review.findings ++ f.disposition.elim [] Administration.Disposition.findings ++
    f.derivation.elim [] Administration.Derivation.findings ++ f.debtor.elim [] Administration.DebtorReview.findings ++
    f.returned.elim [] Surrender.Facts.findings ++ f.accounts.elim [] Surrender.Accounting.findings ++
    f.produce.elim [] Agriculture.Produce.findings ++ f.timber.elim [] Agriculture.Felling.findings ++
    f.stock.elim [] Agriculture.Stock.findings ++ f.management.elim [] ManagementCare.Facts.findings

def Case.toPackageCase (c : Case) : PackageCase :=
  c.estate.matter.gift.will.review.toCase c.findings [
    "Die tatsächlichen Ereignisse und der betroffene Rechtsumfang sind für genau diesen Nachlass und die bezeichneten Beteiligten geprüft.",
    "Verlangen, Fristablauf, gerichtliche Entscheidungen, Wirksamwerden, gegenständliche Wirkung und Informationswege sind getrennt erfasst.",
    "Etwaige gerichtliche Voraussetzungen, Sorge-, Zustands-, Mengen- und Wertbefunde werden in ihrem rechtlich zugeordneten Ausschnitt dokumentiert."]

namespace Examples

open SuccessiveInheritanceAdministration.Expenditure (Funds)

private def fixture (id description : String) (fallAt : Option Tick := some 90) : Estate :=
  let m : Matter := ⟨⟨⟨⟨id, description, 170, .yes⟩, "Testament K", "Gero", .at 4⟩,
    "Nacherbenanordnung S", "Nachlass Gero", 25, .yes, .yes, .unknown, .yes⟩, "Hofteil", .yes⟩
  let successor : SuccessiveInheritance.Candidate := ⟨m.link, "Berta", some 25, .natural .yes, .yes, none, .unclear⟩
  let a : SuccessiveInheritance.Arrangement := ⟨m, .named "Alin" m.position .yes, .named successor,
    .leftUnspecified .yes, .other, ⟨.yes, .no, .no, .no⟩⟩
  let time : SuccessiveInheritance.TimingFacts := {
    legal := { arrangement := a }
    initial := some ⟨m.link, "Alin", .at 25, .yes⟩
    deathOfInitial := fallAt.map fun t => ⟨m.link, "Tod des Vorerben", "Alin", .at t, .yes⟩ }
  let p : SuccessiveInheritanceContinuation.Position := ⟨time, .deathOfInitial, "Berta"⟩
  let fall : SuccessiveInheritanceContinuation.FallRecord := ⟨p,
    if fallAt.isNone then some ⟨m.link, "Berta", 170, true, .yes⟩ else none⟩
  ⟨⟨fall, ⟨m.link, 25, some 250, .yes⟩, .openRecord, .ruledOut .yes⟩, "Alin", if fallAt.isSome then .yes else .no⟩

private def asset (e : Estate) (id : String) (kind : AssetKind) (first : Tick) : Asset :=
  ⟨e.matter.link, id, "genau erfasster Teilumfang", kind, some first, .yes⟩
private def key (e : Estate) (id : String) : ProcessKey :=
  ⟨e.matter.link, id, e.holder, e.position.nominee, "bezeichneter Teilumfang"⟩
private def step (k : ProcessKey) (id who to : String) (t : Tick) : Step := ⟨k, id, who, to, .at t, .yes⟩
private def exempt (e : Estate) (area : ExemptionArea) (id : String) (t : Tick) (value : Evidence := .no) : Exemption :=
  ⟨e.matter.link, e.holder, area, id, t, value⟩
private def court := "Amtsgericht N"

private def charges (id description : String) (capital : Evidence) (funds : Funds)
    (fallAt : Option Tick := some 90) : Extraordinary.Facts :=
  let e := fixture id description fallAt
  let a := asset e "Grundstück P" (.parcel "Flur P") 49
  let i : SuccessiveInheritanceAdministration.Expenditure.Item :=
    ⟨"Last L7", e, a, 49, .yes, .outsidePreservationUnder2124 .yes, funds, .at 52, .yes⟩
  ⟨i, .yes, capital, .yes, some ⟨e.matter.link, i.id, a.id, e.position.asOf, e.fall, .fullExtent .yes⟩⟩
private def capitalCharge := charges "T2126-extraordinary-capital-charge-paid-privately-reimbursed-on-fall"
  "Die besondere Ausgabe betrifft nach geprüfter Einordnung den Stammwert des Grundstücks. Alin hat sie tatsächlich aus Eigenvermögen getragen; der Nacherbfall liegt zeitlich danach."
  .yes (.initialHeirsOwn "Konto Alin" .yes)
private def chargeFromEstate := charges "T2126-estate-paid-extraordinary-burden-no-private-reimbursement"
  "Die außerordentliche Stammwertlast war zu begleichen und wurde nachweisbar allein aus der Erbschaft bezahlt."
  .yes (.fromEstate "Nachlasskonto" .yes)
private def currentLevy := charges "T2126-extraordinary-but-ordinary-use-charge-not-capital-burden"
  "Die außerordentliche Zahlungsverpflichtung entsteht nach den Fallfeststellungen aus der laufenden Nutzung; sie belastet den Stammwert ausdrücklich nicht."
  .no (.initialHeirsOwn "Konto Alin" .yes)
private def capitalClassificationOpen := charges "T2126-open-capital-attribution-and-still-pending-fall"
  "Stammwertbezug der außerordentlichen Last ist ungeklärt. Der Nacherbfall ist am Bewertungszeitpunkt noch nicht eingetreten."
  .unknown (.initialHeirsOwn "Konto Alin" .yes) none

private def information (id description : String) (granted : Evidence) : Information.Facts :=
  let e := fixture id description
  let k := key e "Auskunft A"
  ⟨e, k, 61, "Verwaltungsvorgang V3", .yes, granted,
    some (exempt e .information k.id 61), some (step k "Verlangen" k.successor k.initial 48),
    some (step k "Auskunft erteilt" k.initial k.successor 55)⟩
private def informationGranted := information "T2127-grounded-belief-and-actual-information-are-distinct"
  "Eine konkret zugeordnete Verwaltungsmaßnahme begründet nachweislich die Annahme der erheblichen Rechtsverletzung. Berta verlangt darüber getrennt Bestandsauskunft und erhält sie." .yes
private def informationOpen := information "T2127-unsupported-suspicion-leaves-information-open"
  "Die Zuordnung der Verwaltungshandlung ist klar. Wie tragfähig die Anhaltspunkte für eine erhebliche Verletzung sind, ist noch ungeklärt." .unknown
private def informationReleased : Information.Facts :=
  let f := information "T2127-specific-testamentary-release-covers-information-demand"
    "Die Anhaltspunkte für den Verdacht bestehen. Die konkret nachgewiesene testamentarische Befreiung umfasst diese Verpflichtung." .yes
  { f with exemption := some (exempt f.estate .information f.key.id 61 .yes) }
private def risk (id description : String) (origin : Security.RiskOrigin) : Security.Concern :=
  let e := fixture id description
  let k := key e "Sicherheitsforderung S"
  ⟨e, k, 61, origin, .yes, some (exempt e .securityAndAdministration k.id 61),
    some (step k "Sicherungsverlangen" k.successor k.initial 57)⟩
private def riskFinance := risk "T2128-unfavourable-finances-can-justify-security"
  "Die ermittelte ungünstige Vermögenslage Alins begründet nach Vorprüfung die konkrete Gefahr erheblicher Beeinträchtigung. Berta verlangt die zugeordnete Sicherheit." (.adverseFinances "Finanzlage 61" .yes)
private def riskConduct := risk "T2128-conduct-can-justify-security-before-violation"
  "Alins konkret zugeordnetes Verhalten begründet die Besorgnis einer erheblichen Rechtsverletzung. Eine bereits eingetretene Verletzung wird im Fall nicht vorausgesetzt." (.conduct "Verwaltungsakte T" .yes)
private def riskOpen := risk "T2128-connection-of-risk-to-conduct-or-standing-unverified"
  "Eine Besorgnis ist geäußert. Ob gerade das Verhalten Alins oder seine ungünstige Vermögenslage sie tragen, ist ungeklärt." .unclear

private def payment (k : ProcessKey) (paidAt : Tick) (legal : Evidence := .yes) : Security.Payment :=
  ⟨k, "Sicherheit bewirkt", k.initial, k.successor, .at paidAt, legal⟩
private def paymentFile (k : ProcessKey) (atTime : Option Tick) (complete : Evidence) : Security.PaymentFile :=
  ⟨atTime.toList.map (payment k ·), some 89, complete⟩
private def proceedings (id description : String) (paidAt : Option Tick) (atTime : Tick := 74)
    (complete : Evidence := .yes) : Security.Proceedings :=
  let e := fixture id description
  let k := key e "Sicherheit S17"
  ⟨e, k, court, atTime,
    step k "Verurteilung rechtskräftig" court k.initial 41, step k "Verwaltung statt Sicherheit" k.successor court 58,
    ⟨step k "Fristantrag" k.successor court 45, step k "Fristbestimmung" court k.initial 51, some 66, .yes⟩,
    paymentFile k paidAt complete, .yes⟩
private def overdue := proceedings "T2128-1052-final-title-and-expired-qualified-period-without-performance"
  "Ein rechtskräftiger Sicherheitstitel und Bertas wirksame gerichtliche Anträge sind passend belegt. Bei t66 ist die gesetzlich vorgeprüfte erste verspätete Zeitmarke. Bei t74 ist weiterhin keine genügende Sicherheitsleistung erfolgt." none
private def earlyProceedings := proceedings "T2128-1052-request-possible-before-court-period-expired"
  "Das Verwaltungsverlangen wurde bei t58 dem zuständigen Gericht gegenüber gestellt. Der Fristablauf steht bei der Beurteilung zu t63 noch aus." none 63
private def securedTimely := proceedings "T2128-1052-actual-sufficient-security-before-expiry"
  "Die wirksame und ausreichende Sicherheit ist bei t65 und damit vor der ersten ausgeschlossenen Marke t66 bewirkt." (some 65)
private def securedLateBeforeOrder := proceedings "T2128-1052-late-security-before-appointing-administrator"
  "Die genügende Sicherheit wurde bei t69 bereits vor dem erwogenen gerichtlichen Verwaltungsakt bei t74 erbracht. Die gerichtliche Sicherheitsfrist war zuvor abgelaufen." (some 69)
private def securityHistoryOpen := proceedings "T2128-1052-nonpayment-remains-open-on-incomplete-actual-ledger"
  "Rechtskraft und Fristablauf stehen fest. Der Sicherungsstand wurde nur unvollständig ermittelt." none 74 .unknown
private def otherJudgmentInFile : Security.Proceedings :=
  let f := proceedings "T2128-1052-different-final-title-cannot-support-this-conversion"
    "Das vorgelegte rechtskräftige Urteil betrifft eine andere Sicherheitsposition. Die tatsächlich titulierte Verurteilung für die im Fall angegebene Sicherheit bleibt gesondert." none
  { f with finalTitle := { f.finalTitle with key := { f.key with id := "Andere Sicherheitsposition" } } }

private def office (id description : String) (reverse : Bool := false) : Administration.Office :=
  let e := fixture id description
  let k := key e "Sicherheit S17"
  let first : Administration.Order := ⟨k, "Verwaltungsanordnung E1", court, "Vera", .at 67, .at 70, .yes, .yes, .wholeEstate⟩
  ⟨e, k, first, if reverse then
    .reversed ⟨k, "Aufhebungsanordnung A2", first.id, "Gericht für Aufhebung", .at 81, .at 83, .yes⟩
    else .noReversalThrough 89 .yes⟩

private def actualLate : Administration.Review :=
  let f := office "T2128-1052-later-proper-payment-triggers-duty-to-lift-only"
    "Die wirksame Verwaltungsanordnung liegt bei t70. Die vollständige Sicherheit stammt von t76. Ein rechtswirksamer Aufhebungsakt ist in der vollständigen Akte bis t79 nicht enthalten."
  ⟨f, 79, .yes, .yes, paymentFile f.key (some 76) .yes⟩
private def actualLift : Administration.Review :=
  let f := office "T2129-separately-proven-effective-reversal-ends-administration"
    "Sicherheit ist bei t76 nachträglich erbracht und die konkrete Verwaltungsanordnung wird nach einem eigenen Gerichtsbeschluss bei t83 ausdrücklich wirksam aufgehoben." true
  ⟨f, 88, .yes, .yes, paymentFile f.key (some 76) .yes⟩

private def disposition (id description : String) (t : Tick) (reverse : Bool := false) : Administration.Disposition :=
  let f := office id description reverse
  ⟨f, asset f.estate "Schiff P" (.registeredShip "SchR P") t, t, f.key.initial⟩
private def lossOfPower := disposition "T2129-operative-order-removes-authority-in-its-scope"
  "Die Verwaltungsanordnung ist wirksam und die Akte schließt eine Aufhebung bis zum Zeitpunkt der Verfügung über das konkrete Nachlassschiff aus." 76
private def beforeOrder := disposition "T2129-order-issuance-alone-does-not-remove-power-before-effect"
  "Gerichtlicher Erlass bei t67 und Wirksamwerden bei t70 sind getrennt. Untersucht wird die Rechtsmacht bei der Verfügung t69." 69
private def afterLift := disposition "T2129-loss-clause-no-longer-applies-after-effective-reversal"
  "Das Schiff fällt in den Sachbereich. Die Aufhebung wurde bereits bei t83 wirksam; die Rechtsmacht wird bei t86 geprüft." 86 true
private def transferScope (id description : String) (visibility : Evidence) : Administration.Derivation :=
  let d := disposition id description 76
  let e := d.office.estate
  let a : SuccessiveInheritanceAssets.Disposition.Scope :=
    ⟨e, d.subject, "Verfügung V1", "Uta", "Schiffseigentum Uta", "Buchrecht Alin", "Sperre M1", .at 76, .yes, .yes, .yes⟩
  let traffic : SuccessiveInheritanceAssets.Disposition.ShipReliance :=
    ⟨e.matter.link, "SchR P", a.asset.id, a.action, a.otherParty, a.registeredRight, a.restrictionId, e.position.nominee,
      .yes, .yes, .yes, .at 72, .at 74, some 74, .no, visibility⟩
  ⟨d, a, .ship traffic⟩
private def protectsTransfer := transferScope "T2129-derivation-protected-despite-operative-withdrawal"
  "Nach der wirksamen Entziehung wird über das Nachlassschiff verfügt. Der zugeordnete Registerschutz ist im entsprechenden rechtlichen Umfang geprüft; die Beschränkung fehlt im Buch und ist Uta bei der späteren Einigung unbekannt." .no
private def disclosedAgainstTransfer := transferScope "T2129-visible-restriction-precludes-register-reliance"
  "Die gerichtliche Verwaltungsentziehung ist für den maßgeblichen Erwerbsvorgang im Schiffsregister ersichtlich. Die schutzsuchende Person muss sie in dieser Fallzuordnung gegen sich gelten lassen." .yes

private def debtorCase (id description : String) (t : Tick) (know : Option Tick) (servedReversal : Option Tick)
    (otherDebtor : Bool := false) : Administration.DebtorReview :=
  let f := office id description true
  let noEvent : Administration.Channel := .noEventThrough 89 .yes
  let knowledge := know.elim noEvent fun t =>
    .established ⟨f.original.id, step f.key "Erstkundenwissen" "Cleo" (if otherDebtor then "Rita" else "Cleo") t⟩
  let reversal := servedReversal.elim noEvent fun t =>
    .established ⟨"Aufhebungsanordnung A2", step f.key "Zustellungsurkunde U" "Gerichtsvollzieher J" "Cleo" t⟩
  ⟨f, asset f.estate "Forderung F" (.claim "Cleo") t, "Cleo", t, ⟨f.original.id, knowledge, noEvent⟩,
    some ⟨"Aufhebungsanordnung A2", noEvent, reversal⟩⟩
private def debtorBeforeKnowledge := debtorCase "T2129-claim-debtor-not-yet-aware-of-effective-withdrawal"
  "Die Entziehung wirkt in ihrer allgemeinen Rechtsposition ab t70. Cleo erfährt bei t77 von der Entscheidung; hinsichtlich der Forderung wird sein Kenntnisstand bei t74 bewertet." 74 (some 77) (some 88)
private def debtorBeforeLiftNotice := debtorCase "T2129-effective-reversal-still-nonopposable-to-debtor-before-service"
  "Cleo kennt die Entziehung ab t77. Die Aufhebung wirkt bei t83 rechtlich, ihre Zustellung an Cleo erfolgt erst bei t88. Geprüft wird t86." 86 (some 77) (some 88)
private def debtorAfterLiftNotice := debtorCase "T2129-formal-service-of-reversal-makes-lift-opposable"
  "Die wirksame Aufhebung wird dem ursprünglich informierten Cleo bei t88 durch den ordnungsgemäßen Zustellvorgang mitgeteilt. Geprüft wird t89." 89 (some 77) (some 88)
private def wrongDebtNotice := debtorCase "T2129-knowledge-record-of-other-person-does-not-establish-status"
  "Die vorgelegte Wissensakte nennt eine andere Person als den betreffenden Forderungsschuldner. Dessen tatsächlicher Kenntnisstand bleibt offen." 80 (some 77) none true

private def returnCase (id description : String) (condition : Evidence := .yes)
    (fallAt : Option Tick := some 90) (delivery : Tick := 112) : Surrender.Facts :=
  let e := fixture id description fallAt
  let k := key e "Herausgabe H"
  let a := asset e "Nachlassgrundstück L" (.parcel "Flur L") (fallAt.getD 90)
  ⟨e, k, a, .ordinary .yes, some ⟨step k "Tatsächliche Herausgabe" k.initial k.successor delivery, a.id, some delivery, condition⟩⟩
private def fullReturn := returnCase "T2130-proper-condition-until-actual-surrender-after-fall"
  "Der Nacherbfall liegt bei t90, die tatsächliche Herausgabe an Berta bei t112. Der zu diesem Zeitpunkt geprüfte Zustand entspricht ordnungsmäßig fortgesetzter Verwaltung."
private def conditionOpen := returnCase "T2130-actual-delivery-with-condition-assessment-open"
  "Alin übergibt das Grundstück bei t112. Der Zustand ist festgestellt, ob er ordnungsmäßiger Verwaltung bis zur Herausgabe entspricht, bleibt offen." .unknown
private def deliveryTooEarly := returnCase "T2130-earlier-transfer-is-not-the-post-fall-surrender"
  "Der Nacherbfall ist bei t90 eingetreten. Die einzige erfasste Übergabe erfolgte bei t76. Sie ist im Prüfmodell von der geforderten Herausgabe nach Nacherbfall getrennt." .yes (some 90) 76
private def limited (id description : String) (present : Evidence) (t : Tick := 90) : Surrender.Facts :=
  let f := returnCase id description
  { f with treatment := .limitedToRemaining ⟨f.estate.matter.link, f.property.id, t, .yes, present⟩ }
private def retainedReturn := limited "T2130-2138-limited-duty-covers-asset-present-at-fall"
  "Die geprüfte Befreiung beschränkt die Herausgabepflicht. Dieses konkret bezeichnete Grundstück ist bei t90 beim Vorerben noch vorhanden." .yes
private def absentOnFall := limited "T2130-2138-limited-duty-does-not-cover-absent-item"
  "In der Rechtslage begrenzter Herausgabepflicht ist der betroffene Gegenstand zum tatsächlichen Nacherbfall nicht mehr beim Vorerben vorhanden. Mögliche Ersatzansprüche bleiben gesondert." .no
private def presenceTooLate := limited "T2130-2138-later-inventory-is-not-a-snapshot-at-fall"
  "Die vorgelegte Bestandsaufnahme betrifft allein t112. Für den maßgeblichen Nacherbfall t90 liegt kein zugeordneter Bestandsbefund vor." .yes 112

private def accounts (id description : String) (requestAt : Tick) (early : Evidence := .unknown) : Surrender.Accounting :=
  let e := fixture id description
  let k := key e "Rechenschaft über Verwaltung V"
  ⟨e, k, 130, some (step k "Rechenschaft verlangt" k.successor k.initial requestAt),
    some (step k "Rechenschaft tatsächlich erteilt" k.initial k.successor 124), some (exempt e .accounting k.id 130), early⟩
private def accounted := accounts "T2130-accounting-based-on-separate-post-fall-demand"
  "Berta verlangt nach Nacherbfall t90 bei t104 Rechenschaft über den konkret bezeichneten Sachbereich. Alin gibt sie wirksam und vollständig bei t124." 104
private def oldAccountingOpen := accounts "T2130-earlier-demand-with-unclear-continuing-effect"
  "Das Rechenschaftsverlangen ging bereits bei t78 vor dem Nacherbfall zu. Seine rechtliche Fortwirkung nach Nacherbfall ist noch nicht geprüft." 78
private def oldAccountingMaintained := accounts "T2130-earlier-demand-with-established-post-fall-effect"
  "Für das nachweislich vorzeitig erklärte Rechenschaftsverlangen ist seine konkrete Wirksamkeit nach dem Eintritt der Nacherbfolge bei t90 ausdrücklich als Rechtsprämisse geklärt." 78 .yes

private def farm (id description : String) (kind : Agriculture.Category := .farmland) : Agriculture.Facts :=
  ⟨returnCase id description, kind, .yes, .yes⟩
private def produce (id description : String) (kind : Agriculture.ProduceKind) (valuation : Agriculture.Valuation)
    (yearStart : Tick := 45) : Agriculture.Produce :=
  let f := farm id description
  ⟨f, ⟨f.returned.key, f.returned.property.id, yearStart, 110, 90, .yes⟩, "Frucht- oder Holzpartie P", 90,
    kind, valuation, some 32, .yes⟩
private def valuedFruit := produce "T2130-596a-unseparated-season-fruit-with-risk-adjustment"
  "Ein landwirtschaftliches Grundstück ist beim Nacherbfall innerhalb des rechtlich bestimmten Wirtschaftsjahrs zurückzugewähren. Die erst später zu trennenden Früchte sind zugeordnet und der Wert berücksichtigt das Ernterisiko." (.annualFruit .yes .yes) (.verifiedAmount 430 .yes)
private def seasonalFruit := produce "T2130-596a-seasonally-unavailable-valuation-triggers-specific-costs"
  "Für die ungetrennte rechtzeitig zu erntende Frucht kann aus jahreszeitlichen Gründen noch kein Wert festgestellt werden. Die zugeordneten Bewirtschaftungsaufwendungen von 32 Einheiten sind rechtlich geprüft." (.annualFruit .yes .yes) (.cannotValueForSeasonalReasons .yes)
private def unknownFruit := produce "T2130-596a-unknown-value-is-not-proof-of-seasonal-impossibility"
  "Die Einordnung als bei Übergang noch nicht getrennte Frucht steht fest. Gründe für das Fehlen einer verlässlichen Wertbestimmung sind offen." (.annualFruit .yes .yes) .unclear
private def boundaryFruit := produce "T2130-596a-endpoint-is-outside-modelled-midyear-predicate"
  "Die Ereignisse liegen genau am rechtlich bestimmten Beginn des Wirtschaftsjahrs. Die Fallprämisse eines Übergangs im Laufe des Wirtschaftsjahrs ist damit im Modell nicht erfüllt." (.annualFruit .yes .yes) (.verifiedAmount 430 .yes) 90
private def plannedTimber := produce "T2130-596a-planned-but-not-yet-felled-timber-reimbursed"
  "Das Holz ist im rechtlich bestimmten Wirtschaftsplan zum Einschlag vorgesehen und beim Eintritt der Nacherbfolge noch stehend. Der rechtlich relevante Wert enthält die passende Risikoberücksichtigung." (.standingTimber .yes .yes) (.verifiedAmount 430 .yes)
private def notPlannedTimber := produce "T2130-596a-standing-timber-without-planned-felling"
  "Das Holz ist stehend, war rechtlich aber nicht zum Einschlag vorgesehen. Die vorliegende Wertschätzung begründet den Wertersatz in diesem Ast nicht." (.standingTimber .no .yes) (.verifiedAmount 430 .yes)

private def timber (id description : String) (amount : Nat) : Agriculture.Felling :=
  let f := farm id description
  ⟨f, f.returned.estate.matter.link, f.returned.property.id, "Einschlag H", f.returned.estate.fall,
    12, amount, .yes, .yes, some 80, .yes⟩
private def overcut := timber "T2130-596a-excess-felling-number-and-separate-damages"
  "Alin hat im konkret festgelegten Nutzungsabschnitt 20 statt der zulässigen 12 Einheiten tatsächlich eingeschlagen. Der ermittelte Wert bezieht sich nur auf den Überschuss." 20
private def ordinaryCut := timber "T2130-596a-no-compensation-for-volume-within-permitted-felling"
  "Die Einschlagsmenge liegt unter der im gleichen Zeitabschnitt ordnungsmäßig zulässigen Nutzung. Ein sonstiger Schaden bleibt eine gesonderte Rechtsfrage." 11

private def stock (id description : String) (kind : Agriculture.Category) (original : Nat) (better : Evidence) : Agriculture.Stock :=
  let f := farm id description kind
  ⟨f, f.returned.estate.matter.link, f.returned.property.id, "Saatgut S", f.returned.estate.fall, original, 24, 18,
    .yes, .yes, better, some 10, .yes⟩
private def noIncomingStock := stock "T2130-596b-leave-existing-essential-stock-even-if-zero-received"
  "Das Landgut hat im maßgeblichen Zeitpunkt 24 Einheiten Saatgut. Zur Wirtschaftsfortführung bis zur nächsten Ernte sind 18 nötig. Alin hatte keine vergleichbaren Erzeugnisse übernommen." .agriculturalEstate 0 .no
private def betterStock := stock "T2130-596b-higher-quality-can-justify-compensation-at-equal-quantity"
  "18 Einheiten sind in gleicher Menge wie anfänglich übernommen zurückzulassen. Der zurückzulassende Bestand ist nach dem Fallbefund von besserer Beschaffenheit." .agriculturalEstate 18 .yes
private def noStockOnFarmland := stock "T2130-596b-farmland-alone-does-not-trigger-landgut-stock-rule"
  "Beim Gegenstand handelt es sich nur um ein landwirtschaftliches Grundstück. Sonstige Vorratspflichten als Ergebnis eines Landguts sind damit nicht belegt." .farmland 0 .no
private def stockCapped : Agriculture.Stock :=
  let f := stock "T2130-596b-retention-is-limited-to-existing-stock"
    "Der vorhandene Vorrat reicht mit neun Einheiten für den Bedarf von 18 Einheiten bis zur nächsten Ernte nicht aus. Der gesetzliche ausgewertete Anspruch betrifft die vorhandenen Erzeugnisse." .agriculturalEstate 4 .no
  { f with present := 9 }

private def care (id description : String) (belowOwn gross harmfulIntent : Evidence) : ManagementCare.Facts :=
  let e := fixture id description
  ⟨e, .administration "Verwaltungsvorgang V", .at 44, .yes, some (exempt e .managementCare "Verwaltungsvorgang V" 44),
    belowOwn, harmfulIntent, gross, .yes, none⟩
private def ordinarilyCareful := care "T2131-own-usual-measure-and-correctly-observed-care"
  "Alin hat im geprüften Verhalten seine übliche Sorgfalt in eigenen Angelegenheiten eingehalten. Grobe Fahrlässigkeit und Vorsatz sind jeweils ausdrücklich ausgeschlossen." .no .no .no
private def ownCareViolated := care "T2131-falling-below-own-care-supports-responsibility"
  "Bei der Nachlassverwaltung unterschreitet Alin nach geprüfter Einordnung seine in ähnlichen eigenen Angelegenheiten übliche Sorgfalt. Die Verantwortlichkeitsfähigkeit ist gesondert geklärt." .yes .no .no
private def grossNegligence := care "T2131-277-failure-is-gross-despite-individually-usual-behaviour"
  "Der Vorerbe verfuhr wie nachweislich in eigenen Angelegenheiten. Die konkrete Handlung ist nach rechtlicher Prüfung gleichwohl grob fahrlässig." .no .yes .no
private def careUnexamined := care "T2131-open-personal-practice-leaves-simple-fault-open"
  "Für den gesetzlich zugeordneten Sorgfaltsmaßstab ist das konkrete Verhalten in eigenen Angelegenheiten unvollständig festgestellt. Grobe Fahrlässigkeit und Vorsatz werden ausgeschlossen." .unknown .no .no
private def wearCase (id description : String) (usage gross : Evidence) (related : Bool := true) : ManagementCare.Facts :=
  let f := care id description .no gross .no
  let e := f.estate
  let a := asset e "Mobile Anlage M" .movable 44
  { f with subject := .deteriorationOf "Verwaltungsvorgang V" a
           wear := some ⟨"Verwaltungsvorgang V", e.matter.link, if related then a.id else "Fremde Anlage", .at 47, .yes, usage⟩ }
private def properWear := wearCase "T2132-normal-wear-of-authorized-use-is-not-attributable"
  "Die Anlage im Nachlass verschleißt nach dem konkret belegten Kausalverlauf bei ordnungsmäßiger Benutzung. Alins Verhalten gibt unabhängig davon keinen Anhalt für grobe Fahrlässigkeit." .yes .no
private def useMismatch := wearCase "T2132-finding-for-different-asset-does-not-establish-ordinary-use"
  "Der Untersuchungsbericht über den ordnungsmäßigen Verschleiß betrifft eine andere Anlage. Für die bezeichnete Sache fehlt der entsprechende Nachweis." .yes .no false
private def disputedWear := wearCase "T2132-conflicting-evidence-for-same-causal-extent"
  "Derselbe Verschleiß in demselben Ausschnitt soll ausschließlich durch ordnungsmäßige Benutzung entstanden sein und zugleich auf einer grob pflichtwidrigen Benutzung beruhen. Beide Belege sind positiv eingestellt." .yes .yes

private def allCases : List Case :=
  ([capitalCharge, chargeFromEstate, currentLevy, capitalClassificationOpen].map fun v => { estate := v.item.estate, charges := some v }) ++
  ([informationGranted, informationOpen, informationReleased].map fun v => { estate := v.estate, information := some v }) ++
  ([riskFinance, riskConduct, riskOpen].map fun v => { estate := v.estate, risk := some v }) ++
  ([overdue, earlyProceedings, securedTimely, securedLateBeforeOrder, securityHistoryOpen, otherJudgmentInFile].map
    fun v => { estate := v.estate, proceedings := some v }) ++
  ([actualLate, actualLift].map fun v => { estate := v.office.estate, administration := some v }) ++
  ([lossOfPower, beforeOrder, afterLift].map fun v => { estate := v.office.estate, disposition := some v }) ++
  ([protectsTransfer, disclosedAgainstTransfer].map fun v => { estate := v.disposition.office.estate, derivation := some v }) ++
  ([debtorBeforeKnowledge, debtorBeforeLiftNotice, debtorAfterLiftNotice, wrongDebtNotice].map
    fun v => { estate := v.office.estate, debtor := some v }) ++
  ([fullReturn, conditionOpen, deliveryTooEarly, retainedReturn, absentOnFall, presenceTooLate].map fun v => { estate := v.estate, returned := some v }) ++
  ([accounted, oldAccountingOpen, oldAccountingMaintained].map fun v => { estate := v.estate, accounts := some v }) ++
  ([valuedFruit, seasonalFruit, unknownFruit, boundaryFruit, plannedTimber, notPlannedTimber].map fun v => { estate := v.farm.returned.estate, produce := some v }) ++
  ([overcut, ordinaryCut].map fun v => { estate := v.farm.returned.estate, timber := some v }) ++
  ([noIncomingStock, betterStock, noStockOnFarmland, stockCapped].map fun v => { estate := v.farm.returned.estate, stock := some v }) ++
  ([ordinarilyCareful, ownCareViolated, grossNegligence, careUnexamined, properWear, useMismatch, disputedWear].map
    fun v => { estate := v.estate, management := some v })

private def status (g : Guard) : Evidence := if g.established then .yes else if g.established false then .no else .unknown
private def found (fs : List (Branch String)) (id : String) : Option (Branch String) := fs.find? (·.id == id)

/-- The extra charge, the route of actual funding and the later triggering event are independently constrained. -/
theorem extraordinary_capital_burdens_are_distinct_from_current_expenses_and_private_payment :
    ([capitalCharge, chargeFromEstate, currentLevy, capitalClassificationOpen].map
      (fun f => (status f.capitalBurden, status f.estateFunds, status f.ownReimbursement)) =
      [(.yes, .yes, .yes), (.yes, .yes, .no), (.no, .no, .no), (.unknown, .unknown, .no)]) ∧
    (found capitalCharge.findings "2126-reimbursement-of-capital-charge-paid-from-own-funds-on-fall").bind (·.eventAt) =
      some 90 := by decide

/-- The § 2127 breach assessment does not replace the independently qualified two sources of risk in § 2128. -/
theorem information_and_security_have_separate_causal_and_qualified_risk_requirements :
    ([informationGranted, informationOpen, informationReleased].map (fun f => (status f.right, status f.given)) =
      [(.yes, .yes), (.unknown, .unknown), (.no, .no)]) ∧
    ([riskFinance, riskConduct, riskOpen].map (fun f => status f.requested) = [.yes, .yes, .unknown]) := by decide

/-- The judicial remedy depends on the specified title, an elapsed valid period and the actual payment file. -/
theorem administration_requires_separate_request_deadline_and_absence_of_sufficient_security :
    ([overdue, earlyProceedings, securedTimely, securedLateBeforeOrder, securityHistoryOpen, otherJudgmentInFile].map
      (fun f => (status (f.canRequestAdministration f.examinedAt), status (f.mayOrderAt f.examinedAt),
        status (f.timely f.examinedAt))) =
      [(.yes, .yes, .no), (.yes, .no, .no), (.no, .no, .yes), (.no, .no, .no), (.unknown, .unknown, .unknown), (.no, .no, .no)]) ∧
    status actualLate.mustLift = .yes ∧ status (actualLate.office.active actualLate.asOf [substituteId]) = .yes ∧
    status actualLift.mustLift = .no ∧ status (actualLift.office.active actualLift.asOf [substituteId]) = .no := by decide

/-- An operative court order affects a definite item and still leaves corresponding acquisition protection possible. -/
theorem withdrawal_and_reversal_have_distinct_dates_and_preserve_qualified_traffic_protection :
    ([lossOfPower, beforeOrder, afterLift].map (fun f => status f.lossOfPower) = [.yes, .no, .no]) ∧
    status protectsTransfer.protected = .yes ∧ status protectsTransfer.disposition.lossOfPower = .yes ∧
    status disclosedAgainstTransfer.protected = .no := by decide

/-- The relative position of a claim debtor is evaluated at the time of each legal change and its own notice. -/
theorem debtor_knowledge_and_service_for_each_order_are_temporally_independent :
    ([debtorBeforeKnowledge, debtorBeforeLiftNotice, debtorAfterLiftNotice, wrongDebtNotice].map
      (fun f => (status f.withdrawalCanBeOpposed, status f.reversalCanBeOpposed, status f.withdrawalStillAppliesToDebtor)) =
      [(.no, .no, .no), (.yes, .no, .yes), (.yes, .yes, .no), (.unknown, .no, .unknown)]) := by decide

/-- The law of surrender distinguishes the original condition measure from the statutory limit for remaining assets. -/
theorem surrender_accounting_and_remaining_estate_require_their_own_timed_evidence :
    ([fullReturn, conditionOpen, deliveryTooEarly, retainedReturn, absentOnFall, presenceTooLate].map
      (fun f => (status f.owesReturn, status f.conditionMet)) =
      [(.yes, .yes), (.yes, .unknown), (.yes, .no), (.yes, .no), (.no, .no), (.unknown, .unknown)]) ∧
    status accounted.completed = .yes ∧ status oldAccountingOpen.owes = .unknown ∧ status oldAccountingMaintained.owes = .yes ∧
    (found oldAccountingMaintained.findings "2130-account-owed-on-specific-demand-after-fall").bind (·.eventAt) = some 90 := by decide

/-- Under the agriculture analogy the three commodities involve separate tests for value, expenses and retained stock. -/
theorem agricultural_return_distinguishes_fruit_timber_and_stock_obligations :
    ([valuedFruit, seasonalFruit, unknownFruit, boundaryFruit, plannedTimber, notPlannedTimber].map
      (fun f => (status f.valueOwed, status f.expensesOwed)) =
      [(.yes, .no), (.no, .yes), (.unknown, .unknown), (.no, .no), (.yes, .no), (.no, .no)]) ∧
    status overcut.oweValue = .yes ∧ status ordinaryCut.oweValue = .no ∧
    ([noIncomingStock, betterStock, noStockOnFarmland, stockCapped].map
      (fun f => (f.toLeave, status f.requirements, status f.additional)) =
      [(18, .yes, .yes), (18, .yes, .yes), (18, .no, .no), (9, .yes, .yes)]) := by decide

/-- The owner's habits do not displace gross negligence or a proved exception for proper use. -/
theorem customary_care_and_proper_use_are_scoped_and_contradictory_evidence_stays_open :
    ([ordinarilyCareful, ownCareViolated, grossNegligence, careUnexamined, properWear, useMismatch, disputedWear].map
      (fun f => (status f.attributable, status f.notResponsibleForWear)) =
      [(.no, .no), (.yes, .no), (.yes, .no), (.unknown, .no), (.no, .yes), (.no, .unknown), (.unknown, .unknown)]) ∧
    disputedWear.inputConsistent.gaps.any (·.evidence == .disputed) := by decide

end Examples

def package : Package := ⟨"successive-inheritance-protection",
  "Sicherung, Herausgabe und Verantwortlichkeit in der Vorerbschaft (§§ 2126–2132 BGB)",
  Examples.allCases.map Case.toPackageCase⟩

end GermanLegalLean.BGB.SuccessiveInheritanceProtection
