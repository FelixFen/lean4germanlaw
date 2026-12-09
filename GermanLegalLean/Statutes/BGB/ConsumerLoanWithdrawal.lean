import GermanLegalLean.Statutes.BGB.ConsumerLoanScope
import GermanLegalLean.Statutes.BGB.ConsumerContractDuties
import GermanLegalLean.Statutes.BGB.Deadlines

namespace GermanLegalLean.BGB.ConsumerLoanWithdrawal

open ConsumerLoanScope (Assessment)
open LoanObligations (LoanRef)
open AvoidanceGrounds (Moment Observation)

abbrev ordinarySource := "bgb.495.1.1.statutory-withdrawal-for-consumer-loans"
abbrev exclusionSource := "bgb.495.2.1.withholding-the-mentioned-right-in-exception-cases"
abbrev hardshipSource := "bgb.495.2.1.1.qualifying-mortgage-repayment-agreement"
abbrev notarySource := "bgb.495.2.1.2.mandatory-notarisation-with-specified-confirmation"
abbrev overdraftSource := "bgb.495.2.1.3.qualifying-overdraft-in-section-505"
abbrev reflectionSource := "bgb.495.3.1.at-least-seven-days-reflection-before-mortgage-contract"
abbrev bindingSource := "bgb.495.3.2.lender-bound-during-reflection"
abbrev handingSource := "bgb.495.3.3.period-starts-with-delivery-of-offer"
abbrev publicRouteSource := "bgb.495.4.1.public-interest-mortgage-withdrawal-under-section-312g"
abbrev specialInfoSource := "bgb.495.4.2.time-does-not-start-before-required-information"

private def premise (source label : String) (value : Evidence) : Guard := .fact label value [source]

structure MortgageRescheduling where
  current : LoanRef
  previous : LoanRef
  assessedAt : Moment
  originallyMortgageLoanUnderApplicableLaw : Evidence := .unknown
  entitledToTerminateItForPaymentDefault : Evidence := .unknown
  repaymentArrangementSupplementsOrReplaces : Evidence := .unknown
  avoidedJudicialProceedingsThroughArrangement : Evidence := .unknown
  remainingOldDebtCent : Option Nat := none
  newTotalWithinArticle247Section3Cent : Option Nat := none
  comparableInSameUnitAndAtExactTime : Evidence := .unknown
  currentLenderIsEntitledInOriginalLoan : Evidence := .unknown
  deriving Repr

def MortgageRescheduling.applies (r : MortgageRescheduling) (c : ConsumerLoanScope.Context) : Guard :=
  c.sameLoan r.current hardshipSource "Umschuldung" (.all [
    .check "Beleg betrifft den rechtlich einschlägigen Zeitpunkt und das bezeichnete Ursprungsdarlehen dieses Darlehensnehmers"
      (r.assessedAt.tick? == c.timeMark && !r.previous.loan.isEmpty && r.previous.loan != r.current.loan &&
        r.previous.borrower == r.current.borrower && !r.previous.lender.isEmpty),
    premise hardshipSource "Der jetzige Darlehensgeber ist auch im konkreten Ursprungsvertrag in diesem Zeitpunkt rechtlich Gläubiger"
      r.currentLenderIsEntitledInOriginalLoan,
    premise hardshipSource "Der nach anwendbarem früherem Recht beurteilte Ursprungsvertrag ist ein Immobiliar-Verbraucherdarlehen"
      r.originallyMortgageLoanUnderApplicableLaw,
    premise hardshipSource "Der Darlehensgeber ist wegen Zahlungsverzugs zur Kündigung des konkreten ursprünglichen Vertrags berechtigt"
      r.entitledToTerminateItForPaymentDefault,
    premise hardshipSource "Die Rückzahlungsvereinbarung ergänzt oder ersetzt genau den Ursprungsvertrag"
      r.repaymentArrangementSupplementsOrReplaces,
    premise hardshipSource "Durch diese Rückzahlungsvereinbarung wird ein konkret einschlägiges gerichtliches Verfahren vermieden"
      r.avoidedJudicialProceedingsThroughArrangement,
    premise hardshipSource "Gesamtbetrag nach Art. 247 § 3 EGBGB und Restschuld sind zum maßgeblichen Zeitpunkt in derselben Einheit ermittelt"
      r.comparableInSameUnitAndAtExactTime,
    match r.newTotalWithinArticle247Section3Cent, r.remainingOldDebtCent with
    | some total, some old => .check s!"Gesamtbetrag von {total} Cent ist kleiner als die ursprüngliche Restschuld von {old} Cent" (total < old)
    | _, _ => premise hardshipSource "Gesamtbetrag der Vereinbarung oder Restschuld des Ursprungsvertrags fehlt" .unknown])

structure NotaryCertificate where
  loan : LoanRef
  instrument : String
  actualConfirmation : Observation
  legallyRequiresNotarialRecording : Evidence := .unknown
  byCompetentNotaryForThisLoan : Evidence := .unknown
  confirmsPrecontractRights491aOneTwo : Evidence := .unknown
  confirmsContractRights492OneTwoThree : Evidence := .unknown
  legallyEffectiveForThisConclusion : Evidence := .unknown
  deriving Repr

def NotaryCertificate.applies (n : NotaryCertificate) (c : ConsumerLoanScope.Context) : Guard :=
  c.sameLoan n.loan notarySource "Notarielle Bestätigung" (.all [
    .check "Konkrete Urkunde der Bestätigung ist bezeichnet" !n.instrument.isEmpty,
    n.actualConfirmation.seen c.asOf "Rechtlich einschlägige Bestätigung des zuständigen Notars" [notarySource],
    premise notarySource "Die notarielle Beurkundung des konkreten Darlehens ist gesetzlich erforderlich"
      n.legallyRequiresNotarialRecording,
    premise notarySource "Der zuständige Notar hat den konkreten Darlehensvertrag rechtlich beachtlich bestätigt"
      n.byCompetentNotaryForThisLoan,
    premise notarySource "Bestätigung umfasst die Rechte aus § 491a Abs. 1 und 2"
      n.confirmsPrecontractRights491aOneTwo,
    premise notarySource "Bestätigung umfasst die Rechte aus § 492 Abs. 1 bis 3"
      n.confirmsContractRights492OneTwoThree,
    premise notarySource "Die notarielle Bestätigung ist für den maßgeblichen Vertragsabschluss rechtlich einschlägig"
      n.legallyEffectiveForThisConclusion])

structure OverdraftReview where
  loan : LoanRef
  account : String
  assessedAt : Moment
  legallyCorrespondsTo505 : Evidence := .unknown
  feeAgreement : Observation := .unknown
  feeAgreementForThisAccount : Evidence := .unknown
  deriving Repr

def OverdraftReview.applies (r : OverdraftReview) (c : ConsumerLoanScope.Context) : Guard :=
  c.sameLoan r.loan overdraftSource "Überziehungsbefund"
    (if r.assessedAt.tick? != c.timeMark || r.account.isEmpty then
      premise overdraftSource "Ein für das bezeichnete Konto zum maßgeblichen Zeitpunkt passender Rechtsbefund nach § 505 ist offen" .unknown
    else premise overdraftSource "Das konkrete Darlehen über die geduldete Überziehung entspricht rechtlich § 505"
      r.legallyCorrespondsTo505)

def OverdraftReview.feePact (r : OverdraftReview) (c : ConsumerLoanScope.Context) : Guard := .all [
  r.applies c,
  r.feeAgreement.seen c.asOf "Abschluss der Entgeltvereinbarung zur Duldung der konkreten Kontoüberziehung" [overdraftSource],
  premise overdraftSource "Entgeltvereinbarung betrifft genau dieses Konto und bestimmt den zeitlichen Bezug nach Art. 229 § 71 Abs. 1 Satz 3 EGBGB"
    r.feeAgreementForThisAccount]

def OverdraftReview.feeModern (r : OverdraftReview) (c : ConsumerLoanScope.Context) : Guard := .all [
  r.feePact c,
  match r.feeAgreement.when? with
  | some agreed => .check "Maßgebliche Entgeltvereinbarung wurde ab dem 20. November 2026 getroffen"
      (ConsumerLoanScope.reformCutoff.noLaterThan agreed)
  | none => premise overdraftSource "Maßgebliches Abschlussdatum der vorausgehenden Entgeltvereinbarung ist offen" .unknown]

structure Facts where
  loan : ConsumerLoanScope.Facts
  restructuring : Assessment MortgageRescheduling := .unknown
  notarised : Assessment NotaryCertificate := .unknown
  overdraft : Assessment OverdraftReview := .unknown
  deriving Repr

def Facts.withinOrdinaryScope (f : Facts) : Guard := .all [
  f.loan.withinScope (.withdrawal .remaining),
  match f.overdraft with
  | .recorded account => .any [.deny (account.applies f.loan.context), account.feeModern f.loan.context]
  | _ => .top]

def Facts.forRescheduling (f : Facts) : Guard :=
  f.restructuring.guard hardshipSource "Einschlägige Rückzahlungsvereinbarung über das frühere Immobiliar-Verbraucherdarlehen"
    (fun r => r.applies f.loan.context)

def Facts.forNotarisation (f : Facts) : Guard :=
  f.notarised.guard notarySource "Notariell zwingender Vertrag mit vollständiger beachtlicher Bestätigung"
    (fun r => r.applies f.loan.context)

def Facts.forOverdraft (f : Facts) : Guard :=
  f.overdraft.guard overdraftSource "Für die konkrete Sache einschlägiger § 505"
    (fun r => r.applies f.loan.context)

def Facts.earlierFeePact (f : Facts) : Guard := match f.overdraft with
  | .recorded account => .all [account.feePact f.loan.context, .deny (account.feeModern f.loan.context)]
  | _ => premise overdraftSource "Ein zugeordnetes früheres Entgeltabrededatum ist offen" .unknown

def Facts.exception (f : Facts) : Guard := .any [f.forRescheduling, f.forNotarisation, f.forOverdraft]

def Facts.ordinaryRight (f : Facts) : Guard := .all [
  f.withinOrdinaryScope, f.loan.context.formed, .deny f.exception]

def Facts.excludedRight (f : Facts) : Guard := .all [
  f.withinOrdinaryScope, f.loan.context.formed, f.exception]

def Facts.reflectionOwed (f : Facts) : Guard := .all [f.withinOrdinaryScope, f.loan.immovable, f.exception]

structure OfferReview where
  loan : LoanRef
  offer : String
  borrower : String
  handed : Observation
  actuallyHandedOverThisOffer : Evidence := .unknown
  affordedThrough : Option Moment := none
  affordedTermLegallySettled : Evidence := .unknown
  conclusionAfterHandingAtSharedTick : Evidence := .unknown
  purposeOfPeriod : Deadlines.Purpose := .unknown
  holidays : Deadlines.Holidays := []
  observationTime : Moment
  offerRemainsUnacceptedAndOutstandingHere : Evidence := .unknown
  thisOfferAcceptedAtConcludingContract : Evidence := .unknown
  observationPrecedesAcceptanceAtSharedTick : Evidence := .unknown
  deriving Repr

def OfferReview.delivery (r : OfferReview) (f : Facts) : Guard :=
  let c := f.loan.context
  c.sameLoan r.loan handingSource "Ausgehändigtes Vertragsangebot" (.all [
    .check "Angebotsakte und tatsächlicher Empfänger sind bezeichnet" (!r.offer.isEmpty && r.borrower == c.reference.borrower),
    r.handed.seen c.asOf "Das zugeordnete Vertragsangebot ist dem Darlehensnehmer tatsächlich ausgehändigt" [handingSource],
    premise handingSource "Aushändigung betrifft das konkrete Angebot dieses Immobiliar-Verbraucherdarlehens"
      r.actuallyHandedOverThisOffer,
    match c.stage, r.handed.when? with
    | .concluded, some t =>
      if t.tick? == c.timeMark then premise handingSource
        "Bei gleicher Zeitmarke ist die Aushändigung vor Abschluss des konkreten Vertrags belegt" r.conclusionAfterHandingAtSharedTick
      else .check "Tatsächliche Aushändigung liegt vor dem schon erfolgten Vertragsschluss" (t.noLaterThan c.atTime)
    | _, _ => .top])

def OfferReview.minimumBoundary (r : OfferReview) : Option Tick := do
  let received ← r.handed.when?
  let ending ← (Deadlines.evaluate .statute (.period received.day .event (.days 7) r.purposeOfPeriod) r.holidays).firstAfter?
  let midnight : Moment := ⟨ending, 0⟩
  midnight.tick?

def OfferReview.minimumOffered (r : OfferReview) (f : Facts) : Guard := .all [
  f.reflectionOwed, r.delivery f,
  premise reflectionSource "Der dem Darlehensnehmer tatsächlich eingeräumte Bedenkzeitraum ist rechtlich bestimmt"
    r.affordedTermLegallySettled,
  match r.minimumBoundary, r.affordedThrough.bind Moment.tick? with
  | some statutory, some offered =>
    .check s!"Das eingeräumte Fristende t={offered} reicht bis zur ersten Marke nach der gesetzlichen Mindestfrist t={statutory}" (statutory ≤ offered)
  | _, _ => premise reflectionSource "Kalendermäßige Mindestfrist oder bezeugte Dauer des Angebots sind noch offen" .unknown]

def OfferReview.outstanding (r : OfferReview) (c : ConsumerLoanScope.Context) : Guard :=
  let observed := premise bindingSource "Dieses Angebot war zum beurteilten Zeitpunkt noch nicht angenommen und rechtlich einschlägig"
    r.offerRemainsUnacceptedAndOutstandingHere
  match c.stage with
  | .concluded =>
    let shared := r.observationTime.tick? == c.timeMark
    if (r.observationTime.noLaterThan c.atTime && !shared) ||
      (shared && r.observationPrecedesAcceptanceAtSharedTick == .yes) then observed
    else match r.thisOfferAcceptedAtConcludingContract with
      | .yes =>
        if shared && r.observationPrecedesAcceptanceAtSharedTick != .no then
          premise bindingSource "Reihenfolge der beurteilten Bindung und der Annahme desselben Angebots ist offen"
            (if r.observationPrecedesAcceptanceAtSharedTick == .disputed then .disputed else .unknown)
        else if observed.established then
          premise bindingSource "Dasselbe Angebot soll trotz belegter früherer Annahme weiterhin offen sein" .disputed
        else .check "Das konkret bezeichnete Angebot ist bereits angenommen worden" false
      | .no => observed
      | .unknown => premise bindingSource "Ob der tatsächlich geschlossene Vertrag auf genau diesem früheren Angebot beruht, ist offen" .unknown
      | .disputed => premise bindingSource "Zuordnung des angenommenen Angebots ist streitig" .disputed
  | .proposed => observed
  | .unknown => premise bindingSource "Stadium des Angebots und des Vertragsschlusses ist offen" .unknown
  | .disputed => premise bindingSource "Stadium des Angebots und des Vertragsschlusses ist streitig" .disputed

def OfferReview.lenderBound (r : OfferReview) (f : Facts) : Guard := .all [
  f.reflectionOwed, r.delivery f,
  .check "Die historische Prüfung liegt spätestens im Bewertungszeitpunkt" (r.observationTime.noLaterThan f.loan.context.asOf),
  r.outstanding f.loan.context,
  match r.handed.when?, r.observationTime.tick? with
  | some delivered, some checked =>
    .all [.check "Der geprüfte Zeitpunkt liegt bei oder nach der Aushändigung" (delivered.noLaterThan r.observationTime),
      .any [
        match r.minimumBoundary with
        | some endAt => .check "Der Zeitpunkt liegt innerhalb der berechneten gesetzlichen Mindestfrist" (checked < endAt)
        | none => premise bindingSource "Berechnete Grenze des gesetzlichen Mindestzeitraums ist offen" .unknown,
        match r.affordedThrough.bind Moment.tick? with
        | some through => .all [
            premise bindingSource "Die für dieses Angebot tatsächlich gewährte längere Bedenkzeit besteht rechtlich"
              r.affordedTermLegallySettled,
            .check "Der Zeitpunkt liegt im tatsächlich rechtlich eingeräumten Zeitraum" (checked < through)]
        | none => premise bindingSource "Bezeugte tatsächliche Frist ist offen" .unknown]]
  | _, _ => premise bindingSource "Zeitpunkt der tatsächlichen Aushändigung oder der Bindungsprüfung ist offen" .unknown]

structure DistributionReview where
  loan : LoanRef
  other : ConsumerContractDuties.Facts
  confirmsExactlyThisLoanContract : Evidence := .unknown
  deriving Repr

def DistributionReview.applies (r : DistributionReview) (c : ConsumerLoanScope.Context) : Guard :=
  let related := r.other.scope.contract
  let verifiedClosure := related.concluded == .yes && c.relevantTimeEstablished == .yes &&
    r.confirmsExactlyThisLoanContract == .yes
  let scopeOkay := related.id == c.reference.loan && related.customer == c.reference.borrower &&
    related.business == c.reference.lender
  c.sameLoan r.loan publicRouteSource "Vertriebsfall" (
  if !scopeOkay then premise publicRouteSource "Eine Vertriebsakte für genau diese Beteiligten und dieses Darlehen ist offen" .unknown
  else if c.timeMark != some related.atTime then
    premise publicRouteSource "Für denselben Vertragsabschluss liegen verschiedene Zeitmarken vor"
      (if verifiedClosure then .disputed else .unknown)
  else .all [
    if (c.evaluationMark.map (fun endAt => decide (r.other.scope.asOf ≤ endAt))).getD false then .top
    else premise publicRouteSource "Der Bewertungsstand der passenden Vertriebsakte bleibt offen" .unknown,
    premise publicRouteSource "Der konkret geprüfte Vertragsumfang entspricht genau diesem Darlehensvertrag"
      r.confirmsExactlyThisLoanContract,
    r.other.distribution])

structure SpecialDisclosure where
  loan : LoanRef
  byLender : String
  borrower : String
  delivered : Observation
  verifiedInConcreteDocuments : Evidence := .unknown
  esisCreditCharacteristics : Evidence := .unknown
  esisInterestAndOtherCosts : Evidence := .unknown
  esisNoncomplianceConsequences : Evidence := .unknown
  statutoryWithdrawalInformation : Evidence := .unknown
  deriving Repr

def SpecialDisclosure.applies (i : SpecialDisclosure) (c : ConsumerLoanScope.Context) : Guard :=
  c.sameLoan i.loan specialInfoSource "Informationsakte zum Widerruf" (.all [
    .check "Konkrete Unterrichtung betrifft den Darlehensgeber und seinen Vertragspartner"
      (i.byLender == c.reference.lender && i.borrower == c.reference.borrower),
    i.delivered.seen c.asOf "Rechtlich einschlägige Unterrichtung des konkreten Verbrauchers" [specialInfoSource],
    premise specialInfoSource "Einschlägige Inhalte sind durch die dem Verbraucher konkret übermittelten Unterlagen belegt"
      i.verifiedInConcreteDocuments,
    premise specialInfoSource "ESIS-Merkmale des Kredits nach Abschnitt 3 sind mitgeteilt" i.esisCreditCharacteristics,
    premise specialInfoSource "ESIS-Zinssatz und andere Kosten nach Abschnitt 4 sind mitgeteilt" i.esisInterestAndOtherCosts,
    premise specialInfoSource "ESIS-Konsequenzen einer Nichteinhaltung nach Abschnitt 13 sind mitgeteilt" i.esisNoncomplianceConsequences,
    premise specialInfoSource "Unterrichtung entsprechend Art. 246b § 1 Abs. 1 Nr. 16 EGBGB wurde vollständig erteilt"
      i.statutoryWithdrawalInformation])

structure Preferential where
  loan : ConsumerLoanScope.Facts
  distribution : DistributionReview
  disclosures : Assessment SpecialDisclosure := .unknown
  deriving Repr

def Preferential.referral (f : Preferential) : Guard := .all [
  f.loan.withinScope (.withdrawal .preferential), f.loan.preferentialImmovable, f.loan.context.formed,
  f.distribution.applies f.loan.context]

def Preferential.rightUnder312g (f : Preferential) : Guard := .all [
  f.referral, f.distribution.other.statutoryWithdrawal]

def Preferential.properlyInformed (f : Preferential) : Guard :=
  f.disclosures.guard specialInfoSource "Gesetzlich erforderliche Unterrichtung zu genau diesem Förderdarlehen"
    (fun i => i.applies f.loan.context)

def Preferential.specialBarrierRemains (f : Preferential) : Guard := .all [
  f.referral, f.rightUnder312g, .deny f.properlyInformed]

def Preferential.specialInformationFloor (f : Preferential) : Guard := .all [
  f.referral, f.rightUnder312g, f.properlyInformed]

private def finding (id text : String) (loan : ConsumerLoanScope.Context) (refs : List String) (guard : Guard)
    (time : Option Tick := none) : Branch String :=
  ⟨id, refs, loan.subject, text, guard, if guard.established then time else none⟩

def Facts.rules (f : Facts) (offer : Option OfferReview := none) : List (Branch String) :=
  let c := f.loan.context
  let caseException (id text source : String) (g : Guard) :=
    finding id text c [exclusionSource, source] (.all [f.withinOrdinaryScope, g]) c.timeMark
  let follow (id text source : String) (g : OfferReview → Guard) (t : OfferReview → Option Tick) :=
    match offer with
    | some r => finding id text c [source] (g r) (t r)
    | none => finding id text c [source] (.all [f.reflectionOwed,
        premise source "Aushändigung des konkreten Angebots und Bedenkzeit sind eigens zu belegen" .unknown])
  [finding "statutory-consumer-loan-withdrawal" "Der Darlehensnehmer hat für diesen Verbraucherdarlehensvertrag ein Widerrufsrecht nach § 355."
      c [ordinarySource] f.ordinaryRight c.timeMark,
   finding "consumer-loan-withdrawal-excluded" "Für den geprüften Darlehensvertrag ist ein gesetzlicher Ausschluss dieses Widerrufsrechts belegt."
      c [exclusionSource] f.excludedRight c.timeMark,
   caseException "disposition-on-qualifying-mortgage-repayment-agreement"
      "Die Voraussetzungen des Ausnahmetatbestands für eine Rückzahlungsvereinbarung zum Immobiliar-Verbraucherdarlehen sind belegt."
      hardshipSource f.forRescheduling,
   caseException "disposition-on-qualifying-notarial-contract"
      "Das gesetzlich beurkundungspflichtige Darlehen besitzt die erforderliche Bestätigung über alle bezeichneten Darlehensnehmerrechte."
      notarySource f.forNotarisation,
   caseException "disposition-on-qualifying-overdraft"
      "Die Prüfung des konkreten Darlehens weist den Ausschluss aufgrund von § 505 aus."
      overdraftSource f.forOverdraft,
   finding "earlier-overdraft-fee-agreement-needs-prior-regime"
      "Die maßgebliche frühere Entgeltvereinbarung führt zu einer Prüfung nach dem für diesen Altfalldarlehensvertrag einschlägigen Rechtsstand."
      c [overdraftSource] f.earlierFeePact,
   finding "at-least-seven-days-reflection-owed" "Bei diesem Immobiliar-Verbraucherdarlehen ist im Ausnahmefall vor Vertragsschluss eine Bedenkzeit von wenigstens sieben Tagen einzuräumen."
      c [reflectionSource] f.reflectionOwed,
   follow "offer-delivered-start-of-reflection-period" "Die Bedenkzeit des Darlehensnehmers beginnt mit tatsächlicher Aushändigung des bezeichneten Vertragsangebots."
      handingSource (fun r => .all [f.reflectionOwed, r.delivery f]) (fun r => r.handed.when?.bind Moment.tick?),
   follow "at-least-seven-days-reflection-granted" "Der rechtlich gewährte konkrete Zeitraum erreicht die gesetzliche Mindestbedenkzeit."
      reflectionSource (·.minimumOffered f) (·.minimumBoundary),
   follow "lender-bound-during-reflection" "Der Darlehensgeber ist zum konkret geprüften Zeitpunkt in der laufenden Bedenkzeit an sein Angebot gebunden."
      bindingSource (·.lenderBound f) (·.observationTime.tick?)]

def Preferential.rules (f : Preferential) : List (Branch String) :=
  let c := f.loan.context
  let reached := match f.disclosures with | .recorded i => i.delivered.when?.bind Moment.tick? | _ => none
  [finding "public-mortgage-withdrawal-reviewed-through-312g" "Für das bezeichnete öffentliche Förderdarlehen im Fernabsatz oder außerhalb von Geschäftsräumen richtet sich das Widerrufsrecht nach § 312g."
      c [publicRouteSource] f.referral c.timeMark,
   finding "public-mortgage-312g-withdrawal-confirmed" "Für das konkret gebundene Förderdarlehen ist das eigenständig geprüfte Widerrufsrecht nach § 312g belegt."
      c [publicRouteSource] f.rightUnder312g c.timeMark,
   finding "public-mortgage-withdrawal-not-yet-running-before-information" "Vor dem nachweislich noch ausstehenden vollständigen Hinweis kann die Widerrufsfrist dieses Förderdarlehens nicht beginnen."
      c [specialInfoSource] f.specialBarrierRemains c.evaluationMark,
   finding "public-mortgage-special-information-floor-satisfied" "Die besondere Informationsvoraussetzung ist zum beurteilten Empfangszeitpunkt erfüllt. Weitere zeitliche Voraussetzungen des Widerrufsrechts werden getrennt geprüft."
      c [specialInfoSource] f.specialInformationFloor reached]

namespace Examples

private def dated (y : Std.Time.Year.Offset) (m : Std.Time.Month.Ordinal) (d : Std.Time.Day.Ordinal) : Moment :=
  ⟨Std.Time.PlainDate.ofYearMonthDayClip y m d, 0⟩
private def day := dated 2026 12 3
private def evaluation := dated 2026 12 9
private def beforeDay := dated 2026 11 22
private def tick (t : Moment) : Tick := t.tick?.getD 0
private def unresolved (g : Guard) : Bool := !g.established && !(g.established false)

private def ref : LoanRef := ⟨"Darlehen K", "Lender N", "Birgit"⟩
private def ctx : ConsumerLoanScope.Context := ⟨ref, day, evaluation, .concluded, .given .yes, .given .yes, .yes, .yes, .yes⟩
private def plain : ConsumerLoanScope.Facts := ⟨ctx, .yes, .absent .yes, .absent .yes, .absent .yes, .absent .yes,
  .absent .yes, .absent .yes, ⟨none, .yes⟩, .absent .yes⟩

private def interestPublic : ConsumerLoanScope.RateComparison :=
  ⟨ref, day, .nominal, 1250000, 2500000, .yes, .yes⟩
private def aidLoan : ConsumerLoanScope.PublicLoan :=
  ⟨ref, "Bezeichnetes Förderprogramm", "Begrenzte geförderte Gruppe", .yes, .yes, .yes, .yes, some interestPublic⟩
private def landLoan : ConsumerLoanScope.Facts :=
  { plain with security := .recorded ⟨ref, "Konkrete Grundschuld", .groundLien, .yes⟩ }

private def standard : Facts := ⟨plain, .absent .yes, .absent .yes, .absent .yes⟩
private def refinancing : MortgageRescheduling :=
  ⟨ref, { ref with loan := "Vorheriges Immobiliar-Verbraucherdarlehen" }, day, .yes, .yes, .yes, .yes, some 9000000, some 8500000, .yes, .yes⟩
private def notarial : NotaryCertificate :=
  ⟨ref, "Bestätigung N", .occurred day, .yes, .yes, .yes, .yes, .yes⟩
private def tolerated : OverdraftReview := ⟨ref, "Laufendes Konto K", day, .yes, .occurred day, .yes⟩
private def landRefinanced : Facts := { standard with loan := landLoan, restructuring := .recorded refinancing }
private def landNotarial : Facts := { standard with loan := landLoan, notarised := .recorded notarial }

private def offer : OfferReview :=
  ⟨ref, "Angebot O", "Birgit", .occurred beforeDay, .yes, some (dated 2026 11 30), .yes, .unknown,
    .other, [], dated 2026 11 25, .yes, .yes, .unknown⟩

private def sale : ConsumerContractScope.Facts :=
  let f := ConsumerContractScope.Examples.base
  let closing := tick day
  let street : ConsumerContractScope.Venue := ⟨"Öffentlicher Gehweg", .neither, .other, .no, .no⟩
  let meeting : ConsumerContractScope.Contact := ⟨⟨"Begegnung beim Abschluss", closing, .yes⟩, .business, street, .yes⟩
  { f with
    asOf := tick evaluation
    contract := ⟨ref.loan, ref.borrower, ref.lender, closing, .yes, .yes, .given .yes, .given .yes, .yes⟩
    sales := { f.sales with faceAtConclusion := ⟨some meeting, .yes⟩ }
    financeKind := .credit }

private def alternateBranch : ConsumerContractDuties.Facts :=
  { ConsumerContractDuties.Examples.base with scope := sale }

private def aid : Preferential :=
  ⟨{ landLoan with publicInterest := .recorded aidLoan }, ⟨ref, alternateBranch, .yes⟩, .absent .yes⟩

private def esis : SpecialDisclosure :=
  ⟨ref, ref.lender, ref.borrower, .occurred (dated 2026 12 5), .yes, .yes, .yes, .yes, .yes⟩

private def differentClosingDate : Preferential :=
  { aid with distribution := { aid.distribution with other := { alternateBranch with
    scope := { sale with contract := { sale.contract with atTime := tick (dated 2026 12 4) } } } } }

private def alreadyAccepted : OfferReview := { offer with
  observationTime := dated 2026 12 5
  affordedThrough := some (dated 2026 12 10) }

set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

theorem generalRightRemainsDistinctFromEachDocumentedException :
  standard.ordinaryRight.established ∧ standard.excludedRight.established false ∧
  landRefinanced.forRescheduling.established ∧ landRefinanced.ordinaryRight.established false ∧
  ({ landRefinanced with restructuring := .recorded { refinancing with
    newTotalWithinArticle247Section3Cent := refinancing.remainingOldDebtCent }
  }).ordinaryRight.established ∧
  unresolved ({ landRefinanced with restructuring := .recorded { refinancing with
    newTotalWithinArticle247Section3Cent := none }
  }).ordinaryRight ∧
  landNotarial.forNotarisation.established ∧
  ({ landNotarial with notarised := .recorded { notarial with legallyRequiresNotarialRecording := .no } }).ordinaryRight.established ∧
  ({ standard with overdraft := .recorded tolerated }).excludedRight.established := by decide

theorem reflectionUsesDeliveryAndSevenCalendarDaysForQualifyingMortgages :
  landRefinanced.reflectionOwed.established ∧ (offer.delivery landRefinanced).established ∧
  (offer.minimumOffered landRefinanced).established ∧ offer.minimumBoundary = some (tick (dated 2026 11 30)) ∧
  (offer.lenderBound landRefinanced).established ∧
  (({ offer with observationTime := dated 2026 11 30 }).lenderBound landRefinanced).established false ∧
  (({ offer with affordedThrough := some (dated 2026 11 29) }).minimumOffered landRefinanced).established false ∧
  (({ offer with handed := .absent }).minimumOffered landRefinanced).established false ∧
  ({ standard with notarised := .recorded notarial }).reflectionOwed.established false := by decide

theorem preferentialReferralAndFourPartInformationAreSeparateFromOrdinaryLoanWithdrawal :
  aid.referral.established ∧ aid.rightUnder312g.established ∧ aid.specialBarrierRemains.established ∧
  ({ standard with loan := aid.loan }).ordinaryRight.established false ∧
  ({ aid with disclosures := .recorded esis }).specialInformationFloor.established ∧
  ({ aid with disclosures := .recorded { esis with esisNoncomplianceConsequences := .no } }).specialBarrierRemains.established ∧
  unresolved ({ aid with disclosures := .recorded { esis with statutoryWithdrawalInformation := .unknown } }).specialBarrierRemains ∧
  ({ aid with distribution := { aid.distribution with loan := { ref with loan := "Anderer Vertrag" } } }).referral.established = false := by decide

theorem inconsistentOrOutOfDateFindingsAndTheOverdraftTransitionStayDistinct :
  unresolved differentClosingDate.referral ∧ differentClosingDate.referral.gaps.any (·.evidence == .disputed) ∧
  unresolved ({ standard with overdraft := .recorded { tolerated with assessedAt := dated 2026 11 19 } }).ordinaryRight ∧
  ({ standard with overdraft := .recorded { tolerated with feeAgreement := .occurred (dated 2026 11 19) } }).earlierFeePact.established ∧
  ({ standard with overdraft := .recorded { tolerated with feeAgreement := .occurred (dated 2026 11 19) } }).withinOrdinaryScope.established false ∧
  unresolved ({ standard with overdraft := .recorded { tolerated with feeAgreement := .unknown } }).withinOrdinaryScope ∧
  unresolved (alreadyAccepted.lenderBound landNotarial) ∧
  (alreadyAccepted.lenderBound landNotarial).gaps.any (·.evidence == .disputed) ∧
  (({ alreadyAccepted with offerRemainsUnacceptedAndOutstandingHere := .no }).lenderBound landNotarial).established false ∧
  (({ alreadyAccepted with observationTime := day, observationPrecedesAcceptanceAtSharedTick := .yes }).lenderBound landNotarial).established := by decide

private def demo (id description : String) (ctx : ConsumerLoanScope.Context) (rules : List (Branch String)) : PackageCase :=
  ⟨"clw-" ++ id, description, rules, ctx.evaluationMark, [], []⟩

private def ordinaryDemo (id description : String) (f : Facts) (o : Option OfferReview := none) : PackageCase :=
  demo id description f.loan.context (f.rules o)

private def publicDemo (id description : String) (f : Preferential) : PackageCase :=
  demo id description f.loan.context f.rules

def cases : List PackageCase := [
  ordinaryDemo "special-exception-missing" "Verbraucherdarlehen nach dem am 20. November 2026 in Kraft getretenen Stand. Ausnahmetatbestände sind in der vollständigen Fallakte verneint." standard,
  ordinaryDemo "rescheduling-smaller" "Eine Rückzahlungsvereinbarung für ein wegen Verzugs kündbares Immobiliar-Verbraucherdarlehen vermeidet ein gerichtliches Verfahren. Der gesetzlich ermittelte Gesamtbetrag ist geringer als die Restschuld."
    landRefinanced,
  ordinaryDemo "rescheduling-equal" "Der neue Gesamtbetrag ist gleich der bisherigen Restschuld. Die beurteilte Rückzahlungsvereinbarung erfüllt die Ausnahme nicht."
    { landRefinanced with restructuring := .recorded { refinancing with newTotalWithinArticle247Section3Cent := refinancing.remainingOldDebtCent } },
  ordinaryDemo "rescheduling-termination-open" "Die übrigen Voraussetzungen der Rückzahlungsvereinbarung sind belegt. Ob wegen Zahlungsverzugs bereits gekündigt werden darf, bleibt offen."
    { landRefinanced with restructuring := .recorded { refinancing with entitledToTerminateItForPaymentDefault := .unknown } },
  ordinaryDemo "required-notarial-and-confirmed" "Die notarielle Beurkundung ist gesetzlich erforderlich. Der zuständige Notar bestätigt zeitlich zugeordnet die bezeichneten Rechte aus §§ 491a und 492."
    landNotarial,
  ordinaryDemo "voluntary-notarisation" "Die Beurkundung des konkret beurteilten Darlehens ist gesetzlich nicht erforderlich. Eine freiwillige notarielle Bestätigung genügt für diese Ausnahme nicht."
    { landNotarial with notarised := .recorded { notarial with legallyRequiresNotarialRecording := .no } },
  ordinaryDemo "notary-rights-incomplete" "Die notarielle Bestätigung deckt nur die Rechte aus § 491a. Die erforderliche Reichweite zu § 492 fehlt."
    { landNotarial with notarised := .recorded { notarial with confirmsContractRights492OneTwoThree := .no } },
  ordinaryDemo "tolerated-overdraft" "Der rechtlich geprüfte Vertrag bezieht sich auf eine unter § 505 fallende geduldete Überziehung des bezeichneten Kontos."
    { standard with overdraft := .recorded tolerated },
  ordinaryDemo "stale-overdraft-finding" "Der positive Befund nach § 505 betrifft einen anderen Tag. Die Einordnung zum maßgeblichen Zeitpunkt bleibt offen."
    { standard with overdraft := .recorded { tolerated with assessedAt := dated 2026 11 19 } },
  ordinaryDemo "older-overdraft-fee-agreement" "Die zugeordnete Entgeltvereinbarung zur Duldung der Überziehung wurde am 19. November geschlossen. Die frühere Fassung ist für dieses Darlehen gesondert zu prüfen."
    { standard with overdraft := .recorded { tolerated with feeAgreement := .occurred (dated 2026 11 19) } },
  ordinaryDemo "reflection-from-actual-delivery" "Bei einem Ausnahmefall ist das Vertragsangebot am 22. November tatsächlich ausgehändigt. Die gesetzliche Mindestbedenkzeit läuft bis Ende des 29. November. Am 25. November ist der Darlehensgeber gebunden."
    landRefinanced (some offer),
  ordinaryDemo "reflection-offered-too-short" "Die tatsächlich eingeräumte Bedenkzeit läuft nach der rechtlichen Fallakte einen vollen Tag vor der gesetzlichen Mindestgrenze ab."
    landNotarial (some { offer with affordedThrough := some (dated 2026 11 29) }),
  ordinaryDemo "reflection-no-delivery" "Das Angebot ist nicht ausgehändigt. Die rechtlich geschuldete Bedenkzeit hat dadurch noch nicht begonnen."
    landRefinanced (some { offer with handed := .absent }),
  ordinaryDemo "already-accepted-offer-status-disputed" "Eine Akte bestätigt die Annahme des konkreten Angebots am 3. Dezember. Ein anderer Beleg bezeichnet dasselbe Angebot am 5. Dezember als noch offen."
    landNotarial (some alreadyAccepted),
  ordinaryDemo "reflection-ordinary-loan-not-mortgage" "Die notarielle Ausnahme gilt bei diesem Allgemein-Verbraucherdarlehen. Die besondere Bedenkzeit für das Immobiliar-Verbraucherdarlehen ist hier nicht einschlägig."
    { standard with notarised := .recorded notarial },
  publicDemo "subsidy-outside-business-without-information" "Das geförderte Immobiliar-Verbraucherdarlehen wurde außerhalb von Geschäftsräumen abgeschlossen. Der §-312g-Anspruch ist belegt, die erforderlichen Informationen fehlen nach vollständiger Akte."
    aid,
  publicDemo "subsidy-esis-plus-revocation-information" "Der Darlehensnehmer erhielt zum identischen Förderdarlehen die drei bezeichneten ESIS-Abschnitte und die Information entsprechend Art. 246b § 1 Abs. 1 Nr. 16 EGBGB."
    { aid with disclosures := .recorded esis },
  publicDemo "subsidy-esis-13-missing" "Der ESIS-Hinweis auf Folgen der Nichteinhaltung fehlt. Eine Mitteilung der übrigen Inhalte beginnt die Frist nach dieser Vorschrift nicht."
    { aid with disclosures := .recorded { esis with esisNoncomplianceConsequences := .no } },
  publicDemo "subsidy-notice-of-withdrawal-open" "Die drei genannten Abschnitte des ESIS-Merkblatts sind zugegangen. Ob die entsprechend geforderte Widerrufsinformation erteilt wurde, ist unbekannt."
    { aid with disclosures := .recorded { esis with statutoryWithdrawalInformation := .unknown } },
  publicDemo "subsidy-foreign-distribution-file" "Die Vertriebsakte gehört nicht zum konkret geprüften Förderdarlehen. Der dafür maßgebliche Abschlussweg bleibt offen."
    { aid with distribution := { aid.distribution with loan := { ref with loan := "Anderes Darlehen" } } },
  publicDemo "subsidy-conflicting-conclusion-dates" "Die Akten bestätigen für denselben Förderdarlehensvertrag jeweils ein anderes rechtlich maßgebliches Abschlussdatum."
    differentClosingDate]

end Examples

def package : Package := ⟨"consumer-loan-withdrawal", "Widerruf und Bedenkzeit bei Verbraucherdarlehen (§ 495 BGB)", Examples.cases⟩

end GermanLegalLean.BGB.ConsumerLoanWithdrawal
