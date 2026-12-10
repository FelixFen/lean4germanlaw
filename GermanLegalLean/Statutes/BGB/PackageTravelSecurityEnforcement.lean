import GermanLegalLean.Statutes.BGB.PackageTravelInsolvency
import Std.Internal.Rat

namespace GermanLegalLean.BGB.PackageTravelSecurityEnforcement

open Std.Internal (Rat mkRat)
open PackageTravelContracts (fact gap)
open PackageTravelChangeEvidence (orderedAfter)
open PackageTravelInsolvency
open Obligations (Datum)
open PerformanceBreach (Occurrence)

abbrev continuationSource := "bgb.651r.3.1.underwriter-may-offer-continuation"
abbrev promptRefundSource := "bgb.651r.3.2.underwriter-refunds-promptly-on-demand"
abbrev limitSource := "bgb.651r.3.3.private-cover-cap-per-insolvency-under-three-million-turnover"
abbrev proportionalSource := "bgb.651r.3.4.proportional-reduction-if-agreed-cap-exceeded"
abbrev directSource := "bgb.651r.4.1.organiser-provides-direct-claim-against-underwriter"
abbrev certificateSource := "bgb.651r.4.1.evidence-by-underwriter-certificate-under-article-252"
abbrev objectionsSource := "bgb.651r.4.2.contractual-objections-unavailable-against-traveller"
abbrev endingSource := "bgb.651r.4.2.no-reliance-on-ending-after-travel-contract-conclusion"
abbrev subrogationSource := "bgb.651r.4.3.assignment-to-underwriter-to-extent-of-satisfaction"

structure RiskResponsibility where
  contract : String
  underwriter : String
  protection : String
  insolvencyId : String
  legallyResponsibleForThisInsolvencyAndTraveller : Evidence := .unknown
  deriving Repr

def RiskResponsibility.bound (r : RiskResponsibility) (p : ProtectionAgreement) (i : Insolvency)
    (c : PackageTravelInsolvency.Context) (source : String) : Guard := .all [
  i.recognised c,p.bound c source,
  .check "Einstandspflicht ist genau dem Absicherer, seiner konkreten Absicherung und dem Insolvenzfall zugeordnet"
    (r.contract == c.booking.contractId && r.underwriter == p.provider && r.protection == p.id && r.insolvencyId == i.event.name),
  p.operativeFrom.observed c.trip.asOf "Deckung für diesen Insolvenzfall wurde bis zum jeweiligen Prüfzeitpunkt wirksam" [source],
  fact source "Dieser Absicherer ist für den Reisenden in diesem konkreten Insolvenzfall rechtlich einstandspflichtig"
    r.legallyResponsibleForThisInsolvencyAndTraveller]

def RiskResponsibility.canOfferContinuation (r : RiskResponsibility) (p : ProtectionAgreement) (i : Insolvency) (c : PackageTravelInsolvency.Context) : Guard :=
  r.bound p i c continuationSource

structure RefundDemand where
  contract : String
  refund : String
  traveller : String
  recipient : String
  reached : Occurrence
  actuallyAssertsThisRefundAgainstThisRecipient : Evidence := .unknown
  effectiveReceiptForThisUnderwriter : Evidence := .unknown
  receivedAfterInsolvencyAtSameTime : Evidence := .unknown
  protectionAndRefundAlreadyEstablishedAtSameTime : Evidence := .unknown
  deriving Repr

def RefundDemand.promptlyOwed (d : RefundDemand) (f : Refund) (r : RiskResponsibility) (p : ProtectionAgreement)
    (i : Insolvency) (c : PackageTravelInsolvency.Context) : Guard :=
  let demandedAt := {c with trip.asOf := d.reached.atTime}
  let triggeringService := match f.basis with
    | .failedService loss => loss.failure
    | .compliedWithProvider paid => paid.payment
  let relevant := [p.operativeFrom,f.price.payment,triggeringService]
  .all [r.bound p i demandedAt promptRefundSource,f.due i demandedAt,
  .check "Die Geltendmachung betrifft diesen Reisenden, Erstattungsanspruch und rechtlich richtigen Absicherer"
    (d.contract == c.booking.contractId && d.refund == f.id && d.traveller == c.trip.traveller &&
      d.recipient == p.provider && !d.reached.name.isEmpty),
  d.reached.observed c.trip.asOf "Geltendmachung der Erstattung ist bei dem Absicherer eingegangen" [promptRefundSource],
  LinkedOnlineTravel.evidenceTimeline (d.reached :: i.event :: relevant) promptRefundSource,
  if relevant.any (fun moment => moment.atTime == d.reached.atTime) then
    fact promptRefundSource "Bei gleicher Zeitmarke waren der Schutz und die Voraussetzungen der Erstattung beim Zugang bereits begründet"
      d.protectionAndRefundAlreadyEstablishedAtSameTime
  else .top,
  orderedAfter promptRefundSource "Geltendmachung folgt dem konkreten Insolvenzereignis"
    i.event d.reached d.receivedAfterInsolvencyAtSameTime,
  fact promptRefundSource "Der Reisende hat gerade diesen Anspruch tatsächlich geltend gemacht" d.actuallyAssertsThisRefundAgainstThisRecipient,
  fact promptRefundSource "Geltendmachung ist bei diesem Absicherer rechtlich wirksam erfolgt" d.effectiveReceiptForThisUnderwriter]

structure PrivateCap where
  contract : String
  protection : String
  underwriter : String
  insolvency : String
  term : String
  cappedAtExactlyOneMillionForThisInsolvency : Evidence := .unknown
  qualifyingWhenPrivateSecurityCommitted : Turnover
  comparisonUsesLegallyRelevantLastFinancialYearAtThisReference : Evidence := .unknown
  turnoverReference : Datum Tick
  qualifyingForSpecificInsolvencyCap : Turnover
  deriving Repr

def PrivateCap.available (a : PrivateCap) (r : RiskResponsibility) (p : ProtectionAgreement)
    (i : Insolvency) (c : PackageTravelInsolvency.Context) : Guard := .all [
  r.bound p i c limitSource,
  .check "Betroffen ist genau diese Absicherung durch Versicherer oder Kreditinstitut und diese Insolvenz"
    (a.contract == c.booking.contractId && a.protection == p.id && a.underwriter == p.provider &&
      a.insolvency == i.event.name && p.providerKind.privateInstitution && !a.term.isEmpty),
  c.booking.withConclusion c.trip limitSource (fun concluded =>
    p.satisfiesDomesticAt c concluded.atTime a.qualifyingWhenPrivateSecurityCommitted),
  fact limitSource "Für diese einzelne Insolvenz ist die Einstandspflicht vertraglich wirksam auf genau eine Million Euro beschränkt"
    a.cappedAtExactlyOneMillionForThisInsolvency,
  fact limitSource "Das verwendete letzte abgeschlossene Geschäftsjahr ist für diese Höchstgrenze und Insolvenz rechtlich der maßgebliche Zeitraum"
    a.comparisonUsesLegallyRelevantLastFinancialYearAtThisReference,
  a.turnoverReference.checked "Für die Einstandsbeschränkung rechtlich maßgeblicher Prüfungszeitpunkt" [limitSource] fun reference =>
    a.qualifyingForSpecificInsolvencyCap.below p.organiser reference c.trip.asOf threeMillionEuroCents limitSource]

structure Distribution where
  contract : String
  insolvency : String
  protection : String
  refund : String
  sumOverAllCoveredClaimsCents : Datum Nat
  claimTotalCompleteForSameInsolvencyAndAgreedLimit : Evidence := .unknown
  deriving Repr

def Distribution.mustReduce (s : Distribution) (f : Refund) (a : PrivateCap) (r : RiskResponsibility)
    (p : ProtectionAgreement) (i : Insolvency) (c : PackageTravelInsolvency.Context) : Guard := .all [
  a.available r p i c,f.due i c,
  .check "Summenakte betrifft den erhobenen Anspruch und alle Leistungen ebendieser Insolvenz und Absicherung"
    (s.contract == c.booking.contractId && s.insolvency == i.event.name && s.protection == p.id && s.refund == f.id),
  fact proportionalSource "Gesamtbetrag aller zu erbringenden Leistungen aus exakt dieser begrenzten Insolvenz ist bestätigt"
    s.claimTotalCompleteForSameInsolvencyAndAgreedLimit,
  s.sumOverAllCoveredClaimsCents.checked "Vollständiger Gesamtbetrag des einschlägigen Insolvenzbestands" [proportionalSource] fun total =>
    f.legallyCoveredShareCents.checked "Ungekürzter Umfang des konkret geprüften Einzelanspruchs" [proportionalSource] fun individual =>
      if total < individual then fact proportionalSource "Der geprüfte Anspruch ist höher als seine ausgewiesene Gesamtsumme" .disputed
      else .check "Die Summe der erfassten Ansprüche übersteigt die vereinbarte Million" (oneMillionEuroCents < total)]

def Distribution.reducedClaim (s : Distribution) (f : Refund) (a : PrivateCap) (r : RiskResponsibility)
    (p : ProtectionAgreement) (i : Insolvency) (c : PackageTravelInsolvency.Context) : Option Rat := do
  if !(s.mustReduce f a r p i c).established then none else
    let individual ← f.amount i c
    let total ← s.sumOverAllCoveredClaimsCents.value?
    return mkRat (Int.ofNat (individual * oneMillionEuroCents)) total

inductive ProtectionNeed where
  | paidPrice (risk : Exposure)
  | transport (risk : ReturnProtection)
  deriving Repr

def ProtectionNeed.necessitatesDirectClaim (n : ProtectionNeed) (c : PackageTravelInsolvency.Context) : Guard :=
  match n with
  | .paidPrice e => e.mustProtect c
  | .transport r => r.mustSecure c

structure DirectClaim where
  contract : String
  protection : String
  underwriter : String
  traveller : String
  id : String
  legallyEffectiveDirectClaimWasEstablished : Evidence := .unknown
  legalScopeMatchesProtectedRisk : Evidence := .unknown
  deriving Repr

def DirectClaim.established (d : DirectClaim) (n : ProtectionNeed) (p : ProtectionAgreement) (c : PackageTravelInsolvency.Context) : Guard := .all [
  n.necessitatesDirectClaim c,
  c.booking.withConclusion c.trip directSource (fun concluded => p.inForceAt c concluded.atTime directSource),
  .check "Der unmittelbare Anspruch richtet sich gegen genau diesen Absicherer zugunsten des Reisenden"
    (d.contract == c.booking.contractId && d.underwriter == p.provider && d.protection == p.id &&
      d.traveller == c.trip.traveller && !d.id.isEmpty),
  fact directSource "Dem Reisenden wurde ein rechtlich unmittelbarer Anspruch gegen den konkret bezeichneten Absicherer verschafft"
    d.legallyEffectiveDirectClaimWasEstablished,
  fact directSource "Der unmittelbare Anspruch deckt gerade die einschlägige gesetzliche Verpflichtung"
    d.legalScopeMatchesProtectedRisk]

inductive CertificateTerm where
  | noLimit (exclusivelyIncludesThisContractAndTravellers : Evidence)
  | fixed (first last : Tick) (tripEnd : Datum Tick) (theseDatesLegallyCoverThisContract : Evidence)
  | unknown | disputed
  deriving Repr

def CertificateTerm.covers (s : CertificateTerm) (c : PackageTravelInsolvency.Context) : Guard :=
  match s with
  | .noLimit confirmed => fact certificateSource "Die Bestätigung gilt ohne einschlägige Zeitbegrenzung für genau die Buchung und ihre Reisenden" confirmed
  | .fixed first through journeyEnd legal => .all [
    fact certificateSource "Geltungszeitraum ist dem Vertrag und der Reise rechtlich zugeordnet" legal,
    c.booking.withConclusion c.trip certificateSource fun concluded =>
      journeyEnd.checked "Maßgebliches Ende der Pauschalreise" [certificateSource] fun last =>
        if last < concluded.atTime || through < first then
          fact certificateSource "Bezeichnete Vertrags-, Reise- oder Zertifikatsdaten widersprechen ihrer zeitlichen Reihenfolge" .disputed
        else .check "Befristeter Schein umfasst die gesamte Zeit vom Vertragsschluss bis zum Reiseende"
          (first ≤ concluded.atTime && last ≤ through)]
  | .unknown => gap certificateSource "Zeitlicher Geltungsbereich der Bestätigung"
  | .disputed => fact certificateSource "Zeitlicher Geltungsbereich der Bestätigung ist streitig" .disputed

inductive CertificateAttachment where
  | attached (copyForThisContract : String)
  | onReverse (copyForThisContract : String)
  | electronicallyLinked (copyForThisContract : String)
  | unattached | unknown | disputed
  deriving Repr

def CertificateAttachment.allowed : CertificateAttachment → Guard
  | .attached copy | .onReverse copy | .electronicallyLinked copy =>
    .check "Die konkrete richtige Vertragsbestätigung oder Abschrift ist bezeichnet" !copy.isEmpty
  | .unattached => fact certificateSource "Sicherungsschein ist der Vertragsabschrift zugeordnet, angeheftet, aufgedruckt oder elektronisch verbunden" .no
  | .unknown => gap certificateSource "Verbindung mit der konkreten Bestätigung oder Abschrift des Vertrags"
  | .disputed => fact certificateSource "Verbindung des Sicherungsscheins mit dem Vertragsdokument ist streitig" .disputed

inductive DeliveryRole where
  | organiserOrUnderwriter (authorisedDeliveryRole : Evidence)
  | broker (id : String) (validityCheckedBeforeForwarding : Evidence)
  | unknown | disputed
  deriving Repr

def DeliveryRole.permitted : DeliveryRole → Guard
  | .organiserOrUnderwriter accepted => fact certificateSource "Die bezeichnete Personenrolle übermittelt den Sicherungsschein befugt" accepted
  | .broker id checked => .all [
    .check "Übermittelnder Reisevermittler ist bezeichnet" !id.isEmpty,
    fact certificateSource "Übermittelnder Reisevermittler hat die Gültigkeit dieses Scheins geprüft" checked]
  | .unknown => gap certificateSource "Übermittelnde Rolle einschließlich möglicher Gültigkeitsprüfung durch Reisevermittler"
  | .disputed => fact certificateSource "Befugte übermittelnde Rolle ist streitig" .disputed

structure Certificate where
  contract : String
  right : String
  protection : String
  underwriter : String
  issuer : String
  issued : Occurrence
  onInstructionOfUnderwriter : Evidence := .unknown
  sent : Occurrence
  sentAfterIssueAtSameTime : Evidence := .unknown
  recipient : String
  transmitsThisCertificateInTextForm : Evidence := .unknown
  correctlyCompletedInComplianceWithAnnex18 : Evidence := .unknown
  canBeDistinguishedFromOtherText : Evidence := .unknown
  attachment : CertificateAttachment
  attachesToTheCorrectContractCopy : Evidence := .unknown
  term : CertificateTerm
  deliveryRole : DeliveryRole
  linkedBookingReport : Datum Occurrence := .unknown
  isReportUnderArticle2508ForThisLinkedBooking : Evidence := .unknown
  sentAsSoonAsLinkedContractReported : Evidence := .unknown
  sentAfterReportAtSameTime : Evidence := .unknown
  deriving Repr

def Certificate.linkedSending (s : Certificate) (c : PackageTravelInsolvency.Context) : Guard :=
  match c.booking.basis with
  | .ordinary .. => .top
  | .linked .. => .all [
    fact certificateSource "Bericht betrifft den tatsächlichen weiteren Vertragsschluss nach Art. 250 § 8 Abs. 1 EGBGB zu dieser Buchung"
      s.isReportUnderArticle2508ForThisLinkedBooking,
    s.linkedBookingReport.checked "Unterrichtung des Veranstalters über die weitere Buchung" [certificateSource] fun report => .all [
      .check "Berichtsereignis ist bezeichnet" !report.name.isEmpty,
      report.observed c.trip.asOf "Veranstalter wurde über den weiteren Vertragsschluss unterrichtet" [certificateSource],
      c.booking.withConclusion c.trip certificateSource fun concluded =>
        .check "Unterrichtung betrifft eine bereits abgeschlossene verbundene Buchung" (concluded.atTime ≤ report.atTime),
      orderedAfter certificateSource "Übermittlung des Sicherungsscheins erfolgt auf diese Unterrichtung" report s.sent s.sentAfterReportAtSameTime,
      fact certificateSource "Der Sicherungsschein wurde in dieser Buchungsform übermittelt, sobald die Unterrichtung vorlag"
        s.sentAsSoonAsLinkedContractReported]]

def Certificate.provesDirectClaim (s : Certificate) (d : DirectClaim) (n : ProtectionNeed) (p : ProtectionAgreement)
    (c : PackageTravelInsolvency.Context) : Guard := .all [
  d.established n p c,
  .check "Schein beschreibt den konkreten unmittelbaren Anspruch gegen diesen Absicherer für diesen Reisenden"
    (s.contract == c.booking.contractId && s.right == d.id && s.protection == p.id &&
      s.underwriter == p.provider && s.recipient == c.trip.traveller && !s.issuer.isEmpty),
  .any [.check "Schein ist vom bezeichneten Absicherer ausgestellt" (s.issuer == p.provider),
    fact certificateSource "Der Schein wurde auf Veranlassung des bezeichneten Absicherers ausgestellt" s.onInstructionOfUnderwriter],
  .check "Ausstellung und Übermittlung sind bezeichnet" (!s.issued.name.isEmpty && !s.sent.name.isEmpty),
  s.issued.observed c.trip.asOf "Erstellung der konkreten Bestätigung" [certificateSource],
  s.sent.observed c.trip.asOf "Übermittlung dieser ausgefüllten Bestätigung an den Reisenden" [certificateSource],
  c.booking.withConclusion c.trip certificateSource fun concluded => .all [
    LinkedOnlineTravel.evidenceTimeline [concluded,s.issued,s.sent] certificateSource,
    .check "Übermittlung mit Bezug auf die Vertragsbestätigung erfolgt frühestens beim Vertragsschluss"
      (concluded.atTime ≤ s.sent.atTime)],
  orderedAfter certificateSource "Genau der bereits ausgestellte Sicherungsschein wurde übermittelt"
    s.issued s.sent s.sentAfterIssueAtSameTime,
  fact certificateSource "Richtig ausgefüllte Bestätigung wurde an den richtigen Reisenden in Textform übermittelt"
    s.transmitsThisCertificateInTextForm,
  fact certificateSource "Sicherungsschein entspricht Anlage 18 einschließlich der anwendbaren Inhalte"
    s.correctlyCompletedInComplianceWithAnnex18,
  fact certificateSource "Sicherungsschein hebt sich von anderen Texten in derselben Urkunde deutlich ab"
    s.canBeDistinguishedFromOtherText,
  s.attachment.allowed,s.term.covers c,s.deliveryRole.permitted,s.linkedSending c,
  fact certificateSource "Die zugeordnete Abschrift oder Vertragsbestätigung betrifft genau diesen Reisevertrag"
    s.attachesToTheCorrectContractCopy]

structure NamedUnderwriter where
  contract : String
  underwriter : String
  protection : String
  designatedAtConclusion : String
  namedInThisContractUnderArticle2506 : Evidence := .unknown
  deriving Repr

def NamedUnderwriter.identified (n : NamedUnderwriter) (p : ProtectionAgreement) (c : PackageTravelInsolvency.Context) (source : String) : Guard := .all [
  p.bound c source,
  .check "Benennung ist genau dem Absicherer und dem Reisevertrag zugeordnet"
    (n.contract == c.booking.contractId && n.underwriter == p.provider && n.protection == p.id && !n.designatedAtConclusion.isEmpty),
  c.booking.withConclusion c.trip source (fun close => .check "Benennung gehört zum tatsächlichen Abschluss"
    (close.name == n.designatedAtConclusion)),
  fact source "Der in Anspruch genommene Absicherer ist für diesen Vertrag nach Art. 250 § 6 Abs. 2 Nr. 3 EGBGB benannt"
    n.namedInThisContractUnderArticle2506]

inductive CapAssessment where
  | outsideStatutoryCap (examinedAndExcluded : Evidence)
  | invokesSpecificLimit (cap : PrivateCap) (responsibility : RiskResponsibility) (insolvency : Insolvency)
  | unknown | disputed
  deriving Repr

def CapAssessment.coversObjection (a : CapAssessment) (term : String) (p : ProtectionAgreement)
    (c : PackageTravelInsolvency.Context) : Guard :=
  match a with
  | .outsideStatutoryCap examined => fact limitSource "Die konkrete Einwendung beruht auf einer im Fall rechtlich bestehenden Grenze nach § 651r Abs. 3 Satz 3"
      (absentEvidence examined)
  | .invokesSpecificLimit cap responsibility insolvency => .all [
    .check "Die geltend gemachte Einwendung ist genau die bezeichnete Höchstgrenze für diese Insolvenz" (cap.term == term),
    cap.available responsibility p insolvency c]
  | .unknown => gap limitSource "Einordnung der konkreten Einwendung als gesetzlich zulässige Einstandsbeschränkung"
  | .disputed => fact limitSource "Gesetzliche Wirkung der für diesen Einwand benannten Einstandsbeschränkung ist streitig" .disputed

inductive DefenceKind where
  | contractObjection (defence : String) (fromThisCoverageAgreement : Evidence) (statutoryCap : CapAssessment)
  | ending (endedAfterConclusionAtSameTime : Evidence)
  deriving Repr

def DefenceKind.barred (d : DefenceKind) (n : NamedUnderwriter) (p : ProtectionAgreement) (c : PackageTravelInsolvency.Context) : Guard :=
  match d with
  | .contractObjection objection derivesFrom statutoryCap => .all [
    n.identified p c objectionsSource,
    c.booking.withConclusion c.trip objectionsSource (fun concluded => p.inForceAt c concluded.atTime objectionsSource),
    .check "Vertragliche Einwendung ist konkret bezeichnet" !objection.isEmpty,
    fact objectionsSource "Die Einwendung gegenüber dem Reisenden stammt aus genau diesem Absicherungsvertrag" derivesFrom,
    .deny (statutoryCap.coversObjection objection p c)]
  | .ending lateAtSameTime => .all [
    n.identified p c endingSource,
    p.ended.checked "Rechtlich wirksame Beendigung des konkret bezeichneten Absicherungsvertrags" [endingSource] fun
      | none => fact endingSource "Die bezeichnete Absicherung ist beendet worden" .no
      | some ended => .all [
        .check "Ende der bezeichneten Absicherung ist einzeln gekennzeichnet" !ended.name.isEmpty,
        ended.observed c.trip.asOf "Beendigung der bezeichneten Absicherung ist eingetreten" [endingSource],
        c.booking.withConclusion c.trip endingSource fun concluded => .all [
          p.operativeFrom.observed concluded.atTime "Absicherung war beim Abschluss bereits begründet" [endingSource],
          orderedAfter endingSource "Absicherungsvertrag endete nach Abschluss dieses Pauschalreisevertrags"
            concluded ended lateAtSameTime]]]

structure Satisfaction where
  contract : String
  protection : String
  payer : String
  beneficiary : String
  originalClaimAgainstOrganiser : String
  received : Occurrence
  receivedAfterBookingAtSameTime : Evidence := .unknown
  originalClaimAlreadyExistedWhenSatisfied : Evidence := .unknown
  legallySatisfiesThisClaim : Evidence := .unknown
  amountOfSatisfiedClaimCents : Datum Nat
  totalTransferableClaimCents : Datum Nat
  deriving Repr

def Satisfaction.transfer (s : Satisfaction) (d : DefenceKind) (n : NamedUnderwriter) (p : ProtectionAgreement)
    (c : PackageTravelInsolvency.Context) : Guard := .all [
  d.barred n p c,
  .check "Zahlung und übergehender Anspruch betreffen genau den benannten Absicherer und Reisenden"
    (s.contract == c.booking.contractId && s.protection == p.id && s.payer == p.provider &&
      s.beneficiary == c.trip.traveller && !s.originalClaimAgainstOrganiser.isEmpty && !s.received.name.isEmpty),
  s.received.observed c.trip.asOf "Der Absicherer hat an den Reisenden geleistet" [subrogationSource],
  c.booking.withConclusion c.trip subrogationSource fun concluded =>
    orderedAfter subrogationSource "Befriedigung des Anspruchs aus der Reise folgt auf den konkreten Vertragsschluss"
      concluded s.received s.receivedAfterBookingAtSameTime,
  fact subrogationSource "Im Zeitpunkt der Leistung bestand der konkret zugeordnete Anspruch des Reisenden gegen den Veranstalter"
    s.originalClaimAlreadyExistedWhenSatisfied,
  fact subrogationSource "Die konkrete Leistung befriedigt gerade diesen Reisenden in dem angegebenen Umfang" s.legallySatisfiesThisClaim,
  s.amountOfSatisfiedClaimCents.checked "Tatsächlich durch den Absicherer befriedigter Anspruchsteil" [subrogationSource] fun paid =>
    s.totalTransferableClaimCents.checked "Bestand des zugrunde liegenden Anspruchs gegen den Veranstalter" [subrogationSource] fun underlying =>
      if underlying < paid then fact subrogationSource "Befriedigter Anspruchsteil übersteigt den bezeichneten Anspruch gegen den Veranstalter" .disputed
      else .check "Ein positiver bestehender Teil des Anspruchs ist befriedigt" (0 < paid)]

def Satisfaction.amountAssigned (s : Satisfaction) (d : DefenceKind) (n : NamedUnderwriter) (p : ProtectionAgreement)
    (c : PackageTravelInsolvency.Context) : Option Nat :=
  if (s.transfer d n p c).established then s.amountOfSatisfiedClaimCents.value? else none

end GermanLegalLean.BGB.PackageTravelSecurityEnforcement
