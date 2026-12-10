import GermanLegalLean.Statutes.BGB.PackageTravelCure
import GermanLegalLean.Statutes.BGB.PackageTravelChangeOffers

namespace GermanLegalLean.BGB.PackageTravelReplacementServices

open PackageTravelContracts (Trip fact gap)
open PackageTravelChangeEvidence (Booking Declaration)
open PackageTravelCure (DefectCase RefusalGrounds TravellerCommunication)
open PackageTravelChangeOffers (ComparativeQuality)
open Obligations (Datum)
open PerformanceBreach (Occurrence)

abbrev alternativeSource := "bgb.651k.3.1.offer-appropriate-replacements-for-substantial-defect-when-cure-refusable"
abbrev reductionSource := "bgb.651k.3.2.appropriate-price-decrease-for-inferior-replacements"
abbrev declineSource := "bgb.651k.3.3.reject-replacements-if-incomparable-or-price-reduction-inadequate"
abbrev closeoutSource := "bgb.651k.3.4.section-651l-two-and-three-without-a-termination-declaration"

structure ReplacementDuty where
  defect : DefectCase
  refusal : RefusalGrounds
  substantialPartOfPackageAffected : Evidence := .unknown
  deriving Repr

def ReplacementDuty.owedAt (d : ReplacementDuty) (b : Booking) (t : Trip) (when : Tick) : Guard := .all [
  .check "Der Beurteilungszeitpunkt liegt spätestens bei der Auswertung" (when ≤ t.asOf),
  d.defect.established b {t with asOf := when},
  d.refusal.effective d.defect b t when,
  fact alternativeSource "Der Reisemangel betrifft einen erheblichen Teil der insgesamt geschuldeten Reiseleistungen"
    d.substantialPartOfPackageAffected]

def ReplacementDuty.owed (d : ReplacementDuty) (b : Booking) (t : Trip) : Guard := d.owedAt b t t.asOf

structure AlternativeOffer where
  declaration : Declaration
  defect : String
  options : List String
  isRemedyThroughDifferentServicesForThisDefect : Evidence := .unknown
  legallyAppropriateForThisTrip : Evidence := .unknown
  deriving Repr

def AlternativeOffer.delivered (a : AlternativeOffer) (b : Booking) (t : Trip) (d : ReplacementDuty) (source : String)
    (test : Tick → Guard) : Guard := .all [
  .check "Angebot nennt andere Leistungen gerade für diesen Mangel eindeutig"
    (a.defect == d.defect.id && !a.options.isEmpty && a.options.Nodup && a.options.all (fun s => !s.isEmpty)),
  fact alternativeSource "Das Angebot bezweckt andere Reiseleistungen, um diesen konkreten Mangel auszugleichen"
    a.isRemedyThroughDifferentServicesForThisDefect,
  a.declaration.withReceipt b t b.organiser t.traveller source fun when =>
    .all [d.owedAt b t when,test when]]

def AlternativeOffer.complies (a : AlternativeOffer) (b : Booking) (t : Trip) (d : ReplacementDuty) : Guard :=
  a.delivered b t d alternativeSource (fun _ =>
    fact alternativeSource "Die tatsächlich angebotenen Ersatzleistungen sind rechtlich angemessen"
      a.legallyAppropriateForThisTrip)

structure ServiceComparison where
  contract : String
  offer : String
  quality : Datum ComparativeQuality
  comparableToContractedServices : Evidence := .unknown
  deriving Repr

def ServiceComparison.assigned (q : ServiceComparison) (a : AlternativeOffer) (b : Booking) : Guard :=
  if q.contract == b.contractId && q.offer == a.declaration.issued.name then .top
  else gap reductionSource "Vergleich mit den ursprünglich vereinbarten Leistungen aus genau diesem Ersatzangebot"

def ServiceComparison.reducedPriceOfferRequired (q : ServiceComparison) (a : AlternativeOffer) (d : ReplacementDuty)
    (b : Booking) (t : Trip) : Guard := .all [
  a.delivered b t d reductionSource (fun _ => .top),
  q.assigned a b,
  q.quality.checked "Vergleich der ursprünglich geschuldeten Pauschalreise und Reise mit diesen Ersatzleistungen"
    [reductionSource] fun quality =>
      .check "Die Pauschalreise mit den angebotenen Ersatzleistungen wäre nicht mindestens gleichwertig" (quality == .inferior)]

inductive ReplacementUse where
  | accepted (offer : String) (statement : TravellerCommunication) (legallyEffectiveChoiceForThisOffer : Evidence)
      (afterOfferAtEqualMark : Evidence)
  | provided (contract offer : String) (performance : Occurrence) (actualPerformanceOfThisAlternative : Evidence)
  | declined (offer : String) (establishedRejectionPreventsThisOfferFromTakingEffect : Evidence)
  | unknown | disputed
  deriving Repr

def ReplacementUse.tookEffect (x : ReplacementUse) (a : AlternativeOffer) (d : ReplacementDuty)
    (b : Booking) (t : Trip) : Guard :=
  match x with
  | .accepted offer notice effect sameMark => .all [
    .check "Annahme bezeichnet genau dieses Ersatzangebot"
      (offer == a.declaration.issued.name && notice.act.issued.name != offer),
    fact reductionSource "Die Wahl des Reisenden ist für die bezeichnete Ersatzleistung rechtlich wirksam" effect,
    a.delivered b t d reductionSource fun offeredAt =>
      notice.withReceipt b t reductionSource fun _ =>
        if offeredAt == notice.act.issued.atTime then
          fact reductionSource "Bei gleicher Zeitmarke wurde die Annahme erst nach Angebotszugang erklärt" sameMark
        else .check "Die Annahme wurde nach Zugang des Ersatzangebots erklärt" (offeredAt < notice.act.issued.atTime)]
  | .provided contract offer performance carried => .all [
    .check "Erbrachte Ersatzleistung ist demselben Vertrag und Angebot zugeordnet"
      (contract == b.contractId && offer == a.declaration.issued.name && !performance.name.isEmpty &&
        performance.name != offer),
    performance.observed t.asOf "Ersatzleistung ist tatsächlich erbracht" [reductionSource],
    fact reductionSource "Das Ereignis ist die Erbringung gerade der angebotenen Ersatzleistung" carried,
    a.delivered b t d reductionSource fun offeredAt =>
      .check "Tatsächliche Ersatzleistung folgt auf das zugegangene Angebot" (offeredAt ≤ performance.atTime)]
  | .declined offer blocked =>
    if offer == a.declaration.issued.name then
      fact reductionSource "Genau diese Ersatzleistung hat für den Reisenden rechtlich oder tatsächlich Wirkung erlangt"
        (absentEvidence blocked)
    else gap reductionSource "Rechtswirksame Ablehnung ist gerade für das bezeichnete Ersatzangebot festgestellt"
  | .unknown => gap reductionSource "Rechtswirksame Annahme oder tatsächliche Erbringung der konkreten Ersatzleistung"
  | .disputed => fact reductionSource "Annahme oder Erbringung der Ersatzleistung ist streitig" .disputed

def ServiceComparison.decreaseOwed (q : ServiceComparison) (a : AlternativeOffer) (x : ReplacementUse)
    (d : ReplacementDuty) (b : Booking) (t : Trip) : Guard :=
  .all [q.reducedPriceOfferRequired a d b t,x.tookEffect a d b t]

inductive PriceRelief where
  | offered (offer : String) (attributedCents : Datum Nat) (adequateUnder651mOneSentenceTwo : Evidence)
  | omitted (absenceIsLegallyEquivalentToAnInadequateReduction : Evidence)
  | unknown | disputed
  deriving Repr

def PriceRelief.inadequate (p : PriceRelief) (a : AlternativeOffer) : Guard :=
  match p with
  | .offered offer amount adequate =>
    if offer != a.declaration.issued.name then gap reductionSource "Herabsetzung ist dem konkreten Ersatzangebot zugeordnet"
    else .all [
      amount.checked "Angebotene Herabsetzung des Reisepreises in Cent" [reductionSource] (fun _ => .top),
      .deny (fact reductionSource "Die Herabsetzung entspricht dem gesetzlichen Wertvergleich nach § 651m Abs. 1 Satz 2"
        adequate)]
  | .omitted equatesToInadequate => fact declineSource
      "Fehlende bezifferte Herabsetzung ist in diesem Fall einer unangemessenen Herabsetzung rechtlich gleichgestellt"
      equatesToInadequate
  | .unknown => gap declineSource "Angebot und Angemessenheit der preislichen Herabsetzung sind für den konkreten Ersatz geprüft"
  | .disputed => fact declineSource "Angemessenheit der preislichen Herabsetzung ist streitig" .disputed

def ServiceComparison.mayDecline (q : ServiceComparison) (a : AlternativeOffer) (p : PriceRelief)
    (d : ReplacementDuty) (b : Booking) (t : Trip) : Guard := .all [
  a.delivered b t d declineSource (fun _ => .top),
  q.assigned a b,
  .any [
    .deny (fact declineSource "Ersatzleistungen sind mit den vertraglich vereinbarten Leistungen vergleichbar"
      q.comparableToContractedServices),
    .all [q.reducedPriceOfferRequired a d b t,p.inadequate a]]]

structure DeclinesReplacement where
  notice : TravellerCommunication
  relatedOffer : String
  refusesThisAlternativeService : Evidence := .unknown
  afterOfferIfSameMark : Evidence := .unknown
  deriving Repr

def DeclinesReplacement.operative (r : DeclinesReplacement) (a : AlternativeOffer) (q : ServiceComparison)
    (p : PriceRelief) (d : ReplacementDuty) (b : Booking) (t : Trip) : Guard := .all [
  q.mayDecline a p d b t,
  .check "Ablehnung benennt genau das betroffene Ersatzangebot"
    (r.relatedOffer == a.declaration.issued.name && r.notice.act.issued.name != r.relatedOffer),
  fact declineSource "Die Erklärung lehnt die konkret angebotenen Ersatzleistungen ab" r.refusesThisAlternativeService,
  a.delivered b t d declineSource fun offeredAt =>
    r.notice.withReceipt b t declineSource fun _ =>
      if offeredAt == r.notice.act.issued.atTime then
        fact declineSource "Die Ablehnung wurde bei gleicher Zeitmarke nach Empfang des Angebots abgegeben"
          r.afterOfferIfSameMark
      else .check "Die Ablehnung wurde nach Zugang des Ersatzangebots erklärt" (offeredAt < r.notice.act.issued.atTime)]

structure AlternativesUnavailable where
  contract : String
  defect : String
  identifiedAt : Datum Tick
  legallyUnableToOfferAlternatives : Evidence := .unknown
  deriving Repr

def AlternativesUnavailable.established (a : AlternativesUnavailable) (d : ReplacementDuty) (b : Booking) (t : Trip) :
    Guard := .all [
  .check "Fehlende Ersatzmöglichkeit ist diesem Vertrag und Mangel zugeordnet"
    (a.contract == b.contractId && a.defect == d.defect.id),
  a.identifiedAt.checked "Zeitpunkt der Feststellung zur fehlenden Ersatzmöglichkeit" [closeoutSource]
    (fun when => d.owedAt b t when),
  fact closeoutSource "Der Veranstalter ist außerstande, andere Ersatzleistungen anzubieten" a.legallyUnableToOfferAlternatives]

inductive FollowOnRoute where
  | entitledRefusal (declaration : DeclinesReplacement) (offer : AlternativeOffer)
      (comparison : ServiceComparison) (price : PriceRelief)
  | impossibleOffer (unavailable : AlternativesUnavailable)
  | unknown | disputed
  deriving Repr

def FollowOnRoute.section651lTwoAndThree (r : FollowOnRoute) (d : ReplacementDuty) (b : Booking) (t : Trip) :
    Guard :=
  match r with
  | .entitledRefusal declaration offer comparison price => declaration.operative offer comparison price d b t
  | .impossibleOffer unavailable => unavailable.established d b t
  | .unknown => gap closeoutSource "Berechtigte Ablehnung oder Unmöglichkeit von Ersatzleistungen"
  | .disputed => fact closeoutSource "Entsprechende Rechtsfolgen nach § 651l Abs. 2 und 3 sind streitig" .disputed

end GermanLegalLean.BGB.PackageTravelReplacementServices
