import GermanLegalLean.Statutes.BGB.PackageTravelUnilateralChanges
import GermanLegalLean.Statutes.BGB.PackageTravelRescission

namespace GermanLegalLean.BGB.PackageTravelChangeOffers

open PackageTravelContracts (Trip fact gap)
open PackageTravelChangeEvidence (Booking Schedule Declaration Notice orderedAfter)
open PackageTravelUnilateralChanges (PriceIncrease eightPercentSource)
open PackageTravelRescission (RefundAccount RefundPayment)
open Obligations (Datum)
open PerformanceBreach (Occurrence)

abbrev choiceSource := "bgb.651g.1.2.organiser-can-offer-price-change-and-require-choice"
abbrev acceptSource := "bgb.651g.1.2.1.choice-to-accept-the-price-increase"
abbrev withdrawSource := "bgb.651g.1.2.2.choice-to-withdraw-from-the-contract"
abbrev otherSource := "bgb.651g.1.3.other-changes-to-essential-characteristics-or-incorporated-special-requests"
abbrev latestSource := "bgb.651g.1.4.latest-offer-date-depends-on-type-of-change"
abbrev replacementSource := "bgb.651g.2.1.organiser-may-also-offer-a-replacement-package"
abbrev informationSource := "bgb.651g.2.2.organiser-must-inform-under-article-250-section-ten"
abbrev defaultSource := "bgb.651g.2.3.change-offer-deemed-accepted-after-expiry"
abbrev effectsSource := "bgb.651g.3.1.price-forfeiture-and-prompt-refund-under-section-651h"
abbrev damagesSource := "bgb.651g.3.1.section-651i-damages-or-wasted-expense-rights-preserved"
abbrev lowerQualitySource := "bgb.651g.3.2.section-651m-applies-to-inferior-altered-or-replacement-package"
abbrev sameQualitySource := "bgb.651g.3.2.section-651m-two-applies-to-savings-for-equivalent-package"

inductive EssentialCharacteristic where
  | destinationOrStay | itinerary | meansOfTransport | timesAndConnections | accommodation | meals
  | includedExcursionsOrServices | groupProvision | language | accessibility
  deriving Repr

inductive OtherGround where
  | essential (item : EssentialCharacteristic) (identifiedService : String) (significant : Evidence)
  | particularRequest (request : String) (becamePartOfContract : Evidence) (proposedTravelDeviates : Evidence)
  | other | unknown | disputed
  deriving Repr

def OtherGround.qualifies : OtherGround → Guard
  | .essential _ service significant => .all [
    .check "Betroffene wesentliche Eigenschaft nach Art. 250 § 3 Nr. 1 gehört zu einer bezeichneten Reiseleistung" !service.isEmpty,
    fact otherSource "Die vorgesehene Änderung dieser wesentlichen Eigenschaft ist erheblich" significant]
  | .particularRequest request agreed deviates => .all [
    .check "Konkrete besondere Vorgabe des Reisenden ist bezeichnet" !request.isEmpty,
    fact otherSource "Die besondere Vorgabe wurde Vertragsinhalt" agreed,
    fact otherSource "Die angebotene Reise weicht von der besonderen vertraglichen Vorgabe ab" deviates]
  | .other => fact otherSource "Die Änderung trifft einen gesetzlichen Grundtatbestand" .no
  | .unknown => gap otherSource "Erhebliche Änderung wesentlicher Leistung oder Abweichung von einbezogener Vorgabe"
  | .disputed => fact otherSource "Vertragsänderungsgrund ist streitig" .disputed

structure OtherChange where
  contract : String
  changedCircumstances : Occurrence
  ground : OtherGround
  originalCannotBeSuppliedBecauseOfTheseCircumstances : Evidence := .unknown
  sameMarkCircumstancesFollowConclusion : Evidence := .unknown
  deriving Repr

def OtherChange.justified (o : OtherChange) (b : Booking) (t : Trip) : Guard := .all [
  .check "Der Änderungssachverhalt betrifft den bezeichneten Vertrag" (o.contract == b.contractId && !o.changedCircumstances.name.isEmpty),
  o.changedCircumstances.observed t.asOf "Änderungsumstand ist eingetreten" [otherSource],
  b.withConclusion t otherSource (fun conclusion => orderedAfter otherSource "Der Umstand ist nach Vertragsschluss eingetreten"
    conclusion o.changedCircumstances o.sameMarkCircumstancesFollowConclusion),
  o.ground.qualifies,
  fact otherSource "Aufgrund gerade dieses Umstands kann der Veranstalter die Reise nur mit dieser Abweichung verschaffen"
    o.originalCannotBeSuppliedBecauseOfTheseCircumstances]

inductive ProposedChange where
  | price (increase : PriceIncrease)
  | other (change : OtherChange)
  deriving Repr

def unilateralIncreaseBarred (i : PriceIncrease) (b : Booking) (t : Trip) : Guard :=
  .all [i.justified b t,i.overEight b t]

def ProposedChange.justified (p : ProposedChange) (b : Booking) (t : Trip) : Guard :=
  match p with
  | .price increase => unilateralIncreaseBarred increase b t
  | .other change => change.justified b t

def ProposedChange.event (p : ProposedChange) : Occurrence :=
  match p with
  | .price i => i.costChange.occurrence
  | .other o => o.changedCircumstances

def ProposedChange.timelyOffer (p : ProposedChange) (b : Booking) (s : Schedule) (when : Tick) : Guard :=
  match p with
  | .price _ => s.twentyDayLimit b latestSource when
  | .other _ => s.noLaterThanStart b latestSource when

structure ReplacementTrip where
  packageId : String
  promisedInThisOffer : Evidence := .unknown
  isAnotherPackageTrip : Evidence := .unknown
  priceCents : Datum Nat
  deriving Repr

structure ResponsePeriod where
  setByOrganiserForThisOffer : Evidence := .unknown
  legallyAdequate : Evidence := .unknown
  legallyDeterminedFinalInstant : Evidence := .unknown
  last : Datum Tick := .unknown
  deriving Repr

def ResponsePeriod.withLimit (p : ResponsePeriod) (received : Tick) (test : Tick → Guard) : Guard := .all [
  fact choiceSource "Der Veranstalter bestimmt für genau dieses Änderungsangebot eine Erklärungsfrist"
    p.setByOrganiserForThisOffer,
  fact choiceSource "Die bestimmte Frist ist für dieses Angebot und diese Wahl rechtlich angemessen" p.legallyAdequate,
  fact choiceSource "Der Zeitpunkt des Fristablaufs ist für diese empfangene Unterrichtung rechtlich bestimmt"
    p.legallyDeterminedFinalInstant,
  p.last.checked "Letzter rechtzeitig möglicher Zugang der Antwort" [choiceSource] fun endAt =>
    .all [.check "Die Frist endet erst nach Zugang des Angebots" (received < endAt),test endAt]]

structure OfferInformation where
  knewGround : Occurrence
  knowledgeConcernsThisChange : Evidence := .unknown
  informedPromptlyAfterKnowledge : Evidence := .unknown
  describesProposedChangeAndReasons : Evidence := .unknown
  statesPriceIncreaseCalculation : Evidence := .unknown
  communicatedIncreaseCents : Datum Nat := .unknown
  statesPriceConsequencesOfOtherChange : Evidence := .unknown
  describesDeadlineAndFreeWithdrawalChoice : Evidence := .unknown
  statesFictionAfterSilence : Evidence := .unknown
  describesReplacementAndItsPrice : Evidence := .unknown
  deriving Repr

structure Offer where
  change : ProposedChange
  notice : Notice
  interval : ResponsePeriod
  optionalReplacement : Datum (Option ReplacementTrip)
  requiresAcceptanceOrWithdrawalDuringPeriod : Evidence := .unknown
  intendsThisChangeUnderTheStatutoryProcedure : Evidence := .unknown
  deriving Repr

def Offer.underlyingOffer (o : Offer) (b : Booking) (s : Schedule) (t : Trip) : Guard := .all [
  o.change.justified b t,
  .check "Der Angebotsvorgang folgt auf den zugeordneten Änderungsumstand"
    (o.change.event.name != o.notice.declaration.issued.name && o.change.event.atTime ≤ o.notice.declaration.issued.atTime),
  fact choiceSource "Angebot verlangt die Wahl zwischen Annahme und Rücktritt während der mitgeteilten Frist"
    o.requiresAcceptanceOrWithdrawalDuringPeriod,
  o.notice.declaration.withReceipt b t b.organiser t.traveller latestSource fun received =>
    .all [o.change.timelyOffer b s received,o.interval.withLimit received (fun _ => .top)]]

def Offer.optionalTrip (o : Offer) (b : Booking) (s : Schedule) (t : Trip) (proposed : String) : Guard := .all [
  o.underlyingOffer b s t,
  o.optionalReplacement.checked "Gegebenenfalls zusätzlich angebotene Ersatzpauschalreise" [replacementSource] fun possible =>
    match possible with
    | none => fact replacementSource "Das Änderungsangebot enthält wahlweise eine Ersatzreise" .no
    | some choice => .all [
      .check "Ersatzreise ist mit genau der geprüften Kennung als weitere Reise bestimmt"
        (choice.packageId == proposed && !proposed.isEmpty && proposed != t.id),
      fact replacementSource "Ersatz ist eine andere Pauschalreise" choice.isAnotherPackageTrip,
      fact replacementSource "Die Ersatzreise ist wahlweise gerade in diesem Angebot zugesagt" choice.promisedInThisOffer]]

def Offer.informationOwed (o : Offer) (b : Booking) (t : Trip) : Guard := .all [
  b.applies t,
  .check "Beabsichtigte Mitteilung benennt den Veranstalter, den Reisenden und denselben Vertrag"
    (o.notice.declaration.contract == b.contractId && o.notice.declaration.sender == b.organiser &&
      o.notice.declaration.recipient == t.traveller),
  fact informationSource "Veranstalter beabsichtigt diese Vertragsänderung nach dem Verfahren des § 651g Abs. 1"
    o.intendsThisChangeUnderTheStatutoryProcedure]

def Offer.informationProvided (o : Offer) (i : OfferInformation) (b : Booking) (t : Trip) : Guard := .all [
  o.informationOwed b t,
  (o.notice.declaration.delivered b t b.organiser t.traveller informationSource).1,
  o.notice.highlighted informationSource,
  i.knewGround.observed t.asOf "Veranstalter erlangt Kenntnis des konkreten Änderungsgrunds" [informationSource],
  fact informationSource "Kenntnisereignis betrifft gerade den zugeordneten Grund für dieses Änderungsangebot"
    i.knowledgeConcernsThisChange,
  .check "Kenntniserlangung liegt beim Änderungsgrund oder später und spätestens bei der Information"
    (o.change.event.atTime ≤ i.knewGround.atTime && i.knewGround.atTime ≤ o.notice.declaration.issued.atTime &&
      !i.knewGround.name.isEmpty && i.knewGround.name != o.notice.declaration.issued.name),
  fact informationSource "Der Veranstalter unterrichtet rechtlich unverzüglich nach Kenntnis des Grundes"
    i.informedPromptlyAfterKnowledge,
  fact informationSource "Information nennt die angebotene Vertragsänderung und ihre konkreten Gründe" i.describesProposedChangeAndReasons,
  (match o.change with
   | .price expected => .all [
       fact informationSource "Information nennt die Berechnung der Preiserhöhung" i.statesPriceIncreaseCalculation,
       i.communicatedIncreaseCents.checked "Mitgeteilter Erhöhungsbetrag in Cent" [informationSource] fun announced =>
         expected.cents.checked "Erhöhungsbetrag des konkreten Angebots" [choiceSource] fun amount =>
           .check "Mitgeteilter Erhöhungsbetrag entspricht diesem Angebot" (announced == amount)]
   | .other _ => fact informationSource "Information beschreibt die Auswirkungen auf den Reisepreis nach § 651g Abs. 3 Satz 2"
       i.statesPriceConsequencesOfOtherChange),
  fact informationSource "Information nennt die Frist für Annahme oder Rücktritt ohne Entschädigung"
    i.describesDeadlineAndFreeWithdrawalChoice,
  fact informationSource "Information erklärt die Annahmefiktion bei ausbleibender fristgerechter Erklärung" i.statesFictionAfterSilence,
  o.optionalReplacement.checked "Aufgabe eines zusätzlichen Ersatzangebots ist für die Unterrichtung geklärt" [replacementSource]
    fun offered => match offered with
      | none => .top
      | some replacement => .all [
        replacement.priceCents.checked "Preis der angebotenen Ersatzpauschalreise in Cent" [informationSource] (fun _ => .top),
        fact informationSource "Die tatsächlich angebotene Ersatzreise und ihr Preis sind in der Mitteilung beschrieben"
          i.describesReplacementAndItsPrice]]

inductive ReplyKind where
  | acceptsChange
  | declaresWithdrawal
  | acceptsReplacement (replacementId : String)
  | other (legallyPreventsAcceptanceBySilence : Evidence)
  deriving BEq, Repr

structure Reply where
  relatedOffer : String
  statement : Declaration
  kind : ReplyKind
  afterTheOfferAtEqualMark : Evidence := .unknown
  operativeAsResponseToThisOffer : Evidence := .unknown
  deriving Repr

def Reply.timely (r : Reply) (o : Offer) (b : Booking) (s : Schedule) (t : Trip) : Guard := .all [
  o.underlyingOffer b s t,
  .check "Antwort ist eine gesonderte Erklärung genau zu diesem Angebot"
    (r.relatedOffer == o.notice.declaration.issued.name && r.statement.issued.name != r.relatedOffer),
  fact choiceSource "Die Erklärung ist als Antwort auf gerade dieses Angebot rechtlich zugeordnet" r.operativeAsResponseToThisOffer,
  o.notice.declaration.withReceipt b t b.organiser t.traveller choiceSource fun offeredAt =>
    r.statement.withReceipt b t t.traveller b.organiser choiceSource fun replyAt => .all [
      (if offeredAt == r.statement.issued.atTime then fact choiceSource "Angebotszugang und Abgabe der Antwort teilen die Zeitmarke. Ihre Reihenfolge ist belegt."
        r.afterTheOfferAtEqualMark
       else .check "Der Reisende gibt die Antwort nach Zugang des Angebots ab" (offeredAt < r.statement.issued.atTime)),
      o.interval.withLimit offeredAt (fun endAt => .check "Antwort ging fristgerecht ein" (replyAt ≤ endAt))]]

private def Reply.selectsChange (r : Reply) (o : Offer) (b : Booking) (s : Schedule) (t : Trip) : Guard := .all [
  r.timely o b s t,
  (match r.kind with
   | .acceptsChange => .top
   | _ => fact acceptSource "Antwort akzeptiert die konkret angebotene Vertragsänderung" .no)]

private def Reply.selectsWithdrawal (r : Reply) (o : Offer) (b : Booking) (s : Schedule) (t : Trip) : Guard := .all [
  r.timely o b s t,
  (match r.kind with
   | .declaresWithdrawal => .top
   | _ => fact withdrawSource "Antwort enthält die Rücktrittserklärung des Reisenden" .no)]

private def Reply.selectsReplacement (r : Reply) (o : Offer) (b : Booking) (s : Schedule) (t : Trip) : Guard := .all [
  r.timely o b s t,
  (match r.kind with
   | .acceptsReplacement chosen => o.optionalTrip b s t chosen
   | _ => fact replacementSource "Antwort nimmt die optionale Ersatzreise an" .no)]

private def Reply.disposesOfThisOffer (r : Reply) (o : Offer) (b : Booking) (s : Schedule) (t : Trip) : Guard :=
  match r.kind with
  | .acceptsChange => r.selectsChange o b s t
  | .declaresWithdrawal => r.selectsWithdrawal o b s t
  | .acceptsReplacement _ => r.selectsReplacement o b s t
  | .other _ => .bottom

def Reply.preventsDefault (r : Reply) (o : Offer) (b : Booking) (s : Schedule) (t : Trip) : Guard :=
  match r.kind with
  | .other prevents => .all [r.timely o b s t,
      fact defaultSource "Diese sonstige fristgerechte Erklärung verhindert nach rechtlicher Einordnung die Annahmefiktion" prevents]
  | _ => r.disposesOfThisOffer o b s t

structure ReplyFile where
  recorded : List Reply
  allOperativeNoticesThroughDeadlineIncluded : Evidence := .unknown
  confirmedCompleteThrough : Datum Tick := .unknown
  deriving Repr

private def ReplyFile.closedAt (f : ReplyFile) (o : Offer) (b : Booking) (t : Trip) (when : Tick) : Guard := .any [
  f.confirmedCompleteThrough.checked "Akte zu diesem Angebot ist bis zum bezeichneten Zeitpunkt vollständig" [choiceSource]
    (fun boundary => .check "Akte deckt diese Antwort ab und reicht nur bis zur Bewertung"
      (when ≤ boundary && boundary ≤ t.asOf)),
  .all [
    fact choiceSource "Akte enthält alle fristgerechten Erklärungen zu demselben Angebot"
      f.allOperativeNoticesThroughDeadlineIncluded,
    o.notice.declaration.withReceipt b t b.organiser t.traveller choiceSource fun offeredAt =>
      o.interval.withLimit offeredAt (fun boundary => .check "Akte reicht bis zum Fristende innerhalb des Bewertungszeitraums"
        (when ≤ boundary && boundary ≤ t.asOf))]]

private def ReplyFile.possibleUnrecordedResponse (closed : Guard) (source : String) : Guard :=
  if closed.established then fact source "Eine weitere relevante Antwort liegt in der vollständigen Akte vor" .no
  else if closed.gaps.any (fun evidence => evidence.evidence == .disputed) then
    fact source "Vollständigkeit der Antwortakte ist streitig" .disputed
  else gap source "Antwortakte mit allen im konkreten Zeitraum relevanten Erklärungen"

def ReplyFile.hasTimelyResponse (f : ReplyFile) (o : Offer) (b : Booking) (s : Schedule) (t : Trip) : Guard :=
  if !(f.recorded.map (·.statement.issued.name)).Nodup then
    fact defaultSource "Akteneinträge verwenden für mehrere Antworten dieselbe Erklärungskennung" .disputed
  else
    let complete := o.notice.declaration.withReceipt b t b.organiser t.traveller defaultSource fun offeredAt =>
      o.interval.withLimit offeredAt (f.closedAt o b t)
    .any (f.recorded.map (·.preventsDefault o b s t) ++ [
      ReplyFile.possibleUnrecordedResponse complete defaultSource])

private def opposedEvidence (a b : Evidence) : Bool :=
  (a == .yes && b == .no) || (a == .no && b == .yes)

private def ReplyFile.containsSameReply (f : ReplyFile) (r : Reply) (o : Offer) (b : Booking) (s : Schedule)
    (t : Trip) (when : Tick) : Guard :=
  match f.recorded.find? (fun candidate => candidate.statement.issued.name == r.statement.issued.name) with
  | none => gap choiceSource "Geprüfte Antwort ist so in der Akte dieses Änderungsangebots erfasst"
  | some stored =>
    if stored.relatedOffer != r.relatedOffer || stored.kind != r.kind ||
      stored.statement.issued.atTime != r.statement.issued.atTime then
      fact choiceSource "Eine Antwortkennung trägt unterschiedliche Angaben zu Erklärung, Inhalt oder Abgabezeit" .disputed
    else if opposedEvidence stored.operativeAsResponseToThisOffer r.operativeAsResponseToThisOffer ||
      opposedEvidence stored.statement.issued.established r.statement.issued.established then
      fact choiceSource "Akteneintrag und Anfrage widersprechen sich über dieselbe Erklärung oder ihre Zuordnung" .disputed
    else o.notice.declaration.withReceipt b t b.organiser t.traveller choiceSource fun offeredAt =>
      if offeredAt == r.statement.issued.atTime &&
          opposedEvidence stored.afterTheOfferAtEqualMark r.afterTheOfferAtEqualMark then
        fact choiceSource "Akteneintrag und Anfrage widersprechen sich über die Abfolge bei gleicher Zeitmarke" .disputed
      else .all [
        stored.timely o b s t,
        stored.statement.withReceipt b t t.traveller b.organiser choiceSource fun storedAt =>
          if storedAt != when then fact choiceSource "Eine Antwortkennung trägt unterschiedliche Zugangszeiten" .disputed else .top]

private def Reply.earlierDisposition (other : Reply) (r : Reply) (o : Offer) (b : Booking) (s : Schedule) (t : Trip)
    (when : Tick) : Guard :=
  if other.statement.issued.name == r.statement.issued.name || other.relatedOffer != r.relatedOffer then .bottom
  else .all [
    other.disposesOfThisOffer o b s t,
    other.statement.withReceipt b t t.traveller b.organiser choiceSource fun otherAt =>
      if otherAt == when then gap choiceSource "Reihenfolge der zwei verschiedenen Verfügungen mit gleicher Zugangszeit ist geklärt"
      else .check "Diese andere Erklärung erledigt dasselbe Angebot bereits früher" (otherAt < when)]

def ReplyFile.unconsumedFor (f : ReplyFile) (r : Reply) (o : Offer) (b : Booking) (s : Schedule) (t : Trip) : Guard :=
  if !(f.recorded.map (·.statement.issued.name)).Nodup then
    fact choiceSource "Mehrere Antworten der Änderungsakte verwenden dieselbe Erklärungskennung" .disputed
  else r.statement.withReceipt b t t.traveller b.organiser choiceSource fun when =>
    let closed := f.closedAt o b t when
    let further := ReplyFile.possibleUnrecordedResponse closed choiceSource
    .all [
      f.containsSameReply r o b s t when,
      .deny (.any (f.recorded.map (fun other => other.earlierDisposition r o b s t when) ++ [further]))]

def Reply.acceptsChange (r : Reply) (o : Offer) (b : Booking) (s : Schedule) (t : Trip) (f : ReplyFile) : Guard :=
  .all [r.selectsChange o b s t,f.unconsumedFor r o b s t]

def Reply.withdraws (r : Reply) (o : Offer) (b : Booking) (s : Schedule) (t : Trip) (f : ReplyFile) : Guard :=
  .all [r.selectsWithdrawal o b s t,f.unconsumedFor r o b s t]

def Reply.acceptsReplacement (r : Reply) (o : Offer) (b : Booking) (s : Schedule) (t : Trip) (f : ReplyFile) : Guard :=
  .all [r.selectsReplacement o b s t,f.unconsumedFor r o b s t]

inductive DeficientNoticeReading where
  | openLegalEffect
  | compliantNoticeRequired
  | otherwiseEffectiveOfferSuffices
  deriving Repr

def Offer.silenceAccepted (o : Offer) (i : OfferInformation) (f : ReplyFile) (b : Booking) (s : Schedule) (t : Trip)
    (reading : DeficientNoticeReading := .openLegalEffect) : Guard :=
  let informed := o.informationProvided i b t
  let effectOfDeficiency :=
    if informed.established then .top
    else match reading with
      | .openLegalEffect => .atom ⟨"Rechtsfolge einer möglicherweise mangelhaften Information für die Annahme durch Schweigen ist offen",
          .unknown,.interpretation,[informationSource,defaultSource]⟩
      | .compliantNoticeRequired => .all [informed,
          .assumed "In diesem Vergleichsprofil wird für die Fiktion vollständige Information verlangt" true [defaultSource]]
      | .otherwiseEffectiveOfferSuffices =>
          .assumed "In diesem fiktiven Vergleichsprofil genügt für Schweigen das anderweitig berechtigte und zugestellte Angebot"
            true [defaultSource]
  .all [
    o.underlyingOffer b s t,
    o.notice.declaration.withReceipt b t b.organiser t.traveller defaultSource fun received =>
      o.interval.withLimit received (fun endAt => .check "Die bestimmte angemessene Frist ist abgelaufen" (endAt < t.asOf)),
    .deny (f.hasTimelyResponse o b s t),effectOfDeficiency]

def Reply.organiserLosesPrice (r : Reply) (o : Offer) (b : Booking) (s : Schedule) (t : Trip) (f : ReplyFile) : Guard :=
  r.withdraws o b s t f

def Reply.noCompensationForThisWithdrawal (r : Reply) (o : Offer) (b : Booking) (s : Schedule) (t : Trip) (f : ReplyFile) : Guard :=
  r.withdraws o b s t f

def Reply.damagesRightsPreserved (r : Reply) (o : Offer) (b : Booking) (s : Schedule) (t : Trip) (f : ReplyFile) : Guard :=
  r.withdraws o b s t f

def Reply.refundOwed (r : Reply) (a : RefundAccount) (o : Offer) (b : Booking) (s : Schedule) (t : Trip) (f : ReplyFile) : Guard :=
  .all [r.withdraws o b s t f,a.obligationFor b r.statement]

def Reply.refundTimely (r : Reply) (p : RefundPayment) (a : RefundAccount) (o : Offer) (b : Booking)
    (s : Schedule) (t : Trip) (f : ReplyFile) : Guard := .all [
  r.refundOwed a o b s t f,
  r.statement.withReceipt b t t.traveller b.organiser effectsSource (p.timelyFrom a b t)]

inductive AcceptedOption where
  | changedTravel
  | replacement (tripId : String)
  deriving BEq, Repr

inductive Acceptance where
  | express (reply : Reply) (history : ReplyFile)
  | legalFiction (information : OfferInformation) (file : ReplyFile)
      (reading : DeficientNoticeReading := .openLegalEffect)
  deriving Repr

def Acceptance.confirms (a : Acceptance) (target : AcceptedOption) (o : Offer) (b : Booking) (s : Schedule) (t : Trip) : Guard :=
  match a,target with
  | .express r f,.changedTravel => r.acceptsChange o b s t f
  | .express r f,.replacement chosen =>
    .all [r.acceptsReplacement o b s t f,match r.kind with
      | .acceptsReplacement id => .check "Genau diese Ersatzreise ist angenommen" (id == chosen)
      | _ => .bottom]
  | .legalFiction i f p,.changedTravel => o.silenceAccepted i f b s t p
  | .legalFiction ..,.replacement _ =>
    fact defaultSource "Die gesetzliche Annahmefiktion erfasst das Änderungsangebot und wählt keine Ersatzreise" .no

inductive ComparativeQuality where
  | inferior | equivalent | superior
  deriving BEq, Repr

structure QualityComparison where
  contract : String
  proposal : String
  comparisonFor : AcceptedOption
  quality : Datum ComparativeQuality
  originalCost : Datum Nat
  acceptedTravelCost : Datum Nat
  comparableAmountsOfTheOrganiser : Evidence := .unknown
  deriving Repr

def QualityComparison.sameScope (q : QualityComparison) (a : Acceptance) (o : Offer) (b : Booking) (s : Schedule) (t : Trip)
    (expected : ComparativeQuality) (source : String) : Guard := .all [
  a.confirms q.comparisonFor o b s t,
  .check "Vergleich betrifft genau die angenommene Reiseoption und denselben ursprünglichen Vertrag"
    (q.contract == b.contractId && q.proposal == o.notice.declaration.issued.name),
  q.quality.checked "Rechtlich beurteilte Beschaffenheit relativ zur ursprünglich geschuldeten Pauschalreise" [source]
    (fun quality => .check "Beurteilte Qualität entspricht genau diesem gesetzlichen Zweig" (quality == expected))]

def QualityComparison.reductionUnder651m (q : QualityComparison) (a : Acceptance) (o : Offer)
    (b : Booking) (s : Schedule) (t : Trip) : Guard :=
  q.sameScope a o b s t .inferior lowerQualitySource

def QualityComparison.excessReimbursementRule (q : QualityComparison) (a : Acceptance) (o : Offer)
    (b : Booking) (s : Schedule) (t : Trip) : Guard := .all [
  q.sameScope a o b s t .equivalent sameQualitySource,
  fact sameQualitySource "Vollständige vergleichbare Kosten des Veranstalters sind der jeweils geschuldeten Reiseoption zugeordnet"
    q.comparableAmountsOfTheOrganiser,
  q.originalCost.checked "Ursprüngliche Kosten des Veranstalters in Cent" [sameQualitySource] fun original =>
    q.acceptedTravelCost.checked "Kosten des Veranstalters für die angenommene Reise in Cent" [sameQualitySource] fun reduced =>
      .check "Die gleichwertige Reise verursacht geringere Kosten" (reduced < original)]

def QualityComparison.savingsCents (q : QualityComparison) (a : Acceptance) (o : Offer) (b : Booking)
    (s : Schedule) (t : Trip) : Option Nat := do
  if !(q.excessReimbursementRule a o b s t).established then none else
    let before ← q.originalCost.value?
    let after ← q.acceptedTravelCost.value?
    return before - after

end GermanLegalLean.BGB.PackageTravelChangeOffers
