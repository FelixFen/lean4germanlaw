import GermanLegalLean.Statutes.BGB.PaymentFrameworkProtection

namespace GermanLegalLean.BGB.PaymentFrameworkChange

open PaidBusinessManagement (fact gap chronology)
open PaymentServiceAgreements (DatedEvent ordered)
open PaymentFrameworkProtection (Application)
open PaymentServiceScope (Reference)
open PaymentInformationRoles (Presentation)
open AvoidanceGrounds (Moment)
open Obligations (Datum)
open PerformanceBreach (Occurrence)

abbrev offerSource := "bgb.675g.1.1.provider-offer-two-months-in-article-248-form"
abbrev silenceSource := "bgb.675g.2.1.agreed-consent-fiction-without-prior-rejection"
abbrev cancellationSource := "bgb.675g.2.2.free-immediate-termination-before-proposed-effect"
abbrev warningsSource := "bgb.675g.2.3.notice-of-silence-and-free-immediate-termination"
abbrev indexSource := "bgb.675g.3.1.agreed-immediate-reference-rate-change"
abbrev interestSource := "bgb.675g.3.2.public-and-verifiable-reference-interest-rate"
abbrev exchangeSource := "bgb.675g.3.3.readily-accessible-reference-exchange-rate"
abbrev calculationSource := "bgb.675g.4.1.no-disadvantage-from-agreed-calculation"

structure LeadTime where
  scope : Reference
  change : String
  exactProposedEffectiveTime : Datum Moment
  latestLawfulOffer : Datum Moment
  twoCalendarMonthsEstablishedForThisCutoff : Evidence := .unknown
  deriving Repr

def sameMoment (a b : Moment) : Bool :=
  a.noLaterThan b && b.noLaterThan a

inductive OfferForm where
  | standardPresentation (presentation : Presentation)
  | smallInstrumentException (instrument : String) (qualifiesUnderSection675iParagraph1 : Evidence)
      (agreementCoversThisChangeAndOtherwiseValid : Evidence)
  | unknown | disputed
  deriving Repr

def OfferForm.admitted (f : OfferForm) : Guard :=
  match f with
  | .standardPresentation p => .all [p.generalForm offerSource,p.medium.durableOrPaper offerSource]
  | .smallInstrumentException instrument qualifies covers => .all [
    .check "Kleinbetragsinstrument ist konkret bezeichnet" !instrument.isEmpty,
    fact offerSource "Instrument fällt für diesen Rahmenvertrag unter § 675i Abs. 1" qualifies,
    fact offerSource "Wirksame Vereinbarung lässt für dieses bestimmte Änderungsangebot die Formpflicht entfallen"
      covers]
  | .unknown => gap offerSource "Gesetzliche Form oder einschlägige wirksame Kleinbetragsausnahme für das Angebot"
  | .disputed => fact offerSource "Form oder einschlägige Ausnahme für dieses Änderungsangebot sind streitig" .disputed

structure Offer where
  scope : Reference
  id : String
  provider : String
  user : String
  communicated : DatedEvent
  effectiveAt : Datum Moment
  form : OfferForm
  applicable : Application
  proposedByProviderAndLegallyOffered : Evidence := .unknown
  afterFrameworkAtSharedMark : Evidence := .unknown
  deriving Repr

def Offer.identified (o : Offer) (c : PaymentServiceAgreements.Context) (source : String) : Guard := .all [
  c.framework source,
  .check "Tatsächlicher Anbieter, Empfänger und Änderungsangebot sind dem Rahmenvertrag zugeordnet"
    (o.scope == c.scope && !o.id.isEmpty && o.provider == c.scope.serviceProvider && o.user == c.scope.user),
  o.communicated.observed c.contract.asOf "Anbieter stellt das konkrete Änderungsangebot" source,
  ordered c.contract.concluded o.communicated.event o.afterFrameworkAtSharedMark
     "Anbieter bietet eine Änderung des bereits geschlossenen Rahmenvertrags an" source,
  fact source "Die konkret bezeichnete Änderung ist vom Anbieter veranlasst und dem Nutzer rechtlich angeboten"
    o.proposedByProviderAndLegallyOffered]

def Offer.minimumLeadMet (o : Offer) (period : LeadTime) : Guard :=
  if period.scope != o.scope || period.change != o.id then
    gap offerSource "Zweimonatsgrenze für genau das bezeichnete Änderungsangebot"
  else .all [
    fact offerSource "Zweimonatsgrenze wurde im örtlichen Kalender rechtlich bestimmt"
      period.twoCalendarMonthsEstablishedForThisCutoff,
    o.effectiveAt.checked "Vorgeschlagener Zeitpunkt des Wirksamwerdens" [offerSource] fun effective =>
      period.exactProposedEffectiveTime.checked "Wirksamkeitstermin, für den die kalendarische Grenze bestimmt ist" [offerSource] fun used =>
        if !sameMoment effective used then gap offerSource "Die kalendarische Grenze betrifft den tatsächlich vorgeschlagenen Wirksamkeitstermin"
        else .all [
          period.latestLawfulOffer.checked "Spätester gesetzlich rechtzeitiger Zeitpunkt des Änderungsangebots" [offerSource] fun last =>
            o.communicated.localTime.checked "Festgestellte Kalenderzeit des konkreten Angebots" [offerSource] fun notice =>
              .all [
                .check "Rechtlich bestimmte Grenze liegt vor der geplanten Wirksamkeit"
                  (last.noLaterThan effective && !sameMoment last effective),
                .check "Angebot ist spätestens am rechtlich bestimmten Grenzzeitpunkt gestellt" (notice.noLaterThan last)],
          o.communicated.localTime.checked "Vertragsangebot liegt vor dem vorgeschlagenen Wirksamwerden" [offerSource] fun notice =>
            .check "Änderungsangebot liegt zeitlich vor der geplanten Wirksamkeit" (notice.noLaterThan effective && !sameMoment notice effective)]]

def Offer.admissible (o : Offer) (c : PaymentServiceAgreements.Context) (window : LeadTime) : Guard := .all [
  o.identified c offerSource,
  o.applicable.inStatutoryForm c ⟨'g',1,1⟩ o.id o.communicated.event.atTime,
  o.minimumLeadMet window,
  o.form.admitted]

inductive ClauseReview where
  | individuallyAgreed (holdsForThisExactChange : Evidence)
  | standardTerm (clause : String) (specificallyPermitsThisKindOfChange : Evidence)
      (survivesSeparateTermsReviewUnderSections307AndFollowing : Evidence)
  | unknown | disputed
  deriving Repr

def ClauseReview.accepted (clause : ClauseReview) : Guard :=
  match clause with
  | .individuallyAgreed applies => fact silenceSource "Individuell ausgehandelte Abrede erfasst die Zustimmung für diese Änderung" applies
  | .standardTerm name covers valid => .all [
    .check "Konkret geprüfte Allgemeine Geschäftsbedingung ist bezeichnet" !name.isEmpty,
    fact silenceSource "Gerade dieser Änderungstyp fällt in den geprüften Geltungsbereich der Klausel" covers,
    fact silenceSource "Eigenständige Einbeziehungs- und Inhaltskontrolle nach §§ 305 ff. lässt konkrete Klausel wirksam"
      valid]
  | .unknown => gap silenceSource "Wirksamkeit und Reichweite der Abrede für die konkrete Zustimmungsfiktion"
  | .disputed => fact silenceSource "Wirksamkeit der individuellen oder vorformulierten Abrede ist streitig" .disputed

structure SilenceAgreement where
  scope : Reference
  change : String
  agreed : Occurrence
  partiesActuallyAgreedSilenceForThisClassOfOffers : Evidence := .unknown
  afterFrameworkAtSharedMark : Evidence := .unknown
  beforeOfferAtSharedMark : Evidence := .unknown
  validity : ClauseReview
  deriving Repr

def SilenceAgreement.relevant (a : SilenceAgreement) (o : Offer) (c : PaymentServiceAgreements.Context) : Guard := .all [
  o.identified c silenceSource,
  .check "Abrede über Schweigen betrifft genau diesen Vertrag und die bezeichnete Änderung"
    (a.scope == o.scope && a.change == o.id),
  a.agreed.observed c.contract.asOf "Abrede über die Zustimmung durch Schweigen ist zwischen den Vertragsparteien getroffen" [silenceSource],
  fact silenceSource "Betroffene Vertragsparteien vereinbaren eine Zustimmungsfiktion für diese Klasse von Angeboten"
    a.partiesActuallyAgreedSilenceForThisClassOfOffers,
  ordered c.contract.concluded a.agreed a.afterFrameworkAtSharedMark
    "Vereinbarung gehört zur Entstehung dieses Rahmens oder zu seiner späteren Änderung" silenceSource,
  ordered a.agreed o.communicated.event a.beforeOfferAtSharedMark
    "Abrede liegt schon bei Stellung des Änderungsangebots vor" silenceSource,
  a.validity.accepted]

structure Warnings where
  scope : Reference
  change : String
  partOfTheOffer : Occurrence
  usersAttentionDrawnToSilence : Evidence := .unknown
  usersAttentionDrawnToCostFreeImmediateTermination : Evidence := .unknown
  receivedAsPartOfThisOffer : Evidence := .unknown
  deriving Repr

def Warnings.duty (w : Warnings) (a : SilenceAgreement) (o : Offer) (c : PaymentServiceAgreements.Context) (law : Application) : Guard := .all [
  a.relevant o c,
  .check "Hinweisprüfung betrifft genau das bezeichnete Angebot" (w.scope == o.scope && w.change == o.id),
  law.inStatutoryForm c ⟨'g',2,3⟩ o.id o.communicated.event.atTime]

def Warnings.delivered (w : Warnings) (a : SilenceAgreement) (o : Offer) (c : PaymentServiceAgreements.Context) (law : Application) : Guard := .all [
  w.duty a o c law,
  .check "Hinweise sind mit exakt diesem Angebot erteilt"
    (w.partOfTheOffer.name == o.communicated.event.name),
  (if w.partOfTheOffer.name == o.communicated.event.name &&
      w.partOfTheOffer.atTime != o.communicated.event.atTime then
    fact warningsSource "Dieselbe Angebotskennung trägt zwei widersprüchliche Zeitmarken" .disputed
  else .top),
  w.partOfTheOffer.observed c.contract.asOf "Hinweise mit dem Angebot für denselben Nutzer" [warningsSource],
  fact warningsSource "Hinweise waren tatsächlich Bestandteil des für diesen konkreten Nutzer bereitgestellten Angebots"
    w.receivedAsPartOfThisOffer,
  fact warningsSource "Hinweis nennt die Folgen des Schweigens" w.usersAttentionDrawnToSilence,
  fact warningsSource "Hinweis nennt das Recht der kostenfreien und fristlosen Kündigung"
    w.usersAttentionDrawnToCostFreeImmediateTermination]

structure Refusal where
  scope : Reference
  change : String
  user : String
  recipient : String
  reached : DatedEvent
  legallyShowsRejectionOfThisOffer : Evidence := .unknown
  afterOfferAtSharedMark : Evidence := .unknown
  deriving Repr

def Refusal.beforeEffect (r : Refusal) (o : Offer) (c : PaymentServiceAgreements.Context) : Guard := .all [
  .check "Ablehnung stammt vom konkreten Nutzer und ist demselben Änderungsangebot und seinem Anbieter zugeordnet"
    (r.scope == o.scope && r.change == o.id && r.user == o.user && r.recipient == o.provider),
  r.reached.observed c.contract.asOf "Ablehnung wurde dem Anbieter tatsächlich angezeigt" silenceSource,
  fact silenceSource "Erklärung gilt genau für dieses Angebot als dessen Ablehnung" r.legallyShowsRejectionOfThisOffer,
  ordered o.communicated.event r.reached.event r.afterOfferAtSharedMark "Ablehnung folgt auf das bezeichnete Änderungsangebot" silenceSource,
  r.reached.localTime.checked "Kalenderzeit des Zugangs der Ablehnung" [silenceSource] fun reached =>
    o.effectiveAt.checked "Vorgeschlagener Wirksamkeitstermin für dieses Angebot" [silenceSource] fun effective =>
      .check "Zugang liegt vor, also nicht erst zum vorgeschlagenen Wirksamkeitszeitpunkt"
        (reached.noLaterThan effective && !sameMoment reached effective)]

structure ReplyFile where
  scope : Reference
  change : String
  refusals : List Refusal
  completeThrough : Datum Moment
  legalCompletenessOfThisFile : Evidence := .unknown
  deriving Repr

def ReplyFile.noEffectiveRejection (f : ReplyFile) (o : Offer) (c : PaymentServiceAgreements.Context) : Guard :=
  if f.scope != o.scope || f.change != o.id then
    gap silenceSource "Vollständige Antwortakte für dieses konkrete Änderungsangebot"
  else
    let relevant := f.refusals.filter fun r =>
      r.scope == o.scope && r.change == o.id && r.user == o.user && r.recipient == o.provider
    let consistent := chronology silenceSource (relevant.map (·.reached.event))
    if !consistent.established then consistent
    else .all [
      fact silenceSource "Für diese Frage ist die konkrete Antwortakte als vollständig geprüft" f.legalCompletenessOfThisFile,
      f.completeThrough.checked "Vollständigkeitsgrenze der betreffenden Antwortakte" [silenceSource] fun latest =>
        o.effectiveAt.checked "Vorgeschlagener Wirksamkeitszeitpunkt zur Grenze der Auswertung" [silenceSource] fun effective =>
          .check "Die Akte deckt den Wirksamkeitstermin ab und reicht nicht über den festgestellten Bewertungszeitpunkt hinaus"
            (effective.noLaterThan latest && latest.noLaterThan c.evaluated),
      .deny (.any (relevant.map fun r => r.beforeEffect o c))]

inductive WarningCondition where
  | requiredAsValidityCondition (actual : Warnings) (noticeLaw : Application)
  | independentlyNotAValidityCondition (legallySoForThisExactChange : Evidence)
  | unknown | disputed
  deriving Repr

def WarningCondition.forConsent (condition : WarningCondition) (a : SilenceAgreement) (o : Offer) (c : PaymentServiceAgreements.Context) : Guard :=
  match condition with
  | .requiredAsValidityCondition warning law => warning.delivered a o c law
  | .independentlyNotAValidityCondition legallySo =>
    fact warningsSource "Für den konkreten Rechtsgrund der Fiktion ist der gesondert zu prüfende Hinweis keine Wirksamkeitsvoraussetzung" legallySo
  | .unknown => gap warningsSource "Auswirkung eines möglichen Hinweisverstoßes auf die konkret vereinbarte Zustimmungsfiktion"
  | .disputed => fact warningsSource "Auswirkung eines möglichen Hinweisverstoßes auf die Fiktion ist streitig" .disputed

def freeImmediateTerminationAt (o : Offer) (a : SilenceAgreement) (c : PaymentServiceAgreements.Context) (time : DatedEvent)
    (legalApplication : Application) (afterOfferAtSharedMark : Evidence) : Guard := .all [
  a.relevant o c,
  legalApplication.inStatutoryForm c ⟨'g',2,2⟩ o.id time.event.atTime,
  time.observed c.contract.asOf "Bezug der konkreten Ausübung des Kündigungsrechts" cancellationSource,
  ordered o.communicated.event time.event afterOfferAtSharedMark
    "Recht auf diese Kündigung wird nach dem zugeordneten Änderungsangebot geprüft" cancellationSource,
  time.localTime.checked "Rechtlich zugeordneter Bezug der Kündigung" [cancellationSource] fun evaluated =>
    o.effectiveAt.checked "Vorgeschlagener Wirksamkeitstermin der Änderung" [cancellationSource] fun effective =>
      .check "Das besondere Recht besteht vor dem Zeitpunkt des beabsichtigten Wirksamwerdens"
        (evaluated.noLaterThan effective && !sameMoment evaluated effective)]

structure SpecialCancellation where
  scope : Reference
  offer : String
  fromUser : String
  receivedByProvider : String
  reached : DatedEvent
  effectRequestedAtReceipt : Evidence := .unknown
  legallyDeclaresCancellationAndReached : Evidence := .unknown
  afterOfferAtSharedMark : Evidence := .unknown
  deriving Repr

def SpecialCancellation.immediatelyEndsFramework (a : SpecialCancellation) (o : Offer) (s : SilenceAgreement)
    (c : PaymentServiceAgreements.Context) (law : Application) : Guard := .all [
  freeImmediateTerminationAt o s c a.reached law a.afterOfferAtSharedMark,
  .check "Kündigung bezieht sich auf genau diesen Rahmenvertrag und das auslösende Änderungsangebot"
    (a.scope == o.scope && a.offer == o.id && a.fromUser == o.user && a.receivedByProvider == o.provider),
  fact cancellationSource "Kündigung ist rechtlich wirksam erklärt und dem Anbieter zugegangen"
    a.legallyDeclaresCancellationAndReached,
  fact cancellationSource "Kündigung soll ohne Frist mit diesem Zugang wirken" a.effectRequestedAtReceipt]

inductive ContractState where
  | lawfullyContinues (scope : Reference) (change : String) (actualEffectCutoff : Datum Moment)
      (frameworkStillExistsAtThatTime : Evidence)
  | specialCancellation (event : SpecialCancellation) (law : Application)
  | unknown | disputed
  deriving Repr

def ContractState.continues (s : ContractState) (o : Offer) (a : SilenceAgreement)
    (c : PaymentServiceAgreements.Context) : Guard :=
  match s with
  | .lawfullyContinues scope change checked stillExists =>
    if scope != o.scope || change != o.id then gap silenceSource "Fortbestandsbeurteilung für genau diesen Rahmenvertrag und die bezeichnete Änderung"
    else checked.checked "Bewerteter Zeitpunkt für den Bestand genau dieses Rahmenvertrags" [silenceSource] fun when =>
      o.effectiveAt.checked "Vorgeschlagener Zeitpunkt des Wirksamwerdens dieses Angebots" [silenceSource] fun effective =>
        if sameMoment when effective then fact silenceSource "Der Rahmenvertrag besteht zum vorgesehenen Änderungstermin noch" stillExists
        else gap silenceSource "Fortbestand des geprüften Rahmenvertrags am konkret vorgeschlagenen Änderungstermin"
  | .specialCancellation event law =>
    if event.scope != o.scope || event.offer != o.id then gap silenceSource "Fortbestand des konkret geprüften Rahmenvertrags"
    else if (event.immediatelyEndsFramework o a c law).established then
      fact silenceSource "Diesem Änderungsangebot zugeordnete wirksame Sonderkündigung hat den Rahmen schon beendet" .no
    else gap silenceSource "Fortbestand nach bislang ungeklärter besonderer Kündigung"
  | .unknown => gap silenceSource "Fortbestand des Rahmenvertrags zum konkret vorgeschlagenen Wirksamkeitstermin"
  | .disputed => fact silenceSource "Fortbestand des Rahmenvertrags zum Änderungstermin ist streitig" .disputed

def deemedConsent (o : Offer) (c : PaymentServiceAgreements.Context) (period : LeadTime) (a : SilenceAgreement)
    (warnings : WarningCondition) (replies : ReplyFile) (law : Application) : Guard := .all [
  o.admissible c period,a.relevant o c,
  law.inStatutoryForm c ⟨'g',2,1⟩ o.id o.communicated.event.atTime,
  warnings.forConsent a o c,
  replies.noEffectiveRejection o c]

def effectiveAmendmentBySilence (o : Offer) (c : PaymentServiceAgreements.Context) (period : LeadTime)
    (a : SilenceAgreement) (warnings : WarningCondition) (replies : ReplyFile) (law : Application)
    (contractState : ContractState) : Guard := .all [
  deemedConsent o c period a warnings replies law,
  contractState.continues o a c]

inductive ReferenceRate where
  | interest (reference : String) (publicSource : String) (publiclyAccessible : Evidence)
      (bothPartiesCanVerify : Evidence)
  | exchangePublic (reference : String) (publicSource : String) (publiclyAccessible : Evidence)
  | exchangeProvided (reference : String) (madeAccessibleByProvider : Evidence)
  | unknown | disputed
  deriving Repr

def ReferenceRate.id : ReferenceRate → Option String
  | .interest id .. | .exchangePublic id .. | .exchangeProvided id _ => some id
  | _ => none

def ReferenceRate.qualifies (r : ReferenceRate) : Guard :=
  match r with
  | .interest id origin accessible verified => .all [
    .check "Referenzzinssatz und seine öffentliche Quelle sind bezeichnet" (!id.isEmpty && !origin.isEmpty),
    fact interestSource "Die Quelle ist öffentlich zugänglich" accessible,
    fact interestSource "Beide Zahlungsdienstvertragsparteien können den Zinswert anhand der Quelle überprüfen" verified]
  | .exchangePublic id origin accessible => .all [
    .check "Referenzwechselkurs und seine öffentliche Quelle sind bezeichnet" (!id.isEmpty && !origin.isEmpty),
    fact exchangeSource "Der für den Währungsumtausch zugrunde gelegte Kurs stammt aus öffentlicher Quelle" accessible]
  | .exchangeProvided id access => .all [
    .check "Vertraglich zugrunde gelegter Referenzwechselkurs ist bezeichnet" !id.isEmpty,
    fact exchangeSource "Der Zahlungsdienstleister macht den für den Währungsumtausch verwendeten Kurs zugänglich" access]
  | .unknown => gap indexSource "Maßgeblicher Referenzzinssatz oder Referenzwechselkurs"
  | .disputed => fact indexSource "Maßgeblicher Referenzzinssatz oder Wechselkurs ist streitig" .disputed

structure RateAgreement where
  scope : Reference
  item : String
  agreed : Occurrence
  reference : ReferenceRate
  calculationIsAgreedForThisItem : Evidence := .unknown
  immediateChangeWithoutPriorNoticeWasAgreed : Evidence := .unknown
  disadvantageFromTheCalculationForThisUser : Evidence := .unknown
  effectiveInFrameworkAtSharedMark : Evidence := .unknown
  deriving Repr

def RateAgreement.bound (r : RateAgreement) (c : PaymentServiceAgreements.Context) : Guard := .all [
  c.framework indexSource,
  .check "Berechnungsklausel betrifft genau diesen Rahmenvertrag und die bezeichnete Zins- oder Wechselkursposition"
    (r.scope == c.scope && !r.item.isEmpty),
  r.agreed.observed c.contract.asOf "Referenzsatz wurde im Zahlungsdiensterahmenvertrag vereinbart" [indexSource],
  ordered c.contract.concluded r.agreed r.effectiveInFrameworkAtSharedMark
    "Referenzabrede ist für genau diesen Rahmen ab dessen Abschluss wirksam vereinbart" indexSource,
  fact indexSource "Berechnung auf Grundlage des konkreten Referenzwerts ist genau für diese Position vereinbart"
    r.calculationIsAgreedForThisItem]

def RateAgreement.definesAgreedReference (r : RateAgreement) (c : PaymentServiceAgreements.Context) : Guard :=
  .all [r.bound c,r.reference.qualifies]

def RateAgreement.prohibitedCalculation (r : RateAgreement) (c : PaymentServiceAgreements.Context) (law : Application) : Guard := .all [
  r.bound c,
  law.inStatutoryForm c ⟨'g',4,1⟩ r.item r.agreed.atTime,
  fact calculationSource "Der Zahlungsdienstnutzer wird gerade durch diese vereinbarte Berechnungsmethode benachteiligt"
    r.disadvantageFromTheCalculationForThisUser]

structure RateAdjustment where
  scope : Reference
  item : String
  actualReferenceValueUsed : String
  becomesEffective : Occurrence
  arisesFromAgreedReferenceRateAndMethod : Evidence := .unknown
  afterAgreementAtSharedMark : Evidence := .unknown
  deriving Repr

def RateAdjustment.immediateWithoutPriorNotice (a : RateAdjustment) (r : RateAgreement)
    (c : PaymentServiceAgreements.Context) (law calculationLaw : Application) : Guard := .all [
  r.definesAgreedReference c,
  .check "Wechsel- oder Zinsänderung betrifft exakt die vereinbarte Position"
    (a.scope == r.scope && a.item == r.item && !a.actualReferenceValueUsed.isEmpty),
  law.inStatutoryForm c ⟨'g',3,1⟩ a.item a.becomesEffective.atTime,
  a.becomesEffective.observed c.contract.asOf "Die konkrete Kurs- oder Zinsänderung liegt vor" [indexSource],
  ordered r.agreed a.becomesEffective a.afterAgreementAtSharedMark
     "Die Änderung ist nach der maßgeblichen Abrede eingetreten" indexSource,
  fact indexSource "Unmittelbare Wirksamkeit ohne vorherige Unterrichtung ist in diesem konkreten Rahmen vereinbart"
    r.immediateChangeWithoutPriorNoticeWasAgreed,
  match r.reference.id with
  | some id => .check "Tatsächlich verwendeter Referenzwert ist der im Rahmen vereinbarte Wert" (id == a.actualReferenceValueUsed)
  | none => gap indexSource "Bezeichneter Referenzwert aus der konkreten Rahmenabrede",
  fact indexSource "Änderung beruht genau auf dem vereinbarten Referenzwert und der dafür maßgeblichen Methode"
    a.arisesFromAgreedReferenceRateAndMethod,
  .deny (r.prohibitedCalculation c calculationLaw)]

end GermanLegalLean.BGB.PaymentFrameworkChange
