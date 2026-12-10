import GermanLegalLean.Statutes.HGB.CommercialTransaction

namespace GermanLegalLean.HGB.CommercialAgencyOffer

open BGB.AvoidanceGrounds (Moment Observation)

abbrev relationshipSource := "hgb.362.1.1.reply-to-established-business-contact"
abbrev silenceSource := "hgb.362.1.1.silence-counts-as-acceptance"
abbrev solicitationSource := "hgb.362.1.2.prior-proposal-to-act"
abbrev custodySource := "hgb.362.2.1.preserve-sent-goods"
abbrev expensesSource := "hgb.362.2.1.applicant-bears-preservation-expenses"

structure Solicitation where
  applicant : String
  merchant : String
  businessService : String
  conveyed : Observation
  specificWillingnessToAct : Evidence
  deriving Repr

inductive PriorSolicitation where
  | documented (solicitation : Solicitation)
  | absent | unresolved | disputed
  deriving Repr

structure Offer where
  assessment : CompanyRegister.Assessment
  id : String
  applicant : String
  recipient : CommercialTransaction.Party
  businessService : String
  arrived : Observation
  qualifyingOffer : Evidence
  operatingBusinessInvolvesSuchAgency : Evidence
  businessRelationship : Evidence
  priorSolicitation : PriorSolicitation
  deriving Repr

def Offer.scope (o : Offer) (source : String) : Guard := .all [
  o.assessment.scope source,
  .check "Antrag, Antragsteller, Empfänger und besorgtes Geschäft sind bestimmt"
    (!o.id.isEmpty && !o.applicant.isEmpty && !o.recipient.id.isEmpty &&
      o.applicant != o.recipient.id && !o.businessService.isEmpty),
  o.arrived.seen o.assessment.asOf "Der Antrag ist dem Kaufmann zugegangen" [source],
  match o.arrived.when? with
  | some time => o.recipient.merchantAt time source
  | none => .fact "Kaufmannseigenschaft bei Zugang bleibt ungeklärt" .unknown [source],
  .fact "Ein wirksamer Antrag über die Besorgung von Geschäften für andere liegt vor"
    o.qualifyingOffer [source]]

def Offer.relationshipRoute (o : Offer) : Guard := .all [
  o.scope relationshipSource,
  .fact "Der Gewerbebetrieb bringt die Besorgung solcher Geschäfte für andere mit sich"
    o.operatingBusinessInvolvesSuchAgency [relationshipSource],
  .fact "Der Kaufmann steht mit dem Antragsteller in einer Geschäftsverbindung"
    o.businessRelationship [relationshipSource]]

def Offer.solicitationRoute (o : Offer) : Guard := .all [
  o.scope solicitationSource,
  match o.priorSolicitation with
  | .absent => .bottom
  | .unresolved => .fact "Ein vorheriges Erbieten ist ungeklärt" .unknown [solicitationSource]
  | .disputed => .fact "Ein vorheriges Erbieten ist streitig" .disputed [solicitationSource]
  | .documented previous => .all [
    .check "Das Erbieten betrifft denselben Kaufmann, Antragsteller und dieselbe Art von Geschäften"
      (previous.applicant == o.applicant && previous.merchant == o.recipient.id &&
        previous.businessService == o.businessService),
    .fact "Der Kaufmann hat sich diesem Antragsteller zur Geschäftsbesorgung erboten"
      previous.specificWillingnessToAct [solicitationSource],
    match o.arrived.when? with
    | some received => previous.conveyed.seen received
        "Das Erbieten war dem Antragsteller bei Zugang des Antrags bereits zugegangen" [solicitationSource]
    | none => .fact "Zeitverhältnis zwischen Erbieten und Antrag ist ungeklärt" .unknown [solicitationSource]]]

def Offer.replyRequired (o : Offer) : Guard := .any [o.relationshipRoute, o.solicitationRoute]

inductive Reply where
  | absent | unresolved | disputed
  | conveyed (offerId : String) (recipient : String) (answered : Observation)
      (qualifiesAsReply : Evidence) (withoutCulpableDelay : Evidence)
  deriving Repr

def Offer.timelyReply (o : Offer) (reply : Reply) : Guard :=
  match reply with
  | .absent => .bottom
  | .unresolved => .fact "Eine Antwort ist nicht festgestellt" .unknown [silenceSource]
  | .disputed => .fact "Eine Antwort ist streitig" .disputed [silenceSource]
  | .conveyed offerId recipient answered qualifiesAsReply withoutCulpableDelay => .all [
    .check "Die Antwort gilt diesem Antrag und seinem Antragsteller"
      (offerId == o.id && recipient == o.applicant),
    answered.seen o.assessment.asOf "Der Kaufmann hat die Antwort an den Antragsteller abgegeben" [silenceSource],
    match o.arrived.when?, answered.when? with
    | some offerTime, some responseTime =>
      .check "Die Antwort wurde frühestens bei Zugang des Antrags übermittelt"
        (offerTime.noLaterThan responseTime)
    | _, _ => .fact "Zeitverhältnis zwischen Antrag und Antwort ist ungeklärt" .unknown [silenceSource],
    .fact "Die Mitteilung gilt als Antwort auf den Antrag" qualifiesAsReply [silenceSource],
    .fact "Der Kaufmann hat ohne schuldhaftes Zögern geantwortet" withoutCulpableDelay [silenceSource]]

def Offer.acceptedBySilence (o : Offer) (reply : Reply) (reasonableResponseTimePassed : Evidence) : Guard :=
  .all [o.replyRequired,
    .fact "Die Zeit für eine unverzügliche Antwort ist beim Prüfzeitpunkt verstrichen"
      reasonableResponseTimePassed [silenceSource],
    .deny (o.timelyReply reply)]

structure PreservationMeasure where
  offerId : String
  sentBy : String
  goods : String
  sentWithOffer : Evidence
  temporarilyPreventsDamage : Evidence
  withoutDisadvantage : Evidence
  expenseCents : Option Nat
  coveredCents : Option Nat
  deriving Repr

def PreservationMeasure.costsCovered (m : PreservationMeasure) : Guard :=
  match m.expenseCents, m.coveredCents with
  | some 0, _ => .top
  | some due, some cover => .check "Die Deckung reicht für die einzelne Schutzmaßnahme aus" (due <= cover)
  | _, _ => .fact "Kosten oder Kostendeckung der Schutzmaßnahme sind ungeklärt" .unknown [custodySource]

def Offer.preservationRequired (o : Offer) (m : PreservationMeasure) : Guard := .all [
  o.replyRequired,
  .check "Die Waren gehören zum geprüften Antrag desselben Antragstellers"
    (m.offerId == o.id && m.sentBy == o.applicant && !m.goods.isEmpty),
  .fact "Der Antragsteller hat die bezeichneten Waren mitgesendet" m.sentWithOffer [custodySource],
  .fact "Die bezeichnete vorläufige Maßnahme schützt die Waren vor Schaden"
    m.temporarilyPreventsDamage [custodySource],
  .fact "Die vorläufige Schutzmaßnahme kann ohne Nachteil für den Kaufmann erfolgen"
    m.withoutDisadvantage [custodySource],
  m.costsCovered]

def Offer.applicantBearsPreservationCosts (o : Offer) (m : PreservationMeasure) : Guard := .all [
  o.preservationRequired m,
  match m.expenseCents with
  | some due => .check "Für die gebotene Maßnahme fallen Kosten an" (0 < due)
  | none => .fact "Ob für die Maßnahme Kosten anfallen, ist ungeklärt" .unknown [expensesSource]]

end GermanLegalLean.HGB.CommercialAgencyOffer
