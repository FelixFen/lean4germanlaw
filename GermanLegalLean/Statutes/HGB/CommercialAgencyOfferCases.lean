import GermanLegalLean.Statutes.HGB.CommercialAgencyOffer
import GermanLegalLean.Statutes.HGB.CommercialTransactionCases

namespace GermanLegalLean.HGB.CommercialAgencyOffer
namespace Examples

open BGB.AvoidanceGrounds (Moment)
open CommercialTransaction.Examples (assessment merchant customer)

def received : Moment := ⟨date("2026-03-10"),4⟩
def relationship : Offer :=
  ⟨assessment,"Antrag A",customer.id,merchant,"Verkauf im eigenen Namen für fremde Rechnung",
    .occurred received,.yes,.yes,.yes,.absent⟩
def solicitation : Solicitation :=
  ⟨relationship.applicant,merchant.id,relationship.businessService,.occurred ⟨date("2026-03-08"),4⟩,.yes⟩
def unrelated : Offer := { relationship with businessRelationship := .no }
def invited : Offer := { unrelated with priorSolicitation := .documented solicitation }
def wrongApplicant : Offer := { invited with
  priorSolicitation := .documented { solicitation with applicant := "Unbeteiligte Person" } }
def wrongService : Offer := { invited with
  priorSolicitation := .documented { solicitation with businessService := "Andere Tätigkeit" } }
def solicitationLate : Offer := { invited with
  priorSolicitation := .documented { solicitation with conveyed := .occurred ⟨date("2026-03-11"),4⟩ } }
def solicitationUnknown : Offer := { unrelated with priorSolicitation := .unresolved }
def wrongBusiness : Offer := { relationship with operatingBusinessInvolvesSuchAgency := .no }
def connectionDisputed : Offer := { relationship with businessRelationship := .disputed }
def wrongRecipient : Offer := { relationship with applicant := merchant.id, recipient := customer }
def accessUnknown : Offer := { relationship with arrived := .unknown }
def noQualifyingOffer : Offer := { relationship with qualifyingOffer := .no }

def timelyRefusal : Reply :=
  .conveyed relationship.id relationship.applicant (.occurred ⟨date("2026-03-10"),9⟩) .yes .yes
def lateRefusal : Reply :=
  .conveyed relationship.id relationship.applicant (.occurred ⟨date("2026-04-04"),9⟩) .yes .no
def anotherOffer : Reply :=
  .conveyed "Antrag B" relationship.applicant (.occurred ⟨date("2026-03-10"),9⟩) .yes .yes
def promptInterimReply : Reply :=
  .conveyed relationship.id relationship.applicant (.occurred ⟨date("2026-03-10"),10⟩) .yes .yes

def preservation : PreservationMeasure :=
  ⟨relationship.id,relationship.applicant,"Güterpaket A",.yes,.yes,.yes,some 800,some 800⟩
def insufficientCover : PreservationMeasure := { preservation with coveredCents := some 799 }
def unfunded : PreservationMeasure := { preservation with coveredCents := some 0 }
def coverUnknown : PreservationMeasure := { preservation with coveredCents := none }
def freePreservation : PreservationMeasure := { preservation with expenseCents := some 0, coveredCents := none }
def detrimental : PreservationMeasure := { preservation with withoutDisadvantage := .no }
def damageRiskDisputed : PreservationMeasure := { preservation with temporarilyPreventsDamage := .disputed }
def notSentTogether : PreservationMeasure := { preservation with sentWithOffer := .no }
def goodsFromOtherOffer : PreservationMeasure := { preservation with offerId := "Antrag B" }

set_option maxHeartbeats 600000

theorem established_business_contact_requires_commercial_recipient_and_a_qualifying_offer :
    relationship.relationshipRoute.established ∧ wrongBusiness.relationshipRoute.established false ∧
    unrelated.relationshipRoute.established false ∧ wrongRecipient.relationshipRoute.established false ∧
    noQualifyingOffer.relationshipRoute.established false ∧
    !(connectionDisputed.relationshipRoute.established || connectionDisputed.relationshipRoute.established false) ∧
    !(accessUnknown.relationshipRoute.established || accessUnknown.relationshipRoute.established false) := by decide

theorem directed_solicitation_can_trigger_reply_without_existing_business_contact :
    invited.solicitationRoute.established ∧ invited.replyRequired.established ∧
    (invited.acceptedBySilence .absent .yes).established ∧
    wrongApplicant.solicitationRoute.established false ∧ wrongService.solicitationRoute.established false ∧
    solicitationLate.solicitationRoute.established false ∧
    !(solicitationUnknown.solicitationRoute.established || solicitationUnknown.solicitationRoute.established false) := by decide

theorem silence_counts_only_after_time_to_answer_and_without_a_timely_response_to_that_offer :
    (relationship.acceptedBySilence .absent .yes).established ∧
    (relationship.acceptedBySilence lateRefusal .yes).established ∧
    (relationship.acceptedBySilence anotherOffer .yes).established ∧
    (relationship.acceptedBySilence timelyRefusal .yes).established false ∧
    (relationship.acceptedBySilence promptInterimReply .yes).established false ∧
    (relationship.acceptedBySilence .absent .no).established false ∧
    !((relationship.acceptedBySilence .disputed .yes).established ||
      (relationship.acceptedBySilence .disputed .yes).established false) := by decide

theorem protective_duty_can_survive_refusal_and_requires_cover_and_lack_of_disadvantage :
    (relationship.acceptedBySilence timelyRefusal .yes).established false ∧
    (relationship.preservationRequired preservation).established ∧
    (relationship.preservationRequired freePreservation).established ∧
    (relationship.preservationRequired insufficientCover).established false ∧
    (relationship.preservationRequired unfunded).established false ∧
    (relationship.preservationRequired detrimental).established false ∧
    (relationship.preservationRequired notSentTogether).established false ∧
    (relationship.preservationRequired goodsFromOtherOffer).established false ∧
    !((relationship.preservationRequired damageRiskDisputed).established ||
      (relationship.preservationRequired damageRiskDisputed).established false) := by decide

theorem applicant_bears_only_incurred_costs_of_the_required_measure :
    (relationship.applicantBearsPreservationCosts preservation).established ∧
    (relationship.applicantBearsPreservationCosts freePreservation).established false ∧
    (relationship.applicantBearsPreservationCosts insufficientCover).established false ∧
    !((relationship.applicantBearsPreservationCosts coverUnknown).established ||
      (relationship.applicantBearsPreservationCosts coverUnknown).established false) := by decide

private def row (id details : String) (o : Offer) (reply : Reply := .absent)
    (timeElapsed : Evidence := .yes) (m : PreservationMeasure := preservation) : BGB.PackageCase :=
  let a := o.assessment
  ⟨"hgb-commercial-agency-offer-" ++ id,details,[
    a.finding relationshipSource [relationshipSource] "Die Pflicht zur unverzüglichen Antwort folgt aus der Geschäftsverbindung"
      o.relationshipRoute,
    a.finding silenceSource [silenceSource] "Das Schweigen gilt als Annahme des Antrags"
      (o.acceptedBySilence reply timeElapsed),
    a.finding solicitationSource [solicitationSource] "Das vorherige Erbieten löst dieselbe Antwortregel aus"
      o.solicitationRoute,
    a.finding custodySource [custodySource] "Der Kaufmann muss die mitgesendeten Waren durch die bezeichnete Maßnahme einstweilen schützen"
      (o.preservationRequired m),
    a.finding expensesSource [expensesSource] "Der Antragsteller trägt die Kosten der gebotenen vorläufigen Schutzmaßnahme"
      (o.applicantBearsPreservationCosts m)],a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "existing-contact" "Ein nichtkaufmännischer Antragsteller bittet seinen langjährigen Kommissionär um eine weitere Geschäftsbesorgung." relationship,
  row "wrong-line-of-business" "Die Geschäfte dieser Art gehören nachweislich nicht zum Gewerbebetrieb des Kaufmanns." wrongBusiness,
  row "no-business-connection" "Der Kaufmann hat erstmals mit dem Antragsteller zu tun und hat sich ihm gegenüber nicht erboten." unrelated,
  row "specific-invitation" "Der Kaufmann hat sich diesem Antragsteller für dieses Geschäft erboten. Eine frühere Geschäftsverbindung besteht nicht." invited,
  row "different-addressee" "Die Einladung zur Antragstellung richtete sich an einen Dritten." wrongApplicant,
  row "different-service" "Das Erbieten des Kaufmanns erfasste eine andere Geschäftsbesorgung." wrongService,
  row "later-invitation" "Die Einladung zur Antragstellung erfolgte erst nach Zugang des Antrags." solicitationLate,
  row "invitation-open" "Ob ein konkretes Erbieten vorlag, bleibt ungeklärt." solicitationUnknown,
  row "not-a-merchant" "Der Empfänger des Antrags ist zur maßgeblichen Zeit kein Kaufmann." wrongRecipient,
  row "no-valid-offer" "Die Anfrage ist nachweislich kein wirksamer Antrag zur Geschäftsbesorgung." noQualifyingOffer,
  row "contact-disputed" "Die Parteien streiten über das Bestehen einer Geschäftsverbindung." connectionDisputed,
  row "access-open" "Der Zugang des Geschäftsbesorgungsantrags ist nicht festgestellt." accessUnknown,
  row "timely-refusal" "Der Kaufmann lehnt unverzüglich ab. Die gesicherte vorläufige Schutzmaßnahme bleibt möglich." relationship timelyRefusal,
  row "late-refusal" "Der Kaufmann verweigert die Besorgung erst nach schuldhaftem Zögern." relationship lateRefusal,
  row "answer-to-separate-offer" "Die unverzügliche Antwort betrifft einen anderen Antrag. Zum geprüften Antrag gab es keine weitere Antwort." relationship anotherOffer,
  row "timely-interim-reply" "Eine unverzügliche, als Antwort einzuordnende Mitteilung hält die Verhandlungen offen." relationship promptInterimReply,
  row "time-not-elapsed" "Die Zeit, in der unverzüglich geantwortet werden kann, ist noch nicht verstrichen." relationship .absent .no,
  row "reply-disputed" "Die Parteien streiten, ob rechtzeitig geantwortet wurde." relationship .disputed,
  row "partly-unfunded" "Die Deckung reicht für die im Fall geprüfte einzelne Maßnahme um einen Cent nicht aus." relationship timelyRefusal .yes insufficientCover,
  row "no-coverage" "Für die entgeltliche vorläufige Schutzmaßnahme ist keine Deckung vorhanden." relationship timelyRefusal .yes unfunded,
  row "cost-free-care" "Ohne Nachteil kann der Kaufmann die Ware vorläufig kostenlos schützen." relationship timelyRefusal .yes freePreservation,
  row "disadvantage" "Die vorläufige Maßnahme wäre trotz Kostendeckung mit einem Nachteil verbunden." relationship timelyRefusal .yes detrimental,
  row "no-co-shipment" "Der Antragsteller hat die Ware nicht mit dem Antrag gesendet." relationship timelyRefusal .yes notSentTogether,
  row "shipment-for-other-offer" "Die bezeichneten Waren wurden mit einem anderen Antrag gesendet." relationship timelyRefusal .yes goodsFromOtherOffer,
  row "coverage-open" "Die Parteien können die Deckung der Schutzkosten noch nicht klären." relationship timelyRefusal .yes coverUnknown,
  row "protection-disputed" "Ob die Schutzmaßnahme den drohenden Schaden abwenden kann, ist streitig." relationship timelyRefusal .yes damageRiskDisputed
]

end Examples

def package : BGB.Package :=
  ⟨"commercial-agency-offer","Antwort, Annahmefiktion und Warenschutz bei Geschäftsbesorgungsanträgen nach § 362 HGB",Examples.cases⟩

end GermanLegalLean.HGB.CommercialAgencyOffer
