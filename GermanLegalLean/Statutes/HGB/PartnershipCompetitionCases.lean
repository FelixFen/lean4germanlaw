import GermanLegalLean.Statutes.HGB.PartnershipCompetition
import GermanLegalLean.Statutes.HGB.GeneralPartnershipCases

namespace GermanLegalLean.HGB.PartnershipCompetition
namespace Examples

def original := GeneralPartnership.Examples.ohg
def requiredName := "Mira Seifert"
def company : GeneralPartnership.Company := { original with partners := original.partners ++ [⟨requiredName,.yes⟩] }
def companyId := company.business.business.id
def member : PartnershipChallengeStanding.Membership :=
  ⟨"Elena Kern",companyId,.occurred ⟨date("2026-01-01"),0⟩,.absent⟩
def situation : Situation := ⟨company,member,[],.yes,.yes⟩
def left : Situation := { situation with member := { member with left := .occurred ⟨date("2026-02-28"),0⟩ } }
def nonMember : Situation := { situation with member := { member with holder := "Dritte Person" } }
def waived : Situation := { situation with statutoryRestrictionApplies := .no }
def contractOpen : Situation := { situation with statutoryRestrictionApplies := .unknown }
def deals : Trade := ⟨"Wettbewerbsgeschäft",.occurred ⟨date("2026-03-20"),600⟩,.yes⟩
def otherSector : Trade := { deals with withinCompanySector := .no }
def sectorOpen : Trade := { deals with withinCompanySector := .unknown }
def consent : Consent := ⟨"Franz Linden",deals.id,.occurred ⟨date("2026-03-10"),0⟩,.yes⟩
def agreedDeals : Situation := { situation with consentRecords := [consent,{ consent with partner := requiredName }] }
def incompleteConsent : Situation := { situation with consentRecords := [consent] }
def consentOpen : Situation := { incompleteConsent with consentsComplete := .unknown }
def lateConsent : Situation :=
  { situation with consentRecords := [consent,{ consent with partner := requiredName, given := .occurred ⟨date("2026-03-21"),0⟩ }] }

def existingId := "Beteiligung Handelshaus B"
def earlyKnowledge : KnowledgeAtFormation := ⟨"Franz Linden",existingId,.occurred ⟨date("2025-12-30"),0⟩⟩
def fullKnowledge : FormationConsent :=
  ⟨[member.holder,"Franz Linden",requiredName],.yes,.yes,[earlyKnowledge,{ earlyKnowledge with partner := requiredName }],.no⟩
def knownParticipation : Participation :=
  ⟨existingId,"Handelshaus B",deals.concluded,.occurred ⟨date("2025-11-01"),0⟩,.yes,.yes,.yes,.yes,fullKnowledge⟩
def newParticipation : Participation := { knownParticipation with originallyJoined := .occurred ⟨date("2026-02-01"),0⟩ }
def limitedParticipation : Participation := { knownParticipation with personallyLiableAtIssue := .no }
def unrelatedCompany : Participation := { newParticipation with sameKindOfCompany := .no }
def newLiability : Participation := { knownParticipation with personallyLiableAtFormation := .no }
def noKnowledge : Participation := { knownParticipation with formation := { fullKnowledge with knowledge := [earlyKnowledge] } }
def knowledgeOpen : Participation := { noKnowledge with formation := { noKnowledge.formation with historyComplete := .unknown } }
def abandoned : Participation := { knownParticipation with formation := { fullKnowledge with expresslyAgreedAbandonment := .yes } }
def changedStake : Participation := { knownParticipation with sameContinuingParticipation := .no }
def expresslyAllowed : Situation := { agreedDeals with consentRecords := agreedDeals.consentRecords.map fun c =>
    { c with activityId := existingId } }

set_option maxHeartbeats 650000

theorem trading_restriction_requires_same_sector_and_existing_membership :
    (deals.prohibited situation).established ∧ (otherSector.prohibited situation).established false ∧
    (deals.prohibited left).established false ∧ (deals.prohibited nonMember).established false ∧
    (deals.prohibited waived).established false ∧
    !((sectorOpen.prohibited situation).established || (sectorOpen.prohibited situation).established false) := by decide

theorem consent_is_specific_timely_and_from_each_other_partner :
    (deals.prohibited agreedDeals).established false ∧ (deals.prohibited incompleteConsent).established ∧
    (deals.prohibited lateConsent).established ∧
    !((deals.prohibited consentOpen).established || (deals.prohibited consentOpen).established false) ∧
    (newParticipation.prohibited agreedDeals).established ∧ (newParticipation.prohibited expresslyAllowed).established false := by decide

theorem personally_liable_positions_in_same_kind_of_company_are_covered :
    (newParticipation.prohibited situation).established ∧
    (limitedParticipation.prohibited situation).established false ∧
    (unrelatedCompany.prohibited situation).established false := by decide

theorem only_identical_known_personally_liable_stake_can_be_deemed_allowed :
    (knownParticipation.deemedConsent situation).established ∧ (knownParticipation.prohibited situation).established false ∧
    (noKnowledge.prohibited situation).established ∧ (abandoned.prohibited situation).established ∧
    (changedStake.prohibited situation).established ∧ (newLiability.prohibited situation).established ∧
    !((knowledgeOpen.prohibited situation).established || (knowledgeOpen.prohibited situation).established false) := by decide

private def row (id details : String) (s : Situation) (trade : Trade := deals)
    (participation : Participation := newParticipation) : BGB.PackageCase :=
  let check := s.company.assessment
  ⟨"hgb-partnership-competition-" ++ id,details,[
    check.finding tradingSource [tradingSource] "Das konkrete Geschäft im Handelszweig unterliegt dem Wettbewerbsverbot"
      (trade.prohibited s),
    check.finding participationSource [participationSource] "Die persönliche Beteiligung an der gleichartigen Gesellschaft ist untersagt"
      (participation.prohibited s),
    check.finding knownParticipationSource [knownParticipationSource] "Die Einwilligung in die konkrete bekannte Altbeteiligung gilt als erteilt"
      (participation.deemedConsent s)],check.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "same-sector" "Eine Gesellschafterin schließt ohne Einwilligung ein Geschäft im selben Handelszweig ab." situation,
  row "other-sector" "Das Geschäft liegt in einem anderen Handelszweig." situation (trade := otherSector),
  row "sector-open" "Die Zugehörigkeit des Geschäfts zum Handelszweig der Gesellschaft steht noch nicht fest." situation (trade := sectorOpen),
  row "exited" "Die betreffende Person ist vor dem Geschäft wirksam ausgeschieden." left,
  row "third-party" "Die handelnde Person war nie Gesellschafterin." nonMember,
  row "waived-by-agreement" "Eine wirksame Vertragsregelung stellt dieses Geschäft vom gesetzlichen Verbot frei." waived,
  row "agreement-open" "Die Anwendbarkeit des Wettbewerbsverbots ist wegen der vertraglichen Abrede ungeklärt." contractOpen,
  row "all-consents" "Alle Mitgesellschafter willigen wirksam in dieses Geschäft ein." agreedDeals,
  row "missing-consent" "Die Einwilligung eines Mitgesellschafters fehlt." incompleteConsent,
  row "late-consent" "Ein Mitgesellschafter erklärt sein Einverständnis erst am Folgetag." lateConsent,
  row "consent-history-open" "Es ist ungeklärt, ob der weitere Mitgesellschafter eingewilligt hat." consentOpen,
  row "new-personally-liable-participation" "Die Gesellschafterin tritt einer gleichartigen Gesellschaft als persönlich haftende Gesellschafterin bei." situation,
  row "limited-participation" "Die andere Beteiligung enthält keine persönliche Haftung." situation (participation := limitedParticipation),
  row "different-business" "Die andere Gesellschaft ist nicht gleichartig." situation (participation := unrelatedCompany),
  row "expressly-allowed-participation" "Alle Mitgesellschafter willigen in die konkret bezeichnete Beteiligung ein." expresslyAllowed,
  row "known-existing-participation" "Alle Gründungsgesellschafter wussten von derselben vorbestehenden persönlich haftenden Beteiligung und vereinbarten ihre Aufgabe nicht." situation (participation := knownParticipation),
  row "founder-did-not-know" "Ein ursprünglicher Mitgesellschafter kannte die persönlich haftende Beteiligung bei Eingehung der Gesellschaft nicht." situation (participation := noKnowledge),
  row "formation-knowledge-open" "Die Kenntnis eines Gründungsgesellschafters ist offen." situation (participation := knowledgeOpen),
  row "express-abandonment" "Die Fortsetzung der bekannten Beteiligung scheitert an der ausdrücklich vereinbarten Aufgabe." situation (participation := abandoned),
  row "different-stake" "Die bekannte frühere Beteiligung ist mit der nun geprüften Beteiligung nicht identisch." situation (participation := changedStake),
  row "change-to-personal-liability" "Bei Eingehung der Gesellschaft war die ursprüngliche Beteiligung noch haftungsbeschränkt." situation (participation := newLiability)
]

end Examples

def package : BGB.Package :=
  ⟨"partnership-competition","Geschäfte und Beteiligungen im Wettbewerb nach § 117 HGB",Examples.cases⟩

end GermanLegalLean.HGB.PartnershipCompetition
