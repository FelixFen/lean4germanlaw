import GermanLegalLean.Statutes.BGB.ContinuedCommunityCertificate
import GermanLegalLean.Statutes.BGB.ContinuedCommunitySettlementCases

namespace GermanLegalLean.BGB.ContinuedCommunityCertificateCases

open FamilySupport ContinuedCommunityCertificate
open ContinuedCommunitySettlementCases (survivor oldPool)

private def former := oldPool.review.death
def applied : CourtApplication := {
  continuation := oldPool
  purpose := .continuingAtReview
  application := "Zeugnisantrag B9"
  applicant := survivor
  court := "Zuständiges Nachlassgericht G7"
  probate := former.estateId
  atCourt := .known 450
  reviewedAt := 470
  ownContinuationLegallyExistedAtHistoricalReview := .yes
  competentProbateCourt := .yes
  filedBySurvivorOrProperRepresentativeForThisRight := .yes
  legallySufficientStatementsAndProofs := .yes}
private def beforeDeath : CourtApplication := {applied with atCourt := .known 400}
private def unrelatedPerson : CourtApplication := {applied with applicant := "Unbeteiligte Person N9"}
private def incomplete : CourtApplication := {applied with legallySufficientStatementsAndProofs := .unknown}
private def needsHistoricReview : CourtApplication := {applied with reviewedAt := former.assessedAt}
private def confirmsHistoricOrigin : CourtApplication := {needsHistoricReview with purpose := .historicallyContinued .yes}
private def order : IssueDecision := {
  application := applied.application
  court := applied.court
  proceeding := "Akte B9.01"
  order := "Erteilungsbeschluss Q5"
  decidedAt := .known 490
  relevantFactsDeterminedByProbateCourt := .yes
  againstExpressPartyWish := .no}
private def pendingFinality : IssueDecision := {order with
  againstExpressPartyWish := .yes
  decisionHasStayedUntilFinalityInOpposedCase := .yes}
private def finalizedOverObjection : IssueDecision := {pendingFinality with
  decisionLegallyFinal := .known 530
  partyNotification := .known 510
  properNotificationOfThisDecisionToTheParties := .yes}
def certificate : IssuedCertificate := ⟨applied,order,"Zeugnis T4",oldPool.continuedPool,survivor,.known 500,.yes⟩
private def despiteObjectionTooEarly : IssuedCertificate := {certificate with decision := finalizedOverObjection}
private def finalAfterObjection : IssuedCertificate := {despiteObjectionTooEarly with delivered := .known 535}
private def documentWrong : IssuedCertificate := {certificate with namedSurvivor := "Fälschlich ausgewiesener Inhaber K3"}
private def regular : CertificateStatus := ⟨certificate,.noWithdrawalProvedThrough 640 .yes⟩
private def missingOperabilityProof : CertificateStatus := {regular with invalidation := .noWithdrawalProvedThrough 640 .no}
private def laterWithdrawn : CertificateStatus := {regular with invalidation := .withdrawn (.known 600) .yes}
private def publiclyInvalid : CertificateStatus := {regular with invalidation := .publiclyInvalidated (.known 580) (.known 625) .yes}
private def formallyPresentAlthoughWrong : CertificateStatus := {regular with document := documentWrong}
private def mistakes : IncorrectCertificate := ⟨formallyPresentAlthoughWrong,.yes,.yes,"Urkundenbesitzer D7",
  survivor,"Spezifisch zum Rückgabeverlangen berechtigt E8",.yes,.yes⟩

private def disposition : CertifiedTransaction := {
  document := certificate.document
  actor := certificate.namedSurvivor
  other := "Außenstehende M2"
  object := "Zum Zeugnis gehörender Gegenstand R5"
  kind := .acquireAllocatedThing
  operatedAt := .known 535
  independentlyMeetsOtherRequirements := .yes
  concernsSameCertifiedMatrimonialPosition := .yes
  knewCertificateIncorrectWhenActed := .no
  knewCourtDemandedReturnWhenActed := .no}
private def paidDebt : CertifiedTransaction := {disposition with
  object := "Leistung auf die Forderung B5"
  kind := .performanceAddressedToNamedHolderOfThisClaim}
private def underWrongDocument : CertifiedTransaction := {disposition with actor := documentWrong.namedSurvivor}
private def reliesBeforeIssue : CertifiedTransaction := {disposition with operatedAt := .known 485}
private def reliesAfterWithdrawal : CertifiedTransaction := {disposition with operatedAt := .known 610}
private def understandsWrongness : CertifiedTransaction := {underWrongDocument with knewCertificateIncorrectWhenActed := .yes}
private def knowsRecall : CertifiedTransaction := {disposition with knewCourtDemandedReturnWhenActed := .yes}
private def scopeOpen : CertifiedTransaction := {disposition with concernsSameCertifiedMatrimonialPosition := .unknown}
private def stateAfterPublicationBeforeEnd : CertifiedTransaction := {disposition with operatedAt := .known 610}
private def stateAfterEffectiveInvalidation : CertifiedTransaction := {disposition with operatedAt := .known 630}
private def impossibleWithdrawal : CertificateStatus := {regular with invalidation := .withdrawn (.known 495) .yes}
private def impossiblePublication : CertificateStatus := {regular with
  invalidation := .publiclyInvalidated (.known 498) (.known 550) .yes}
private def sameMarkWithdrawal : CertificateStatus := {regular with invalidation := .withdrawn (.known 535) .yes}
private def sameMarkPublicExpiry : CertificateStatus := {regular with
  invalidation := .publiclyInvalidated (.known 505) (.known 535) .yes}
private def despitePrematureMark : IssueDecision := {finalizedOverObjection with partyNotification := .known 489}

private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def result (entries : List (Branch String)) (id : String) : Guard :=
  (entries.find? (fun entry => entry.id == id)).map (·.guard) |>.getD .bottom

set_option maxRecDepth 57000
set_option maxHeartbeats 230000000

theorem competent_probate_court_requires_a_bound_application_and_historic_continuation :
    applied.duty.established ∧ beforeDeath.duty.established false ∧ unrelatedPerson.duty.established false ∧
    openGuard incomplete.duty ∧ needsHistoricReview.duty.established false ∧ confirmsHistoricOrigin.duty.established :=
  by decide

theorem actual_issue_does_not_replace_material_authorization_or_finality_in_opposed_case :
    (order.authorizesIssue applied 500).established ∧ certificate.issued.established ∧
    openGuard (pendingFinality.authorizesIssue applied 500) ∧
    (finalizedOverObjection.authorizesIssue applied 500).established false ∧ despiteObjectionTooEarly.issued.established ∧
    (finalizedOverObjection.authorizesIssue applied 535).established ∧ finalAfterObjection.issued.established :=
  by decide

theorem opposed_decision_triggers_notice_duty_even_without_proven_notice_or_finality :
    (order.mustNotify applied 500).established false ∧ (pendingFinality.mustNotify applied 500).established ∧
    openGuard (pendingFinality.notified applied 500) ∧ (finalizedOverObjection.notified applied 520).established ∧
    (despitePrematureMark.notified applied 520).established false ∧
    (finalizedOverObjection.authorizesIssue applied 520).established false :=
  by decide

theorem public_reliance_and_mistaken_contents_are_reviewed_for_that_dealing_and_day :
    (disposition.protected regular).established ∧ (paidDebt.protected regular).established ∧
    (reliesBeforeIssue.protected regular).established false ∧
    (disposition.protected laterWithdrawn).established ∧ (reliesAfterWithdrawal.protected laterWithdrawn).established false ∧
    (stateAfterPublicationBeforeEnd.protected publiclyInvalid).established ∧
    (stateAfterEffectiveInvalidation.protected publiclyInvalid).established false ∧
    openGuard (disposition.protected missingOperabilityProof) ∧ openGuard (scopeOpen.protected regular) ∧
    (underWrongDocument.protected formallyPresentAlthoughWrong).established ∧
    (understandsWrongness.protected formallyPresentAlthoughWrong).established false ∧ (knowsRecall.protected regular).established false :=
  by decide

theorem invalidation_requires_a_previously_issued_document_and_a_proven_order_within_a_tick :
    (impossibleWithdrawal.revokedAt 535).gaps.any (·.evidence == .disputed) ∧
    (impossiblePublication.revokedAt 555).gaps.any (·.evidence == .disputed) ∧
    openGuard (disposition.protected impossibleWithdrawal) ∧
    openGuard (disposition.protected sameMarkWithdrawal) ∧ openGuard (disposition.protected sameMarkPublicExpiry) ∧
    ({disposition with revokedBeforeTransactionWithinSameTick := .no}.protected sameMarkWithdrawal).established ∧
    ({disposition with revokedBeforeTransactionWithinSameTick := .yes}.protected sameMarkWithdrawal).established false ∧
    ({disposition with revokedBeforeTransactionWithinSameTick := .yes}.protected sameMarkPublicExpiry).established false :=
  by decide

theorem incorrect_formal_document_has_independent_withdrawal_return_and_information :
    documentWrong.issued.established ∧ mistakes.incorrect.established ∧
    (result (mistakes.rules survivor) "unrichtiges-zeugnis-ist-einzuziehen").established ∧
    (result (mistakes.rules survivor) "auskunft-ueber-bestand-und-verbleib-des-gesamtguts").established ∧
    (result (mistakes.rules "Fremde Person") "auskunft-ueber-bestand-und-verbleib-des-gesamtguts").established false ∧
    (result (mistakes.rules mistakes.certifiablyEquivalentReturnClaimant) "berechtigte-person-kann-rueckgabe-an-nachlassgericht-verlangen").established ∧
    (result ({mistakes with status.invalidation := laterWithdrawn.invalidation}.rules survivor) "wirksam-eingezogenes-zeugnis-ist-kraftlos").established :=
  by decide

private def demo (id story : String) (branches : List (Branch String)) : PackageCase :=
  ⟨"FGZG-" ++ id,story,branches,some former.assessedAt,[],[]⟩

def cases : List PackageCase := [
  demo "ANTRAG-DES-UEBERLEBENDEN-BEIM-ZUSTAENDIGEN-GERICHT" "Der Überlebende beantragte das Zeugnis für die damals bestehende Fortsetzung. Das zuständige Gericht erließ und erteilte es. Die später eingetretene Beendigung ändert den historischen Antrag nicht."
    (applied.rules (some certificate)),
  demo "ANTRAG-ZU-FRUEH-ODER-DURCH-FREMDE-PERSON" "In einer Variante liegt der Antrag vor dem ursprünglichen Todesfall. In einer anderen Variante stellt ihn eine fremde Person."
    (beforeDeath.rules none ++ unrelatedPerson.rules none),
  demo "BEI-WIDERSPRUCH-ERTEILUNG-ERST-MIT-RECHTSKRAFT" "Ein Beteiligter widersprach dem Beschluss. Die zeitlich zu früh behauptete tatsächliche Erteilung wird von der zulässigen Erteilung nach Rechtskraft unterschieden."
    (applied.rules (some despiteObjectionTooEarly) ++ applied.rules (some finalAfterObjection)),
  demo "BEKANNTGABE-BEI-ENTGEGENSTEHENDEM-WILLEN" "Nach dem gerichtlichen Erlass besteht trotz offener Bekanntgabe oder Rechtskraft bereits die Bekanntgabepflicht. Die rechtzeitige spätere Bekanntgabe ersetzt die Rechtskraft nicht."
    (applied.rules (some {certificate with decision := pendingFinality}) ++
      applied.rules (some finalAfterObjection) ++ applied.rules (some {certificate with decision := despitePrematureMark})),
  demo "VERMUTUNG-UND-VERKEHRSSCHUTZ-GENAU-ZUM-VORGANG" "Die konkret erteilte Urkunde wird für einen Erwerb und eine konkrete Leistung auf eine Forderung im gesetzlichen Umfang berücksichtigt."
    [regular.presumption 535 .unknown,disposition.rule regular,paidDebt.rule regular,reliesBeforeIssue.rule regular],
  demo "EINZIEHUNG-AENDERT-SPAETEREN-VERKEHRSSCHUTZ" "Ein früherer Erwerb liegt vor bestätigter Einziehung. Eine andere Handlung ist erst nach der Einziehung erfolgt."
    [disposition.rule laterWithdrawn,reliesAfterWithdrawal.rule laterWithdrawn],
  demo "VEROEFFENTLICHUNG-UND-MONATSFRIST-GETRENNT" "Der Beschluss über die Kraftlosigkeit wird veröffentlicht. Das belegte gesetzliche Fristende folgt erst später."
    [stateAfterPublicationBeforeEnd.rule publiclyInvalid,stateAfterEffectiveInvalidation.rule publiclyInvalid],
  demo "EINZIEHUNG-VOR-ERTEILUNG-ODER-GLEICHZEITIG-ZUM-ERWERB" "Einziehung oder Veröffentlichung vor Erteilung widersprechen der bestätigten Urkundenakte. Bei derselben Marke wie der Erwerb ist genauer zu prüfen, ob die Urkunde schon kraftlos war."
    [disposition.rule impossibleWithdrawal,({disposition with operatedAt := .known 555}).rule impossiblePublication,
      disposition.rule sameMarkWithdrawal,disposition.rule sameMarkPublicExpiry,
      ({disposition with revokedBeforeTransactionWithinSameTick := .no}).rule sameMarkWithdrawal,
      ({disposition with revokedBeforeTransactionWithinSameTick := .yes}).rule sameMarkWithdrawal],
  demo "UNRICHTIGE-URKUNDE-VERMUTUNG-EINZIEHUNG-HERAUSGABE" "Das Zeugnis bezeichnet einen materiell falschen Inhaber. Der tatsächliche Erteilungsakt und die entsprechenden Rückgabe- und Auskunftsfolgen werden gesondert festgestellt."
    (mistakes.rules survivor ++ [underWrongDocument.rule formallyPresentAlthoughWrong,understandsWrongness.rule formallyPresentAlthoughWrong]),
  demo "DRITTER-KENNT-RUECKGABEVERLANGEN-ODER-UMFANG-OFFEN" "In einer Variante weiß der Dritte vom Rückgabeverlangen des Gerichts. In der anderen ist die sachliche Reichweite des Zeugnisses für das konkrete Geschäft unklar."
    [knowsRecall.rule regular,scopeOpen.rule regular]]

def package : Package :=
  ⟨"continued-community-certificate","Nachlassgerichtliches Zeugnis über die Fortsetzung der Gütergemeinschaft (§ 1507 BGB)",cases⟩

end GermanLegalLean.BGB.ContinuedCommunityCertificateCases
