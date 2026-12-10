import GermanLegalLean.Statutes.HGB.CommercialRetention
import GermanLegalLean.Statutes.HGB.CommercialTransactionCases

namespace GermanLegalLean.HGB.CommercialRetention
namespace Examples

def base : Review :=
  ⟨CommercialTransaction.Examples.deal,CommercialTransaction.Examples.merchant,
    CommercialTransaction.Examples.secondMerchant,"Kaufpreis 23","Maschine 12",.yes,.movable,.yes,
    .occurred ⟨date("2026-03-16"),0⟩,.yes,.yes,.ordinary .yes,.debtor,.no,.no,.no,.notProvided⟩

def dueOpen : Review := { base with claimDueAndOwed := .disputed }
def notDue : Review := { base with claimDueAndOwed := .no }
def retainedSecurity : Review := { base with objectKind := .security, item := "Verpfändbares Wertpapier 12" }
def oneSidedClaim : Review := { base with debtor := CommercialTransaction.Examples.customer }
def withoutConsent : Review := { base with possessionWithDebtorsWill := .no }
def unrelatedPossession : Review := { base with possessionFromCommercialDeal := .no }
def possessionLost : Review := { base with possession := .lost }
def billOfLading : Review := { base with possession := .billOfLading .yes }
def consignmentNote : Review := { base with possession := .consignmentNote .yes }
def warehouseReceipt : Review := { base with possession := .warehouseReceipt .yes }
def documentOpen : Review := { base with possession := .warehouseReceipt .unknown }
def foreignTitle : Review := { base with ownership := .other }
def retransferFromDebtor : Review := { base with ownership := .creditorFromDebtor, creditorOwesRetransfer := .yes }
def retransferFromThird : Review := { retransferFromDebtor with ownership := .creditorFromThirdForDebtor }
def noRetransfer : Review := { retransferFromDebtor with creditorOwesRetransfer := .no }
def retransferOpen : Review := { retransferFromThird with creditorOwesRetransfer := .unknown }
def conflictingInstruction : Review := { base with conflictingTimelyInstruction := .yes }
def conflictingObligation : Review := { base with conflictingAssumedObligation := .yes }
def conflictOpen : Review := { base with conflictingTimelyInstruction := .unknown }
def deposit : Review := { base with security := .other .yes }
def insufficient : Review := { base with security := .other .no }
def surety : Review := { base with security := .surety }
def securityOpen : Review := { base with security := .unresolved }

def boundThird : ThirdParty := ⟨"Erwerber D",.yes⟩
def freeThird : ThirdParty := { boundThird with debtorDefencesOpposable := .no }
def thirdOpen : ThirdParty := { boundThird with debtorDefencesOpposable := .unknown }

set_option maxHeartbeats 900000

theorem due_bilateral_claim_and_voluntary_commercial_possession_are_required :
    base.retentionRight.established ∧ retainedSecurity.retentionRight.established ∧
    notDue.retentionRight.established false ∧
    oneSidedClaim.retentionRight.established false ∧ withoutConsent.retentionRight.established false ∧
    unrelatedPossession.retentionRight.established false ∧ possessionLost.retentionRight.established false ∧
    !(dueOpen.retentionRight.established || dueOpen.retentionRight.established false) := by decide

theorem documents_preserve_control_and_retransfer_can_replace_debtor_ownership :
    billOfLading.retainsViaDocument.established ∧ consignmentNote.retainsViaDocument.established ∧
    warehouseReceipt.retainsViaDocument.established ∧ base.retainsViaDocument.established false ∧
    !(documentOpen.retainsViaDocument.established || documentOpen.retainsViaDocument.established false) ∧
    retransferFromDebtor.retainsPendingRetransfer.established ∧ retransferFromThird.retainsPendingRetransfer.established ∧
    noRetransfer.retentionRight.established false ∧ foreignTitle.retentionRight.established false ∧
    !(retransferOpen.retainsPendingRetransfer.established || retransferOpen.retainsPendingRetransfer.established false) := by decide

theorem effect_against_third_party_follows_opposable_defences :
    (base.effectiveAgainstThird boundThird).established ∧
    (base.effectiveAgainstThird freeThird).established false ∧
    !((base.effectiveAgainstThird thirdOpen).established ||
      (base.effectiveAgainstThird thirdOpen).established false) := by decide

theorem instructions_and_assumed_obligations_can_exclude_retention :
    conflictingInstruction.conflictDefeatsRetention.established ∧
    conflictingObligation.conflictDefeatsRetention.established ∧
    conflictingInstruction.retentionRight.established false ∧ conflictingObligation.retentionRight.established false ∧
    base.conflictDefeatsRetention.established false ∧
    !(conflictOpen.conflictDefeatsRetention.established || conflictOpen.conflictDefeatsRetention.established false) := by decide

theorem suitable_security_averts_exercise_but_surety_does_not :
    deposit.retentionRight.established ∧ deposit.securityAvertsExercise.established ∧
    deposit.mayExercise.established false ∧ insufficient.mayExercise.established ∧
    surety.mayExercise.established ∧ surety.suretyExcluded.established ∧
    surety.securityAvertsExercise.established false ∧ deposit.suretyExcluded.established false ∧
    !(securityOpen.securityAvertsExercise.established || securityOpen.securityAvertsExercise.established false) ∧
    !(securityOpen.suretyExcluded.established || securityOpen.suretyExcluded.established false) := by decide

private def row (id details : String) (r : Review) (third : ThirdParty := boundThird) : BGB.PackageCase :=
  let check := r.receivableDeal.assessment
  ⟨"hgb-commercial-retention-" ++ id, details, [
    check.finding basicSource [basicSource] "Das kaufmännische Zurückbehaltungsrecht besteht" r.retentionRight,
    check.finding documentSource [documentSource] "Das Retentionsrecht beruht auf fortbestehender Verfügung mittels Traditionspapier"
      r.retainsViaDocument,
    check.finding retransferSource [retransferSource] "Das Retentionsrecht besteht trotz Eigentums des rückübertragungspflichtigen Gläubigers"
      r.retainsPendingRetransfer,
    check.finding thirdPartySource [thirdPartySource] "Das Zurückbehaltungsrecht wirkt gegenüber dem bezeichneten Dritten"
      (r.effectiveAgainstThird third),
    check.finding instructionSource [instructionSource] "Eine Anweisung oder übernommene Verpflichtung schließt die Zurückbehaltung aus"
      r.conflictDefeatsRetention,
    check.finding securitySource [securitySource] "Eine taugliche Sicherheitsleistung wendet die Ausübung des Zurückbehaltungsrechts ab"
      r.securityAvertsExercise,
    check.finding suretySource [suretySource] "Die angebotene Sicherheitsleistung durch Bürgen ist ausgeschlossen" r.suretyExcluded,
    check.finding "exercise" [basicSource,securitySource,suretySource] "Das Zurückbehaltungsrecht darf ausgeübt werden" r.mayExercise
    ], check.asOf.tick?, [], []⟩

def cases : List BGB.PackageCase := [
  row "due-bilateral-claim" "Die fällige Forderung stammt aus einem beiderseitigen Handelsgeschäft. Der Gläubiger besitzt die Sache mit Willen des Schuldners." base,
  row "claim-not-due" "Die Forderung ist noch nicht fällig." notDue,
  row "claim-due-open" "Die Fälligkeit der Forderung ist streitig." dueOpen,
  row "retained-security" "Der Gläubiger besitzt mit Willen des Schuldners ein verpfändbares Wertpapier." retainedSecurity,
  row "one-sided-claim" "Nur der Gläubiger ist Kaufmann und schloss das Geschäft im Betrieb." oneSidedClaim,
  row "possession-without-consent" "Die Sache gelangte ohne den Willen des Schuldners in den Besitz des Gläubigers." withoutConsent,
  row "non-commercial-receipt" "Der Besitzerwerb geht nicht auf ein Handelsgeschäft zurück." unrelatedPossession,
  row "possession-lost" "Der Gläubiger hat Besitz und Verfügungsmacht über den Gegenstand verloren." possessionLost,
  row "bill-of-lading" "Der Gläubiger kann mittels des Konnossements weiterhin über die Sache verfügen." billOfLading,
  row "consignment-note" "Der Gläubiger kann mittels Ladescheins weiterhin über die Sache verfügen." consignmentNote,
  row "warehouse-receipt" "Der Gläubiger kann mittels Lagerscheins weiterhin verfügen." warehouseReceipt,
  row "document-control-open" "Ob der Lagerschein dem Gläubiger die Verfügung ermöglicht, ist ungeklärt." documentOpen,
  row "foreign-ownership" "Die Sache gehört einem Dritten und es besteht keine Rückübertragungspflicht des Gläubigers." foreignTitle,
  row "retransfer-after-debtor" "Der Schuldner hat dem Gläubiger das Eigentum mit Rückübertragungspflicht verschafft." retransferFromDebtor,
  row "retransfer-after-third" "Ein Dritter hat dem Gläubiger das Eigentum für den Schuldner übertragen. Der Gläubiger muss es zurückübertragen." retransferFromThird,
  row "no-retransfer-duty" "Der Gläubiger erwarb das Eigentum ohne Rückübertragungspflicht." noRetransfer,
  row "retransfer-duty-open" "Ob der Gläubiger das Eigentum zurückübertragen muss, steht noch nicht fest." retransferOpen,
  row "bound-third" "Der Dritte muss die Einwendungen gegen den Herausgabeanspruch des Schuldners gegen sich gelten lassen." base boundThird,
  row "free-third" "Die Einwendungen gegen den Herausgabeanspruch des Schuldners greifen gegenüber dem Dritten nicht." base freeThird,
  row "third-defences-open" "Die Einwendbarkeit gegenüber dem Dritten bleibt offen." base thirdOpen,
  row "timely-instruction" "Das Zurückbehalten widerspricht einer vor der Übergabe erteilten Anweisung des Schuldners." conflictingInstruction,
  row "assumed-obligation" "Das Zurückbehalten widerspricht einer vom Gläubiger übernommenen Verpflichtung." conflictingObligation,
  row "conflict-open" "Ob eine rechtzeitige Anweisung der Zurückbehaltung widerspricht, ist ungeklärt." conflictOpen,
  row "suitable-deposit" "Der Schuldner hat eine taugliche Sicherheit für die bezeichnete Forderung hinterlegt." deposit,
  row "insufficient-security" "Die geleistete Sicherheit reicht für diese Forderung nicht aus." insufficient,
  row "surety-only" "Der Schuldner möchte die Ausübung durch einen Bürgen abwenden." surety,
  row "security-form-open" "Die rechtliche Art der angebotenen Sicherheitsleistung ist ungeklärt." securityOpen
]

end Examples

def package : BGB.Package := ⟨"commercial-retention", "Kaufmännisches Zurückbehaltungsrecht nach § 369 HGB", Examples.cases⟩

end GermanLegalLean.HGB.CommercialRetention
