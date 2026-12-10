import GermanLegalLean.Statutes.HGB.WarehouseReceiptEffect
import GermanLegalLean.Statutes.HGB.WarehouseReceiptIssueCases

namespace GermanLegalLean.HGB.WarehouseReceiptEffect
namespace Examples

def receipt : Receipt := ⟨WarehouseReceiptIssue.Examples.issue,WarehouseReceiptIssue.Examples.handwritten⟩
def exterior : Description := ⟨.externalCondition,.yes,.no,.no⟩
def verifiedWeight : Description := ⟨.grossWeight,.yes,.yes,.yes⟩
def unchecked : Description := { verifiedWeight with verificationByKeeper := .no }
def resultMissing : Description := { verifiedWeight with resultOfVerificationRecorded := .no }
def checkDisputed : Description := { verifiedWeight with verificationByKeeper := .disputed }
def firstEvent : BGB.AvoidanceGrounds.Observation := .occurred ⟨date("2026-06-02"),7250⟩
def transferredEvent : BGB.AvoidanceGrounds.Observation := .occurred ⟨date("2026-06-10"),0⟩
def first : EvidentialProtection := ⟨receipt,exterior,.firstIssue "Anna" firstEvent,"Anna",.no,.no⟩
def successor : EvidentialProtection :=
  { first with acquisition := .laterTransfer "Anna" transferredEvent .yes, taker := "Boris" }
def aware : EvidentialProtection := { first with awareAtAcquisition := .yes }
def negligence : EvidentialProtection := { successor with grosslyNegligentlyUnawareAtAcquisition := .yes }
def knowledgeOpen : EvidentialProtection := { first with awareAtAcquisition := .unknown }
def fakeTransfer : EvidentialProtection := { successor with acquisition := .laterTransfer "Anna" transferredEvent .no }
def earlyTransfer : EvidentialProtection :=
  { successor with acquisition := .laterTransfer "Anna" (.occurred ⟨date("2026-06-01"),0⟩) .yes }

def bearer : Holder := ⟨receipt,"Anna",.yes,.bearer⟩
def named : Holder := { bearer with form := .named "Anna" }
def wrongName : Holder := { named with person := "Boris" }
def ordered : Holder := { bearer with form := .order "Anna" [] }
def orderChain : Holder := { ordered with person := "Clara", form := .order "Anna" [
  ⟨"Anna",.person "Boris",.yes⟩,⟨"Boris",.person "Clara",.yes⟩] }
def blankChain : Holder := { orderChain with form := .order "Anna" [⟨"Anna",.blank,.yes⟩] }
def chainGap : Holder := { orderChain with form := .order "Anna" [
  ⟨"Anna",.person "Boris",.yes⟩,⟨"Daniel",.person "Clara",.yes⟩] }
def chainUnclear : Holder := { orderChain with form := .order "Anna" [⟨"Anna",.unresolved,.yes⟩] }
def lostTitle : Holder := { bearer with possessesReceipt := .no }
def possessionUnclear : Holder := { bearer with possessesReceipt := .unknown }
def properClaim : DocumentaryClaim := ⟨ordered,.yes,.yes⟩
def presumedClaim : DocumentaryClaim := { properClaim with actualEntitlement := .unknown }
def refutedClaim : DocumentaryClaim := { properClaim with actualEntitlement := .no }
def disputedClaim : DocumentaryClaim := { properClaim with actualEntitlement := .disputed }

theorem external_presumption_depends_on_actual_description :
    (exterior.externalPresumption receipt).established ∧
    (({ exterior with kind := .packageNumbers }).externalPresumption receipt).established ∧
    (({ exterior with recorded := .no }).externalPresumption receipt).established false ∧
    (verifiedWeight.externalPresumption receipt).established false := by decide

theorem weight_content_and_quantity_need_a_recorded_verification :
    (verifiedWeight.verifiedPresumption receipt).established ∧
    (({ verifiedWeight with kind := .content }).verifiedPresumption receipt).established ∧
    (unchecked.verifiedPresumption receipt).established false ∧
    (resultMissing.verifiedPresumption receipt).established false := by decide

theorem protected_takers_depend_on_channel_and_knowledge_at_acquisition :
    first.protectsFirstTaker.established ∧ first.protectsSuccessor.established false ∧
    successor.protectsSuccessor.established ∧ successor.protectsFirstTaker.established false ∧
    aware.protectsFirstTaker.established false ∧ negligence.protectsSuccessor.established false ∧
    fakeTransfer.protectsSuccessor.established false ∧ earlyTransfer.protectsSuccessor.established false ∧
    !(knowledgeOpen.protectsFirstTaker.established || knowledgeOpen.protectsFirstTaker.established false) := by decide

theorem formal_legitimation_requires_possession_and_matching_form :
    bearer.byBearer.established ∧ named.byName.established ∧ ordered.byOrder.established ∧
    orderChain.byOrder.established ∧ blankChain.byOrder.established ∧ wrongName.legitimated.established false ∧
    chainGap.legitimated.established false ∧ lostTitle.legitimated.established false ∧
    !(chainUnclear.legitimated.established || chainUnclear.legitimated.established false) := by decide

theorem actual_entitlement_and_formal_presumption_are_distinct :
    properClaim.mayAssert.established ∧ presumedClaim.mayAssert.established ∧
    refutedClaim.holder.presumedEntitled.established ∧ refutedClaim.mayAssert.established false ∧
    !(disputedClaim.mayAssert.established || disputedClaim.mayAssert.established false) := by decide

def row (id details : String) (p : EvidentialProtection := first) (c : DocumentaryClaim := properClaim) :
    BGB.PackageCase :=
  let a := p.receipt.issue.assessment
  let h := c.holder
  ⟨"hgb-warehouse-receipt-effect-" ++ id,details,[
    a.finding externalSource [externalSource] "Die Übernahme im äußerlich beschriebenen Zustand wird vermutet"
      (p.content.externalPresumption p.receipt),
    a.finding verifiedSource [verifiedSource] "Die Übereinstimmung von überprüfter Menge, überprüftem Gewicht oder Inhalt wird vermutet"
      (p.content.verifiedPresumption p.receipt),
    a.finding firstSource [firstSource] "Gegenüber dem benannten Ersterwerber kann der Lagerhalter die Vermutung nicht widerlegen"
      p.protectsFirstTaker,
    a.finding successorSource [successorSource] "Gegenüber dem gutgläubigen späteren Erwerber kann der Lagerhalter die Vermutung nicht widerlegen"
      p.protectsSuccessor,
    a.finding enforceSource [enforceSource] "Der verbriefte lagervertragliche Anspruch kann von dieser Person geltend gemacht werden"
      c.mayAssert,
    a.finding entitlementSource [entitlementSource] "Die Berechtigung aus dem Lagerschein wird für den legitimierten Besitzer vermutet"
      h.presumedEntitled,
    a.finding holderSource [holderSource] "Der Besitzer ist durch eine gesetzlich bezeichnete Form legitimiert" h.legitimated,
    a.finding bearerSource [bearerSource] "Der Besitz am Inhaberlagerschein legitimiert" h.byBearer,
    a.finding orderSource [orderSource] "Die Benennung oder erkennbare Indossamentenkette legitimiert den Besitzer des Orderlagerscheins"
      h.byOrder,
    a.finding namedSource [namedSource] "Der Besitz am auf die Person lautenden Namenslagerschein legitimiert" h.byName],
    a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "regular" "Die beschriebene äußere Beschaffenheit stimmt nach der gesetzlichen Vermutung. Der benannte Ersterwerber hält den Orderlagerschein.",
  row "external-description-missing" "Der Lagerschein enthält keinerlei Eintrag zum äußeren Zustand." (p := { first with content := { exterior with recorded := .no } }),
  row "checked-and-noted-weight" "Das Rohgewicht wurde vom Lagerhalter geprüft und sein Ergebnis eingetragen." (p := { first with content := verifiedWeight }),
  row "weight-not-checked" "Der Lagerhalter übernimmt die Gewichtsangabe ungeprüft." (p := { first with content := unchecked }),
  row "weight-check-not-noted" "Der Lagerhalter prüft das Gewicht, trägt das Ergebnis aber nicht ein." (p := { first with content := resultMissing }),
  row "weight-check-disputed" "Ob der Lagerhalter das Gewicht selbst überprüft hat, ist streitig." (p := { first with content := checkDisputed }),
  row "good-faith-successor" "Der wirksam belieferte spätere Erwerber kannte den Fehler nicht und handelte ohne grobe Fahrlässigkeit." (p := successor),
  row "knowledge-at-issue" "Der benannte erste Empfänger kannte den Fehler im Augenblick der Begebung." (p := aware),
  row "grossly-negligent-successor" "Der spätere Erwerber verkennt den Fehler infolge grober Fahrlässigkeit." (p := negligence),
  row "first-taker-knowledge-open" "Die Kenntnis des ersten Empfängers bei der Begebung ist noch nicht ermittelt." (p := knowledgeOpen),
  row "ineffective-transfer" "Ein Dritter besitzt nur eine Kopie. Eine wirksame Übertragung ist widerlegt." (p := fakeTransfer),
  row "transfer-before-issue" "Das angebliche Übertragungsdatum liegt vor dem Ausstellungsdatum." (p := earlyTransfer),
  row "bearer-holder" "Der Besitz an einem auf den Inhaber lautenden Papier ist belegt." (c := { presumedClaim with holder := bearer }),
  row "named-holder" "Die Besitzperson entspricht dem Namen auf der Namensurkunde." (c := { presumedClaim with holder := named }),
  row "different-named-holder" "Der Besitzer des Namenslagerscheins ist im Papier nicht genannt." (c := { refutedClaim with holder := wrongName }),
  row "order-chain" "Zwei formgerechte Indossamente bilden eine durchgehende Kette bis zur Besitzerin." (c := { presumedClaim with holder := orderChain }),
  row "order-blank" "Die Besitzerin weist ein formgerechtes Blankoindossament des ersten Berechtigten vor." (c := { presumedClaim with holder := blankChain }),
  row "order-gap" "Die Kette wird durch ein Indossament einer anderen als der zuvor bezeichneten Person unterbrochen." (c := { presumedClaim with holder := chainGap }),
  row "order-chain-open" "Der Text eines Indossaments ist noch nicht lesbar." (c := { presumedClaim with holder := chainUnclear }),
  row "no-possession" "Das Inhaberpapier ist verloren, und der Herausgabeanspruch des Anspruchstellers ist noch ungeklärt."
    (c := { presumedClaim with holder := lostTitle }),
  row "possession-open" "Der tatsächliche Besitz am Inhaberpapier ist nicht ermittelt." (c := { presumedClaim with holder := possessionUnclear }),
  row "presumption-rebutted" "Trotz formeller Legitimation ist im konkreten Fall die fehlende materielle Berechtigung nachgewiesen."
    (c := refutedClaim),
  row "entitlement-disputed" "Die formell legitimierte Person sieht sich einem substanziierten Streit über die materielle Berechtigung gegenüber."
    (c := disputedClaim)
]

end Examples

def package : BGB.Package :=
  ⟨"warehouse-receipt-effect","Vermutungswirkung, Erwerberschutz und Legitimation nach § 475d HGB",Examples.cases⟩

end GermanLegalLean.HGB.WarehouseReceiptEffect
