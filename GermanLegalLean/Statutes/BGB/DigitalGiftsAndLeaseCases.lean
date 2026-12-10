import GermanLegalLean.Statutes.BGB.DigitalGiftsAndLeaseCorrespondence

namespace GermanLegalLean.BGB.DigitalGiftsAndLeaseCases

open DigitalGiftsAndLeaseCorrespondence
open DigitalProductLeases (Review)

private def document : DigitalProductScope.Product :=
  ⟨"Digitales Notenarchiv D43",.content ⟨.yes,.yes⟩,.yes,.unknown,.noPhysicalCarrier⟩

private def context : DigitalProductScope.Context := {
  contract := ⟨"Vertrag D43","Kai Vogt","Edition Linde",2000000000,.yes,.yes,.given .yes,.given .yes,.yes⟩
  asOf := 2000090000
  product := document
  price := .noPrice
  data := ⟨.yes,.no,.no,.yes⟩
  transition := .contractFrom2022 }

private def gift : Gift := ⟨context,.digitalProduct,.yes,.yes⟩
private def carrier : Gift := {gift with
  deliveredObject := .exclusiveCarrier "Speicherchip D43-S"
  context.product.carrier := .carriesOnlyThisContent }
private def combination : Gift := {gift with deliveredObject := .linkedThing "Lerninstrument D43-I" .contained .yes}
private def digitalPart : GiftPart := .digitalPart context.product.id
private def rental : Review := ⟨{context with price := .monetary},.directDigital,.yes⟩
private def nonConsumerRental : Review := {rental with context.contract.customerStatus := .given .no}
private def unknownRoleRental : Review := {rental with context.contract.customerStatus := .given .unknown}
private def firstDay := DigitalProductLeases.inForce
private def oldGift : Gift := {gift with context.contract.atTime := firstDay - 86400}
private def oldRental : Review := {rental with context.contract.atTime := firstDay - 86400}

private def openIssue (g : Guard) : Bool := !(g.established || g.established false)

set_option maxRecDepth 7500
set_option maxHeartbeats 13000000

theorem digital_gift_needs_data_beyond_the_exempt_use_and_the_designated_consumer_roles :
    gift.digital.established ∧ (gift.defectsExcluded .wholeGift).established ∧
    (gift.digitalRulesInstead .wholeGift).established ∧
    ({gift with context.data := ⟨.no,.yes,.no,.yes⟩}.digital).established ∧
    ({gift with context.data := ⟨.yes,.no,.yes,.no⟩}.digital).established false ∧
    openIssue ({gift with context.data := ⟨.yes,.no,.unknown,.unknown⟩}.digital) ∧
    ({gift with context.contract.customerStatus := .given .no}.digital).established false :=
  by decide

theorem carrier_and_linked_thing_have_different_reach :
    carrier.carrier.established ∧ (carrier.defectsExcluded .wholeGift).established ∧
    ({carrier with context.product.carrier := .independentFunctions}.carrier).established false ∧
    (combination.linkedPart digitalPart).established ∧
    (combination.digitalRulesInstead digitalPart).established ∧
    (combination.defectsExcluded .wholeGift).established false ∧
    (combination.defectsExcluded (.otherPart "Lerninstrument D43-I")).established false ∧
    (combination.defectsExcluded (.digitalPart "Digitales Fremdprodukt")).established false ∧
    openIssue ({combination with deliveredObject := .linkedThing "Lerninstrument D43-I" .connected .unknown}.defectsExcluded digitalPart) :=
  by decide

theorem rental_analogy_and_consumer_defect_replacement_are_scope_checks_with_distinct_results :
    (rentalCorresponds rental .yes).established ∧ (rentalCorresponds nonConsumerRental .yes).established ∧
    (rentalCorresponds unknownRoleRental .yes).established ∧
    (defectRulesRemainUnderCorrespondence rental .yes).established false ∧
    (defectRulesRemainUnderCorrespondence nonConsumerRental .yes).established ∧
    openIssue (defectRulesRemainUnderCorrespondence unknownRoleRental .yes) ∧
    openIssue (rentalCorresponds rental .unknown) ∧
    (rentalCorresponds {rental with qualifiesAsLease := .no} .yes).established false ∧
    (rentalCorresponds {rental with rental := .linkedThing "Lerninstrument D43-I" .contained .yes} .yes).established false :=
  by decide

theorem the_actual_regime_and_the_consumer_transition_constrain_both_statutes :
    (gift.digital).established ∧
    ({oldGift with context.asOf := firstDay - 1,context.transition := .earlierContract .no}.digital).established false ∧
    ({oldGift with context.transition := .earlierContract .no}.digital).established false ∧
    ({oldGift with context.transition := .earlierContract .yes}.digital).established ∧
    openIssue ({oldGift with context.transition := .unknown}.digital) ∧
    (rentalCorresponds {oldRental with context.asOf := firstDay - 1,context.transition := .earlierContract .no} .yes).established false ∧
    (rentalCorresponds {oldRental with context.transition := .earlierContract .yes} .yes).established ∧
    (rentalCorresponds {oldRental with context.transition := .earlierContract .no} .yes).established false ∧
    (rentalCorresponds {oldRental with context.transition := .unknown,context.contract.customerStatus := .given .no} .yes).established ∧
    openIssue (rentalCorresponds {oldRental with context.transition := .earlierContract .no,context.contract.customerStatus := .given .unknown} .yes) ∧
    openIssue (rentalCorresponds {rental with context.contract.atTime := firstDay,context.transition := .earlierContract .yes} .yes) :=
  by decide

private def stem := "digital-gifts-and-lease-"
private def action (id source subject statement : String) (g : Guard) : Branch String :=
  ⟨stem ++ id,[source],subject,statement,g,none⟩

private def subject (c : DigitalProductScope.Context) := c.contract.id ++ " · " ++ c.product.id

private def giftCase (id description : String) (g : Gift) (part : GiftPart) : PackageCase :=
  let object := subject g.context
  ⟨stem ++ id,description,[
    action "gift-of-digital-product" giftProductSource object "Die Schenkung erfasst ein digitales Produkt und einschlägige Verbraucherdaten."
      g.digital,
    action "gift-of-carrier" giftCarrierSource object "Ein ausschließlich als Träger dienendes körperliches Medium ist erfasst."
      g.carrier,
    action "gift-of-linked-thing" giftPartSource object "Der konkret geprüfte digitale Teil einer geschenkten Sache ist erfasst."
      (g.linkedPart part),
    action "gift-defects-excluded" giftDefectsSource object "Die Haftungsvorschriften der §§ 523 und 524 sind für den bezeichneten Gegenstand ausgeschlossen."
      (g.defectsExcluded part),
    action "gift-digital-rules" giftReplacementSource object "Die Vorschriften zu digitalen Produkten treten für den geprüften Gegenstand an die Stelle dieser Haftungsvorschriften."
      (g.digitalRulesInstead part)],some g.context.asOf,[],[]⟩

private def leaseCase (id description : String) (r : Review) (version : Evidence := .yes) : PackageCase :=
  let object := subject r.context
  ⟨stem ++ id,description,[
    action "rental-analogy" rentalSource object "Die Miete des digitalen Produkts eröffnet die entsprechende Anwendung der Vorschriften über Sachmiete."
      (rentalCorresponds r version),
    action "rental-defect-rules" rentalSource object "Die gewöhnlichen mietrechtlichen Mangelregeln bleiben in der entsprechenden Prüfung für dieses gemietete Produkt einschlägig."
      (defectRulesRemainUnderCorrespondence r version)],some r.context.asOf,[],[]⟩

def package : Package := ⟨"digital-gifts-and-lease","Schenkung und Miete digitaler Produkte nach §§ 516a und 548a BGB",[
  giftCase "gift-product-data-supplied" "Die Edition schenkt dem Verbraucher ein digitales Notenarchiv. Er stellt personenbezogene Daten bereit, die sie auch für einen weiteren Zweck verarbeitet." gift .wholeGift,
  giftCase "gift-product-data-promised" "Der Verbraucher hat bei der Schenkung des Archivs die Überlassung personenbezogener Daten versprochen. Die anderweitige Verarbeitung ist festgestellt."
    {gift with context.data := ⟨.no,.yes,.no,.yes⟩} .wholeGift,
  giftCase "gift-exempt-data-use" "Die Daten sind ausschließlich für die Erfüllung und rechtliche Anforderungen verarbeitet. Eine weitere Verarbeitung ist ausdrücklich ausgeschlossen."
    {gift with context.data := ⟨.yes,.no,.yes,.no⟩} .wholeGift,
  giftCase "gift-data-purpose-open" "Der Verbraucher stellt Daten bereit. Aus der Akte ergibt sich der Verarbeitungszweck noch nicht."
    {gift with context.data := ⟨.yes,.no,.unknown,.unknown⟩} .wholeGift,
  giftCase "gift-carrier" "Der körperliche Speicherchip dient ausschließlich als Träger des geschenkten Notenarchivs." carrier .wholeGift,
  giftCase "gift-device-with-own-functions" "Das geschenkte Gerät hat neben der Speicherung eigenständige technische Funktionen."
    {carrier with context.product.carrier := .independentFunctions} .wholeGift,
  giftCase "gift-linked-digital-part" "Das geschenkte Lerninstrument enthält das zu demselben Vertrag gehörende digitale Notenarchiv. Die Prüfung betrifft das Archiv." combination digitalPart,
  giftCase "gift-linked-physical-part" "Die sonst gleichen Angaben zum Lerninstrument und Archiv liegen vor. Die Prüfung betrifft allein das körperliche Instrument." combination
    (.otherPart "Lerninstrument D43-I"),
  giftCase "gift-link-open" "Das digitale Archiv soll mit dem Lerninstrument verbunden sein. Ob es vom selben Schenkungsvertrag erfasst ist, bleibt offen."
    {combination with deliveredObject := .linkedThing "Lerninstrument D43-I" .connected .unknown} digitalPart,
  giftCase "gift-before-regime" "Die Verbrauchervereinbarung und Bereitstellung wurden bereits im Dezember 2021 abgeschlossen. Auch die Rechtsfrage betrifft einen Zeitpunkt vor dem 1. Januar 2022."
    {oldGift with context.asOf := firstDay - 1,context.transition := .earlierContract .no} .wholeGift,
  giftCase "gift-old-provision" "Der schon im Dezember 2021 versprochene digitale Gegenstand wurde nachweislich vollständig vor dem 1. Januar 2022 erbracht."
    {oldGift with context.transition := .earlierContract .no} .wholeGift,
  giftCase "gift-later-provision" "Bei der Verbraucherschenkung aus Dezember 2021 wurde der konkrete digitale Gegenstand nachweislich erst ab dem Stichtag bereitgestellt."
    {oldGift with context.transition := .earlierContract .yes} .wholeGift,
  giftCase "gift-provision-open" "Der vor Januar 2022 geschlossene Schenkungsvertrag ist bekannt. Wann die geschuldete digitale Bereitstellung erfolgte, bleibt offen."
    {oldGift with context.transition := .unknown} .wholeGift,
  leaseCase "lease-consumer" "Der Anbieter vermietet einem Verbraucher verbindlich das digitale Archiv. Die Verbrauchereigenschaft und der einschlägige Rechtsstand sind belegt." rental,
  leaseCase "lease-commercial" "Der Archivmieter handelt anlässlich seines Unternehmens. Das Archiv bildet einen selbständigen Mietgegenstand." nonConsumerRental,
  leaseCase "lease-role-open" "Das digitale Archiv ist der selbständige Mietgegenstand. Die Verbrauchereigenschaft ist offen." unknownRoleRental,
  leaseCase "lease-version-open" "Die digitale Miete steht fest. Ob § 548a auf den bezeichneten Vorgang zeitlich anwendbar ist, ist ungeklärt." rental .unknown,
  leaseCase "lease-before-regime" "Die digitale Verbrauchermiete und Bereitstellung fallen nachweislich noch ins Jahr 2021. Auch die zu beurteilende Rechtsfrage ist auf dieses Jahr datiert."
    {oldRental with context.asOf := firstDay - 1,context.transition := .earlierContract .no},
  leaseCase "lease-old-provision" "Die Verbrauchermiete wurde vor Januar 2022 geschlossen und die betroffene digitale Bereitstellung erfolgte vollständig vor dem Stichtag."
    {oldRental with context.transition := .earlierContract .no},
  leaseCase "lease-later-provision" "Der digitale Verbraucheraltvertrag sieht die jetzt beurteilte Bereitstellung vor, die tatsächlich erst ab Januar 2022 stattgefunden hat."
    {oldRental with context.transition := .earlierContract .yes},
  leaseCase "lease-commercial-transition" "Der Vertrag aus dem Dezember ist nachweislich eine Nichtverbrauchermiete. Die allgemeine Fortgeltung in der geprüften Fassung ist eigens belegt."
    {oldRental with context.transition := .unknown,context.contract.customerStatus := .given .no},
  leaseCase "lease-date-disputed" "Der Abschluss ist auf den 1. Januar 2022 datiert. Ein anderer Beleg ordnet dasselbe Geschäft der Kategorie eines früher geschlossenen Verbrauchervertrags zu."
    {rental with context.contract.atTime := firstDay,context.transition := .earlierContract .yes},
  leaseCase "lease-of-physical-thing" "Der Mietvertrag betrifft das körperliche Lerninstrument mit einem enthaltenen Archiv. Das Archiv wird nicht als selbständiger Mietgegenstand geprüft."
    {rental with rental := .linkedThing "Lerninstrument D43-I" .contained .yes},
  leaseCase "no-lease" "Die unentgeltliche Gebrauchsüberlassung wurde nachweislich als Leihe eingeordnet." {rental with qualifiesAsLease := .no}
]⟩

end GermanLegalLean.BGB.DigitalGiftsAndLeaseCases
