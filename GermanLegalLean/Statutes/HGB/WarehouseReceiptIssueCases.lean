import GermanLegalLean.Statutes.HGB.WarehouseReceiptIssue

namespace GermanLegalLean.HGB.WarehouseReceiptIssue
namespace Examples

def assessment : CompanyRegister.Assessment := ⟨"Lagerschein L-815",⟨date("2026-09-10"),0⟩,.yes⟩
def issue : Issue :=
  ⟨assessment,"L-815","Lager Nord","Palette K8",.occurred ⟨date("2026-06-02"),3600⟩,
    .occurred ⟨date("2026-06-02"),7200⟩,.yes,.yes⟩
def premature : Issue := { issue with issued := .occurred ⟨date("2026-06-02"),3200⟩ }
def unresolvedReceipt : Issue := { issue with tookGoods := .unknown }
def storageAcknowledgment : Issue := { issue with promisesDelivery := .no }

def ordinaryGoods : GoodsDescription := ⟨.yes,.yes,.no,.no,.no,.no⟩
def dangerGoods : GoodsDescription := ⟨.no,.yes,.yes,.yes,.yes,.no⟩
def wrongDangerName : GoodsDescription :=
  { dangerGoods with prescribedDesignation := .no, generallyRecognizedDesignation := .yes }
def alternativeDangerName : GoodsDescription := { wrongDangerName with designationPrescribed := .no }

def contents : Contents :=
  ⟨.yes,.yes,.yes,.yes,.yes,.yes,.yes,.yes,ordinaryGoods,.yes,.yes,.yes,.yes,.no,.no,.no⟩
def missingDetails : Contents :=
  { contents with
    issueDate := .no
    depositorAddress := .no
    keeperName := .no
    storagePlace := .no
    goods := wrongDangerName
    numbers := .no
    grossWeight := .no
    commingled := .yes }
def uncertainDetails : Contents :=
  { contents with keeperAddress := .unknown, grossWeight := .unknown, commingled := .unknown }
def commingledRecorded : Contents :=
  { contents with commingled := .yes, comminglingNotation := .yes, grossWeight := .no, otherQuantity := .yes }

def handwritten : Medium := .paper .handwritten .yes
def electronic : ElectronicRecord := ⟨.yes,.yes,.yes⟩
def verifiable : Ordinance := ⟨assessment,.yes,.yes,[.issue,.presentation,.returnReceipt,.transfer,.subsequentEntries]⟩
def unauthorized : Ordinance := { verifiable with topics := [.issue,.unrelated] }
def unsettledConsent : Ordinance := { verifiable with interiorMinistryAgrees := .unknown }

theorem issues_after_receipt_and_delivery_commitment :
    issue.qualifies.established ∧ premature.qualifies.established false ∧
    storageAcknowledgment.qualifies.established false ∧
    !(unresolvedReceipt.qualifies.established || unresolvedReceipt.qualifies.established false) := by decide

theorem identifies_parties_places_and_dates :
    contents.issueIdentification.established ∧ contents.depositorIdentification.established ∧
    contents.keeperIdentification.established ∧ contents.storageIdentification.established ∧
    missingDetails.issueIdentification.established false ∧ missingDetails.depositorIdentification.established false ∧
    missingDetails.keeperIdentification.established false ∧ missingDetails.storageIdentification.established false := by decide

theorem goods_details_depend_on_hazard_quantity_and_commingling :
    contents.goods.meets.established ∧ dangerGoods.meets.established ∧ alternativeDangerName.meets.established ∧
    wrongDangerName.meets.established false ∧ contents.packageIdentification.established ∧
    missingDetails.packageIdentification.established false ∧ contents.quantityIdentification.established ∧
    missingDetails.quantityIdentification.established false ∧ commingledRecorded.quantityIdentification.established ∧
    commingledRecorded.comminglingIdentification.established ∧ missingDetails.comminglingIdentification.established false := by decide

theorem the_keeper_can_add_a_useful_entry :
    (issue.additionalEntryAllowed "Temperaturprotokoll" .yes).established ∧
    (issue.additionalEntryAllowed "Temperaturprotokoll" .no).established false := by decide

theorem paper_and_electronic_records_have_distinct_form_requirements :
    (issue.qualifyingReceipt handwritten).established ∧
    (PaperSignature.printedReproduction.satisfies .yes).established ∧
    (PaperSignature.stampedReproduction.satisfies .yes).established ∧
    (PaperSignature.printedReproduction.satisfies .no).established false ∧
    (PaperSignature.missing.satisfies .yes).established false ∧
    (issue.qualifyingReceipt (.electronic electronic)).established ∧
    (issue.qualifyingReceipt (.electronic { electronic with authenticityPreserved := .no })).established false ∧
    (issue.qualifyingReceipt (.electronic { electronic with integrityPreserved := .no })).established false := by decide

theorem rulemaking_requires_joint_agreement_and_a_covered_topic :
    verifiable.authorizedWithoutBundesratApproval.established ∧
    unauthorized.authorizedWithoutBundesratApproval.established false ∧
    !((unsettledConsent.authorizedWithoutBundesratApproval).established ||
      unsettledConsent.authorizedWithoutBundesratApproval.established false) := by decide

def row (id details : String) (i : Issue := issue) (c : Contents := contents)
    (s : PaperSignature := .handwritten) (associated : Evidence := .yes)
    (r : ElectronicRecord := electronic) (o : Ordinance := verifiable)
    (useful : Evidence := .yes) : BGB.PackageCase :=
  let a := i.assessment
  ⟨"hgb-warehouse-receipt-issue-" ++ id,details,[
    a.finding issuanceSource [issuanceSource] "Der Lagerhalter stellt nach Übernahme einen Lagerschein aus" i.qualifies,
    a.finding issuePlaceSource [issuePlaceSource] "Ausstellungsort und -tag sind angegeben" c.issueIdentification,
    a.finding depositorSource [depositorSource] "Name und Anschrift des Einlagerers sind angegeben" c.depositorIdentification,
    a.finding keeperSource [keeperSource] "Name und Anschrift des Lagerhalters sind angegeben" c.keeperIdentification,
    a.finding storageSource [storageSource] "Einlagerungsort und -tag sind angegeben" c.storageIdentification,
    a.finding goodsSource [goodsSource] "Die Bezeichnung von Gut und Verpackung entspricht der Sollangabe" c.goods.meets,
    a.finding packagesSource [packagesSource] "Anzahl, Zeichen und Nummern der Packstücke sind angegeben" c.packageIdentification,
    a.finding quantitySource [quantitySource] "Rohgewicht oder sonstige Menge ist angegeben" c.quantityIdentification,
    a.finding comminglingSource [comminglingSource] "Die Sollangabe zur Sammellagerung ist gewahrt" c.comminglingIdentification,
    a.finding additionalSource [additionalSource] "Der Lagerhalter darf die weitere Angabe aufnehmen"
      (i.additionalEntryAllowed "Temperaturprotokoll" useful),
    a.finding signatureSource [signatureSource] "Die Papierfassung ist vom Lagerhalter unterzeichnet" (s.satisfies associated),
    a.finding reproducedSource [reproducedSource] "Die Nachbildung durch Druck oder Stempel genügt"
      (.all [s.reproductionSuffices, s.satisfies associated]),
    a.finding electronicSource [electronicSource] "Die elektronische Aufzeichnung ist dem Lagerschein gleichgestellt" r.equivalent,
    a.finding ordinanceSource [ordinanceSource] "Die geprüfte Regelung ist ohne Zustimmung des Bundesrates von der Verordnungsermächtigung erfasst"
      o.authorizedWithoutBundesratApproval],a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "regular" "Der Lagerhalter stellt nach Übernahme der Palette einen ordnungsgemäßen Lagerschein aus.",
  row "premature-issue" "Der Schein wird vor Übernahme der Ware ausgestellt." (i := premature),
  row "receipt-open" "Die Übernahme des Lagerguts ist nicht geklärt." (i := unresolvedReceipt),
  row "no-delivery-obligation" "Der Lagerhalter quittiert den Empfang ohne Auslieferungsversprechen." (i := storageAcknowledgment),
  row "multiple-omissions" "Mehrere Sollangaben fehlen auf dem ordnungsgemäß unterschriebenen Papier." (c := missingDetails),
  row "unresolved-information" "Anschrift, Mengenangabe und Sammellagerung bleiben in der Prüfung offen." (c := uncertainDetails),
  row "quantity-in-units" "Die Menge ist in Einheiten angegeben, und die Sammellagerung ist vermerkt." (c := commingledRecorded),
  row "dangerous-goods" "Für Gefahrgut ist die vorgeschriebene Bezeichnung eingetragen." (c := { contents with goods := dangerGoods }),
  row "dangerous-goods-fallback" "Mangels vorgeschriebener Bezeichnung steht die allgemein anerkannte Bezeichnung im Lagerschein."
    (c := { contents with goods := alternativeDangerName }),
  row "usefulness-refuted" "Der Lagerhalter hält die weitere Angabe für unzweckmäßig." (useful := .no),
  row "printed-signature" "Die eigenhändige Unterschrift des Lagerhalters ist durch Druck nachgebildet." (s := .printedReproduction),
  row "stamped-signature" "Der Lagerhalter verwendet einen Stempel mit Nachbildung seiner Unterschrift." (s := .stampedReproduction),
  row "unsigned-paper" "Auf dem Papier fehlt jede Unterschrift." (s := .missing),
  row "signature-unknown" "Die eingeprägte Kennzeichnung kann dem Lagerhalter noch nicht zugeordnet werden."
    (s := .stampedReproduction) (associated := .unknown),
  row "electronic-record-altered" "Das System sichert die Aufzeichnung nicht gegen unbemerkte Änderungen."
    (r := { electronic with integrityPreserved := .no }),
  row "electronic-record-authenticity-open" "Ob sich der Aussteller technisch verifizieren lässt, steht noch nicht fest."
    (r := { electronic with authenticityPreserved := .unknown }),
  row "ordinance-overreaches" "Die Verordnung soll zusätzlich einen sachfremden Vorgang regeln." (o := unauthorized),
  row "ordinance-consent-open" "Das Einvernehmen zwischen den Ministerien ist ungeklärt." (o := unsettledConsent)
]

end Examples

def package : BGB.Package :=
  ⟨"warehouse-receipt-issue","Ausstellung, Sollangaben und elektronische Gleichstellung des Lagerscheins nach § 475c HGB",Examples.cases⟩

end GermanLegalLean.HGB.WarehouseReceiptIssue
