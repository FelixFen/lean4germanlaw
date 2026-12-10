import GermanLegalLean.Statutes.HGB.CompanyRegister

namespace GermanLegalLean.HGB.WarehouseReceiptIssue

open BGB.AvoidanceGrounds (Observation)

abbrev issuanceSource := "hgb.475c.1.1.issue-after-taking-goods"
abbrev issuePlaceSource := "hgb.475c.1.1.1.place-and-date-of-issue"
abbrev depositorSource := "hgb.475c.1.1.2.depositor-name-and-address"
abbrev keeperSource := "hgb.475c.1.1.3.keeper-name-and-address"
abbrev storageSource := "hgb.475c.1.1.4.place-and-date-of-storage"
abbrev goodsSource := "hgb.475c.1.1.5.goods-and-packing-description"
abbrev packagesSource := "hgb.475c.1.1.6.package-count-marks-and-numbers"
abbrev quantitySource := "hgb.475c.1.1.7.weight-or-quantity"
abbrev comminglingSource := "hgb.475c.1.1.8.commingled-storage-notation"
abbrev additionalSource := "hgb.475c.2.1.useful-additional-information"
abbrev signatureSource := "hgb.475c.3.1.keeper-signature"
abbrev reproducedSource := "hgb.475c.3.2.printed-or-stamped-signature"
abbrev electronicSource := "hgb.475c.4.1.authentic-integral-electronic-equivalent"
abbrev ordinanceSource := "hgb.475c.4.2.jointly-agreed-implementing-ordinance"

structure Issue where
  assessment : CompanyRegister.Assessment
  receiptId : String
  keeperId : String
  goodsId : String
  tookGoods : Observation
  issued : Observation
  issuedByKeeper : Evidence
  promisesDelivery : Evidence
  deriving Repr

def Issue.qualifies (i : Issue) : Guard := .all [
  i.assessment.scope issuanceSource,
  .check "Lagergut, Lagerhalter und Lagerschein sind bestimmt"
    (!i.receiptId.isEmpty && !i.keeperId.isEmpty && !i.goodsId.isEmpty),
  i.tookGoods.seen i.assessment.asOf "Der Lagerhalter hat das Gut in Empfang genommen" [issuanceSource],
  i.issued.seen i.assessment.asOf "Der Lagerschein wurde ausgestellt" [issuanceSource],
  match i.tookGoods.when?, i.issued.when? with
  | some took, some issuedOn => .check "Die Ausstellung liegt zeitlich nach der Übernahme"
      (took.noLaterThan issuedOn)
  | _, _ => .fact "Die zeitliche Reihenfolge von Übernahme und Ausstellung ist ungeklärt" .unknown [issuanceSource],
  .fact "Der Lagerhalter hat den Lagerschein ausgestellt" i.issuedByKeeper [issuanceSource],
  .fact "Der Schein verbrieft die Pflicht zur Auslieferung des Gutes" i.promisesDelivery [issuanceSource]]

structure GoodsDescription where
  kind : Evidence
  packing : Evidence
  dangerous : Evidence
  designationPrescribed : Evidence
  prescribedDesignation : Evidence
  generallyRecognizedDesignation : Evidence
  deriving Repr

def GoodsDescription.meets (g : GoodsDescription) : Guard :=
  let dangerous := Guard.fact "Das Lagergut ist gefährlich" g.dangerous [goodsSource]
  let required := Guard.fact "Gefahrgutvorschriften schreiben eine Bezeichnung vor" g.designationPrescribed [goodsSource]
  .all [
    .fact "Die Verpackungsart ist angegeben" g.packing [goodsSource],
    .any [
      .all [.deny dangerous, .fact "Die Güterart ist üblich bezeichnet" g.kind [goodsSource]],
      .all [dangerous, .any [
        .all [required, .fact "Die vorgeschriebene Gefahrgutbezeichnung ist angegeben"
          g.prescribedDesignation [goodsSource]],
        .all [.deny required, .fact "Die allgemein anerkannte Gefahrgutbezeichnung ist angegeben"
          g.generallyRecognizedDesignation [goodsSource]]]]]]

structure Contents where
  issuePlace : Evidence
  issueDate : Evidence
  depositorName : Evidence
  depositorAddress : Evidence
  keeperName : Evidence
  keeperAddress : Evidence
  storagePlace : Evidence
  storageDate : Evidence
  goods : GoodsDescription
  packageCount : Evidence
  marks : Evidence
  numbers : Evidence
  grossWeight : Evidence
  otherQuantity : Evidence
  commingled : Evidence
  comminglingNotation : Evidence
  deriving Repr

def Contents.issueIdentification (c : Contents) : Guard := .all [
  .fact "Der Ausstellungsort ist angegeben" c.issuePlace [issuePlaceSource],
  .fact "Der Ausstellungstag ist angegeben" c.issueDate [issuePlaceSource]]

def Contents.depositorIdentification (c : Contents) : Guard := .all [
  .fact "Der Name des Einlagerers ist angegeben" c.depositorName [depositorSource],
  .fact "Die Anschrift des Einlagerers ist angegeben" c.depositorAddress [depositorSource]]

def Contents.keeperIdentification (c : Contents) : Guard := .all [
  .fact "Der Name des Lagerhalters ist angegeben" c.keeperName [keeperSource],
  .fact "Die Anschrift des Lagerhalters ist angegeben" c.keeperAddress [keeperSource]]

def Contents.storageIdentification (c : Contents) : Guard := .all [
  .fact "Der Lagerort ist angegeben" c.storagePlace [storageSource],
  .fact "Der Einlagerungstag ist angegeben" c.storageDate [storageSource]]

def Contents.packageIdentification (c : Contents) : Guard := .all [
  .fact "Die Anzahl der Packstücke ist angegeben" c.packageCount [packagesSource],
  .fact "Die Zeichen der Packstücke sind angegeben" c.marks [packagesSource],
  .fact "Die Nummern der Packstücke sind angegeben" c.numbers [packagesSource]]

def Contents.quantityIdentification (c : Contents) : Guard := .any [
  .fact "Das Rohgewicht ist angegeben" c.grossWeight [quantitySource],
  .fact "Die Menge ist anders angegeben" c.otherQuantity [quantitySource]]

def Contents.comminglingIdentification (c : Contents) : Guard := .any [
  .deny (.fact "Das Lagergut wird in Sammellagerung aufbewahrt" c.commingled [comminglingSource]),
  .fact "Der Lagerschein enthält den Sammellagerungsvermerk" c.comminglingNotation [comminglingSource]]

def Issue.additionalEntryAllowed (i : Issue) (entry : String) (keeperDeemsUseful : Evidence) : Guard :=
  .all [i.qualifies, .check "Eine konkrete Zusatzangabe wird geprüft" (!entry.isEmpty),
    .fact "Der Lagerhalter hält die weitere Angabe für zweckmäßig" keeperDeemsUseful [additionalSource]]

inductive PaperSignature where
  | handwritten | printedReproduction | stampedReproduction | missing | unresolved
  deriving Repr

def PaperSignature.reproductionSuffices (s : PaperSignature) : Guard :=
  match s with
  | .printedReproduction | .stampedReproduction => .top
  | .handwritten | .missing => .bottom
  | .unresolved => .fact "Eine gedruckte oder gestempelte Nachbildung ist ungeklärt" .unknown [reproducedSource]

def PaperSignature.satisfies (s : PaperSignature) (keeperAttribution : Evidence) : Guard :=
  .all [
    .any [(match s with
      | .handwritten => .top
      | .unresolved => .fact "Eine eigenhändige Unterschrift ist ungeklärt" .unknown [signatureSource]
      | _ => .bottom), s.reproductionSuffices],
    .fact "Die Unterschrift oder ihre Nachbildung ist dem Lagerhalter zuzurechnen" keeperAttribution
      [signatureSource]]

structure ElectronicRecord where
  sameFunctions : Evidence
  authenticityPreserved : Evidence
  integrityPreserved : Evidence
  deriving Repr

def ElectronicRecord.equivalent (r : ElectronicRecord) : Guard := .all [
  .fact "Die elektronische Aufzeichnung erfüllt dieselben Funktionen wie der Lagerschein"
    r.sameFunctions [electronicSource],
  .fact "Die Authentizität der elektronischen Aufzeichnung bleibt gewahrt" r.authenticityPreserved [electronicSource],
  .fact "Die Integrität der elektronischen Aufzeichnung bleibt gewahrt" r.integrityPreserved [electronicSource]]

inductive Medium where
  | paper (signature : PaperSignature) (attributedToKeeper : Evidence)
  | electronic (record : ElectronicRecord)
  deriving Repr

def Issue.qualifyingReceipt (i : Issue) (m : Medium) : Guard := .all [
  i.qualifies,
  match m with
  | .paper s attributed => s.satisfies attributed
  | .electronic r => r.equivalent]

inductive OrdinanceTopic where
  | issue | presentation | returnReceipt | transfer | subsequentEntries | unrelated
  deriving Repr

def OrdinanceTopic.covered : OrdinanceTopic → Bool
  | .unrelated => false
  | _ => true

structure Ordinance where
  assessment : CompanyRegister.Assessment
  byJusticeMinistry : Evidence
  interiorMinistryAgrees : Evidence
  topics : List OrdinanceTopic
  deriving Repr

def Ordinance.authorizedWithoutBundesratApproval (o : Ordinance) : Guard := .all [
  o.assessment.scope ordinanceSource,
  .fact "Die Verordnung wird vom Bundesministerium der Justiz erlassen" o.byJusticeMinistry [ordinanceSource],
  .fact "Das Bundesministerium des Innern und für Heimat hat sein Einvernehmen erteilt"
    o.interiorMinistryAgrees [ordinanceSource],
  .check "Der Entwurf regelt nur Einzelheiten der gesetzlich genannten Vorgänge beim elektronischen Lagerschein"
    (!o.topics.isEmpty && o.topics.all OrdinanceTopic.covered)]

end GermanLegalLean.HGB.WarehouseReceiptIssue
