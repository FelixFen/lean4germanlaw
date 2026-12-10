import GermanLegalLean.Statutes.HGB.WarehouseReceiptIssue

namespace GermanLegalLean.HGB.WarehouseReceiptEffect

open BGB.AvoidanceGrounds (Observation)

abbrev externalSource := "hgb.475d.1.1.appearance-and-package-presumption"
abbrev verifiedSource := "hgb.475d.1.2.checked-weight-quantity-or-content"
abbrev firstSource := "hgb.475d.2.1.named-first-taker-protected"
abbrev successorSource := "hgb.475d.2.2.successor-protected"
abbrev enforceSource := "hgb.475d.3.1.documentary-rights-belong-to-entitled"
abbrev entitlementSource := "hgb.475d.3.2.formal-holder-presumed-entitled"
abbrev holderSource := "hgb.475d.3.3.possession-and-legitimation"
abbrev bearerSource := "hgb.475d.3.3.1.bearer-receipt"
abbrev orderSource := "hgb.475d.3.3.2.named-order-taker-or-continuous-chain"
abbrev namedSource := "hgb.475d.3.3.3.named-receipt"

structure Receipt where
  issue : WarehouseReceiptIssue.Issue
  medium : WarehouseReceiptIssue.Medium
  deriving Repr

def Receipt.scope (r : Receipt) : Guard := r.issue.qualifyingReceipt r.medium

inductive Attribute where
  | externalCondition | packageCount | packageMarks | packageNumbers
  | grossWeight | otherQuantity | content
  deriving Repr

def Attribute.externallyRecognizable : Attribute → Bool
  | .externalCondition | .packageCount | .packageMarks | .packageNumbers => true
  | _ => false

structure Description where
  kind : Attribute
  recorded : Evidence
  verificationByKeeper : Evidence
  resultOfVerificationRecorded : Evidence
  deriving Repr

def Description.externalPresumption (d : Description) (r : Receipt) : Guard := .all [
  r.scope,
  .check "Die Angabe betrifft den äußeren Zustand oder ein Merkmal der Packstücke"
    d.kind.externallyRecognizable,
  .fact "Der Lagerschein beschreibt das geprüfte Merkmal" d.recorded [externalSource]]

def Description.verifiedPresumption (d : Description) (r : Receipt) : Guard := .all [
  r.scope,
  .check "Die überprüfte Angabe betrifft Rohgewicht, sonstige Menge oder Inhalt" (!d.kind.externallyRecognizable),
  .fact "Der Lagerhalter hat Gewicht, Menge oder Inhalt überprüft" d.verificationByKeeper [verifiedSource],
  .fact "Das Prüfergebnis ist im Lagerschein eingetragen" d.resultOfVerificationRecorded [verifiedSource]]

inductive Acquisition where
  | firstIssue (namedForReceipt : String) (event : Observation)
  | laterTransfer (previousHolder : String) (event : Observation) (effectiveTransfer : Evidence)
  | unresolved
  deriving Repr

def Receipt.eventAfterIssue (r : Receipt) (e : Observation) (source : String) : Guard := .all [
  e.seen r.issue.assessment.asOf "Die Begebung oder Übertragung ist bis zum Prüfzeitpunkt erfolgt" [source],
  match r.issue.issued.when?, e.when? with
  | some issue, some transfer =>
    .check "Die Begebung oder Übertragung liegt nicht vor der Ausstellung" (issue.noLaterThan transfer)
  | _, _ => .fact "Die Reihenfolge von Ausstellung und Erwerb ist ungeklärt" .unknown [source]]

def Acquisition.firstFor (a : Acquisition) (r : Receipt) (taker source : String) : Guard :=
  match a with
  | .firstIssue named e => .all [
    .check "Der erste Empfänger ist im Lagerschein als empfangsberechtigt benannt"
      (!named.isEmpty && taker == named),
    r.eventAfterIssue e source]
  | .laterTransfer .. => .bottom
  | .unresolved => .fact "Die erste Begebung ist ungeklärt" .unknown [source]

def Acquisition.transferTo (a : Acquisition) (r : Receipt) (taker source : String) : Guard :=
  match a with
  | .laterTransfer previous e effective => .all [
    .check "Übertragender und Erwerber sind als verschiedene Personen bezeichnet"
      (!previous.isEmpty && !taker.isEmpty && previous != taker),
    r.eventAfterIssue e source,
    .fact "Der Lagerschein ist nach der maßgeblichen Übertragungsform übertragen"
      effective [source]]
  | .firstIssue .. => .bottom
  | .unresolved => .fact "Die weitere Übertragung ist ungeklärt" .unknown [source]

structure EvidentialProtection where
  receipt : Receipt
  content : Description
  acquisition : Acquisition
  taker : String
  awareAtAcquisition : Evidence
  grosslyNegligentlyUnawareAtAcquisition : Evidence
  deriving Repr

def EvidentialProtection.basic (p : EvidentialProtection) (source : String) : Guard := .all [
  .any [p.content.externalPresumption p.receipt, p.content.verifiedPresumption p.receipt],
  .deny (.any [
    .fact "Bei Erwerb ist dem Empfänger die Unrichtigkeit bekannt" p.awareAtAcquisition [source],
    .fact "Bei Erwerb ist dem Empfänger die Unrichtigkeit infolge grober Fahrlässigkeit unbekannt"
      p.grosslyNegligentlyUnawareAtAcquisition [source]])]

def EvidentialProtection.protectsFirstTaker (p : EvidentialProtection) : Guard := .all [
  p.basic firstSource,
  p.acquisition.firstFor p.receipt p.taker firstSource]

def EvidentialProtection.protectsSuccessor (p : EvidentialProtection) : Guard := .all [
  p.basic successorSource,
  p.acquisition.transferTo p.receipt p.taker successorSource]

inductive Endorsee where
  | person (id : String) | blank | unresolved
  deriving Repr

structure Endorsement where
  byPerson : String
  toPerson : Endorsee
  formallyProper : Evidence
  deriving Repr

def Endorsee.matches (e : Endorsee) (name : String) : Guard :=
  match e with
  | .person listed => .check "Der namentliche Eintrag passt zur folgenden Person"
      (!listed.isEmpty && listed == name)
  | .blank => .check "Mit Blankoindossament kann auch diese bestimmte Person legitimiert sein"
      (!name.isEmpty)
  | .unresolved => .fact "Der Inhalt des Indossaments ist ungeklärt" .unknown [orderSource]

def chainTo (previous : Endorsee) (holder : String) : List Endorsement → Guard
  | [] => previous.matches holder
  | e :: rest => .all [
    previous.matches e.byPerson,
    .fact "Das Indossament ist seiner äußeren Form nach ordnungsgemäß" e.formallyProper [orderSource],
    chainTo e.toPerson holder rest]

inductive ReceiptForm where
  | bearer | order (namedReceiver : String) (chain : List Endorsement) | named (receiver : String) | unresolved
  deriving Repr

structure Holder where
  receipt : Receipt
  person : String
  possessesReceipt : Evidence
  form : ReceiptForm
  deriving Repr

def Holder.possesses (h : Holder) : Guard := .all [
  h.receipt.scope,
  .check "Der Besitzer ist bestimmt" (!h.person.isEmpty),
  .fact "Die Person besitzt den Lagerschein oder hat die gleichwertige elektronische Kontrolle"
    h.possessesReceipt [holderSource]]

def Holder.byBearer (h : Holder) : Guard := .all [h.possesses, match h.form with
  | .bearer => .top
  | .unresolved => .fact "Ob der Lagerschein auf den Inhaber lautet, ist ungeklärt" .unknown [bearerSource]
  | _ => .bottom]

def Holder.byOrder (h : Holder) : Guard := .all [h.possesses, match h.form with
  | .order original endorsements => .all [
    .check "Der Orderlagerschein benennt einen ersten Empfangsberechtigten" (!original.isEmpty),
    chainTo (.person original) h.person endorsements]
  | .unresolved => .fact "Die Orderklausel und Indossamentenkette sind ungeklärt" .unknown [orderSource]
  | _ => .bottom]

def Holder.byName (h : Holder) : Guard := .all [h.possesses, match h.form with
  | .named receiver => .check "Der Namenslagerschein lautet auf den Besitzer" (receiver == h.person)
  | .unresolved => .fact "Die Namensangabe des Lagerscheins ist ungeklärt" .unknown [namedSource]
  | _ => .bottom]

def Holder.legitimated (h : Holder) : Guard := .any [h.byBearer, h.byOrder, h.byName]

def Holder.presumedEntitled (h : Holder) : Guard := h.legitimated

structure DocumentaryClaim where
  holder : Holder
  rightRepresentedByReceipt : Evidence
  actualEntitlement : Evidence
  deriving Repr

def DocumentaryClaim.mayAssert (c : DocumentaryClaim) : Guard :=
  let entitled := Guard.fact "Die Person ist materiell aus dem Lagerschein berechtigt"
    c.actualEntitlement [enforceSource]
  .all [c.holder.receipt.scope,
    .check "Die Person, die den Anspruch geltend macht, ist bestimmt" (!c.holder.person.isEmpty),
    .fact "Der geprüfte lagervertragliche Anspruch ist im Lagerschein verbrieft"
      c.rightRepresentedByReceipt [enforceSource],
    match c.actualEntitlement with
    | .yes | .no => entitled
    | .unknown => .any [entitled, c.holder.presumedEntitled]
    | .disputed => entitled]

end GermanLegalLean.HGB.WarehouseReceiptEffect
