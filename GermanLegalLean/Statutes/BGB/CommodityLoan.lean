import GermanLegalLean.Statutes.BGB.Objects
import GermanLegalLean.Statutes.BGB.Obligations
import GermanLegalLean.Statutes.BGB.LeaseNoticeEvidence
import GermanLegalLean.Statutes.BGB.LoanForUse

namespace GermanLegalLean.BGB.CommodityLoan

open AvoidanceGrounds (Moment Observation)
open LoanForUse (LoanRef)
open LeaseNoticeEvidence (Access)
open Obligations (Datum)

abbrev supplySource := "bgb.607.1.1.supply-the-agreed-fungible-thing"
abbrev feeSource := "bgb.607.1.2.borrower-owes-the-loan-fee"
abbrev returnKindSource := "bgb.607.1.2.repay-in-goods-of-the-same-kind"
abbrev returnGradeSource := "bgb.607.1.2.repay-in-goods-of-the-same-quality"
abbrev returnQuantitySource := "bgb.607.1.2.repay-in-goods-of-the-same-quantity"
abbrev moneySource := "bgb.607.2.1.money-outside-this-title"
abbrev notificationSource := "bgb.608.1.1.maturity-without-fixed-date-depends-on-termination"
abbrev wholeSource := "bgb.608.2.1.indefinite-loan-whole-termination"
abbrev partialSource := "bgb.608.2.1.indefinite-loan-partial-termination"
abbrev deviatingSource := "bgb.608.2.1.agreement-may-displace-the-default-notice-power"
abbrev latestFeeSource := "bgb.609.1.loan-fee-due-at-latest-at-repayment"

private def premise (source label : String) (value : Evidence) : Guard := .fact label value [source]
private def gap (source label : String) : Guard := premise source label .unknown

private def notBefore (a b : Observation) (source label : String) : Guard :=
  match a, b with
  | .occurred first, .occurred second => .check label (first.noLaterThan second)
  | .disputed, _ | _, .disputed => premise source label .disputed
  | .absent, _ | _, .absent => premise source label .no
  | _, _ => gap source label

inductive Unit where
  | numberOfItems | gram | millilitre
  deriving Repr, BEq

structure Goods where
  kind : String
  quality : String
  unit : Unit
  quantity : Datum Nat := .unknown
  legallyClassifiedForThisPerformance : Evidence := .unknown
  deriving Repr

def Goods.classified (g : Goods) (source : String) : Guard := .all [
  .check "Art und Güte der Sache sind angegeben" (!g.kind.isEmpty && !g.quality.isEmpty),
  premise source "Art, Güte und Maßeinheit sind für diese Leistung rechtlich eingeordnet" g.legallyClassifiedForThisPerformance]

def Goods.positiveQuantity (g : Goods) (source : String) : Guard :=
  g.quantity.checked "Menge der konkret bezeichneten Sache" [source] (fun n => .check s!"Die bezeichnete Menge beträgt {n} Einheiten" (0 < n))

inductive Consideration where
  | agreed (id : String) (validlyPromisedForThisLoan : Evidence) (amountInCents : Datum Nat)
  | gratuitous (established : Evidence)
  | unknown | disputed
  deriving Repr

inductive SubjectMatter where
  | goods (determination : Objects.Classification) (agreed : Goods)
  | money (loanConcernsTheTransferOfMoney : Evidence)
  | unknown | disputed
  deriving Repr

structure Agreement where
  ref : LoanRef
  asOf : Moment
  concluded : Observation
  subjectMatter : SubjectMatter := .unknown
  contractLegallyEstablished : Evidence := .unknown
  pinnedTextApplies : Evidence := .unknown
  consideration : Consideration := .unknown
  deriving Repr

def Agreement.contract (a : Agreement) (source : String) : Guard := .all [
  .check "Darlehen, Beteiligte und Gegenstand sind eindeutig bezeichnet"
    (!a.ref.transaction.isEmpty && !a.ref.object.isEmpty && !a.ref.lender.isEmpty && !a.ref.borrower.isEmpty &&
      a.ref.lender != a.ref.borrower),
  a.concluded.seen a.asOf "Der bezeichnete Darlehensvertrag ist geschlossen" [source],
  premise source "Der konkrete Darlehensvertrag wurde rechtlich geschlossen" a.contractLegallyEstablished,
  premise source "Die gepinnte Vorschrift ist für diesen Vorgang maßgeblich" a.pinnedTextApplies]

def Agreement.fungibleGoods (a : Agreement) (source : String) : Guard :=
  match a.subjectMatter with
  | .goods f agreed =>
    if f.subject != a.ref.object then gap source "Vertretbarkeit ist gerade für die vereinbarte Sache bestimmt"
    else
      match (Objects.classify f).find? (fun branch => branch.id == "movable-fungible-by-trade") with
      | some classified => .all [classified.guard, agreed.classified source, agreed.positiveQuantity source]
      | none => gap source "Rechtlich einschlägige Klassifikation nach § 91 BGB"
  | .money .yes => .deny (premise moneySource "Vertragsgegenstand ist die Überlassung von Geld" .yes)
  | .money .disputed => premise moneySource "Geld als Gegenstand des Darlehens ist streitig" .disputed
  | .money _ => gap source "Eine konkrete vertretbare Sache muss positiv zugeordnet sein"
  | .unknown => gap source "Abgrenzung von Sache und Geld als Leistungsgegenstand"
  | .disputed => premise source "Einordnung als Geld oder Sache ist streitig" .disputed

def Agreement.scope (a : Agreement) (source : String) : Guard :=
  .all [a.contract source, a.fungibleGoods source]

def Agreement.moneyExcluded (a : Agreement) : Guard := .all [a.contract moneySource,
  match a.subjectMatter with
  | .money verified => premise moneySource "Vertragsgegenstand ist die konkret bezeichnete Überlassung von Geld" verified
  | .goods .. => .bottom
  | .unknown => gap moneySource "Ob das Darlehen Geld zum Gegenstand hat"
  | .disputed => premise moneySource "Einordnung als Geld oder Sache ist streitig" .disputed]

def Agreement.owesGoods (a : Agreement) : Guard := a.scope supplySource

def Agreement.feeOwed (a : Agreement) : Guard := .all [a.scope feeSource,
  match a.consideration with
  | .agreed id verified _ => .all [.check "Der konkret vereinbarte Entgeltanspruch ist bezeichnet" !id.isEmpty,
      premise feeSource "Die Parteien haben dieses Entgelt wirksam als Gegenleistung vereinbart" verified]
  | .gratuitous .yes => .deny (premise feeSource "Dieses Sachdarlehen wurde nachweisbar unentgeltlich vereinbart" .yes)
  | .gratuitous .disputed => premise feeSource "Die Unentgeltlichkeit dieses Darlehens ist streitig" .disputed
  | .gratuitous _ => gap feeSource "Eine konkrete Entgeltabrede muss positiv zugeordnet sein"
  | .unknown => gap feeSource "Ob ein Entgelt für dieses Darlehen vereinbart ist"
  | .disputed => premise feeSource "Entgeltabrede ist streitig" .disputed]

structure Delivery where
  ref : LoanRef
  id : String
  transfer : Observation
  madeBy : String
  receivedBy : String
  goods : Goods
  legallyCountsAsSupplyUnderThisLoan : Evidence := .unknown
  deriving Repr

def Delivery.qualifies (s : Delivery) (a : Agreement) (source : String) : Guard :=
  if s.ref != a.ref || s.madeBy != a.ref.lender || s.receivedBy != a.ref.borrower || s.id.isEmpty then
    gap source "Überlassung derselben Sache zwischen Darlehensgeber und Darlehensnehmer"
  else .all [a.scope source,
    s.transfer.seen a.asOf "Die bestimmte Menge wurde dem Darlehensnehmer tatsächlich überlassen" [source],
    notBefore a.concluded s.transfer source "Die Überlassung erfolgte beim oder nach Abschluss dieses Darlehensvertrags",
    s.goods.classified source, s.goods.positiveQuantity source,
    premise source "Die konkrete Leistung zählt rechtlich als Überlassung aus genau diesem Darlehen"
      s.legallyCountsAsSupplyUnderThisLoan]

inductive RepaymentTime where
  | fixed (due : Moment) (legallyDetermined : Evidence)
  | notDetermined (aTimeForRepaymentWasNotDetermined : Evidence)
  | unknown | disputed
  deriving Repr

inductive TerminationExtent where
  | whole | part (quantity : Datum Nat)
  | unknown | disputed
  deriving Repr

def TerminationExtent.source : TerminationExtent → String
  | .part _ => partialSource
  | _ => wholeSource

def TerminationExtent.quantity (e : TerminationExtent) (goods : Goods) : Option Nat := do
  let supplied ← goods.quantity.value?
  let requested ← match e with | .whole => some supplied | .part q => q.value? | _ => none
  let affected := min requested supplied
  if 0 < affected then some affected else none

def TerminationExtent.valid (e : TerminationExtent) (goods : Goods) (source : String) : Guard :=
  goods.quantity.checked "Maßgebliche Menge als Grundlage der Kündigungsreichweite" [source] fun supplied =>
    match e with
    | .whole => .check "Das gesamte Sachdarlehen ist Gegenstand der Kündigung" (0 < supplied)
    | .part q => q.checked "Konkret bezeichneter Teil der maßgeblichen Menge" [source] fun part =>
        .check "Die Teilkündigung erfasst einen echten Teil der maßgeblichen Menge" (0 < part && part < supplied)
    | .unknown => gap source "Umfang der Kündigung"
    | .disputed => premise source "Umfang der Kündigung ist streitig" .disputed

structure Notice where
  ref : LoanRef
  deliveryId : String
  id : String
  issuer : String
  recipient : String
  declaration : Observation
  receipt : Option Access := none
  extent : TerminationExtent := .unknown
  legallyClassifiedAsTerminationOfThisLoan : Evidence := .unknown
  effectiveAt : Datum Moment := .unknown
  legalRequirementsForThisNoticeRemainMet : Evidence := .unknown
  deriving Repr

def Notice.partiesBound (n : Notice) (a : Agreement) : Bool :=
  (n.issuer == a.ref.lender && n.recipient == a.ref.borrower) ||
  (n.issuer == a.ref.borrower && n.recipient == a.ref.lender)

def Notice.contractIdentity (n : Notice) (a : Agreement) (source : String) : Guard := .all [
  .check "Kündigende Partei und Gegenpartei sind Darlehensgeber und Darlehensnehmer desselben Geschäfts" (n.partiesBound a),
  .fact "Kündigung und konkreter Darlehensvertrag sind einander zugeordnet"
    (if n.ref == a.ref && !n.id.isEmpty then .yes else .no) [source]]

def Notice.contractExtent (n : Notice) (a : Agreement) (source : String) : Guard := .all [
  n.contractIdentity a source,
  match a.subjectMatter with
  | .goods _ agreed => n.extent.valid agreed source
  | _ => gap source "Umfang der Kündigung nach dem vereinbarten Darlehensgegenstand"]

def Notice.identity (n : Notice) (a : Agreement) (s : Delivery) (source : String) : Guard := .all [
  n.contractExtent a source,
  .check "Kündigung und konkrete Darlehensleistung sind einander zugeordnet" (n.deliveryId == s.id)]

def Notice.usage (n : Notice) (a : Agreement) (s : Delivery) : Guard :=
  let source := notificationSource
  .all [n.identity a s source,
    n.declaration.seen a.asOf "Die bezeichnete Kündigungserklärung wurde abgegeben" [source],
    notBefore a.concluded n.declaration source "Die Kündigungserklärung folgt dem Darlehensvertrag",
    premise source "Die abgegebene Erklärung ist als Kündigung dieses Darlehens eingeordnet"
      n.legallyClassifiedAsTerminationOfThisLoan,
    premise source "Weitere Anforderungen für gerade diese Kündigung sind belegt"
      n.legalRequirementsForThisNoticeRemainMet]

def Notice.reaches (n : Notice) (a : Agreement) : Guard × Option Tick :=
  match a.asOf.tick? with
  | none => (gap notificationSource "Prüfzeitpunkt ist im Zugangsmodell darstellbar",none)
  | some asOf => Access.recorded n.receipt n.id n.recipient asOf notificationSource

def Notice.madeAtInReceipt (n : Notice) : Option Tick := do
  match ← n.receipt with
  | .fromReceipt origin => (origin.toStamp? n.id n.recipient).map (·.madeAt)
  | .assessed e => some e.stamp.madeAt

def Notice.maturity (n : Notice) (a : Agreement) (s : Delivery) : Guard :=
  let source := notificationSource
  let (received,receivedAt) := n.reaches a
  .all [n.usage a s, received,
    n.effectiveAt.checked "Rechtlich bestimmte Fälligkeit infolge dieser Kündigung" [source] (fun boundary => .all [
      match receivedAt, n.declaration.when?.bind Moment.tick?, boundary.tick? with
      | some arrival, some sent, some effective => .all [
          (match n.madeAtInReceipt with
           | some independentlyProved => premise source "Feststellungen zur Abgabe derselben Kündigung stimmen überein"
               (if independentlyProved == sent then .yes else .disputed)
           | none => gap source "Abgabezeitpunkt im rechtlich zugeordneten Zugangsbeleg"),
          .check "Abgabe, Zugang und maßgebliche Wirkung sind in dieser Reihenfolge bestimmt"
            (sent ≤ arrival && arrival ≤ effective)]
      | _, _, _ => gap source "Abgabe, Zugang und rechtliche Wirkung dieser Kündigung sind zeitlich zugeordnet",
      notBefore s.transfer (.occurred boundary) source "Die Rückerstattung wird beim oder nach Überlassung der Ware fällig",
      .check "Die aufgrund dieser Kündigung bestimmte Fälligkeit ist erreicht" (boundary.noLaterThan a.asOf)])]

structure Repayment where
  agreement : Agreement
  supplied : Delivery
  timing : RepaymentTime := .unknown
  legallyIndefiniteTerm : Evidence := .unknown
  displacingAgreement : Evidence := .unknown
  notice : Option Notice := none
  deriving Repr

def Repayment.requiresTermination (r : Repayment) : Guard := .all [
  r.supplied.qualifies r.agreement notificationSource,
  match r.timing with
  | .notDetermined established => premise notificationSource "Für die Rückerstattung ist rechtlich keine Zeit bestimmt" established
  | .fixed _ .yes => .bottom
  | .disputed => premise notificationSource "Bestimmung der Rückerstattungszeit ist streitig" .disputed
  | _ => gap notificationSource "Ob die Rückerstattungszeit festgelegt ist"]

def Repayment.defaultPower (r : Repayment) (proposed : Notice) : Guard :=
  let src := proposed.extent.source
  .all [r.agreement.scope src, proposed.contractExtent r.agreement src,
    premise src "Der Sachdarlehensvertrag ist auf unbestimmte Zeit abgeschlossen" r.legallyIndefiniteTerm,
    .deny (premise deviatingSource "Eine konkrete abweichende Abrede verdrängt den gesetzlichen Kündigungsweg"
      r.displacingAgreement)]

def Repayment.explicitDeviation (r : Repayment) : Guard := .all [
  r.agreement.scope deviatingSource,
  premise deviatingSource "Eine rechtlich maßgebliche Abrede verdrängt in diesem Umfang die gesetzliche Kündigungsbefugnis"
    r.displacingAgreement]

def Repayment.mature (r : Repayment) : Guard :=
  let a := r.agreement
  .all [r.supplied.qualifies a returnQuantitySource,
    match r.timing with
    | .fixed boundary verified => .all [
      premise returnQuantitySource "Die bestimmte Rückerstattungszeit gilt für diese Leistung" verified,
      notBefore r.supplied.transfer (.occurred boundary) returnQuantitySource "Bestimmte Fälligkeit liegt beim oder nach der Überlassung",
      .check "Die für die Rückerstattung bestimmte Fälligkeit ist erreicht" (boundary.noLaterThan a.asOf)]
    | .notDetermined verified => .all [
      premise notificationSource "Für die Rückerstattung ist keine Zeit bestimmt" verified,
      match r.notice with
      | some n => n.maturity a r.supplied
      | none => gap notificationSource "Eine wirksame Kündigung durch eine der beiden Parteien ist offen"]
    | .unknown => gap returnQuantitySource "Fälligkeit der Pflicht zur Rückerstattung"
    | .disputed => premise returnQuantitySource "Fälligkeit der Pflicht zur Rückerstattung ist streitig" .disputed]

def Repayment.quantityDue (r : Repayment) : Option Nat :=
  if !r.mature.established then none else
  match r.timing with
  | .fixed _ _ => r.supplied.goods.quantity.value?
  | .notDetermined _ => r.notice.bind (fun n => n.extent.quantity r.supplied.goods)
  | _ => none

def Repayment.dueGoods (r : Repayment) : Option Goods :=
  r.quantityDue.map (fun quantity => {r.supplied.goods with quantity := .found quantity})

structure ReturnedGoods where
  ref : LoanRef
  supplyId : String
  id : String
  supplier : String
  recipient : String
  returned : Observation
  goods : Goods
  countsAsRepaymentOfThisSupply : Evidence := .unknown
  deriving Repr

def ReturnedGoods.scope (p : ReturnedGoods) (r : Repayment) (source : String) : Guard :=
  if p.ref != r.agreement.ref || p.supplyId != r.supplied.id || p.id.isEmpty ||
      p.supplier != r.agreement.ref.borrower || p.recipient != r.agreement.ref.lender then
    gap source "Rückerstattung bezieht sich auf dieselbe Darlehensleistung und dieselben Parteien"
  else .all [r.supplied.qualifies r.agreement source,
    p.returned.seen r.agreement.asOf "Die konkret bezeichnete Rückerstattung hat tatsächlich stattgefunden" [source],
    notBefore r.supplied.transfer p.returned source "Die Rückerstattung erfolgt beim oder nach dem ursprünglichen Erhalt",
    p.goods.classified source, p.goods.positiveQuantity source,
    premise source "Dieser Vorgang zählt rechtlich als Rückerstattung aus der bezeichneten Darlehensleistung"
      p.countsAsRepaymentOfThisSupply]

def ReturnedGoods.sameKind (p : ReturnedGoods) (r : Repayment) : Guard := .all [
  p.scope r returnKindSource, .check "Die Warenart stimmt mit der überlassenen Ware überein" (p.goods.kind == r.supplied.goods.kind)]

def ReturnedGoods.sameQuality (p : ReturnedGoods) (r : Repayment) : Guard := .all [
  p.scope r returnGradeSource, .check "Die Güteklasse stimmt mit der überlassenen Ware überein" (p.goods.quality == r.supplied.goods.quality)]

def ReturnedGoods.sameAmountDue (p : ReturnedGoods) (r : Repayment) : Guard := .all [
  p.scope r returnQuantitySource,
  .check "Die beiden Mengen sind in derselben Einheit erfasst" (p.goods.unit == r.supplied.goods.unit),
  match r.quantityDue, p.goods.quantity.value? with
  | some due, some actual => .check s!"Die fällige Menge {due} und die zurückerstattete Menge {actual} stimmen überein" (due == actual)
  | _, _ => gap returnQuantitySource "Für diese Forderung steht die fällige und tatsächlich geleistete Menge fest"]

structure FeePart where
  feeId : String
  deliveryId : String
  amountOfGoodsAllocated : Datum Nat := .unknown
  legallySeparateRepaymentForThisFee : Evidence := .unknown
  deriving Repr

def FeePart.quantity (segment : FeePart) (a : Agreement) (d : Delivery) : Option Nat := do
  let .agreed feeId .yes _ := a.consideration | none
  let whole ← d.goods.quantity.value?
  let part ← segment.amountOfGoodsAllocated.value?
  if segment.feeId == feeId && segment.deliveryId == d.id && segment.legallySeparateRepaymentForThisFee == .yes &&
    0 < part && part < whole then some part else none

def ReturnedGoods.feePayableByReturn (p : ReturnedGoods) (r : Repayment) (part : Option FeePart := none) : Guard :=
  .all [p.scope r latestFeeSource, r.agreement.feeOwed,
    .check "Zurückerstattete Ware hat die vereinbarte Art und Güte in der passenden Maßeinheit"
      (p.goods.kind == r.supplied.goods.kind && p.goods.quality == r.supplied.goods.quality && p.goods.unit == r.supplied.goods.unit),
    let target := match part with
      | none => r.supplied.goods.quantity.value?
      | some isolated => isolated.quantity r.agreement r.supplied
    match target, p.goods.quantity.value? with
    | some expected, some actual => .check "Der dem konkreten Entgelt zugeordnete Rückerstattungsabschnitt ist erbracht"
        (expected == actual)
    | _, _ => gap latestFeeSource "Umfang und Vollständigkeit des dem Entgelt zugeordneten Rückerstattungsabschnitts"]

private def record (suffix description : String) (a : Agreement) (sources : List String) (check : Guard)
    (event : Option Tick := none) : Branch String :=
  ⟨"commodity-loan-" ++ suffix,sources,a.ref.subject,description,check,if check.established then event else none⟩

def Agreement.findings (a : Agreement) : List (Branch String) :=
  [record "transfer-agreed-fungible-goods" "Der Darlehensgeber ist verpflichtet, die vereinbarte vertretbare Sache zu überlassen."
    a [supplySource] a.owesGoods,
   record "agreed-fee-owed" "Der Darlehensnehmer schuldet das konkret vereinbarte Entgelt."
    a [feeSource] a.feeOwed,
   record "money-outside-commodity-loan-title" "Die Vorschriften über das Sachdarlehen sind auf diese Überlassung von Geld nicht anwendbar."
    a [moneySource] a.moneyExcluded]

def Repayment.findings (r : Repayment) : List (Branch String) :=
  let a := r.agreement
  let spec := match r.dueGoods with
  | some d => s!"Die fällige Rückerstattung betrifft {d.quantity.value?.getD 0} Einheiten der Art {d.kind} in der Güte {d.quality}."
  | none => "Bei bestimmter Fälligkeit schuldet der Darlehensnehmer die Rückerstattung nach gleicher Art, Güte und Menge."
  let event := match r.timing with
  | .fixed date _ => date.tick?
  | .notDetermined _ => r.notice.bind (fun n => n.effectiveAt.value?.bind Moment.tick?)
  | _ => none
  [record "return-same-goods-now-due" spec a [returnKindSource,returnGradeSource,returnQuantitySource] r.mature event,
   record "repayment-depends-on-termination" "Die Fälligkeit der Rückerstattung hängt bei fehlender Zeitbestimmung von einer Kündigung ab."
    a [notificationSource] r.requiresTermination,
   record "contractual-deviation-displaces-default-power" "Eine einschlägige Abrede bestimmt die Kündigung abweichend vom gesetzlichen Regelfall."
    a [deviatingSource] r.explicitDeviation]

def Repayment.powerFinding (r : Repayment) (proposed : Notice) : Branch String :=
  let (suffix, scope) := match proposed.extent with
    | .part _ => ("may-terminate-part", "die vorgeschlagene Teilkündigung")
    | _ => ("may-terminate-whole", "die Kündigung des gesamten Sachdarlehens")
  record suffix s!"Für {proposed.issuer} steht {scope} nach der gesetzlichen Grundregel offen."
    r.agreement [proposed.extent.source] (r.defaultPower proposed)

def ReturnedGoods.findings (p : ReturnedGoods) (r : Repayment) (part : Option FeePart := none) : List (Branch String) :=
  let asOf := p.returned.when?.bind Moment.tick?
  [record "repayment-is-of-same-kind" "Die bezeichnete Rückerstattung entspricht der Art der überlassenen Sache."
    r.agreement [returnKindSource] (p.sameKind r) asOf,
   record "repayment-is-of-same-quality" "Die bezeichnete Rückerstattung entspricht der Güte der überlassenen Sache."
    r.agreement [returnGradeSource] (p.sameQuality r) asOf,
   record "repayment-is-of-due-quantity" "Die zurückerstattete Menge entspricht der fälligen Menge."
    r.agreement [returnQuantitySource] (p.sameAmountDue r) asOf,
   record "fee-due-at-latest-at-repayment" "Das vereinbarte Entgelt ist spätestens mit der bezeichneten Rückerstattung zu zahlen."
    r.agreement [latestFeeSource] (p.feePayableByReturn r part) asOf]

namespace Examples

open Std.Time

private def day (m : Month.Ordinal) (d : Day.Ordinal) : Moment := ⟨PlainDate.ofYearMonthDayClip 2027 m d,0⟩
private def tick (m : Month.Ordinal) (d : Day.Ordinal) : Tick := (day m d).tick?.getD 0
private def key : LoanRef := ⟨"Sachdarlehen G4","Birgit","Yasmin","Weizenlos G4"⟩
private def byWeight : Objects.Classification := {
  subject := key.object
  kind := .corporeal
  excludedByAnotherClassificationRule := .no
  movable := .yes
  usuallyDefinedByCountMeasureOrWeight := .yes
}
private def agreed : Goods := ⟨"Futterweizen", "Handelsklasse R", .gram, .found 100000, .yes⟩
private def supplied : Goods := {agreed with quantity := .found 80000}
private def a : Agreement := ⟨key,day 3 21,.occurred (day 1 4),.goods byWeight agreed,.yes,.yes,
  .agreed "Entgelt E4" .yes (.found 2700)⟩
private def transfer : Delivery := ⟨key,"Überlassung L41",.occurred (day 1 6),key.lender,key.borrower,supplied,.yes⟩
private def fixed : Repayment := ⟨a,transfer,.fixed (day 2 15) .yes,.no,.no,none⟩
private def noTerm : Repayment := ⟨a,transfer,.notDetermined .yes,.yes,.no,none⟩
private def receipt (id who : String) (sent arrived : Tick) : Access :=
  .assessed ⟨id,who,⟨sent,arrived,.yes,.yes⟩,.yes⟩
private def byBorrower : Notice := ⟨key,transfer.id,"Kündigung N4",key.borrower,key.lender,.occurred (day 2 1),
  some (receipt "Kündigung N4" key.lender (tick 2 1) (tick 2 2)),.whole,.yes,.found (day 2 5),.yes⟩
private def byLender : Notice := {byBorrower with
  issuer := key.lender
  recipient := key.borrower
  receipt := some (receipt byBorrower.id key.borrower (tick 2 1) (tick 2 2))
  extent := .part (.found 30000)}
private def cancelled := {noTerm with notice := some byLender}
private def deliveredForty : Delivery := {transfer with goods := {supplied with quantity := .found 40000}}
private def noticeForDelivery := {byLender with extent := .part (.found 40000)}
private def recalledDelivery : Repayment := {noTerm with supplied := deliveredForty,notice := some noticeForDelivery}
private def wronglyDated := {byLender with receipt := some (receipt byLender.id key.borrower (tick 1 31) (tick 2 2))}
private def returned : ReturnedGoods :=
  ⟨key,transfer.id,"Rückerstattung W4",key.borrower,key.lender,.occurred (day 2 20),supplied,.yes⟩
private def partReturned : ReturnedGoods := {returned with goods := {supplied with quantity := .found 30000}}
private def partialFee : FeePart := ⟨"Entgelt E4",transfer.id,.found 30000,.yes⟩
private def openBy (g : Guard) : Bool := !g.established && !g.established false

set_option maxHeartbeats 13000000
set_option maxRecDepth 8192

theorem property_scope_and_fee_require_the_exact_transfer_and_agreement :
  a.owesGoods.established = true ∧ a.feeOwed.established = true ∧
  ({a with consideration := .gratuitous .yes}.feeOwed).established false = true ∧
  openBy ({a with consideration := .gratuitous .no}.feeOwed) = true ∧
  ({a with subjectMatter := .money .yes}.moneyExcluded).established = true ∧
  ({a with subjectMatter := .money .yes}.owesGoods).established false = true ∧
  openBy ({a with subjectMatter := .money .no}.owesGoods) = true ∧
  ({a with subjectMatter := .goods {byWeight with usuallyDefinedByCountMeasureOrWeight := .no} agreed}.owesGoods).established false = true := by decide

theorem fixed_or_terminated_claim_matures_only_for_the_delivered_or_called_quantity :
  fixed.quantityDue = some 80000 ∧
  ({fixed with agreement := {a with asOf := day 2 14}}.mature).established false = true ∧
  noTerm.requiresTermination.established = true ∧ openBy noTerm.mature = true ∧
  ({noTerm with notice := some byBorrower}.quantityDue) = some 80000 ∧
  cancelled.quantityDue = some 30000 ∧
  ({cancelled with agreement := {a with asOf := day 2 4}}.mature).established false = true ∧
  openBy ({cancelled with notice := some wronglyDated}.mature) = true ∧
  ({cancelled with notice := some {byLender with issuer := "Unbeteiligte Dritte"}}.mature).established false = true := by decide

theorem partial_termination_can_cover_all_delivered_goods_when_part_of_more_was_promised :
  (recalledDelivery.defaultPower noticeForDelivery).established = true ∧
  recalledDelivery.mature.established = true ∧ recalledDelivery.quantityDue = some 40000 ∧
  ({recalledDelivery with supplied := {deliveredForty with goods := {supplied with quantity := .found 39000}}}.quantityDue) = some 39000 ∧
  ({recalledDelivery with notice := some {noticeForDelivery with extent := .part (.found 100000)}}.mature).established false = true := by decide

theorem indefinite_agreement_gives_default_power_even_before_actual_delivery :
  (noTerm.defaultPower byBorrower).established = true ∧
  (noTerm.defaultPower byLender).established = true ∧
  ({noTerm with supplied := {transfer with transfer := .absent}}.defaultPower byBorrower).established = true ∧
  ({noTerm with displacingAgreement := .yes}.defaultPower byBorrower).established false = true ∧
  ({noTerm with displacingAgreement := .yes}.defaultPower byLender).established false = true ∧
  ({noTerm with displacingAgreement := .yes}.explicitDeviation).established = true ∧
  openBy ({noTerm with displacingAgreement := .unknown}.defaultPower byLender) = true ∧
  (noTerm.defaultPower {byLender with extent := .part (.found 100000)}).established false = true := by decide

theorem same_quantity_does_not_make_a_different_product_or_grade_sufficient :
  (returned.sameKind fixed).established = true ∧
  (returned.sameQuality fixed).established = true ∧
  (returned.sameAmountDue fixed).established = true ∧
  ({returned with goods := {supplied with kind := "Roggen"}}.sameKind fixed).established false = true ∧
  ({returned with goods := {supplied with quality := "Handelsklasse T"}}.sameQuality fixed).established false = true ∧
  (partReturned.sameAmountDue fixed).established false = true ∧
  (partReturned.sameAmountDue cancelled).established = true := by decide

theorem actual_repayment_sets_fee_latest_date_even_ahead_of_fixed_maturity :
  (returned.feePayableByReturn fixed).established = true ∧
  ({returned with returned := .occurred (day 1 17)}.feePayableByReturn fixed).established = true ∧
  ({returned with returned := .absent}.feePayableByReturn fixed).established false = true ∧
  (partReturned.feePayableByReturn fixed).established false = true ∧
  (partReturned.feePayableByReturn cancelled (some partialFee)).established = true ∧
  openBy (partReturned.feePayableByReturn cancelled (some {partialFee with feeId := "Anderes Entgelt"})) = true := by decide

private def demo (id description : String) (given : Agreement) (findings : List (Branch String)) : PackageCase :=
  ⟨"commodity-loan-" ++ id,description,findings,given.asOf.tick?,[],[]⟩

def cases : List PackageCase := [
  demo "agreed-fungible-wheat" "Vereinbart ist die Überlassung beweglicher Handelsware, die nach Gewicht bestimmt wird. Die Parteien vereinbaren ein Darlehensentgelt von 27 Euro."
    a a.findings,
  demo "unentgeltliche-ware" "Für dieselbe Handelsware wird ausdrücklich ein unentgeltliches Sachdarlehen geschlossen."
    a {a with consideration := .gratuitous .yes}.findings,
  demo "credit-of-money" "Gegenstand des Vertrags ist nachweislich die Überlassung von Geld."
    a {a with subjectMatter := .money .yes}.findings,
  demo "commodity-character-uncertain" "Die Geldüberlassung ist verneint. Die Vertretbarkeit einer bestimmten Sache ist noch ungeklärt."
    a {a with subjectMatter := .money .no}.findings,
  demo "fixed-term-and-actually-supplied-quantity" "80 der vereinbarten 100 Kilogramm werden tatsächlich überlassen. Die bestimmte Rückerstattungszeit ist erreicht."
    a (fixed.findings ++ returned.findings fixed),
  demo "no-date-and-no-proven-notice" "Der Zeitpunkt der Rückerstattung ist nicht festgelegt. Eine konkrete Kündigung bleibt offen."
    a noTerm.findings,
  demo "whole-notice-by-borrower" "Die Darlehensnehmerin kündigt das ganze Darlehen. Die Kündigung geht der anderen Partei zu und die rechtlich bestimmte Fälligkeit ist erreicht."
    a (({noTerm with notice := some byBorrower} : Repayment).findings ++ [noTerm.powerFinding byBorrower]),
  demo "partial-notice-by-lender" "Die Darlehensgeberin kündigt für 30 der tatsächlich ausgegebenen 80 Kilogramm. Der Teil wird bei bestimmter Fälligkeit in passender Qualität zurückerstattet."
    a (cancelled.findings ++ [noTerm.powerFinding byLender] ++ partReturned.findings cancelled (some partialFee)),
  demo "partial-termination-covers-delivered-part" "Von vereinbarten 100 Kilogramm sind 40 überlassen. Die wirksame Teilkündigung erfasst genau die bereits gelieferten 40 Kilogramm."
    a (recalledDelivery.findings ++ [recalledDelivery.powerFinding noticeForDelivery]),
  demo "inconsistent-time-of-notice" "Für dieselbe Kündigung widersprechen sich der Abgabezeitpunkt im gesonderten Zugangsbeleg und in der Erklärungsgeschichte."
    a {cancelled with notice := some wronglyDated}.findings,
  demo "default-power-before-delivery" "Der auf unbestimmte Zeit geschlossene Vertrag besteht. Die vereinbarte Sache ist noch nicht überlassen."
    a [{noTerm with supplied := {transfer with transfer := .absent}}.powerFinding byLender],
  demo "different-agreed-termination-rule" "Eine konkret festgestellte Vereinbarung verdrängt den gesetzlichen Kündigungsweg."
    a (({noTerm with displacingAgreement := .yes} : Repayment).findings ++
      [{noTerm with displacingAgreement := .yes}.powerFinding byLender,
       {noTerm with displacingAgreement := .yes}.powerFinding byBorrower]),
  demo "same-weight-different-grade" "Die Rückerstattung hat das richtige Gewicht, jedoch eine ausdrücklich andere Güte."
    a ({returned with goods := {supplied with quality := "Handelsklasse T"}}.findings fixed),
  demo "same-weight-different-kind" "Die Rückerstattung hat das richtige Gewicht und die zugeordnete Güte, betrifft aber eine andere Art Handelsware."
    a ({returned with goods := {supplied with kind := "Roggen"}}.findings fixed),
  demo "repayment-ahead-of-the-determined-date" "Die vollständige tatsächliche Rückerstattung erfolgt mit Zustimmung vor der bestimmten Rückerstattungszeit."
    a ({returned with returned := .occurred (day 1 17)}.findings fixed)]

end Examples

def package : Package := ⟨"commodity-loan", "Sachdarlehen, Kündigung und Entgelt nach §§ 607–609 BGB", Examples.cases⟩

end GermanLegalLean.BGB.CommodityLoan
