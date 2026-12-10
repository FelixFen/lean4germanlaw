import GermanLegalLean.Statutes.BGB.RelativeSupport
import GermanLegalLean.Statutes.BGB.AccountingAndSwornStatements

namespace GermanLegalLean.BGB.RelativeCommunityDisclosure

open FamilySupport
open RelativeSupport (AtClaim Review Kinship NeedReview Measured)
open MarriageImpediments (Key)
open KinshipAndParentage (Event)
open AccountingAndSwornStatements (DutyKey Inventory AffidavitCase AmendmentCase CostCase)

abbrev communitySource := "bgb.1604.1.entire-joint-property-attributed-to-the-relative-debtor"
abbrev dualSource := "bgb.1604.2.both-sides-needy-comparable-kinships-deemed-on-both-sides"
abbrev disclosureSource := "bgb.1605.1.1.lineal-relatives-must-provide-required-income-and-asset-information"
abbrev vouchersSource := "bgb.1605.1.2.requested-evidence-of-income-including-employer-records"
abbrev inventorySource := "bgb.1605.1.3.corresponding-inventory-under-260"
abbrev oathSource := "bgb.1605.1.3.corresponding-affidavit-under-260"
abbrev courtSource := "bgb.1605.1.3.corresponding-court-amendment-under-261"
abbrev feesSource := "bgb.1605.1.3.corresponding-taking-costs-under-261"
abbrev repeatSource := "bgb.1605.2.1.two-year-limitation-and-credible-material-change"

structure Community where
  context : AtClaim
  marriage : Key
  otherSpouse : String
  pool : String
  marriageFormed : Event
  communityBegan : Event
  lawfullyInThatMarriageAtTheClaimedTime : Evidence := .unknown
  stillLivingInThisSpecificGueterCommunityAtTheClaimedTime : Evidence := .unknown
  deriving Repr

def Community.applies (c : Community) (k : Kinship) (r : Review) : Guard :=
  if !c.context.matches r || c.pool.isEmpty ||
      !c.marriage.contains r.key.debtor || !c.marriage.contains c.otherSpouse || c.otherSpouse == r.key.debtor then
    gap communitySource "Der Unterhaltspflichtige und sein Ehegatte sind genau dieser Gütergemeinschaft und Anspruchszeit zugeordnet"
  else .all [k.lineal r,
    .check "Die konkret bezeichnete Ehe verbindet beide Personen der Gütergemeinschaft" !c.marriage.marriage.isEmpty,
    c.marriageFormed.byCutoff communitySource "Die Ehe wurde bis zum konkret untersuchten Unterhaltszeitpunkt geschlossen" r.claimedAt,
    c.communityBegan.byCutoff communitySource "Genau diese Gütergemeinschaft bestand bereits im konkret geprüften Zeitraum" r.claimedAt,
    (match c.marriageFormed.time,c.communityBegan.time with
     | some marriage,some began =>
       if marriage ≤ began then .top
       else fact communitySource "Die behauptete Wirkung der Gütergemeinschaft liegt vor dem Beginn der konkret zugeordneten Ehe" .disputed
     | _,_ => gap communitySource "Beginn der Gütergemeinschaft und Eheschließung sind zeitlich koordiniert"),
    fact communitySource "Der Unterhaltspflichtige war zum Zeitpunkt der Unterhaltsfrage mit dem konkret bezeichneten Ehegatten rechtlich verheiratet"
      c.lawfullyInThatMarriageAtTheClaimedTime,
    fact communitySource "Der Unterhaltspflichtige lebte gerade zu diesem Zeitpunkt in derselben rechtlich zugeordneten Gütergemeinschaft"
      c.stillLivingInThisSpecificGueterCommunityAtTheClaimedTime]

structure PoolValue where
  context : AtClaim
  pool : String
  total : Measured
  measurementRepresentsWholeRelevantCommunityEstate : Evidence := .unknown
  deriving Repr

def PoolValue.applies (v : PoolValue) (c : Community) (k : Kinship) (r : Review) : Guard :=
  if !v.context.matches r || v.pool != c.pool then
    gap communitySource "Die bewertete Gesamtgutsmasse gehört genau zu dieser Gütergemeinschaft und demselben Zeitpunkt"
  else .all [c.applies k r,v.total.checked r communitySource "Gesamtwert des maßgeblichen Gesamtguts",
    fact communitySource "Der rechtlich ermittelte Wert umfasst das ganze maßgebliche Gesamtgut"
      v.measurementRepresentsWholeRelevantCommunityEstate]

def PoolValue.cents (v : PoolValue) (c : Community) (k : Kinship) (r : Review) : Option Nat :=
  if (v.applies c k r).established then some v.total.cents else none

structure AnotherSide where
  pool : String
  otherReview : Review
  otherKinship : Kinship
  otherNeed : NeedReview
  mappedRelationshipsAreTheLegallyRelevantOnes : Evidence := .unknown
  deriving Repr

def AnotherSide.applies (a : AnotherSide) (c : Community) (k : Kinship) (n : NeedReview) (r : Review) : Guard :=
  if a.pool != c.pool || a.otherReview.key.debtor != c.otherSpouse || a.otherReview.claimedAt != r.claimedAt then
    gap dualSource "Der Unterhaltsbedarf auf der anderen Seite gehört zum Ehegatten und zu demselben Gesamtgut und Leistungszeitpunkt"
  else .all [c.applies k r,n.needy k r,a.otherNeed.needy a.otherKinship a.otherReview,
    (if (k.degree r).isSome && (a.otherKinship.degree a.otherReview).isSome then .top
     else gap dualSource "Die beiden maßgeblichen geradlinigen Verwandtschaftsgrade sind für dieselbe Zeit bestimmt"),
    fact dualSource "Die beiden festgestellten Verwandtschaftsverhältnisse sind die rechtlich einschlägigen Grundlagen für die Unterhaltsbemessung aus dem gemeinsamen Gesamtgut"
      a.mappedRelationshipsAreTheLegallyRelevantOnes]

def Community.rules (c : Community) (k : Kinship) (n : NeedReview) (r : Review)
    (value : Option PoolValue := none) (other : Option AnotherSide := none) : List (Branch String) :=
  let time := some r.claimedAt
  [emit "family-maintenance-joint-estate-as-though-it-belonged-to-the-debtor" r.key.portion
    "Für den gesetzlich geprüften Verwandtenunterhalt wird das gesamte konkret zugeordnete Gesamtgut so berücksichtigt, als gehörte es dem Verpflichteten."
    [communitySource] (c.applies k r) time] ++
  value.toList.map (fun v => emit "quantified-whole-joint-estate-for-maintenance" c.pool
    s!"Der rechtlich zugeordnete Bestand für diese Zurechnung beträgt {v.total.cents} Cent."
    [communitySource] (v.applies c k r) time) ++
  other.toList.map (fun a =>
    let person := if a.otherReview.key.creditor == r.key.creditor then
        "Dieselbe bedürftige Person wird mit ihrem jeweiligen Verwandtschaftsverhältnis behandelt."
      else "Die konkret bezeichneten Bedürftigen werden jeweils mit ihrem rechtlich einschlägigen Verhältnis behandelt."
    emit "two-sided-needs-use-their-mapped-kinship-for-both-spouses" c.pool
      (person ++ " Diese Beziehungen werden im Gesamtgutvergleich gegenüber beiden Ehegatten zugrunde gelegt.")
      [dualSource,communitySource] (a.applies c k n r) time)

inductive DisclosureTopic where
  | income | assets
  deriving BEq, Repr

structure Inquiry where
  support : RelativeSupport.Key
  requester : String
  respondent : String
  topic : DisclosureTopic
  coverage : String
  deriving BEq, Repr

def Inquiry.bound (i : Inquiry) (k : Kinship) (r : Review) (source : String) : Guard :=
  if i.support != r.key || i.coverage.isEmpty ||
      !((i.requester == r.key.creditor && i.respondent == r.key.debtor) ||
        (i.requester == r.key.debtor && i.respondent == r.key.creditor)) then
    gap source "Beteiligte, Gegenstand und gesetzlicher Unterhaltsbezug sind für genau dieses gegenseitige Auskunftsverlangen bestimmt"
  else k.lineal r

def Inquiry.dutyKey (i : Inquiry) : DutyKey :=
  let subject := match i.topic with | .income => "Einkünfte " | .assets => "Vermögen "
  let prefixLength := String.mk (List.replicate i.support.caseId.toList.length 'x')
  ⟨subject ++ prefixLength ++ "/" ++ i.support.caseId ++ i.support.portion,i.respondent,i.requester,i.coverage⟩

structure Receipt where
  inquiry : Inquiry
  act : String
  received : Event
  legallyEffectiveForThisScope : Evidence := .unknown
  deriving Repr

def Receipt.bound (q : Receipt) (i : Inquiry) (k : Kinship) (r : Review) (source : String) : Guard :=
  if q.inquiry != i || q.act.isEmpty then gap source "Das konkrete Rechtsverlangen gehört demselben Auskunftsgegenstand und denselben Rollen an"
  else .all [i.bound k r source,
    q.received.byCutoff source "Das konkrete Verlangen ist der auskunftspflichtigen Person bis zum Bewertungsstand rechtlich zugegangen" r.examinedAt,
    fact source "Dieses Verlangen betrifft den genau bezeichneten rechtlich relevanten Auskunftsgegenstand"
      q.legallyEffectiveForThisScope]

inductive EconomicChange where
  | substantiallyHigherIncome | furtherAssets
  deriving BEq, Repr

structure Development where
  inquiry : Inquiry
  reference : String
  kind : EconomicChange
  occurredAt : Tick
  crediblyDemonstratedByNewRequestForThisPerson : Evidence := .unknown
  occursAfterPriorDisclosureWithinSameTick : Evidence := .unknown
  deriving Repr

def Development.applies (a : Development) (i : Inquiry) (old next : Tick) : Guard :=
  if a.inquiry != i || a.reference.isEmpty then gap repeatSource "Die konkret behauptete Änderung betrifft dieselbe auskunftspflichtige Person"
  else .all [
    .check "Die später glaubhaft beurteilte Entwicklung ist zum Zeitpunkt des Wiederholungsverlangens bereits eingetreten"
      (a.occurredAt ≤ next),
    (if old == a.occurredAt then fact repeatSource "Die Entwicklung lag innerhalb derselben Marke nach der früheren Auskunft"
        a.occursAfterPriorDisclosureWithinSameTick
     else .check "Der wesentlich höhere Einkünfte- oder weitere Vermögenserwerb lag nach der früheren Auskunft" (old < a.occurredAt)),
    fact repeatSource
      (match a.kind with | .substantiallyHigherIncome => "Wesentlich höhere Einkünfte sind konkret und rechtzeitig glaubhaft gemacht"
                         | .furtherAssets => "Erwerb weiteren Vermögens ist konkret und rechtzeitig glaubhaft gemacht")
      a.crediblyDemonstratedByNewRequestForThisPerson]

structure PriorDisclosure where
  inquiry : Inquiry
  reference : String
  effectiveDisclosure : Event
  legallyCountsForSameSubject : Evidence := .unknown
  secondYearFirstElapsedAt : Tick
  cutoffLegallyCalculatedForThisDisclosure : Evidence := .unknown
  priorBeforeRepeatWithinSameTick : Evidence := .unknown
  changes : List Development := []
  noFurtherCrediblyEstablishedChange : Evidence := .unknown
  deriving Repr

def Development.contradicts (a b : Development) (old : Tick) : Bool :=
  let opposite := fun x y : Evidence => (x == .yes && y == .no) || (x == .no && y == .yes)
  opposite a.crediblyDemonstratedByNewRequestForThisPerson b.crediblyDemonstratedByNewRequestForThisPerson ||
  (a.crediblyDemonstratedByNewRequestForThisPerson == .yes && b.crediblyDemonstratedByNewRequestForThisPerson == .yes &&
    (a.occurredAt != b.occurredAt || (a.occurredAt == old &&
      opposite a.occursAfterPriorDisclosureWithinSameTick b.occursAfterPriorDisclosureWithinSameTick)))

def PriorDisclosure.credibleChange (p : PriorDisclosure) (old next : Tick) : Guard :=
  let relevant := p.changes.filter (fun a => a.inquiry == p.inquiry)
  let scope := match p.noFurtherCrediblyEstablishedChange with
    | .yes => .check "Einkommens- und Vermögensänderungen sind für dieses Verlangen abschließend geprüft" false
    | .disputed => fact repeatSource "Vollständigkeit der Prüfung glaubhafter Veränderungen ist streitig" .disputed
    | _ => gap repeatSource "Eine weitere nachträgliche glaubhafte Änderung bleibt möglich"
  let groups := (relevant.map (fun a => (a.reference,a.kind))).eraseDups
  .any (groups.map (fun id =>
    let evidence := relevant.filter (fun a => (a.reference,a.kind) == id)
    if evidence.any (fun a => evidence.any (fun b => a.contradicts b old)) then
      fact repeatSource "Derselbe konkrete Veränderungsvortrag enthält widersprüchliche Daten oder rechtliche Beurteilungen" .disputed
    else .any (evidence.map (·.applies p.inquiry old next))) ++ [scope])

def PriorDisclosure.allows (p : PriorDisclosure) (q : Receipt) : Guard :=
  if p.inquiry != q.inquiry || p.reference.isEmpty then gap repeatSource "Die frühere Auskunft hat denselben Umfang sowie dieselben beteiligten Rollen"
  else
    match p.effectiveDisclosure.time,q.received.time with
    | some old,some next => .all [
      p.effectiveDisclosure.byCutoff repeatSource "Die konkrete frühere Auskunft wurde wirksam erteilt" next,
      fact repeatSource "Die frühere Auskunft zählt rechtlich für denselben von der Wiederholung betroffenen Teil"
        p.legallyCountsForSameSubject,
      (if old == next then
        fact repeatSource "Die frühere Auskunft wurde innerhalb derselben Marke vor dem Wiederholungsverlangen erteilt"
          p.priorBeforeRepeatWithinSameTick
       else if old < next then .top
       else fact repeatSource "Die bezeichnete frühere Auskunft liegt zeitlich nach dem Wiederholungsverlangen" .disputed),
      .any [
        (if p.cutoffLegallyCalculatedForThisDisclosure == .yes then
          if p.secondYearFirstElapsedAt ≤ old then
            fact repeatSource "Der bestätigte erste Zeitpunkt nach zwei Jahren liegt bei oder vor der früheren Auskunft" .disputed
          else .check "Die rechtlich bestimmte Zweijahresgrenze ist beim erneuten Verlangen bereits erreicht"
            (p.secondYearFirstElapsedAt ≤ next)
         else fact repeatSource "Die rechtlich bestimmte Zweijahresgrenze ist für diese tatsächlich erteilte Auskunft festgestellt"
           (if p.cutoffLegallyCalculatedForThisDisclosure == .disputed then .disputed else .unknown)),
        p.credibleChange old next]]
    | _,_ => gap repeatSource "Vorherige Auskunft und gezieltes neues Auskunftsverlangen sind zeitlich bestimmt"

inductive EarlierInformation where
  | noPriorDisclosureForThisScope (completelyChecked : Evidence)
  | prior (p : PriorDisclosure)
  | unknown
  deriving Repr

def EarlierInformation.fits (h : EarlierInformation) (q : Receipt) : Guard :=
  match h with
  | .noPriorDisclosureForThisScope e =>
    fact repeatSource "Eine frühere Auskunft für genau diesen wiederholt geprüften Umfang ist nach vollständiger Prüfung ausgeschlossen"
      (if e == .no then .unknown else e)
  | .prior p => p.allows q
  | .unknown => gap repeatSource "Bestehen, Gegenstand und Zeitpunkt einer früheren Auskunft sind für diese Frage geklärt"

structure Disclosure where
  inquiry : Inquiry
  receipt : Receipt
  necessaryToDetermineTheConcreteSupportRightOrDuty : Evidence := .unknown
  history : EarlierInformation := .unknown
  deriving Repr

def Disclosure.owed (a : Disclosure) (k : Kinship) (r : Review) : Guard := .all [
  a.receipt.bound a.inquiry k r disclosureSource,
  fact disclosureSource "Die Auskunft ist im bezeichneten Umfang zur Feststellung eines konkreten Unterhaltsanspruchs oder einer Verpflichtung erforderlich"
    a.necessaryToDetermineTheConcreteSupportRightOrDuty,
  a.history.fits a.receipt]

inductive VoucherBasis where
  | presentDisclosure
  | stillOwedEarlier (document : String) (legallyBoundToThisIncome : Evidence)
  | unknown
  deriving Repr

structure VoucherDemand where
  receipt : Receipt
  document : String
  establishesTheRelevantIncomeAmount : Evidence := .unknown
  basis : VoucherBasis := .unknown
  deriving Repr

def VoucherDemand.owed (v : VoucherDemand) (d : Disclosure) (k : Kinship) (r : Review) : Guard := .all [
  v.receipt.bound d.inquiry k r vouchersSource,
  .check "Die konkret verlangten Belege betreffen Einkünfte" (d.inquiry.topic == .income),
  (if v.document.isEmpty then gap vouchersSource "Einkommensbeleg oder Arbeitgeberbescheinigung ist bezeichnet" else .top),
  fact vouchersSource "Die bezeichnete Bescheinigung oder der andere Beleg betrifft die Höhe der konkret maßgeblichen Einkünfte"
    v.establishesTheRelevantIncomeAmount,
  match v.basis with
  | .presentDisclosure => d.owed k r
  | .stillOwedEarlier old e =>
    if old.isEmpty then gap vouchersSource "Die vorangegangene noch unerfüllte Einkommensauskunft ist bezeichnet"
    else fact vouchersSource "Gerade diese Unterlagen sind je nach festgestellter früherer Einkommensauskunft weiterhin rechtlich geschuldet" e
  | .unknown => gap vouchersSource "Der Beleganspruch ist mit der aktuell oder bereits früher konkret geschuldeten Einkommensauskunft verbunden"]

structure InventoryBridge where
  inventory : Inventory
  affidavit : Option AffidavitCase := none
  correction : Option AmendmentCase := none
  costs : Option CostCase := none
  listBeforeOathRequestWithinSameTick : Evidence := .unknown
  deriving Repr

def InventoryBridge.scope (b : InventoryBridge) (a : Disclosure) (k : Kinship) (r : Review) : Guard :=
  if b.inventory.key != a.inquiry.dutyKey || r.examinedAt < b.inventory.asOf then
    gap inventorySource "Das Verzeichnis gehört genau zu dieser Auskunftspflicht, denselben Rollen und dem maßgeblichen Zeitpunkt"
  else .all [a.owed k r,
    a.receipt.received.byCutoff inventorySource "Das bezogene Verlangen war beim Verzeichnisstand bereits zugegangen" b.inventory.asOf,
    b.inventory.scope AccountingAndSwornStatements.inventorySource]

def InventoryBridge.boundAffidavit (b : InventoryBridge) : Option AffidavitCase := b.affidavit.map
  (fun a => {a with basis := .inventory b.inventory})

def InventoryBridge.owesOath (b : InventoryBridge) (a : Disclosure) (k : Kinship) (r : Review) : Guard := .all [
  b.scope a k r,
  match b.boundAffidavit with
  | some o =>
    if o.ref.key != b.inventory.key || o.ref.theme != .inventory || r.examinedAt < o.asOf then
      gap oathSource "Das bezeichnete Bestandsversicherungsverlangen gehört zur selben Auskunft und wird bis zum geprüften Stand untersucht"
    else .all [o.statutorilyOwed,
      match b.inventory.listRecord.selected,o.demand.selected with
      | some list,some demand =>
        if list.communicated.atTime == demand.request.atTime then
          fact oathSource "Das Verzeichnis wurde innerhalb derselben Zeitmarke vor dem Verlangen nach Versicherung vorgelegt"
            b.listBeforeOathRequestWithinSameTick
        else .check "Das Wirksamwerden des Verlangens liegt nach Vorlage des konkret betroffenen Verzeichnisses"
          (list.communicated.atTime < demand.request.atTime)
      | _,_ => gap oathSource "Vorlage des konkreten Verzeichnisses und das spätere Versicherungsverlangen sind zeitlich gebunden"]
  | none => gap oathSource "Die konkrete Versicherung und ihre gesetzlichen Voraussetzungen sind festgestellt"]

def InventoryBridge.court (b : InventoryBridge) (a : Disclosure) (k : Kinship) (r : Review) :
    Guard × Guard :=
  match b.boundAffidavit,b.correction with
  | some oath,some order =>
    if oath.ref == order.affidavit.ref then
      let linked : AmendmentCase := {order with affidavit := oath}
      let base := b.owesOath a k r
      (.all [base,linked.mayAmend],.all [base,linked.effective])
    else (gap courtSource "Die Änderungsakte betrifft dieselbe konkrete Versicherung",
      gap courtSource "Der wirksame Beschluss zur selben Versicherung ist zugeordnet")
  | _,_ => (gap courtSource "Die bezeichnete gerichtliche Änderung und Versicherung sind nachgewiesen",
      gap courtSource "Der rechtlich wirksame gerichtliche Änderungsbeschluss wurde im Prüfzeitraum festgestellt")

def InventoryBridge.actualCosts (b : InventoryBridge) (a : Disclosure) (k : Kinship) (r : Review) : Guard :=
  match b.boundAffidavit,b.costs with
  | some oath,some charges =>
    if oath.ref == charges.affidavit.ref then
      .all [b.owesOath a k r,({charges with affidavit := oath} : CostCase).takingCharges]
    else gap feesSource "Die Kostenakte gehört genau zur bezeichneten Versicherung und Abnahme"
  | _,_ => gap feesSource "Tatsächliche Abnahme und konkrete rechtlich festgestellte Abnahmekosten sind belegt"

def Disclosure.rules (a : Disclosure) (k : Kinship) (r : Review)
    (vouchers : Option VoucherDemand := none) (bridge : Option InventoryBridge := none) : List (Branch String) :=
  let target := a.inquiry.coverage
  let when := a.receipt.received.time
  [emit "lineal-relatives-must-disclose-needed-income-or-asset-information" target
    "Die verpflichtete Person hat die für die Unterhaltsfrage konkret erforderliche Auskunft zu erteilen."
    [disclosureSource,repeatSource] (a.owed k r) when,
   emit "lineal-relatives-repeat-within-two-years-subject-to-credible-change" target
    "Die gesetzliche Zweijahresgrenze steht dem konkret bezeichneten erneuten oder ersten Auskunftsverlangen nicht entgegen."
    [repeatSource] (.all [a.receipt.bound a.inquiry k r repeatSource,a.history.fits a.receipt]) when] ++
  vouchers.toList.map (fun v =>
    emit "evidence-of-the-amount-of-income-including-employer-certificates" v.document
      "Der konkret erforderliche Beleg über die Höhe der Einkünfte ist auf das wirksame Verlangen vorzulegen."
      [vouchersSource,disclosureSource] (v.owed a k r) v.receipt.received.time) ++
  bridge.toList.flatMap (fun b =>
    let oathRequestDate := b.affidavit.bind (fun a => a.demand.selected.map (·.request.atTime))
    let orderDate := b.correction.bind (fun a => a.order.selected.map (·.adopted.atTime))
    let incurredDate := b.costs.bind (fun a => a.fees.selected.map (·.incurred.atTime))
    [emit "lineal-relatives-corresponding-inventory" target
       "Der konkret zugeordnete Bestand ist entsprechend § 260 durch ein Verzeichnis mitzuteilen."
       [inventorySource] (b.scope a k r) when,
     emit "lineal-relatives-corresponding-inventory-affidavit" target
       "Bei den nachgewiesenen Sorgfaltszweifeln besteht auf Verlangen eine Pflicht zur eidesstattlichen Versicherung."
       [oathSource] (b.owesOath a k r) oathRequestDate,
     emit "lineal-relatives-corresponding-power-to-correct-affidavit" target
       "Das zuständige Gericht kann die bezeichnete Änderung der Versicherung beschließen."
       [courtSource] (b.court a k r).1 none,
     emit "lineal-relatives-corresponding-effective-court-correction" target
       "Die der Versicherung konkret zugeordnete Änderung ist durch wirksamen Beschluss festgestellt."
       [courtSource] (b.court a k r).2 orderDate,
     emit "lineal-relatives-corresponding-requester-bears-taking-costs" a.inquiry.requester
       "Die gesetzliche Kostentragung für die Abnahme der geschuldeten Versicherung trifft die verlangende Person."
       [feesSource] (b.owesOath a k r) none,
     emit "lineal-relatives-corresponding-affidavit-costs-actually-incurred" a.inquiry.requester
       "Wer die Abnahme verlangt, trägt die für diese Versicherung rechtlich zugeordneten tatsächlich angefallenen Abnahmekosten."
       [feesSource] (b.actualCosts a k r) incurredDate])

end GermanLegalLean.BGB.RelativeCommunityDisclosure
