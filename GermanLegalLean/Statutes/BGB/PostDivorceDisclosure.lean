import GermanLegalLean.Statutes.BGB.PostDivorceCare
import GermanLegalLean.Statutes.BGB.AccountingAndSwornStatements

namespace GermanLegalLean.BGB.PostDivorceDisclosure

open FamilySupport
open PostDivorceCare (ClaimKey Review)
open KinshipAndParentage (Event)
open AccountingAndSwornStatements (DutyKey Inventory AffidavitCase AmendmentCase CostCase)

abbrev reciprocalSource := "bgb.1580.1.reciprocal-disclosure-of-income-and-assets-on-request"
abbrev necessarySource := "bgb.1580.2.disclosure-needed-for-determining-right-or-duty"
abbrev evidenceSource := "bgb.1580.2.income-evidence-including-employer-certificates-on-request"
abbrev repeatSource := "bgb.1580.2.repeated-disclosure-before-two-years-only-with-credible-material-change"
abbrev inventorySource := "bgb.1580.2.corresponding-inventory-under-260"
abbrev oathSource := "bgb.1580.2.corresponding-sworn-completeness-of-inventory"
abbrev judicialSource := "bgb.1580.2.corresponding-judicial-amendment-of-affidavit"
abbrev costSource := "bgb.1580.2.corresponding-allocation-of-affidavit-taking-costs"

inductive Topic where
  | income | assets
  deriving BEq, Repr

def Topic.label : Topic → String
  | .income => "Einkünfte"
  | .assets => "Vermögen"

structure Inquiry where
  support : ClaimKey
  requesting : String
  responding : String
  topic : Topic
  coverage : String
  deriving BEq, Repr

def Inquiry.bound (d : Inquiry) (r : Review) (source : String) : Guard :=
  if d.support != r.key then gap source "Die Auskunft dient demselben Unterhaltsverhältnis der konkret geschiedenen Ehegatten"
  else .all [r.scope source,
    .check "Die Auskunft wird zwischen zwei verschiedenen Ehegatten der bezeichneten aufgelösten Ehe verlangt"
      (d.support.marriage.contains d.requesting && d.support.marriage.contains d.responding && d.requesting != d.responding),
    if d.coverage.isEmpty then gap source "Der konkret geprüfte sachliche und zeitliche Umfang der Auskunft ist bezeichnet"
    else .top]

structure Receipt where
  inquiry : Inquiry
  act : String
  received : Event
  legallyEffectiveRequestForThisSpecificScope : Evidence := .unknown
  followsDivorceFinalityWithinSameTick : Evidence := .unknown
  deriving Repr

def Receipt.bound (d : Receipt) (i : Inquiry) (r : Review) (source : String) : Guard :=
  if d.inquiry != i then gap source "Das konkret zugegangene Verlangen gehört zu genau diesen Personen und dieser Auskunftsfrage"
  else .all [i.bound r source,
    if d.act.isEmpty then gap source "Das konkrete Auskunftsverlangen ist bezeichnet" else .top,
    d.received.byCutoff source "Das bezeichnete Verlangen ist dem auskunftspflichtigen anderen Ehegatten rechtlich zugegangen"
      r.claimedAt,
    fact source "Das zugeordnete Verlangen betrifft wirksam den konkret bezeichneten sachlichen und zeitlichen Auskunftsumfang"
      d.legallyEffectiveRequestForThisSpecificScope,
    match d.received.time,r.ruling.legallyEffectiveFinality.time with
    | some receipt,some divorced =>
      if divorced == receipt then
        fact source "Der Zugang des konkreten Auskunftsverlangens lag innerhalb derselben Zeitmarke nach Scheidungsrechtskraft"
          d.followsDivorceFinalityWithinSameTick
      else .check "Das konkret nach § 1580 beurteilte Verlangen wurde seit Eintritt der Scheidungsrechtskraft wirksam"
        (divorced < receipt)
    | _,_ => gap source "Scheidungsrechtskraft und konkreter Zugangszeitpunkt sind rechtlich zueinander eingeordnet"]

inductive MaterialDevelopmentKind where
  | substantiallyHigherEarnings
  | furtherAssetsAcquired
  deriving BEq, Repr

structure MaterialDevelopment where
  inquiry : Inquiry
  facts : String
  kind : MaterialDevelopmentKind
  since : Tick
  developmentCrediblyEstablished : Evidence := .unknown
  happenedAfterPreviousDisclosureWithinSameTick : Evidence := .unknown
  deriving Repr

def MaterialDevelopment.supportsEarlierRepetition (a : MaterialDevelopment) (i : Inquiry) (old requested : Tick) : Guard :=
  if a.inquiry != i then gap repeatSource "Glaubhaftmachung gehört genau zu diesem wiederholt in Anspruch genommenen Auskunftspflichtigen"
  else .all [
    if a.facts.isEmpty then gap repeatSource "Die konkret zur Glaubhaftmachung vorgetragenen Tatsachen sind bezeichnet" else .top,
    (if old == a.since then fact repeatSource "Die glaubhaft gemachte Entwicklung lag innerhalb derselben Zeitmarke nach der früheren Auskunft"
       a.happenedAfterPreviousDisclosureWithinSameTick
     else .check "Die glaubhaft gemachte Änderung liegt nach der früheren Auskunft" (old < a.since)),
    .check "Die Änderung ist bereits für den Zeitpunkt des Wiederholungsverlangens glaubhaft gemacht" (a.since ≤ requested),
    fact repeatSource (match a.kind with
      | .substantiallyHigherEarnings => "Spätere wesentlich höhere Einkünfte des Auskunftspflichtigen sind im konkreten Fall glaubhaft gemacht"
      | .furtherAssetsAcquired => "Späterer Erwerb weiteren Vermögens des Auskunftspflichtigen ist im konkreten Fall glaubhaft gemacht")
      a.developmentCrediblyEstablished]

structure PriorDisclosure where
  inquiry : Inquiry
  previousDisclosure : String
  supplied : Event
  legallyCountsAsPriorDisclosureForThisScope : Evidence := .unknown
  secondYearElapsedFrom : Tick
  expirationDateLegallyCalculated : Evidence := .unknown
  priorDisclosureProvedBeforeNewRequestWithinSameTick : Evidence := .unknown
  credibleDevelopments : List MaterialDevelopment := []
  absenceOfAnyLegallySufficientCredibleDevelopmentEstablished : Evidence := .unknown
  deriving Repr

def PriorDisclosure.assessDevelopment (p : PriorDisclosure) (old requested : Tick) (a : MaterialDevelopment) : Guard :=
  let other := p.credibleDevelopments.filter fun b =>
    a.inquiry == b.inquiry && a.facts == b.facts && a.kind == b.kind && a.since == b.since
  let outcomes := other.map (·.supportsEarlierRepetition p.inquiry old requested)
  if outcomes.any (·.established) && outcomes.any (·.established false) then
    fact repeatSource "Gegenläufige Beurteilungen betreffen dieselbe behauptete wirtschaftliche Änderung" .disputed
  else a.supportsEarlierRepetition p.inquiry old requested

def PriorDisclosure.credibleChange (p : PriorDisclosure) (old requested : Tick) : Guard :=
  let relevant := p.credibleDevelopments.filter (·.inquiry == p.inquiry)
  .any ((relevant.map (p.assessDevelopment old requested)) ++
    [fact repeatSource "Eine weitere rechtlich genügende Glaubhaftmachung einer nachträglichen Änderung bleibt möglich"
      (absentEvidence p.absenceOfAnyLegallySufficientCredibleDevelopmentEstablished)])

def PriorDisclosure.allowsNew (p : PriorDisclosure) (d : Receipt) (r : Review) : Guard :=
  if p.inquiry != d.inquiry then
    gap repeatSource "Frühere Auskunft und Wiederholungsverlangen beziehen sich auf genau den betroffenen Gegenstand und dieselben Rollen"
  else if p.legallyCountsAsPriorDisclosureForThisScope != .yes || p.supplied.occurred != .yes then
    fact repeatSource "Eine einschlägige vorangegangene Auskunft ist für den konkret betroffenen Teil bestätigt"
      (if p.legallyCountsAsPriorDisclosureForThisScope == .disputed || p.supplied.occurred == .disputed then .disputed
       else .unknown)
  else match p.supplied.time,d.received.time with
  | some supplied,some requested =>
    if p.supplied.occurred == .yes && requested < supplied then
      fact repeatSource "Die als frühere Auskunft bezeichnete Leistung liegt nachweislich nach dem konkreten Verlangen" .disputed
    else if p.expirationDateLegallyCalculated == .yes && p.secondYearElapsedFrom ≤ supplied then
      fact repeatSource "Frühere Auskunft und bestätigtes Ablaufdatum der Zweijahresfrist widersprechen sich" .disputed
    else .all [
      if p.previousDisclosure.isEmpty then gap repeatSource "Die rechtlich maßgebliche frühere Auskunft ist bezeichnet" else .top,
      p.supplied.byCutoff repeatSource "Der konkret Verpflichtete hatte dem Berechtigten diese Auskunft bereits tatsächlich erteilt"
        r.claimedAt,
      fact repeatSource "Die frühere Angabe gilt für genau diesen sachlichen Auskunftsumfang als rechtlich maßgebliche frühere Auskunft"
        .yes,
      (if supplied == requested then
        fact repeatSource "Die Auskunft ging innerhalb derselben Zeitmarke vor dem Wiederholungsverlangen zu"
          p.priorDisclosureProvedBeforeNewRequestWithinSameTick
       else .check "Die soweit maßgebliche frühere Auskunft liegt vor dem konkret geprüften Wiederholungsverlangen" (supplied < requested)),
      .any [
        (if p.expirationDateLegallyCalculated == .yes then .all [
           fact repeatSource "Das Ende der Zweijahresfrist ist für die konkrete frühere Auskunft rechtlich berechnet" .yes,
           .check "Die Zweijahresfrist war beim Zugang des Wiederholungsverlangens abgelaufen" (p.secondYearElapsedFrom ≤ requested)]
         else fact repeatSource "Das gesetzliche Zweijahresende ist für diese frühere Auskunft rechtlich bestimmt"
           (if p.expirationDateLegallyCalculated == .disputed then .disputed else .unknown)),
        p.credibleChange supplied requested]]
  | _,_ => gap repeatSource "Frühere Auskunft und Wiederholungsverlangen sind in der maßgeblichen zeitlichen Reihenfolge belegt"

inductive InquiryHistory where
  | firstRequest (absenceOfPriorDisclosureOnThisScopeEstablished : Evidence)
  | repeat (previous : PriorDisclosure)
  | unknown | disputed
  deriving Repr

structure Disclosure where
  inquiry : Inquiry
  demand : Receipt
  purposeRelevantToAscertainSupportClaimOrObligation : Evidence := .unknown
  history : InquiryHistory := .unknown
  deriving Repr

def Disclosure.purpose (d : Disclosure) (r : Review) : Guard := .all [
  d.inquiry.bound r necessarySource,
  fact necessarySource "Die konkret verlangte Information ist zur Feststellung eines Unterhaltsanspruchs oder einer Unterhaltsverpflichtung erforderlich"
    d.purposeRelevantToAscertainSupportClaimOrObligation]

def Disclosure.repeatAllows (d : Disclosure) (r : Review) : Guard :=
  match d.history with
  | .firstRequest verified =>
    fact repeatSource "Eine rechtlich wirksame frühere Auskunft zu genau diesem Umfang ist ausdrücklich ausgeschlossen"
      (if verified == .no then .unknown else verified)
  | .repeat p => p.allowsNew d.demand r
  | .unknown => gap repeatSource "Vorherige Angabe und Anwendbarkeit der Zweijahresgrenze sind rechtlich geklärt"
  | .disputed => fact repeatSource "Die maßgebliche Auskunftsvorgeschichte ist streitig" .disputed

def Disclosure.owed (d : Disclosure) (r : Review) : Guard := .all [
  d.demand.bound d.inquiry r reciprocalSource,d.purpose r,d.repeatAllows r]

def Disclosure.key (d : Disclosure) : DutyKey := ⟨d.demand.act,d.inquiry.responding,d.inquiry.requesting,d.inquiry.coverage⟩

def Disclosure.rules (d : Disclosure) (r : Review) : List (Branch String) :=
  [emit "post-divorce-mutual-disclosure-on-specific-request" d.demand.act
      s!"Der befragte frühere Ehegatte muss über {d.inquiry.topic.label} im konkret erforderlichen Umfang Auskunft geben."
      [reciprocalSource,necessarySource,repeatSource] (d.owed r) d.demand.received.time,
   emit "post-divorce-no-renewal-bar-to-specific-disclosure" d.demand.act
      "Dem rechtlich zugeordneten Auskunftsverlangen steht die konkret geprüfte Zweijahresregel nicht entgegen."
      [repeatSource] (.all [d.demand.bound d.inquiry r repeatSource,d.repeatAllows r]) d.demand.received.time]

inductive VoucherKind where
  | employerCertificate (employer : String) (pertainsToProvedEmployment : Evidence)
  | otherIncomeEvidence (particularProof : String) (materialToIncomeAmount : Evidence)
  deriving Repr

inductive VoucherBasis where
  | asPartOfCurrentDisclosure
  | stillDueUnderIdentifiedEarlierRequest (earlier : String) (stillOwedOnSameIncomeIssue : Evidence)
  | unknown | disputed
  deriving Repr

structure VoucherDemand where
  receipt : Receipt
  kind : VoucherKind
  basis : VoucherBasis
  deriving Repr

def VoucherDemand.owed (v : VoucherDemand) (d : Disclosure) (r : Review) : Guard := .all [
  v.receipt.bound d.inquiry r evidenceSource,d.purpose r,
  .check "Der Beleg bezieht sich auf die Höhe der Einkünfte" (d.inquiry.topic == .income),
  (match v.basis with
   | .asPartOfCurrentDisclosure => d.owed r
   | .stillDueUnderIdentifiedEarlierRequest old verified => .all [
     if old.isEmpty then gap evidenceSource "Das frühere für die Belege rechtlich maßgebliche Verlangen ist bezeichnet" else .top,
     fact evidenceSource "Die Vorlage der konkreten Belege zur weiterhin bestehenden früheren Einkommensauskunft ist rechtlich geschuldet"
       verified]
   | .unknown => gap evidenceSource "Der rechtlich geprüfte Bezug des Belegverlangens zur aktuellen oder früheren Auskunft ist bestimmt"
   | .disputed => fact evidenceSource "Der fortbestehende Beleganspruch ist streitig" .disputed),
  match v.kind with
  | .employerCertificate employer correct => .all [
    if employer.isEmpty then gap evidenceSource "Der ausstellende Arbeitgeber ist bezeichnet" else .top,
    fact evidenceSource "Die verlangte Bescheinigung betrifft die konkret geprüfte Beschäftigung und Entgelthöhe" correct]
  | .otherIncomeEvidence record correct => .all [
    if record.isEmpty then gap evidenceSource "Der konkret verlangte Einkommensbeleg ist bezeichnet" else .top,
    fact evidenceSource "Der konkret zugeordnete Beleg ist für die Prüfung der Einkommenshöhe erforderlich" correct]]

def VoucherDemand.rule (v : VoucherDemand) (d : Disclosure) (r : Review) : Branch String :=
  emit "post-divorce-vouchers-for-proved-income-owed-on-request" v.receipt.act
    "Der auskunftspflichtige frühere Ehegatte hat auf dieses Verlangen die konkreten Belege über die Höhe der Einkünfte vorzulegen."
    [reciprocalSource,evidenceSource] (v.owed d r) v.receipt.received.time

structure InventoryReview where
  inventory : Inventory
  affidavit : Option AffidavitCase := none
  amendment : Option AmendmentCase := none
  takingCosts : Option CostCase := none
  inventoryPresentedBeforeOathRequestWithinSameTick : Evidence := .unknown
  deriving Repr

def InventoryReview.qualified (i : InventoryReview) (d : Disclosure) (r : Review) : Guard :=
  if i.inventory.key != d.key || i.inventory.asOf != r.claimedAt then
    gap inventorySource "Bestandsverzeichnis gehört genau zur konkret geprüften Auskunftsbeziehung und zu ihrem Bewertungszeitraum"
  else .all [d.owed r,i.inventory.scope AccountingAndSwornStatements.inventorySource]

def InventoryReview.affidavitWithBoundInventory (i : InventoryReview) : Option AffidavitCase :=
  i.affidavit.map fun a => {a with basis := .inventory i.inventory}

def InventoryReview.owesOath (i : InventoryReview) (d : Disclosure) (r : Review) : Guard := .all [
  i.qualified d r,
  match i.affidavitWithBoundInventory with
  | some a => .all [a.statutorilyOwed,
    match i.inventory.listRecord.selected,a.demand.selected with
    | some list,some demand =>
      if list.communicated.atTime == demand.request.atTime then
        fact oathSource "Das Verzeichnis wurde innerhalb derselben Zeitmarke vor dem darauf bezogenen Verlangen vorgelegt"
          i.inventoryPresentedBeforeOathRequestWithinSameTick
      else .check "Das wirksame Verlangen nach Versicherung liegt nach Vorlage des geprüften Verzeichnisses"
        (list.communicated.atTime < demand.request.atTime)
    | _,_ => gap oathSource "Verlangen und konkret vorgelegtes Bestandsverzeichnis sind zeitlich nachvollziehbar zugeordnet"]
  | none => gap oathSource "Anlass für Sorgfaltszweifel und wirksames Verlangen nach der Bestandsversicherung sind geprüft"]

def InventoryReview.courtPower (i : InventoryReview) (d : Disclosure) (r : Review) : Guard := .all [
  i.owesOath d r,
  match i.affidavitWithBoundInventory,i.amendment with
  | some a,some order =>
    if a.ref != order.affidavit.ref then gap judicialSource "Das Gericht prüft genau die bezeichnete Bestandsversicherung"
    else ({order with affidavit := a} : AmendmentCase).mayAmend
  | _,_ => gap judicialSource "Zuständiges Gericht und die zu ändernde Versicherung sind konkret geprüft"]

def InventoryReview.appliedAmendment (i : InventoryReview) (d : Disclosure) (r : Review) : Guard := .all [
  i.courtPower d r,
  match i.affidavitWithBoundInventory,i.amendment with
  | some a,some order => ({order with affidavit := a} : AmendmentCase).effective
  | _,_ => gap judicialSource "Der konkret zugeordnete Änderungsbeschluss ist tatsächlich ergangen"]

def InventoryReview.accruedCosts (i : InventoryReview) (d : Disclosure) (r : Review) : Guard := .all [
  i.owesOath d r,
  match i.affidavitWithBoundInventory,i.takingCosts with
  | some a,some fees =>
    if a.ref != fees.affidavit.ref then
      gap costSource "Die Kosten der tatsächlichen Abnahme gehören genau zu der verlangten und aufgenommenen Versicherung"
    else ({fees with affidavit := a} : CostCase).takingCharges
  | _,_ => gap costSource "Tatsächliche Abnahme genau der verlangten Versicherung und konkret hierfür entstandene Kosten sind belegt"]

def InventoryReview.rules (i : InventoryReview) (d : Disclosure) (r : Review) : List (Branch String) :=
  let source := AccountingAndSwornStatements.inventorySource
  let oath := AccountingAndSwornStatements.inventoryOathSource
  let change := AccountingAndSwornStatements.amendmentSource
  let costs := AccountingAndSwornStatements.costsSource
  let t := some r.claimedAt
  [emit "post-divorce-inventory-required-for-eligible-information" d.inquiry.coverage
      "Der rechtlich bestimmte Bestand ist für die konkrete Auskunft durch ein Verzeichnis anzugeben."
      [inventorySource,source] (i.qualified d r) t,
   emit "post-divorce-swear-completeness-of-inventory-at-required-time" d.inquiry.coverage
      "Der Auskunftspflichtige muss auf das bezeichnete Verlangen hin den Bestand zu Protokoll an Eides statt versichern."
      [oathSource,oath,AccountingAndSwornStatements.trivialInventorySource] (i.owesOath d r) t,
   emit "post-divorce-court-may-amend-the-inventory-oath" d.inquiry.coverage
      "Das bezeichnete Gericht kann eine den Umständen entsprechende Änderung der Versicherung beschließen."
      [judicialSource,change] (i.courtPower d r) t,
   emit "post-divorce-court-amendment-of-the-inventory-oath-effective" d.inquiry.coverage
      "Der genau zugeordnete gerichtliche Beschluss zur Änderung der Versicherung ist tatsächlich wirksam."
      [judicialSource,change] (i.appliedAmendment d r) t,
   emit "post-divorce-requester-bears-oath-taking-costs" d.inquiry.requesting
      "Wer die rechtswirksam begehrte Versicherung verlangt, trägt die Kosten ihrer Abnahme."
      [costSource,costs] (i.owesOath d r) t,
   emit "post-divorce-oath-taking-costs-actually-incurred" d.inquiry.requesting
      "Der Auskunftsuchende trägt die tatsächlich entstandenen und für diese Abnahme belegten Kosten."
      [costSource,costs] (i.accruedCosts d r) t]

end GermanLegalLean.BGB.PostDivorceDisclosure
