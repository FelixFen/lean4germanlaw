import GermanLegalLean.Statutes.BGB.TestamentaryLegacyObjectExtent
import GermanLegalLean.Statutes.BGB.RentCharges

namespace GermanLegalLean.BGB.TestamentaryLegacyJointCharges

open InheritanceAcceptance (Observed)
open TestamentaryLegacyAllocation (ScopeKey)
open TestamentaryLegacyAllocation.Burden (RoleAt)
open TestamentaryLegacyObjectExtent (Item Reading)
open TestamentaryLegacyObjectExtent.MortgageSatisfaction (Priority)
open MortgageEstablishmentAndScope (Money)
open Std.Internal (Rat mkRat)

abbrev shareSource := "bgb.2168.1.1.satisfaction-for-estate-parcel-in-proportion-to-whole-charge"
abbrev valueSource := "bgb.2168.1.2.rank-adjusted-value-at-transfer"
abbrev outsideSource := "bgb.2168.2.1.corresponding-rules-with-qualified-duty-to-outside-parcel-owner"
private abbrev transferSource := "bgb.2166.1.2.value-at-legatees-acquisition-of-title"
private abbrev seniorSource := "bgb.2166.1.2.deduct-encumbrances-ranking-ahead-of-the-mortgage"
private abbrev groupSource := "bgb.2167.1.proportional-limit-for-mortgage-shared-with-other-estate-land"
private abbrev satisfactionSource := "bgb.2166.1.1.legatees-duty-to-heir-to-satisfy-creditor-within-land-value"

private def premise (label : String) (evidence : Evidence) (refs : List String) : Guard :=
  .fact label evidence refs

private def missing (label : String) (refs : List String) : Guard := premise label .unknown refs
private def disputed (label : String) (refs : List String) : Guard := premise label .disputed refs

private def identified (matched : Bool) (label : String) (refs : List String) : Guard :=
  if matched then .top else missing label refs

private def complete (label : String) (evidence : Evidence) (refs : List String) : Guard :=
  premise label (if evidence == .no then .unknown else evidence) refs

private def unique (names : List String) : Bool := names.all (!·.isEmpty) && names.eraseDups.length == names.length

private def report (id subject outcome : String) (refs : List String) (g : Guard)
    (time : Option Tick := none) : Branch String :=
  ⟨id, refs.eraseDups, subject, outcome, g, if g.established then time else none⟩

inductive ChargeKind where
  | groundCharge | rentCharge | other | unknown | disputed
  deriving BEq, Repr

structure ChargeKey where
  clause : ScopeKey
  right : String
  creditor : String
  deriving BEq, Repr

structure Parcel where
  right : ChargeKey
  estateOpening : Tick
  id : String
  position : String
  burdenedAtOpening : Evidence := .unknown
  belongsToEstate : Evidence := .unknown
  owner : String := ""
  ownerAtOpening : Evidence := .unknown
  deriving Repr

structure Group where
  key : ChargeKey
  kind : ChargeKind
  exactKindAndSameJointRight : Evidence := .unknown
  listComplete : Evidence := .unknown
  parcels : List Parcel := []
  deriving Repr

def Group.qualified (g : Group) (i : Item) (refs : List String) : Guard := .all [
  i.land refs, i.estateItem refs,
  identified (g.key.clause == i.s.key) "Gemeinsames Grundpfandrecht betrifft genau diese Vermächtnisklausel" refs,
  .check "Gemeinsames Recht und die bezeichnete Gläubigerperson sind identifiziert"
    (!g.key.right.isEmpty && !g.key.creditor.isEmpty),
  premise "Rechtsart, Gläubiger und Einheit des gemeinsamen Grundpfandrechts sind beim Erbfall bestimmt"
    g.exactKindAndSameJointRight refs,
  match g.kind with
  | .groundCharge => .top
  | .rentCharge => .top
  | .other => .bottom
  | .unknown => missing "Geprüft ist eine Gesamtgrundschuld oder Gesamtrentenschuld" refs
  | .disputed => disputed "Rechtsart des bezeichneten Gesamtrechts ist streitig" refs]

private def Group.positions (g : Group) (parcel : String) : List Parcel :=
  g.parcels.filter (fun p => p.id == parcel && p.right == g.key && p.estateOpening == g.key.clause.fall)

private def Group.withParcelEvidence (g : Group) (parcel label : String) (refs : List String)
    (review : Parcel → Guard) : Guard :=
  match g.positions parcel with
  | [] => missing label refs
  | [p] => review p
  | _ => disputed "Mehrere Akten ordnen dasselbe Grundstück demselben Gesamtrecht beim Erbfall zu" refs

def Parcel.linked (p : Parcel) (g : Group) (refs : List String) : Guard := .all [
  identified (p.right == g.key && p.estateOpening == g.key.clause.fall)
    "Diese Grundstücksposition betrifft dasselbe Gesamtrecht zum Erbfall" refs,
  .check "Grundstück und Position des Gesamtrechts darauf sind konkret bezeichnet"
    (!p.id.isEmpty && !p.position.isEmpty),
  premise "Das Prüfgrundstück ist beim Erbfall mit gerade diesem Gesamtrecht belastet" p.burdenedAtOpening refs]

def Group.subjectParcel (g : Group) (i : Item) (refs : List String) : Guard :=
  g.withParcelEvidence i.id "Belastungsposition des vermachten Nachlassgrundstücks ist festgestellt" refs
    (fun p => .all [p.linked g refs,
      match p.belongsToEstate with
      | .no => if i.partOfEstateAtOpening == .yes then
          disputed "Widerspruch zur Nachlasszugehörigkeit desselben Grundstücks beim Erbfall" refs
        else .bottom
      | e => premise "Dieses belastete vermachte Grundstück gehört zur Erbschaft" e refs])

def Group.completeEntries (g : Group) (refs : List String) : Guard := .all [
  complete "Sämtliche beim Erbfall mit demselben Gesamtrecht belasteten Grundstücke sind erfasst" g.listComplete refs,
  (if unique (g.parcels.map (·.id)) then .top else disputed "Doppelte oder unbestimmte Grundstückspositionen" refs),
  .all (g.parcels.map (·.linked g refs))]

def Group.estateOnly (g : Group) (i : Item) : Guard :=
  let refs := [shareSource]
  let others := ((g.parcels.map (·.id)).eraseDups).filter (· != i.id)
  let belongs := others.map fun parcel => g.withParcelEvidence parcel
    "Prüfakte für das weitere mit demselben Gesamtrecht belastete Grundstück beim Erbfall" refs fun p =>
      .all [p.linked g refs, premise "Dieses belastete Grundstück gehört beim Erbfall zur Erbschaft" p.belongsToEstate refs]
  let outside := Guard.any (others.map fun parcel => g.withParcelEvidence parcel
    "Prüfakte für das weitere mit demselben Gesamtrecht belastete Grundstück beim Erbfall" refs fun p =>
      .all [p.linked g refs, .deny (premise "Dieses Grundstück gehört beim Erbfall zur Erbschaft" p.belongsToEstate refs)])
  if outside.established then .bottom
  else if (g.completeEntries refs).established then
    .all [.check "Mindestens zwei Grundstücke tragen das Gesamtrecht" (2 ≤ g.parcels.length), .all belongs]
  else g.completeEntries refs

inductive DutyObligee where
  | owner | predecessor | unknown | disputed
  deriving Repr

structure OutsideDuty where
  key : ChargeKey
  parcel : String
  obligation : String
  testator : String
  creditorToSatisfy : String
  obligee : String
  relation : DutyObligee
  ownerAtOpening : String
  assessedAt : Tick
  holdsAtOpening : Evidence := .unknown
  predecessorOfOwner : Evidence := .unknown
  deriving Repr

def OutsideDuty.qualified (d : OutsideDuty) (g : Group) (i : Item) : Guard :=
  let refs := [outsideSource]
  g.withParcelEvidence d.parcel "Das konkret gegenüber einem Eigentümer betroffene weitere Grundstück ist festzustellen" refs
    (fun p => .all [
      identified (d.key == g.key && d.testator == i.s.key.testator && d.creditorToSatisfy == g.key.creditor &&
          d.assessedAt == i.s.key.fall && d.ownerAtOpening == p.owner)
        "Pflichtakte muss denselben Erblasser, Erbfall, Rechtsinhaber und Eigentümer des anderen Grundstücks betreffen" refs,
      .check "Verpflichtungsgrund, Bezugsberechtigter und das vom vermachten verschiedene Grundstück sind bezeichnet"
        (!d.obligation.isEmpty && !d.obligee.isEmpty && !p.owner.isEmpty && d.parcel != i.id),
      p.linked g refs,
      .deny (premise "Das andere Grundstück gehört zur Erbschaft" p.belongsToEstate refs),
      premise "Die bezeichnete Person ist beim Erbfall Eigentümer des anderen Grundstücks" p.ownerAtOpening refs,
      (match d.relation with
       | .owner => .check "Der Erblasser ist gerade dem anderen Grundstückseigentümer verpflichtet" (d.obligee == p.owner)
       | .predecessor => .all [.check "Rechtsvorgänger ist vom jetzigen Eigentümer unterschieden" (d.obligee != p.owner),
           premise "Genau der Pflichtgläubiger ist ein Rechtsvorgänger dieses Eigentümers" d.predecessorOfOwner refs]
       | .unknown => missing "Bezug der Verpflichtung zu Eigentümer oder Rechtsvorgänger des anderen Grundstücks" refs
       | .disputed => disputed "Rechtlich erheblicher Bezug des Verpflichteten zum anderen Grundstück ist streitig" refs),
      premise "Der Erblasser ist zum Erbfall gerade diesem Empfänger gegenüber zur Befriedigung des bezeichneten Gläubigers verpflichtet"
        d.holdsAtOpening refs])

structure ValuationKey where
  right : ChargeKey
  transfer : String
  time : Tick
  deriving BEq, Repr

structure Transfer where
  right : ChargeKey
  act : String
  recipient : String
  observed : Observed := {}
  titleAcquiredInFulfillment : Evidence := .unknown
  deriving Repr

def Transfer.qualified (t : Transfer) (g : Group) (i : Item) (legatee : String) : Guard :=
  let refs := [valueSource, transferSource]
  .all [identified (t.right == g.key && t.recipient == legatee)
      "Eigentumsvollzug in Erfüllung gerade dieser Klausel und für diesen Vermächtnisnehmer" refs,
    .check "Konkreter Vollzug des Eigentumswechsels ist identifiziert" !t.act.isEmpty,
    premise "Tatsächlicher rechtlich wirksamer Eigentumsübergang in Erfüllung dieses Vermächtnisses ist bestimmt"
      t.titleAcquiredInFulfillment refs,
    if t.observed.occurred == .yes then .all [t.observed.byTime "Belegter Eigentumsübergang" i.s.asOf refs,
      match t.observed.time with
      | some atTime => .check "Vollzug liegt beim oder nach dem Erbfall" (i.s.key.fall ≤ atTime)
      | none => missing "Maßgeblicher Vollzugszeitpunkt" refs]
    else premise "Beobachtung des tatsächlichen Eigentumswechsels" t.observed.occurred refs]

def Transfer.key? (t : Transfer) : Option ValuationKey := do
  let atTime ← t.observed.time
  pure ⟨t.right, t.act, atTime⟩

structure RankReview where
  key : ValuationKey
  parcel : String
  comparedPosition : String
  otherRight : String
  priority : Priority
  rankAndContinuance : Evidence := .unknown
  deduction : Option Money := none
  deductionAtValuation : Evidence := .unknown
  deriving Repr

structure ValueAtTransfer where
  key : ValuationKey
  parcel : String
  position : String
  owner : String
  gross : Money
  valueAndOwnerAtPoint : Evidence := .unknown
  stillAffectedBySameRight : Evidence := .unknown
  ranking : List RankReview := []
  seniorListComplete : Evidence := .unknown
  deriving Repr

def ValueAtTransfer.seniorSum (v : ValueAtTransfer) : Nat := v.ranking.foldl (fun sum r =>
  if r.priority == .senior then sum + (r.deduction.map (·.units) |>.getD 0) else sum) 0

def ValueAtTransfer.net (v : ValueAtTransfer) : Nat := v.gross.units - v.seniorSum

private def RankReview.qualified (r : RankReview) (v : ValueAtTransfer) : Guard :=
  let refs := [valueSource, seniorSource]
  .all [identified (r.key == v.key && r.parcel == v.parcel && r.comparedPosition == v.position)
      "Rangakte betrifft genau dieses Grundstück, die Bezugsposition und den Wertzeitpunkt" refs,
    .check "Andere Belastung ist gegenüber dem zu bewertenden Gesamtrecht gesondert bezeichnet"
      (!r.otherRight.isEmpty && r.otherRight != r.comparedPosition),
    premise "Die relative Ranglage und der Bestand der anderen Belastung sind am Bewertungsstichtag belegt"
      r.rankAndContinuance refs,
    match r.priority with
    | .senior => .all [premise "Abzugsbetrag zum identischen Wertstichtag ist rechtlich ermittelt" r.deductionAtValuation refs,
        match r.deduction with
        | some money => .check "Abzugsbetrag und Wert des Grundstücks sind in derselben Einheit bestimmt"
            (money.currencyUnit == v.gross.currencyUnit)
        | none => missing "Festgestellter Abzugsbetrag zur vorrangigen Belastung" refs]
    | .sameOrJunior => .top
    | .unknown => missing "Rangverhältnis zur Belastung des Grundstücks" refs
    | .disputed => disputed "Rangverhältnis zur Belastung ist streitig" refs]

def ValueAtTransfer.qualified (v : ValueAtTransfer) (p : Parcel) (k : ValuationKey) (i : Item)
    (legatee currency : String) : Guard :=
  let refs := [valueSource, transferSource, seniorSource]
  if v.key != k || v.parcel != p.id || v.position != p.position then
    missing "Stichtagsbezogene Wertakte für diese Belastung des bezeichneten Grundstücks" refs
  else .all [
    premise "Wert und Eigentümerstellung sind am belegten Vollzugsstichtag rechtlich festgestellt"
      v.valueAndOwnerAtPoint refs,
    (if v.owner.isEmpty then missing "Eigentümer zur Zeit der Bewertung" refs
     else if v.parcel == i.id && v.owner != legatee && v.valueAndOwnerAtPoint == .yes then
       disputed "Stichtagsbezogene Wertakte und belegter Vollzug weisen unterschiedliche Eigentümer aus" refs
     else .top),
    premise "Dieselbe Gesamtbelastung besteht auf diesem Grundstück auch zum Wertstichtag" v.stillAffectedBySameRight refs,
    .check "Betrag und Grundstückswerte sind in derselben benannten Einheit bestimmt"
      (!currency.isEmpty && v.gross.currencyUnit == currency),
    complete "Alle konkret vorrangigen Belastungen sind einzeln belegt" v.seniorListComplete refs,
    (if unique (v.ranking.map (·.otherRight)) then .top else
       disputed "Eine Belastung darf im Rangabzug nicht mehrfach verrechnet werden" refs),
    .all (v.ranking.map (·.qualified v)),
    (if v.seniorSum ≤ v.gross.units then .top else
       missing "Negativer Rohwert nach Rangabzug liegt außerhalb dieses Quotenmodells" refs)]

inductive Measure where
  | groundChargeAmount | rentChargePayment (payment : String) | outsideDutyAmount (obligation : String)
  | unknown | disputed
  deriving Repr

structure AmountFile where
  key : ValuationKey
  measure : Measure
  base : Money
  baseLegallyEstablished : Evidence := .unknown
  deriving Repr

inductive MixedQuota where
  | includedParcels (names : List String) (correspondingExtentEstablished : Evidence)
  | noAdditionalLimit (legallyEstablished : Evidence)
  | unknown | disputed
  deriving Repr

inductive Path where
  | estateOnly | outsideDuty
  deriving BEq, Repr

structure Facts where
  item : Item
  group : Group
  heir : String
  legatee : String
  heirRole : Option RoleAt := none
  legateeRole : Option RoleAt := none
  reading : Reading
  transfer : Option Transfer := none
  measure : Option AmountFile := none
  values : List ValueAtTransfer := []
  outsideDuty : Option OutsideDuty := none
  mixedQuota : MixedQuota := .unknown
  deriving Repr

private def Facts.refs (path : Path) : List String :=
  match path with
  | .estateOnly => [shareSource, valueSource]
  | .outsideDuty => [outsideSource, satisfactionSource, groupSource, transferSource, seniorSource]

def Facts.pathGuard (f : Facts) (path : Path) : Guard :=
  let refs := Facts.refs path
  .all [f.group.qualified f.item refs, f.group.subjectParcel f.item refs,
    match path with
    | .estateOnly => f.group.estateOnly f.item
    | .outsideDuty =>
      match f.outsideDuty with
      | some duty => duty.qualified f.group f.item
      | none => missing "Beim Erbfall bestehende Befriedigungspflicht gegenüber Eigentümer oder Rechtsvorgänger des anderen Grundstücks" refs]

def Facts.defaultBasis (f : Facts) (path : Path) : Guard :=
  let refs := Facts.refs path
  let role (record : Option RoleAt) (who : String) (k : TestamentaryLegacyAllocation.Burden.Role) :=
    match record with
    | some row => row.isRole f.item.s who f.item.s.asOf k refs
    | none => missing s!"Nachgewiesene Rolle von {who} in diesem Innenverhältnis" refs
  .all [f.pathGuard path,
    .check "Erbe und Vermächtnisnehmer sind für dieses Innenverhältnis getrennt bezeichnet"
      (!f.heir.isEmpty && !f.legatee.isEmpty && f.heir != f.legatee),
    role f.heirRole f.heir .heir, role f.legateeRole f.legatee .legatee,
    f.reading.defaultDirection f.item.s .groupShare f.group.key.right refs]

def Facts.valuationKey (f : Facts) : Option ValuationKey := f.transfer.bind Transfer.key?

private def Facts.valueRows (f : Facts) (parcel : String) (key : ValuationKey) : List ValueAtTransfer :=
  f.values.filter (fun row => row.parcel == parcel && row.key == key)

def Facts.valueOf? (f : Facts) (parcel : String) (key : ValuationKey) : Option ValueAtTransfer :=
  match f.valueRows parcel key with
  | [row] => some row
  | _ => none

def Facts.valueReview (f : Facts) (k : ValuationKey) (currency parcel : String) : Guard :=
  let refs := [valueSource, transferSource, seniorSource]
  f.group.withParcelEvidence parcel s!"Belastungsposition des Grundstücks {parcel} beim Erbfall" refs fun position =>
    match f.valueRows parcel k with
    | [] => missing s!"Vollständige Wertakte für {parcel} genau am Vollzug der Eigentumsübertragung" refs
    | [value] => .all [position.linked f.group refs, value.qualified position k f.item f.legatee currency]
    | _ => disputed "Für dasselbe Grundstück liegen mehrere Wertakten zum identischen Vollzugsstichtag vor" refs

private def Facts.moneyAt (f : Facts) (m : AmountFile) (path : Path) : Guard :=
  let refs := Facts.refs path
  .all [identified (f.valuationKey == some m.key) "Betragsakte gehört zu diesem Vollzug und Bewertungsstichtag" refs,
    .check "Werteinheit des rechtlich maßgeblichen Betrags ist benannt" !m.base.currencyUnit.isEmpty,
    premise "Betrag der konkreten Befriedigungsleistung ist für diesen Ausschnitt rechtlich bestimmt"
      m.baseLegallyEstablished refs,
    match path, m.measure with
    | _, .unknown => missing "Art des Betrags und Zusammenhang mit der Befriedigung des konkreten Gläubigers" refs
    | _, .disputed => disputed "Maßgebliche Betragsgrundlage ist streitig" refs
    | .estateOnly, .groundChargeAmount => .check "Betrag der bezeichneten Gesamtgrundschuld" (f.group.kind == .groundCharge)
    | .estateOnly, .rentChargePayment payment =>
      .check "Betrag einer einzeln bezeichneten Leistung auf diese Gesamtrentenschuld"
        (f.group.kind == .rentCharge && !payment.isEmpty)
    | .outsideDuty, .outsideDutyAmount obligation =>
      match f.outsideDuty with
      | some duty => identified (!obligation.isEmpty && obligation == duty.obligation)
          "Betrag betrifft die konkrete zum Erbfall bestehende Befriedigungspflicht" refs
      | none => missing "Verpflichtungsbezug zum anderen Grundstück" refs
    | _, _ => .bottom]

private def Facts.totalValue (f : Facts) (k : ValuationKey) (parcels : List String) : Nat :=
  parcels.foldl (fun sum p => sum + (f.valueOf? p k |>.map ValueAtTransfer.net |>.getD 0)) 0

private def Facts.quotientGuard (f : Facts) (m : AmountFile) (parcels : List String) (refs : List String) : Guard :=
  let values := Guard.all (parcels.map (f.valueReview m.key m.base.currencyUnit))
  .all [f.group.completeEntries refs,
    .check "Quotenbestand erfasst das vermachte Grundstück und mindestens ein weiteres Grundstück"
      (unique parcels && parcels.contains f.item.id && 2 ≤ parcels.length),
    values,
    (if values.established && f.totalValue m.key parcels == 0 then
       missing "Für die Quotenteilung fehlt ein positiver Gesamtwert" refs
     else .top)]

private def Facts.calculationGuard (f : Facts) (m : AmountFile) (path : Path) : Guard :=
  let refs := Facts.refs path
  .all [f.defaultBasis path,
    (match f.transfer with
     | some t => t.qualified f.group f.item f.legatee
     | none => missing "Eigentumsübergang des vermachten Grundstücks" refs),
    f.moneyAt m path,
    match path with
    | .estateOnly => f.quotientGuard m (f.group.parcels.map (·.id)) refs
    | .outsideDuty =>
      match f.mixedQuota with
      | .includedParcels parcels extent => .all [
          premise "Der Grundstückskreis für den entsprechend angewandten § 2167 ist rechtlich bestimmt" extent refs,
          f.quotientGuard m parcels refs,
          .all ((f.group.parcels.map (·.id)).eraseDups.map fun parcel =>
            if parcels.contains parcel then .top
            else f.group.withParcelEvidence parcel "Nachlasszugehörigkeit des übrigen erfassten Grundstücks" refs fun p =>
              .deny (premise "Ein übriges erfasstes Grundstück gehört beim Erbfall zur Erbschaft" p.belongsToEstate refs))]
      | .noAdditionalLimit legal => .all [
          premise "Für dieses Innenverhältnis ist die Einzelwertgrenze ohne zusätzliche Quote rechtlich festgestellt" legal refs,
          f.valueReview m.key m.base.currencyUnit f.item.id]
      | .unknown => missing "Ob und für welche Grundstücke die Quote aus § 2167 entsprechend anzuwenden ist" refs
      | .disputed => disputed "Entsprechend anzuwendender Umfang der Quote aus § 2167 ist streitig" refs]

def Facts.amountGuard (f : Facts) (path : Path) : Guard :=
  match f.measure with
  | some m => f.calculationGuard m path
  | none => .all [f.defaultBasis path, missing "Rechtlich bestimmter Befriedigungsbetrag für die konkrete Prüfung" (Facts.refs path)]

/-- Die berechnete Quote bezieht sich auf den einmaligen Gesamtbetrag. -/
def proportion (units selected total : Nat) : Rat := mkRat (Int.ofNat (units * selected)) total

def Facts.amount (f : Facts) (path : Path) : Option Rat := do
  let m ← f.measure
  if !(f.amountGuard path).established then none else
    let v ← f.valueOf? f.item.id m.key
    match path with
    | .estateOnly => some (proportion m.base.units v.net (f.totalValue m.key (f.group.parcels.map (·.id))))
    | .outsideDuty =>
      let covered := mkRat (Int.ofNat (min m.base.units v.net)) 1
      match f.mixedQuota with
      | .includedParcels parcels _ =>
        let share := proportion m.base.units v.net (f.totalValue m.key parcels)
        some (if share < covered then share else covered)
      | .noAdditionalLimit _ => some covered
      | .unknown | .disputed => none

theorem Facts.reported_amount_has_justified_context (f : Facts) (path : Path) (amount : Rat)
    (computed : f.amount path = some amount) : (f.amountGuard path).Holds true := by
  cases h : (f.amountGuard path).established with
  | true => exact (Guard.established_iff _ _).mp h
  | false =>
    cases record : f.measure with
    | none => simp [Facts.amount, record] at computed
    | some m => simp [Facts.amount, record, h] at computed

def Facts.rules (f : Facts) : List (Branch String) :=
  let subject := f.item.s.subject
  let time := f.valuationKey.map (·.time)
  let figure (path : Path) :=
    match f.amount path, f.measure with
    | some amount, some m => s!"{amount} {m.base.currencyUnit}"
    | _, _ => "noch offene Höhe"
  [report "2168-estate-only-proportional-satisfaction" subject
      s!"Im Verhältnis zu {f.heir} schuldet {f.legatee} die Befriedigung von {f.group.key.creditor} im berechneten Anteil: {figure .estateOnly}."
      [shareSource, valueSource] (f.amountGuard .estateOnly) time,
   report "2168-values-follow-title-transfer-and-priority" subject
      "Die Grundstückswerte für die Quote verwenden den Eigentumsübergang und den jeweiligen Rangabzug."
      [valueSource, transferSource, seniorSource] (f.amountGuard .estateOnly) time,
   report "2168-outside-duty-corresponding-application" subject
      "Die Befriedigungspflicht am anderen Grundstück trägt die entsprechende Anwendung von § 2166 Abs. 1 und § 2167."
      [outsideSource, satisfactionSource, groupSource] (f.pathGuard .outsideDuty) (some f.item.s.key.fall),
   report "2168-outside-duty-quantified-satisfaction" subject
      s!"Im Verhältnis zu {f.heir} schuldet {f.legatee} die rechtzeitige Befriedigung von {f.group.key.creditor} nach den entsprechend angewandten Grenzen: {figure .outsideDuty}."
      (Facts.refs .outsideDuty) (f.amountGuard .outsideDuty) time]

namespace Examples

open TestamentaryDesignations (Evaluation Gift Will)

private def beneficiary := "Jelena"
private def heir := "Farid"
private def testator := "Ines"
private def creditor := "Stadtsparkasse"
private def first := "Grundstück Am Bach A"
private def second := "Grundstück Am Bach B"
private def currency := "Cent"
private def opening : Tick := 20
private def valuationTime : Tick := 35

private def item (id : String) : Item :=
  let review : Evaluation := ⟨id, "", 52, .yes⟩
  let will : Will := ⟨review, "Testament T3", testator, Observed.at 5⟩
  let gift : Gift := ⟨will, "Klausel V18", "Nachlass Ines", opening, .yes, .yes, .unknown, .unknown⟩
  ⟨⟨⟨gift, first, "Genau das vermachte Grundstück", .yes⟩, .yes⟩, .land, .yes, .yes⟩

private def money (n : Nat) : Money := ⟨n, currency⟩

private def estateGroup (id : String) (kind : ChargeKind := .groundCharge) : Facts :=
  let i := item id
  let k : ChargeKey := ⟨i.s.key, "Gesamtrecht G2", creditor⟩
  let p : Parcel := ⟨k, opening, first, "Position G2-A", .yes, .yes, testator, .yes⟩
  let q : Parcel := ⟨k, opening, second, "Position G2-B", .yes, .yes, testator, .yes⟩
  let t : Transfer := ⟨k, "Grundbucheintragung B18", beneficiary, Observed.at valuationTime, .yes⟩
  let vk : ValuationKey := ⟨k, t.act, valuationTime⟩
  let senior : RankReview := ⟨vk, first, p.position, "Vorrang S4", .senior, .yes, some (money 10000), .yes⟩
  let junior : RankReview := ⟨vk, first, p.position, "Nachrang N1", .sameOrJunior, .yes, some (money 9000), .yes⟩
  let va : ValueAtTransfer := ⟨vk, first, p.position, beneficiary, money 45000, .yes, .yes, [senior, junior], .yes⟩
  let vb : ValueAtTransfer := ⟨vk, second, q.position, heir, money 65000, .yes, .yes, [], .yes⟩
  let principal := if kind == .rentCharge then Measure.rentChargePayment "Bezifferte Rentenleistung R17" else .groundChargeAmount
  { item := i, group := ⟨k, kind, .yes, .yes, [p, q]⟩, heir, legatee := beneficiary,
    heirRole := some ⟨i.s.key, heir, .heir, i.s.asOf, .yes⟩,
    legateeRole := some ⟨i.s.key, beneficiary, .legatee, i.s.asOf, .yes⟩,
    reading := ⟨i.s.key, .groupShare, k.right, i.s.asOf, .statutoryDoubt, .yes⟩,
    transfer := some t, measure := some ⟨vk, principal, money 60000, .yes⟩, values := [va, vb] }

private def withOutside (f : Facts) (relation : DutyObligee := .owner) : Facts :=
  let key := f.group.key
  let owner := "Oona"
  let q : Parcel := ⟨key, opening, second, "Position G2-B", .yes, .no, owner, .yes⟩
  let name := match relation with | .predecessor => "Rike" | _ => owner
  let debt : OutsideDuty := ⟨key, second, "Befriedigungsabrede A4", testator, creditor, name, relation,
    owner, opening, .yes, .yes⟩
  { f with
    group := { f.group with parcels := f.group.parcels.take 1 ++ [q] },
    outsideDuty := some debt,
    measure := f.measure.map fun (m : AmountFile) => { m with measure := .outsideDutyAmount debt.obligation },
    values := f.values.map fun (v : ValueAtTransfer) => if v.parcel == second then { v with owner } else v,
    mixedQuota := .includedParcels [first, second] .yes }

private def stillOpen (g : Guard) : Prop := g.established = false ∧ g.established false = false
private instance (g : Guard) : Decidable (stillOpen g) :=
  inferInstanceAs (Decidable (g.established = false ∧ g.established false = false))

private def contradictoryParcel (f : Facts) (id : String) (differentDate : Bool := false) : Facts :=
  let additions := (f.group.parcels.filter (·.id == id)).map fun p =>
    { p with
      belongsToEstate := if p.belongsToEstate == .yes then .no else .yes,
      estateOpening := if differentDate then p.estateOpening - 1 else p.estateOpening }
  { f with group := { f.group with parcels := additions ++ f.group.parcels } }

private def contraryValuation (f : Facts) : Facts :=
  let additions := (f.values.filter (·.parcel == first)).map fun row => { row with gross := ⟨140, "Euro"⟩ }
  { f with values := additions ++ f.values }

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem estate_proportion_uses_two_net_values_with_no_additional_land_cap :
    let direct := estateGroup "1"
    let rent := estateGroup "2" .rentCharge
    let moreThanLand := { direct with measure := direct.measure.map fun (m : AmountFile) => { m with base := money 120000 } }
    direct.amount .estateOnly = some (mkRat 21000 1) ∧
    rent.amount .estateOnly = some (mkRat 21000 1) ∧
    moreThanLand.amount .estateOnly = some (mkRat 42000 1) ∧
    (withOutside direct).amount .estateOnly = none := by decide

theorem values_need_exact_title_date_and_matched_ranking :
    let direct := estateGroup "3"
    let elsewhere := { direct with values := direct.values.map fun (v : ValueAtTransfer) => { v with key := {v.key with time := 34} } }
    let foreign := { direct with values := direct.values.map fun (v : ValueAtTransfer) => if v.parcel == first then {v with owner := "Sven"} else v }
    direct.amount .estateOnly = some (mkRat 21000 1) ∧
    stillOpen (elsewhere.amountGuard .estateOnly) ∧
    stillOpen (foreign.amountGuard .estateOnly) ∧
    ({ direct with transfer := direct.transfer.map fun (t : Transfer) => {t with observed := ⟨some 80, .unknown⟩} }).amount .estateOnly = none := by decide

theorem outside_duty_requires_exact_owner_or_predecessor_and_opening :
    let other := withOutside (estateGroup "4")
    let predecessor := withOutside (estateGroup "5") .predecessor
    let later := { other with outsideDuty := other.outsideDuty.map fun (d : OutsideDuty) => {d with assessedAt := 23} }
    let absent := { other with outsideDuty := other.outsideDuty.map fun (d : OutsideDuty) => {d with holdsAtOpening := .no} }
    let unrelated := { predecessor with outsideDuty := predecessor.outsideDuty.map fun (d : OutsideDuty) => {d with predecessorOfOwner := .no} }
    other.amount .outsideDuty = some (mkRat 21000 1) ∧
    predecessor.amount .outsideDuty = some (mkRat 21000 1) ∧
    stillOpen (later.pathGuard .outsideDuty) ∧
    (absent.pathGuard .outsideDuty).established false = true ∧
    (unrelated.pathGuard .outsideDuty).established false = true := by decide

theorem outside_uses_deckung_and_proved_scope_of_corresponding_application :
    let other := withOutside (estateGroup "6")
    let large := { other with measure := other.measure.map fun (m : AmountFile) => {m with base := money 120000} }
    let unclear := { large with mixedQuota := .unknown }
    let individual := { other with mixedQuota := .noAdditionalLimit .yes }
    large.amount .outsideDuty = some (mkRat 35000 1) ∧
    individual.amount .outsideDuty = some (mkRat 35000 1) ∧
    (unclear.pathGuard .outsideDuty).established = true ∧
    stillOpen (unclear.amountGuard .outsideDuty) := by decide

theorem matched_duplicate_parcels_cannot_choose_a_path_by_row_order :
    let other := withOutside (estateGroup "7")
    let conflicting := contradictoryParcel other second
    let reversed := { conflicting with group := { conflicting.group with parcels := conflicting.group.parcels.reverse } }
    let disputedSubject := contradictoryParcel other first
    let history := contradictoryParcel { other with group := { other.group with listComplete := .unknown } } second true
    stillOpen (conflicting.pathGuard .outsideDuty) ∧ stillOpen (reversed.pathGuard .outsideDuty) ∧
    stillOpen (conflicting.pathGuard .estateOnly) ∧ stillOpen (reversed.pathGuard .estateOnly) ∧
    stillOpen (disputedSubject.pathGuard .outsideDuty) ∧
    ((conflicting.pathGuard .outsideDuty).gaps.any (·.evidence == .disputed)) = true ∧
    (history.pathGuard .outsideDuty).established = true := by decide

theorem inconsistent_value_rows_remain_disputed_in_either_order :
    let independent := contraryValuation (estateGroup "8")
    let reversed := { independent with values := independent.values.reverse }
    stillOpen (independent.amountGuard .estateOnly) ∧ stillOpen (reversed.amountGuard .estateOnly) ∧
    independent.amount .estateOnly = none ∧ reversed.amount .estateOnly = none ∧
    ((independent.amountGuard .estateOnly).gaps.any (·.evidence == .disputed)) = true := by decide

private def demo (f : Facts) (description : String) : PackageCase :=
  ⟨f.item.s.key.caseId, description, f.rules, some f.item.s.asOf, [], []⟩

def cases : List PackageCase := [
  demo (estateGroup "V2168-zwei-nachlassgrundstuecke-grundschuld")
    "Zwei Nachlassgrundstücke tragen eine Gesamtgrundschuld. Der Vorrang senkt den Wert des vermachten Grundstücks von 45000 auf 35000 Cent. Die Quote von 35000 zu 100000 ergibt 21000 Cent.",
  demo (estateGroup "V2168-zwei-nachlassgrundstuecke-rentenschuld" .rentCharge)
    "Dieselbe Wertstruktur wird für eine rechtlich zugeordnete bezifferte Leistung auf die Gesamtrentenschuld geprüft.",
  demo ({ estateGroup "V2168-nachlassquote-ohne-deckungsgrenze" with measure :=
      (estateGroup "V2168-nachlassquote-ohne-deckungsgrenze").measure.map fun (m : AmountFile) => {m with base := money 120000} })
    "Der Anteil nach Absatz 1 beträgt 42000 Cent. Die Einzelwertgrenze gehört zur entsprechenden Anwendung des Absatzes 2.",
  demo ({ estateGroup "V2168-wertakte-am-falschen-tag" with values :=
      (estateGroup "V2168-wertakte-am-falschen-tag").values.map fun (v : ValueAtTransfer) => {v with key := {v.key with time := 34}} })
    "Eine frühere Bewertungsakte liegt vor. Der rechtlich relevante Wert zum späteren Eigentumsübergang ist offen.",
  demo ({ estateGroup "V2168-gleicher-stichtag-fremder-eigentuemer" with values :=
      (estateGroup "V2168-gleicher-stichtag-fremder-eigentuemer").values.map fun (v : ValueAtTransfer) =>
        if v.parcel == first then {v with owner := "Sven"} else v })
    "Am gleichen Stichtag weist die Wertakte eine andere Eigentümerperson für das vermachte Grundstück aus.",
  demo (withOutside (estateGroup "V2168-ausserhalb-pflicht-gegen-eigentuemer"))
    "Das andere Grundstück gehört Oona. Der Erblasser ist ihr gegenüber beim Erbfall zur Befriedigung verpflichtet. Im ausdrücklich beurteilten Grundstückskreis ist die Quote 21000 Cent.",
  demo (withOutside (estateGroup "V2168-ausserhalb-pflicht-gegen-rechtsvorgaenger" .rentCharge) .predecessor)
    "Bei einer Gesamtrentenschuld ist der Erblasser nachweislich noch der Rechtsvorgängerin der anderen Grundstückseigentümerin gegenüber verpflichtet.",
  demo ({ withOutside (estateGroup "V2168-ausserhalb-falscher-stichtag") with outsideDuty :=
      (withOutside (estateGroup "V2168-ausserhalb-falscher-stichtag")).outsideDuty.map fun (d : OutsideDuty) => {d with assessedAt := 23} })
    "Die Pflicht ist für einen späteren Zeitpunkt beurteilt. Ihr rechtlich maßgeblicher Bestand beim Erbfall bleibt offen.",
  demo ({ withOutside (estateGroup "V2168-ausserhalb-pflicht-ausgeschlossen") with outsideDuty :=
      (withOutside (estateGroup "V2168-ausserhalb-pflicht-ausgeschlossen")).outsideDuty.map fun (d : OutsideDuty) => {d with holdsAtOpening := .no} })
    "Eine beim Erbfall bestehende Pflicht gegenüber der Grundstückseigentümerin ist ausdrücklich ausgeschlossen.",
  demo (contradictoryParcel (withOutside (estateGroup "V2168-widerspruch-zum-selben-aussengrundstueck")) second)
    "Zwei Akten enthalten gegensätzliche Befunde zur Nachlasszugehörigkeit desselben Grundstücks beim Erbfall. Beide Anwendungswege bleiben offen.",
  demo (contraryValuation (estateGroup "V2168-widerspruch-zur-selben-wertposition"))
    "Zwei Akten bewerten dasselbe Grundstück zum belegten Vollzugsstichtag unterschiedlich. Ein bestimmter Betrag kann daraus nicht abgeleitet werden.",
  demo ({ withOutside (estateGroup "V2168-ausserhalb-umfang-offen") with mixedQuota := .unknown })
    "Der Weg nach Absatz 2 ist eröffnet. Die Auswahl der Grundstücke für § 2167 entsprechend ist rechtlich noch nicht bestimmt.",
  demo ({ withOutside (estateGroup "V2168-ausserhalb-zusaetzliche-deckungsgrenze") with measure :=
      (withOutside (estateGroup "V2168-ausserhalb-zusaetzliche-deckungsgrenze")).measure.map fun (m : AmountFile) => {m with base := money 120000} })
    "Bei entsprechender Anwendung von § 2166 Abs. 1 gelten im ausgewiesenen Ausschnitt Quote und Deckungswert als gesonderte Obergrenzen. Die Deckung von 35000 Cent greift vor dem Quotenteil von 42000 Cent.",
  demo ({ withOutside (estateGroup "V2168-ausserhalb-nur-einzelwert") with mixedQuota := .noAdditionalLimit .yes })
    "Die Akte stellt rechtlich getrennt fest, dass hier nur die Einzelwertgrenze anzuwenden ist."
]

end Examples

def package : Package := ⟨"testamentary-legacy-joint-charges", "Gesamtgrundschuld und Gesamtrentenschuld beim Vermächtnis (§ 2168 BGB)", Examples.cases⟩

end GermanLegalLean.BGB.TestamentaryLegacyJointCharges
