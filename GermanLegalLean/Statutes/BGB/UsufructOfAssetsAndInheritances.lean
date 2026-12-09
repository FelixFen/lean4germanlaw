import GermanLegalLean.Statutes.BGB.UsufructTransferAndSpecialCases

namespace GermanLegalLean.BGB.UsufructOfAssetsAndInheritances

open PerformanceBreach (Occurrence Record)

abbrev individualSource := "bgb.1085.1.individual-establishment"
abbrev operativeScopeSource := "bgb.1085.2.scope-of-following-rules"
abbrev satisfactionSource := "bgb.1086.1.prior-creditor-satisfaction"
abbrev substitutionSource := "bgb.1086.2.consumable-value-substitution"
abbrev immediateSource := "bgb.1086.2.immediate-payment-to-creditors"
abbrev returnSource := "bgb.1087.1.1.return-required-assets"
abbrev choiceSource := "bgb.1087.1.2.grantor-selects"
abbrev preferableSource := "bgb.1087.1.2.grantor-selects-preferable-assets"
abbrev returnedPaymentSource := "bgb.1087.1.3.grantor-pays-with-returned-assets"
abbrev performanceSource := "bgb.1087.2.1.holder-performs-debt"
abbrev alienationSource := "bgb.1087.2.2.alienation-to-satisfy-creditor"
abbrev alienationChoiceSource := "bgb.1087.2.3.holder-selects-preferable-assets"
abbrev substitutionBarSource := "bgb.1087.2.4.consumable-value-bars-alienation"
abbrev interestSource := "bgb.1088.1.1.interest-during-usufruct"
abbrev recurringSource := "bgb.1088.1.2.other-recurring-payments"
abbrev agreementSource := "bgb.1088.2.1.liability-mandatory-between-parties"
abbrev internalDutySource := "bgb.1088.3.1.holder-duty-towards-grantor"
abbrev defaultReturnSource := "bgb.1088.3.2.return-only-on-default"
abbrev estateSource := "bgb.1089.1.inherited-assets-corresponding-rules"

private def finding (id : String) (sources : List String) (subject outcome : String)
    (guard : Guard) (time : Option Tick := none) : Branch String :=
  ⟨"wealth-usufruct-" ++ id, sources, subject, outcome, guard, if guard.established then time else none⟩

private def observed (event : Occurrence) (time : Tick) (label : String) (sources : List String) : Guard :=
  .all [.check (label ++ " trägt eine konkrete Ereigniskennung") !event.name.isEmpty,
    event.observed time label sources]

inductive MassKind where
  | personalAssets | inheritance (estate decedent : String) (legallyAnEstate : Evidence)
  | outside | unknown | disputed
  deriving Repr

structure AssetMass where
  id : String
  grantor : String
  holder : String
  asOf : Tick
  kind : MassKind
  deriving Repr

def AssetMass.scope (f : AssetMass) : Guard := .all [
  .check "Vermögensgruppe, Besteller und Nießbraucher sind konkret bezeichnet und die beiden Beteiligten verschieden"
    (!f.id.isEmpty && !f.grantor.isEmpty && !f.holder.isEmpty && f.grantor != f.holder),
  match f.kind with
  | .personalAssets => .top
  | .inheritance estate decedent status => .all [
      .check "Erbschaft und Bezug zum Erblasser sind konkret bezeichnet" (!estate.isEmpty && !decedent.isEmpty),
      .fact "Vermögen ist die rechtlich bezeichnete Erbschaft" status [estateSource]]
  | .outside => .bottom
  | .unknown => .fact "Sachlicher Typ des geprüften Vermögens" .unknown [individualSource]
  | .disputed => .fact "Sachlicher Typ des geprüften Vermögens" .disputed [individualSource]]

inductive PerAssetFoundation where
  | externallyEstablished (status : Evidence)
  | land (facts : UsufructEstablishmentAndDuties.LandFoundation)
  deriving Repr

structure PerAssetUsufruct where
  mass : String
  asset : String
  right : String
  appointed : Occurrence
  grantor : String
  holder : String
  belongingAtAppointment : Evidence := .unknown
  foundation : PerAssetFoundation := .externallyEstablished .unknown
  ends : Record UsufructEstablishmentAndDuties.RightEnd := {}
  deriving Repr

def PerAssetUsufruct.base (f : PerAssetUsufruct) (m : AssetMass) (time : Tick) : Guard := .all [m.scope,
  .check "Recht ist einem konkret bezeichneten Einzelgegenstand, dem Besteller, Nießbraucher und der Vermögensgruppe zugeordnet"
    (!f.asset.isEmpty && !f.right.isEmpty && f.mass == m.id && f.grantor == m.grantor && f.holder == m.holder && time ≤ m.asOf),
  observed f.appointed time "Bestellung des bezeichneten einzelnen Nießbrauchs" [individualSource],
  .fact "Der Gegenstand gehört zur maßgeblichen Zeit rechtlich zu dieser Vermögensgruppe"
    f.belongingAtAppointment [individualSource],
  match f.foundation with
  | .externallyEstablished e => .fact "Einzelner Nießbrauch ist für diese Rechtsposition wirksam bestellt"
      e [individualSource]
  | .land l => .all [l.guard,
      .check "Grundstücksbestellung betrifft dieselbe Rechtsposition und dieselben Beteiligten"
        (l.right == f.right && l.facts.matter.parcel == f.asset && l.facts.matter.holder == m.grantor &&
          l.facts.matter.other == m.holder && l.facts.matter.asOf == m.asOf),
      match l.completion with
      | none => .fact "Vollzug der Grundbucheintragung ist zeitlich bestimmt" .unknown [individualSource]
      | some o => .check "Einzelbestellung und Grundstücksvollzug sind dasselbe Ereignis"
          (o.name == f.appointed.name && o.atTime == f.appointed.atTime)]]

def PerAssetUsufruct.activeAt (f : PerAssetUsufruct) (m : AssetMass) (time : Tick) : Guard := .all [f.base m time,
  .deny (f.ends.guard "Ende des Nießbrauchs an genau diesem Bestandteil" [operativeScopeSource] fun e => .all [
    observed e.occurrence time "Nießbrauch an diesem Einzelgegenstand beendet" [operativeScopeSource],
    .check "Beendigung ist derselben Rechtsposition und der Einzelbestellung zugeordnet"
      (e.right == f.right && e.subject == f.asset),
    if f.appointed.atTime < e.occurrence.atTime then .top
    else .fact "Rechtliche Reihenfolge von Bestellung und Beendigung ist geklärt" .unknown [operativeScopeSource],
    .fact "Bezeichneter Vorgang beendet dieses Recht wirksam" e.legallyEndsRight [operativeScopeSource]])]

def individualEstablishmentRule (m : AssetMass) (asset : PerAssetUsufruct) : Branch String :=
  finding "individual-establishment" [individualSource] asset.asset
    "Der Nießbrauch ist für diesen einzelnen Bestandteil der bezeichneten Vermögensgruppe wirksam bestellt."
    (asset.base m m.asOf) (some asset.appointed.atTime)

def assetScopeRule (m : AssetMass) (asset : PerAssetUsufruct) : Branch String :=
  finding "special-rules-in-asset-scope" [operativeScopeSource] asset.asset
    "Die §§ 1086–1088 gelten für den konkret bezeichneten, vom Nießbrauch erfassten Bestandteil."
    (asset.activeAt m m.asOf)

structure AggregateAttempt where
  mass : AssetMass
  items : List PerAssetUsufruct
  listComplete : Evidence := .unknown
  deriving Repr

def aggregateFormalScopeRule (a : AggregateAttempt) : Branch String :=
  let allocation := a.items.map (·.asset)
  finding "separately-established-for-entire-roster" [individualSource, operativeScopeSource] a.mass.id
    "Für die vollständig erfasste Vermögensgruppe ist jeder bezeichnete Nießbrauch einzeln bestellt."
    (.all [a.mass.scope, .check "Verzeichnis enthält identifizierte und unterscheidbare Einzelgegenstände"
        (!a.items.isEmpty && allocation.eraseDups.length == allocation.length),
      .fact "Die Liste erfasst sämtliche für den geprüften Vermögenszuschnitt maßgeblichen Einzelgegenstände"
        a.listComplete [individualSource],
      .all (a.items.map (·.base a.mass a.mass.asOf))])

def estateAnalogyRule (f : AssetMass) (asset : PerAssetUsufruct) : Branch String :=
  finding "inheritance-corresponding-rules" [estateSource] f.id
    "Auf den bezeichneten Nießbrauch an einer Erbschaft sind die §§ 1085–1088 entsprechend anzuwenden."
    (.all [asset.activeAt f f.asOf, match f.kind with
      | .inheritance _ _ e => .fact "Maßgeblich ist eine Erbschaft" e [estateSource]
      | .unknown => .fact "Erbschaft als Gegenstand" .unknown [estateSource]
      | .disputed => .fact "Erbschaft als Gegenstand" .disputed [estateSource]
      | _ => .bottom])

structure AppointmentReference where
  milestone : Occurrence
  asset : String
  right : String
  mass : String
  legallyRelevantForThisClaim : Evidence := .unknown
  deriving Repr

structure AssetDebt where
  mass : AssetMass
  asset : PerAssetUsufruct
  cutoff : AppointmentReference
  claim : String
  creditor : String
  debtor : String
  originated : Occurrence
  claimEstablished : Evidence := .unknown
  matureAtReview : Evidence := .unknown
  deriving Repr

def AssetDebt.identifiedAt (d : AssetDebt) (time : Tick) (source : String) : Guard := .all [d.asset.base d.mass time,
  .check "Forderung und Gläubiger sind bezeichnet; Schuldner ist genau dieser Besteller"
    (!d.claim.isEmpty && !d.creditor.isEmpty && d.creditor != d.mass.grantor && d.debtor == d.mass.grantor),
  observed d.originated time "Entstehung der Forderung gegen den Besteller" [source],
  observed d.cutoff.milestone time "Rechtlich einschlägiger Bestellungszeitpunkt für diese Forderung" [source],
  .check "Bestellungsstichtag betrifft diesen Einzelnießbrauch innerhalb derselben Vermögensgruppe"
    (d.cutoff.asset == d.asset.asset && d.cutoff.right == d.asset.right && d.cutoff.mass == d.mass.id),
  .fact "Für die konkrete Einzelbestellung und Forderung ist genau diese Bestellungszäsur rechtlich maßgeblich"
    d.cutoff.legallyRelevantForThisClaim [source],
  .fact "Die Forderung besteht im geprüften Umfang" d.claimEstablished [source]]

def AssetDebt.identified (d : AssetDebt) (source : String) : Guard :=
  d.identifiedAt d.mass.asOf source

def AssetDebt.beforeAppointmentAt (d : AssetDebt) (time : Tick) (source : String) : Guard :=
  .all [d.identifiedAt time source, d.asset.activeAt d.mass time,
    .check "Die Forderung entstand vor dem rechtlich maßgeblichen Bestellungszeitpunkt"
      (d.originated.atTime < d.cutoff.milestone.atTime)]

def AssetDebt.beforeAppointment (d : AssetDebt) (source : String) : Guard :=
  d.beforeAppointmentAt d.mass.asOf source

structure RecoverySegment where
  segment : String
  claim : String
  amountOrSubjectOfSatisfactionIdentified : Evidence := .unknown
  deriving Repr

def RecoverySegment.scope (s : RecoverySegment) (d : AssetDebt) (source : String) : Guard := .all [
  .check "Befriedigungsumfang ist konkret bezeichnet und betrifft dieselbe Forderung" (!s.segment.isEmpty && s.claim == d.claim),
  .fact "Der abzudeckende Teil der Forderung ist rechtlich abgegrenzt"
    s.amountOrSubjectOfSatisfactionIdentified [source]]

structure ValueReplacement where
  underlying : UsufructTransferAndSpecialCases.ConsumableUsufruct
  segment : RecoverySegment
  valueClaimIdentified : Evidence := .unknown
  deriving Repr

def ValueReplacement.scope (f : ValueReplacement) (d : AssetDebt) (source : String) : Guard :=
  let u := f.underlying.usufruct
  .all [d.beforeAppointment source, f.segment.scope d source,
    (UsufructTransferAndSpecialCases.consumableTitleRule f.underlying).guard,
    .check "Wertersatzanspruch betrifft dieselbe verbrauchbare Sache, die Einzelbestellung und dieselben Beteiligten"
      (u.right == d.asset.right && u.thing.id == d.asset.asset && f.underlying.item == d.asset.asset &&
        u.beneficiary == d.mass.holder && f.underlying.grantor == d.mass.grantor &&
        u.asOf == d.mass.asOf && u.began.name == d.asset.appointed.name && u.began.atTime == d.asset.appointed.atTime),
    .fact "Der Wertersatzanspruch des Bestellers und der betreffende Befriedigungsumfang sind berücksichtigt"
      f.valueClaimIdentified [source]]

inductive CreditorObject where
  | originalNonReplaced (classificationEstablished : Evidence)
  | substitute (facts : ValueReplacement)
  | unknown | disputed
  deriving Repr

def creditorSatisfactionRule (d : AssetDebt) (chosen : CreditorObject) : Branch String :=
  let direct := match chosen with
    | .originalNonReplaced e => .fact "Für diesen Gegenstand ist kein Wertersatzanspruch an seine Stelle getreten"
        e [satisfactionSource]
    | .substitute _ => .bottom
    | .unknown => .fact "Gegenstand der Befriedigung oder Ersatzanspruch ist rechtlich zugeordnet" .unknown [satisfactionSource]
    | .disputed => .fact "Gegenstand der Befriedigung oder Ersatzanspruch ist rechtlich zugeordnet" .disputed [satisfactionSource]
  finding "prior-creditor-satisfaction" [satisfactionSource] d.asset.asset
    s!"{d.creditor} kann für die vorher entstandene Forderung ohne Rücksicht auf den bezeichneten Nießbrauch Befriedigung aus diesem Gegenstand verlangen."
    (.all [d.beforeAppointment satisfactionSource, direct])

def substitutionRule (d : AssetDebt) (substitute : ValueReplacement) (immediate : Bool) : Branch String :=
  let source := if immediate then immediateSource else substitutionSource
  finding (if immediate then "immediate-replacement-due-to-creditor" else "replace-consumable-with-value-claim") [source]
    substitute.segment.segment
    (if immediate then s!"{d.mass.holder} ist dem bezeichneten Gläubiger {d.creditor} für diesen Umfang zum sofortigen Wertersatz verpflichtet."
      else s!"Der Wertersatzanspruch des Bestellers {d.mass.grantor} tritt in diesem Befriedigungsumfang an die Stelle der verbrauchbaren Sache.")
    (substitute.scope d source)

structure RecurringDebt where
  underlying : AssetDebt
  installment : RecoverySegment
  begins : Tick
  lastsThrough : Tick
  withinMassUsufructDuration : Evidence := .unknown
  interestBearingAtAppointment : Evidence := .unknown
  otherRecurringUnderOrdinaryIncome : Evidence := .unknown
  installmentDueAtReview : Evidence := .unknown
  deriving Repr

def RecurringDebt.route (f : RecurringDebt) (interest : Bool) : Guard :=
  let source := if interest then interestSource else recurringSource
  let d := f.underlying
  .all [d.identified source, f.installment.scope d source,
    d.asset.activeAt d.mass f.begins, d.asset.activeAt d.mass f.lastsThrough,
    .check "Geprüfter Leistungsabschnitt liegt zwischen Bestellungszäsur und Bewertung"
      (d.cutoff.milestone.atTime ≤ f.begins && f.begins ≤ f.lastsThrough && f.lastsThrough ≤ d.mass.asOf),
    .fact "Genau der bezeichnete Zins- oder Leistungsabschnitt fällt in die Dauer des Nießbrauchs"
      f.withinMassUsufructDuration [source],
    .fact "Die konkret geltend gemachte Dauerleistung ist fällig" f.installmentDueAtReview [source],
    if interest then .all [.check "Forderung bestand bereits im maßgeblichen Bestellungszeitpunkt"
        (d.originated.atTime ≤ d.cutoff.milestone.atTime),
      .fact "Die Forderung war schon bei Bestellung verzinslich" f.interestBearingAtAppointment [source]]
    else .all [.check "Forderung für die sonstige Dauerleistung war vor der Bestellung entstanden"
        (d.originated.atTime < d.cutoff.milestone.atTime),
      .fact "Es handelt sich um eine andere wiederkehrende Leistung, die gewöhnlich aus den Einkünften bestritten wird"
        f.otherRecurringUnderOrdinaryIncome [source]]]

def RecurringDebt.established (f : RecurringDebt) : Guard := .any [f.route true, f.route false]

def recurringCreditorRule (f : RecurringDebt) (interest : Bool) : Branch String :=
  let source := if interest then interestSource else recurringSource
  finding (if interest then "creditor-interest-claim-against-holder" else "creditor-recurring-claim-against-holder")
    [source] f.installment.segment
    s!"{f.underlying.creditor} kann die bezeichnete Dauerleistung auch von {f.underlying.mass.holder} verlangen."
    (f.route interest)

structure LiabilityAgreement where
  occurrence : Occurrence
  claim : String
  segment : String
  grantor : String
  holder : String
  reducesOrExcludesLiability : Evidence := .unknown
  deriving Repr

def mandatoryLiabilityRule (f : RecurringDebt) (a : LiabilityAgreement) : Branch String :=
  let d := f.underlying
  finding "agreement-cannot-reduce-recurring-liability" [agreementSource] f.installment.segment
    "Die konkrete Vereinbarung zwischen Besteller und Nießbraucher kann diese Haftung gegenüber Gläubigern nicht ausschließen oder beschränken."
    (.all [f.established, observed a.occurrence d.mass.asOf "Vereinbarung zur Haftungsbeschränkung" [agreementSource],
      .check "Vereinbarung betrifft genau diese Forderung und Leistung zwischen Besteller und Nießbraucher"
        (a.claim == d.claim && a.segment == f.installment.segment && a.grantor == d.mass.grantor && a.holder == d.mass.holder),
      .fact "Die betrachtete Vereinbarung soll genau diese Haftung ausschließen oder beschränken"
        a.reducesOrExcludesLiability [agreementSource]])

def internalHolderDutyRule (f : RecurringDebt) : Branch String :=
  let m := f.underlying.mass
  finding "holder-pays-creditor-towards-grantor" [internalDutySource] f.installment.segment
    s!"{m.holder} ist gegenüber {m.grantor} zur Befriedigung des Gläubigers für die bezeichnete Dauerleistung verpflichtet."
    f.established

inductive PaymentRelation where
  | ordinary (notWithin1088 : Evidence)
  | recurring (position : RecurringDebt)
  | unknown | disputed
  deriving Repr

structure AssignedAssetSelection where
  item : String
  registeredUse : PerAssetUsufruct
  segment : RecoverySegment
  preferable : Evidence := .unknown
  necessaryToSatisfy : Evidence := .unknown
  deriving Repr

def AssignedAssetSelection.scopeAt (s : AssignedAssetSelection) (d : AssetDebt) (time : Tick)
    (source : String) : Guard := .all [
  s.registeredUse.activeAt d.mass time, s.segment.scope d source,
  .check "Ausgewählter Gegenstand ist genau der vom bezeichneten Nießbrauch erfasste Bestandteil"
    (!s.item.isEmpty && s.item == s.registeredUse.asset),
  .fact "Auswahl ist im maßgeblichen Umfang zur Befriedigung des Gläubigers erforderlich"
    s.necessaryToSatisfy [source]]

def AssignedAssetSelection.scope (s : AssignedAssetSelection) (d : AssetDebt) (source : String) : Guard :=
  s.scopeAt d d.mass.asOf source

structure RelationshipDefault where
  observation : Occurrence
  claim : String
  segment : String
  holder : String
  afterDueInternalDuty : Evidence := .unknown
  qualifiesAsDefaultInLaw : Evidence := .unknown
  deriving Repr

def RelationshipDefault.scope (f : RelationshipDefault) (r : RecurringDebt) : Guard :=
  let source := defaultReturnSource
  let d := r.underlying
  .all [(internalHolderDutyRule r).guard,
    observed f.observation d.mass.asOf "Eintritt des Verzugs des Nießbrauchers" [source],
    .check "Forderung und ihre Bestellungszäsur liegen spätestens beim Eintritt des behaupteten Verzugs"
      (d.originated.atTime ≤ f.observation.atTime && d.cutoff.milestone.atTime ≤ f.observation.atTime),
    .check "Verzug betrifft die konkret bezeichnete interne Verbindlichkeit desselben Nießbrauchers"
      (f.claim == d.claim && f.segment == r.installment.segment && f.holder == d.mass.holder),
    .fact "Verzug ist in Bezug auf die fällige interne Befriedigungspflicht eingetreten" f.afterDueInternalDuty [source],
    .fact "Im konkreten Verhältnis besteht rechtlich Verzug" f.qualifiesAsDefaultInLaw [source]]

structure AssetReturnDemand where
  debt : AssetDebt
  selection : AssignedAssetSelection
  relation : PaymentRelation := .unknown
  default : Record RelationshipDefault := {}
  deriving Repr

def AssetReturnDemand.scope (f : AssetReturnDemand) : Guard := .all [
  f.debt.identified returnSource, f.selection.scope f.debt returnSource,
  .fact "Gewählter Gegenstand ist im Vergleich zu den einschlägigen Alternativen vorzugsweise geeignet"
    f.selection.preferable [preferableSource],
  match f.relation with
  | .ordinary outside => .all [f.debt.beforeAppointment returnSource,
      .fact "Die konkrete Forderung gegen den Besteller ist fällig" f.debt.matureAtReview [returnSource],
      .fact "Rückgabe betrifft keine von § 1088 Abs. 1 erfasste Dauerleistung" outside [defaultReturnSource]]
  | .recurring r => .all [
      .check "Dauerleistung betrifft diese Forderung, Vermögensgruppe und denselben Befriedigungsumfang"
        (r.underlying.claim == f.debt.claim && r.underlying.creditor == f.debt.creditor &&
          r.underlying.debtor == f.debt.debtor && r.underlying.mass.id == f.debt.mass.id &&
          r.underlying.mass.holder == f.debt.mass.holder && r.underlying.mass.asOf == f.debt.mass.asOf &&
          r.underlying.asset.asset == f.debt.asset.asset && r.underlying.asset.right == f.debt.asset.right &&
          r.underlying.originated.name == f.debt.originated.name && r.underlying.originated.atTime == f.debt.originated.atTime &&
          r.underlying.cutoff.milestone.name == f.debt.cutoff.milestone.name &&
          r.underlying.cutoff.milestone.atTime == f.debt.cutoff.milestone.atTime &&
          r.installment.segment == f.selection.segment.segment),
      f.default.guard "Verzug mit der konkret zugeordneten internen Befriedigungspflicht" [defaultReturnSource]
        (·.scope r)]
  | .unknown => .fact "Einordnung der beanspruchten Leistung für § 1088 Abs. 3" .unknown [defaultReturnSource]
  | .disputed => .fact "Einordnung der beanspruchten Leistung für § 1088 Abs. 3" .disputed [defaultReturnSource]]

def grantorReturnRule (f : AssetReturnDemand) : Branch String :=
  finding "grantor-may-demand-return-of-needed-asset" [returnSource, choiceSource, preferableSource] f.selection.item
    s!"{f.debt.mass.grantor} kann den ausgewählten vorzugsweise geeigneten Gegenstand im geprüften Umfang zur Gläubigerbefriedigung zurückverlangen."
    f.scope

def returnAfterDefaultRule (f : AssetReturnDemand) : Branch String :=
  finding "return-after-holder-default" [defaultReturnSource] f.selection.item
    "Für die bezeichnete Dauerleistung ist das Rückgabeverlangen im Umfang des belegten Verzugs mit der internen Befriedigungspflicht eröffnet."
    (.all [f.scope, .check "Es handelt sich um eine Dauerleistung im Sonderbereich von § 1088" (match f.relation with
      | .recurring _ => true | _ => false)]) (f.default.selected.map (·.observation.atTime))

structure ReturnedForPayment where
  occurrence : Occurrence
  item : String
  claim : String
  segment : String
  deliveredByHolderToGrantor : Evidence := .unknown
  sufficientForThisSegment : Evidence := .unknown
  forStatutorySatisfaction : Evidence := .unknown
  deriving Repr

def grantorPaymentDutyRule (f : AssetReturnDemand) (r : ReturnedForPayment) : Branch String :=
  let d := f.debt
  finding "grantor-must-pay-from-returned-assets" [returnedPaymentSource] r.segment
    s!"Mit der Rückgabe entstand für {d.mass.grantor} gegenüber {d.mass.holder} die Pflicht, {d.creditor} zu befriedigen, soweit der zurückgegebene Gegenstand dafür ausreicht."
    (.all [d.beforeAppointmentAt r.occurrence.atTime returnedPaymentSource,
      f.selection.scopeAt d r.occurrence.atTime returnedPaymentSource,
      observed r.occurrence d.mass.asOf "Rückgabe des bezeichneten Gegenstands" [returnedPaymentSource],
      .check "Tatsächliche Rückgabe ist der bezeichneten Sache, Forderung und dem Anteil der Befriedigung zugeordnet"
        (r.item == f.selection.item && r.claim == d.claim && r.segment == f.selection.segment.segment),
      .fact "Nießbraucher hat den Gegenstand an den Besteller zurückgegeben" r.deliveredByHolderToGrantor [returnedPaymentSource],
      .fact "Rückgabe diente der Befriedigung des bezeichneten Gläubigers im gesetzlichen Regelungsbereich"
        r.forStatutorySatisfaction [returnedPaymentSource],
      .fact "Der zurückgegebene Gegenstand reicht für den abgegrenzten Befriedigungsabschnitt aus"
        r.sufficientForThisSegment [returnedPaymentSource]]) (some r.occurrence.atTime)

structure ProposedPerformance where
  debt : AssetDebt
  segment : RecoverySegment
  itemOwed : String
  offeredItem : String
  owedObjectLegallyIdentified : Evidence := .unknown
  legallyCapableOfSatisfaction : Evidence := .unknown
  deriving Repr

def holderMayPerformRule (f : ProposedPerformance) : Branch String :=
  let source := performanceSource
  finding "holder-may-deliver-owed-object" [source] f.segment.segment
    s!"{f.debt.mass.holder} darf diese Verbindlichkeit durch Leistung des genau geschuldeten Gegenstands erfüllen."
    (.all [f.debt.beforeAppointment source, f.segment.scope f.debt source,
      .check "Angebotener Gegenstand entspricht dem konkret geschuldeten Gegenstand"
        (!f.itemOwed.isEmpty && f.offeredItem == f.itemOwed),
      .fact "Der geschuldete Gegenstand ist nach der Verbindlichkeit rechtlich bestimmt"
        f.owedObjectLegallyIdentified [source],
      .fact "Die geprüfte Leistung dieses Gegenstands kann die Verbindlichkeit im konkreten Umfang erfüllen"
        f.legallyCapableOfSatisfaction [source]])

inductive SubstitutionCoverage where
  | verified (facts : ValueReplacement)
  | assessed (segment : String) (covers : Evidence)
  | unknown | disputed
  deriving Repr

structure ProposedAlienation where
  performance : ProposedPerformance
  selection : AssignedAssetSelection
  owedObjectOutsideUnderUsufruct : Evidence := .unknown
  dangerIfWaitingForGrantor : Evidence := .unknown
  coverage : SubstitutionCoverage := .unknown
  deriving Repr

def ProposedAlienation.base (a : ProposedAlienation) : Guard :=
  let d := a.performance.debt
  .all [d.beforeAppointment alienationSource, a.selection.scope d alienationSource,
    a.performance.segment.scope d alienationSource,
    .check "Veräußerungszweck betrifft den gleichen Befriedigungsumfang und einen konkret bezeichneten geschuldeten Gegenstand"
      (a.selection.segment.segment == a.performance.segment.segment && !a.performance.itemOwed.isEmpty),
    .fact "Der geschuldete Gegenstand ist rechtlich bestimmt" a.performance.owedObjectLegallyIdentified [alienationSource],
    .fact "Der geschuldete Gegenstand gehört nicht zu dem vom Nießbrauch erfassten Vermögen"
      a.owedObjectOutsideUnderUsufruct [alienationSource],
    .fact "Befriedigung durch den Besteller kann nicht ohne Gefahr abgewartet werden"
      a.dangerIfWaitingForGrantor [alienationSource],
    .fact "Für die beabsichtigte Veräußerung ist dieser Gegenstand vorzugsweise geeignet"
      a.selection.preferable [alienationChoiceSource]]

def ProposedAlienation.covered (f : ProposedAlienation) : Guard :=
  let source := substitutionBarSource
  let unresolved := Guard.fact "Umfang der Wertersatzpflicht gegenüber der vorgesehenen Veräußerung" .unknown [source]
  match f.coverage with
  | .verified replacement =>
      let candidate := replacement.scope f.performance.debt source
      if replacement.segment.segment == f.selection.segment.segment && candidate.established then candidate else unresolved
  | .assessed segment status =>
      if segment == f.selection.segment.segment then
        .fact "Nießbraucher ist gerade in diesem Umfang zu Wertersatz für verbrauchbare Sachen verpflichtet" status [source]
      else unresolved
  | .unknown => unresolved
  | .disputed => .fact "Umfang der Wertersatzpflicht gegenüber der vorgesehenen Veräußerung" .disputed [source]

def alienationRule (a : ProposedAlienation) (barred : Bool) : Branch String :=
  finding (if barred then "alienation-barred-to-extent-value-owed" else "holder-may-alienate-preferable-asset")
    (if barred then [substitutionBarSource] else [alienationSource, alienationChoiceSource]) a.selection.item
    (if barred then "Die Wertersatzpflicht für verbrauchbare Sachen sperrt die Veräußerung im genau bezeichneten Befriedigungsumfang."
      else "Der Nießbraucher darf den konkret geeigneten Gegenstand zur Befriedigung des Gläubigers im geprüften Umfang veräußern.")
    (.all [a.base, if barred then a.covered else .deny a.covered])

private def event (name : String) (time : Tick) : Occurrence := ⟨name, time, .yes⟩
private def closed (item : α) : Record α := ⟨some item, .yes⟩
private def absent : Record α := { closed := .yes }
private def openResult (b : Branch String) : Bool := !b.supported && !(b.guard.established false)

private def wealth : AssetMass := ⟨"Vermögen B", "B", "N", 40, .personalAssets⟩
private def inherited : AssetMass := { wealth with kind := .inheritance "Nachlass E" "E" .yes }
private def inventory : PerAssetUsufruct := ⟨wealth.id, "Warenbestand W", "Nießbrauch W",
  event "Einzelbestellung Warenbestand" 10, wealth.grantor, wealth.holder, .yes, .externallyEstablished .yes, absent⟩

private def landMatter : LandRegisterTransactions.Matter :=
  ⟨"Einzelbestellung Lagergrundstück", "Grundstück L", wealth.grantor, wealth.holder, "Amt G", .yes, 40⟩
private def landRight := "Nießbrauch L"
private def landEntry := event "Eintragung Grundstücksnießbrauch" 11
private def landGrant : UsufructEstablishmentAndDuties.LandFoundation := {
  right := landRight
  agreementCreatesUsufruct := .yes
  facts := {
    matter := landMatter
    operation := .burdenLand landRight
    agreement := closed ⟨event "Dingliche Einigung Grundstück" 8, landMatter.id, .burdenLand landRight,
      landMatter.holder, landMatter.other, .yes, .yes⟩
    registration := closed ⟨landEntry, landMatter.id, landMatter.registry, .entry, .yes⟩
    statuteOtherwiseProvides := .no
    agreementContinuingAtCompletion := .yes
  }
}
private def warehouse : PerAssetUsufruct := ⟨wealth.id, landMatter.parcel, landRight, landEntry,
  wealth.grantor, wealth.holder, .yes, .land landGrant, absent⟩

private def assets : AggregateAttempt := ⟨wealth, [inventory, warehouse], .yes⟩
private def expiry (item : PerAssetUsufruct) (time : Tick) : Record UsufructEstablishmentAndDuties.RightEnd :=
  closed ⟨event "Einzelrecht endet" time, item.right, item.asset, .yes⟩
private def debtItem : AssetDebt := ⟨wealth, inventory,
  ⟨inventory.appointed, inventory.asset, inventory.right, wealth.id, .yes⟩, "Forderung F", "G", "B",
  event "Forderung gegen B entsteht" 6, .yes, .yes⟩
private def sameDayDebt : AssetDebt := { debtItem with originated := event "Forderung bei Bestellung" 10 }
private def segment : RecoverySegment := ⟨"Teilbetrag F-1", debtItem.claim, .yes⟩
private def balance : RecoverySegment := { segment with segment := "Restbetrag F-2" }
private def consumable : UsufructTransferAndSpecialCases.ConsumableUsufruct := ⟨
  ⟨inventory.right, ⟨inventory.asset, .movable⟩, wealth.grantor, wealth.holder,
    wealth.asOf, inventory.appointed, .yes, absent⟩, wealth.grantor, inventory.asset, .merchandiseStock, .yes, .yes⟩
private def replacement : ValueReplacement := ⟨consumable, segment, .yes⟩
private def notReplaced : CreditorObject := .originalNonReplaced .yes
private def selection : AssignedAssetSelection := ⟨warehouse.asset, warehouse, segment, .yes, .yes⟩
private def demand : AssetReturnDemand := ⟨debtItem, selection, .ordinary .yes, absent⟩
private def delivered : ReturnedForPayment := ⟨event "Gegenstand an Besteller zurückgegeben" 27, warehouse.asset,
  debtItem.claim, segment.segment, .yes, .yes, .yes⟩
private def selectedRightLaterEnded : AssetReturnDemand := { demand with
  selection := { selection with registeredUse := { warehouse with ends := expiry warehouse 30 } } }
private def performance : ProposedPerformance := ⟨debtItem, segment, "geschuldete Sache S", "geschuldete Sache S",
  .yes, .yes⟩
private def sale : ProposedAlienation := ⟨performance, selection, .yes, .yes, .assessed segment.segment .no⟩
private def balanceSale : ProposedAlienation := {
  sale with
  performance := { performance with segment := balance }
  selection := { selection with segment := balance }
  coverage := .assessed balance.segment .no
}

private def accrued : RecurringDebt := ⟨{ debtItem with matureAtReview := .no }, segment, 12, 15, .yes, .yes, .no, .yes⟩
private def otherPeriodic : RecurringDebt := { accrued with
  interestBearingAtAppointment := .no
  otherRecurringUnderOrdinaryIncome := .yes }
private def pastAfterEnd : RecurringDebt := { accrued with underlying := {
  accrued.underlying with asset := { inventory with ends := expiry inventory 17 } } }
private def waiver : LiabilityAgreement :=
  ⟨event "Haftungsbeschränkung vereinbart" 20, debtItem.claim, segment.segment, wealth.grantor, wealth.holder, .yes⟩
private def holderDefault : RelationshipDefault :=
  ⟨event "Verzug mit dieser Dauerleistung" 24, debtItem.claim, segment.segment, wealth.holder, .yes, .yes⟩
private def recurringDemand : AssetReturnDemand := ⟨accrued.underlying, selection, .recurring accrued, closed holderDefault⟩
private def purportedDefaultTooEarly : AssetReturnDemand := { recurringDemand with
  default := closed { holderDefault with observation := event "Behaupteter Eintritt vor der Forderungsentstehung" 5 } }

theorem separatelyConstitutedAssetsCases :
    (individualEstablishmentRule wealth warehouse).eventAt = some 11 ∧
    (individualEstablishmentRule wealth { warehouse with appointed := event "Andere Buchung" 11 }).guard.established false = true ∧
    (aggregateFormalScopeRule assets).supported = true ∧
    openResult (aggregateFormalScopeRule { assets with items := [warehouse], listComplete := .unknown }) = true ∧
    (aggregateFormalScopeRule { assets with items := [warehouse, warehouse] }).guard.established false = true ∧
    (assetScopeRule wealth { inventory with ends := expiry inventory 30 }).guard.established false = true ∧
    openResult (assetScopeRule wealth { inventory with ends := expiry inventory 10 }) = true ∧
    (estateAnalogyRule inherited inventory).supported = true ∧
    (creditorSatisfactionRule { debtItem with mass := inherited } notReplaced).supported = true ∧
    (estateAnalogyRule wealth inventory).guard.established false = true := by decide

theorem creditorClaimsAgainstUsufructCases :
    (creditorSatisfactionRule debtItem notReplaced).supported = true ∧
    (creditorSatisfactionRule sameDayDebt notReplaced).guard.established false = true ∧
    openResult (creditorSatisfactionRule { debtItem with
      cutoff := { debtItem.cutoff with legallyRelevantForThisClaim := .unknown } } notReplaced) = true ∧
    (creditorSatisfactionRule debtItem (.substitute replacement)).guard.established false = true ∧
    (substitutionRule debtItem replacement false).supported = true ∧
    (substitutionRule debtItem replacement true).supported = true ∧
    (substitutionRule debtItem { replacement with underlying := { consumable with item := "andere Ware" } } true).guard.established false = true ∧
    (UsufructTransferAndSpecialCases.consumableValueAtEndRule consumable).guard.established false = true := by decide

theorem grantorReturnAndPaymentCases :
    (grantorReturnRule demand).supported = true ∧
    (grantorReturnRule { demand with selection := { selection with preferable := .no } }).guard.established false = true ∧
    openResult (grantorReturnRule { demand with debt := { debtItem with matureAtReview := .unknown } }) = true ∧
    (grantorPaymentDutyRule demand delivered).eventAt = some 27 ∧
    (grantorPaymentDutyRule selectedRightLaterEnded delivered).eventAt = some 27 ∧
    (grantorPaymentDutyRule demand { delivered with sufficientForThisSegment := .no }).guard.established false = true ∧
    (grantorPaymentDutyRule demand { delivered with occurrence := event "Vorgang vor Bestellung" 9 }).guard.established false = true ∧
    (holderMayPerformRule performance).supported = true ∧
    (holderMayPerformRule { performance with offeredItem := "andere Sache" }).guard.established false = true ∧
    openResult (holderMayPerformRule { performance with legallyCapableOfSatisfaction := .unknown }) = true := by decide

theorem alienationLimitsPerExtentCases :
    (alienationRule sale false).supported = true ∧
    (alienationRule { sale with dangerIfWaitingForGrantor := .no } false).guard.established false = true ∧
    (alienationRule { sale with owedObjectOutsideUnderUsufruct := .no } false).guard.established false = true ∧
    (alienationRule { sale with selection := { selection with preferable := .no } } false).guard.established false = true ∧
    (alienationRule { sale with coverage := .verified replacement } true).supported = true ∧
    (alienationRule { sale with coverage := .verified replacement } false).guard.established false = true ∧
    (alienationRule balanceSale false).supported = true ∧
    openResult (alienationRule { balanceSale with coverage := .verified replacement } false) = true ∧
    openResult (alienationRule { balanceSale with coverage := .assessed segment.segment .no } false) = true := by decide

theorem recurringLiabilityAndDefaultCases :
    (recurringCreditorRule accrued true).supported = true ∧
    (recurringCreditorRule { accrued with underlying := sameDayDebt } true).supported = true ∧
    (recurringCreditorRule otherPeriodic false).supported = true ∧
    (recurringCreditorRule { otherPeriodic with underlying := sameDayDebt } false).guard.established false = true ∧
    (recurringCreditorRule pastAfterEnd true).supported = true ∧
    (recurringCreditorRule { pastAfterEnd with lastsThrough := 18 } true).guard.established false = true ∧
    (mandatoryLiabilityRule accrued waiver).supported = true ∧
    (mandatoryLiabilityRule accrued { waiver with holder := "D" }).guard.established false = true ∧
    (internalHolderDutyRule accrued).supported = true ∧
    (returnAfterDefaultRule recurringDemand).eventAt = some 24 ∧
    (returnAfterDefaultRule purportedDefaultTooEarly).guard.established false = true ∧
    (returnAfterDefaultRule { recurringDemand with default := absent }).guard.established false = true ∧
    openResult (returnAfterDefaultRule { recurringDemand with default := {} }) = true := by decide

private def demo (id description : String) (findings : List (Branch String))
    (issues : List String := []) : PackageCase :=
  ⟨"NV-" ++ id, description, findings, some 40, [], issues⟩

private def massExamples : List PackageCase := [
  demo "EINZELN-BESTELLT" "B hat für N den Nießbrauch an Waren W (t10) und am Grundstück L (t11) einzeln bestellt. Beide sind die vollständige Liste. Bei L sind dingliche Einigung und Zuordnung der Eintragung belegt."
    [individualEstablishmentRule wealth warehouse, individualEstablishmentRule wealth inventory,
      assetScopeRule wealth inventory, aggregateFormalScopeRule assets],
  demo "FALSCHE-BUCHUNG" "Die Einzelakte verweist auf eine andere Buchung am selben Zeittakt."
    [individualEstablishmentRule wealth { warehouse with appointed := event "Andere Buchung" 11 }],
  demo "TEIL-ERFASST" "L ist als einzelner Gegenstand belegt. Ob alle weiteren Vermögenspositionen erfasst wurden, bleibt offen."
    [individualEstablishmentRule wealth warehouse, assetScopeRule wealth warehouse,
      aggregateFormalScopeRule { assets with items := [warehouse], listComplete := .unknown }],
  demo "ANWENDUNG-NACH-ENDE" "Das Recht am Warenbestand endet t30 vor der heutigen Prüfung t40."
    [individualEstablishmentRule wealth inventory, assetScopeRule wealth { inventory with ends := expiry inventory 30 }],
  demo "ZEITGLEICHE-BESTELLUNG-ENDE" "Bestellung und behauptetes Ende stehen auf derselben Zeitmarke ohne festgestellte rechtliche Reihenfolge."
    [assetScopeRule wealth { inventory with ends := expiry inventory 10 }],
  demo "NACHLASS-ANALOG" "W ist als Nachlassbestandteil der Erbschaft E und der Einzelnießbrauch belegt. Die vorbestehende Forderung gegen den Besteller betrifft den bestimmten Befriedigungsumfang."
    [estateAnalogyRule inherited inventory, creditorSatisfactionRule { debtItem with mass := inherited } notReplaced],
  demo "KEIN-NACHLASS" "Der Einzelnießbrauch besteht; der bezeichnete Vermögenszuschnitt ist persönliches Vermögen und keine Erbschaft."
    [estateAnalogyRule wealth inventory]]

private def creditorExamples : List PackageCase := [
  demo "GLAEUBIGER-VOR-BESTELLUNG" "G hat seit t6 eine Forderung gegen B. Für W ist t10 rechtlich einschlägig; für diesen Gegenstand ist keine Wertersatzforderung an seine Stelle getreten."
    [creditorSatisfactionRule debtItem notReplaced],
  demo "GLAEUBIGER-GLEICHZEITIG" "Die Forderung entsteht erst am rechtlich einschlägigen Bestellungsstichtag t10."
    [creditorSatisfactionRule sameDayDebt notReplaced],
  demo "GLAEUBIGER-STICHTAG-OFFEN" "Die tatsächlichen Ereignisse stehen fest; die rechtliche Zuordnung der Bestellungszäsur bei der mehrstufigen Akte ist ungeklärt."
    [creditorSatisfactionRule { debtItem with cutoff := { debtItem.cutoff with legallyRelevantForThisClaim := .unknown } } notReplaced],
  demo "WERTERSATZ-SOFORT" "N wurde bei Bestellung Eigentümer der verbrauchbaren Handelsware. Der Gläubiger G beansprucht einen konkret abgegrenzten Teil. Der persönliche Wertersatz an B wegen Beendigung ist derzeit ausdrücklich noch nicht fällig."
    [creditorSatisfactionRule debtItem (.substitute replacement), substitutionRule debtItem replacement false,
      substitutionRule debtItem replacement true, UsufructTransferAndSpecialCases.consumableValueAtEndRule consumable],
  demo "ANDERER-WERTERSATZ" "Der Wertersatzbeleg nennt eine andere Sache."
    [substitutionRule debtItem { replacement with underlying := { consumable with item := "andere Ware" } } true]]

private def returnAndPerformanceExamples : List PackageCase := [
  demo "RUECKGABE-FORDERUNG-FAELLIG" "G kann die vorher entstandene fällige Forderung geltend machen. B wählt das im bezeichneten Umfang notwendige und vorzugsweise geeignete Grundstück L."
    [grantorReturnRule demand],
  demo "RUECKGABE-ANDERE-EIGNUNG" "L ist verfügbar, im Verhältnis zu den konkret bezeichneten Alternativen aber nicht vorzugsweise geeignet."
    [grantorReturnRule { demand with selection := { selection with preferable := .no } }],
  demo "RUECKGABE-FAELLIGKEIT-OFFEN" "Die frühere Forderung ist belegt; ob sie fällig ist, bedarf weiterer Feststellung."
    [grantorReturnRule { demand with debt := { debtItem with matureAtReview := .unknown } }],
  demo "BEFRIEDIGUNG-NACH-RUECKGABE" "N hat t27 den zugeordneten Gegenstand an B zurückgegeben. Seine Auskömmlichkeit ist für genau Teilbetrag F-1 belegt."
    [grantorPaymentDutyRule demand delivered],
  demo "BEFRIEDIGUNG-AUS-FRUEHERER-RUECKGABE" "Die hinreichende Rückgabe erfolgte t27. Das Recht am zurückgegebenen Gegenstand endet erst t30. Geprüft wird t40 die mit der Rückgabe ausgelöste Pflicht."
    [grantorPaymentDutyRule selectedRightLaterEnded delivered],
  demo "RUECKGABE-REICHT-NICHT" "Die tatsächliche Rückgabe ist belegt, für den geprüften Teilbetrag reicht sie ausdrücklich nicht."
    [grantorPaymentDutyRule demand { delivered with sufficientForThisSegment := .no }],
  demo "LEISTUNG-GESCHULDETE-SACHE" "N bietet genau die objektiv bestimmte, zur Erfüllung geeignete geschuldete Sache an."
    [holderMayPerformRule performance],
  demo "LEISTUNG-ANDERE-SACHE" "N bietet eine vom geschuldeten Gegenstand verschiedene Sache an."
    [holderMayPerformRule { performance with offeredItem := "andere Sache" }],
  demo "LEISTUNG-WIRKUNG-OFFEN" "Die geschuldete Sache ist angeboten. Ihre Erfüllungseignung gerade für diese Verbindlichkeit bleibt offen."
    [holderMayPerformRule { performance with legallyCapableOfSatisfaction := .unknown }]]

private def saleExamples : List PackageCase := [
  demo "VERAEUSSERUNG-GEFAHR" "S gehört dem betroffenen Vermögen nicht an. Gefahrloses Abwarten auf B ist ausgeschlossen. L ist vorzugsweise geeignet. Für F-1 ist rechtlich festgestellt, dass keine einschlägige Wertersatzpflicht besteht."
    [alienationRule sale false, alienationRule sale true],
  demo "VERAEUSSERUNG-KEINE-GEFAHR" "B kann ohne Gefahr abgewartet werden."
    [alienationRule { sale with dangerIfWaitingForGrantor := .no } false],
  demo "VERAEUSSERUNG-HERKUNFT" "Der geschuldete Gegenstand gehört zum belasteten Vermögen."
    [alienationRule { sale with owedObjectOutsideUnderUsufruct := .no } false],
  demo "VERAEUSSERUNG-AUSWAHL" "Ein anderer Gegenstand ist vorzugsweise geeignet."
    [alienationRule { sale with selection := { selection with preferable := .no } } false],
  demo "VERAEUSSERUNG-UMFANG" "Für F-1 besteht eine belegte Wertersatzpflicht. Für den davon abgegrenzten Rest F-2 ist rechtlich festgestellt, dass keine solche Pflicht besteht."
    [alienationRule { sale with coverage := .verified replacement } true,
      alienationRule { sale with coverage := .verified replacement } false, alienationRule balanceSale false],
  demo "VERAEUSSERUNG-FREMDER-UMFANG" "Der einzige Wertersatzbeleg betrifft F-1. Für den geprüften F-2 trifft die Akte keine Aussage."
    [alienationRule { balanceSale with coverage := .verified replacement } false]]

private def recurringExamples : List PackageCase := [
  demo "ZINS-DAUER" "Die Forderung war bei Bestellung verzinslich; der fällige Zins betrifft t12–t15 innerhalb der Dauer. Die Hauptforderung ist noch nicht fällig."
    [recurringCreditorRule accrued true, internalHolderDutyRule accrued],
  demo "ZINS-BEI-BESTELLUNG" "Die konkrete Forderung besteht bei Bestellung bereits und ist zu diesem Zeitpunkt verzinslich. Geprüft ist der spätere fällige Zinsabschnitt."
    [recurringCreditorRule { accrued with underlying := sameDayDebt } true],
  demo "WIEDERKEHRENDE-LEISTUNG" "Diese vorher entstandene Dauerforderung wird bei ordnungsmäßiger Verwaltung aus dem Ertrag bestritten."
    [recurringCreditorRule otherPeriodic false, internalHolderDutyRule otherPeriodic],
  demo "WIEDERKEHREND-ENTSTEHT-ZU-SPAET" "Die Forderung für die sonstige Dauerleistung entsteht erst zur Bestellungszäsur."
    [recurringCreditorRule { otherPeriodic with underlying := sameDayDebt } false],
  demo "ZINS-ABSCHNITT-VOR-ENDE" "Der Nießbrauch endet t17. Geprüft wird t40 allein der fällige Zins aus t12–t15."
    [recurringCreditorRule pastAfterEnd true],
  demo "ZINS-ABSCHNITT-UEBER-ENDE" "Der konkret beanspruchte Zinszeitraum reicht von t12 bis t18; der Nießbrauch endet bereits t17. Geprüft ist der gesamte beanspruchte Abschnitt."
    [recurringCreditorRule { pastAfterEnd with lastsThrough := 18 } true]
    ["Die rechtliche Abgrenzung eines kürzeren selbständigen Leistungsumfangs wird gesondert eingegeben."],
  demo "HAFTUNGSVEREINBARUNG" "B und N versuchen t20, die gesetzliche Haftung gegenüber Gläubiger G für dessen konkrete Leistung zu begrenzen."
    [mandatoryLiabilityRule accrued waiver, internalHolderDutyRule accrued],
  demo "HAFTUNG-ANDERE-PERSON" "Die behauptete Vereinbarung stammt von B und einem Dritten; der Nießbraucher N ist daran nicht beteiligt."
    [mandatoryLiabilityRule accrued { waiver with holder := "D" }],
  demo "VERZUG-BEI-DAUERLEISTUNG" "Die fällige Dauerleistung ist bestimmt. N gerät t24 mit der gerade dafür bestehenden internen Pflicht in Verzug."
    [grantorReturnRule recurringDemand, returnAfterDefaultRule recurringDemand],
  demo "VERZUG-VOR-FORDERUNGSENTSTEHUNG" "Die interne Befriedigungspflicht besteht t40. Als angeblicher Verzugszeitpunkt ist t5 vor Entstehung der zugrunde liegenden Forderung t6 angegeben."
    [internalHolderDutyRule accrued, returnAfterDefaultRule purportedDefaultTooEarly],
  demo "DAUERLEISTUNG-OHNE-VERZUG" "Die interne Befriedigungspflicht besteht, Verzug ist laut vollständiger Akte ausdrücklich nicht eingetreten."
    [internalHolderDutyRule accrued, returnAfterDefaultRule { recurringDemand with default := absent }],
  demo "VERZUG-OFFEN" "Die interne Befriedigungspflicht besteht; wie § 286 in dieser Akte zu beurteilen ist, bleibt ungeklärt."
    [internalHolderDutyRule accrued, returnAfterDefaultRule { recurringDemand with default := {} }]
    ["Eintritt und Zuordnung des Verzugs im internen Verhältnis sind externe Voraussetzungen."]]

def package : Package := {
  id := "usufruct-of-assets-and-inheritances"
  title := "Nießbrauch an einem Vermögen oder einer Erbschaft (§§ 1085–1089 BGB)"
  cases := massExamples ++ creditorExamples ++ returnAndPerformanceExamples ++ saleExamples ++ recurringExamples
}

end GermanLegalLean.BGB.UsufructOfAssetsAndInheritances
