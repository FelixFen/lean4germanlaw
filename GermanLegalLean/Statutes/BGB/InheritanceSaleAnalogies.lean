import GermanLegalLean.Statutes.BGB.InheritanceSaleDelivery
import GermanLegalLean.Statutes.BGB.GiftAgreementAndForm

namespace GermanLegalLean.BGB.InheritanceSaleAnalogies

open CompulsoryShareBasics (fact gap emit)
open CompulsoryShareDeprivation (strictlyBefore)
open PerformanceBreach (Occurrence)
open InheritanceSaleAgreement (Key Review)
open InheritanceSaleDelivery (Depletion LegalDefect Money Delivery)

abbrev earlierSaleSource := "bgb.2385.1.1.corresponding-rules-for-resale-of-contractually-acquired-inheritance"
abbrev otherAgreementSource := "bgb.2385.1.1.corresponding-rules-for-other-contracts-alienating-an-inheritance"
abbrev giftLossSource := "bgb.2385.2.1.donor-has-no-replacement-duty-for-specified-prior-depletions"
abbrev giftDefectSource := "bgb.2385.2.2.donor-is-exempt-from-estate-title-warranty"
abbrev fraudSource := "bgb.2385.2.2.donor-owes-damage-caused-by-fraudulent-concealment-of-title-defect"

structure GiftPerformanceForm where
  contract : Key
  legalGift : GiftAgreementAndForm.Review
  promise : GiftAgreementAndForm.GiftPromise
  form : GiftAgreementAndForm.PromiseForm
  performance : GiftAgreementAndForm.ActualGiftPerformance
  performed : Occurrence
  entirePromisedInheritanceInTheRecordedContractScope : Evidence := .unknown
  deriving Repr

def GiftPerformanceForm.satisfies (a : GiftPerformanceForm) (r : Review) : Guard :=
  let c := r.contract
  let s := otherAgreementSource
  .all [
    .check "Die Heilung der Form betrifft genau dieselbe Schenkungsvereinbarung, Erbschaft und beide im Vertrag bezeichneten Personen"
      (a.contract == c.key && c.kind == .gift && a.legalGift.ref.transaction == c.deed &&
        a.legalGift.ref.donor == c.seller && a.legalGift.ref.donee == c.buyer && a.legalGift.ref.subject == c.estate.estate &&
        a.legalGift.asOf.tick? == some c.estate.asOf &&
        (a.promise.concluded.when?.bind (·.tick?)) == some c.agreedAt.atTime &&
        (a.performance.effected.when?.bind (·.tick?)) == some a.performed.atTime && !a.performed.name.isEmpty),
    (match a.promise.kind with
     | .giftPromise => .top
     | _ => .bottom),
    a.performed.observed c.estate.asOf "Tatsächlich bewirkte vollständige Schenkungsleistung für diesen genau bezeichneten Vertrag" [s],
    (if c.agreedAt.name == a.performed.name && c.agreedAt.established == .yes && a.performed.established == .yes &&
        c.agreedAt.atTime != a.performed.atTime then
      fact s "Vereinbarung und tatsächliche Schenkungsleistung teilen dieselbe Kennung mit unterschiedlichen bestätigten Zeitpunkten" .disputed
     else .top),
    fact s "Die konkret bewirkte Leistung deckt genau die vollständige in diesem Vertrag bezeichnete Erbschaft im zugesagten Ausschnitt"
      a.entirePromisedInheritanceInTheRecordedContractScope,
    a.promise.healed a.form a.performance a.legalGift]

inductive SpecialForm where
  | sameNotarialStandard
  | performedGift (f : GiftPerformanceForm)
  | separatelyDetermined (basis : String) (legallyEstablishedForExactlyThisTransaction : Evidence)
  | unknown | disputed
  deriving Repr

structure Assessment where
  transfer : Review
  form : SpecialForm
  extentCorrespondingToThePrinciplesOfEstateSale : Evidence := .unknown

def Assessment.formSatisfied (v : Assessment) (s : String) : Guard := match v.form with
  | .sameNotarialStandard => v.transfer.formSatisfied s
  | .performedGift f => f.satisfies v.transfer
  | .separatelyDetermined basis e => .all [
    .check "Für diesen konkret bezeichneten entsprechend zu prüfenden Vertrag ist die maßgebliche Rechtsgrundlage benannt" !basis.isEmpty,
    fact s "Die hierfür anwendbare Form ist in diesem konkret zugeordneten Einzelfall wirksam gewahrt" e]
  | .unknown => gap s "Die entsprechend oder sonst geltende Form ist für genau diese Vereinbarung geprüft"
  | .disputed => fact s "Die für diesen konkret bezeichneten Vertrag geltende Form ist streitig" .disputed

def Assessment.common (v : Assessment) (s : String) : Guard :=
  let a := v.transfer.contract
  .all [a.bound s,v.formSatisfied s,
    fact s "Die Voraussetzungen der rechtsgeschäftlichen Vereinbarung und ihre übrige Wirksamkeit sind für beide Parteien geprüft"
      a.ordinaryLegalRequirementsForBothParties,
    fact s "Die auf Veräußerung der konkret bereits angefallenen Erbschaft gerichtete Vereinbarung ist in diesem Umfang entsprechend einzuordnen"
      v.extentCorrespondingToThePrinciplesOfEstateSale]

def Assessment.resale (v : Assessment) : Guard :=
  let a := v.transfer.contract
  .all [v.common earlierSaleSource,v.transfer.formSatisfied earlierSaleSource,
    match a.kind with
    | .sale => a.previouslyAcquired earlierSaleSource
    | .gift | .otherContractualAlienation => .bottom
    | .unknown => gap earlierSaleSource "Verkauf einer konkret zuvor durch Vertrag erworbenen Erbschaft ist rechtlich eingeordnet"
    | .disputed => fact earlierSaleSource "Der Verkauf der vertraglich erworbenen Erbschaft ist streitig" .disputed]

def Assessment.otherAlienation (v : Assessment) : Guard :=
  let a := v.transfer.contract
  let giftForm := match v.form with
    | .performedGift proof => proof.satisfies v.transfer
    | _ => v.transfer.formSatisfied otherAgreementSource
  .all [v.common otherAgreementSource,if a.kind == .gift then giftForm else .top,
    match a.kind with
    | .gift | .otherContractualAlienation =>
      match a.title with
      | .acquiredUnderEarlierAgreement .. => a.previouslyAcquired otherAgreementSource
      | _ => .any [a.vestedInheritance otherAgreementSource,
        fact otherAgreementSource "Der konkrete andere Vertrag erfasst seinem Inhalt nach die dem Veräußerer zugeschriebene angefallene Erbschaft"
          a.agreementDealsWithTheIdentifiedVestedEstateAsTheSellersRight]
    | .sale => .bottom
    | .unknown => gap otherAgreementSource "Die andere auf Veräußerung dieser Erbschaft gerichtete Vereinbarung ist rechtlich eingeordnet"
    | .disputed => fact otherAgreementSource "Der konkret beurteilte andere Vertrag über die Erbschaft ist streitig" .disputed]

def Assessment.effectEvent (v : Assessment) : Occurrence :=
  match v.form with
  | .performedGift f => f.performed
  | _ => v.transfer.contract.agreedAt

def Assessment.effectAt (v : Assessment) : Tick := v.effectEvent.atTime

def Assessment.gift (v : Assessment) : Guard := .all [v.otherAlienation,
  .check "Der hier geprüfte andere Vertrag ist eine Schenkung der konkret bezeichneten Erbschaft" (v.transfer.contract.kind == .gift)]

def Assessment.deliveryOwed (v : Assessment) (d : Delivery) : Guard := .all [
  .any [v.resale,v.otherAlienation],d.withinTheTransfer v.transfer v.effectEvent]

def Assessment.deliveryFinding (v : Assessment) (d : Delivery) : Branch String :=
  let a := v.transfer.contract
  let source := if a.kind == .sale then earlierSaleSource else otherAgreementSource
  let basis := v.deliveryOwed d
  ⟨"2385-corresponding-delivery-of-this-exact-estate-asset",
    [source,d.origin.source],a.deed ++ " · " ++ a.seller ++ " · " ++ a.buyer ++ " · " ++ d.parcel.asset ++ " · " ++ d.parcel.extent,
    "In entsprechender Anwendung von § 2374 muss der Veräußerer diesen konkret erfassten Gegenstand oder das zugeordnete Recht im genau bestimmten Umfang übertragen.",
    basis,if basis.established then some v.effectAt else none⟩

def Assessment.findings (v : Assessment) : List (Branch String) :=
  let a := v.transfer.contract
  let subject := a.deed ++ " · " ++ a.estate.estate ++ " · " ++ a.seller ++ " · " ++ a.buyer
  [emit "2385-sale-of-an-estate-acquired-in-a-prior-contract-carries-corresponding-rules" subject
    "Die Vorschriften über den Erbschaftskauf finden auf den konkreten Verkauf der zuvor vertraglich erworbenen Erbschaft entsprechend Anwendung."
    earlierSaleSource v.resale (some v.effectAt),
   emit "2385-other-agreement-alienating-the-identified-estate-carries-corresponding-rules" subject
    "Für den konkret bezeichneten anderen Vertrag über die angefallene oder anderweit erworbene Erbschaft gelten die Erbschaftskaufvorschriften in dem rechtlich geprüften entsprechenden Umfang."
    otherAgreementSource v.otherAlienation (some v.effectAt)]

def GiftLoss.qualifies (d : Depletion) (v : Assessment) : Guard :=
  let a := v.transfer.contract
  .all [v.gift,
    .check "Schenkung, Vermögensverlust oder unentgeltliche Verfügung und konkreter Gegenstand sind demselben Nachlassausschnitt zugeordnet"
      (d.parcel.bound v.transfer && !d.happened.name.isEmpty),
    d.happened.observed a.estate.asOf "Konkreter Verbrauch oder unentgeltliche Verfügung vor der Schenkung des Nachlasses" [giftLossSource],
    strictlyBefore a.opening d.happened giftLossSource "Der konkrete Vorgang betrifft den bereits angefallenen Nachlassgegenstand",
    strictlyBefore d.happened v.effectEvent giftLossSource "Verbrauch oder unentgeltliche Verfügung hat vor der konkret wirksam beurteilten Schenkung stattgefunden",
    fact giftLossSource "Dieser konkrete Vorgang betraf die verschenkte Erbschaft und wurde der Schenkerperson rechtlich als Verbrauch oder unentgeltliche Verfügung zugeordnet"
      d.estateItemInSoldExtent,
    fact giftLossSource "Die ausgeführte Art der Verfügung oder des Verbrauchs ist bestimmt" d.concreteActOrOtherLossIsActuallyDetermined,
    fact giftLossSource "Der konkret erfasste Verbrauch oder die Verfügung stammt von dem bezeichneten Schenker" d.attributedToTheSellerWhenRequired,
    match d.kind with
    | .consumed | .givenAwayWithoutConsideration | .gratuitouslyEncumbered => .top
    | .unknown => gap giftLossSource "Erfasste Art des vorangegangenen konkreten Vermögensvorgangs ist bestimmt"
    | .disputed => fact giftLossSource "Die gesetzlich erfasste Art des konkreten Verbrauchs oder der unentgeltlichen Verfügung ist streitig" .disputed
    | _ => .bottom]

def GiftLoss.finding (d : Depletion) (v : Assessment) : Branch String :=
  let a := v.transfer.contract
  emit "2385-donor-exempt-from-replacing-the-identified-prior-depletion" (a.deed ++ " · " ++ a.seller ++ " · " ++ a.buyer ++ " · " ++ d.parcel.asset ++ " · " ++ d.parcel.extent)
    "Der Schenker schuldet für den konkret festgestellten vorherigen Verbrauch, die unentgeltliche Veräußerung oder die unentgeltliche Belastung keinen Ersatz nach der entsprechend angepassten Erbschaftskaufregel."
    giftLossSource (GiftLoss.qualifies d v) (some v.effectAt)

def GiftTitleDefect.qualifies (d : LegalDefect) (v : Assessment) : Guard :=
  let a := v.transfer.contract
  .all [v.gift,
    .check "Rechtsmangel betrifft die bezeichnete Schenkung und ihren konkreten Zeitpunkt"
      (d.contract == a.key && !d.scope.isEmpty && d.measuredAt == v.effectAt),
    match d.kind with
    | .sellersLackOfInheritanceTitle => .deny (match a.title with
      | .acquiredUnderEarlierAgreement .. => a.previouslyAcquired giftDefectSource
      | _ => a.vestedInheritance giftDefectSource)
    | .coveredBurden _ designation e => .all [.check "Der konkret beurteilte Rechtsmangel ist genau bezeichnet" !designation.isEmpty,
      fact giftDefectSource "Die aufgeführte rechtliche Belastung betrifft die konkret verschenkte Erbschaft im bezeichneten Umfang" e]
    | .otherRight _ => .bottom
    | .unknown => gap giftDefectSource "Rechtsmangel der Erbschaft ist für den hier beurteilten Ausschnitt konkret eingeordnet"
    | .disputed => fact giftDefectSource "Maßgeblicher Rechtsmangel der Erbschaft ist streitig" .disputed]

def GiftTitleDefect.finding (d : LegalDefect) (v : Assessment) : Branch String :=
  let a := v.transfer.contract
  emit "2385-donor-has-no-ordinary-liability-for-the-estate-title-defect" (a.deed ++ " · " ++ a.seller ++ " · " ++ a.buyer ++ " · " ++ d.scope)
    "Für den bezeichneten Rechtsmangel der konkret geschenkten Erbschaft schuldet der Schenker die Gewährleistung nach § 2376 nicht."
    giftDefectSource (GiftTitleDefect.qualifies d v) (some v.effectAt)

structure Concealment where
  gift : Key
  giftDefect : LegalDefect
  concealedBy : String
  concealedFrom : String
  concealment : Occurrence
  fraudIsEstablishedForThisSpecificRightDefect : Evidence := .unknown
  damage : Occurrence
  amount : Money
  causallyIncurredDamageDueToThisSpecificConcealment : Evidence := .unknown
  deriving Repr

def Concealment.damagesGround (d : Concealment) (v : Assessment) : Guard :=
  let a := v.transfer.contract
  .all [GiftTitleDefect.qualifies d.giftDefect v,
    .check "Rechtsmangel, konkrete Arglist, Schenker, Beschenkter und Schaden sind dem ausgewerteten Schenkungsvorgang zugeordnet"
      (d.gift == a.key && d.concealedBy == a.seller && d.concealedFrom == a.buyer && !d.concealment.name.isEmpty &&
        !d.damage.name.isEmpty),
    d.concealment.observed v.effectAt "Konkret festgestelltes arglistiges Verschweigen für diese Schenkung" [fraudSource],
    d.damage.observed a.estate.asOf "Tatsächlicher kausal belegter Schaden der konkret beschenkten Person" [fraudSource],
    (let reused (x y : Occurrence) := x.established == .yes && y.established == .yes && x.name == y.name && x.atTime != y.atTime
     if reused a.agreedAt d.concealment || reused a.agreedAt d.damage || reused v.effectEvent d.concealment || reused v.effectEvent d.damage then
       fact fraudSource "Schenkungsabschluss oder Bewirkung teilt mit Arglist oder Schaden dieselbe Kennung bei verschiedenen Zeiten" .disputed
     else .top),
    strictlyBefore d.concealment d.damage fraudSource "Der konkret festgestellte Schaden folgt der hier ausgewerteten Arglist",
    fact fraudSource "Der Schenker hat gerade den für diese Erbschaft erfassten Rechtsmangel arglistig verschwiegen"
      d.fraudIsEstablishedForThisSpecificRightDefect,
    fact fraudSource "Der konkret bezifferte Schaden in der bezeichneten Währung entstand gerade durch dieses arglistige Verschweigen"
      d.causallyIncurredDamageDueToThisSpecificConcealment]

def Concealment.damagesOwed (d : Concealment) (v : Assessment) : Guard := .all [d.damagesGround v,
  .check "Positiver Schadensbetrag und dessen Währung sind für den konkret zugeordneten Schaden bestimmt"
    (!d.amount.currency.isEmpty && 0 < d.amount.units)]

def Concealment.finding (d : Concealment) (v : Assessment) : Branch String :=
  let a := v.transfer.contract
  emit "2385-fraudulent-concealment-of-the-specific-title-defect-causes-damages"
    (a.deed ++ " · " ++ a.seller ++ " · " ++ a.buyer ++ " · " ++ d.giftDefect.scope ++ " · " ++ d.damage.name)
    ("Der Schenker hat wegen des konkret festgestellten arglistigen Verschweigens den dadurch entstandenen Schaden in Höhe von " ++ d.amount.text ++ " zu ersetzen.")
    fraudSource (d.damagesOwed v) (some (max d.damage.atTime v.effectAt))

namespace Examples

open InheritanceSaleAgreement.Examples (estate sale happening reviewed)
open AvoidanceGrounds (Moment)

private def resale : Assessment :=
  let title := InheritanceSaleAgreement.Title.acquiredUnderEarlierAgreement
    (happening "Belegter Erwerb der Erbschaft aus Vorvertrag" 230) "Frühere Kaufurkunde VA45" .yes
  let a := {sale with deed := "Weiterverkauf des vertraglich erworbenen Nachlasses",title := title}
  ⟨reviewed a,.sameNotarialStandard,.yes⟩
private def prematureTitle : Assessment :=
  let title := InheritanceSaleAgreement.Title.acquiredUnderEarlierAgreement
    (happening "Vermeldeter früherer Erwerb noch vor dem Erbfall" 50) "Frühere Kaufurkunde VA45" .yes
  let a := {resale.transfer.contract with title := title}
  ⟨reviewed a,.sameNotarialStandard,.yes⟩
private def unsureResale : Assessment :=
  let title := InheritanceSaleAgreement.Title.acquiredUnderEarlierAgreement
    (happening "Erfasste Handlung des Vorvertrags" 230) "Frühere Kaufurkunde VA45" .unknown
  let a := {resale.transfer.contract with title := title}
  ⟨reviewed a,.sameNotarialStandard,.yes⟩
private def privatelyResold : Assessment :=
  let a := {resale.transfer with form := .onlyPrivateWriting}
  ⟨a,.separatelyDetermined "Nur als privatschriftlich bezeichnete Vereinbarung" .yes,.yes⟩
private def transferForAnotherReason : Assessment :=
  let a := {sale with deed := "Andere konkrete Nachlassübertragung G44",kind := .otherContractualAlienation}
  ⟨reviewed a,.sameNotarialStandard,.yes⟩
private def donated : Assessment :=
  let a := {sale with deed := "Beurkundete Schenkung des angefallenen Nachlasses Z18",kind := .gift}
  ⟨reviewed a,.sameNotarialStandard,.yes⟩
private def giftOnlyInWriting : Assessment := {donated with transfer.form := .onlyPrivateWriting}

private def date (d : Std.Time.Day.Ordinal) : Moment := ⟨Std.Time.PlainDate.ofYearMonthDayClip 2026 12 d,0⟩
private def on (n : Std.Time.Day.Ordinal) : Tick := (date n).tick?.getD 0
private def actualPromise : InheritanceSaleAgreement.Agreement := {
  donated.transfer.contract with
  estate := {estate with asOf := on 12,fallAt := on 1}
  agreedAt := happening "Privates Schenkungsversprechen Z42" (on 4)
  opening := happening "Belegter Erbfall im Schenkungsvorgang" (on 1)
  deed := "Vertrag mit tatsächlich bewirkter Nachlassschenkung Z42"}
private def onPerformance : GiftPerformanceForm :=
  let a := actualPromise
  let ref : GiftAgreementAndForm.GiftRef := ⟨a.deed,a.seller,a.buyer,a.estate.estate⟩
  let giftReview : GiftAgreementAndForm.Review := ⟨ref,date 12,.yes⟩
  let promise : GiftAgreementAndForm.GiftPromise := ⟨ref,"Konkrete formbedürftige Erklärung des Schenkers",
    "Gesamte geprüfte Erbschaft übertragen",.giftPromise,.occurred (date 4),.yes,.yes⟩
  let form : GiftAgreementAndForm.PromiseForm := ⟨ref,promise.declaration,.occurred (date 4),.yes,
    {jointNotarialRecording := .no,judicialSettlement := .no}⟩
  let paid : GiftAgreementAndForm.ActualGiftPerformance := ⟨ref,promise.declaration,promise.promisedPerformance,.occurred (date 6),.yes⟩
  ⟨a.key,giftReview,promise,form,paid,happening "Vollständig bewirkte Schenkungsleistung" (on 6),.yes⟩
private def healed : Assessment := ⟨⟨actualPromise,.onlyPrivateWriting⟩,.performedGift onPerformance,.yes⟩
private def onlyPartlyPerformed : Assessment := ⟨healed.transfer,
  .performedGift {onPerformance with performance.completeLegalPerformanceWithinThisPromiseScope := .no},.yes⟩

private def transferredAsset (v : Assessment) : Delivery :=
  ⟨⟨v.transfer.contract.key,"Beim maßgeblichen Vertragserwerb vorhandenes Nachlassgrundstück", "Gebuchter Anteil G76"⟩,
    .tangible,.existingEstateItem .yes,v.effectAt,.yes,.yes⟩

private def differentAsset : Delivery := {transferredAsset resale with parcel.sale.deed := "Andere Schenkung"}

private def depreciation (v : Assessment) (k : InheritanceSaleDelivery.DepletionKind) (when : Tick) : Depletion :=
  ⟨⟨v.transfer.contract.key,"Betroffene historische Nachlassposition", "Konkret ausgewerteter Bruchteil"⟩,
    happening "Konkret zugeordneter Verbrauch oder unentgeltliche Verfügung" when,k,.yes,.yes,.yes⟩
private def consumed : Depletion := depreciation donated .consumed 248
private def disposed : Depletion := depreciation donated .givenAwayWithoutConsideration 264
private def encumbered : Depletion := depreciation donated .gratuitouslyEncumbered 293
private def beforeHealed : Depletion := depreciation healed .consumed (on 5)
private def afterGift : Depletion := depreciation donated .givenAwayWithoutConsideration 490
private def giftDefect : LegalDefect := ⟨donated.transfer.contract.key,"Konkret verschwiegene Pflichtteilslast der Schenkung",
  donated.transfer.contract.agreedAt.atTime,.coveredBurden .compulsoryShareBurden "Festgestellte Nachlasspflichtteilslast" .yes⟩
private def withDamage : Concealment := ⟨donated.transfer.contract.key,giftDefect,sale.seller,sale.buyer,
  happening "Konkrete arglistige Fehlinformation zur Schenkung" 283,.yes,happening "Dadurch entstandener bezifferter Schaden" 480,
  ⟨36000,"EUR"⟩,.yes⟩
private def noFraud : Concealment := {withDamage with fraudIsEstablishedForThisSpecificRightDefect := .no}
private def otherDamage : Concealment := {withDamage with causallyIncurredDamageDueToThisSpecificConcealment := .no}
private def wrongParty : Concealment := {withDamage with concealedFrom := "Anderer Schenkungsempfänger"}
private def damageAlias : Concealment := {withDamage with damage.name := donated.transfer.contract.agreedAt.name}
private def healedDefect : LegalDefect := {giftDefect with contract := healed.transfer.contract.key,measuredAt := healed.effectAt}
private def lateFraud : Concealment := {
  withDamage with
  gift := healed.transfer.contract.key
  giftDefect := healedDefect
  concealment := happening "Belegtes Verschweigen zwischen Versprechen und tatsächlicher Leistung" (on 5)
  damage := happening "Tatsächlicher Schaden nach der wirksamen Schenkung" (on 7)}

set_option maxHeartbeats 70000000
set_option maxRecDepth 18000

theorem the_resale_and_other_alienation_bases_keep_earlier_ownership_and_actual_form :
    resale.resale.established && transferForAnotherReason.otherAlienation.established &&
    prematureTitle.resale.established false && !unsureResale.resale.established &&
    donated.gift.established && giftOnlyInWriting.gift.established false &&
    healed.gift.established && onlyPartlyPerformed.gift.established false && privatelyResold.resale.established false := by decide +kernel

theorem corresponding_delivery_reuses_the_actual_transfer_requirement_without_fictional_heirship :
    (resale.deliveryOwed (transferredAsset resale)).established &&
    !((transferredAsset resale).constructedScope resale.transfer).established &&
    (resale.deliveryOwed differentAsset).established false &&
    (healed.deliveryOwed (transferredAsset healed)).established := by decide +kernel

theorem earlier_depletions_of_a_gift_are_confined_to_the_exact_asset_and_act :
    (GiftLoss.qualifies consumed donated).established && (GiftLoss.qualifies disposed donated).established &&
    (GiftLoss.qualifies encumbered donated).established && (GiftLoss.qualifies afterGift donated).established false &&
    (GiftLoss.qualifies beforeHealed healed).established && (GiftLoss.qualifies consumed resale).established false := by decide +kernel

theorem the_specific_fraud_damage_path_does_not_restore_general_title_warranty :
    (GiftTitleDefect.qualifies giftDefect donated).established && (withDamage.damagesOwed donated).established &&
    (noFraud.damagesOwed donated).established false && (otherDamage.damagesOwed donated).established false &&
    (wrongParty.damagesOwed donated).established false && (damageAlias.damagesOwed donated).gaps.any (·.evidence == .disputed) &&
    (GiftTitleDefect.qualifies healedDefect healed).established && (lateFraud.damagesOwed healed).established := by decide +kernel

private def row (id desc : String) (results : List (Branch String)) (asOf : Tick := estate.asOf) : PackageCase :=
  ⟨"ISAN-" ++ id,desc,results,some asOf,[],
    ["Der konkrete Veräußerungsweg, die rechtlich einschlägige Form und eine gegebenenfalls bewirkte Heilungsleistung sind als getrennte Vorgänge erfasst."]⟩

def cases : List PackageCase := [
  row "RESALE-OF-A-CONTRACTUALLY-ACQUIRED-ESTATE" "Der Verkäufer hat diesen bereits angefallenen Nachlass zuvor vertraglich erworben. Beim formwirksamen Weiterverkauf ist das im genau geprüften Ausschnitt vorhandene Grundstück zu übertragen." (resale.findings ++ [resale.deliveryFinding (transferredAsset resale)]),
  row "OTHER-TRANSFER-DOES-NOT-SUPPORT-DELIVERY" "Der Gegenstandsbeleg ist auf einen anderen als den geprüften Vertrag bezogen." [resale.deliveryFinding differentAsset],
  row "PRIOR-ACQUISITION-ALLEGED-BEFORE-DEATH" "Der konkret vorgebrachte frühere Erwerbsakt wäre vor dem belegten Erbfall erfolgt." prematureTitle.findings,
  row "DID-EARLIER-CONTRACT-TRANSFER-THIS-SAME-ESTATE" "Die Anwendung auf den Weiterverkauf hängt von der noch offenen vertragsbezogenen Erwerbswirkung eines konkret bezeichneten früheren Geschäfts ab." unsureResale.findings,
  row "PRIVATE-WRITING-DOES-NOT-PERFECT-RESALE-FORM" "Die behauptete anderweitig feststehende Form bezeichnet gerade nur die Privatschrift über den Weiterverkauf." privatelyResold.findings,
  row "OTHER-ALIENATION-OF-THE-ORIGINALLY-INHERITED-ESTATE" "Der eigenständig formwirksame Erwerbsvertrag ist auf die Übertragung genau des bereits ererbten Nachlasses gerichtet." transferForAnotherReason.findings,
  row "VALIDLY-RECORDED-GIFT-OF-VESTED-ESTATE" "Der bereits angefallene Nachlass wird durch tatsächlich beurkundete Vereinbarung im bezeichneten Umfang verschenkt." donated.findings,
  row "PRIVATE-WRITING-WITHOUT-EFFECTIVE-GIFT" "Eine formlose Schenkungsabrede wurde nur privatschriftlich geschlossen. Eine formheilende Leistung fehlt in dieser Akte." giftOnlyInWriting.findings,
  row "GIFT-HEALED-BY-FULL-PERFORMANCE" "Die für das privatschriftliche Schenkungsversprechen geschuldete Leistung ist vollständig bewirkt. Maßgeblicher Zeitpunkt für den konkret erfassten Übertragungsausschnitt ist der tatsächliche Wirksamkeitsvorgang." (healed.findings ++ [healed.deliveryFinding (transferredAsset healed)]) (on 12),
  row "GIFT-ONLY-PARTLY-PERFORMED" "Die konkret zugeordnete Heilungsakte weist nur eine Teilbewirkung des Versprechens aus." onlyPartlyPerformed.findings (on 12),
  row "DONOR-EXEMPT-FOR-PRIOR-CONSUMPTION" "Ein identifizierter Nachlassgegenstand wurde vom Schenker vor Wirksamkeit der Schenkung im genannten Umfang verbraucht." [GiftLoss.finding consumed donated],
  row "DONOR-EXEMPT-FOR-PRIOR-GRATUITOUS-DISPOSAL" "Der Schenker hatte einen bezeichneten Nachlassgegenstand bereits vor der Schenkung unentgeltlich veräußert." [GiftLoss.finding disposed donated],
  row "DONOR-EXEMPT-FOR-PRIOR-GRATUITOUS-ENCUMBRANCE" "Vor der Schenkung belastet der Schenker den konkret identifizierten Nachlassgegenstand unentgeltlich." [GiftLoss.finding encumbered donated],
  row "LOSS-AFTER-EFFECTIVE-GIFT" "Die erfasste Verfügung liegt erst nach der zugeordneten Schenkung." [GiftLoss.finding afterGift donated],
  row "DEPLETION-BEFORE-THE-FORM-WAS-CURED" "Der zugeordnete Nachlassgegenstand wird vor der tatsächlichen Bewirkung der formheilenden Schenkungsleistung verbraucht." [GiftLoss.finding beforeHealed healed] (on 12),
  row "NO-ORDINARY-TITLE-WARRANTY-FOR-THE-SPECIFIC-GIFT-DEFECT" "Die beurteilte Nachlasspflichtteilslast betrifft genau die geschenkte Erbschaft." [GiftTitleDefect.finding giftDefect donated],
  row "FRAUDULENTLY-CONCEALED-DEFECT-CAUSES-PROVEN-DAMAGE" "Arglistiges Verschweigen gerade dieser Pflichtteilslast führt nachweislich zu dem konkret bezifferten Schaden der beschenkten Person." [GiftTitleDefect.finding giftDefect donated,withDamage.finding donated],
  row "GIFT-DEFECT-KNOWN-BUT-NO-FRAUD" "Der Rechtsmangel der geschenkten Erbschaft ist belegt. Arglistiges Verschweigen ist nach fallbezogener Prüfung verneint." [GiftTitleDefect.finding giftDefect donated,noFraud.finding donated],
  row "FRAUD-WITH-UNRELATED-DAMAGE" "Arglist ist belegt. Der tatsächlich eingetretene Schaden ist ausdrücklich auf eine andere Ursache zurückzuführen." [otherDamage.finding donated],
  row "DAMAGE-ALIAS-TO-CONCLUSION" "Die positiv belegte Schenkungsabrede und der tatsächlich später eingetretene Schaden teilen eine Ereigniskennung." [damageAlias.finding donated],
  row "CONCEALMENT-BEFORE-HEALING-OF-THE-GIFT" "Der Schenker verschweigt den Rechtsmangel nach dem Versprechen und vor Wirksamkeit durch vollständige Bewirkung. Der konkrete hierdurch entstandene Schaden ist positiv belegt."
    [GiftTitleDefect.finding healedDefect healed,lateFraud.finding healed] (on 12)]

end Examples

def package : Package := ⟨"inheritance-sale-analogies","Weiterverkauf, andere Nachlassveräußerung und besondere Regeln der Schenkung",Examples.cases⟩

end GermanLegalLean.BGB.InheritanceSaleAnalogies
