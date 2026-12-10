import GermanLegalLean.Statutes.BGB.ChildFamilyObligations
import GermanLegalLean.Statutes.BGB.CareAdministration
import GermanLegalLean.Statutes.BGB.AdultCareDutiesAndWishes
import GermanLegalLean.Statutes.BGB.AvoidanceGrounds

namespace GermanLegalLean.BGB.ChildAdvancementFunding

open ChildFamilyObligations (Pair ParentageAt)
open AvoidanceGrounds (Moment Observation)
open PaidBusinessManagement (fact gap)
open Obligations (Currency Datum)

abbrev qualificationSource := "bgb.1624.1.1.parental-advancement-with-specified-occasion-and-purpose"
abbrev evenWithoutDutySource := "bgb.1624.1.1.applies-even-without-a-prior-duty"
abbrev limitSource := "bgb.1624.1.1.advancement-is-a-gift-only-to-the-extent-of-excess"
abbrev defectsSource := "bgb.1624.2.1.defect-warranty-follows-donors-rules-even-without-gift"
abbrev fatherSource := "bgb.1625.0.1.doubt-presumes-funding-from-assets-managed-by-father"
abbrev motherSource := "bgb.1625.0.2.corresponding-presumption-for-mother"
abbrev custodySource := "bgb.1626.1.2.property-care"
abbrev inheritanceExclusionSource := "bgb.1638.1.1.excluded-parent-administration"
abbrev singleExclusionSource := "bgb.1638.3.1.other-parent-administers"
abbrev guardianshipSource := "bgb.1789.1.1.care-right-and-duty"
abbrev guardianshipAssetsSource := "bgb.1798.1.1.ward-welfare-economic-administration-and-autonomy"
abbrev careSource := "bgb.1823.1.representation-within-assigned-area"
abbrev careAssetsSource := "bgb.1838.1.1.wishes-in-financial-matters"

inductive ParentRole where
  | father | mother | unknown | disputed
  deriving BEq, Repr

def ParentRole.isRole (r expected : ParentRole) (source : String) : Guard :=
  fact source "Die rechtliche Elternrolle des konkret Ausstattenden ist für diesen Vorgang geprüft"
    (match r with | .unknown => .unknown | .disputed => .disputed | role => if role == expected then .yes else .no)

structure AdvanceKey where
  transaction : String
  pair : Pair
  object : String
  portion : String
  deriving BEq, Repr

def AdvanceKey.identified (k : AdvanceKey) : Guard := .all [
  k.pair.identified,
  .check "Vorgang, zugewendeter Gegenstand und sachlich abgegrenzter Ausschnitt sind bezeichnet"
    (!k.transaction.isEmpty && !k.object.isEmpty && !k.portion.isEmpty)]

def AdvanceKey.label (k : AdvanceKey) : String :=
  s!"{k.transaction} · {k.pair.parent} an {k.pair.child} · {k.object} · {k.portion}"

inductive Occasion where
  | marriage | civilPartnership | independentPosition | other | unresolved | disputed
  deriving BEq, Repr

inductive Aim where
  | establishEconomicSituation | maintainEconomicSituation
  | establishPositionInLife | maintainPositionInLife | other | unresolved | disputed
  deriving BEq, Repr

def Occasion.recognized : Occasion → Evidence
  | .marriage | .civilPartnership | .independentPosition => .yes
  | .other => .no | .unresolved => .unknown | .disputed => .disputed

def Occasion.label : Occasion → String
  | .marriage => "Verheiratung"
  | .civilPartnership => "Begründung einer Lebenspartnerschaft"
  | .independentPosition => "Erlangung einer selbständigen Lebensstellung"
  | .other => "ein anderer festgestellter Anlass"
  | .unresolved | .disputed => "noch zu bestimmender Anlass"

def Aim.recognized : Aim → Evidence
  | .establishEconomicSituation | .maintainEconomicSituation | .establishPositionInLife | .maintainPositionInLife => .yes
  | .other => .no | .unresolved => .unknown | .disputed => .disputed

def Aim.label : Aim → String
  | .establishEconomicSituation => "Begründung der Wirtschaft"
  | .maintainEconomicSituation => "Erhaltung der Wirtschaft"
  | .establishPositionInLife => "Begründung der Lebensstellung"
  | .maintainPositionInLife => "Erhaltung der Lebensstellung"
  | .other => "ein anderer festgestellter Zweck"
  | .unresolved | .disputed => "noch zu bestimmender Zweck"

inductive GrantStage where
  | conferred (transferredThisAdvance : Evidence)
  | bindingPromise (validPromiseOfThisAdvance : Evidence)
  | unknown | disputed
  deriving Repr

def GrantStage.qualifies (s : GrantStage) (source : String) : Guard :=
  match s with
  | .conferred evidence => fact source "Der Ausstattende hat den bezeichneten Gegenstand wirksam zugewendet" evidence
  | .bindingPromise evidence => fact source "Der bezeichnete Anspruch auf diese Ausstattung ist rechtswirksam versprochen" evidence
  | .unknown => gap source "Wirksam zugewendete oder verbindlich versprochene Ausstattung"
  | .disputed => fact source "Ob die Ausstattung versprochen oder schon zugewendet wurde, ist streitig" .disputed

structure Advance where
  key : AdvanceKey
  asOf : Moment
  eventId : String
  occurred : Observation
  stage : GrantStage
  applicableText : Evidence := .unknown
  role : ParentRole
  parentage : Option ParentageAt := none
  occasion : Occasion
  aim : Aim
  transferWasOnAccountOfThisOccasionAndForThisAim : Evidence := .unknown
  earlierLegalDutyToGrant : Evidence := .unknown
  deriving Repr

def Advance.time? (a : Advance) : Option Tick := a.occurred.when?.bind Moment.tick?

def Advance.requireParent (a : Advance) (source : String) : Guard :=
  match a.time?, a.parentage with
  | some atTime,some p => p.proves a.key.pair atTime source
  | _,_ => gap source "Rechtliche Elternstellung muss für den konkreten Zeitpunkt der Ausstattung zugeordnet sein"

def Advance.qualifies (a : Advance) (source : String) : Guard := .all [
  a.key.identified, .check "Genaues Zuwendungsereignis ist bezeichnet" !a.eventId.isEmpty,
  a.occurred.seen a.asOf "Die bezeichnete Ausstattung ist als Rechtsvorgang zeitlich belegt" [source],
  fact source "Der gepinnte Gesetzesstand ist auf den Fall zeitlich anwendbar" a.applicableText,
  .any [a.role.isRole .father source,a.role.isRole .mother source],
  a.requireParent source, a.stage.qualifies source,
  fact source ("Maßgeblicher gesetzlicher Anlass: " ++ a.occasion.label) a.occasion.recognized,
  fact source ("Maßgeblicher gesetzlicher Zweck: " ++ a.aim.label) a.aim.recognized,
  fact source "Gerade diese Zuwendung erfolgt mit Rücksicht auf diesen Anlass und zu diesem Zweck"
    a.transferWasOnAccountOfThisOccasionAndForThisAim]

def Advance.wasConferred (a : Advance) (source : String) : Guard := .all [
  a.qualifies source,
  match a.stage with
  | .conferred _ => .top
  | .bindingPromise _ => fact source "Im erfassten Zeitpunkt ist nur das rechtswirksame Versprechen belegt" .no
  | .unknown => gap source "Tatsächliche Gewährung der Ausstattung"
  | .disputed => fact source "Tatsächliche Gewährung der Ausstattung ist streitig" .disputed]

structure AdvanceBinding where
  key : AdvanceKey
  eventId : String
  on : Moment
  deriving Repr

def AdvanceBinding.applies (b : AdvanceBinding) (a : Advance) (source : String) : Guard :=
  if b.key != a.key || b.eventId != a.eventId then gap source "Der Beleg betrifft genau den geprüften Vorgang und Ausschnitt"
  else match a.occurred.when? with
    | none => gap source "Zeitliche Zuordnung zu dieser Ausstattung ist zu klären"
    | some time =>
      if b.on.noLaterThan time && time.noLaterThan b.on then .top
      else gap source "Der Beleg betrifft den für genau diese Zuwendung maßgeblichen Zeitpunkt"

inductive Fund where
  | parentsOwn | childsOwn | other
  deriving BEq, Repr

def Fund.label : Fund → String
  | .parentsOwn => "eigenes Vermögen des ausstattenden Elternteils"
  | .childsOwn => "eigenes Vermögen des Kindes"
  | .other => "nachgewiesen anderes Vermögen"

inductive Origin where
  | documented (fund : Fund) (legallyAssignedToThisFund : Evidence)
  | remainingDoubt (specificInquiryWasInconclusive : Evidence)
  | unknown | disputed
  deriving Repr

structure OriginReview where
  binding : AdvanceBinding
  origin : Origin
  deriving Repr

def OriginReview.isFund (o : OriginReview) (a : Advance) (desired : Fund) (source : String) : Guard := .all [
  o.binding.applies a source,
  match o.origin with
  | .documented actual evidence =>
    if evidence == .yes then
      fact source ("Dieser Ausschnitt stammt aus " ++ actual.label) (if actual == desired then .yes else .no)
    else if evidence == .disputed then fact source "Konkrete Vermögensherkunft ist streitig" .disputed
    else gap source s!"Herkunft gerade aus {desired.label} bleibt zu belegen"
  | .remainingDoubt _ | .unknown => gap source ("Vermögensherkunft aus " ++ desired.label ++ " ist nicht eindeutig geklärt")
  | .disputed => fact source "Konkrete Vermögensherkunft ist streitig" .disputed]

def OriginReview.doubt (o : OriginReview) (a : Advance) (source : String) : Guard := .all [
  o.binding.applies a source,
  match o.origin with
  | .remainingDoubt evidence =>
    fact source "Nach konkreter Herkunftsprüfung bestehen tatsächliche Zweifel über dieses Vermögen" evidence
  | .documented _ .yes => fact source "Herkunft der bezeichneten Ausstattung ist festgestellt" .no
  | .documented _ .disputed | .disputed => fact source "Belege zur Herkunft sind widersprüchlich" .disputed
  | _ => gap source "Ob nach Sachaufklärung Zweifel an der Vermögensherkunft verbleiben, ist offen"]

inductive CustodyExclusion where
  | reviewedUnexcluded (reviewed : Evidence)
  | boundExclusion (binding : AdvanceBinding) (assets : String) (file : CareAdministration.AdministrationFacts)
  | unknown | disputed
  deriving Repr

def CustodyExclusion.barsManagement (e : CustodyExclusion) (a : Advance) (assets : String) : Guard :=
  match e with
  | .reviewedUnexcluded .yes =>
    fact inheritanceExclusionSource "Die geprüfte Vermögensgruppe ist durch keine einschlägige Anordnung von der elterlichen Sorge ausgenommen" .no
  | .boundExclusion binding position file =>
    if position != assets then gap inheritanceExclusionSource "Die Verfügungsanordnung ist der genau verwalteten Vermögensposition zuzuordnen"
    else .all [binding.applies a inheritanceExclusionSource,
      .any [CareAdministration.parentsCannotAdministerAsset file,.all [
        CareAdministration.qualifyingAcquisitionAndDirection file singleExclusionSource,
        CareAdministration.linkQualifies file true,
        fact singleExclusionSource "Die konkrete Anordnung schließt gerade den ausstattenden Elternteil aus"
          (CareAdministration.exclusionEvidence file fun e => match e with
           | .one .father => a.role == .father
           | .one .mother => a.role == .mother
           | _ => false)]]]
  | .disputed | .reviewedUnexcluded .disputed =>
    fact inheritanceExclusionSource "Ausschluss dieser Vermögensgruppe von der elterlichen Verwaltung ist streitig" .disputed
  | _ => gap inheritanceExclusionSource "Ein gesetzlicher Ausschluss der elterlichen Vermögensverwaltung ist für diese Position zu prüfen"

inductive ManagementKind where
  | parentalCustody (completedYears : Datum Nat) (exclusion : CustodyExclusion)
  | guardianship (order : String) (appointmentAndManagementScopeInEffect : Evidence)
  | adultCare (matter : AdultCareDutiesAndWishes.Matter) (administersTheseAssetsInThisRole : Evidence)
  | anotherBasis (reviewed : Evidence)
  | unknown | disputed
  deriving Repr

structure Management where
  binding : AdvanceBinding
  managedAssets : String
  kind : ManagementKind
  specificallyUnderThisParentsManagement : Evidence := .unknown
  deriving Repr

def ManagementKind.base (k : ManagementKind) (a : Advance) (managedAssets source : String) : Guard :=
  match k with
  | .parentalCustody ages _ =>
    match ages with
    | .found years => .all [
      fact "bgb.2.1.adult" (s!"Vollendetes Lebensalter des Kindes am Bezugszeitpunkt ist mit {years} vorgegeben") .yes,
      .check "Elterliche Sorge betrifft ein minderjähriges Kind" (years < 18)]
    | .unknown => gap custodySource "Vollendetes Lebensalter zum Zeitpunkt der Vermögensverwaltung"
    | .disputed => fact custodySource "Minderjährigkeit zum Zeitpunkt der Vermögensverwaltung ist streitig" .disputed
  | .guardianship order scope => .all [
    .check "Wirksam zugeordnete Vormundschaft ist konkret bezeichnet" !order.isEmpty,
    .fact "Vormundschaft mit Verwaltung dieser Vermögensposition galt beim Ausstattungsvorgang"
      scope [guardianshipSource,guardianshipAssetsSource]]
  | .adultCare care manages =>
    if care.context.person != a.key.pair.child || care.office.order.holder != a.key.pair.parent ||
        care.question != managedAssets || a.time? != some care.context.asOf then
      gap careSource "Amts- und Aufgabenakte derselben Betreuung zu dieser Vermögensposition am Ausstattungszeitpunkt"
    else
      let area := match care.area with
        | .ordinary _ =>
          fact careAssetsSource "Der bezeichnete ordentliche Aufgabenbereich umfasst die Verwaltung genau dieser Vermögensposition" manages
        | .unknown => gap careAssetsSource "Sachlich zugeordneter ordentlicher Bereich für die konkrete Vermögensverwaltung"
        | .disputed => fact careAssetsSource "Zuweisung eines ordentlichen Aufgabenkreises ist streitig" .disputed
        | _ =>
          if manages == .yes then
            fact careAssetsSource "Die behauptete Vermögensverwaltung widerspricht dem ausschließlich bezeichneten anderen Sonderaufgabenkreis"
              .disputed
          else fact careAssetsSource "Der bezeichnete Sonderaufgabenkreis belegt keine Verwaltung dieser Vermögensposition" .no
      .all [care.covered careSource,area]
  | .anotherBasis .yes => fact source "Das Vermögen wird in einer nicht vom Gesetz genannten Stellung verwaltet" .no
  | .anotherBasis .disputed | .disputed => fact source "Rechtsgrund für diese Vermögensverwaltung ist streitig" .disputed
  | _ => gap source "Rechtsgrund dieser konkreten Verwaltung muss elterliche Sorge, Vormundschaft oder Betreuung sein"

def Management.qualifies (m : Management) (a : Advance) (source : String) : Guard :=
  let allocation := fact source "Identifiziertes Kindesvermögen unterliegt im genauen Ausschnitt der Verwaltung dieses Elternteils"
    m.specificallyUnderThisParentsManagement
  let qualification := match m.kind with
    | .parentalCustody _ exclusion =>
      let barred := exclusion.barsManagement a m.managedAssets
      if barred.established && allocation.established then
        fact inheritanceExclusionSource "Elterliche Verwaltung und Ausschluss derselben Vermögensposition sind zugleich bestätigt" .disputed
      else .all [allocation,.deny barred]
    | _ => allocation
  .all [
    m.binding.applies a source,
    .check "Die vom Elternteil verwaltete Vermögensposition des Kindes ist bestimmt" !m.managedAssets.isEmpty,
    m.kind.base a m.managedAssets source, qualification]

structure OwnershipReview where
  advance : Advance
  origin : Option OriginReview := none
  management : Option Management := none
  deriving Repr

def OwnershipReview.documented (r : OwnershipReview) (fund : Fund) (source : String) : Guard :=
  r.origin.elim (gap source ("Aktenbeleg zur Herkunft aus " ++ fund.label))
    (fun origin => origin.isFund r.advance fund source)

def OwnershipReview.presumedChildFunding (r : OwnershipReview) (role : ParentRole) : Guard :=
  let source := if role == .mother then motherSource else fatherSource
  .all [r.advance.wasConferred source, r.advance.role.isRole role source,
    .check "Die Vorschrift betrifft Vater und Mutter" (role == .father || role == .mother),
    r.management.elim (gap source "Art und Umfang der Verwaltung des Kindesvermögens") (fun m => m.qualifies r.advance source),
    r.origin.elim (gap source "Verbleibende Zweifel über genau die Herkunft der Ausstattung") (fun o => o.doubt r.advance source)]

def OwnershipReview.parentFundingForGift (r : OwnershipReview) : Guard :=
  let direct := r.documented .parentsOwn limitSource
  if (r.presumedChildFunding .father).established || (r.presumedChildFunding .mother).established then
    fact limitSource "Für diesen Ausschnitt ist kraft § 1625 die Herkunft aus dem Kindesvermögen maßgeblich" .no
  else direct

structure Value where
  cents : Nat
  currency : Currency
  deriving BEq, Repr

structure Appraisal where
  binding : AdvanceBinding
  deliveredValue : Value
  appropriateLimit : Value
  deliveredValueLegallyEstablished : Evidence := .unknown
  limitAssessedGivenTheActualCircumstancesAndParentsMeans : Evidence := .unknown
  deriving Repr

def Appraisal.qualifies (p : Appraisal) (a : Advance) : Guard := .all [
  p.binding.applies a limitSource,
  fact limitSource "Wert des genau zugewendeten Ausschnitts zum Ausstattungszeitpunkt ist festgestellt" p.deliveredValueLegallyEstablished,
  fact limitSource "Angemessenes Maß ist aus den Umständen, insbesondere den Vermögensverhältnissen dieses Elternteils, rechtlich ermittelt"
    p.limitAssessedGivenTheActualCircumstancesAndParentsMeans,
  match p.deliveredValue.currency,p.appropriateLimit.currency with
  | .disputed,_ | _,.disputed => fact limitSource "Bewertungswährung ist streitig" .disputed
  | .unknown,_ | _,.unknown => gap limitSource "Einheitliche Währung für Wert und angemessenes Maß"
  | .euro,.euro => .top
  | .foreign left,.foreign right => .check "Wert und angemessenes Maß haben dieselbe konkret bekannte Währung"
      (!left.isEmpty && left == right)
  | _,_ => gap limitSource "Wert und angemessenes Maß benötigen einen geprüften Vergleich in einheitlicher Währung"]

structure Review where
  ownership : OwnershipReview
  appraisal : Option Appraisal := none
  deriving Repr

def Review.giftSplit (r : Review) : Guard := .all [
  r.ownership.advance.wasConferred limitSource,
  r.ownership.parentFundingForGift,
  r.appraisal.elim (gap limitSource "Beleg zu Wert und nach den Umständen angemessenem Maß") (fun a => a.qualifies r.ownership.advance)]

def Review.alsoWithoutPriorDuty (r : Review) : Guard := .all [
  r.ownership.advance.wasConferred qualificationSource,
  r.ownership.parentFundingForGift,
  .deny (fact evenWithoutDutySource "Vorherige Rechtspflicht zur Gewährung dieser Ausstattung besteht"
    r.ownership.advance.earlierLegalDutyToGrant)]

def Review.giftExcess (r : Review) : Option Value := do
  let a ← r.appraisal
  if r.giftSplit.established then
    some ⟨a.deliveredValue.cents - a.appropriateLimit.cents,a.deliveredValue.currency⟩
  else none

def Review.withinAppropriateLimit (r : Review) : Option Value := do
  let a ← r.appraisal
  if r.giftSplit.established then
    some ⟨min a.deliveredValue.cents a.appropriateLimit.cents,a.deliveredValue.currency⟩
  else none

def finding (id text : String) (a : Advance) (sources : List String) (g : Guard) : Branch String :=
  ⟨"child-advancement-" ++ id,sources,a.key.label,text,g,if g.established then a.time? else none⟩

def Value.display (v : Value) : String :=
  match v.currency with
  | .euro => s!"{v.cents} Cent EUR"
  | .foreign code => s!"{v.cents} kleinste Einheiten {code}"
  | _ => s!"{v.cents} kleinste Einheiten einer ungeklärten Währung"

def Review.findings (r : Review) : List (Branch String) :=
  let a := r.ownership.advance
  let valueText := match r.giftExcess,r.withinAppropriateLimit with
    | some excessive,some proportionate =>
      s!"Schenkungsanteil nach § 1624 Abs. 1: {excessive.display}. Innerhalb des angemessenen Maßes: {proportionate.display}."
    | _,_ => "Die Einordnung der konkreten Ausstattung aus Elternvermögen als Schenkung reicht nur bis zum festgestellten Überschuss."
  [finding "1624-qualifying-parental-advancement" "Der konkrete Vorgang erfasst eine Ausstattung dieses Kindes aus dem Elternvermögen."
    a [qualificationSource,limitSource] (.all [a.wasConferred qualificationSource,r.ownership.parentFundingForGift]),
   finding "1624-advancement-despite-no-prior-duty"
    "Die Ausstattung aus Elternvermögen fällt bei den festgestellten Zwecken auch ohne vorherige Rechtspflicht unter § 1624."
    a [qualificationSource,evenWithoutDutySource] r.alsoWithoutPriorDuty,
   finding "1624-gift-excess-and-proportionate-part" valueText a [limitSource] r.giftSplit,
   finding "1625-father-presumes-child-funding" "Bei dieser Ausstattung durch den Vater gilt im Zweifel Herkunft aus verwaltetem Kindesvermögen."
    a [fatherSource] (r.ownership.presumedChildFunding .father),
   finding "1625-mother-presumes-child-funding" "Bei dieser Ausstattung durch die Mutter gilt im Zweifel Herkunft aus verwaltetem Kindesvermögen."
    a [fatherSource,motherSource] (r.ownership.presumedChildFunding .mother)]

end GermanLegalLean.BGB.ChildAdvancementFunding
