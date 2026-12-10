import GermanLegalLean.Statutes.BGB.ResidentialNoticePeriods

namespace GermanLegalLean.BGB.ResidentialTerminationGrounds

open AvoidanceGrounds (Moment)
open LeaseObligationsAndRentReduction (LeaseRef)
open PerformanceBreach (Occurrence)
open ResidentialTerminationForm (fact gap emit)
open ResidentialNoticePeriods (Timing DeliveryHistory AdverseClause)

abbrev interestSource := "bgb.573.1.1.landlord-ordinary-termination-requires-legitimate-interest"
abbrev increaseBarSource := "bgb.573.1.2.rent-increase-is-not-a-permitted-purpose"
abbrev breachSource := "bgb.573.2.1.culpable-nontrivial-breach-of-tenant-duty"
abbrev needSource := "bgb.573.2.2.genuine-dwelling-need-for-landlord-family-or-household"
abbrev exploitationSource := "bgb.573.2.3.reasonable-economic-use-obstructed-with-significant-loss"
abbrev increasedRentSource := "bgb.573.2.3.higher-rent-opportunity-excluded-from-economic-use"
abbrev condominiumSaleSource := "bgb.573.2.3.condominium-sale-excluded-from-economic-use"
abbrev writingGroundSource := "bgb.573.3.1.notice-letter-must-state-legitimate-interest"
abbrev laterGroundSource := "bgb.573.3.2.other-reasons-only-if-subsequently-arisen"
abbrev protectionSource := "bgb.573.4.1.adverse-departure-ineffective"

abbrev sameBuildingSource := "bgb.573a.1.1.landlord-occupies-building-with-at-most-two-dwellings"
abbrev extraMonthsSource := "bgb.573a.1.2.notice-period-extended-by-three-months"
abbrev ownDwellingSource := "bgb.573a.2.1.room-in-own-occupied-dwelling-outside-section-549-2-2"
abbrev noticeInvokesSource := "bgb.573a.3.1.notice-states-reliance-on-paragraph-one-or-two"
abbrev easedProtectionSource := "bgb.573a.4.1.adverse-departure-ineffective"

abbrev analogousSource := "bgb.573d.1.1.secs-573-573a-correspondingly-except-notice-to-heirs"
abbrev statutorySource := "bgb.573d.2.1.third-working-day-to-second-following-month"
abbrev statutoryFurnishedSource := "bgb.573d.2.1.fifteenth-of-month-to-month-end-for-furnished-room"
abbrev noExtensionSource := "bgb.573d.2.2.no-three-month-extension-under-573a"
abbrev statutoryProtectionSource := "bgb.573d.3.1.adverse-departure-ineffective"

structure GroundRef where
  lease : LeaseRef
  formationAt : Tick
  notice : String
  id : String
  deriving BEq, Repr

def GroundRef.matches (g : GroundRef) (t : Timing) : Guard :=
  .check "Kündigungsgrund, Erklärung und Mietvertrag sind einander konkret zugeordnet"
    (g.lease == t.lease.key && g.formationAt == t.lease.formation.atTime &&
      g.notice == t.notice.made.name && !g.id.isEmpty)

structure Breach where
  duty : String
  tenant : String
  brokeIdentifiedContractualDuty : Evidence := .unknown
  legallyAtFault : Evidence := .unknown
  legallyNontrivial : Evidence := .unknown
  deriving Repr

def Breach.justifies (b : Breach) (t : Timing) : Guard := .all [
  .check "Die konkrete Vertragsverpflichtung und der in Anspruch genommene Mieter sind bestimmt"
    (!b.duty.isEmpty && b.tenant == t.lease.key.tenant),
  fact breachSource "Mieter verletzt diese vertragliche Pflicht" b.brokeIdentifiedContractualDuty,
  fact breachSource "Mieter hat die Verletzung dieser Pflicht zu vertreten" b.legallyAtFault,
  fact breachSource "Diese schuldhafte Pflichtverletzung ist rechtlich nicht unerheblich" b.legallyNontrivial]

inductive UserRelation where
  | landlordHimself | family (legallyWithinFamily : Evidence) | household (legallyWithinHousehold : Evidence)
  | other | unknown | disputed
  deriving Repr

structure ResidentialNeed where
  beneficiary : String
  dwelling : String
  relation : UserRelation
  actuallyNeedsThisDwellingForResidentialUse : Evidence := .unknown
  deriving Repr

def ResidentialNeed.justifies (r : ResidentialNeed) (t : Timing) : Guard := .all [
  .check "Nutzungsberechtigte Person und konkret beanspruchte Wohnung sind bezeichnet"
    (!r.beneficiary.isEmpty && r.dwelling == t.lease.key.thing),
  (match r.relation with
   | .landlordHimself => .check "Vermieter benötigt die Wohnung selbst" (r.beneficiary == t.lease.key.landlord)
   | .family legal => fact needSource "Die bezeichnete Person ist rechtlich erfasster Familienangehöriger des Vermieters" legal
   | .household legal => fact needSource "Die bezeichnete Person gehört rechtlich zum Haushalt des Vermieters" legal
   | .other => .bottom
   | .unknown => gap needSource "Gesetzlich einschlägige Beziehung zum Vermieter"
   | .disputed => fact needSource "Gesetzlich einschlägige Beziehung zum Vermieter ist streitig" .disputed),
  fact needSource "Die Person benötigt gerade die bezeichneten Räume tatsächlich als Wohnung"
    r.actuallyNeedsThisDwellingForResidentialUse]

structure EconomicUse where
  project : String
  propertyIncludesDwelling : Evidence := .unknown
  reasonablyProposesThisUse : Evidence := .unknown
  continuanceWouldObstructIt : Evidence := .unknown
  proposesSaleConnectedWithPlannedOrLaterCondominiumConversion : Evidence := .unknown
  significantDisadvantageApartFromHigherResidentialRent : Evidence := .unknown
  deriving Repr

def EconomicUse.higherRentExcluded (u : EconomicUse) : Guard :=
  fact increasedRentSource "Ein rechtlich erheblicher Nachteil ist ohne die Möglichkeit höherer Wohnraummiete belegt"
    u.significantDisadvantageApartFromHigherResidentialRent

def EconomicUse.condominiumSaleExcluded (u : EconomicUse) : Guard :=
  .deny (fact condominiumSaleSource "Der geltend gemachte Verkauf ist mit beabsichtigter oder nach Wohnraumüberlassung erfolgter Begründung von Wohnungseigentum verbunden"
    u.proposesSaleConnectedWithPlannedOrLaterCondominiumConversion)

def EconomicUse.justifies (u : EconomicUse) : Guard := .all [
  .check "Vorhaben zur wirtschaftlichen Verwertung ist konkret bezeichnet" !u.project.isEmpty,
  fact exploitationSource "Die gekündigte Wohnung gehört zum Grundstück des konkret geprüften Verwertungsvorhabens" u.propertyIncludesDwelling,
  fact exploitationSource "Die konkret beabsichtigte wirtschaftliche Verwertung ist angemessen" u.reasonablyProposesThisUse,
  fact exploitationSource "Die Fortsetzung dieser Miete hindert den Vermieter an der konkreten Verwertung" u.continuanceWouldObstructIt,
  u.higherRentExcluded,u.condominiumSaleExcluded]

inductive Basis where
  | breach (details : Breach)
  | personalNeed (details : ResidentialNeed)
  | economicUse (details : EconomicUse)
  | otherLegitimate (identifiedReason : String) (legallyQualifies : Evidence)
  | unknown | disputed
  deriving Repr

inductive Disclosure where
  | inOriginalNotice (descriptionSufficientInThisWriting : Evidence)
  | sinceArising (introduced : Occurrence) (subsequentUseLegallyPermitted : Evidence)
  | undocumented | disputed
  deriving Repr

structure Ground where
  ref : GroundRef
  arose : Occurrence
  details : Basis
  disclosure : Disclosure
  deriving Repr

def Ground.qualifies (g : Ground) (t : Timing) : Guard := .all [
  g.ref.matches t,
  .check "Der tatsächliche Vorgang ist eigenständig bezeichnet" !g.arose.name.isEmpty,
  g.arose.observed t.asOf "Der konkrete Kündigungsgrund ist tatsächlich entstanden" [interestSource],
  match g.details with
  | .breach b => b.justifies t
  | .personalNeed n => n.justifies t
  | .economicUse u => u.justifies
  | .otherLegitimate label legal => .all [.check "Weiterer Grund ist bezeichnet" !label.isEmpty,
      fact interestSource "Der bezeichnete weitere Grund ist rechtlich ein berechtigtes Beendigungsinteresse" legal]
  | .unknown => gap interestSource "Der konkrete Kündigungsgrund und seine rechtliche Einordnung"
  | .disputed => fact interestSource "Der geltend gemachte Grund ist streitig" .disputed]

def Ground.stated (g : Ground) (t : Timing) : Guard := .all [
  g.ref.matches t,
  match g.disclosure with
  | .inOriginalNotice legal => .all [
      .check "Der im Schreiben genannte tatsächliche Grund war bei Abgabe bereits entstanden"
        (g.arose.atTime ≤ t.notice.made.atTime),
      fact writingGroundSource "Das bezeichnete Kündigungsschreiben nennt gerade diesen Grund hinreichend konkret" legal]
  | .sinceArising .. => .bottom
  | .undocumented => gap writingGroundSource "Konkrete Erläuterung im Kündigungsschreiben"
  | .disputed => fact writingGroundSource "Angabe im Kündigungsschreiben ist streitig" .disputed]

def Ground.subsequentlyUsable (g : Ground) (t : Timing) (receivedAt : Tick) : Guard := .all [
  g.ref.matches t,
  match g.disclosure with
  | .sinceArising introduced legal => .all [
      .check "Der Grund ist nach dem wirksamen Zugang der Kündigung entstanden"
        (receivedAt < g.arose.atTime && g.arose.atTime ≤ introduced.atTime && !introduced.name.isEmpty),
      introduced.observed t.asOf "Der nachträgliche Grund wurde im bezeichneten Verfahren geltend gemacht" [laterGroundSource],
      fact laterGroundSource "Die Berücksichtigung gerade dieses nachträglich entstandenen Grundes ist rechtlich zulässig" legal]
  | .inOriginalNotice _ => .bottom
  | .undocumented => gap laterGroundSource "Nachträgliche Geltendmachung des konkreten Kündigungsgrundes"
  | .disputed => fact laterGroundSource "Nachträgliche Geltendmachung ist streitig" .disputed]

structure LandlordReview where
  timing : Timing
  bases : List Ground
  listOfAssertedGroundsComplete : Evidence := .unknown
  rentIncreaseIsPurposeOfTermination : Evidence := .unknown
  properOriginalStatementOfLegitimateInterest : Evidence := .unknown
  tenancyOpenToOrdinaryTermination : Evidence := .unknown
  deriving Repr

def LandlordReview.tenantFacing (r : LandlordReview) : Guard := .all [
  r.timing.scope.withinForProvision .ordinaryTermination,
  .check "Die Kündigung erklärt der Vermieter der konkreten Wohnung"
    (r.timing.notice.partyGivingNotice == r.timing.lease.key.landlord)]

def LandlordReview.notForHigherRent (r : LandlordReview) : Guard :=
  .deny (fact increaseBarSource "Die Kündigung erfolgt zum Zweck der Mieterhöhung" r.rentIncreaseIsPurposeOfTermination)

def LandlordReview.core (r : LandlordReview) : Guard :=
  r.timing.byReceipt interestSource fun reached => .all [
    r.tenantFacing,r.notForHigherRent,
    fact writingGroundSource "Das ursprüngliche Kündigungsschreiben genügt dem rechtlich erforderlichen Maß an Begründung"
      r.properOriginalStatementOfLegitimateInterest,
    match reached.tick? with
    | some atTime =>
      let candidates := r.bases.map fun b => Guard.all [
        .check "Der tragende ursprüngliche Grund bestand bereits beim Kündigungszugang" (b.arose.atTime ≤ atTime),
        b.qualifies r.timing,b.stated r.timing]
      let remainder := if r.listOfAssertedGroundsComplete == .yes then .bottom
        else gap interestSource "Weitere konkret und rechtlich geltend gemachte Gründe"
      .any (candidates ++ [remainder])
    | none => gap interestSource "Maßgeblicher Zugang für die Prüfung des Kündigungsgrundes"]

def LandlordReview.ordinary (r : LandlordReview) (delivery : Option DeliveryHistory) : Guard := .all [
  r.core,
  fact interestSource "Für dieses Mietverhältnis steht dem Vermieter die ordentliche Kündigung offen"
    r.tenancyOpenToOrdinaryTermination,
  r.timing.notice.meetsWrittenForm r.timing.lease r.timing.asOf,
  r.timing.ordinaryWith delivery 0]

def LandlordReview.findings (r : LandlordReview) : List (Branch String) :=
  let t := r.timing
  let subject := t.lease.key.subject ++ " · " ++ t.notice.made.name
  [emit "573-legitimate-interest-assessed" [interestSource] subject
    "Ein materiell tragfähiger und zulässig geltend gemachter Grund trägt das berechtigte Beendigungsinteresse."
    r.core,
   emit "573-rent-increase-purpose-excluded" [increaseBarSource] subject
    "Die Kündigung verfolgt den gesetzlich ausgeschlossenen Zweck der Mieterhöhung."
    (.all [r.tenantFacing,.deny r.notForHigherRent])] ++
  r.bases.flatMap fun b =>
    let classification :=
      match b.details with
      | .breach _ => [emit "573-material-culpable-breach" [breachSource] b.ref.id
          "Die konkret bezeichnete schuldhafte Vertragsverletzung ist nicht unerheblich." (b.qualifies t)]
      | .personalNeed _ => [emit "573-material-residential-need" [needSource] b.ref.id
          "Die erfasste Person benötigt den bezeichneten Wohnraum als Wohnung." (b.qualifies t)]
      | .economicUse details => [
          emit "573-material-economic-use-obstructed" [exploitationSource] b.ref.id
            "Die Fortsetzung der Miete behindert die angemessene wirtschaftliche Verwertung mit erheblichem Nachteil."
            (b.qualifies t),
          emit "573-economic-loss-apart-from-rent" [increasedRentSource] b.ref.id
            "Der erhebliche Nachteil ist unabhängig von der Möglichkeit höherer Wohnraummiete belegt."
            (.all [b.ref.matches t,details.higherRentExcluded]),
          emit "573-condominium-sale-bar" [condominiumSaleSource] b.ref.id
            "Der mit der bezeichneten Begründung von Wohnungseigentum verbundene Verkauf scheidet als Verwertungsgrund aus."
            (.all [b.ref.matches t,.deny details.condominiumSaleExcluded])]
      | _ => []
    classification ++ [
      emit "573-reasons-in-the-letter" [writingGroundSource] b.ref.id
        "Der konkret bezeichnete Grund ist im Kündigungsschreiben hinreichend angegeben." (b.stated t),
      emit "573-later-arising-ground" [laterGroundSource] b.ref.id
        "Ein zulässiger nachträglich entstandener Grund ist diesem Kündigungsvorgang zugeordnet."
        (.all [r.core,b.qualifies t,t.byReceipt laterGroundSource fun receipt =>
          match receipt.tick? with
          | some atTime => b.subsequentlyUsable t atTime
          | none => gap laterGroundSource "Zeitpunkt der maßgeblichen Bekanntgabe der Kündigung"])]

def protection (a : AdverseClause) (t : Timing) : Branch String :=
  emit "573-adverse-departure-invalid" [protectionSource] t.lease.key.subject
    "Die von § 573 BGB zum Nachteil des Mieters abweichende Vereinbarung ist unwirksam."
    (.all [t.scope.withinForProvision .ordinaryTermination,a.ineffective t.lease t.asOf protectionSource])

inductive EasedRoute where
  | building (id : String) (dwellings : Nat) (thisDwellingInBuilding : Evidence)
      (legalDwellingCount : Evidence) (landlordLivesInBuilding : Evidence)
  | ownDwelling (landlordsOwnedDwellingId : String) (thisRoomPartOfDwelling : Evidence)
      (landlordLivesInDwelling : Evidence)
  | unknown | disputed
  deriving Repr

structure EasedReview where
  timing : Timing
  route : EasedRoute
  base : GroundRef
  letterIndicatesThisRoute : Evidence := .unknown
  ordinaryTerminationAvailable : Evidence := .unknown
  forbiddenPurposeOfRaisingRent : Evidence := .unknown
  deriving Repr

def EasedReview.qualifies (e : EasedReview) (source : String) : Guard := .all [
  e.base.matches e.timing,
  e.timing.scope.withinForProvision .easedTermination,
  .check "Die erleichterte Kündigung erklärt der selbst wohnende Vermieter"
    (e.timing.notice.partyGivingNotice == e.timing.lease.key.landlord),
  match e.route with
  | .building id dwellings linked assessed lives => .all [
      .check "Das Gebäude ist bestimmt und umfasst mindestens eine und höchstens zwei Wohnungen"
        (!id.isEmpty && 0 < dwellings && dwellings ≤ 2),
      fact sameBuildingSource "Die als eigene Wohnung vermietete Einheit befindet sich in dem bezeichneten Gebäude" linked,
      fact sameBuildingSource "Die Zahl der Wohnungen in diesem Gebäude ist rechtlich festgestellt" assessed,
      fact sameBuildingSource "Der Vermieter bewohnt das Gebäude im rechtlich maßgeblichen Zeitpunkt selbst" lives]
  | .ownDwelling id linked lives => .all [
      .check "Die Wohnung des Vermieters ist bezeichnet" !id.isEmpty,
      fact ownDwellingSource "Der konkret vermietete Raum befindet sich innerhalb dieser Wohnung" linked,
      fact ownDwellingSource "Der Vermieter bewohnt die Wohnung im rechtlich maßgeblichen Zeitpunkt selbst" lives,
      .deny e.timing.scope.furnishedCondition]
  | .unknown => gap source "Selbst bewohntes Gebäude mit höchstens zwei Wohnungen oder Wohnraum in der selbst bewohnten Wohnung"
  | .disputed => fact source "Gesetzlicher Anwendungsweg der erleichterten Kündigung ist streitig" .disputed]

def EasedReview.indicated (e : EasedReview) : Guard := .all [
  e.base.matches e.timing,
  fact noticeInvokesSource "Im Kündigungsschreiben ist die Berufung auf den konkret bezeichneten Absatz 1 oder 2 hinreichend angegeben"
    e.letterIndicatesThisRoute]

def EasedReview.core (e : EasedReview) : Guard :=
  e.timing.byReceipt sameBuildingSource fun _ => .all [e.qualifies sameBuildingSource,e.indicated,
    .deny (fact increaseBarSource "Die bezeichnete Kündigung erfolgt zum Zweck der Mieterhöhung" e.forbiddenPurposeOfRaisingRent)]

def EasedReview.ordinary (e : EasedReview) (delivery : Option DeliveryHistory) : Guard := .all [
  e.core,
  fact extraMonthsSource "Die ordentliche Kündigung steht in diesem Mietverhältnis offen" e.ordinaryTerminationAvailable,
  e.timing.notice.meetsWrittenForm e.timing.lease e.timing.asOf,
  e.timing.ordinaryWith delivery 3 extraMonthsSource]

def EasedReview.findings (e : EasedReview) (delivery : Option DeliveryHistory := none)
    (clause : Option AdverseClause := none) : List (Branch String) :=
  let t := e.timing
  let subject := t.lease.key.subject ++ " · " ++ t.notice.made.name
  let ground := match e.route with
    | .ownDwelling .. => ownDwellingSource
    | _ => sameBuildingSource
  [emit "573a-eased-ground" [ground] subject
    "Die tatsächlichen und rechtlichen Voraussetzungen des bezeichneten erleichterten Kündigungswegs sind gegeben." (e.qualifies ground),
   emit "573a-invocation-stated" [noticeInvokesSource] subject
    "Das Kündigungsschreiben nennt die Berufung auf den bezeichneten erleichterten Kündigungsgrund." e.indicated,
   emit "573a-three-month-extension" [extraMonthsSource] subject
    "Die Kündigung zum konkret bezeichneten Mietende wahrt die um drei Monate verlängerte ordentliche Frist."
      (e.ordinary delivery)] ++
  clause.toList.map fun a => emit "573a-adverse-departure-invalid" [easedProtectionSource] subject
    "Die zum Nachteil des Mieters von § 573a BGB abweichende Vereinbarung ist unwirksam."
    (.all [t.scope.withinForProvision .easedTermination,a.ineffective t.lease t.asOf easedProtectionSource])

inductive StatutoryRoute where
  | heirOfTenant564 (heirBoundToLeaseAndProperRecipient : Evidence)
  | other (legalGround : String)
  | unknown | disputed
  deriving Repr

structure ExtraordinaryReview where
  timing : Timing
  route : StatutoryRoute
  meetsRequirementsOfSpecialRight : Evidence := .unknown
  noticeRegimeOfSection573dApplies : Evidence := .unknown
  deriving Repr

def ExtraordinaryReview.available (r : ExtraordinaryReview) : Guard := .all [
  r.timing.scope.withinForProvision .otherStatutoryNoticeRules,
  fact analogousSource "Für den bezeichneten Vorgang besteht das konkret ausgeübte außerordentliche Kündigungsrecht mit gesetzlicher Frist"
    r.meetsRequirementsOfSpecialRight,
  fact statutorySource "Für die außerordentliche Kündigung dieses Wohnraummietverhältnisses gilt die Fristregel des § 573d BGB"
    r.noticeRegimeOfSection573dApplies,
  match r.route with
  | .heirOfTenant564 properlyServed => .all [
      .check "Vermieter kündigt gegenüber dem Erben des Mieters" (r.timing.notice.partyGivingNotice == r.timing.lease.key.landlord),
      fact analogousSource "Der Erbe des Mieters ist der rechtlich zuständige Empfänger der Kündigung nach § 564" properlyServed]
  | .other ground => .check "Eigenständiger Rechtsgrund für die außerordentliche Kündigung ist bezeichnet" !ground.isEmpty
  | .unknown => gap analogousSource "Eigenständige Rechtsgrundlage der außerordentlichen Kündigung mit gesetzlicher Frist"
  | .disputed => fact analogousSource "Eigenständige Rechtsgrundlage der außerordentlichen Kündigung ist streitig" .disputed]

def ExtraordinaryReview.analogyRequired (r : ExtraordinaryReview) : Guard := .all [
  r.available,
  .check "Die gekündigte Sache ist Wohnraum und der Vermieter ist Erklärender"
    (r.timing.notice.partyGivingNotice == r.timing.lease.key.landlord),
  r.timing.scope.withinForProvision .extraordinaryWithStatutoryNotice,
  match r.route with | .heirOfTenant564 _ => .bottom | _ => .top]

def ExtraordinaryReview.regularPeriod (r : ExtraordinaryReview) : Guard :=
  r.timing.byReceipt statutorySource fun atTime => .all [
    r.available,.deny r.timing.scope.furnishedCondition,r.timing.monthlyWith 0 statutorySource atTime]

def ExtraordinaryReview.furnishedPeriod (r : ExtraordinaryReview) : Guard :=
  r.timing.byReceipt statutoryFurnishedSource fun atTime =>
    .all [r.available,r.timing.furnishedWith statutoryFurnishedSource atTime]

def sameNotice (first second : Timing) : Bool :=
  first.lease.key == second.lease.key && first.lease.formation.atTime == second.lease.formation.atTime &&
    first.notice.made.name == second.notice.made.name && first.notice.made.atTime == second.notice.made.atTime &&
    first.notice.partyGivingNotice == second.notice.partyGivingNotice && first.notice.otherParty == second.notice.otherParty &&
    first.scope.atTime == second.scope.atTime && first.lastDay == second.lastDay

def ExtraordinaryReview.effective (r : ExtraordinaryReview) (ordinary : Option LandlordReview := none)
    (eased : Option EasedReview := none) : Guard := .all [
  r.available,r.timing.notice.meetsWrittenForm r.timing.lease r.timing.asOf,
  .any [r.regularPeriod,r.furnishedPeriod],
  .any [.deny r.analogyRequired,
    .all [r.analogyRequired,
      .any [
        match ordinary with
        | some o => .all [.check "Kündigungsgrund prüft genau dieselbe außerordentliche Kündigung" (sameNotice o.timing r.timing),o.core]
        | none => gap analogousSource "Berechtigtes Interesse nach § 573 im konkreten außerordentlichen Kündigungsfall",
        match eased with
        | some e => .all [.check "Erleichterter Kündigungsweg prüft genau dieselbe außerordentliche Kündigung" (sameNotice e.timing r.timing),e.core]
        | none => gap analogousSource "Erleichterter Kündigungsgrund nach § 573a im konkreten Fall"]]]]

def ExtraordinaryReview.findings (r : ExtraordinaryReview) (clause : Option AdverseClause := none) :
    List (Branch String) :=
  let subject := r.timing.lease.key.subject ++ " · " ++ r.timing.notice.made.name
  [emit "573d-landlord-ground-rules-apply-correspondingly" [analogousSource] subject
    "Die §§ 573 und 573a BGB sind für den geltend gemachten Grund entsprechend anzuwenden." r.analogyRequired,
   emit "573d-statutory-notice-period-met" [statutorySource] subject
    "Die gesetzliche Frist bis zum Ablauf des übernächsten Monats ist eingehalten." r.regularPeriod,
   emit "573d-statutory-furnished-period-met" [statutoryFurnishedSource] subject
    "Die gesetzliche Frist für den möblierten Raum bis zum Monatsablauf ist eingehalten." r.furnishedPeriod,
   emit "573d-no-573a-extension" [noExtensionSource] subject
    "Für dieses außerordentliche Kündigungsrecht verlängert § 573a Abs. 1 S. 2 die gesetzliche Frist nicht." r.available] ++
  clause.toList.map fun a => emit "573d-adverse-departure-invalid" [statutoryProtectionSource] subject
    "Die zum Nachteil des Mieters von § 573d BGB abweichende Vereinbarung ist unwirksam."
    (.all [r.timing.scope.withinForProvision .otherStatutoryNoticeRules,
      a.ineffective r.timing.lease r.timing.asOf statutoryProtectionSource])


namespace Examples

open Std.Time
open LeaseObligationsAndRentReduction (LeaseContext)
open ResidentialNoticePeriods (Calendar)
open LeaseTermEndAndRenewal (CivilOccurrence)

private def day (y : Year.Offset) (m : Month.Ordinal) (d : Day.Ordinal) : Moment :=
  ⟨PlainDate.ofYearMonthDayClip y m d,0⟩
private def mark (t : Moment) : Tick := t.tick?.getD 0
private def asOf := mark (day 2031 4 15)
private def formed := mark (day 2027 7 1)
private def key : LeaseRef := ⟨"Mietvertrag L26","Nordhof 9, Wohnung 1","Enes Kilic","Tilda Fink"⟩
private def lease : LeaseContext :=
  ⟨key,⟨"Mietvertrag L26 geschlossen",formed,.yes⟩,⟨formed,none,asOf,.yes⟩,asOf,.residential,.yes,.yes,.yes⟩
private def issued := mark (day 2030 10 1)
private def receipt := day 2030 10 4
private def received := mark receipt
private def signed : Form.Facts := {declarations := .single {actualDocument := .yes,handwrittenNameSignature := .yes}}
private def calendar : Calendar :=
  ⟨"Bremen",.yes,[
    ⟨(day 2030 7 1).day,"Bremen",.no⟩,⟨(day 2030 7 2).day,"Bremen",.no⟩,⟨(day 2030 7 3).day,"Bremen",.no⟩,
    ⟨(day 2030 10 1).day,"Bremen",.no⟩,⟨(day 2030 10 2).day,"Bremen",.no⟩,
    ⟨(day 2030 10 3).day,"Bremen",.yes⟩,⟨(day 2030 10 4).day,"Bremen",.no⟩],.originalDay .yes⟩
private def timing : Timing :=
  let id := "Schreiben S55"
  ⟨⟨lease,received,⟨none,.yes⟩,⟨none,.yes⟩,⟨none,.yes⟩,⟨none,.yes⟩⟩,
    ⟨key,formed,⟨id,issued,.yes⟩,key.landlord,key.tenant,.yes,.yes,signed⟩,asOf,.occurred receipt,
    some (.assessed ⟨id,key.tenant,⟨issued,received,.yes,.yes⟩,.yes⟩),(day 2030 12 31).day,calendar⟩
private def handover : DeliveryHistory :=
  let occurred := day 2027 7 2
  let e : Occurrence := ⟨"Schlüsselübergabe L26",mark occurred,.yes⟩
  ⟨key,⟨key,key.thing,e,.yes⟩,⟨e,occurred⟩,.yes⟩
private def giveGround (id : String) (basis : Basis) : Ground :=
  ⟨⟨key,formed,timing.notice.made.name,id⟩,⟨"Konkreter Grund " ++ id,mark (day 2030 9 21),.yes⟩,
    basis,.inOriginalNotice .yes⟩
private def breach := giveGround "Zahlungspflicht" (.breach ⟨"Vereinbarte pünktliche Mietzahlung",key.tenant,.yes,.yes,.yes⟩)
private def need := giveGround "Bedarf der Tochter" (.personalNeed ⟨"Shirin Kilic",key.thing,.family .yes,.yes⟩)
private def standardUse : EconomicUse := ⟨"Erhaltungs- und Neubauvorhaben U23",.yes,.yes,.yes,.no,.yes⟩
private def viable := giveGround "Verwertung U23" (.economicUse standardUse)
private def apartmentSale := giveGround "Verkauf nach Umwandlung" (.economicUse
  {standardUse with proposesSaleConnectedWithPlannedOrLaterCondominiumConversion := .yes})
private def higherRentOnly := giveGround "Mehrmiete" (.economicUse
  {standardUse with significantDisadvantageApartFromHigherResidentialRent := .no})
private def arbitraryAfter := {breach with disclosure := .sinceArising ⟨"Erstmals später vorgebracht",mark (day 2030 10 20),.yes⟩ .yes}
private def genuineAfter := {arbitraryAfter with arose := ⟨"Pflichtverstoß erst nach Zugang",mark (day 2030 10 12),.yes⟩}
private def detail (ground : Ground) : LandlordReview := ⟨timing,[ground],.yes,.no,.yes,.yes⟩
private def clause : AdverseClause := ⟨key,formed,⟨"Nachteilige Vereinbarung K9",formed,.yes⟩,.yes,.yes⟩

private def eased : EasedReview := ⟨{timing with lastDay := (day 2031 3 31).day},
  .building "Nordhof 9" 2 .yes .yes .yes,⟨key,formed,timing.notice.made.name,"Zweifamilienhaus"⟩,.yes,.yes,.no⟩
private def ownApartment : EasedReview :=
  {eased with route := .ownDwelling "Vermieterwohnung Nordhof" .yes .yes}
private def furnishedTiming : Timing :=
  let t := {timing with lastDay := (day 2030 10 31).day}
  {t with scope := {t.scope with furnished := ⟨some ⟨⟨key,received⟩,.yes,.yes,.no,.no⟩,.yes⟩}}
private def extra : ExtraordinaryReview := ⟨timing,.other "Außerordentlicher Kündigungsgrund Z81",.yes,.yes⟩
private def heir : ExtraordinaryReview := {extra with route := .heirOfTenant564 .yes}
private def furnishedExtra : ExtraordinaryReview := {extra with timing := furnishedTiming}

set_option maxHeartbeats 22000000
set_option maxRecDepth 15000

theorem legitimate_interest_and_excluded_economic_motives_are_case_specific :
    ((detail breach).ordinary (some handover)).established ∧ (detail need).core.established ∧
    (detail viable).core.established ∧ (detail apartmentSale).core.established false ∧
    (detail higherRentOnly).core.established false ∧
    ({detail breach with rentIncreaseIsPurposeOfTermination := .yes}.core).established false := by decide

theorem preexisting_ground_cannot_be_added_and_new_ground_needs_formal_base :
    (detail arbitraryAfter).core.established false ∧ (detail genuineAfter).core.established false ∧
    ({detail need with bases := [need,genuineAfter]}.core).established ∧
    (genuineAfter.subsequentlyUsable timing received).established ∧
    ({detail genuineAfter with properOriginalStatementOfLegitimateInterest := .no}.core).established false ∧
    (protection clause timing).supported := by decide

theorem eased_notice_requires_own_occupation_correct_count_and_extra_time :
    (eased.ordinary (some handover)).established ∧ ownApartment.core.established ∧
    ({eased with route := .building "Nordhof 9" 3 .yes .yes .yes}.core).established false ∧
    ({ownApartment with timing := furnishedTiming}.core).established false ∧
    ({eased with letterIndicatesThisRoute := .no}.core).established false ∧
    (({eased with timing := timing} : EasedReview).ordinary (some handover)).established false := by decide

theorem statutory_notice_uses_ordinary_grounds_except_for_heirs_without_eased_extension :
    extra.analogyRequired.established ∧ heir.analogyRequired.established false ∧
    (heir.effective).established ∧
    (extra.effective none (some {eased with timing := timing})).established ∧
    furnishedExtra.furnishedPeriod.established ∧ furnishedExtra.regularPeriod.established false := by decide

private def demo (id text : String) (results : List (Branch String)) : PackageCase :=
  ⟨"RTG-" ++ id,text,results,some asOf,[],[]⟩

def cases : List PackageCase := [
  demo "573-SCHULDHAFTE-PFLICHTVERLETZUNG" "Die Kündigung nennt eine erhebliche, schuldhafte Pflichtverletzung des Mieters."
    (detail breach).findings,
  demo "573-EIGENBEDARF-FUER-TOCHTER" "Der Vermieter benötigt die Wohnung für die zum erfassten Familienkreis gehörende Tochter."
    (detail need).findings,
  demo "573-ANGEMESSENE-VERWERTUNG-GEHINDERT" "Die Fortsetzung der Miete hindert die angemessene Verwertung des Grundstücks mit erheblichem Nachteil."
    (detail viable).findings,
  demo "573-MEHRMIETE-NICHT-BERUECKSICHTIGT" "Die behauptete Beeinträchtigung besteht ausschließlich im Verzicht auf höhere Wohnraummiete."
    (detail higherRentOnly).findings,
  demo "573-VERAEUSSERUNG-NACH-UMWANDLUNG" "Der bezeichnete Verkauf beruht auf der Begründung von Wohnungseigentum nach Überlassung."
    (detail apartmentSale).findings,
  demo "573-KUENDIGUNGSZWECK-MIETERHOEHUNG" "Die Vermieterkündigung verfolgt den nachgewiesenen Zweck einer Mieterhöhung."
    ({detail breach with rentIncreaseIsPurposeOfTermination := .yes}.findings),
  demo "573-GRUND-ERST-NACH-ZUGANG-ENTSTANDEN" "Das hinreichend begründete Schreiben ist zugegangen. Ein danach entstandener weiterer Grund wird zulässig geltend gemacht."
    ({detail need with bases := [need,genuineAfter]}).findings,
  demo "573-VORHERIGER-GRUND-ERST-SPAETER-GENANNT" "Der Vermieter macht erstmals nachträglich einen bei Zugang bereits vorhandenen Grund geltend."
    (detail arbitraryAfter).findings,
  demo "573-NACHTEILIGE-ABWEICHUNG" "Die Klausel weicht von den Beendigungsanforderungen zum Nachteil der Mieterin ab."
    [protection clause timing],
  demo "573A-EIGENES-ZWEIFAMILIENHAUS" "Der Vermieter bewohnt selbst das Gebäude mit zwei Wohnungen und erklärt die erleichterte Kündigung unter verlängerter Frist."
    (eased.findings (some handover) (some clause)),
  demo "573A-RAUM-IN-VERMIETERWOHNUNG" "Der Raum liegt innerhalb der vom Vermieter selbst bewohnten Wohnung. Die Voraussetzungen des § 549 Abs. 2 Nr. 2 sind widerlegt."
    (ownApartment.findings (some handover)),
  demo "573A-ERKLAERTER-TERMIN-ZU-FRUEH" "Die erleichterte Kündigung wählt den allgemeinen statt des verlängerten Termins."
    ({eased with timing := timing}.findings (some handover)),
  demo "573D-GESETZLICHE-FRIST" "Der Vermieter übt ein gesetzlich eröffnetes außerordentliches Kündigungsrecht mit gesetzlicher Frist aus."
    (extra.findings (some clause)),
  demo "573D-GEGENUEBER-ERBEN" "Der Vermieter kündigt entsprechend § 564 gegenüber dem als Empfänger bestätigten Erben."
    heir.findings,
  demo "573D-MOEBLIERTES-ZIMMER" "Gesetzliche außerordentliche Frist für das möblierte Zimmer in der Vermieterwohnung."
    furnishedExtra.findings]

end Examples

def package : Package :=
  ⟨"residential-termination-grounds","Gründe und gesetzliche Frist der Wohnraumkündigung (§§ 573, 573a, 573d BGB)",Examples.cases⟩

end GermanLegalLean.BGB.ResidentialTerminationGrounds
