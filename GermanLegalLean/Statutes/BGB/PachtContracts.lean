import GermanLegalLean.Statutes.BGB.Objects
import GermanLegalLean.Statutes.BGB.AvoidanceGrounds

namespace GermanLegalLean.BGB.PachtContracts

open AvoidanceGrounds (Moment Observation)

abbrev useSource := "bgb.581.1.1.grant-use-during-pacht"
abbrev fruitsSource := "bgb.581.1.1.grant-proper-yield-from-fruits"
abbrev priceSource := "bgb.581.1.2.pay-agreed-pacht"
abbrev leaseAnalogySource := "bgb.581.2.1.ordinary-pacht-corresponding-lease-rules"
abbrev agriculturalSource := "bgb.585.1.1.land-pacht-with-or-without-farming-buildings"
abbrev farmingSource := "bgb.585.1.2.soil-use-animal-keeping-and-horticulture"
abbrev bodySource := "bgb.585.2.1.land-pacht-statutory-scope"
abbrev forestSource := "bgb.585.3.1.forestry-parcel-in-mainly-agricultural-operation"

def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]

def gap (source label : String) : Guard := fact source label .unknown

def sameMoment (a b : Moment) : Bool := a.noLaterThan b && b.noLaterThan a

def relate (a b : Observation) (accept : Moment → Moment → Bool) (source label : String) : Guard :=
  match a, b with
  | .occurred first, .occurred second => .check label (accept first second)
  | .disputed, _ | _, .disputed => fact source label .disputed
  | .absent, _ | _, .absent => fact source label .no
  | _, _ => gap source label

structure PachtRef where
  agreement : String
  object : String
  landlord : String
  tenant : String
  deriving BEq, Repr

def PachtRef.label (r : PachtRef) : String := r.agreement ++ " · " ++ r.object

def PachtRef.identified (r : PachtRef) : Guard :=
  .check "Pacht, Pachtgegenstand sowie Verpächter und Pächter sind identifiziert"
    (!r.agreement.isEmpty && !r.object.isEmpty && !r.landlord.isEmpty && !r.tenant.isEmpty && r.landlord != r.tenant)

inductive ObjectKind where
  | parcel | right | otherThing | unresolved | disputed
  deriving BEq, Repr

structure PachtInterval where
  begins : Observation
  ended : Option Moment := none
  statusThrough : Moment
  effectiveIntervalEstablished : Evidence := .unknown
  deriving Repr

def PachtInterval.includes (p : PachtInterval) (t : Moment) (source : String) : Guard := .all [
  p.begins.seen t "Der rechtliche Beginn dieses Pachtzeitraums ist erreicht" [source],
  if t.noLaterThan p.statusThrough then .top else gap source "Rechtlich belegter Pachtzeitraum deckt den Bewertungszeitpunkt ab",
  match p.ended with
  | some endPoint => .check "Der festgestellte Pachtzeitraum endet zu diesem Zeitpunkt noch nicht" (!endPoint.noLaterThan t)
  | none => .top,
  fact source "Der bezeichnete Zeitraum ist rechtlich maßgeblich" p.effectiveIntervalEstablished]

structure Review where
  ref : PachtRef
  objectKind : ObjectKind
  conclusion : Observation
  asOf : Moment
  interval : PachtInterval
  validPachtAgreed : Evidence := .unknown
  pinnedRuleApplies : Evidence := .unknown
  deriving Repr

def Review.formed (r : Review) (source : String) : Guard := .all [
  r.ref.identified,r.conclusion.seen r.asOf "Rechtlich maßgeblicher Abschluss des Pachtvertrags" [source],
  fact source "Die bezeichnete Vereinbarung ist rechtlich als abgeschlossene Pacht festgestellt" r.validPachtAgreed,
  fact source "Der geprüfte Vorschriftentext gilt zeitlich für diesen Vorgang" r.pinnedRuleApplies]

def Review.during (r : Review) (source : String) : Guard := .all [r.formed source,r.interval.includes r.asOf source]

def Review.objectIs (r : Review) (want : ObjectKind) (source : String) : Guard :=
  match r.objectKind with
  | .unresolved => gap source "Art gerade dieses Pachtgegenstands ist rechtlich einzuordnen"
  | .disputed => fact source "Art gerade dieses Pachtgegenstands ist streitig" .disputed
  | kind => .check "Der Gegenstand gehört zur konkret geprüften rechtlichen Kategorie" (kind == want)

def Review.parcel (r : Review) (source : String) : Guard := r.objectIs .parcel source

def Review.atSameTime (r : Review) (ref : PachtRef) (t : Moment) (source : String) (test : Guard) : Guard :=
  if ref == r.ref && sameMoment t r.asOf then test
  else gap source "Beleg betrifft genau diesen Pachtvertrag und dessen geprüften Zeitpunkt"

structure PachtEnding where
  ref : PachtRef
  ended : Observation
  reason : String
  definitiveTakingContinuationsIntoAccount : Evidence := .unknown
  deriving Repr

def PachtEnding.proven (e : PachtEnding) (r : Review) (source : String) : Guard :=
  if e.ref != r.ref then gap source "Beendigung genau dieses Pachtverhältnisses"
  else .all [
    r.formed source,e.ended.seen r.asOf "Das Pachtverhältnis ist beendet" [source],
    .check "Ein konkreter Rechtsgrund der Beendigung ist bezeichnet" !e.reason.isEmpty,
    relate r.conclusion e.ended Moment.noLaterThan source "Das konkrete Ende liegt seit dem Vertragsschluss",
    fact source "Rechtlich festgestelltes Ende unter Berücksichtigung etwaiger Fortsetzung"
      e.definitiveTakingContinuationsIntoAccount]

inductive FarmingActivity where
  | soilCultivation (productionOfAgriculturalProducts : Evidence)
  | livestock (linkedToCultivationOfLand : Evidence) (productionOfAnimalProducts : Evidence)
  | horticulture (horticulturalProduction : Evidence)
  | other | unresolved | disputed
  deriving Repr

def FarmingActivity.qualifies : FarmingActivity → Guard
  | .soilCultivation production =>
    fact farmingSource "Bodenbewirtschaftung dient der Gewinnung landwirtschaftlicher Erzeugnisse" production
  | .livestock soil production => .all [
    fact farmingSource "Die konkret bezeichnete Tierhaltung ist mit der Bodennutzung verbunden" soil,
    fact farmingSource "Die Tierhaltung dient der Gewinnung tierischer Erzeugnisse" production]
  | .horticulture horticulturalProduction =>
    fact farmingSource "Tätigkeit ist als gartenbauliche Erzeugung rechtlich festgestellt" horticulturalProduction
  | .other => fact farmingSource "Die Art der Nutzung entspricht einer der gesetzlichen landwirtschaftlichen Tätigkeiten" .no
  | .unresolved => gap farmingSource "Landwirtschaftliche Art der konkret vereinbarten Verwendung"
  | .disputed => fact farmingSource "Landwirtschaftliche Art der Nutzung ist streitig" .disputed

inductive Buildings where
  | operatingFarmBuildings (serveCultivationOfSamePlot : Evidence)
  | noBuildingsOfThatKind (legallyReviewed : Evidence)
  | unresolved | disputed
  deriving Repr

def Buildings.qualify : Buildings → Guard
  | .operatingFarmBuildings samePlot =>
    fact agriculturalSource "Wohn- oder Wirtschaftsgebäude dienen der Bewirtschaftung dieses Grundstücks" samePlot
  | .noBuildingsOfThatKind reviewed =>
    fact agriculturalSource "Fehlen solcher bewirtschaftungsbezogenen Gebäude für dieses Grundstück ist rechtlich festgestellt" reviewed
  | .unresolved => gap agriculturalSource "Bewirtschaftungsbezogene Gebäude des konkret verpachteten Grundstücks"
  | .disputed => fact agriculturalSource "Zuordnung von Bewirtschaftungsgebäuden ist streitig" .disputed

inductive LandUse where
  | agriculture (building : Buildings) (activity : FarmingActivity) (predominantPurpose : Evidence)
  | forestry (forestParcel : Evidence) (contractualUseInPredominantlyAgriculturalOperation : Evidence)
  | other (bothLandRoutesReviewedAndExcluded : Evidence)
  | unresolved | disputed
  deriving Repr

structure LandReview where
  ref : PachtRef
  examinedAt : Moment
  purpose : LandUse
  deriving Repr

private def otherLandUse (source : String) (checked : Evidence) : Guard :=
  fact source "Landwirtschaftliche und forstwirtschaftliche Pacht sind für diesen Zweck ausgeschlossen"
    (match checked with | .yes => .no | .disputed => .disputed | _ => .unknown)

def LandReview.agricultural (land : LandReview) (r : Review) : Guard :=
  r.atSameTime land.ref land.examinedAt agriculturalSource (.all [r.formed agriculturalSource,r.parcel agriculturalSource,
    match land.purpose with
    | .agriculture buildings activity predominant => .all [buildings.qualify,activity.qualifies,
        fact agriculturalSource "Grundstück wurde überwiegend zu der konkret bezeichneten Landwirtschaft verpachtet" predominant]
    | .forestry .. => .bottom
    | .other checked => otherLandUse agriculturalSource checked
    | .unresolved => gap agriculturalSource "Überwiegender landwirtschaftlicher Verwendungszweck des Pachtgrundstücks"
    | .disputed => fact agriculturalSource "Maßgeblicher Verwendungszweck des Grundstücks ist streitig" .disputed])

def LandReview.forestry (land : LandReview) (r : Review) : Guard :=
  r.atSameTime land.ref land.examinedAt forestSource (.all [r.formed forestSource,r.parcel forestSource,
    match land.purpose with
    | .forestry forestryPlot operation => .all [
      fact forestSource "Die konkrete Pachtsache ist ein forstwirtschaftliches Grundstück" forestryPlot,
      fact forestSource "Grundstück ist zur Nutzung im konkret bezeichneten überwiegend landwirtschaftlichen Betrieb verpachtet" operation]
    | .agriculture .. => .bottom
    | .other checked => otherLandUse forestSource checked
    | .unresolved => gap forestSource "Forstwirtschaftliches Grundstück und Zweck seiner Einbeziehung in den landwirtschaftlichen Betrieb"
    | .disputed => fact forestSource "Maßgeblicher forstwirtschaftlicher Verwendungszweck ist streitig" .disputed])

def LandReview.land (land : LandReview) (r : Review) : Guard := .any [land.agricultural r,land.forestry r]

def LandReview.ordinary (land : LandReview) (r : Review) : Guard :=
  .all [r.formed leaseAnalogySource,.deny (land.land r)]

structure FruitReview where
  ref : PachtRef
  reviewedAt : Moment
  returnFacts : Objects.YieldFacts
  qualifiesAsYieldUnderProperManagement : Evidence := .unknown
  deriving Repr

def FruitReview.fruitGuard (f : FruitReview) : Guard :=
  .any ((Objects.yieldRules f.returnFacts).filterMap fun branch =>
    match branch.outcome with | .fruit => some branch.guard | _ => none)

def FruitReview.originAgrees (f : FruitReview) (r : Review) : Guard :=
  match r.objectKind, f.returnFacts.originKind with
  | .right, .thing | .parcel, .right | .otherThing, .right =>
    fact fruitsSource "Die Fallakte weist denselben Gegenstand widersprüchlich als Sache und als Recht aus" .disputed
  | .disputed, _ | _, .disputed => fact fruitsSource "Einordnung der konkret bezeichneten Ertragsgrundlage ist streitig" .disputed
  | _, _ => .top

def FruitReview.entitled (f : FruitReview) (r : Review) : Guard :=
  r.atSameTime f.ref f.reviewedAt fruitsSource (.all [
    r.during fruitsSource,
    if f.returnFacts.origin == r.ref.object then .all [f.originAgrees r,f.fruitGuard]
    else gap fruitsSource "Der betreffende Ertrag stammt gerade aus diesem Pachtgegenstand",
    fact fruitsSource "Der konkret bezeichnete Gegenstand oder Betrag gilt bei ordnungsmäßiger Wirtschaft als Ertrag"
      f.qualifiesAsYieldUnderProperManagement])

structure RentTerms where
  ref : PachtRef
  checkedAt : Moment
  owesAgreedPacht : Evidence := .unknown
  deriving Repr

def RentTerms.owed (p : RentTerms) (r : Review) : Guard :=
  r.atSameTime p.ref p.checkedAt priceSource (.all [r.formed priceSource,
    fact priceSource "Die gegenüber diesem Verpächter geschuldete Pacht ist vertraglich vereinbart" p.owesAgreedPacht])

inductive CorrespondingLeaseRule where
  | return546a | thirdParty540 | death580 | other (paragraphNumber : Nat) (subdivision : String)
  deriving Repr

def CorrespondingLeaseRule.label : CorrespondingLeaseRule → String
  | .return546a => "§ 546a"
  | .thirdParty540 => "§ 540"
  | .death580 => "§ 580"
  | .other paragraphNumber subdivision => s!"§ {paragraphNumber} {subdivision}"

/-! Citations accepted here have a concrete counterpart in the read BGB pin.
    Further entries require the actual text and the part to be applied. -/
def CorrespondingLeaseRule.verifiedCitation : CorrespondingLeaseRule → Bool
  | .return546a | .thirdParty540 | .death580 => true
  | .other 535 "Abs. 1 Satz 2" => true
  | _ => false

def CorrespondingLeaseRule.citationGuard (rule : CorrespondingLeaseRule) : Guard :=
  if rule.verifiedCitation then .top
  else gap leaseAnalogySource "Die beantragte Mietvorschrift ist mit gültiger Fundstelle und konkretem Inhalt im Quellenpin zuzuordnen"

structure LeaseRuleReview where
  ref : PachtRef
  examinedAt : Moment
  rule : CorrespondingLeaseRule
  leaseRuleCorrespondsInThisExactQuestion : Evidence := .unknown
  otherPachtRuleControlsQuestion : Evidence := .unknown
  deriving Repr

def LeaseRuleReview.applies (rule : LeaseRuleReview) (r : Review) (land : LandReview) : Guard :=
  r.atSameTime rule.ref rule.examinedAt leaseAnalogySource (.all [
    land.ordinary r,rule.rule.citationGuard,
    fact leaseAnalogySource "Die konkret bezeichnete mietrechtliche Vorschrift ist für genau diese Pachtfrage entsprechend geprüft"
      rule.leaseRuleCorrespondsInThisExactQuestion,
    .deny (fact leaseAnalogySource "Eine besondere Pachtvorschrift der §§ 582 bis 584b regelt genau diese Rechtsfrage anders"
      rule.otherPachtRuleControlsQuestion)])

inductive LandRule where
  | ordinaryCore581One | inventory582To583a | specialLandPacht | ordinaryPachtEnding584
  deriving Repr

def LandRule.applies (rule : LandRule) (r : Review) (land : LandReview) : Guard := .all [
  land.land r,
  match rule with | .ordinaryPachtEnding584 => .bottom | _ => .top]

def branch (package id text : String) (r : Review) (sources : List String) (g : Guard)
    (time : Option Tick := none) : Branch String :=
  ⟨package ++ "-" ++ id,sources,r.ref.label,text,g,if g.established then time.or r.asOf.tick? else none⟩

def useRule (r : Review) : Branch String :=
  branch "pacht" "use" "Während der Pachtzeit hat der Verpächter den Gebrauch des Pachtgegenstands zu gewähren."
    r [useSource] (r.during useSource)

def fruitsRule (r : Review) (f : FruitReview) : Branch String :=
  branch "pacht" "fruits" s!"Der Verpächter hat den Genuss des belegten ordnungsmäßigen Ertrags {f.returnFacts.yieldItem} zu gewähren."
    r [fruitsSource] (f.entitled r)

def priceRule (r : Review) (p : RentTerms) : Branch String :=
  branch "pacht" "rent" "Der Pächter schuldet die vereinbarte Pacht. Ihre Fälligkeit hat eigene Voraussetzungen."
    r [priceSource] (p.owed r)

def leaseAnalogyRule (r : Review) (land : LandReview) (rule : LeaseRuleReview) : Branch String :=
  branch "pacht" "lease-analogy" s!"Die bezeichnete mietrechtliche Regel {rule.rule.label} wird in der geprüften gewöhnlichen Pachtfrage entsprechend angewandt."
    r [leaseAnalogySource] (rule.applies r land)

def agricultureRule (r : Review) (land : LandReview) : Branch String :=
  branch "pacht" "agriculture" "Der Vertrag ist nach Gegenstand und landwirtschaftlichem Hauptzweck im geprüften Ausschnitt als Landpacht erfasst."
    r [agriculturalSource,farmingSource] (land.agricultural r)

def forestryRule (r : Review) (land : LandReview) : Branch String :=
  branch "pacht" "forestry" "Die Landpachtvorschriften sind auf das forstwirtschaftliche Grundstück im bezeichneten landwirtschaftlichen Betrieb anzuwenden."
    r [forestSource] (land.forestry r)

def landSchemeRule (r : Review) (land : LandReview) (v : LandRule) : Branch String :=
  branch "pacht" "land-scheme"
    (match v with
    | .ordinaryCore581One => "§ 581 Absatz 1 gilt für diese Landpacht."
    | .inventory582To583a => "Die §§ 582 bis 583a gelten für diese Landpacht."
    | .specialLandPacht => "Die besonderen Landpachtvorschriften gelten für diese Landpacht."
    | .ordinaryPachtEnding584 => "Die Kündigungsfrist aus § 584 ist für diese Landpacht einschlägig.")
    r [bodySource] (v.applies r land)

namespace Examples

def day (n : Std.Time.Day.Ordinal) : Moment := ⟨Std.Time.PlainDate.ofYearMonthDayClip 2026 12 n,0⟩
def parcel : PachtRef := ⟨"Pacht H26","Wiese und Wirtschaftsgebäude H26","Gina","Severin"⟩
def review : Review := ⟨parcel,.parcel,.occurred (day 2),day 19,⟨.occurred (day 3),none,day 25,.yes⟩,.yes,.yes⟩
def farmland : LandReview := ⟨parcel,day 19,.agriculture (.operatingFarmBuildings .yes) (.soilCultivation .yes) .yes⟩
private def horticulture : LandReview :=
  {farmland with purpose := .agriculture (.noBuildingsOfThatKind .yes) (.horticulture .yes) .yes}
private def livestock (tie : Evidence) : LandReview :=
  {farmland with purpose := .agriculture (.operatingFarmBuildings .yes) (.livestock tie .yes) .yes}
private def forest : LandReview := {farmland with purpose := .forestry .yes .yes}
def rightsKey : PachtRef := ⟨"Pacht R19","Gewinnungsrecht R19","Nora","Eda"⟩
def rights : Review := {review with ref := rightsKey,objectKind := .right}
def ordinaryRights : LandReview := ⟨rightsKey,day 19,.other .yes⟩
private def quarryYield : Objects.YieldFacts := {
  yieldItem := "Kies aus R19", origin := rightsKey.object, originKind := .right, extractedSoilUnderRight := .yes }
private def harvested : FruitReview := ⟨rightsKey,day 19,quarryYield,.yes⟩
private def properLeaseRule : LeaseRuleReview :=
  ⟨rightsKey,day 19,.other 535 "Abs. 1 Satz 2",.yes,.no⟩
private def lateReturnAnalogy : LeaseRuleReview := ⟨rightsKey,day 19,.return546a,.yes,.yes⟩
private def openBy (g : Guard) : Bool := !g.established && !g.established false

set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

theorem useFruitsAndPriceUseSeparatePremises :
    (useRule rights).supported = true ∧
    (fruitsRule rights harvested).supported = true ∧
    (fruitsRule rights {harvested with qualifiesAsYieldUnderProperManagement := .no}).guard.established false = true ∧
    openBy (fruitsRule rights {harvested with returnFacts := {harvested.returnFacts with origin := "Fremdes Gewinnungsrecht"}}).guard = true ∧
    (priceRule rights ⟨rightsKey,day 19,.yes⟩).supported = true := by decide

theorem contraryObjectCategoriesAreDisputedAndAnUnpinnedCitationStaysOpen :
    openBy (fruitsRule {rights with objectKind := .parcel} harvested).guard = true ∧
    ((fruitsRule {rights with objectKind := .parcel} harvested).guard.gaps.any (·.evidence == .disputed)) = true ∧
    openBy (leaseAnalogyRule rights ordinaryRights {properLeaseRule with rule := .other 0 ""}).guard = true ∧
    (leaseAnalogyRule rights ordinaryRights properLeaseRule).supported = true := by decide

theorem landPachtDependsOnUseAndHasAnIndependentForestryExtension :
    (agricultureRule review farmland).supported = true ∧
    (agricultureRule review horticulture).supported = true ∧
    (agricultureRule review (livestock .yes)).supported = true ∧
    (agricultureRule review (livestock .no)).guard.established false = true ∧
    openBy (agricultureRule review (livestock .unknown)).guard = true ∧
    (forestryRule review forest).supported = true ∧
    (forestryRule review {forest with purpose := .forestry .yes .no}).guard.established false = true := by decide

theorem ordinaryLeaseAnalogyAndTheSpecialLandPachtRegimeKeepTheirOwnScope :
    (leaseAnalogyRule rights ordinaryRights properLeaseRule).supported = true ∧
    (leaseAnalogyRule rights ordinaryRights lateReturnAnalogy).guard.established false = true ∧
    openBy (leaseAnalogyRule rights ordinaryRights {properLeaseRule with otherPachtRuleControlsQuestion := .unknown}).guard = true ∧
    (landSchemeRule review farmland .inventory582To583a).supported = true ∧
    (landSchemeRule review farmland .ordinaryCore581One).supported = true ∧
    (landSchemeRule review forest .specialLandPacht).supported = true ∧
    (landSchemeRule review farmland .ordinaryPachtEnding584).guard.established false = true := by decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"PT-" ++ id,description,findings,review.asOf.tick?,[],
    ["Die rechtliche Qualifikation des konkret bezeichneten Vertrags und seiner überwiegenden Nutzung wird als beurteilte Akteninformation ausgewiesen."]⟩

def cases : List PackageCase := [
  demo "GEWINNUNGSRECHT" "Aus dem verpachteten Gewinnungsrecht wird bestimmungsgemäß Kies gewonnen. Ordnungsmäßiger Ertrag, Gebrauch und vereinbarte Pacht sind geprüft."
    [useRule rights,fruitsRule rights harvested,priceRule rights ⟨rightsKey,day 19,.yes⟩],
  demo "ERTRAG-NICHT-ORDNUNGSMAESSIG" "Die reguläre Bewirtschaftung umfasst den konkret geprüften Ertrag nicht."
    [fruitsRule rights {harvested with qualifiesAsYieldUnderProperManagement := .no}],
  demo "FREMDER-ERTRAG" "Der Ertragsbeleg betrifft ein anderes Gewinnungsrecht."
    [fruitsRule rights {harvested with returnFacts := {harvested.returnFacts with origin := "Fremdes Gewinnungsrecht"}}],
  demo "WIDERSPRUCH-ERTRAGSGRUNDLAGE" "Bei demselben Pachtgegenstand nennt die Pachtakte ein Grundstück und der Ertragsbeleg ein Gewinnungsrecht."
    [fruitsRule {rights with objectKind := .parcel} harvested],
  demo "MIETRECHT-ENTSPRECHEND" "Zur Überlassungspflicht ist die konkrete Entsprechung einer mietrechtlichen Regel in gewöhnlicher Pacht belegt."
    [leaseAnalogyRule rights ordinaryRights properLeaseRule],
  demo "BESONDERE-PACHTREGEL" "Eine besondere Pachtvorschrift regelt die Rückgabeentschädigung in dieser gewöhnlichen Pachtfrage eigenständig."
    [leaseAnalogyRule rights ordinaryRights lateReturnAnalogy],
  demo "MIETVERWEIS-OFFEN" "Ob eine genau einschlägige besondere Pachtvorschrift die mietrechtliche Bewertung verdrängt, ist offen."
    [leaseAnalogyRule rights ordinaryRights {properLeaseRule with otherPachtRuleControlsQuestion := .unknown}],
  demo "MIETVORSCHRIFT-NICHT-ZUGEORDNET" "Zur behaupteten Entsprechung fehlt eine gültige und im Pachtpaket zugeordnete mietrechtliche Fundstelle."
    [leaseAnalogyRule rights ordinaryRights {properLeaseRule with rule := .other 0 ""}],
  demo "LANDPACHT-MIT-GEBAEUDEN" "Grundstück und zu seiner Bewirtschaftung dienende Gebäude werden überwiegend für bezeugte landwirtschaftliche Bodennutzung verpachtet."
    [agricultureRule review farmland,landSchemeRule review farmland .inventory582To583a],
  demo "GARTENBAU-OHNE-GEBAEUDE" "Das Grundstück ohne solche Gebäude wird überwiegend für gartenbauliche Erzeugung verpachtet."
    [agricultureRule review horticulture,landSchemeRule review horticulture .ordinaryCore581One],
  demo "TIERHALTUNG-MIT-BODENBEZUG" "Tierhaltung zur Erzeugung tierischer Produkte ist mit der Bodennutzung verbunden."
    [agricultureRule review (livestock .yes)],
  demo "TIERHALTUNG-OHNE-BODENBEZUG" "Die konkret geprüfte Tierhaltung hat nach den Fallprämissen keine Verbindung zur Bodennutzung."
    [agricultureRule review (livestock .no)],
  demo "TIERHALTUNG-BODENBEZUG-OFFEN" "Die Verbindung der bezeichneten Tierhaltung zur Bodennutzung ist noch nicht geprüft."
    [agricultureRule review (livestock .unknown)],
  demo "FORSTFLAECHE-IM-LANDBETRIEB" "Die Forstfläche ist zur Nutzung im nachgewiesenen überwiegend landwirtschaftlichen Betrieb verpachtet."
    [forestryRule review forest,landSchemeRule review forest .specialLandPacht],
  demo "FORSTFLAECHE-OHNE-LANDBETRIEB" "Die Forstfläche ist nach der Vereinbarung außerhalb eines überwiegend landwirtschaftlichen Betriebs vorgesehen."
    [forestryRule review {forest with purpose := .forestry .yes .no}],
  demo "LANDPACHT-UND-ALLGEMEINE-KUENDIGUNG" "Die Kündigungsfristen für diese Landpacht haben ihre besondere Rechtsgrundlage."
    [landSchemeRule review farmland .ordinaryPachtEnding584]
]

end Examples

def package : Package := ⟨"pacht-contracts","Pachtvertrag und Landpachtrecht nach §§ 581 und 585 BGB",Examples.cases⟩

end GermanLegalLean.BGB.PachtContracts
