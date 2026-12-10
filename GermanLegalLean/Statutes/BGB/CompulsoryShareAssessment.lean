import GermanLegalLean.Statutes.BGB.CompulsoryShareBasics
import GermanLegalLean.Statutes.BGB.PerformanceBreach

namespace GermanLegalLean.BGB.CompulsoryShareAssessment

open CompulsoryShareBasics (EligibleClaimant ClaimKey EstateKey Valuation QuotaBasis estateKey fact gap emit)
open PerformanceBreach (Occurrence)

abbrev countSource := "bgb.2310.1.excluded-disclaiming-and-unworthy-heirs-remain-in-the-compulsory-calculation"
abbrev waiverSource := "bgb.2310.2.a-person-excluded-by-contractual-inheritance-waiver-is-not-counted"
abbrev inventorySource := "bgb.2311.1.1.estate-inventory-and-value-at-death-determine-the-compulsory-portion"
abbrev advanceSource := "bgb.2311.1.2.spousal-advance-omitted-for-descendants-and-parents"
abbrev estimateSource := "bgb.2311.2.1.value-is-estimated-where-necessary"
abbrev imposedSource := "bgb.2311.2.2.decedents-own-valuation-is-not-binding"

inductive Status where
  | unaffected (wouldBeACalculationHeir : Evidence)
  | excludedByWill (operativeDispositiveExclusion : Evidence)
  | disclaimed (operativeDisclaimer : Evidence)
  | unworthy (judicialDeclarationEffective : Evidence)
  | otherwiseBarred (exclusionOnAnotherGroundRelevantForStatutoryShare : Evidence)
  | unknown | disputed
  deriving Repr

structure ContractualWaiver where
  estate : EstateKey
  person : String
  instrument : String
  concluded : Occurrence
  excludesThisCandidateFromStatutoryInheritance : Evidence := .unknown
  deriving Repr

inductive Waiver where
  | proven (w : ContractualWaiver)
  | noneAfterReview (excludedWaiverOfStatutorySuccession : Evidence)
  | unknown | disputed
  deriving Repr

structure Candidate where
  estate : EstateKey
  person : String
  positionOtherwiseTakenIntoAccount : Evidence := .unknown
  currentStatus : Status := .unknown
  waiver : Waiver := .unknown
  deriving Repr

def Candidate.waiverApplies (r : Candidate) (a : EligibleClaimant) : Guard :=
  let c := a.estate
  match r.waiver with
  | .proven w =>
    let assessed := Guard.all [
      .check "Erbverzicht gehört zu genau dieser Person und diesem Erbfall"
        (w.estate == r.estate && w.estate == estateKey c && w.person == r.person &&
          !w.instrument.isEmpty && !w.concluded.name.isEmpty),
      w.concluded.observed c.asOf "Bezeichneter Erbverzicht ist vertraglich festgestellt" [waiverSource],
      (if w.concluded.atTime == c.fallAt then
        gap waiverSource "Reihenfolge von rechtswirksamem Verzicht und Erbfall bei gleicher Zeitmarke ist ermittelt"
      else .check "Die bezeichnete Vereinbarung wurde vor dem Erbfall abgeschlossen" (w.concluded.atTime < c.fallAt)),
      fact waiverSource "Ein gesetzliches Erbrecht dieser Person ist durch den Erbverzicht im geprüften Umfang wirksam ausgeschlossen"
        w.excludesThisCandidateFromStatutoryInheritance]
    if assessed.established false then gap waiverSource "Ein ungeeigneter einzelner Verzichtsbeleg schließt einen anderen einschlägigen Erbverzicht nicht aus"
    else assessed
  | .noneAfterReview proved =>
    if proved == .no then gap waiverSource "Ein Erbverzicht mit Wirkung für die gesetzliche Erbfolge ist gesondert festgestellt"
    else .deny (fact waiverSource "Vollständige Prüfung schließt einen wirksamen Erbverzicht hinsichtlich der gesetzlichen Erbfolge aus" proved)
  | .unknown => gap waiverSource "Das Vorliegen eines wirksamen Erbverzichts ist geklärt"
  | .disputed => fact waiverSource "Ausschließende Wirkung des bezeichneten Erbverzichts ist streitig" .disputed

def Candidate.bound (r : Candidate) (a : EligibleClaimant) : Guard := .all [a.estate.death,
  .check "Berechnungsperson und hypothetische gesetzliche Erbfolge gehören zu genau diesem Erbfall"
    (r.estate == estateKey a.estate && !r.person.isEmpty && r.person != a.estate.decedent)]

def Candidate.statusCounts (r : Candidate) : Guard :=
  let reason := fun label proved =>
    if proved == Evidence.no then gap countSource "Die bloße Verneinung dieses einzelnen Ausschluss- oder Ausscheidensgrundes klärt die ganze Berechnungsposition nicht"
    else fact countSource label proved
  match r.currentStatus with
  | .unaffected proved => fact countSource "Die Person gehört zur gesetzlichen Berechnungspopulation" proved
  | .excludedByWill proved => reason "Die Person ist durch letztwillige Verfügung ausgeschlossen" proved
  | .disclaimed proved => reason "Die Person hat die Erbschaft wirksam ausgeschlagen" proved
  | .unworthy proved => reason "Die Person wurde rechtswirksam für erbunwürdig erklärt" proved
  | .otherwiseBarred proved =>
    if proved == .yes then .deny (fact countSource "Ein eigenständig festgestellter gesetzlicher Ausschluss entfaltet Wirkung für die Berechnung" .yes)
    else gap countSource "Eine hypothetisch zu berücksichtigende Stellung ist geprüft"
  | .unknown => gap countSource "Aktueller und für die Berechnung interessierender Erbenstatus der konkreten Person ist geklärt"
  | .disputed => fact countSource "Erbenstellung oder geltend gemachter Ausschlussgrund ist streitig" .disputed

def Candidate.counted (r : Candidate) (a : EligibleClaimant) : Guard :=
  .all [r.bound a,.deny (r.waiverApplies a),
    fact countSource "Die Person steht ohne den bezeichneten Ausschlussgrund auf einer für die Berechnung erheblichen gesetzlichen Erbenposition"
      r.positionOtherwiseTakenIntoAccount,
    r.statusCounts]

structure CalculationInventory where
  claimant : EligibleClaimant
  entries : List Candidate
  completeAssessmentOfCalculationPositions : Evidence := .unknown
  proposedLegalFamily : IntestateSuccession.Facts
  deriving Repr

def CalculationInventory.participants (f : CalculationInventory) : List String :=
  (f.entries.filter (fun c => (c.counted f.claimant).established)).map (·.person)

def CalculationInventory.beneficiaryRoleMatches (f : CalculationInventory) (shares : List IntestateSuccession.Share) : Guard :=
  let a := f.claimant
  let known := shares.filter (·.person == a.beneficiary.id)
  let order := (IntestateSuccession.selectOrder (f.proposedLegalFamily.family.ordinalPools f.proposedLegalFamily.context)).order
  let sameRole := match a.relation with
    | .descendant degree _ => order == some 1 && known.any (·.stem.length == degree)
    | .parent _ => order == some 2 && known.any (·.stem == [a.beneficiary.id])
    | .survivingSpouse _ => f.proposedLegalFamily.spouse.any (·.id == a.beneficiary.id) && known.any (·.stem.isEmpty)
    | _ => false
  if known.isEmpty then gap countSource "Die Quotenakte weist eine rechtlich geprüfte Erbenposition für den konkreten Anspruchsteller aus"
  else if a.role.established && !sameRole then
    fact countSource "Der konkret belegte Stamm oder die gesetzliche Ordnung widerspricht der festgestellten Familienrolle des Anspruchstellers" .disputed
  else a.role

def CalculationInventory.certified (f : CalculationInventory) : Guard :=
  let assigned := f.entries.map (·.person)
  .all [f.claimant.estate.death,
    .check "Berechnungspopulation und gesetzliche Erbfolgedaten betreffen denselben Erbfall"
      (estateKey f.proposedLegalFamily.context == estateKey f.claimant.estate),
    if assigned.length == assigned.eraseDups.length then .top
      else fact countSource "Eine Person wird mehrfach als dieselbe Berechnungsposition geführt" .disputed,
    .all (f.entries.map (fun c => .all [c.bound f.claimant,.any [c.counted f.claimant,.deny (c.counted f.claimant)]])),
    fact countSource "Für beide Berechnungszweige ist die Liste aller konkreten gesetzlichen Berechnungspositionen vollständig"
      f.completeAssessmentOfCalculationPositions,
    match {f.proposedLegalFamily with context.intestacyApplies := .yes}.shares with
    | some adjusted =>
      let actual := (adjusted.map (·.person)).eraseDups
      let eligible := f.participants
      .all [
        .check "Die hypothetische gesetzliche Quote wurde anhand genau derselben nach den beiden Sätzen geprüften Personen berechnet"
          (actual.all eligible.contains && eligible.all actual.contains),f.beneficiaryRoleMatches adjusted]
    | none => gap countSource "Die anhand der ermittelten Berechnungspersonen ermittelte hypothetische gesetzliche Erbfolge ist vollständig"]

def CalculationInventory.quotaBasis (f : CalculationInventory) (noAdjustmentNeeded : Evidence) : QuotaBasis :=
  let result := f.certified
  .fromIntestate f.proposedLegalFamily
    (if result.established then .yes else if result.gaps.any (·.evidence == .disputed) then .disputed else .unknown)
    noAdjustmentNeeded

def Candidate.findings (r : Candidate) (a : EligibleClaimant) : List (Branch String) :=
  let subject := a.estate.estate ++ " · " ++ r.person
  [emit "2310-calculation-counts-the-hypothetical-position-despite-the-stated-succession-status" subject
    "Die konkrete gesetzliche Erbenposition wird für die Berechnung des Pflichtteils berücksichtigt."
    countSource (r.counted a) (some a.estate.fallAt),
   emit "2310-contractual-waiver-excludes-the-exact-person-from-the-calculation" subject
    "Der geprüfte wirksame Erbverzicht schließt diese Person vom Zählen für die Berechnung aus."
    waiverSource (.all [r.bound a,r.waiverApplies a]) (some a.estate.fallAt)]

inductive Method where
  | appraised (estimatedNotNecessarilyNeeded : Evidence)
  | estimated (estimateNecessary : Evidence) (estimateLegallySufficient : Evidence)
  | setByDecedentOnly | unknown | disputed
  deriving Repr

structure ValuedPosition where
  estate : EstateKey
  position : String
  forFallAt : Tick
  currency : String
  amount : Nat
  legallyInEstateCalculationAtDeath : Evidence := .unknown
  method : Method := .unknown
  deriving Repr

def ValuedPosition.bound (v : ValuedPosition) (a : EligibleClaimant) (currency : String) : Guard := .all [
  .check "Vermögensposition ist dem konkreten Erbfall, Todeszeitpunkt und derselben Währung zugeordnet"
    (v.estate == estateKey a.estate && !v.position.isEmpty && !v.currency.isEmpty &&
      v.currency == currency && v.forFallAt == a.estate.fallAt),
  fact inventorySource "Die bezeichnete Position ist zu Bestand und Wert im Zeitpunkt des Erbfalls dem Nachlass rechtlich zugeordnet"
    v.legallyInEstateCalculationAtDeath]

def ValuedPosition.methodAccepted (v : ValuedPosition) : Guard :=
  match v.method with
  | .appraised sufficient => fact estimateSource "Der für die Bemessung verwendete Wert ist ohne zusätzliche Schätzung in dieser Fallakte rechtlich hinreichend ermittelt" sufficient
  | .estimated needed sufficient => .all [
      fact estimateSource "Für diese Nachlassposition ist eine Schätzung erforderlich" needed,
      fact estimateSource "Die konkret zugeordnete Schätzung ist rechtlich und sachlich für die Bemessung hinreichend" sufficient]
  | .setByDecedentOnly => gap imposedSource "Ein eigener rechtlich maßgeblicher Wertbefund oder eine hinreichende Schätzung für genau diese Position ist erhoben"
  | .unknown => gap estimateSource "Der rechtlich erforderliche Wertbefund oder die Schätzung ist für diese Position erhoben"
  | .disputed => fact estimateSource "Die maßgebliche Bewertungsmethode oder ihr Ergebnis ist für die bezeichnete Position streitig" .disputed

inductive Advance where
  | fromIntestacy (f : IntestateSuccession.Facts) (item : IntestateSuccession.HouseholdItem)
  | otherwiseEstablished (effectAsSpousalAdvance : Evidence)
  | unknown | disputed
  deriving Repr

def Advance.compatibleInventory (r : Advance) (a : EligibleClaimant) (v : ValuedPosition) : Guard :=
  match r with
  | .fromIntestacy f item =>
    if estateKey f.context == estateKey a.estate && v.estate == estateKey a.estate &&
        item.id == v.position && v.forFallAt == a.estate.fallAt &&
        (match item.inEstate,v.legallyInEstateCalculationAtDeath with | .yes,.no | .no,.yes => true | _,_ => false) then
      fact advanceSource "Der Nachlassbestand zur Zeit des Erbfalls ist für denselben Gegenstand ausdrücklich gegensätzlich belegt" .disputed
    else .top
  | _ => .top

def Advance.satisfies (r : Advance) (a : EligibleClaimant) (v : ValuedPosition) : Guard :=
  match r with
  | .fromIntestacy f item =>
    let ordinal := f.family.ordinalPools f.context
    let selection := IntestateSuccession.selectOrder ordinal
    .all [r.compatibleInventory a v,.check "Der konkret bewertete Gegenstand ist demselben Familien- und Erbfall zugeordnet"
        (estateKey f.context == estateKey a.estate && item.id == v.position),
      match f.spouse with
      | none => f.spouseEntitled
      | some s =>
        let branches := f.advanceRules s selection ordinal f.shares item
        match branches with
        | ordinary :: needed :: _ => .any [ordinary.guard,needed.guard]
        | _ => gap advanceSource "Die Vorschrift über den Voraus ist für diesen Gegenstand vollständig ausgewertet"]
  | .otherwiseEstablished e => fact advanceSource "Der bezeichnete Vermögensgegenstand gebührt dem überlebenden Ehegatten als Voraus" e
  | .unknown => gap advanceSource "Ob diese Vermögensposition dem überlebenden Ehegatten als Voraus gebührt, ist ermittelt"
  | .disputed => fact advanceSource "Einordnung als Ehegattenvoraus ist streitig" .disputed

structure Asset where
  measured : ValuedPosition
  advance : Advance := .unknown
  deriving Repr

def Asset.excludesAdvanceFor (v : Asset) (a : EligibleClaimant) : Guard :=
  match a.relation with
  | .descendant .. | .parent _ => .all [a.role,v.advance.satisfies a v.measured]
  | .survivingSpouse _ | .other => .bottom
  | .unknown => gap advanceSource "Ob der Pflichtteil für einen Elternteil oder Abkömmling berechnet wird, ist geklärt"
  | .disputed => fact advanceSource "Die für den Voraus maßgebliche Familienrolle des Anspruchstellers ist streitig" .disputed

def Asset.assessed (v : Asset) (a : EligibleClaimant) (currency : String) : Guard :=
  let excluded := v.excludesAdvanceFor a
  let consistency := v.advance.compatibleInventory a v.measured
  if consistency.gaps.any (·.evidence == .disputed) then consistency
  else .all [v.measured.bound a currency,.any [excluded,.all [.deny excluded,v.measured.methodAccepted]]]

structure EstateInventory where
  claimant : EligibleClaimant
  currency : String
  assets : List Asset
  liabilities : List ValuedPosition
  allRelevantPositionsAssignedAtDeath : Evidence := .unknown
  deriving Repr

def EstateInventory.complete (i : EstateInventory) : Guard :=
  let a := i.claimant
  let ids := i.assets.map (·.measured.position) ++ i.liabilities.map (·.position)
  .all [a.estate.death,.check "Währung der Pflichtteilsbemessung ist bestimmt" !i.currency.isEmpty,
    fact inventorySource "Alle zur Pflichtteilsbemessung maßgeblichen Vermögenspositionen und Abzüge sind für den Erbfall geprüft"
      i.allRelevantPositionsAssignedAtDeath,
    if ids.eraseDups.length == ids.length then .top
    else fact inventorySource "Dieselbe Vermögensposition ist mehrfach im maßgeblichen Inventar geführt" .disputed,
    .all (i.assets.map (·.assessed a i.currency)),
    .all (i.liabilities.map (fun l => .all [l.bound a i.currency,l.methodAccepted]))]

def EstateInventory.netAtDeath (i : EstateInventory) : Option Int :=
  if !(i.complete).established then none else
    let sumAssets := (i.assets.filter (fun a => !(a.excludesAdvanceFor i.claimant).established)).foldl
      (fun total a => total + a.measured.amount) 0
    let sumLiabilities := i.liabilities.foldl (fun total x => total + x.amount) 0
    some (Int.ofNat sumAssets - Int.ofNat sumLiabilities)

def EstateInventory.forClaim (i : EstateInventory) : Option Valuation :=
  (i.netAtDeath).map (fun n => ⟨i.claimant.key,i.claimant.estate.fallAt,n.toNat,i.currency,.yes⟩)

def EstateInventory.findings (i : EstateInventory) : List (Branch String) :=
  let a := i.claimant
  let moment := some a.estate.fallAt
  let positions := i.assets.map (fun x => x.measured) ++ i.liabilities
  [emit "2311-complete-inventory-and-rights-at-the-death-yield-the-net-valuation" a.subject
    (i.netAtDeath.elim "Die Bemessungsgrundlage richtet sich nach dem konkret bewerteten Bestand zum Erbfall."
      (fun n => s!"Der für diese Bewertung ermittelte Nettoansatz beträgt {n} kleinere Währungseinheiten ({i.currency})."))
    inventorySource i.complete moment] ++
  (i.assets.map (fun v => emit "2311-the-qualified-advance-is-omitted-for-the-descendant-or-parent" (a.subject ++ " · " ++ v.measured.position)
    "Der konkret als Voraus zugeordnete Gegenstand bleibt bei der Bewertung für diesen Elternteil oder Abkömmling außer Ansatz."
    advanceSource (.all [v.measured.bound a i.currency,v.excludesAdvanceFor a]) moment)) ++
  (positions.flatMap (fun v =>
    [emit "2311-necessary-estimate-is-legally-assessed" (a.subject ++ " · " ++ v.position)
      "Die erforderliche Schätzung liefert den konkret und rechtlich zugeordneten Wert zum Erbfall."
      estimateSource (.all [v.bound a i.currency,match v.method with | .estimated .. => v.methodAccepted | _ => .bottom]) moment,
     emit "2311-decedents-assigned-value-is-disregarded" (a.subject ++ " · " ++ v.position)
      "Die bloße Wertbestimmung des Erblassers ist für diese Nachlassbewertung unverbindlich."
      imposedSource (.all [v.bound a i.currency,match v.method with | .setByDecedentOnly => .top | _ => .bottom]) moment]))

namespace Examples

open CompulsoryShareBasics.Examples (anna probate living)
open Std.Internal (mkRat)

private def key := estateKey probate
private def daughter : Candidate := ⟨key,anna.beneficiary.id,.yes,.excludedByWill .yes,.noneAfterReview .yes⟩
private def refused : Candidate := ⟨key,"Bruno",.yes,.disclaimed .yes,.noneAfterReview .yes⟩
private def unworthy : Candidate := ⟨key,"Clara",.yes,.unworthy .yes,.noneAfterReview .yes⟩
private def waived : Candidate := ⟨key,"Dora",.yes,.unaffected .yes,
  .proven ⟨key,"Dora","Urkunde wirksamer gesetzlicher Erbverzicht",⟨"Verzicht V16",140,.yes⟩,.yes⟩⟩
private def lines : List IntestateSuccession.Tree :=
  [anna.beneficiary.id,"Bruno","Clara"].map (fun p => .line p .yes .yes [])
private def family : IntestateSuccession.Family := {
  people := [anna.beneficiary,living "Bruno",living "Clara",living "Dora"]
  legalRelationshipsReviewed := .yes
  descendants := ⟨lines,.yes⟩
  parents := {noEligibleSecondOrder := .yes}
  grandparents := {noEligibleThirdOrder := .yes,noLivingGrandparent := .yes} }
private def noSpouse : IntestateSuccession.Facts := ⟨probate,family,none,.yes,[],[]⟩
private def inventory : CalculationInventory := ⟨anna,[daughter,refused,unworthy,waived],.yes,noSpouse⟩
private def withWrongFamily : CalculationInventory := {
  inventory with
  proposedLegalFamily.family.descendants.roots := lines ++ [.line "Dora" .yes .yes []] }
private def withWrongStem : CalculationInventory := {
  inventory with
  proposedLegalFamily.family.people := ⟨"Nur rechnerisch vorgeschobenes vorverstorbenes Kind",{atFall := .predeceased}⟩ :: family.people
  proposedLegalFamily.family.descendants.roots := [
    .line "Nur rechnerisch vorgeschobenes vorverstorbenes Kind" .yes .yes
      [.line anna.beneficiary.id .yes .yes [],.line "Bruno" .yes .yes []],.line "Clara" .yes .yes []] }
private def withAdditionalLawfulStem : CalculationInventory := {
  withWrongStem with
  proposedLegalFamily.family.descendants.roots := .line anna.beneficiary.id .yes .yes [] ::
    withWrongStem.proposedLegalFamily.family.descendants.roots }

private def wife : IntestateSuccession.Spouse := {
  id := "Ehefrau Eva"
  existingMarriageAtFall := .yes
  divorceRequirements := .no
  decedentEntitledToAnnulment := .no
  separationOfProperty := .no
  adjustmentUnder1371 := .noneEstablished }
private def withSpouse : IntestateSuccession.Facts := {
  noSpouse with
  context.intestacyApplies := .yes
  family.people := living wife.id :: family.people
  spouse := some wife }
private def deposit : ValuedPosition := ⟨key,"Konkretes Bankguthaben G3",160,"EUR",12000000,.yes,.appraised .yes⟩
private def neededKitchen : IntestateSuccession.HouseholdItem := ⟨"Notwendige Küche K8",.yes,.yes,.no,.no,.yes⟩
private def kitchen : ValuedPosition := ⟨key,neededKitchen.id,160,"EUR",3000000,.yes,.appraised .yes⟩
private def debt : ValuedPosition := ⟨key,"Bekannte Nachlassverbindlichkeit V3",160,"EUR",2500000,.yes,.estimated .yes .yes⟩
private def normalEstate : EstateInventory := ⟨anna,"EUR",
  [⟨deposit,.otherwiseEstablished .no⟩,⟨kitchen,.fromIntestacy withSpouse neededKitchen⟩],[debt],.yes⟩
private def estateWithoutAdvance : EstateInventory := {
  normalEstate with
  assets := [⟨deposit,.otherwiseEstablished .no⟩,⟨kitchen,.fromIntestacy withSpouse {neededKitchen with neededForAppropriateHousehold := .no}⟩] }
private def estateWithoutSpouse : EstateInventory := {
  normalEstate with
  assets := [⟨deposit,.otherwiseEstablished .no⟩,⟨kitchen,.fromIntestacy noSpouse neededKitchen⟩] }
private def contradictoryInventory : EstateInventory := {
  normalEstate with
  assets := [⟨deposit,.otherwiseEstablished .no⟩,
    ⟨kitchen,.fromIntestacy withSpouse {neededKitchen with inEstate := .no}⟩] }
private def unofficialEstimate : EstateInventory := {
  normalEstate with
  assets := [⟨{deposit with method := .setByDecedentOnly},.otherwiseEstablished .no⟩,⟨kitchen,.fromIntestacy withSpouse neededKitchen⟩] }
private def spouse : EligibleClaimant := {
  anna with
  beneficiary := living wife.id
  relation := .survivingSpouse withSpouse }
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 21000
set_option maxHeartbeats 56000000

theorem the_three_persons_are_counted_the_waiver_is_excluded_and_the_cross_checked_denominator_is_three :
    (daughter.counted anna).established && (refused.counted anna).established && (unworthy.counted anna).established &&
    (waived.waiverApplies anna).established && (waived.counted anna).established false &&
    inventory.certified.established && (inventory.quotaBasis .yes).statutoryQuota anna = some (mkRat 1 3) &&
    withWrongFamily.certified.established false &&
    disputed withWrongStem.certified && (withWrongStem.quotaBasis .yes).statutoryQuota anna = none &&
    withAdditionalLawfulStem.certified.established &&
    (withAdditionalLawfulStem.quotaBasis .yes).statutoryQuota anna = some (mkRat 1 2) &&
    openGuard ({daughter with waiver := .unknown}.counted anna) &&
    openGuard ({refused with currentStatus := .disclaimed .no}.counted anna) &&
    disputed ({inventory with entries := daughter :: inventory.entries}.certified) := by decide

theorem inventory_is_attached_to_death_and_the_confirmed_advance_is_omitted_only_for_the_covered_claimant :
    normalEstate.netAtDeath = some 9500000 &&
    ((normalEstate.forClaim).bind (anna.halfValue (inventory.quotaBasis .yes))) = some (mkRat 4750000 3) &&
    estateWithoutAdvance.netAtDeath = some 12500000 && estateWithoutSpouse.netAtDeath = some 12500000 &&
    ({normalEstate with claimant := spouse}.netAtDeath) = some 12500000 &&
    disputed contradictoryInventory.complete && contradictoryInventory.netAtDeath = none &&
    disputed ({contradictoryInventory with claimant := spouse}.complete) &&
    ({normalEstate with liabilities := [{debt with forFallAt := 170}]}.netAtDeath) = none &&
    ({normalEstate with liabilities := [{debt with amount := 14000000}]}.forClaim).map Valuation.netMinorCurrencyUnits = some 0 := by decide

theorem an_estimate_is_required_where_needed_and_an_imposed_value_is_insufficient :
    normalEstate.complete.established &&
    openGuard unofficialEstimate.complete && unofficialEstimate.netAtDeath = none &&
    openGuard ({normalEstate with liabilities := [{debt with method := .estimated .yes .unknown}]}.complete) &&
    ({normalEstate with liabilities := [{debt with method := .estimated .yes .no}]}.complete).established false := by decide

private def row (id description : String) (results : List (Branch String)) : PackageCase :=
  ⟨"CSA-" ++ id,description,results,some probate.asOf,[],
    ["Die Rechnung verwendet die genau bezeichnete gesetzliche Berechnungspopulation und den zum Erbfall fachlich bewerteten Netto-Nachlass."]⟩

def cases : List PackageCase := [
  row "COUNTED-WITH-EXCLUSION-AND-WAIVER" "Enterbte, ausschlagende und für erbunwürdig erklärte Personen bleiben in der hypothetischen Erbfolge berücksichtigt. Der konkrete Erbverzicht wird ausgewertet."
    (inventory.entries.flatMap (·.findings anna)),
  row "WAIVER-STATUS-OPEN" "Der Ausschluss durch letztwillige Verfügung ist belegt. Ein etwaiger gesetzlicher Erbverzicht ist ungeklärt."
    ({daughter with waiver := .unknown}.findings anna),
  row "NET-ESTATE-AND-ADVANCE" "Für den Pflichtteil der Tochter sind Bankguthaben und Nachlassverbindlichkeit zum Erbfall bewertet. Die der Ehegattin zustehende benötigte Küche bleibt als Voraus außer Ansatz."
    normalEstate.findings,
  row "NO-ADVANCE-WITHOUT-NEED" "Die Ehegattin erbt neben Abkömmlingen. Die zu bewertende Küche ist zur angemessenen Haushaltsführung ausdrücklich nicht erforderlich."
    estateWithoutAdvance.findings,
  row "ESTATE-VALUATION-FOR-THE-SPOUSE" "Die überlebende Ehegattin ist selbst die zu prüfende Pflichtteilsberechtigte. Die Position gehört in ihre Bemessung."
    ({normalEstate with claimant := spouse}.findings),
  row "DECEDENTS-ESTIMATE-ONLY" "Beim angeblich ermittelten Wert des Guthabens handelt es sich allein um eine Wertbestimmung des Erblassers."
    unofficialEstimate.findings,
  row "REQUIRED-ESTIMATE-OPEN" "Der Nachlasswert hängt von einer erforderlichen Schätzung ab, deren tatsächliche Grundlage ungeklärt bleibt."
    ({normalEstate with liabilities := [{debt with method := .estimated .yes .unknown}]}.findings)]

end Examples

def package : Package := ⟨"compulsory-share-assessment",
  "Berechnungspersonen und Wertansätze für den Pflichtteil nach §§ 2310–2311 BGB",Examples.cases⟩

end GermanLegalLean.BGB.CompulsoryShareAssessment
