import GermanLegalLean.Statutes.BGB.WorkContracts

namespace GermanLegalLean.BGB.WorkDefects

open WorkContracts
open AvoidanceGrounds (Moment Observation)
open Obligations (Datum)

abbrev deliverySource := "bgb.633.1.1.work-free-of-material-and-legal-defects"
abbrev agreedSource := "bgb.633.2.1.agreed-quality"
abbrev fallbackQualitySource := "bgb.633.2.2.fallback-where-quality-unagreed"
abbrev assumedUseSource := "bgb.633.2.2.1.contractually-assumed-use"
abbrev ordinaryUseSource := "bgb.633.2.2.2.ordinary-use-usual-and-expected-quality"
abbrev substitutionSource := "bgb.633.2.3.wrong-work-or-insufficient-quantity"
abbrev titleSource := "bgb.633.3.1.no-enforceable-unassumed-third-party-rights"
abbrev remedySource := "bgb.634.1.defect-and-applicable-remedy-conditions"
abbrev demandCureSource := "bgb.634.1.1.cure"
abbrev selfCureSource := "bgb.634.1.2.self-remedy-and-necessary-expenses"
abbrev withdrawSource := "bgb.634.1.3.withdrawal"
abbrev reductionSource := "bgb.634.1.3.price-reduction"
abbrev damageSource := "bgb.634.1.4.damages"
abbrev wastedSource := "bgb.634.1.4.wasted-expenditure"
abbrev electionSource := "bgb.635.1.1.repair-or-new-work-selected-by-contractor"
abbrev cureCostsSource := "bgb.635.2.1.contractor-bears-necessary-cure-costs"
abbrev refusalSource := "bgb.635.3.1.refusal-for-disproportionate-costs"
abbrev returnSource := "bgb.635.4.1.return-of-defective-work-on-replacement"

def deliveryOwed (r : Review) : Guard := r.scope deliverySource

structure DefectRef where
  work : WorkRef
  id : String
  examination : String
  deriving BEq, Repr

structure Examination where
  ref : DefectRef
  deliveredOrMadeAvailable : Observation
  potentiallyRelevantAt : Moment
  legallyRelevantTimeForDefect : Evidence := .unknown
  deriving Repr

def Examination.scope (e : Examination) (r : Review) (source : String) : Guard := .all [
  r.inCase e.ref.work source,
  .check "Konkreter Mangel und seine sachliche Zuordnung sind bezeichnet" (!e.ref.id.isEmpty && !e.ref.examination.isEmpty),
  e.deliveredOrMadeAvailable.seen r.asOf "Das konkrete Werk ist hergestellt und zur Beurteilung bereitgestellt"
    [source],
  r.onOrAfterConclusion e.deliveredOrMadeAvailable source,
  r.onOrAfterConclusion (.occurred e.potentiallyRelevantAt) source,
  .check "Mangelfrage liegt zeitlich bis zum Bewertungszeitpunkt" (e.potentiallyRelevantAt.noLaterThan r.asOf),
  fact source "Der Zeitpunkt ist für die rechtliche Beurteilung gerade dieses Mangels maßgeblich" e.legallyRelevantTimeForDefect]

inductive Quality where
  | agreed (description : String) (effectiveForThisAspect : Evidence) (qualityMet : Evidence)
  | assumedUse (description : String) (noQualityAgreedHere : Evidence) (purposeIsContractuallyAssumed : Evidence)
      (suitedForThatPurpose : Evidence)
  | ordinary (noQualityAgreedHere : Evidence) (noContractuallyAssumedPurpose : Evidence)
      (suitedForOrdinaryUse : Evidence) (usualForComparableWorks : Evidence) (reasonablyExpectedByCustomer : Evidence)
  | unknown | disputed
  deriving Repr

def Quality.base : Quality → Guard
  | .agreed description effective _ => .all [
    .check "Vereinbarte Beschaffenheit der geprüften Werkposition ist bezeichnet" !description.isEmpty,
    fact agreedSource "Beschaffenheitsabrede bestimmt genau diese Werkposition rechtlich" effective]
  | .assumedUse description absent purpose _ => .all [
    .check "Nach dem Vertrag vorausgesetzte Verwendung ist bezeichnet" !description.isEmpty,
    fact fallbackQualitySource "Für den konkret geprüften Aspekt ist keine Beschaffenheit vereinbart" absent,
    fact assumedUseSource "Der Vertrag setzt diese Verwendung des Werkes voraus" purpose]
  | .ordinary absent noSpecial .. => .all [
    fact fallbackQualitySource "Für die geprüfte Position ist keine Beschaffenheit vereinbart" absent,
    fact ordinaryUseSource "Für die geprüfte Position ist keine bestimmte Verwendung vertraglich vorausgesetzt" noSpecial]
  | .unknown => gap agreedSource "Vorrangige Beschaffenheitsabrede oder maßgebliche Verwendung ist festgestellt"
  | .disputed => fact agreedSource "Vorrangige Beschaffenheitsabrede oder maßgebliche Verwendung ist streitig" .disputed

def Quality.measureMet : Quality → Guard
  | .agreed _ _ met => fact agreedSource "Das konkrete Werk hat die vereinbarte Beschaffenheit" met
  | .assumedUse _ _ _ suitable =>
    fact assumedUseSource "Das Werk eignet sich für die nach dem Vertrag vorausgesetzte Verwendung" suitable
  | .ordinary _ _ suitable usual expected => .all [
    fact ordinaryUseSource "Das Werk eignet sich für die gewöhnliche Verwendung" suitable,
    fact ordinaryUseSource "Die Beschaffenheit ist bei Werken gleicher Art üblich" usual,
    fact ordinaryUseSource "Der Besteller kann diese Beschaffenheit nach der Art des Werkes erwarten" expected]
  | .unknown => gap agreedSource "Übereinstimmung mit dem einschlägigen Beschaffenheitsmaßstab ist festgestellt"
  | .disputed => fact agreedSource "Übereinstimmung mit dem einschlägigen Beschaffenheitsmaßstab ist streitig" .disputed

def Quality.conforms (q : Quality) : Guard := .all [q.base,q.measureMet]

inductive EquatedDefect where
  | differentWork (actualWork : String) (provedQualitativelyDifferent : Evidence)
  | insufficientQuantity (ordered supplied : Datum Nat) (commensurateUnits : Evidence)
  | absentOnReview (noneApplies : Evidence)
  | unknown | disputed
  deriving Repr

def EquatedDefect.established (m : EquatedDefect) (r : Review) : Guard :=
  match m with
  | .differentWork actual different => .all [
    .check "Hergestelltes und bestelltes Werk sind als unterschiedliche identifizierte Werke bezeichnet"
      (!actual.isEmpty && actual != r.ref.work),
    fact substitutionSource "Der Unternehmer hat ein anderes Werk als das bestellte hergestellt" different]
  | .insufficientQuantity ordered supplied commensurate => .all [
    fact substitutionSource "Bestellte und hergestellte Menge betreffen dieselben Einheiten desselben Werks" commensurate,
    ordered.checked "Bestellte Menge ist belegt" [substitutionSource] (fun expected =>
      supplied.checked "Vom Unternehmer hergestellte Menge ist belegt" [substitutionSource]
        (fun actual => .check "Die hergestellte Menge ist kleiner als die bestellte Menge" (actual < expected)))]
  | .absentOnReview .yes => .bottom
  | .disputed => fact substitutionSource "Anderes Werk oder Mindermenge sind streitig" .disputed
  | _ => gap substitutionSource "Identität des Werks und vollständige Menge sind geprüft"

structure MaterialDefect where
  ref : DefectRef
  quality : Quality
  equivalence : EquatedDefect
  deriving Repr

def MaterialDefect.established (m : MaterialDefect) (e : Examination) (r : Review) : Guard := .all [
  e.scope r deliverySource,
  .check "Sachmangelbefund betrifft genau den geprüften einzelnen Mangel" (m.ref == e.ref),
  .any [.all [m.quality.base,.deny m.quality.measureMet],m.equivalence.established r]]

def MaterialDefect.freeOfDefect (m : MaterialDefect) (e : Examination) (r : Review) : Guard := .all [
  e.scope r deliverySource,
  .check "Beschaffenheitsbefund betrifft genau den behaupteten Sachmangel" (m.ref == e.ref),
  m.quality.conforms,.deny (m.equivalence.established r)]

structure ThirdPartyRight where
  ref : DefectRef
  right : String
  holder : String
  enforceableAgainstThisCustomer : Evidence := .unknown
  assumedInContract : Evidence := .unknown
  deriving Repr

def ThirdPartyRight.constitutesDefect (t : ThirdPartyRight) (e : Examination) (r : Review) : Guard :=
  if t.ref != e.ref then gap titleSource "Drittrecht gehört zum geprüften Werk und zum konkreten Rechtsmangel"
  else .all [
    .check "Recht eines Dritten ist bezeichnet und vom Werkvertragsverhältnis unterscheidbar"
      (!t.right.isEmpty && !t.holder.isEmpty && t.holder != r.ref.contractor && t.holder != r.ref.customer),
    fact titleSource "Dritter kann gerade dieses Recht in Bezug auf das Werk gegen den Besteller geltend machen"
      t.enforceableAgainstThisCustomer,
    .deny (fact titleSource "Besteller hat das bezeichnete Recht im Vertrag übernommen" t.assumedInContract)]

structure LegalDefect where
  ref : DefectRef
  rights : List ThirdPartyRight
  rightsFullyAssessed : Evidence := .unknown
  deriving Repr

def LegalDefect.established (d : LegalDefect) (e : Examination) (r : Review) : Guard := .all [
  e.scope r titleSource,
  .check "Drittrechtsprüfung erfasst genau den vorgelegten Rechtsmangel" (d.ref == e.ref),
  .any (d.rights.map (·.constitutesDefect e r) ++
    [match d.rightsFullyAssessed with
     | .yes => .bottom
     | .disputed => fact titleSource "Vollständigkeit der Drittrechtsprüfung ist streitig" .disputed
     | _ => gap titleSource "Rechtlich erhebliche Drittrechte im beurteilten Umfang sind vollständig geprüft"])]

def LegalDefect.freeOfDefect (d : LegalDefect) (e : Examination) (r : Review) : Guard := .all [
  e.scope r titleSource,
  .check "Drittrechtsprüfung erfasst genau den vorgelegten Rechtsmangel" (d.ref == e.ref),
  .deny (d.established e r)]

inductive DefectBasis where
  | material (review : MaterialDefect)
  | legal (review : LegalDefect)
  | unknown | disputed
  deriving Repr

structure DefectCase where
  examination : Examination
  basis : DefectBasis
  deriving Repr

def DefectCase.established (d : DefectCase) (r : Review) : Guard :=
  match d.basis with
  | .material q => q.established d.examination r
  | .legal q => q.established d.examination r
  | .unknown => gap remedySource "Sach- oder Rechtsmangel ist eigens festgestellt"
  | .disputed => fact remedySource "Der konkret bezeichnete Werksmangel ist streitig" .disputed

inductive RemedyKind where
  | cure | selfRepair | necessaryExpenses | withdrawal | reduction | damages | wastedExpenses
  deriving BEq, Repr

def RemedyKind.source : RemedyKind → String
  | .cure => demandCureSource
  | .selfRepair | .necessaryExpenses => selfCureSource
  | .withdrawal => withdrawSource
  | .reduction => reductionSource
  | .damages => damageSource
  | .wastedExpenses => wastedSource

def RemedyKind.code : RemedyKind → String
  | .cure => "cure"
  | .selfRepair => "self-repair"
  | .necessaryExpenses => "necessary-expenses"
  | .withdrawal => "withdrawal"
  | .reduction => "reduction"
  | .damages => "damages"
  | .wastedExpenses => "wasted-expenses"

inductive RemedyPath where
  | cure635 | selfRemedy637 | withdrawal636And323 | withdrawal326Five | reduction638
  | damages280 | damages281 | damages283 | damages311a | wasted284
  deriving BEq, Repr

def RemedyPath.permits (k : RemedyPath) (remedy : RemedyKind) : Bool :=
  match k,remedy with
  | .cure635,.cure => true
  | .selfRemedy637,.selfRepair | .selfRemedy637,.necessaryExpenses => true
  | .withdrawal636And323,.withdrawal | .withdrawal326Five,.withdrawal => true
  | .reduction638,.reduction => true
  | .damages280,.damages | .damages281,.damages | .damages283,.damages | .damages311a,.damages => true
  | .wasted284,.wastedExpenses => true
  | _,_ => false

structure RemedyReview where
  ref : DefectRef
  remedy : RemedyKind
  path : RemedyPath
  warrantyRightsOperativeAtThisStage : Evidence := .unknown
  prerequisitesOfReferencedProvisions : Evidence := .unknown
  noControllingContraryProvision : Evidence := .unknown
  deriving Repr

def RemedyReview.available (m : RemedyReview) (d : DefectCase) (r : Review) : Guard :=
  let source := m.remedy.source
  .all [d.examination.scope r remedySource,d.established r,
    .check "Rechtsfolge betrifft denselben Mangel" (m.ref == d.examination.ref),
    .check "Geprüfte Anschlussvorschrift trägt die bezeichnete Rechtsfolge" (m.path.permits m.remedy),
    fact remedySource "Das werkvertragliche Mängelrecht ist im konkreten Verfahrensstadium eröffnet" m.warrantyRightsOperativeAtThisStage,
    fact source "Voraussetzungen der jeweils in Bezug genommenen Anspruchs- oder Gestaltungsgrundlage sind erfüllt"
      m.prerequisitesOfReferencedProvisions,
    fact remedySource "Für diese konkrete Folge ist keine vorrangig abweichende Regelung einschlägig"
      m.noControllingContraryProvision]

inductive CureMethod where
  | repair | replacement | unknown | disputed
  deriving BEq, Repr

structure CureRequest where
  eligibility : RemedyReview
  id : String
  requester : String
  requested : Observation
  specificallyDemandsCure : Evidence := .unknown
  deriving Repr

def CureRequest.identifiedCure (c : CureRequest) (d : DefectCase) (r : Review) : Guard := .all [
  c.eligibility.available d r,
  .check "Nacherfüllung betrifft den geprüften Mangel und ist bezeichnet" (c.eligibility.remedy == .cure && !c.id.isEmpty)]

def CureRequest.valid (c : CureRequest) (d : DefectCase) (r : Review) : Guard := .all [
  c.identifiedCure d r,
  .check "Nacherfüllungsverlangen stammt vom Besteller" (c.requester == r.ref.customer),
  c.requested.seen r.asOf "Konkrete Nacherfüllung wurde verlangt" [electionSource],
  r.onOrAfterConclusion c.requested electionSource,
  fact electionSource "Das bezeichnete Verlangen betrifft die Beseitigung genau dieses Mangels" c.specificallyDemandsCure]

structure CureElection where
  ref : DefectRef
  demand : String
  maker : String
  choice : CureMethod
  informedCustomer : Observation
  legallyMadeForThisCure : Evidence := .unknown
  deriving Repr

def CureElection.available (c : CureElection) (demand : CureRequest) (d : DefectCase) (r : Review) : Guard := .all [
  demand.valid d r,
  .check "Unternehmer wählt für genau diese Nacherfüllung" (c.ref == demand.eligibility.ref &&
    c.demand == demand.id && c.maker == r.ref.contractor),
  c.informedCustomer.seen r.asOf "Konkrete Wahl ist gegenüber dem Besteller ausgeübt" [electionSource],
  (match demand.requested.when?,c.informedCustomer.when? with
   | some asked,some chosen => .check "Wahl ist bei oder nach dem Nacherfüllungsverlangen ausgeübt" (asked.noLaterThan chosen)
   | _,_ => gap electionSource "Wahl und zugrunde liegendes Verlangen sind zeitlich zugeordnet"),
  (match c.choice with
   | .repair | .replacement => .top
   | .unknown => gap electionSource "Mangelbeseitigung oder Neuherstellung ist gewählt"
   | .disputed => fact electionSource "Wahl zwischen Mangelbeseitigung und Neuherstellung ist streitig" .disputed),
  fact electionSource "Die Wahl der bezeichneten Nacherfüllungsart ist rechtlich ausgeübt" c.legallyMadeForThisCure]

inductive CostKind where
  | transport | travel | labor | materials | other
  deriving Repr

structure CureExpense where
  ref : DefectRef
  demand : String
  id : String
  kind : CostKind
  cents : Datum Nat
  necessaryForThisCure : Evidence := .unknown
  deriving Repr

def CureExpense.borneByContractor (a : CureExpense) (c : CureRequest) (d : DefectCase) (r : Review) : Guard := .all [
  c.identifiedCure d r,
  .check "Aufwand ist dieser Nacherfüllung als konkrete Position zugeordnet"
    (a.ref == c.eligibility.ref && a.demand == c.id && !a.id.isEmpty),
  a.cents.checked "Bezifferter Aufwand" [cureCostsSource] (fun _ => .top),
  fact cureCostsSource
    (match a.kind with
     | .transport => "Transportkosten sind für die bezeichnete Nacherfüllung erforderlich"
     | .travel => "Wegekosten sind für die bezeichnete Nacherfüllung erforderlich"
     | .labor => "Arbeitskosten sind für die bezeichnete Nacherfüllung erforderlich"
     | .materials => "Materialkosten sind für die bezeichnete Nacherfüllung erforderlich"
     | .other => "Der andere nachgewiesene Aufwand ist für die bezeichnete Nacherfüllung erforderlich")
    a.necessaryForThisCure]

structure RefusalReview where
  ref : DefectRef
  demand : String
  afterAssessingAllPracticableWaysOnlyDisproportionateExpense : Evidence := .unknown
  generalGroundUnderSection275TwoOrThree : Evidence := .unknown
  deriving Repr

def RefusalReview.sameCure (f : RefusalReview) (c : CureRequest) (d : DefectCase) (r : Review) : Guard := .all [
  c.identifiedCure d r,
  .check "Verweigerungsbefund betrifft dasselbe Nacherfüllungsverlangen"
    (f.ref == c.eligibility.ref && f.demand == c.id)]

def RefusalReview.disproportionate (f : RefusalReview) (c : CureRequest) (d : DefectCase) (r : Review) : Guard :=
  .all [f.sameCure c d r,
    fact refusalSource "Nacherfüllung ist nach Prüfung aller möglichen Arten nur mit unverhältnismäßigen Kosten möglich"
      f.afterAssessingAllPracticableWaysOnlyDisproportionateExpense]

def RefusalReview.otherGroundPreserved (f : RefusalReview) (c : CureRequest) (d : DefectCase) (r : Review) : Guard :=
  .all [f.sameCure c d r,fact refusalSource "Ein Verweigerungsgrund nach § 275 Absatz 2 oder 3 ist für dieses Verlangen festgestellt"
    f.generalGroundUnderSection275TwoOrThree]

structure ReplacementReturn where
  ref : DefectRef
  demand : String
  replacement : Observation
  trulyNewWorkFulfillingThisCure : Evidence := .unknown
  oldWork : String
  exactOldWorkIsDefective : Evidence := .unknown
  returnConditionsUnder346To348 : Evidence := .unknown
  deriving Repr

def ReplacementReturn.available (t : ReplacementReturn) (c : CureRequest) (d : DefectCase) (r : Review) : Guard := .all [
  c.identifiedCure d r,
  .check "Neuherstellung und Rückgewähr betreffen denselben Auftrag und das mangelhafte ursprüngliche Werk"
    (t.ref == c.eligibility.ref && t.demand == c.id && t.oldWork == r.ref.work),
  t.replacement.seen r.asOf "Unternehmer hat ein neues Werk zum Zweck der Nacherfüllung hergestellt" [returnSource],
  r.onOrAfterConclusion t.replacement returnSource,
  fact returnSource "Die tatsächliche Neuherstellung dient genau dieser Nacherfüllung" t.trulyNewWorkFulfillingThisCure,
  fact returnSource "Das zurückverlangte Werk ist das konkret bezeichnete mangelhafte Werk" t.exactOldWorkIsDefective,
  fact returnSource "Die Rückgewähr wird nach Maßgabe der §§ 346 bis 348 geschuldet" t.returnConditionsUnder346To348]

namespace Examples

open WorkContracts.Examples (ref contract day)

def key : DefectRef := ⟨ref,"Mangel F33","mechanische Werkfunktion"⟩
def exam : Examination := ⟨key,.occurred (day 2029 4 2),day 2029 4 2,.yes⟩
def material : MaterialDefect := ⟨key,.agreed "Nachweisbare Einstellung laut Position 3" .yes .no,.absentOnReview .yes⟩
def ordinary : MaterialDefect := ⟨key,.ordinary .yes .yes .yes .yes .no,.absentOnReview .yes⟩
def legal : LegalDefect := ⟨key,[⟨key,"Drittrecht L3","Person C",.yes,.no⟩],.yes⟩
def review : DefectCase := ⟨exam,.material material⟩
def remedy (k : RemedyKind) (path : RemedyPath) : RemedyReview := ⟨key,k,path,.yes,.yes,.yes⟩
def request : CureRequest := ⟨remedy .cure .cure635,"N-4",ref.customer,.occurred (day 2029 4 5),.yes⟩
def election : CureElection := ⟨key,request.id,ref.contractor,.repair,.occurred (day 2029 4 6),.yes⟩
def expense : CureExpense := ⟨key,request.id,"Wege W7",.travel,.found 6500,.yes⟩
def refusal : RefusalReview := ⟨key,request.id,.yes,.no⟩
def replaced : ReplacementReturn := ⟨key,request.id,.occurred (day 2029 4 9),.yes,ref.work,.yes,.yes⟩

theorem quality_hierarchy_wrong_work_short_quantity_and_third_party_rights :
    let withShortfall := {material with
      quality := .agreed "Einstellung laut Abrede" .yes .yes
      equivalence := .insufficientQuantity (.found 5) (.found 3) .yes}
    (material.established exam contract).established = true ∧
      (ordinary.established exam contract).established = true ∧
      (({ordinary with quality := .ordinary .no .yes .yes .yes .no}).established exam contract).established = false ∧
      (({material with equivalence := .differentWork "Völlig anderes Werk" .yes}).established exam contract).established = true ∧
      (withShortfall.established exam contract).established = true ∧
      (legal.established exam contract).established = true ∧
      (({legal with rights := [⟨key,"Vertraglich übernommenes Recht","Person C",.yes,.yes⟩]}).freeOfDefect
        exam contract).established = true := by decide

theorem statutory_rights_require_both_this_defect_and_the_correct_remedy_conditions :
    ((remedy .cure .cure635).available review contract).established = true ∧
      ((remedy .selfRepair .selfRemedy637).available review contract).established = true ∧
      ((remedy .necessaryExpenses .selfRemedy637).available review contract).established = true ∧
      ((remedy .withdrawal .withdrawal326Five).available review contract).established = true ∧
      ((remedy .reduction .reduction638).available review contract).established = true ∧
      ((remedy .damages .damages281).available review contract).established = true ∧
      ((remedy .wastedExpenses .wasted284).available review contract).established = true ∧
      ((remedy .damages .withdrawal326Five).available review contract).established false = true ∧
      (({remedy .cure .cure635 with noControllingContraryProvision := .no}).available review contract).established false = true ∧
      (({remedy .damages .damages283 with prerequisitesOfReferencedProvisions := .unknown}).available review
        contract).established = false := by decide

theorem election_costs_disproportion_and_replacement_for_this_specific_defect :
    (election.available request review contract).established = true ∧
      (({election with maker := ref.customer}).available request review contract).established false = true ∧
      (expense.borneByContractor request review contract).established = true ∧
      (({expense with necessaryForThisCure := .no}).borneByContractor request review contract).established false = true ∧
      (refusal.disproportionate request review contract).established = true ∧
      (({refusal with afterAssessingAllPracticableWaysOnlyDisproportionateExpense := .no}).disproportionate
        request review contract).established false = true ∧
      (({refusal with generalGroundUnderSection275TwoOrThree := .yes}).otherGroundPreserved request review
        contract).established = true ∧
      (replaced.available request review contract).established = true ∧
      (({replaced with trulyNewWorkFulfillingThisCure := .no}).available request review contract).established false = true := by decide

theorem apportioned_cure_costs_and_replacement_do_not_depend_on_an_additional_request :
    let noDemand := {request with requested := .absent}
    (expense.borneByContractor noDemand review contract).established = true ∧
      (replaced.available noDemand review contract).established = true ∧
      (election.available noDemand review contract).established false = true := by decide

private def materialCase (id title : String) (m : MaterialDefect) : PackageCase := caseFor id title contract [
  finding contract "work-defect-free-owed" [deliverySource] "Unternehmer schuldet mangelfreie Verschaffung des Werks"
    (deliveryOwed contract),
  finding contract "work-specific-material-defect"
    [deliverySource,agreedSource,fallbackQualitySource,assumedUseSource,ordinaryUseSource,substitutionSource]
    "Sachmangel oder gleichgestellter Mangel des Werkes festgestellt" (m.established exam contract)]

private def remedyCase (id title : String) (options : List RemedyReview) : PackageCase := caseFor id title contract
  (options.map fun option => finding contract ("work-" ++ option.remedy.code ++ "-available") [remedySource,option.remedy.source]
    "Die bezeichnete Mängelrechtsfolge ist eröffnet" (option.available review contract))

private def cureCase (id title : String) (c : CureElection) (expenses : CureExpense)
    (f : RefusalReview) (replacement : ReplacementReturn) : PackageCase := caseFor id title contract [
  finding contract "work-cure-choice" [electionSource] "Unternehmer hat die Nacherfüllungsart wirksam gewählt"
    (c.available request review contract),
  finding contract "work-cure-expense" [cureCostsSource] "Unternehmer trägt den erforderlichen Nacherfüllungsaufwand"
    (expenses.borneByContractor request review contract),
  finding contract "work-cure-disproportionate" [refusalSource] "Nacherfüllung kann wegen unverhältnismäßiger Kosten verweigert werden"
    (f.disproportionate request review contract),
  finding contract "work-cure-other-refusal-ground" [refusalSource] "Weiterer Verweigerungsgrund nach § 275 Absatz 2 oder 3 ist einschlägig"
    (f.otherGroundPreserved request review contract),
  finding contract "work-replacement-return" [returnSource] "Unternehmer kann Rückgewähr des mangelhaften Werks verlangen"
    (replacement.available request review contract)]

def cases : List PackageCase := [
  materialCase "WD-ABREDE" "Das Werk verfehlt die vereinbarte Beschaffenheit" material,
  materialCase "WD-VERWENDUNGSZWECK" "Für vorausgesetzten Vertragszweck ungeeignetes Werk"
    {material with quality := .assumedUse "Spezifischer vertraglich bestimmter Einsatz" .yes .yes .no},
  materialCase "WD-UEBLICHE-BESCHAFFENHEIT" "Unterschreitung der nach der Art des Werks erwartbaren Beschaffenheit" ordinary,
  materialCase "WD-ANDERES-WERK" "Anderes Werk als bestellt hergestellt"
    {material with equivalence := .differentWork "Fremdes Werk S2" .yes},
  caseFor "WD-RECHTSMANGEL" "Dritter kann ein im Vertrag nicht übernommenes Recht geltend machen" contract [
    finding contract "work-specific-legal-defect" [titleSource] "Konkreter Rechtsmangel des Werkes festgestellt"
      (legal.established exam contract)],
  remedyCase "WD-RECHTSFOLGEN" "Die Tatbestände der einzelnen in Bezug genommenen Vorschriften sind geprüft"
    [remedy .cure .cure635,remedy .selfRepair .selfRemedy637,remedy .withdrawal .withdrawal636And323,
      remedy .reduction .reduction638,remedy .damages .damages281,remedy .wastedExpenses .wasted284],
  remedyCase "WD-GRUNDLAGE-OFFEN" "Die Voraussetzungen der in Bezug genommenen Schadensersatzregel bleiben offen"
    [{remedy .damages .damages281 with prerequisitesOfReferencedProvisions := .unknown}],
  cureCase "WD-NACHERFUELLUNG" "Unternehmer wählt Nacherfüllung, bezifferter Aufwand und Rückgewähr sind geprüft"
    election expense refusal replaced,
  cureCase "WD-KOSTEN-NICHT-ERFORDERLICH" "Der konkrete Aufwand entstand außerhalb der erforderlichen Nacherfüllung"
    election {expense with necessaryForThisCure := .no} {refusal with afterAssessingAllPracticableWaysOnlyDisproportionateExpense := .no}
    {replaced with trulyNewWorkFulfillingThisCure := .no}]

end Examples

def package : Package := ⟨"work-defects","Werkmängel, Rechtsbehelfe und Nacherfüllung nach §§ 633–635 BGB",Examples.cases⟩

end GermanLegalLean.BGB.WorkDefects
