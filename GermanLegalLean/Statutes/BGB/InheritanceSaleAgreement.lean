import GermanLegalLean.Statutes.BGB.IntestateSuccession
import GermanLegalLean.Statutes.BGB.CompulsoryShareDeprivation
import GermanLegalLean.Statutes.BGB.Form

namespace GermanLegalLean.BGB.InheritanceSaleAgreement

open CompulsoryShareBasics (fact gap emit)
open CompulsoryShareDeprivation (strictlyBefore)
open PerformanceBreach (Occurrence)
open Std.Internal (Rat)

abbrev saleSource := "bgb.2371.1.sale-by-heir-of-vested-inheritance-requires-notarial-form"
abbrev legacyBenefitSource := "bgb.2372.1.buyer-receives-advantages-from-lapse-of-legacy-or-charge"
abbrev equalizationBenefitSource := "bgb.2372.1.buyer-receives-advantages-from-a-coheirs-equalization-duty"
abbrev laterShareSource := "bgb.2373.1.later-share-from-subsequent-succession-or-loss-of-coheir-presumptively-remains"
abbrev advanceLegacySource := "bgb.2373.1.sellers-advance-legacy-presumptively-remains"
abbrev familyItemsSource := "bgb.2373.2.family-papers-and-images-presumptively-remain"

structure EstateKey where
  caseId : String
  estate : String
  decedent : String
  fallAt : Tick
  asOf : Tick
  deriving BEq, Repr

def EstateKey.of (c : IntestateSuccession.Context) : EstateKey :=
  ⟨c.id,c.estate,c.decedent,c.fallAt,c.asOf⟩

inductive SoldInterest where
  | entireVestedEstate | shareInTheEstate (part : Rat) | assetOnly (id : String)
  | futureExpectedEstate | unknown | disputed
  deriving BEq, Repr

def SoldInterest.wholeEstateInterest (i : SoldInterest) (source : String) : Guard :=
  match i with
  | .entireVestedEstate => .top
  | .shareInTheEstate q => .check "Die Quote betrifft einen konkret bestimmten Bruchteil am Nachlass als Ganzem" (0 < q && q < 1)
  | .assetOnly _ | .futureExpectedEstate => .bottom
  | .unknown => gap source "Der Vertragsgegenstand ist als konkrete Erbschaft oder Anteil am Nachlass als Ganzem eingeordnet"
  | .disputed => fact source "Der auf die Erbschaft oder einen Gegenstand bezogene Vertragsumfang ist streitig" .disputed

def SoldInterest.quota : SoldInterest → Option Rat
  | .entireVestedEstate => some 1
  | .shareInTheEstate q => some q
  | _ => none

inductive DispositionKind where
  | sale | gift | otherContractualAlienation | unknown | disputed
  deriving BEq, Repr

structure Key where
  estate : EstateKey
  deed : String
  seller : String
  buyer : String
  subject : SoldInterest
  kind : DispositionKind
  conclusion : String
  concludedAt : Tick
  deriving BEq, Repr

inductive Title where
  | inheritedIntestate (computed : IntestateSuccession.Facts)
  | inheritedByDisposition (will clause : String) (inheritedAtLeastTheDesignatedShare : Evidence)
  | acquiredUnderEarlierAgreement (act : Occurrence) (deed : String) (acquisitionOfTheSameEstateAndExtent : Evidence)
  | unknown | disputed

structure Agreement where
  estate : IntestateSuccession.Context
  deed : String
  seller : String
  buyer : String
  subject : SoldInterest
  kind : DispositionKind
  agreedAt : Occurrence
  opening : Occurrence
  title : Title
  fullAgreementOverExactlyThisExtent : Evidence := .unknown
  ordinaryLegalRequirementsForBothParties : Evidence := .unknown
  agreementDealsWithTheIdentifiedVestedEstateAsTheSellersRight : Evidence := .unknown

def Agreement.key (a : Agreement) : Key :=
  ⟨EstateKey.of a.estate,a.deed,a.seller,a.buyer,a.subject,a.kind,a.agreedAt.name,a.agreedAt.atTime⟩

def Agreement.bound (a : Agreement) (s : String) : Guard := .all [
  a.estate.death,
  .check "Nachlass, Vertragsparteien, Abschlussereignis und Erbfall sind genau bezeichnet"
    (!a.deed.isEmpty && !a.seller.isEmpty && !a.buyer.isEmpty && a.seller != a.buyer && a.seller != a.estate.decedent &&
      a.buyer != a.estate.decedent && !a.agreedAt.name.isEmpty && !a.opening.name.isEmpty && a.opening.atTime == a.estate.fallAt),
  a.opening.observed a.estate.asOf "Eigenständig belegter Erbfall zum ausgewerteten Nachlass" [s],
  a.agreedAt.observed a.estate.asOf "Abschluss der konkret bezeichneten Vereinbarung" [s],
  strictlyBefore a.opening a.agreedAt s "Der Kauf erfasst eine zuvor im bezeichneten Umfang angefallene Erbschaft",
  a.subject.wholeEstateInterest s,
  fact s "Die Parteien sind sich über diese konkrete Erbschaft im bezeichneten Umfang einig" a.fullAgreementOverExactlyThisExtent]

def Title.inheritedAt (title : Title) (estate : IntestateSuccession.Context) (person : String)
    (subject : SoldInterest) (s : String) : Guard := match title with
  | .inheritedIntestate f =>
    if EstateKey.of f.context != EstateKey.of estate then
      gap s "Ermittelte gesetzliche Erbenstellung ist für genau diesen Erbfall festgestellt"
    else match f.shares,subject.quota with
    | some recipients,some q =>
      let owned := recipients.filter (·.person == person)
      .all [f.context.legal,.check "Der Verkäufer erbt nach der geprüften gesetzlichen Erbfolge mindestens den veräußerten Anteil"
        (!owned.isEmpty && q ≤ IntestateSuccession.shareSum owned)]
    | _,_ => gap s "Gesetzliche Erbposition und veräußerter Umfang sind für diesen Kauf ermittelt"
  | .inheritedByDisposition w clause e => .all [
    .check "Der konkret geltende testamentarische Berufungsgrund ist bezeichnet" (!w.isEmpty && !clause.isEmpty),
    fact s "Die Person hat die beurteilte Erbschaft in mindestens dem übertragenen Umfang tatsächlich geerbt" e]
  | .acquiredUnderEarlierAgreement .. => .bottom
  | .unknown => gap s "Wirkliche Erbenstellung des Verkäufers für den bezeichneten Erbfall ist bestimmt"
  | .disputed => fact s "Eigentliches Erbrecht des Verkäufers im konkret übertragenen Umfang ist streitig" .disputed

def Agreement.vestedInheritance (a : Agreement) (s : String) : Guard :=
  a.title.inheritedAt a.estate a.seller a.subject s

def Agreement.previouslyAcquired (a : Agreement) (s : String) : Guard := match a.title with
  | .acquiredUnderEarlierAgreement act deed e => .all [
    .check "Ein anderer früherer Vertrag und dessen Erwerbsereignis sind bezeichnet" (!deed.isEmpty && deed != a.deed && !act.name.isEmpty),
    act.observed a.estate.asOf "Tatsächlich vollzogener früherer Erwerb der bezeichneten Erbschaft" [s],
    strictlyBefore a.opening act s "Der frühere Vertragserwerb betrifft die bereits zuvor angefallene Erbschaft",
    strictlyBefore act a.agreedAt s "Der belegte frühere Erwerb liegt vor der neuen Abrede",
    fact s "Die unter dem früheren Vertrag erworbene Erbschaft deckt den jetzt veräußerten Gegenstand im geprüften Umfang" e]
  | .unknown => gap s "Ein früherer wirksamer Vertragserwerb der Erbschaft ist festgestellt"
  | .disputed => fact s "Zurechnung und Umfang der aufgrund eines älteren Vertrags erworbenen Erbschaft sind streitig" .disputed
  | _ => .bottom

def Agreement.ordinaryPurchase (a : Agreement) : Guard := .all [a.bound saleSource,
  (match a.title with
   | .acquiredUnderEarlierAgreement .. => .bottom
   | _ => .any [a.vestedInheritance saleSource,fact saleSource
      "Die konkrete Abrede ist ihrem Gegenstand nach der Verkauf der dem Verkäufer zugeschriebenen bereits angefallenen Erbschaft"
        a.agreementDealsWithTheIdentifiedVestedEstateAsTheSellersRight]),
  match a.kind with
  | .sale => .top
  | .gift | .otherContractualAlienation => .bottom
  | .unknown => gap saleSource "Die konkrete Vereinbarung ist rechtlich als entgeltlicher Erbschaftskauf eingeordnet"
  | .disputed => fact saleSource "Art des konkret bezeichneten Erwerbsvertrags ist streitig" .disputed]

structure FormRecord where
  contract : Key
  record : String
  declarationOfSeller : Occurrence
  declarationOfBuyer : Occurrence
  evidence : GermanLegalLean.BGB.Form.Facts
  evidencePreciselyBindsBothDeclarationsAndTheEstateSold : Evidence := .unknown
  deriving Repr

def FormRecord.satisfied (r : FormRecord) (a : Agreement) (s : String) : Guard := .all [
  .check "Die Beurkundung oder das formersetzende Protokoll betrifft beide konkreten Erklärungen über dieselbe Erbschaft"
    (r.contract == a.key && !r.record.isEmpty && !r.declarationOfSeller.name.isEmpty && !r.declarationOfBuyer.name.isEmpty &&
      r.evidence.declarations.isContract),
  r.declarationOfSeller.observed a.agreedAt.atTime "Konkret erfasste Vertragserklärung des Verkäufers" [s],
  r.declarationOfBuyer.observed a.agreedAt.atTime "Konkret erfasste Vertragserklärung des Käufers" [s],
  (let collides (f g : Occurrence) := f.established == .yes && g.established == .yes &&
     f.name == g.name && f.atTime != g.atTime
   if collides r.declarationOfSeller r.declarationOfBuyer || collides r.declarationOfSeller a.agreedAt || collides r.declarationOfBuyer a.agreedAt then
     fact s "Vertragserklärung und Abschluss tragen dieselbe Ereigniskennung mit verschiedenen bestätigten Zeitpunkten" .disputed else .top),
  fact s "Die tatsächliche notarielle Aufnahme oder das Protokoll deckt beide konkret bezeichneten Willenserklärungen und den Vertragsumfang"
    r.evidencePreciselyBindsBothDeclarationsAndTheEstateSold,
  .any [GermanLegalLean.BGB.Form.courtSettlementSubstitution r.evidence,
    fact s "Beide Erklärungen sind gemeinsam notariell beurkundet" r.evidence.jointNotarialRecording,
    .all [GermanLegalLean.BGB.Form.sequentialNotarization r.evidence,
      .check "Getrennte Beurkundung von Antrag und Annahme ist beiden Erklärungszeitpunkten zugeordnet"
        (let f := some r.declarationOfSeller.atTime
         let g := some r.declarationOfBuyer.atTime
         (r.evidence.offerRecordedAt == f && r.evidence.acceptanceRecordedAt == g) ||
          (r.evidence.offerRecordedAt == g && r.evidence.acceptanceRecordedAt == f))]]]

inductive FormProof where
  | recorded (r : FormRecord) | onlyPrivateWriting | unknown | disputed
  deriving Repr

structure Review where
  contract : Agreement
  form : FormProof

def Review.formSatisfied (r : Review) (s : String) : Guard := match r.form with
  | .recorded record => record.satisfied r.contract s
  | .onlyPrivateWriting => .bottom
  | .unknown => gap s "Notarielle Vertragsbeurkundung oder geeigneter gesetzlicher Formersatz für diese Abrede ist nachgewiesen"
  | .disputed => fact s "Beurkundung oder mögliche gesetzliche Formersetzung ist für diese Abrede streitig" .disputed

def Review.valid (r : Review) : Guard := .all [r.contract.ordinaryPurchase,r.formSatisfied saleSource,
  fact saleSource "Sonstige Voraussetzungen des konkret erfassten Verpflichtungsgeschäfts sind für beide Beteiligten festgestellt"
    r.contract.ordinaryLegalRequirementsForBothParties]

def Review.findings (r : Review) : List (Branch String) :=
  let a := r.contract
  let subject := a.deed ++ " · " ++ a.estate.estate ++ " · " ++ a.seller ++ " · " ++ a.buyer
  [emit "2371-this-already-vested-estate-sale-requires-notarial-form" subject
    "Das auf die bereits angefallene Erbschaft gerichtete Verpflichtungsgeschäft erfordert die nach § 2371 vorgeschriebene notarielle Beurkundung."
    saleSource a.ordinaryPurchase (some a.agreedAt.atTime),
   emit "2371-designated-vested-estate-sale-follows-the-notarial-requirement" subject
    "Der konkret bezeichnete Erbschaftskauf ist im ausgewerteten Umfang unter Einhaltung der gesetzlich vorgeschriebenen Form geschlossen."
    saleSource r.valid (some a.agreedAt.atTime),
   emit "2371-seller-held-the-specifically-sold-inheritance-position" subject
    "Das für die bezeichnete Person im geprüften Umfang tatsächlich bestehende Erbrecht ist gesondert festgestellt."
    saleSource (.all [a.bound saleSource,a.vestedInheritance saleSource]) (some a.agreedAt.atTime)]

inductive BenefitKind where
  | legacyLapse (clause : String) (lapseEffectiveForThisLegacy : Evidence)
  | chargeLapse (clause : String) (lapseEffectiveForThisCharge : Evidence)
  | coheirEqualization (coheir legalBasis : String) (theSpecifiedCoheirHasThisEqualizationDuty : Evidence)
  | unrelated | unknown | disputed
  deriving Repr

def BenefitKind.source : BenefitKind → String
  | .coheirEqualization .. => equalizationBenefitSource
  | _ => legacyBenefitSource

structure Benefit where
  contract : Key
  affectedPortion : String
  event : Occurrence
  kind : BenefitKind
  advantageActuallyResultsForTheSoldEstateInThisExtent : Evidence := .unknown
  deriving Repr

def Benefit.withinTransfer (v : Benefit) (a : Agreement)
    (effect : Occurrence := a.agreedAt) (transferorHasSeparateCoheirPosition : Guard := .bottom) : Guard :=
  let s := v.kind.source
  .all [.check "Vertrag und der konkret ausgewertete Vorteil betreffen denselben Nachlassausschnitt"
      (v.contract == a.key && !v.affectedPortion.isEmpty && !v.event.name.isEmpty),
    v.event.observed a.estate.asOf "Rechtlich beurteilter Zeitpunkt des konkret ausgewiesenen Vorteils" [s],
    (if a.opening.name == v.event.name && a.opening.established == .yes && v.event.established == .yes &&
        a.opening.atTime != v.event.atTime then
      fact s "Erbfall und Vorteil sind unter einer Kennung mit verschiedenen bestätigten Zeitpunkten eingetragen" .disputed
     else if a.agreedAt.name == v.event.name && a.agreedAt.established == .yes && v.event.established == .yes &&
        a.agreedAt.atTime != v.event.atTime then
      fact s "Kauf und Entstehen des Vorteils teilen eine Ereigniskennung mit verschiedenen festgestellten Zeitpunkten" .disputed
     else if effect.name == v.event.name && effect.established == .yes && v.event.established == .yes &&
        effect.atTime != v.event.atTime then
       fact s "Vertragswirksamkeit und Vorteil tragen dieselbe Kennung mit verschiedenen festgestellten Zeiten" .disputed
     else .check "Der ausgewertete Vorteil entsteht beim oder nach dem konkret bestätigten Erbfall" (a.estate.fallAt ≤ v.event.atTime)),
    (match v.kind with
     | .legacyLapse clause e => .all [.check "Weggefallene Vermächtnisklausel ist identifiziert" !clause.isEmpty,
         fact s "Das bezeichnete Vermächtnis ist im konkret geprüften Umfang rechtlich weggefallen" e]
     | .chargeLapse clause e => .all [.check "Weggefallene Auflage ist identifiziert" !clause.isEmpty,
         fact s "Genau diese Auflage ist im konkret geprüften Umfang rechtlich weggefallen" e]
     | .coheirEqualization person basis e => .all [
         .check "Die bezeichnete Miterbenperson und der konkrete Grund ihrer Ausgleichungspflicht sind festgestellt"
           (!person.isEmpty && person != a.estate.decedent && !basis.isEmpty),
         if person == a.seller then transferorHasSeparateCoheirPosition else .top,
         fact s "Der konkret bezeichnete Miterbe unterliegt für diese Erbschaft der zugeordneten Ausgleichungspflicht" e]
     | .unknown => gap s "Der Entstehungsgrund des konkret beurteilten Vorteils ist rechtlich eingeordnet"
     | .disputed => fact s "Entstehungsgrund oder Umfang des konkreten Vorteils ist streitig" .disputed
     | .unrelated => .bottom),
    fact s "Der im bezeichneten Umfang tatsächlich anzurechnende Vorteil ergibt sich genau aus diesem Grund für die verkaufte Erbschaft"
      v.advantageActuallyResultsForTheSoldEstateInThisExtent]

def Benefit.forBuyer (v : Benefit) (r : Review) : Guard :=
  .all [r.valid,v.withinTransfer r.contract]

def Benefit.finding (v : Benefit) (r : Review) : Branch String :=
  let a := r.contract
  emit "2372-specified-estate-advantage-belongs-to-buyer" (a.deed ++ " · " ++ a.buyer ++ " · " ++ v.affectedPortion)
    "Der durch den ausgewerteten Wegfall oder die belegte Ausgleichung tatsächlich eingetretene Vorteil steht im bezeichneten Umfang dem Käufer zu."
    v.kind.source (v.forBuyer r) (some (max a.agreedAt.atTime v.event.atTime))

inductive RetainedKind where
  | laterSubsequentSuccession (designation : String) (increasedInheritanceShareActuallyVested : Evidence)
  | laterCoheirLapse (departedCoheir : String) (increasedInheritanceShareActuallyVested : Evidence)
  | advanceLegacy (clause : String) (specificallyGivenAsAdvanceLegacyToSeller : Evidence)
  | familyPapers (areActuallyFamilyPapers : Evidence)
  | familyPictures (areActuallyFamilyPictures : Evidence)
  | other | unknown | disputed
  deriving Repr

def RetainedKind.source : RetainedKind → String
  | .advanceLegacy .. => advanceLegacySource
  | .familyPapers .. | .familyPictures .. => familyItemsSource
  | _ => laterShareSource

inductive Interpretation where
  | noClearCoverageAfterInterpretation | explicitlyIncluded | explicitlyExcluded | unknown | disputed
  deriving Repr

structure Part where
  contract : Key
  assetOrLaterShare : String
  basis : RetainedKind
  occurred : Option Occurrence := none
  interpretation : Interpretation := .unknown
  deriving Repr

def Part.withinTransfer (p : Part) (a : Agreement) (effect : Occurrence := a.agreedAt) : Guard :=
  let s := p.basis.source
  let later := fun e => p.occurred.elim (gap s "Zeitpunkt des konkret zusätzlich angefallenen Erbteils ist bestimmt") (fun t => .all [
    .check "Eigenständig bezeichnetes Ereignis begründet den späteren Erbteil" !t.name.isEmpty,
    t.observed a.estate.asOf "Zusätzlich angefallener Erbteil" [s],
    strictlyBefore effect t s "Der bezeichnete weitere Anteil ist erst nach dem konkret maßgeblichen Vertragsereignis angefallen",
    fact s "Der abgegrenzte weitere Erbteil ist gerade dem Verkäufer tatsächlich angefallen" e])
  .all [.check "Vertrag, konkreter Gegenstand und für § 2373 erheblicher Ausschnitt sind genau zugeordnet"
    (p.contract == a.key && !p.assetOrLaterShare.isEmpty),
    match p.basis with
    | .laterSubsequentSuccession designation e => .all [.check "Konkrete Nacherbfolge ist bezeichnet" !designation.isEmpty,later e]
    | .laterCoheirLapse person e => .all [
      .check "Der konkret weggefallene andere Miterbe ist bezeichnet"
        (!person.isEmpty && person != a.seller && person != a.estate.decedent),later e]
    | .advanceLegacy clause e => .all [.check "Die dem Verkäufer zugewandte konkrete Vorausvermächtnisklausel ist identifiziert" !clause.isEmpty,
      fact s "Genau diese Zuwendung ist rechtlich das Vorausvermächtnis des Verkäufers" e]
    | .familyPapers e => fact s "Die bezeichneten Unterlagen sind nach der rechtlichen Einordnung Familienpapiere" e
    | .familyPictures e => fact s "Die bezeichneten Aufnahmen sind nach der rechtlichen Einordnung Familienbilder" e
    | .other => .bottom
    | .unknown => gap s "Rechtliche Einordnung der gesetzlichen Zweifelsvariante ist festgestellt"
    | .disputed => fact s "Einordnung des Gegenstands oder späteren Anteils ist streitig" .disputed]

def Part.scope (p : Part) (r : Review) : Guard := .all [r.valid,p.withinTransfer r.contract]

def Part.remainingDoubt (p : Part) : Guard :=
  match p.interpretation with
  | .noClearCoverageAfterInterpretation => .top
  | .explicitlyExcluded | .explicitlyIncluded => .bottom
  | .unknown => gap p.basis.source "Der Vertrag ist für den genau bezeichneten Ausschnitt ausgelegt und der verbleibende Zweifel festgestellt"
  | .disputed => fact p.basis.source "Rechtsgeschäftliche Bedeutung der Vereinbarung für diesen Ausschnitt ist streitig" .disputed

def Part.presumptivelyRemains (p : Part) (r : Review) : Guard := .all [p.scope r,p.remainingDoubt]

def Part.finding (p : Part) (r : Review) : Branch String :=
  let a := r.contract
  let time := match p.basis with
    | .laterSubsequentSuccession .. | .laterCoheirLapse .. => p.occurred.map (·.atTime)
    | _ => some a.agreedAt.atTime
  emit "2373-specific-part-is-presumed-not-to-have-been-included-in-the-sale" (a.deed ++ " · " ++ a.seller ++ " · " ++ p.assetOrLaterShare)
    "Für den belegten Auslegungszweifel ist dieser besonders bezeichnete Teil nicht vom konkreten Erbschaftskauf erfasst."
    p.basis.source (p.presumptivelyRemains r) time

namespace Examples

open Std.Internal (mkRat)

def estate : IntestateSuccession.Context := ⟨"Erbschaftskauf E28","Verkauf eines angefallenen Nachlasses",
  "Verstorbene Sofia Kauth","Nachlass Sofia Kauth",69,760,.yes,.yes,.no⟩
def happening (id : String) (t : Tick) : Occurrence := ⟨id,t,.yes⟩
def sale : Agreement := ⟨estate,"Kaufurkunde K38","Erbin Hella Kauth","Käufer Deniz Öztürk",.entireVestedEstate,.sale,
  happening "Konsens über die angefallene Erbschaft" 350,happening "Belegter Erbfall" 69,
  .inheritedByDisposition "Öffentliches Testament K87" "Erbeinsetzung E18" .yes,.yes,.yes,.yes⟩

def record (c : Agreement) : FormRecord := ⟨c.key,"Notarielle Niederschrift KN26",
  happening "Konkret aufgenommene Verkäufererklärung" 320,happening "Konkret aufgenommene Käufererklärung" 335,
  {declarations := .bilateral {} {},jointNotarialRecording := .yes},.yes⟩
def reviewed (a : Agreement) : Review := ⟨a,.recorded (record a)⟩
def base : Review := reviewed sale
private def missing : Review := {base with form := .onlyPrivateWriting}
private def interiorAsset : Review := reviewed {sale with subject := .assetOnly "Einzelner Schreibtisch"}
private def future : Review := reviewed {sale with agreedAt.atTime := 61,subject := .futureExpectedEstate}
private def incorrectlyClaimedTitle : Review := reviewed {sale with title := .inheritedByDisposition "Testament K87" "Erbeinsetzung E18" .no}
private def shareSale : Review := reviewed {sale with subject := .shareInTheEstate (mkRat 1 2)}
private def foreignRecord : Review := {base with form := .recorded (record {sale with deed := "Anderer Kauf"})}
private def assembledProtocol : Review :=
  let proof := { (record sale) with record := "Vollständiges formersetzendes Vergleichsprotokoll",evidence := {
    declarations := .bilateral {} {},jointNotarialRecording := .no,judicialSettlement := .yes,
    declarationsInProtocol := .yes,protocolMeetsZPO := .yes}}
  {base with form := .recorded proof}

private def legacy : Benefit := ⟨sale.key,"Voll belegte Entlastung der verkauften Erbschaft durch Wegfall von L61",
  happening "Wegfall des bezeichneten Vermächtnisses" 390,.legacyLapse "L61" .yes,.yes⟩
private def charge : Benefit := ⟨sale.key,"Voll belegte Entlastung durch Wegfall der Auflage A62",
  happening "Wegfall der Auflage A62" 492,.chargeLapse "A62" .yes,.yes⟩
private def equalization : Benefit := ⟨shareSale.contract.key,"Ausgleichungspflicht der rechtlich geprüften Miterbin",
  happening "Verteilung aus zugeordneter Ausgleichung" 520,.coheirEqualization "Carolin Kauth" "Rechnerisch geprüfte Ausgleichung A18" .yes,.yes⟩
private def otherTransaction : Benefit := {legacy with contract.buyer := "Anderer Erwerber"}

private def subsequent : Part := ⟨sale.key,"Erbteil zusätzlich aus Nacherbfolge",.laterSubsequentSuccession "Nacherbfolge N77" .yes,
  some (happening "Anfall dieses weiteren Erbteils" 530),.noClearCoverageAfterInterpretation⟩
private def lapsedCoheir : Part := ⟨shareSale.contract.key,"Zusätzlicher Anteil infolge Wegfalls einer Miterbin",
  .laterCoheirLapse "Carolin Kauth" .yes,some (happening "Anfall des zusätzlichen Teils nach Wegfall einer Miterbin" 550),.noClearCoverageAfterInterpretation⟩
private def advanceLegacy : Part := ⟨sale.key,"Vorausvermächtnis Schmuckschatulle",.advanceLegacy "Vorausvermächtnis V62" .yes,
  none,.noClearCoverageAfterInterpretation⟩
private def familyPapers : Part := ⟨sale.key,"Familienbriefe F92",.familyPapers .yes,none,.noClearCoverageAfterInterpretation⟩
private def familyPictures : Part := ⟨sale.key,"Aufnahmen vom Familientreffen",.familyPictures .yes,none,.noClearCoverageAfterInterpretation⟩
private def earlierShare : Part := {subsequent with occurred := some (happening "Vor dem Kauf angefallener Anteil" 225)}
private def recordedInclusion : Part := {familyPapers with interpretation := .explicitlyIncluded}
private def unknownTerm : Part := {familyPictures with interpretation := .unknown}

set_option maxHeartbeats 70000000
set_option maxRecDepth 18000

theorem purchase_scope_form_and_actual_title_are_tested_on_the_same_case :
    base.valid.established && missing.valid.established false && assembledProtocol.valid.established &&
    shareSale.valid.established && interiorAsset.valid.established false && future.valid.established false &&
    foreignRecord.valid.established false && incorrectlyClaimedTitle.valid.established &&
    (incorrectlyClaimedTitle.contract.vestedInheritance saleSource).established false := by decide +kernel

theorem buyer_gets_the_advantage_only_in_the_causally_bound_estate_sale :
    (legacy.forBuyer base).established && (charge.forBuyer base).established && (equalization.forBuyer shareSale).established &&
    (otherTransaction.forBuyer base).established false &&
    !( {legacy with advantageActuallyResultsForTheSoldEstateInThisExtent := .unknown}.forBuyer base).established := by decide +kernel

theorem section2373_distinct_default_paths_require_the_specified_contract_and_doubt :
    (subsequent.presumptivelyRemains base).established && (lapsedCoheir.presumptivelyRemains shareSale).established &&
    (advanceLegacy.presumptivelyRemains base).established && (familyPapers.presumptivelyRemains base).established &&
    (familyPictures.presumptivelyRemains base).established && (earlierShare.presumptivelyRemains base).established false &&
    (recordedInclusion.presumptivelyRemains base).established false && !(unknownTerm.presumptivelyRemains base).established := by decide +kernel

private def row (id description : String) (evidence : List (Branch String)) : PackageCase :=
  ⟨"ISAL-" ++ id,description,evidence,some estate.asOf,[],
    ["Vertragsabschluss, tatsächliches Erbrecht, Formerfüllung und die Zuordnung weiterer Vorteile oder Gegenstände werden eigenständig geprüft."]⟩

def cases : List PackageCase := [
  row "NOTARIAL-PURCHASE-OF-VESTED-ESTATE" "Die tatsächliche testamentarische Erbin verkauft die nachweislich angefallene Erbschaft durch konkrete notarielle Vereinbarung." base.findings,
  row "SALE-OF-HALF-INTEREST-IN-WHOLE-ESTATE" "Die Verkäuferin veräußert einen Teil des bereits angefallenen Nachlasses als ganzen rechnerischen Erbanteil." shareSale.findings,
  row "PRIVATE-CONTRACT-LACKS-THE-FORM" "Über die konkret angefallene Erbschaft gibt es lediglich eine privatschriftliche Abrede." missing.findings,
  row "IDENTIFIED-JUDICIAL-SUBSTITUTE" "Gerichtlicher Vergleich und formgerechtes Protokoll dokumentieren die genau zugeordnete Abrede." assembledProtocol.findings,
  row "NOTARIAL-RECORD-OTHER-SALE" "Die tatsächlich aufgenommene Urkunde betrifft einen anderen Vertrag." foreignRecord.findings,
  row "SINGLE-ASSET-PURCHASE" "Die Parteien erwerben einen einzelnen Schreibtisch aus dem Nachlass. Gegenstand der Abrede ist das einzelne Inventarstück." interiorAsset.findings,
  row "FUTURE-ESTATE" "Die Abrede wird vor dem tatsächlichen Erbfall über die erst erwartete Erbschaft getroffen." future.findings,
  row "APPEARANCE-OF-TITLE-DOES-NOT-PROVE-ACTUAL-TITLE" "Die Form und der Inhalt der Verkaufsabrede sind geprüft. Das von der Verkäuferin vorgebrachte Erbrecht ist materiell ausdrücklich widerlegt." incorrectlyClaimedTitle.findings,
  row "ADVANTAGE-FROM-LEGACY-LAPSE" "Das bezeichnete Vermächtnis entfällt. Der konkret verbuchte Vorteil entlastet genau den verkauften Nachlass." [legacy.finding base],
  row "ADVANTAGE-FROM-CHARGE-LAPSE" "Die bezeichnete Auflage entfällt und entlastet den konkret verkauften Nachlass." [charge.finding base],
  row "ADVANTAGE-FROM-COHEIRS-EQUALIZATION-DUTY" "Aus der konkret belegten Ausgleichungspflicht einer Miterbin ergibt sich im bezeichneten Verkauf des hälftigen Anteils ein Vorteil." [equalization.finding shareSale],
  row "ADVANTAGE-BELONGS-TO-DIFFERENT-SALE" "Der tatsächlich belegte Vorteil ist auf einen anderen Käufer gebucht." [otherTransaction.finding base],
  row "ADDITIONAL-SHARE-AFTER-SUCCESSIVE-INHERITANCE" "Der Verkäuferin fällt nach dem Erwerbsvertrag ein weiterer Anteil aus einer bestimmten Nacherbfolge an. In der Auslegung besteht ein konkret belegter Zweifel." [subsequent.finding base],
  row "ADDITIONAL-SHARE-AFTER-COHEIR-LAPSES" "Nach dem Kauf des halben Erbteils erhöht sich der rechtlich festgestellte Anteil der Verkäuferin durch den konkreten Wegfall einer anderen Miterbin." [lapsedCoheir.finding shareSale],
  row "DIFFERENT-SHARE-VESTED-BEFORE-SALE" "Der zusätzliche tatsächlich belegte Anteil war der Verkäuferin bereits vor dem Erbschaftskauf angefallen." [earlierShare.finding base],
  row "SELLERS-ADVANCE-LEGACY" "Die Verkäuferin ist mit dem genau bezeichneten Vorausvermächtnis bedacht. Die Auslegung des Kaufvertrags lässt die Einbeziehung offen." [advanceLegacy.finding base],
  row "FAMILY-PAPERS-AND-PICTURES" "Der im konkreten Vertrag verbleibende Zweifel erfasst rechtlich eingeordnete Familienbriefe und Familienaufnahmen." [familyPapers.finding base,familyPictures.finding base],
  row "FAMILY-ITEM-EXPRESSLY-INCLUDED" "Die Parteien haben genau diese Familienunterlagen ausdrücklich in den Kauf einbezogen." [recordedInclusion.finding base],
  row "INTERPRETATION-OF-FAMILY-ITEM-COVERAGE-UNASSESSED" "Die Gegenstände sind als Familienbilder eingeordnet. Die vertragliche Einbeziehung ist noch nicht ausgelegt." [unknownTerm.finding base]]

end Examples

def package : Package := ⟨"inheritance-sale-agreement","Erbschaftskauf, Vorteile und vom Kauf erfasste Teile",Examples.cases⟩

end GermanLegalLean.BGB.InheritanceSaleAgreement
