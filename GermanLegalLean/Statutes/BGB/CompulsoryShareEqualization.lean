import GermanLegalLean.Statutes.BGB.CompulsoryShareCredit
import GermanLegalLean.Statutes.BGB.EstateEqualization

namespace GermanLegalLean.BGB.CompulsoryShareEqualization

open Std.Internal (Rat mkRat)
open CompulsoryShareBasics (EligibleClaimant LiableHeir ClaimKey fact gap emit positiveDifference)
open CompulsoryShareAssessment (EstateInventory CalculationInventory)
open EstateEqualization (Amount ParticipantPool)
open EstateEqualization.Valuation (Entry)

abbrev equalizationSource := "bgb.2316.1.1.compulsory-share-uses-hypothetically-equalized-statutory-distribution"
abbrev waiverSource := "bgb.2316.1.2.descendant-excluded-by-inheritance-waiver-is-left-out"
abbrev surplusSource := "bgb.2316.2.1.equalized-compulsory-share-can-exceed-retained-inheritance-even-at-statutory-half"
abbrev advancementSource := "bgb.2316.3.1.qualifying-advancement-cannot-be-excluded-to-the-compulsory-claimants-detriment"
abbrev overlapSource := "bgb.2316.4.1.the-same-credited-equalized-transfer-is-credited-at-half-value"

inductive Plan where
  | gifts (calculation : EstateEqualization.Valuation.Facts)
  | services (calculation : EstateEqualization.Services.ServiceLedger)
  | combined (gifts : EstateEqualization.Valuation.Facts) (services : EstateEqualization.Services.ServiceLedger)
      (forClaimant : ClaimKey) (netResult : Rat) (reviewedJointComputationForThisClaim : Evidence)
  deriving Repr

def Plan.pool : Plan → ParticipantPool
  | .gifts f => f.pool
  | .services f => f.pool
  | .combined f .. => f.pool

def Plan.entries : Plan → List Entry
  | .gifts f | .combined f .. => f.gifts
  | .services _ => []

private def calculated (v : Amount) : Option Rat :=
  if v.denominator == 0 then none else some (mkRat (Int.ofNat v.numerator) v.denominator)

private def inNetPool (p : ParticipantPool) (amount : Rat) : Guard :=
  match (p.amount [equalizationSource]).bind calculated with
  | none => gap equalizationSource "Der verfügbare Gesamtwert der gemeinsamen Teilungsgruppe ist beziffert"
  | some upper =>
    if 0 ≤ amount && amount ≤ upper then .top
    else fact equalizationSource
      "Die behauptete Einzelzuteilung ist mit dem verfügbaren Nettovermögen der konkreten Teilungsgruppe unvereinbar" .disputed

def Plan.existingComponent : Plan → Guard
  | .gifts f => .all [f.checked,.check "Die Ausgleichung enthält eine konkrete tatsächlich eingerechnete Zuwendung" !f.gifts.isEmpty]
  | .services f => .all [f.checked,.check "Die Ausgleichung enthält einen konkreten tatsächlich eingerechneten Leistungsausschnitt" !f.assessments.isEmpty]
  | .combined g s _ amount reviewed => .all [
      g.checked,s.checked,.check "Beide Berechnungswege beziehen sich auf dieselbe zugeordnete Recheneinheit und Gesamtgruppe"
        (g.pool.matter.context.id == s.pool.matter.context.id && g.pool.matter.context.estate == s.pool.matter.context.estate &&
          g.pool.matter.context.fallAt == s.pool.matter.context.fallAt && g.pool.matter.context.asOf == s.pool.matter.context.asOf &&
          g.pool.matter.scope == s.pool.matter.scope && g.pool.netEstate == s.pool.netEstate &&
          g.pool.totalShare == s.pool.totalShare &&
          g.pool.people.map (fun p => (p.name,p.share)) == s.pool.people.map (fun p => (p.name,p.share)) &&
          !g.gifts.isEmpty && !s.assessments.isEmpty),inNetPool g.pool amount,
      fact equalizationSource "Die gemeinsam eingreifenden Zuwendungs- und Leistungsausgleichungen sind für diesen Ausschnitt rechtlich gemeinsam berechnet"
        reviewed]

def Plan.distributionTo (p : Plan) (a : EligibleClaimant) : Option Rat :=
  match p with
  | .gifts f => do
      let c ← f.compute
      if c.removals.any (·.person == a.beneficiary.id) then some 0 else
        (c.payouts.find? (·.person == a.beneficiary.id)).bind (fun item => calculated item.receives)
  | .services f => do
      let (_,c) ← f.distribution
      (c.find? (·.person == a.beneficiary.id)).bind (fun item => calculated item.total)
  | .combined g _ claim amount reviewed =>
    if claim == a.key && (inNetPool g.pool amount).established && reviewed == .yes then some amount else none

structure ExcludedAdvancement where
  claim : ClaimKey
  evidence : EstatePartition.Advancement.Facts
  chargedPerson : String
  deriving Repr

structure Review where
  claimant : EligibleClaimant
  inventory : EstateInventory
  participants : CalculationInventory
  plan : Plan
  valuationAtFall : Tick
  computationCurrency : String
  thisLedgerRepresentsTheExactStatutoryHypothesis : Evidence := .unknown
  ledgerUsesTheSameValuationUnitAndTime : Evidence := .unknown
  testatorsExclusion : Option ExcludedAdvancement := none
  deriving Repr

private def Review.statutorySharesAgree (r : Review) : Guard :=
  match {r.participants.proposedLegalFamily with context.intestacyApplies := .yes}.shares with
  | none => gap equalizationSource "Die gesetzlichen Erbteile sind für dieselbe hypothetische Familie bestimmt"
  | some shares =>
    let descendants := shares.filter (fun s => !s.stem.isEmpty)
    let heirs := (descendants.map (·.person)).eraseDups
    let members := r.plan.pool.people
    let names := members.map (·.name)
    if !(heirs.all names.contains && names.all heirs.contains) then
      fact equalizationSource "Die Ausgleichungsrechnung weicht von den vollständig ermittelten gesetzlichen Abkömmlingspositionen ab" .disputed
    else .all (members.map fun p =>
        let actual := (descendants.filter (·.person == p.name)).foldl
          (fun quota item => quota + item.quota) (0 : Rat)
        if actual == mkRat (Int.ofNat p.share.numerator) p.share.denominator then .top
        else fact equalizationSource
          (s!"Die Ausgleichungsquote für {p.name} widerspricht ihrem ermittelten gesetzlichen Erbteil") .disputed)

def Review.context (r : Review) : Guard :=
  let pool := r.plan.pool
  let c := pool.matter.context
  let a := r.claimant
  .all [a.eligible,r.inventory.complete,
    (match a.relation with
     | .descendant _ proof => fact equalizationSource "Der konkret erfasste Pflichtteilsberechtigte ist Abkömmling des Erblassers" proof
     | .unknown => gap equalizationSource "Abkömmlingseigenschaft ist geprüft"
     | .disputed => fact equalizationSource "Abkömmlingseigenschaft des Anspruchstellers ist streitig" .disputed
     | _ => .bottom),
    .check "Bewertung, Verteilungsrechnung und konkret erfasster Berechtigter gehören zum selben Erbfall, Wertstichtag und derselben Währung"
      (r.inventory.claimant.key == a.key && r.participants.claimant.key == a.key &&
        c.id == a.estate.id && c.decedent == a.estate.decedent && c.estate == a.estate.estate &&
        c.fallAt == a.estate.fallAt && c.asOf == a.estate.asOf && r.valuationAtFall == c.fallAt &&
        r.computationCurrency == r.inventory.currency && !r.computationCurrency.isEmpty &&
        pool.people.any (·.name == a.beneficiary.id)),
    match r.inventory.netAtDeath with
    | some base => if base < 0 then gap equalizationSource "Eine Ausgleichungsrechnung für einen negativen Nettobestand ist gesondert ermittelt"
      else .check "Der Ausgleichungspool verwendet genau den zum Erbfall geprüften Nettoansatz" (pool.netEstate == some base.toNat)
    | none => gap equalizationSource "Ein bezifferter Nachlassbestand zur Ausgleichungsrechnung ist ermittelt",
    r.participants.certified,r.statutorySharesAgree,
    .check "Die Ausgleichungsgruppe enthält nur konkret für die gesetzliche Berechnung zugelassene Angehörige"
      (pool.people.all (fun p => r.participants.participants.contains p.name)),
    fact equalizationSource "Die Verteilung betrifft die konkret geprüfte hypothetische gesetzliche Erbfolge der mehreren Abkömmlinge"
      r.thisLedgerRepresentsTheExactStatutoryHypothesis,
    fact equalizationSource "Sämtliche ausgleichungsbezogenen Beträge verwenden genau den rechtlich geprüften Wertmaßstab und dieselbe Währung"
      r.ledgerUsesTheSameValuationUnitAndTime]

private def Review.reckon (r : Review) (p : Plan) : Option Rat :=
  if !r.context.established then none else (p.distributionTo r.claimant).map (· * mkRat 1 2)

def ExcludedAdvancement.matches (x : ExcludedAdvancement) (e : Entry) (r : Review) : Guard :=
  let c := x.evidence.matter.context
  let a := r.claimant
  .all [x.evidence.scope,x.evidence.typeMatches (· == .advancement) [advancementSource],
    x.evidence.direction .excludeEqualization [advancementSource],
    .check "Gerade dieselbe Ausstattung und ihr Wertansatz sind im ausgewerteten Verteilungsbestand enthalten"
      (x.claim == a.key && c.id == a.estate.id && c.estate == a.estate.estate && c.decedent == a.estate.decedent &&
        c.fallAt == a.estate.fallAt && c.asOf == a.estate.asOf &&
        x.evidence.gift == e.gift.id && x.evidence.recipient == e.gift.recipient && x.evidence.grantor == e.gift.decedent &&
        x.evidence.actuallyGranted.time == e.gift.granted.time && e.chargedTo == x.chargedPerson &&
        !e.chargedTo.isEmpty)]

def ExcludedAdvancement.comparison (x : ExcludedAdvancement) (r : Review) : Option (Rat × Rat × Plan) := do
  let .gifts ledger := r.plan | none
  let [entry] := ledger.gifts.filter (·.gift.id == x.evidence.gift) | none
  if !(r.plan.existingComponent).established || !(x.matches entry r).established then none else
    let adjusted : Plan := .gifts {ledger with gifts := ledger.gifts.filter (·.gift.id != entry.gift.id)}
    let included ← r.reckon r.plan
    let excluded ← r.reckon adjusted
    pure (included,excluded,adjusted)

def ExcludedAdvancement.adverseEffect (x : ExcludedAdvancement) (r : Review) : Guard := .all [r.context,
  match x.comparison r with
  | some (included,excluded,_) =>
    .check "Bei genau diesem Pflichtteil führt die Ausklammerung dieser Ausstattung zu einem geringeren Wert" (excluded < included)
  | none =>
    .all [
      match r.plan.entries.filter (·.gift.id == x.evidence.gift) with
      | [entry] => x.matches entry r
      | _ => gap advancementSource "Genau die betreffende Ausstattung ist der Vergleichsrechnung eindeutig zugeordnet",
      gap advancementSource "Konkrete Ausstattung, wirksame Ausschlussbestimmung und beide vergleichbaren Beträge sind im selben Verteilungsbestand festgestellt"]]

def Review.selectedPlan (r : Review) : Option Plan :=
  match r.testatorsExclusion with
  | none => if r.plan.existingComponent.established then some r.plan else none
  | some x => (x.comparison r).map (fun (included,excluded,adjusted) => if excluded < included then r.plan else adjusted)

def Review.grossCompulsoryShare (r : Review) : Option Rat :=
  r.selectedPlan.bind (r.reckon ·)

def Review.amountFindingGuard (r : Review) : Guard := .all [r.context,r.plan.existingComponent,
  if r.grossCompulsoryShare.isSome then .top else
    gap equalizationSource "Der maßgebliche Pflichtteilswert ist nach Prüfung konkreter Ausschlussbestimmungen beziffert"]

def Review.usesAnActualEqualizedPosition (r : Review) : Guard :=
  match r.selectedPlan with
  | none => gap surplusSource "Ausgleichungsbestand ist unter Berücksichtigung der konkreten Ausschlussbestimmung festgestellt"
  | some actual => actual.existingComponent

structure WaivedDescendant where
  candidate : CompulsoryShareAssessment.Candidate
  descendantOfThisDecedent : Evidence := .unknown
  deriving Repr

def Review.waiverOut (r : Review) (w : WaivedDescendant) : Guard :=
  .all [r.context,w.candidate.waiverApplies r.claimant,
    fact waiverSource "Der vom gesetzlichen Erbrecht ausgeschlossene Kandidat ist Abkömmling dieses Erblassers"
      w.descendantOfThisDecedent,
    .check "Wirksam ausgeschlossene Person erscheint in dieser tatsächlichen Ausgleichungsrechnung nicht"
      (!r.plan.pool.people.any (·.name == w.candidate.person))]

def Review.overlap (r : Review) (credit : CompulsoryShareCredit.Review) : Guard :=
  .all [r.amountFindingGuard,credit.valuation,
    .check "Anrechnung und Ausgleichung betreffen denselben Anspruchsteller, historischen Bezug und dieselbe Währung"
      (credit.claimant.key == r.claimant.key && credit.appraisal.currency == r.computationCurrency),
    match (r.selectedPlan.toList.flatMap Plan.entries).filter (·.gift.id == credit.transfer.gift) with
    | [item] => .check "Genau die angerechnete Zuwendung und ihr historischer Wert sind bereits im konkreten Ausgleich enthalten"
        (item.gift.decedent == credit.transfer.donor && item.gift.recipient == credit.transfer.firstRecipient &&
          item.gift.granted.time == some credit.transfer.conferred.atTime && item.valueAt == some credit.appraisal.valuedAt &&
          item.value == some credit.appraisal.amount && item.chargedTo == r.claimant.beneficiary.id)
    | [] => if r.selectedPlan.isNone then gap overlapSource "Maßgeblicher Ausgleichungsbestand für dieselbe Zuwendung ist bestimmt" else .bottom
    | _ => fact overlapSource "Die angerechnete Zuwendung ist im tatsächlich ausgewerteten Verteilungsbestand mehrfach bezeichnet" .disputed]

def Review.halfCredit (r : Review) (credit : CompulsoryShareCredit.Review) : Option Rat :=
  if (r.overlap credit).established then some (mkRat (Int.ofNat credit.appraisal.amount) 2) else none

def Review.remainingAfterOverlap (r : Review) (credit : CompulsoryShareCredit.Review) : Option Rat := do
  let gross ← r.grossCompulsoryShare
  let half ← r.halfCredit credit
  pure (positiveDifference gross half)

inductive CreditTreatment where
  | noneAfterReview (allApplicableCreditsRuledOut : Evidence)
  | soleOverlap (credit : CompulsoryShareCredit.Review) (soleApplicableCredit : Evidence)
  | unknown | disputed
  deriving Repr

structure RetainedHeirship where
  claim : ClaimKey
  actualInheritance : String
  sameCurrency : String
  forFallAt : Tick
  actualValueAndLegalRetention : Evidence := .unknown
  inheritedValue : Rat
  credits : CreditTreatment := .unknown
  deriving Repr

private def sameCredit (a b : CompulsoryShareCredit.Review) : Bool :=
  a.claimant.key == b.claimant.key && a.transfer.gift == b.transfer.gift && a.transfer.conferred.name == b.transfer.conferred.name &&
    a.transfer.conferred.atTime == b.transfer.conferred.atTime && a.appraisal.currency == b.appraisal.currency &&
    a.appraisal.amount == b.appraisal.amount

def RetainedHeirship.settledCredits (s : RetainedHeirship) (r : Review)
    (alsoFiled : Option CompulsoryShareCredit.Review := none) : Guard :=
  let separate := alsoFiled.filter (fun credit => credit.claimant.key == r.claimant.key && credit.valuation.established)
  match s.credits with
  | .noneAfterReview .yes =>
    if separate.isSome then
      fact surplusSource "Zu derselben angeblich anrechnungsfreien Forderung liegt eine wirksame Anrechnung vor" .disputed
    else .top
  | .soleOverlap credit complete =>
    if separate.any (fun next => !(sameCredit credit next)) then
      fact surplusSource "Zur selben angeblich abschließend geprüften Forderung sind widersprechende Anrechnungsakten vorhanden" .disputed
    else .all [r.overlap credit,
      fact surplusSource "Alle wirksamen Anrechnungen auf den verglichenen Pflichtteilsanspruch sind geprüft" complete]
  | .noneAfterReview .disputed | .disputed =>
    fact surplusSource "Die wirksame Anrechnung auf den für den Mehrbetrag maßgeblichen Pflichtteil ist streitig" .disputed
  | .noneAfterReview _ | .unknown =>
    gap surplusSource "Der konkret für den Mehrbetrag maßgebliche Pflichtteil ist mit seinen etwaigen Anrechnungen vollständig ermittelt"

def RetainedHeirship.compares (s : RetainedHeirship) (r : Review) (h : LiableHeir)
    (alsoFiled : Option CompulsoryShareCredit.Review := none) : Guard :=
  .all [r.amountFindingGuard,r.usesAnActualEqualizedPosition,h.isOtherHeir r.claimant surplusSource,s.settledCredits r alsoFiled,
    .check "Wert des tatsächlich hinterlassenen Erbteils ist für genau dieselbe Person, Währung und Bewertung bezeichnet"
      (s.claim == r.claimant.key && !s.actualInheritance.isEmpty && s.sameCurrency == r.computationCurrency &&
        s.forFallAt == r.valuationAtFall && 0 ≤ s.inheritedValue),
    fact surplusSource "Der Pflichtteilsberechtigte ist zugleich Erbe geworden und behält den konkret bewerteten Erbteil"
      s.actualValueAndLegalRetention]

def RetainedHeirship.additional (s : RetainedHeirship) (r : Review) (h : LiableHeir)
    (alsoFiled : Option CompulsoryShareCredit.Review := none) : Option Rat := do
  if !(s.compares r h alsoFiled).established then none else
    let due ← match s.credits with
      | .noneAfterReview .yes => r.grossCompulsoryShare
      | .soleOverlap credit .yes => r.remainingAfterOverlap credit
      | _ => none
    pure (positiveDifference due s.inheritedValue)

def RetainedHeirship.moreOwed (s : RetainedHeirship) (r : Review) (h : LiableHeir)
    (alsoFiled : Option CompulsoryShareCredit.Review := none) : Guard :=
  .all [s.compares r h alsoFiled,
    match s.additional r h alsoFiled with
    | some amount => .check "Der ausgleichungsbezogene Pflichtteil übersteigt den konkret hinterlassenen Erbteilswert" (0 < amount)
    | none => gap surplusSource "Der Mehrbetrag in dieser Pflichtteilsberechnung ist beziffert"]

def Review.findings (r : Review) (waiver : Option WaivedDescendant := none)
    (retained : Option RetainedHeirship := none) (otherHeir : Option LiableHeir := none)
    (advancement : Option ExcludedAdvancement := none) (credit : Option CompulsoryShareCredit.Review := none) : List (Branch String) :=
  let r := match advancement with
    | some x => {r with testatorsExclusion := some x}
    | none => r
  let subject := r.claimant.subject
  let t := some r.claimant.estate.fallAt
  let debt := retained.bind (fun s => otherHeir.bind (fun h => s.additional r h credit))
  [emit "2316-compulsory-share-is-half-of-the-hypothetical-equalized-value" subject
    (r.grossCompulsoryShare.elim "Die rechtlich einschlägige hypothetische Zuteilung bestimmt den Pflichtteilswert."
      (fun value => s!"Der im geprüften Verteilungsbestand maßgebliche Pflichtteilswert beträgt {value} kleinere Währungseinheiten ({r.computationCurrency})."))
    equalizationSource r.amountFindingGuard t,
   emit "2316-descendant-with-effective-inheritance-waiver-does-not-enter-the-equalization" subject
    "Der aufgrund wirksamen gesetzlichen Erbverzichts ausgeschlossene Abkömmling wird in dieser Ausgleichungsberechnung nicht berücksichtigt."
    waiverSource (waiver.elim (gap waiverSource "Die konkret ausgeschlossene Person und der wirksame Verzicht sind bezeichnet") (r.waiverOut ·)) t,
   emit "2316-retained-heir-can-demand-the-value-deficit-from-the-specific-coheir" subject
    (debt.elim "Ein positiver Mehrbetrag aus dem für die Ausgleichung maßgeblichen Pflichtteil kann gegen den konkret bezeichneten Miterben verlangt werden."
      (fun value => s!"Der Pflichtteilsmehrbetrag gegenüber dem Miterben beträgt {value} kleinere Währungseinheiten ({r.computationCurrency})."))
    surplusSource (match retained,otherHeir with
      | some s,some h => s.moreOwed r h credit
      | _,_ => gap surplusSource "Die tatsächliche Erbenstellung, der hinterlassene Erbteilswert und der Miterbe sind geprüft") t,
   emit "2316-advancement-cannot-be-left-out-to-the-compulsory-claimants-detriment" subject
    "Die konkret zum Nachteil des Pflichtteilsberechtigten ausgeklammerte Ausstattung bleibt in dieser Berechnung zu berücksichtigen."
    advancementSource (r.testatorsExclusion.elim (gap advancementSource "Ausstattung, ihre Ausschlussbestimmung und die konkrete Benachteiligung sind festgestellt")
      (·.adverseEffect r)) t,
   emit "2316-identical-credit-for-already-equalized-transfer-is-limited-to-half" subject
    ((credit.bind (r.remainingAfterOverlap ·)).elim "Die exakt nachgewiesene zugleich angerechnete Zuwendung kommt im Pflichtteil nur mit ihrem hälftigen Wert zur Anrechnung."
      (fun value => s!"Nach hälftiger Anrechnung derselben Zuwendung verbleiben {value} kleinere Währungseinheiten ({r.computationCurrency})."))
    overlapSource (credit.elim (gap overlapSource "Die zugleich bei der Ausgleichung tatsächlich verarbeitete und gesondert angerechnete Zuwendung ist zugeordnet")
      (r.overlap ·)) t]

namespace Examples

open CompulsoryShareBasics (estateKey)
open CompulsoryShareBasics.Examples (anna probate heir living)
open CompulsoryShareAssessment (Candidate ValuedPosition)

private def person := anna.beneficiary.id
private def coheir := heir.person
private def waivedPerson := "Dora Alt"
private def hypothetic : EstateInterimAdministration.Estate :=
  ⟨probate.id,"Hypothetische gesetzliche Auseinandersetzung",probate.decedent,probate.estate,160,400,.yes,.yes⟩
private def member (id : String) : EstateCommunity.Member := ⟨id,.yes,160,400,.yes,.no,some ⟨1,2⟩,.yes⟩
private def community : EstateCommunity.Community := ⟨hypothetic,[member person,member coheir],.yes,.yes,
  .undividedThrough 400 .yes⟩
private def matter : EstatePartition.Matter := ⟨community,.entireEstate,person,.yes,.yes⟩
private def pool : ParticipantPool :=
  ⟨matter,[⟨person,⟨1,2⟩,.yes,.yes⟩,⟨coheir,⟨1,2⟩,.yes,.yes⟩],some 1300000,.yes,.yes,.yes⟩
private def family : IntestateSuccession.Family := {
  people := [anna.beneficiary,living coheir,living waivedPerson]
  legalRelationshipsReviewed := .yes
  descendants := ⟨[.line person .yes .yes [],.line coheir .yes .yes []],.yes⟩
  parents := {noEligibleSecondOrder := .yes}
  grandparents := {noEligibleThirdOrder := .yes,noLivingGrandparent := .yes} }
private def candidate (id : String) : Candidate :=
  ⟨estateKey probate,id,.yes,.unaffected .yes,.noneAfterReview .yes⟩
private def waiver : WaivedDescendant := ⟨{
  candidate waivedPerson with
  waiver := .proven ⟨estateKey probate,waivedPerson,"Vertrag V23 über volles Erbrecht",⟨"Erbverzicht V23",145,.yes⟩,.yes⟩
},.yes⟩
private def participants : CalculationInventory :=
  ⟨anna,[candidate person,candidate coheir,waiver.candidate],.yes,⟨probate,family,none,.yes,[],[]⟩⟩
private def bank : ValuedPosition :=
  ⟨estateKey probate,"Bankkonto aus dem Nachlass",160,"EUR",1300000,.yes,.appraised .yes⟩
private def inventory : EstateInventory := ⟨anna,"EUR",[⟨bank,.otherwiseEstablished .no⟩],[],.yes⟩
private def toCoheir : Entry :=
  ⟨⟨"Ausstattung B3",probate.decedent,coheir,.at 111,.yes⟩,coheir,some 111,some 500000,.yes,.yes⟩
private def toClaimant : Entry :=
  ⟨⟨"Zuwendung A3",probate.decedent,person,.at 115,.yes⟩,person,some 115,some 300000,.yes,.yes⟩
private def giftPlan (e : Entry) : Plan := .gifts ⟨pool,[e],.yes⟩
private def giftReview : Review := ⟨anna,inventory,participants,giftPlan toCoheir,160,"EUR",.yes,.yes,none⟩
private def ownReview : Review := {giftReview with plan := giftPlan toClaimant}
private def kept : RetainedHeirship := ⟨anna.key,"Erbteil aus Testament T12","EUR",160,.yes,350000,.noneAfterReview .yes⟩
private def advancement : ExcludedAdvancement := ⟨anna.key,{
  matter
  gift := toCoheir.gift.id
  grantor := probate.decedent
  recipient := coheir
  actuallyGranted := .at 111
  legallyQualifiedKind := .advancement
  recipientStatutoryDescendantHeir := .yes
  applicantStatutoryDescendantHeir := .yes
  exactTransferAndBasic2050Scope := .yes
  directionHistory := ⟨[⟨.excludeEqualization,.at 110,.yes⟩],some 111,.yes⟩
},coheir⟩
private def ownAdvancement : Entry := {toClaimant with value := some 500000}
private def ownExclusion : ExcludedAdvancement := {
  advancement with
  evidence.matter.applicant := coheir
  evidence.gift := ownAdvancement.gift.id
  evidence.recipient := person
  evidence.actuallyGranted := .at 115
  chargedPerson := person }
private def alternative : Review := {giftReview with plan := giftPlan ownAdvancement}
private def exclusionTakesEffect : Review := {alternative with testatorsExclusion := some ownExclusion}

private def care : EstateEqualization.Services.Facts := {
  matter, person, performanceId := "Pflegetätigkeit Januar bis November", forDecedent := probate.decedent
  performanceBegins := .at 30
  performanceEnds := .at 153
  constitutedThisPerformance := .yes
  kind := .care
  qualifiesAsLongTerm := .yes
  cohortBasis := .statutory .yes
  appropriateCompensationGiven := .no
  appropriateCompensationAgreed := .no
  sameExtentClaimOnAnotherGround := .no }
private def serviceReview : Review :=
  { giftReview with plan := .services ⟨pool,[⟨care,some 400000,.yes,.yes,[person,coheir],.yes⟩],.yes⟩ }
private def additionalChild : CalculationInventory := {
  participants with
  entries := [candidate person,candidate coheir,candidate waivedPerson]
  proposedLegalFamily.family.descendants.roots :=
    [.line person .yes .yes [],.line coheir .yes .yes [],.line waivedPerson .yes .yes []] }
private def combinedReview (value : Rat) : Review := {
  giftReview with
  plan := .combined ⟨pool,[toCoheir],.yes⟩ ⟨pool,[⟨care,some 400000,.yes,.yes,[person,coheir],.yes⟩],.yes⟩
    anna.key value .yes }

private def credit : CompulsoryShareCredit.Review :=
  let transfer : CompulsoryShareCredit.Transfer :=
    ⟨estateKey probate,toClaimant.gift.id,"Vertrag Z12",probate.decedent,person,"Konkreter Ausstattungsbetrag",
      ⟨"Übergang Z12",115,.yes⟩,⟨"Anrechnungsanordnung Z11",110,.yes⟩,.yes,.compulsoryShare .yes,.yes⟩
  ⟨anna,transfer,⟨estateKey probate,toClaimant.gift.id,transfer.benefit,transfer.conferred.name,115,300000,"EUR",.yes⟩,
    none,.no⟩
private def sameLabelOtherTransfer : CompulsoryShareCredit.Review := {
  credit with
  transfer.conferred := ⟨"Andere Übertragung unter derselben Ziffer",120,.yes⟩
  appraisal.conferred := "Andere Übertragung unter derselben Ziffer"
  appraisal.valuedAt := 120 }

private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

set_option maxHeartbeats 54000000
set_option maxRecDepth 16000

theorem equalized_gifts_and_care_awards_are_executed_from_the_original_statutory_value :
    giftReview.grossCompulsoryShare == some 450000 &&
    serviceReview.grossCompulsoryShare == some 425000 &&
    ({giftReview with computationCurrency := "CHF"}.grossCompulsoryShare).isNone &&
    openGuard ({giftReview with thisLedgerRepresentsTheExactStatutoryHypothesis := .unknown}.amountFindingGuard) := by decide

theorem the_ledgers_fit_every_proven_statutory_descendant_and_do_not_overdraw_the_distribution :
    ({giftReview with participants := additionalChild}.grossCompulsoryShare).isNone &&
    disputed ({giftReview with participants := additionalChild}.context) &&
    (combinedReview 700000).grossCompulsoryShare == some 350000 &&
    (combinedReview 3200000).grossCompulsoryShare.isNone := by decide

theorem actual_retained_share_above_the_ordinary_half_can_leave_an_equalization_deficit :
    giftReview.grossCompulsoryShare == some 450000 &&
    CompulsoryShareBasics.Examples.q.statutoryQuota anna == some (mkRat 1 2) &&
    325000 < kept.inheritedValue && (kept.moreOwed giftReview heir).established &&
    kept.additional giftReview heir == some 100000 &&
    ({kept with inheritedValue := 450000}.moreOwed giftReview heir).established false &&
    (giftReview.waiverOut waiver).established && (giftReview.waiverOut {waiver with descendantOfThisDecedent := .no}).established false &&
    openGuard (giftReview.waiverOut {waiver with candidate.waiver := .noneAfterReview .yes}) = false := by decide

theorem only_an_actual_advancement_and_actual_deficit_bar_the_concrete_exclusion :
    (advancement.adverseEffect giftReview).established &&
    ({advancement with evidence.legallyQualifiedKind := .otherGift}.adverseEffect giftReview).established false &&
    openGuard ({advancement with evidence.legallyQualifiedKind := .unknown}.adverseEffect giftReview) := by decide

theorem a_confirmed_permitted_exclusion_changes_the_actual_calculation_while_a_detrimental_exclusion_does_not :
    alternative.grossCompulsoryShare == some 200000 &&
    (ownExclusion.adverseEffect exclusionTakesEffect).established false &&
    exclusionTakesEffect.grossCompulsoryShare == some 325000 &&
    (kept.moreOwed exclusionTakesEffect heir).established false &&
    ({giftReview with testatorsExclusion := some advancement}.grossCompulsoryShare) == some 450000 &&
    ({alternative with testatorsExclusion := some {ownExclusion with evidence.legallyQualifiedKind := .unknown}}.grossCompulsoryShare).isNone := by decide

theorem a_concretely_identical_historical_gift_gets_half_credit_after_the_equalized_distribution :
    ownReview.grossCompulsoryShare == some 250000 &&
    ownReview.halfCredit credit == some 150000 &&
    ownReview.remainingAfterOverlap credit == some 100000 &&
    (ownReview.overlap sameLabelOtherTransfer).established false &&
    (ownReview.overlap {credit with appraisal.currency := "CHF"}).established false &&
    openGuard (ownReview.overlap {credit with appraisal.legallyAssessedValueAtTransfer := .unknown}) := by decide

private def keptWithCredit : RetainedHeirship := {
  kept with inheritedValue := 150000, credits := .soleOverlap credit .yes }

theorem an_overlapping_credit_is_applied_before_calculating_the_retained_heirs_surplus :
    keptWithCredit.additional ownReview heir == some 0 &&
    (keptWithCredit.moreOwed ownReview heir).established false &&
    ({keptWithCredit with inheritedValue := 50000}.additional ownReview heir) == some 50000 &&
    disputed (kept.moreOwed ownReview heir (some credit)) &&
    credit.valuation.established && (giftReview.overlap credit).established false &&
    disputed (kept.moreOwed giftReview heir (some credit)) &&
    disputed (keptWithCredit.moreOwed ownReview heir (some sameLabelOtherTransfer)) &&
    openGuard ({keptWithCredit with credits := .unknown}.moreOwed ownReview heir (some credit)) := by decide

private def row (id description : String) (results : List (Branch String)) : PackageCase :=
  ⟨"CPEQ-" ++ id,description,results,some 400,[],
    ["Gesetzliche Teilungsgruppe und Werte beziehen sich auf die konkrete hypothetische Rechnung. Die wirkliche Erbenstellung für eine Forderung ist separat belegt."]⟩

def cases : List PackageCase := [
  row "GIFT-DISTRIBUTION-AND-I2" "Nettonachlass 1300000 Cent. Zwei Abkömmlinge zu je einer Hälfte der gesetzlichen Erbschaft. Beate erhielt eine Ausstattung von 500000 Cent. Dora ist durch wirksamen Erbverzicht von der gesetzlichen Erbfolge ausgeschlossen."
    (giftReview.findings (some waiver)),
  row "SERVICES-FROM-2057A" "In derselben hypothetischen Teilungsgruppe wird Annas länger erbrachte unbezahlte Pflege mit konkret ermittelten 400000 Cent berücksichtigt."
    (serviceReview.findings),
  row "WRONG-VALUATION-UNIT" "Zum Rechennachweis wird eine andere Währung als im Nachlassinventar behauptet."
    ({giftReview with computationCurrency := "CHF"}.findings),
  row "OPEN-HYPOTHETICAL-COHORT" "Die zugrunde gelegte hypothetische Erbfolge für gerade diese Berechnung ist sachlich noch nicht abgeglichen."
    ({giftReview with thisLedgerRepresentsTheExactStatutoryHypothesis := .unknown}.findings),
  row "KNOWN-DESCENDANT-MISSING-FROM-LEDGER" "Dora ist nachweislich dritter beteiligter Abkömmling ohne Erbverzicht. Die angeblich vollständige Rechnung enthält weiterhin nur Anna und Beate."
    ({giftReview with participants := additionalChild}.findings),
  row "UNSUPPORTED-COMBINED-OVERDRAW" "Eine behauptete kombinierte Zuteilung von 3200000 Cent überschreitet den geprüften gesamten Gruppenpool von 1300000 Cent."
    ((combinedReview 3200000).findings),
  row "RETAINED-ABOVE-STATUTORY-HALF" "Anna ist tatsächlich Miterbin. Der hinterlassene Erbteil von 350000 Cent liegt oberhalb der gewöhnlichen Hälfte von 325000 Cent, aber unter dem ausgleichungsbezogenen Pflichtteil von 450000 Cent."
    (giftReview.findings none (some kept) (some heir)),
  row "NO-DEFICIT" "Der tatsächlich hinterlassene Erbteil deckt den ausgleichungsbezogenen Pflichtteil vollständig."
    (giftReview.findings none (some {kept with inheritedValue := 450000}) (some heir)),
  row "ADVERSE-EXCLUSION-OF-ADVANCEMENT" "Eine der bei der Zuwendung getroffenen Bestimmungen will die Ausstattung an Beate von der Rechnung ausnehmen. Sie würde Annas Pflichtteil auf 325000 Cent verringern."
    (giftReview.findings none none none (some advancement)),
  row "ADVERSE-EXCLUSION-QUALIFICATION-OPEN" "Die konkrete Bestimmung ist belegt; die rechtliche Einordnung des Vorteilsausschnitts als Ausstattung steht aus."
    (giftReview.findings none none none (some {advancement with evidence.legallyQualifiedKind := .unknown})),
  row "PERMITTED-EXCLUSION-AFFECTS-THE-PAYABLE-AMOUNT" "Der Erblasser hat Annas eigene Ausstattung von 500000 Cent wirksam von der Ausgleichung ausgeschlossen. Dadurch steigt Annas Pflichtteil von 200000 auf 325000 Cent. Maßgeblich ist der Wert ohne diese Ausstattung."
    (exclusionTakesEffect.findings none (some kept) (some heir)),
  row "EXACT-DOUBLE-RELEVANCE-ONLY-HALF" "Annas bei t=115 bewirkte Zuwendung von 300000 Cent ist bereits eingerechnet und zugleich wirksam anzurechnen. Von 250000 Cent Pflichtteil werden 150000 Cent angerechnet."
    (ownReview.findings none none none none (some credit)),
  row "CREDIT-ELIMINATES-THE-HYPOTHETICAL-SURPLUS" "Nach derselben Halbanrechnung bleiben 100000 Cent Pflichtteil. Annas hinterlassener Erbteil von 150000 Cent deckt diesen Betrag."
    (ownReview.findings none (some keptWithCredit) (some heir) none (some credit)),
  row "OTHER-CREDIT-DISPUTES-COMPLETE-CREDIT-FILE" "Der Pflichtteilsakte mit verneinter Anrechnung steht eine andere belegte Anrechnungszuwendung gegenüber. Sie ist im Ausgleichungspool bisher nicht enthalten."
    (giftReview.findings none (some kept) (some heir) none (some credit)),
  row "SAME-TITLE-DIFFERENT-TRANSFER" "Die zweite unter gleicher Bezeichnung registrierte Zuwendung betrifft eine andere Bewirkung bei t=120. Sie ist in der Rechnung noch nicht als dieselbe konkrete Zuwendung wiedergefunden."
    (ownReview.findings none none none none (some sameLabelOtherTransfer))]

end Examples

def package : Package := ⟨"compulsory-share-equalization","Ausgleichung und Pflichtteilsberechnung nach § 2316 BGB",Examples.cases⟩

end GermanLegalLean.BGB.CompulsoryShareEqualization
