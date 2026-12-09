import GermanLegalLean.Statutes.BGB.GiftAgreementAndForm
import GermanLegalLean.Statutes.BGB.PurchaseObligationsAndLegalDefects

namespace GermanLegalLean.BGB.GiftDefectLiability

open AvoidanceGrounds (Moment Observation)
open GiftAgreementAndForm (GiftRef Review Transfer GratuityAgreement AcceptanceInvitation RefusalFile
  GiftPromise PromiseForm ActualGiftPerformance)

abbrev hiddenLegalSource := "bgb.523.1.1.causative-fraudulent-concealment-of-legal-defect"
abbrev acquiredLegalSource := "bgb.523.2.1.later-acquired-object-and-knowledge-of-legal-defect"
abbrev legalCorrespondenceSource := "bgb.523.2.2.corresponding-purchase-rules-for-legal-defects"
abbrev hiddenPhysicalSource := "bgb.524.1.1.causative-fraudulent-concealment-of-physical-defect"
abbrev replacementSource := "bgb.524.2.1.replacement-for-defective-later-acquired-generic-thing"
abbrev alternativeDamagesSource := "bgb.524.2.2.fraud-allows-damages-instead-of-replacement"
abbrev physicalCorrespondenceSource := "bgb.524.2.3.corresponding-physical-warranty-rules-for-these-claims"

def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]

def sameTime (left right : Moment) : Bool := left.noLaterThan right && right.noLaterThan left

def compareEvents (first second : Observation) (accept : Moment → Moment → Bool) (source label : String) : Guard :=
  match first, second with
  | .occurred a, .occurred b => .check label (accept a b)
  | .disputed, _ | _, .disputed => fact source label .disputed
  | .absent, _ | _, .absent => fact source label .no
  | _, _ => fact source label .unknown

def atSameTime (tested target : Observation) (source label : String) (test : Guard) : Guard :=
  match tested, target with
  | .occurred a, .occurred b => if sameTime a b then test else fact source label .unknown
  | .disputed, _ | _, .disputed => fact source label .disputed
  | _, _ => fact source label .unknown

def sameGift (review : Review) (gift : GiftRef) (source : String) (test : Guard) : Guard :=
  if gift == review.ref then test
  else fact source "Beleg betrifft genau diese Schenkung und diese Parteien" .unknown

structure PromiseFile where
  promise : GiftPromise
  form : PromiseForm
  completion : Option ActualGiftPerformance := none
  deriving Repr

def PromiseFile.effective (p : PromiseFile) (r : Review) : Guard :=
  .all [p.promise.scope r, .any [p.form.satisfies p.promise r,
    match p.completion with
    | some actual => p.promise.healed p.form actual r
    | none => fact GiftAgreementAndForm.cureSource "Bewirkung der schenkweise versprochenen Leistung" .unknown]]

inductive GiftEvidence where
  | byAgreement (transfer : Transfer) (agreement : GratuityAgreement)
  | byAcceptanceFiction (transfer : Transfer) (invitation : AcceptanceInvitation) (replies : RefusalFile)
  | byPromise (file : PromiseFile)
  deriving Repr

def GiftEvidence.qualifies (e : GiftEvidence) (r : Review) : Guard :=
  match e with
  | .byAgreement t a => t.giftByAgreement r a
  | .byAcceptanceFiction t i replies => i.deemedAccepted t replies r
  | .byPromise p => p.effective r

def GiftEvidence.instrumentObservation : GiftEvidence → Observation
  | .byAgreement t _ | .byAcceptanceFiction t _ _ => t.effected
  | .byPromise p => p.promise.concluded

inductive DefectKind where
  | legal | physical
  deriving BEq, Repr

structure DefectRef where
  gift : GiftRef
  item : String
  defect : String
  kind : DefectKind
  deriving BEq, Repr

/-- The reviewed route can also establish that the specific alleged defect is absent. -/
inductive DefectEvidence where
  | reviewed (classifiedAsTheNamedDefect : Evidence)
  | unassumedRight (holder : String) (exercisableAgainstDonee : Evidence) (assumedByDonee : Evidence)
  | nonexistentRegistryRight (entered : Evidence) (existsLegally : Evidence)
  deriving Repr

structure GiftObjectLink where
  gift : GiftRef
  item : String
  legalObjectOfThisGiftAt : Observation
  isObjectOfThisSpecificGift : Evidence := .unknown
  deriving Repr

structure DefectFile where
  ref : DefectRef
  materialAt : Observation
  finding : DefectEvidence
  objectLink : Option GiftObjectLink := none
  deriving Repr

def DefectFile.classified (d : DefectFile) (r : Review) (source : String) : Guard :=
  match d.finding with
  | .reviewed result => fact source "Mangel dieser Sache oder dieses Rechts ist für den bezeichneten Zeitpunkt rechtlich festgestellt" result
  | .unassumedRight holder enforceable assumed => .all [
    .check "Rechtsmangel betrifft ein bestimmt gehaltenes Recht eines Dritten"
      (d.ref.kind == .legal && !holder.isEmpty && holder != r.ref.donor && holder != r.ref.donee),
    fact PurchaseObligationsAndLegalDefects.thirdPartySource "Dritter kann das bezeichnete Recht gegen den Beschenkten geltend machen" enforceable,
    .deny (fact PurchaseObligationsAndLegalDefects.thirdPartySource "Beschenkter hat dieses Drittrecht im Geschäft rechtlich übernommen" assumed)]
  | .nonexistentRegistryRight entered actuallyExists => .all [
    .check "Prüfung der Gleichstellung im Grundbuch betrifft Rechtsmangel" (d.ref.kind == .legal),
    fact PurchaseObligationsAndLegalDefects.registrySource "Das bezeichnete Recht ist im Grundbuch eingetragen" entered,
    .deny (fact PurchaseObligationsAndLegalDefects.registrySource "Das eingetragene Recht besteht tatsächlich" actuallyExists)]

def DefectFile.qualifies (d : DefectFile) (r : Review) (source : String) : Guard :=
  sameGift r d.ref.gift source (.all [
    r.scope [source],
    .check "Betroffener Gegenstand und genau dieser Mangel sind identifiziert" (!d.ref.item.isEmpty && !d.ref.defect.isEmpty),
    d.materialAt.seen r.asOf "Rechtlich maßgeblicher Zeitpunkt des bezeichneten Mangels" [source],
    d.classified r source])

def GiftObjectLink.applies (link : GiftObjectLink) (d : DefectFile) (gift : GiftEvidence)
    (r : Review) (source : String) : Guard :=
  if link.gift != r.ref || link.gift != d.ref.gift || link.item != d.ref.item then
    fact source "Der mangelhafte Gegenstand ist genau dieser Schenkung zuzuordnen" .unknown
  else atSameTime link.legalObjectOfThisGiftAt gift.instrumentObservation source
    "Gegenstandszuordnung zur genau bezeichneten Zuwendung oder zum wirksamen Schenkungsversprechen"
    (.all [link.legalObjectOfThisGiftAt.seen r.asOf "Der maßgebliche Vorgang der Gegenstandszuordnung ist belegt" [source],
      fact source "Die konkret mangelhafte Sache oder das Recht gehört zum rechtlich zugewendeten Gegenstand"
        link.isObjectOfThisSpecificGift])

def DefectFile.belongsToGift (d : DefectFile) (gift : GiftEvidence) (r : Review) (source : String) : Guard :=
  match d.objectLink with
  | some link => link.applies d gift r source
  | none => fact source "Gegenstandszuordnung von konkretem Mangel zu dieser Schenkung" .unknown

structure Concealment where
  defect : DefectRef
  omission : Observation
  fraudulentlyKeptFromDonee : Evidence := .unknown
  deriving Repr

def Concealment.proven (h : Concealment) (d : DefectFile) (r : Review) (source : String) : Guard :=
  if h.defect != d.ref then fact source "Verschweigen des konkret bezeichneten Mangels" .unknown
  else .all [h.omission.seen r.asOf "Verschweigen gerade dieses Mangels" [source],
    fact source "Schenker hat genau diesen Mangel dem Beschenkten arglistig verschwiegen" h.fraudulentlyKeptFromDonee]

inductive DamageCause where
  | concealment | nonperformance
  deriving BEq, Repr

structure DamageReview where
  defect : DefectRef
  cause : DamageCause
  loss : Observation
  resultedFromThisCause : Evidence := .unknown
  deriving Repr

def DamageReview.qualifies (v : DamageReview) (d : DefectFile) (r : Review) (source : String)
    (cause : DamageCause) (atLeast : Observation) : Guard :=
  if v.defect != d.ref || v.cause != cause then fact source "Gesonderter Schadensbeleg für genau diesen Mangel und diese Anspruchsgrundlage" .unknown
  else .all [
    v.loss.seen r.asOf "Konkreter Schadenseintritt beim Beschenkten" [source],
    compareEvents atLeast v.loss Moment.noLaterThan source "Die maßgebliche Ursache liegt nicht nach dem Schaden",
    fact source "Dieser Schaden ist für die beurteilte Ursache rechtlich kausal" v.resultedFromThisCause]

def concealmentDamages (r : Review) (gift : GiftEvidence) (d : DefectFile) (h : Concealment)
    (damage : DamageReview) (kind : DefectKind) : Guard :=
  let source := if kind == .legal then hiddenLegalSource else hiddenPhysicalSource
  .all [.check "Mangelart der bezeichneten Haftungsgrundlage" (d.ref.kind == kind),
    gift.qualifies r, d.qualifies r source, d.belongsToGift gift r source,
    h.proven d r source, damage.qualifies d r source .concealment h.omission]

inductive ItemSpecification where
  | generic | individual | unresolved | disputed
  deriving Repr

structure Acquisition where
  file : PromiseFile
  intendedItem : String
  acquired : Observation
  wasToAcquireThisItemAfterPromise : Evidence := .unknown
  actuallyAcquiredTheItem : Evidence := .unknown
  specification : ItemSpecification := .unresolved
  deriving Repr

def Acquisition.laterAcquired (a : Acquisition) (r : Review) (source : String) : Guard := .all [
  a.file.effective r,
  .check "Geprüft wird das Versprechen einer schenkweisen Sach- oder Gegenstandsleistung"
    (a.file.promise.kind == .giftPromise && !a.intendedItem.isEmpty),
  a.acquired.seen r.asOf "Erwerb dieses Gegenstands durch den Schenker" [source],
  compareEvents a.file.promise.concluded a.acquired
    (fun first second => first.noLaterThan second && !second.noLaterThan first)
    source "Der Erwerb erfolgte erst nach dem Versprechen",
  fact source "Nach dem Versprechen war gerade dieser Gegenstand erst zu erwerben" a.wasToAcquireThisItemAfterPromise,
  fact source "Der Schenker erwarb denselben nun bezeichneten Gegenstand" a.actuallyAcquiredTheItem]

def Acquisition.onlyGeneric (a : Acquisition) : Guard :=
  fact replacementSource "Die versprochene Sache war bei Abgabe des Versprechens nur der Gattung nach bestimmt"
    (match a.specification with
     | .generic => .yes | .individual => .no | .unresolved => .unknown | .disputed => .disputed)

structure AcquisitionKnowledge where
  defect : DefectRef
  tested : Observation
  actuallyKnew : Evidence := .unknown
  wasUnawareDueToGrossNegligence : Evidence := .unknown
  deriving Repr

def AcquisitionKnowledge.atAcquisition (k : AcquisitionKnowledge) (a : Acquisition) (d : DefectFile)
    (r : Review) (source : String) : Guard :=
  if k.defect != d.ref then fact source "Kenntnisbefund zu genau diesem Mangel" .unknown
  else atSameTime k.tested a.acquired source "Kenntnislage ist für den Erwerb dieses Gegenstands noch zu prüfen"
    (.all [k.tested.seen r.asOf "Kenntnisprüfung des Schenkers zum bezeichneten Erwerbszeitpunkt" [source],
      if k.actuallyKnew == .yes && k.wasUnawareDueToGrossNegligence == .yes then
        fact source "Für den Erwerbszeitpunkt sind Kenntnis und grob fahrlässige Unkenntnis zugleich belegt" .disputed
      else .any [fact source "Schenker kannte den Mangel beim Erwerb" k.actuallyKnew,
        fact source "Schenker blieb beim Erwerb infolge grober Fahrlässigkeit in Unkenntnis" k.wasUnawareDueToGrossNegligence]])

def acquisitionLiability (r : Review) (a : Acquisition) (d : DefectFile) (k : AcquisitionKnowledge)
    (source : String) (kind : DefectKind) : Guard := .all [
  .check "Schadensgrund gehört zur bezeichneten Mangelart" (d.ref.kind == kind),
  a.laterAcquired r source,
  if a.intendedItem == d.ref.item then d.qualifies r source
  else fact source "Mangelbefund zu genau dem nach dem Versprechen erworbenen Gegenstand" .unknown,
  k.atAcquisition a d r source]

def laterLegalDamages (r : Review) (a : Acquisition) (d : DefectFile) (k : AcquisitionKnowledge)
    (loss : DamageReview) : Guard := .all [
  acquisitionLiability r a d k acquiredLegalSource .legal,
  loss.qualifies d r acquiredLegalSource .nonperformance a.acquired]

structure Delivery where
  gift : GiftRef
  item : String
  handedOver : Observation
  deliveredUnderThisPromise : Evidence := .unknown
  deriving Repr

def Delivery.proven (v : Delivery) (r : Review) (a : Acquisition) (d : DefectFile) : Guard :=
  sameGift r v.gift replacementSource (
    if v.item != d.ref.item || v.item != a.intendedItem then
      fact replacementSource "Leistungsverlauf zu genau der erworbenen mangelhaften Sache" .unknown
    else .all [
      v.handedOver.seen r.asOf "Tatsächliche Leistung gerade der erworbenen Sache" [replacementSource],
      compareEvents a.acquired v.handedOver Moment.noLaterThan replacementSource "Leistung erfolgte seit Erwerb der Sache",
      atSameTime d.materialAt v.handedOver replacementSource "Mangelbefund für den rechtlich bewerteten Leistungszustand" .top,
      fact replacementSource "Der Schenker leistete diese Sache auf das geprüfte Gattungsversprechen" v.deliveredUnderThisPromise])

def replacementClaim (r : Review) (a : Acquisition) (d : DefectFile) (k : AcquisitionKnowledge)
    (v : Delivery) : Guard := .all [
  acquisitionLiability r a d k replacementSource .physical, a.onlyGeneric, v.proven r a d]

def alternativeDamages (r : Review) (a : Acquisition) (d : DefectFile) (k : AcquisitionKnowledge)
    (v : Delivery) (h : Concealment) (loss : DamageReview) : Guard := .all [
  replacementClaim r a d k v, h.proven d r alternativeDamagesSource,
  loss.qualifies d r alternativeDamagesSource .nonperformance v.handedOver]

inductive LegalSaleProvision where
  | section433One | section435 | section436 | section444 | section452 | section453
  | priceAndAcceptance433Two
  deriving Repr

def LegalSaleProvision.listed : LegalSaleProvision → Bool
  | .section433One | .section435 | .section436 | .section444 | .section452 | .section453 => true
  | .priceAndAcceptance433Two => false

def LegalSaleProvision.label : LegalSaleProvision → String
  | .section433One => "§ 433 Abs. 1"
  | .section435 => "§ 435"
  | .section436 => "§ 436"
  | .section444 => "§ 444"
  | .section452 => "§ 452"
  | .section453 => "§ 453"
  | .priceAndAcceptance433Two => "§ 433 Abs. 2"

structure LegalCorrespondence where
  gift : GiftRef
  item : String
  assessedAt : Moment
  target : LegalSaleProvision
  scopeOfCorrespondingApplicationEstablished : Evidence := .unknown
  deriving Repr

def LegalCorrespondence.applies (x : LegalCorrespondence) (a : Acquisition) (r : Review) : Guard :=
  sameGift r x.gift legalCorrespondenceSource (
    if x.item != a.intendedItem || !sameTime x.assessedAt r.asOf then
      fact legalCorrespondenceSource "Entsprechungsprüfung zu diesem Gegenstand am konkreten Bewertungszeitpunkt" .unknown
    else .all [a.laterAcquired r legalCorrespondenceSource,
      .check "Die angefragte Kaufregel steht im Verweis des § 523 Abs. 2 Satz 2" x.target.listed,
      fact legalCorrespondenceSource "Die Kaufvorschrift betrifft hier die Rechtsmängelhaftung in entsprechend bestimmter Reichweite"
        x.scopeOfCorrespondingApplicationEstablished])

inductive WarrantyTarget where
  | limitation438 | replacementCosts439Two | other (paragraphNumber : Nat) (subdivision : String)
  | priceAndAcceptance433Two
  deriving Repr

def WarrantyTarget.candidate : WarrantyTarget → Guard
  | .limitation438 | .replacementCosts439Two => .top
  | .other p part => .check "Behauptete Gewährleistungsvorschrift gehört nicht zu den primären Kaufvertragspflichten des § 433 und ist konkret bezeichnet"
      (0 < p && p != 433 && !part.isEmpty)
  | .priceAndAcceptance433Two => .bottom

def WarrantyTarget.label : WarrantyTarget → String
  | .limitation438 => "§ 438"
  | .replacementCosts439Two => "§ 439 Abs. 2"
  | .other paragraphNumber part => s!"§ {paragraphNumber} {part}"
  | .priceAndAcceptance433Two => "§ 433 Abs. 2"

inductive PhysicalClaim where
  | replacement | damagesInsteadOfReplacement
  deriving BEq, Repr

structure PhysicalCorrespondence where
  defect : DefectRef
  assessedAt : Moment
  claim : PhysicalClaim
  target : WarrantyTarget
  warrantyRuleMatchesThisGiftClaim : Evidence := .unknown
  deriving Repr

def PhysicalCorrespondence.applies (x : PhysicalCorrespondence) (r : Review) (d : DefectFile)
    (a : Acquisition) (k : AcquisitionKnowledge) (v : Delivery) (h : Concealment) (loss : DamageReview) : Guard :=
  if x.defect != d.ref || !sameTime x.assessedAt r.asOf then
    fact physicalCorrespondenceSource "Kaufgewährleistungsbeleg zu genau diesem Anspruch und Beurteilungszeitpunkt" .unknown
  else .all [
    x.target.candidate,
    fact physicalCorrespondenceSource "Genau diese Vorschrift der Gewährleistung für eine verkaufte Sache ist auf den ausgewählten Schenkungsanspruch entsprechend anzuwenden"
      x.warrantyRuleMatchesThisGiftClaim,
    match x.claim with
    | .replacement => replacementClaim r a d k v
    | .damagesInsteadOfReplacement => alternativeDamages r a d k v h loss]

def finding (id text : String) (r : Review) (sources : List String) (g : Guard) : Branch String :=
  ⟨"gift-defect-" ++ id,sources,r.ref.transaction ++ " · " ++ r.ref.subject,
    text,g,if g.established then r.asOf.tick? else none⟩

def fraudRule (r : Review) (g : GiftEvidence) (d : DefectFile) (h : Concealment) (loss : DamageReview)
    (kind : DefectKind) : Branch String :=
  let source := if kind == .legal then hiddenLegalSource else hiddenPhysicalSource
  let id := if kind == .legal then "concealed-legal-defect" else "concealed-physical-defect"
  finding id "Der Schenker hat dem Beschenkten den durch das arglistige Verschweigen des bezeichneten Mangels entstandenen Schaden zu ersetzen."
    r [source] (concealmentDamages r g d h loss kind)

def acquiredLegalRule (r : Review) (a : Acquisition) (d : DefectFile) (k : AcquisitionKnowledge)
    (v : DamageReview) : Branch String :=
  finding "legal-defect-nonperformance" "Der Beschenkte kann wegen dieses Rechtsmangels Schadensersatz wegen Nichterfüllung verlangen."
    r [acquiredLegalSource] (laterLegalDamages r a d k v)

def replacementRule (r : Review) (a : Acquisition) (d : DefectFile) (k : AcquisitionKnowledge)
    (v : Delivery) : Branch String :=
  finding "replace-defective-generic-thing" "Der Beschenkte kann die Lieferung einer fehlerfreien Sache anstelle der geleisteten Sache verlangen."
    r [replacementSource] (replacementClaim r a d k v)

def alternativeDamagesRule (r : Review) (a : Acquisition) (d : DefectFile) (k : AcquisitionKnowledge)
    (v : Delivery) (h : Concealment) (loss : DamageReview) : Branch String :=
  finding "damages-instead-of-replacement" "Der Beschenkte kann bei Wahl dieses Weges wegen des arglistig verschwiegenen Fehlers statt Austausch Schadensersatz wegen Nichterfüllung verlangen."
    r [alternativeDamagesSource,replacementSource] (alternativeDamages r a d k v h loss)

def legalCorrespondenceRule (r : Review) (a : Acquisition) (q : LegalCorrespondence) : Branch String :=
  finding "specified-corresponding-legal-defect-rule"
    s!"Die beurteilte Vorschrift {q.target.label} ist im konkret bezeichneten Umfang für die Rechtsmängelhaftung entsprechend heranzuziehen."
    r [legalCorrespondenceSource] (q.applies a r)

def physicalCorrespondenceRule (r : Review) (d : DefectFile) (a : Acquisition) (k : AcquisitionKnowledge)
    (v : Delivery) (h : Concealment) (loss : DamageReview) (q : PhysicalCorrespondence) : Branch String :=
  finding "corresponding-physical-warranty-rule"
    s!"Die Gewährleistungsregel {q.target.label} ist auf den ausgewählten Anspruch aus § 524 Abs. 2 entsprechend heranzuziehen."
    r [physicalCorrespondenceSource] (q.applies r d a k v h loss)

namespace Examples

def day (d : Std.Time.Day.Ordinal) : Moment := ⟨Std.Time.PlainDate.ofYearMonthDayClip 2026 12 d, 0⟩
def ref : GiftRef := ⟨"Schenkung J88","Anne","Mo","Gerät zur Bodenmessung"⟩
def review : Review := ⟨ref,day 19,.yes⟩
def transfer : Transfer := ⟨ref,.occurred (day 8),.yes,.yes,.yes,.no⟩
def freelyGiven : GiftEvidence := .byAgreement transfer ⟨ref,.occurred (day 7),.yes⟩
private def promise : GiftPromise := ⟨ref,"Versprechen J88","Gerät zur Bodenmessung",.giftPromise,.occurred (day 3),.yes,.yes⟩
private def form : PromiseForm := ⟨ref,promise.declaration,.occurred (day 3),.yes,{ jointNotarialRecording := .yes }⟩
def acquisition : Acquisition :=
  ⟨⟨promise,form,none⟩,"Messgerät 88A",.occurred (day 6),.yes,.yes,.generic⟩
private def actualGiftObject : GiftObjectLink := ⟨ref,"Messgerät 88A",.occurred (day 8),.yes⟩
def legal : DefectFile := ⟨⟨ref,"Messgerät 88A","Pfandrecht P",.legal⟩,.occurred (day 8),
  .unassumedRight "Bank P" .yes .no,some actualGiftObject⟩
def physical : DefectFile := ⟨⟨ref,"Messgerät 88A","Defekte Messzelle",.physical⟩,.occurred (day 8),
  .reviewed .yes,some actualGiftObject⟩
private def coveredUp (d : DefectFile) : Concealment := ⟨d.ref,.occurred (day 8),.yes⟩
private def loss (d : DefectFile) (cause : DamageCause) : DamageReview :=
  ⟨d.ref,cause,.occurred (day 12),.yes⟩
private def knowledge (d : DefectFile) : AcquisitionKnowledge := ⟨d.ref,.occurred (day 6),.no,.yes⟩
private def delivered : Delivery := ⟨ref,"Messgerät 88A",.occurred (day 8),.yes⟩
private def titleAnalogy : LegalCorrespondence := ⟨ref,"Messgerät 88A",day 19,.section435,.yes⟩
private def landGift : GiftRef := ⟨"Schenkung G1","Eleni","Musa","Grundstück Hof W"⟩
private def landReview : Review := ⟨landGift,day 19,.yes⟩
private def registryDefect : DefectFile :=
  ⟨⟨landGift,landGift.subject,"Eingetragene nicht mehr bestehende Dienstbarkeit",.legal⟩,
    .occurred (day 8),.nonexistentRegistryRight .yes .no,none⟩
private def warranty : PhysicalCorrespondence := ⟨physical.ref,day 19,.replacement,.limitation438,.yes⟩
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxHeartbeats 8500000
set_option maxRecDepth 8192

theorem separateCausativeConcealmentClaimsRequireTheirOwnLoss :
    (fraudRule review freelyGiven legal (coveredUp legal) (loss legal .concealment) .legal).supported = true ∧
    (fraudRule review freelyGiven physical (coveredUp physical) (loss physical .concealment) .physical).supported = true ∧
    (fraudRule review freelyGiven physical {coveredUp physical with fraudulentlyKeptFromDonee := .no}
      (loss physical .concealment) .physical).guard.established false = true ∧
    openGuard (fraudRule review freelyGiven legal (coveredUp legal) (loss legal .nonperformance) .legal).guard = true := by decide

private def wrongPhysicalObject : DefectFile := {physical with ref := {physical.ref with item := "Fremdes Messgerät"}}
private def wrongLegalObject : DefectFile := {legal with ref := {legal.ref with item := "Fremdes Messgerät"}}
private def excludedPhysical : DefectFile :=
  {physical with objectLink := some {actualGiftObject with isObjectOfThisSpecificGift := .no}}

theorem concealmentCannotCrossTheLegallyIdentifiedGiftObject :
    openGuard (fraudRule review freelyGiven wrongPhysicalObject (coveredUp wrongPhysicalObject)
      (loss wrongPhysicalObject .concealment) .physical).guard = true ∧
    openGuard (fraudRule review freelyGiven wrongLegalObject (coveredUp wrongLegalObject)
      (loss wrongLegalObject .concealment) .legal).guard = true ∧
    (fraudRule review freelyGiven excludedPhysical (coveredUp excludedPhysical)
      (loss excludedPhysical .concealment) .physical).guard.established false = true := by decide

theorem legalDefectCanExistWithoutDeliveredThingAndUsesAcquisitionKnowledge :
    (acquiredLegalRule review acquisition legal (knowledge legal) (loss legal .nonperformance)).supported = true ∧
    (acquiredLegalRule review acquisition legal {knowledge legal with actuallyKnew := .yes, wasUnawareDueToGrossNegligence := .no}
      (loss legal .nonperformance)).supported = true ∧
    (acquiredLegalRule review acquisition legal {knowledge legal with actuallyKnew := .no, wasUnawareDueToGrossNegligence := .no}
      (loss legal .nonperformance)).guard.established false = true ∧
    openGuard (acquiredLegalRule review acquisition legal {knowledge legal with actuallyKnew := .yes}
      (loss legal .nonperformance)).guard = true ∧
    openGuard (acquiredLegalRule review acquisition legal {knowledge legal with tested := .occurred (day 8)}
      (loss legal .nonperformance)).guard = true ∧
    (acquiredLegalRule review acquisition {legal with finding := .unassumedRight "Bank P" .yes .yes} (knowledge legal)
      (loss legal .nonperformance)).guard.established false = true := by decide

theorem correspondingTitleRulesPreserveTheIdentifiedPurchaseProvisionAndGift :
    (legalCorrespondenceRule review acquisition titleAnalogy).supported = true ∧
    (legalCorrespondenceRule review acquisition {titleAnalogy with target := .priceAndAcceptance433Two}).guard.established false = true ∧
    openGuard (legalCorrespondenceRule review acquisition {titleAnalogy with item := "Fremder Gegenstand"}).guard = true ∧
    (registryDefect.qualifies landReview acquiredLegalSource).established = true := by decide

theorem replacementRequiresGenericDeliveryAndDamagesInItsPlaceRequireFraud :
    (replacementRule review acquisition physical (knowledge physical) delivered).supported = true ∧
    (replacementRule review {acquisition with specification := .individual} physical (knowledge physical) delivered).guard.established false = true ∧
    openGuard (replacementRule review acquisition physical (knowledge physical) {delivered with handedOver := .unknown}).guard = true ∧
    (alternativeDamagesRule review acquisition physical (knowledge physical) delivered (coveredUp physical)
      (loss physical .nonperformance)).supported = true ∧
    (alternativeDamagesRule review acquisition physical (knowledge physical) delivered
      {coveredUp physical with fraudulentlyKeptFromDonee := .no} (loss physical .nonperformance)).guard.established false = true := by decide

theorem correspondingWarrantyAppliesToTheSelectedEstablishedStatutoryClaim :
    (physicalCorrespondenceRule review physical acquisition (knowledge physical) delivered (coveredUp physical)
      (loss physical .nonperformance) warranty).supported = true ∧
    (physicalCorrespondenceRule review physical acquisition (knowledge physical) delivered (coveredUp physical)
      (loss physical .nonperformance) {warranty with target := .priceAndAcceptance433Two}).guard.established false = true ∧
    openGuard (physicalCorrespondenceRule review physical acquisition (knowledge physical) delivered (coveredUp physical)
      (loss physical .nonperformance) {warranty with warrantyRuleMatchesThisGiftClaim := .unknown}).guard = true := by decide

private def demo (id description : String) (results : List (Branch String)) : PackageCase :=
  ⟨"MG-" ++ id,description,results,review.asOf.tick?,[],
    ["Die Schäden werden ihrer jeweiligen Anspruchsgrundlage zugeordnet. Durchsetzungs- und Bezifferungsfragen werden gesondert beurteilt.",
     "Die Alternative des § 524 Abs. 2 Satz 2 wird bei bestehender Ersatzlieferungsmöglichkeit geprüft."]⟩

def cases : List PackageCase := [
  demo "ARGLIST-RECHTSMANGEL" "Ein nicht übernommenes, durchsetzbares Recht eines Dritten wurde arglistig verschwiegen und verursachte einen konkreten Schaden."
    [fraudRule review freelyGiven legal (coveredUp legal) (loss legal .concealment) .legal],
  demo "ARGLIST-SACHMANGEL" "Der Schenker verschwieg den festgestellten physischen Fehler. Der Schaden ist gerade darauf zurückgeführt."
    [fraudRule review freelyGiven physical (coveredUp physical) (loss physical .concealment) .physical],
  demo "ARGLIST-SCHADENSART-OFFEN" "Es ist nur ein Beleg über Schaden wegen Nichterfüllung vorgelegt. Die gesonderte Zurechnung wegen Verschweigens bleibt offen."
    [fraudRule review freelyGiven legal (coveredUp legal) (loss legal .nonperformance) .legal],
  demo "GEGENSTANDSZUORDNUNG-OFFEN" "Auch die Mangelbelege und die Verschweigensprüfung des anderen Messgeräts können den zugewendeten Gegenstand erst mit einem zugeordneten Sachbeleg betreffen."
    [fraudRule review freelyGiven wrongPhysicalObject (coveredUp wrongPhysicalObject) (loss wrongPhysicalObject .concealment) .physical,
     fraudRule review freelyGiven wrongLegalObject (coveredUp wrongLegalObject) (loss wrongLegalObject .concealment) .legal],
  demo "GEGENSTAND-GEHOERTE-NICHT-ZUR-SCHENKUNG" "Eine konkrete Prüfung hat den betroffenen Gegenstand als nicht zu dieser Schenkung gehörig festgestellt."
    [fraudRule review freelyGiven excludedPhysical (coveredUp excludedPhysical) (loss excludedPhysical .concealment) .physical],
  demo "GROB-FAHRLAESSIGE-UNKENNTNIS" "Beim späteren Erwerb blieb dem Schenker das Recht eines Dritten grob fahrlässig unbekannt."
    [acquiredLegalRule review acquisition legal (knowledge legal) (loss legal .nonperformance)],
  demo "KENNTNIS-ERST-BEI-LEISTUNG" "Die Kenntnisakte betrifft die spätere Leistung. Der Wissensstand beim Erwerb bleibt damit offen."
    [acquiredLegalRule review acquisition legal {knowledge legal with tested := .occurred (day 8)} (loss legal .nonperformance)],
  demo "KENNTNIS-UND-GROBE-FAHRLAESSIGKEIT-WIDERLEGT" "Für den konkreten Erwerb sind sowohl Kenntnis als auch grob fahrlässige Unkenntnis ausdrücklich ausgeschlossen."
    [acquiredLegalRule review acquisition legal {knowledge legal with wasUnawareDueToGrossNegligence := .no} (loss legal .nonperformance)],
  demo "KENNTNIS-WIDERSPRUCH" "Zur selben Kenntnislage werden tatsächliche Kenntnis und grob fahrlässige Unkenntnis zugleich angegeben."
    [acquiredLegalRule review acquisition legal {knowledge legal with actuallyKnew := .yes} (loss legal .nonperformance)],
  demo "RECHTSMAENGEL-VERWEIS-RECHTSMANGEL" "Die Entsprechung des § 435 für die bezeichnete Rechtsmängelprüfung ist konkret beurteilt."
    [legalCorrespondenceRule review acquisition titleAnalogy],
  demo "KAUFPREIS-AUSSERHALB-DES-VERWEISES" "Die Prüfung betrifft die Kaufpreispflicht aus § 433 Abs. 2."
    [legalCorrespondenceRule review acquisition {titleAnalogy with target := .priceAndAcceptance433Two}],
  demo "GATTUNG-AUSTAUSCH" "Auf ein Gattungsversprechen hin wurde das später erworbene Gerät mit einem festgestellten Fehler geleistet."
    [replacementRule review acquisition physical (knowledge physical) delivered],
  demo "INDIVIDUELL-BESTIMMTE-SACHE" "Bei ansonsten gleichem Vorgang versprach die Schenkerin genau ein individuell bestimmtes Gerät."
    [replacementRule review {acquisition with specification := .individual} physical (knowledge physical) delivered],
  demo "LEISTUNG-OFFEN" "Ob die erworbene Sache auf genau dieses Gattungsversprechen bereits geleistet wurde, bleibt offen."
    [replacementRule review acquisition physical (knowledge physical) {delivered with handedOver := .unknown}],
  demo "ALTERNATIVE-ZUM-AUSTAUSCH" "Zur bestehenden Ersatzlieferungsmöglichkeit kommen nachgewiesene Arglist und Nichterfüllungsschaden hinzu."
    [replacementRule review acquisition physical (knowledge physical) delivered,
     alternativeDamagesRule review acquisition physical (knowledge physical) delivered (coveredUp physical) (loss physical .nonperformance)],
  demo "OHNE-ARGLIST-KEINE-SCHADENSERSATZALTERNATIVE" "Arglistiges Verschweigen ist ausdrücklich widerlegt. Die Ersatzlieferungsfrage wird gesondert geprüft."
    [replacementRule review acquisition physical (knowledge physical) delivered,
     alternativeDamagesRule review acquisition physical (knowledge physical) delivered
       {coveredUp physical with fraudulentlyKeptFromDonee := .no} (loss physical .nonperformance)],
  demo "GEWAEHRLEISTUNGSREGEL-ERSATZLIEFERUNG" "Die Vorschrift zur Verjährung ist für den bezeichneten Ersatzlieferungsanspruch entsprechend zugeordnet."
    [physicalCorrespondenceRule review physical acquisition (knowledge physical) delivered (coveredUp physical)
      (loss physical .nonperformance) warranty],
  demo "GEWAEHRLEISTUNGSENTSPRECHUNG-OFFEN" "Für den benannten Ersatzlieferungsanspruch ist die konkrete Entsprechung der Kaufregel ungeklärt."
    [physicalCorrespondenceRule review physical acquisition (knowledge physical) delivered (coveredUp physical)
      (loss physical .nonperformance) {warranty with warrantyRuleMatchesThisGiftClaim := .unknown}]
]

end Examples

def package : Package := ⟨"gift-defect-liability","Haftung für Rechts- und Sachmängel nach §§ 523 und 524 BGB",Examples.cases⟩

end GermanLegalLean.BGB.GiftDefectLiability
