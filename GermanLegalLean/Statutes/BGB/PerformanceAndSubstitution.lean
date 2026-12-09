import GermanLegalLean.Statutes.BGB.PartialAndThirdPartyPerformance
import GermanLegalLean.Statutes.BGB.RepresentationWithoutAuthority

namespace GermanLegalLean.BGB.PerformanceAndSubstitution

open PerformancePlaceAndTime (Case)
open PartialAndThirdPartyPerformance (ThirdTender)
open RepresentationWithoutAuthority

abbrev throughCreditor := "bgb.362.1.1.extinction-by-owed-performance-to-creditor"
abbrev throughThirdRecipient := "bgb.362.2.1.corresponding-section-185-for-performance-to-another"
abbrev acceptanceBurden := "bgb.363.1.creditors-proof-burden-after-acceptance"
abbrev insteadOfFulfilment := "bgb.364.1.1.extinction-by-acceptance-instead-of-performance"
abbrev newDebtDefault := "bgb.364.2.1.new-obligation-in-doubt-not-instead-of-performance"
abbrev sellerLikeWarranty := "bgb.365.1.warranty-for-defect-in-substituted-object"

structure Delivery where
  id : String
  key : CreditorDefault.Performance
  object : String
  provider : String
  recipient : String
  actual : PerformanceBreach.Occurrence
  forSatisfactionOfThisDebt : Evidence := .unknown
  otherwiseLegallyEffected : Evidence := .unknown
  debtOutstandingAtAct : Evidence := .unknown
  deriving Repr

def Delivery.scope (r : Delivery) (c : Case) (src : String) : Guard := .all [
  c.scope src,
  .check "Leistungsakt, Gegenstand und Leistungsbeteiligte sind genau dieser Schuld zugeordnet"
    (r.key == c.key && !r.id.isEmpty && !r.object.isEmpty && !r.provider.isEmpty && !r.recipient.isEmpty &&
      c.created.atTime ≤ r.actual.atTime),
  r.actual.observed c.asOf "Tatsächlicher Leistungsakt" [src],
  .fact "Leistung ist zur Befriedigung dieser Verbindlichkeit zugeordnet" r.forSatisfactionOfThisDebt [src]]

def Delivery.effected (r : Delivery) (c : Case) (src : String) : Guard := .all [
  r.scope c src,
  .fact "Die Verbindlichkeit bestand bis zu diesem Tilgungsvorgang fort" r.debtOutstandingAtAct [src],
  .fact "Leistung ist im Übrigen rechtlich bewirkt, abgesehen von der jeweils gesondert geprüften Empfangszuständigkeit"
    r.otherwiseLegallyEffected [src]]

inductive Provider where
  | debtor | statutoryThird (tender : ThirdTender)
  | otherLegallyQualified (qualification : Evidence)
  | unknown | disputed
  deriving Repr

def Provider.guard (p : Provider) (r : Delivery) (c : Case) (src : String) : Guard := match p with
  | .debtor => .check "Leistung stammt vom Schuldner" (r.provider == c.key.debtor)
  | .statutoryThird f => .all [
      .check "Geprüfte Drittleistung betrifft dieselbe Schuld, Leistung, denselben Gläubiger und denselben Zeitpunkt"
        (f.matter.key == c.key && f.matter.asOf == c.asOf && f.considered.performer == r.provider &&
          f.considered.id == r.id && f.considered.creditor == c.key.creditor && f.considered.evaluationTime == r.actual.atTime),
      if r.recipient == c.key.creditor then f.actualPerformance else f.canPerform]
  | .otherLegallyQualified verified =>
      .fact "Leistungsberechtigung der konkret bezeichneten Person ist eigenständig geprüft" verified [src]
  | .unknown => .fact "Rechtlich einschlägige Person des Leistenden ist offen" .unknown [src]
  | .disputed => .fact "Rechtlich einschlägige Person des Leistenden ist streitig" .disputed [src]

private def finding (id : String) (key : CreditorDefault.Performance) (outcome : String)
    (sources : List String) (condition : Guard) (atTime : Option Tick := none) : Branch String :=
  ⟨"performance-and-substitution-" ++ id,sources.eraseDups,key.subject,outcome,condition,
    if condition.established then atTime else none⟩

structure Fulfilment where
  matter : Case
  performance : Delivery
  provider : Provider := .unknown
  asOriginallyOwed : Evidence := .unknown
  deriving Repr

def Fulfilment.base (f : Fulfilment) (src : String) : Guard := .all [
  f.performance.effected f.matter src, f.provider.guard f.performance f.matter src,
  .fact "Die tatsächlich bewirkte Leistung ist gerade die geschuldete Leistung im geschuldeten Umfang"
    f.asOriginallyOwed [src]]

def Fulfilment.directRule (f : Fulfilment) : Branch String :=
  finding "obligation-extinguished-by-performance-to-creditor" f.matter.key
    "Genau die geprüfte Verbindlichkeit erlischt durch Bewirkung der geschuldeten Leistung an den Gläubiger."
    [throughCreditor]
    (.all [f.base throughCreditor,
      .check "Tatsächlicher Leistungsempfänger ist der Gläubiger dieser Schuld" (f.performance.recipient == f.matter.key.creditor)])
    (some f.performance.actual.atTime)

structure ThirdReception where
  fulfilment : Fulfilment
  corresponding185 : Option DispositionEffect.Facts := none
  deriving Repr

def ThirdReception.scope (f : ThirdReception) : Guard :=
  let r := f.fulfilment.performance
  .all [r.scope f.fulfilment.matter throughThirdRecipient,
    .check "Drittleistungsempfänger ist von Gläubiger und Leistendem verschieden"
      (r.recipient != f.fulfilment.matter.key.creditor && r.recipient != r.provider)]

def ThirdReception.assignment (f : ThirdReception) (a : DispositionEffect.Facts) : Guard :=
  let r := f.fulfilment.performance
  let c := f.fulfilment.matter
  .check "Die entsprechende §-185-Prüfung bezeichnet den konkreten Empfangsakt, den Anspruch und beide Rechtspositionen"
    (a.context.subject == r.id && a.context.asOf == c.asOf && a.objectId == c.key.obligation &&
      a.disposer == r.recipient && a.entitled == c.key.creditor && a.actAt == r.actual.atTime)

def ThirdReception.rules (f : ThirdReception) : List (Branch String) :=
  let src := throughThirdRecipient
  let c := f.fulfilment
  let base := Guard.all [f.scope, c.base src]
  let reference := finding "third-recipient-requires-corresponding-authority-review" c.matter.key
    "Für die zur Erfüllung an diesen Dritten erbrachte Leistung ist § 185 entsprechend anzuwenden."
    [src] f.scope (some c.performance.actual.atTime)
  reference :: match f.corresponding185 with
    | none => [finding "third-recipient-authority-open" c.matter.key
        "Die entsprechende Empfangszuständigkeit und damit die mögliche Erfüllungswirkung bleiben offen."
        [src] (.all [base, .fact "Beleg nach § 185 für diesen Empfang fehlt" .unknown [src]])]
    | some a =>
      let effectiveRoutes := ["disposition-with-owners-prior-consent", "disposition-ratified-by-owner",
        "disposition-cured-by-acquisition", "disposition-cured-by-inheritance"]
      let gates := a.findings.filter fun r => effectiveRoutes.contains r.id
      gates.map fun route =>
        finding ("obligation-extinguished-" ++ route.id) c.matter.key
          s!"Der Leistungsempfang t={c.performance.actual.atTime} trägt die Erfüllungswirkung über den bezeichneten §-185-Tatbestand. {route.outcome}"
          (src :: route.sources) (.all [base, f.assignment a, route.guard]) route.eventAt

structure Acceptance where
  delivery : String
  obligation : CreditorDefault.Performance
  acceptedBy : String
  occurred : PerformanceBreach.Occurrence
  legalAcceptanceInThisScope : Evidence := .unknown
  deriving Repr

def Acceptance.scope (a : Acceptance) (r : Delivery) (c : Case) (src : String) : Guard := .all [
  .check "Das Annahmeereignis betrifft dieselbe Verbindlichkeit, denselben Leistungsakt und ihren Gläubiger"
    (a.delivery == r.id && a.obligation == c.key && a.acceptedBy == c.key.creditor &&
      c.created.atTime ≤ a.occurred.atTime),
  a.occurred.observed c.asOf "Annahmeerklärung oder rechtlich erhebliche Annahmebehandlung" [src],
  .fact "Annahme ist zugunsten genau dieses Leistungsakts rechtlich festgestellt" a.legalAcceptanceInThisScope [src]]

inductive Challenge where
  | differentPerformance | incompletePerformance | otherGround | unknown | disputed
  deriving Repr

structure BurdenCase where
  matter : Case
  delivery : Delivery
  acceptance : Acceptance
  offeredAsFulfilment : Evidence := .unknown
  acceptedAsFulfilment : Evidence := .unknown
  raised : Challenge := .unknown
  deriving Repr

def BurdenCase.burden (f : BurdenCase) : Guard :=
  let src := acceptanceBurden
  .all [f.delivery.scope f.matter src, f.acceptance.scope f.delivery f.matter src,
    .check "Der Gläubiger nahm die ihm selbst bewirkte Leistung in einer belegten Reihenfolge an"
      (f.delivery.recipient == f.matter.key.creditor && f.delivery.actual.atTime ≤ f.acceptance.occurred.atTime),
    .fact "Leistung wurde dem Empfänger als Erfüllung dieser Schuld angeboten" f.offeredAsFulfilment [src],
    .fact "Gläubiger nahm das Angebot gerade als Erfüllung an" f.acceptedAsFulfilment [src],
    match f.raised with
    | .differentPerformance | .incompletePerformance => .top
    | .otherGround => .bottom
    | .unknown => .fact "Grund der Zurückweisung als Erfüllung bleibt offen" .unknown [src]
    | .disputed => .fact "Grund der Zurückweisung als Erfüllung ist streitig" .disputed [src]]

def BurdenCase.rule (f : BurdenCase) : Branch String :=
  finding "proof-burden-for-asserted-mismatch-or-incompleteness" f.matter.key
    "Für den behaupteten anderen oder unvollständigen Leistungsinhalt trägt der Gläubiger nach Annahme als Erfüllung die Beweislast."
    [acceptanceBurden] f.burden (some f.acceptance.occurred.atTime)

structure Substitute where
  matter : Case
  substituted : Delivery
  acceptance : Acceptance
  performanceDifferent : Evidence := .unknown
  acceptedInPlaceOfOwedPerformance : Evidence := .unknown
  deriving Repr

def Substitute.extinguishes (f : Substitute) : Guard :=
  let src := insteadOfFulfilment
  .all [f.substituted.effected f.matter src, f.acceptance.scope f.substituted f.matter src,
    .check "Die geprüfte Ersatzleistung wurde an den Gläubiger dieser Verbindlichkeit bewirkt"
      (f.substituted.recipient == f.matter.key.creditor),
    .fact "Der angenommene Leistungsgegenstand ist eine andere als die geschuldete Leistung" f.performanceDifferent [src],
    .fact "Gläubiger hat gerade diese Leistung an Erfüllungs statt angenommen" f.acceptedInPlaceOfOwedPerformance [src]]

def Substitute.effectAt (f : Substitute) : Tick := max f.substituted.actual.atTime f.acceptance.occurred.atTime

def Substitute.rule (f : Substitute) : Branch String :=
  finding "obligation-extinguished-by-accepted-substitute" f.matter.key
    "Die ursprüngliche Verbindlichkeit erlischt mit der bewirkten und an Erfüllungs statt angenommenen anderen Leistung."
    [insteadOfFulfilment] f.extinguishes (some f.effectAt)

inductive AssumptionReading where
  | inDoubt (statutoryInterpretiveCondition : Evidence)
  | establishedInstead (legallyAssessed : Evidence)
  | establishedOther (legallyAssessed : Evidence)
  | unknown | disputed
  deriving Repr

structure Assumption where
  matter : Case
  assumedObligation : CreditorDefault.Performance
  entered : PerformanceBreach.Occurrence
  incurredTowardsSameCreditor : Evidence := .unknown
  intendedToSatisfy : Evidence := .unknown
  reading : AssumptionReading := .unknown
  deriving Repr

def Assumption.defaultNotSubstitute (f : Assumption) : Guard :=
  let src := newDebtDefault
  let c := f.matter
  let a := f.assumedObligation
  .all [c.scope src, a.scope,
    .check "Neue und ursprüngliche Verbindlichkeit sind unterscheidbar und zwischen denselben Parteien bezeichnet"
      (a.debtor == c.key.debtor && a.creditor == c.key.creditor && a.obligation != c.key.obligation &&
        c.created.atTime ≤ f.entered.atTime),
    f.entered.observed c.asOf "Übernahme der konkret bezeichneten neuen Schuld" [src],
    .fact "Neue Verbindlichkeit ist gegenüber diesem Gläubiger zur Befriedigung übernommen" f.incurredTowardsSameCreditor [src],
    .fact "Übernahme erfolgte zum Zweck der Befriedigung aus der bisherigen Schuld" f.intendedToSatisfy [src],
    .fact "Der rechtliche Zweifelsfall des § 364 Absatz 2 ist gegeben"
      (match f.reading with
        | .inDoubt v => v
        | .establishedInstead v | .establishedOther v => absentEvidence v
        | .unknown => .unknown
        | .disputed => .disputed) [src]]

def Assumption.rule (f : Assumption) : Branch String :=
  finding "in-doubt-new-obligation-was-not-assumed-instead-of-performance" f.matter.key
    "Im rechtlich geprüften Zweifel ist die neue Schuld nicht an Erfüllungs statt übernommen."
    [newDebtDefault] f.defaultNotSubstitute (some f.entered.atTime)

inductive WarrantyObject where
  | thing (id : String)
  | receivableFromThird (id thirdDebtor : String)
  | otherRight (id : String)
  | outside | unknown | disputed
  deriving Repr

inductive DefectKind where
  | legal | physical | none | unknown | disputed
  deriving Repr

structure WarrantyCase where
  substituted : Substitute
  object : WarrantyObject := .unknown
  objectIdOfDefect : String
  referenceTime : Tick
  kind : DefectKind := .unknown
  defectAtLegallyRelevantTime : Evidence := .unknown
  sellerWarrantyStandApplicable : Evidence := .unknown
  deriving Repr

def WarrantyCase.objectGuard (f : WarrantyCase) : Guard :=
  let src := sellerLikeWarranty
  let value := f.substituted.substituted
  let checked := fun id => Guard.check "Gegebener Gegenstand und Mangelprüfung betreffen genau dasselbe Objekt"
    (!id.isEmpty && id == value.object && id == f.objectIdOfDefect)
  match f.object with
  | .thing id | .otherRight id => checked id
  | .receivableFromThird id debtor => .all [checked id,
      .check "Schuldner der hingegebenen Forderung ist eine andere konkret bezeichnete Person"
        (!debtor.isEmpty && debtor != value.key.debtor && debtor != value.key.creditor)]
  | .outside => .bottom
  | .unknown => .fact "Sache, Drittanspruch oder anderes Recht ist rechtlich bestimmt" .unknown [src]
  | .disputed => .fact "Art des hingegebenen Gegenstands ist streitig" .disputed [src]

def WarrantyCase.kindGuard (f : WarrantyCase) : Guard := match f.kind, f.object with
  | .legal, _ | .physical, .thing _ => .top
  | .physical, .disputed | .disputed, _ =>
      .fact "Mangelart oder Zuordnung zu einer Sache ist streitig" .disputed [sellerLikeWarranty]
  | .physical, .unknown | .unknown, _ =>
      .fact "Mangelart und betroffene Rechtsposition oder Sache sind festgestellt" .unknown [sellerLikeWarranty]
  | _, _ => .bottom

def WarrantyCase.guarantees (f : WarrantyCase) : Guard :=
  let src := sellerLikeWarranty
  let g := f.substituted
  .all [g.extinguishes, f.objectGuard, f.kindGuard,
    .check "Der rechtlich bestimmte Mangelbezug liegt zwischen Verpflichtungsentstehung und Bewertung"
      (g.matter.created.atTime ≤ f.referenceTime && f.referenceTime ≤ g.matter.asOf),
    .fact "Mangel ist entsprechend den Vorschriften zum Rechts- oder Sachmangel für genau diese Hingabe festgestellt"
      f.defectAtLegallyRelevantTime [src],
    .fact "Die entsprechende kaufrechtliche Gewährleistungsfassung ist zeitlich und sachlich zugeordnet"
      f.sellerWarrantyStandApplicable [src]]

def WarrantyCase.rule (f : WarrantyCase) : Branch String :=
  finding "seller-like-warranty-for-object-given-instead-of-performance" f.substituted.matter.key
    s!"Für {f.objectIdOfDefect} hat der Schuldner wegen des belegten Mangels Gewähr wie ein Verkäufer zu leisten. Einzelne Rechtsbehelfe werden gesondert geprüft."
    [sellerLikeWarranty,insteadOfFulfilment] f.guarantees (some f.referenceTime)

namespace Examples

open PerformanceBreach.Examples (recorded occurred)

def key : CreditorDefault.Performance :=
  ⟨"Leihvertrag L","Rückleistung R","bezeichnete Rückleistung","Sven","Alma"⟩
def matter : Case := ⟨key,occurred "Verbindlichkeit entstanden" 13,72,.yes,.yes⟩
def delivered : Delivery := ⟨"Empfang E8",key,"Abredegegenstand X",key.debtor,key.creditor,
  occurred "Leistung bewirkt" 31,.yes,.yes,.yes⟩
def payment : Fulfilment := ⟨matter,delivered,.debtor,.yes⟩
def recipientDelivery : Delivery := { delivered with recipient := "Empfangsperson S" }
def toThird : Fulfilment := { payment with performance := recipientDelivery }
def prior : DispositionEffect.Facts := {
  context := ⟨"Empfangsprüfung E8","Entsprechende Empfangszuständigkeit",delivered.id,matter.asOf,.yes⟩
  objectId := key.obligation, disposer := recipientDelivery.recipient, entitled := key.creditor
  actAt := recipientDelivery.actual.atTime, otherwiseOperative := .yes, disposerNotEntitled := .yes
  historyForThisAct := .yes, grantorEntitled := .yes
  consent := {
    issuerRole := .other
    grant := some ⟨"Vorherige Einwilligung", .known 22, .other, .actor, .yes⟩
    grantClosed := .yes
    revocationClosed := .yes
    irrevocableFromRelationship := .no }
  competingClosed := .yes }
def subsequent : DispositionEffect.Facts := {
  prior with
  consent := ConsentHistory.none
  ratification := some ⟨⟨delivered.id,⟨"Genehmigung E8", .known 51, .other, .counterparty, .yes⟩⟩,.yes⟩ }

def thirdActor : Fulfilment :=
  let f := PartialAndThirdPartyPerformance.Examples.third
  let e := PartialAndThirdPartyPerformance.Examples.performed
  ⟨f.matter,⟨f.considered.id,f.matter.key,"Kisten",f.considered.performer,f.matter.key.creditor,e.performance,.yes,.yes,.yes⟩,
    .statutoryThird { f with completed := recorded e },.yes⟩

def thirdToThird : ThirdReception :=
  let r := { thirdActor.performance with recipient := recipientDelivery.recipient }
  ⟨{ thirdActor with performance := r },some { prior with
      context := { prior.context with subject := r.id, asOf := thirdActor.matter.asOf }
      objectId := thirdActor.matter.key.obligation
      entitled := thirdActor.matter.key.creditor
      actAt := r.actual.atTime }⟩

def accepted : Acceptance := ⟨delivered.id,key,key.creditor,occurred "Annahme der angebotenen Leistung" 37,.yes⟩
def burdenCase : BurdenCase := ⟨matter,delivered,accepted,.yes,.yes,.incompletePerformance⟩
def substitute : Substitute := ⟨matter,{ delivered with object := "Vereinbartes Ersatzgerät J" },accepted,.yes,.yes⟩
def promise : Assumption := ⟨matter,{ key with obligation := "Neue Schuld S", subject := "Vereinbarte neue Verpflichtung" },
  occurred "Neue Schuld übernommen" 28,.yes,.yes,.inDoubt .yes⟩
def warranty : WarrantyCase := ⟨substitute,.thing substitute.substituted.object,substitute.substituted.object,31,.physical,.yes,.yes⟩

private def supported (findings : List (Branch String)) (id : String) (v : Bool := true) : Bool :=
  findings.any (fun f => f.id == "performance-and-substitution-" ++ id && f.guard.established v)

private def atTime (findings : List (Branch String)) (id : String) : Option Tick :=
  (findings.find? (·.id == "performance-and-substitution-" ++ id)).bind (·.eventAt)

theorem directPerformanceAndActuallyEffectedThirdPerformanceBothNeedTheRightDebt :
  payment.directRule.eventAt = some 31 ∧ thirdActor.directRule.eventAt = some 42 ∧
  ({ payment with performance := { delivered with recipient := "Unbeteiligter" } } : Fulfilment).directRule.guard.established false ∧
  ({ payment with performance := { delivered with actual := occurred "Spätere Bewirkung" 80 } } :
    Fulfilment).directRule.guard.established false ∧
  !({ payment with asOriginallyOwed := .unknown } : Fulfilment).directRule.guard.established false := by decide

private def priorId := "obligation-extinguished-disposition-with-owners-prior-consent"
private def laterId := "obligation-extinguished-disposition-ratified-by-owner"

theorem correspondingAuthorizationMustFitThePartiesDebtAndDate :
  atTime (ThirdReception.rules ⟨toThird,some prior⟩) priorId = some 31 ∧
  atTime (ThirdReception.rules ⟨toThird,some subsequent⟩) laterId = some 51 ∧
  supported (ThirdReception.rules ⟨toThird,some { prior with objectId := "Andere Verbindlichkeit" }⟩) priorId false ∧
  supported (ThirdReception.rules ⟨toThird,some { prior with actAt := 32 }⟩) priorId false ∧
  !supported (ThirdReception.rules ⟨toThird,none⟩) "third-recipient-authority-open" false := by decide

theorem aDifferentProviderAndRecipientHaveSeparateLegalPrerogatives :
  atTime thirdToThird.rules priorId = some 42 ∧
  thirdToThird.fulfilment.directRule.guard.established false ∧
  !supported ({ thirdToThird with corresponding185 := none } : ThirdReception).rules "third-recipient-authority-open" ∧
  !supported ({ thirdToThird with corresponding185 := none } : ThirdReception).rules "third-recipient-authority-open" false := by decide

theorem proceduralBurdenDoesNotAttestThatPerformanceWasOwed :
  burdenCase.rule.supported ∧
  ({ burdenCase with raised := .differentPerformance } : BurdenCase).rule.supported ∧
  ({ burdenCase with acceptedAsFulfilment := .no } : BurdenCase).rule.guard.established false ∧
  ({ burdenCase with raised := .otherGround } : BurdenCase).rule.guard.established false ∧
  ({ payment with asOriginallyOwed := .no } : Fulfilment).directRule.guard.established false := by decide

theorem acceptedEffectiveSubstituteAndTheDebtAssumptionHaveSeparateTests :
  substitute.rule.eventAt = some 37 ∧ promise.rule.supported ∧
  ({ substitute with acceptedInPlaceOfOwedPerformance := .no } : Substitute).rule.guard.established false ∧
  ({ promise with reading := .establishedInstead .yes } : Assumption).rule.guard.established false ∧
  !({ promise with reading := .disputed } : Assumption).rule.guard.established false ∧
  ({ promise with assumedObligation := key } : Assumption).rule.guard.established false := by decide

theorem warrantyAttachesToDefectInActualSubstitute :
  warranty.rule.supported ∧
  ({ warranty with object := .receivableFromThird warranty.objectIdOfDefect "Felix", kind := .legal } :
    WarrantyCase).rule.supported ∧
  ({ warranty with object := .receivableFromThird warranty.objectIdOfDefect "Felix" } :
    WarrantyCase).rule.guard.established false ∧
  ({ warranty with objectIdOfDefect := "anderes Gerät" } : WarrantyCase).rule.guard.established false ∧
  ({ warranty with substituted := { substitute with acceptedInPlaceOfOwedPerformance := .no } } :
    WarrantyCase).rule.guard.established false ∧
  !({ warranty with defectAtLegallyRelevantTime := .unknown } : WarrantyCase).rule.guard.established false := by decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"performance-and-substitution-" ++ id,description,findings,some matter.asOf,[],[]⟩

def cases : List PackageCase := [
  demo "ordinary-fulfilment" "Die geschuldete Leistung wurde dem Gläubiger zugeordnet bei t31 bewirkt."
    [payment.directRule],
  { demo "lawful-third-actor" "Eine nicht persönlich vom Schuldner geschuldete Leistung wurde nach § 267 tatsächlich durch den zugeordneten Dritten bewirkt."
      [thirdActor.directRule] with asOf := some thirdActor.matter.asOf },
  demo "performance-after-review" "Der belegte Leistungsakt liegt nach dem Bewertungszeitpunkt."
    [({ payment with performance := { delivered with actual := occurred "Später geleistet" 80 } } : Fulfilment).directRule],
  demo "prior-recipient-authorization" "Die aus anderem Grund unzuständige Empfangsperson war für genau diesen Leistungsakt rechtzeitig ermächtigt."
    (ThirdReception.rules ⟨toThird,some prior⟩),
  { demo "third-pays-to-authorized-other-person" "Der Dritte darf nach § 267 leisten und bewirkt die Leistung an die rechtzeitig durch den Gläubiger ermächtigte andere Person."
      thirdToThird.rules with asOf := some thirdToThird.fulfilment.matter.asOf },
  demo "later-recipient-approval" "Die Leistung wurde bei t31 an einen Dritten erbracht und vom Gläubiger bei t51 genehmigt. Die beiden Ereigniszeitpunkte bleiben erhalten."
    (ThirdReception.rules ⟨toThird,some subsequent⟩),
  demo "unverified-recipient" "Die tatsächliche Leistung an einen Dritten ist belegt. § 185 wurde für diesen Empfang noch nicht beurteilt."
    (ThirdReception.rules ⟨toThird,none⟩),
  demo "accepted-but-incomplete" "Der Gläubiger nahm als Erfüllung an und wendet später Unvollständigkeit ein. Die inhaltliche Tilgung wird gesondert beurteilt."
    [burdenCase.rule,({ payment with asOriginallyOwed := .no } : Fulfilment).directRule],
  demo "same-act-other-challenge" "Nach Annahme als Erfüllung stützt der Gläubiger seinen Einwand auf einen anderen Grund."
    [({ burdenCase with raised := .otherGround } : BurdenCase).rule],
  demo "accepted-different-object" "Die bewirkte andere Leistung wurde ausdrücklich an Erfüllungs statt angenommen."
    [substitute.rule],
  demo "instead-origin-open" "Ob die andere Leistung an Erfüllungs statt oder nur erfüllungshalber angenommen wurde, ist offen."
    [({ substitute with acceptedInPlaceOfOwedPerformance := .unknown } : Substitute).rule],
  demo "new-obligation-in-doubt" "Eine neue Schuld zwischen denselben Parteien wurde zum Zweck der Befriedigung übernommen. Die Akte belegt einen gesetzlichen Zweifelsfall."
    [promise.rule],
  demo "new-obligation-with-assessed-intent" "Die Verpflichtungsübernahme hat einen bewerteten anderen Erklärungsinhalt. Der Zweifelsfall ist ausgeschlossen."
    [({ promise with reading := .establishedInstead .yes } : Assumption).rule],
  demo "warranty-substitute-thing" "Das an Erfüllungs statt gegebene Ersatzgerät war im rechtlich maßgeblichen Zeitpunkt sachmangelhaft."
    [substitute.rule,warranty.rule],
  demo "warranty-substitute-right" "Eine gegen eine eigenständige dritte Person gerichtete, an Erfüllungs statt gegebene Forderung hat einen Rechtsmangel."
    [({ warranty with object := .receivableFromThird warranty.objectIdOfDefect "Felix",kind := .legal } : WarrantyCase).rule],
  demo "warranty-open" "Die Annahme an Erfüllungs statt steht fest. Für das Ersatzgerät ist der Mangel am maßgeblichen Zeitpunkt offen."
    [({ warranty with defectAtLegallyRelevantTime := .unknown } : WarrantyCase).rule]]

end Examples

def package : Package := ⟨"performance-and-substitution",
  "Erfüllung, Beweislast und Leistung an Erfüllungs statt (§§ 362–365 BGB)", Examples.cases⟩

end GermanLegalLean.BGB.PerformanceAndSubstitution
