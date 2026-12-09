import GermanLegalLean.Statutes.BGB.Objects
import GermanLegalLean.Statutes.BGB.PerformanceBreach

namespace GermanLegalLean.BGB.PurchaseObligationsAndLegalDefects

open PerformanceBreach (Occurrence)

abbrev deliverySource := "bgb.433.1.1.seller-delivery"
abbrev titleSource := "bgb.433.1.1.seller-procurement-of-title"
abbrev conformitySource := "bgb.433.1.2.seller-procurement-free-of-defects"
abbrev priceSource := "bgb.433.2.1.buyer-price"
abbrev acceptanceSource := "bgb.433.2.1.buyer-taking-delivery"
abbrev thirdPartySource := "bgb.435.1.third-party-rights-not-assumed"
abbrev registrySource := "bgb.435.2.false-registered-right-equivalence"
abbrev assessmentsSource := "bgb.436.1.1.land-development-and-abutter-assessments"
abbrev publicChargesSource := "bgb.436.2.1.other-public-charges-and-burdens"

structure Sale where
  id : String
  seller : String
  buyer : String
  thing : String
  conclusion : Occurrence
  asOf : Tick
  effectiveSaleOfThing : Evidence := .unknown
  asLand : Evidence := .unknown
  deriving Repr

def Sale.scope (f : Sale) (source : String) : Guard := .all [
  .check "Kaufvertrag, Kaufgegenstand und verschiedene Vertragsparteien bezeichnet"
    (!f.id.isEmpty && !f.thing.isEmpty && !f.seller.isEmpty && !f.buyer.isEmpty && f.seller != f.buyer),
  f.conclusion.observed f.asOf "Schluss des bezeichneten Vertrags" [source],
  .fact "Wirksamer Kaufvertrag über diese Sache im Anwendungsbereich der Regel"
    f.effectiveSaleOfThing [source, Objects.thingSource]]

def Sale.subject (f : Sale) : String := s!"{f.id} über {f.thing}, {f.seller} und {f.buyer}"

inductive Effect where
  | deliver | procureTitle | procureConforming | payPrice | takeDelivery
  | noUnassumedThirdPartyRight | legalDefectByThirdPartyRight | legalDefectByFalseRegistration | freeOfLegalDefect
  | sellerPaysPublicAssessment | sellerNoLiabilityForOtherPublicBurdens
  deriving Repr, DecidableEq

def Effect.label : Effect → String
  | .deliver => "Der Verkäufer schuldet dem Käufer die Übergabe der bezeichneten Sache."
  | .procureTitle => "Der Verkäufer schuldet dem Käufer die Verschaffung des Eigentums an der bezeichneten Sache."
  | .procureConforming => "Der Verkäufer hat die bezeichnete Sache frei von Sach- und Rechtsmängeln zu verschaffen."
  | .payPrice => "Der Käufer schuldet dem Verkäufer die Zahlung des vereinbarten Kaufpreises."
  | .takeDelivery => "Der Käufer schuldet die Abnahme der gekauften Sache im Sinne des Kaufrechts."
  | .noUnassumedThirdPartyRight => "Für den bezeichneten Zeitpunkt besteht kein gegen den Käufer geltend machbares und vom Kaufvertrag nicht übernommenes Drittrecht an der Sache."
  | .legalDefectByThirdPartyRight => "Ein gegen den Käufer geltend machbares und im Kaufvertrag nicht übernommenes Drittrecht begründet den bezeichneten Rechtsmangel."
  | .legalDefectByFalseRegistration => "Die bezeichnete Eintragung eines nicht bestehenden Rechts wird einem Rechtsmangel gleichgestellt."
  | .freeOfLegalDefect => "Nach beiden erschlossenen Zweigen des § 435 ist die Kaufsache im geprüften Umfang zum bezeichneten Zeitpunkt frei von Rechtsmängeln."
  | .sellerPaysPublicAssessment => "Der Verkäufer hat den bezeichneten Erschließungs- oder sonstigen Anliegerbeitrag zu tragen."
  | .sellerNoLiabilityForOtherPublicBurdens => "§ 436 Abs. 2 schließt die gesetzliche Haftung des Grundstücksverkäufers für die Freiheit von der bezeichneten anderen öffentlichen Abgabe oder Last in seinem Regelungsbereich aus."

def obligationRules (f : Sale) : List (Branch Effect) :=
  [("seller-must-deliver", deliverySource, .deliver), ("seller-must-procure-title", titleSource, .procureTitle),
   ("seller-must-procure-conformity", conformitySource, .procureConforming),
   ("buyer-must-pay-price", priceSource, .payPrice), ("buyer-must-take-delivery", acceptanceSource, .takeDelivery)].map
    fun (id, source, effect) => ⟨id, [source], f.subject, effect, f.scope source, some f.conclusion.atTime⟩

structure RightRef where
  saleId : String
  thing : String
  right : String
  examinedAt : Tick
  deriving Repr, BEq

def RightRef.scope (r : RightRef) (f : Sale) (atTime : Tick) : Guard :=
  .check "Befund betrifft dieses Geschäft, diese Sache, dieses Recht und den maßgeblichen Zeitpunkt"
    (!r.right.isEmpty && r.saleId == f.id && r.thing == f.thing && r.examinedAt == atTime)

structure ThirdPartyRight where
  identity : RightRef
  holder : String
  holderIsThirdParty : Evidence := .unknown
  canBeAssertedAgainstBuyer : Evidence := .unknown
  expresslyOrImplicitlyAssumedInSale : Evidence := .unknown
  deriving Repr

def ThirdPartyRight.exercisable (r : ThirdPartyRight) (f : Sale) (atTime : Tick) : Guard := .all [
  r.identity.scope f atTime,
  .check "Inhaber der geprüften Drittposition ist bezeichnet und keine Vertragspartei"
    (!r.holder.isEmpty && r.holder != f.seller && r.holder != f.buyer),
  .fact "Der bezeichnete Inhaber ist für diese Rechtsfrage Dritter" r.holderIsThirdParty [thirdPartySource],
  .fact "Dritter kann genau dieses Recht in Bezug auf die Kaufsache gegen den Käufer geltend machen"
    r.canBeAssertedAgainstBuyer [thirdPartySource]]

def ThirdPartyRight.adverse (r : ThirdPartyRight) (f : Sale) (atTime : Tick) : Guard := .all [
  r.exercisable f atTime,
  .deny (.fact "Käufer hat dieses konkrete Recht im Kaufvertrag übernommen"
    r.expresslyOrImplicitlyAssumedInSale [thirdPartySource])]

structure RegistryRight where
  identity : RightRef
  entryAtReference : Evidence := .unknown
  actualRightExists : Evidence := .unknown
  deriving Repr

def RegistryRight.adverse (r : RegistryRight) (f : Sale) (atTime : Tick) : Guard := .all [
  r.identity.scope f atTime,
  .fact "Das bezeichnete Recht ist zu diesem Zeitpunkt im Grundbuch eingetragen" r.entryAtReference [registrySource],
  .deny (.fact "Das konkret eingetragene Recht besteht materiell zu diesem Zeitpunkt" r.actualRightExists [registrySource])]

structure ReviewedRights (α : Type) where
  entries : List α := []
  fullReview : Evidence := .unknown
  deriving Repr

def ReviewedRights.anyRelevant (r : ReviewedRights α) (test : α → Guard) (source : String) : Guard := .any
  (r.entries.map test ++ [.fact "Weitere maßgebliche Positionen in der geprüften Akte" (match r.fullReview with
      | .yes => .no | .disputed => .disputed | .no | .unknown => .unknown) [source]])

def ReviewedRights.unique (r : ReviewedRights α) (identity : α → RightRef) (entry : α) (source : String) : Guard :=
  if (r.entries.filter (fun other => identity other == identity entry)).length > 1 then
    .fact "Mehrfach belegte Position verlangt eine einheitliche Feststellung für denselben Bezugspunkt" .disputed [source]
  else .top

structure LegalDefectCase where
  sale : Sale
  reference : Tick
  referenceLegallyEstablished : Evidence := .unknown
  thirdPartyRights : ReviewedRights ThirdPartyRight := {}
  registry : ReviewedRights RegistryRight := {}
  deriving Repr

def LegalDefectCase.scope (f : LegalDefectCase) : Guard := .all [f.sale.scope thirdPartySource,
  .check s!"Untersuchter Zeitpunkt t={f.reference} ab Vertragsabschluss und bis zur Bewertung"
    (f.sale.conclusion.atTime ≤ f.reference && f.reference ≤ f.sale.asOf),
  .fact "Dieser Bezugspunkt ist für den konkreten Rechtsmangel rechtlich maßgeblich"
    f.referenceLegallyEstablished [thirdPartySource, registrySource]]

def LegalDefectCase.consistent (f : LegalDefectCase) (identity : RightRef) : Guard :=
  let exercisable := f.thirdPartyRights.entries.any (fun r =>
    r.identity == identity && (r.exercisable f.sale f.reference).established)
  let nonexistent := f.registry.entries.any (fun r =>
    r.identity == identity && (r.adverse f.sale f.reference).established)
  if exercisable && nonexistent then
    .fact "Dasselbe Recht ist am selben Bezugspunkt sowohl als ausübbar als auch als materiell nicht existent belegt"
      .disputed [thirdPartySource, registrySource]
  else .top

def legalDefectRules (f : LegalDefectCase) : List (Branch Effect) :=
  let t := some f.reference
  let actualRule := fun r : ThirdPartyRight => .all [r.adverse f.sale f.reference,
    f.thirdPartyRights.unique ThirdPartyRight.identity r thirdPartySource, f.consistent r.identity]
  let registryRule := fun r : RegistryRight => .all [r.adverse f.sale f.reference,
    f.registry.unique RegistryRight.identity r registrySource, f.consistent r.identity]
  let actual := f.thirdPartyRights.anyRelevant actualRule thirdPartySource
  let registered := f.registry.anyRelevant registryRule registrySource
  let subject := f.sale.subject
  [⟨"no-unassumed-third-party-right", [thirdPartySource], subject, .noUnassumedThirdPartyRight,
      .all [f.scope, .deny actual], t⟩,
   ⟨"no-purchase-legal-defect", [thirdPartySource, registrySource], subject, .freeOfLegalDefect,
      .all [f.scope, .deny actual, .deny registered], t⟩] ++
    f.thirdPartyRights.entries.map (fun r => ⟨"legal-defect-third-party-right", [thirdPartySource],
      s!"{subject}, Drittrecht {r.identity.right}", .legalDefectByThirdPartyRight,
      .all [f.scope, actualRule r], t⟩) ++
    f.registry.entries.map (fun r => ⟨"legal-defect-false-registration", [registrySource],
      s!"{subject}, Grundbucheintragung {r.identity.right}", .legalDefectByFalseRegistration,
      .all [f.scope, registryRule r], t⟩)

inductive LevyKind where
  | development | adjacent | otherPublicTax | otherPublicBurden | outside | unknown | disputed
  deriving Repr, BEq

def LevyKind.inBranch (kind : LevyKind) (assessment : Bool) : Evidence := match kind with
  | .development | .adjacent => if assessment then .yes else .no
  | .otherPublicTax | .otherPublicBurden => if assessment then .no else .yes
  | .outside => .no
  | .unknown => .unknown
  | .disputed => .disputed

structure TechnicalStart where
  occurrence : Occurrence
  calendarDay : Nat
  measure : String
  deriving Repr

structure PublicLevyCase where
  sale : Sale
  levyId : String
  kind : LevyKind
  concernsPlot : Evidence := .unknown
  statutoryLiabilityNotAlteredByAgreement : Evidence := .unknown
  measure : Option String := none
  start : Option TechnicalStart := none
  conclusionCalendarDay : Option Nat := none
  liableLevyDebtArises : Option Tick := none
  recordsUseCorrectLegalCalendarDays : Evidence := .unknown
  unsuitableForLandRegistration : Evidence := .unknown
  deriving Repr

def PublicLevyCase.scope (f : PublicLevyCase) (source : String) : Guard := .all [f.sale.scope source,
  .check "Konkrete Abgabe oder Last bezeichnet" (!f.levyId.isEmpty),
  .fact "Kaufgegenstand ist ein Grundstück" f.sale.asLand [source],
  .fact "Geprüfte Abgabe oder Last betrifft gerade dieses Grundstück" f.concernsPlot [source]]

def PublicLevyCase.startedByContractDay (f : PublicLevyCase) : Guard :=
  match f.measure, f.conclusionCalendarDay, f.start with
  | some measure, some day, some start => .all [
      .check "Bautechnischer Beginn ist der von diesem Beitrag erfassten Maßnahme zugeordnet"
        (!measure.isEmpty && measure == start.measure),
      start.occurrence.observed f.sale.asOf "Tatsächlicher bautechnischer Beginn der Maßnahme" [assessmentsSource],
      .fact "Beide Tagesmarken entsprechen dem rechtlich maßgeblichen Kalender"
        f.recordsUseCorrectLegalCalendarDays [assessmentsSource],
      if (start.calendarDay < day && f.sale.conclusion.atTime ≤ start.occurrence.atTime) ||
          (day < start.calendarDay && start.occurrence.atTime ≤ f.sale.conclusion.atTime) then
        .fact "Kalendertage und Ereigniszeiten widersprechen sich beim Beginn dieser Maßnahme"
          .disputed [assessmentsSource]
      else .check s!"Bautechnischer Beginn am Tag {start.calendarDay} spätestens am Tag des Vertragsschlusses {day}"
        (start.calendarDay ≤ day)]
  | _, _, _ => .fact "Maßnahme, bautechnischer Beginn und Abschlussdatum werden noch ermittelt" .unknown [assessmentsSource]

def publicLevyRules (f : PublicLevyCase) : List (Branch Effect) :=
  let debt := f.liableLevyDebtArises.map (fun t => s!"t={t}") |>.getD "offen"
  let subject := s!"{f.sale.subject} – {f.levyId}, Entstehung der Beitragsschuld {debt}"
  [⟨"seller-bears-assessment-started-by-contract-day", [assessmentsSource], subject, .sellerPaysPublicAssessment,
      .all [f.scope assessmentsSource, .fact "Erschließungsbeitrag oder sonstiger Anliegerbeitrag"
        (f.kind.inBranch true) [assessmentsSource],
        .fact "Keine vorrangige andere vertragliche Zuweisung für gerade diesen Beitrag"
          f.statutoryLiabilityNotAlteredByAgreement [assessmentsSource], f.startedByContractDay], none⟩,
   ⟨"seller-not-statutory-liable-for-other-unregistrable-public-burdens", [publicChargesSource], subject,
      .sellerNoLiabilityForOtherPublicBurdens, .all [f.scope publicChargesSource,
        .fact "Andere öffentliche Abgabe oder Last des Kaufgrundstücks" (f.kind.inBranch false) [publicChargesSource],
        .fact "Konkrete öffentliche Abgabe oder Last ist zur Grundbucheintragung ungeeignet"
          f.unsuitableForLandRegistration [publicChargesSource]], none⟩]

def exampleSale : Sale := ⟨"Kauf K", "V", "B", "Grundstück G", ⟨"Vertragsschluss", 20, .yes⟩, 40, .yes, .yes⟩

def exampleIdentity : RightRef := ⟨exampleSale.id, exampleSale.thing, "Recht R", 30⟩

def exampleAssumedRight : ThirdPartyRight := ⟨exampleIdentity, "Dritter D", .yes, .yes, .yes⟩

def exampleDefect : LegalDefectCase := {
  sale := exampleSale, reference := 30, referenceLegallyEstablished := .yes,
  thirdPartyRights := ⟨[exampleAssumedRight], .yes⟩, registry := ⟨[], .yes⟩ }

def exampleFalseEntry : RegistryRight := ⟨exampleIdentity, .yes, .no⟩

def exampleCrossLedgerContradiction : LegalDefectCase := { exampleDefect with
  thirdPartyRights := ⟨[{ exampleAssumedRight with expresslyOrImplicitlyAssumedInSale := .no }], .yes⟩,
  registry := ⟨[exampleFalseEntry], .yes⟩ }

def exampleLevy : PublicLevyCase := {
  sale := exampleSale, levyId := "Beitrag A", kind := .development, concernsPlot := .yes,
  statutoryLiabilityNotAlteredByAgreement := .yes, measure := some "Maßnahme M",
  start := some ⟨⟨"Beginn M", 22, .yes⟩, 2000, "Maßnahme M"⟩, conclusionCalendarDay := some 2000,
  liableLevyDebtArises := some 90, recordsUseCorrectLegalCalendarDays := .yes }

def status (branches : List (Branch Effect)) (id : String) : Option Evidence :=
  (branches.find? (fun b => b.id == id)).map fun b =>
    if b.supported then .yes else if b.guard.established false then .no else
    if b.guard.gaps.any (fun p => p.evidence == .disputed) then .disputed else .unknown

def consequences (branches : List (Branch Effect)) : List Effect :=
  (supportedBranches branches).map Branch.outcome

theorem contractDistinguishesDeliveryTitleAndProcurementOfConformity :
    consequences (obligationRules exampleSale) = [.deliver, .procureTitle, .procureConforming, .payPrice, .takeDelivery] ∧
    consequences (obligationRules { exampleSale with asOf := 19 }) = [] ∧
    status (obligationRules { exampleSale with effectiveSaleOfThing := .unknown })
      "buyer-must-pay-price" = some .unknown := by decide

theorem unassumedThirdPartyRightMustBeEnforceableAgainstThisBuyer :
    consequences (legalDefectRules exampleDefect) = [.noUnassumedThirdPartyRight, .freeOfLegalDefect] ∧
    consequences (legalDefectRules { exampleDefect with
      thirdPartyRights := ⟨[{ exampleAssumedRight with expresslyOrImplicitlyAssumedInSale := .no }], .yes⟩ }) =
      [.legalDefectByThirdPartyRight] ∧
    consequences (legalDefectRules { exampleDefect with
      thirdPartyRights := ⟨[{ exampleAssumedRight with
        expresslyOrImplicitlyAssumedInSale := .no, canBeAssertedAgainstBuyer := .no }], .yes⟩ }) =
      [.noUnassumedThirdPartyRight, .freeOfLegalDefect] := by decide

theorem falseRegistryEntryIndependentOfActualThirdPartyRight :
    consequences (legalDefectRules { exampleDefect with
      thirdPartyRights := ⟨[], .yes⟩, registry := ⟨[exampleFalseEntry], .yes⟩ }) =
      [.noUnassumedThirdPartyRight, .legalDefectByFalseRegistration] ∧
    status (legalDefectRules { exampleDefect with registry := ⟨[{ exampleFalseEntry with actualRightExists := .unknown }], .yes⟩ })
      "no-purchase-legal-defect" = some .unknown ∧
    consequences (legalDefectRules { exampleDefect with registry :=
      ⟨[{ exampleFalseEntry with identity := { exampleIdentity with saleId := "fremder Kauf" } }], .yes⟩ }) =
      [.noUnassumedThirdPartyRight, .freeOfLegalDefect] := by decide

theorem legalDefectCanBeProvedWithoutCompleteRightsSearch :
    consequences (legalDefectRules { exampleDefect with
      thirdPartyRights := {}, registry := {}, referenceLegallyEstablished := .yes }) = [] ∧
    status (legalDefectRules { exampleDefect with thirdPartyRights := {}, registry := {} }) "no-purchase-legal-defect" =
      some .unknown ∧
    consequences (legalDefectRules { exampleDefect with
      thirdPartyRights := {}, registry := ⟨[exampleFalseEntry], .unknown⟩ }) = [.legalDefectByFalseRegistration] := by decide

theorem conflictingReportsOfSameRegisteredRightRemainDisputed :
    status (legalDefectRules { exampleDefect with registry :=
      ⟨[exampleFalseEntry, { exampleFalseEntry with actualRightExists := .yes }], .yes⟩ })
      "no-purchase-legal-defect" = some .disputed := by decide

theorem rightCannotBeSupportedAsExercisableAndNonexistentInOneCase :
    status (legalDefectRules exampleCrossLedgerContradiction) "legal-defect-third-party-right" = some .disputed ∧
    status (legalDefectRules exampleCrossLedgerContradiction) "legal-defect-false-registration" = some .disputed ∧
    status (legalDefectRules exampleCrossLedgerContradiction) "no-purchase-legal-defect" = some .disputed := by decide

theorem contributionAllocationUsesStartDayInsteadOfDebtCreation :
    consequences (publicLevyRules exampleLevy) = [.sellerPaysPublicAssessment] ∧
    consequences (publicLevyRules { exampleLevy with liableLevyDebtArises := none }) = [.sellerPaysPublicAssessment] ∧
    consequences (publicLevyRules { exampleLevy with
      start := some ⟨⟨"späterer Beginn", 25, .yes⟩, 2001, "Maßnahme M"⟩ }) = [] ∧
    consequences (publicLevyRules { exampleLevy with statutoryLiabilityNotAlteredByAgreement := .no }) = [] := by decide

theorem technicallyEarlierDayWithLaterEventTimeIsAnInputConflict :
    status (publicLevyRules { exampleLevy with start := some ⟨⟨"angeblicher Vortag", 22, .yes⟩, 1999, "Maßnahme M"⟩ })
      "seller-bears-assessment-started-by-contract-day" = some .disputed ∧
    consequences (publicLevyRules { exampleLevy with start := some ⟨⟨"tatsächlicher Vortag", 19, .yes⟩, 1999, "Maßnahme M"⟩ }) =
      [.sellerPaysPublicAssessment] := by decide

theorem publicBurdenExceptionSeparatesClassificationAndRegistrationSuitability :
    consequences (publicLevyRules { exampleLevy with kind := .otherPublicBurden, unsuitableForLandRegistration := .yes }) =
      [.sellerNoLiabilityForOtherPublicBurdens] ∧
    consequences (publicLevyRules { exampleLevy with kind := .otherPublicTax, unsuitableForLandRegistration := .yes }) =
      [.sellerNoLiabilityForOtherPublicBurdens] ∧
    consequences (publicLevyRules { exampleLevy with kind := .otherPublicBurden, unsuitableForLandRegistration := .no }) = [] ∧
    status (publicLevyRules { exampleLevy with kind := .otherPublicBurden })
      "seller-not-statutory-liable-for-other-unregistrable-public-burdens" = some .unknown := by decide

private def sample (id description : String) (sale : Sale) (branches : List (Branch Effect)) : PackageCase :=
  ⟨"pol-" ++ id, description, branches.map (Branch.map Effect.label), some sale.asOf, [], []⟩

def cases : List PackageCase := [
  sample "formed-sale" "Festgestellter wirksamer Kaufvertrag über ein konkretes Grundstück. Grundpflichten ohne Vollzugsfiktion."
    exampleSale (obligationRules exampleSale),
  sample "future-sale" "Der Kaufabschluss liegt hinter dem Bezugspunkt der Bewertung." { exampleSale with asOf := 19 }
    (obligationRules { exampleSale with asOf := 19 }),
  sample "formation-open" "Tatsachen zum Abschluss liegen vor, die Wirksamkeit des Kaufvertrags ist ungeklärt."
    exampleSale (obligationRules { exampleSale with effectiveSaleOfThing := .unknown }),
  sample "assumed-third-right" "Das einzige geltend machbare Drittrecht wurde im Kaufvertrag übernommen, die Grundbuchprüfung ist abgeschlossen."
    exampleSale (legalDefectRules exampleDefect),
  sample "unassumed-third-right" "Drittberechtigter kann sein Recht gegen den Käufer geltend machen. Der Käufer hat das Recht nicht übernommen."
    exampleSale (legalDefectRules { exampleDefect with
      thirdPartyRights := ⟨[{ exampleAssumedRight with expresslyOrImplicitlyAssumedInSale := .no }], .yes⟩ }),
  sample "right-unenforceable" "Die geltend gemachte Position kann gegen den konkreten Käufer nicht durchgesetzt werden."
    exampleSale (legalDefectRules { exampleDefect with thirdPartyRights :=
      ⟨[{ exampleAssumedRight with expresslyOrImplicitlyAssumedInSale := .no, canBeAssertedAgainstBuyer := .no }], .yes⟩ }),
  sample "false-entry" "Ein Recht ist im Grundbuch eingetragen. Der materielle Bestand ist ausgeschlossen. Andere Drittpositionen sind geklärt."
    exampleSale (legalDefectRules { exampleDefect with thirdPartyRights := ⟨[], .yes⟩, registry := ⟨[exampleFalseEntry], .yes⟩ }),
  sample "false-entry-incomplete-records" "Eine konkrete unrichtige Eintragung ist erwiesen, auch wenn weitere Drittpositionen ungeklärt sind."
    exampleSale (legalDefectRules { exampleDefect with thirdPartyRights := {}, registry := ⟨[exampleFalseEntry], .unknown⟩ }),
  sample "entry-may-be-true" "Eintragung festgestellt, materieller Bestand des eingetragenen Rechts ungeklärt."
    exampleSale (legalDefectRules { exampleDefect with registry := ⟨[{ exampleFalseEntry with actualRightExists := .unknown }], .yes⟩ }),
  sample "other-contract" "Der eingereichte Grundbuchbefund betrifft ausdrücklich einen anderen Kauf."
    exampleSale (legalDefectRules { exampleDefect with registry :=
      ⟨[{ exampleFalseEntry with identity := { exampleIdentity with saleId := "fremder Kauf" } }], .yes⟩ }),
  sample "rights-records-open" "Weder das Grundbuch noch mögliche Drittpositionen sind abschließend ermittelt."
    exampleSale (legalDefectRules { exampleDefect with thirdPartyRights := {}, registry := {} }),
  sample "registry-contradiction" "Zwei Befunde über dasselbe eingetragene Recht und denselben Zeitpunkt widersprechen einander."
    exampleSale (legalDefectRules { exampleDefect with registry :=
      ⟨[exampleFalseEntry, { exampleFalseEntry with actualRightExists := .yes }], .yes⟩ }),
  sample "cross-ledger-contradiction" "Dasselbe Recht wird als materiell nicht existent und zugleich als gegen den Käufer ausübbar behauptet."
    exampleSale (legalDefectRules exampleCrossLedgerContradiction),
  sample "levy-contract-day" "Die Maßnahme wurde noch am Tag des Vertragsschlusses begonnen. Die Beitragsschuld entstand erst später."
    exampleSale (publicLevyRules exampleLevy),
  sample "levy-debt-open" "Der bautechnische Beginn der Maßnahme ist geklärt. Das Entstehen der Beitragsschuld bleibt offen."
    exampleSale (publicLevyRules { exampleLevy with liableLevyDebtArises := none }),
  sample "levy-late-start" "Die Maßnahme begann erstmals am Tag nach Vertragsschluss."
    exampleSale (publicLevyRules { exampleLevy with start := some ⟨⟨"späterer Beginn", 25, .yes⟩, 2001, "Maßnahme M"⟩ }),
  sample "levy-contradictory-day" "Ein angeblicher Vortag der Baumaßnahme ist mit einer Ereigniszeit nach dem Kaufabschluss kombiniert."
    exampleSale (publicLevyRules { exampleLevy with start := some ⟨⟨"angeblicher Vortag", 22, .yes⟩, 1999, "Maßnahme M"⟩ }),
  sample "levy-special-agreement" "Die Parteien haben die Tragung des konkreten Beitrags wirksam anders bestimmt."
    exampleSale (publicLevyRules { exampleLevy with statutoryLiabilityNotAlteredByAgreement := .no }),
  sample "other-public-charge" "Andere öffentliche Abgabe; sie ist zur Eintragung in das Grundbuch ungeeignet."
    exampleSale (publicLevyRules { exampleLevy with kind := .otherPublicTax, unsuitableForLandRegistration := .yes }),
  sample "other-public-burden" "Andere öffentliche Last, die nicht zur Grundbucheintragung geeignet ist."
    exampleSale (publicLevyRules { exampleLevy with kind := .otherPublicBurden, unsuitableForLandRegistration := .yes }),
  sample "registrable-burden" "Andere öffentliche Last, die zur Eintragung in das Grundbuch geeignet ist."
    exampleSale (publicLevyRules { exampleLevy with kind := .otherPublicBurden, unsuitableForLandRegistration := .no }),
  sample "burden-registration-open" "Die Eignung der anderen öffentlichen Last für die Grundbucheintragung ist ungeklärt."
    exampleSale (publicLevyRules { exampleLevy with kind := .otherPublicBurden })]

def package : Package := ⟨"purchase-obligations-and-legal-defects",
  "Pflichten beim Sachkauf, Rechtsmängel und öffentliche Lasten (§§ 433, 435–436 BGB)", cases⟩

end GermanLegalLean.BGB.PurchaseObligationsAndLegalDefects
