import GermanLegalLean.Statutes.BGB.AvoidanceGrounds
import GermanLegalLean.Statutes.BGB.Package
import Std.Time.Date.PlainDate

namespace GermanLegalLean.HGB.MultimodalCarriage

open BGB (Branch Package PackageCase)
open BGB.AvoidanceGrounds (Moment)
open Std.Time (PlainDate)

-- § 452
abbrev mixedSource := "hgb.452.1.1.single-contract-with-different-modes-and-laws-follows-first-subsection"
abbrev seaSource := "hgb.452.1.2.rule-applies-also-if-part-is-by-sea"
-- § 452a
abbrev knownSource := "hgb.452a.1.1.known-damage-leg-liability-follows-the-leg-law"
abbrev burdenSource := "hgb.452a.1.2.proof-of-the-damage-leg-lies-on-the-asserting-party"
-- § 452b
abbrev noticeLawSource := "hgb.452b.1.1.section-438-applies-whether-the-damage-place-is-unknown-known-or-later-known"
abbrev noticeFormSource := "hgb.452b.1.2.notice-is-kept-if-the-last-leg-rules-are-met"
abbrev startSource := "hgb.452b.2.1.limitation-starts-with-delivery-to-the-receiver"
abbrev floorSource := "hgb.452b.2.2.limitation-expires-at-the-earliest-under-section-439-even-if-the-place-is-known"
-- § 452c
abbrev removalSource := "hgb.452c.1.1.removal-by-mixed-modes-follows-the-second-subsection"
abbrev removalLegSource := "hgb.452c.1.2.section-452a-only-with-a-binding-convention-on-the-damage-leg"
-- § 452d
abbrev startDeviationSource := "hgb.452d.1.1.start-of-limitation-deviates-only-by-individually-negotiated-agreement"
abbrev otherDeviationSource := "hgb.452d.1.2.other-deviations-only-as-the-referenced-rules-allow"
abbrev standardSource := "hgb.452d.2.1.standard-terms-may-submit-known-place-liability-to-the-first-subsection"
abbrev anyLegSource := "hgb.452d.2.nr1.regardless-of-the-damage-leg"
abbrev namedLegSource := "hgb.452d.2.nr2.for-damage-on-a-named-leg"
abbrev conventionVoidSource := "hgb.452d.3.1.agreements-excluding-a-mandatory-convention-are-void"

private def branch (subject : String) (t : Option Tick) (id : String) (sources : List String) (outcome : String)
    (g : Guard) : Branch String :=
  ⟨id, sources, subject, outcome, g, if g.established then t else none⟩

/-- Anzuwendende Haftungsordnung. -/
inductive Regime where
  | outside | convention | firstSubsection | secondSubsection | legLaw
  deriving DecidableEq, Repr

structure Multimodal where
  subject : String
  atTime : Moment
  -- § 452
  singleContract : Evidence := .unknown
  mixedModes : Evidence := .unknown
  differentLaw : Evidence := .unknown
  seaLeg : Evidence := .unknown
  conventionOverrides : Evidence := .unknown
  -- § 452a
  placeAsserted : Evidence := .unknown
  placeProven : Evidence := .unknown
  legHasRules : Evidence := .unknown
  -- § 452b: Verjährung in Jahren, Beginn als Tageszahl
  notice438Met : Evidence := .unknown
  noticeLastLegMet : Evidence := .unknown
  startsAtDelivery : Evidence := .unknown
  receiverDeliveryDay : Nat := 0
  qualifiedFault : Evidence := .unknown
  legPeriodYears : Nat := 0
  -- § 452c
  removalGoods : Evidence := .unknown
  conventionBindsLeg : Evidence := .unknown
  -- § 452d
  deviatesStart : Evidence := .unknown
  agreedStartDay : Nat := 0
  negotiated : Evidence := .unknown
  deviatesOther : Evidence := .unknown
  referencedAllow : Evidence := .unknown
  standardTerms : Evidence := .unknown
  agreeAnyLeg : Evidence := .unknown
  agreeNamedLeg : Evidence := .unknown
  namedLegIsDamageLeg : Evidence := .unknown
  excludesMandatory : Evidence := .unknown
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Multimodal.scope (a : Multimodal) (source : String) : Guard := .all [
  .check "Der Fall ist bezeichnet" (!a.subject.isEmpty),
  .fact "Der ausgewiesene HGB-Stand gilt für den geprüften Zeitpunkt" a.pinnedVersionApplies [source]]

def Multimodal.base (a : Multimodal) (source : String) : Guard := .all [
  a.scope source,
  .fact "Ein einheitlicher Frachtvertrag liegt vor" a.singleContract [source],
  .fact "Die Beförderung erfolgt mit verschiedenartigen Beförderungsmitteln" a.mixedModes [source]]

/-! ### § 452 -/

def Multimodal.applies (a : Multimodal) (source : String) : Guard := .all [
  a.base source,
  .fact "Mindestens zwei Teilstrecken wären verschiedenen Rechtsvorschriften unterworfen" a.differentLaw [source]]

def Multimodal.generalRules (a : Multimodal) : Guard := .all [
  a.applies mixedSource,
  .deny (.fact "Ein anzuwendendes internationales Übereinkommen bestimmt etwas anderes" a.conventionOverrides [mixedSource])]

def Multimodal.withSea (a : Multimodal) : Guard := .all [
  a.applies seaSource,
  .fact "Ein Teil der Beförderung wird über See durchgeführt" a.seaLeg [seaSource]]

/-! ### § 452c -/

def Multimodal.removalMulti (a : Multimodal) (source : String) : Guard := .all [
  a.base source,
  .fact "Der Frachtvertrag hat Umzugsgut zum Gegenstand" a.removalGoods [source]]

def Multimodal.inScope (a : Multimodal) (source : String) : Guard :=
  .any [a.applies source, a.removalMulti source]

/-! ### § 452a -/

def Multimodal.placeKnown (a : Multimodal) (source : String) : Guard := .all [
  .fact "Der Schadensort auf einer bestimmten Teilstrecke steht fest" a.placeProven [source],
  .fact "Für die Teilstrecke gelten eigene Rechtsvorschriften" a.legHasRules [source]]

def Multimodal.legLawNormal (a : Multimodal) : Guard := .all [
  a.applies knownSource,
  .deny (.fact "Der Frachtvertrag hat Umzugsgut zum Gegenstand" a.removalGoods [knownSource]),
  a.placeKnown knownSource]

def Multimodal.legLawRemoval (a : Multimodal) : Guard := .all [
  a.removalMulti removalLegSource, a.placeKnown removalLegSource,
  .fact "Ein für Deutschland verbindliches Übereinkommen gilt auf der Schadensteilstrecke" a.conventionBindsLeg [removalLegSource]]

def Multimodal.legLawG (a : Multimodal) : Guard := .any [a.legLawNormal, a.legLawRemoval]

def Multimodal.burdenOnClaimant (a : Multimodal) : Guard := .all [
  a.inScope burdenSource,
  .fact "Eine Partei behauptet einen Schadensort auf einer bestimmten Teilstrecke" a.placeAsserted [burdenSource]]

def Multimodal.burdenNotMet (a : Multimodal) : Guard := .all [
  a.burdenOnClaimant,
  .deny (.fact "Der Schadensort ist bewiesen" a.placeProven [burdenSource])]

/-! ### § 452d -/

def Multimodal.agreedAny (a : Multimodal) : Guard := .all [
  a.base anyLegSource, .fact "Der Schadensort steht fest" a.placeProven [anyLegSource],
  .fact "Vorformulierte Vertragsbedingungen" a.standardTerms [anyLegSource],
  .fact "Die Bedingungen unterstellen die Haftung unabhängig von der Schadensteilstrecke dem Ersten Unterabschnitt" a.agreeAnyLeg [anyLegSource],
  .deny (.fact "Die Vereinbarung schließt ein zwingendes Übereinkommen aus" a.excludesMandatory [anyLegSource])]

def Multimodal.agreedNamed (a : Multimodal) : Guard := .all [
  a.base namedLegSource, .fact "Der Schadensort steht fest" a.placeProven [namedLegSource],
  .fact "Vorformulierte Vertragsbedingungen" a.standardTerms [namedLegSource],
  .fact "Die Bedingungen unterstellen die Haftung für eine genannte Teilstrecke dem Ersten Unterabschnitt" a.agreeNamedLeg [namedLegSource],
  .fact "Der Schaden ist auf der genannten Teilstrecke eingetreten" a.namedLegIsDamageLeg [namedLegSource],
  .deny (.fact "Die Vereinbarung schließt ein zwingendes Übereinkommen aus" a.excludesMandatory [namedLegSource])]

def Multimodal.agreedFirst (a : Multimodal) : Guard := .any [a.agreedAny, a.agreedNamed]

def Multimodal.conventionExclusionVoid (a : Multimodal) : Guard := .all [
  a.inScope conventionVoidSource,
  .fact "Die Vereinbarung schließt die Anwendung eines zwingenden Übereinkommens aus" a.excludesMandatory [conventionVoidSource]]

def Multimodal.startDeviationEffective (a : Multimodal) : Guard := .all [
  a.inScope startDeviationSource,
  .fact "Die Vereinbarung weicht vom Verjährungsbeginn nach § 452b Absatz 2 Satz 1 ab" a.deviatesStart [startDeviationSource],
  .fact "Die Vereinbarung ist im Einzelnen ausgehandelt" a.negotiated [startDeviationSource]]

def Multimodal.startDeviationVoid (a : Multimodal) : Guard := .all [
  a.inScope startDeviationSource,
  .fact "Die Vereinbarung weicht vom Verjährungsbeginn nach § 452b Absatz 2 Satz 1 ab" a.deviatesStart [startDeviationSource],
  .deny (.fact "Die Vereinbarung ist im Einzelnen ausgehandelt" a.negotiated [startDeviationSource])]

def Multimodal.otherDeviationEffective (a : Multimodal) : Guard := .all [
  a.inScope otherDeviationSource,
  .fact "Die Vereinbarung weicht von den übrigen Regelungen des Unterabschnitts ab" a.deviatesOther [otherDeviationSource],
  .fact "Die in Bezug genommenen Vorschriften lassen die Abweichung zu" a.referencedAllow [otherDeviationSource]]

def Multimodal.otherDeviationVoid (a : Multimodal) : Guard := .all [
  a.inScope otherDeviationSource,
  .fact "Die Vereinbarung weicht von den übrigen Regelungen des Unterabschnitts ab" a.deviatesOther [otherDeviationSource],
  .deny (.fact "Die in Bezug genommenen Vorschriften lassen die Abweichung zu" a.referencedAllow [otherDeviationSource])]

/-- Welches Haftungsrecht gilt: Übereinkommen, Teilstreckenrecht, Erster oder Zweiter Unterabschnitt. -/
def Multimodal.regime (a : Multimodal) : Regime :=
  if !(a.inScope mixedSource).established then .outside
  else if (a.applies mixedSource).established && a.conventionOverrides == .yes then .convention
  else if a.legLawG.established then (if a.agreedFirst.established then .firstSubsection else .legLaw)
  else if (a.removalMulti removalSource).established then .secondSubsection
  else .firstSubsection

/-! ### § 452b -/

def Multimodal.noticeKept (a : Multimodal) : Guard := .all [
  a.inScope noticeFormSource,
  .any [.fact "Form und Frist des § 438 sind gewahrt" a.notice438Met [noticeFormSource],
        .fact "Form und Frist der Vorschriften für die letzte Teilstrecke sind gewahrt" a.noticeLastLegMet [noticeFormSource]]]

def Multimodal.noticeMissed (a : Multimodal) : Guard := .all [
  a.inScope noticeFormSource,
  .deny (.any [.fact "Form und Frist des § 438 sind gewahrt" a.notice438Met [noticeFormSource],
               .fact "Form und Frist der Vorschriften für die letzte Teilstrecke sind gewahrt" a.noticeLastLegMet [noticeFormSource]])]

def Multimodal.startsWithReceiver (a : Multimodal) : Guard := .all [
  a.inScope startSource,
  .fact "Für den Verjährungsbeginn ist auf die Ablieferung abzustellen" a.startsAtDelivery [startSource]]

def Multimodal.limitStart (a : Multimodal) : Option Nat :=
  if !a.startsWithReceiver.established then none
  else if a.startDeviationEffective.established then some a.agreedStartDay
  else some a.receiverDeliveryDay

def Multimodal.period439 (a : Multimodal) : Nat := if a.qualifiedFault == .yes then 3 else 1

/-- Verjährungsfrist in Jahren: bei bekanntem Schadensort mindestens die Frist des § 439. -/
def Multimodal.limitationYears (a : Multimodal) : Nat :=
  if a.regime == .legLaw then max a.legPeriodYears a.period439 else a.period439

def Multimodal.limitationFloor (a : Multimodal) : Guard := .all [
  a.inScope floorSource, a.legLawG,
  .check "Die Frist des Teilstreckenrechts wäre kürzer als die des § 439" (decide (a.legPeriodYears < a.period439))]

def Multimodal.findings (a : Multimodal) : List (Branch String) :=
  let b := branch a.subject a.atTime.tick?
  [b "mixed" [mixedSource] "Auf den einheitlichen Vertrag sind die Vorschriften des Ersten Unterabschnitts anzuwenden" (a.applies mixedSource),
   b "general-rules" [mixedSource] "Der Erste Unterabschnitt gilt, soweit kein Übereinkommen etwas anderes bestimmt" a.generalRules,
   b "sea" [seaSource] "Die Regel gilt auch bei einer Teilstrecke über See" a.withSea,
   b "known-place" [knownSource] "Die Haftung bestimmt sich nach dem Recht der Schadensteilstrecke" a.legLawG,
   b "burden" [burdenSource] "Der Beweis des Schadensortes obliegt dem, der ihn behauptet" a.burdenOnClaimant,
   b "burden-not-met" [burdenSource] "Der Schadensort ist nicht bewiesen; es bleibt bei den allgemeinen Vorschriften" a.burdenNotMet,
   b "notice-law" [noticeLawSource] "§ 438 gilt unabhängig davon, ob der Schadensort bekannt ist" (a.inScope noticeLawSource),
   b "notice-kept" [noticeFormSource] "Die Schadensanzeige ist gewahrt" a.noticeKept,
   b "notice-missed" [noticeFormSource] "Die Schadensanzeige ist nach keiner der Vorschriften gewahrt" a.noticeMissed,
   b "limitation-start" [startSource] "Die Verjährung beginnt mit der Ablieferung an den Empfänger" a.startsWithReceiver,
   b "limitation-floor" [floorSource] "Die Verjährung tritt frühestens nach § 439 ein" a.limitationFloor,
   b "removal" [removalSource] "Der Umzugsvertrag unterliegt dem Zweiten Unterabschnitt" (a.removalMulti removalSource),
   b "removal-leg" [removalLegSource] "§ 452a gilt beim Umzug nur bei verbindlichem Übereinkommen auf der Schadensteilstrecke" a.legLawRemoval,
   b "start-deviation" [startDeviationSource] "Die Abweichung vom Verjährungsbeginn ist wirksam" a.startDeviationEffective,
   b "start-deviation-void" [startDeviationSource] "Die Abweichung vom Verjährungsbeginn ist unwirksam" a.startDeviationVoid,
   b "other-deviation" [otherDeviationSource] "Die Abweichung ist wirksam, soweit die in Bezug genommenen Vorschriften sie zulassen" a.otherDeviationEffective,
   b "other-deviation-void" [otherDeviationSource] "Die Abweichung ist unwirksam" a.otherDeviationVoid,
   b "standard-terms" [standardSource, anyLegSource, namedLegSource] "Vorformulierte Bedingungen unterstellen die Haftung dem Ersten Unterabschnitt" a.agreedFirst,
   b "standard-any-leg" [anyLegSource] "Die Bedingungen gelten unabhängig von der Schadensteilstrecke" a.agreedAny,
   b "standard-named-leg" [namedLegSource] "Die Bedingungen gelten für die genannte Teilstrecke" a.agreedNamed,
   b "convention-void" [conventionVoidSource] "Die Vereinbarung, die ein zwingendes Übereinkommen ausschließt, ist unwirksam" a.conventionExclusionVoid]

namespace Examples

def evaluation : Moment := ⟨date("2026-12-10"), 0⟩

/-- Regelfall: Lkw und Bahn, Schadensort unbekannt, gewahrte Anzeige, Ablieferung am Tag 30. -/
def base : Multimodal :=
  { subject := "Beförderung Lkw und Bahn", atTime := evaluation, singleContract := .yes, mixedModes := .yes,
    differentLaw := .yes, seaLeg := .no, conventionOverrides := .no, placeAsserted := .no, placeProven := .no,
    legHasRules := .no, notice438Met := .yes, noticeLastLegMet := .no, startsAtDelivery := .yes,
    receiverDeliveryDay := 30, qualifiedFault := .no, legPeriodYears := 1, removalGoods := .no,
    conventionBindsLeg := .no, deviatesStart := .no, agreedStartDay := 0, negotiated := .no, deviatesOther := .no,
    referencedAllow := .no, standardTerms := .no, agreeAnyLeg := .no, agreeNamedLeg := .no,
    namedLegIsDamageLeg := .no, excludesMandatory := .no, pinnedVersionApplies := .yes }

def twoModes : Multimodal := { base with mixedModes := .no }
def sameLaw : Multimodal := { base with differentLaw := .no }
def sea : Multimodal := { base with seaLeg := .yes }
def convention : Multimodal := { base with conventionOverrides := .yes }
def known : Multimodal := { base with placeAsserted := .yes, placeProven := .yes, legHasRules := .yes }
def asserted : Multimodal := { base with placeAsserted := .yes }
def knownNoRules : Multimodal := { known with legHasRules := .no }
def removalUnknown : Multimodal := { base with removalGoods := .yes, differentLaw := .no }
def removalConvention : Multimodal := { known with removalGoods := .yes, conventionBindsLeg := .yes }
def removalNoConvention : Multimodal := { known with removalGoods := .yes }
def lastLeg : Multimodal := { base with notice438Met := .no, noticeLastLegMet := .yes }
def noNotice : Multimodal := { base with notice438Met := .no }
def noDeliveryStart : Multimodal := { base with startsAtDelivery := .no }
def qualifiedKnown : Multimodal := { known with qualifiedFault := .yes, legPeriodYears := 1 }
def longLeg : Multimodal := { known with legPeriodYears := 2 }
def startNegotiated : Multimodal := { base with deviatesStart := .yes, negotiated := .yes, agreedStartDay := 45 }
def startStandard : Multimodal := { base with deviatesStart := .yes, negotiated := .no, agreedStartDay := 45 }
def otherAllowed : Multimodal := { base with deviatesOther := .yes, referencedAllow := .yes }
def otherForbidden : Multimodal := { base with deviatesOther := .yes, referencedAllow := .no }
def standardAny : Multimodal := { known with standardTerms := .yes, agreeAnyLeg := .yes }
def standardNamed : Multimodal := { known with standardTerms := .yes, agreeNamedLeg := .yes, namedLegIsDamageLeg := .yes }
def standardOtherLeg : Multimodal := { standardNamed with namedLegIsDamageLeg := .no }
def standardExcluding : Multimodal := { standardAny with excludesMandatory := .yes }

theorem the_first_subsection_applies_to_a_single_mixed_contract_with_different_laws :
    (base.applies mixedSource).established ∧ base.regime = .firstSubsection ∧ base.generalRules.established ∧
    (twoModes.applies mixedSource).established = false ∧ twoModes.regime = .outside ∧
    sameLaw.regime = .outside ∧ sea.withSea.established ∧ sea.regime = .firstSubsection ∧
    base.withSea.established = false ∧ convention.regime = .convention ∧ convention.generalRules.established = false := by
  decide +kernel

theorem a_proven_damage_leg_decides_the_law_and_the_asserting_party_bears_the_burden :
    known.regime = .legLaw ∧ known.legLawG.established ∧ known.burdenOnClaimant.established ∧
    known.burdenNotMet.established = false ∧ asserted.regime = .firstSubsection ∧ asserted.burdenNotMet.established ∧
    asserted.legLawG.established = false ∧ knownNoRules.regime = .firstSubsection ∧
    base.burdenOnClaimant.established = false := by
  decide +kernel

theorem notice_follows_section_438_or_the_last_leg_and_limitation_runs_from_delivery_at_least_under_section_439 :
    (base.inScope noticeLawSource).established ∧ (known.inScope noticeLawSource).established ∧
    base.noticeKept.established ∧ lastLeg.noticeKept.established ∧ lastLeg.noticeMissed.established = false ∧
    noNotice.noticeMissed.established ∧ base.limitStart = some 30 ∧ noDeliveryStart.limitStart = none ∧
    startNegotiated.limitStart = some 45 ∧ startStandard.limitStart = some 30 ∧
    startNegotiated.startDeviationEffective.established ∧ startStandard.startDeviationVoid.established ∧
    base.limitationYears = 1 ∧ qualifiedKnown.limitationYears = 3 ∧ qualifiedKnown.limitationFloor.established ∧
    longLeg.limitationYears = 2 ∧ longLeg.limitationFloor.established = false ∧ known.limitationYears = 1 := by
  decide +kernel

theorem removal_follows_the_second_subsection_and_agreements_are_limited_by_section_452d :
    removalUnknown.regime = .secondSubsection ∧ removalConvention.regime = .legLaw ∧
    removalNoConvention.regime = .secondSubsection ∧ removalNoConvention.legLawRemoval.established = false ∧
    standardAny.regime = .firstSubsection ∧ standardNamed.regime = .firstSubsection ∧
    standardOtherLeg.regime = .legLaw ∧ standardExcluding.regime = .legLaw ∧
    standardExcluding.conventionExclusionVoid.established ∧ otherAllowed.otherDeviationEffective.established ∧
    otherForbidden.otherDeviationVoid.established ∧ otherForbidden.otherDeviationEffective.established = false := by
  decide +kernel

private def mmCase (id description : String) (a : Multimodal) : PackageCase :=
  ⟨"hgb-multimodal-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Einheitlicher Vertrag, Verschiedenheit der Rechtsvorschriften, Beweis des Schadensorts, Verbindlichkeit eines Übereinkommens und Aushandeln werden als Belege eingegeben; Verjährungsfristen sind in Jahren, der Beginn als Tageszahl eingegeben."]⟩

def cases : List PackageCase := [
  mmCase "unknown-place" "Lkw und Bahn, Schadensort unbekannt: Erster Unterabschnitt, Anzeige nach § 438, Verjährung ab Ablieferung am Tag 30." base,
  mmCase "one-mode" "Es wird nur mit einem Beförderungsmittel befördert." twoModes,
  mmCase "same-law" "Alle Teilstrecken unterliegen denselben Rechtsvorschriften." sameLaw,
  mmCase "sea" "Eine Teilstrecke wird über See durchgeführt." sea,
  mmCase "convention" "Ein anzuwendendes Übereinkommen bestimmt etwas anderes." convention,
  mmCase "known-place" "Der Schaden ist bewiesen auf der Bahnstrecke eingetreten; deren Recht bestimmt die Haftung." known,
  mmCase "asserted-only" "Der Schadensort wird behauptet, aber nicht bewiesen." asserted,
  mmCase "known-no-rules" "Der Schadensort steht fest, für die Teilstrecke gelten aber keine eigenen Vorschriften." knownNoRules,
  mmCase "removal-unknown" "Umzugsgut mit verschiedenartigen Beförderungsmitteln, Schadensort unbekannt." removalUnknown,
  mmCase "removal-convention" "Umzugsgut, Schadensort bewiesen, auf der Teilstrecke gilt ein verbindliches Übereinkommen." removalConvention,
  mmCase "removal-no-convention" "Umzugsgut, Schadensort bewiesen, kein verbindliches Übereinkommen auf der Teilstrecke." removalNoConvention,
  mmCase "notice-last-leg" "Die Anzeige wahrt nur die Form und Frist der letzten Teilstrecke." lastLeg,
  mmCase "notice-missed" "Die Anzeige wahrt weder § 438 noch die Regeln der letzten Teilstrecke." noNotice,
  mmCase "no-delivery-start" "Der Verjährungsbeginn knüpft nicht an die Ablieferung an." noDeliveryStart,
  mmCase "qualified-fault" "Bekannter Schadensort, qualifiziertes Verschulden: drei Jahre statt der kürzeren Teilstreckenfrist." qualifiedKnown,
  mmCase "long-leg" "Bekannter Schadensort, das Teilstreckenrecht gibt zwei Jahre." longLeg,
  mmCase "start-negotiated" "Der Verjährungsbeginn wird im Einzelnen ausgehandelt auf Tag 45 verschoben." startNegotiated,
  mmCase "start-standard" "Die Verschiebung steht nur in vorformulierten Bedingungen." startStandard,
  mmCase "other-allowed" "Die in Bezug genommenen Vorschriften lassen die Abweichung zu." otherAllowed,
  mmCase "other-forbidden" "Die in Bezug genommenen Vorschriften lassen die Abweichung nicht zu." otherForbidden,
  mmCase "standard-any" "Vorformulierte Bedingungen unterstellen die Haftung bei bekanntem Schadensort stets dem Ersten Unterabschnitt." standardAny,
  mmCase "standard-named" "Die Bedingungen nennen die Teilstrecke, auf der der Schaden eintrat." standardNamed,
  mmCase "standard-other-leg" "Die genannte Teilstrecke ist nicht die Schadensteilstrecke." standardOtherLeg,
  mmCase "standard-excluding" "Die Bedingungen schließen ein zwingendes Übereinkommen aus." standardExcluding
]

end Examples

def package : Package :=
  ⟨"multimodal-carriage", "Beförderung mit verschiedenartigen Beförderungsmitteln nach §§ 452–452d HGB", Examples.cases⟩

end GermanLegalLean.HGB.MultimodalCarriage
