import GermanLegalLean.Statutes.BGB.MaritalPropertyAdministration
import GermanLegalLean.Statutes.BGB.IntestateSuccession

namespace GermanLegalLean.BGB.AccruedGainsAtTermination

open FamilySupport MaritalPropertyAdministration
open MarriageImpediments (Key)
open KinshipAndParentage (Event)
open Std.Internal (Rat mkRat)

abbrev quarterSource := "bgb.1371.1.1.statutory-share-increased-by-a-quarter-at-death"
abbrev gainIndependenceSource := "bgb.1371.1.1.increase-independent-of-actual-gain"
abbrev monetaryClaimSource := "bgb.1371.2.1.monetary-equalization-with-no-inheritance-or-legacy"
abbrev unraisedCompulsorySource := "bgb.1371.2.1.unincreased-spousal-share-for-compulsory-portion"
abbrev renunciationSource := "bgb.1371.3.1.renouncing-survivor-may-claim-compulsory-portion"
abbrev waiverSource := "bgb.1371.3.1.agreed-inheritance-or-compulsory-waiver-excludes-renunciation-route"
abbrev educationSource := "bgb.1371.4.1.provide-education-out-of-the-additional-quarter"
abbrev nonDeathSource := "bgb.1372.1.gains-equalized-under-1373-to-1390-without-death"

structure DeathContext where
  regime : Regime
  endOfRegime : EndOfRegime
  estate : IntestateSuccession.Context
  deceased : String
  survivor : String
  confirmedSurvivedDecedent : Evidence := .unknown
  endWasByDeathOfThisSpouse : Evidence := .unknown
  deriving Repr

def DeathContext.bound (d : DeathContext) (source : String) : Guard := .all [
  d.endOfRegime.equalizationApplies d.regime,
  d.regime.marriage.between d.deceased d.survivor source,
  d.estate.death,
  .check "Tod, Ende des Güterstands und Erbfall betreffen dieselbe Person und denselben Nachlasszeitpunkt"
    (d.estate.decedent == d.deceased && d.endOfRegime.ended.time == some d.estate.fallAt &&
      d.estate.asOf == d.regime.marriage.asOf),
  fact source "Der Tod gerade dieses Ehegatten hat die konkrete Zugewinngemeinschaft beendet" d.endWasByDeathOfThisSpouse,
  fact source "Der andere Ehegatte hat den Erblasser überlebt" d.confirmedSurvivedDecedent]

structure LegalShareReview where
  caseData : IntestateSuccession.Facts
  marriage : Key
  estate : String
  actualStatutorySuccessionOfSurvivingSpouse : Evidence := .unknown
  actualGainsRealized : Evidence := .unknown
  deriving Repr

def LegalShareReview.contextBound (f : LegalShareReview) (d : DeathContext) (source : String) : Guard :=
  let c := f.caseData.context
  .all [d.bound source,c.death,
    .check "Erbfolgeprüfung betrifft denselben Erbfall, Nachlass, Ehegatten und Stichtag"
      (f.marriage == d.regime.marriage.marriage && f.estate == d.estate.estate &&
        c.estate == d.estate.estate && c.decedent == d.deceased && c.fallAt == d.estate.fallAt && c.asOf == d.estate.asOf),
    match f.caseData.spouse with
    | some s => .all [
      .check "In der Erbfolgeprüfung betrachtete Eheperson ist der überlebende Ehegatte" (s.id == d.survivor),
      if s.separationOfProperty == .yes || s.separationOfProperty == .disputed then
        fact source "Der Güterstand ist für denselben Erbfall widersprüchlich belegt" .disputed
      else .top]
    | none => gap source "Überlebender Ehegatte ist in der zur Quotenberechnung verwendeten Erbfolgeprüfung bezeichnet"]

def LegalShareReview.statutoryRoute (f : LegalShareReview) (d : DeathContext) (source : String) : Guard := .all [
  f.contextBound d source,
  f.caseData.context.legal,
  f.caseData.family.reviewed,
  f.caseData.spouseEntitled,
  fact source "Der überlebende Ehegatte ist tatsächlich als gesetzlicher Erbe berufen und hat diese Stellung erhalten"
    f.actualStatutorySuccessionOfSurvivingSpouse]

private def LegalShareReview.base (f : LegalShareReview) : Option IntestateSuccession.SpouseBase := do
  let s ← f.caseData.spouse
  let hypothetical := {f.caseData with context.intestacyApplies := .yes}
  let ordinal := hypothetical.family.ordinalPools hypothetical.context
  let selection := IntestateSuccession.selectOrder ordinal
  if hypothetical.adoptionFits selection then
    hypothetical.spouseBase {s with separationOfProperty := .no} selection ordinal
  else none

def LegalShareReview.baseQuota (f : LegalShareReview) (d : DeathContext) : Option Rat :=
  if (f.contextBound d unraisedCompulsorySource).established && f.caseData.family.reviewed.established &&
      f.caseData.spouseEntitled.established then f.base.map (·.quota) else none

def LegalShareReview.finalQuota (f : LegalShareReview) (d : DeathContext) : Option Rat := do
  if !(f.statutoryRoute d quarterSource).established then none else
    let base ← f.base
    match base.companion with
    | .none => some 1
    | .first | .second => some (base.quota + mkRat 1 4)
    | .grandparents =>
      if base.quota == mkRat 1 2 then some (base.quota + mkRat 1 4) else none

def LegalShareReview.adjustment (f : LegalShareReview) (d : DeathContext) : IntestateSuccession.Adjustment :=
  match f.finalQuota d with
  | some share => .finalSpouseShare share
  | none => .openResult

def LegalShareReview.increasedByAdditionalQuarter (f : LegalShareReview) (d : DeathContext) : Guard := .all [
  f.statutoryRoute d quarterSource,
  match f.base,f.finalQuota d with
  | some base,some final => .check "Der aus der gesetzlichen Quote abgeleitete Anteil enthält das zusätzliche Viertel"
      (final == base.quota + mkRat 1 4 && final ≤ 1)
  | _,_ => gap quarterSource "Gesetzliche Ausgangsquote einschließlich relevanter Ausschlüsse und ihr Zusammenwirken mit dem zusätzlichen Viertel sind für diese Erbfolge geklärt"]

def LegalShareReview.rules (f : LegalShareReview) (d : DeathContext) : List (Branch String) :=
  let atDeath := some d.estate.fallAt
  let quote := match f.finalQuota d with
    | some value => s!"Der gesetzliche Zugewinnausgleich trägt die endgültige Ehegattenquote von {value}."
    | none => "Der Zugewinnausgleich wirkt über die Erbfolge. Die konkrete Gesamtquote bleibt der zugeordneten erbrechtlichen Berechnung vorbehalten."
  [emit "marital-gain-settlement-by-statutory-inheritance-share" d.estate.estate quote
    [quarterSource] (f.statutoryRoute d quarterSource) atDeath,
   emit "confirmed-additional-inheritance-quarter" d.estate.estate
    "Die gesetzliche Ausgangsquote erhöht sich in dieser Erbfolgelage um ein Viertel der Erbschaft."
    [quarterSource] (f.increasedByAdditionalQuarter d) atDeath,
   emit "statutory-inheritance-adjustment-independent-of-actual-gain" d.estate.estate
    "Ob tatsächlich Zugewinn erzielt wurde, ändert den gesetzlichen erbrechtlichen Ausgleichsweg nicht."
    [gainIndependenceSource] (f.statutoryRoute d gainIndependenceSource) atDeath]

structure NoInheritanceAndNoLegacy where
  marriage : Key
  estate : String
  person : String
  heir : Evidence := .unknown
  legacy : Evidence := .unknown
  deriving Repr

def NoInheritanceAndNoLegacy.monetaryRoute (f : NoInheritanceAndNoLegacy) (d : DeathContext) : Guard :=
  let source := monetaryClaimSource
  .all [d.bound source,
    .check "Erbeinsetzung und Vermächtnis sind für den überlebenden Ehegatten und denselben Erbfall ermittelt"
      (f.marriage == d.regime.marriage.marriage && f.estate == d.estate.estate && f.person == d.survivor),
    .deny (fact source "Der überlebende Ehegatte ist Erbe geworden" f.heir),
    .deny (fact source "Dem überlebenden Ehegatten steht ein Vermächtnis zu" f.legacy)]

def NoInheritanceAndNoLegacy.rule (f : NoInheritanceAndNoLegacy) (d : DeathContext) : Branch String :=
  emit "monetary-gain-equalization-if-survivor-is-neither-heir-nor-legatee" d.estate.estate
    "Der überlebende Ehegatte kann den konkreten Zugewinnausgleich nach §§ 1373 bis 1383 und 1390 verlangen."
    [monetaryClaimSource] (f.monetaryRoute d) (some d.estate.fallAt)

inductive EntitledCompulsoryShare where
  | survivingSpouse (established : Evidence)
  | other (person : String) (established : Evidence)
  deriving Repr

def NoInheritanceAndNoLegacy.compulsoryRule (f : NoInheritanceAndNoLegacy) (d : DeathContext)
    (p : EntitledCompulsoryShare) : Branch String :=
  let source := unraisedCompulsorySource
  let (who,entitled) := match p with
    | .survivingSpouse e => (d.survivor,fact source "Dieser überlebende Ehegatte ist pflichtteilsberechtigt" e)
    | .other who e => (who,.all [.check "Die andere konkret pflichtteilsberechtigte Person ist bezeichnet"
        (!who.isEmpty && who != d.survivor && who != d.deceased),
      fact source "Ein Pflichtteil steht dieser Person in demselben Erbfall zu" e])
  emit "compulsory-portion-computation-uses-unincreased-spousal-share" who
    "Für diesen Pflichtteil ist die nicht nach § 1371 Absatz 1 erhöhte gesetzliche Ehegattenquote maßgeblich."
    [source] (.all [f.monetaryRoute d,entitled]) (some d.estate.fallAt)

inductive WaiverKind where
  | statutoryInheritance | compulsoryShare
  deriving Repr

structure WaiverAgreement where
  marriage : Key
  id : String
  survivor : String
  decedent : String
  kind : WaiverKind
  effective : Event
  legallyEffectiveForThisSuccession : Evidence := .unknown
  deriving Repr

inductive WaiverRecord where
  | absent (confirmed : Evidence)
  | established (contract : WaiverAgreement) (noOtherWaiverKnown : Evidence)
  | unknown | disputed
  deriving Repr

def WaiverAgreement.applies (w : WaiverAgreement) (d : DeathContext) : Guard := .all [
  .check "Verzichtsvertrag betrifft dieselben Ehegatten und dieselbe Erbfolge"
    (w.marriage == d.regime.marriage.marriage && w.survivor == d.survivor && w.decedent == d.deceased && !w.id.isEmpty),
  w.effective.byCutoff waiverSource "Der vertragliche Verzicht war bis zum Erbfall rechtlich wirksam" d.estate.fallAt,
  fact waiverSource (match w.kind with
    | .statutoryInheritance => "Der überlebende Ehegatte hat durch wirksamen Vertrag auf sein gesetzliches Erbrecht verzichtet"
    | .compulsoryShare => "Der überlebende Ehegatte hat durch wirksamen Vertrag auf seinen Pflichtteil verzichtet")
    w.legallyEffectiveForThisSuccession]

def WaiverRecord.bars (w : WaiverRecord) (d : DeathContext) : Guard :=
  match w with
  | .absent .yes => fact waiverSource "Ein für diesen Erbfall wirksamer vertraglicher Verzicht ist vorhanden" .no
  | .absent .disputed | .disputed => fact waiverSource "Das Bestehen eines wirksamen Verzichts ist streitig" .disputed
  | .absent _ | .unknown => gap waiverSource "Die Verzichtslage ist für den bezeichneten Erbfall vollständig geklärt"
  | .established a complete =>
    if a.marriage == d.regime.marriage.marriage && a.survivor == d.survivor && a.decedent == d.deceased then
      let g := a.applies d
      if g.established false && complete != .yes then gap waiverSource "Weitere wirksame Verzichtsvereinbarungen sind geprüft"
      else g
    else gap waiverSource "Der Verzichtsbefund ist der richtigen Ehe und Erbfolge zugeordnet"

structure RenunciationReview where
  marriage : Key
  estate : String
  survivor : String
  renunciation : Event
  legallyActedToRenounceThisInheritance : Evidence := .unknown
  waiver : WaiverRecord := .unknown
  deriving Repr

def RenunciationReview.bound (a : RenunciationReview) (d : DeathContext) (source : String) : Guard := .all [
  d.bound source,
  .check "Ausschlagung betrifft genau diesen Nachlass und genau den überlebenden Ehegatten"
    (a.marriage == d.regime.marriage.marriage && a.estate == d.estate.estate && a.survivor == d.survivor),
  a.renunciation.byCutoff source "Die Ausschlagung dieser Erbschaft wurde erklärt" d.estate.asOf,
  fact source "Die Ausschlagung gerade dieses Anfalls ist rechtlich wirksam" a.legallyActedToRenounceThisInheritance,
  match a.renunciation.time with
  | some time => .check "Die rechtlich wirksame Ausschlagung erfolgte seit dem Erbfall" (d.estate.fallAt ≤ time)
  | none => gap source "Die Ausschlagung ist dem Erbfall zeitlich zugeordnet"]

def RenunciationReview.compulsoryRoute (a : RenunciationReview) (d : DeathContext)
    (retained : NoInheritanceAndNoLegacy) : Guard :=
  .all [a.bound d renunciationSource,retained.monetaryRoute d,.deny (a.waiver.bars d)]

def RenunciationReview.rules (a : RenunciationReview) (d : DeathContext)
    (retained : NoInheritanceAndNoLegacy) : List (Branch String) :=
  [emit "renouncing-spouse-may-claim-compulsory-portion-alongside-equalization" a.survivor
    "Bei wirksamer Ausschlagung kann der Ehegatte neben dem Zugewinnausgleich den Pflichtteil auch nach der besonderen gesetzlichen Grundlage verlangen."
    [renunciationSource] (a.compulsoryRoute d retained) a.renunciation.time,
   emit "prior-contractual-waiver-bars-renunciation-route" a.survivor
    "Der wirksame vertragliche Erb- oder Pflichtteilsverzicht schließt den besonderen Pflichtteilsweg nach Ausschlagung aus."
    [waiverSource] (.all [a.bound d waiverSource,a.waiver.bars d]) a.renunciation.time]

structure EducationSupport where
  marriage : Key
  estate : String
  recipient : String
  trainingExtent : String
  descendantOfTheDecedentAndEntitledToInherit : Evidence := .unknown
  descendantFromOutsideThisMarriage : Evidence := .unknown
  recipientNeedsMeansInThisExtent : Evidence := .unknown
  trainingIsAppropriate : Evidence := .unknown
  costsWithinTheAdditionalQuarterStillAvailable : Evidence := .unknown
  deriving Repr

def EducationSupport.heirEligibility (a : EducationSupport) (f : LegalShareReview) : Guard :=
  let source := educationSource
  let claimsEligible := fact source "Der konkret bezeichnete Abkömmling des Erblassers ist erbberechtigt"
    a.descendantOfTheDecedentAndEntitledToInherit
  match f.caseData.family.person a.recipient with
  | none => .all [claimsEligible,gap source "Ein Erbfähigkeitsbefund zur Person im konkret bezeichneten Erbfall liegt vor"]
  | some person =>
    let capacity := person.capable f.caseData.context
    if a.descendantOfTheDecedentAndEntitledToInherit == .yes && capacity.established false then
      .all [claimsEligible,.deny capacity,
        .fact "Die für diese Person behauptete Erbberechtigung widerspricht der belegten fehlenden Erbfähigkeit zum Erbfall"
          .disputed [source]]
    else .all [claimsEligible,capacity]

def EducationSupport.owed (a : EducationSupport) (d : DeathContext) (f : LegalShareReview) : Guard :=
  let source := educationSource
  .all [f.increasedByAdditionalQuarter d,
    .check "Ausbildungsbedarf betrifft denselben Erbfall und einen genau bezeichneten Abkömmling"
      (a.marriage == d.regime.marriage.marriage && a.estate == d.estate.estate &&
        !a.recipient.isEmpty && a.recipient != d.survivor && a.recipient != d.deceased && !a.trainingExtent.isEmpty),
    a.heirEligibility f,
    fact source "Er stammt nicht aus der durch den Tod aufgelösten Ehe" a.descendantFromOutsideThisMarriage,
    fact source "Er bedarf der Mittel für die Ausbildung im geprüften Umfang" a.recipientNeedsMeansInThisExtent,
    fact source "Die konkret erörterte Ausbildung ist angemessen" a.trainingIsAppropriate,
    fact source "Der vorgesehene Beitrag ist im verbleibenden zusätzlich gewährten Viertel gedeckt"
      a.costsWithinTheAdditionalQuarterStillAvailable]

def EducationSupport.rule (a : EducationSupport) (d : DeathContext) (f : LegalShareReview) : Branch String :=
  emit "survivor-owes-appropriate-education-from-additional-quarter" a.recipient
    "Der überlebende Ehegatte muss dem bezeichneten bedürftigen Abkömmling im geprüften Umfang aus dem zusätzlichen Viertel Mittel zu angemessener Ausbildung gewähren."
    [educationSource] (a.owed d f) (some d.estate.fallAt)

structure OtherTermination where
  endOfRegime : EndOfRegime
  endedForReasonOtherThanDeath : Evidence := .unknown
  deriving Repr

def OtherTermination.equalization (a : OtherTermination) (r : Regime) : Guard := .all [
  a.endOfRegime.equalizationApplies r,
  fact nonDeathSource "Der Güterstand wurde auf andere Weise als durch den Tod eines Ehegatten beendet"
    a.endedForReasonOtherThanDeath]

def OtherTermination.rule (a : OtherTermination) (r : Regime) : Branch String :=
  emit "monetary-gain-equalization-at-termination-without-death" a.endOfRegime.docket
    "Wegen der Beendigung des Güterstands außerhalb eines Todesfalls richtet sich der Ausgleich nach §§ 1373 bis 1390."
    [nonDeathSource] (a.equalization r) a.endOfRegime.ended.time

end GermanLegalLean.BGB.AccruedGainsAtTermination
