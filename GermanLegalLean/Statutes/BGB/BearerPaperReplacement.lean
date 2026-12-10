import GermanLegalLean.Statutes.BGB.BearerDebtPerformance

namespace GermanLegalLean.BGB.BearerPaperReplacement

open BearerDebtInstruments BearerDebtPerformance
open SuretyAgreement (fact gap followedBy)
open PerformanceBreach (Occurrence)
open Obligations (Datum)

abbrev replacementSource := "bgb.798.1.damaged-or-disfigured-instrument-can-be-replaced-against-surrender"
abbrev replacementCostSource := "bgb.798.2.holder-bears-and-advances-replacement-costs"

inductive Deterioration where
  | damage | disfigurement
  deriving Repr

structure Damage where
  key : Key
  changed : Occurrence
  kind : Deterioration
  assessedAt : Tick
  actuallyDeteriorated : Evidence := .unknown
  suitableBeforeThisDeterioration : Evidence := .unknown
  noLongerCirculatesBecauseOfThatDeterioration : Evidence := .unknown
  materialContentStillRecognizableWithCertainty : Evidence := .unknown
  identificationMarksStillRecognizableWithCertainty : Evidence := .unknown
  afterIssuanceIfAtSameTime : Evidence := .unknown
  deriving Repr

def Damage.qualifies (d : Damage) (b : Instrument) (c : Circulation) (asOf : Tick) : Guard :=
  let src := replacementSource
  if d.key != b.key || d.assessedAt != asOf then
    gap src "Beschädigung oder Verunstaltung der konkret bezeichneten Schuldverschreibung im maßgeblichen Zeitpunkt"
  else .all [
    c.binds b asOf,
    d.changed.observed asOf "Zeitlich belegter konkreter Zustand der beschädigten oder verunstalteten Urkunde" [src],
    followedBy b.signedAt d.changed d.afterIssuanceIfAtSameTime src,
    fact src (match d.kind with | .damage => "Die bezeichnete Urkunde ist beschädigt" | .disfigurement => "Die bezeichnete Urkunde ist verunstaltet")
      d.actuallyDeteriorated,
    fact src "Die konkrete Urkunde war vor der Beschädigung oder Verunstaltung zum Umlauf geeignet"
      d.suitableBeforeThisDeterioration,
    fact src "Gerade diese Beschädigung oder Verunstaltung nimmt der Urkunde ihre Umlaufeignung"
      d.noLongerCirculatesBecauseOfThatDeterioration,
    fact src "Der wesentliche Inhalt dieser Originalurkunde ist noch mit Sicherheit erkennbar"
      d.materialContentStillRecognizableWithCertainty,
    fact src "Die Unterscheidungsmerkmale genau dieser Urkunde sind noch mit Sicherheit erkennbar"
      d.identificationMarksStillRecognizableWithCertainty]

structure ReplacementTender where
  key : Key
  byHolder : String
  toIssuer : String
  act : Occurrence
  kind : HandoverKind
  originalWasGrantedOrProperlyOfferedForThisReplacement : Evidence := .unknown
  appliesAtAssessment : Evidence := .unknown
  afterRequestIfAtSameTime : Evidence := .unknown
  deriving Repr

structure Demand where
  key : Key
  holder : Holding
  toIssuer : String
  asserted : Occurrence
  legallyActsInTheHoldersPositionForThisDocument : Evidence := .unknown
  requestsReplacementOfThisExactOriginal : Evidence := .unknown
  surrender : Option ReplacementTender := none
  deriving Repr

def Demand.entitled (r : Demand) (b : Instrument) (c : Circulation) (d : Damage) (asOf : Tick) : Guard :=
  if r.key != b.key || r.toIssuer != b.key.issuer then
    gap replacementSource "Ersatzverlangen wegen genau dieser Urkunde an den richtigen Aussteller"
  else .all [
    r.asserted.observed asOf "Konkretes Ersatzverlangen des Inhabers" [replacementSource],
    d.qualifies b c r.asserted.atTime,
    r.holder.actual b r.asserted.atTime replacementSource,
    fact replacementSource "Für genau diese Urkunde tritt die handelnde Person nachgewiesen in der rechtlich maßgeblichen Inhaberrolle auf"
      r.legallyActsInTheHoldersPositionForThisDocument,
    fact replacementSource "Der Inhaber verlangt vom Aussteller Ersatz für genau diese Urkunde"
      r.requestsReplacementOfThisExactOriginal]

def Demand.surrenderedOrOffered (r : Demand) (b : Instrument) (asOf : Tick) : Guard :=
  match r.surrender with
  | some s =>
    if s.key != b.key || s.byHolder != r.holder.holder || s.toIssuer != b.key.issuer then
      gap replacementSource "Aushändigung der beschädigten Originalurkunde durch den richtigen Inhaber an den Aussteller"
    else .all [
      s.act.observed asOf (match s.kind with
        | .actual => "Konkrete tatsächliche Aushändigung der beschädigten Urkunde"
        | .tender => "Angebot der Aushändigung Zug um Zug gegen die Ersatzurkunde") [replacementSource],
      followedBy r.asserted s.act s.afterRequestIfAtSameTime replacementSource,
      fact replacementSource "Genau dieses Original wird zum Ersatz tatsächlich ausgehändigt oder ordnungsgemäß Zug um Zug angeboten"
        s.originalWasGrantedOrProperlyOfferedForThisReplacement,
      fact replacementSource "Der konkret belegte Vorgang gilt zum Prüfzeitpunkt noch für das bezeichnete Ersatzverlangen" s.appliesAtAssessment]
  | none => gap replacementSource "Aushändigung oder konkretes Angebot zu diesem Ersatzverlangen"

def Demand.dueAgainstSurrender (r : Demand) (b : Instrument) (c : Circulation) (d : Damage) (asOf : Tick) : Guard :=
  .all [r.entitled b c d asOf,r.surrenderedOrOffered b asOf]

def Demand.costBurden (r : Demand) (b : Instrument) (c : Circulation) (d : Damage) (asOf : Tick) : Guard :=
  r.entitled b c d asOf

structure ReplacementEstimate where
  key : Key
  demand : String
  holder : String
  measureAssessed : Evidence := .unknown
  amount : Datum Nat := .unknown
  deriving Repr

def ReplacementEstimate.advance (e : ReplacementEstimate) (r : Demand) (b : Instrument)
    (c : Circulation) (d : Damage) (asOf : Tick) : Guard × Option Nat :=
  let src := replacementCostSource
  if e.key != b.key || e.demand != r.asserted.name || e.holder != r.holder.holder then
    (gap src "Belegte Kosten derselben Ersatzurkunde und desselben Verlangens des Inhabers",none)
  else
    let g := Guard.all [
      r.costBurden b c d asOf,
      fact src "Bezifferung erfasst die rechtlich einschlägigen Kosten für Erteilung dieser Ersatzurkunde"
        e.measureAssessed,
      e.amount.checked "Berechneter Vorschuss für dieses Ersatzverlangen" [src] (fun _ => .top)]
    (g, if g.established then e.amount.value? else none)

end GermanLegalLean.BGB.BearerPaperReplacement
