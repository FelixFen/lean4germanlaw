import GermanLegalLean.Statutes.BGB.CommunityLiquidationAssets
import GermanLegalLean.Statutes.BGB.IntestateSuccession

namespace GermanLegalLean.BGB.ContinuedCommunityEntry

open FamilySupport CommunityAssetHoldings MarriageContractEffects
open KinshipAndParentage (Event)
open Std.Internal (Rat)

abbrev estateShareSource := "bgb.1482.1.deceased-spouses-community-share-enters-estate"
abbrev ordinarySuccessionSource := "bgb.1482.2.ordinary-inheritance-law-applies"
abbrev agreementSource := "bgb.1483.1.1.spouses-can-provide-for-continued-community"
abbrev eligibilitySource := "bgb.1483.1.2.joint-descendants-called-on-intestacy-participate"
abbrev shareOutsideSource := "bgb.1483.1.3.deceased-spouses-community-share-excluded-from-estate"
abbrev estateRestSource := "bgb.1483.1.3.otherwise-ordinary-inheritance-law-applies"
abbrev nonCommonSource := "bgb.1483.2.1.non-common-descendant-rights-computed-as-without-continuation"

structure DeathOfSpouse where
  former : Community
  assessedAt : Tick
  whoDied : String
  survivor : String
  estateId : String
  died : Event
  endedExactlyThisMarriage : Evidence := .unknown
  formerCommunityContinuedUntilDeath : Evidence := .unknown
  earlierCommunityRecordedBeforeDeathWithinSameTick : Evidence := .unknown
  deriving Repr

def DeathOfSpouse.mark (r : DeathOfSpouse) (source : String) : Guard := .all [
  .check "Die verstorbene und überlebende Person sind die verschiedenen Ehegatten derselben Gütergemeinschaft"
    (!r.estateId.isEmpty && r.former.marriage.contains r.whoDied && r.former.marriage.contains r.survivor &&
      r.whoDied != r.survivor && r.assessedAt ≤ r.former.agreement.contract.asOf),
  r.former.active source,
  r.died.byCutoff source "Der Tod des bezeichneten Ehegatten ist zum Bewertungszeitpunkt eingetreten" r.assessedAt,
  (match r.died.time with
  | some died =>
    if r.former.reviewedAt == died then fact source "Die frühere Gütergemeinschaft bestand innerhalb derselben Zeitmarke noch vor dem Tod"
      r.earlierCommunityRecordedBeforeDeathWithinSameTick
    else .check "Der beurkundete Bestand der Gütergemeinschaft liegt vor diesem Todesereignis" (r.former.reviewedAt < died)
  | none => gap source "Bestand der ehelichen Gütergemeinschaft und Todeszeitpunkt sind einander zugeordnet"),
  fact source "Der konkrete Tod hat dieselbe zu diesem Zeitpunkt noch bestehende Ehe aufgelöst"
    r.endedExactlyThisMarriage,
  fact source "Die bezeichnete eheliche Gütergemeinschaft bestand bis unmittelbar vor Auflösung dieser Ehe fort"
    r.formerCommunityContinuedUntilDeath]

inductive ContinuationInstrument where
  | agreed (document : OperativeAgreement) (coversExactlyThisFormerCommunity : Evidence)
      (genuinelyProvidesContinuationOnDeath : Evidence)
  | none (completeSearchForThisMarriage : Evidence)
  | unknown | disputed
  deriving Repr

def ContinuationInstrument.binding (a : ContinuationInstrument) (r : DeathOfSpouse) : Guard :=
  let source := agreementSource
  match a with
  | .agreed doc forThis present =>
    if doc.contract.marriage == r.former.marriage then
      let operative := match r.died.time with
        | some died => doc.applies died source
        | Option.none => gap source "Maßgeblicher Todeszeitpunkt und Wirksamkeit des Ehevertrags sind einander zugeordnet"
      .all [operative,
        fact source "Die bezeichnete Regelung betrifft die Fortsetzung gerade dieser ehelichen Gütergemeinschaft" forThis,
        fact source "Der konkrete Ehevertrag sieht die Fortsetzung für diesen Todesfall zwischen dem Überlebenden und den gemeinschaftlichen Abkömmlingen vor"
          present]
    else gap source "Die vorgelegte Fortsetzungsvereinbarung stammt aus dem Ehevertrag genau dieser Ehe"
  | .none .yes => .bottom
  | .none .disputed | .disputed => fact source "Bestand oder Inhalt einer Fortsetzungsvereinbarung ist streitig" .disputed
  | _ => gap source "Eine wirksame ehevertragliche Fortsetzungsregelung für diese Ehe ist geprüft"

def mayAgreeOnFutureContinuation (c : Community) : Branch String :=
  emit "ehegatten-duerfen-fortsetzung-fuer-todesfall-ehevertraglich-regeln" c.agreement.contract.id
    "Den Ehegatten steht für ihre Gütergemeinschaft die ehevertragliche Vereinbarung einer Fortsetzung für den ersten Todesfall offen."
    [agreementSource] (c.active agreementSource) (some c.reviewedAt)

structure Descendant where
  person : String
  legallyDescendsFromDeceased : Evidence := .unknown
  legallyDescendsFromSurvivor : Evidence := .unknown
  separatelyEstablishedWouldBeCalledOnIntestacy : Evidence := .unknown
  deriving Repr

def Descendant.identified (d : Descendant) (r : DeathOfSpouse) : Guard := .check
  "Der bezeichnete Abkömmling ist von beiden Ehegatten verschieden"
  (!d.person.isEmpty && d.person != r.whoDied && d.person != r.survivor)

inductive IntestacyFile where
  | computed (facts : IntestateSuccession.Facts) (concernsSuccessionWithoutContinuation : Evidence)
  | individuallyChecked
  deriving Repr

structure DescendantRoster where
  candidates : List Descendant
  file : IntestacyFile
  exhaustiveForThisSuccession : Evidence := .unknown
  deriving Repr

def descendanceEvidence (entries : List Evidence) : Evidence :=
  let positive := entries.contains .yes
  let negative := entries.contains .no
  if entries.contains .disputed || (positive && negative) then .disputed
  else if positive then .yes else if negative then .no else .unknown

def DescendantRoster.record (r : DescendantRoster) (person : String) : Option Descendant :=
  let records := r.candidates.filter (·.person == person)
  if records.isEmpty then none else some ⟨person,
    descendanceEvidence (records.map (·.legallyDescendsFromDeceased)),
    descendanceEvidence (records.map (·.legallyDescendsFromSurvivor)),
    descendanceEvidence (records.map (·.separatelyEstablishedWouldBeCalledOnIntestacy))⟩

def DescendantRoster.records (r : DescendantRoster) : List Descendant :=
  (r.candidates.map (·.person)).eraseDups.filterMap r.record

def DescendantRoster.calculationMatches (r : DescendantRoster) (frame : DeathOfSpouse) : Guard :=
  match r.file with
  | .computed facts applicable =>
    let c := facts.context
    if c.decedent == frame.whoDied && c.estate == frame.estateId && frame.died.time == some c.fallAt &&
        c.asOf == frame.assessedAt then
      fact eligibilitySource "Die gesetzliche Erbfolgeberechnung bezieht sich auf denselben Erbfall ohne fortgesetzte Gütergemeinschaft"
        applicable
    else gap eligibilitySource "Die gesetzliche Erbfolgeberechnung ist genau diesem Todesfall und Nachlass zugeordnet"
  | .individuallyChecked => .top

def DescendantRoster.eligible (r : DescendantRoster) (frame : DeathOfSpouse) (d : Descendant) : Guard :=
  let source := eligibilitySource
  .all [d.identified frame,
    fact source "Die Person ist rechtlich Abkömmling des verstorbenen Ehegatten" d.legallyDescendsFromDeceased,
    fact source "Die Person ist rechtlich auch Abkömmling des überlebenden Ehegatten" d.legallyDescendsFromSurvivor,
    r.calculationMatches frame,
    match r.file with
    | .individuallyChecked =>
      fact source "Diese Person wäre für den konkreten Erbfall nach gesetzlicher Erbfolge als Erbe berufen"
        d.separatelyEstablishedWouldBeCalledOnIntestacy
    | .computed f _ =>
      match f.shares with
      | some shares =>
        let called := shares.any fun s => s.person == d.person
        let separate := d.separatelyEstablishedWouldBeCalledOnIntestacy
        if separate == .disputed || (called && separate == .no) || (!called && separate == .yes) then
          fact source "Gesonderter ausdrücklicher Berufungsbefund und konkret berechnete gesetzliche Erbfolge sind für diese Person streitig"
            .disputed
        else .check "Die vollständig berechnete gesetzliche Erbfolge führt diese Person als berufenen Erben" called
      | none => gap source "Eine vollständige gesetzliche Erbfolge für diesen Erbfall ist berechnet"]

def DescendantRoster.atLeastOne (r : DescendantRoster) (frame : DeathOfSpouse) : Guard :=
  .any (r.records.map (r.eligible frame ·) ++ [
      if r.exhaustiveForThisSuccession == .yes then .bottom
      else if r.exhaustiveForThisSuccession == .disputed then
        fact eligibilitySource "Vollständigkeit des Verzeichnisses der Abkömmlinge ist streitig" .disputed
      else gap eligibilitySource "Der Kreis der in Betracht kommenden gemeinschaftlichen Abkömmlinge ist für diesen Erbfall vollständig erschlossen"])

structure ContinuationReview where
  death : DeathOfSpouse
  agreement : ContinuationInstrument
  roster : DescendantRoster
  deriving Repr

def ContinuationReview.initiallyProvided (r : ContinuationReview) : Guard :=
  .all [r.death.mark agreementSource,r.agreement.binding r.death,r.roster.atLeastOne r.death]

def ContinuationReview.continued (r : ContinuationReview) (effectiveRefusal : Guard) : Guard :=
  .all [r.initiallyProvided,.deny effectiveRefusal]

def ContinuationReview.ordinary (r : ContinuationReview) (effectiveRefusal : Guard) : Guard :=
  .all [r.death.mark estateShareSource,.any [.deny r.initiallyProvided,effectiveRefusal]]

def ContinuationReview.individual (r : ContinuationReview) (candidate : Descendant) (effectiveRefusal : Guard) : Guard :=
  .all [r.continued effectiveRefusal,
    match r.roster.record candidate.person with
    | some known => r.roster.eligible r.death known
    | none => gap eligibilitySource "Die konkrete Person ist im zur Fortsetzung gehörenden Verzeichnis der Abkömmlinge zugeordnet"]

def ContinuationReview.ordinaryOutside (r : ContinuationReview) (other : Descendant) (effectiveRefusal : Guard) : Guard :=
  .all [r.continued effectiveRefusal,
    match r.roster.record other.person with
    | some known => .all [known.identified r.death,
      fact nonCommonSource "Die bezeichnete Person ist rechtlich Abkömmling des verstorbenen Ehegatten" known.legallyDescendsFromDeceased,
      .deny (fact nonCommonSource "Die betreffende Person ist rechtlich auch Abkömmling des überlebenden Ehegatten"
        known.legallyDescendsFromSurvivor)]
    | none => gap nonCommonSource "Die konkrete Person ist im zugehörigen Verzeichnis der Abkömmlinge bezeichnet"]

def ContinuationReview.outsideIntestateShare (r : ContinuationReview) (other : Descendant) (effectiveRefusal : Guard) : Option Rat :=
  if (r.ordinaryOutside other effectiveRefusal).established && (r.roster.calculationMatches r.death).established then
    match r.roster.file with
    | .individuallyChecked => none
    | .computed facts _ => do
      let shares ← facts.shares
      return IntestateSuccession.shareSum (shares.filter (fun s => s.person == other.person))
  else none

def ContinuationReview.estateRules (r : ContinuationReview) (effectiveRefusal : Guard) : List (Branch String) :=
  let base := r.death.estateId ++ " / " ++ r.death.whoDied
  let time := r.death.died.time
  [emit "anteil-des-verstorbenen-am-gesamtgut-gehoert-zum-nachlass" base
    "Der Anteil des verstorbenen Ehegatten am ehelichen Gesamtgut fällt in dessen Nachlass."
    [estateShareSource] (r.ordinary effectiveRefusal) time,
   emit "erbrecht-am-verstorbenen-ehegatten-nach-allgemeinen-vorschriften" base
    "Der verstorbene Ehegatte wird nach den allgemeinen erbrechtlichen Vorschriften beerbt."
    [ordinarySuccessionSource] (r.ordinary effectiveRefusal) time,
   emit "ehevertrag-vereinbart-fortgesetzte-guetergemeinschaft" base
    "Der konkret wirksame Ehevertrag ordnet für den Todesfall die Fortsetzung zwischen dem Überlebenden und den gesetzlich berufenen gemeinschaftlichen Abkömmlingen an."
    [agreementSource] (.all [r.death.mark agreementSource,r.agreement.binding r.death]) time,
   emit "guetergemeinschaft-mit-gesetzlich-berufenen-gemeinschaftlichen-abkoemmlingen-fortgesetzt" base
    "Die Gütergemeinschaft wird mit dem Überlebenden und den im konkreten Erbfall gesetzlich berufenen gemeinsamen Abkömmlingen fortgesetzt."
    [eligibilitySource] (r.continued effectiveRefusal) time,
   emit "anteil-des-verstorbenen-wegen-fortsetzung-nicht-im-nachlass" base
    "Der Anteil des verstorbenen Ehegatten am ehelichen Gesamtgut gehört wegen der Fortsetzung nicht zum Nachlass."
    [shareOutsideSource] (r.continued effectiveRefusal) time,
   emit "allgemeine-vorschriften-fuer-uebrigen-nachlass-trotz-fortsetzung" base
    "Für den übrigen Nachlass des verstorbenen Ehegatten gelten weiterhin die allgemeinen erbrechtlichen Vorschriften."
    [estateRestSource] (r.continued effectiveRefusal) time]

def ContinuationReview.participationRules (r : ContinuationReview) (candidate : Descendant)
    (effectiveRefusal : Guard) : List (Branch String) :=
  let subject := r.death.estateId ++ " / " ++ candidate.person
  let share := r.outsideIntestateShare candidate effectiveRefusal
  [emit "konkreter-gemeinschaftlicher-abkoemmling-anteilsberechtigt" subject
    "Der konkret bezeichnete gemeinsame Abkömmling gehört bei gesetzlicher Berufung zum Kreis der anteilsberechtigten Personen dieser fortgesetzten Gütergemeinschaft."
    [eligibilitySource] (r.individual candidate effectiveRefusal) r.death.died.time,
   emit "erbrecht-und-erbteil-anderen-abkoemmlings-ohne-fortsetzungswirkung" subject
    (match share with
     | some quota => s!"Erbrecht und Erbteil des anderen Abkömmlings werden ohne Fortsetzung bestimmt. Der konkret berechnete gesetzliche Anteil beträgt {quota}."
     | none => "Erbrecht und Erbteil des anderen Abkömmlings werden nach den Regeln ohne fortgesetzte Gütergemeinschaft bestimmt.")
    [nonCommonSource] (r.ordinaryOutside candidate effectiveRefusal) r.death.died.time]

end GermanLegalLean.BGB.ContinuedCommunityEntry
