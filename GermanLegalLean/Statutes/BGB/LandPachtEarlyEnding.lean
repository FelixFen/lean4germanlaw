import GermanLegalLean.Statutes.BGB.LandPachtContinuation
import GermanLegalLean.Statutes.BGB.Obligations

namespace GermanLegalLean.BGB.LandPachtEarlyEnding

open AvoidanceGrounds (Moment Observation)
open LandPachtUseChanges (LandMatter MatterRef RelatedAct)
open LandPachtTerms (party)
open PachtContracts (fact gap relate sameMoment)
open Obligations (Datum)

abbrev preservationSource := "bgb.595a.1.1.extraordinary-statutory-notice-right-survives-extension-or-change"
abbrev windingUpSource := "bgb.595a.2.1.agricultural-court-may-direct-winding-up-on-party-application"
abbrev partRentSource := "bgb.595a.2.2.agricultural-court-may-determine-rent-for-extended-part"
abbrev contractContentSource := "bgb.595a.3.1.operative-judicial-order-becomes-contract-content"
abbrev disputeSource := "bgb.595a.3.2.agricultural-court-decides-dispute-over-that-content-on-application"

inductive ChangeKind where
  | extension | modification | newContract | unknown | disputed
  deriving Repr

structure ChangeRecord where
  key : MatterRef
  change : Observation
  kind : ChangeKind
  legallyOperativeForThisContract : Evidence := .unknown
  deriving Repr

structure ExtraordinaryRight where
  key : MatterRef
  holder : String
  legallyExistedAt : Observation
  concreteBasis : String
  extraordinaryWithStatutoryPeriod : Evidence := .unknown
  previouslyExistedIfSharedTime : Evidence := .unknown
  otherwiseStillExercisable : Evidence := .unknown
  deriving Repr

def ExtraordinaryRight.preserved (e : ExtraordinaryRight) (f : LandMatter) (a : ChangeRecord) : Guard :=
  let source := preservationSource
  .all [f.during source,
    .check "Kündigungsberechtigte Partei, Rechtsgrund und Änderung sind derselben Pacht zugeordnet"
      (e.key == f.matter && a.key == f.matter && party f e.holder && !e.concreteBasis.isEmpty),
    e.legallyExistedAt.seen f.lease.asOf "Ursprüngliches gesetzliches Kündigungsrecht derselben Vertragspartei" [source],
    relate f.lease.conclusion e.legallyExistedAt Moment.noLaterThan source
      "Das Kündigungsrecht zu diesem Landpachtvertrag besteht frühestens bei dessen Abschluss",
    fact source ("Für diesen Anlass steht der Partei die außerordentliche Kündigung mit gesetzlicher Frist zu nach " ++ e.concreteBasis)
      e.extraordinaryWithStatutoryPeriod,
    a.change.seen f.lease.asOf "Rechtlich maßgeblicher Änderungs- oder Verlängerungsvorgang" [source],
    relate f.lease.conclusion a.change Moment.noLaterThan source
      "Die Änderung oder Verlängerung betrifft einen zu diesem Zeitpunkt bereits geschlossenen Landpachtvertrag",
    fact source "Der Vorgang ist für gerade den erfassten Landpachtvertrag rechtlich wirksam" a.legallyOperativeForThisContract,
    (match a.kind with
    | .extension | .modification => .top
    | .newContract => .bottom
    | .unknown => gap source "Verlängerung oder Änderung desselben Pachtverhältnisses"
    | .disputed => fact source "Einordnung des Vorgangs als Verlängerung oder Änderung ist streitig" .disputed),
    (match e.legallyExistedAt.when?,a.change.when? with
    | some entitledAt,some changed =>
      if sameMoment entitledAt changed then
        fact source "Das Kündigungsrecht bestand beim Änderungsereignis innerhalb derselben Zeitmarke bereits"
          e.previouslyExistedIfSharedTime
      else .check "Das Kündigungsrecht bestand für diese Partei schon vor dem Änderungsereignis"
        (entitledAt.noLaterThan changed)
    | _,_ => gap source "Zeitbezug zwischen Kündigungsrecht und Änderung"),
    fact source "Abgesehen von der berichteten Vertragsänderung ist das Kündigungsrecht noch ausübbar"
      e.otherwiseStillExercisable]

inductive EndExtent where
  | premature (unmodifiedEnd : Moment) (scheduledEndEstablished : Evidence)
  | part (endedPart : String) (legallyLimitedToPart : Evidence)
  | ordinaryWhole | unknown | disputed
  deriving Repr

structure EndRecord where
  key : MatterRef
  ended : Observation
  legallyOperative : Evidence := .unknown
  extent : EndExtent := .unknown
  partEndsBeforeWholeAtSharedTime : Evidence := .unknown
  deriving Repr

def EndRecord.qualifies (e : EndRecord) (f : LandMatter) : Guard :=
  let source := windingUpSource
  .all [f.scope source,.check "Beendigung ist derselben Landpacht zugeordnet" (e.key == f.matter),
    e.ended.seen f.lease.asOf "Tatsächlich eingetretene und rechtlich geprüfte Beendigung" [source],
    relate f.lease.conclusion e.ended Moment.noLaterThan source "Die Beendigung liegt seit Abschluss der Pacht",
    fact source "Der Beendigungsgrund ist für genau dieses Vertragsverhältnis wirksam geworden" e.legallyOperative,
    match e.extent with
    | .premature scheduled verified => .all [
      fact source "Die ohne diesen Vorgang bestimmte Beendigung ist rechtlich festgestellt" verified,
      match e.ended.when? with
      | some ended => .all [
        .check "Die tatsächliche Beendigung trat vor dem regulären Pachtende ein" (!scheduled.noLaterThan ended),
        match f.lease.interval.ended with
        | some fromFile =>
          if sameMoment fromFile ended then .top
          else fact source "Pachtakte und Beendigungsakte führen verschiedene Zeitpunkte für das Gesamtende an" .disputed
        | none =>
          if (f.lease.interval.includes ended source).established then
            fact source "Für den behaupteten Beendigungszeitpunkt weist eine andere Akte die ganze Pacht als fortbestehend aus" .disputed
          else .top]
      | none => gap source "Zeitpunkt der vorzeitigen Beendigung des Vertrags"]
    | .part endedPart verified => .all [
      .check "Der beendete Teil der Pachtsache ist benannt" !endedPart.isEmpty,
      fact source "Beendigung beschränkt sich rechtlich auf den konkret bezeichneten Teil dieses Vertrags" verified,
      match f.lease.interval.ended,e.ended.when? with
      | some wholeEnd,some partEnd =>
        if sameMoment wholeEnd partEnd then
          fact source "Teilbeendigung lag innerhalb derselben Zeitmarke noch vor dem Gesamtende" e.partEndsBeforeWholeAtSharedTime
        else if wholeEnd.noLaterThan partEnd then
          fact source "Das belegte Gesamtende liegt vor der behaupteten getrennten Teilbeendigung" .disputed
        else .top
      | _,_ => .top]
    | .ordinaryWhole => .bottom
    | .unknown => gap source "Vorzeitige oder teilweise Beendigung des konkret geprüften Landpachtvertrags"
    | .disputed => fact source "Rechtlicher Umfang der Beendigung ist streitig" .disputed]

structure PartialContinuation where
  key : MatterRef
  part : String
  continuation : Observation
  legallyContinuesOnlyThisPart : Evidence := .unknown
  deriving Repr

def PartialContinuation.qualifies (p : PartialContinuation) (f : LandMatter) : Guard :=
  let source := partRentSource
  .all [f.scope source,.check "Betroffener Teil ist genau dieser Landpacht zugeordnet" (p.key == f.matter && !p.part.isEmpty),
    p.continuation.seen f.lease.asOf "Rechtlich bindende Verlängerung für den konkret bezeichneten Teil" [source],
    relate f.lease.conclusion p.continuation Moment.noLaterThan source "Die Verlängerung liegt seit dem Vertragsabschluss",
    fact source "Die rechtlich maßgebliche Fortsetzung ist auf genau diesen Teil der Pachtsache beschränkt"
      p.legallyContinuesOnlyThisPart]

structure AgriculturalCourt where
  key : MatterRef
  court : String
  responsibleForThisMatter : Evidence := .unknown
  deriving Repr

def AgriculturalCourt.competent (j : AgriculturalCourt) (f : LandMatter) (source : String) : Guard := .all [
  f.scope source,.check "Landwirtschaftsgericht und Pachtstreit sind konkret bezeichnet" (j.key == f.matter && !j.court.isEmpty),
  fact source "Das benannte Gericht ist für diese Landpachtsache das zuständige Landwirtschaftsgericht"
    j.responsibleForThisMatter]

structure Filing where
  application : RelatedAct
  requestedMeasure : String
  addressesThisMeasure : Evidence := .unknown
  filedAsPartyToThisPacht : Evidence := .unknown
  alreadyIssuedOrder : Option String := none
  deriving Repr

def Filing.forMeasure (a : Filing) (j : AgriculturalCourt) (f : LandMatter) (measure source : String) : Guard :=
  .all [j.competent f source,
    .check "Der Antrag ist von einer Vertragspartei für die konkret bezeichnete Maßnahme gestellt"
      (party f a.application.actor && a.requestedMeasure == measure && !measure.isEmpty),
    a.application.applies f a.application.actor j.court source "Konkreter Antrag beim zuständigen Landwirtschaftsgericht",
    relate f.lease.conclusion a.application.event Moment.noLaterThan source
      "Bei Abgabe dieses Antrags ist das konkret betroffene Landpachtverhältnis bereits abgeschlossen",
    fact source "Die antragstellende Person handelt für genau dieses Rechtsverhältnis als Vertragspartei"
      a.filedAsPartyToThisPacht,
    fact source "Der Antrag dieser Partei betrifft genau diese gerichtliche Maßnahme" a.addressesThisMeasure]

def windingUpAvailable (f : LandMatter) (e : EndRecord) (j : AgriculturalCourt) (a : Filing) (measure : String) : Guard :=
  .all [e.qualifies f,a.forMeasure j f measure windingUpSource]

def partRentAvailable (f : LandMatter) (p : PartialContinuation) (j : AgriculturalCourt) : Guard :=
  .all [p.qualifies f,j.competent f partRentSource]

inductive ProposedOrder where
  | windingUp (ending : EndRecord) (request : Filing) (measure : String)
  | partRent (continuation : PartialContinuation) (amountCents : Datum Nat) (unit : String)
  deriving Repr

def ProposedOrder.authorized (p : ProposedOrder) (f : LandMatter) (j : AgriculturalCourt) : Guard :=
  match p with
  | .windingUp ending request measure => windingUpAvailable f ending j request measure
  | .partRent continuation _ _ => partRentAvailable f continuation j

def ProposedOrder.observation (p : ProposedOrder) : Observation :=
  match p with | .windingUp ending _ _ => ending.ended | .partRent continuation _ _ => continuation.continuation

private def atOrBefore (first next : Observation) (shared : Evidence) (source label : String) : Guard :=
  match first.when?,next.when? with
  | some earlier,some later =>
    if sameMoment earlier later then fact source label shared
    else .check label (earlier.noLaterThan later)
  | _,_ => gap source label

structure Order where
  court : AgriculturalCourt
  proposed : ProposedOrder
  identifier : String
  clause : String
  issued : Observation
  legallyBindsTheseParties : Evidence := .unknown
  actualContentsAreAttributed : Evidence := .unknown
  measureEventPrecedesOrderIfSharedTime : Evidence := .unknown
  applicationPrecedesOrderIfSharedTime : Evidence := .unknown
  deriving Repr

private def Order.proposedPartRent (o : Order) (f : LandMatter) : Guard × Option Nat :=
  match o.proposed with
  | .partRent part amount unit =>
    let g := Guard.all [partRentAvailable f part o.court,
      .check "Bemessungszeitraum zum konkret bestimmten Pachtbetrag ist benannt" !unit.isEmpty,
      amount.checked "Bezeichneter Pachtbetrag in Cent für genau diesen fortgesetzten Teil" [partRentSource]
        (fun _ => .top)]
    (g,if g.established then amount.value? else none)
  | .windingUp _ _ _ => (.bottom,none)

def Order.becomesContent (o : Order) (f : LandMatter) : Guard :=
  let source := contractContentSource
  .all [o.proposed.authorized f o.court,
    .check "Anordnung und ihr konkret angeordneter Vertragsinhalt sind bezeichnet" (!o.identifier.isEmpty && !o.clause.isEmpty),
    o.issued.seen f.lease.asOf "Dokumentierte Anordnung des zuständigen Landwirtschaftsgerichts" [source],
    atOrBefore o.proposed.observation o.issued o.measureEventPrecedesOrderIfSharedTime source
      "Der maßgebliche Beendigungs- oder Fortsetzungsvorgang liegt bei der Anordnung vor",
    (match o.proposed with
    | .windingUp _ application _ => atOrBefore application.application.event o.issued o.applicationPrecedesOrderIfSharedTime source
        "Die Anordnung folgt dem nachgewiesenen, ihr zugeordneten Antrag"
    | .partRent _ _ _ => (o.proposedPartRent f).1),
    fact source "Zuordnung des konkreten Inhalts zu gerade dieser Anordnung ist belegt" o.actualContentsAreAttributed,
    fact source "Die konkret bezeichnete Anordnung wirkt im beurteilten Zeitpunkt unter diesen Vertragsparteien"
      o.legallyBindsTheseParties]

def Order.bindingPartRent (o : Order) (f : LandMatter) : Guard × Option Nat :=
  let (specified,amount) := o.proposedPartRent f
  let g := Guard.all [o.becomesContent f,specified]
  (g,if g.established then amount else none)

structure ContentDispute where
  court : AgriculturalCourt
  contestedClause : String
  application : Filing
  aboutThisContractContent : Evidence := .unknown
  orderPrecedesApplicationIfSharedTime : Evidence := .unknown
  deriving Repr

def ContentDispute.courtDecides (d : ContentDispute) (o : Order) (f : LandMatter) : Guard := .all [
  o.becomesContent f,
  .check "Streit betrifft den konkreten, aus der Anordnung übernommenen Vertragsinhalt" (d.contestedClause == o.clause),
  (match d.application.alreadyIssuedOrder with
  | some identifier => .check "Der Antrag bezeichnet genau die konkrete gerichtliche Anordnung" (identifier == o.identifier)
  | none => gap disputeSource "Zuordnung des Antrags zu einer konkret bezeichneten gerichtlichen Anordnung"),
  d.application.forMeasure d.court f d.contestedClause disputeSource,
  atOrBefore o.issued d.application.application.event d.orderPrecedesApplicationIfSharedTime disputeSource
    "Der Antrag über den Vertragsinhalt bezieht sich auf die bereits ergangene Anordnung",
  fact disputeSource "Der Streit zwischen diesen Vertragsparteien betrifft gerade den Inhalt dieser Anordnung"
    d.aboutThisContractContent]

end GermanLegalLean.BGB.LandPachtEarlyEnding
