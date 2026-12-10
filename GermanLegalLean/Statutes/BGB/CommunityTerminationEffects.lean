import GermanLegalLean.Statutes.BGB.CommunityAssetHoldings

namespace GermanLegalLean.BGB.CommunityTerminationEffects

open FamilySupport CommunityAssetHoldings MarriageContractEffects
open KinshipAndParentage (Event)

abbrev endSource := "bgb.1449.1.1.community-ends-upon-final-judicial-decision"
abbrev separateSource := "bgb.1449.1.1.separation-of-property-for-the-future"
abbrev thirdSource := "bgb.1449.2.1.termination-effective-against-third-only-per-1412"

structure JudicialTermination where
  precedingCommunity : Community
  court : String
  docket : String
  order : String
  issued : Event
  becameFinal : Event
  courtCompetentForThisDecision : Evidence := .unknown
  dispositiveOrderTerminatesThisCommunity : Evidence := .unknown
  issuanceAfterBeginningWithinSameTick : Evidence := .unknown
  deriving Repr

def JudicialTermination.issuanceAfterBeginningFor (j : JudicialTermination) (source : String) : Guard :=
  match j.precedingCommunity.agreement.begins.time,j.issued.time with
  | some began,some issued =>
    if began == issued then
      fact source "Die Gütergemeinschaft bestand bei Erlass innerhalb derselben Zeitmarke bereits"
        j.issuanceAfterBeginningWithinSameTick
    else .check "Bei Erlass der Aufhebungsentscheidung bestand bereits die bezeichnete Gütergemeinschaft" (began < issued)
  | _,_ => gap source "Beginn der Gütergemeinschaft und Erlass ihrer Aufhebungsentscheidung sind zeitlich zugeordnet"

def JudicialTermination.endsByFor (j : JudicialTermination) (assessment : Tick) (source : String) : Guard :=
  .all [
    j.precedingCommunity.active source,
    .check "Gericht, Verfahren und Aufhebungsentscheidung sind bezeichnet"
      (!j.court.isEmpty && !j.order.isEmpty && !j.docket.isEmpty && assessment ≤ j.precedingCommunity.agreement.contract.asOf),
    fact source "Das bezeichnete Gericht war für diese Entscheidung zuständig" j.courtCompetentForThisDecision,
    fact source "Der Entscheidungsausspruch hebt die bezeichnete Gütergemeinschaft auf" j.dispositiveOrderTerminatesThisCommunity,
    j.issued.byCutoff source "Die Aufhebungsentscheidung ist innerhalb des Prüfzeitraums erlassen" assessment,
    j.issuanceAfterBeginningFor source,
    j.becameFinal.byCutoff source "Die Aufhebungsentscheidung ist innerhalb des Prüfzeitraums rechtskräftig" assessment,
    (match j.issued.time,j.becameFinal.time with
    | some decision,some final =>
      if j.precedingCommunity.reviewedAt == final then
        gap source "Bisherige Gütergemeinschaft und Eintritt der Rechtskraft sind innerhalb derselben Zeitmarke eingeordnet"
      else if final < j.precedingCommunity.reviewedAt then
        fact source "Die behauptete Rechtskraft liegt vor einem Zeitpunkt des belegten Fortbestands dieser Gütergemeinschaft" .disputed
      else .check "Rechtskraft tritt frühestens mit Erlass dieser Entscheidung ein" (decision ≤ final)
    | _,_ => gap source "Erlass der konkreten Entscheidung und ihre Rechtskraft sind zeitlich zugeordnet")]

def JudicialTermination.issuanceAfterBeginning (j : JudicialTermination) : Guard :=
  j.issuanceAfterBeginningFor endSource

def JudicialTermination.endsBy (j : JudicialTermination) (assessment : Tick) : Guard :=
  j.endsByFor assessment endSource

def JudicialTermination.rules (j : JudicialTermination) (assessment : Tick) : List (Branch String) :=
  let subject := j.precedingCommunity.agreement.contract.id ++ " / " ++ j.docket ++ " / " ++ j.order
  let consequential := j.endsBy assessment
  [emit "aufhebung-der-guetergemeinschaft-mit-rechtskraft" subject
    "Die bezeichnete Gütergemeinschaft endet mit Rechtskraft der konkreten Aufhebungsentscheidung."
    [endSource] consequential j.becameFinal.time,
   emit "guetertrennung-fuer-die-zukunft-nach-aufhebung" subject
    "Ab Rechtskraft der Aufhebungsentscheidung gilt für die Zukunft Gütertrennung."
    [separateSource] consequential j.becameFinal.time]

structure EndKnowledge where
  order : String
  target : String
  third : String
  atTime : Tick
  knewOperativeTermination : Evidence := .unknown
  grosslyNegligentlyUnaware : Evidence := .unknown
  deriving Repr

inductive PreviousEntry where
  | legacy (entry : LegacyRegistration) (defense : ThirdPartyDefense) (order : String) (coversThisTermination : Evidence)
  | excluded (checked : Evidence)
  | unknown | disputed
  deriving Repr

structure ExternalEndReview where
  judicial : JudicialTermination
  spouse : String
  third : String
  target : ProtectedSituation
  assessment : Tick
  preciseLegalEffectAgainstThisParty : Evidence := .unknown
  knowledge : Option EndKnowledge := none
  register : PreviousEntry := .unknown
  deriving Repr

def ExternalEndReview.matchedFor (r : ExternalEndReview) (terminationSource source : String) : Guard := .all [
  .check "Die Wirkung der Aufhebung wird zwischen dem bezeichneten Ehegatten und dem konkreten Dritten geprüft"
    (r.judicial.precedingCommunity.marriage.contains r.spouse && !r.third.isEmpty &&
      !r.judicial.precedingCommunity.marriage.contains r.third &&
      r.assessment ≤ r.judicial.precedingCommunity.agreement.contract.asOf),
  r.target.bound r.assessment,
  (match r.target.start.time with
  | some relevant => r.judicial.endsByFor relevant terminationSource
  | none => gap source "Maßgeblicher Zeitpunkt der Vornahme oder Rechtshängigkeit ist der späteren Wirkung der Aufhebung zugeordnet"),
  fact source "Für dieses Geschäft oder rechtskräftige Urteil ist die Wirkung der bezeichneten Aufhebung rechtlich relevant"
    r.preciseLegalEffectAgainstThisParty]

def ExternalEndReview.byKnowledgeFor (r : ExternalEndReview) (source : String) : Guard :=
  match r.knowledge with
  | some observation =>
    if observation.order != r.judicial.order || observation.target != r.target.id || observation.third != r.third ||
        r.target.start.time != some observation.atTime then
      gap source "Kenntnis der rechtskräftigen Aufhebung gehört zu diesem Dritten und dem gesetzlich maßgeblichen Ereignis"
    else if observation.knewOperativeTermination == .yes && observation.grosslyNegligentlyUnaware == .yes then
      fact source "Kenntnis und zugleich grob fahrlässige Unkenntnis der Aufhebung sind widersprüchlich belegt" .disputed
    else .any [
      fact source "Der Dritte kannte die rechtskräftige Aufhebung im maßgeblichen Zeitpunkt" observation.knewOperativeTermination,
      fact source "Der Dritte blieb in diesem Zeitpunkt infolge grober Fahrlässigkeit ohne Kenntnis dieser Aufhebung"
        observation.grosslyNegligentlyUnaware]
  | none => gap source "Kenntnis und grob fahrlässige Unkenntnis der Aufhebung wurden zum maßgeblichen Zeitpunkt geprüft"

def ExternalEndReview.byEntryFor (r : ExternalEndReview) (source : String) : Guard :=
  match r.register with
  | .legacy entry defense order covered =>
    if order != r.judicial.order || defense.third != r.third || defense.spouse != r.spouse ||
        defense.target.id != r.target.id || defense.target.source != r.target.source ||
        defense.target.start.time != r.target.start.time then
      gap source "Eintrag und darauf gestützte Wirkung sind der konkreten Aufhebungsentscheidung und diesem Drittvorgang zugeordnet"
    else .all [
      (match r.judicial.becameFinal.time,entry.recorded.time with
      | some final,some recorded => .check "Altregistereintragung erfasst die bei der Eintragung bereits rechtskräftige Entscheidung" (final ≤ recorded)
      | _,_ => gap source "Zeitpunkte von Rechtskraft und Ersteintragung sind zugeordnet"),
      fact source "Die fortwirkende Eintragung betrifft die Aufhebung durch genau diese Entscheidung" covered,
      entry.supports defense r.judicial.precedingCommunity.agreement]
  | .excluded .yes => .bottom
  | .excluded .disputed | .disputed => fact source "Wirkung einer früheren Registereintragung ist streitig" .disputed
  | _ => gap source "Ob eine für dieses Geschäft oder Urteil fortwirkende Eintragung maßgeblich ist, wurde geprüft"

def ExternalEndReview.appliesFor (r : ExternalEndReview) (terminationSource source : String) : Guard :=
  .all [r.matchedFor terminationSource source,.any [r.byKnowledgeFor source,r.byEntryFor source]]

def ExternalEndReview.matched (r : ExternalEndReview) : Guard :=
  r.matchedFor endSource thirdSource

def ExternalEndReview.byKnowledge (r : ExternalEndReview) : Guard :=
  r.byKnowledgeFor thirdSource

def ExternalEndReview.byEntry (r : ExternalEndReview) : Guard :=
  r.byEntryFor thirdSource

def ExternalEndReview.applies (r : ExternalEndReview) : Guard :=
  r.appliesFor endSource thirdSource

def ExternalEndReview.rule (r : ExternalEndReview) : Branch String :=
  let subject := r.judicial.order ++ " / " ++ r.target.id ++ " / " ++ r.third
  emit "aufhebung-der-guetergemeinschaft-gegenueber-drittem-wirksam" subject
    "Die rechtskräftig entschiedene Aufhebung hat für diesen Drittvorgang Wirkung nach den einschlägigen Maßgaben des § 1412."
    [thirdSource] r.applies r.target.start.time

end GermanLegalLean.BGB.CommunityTerminationEffects
