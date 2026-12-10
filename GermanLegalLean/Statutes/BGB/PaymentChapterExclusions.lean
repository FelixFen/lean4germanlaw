import GermanLegalLean.Statutes.BGB.PaymentServiceAgreements

namespace GermanLegalLean.BGB.PaymentChapterExclusions

open PaidBusinessManagement (RuleSection fact gap chronology)
open PaymentServiceAgreements (DatedEvent ordered)
open Obligations (Datum)

abbrev exclusionSource := "bgb.676c.0.1.claims-under-payment-services-chapter-excluded"
abbrev unavoidableSource := "bgb.676c.0.1.1.extraordinary-external-unforeseeable-unavoidable-event"
abbrev legallyRequiredSource := "bgb.676c.0.1.2.claim-circumstances-caused-by-compelled-provider-conduct"

def inChapterThree : RuleSection → Bool
  | .payment675 suffix => 'j' ≤ suffix && suffix ≤ 'z'
  | .payment676 none => true
  | .payment676 (some suffix) => 'a' ≤ suffix && suffix ≤ 'c'
  | _ => false

structure Claim where
  id : String
  statutoryBasis : RuleSection
  positionInThatRule : String
  service : PaymentServiceAgreements.Context
  paymentOrServiceEvent : String
  liableProvider : String
  invokingParty : String
  claimCircumstance : DatedEvent
  remainingClaimElementsForThisPosition : Evidence := .unknown
  invokingPartyIdentifiedForThisClaim : Evidence := .unknown
  recoursePartyLiableForThisPayment : Evidence := .unknown
  deriving Repr

def Claim.withinChapter (c : Claim) : Guard := .all [
  .check "Genau §§ 675j–675z und §§ 676–676c stehen im dritten Kapitel des Zahlungsdienst-Untertitels"
    (inChapterThree c.statutoryBasis),
  .check "Rechtsfolge, Zahlung oder Dienstvorgang und die Beteiligten der Prüfung sind individuell bezeichnet"
    (!c.id.isEmpty && !c.positionInThatRule.isEmpty && !c.paymentOrServiceEvent.isEmpty &&
      !c.liableProvider.isEmpty && !c.invokingParty.isEmpty),
  (match c.statutoryBasis with
  | .payment676 (some 'a') => fact exclusionSource
      "Eigenständig festgestellte Rolle des für diesen Innenausgleich verantwortlichen anderen Beteiligten"
      c.recoursePartyLiableForThisPayment
  | _ => .check "Der für die konkrete Rechtsfolge zuständige Anbieter ist dem geprüften Dienstverhältnis zugeordnet"
      (c.service.scope.serviceProvider == c.liableProvider)),
  c.service.common exclusionSource,
  c.service.temporal.current c.paymentOrServiceEvent c.service.evaluated exclusionSource,
  c.claimCircumstance.observed c.service.contract.asOf "Anspruchsbegründender Umstand dieser Position ist datiert" exclusionSource,
  fact exclusionSource "Berufende Person ist eine konkrete Partei des Rechtsverhältnisses, auf das sich der Ausschluss beziehen soll"
    c.invokingPartyIdentifiedForThisClaim,
  fact exclusionSource "Weitere Voraussetzungen des konkret bezeichneten Anspruchs sind gesondert festgestellt"
    c.remainingClaimElementsForThisPosition]

structure ForceEvent where
  claim : String
  party : String
  cause : DatedEvent
  unusual : Evidence := .unknown
  unforeseeable : Evidence := .unknown
  outsideInfluenceOfInvokingParty : Evidence := .unknown
  consequencesNotAvoidableEvenByRequiredDiligence : Evidence := .unknown
  causedSpecificallyThisClaimCircumstance : Evidence := .unknown
  cameBeforeAtSharedMark : Evidence := .unknown
  deriving Repr

def ForceEvent.exclusionApplies (r : ForceEvent) (c : Claim) : Guard := .all [
  c.withinChapter,
  .check "Ereigniseinwand bezieht sich auf genau die geprüfte Forderung und die sich darauf berufende Partei"
    (r.claim == c.id && r.party == c.invokingParty),
  r.cause.observed c.service.contract.asOf "Das konkret eingewandte außergewöhnliche Ereignis ist tatsächlich eingetreten"
     unavoidableSource,
  chronology unavoidableSource [c.service.contract.concluded,r.cause.event,c.claimCircumstance.event],
  ordered r.cause.event c.claimCircumstance.event r.cameBeforeAtSharedMark
    "Ursache liegt vor dem davon betroffenen einzelnen Anspruchsumstand" unavoidableSource,
  fact unavoidableSource "Das Ereignis ist für diesen Vorgang ungewöhnlich" r.unusual,
  fact unavoidableSource "Das Ereignis war tatsächlich unvorhersehbar" r.unforeseeable,
  fact unavoidableSource "Die sich auf das Ereignis berufende Partei hat auf dieses Ereignis keinen Einfluss"
    r.outsideInfluenceOfInvokingParty,
  fact unavoidableSource "Die konkreten Folgen hätten sich auch bei der rechtlich gebotenen Sorgfalt nicht vermeiden lassen"
    r.consequencesNotAvoidableEvenByRequiredDiligence,
  fact unavoidableSource "Genau die angeführten anspruchsbegründenden Umstände beruhen auf diesem Ereignis"
    r.causedSpecificallyThisClaimCircumstance]

inductive DutyBasis where
  | requiredBy (provision : String) (fellUnderActualMandatoryRuleAtTheConduct : Evidence)
  | onlyPermittedBy (provision : String)
  | voluntary | unknown | disputed
  deriving Repr

def DutyBasis.requires (d : DutyBasis) : Guard :=
  match d with
  | .requiredBy id bound => .all [
    .check "Gesetzliche Verpflichtung ist als konkrete Fundstelle bezeichnet" !id.isEmpty,
    fact legallyRequiredSource "Norm galt im maßgeblichen Zeitpunkt und verpflichtete diesen Anbieter zu genau diesem Verhalten"
      bound]
  | .onlyPermittedBy _ | .voluntary => fact legallyRequiredSource "Bloße gesetzliche Erlaubnis oder selbst gesetzte Regel ist keine gesetzlich gebotene Maßnahme" .no
  | .unknown => gap legallyRequiredSource "Für genau diese Handlung geltende gesetzliche Verpflichtung und ihre konkrete Reichweite"
  | .disputed => fact legallyRequiredSource "Konkrete gesetzliche Verpflichtung dieses Zahlungsdienstleisters streitig" .disputed

structure CompelledConduct where
  claim : String
  provider : String
  actualConduct : DatedEvent
  basis : DutyBasis
  actedBecauseOfThatDuty : Evidence := .unknown
  causedSpecificallyThisClaimCircumstance : Evidence := .unknown
  cameBeforeAtSharedMark : Evidence := .unknown
  deriving Repr

def CompelledConduct.exclusionApplies (a : CompelledConduct) (c : Claim) : Guard := .all [
  c.withinChapter,
  .check "Das Handeln ist dem verpflichteten Zahlungsdienstleister und dem genau geprüften Anspruch zugeordnet"
    (a.claim == c.id && a.provider == c.liableProvider),
  a.actualConduct.observed c.service.contract.asOf "Verhalten des konkret verpflichteten Zahlungsdienstleisters ist nachgewiesen"
    legallyRequiredSource,
  chronology legallyRequiredSource [c.service.contract.concluded,a.actualConduct.event,c.claimCircumstance.event],
  ordered a.actualConduct.event c.claimCircumstance.event a.cameBeforeAtSharedMark
    "Das gesetzlich erzwungene Verhalten geht dem von ihm herbeigeführten Anspruchsumstand voraus" legallyRequiredSource,
  a.basis.requires,
  fact legallyRequiredSource "Anbieter hat gerade aufgrund dieser konkret bestehenden Pflicht gehandelt" a.actedBecauseOfThatDuty,
  fact legallyRequiredSource "Genau dieses gesetzlich erzwungene Verhalten hat den geprüften anspruchsbegründenden Umstand herbeigeführt"
    a.causedSpecificallyThisClaimCircumstance]

private def missingReview (source kind : String) (checked : Evidence) : Guard :=
  if checked == .yes then .deny (fact source kind checked)
  else if checked == .disputed then fact source kind checked
  else gap source kind

inductive EventReview where
  | event (details : ForceEvent)
  | noQualifyingEvent (positivelyChecked : Evidence)
  | unknown | disputed
  deriving Repr

def EventReview.excludes (e : EventReview) (c : Claim) : Guard :=
  match e with
  | .event details => details.exclusionApplies c
  | .noQualifyingEvent known => missingReview unavoidableSource "Kein einschlägiges ungewöhnliches, unabwendbares Ereignis belegt" known
  | .unknown => gap unavoidableSource "Ob ein kausales, ungewöhnliches, unvorhersehbares und nicht abwendbares Ereignis vorlag"
  | .disputed => fact unavoidableSource "Vorliegen eines gesetzlichen Ereignisausschlusses ist streitig" .disputed

inductive ConductReview where
  | actual (details : CompelledConduct)
  | noCompelledConduct (positivelyChecked : Evidence)
  | unknown | disputed
  deriving Repr

def ConductReview.excludes (a : ConductReview) (c : Claim) : Guard :=
  match a with
  | .actual details => details.exclusionApplies c
  | .noCompelledConduct known => missingReview legallyRequiredSource "Kein kausales gesetzlich erzwungenes Handeln des Anbieters belegt" known
  | .unknown => gap legallyRequiredSource "Ob gerade gesetzlich erzwungenes Verhalten des Anbieters den Anspruchsumstand herbeiführte"
  | .disputed => fact legallyRequiredSource "Ausschluss wegen gesetzlicher Verpflichtung ist streitig" .disputed

def excluded (c : Claim) (event : EventReview) (conduct : ConductReview) : Guard :=
  let forceEvents := match event with
    | .event details => if details.claim == c.id && details.party == c.invokingParty then [details.cause.event] else []
    | _ => []
  let legalEvents := match conduct with
    | .actual details => if details.claim == c.id && details.provider == c.liableProvider then [details.actualConduct.event] else []
    | _ => []
  let coherent := chronology exclusionSource ([c.claimCircumstance.event] ++ forceEvents ++ legalEvents)
  if !coherent.established then coherent else .all [c.withinChapter,.any [event.excludes c,conduct.excludes c]]

end GermanLegalLean.BGB.PaymentChapterExclusions
