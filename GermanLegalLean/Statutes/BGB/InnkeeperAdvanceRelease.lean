import GermanLegalLean.Statutes.BGB.InnkeeperRemedies
import GermanLegalLean.Statutes.BGB.Form
import GermanLegalLean.Statutes.BGB.CaseEvidence

namespace GermanLegalLean.BGB.InnkeeperAdvanceRelease

open InnkeeperLiability InnkeeperRemedies
open Obligations (Datum)
open PaidBusinessManagement (fact gap chronology ordered)
open CustodyAgreements (followsOrCoincides)
open PerformanceBreach (Occurrence)

abbrev limitSource := "bgb.702a.1.1.advance-release-only-above-the-applicable-cap"
abbrev qualifiedFaultSource := "bgb.702a.1.2.no-release-for-intent-or-gross-negligence"
abbrev refusedCustodySource := "bgb.702a.1.2.no-release-after-unlawful-refusal-of-custody"
abbrev writingSource := "bgb.702a.2.1.guest-must-make-the-declaration-in-writing"
abbrev exclusiveContentSource := "bgb.702a.2.1.guest-declaration-must-contain-no-other-provisions"

inductive DegreeOfFault where
  | ordinaryNegligence | grossNegligence | intent | unknown | disputed
  deriving Repr

def DegreeOfFault.qualifies : DegreeOfFault → Evidence
  | .ordinaryNegligence => .no
  | .grossNegligence | .intent => .yes
  | .unknown => .unknown
  | .disputed => .disputed

structure FaultReview where
  property : PropertyRef
  lossId : String
  person : String
  degree : DegreeOfFault
  otherQualifiedCausesRuledOut : Evidence := .unknown
  deriving Repr

def FaultReview.blocks (review : FaultReview) (s : Stay) (d : Damage) (grounds : SpecialGrounds) : Guard :=
  if review.property != d.ref || review.lossId != d.lossId then
    gap qualifiedFaultSource "Qualifizierte Verursachung durch den Gastwirt oder seine Leute bei genau diesem Schaden"
  else match grounds.attributableFault with
    | .found none => .deny (fact qualifiedFaultSource "Kausales Verschulden des Gastwirts und seiner Leute ist für diesen Schaden ausgeschlossen" .yes)
    | .found (some actor) =>
      let examining := if review.person != actor.responsible then
          gap qualifiedFaultSource "Festgestellte Schuldform genau der schadensursächlichen Person bei diesem Verlust"
        else .all [actor.unlimited s d, fact qualifiedFaultSource
          "Der konkrete Schaden wurde vorsätzlich oder grob fahrlässig verursacht" review.degree.qualifies]
      let further := match review.otherQualifiedCausesRuledOut with
        | .yes => .no | .disputed => .disputed | _ => .unknown
      .any [examining, fact qualifiedFaultSource
        "Weiterer vorsätzlicher oder grob fahrlässiger Ursachenbeitrag des Gastwirts oder seiner Leute" further]
    | .unknown => gap qualifiedFaultSource "Kausaler Schuldbeitrag des Gastwirts oder seiner Leute für diesen Schaden"
    | .disputed => fact qualifiedFaultSource "Schuldhafter Ursachenbeitrag ist streitig" .disputed

inductive ReleaseTerms where
  | waiveStatutoryExcess
  | retain (amountCents : Nat) (separableAboveMandatoryLimit : Evidence := .unknown)
  | unknown | disputed
  deriving Repr

structure GuestWriting where
  stay : StayRef
  declaration : Occurrence
  guest : String
  facts : Form.Facts
  evidenceBelongsToThisDeclaration : Evidence := .unknown
  deriving Repr

structure AdvanceRelease where
  stay : StayRef
  property : PropertyRef
  declaration : Occurrence
  agreement : Occurrence
  declareThenConcludeAtSharedMark : Evidence := .unknown
  concludeBeforeDamageAtSharedMark : Evidence := .unknown
  guestWhoDeclared : String
  agreementWithInnkeeper : String
  validlyAgreedApartFromMandatoryLimit : Evidence := .unknown
  coversThisLossUnderTheAgreement : Evidence := .unknown
  declarationForm : GuestWriting
  declarationContainsOnlyTheRelease : Evidence := .unknown
  terms : ReleaseTerms
  deriving Repr

def AdvanceRelease.writing (release : AdvanceRelease) : Guard :=
  let document := release.declarationForm
  if document.stay != release.stay || document.guest != release.guestWhoDeclared ||
      document.declaration.name != release.declaration.name || document.declaration.atTime != release.declaration.atTime then
    gap writingSource "Schriftformbeleg für genau diese Erklärung dieses Gastes zum Erteilungszeitpunkt"
  else
    let issued := CaseEvidence.merge release.declaration.established document.declaration.established
    if issued != .yes then fact writingSource "Die Erteilung derselben Erklärung des Gastes ist zu klären" issued
    else match document.evidenceBelongsToThisDeclaration with
      | .yes => match document.facts.declarations with
        | .single _ => Form.writtenForm document.facts
        | .bilateral _ _ => gap writingSource "Formakte der einzelnen Erklärung des konkret geschädigten Gastes"
      | .disputed => fact writingSource "Zuordnung des Formbelegs zur Erklärung des Gastes ist streitig" .disputed
      | _ => gap writingSource "Formbefunde aus der tatsächlich bezeichneten Erklärung des Gastes"

def AdvanceRelease.exclusiveContent (release : AdvanceRelease) : Guard :=
  fact exclusiveContentSource "Die geprüfte Erklärung des Gastes enthält ausschließlich den Erlass"
    release.declarationContainsOnlyTheRelease

def AdvanceRelease.scope (release : AdvanceRelease) (s : Stay) (d : Damage) : Guard := .all [
  s.bound limitSource,
  .check "Einigung über den Erlass betrifft genau diese Sache, diese Aufnahme und diese Beteiligten"
    (release.stay == s.ref && release.property == d.ref && release.guestWhoDeclared == s.ref.guest &&
      release.agreementWithInnkeeper == s.ref.innkeeper),
  .check "Erklärung, Einigung und Schaden tragen eigene Bezeichnungen"
    (!release.declaration.name.isEmpty && !release.agreement.name.isEmpty && !d.occurred.name.isEmpty),
  release.declaration.observed s.asOf "Erteilung der konkreten Erklärung des Gastes" [writingSource],
  release.agreement.observed s.asOf "Einigung über den konkret bezeichneten Voraus-Erlass" [limitSource],
  chronology limitSource [s.admitted, release.declaration, release.agreement, d.occurred],
  followsOrCoincides limitSource "Die Erteilung der Erklärung geschah spätestens mit dieser Einigung"
    release.declaration release.agreement release.declareThenConcludeAtSharedMark,
  ordered limitSource "Die Einigung wurde vor dem späteren konkreten Schadensereignis getroffen"
    release.agreement d.occurred release.concludeBeforeDamageAtSharedMark,
  fact limitSource "Zustande gekommene Erlassabrede mit ihren übrigen Wirksamkeitsvoraussetzungen"
    release.validlyAgreedApartFromMandatoryLimit,
  fact limitSource "Die Abrede erfasst nach ihrem Inhalt den konkret geltend gemachten Schaden"
    release.coversThisLossUnderTheAgreement]

def AdvanceRelease.retainedThreshold (release : AdvanceRelease) (cap : Nat) (next : Nat → Guard) : Guard :=
  match release.terms with
  | .waiveStatutoryExcess => next cap
  | .retain retained separable =>
    if cap ≤ retained then next retained
    else .all [fact limitSource "Nach gesonderter Inhaltsprüfung kann der oberhalb der zwingenden Grenze liegende Teil der Abrede bestehen"
      separable, next cap]
  | .unknown => gap limitSource "Vereinbarter Umfang des Erlasses oberhalb der Haftungsgrenze"
  | .disputed => fact limitSource "Vereinbarter Umfang des Erlasses oberhalb der Grenze ist streitig" .disputed

structure Review where
  waiver : AdvanceRelease
  liability : Damage
  object : Property
  stay : Stay
  bringing : Bringing
  excluded : ExcludedCauses
  vehicles : VehicleReview
  grounds : SpecialGrounds
  price : DailyPrice
  knowledge : Knowledge
  notice : NoticeReview
  degreeOfFault : FaultReview
  deriving Repr

def Review.protection (r : Review) : Guard := .any [
  r.degreeOfFault.blocks r.stay r.liability r.grounds,
  r.grounds.refused r.object r.stay r.bringing r.liability]

def Review.underlying (r : Review) (next : Nat → Guard) : Guard :=
  recoverableAmount r.liability r.object r.stay r.bringing r.excluded r.vehicles
    r.grounds r.price r.knowledge r.notice next

def Review.advanceSatisfiesFormAndScope (r : Review) : Guard := .all [
  r.waiver.scope r.stay r.liability, r.waiver.writing, r.waiver.exclusiveContent]

def Review.excessAboveCap (r : Review) (next : Nat → Guard) : Guard :=
  r.underlying fun gross =>
    if gross ≤ 60000 then next 0
    else statutoryCap r.object r.stay r.price (fun cap => next (gross - cap))

def Review.remainingAfterAdvance (r : Review) (next : Nat → Guard) : Guard :=
  r.underlying fun gross =>
    let permitted := Guard.all [r.advanceSatisfiesFormAndScope, .deny r.protection]
    let unchangedUnderTerms := match r.waiver.terms with
      | .retain retained _ => decide (gross ≤ retained) | _ => false
    if gross ≤ 60000 then .all [
      fact limitSource "Der belegte Betrag liegt innerhalb der gesetzlichen Untergrenze für den Höchstbetrag" .yes, next gross]
    else if permitted.established false then .all [.deny permitted, next gross]
    else if unchangedUnderTerms then .all [
      .check "Der vollständige Betrag fällt in den von der Abrede ausgenommenen Bereich" true,next gross]
    else statutoryCap r.object r.stay r.price fun cap =>
      let threshold := r.waiver.retainedThreshold cap (fun _ => .top)
      if gross ≤ cap then .all [.check "Der Anspruch liegt vollständig innerhalb des gesetzlichen Höchstbetrags" true, next gross]
      else if threshold.established false then .all [.deny threshold, next gross]
      else .all [permitted, r.waiver.retainedThreshold cap (fun threshold => next (min gross threshold))]

end GermanLegalLean.BGB.InnkeeperAdvanceRelease
