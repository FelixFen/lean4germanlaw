import GermanLegalLean.Statutes.BGB.ChildSpecialSurnameBasis

namespace GermanLegalLean.BGB.ChildGenderedSurnames

open ChildNameBasis ChildSpecialSurnameBasis
open AdoptionStatusAndName (RecordedFamilyName)
open MarriedNames (fact gap wellFormedName)
open Obligations (Datum)
open PerformanceBreach (Occurrence)
open PaidBusinessManagement (chronology ordered)

abbrev sorbianSource := "bgb.1617f.1.1.1.sorbian-form-and-membership"
abbrev personalOriginSource := "bgb.1617f.1.1.2.foreign-form-and-childs-origin"
abbrev linguisticOriginSource := "bgb.1617f.1.1.3.foreign-form-and-surnames-language-area"
abbrev parentSource := "bgb.1617f.2.1.custodial-parent-may-declare"
abbrev parentConsentSource := "bgb.1617f.2.2.other-parent-consent-for-name-or-joint-custody"
abbrev courtSource := "bgb.1617f.2.3.court-may-replace-consent-for-childs-welfare"
abbrev childConsentSource := "bgb.1617f.2.4.child-at-five-must-consent"
abbrev adultSource := "bgb.1617f.3.1.adult-declares-personally"
abbrev specialSorbianSource := "bgb.1617f.3.2.unmarried-adult-sorbian-woman-may-choose-the-married-form"
abbrev foreignChangeSource := "bgb.1617f.3.3.adult-may-change-to-another-foreign-law-form"
abbrev revokeSource := "bgb.1617f.4.1.adaptation-may-be-revoked-at-registry"
abbrev revokeMinorSource := "bgb.1617f.4.2.minors-use-the-procedure-of-paragraph-two"
abbrev revokeAdultSource := "bgb.1617f.4.3.person-now-adult-revokes-instead-of-the-custodian"
abbrev noRenewalSource := "bgb.1617f.4.4.revocation-bars-a-new-adaptation-under-paragraph-one"
abbrev formSource := "bgb.1617f.5.1.declarations-after-birth-registration-need-public-authentication"

inductive Representation where
  | self
  | parent (actor : String) (custody : CustodyReview) (otherConsent : OtherParentReview)
  deriving Repr

structure Procedure where
  filed : NameDeclaration
  effect : EffectPoint
  age : ChildParticipation
  representation : Representation
  birthRecord : BirthRecording
  deriving Repr

def Procedure.satisfies (p : Procedure) (c : ChildContext) (source : String) : Guard :=
  let d := p.filed
  let form := AuthenticationRule.afterBirthEntry p.birthRecord
  let secondaryForm := AuthenticationRule.afterBirthEntry {p.birthRecord with statementAfterRecordAtSharedTick := .unknown}
  .all [p.effect.check d c source,form.applies d c formSource,
    match p.representation with
    | .self => .all [declaredAge p.age d c true source,d.scope c [c.family.child] source]
    | .parent actor custody other => .all [
        declaredAge p.age d c false source,d.scope c [actor] source,
        custody.heldBy c d.act.atTime actor parentSource,
        declaredChildConsent p.age d c p.effect secondaryForm childConsentSource,
        other.permits c actor d custody p.effect secondaryForm
          (match other.consent with | .replacedByCourt .. => courtSource | _ => parentConsentSource) (some p.age)]]

structure Proposal where
  previous : BirthNameAt
  adapted : RecordedFamilyName
  exactFormOfThisBirthName : Evidence := .unknown
  deriving Repr

def Proposal.bound (name : Proposal) (p : Procedure) (c : ChildContext) (source : String) : Guard := .all [
  name.previous.matches c p.filed.act.atTime source,
  .check "Angepasste Form ist konkret bestimmt und weicht von der aktuell geführten Form ab"
    (wellFormedName name.adapted && !ChildNameChanges.sameName name.previous.evidence.name name.adapted),
  fact source "Die gewählte Form ist eine rechtlich zugeordnete andere Form genau dieses Geburtsnamens"
    name.exactFormOfThisBirthName]

structure FormKey where
  family : Family
  filing : String
  previousText : String
  previousComponents : List String
  revisedText : String
  revisedComponents : List String
  deriving BEq, Repr

def FormKey.ofProposal (n : Proposal) (p : Procedure) (c : ChildContext) : FormKey :=
  ⟨c.family,p.filed.act.name,n.previous.evidence.name.display,n.previous.evidence.name.components,
    n.adapted.display,n.adapted.components⟩

structure ForeignAssessment where
  key : FormKey
  otherState : String
  provision : String
  foreignRuleIsRelevantToThisSpecificNameForm : Evidence := .unknown
  theSpecificFormIsAllowedUnderThatLaw : Evidence := .unknown
  deriving Repr

def ForeignAssessment.applies (r : ForeignAssessment) (key : FormKey) (source : String) : Guard :=
  if r.key != key then gap source "Ausländische Rechtsprüfung muss die genau bezeichnete Namensform und Familie betreffen"
  else .all [
    .check "Der andere Staat und die konkrete Rechtsnorm sind bezeichnet" (!r.otherState.isEmpty && !r.provision.isEmpty),
    fact source "Regelung des bezeichneten anderen Staats betrifft die konkret beurteilte Namensform" r.foreignRuleIsRelevantToThisSpecificNameForm,
    fact source "Diese Rechtsordnung sieht die konkrete Änderung der Namensform vor" r.theSpecificFormIsAllowedUnderThatLaw]

inductive Basis where
  | sorbian (key : FormKey) (formFollowsSorbianTradition childIsSorbian : Evidence)
  | foreignOrigin (rule : ForeignAssessment) (childsOriginMatchesThisRule : Evidence)
  | foreignLanguage (rule : ForeignAssessment) (surnameTraditionallyFromThatLanguageArea : Evidence)
  deriving Repr

def Basis.source : Basis → String
  | .sorbian .. => sorbianSource
  | .foreignOrigin .. => personalOriginSource
  | .foreignLanguage .. => linguisticOriginSource

def Basis.applies (b : Basis) (key : FormKey) : Guard :=
  let source := b.source
  match b with
  | .sorbian own law membership =>
    if own != key then gap source "Die sorbische Beurteilung gehört zur konkreten Namensform"
    else .all [fact source "Diese Form entspricht der sorbischen Tradition" law,
      fact source "Das Kind gehört nach der fallbezogenen Beurteilung dem sorbischen Volk an" membership]
  | .foreignOrigin rule origin => .all [rule.applies key source,
      fact source "Die konkret geprüfte Anpassung entspricht der Herkunft des Kindes" origin]
  | .foreignLanguage rule use => .all [rule.applies key source,
      fact source "Der Geburtsname stammt traditionell aus dem Sprachraum des konkret bezeichneten anderen Staats" use]

structure PreviousRevocation where
  person : String
  originalOrder : String
  revoked : Occurrence
  lawfullyRevokedUnderThisSectionForTheSamePerson : Evidence := .unknown
  beforeAtSharedTick : Evidence := .unknown
  deriving Repr

inductive History where
  | noneThroughDeclaration (person filing : String) (coverage : Evidence)
  | revoked (prior : PreviousRevocation)
  | unknown | disputed
  deriving Repr

def History.allows (h : History) (c : ChildContext) (d : NameDeclaration) (source : String) : Guard :=
  match h with
  | .noneThroughDeclaration person filed coverage =>
    if person != c.family.child || filed != d.act.name then
      gap source "Widerrufshistorie bis genau zu dieser Erklärung der betroffenen Person"
    else fact source "Die Akte enthält bis zu dieser Erklärung nach vollständiger Prüfung keinen wirksamen früheren Widerruf"
      (if coverage == .no then .unknown else coverage)
  | .revoked prior =>
    let chronologicalBirth := confirmedAfterBirth c prior.revoked source
    if prior.person != c.family.child || prior.originalOrder.isEmpty then
      gap source "Früherer Widerruf ist der beurteilten Person und ihrer ursprünglichen Anpassung zuzuordnen"
    else if !chronologicalBirth.established then chronologicalBirth
    else
      let effective := Guard.all [
        .check "Der Widerruf ist als eigener Vorgang bestimmt" !prior.revoked.name.isEmpty,
        prior.revoked.observed c.assessedAt "Nachgewiesener Widerruf der einschlägigen früheren Anpassung" [source],
        fact source "Der bezeichnete Widerruf war für diese Person unter § 1617f bereits wirksam"
          prior.lawfullyRevokedUnderThisSectionForTheSamePerson,
        ordered source "Der wirksame Widerruf liegt vor der neuen Erklärung"
          prior.revoked d.act prior.beforeAtSharedTick]
      if effective.established then .deny effective
      else .all [
        chronology source [prior.revoked,d.act,d.received],
        if effective.gaps.any (fun premise => premise.evidence == Evidence.disputed) then
          fact source "Wirkung des früheren Widerrufs oder seine Einordnung ist widersprüchlich" .disputed
        else gap source "Eine vollständige Ausschlussprüfung weiterer früherer Widerrufe ist erforderlich"]
  | .unknown => gap source "Ein früherer wirksamer Widerruf nach § 1617f Abs. 4"
  | .disputed => fact source "Existenz des früheren Widerrufs ist streitig" .disputed

structure Initial where
  procedure : Procedure
  proposal : Proposal
  basis : Basis
  actualGenderAppropriateForThisPerson : Evidence := .unknown
  history : History := .unknown
  deriving Repr

def Initial.applies (a : Initial) (c : ChildContext) : Guard :=
  let s := a.basis.source
  .all [a.procedure.satisfies c s,a.proposal.bound a.procedure c s,
    a.basis.applies (FormKey.ofProposal a.proposal a.procedure c),
    fact s "Die bezeichnete Form ist tatsächlich eine Anpassung des Geburtsnamens dieses Kindes an sein Geschlecht"
      a.actualGenderAppropriateForThisPerson,
    a.history.allows c a.procedure.filed noRenewalSource]

def Initial.name (a : Initial) (c : ChildContext) : Datum RecordedFamilyName :=
  result (a.applies c) (.found a.proposal.adapted)

structure AdultSorbian where
  procedure : Procedure
  proposal : Proposal
  thisAdultIsAnUnmarriedWoman : Evidence := .unknown
  belongsToSorbianPeople : Evidence := .unknown
  thisFormIsReservedForMarriedWomenAccordingToSorbianTradition : Evidence := .unknown
  deriving Repr

def Procedure.adultFor (p : Procedure) (c : ChildContext) (source : String) : Guard := .all [
  .check "Das volljährige Kind hat dieses Recht selbst ausgeübt" (match p.representation with | .self => true | _ => false),
  p.satisfies c source]

def AdultSorbian.applies (a : AdultSorbian) (c : ChildContext) : Guard :=
  let s := specialSorbianSource
  .all [
    a.procedure.adultFor c s,a.proposal.bound a.procedure c s,
    fact s "Die betroffene volljährige Person ist im maßgeblichen Zeitpunkt eine unverheiratete Frau" a.thisAdultIsAnUnmarriedWoman,
    fact s "Sie gehört dem sorbischen Volk an" a.belongsToSorbianPeople,
    fact s "Die vorgesehene Form des Geburtsnamens ist nach der sorbischen Tradition verheirateten Frauen vorbehalten"
      a.thisFormIsReservedForMarriedWomenAccordingToSorbianTradition]

def AdultSorbian.name (a : AdultSorbian) (c : ChildContext) : Datum RecordedFamilyName :=
  result (a.applies c) (.found a.proposal.adapted)

structure ForeignFollowup where
  initial : Initial
  next : Procedure
  proposal : Proposal
  rule : ForeignAssessment
  legallyPermittedFollowupInTheSameLawAndCase : Evidence := .unknown
  earlierAtSharedTick : Evidence := .unknown
  deriving Repr

def ForeignFollowup.applies (a : ForeignFollowup) (c : ChildContext) : Guard :=
  let s := foreignChangeSource
  let previousState := match a.initial.basis with
    | .foreignOrigin law _ | .foreignLanguage law _ => .check
      "Der nachfolgende Formenwechsel betrifft die fallbezogen gleiche andere Rechtsordnung" (a.rule.otherState == law.otherState)
    | _ => .check "Die vorangehende Anpassung wurde nach Abs. 1 Nr. 2 oder Nr. 3 erklärt" false
  .all [
    a.initial.applies c,previousState,a.next.adultFor c s,a.proposal.bound a.next c s,
    .check "Der nach derselben Rechtsordnung tatsächlich geführte Geburtsname ist Ausgangspunkt des Formenwechsels"
      (ChildNameChanges.sameName a.initial.proposal.adapted a.proposal.previous.evidence.name),
    ordered s "Die frühere Anpassung ist vor dem jetzt geprüften Formenwechsel wirksam geworden"
      a.initial.procedure.effect.event a.next.filed.act a.earlierAtSharedTick,
    chronology s [a.initial.procedure.filed.act,a.initial.procedure.filed.received,a.initial.procedure.effect.event,
      a.next.filed.act,a.next.filed.received,a.next.effect.event],
    a.rule.applies (FormKey.ofProposal a.proposal a.next c) s,
    fact s "Die tatsächlich anwendbare andere Rechtsordnung lässt diesen weiteren Formenwechsel zu"
      a.legallyPermittedFollowupInTheSameLawAndCase]

def ForeignFollowup.name (a : ForeignFollowup) (c : ChildContext) : Datum RecordedFamilyName :=
  result (a.applies c) (.found a.proposal.adapted)

structure Revocation where
  original : Initial
  previous : BirthNameAt
  procedure : Procedure
  noOtherOperativeRevocationAfterTheOriginal : Evidence := .unknown
  originalActBeforeRevocationAtSharedTick : Evidence := .unknown
  deriving Repr

def Revocation.applies (r : Revocation) (c : ChildContext) : Guard :=
  let s := revokeSource
  .all [
    r.original.applies c,r.procedure.satisfies c s,
    r.previous.matches c r.procedure.filed.act.atTime s,
    .check "Widerruf betrifft die noch konkret geführte aus der beurteilten Erklärung entstandene Anpassung"
      (ChildNameChanges.sameName r.original.proposal.adapted r.previous.evidence.name),
    ordered s "Wirksame Anpassung und späterer Widerruf sind chronologisch getrennt"
      r.original.procedure.effect.event r.procedure.filed.act r.originalActBeforeRevocationAtSharedTick,
    chronology s [r.original.procedure.filed.act,r.original.procedure.filed.received,r.original.procedure.effect.event,
      r.procedure.filed.act,r.procedure.filed.received,r.procedure.effect.event],
    fact s "Für genau diese Namensanpassung gibt es bis zum geprüften Vorgang keinen anderen wirksamen Widerruf"
      r.noOtherOperativeRevocationAfterTheOriginal]

def Revocation.name (r : Revocation) (c : ChildContext) : Datum RecordedFamilyName :=
  result (r.applies c) (.found r.original.proposal.previous.evidence.name)

def Revocation.forHistory (r : Revocation) (c : ChildContext) : History :=
  if (r.applies c).established then .revoked
    ⟨c.family.child,r.original.procedure.filed.act.name,r.procedure.effect.event,.yes,.unknown⟩
  else .unknown

end GermanLegalLean.BGB.ChildGenderedSurnames
