import GermanLegalLean.Statutes.BGB.ChildNameTraditions
import GermanLegalLean.Statutes.BGB.ChildGenderedSurnames

namespace GermanLegalLean.BGB.FrisianGenderedNames

open ChildNameBasis ChildNameChanges ChildNameTraditions
open AdoptionStatusAndName (RecordedFamilyName)
open MarriedNames (fact)
open Obligations (Datum)

inductive EarlierName where
  | traditional (rule : FrisianBirthName)
  | inheritedMarriedName (parents : ParentsCommonName)
  | inheritedSoleName (origin : PriorSoleName)
  | actuallyDetermined (origin : ChildBirthNames.EarlierDetermination)
  deriving Repr

def EarlierName.name (basis : EarlierName) (context : ChildContext) : Datum RecordedFamilyName :=
  match basis with
  | .traditional r => r.name context
  | .inheritedMarriedName parents => ChildBirthNames.inheritedMarriedName context parents
  | .inheritedSoleName rule => rule.name context
  | .actuallyDetermined rule => rule.givenName context

structure Adaptation where
  prior : EarlierName
  procedure : ChildGenderedSurnames.Procedure
  proposal : ChildGenderedSurnames.Proposal
  carriedNameHasFrisianBasis : Evidence := .unknown
  adaptationFollowsTheFrisianTradition : Evidence := .unknown
  individualGenderSpecificForm : Evidence := .unknown
  history : ChildGenderedSurnames.History := .unknown
  deriving Repr

def Adaptation.applies (file : Adaptation) (context : ChildContext) : Guard :=
  let source := frisianGenderSource
  .all [file.procedure.satisfies context source,file.proposal.bound file.procedure context source,
    (file.prior.name {context with assessedAt := file.procedure.filed.act.atTime}).checked
      "Die festgestellte Namensquelle betrifft diesen Geburtsnamen vor seiner Anpassung"
      [source] fun earlier => .check "Der zur Anpassung gestellte Name ist der nachweislich erworbene friesische Name"
        (sameName earlier file.proposal.previous.evidence.name),
    fact source "Der schon erworbene Geburtsname beruht auf einer rechtlich einschlägigen friesischen Ableitung"
      file.carriedNameHasFrisianBasis,
    fact source "Die konkret gewählte Endung entspricht der friesischen Tradition"
      file.adaptationFollowsTheFrisianTradition,
    fact source "Die konkrete Endung ist eine Anpassung genau dieses Geburtsnamens an das Geschlecht dieser Person"
      file.individualGenderSpecificForm,
    file.history.allows context file.procedure.filed ChildGenderedSurnames.noRenewalSource]

def Adaptation.name (file : Adaptation) (context : ChildContext) : Datum RecordedFamilyName :=
  evaluateName (file.applies context) file.proposal.adapted

structure Revocation where
  earlier : Adaptation
  procedure : ChildGenderedSurnames.Procedure
  previous : ChildSpecialSurnameBasis.BirthNameAt
  earlierEffectiveAtSharedTick : Evidence := .unknown
  noOtherOperativeRevocation : Evidence := .unknown
  deriving Repr

def Revocation.applies (r : Revocation) (context : ChildContext) : Guard :=
  let source := frisianGenderSource
  .all [r.earlier.applies context,r.procedure.satisfies context source,
    r.previous.matches context r.procedure.filed.act.atTime source,
    .check "Widerruf gehört genau zur tatsächlich weiter geführten angepassten friesischen Form"
      (sameName r.previous.evidence.name r.earlier.proposal.adapted),
    PaidBusinessManagement.chronology source [r.earlier.procedure.effect.event,r.procedure.filed.act,r.procedure.effect.event],
    PaidBusinessManagement.ordered source "Die frühere Anpassung ist beim Widerruf bereits wirksam geworden"
      r.earlier.procedure.effect.event r.procedure.filed.act r.earlierEffectiveAtSharedTick,
    fact source "Die beurteilte Anpassung wurde bis zu diesem Vorgang noch nicht wirksam widerrufen"
      r.noOtherOperativeRevocation]

def Revocation.name (r : Revocation) (context : ChildContext) : Datum RecordedFamilyName :=
  evaluateName (r.applies context) r.earlier.proposal.previous.evidence.name

def Revocation.history (r : Revocation) (context : ChildContext) : ChildGenderedSurnames.History :=
  if (r.applies context).established then .revoked
    ⟨context.family.child,r.earlier.procedure.filed.act.name,r.procedure.effect.event,.yes,.unknown⟩
  else .unknown

end GermanLegalLean.BGB.FrisianGenderedNames
