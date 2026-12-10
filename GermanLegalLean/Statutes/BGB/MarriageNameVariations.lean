import GermanLegalLean.Statutes.BGB.MarriedNames

namespace GermanLegalLean.BGB.MarriageNameVariations

open MarriageImpediments (Key)
open KinshipAndParentage (Event)
open AdoptionStatusAndName (RecordedFamilyName)
open MarriedNames

abbrev companionSource := "bgb.1355a.1.1.noncontributing-spouse-may-add-companion-name"
abbrev companionBirthSource := "bgb.1355a.1.2.1.companion-birth-name"
abbrev companionCurrentSource := "bgb.1355a.1.2.2.companion-family-name-at-common-determination"
abbrev oneCompanionSource := "bgb.1355a.1.3.one-component-for-companion-name"
abbrev companionHyphenSource := "bgb.1355a.1.4.express-hyphenated-companion-name"
abbrev multipleCommonNameSource := "bgb.1355a.2.1.no-companion-with-multiple-component-common-name"
abbrev companionFormSource := "bgb.1355a.3.1.companion-filing-outside-wedding-requires-authentication"
abbrev revokeCompanionSource := "bgb.1355a.4.1.revoke-companion-name-before-registrar"
abbrev revokeCompanionFormSource := "bgb.1355a.4.2.companion-revocation-requires-authentication"
abbrev companionNoRenewalSource := "bgb.1355a.4.3.no-new-companion-declaration-after-revocation"
abbrev adaptationSource := "bgb.1355b.1.1.gender-adapted-common-name-before-registrar"
abbrev sorbianSource := "bgb.1355b.1.1.1.sorbian-tradition-and-affiliation"
abbrev personalOriginSource := "bgb.1355b.1.1.2.foreign-law-and-spouses-origin"
abbrev languageOriginSource := "bgb.1355b.1.1.3.foreign-law-and-surnames-linguistic-origin"
abbrev adaptationFormSource := "bgb.1355b.2.1.adaptation-filing-outside-wedding-requires-authentication"
abbrev revokeAdaptationSource := "bgb.1355b.3.1.revoke-adapted-name-before-registrar"
abbrev revokeAdaptationFormSource := "bgb.1355b.3.2.adaptation-revocation-requires-authentication"
abbrev adaptationNoRenewalSource := "bgb.1355b.3.3.no-new-adaptation-declaration-after-revocation"

inductive Situation where
  | duringMarriage (marriage : CurrentMarriage) (name : CommonNameAt)
  | afterMarriage (marriage : FormerMarriage)
  deriving Repr

def Situation.context : Situation → MarriedNames.Context
  | .duringMarriage m _ => m.context
  | .afterMarriage m => m.context

def Situation.commonName : Situation → CommonNameAt
  | .duringMarriage _ n => n
  | .afterMarriage m => m.commonName

def Situation.applies (s : Situation) (person : String) (t : Tick) (source : String) : Guard :=
  match s with
  | .duringMarriage m _ => .all [m.applies source,
    .check "Bestand der Ehe wurde für die Person und den maßgeblichen Zeitpunkt geprüft"
      (m.atTime == t && m.context.marriage.contains person)]
  | .afterMarriage m => .all [m.bound source t,
    .check "Die Person ist der von Scheidung oder Verwitwung betroffene Ehegatte" (m.person == person)]

def Situation.nameWhenReceived (s : Situation) (d : Filing) (source : String) : Guard :=
  match d.received.time with
  | some receipt => s.commonName.bound s.context source receipt
  | none => gap source "Die wirksame Bestimmung des Ehenamens ist dem Eingang der Erklärung zeitlich zugeordnet"

inductive AdjustmentKind where
  | companion | adaptation
  deriving BEq, Repr

def AdjustmentKind.revocationFiling : AdjustmentKind → FilingKind
  | .companion => .revokeCompanion
  | .adaptation => .revokeAdaptation

def AdjustmentKind.revocationSources : AdjustmentKind → String × String × String
  | .companion => (revokeCompanionSource,revokeCompanionFormSource,companionNoRenewalSource)
  | .adaptation => (revokeAdaptationSource,revokeAdaptationFormSource,adaptationNoRenewalSource)

structure ActiveAdjustment where
  marriage : Key
  previousFiling : String
  commonDesignation : String
  kind : AdjustmentKind
  person : String
  originalReceiptAt : Tick
  legallyInEffectAtRevocation : Evidence := .unknown
  deriving Repr

structure Revocation where
  situation : Situation
  original : ActiveAdjustment
  filing : Filing
  deriving Repr

def Revocation.concerns (r : Revocation) (source : String) : Guard :=
  let c := r.situation.context
  let a := r.original
  let d := r.filing
  let permittedStage := match r.situation,a.kind with
    | .afterMarriage _,.adaptation => false
    | _,_ => true
  .all [r.situation.applies d.first d.declarationAt source,
    .check "Der Widerruf betrifft einen in dieser Situation widerruflichen Typ der Namensführung" permittedStage,
    .check "Die frühere Erklärung ist derselben Person, Ehe und Ehenamensbestimmung zugeordnet"
      (a.marriage == c.marriage && a.person == d.first && a.commonDesignation == r.situation.commonName.id &&
        !a.previousFiling.isEmpty && d.id != a.previousFiling &&
        c.wedding ≤ a.originalReceiptAt && a.originalReceiptAt < d.declarationAt),
    r.situation.commonName.bound c source d.declarationAt,
    fact source "Genau diese frühere Namensführung ist bei Abgabe des Widerrufs tatsächlich wirksam"
      a.legallyInEffectAtRevocation]

def Revocation.effective (r : Revocation) : Guard :=
  let (recall,form,_) := r.original.kind.revocationSources
  .all [r.concerns recall,r.filing.bound r.situation.context r.original.kind.revocationFiling recall,
    r.filing.authenticated form]

def Revocation.rules (r : Revocation) : List (Branch String) :=
  let a := r.original
  let d := r.filing
  let (recall,form,_) := a.kind.revocationSources
  let (label,closing) := match a.kind with
    | .companion => ("companion","Erklärung über den Begleitnamen")
    | .adaptation => ("gender-adaptation","Erklärung über die geschlechtsangepasste Namensform")
  [emit (label ++ "-revocation-effective") a.person
    s!"Die Person hat die {closing} gegenüber dem Standesamt wirksam widerrufen."
    [recall] r.effective d.received.time,
   emit (label ++ "-revocation-needs-public-authentication") d.id
    s!"Der Widerruf der {closing} muss öffentlich beglaubigt werden."
    [form] (.all [r.concerns form,d.declared r.situation.context a.kind.revocationFiling form])
    (some d.declarationAt)]

inductive RevocationHistory where
  | noneThroughDeclaration (completeness : Evidence)
  | invoked (prior : Revocation) (withoutOtherPreviousRevocation : Evidence)
  | unknown | disputed
  deriving Repr

/-- Reuse the evidence for a block only for the same marriage, spouse, and type
    of adjustment. The result is historical rather than a presumption that a
    filed but unresolved revocation is ineffective. -/
def RevocationHistory.blocks (h : RevocationHistory) (s : Situation) (d : Filing)
    (kind : AdjustmentKind) : Guard :=
  let (_,_,source) := kind.revocationSources
  match h with
  | .noneThroughDeclaration .yes => .bottom
  | .noneThroughDeclaration .disputed | .disputed => fact source "Ein gesetzlich sperrender früherer Widerruf ist streitig" .disputed
  | .noneThroughDeclaration _ | .unknown => gap source "Die Widerrufsgeschichte ist bis zu dieser Erklärung aufgeklärt"
  | .invoked r complete =>
    if r.filing.first == d.first && r.filing.marriage == d.marriage &&
        r.situation.context.marriage == s.context.marriage &&
        r.original.commonDesignation == s.commonName.id && r.filing.id != d.id then
      let noOther (ifComplete : Guard) := match complete with
        | .yes => ifComplete
        | .disputed => fact source "Weitere einschlägige frühere Widerrufe sind streitig" .disputed
        | _ => gap source "Weitere einschlägige frühere Widerrufe sind geprüft"
      if r.original.person != r.filing.first || r.original.marriage != r.filing.marriage ||
          r.original.commonDesignation != r.situation.commonName.id || r.original.kind.revocationFiling != r.filing.kind then
        fact source "Der ursprüngliche Namensvorgang und die zugeordnete Widerrufsurkunde widersprechen einander" .disputed
      else if r.original.kind != kind then
        noOther (fact source "Der zugeordnete Widerruf betrifft eine andere Art von Namensführung. Weitere einschlägige Widerrufe sind ausgeschlossen" .no)
      else match r.filing.received.time with
        | some earlier =>
          if earlier == d.declarationAt then gap source "Die Reihenfolge von Widerruf und erneuter Erklärung ist bestimmt"
          else
            let prior := .all [.check "Eingang des Widerrufs liegt vor der erneuten Erklärung" (earlier < d.declarationAt),
              r.effective]
            if prior.established false then noOther prior else prior
        | none => gap source "Der Zeitpunkt des früheren Widerrufs ist aufgeklärt"
    else gap source "Der Widerruf ist der Person und dieser Ehenamensbestimmung zugeordnet"

inductive Position where
  | prefix | suffix
  deriving Repr

inductive CompanionChoiceKind where
  | birth | carriedWhenCommonNameChosen
  deriving BEq, Repr

structure CompanionChoice where
  kind : CompanionChoiceKind
  original : AttestedName
  component : String
  position : Position
  expressHyphen : Evidence := .unknown
  deriving Repr

def CompanionChoice.admitted (x : CompanionChoice) (s : Situation) (d : Filing) : Guard :=
  let (source,role) := match x.kind with
    | .birth => (companionBirthSource,NameRole.birthRegister)
    | .carriedWhenCommonNameChosen => (companionCurrentSource,NameRole.currentlyCarried)
  let hyphen := fact companionHyphenSource "Diese Person bestimmt mit der Begleitnamenserklärung die Verbindung durch Bindestrich"
    x.expressHyphen
  .all [x.original.matches s.context d.first role s.commonName.designationAt source,
    .check "Genau ein erfasster Namensbestandteil wird als Begleitname gewählt"
      (!x.component.isEmpty && x.original.name.components.contains x.component),
    .any [hyphen,.deny hyphen]]

def CompanionChoice.name (x : CompanionChoice) (n : CommonNameAt) : Option RecordedFamilyName :=
  let (first,second) := match x.position with
    | .prefix => (x.component,n.name.display)
    | .suffix => (n.name.display,x.component)
  match x.expressHyphen with
  | .yes => some ⟨first ++ "-" ++ second,[first,second]⟩
  | .no => some ⟨first ++ " " ++ second,[first,second]⟩
  | _ => none

structure Companion where
  situation : Situation
  filing : Filing
  choice : CompanionChoice
  revocations : RevocationHistory
  deriving Repr

def Companion.bound (q : Companion) (source : String) : Guard :=
  let d := q.filing
  .all [q.situation.applies d.first d.declarationAt source,d.bound q.situation.context .companion source,
    q.situation.nameWhenReceived d source]

def Companion.permitted (q : Companion) : Guard :=
  let s := q.situation
  let d := q.filing
  .all [q.bound companionSource,
    .check "Der Name des erklärenden Ehegatten wurde nicht zum Ehenamen gewählt" (!s.commonName.contributors.contains d.first),
    .check "Der wirksam bestimmte Ehename besteht nur aus einem Namensbestandteil" (s.commonName.name.components.length == 1),
    .deny (q.revocations.blocks s d .companion)]

def Companion.inForm (q : Companion) : Guard :=
  match q.situation with
  | .duringMarriage m _ => q.filing.inRequiredForm m.context companionFormSource
  | .afterMarriage _ => q.filing.authenticated formerFormSource

def Companion.effective (q : Companion) : Guard :=
  .all [q.permitted,q.inForm,q.choice.admitted q.situation q.filing]

def Companion.rules (q : Companion) : List (Branch String) :=
  let s := q.situation
  let d := q.filing
  let n := s.commonName
  let name := rendered (q.choice.name n)
  let chosenRoute := match q.choice.kind with
    | .birth => (companionBirthSource,"companion-name-from-birth-name")
    | .carriedWhenCommonNameChosen => (companionCurrentSource,"companion-name-from-former-carried-name")
  [emit "companion-name-attached" d.first s!"Der Begleitname wird dem Ehenamen vorangestellt oder angefügt: {name}."
      [companionSource] q.effective d.received.time,
   emit chosenRoute.2 d.first s!"Der Begleitname verwendet den gewählten Bestandteil: {q.choice.component}."
      [chosenRoute.1] q.effective d.received.time,
   emit "only-one-constituent-for-a-companion-name" d.first
      "Als Begleitname wird nur ein Bestandteil des erfassten Namens übernommen."
      [oneCompanionSource] (.all [q.effective,
        .check "Ausgangsname besteht aus mehreren eingetragenen Namensbestandteilen" (q.choice.original.name.components.length > 1)])
      d.received.time,
   emit "express-hyphen-between-companion-and-common-name" d.first
      s!"Die Erklärung bestimmt die Namensform mit Bindestrich: {name}."
      [companionHyphenSource] (.all [q.effective,
        fact companionHyphenSource "Die Verbindung durch Bindestrich ist ausdrücklich bestimmt" q.choice.expressHyphen])
      d.received.time,
   emit "multi-component-common-name-bars-a-companion" d.first
      "Ein Begleitname ist wegen der mehreren Bestandteile des Ehenamens ausgeschlossen."
      [multipleCommonNameSource] (.all [q.bound multipleCommonNameSource,
        .check "Der wirksam bestimmte Ehename besteht aus mehreren Bestandteilen" (n.name.components.length > 1)])
      (some d.declarationAt),
   emit "companion-name-declaration-away-from-wedding-needs-authentication" d.id
      "Die außerhalb der Eheschließung abgegebene Begleitnamenserklärung muss öffentlich beglaubigt werden."
      [companionFormSource] (.all [s.applies d.first d.declarationAt companionFormSource,
        d.declared s.context .companion companionFormSource,.deny (d.atCeremony s.context companionFormSource)])
      (some d.declarationAt),
   emit "earlier-revocation-bars-new-companion-name" d.first
      "Ein wirksamer früherer Widerruf schließt die erneute Begleitnamenserklärung aus."
      [companionNoRenewalSource] (.all [q.bound companionNoRenewalSource,q.revocations.blocks s d .companion])
      (some d.declarationAt)] ++ match s with
  | .duringMarriage _ _ => []
  | .afterMarriage m =>
    [m.filingFormRule d .companion,
     emit "companion-name-after-widowhood-or-divorce" d.first
      s!"Die Begleitnamensbestimmung gilt auch nach Verwitwung oder Scheidung: {name}."
      [formerCompanionSource,companionSource] q.effective d.received.time]

structure ForeignPermission where
  country : String
  foreignRule : String
  permitsExactAdaptation : Evidence := .unknown
  deriving Repr

def ForeignPermission.applies (f : ForeignPermission) (source : String) : Guard := .all [
  .check "Die andere Rechtsordnung und die konkrete dortige Namensbestimmung sind bezeichnet"
    (!f.country.isEmpty && !f.foreignRule.isEmpty),
  fact source "Die rechtlich einschlägige Regelung dieser anderen Rechtsordnung sieht diese Namensanpassung vor"
    f.permitsExactAdaptation]

structure AdaptationGrounds where
  formRespectsSorbianTradition : Evidence := .unknown
  spouseBelongsToSorbianPeople : Evidence := .unknown
  foreignPermission : Option ForeignPermission := none
  adaptationMatchesSpousesOrigin : Evidence := .unknown
  surnameTraditionallyFromTheLinguisticArea : Evidence := .unknown
  deriving Repr

def AdaptationGrounds.sorbian (g : AdaptationGrounds) : Guard := .all [
  fact sorbianSource "Diese Namensform entspricht der sorbischen Tradition" g.formRespectsSorbianTradition,
  fact sorbianSource "Dieser Ehegatte gehört dem sorbischen Volk an" g.spouseBelongsToSorbianPeople]

def AdaptationGrounds.foreign (g : AdaptationGrounds) (source : String) : Guard :=
  match g.foreignPermission with
  | some p => p.applies source
  | none => gap source "Das Vorliegen einer Namensregelung in der einschlägigen anderen Rechtsordnung ist geprüft"

def AdaptationGrounds.origin (g : AdaptationGrounds) : Guard := .all [g.foreign personalOriginSource,
  fact personalOriginSource "Diese Anpassung entspricht der Herkunft des erklärenden Ehegatten" g.adaptationMatchesSpousesOrigin]

def AdaptationGrounds.linguisticArea (g : AdaptationGrounds) : Guard := .all [g.foreign languageOriginSource,
  fact languageOriginSource "Der Ehename stammt traditionell aus dem Sprachraum dieser anderen Rechtsordnung"
    g.surnameTraditionallyFromTheLinguisticArea]

structure Adaptation where
  marriage : CurrentMarriage
  commonName : CommonNameAt
  filing : Filing
  proposedName : RecordedFamilyName
  actualGenderAdaptedFormOfThisCommonName : Evidence := .unknown
  grounds : AdaptationGrounds
  revocations : RevocationHistory
  deriving Repr

def Adaptation.situation (a : Adaptation) : Situation := .duringMarriage a.marriage a.commonName

def Adaptation.bound (a : Adaptation) (source : String) : Guard :=
  let d := a.filing
  .all [a.situation.applies d.first d.declarationAt source,
    d.bound a.marriage.context .adapt source,a.situation.nameWhenReceived d source]

def Adaptation.otherRequirements (a : Adaptation) : Guard :=
  let d := a.filing
  .all [a.bound adaptationSource,d.inRequiredForm a.marriage.context adaptationFormSource,
    .check "Die konkrete Namensform ist eingabeseitig vollständig bezeichnet" (wellFormedName a.proposedName),
    fact adaptationSource "Die vorgeschlagene Form ist für diesen Ehegatten eine Anpassung dieses Ehenamens an sein Geschlecht"
      a.actualGenderAdaptedFormOfThisCommonName,
    .deny (a.revocations.blocks a.situation d .adaptation)]

def Adaptation.effective (a : Adaptation) : Guard :=
  .all [a.otherRequirements,.any [a.grounds.sorbian,a.grounds.origin,a.grounds.linguisticArea]]

def Adaptation.rules (a : Adaptation) : List (Branch String) :=
  let d := a.filing
  let c := a.marriage.context
  [emit "spouse-uses-gender-adapted-form-of-common-name" d.first
      s!"Der erklärende Ehegatte führt den Ehenamen in der bestimmten geschlechtsangepassten Form {a.proposedName.display}."
      [adaptationSource] a.effective d.received.time,
   emit "adaptation-authorized-by-sorbian-tradition-and-affiliation" d.first
      "Sorbische Tradition und Zugehörigkeit des Ehegatten tragen diese Namensanpassung."
      [sorbianSource] (.all [a.otherRequirements,a.grounds.sorbian]) d.received.time,
   emit "adaptation-authorized-by-foreign-law-and-spouses-origin" d.first
      "Die zugeordnete ausländische Rechtsordnung und die Herkunft des Ehegatten tragen diese Namensanpassung."
      [personalOriginSource] (.all [a.otherRequirements,a.grounds.origin]) d.received.time,
   emit "adaptation-authorized-by-foreign-law-and-names-linguistic-origin" d.first
      "Die zugeordnete ausländische Rechtsordnung und der traditionelle Sprachraum dieses Ehenamens tragen diese Namensanpassung."
      [languageOriginSource] (.all [a.otherRequirements,a.grounds.linguisticArea]) d.received.time,
   emit "adapted-name-declaration-away-from-wedding-needs-authentication" d.id
      "Die außerhalb der Eheschließung abgegebene Erklärung zur Anpassung muss öffentlich beglaubigt werden."
      [adaptationFormSource] (.all [a.situation.applies d.first d.declarationAt adaptationFormSource,
        d.declared c .adapt adaptationFormSource,.deny (d.atCeremony c adaptationFormSource)])
      (some d.declarationAt),
   emit "earlier-revocation-bars-new-adaptation" d.first
      "Ein wirksamer früherer Widerruf schließt die erneute Erklärung zur geschlechtsangepassten Form aus."
      [adaptationNoRenewalSource] (.all [a.bound adaptationNoRenewalSource,
        a.revocations.blocks a.situation d .adaptation])
      (some d.declarationAt)]

end GermanLegalLean.BGB.MarriageNameVariations
