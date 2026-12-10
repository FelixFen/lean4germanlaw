import GermanLegalLean.Statutes.BGB.ChildGenderedSurnames
import GermanLegalLean.Statutes.BGB.ChildReacquiredSurnamesCases

namespace GermanLegalLean.BGB.ChildGenderedSurnamesCases

open ChildNameBasis ChildSpecialSurnameBasis ChildGenderedSurnames
open ChildReacquiredSurnamesCases (family context event issuance effectFor participation byChild parentConsent register familyName)
open AdoptionStatusAndName (RecordedFamilyName)

def original := familyName "Kral"
def adapted := familyName "Kralowa"
def alternative := familyName "Králová"

def birthRecord : BirthRecording := ⟨family,context.assessedAt,.found (some (event "Tatsächlicher Geburtseintrag" 200)),.unknown⟩

def minorProcedure (issued : Tick := 350) (age : Nat := 4)
    (label : String := "Erklärung zur angepassten Namensform") : Procedure :=
  let filed := issuance label ["Lea Feld"] issued (issued + 2)
  let other : OtherParentReview := ⟨family,some "Tom Gruber",filed.act.name,issued,.yes,parentConsent "Tom Gruber" (issued - 15) (issued - 12)⟩
  ⟨filed,effectFor filed (issued + 4),participation filed age,.parent "Lea Feld" ⟨family,issued,.yes,.yes⟩ other,birthRecord⟩

def adultProcedure (label : String) (issued : Tick) : Procedure :=
  let filed := issuance label [family.child] issued (issued + 2)
  ⟨filed,effectFor filed (issued + 4),participation filed 18,.self,birthRecord⟩

def proposal (p : Procedure) (before after : RecordedFamilyName) : Proposal :=
  ⟨⟨register family.child p.filed.act.atTime before,.yes⟩,after,.yes⟩

def sorbian (p : Procedure := minorProcedure) : Initial :=
  let candidate := proposal p original adapted
  ⟨p,candidate,.sorbian (FormKey.ofProposal candidate p context) .yes .yes,.yes,
    .noneThroughDeclaration family.child p.filed.act.name .yes⟩

def foreignEvidence (n : Proposal) (p : Procedure) : ForeignAssessment :=
  ⟨FormKey.ofProposal n p context,"Bezeichneter anderer Staat im synthetischen Fall",
    "Eingegebene Fallannahme F-3 zum konkreten fremdrechtlichen Formrecht",.yes,.yes⟩

def foreignOrigin : Initial :=
  {sorbian with basis := .foreignOrigin (foreignEvidence sorbian.proposal sorbian.procedure) .yes}

def foreignLanguage : Initial :=
  {sorbian with basis := .foreignLanguage (foreignEvidence sorbian.proposal sorbian.procedure) .yes}

def ownAdaptation : Initial := sorbian (adultProcedure "Eigene erste Anpassung" 350)

def specialAdult : AdultSorbian :=
  ⟨ownAdaptation.procedure,ownAdaptation.proposal,.yes,.yes,.yes⟩

def followup : ForeignFollowup :=
  let p := adultProcedure "Weiterer Formenwechsel" 402
  let n := proposal p adapted alternative
  ⟨foreignOrigin,p,n,foreignEvidence n p,.yes,.unknown⟩

def revokeByAdult : Revocation :=
  let p := adultProcedure "Eigener Widerruf nach Volljährigkeit" 444
  ⟨sorbian,⟨register family.child p.filed.act.atTime adapted,.yes⟩,p,.yes,.unknown⟩

def revokeByParent : Revocation :=
  let p := minorProcedure 444 4 "Eigene Erklärung des antragsberechtigten Elternteils zum Widerruf"
  ⟨sorbian,⟨register family.child p.filed.act.atTime adapted,.yes⟩,p,.yes,.unknown⟩

def repeatAfterRevocation : Initial :=
  {sorbian (adultProcedure "Erneute Anpassung nach Widerruf" 455) with history := revokeByAdult.forHistory context}

def earlyWithoutCertificate : Initial :=
  let p := minorProcedure 175
  sorbian {p with filed.publiclyAuthenticated := none}
def lateWithoutCertificate : Initial := sorbian {(minorProcedure 350) with filed.publiclyAuthenticated := none}

def courtReplacement (p : Procedure) : Procedure :=
  let replaced := .replacedByCourt (event "Familiengericht ersetzt die Einwilligung" (p.filed.act.atTime + 3)) .yes .yes
  match p.representation with
  | .parent actor custody other => {p with representation := .parent actor custody {other with consent := replaced}}
  | _ => p

private def emit (id judgment : String) (guard : Guard) (sources : List String) (t : Tick) : Branch String :=
  ⟨id,sources,family.child,judgment,guard,if guard.established then some t else none⟩

private def caseFor (id caption : String) (rows : List (Branch String)) : PackageCase :=
  ⟨id,caption,rows,some context.assessedAt,[],[
    "Namensformen und etwaige fremdrechtliche Voraussetzungen beruhen auf synthetischen, konkret zugeordneten Eingaben. Sie bezeichnen keine neu erschlossene ausländische Gesetzesfassung."]⟩

private def initialCase (id caption : String) (a : Initial) : PackageCase :=
  let p := a.procedure
  let references := match p.representation with
    | .self => [adultSource]
    | .parent _ _ other =>
      [parentSource,parentConsentSource,childConsentSource] ++
        if let .replacedByCourt .. := other.consent then [courtSource] else []
  caseFor id caption ([
    emit "1617f-gendered-name-change" ("Angepasste Geburtsnamensform · " ++ nameOf (a.name context))
      (a.applies context) ([a.basis.source,formSource] ++ references) p.effect.event.atTime] ++
    (match a.history with
     | .revoked previous =>
       [emit "1617f-revocation-bars-new-initial-declaration" "Der vorherige wirksame Widerruf sperrt eine erneute Anpassung nach Absatz 1."
          (.deny (a.history.allows context p.filed noRenewalSource)) [noRenewalSource] previous.revoked.atTime]
     | _ => []))

private def revokeCase (id caption : String) (r : Revocation) : PackageCase :=
  let sources := match r.procedure.representation with
    | .self => [revokeAdultSource]
    | .parent .. =>
      if r.procedure.age.completedYearsDetermined.value?.any (18 ≤ ·) then [revokeAdultSource,revokeMinorSource]
      else [revokeMinorSource]
  caseFor id caption [emit "1617f-effective-revocation" ("Wieder geführter ursprünglicher Geburtsname · " ++ nameOf (r.name context))
    (r.applies context) ([revokeSource,formSource] ++ sources) r.procedure.effect.event.atTime]

set_option maxRecDepth 25000
set_option maxHeartbeats 2200000

theorem three_routes_can_support_the_legal_form_and_a_foreign_form_remains_bound_to_its_file :
    nameOf (sorbian.name context) = "Kralowa" ∧
    nameOf (foreignOrigin.name context) = "Kralowa" ∧
    nameOf (foreignLanguage.name context) = "Kralowa" ∧
    let wrong := {foreignEvidence sorbian.proposal sorbian.procedure with key.revisedText := "Unabhängige Namensform"}
    ({foreignOrigin with basis := .foreignOrigin wrong .yes}.applies context).established = false := by decide +kernel

theorem registration_before_or_after_the_declaration_changes_the_required_form :
    (earlyWithoutCertificate.applies context).established = true ∧
    (lateWithoutCertificate.applies context).established = false ∧
    (lateWithoutCertificate.applies context).established false = false := by decide +kernel

theorem voice_of_the_child_and_other_parent_can_be_checked_at_their_own_events :
    ((sorbian (courtReplacement minorProcedure)).applies context).established = true ∧
    ((sorbian {minorProcedure with age := byChild minorProcedure.filed 14}).applies context).established = true ∧
    ((sorbian {minorProcedure with age := {participation minorProcedure.filed 5 with actualChildConsentOrJoinder := .no}}).applies context).established false = true := by decide +kernel

theorem adult_sorbian_special_choice_and_foreign_later_change_have_distinct_conditions :
    nameOf (ownAdaptation.name context) = "Kralowa" ∧
    nameOf (specialAdult.name context) = "Kralowa" ∧
    ({specialAdult with thisAdultIsAnUnmarriedWoman := .no}.applies context).established false = true ∧
    nameOf (followup.name context) = "Králová" ∧
    ({followup with initial := sorbian}.applies context).established false = true := by decide +kernel

theorem adulthood_changes_who_can_revoke_and_an_effective_revocation_blocks_renewal :
    nameOf (revokeByAdult.name context) = "Kral" ∧
    nameOf (revokeByParent.name context) = "Kral" ∧
    ({revokeByParent with procedure.age := participation revokeByParent.procedure.filed 18}.applies context).established false = true ∧
    (repeatAfterRevocation.applies context).established false = true ∧
    ((repeatAfterRevocation.history.allows context repeatAfterRevocation.procedure.filed noRenewalSource).established false) = true := by decide +kernel

def preBirthRevocation : Initial := {repeatAfterRevocation with
  history := .revoked ⟨family.child,"Behauptete frühere Anpassung",event "Behaupteter Widerruf vor Geburt" 90,.yes,.unknown⟩}

theorem a_revocation_of_an_adaptation_before_birth_does_not_establish_the_statutory_bar :
    (preBirthRevocation.applies context).established false = false ∧
    ((preBirthRevocation.applies context).gaps.any (fun premise => premise.evidence == Evidence.disputed)) = true := by decide +kernel

def spouseAndChildConsentAlias : Initial :=
  let p := minorProcedure
  let child := byChild p.filed 14
  let another := issuance "Anderer Elternteil erteilt passende Einwilligung" ["Tom Gruber"] 328 339
  let sameId := child.action.map (·.act.name) |>.getD ""
  let parentReview : OtherParentReview := ⟨family,some "Tom Gruber",p.filed.act.name,p.filed.act.atTime,.yes,
    .consent {another with received.name := sameId} .yes⟩
  sorbian {p with age := child,representation := .parent "Lea Feld" ⟨family,p.filed.act.atTime,.yes,.yes⟩ parentReview}

def revocationAlias : Revocation :=
  let r := revokeByAdult
  let p := r.procedure
  let sameId := r.original.procedure.filed.act.name
  {r with procedure := {p with
    filed.act.name := sameId
    effect.declared := sameId
    age.forFiling := sameId}}

theorem two_different_consent_events_cannot_share_an_identifier_with_different_times :
    (spouseAndChildConsentAlias.applies context).established = false ∧
    ((spouseAndChildConsentAlias.applies context).gaps.any (fun premise => premise.evidence == Evidence.disputed)) = true := by decide +kernel

theorem first_adjustment_and_its_later_revocation_are_distinct_concrete_declarations :
    (revocationAlias.applies context).established = false ∧
    ((revocationAlias.applies context).gaps.any (fun premise => premise.evidence == Evidence.disputed)) = true ∧
    (revokeByAdult.applies context).established = true := by decide +kernel

def package : Package := ⟨"child-gendered-surnames","Geschlechtsangepasste Formen eines Geburtsnamens",[
  initialCase "V1617f-sorbische-form" "Zugehörigkeit zum sorbischen Volk und entsprechende Namensform wurden für diese Person einzeln festgestellt." sorbian,
  initialCase "V1617f-fremde-form-historische-herkunft" "Rechtlich vorgegebene fremde Namensform und die persönliche Herkunft passen nach der synthetischen Fallfeststellung zusammen." foreignOrigin,
  initialCase "V1617f-fremde-form-sprachraum" "Die synthetisch beurteilte fremde Rechtsordnung erlaubt die Form und der Geburtsname stammt traditionell aus dem zugehörigen Sprachraum." foreignLanguage,
  initialCase "V1617f-keine-sorbische-zugehoerigkeit" "Die beschriebene Traditionsform reicht bei ausdrücklich verneinter Zugehörigkeit für diesen Rechtsweg nicht aus."
    {sorbian with basis := .sorbian (FormKey.ofProposal sorbian.proposal sorbian.procedure context) .yes .no},
  initialCase "V1617f-gerichtlicher-ersatz" "Mitwirksame Einwilligung des anderen Elternteils wird durch gerichtlich bestätigten Ersatz im Kindeswohl getätigt."
    (sorbian (courtReplacement minorProcedure)),
  initialCase "V1617f-vierzehn-eigene-erklaerung" "Mit 14 erklärt das beschränkt geschäftsfähige Kind persönlich und mit Zustimmung der gesetzlichen Vertretung."
    (sorbian {minorProcedure with age := byChild minorProcedure.filed 14}),
  initialCase "V1617f-kind-und-elternteil-alias-zweier-zeiten" "Zwei zugeordnete Einwilligungsvorgänge werden unter derselben Kennung zu verschiedenen Zeitpunkten bestätigt."
    spouseAndChildConsentAlias,
  initialCase "V1617f-fuenf-ohne-kindeserklaerung" "Die notwendige Einwilligung des fünfjährigen Kindes ist ausdrücklich nicht erklärt."
    (sorbian {minorProcedure with age := {participation minorProcedure.filed 5 with actualChildConsentOrJoinder := .no}}),
  initialCase "V1617f-vor-geburtseintrag-ohne-beglaubigung" "Die Anpassung ist vor der tatsächlich späteren Beurkundung der Geburt abgegeben."
    earlyWithoutCertificate,
  initialCase "V1617f-nach-geburtseintrag-ohne-formbeleg" "Die Erklärung wurde nach der Beurkundung abgegeben. Zur öffentlichen Beglaubigung fehlen die Unterlagen."
    lateWithoutCertificate,
  initialCase "V1617f-volljaehrige-erklaerung" "Die Person erklärt mit vollendetem 18. Lebensjahr selbst die einschlägige Anpassung." ownAdaptation,
  caseFor "V1617f-unverheiratete-sorbin-besondere-form" "Eine volljährige unverheiratete Sorbin wählt die rechtlich bestätigte Form für verheiratete Frauen."
    [emit "1617f-special-adult-sorbian-form" ("Geburtsnamensform · " ++ nameOf (specialAdult.name context))
      (specialAdult.applies context) [specialSorbianSource,adultSource,formSource] specialAdult.procedure.effect.event.atTime],
  caseFor "V1617f-unverheiratete-voraussetzung-verneint" "Der Tatbestand unverheirateter Person ist ausdrücklich verneint."
    [emit "1617f-special-adult-sorbian-form" "Die besondere Formwahl ist für die beurteilte Person eröffnet."
      ({specialAdult with thisAdultIsAnUnmarriedWoman := .no}.applies context) [specialSorbianSource] specialAdult.procedure.effect.event.atTime],
  caseFor "V1617f-zulaessiger-fremdrechtlicher-weiterwechsel" "Die nachgeführte fremdrechtliche Akte lässt den weiteren Formenwechsel desselben Geburtsnamens zu."
    [emit "1617f-later-foreign-form" ("Gewechselte Namensform · " ++ nameOf (followup.name context))
      (followup.applies context) [foreignChangeSource,adultSource,formSource] followup.next.effect.event.atTime],
  caseFor "V1617f-ausgetauschte-ausgangsform" "Der belegte frühere Weg beruhte auf sorbischer Tradition. Der fremdrechtliche Folgeweg passt dazu nicht."
    [emit "1617f-later-foreign-form" "Der bestimmte Formenwechsel ist nach derselben anderen Rechtsordnung zulässig."
      ({followup with initial := sorbian}.applies context) [foreignChangeSource] followup.next.effect.event.atTime],
  revokeCase "V1617f-minderjaehrig-widerruf" "Bei fortbestehender Minderjährigkeit erfolgt der formgültige Widerruf durch eine berechtigte Person mit den zugeordneten Beteiligungen." revokeByParent,
  revokeCase "V1617f-erwachsen-widerruf-selbst" "Das inzwischen volljährige Kind widerruft selbst die frühere Anpassung." revokeByAdult,
  revokeCase "V1617f-anpassung-und-widerruf-alias" "Der bestätigte frühere Anpassungsakt und der spätere Widerruf tragen dieselbe Ereigniskennung."
    revocationAlias,
  revokeCase "V1617f-nach-volljaehrigkeit-kein-elternwiderruf" "Beim volljährig gewordenen Kind ist die entsprechende frühere Elternvertretung für den Widerruf nicht mehr tragfähig."
    {revokeByParent with procedure.age := participation revokeByParent.procedure.filed 18},
  initialCase "V1617f-neue-anpassung-nach-wirksamem-widerruf" "Ein belegt wirksamer Widerruf ist vor der erneuten Erklärung eingetreten." repeatAfterRevocation,
  initialCase "V1617f-behaupteter-widerruf-vor-geburt" "Die Akte behauptet einen Widerruf vor der bestätigten Geburt derselben Person." preBirthRevocation
]⟩

end GermanLegalLean.BGB.ChildGenderedSurnamesCases
