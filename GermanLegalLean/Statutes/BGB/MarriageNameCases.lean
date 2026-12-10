import GermanLegalLean.Statutes.BGB.MarriageNameVariations

namespace GermanLegalLean.BGB.MarriageNameCases

open MarriageImpediments (Key)
open KinshipAndParentage (Event)
open AdoptionStatusAndName (RecordedFamilyName)
open MarriedNames MarriageNameVariations

private def key : Key := ⟨"Ehe M-746","Mara Niehoff","Alex Dittmer"⟩
private def ctx : MarriedNames.Context := ⟨key,100,350,.yes,.yes⟩
private def live (atTime : Tick) : CurrentMarriage := ⟨ctx,atTime,.yes⟩

private def noSignature : Form.DeclarationFacts := {
  actualDocument := .no,actualElectronicDocument := .no
}

private def notarizedSignature : Form.DeclarationFacts :=
  {noSignature with actualDocument := .yes,certifiedPaperSignature := .yes}

private def form (f : Form.DeclarationFacts) (two : Bool := false) : Form.Facts := {
  declarations := if two then .bilateral f f else .single f,
  authenticationChoice := .unrestricted,
  jointNotarialRecording := .no,recordedOffer := .no,recordedAcceptance := .no,
  judicialSettlement := .no
}

private def weddingFile : Filing :=
  ⟨key,"Erklärung E100",.common,key.first,some key.second,100,.known 100,"Standesamt Linde",.yes,.yes,.yes,none,.unknown⟩

private def personalFile (id : String) (kind : FilingKind) (person : String) (t : Tick) : Filing :=
  ⟨key,id,kind,person,none,t,.known t,"Standesamt Linde",.yes,.yes,.no,some (form notarizedSignature),.yes⟩

private def name (person : String) (role : NameRole) (t : Tick) (n : RecordedFamilyName) : AttestedName :=
  ⟨key,person,role,t,"Registerauszug A592",n,.yes⟩

private def firstBirth (t : Tick) : AttestedName :=
  name key.first .birthRegister t ⟨"Rietz Lahn Kies",["Rietz","Lahn","Kies"]⟩

private def firstCurrent (t : Tick) : AttestedName :=
  name key.first .currentlyCarried t ⟨"Novák",["Novák"]⟩

private def secondCurrent (t : Tick) : AttestedName :=
  name key.second .currentlyCarried t ⟨"Ufer Wiese",["Ufer","Wiese"]⟩

private def secondBirth (t : Tick) : AttestedName :=
  name key.second .birthRegister t ⟨"Dittmer",["Dittmer"]⟩

private def chooseBirth : Designation :=
  ⟨live 100,weddingFile,.single .birth (firstBirth 100) .whole,.noneThroughFiling .yes⟩
private def chooseCurrent : Designation := {chooseBirth with choice := .single .current (firstCurrent 100) .whole}
private def chooseSubset : Designation := {chooseBirth with
  choice := .single .birth (firstBirth 100) (.subset ⟨"Lahn Kies",["Lahn","Kies"]⟩ .yes)}
private def chooseInvalidSubset : Designation := {chooseBirth with
  choice := .single .birth (firstBirth 100) (.subset ⟨"Lahn Wiese",["Lahn","Wiese"]⟩ .yes)}

private def doubleChoice (without : Evidence) (a := "Rietz") (b := "Ufer") : Choice :=
  .double ⟨firstBirth 100,.birth,a⟩ ⟨secondCurrent 100,.current,b⟩ true without

private def chooseDouble : Designation := {chooseBirth with choice := doubleChoice .no}

private def laterFile : Filing := {weddingFile with
  id := "Erklärung E130",declarationAt := 130,received := .known 132,
  atWeddingCeremony := .no,form := some (form notarizedSignature true),formAttestationConcernsThisFiling := .yes}

private def chooseLater : Designation :=
  ⟨live 130,laterFile,.single .birth (firstBirth 130) (.subset ⟨"Lahn",["Lahn"]⟩ .yes),.noneThroughFiling .yes⟩

private def noCommon : NoDesignation :=
  ⟨live 150,key.second,.yes,name key.second .atWedding 100 ⟨"Ufer Wiese",["Ufer","Wiese"]⟩⟩

private def establishedCommon : CommonNameAt :=
  ⟨key,weddingFile.id,100,100,⟨"Novák",["Novák"]⟩,[key.first],.continuesThrough 350,.yes⟩

private def wouldReplace : Designation := {chooseLater with history := .existing establishedCommon}

private def cohort : TransitionCohort := ⟨120,.yes,.yes⟩

private def chooseTransitionalDouble : Designation :=
  {chooseLater with
    choice := .double ⟨firstBirth 130,.birth,"Rietz"⟩ ⟨secondBirth 130,.birth,"Dittmer"⟩ true .no,
    history := .transitionalDouble establishedCommon cohort}

private def divorced : FormerMarriage :=
  ⟨ctx,key.second,establishedCommon,.divorced,.known 200,.yes⟩

private def widowed : FormerMarriage := {divorced with kind := .widowed}

private def takeBirth : Reacquisition :=
  ⟨divorced,personalFile "Erklärung E230" .regain key.second 230,.birth,secondBirth 100⟩

private def takePrevious : Reacquisition :=
  {takeBirth with
    former := widowed,kind := .previouslyCarried,
    chosenName := name key.second .beforeCommonName 100 ⟨"Ufer Wiese",["Ufer","Wiese"]⟩}

private def companion : Companion :=
  ⟨.duringMarriage (live 145) establishedCommon,personalFile "Begleitname B145" .companion key.second 145,
    ⟨.carriedWhenCommonNameChosen,secondCurrent 100,"Wiese",.prefix,.yes⟩,.noneThroughDeclaration .yes⟩

private def fromBirth : Companion :=
  {companion with choice := ⟨.birth,secondBirth 100,"Dittmer",.suffix,.no⟩}

private def companionUsingCeasedName : Companion :=
  {companion with situation := .duringMarriage (live 145) {establishedCommon with validity := .ceasedAt 141}}

private def multipleCommon : CommonNameAt :=
  {establishedCommon with name := ⟨"Novák-Ufer",["Novák","Ufer"]⟩,contributors := [key.first,key.second]}

private def contributorAsCompanion : Companion := {companion with
  filing.first := key.first,
  choice := ⟨.birth,firstBirth 100,"Rietz",.suffix,.no⟩}

private def companionAfter : Companion :=
  {fromBirth with
    situation := .afterMarriage divorced,
    filing := personalFile "Begleitname B242" .companion key.second 242}

private def recallCompanion : Revocation :=
  ⟨.duringMarriage (live 173) establishedCommon,
    ⟨key,companion.filing.id,establishedCommon.id,.companion,key.second,145,.yes⟩,
    personalFile "Widerruf W173" .revokeCompanion key.second 173⟩

private def againCompanion : Companion :=
  {companion with
    situation := .duringMarriage (live 186) establishedCommon,
    filing := personalFile "Begleitname B186" .companion key.second 186,
    revocations := .invoked recallCompanion .yes}

private def foreign : ForeignPermission :=
  ⟨"Fiktiver Staat F","Im synthetischen Fall festgestellte ausländische Namensregel F42",.yes⟩

private def adaptation : Adaptation :=
  ⟨live 147,establishedCommon,personalFile "Namensanpassung N147" .adapt key.first 147,⟨"Nováková",["Nováková"]⟩,
    .yes,⟨.no,.no,some foreign,.yes,.no⟩,.noneThroughDeclaration .yes⟩

private def languageAdaptation : Adaptation :=
  {adaptation with grounds.adaptationMatchesSpousesOrigin := .no,grounds.surnameTraditionallyFromTheLinguisticArea := .yes}

private def sorbianAdaptation : Adaptation := {adaptation with
  proposedName := ⟨"Novákowa",["Novákowa"]⟩,
  grounds := ⟨.yes,.yes,some {foreign with permitsExactAdaptation := .no},.no,.no⟩ }

private def recallAdaptation : Revocation :=
  ⟨.duringMarriage (live 174) establishedCommon,
    ⟨key,adaptation.filing.id,establishedCommon.id,.adaptation,key.first,147,.yes⟩,
    personalFile "Widerruf W174" .revokeAdaptation key.first 174⟩

private def againAdaptation : Adaptation :=
  {adaptation with
    marriage := live 187,filing := personalFile "Namensanpassung N187" .adapt key.first 187,
    revocations := .invoked recallAdaptation .yes}

private def adaptAfterCompanionRevocation : Adaptation :=
  {adaptation with
    marriage := live 189,
    filing := personalFile "Namensanpassung N189" .adapt key.second 189,
    revocations := .invoked recallCompanion .yes}

private def openGuard (g : Guard) : Bool := !g.established && !g.established false

private def shows (findings : List (Branch String)) (id : String) (desired := true) : Bool :=
  findings.any (fun finding => finding.id == id && finding.guard.established desired)

set_option maxRecDepth 16000
set_option maxHeartbeats 8500000

theorem choice_at_wedding_yields_the_common_surname_without_later_form :
    chooseBirth.entitled.established ∧ chooseBirth.effective.established ∧ chooseCurrent.effective.established ∧
    (CommonNameAt.fromDesignation chooseCurrent).any (fun n => n.name.display == "Novák" && n.contributors == [key.first]) ∧
    shows chooseBirth.rules "common-name-should-be-designated-at-wedding" ∧
    shows chooseBirth.rules "birth-name-is-legally-registerable-at-this-declaration" ∧
    ({chooseBirth with choice := .single .birth (firstBirth 130) .whole}.effective).established false := by decide

theorem name_at_wedding_continues_only_with_evidence_of_no_common_name :
    noCommon.keeps.established ∧
    ({noCommon with noCommonNameDesignatedThroughAssessment := .no}.keeps).established false ∧
    openGuard {noCommon with noCommonNameDesignatedThroughAssessment := .unknown}.keeps ∧
    ({noCommon with nameAtWedding.atTime := 130}.keeps).established false := by decide

theorem double_name_takes_one_component_from_each_spouse_and_observes_hyphen_choice :
    (CommonNameAt.fromDesignation chooseDouble).any (fun n => n.name.display == "Rietz-Ufer") ∧
    (CommonNameAt.fromDesignation {chooseDouble with choice := doubleChoice .yes}).any (fun n => n.name.display == "Rietz Ufer") ∧
    shows chooseDouble.rules "double-common-name-default-hyphen" ∧
    shows {chooseDouble with choice := doubleChoice .yes}.rules "double-common-name-express-unhyphenated" ∧
    ({chooseDouble with choice := doubleChoice .no "Rietz Lahn"}.effective).established false ∧
    openGuard {chooseDouble with choice := doubleChoice .unknown}.effective ∧
    ({chooseDouble with choice := .double ⟨firstBirth 100,.birth,"Rietz"⟩ ⟨firstBirth 100,.birth,"Kies"⟩ true .no}.effective).established false := by decide

theorem a_single_selection_may_use_several_admitted_components :
    (CommonNameAt.fromDesignation chooseSubset).any (fun n => n.name.display == "Lahn Kies") ∧
    chooseInvalidSubset.effective.established false ∧
    ({chooseSubset with choice := .single .birth (firstBirth 100) (.subset ⟨"Lahn Lahn",["Lahn","Lahn"]⟩ .yes)}.effective).established false := by decide

theorem subsequent_designation_requires_authentication_for_both_declarants :
    chooseLater.effective.established ∧
    shows chooseLater.rules "later-common-name-declaration-requires-public-authentication" ∧
    shows {chooseLater with filing := {laterFile with form := some (form noSignature true)}}.rules
      "later-common-name-declaration-requires-public-authentication" ∧
    ({chooseLater with filing := {laterFile with form := some (form noSignature true)}}.effective).established false ∧
    ({chooseLater with filing := {laterFile with form := some (form notarizedSignature)}}.effective).established false ∧
    openGuard {chooseLater with filing := {laterFile with form := none}}.effective := by decide

theorem designations_are_subject_to_history_and_names_have_a_separate_validity_period :
    wouldReplace.effective.established false ∧
    openGuard {chooseLater with history := .unknown}.effective ∧
    chooseTransitionalDouble.effective.established ∧
    ({chooseTransitionalDouble with history := .transitionalDouble establishedCommon {cohort with alreadyCarriedThisCommonName := .no}}.effective).established false ∧
    ({chooseTransitionalDouble with history := .transitionalDouble establishedCommon {cohort with cutoff := 99}}.effective).established false ∧
    openGuard {chooseTransitionalDouble with history := .transitionalDouble establishedCommon {cohort with legallyCorrespondsToFirstOfMay2025 := .unknown}}.effective ∧
    ({chooseLater with history := .transitionalDouble establishedCommon cohort}.effective).established false ∧
    (establishedCommon.bound ctx carrySource 131).established ∧
    ({establishedCommon with validity := .ceasedAt 132}.bound ctx carrySource 133).established false ∧
    ((CommonNameAt.fromDesignation chooseCurrent).all (fun n => openGuard (n.bound ctx carrySource 131))) := by decide

theorem retention_and_reacquisition_depend_on_status_role_form_and_time :
    divorced.keepRule.supported ∧ widowed.keepRule.supported ∧
    takeBirth.effective.established ∧ takePrevious.effective.established ∧
    (divorced.filingFormRule takeBirth.filing .regain).supported ∧
    ({takeBirth with chosenName := secondBirth 230}.effective).established false ∧
    ({takePrevious with chosenName.role := .atWedding}.effective).established false ∧
    ({takeBirth with former.legallyEffectiveEnd := .known 245}.effective).established false ∧
    ({takeBirth with filing.form := some (form noSignature)}.effective).established false := by decide

theorem companion_uses_the_historical_name_date_and_respects_personal_and_name_limits :
    companion.effective.established ∧
    (companion.choice.name establishedCommon).any (fun n => n.display == "Wiese-Novák") ∧
    fromBirth.effective.established ∧
    (fromBirth.choice.name establishedCommon).any (fun n => n.display == "Novák Dittmer") ∧
    ({companion with choice.original := secondCurrent 145}.effective).established false ∧
    contributorAsCompanion.effective.established false ∧
    ({companion with situation := .duringMarriage (live 145) multipleCommon}.effective).established false ∧
    companionUsingCeasedName.effective.established false ∧
    ({companion with choice.component := "Ufer Wiese"}.effective).established false ∧
    openGuard {companion with choice.expressHyphen := .unknown}.effective := by decide

theorem companion_after_divorce_uses_corresponding_requirements_and_authentication :
    companionAfter.effective.established ∧
    shows companionAfter.rules "companion-name-after-widowhood-or-divorce" ∧
    shows companionAfter.rules "former-spouses-name-declaration-requires-public-authentication" ∧
    ({companionAfter with filing.form := some (form noSignature)}.effective).established false ∧
    ({companion with filing.form := some (form noSignature)}.effective).established false := by decide

theorem companion_revocation_requires_authentication_before_it_bars_a_new_act :
    recallCompanion.effective.established ∧
    shows recallCompanion.rules "companion-revocation-needs-public-authentication" ∧
    shows againCompanion.rules "earlier-revocation-bars-new-companion-name" ∧
    againCompanion.effective.established false ∧
    let unconfirmed := {recallCompanion with filing.form := none}
    let invalid := {recallCompanion with filing.form := some (form noSignature)}
    invalid.effective.established false ∧
    openGuard {againCompanion with revocations := .invoked unconfirmed .yes}.effective ∧
    ((RevocationHistory.invoked invalid .yes).blocks againCompanion.situation againCompanion.filing .companion).established false ∧
    openGuard ((RevocationHistory.invoked invalid .unknown).blocks againCompanion.situation againCompanion.filing .companion) := by decide

theorem three_adaptation_routes_keep_distinct_connections_to_the_statutory_grounds :
    shows sorbianAdaptation.rules "adaptation-authorized-by-sorbian-tradition-and-affiliation" ∧
    ({sorbianAdaptation with grounds.spouseBelongsToSorbianPeople := .no}.effective).established false ∧
    shows adaptation.rules "adaptation-authorized-by-foreign-law-and-spouses-origin" ∧
    shows languageAdaptation.rules "adaptation-authorized-by-foreign-law-and-names-linguistic-origin" ∧
    ({adaptation with grounds.adaptationMatchesSpousesOrigin := .no}.effective).established false ∧
    ({languageAdaptation with grounds.foreignPermission := some {foreign with permitsExactAdaptation := .no}}.effective).established false ∧
    openGuard {languageAdaptation with grounds.foreignPermission := none}.effective := by decide

theorem late_adaptation_and_revocation_have_separate_form_and_renewal_conditions :
    adaptation.effective.established ∧
    shows adaptation.rules "adapted-name-declaration-away-from-wedding-needs-authentication" ∧
    ({adaptation with filing.form := some (form noSignature)}.effective).established false ∧
    recallAdaptation.effective.established ∧
    shows recallAdaptation.rules "gender-adaptation-revocation-needs-public-authentication" ∧
    ({recallAdaptation with filing.form := some (form noSignature)}.effective).established false ∧
    shows againAdaptation.rules "earlier-revocation-bars-new-adaptation" ∧
    againAdaptation.effective.established false ∧
    openGuard {againAdaptation with revocations := .unknown}.effective := by decide

theorem a_companion_revocation_only_blocks_the_companion_scope :
    let inconsistent := {recallCompanion with filing.kind := .revokeAdaptation}
    let reviewed := {adaptAfterCompanionRevocation with revocations := .invoked inconsistent .yes}
    recallCompanion.effective.established ∧
    adaptAfterCompanionRevocation.effective.established ∧
    openGuard {adaptAfterCompanionRevocation with revocations := .invoked recallCompanion .unknown}.effective ∧
    openGuard reviewed.effective ∧ reviewed.effective.premises.any (·.evidence == .disputed) ∧
    againCompanion.effective.established false := by decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"MN-" ++ id,description,findings,some ctx.asOf,[],[]⟩

def cases : List PackageCase := [
  demo "BIRTH-AT-WEDDING" "Beide Ehegatten wählen bei der Eheschließung den rechtlich registrierten Geburtsnamen einer Person."
    chooseBirth.rules,
  demo "CARRIED-AT-DECLARATION" "Gemeinsam gewählt wird der zur Zeit der Erklärung geführte Familienname, der vom Geburtsnamen abweicht."
    chooseCurrent.rules,
  demo "NO-DESIGNATION" "Es ist festgestellt, dass die Ehegatten bis zum Stichtag keinen gemeinsamen Namen bestimmt haben."
    [noCommon.rule],
  demo "DESIGNATION-HISTORY-OPEN" "Bis zum Stichtag wurde kein Namensvorgang recherchiert. Feststellungen zum Unterbleiben einer Namensbestimmung fehlen."
    [{noCommon with noCommonNameDesignatedThroughAssessment := .unknown}.rule],
  demo "DOUBLE-HYPHEN" "Aus zwei rechtlich erfassten Mehrfachnamen wird je ein registrierter Namensbestandteil gewählt. Die gemeinsame Erklärung sieht keinen Wegfall des Bindestrichs vor."
    chooseDouble.rules,
  demo "DOUBLE-EXPRESS-NO-HYPHEN" "Die beteiligten Ehegatten bestimmen gemeinsam, dass der Doppelname keinen Bindestrich enthält."
    {chooseDouble with choice := doubleChoice .yes}.rules,
  demo "DOUBLE-TOO-MANY-COMPONENTS" "Zwei registrierte Bestandteile nur eines Geburtsnamens werden als ein Beitrag zum Doppelnamen vorgeschlagen."
    {chooseDouble with choice := doubleChoice .no "Rietz Lahn"}.rules,
  demo "DOUBLE-HYPHEN-OPEN" "Der Inhalt der gemeinsamen Erklärung zum Bindestrich konnte nicht aufgeklärt werden."
    {chooseDouble with choice := doubleChoice .unknown}.rules,
  demo "CHOSE-TWO-FROM-ONE-NAME" "Aus einem Geburtsnamen mit drei Bestandteilen übernimmt die gemeinsame Erklärung die zwei registrierten Bestandteile Lahn und Kies."
    chooseSubset.rules,
  demo "SUBSET-UNREGISTERED-COMPONENT" "Ein Bestandteil der gemeinsamen Wahl existiert im betreffenden Ausgangsnamen nicht."
    chooseInvalidSubset.rules,
  demo "LATE-AUTHENTICATED" "Die gemeinsame Erklärung wird nach der Eheschließung durch beide Ehegatten öffentlich beglaubigt abgegeben und gegenüber dem Standesamt wirksam."
    chooseLater.rules,
  demo "LATE-UNCERTIFIED" "Die spätere Erklärung beider Ehegatten wurde ausdrücklich ohne die öffentlichen Beglaubigungsformen abgegeben."
    {chooseLater with filing.form := some (form noSignature true)}.rules,
  demo "SECOND-UNCHANGED-MARRIAGE-NAME-REFUTED" "Die Ehegatten führen bereits einen verbindlich bestimmten Ehenamen. Eine Sonderregel für die erneute gewöhnliche Wahl ist ausgeschlossen."
    wouldReplace.rules,
  demo "TRANSITIONAL-DOUBLE-NAME" "Die Ehegatten gehören zu den am 1. Mai 2025 bereits einen Ehenamen führenden Paaren. Sie bestimmen unter der Sonderregel einen Doppelnamen aus ihren beiden Namen."
    chooseTransitionalDouble.rules,
  demo "TRANSITIONAL-COHORT-IMPOSSIBLE" "Die Ehe wurde erst nach dem gesetzlich zugeordneten Stichtag geschlossen. Der trotzdem behauptete Bestand ihres Ehenamens am Stichtag scheitert an der Zeitrelation."
    {chooseTransitionalDouble with history := .transitionalDouble establishedCommon {cohort with cutoff := 99}}.rules,
  demo "DESIGNATION-BEFORE-CURRENT-ACTION-OPEN" "Eine frühere wirksame Ehenamensbestimmung oder rechtliche Änderungsgrundlage konnte nicht geklärt werden."
    {chooseLater with history := .unknown}.rules,
  demo "WIDOWED-OR-DIVORCED-KEEPS-NAME" "Scheidung und Verwitwung werden als alternative Gründe für den Fortbestand desselben Ehenamens getrennt geprüft."
    [divorced.keepRule,widowed.keepRule],
  demo "REGAIN-BIRTH-NAME" "Nach Scheidung nimmt ein Ehegatte durch öffentlich beglaubigte Erklärung gegenüber dem Standesamt seinen Geburtsnamen wieder an."
    [divorced.filingFormRule takeBirth.filing .regain,takeBirth.rule],
  demo "REGAIN-PRE-DESIGNATION-NAME" "Nach Verwitwung wird der bis zur Bestimmung des Ehenamens geführte Name wieder angenommen."
    [widowed.filingFormRule takePrevious.filing .regain,takePrevious.rule],
  demo "REGAIN-BEFORE-DIVORCE" "Die Erklärung wurde abgegeben, bevor die Scheidung rechtskräftig wurde."
    [{takeBirth with former.legallyEffectiveEnd := .known 245}.rule],
  demo "COMPANION-HYPHEN-WITH-PAST-CARRIED-NAME" "Der Ehegatte, dessen Name nicht Ehename wurde, wählt einen Bestandteil des bei der gemeinsamen Bestimmung geführten Namens. Er bestimmt die Voranstellung mit Bindestrich."
    companion.rules,
  demo "COMPANION-BIRTH-SUFFIX" "Der Ehegatte fügt seinen Geburtsnamen als Begleitnamen an. Ein Bindestrich ist ausdrücklich nicht erklärt."
    fromBirth.rules,
  demo "COMPANION-FROM-WRONG-SPOUSE" "Der Name der erklärenden Person wurde zuvor selbst als Ehename gewählt."
    contributorAsCompanion.rules,
  demo "COMPANION-MULTIPLE-COMMON" "Der gewählte Ehename besteht aus zwei rechtlich erfassten Bestandteilen."
    {companion with situation := .duringMarriage (live 145) multipleCommon}.rules,
  demo "COMPANION-DESIGNATION-CEASED" "Der früher wirksam bestimmte Ehename war am Tag der Begleitnamenerklärung bereits durch eine rechtlich festgestellte Änderung außer Kraft."
    companionUsingCeasedName.rules,
  demo "COMPANION-TOO-MANY-CHOICES" "Beide Bestandteile des früher geführten Namens sollen als Begleitname verwendet werden."
    {companion with choice.component := "Ufer Wiese"}.rules,
  demo "COMPANION-AFTER-DIVORCE" "Der frühere Ehegatte erklärt nach Scheidung gegenüber dem Standesamt, dass er dem Ehenamen öffentlich beglaubigt seinen Geburtsnamen anfügt."
    companionAfter.rules,
  demo "COMPANION-WITHOUT-AUTHENTICATION" "Die Begleitnamenerklärung wurde außerhalb der Eheschließung vollständig ohne öffentliche Beglaubigung abgegeben."
    {companion with filing.form := some (form noSignature)}.rules,
  demo "COMPANION-REVOKED" "Der Standesbeamte erhält einen öffentlich beglaubigten Widerruf des wirksam erklärten Begleitnamens."
    recallCompanion.rules,
  demo "COMPANION-REVOKED-THEN-REPEATED" "Der Ehegatte versucht, nach belegtem wirksamem Widerruf erneut einen Begleitnamen zu erklären."
    againCompanion.rules,
  demo "COMPANION-REVOCATION-WITHOUT-AUTHENTICATION" "Der Begleitnamenwiderruf wurde nicht öffentlich beglaubigt."
    {recallCompanion with filing.form := some (form noSignature)}.rules,
  demo "ADAPT-SORBIAN" "Für diesen synthetischen Fall sind die Entsprechung mit der sorbischen Tradition und die Zugehörigkeit des Ehegatten zum sorbischen Volk ausdrücklich gegeben."
    sorbianAdaptation.rules,
  demo "ADAPT-SORBIAN-AFFILIATION-REFUTED" "Die Form entspricht im synthetischen Fall der sorbischen Tradition. Die Zugehörigkeit zum sorbischen Volk ist ausdrücklich widerlegt."
    {sorbianAdaptation with grounds.spouseBelongsToSorbianPeople := .no}.rules,
  demo "ADAPT-FOREIGN-WITH-PERSONAL-ORIGIN" "Im synthetischen Fall ist die gesetzliche Grundlage im fiktiven Staat F und der Bezug zur Herkunft des Ehegatten festgestellt."
    adaptation.rules,
  demo "ADAPT-FOREIGN-WITH-LINGUISTIC-ORIGIN" "Die synthetische Rechtsordnung sieht die Anpassung vor. Der Name stammt aus dem dortigen Sprachraum, die Person selbst nicht."
    languageAdaptation.rules,
  demo "ADAPT-FOREIGN-LAW-OPEN" "Über die Anpassungsregel im ausländischen Recht fehlt eine Beurteilung."
    {languageAdaptation with grounds.foreignPermission := none}.rules,
  demo "ADAPT-LATER-WITHOUT-AUTHENTICATION" "Die rechtlich zulässige Anpassung wird nach der Eheschließung erklärt. Öffentliche Beglaubigung liegt ausdrücklich nicht vor."
    {adaptation with filing.form := some (form noSignature)}.rules,
  demo "ADAPTATION-REVOKED" "Der Ehegatte widerruft die in Kraft befindliche Namensanpassung formwirksam gegenüber dem Standesamt."
    recallAdaptation.rules,
  demo "ADAPTATION-REVOKED-THEN-REPEATED" "Der Ehegatte erklärt die Namensanpassung nach ihrem wirksamen Widerruf erneut."
    againAdaptation.rules,
  demo "ADAPTATION-AFTER-COMPANION-REVOCATION" "Nach vollständiger Aktenprüfung liegt ein früherer Begleitnamenwiderruf und kein früherer Widerruf einer Namensanpassung vor."
    adaptAfterCompanionRevocation.rules,
  demo "ACT-AND-REVOCATION-DO-NOT-MATCH" "Die vorgelegte Widerrufsurkunde bezeichnet eine Namensanpassung. Der zugeordnete ursprüngliche Vorgang betrifft einen Begleitnamen."
    {adaptAfterCompanionRevocation with revocations := .invoked {recallCompanion with filing.kind := .revokeAdaptation} .yes}.rules,
  demo "ADAPTATION-REVOCATION-WITHOUT-AUTHENTICATION" "Der Widerruf der Namensanpassung wurde nicht öffentlich beglaubigt."
    {recallAdaptation with filing.form := some (form noSignature)}.rules]

def package : Package :=
  ⟨"married-names","Ehename, Begleitname und geschlechtsangepasste Namensführung (§§ 1355–1355b BGB)",cases⟩

end GermanLegalLean.BGB.MarriageNameCases
