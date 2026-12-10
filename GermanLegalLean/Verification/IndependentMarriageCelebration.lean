import GermanLegalLean.Statutes.BGB.MarriageCelebration

namespace GermanLegalLean.BGB.IndependentMarriageCelebration

open Std.Time
open Deadlines (Date)
open MarriageImpediments (Case Key)
open MarriageCelebration

set_option maxHeartbeats 14000000
set_option maxRecDepth 12000

private def d (y : Year.Offset) (m : Month.Ordinal) (n : Day.Ordinal) : Date :=
  PlainDate.ofYearMonthDayClip y m n

private def concerning : Case := ⟨⟨"Eheschließung E-63","Nesrin","Leon"⟩,130,500,.yes,.yes⟩
private def openQuestion (g : Guard) : Bool := !g.established && !g.established false
private def held (rows : List (Branch String)) (id : String) (positive : Bool := true) : Bool :=
  rows.any (fun f => f.id == id && f.guard.established positive)
private def unresolved (rows : List (Branch String)) (id : String) : Bool :=
  rows.any (fun f => f.id == id && openQuestion f.guard)

private def registrar : Officer := ⟨concerning.key,"Kim",.registrar .yes⟩
private def registration : RegistryEntry :=
  ⟨concerning.key,registrar.person,"Eintrag R63",143,.yes⟩
private def publicOfficer : Officer := {registrar with status := .apparentRegistrar .yes .yes registration}
private def statement (person : String) (when : Tick) : Consent :=
  ⟨concerning.key,person,"Trauvorgang T41",registrar.person,when,.yes,.yes,.yes,.yes,.no,.no⟩
private def consent : Declarations :=
  ⟨concerning.key,"Trauvorgang T41",statement concerning.key.first 128,statement concerning.key.second 130⟩
private def ceremony : Solemnization := ⟨concerning.key,consent.ceremony,registrar.person,127,129,131,.yes,.yes,.yes⟩
private def witnesses : Witnesses := ⟨concerning.key,consent.ceremony,["Iman","Eva"],.yes,.yes⟩

theorem ordinary_and_apparent_officers_are_linked_to_the_declarations_and_the_specific_entry :
    let wrongActor := {publicOfficer with
      status := .apparentRegistrar .yes .yes {registration with recorder := "Andere eintragende Person"}}
    let wrongRecord := {publicOfficer with
      status := .apparentRegistrar .yes .yes {registration with marriage := {concerning.key with marriage := "Ehe Z99"}}}
    let beforeRecord := {concerning with asOf := 142}
    (ordinaryForm concerning registrar consent).established &&
    (ordinaryForm concerning publicOfficer consent).established &&
    (ordinaryForm concerning wrongActor consent).established false &&
    (ordinaryForm concerning wrongRecord consent).established false &&
    (ordinaryForm beforeRecord publicOfficer consent).established false &&
    (ordinaryForm concerning {registrar with status := .registrar .no} consent).established false &&
    (ordinaryForm concerning registrar {consent with second.receivedBy := "Eine andere Amtsperson"}).established false :=
  by decide

theorem each_declaration_is_personal_and_contemporaneous_with_joint_presence_without_a_condition_or_term :
    let viaAgent := {consent with first.personallyDeclared := .no}
    let absentOther := {consent with second.bothPartiesPresentThen := .no}
    let conditional := {consent with first.containsCondition := .yes}
    let deferred := {consent with second.containsTimeDesignation := .yes}
    let disputed := {consent with second.containsCondition := .disputed}
    (consent.personalAndSimultaneous concerning).established &&
    (ordinaryForm concerning registrar consent).established &&
    (ordinaryForm concerning registrar viaAgent).established false &&
    (ordinaryForm concerning registrar absentOther).established false &&
    (ordinaryForm concerning registrar conditional).established false &&
    (ordinaryForm concerning registrar deferred).established false &&
    openQuestion (ordinaryForm concerning registrar disputed) :=
  by decide

theorem the_two_barriers_to_cooperation_are_assessed_independently_even_before_the_planned_wedding :
    let planned := {concerning with asOf := 122}
    let base : CooperationReview := ⟨concerning.key,registrar.person,115,.yes,.yes,.no,.noSuchGround⟩
    let issue := "1310-registrar-may-not-refuse-cooperation"
    let evident := "1310-registrar-must-refuse-plain-annulment-ground"
    let foreign := "1310-registrar-must-refuse-under-egbgb"
    let unacceptable := {base with plainlyVoidableUnderSection1314Paragraph2 := .yes,foreignAge := .unknown}
    let young := {base with plainlyVoidableUnderSection1314Paragraph2 := .unknown,foreignAge := .annulmentInConsideration}
    held (cooperationRules planned base) issue &&
    held (cooperationRules planned unacceptable) evident &&
    held (cooperationRules planned unacceptable) issue false &&
    held (cooperationRules planned young) foreign &&
    held (cooperationRules planned young) issue false &&
    unresolved (cooperationRules planned {base with foreignAge := .unknown}) issue &&
    held (cooperationRules planned {base with competentForThisWedding := .no}) issue false :=
  by decide

private def act (kind : RecognitionKind) : OfficialRecognition :=
  ⟨concerning.key,registrar.person,"Amtshandlung A73",⟨160,d 2020 2 29⟩,.yes,.yes,kind⟩
private def cohabits (time : Tick) (date : Date)
    (ending : EndOfLivingTogether := .otherOrOngoing) : Cohabitation :=
  ⟨concerning.key,"Amtshandlung A73",⟨153,d 2020 2 20⟩,⟨time,date⟩,ending,.yes,.yes⟩
private def deemed := "1310-marriage-deemed-concluded-after-required-cohabitation"

theorem the_three_official_acts_and_both_cohabitation_thresholds_are_governed_by_this_marriage :
    let marriageEntry := act (.marriageRegister .yes)
    let childsEntry := act (.commonChildBirthRegister "Ruth" .yes .yes .yes)
    let officialStatement := act (.familyLawDeclaration "Namensführung N93" "Bescheinigung B54" .yes .yes .yes)
    let noLawfulCertificate := act (.familyLawDeclaration "Namensführung N93" "Bescheinigung B54" .yes .yes .no)
    let ten := cohabits 350 (d 2030 3 1)
    let beforeTen := cohabits 349 (d 2030 2 28)
    let fiveAtDeath := cohabits 270 (d 2025 3 1) (.death concerning.key.first .yes)
    let beforeFive := cohabits 269 (d 2025 2 28) (.death concerning.key.first .yes)
    held (healingRules concerning consent marriageEntry ten) deemed &&
    held (healingRules concerning consent childsEntry ten) deemed &&
    held (healingRules concerning consent officialStatement ten) deemed &&
    held (healingRules concerning consent noLawfulCertificate ten) deemed false &&
    held (healingRules concerning consent marriageEntry beforeTen) deemed false &&
    held (healingRules concerning consent marriageEntry fiveAtDeath) deemed &&
    held (healingRules concerning consent marriageEntry beforeFive) deemed false &&
    held (healingRules concerning {consent with second.declaredActualIntentToMarryTheOther := .no} marriageEntry ten)
      deemed false :=
  by decide

theorem ceremony_checks_asking_answering_and_pronouncement_and_the_witness_path_is_optional :
    let witnessFinding := "1312-witnesses-present-at-both-parties-request"
    let anyOfficer := ceremonyRules concerning registrar consent ceremony
    (ceremony.followsStatutoryProcedure concerning registrar consent).established &&
    (({ceremony with firstAskedAt := 129}).followsStatutoryProcedure concerning registrar consent).established false &&
    (({ceremony with pronouncedAt := 129}).followsStatutoryProcedure concerning registrar consent).established false &&
    held (anyOfficer witnesses) witnessFinding &&
    held (anyOfficer {witnesses with persons := ["Iman","Eva","Pierre"]}) witnessFinding false &&
    held (anyOfficer {witnesses with persons := ["Iman"],bothPartiesWishedWitnesses := .no}) witnessFinding false &&
    held (anyOfficer {witnesses with persons := []}) witnessFinding false &&
    (ordinaryForm concerning registrar consent).established :=
  by decide

theorem the_officiating_registrar_cannot_be_the_only_additional_witness :
    let w := {witnesses with persons := [registrar.person]}
    held (ceremonyRules concerning registrar consent ceremony w)
      "1312-witnesses-present-at-both-parties-request" false :=
  by decide

theorem the_ceremony_requires_the_answers_before_the_particular_registrar :
    let noAnswerBeforeOfficer := {consent with first.givenBeforeNamedRecipient := .no}
    (ordinaryForm concerning registrar noAnswerBeforeOfficer).established false &&
    (ceremony.followsStatutoryProcedure concerning registrar noAnswerBeforeOfficer).established false :=
  by decide

theorem contradictory_calendars_leave_the_cohabitation_period_unresolved :
    let official := act (.marriageRegister .yes)
    let sameInstant := cohabits official.completed.time (d 2030 3 1)
    let sameDate := cohabits official.completed.time official.completed.date
    let reversed := {cohabits 350 (d 2030 3 1) with began := ⟨153,d 2021 1 2⟩}
    let sameDayEarlierStart := {cohabits 350 (d 2030 3 1) with began := ⟨153,official.completed.date⟩}
    sameInstant.through.time == official.completed.time &&
    unresolved (healingRules concerning consent official sameInstant) deemed &&
    unresolved (healingRules concerning consent official reversed) deemed &&
    held (healingRules concerning consent official sameDate) deemed false &&
    held (healingRules concerning consent official sameDayEarlierStart) deemed :=
  by decide

#print axioms ordinary_and_apparent_officers_are_linked_to_the_declarations_and_the_specific_entry
#print axioms each_declaration_is_personal_and_contemporaneous_with_joint_presence_without_a_condition_or_term
#print axioms the_two_barriers_to_cooperation_are_assessed_independently_even_before_the_planned_wedding
#print axioms the_three_official_acts_and_both_cohabitation_thresholds_are_governed_by_this_marriage
#print axioms ceremony_checks_asking_answering_and_pronouncement_and_the_witness_path_is_optional
#print axioms the_officiating_registrar_cannot_be_the_only_additional_witness
#print axioms the_ceremony_requires_the_answers_before_the_particular_registrar
#print axioms contradictory_calendars_leave_the_cohabitation_period_unresolved

end GermanLegalLean.BGB.IndependentMarriageCelebration
