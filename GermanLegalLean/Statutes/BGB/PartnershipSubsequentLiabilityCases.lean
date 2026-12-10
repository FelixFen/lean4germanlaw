import GermanLegalLean.Statutes.BGB.PartnershipSubsequentLiability
import GermanLegalLean.Statutes.BGB.PartnershipExitAccountingCases

namespace GermanLegalLean.BGB.PartnershipSubsequentLiabilityCases

open PartnershipSubsequentLiability
open PartnershipExitAccounting (AccountKey)
open PartnershipExitAccountingCases (account debt earlyDebt earlierExposure)
open PartnershipMemberExitCases (terminated excluded terminal)
open PartnershipMembershipTerminationCases (row)
open PartnershipMembershipTerminationCases.Fixtures
open PartnershipPartnerLiability (Matter Debt ClaimKey)
open PartnershipFormationAndSeat (Ref Registration)
open PerformanceBreach (Occurrence)
open MortgageEstablishmentAndScope (Money)
open Obligations (Datum)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def oldRegister : Registration :=
  ⟨ref,.society,"Registergericht Elbtal","GsR 15",event "Wirksame Eintragung der GbR" 125,
    .yes,.found 650,.yes,.unknown,.unknown⟩

def registeredAt : Occurrence := event "Erste wirksame Eintragung des Ausscheidens von Ada" 410
def informedAt : Occurrence := event "Dinah erlangt Kenntnis vom konkreten Ausscheiden" 385

def formerClaim (d : Debt := debt) : FormerClaimKey := ⟨account,d.key⟩

def ordinary (d : Debt := debt) : Assessment :=
  let claim := formerClaim d
  { claim := claim
    debt := d
    nature := .ordinary
    passage := .ordinary terminated ⟨earlierExposure d 330,330,.yes,.unknown⟩
      (.registered ⟨claim,oldRegister,registeredAt,.yes,.yes,.yes,.unknown⟩) (.continuingSociety account .yes)
    knowledge := .first ⟨claim,informedAt,.yes,.yes,.unknown⟩
    clock := .found ⟨claim,informedAt.name,385,610,620,.yes,
      [⟨claim,"Gerichtlich geprüfter Lauf der zugeordneten Verfahrenshemmung",.proceedings204,.yes⟩],.yes⟩
    due := .found ⟨claim,440,.yes⟩
    preservation := [⟨claim,.finalJudgment,event "Rechtskräftige Feststellung gerade gegen Ada" 570,.entire,.yes⟩]
    protectedHistory := .found ⟨claim,650,.yes⟩ }

def registerFirst : Assessment :=
  { ordinary with
    knowledge := .first ⟨formerClaim,event "Spätere sichere Kenntnis von Dinah" 470,.yes,.yes,.unknown⟩
    clock := .found ⟨formerClaim,registeredAt.name,410,630,630,.yes,[],.yes⟩ }

def noRegister : Assessment :=
  { ordinary with
    passage := .ordinary terminated ⟨earlierExposure debt 330,330,.yes,.unknown⟩
      (.absentThrough formerClaim 415 .yes) (.continuingSociety account .yes) }

def partialRegisterHistory : Assessment :=
  let path : Passage := .ordinary terminated ⟨earlierExposure debt 330,330,.yes,.unknown⟩
    (.absentThrough formerClaim 370 .yes) (.continuingSociety account .yes)
  { ordinary with passage := path }

def failureWithoutCourtAct : Assessment :=
  { ordinary with preservation := [] }

def partialAck : Preservation :=
  ⟨formerClaim,.writtenAcknowledgment,event "Schriftliches Teilanerkenntnis des ersten Leistungsabschnitts" 570,
    .amountPart "Anerkannter Teilabschnitt A" ⟨400,"EUR"⟩,.yes⟩

def amountReview (scope : String) (value : Nat) : Assessment :=
  { ordinary with
    preservation := [partialAck]
    requestedExtent := .amountPart scope ⟨value,"EUR"⟩
    monetaryBalance := .found ⟨formerClaim,650,⟨1000,"EUR"⟩,.yes⟩ }

def disputedAcknowledgment : Assessment :=
  {amountReview "Anerkannter Teilabschnitt A" 350 with
    preservation := [partialAck,{partialAck with correctEffectAgainstThisPersonForThisClaimAndExtent := .no}]}

def disputedAcknowledgmentBesideIndependentTitle : Assessment :=
  {disputedAcknowledgment with preservation := disputedAcknowledgment.preservation ++ ordinary.preservation}

def widerAffirmedAcknowledgment : Assessment :=
  let statement := {partialAck with extent := .entire}
  let contrary := {partialAck with
    extent := .amountPart "Anerkannter Teilabschnitt A" ⟨350,"EUR"⟩
    correctEffectAgainstThisPersonForThisClaimAndExtent := .no}
  {amountReview "Anerkannter Teilabschnitt A" 350 with preservation := [statement,contrary]}

def denialOfOnlyWiderExtent : Assessment :=
  let contrary := {partialAck with
    extent := .amountPart "Anerkannter Teilabschnitt A" ⟨500,"EUR"⟩
    correctEffectAgainstThisPersonForThisClaimAndExtent := .no}
  {amountReview "Anerkannter Teilabschnitt A" 350 with preservation := [partialAck,contrary]}

def disputedOccurrenceDespiteDifferentExtents : Assessment :=
  let contrary := {partialAck with
    extent := .amountPart "Anerkannter Teilabschnitt A" ⟨500,"EUR"⟩
    act.established := .no}
  {amountReview "Anerkannter Teilabschnitt A" 350 with preservation := [partialAck,contrary]}

def damageReview : Assessment :=
  let subject := earlyDebt 310
  let a := ordinary subject
  let breach : DamageCondition :=
    ⟨a.claim,event "Konkret kausale Verletzung der Wartungspflicht" 280,"vertragliche Hauptpflicht zur Wartung",.yes,.yes,.unknown⟩
  { a with nature := .damages breach }

def lateBreachReview : Assessment :=
  let breach : DamageCondition := ⟨damageReview.claim,event "Erst nach dem Ausscheiden festgestellter ursächlicher Verstoß" 390,
    "Spätere gesetzliche Handlungspflicht",.yes,.yes,.unknown⟩
  { damageReview with nature := .damages breach }

def official : Preservation :=
  ⟨formerClaim,.administrativeAct,event "Konkret erlassener Verwaltungsakt gegen die ausgeschiedene Person" 570,.entire,.yes⟩

def publicLiability : Assessment :=
  { ordinary with nature := .publicLaw, preservation := [official] }

def requestedEnforcement : Assessment :=
  { ordinary with preservation := [⟨formerClaim,.courtOrAuthorityEnforcementRequested,
      event "Fristgerecht beantragte Zwangsvollstreckung gegen Ada" 575,.entire,.yes⟩] }

def performedEnforcement : Assessment :=
  { ordinary with preservation := [⟨formerClaim,.courtOrAuthorityEnforcementPerformed,
      event "Fristgerecht vollzogene Vollstreckungsmaßnahme gegen Ada" 575,.entire,.yes⟩] }

def loneSuccessorLiability : Assessment :=
  let key : AccountKey := ⟨membership ada,terminal.ended.name,terminal.ended.atTime⟩
  let d := earlyDebt 159
  let claim : FormerClaimKey := ⟨key,d.key⟩
  let reg := event "Nachträgliche Eintragung des konkret geprüften letzten Austritts" 361
  let start := event "Kenntnis genau dieses vorletzten Ausscheidens" 350
  let scope : PartnershipChangesAndAssets.PenultimateExitReview :=
    ⟨ref,ada,terminal.ended.name,.continuingLiability,d.key.subject,.yes⟩
  { claim := claim
    debt := d
    passage := .ordinary excluded ⟨earlierExposure d 265,265,.yes,.unknown⟩
      (.registered ⟨claim,oldRegister,reg,.yes,.yes,.yes,.unknown⟩) (.soleSuccessor terminal scope bilal)
    knowledge := .first ⟨claim,start,.yes,.yes,.unknown⟩
    clock := .found ⟨claim,start.name,350,610,610,.yes,[],.yes⟩
    due := .found ⟨claim,438,.yes⟩
    preservation := [⟨claim,.enforceableSettlementOrRecord,event "Vollstreckbarer Vergleich mit Ada" 530,.entire,.yes⟩]
    nature := .ordinary }

namespace StatusChangeFixture

open PartnershipStatusChange (Procedure DatedAct Office Stage Marker NewEntry)
open PartnershipFormationAndSeat (Company Formation Ref)
open Std.Time (PlainDate)

def day (n : Std.Time.Day.Ordinal) : PlainDate := PlainDate.ofYearMonthDayClip 2026 12 n
def onDate (e : Occurrence) (n : Std.Time.Day.Ordinal) : DatedAct := ⟨e.name,e.atTime,day n,.yes⟩
def society : Ref := ⟨"GbR Fahrradwerkstatt im Registerwechsel","Vertrag PP47"⟩

def company : Company :=
  let form : Formation := ⟨society,event "Gesellschaftsvertrag PP47" 10,[ada,bilal],"Gemeinsame Werkstatt",9000,.yes,.yes,.yes⟩
  ⟨form,.found (some ⟨society,form.founded,.yes,.unknown,.yes,.no,.unknown⟩),.found none⟩

def registeredSociety : Registration :=
  ⟨society,.society,"Registergericht Fluss","GsR 47",event "Frühere wirksame GbR-Eintragung" 30,
    .yes,.found 119,.yes,.yes,.unknown⟩

def changeFile : PartnershipStatusChange.Matter :=
  ⟨company,⟨society,"Konkret zugeordnete Anmeldung PP47","Registergericht Fluss",50,
     .found (some (event "Eingang der Anmeldung beim Gesellschaftsregister" 50))⟩,
    registeredSociety,.civil,⟨.commercial,"Registergericht Hafen"⟩,.limitedCommercial,.yes,.yes,.unknown,.yes,.yes,.yes⟩

def stage (file : PartnershipStatusChange.Matter) (office : Office) (label : String) (atTime : Tick) : Stage :=
  ⟨file.key,office,event label atTime,.yes⟩

def completed : Procedure :=
  let file := changeFile
  let filed := stage file file.key.origin "Konkreter Statuswechselvermerk PP47" 65
  let mark : Marker := ⟨filed,.limitedCommercial,.found (onDate filed.act 11),.yes,.unknown⟩
  let entered : Registration := ⟨society,.commercial,"Registergericht Hafen","HRA 47",
    event "Wirksame tatsächliche KG-Eintragung" 120,.yes,.found 9000,.yes,.yes,.unknown⟩
  let target : NewEntry := ⟨file.key,entered,.limitedCommercial,.found (onDate entered.entered 12),
    .found (some ⟨file.key.origin,"GbR Fahrradwerkstatt im Registerwechsel",registeredSociety.number,.yes⟩),.yes,.unknown,.unknown⟩
  ⟨file,.found (some mark),
   .found (some ⟨stage file file.key.origin "Amtliche Aktenabgabe der konkreten Anmeldung" 76,filed.act.name,file.destination,.yes,.yes,.unknown⟩),
   .found (some target),.found none,.found none,.found none⟩

def legalRole : Occurrence := event "Tatsächliche Änderung von Ada zur Kommanditistin" 130

def personalRegistration : Stage :=
  stage changeFile changeFile.destination "Persönliche Handelsregistereintragung von Ada" 145

def personKey : PartnershipStatusChangeLiability.PersonKey := ⟨changeFile.key,ada⟩

def partner : PartnershipStatusChangeLiability.PartnerReview :=
  ⟨completed,⟨personKey,legalRole,.yes,.yes,.yes⟩,⟨personKey,personalRegistration,"HRA 47",.yes,.unknown,.unknown⟩⟩

def civilFile : Matter := {company := company, registration := .entered registeredSociety}

def statusDebt : Debt :=
  let c : ClaimKey := ⟨society,"Genau PP47 während des Rollenwechsels",creditor,"Gesamtforderung PP47"⟩
  ⟨c,⟨society,c.obligation,event "Wirksam begründete Schuld während der Publikationsphase" 138,
    .debtAgainstCompany creditor .yes,.yes,.yes,.yes,.yes⟩,.stillExists society 138 .yes⟩

def earlierLiability : PartnershipStatusChangeLiability.Debt :=
  ⟨⟨personKey,creditor,statusDebt.key.obligation⟩,statusDebt.created,.ordinary,.yes,.unknown,
    .limitedRoleNotYetOpposableUnderSection15Hgb .yes⟩

def actualRoleKey : AccountKey :=
  ⟨⟨society,ada,"Fortgeführte Mitgliedschaft aus PP47"⟩,legalRole.name,legalRole.atTime⟩

def claimKey : FormerClaimKey := ⟨actualRoleKey,statusDebt.key⟩

def statusBound : Assessment :=
  let knowledge := event "Gläubigerin kennt bereits den tatsächlichen, noch nicht eingetragenen Rollenwechsel" 136
  { claim := claimKey
    debt := statusDebt
    nature := .ordinary
    passage := .statusChange partner earlierLiability actualRoleKey.membership .yes
    knowledge := .first ⟨claimKey,knowledge,.yes,.yes,.unknown⟩
    clock := .found ⟨claimKey,knowledge.name,136,6200,6200,.yes,[],.yes⟩
    due := .found ⟨claimKey,550,.yes⟩
    preservation := [⟨claimKey,.writtenAcknowledgment,event "Konkretes Schriftanerkenntnis zum PP47-Teil P" 470,
      .amountPart "Genau PP47-Teil P" ⟨400,"EUR"⟩,.yes⟩]
    requestedExtent := .amountPart "Genau PP47-Teil P" ⟨400,"EUR"⟩
    monetaryBalance := .found ⟨claimKey,9000,⟨1000,"EUR"⟩,.yes⟩ }

end StatusChangeFixture

theorem the_first_verified_publicity_controls_the_actual_five_year_boundary :
    (ordinary.continues matter).established = true ∧
      (registerFirst.continues matter).established = true ∧
      (noRegister.continues matter).established = true ∧
      openGuard (partialRegisterHistory.continues matter) = true ∧
      openGuard ({ordinary with knowledge := .unknown}.continues matter) = true ∧
      ({ordinary with due := .found ⟨formerClaim,620,.yes⟩}.continues matter).established false = true ∧
      openGuard ({ordinary with clock := .unknown}.continues matter) = true := by decide +kernel

theorem actual_enforcement_or_qualified_determination_are_distinct_preservation_paths :
    (ordinary.continues matter).established = true ∧
      (requestedEnforcement.continues matter).established = true ∧
      (performedEnforcement.continues matter).established = true ∧
      (failureWithoutCourtAct.continues matter).established false = true ∧
      openGuard ({failureWithoutCourtAct with protectedHistory := .unknown}.continues matter) = true ∧
      ({ordinary with preservation := [{official with correctEffectAgainstThisPersonForThisClaimAndExtent := .no}]}.continues matter).established false = true ∧
      (publicLiability.continues matter).established = true ∧
      ({publicLiability with nature := .ordinary}.continues matter).established false = true := by decide +kernel

theorem written_acknowledgment_preserves_only_the_written_identified_extent :
    ((amountReview "Anerkannter Teilabschnitt A" 400).continues matter).established = true ∧
      ((amountReview "Anerkannter Teilabschnitt A" 300).continues matter).established = true ∧
      ((amountReview "Anerkannter Teilabschnitt A" 401).continues matter).established false = true ∧
      ((amountReview "Anderer Teilabschnitt" 400).continues matter).established false = true ∧
      ({ ordinary with preservation := [partialAck] }.continues matter).established false = true ∧
      openGuard ({amountReview "Anerkannter Teilabschnitt A" 400 with monetaryBalance := .unknown}.continues matter) = true := by decide +kernel

theorem conflicting_evidence_defeats_only_the_individual_preservation_act :
    (disputedAcknowledgment.continues matter).established = false ∧
      (disputedAcknowledgment.continues matter).gaps.any (·.evidence == Evidence.disputed) = true ∧
      (disputedAcknowledgmentBesideIndependentTitle.continues matter).established = true ∧
      (disputedAcknowledgmentBesideIndependentTitle.findings matter).any (fun outcome =>
        outcome.sources.contains acknowledgmentSource && outcome.guard.gaps.any (·.evidence == Evidence.disputed)) = true := by decide +kernel

theorem a_positive_broader_scope_cannot_cover_an_explicitly_disputed_subscope :
    (widerAffirmedAcknowledgment.continues matter).gaps.any (·.evidence == Evidence.disputed) = true ∧
      (widerAffirmedAcknowledgment.continues matter).established = false ∧
      (denialOfOnlyWiderExtent.continues matter).established = true ∧
      (disputedOccurrenceDespiteDifferentExtents.continues matter).gaps.any (·.evidence == Evidence.disputed) = true ∧
      (disputedOccurrenceDespiteDifferentExtents.continues matter).established = false := by decide +kernel

theorem actual_damage_and_the_penultimate_exit_remain_separate_routes :
    (damageReview.continues matter).established = true ∧
      (lateBreachReview.continues matter).established false = true ∧
      (loneSuccessorLiability.continues matter).established = true ∧
      (loneSuccessorLiability.findings matter).any (fun r =>
        r.sources.contains PartnershipChangesAndAssets.exitRulesSource && r.supported) = true := by decide +kernel

theorem real_status_change_applies_the_same_extent_preserving_rule_with_its_own_stichtag :
    let r := StatusChangeFixture.statusBound
    let m := StatusChangeFixture.civilFile
    (r.continues m).established = true ∧
      (r.debt.created.atTime < StatusChangeFixture.personalRegistration.act.atTime) ∧
      (StatusChangeFixture.legalRole.atTime < r.debt.created.atTime) ∧
      ({ r with requestedExtent := .amountPart "Genau PP47-Teil P" ⟨450,"EUR"⟩ }.continues m).established = false ∧
      ({ r with passage := .statusChange StatusChangeFixture.partner StatusChangeFixture.earlierLiability (membership ada) .yes }.continues m).established = false := by decide +kernel

def cases : List PackageCase := [
  row "AFTER-LIABILITY-FIRST-CREDITOR-KNOWLEDGE" "Die tatsächliche Kenntnis lag vor der wirksamen Eintragung. Die rechtlich geprüfte zusätzliche Verfahrenshemmung und die Rechtskraft des Urteils gegen Ada sind belegt."
    (ordinary.findings matter),
  row "AFTER-LIABILITY-FIRST-REGISTER-PUBLICITY" "Die bestätigte erste Registereintragung war früher als die Kenntnis der konkret betroffenen Gläubigerin."
    (registerFirst.findings matter),
  row "AFTER-LIABILITY-KNOWLEDGE-WITHOUT-ENTRY" "Die konkret zugeordnete Registergeschichte ist bis nach Kenntniserlangung vollständig als ohne einschlägigen Eintrag geprüft."
    (noRegister.findings matter),
  row "AFTER-LIABILITY-KNOWLEDGE-WITH-SHORTER-REGISTER-HISTORY" "Der erste bekannte Zeitpunkt der Kenntnis liegt nach dem Ende der vollständig geprüften Registerakte. Ein früherer Eintrag im verbleibenden Zwischenraum ist nicht geklärt."
    (partialRegisterHistory.findings matter),
  row "AFTER-LIABILITY-UNKNOWN-EARLIER-KNOWLEDGE" "Die wirksame spätere Eintragung ist nachgewiesen. Mögliche frühere Kenntnis der Gläubigerin bleibt offen."
    ({ordinary with knowledge := .unknown}.findings matter),
  row "AFTER-LIABILITY-DUE-ON-FIRST-EXCLUDED-DAY" "Fälligkeit ist genau am rechtlich bestimmten ersten ausgeschlossenen Zeitpunkt eingetreten."
    ({ordinary with due := .found ⟨formerClaim,620,.yes⟩}.findings matter),
  row "AFTER-LIABILITY-COMPLETE-HISTORY-WITHOUT-ANY-PROTECTIVE-ACT" "Nach Fristende sind sämtliche möglichen fristwahrenden Rechtsakte für denselben Anspruch vollständig als fehlend geprüft."
    (failureWithoutCourtAct.findings matter),
  row "AFTER-LIABILITY-OPEN-TITLE-HISTORY" "Der geprüfte Sachverhalt enthält eine bestätigte Schuld, aber keine vollständige Fristwahrungsakte."
    ({failureWithoutCourtAct with protectedHistory := .unknown}.findings matter),
  row "AFTER-LIABILITY-ENFORCEMENT-REQUEST" "Die Gläubigerin hat die konkret zugeordnete gerichtliche Zwangsvollstreckung gegen Ada vor der beurteilten Grenze wirksam beantragt."
    (requestedEnforcement.findings matter),
  row "AFTER-LIABILITY-ENFORCEMENT-PERFORMED" "Eine konkret zugeordnete amtliche Zwangsvollstreckungsmaßnahme gegen Ada ist vor der rechtlich beurteilten Grenze wirksam vollzogen worden."
    (performedEnforcement.findings matter),
  row "AFTER-LIABILITY-PUBLIC-ASSESSMENT" "Zur konkret öffentlich-rechtlichen Gesellschaftsschuld ist der gegen die ehemalige Gesellschafterin genau zugeordnete Verwaltungsakt fristgerecht erlassen."
    (publicLiability.findings matter),
  row "AFTER-LIABILITY-PUBLIC-ACT-ON-PRIVATE-DEBT" "Die zugrunde liegende Schuld ist als privatrechtlich festgestellt."
    ({publicLiability with nature := .ordinary}.findings matter),
  row "AFTER-LIABILITY-WRITTEN-EXACT-FOUR-HUNDRED" "Von der offenen Forderung über 1.000 Euro sind gerade die geltend gemachten 400 Euro schriftlich anerkannt."
    ((amountReview "Anerkannter Teilabschnitt A" 400).findings matter),
  row "AFTER-LIABILITY-ACKNOWLEDGMENT-DOES-NOT-EXTEND-TO-OTHER-PART" "Dieselbe Schrift bezieht sich auf einen anderen klar abgegrenzten Teil der 1.000 Euro Forderung. Sonstige fristwahrende Rechtsakte sind vollständig ausgeschlossen."
    ((amountReview "Anderer Teilabschnitt" 600).findings matter),
  row "AFTER-LIABILITY-CONTRADICTORY-ACKNOWLEDGMENT" "Schriftform und Wirkungsumfang desselben behaupteten Anerkenntnisses sind für denselben Ausschnitt positiv und negativ belegt."
    (disputedAcknowledgment.findings matter),
  row "AFTER-LIABILITY-CONTRADICTORY-ACKNOWLEDGMENT-AND-GENUINE-TITLE" "Ein eigenständiges rechtskräftiges Urteil weist den Anspruch aus. Die gegensätzlichen Belege zum gesonderten Anerkenntnis bleiben sichtbar."
    (disputedAcknowledgmentBesideIndependentTitle.findings matter),
  row "AFTER-LIABILITY-POSITIVE-ENTIRETY-BUT-EXPRESS-DENIAL-OF-CHECKED-SCOPE" "Dieselbe Schrift ist einmal positiv für die gesamte Forderung und einmal ausdrücklich negativ für die konkret beanspruchten 350 Euro eingeordnet."
    (widerAffirmedAcknowledgment.findings matter),
  row "AFTER-LIABILITY-NEGATIVE-WIDER-SCOPE-REMAINS-COMPATIBLE" "Positiv 400 Euro und eine negative Einordnung für den Gesamtumfang von 500 Euro derselben Schrift sind mit 350 belegten Euro vereinbar."
    (denialOfOnlyWiderExtent.findings matter),
  row "AFTER-LIABILITY-OCCURRENCE-DISPUTED-DESPITE-DIFFERENT-SCOPES" "Derselbe bezeichnete Vorgang ist als tatsächlich erfolgt und als tatsächlich ausgeblieben erfasst. Unterschiedliche Beträge werden dabei behauptet."
    (disputedOccurrenceDespiteDifferentExtents.findings matter),
  row "AFTER-LIABILITY-CAUSAL-BREACH-BEFORE-EXIT" "Die kausale Pflichtverletzung zum Schadensersatzanspruch ist vor dem konkret beurteilten Ausscheiden eingetreten."
    (damageReview.findings matter),
  row "AFTER-LIABILITY-CAUSAL-BREACH-AFTER-EXIT" "Die geprüfte konkrete kausale Pflichtverletzung liegt erst nach dem Ausscheiden."
    (lateBreachReview.findings matter),
  row "AFTER-LIABILITY-PENULTIMATE-MEMBER" "Ein einzelner Gesellschafter verbleibt nach bewiesenem Ausscheiden. Die genau bezeichnete persönliche Altlast des vorletzten Gesellschafters fällt unter die nachgewiesene §-712a-Verweisung."
    (loneSuccessorLiability.findings matter),
  row "AFTER-LIABILITY-STATUS-CHANGE-PARTIAL-ACKNOWLEDGMENT" "Die im Handelsregister eingetragene Kommanditistin ist mit derselben Mitgliedschaft gewechselt. Eine nach Rollenwechsel, aber vor persönlicher Eintragung entstandene Vorhaftung und ein schriftlich anerkanntes Teilstück von 400 Euro sind festgestellt."
    (StatusChangeFixture.statusBound.findings StatusChangeFixture.civilFile) 9000]

def package : Package := ⟨"partnership-subsequent-liability",
  "Nachhaftung beim Ausscheiden und entsprechend nach dem konkreten Statuswechsel",cases⟩

end GermanLegalLean.BGB.PartnershipSubsequentLiabilityCases
