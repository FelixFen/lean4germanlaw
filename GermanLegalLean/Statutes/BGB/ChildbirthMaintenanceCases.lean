import GermanLegalLean.Statutes.BGB.ChildbirthSpecialCases
import GermanLegalLean.Statutes.BGB.MaintenancePerformanceCases

namespace GermanLegalLean.BGB.ChildbirthMaintenanceCases

open ChildbirthMaintenance ChildbirthSpecialCases MaintenanceOutsideMarriage
open RelativeSupport (Review)
open MaintenancePerformance (DatedClaimEvent)
open MaintenancePerformanceCases (date)
open MaintenanceArrears (Hindrance RetrospectiveClaim)
open MaintenanceWaiverAndDeath (PartyDeath)
open Deadlines (Date)

private def parents : FamilyKey := ⟨"Kind K43","Pia","Hannes","Zugeordnete Familienakte B-43"⟩
private def mother (t : Tick) : Review := ⟨⟨"Unterhalt B-43","Pia","Hannes","Geburtsbezogener Anspruch Q-33"⟩,t,220,.yes⟩
private def father (t : Tick) : Review := {mother t with key.creditor := "Hannes",key.debtor := "Pia"}
private def dated (r : Review) (name : String) (t : Tick) (day : Date) : DatedClaimEvent := ⟨r.context,⟨name,t,.yes⟩,day,.yes⟩
private def family (r : Review) : FamilyScope := ⟨r.context,parents,.yes,.yes,.yes,.yes,.yes⟩
private def actualBirth (r : Review) := dated r "Das konkrete Geburtsereignis von Kind K43" 30 (date 2026 6 15)
private def normal (r : Review) (day : Date) : BirthContext := ⟨family r,.occurred (actualBirth r) .live .yes,day,.yes⟩
private def prelim (r : Review) (day : Date) : BirthContext := {normal r day with birth := .anticipated (date 2026 6 15) .yes}

private def causalIllness (r : Review) : WorkIncapacity :=
  ⟨r.context,parents,.pregnancyRelatedIllness,"Konkret zugerechnete, tatsächlich arbeitsunfähig machende Schwangerschaftserkrankung",.yes,.yes⟩
private def care (r : Review) (caregiver : String) : ChildCareReview :=
  ⟨r.context,parents,caregiver,dated r "Konkret bezeichneter tatsächlicher Beginn von Pflege und Erziehung" 40 (date 2026 7 3),.yes,.yes,.unknown⟩
private def equitable (r : Review) : EquityExtension :=
  ⟨r.context,parents,"Für genau diesen späteren Anspruchsteil ist weiterer Elternunterhalt rechtlich billig",.yes,.yes,.yes⟩
private def invoice (r : Review) : MedicalCost := ⟨r.context,parents,
  dated r "Konkrete belegte Aufwendung infolge Entbindung" r.claimedAt (date 2026 9 1),
  "Besondere konkret belegte Entbindungskosten",.childbirth,.yes,⟨r.context,18000,.yes⟩⟩

private def budget (r : Review) : AnalogousFinancialReview :=
  ⟨r.context,⟨r.context,80000,.yes⟩,⟨r.context,10000,.yes⟩,⟨r.context,63000,.yes⟩,.yes⟩
private def competitor (r : Review) : RelatedPriority :=
  ⟨r.context,"Rechtlich konkret beteiligte Großmutter","Geprüfte vorrangige beziehungsweise nachrangige Position zum selben Zahlungsanspruch",.yes⟩
private def retrospect (r : Review) : RetrospectiveClaim :=
  ⟨r.context,date 2026 7 20,.yes,dated r "Geburtsunterhalt wird konkret rückwirkend geltend gemacht" 110 (date 2026 10 1),.yes,.performance⟩
private def hindrance (r : Review) : Hindrance := ⟨r.context,"Rechtlich festgestellte Verhinderung H-9",
  date 2026 6 18,date 2026 8 22,.yes,.legal "Für den konkret geltend gemachten Unterhalt rechtlich maßgebliches Hindernis" .yes⟩
private def father'sDeath (r : Review) : ParentDeathReview := ⟨
  ⟨r.context,.debtor,"Hannes",dated r "Tatsächlicher Tod des Vaters" 85 (date 2026 9 10),.yes⟩,.yes⟩
private def mother'sDeath (r : Review) : ParentDeathReview := ⟨
  ⟨r.context,.debtor,"Pia",dated r "Tatsächlicher Tod der verpflichteten Mutter" 85 (date 2026 9 10),.yes⟩,.yes⟩

private def diedBeforeBirth (r : Review) : Father'sDeathBeforeBirth :=
  ⟨r.context,parents,"Hannes",dated r "Der genau zugeordnete Vater stirbt vor der Geburt" 18 (date 2026 4 30),.yes,.unknown,.unknown⟩
private def stillborn (r : Review) (day : Date) : BirthContext :=
  {normal r day with birth := .occurred (actualBirth r) .stillborn .yes}
private def miscarriage (r : Review) : BirthContext :=
  let loss := dated r "Die Fehlgeburt ist tatsächlich und rechtlich zugeordnet" 30 (date 2026 6 15)
  let analogue : MiscarriageApplication := ⟨r.context,.normalPeriod,"Individuell bestätigte sinngemäße Anwendung auf Geburtsunterhalt",date 2026 6 15,.yes⟩
  let outcome : BirthRecord := .miscarriage loss .yes (.found analogue)
  {normal r (date 2026 7 20) with birth := outcome}
private def missingAnalogy (r : Review) : BirthContext :=
  {miscarriage r with birth := .miscarriage (dated r "Tatsächlich zugeordnete Fehlgeburt" 30 (date 2026 6 15)) .yes .unknown}

private def funeralClaimant : Review := {mother 80 with key.creditor := "Freya"}
private def funeral (r : Review) : MaternalFuneralCosts :=
  ⟨⟨r.context,parents,"Pia",dated r "Die Mutter verstirbt aufgrund der konkret belegten Entbindung" 57 (date 2026 7 20),.delivery,.yes,.yes,.unknown,.found none⟩,
    ⟨r.context,"Pia","Bestattung B-811",⟨r.context,129800,.yes⟩,⟨r.context,60000,.yes⟩,.yes,.yes⟩,.yes⟩
private def sameCaretaker (r : Review) : ChildbirthGround := .fathersCare (care r "Hannes") .unknown .fromActualCare

private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def equalCents (expected actual : Nat) : Guard := .check s!"Der konkret belegte Geldbetrag ist genau {expected} Cent" (actual == expected)

set_option maxRecDepth 36000
set_option maxHeartbeats 150000000

theorem basic_birth_allowance_checks_the_real_interval_and_the_separate_causal_medical_cost :
    ((prelim (mother 20) (date 2026 5 4)).basicSupport (mother 20)).established ∧
    ((prelim (mother 20) (date 2026 5 3)).basicSupport (mother 20)).established false ∧
    ((normal (mother 65) (date 2026 8 10)).basicSupport (mother 65)).established ∧
    ((normal (mother 65) (date 2026 8 11)).basicSupport (mother 65)).established false ∧
    ((invoice (mother 80)).withAmount (normal (mother 80) (date 2026 9 1)) (mother 80) (equalCents 18000)).established ∧
    ({invoice (mother 80) with expenseActuallyDueToThisExactPregnancyOrDelivery := .no}.withAmount
      (normal (mother 80) (date 2026 9 1)) (mother 80) (equalCents 18000)).established false ∧
    ((budget (mother 80)).withAmount (.medical (invoice (mother 80))) (normal (mother 80) (date 2026 9 1)) (mother 80)
      (fun _ => .top)).established false := by decide +kernel

theorem extended_support_starts_at_four_months_and_uses_a_separate_equity_review_after_three_years :
    ((causalIllness (mother 10)).support (prelim (mother 10) (date 2026 2 15)) (mother 10) .unknown).established ∧
    ((causalIllness (mother 10)).support (prelim (mother 10) (date 2026 2 14)) (mother 10) .unknown).established false ∧
    ((care (mother 145) "Pia").mothersCareSupport (normal (mother 145) (date 2029 6 15)) (mother 145) .unknown).established ∧
    openGuard ((care (mother 145) "Pia").mothersCareSupport (normal (mother 145) (date 2029 6 16)) (mother 145) .unknown) ∧
    ((care (mother 145) "Pia").mothersCareSupport (normal (mother 145) (date 2029 6 16)) (mother 145) (.found (equitable (mother 145)))).established ∧
    openGuard ((care (mother 145) "Pia").mothersCareSupport (normal (mother 145) (date 2029 6 16)) (mother 145)
      (.found {equitable (mother 145) with existingCareOptionsConsidered := .unknown})) := by decide +kernel

theorem father_care_is_directional_and_the_two_early_readings_disagree :
    ((care (father 50) "Hannes").fathersCareSupport (normal (father 50) (date 2026 7 8)) (father 50) .unknown .fromActualCare).established ∧
    ((care (father 50) "Hannes").fathersCareSupport (normal (father 50) (date 2026 7 8)) (father 50) .unknown .afterMothersEightWeekPeriod).established false ∧
    openGuard ((care (father 50) "Hannes").fathersCareSupport (normal (father 50) (date 2026 7 8)) (father 50) .unknown .unresolved) ∧
    ((care (father 70) "Hannes").fathersCareSupport (normal (father 70) (date 2026 8 12)) (father 70) .unknown .unresolved).established ∧
    ((care (mother 70) "Hannes").fathersCareSupport (normal (mother 70) (date 2026 8 12)) (mother 70) .unknown .fromActualCare).established false := by decide +kernel

theorem financial_priority_retroactive_hindrance_and_death_rules_attach_to_the_established_parent_roles :
    ((budget (mother 55)).withAmount .basic (normal (mother 55) (date 2026 7 20)) (mother 55) (equalCents 63000)).established ∧
    ((competitor (mother 55)).prioritizesOtherParent .basic (normal (mother 55) (date 2026 7 20)) (mother 55)).established ∧
    (ChildbirthGround.withPastException .basic (normal (mother 55) (date 2026 7 20)) (mother 55) (retrospect (mother 55))
      (.prevented (hindrance (mother 55)))).established ∧
    ((father'sDeath (mother 55)).doesNotExtinguish .basic (normal (mother 55) (date 2026 7 20)) (mother 55)).established ∧
    ((mother'sDeath (father 70)).doesNotExtinguish (sameCaretaker (father 70)) (normal (father 70) (date 2026 8 12)) (father 70)).established ∧
    openGuard ({father'sDeath (mother 55) with theDeath.death.event.name := (actualBirth (mother 55)).event.name}.doesNotExtinguish
      .basic (normal (mother 55) (date 2026 7 20)) (mother 55)) ∧
    ((mother'sDeath (mother 55)).doesNotExtinguish .basic (normal (mother 55) (date 2026 7 20)) (mother 55)).established false := by decide +kernel

theorem maternal_funeral_debt_is_limited_to_the_individually_unrecoverable_cost :
    ((funeral funeralClaimant).withDebt (normal funeralClaimant (date 2026 7 24)) funeralClaimant (equalCents 69800)).established ∧
    ({funeral funeralClaimant with death.deathActuallyCausedByThisPregnancyOrDelivery := .no}.withDebt
      (normal funeralClaimant (date 2026 7 24)) funeralClaimant (equalCents 69800)).established false ∧
    ({funeral funeralClaimant with costs.recoverableFromHeir.cents := 129800}.withDebt
      (normal funeralClaimant (date 2026 7 24)) funeralClaimant (equalCents 69800)).established false ∧
    openGuard ({funeral funeralClaimant with death.actual.event.name := (actualBirth funeralClaimant).event.name}.withDebt
      (normal funeralClaimant (date 2026 7 24)) funeralClaimant (equalCents 69800)) ∧
    ({funeral funeralClaimant with death.actual := actualBirth funeralClaimant}.withDebt
      (normal funeralClaimant (date 2026 7 24)) funeralClaimant (equalCents 69800)).established := by decide +kernel

theorem the_unusual_birth_outcomes_preserve_only_specifically_qualified_rights :
    ((diedBeforeBirth (mother 55)).withClaim (.childbirth .basic) (normal (mother 55) (date 2026 7 20)) (mother 55)).established ∧
    ({diedBeforeBirth (mother 55) with death := dated (mother 55) "Tod des Vaters nach Geburt" 36 (date 2026 6 18)}.withClaim
      (.childbirth .basic) (normal (mother 55) (date 2026 7 20)) (mother 55)).established false ∧
    (ChildbirthSpecialCases.BirthContext.stillbornClaim (stillborn (mother 55) (date 2026 7 20)) (.childbirth .basic) (mother 55)).established ∧
    (ChildbirthSpecialCases.BirthContext.stillbornClaim (stillborn funeralClaimant (date 2026 7 24))
      (.maternalFuneral (funeral funeralClaimant)) funeralClaimant).established ∧
    (ChildbirthSpecialCases.BirthContext.stillbornClaim (stillborn (father 70) (date 2026 8 12))
      (.childbirth (sameCaretaker (father 70))) (father 70)).established false ∧
    (ChildbirthSpecialCases.BirthContext.miscarriageClaim (miscarriage (mother 55)) (.childbirth .basic) (mother 55)).established ∧
    openGuard (ChildbirthSpecialCases.BirthContext.miscarriageClaim (missingAnalogy (mother 55)) (.childbirth .basic) (mother 55)) := by decide +kernel

private def result (id label : String) (ids : List String) (g : Guard) : Branch String := ⟨id,ids,"Gesetzlicher Geburtsunterhalt",label,g,none⟩
private def makeCase (id label : String) (findings : List (Branch String)) : PackageCase := ⟨id,label,findings,some 220,[],[]⟩

def cases : List PackageCase := [
  makeCase "1615L-GEBURT-KOSTEN-UND-GESUNDHEIT" "Die Geburt am 15. Juni ist tatsächlich belegt oder wird in vorgeburtlichen Varianten zu diesem Datum erwartet. Schwangerschaftsbedingte Arbeitsunfähigkeit und eigenständige Entbindungskosten werden gesondert ermittelt." [
    result "erster-tag" "Der 4. Mai liegt an der frühesten Grenze von sechs Wochen vor dem belegten erwarteten Geburtstermin"
      [basicSource] ((prelim (mother 20) (date 2026 5 4)).basicSupport (mother 20)),
    result "tag-nach-grundzeit" "Der 11. August liegt für die am 15. Juni erfolgte Geburt noch in dem beschriebenen Achtwochenabschnitt"
      [basicSource] ((normal (mother 65) (date 2026 8 11)).basicSupport (mother 65)),
    result "entbindungskosten" "Die eigenständig belegten ursächlichen Entbindungskosten von 180 EUR liegen außerhalb der Grundzeit"
      [medicalCostSource] ((invoice (mother 80)).withAmount (normal (mother 80) (date 2026 9 1)) (mother 80) (equalCents 18000)),
    result "arbeitsunfaehigkeit" "Die konkret festgestellte schwangerschaftsbedingte Erkrankung trägt Unterhalt außerhalb der Grundzeit"
      [healthSource] ((causalIllness (mother 10)).support (prelim (mother 10) (date 2026 2 15)) (mother 10) .unknown),
    result "viermonatsbeginn" "In der konkret geprüften Schwangerschaft liegt der 15. Februar gerade an der Viermonatsgrenze"
      [earliestSource] ((causalIllness (mother 10)).support (prelim (mother 10) (date 2026 2 15)) (mother 10) .unknown),
    result "zu-frueh" "Der erweiterte Anspruch wegen dieser Arbeitsunfähigkeit beginnt schon am 14. Februar"
      [earliestSource] ((causalIllness (mother 10)).support (prelim (mother 10) (date 2026 2 14)) (mother 10) .unknown)],
  makeCase "1615L-BETREUUNG-UND-BILLIGKEIT" "Die tatsächlich ermittelte Betreuung kann eine Erwerbstätigkeit weiterhin unzumutbar machen. Für denselben Anspruch muss nach Ende der gesetzlichen Grunddauer die konkrete Billigkeitsverlängerung belegt sein." [
    result "betreuungsunterhalt" "Die Mutter betreut dieses Kind und kann deshalb im rechtlich geprüften Zeitraum keiner Erwerbstätigkeit nachgehen"
      [careSource] ((care (mother 145) "Pia").mothersCareSupport (normal (mother 145) (date 2029 6 15)) (mother 145) .unknown),
    result "dreijahresgrenze" "Der Anspruch im konkret geprüften Betreuungsfall reicht ohne Billigkeitsprüfung bis zur zugeordneten Grenze von drei Jahren"
      [minimumYearsSource] ((care (mother 145) "Pia").mothersCareSupport (normal (mother 145) (date 2029 6 15)) (mother 145) .unknown),
    result "billigkeitsverlaengerung" "Die konkrete Billigkeitsabwägung trägt den Unterhalt für den beurteilten späteren Betreuungstag"
      [equitySource,interestsSource,careOptionsSource] ((care (mother 145) "Pia").mothersCareSupport (normal (mother 145) (date 2029 6 16)) (mother 145)
        (.found (equitable (mother 145)))),
    result "offene-betreuungsoptionen" "Bei ungeprüften konkreten Betreuungsmöglichkeiten ist die spätere Billigkeitsverlängerung für diesen Tag geklärt"
      [equitySource,careOptionsSource] ((care (mother 145) "Pia").mothersCareSupport (normal (mother 145) (date 2029 6 16)) (mother 145)
        (.found {equitable (mother 145) with existingCareOptionsConsidered := .unknown}))],
  makeCase "1615L-ELTERNROLLEN-UND-ANALOGIE" "Nach Bestimmung von Bedarf und Leistungsfähigkeit werden der Vorrang anderer Elternteile, die Rückwirkung und ein späterer Todesfall geprüft. Für den früh betreuenden Vater werden zwei benannte zeitliche Lesarten verglichen." [
    result "bedarf-verwandtenrecht" "Die entsprechend geprüften Bedarfs- und Leistungsfähigkeitskriterien ergeben 630 EUR für den konkret ausgewiesenen Geburtsunterhaltsanspruch"
      [analogousRulesSource] ((budget (mother 55)).withAmount .basic (normal (mother 55) (date 2026 7 20)) (mother 55) (equalCents 63000)),
    result "vorrang-vater" "Die konkret gebundene Verpflichtung des Vaters geht dem belegten Verwandtenunterhalt seiner Anspruchsgegnerin vor"
      [prioritySource] ((competitor (mother 55)).prioritizesOtherParent .basic (normal (mother 55) (date 2026 7 20)) (mother 55)),
    result "besondere-rueckwirkung" "Das konkret beurteilte rechtliche Hindernis eröffnet den Geburtsunterhalt für die Vergangenheit nach der entsprechenden Verweisung"
      [arrearsSource] (ChildbirthGround.withPastException .basic (normal (mother 55) (date 2026 7 20)) (mother 55) (retrospect (mother 55))
        (.prevented (hindrance (mother 55)))),
    result "mutter-anspruch-trotz-tod" "Der zuvor bestehende konkret bezeichnete Anspruch der Mutter erlischt mit dem Tod des Vaters nicht"
      [preservesSource] ((father'sDeath (mother 55)).doesNotExtinguish .basic (normal (mother 55) (date 2026 7 20)) (mother 55)),
    result "fortbestand-streitige-zeitmarke" "Der Fortbestand ist bei widersprüchlich datierter gemeinsamer Kennung von Geburt und Tod abschließend festgestellt"
      [preservesSource] ({father'sDeath (mother 55) with theDeath.death.event.name := (actualBirth (mother 55)).event.name}.doesNotExtinguish
        .basic (normal (mother 55) (date 2026 7 20)) (mother 55)),
    result "fruehe-betreuung-a" "Bei der Lesart ab tatsächlicher Betreuung trägt § 1615l Abs. 4 Unterhalt des Vaters im konkret frühen Zeitfenster"
      [fatherCareSource] ((care (father 50) "Hannes").fathersCareSupport (normal (father 50) (date 2026 7 8)) (father 50) .unknown .fromActualCare),
    result "fruehe-betreuung-b" "Bei der Lesart mit Achtwochenanfang trägt der väterliche Anspruch in genau diesem Zeitfenster schon"
      [fatherCareSource] ((care (father 50) "Hannes").fathersCareSupport (normal (father 50) (date 2026 7 8)) (father 50) .unknown .afterMothersEightWeekPeriod),
    result "fortbestand-vater" "Bei entsprechender Anwendung des Absatzes 3 erlischt der im Betreuungssachverhalt bereits bestehende väterliche Anspruch mit dem Tod der verpflichteten Mutter nicht"
      [fatherReferencesSource] ((mother'sDeath (father 70)).doesNotExtinguish (sameCaretaker (father 70))
        (normal (father 70) (date 2026 8 12)) (father 70))],
  makeCase "1615M-BEERDIGUNG-KONKRETER-AUSFALL" "Der Tod der Mutter beruht nach der rechtlichen Prüfung auf der konkret beurteilten Entbindung. Freya kann die Kosten geltend machen, von denen nur ein Teil beim Erben erlangt werden kann." [
    result "ursache" "Die tatsächliche Entbindung verursachte den rechtlich zugeordneten Tod der Mutter"
      [maternalDeathSource] ((funeral funeralClaimant).death.qualifies (normal funeralClaimant (date 2026 7 24)) funeralClaimant),
    result "bestattung-ausfall" "Von den konkret zugeordneten 1.298 EUR trägt der Vater 698 EUR, nachdem 600 EUR vom Erben erlangt werden können"
      [funeralGapSource] ((funeral funeralClaimant).withDebt (normal funeralClaimant (date 2026 7 24)) funeralClaimant (equalCents 69800)),
    result "kein-ausfall" "Der Vater schuldet aus dem geprüften Grund einen positiven Bestattungsbetrag, obwohl alle erfassten Kosten vom Erben zu erlangen sind"
      [funeralGapSource] ({funeral funeralClaimant with costs.recoverableFromHeir.cents := 129800}.withDebt
        (normal funeralClaimant (date 2026 7 24)) funeralClaimant (equalCents 69800))],
  makeCase "1615N-BESONDERE-GEBURTSAUSGAENGE" "Die betroffene Familie prüft Tod des Vaters vor der Geburt, Totgeburt und konkret rechtlich zugeordnete Fehlgeburt. In jeder Variante bleiben die sonstigen Voraussetzungen der gewählten Leistung einschlägig." [
    result "tod-vor-geburt" "Der vor der Geburt tatsächliche Tod des Vaters hindert die hier konkret bestätigte Geburtsunterhaltspflicht nicht"
      [earlierDeathSource] ((diedBeforeBirth (mother 55)).withClaim (.childbirth .basic) (normal (mother 55) (date 2026 7 20)) (mother 55)),
    result "totgeburt" "Trotz der konkret belegten Totgeburt bleibt der konkret geprüfte Geburtsunterhalt nach diesem Weg möglich"
      [stillbirthSource] (ChildbirthSpecialCases.BirthContext.stillbornClaim (stillborn (mother 55) (date 2026 7 20)) (.childbirth .basic) (mother 55)),
    result "bestattung-nach-totgeburt" "Auch nach belegter Totgeburt bleibt der konkret belegte Anspruch wegen der Bestattungskosten der Mutter möglich"
      [stillbirthSource] (ChildbirthSpecialCases.BirthContext.stillbornClaim (stillborn funeralClaimant (date 2026 7 24))
        (.maternalFuneral (funeral funeralClaimant)) funeralClaimant),
    result "fehlgeburt-beurteilt" "Der Geburtsunterhalt ist für diese konkret rechtlich zugeordnete Fehlgeburt sinngemäß eröffnet"
      [miscarriageSource] (ChildbirthSpecialCases.BirthContext.miscarriageClaim (miscarriage (mother 55)) (.childbirth .basic) (mother 55)),
    result "fehlgeburt-analogie-offen" "Die sinngemäße konkrete Anwendung ist trotz ungeklärter Rechtszuordnung in diesem Fehlgeburtsfall bestimmt"
      [miscarriageSource] (ChildbirthSpecialCases.BirthContext.miscarriageClaim (missingAnalogy (mother 55)) (.childbirth .basic) (mother 55))]]

def package : Package := ⟨"childbirth-maintenance-and-special-claims","Geburtsunterhalt, Bestattungskosten und besondere Geburtsausgänge",cases⟩

end GermanLegalLean.BGB.ChildbirthMaintenanceCases
