import GermanLegalLean.Statutes.BGB.AccruedGainsAccounting

namespace GermanLegalLean.BGB.AccruedGainsAccountingCases

open FamilySupport MaritalPropertyAdministration AccruedGainsValuation AccruedGainsAccounting
open MarriageImpediments (Key)

private def coupleKey : Key := ⟨"Ehe L18","Esther Merz","Ali Rahman"⟩
private def marriage : Couple := ⟨coupleKey,130,500,.yes,.yes,.no⟩
private def regime : Regime := ⟨marriage,100,130,.noEffectiveDifferentAgreement .yes⟩
private def ending : EndOfRegime := ⟨coupleKey,"Güterstandsende V6",.known 420,.yes⟩
private def scope : Scope := ⟨coupleKey,coupleKey.first,"Vergleichseuro"⟩
private def schedule : Schedule := ⟨scope,regime,ending,100,.yes,.termination .yes⟩

private def money (atTime value : Nat) : Amount := ⟨atTime,scope.comparisonUnit,some value,.yes⟩
private def asset (id : String) (atTime value : Nat) : Position :=
  ⟨scope,id,.asset (.ordinary (money atTime value)),.yes⟩
private def debt (id : String) (atTime value : Nat) : Position :=
  ⟨scope,id,.debt (money atTime value),.yes⟩
private def openBook : Ledger := ⟨scope,"Bestand A",[
  asset "Konto bei Zustandsbeginn" 100 650,debt "Ratenrestschuld A" 100 1100],.yes⟩
private def endBook : Ledger := ⟨scope,"Bestand E",[
  asset "Guthaben am Endstichtag" 420 400,debt "Ratenrestschuld E" 420 600],.yes⟩
private def noAdditions : GainFile := ⟨schedule,openBook,[],.yes,endBook,[],.yes,none⟩

private def acquisition : PrivilegedAcquisition := ⟨scope,"Erwerb A70",160,.onDeath,.yes,.yes,[
  ⟨asset "Geerbtes Kapital" 160 900,.no⟩,
  ⟨debt "Übernommene Schuld" 160 300,.no⟩,
  ⟨asset "Zurechenbare Einkünfte" 160 250,.yes⟩],.yes⟩

private def earnedClosing : Ledger := ⟨scope,"Endbestand E2",[
  asset "Guthaben und Anlage" 420 1200,debt "Darlehen E2" 420 200],.yes⟩
private def acquiredCase : GainFile := {noAdditions with acquire := [acquisition],closing := earnedClosing}
private def acquiredAt (t : Tick) : PrivilegedAcquisition := {acquisition with
  acquiredAt := t
  parts := [⟨asset "Zugeordneter Erwerb zum späteren Zeitpunkt" t 900,.no⟩]}

private def age : TenYearsReview := ⟨scope,ending.docket,420,220,.yes⟩
private def giftConduct : LossConduct := ⟨.yes,.no,.no,.no,.no,.no,.no⟩
private def wasteConduct : LossConduct := ⟨.no,.unknown,.unknown,.yes,.no,.unknown,.no⟩
private def intentConduct : LossConduct := ⟨.no,.unknown,.unknown,.no,.yes,.unknown,.unknown⟩
private def lossAt (id : String) (t n : Nat) (c : LossConduct) : LossReview :=
  ⟨scope,id,t,t,.yes,c,money t n,.yes,some age⟩
private def gift := lossAt "Zuwendung X" 221 150 giftConduct
private def waste := lossAt "Verschwendung Y" 300 80 wasteConduct
private def intended := lossAt "Benachteiligung Z" 390 50 intentConduct

private def disclosure : SeparationDisclosure :=
  ⟨scope,"Trennungsbestand T43",345,.known 450,some 900,.yes,.yes⟩

private def farmReview : FarmReview :=
  ⟨scope,"Hof am Habichtsgarten","Zugewinnausgleich F70",.yes,.unknown,.unknown,.yes,
    .byDescendant "Paula Merz" .yes .no .yes⟩
private def farm (review : FarmReview) (atTime ordinary derivedYield : Nat) : Position :=
  ⟨scope,review.enterprise,
    .asset (.enterprise review (money atTime ordinary) ⟨money atTime derivedYield,"Obst- und Waldbetrieb",.yes⟩),.yes⟩

private def withFarm (f : FarmReview) : GainFile := {noAdditions with
  opening := ⟨scope,"Hof im Anfangsbestand",[farm f 100 1000 500],.yes⟩
  closing := ⟨scope,"Hof im Endbestand",[farm f 420 1700 600],.yes⟩}

private def atDivorcePending : GainFile := {noAdditions with
  schedule.cutoff := .divorceProceeding 404 .yes
  closing := ⟨scope,"Netto zur Rechtshängigkeit",[asset "Guthaben D9" 404 400],.yes⟩}

private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def disputedFinding (g : GainFile) (id : String) : Bool :=
  g.rules.any (fun b => b.id == id && openGuard b.guard && b.guard.gaps.any (·.evidence == .disputed))

set_option maxRecDepth 20000
set_option maxHeartbeats 22000000

theorem initial_and_final_debts_can_exceed_assets_without_clipping_either_balance :
    noAdditions.openingBalance = some (-450) ∧
    noAdditions.closingBalance = some (-200) ∧
    noAdditions.gain = some 250 ∧
    {noAdditions with closing.positions := [debt "Nachgewiesene Restschuld" 420 500]}.gain = some 0 := by decide

theorem privileged_acquisition_types_use_net_non_income_components :
    acquisition.contribution schedule = some 600 ∧
    {acquisition with ground := .prospectiveInheritance}.contribution schedule = some 600 ∧
    {acquisition with ground := .gift}.contribution schedule = some 600 ∧
    {acquisition with ground := .endowment}.contribution schedule = some 600 ∧
    {acquisition with ground := .outside}.contribution schedule = some 0 ∧
    {acquisition with parts := [⟨debt "Nettoüberschuldeter Zuerwerb" 160 50,.no⟩]}.contribution schedule = some (-50) ∧
    acquiredCase.openingBalance = some 150 ∧ acquiredCase.gain = some 850 := by decide

theorem an_unresolved_income_part_wrong_valuation_date_or_duplicate_is_distinguished :
    {acquisition with parts := [⟨asset "Zu prüfender Zufluss" 160 900,.unknown⟩]}.contribution schedule = none ∧
    {acquisition with parts := [⟨asset "Fälschlich zum Beginn bewertet" 100 900,.no⟩]}.contribution schedule = none ∧
    {acquisition with parts := [⟨asset "Eindeutige Einkunft" 100 900,.yes⟩]}.contribution schedule = some 0 ∧
    {acquiredCase with acquire := [acquisition,acquisition]}.gain = none ∧
    {noAdditions with opening.positions := [asset "Fälschlich zum Ende bewertet" 420 500]}.gain = none := by decide

theorem a_later_acquisition_is_bounded_by_actual_termination_and_a_proven_calculation_cutoff :
    (acquiredAt 441).contribution {schedule with cutoff := .unknown} = some 0 ∧
    (acquiredAt 406).contribution {schedule with cutoff := .unknown} = none ∧
    (acquiredAt 406).contribution {schedule with cutoff := .divorceProceeding 404 .unknown} = none ∧
    (acquiredAt 406).contribution {schedule with cutoff := .divorceProceeding 404 .no} = some 900 ∧
    (acquiredAt 406).contribution {schedule with cutoff := .divorceProceeding 404 .yes} = some 0 ∧
    (acquiredAt 403).contribution {schedule with cutoff := .divorceProceeding 404 .unknown} = some 900 ∧
    {noAdditions with schedule.cutoff := .unknown}.openingBalance = some (-450) := by decide

theorem losses_are_added_once_by_cause_and_use_the_amount_at_the_moment_of_the_loss :
    gift.contribution schedule = some 150 ∧ waste.contribution schedule = some 80 ∧
    intended.contribution schedule = some 50 ∧
    {gift with loss := money 420 150}.contribution schedule = none ∧
    {noAdditions with loss := [gift,waste,intended]}.closingBalance = some 80 ∧
    {noAdditions with loss := [gift,waste,intended]}.gain = some 530 ∧
    {gift with conduct.intendedDisadvantage := .yes}.contribution schedule = some 150 ∧
    {noAdditions with loss := [gift,gift]}.closingBalance = none := by decide

theorem ten_year_boundary_moral_or_social_obligation_and_consent_have_distinct_effects :
    (lossAt "Exakt zehn Jahre" 220 150 giftConduct).contribution schedule = some 0 ∧
    gift.contribution schedule = some 150 ∧
    {gift with conduct.compliedWithMoralDuty := .yes}.contribution schedule = some 0 ∧
    {gift with conduct.compliedWithDecency := .yes}.contribution schedule = some 0 ∧
    {gift with conduct.otherSpouseConsentedToThisGift := .yes}.contribution schedule = some 0 ∧
    {waste with conduct.otherSpouseConsentedToThisWaste := .yes}.contribution schedule = some 0 ∧
    {intended with conduct.otherSpouseConsentedToThisWaste := .yes}.contribution schedule = some 50 ∧
    {gift with tenYears := none}.contribution schedule = none := by decide

theorem loss_date_controls_valuation_and_the_cutoff_but_the_action_must_follow_regime_entry :
    {gift with actionAt := 99}.contribution schedule = some 0 ∧
    {gift with actionAt := 219}.contribution schedule = some 150 ∧
    {gift with occurredAt := 219,loss := money 219 150,actionAt := 210}.contribution schedule = some 0 := by decide

theorem separation_comparison_causes_a_burden_independently_of_unclear_additions :
    (disclosure.burden schedule endBook).established ∧
    ({disclosure with reportedNet := some (-200)}.burden schedule endBook).established false ∧
    openGuard ({disclosure with reportedNet := none}.burden schedule endBook) ∧
    {noAdditions with disclosed := some disclosure,lossFileComplete := .unknown}.closingBalance = none ∧
    ({noAdditions with disclosed := some disclosure,lossFileComplete := .unknown}.rules.any (fun r =>
      r.id == "darlegungs-und-beweislast-fuer-vermoegensrueckgang" && r.supported)) := by decide

theorem divorce_valuation_cutoff_requires_the_distinct_and_proven_litigation_date :
    atDivorcePending.closingBalance = some 400 ∧
    {atDivorcePending with closing := endBook}.closingBalance = none ∧
    {atDivorcePending with schedule.cutoff := .divorceProceeding 404 .unknown}.closingBalance = none ∧
    {atDivorcePending with schedule.cutoff := .divorceProceeding 425 .yes}.closingBalance = none := by decide

theorem a_farm_is_valued_on_yield_only_under_the_applicable_qualified_method :
    (withFarm farmReview).openingBalance = some 500 ∧
    (withFarm farmReview).closingBalance = some 600 ∧
    (withFarm farmReview).gain = some 100 ∧
    (withFarm {farmReview with operation := .notExpected .yes}).gain = some 700 ∧
    (withFarm {farmReview with ownerIsSubjectToClaimUnder1378_1 := .no}).gain = some 700 ∧
    (withFarm {farmReview with operation := .unknown}).gain = none ∧
    (withFarm {farmReview with operation := .byOwner .no .no}).gain = none ∧
    (withFarm {farmReview with operation := .byDescendant "Paula Merz" .yes .yes .no}).gain = some 100 := by decide

theorem complete_accounts_can_dispute_a_reported_farm_attribution :
    let f := {farmReview with enterpriseTracedToOpeningAssets := .yes}
    let inconsistent := {withFarm f with opening := openBook}
    inconsistent.gain = none ∧
    disputedFinding inconsistent "farm-uses-yield-in-accrued-gains-accounting" ∧
    {withFarm farmReview with opening := openBook}.closingBalance = some 1700 := by decide

theorem the_same_enterprise_in_both_accounts_requires_yield_for_both_cutoffs :
    let withoutSecondYield := {withFarm farmReview with closing.positions := [asset farmReview.enterprise 420 1700]}
    let foreignYield := {withFarm farmReview with closing.positions :=
      [farm {farmReview with scope.person := "Anderer Eigentümer"} 420 1700 600]}
    withoutSecondYield.openingBalance = some 500 ∧ withoutSecondYield.closingBalance = none ∧
    withoutSecondYield.gain = none ∧ foreignYield.closingBalance = none := by decide

theorem a_liability_is_not_a_farm_asset_and_contradictory_qualification_remains_disputed :
    let underSameIdentifier := {withFarm farmReview with closing.positions := [debt farmReview.enterprise 420 300]}
    let contradictory := {withFarm farmReview with closing.positions :=
      [farm {farmReview with ownerIsSubjectToClaimUnder1378_1 := .no} 420 1700 600]}
    underSameIdentifier.openingBalance = some 1000 ∧
    underSameIdentifier.closingBalance = some (-300) ∧
    contradictory.gain = none ∧
    disputedFinding contradictory "farm-uses-yield-in-accrued-gains-accounting" := by decide

private def demo (id description : String) (f : GainFile) : PackageCase :=
  ⟨"ZG-" ++ id,description,f.rules,some marriage.asOf,[],[]⟩

def cases : List PackageCase := [
  demo "SCHULDEN-UEBERSTEIGEN-VERMOEGEN" "Das Anfangsvermögen beträgt minus 450 und das Endvermögen minus 200 Vergleichseuro. Der Zugewinn beträgt 250 Vergleichseuro." noAdditions,
  demo "KEIN-ZUGEWINN-BEI-VERSCHLECHTERUNG" "Die Endschulden nehmen zu. Der Betrag des Zugewinns ist null."
    {noAdditions with closing.positions := [debt "Nettoendverbindlichkeit" 420 500]},
  demo "NETTOERBSCHAFT-UND-EINKUENFTE" "Der privilegierte Erwerb umfasst Kapital und Schulden. Eine bereits als Einkunft eingeordnete Position bleibt außer Ansatz." acquiredCase,
  demo "AUSSTATTUNG-ZUR-SELBSTAENDIGEN-LEBENSSTELLUNG" "Die erforderliche rechtliche Einordnung als Ausstattung ist für den Erwerb belegt."
    {acquiredCase with acquire := [{acquisition with ground := .endowment}]},
  demo "ZUORDNUNG-ZU-EINKUENFTEN-OFFEN" "Für eine Position des Zuerwerbs bleibt die Einordnung als Einkunft ungeklärt."
    {acquiredCase with acquire := [{acquisition with parts := [⟨asset "Nicht eingeordneter Betrag" 160 900,.unknown⟩]}]},
  demo "ZUERWERB-NACH-FESTSTEHENDEM-ENDE" "Stichtagsfragen sind offen, obwohl feststeht, dass der Zuerwerb erst nach der tatsächlichen Beendigung dieses Güterstands erfolgt ist."
    {acquiredCase with acquire := [acquiredAt 441],schedule.cutoff := .unknown},
  demo "ZUERWERB-NACH-VORGETRAGENEM-FRUEHSTICHTAG" "Der Zuerwerb liegt zwischen einer als möglicherweise maßgeblich angegebenen Rechtshängigkeit und dem tatsächlichen Güterstandsende."
    {acquiredCase with acquire := [acquiredAt 406],schedule.cutoff := .divorceProceeding 404 .unknown},
  demo "ZUERWERB-BEI-UNBEKANNTEM-BERECHNUNGSSTICHTAG" "Das tatsächliche Güterstandsende liegt später als der Erwerb. Welche vorverlagerten oder endgültigen Stichtage für die Berechnung gelten, ist offen."
    {acquiredCase with acquire := [acquiredAt 406],schedule.cutoff := .unknown},
  demo "VERMOEGENSMINDERUNGEN-AUS-DREI-URSACHEN" "Drei verschiedene Handlungen führen je zu einer Minderung, deren Wert zum jeweiligen Eintritt festgestellt ist."
    {noAdditions with loss := [gift,waste,intended]},
  demo "SITTLICHE-PFLICHT" "Der andere Ehegatte ist durch eine unentgeltliche Zuwendung mittelbar betroffen. Mit der Zuwendung wurde eine sittliche Pflicht erfüllt."
    {noAdditions with loss := [{gift with conduct.compliedWithMoralDuty := .yes}]},
  demo "ZUWENDUNG-MIT-EINVERSTAENDNIS" "Das Einverständnis betrifft gerade die erfasste unentgeltliche Zuwendung."
    {noAdditions with loss := [{gift with conduct.otherSpouseConsentedToThisGift := .yes}]},
  demo "ZEHN-JAHRE-GRENZE" "Die Minderung ist nach kalendarischer Prüfung genau zehn Jahre vor dem maßgeblichen Stichtag eingetreten."
    {noAdditions with loss := [lossAt "Genau zehn Jahre" 220 150 giftConduct]},
  demo "HANDLUNG-UND-SPAETERE-MINDERUNG" "Die Handlung liegt vor der kalendarischen Zehnjahresgrenze. Die Vermögensminderung ist erst danach eingetreten."
    {noAdditions with loss := [{gift with actionAt := 219}]},
  demo "ZEHN-JAHRE-GRENZE-OFFEN" "Der Beginn der Minderung ist festgestellt. Die maßgebliche Zehnjahresgrenze ist offen."
    {noAdditions with loss := [{gift with tenYears := none}]},
  demo "AUSKUNFT-ZUR-TRENNUNG-UND-BEWEISLAST" "Die Endbilanz ist niedriger als der in der Auskunft zum Trennungszeitpunkt genannte Betrag. Einzelne Ursachen fehlen."
    {noAdditions with disclosed := some disclosure,lossFileComplete := .unknown},
  demo "AUSKUNFT-ZUR-TRENNUNG-GLEICHER-BETRAG" "Der gemeldete Betrag zum Trennungszeitpunkt entspricht dem tatsächlichen Endbestand."
    {noAdditions with disclosed := some {disclosure with reportedNet := some (-200)}},
  demo "BEWERTUNGSSTICHTAG-RECHTSHAENGIGKEIT" "Bei belegter Scheidung ist der Zeitpunkt der Rechtshängigkeit für diese Berechnung zugeordnet."
    atDivorcePending,
  demo "BEWERTUNGSSTICHTAG-FALSCHES-DATUM" "Die Vermögenspositionen wurden erst bei Wirksamwerden der Scheidung anstelle der ihm vorangehenden Rechtshängigkeit bewertet."
    {atDivorcePending with closing := endBook},
  demo "HOF-ERTRAGSWERT" "Für den nachweislich in beiden Bilanzen vorhandenen Betrieb ist eine Wiederaufnahme durch die Abkömmlingin zu erwarten. Der Ertragswert ist belegt."
    (withFarm farmReview),
  demo "HOF-ORDENTLICHER-WERT" "Die Betriebsfortführung oder Wiederaufnahme durch einen gesetzlich erfassten Betreiber ist nach Klärung ausgeschlossen."
    (withFarm {farmReview with operation := .notExpected .yes}),
  demo "HOF-OHNE-ERTRAGSWERT-AM-ENDSTICHTAG" "Für denselben Hof im Endvermögen liegt ein gewöhnlicher Beleg vor. Der für beide Stichtage maßgebliche Ertragswert fehlt am Endstichtag."
    {withFarm farmReview with closing.positions := [asset farmReview.enterprise 420 1700]},
  demo "HOF-ID-IN-SCHULDENPOSITION" "Im Endbestand trägt eine Verbindlichkeit die gleiche Bezeichnung wie der Hof. Die Verbindlichkeit dokumentiert keinen Bestand des Hofes."
    {withFarm farmReview with closing.positions := [debt farmReview.enterprise 420 300]},
  demo "HOF-INANSPRUCHNAHME-WIDERSPRUECHLICH" "Zwei Unterlagen zur selben Ausgleichsforderung geben unterschiedliche Antworten darauf, ob der Eigentümer daraus in Anspruch genommen wird."
    {withFarm farmReview with closing.positions := [farm {farmReview with ownerIsSubjectToClaimUnder1378_1 := .no} 420 1700 600]},
  demo "HOF-UNEINHEITLICHE-ZUORDNUNG" "Der Hof ist im vollständigen Anfangsbestandsverzeichnis nicht vorhanden. Eine andere Quelle gibt an, dass er zum Anfangsvermögen gehöre."
    {withFarm {farmReview with enterpriseTracedToOpeningAssets := .yes} with opening := openBook}]

def package : Package :=
  ⟨"accrued-gains-accounting","Berechnung des Zugewinns und Bewertung (§§ 1373–1376 BGB)",cases⟩

end GermanLegalLean.BGB.AccruedGainsAccountingCases
