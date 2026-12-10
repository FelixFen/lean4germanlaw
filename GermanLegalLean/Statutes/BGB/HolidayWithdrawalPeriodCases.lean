import GermanLegalLean.Statutes.BGB.HolidayWithdrawalPeriods

namespace GermanLegalLean.BGB.HolidayWithdrawalPeriodCases

open Std.Time
open AvoidanceGrounds (Moment)
open PurchaseDefectRemediesAndLimitation (DatedOccurrence)
open PerformanceBreach (Occurrence)
open HolidayRightsContracts (Family)
open HolidayWithdrawalAndPayments
open HolidayWithdrawalPeriods

private abbrev HolidaySubject := HolidayWithdrawalAndPayments.Subject

private def date (year : Int) (month : Month.Ordinal) (day : Day.Ordinal) : Moment :=
  ⟨PlainDate.ofYearMonthDayClip year month day,0⟩

private def tick (stamp : Moment) : Tick := stamp.tick?.getD 0

private def event (stamp : Moment) (id : String) : DatedOccurrence :=
  ⟨⟨id,tick stamp,.yes⟩,stamp,.yes⟩

private def assessment := tick (date 2031 7 1)
private def consumer := "Sina Brenner"
private def trader := "Uferferien Brink"
private def formed := date 2030 5 12
private def copyDay := date 2030 5 15

private def subject (family : Family) (id : String) (concluded : Moment) : HolidaySubject :=
  let closing := event concluded (id ++ " Abschluss")
  let classification : HolidayRightsContracts.ContractContext :=
    ⟨⟨id,consumer,trader,tick concluded,.yes,.yes,.given .yes,.given .yes,.yes⟩,assessment,some closing⟩
  let price : HolidayRightsContracts.AggregatePrice := ⟨id,consumer,.yes⟩
  let term : HolidayRightsContracts.ContractDuration := ⟨.legalMonths 25 .yes,[],.yes⟩
  let dwelling : HolidayRightsContracts.TimeshareTerms := {
    price, duration := term, dwelling := .direct (.building "Ferienhaus am Kai" .yes),
    title := .otherRight, grant := .promised .yes, conveyedThisLegalUseRight := .yes,
    useForOvernightStays := .yes, repeatedlyUsable := .yes, period := .specified }
  let discount : HolidayRightsContracts.HolidayProductTerms :=
    ⟨price,.promised .yes,term,⟨"Ferienhaus-Nachlass",.priceDiscount,"Ferienhaus am Kai",.yes,.yes,.yes⟩⟩
  let position : HolidayRightsContracts.TargetTransaction :=
    ⟨"Vermittelte Verfügung", "Wohnrecht am Kai", consumer,.named .timeshare .yes,.contractualPosition .yes,.dispose .yes⟩
  let broker : HolidayRightsContracts.BrokingTerms := ⟨id,position,.proveOpportunity .yes,.yes⟩
  let terms := match family with
    | .timeshare => HolidayRightsContracts.Terms.timeshare dwelling
    | .longTermHolidayProduct => .longTermHolidayProduct discount
    | .mediation => .dealingWithRights broker
    | .exchangeSystem => .dealingWithRights {broker with agreement :=
        {position with extent := .individualRights ["Umbuchbares Wohnrecht für Woche 22"] .yes}}
  ⟨⟨classification,"Geschuldetes Recht " ++ id,terms⟩,family⟩

private def property := subject .timeshare "Wohnrecht K" formed
private def exchange := subject .exchangeSystem "Tauschsystem T" (date 2030 5 20)

private def firstCopy (s : HolidaySubject) (when : Moment) : DatedHandover :=
  ⟨s.ref,"Vertragsabschrift " ++ s.ref.id,s.ref.consumer,
    event when (s.ref.id ++ " Empfang der Abschrift"),.yes,none⟩

private def disclosure (s : HolidaySubject) (kind : ReadingPacket) (when : Moment) : Disclosure :=
  ⟨s.ref,s.ref.consumer,"Gesetzliches Paket " ++ s.ref.id,kind,
    event when (s.ref.id ++ " Empfang des Pakets"),.yes,.yes,.yes,.unknown,none⟩

private def delivered (s : HolidaySubject) (kind : ReadingPacket) (when : Moment) : DeliveryHistory :=
  .firstProven (.external (disclosure s kind when))

private def chronology (s : HolidaySubject) (copy : Moment) : ContractChronology :=
  ⟨s,.mainAgreementOnly .yes,⟨some (firstCopy s copy),.yes⟩,
    delivered s .priorInformation (date 2030 5 8),delivered s .withdrawalAdvisory (date 2030 5 9),.unknown⟩

private def clock (s : HolidaySubject) (copy : Moment) : WithdrawalClock :=
  ⟨chronology s copy,.independent .yes,⟨.other,.other,[]⟩⟩

private def ordinary := clock property copyDay
private def withPrecontract : WithdrawalClock := {ordinary with main := {ordinary.main with
  formation := .earlierBindingAgreement ⟨property.ref,"Vorvertrag V",event (date 2030 5 10) "V wirksam",.yes⟩,
  contractDocument := ⟨some (firstCopy property (date 2030 5 10)),.yes⟩}}
private def laterInformation := date 2030 6 7
private def correctedInfo : WithdrawalClock := {ordinary with
  main.priorInformation := delivered property .priorInformation laterInformation}
private def noInfo : WithdrawalClock := {ordinary with main.priorInformation := .notYetComplete assessment .yes}
private def bothMissing : WithdrawalClock := {noInfo with main.advisory := .notYetComplete assessment .yes}
private def onlyAdvisoryRepaired : WithdrawalClock := {bothMissing with
  main.advisory := delivered property .withdrawalAdvisory (date 2030 7 6)}
private def advisoryRepaired : WithdrawalClock := {ordinary with
  main.advisory := delivered property .withdrawalAdvisory (date 2030 7 6)}
private def badLanguage : WithdrawalClock := {ordinary with main.priorInformation := .firstProven (.external
  {disclosure property .priorInformation (date 2030 5 8) with languageFitsSection483 := .no})}
private def lateCorrection : WithdrawalClock := {ordinary with
  main.priorInformation := delivered property .priorInformation (date 2030 9 1)}

private def offer (id : String) : Occurrence := ⟨id,tick (date 2030 5 7),.yes⟩

private def otherExchange := {chronology exchange (date 2030 6 4) with
  priorInformation := delivered exchange .priorInformation (date 2030 6 10)}

private def exchangeUsesPropertyAnchor : WithdrawalClock :=
  ⟨otherExchange,.simultaneous ⟨ordinary.main,offer "T angeboten",offer "K angeboten",.yes,.yes⟩,ordinary.calendar⟩

private def propertyUsesSharedDisclosure : WithdrawalClock := {ordinary with
  pairing := .simultaneous ⟨otherExchange,offer "K angeboten",offer "T angeboten",.yes,.yes⟩}

private def splitOffer : WithdrawalClock := {exchangeUsesPropertyAnchor with
  pairing := .simultaneous ⟨ordinary.main,⟨"T später",tick (date 2030 5 8),.yes⟩,offer "K angeboten",.yes,.no⟩}

private def ineffective : WithdrawalClock := {ordinary with
  main.subject.classification.context.contract.otherwiseEffective := .no}

private def independentEntitlement : WithdrawalClock := {ineffective with
  main.withdrawableDespiteOtherValidityIssue := .yes}

private def act : WithdrawalAct := {
  contract := property.ref, id := "Sinas E-Mail", consumer, trader,
  dispatched := event (date 2030 5 17) "Sinas E-Mail abgesandt", clearlyWithdrawsThisContract := .yes,
  form := {
    readable := .yes, declarantNamed := .yes, declarationOnMedium := .yes,
    personallyAddressed := .yes, sufficientlyAccessibleRetention := .yes, unchangedReproduction := .yes},
  channel := .ordinary }

private def openIssue (g : Guard) : Bool := !(g.established || g.established false)

set_option maxHeartbeats 20000000
set_option maxRecDepth 10000

theorem form_is_separate_from_formation_and_receipt :
    (formOfWithdrawal ordinary act).established ∧
    (formOfWithdrawal ordinary {act with form.readable := .no}).established false ∧
    openIssue (formOfWithdrawal ordinary {act with form.declarantNamed := .unknown}) ∧
    (formOfWithdrawal ordinary {act with contract := exchange.ref}).established false ∧
    openIssue (act.receiptGuard ordinary) := by decide

theorem birth_and_copy_provide_distinct_ordinary_anchors :
    (formationAnchor ordinary).2 = some (tick formed) ∧
    (shiftedCopyAnchor ordinary).2 = some (tick copyDay) ∧
    (formationAnchor withPrecontract).2 = some (tick (date 2030 5 10)) ∧
    (shiftedCopyAnchor withPrecontract).1.established false ∧
    openIssue (shiftedCopyAnchor {ordinary with main.contractDocument := {}}).1 := by decide

theorem other_invalidity_does_not_resolve_an_independently_available_withdrawal_route :
    openIssue (formationAnchor ineffective).1 ∧
    (formationAnchor independentEntitlement).2 = some (tick formed) ∧
    (shiftedCopyAnchor independentEntitlement).2 = some (tick copyDay) ∧
    (formationAnchor {ineffective with main.withdrawableDespiteOtherValidityIssue := .no}).1.established false ∧
    (formationAnchor {independentEntitlement with main.subject.classification.context.contract.concluded := .no}).1.established false :=
  by decide

theorem information_can_postpone_start_but_does_not_revive_the_right_past_the_cap :
    (mustAwaitCorrection ordinary .priorInformation).established false ∧
    (firstCompleteStart correctedInfo .priorInformation).2 = some (tick laterInformation) ∧
    (disclosureCeiling noInfo .priorInformation).2 = some (tick (date 2030 8 30)) ∧
    (firstCompleteStart lateCorrection .priorInformation).1.established false ∧
    (lateCorrection.beforeEnd (tick (date 2030 8 30))).established false ∧
    (noInfo.beforeEnd (tick (date 2030 8 29))).established ∧
    openIssue (mustAwaitCorrection badLanguage .priorInformation) := by decide

theorem missing_advice_overrides_the_shorter_ceiling_for_prior_information :
    (disclosureCeiling bothMissing .priorInformation).1.established false ∧
    (disclosureCeiling bothMissing .withdrawalAdvisory).2 = some (tick (date 2031 5 30)) ∧
    (disclosureCeiling onlyAdvisoryRepaired .withdrawalAdvisory).2 = some (tick (date 2031 5 30)) ∧
    (firstCompleteStart advisoryRepaired .withdrawalAdvisory).2 = some (tick (date 2030 7 6)) ∧
    openIssue (firstCompleteStart onlyAdvisoryRepaired .withdrawalAdvisory).1 ∧
    (bothMissing.beforeEnd (tick (date 2030 10 1))).established := by decide

theorem simultaneous_offer_shares_the_property_anchor_and_review_of_both_files :
    (sharedAnchor exchangeUsesPropertyAnchor).2 = some (tick copyDay) ∧
    (sharedAnchor propertyUsesSharedDisclosure).2 = some (tick copyDay) ∧
    (sharedAnchor splitOffer).1.established false ∧
    (jointAwaitsDisclosure propertyUsesSharedDisclosure .priorInformation).established ∧
    (firstCompleteStart propertyUsesSharedDisclosure .priorInformation).2 = some (tick (date 2030 6 10)) ∧
    (jointDisclosureProtection exchangeUsesPropertyAnchor .priorInformation).2 = some (tick (date 2030 8 30)) ∧
    (jointDisclosureProtection exchangeUsesPropertyAnchor .withdrawalAdvisory).1.established false := by decide

private def casePrefix := "holiday-withdrawal-periods-"

private def finding (s : HolidaySubject) (id source meaning : String) (g : Guard) (time : Option Tick := none) : Branch String :=
  ⟨casePrefix ++ id,[source],s.ref.id,meaning,g,if g.established then time else none⟩

private def timed (s : HolidaySubject) (id source meaning : String) (result : Guard × Option Tick) : Branch String :=
  finding s id source meaning result.1 result.2

private def caseOf (id description : String) (c : WithdrawalClock) (declaration : Option WithdrawalAct := none) : PackageCase :=
  let s := c.main.subject
  ⟨casePrefix ++ id,description,[
    finding s "text-form" formSource "Die konkret bezeichnete Widerrufserklärung entspricht der Textform"
      (declaration.elim (.fact "Konkrete Widerrufserklärung zur Formprüfung" .unknown [formSource]) (formOfWithdrawal c)),
    timed s "formation-anchor" formationSource "Für den einzeln betrachteten Vertrag steht der Ausgangspunkt nach Absatz 2 Satz 1 fest"
      (formationAnchor c),
    timed s "received-copy-shifts-anchor" copySource "Die später empfangene Abschrift ergibt den Grundanker für den einzeln betrachteten Vertrag nach Absatz 2"
      (shiftedCopyAnchor c),
    finding s "prior-information-missing" informationSource "Für den Fristbeginn ist der vollständige Erhalt der vorvertraglichen Informationen samt Formblatt in der vorgeschriebenen Sprache abzuwarten"
      (mustAwaitCorrection c .priorInformation),
    timed s "prior-information-cured" informationSource "Nach Vervollständigung der vorvertraglichen Informationen kann der reguläre Fristlauf beginnen"
      (firstCompleteStart c .priorInformation),
    timed s "information-limit" informationLimitSource "Erster Zeitpunkt nach der maßgeblichen Kappungsgrenze aus drei Monaten und vierzehn Tagen"
      (disclosureCeiling c .priorInformation),
    finding s "advisory-missing" advisorySource "Für den Fristbeginn ist der vollständige Erhalt der Widerrufsbelehrung in der vorgeschriebenen Sprache abzuwarten"
      (mustAwaitCorrection c .withdrawalAdvisory),
    timed s "advisory-cured" advisorySource "Nach Vervollständigung der Widerrufsbelehrung kann der reguläre Fristlauf beginnen"
      (firstCompleteStart c .withdrawalAdvisory),
    timed s "advisory-limit" advisoryLimitSource "Erster Zeitpunkt nach der maßgeblichen Kappungsgrenze aus zwölf Monaten und vierzehn Tagen"
      (disclosureCeiling c .withdrawalAdvisory),
    timed s "joint-anchor" jointSource "Für beide gleichzeitig angebotenen und abgeschlossenen Verträge gilt der Grundanker des Wohnrechts"
      (sharedAnchor c),
    finding s "joint-information-missing" jointDisclosuresSource "Die ausstehende vollständige vorvertragliche Information des verbundenen Geschäfts ist für beide Verträge erheblich"
      (jointAwaitsDisclosure c .priorInformation),
    finding s "joint-advisory-missing" jointDisclosuresSource "Die ausstehende vollständige Widerrufsbelehrung des verbundenen Geschäfts ist für beide Verträge erheblich"
      (jointAwaitsDisclosure c .withdrawalAdvisory),
    timed s "joint-information-limit" jointDisclosuresSource "Die Grenze für ursprünglich mangelhafte vorvertragliche Informationen gilt für die gemeinsame Frist"
      (jointDisclosureProtection c .priorInformation),
    timed s "joint-advisory-limit" jointDisclosuresSource "Die Grenze für ursprünglich mangelhafte Widerrufsbelehrung gilt für die gemeinsame Frist"
      (jointDisclosureProtection c .withdrawalAdvisory)],some s.asOf,[],[]⟩

def package : Package := ⟨"holiday-withdrawal-periods","Form, Beginn und äußerste Frist des Widerrufs bei Ferienverträgen nach § 356c BGB",[
  caseOf "ordinary" "Eine lesbare und zuordenbare E-Mail liegt vor. Alle Pflichtunterlagen wurden vor Abschluss und die Vertragsabschrift erst drei Tage danach vollständig empfangen."
    ordinary (some act),
  caseOf "no-text-form" "Die abgelegte Erklärung lässt sich nachweislich nicht lesen. Die Vertragsabschrift liegt bereits bei Schluss vor."
    (clock property formed) (some {act with form.readable := .no}),
  caseOf "text-form-open" "Es fehlen Feststellungen, ob die Person in der versandten Nachricht als Erklärende genannt ist."
    ordinary (some {act with form.declarantNamed := .unknown}),
  caseOf "precontract" "Der bereits bindende Vorvertrag ging dem endgültigen Vertrag voraus. Überlassung und Empfang des dafür maßgeblichen Dokuments sind bestätigt."
    withPrecontract,
  caseOf "copy-open" "Der Vertragsschluss ist belegt. Wann die erste einschlägige Urkunde oder Abschrift empfangen wurde, ist offen."
    {ordinary with main.contractDocument := {}},
  caseOf "validity-problem-open" "Ein anderer Einwand gegen die Vertragswirksamkeit ist festgestellt. Die Ausübbarkeit des gesetzlichen Widerrufsrechts trotz dieses Einwands bleibt offen."
    ineffective,
  caseOf "right-despite-invalidity" "Trotz erwiesener anderweitiger Vertragsunwirksamkeit ist die Ausübbarkeit des Widerrufsrechts für dieses Geschäft gesondert belegt."
    independentEntitlement,
  caseOf "information-cured" "Das vollständig ausgefüllte und sprachlich geeignete Informationspaket kam erstmals am 7. Juni an. Die vorgängige Belehrung war vollständig."
    correctedInfo,
  caseOf "information-missing" "Eine vollständige Empfangsakte schließt wirksame vorvertragliche Informationen bis zum Bewertungsdatum aus."
    noInfo,
  caseOf "different-language" "Ein in der nach § 483 ungeeigneten Sprache abgefasstes Formular liegt vor. Über weitere Empfangsvorgänge wurde keine vollständige Akte vorgelegt."
    badLanguage,
  caseOf "past-short-limit" "Das erste geeignete Informationspaket kommt erst im September. Der Drei-Monats-Rahmen plus vierzehn Tage wurde vom späteren Erhalt der Abschrift aus berechnet."
    lateCorrection,
  caseOf "both-incomplete" "Vorinformationen und Widerrufsbelehrung fehlen nach einer vollständigen Akte auch weiterhin."
    bothMissing,
  caseOf "advisory-only-cure" "Die Widerrufsbelehrung war bei Abschluss noch unvollständig. Sie wurde im Juli erstmals vervollständigt. Die vorvertraglichen Angaben fehlen weiterhin."
    onlyAdvisoryRepaired,
  caseOf "advisory-cured" "Die Vorinformationen waren vollständig. Allein die Widerrufsbelehrung kam in der vorgeschriebenen Sprache erst im Juli an."
    advisoryRepaired,
  caseOf "joint-from-exchange" "Für zwei gleichzeitig angebotene Verträge sind der frühere Erhalt der Wohnrechtsabschrift und die spätere Vervollständigung der Tauschsystem-Information bestätigt."
    exchangeUsesPropertyAnchor,
  caseOf "joint-from-property" "Die gleiche gemeinsame Frist wird aus Sicht des Teilzeit-Wohnrechts geprüft. Nur die Angaben im Tauschsystemvertrag sind verspätet."
    propertyUsesSharedDisclosure,
  caseOf "split-offer" "Beide Verträge wurden geschlossen. Der Tauschvertrag wurde nachweislich erst einen Tag nach dem Wohnrecht angeboten. Eine andere Paarung bleibt offen."
    splitOffer,
  caseOf "mediation" "Beim eigenständigen Vermittlungsvertrag sind der Abschluss und die Empfangsakte bestimmt."
    (clock (subject .mediation "Vermittlung M" formed) copyDay),
  caseOf "long-term-holiday" "Für das langfristige Urlaubsprodukt liegt die Abschrift vor. Die früheste vollständige Widerrufsbelehrung ist unbekannt."
    {clock (subject .longTermHolidayProduct "Urlaubsrabatt U" formed) copyDay with main.advisory := .unknown}
]⟩

end GermanLegalLean.BGB.HolidayWithdrawalPeriodCases
