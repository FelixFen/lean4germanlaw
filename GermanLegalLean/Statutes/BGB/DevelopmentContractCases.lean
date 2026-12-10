import GermanLegalLean.Statutes.BGB.DevelopmentPayments

namespace GermanLegalLean.BGB.DevelopmentContractCases

open Std.Time
open WorkContracts (WorkRef Review)
open DevelopmentContracts
open DevelopmentPaymentSafeguards
open DevelopmentPayments

def day (d : Day.Ordinal) : AvoidanceGrounds.Moment := WorkContracts.Examples.day 2034 5 d
def tick (d : Day.Ordinal) : Tick := (day d).tick?.getD 0
def site : WorkRef := ⟨"Bauträgervertrag B24","Baugesellschaft Hain GmbH","Eva Domke","Wohnhaus B24"⟩
def land := "Flurstück Bergfeld 47"
def title : TitleClaim := ⟨site,"Grundstücksübertragung B24-G",site.customer,site.contractor,land,.ownershipTransfer⟩
def ordinary : DevelopmentContracts.Case :=
  ⟨⟨site,day 29,.occurred (day 1),.yes,.yes,.yes⟩,.house,.construction,land,.yes,.duty title .yes,.naturalPerson .yes⟩
def hereditary : DevelopmentContracts.Case :=
  {ordinary with title := .duty {title with right := .buildingRightEstablishment} .yes}

private def allStages : List Stage := [.groundworks,.shell,.roof,.heating,.plumbing,.electrical,.windows,
  .interiorPlaster,.screed,.sanitaryTiles,.occupiableAndHandover,.facade,.completed]

private def ground : Tranche := ⟨"erste Rate",[.groundworks],3000000⟩
private def shell : Tranche := ⟨"Rohbaurate",[.shell],2800000⟩
private def occupancy : Tranche := ⟨"Bezugsfertigkeit",[.occupiableAndHandover],840000⟩
def plan : RatePlan := ⟨site,10000000,.yes,allStages,.yes,[ground,shell,occupancy],.yes⟩
private def withoutWindows : RatePlan :=
  {plan with applicableStages := allStages.filter (· != .windows),agreedTranches := [ground,{shell with agreedCents := 3111111}]}
private def repeated : RatePlan := {plan with agreedTranches := [ground,{shell with components := [.groundworks]}]}

private def multiple (stages : List Stage) : RatePlan :=
  {plan with agreedTranches := stages.map (fun stage => ⟨stage.label,[stage],1⟩)}

def request : Demand := ⟨site,"Anforderung B24-A2",shell.id,day 15,2800000,.yes,.yes⟩
private def groundRequest : Demand := {request with installmentId := ground.id,amountCents := ground.agreedCents}
private def handoverRequest : Demand := {request with installmentId := occupancy.id,amountCents := occupancy.agreedCents}
private def released : EncumbranceRelease := ⟨.yes,.yes,.lenderRepayment .yes,.yes,.no,.unknown,.yes⟩
def secure : OrdinarySafeguards :=
  ⟨site,some title,some (tick 15),.yes,.yes,.yes,.no,.yes,.entireProperty,.securedRelease released,.permit .yes⟩
private def secureBuildingRight : OrdinarySafeguards :=
  {secure with securedTitle := some {title with right := .buildingRightEstablishment}}
private def progressed (stage : Stage) (label : String) (d : Day.Ordinal) : ProgressEntry :=
  ⟨stage,.reached ⟨label,tick d,.yes⟩ .yes,.unknown⟩
private def shellStage := progressed .shell "Rohbauprotokoll B24-H" 11
private def handoverStage := progressed .occupiableAndHandover "Bezugsprotokoll B24-C" 12
def progress : ProgressFile :=
  ⟨site,[progressed .groundworks "Beginn B24-B" 3,shellStage,handoverStage],.yes⟩
private def dismissedShell : ProgressEntry := ⟨.shell,.reached ⟨"Verworfenes Rohbauprotokoll",tick 12,.no⟩ .yes,.unknown⟩
private def guaranteed : AlternateSafeguards := ⟨site,some (tick 15),.reimbursementSecurity .yes .yes .yes⟩
private def alternative : SecuredRate := ⟨site,shell.id,3100000,.yes⟩
private def publicSite : WorkRef := {site with id := "Städtischer Vertrag Z25",customer := "Stadt Neuort"}
private def publicCase : DevelopmentContracts.Case := {
  ordinary with
  review.ref := publicSite
  purchaserKind := .publicEntityOrPublicFund
  title := .duty {title with contract := publicSite,claimant := publicSite.customer} .yes }
private def publicRequest : Demand := {request with contract := publicSite}
private def publicRate : SecuredRate := {alternative with contract := publicSite}
private def separatePublicWaiver : AlternateSafeguards :=
  ⟨publicSite,some (tick 15),.separateWaiver .publicEntityOrPublicFund .yes⟩

private def consumerContext : ConsumerProgressSecurity.ConstructionContext :=
  ⟨⟨site.id,site.customer,site.contractor,tick 1,.yes,.yes,.given .yes,.given .yes,.yes⟩,
    tick 29,⟨site.work,.main .buildingOrStructure,.yes⟩,site.work,.newBuilding .yes,.yes,.ownershipTransfer .yes⟩

private def firstSecurity : FirstSecurityCrossCheck :=
  ⟨ground.id,consumerContext,
   ⟨⟨site.id,⟨"Erste Zahlung B24-Z16",tick 16,.yes⟩,.found ground.agreedCents,.yes⟩,
    ⟨site.id,⟨"Vergütungsabrede B24-V1",tick 1,.yes⟩,.found plan.contractCents,.yes⟩,.yes⟩⟩

private def openIssue (g : Guard) : Bool := !(g.established || g.established false)

set_option maxRecDepth 10000
set_option maxHeartbeats 18000000

theorem contract_qualification_keeps_construction_and_the_identified_title_claim_distinct :
    ordinary.qualifies.established ∧ hereditary.qualifies.established ∧
    ({ordinary with title := .noDutyAfterReview}.qualifies).established false ∧
    openIssue ({ordinary with site := .comparableBuilding .unknown}.qualifies) ∧
    ({ordinary with activity := .other}.qualifies).established false ∧
    (ordinary.constructionLaw site).established ∧ (ordinary.purchaseLaw title).established ∧
    (ordinary.purchaseLaw {title with claimId := "Fremde Eigentumsübertragung"}).established false ∧
    (ordinary.purchaseLaw {title with right := .buildingRightEstablishment}).established false :=
  by decide

theorem exclusions_target_only_the_specified_rules_and_parts :
    (ordinary.exclusionsApply site).established ∧
    ([WorkRule.freeTermination,.terminationForCause,.variation,.variationPrice,.interimRelief,
      .constructionMortgage,.descriptionAsTerms,.withdrawal,.advanceCap].all
        (fun issue => (ordinary.workRuleExcluded site issue).established)) ∧
    ([WorkRule.interpretationOfDescription,.constructionSchedule,.consumerPerformanceSecurity,
      .progressSecurity,.buildingDescription,.constructionDocuments].all
        (fun issue => (ordinary.workRuleExcluded site issue).established false)) :=
  by decide

theorem percentages_and_scale_are_computed_without_rounding :
    plan.fractionCents .ownershipTransfer [.groundworks] = (30000000000,10000) ∧
    plan.fractionCents .buildingRightEstablishment [.groundworks] = (20000000000,10000) ∧
    plan.fractionCents .ownershipTransfer [.shell] = (28000000000,10000) ∧
    withoutWindows.fractionCents .ownershipTransfer [.shell] = (28000000000,9000) ∧
    (withoutWindows.withinAmount .ownershipTransfer {shell with agreedCents := 3111111}).established ∧
    (withoutWindows.withinAmount .ownershipTransfer {shell with agreedCents := 3111112}).established false :=
  by decide

theorem ordinary_plan_checks_count_and_nonoverlap_independently_from_the_amount :
    (plan.checked ordinary).established ∧ (repeated.checked ordinary).established false ∧
    ((multiple (allStages.take 7)).checked ordinary).established ∧
    ((multiple (allStages.take 8)).checked ordinary).established false ∧
    (plan.checked hereditary).established false ∧
    ({plan with agreedTranches := [{ground with agreedCents := 2000000}]}.checked hereditary).established :=
  by decide

theorem ordinary_payment_needs_agreement_protection_and_attained_work :
    (ordinaryPayment ordinary request plan secure progress).established ∧
    (ordinaryPayment ordinary request plan secure {progress with entries := dismissedShell :: progress.entries}).established ∧
    (ordinaryPayment ordinary {request with agreementForDemandLegallyEstablished := .no} plan secure progress).established false ∧
    openIssue (ordinaryPayment ordinary {request with pinnedOrdinancesApply := .unknown} plan secure progress) ∧
    (ordinaryPayment ordinary request plan {secure with release := .noneAfterReview .yes} progress).established ∧
    openIssue (ordinaryPayment ordinary request plan {secure with securedTitle := some {title with claimId := "Vormerkung andere Einheit"}} progress) ∧
    (ordinaryPayment ordinary request plan {secure with priorityNoticeProperlyEntered := .no} progress).established false ∧
    (ordinaryPayment ordinary request plan {secure with permit := .developerConfirmation .yes .yes .yes (some (day 16)) .yes} progress).established false ∧
    (ordinaryPayment ordinary request plan {secure with permit := .developerConfirmation .yes .yes .yes (some (day 15)) .yes} progress).established ∧
    (ordinaryPayment ordinary handoverRequest plan secure {progress with possessionOfferedInExchange := .no}).established false ∧
    openIssue (ordinaryPayment ordinary request plan secure {progress with entries := [progressed .shell "Späterer Rohbau" 15]}) ∧
    (ordinaryPayment ordinary request plan secure
      {progress with entries := [{(progressed .shell "Früherer Rohbau" 15) with reachedBeforeDemandDespiteSameMark := .yes}]}).established :=
  by decide

theorem secured_route_leaves_agreement_and_consumer_protection_separate :
    (alternativePayment ordinary request alternative guaranteed).established ∧
    (alternativePayment publicCase publicRequest publicRate separatePublicWaiver).established ∧
    (alternativePayment publicCase publicRequest publicRate {separatePublicWaiver with ground := .separateWaiver .publicEntityOrPublicFund .no}).established false ∧
    (alternativePayment ordinary request alternative {separatePublicWaiver with contract := site}).established false ∧
    (alternativePayment ordinary request alternative {guaranteed with ground := .separateWaiver (.merchant .yes .yes) .yes}).established ∧
    (alternativePayment ordinary {request with agreementForDemandLegallyEstablished := .no} alternative guaranteed).established false ∧
    (alternativePayment ordinary request alternative {guaranteed with ground := .reimbursementSecurity .no .yes .yes}).established false ∧
    (consumerPerformanceSecurity ordinary).established ∧
    (consumerPerformanceSecurity publicCase).established false ∧
    (ordinary.workRuleExcluded site .advanceCap).established ∧
    (ordinary.workRuleExcluded site .consumerPerformanceSecurity).established false :=
  by decide

theorem first_consumer_security_can_be_computed_for_the_same_confirmed_rate :
    (ordinaryPayment ordinary groundRequest plan secure progress).established ∧
    firstSecurity.numerator ordinary groundRequest plan secure progress = some 50000000 ∧
    ({firstSecurity with installmentId := "andere Rate"}.supportedForOrdinaryRate ordinary groundRequest plan secure progress).established false ∧
    (consumerPerformanceSecurity {ordinary with activity := .conversion}).established ∧
    openIssue ({firstSecurity with context.workKind := .conversion .no}.supportedForOrdinaryRate
      {ordinary with activity := .conversion} groundRequest plan secure progress) :=
  by decide

private def casePrefix := "development-contract-"

private def action (id source subject text : String) (guard : Guard)
    (atTime : Option Tick := none) : Branch String :=
  ⟨casePrefix ++ id,[source],subject,text,guard,atTime⟩

private def demo (id description : String) (branches : List (Branch String)) : PackageCase :=
  ⟨casePrefix ++ id,description,branches,ordinary.review.asOf.tick?,[],[]⟩

private def checkedExclusions : List (WorkRule × String) := [
  (.freeTermination,"§ 648 BGB"),(.terminationForCause,"§ 648a BGB"),(.variation,"§ 650b BGB"),
  (.variationPrice,"§ 650c BGB"),(.interimRelief,"§ 650d BGB"),(.constructionMortgage,"§ 650e BGB"),
  (.descriptionAsTerms,"§ 650k Abs. 1 BGB"),(.withdrawal,"§ 650l BGB"),(.advanceCap,"§ 650m Abs. 1 BGB"),
  (.interpretationOfDescription,"§ 650k Abs. 2 BGB"),(.constructionSchedule,"§ 650k Abs. 3 BGB"),
  (.consumerPerformanceSecurity,"§ 650m Abs. 2 und 3 BGB")]

private def scopeCase (id description : String) (c : DevelopmentContracts.Case) (claim : TitleClaim) : PackageCase :=
  let exclusions := checkedExclusions.zipIdx.map fun ((rule,label),index) =>
    action s!"exclusion-{index}" rule.source c.review.ref.subject
      (label ++ " ist im Bauträgervertrag durch § 650u Abs. 2 ausgeschlossen.")
      (c.workRuleExcluded c.review.ref rule)
  demo id description ([
    action "qualifies" contractSource c.review.ref.subject "Der bezeichnete Vertrag erfüllt die Voraussetzungen des Bauträgervertrags."
      c.qualifies,
    action "work-rules" constructionSource c.review.ref.subject "Die Vorschriften des Untertitels über den Werkvertrag sind für den Bau im Ausgangspunkt heranzuziehen."
      (c.constructionLaw c.review.ref),
    action "exclusion-catalogue" exclusionsSource c.review.ref.subject "In der bezeichneten Bauträgerkonstellation greift der Ausschlusskatalog für die Bauleistung."
      (c.exclusionsApply c.review.ref),
    action "purchase-rules" landSource (claim.claimId ++ " · " ++ claim.land)
      ("Für diesen Anspruch auf " ++ claim.right.label ++ " gelten die Kaufvorschriften.") (c.purchaseLaw claim)] ++ exclusions)

private def paymentCase (id description : String) (c : DevelopmentContracts.Case) (d : Demand)
    (p : RatePlan) (s : OrdinarySafeguards) (f : ProgressFile) : PackageCase :=
  let subject := c.review.ref.subject ++ " · " ++ d.installmentId
  let approved := ordinaryPayment c d p s f
  demo id description [
    action "plan" paymentSource subject "Vereinbarter Ratenplan hält Zahl, Zuordnung und Beträge der gewöhnlichen MaBV-Raten ein."
      (p.checked c),
    action "ordinary-payment" paymentSource subject
      s!"Die bezeichnete Forderung über {d.amountCents} Cent wird vom vereinbarten MaBV-Abschlag gedeckt."
      approved d.requestedAt.tick?]

private def securityCase (id description : String) (d : Demand) (s : AlternateSafeguards)
    (c : DevelopmentContracts.Case := ordinary) (rate : SecuredRate := alternative) : PackageCase :=
  let subject := d.contract.subject ++ " · " ++ d.installmentId
  demo id description [
    action "alternative-payment" paymentSource subject
      s!"Der vereinbarte abweichende Abschlag über {d.amountCents} Cent ist unter der bezeichneten Alternative nach § 7 MaBV zulässig."
      (alternativePayment c d rate s) d.requestedAt.tick?,
    action "consumer-security" paymentSource subject "Die Verbrauchersicherheit nach § 650m Abs. 2 und 3 ist für dieses Vorhaben gesondert zu prüfen."
      (consumerPerformanceSecurity c)]

def package : Package := ⟨"development-contract","Bauträgervertrag und Abschlagszahlungen nach §§ 650u–650v BGB",[
  scopeCase "ownership-transfer" "Das Unternehmen errichtet das Wohnhaus und schuldet aus demselben Vertrag die Übertragung des bezeichneten Grundstücks." ordinary title,
  scopeCase "building-right-established" "Der Vertrag umfasst die Errichtung des Hauses und die Bestellung eines Erbbaurechts." hereditary {title with right := .buildingRightEstablishment},
  scopeCase "building-right-transferred" "Die Firma schuldet den Umbau und die Übertragung des vorhandenen Erbbaurechts." {ordinary with
    activity := .conversion
    title := .duty {title with right := .buildingRightTransfer} .yes} {title with right := .buildingRightTransfer},
  scopeCase "comparable-conversion" "Das Werk umfasst den Umbau eines als vergleichbar beurteilten Gebäudes samt Eigentumsübertragung."
    {ordinary with activity := .conversion,site := .comparableBuilding .yes} title,
  scopeCase "building-only" "Der Vertrag enthält nach ausdrücklich vollständiger Prüfung allein die Bauleistung." {ordinary with title := .noDutyAfterReview} title,
  scopeCase "scope-open" "Ob die bezeichnete Halle im Sinne der Norm mit einem Haus vergleichbar ist, bleibt ungeklärt." {ordinary with site := .comparableBuilding .unknown} title,
  scopeCase "foreign-claim" "Der Vertrag enthält zusätzlich zur Errichtung eine Übertragungspflicht. Geprüft wird daneben eine hiervon verschiedene Eigentumsforderung." ordinary
    {title with claimId := "Abweichende Forderung"},
  paymentCase "ownership-first-share" "Der vollständige Ratenplan setzt für den Beginn der Erdarbeiten 30.000 Euro bei einer Vertragssumme von 100.000 Euro an. Eigentumsübertragung und Voraussetzungen der gewöhnlichen Sicherheit sind belegt."
    ordinary groundRequest plan secure progress,
  paymentCase "building-right-first-share" "Bei Bestellung eines Erbbaurechts werden für den Beginn der Erdarbeiten 20.000 Euro vereinbart und gefordert."
    hereditary {groundRequest with amountCents := 2000000} {plan with agreedTranches := [{ground with agreedCents := 2000000}]} secureBuildingRight progress,
  paymentCase "building-right-excess" "Bei Bestellung eines Erbbaurechts sind 30 Prozent der Vertragssumme für den Beginn der Erdarbeiten vereinbart und gefordert."
    hereditary groundRequest plan secureBuildingRight progress,
  paymentCase "ordinary-shell" "Die wirksame Vormerkung, alle Sicherungsvoraussetzungen und der beendete Rohbau tragen den vertragsgemäßen Abschlag über 28.000 Euro."
    ordinary request plan secure progress,
  paymentCase "dismissed-second-record" "Der Rohbau ist durch das erste Protokoll belegt. Ein angeblicher zweiter Protokollvorgang ist nachweislich ausgeblieben."
    ordinary request plan secure {progress with entries := dismissedShell :: progress.entries},
  paymentCase "redistributed-share" "Die Fensterleistung fällt im geprüften Vorhaben aus. Ihr Anteil wird auf die übrigen anfallenden Leistungen im Verhältnis ihrer Gewichte verteilt."
    ordinary {request with amountCents := 3111111} withoutWindows secure progress,
  paymentCase "redistributed-share-exceeded" "Bei gleichem Vorhaben ohne Fensterleistung liegt der vereinbarte Rohbaubetrag einen Cent über dem noch zulässigen vollen Centbetrag."
    ordinary {request with amountCents := 3111112} {withoutWindows with agreedTranches := [ground,{shell with agreedCents := 3111112}]} secure progress,
  paymentCase "seven-tranches" "Sieben vereinbarte kleine Abschläge sind vollständig verzeichnet. Die erste Rate wurde mit Beginn der Erdarbeiten fällig."
    ordinary {request with installmentId := Stage.groundworks.label,amountCents := 1} (multiple (allStages.take 7)) secure progress,
  paymentCase "eight-tranches" "Der vollständig verzeichnete Ratenplan enthält acht eigenständige Abschläge." ordinary
    {request with installmentId := Stage.groundworks.label,amountCents := 1} (multiple (allStages.take 8)) secure progress,
  paymentCase "same-stage-twice" "Zwei gesonderte Abschläge werden ausschließlich dem Beginn derselben Erdarbeiten zugeordnet." ordinary groundRequest repeated secure progress,
  paymentCase "no-agreement" "Der Rohbau ist erreicht und die Sicherungen sind vorhanden. Der konkret bezeichnete Abschlag wurde nachweislich nicht vereinbart."
    ordinary {request with agreementForDemandLegallyEstablished := .no} plan secure progress,
  paymentCase "source-date-open" "Die Sicherungslage und der Ratenplan sind belegt. Die zeitliche Anwendung der gespeicherten Verordnungsfassungen ist für den bezeichneten Vorgang offen."
    ordinary {request with pinnedOrdinancesApply := .unknown} plan secure progress,
  paymentCase "missing-register-entry" "Die Bauleistung ist erbracht. Eine Vormerkung an der vereinbarten Rangstelle ist nachweislich noch nicht eingetragen."
    ordinary request plan {secure with priorityNoticeProperlyEntered := .no} progress,
  paymentCase "other-title-registration" "Die beigefügte Vormerkung ist für einen anderen Anspruch desselben Bauträgervertrags eingetragen."
    ordinary request plan {secure with securedTitle := some {title with claimId := "Vormerkung andere Einheit"}} progress,
  paymentCase "no-relevant-encumbrances" "Für das konkret zugeordnete Vertragsobjekt sind vorrangige oder gleichrangige nicht übernommene Belastungen nach vollständiger Prüfung ausgeschlossen."
    ordinary request plan {secure with release := .noneAfterReview .yes} progress,
  paymentCase "monthly-proof-open" "Die Landesbaubehörde stellt die Bestätigung hier nicht aus. Die Monatsgrenze seit Eingang der Bauträgerbestätigung ist rechtlich noch nicht ermittelt."
    ordinary request plan {secure with permit := .developerConfirmation .yes .yes .yes none .unknown} progress,
  paymentCase "no-handover" "Das Haus ist bezugsfertig. Der Bauträger bietet die Zug-um-Zug-Besitzübergabe ausdrücklich nicht an."
    ordinary handoverRequest plan secure {progress with possessionOfferedInExchange := .no},
  paymentCase "same-progress-mark" "Rohbaufertigstellung und Forderung tragen dieselbe Zeitmarke. Ihre Reihenfolge ist ungeklärt."
    ordinary request plan secure {progress with entries := [progressed .shell "Ungeklärtes Rohbauprotokoll" 15]},
  securityCase "alternative-security" "Für den abweichend vereinbarten Abschlag liegt eine sämtliche erfassten Ansprüche deckende und wirksame Rückgewährsicherheit vor."
    {request with amountCents := 3100000} guaranteed,
  securityCase "security-partial" "Die Sicherheit erfasst nachweislich nur einen Teil der von § 7 MaBV erfassten Ansprüche."
    request {guaranteed with ground := .reimbursementSecurity .no .yes .yes},
  securityCase "alternative-public-waiver" "Für eine juristische Person des öffentlichen Rechts wurde der Verzicht in gesonderter Urkunde festgestellt."
    publicRequest separatePublicWaiver publicCase publicRate,
  securityCase "waiver-document-missing" "Der Auftraggeber ist öffentlich-rechtlich. Eine einschlägige gesonderte Verzichtsurkunde wurde nachweislich nicht abgegeben."
    publicRequest {separatePublicWaiver with ground := .separateWaiver .publicEntityOrPublicFund .no} publicCase publicRate,
  securityCase "private-buyer-no-public-waiver" "Die Bestellerin ist eine natürliche Person und Verbraucherin. Ein Dokument bezeichnet einen Verzicht für einen öffentlichen Haushalt."
    request {separatePublicWaiver with contract := site},
  securityCase "registered-merchant-consumer" "Die Bestellerin handelt hier privat. Sie ist zugleich als Kaufmann eingetragen, hat ihren Eintrag durch Registerauszug belegt und verzichtet in gesonderter Urkunde."
    request {guaranteed with ground := .separateWaiver (.merchant .yes .yes) .yes},
  demo "first-security-same-rate" "Die vereinbarte erste Zahlung für den Bau beginnt mit einer zulässigen Forderung über 30.000 Euro. Am nächsten Tag ist dieselbe Rate zur Zahlung fällig. Die Gesamtvergütung ist 100.000 Euro." [
    action "covered-first-rate" paymentSource ordinary.review.ref.subject "Die erste Abschlagsforderung entspricht der gewöhnlichen Ratenabrede und dem gesicherten Baufortschritt."
      (ordinaryPayment ordinary groundRequest plan secure progress) groundRequest.requestedAt.tick?,
    action "security-amount" paymentSource ordinary.review.ref.subject
      ((firstSecurity.numerator ordinary groundRequest plan secure progress).elim "Die zugeordnete Höhe der ersten Verbrauchersicherheit bleibt offen."
        (fun n => s!"Bei der ersten zugeordneten Zahlung sind {n}/100 Cent Fertigstellungssicherheit geschuldet."))
      (firstSecurity.supportedForOrdinaryRate ordinary groundRequest plan secure progress) (some firstSecurity.first.instalment.occasion.atTime)]
]⟩

end GermanLegalLean.BGB.DevelopmentContractCases
