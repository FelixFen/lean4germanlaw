import GermanLegalLean.Statutes.BGB.PartnershipPartnerLiability

namespace GermanLegalLean.BGB.PartnershipPartnerLiabilityCases

open PartnershipPartnerLiability
open PartnershipFormationAndSeat (Ref Formation ActualWill Members Company PublicParticipation)
open PartnershipChangesAndAssets (AssetPosition Continuance)
open PerformanceBreach (Occurrence)
open MortgageEstablishmentAndScope (Money)

private def event (name : String) (atTime : Tick) : Occurrence := ⟨name,atTime,.yes⟩
private def ref : Ref := ⟨"GbR Werkraum Elbhang","Gesellschaftsvertrag V15"⟩
private def ada := "Ada Fink"
private def bilal := "Bilal Frank"
private def chen := "Chen Liu"
private def creditor := "Nachlassunabhängige Gläubigerin Dinah Koch"
private def atTime : Tick := 410

private def formation : Formation :=
  ⟨ref,event "Gesellschaftsvertrag angenommen" 102,[ada,bilal],
    "Gemeinsamer Betrieb einer Reparaturwerkstatt",780,.yes,.yes,.yes⟩
private def externallyDirected : Company :=
  ⟨formation,.found (some ⟨ref,event "Wille zur echten Teilnahme am Rechtsverkehr" 112,
    .yes,.yes,.yes,.no,.unknown⟩),.found none⟩

private def outwardAct : PublicParticipation :=
  ⟨ref,event "Erstes gemeinsames Auftreten der Werkstatt" 126,
    ⟨ref,126,[ada,bilal],.yes⟩,.yes,.yes,.unknown⟩

private def matter : Matter := {company := externallyDirected, participation := .found (some outwardAct)}
private def outwardNotDocumented : Matter :=
  { matter with participation := .unknown }

private def withoutSeparateWill : Matter :=
  { matter with company.actual := .unknown }

private def onlyRegistered : Matter :=
  { withoutSeparateWill with
    participation := .unknown
    registration := .entered ⟨ref,.society,"Amtsgericht Elbtal","GsR 12",
      event "Eintragung dieser Gesellschaft ins Gesellschaftsregister" 133,.yes,.unknown,.yes,.yes,.unknown⟩ }

private def definitivelyNoOutwardExistence : Matter :=
  { withoutSeparateWill with
    participation := .found none
    registration := .notEntered ref .society 145 .yes
    historicalCoverage := ⟨.unknown,.found 145,.found 145⟩ }

private def claim : ClaimKey := ⟨ref,"Gesellschaftsschuld W91",creditor,"Bestimmte gemeinsame Hauptforderung W91"⟩

private def debtAt (atCreation : Tick) : Debt :=
  let formed : AssetPosition := ⟨ref,claim.obligation,event "Begründung der genau bezeichneten Gesellschaftsschuld" atCreation,
    .debtAgainstCompany creditor .yes,.yes,.yes,.yes,.yes⟩
  ⟨claim,formed,.stillExists ref atCreation .yes⟩

private def debt : Debt := debtAt 145
private def deferredDebt : Debt := debtAt 172
private def member (person : String) (when : Tick) (answer : Evidence := .yes) : MemberAt := ⟨ref,person,when,answer⟩

private def accrued (person : String) : Exposure :=
  ⟨debt,person,member person atTime,.existingMember (member person debt.created.atTime),⟨claim,atTime,.yes⟩,.statutory .yes⟩

private def adaExposure := accrued ada
private def bilalExposure := accrued bilal

private def aliasedOutsideAct : Matter :=
  { matter with participation := .found (some {outwardAct with action.name := debt.created.name}) }

private def admitted : Accession :=
  ⟨ref,chen,event " Tatsächlich wirksam gewordener Eintritt von Chen" 160,.yes,
    member chen 159 .no,member chen 160,.yes,.unknown⟩

private def laterMember (subject : Debt) : Exposure :=
  ⟨subject,chen,member chen atTime,.entrant admitted,⟨subject.key,atTime,.yes⟩,.statutory .yes⟩

private def fictiveAccession : Exposure :=
  { laterMember debt with route := .entrant { admitted with operativeMembershipAccession := .no } }

private def aliasAccession : Exposure :=
  { laterMember debt with route := .entrant { admitted with joined.name := debt.created.name } }

private def exclusion (person : String) : PrivateExclusion :=
  ⟨claim,person,"Spezifischer vertraglicher Haftungsausschluss W91",.yes,.yes⟩

private def externalAgreement : CreditorAgreement :=
  ⟨claim,ada,event "Gläubigerin schließt eigene wirksame Vereinbarung für W91" 290,atTime,.yes,.no⟩

private def limitedByExternalAgreement : Exposure :=
  { adaExposure with extentBasis := .creditorAgreement externalAgreement }

private def joint : JointAccount :=
  ⟨debt,[adaExposure,bilalExposure,laterMember debt],atTime,.yes⟩

private def amount (units : Nat) : Money := ⟨units,"EUR"⟩

private def paid (payer id : String) (when : Tick) (extent : MultipleObligors.Extent) : AccountingPayment :=
  ⟨claim,⟨claim.obligation,id,claim.creditor,payer,event (id ++ " tatsächliche Zahlung") when,
    .found when,.performance,extent,.yes⟩,member payer when⟩

private def firstPayment : AccountingPayment := paid bilal "Erfüllungsereignis mit Teilbetrag" 273 (.part 30000 "EUR")
private def wholeAfterPartial : AccountingPayment := paid ada "Vollständiger letzter Rest getilgt" 331 .whole

private def partialBalance : BalanceReview :=
  ⟨joint,amount 100000,[firstPayment],.yes,.yes⟩

private def fullyPaidExposures : List Exposure :=
  joint.positions.map fun row => { row with outstanding.stillLegallyOwedInThisExtent := .no }

private def fullyPaid : BalanceReview :=
  { partialBalance with
    joint.positions := fullyPaidExposures
    payments := [wholeAfterPartial,firstPayment] }

private def contradictedBalance : BalanceReview := { fullyPaid with joint := joint }

private def earlyPaymentByFuturePartner : BalanceReview :=
  let particular := paid chen "Frühere Zahlung Chen" 153 (.part 30000 "EUR")
  { partialBalance with payments := [{ particular with debtorAtLegalEvent := member chen 153 .no }] }

private def duplicate : BalanceReview := { partialBalance with payments := [firstPayment,firstPayment] }
private def paymentOutsideCase : BalanceReview :=
  { partialBalance with payments := [{firstPayment with key.company.agreement := "Forderung einer anderen Werkstatt"}] }

private def demand : Demand :=
  ⟨claim,ada,event "Belegte Inanspruchnahme genau dieser Person" 368,atTime,.yes⟩
private def defence : CompanyDefence := ⟨claim,"Konkrete Einrede im Rechtsverhältnis der Gesellschaft",ada,atTime,.defence,.yes,.yes⟩
private def discharged : Exposure := { adaExposure with outstanding.stillLegallyOwedInThisExtent := .no }
private def right : CompanyPower := ⟨claim,"Aufrechnungsrecht der Gesellschaft",ref,atTime,.setOff,.yes⟩
private def anotherRight : CompanyPower :=
  { right with rightId := "Gesondertes Gestaltungsrecht G12",kind := .other "Konkret eingeordnetes Gestaltungsrecht G12" .yes }
private def uncertainAnotherRight : CompanyPower :=
  { anotherRight with kind := .other "Konkret eingeordnetes Gestaltungsrecht G12" .unknown }

private def companyTitle : Title :=
  ⟨claim,"Konkreter Zwangsvollstreckungstitel T44",.company ref,event "Vollstreckungstitel T44 ergangen" 369,.yes⟩
private def personalTitle : Title := { companyTitle with directedAgainst := .partner ref ada }
private def seizeCompany : EnforcementQuestion :=
  ⟨claim,.company ref,"Zugeordnetes Werkstattkonto",atTime,.yes,.found (some companyTitle)⟩
private def seizePrivate : EnforcementQuestion :=
  ⟨claim,.partner ref ada,"Privatkonto von Ada Fink",atTime,.yes,.found (some companyTitle)⟩

private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxHeartbeats 60000000
set_option maxRecDepth 18000

theorem current_members_and_actual_new_member_bear_the_separately_checked_external_claim :
    (adaExposure.at matter atTime).established = true ∧
      (bilalExposure.at matter atTime).established = true ∧
      ((laterMember debt).at matter atTime).established = true ∧
      ((laterMember deferredDebt).at matter atTime).established false = true ∧
      (fictiveAccession.at matter atTime).established false = true ∧
      openGuard (adaExposure.at outwardNotDocumented atTime) = true ∧
      (aliasAccession.at matter atTime).gaps.any (·.evidence == .disputed) = true := by decide +kernel

theorem actual_outward_participation_or_registration_suffices_without_a_separate_will_file :
    (adaExposure.at withoutSeparateWill atTime).established = true ∧
      (adaExposure.at onlyRegistered atTime).established = true ∧
      openGuard (adaExposure.at {withoutSeparateWill with participation := .unknown} atTime) = true ∧
      (adaExposure.at {onlyRegistered with registration := .unknown} atTime).established = false ∧
      (adaExposure.at definitivelyNoOutwardExistence atTime).established false = true ∧
      (adaExposure.at aliasedOutsideAct atTime).gaps.any (·.evidence == .disputed) = true := by decide +kernel

theorem a_creditor_agreement_changes_only_its_precise_personal_claim_extent :
    (limitedByExternalAgreement.statutoryOutstanding matter atTime).established = true ∧
      (limitedByExternalAgreement.at matter atTime).established false = true ∧
      ((exclusion ada).ineffectiveFor limitedByExternalAgreement matter atTime).established = true ∧
      openGuard ({adaExposure with extentBasis := .creditorAgreement {externalAgreement with partner := bilal}}.at matter atTime) = true ∧
      openGuard ({adaExposure with extentBasis := .unknown}.at matter atTime) = true ∧
      ({adaExposure with extentBasis := .creditorAgreement {externalAgreement with thisExactExtentRemainsPersonallyOwed := .yes}}.at matter atTime).established = true := by decide +kernel

theorem genuine_joint_partial_payment_reduces_the_single_remaining_amount :
    (partialBalance.remaining matter == some (amount 70000)) = true ∧
      (fullyPaid.remaining matter == some (amount 0)) = true ∧
      (duplicate.remaining matter == none) = true ∧
      (duplicate.accounted matter).gaps.any (·.evidence == .disputed) = true ∧
      (earlyPaymentByFuturePartner.remaining matter == none) = true ∧
      (paymentOutsideCase.remaining matter == none) = true ∧
      (contradictedBalance.accounted matter).gaps.any (·.evidence == .disputed) = true := by decide +kernel

theorem the_agreements_only_lose_effects_against_the_bound_third_party :
    ((exclusion ada).ineffectiveFor adaExposure matter atTime).established = true ∧
      ((exclusion chen).ineffectiveFor (laterMember debt) matter atTime).established = true ∧
      ((exclusion ada).ineffectiveFor (laterMember debt) matter atTime).established false = true ∧
      ({ exclusion ada with creditorIsThirdPartyToTheClause := .no }.ineffectiveFor
        adaExposure matter atTime).established false = true := by decide +kernel

theorem corporate_defences_and_the_precise_subsisting_powers_have_independent_evidence :
    (defence.usable demand adaExposure matter).established = true ∧
      (defence.usable demand discharged matter).established = true ∧
      ({ defence with independentOfThatPersonsPrivateStatus := .no }.usable demand adaExposure matter).established false = true ∧
      ({ defence with claim.obligation := "Andere Verbindlichkeit" }.usable demand adaExposure matter).established false = true ∧
      (right.partnerMayWithhold demand adaExposure matter).established = true ∧
      ({ right with kind := .avoidance }.partnerMayWithhold demand adaExposure matter).established = true ∧
      ({ right with stillExistsInAnsehungOfThisExactDebt := .no }.partnerMayWithhold demand adaExposure matter).established false = true ∧
      (anotherRight.partnerMayWithhold demand adaExposure matter).established = true ∧
      openGuard (uncertainAnotherRight.partnerMayWithhold demand adaExposure matter) = true := by decide +kernel

theorem distinct_enforcement_targets_cannot_be_interchanged_by_personal_joint_liability :
    (adaExposure.at matter atTime).established = true ∧
      (seizeCompany.companyTitleRequirementMet matter).established = true ∧
      (seizePrivate.companyTitleCannotReachPartner matter).established = true ∧
      ({ seizeCompany with attempted := .found (some personalTitle) }.companyTitleRequirementMet matter).established false = true ∧
      ({ seizePrivate with attempted := .found (some personalTitle) }.companyTitleCannotReachPartner matter).established false = true ∧
      openGuard ({ seizeCompany with attempted := .unknown }.companyTitleRequirementMet matter) = true := by decide +kernel

private def row (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"GBR721-" ++ id,description,findings,some atTime,(findings.flatMap (·.guard.premises)).eraseDups,
    ["Die zeitlich und persönlich bezeichneten Rollen, Dokumente und offenen Forderungen werden in einem synthetischen Fall jeweils eigens festgestellt. Die vollstreckungsrechtliche Auswertung betrifft den Titelausschnitt des § 722."]⟩

def cases : List PackageCase := [
  row "TWO-CURRENT-PARTNERS-AND-SINGLE-REMAINING-DEBT"
    "Zwei Gesellschafter waren bei Begründung der Forderung Mitglieder. Eine feststehende Zahlung von 300 Euro wird beiden auf die gemeinsame Schuld von 1.000 Euro angerechnet."
    [adaExposure.finding matter atTime,bilalExposure.finding matter atTime,partialBalance.finding matter],
  row "PAYMENT-OF-ALL-REMAINING-AMOUNTS"
    "Teilzahlung und anschließende Vollerfüllung betreffen dieselbe Gesellschaftsschuld. Die fortbestehende Beteiligung der geprüften Personen und das Erlöschen der Forderung werden getrennt ausgewertet."
    [fullyPaid.finding matter,discharged.finding matter atTime],
  row "DUPLICATED-PAYMENT-IS-DISPUTED"
    "Dieselbe bestätigte Teilzahlung wird zweimal in derselben Rechnung ausgewiesen."
    [duplicate.finding matter],
  row "FUTURE-MEMBER-WAS-NOT-YET-OBLIGOR-IN-THAT-ROLE"
    "Die aktuelle Gesellschafterstellung beweist für sich keine Zahlung als Gesamtschuldner in der zuvor bestätigten Zeit ohne Mitgliedschaft."
    [earlyPaymentByFuturePartner.finding matter],
  row "MISSING-OUTWARD-EXISTENCE-EVIDENCE"
    "Gesellschaftsvertrag und äußere Zielsetzung sind belegt. Ein Datenbeleg für tatsächliches Auftreten oder schon wirksame Eintragung fehlt."
    [adaExposure.finding outwardNotDocumented atTime],
  row "ACTUAL-CONSENTED-ACT-AND-REGISTRATION-ARE-ALTERNATIVE-OUTWARD-PATHS"
    "Für eine Fallakte ist der einstimmig getragene erste Außenakt und für die andere nur die tatsächlich wirksame Eintragung nachgewiesen. Der gesonderte gemeinsame Wille ist jeweils offen."
    [adaExposure.finding withoutSeparateWill atTime,adaExposure.finding onlyRegistered atTime],
  row "FULLY-REVIEWED-ABSENCE-OF-OUTWARD-ESTABLISHMENT"
    "Eine vollständig geprüfte Geschichte bis zur behaupteten Schuldbegründung schließt beide rechtlichen Wege des Außenbeginns ausdrücklich aus."
    [adaExposure.finding definitivelyNoOutwardExistence atTime],
  row "OUTWARD-ACT-AND-DEBT-USE-THE-SAME-IDENTIFIER-FOR-DISTINCT-EVENTS"
    "Ein feststehender Außenakt und die erst später wirksam begründete Schuld verwenden dieselbe Ereigniskennung für zwei Zeiten."
    [adaExposure.finding aliasedOutsideAct atTime],
  row "CREDITOR-AGREEMENT-BINDS-THIS-CREDITOR-FOR-THIS-PERSON-AND-SCOPE"
    "Die Gläubigerin hat persönlich und wirksam vereinbart, dass die Gesellschafterin im hier geprüften Leistungsumfang nicht haftet."
    [limitedByExternalAgreement.statutoryFinding matter atTime,limitedByExternalAgreement.finding matter atTime],
  row "MISSING-ASSESSMENT-OF-A-CREDITOR-AGREEMENT"
    "Die persönliche Haftung dem gesetzlichen Ausgangspunkt nach ist belegt. Ob für den derzeit geforderten Umfang eine wirksame Außenabrede gilt, bleibt offen."
    [adaExposure.statutoryFinding matter atTime,{adaExposure with extentBasis := .unknown}.finding matter atTime],
  row "EXACT-CURRENT-PARTNER-EXCLUSION-INEFFECTIVE-AGAINST-THE-THIRD-PARTY"
    "Der im konkreten Vertrag bezeichnete Haftungsausschluss betrifft exakt diesen persönlich haftenden Gesellschafter. Die geltend machende Gläubigerin ist hinsichtlich der Vereinbarung Dritte."
    [(exclusion ada).finding adaExposure matter atTime],
  row "ACTUAL-ACCESSION-ON-A-FORMER-DEBT"
    "Die Gesellschaft war bereits wirksam verpflichtet, als der dritte Gesellschafter tatsächlich eintrat. Derselbe Anspruch und ein für diesen Fall ausdrücklich vereinbarter Haftungsausschluss werden geprüft."
    [(laterMember debt).finding matter atTime,(exclusion chen).finding (laterMember debt) matter atTime],
  row "LATER-DEBT-IS-NOT-COVERED-BY-PRE-ENTRY-PATH"
    "Der tatsächliche Eintritt ist belegt. Die in der geprüften Anspruchsakte bezeichnete Verbindlichkeit wurde erst danach begründet."
    [(laterMember deferredDebt).finding matter atTime],
  row "ACTUAL-ENTRY-EXCLUDED"
    "Der behauptete Eintritt ist rechtlich in der Akte ausdrücklich ausgeschlossen."
    [fictiveAccession.finding matter atTime],
  row "ONE-EVENT-ID-FOR-TWO-DISTINCT-ACTS"
    "Dieselbe Ereigniskennung wird als tatsächlicher Beitritt und Begründung der Verbindlichkeit gebraucht."
    [aliasAccession.finding matter atTime],
  row "PARTNER-CAN-RAISE-COMPANY-DEFENCE"
    "Die konkret in Anspruch genommene Person kann die gegenüber der Gesellschaft beurteilte und auf denselben Anspruch begrenzte Einrede erheben."
    [defence.finding demand adaExposure matter],
  row "DEFENCE-SURVIVES-DISPUTE-ABOUT-CURRENT-OUTSTANDING"
    "Die konkret in Anspruch genommene Person kann die Abwehrposition aus der Gesellschaftssphäre auch bei bereits feststehendem Wegfall des ursprünglich begründeten Anspruchs geltend machen."
    [defence.finding demand discharged matter],
  row "PERSONAL-OR-FOREIGN-DEFENCE"
    "Eine behauptete Abwehrposition betrifft nur einen persönlichen Grund oder eine fremde Verbindlichkeit."
    [{defence with independentOfThatPersonsPrivateStatus := .no}.finding demand adaExposure matter,
     {defence with claim.obligation := "Andere Verbindlichkeit"}.finding demand adaExposure matter],
  row "SET-OFF-AND-OTHER-CURRENT-WITHHOLDING-POWERS"
    "Die Gesellschaft hat ein Aufrechnungsrecht und ein anderes genau bezeichnetes Gestaltungsrecht, das bei Ausübung für diese Forderung zur Leistungsverweigerung berechtigt."
    [right.finding demand adaExposure matter,anotherRight.finding demand adaExposure matter],
  row "NOT-YET-RESOLVED-OTHER-POWER"
    "Die gesetzliche Folge der Ausübung des konkret bezeichneten sonstigen Gestaltungsrechts ist in der Akte noch nicht belegt."
    [uncertainAnotherRight.finding demand adaExposure matter],
  row "DISCONTINUED-POWER"
    "Das in der Vergangenheit konkret zugeordnete Gestaltungsrecht besteht in der Akte ausdrücklich nicht mehr."
    [{right with stillExistsInAnsehungOfThisExactDebt := .no}.finding demand adaExposure matter],
  row "COMPANY-TITLE-AND-PRIVATE-ACCOUNT"
    "Bei derselben Forderung liegen eine positive persönliche Haftungsprüfung und ein Titel gerade gegen die Gesellschaft vor. Die beiden Vermögensziele werden getrennt beurteilt."
    (adaExposure.finding matter atTime :: seizeCompany.findings matter ++ seizePrivate.findings matter),
  row "A-PERSONAL-TITLE-DOES-NOT-SATISFY-THE-COMPANY-TITLE-REQUIREMENT"
    "Die vorgesehene Vollstreckung betrifft Gesellschaftsvermögen. Der tatsächlich vorgelegte Titel richtet sich allein gegen die Gesellschafterin."
    ({seizeCompany with attempted := .found (some personalTitle)}.findings matter),
  row "UNKNOWN-WRIT"
    "Die Quelle eines möglichen konkreten Vollstreckungstitels ist noch nicht vorgelegt."
    ({seizeCompany with attempted := .unknown}.findings matter)]

def package : Package := ⟨"partnership-partner-liability",
  "Persönliche Gesellschafterhaftung, Gegenrechte und Vollstreckungstitel",cases⟩

end GermanLegalLean.BGB.PartnershipPartnerLiabilityCases
