import GermanLegalLean.Statutes.BGB.SimplifiedModernisationRent

namespace GermanLegalLean.BGB.SimplifiedModernisationRentCases

open SimplifiedModernisationRent
open AvoidanceGrounds (Moment)
open ModernisationRentIncrease (CostLedger FundingLedger FundingPosition)
open ModernisationRentIncrease.Examples
  (point date tick key project lease scope scopeAt receiptOfPlan actualStart ordinaryDay extendedDay durable works regular baseIncrease noticeFor)
open ModernisationRentDeclaration (Declaration PreviousAnnouncement)
open ResidentialRentAgreements (Scope ProtectedRentClause)
open Std.Internal (mkRat)

def priorCosts : EarlierCosts :=
  ⟨key,"Frühere Heizungsmodernisierung R12",.subsidised559e,.occurred (point 2026 9 8),.found 300000,.yes,.yes⟩

def budget : FiveYearBudget :=
  ⟨key,baseIncrease.id,point 2027 8 14,date 2022 8 14,.yes,[priorCosts],.yes⟩

private def attributed (amount : Nat) : CostLedger :=
  ⟨project,.found amount,.yes,[⟨key.thing,amount,.unknown⟩],.yes,.yes⟩

def coversCost : FundingPosition :=
  ⟨project,"Projektbezogener Zuschuss B3",.forApartment key.thing .yes,
    .coversCost .grantFromStateFinancialInstitution 30000 .yes⟩

private def paidRunning : FundingPosition :=
  ⟨project,"Laufende Kostenhilfe R4",.forApartment key.thing .yes,.runningAmount .publicBudget 2000 .yes⟩

private def lowInterest : FundingPosition :=
  ⟨project,"Zinsverbilligung I5",.forApartment key.thing .yes,
    .subsidisedInterest ⟨.publicBudget,50000,100,500,point 2027 7 18,.yes,.yes,.yes⟩⟩

private def unclearInterest : FundingPosition :=
  {lowInterest with kind :=
    .subsidisedInterest ⟨.publicBudget,50000,100,500,point 2027 7 18,.yes,.unknown,.yes⟩}

def funds : FundingLedger := ⟨project,[coversCost,paidRunning,lowInterest],.yes⟩

private def originalPlan : ModernisationNotice.Review :=
  {regular.hardship.dossier.review with
    assessment := receiptOfPlan
    beginning := .projected (.found actualStart.day) .yes
    increaseRoute := .simplified559c}

private def notice : ModernisationNotice.Notice :=
  let original := noticeFor 5500
  {original with content := {original.content with
    simplifiedProcedureDisclosed := .yes
    futureOperatingCostsLegallyDisclosed := .no}}

def announced : ModernisationRentIncrease.Review :=
  {regular with hardship.dossier := {
    regular.hardship.dossier with
    review := {regular.hardship.dossier.review with increaseRoute := .simplified559c}
    announcement := .recorded ⟨notice,originalPlan,.yes,.yes⟩}}

private def previousOrdinaryNotice : ModernisationFollowUp.Announcement :=
  ⟨noticeFor 5500,{originalPlan with increaseRoute := .ordinary559},.yes,.yes⟩

def ordinary : Review :=
  ⟨{announced with costs := attributed 1050000,funding := funds},.ordinary,budget,.found 700000,.yes,.yes,.yes⟩

def fullCeiling : Review :=
  {ordinary with budget.prior := [],claimedGrossCents := .found 1000000}

private def incorrectlyOverClaimed : Review := {ordinary with claimedGrossCents := .found 700001}
private def pastOutside : EarlierCosts := {priorCosts with actualIncreaseAt := .occurred (point 2022 8 14)}
private def earlierProposal : EarlierCosts := {priorCosts with actualIncreaseAt := .absent,legallyIncreasedThisRent := .no}
private def incompleteOverCap : Review :=
  {incorrectlyOverClaimed with budget.allPotentiallyRelevantIncreasesRecorded := .unknown}
private def sameCostTwice : Review := {ordinary with budget.prior := [priorCosts,priorCosts]}
private def opposedCostAmounts : Review :=
  {ordinary with budget.prior := [priorCosts,{priorCosts with previouslyClaimedModernisationCents := .found 350000}]}
private def historicOrdinaryNotice : Review :=
  {ordinary with base.hardship.dossier.announcement := .recorded previousOrdinaryNotice}

private def withEarlier : EarlierCosts → Review :=
  fun evidence => {fullCeiling with budget.prior := [evidence]}

private def unresolved (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := unresolved g && g.gaps.any (·.evidence == .disputed)

def ordinaryHeat : Review :=
  {ordinary with base.works.inThisBuildingForCommissioningHeating := .yes}

private def specialWork : ModernisationRentIncrease.Works :=
  {works with measure.heating := .installed .yes,inThisBuildingForCommissioningHeating := .yes}

private def specialFunding : FundingLedger := ⟨project,[coversCost],.yes⟩

def special : SubsidisedHeatingRent.Review := ⟨
  specialWork,{baseIncrease with monthlyCents := .found 4200},⟨project,.yes,.yes,.yes⟩,
  ⟨attributed 900000,⟨project,.found 0,.unknown,.yes,.unknown⟩,.absent .yes⟩,specialFunding,
  {regular.caps with earlier := []},announced.hardship,.onlySpecial .yes,.yes⟩

def specialReview (calculation : HeatingCalculation) : Review :=
  ⟨special.declarationInputs,.correspondingHeating special calculation,
    {budget with prior := []},.found 900000,.yes,.yes,.yes⟩

private def pumpBasisUnknown : Review :=
  {specialReview (.flatThirty .yes) with
    route := .correspondingHeating {special with costs.pumpShare := .unknown} (.flatThirty .yes)}

private def independentGrant : Review :=
  let actual := {special with funding.components := [coversCost,unclearInterest]}
  {specialReview (.flatThirty .yes) with route := .correspondingHeating actual (.flatThirty .yes)}

def given := point 2027 8 4
def received := point 2027 8 14
def previousNotice : PreviousAnnouncement := ⟨.yes⟩

def declaration : SimplifiedDeclaration := ⟨
  ⟨project,baseIncrease.id,key.landlord,key.tenant,.occurred given,.occurred received,
    some (.assessed ⟨baseIncrease.id,key.tenant,⟨tick given,tick received,.yes,.yes⟩,.yes⟩),
    durable,.yes,.yes,.specificToTheWorks⟩,.yes,.yes⟩

def priorDemand : PreviousSimplifiedDemand :=
  ⟨key,"Alte vereinfachte Erhöhung A9",.occurred (point 2026 8 14),.yes⟩

def newDemand (when : Moment := received) (route : EarlierRoute := .ordinary559) : NewDemand :=
  ⟨project,baseIncrease.id,route,.occurred when⟩

def simpleBar : BarFile := ⟨key,[⟨priorDemand,none,none,.yes⟩],.yes⟩

def unnamedException : BarFile :=
  {simpleBar with entries := [⟨priorDemand,none,none,.unknown⟩]}

def mandated : MandatoryException := ⟨priorDemand.id,project,.yes,.no,.no⟩

def legalDuty (m : MandatoryException) : BarFile :=
  {simpleBar with entries := [⟨priorDemand,some m,none,.yes⟩]}

def resolution (when : Moment) : OwnersException :=
  ⟨priorDemand.id,project,"Beschluss Eigentümerversammlung B34",.occurred when,.yes⟩

def ownerVote (when : Moment) : BarFile :=
  {simpleBar with entries := [⟨priorDemand,none,some (resolution when),.yes⟩]}

private def future := point 2032 1 1

def laterScope : Scope :=
  let later := scopeAt future
  {later with residential.lease := {lease with asOf := tick future,period.observedThrough := tick future}}

private def otherBar : BarRecord :=
  ⟨⟨key,"Weitere vereinfachte Erhöhung B11",.occurred (point 2026 11 18),.yes⟩,none,none,.yes⟩

private def inconsistentReceipt : BarFile :=
  {simpleBar with entries := simpleBar.entries ++
    [⟨{priorDemand with access := .occurred (point 2020 8 1)},none,none,.yes⟩]}

private def clause : ProtectedRentClause :=
  ⟨⟨key,"Fristverkürzung",key.landlord,key.tenant,baseIncrease.rentComponent,.occurred (point 2027 1 1),.yes⟩,.yes⟩

set_option maxHeartbeats 20000000
set_option maxRecDepth 8192

theorem gross_cost_ceiling_and_prior_actual_increases_are_calculated_separately :
    (fullCeiling.costRoom scope).1.established = true ∧
    ({fullCeiling with claimedGrossCents := .found 1000001}.costRoom scope).1.established false = true ∧
    (ordinary.costRoom scope).2 = some 700000 ∧
    (incorrectlyOverClaimed.costRoom scope).1.established false = true ∧
    ((withEarlier pastOutside).costRoom scope).1.established = true ∧
    ((withEarlier earlierProposal).costRoom scope).1.established = true ∧
    unresolved ((withEarlier {priorCosts with legallyIncreasedThisRent := .unknown}).costRoom scope).1 = true :=
  by decide

theorem lower_and_exact_cost_bounds_use_each_prior_increase_once :
    (incompleteOverCap.costRoom scope).1.established false = true ∧
    (incompleteOverCap.costRoom scope).2 = none ∧
    (sameCostTwice.costRoom scope).2 = some 700000 ∧
    sameCostTwice.annualQuote scope = some (mkRat 34800 1) ∧
    disputed (opposedCostAmounts.costRoom scope).1 = true :=
  by decide

theorem flat_maintenance_and_retained_funding_adjust_the_quote_independently :
    (ordinary.baseAfterMaintenance scope).2 = some (mkRat 490000 1) ∧
    ordinary.annualQuote scope = some (mkRat 34800 1) ∧
    ({ordinary with base.funding.components := funds.components ++ [lowInterest]}.annualQuote scope) =
      some (mkRat 34800 1) ∧
    (ordinary.hardshipDisplaced scope).established = true ∧
    (ordinaryHeat.hardshipApplies scope).established = true ∧
    (ordinaryHeat.hardshipDisplaced scope).established false = true ∧
    unresolved ({ordinaryHeat with base.hardship.completeForTheseConsequences := .unknown}.hardshipCleared scope) = true :=
  by decide

theorem special_profiles_change_the_calculation_and_leave_an_unselected_route_open :
    ((specialReview (.flatThirty .yes)).costRoom scope).1.established = true ∧
    (specialReview (.flatThirty .yes)).annualQuote scope = some (mkRat 60000 1) ∧
    (specialReview (.retain559eDeduction .yes)).annualQuote scope = some (mkRat 73500 1) ∧
    (specialReview .openInterpretation).annualQuote scope = none ∧
    ((specialReview .openInterpretation).hardshipApplies scope).established = true ∧
    (pumpBasisUnknown.costRoom scope).1.established = true ∧ pumpBasisUnknown.annualQuote scope = none ∧
    independentGrant.annualQuote scope = some (mkRat 60000 1) :=
  by decide

theorem known_announcement_and_separate_declaration_determine_the_formal_start :
    (ordinary.noticeComplies previousNotice scope).established = true ∧
    (declaration.formallyComplies ordinary scope).established = true ∧
    declaration.commencement previousNotice ordinary scope = some ordinaryDay ∧
    declaration.commencement previousNotice
      {ordinary with base.hardship.dossier.announcement := .confirmedAbsent} scope = some extendedDay ∧
    (historicOrdinaryNotice.noticeComplies previousNotice scope).established false = true ∧
    declaration.commencement previousNotice historicOrdinaryNotice scope = some extendedDay ∧
    ({declaration with saysCalculatedUsingSimplifiedProcedure := .no}.formallyComplies ordinary scope).established false = true ∧
    ({declaration with original.access := none}.commencement previousNotice ordinary scope) = none ∧
    (ordinary.protectedClause clause scope).supported = true :=
  by decide

theorem five_year_bar_distinguishes_receipt_chronology_successive_routes_and_missing_knowledge :
    (simpleBar.blocks (newDemand received) scope).established = true ∧
    (simpleBar.blocks (newDemand received .subsidised559e) scope).established = true ∧
    ({simpleBar with completeForAllPotentiallyBlockingSimplifiedDemands := .unknown}.blocks
      (newDemand received .simplified559c) scope).established false = true ∧
    (simpleBar.blocks (newDemand (point 2031 8 14)) laterScope).established = true ∧
    (simpleBar.blocks (newDemand (point 2031 8 15)) laterScope).established false = true ∧
    unresolved (simpleBar.blocks (newDemand (point 2026 8 14)) scope) = true ∧
    unresolved (unnamedException.blocks (newDemand received) scope) = true ∧
    disputed (inconsistentReceipt.blocks (newDemand received) scope) = true ∧
    ({inconsistentReceipt with entries := otherBar :: inconsistentReceipt.entries}.blocks
      (newDemand received) scope).established = true :=
  by decide

theorem exceptions_are_tied_to_the_exact_demand_and_do_not_cancel_another_bar :
    ((legalDuty mandated).blocks (newDemand received) scope).established false = true ∧
    ((legalDuty {mandated with landlordKnewTheRequirementWhenMakingEarlierDemand := .yes}).blocks
      (newDemand received) scope).established = true ∧
    unresolved ((legalDuty {mandated with landlordOughtToHaveKnownAtEarlierDemand := .unknown}).blocks
      (newDemand received) scope) = true ∧
    ((ownerVote (point 2028 8 14)).blocks (newDemand (point 2028 8 20)) laterScope).established = true ∧
    ((ownerVote (point 2028 8 15)).blocks (newDemand (point 2028 8 20)) laterScope).established false = true ∧
    ({legalDuty mandated with entries := (legalDuty mandated).entries ++ [otherBar]}.blocks
      (newDemand received) scope).established = true :=
  by decide

private def assessment (id story : String) (r : Review) (d : SimplifiedDeclaration := declaration) : PackageCase :=
  ⟨"MRC-" ++ id,story,r.rules scope (some d) (some previousNotice) ++ [r.protectedClause clause scope],
    scope.atTime.tick?,[],[]⟩

private def bar (id story : String) (record : BarFile) (claim : NewDemand := newDemand received)
    (s : Scope := scope) : PackageCase :=
  ⟨"MRC-" ++ id,story,record.rules claim s,s.atTime.tick?,[],[]⟩

def package : Package := ⟨"simplified-modernisation-rent","Kostenrahmen und Sperrfrist des vereinfachten Modernisierungsverfahrens",[
  assessment "GROSSRAHMEN" "Die geltend gemachten 7.000 Euro treffen auf 3.000 Euro frühere geltend gemachte Kosten einer wirksamen Erhöhung nach § 559e. Die Pauschale lässt 4.900 Euro übrig; ein Kostenzuschuss von 300 Euro und laufende Mittel von jährlich 20 Euro ergeben eine Jahresquote von 348 Euro." ordinary,
  assessment "EURO-GRENZE" "Ohne berücksichtigungsfähige frühere Erhöhung erreichen 10.000 Euro geltend gemachte Vorkosten die gesetzliche Obergrenze." fullCeiling,
  assessment "VERBRAUCHTER-RAHMEN" "Ein zusätzlicher Cent überschreitet nach der früheren Erhöhung den noch verfügbaren Rahmen, obwohl der ungekürzte aktuelle Betrag unter 10.000 Euro bleibt." incorrectlyOverClaimed,
  assessment "BEKANNTE-MINDESTSUMME" "Weitere Altfälle sind nicht vollständig geprüft. Bereits die sicher feststehenden Vorkosten schließen die geltend gemachten weiteren Kosten aus."
    incompleteOverCap,
  assessment "IDENTISCHER-KOSTENBELEG" "Dieselbe frühere Erhöhung ist zweimal mit identischem Kosten- und Zeitbeleg erfasst. Sie verbraucht nur einmal 3.000 Euro."
    sameCostTwice,
  assessment "WIDERSPRECHENDE-VORKOSTEN" "Dieselbe frühere Erhöhung ist gleichzeitig mit 3.000 Euro und mit 3.500 Euro geltend gemachten ursprünglichen Kosten erfasst."
    opposedCostAmounts,
  assessment "NUR-FRUEHERER-VORSCHLAG" "Für die alte Modernisierung wurde keine tatsächliche Erhöhung bewirkt. Sie verbraucht keinen Kostenrahmen." (withEarlier earlierProposal),
  assessment "UNBELEGTE-FRUEHERE-WIRKUNG" "Ob die frühere Erhöhung in diesem Mietverhältnis tatsächlich wirksam wurde, ist für die Budgetrechnung nicht belegt."
    (withEarlier {priorCosts with legallyIncreasedThisRent := .unknown}),
  assessment "HEIZUNGSHAERTE" "Der Vermieter erneuert die konkret im Gebäude in Betrieb zu nehmende Heizungsanlage. Ein Nachweis der vollständigen Härteakte fehlt."
    {ordinaryHeat with base.hardship.completeForTheseConsequences := .unknown},
  assessment "SPEZIAL-PAUSCHALE" "Qualifizierte Fördermittel und die konkrete Heizungsmaßnahme sind belegt. Die gekennzeichnete Modelllesart verwendet die 30-Prozent-Pauschale."
    (specialReview (.flatThirty .yes)),
  assessment "SPEZIAL-EIGENER-ABZUG" "Dieselbe Förderakte verwendet die gekennzeichnete Lesart mit gesonderter Erhaltungsberechnung nach § 559e Abs. 2."
    (specialReview (.retain559eDeduction .yes)),
  assessment "SPEZIAL-AUSLEGUNG-OFFEN" "Die konkrete Wahl des besonderen Verfahrens ist bestätigt. Die entsprechende Verknüpfung der beiden Erhaltungsregeln bleibt zu beurteilen."
    (specialReview .openInterpretation),
  assessment "SPEZIAL-WAERMEPUMPENGRUNDLAGE-OFFEN" "Das 30-Prozent-Profil ist gewählt. Ob ein zusätzlicher Wärmepumpenabzug an der Kostenbasis greift, bleibt gesondert offen."
    pumpBasisUnknown,
  assessment "HEIZUNGSZUSCHUSS-TRAEGT-EIGENSTAENDIG" "Ein eigenständiger öffentlicher Zuschuss genügt für den Nachweis der Inanspruchnahme. Die Zinsermäßigung eines weiteren Darlehens ist unvollständig erfasst."
    independentGrant,
  assessment "ERKLAERUNG-OHNE-VERFAHRENSANGABE" "Rechenakte und ursprüngliche Ankündigung liegen vor, doch das tatsächliche Erhöhungsschreiben nennt das vereinfachte Verfahren ausdrücklich nicht."
    ordinary {declaration with saysCalculatedUsingSimplifiedProcedure := .no},
  assessment "FEHLENDE-ANKUENDIGUNG" "Für eine nachweislich nicht angekündigte Maßnahme ergibt die Prüfung des Zugangs und der gesetzlichen Erklärungspflicht die längere Frist."
    {ordinary with base.hardship.dossier.announcement := .confirmedAbsent},
  assessment "HISTORISCHER-VERFAHRENSHINWEIS-FEHLT" "Das ursprünglich zugegangene Schreiben bezeichnet die geplante vereinfachte Erhöhung nicht. Eine spätere Bezeichnung ersetzt diesen Inhalt bei der Prüfung der vereinfachten Ankündigung nicht."
    historicOrdinaryNotice,
  bar "SPERRE-NORMAL" "Eine neue ordentliche Erhöhung wird während der fünf Jahre nach Zugang der früheren vereinfachten Erklärung verlangt. Beide Ausnahmen sind ausgeschlossen." simpleBar,
  bar "SPERRE-FOERDERFALL" "Eine spätere Heizungsmodernisierung mit Fördermitteln soll nach § 559e geltend gemacht werden. Sie fällt ebenfalls in die Sperrzeit."
    simpleBar (newDemand received .subsidised559e),
  bar "TAG-NACH-SPERRFRIST" "Erst die neue Erklärung am Tag nach Ablauf der vollen fünf Jahre liegt außerhalb der Sperre."
    simpleBar (newDemand (point 2031 8 15)) laterScope,
  bar "GLEICHE-ERKLAERUNG-WIDERSPRECHENDE-ZUGAENGE" "Verschiedene Zugangstage derselben alten Erklärung würden die weitere Erhöhung einmal sperren und einmal nicht. Der Altakt bleibt streitig."
    inconsistentReceipt,
  bar "PFLICHT-UNVORHERSEHBAR" "Für genau diese spätere Maßnahme besteht eine gesetzliche Pflicht, die der Vermieter beim früheren Verlangen weder kannte noch kennen musste."
    (legalDuty mandated),
  bar "PFLICHT-MOGLICHERWEISE-ERKENNBAR" "Eine spätere Pflicht steht fest. Ob sie der Vermieter bereits kennen musste, bleibt offen."
    (legalDuty {mandated with landlordOughtToHaveKnownAtEarlierDemand := .unknown}),
  bar "WEG-BESCHLUSS-FRISTAUSGANG" "Die Eigentümer beschließen die Arbeiten nach Ablauf der vollen zwei Jahre seit Zugang der früheren Erhöhung."
    (ownerVote (point 2028 8 15)) (newDemand (point 2028 8 20)) laterScope,
  bar "WEG-BESCHLUSS-ZU-FRUEH" "Die Eigentümer fassen den Beschluss einen Tag vor dem gewählten gesetzlichen Zuschnitt der Zweijahresgrenze."
    (ownerVote (point 2028 8 14)) (newDemand (point 2028 8 20)) laterScope,
  bar "ZWEITE-SELBSTAENDIGE-SPERRE" "Die bestätigte Ausnahme passt zur ersten Sperre. Weitere Ausnahmen für die danach zugegangene andere vereinfachte Erklärung sind ausgeschlossen."
    {legalDuty mandated with entries := (legalDuty mandated).entries ++ [otherBar]}]⟩

end GermanLegalLean.BGB.SimplifiedModernisationRentCases
