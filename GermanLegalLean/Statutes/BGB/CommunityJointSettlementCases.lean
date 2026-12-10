import GermanLegalLean.Statutes.BGB.CommunityJointSettlement

namespace GermanLegalLean.BGB.CommunityJointSettlementCases

open FamilySupport MarriageContracts MarriageContractCare MarriageContractEffects
open CommunityAssetHoldings CommunityJointManagement CommunityJointSettlement
open CommunityPropertyOffsets (AssetUseRecord)
open CommunitySettlementMaturity (PrivateLiquidity)
open MarriageImpediments (Key)

private def spouses : Key := ⟨"Ehe B42","Mia Hansen","Sami Kaya"⟩
private def couple : Couple := ⟨spouses,152,720,.yes,.yes,.no⟩
private def contract : MarriageContracts.Contract :=
  ⟨spouses,"Ehevertrag K2",.known 152,720,.existing couple,.yes,.yes⟩
private def terms : Terms := ⟨contract.id,"Gütergemeinschaft R9",.yes,[.chooseCommunity],.yes⟩
private def record : JointRecording := ⟨contract.id,"Termin M12","Notarin J12","Urkunde B3",
  ⟨spouses.first,spouses.first,"Termin M12",.known 152,.yes⟩,⟨spouses.second,spouses.second,"Termin M12",.known 152,.yes⟩,.yes⟩
private def participates (person : String) : SpouseParticipation :=
  ⟨person,person,.personally,⟨some 43,.no,.no,.no,.no,.no⟩,.noneApplicable .yes⟩
private def agreement : OperativeAgreement := ⟨contract,terms,.jointNotarial record,participates spouses.first,participates spouses.second,
  .noRestrictiveReferrals .yes,.known 200,.yes,.yes,.yes⟩
private def jointAt (date : Tick) : JointManagement := ⟨⟨agreement,date,.yes⟩,.joint "Gemeinsame Verwaltung P21" .yes⟩

private def furnishing : EndowmentReview :=
  ⟨jointAt 350,"Ausstattung S14","Kind A34",spouses.first,.actualProvision,.known 350,.ofOne spouses.first .yes,19000,.yes,.yes⟩
private def commonChild : EndowmentReview := {furnishing with parentage := .common .yes}
private def otherSoleParent : EndowmentReview :=
  {furnishing with chargedSpouse := spouses.second,parentage := .ofOne spouses.second .yes}
private def separate : Classification := ⟨(jointAt 370).community,
  ⟨spouses,contract.id,"Sonderrecht W9",spouses.first,"Nicht übertragbares Recht des Ehegatten",
    .initial .yes,.yes,.no,.yes⟩,[],.yes⟩
private def commonUse : AssetUseRecord :=
  ⟨"Verwendung V8",separate,.poolForOwnPrivate,.known 370,12500,.yes,.yes,.yes,.yes⟩
private def spentForPrivate : UseReview := ⟨jointAt 370,spouses.first,commonUse⟩
private def spentForPool : UseReview := {spentForPrivate with use.direction := .ownPrivateForPool}
private def useSecondSpouse : UseReview :=
  {spentForPrivate with actor := spouses.second,use.privateAsset.asset.spouse := spouses.second}
private def originalClaim : CommunityJointSettlement.PaymentClaim :=
  ⟨jointAt 370,commonUse.useId,.toPool spouses.first,.known 370,500,12500,.yes⟩
private def assertedFromUse : CommunityJointSettlement.PaymentClaim :=
  (spentForPrivate.paymentClaim 500 12500 .yes).getD {originalClaim with concreteOutstandingClaimVerified := .unknown}
private def funds : PrivateLiquidity :=
  ⟨spouses.first,commonUse.useId,500,⟨4500,.yes⟩,⟨2000,.yes⟩,.yes⟩
private def partialPayment : CommunityJointSettlement.MaturityReview :=
  ⟨assertedFromUse,500,.continuesAt 500 .yes,some funds⟩
private def fullMeans : CommunityJointSettlement.MaturityReview :=
  {partialPayment with available := some {funds with reserved.cents := 19000}}
private def onlyLowerBound : CommunityJointSettlement.MaturityReview :=
  {partialPayment with available := some {funds with special := ⟨2000,.no⟩}}
private def noneAvailable : CommunityJointSettlement.MaturityReview :=
  {partialPayment with available := some {funds with special.cents := 0,reserved.cents := 0}}
private def onlyDisprovedCandidate : CommunityJointSettlement.MaturityReview :=
  {noneAvailable with available := some {funds with reserved.cents := 0,special := ⟨1600,.no⟩}}
private def onlyDisputedCandidate : CommunityJointSettlement.MaturityReview :=
  {noneAvailable with available := some {funds with reserved.cents := 0,special := ⟨0,.disputed⟩}}
private def afterEnd : CommunityJointSettlement.MaturityReview :=
  {partialPayment with
    assessment := 590
    closing := .ended contract.id (.known 570) .yes .yes
    claim.outstandingAt := 590
    claim.outstandingCents := 6000}
private def beforeEndSameMark : CommunityJointSettlement.MaturityReview :=
  {afterEnd with assessment := 570,claim.outstandingAt := 570,closing := .ended contract.id (.known 570) .yes .unknown}
private def wrongClaimTime : CommunityJointSettlement.MaturityReview := {afterEnd with claim.outstandingAt := 500}
private def noLongerInScope : CommunityJointSettlement.MaturityReview := {partialPayment with
  claim := (spentForPool.paymentClaim 500 12500 .yes).getD originalClaim}
private def payableToSpouse : CommunityJointSettlement.MaturityReview := {partialPayment with
  claim.direction := .toOtherPrivate spouses.second spouses.first separate
  available := some {funds with owner := spouses.second}}

private def beforeArising : CommunityJointSettlement.MaturityReview :=
  {partialPayment with
    assessment := 360
    claim.outstandingAt := 360
    available := some {funds with atTime := 360}}

private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def supported (findings : List (Branch String)) (id : String) : Bool :=
  findings.any (fun finding => finding.id == id && finding.supported)

set_option maxRecDepth 36000
set_option maxHeartbeats 60000000

theorem endowment_costs_are_assigned_to_the_identified_sole_parent_and_require_an_actual_cost :
    furnishing.allocatedToParent.established ∧ otherSoleParent.allocatedToParent.established ∧
    commonChild.allocatedToParent.established false ∧
    ({furnishing with chargedSpouse := spouses.second}.allocatedToParent).established false ∧
    openGuard ({furnishing with parentage := .unknown}.allocatedToParent) ∧
    openGuard ({furnishing with kind := .promise,costsSeparatelyEstablishedForThisEndowment := .unknown}.allocatedToParent) :=
  by decide

theorem applying_assets_in_either_direction_requires_actual_use_and_the_actors_own_private_property :
    spentForPrivate.applies.established ∧ spentForPool.applies.established ∧ useSecondSpouse.applies.established ∧
    ({spentForPrivate with actor := spouses.second}.applies).established false ∧
    ({spentForPrivate with use.actualApplicationOfAssets := .no}.applies).established false ∧
    openGuard ({spentForPool with use.valueVerifiedAtLegallyRelevantTime := .unknown}.applies) ∧
    (spentForPrivate.paymentClaim 500 13000 .yes).isNone ∧
    assertedFromUse.outstandingCents = 12500 :=
  by decide

theorem available_private_values_determine_the_partial_payment_and_later_balance :
    partialPayment.earlyPayment.established ∧ partialPayment.remainderWaits.established ∧
    partialPayment.earlyLowerBound = 6500 ∧
    partialPayment.claim.outstandingCents - partialPayment.earlyLowerBound = 6000 ∧
    fullMeans.earlyPayment.established ∧ fullMeans.earlyLowerBound = 12500 ∧
    fullMeans.remainderWaits.established false ∧
    noneAvailable.earlyPayment.established false ∧ noneAvailable.remainderWaits.established :=
  by decide

theorem known_lower_bound_survives_open_liquidity_but_foreign_funds_do_not_support_payment :
    onlyLowerBound.earlyPayment.established ∧ onlyLowerBound.earlyLowerBound = 4500 ∧
    openGuard onlyLowerBound.remainderWaits ∧
    openGuard onlyDisprovedCandidate.earlyPayment ∧ openGuard onlyDisprovedCandidate.remainderWaits ∧
    openGuard onlyDisputedCandidate.earlyPayment ∧
    openGuard ({partialPayment with available := some {funds with obligation := "Fremde Verbindlichkeit"}}.earlyPayment) ∧
    openGuard ({partialPayment with available := some {funds with owner := spouses.second}}.earlyPayment) ∧
    supported ({partialPayment with available := none}.rules) "restzahlung-aus-dieser-schuld-nach-beendigung-vorgesehen" :=
  by decide

theorem payment_after_end_uses_the_current_outstanding_amount_and_legally_determined_order :
    afterEnd.fullPaymentAfterEnd.established ∧ afterEnd.claim.outstandingCents = 6000 ∧
    afterEnd.earlyPayment.established false ∧
    openGuard wrongClaimTime.fullPaymentAfterEnd ∧ openGuard beforeEndSameMark.fullPaymentAfterEnd ∧
    openGuard ({partialPayment with closing := .continuesAt 490 .yes}.earlyPayment) ∧
    beforeArising.earlyPayment.established false :=
  by decide

theorem payment_deadline_covers_both_debt_directions_mentioned_in_the_statute :
    payableToSpouse.earlyPayment.established ∧ payableToSpouse.remainderWaits.established ∧
    ({payableToSpouse with claim.direction := .toOtherPrivate spouses.first spouses.first separate}.claim.inScope 500).established false ∧
    noLongerInScope.earlyPayment.established false := by decide

private def singleCase (id story : String) (rule : Branch String) (time : Tick) : PackageCase :=
  ⟨"AJG-" ++ id,story,[rule],some time,[],[]⟩
private def paymentCase (id story : String) (review : CommunityJointSettlement.MaturityReview) : PackageCase :=
  ⟨"AJG-" ++ id,story,review.rules,some review.assessment,[],[]⟩

def cases : List PackageCase := [
  singleCase "KOSTEN-DER-AUSSTATTUNG-EINES-NICHT-GEMEINSAMEN-KINDES" "Die festgestellte Ausstattung betrifft ein Kind, dessen einziger rechtlicher Elternteil unter den Ehegatten bezeichnet ist." furnishing.rule 350,
  singleCase "GEMEINSAMES-KIND" "Ein gemeinschaftliches Kind ist betroffen. Die Sonderzuordnung nach § 1466 wird geprüft." commonChild.rule 350,
  singleCase "ELTERNZUORDNUNG-OFFEN" "Das Kind und die Ausstattungskosten sind bestimmt. Welcher Ehegatte sein rechtlicher Elternteil ist, bleibt bei der Prüfung offen."
    ({furnishing with parentage := .unknown}.rule) 350,
  singleCase "KOSTEN-BEI-VERSPROCHENER-AUSSTATTUNG-OFFEN" "Die Ausstattung ist versprochen. Ob bereits ein bestimmter rechtlich relevanter Kostenbetrag entstanden ist, ist offen."
    ({furnishing with kind := .promise,costsSeparatelyEstablishedForThisEndowment := .unknown}.rule) 350,
  singleCase "VERWENDUNG-AUS-GESAMTGUT-IN-EIGENES-SONDERGUT" "Ein Ehegatte hat 125 Euro aus dem Gesamtgut in sein eigenes Sondergut verwendet. Der maßgebliche Wert und die rechtliche Zuordnung sind festgestellt." spentForPrivate.rule 370,
  singleCase "VERWENDUNG-DES-EIGENEN-SONDERGUTS-IN-GESAMTGUT" "Der Ehegatte hat eigenes Sondergut im rechtswirksam bestimmten Wert von 125 Euro in das Gesamtgut verwendet." spentForPool.rule 370,
  singleCase "VERWENDUNG-IN-PRIVATGUT-DES-ANDEREN" "Die verwendeten Mittel stammen aus dem Gesamtgut. Das private Zielvermögen gehört dem anderen Ehegatten."
    ({spentForPrivate with actor := spouses.second}.rule) 370,
  singleCase "VERWENDUNGSWERT-OFFEN" "Die Verwendung aus dem Sondergut in das Gesamtgut ist belegt. Der Wert zum rechtlich maßgeblichen Zeitpunkt ist noch offen."
    ({spentForPool with use.valueVerifiedAtLegallyRelevantTime := .unknown}.rule) 370,
  ⟨"AJG-ANTEILIG-VOR-BEENDIGUNG-ZUM-GESAMTGUT",
    "Die aus der konkreten Verwendung folgende offene Schuld zum Gesamtgut beträgt 125 Euro. Verfügbares eigenes Vorbehaltsgut von 45 Euro und Sondergut von 20 Euro sind geprüft.",
    spentForPrivate.rule :: partialPayment.rules,some partialPayment.assessment,[],[]⟩,
  paymentCase "REICHT-VOLLSTAENDIG-AUS" "Die geprüften privaten Tilgungsmittel übersteigen den offenstehenden Betrag." fullMeans,
  paymentCase "KEINE-VERFUEGBAREN-PRIVATMITTEL" "Die vollständige Prüfung ergibt keinen einsetzbaren Bestand an eigenem Vorbehalts- oder Sondergut." noneAvailable,
  paymentCase "MINDESTBETRAG-BEI-OFFENER-RESTHOEHE" "45 Euro einsetzbares Vorbehaltsgut sind nachgewiesen. Ein behaupteter Sondergutsbetrag ist nicht einsetzbar. Weitere einsetzbare Beträge sind ungeklärt." onlyLowerBound,
  paymentCase "SONDERGUTSKANDIDAT-WIDERLEGT" "Die Prüfung bestätigt Null Euro einsetzbares Vorbehaltsgut. Ein geltend gemachter Einzelbetrag aus Sondergut ist widerlegt. Sein tatsächlich verfügbarer Gesamtbestand ist weiter offen." onlyDisprovedCandidate,
  paymentCase "SCHULD-ZUM-PRIVATGUT-DES-ANDEREN" "Der andere Ehegatte ist Gläubiger für sein geprüftes Sondergut. Der Schuldner hat im maßgeblichen Umfang eigenes verfügbares Vorbehalts- und Sondergut." payableToSpouse,
  paymentCase "RESTZAHLUNG-NACH-BEENDIGUNG" "Die Gütergemeinschaft endete wirksam. Nach vorangegangener Teilleistung beträgt der geprüfte offene Rest 60 Euro." afterEnd,
  paymentCase "OFFENER-BETRAG-NUR-FUER-FRUEHEREN-ZEITPUNKT" "Das Ende der Gütergemeinschaft steht fest. Der vorliegende Nachweis zum offenen Betrag gilt für einen früheren Zeitpunkt." wrongClaimTime,
  paymentCase "ZEITLICHE-ORDNUNG-BEI-GLEICHER-MARKE-OFFEN" "Die gewählte Bewertung fällt auf dieselbe Zeitmarke wie die Beendigung. Die Ereignisreihenfolge innerhalb dieser Marke ist noch nicht belegt." beforeEndSameMark,
  ⟨"AJG-GEGENRICHTUNG-ERSATZ-AUS-DEM-GESAMTGUT",
    "Zu beurteilen ist ein Ersatzanspruch gegen das Gesamtgut für die Verwendung privaten Vermögens. Die Reichweite des § 1468 wird für diese Richtung geprüft.",
    spentForPool.rule :: noLongerInScope.rules,some noLongerInScope.assessment,[],[]⟩]

def package : Package :=
  ⟨"community-joint-settlement","Ausstattung, Wertersatz und Fälligkeit bei gemeinschaftlicher Verwaltung (§§ 1466–1468 BGB)",cases⟩

end GermanLegalLean.BGB.CommunityJointSettlementCases
