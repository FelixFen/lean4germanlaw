import GermanLegalLean.Statutes.BGB.InheritanceSaleCorrespondingBenefitAndLiability

namespace GermanLegalLean.BGB.InheritanceSaleCorrespondingBenefitAndLiabilityCases

open InheritanceSaleAgreement InheritanceSaleDelivery
open InheritanceSaleAnalogies (Assessment SpecialForm)
open InheritanceSaleCorrespondingBenefitAndLiability hiding report
open InheritanceSaleCorrespondingEffects (EffectAssessment)
open InheritanceSaleInternalAccounts (Transfer)
open PerformanceBreach (Occurrence)
open AvoidanceGrounds (Moment)
open Std.Time
open Std.Internal (mkRat)

def event (name : String) (atTime : Tick) : Occurrence := ⟨name,atTime,.yes⟩
def isOpen (g : Guard) : Bool := !g.established && !g.established false
def isDisputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

def estate : IntestateSuccession.Context :=
  ⟨"Nachlassakte 211", "Offener Buchbestand mit eigenen Rechtsbeziehungen", "Mika Weiss",
    "Nachlass Mika Weiss",100,850,.yes,.yes,.no⟩

def firstAgreement : Agreement :=
  ⟨estate,"Erster Verkauf E211/1","Selma Rhein","Fredi Hein",.entireVestedEstate,.sale,
    event "Beurkundeter früherer Vertrag 211/1" 210,event "Erbfall Mika Weiss" 100,
    .inheritedByDisposition "Testament 211-A" "Selma als eingesetzte Erbin" .yes,.yes,.yes,.yes⟩

def firstAcquisition : Occurrence := event "Erwerb bei Vollzug des Vertrags 211/1" 250

def resaleAgreement : Agreement :=
  ⟨estate,"Weiterverkauf E211/2","Fredi Hein","Ala Demir",.entireVestedEstate,.sale,
    event "Weiterverkauf an Ala" 420,firstAgreement.opening,
    .acquiredUnderEarlierAgreement firstAcquisition firstAgreement.deed .yes,.yes,.yes,.yes⟩

def notarial (a : Agreement) : FormRecord :=
  ⟨a.key,"Beurkundung des konkreten Nachlassvertrags",
    event ("Erklärung des Veräußerers " ++ a.deed) (a.agreedAt.atTime - 22),
    event ("Erklärung der Erwerberin " ++ a.deed) (a.agreedAt.atTime - 8),
    {declarations := .bilateral {} {},jointNotarialRecording := .yes},.yes⟩

def notarizedReview (a : Agreement) : InheritanceSaleAgreement.Review := ⟨a,.recorded (notarial a)⟩

def resale : TransferEffectReview := ⟨⟨notarizedReview resaleAgreement,.sameNotarialStandard,.yes⟩,[]⟩

def legalTiming (b : TransferEffectReview) : List EffectAssessment :=
  [.estateAdvantage,.retainedPart,.replacement,.defectWarranty,.mergedRelation].map fun q =>
    ⟨b.key,q,"Konkret je Folge ermittelter Wirksamkeitszeitpunkt dieser sofort beurkundeten Schenkung",.yes⟩

def giftAgreement : Agreement :=
  { firstAgreement with
    deed := "Nachlasszuwendung Z211"
    buyer := "Rosa Demir"
    kind := .gift
    agreedAt := event "Wirksame Überlassung des Nachlasses an Rosa" 480 }

def donation : TransferEffectReview :=
  let b : TransferEffectReview := ⟨⟨notarizedReview giftAgreement,.sameNotarialStandard,.yes⟩,[]⟩
  {b with correspondingTiming := legalTiming b}

def benefit (b : TransferEffectReview) : Benefit :=
  ⟨b.key.agreement,"Entlastung von Vermächtnis V43 am Buchbestand",
    event "Zweckvermächtnis V43 durch nachgewiesenes Ereignis weg" 510,.legacyLapse "V43" .yes,.yes⟩

def chargeBenefit : Benefit :=
  { (benefit resale) with
    affectedPortion := "Verbuchte Entlastung durch Wegfall von A88"
    kind := .chargeLapse "A88" .yes }

def equalizedBenefit : Benefit :=
  { (benefit resale) with
    affectedPortion := "Miterbenpflicht am weiterverkauften Vermögensumfang"
    kind := .coheirEqualization "Peter Bär" "Konkrete zugeordnete Ausgleichung eines anderen Miterben" .yes }

def priorBenefit : Benefit :=
  { (benefit resale) with event := event "Entlastung V43 vor dem eigenen Erwerb" 190 }

def passedBenefit : EarlierBenefit :=
  ⟨resale.key,priorBenefit.affectedPortion,priorBenefit.event.name,priorBenefit.event.atTime,
    firstAgreement.deed,firstAcquisition.atTime,.yes⟩

theorem an_estate_advantage_follows_the_effective_transfer_only_with_the_required_chain :
    (advantageOwed resale (benefit resale)).established = true ∧
    (advantageOwed resale chargeBenefit).established = true ∧
    (advantageOwed resale equalizedBenefit).established = true ∧
    (advantageOwed donation (benefit donation)).established = true ∧
    isOpen (advantageOwed {donation with correspondingTiming := []} (benefit donation)) = true ∧
    isOpen (advantageOwed resale priorBenefit) = true ∧
    (advantageOwed resale priorBenefit (some passedBenefit)).established = true ∧
    (advantageFinding resale priorBenefit (some passedBenefit)).eventAt = some 420 ∧
    isDisputed (advantageOwed resale { (benefit resale) with event.name := firstAcquisition.name }) = true := by
  decide +kernel

def dividedResale : TransferEffectReview :=
  let deed := "Weiterverkauf ausschließlich des erworbenen Drittels W7"
  let acquisition := event "Vollzogener Ersterwerb des Drittels W7" 250
  let a : Agreement := { resaleAgreement with
    deed := deed
    agreedAt := event "Beurkundeter Weiterverkauf W7" 420
    subject := .shareInTheEstate (mkRat 1 3)
    title := .acquiredUnderEarlierAgreement acquisition "Notarieller Kauf nur über W7" .yes }
  ⟨⟨notarizedReview a,.sameNotarialStandard,.yes⟩,[]⟩

def separateOwnDuty : Benefit :=
  ⟨dividedResale.key.agreement,"Vorteil des getrennt verkauften Drittels W7",
    event "Ausgleichung für die selbst geerbte Position festgestellt" 430,
    .coheirEqualization dividedResale.key.agreement.seller "Ausgleichung für das testamentarisch selbst geerbte Drittel Q5" .yes,
    .yes⟩

def verifiedCoheir : ConcurrentCoheir :=
  ⟨dividedResale.key,separateOwnDuty.affectedPortion,dividedResale.key.agreement.seller,
    "Ausgleichung für das testamentarisch selbst geerbte Drittel Q5",separateOwnDuty.event.name,
    separateOwnDuty.event.atTime,"Selbst geerbtes Drittel Q5",mkRat 1 3,
    .inheritedByDisposition "Festgestelltes Testament Mika Weiss" "Fredi ist als Miterbe für Q5 eingetragen" .yes,.yes⟩

theorem a_transferor_can_owe_equalization_in_an_independently_proved_coheir_capacity :
    isOpen (advantageOwed dividedResale separateOwnDuty) = true ∧
    (advantageOwed dividedResale separateOwnDuty none (some verifiedCoheir)).established = true ∧
    isOpen (advantageOwed dividedResale separateOwnDuty none (some {verifiedCoheir with atTime := 415})) = true ∧
    (advantageOwed dividedResale separateOwnDuty none
      (some {verifiedCoheir with inheritanceTitle := .inheritedByDisposition "Testament" "Anderer Erbe" .no})).established false = true ∧
    isDisputed (advantageOwed dividedResale separateOwnDuty none
      (some {verifiedCoheir with inheritedFraction := mkRat 5 6})) = true := by
  decide +kernel

def laterShare : Part :=
  ⟨resale.key.agreement,"Gesonderter Anteil A6",.laterSubsequentSuccession "Anfall nach Nacherbfolge N10" .yes,
    some (event "Nachträglicher Anfall A6" 550),.noClearCoverageAfterInterpretation⟩

def additionalByCoheir : Part :=
  {laterShare with assetOrLaterShare := "Angewachsener Anteil A7",basis := .laterCoheirLapse "Ulf Stein" .yes}

def photographicPart : Part :=
  ⟨resale.key.agreement,"Album aus Familiennachrichten von Mika",.familyPictures .yes,none,.noClearCoverageAfterInterpretation⟩

def familyPapers : Part :=
  {photographicPart with assetOrLaterShare := "Briefe der Familie Weiss",basis := .familyPapers .yes}

def advanceLegacyPart : Part :=
  {photographicPart with assetOrLaterShare := "Vergabe der Schreibtischuhr",basis := .advanceLegacy "Vorausvermächtnis R31" .yes}

theorem the_retained_part_depends_on_the_exact_exclusion_kind_and_proved_interpretation :
    (retainedPart resale laterShare).established = true ∧
    (retainedPart resale additionalByCoheir).established = true ∧
    (retainedPart resale advanceLegacyPart).established = true ∧
    (retainedPart resale photographicPart).established = true ∧
    (retainedPart resale familyPapers).established = true ∧
    (retainedPart resale {laterShare with occurred := some (event "Früherer Anteil A6" 390)}).established false = true ∧
    isOpen (retainedPart resale {laterShare with occurred := some (event "Ungeordnete gleiche Zeitmarke A6" 420)}) = true ∧
    (retainedPart resale {photographicPart with interpretation := .explicitlyIncluded}).established false = true ∧
    isOpen (retainedPart resale {photographicPart with interpretation := .unknown}) = true := by
  decide +kernel

def depleted (b : TransferEffectReview) (kind : DepletionKind) (atTime : Tick) : Depletion :=
  ⟨⟨b.key.agreement,"Erfasster Drucker aus dem Buchbestand","gesamte übertragene Nachlassposition"⟩,
    event "Aktenkundiger Verlustvorgang zum Drucker" atTime,kind,.yes,.yes,.yes⟩

def valueClaim (b : TransferEffectReview) (d : Depletion) (aware : Evidence := .no) : Replacement :=
  ⟨d,⟨d.key,b.key.agreement.buyer,b.key.effectiveAt,aware⟩,
    some ⟨d.key,b.key.effectiveAt,.yes,⟨200000,"EUR"⟩,some ⟨130000,"EUR"⟩,.yes⟩⟩

def encumbrance : Replacement := valueClaim resale (depleted resale .gratuitouslyEncumbered 370)
def consumption : Replacement := valueClaim resale (depleted resale .consumed 360)
def givenAway : Replacement := valueClaim resale (depleted resale .givenAwayWithoutConsideration 350)
def residual : Replacement := valueClaim resale (depleted resale .otherwiseDestroyed 340)
def giftLoss : Replacement := valueClaim donation (depleted donation .gratuitouslyEncumbered 400)
def earlyReplacement : Replacement := valueClaim resale (depleted resale .consumed 180)

def earliestDepletion : EarlierDepletionPosition :=
  ⟨resale.key,earlyReplacement.loss.key,firstAgreement.deed,firstAcquisition.atTime,
    "Belegte selbständige vorherige dingliche Befugnis am genau betroffenen Ausschnitt zum Verlustzeitpunkt",.yes⟩

theorem corresponding_replacement_distinguishes_positive_value_knowledge_and_gift_exemption :
    (replacementAmount resale encumbrance == some ⟨70000,"EUR"⟩) = true ∧
    (replacementAmount resale consumption == some ⟨200000,"EUR"⟩) = true ∧
    (replacementAmount resale givenAway == some ⟨200000,"EUR"⟩) = true ∧
    (replacementExcludedByAwareness resale {encumbrance with awareness.knewTheActualConsumptionOrGratuitousDisposition := .yes}).established = true ∧
    (replacementOwed resale {encumbrance with awareness.knewTheActualConsumptionOrGratuitousDisposition := .yes}).established false = true ∧
    (residualLossExclusion resale residual.loss).established = true ∧
    isOpen (residualLossExclusion resale ((depleted resale .otherwiseDestroyed 620))) = true ∧
    isOpen (replacementOwed resale earlyReplacement) = true ∧
    (replacementOwed resale earlyReplacement (some earliestDepletion)).established = true ∧
    (replacementOwed donation giftLoss).established false = true ∧
    (InheritanceSaleAnalogies.GiftLoss.qualifies giftLoss.loss donation.assessment).established = true := by
  decide +kernel

def legalBurden (b : TransferEffectReview) : LegalDefect :=
  ⟨b.key.agreement,"Verbleibende Pflichtteilslast im genau umschriebenen Nachlassumfang",b.key.effectiveAt,
    .coveredBurden .compulsoryShareBurden "Pflichtteilslast P35 der konkret berechtigten Person" .yes⟩

def knownQuality (b : TransferEffectReview) : QualityDefect :=
  let k : QualityKey := ⟨⟨b.key.agreement,photographicPart.assetOrLaterShare,"ganzer erfasster Gegenstand"⟩,"Druckfehler am Deckel",b.key.effectiveAt⟩
  ⟨k,.yes,some ⟨k,b.key.agreement.seller,.yes,.yes⟩,.yes⟩

def articleReserved : WarrantyPartScope :=
  ⟨resale.key,(knownQuality resale).review.affected,photographicPart,.yes⟩

def titleObservation : InheritanceSaleAnalogies.Concealment :=
  ⟨donation.key.agreement,legalBurden donation,donation.key.agreement.seller,donation.key.agreement.buyer,
    event "Belegte Arglist über diese Pflichtteilslast" 460,.yes,event "Nachweis des kausalen Vermögensschadens" 615,⟨90000,"EUR"⟩,.yes⟩

def ordinaryQuality : QualityDefect :=
  let quality := knownQuality resale
  {quality with exception := some ⟨quality.review,resale.key.agreement.seller,.no,.no⟩}

def hasSupport (rows : List (Branch String)) (id : String) : Bool :=
  rows.any fun f => f.id == ("2385-corresponding-" ++ id) && f.guard.established

theorem title_and_quality_warranties_respect_funded_roles_and_the_gift_exception :
    (limitedTitleWarranty resale (legalBurden resale)).established = true ∧
    (limitedTitleWarranty resale { (legalBurden resale) with kind := .sellersLackOfInheritanceTitle }).established false = true ∧
    (limitedTitleWarranty donation (legalBurden donation)).established false = true ∧
    (InheritanceSaleAnalogies.GiftTitleDefect.qualifies (legalBurden donation) donation.assessment).established = true ∧
    (titleObservation.damagesOwed donation.assessment).established = true ∧
    hasSupport (qualityFindings resale ordinaryQuality) "no-ordinary-quality-warranty" = true ∧
    hasSupport (qualityFindings resale (knownQuality resale)) "quality-warranty-for-concealed-defect" = true ∧
    hasSupport (qualityFindings resale (knownQuality resale)) "quality-warranty-under-specific-guarantee" = true ∧
    isDisputed (qualityBasis resale (knownQuality resale) (some articleReserved)) = true ∧
    (qualityBasis resale (knownQuality resale) (some {articleReserved with scope.extent := "Anderer Ausschnitt"})).established = true := by
  decide +kernel

def merged (b : TransferEffectReview) : MergedRelation :=
  ⟨b.key.agreement,"Rechtsverhältnis 19-D nach Verschmelzung", "Darlehen mit dem Schuldner der ursprünglichen Forderung",
    estate.decedent,firstAgreement.seller,firstAgreement.opening,.rightAndDebt,.yes,.yes⟩

def continuationEvidence : EarlierMerger :=
  ⟨resale.key,(merged resale).relation,(merged resale).assetOrClaim,.purchase (notarizedReview firstAgreement),.yes⟩

theorem actual_merger_and_linked_earlier_transfer_are_distinct_from_restoration :
    (mergerContinuation resale (merged resale) (some continuationEvidence)).established = true ∧
    (mergerRestoration resale (merged resale) (some continuationEvidence)).established = true ∧
    isOpen (mergerContinuation resale (merged resale)) = true ∧
    isOpen (mergerContinuation resale (merged resale) (some {continuationEvidence with relation := "Anderes Rechtsverhältnis"})) = true ∧
    (mergerContinuation resale { (merged resale) with debtorOrBurdenHolderBeforeFall := resale.key.agreement.seller }
      (some continuationEvidence)).established false = true ∧
    (mergerContinuation donation { (merged donation) with kind := .rightAndEncumbrance }).established = true ∧
    (mergerRestoration donation { (merged donation) with separatelyNecessaryToRestoreBetweenTheseParties := .no }).established false = true := by
  decide +kernel

def row (b : TransferEffectReview) (id description : String) (outcomes : List (Branch String)) : PackageCase :=
  ⟨"ISALI-NEW-" ++ id,description,outcomes,some b.context.review.contract.estate.asOf,[],
    ["Rechtlich zugeordnete Vorgänge, konkrete Nachlassposition, Wirksamkeit und tatsächlicher Vorerwerb stammen aus der eindeutig beschriebenen Fallakte."]⟩

def coreCases : List PackageCase := [
  row resale "ADVANTAGES-FROM-DISTINCT-SOURCES" "Der Käufer erwirbt im belegten Umfang Vorteile aus dem Wegfall eines Vermächtnisses oder einer Auflage und aus der genau zugeordneten Ausgleichung einer anderen Erbperson."
    ([benefit resale,chargeBenefit,equalizedBenefit].map fun v => advantageFinding resale v),
  row resale "EARLIER-ADVANTAGE-WITHOUT-TRANSFER-PROOF" "Der Vorteil war vor dem Eigenerwerb des Veräußerers entstanden. Sein konkreter Übergang ist ungeklärt."
    [advantageFinding resale priorBenefit],
  row resale "EARLIER-ADVANTAGE-WITH-TRANSFER-PROOF" "Der bereits früher entstandene Vorteil ging im geprüften Teil über den Vorerwerb auf den Veräußerer über."
    [advantageFinding resale priorBenefit (some passedBenefit)],
  row donation "DONOR-AND-RECIPIENT-ESTATE-ADVANTAGE" "Der bestimmte Schenkungsempfänger erlangt den konkret belegten späteren Vorteil bei festgelegter zeitlicher Anknüpfung."
    [advantageFinding donation (benefit donation)],
  row dividedResale "SELLER-OWES-EQUALIZATION-IN-OWN-COHEIR-ROLE"
    "Fredi verkauft ausschließlich sein durch Kauf erworbenes Drittel. Die nach dem Erbfall selbst geerbte weitere Drittelposition trägt die nachgewiesene Ausgleichung zugunsten der Erwerberin des ersten Drittels."
    [advantageFinding dividedResale separateOwnDuty none (some verifiedCoheir)],
  row dividedResale "SELLER-COHEIR-ROLE-IS-NOT-YET-SHOWN"
    "Beim vertraglichen Weiterverkauf ist die behauptete zusätzliche eigene Miterbenposition für die Ausgleichung noch nicht nachgewiesen."
    [advantageFinding dividedResale separateOwnDuty],
  row resale "ESTATE-PARTS-RETAINED-IN-DOUBT" "Bei echter Auslegungsunsicherheit bleiben zugeschnittene spätere Anteile, das konkrete Vorausvermächtnis sowie eingeordnete Familienbilder und Familienbriefe ausgenommen."
    ([laterShare,additionalByCoheir,advanceLegacyPart,photographicPart,familyPapers].map fun p => retainedFinding resale p),
  row resale "CLEARLY-INCLUDED-FAMILY-PICTURES" "Die Vertragsauslegung hat das konkret bezeichnete Album ausdrücklich einbezogen."
    [retainedFinding resale {photographicPart with interpretation := .explicitlyIncluded}],
  row resale "NO-RETAINED-FUTURE-SHARE-ON-UNRESOLVED-EQUAL-MARK" "Der behauptete spätere Anfall und das Vertragsereignis stehen unter derselben Zeitmarke. Die Reihenfolge bleibt offen."
    [retainedFinding resale {laterShare with occurred := some (event "Geteilte Marke ohne Chronologie" 420)}],
  row resale "DUTY-TO-REPLACE-DEPLETION" "Unentgeltliche Belastung, Verbrauch und unentgeltliche Weitergabe des konkret bezeichneten Gegenstands vor Vertragsschluss. Kenntnis der Käuferin ist ausdrücklich verneint."
    ([encumbrance,consumption,givenAway].flatMap fun d => replacementFindings resale d),
  row resale "BUYER-KNOWLEDGE-AND-RESIDUAL-LOSS" "Bei nachgewiesener Kenntnis ist der Anspruch aus Abs. 1 ausgeschlossen. Für einen anderen bereits vorher eingetretenen Untergang greift Abs. 2."
    (replacementFindings resale {encumbrance with awareness.knewTheActualConsumptionOrGratuitousDisposition := .yes} ++
      replacementFindings resale residual),
  row resale "DEPLETION-BEFORE-EARLIER-ACQUISITION" "Der Verbrauch vor dem dokumentierten Eigenerwerb bleibt ohne zusätzliche rechtliche Zuordnung offen. Eine beweisbare selbständige Rechtsposition ermöglicht die weitere Prüfung."
    (replacementFindings resale earlyReplacement ++ replacementFindings resale earlyReplacement (some earliestDepletion)),
  row donation "GIFT-EXCLUDES-PAYMENT-FOR-SAME-DEPLETION" "Trotz belegtem Verbrauch oder unentgeltlicher Belastung ist bei der Schenkung die gewöhnliche Ersatzpflicht nach § 2385 Abs. 2 ausgeschlossen."
    (replacementFindings donation giftLoss),
  row resale "LIMITED-TITLE-WARRANTY-FOR-TRANSFER" "Die festgestellte Pflichtteilslast fällt unter die entsprechende begrenzte Rechtsmängelhaftung."
    (titleFindings resale (legalBurden resale)),
  row donation "GIFT-TITLE-WARRANTY-EXCLUDED-BUT-FRAUD-DAMAGE-OWED" "Der Schenker haftet gesetzlich für den konkret belegten durch arglistiges Verschweigen verursachten Schaden."
    (titleFindings donation (legalBurden donation) ++ [titleObservation.finding donation.assessment]),
  row resale "QUALITY-EXCEPTIONS-ARE-BOUND-TO-CONCRETE-OBJECT" "Der Sachmangel trifft einen eingeschlossenen Gegenstand. Aus den jeweils bestätigten Voraussetzungen folgen Garantie- und Arglistvarianten oder die allgemeine Haftungsbegrenzung."
    (qualityFindings resale ordinaryQuality ++ qualityFindings resale (knownQuality resale)),
  row resale "SAME-FAMILY-PICTURE-CANNOT-BACK-WARRANTY-AND-EXCLUSION" "Die genau passende Auslegungsakte behält das Familienalbum zurück. Gleichzeitig wird für denselben vollen Gegenstand die Einbeziehung behauptet."
    (qualityFindings resale (knownQuality resale) (some articleReserved)),
  row resale "MERGED-RELATION-AND-REQUIRED-RESTORATION" "Der durch Vereinigung beim Erbfall untergegangene Anspruch ist genau dem Vorerwerbsvertrag und der weiterveräußerten Rechtsposition zugeordnet. Die Wiederherstellung ist konkret erforderlich."
    (mergerFindings resale (merged resale) (some continuationEvidence)),
  row resale "MERGER-WITHOUT-BINDING-TO-INTERMEDIATE-ACQUISITION" "Das frühere Erlöschen steht fest; die Akte belegt den Übergang dieser Position beim Vorerwerb noch nicht."
    (mergerFindings resale (merged resale)),
  row donation "GIFT-RELATION-CONTINUES-WITHOUT-NECESSARY-RESTORATION" "Die ursprüngliche durch Vereinigung erloschene Belastung gilt zwischen Schenkerin und Empfängerin als fortbestehend. Eine Wiederherstellung ist in diesem Fall ausdrücklich entbehrlich."
    (mergerFindings donation { (merged donation) with kind := .rightAndEncumbrance, separatelyNecessaryToRestoreBetweenTheseParties := .no })
]

-- Mehrere Quellenwege können im selben Beispiel stehen. Die Berichtskennungen bleiben je Fall eindeutig.
def cases : List PackageCase :=
  coreCases.map fun c => { c with findings := c.findings.zipIdx |>.map fun (f,i) => {f with id := f.id ++ "-" ++ toString (i + 1)} }

end GermanLegalLean.BGB.InheritanceSaleCorrespondingBenefitAndLiabilityCases
