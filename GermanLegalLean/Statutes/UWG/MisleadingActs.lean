import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.UWG.MisleadingActs

open BGB (Branch Package PackageCase)

abbrev capableSource := "uwg.5.1.misleading-act-capable-of-causing-other-decision"
abbrev untrueInfoSource := "uwg.5.2.untrue-or-deceptive-information"
abbrev essentialFeaturesSource := "uwg.5.2.1.essential-features"
abbrev saleOccasionPriceSource := "uwg.5.2.2.sale-occasion-and-price"
abbrev entrepreneurSource := "uwg.5.2.3.entrepreneur-person-and-rights"
abbrev sponsorshipSource := "uwg.5.2.4.sponsorship-and-approval-symbols"
abbrev necessitySource := "uwg.5.2.5.necessity-of-service-or-replacement"
abbrev codeComplianceSource := "uwg.5.2.6.code-of-conduct-compliance"
abbrev consumerRightsSource := "uwg.5.2.7.consumer-rights"
abbrev pricePresumptionSource := "uwg.5.5.price-reduction-presumption"
abbrev priceBurdenSource := "uwg.5.5.2.burden-of-proof-for-price-period"

inductive Topic where
  | essentialFeatures
  | saleOccasionPrice
  | entrepreneur
  | sponsorship
  | necessity
  | codeCompliance
  | consumerRights
  deriving Repr

def Topic.text : Topic → String
  | .essentialFeatures => "wesentliche Merkmale der Ware oder Dienstleistung (§ 5 Abs. 2 Nr. 1)"
  | .saleOccasionPrice => "Anlass des Verkaufs, Preis oder Liefer- und Leistungsbedingungen (§ 5 Abs. 2 Nr. 2)"
  | .entrepreneur => "Person, Eigenschaften oder Rechte des Unternehmers (§ 5 Abs. 2 Nr. 3)"
  | .sponsorship => "Aussagen oder Symbole zu Sponsoring oder zur Zulassung (§ 5 Abs. 2 Nr. 4)"
  | .necessity => "Notwendigkeit einer Leistung, eines Ersatzteils, eines Austauschs oder einer Reparatur (§ 5 Abs. 2 Nr. 5)"
  | .codeCompliance => "Einhaltung eines verbindlichen Verhaltenskodexes (§ 5 Abs. 2 Nr. 6)"
  | .consumerRights => "Rechte des Verbrauchers (§ 5 Abs. 2 Nr. 7)"

structure MisleadingAct where
  subject : String
  topic : Topic
  containsUntrueOrDeceptiveInfo : Evidence
  capableOfCausingOtherDecision : Evidence
  advertisesPriceReduction : Evidence
  priceOnlyForUnreasonablyShortTime : Evidence
  pricePeriodDisputed : Evidence
  deriving Repr

def MisleadingAct.misleadingByTopic (a : MisleadingAct) : Guard := .all [
  .fact "Die geschäftliche Handlung enthält unwahre Angaben oder sonstige zur Täuschung geeignete Angaben über einen Umstand des Katalogs des § 5 Abs. 2"
    a.containsUntrueOrDeceptiveInfo [untrueInfoSource],
  .fact "Die Handlung ist geeignet, den Verbraucher oder sonstigen Marktteilnehmer zu einer geschäftlichen Entscheidung zu veranlassen, die er andernfalls nicht getroffen hätte"
    a.capableOfCausingOtherDecision [capableSource]]

def MisleadingAct.pricePresumption (a : MisleadingAct) : Guard := .all [
  .fact "Es wird mit der Herabsetzung eines Preises geworben"
    a.advertisesPriceReduction [pricePresumptionSource],
  .fact "Der Preis ist nur für eine unangemessen kurze Zeit gefordert worden"
    a.priceOnlyForUnreasonablyShortTime [pricePresumptionSource],
  .fact "Ob und in welchem Zeitraum der Preis gefordert worden ist, ist streitig"
    a.pricePeriodDisputed [priceBurdenSource]]

def misleadingByTopicRule (a : MisleadingAct) : Branch String :=
  ⟨"uwg-5-misleading-by-topic",
    [capableSource, untrueInfoSource, essentialFeaturesSource, saleOccasionPriceSource,
      entrepreneurSource, sponsorshipSource, necessitySource, codeComplianceSource, consumerRightsSource],
    a.subject,
    s!"Irreführende geschäftliche Handlung über {a.topic.text}; unlauter handelt, wer sie vornimmt",
    a.misleadingByTopic, none⟩

def pricePresumptionRule (a : MisleadingAct) : Branch String :=
  ⟨"uwg-5-price-presumption", [pricePresumptionSource, priceBurdenSource], a.subject,
    "Es wird vermutet, dass es irreführend ist, mit der Herabsetzung eines Preises zu werben; die Beweislast trifft den Werbenden, sofern streitig ist, ob und in welchem Zeitraum der Preis gefordert worden ist",
    a.pricePresumption, none⟩

def MisleadingAct.findings (a : MisleadingAct) : List (Branch String) :=
  [misleadingByTopicRule a, pricePresumptionRule a]

namespace Examples

def act (topic : Topic) : MisleadingAct :=
  ⟨"Geschäftliche Handlung A", topic, .yes, .yes, .unknown, .unknown, .unknown⟩

def priceAdvertisingAct : MisleadingAct :=
  { act .saleOccasionPrice with
    containsUntrueOrDeceptiveInfo := .no
    capableOfCausingOtherDecision := .no
    advertisesPriceReduction := .yes
    priceOnlyForUnreasonablyShortTime := .yes
    pricePeriodDisputed := .yes }

private def openBranch (branch : Branch String) : Bool :=
  !branch.supported && !branch.guard.established false

theorem essentialFeatures_act_is_misleading_supported :
    (misleadingByTopicRule (act .essentialFeatures)).supported = true := by decide

theorem saleOccasionPrice_act_is_misleading_supported :
    (misleadingByTopicRule (act .saleOccasionPrice)).supported = true := by decide

theorem entrepreneur_act_is_misleading_supported :
    (misleadingByTopicRule (act .entrepreneur)).supported = true := by decide

theorem sponsorship_act_is_misleading_supported :
    (misleadingByTopicRule (act .sponsorship)).supported = true := by decide

theorem necessity_act_is_misleading_supported :
    (misleadingByTopicRule (act .necessity)).supported = true := by decide

theorem codeCompliance_act_is_misleading_supported :
    (misleadingByTopicRule (act .codeCompliance)).supported = true := by decide

theorem consumerRights_act_is_misleading_supported :
    (misleadingByTopicRule (act .consumerRights)).supported = true := by decide

theorem misleadingByTopicCases :
    (misleadingByTopicRule (act .essentialFeatures)).supported = true ∧
    (misleadingByTopicRule
      { act .essentialFeatures with containsUntrueOrDeceptiveInfo := .no }).supported = false ∧
    openBranch (misleadingByTopicRule
      { act .essentialFeatures with capableOfCausingOtherDecision := .unknown }) = true := by decide

theorem pricePresumptionCases :
    (pricePresumptionRule priceAdvertisingAct).supported = true ∧
    openBranch (pricePresumptionRule
      { priceAdvertisingAct with pricePeriodDisputed := .unknown }) = true ∧
    (pricePresumptionRule
      { priceAdvertisingAct with advertisesPriceReduction := .no }).supported = false := by decide

private def demo (id description : String) (a : MisleadingAct) : PackageCase :=
  ⟨"uwg-" ++ id, description, a.findings, none, [],
    ["Unwahre oder zur Täuschung geeignete Angaben und die Eignung zu einer anderen geschäftlichen Entscheidung sind als Evidence-Prämissen angegeben; im Preisabsatz zusätzlich Werbung mit Preisherabsetzung, kurze Forderungsdauer und Streit über den Zeitraum."]⟩

def cases : List PackageCase := [
  demo "5-essential-features" "Unwahre Angaben über wesentliche Merkmale der Ware; die Handlung ist zu einer anderen Entscheidung geeignet."
    (act .essentialFeatures),
  demo "5-sale-occasion-and-price" "Unwahre Angaben über Preis und Verkaufsanlass; die Handlung ist zu einer anderen Entscheidung geeignet."
    (act .saleOccasionPrice),
  demo "5-entrepreneur-person-and-rights" "Unwahre Angaben über Person und Rechte des Unternehmers; die Handlung ist zu einer anderen Entscheidung geeignet."
    (act .entrepreneur),
  demo "5-sponsorship-and-approval-symbols" "Unwahre Angaben über Sponsoring oder Zulassung; die Handlung ist zu einer anderen Entscheidung geeignet."
    (act .sponsorship),
  demo "5-necessity-of-service-or-replacement" "Unwahre Angaben über die Notwendigkeit einer Reparatur; die Handlung ist zu einer anderen Entscheidung geeignet."
    (act .necessity),
  demo "5-code-of-conduct-compliance" "Unwahre Angaben über die Einhaltung eines Verhaltenskodexes; die Handlung ist zu einer anderen Entscheidung geeignet."
    (act .codeCompliance),
  demo "5-consumer-rights" "Unwahre Angaben über Rechte des Verbrauchers; die Handlung ist zu einer anderen Entscheidung geeignet."
    (act .consumerRights),
  demo "5-no-untrue-information" "Die Handlung enthält keine unwahren oder zur Täuschung geeigneten Angaben."
    { act .essentialFeatures with containsUntrueOrDeceptiveInfo := .no },
  demo "5-capability-open" "Unwahre Angaben liegen vor; ob die Handlung zu einer anderen Entscheidung veranlassen kann, ist offen."
    { act .essentialFeatures with capableOfCausingOtherDecision := .unknown },
  demo "5-price-presumption" "Mit einer Preisherabsetzung wird geworben; der Preis wurde nur kurze Zeit gefordert und der Zeitraum ist streitig."
    priceAdvertisingAct,
  demo "5-price-presumption-open" "Mit einer Preisherabsetzung wird geworben und der Preis wurde nur kurze Zeit gefordert; ob der Zeitraum streitig ist, ist offen."
    { priceAdvertisingAct with pricePeriodDisputed := .unknown }
]

end Examples

def package : Package := ⟨"misleading-acts", "Irreführende geschäftliche Handlungen nach § 5 UWG", Examples.cases⟩

end GermanLegalLean.UWG.MisleadingActs
