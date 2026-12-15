import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.GmbHG.ShareholderMeetings

open BGB (Branch Package PackageCase)

abbrev rightsByContractSource := "gmbh.45.1.1.rights-by-contract-unless-law-contrary"
abbrev taskNo1Source := "gmbh.46.1.no1.adoption-of-annual-financial-statements"
abbrev taskNo2Source := "gmbh.46.1.no2.calling-in-contributions"
abbrev taskNo5Source := "gmbh.46.1.no5.appoint-remove-discharge-managing-directors"
abbrev taskNo8Source := "gmbh.46.1.no8.enforce-claims-and-represent-in-suits-against-directors"
abbrev majoritySource := "gmbh.47.1.1.majority-of-votes-cast"
abbrev oneEuroOneVoteSource := "gmbh.47.2.1.one-euro-one-vote"
abbrev proxyTextFormSource := "gmbh.47.3.1.proxies-require-text-form"
abbrev excludedOwnSource := "gmbh.47.4.1.no-vote-on-own-discharge-or-release"
abbrev excludedMatterSource := "gmbh.47.4.2.no-vote-in-transactions-or-disputes-with-shareholder"
abbrev videoMeetingSource := "gmbh.48.1.2.telephone-or-video-meeting-with-all-text-consent"
abbrev noMeetingSource := "gmbh.48.2.1.no-meeting-required-if-all-consent-in-text-form"
abbrev halfCapitalLostSource := "gmbh.49.3.1.convene-immediately-if-half-of-capital-lost"
abbrev minorityDemandSource := "gmbh.50.1.1.one-tenth-minority-may-demand-convocation"
abbrev selfConvocationSource := "gmbh.50.3.1.self-convocation-if-demand-ignored"
abbrev invitationSource := "gmbh.51.1.1.invitation-by-registered-letter-at-least-one-week"
abbrev defectiveMeetingSource := "gmbh.51.3.1.defective-convocation-resolutions-only-if-all-present"
abbrev unannouncedItemsSource := "gmbh.51.4.1.unannounced-items-only-if-all-present"
abbrev informationDutySource := "gmbh.51a.1.1.information-and-inspection-on-demand"
abbrev refusalFearedSource := "gmbh.51a.2.1.refusal-if-misuse-for-non-company-purposes-feared"
abbrev refusalResolutionSource := "gmbh.51a.2.2.refusal-requires-shareholder-resolution"
abbrev noDeviationSource := "gmbh.51a.3.1.no-deviation-in-contract-from-information-rights"

structure Facts where
  subject : String := "Gesellschafterversammlung"
  stammkapital : Nat := 25000
  loss : Nat := 0
  minorityNominal : Nat := 0
  voterNominal : Nat := 0
  voterVotes : Nat := 0
  yesVotes : Nat := 0
  castVotes : Nat := 0
  invitationDays : Nat := 0
  announcementDays : Nat := 0
  task : String := ""
  lawContrary : Evidence := .unknown
  proxyTextForm : Evidence := .unknown
  voterExcludedOwn : Evidence := .unknown
  matterConcernsShareholder : Evidence := .unknown
  allConsentTextVideo : Evidence := .unknown
  allConsentTextNoMeeting : Evidence := .unknown
  purposeStated : Evidence := .unknown
  demandIgnored : Evidence := .unknown
  factsCommunicated : Evidence := .unknown
  registeredLetter : Evidence := .unknown
  defectivelyConvened : Evidence := .unknown
  allPresent : Evidence := .unknown
  infoRequested : Evidence := .unknown
  misuseFeared : Evidence := .unknown
  harmFeared : Evidence := .unknown
  refusalResolution : Evidence := .unknown
  attemptsDeviation : Evidence := .unknown
  deriving Repr

def Facts.contractDeterminesRights (f : Facts) : Guard :=
  .deny (.fact "Gesetzliche Vorschriften stehen entgegen" f.lawContrary [rightsByContractSource])

def Facts.shareholderTask (f : Facts) : Guard := .any [
  .check "Feststellung des Jahresabschlusses und Verwendung des Ergebnisses (Nr. 1)" (f.task == "no1"),
  .check "Einforderung der Einlagen (Nr. 2)" (f.task == "no2"),
  .check "Bestellung, Abberufung und Entlastung von Geschäftsführern (Nr. 5)" (f.task == "no5"),
  .check "Ersatzansprüche und Vertretung in Prozessen gegen Geschäftsführer (Nr. 8)" (f.task == "no8")]

def Facts.majorityPassed (f : Facts) : Guard :=
  .check "Mehrheit der abgegebenen Stimmen (2 mal Ja größer als abgegebene Stimmen)" (f.castVotes > 0 && 2 * f.yesVotes > f.castVotes)

def Facts.oneEuroOneVote (f : Facts) : Guard :=
  .check "Jeder Euro eines Geschäftsanteils gewährt eine Stimme (Stimmen gleich Nennbetrag)" (f.voterNominal > 0 && f.voterVotes == f.voterNominal)

def Facts.proxyInTextForm (f : Facts) : Guard :=
  .fact "Die Vollmacht ist in Textform erteilt" f.proxyTextForm [proxyTextFormSource]

def Facts.voterExcluded (f : Facts) : Guard := .any [
  .fact "Der Gesellschafter soll durch die Beschlussfassung entlastet oder von einer Verbindlichkeit befreit werden" f.voterExcludedOwn [excludedOwnSource, excludedMatterSource],
  .fact "Die Beschlussfassung betrifft ein Rechtsgeschäft oder einen Rechtsstreit gegenüber einem Gesellschafter" f.matterConcernsShareholder [excludedOwnSource, excludedMatterSource]]

def Facts.videoMeetingPermitted (f : Facts) : Guard :=
  .fact "Sämtliche Gesellschafter erklären sich mit fernmündlicher oder Videoversammlung in Textform einverstanden" f.allConsentTextVideo [videoMeetingSource]

def Facts.noMeetingRequired (f : Facts) : Guard :=
  .fact "Sämtliche Gesellschafter erklären sich in Textform mit der Bestimmung oder der Stimmabgabe einverstanden" f.allConsentTextNoMeeting [noMeetingSource]

def Facts.halfCapitalLost (f : Facts) : Guard :=
  .check "Hälfte des Stammkapitals verloren (2 mal Verlust mindestens gleich Stammkapital)" (f.stammkapital > 0 && 2 * f.loss >= f.stammkapital)

def Facts.tenthReached (f : Facts) : Guard :=
  .check "Minderheit erreicht mindestens ein Zehntel des Stammkapitals (10 mal Nennbetrag mindestens gleich Stammkapital)" (f.stammkapital > 0 && 10 * f.minorityNominal >= f.stammkapital)

def Facts.minorityDemandRight (f : Facts) : Guard := .all [
  f.tenthReached,
  .fact "Zweck und Gründe sind in dem Verlangen angegeben" f.purposeStated [minorityDemandSource]]

def Facts.selfConvocationRight (f : Facts) : Guard := .all [
  f.tenthReached,
  .fact "Die Minderheit nach Absatz 1 ist berechtigt" f.purposeStated [minorityDemandSource, selfConvocationSource],
  .fact "Dem Verlangen wird nicht entsprochen oder die Adressaten sind nicht vorhanden" f.demandIgnored [selfConvocationSource],
  .fact "Der Sachverhalt ist mitgeteilt" f.factsCommunicated [selfConvocationSource]]

def Facts.invitationInDueForm (f : Facts) : Guard := .all [
  .fact "Die Einladung erfolgt mittels eingeschriebener Briefe" f.registeredLetter [invitationSource],
  .check "Frist von mindestens einer Woche (mindestens 7 Tage)" (f.invitationDays >= 7)]

def Facts.defectiveMeetingAllPresent (f : Facts) : Guard := .all [
  .fact "Die Versammlung ist nicht ordnungsgemäß berufen" f.defectivelyConvened [defectiveMeetingSource],
  .fact "Sämtliche Gesellschafter sind anwesend" f.allPresent [defectiveMeetingSource]]

def Facts.unannouncedItemsAllPresent (f : Facts) : Guard := .all [
  .check "Gegenstände sind nicht wenigstens drei Tage vor der Versammlung angekündigt (weniger als 3 Tage)" (f.announcementDays < 3),
  .fact "Sämtliche Gesellschafter sind anwesend" f.allPresent [unannouncedItemsSource]]

def Facts.informationDuty (f : Facts) : Guard :=
  .fact "Der Gesellschafter verlangt Auskunft oder Einsicht" f.infoRequested [informationDutySource]

def Facts.refusalFearedMisuse (f : Facts) : Guard := .all [
  .fact "Zu besorgen ist die Verwendung zu gesellschaftsfremden Zwecken" f.misuseFeared [refusalFearedSource],
  .fact "Ein nicht unerheblicher Nachteil für die Gesellschaft oder ein verbundenes Unternehmen ist zu besorgen" f.harmFeared [refusalFearedSource]]

def Facts.refusalWithResolution (f : Facts) : Guard := .all [
  .fact "Zu besorgen ist die Verwendung zu gesellschaftsfremden Zwecken" f.misuseFeared [refusalFearedSource, refusalResolutionSource],
  .fact "Ein nicht unerheblicher Nachteil für die Gesellschaft oder ein verbundenes Unternehmen ist zu besorgen" f.harmFeared [refusalFearedSource, refusalResolutionSource],
  .fact "Die Verweigerung beruht auf einem Beschluss der Gesellschafter" f.refusalResolution [refusalResolutionSource]]

def Facts.noContractDeviation (f : Facts) : Guard :=
  .fact "Der Gesellschaftsvertrag weicht von § 51a ab" f.attemptsDeviation [noDeviationSource]

def contractRightsRule (f : Facts) : Branch String :=
  ⟨"gmbh-45-contract-rights", [rightsByContractSource], f.subject,
   "Die Rechte bestimmen sich nach dem Gesellschaftsvertrag, soweit gesetzliche Vorschriften nicht entgegenstehen.", f.contractDeterminesRights, none⟩

def shareholderTaskRule (f : Facts) : Branch String :=
  ⟨"gmbh-46-shareholder-tasks", [taskNo1Source, taskNo2Source, taskNo5Source, taskNo8Source], f.subject,
   "Die bezeichnete Angelegenheit unterliegt der Bestimmung der Gesellschafter.", f.shareholderTask, none⟩

def majorityRule (f : Facts) : Branch String :=
  ⟨"gmbh-47-majority", [majoritySource], f.subject,
   "Die Bestimmung erfolgt durch Beschlussfassung nach der Mehrheit der abgegebenen Stimmen.", f.majorityPassed, none⟩

def oneEuroVoteRule (f : Facts) : Branch String :=
  ⟨"gmbh-47-one-euro-one-vote", [oneEuroOneVoteSource], f.subject,
   "Jeder Euro eines Geschäftsanteils gewährt eine Stimme.", f.oneEuroOneVote, none⟩

def proxyRule (f : Facts) : Branch String :=
  ⟨"gmbh-47-proxy-text-form", [proxyTextFormSource], f.subject,
   "Die Vollmacht ist wegen der Textform gültig.", f.proxyInTextForm, none⟩

def excludedVoterRule (f : Facts) : Branch String :=
  ⟨"gmbh-47-excluded-voter", [excludedOwnSource, excludedMatterSource], f.subject,
   "Der Gesellschafter hat in dieser Angelegenheit kein Stimmrecht und darf eines auch nicht für andere ausüben.", f.voterExcluded, none⟩

def videoMeetingRule (f : Facts) : Branch String :=
  ⟨"gmbh-48-video-meeting", [videoMeetingSource], f.subject,
   "Die Versammlung kann fernmündlich oder mittels Videokommunikation abgehalten werden.", f.videoMeetingPermitted, none⟩

def noMeetingRule (f : Facts) : Branch String :=
  ⟨"gmbh-48-no-meeting", [noMeetingSource], f.subject,
   "Die Abhaltung einer Versammlung ist nicht erforderlich, wenn sämtliche Gesellschafter in Textform einverstanden sind.", f.noMeetingRequired, none⟩

def halfLossRule (f : Facts) : Branch String :=
  ⟨"gmbh-49-half-capital-lost", [halfCapitalLostSource], f.subject,
   "Die Versammlung muss unverzüglich berufen werden, weil die Hälfte des Stammkapitals verloren ist.", f.halfCapitalLost, none⟩

def minorityDemandRule (f : Facts) : Branch String :=
  ⟨"gmbh-50-minority-demand", [minorityDemandSource], f.subject,
   "Die Minderheit darf unter Angabe von Zweck und Gründen die Berufung der Versammlung verlangen.", f.minorityDemandRight, none⟩

def selfConvocationRule (f : Facts) : Branch String :=
  ⟨"gmbh-50-self-convocation", [minorityDemandSource, selfConvocationSource], f.subject,
   "Die Minderheit kann die Berufung oder Ankündigung selbst bewirken, wenn dem Verlangen nicht entsprochen wird.", f.selfConvocationRight, none⟩

def invitationRule (f : Facts) : Branch String :=
  ⟨"gmbh-51-invitation", [invitationSource], f.subject,
   "Die Berufung erfolgt durch Einladung mittels eingeschriebener Briefe mit einer Frist von mindestens einer Woche.", f.invitationInDueForm, none⟩

def defectiveRule (f : Facts) : Branch String :=
  ⟨"gmbh-51-defective-meeting", [defectiveMeetingSource], f.subject,
   "Bei nicht ordnungsgemäßer Berufung können Beschlüsse nur gefasst werden, wenn sämtliche Gesellschafter anwesend sind.", f.defectiveMeetingAllPresent, none⟩

def unannouncedItemsRule (f : Facts) : Branch String :=
  ⟨"gmbh-51-unannounced-items", [unannouncedItemsSource], f.subject,
   "Über nicht rechtzeitig angekündigte Gegenstände kann nur beschlossen werden, wenn sämtliche Gesellschafter anwesend sind.", f.unannouncedItemsAllPresent, none⟩

def informationDutyRule (f : Facts) : Branch String :=
  ⟨"gmbh-51a-information-duty", [informationDutySource], f.subject,
   "Den Geschäftsführern obliegt unverzüglich Auskunft und Gestattung der Einsicht auf Verlangen.", f.informationDuty, none⟩

def refusalFearedRule (f : Facts) : Branch String :=
  ⟨"gmbh-51a-refusal-feared", [refusalFearedSource], f.subject,
   "Die Auskunft und Einsicht dürfen wegen zu besorgender gesellschaftsfremder Verwendung und eines nicht unerheblichen Nachteils verweigert werden.", f.refusalFearedMisuse, none⟩

def refusalResolutionRule (f : Facts) : Branch String :=
  ⟨"gmbh-51a-refusal-resolution", [refusalFearedSource, refusalResolutionSource], f.subject,
   "Die Verweigerung ist durch den erforderlichen Beschluss der Gesellschafter gedeckt.", f.refusalWithResolution, none⟩

def noDeviationRule (f : Facts) : Branch String :=
  ⟨"gmbh-51a-no-deviation", [noDeviationSource], f.subject,
   "Von den Vorschriften des § 51a kann im Gesellschaftsvertrag nicht abgewichen werden.", f.noContractDeviation, none⟩

def findings (f : Facts) : List (Branch String) :=
  [contractRightsRule f, shareholderTaskRule f, majorityRule f, oneEuroVoteRule f,
   proxyRule f, excludedVoterRule f, videoMeetingRule f, noMeetingRule f,
   halfLossRule f, minorityDemandRule f, selfConvocationRule f, invitationRule f,
   defectiveRule f, unannouncedItemsRule f, informationDutyRule f, refusalFearedRule f,
   refusalResolutionRule f, noDeviationRule f]

namespace Examples

def base : Facts := {
  subject := "Beschluss der Gesellschafter"
  stammkapital := 25000
  loss := 0
  minorityNominal := 2500
  voterNominal := 600
  voterVotes := 600
  yesVotes := 600
  castVotes := 1000
  invitationDays := 7
  announcementDays := 3
  task := "no1"
  lawContrary := .no
  proxyTextForm := .yes
  voterExcludedOwn := .no
  matterConcernsShareholder := .no
  allConsentTextVideo := .yes
  allConsentTextNoMeeting := .no
  purposeStated := .yes
  demandIgnored := .no
  factsCommunicated := .no
  registeredLetter := .yes
  defectivelyConvened := .no
  allPresent := .yes
  infoRequested := .yes
  misuseFeared := .no
  harmFeared := .no
  refusalResolution := .no
  attemptsDeviation := .no }

private def openBranch (branch : Branch String) : Bool :=
  !branch.supported && !branch.guard.established false

theorem majorityTieAndTaskCases :
    (majorityRule base).supported = true ∧
    (oneEuroVoteRule base).supported = true ∧
    (contractRightsRule base).supported = true ∧
    (contractRightsRule { base with lawContrary := .yes }).supported = false ∧
    (majorityRule { base with yesVotes := 500 }).supported = false ∧
    (shareholderTaskRule base).supported = true ∧
    (shareholderTaskRule { base with task := "no2" }).supported = true ∧
    (shareholderTaskRule { base with task := "no5" }).supported = true ∧
    (shareholderTaskRule { base with task := "no8" }).supported = true ∧
    (shareholderTaskRule { base with task := "" }).supported = false := by decide

theorem excludedVoterAndMeetingForms :
    (excludedVoterRule { base with voterExcludedOwn := .yes }).supported = true ∧
    (excludedVoterRule { base with matterConcernsShareholder := .yes }).supported = true ∧
    (excludedVoterRule base).supported = false ∧
    (videoMeetingRule base).supported = true ∧
    (videoMeetingRule { base with allConsentTextVideo := .no }).supported = false ∧
    (noMeetingRule { base with allConsentTextNoMeeting := .yes }).supported = true ∧
    (noMeetingRule base).supported = false ∧
    (proxyRule base).supported = true ∧
    (proxyRule { base with proxyTextForm := .no }).supported = false := by decide

theorem capitalLossAndMinorityThresholds :
    (halfLossRule { base with loss := 12500 }).supported = true ∧
    (halfLossRule { base with loss := 12499 }).supported = false ∧
    (minorityDemandRule base).supported = true ∧
    (minorityDemandRule { base with minorityNominal := 2499 }).supported = false ∧
    (selfConvocationRule { base with demandIgnored := .yes, factsCommunicated := .yes }).supported = true ∧
    openBranch (minorityDemandRule { base with purposeStated := .unknown }) = true := by decide

theorem invitationAndAnnouncementPeriods :
    (invitationRule base).supported = true ∧
    (invitationRule { base with invitationDays := 6 }).supported = false ∧
    (defectiveRule { base with defectivelyConvened := .yes }).supported = true ∧
    (defectiveRule base).supported = false ∧
    (unannouncedItemsRule { base with announcementDays := 2 }).supported = true ∧
    (unannouncedItemsRule base).supported = false := by decide

theorem informationRefusalCases :
    (informationDutyRule base).supported = true ∧
    (refusalFearedRule { base with misuseFeared := .yes, harmFeared := .yes }).supported = true ∧
    (refusalResolutionRule { base with misuseFeared := .yes, harmFeared := .yes, refusalResolution := .yes }).supported = true ∧
    (refusalResolutionRule { base with misuseFeared := .yes, harmFeared := .yes }).supported = false ∧
    openBranch (refusalResolutionRule { base with misuseFeared := .yes, harmFeared := .yes, refusalResolution := .unknown }) = true ∧
    (noDeviationRule { base with attemptsDeviation := .yes }).supported = true ∧
    (noDeviationRule base).supported = false := by decide

private def demo (id description : String) (f : Facts) : PackageCase :=
  ⟨"gmbh-meeting-" ++ id, description, findings f, none, [],
    ["Beträge, Stimmenzahlen und Fristen sind als Nat-Werte festgestellt; unbestimmte Rechtsbegriffe gehen als Evidence-Prämissen ein."]⟩

def cases : List PackageCase := [
  demo "majority-passes" "600 von 1000 abgegebenen Stimmen sind Ja zu der Feststellung des Jahresabschlusses; die Vollmacht liegt in Textform vor."
    base,
  demo "tie-refuted" "Je 500 Ja- und Nein-Stimmen bei 1000 abgegebenen Stimmen; streitig ist die Einforderung der Einlagen."
    { base with yesVotes := 500, task := "no2" },
  demo "excluded-voter" "Der Gesellschafter soll entlastet werden und die Beschlussfassung betrifft ein Rechtsgeschäft mit ihm; streitig ist die Bestellung der Geschäftsführer."
    { base with voterExcludedOwn := .yes, matterConcernsShareholder := .yes, task := "no5" },
  demo "video-and-no-meeting-consent" "Sämtliche Gesellschafter erklären sich in Textform einverstanden; streitig sind Ersatzansprüche gegen die Geschäftsführer."
    { base with allConsentTextNoMeeting := .yes, task := "no8" },
  demo "half-loss-self-convocation" "12500 des Stammkapitals von 25000 sind verloren; die Zehntel-Minderheit verlangt vergeblich die Berufung und teilt den Sachverhalt mit."
    { base with loss := 12500, demandIgnored := .yes, factsCommunicated := .yes },
  demo "minority-and-invitation-refuted" "Die Minderheit hält nur 2499 von 25000; die Einladung ist erst sechs Tage vorher abgesandt."
    { base with minorityNominal := 2499, invitationDays := 6 },
  demo "defective-and-unannounced-all-present" "Die Versammlung ist nicht ordnungsgemäß berufen und ein Gegenstand ist erst zwei Tage vorher angekündigt; sämtliche Gesellschafter sind anwesend."
    { base with defectivelyConvened := .yes, announcementDays := 2 },
  demo "information-refusal-with-resolution" "Die Verwendung zu gesellschaftsfremden Zwecken und ein nicht unerheblicher Nachteil sind zu besorgen; ein Gesellschafterbeschluss trägt die Verweigerung, der Vertrag will abweichen."
    { base with misuseFeared := .yes, harmFeared := .yes, refusalResolution := .yes, attemptsDeviation := .yes },
  demo "information-refusal-open" "Ob die Verwendung zu gesellschaftsfremden Zwecken zu besorgen ist und ob ein Gesellschafterbeschluss die Verweigerung trägt, ist ungeklärt."
    { base with misuseFeared := .unknown, harmFeared := .yes, refusalResolution := .unknown }
]

end Examples

def package : Package :=
  ⟨"shareholder-meetings", "Rechte, Aufgaben, Abstimmung und Versammlung der Gesellschafter nach §§ 45 bis 51a GmbHG", Examples.cases⟩

end GermanLegalLean.GmbHG.ShareholderMeetings
