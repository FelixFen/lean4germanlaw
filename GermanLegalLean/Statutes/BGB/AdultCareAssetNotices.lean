import GermanLegalLean.Statutes.BGB.AdultCareDepositBlocking

namespace GermanLegalLean.BGB.AdultCareAssetNotices

open AdultCareAppointment (Area CaseEvent CaseRef)
open AdultCareAssetManagement (AssetMatter)
open AdultCareDepositBlocking (CourtAct Relief atOrAfter verifiedAt verifiedEvent)
open AdultCareDutiesAndWishes (Matter)
open AdultCareLiquidityAndCustody (Account Funds Securities SecuredDeposit)
open KinshipAndParentage (Event)

abbrev financialId := "bgb.1846.1.1.immediate-financial-notice"
abbrev giroId := "bgb.1846.1.1.1.open-resident-current-account"
abbrev accountId := "bgb.1846.1.1.2.open-resident-investment-account"
abbrev securitiesId := "bgb.1846.1.1.3.open-depot-or-deposit-securities"
abbrev omissionId := "bgb.1846.1.1.4.omit-securities-custody"
abbrev contentId := "bgb.1846.2.1.notice-content"
abbrev balanceId := "bgb.1846.2.1.1.current-account-balance"
abbrev allocationId := "bgb.1846.2.1.2.investment-amount-interest-and-purpose"
abbrev holdingsId := "bgb.1846.2.1.3.securities-kind-extent-value-costs-and-returns"
abbrev reasonsId := "bgb.1846.2.1.4.omission-reasons-and-planned-custody"
abbrev blockingId := "bgb.1846.2.1.5.blocking-agreement-information"
abbrev startId := "bgb.1847.1.start-business-date-kind-and-extent"
abbrev closureId := "bgb.1847.1.end-existing-business"
abbrev alternativeId := "bgb.1848.1.approval-of-alternative-investment"
private abbrev securityId := "bgb.1842.1.adequate-protection-for-the-investment"
private abbrev exceptionId := "bgb.1843.3.1.no-custody-if-protection-does-not-require-it"

private def fact (src label : String) (value : Evidence) : Guard := .fact label value [src]
private def gap (src label : String) : Guard := fact src label .unknown
private def same (src label selected actual : String) : Guard :=
  if selected.isEmpty || actual.isEmpty then gap src label else .check label (selected == actual)

private def finding (object id : String) (sources : List String) (outcome : String) (g : Guard)
    (time : Option Tick := none) : Branch String :=
  ⟨"adult-care-asset-notices-" ++ id, sources, object, outcome, g, if g.established then time else none⟩

structure ActionOccurrence where
  event : CaseEvent := {}
  object : String := ""
  deriving Repr

def ActionOccurrence.verified (f : ActionOccurrence) (m : Matter) (object src label : String) : Guard := .all [
  m.carerEvent (verifiedEvent f.event) src label,
  same src "Der Verwaltungsvorgang betrifft genau den bezeichneten Gegenstand" object f.object]

structure CourtNotice where
  delivered : CaseEvent := {}
  identifiesAction : String := ""
  deriving Repr

def CourtNotice.arrivedFor (f : CourtNotice) (m : Matter) (action : ActionOccurrence) (src : String) : Guard := .all [
  m.carerAct (verifiedEvent f.delivered) m.office.order.court src "Anzeige beim zuständigen Betreuungsgericht ist für diesen Vorgang belegt",
  same src "Die Anzeige bezeichnet genau den auslösenden Verwaltungsvorgang" action.event.eventId f.identifiesAction,
  atOrAfter src "Die Anzeige erfolgt beim oder nach dem anzeigepflichtigen Vorgang"
    (verifiedAt action.event) (verifiedAt f.delivered)]

structure TimelinessCheck where
  action : String
  delivered : String
  withoutCulpableDelay : Evidence := .unknown
  deriving Repr

def TimelinessCheck.assessedFor (f : TimelinessCheck) (action : ActionOccurrence) (notice : CourtNotice) : Guard :=
  if !f.action.isEmpty && !f.delivered.isEmpty && f.action == action.event.eventId && f.delivered == notice.delivered.eventId then
    fact financialId "Für diese Mitteilung und ihren Auslöser ist Unverzüglichkeit rechtlich beurteilt" f.withoutCulpableDelay
  else gap financialId "Für genau diese Anzeige und ihren Auslöser ist die Unverzüglichkeit beurteilt"

inductive FinancialAction where
  | openCurrentAccount (account : Account)
  | creditExistingCurrentAccount (account : Account)
  | openInvestmentAccount (account : Account)
  | openDepot (depot : String) (forManagedSecuritiesOfResident : Evidence)
  | depositSecurities (securities : Securities) (custodyTaken : Evidence)
  | omitCustody (securities : Securities) (disregardedCustodyAsUnnecessary : Evidence)
  | other (identification : String) | unknown | disputed
  deriving Repr

def FinancialAction.reference : FinancialAction → String
  | .openCurrentAccount a | .creditExistingCurrentAccount a | .openInvestmentAccount a => a.reference
  | .openDepot d _ | .other d => d
  | .depositSecurities s _ | .omitCustody s _ => s.subject.asset
  | .unknown | .disputed => ""

def FinancialAction.source : FinancialAction → String
  | .openCurrentAccount _ | .creditExistingCurrentAccount _ => giroId
  | .openInvestmentAccount _ => accountId
  | .openDepot .. | .depositSecurities .. => securitiesId
  | .omitCustody .. => omissionId
  | _ => financialId

private def exactSecurities (m : Matter) (s : Securities) (src : String) : Guard := .all [
  .check "Wertpapier und Verwaltungsvorgang betreffen dasselbe Verfahren, Amt und denselben Prüfzeitpunkt"
    (m.context == s.subject.matter.context && m.office.order.reference == s.subject.matter.office.order.reference &&
      m.office.order.holder == s.subject.matter.office.order.holder && m.area == s.subject.matter.area &&
      m.question == s.subject.matter.question),
  s.inScope src]

def FinancialAction.qualifies (action : FinancialAction) (m : Matter) : Guard :=
  match action with
  | .openCurrentAccount a => a.currentFor m.context.person giroId
  | .creditExistingCurrentAccount _ => fact giroId "Der festgestellte Geldeingang war eine Girokontoeröffnung" .no
  | .openInvestmentAccount a => a.interestBearingFor m.context.person accountId
  | .openDepot depot forResident => .all [.check "Das eröffnete Depot ist bezeichnet" !depot.isEmpty,
      fact securitiesId "Der Betreuer eröffnet das Depot für die Vermögensverwaltung der betreuten Person" forResident]
  | .depositSecurities s deposited => .all [exactSecurities m s securitiesId,
      fact securitiesId "Geprüft ist die Hinterlegung genau dieser Wertpapiere" deposited]
  | .omitCustody s decision => .all [exactSecurities m s omissionId,
      .assumed "Für die Anzeige kommt es auf die Entscheidung des Betreuers an, die Verwahrung nach § 1843 Absatz 3 zu unterlassen" true [omissionId, reasonsId],
      fact omissionId "Der Betreuer hat die Depotverwahrung oder Hinterlegung als nicht geboten beurteilt" decision,
      match s.storage with
      | .otherwiseKept => .top
      | .unknown => gap omissionId "Anderweitige Verwahrung derselben Wertpapiere ist festgestellt"
      | .disputed => fact omissionId "Unterlassung der Depotverwahrung oder Hinterlegung ist streitig" .disputed
      | _ => fact omissionId "Depotverwahrung oder Hinterlegung wurde unterlassen" .no]
  | .other _ => .bottom
  | .unknown => gap financialId "Die Art des durchgeführten Verwaltungsvorgangs ist festgestellt"
  | .disputed => fact financialId "Die Art des durchgeführten Verwaltungsvorgangs ist streitig" .disputed

inductive Reported (α : Type) where
  | value (data : α) | omitted | unknown | disputed
  deriving Repr

def Reported.matches [BEq α] (actual : Reported α) (expected : Option α) (src label : String) : Guard :=
  match actual, expected with
  | .value a, some e => .check label (a == e)
  | .omitted, _ => fact src label .no
  | .disputed, _ => fact src label .disputed
  | _, _ => gap src label

inductive InterestTerms where
  | fixedBasisPoints (rate : Int) | variableTerms (reference : String) | none
  deriving BEq, Repr

inductive MoneyPurpose where
  | investment | disposal
  deriving BEq, Repr

inductive BlockingInformation where
  | agreement (reference : String) | noAgreement
  deriving BEq, Repr

structure FinancialFacts where
  currentBalanceCents : Option Int := none
  investmentAmountCents : Option Nat := none
  interest : Option InterestTerms := none
  purpose : Option MoneyPurpose := none
  classes : Option (List String) := none
  numberOfSecurities : Option Nat := none
  valueCents : Option Nat := none
  costsCents : Option Nat := none
  returnsCents : Option Nat := none
  omissionReasons : Option String := none
  intendedCustody : Option String := none
  blocking : Option BlockingInformation := none
  deriving Repr

structure FinancialContents where
  currentBalanceCents : Reported Int := .unknown
  investmentAmountCents : Reported Nat := .unknown
  interest : Reported InterestTerms := .unknown
  purpose : Reported MoneyPurpose := .unknown
  classes : Reported (List String) := .unknown
  numberOfSecurities : Reported Nat := .unknown
  valueCents : Reported Nat := .unknown
  costsCents : Reported Nat := .unknown
  returnsCents : Reported Nat := .unknown
  omissionReasons : Reported String := .unknown
  intendedCustody : Reported String := .unknown
  blocking : Reported BlockingInformation := .unknown
  deriving Repr

private def meaningfulText (f : Reported String) (source label : String) : Guard :=
  match f with
  | .value s => .check label !(s.toList.all Char.isWhitespace)
  | .omitted => fact source label .no
  | .unknown => gap source label
  | .disputed => fact source label .disputed

private def classDetails (f : Reported (List String)) (expected : Option (List String)) : Guard :=
  let label := "Die angegebenen Arten der Wertpapiere stimmen mit dem Bestand überein"
  match f, expected with
  | .value actual, some known => .check label (actual.all (known.contains ·) && known.all (actual.contains ·))
  | _, _ => f.matches expected holdingsId label

def FinancialContents.balance (f : FinancialContents) (facts : FinancialFacts) : Guard :=
  f.currentBalanceCents.matches facts.currentBalanceCents balanceId "Die Höhe des Guthabens ist richtig angegeben"

def FinancialContents.allocation (f : FinancialContents) (facts : FinancialFacts) : Guard := .all [
  f.investmentAmountCents.matches facts.investmentAmountCents allocationId "Die Höhe der Anlage ist richtig angegeben",
  f.interest.matches facts.interest allocationId "Die Verzinsung, gegebenenfalls anhand der bezeichneten Konditionen, ist richtig angegeben",
  f.purpose.matches facts.purpose allocationId "Die Bestimmung als Anlage- oder Verfügungsgeld ist richtig angegeben"]

def FinancialContents.securities (f : FinancialContents) (facts : FinancialFacts) : Guard := .all [
  classDetails f.classes facts.classes,
  f.numberOfSecurities.matches facts.numberOfSecurities holdingsId "Der Umfang des Bestands ist richtig angegeben",
  f.valueCents.matches facts.valueCents holdingsId "Der Wert des Bestands ist richtig angegeben",
  f.costsCents.matches facts.costsCents holdingsId "Die mit dem Bestand verbundenen Aufwendungen sind richtig angegeben",
  f.returnsCents.matches facts.returnsCents holdingsId "Die mit dem Bestand verbundenen Nutzungen sind richtig angegeben"]

def FinancialContents.omission (f : FinancialContents) (facts : FinancialFacts) : Guard := .all [
  meaningfulText f.omissionReasons reasonsId "Die Gründe der Entscheidung gegen eine Depotverwahrung oder Hinterlegung sind angegeben",
  f.omissionReasons.matches facts.omissionReasons reasonsId "Die Angaben benennen die vom Betreuer bei dieser Entscheidung herangezogenen Gründe",
  meaningfulText f.intendedCustody reasonsId "Die beabsichtigte anderweitige Verwahrung ist angegeben",
  f.intendedCustody.matches facts.intendedCustody reasonsId "Die Angaben bezeichnen die für diese Wertpapiere vorgesehene Verwahrung"]

def FinancialContents.blockingDisclosure (f : FinancialContents) (facts : FinancialFacts) : Guard :=
  f.blocking.matches facts.blocking blockingId "Die Anzeige legt den Status der Sperrvereinbarung für diese Position richtig offen"

structure ContentReview where
  action : String
  notice : String
  assessedAtThisNotice : Evidence := .unknown
  deriving Repr

def ContentReview.forNotice (f : ContentReview) (action : ActionOccurrence) (notice : CourtNotice) : Guard :=
  if !f.action.isEmpty && !f.notice.isEmpty && f.action == action.event.eventId && f.notice == notice.delivered.eventId then
    fact contentId "Die unabhängigen Vergleichsdaten betreffen genau diesen Vorgang und die Verhältnisse bei dieser Anzeige" f.assessedAtThisNotice
  else gap contentId "Die unabhängigen Vergleichsdaten sind gerade dieser Anzeige und ihrem Auslöser zugeordnet"

structure FinancialNotice where
  matter : Matter
  action : FinancialAction
  occurrence : ActionOccurrence := {}
  notice : CourtNotice := {}
  promptness : Option TimelinessCheck := none
  independentFacts : FinancialFacts := {}
  contentReview : Option ContentReview := none
  contents : FinancialContents := {}
  deriving Repr

def FinancialNotice.owed (f : FinancialNotice) : Guard :=
  let src := f.action.source
  let action := match f.action with
    | .unknown | .disputed => f.action.qualifies f.matter
    | _ => .all [f.action.qualifies f.matter, f.occurrence.verified f.matter f.action.reference src
        "Der bezeichnete Verwaltungsvorgang wurde durchgeführt"]
  .all [f.matter.covered src, action]

def FinancialNotice.delivered (f : FinancialNotice) : Guard := .all [f.owed,
  f.notice.arrivedFor f.matter f.occurrence financialId]

def FinancialNotice.prompt (f : FinancialNotice) : Guard := .all [f.delivered,
  match f.promptness with
  | some review => review.assessedFor f.occurrence f.notice
  | none => gap financialId "Unverzüglichkeit der konkreten Anzeige ist beurteilt"]

private def FinancialNotice.checkedDetails (f : FinancialNotice) (specific : Guard) : Guard :=
  let review := f.contentReview.map (·.forNotice f.occurrence f.notice) |>.getD
    (gap contentId "Unabhängig beurteilte Angaben zu den Verhältnissen bei dieser Anzeige sind zugeordnet")
  .all [f.delivered,
    if review.established then .all [review, specific]
    else fact contentId "Tatsächlich geprüfte Angaben für genau diesen Vorgang und diese Anzeige"
      (if review.gaps.any (·.evidence == .disputed) then .disputed else .unknown)]

def FinancialNotice.relevantDetails (f : FinancialNotice) : Option (String × String × Guard) :=
  match f.action with
  | .openCurrentAccount _ => some (balanceId, "Das Guthaben des eröffneten Girokontos ist in der Anzeige angegeben.", f.contents.balance f.independentFacts)
  | .openInvestmentAccount _ => some (allocationId, "Höhe, Verzinsung und Bestimmung der Anlage sind in der Anzeige angegeben.", f.contents.allocation f.independentFacts)
  | .openDepot .. | .depositSecurities .. => some (holdingsId, "Art, Umfang, Wert, Aufwendungen und Nutzungen der Wertpapiere sind in der Anzeige angegeben.", f.contents.securities f.independentFacts)
  | .omitCustody .. => some (reasonsId, "Gründe für das Unterlassen und die geplante Verwahrung sind in der Anzeige angegeben.", f.contents.omission f.independentFacts)
  | _ => none

def FinancialNotice.explicitMinimum (f : FinancialNotice) : Guard :=
  match f.relevantDetails with
  | some (_, _, specific) => f.checkedDetails (.all [specific, f.contents.blockingDisclosure f.independentFacts])
  | none => .all [f.owed, gap contentId "Der tatbestandlich einschlägige Pflichtinhalt der Anzeige ist festgestellt"]

def FinancialNotice.findings (f : FinancialNotice) : List (Branch String) :=
  let object := if f.action.reference.isEmpty then f.matter.question else f.action.reference
  let src := f.action.source
  let sources := if src == financialId then [financialId] else [financialId, src]
  [finding object "financial-notice-owed" sources "Der Vorgang ist dem Betreuungsgericht unverzüglich anzuzeigen." f.owed (verifiedAt f.occurrence.event),
   finding object "financial-notice-delivered" sources "Die Anzeige für diesen Vorgang ist beim Betreuungsgericht eingegangen." f.delivered (verifiedAt f.notice.delivered),
   finding object "financial-notice-prompt" [financialId] "Die zugeordnete Anzeige ist als unverzüglich festgestellt." f.prompt (verifiedAt f.notice.delivered),
   finding object "financial-notice-minimum" [contentId] "Die Anzeige enthält die ausdrücklich bezeichneten Mindestangaben für diesen Vorgang." f.explicitMinimum,
   finding object "financial-notice-blocking-disclosure" [blockingId] "Die Anzeige gibt den Status der Sperrvereinbarung richtig an."
      (f.checkedDetails (f.contents.blockingDisclosure f.independentFacts))] ++
  (f.relevantDetails.map (fun (id, description, g) => [finding object "financial-notice-specific-details" [id] description (f.checkedDetails g)])).getD [] ++
  match f.action with
  | .omitCustody s _ => [finding object "separate-objective-custody-exception" [omissionId, exceptionId]
      "Die Voraussetzungen der Ausnahme von der Verwahrungspflicht sind für das bezeichnete Wertpapier erfüllt." (.all [f.owed, s.exceptionApplies])]
  | _ => []

structure BusinessExtent where
  lineOfBusiness : String
  extent : String
  deriving BEq, Repr

inductive BusinessAction where
  | start (inResidentsName : Evidence) (qualifiesAsTrade : Evidence)
  | close (existingResidentBusiness : Evidence)
  | other | unknown | disputed
  deriving Repr

def BusinessAction.source : BusinessAction → String
  | .close _ => closureId
  | _ => startId

structure BusinessNotice where
  matter : Matter
  business : String
  action : BusinessAction
  occurrence : ActionOccurrence := {}
  notice : CourtNotice := {}
  reportedStart : Reported Tick := .unknown
  actualExtent : Option BusinessExtent := none
  reportedExtent : Reported BusinessExtent := .unknown
  deriving Repr

def BusinessNotice.owed (f : BusinessNotice) : Guard :=
  let src := f.action.source
  let classification := match f.action with
    | .start inName trade => .all [fact startId "Das neue Erwerbsgeschäft wurde im Namen der betreuten Person aufgenommen" inName,
        fact startId "Die aufgenommene Tätigkeit ist als Erwerbsgeschäft qualifiziert" trade]
    | .close trade => fact closureId "Die Aufgabe betrifft ein bestehendes Erwerbsgeschäft der betreuten Person" trade
    | .other => .bottom
    | .unknown => gap src "Aufnahme oder Aufgabe eines Erwerbsgeschäfts ist qualifiziert"
    | .disputed => fact src "Die rechtliche Bedeutung des Verwaltungsvorgangs ist streitig" .disputed
  let action := match f.action with
    | .unknown | .disputed => classification
    | _ => .all [classification,
        f.occurrence.verified f.matter f.business src "Die Aufnahme oder Aufgabe genau dieses Erwerbsgeschäfts ist belegt"]
  .all [f.matter.covered src, action]

def BusinessNotice.delivered (f : BusinessNotice) : Guard := .all [f.owed,
  f.notice.arrivedFor f.matter f.occurrence f.action.source]

def BusinessNotice.startDetails (f : BusinessNotice) : Guard := .all [f.delivered,
  match f.action with
  | .start .. => .all [f.reportedStart.matches (verifiedAt f.occurrence.event) startId "Der tatsächliche Beginn ist richtig angegeben",
      f.reportedExtent.matches (f.actualExtent.filter (fun v =>
        !(v.lineOfBusiness.toList.all Char.isWhitespace) && !(v.extent.toList.all Char.isWhitespace)))
        startId "Art und Umfang gerade dieses Erwerbsgeschäfts sind richtig angegeben"]
  | _ => .bottom]

def BusinessNotice.findings (f : BusinessNotice) : List (Branch String) :=
  let src := f.action.source
  [finding f.business "business-notice-owed" [src] "Der bezeichnete Vorgang zum Erwerbsgeschäft ist dem Betreuungsgericht anzuzeigen." f.owed (verifiedAt f.occurrence.event),
   finding f.business "business-notice-delivered" [src] "Die Anzeige für das konkrete Erwerbsgeschäft ist beim Betreuungsgericht eingegangen." f.delivered (verifiedAt f.notice.delivered)] ++
  match f.action with
  | .start .. => [finding f.business "business-notice-start-details" [startId]
      "Beginn, Art und Umfang des neuen Erwerbsgeschäfts sind in der Anzeige angegeben." f.startDetails]
  | _ => []

structure CoverageReview where
  context : CaseRef
  money : String
  account : String
  institution : String
  anyAdequateProtection : Evidence := .unknown
  deriving Repr

def CoverageReview.adequateFor (f : CoverageReview) (account : Account) (subject : AssetMatter) : Guard :=
  if f.context == subject.matter.context && f.money == subject.asset && f.account == account.reference &&
      f.institution == account.institution then
    fact securityId "Die Mitgliedschaft in einer nach § 1842 für diese Einlage geeigneten Sicherungseinrichtung ist geprüft"
      f.anyAdequateProtection
  else gap securityId "Die Beurteilung einer Sicherungseinrichtung ist auf diese Einlage, Bank und diesen Prüfzeitpunkt bezogen"

inductive Protection where
  | secured (evidence : SecuredDeposit)
  | adequateCoverageChecked (assessment : CoverageReview)
  | unknown | disputed
  deriving Repr

def Protection.adequateFor (f : Protection) (a : Account) (subject : AssetMatter) : Guard :=
  match f with
  | .secured p =>
    let evidence := p.protects a subject
    if evidence.established then evidence else
      fact securityId "Prüfung einer ausreichenden Sicherung der konkret gewählten Anlage" (if evidence.gaps.any (·.evidence == .disputed) then .disputed else .unknown)
  | .adequateCoverageChecked r => r.adequateFor a subject
  | .unknown => gap securityId "Sicherung für die konkret gewählte Anlage ist geprüft"
  | .disputed => fact securityId "Sicherung für die konkret gewählte Anlage ist streitig" .disputed

inductive InvestmentRoute where
  | onAccount (account : Account) (protection : Protection)
  | otherInvestment (description : String) (qualifiesAsActualInvestmentMethod : Evidence)
  | idle | unknown | disputed
  deriving Repr

def InvestmentRoute.alternative (f : InvestmentRoute) (subject : AssetMatter) : Guard :=
  match f with
  | .onAccount account insurance =>
    if account.reference.isEmpty || account.institution.isEmpty || account.owner.isEmpty then
      gap alternativeId "Konto, kontoführende Stelle und Inhaber sind für die gewählte Anlage identifiziert"
    else
      let standard := account.interestBearingFor subject.matter.context.person alternativeId
      .any [.deny standard, .all [
        .assumed "Auch die Anlage bei einem Kreditinstitut ohne ausreichende Sicherung nach § 1842 fällt nach der Gesetzesbegründung unter § 1848" true [alternativeId, securityId],
        .deny (insurance.adequateFor account subject)]]
  | .otherInvestment method investment => .all [.check "Die sonstige Anlageart ist bezeichnet" !method.isEmpty,
      fact alternativeId "Die beschriebene Verwendung ist im konkreten Fall als Anlegung von Geld einzuordnen" investment]
  | .idle => .bottom
  | .unknown => gap alternativeId "Die konkret gewählte Anlageart ist festgestellt"
  | .disputed => fact alternativeId "Die Anlageart für den Geldbestand ist streitig" .disputed

inductive InvestmentSelection where
  | planned (definitiveChoiceForTheseFunds : Evidence)
  | initiated (occurrence : ActionOccurrence)
  | retainedExisting | unknown | disputed
  deriving Repr

def InvestmentSelection.chosen (f : InvestmentSelection) (subject : AssetMatter) (transaction : String) : Guard :=
  match f with
  | .planned choice => fact alternativeId "Dieser Betreuer beabsichtigt genau diese neue Anlegung des bezeichneten Geldbetrags" choice
  | .initiated action => action.verified subject.matter transaction alternativeId "Die konkret bezeichnete Neuanlage wurde vorgenommen"
  | .retainedExisting => fact alternativeId "Der Betreuer nimmt die bezeichnete neue Anlegung vor" .no
  | .unknown => gap alternativeId "Eine neue Anlage des bezeichneten Geldbetrags ist ausgewählt oder vorgenommen"
  | .disputed => fact alternativeId "Die Vornahme oder Absicht der bezeichneten Neuanlage ist streitig" .disputed

inductive InvestmentApproval where
  | act (decision : CourtAct)
  | noEffectiveApproval (caseReview : Evidence)
  | unknown | disputed
  deriving Repr

def InvestmentApproval.establishedFor (f : InvestmentApproval) (s : AssetMatter) (transaction : String) : Guard :=
  match f with
  | .act decision =>
    let act := decision.inForce s .approveAlternativeInvestment transaction alternativeId
    if act.established then
      /- Im Wirksamkeitsbeleg bezeichnet der Empfänger den Adressaten der gerichtlichen
         Erklärung nach § 1855. Der Zeitpunkt bezieht sich auf das Wirksamwerden. -/
      let recipient := decision.effective.forRecipient s.matter.office.order.holder alternativeId
      .all [act, if recipient.established false then
        fact alternativeId "Der Wirksamkeitsbeleg und die Angabe zum Erklärungsempfänger nach § 1855 widersprechen sich" .disputed
      else recipient]
    else act
  | .noEffectiveApproval .yes => fact alternativeId "Wirksame gerichtliche Genehmigung genau dieser anderen Anlage liegt vor" .no
  | .noEffectiveApproval .disputed | .disputed => fact alternativeId "Wirksame gerichtliche Genehmigung dieser anderen Anlage ist streitig" .disputed
  | _ => gap alternativeId "Wirksame gerichtliche Genehmigung für die konkrete andere Anlage ist festgestellt"

structure AlternativeInvestment where
  funds : Funds
  transaction : String
  selection : InvestmentSelection
  route : InvestmentRoute
  relief : Relief := .unknown
  approval : InvestmentApproval := .unknown
  deriving Repr

def AlternativeInvestment.otherInvestment (f : AlternativeInvestment) : Guard := .all [f.funds.investmentMoney,
  .check "Das konkrete Anlagegeschäft ist bezeichnet" !f.transaction.isEmpty,
  f.selection.chosen f.funds.subject f.transaction, f.route.alternative f.funds.subject]

def AlternativeInvestment.approvalRequired (f : AlternativeInvestment) : Guard := .all [f.otherInvestment,
  .deny (f.relief.applies f.funds.subject .alternativeInvestment f.transaction alternativeId)]

def AlternativeInvestment.approvalEstablished (f : AlternativeInvestment) : Guard := .all [f.approvalRequired,
  f.approval.establishedFor f.funds.subject f.transaction]

def AlternativeInvestment.findings (f : AlternativeInvestment) : List (Branch String) := [
  finding f.transaction "investment-outside-standard" [alternativeId]
    "Für das bezeichnete Anlagegeld ist eine andere Art der Anlage vorgesehen oder vorgenommen worden." f.otherInvestment,
  finding f.transaction "alternative-investment-approval-required" [alternativeId]
    "Die konkrete andere Anlage bedarf der Genehmigung des Betreuungsgerichts." f.approvalRequired,
  finding f.transaction "alternative-investment-approval-established" [alternativeId]
    "Die erforderliche Genehmigung ist für diese konkrete andere Anlage wirksam festgestellt." f.approvalEstablished
    (match f.approval with | .act a => verifiedAt a.effective | _ => none)]

namespace Examples

private def ctx : CaseRef := ⟨"AG L · 33 XVII 85", "Robin Achim", 90⟩
private def court := "Betreuungsgericht L"
private def carer := "Sam Kern"
private def area : Area := .ordinary "Vermögensangelegenheiten"
private def event (id actor recipient subject : String) (time : Tick) : CaseEvent :=
  ⟨ctx.docket, ctx.person, id, actor, recipient, subject, Event.known time, .yes⟩

private def matter (question : String) : Matter :=
  let order : AdultCareAppointment.CourtOrder := {
    context := ctx, court := court, holder := carer, reference := "BESTELLUNG L85",
    issued := event "ERLASS L85" court "Akte" "BESTELLUNG L85" 12, appointsThisHolderInThisCase := .yes,
    notice := .ordinary (event "BEKANNTGABE L85" court carer "BESTELLUNG L85" 19) }
  let office : AdultCareAppointment.Scope.Facts := {
    order := order, assignments := [⟨area, .yes, .no⟩], completeAssignmentList := .yes,
    effectBasis := .ordinary ⟨{ ctx with asOf := 12 }, court, order.reference, order.issued.eventId, some 57, .yes⟩,
    stillOperativeInThisCase := .yes }
  ⟨office, area, question, "", .yes⟩

private def act (m : Matter) (id object : String) (atTime : Tick) : ActionOccurrence :=
  ⟨event id carer "Vermögensverwaltung" m.question atTime, object⟩

private def submit (m : Matter) (action : ActionOccurrence) (id : String) (atTime : Tick) : CourtNotice :=
  ⟨event id carer court m.question atTime, action.event.eventId⟩

private def notify (m : Matter) (action : FinancialAction) (name : String) : FinancialNotice :=
  let occurred := act m ("VOR-" ++ name) action.reference 35
  let delivered := submit m occurred ("ANZ-" ++ name) 41
  ⟨m, action, occurred, delivered,
    some ⟨occurred.event.eventId, delivered.delivered.eventId, .yes⟩, {},
    some ⟨occurred.event.eventId, delivered.delivered.eventId, .yes⟩, {}⟩

private def current : Account := ⟨"Girokonto L8", ctx.person, "Bank L", .current, .yes, .no⟩
private def savings : Account := ⟨"Anlagekonto R1", ctx.person, "Bank A", .investment, .yes, .yes⟩
private def giro : FinancialNotice := { notify (matter "Girokonto L8 neu") (.openCurrentAccount current) "L8" with
  independentFacts := { currentBalanceCents := some 0, blocking := some .noAgreement },
  contents := { currentBalanceCents := .value 0, blocking := .value .noAgreement } }
private def firstBalanceWrong : FinancialNotice := { giro with contents := { giro.contents with currentBalanceCents := .value 10000 } }
private def depositedIntoExisting : FinancialNotice := { giro with action := .creditExistingCurrentAccount current }
private def discovered : FinancialNotice := { giro with occurrence := { giro.occurrence with event :=
  { giro.occurrence.event with event := Event.known 9 } } }
private def openingUnconfirmed : FinancialNotice := { giro with occurrence := { giro.occurrence with event :=
  { giro.occurrence.event with event := ⟨.unknown, some 135⟩ } } }
private def otherCourt : FinancialNotice := { giro with notice := { giro.notice with delivered :=
  { giro.notice.delivered with recipient := "Anderes Gericht" } } }
private def requirementDisputed : FinancialNotice := { giro with
  promptness := giro.promptness.map (fun t => { t with withoutCulpableDelay := .disputed }) }
private def delayed : FinancialNotice := { giro with
  promptness := giro.promptness.map (fun t => { t with withoutCulpableDelay := .no }) }
private def falseAnchor : FinancialNotice := { giro with notice := { giro.notice with
  delivered := { giro.notice.delivered with event := Event.known 31 } } }
private def mixedDocuments : FinancialNotice := { giro with
  contentReview := some ⟨"ANDERER VORGANG", "ANDERE ANZEIGE", .yes⟩,
  contents := { giro.contents with currentBalanceCents := .omitted } }

private def interestAccount : FinancialNotice := {
    notify (matter "Anlagekonto R1 neu") (.openInvestmentAccount savings) "R1" with
  independentFacts := {
    investmentAmountCents := some 375500, interest := some (.fixedBasisPoints 210),
    purpose := some .disposal, blocking := some .noAgreement },
  contents := {
    investmentAmountCents := .value 375500, interest := .value (.fixedBasisPoints 210),
    purpose := .value .disposal, blocking := .value .noAgreement } }
private def badPurpose : FinancialNotice := { interestAccount with contents := { interestAccount.contents with purpose := .value .investment } }
private def missingRate : FinancialNotice := { interestAccount with contents := { interestAccount.contents with interest := .omitted } }
private def blockingUnknown : FinancialNotice := { interestAccount with contents := { interestAccount.contents with blocking := .unknown } }

private def emptyDepot : FinancialNotice := {
    notify (matter "Depot A14 neu") (.openDepot "Depot A14" .yes) "A14" with
  independentFacts := {
    classes := some [], numberOfSecurities := some 0, valueCents := some 0, costsCents := some 0,
    returnsCents := some 0, blocking := some .noAgreement },
  contents := {
    classes := .value [], numberOfSecurities := .value 0, valueCents := .value 0, costsCents := .value 0,
    returnsCents := .value 0, blocking := .value .noAgreement } }
private def securitiesMatter := matter "Unterbringung ausländischer Urkunden"
private def securities : Securities := ⟨⟨securitiesMatter, "Urkunden U18", .yes, .yes⟩, .share, .yes, .otherwiseKept⟩
private def deposit : FinancialNotice := {
    notify securitiesMatter (.depositSecurities { securities with storage := .unknown } .yes) "U18" with
  independentFacts := {
    classes := some ["A-Aktien", "B-Aktien"], numberOfSecurities := some 25,
    valueCents := some 228900, costsCents := some 900, returnsCents := some 3000,
    blocking := some (.agreement "Sperre A18") },
  contents := {
    classes := .value ["B-Aktien", "A-Aktien"], numberOfSecurities := .value 25,
    valueCents := .value 228900, costsCents := .value 900, returnsCents := .value 3000,
    blocking := .value (.agreement "Sperre A18") } }
private def lostCosts : FinancialNotice := { deposit with contents := { deposit.contents with costsCents := .omitted } }
private def omission : FinancialNotice := { notify securitiesMatter (.omitCustody securities .yes) "U18-O" with
  independentFacts := {
    omissionReasons := some "Verwahrer bisher erreichbar", intendedCustody := some "Brandschutzschrank B11",
    blocking := some .noAgreement },
  contents := {
    omissionReasons := .value "Verwahrer bisher erreichbar", intendedCustody := .value "Brandschutzschrank B11",
    blocking := .value .noAgreement } }
private def omissionWithoutReasons : FinancialNotice := { omission with contents := { omission.contents with omissionReasons := .omitted } }
private def mismatchExplanation : FinancialNotice := { omission with contents := {
  omission.contents with intendedCustody := .value "Schreibtisch U5" } }
private def omissionUncertain : FinancialNotice := { omission with action := .omitCustody securities .unknown }
private def foreignSecurity : FinancialNotice := { omission with action := .omitCustody { securities with subject := {
  securities.subject with matter := matter "Andere Wertpapierangelegenheit" } } .yes }

private def businessMatter := matter "Eröffnung Werkstatt W91"
private def extent : BusinessExtent := ⟨"Reparatur von Haushaltsgeräten", "Eine Werkstatt mit fünf Aufträgen pro Woche"⟩
private def started : BusinessNotice :=
  let trigger := act businessMatter "BETRIEBSBEGINN W91" "Werkstatt W91" 37
  ⟨businessMatter, "Werkstatt W91", .start .yes .yes, trigger, submit businessMatter trigger "ANZEIGE W91" 64,
    .value 37, some extent, .value extent⟩
private def ownBusiness : BusinessNotice := { started with action := .start .no .yes }
private def merePlannedBusiness : BusinessNotice := { started with occurrence := { started.occurrence with event :=
  { started.occurrence.event with event := ⟨.no, none⟩ } } }
private def wrongStartingDate : BusinessNotice := { started with reportedStart := .value 36 }
private def closed : BusinessNotice :=
  let m := matter "Aufgabe Papierhandel P23"
  let trigger := act m "BETRIEBSENDE P23" "Papierhandel P23" 41
  ⟨m, "Papierhandel P23", .close .yes, trigger, submit m trigger "ANZEIGE P23" 43, .unknown, none, .unknown⟩
private def closureAttributionUnclear : BusinessNotice := { closed with action := .close .unknown }

private def investmentAsset : AssetMatter := ⟨matter "Investment T22", "Geldbetrag T22", .yes, .yes⟩
private def fundPlan : AlternativeInvestment := {
  funds := { subject := investmentAsset, requiredForResidentExpenses := .no }, transaction := "Kauf Fonds T22",
  selection := .planned .yes, route := .otherInvestment "Geldmarktfonds" .yes, relief := .noneEstablished .yes }
private def approval : CourtAct := {
  kind := .approveAlternativeInvestment, question := investmentAsset.matter.question, asset := investmentAsset.asset,
  transaction := fundPlan.transaction,
  issued := event "BESCHLUSS T22" court carer investmentAsset.matter.question 53,
  effective := event "RECHTSKRAFT T22" court carer investmentAsset.matter.question 65,
  forOrder := "BESCHLUSS T22", legallyEffectiveForThisAct := .yes }
private def fundApproved : AlternativeInvestment := { fundPlan with approval := .act approval }
private def fundExecuted : AlternativeInvestment := { fundApproved with
  selection := .initiated (act investmentAsset.matter "KAUF T22" fundPlan.transaction 72) }
private def fundUnapproved : AlternativeInvestment := { fundPlan with approval := .noEffectiveApproval .yes }
private def approvalForOtherDeal : AlternativeInvestment := { fundPlan with approval := .act { approval with transaction := "ANDERER FONDS" } }
private def pendingApproval : AlternativeInvestment := { fundPlan with approval := .act { approval with effective :=
  { approval.effective with event := ⟨.unknown, some 165⟩ } } }
private def wrongAddressee : AlternativeInvestment := { fundPlan with approval := .act { approval with effective :=
  { approval.effective with recipient := "Depotbank" } } }
private def unknownAddressee : AlternativeInvestment := { fundPlan with approval := .act { approval with effective :=
  { approval.effective with recipient := "" } } }
private def heldFromBefore : AlternativeInvestment := { fundPlan with selection := .retainedExisting }
private def moneyNeededNow : AlternativeInvestment := { fundPlan with funds := { fundPlan.funds with requiredForResidentExpenses := .yes } }
private def exempt : AlternativeInvestment := { fundPlan with relief := .applicable ⟨.managementNecessity1860,
  .alternativeInvestment, ctx, investmentAsset.matter.office.order.reference, investmentAsset.asset, fundPlan.transaction, .yes⟩ }
private def wrongRelief : AlternativeInvestment := { fundPlan with relief := .applicable ⟨.statutory1859,
  .alternativeInvestment, ctx, investmentAsset.matter.office.order.reference, investmentAsset.asset, fundPlan.transaction, .yes⟩ }
private def effectiveDepositProtection : SecuredDeposit := ⟨ctx, investmentAsset.asset, savings.reference, savings.institution,
  "Einlagensicherung K", .yes, .yes⟩
private def ordinary : AlternativeInvestment := { fundPlan with route := .onAccount savings (.secured effectiveDepositProtection) }
private def inadequacy : CoverageReview := ⟨ctx, investmentAsset.asset, savings.reference, savings.institution, .no⟩
private def unsecured : AlternativeInvestment := { fundPlan with route := .onAccount savings (.adequateCoverageChecked inadequacy) }
private def protectionOpen : AlternativeInvestment := { fundPlan with route := .onAccount savings .unknown }
private def otherFundsProtection : AlternativeInvestment := { fundPlan with
  route := .onAccount savings (.adequateCoverageChecked { inadequacy with money := "Geldbetrag F12" }) }

private def yes (g : Guard) : Prop := g.established = true
private def no (g : Guard) : Prop := g.established false = true
private def openBy (g : Guard) : Prop := g.established = false ∧ g.established false = false
private instance (g : Guard) : Decidable (yes g) := inferInstanceAs (Decidable (g.established = true))
private instance (g : Guard) : Decidable (no g) := inferInstanceAs (Decidable (g.established false = true))
private instance (g : Guard) : Decidable (openBy g) := inferInstanceAs (Decidable (g.established = false ∧ g.established false = false))

theorem account_opening_not_inflows_and_distinct_notice_anchors :
    yes giro.owed ∧ yes giro.delivered ∧ yes giro.prompt ∧ yes giro.explicitMinimum ∧
    no firstBalanceWrong.explicitMinimum ∧ no depositedIntoExisting.owed ∧ no discovered.owed ∧
    openBy openingUnconfirmed.owed ∧ no otherCourt.delivered ∧ no falseAnchor.delivered ∧
    openBy requirementDisputed.prompt ∧ yes delayed.delivered ∧ no delayed.prompt ∧
    openBy mixedDocuments.explicitMinimum := by decide

theorem investment_notice_checks_all_three_details_and_discloses_blocking_status :
    yes interestAccount.owed ∧ yes interestAccount.explicitMinimum ∧ no badPurpose.explicitMinimum ∧
    no missingRate.explicitMinimum ∧ openBy blockingUnknown.explicitMinimum := by decide

theorem empty_depot_and_deposit_are_independent_notice_triggers :
    yes emptyDepot.owed ∧ yes emptyDepot.explicitMinimum ∧ yes deposit.owed ∧ yes deposit.explicitMinimum ∧
    no lostCosts.explicitMinimum := by decide

theorem reporting_an_omission_is_distinct_from_its_objective_justification :
    yes omission.owed ∧ yes omission.explicitMinimum ∧ no securities.exceptionApplies ∧
    no omissionWithoutReasons.explicitMinimum ∧ no mismatchExplanation.explicitMinimum ∧
    openBy omissionUncertain.owed ∧ no foreignSecurity.owed := by decide

theorem acquisition_and_closure_notices_check_separate_business_facts :
    yes started.owed ∧ yes started.delivered ∧ yes started.startDetails ∧
    no ownBusiness.owed ∧ no merePlannedBusiness.owed ∧ no wrongStartingDate.startDetails ∧
    yes closed.owed ∧ yes closed.delivered ∧ openBy closureAttributionUnclear.owed := by decide

theorem alternative_investment_distinguishes_plan_effective_approval_and_scope :
    yes fundPlan.approvalRequired ∧ openBy fundPlan.approvalEstablished ∧ yes fundApproved.approvalEstablished ∧
    yes fundExecuted.approvalEstablished ∧
    no fundUnapproved.approvalEstablished ∧ openBy approvalForOtherDeal.approvalEstablished ∧
    openBy pendingApproval.approvalEstablished ∧ no heldFromBefore.approvalRequired ∧
    no moneyNeededNow.approvalRequired ∧ yes exempt.otherInvestment ∧ no exempt.approvalRequired ∧
    openBy wrongRelief.approvalRequired := by decide

theorem bank_coverage_is_bound_to_the_actual_money_and_legal_route :
    no ordinary.approvalRequired ∧ yes unsecured.approvalRequired ∧
    openBy protectionOpen.approvalRequired ∧ openBy otherFundsProtection.approvalRequired := by decide

theorem effective_approval_requires_the_appointed_caretaker_as_addressee :
    yes fundApproved.approvalEstablished ∧ yes wrongAddressee.approvalRequired ∧
    openBy wrongAddressee.approvalEstablished ∧
    wrongAddressee.approvalEstablished.gaps.any (·.evidence == .disputed) = true ∧
    openBy unknownAddressee.approvalEstablished := by decide

private def row (id description : String) (checks : List (Branch String)) : PackageCase :=
  ⟨"VERMOEGENSANZEIGE-" ++ id, description, checks, some ctx.asOf, [], []⟩

def cases : List PackageCase := [
  row "CURRENT-ACCOUNT-OPENED" "Das neue Girokonto der betreuten Person wurde mit null Euro Anfangsguthaben eröffnet und entsprechend angezeigt." giro.findings,
  row "STARTING-BALANCE-INCORRECT" "Das neue Girokonto wurde angezeigt. Die Anzeige nennt 100 Euro, der geprüfte Anfangssaldo ist null Euro." firstBalanceWrong.findings,
  row "LATER-INFLOW-ON-CURRENT-ACCOUNT" "Der Betreuer nimmt einen Geldeingang vor. Das zugehörige Girokonto besteht schon." depositedIntoExisting.findings,
  row "ACCOUNT-OPENING-BEFORE-APPOINTMENT" "Die dokumentierte Girokontoeröffnung war vor Beginn der zugeordneten Bestellung." discovered.findings,
  row "ACCOUNT-OPENING-UNCONFIRMED" "Zu einer möglichen Kontoeröffnung ist ein Platzhalterdatum eingetragen. Die Eröffnung ist noch ungeklärt." openingUnconfirmed.findings,
  row "WRONG-COURT" "Der Betreuer hat die Anzeige zu einem anderen Gericht geschickt." otherCourt.findings,
  row "NOTICE-TOO-EARLY" "Die Mitteilung zu einem geplanten Konto erreicht das Gericht vor der Eröffnung." falseAnchor.findings,
  row "NOTICE-LEGAL-TIMELINESS-DISPUTED" "Die Mitteilung ging zu. Ob sie ohne schuldhaftes Zögern erfolgte, ist streitig." requirementDisputed.findings,
  row "NOTICE-WITH-CULPABLE-DELAY" "Das Gericht erhielt die Mitteilung. Die konkret zugeordnete Prüfung ergibt schuldhaftes Zögern." delayed.findings,
  row "COMPARISON-FACTS-FOR-OTHER-NOTICE" "Die zur Beurteilung zugeordneten Vergleichsdaten betreffen eine fremde Anzeige." mixedDocuments.findings,
  row "INTEREST-ACCOUNT-FOR-RESERVE" "Das neue Anlagekonto hält Verfügungsgeld. Höhe, Zins und Bestimmung sind richtig angegeben. Es besteht keine Sperrvereinbarung." interestAccount.findings,
  row "WRONG-MONEY-PURPOSE" "Die Anzeige bezeichnet Verfügungsgeld fälschlich als Anlagegeld." badPurpose.findings,
  row "INTEREST-RATE-OMITTED" "Der Betreuer hat die Verzinsung in der Anzeige bewusst ausgespart." missingRate.findings,
  row "BLOCKING-INFORMATION-UNKNOWN" "Die Anzeige wurde vorgelegt. Es ist offen, ob sie den festgestellten Status der Sperrvereinbarung enthält." blockingUnknown.findings,
  row "EMPTY-DEPOT-OPENED" "Ein Depot für die verwaltete Vermögensposition wurde eröffnet und mit einem leeren Bestand angezeigt." emptyDepot.findings,
  row "SECURITIES-DEPOSITED" "Die Anzeige für hinterlegte Wertpapiere enthält richtig zugeordnete Angaben trotz umgekehrter Reihenfolge der Wertpapierklassen." deposit.findings,
  row "CUSTODY-COSTS-OMITTED" "Art, Umfang und Wert sind bekannt. In der zugegangenen Anzeige fehlen die Aufwendungen." lostCosts.findings,
  row "CUSTODY-DECISION-REPORTED" "Der Betreuer hält Verwahrung nach § 1843 für entbehrlich und meldet seine Gründe und die vorgesehene Verwahrung. Der objektive Sicherungsbedarf ist belegt." omission.findings,
  row "OMISSION-REASON-NOT-GIVEN" "Nach unterlassener Depotverwahrung meldet der Betreuer den geplanten Ort der Verwahrung ohne die Gründe der Entscheidung." omissionWithoutReasons.findings,
  row "WRONG-PLANNED-CUSTODY-DESCRIBED" "Die Begründung passt. Die Anzeige benennt einen anderen Ort als den in der konkreten Verwahrungsplanung festgestellten." mismatchExplanation.findings,
  row "OMISSION-DECISION-UNCONFIRMED" "Wertpapiere werden anders verwahrt. Der Betreuer hat sich nach bisheriger Aktenlage möglicherweise noch nicht zur gesetzlich vorgesehenen Verwahrung entschieden." omissionUncertain.findings,
  row "OTHER-SECURITIES-MATTER" "Die Angaben zur Verwahrung betreffen einen anderen Vermögensvorgang im selben Verfahren." foreignSecurity.findings,
  row "BUSINESS-STARTS-FOR-RESIDENT" "Der Betreuer nimmt einen Reparaturbetrieb im Namen der betreuten Person auf und zeigt Beginn, Art und Umfang an." started.findings,
  row "BUSINESS-STARTS-IN-OWN-NAME" "Der Betreuer eröffnet eine eigene Werkstatt." ownBusiness.findings,
  row "BUSINESS-UNREALIZED-PLAN" "Es gibt eine Planung, der Betrieb wurde bis zur Prüfung ausdrücklich nicht aufgenommen." merePlannedBusiness.findings,
  row "WRONG-BUSINESS-START" "Die Anzeige bezeichnet einen früheren Tag als Beginn des Erwerbsgeschäfts." wrongStartingDate.findings,
  row "BUSINESS-CLOSURE-REPORTED" "Der bestehende Papierhandel der betreuten Person wird aufgegeben. Das zuständige Gericht erhält die Anzeige." closed.findings,
  row "BUSINESS-CLOSURE-ATTRIBUTION-OPEN" "Ob der aufgegebene Betrieb der betreuten Person zugeordnet war, ist ungeklärt." closureAttributionUnclear.findings,
  row "ALTERNATIVE-INVESTMENT-SELECTED" "Ein Geldmarktfonds ist für den bezeichneten, nicht benötigten Geldbetrag ausgewählt. Ob eine Genehmigung vorliegt, ist offen." fundPlan.findings,
  row "ALTERNATIVE-INVESTMENT-APPROVED" "Das zuständige Gericht hat für genau den vorgesehenen Fondskauf den wirksamen Genehmigungsbeschluss erlassen." fundApproved.findings,
  row "ALTERNATIVE-INVESTMENT-EXECUTED" "Der zuvor wirksam genehmigte Fondskauf ist für diesen Geldbetrag durchgeführt worden." fundExecuted.findings,
  row "ALTERNATIVE-INVESTMENT-APPROVAL-ABSENT" "Die auf Geschäft und Anlagebetrag bezogene Prüfung hat das Fehlen einer wirksamen Genehmigung ausdrücklich festgestellt." fundUnapproved.findings,
  row "APPROVAL-OF-ANOTHER-TRANSACTION" "Ein wirksamer gerichtlicher Beschluss betrifft einen anderen Anlagevertrag." approvalForOtherDeal.findings,
  row "APPROVAL-EFFECT-UNCONFIRMED" "Der Beschluss wurde erlassen, seine Wirkung wurde noch nicht festgestellt. Ein Platzhalterdatum steht in der Akte." pendingApproval.findings,
  row "APPROVAL-ADDRESSED-TO-DEPOT-BANK" "Laut Akte ist die Genehmigung wirksam. Die einzige belegte gerichtliche Erklärung nennt die Depotbank als Empfängerin." wrongAddressee.findings,
  row "APPROVAL-ADDRESSEE-UNKNOWN" "Der Wirksamkeitsbeleg enthält noch keine Angabe zur Person, gegenüber der das Gericht die Genehmigung erklärt hat." unknownAddressee.findings,
  row "MONEY-NEEDED-FOR-EXPENSES" "Der Betrag wird für konkrete Ausgaben der betreuten Person gebraucht." moneyNeededNow.findings,
  row "EXISTING-INVESTMENT-RETAINED" "Das vorhandene Investment wird ohne Neuanlage fortgeführt." heldFromBefore.findings,
  row "RELIEF-COVERS-ALTERNATIVE-INVESTMENT" "Die für genau dieses Anlagegeschäft wirksame gerichtliche Befreiung umfasst § 1848." exempt.findings,
  row "RELIEF-DOES-NOT-ESTABLISH-ALTERNATIVE-INVESTMENT-EXEMPTION" "Für die andere Anlage wird auf eine gesetzliche Befreiung nach § 1859 verwiesen. Eine einschlägige Befreiung für die Genehmigung der anderen Anlage bleibt ungeklärt." wrongRelief.findings,
  row "ORDINARY-PROTECTED-ACCOUNT" "Die neue Anlage ist auf einem nach § 1841 Absatz 2 geeigneten Konto mit ausreichend gesicherter Einlage vorgesehen." ordinary.findings,
  row "ACCOUNT-WITHOUT-REQUIRED-SECURITY" "Ein im Übrigen geeignetes Anlagekonto ist ausgewählt. Die zugeordnete Prüfung bestätigt das Fehlen einer ausreichenden Sicherung." unsecured.findings,
  row "ACCOUNT-PROTECTION-UNKNOWN" "Der Betreuer wählt ein im Übrigen geeignetes Anlagekonto. Ob eine ausreichende Sicherung besteht, ist offen." protectionOpen.findings,
  row "ACCOUNT-PROTECTION-OF-OTHER-FUNDS" "Ein Befund über die fehlende Sicherung bezieht sich auf einen anderen Geldbestand. Die Prüfung dieses Betrags bleibt offen." otherFundsProtection.findings]

end Examples

def package : Package := ⟨"adult-care-asset-notices", "Anzeigen der Vermögensverwaltung und Genehmigung anderer Anlagen nach §§ 1846–1848 BGB", Examples.cases⟩

end GermanLegalLean.BGB.AdultCareAssetNotices
