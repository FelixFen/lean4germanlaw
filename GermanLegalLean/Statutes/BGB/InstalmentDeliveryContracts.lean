import GermanLegalLean.Statutes.BGB.ConsumerLoanScope
import GermanLegalLean.Statutes.BGB.Form

namespace GermanLegalLean.BGB.InstalmentDeliveryContracts

open AvoidanceGrounds (Moment Observation)
open ConsumerLoanScope (Assessment)
open LoanObligations (LoanRef)

abbrev formalSource := "bgb.510.1.1.written-form-for-listed-delivery-contracts"
abbrev connectedGoodsSource := "bgb.510.1.1.1.a-set-of-goods-delivered-and-paid-in-instalments"
abbrev regularGoodsSource := "bgb.510.1.1.2.regular-delivery-of-similar-goods"
abbrev recurringPurchaseSource := "bgb.510.1.1.3.recurring-acquisition-or-purchase-duty"
abbrev retrievalSource := "bgb.510.1.2.retrieval-and-reproducible-storage-at-conclusion"
abbrev textSource := "bgb.510.1.3.communicate-contract-content-in-text-form"
abbrev withdrawalSource := "bgb.510.2.withdrawal-outside-distance-and-off-premises-channels"
abbrev exceptionSource := "bgb.510.3.qualified-exceptions-to-withdrawal"

private def fact (s label : String) (e : Evidence) : Guard := .fact label e [s]
private def mark (o : Observation) : Option Tick := o.when?.bind Moment.tick?

structure ConnectedGoods where
  goods : List String
  soldAsOneSet : Evidence
  deliveryInParts : Evidence
  considerationForWholeSetPayableInInstalments : Evidence
  deriving Repr

structure SimilarDeliveries where
  group : String
  legallyOfSameKind : Evidence
  regularDelivery : Evidence
  deriving Repr

structure RecurringDuty where
  subject : String
  obligationToAcquireOrTake : Evidence
  deriving Repr

structure DeliveryShape where
  connected : Assessment ConnectedGoods := .unknown
  similar : Assessment SimilarDeliveries := .unknown
  recurring : Assessment RecurringDuty := .unknown
  deriving Repr

inductive Family where
  | soldTogether | similarGoods | recurringPurchase
  deriving Repr

def Family.source : Family → String
  | .soldTogether => connectedGoodsSource | .similarGoods => regularGoodsSource | .recurringPurchase => recurringPurchaseSource

def Family.label : Family → String
  | .soldTogether => "Die zusammengehörend verkauften Sachen werden in Teilleistungen geliefert und insgesamt in Teilzahlungen bezahlt."
  | .similarGoods => "Der Vertrag hat regelmäßige Lieferung von Sachen derselben rechtlichen Art zum Gegenstand."
  | .recurringPurchase => "Der Vertrag verpflichtet zu einem wiederkehrenden Erwerb oder Bezug von Sachen."

def DeliveryShape.scope (shape : DeliveryShape) (family : Family) : Guard :=
  let src := family.source
  match family with
  | .soldTogether => shape.connected.guard src "Zusammengehörend verkaufte Sachen" fun terms =>
      .all [.check "Mindestens zwei konkrete und verschiedene Sachen sind benannt"
          (2 ≤ terms.goods.eraseDups.length && !terms.goods.any String.isEmpty),
        fact src "Die genannten Sachen werden als zusammengehörend verkauft" terms.soldAsOneSet,
        fact src "Die genannten Sachen sind nach Vertrag in Teilleistungen zu liefern" terms.deliveryInParts,
        fact src "Gerade das Gesamtentgelt für die Sachen ist in Teilzahlungen geschuldet"
          terms.considerationForWholeSetPayableInInstalments]
  | .similarGoods => shape.similar.guard src "Regelmäßige Lieferung von Sachen gleicher Art" fun terms =>
      .all [.check "Gruppe der konkret regelmäßig zu liefernden Sachen ist bezeichnet" !terms.group.isEmpty,
        fact src "Die betreffenden Sachen sind rechtlich gleicher Art" terms.legallyOfSameKind,
        fact src "Der Vertrag verpflichtet zur regelmäßigen Lieferung dieser Sachen" terms.regularDelivery]
  | .recurringPurchase => shape.recurring.guard src "Wiederkehrende Erwerbs- oder Bezugspflicht" fun terms =>
      .all [.check "Gegenstand des wiederkehrenden Erwerbs oder Bezugs ist bezeichnet" !terms.subject.isEmpty,
        fact src "Der Vertrag verpflichtet zu wiederkehrendem Erwerb oder Bezug dieser Sachen"
          terms.obligationToAcquireOrTake]

def DeliveryShape.qualified (s : DeliveryShape) : Guard :=
  .any ([.soldTogether, .similarGoods, .recurringPurchase].map s.scope)

structure DeliveryCase where
  transaction : ConsumerContractScope.Facts
  concluded : Moment
  asOf : Moment
  shape : DeliveryShape
  pledge : Assessment ConsumerLoanScope.DeliveredPledge := .unknown
  employer : Assessment ConsumerLoanScope.EmployerLoan := .unknown
  publicInterest : Assessment ConsumerLoanScope.PublicLoan := .unknown
  court : Assessment ConsumerLoanScope.CourtFile := .unknown
  deriving Repr

def DeliveryCase.ref (c : DeliveryCase) : LoanRef :=
  ⟨c.transaction.contract.id,c.transaction.contract.business,c.transaction.contract.customer⟩

def DeliveryCase.subject (c : DeliveryCase) : String :=
  s!"Ratenlieferungsvertrag {c.ref.loan} zwischen {c.ref.lender} und {c.ref.borrower}"

def DeliveryCase.basis (c : DeliveryCase) : Guard := .all [
  c.transaction.base, c.transaction.roles, c.transaction.closed,
  .check "Vertragsabschluss und Auswertung verwenden die datumsgleichen belegten Zeitmarken"
    (c.concluded.tick? == some c.transaction.contract.atTime && c.asOf.tick? == some c.transaction.asOf),
  .check "Der tatsächlich bezeichnete Vertrag wurde im geprüften Postreform-Zeitraum abgeschlossen"
    (ConsumerLoanScope.reformCutoff.noLaterThan c.concluded)]

def DeliveryCase.family (c : DeliveryCase) (family : Family) : Guard :=
  .all [c.basis, c.shape.scope family]

def DeliveryCase.qualified (c : DeliveryCase) : Guard := .all [c.basis, c.shape.qualified]

def DeliveryCase.context (c : DeliveryCase) : ConsumerLoanScope.Context :=
  ⟨c.ref,c.concluded,c.asOf,.concluded,c.transaction.contract.businessStatus,c.transaction.contract.customerStatus,
    .no,.yes,c.transaction.contract.normApplicable⟩

structure RetrievalFile where
  contract : LoanRef
  provisionAt : Moment
  abilityToRetrieveFullTerms : Evidence := .unknown
  coversAllApplicableTermsAndConditions : Evidence := .unknown
  storesInReproducibleForm : Evidence := .unknown
  availableAlreadyAtContractConclusion : Evidence := .unknown
  deriving Repr

def RetrievalFile.applies (p : RetrievalFile) (c : DeliveryCase) : Guard :=
  c.context.sameLoan p.contract retrievalSource "Abruf- und Speichernachweis" (.all [
    fact retrievalSource "Vertragsbestimmungen konnten bei Abschluss für genau diesen Verbraucher abgerufen werden"
      p.abilityToRetrieveFullTerms,
    fact retrievalSource "Sämtliche Vertragsbestimmungen einschließlich eventuell geltender AGB sind erfasst"
      p.coversAllApplicableTermsAndConditions,
    fact retrievalSource "Verbraucher konnte die Bestimmungen in wiedergabefähiger Form speichern"
      p.storesInReproducibleForm,
    if p.availableAlreadyAtContractConclusion == .yes && !p.provisionAt.noLaterThan c.concluded then
      fact retrievalSource "Die positive Zugriffsfeststellung und das spätere Eröffnungsdatum widersprechen einander" .disputed
    else fact retrievalSource "Die Zugriffsmöglichkeit bestand tatsächlich bei diesem Vertragsschluss"
      p.availableAlreadyAtContractConclusion])

def DeliveryCase.writingRequired (c : DeliveryCase) (r : Assessment RetrievalFile) : Guard := .all [
  c.qualified,
  .deny (r.guard retrievalSource "Rechtlich zugeordneter vollständiger Abruf und Speicherung bei Vertragsschluss"
    (·.applies c))]

structure ContractWriting where
  contract : LoanRef
  exactTerms : String
  form : Form.Facts
  coversSameTermsAtConclusion : Evidence := .unknown
  deriving Repr

def ContractWriting.valid (w : ContractWriting) (c : DeliveryCase) : Guard :=
  c.context.sameLoan w.contract formalSource "Beurteilte Vertragsurkunde" (.all [
    .check "Bezeichnete Urkunde enthält beide Vertragserklärungen" (!w.exactTerms.isEmpty && w.form.declarations.isContract),
    fact formalSource "Die geprüfte Form erfasst die tatsächlich vereinbarten Vertragsbedingungen bei diesem Abschluss"
      w.coversSameTermsAtConclusion,
    Form.writtenForm w.form])

structure Notification where
  contract : LoanRef
  fromBusiness : String
  toCustomer : String
  notice : String
  received : Observation
  actualText : Form.DeclarationFacts
  fullMatchingContractContent : Evidence := .unknown
  deriving Repr

def Notification.complies (n : Notification) (c : DeliveryCase) : Guard :=
  c.context.sameLoan n.contract textSource "Vertragsmitteilung" (.all [
    c.qualified,
    .check "Textmitteilung ist vom richtigen Unternehmer an den konkreten Verbraucher adressiert"
      (!n.notice.isEmpty && n.fromBusiness == c.ref.lender && n.toCustomer == c.ref.borrower),
    n.received.seen c.asOf "Tatsächlicher Erhalt der Textmitteilung" [textSource],
    (match n.received.when? with
     | some arrived => .check "Die zugeordnete Textmitteilung liegt beim tatsächlichen Vertragsschluss oder danach vor"
         (c.concluded.noLaterThan arrived)
     | none => fact textSource "Verhältnis der tatsächlichen Textmitteilung zum Vertragsabschluss ist offen" .unknown),
    fact textSource "Mitteilung enthält den tatsächlichen gesamten Vertragsinhalt dieses Ratenlieferungsvertrags"
      n.fullMatchingContractContent,
    Form.textForm { declarations := .single n.actualText }])

def DeliveryCase.excludedWithdrawal (c : DeliveryCase) : Guard := .any [
  c.pledge.guard exceptionSource "Haftung auf schon übergebene Pfandsache begrenzt" (·.guard c.context),
  c.employer.guard exceptionSource "Rechtlich begünstigte Nebenleistung des Arbeitgebers" (·.guard c.context),
  c.publicInterest.guard exceptionSource "Bezeichnete öffentliche, rechtlich begünstigte Regelung für den begrenzten Personenkreis"
    (·.guard c.context),
  c.court.guard exceptionSource "Qualifiziertes gerichtliches Protokoll oder gerichtlicher Vergleichsbeschluss im erfassten Umfang"
    (·.guard c.context)]

def DeliveryCase.withdrawalRight (c : DeliveryCase) : Guard := .all [
  c.qualified, .deny c.transaction.distance, .deny c.transaction.offPremises, .deny c.excludedWithdrawal]

structure WithdrawalConfirmation where
  contract : LoanRef
  recipient : String
  declarant : String
  effectiveEvent : Observation
  completedUnderSection355ForThisContract : Evidence := .unknown
  deriving Repr

def WithdrawalConfirmation.exercise (w : WithdrawalConfirmation) (c : DeliveryCase) : Guard :=
  c.context.sameLoan w.contract withdrawalSource "Verbraucherwiderruf" (.all [
    c.withdrawalRight,
    .check "Ausübung stammt vom richtigen Verbraucher gegenüber dem konkreten Unternehmer"
      (w.recipient == c.ref.lender && w.declarant == c.ref.borrower),
    w.effectiveEvent.seen c.asOf "Rechtlich bezeugte Widerrufsausübung" [withdrawalSource],
    (match w.effectiveEvent.when? with
     | some x => .check "Der bestätigte Widerruf folgt jedenfalls dem tatsächlichen Vertragsschluss" (c.concluded.noLaterThan x)
     | none => fact withdrawalSource "Zeitbezug des Widerrufs ist offen" .unknown),
    fact withdrawalSource "Die konkret ausgeübte Erklärung genügt nach eigenständiger Prüfung § 355 und den einschlägigen Fristregeln"
      w.completedUnderSection355ForThisContract])

private def branch (id text : String) (c : DeliveryCase) (src : List String) (g : Guard)
    (eventAt : Option Tick := none) : Branch String :=
  ⟨"instalment-delivery-" ++ id, src, c.subject, text, g, if g.established then eventAt else none⟩

def familyRule (c : DeliveryCase) (s : Family) : Branch String :=
  branch s.source s.label c [formalSource,s.source] (c.family s) c.concluded.tick?

def writingRule (c : DeliveryCase) (r : Assessment RetrievalFile) : Branch String :=
  branch "written-form-is-required" "Der bezeichnete Vertrag bedarf bei belegtem Fehlen der Abrufausnahme der Schriftform."
    c [formalSource,retrievalSource] (c.writingRequired r) c.concluded.tick?

def writingSatisfiedRule (c : DeliveryCase) (r : Assessment RetrievalFile) (w : ContractWriting) : Branch String :=
  branch "written-form-satisfied" "Die konkret gebotene Schriftform ist für die bezeugten Vertragserklärungen erfüllt."
    c [formalSource] (.all [c.writingRequired r,w.valid c]) c.concluded.tick?

def retrievalRule (c : DeliveryCase) (r : Assessment RetrievalFile) : Branch String :=
  branch "retrieval-exception" "Abruf und wiedergabefähige Speicherung der vollständigen Vertragsbestimmungen sind bei Vertragsschluss möglich. Die Schriftformpflicht ist dadurch verdrängt."
    c [retrievalSource] (.all [c.qualified,r.guard retrievalSource "Abruf und Speicherbarkeit bei Abschluss" (·.applies c)])
    c.concluded.tick?

def notificationDutyRule (c : DeliveryCase) : Branch String :=
  branch "text-notification-required" "Der Unternehmer muss dem Verbraucher den Vertragsinhalt in Textform mitteilen."
    c [textSource] c.qualified c.concluded.tick?

def notificationRule (c : DeliveryCase) (n : Notification) : Branch String :=
  branch "text-notification-satisfied" "Der tatsächlich übermittelte Vertragsinhalt erfüllt die konkret geprüfte Pflicht zur Mitteilung in Textform."
    c [textSource] (n.complies c) (mark n.received)

def withdrawalRule (c : DeliveryCase) : Branch String :=
  branch "withdrawal-right-under-section-355" "Für den konkret geschlossenen Ratenlieferungsvertrag besteht das eigenständige Widerrufsrecht nach § 510 Abs. 2 und § 355."
    c [withdrawalSource] c.withdrawalRight c.concluded.tick?

def exceptionRule (c : DeliveryCase) : Branch String :=
  branch "exempt-from-this-withdrawal-right"
    "Die bezeugte Ausnahme sperrt das Widerrufsrecht aus § 510 Abs. 2 im jeweils bezeichneten Umfang."
    c [exceptionSource] (.all [c.qualified,c.excludedWithdrawal]) c.concluded.tick?

def withdrawnRule (c : DeliveryCase) (w : WithdrawalConfirmation) : Branch String :=
  branch "withdrawal-exercised-under-typed-section-355-connection"
    "Die im konkret zugeordneten Vertrag belegte Ausübung des §-355-Widerrufs folgt aus dem getrennt belegten Widerrufsrecht und den zugeordneten Ausübungstatsachen."
    c [withdrawalSource] (w.exercise c) (mark w.effectiveEvent)

namespace Examples

def m (d : Std.Time.Day.Ordinal) : Moment := ⟨Std.Time.PlainDate.ofYearMonthDayClip 2026 12 d,1000⟩
def borrower := "Verbraucherin B"
def provider := "Buchhändler H"
def ref : LoanRef := ⟨"Ratenlieferung R10",provider,borrower⟩
private def marked (s : String) (d : Std.Time.Day.Ordinal) : PerformanceBreach.Occurrence :=
  ⟨s,(m d).tick?.getD 0,.yes⟩
def sale : ConsumerContractScope.Facts :=
  let closing := marked "Erklärungen im Geschäft" 3
  { asOf := (m 20).tick?.getD 0
    contract := ⟨ref.loan,borrower,provider,closing.atTime,.yes,.yes,.given .yes,.given .yes,.yes⟩
    sales := {
      faceAtConclusion := ⟨some ⟨closing,.business,ConsumerContractScope.Examples.shop,.yes⟩,.yes⟩
      distanceAtConclusion := ⟨none,.yes⟩
      consumerOffer := ⟨none,.yes⟩
      precedingApproach := ⟨none,.yes⟩
      trip := ⟨none,.yes⟩
      negotiationsExhaustive := .yes
      organisedDistanceSalesOrService := .no } }

def together : DeliveryCase :=
  ⟨sale,m 3,m 20,{ connected := .recorded ⟨["Band 1","Band 2"],.yes,.yes,.yes⟩ },
    .absent .yes,.absent .yes,.absent .yes,.absent .yes⟩
private def sameSeries : DeliveryCase :=
  { together with shape := { similar := .recorded ⟨"Gleichartige Münzen",.yes,.yes⟩ } }
private def subscription : DeliveryCase :=
  { together with shape := { recurring := .recorded ⟨"Lernkarten",.yes⟩ } }
private def casual : DeliveryCase :=
  { together with shape := {
      connected := .absent .yes
      similar := .absent .yes
      recurring := .recorded ⟨"Lernkarten",.no⟩ } }
private def seriesAndSubscription : DeliveryCase :=
  { sameSeries with shape := { sameSeries.shape with recurring := .recorded ⟨"Gleichartige Münzen",.yes⟩ } }
private def completeAccess : RetrievalFile := ⟨ref,m 3,.yes,.yes,.yes,.yes⟩
private def sign : Form.DeclarationFacts := { actualDocument := .yes, handwrittenNameSignature := .yes }
private def validWriting : ContractWriting :=
  ⟨ref,"Gemeinsame Originalurkunde", { declarations := .bilateral sign sign, samePaperDocument := .yes },.yes⟩
private def actualText : Form.DeclarationFacts := {
  readable := .yes, declarantNamed := .yes, declarationOnMedium := .yes,
  personallyAddressed := .yes, sufficientlyAccessibleRetention := .yes, unchangedReproduction := .yes }
private def delivered : Notification :=
  ⟨ref,provider,borrower,"Vertragsinhalt auf Papier",.occurred (m 6),actualText,.yes⟩
private def webSales : ConsumerContractScope.Facts := { sale with sales := { sale.sales with
  faceAtConclusion := ⟨none,.yes⟩
  distanceAtConclusion := ⟨some ⟨marked "Fernabsatzabschluss" 3,.business,.email,.yes⟩,.no⟩
  organisedDistanceSalesOrService := .yes } }
private def web : DeliveryCase := { together with transaction := webSales }
private def offRental : DeliveryCase := { together with transaction := { sale with sales := { sale.sales with
  faceAtConclusion := ⟨some ⟨marked "Vertragsabschluss vor der Haustür" 3,.business,ConsumerContractScope.Examples.street,.yes⟩,.no⟩ } } }
private def pledged : DeliveryCase := { together with pledge := .recorded ⟨ref,"Als Pfand übergebene Uhr",.yes,.yes,.yes⟩ }
private def employerSale : DeliveryCase := {
  together with employer := .recorded ⟨ref,"Arbeitsvertrag B-H",.yes,.yes,.yes,
    some ⟨ref,m 3,.effectiveAnnual,2500000,4000000,.yes,.yes⟩⟩ }
private def publicSale : DeliveryCase := {
  together with publicInterest := .recorded ⟨ref,"Förderprogramm F","Berechtigte Auszubildende",
    .yes,.yes,.yes,.yes,some ⟨ref,m 3,.nominal,4000000,4000000,.yes,.yes⟩⟩ }
private def courtCase : ConsumerLoanScope.CourtFile :=
  ⟨ref,"Gerichtliches Protokoll D10",.occurred (m 5),.recordedProtocol .yes .yes,.yes,.yes,.yes⟩
private def judicial : DeliveryCase := { together with court := .recorded courtCase }
private def cancellation : WithdrawalConfirmation := ⟨ref,provider,borrower,.occurred (m 11),.yes⟩
private def opens (b : Branch String) : Bool := !b.supported && !b.guard.established false

set_option maxHeartbeats 8500000
set_option maxRecDepth 8192

theorem statutoryContractAlternativesRequireDifferentPerformanceObligations :
    (familyRule together .soldTogether).supported = true ∧
    (familyRule sameSeries .similarGoods).supported = true ∧
    (familyRule subscription .recurringPurchase).supported = true ∧
    (familyRule casual .recurringPurchase).guard.established false = true ∧
    opens (familyRule together .similarGoods) = true ∧
    (familyRule seriesAndSubscription .similarGoods).supported = true ∧
    (familyRule seriesAndSubscription .recurringPurchase).supported = true ∧
    (notificationDutyRule casual).guard.established false = true := by decide

theorem reproductionChangesWritingNeedButNotTextCommunication :
    (writingRule together (.absent .yes)).supported = true ∧
    (writingSatisfiedRule together (.absent .yes) validWriting).supported = true ∧
    (retrievalRule together (.recorded completeAccess)).supported = true ∧
    (writingRule together (.recorded completeAccess)).guard.established false = true ∧
    (writingRule together (.recorded { completeAccess with
      provisionAt := m 4
      availableAlreadyAtContractConclusion := .no })).supported = true ∧
    opens (writingRule together (.recorded { completeAccess with provisionAt := m 4 })) = true ∧
    opens (writingRule together .unknown) = true ∧
    (notificationDutyRule together).supported = true ∧
    (notificationRule together delivered).supported = true ∧
    (notificationRule together { delivered with fullMatchingContractContent := .no }).guard.established false = true := by decide

theorem onlyTheApplicableSalesChannelAndExactExceptionsDetermineSpecialRight :
    (withdrawalRule together).supported = true ∧
    (withdrawalRule web).guard.established false = true ∧
    (withdrawalRule offRental).guard.established false = true ∧
    (exceptionRule pledged).supported = true ∧
    (withdrawalRule pledged).guard.established false = true ∧
    (exceptionRule judicial).supported = true ∧
    (exceptionRule employerSale).supported = true ∧
    (exceptionRule publicSale).supported = true ∧
    (notificationDutyRule judicial).supported = true ∧
    opens (withdrawalRule { together with pledge := .unknown }) = true ∧
    (withdrawnRule together cancellation).supported = true ∧
    opens (withdrawnRule together { cancellation with completedUnderSection355ForThisContract := .unknown }) = true := by decide

theorem replacementProofCannotCrossTheContractOrTheConclusionBoundary :
    opens (retrievalRule together (.recorded { completeAccess with contract := { ref with loan := "Fremder Vertrag" } })) = true ∧
    (notificationRule together { delivered with received := .occurred (m 2) }).guard.established false = true ∧
    opens (withdrawnRule together { cancellation with contract := { ref with loan := "Anderer Vertrag" } }) = true := by decide

private def demo (id text : String) (c : DeliveryCase) (results : List (Branch String)) : PackageCase :=
  ⟨"RL-" ++ id,text,results,c.asOf.tick?,[],
    ["Geprüft wird die spezifische Form-, Mitteilungs- oder Widerrufsfolge des § 510 BGB. Andere Rechtsgrundlagen bleiben gesondert."]⟩

def package : Package := {
  id := "instalment-delivery-contracts",
  title := "§ 510 BGB: Verträge über Ratenlieferungen",
  cases := [
    demo "ZUSAMMENGEHOERENDE-BAENDE" "Zwei zusammen verkaufte Bände werden getrennt geliefert. Der gesamte Preis wird in Teilzahlungen entrichtet."
      together [familyRule together .soldTogether,writingRule together (.absent .yes),
        writingSatisfiedRule together (.absent .yes) validWriting,withdrawalRule together],
    demo "GLEICHARTIGE-REGELMAESSIGE-LIEFERUNG" "Der Vertrag betrifft die regelmäßige Lieferung rechtlich gleichartiger bestimmter Waren."
      sameSeries [familyRule sameSeries .similarGoods],
    demo "WIEDERKEHRENDE-BEZUGSPFLICHT" "Der bezeichnete Vertrag verpflichtet zum regelmäßigen Bezug konkreter Sachen."
      subscription [familyRule subscription .recurringPurchase],
    demo "ZWEI-GLEICHZEITIGE-VERTRAGSALTERNATIVEN" "Der Vertrag erfasst sowohl die regelmäßige Lieferung gleichartiger Sachen als auch eine wiederkehrende Bezugspflicht."
      seriesAndSubscription [familyRule seriesAndSubscription .similarGoods, familyRule seriesAndSubscription .recurringPurchase],
    demo "NUR-FREIWILLIGE-WEITERE-KAEUFE" "Der Verbraucher kann weitere Sachen erwerben. Eine wiederkehrende Bezugspflicht ist ausdrücklich ausgeschlossen."
      casual [familyRule casual .recurringPurchase],
    demo "VOLLSTAENDIGER-ABRUF-BEI-ABSCHLUSS" "Vertragsbedingungen und einbezogene AGB sind beim Vertragsschluss vollständig abruf- und speicherbar. Der Inhalt wird dem Verbraucher gesondert in Textform übermittelt."
      together [retrievalRule together (.recorded completeAccess),writingRule together (.recorded completeAccess),
        notificationDutyRule together,notificationRule together delivered],
    demo "NUR-SPAETERER-ABRUF" "Der vollständige Zugriff wurde erst nach dem wirklichen Vertragsschluss eröffnet."
      together [writingRule together (.recorded { completeAccess with
        provisionAt := m 4
        availableAlreadyAtContractConclusion := .no })],
    demo "ABRUF-UND-SPEICHERUNG-OFFEN" "Ob die vollständigen Bedingungen bei Vertragsschluss abgerufen und gespeichert werden konnten, bleibt offen."
      together [writingRule together .unknown],
    demo "VERTRAGSMITTEILUNG-UNVOLLSTAENDIG" "Eine zurechenbare Textmitteilung enthält ausdrücklich nur einen Teil des wirklichen Vertragsinhalts."
      together [notificationRule together { delivered with fullMatchingContractContent := .no }],
    demo "FERNABSATZ" "Derselbe Vertrag wurde ausschließlich durch Fernkommunikation in einem organisierten System abgeschlossen."
      web [withdrawalRule web],
    demo "AUSSERHALB-VON-GESCHAEFTSRAEUMEN" "Bei der Feststellung des Vertragsschlusses waren die Parteien vor der privaten Haustür gleichzeitig anwesend."
      offRental [withdrawalRule offRental],
    demo "PFAND-ALS-EINZIGE-HAFTUNGSGRUNDLAGE" "Die Haftung ist ausdrücklich auf ein dem Unternehmer tatsächlich übergebenes Pfandstück beschränkt."
      pledged [exceptionRule pledged,withdrawalRule pledged],
    demo "GUENSTIGE-ARBEITGEBERLEISTUNG" "Die zugeordnete Nebenleistung steht nur Arbeitnehmern offen und enthält einen günstigeren effektiven Jahreszins."
      employerSale [exceptionRule employerSale,withdrawalRule employerSale],
    demo "BEGRENZTER-FOERDERKREIS" "Die belegten begünstigten Bedingungen richten sich an einen begrenzten gesetzlichen Förderkreis. Der Sollzins liegt beim Marktwert."
      publicSale [exceptionRule publicSale,withdrawalRule publicSale],
    demo "GERICHTLICH-AUFGENOMMENER-VERTRAG" "Das konkret zugeordnete gerichtliche Protokoll enthält die erforderlichen bezeugten finanziellen Angaben."
      judicial [exceptionRule judicial,withdrawalRule judicial,notificationDutyRule judicial],
    demo "WIDERRUF-TATSAECHLICH-AUSGEUEBT" "Der nach eigenständiger rechtlicher Prüfung frist- und formgerecht erklärte Widerruf ist diesem Vertrag zugeordnet."
      together [withdrawnRule together cancellation],
    demo "ABRUFNACHWEIS-ZU-FREMDEM-VERTRAG" "Die zugeordnete Datei erfasst einen anderen Vertrag. Die Abrufausnahme bleibt für diesen Abschluss offen."
      together [retrievalRule together (.recorded { completeAccess with contract := { ref with loan := "Fremder Vertrag" } })]]
}

end Examples

def package : Package := Examples.package

end GermanLegalLean.BGB.InstalmentDeliveryContracts
