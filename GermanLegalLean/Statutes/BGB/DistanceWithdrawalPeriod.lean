import GermanLegalLean.Statutes.BGB.ElectronicWithdrawal
import GermanLegalLean.Statutes.BGB.PurchaseDefectRemediesAndLimitation

namespace GermanLegalLean.BGB.DistanceWithdrawalPeriod

open ConsumerWithdrawalBasics (Notice RightBasis)
open AvoidanceGrounds (Moment)
open PurchaseDefectRemediesAndLimitation (DatedOccurrence)
open PerformanceBreach (Occurrence Record)
open Obligations (Datum)
open WorkContracts (fact gap)

abbrev websiteSource := "bgb.356.1.1.optional-website-withdrawal"
abbrev acknowledgeSource := "bgb.356.1.2.prompt-durable-acknowledgement"
abbrev goodsSource := "bgb.356.2.1a.receipt-of-goods"
abbrev splitSource := "bgb.356.2.1b.receipt-of-last-good-under-one-order"
abbrev partsSource := "bgb.356.2.1c.receipt-of-last-consignment-or-piece"
abbrev periodicSource := "bgb.356.2.1d.receipt-of-first-periodic-good"
abbrev contractSource := "bgb.356.2.2.contract-date-for-utilities-and-downloadable-content"
abbrev ordinaryAdviceSource := "bgb.356.3.1.receipt-of-prescribed-withdrawal-information"
abbrev financialAdviceSource := "bgb.356.3.2.financial-advice-and-receipt-of-terms"
abbrev longStopSource := "bgb.356.4.1.long-stop-of-twelve-months-and-fourteen-days"
abbrev financialExceptionSource := "bgb.356.4.2.no-long-stop-without-required-financial-withdrawal-advice"

structure Scope where
  withdrawal : ConsumerWithdrawalBasics.Context
  sales : ConsumerContractScope.SalesHistory
  right : RightBasis
  appliesToThisRight : Evidence := .unknown
  finance : ConsumerContractScope.FinanceKind := .unknown
  concluded : DatedOccurrence
  deriving Repr

def Scope.bound (s : Scope) (source : String) : Guard :=
  let facts := {s.withdrawal.contractFacts with sales := s.sales}
  .all [facts.base,.any [facts.distance,facts.offPremises],s.right.applies s.withdrawal,
    fact source "Für den bezeichneten Vertrag und dieses konkrete Widerrufsrecht gilt die gepinnte §-356-Regel"
      s.appliesToThisRight]

def Scope.conclusion (s : Scope) (source : String) : Guard := .all [
  s.bound source,s.concluded.scope s.withdrawal.asOf "Kalendertag des rechtlich maßgeblichen Vertragsschlusses" source,
  if s.concluded.occurrence.atTime == s.withdrawal.contract.atTime then .top
  else fact source "Geprüfter Vertragsschluss und zugeordnete Kalenderakte haben verschiedene Zeitpunkte" .disputed]

inductive WebsiteForm where
  | legalSample (equivalentToAppendix2 : Evidence)
  | otherClear (clearWithdrawalNotice : Evidence)
  | unknown | disputed
  deriving Repr

def WebsiteForm.isAdmissible : WebsiteForm → Guard
  | .legalSample compliant => fact websiteSource "Die angebotene Fassung entspricht dem Muster in Anlage 2 zu Art. 246a § 1 Abs. 2 EGBGB" compliant
  | .otherClear clear => fact websiteSource "Die angebotene Alternative lässt eine andere eindeutige Widerrufserklärung zu" clear
  | .unknown => gap websiteSource "Muster oder andere eindeutige Widerrufserklärung"
  | .disputed => fact websiteSource "Einordnung des angebotenen elektronischen Wegs ist streitig" .disputed

structure WebsiteOffer where
  contract : String
  business : String
  interfaceId : String
  madeAvailable : Occurrence
  belongsToWebsiteOfTrader : Evidence := .unknown
  completesAndSendsThisForm : Evidence := .unknown
  form : WebsiteForm := .unknown
  deriving Repr

def WebsiteOffer.qualifies (offer : WebsiteOffer) (c : ConsumerWithdrawalBasics.Context) : Guard := .all [
  .check "Angebotene Weboberfläche betrifft den bezeichneten Vertrag und Unternehmer"
    (!offer.interfaceId.isEmpty && offer.contract == c.contract.id && offer.business == c.contract.business),
  offer.madeAvailable.observed c.asOf "Verbraucher erhält die freiwillig eingeräumte Online-Möglichkeit" [websiteSource],
  fact websiteSource "Funktion gehört zur Website dieses Unternehmers" offer.belongsToWebsiteOfTrader,
  fact websiteSource "Die Erklärung kann auf der Website ausgefüllt und übermittelt werden" offer.completesAndSendsThisForm,
  offer.form.isAdmissible]

inductive WebsiteUseBasis where
  | direct (scope : Scope)
  | corresponding (scopeCheckedUnderOtherProvision : Evidence) (citation : String)
  deriving Repr

def WebsiteUseBasis.applies (origin : WebsiteUseBasis) (c : ConsumerWithdrawalBasics.Context) : Guard :=
  match origin with
  | .direct scope =>
    if scope.withdrawal.contract.id != c.contract.id || scope.withdrawal.contract.atTime != c.contract.atTime ||
        scope.withdrawal.contract.customer != c.contract.customer || scope.withdrawal.contract.business != c.contract.business ||
        scope.withdrawal.asOf != c.asOf || scope.withdrawal.originalDeclaration.name != c.originalDeclaration.name ||
        scope.withdrawal.originalDeclaration.atTime != c.originalDeclaration.atTime then
      gap websiteSource "Fallakte des unmittelbar geprüften Widerrufswegs und der zugrunde liegenden Vertragserklärung"
    else scope.bound websiteSource
  | .corresponding checked citation => .all [
    .check "Die ausdrücklich verweisende Vorschrift ist bezeichnet" !citation.isEmpty,
    fact websiteSource ("Entsprechende Anwendung auf den bezeichneten Vertrag nach " ++ citation) checked]

structure WebsiteUse where
  interfaceId : String
  statement : String
  sentThroughThatForm : Evidence := .unknown
  deriving Repr

def WebsiteUse.confirmationOwed (attempt : WebsiteUse) (offer : WebsiteOffer) (origin : WebsiteUseBasis)
    (c : ConsumerWithdrawalBasics.Context) (notice : Notice) : Guard :=
  let (sent,when) := notice.sent c
  .all [origin.applies c,offer.qualifies c,notice.statement c,sent,
    .check "Die tatsächliche Benutzung gehört zum Angebot und derselben Erklärung"
      (attempt.interfaceId == offer.interfaceId && attempt.statement == notice.made.name),
    (match when with
     | some t => .check "Ausfüllen und Absenden liegen beim oder nach Öffnung des freiwilligen Übermittlungswegs"
        (offer.madeAvailable.atTime ≤ t)
     | none => gap acknowledgeSource "Zeitpunkt der belegten Übermittlung gerade über die angebotene Website"),
    fact acknowledgeSource "Verbraucher hat von genau diesem Online-Angebot Gebrauch gemacht" attempt.sentThroughThatForm]

structure WebsiteConfirmation where
  statement : String
  recipient : String
  business : String
  issued : Occurrence
  durable : Form.DeclarationFacts := {}
  sentWithoutUndueDelay : Evidence := .unknown
  actuallyConfirmsThisReceipt : Evidence := .unknown
  deriving Repr

def WebsiteConfirmation.complies (a : WebsiteConfirmation) (attempt : WebsiteUse) (offer : WebsiteOffer)
    (origin : WebsiteUseBasis) (c : ConsumerWithdrawalBasics.Context) (notice : Notice) : Guard :=
  let (received,atTime) := notice.received c
  .all [attempt.confirmationOwed offer origin c notice,received,
    .check "Bestätigung ist auf den belegten Widerruf und seine beiden Parteien bezogen"
      (a.statement == attempt.statement && a.recipient == c.contract.customer && a.business == c.contract.business),
    a.issued.observed c.asOf "Übermittlung der Bestätigung des Zugangs" [acknowledgeSource],
    (match atTime with
     | some entered => .check "Bestätigung erfolgt beim oder nach dem zugeordneten Zugang" (entered ≤ a.issued.atTime)
     | none => gap acknowledgeSource "Der bestätigte Zugang ist für diese Erklärung zeitlich belegt"),
    ElectronicWithdrawal.durableMedium acknowledgeSource a.durable,
    fact acknowledgeSource "Der Unternehmer hat den Zugang dieser Erklärung tatsächlich bestätigt" a.actuallyConfirmsThisReceipt,
    fact acknowledgeSource "Die Bestätigung erfolgte ohne schuldhaftes Zögern" a.sentWithoutUndueDelay]

inductive GoodsReceiptBy where
  | consumer (name : String)
  | designee (name : String) (actuallyDesignated : Evidence) (carrier : Evidence)
  | carrier | other | unknown | disputed
  deriving Repr

def GoodsReceiptBy.qualifies (b : GoodsReceiptBy) (c : Scope) (source : String) : Guard :=
  match b with
  | .consumer id => .check "Empfangende Person ist Verbraucher dieses Vertrags" (id == c.withdrawal.contract.customer)
  | .designee id designated isTransportCarrier => .all [
      .check "Dritter ist als eigenständige empfangende Person bezeichnet" (!id.isEmpty && id != c.withdrawal.contract.customer),
      fact source "Verbraucher hat diesen Dritten für den Empfang der betreffenden Lieferung benannt" designated,
      .deny (fact source "Dritter war Frachtführer" isTransportCarrier)]
  | .carrier | .other => .bottom
  | .unknown => gap source "Verbraucher oder von ihm bestimmter Dritter außer Frachtführer hat die Ware erhalten"
  | .disputed => fact source "Nachweis der Person, die den Besitz übernommen hat, ist streitig" .disputed

structure GoodsReceipt where
  contract : String
  position : String
  receipt : DatedOccurrence
  receivedBy : GoodsReceiptBy
  receiptForThisDelivery : Evidence := .unknown
  deriving Repr

def GoodsReceipt.scope (a : GoodsReceipt) (c : Scope) (source : String) : Guard := .all [
  .check "Beleg bezeichnet Ware, Stück oder Sendung im geprüften Kauf"
    (a.contract == c.withdrawal.contract.id && !a.position.isEmpty),
  a.receipt.scope c.withdrawal.asOf "Tatsächlicher Erhalt der bezeichneten Lieferung" source,
  a.receivedBy.qualifies c source,
  fact source "Die bezeichnete Lieferung ist auf Grundlage dieses Vertrags empfangen worden"
    a.receiptForThisDelivery]

structure ShipmentFile where
  coveredPositions : List String
  qualifiedReceipts : List GoodsReceipt
  completeForTheRelevantBoundary : Evidence := .unknown
  deriving Repr

def ShipmentFile.anchor (file : ShipmentFile) (s : Scope) (source : String)
    (first : Bool) (multiple : Bool) : Guard × Option Moment :=
  let supplied := file.qualifiedReceipts.map (·.position)
  let identifiers := file.coveredPositions
  let events := file.qualifiedReceipts.map (·.receipt.occurrence)
  let contradictory := events.any (fun a => events.any (fun b => !a.name.isEmpty && a.name == b.name &&
    a.established == .yes && b.established == .yes && a.atTime != b.atTime))
  let bound := Guard.all [
    s.conclusion source,
    .check "Aktenpositionen sind eindeutig unterschieden und die erforderliche Anzahl steht fest"
      (identifiers.Nodup && identifiers.all (!·.isEmpty) && (if multiple then identifiers.length ≥ 2 else !identifiers.isEmpty)),
    fact source "Akte ist für die erste oder letzte qualifizierte Lieferung zum geprüften Zeitpunkt vollständig"
      (if file.completeForTheRelevantBoundary == .no then .unknown else file.completeForTheRelevantBoundary),
    if contradictory then fact source "Dieselbe Ereigniskennung der Empfangsakte hat zwei belegte Zeitpunkte" .disputed
    else if !supplied.Nodup then fact source "Mehrere Zugänge verwenden dieselbe Positionskennung ungeklärt" .disputed
    else .all [
      .check "Empfangsbelege dieses Falls bezeichnen ausschließlich zugeordnete Lieferpositionen"
        (supplied.all identifiers.contains),
      if first || identifiers.all supplied.contains then .top
      else gap source "Empfang der noch nicht belegten geschuldeten Lieferung"],
    .all (file.qualifiedReceipts.map (·.scope s source))]
  let dates := file.qualifiedReceipts.map (·.receipt.calendar)
  let earliest := dates.foldl (fun a b => if b.noLaterThan a then b else a) (dates.headD s.concluded.calendar)
  let latest := dates.foldl (fun a b => if a.noLaterThan b then b else a) (dates.headD s.concluded.calendar)
  if dates.isEmpty then (.all [bound,gap source "Zeit eines qualifizierten Lieferempfangs"],none)
  else if bound.established then
    let delivered := if first then earliest else latest
    (bound,some (if delivered.noLaterThan s.concluded.calendar then s.concluded.calendar else delivered))
  else (bound,none)

inductive Utility where
  | water | gas | electricity | districtHeat | digitalContentOffTangibleMedium
  deriving Repr

inductive SubjectKind where
  | ordinaryGoods (file : ShipmentFile) (remainingGoodsCategory : Evidence)
  | separatelyDeliveredGoods (file : ShipmentFile) (oneOrderAndSeparateDeliveries : Evidence)
  | consignmentParts (file : ShipmentFile) (partsOfTheGoodsOwed : Evidence)
  | periodicGoods (file : ShipmentFile) (regularDeliveryForFixedPeriod : Evidence)
  | utility (kind : Utility) (conclusionFollowsSpecialRule : Evidence)
  | residual (generalConclusionRuleApplies : Evidence)
  | unknown | disputed
  deriving Repr

def SubjectKind.anchor (kind : SubjectKind) (c : Scope) : Guard × Option Moment :=
  let qualify (source text : String) (e : Evidence) (branch : Guard × Option Moment) :=
    let supported := Guard.all [branch.1,fact source text e]
    (supported,if supported.established then branch.2 else none)
  let conclusion (source : String) :=
    let g := c.conclusion source
    (g,if g.established then some c.concluded.calendar else none)
  match kind with
  | .ordinaryGoods file statutory =>
    qualify goodsSource "Verbrauchsgüterkauf außerhalb der Buchstaben b bis d" statutory
      (file.anchor c goodsSource false false)
  | .separatelyDeliveredGoods file statutory =>
    qualify splitSource "Mehrere Waren einheitlich bestellt und getrennt geliefert" statutory
      (file.anchor c splitSource false true)
  | .consignmentParts file statutory =>
    qualify partsSource "Ware wird in Teilsendungen oder Stücken geliefert" statutory
      (file.anchor c partsSource false true)
  | .periodicGoods file statutory =>
    qualify periodicSource "Verbrauchsgüterkauf zur regelmäßigen Lieferung über festgelegten Zeitraum" statutory
      (file.anchor c periodicSource true false)
  | .utility goods statutory =>
    let message := match goods with
      | .water => "Wasserlieferung ist nicht in begrenztem Volumen und nicht in bestimmter Menge angeboten"
      | .gas => "Gaslieferung ist nicht in begrenztem Volumen und nicht in bestimmter Menge angeboten"
      | .electricity => "Stromlieferung ist nicht in begrenztem Volumen und nicht in bestimmter Menge angeboten"
      | .districtHeat => "Vertrag betrifft die Lieferung von Fernwärme"
      | .digitalContentOffTangibleMedium => "Vertrag liefert digitale Inhalte ohne körperlichen Datenträger"
    qualify contractSource message statutory (conclusion contractSource)
  | .residual ordinary =>
    qualify ConsumerWithdrawalBasics.startSource "Für diesen Vertrag gilt die Anknüpfung aus § 355 Abs. 2 Satz 2"
      ordinary (conclusion ConsumerWithdrawalBasics.startSource)
  | .unknown => (gap goodsSource "Rechtlich einschlägige Vertrags- und Lieferart für den Grundanker",none)
  | .disputed => (fact goodsSource "Die zeitlich einschlägige Vertrags- oder Lieferart ist streitig" .disputed,none)

structure DocumentArrival where
  contract : String
  consumer : String
  contentsForTheSpecificRequirement : Evidence := .unknown
  firstQualifiedReceipt : Evidence := .unknown
  access : DatedOccurrence
  deriving Repr

def DocumentArrival.qualifies (d : DocumentArrival) (c : Scope) (source subject : String) : Guard := .all [
  .check "Dokument und Empfang sind demselben Verbraucher und Vertrag zugeordnet"
    (d.contract == c.withdrawal.contract.id && d.consumer == c.withdrawal.contract.customer),
  d.access.scope c.withdrawal.asOf subject source,
  fact source "Die bezeichneten Unterlagen erfüllen tatsächlich die in Bezug genommene Anforderung"
    d.contentsForTheSpecificRequirement,
  fact source "Es handelt sich um den ersten entsprechenden Erhalt dieser Unterlagen"
    d.firstQualifiedReceipt]

inductive DocumentHistory where
  | first (known : DocumentArrival)
  | absentThrough (contract consumer : String) (through : Tick) (verifiedAbsence : Evidence)
  | unknown | disputed
  deriving Repr

def DocumentHistory.compliance (a : DocumentHistory) (c : Scope) (source subject : String) : Guard × Option Moment :=
  match a with
  | .first d =>
    let g := d.qualifies c source subject
    let localized := if g.established false then
      Guard.any [g,gap source "Frühester tatsächlich erfüllender Empfang dieser Vertragsunterlagen bleibt zu ermitteln"]
      else g
    (localized,if localized.established then some d.access.calendar else none)
  | .absentThrough contract consumer through absence =>
    if contract != c.withdrawal.contract.id || consumer != c.withdrawal.contract.customer ||
        through != c.withdrawal.asOf then
      (gap source "Negative Prüfung der Unterrichtung gilt für diesen Vertrag, Verbraucher und Beobachtungszeitraum",none)
    else (.deny (fact source "Das Fehlen eines qualifizierten Empfangs zum Prüfzeitpunkt ist nach vollständiger Aktenprüfung belegt"
        (if absence == .no then .unknown else absence)),none)
  | .unknown => (gap source subject,none)
  | .disputed => (fact source "Empfang und Inhalt der maßgeblichen Unterlagen sind streitig" .disputed,none)

structure Disclosures where
  withdrawalInformation : DocumentHistory := .unknown
  financialInformation : DocumentHistory := .unknown
  financialContractAndTerms : DocumentHistory := .unknown
  financialWithdrawalInformation : DocumentHistory := .unknown
  deriving Repr

def Disclosures.ordinary (d : Disclosures) (s : Scope) : Guard × Option Moment :=
  d.withdrawalInformation.compliance s ordinaryAdviceSource "Unterrichtung entsprechend Art. 246a § 1 Abs. 2 S. 1 Nr. 1 EGBGB"

def Disclosures.financial (d : Disclosures) (s : Scope) : Guard × Option Moment :=
  let (info,provided) := d.financialInformation.compliance s financialAdviceSource "Unterrichtung nach Art. 246b § 2 Abs. 1 EGBGB"
  let (terms,received) := d.financialContractAndTerms.compliance s financialAdviceSource
    "Erhalt der Vertragsbestimmungen einschließlich Allgemeiner Geschäftsbedingungen"
  let coherent := match d.financialInformation,d.financialContractAndTerms,provided,received with
    | .first a,.first b,some t,some u =>
      if a.access.occurrence.name == b.access.occurrence.name && t.tick? != u.tick? then
        fact financialAdviceSource "Die gleiche Empfangskennung für Unterrichtung und Vertragsbedingungen hat verschiedene Zeitpunkte"
          .disputed
      else .top
    | _,_,_,_ => .top
  let supported := Guard.all [info,terms,coherent]
  (supported,if !supported.established then none else do
    let a ← provided
    let b ← received
    return if a.noLaterThan b then b else a)

def Disclosures.financialAdviceForLimit (d : Disclosures) (s : Scope) : Guard × Option Moment :=
  d.financialWithdrawalInformation.compliance s financialExceptionSource "Belehrung nach Art. 246b § 1 Abs. 1 Nr. 16 EGBGB"

def Disclosures.exceptionToFinancialExpiry (d : Disclosures) (s : Scope) : Guard := .all [
  s.finance.guard,.deny (d.financialAdviceForLimit s).1]

structure Clock where
  scope : Scope
  kind : SubjectKind
  disclosures : Disclosures
  declarationPurpose : Deadlines.Purpose := .unknown
  extinctionPurpose : Deadlines.Purpose := .unknown
  holidays : Deadlines.Holidays := []
  deriving Repr

def Clock.candidateStart (t : Clock) : Guard × Option Moment :=
  let (basis,anchor) := t.kind.anchor t.scope
  let (notified,when) := if t.scope.finance.guard.established then t.disclosures.financial t.scope
    else if t.scope.finance.guard.established false then t.disclosures.ordinary t.scope
    else (.all [.any [t.scope.finance.guard,.deny t.scope.finance.guard],
      gap ordinaryAdviceSource "Vertragsbezug als Finanzdienstleistung und damit einschlägige Unterrichtung"],none)
  (Guard.all [basis,notified],do
    let initial ← anchor
    let information ← when
    return if initial.noLaterThan information then information else initial)

private def absoluteDay (anchor : Moment) (purpose : Deadlines.Purpose) (holidays : Deadlines.Holidays) :
    Option Deadlines.Date := do
  let anniversary ← (Deadlines.evaluate .statute (.period anchor.day .event (.months 12) .other)).lastDay?
  (Deadlines.evaluate .statute (.extended anniversary (.days 14) purpose) holidays).lastDay?

private def latestDayTick (day : Deadlines.Date) : Option Tick := (⟨day,86399⟩ : Moment).tick?

def Clock.absoluteLast (t : Clock) : Guard × Option Tick :=
  let (base,anchor) := t.kind.anchor t.scope
  let result := do
    let initial ← anchor
    let endDay ← absoluteDay initial t.extinctionPurpose t.holidays
    latestDayTick endDay
  let (advised,advice) := t.disclosures.financialAdviceForLimit t.scope
  let finance := t.scope.finance.guard
  let adviceInTime := match advice.bind Moment.tick?,result with
    | some informed,some last =>
      if last < informed then .atom
        ⟨"Rechtswirkung der ersten Finanzwiderrufsbelehrung nach der rechnerischen Höchstgrenze ist auslegungsbedürftig",
         .unknown,.interpretation,[financialExceptionSource,longStopSource]⟩
      else .top
    | _,_ => gap financialExceptionSource "Einschlägige Finanzbelehrung und kalendarisches Fristende sind zeitlich vergleichbar"
  let allowed := Guard.any [.deny finance,Guard.all [advised,adviceInTime]]
  let g := Guard.all [base,allowed,
    if result.isSome then .top else gap longStopSource "Kalendarischer Endtag der äußersten Frist"]
  (g,if g.established then result else none)

def Clock.expiredAbsolutely (t : Clock) (when : Tick) : Guard :=
  let (qualified,anchor) := t.kind.anchor t.scope
  let earliest := (anchor.bind (fun initial => absoluteDay initial .other [])).bind latestDayTick
  let (adviceKnown,firstAdvice) := t.disclosures.financialAdviceForLimit t.scope
  let afterDeadline := match t.absoluteLast with
    | (legal,some limit) => .all [legal,.check s!"Der beurteilte Zeitpunkt liegt nach der gesetzlichen Höchstfrist t={limit}" (limit < when)]
    | (legal,none) =>
      if earliest.any (when ≤ ·) then
        .check "Dieser Zeitpunkt liegt am oder vor der frühestmöglichen gesetzlichen Höchstgrenze" false
      else if t.scope.finance.guard.established && adviceKnown.established &&
          (firstAdvice.bind Moment.tick?).any (when < ·) then
        .all [adviceKnown,.assumed "Vor der ersten belegten Finanzbelehrung wird keine frühere Höchstwirkung angenommen"
          false [financialExceptionSource]]
      else .all [legal,gap longStopSource "Letzter Zeitpunkt der gesetzlichen Höchstfrist ist festgestellt"]
  .all [qualified,.check "Beurteilte Zeitmarke ist bis zum aktuellen Bewertungszeitpunkt beobachtbar" (when ≤ t.scope.withdrawal.asOf),afterDeadline]

def Clock.ordinaryPeriodStart (t : Clock) : Guard × Option Moment :=
  let (g,possible) := t.candidateStart
  match possible with
  | none => (g,none)
  | some start =>
    let examined := match t.absoluteLast,t.kind.anchor t.scope,start.tick? with
      | (_,some limit),_,some begins => .check "Erstmaliger vollständiger Erhalt liegt vor oder beim äußersten Fristende" (begins ≤ limit)
      | _,(_,some anchor),_ =>
        let beforeMinimum := (absoluteDay anchor .other []).any (fun last => (compare start.day last).isLE)
        if beforeMinimum then .assumed "Die für diese Frist mögliche kalendarische Verschiebung verkürzt ihre Mindestgrenze nicht"
          true [longStopSource]
        else .any [t.disclosures.exceptionToFinancialExpiry t.scope,
          gap longStopSource "Ob die einschlägige Höchstfrist vor der vollständigen Unterrichtung bereits abgelaufen war"]
      | _,_,_ => gap longStopSource "Fristbeginn und Rechtslage zu einer möglichen Höchstfrist sind zugeordnet"
    let supported := Guard.all [g,examined]
    (supported,if supported.established then some start else none)

def Clock.regularLast (t : Clock) : Guard × Option Tick :=
  let (startGuard,starts) := t.ordinaryPeriodStart
  let result := do
    let start ← starts
    let endDay ← (Deadlines.evaluate .statute (.period start.day .event (.days 14) t.declarationPurpose) t.holidays).lastDay?
    (⟨endDay,86399⟩ : Moment).tick?
  let verified := Guard.all [startGuard,
    if result.isSome then .top else gap ordinaryAdviceSource "Der reguläre kalendarische letzte Tag ist bestimmt"]
  (verified,if verified.established then result else none)

def Clock.lastFromBothBounds (t : Clock) : Guard × Option Tick :=
  let (regular,reg) := t.regularLast
  let (absolute,abs) := t.absoluteLast
  match reg,abs with
  | some ordinaryEnd,some longStop => (Guard.all [regular,absolute],some (min ordinaryEnd longStop))
  | some ordinaryEnd,none =>
    let exception := t.disclosures.exceptionToFinancialExpiry t.scope
    let earliest := ((t.kind.anchor t.scope).2.bind (fun initial => absoluteDay initial .other [])).bind latestDayTick
    let g := Guard.all [regular,if earliest.any (ordinaryEnd ≤ ·) then .top
      else .any [exception,gap longStopSource "Mögliche Höchstgrenze ist für diesen regulären Termin geklärt"]]
    (g,if g.established then some ordinaryEnd else none)
  | _,_ => (gap longStopSource "Genauer Fristablauf setzt die nötigen Frist- und Unterrichtungstatsachen voraus",none)

end GermanLegalLean.BGB.DistanceWithdrawalPeriod
