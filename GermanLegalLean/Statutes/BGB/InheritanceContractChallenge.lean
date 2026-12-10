import GermanLegalLean.Statutes.BGB.InheritanceContractDispositions
import GermanLegalLean.Statutes.BGB.TestamentaryAvoidance
import GermanLegalLean.Statutes.BGB.AdultCareUnilateralApproval
import GermanLegalLean.Statutes.BGB.Form

namespace GermanLegalLean.BGB.InheritanceContractChallenge

open InheritanceContractDispositions (ReviewedContract)
open InheritanceContractFormation (CapacityAt)
open TestamentaryAvoidance.Grounds (Error Motive Threat)
open InheritanceAcceptance (Observed)
open PerformanceBreach (Occurrence)
open AdultCareUnilateralApproval (UnilateralHistory)
open AdultCareApprovalProcedure (TransactionForm)

abbrev groundsSource := "bgb.2281.1.1.testator-can-challenge-for-statutory-testamentary-grounds"
abbrev omissionSource := "bgb.2281.1.1.omitted-protected-heir-must-exist-at-challenge"
abbrev courtSource := "bgb.2281.2.1.probate-court-address-after-other-partys-death-for-third-party-benefit"
abbrev noticeSource := "bgb.2281.2.2.probate-court-should-notify-the-beneficiary"
abbrev personalSource := "bgb.2282.1.1.representative-generally-cannot-challenge"
abbrev caretakerSource := "bgb.2282.2.1.caretaker-can-challenge-for-incapable-testator"
abbrev formSource := "bgb.2282.3.1.challenge-declaration-needs-notarial-recording"
abbrev confirmSource := "bgb.2284.1.only-testator-can-personally-confirm-avoidable-contract"

private def fact (source label : String) (e : Evidence) : Guard := .fact label e [source]
private def gap (source label : String) : Guard := fact source label .unknown
private def emit (id subject outcome source : String) (guard : Guard) (t : Option Tick := none) : Branch String :=
  ⟨id,[source],subject,outcome,guard,if guard.established then t else none⟩

def strictlyAfter (later prior : Tick) (source : String) : Guard :=
  if later == prior then gap source "Reihenfolge der rechtlich getrennten Ereignisse bei gleicher Zeitmarke festgestellt"
  else .check "Der bezeichnete Vorgang folgte auf das rechtlich maßgebliche Ereignis" (prior < later)

structure Matter where
  agreement : ReviewedContract
  disposition : InheritanceContractDispositions.Disposition
  affectedPart : String
  groundId : String
  partBelongsToThisDisposition : Evidence := .unknown
  deriving Repr

def Matter.testator (m : Matter) : String := (m.agreement.party m.disposition.author).person
def Matter.counterparty (m : Matter) : String := (m.agreement.party m.disposition.author.other).person
def Matter.asOf (m : Matter) : Tick := m.agreement.document.asOf
def Matter.subject (m : Matter) : String := m.agreement.document.id ++ " · " ++ m.disposition.clause ++ " · " ++ m.affectedPart

def Matter.bound (m : Matter) (source : String) : Guard := .all [
  m.disposition.contractual m.agreement source,
  .check "Anfechtungsgrund und konkret geprüfter Verfügungsteil sind bezeichnet" (!m.groundId.isEmpty && !m.affectedPart.isEmpty),
  fact source "Der konkret geprüfte Teil gehört zu dieser vertragsmäßigen Verfügung" m.partBelongsToThisDisposition]

structure Omission where
  protectedHeir : String
  currentAt : Tick
  legallyPresentAtChallenge : Evidence := .unknown
  compulsoryShareEntitledAtChallenge : Evidence := .unknown
  passedOverByThisDisposition : Evidence := .unknown
  existenceKnownAtExecution : Evidence := .unknown
  birth : Observed := {}
  laterCompulsoryShareStatus : Observed := {}
  statusAcquisitionLegallyRelevant : Evidence := .unknown
  wouldMakeSameDispositionIfAware : Evidence := .unknown
  deriving Repr

def Omission.alternatives (o : Omission) (m : Matter) : Guard :=
  let concluded := m.agreement.document.concluded.atTime
  .any [
    .deny (fact omissionSource "Vom Vorhandensein dieser Person wusste der Erblasser bei Abschluss" o.existenceKnownAtExecution),
    .all [o.birth.byTime "Geburt der bezeichneten Person bis zur Anfechtung" o.currentAt [omissionSource],
      match o.birth.time with
      | some t => strictlyAfter t concluded omissionSource
      | none => gap omissionSource "Geburt dieser Person liegt nach dem Vertragsabschluss"],
    .all [o.laterCompulsoryShareStatus.byTime "Erwerb des Pflichtteilsstatus bis zur Anfechtung" o.currentAt [omissionSource],
      match o.laterCompulsoryShareStatus.time with
      | some t => strictlyAfter t concluded omissionSource
      | none => gap omissionSource "Pflichtteilsstatus entstand nach dem Vertragsabschluss",
      fact omissionSource "Genau der rechtlich einschlägige Pflichtteilsstatus wurde erworben" o.statusAcquisitionLegallyRelevant]]

def Omission.presentAt (o : Omission) (m : Matter) (challengeAt : Tick) : Guard := .all [
  m.bound omissionSource,
  .check "Die übergangene Person und ihr Befund zum maßgeblichen Anfechtungszeitpunkt sind bestimmt"
    (!o.protectedHeir.isEmpty && o.protectedHeir != m.testator && o.currentAt == challengeAt && challengeAt ≤ m.asOf),
  fact omissionSource "Die konkret bezeichnete Person war im maßgeblichen Anfechtungszeitpunkt rechtlich vorhanden"
    o.legallyPresentAtChallenge,
  fact omissionSource "Ihr Pflichtteilsrecht in diesem Anfechtungszeitpunkt ist rechtlich bewertet" o.compulsoryShareEntitledAtChallenge]

def Omission.permits (o : Omission) (m : Matter) (challengeAt : Tick) : Guard := .all [
  o.presentAt m challengeAt,
  fact omissionSource "Gerade diese Person wurde durch den bezeichneten Teil der Vertragsverfügung übergangen"
    o.passedOverByThisDisposition,
  o.alternatives m,
  .deny (fact omissionSource "Der Erblasser hätte bei Kenntnis dieses Sachverhalts dennoch in demselben Umfang verfügt"
    o.wouldMakeSameDispositionIfAware)]

inductive Ground where
  | error (e : Error)
  | motive (m : Motive)
  | threat (t : Threat)
  | omission (o : Omission)
  | unknown | disputed
  deriving Repr

def Ground.material (g : Ground) (m : Matter) (challengeAt : Tick) : Guard :=
  .all [m.bound groundsSource, match g with
    | .error e => .all [
        fact groundsSource (match e.kind with
          | .content => "Der Erblasser irrte über den Inhalt der bezeichneten Erklärung"
          | .unmeantDeclaration => "Der Erblasser wollte keine Erklärung mit dem bezeichneten Inhalt abgeben")
          e.natureAndErrorEstablished,
        fact groundsSource "Der bezeichnete Irrtum betraf die Abgabe dieser Erklärung bei Errichtung" e.atExecution,
        fact groundsSource "Der Erblasser hätte bei Kenntnis nicht in diesem Umfang verfügt" e.wouldDeclineAtFullKnowledge]
    | .motive e => .all [
        .check "Der Umstand der bezeichneten irrigen Annahme oder Erwartung ist bestimmt" !e.circumstance.isEmpty,
        fact groundsSource "Die Annahme oder Erwartung des Eintritts oder Nichteintritts dieses Umstands war irrig"
          e.assumptionOrExpectationWasErroneous,
        fact groundsSource "Gerade der Irrtum über den Umstand bestimmte diese Verfügung" e.influencedThisDispositionAtExecution]
    | .threat t => .all [
        .check "Die konkrete Drohung ist bezeichnet" !t.act.isEmpty,
        fact groundsSource "Diese Drohung ist tatsächlich festgestellt" t.actualThreatFound,
        fact groundsSource "Diese Drohung war widerrechtlich" t.unlawful,
        fact groundsSource "Die Drohung bestimmte den Erblasser zur konkret bezeichneten Vertragsverfügung" t.inducedThisDisposition]
    | .omission o => o.permits m challengeAt
    | .unknown => gap groundsSource "Der konkrete Anfechtungsgrund nach §§ 2078 oder 2079 ist festgestellt"
    | .disputed => fact groundsSource "Der einschlägige Anfechtungsgrund ist streitig" .disputed]

inductive Benefit where
  | thirdParty (person : String) (exactBenefit : Evidence)
  | other (otherwiseIdentified : Evidence)
  | unknown | disputed
  deriving Repr

def Benefit.third (b : Benefit) (m : Matter) : Guard :=
  match b with
  | .thirdParty who e =>
      if e == .yes && !who.isEmpty then
        .all [fact courtSource "Die bezeichnete Vertragsverfügung begünstigt die konkret bezeichnete Person" .yes,
          .check "Die bedachte Person ist im Erbvertrag Dritte" (who != m.testator && who != m.counterparty)]
      else fact courtSource "Die konkret begünstigte dritte Person ist für diese Klausel festgestellt"
        (if e == .disputed then .disputed else .unknown)
  | .other e => fact courtSource "Eine Drittbegünstigung in diesem Verfügungsteil ist nach der Prüfung ausgeschlossen"
      (match e with | .yes => .no | .disputed => .disputed | _ => .unknown)
  | .unknown => gap courtSource "Ob die bezeichnete Vertragsverfügung eine dritte Person begünstigt"
  | .disputed => fact courtSource "Die Zuwendung an Dritte aus der bezeichneten Klausel ist streitig" .disputed

inductive CounterpartyLife where
  | alive (person : String) (reference : Tick) (proved : Evidence)
  | died (person : String) (death : Occurrence)
  | unknown | disputed
  deriving Repr

def CounterpartyLife.diedBefore (l : CounterpartyLife) (m : Matter) (challengeAt : Tick) : Guard :=
  match l with
  | .alive person reference e =>
      if person != m.counterparty || reference != challengeAt then
        gap courtSource "Lebensbefund für die andere Vertragspartei zur Zeit der Anfechtung benötigt"
      else fact courtSource "Ausgewertet wird der belegte Lebensstatus der anderen Vertragspartei im Anfechtungszeitpunkt"
        (match e with | .yes => .no | .disputed => .disputed | _ => .unknown)
  | .died person death =>
      if person != m.counterparty || death.name.isEmpty then
        gap courtSource "Todesbefund betrifft die andere Vertragspartei und einen eindeutig bezeichneten Vorgang"
      else if death.established == .yes && (death.atTime < m.agreement.document.concluded.atTime ||
          death.name == m.agreement.document.concluded.name) then
        fact courtSource "Belegter Tod und belegter Erbvertragsschluss derselben Vertragspartei sind zeitlich oder als Ereignis unvereinbar registriert"
          .disputed
      else if death.established == .yes && death.atTime ≤ m.asOf then .all [
        death.observed m.asOf "Tod der anderen Vertragspartei ist belegt" [courtSource],
        strictlyAfter death.atTime m.agreement.document.concluded.atTime courtSource,
        strictlyAfter challengeAt death.atTime courtSource]
      else fact courtSource "Rechtzeitig festgestellter Todeszeitpunkt der anderen Vertragspartei"
        (if death.established == .disputed then .disputed else .unknown)
  | .unknown => gap courtSource "Ob die andere Vertragspartei im Anfechtungszeitpunkt bereits verstorben war"
  | .disputed => fact courtSource "Der maßgebliche Lebensstatus der anderen Vertragspartei ist streitig" .disputed

inductive Recipient where
  | probateCourt (court : String) (competent : Evidence)
  | contractingParty (person : String) (legallyCorrect : Evidence)
  | separatelyAdjudicated (name : String) (outsideTheSpecialRoute : Evidence)
  | unknown | disputed
  deriving Repr

def Recipient.name : Recipient → String
  | .probateCourt name _ | .contractingParty name _ | .separatelyAdjudicated name _ => name
  | _ => ""

def Recipient.specialCourt (r : Recipient) : Guard :=
  match r with
  | .probateCourt name e => .all [.check "Empfangendes Nachlassgericht ist genannt" !name.isEmpty,
      fact courtSource "Das bezeichnete Nachlassgericht war für die konkrete Erklärung zuständig" e]
  | .contractingParty .. | .separatelyAdjudicated .. => .bottom
  | .unknown => gap courtSource "Das richtige Nachlassgericht hat die Anfechtungserklärung erhalten"
  | .disputed => fact courtSource "Die Rolle der empfangenden Stelle als zuständiges Nachlassgericht ist streitig" .disputed

def Recipient.general (r : Recipient) (m : Matter) : Guard :=
  match r with
  | .contractingParty who allowed => .all [
      .check "Empfänger auf dem allgemeinen Vertragsweg ist die andere Vertragspartei" (who == m.counterparty),
      fact courtSource "Sie war im konkret beurteilten Vertragsfall der richtige Erklärungsempfänger nach § 143" allowed]
  | .separatelyAdjudicated who allowed => .all [
      .check "Der gesondert eingeordnete Erklärungsempfänger ist eine konkret benannte dritte Person oder Stelle"
        (!who.isEmpty && who != m.testator && who != m.counterparty),
      fact courtSource "Für diesen Fall außerhalb der Sonderroute wurde ein anderer rechtlich richtiger Empfänger festgestellt" allowed]
  | .probateCourt .. => .bottom
  | .unknown => gap courtSource "Der konkrete allgemeine Erklärungsempfänger ist rechtlich bestimmt"
  | .disputed => fact courtSource "Der allgemeine Erklärungsempfänger ist streitig" .disputed

inductive Actor where
  | personal (person : String) (actualPersonalDeclaration : Evidence)
  | caretaker (person : String) (record : Option UnilateralHistory)
  | otherRepresentative (person : String)
  | unknown | disputed
  deriving Repr

structure TestatorDeathAfterIssue where
  testator : String
  death : Occurrence
  continuedEffectOfThisExactDeclarationLegallyAssessed : Evidence := .unknown
  deriving Repr

structure Attempt where
  matter : Matter
  id : String
  issued : Occurrence
  receipt : Occurrence
  actor : Actor
  capacityOfTestator : CapacityAt
  testatorAliveAtReceipt : Evidence := .unknown
  specificallyChallengesThisPart : Evidence := .unknown
  recipient : Recipient := .unknown
  legalReceiptOfThisDeclaration : Evidence := .unknown
  benefit : Benefit := .unknown
  otherLife : CounterpartyLife := .unknown
  notarization : Form.Facts := {}
  formRecordForThisDeclaration : Evidence := .unknown
  deathBeforeAccessReview : Option TestatorDeathAfterIssue := none
  deriving Repr

def Attempt.declared (a : Attempt) (source : String) : Guard :=
  let m := a.matter
  .all [m.bound source,
    .check "Anfechtung und ihr Abgabevorgang sind bezeichnet" (!a.id.isEmpty && !a.issued.name.isEmpty),
    a.issued.observed m.asOf "Die bezeichnete Anfechtungserklärung wurde abgegeben" [source],
    strictlyAfter a.issued.atTime m.agreement.document.concluded.atTime source,
    fact source "Der konkrete Erklärungsinhalt ist Anfechtung gerade des bezeichneten Vertragsverfügungsteils"
      a.specificallyChallengesThisPart]

def Attempt.atReceiptTime (a : Attempt) : Guard :=
  .check "Der geprüfte Zugangszeitpunkt liegt beim oder nach dem Beginn dieser Erklärung und bis zum Bewertungszeitpunkt"
    (a.issued.atTime ≤ a.receipt.atTime && a.receipt.atTime ≤ a.matter.asOf)

def Attempt.legallyReceived (a : Attempt) : Guard := .all [a.atReceiptTime,
  .check "Abgabe und Zugang werden unter getrennten Vorgangskennungen dokumentiert"
    (!a.receipt.name.isEmpty && a.issued.name != a.receipt.name),
  a.receipt.observed a.matter.asOf "Der Zugang dieser Erklärung ist tatsächlich belegt" [courtSource],
  fact courtSource "Rechtlich maßgeblicher Zugang genau dieser Erklärung beim konkret bezeichneten Empfänger"
    a.legalReceiptOfThisDeclaration]

def Attempt.distinctRecordedDeaths (a : Attempt) : Guard :=
  match a.otherLife,a.deathBeforeAccessReview with
  | .died other d,some review =>
    if other == a.matter.counterparty && review.testator == a.matter.testator && !d.name.isEmpty &&
        d.established == .yes && review.death.established == .yes && d.name == review.death.name &&
        d.atTime ≤ a.matter.asOf && review.death.atTime ≤ a.matter.asOf then
      fact groundsSource "Zwei belegte Todesfälle verschiedener Personen tragen dieselbe Ereigniskennung" .disputed
    else .top
  | _,_ => .top

def Attempt.separateCounterpartyEvents (a : Attempt) : Guard :=
  match a.otherLife with
  | .died who death =>
    if who == a.matter.counterparty && death.established == .yes &&
        ((death.name == a.issued.name && a.issued.established == .yes) ||
          (death.name == a.receipt.name && a.receipt.established == .yes)) then
      fact courtSource "Der belegte Tod der anderen Vertragspartei nutzt dieselbe Kennung wie die bestätigte Abgabe oder der bestätigte Zugang" .disputed
    else .top
  | _ => .top

def Attempt.specialRecipientRequired (a : Attempt) : Guard := .all [
  a.declared courtSource,a.atReceiptTime,a.benefit.third a.matter,a.separateCounterpartyEvents,a.distinctRecordedDeaths,
  a.otherLife.diedBefore a.matter a.receipt.atTime]

def Attempt.receivedByCourt (a : Attempt) : Guard := .all [
  a.specialRecipientRequired,a.recipient.specialCourt,a.legallyReceived]

def Attempt.generalRecipient (a : Attempt) : Guard :=
  let capacity := match a.recipient with
    | .contractingParty person legallyConfirmed =>
      if person == a.matter.counterparty then
        let died := a.otherLife.diedBefore a.matter a.receipt.atTime
        if died.established && legallyConfirmed == .yes && a.legalReceiptOfThisDeclaration == .yes then
          fact courtSource "Die Akte bestätigt den unmittelbaren Zugang persönlich bei einer nachweislich bereits verstorbenen Vertragspartei" .disputed
        else .deny died
      else .top
    | _ => .top
  .all [a.recipient.general a.matter,a.separateCounterpartyEvents,a.distinctRecordedDeaths,capacity]

def Attempt.adequateRecipient (a : Attempt) : Guard := .any [a.receivedByCourt,.all [
  a.declared courtSource,.deny a.specialRecipientRequired,a.generalRecipient,a.legallyReceived]]

def Attempt.issuedBeforeTestatorDeath (a : Attempt) : Guard :=
  match a.deathBeforeAccessReview with
  | some review =>
    let d := review.death
    if review.testator != a.matter.testator || d.established != .yes then .top
    else if a.issued.established == .yes && (d.name == a.issued.name || d.atTime < a.issued.atTime) then
      fact personalSource "Belegte persönliche Abgabe und Tod des Erblassers widersprechen sich hinsichtlich Ereigniskennung oder Reihenfolge" .disputed
    else strictlyAfter d.atTime a.issued.atTime personalSource
  | none => .top

def Attempt.effectDespiteDeath (a : Attempt) (review : TestatorDeathAfterIssue) : Guard :=
  let d := review.death
  if review.testator != a.matter.testator || d.name.isEmpty then
    gap groundsSource "Der besondere Todesbefund ist dem Erblasser dieser Vertragsverfügung zugeordnet"
  else if d.established != .yes || d.atTime > a.matter.asOf then
    fact groundsSource "Ein rechtlich erheblicher Todesfall ist für diese Person bis zum Bewertungszeitpunkt festgestellt"
      (if d.established == .disputed then .disputed else .unknown)
  else if d.name == a.receipt.name && d.established == .yes && a.receipt.established == .yes then
    fact groundsSource "Belegter Zugang und der Tod des Erblassers sind unter derselben Ereigniskennung geführt" .disputed
  else .all [a.issuedBeforeTestatorDeath,
    d.observed a.matter.asOf "Tatsächlicher Tod des Erblassers nach der Abgabe" [groundsSource],
    strictlyAfter a.receipt.atTime d.atTime groundsSource,
    fact groundsSource "Die Wirksamkeit der konkret abgegebenen Erklärung trotz späteren Todes ist im Sonderfall einschließlich § 130 Absatz 3 rechtlich geprüft"
      review.continuedEffectOfThisExactDeclarationLegallyAssessed]

def Attempt.effectInLightOfDeath (a : Attempt) : Guard := .all [a.distinctRecordedDeaths,
  match a.testatorAliveAtReceipt,a.deathBeforeAccessReview with
  | .disputed,_ => fact groundsSource "Leben des Erblassers zum maßgeblichen Zugangszeitpunkt ist streitig" .disputed
  | .yes,some r =>
    if r.testator == a.matter.testator && r.death.established == .yes && r.death.atTime < a.receipt.atTime then
      fact groundsSource "Der belegte Tod des Erblassers liegt vor seinem positiv festgestellten Leben beim Zugang" .disputed
    else if r.testator == a.matter.testator && r.death.established == .yes && r.death.atTime == a.receipt.atTime then
      gap groundsSource "Reihenfolge von Tod und Zugang an derselben Zeitmarke"
    else fact groundsSource "Der Erblasser lebte zum Zugangszeitpunkt" .yes
  | .yes,none => fact groundsSource "Der Erblasser lebte zum Zugangszeitpunkt" .yes
  | .no,some r =>
    if r.testator == a.matter.testator && r.death.established == .yes && a.receipt.atTime < r.death.atTime &&
        r.death.atTime ≤ a.matter.asOf then
      fact groundsSource "Der belegte Tod liegt nach dem Zeitpunkt, in dem der Erblasser laut anderer Angabe bereits verstorben war" .disputed
    else a.effectDespiteDeath r
  | .unknown,some r =>
    if r.testator == a.matter.testator && !r.death.name.isEmpty && r.death.name != a.issued.name &&
        r.death.name != a.receipt.name && r.death.established == .yes && a.receipt.atTime < r.death.atTime &&
        r.death.atTime ≤ a.matter.asOf then
      .all [r.death.observed a.matter.asOf "Tatsächlicher Tod des Erblassers nach dem gesicherten Zugang ist festgestellt" [groundsSource],
        .check "Der Erblasser lebte vor diesem späteren Tod im geprüften Zugangszeitpunkt" true]
    else a.effectDespiteDeath r
  | .no,none | .unknown,none => gap groundsSource "Rechtliche Wirkung der Erklärung bei möglichem Tod des Erblassers zwischen Abgabe und Zugang ist geprüft"]

def Attempt.notariallyRecorded (a : Attempt) : Guard := .all [
  a.declared formSource,
  .check "Die Formprüfung ist der einseitigen Erklärung zugeordnet" !a.notarization.declarations.isContract,
  fact formSource "Der Formbefund betrifft genau die bezeichnete Anfechtungserklärung" a.formRecordForThisDeclaration,
  Form.notarialForm a.notarization]

def Attempt.personalDeclaration (a : Attempt) : Guard := .all [a.declared personalSource,a.issuedBeforeTestatorDeath,
  match a.actor with
  | .personal actor expressly => .all [
      .check "Der Erblasser handelt selbst" (actor == a.matter.testator),
      fact personalSource "Der Erblasser hat die konkrete Erklärung persönlich abgegeben" expressly,
      a.capacityOfTestator.full a.matter.testator a.issued.atTime,
      .deny (a.capacityOfTestator.findings.nullDeclaration a.issued.atTime)]
  | .caretaker .. | .otherRepresentative _ => .bottom
  | .unknown => gap personalSource "Erklärende Person und ihr persönliches Handeln sind festgestellt"
  | .disputed => fact personalSource "Persönliche Abgabe durch den Erblasser ist streitig" .disputed]

def Attempt.caretakerFits (a : Attempt) (person : String) (h : UnilateralHistory) : Guard :=
  let d := h.procedure.deal
  let source := caretakerSource
  .all [a.declared source,
    .check "Betreuungsakte verbindet Erblasser, Betreuer und dieselbe Anfechtungserklärung mit ihrem Empfänger und Bezugspunkt"
      (d.context.person == a.matter.testator && d.matterAtAct.office.order.holder == person &&
        d.transaction.id == a.id && d.declaration == a.issued.name && d.recipient == a.recipient.name &&
        d.actAt == a.issued.atTime && d.assessedAt == a.matter.asOf),
    a.capacityOfTestator.bound a.matter.testator a.issued.atTime source,
    a.capacityOfTestator.findings.incapable a.issued.atTime,
    d.occurred source]

def Attempt.caretakerEligible (a : Attempt) : Guard :=
  match a.actor with
  | .caretaker person (some h) => a.caretakerFits person h
  | .caretaker _ none => gap caretakerSource "Bestellung, Aufgabenbereich und Handlung des konkret bezeichneten Betreuers sind belegt"
  | .personal .. | .otherRepresentative _ => .bottom
  | .unknown => gap caretakerSource "Ob ein für gerade diese Anfechtung zuständiger Betreuer gehandelt hat"
  | .disputed => fact caretakerSource "Handeln eines zuständigen Betreuers ist streitig" .disputed

def challengeApproval (h : UnilateralHistory) : UnilateralHistory := {h with
  procedure.requirement := .assessed h.procedure.deal.reference .inheritance .yes}

def Attempt.finalGrantAfterCourtAccess (a : Attempt) (record : UnilateralHistory) : Guard :=
  let h := challengeApproval record
  .all [h.effectOnFinalGrant,
    match h.procedure.court.data?.bind (·.effectiveAt) with
    | some final => strictlyAfter final a.receipt.atTime caretakerSource
    | none => gap caretakerSource "Rechtskraft der nachträglichen Genehmigung ist zum Zugang beim Gericht zeitlich zugeordnet"]

def Attempt.caretakerApproval (a : Attempt) : Guard :=
  match a.actor with
  | .caretaker person (some record) =>
    let h := challengeApproval record
    let consent := h.procedure.priorApproval
    let procedureForm := h.procedure.deal.form
    .all [a.caretakerFits person h, match a.recipient with
      | .probateCourt .. => .all [procedureForm.is .beforeCourt caretakerSource,
          .any [consent,a.finalGrantAfterCourtAccess h]]
      | .contractingParty .. => .all [procedureForm.is .privateDeclaration caretakerSource,
          consent,.deny h.rejectedForMissingPresentation]
      | .separatelyAdjudicated .. => gap caretakerSource "Die Genehmigungsregeln für den ergänzend beurteilten Empfänger sind eingeordnet"
      | .unknown => gap caretakerSource "Die Einordnung als gerichtliche oder private Erklärung ist bestimmt"
      | .disputed => fact caretakerSource "Die Einordnung als gerichtliche oder private Erklärung ist streitig" .disputed]
  | _ => a.caretakerEligible

def Attempt.challengeRequirementsApartFromPeriod (a : Attempt) (ground : Ground) : Guard := .all [
  ground.material a.matter a.receipt.atTime,a.adequateRecipient,a.notariallyRecorded,a.effectInLightOfDeath,
  .any [a.personalDeclaration,a.caretakerApproval]]

structure CourtNotice where
  declaration : String
  court : String
  beneficiary : String
  notified : Occurrence
  correctContentAndLegalNotice : Evidence := .unknown
  deriving Repr

def Attempt.noticeOwed (a : Attempt) : Guard := a.receivedByCourt

def CourtNotice.delivered (n : CourtNotice) (a : Attempt) : Guard := .all [
  a.noticeOwed,
  .check "Mitteilung des Nachlassgerichts gehört genau zu dieser Anfechtung und ihrer dritten Person"
    (n.declaration == a.issued.name && n.court == a.recipient.name && !n.notified.name.isEmpty &&
      n.notified.name != a.issued.name && n.notified.name != a.receipt.name &&
      (match a.benefit with | .thirdParty person _ => person == n.beneficiary | _ => false)),
  n.notified.observed a.matter.asOf "Die gerichtliche Mitteilung ist für diesen Vorgang nachgewiesen" [noticeSource],
  strictlyAfter n.notified.atTime a.receipt.atTime noticeSource,
  fact noticeSource "Inhalt und Adressierung der besonderen Mitteilung sind rechtlich geprüft" n.correctContentAndLegalNotice]

def Attempt.findings (a : Attempt) (g : Ground) (notice : Option CourtNotice := none) : List (Branch String) :=
  let subject := a.matter.subject
  let received := some a.receipt.atTime
  [emit "2281-material-ground-for-this-inheritance-contract-disposition" subject
      "Ein gesetzlicher Anfechtungsgrund des Erblassers trägt den bezeichneten Teil der Vertragsverfügung."
      groundsSource (g.material a.matter a.receipt.atTime) received,
   emit "2281-probate-court-is-the-required-recipient" subject
      "Die Erklärung ist dem Nachlassgericht gegenüber abzugeben."
      courtSource a.specialRecipientRequired received,
   emit "2281-probate-court-must-have-received-the-exact-declaration" subject
      "Das zuständige Nachlassgericht hat gerade diese Anfechtungserklärung rechtlich erhalten."
      courtSource a.receivedByCourt received,
   emit "2281-probate-court-should-inform-the-third-party" subject
      "Das Nachlassgericht soll die Erklärung der konkret bedachten dritten Person mitteilen."
      noticeSource a.noticeOwed received,
   emit "2281-probate-court-notice-of-the-exact-declaration-is-documented" subject
      "Das richtige Nachlassgericht hat die bezeichnete bedachte Person über genau diese Erklärung unterrichtet."
      noticeSource (.all [a.noticeOwed,match notice with
        | some n => n.delivered a
        | none => gap noticeSource "Konkrete Mitteilung durch das Nachlassgericht ist belegt"]) (notice.map (·.notified.atTime)),
   emit "2281-declaration-can-take-effect-given-the-testators-lifetime" subject
      "Das Leben des Erblassers beim Zugang oder die besondere Wirkung der vorher abgegebenen Erklärung ist rechtlich geprüft."
      groundsSource a.effectInLightOfDeath received,
   emit "2282-testator-made-the-challenge-personally" subject
      "Der Erblasser hat persönlich und mit der im Abgabezeitpunkt erforderlichen Fähigkeit erklärt."
      personalSource a.personalDeclaration (some a.issued.atTime),
   emit "2282-competent-caretaker-can-challenge-for-incapable-testator" subject
      "Ein für diesen Vorgang zuständiger Betreuer handelt für den geschäftsunfähigen Erblasser."
      caretakerSource a.caretakerEligible (some a.issued.atTime),
   emit "2282-caretaker-challenge-meets-the-court-approval-requirements" subject
      "Die konkrete Anfechtung des Betreuers erfüllt den einschlägigen gerichtlichen Genehmigungsweg."
      caretakerSource a.caretakerApproval,
   emit "2282-the-challenge-declaration-is-notarially-recorded" subject
      "Die bezeichnete Anfechtungserklärung erfüllt die gesetzliche notarielle Form."
      formSource a.notariallyRecorded (some a.issued.atTime),
   emit "2281-and-2282-grounds-declaration-and-receipt-supported" subject
      "Grund, Erklärung, persönliche Rolle oder zuständige Betreuung, Form und Empfänger sind geprüft. Die Jahresfrist ist gesondert auszuwerten."
      groundsSource (a.challengeRequirementsApartFromPeriod g)] ++
  (match g with
   | .omission o => [emit "2281-the-omitted-protected-heir-legally-existed-at-the-challenge" subject
        "Die übergangene pflichtteilsberechtigte Person war im Anfechtungszeitpunkt im rechtlichen Sinne vorhanden."
        omissionSource (o.presentAt a.matter a.receipt.atTime) received]
   | _ => [])

structure Confirmation where
  matter : Matter
  person : String
  act : Occurrence
  performedPersonally : Evidence := .unknown
  capacity : CapacityAt
  legallyVoidableByThisTestatorBeforeAct : Evidence := .unknown
  consciouslyConfirmsThisSpecificDisposition : Evidence := .unknown
  deriving Repr

def Confirmation.permitted (c : Confirmation) : Guard := .all [
  c.matter.bound confirmSource,
  .check "Der Erblasser selbst ist als erklärende Person der bezeichneten Bestätigung identifiziert"
    (c.person == c.matter.testator && !c.act.name.isEmpty),
  c.act.observed c.matter.asOf "Der konkrete Bestätigungsakt ist beobachtet" [confirmSource],
  strictlyAfter c.act.atTime c.matter.agreement.document.concluded.atTime confirmSource,
  fact confirmSource "Der Erblasser hat die Erklärung persönlich abgegeben" c.performedPersonally,
  c.capacity.full c.person c.act.atTime,
  .deny (c.capacity.findings.nullDeclaration c.act.atTime),
  fact confirmSource "Unmittelbar vor diesem Akt war die Vertragsverfügung für diesen Erblasser anfechtbar"
    c.legallyVoidableByThisTestatorBeforeAct,
  fact confirmSource "Die Erklärung ist bewusst als Bestätigung genau dieser im Übrigen anfechtbaren Vertragsverfügung vorgenommen"
    c.consciouslyConfirmsThisSpecificDisposition]

def Confirmation.finding (c : Confirmation) : Branch String :=
  emit "2284-personal-confirmation-bars-challenge-of-this-voidable-contractual-disposition" c.matter.subject
    "Der Erblasser hat die bezeichnete anfechtbare Vertragsverfügung selbst bestätigt. Das geprüfte Anfechtungsrecht ist damit gemäß § 144 ausgeschlossen."
    confirmSource c.permitted (some c.act.atTime)

namespace Examples

open InheritanceContractFormation (Contract Party)
open AdultCareAppointment (Area CaseEvent CaseRef)
open AdultCareDutiesAndWishes (Matter)
open AdultCareAssetNotices (ActionOccurrence)
open AdultCareApprovalProcedure (CourtDecision ProcedureDeal)

private def adult : PersonFacts := ⟨some 46,.no,.no,.no,.no,.no⟩
private def incapable : PersonFacts := ⟨some 46,.yes,.yes,.no,.no,.no⟩
private def principal := "Mona Klaus"
private def otherParty := "Bettina Klaus"
private def carer := "Joel Horn"
private def probate := "Nachlassgericht Büren"
private def careCourt := "Betreuungsgericht Büren"
private def outsider := "Sina Mark"
private def testamentaryParty (name : String) (created : Tick) : Party :=
  ⟨name,.testator,.personally name .yes,.yes,⟨name,created,adult,.yes⟩,.yes,none⟩

def syntheticAttempt (created issued received review : Tick) : Attempt :=
  let agreement : Contract := ⟨"Erbvertrag J77","Akte N84",testamentaryParty principal created,
    testamentaryParty otherParty created,⟨"Notarielle Errichtung R80",created,.yes⟩,review,.yes,.yes⟩
  let disposition : InheritanceContractDispositions.Disposition :=
    ⟨agreement.id,"Klausel 5",.first,principal,.legacy,.contractual .yes,.yes⟩
  let matter : InheritanceContractChallenge.Matter :=
    ⟨.legallyAssessed agreement .yes,disposition,"Vermächtnis an Sina Mark","Irrtum I77",.yes⟩
  { matter, id := "Anfechtung A6", issued := ⟨"Erklärung A65",issued,.yes⟩, receipt := ⟨"Zugang A66",received,.yes⟩,
    actor := .personal principal .yes,capacityOfTestator := ⟨principal,issued,adult,.yes⟩,
    testatorAliveAtReceipt := .yes,specificallyChallengesThisPart := .yes,recipient := .contractingParty otherParty .yes,
    legalReceiptOfThisDeclaration := .yes,benefit := .thirdParty outsider .yes,otherLife := .alive otherParty received .yes,
    notarization := {jointNotarialRecording := .yes,judicialSettlement := .no},formRecordForThisDeclaration := .yes }

def errorGround : Ground := .error ⟨.content,.yes,.yes,.yes⟩
private def errorWithoutCausality : Ground := .error ⟨.unmeantDeclaration,.yes,.yes,.no⟩
private def motiveGround : Ground := .motive ⟨.predictedEntry,"Beabsichtigte Betriebsübernahme",.yes,.yes⟩
private def threatGround : Ground := .threat ⟨"Drohung mit dem Entzug des Arbeitsplatzes",.yes,.yes,.yes⟩
private def lawfulWarning : Ground := .threat ⟨"Rechtmäßige Kündigungsankündigung",.yes,.no,.yes⟩
private def usual := syntheticAttempt 15 70 72 99
private def omission : Omission :=
  ⟨"Nils Klaus",72,.yes,.yes,.yes,.yes,Observed.at 43,{},.no,.no⟩
private def lateCourt : Attempt := {
  usual with
  recipient := .probateCourt probate .yes
  otherLife := .died otherParty ⟨"Todesnachweis D3",50,.yes⟩ }
private def correspondence : CourtNotice := ⟨lateCourt.issued.name,probate,outsider,⟨"Mitteilung M7",85,.yes⟩,.yes⟩
private def clerk := {lateCourt with recipient := .contractingParty otherParty .yes}
private def deceasedPrivateRecipient := {clerk with benefit := .other .yes}
private def successorRecipient :=
  {deceasedPrivateRecipient with recipient := .separatelyAdjudicated "Erbin der anderen Vertragspartei" .yes}
private def aliasedDeath := {lateCourt with otherLife := .died otherParty ⟨lateCourt.issued.name,50,.yes⟩}
private def deathAfterIssue : TestatorDeathAfterIssue := ⟨principal,⟨"Tod der Erblasserin D11",71,.yes⟩,.unknown⟩
private def posthumousAccess : Attempt := {
  usual with
  testatorAliveAtReceipt := .no
  deathBeforeAccessReview := some deathAfterIssue }
private def laterDeathOfTestator : Attempt := {
  usual with
  testatorAliveAtReceipt := .unknown
  deathBeforeAccessReview := some {deathAfterIssue with death.atTime := 83} }
private def deathOutsideAssessment : Attempt := {
  laterDeathOfTestator with
  deathBeforeAccessReview := some {deathAfterIssue with death.atTime := 150} }
private def aliasedTwoDeaths : Attempt := {
  lateCourt with
  deathBeforeAccessReview := some {deathAfterIssue with death := ⟨"Todesnachweis D3",83,.yes⟩} }
private def incapableAtIssue : CapacityAt := {usual.capacityOfTestator with findings := incapable}
private def area : Area := .ordinary "Abwicklung erbrechtlicher Angelegenheiten"
private def careContext : CaseRef := ⟨"XVII 7 · Bestellung",principal,70⟩
private def event (id actor recipient subject : String) (time : Tick) : CaseEvent :=
  ⟨careContext.docket,principal,id,actor,recipient,subject,.known time,.yes⟩
private def careMatter : AdultCareDutiesAndWishes.Matter :=
  let order : AdultCareAppointment.CourtOrder := {
    context := careContext,court := careCourt,holder := carer,reference := "Bestellung 7 A",
    issued := event "Beschlusserlass 7 A" careCourt "Akte" "Bestellung 7 A" 20,
    appointsThisHolderInThisCase := .yes,
    notice := .ordinary (event "Bekanntgabe 7 A" careCourt carer "Bestellung 7 A" 30) }
  let office : AdultCareAppointment.Scope.Facts := {
    order,assignments := [⟨area,.yes,.no⟩],completeAssignmentList := .yes,
    effectBasis := .ordinary ⟨{careContext with asOf := 20},careCourt,order.reference,order.issued.eventId,some 50,.yes⟩,
    stillOperativeInThisCase := .yes }
  ⟨office,area,usual.id,"",.yes⟩
private def procedure (a : Attempt) (form : TransactionForm) : ProcedureDeal :=
  let actual : ActionOccurrence := ⟨event a.issued.name carer a.recipient.name careMatter.question a.issued.atTime,a.id⟩
  ⟨careMatter,⟨a.id,.performed actual,.yes⟩,a.issued.name,a.recipient.name,form,a.matter.asOf⟩
private def decision (d : ProcedureDeal) (issue notice final : Tick) : CourtDecision := {
  reference := d.reference,order := "Genehmigung B55",direction := .approves,
  issued := event "Erlass B55" careCourt "Akte" "Genehmigung B55" issue,
  declared := event "Erklärung B55" careCourt carer "Genehmigung B55" notice,
  addressee := ⟨d.reference,carer,some notice,.yes⟩,
  becameFinal := event "Rechtskraft B55" careCourt "Akte" "Genehmigung B55" final,
  directionCertified := .yes }
private def approved (d : ProcedureDeal) (order : CourtDecision) : UnilateralHistory :=
  {procedure := ⟨d,.assessed d.reference .inheritance .yes,.documented order .yes,.unknown⟩,
    presentation := .absentAfterReview,objection := .absentAfterReview}
private def laterCourtApproval : Attempt :=
  let d := procedure lateCourt .beforeCourt
  {lateCourt with actor := .caretaker carer (some (approved d (decision d 77 80 85))),capacityOfTestator := incapableAtIssue}
private def privateAfterApproval : Attempt :=
  let d := procedure usual .privateDeclaration
  {usual with actor := .caretaker carer (some (approved d (decision d 77 80 85))),capacityOfTestator := incapableAtIssue}
private def privatePriorApproval : Attempt :=
  let d := procedure usual .privateDeclaration
  {usual with actor := .caretaker carer (some (approved d (decision d 55 60 65))),capacityOfTestator := incapableAtIssue}
private def withoutApproval : Attempt :=
  let d := procedure usual .privateDeclaration
  let h := approved d (decision d 55 60 65)
  { usual with
    actor := .caretaker carer (some {h with procedure.court := .absentAfterReview})
    capacityOfTestator := incapableAtIssue }
private def approvalUnresolved : Attempt :=
  let d := procedure lateCourt .beforeCourt
  let order := decision d 77 80 85
  let h := approved d {order with becameFinal := {}}
  {lateCourt with actor := .caretaker carer (some h),capacityOfTestator := incapableAtIssue}
private def confirmation : Confirmation := ⟨usual.matter,principal,⟨"Persönliche Bestätigung B4",90,.yes⟩,
  .yes,⟨principal,90,adult,.yes⟩,.yes,.yes⟩
private def unresolved (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

set_option maxRecDepth 26000
set_option maxHeartbeats 62000000

theorem distinct_material_grounds_depend_on_original_error_or_unlawful_determining_threat :
    (usual.challengeRequirementsApartFromPeriod errorGround).established &&
    (usual.challengeRequirementsApartFromPeriod motiveGround).established &&
    (usual.challengeRequirementsApartFromPeriod threatGround).established &&
    (usual.challengeRequirementsApartFromPeriod errorWithoutCausality).established false &&
    (usual.challengeRequirementsApartFromPeriod lawfulWarning).established false &&
    unresolved (usual.challengeRequirementsApartFromPeriod .unknown) := by decide

theorem an_omitted_protected_heir_must_exist_at_the_act_and_have_been_materially_overlooked :
    (usual.challengeRequirementsApartFromPeriod (.omission omission)).established &&
    (usual.challengeRequirementsApartFromPeriod (.omission {omission with legallyPresentAtChallenge := .no})).established false &&
    (usual.challengeRequirementsApartFromPeriod (.omission {omission with wouldMakeSameDispositionIfAware := .yes})).established false &&
    (usual.challengeRequirementsApartFromPeriod (.omission {omission with currentAt := 75})).established false &&
    unresolved (usual.challengeRequirementsApartFromPeriod (.omission {omission with compulsoryShareEntitledAtChallenge := .unknown})) := by decide

theorem the_specific_court_route_and_later_notice_do_not_share_their_completion_requirements :
    usual.specialRecipientRequired.established false && usual.adequateRecipient.established &&
    lateCourt.specialRecipientRequired.established && lateCourt.adequateRecipient.established &&
    clerk.adequateRecipient.established false &&
    ({lateCourt with receipt.established := .unknown}.specialRecipientRequired).established &&
    unresolved ({lateCourt with receipt.established := .unknown}.legallyReceived) &&
    unresolved ({usual with otherLife := .unknown}.adequateRecipient) &&
    lateCourt.noticeOwed.established && (correspondence.delivered lateCourt).established &&
    ({correspondence with beneficiary := "Andere Person"}.delivered lateCourt).established false := by decide

theorem access_reception_and_legal_effect_after_death_need_distinct_and_consistent_records :
    posthumousAccess.personalDeclaration.established && posthumousAccess.legallyReceived.established &&
    unresolved (posthumousAccess.challengeRequirementsApartFromPeriod errorGround) &&
    ({posthumousAccess with deathBeforeAccessReview := some {deathAfterIssue with
      continuedEffectOfThisExactDeclarationLegallyAssessed := .yes}}.challengeRequirementsApartFromPeriod errorGround).established &&
    deceasedPrivateRecipient.specialRecipientRequired.established false && disputed deceasedPrivateRecipient.adequateRecipient &&
    successorRecipient.adequateRecipient.established && disputed aliasedDeath.specialRecipientRequired := by decide

theorem a_known_later_death_supports_prior_life_but_two_deaths_need_distinct_event_identifiers :
    (laterDeathOfTestator.challengeRequirementsApartFromPeriod errorGround).established &&
    deathOutsideAssessment.legallyReceived.established &&
    unresolved (deathOutsideAssessment.challengeRequirementsApartFromPeriod errorGround) &&
    aliasedTwoDeaths.legallyReceived.established && disputed aliasedTwoDeaths.specialRecipientRequired &&
    disputed (aliasedTwoDeaths.challengeRequirementsApartFromPeriod errorGround) := by decide

theorem incapacity_and_competent_court_approval_are_independent_requirements :
    laterCourtApproval.caretakerEligible.established && laterCourtApproval.caretakerApproval.established &&
    (laterCourtApproval.challengeRequirementsApartFromPeriod errorGround).established &&
    privatePriorApproval.caretakerApproval.established && privateAfterApproval.caretakerApproval.established false &&
    withoutApproval.caretakerEligible.established && withoutApproval.caretakerApproval.established false &&
    unresolved approvalUnresolved.caretakerApproval &&
    ({privatePriorApproval with capacityOfTestator := usual.capacityOfTestator}.caretakerEligible).established false &&
    ({usual with actor := .otherRepresentative carer}.challengeRequirementsApartFromPeriod errorGround).established false &&
    ({usual with notarization.jointNotarialRecording := .no}.challengeRequirementsApartFromPeriod errorGround).established false &&
    ({usual with capacityOfTestator.findings.temporaryDisturbance := .yes}.personalDeclaration).established false := by decide

theorem confirmation_requires_the_testators_own_legally_relevant_declaration :
    confirmation.permitted.established &&
    ({confirmation with person := carer,capacity.person := carer}.permitted).established false &&
    ({confirmation with performedPersonally := .no}.permitted).established false &&
    unresolved ({confirmation with consciouslyConfirmsThisSpecificDisposition := .unknown}.permitted) := by decide

private def row (id description : String) (a : Attempt) (g : Ground) (notice : Option CourtNotice := none) : PackageCase :=
  ⟨"ICA-" ++ id,description,a.findings g notice,some a.matter.asOf,[],
    ["Geprüft sind die materiellen Voraussetzungen, die persönliche Beteiligung, die Form und der Empfänger. Die Jahresfrist ist gesondert zu prüfen."]⟩

private def confirmationRow (id description : String) (c : Confirmation) : PackageCase :=
  ⟨"ICA-" ++ id,description,[c.finding],some c.matter.asOf,[],[]⟩

def cases : List PackageCase := [
  row "MATERIAL-ERROR" "Die Erblasserin irrt bei Errichtung über den Inhalt des bezeichneten Vermächtnisses und ficht ihre Verfügung persönlich an." usual errorGround,
  row "MOTIVE-ERROR" "Eine für dieses Vermächtnis ursächliche irrige Erwartung ist festgestellt." usual motiveGround,
  row "NO-CAUSAL-ERROR" "Der Irrtum ist belegt. Die Erblasserin hätte bei Kenntnis ebenso verfügt." usual errorWithoutCausality,
  row "UNLAWFUL-THREAT" "Die widerrechtliche Drohung war für den bezeichneten Verfügungsteil ursächlich." usual threatGround,
  row "GROUND-OPEN" "Der konkrete Grund für die Anfechtung wurde bislang nicht festgestellt." usual .unknown,
  row "OMITTED-AFTERBORN-HEIR" "Ein nach Errichtung geborenes und bei Zugang pflichtteilsberechtigtes Kind wurde übergangen." usual (.omission omission),
  row "OMITTED-PERSON-NOT-PRESENT" "Die bezeichnete Person war bei der Anfechtung rechtlich nicht mehr vorhanden."
    usual (.omission {omission with legallyPresentAtChallenge := .no}),
  row "SAME-DISPOSITION" "Die Erblasserin hätte bei Kenntnis des Pflichtteilsberechtigten das gleiche Vermächtnis angeordnet."
    usual (.omission {omission with wouldMakeSameDispositionIfAware := .yes}),
  row "PROBATE-COURT-WITH-NOTICE" "Nach dem Tod der anderen Vertragspartei geht dem Nachlassgericht die Erklärung zur Drittzuwendung zu. Die Mitteilung ist belegt."
    lateCourt errorGround (some correspondence),
  row "PROBATE-COURT-NOTICE-OPEN" "Der besondere Zugang beim Nachlassgericht ist belegt. Die Mitteilung an die bedachte Person ist noch offen."
    lateCourt errorGround,
  row "PROBATE-COURT-ACCESS-OPEN" "Die Anfechtung müsste gegenüber dem zuständigen Nachlassgericht erklärt werden. Der tatsächliche Zugang bleibt offen."
    {lateCourt with receipt.established := .unknown} errorGround,
  row "WRONG-PRIVATE-RECIPIENT" "Die Erklärung ging nach dem Tod der anderen Vertragspartei an einen privaten Empfänger."
    clerk errorGround,
  row "DECEASED-PRIVATE-RECIPIENT" "Für einen Fall ohne Drittbegünstigung behauptet die Akte den persönlichen Zugang bei der bereits verstorbenen anderen Vertragspartei."
    deceasedPrivateRecipient errorGround,
  row "SEPARATELY-ASSESSED-SUCCESSOR" "Für denselben Fall ohne Drittbegünstigung ist Zugang bei der rechtlich zuständigen Nachfolgerin ausdrücklich bestätigt."
    successorRecipient errorGround,
  row "DEATH-AND-ISSUE-SHARE-IDENTITY" "Der Tod der anderen Vertragspartei und die spätere belegte Erklärung tragen dieselbe Ereigniskennung."
    aliasedDeath errorGround,
  row "DECLARANT-DIES-BEFORE-ACCESS-OPEN" "Die Erblasserin stirbt nach persönlicher Abgabe vor belegtem Zugang. Die besondere rechtliche Wirkung ist noch zu beurteilen."
    posthumousAccess errorGround,
  row "DECLARANT-DIES-BEFORE-ACCESS-ASSESSED" "Die Wirkung der vorher persönlich abgegebenen Erklärung trotz späteren Todes ist für diesen Sachverhalt rechtlich geprüft."
    {posthumousAccess with deathBeforeAccessReview := some {deathAfterIssue with continuedEffectOfThisExactDeclarationLegallyAssessed := .yes}}
    errorGround,
  row "DECLARANT-DIES-AFTER-ACCESS" "Der Tod der Erblasserin wird eindeutig nach dem rechtlich belegten Zugang datiert. Ein gesonderter Lebensbefund für den Zugangszeitpunkt fehlt."
    laterDeathOfTestator errorGround,
  row "DECLARANT-DEATH-OUTSIDE-ASSESSMENT" "Bei der zeitlich begrenzten Bewertung war nur der Zugang belegt. Der in der späteren Akte dokumentierte Tod ereignete sich nach dem Bewertungszeitpunkt."
    deathOutsideAssessment errorGround,
  row "TWO-DEATHS-SHARE-IDENTITY" "Die Todesnachweise für beide ursprünglichen Parteien verwenden dieselbe Ereigniskennung bei verschiedenen Zeiten."
    aliasedTwoDeaths errorGround,
  row "ORDINARY-REPRESENTATIVE" "Der gewöhnliche Bevollmächtigte hat die notarielle Anfechtung abgegeben."
    {usual with actor := .otherRepresentative carer} errorGround,
  row "INCAPABLE-TESTATOR" "Der Betreuer der geschäftsunfähigen Erblasserin gibt gegenüber dem Nachlassgericht die Anfechtung ab. Die nachträgliche Genehmigung wird rechtskräftig."
    laterCourtApproval errorGround,
  row "PRIVATE-PRIOR-APPROVAL" "Der zuständige Betreuer ficht mit vorheriger gerichtlicher Genehmigung gegenüber der anderen Vertragspartei an."
    privatePriorApproval errorGround,
  row "PRIVATE-NO-APPROVAL" "Für die private Anfechtung durch den Betreuer fehlt auch bei vollständiger Akte die gerichtliche Genehmigung."
    withoutApproval errorGround,
  row "PRIVATE-LATE-APPROVAL" "Eine Genehmigung gegenüber dem Betreuer wurde erst nach der privaten Erklärung erteilt."
    privateAfterApproval errorGround,
  row "COURT-FINALITY-OPEN" "Für die nachträgliche Genehmigung des Betreuers fehlt der Nachweis der Rechtskraft."
    approvalUnresolved errorGround,
  row "NOTARIAL-FORM-MISSING" "Die Erblasserin erklärte die Anfechtung wirksam gegenüber dem richtigen Adressaten. Die dafür erforderliche notarielle Form ist ausdrücklich nicht belegt."
    {usual with notarization.jointNotarialRecording := .no} errorGround,
  confirmationRow "SELF-CONFIRMATION" "Die Erblasserin bestätigt persönlich die bis dahin anfechtbare Verfügung." confirmation,
  confirmationRow "SUBSTITUTE-CONFIRMATION" "Ein für andere Geschäfte zuständiger Betreuer versucht, den anfechtbaren Vertrag anstelle der Erblasserin zu bestätigen."
    {confirmation with person := carer,capacity.person := carer},
  confirmationRow "CONFIRMATION-MEANING-OPEN" "Die erklärte Billigung lässt offen, ob die Erblasserin die konkret anfechtbare Verfügung bestätigen wollte."
    {confirmation with consciouslyConfirmsThisSpecificDisposition := .unknown}]

end Examples

def package : Package := ⟨"inheritance-contract-challenge",
  "Anfechtungsgrund, Erklärung und Bestätigung des Erbvertrags nach §§ 2281, 2282 und 2284 BGB",Examples.cases⟩

end GermanLegalLean.BGB.InheritanceContractChallenge
