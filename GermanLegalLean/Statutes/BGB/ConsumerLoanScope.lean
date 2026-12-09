import GermanLegalLean.Statutes.BGB.ConsumerContractScope
import GermanLegalLean.Statutes.BGB.LoanObligations

namespace GermanLegalLean.BGB.ConsumerLoanScope

open AvoidanceGrounds (Moment Observation)
open ConsumerContractScope (RoleEvidence)
open LoanObligations (LoanRef)
open PerformanceBreach (Record)

abbrev chapterSource := "bgb.491.1.1.consumer-loan-chapter-subject-to-exceptions"
abbrev classesSource := "bgb.491.1.2.general-and-immovable-families"
abbrev generalSource := "bgb.491.2.1.professional-lender-and-consumer-borrower"
abbrev pledgeSource := "bgb.491.2.2.1.recourse-only-to-delivered-pledge"
abbrev employerSource := "bgb.491.2.2.2.preferential-ancillary-employment-loan"
abbrev publicSource := "bgb.491.2.2.3.statutory-preferential-public-interest-loan"
abbrev landExcludedSource := "bgb.491.2.2.4.land-connection-or-equity-release"
abbrev immovableSource := "bgb.491.3.1.paid-loan-for-land-related-purpose-or-security"
abbrev securedSource := "bgb.491.3.1.1.ground-lien-or-real-charge"
abbrev purposeSource := "bgb.491.3.1.2.acquire-or-preserve-land-related-title"
abbrev immovableEmployerSource := "bgb.491.3.2.preferential-ancillary-employment-loan-excluded"
abbrev immovablePublicSource := "bgb.491.3.3.public-interest-immovable-only-retained-provisions"
abbrev equitySource := "bgb.491.3.4.equity-release-excluded"
abbrev equityConsiderationSource := "bgb.491.3.4.1.release-payments-and-limited-return"
abbrev afterDeathSource := "bgb.491.3.4.2.repayment-only-after-death-or-qualifying-breach"
abbrev courtSource := "bgb.491.4.qualifying-judicial-record-excludes-enumerated-provisions"
abbrev reschedulingSource := "bgb.491.5.qualifying-repayment-agreements-exclude-enumerated-provisions"

private def fact (src label : String) (evidence : Evidence) : Guard := .fact label evidence [src]

private def asOpenIfUnestablished (evidence : Evidence) : Evidence :=
  if evidence == .no then .unknown else evidence

inductive Stage where
  | proposed | concluded | unknown | disputed
  deriving Repr

/-- `atTime` ist bei einem Vorvertrag die relevante aktuelle Gestaltung, bei einem
    geschlossenen Vertrag sein rechtlich festgestellter Abschluss. -/
structure Context where
  reference : LoanRef
  atTime : Moment
  asOf : Moment
  stage : Stage
  lenderRole : RoleEvidence := .given .unknown
  borrowerRole : RoleEvidence := .given .unknown
  isMoneyLoan : Evidence := .unknown
  relevantTimeEstablished : Evidence := .unknown
  otherTemporalApplicability : Evidence := .unknown
  deriving Repr

def Context.subject (c : Context) : String :=
  s!"Darlehen {c.reference.loan}, Darlehensgeber {c.reference.lender}, Darlehensnehmer {c.reference.borrower}"

def Context.timeMark (c : Context) : Option Tick := c.atTime.tick?

def Context.evaluationMark (c : Context) : Option Tick := c.asOf.tick?

private def Context.knownTime (c : Context) (label : String) (test : Moment → Bool) : Guard :=
  if c.relevantTimeEstablished == .yes then .check label (test c.atTime)
  else fact chapterSource
    "Rechtlich einschlägiger Zeitpunkt der Gestaltung oder des tatsächlichen Vertragsschlusses"
    (asOpenIfUnestablished c.relevantTimeEstablished)

def Context.reached (c : Context) : Guard := .all [
  c.knownTime s!"Darlehensbezug am {c.atTime.display} liegt bis zur Auswertung am {c.asOf.display} vor"
    (·.noLaterThan c.asOf),
  fact chapterSource "Vertragsstadium ist festgestellt" (match c.stage with
    | .proposed | .concluded => .yes | .unknown => .unknown | .disputed => .disputed)]

def reformCutoff : Moment := ⟨date("2026-11-20"), 0⟩

def Context.modernDate (c : Context) : Guard := .all [c.reached,
  c.knownTime "Relevanter Darlehensbezug ab 20. November 2026 nach Art. 229 § 71 EGBGB"
    reformCutoff.noLaterThan,
  fact chapterSource "Der gepinnte Stand ist auch im Übrigen für die konkrete Frage zeitlich anwendbar"
    c.otherTemporalApplicability]

def Context.formed (c : Context) : Guard := .all [c.reached,
  fact chapterSource "Die Parteien haben den bezeichneten Vertrag geschlossen" (match c.stage with
    | .concluded => .yes | .proposed => .no | .unknown => .unknown | .disputed => .disputed)]

def Context.moneyTransaction (c : Context) : Guard := .all [c.modernDate,
  .check "Vertrag und zwei verschiedene Darlehensparteien sind bezeichnet"
    (!c.reference.loan.isEmpty && !c.reference.lender.isEmpty && !c.reference.borrower.isEmpty &&
      c.reference.lender != c.reference.borrower),
  fact generalSource "Der bezeichnete Abschluss oder Entwurf betrifft rechtlich ein Gelddarlehen"
    c.isMoneyLoan]

def Context.roles (c : Context) : Guard :=
  match c.timeMark, c.evaluationMark with
  | some t, some asOf => .all [
      c.borrowerRole.guard c.reference.borrower c.reference.loan t asOf true,
      c.lenderRole.guard c.reference.lender c.reference.loan t asOf false]
  | _, _ => fact generalSource "Rollen und Geschäft sind an einem unterstützten Zeitbezug feststellbar" .unknown

def Context.basis (c : Context) : Guard := .all [c.moneyTransaction, c.roles]

def Context.sameLoan (c : Context) (other : LoanRef) (src label : String) (k : Guard) : Guard :=
  if c.reference == other then k
  else fact src (label ++ " betrifft ein anderes Darlehen oder andere Beteiligte") .unknown

inductive Assessment (α : Type) where
  | recorded (details : α)
  | absent (completeForThisIssue : Evidence)
  | unknown | disputed
  deriving Repr

def Assessment.guard (a : Assessment α) (src label : String) (k : α → Guard) : Guard :=
  match a with
  | .recorded value => k value
  | .absent e => fact src label (match e with | .yes => .no | .disputed => .disputed | _ => .unknown)
  | .unknown => fact src label .unknown
  | .disputed => fact src (label ++ " ist widersprüchlich belegt") .disputed

structure DeliveredPledge where
  reference : LoanRef
  thing : String
  deliveredToLender : Evidence := .unknown
  givenAsPledge : Evidence := .unknown
  recourseLimitedToThisThing : Evidence := .unknown
  deriving Repr

def DeliveredPledge.guard (p : DeliveredPledge) (c : Context) : Guard :=
  let src := pledgeSource
  c.sameLoan p.reference src "Pfandabrede" (.all [
    .check "Die zum Pfand gegebene Sache ist bezeichnet" (!p.thing.isEmpty),
    fact src "Die konkrete Sache ist dem Darlehensgeber tatsächlich übergeben" p.deliveredToLender,
    fact src "Die Sache ist dem Darlehensgeber als Pfand übergeben" p.givenAsPledge,
    fact src "Die Haftung des Darlehensnehmers beschränkt sich auf diese Sache" p.recourseLimitedToThisThing])

inductive RateKind where
  | effectiveAnnual | nominal
  deriving BEq, Repr

/-- Die berechneten Sätze bleiben bezeugte Eingaben. Die einheitliche Skala ist
    ein Millionstel Prozentpunkt. Marktgruppe und Berechenbarkeit bleiben getrennt. -/
structure RateComparison where
  reference : LoanRef
  atTime : Moment
  kind : RateKind
  contractRate : Int
  marketRate : Int
  legallyDetermined : Evidence := .unknown
  comparableMarketAtThisTime : Evidence := .unknown
  deriving Repr

def RateComparison.guard (r : RateComparison) (c : Context) (kind : RateKind) (src : String) : Guard :=
  c.sameLoan r.reference src "Zinsvergleich" (
    if !(r.atTime.noLaterThan c.atTime && c.atTime.noLaterThan r.atTime) || !(r.kind == kind) then
      fact src "Rechtlich einschlägiger Zinsvergleich zum Zeitpunkt dieses Geschäfts in der richtigen Zinsart" .unknown
    else
      let verified := Guard.all [
        fact src "Rechtlich festgestellte Vertrags- und Marktsätze in einheitlicher Skala"
          (asOpenIfUnestablished r.legallyDetermined),
        fact src "Derselbe rechtlich vergleichbare Markt am maßgeblichen Zeitpunkt"
          (asOpenIfUnestablished r.comparableMarketAtThisTime)]
      if verified.established then .all [verified,
        if kind == .effectiveAnnual then
          .check s!"Effektiver Jahreszins nach § 16 PAngV {r.contractRate} ist strikt niedriger als der Marktzins {r.marketRate}"
            (r.contractRate < r.marketRate)
        else
          .check s!"Vereinbarter Sollzinssatz {r.contractRate} liegt höchstens beim Marktsollzins {r.marketRate}"
            (r.contractRate ≤ r.marketRate)]
      else verified)

structure EmployerLoan where
  reference : LoanRef
  employment : String
  lenderIsEmployerOfBorrower : Evidence := .unknown
  ancillaryToThisEmployment : Evidence := .unknown
  notOfferedToOtherPersons : Evidence := .unknown
  rates : Option RateComparison := none
  deriving Repr

def EmployerLoan.guard (e : EmployerLoan) (c : Context) : Guard :=
  let src := employerSource
  c.sameLoan e.reference src "Arbeitgeberdarlehen" (.all [
    .check "Das Arbeitsverhältnis ist bezeichnet" (!e.employment.isEmpty),
    fact src "Die konkreten Parteien sind Arbeitgeber und Arbeitnehmer des Arbeitsvertrags" e.lenderIsEmployerOfBorrower,
    fact src "Das Darlehen ist Nebenleistung zu genau diesem Arbeitsvertrag" e.ancillaryToThisEmployment,
    fact src "Das Darlehen wird anderen Personen nicht angeboten" e.notOfferedToOtherPersons,
    match e.rates with
    | some comparison => comparison.guard c .effectiveAnnual src
    | none => fact src "Vergleichbarer effektiver Jahreszins nach § 16 PAngV" .unknown])

structure PublicLoan where
  reference : LoanRef
  program : String
  group : String
  statutoryFoundation : Evidence := .unknown
  servesPublicInterest : Evidence := .unknown
  onlyLimitedGroup : Evidence := .unknown
  borrowerBenefitsBeyondRate : Evidence := .unknown
  rates : Option RateComparison := none
  deriving Repr

def PublicLoan.guard (p : PublicLoan) (c : Context) : Guard :=
  let src := publicSource
  c.sameLoan p.reference src "Öffentliches Förderdarlehen" (.all [
    .check "Förderprogramm und begrenzter Personenkreis sind bezeichnet" (!p.program.isEmpty && !p.group.isEmpty),
    fact src "Gesetzliche Grundlage dieses Darlehensprogramms ist belegt" p.statutoryFoundation,
    fact src "Konkret geprüftes Programm beruht auf öffentlichem Interesse" p.servesPublicInterest,
    fact src "Es werden nur Verträge mit einem begrenzten Personenkreis geschlossen" p.onlyLimitedGroup,
    fact src "Die konkreten Vertragsbedingungen sind für diesen Darlehensnehmer günstiger als marktüblich"
      p.borrowerBenefitsBeyondRate,
    match p.rates with
    | some comparison => comparison.guard c .nominal src
    | none => fact src "Vergleichbarer marktüblicher Sollzinssatz" .unknown])

inductive SecurityKind where
  | groundLien | realCharge | other | unknown | disputed
  deriving Repr

structure Security where
  reference : LoanRef
  asset : String
  kind : SecurityKind
  securesThisLoan : Evidence := .unknown
  deriving Repr

def Security.guard (s : Security) (c : Context) : Guard :=
  let src := securedSource
  c.sameLoan s.reference src "Sicherungsrecht" (.all [
    .check "Gegenstand des Sicherungsrechts ist bezeichnet" (!s.asset.isEmpty),
    fact src "Das bezeichnete Recht besichert genau dieses Darlehen" s.securesThisLoan,
    fact src "Grundpfandrecht oder Reallast" (match s.kind with
      | .groundLien | .realCharge => .yes | .other => .no | .unknown => .unknown | .disputed => .disputed)])

inductive LandTitle where
  | parcelOwnership | existingBuildingOwnership | futureBuildingOwnership | equivalentLandRight
  | other | unknown | disputed
  deriving Repr

inductive PurposeKind where
  | acquire | preserve | other | unknown | disputed
  deriving Repr

structure LandPurpose where
  reference : LoanRef
  asset : String
  title : LandTitle
  action : PurposeKind
  thisLoanIsDesignatedForThePurpose : Evidence := .unknown
  deriving Repr

def LandPurpose.guard (p : LandPurpose) (c : Context) : Guard :=
  let src := purposeSource
  c.sameLoan p.reference src "Darlehenszweck" (.all [
    .check "Gegenstand des Darlehenszwecks ist bezeichnet" (!p.asset.isEmpty),
    fact src "Dieser Darlehensvertrag ist für den bezeichneten Zweck bestimmt"
      p.thisLoanIsDesignatedForThePurpose,
    fact src "Erwerb oder Erhaltung eines Rechts" (match p.action with
      | .acquire | .preserve => .yes | .other => .no | .unknown => .unknown | .disputed => .disputed),
    fact src "Eigentum an Grundstück, bestehendem oder zu errichtendem Gebäude oder grundstücksgleiches Recht"
      (match p.title with
        | .parcelOwnership | .existingBuildingOwnership | .futureBuildingOwnership | .equivalentLandRight => .yes
        | .other => .no | .unknown => .unknown | .disputed => .disputed)])

inductive Disbursement where
  | lumpSum | periodic | otherCreditDisbursement (qualifies : Evidence)
  | noCreditDisbursement | unknown | disputed
  deriving Repr

inductive EquityReturn where
  | onlyFutureResidentialSaleProceeds (property : String) (legallyLimited : Evidence)
  | onlyResidentialPropertyRight (property : String) (legallyLimited : Evidence)
  | beyondTheseAssets | unknown | disputed
  deriving Repr

structure EquityRelease where
  reference : LoanRef
  payout : Disbursement
  exchange : EquityReturn
  repaymentOnlyAfterDeathApartFromBreach : Evidence := .unknown
  allEarlierRecoveryRequiresBreachWithCancellationRight : Evidence := .unknown
  deriving Repr

def EquityRelease.exchangeGuard (r : EquityRelease) (c : Context) : Guard :=
  let src := equityConsiderationSource
  c.sameLoan r.reference src "Immobilienverzehrvertrag" (.all [
    fact src "Kreditgeber zahlt pauschal, regelmäßig oder in einer anderen Form aus" (match r.payout with
      | .lumpSum | .periodic => .yes | .otherCreditDisbursement e => e
      | .noCreditDisbursement => .no | .unknown => .unknown | .disputed => .disputed),
    match r.exchange with
    | .onlyFutureResidentialSaleProceeds property e => .all [
        .check "Wohnimmobilie für den späteren Erlös ist bezeichnet" (!property.isEmpty),
        fact src "Gegenleistung ist ausschließlich ein Betrag aus dem künftigen Verkaufserlös dieser Wohnimmobilie" e]
    | .onlyResidentialPropertyRight property e => .all [
        .check "Wohnimmobilie für das erworbene Recht ist bezeichnet" (!property.isEmpty),
        fact src "Gegenleistung besteht ausschließlich im Recht an dieser Wohnimmobilie" e]
    | .beyondTheseAssets => fact src "Gegenleistung bleibt auf die gesetzlich bezeichnete Wohnimmobilie beschränkt" .no
    | .unknown => fact src "Gegenleistung aus der bezeichneten Wohnimmobilie" .unknown
    | .disputed => fact src "Gegenleistung aus der bezeichneten Wohnimmobilie" .disputed])

def EquityRelease.repaymentGuard (r : EquityRelease) (c : Context) : Guard :=
  let src := afterDeathSource
  c.sameLoan r.reference src "Regelung zur Rückzahlung beim Immobilienverzehr" (.all [
    fact src "Rückzahlung ist grundsätzlich erst nach dem Tod des Verbrauchers geschuldet"
      r.repaymentOnlyAfterDeathApartFromBreach,
    fact src "Jeder frühere Rückzahlungsfall setzt einen zum Kündigen berechtigenden Vertragsverstoß voraus"
      r.allEarlierRecoveryRequiresBreachWithCancellationRight])

def EquityRelease.guard (r : EquityRelease) (c : Context) : Guard :=
  .all [r.exchangeGuard c, r.repaymentGuard c]

inductive CourtInstrument where
  | recordedProtocol (properUnderZpo : Evidence) (incorporatesThisLoan : Evidence)
  | settlementOrder (establishesConclusionAndContent : Evidence) (thisSettlementBetweenTheseParties : Evidence)
  | other | unknown | disputed
  deriving Repr

structure CourtFile where
  reference : LoanRef
  document : String
  issued : Observation
  instrument : CourtInstrument
  includesNominalInterest : Evidence := .unknown
  includesCostsChargedAtConclusion : Evidence := .unknown
  includesAdjustmentConditions : Evidence := .unknown
  deriving Repr

def CourtFile.guard (d : CourtFile) (c : Context) : Guard :=
  let src := courtSource
  c.sameLoan d.reference src "Gerichtsakte" (.all [
    .check "Gerichtliches Dokument ist bezeichnet" (!d.document.isEmpty),
    d.issued.seen c.asOf "Gerichtliches Protokoll oder Vergleichsbeschluss" [src],
    (match d.issued.when? with
      | some issued => .check "Dokument wurde mit oder nach dem zugeordneten Vertragsschluss aufgenommen"
          (c.atTime.noLaterThan issued)
      | none => fact src "Chronologie des zugeordneten Abschlusses und des gerichtlichen Dokuments" .unknown),
    match d.instrument with
    | .recordedProtocol proper records => .all [
        fact src "Protokoll ist nach der Zivilprozessordnung errichtet" proper,
        fact src "Gerade dieses Darlehen ist im Protokoll festgehalten" records]
    | .settlementOrder determines parties => .all [
        fact src "Beschluss stellt Zustandekommen und Inhalt des Vergleichs fest" determines,
        fact src "Die konkreten Parteien haben diesen Vergleich geschlossen und er erfasst das Darlehen" parties]
    | .other => fact src "Dokument ist das gesetzlich erforderliche Protokoll oder der Vergleichsbeschluss" .no
    | .unknown => fact src "Rechtsart des gerichtlichen Dokuments" .unknown
    | .disputed => fact src "Rechtsart des gerichtlichen Dokuments" .disputed,
    fact src "Dasselbe Dokument enthält den Sollzinssatz" d.includesNominalInterest,
    fact src "Dasselbe Dokument enthält die bei Abschluss in Rechnung gestellten Kosten" d.includesCostsChargedAtConclusion,
    fact src "Dasselbe Dokument enthält die Voraussetzungen für eine Anpassung von Satz oder Kosten"
      d.includesAdjustmentConditions])

inductive ReschedulingKind where
  | supplement | replace | neither | unknown | disputed
  deriving Repr

structure Rescheduling where
  reference : LoanRef
  original : LoanRef
  originalConcluded : Observation
  paymentDefault : Observation
  repaymentAgreements : List String
  kind : ReschedulingKind
  changesThisOriginalLoan : Evidence := .unknown
  lenderEntitledToTerminateBecauseOfThisDefault : Evidence := .unknown
  expectedToAvoidThisDefaultProceeding : Evidence := .unknown
  borrowerNoWorseThanOriginal : Evidence := .unknown
  deriving Repr

def Rescheduling.guard (r : Rescheduling) (c : Context) : Guard :=
  let src := reschedulingSource
  c.sameLoan r.reference src "Rückzahlungsvereinbarungen" (.all [
    .check "Ursprungsvertrag ist vom neuen Vertrag verschieden und betrifft denselben Schuldner und dessen Darlehensgläubiger"
      (!r.original.loan.isEmpty && r.original.loan != c.reference.loan &&
        r.original.lender == c.reference.lender && r.original.borrower == c.reference.borrower),
    .check "Mindestens eine konkrete Rückzahlungsvereinbarung ist bezeichnet"
      (!r.repaymentAgreements.isEmpty && r.repaymentAgreements.all (!·.isEmpty)),
    r.originalConcluded.seen c.atTime "Ursprünglicher Darlehensvertrag" [src],
    r.paymentDefault.seen c.atTime "Zahlungsverzug aus dem Ursprungsvertrag" [src],
    (match r.originalConcluded.when?, r.paymentDefault.when? with
      | some start, some defaultAt => .check "Ursprungsvertrag bestand im Zeitpunkt des konkret bezeichneten Verzugs"
          (start.noLaterThan defaultAt)
      | _, _ => fact src "Chronologie des Ursprungsdarlehens und des Verzugs" .unknown),
    fact src "Vereinbarung ergänzt oder ersetzt den bezeichneten Ursprungsvertrag" (match r.kind with
      | .supplement | .replace => .yes | .neither => .no | .unknown => .unknown | .disputed => .disputed),
    fact src "Vereinbarungen sind genau dem bezeichneten Ursprungsvertrag zugeordnet" r.changesThisOriginalLoan,
    fact src "Gerade dieser Zahlungsverzug berechtigt den Darlehensgeber gegenüber diesem Schuldner zur Kündigung"
      r.lenderEntitledToTerminateBecauseOfThisDefault,
    fact src "Durch diese Rückzahlungsvereinbarungen wird voraussichtlich das auf diesem Verzug beruhende Gerichtsverfahren vermieden"
      r.expectedToAvoidThisDefaultProceeding,
    fact src "Der Darlehensnehmer wird gegenüber genau dem Ursprungsvertrag nicht schlechter gestellt"
      r.borrowerNoWorseThanOriginal])

structure Facts where
  context : Context
  paid : Evidence := .unknown
  pledge : Assessment DeliveredPledge := .unknown
  employer : Assessment EmployerLoan := .unknown
  publicInterest : Assessment PublicLoan := .unknown
  security : Assessment Security := .unknown
  landPurpose : Assessment LandPurpose := .unknown
  equity : Assessment EquityRelease := .unknown
  court : Record CourtFile := {}
  repaymentAdjustments : Assessment Rescheduling := .unknown
  deriving Repr

def Facts.hasPledge (f : Facts) : Guard :=
  f.pledge.guard pledgeSource "Auf ein übergebenes Pfandstück begrenzte Haftung" (·.guard f.context)

def Facts.hasEmployer (f : Facts) : Guard :=
  f.employer.guard employerSource "Gesetzlich begünstigtes Arbeitgeberdarlehen" (·.guard f.context)

def Facts.hasPublicInterest (f : Facts) : Guard :=
  f.publicInterest.guard publicSource "Gesetzlich begünstigtes öffentliches Förderdarlehen" (·.guard f.context)

def Facts.hasSecurity (f : Facts) : Guard :=
  f.security.guard securedSource "Besicherung durch Reallast oder Grundpfandrecht" (·.guard f.context)

def Facts.hasLandPurpose (f : Facts) : Guard :=
  f.landPurpose.guard purposeSource "Zweck des Rechtserwerbs oder der Rechtserhaltung nach Absatz 3 Satz 1 Nummer 2"
    (·.guard f.context)

def Facts.hasEquityRelease (f : Facts) : Guard :=
  f.equity.guard equitySource "Immobilienverzehrkredit nach Absatz 3 Satz 4" (·.guard f.context)

def Facts.landConnection (f : Facts) : Guard := .any [f.hasSecurity, f.hasLandPurpose]

def Facts.excludedByLand (f : Facts) : Guard := .any [f.landConnection, f.hasEquityRelease]

def Facts.general (f : Facts) : Guard := .all [f.context.basis,
  .deny f.hasPledge, .deny f.hasEmployer, .deny f.hasPublicInterest, .deny f.excludedByLand]

def Facts.immovableBeforeExclusions (f : Facts) : Guard := .all [f.context.basis,
  fact immovableSource "Der Vertrag oder das konkret angebotene Darlehen ist entgeltlich" f.paid,
  f.landConnection]

def Facts.immovable (f : Facts) : Guard := .all [f.immovableBeforeExclusions, .deny f.hasEmployer,
  .deny f.hasEquityRelease]

def Facts.preferentialImmovable (f : Facts) : Guard := .all [f.immovable, f.hasPublicInterest]

def Facts.anyConsumerLoan (f : Facts) : Guard := .any [f.general, f.immovable]

def Facts.hasCourtRecord (f : Facts) : Guard := .all [
  f.context.formed,
  f.court.guard "Weiterer einschlägiger gerichtlicher Vorgang" [courtSource] (·.guard f.context)]

def Facts.hasRescheduling (f : Facts) : Guard := .all [f.general,
  f.repaymentAdjustments.guard reschedulingSource "Umschuldung mit den Voraussetzungen des § 491 Absatz 5" (·.guard f.context)]

inductive LinkedPart where
  | two | four | remaining
  deriving BEq, Repr

inductive InformationPart where
  | basic | draft | explanation | preferential | automated
  deriving BEq, Repr

inductive FormPart where
  | primary | checkboxes | content | copy | schedule | power | durableMedium | curing | index | unsolicited | apr
  deriving BEq, Repr

inductive WithdrawalPart where
  | preferential | remaining
  deriving BEq, Repr

/-- Die Auswahl benennt nur die durch § 491 überprüften Geltungsgrenzen.
    Die materielle Regel des jeweiligen Zielparagraphen wird getrennt ausgewertet. -/
inductive Provision where
  | linked358 (part : LinkedPart) | linked359
  | info (part : InformationPart) | form (part : FormPart)
  | bgb492a | bgb492b | bgb493 (paraSeven : Bool) | bgb494 | withdrawal (part : WithdrawalPart)
  | bgb496 | bgb497a | bgb504 | bgb505aToE | bgb511
  | egbgb247SixOne (number : Fin 24) | egbgb247Eight (firstSentence : Bool)
  | egbgb247aTwo | egbgb247aThree
  deriving BEq, Repr

def Provision.label : Provision → String
  | .linked358 .two => "§ 358 Abs. 2" | .linked358 .four => "§ 358 Abs. 4"
  | .linked358 .remaining => "§ 358, übrige Absätze" | .linked359 => "§ 359"
  | .info .basic => "§ 491a Abs. 1" | .info .draft => "§ 491a Abs. 2"
  | .info .explanation => "§ 491a Abs. 3" | .info .preferential => "§ 491a Abs. 4"
  | .info .automated => "§ 491a Abs. 5"
  | .form .primary => "§ 492 Abs. 1" | .form .checkboxes => "§ 492 Abs. 1a"
  | .form .content => "§ 492 Abs. 2" | .form .copy => "§ 492 Abs. 3 S. 1"
  | .form .schedule => "§ 492 Abs. 3 S. 2" | .form .power => "§ 492 Abs. 4"
  | .form .durableMedium => "§ 492 Abs. 5" | .form .curing => "§ 492 Abs. 6"
  | .form .index => "§ 492 Abs. 7" | .form .unsolicited => "§ 492 Abs. 8"
  | .form .apr => "§ 492 Abs. 9" | .bgb492a => "§ 492a" | .bgb492b => "§ 492b"
  | .bgb493 true => "§ 493 Abs. 7" | .bgb493 false => "§ 493, übrige Absätze" | .bgb494 => "§ 494"
  | .withdrawal .preferential => "§ 495 Abs. 4" | .withdrawal .remaining => "§ 495, übrige Absätze"
  | .bgb496 => "§ 496" | .bgb497a => "§ 497a" | .bgb504 => "§ 504"
  | .bgb505aToE => "§§ 505a–505e" | .bgb511 => "§ 511"
  | .egbgb247SixOne n => s!"Art. 247 § 6 Abs. 1 S. 1 Nr. {n.val + 1} EGBGB"
  | .egbgb247Eight true => "Art. 247 § 8 S. 1 EGBGB" | .egbgb247Eight false => "Art. 247 § 8 S. 2 und 3 EGBGB"
  | .egbgb247aTwo => "Art. 247a § 2 EGBGB" | .egbgb247aThree => "Art. 247a § 3 EGBGB"

def Provision.retainedForPublicMortgage : Provision → Bool
  | .info .preferential | .withdrawal .preferential => true
  | _ => false

def Provision.excludedByCourt : Provision → Bool
  | .linked358 .two | .linked358 .four | .info _ | .form _ | .bgb492a | .bgb492b | .bgb493 _
  | .bgb494 | .withdrawal _ | .bgb497a | .bgb505aToE | .bgb511 => true
  | _ => false

def Provision.excludedByRescheduling : Provision → Bool
  | .linked358 _ | .linked359 | .info .explanation | .info .automated
  | .form .checkboxes | .form .schedule | .form .unsolicited | .bgb492a | .bgb492b | .bgb493 true
  | .withdrawal _ | .bgb496 | .bgb504 | .bgb505aToE | .bgb511
  | .egbgb247Eight true | .egbgb247aTwo | .egbgb247aThree => true
  | .egbgb247SixOne number =>
    let n := number.val + 1
    n == 11 || n == 12 || 14 ≤ n
  | _ => false

def Facts.withinScope (f : Facts) (p : Provision) : Guard := .all [f.anyConsumerLoan,
  (if p.retainedForPublicMortgage then .top else .deny f.preferentialImmovable),
  (if p.excludedByCourt then .deny f.hasCourtRecord else .top),
  (if p.excludedByRescheduling then .deny f.hasRescheduling else .top)]

private def branch (id : String) (sources : List String) (f : Facts) (outcome : String)
    (guard : Guard) (whenEffective : Option Tick := none) : Branch String :=
  ⟨"consumer-loan-scope-" ++ id, sources, f.context.subject, outcome, guard,
    if guard.established then whenEffective else none⟩

def generalRule (f : Facts) : Branch String :=
  branch "general" [generalSource, classesSource] f "Das Darlehen ist ein Allgemein-Verbraucherdarlehen." f.general f.context.timeMark

def immovableRule (f : Facts) : Branch String :=
  branch "immovable" [immovableSource, classesSource] f "Das Darlehen ist ein Immobiliar-Verbraucherdarlehen." f.immovable f.context.timeMark

def securedImmovableRule (f : Facts) : Branch String :=
  branch "land-security" [immovableSource, securedSource] f
    "Die Einordnung als Immobiliar-Verbraucherdarlehen folgt hier aus der konkreten Besicherung."
    (.all [f.immovable, f.hasSecurity]) f.context.timeMark

def purposeImmovableRule (f : Facts) : Branch String :=
  branch "land-purpose" [immovableSource, purposeSource] f
    "Die Einordnung als Immobiliar-Verbraucherdarlehen folgt hier aus der konkreten Zweckbestimmung."
    (.all [f.immovable, f.hasLandPurpose]) f.context.timeMark

def pledgeExclusionRule (f : Facts) : Branch String :=
  branch "pledge-exception" [pledgeSource] f "Die auf das übergebene Pfand begrenzte Haftung schließt die allgemeine Verbraucherdarlehenskategorie aus."
    (.all [f.context.basis, f.hasPledge]) f.context.timeMark

def employmentExclusionRule (f : Facts) (mortgage : Bool) : Branch String :=
  let src := if mortgage then [immovableEmployerSource, employerSource] else [employerSource]
  let category := if mortgage then "die Immobiliar-Verbraucherdarlehenskategorie" else "die allgemeine Verbraucherdarlehenskategorie"
  branch (if mortgage then "employment-exception-mortgage" else "employment-exception") src f
    ("Das begünstigte Arbeitgeberdarlehen ist aus dem Tatbestand für " ++ category ++ " ausgenommen.")
    (.all [if mortgage then f.immovableBeforeExclusions else f.context.basis, f.hasEmployer]) f.context.timeMark

def publicGeneralExclusionRule (f : Facts) : Branch String :=
  branch "public-interest-general-exception" [publicSource] f
    "Das begünstigte öffentliche Förderdarlehen fällt außerhalb der allgemeinen Verbraucherdarlehenskategorie."
    (.all [f.context.basis, f.hasPublicInterest]) f.context.timeMark

def landGeneralExclusionRule (f : Facts) : Branch String :=
  branch "land-general-exception" [landExcludedSource] f
    "Die bezeichnete Grundstücksverbindung oder der Immobilienverzehr schließt die allgemeine Darlehenskategorie aus."
    (.all [f.context.basis, f.excludedByLand]) f.context.timeMark

def equityExclusionRule (f : Facts) : Branch String :=
  branch "equity-release" [equitySource, equityConsiderationSource, afterDeathSource] f
    "Der Immobilienverzehrkredit ist von der Immobilienkategorie ausgenommen. § 491 Abs. 2 Satz 2 Nr. 4 nimmt ihn auch von der allgemeinen Kategorie aus."
    (.all [f.context.basis, f.hasEquityRelease]) f.context.timeMark

def scopeRule (f : Facts) (p : Provision) : Branch String :=
  let src := [chapterSource] ++ (if p.retainedForPublicMortgage then [immovablePublicSource] else [])
  branch ("within-" ++ p.label) src f
    (s!"{p.label} liegt für dieses Darlehen innerhalb des in § 491 geprüften Anwendungsbereichs.") (f.withinScope p) f.context.timeMark

def publicMortgageRule (f : Facts) : Branch String :=
  branch "retained-provisions" [immovablePublicSource] f
    "Das begünstigte Immobiliar-Verbraucherdarlehen fällt in den Sonderumfang mit § 491a Abs. 4 und § 495 Abs. 4. Weitere Ausnahmen sind gesondert prüfbar."
    f.preferentialImmovable f.context.timeMark

def judicialExclusionRule (f : Facts) (p : Provision) : Branch String :=
  branch ("judicial-exception-" ++ p.label) [courtSource] f
    (s!"{p.label} ist wegen qualifizierter gerichtlicher Dokumentation nach § 491 Abs. 4 ausgenommen.")
    (.all [f.context.moneyTransaction, .check "Die Norm ist in § 491 Abs. 4 genannt" p.excludedByCourt,
      f.hasCourtRecord])
    (f.court.selected.bind fun record => record.issued.when?.bind Moment.tick?)

def restructuringExclusionRule (f : Facts) (p : Provision) : Branch String :=
  branch ("restructuring-exception-" ++ p.label) [reschedulingSource] f
    (s!"{p.label} ist aufgrund der bezeichneten Rückzahlungsvereinbarungen nach § 491 Abs. 5 ausgenommen.")
    (.all [.check "Die Norm ist in § 491 Abs. 5 genannt" p.excludedByRescheduling, f.hasRescheduling]) f.context.timeMark

structure EarlierCredit where
  reference : LoanRef
  legallyWithinArticle22971 : Evidence := .unknown
  deriving Repr

def previousScopeRule (f : Facts) (b : EarlierCredit) : Branch String :=
  let c := f.context
  branch "previous-version" [chapterSource] f
    "Die bisherige Fassung bleibt für diese Altverbindung nach Art. 229 § 71 Abs. 1 EGBGB grundsätzlich maßgeblich. Eine einschlägige Ausnahme nach Abs. 2 wird gesondert geprüft."
    (c.sameLoan b.reference chapterSource "Übergangsbeleg" (.all [c.formed,
      c.knownTime "Altverhältnis bestand vor dem 20. November 2026" (fun t => !reformCutoff.noLaterThan t),
      fact chapterSource "Rechtliche Einordnung des bezeichneten Altverhältnisses nach Art. 229 § 71 Abs. 1"
        b.legallyWithinArticle22971])) c.timeMark

private theorem truthAndRefutationDisjoint (g : Guard) : ¬ (g.Holds true ∧ g.Holds false) := by
  induction g with
  | atom p => cases h : p.evidence <;> simp [Guard.Holds, h]
  | constant value => cases value <;> simp [Guard.Holds]
  | neg g ih =>
    intro both
    exact ih ⟨both.2, both.1⟩
  | conj left right hl hr =>
    intro both
    change (left.Holds true ∧ right.Holds true) ∧ (left.Holds false ∨ right.Holds false) at both
    exact both.2.elim (fun h => hl ⟨both.1.1, h⟩) (fun h => hr ⟨both.1.2, h⟩)
  | disj left right hl hr =>
    intro both
    change (left.Holds true ∨ right.Holds true) ∧ (left.Holds false ∧ right.Holds false) at both
    exact both.1.elim (fun h => hl ⟨h, both.2.1⟩) (fun h => hr ⟨h, both.2.2⟩)

theorem generalAndImmovableConclusionsCannotBothBeSupported (f : Facts) :
    ¬ ((generalRule f).supported = true ∧ (immovableRule f).supported = true) := by
  rintro ⟨general, immovable⟩
  have generalEvidence : f.general.Holds true := (Branch.supported_iff (generalRule f)).mp general
  have immovableEvidence : f.immovable.Holds true := (Branch.supported_iff (immovableRule f)).mp immovable
  have notLand : f.excludedByLand.Holds false := generalEvidence.2.2.2.2
  have land : f.landConnection.Holds true := immovableEvidence.1.2.2
  exact truthAndRefutationDisjoint f.excludedByLand ⟨Or.inl land, notLand⟩

private def dated (year : Std.Time.Year.Offset) (month : Std.Time.Month.Ordinal)
    (day : Std.Time.Day.Ordinal) : Moment := ⟨Std.Time.PlainDate.ofYearMonthDayClip year month day, 0⟩

private def concluded := dated 2026 11 20
private def evaluation := dated 2027 1 4
private def ref : LoanRef := ⟨"Bezeichnetes Darlehen Nr. 14", "Kreditgeberin K", "Kreditnehmerin N"⟩
private def context : Context := ⟨ref, concluded, evaluation, .concluded, .given .yes, .given .yes, .yes, .yes, .yes⟩
private def ordinary : Facts := ⟨context, .no, .absent .yes, .absent .yes, .absent .yes, .absent .yes,
  .absent .yes, .absent .yes, ⟨none, .yes⟩, .absent .yes⟩
private def proposal : Facts := { ordinary with context := { context with stage := .proposed } }
private def pledged : DeliveredPledge := ⟨ref, "Zur Pfandleiherin gebrachte Sache G", .yes, .yes, .yes⟩
private def withPledge : Facts := { ordinary with pledge := .recorded pledged }
private def lowerApr : RateComparison := ⟨ref, concluded, .effectiveAnnual, 2300000, 3200000, .yes, .yes⟩
private def ancillary : EmployerLoan := ⟨ref, "Bestehendes Arbeitsverhältnis", .yes, .yes, .yes, some lowerApr⟩
private def employerLoan : Facts := { ordinary with employer := .recorded ancillary }
private def atSameApr : Facts := { ordinary with employer := .recorded { ancillary with
  rates := some { lowerApr with contractRate := lowerApr.marketRate } } }
private def uncertainApr : Facts := { ordinary with employer := .recorded { ancillary with
  rates := some { lowerApr with contractRate := 8500000, comparableMarketAtThisTime := .no } } }
private def wrongRateKind : Facts := { ordinary with employer := .recorded { ancillary with
  rates := some { lowerApr with kind := .nominal } } }
private def sameNominal : RateComparison := ⟨ref, concluded, .nominal, 3010000, 3010000, .yes, .yes⟩
private def statutoryProgram : PublicLoan := ⟨ref, "Gesetzliches Förderprogramm F", "Zugeordnete kleine Gruppe P",
  .yes, .yes, .yes, .yes, some sameNominal⟩
private def publicLoan : Facts := { ordinary with publicInterest := .recorded statutoryProgram }
private def realCharge : Security := ⟨ref, "Reallast am Grundstück R", .realCharge, .yes⟩
private def mortgageLoan : Facts := { ordinary with paid := .yes, security := .recorded realCharge }
private def relatedPurpose : LandPurpose := ⟨ref, "Erbbaurecht E", .equivalentLandRight, .preserve, .yes⟩
private def propertyPurpose : Facts := { ordinary with paid := .yes, landPurpose := .recorded relatedPurpose }
private def subsidizedMortgage : Facts := { mortgageLoan with publicInterest := .recorded statutoryProgram }
private def reverse : EquityRelease := ⟨ref, .periodic, .onlyFutureResidentialSaleProceeds "Wohnimmobilie W" .yes, .yes, .yes⟩
private def reverseMortgage : Facts := { mortgageLoan with equity := .recorded reverse }
private def courtRecord : CourtFile := ⟨ref, "Gerichtsprotokoll 13", .occurred (dated 2026 11 23),
  .recordedProtocol .yes .yes, .yes, .yes, .yes⟩
private def withCourt : Facts := { ordinary with court := ⟨some courtRecord, .yes⟩ }
private def courtOrder : CourtFile :=
  { courtRecord with document := "Vergleichsbeschluss 18", instrument := .settlementOrder .yes .yes }
private def withCourtOrder : Facts := { ordinary with court := ⟨some courtOrder, .yes⟩ }
private def rescheduling : Rescheduling := ⟨ref, { ref with loan := "Bezeichnetes Ursprungsdarlehen Nr. 12" },
  .occurred (dated 2025 9 10), .occurred (dated 2026 10 5), ["Zahlungsplan R1", "Zahlungsplan R2"],
  .replace, .yes, .yes, .yes, .yes⟩
private def renegotiated : Facts := { ordinary with repaymentAdjustments := .recorded rescheduling }
private def older : Facts := { ordinary with context := { context with atTime := dated 2026 11 19 } }
private def earlierCredit : EarlierCredit := ⟨ref, .yes⟩
private def isOpen (b : Branch String) : Bool := !b.supported && !(b.guard.established false)

set_option maxHeartbeats 3700000 in
set_option maxRecDepth 8192 in
theorem interestFreePersonalLoanAndTheApplicabilityDateAreIndependent :
    (generalRule ordinary).supported = true ∧
    (generalRule proposal).supported = true ∧
    proposal.context.formed.established false = true ∧
    (scopeRule proposal (.info .basic)).supported = true ∧
    (scopeRule { proposal with court := {} } (.info .basic)).supported = true ∧
    (immovableRule ordinary).guard.established false = true ∧
    (generalRule { ordinary with context := { context with borrowerRole := .given .no } }).guard.established false = true ∧
    isOpen (generalRule { ordinary with context := { context with lenderRole := .given .disputed } }) = true ∧
    (generalRule older).guard.established false = true ∧
    isOpen (generalRule { older with context := { older.context with relevantTimeEstablished := .unknown } }) = true ∧
    (previousScopeRule older earlierCredit).supported = true := by decide

set_option maxHeartbeats 6600000 in
set_option maxRecDepth 8192 in
theorem pledgeEmployerAndPublicAidAreNarrowAndIndependent :
    (pledgeExclusionRule withPledge).supported = true ∧
    (generalRule withPledge).guard.established false = true ∧
    (generalRule { ordinary with pledge := .recorded { pledged with deliveredToLender := .no } }).supported = true ∧
    (employmentExclusionRule employerLoan false).supported = true ∧
    (generalRule atSameApr).supported = true ∧
    isOpen (generalRule uncertainApr) = true ∧
    isOpen (generalRule wrongRateKind) = true ∧
    (publicGeneralExclusionRule publicLoan).supported = true ∧
    (generalRule publicLoan).guard.established false = true ∧
    (generalRule { ordinary with publicInterest := .recorded { statutoryProgram with onlyLimitedGroup := .no } }).supported = true := by decide

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
theorem propertyLinkRemainsSeparateFromPaymentAndTheEquityReleaseExclusion :
    (securedImmovableRule mortgageLoan).supported = true ∧
    (purposeImmovableRule propertyPurpose).supported = true ∧
    (landGeneralExclusionRule { propertyPurpose with paid := .no }).supported = true ∧
    (immovableRule { propertyPurpose with paid := .no }).guard.established false = true ∧
    (generalRule { propertyPurpose with paid := .no }).guard.established false = true ∧
    (employmentExclusionRule { mortgageLoan with employer := .recorded ancillary } true).supported = true ∧
    (equityExclusionRule reverseMortgage).supported = true ∧
    (immovableRule reverseMortgage).guard.established false = true ∧
    (immovableRule { reverseMortgage with equity := .recorded { reverse with
      allEarlierRecoveryRequiresBreachWithCancellationRight := .no } }).supported = true ∧
    isOpen (immovableRule { reverseMortgage with equity := .recorded { reverse with
      repaymentOnlyAfterDeathApartFromBreach := .unknown } }) = true := by decide

set_option maxHeartbeats 5300000 in
set_option maxRecDepth 8192 in
theorem limitedPublicCreditRetainsBothProvisionsAndCourtDoesNotReclassifyTheLoan :
    (publicMortgageRule subsidizedMortgage).supported = true ∧
    (scopeRule subsidizedMortgage (.info .preferential)).supported = true ∧
    (scopeRule subsidizedMortgage (.withdrawal .preferential)).supported = true ∧
    (scopeRule subsidizedMortgage (.info .basic)).guard.established false = true ∧
    (scopeRule subsidizedMortgage (.form .primary)).guard.established false = true ∧
    (generalRule withCourt).supported = true ∧
    (judicialExclusionRule withCourt (.linked358 .two)).supported = true ∧
    (judicialExclusionRule withCourtOrder (.form .primary)).supported = true ∧
    (scopeRule withCourt (.linked358 .remaining)).supported = true ∧
    (scopeRule withCourt (.linked359)).supported = true ∧
    (scopeRule withCourt (.info .draft)).guard.established false = true ∧
    isOpen (scopeRule { ordinary with court := ⟨some { courtRecord with
      includesAdjustmentConditions := .unknown }, .yes⟩ } (.form .primary)) = true := by decide

set_option maxHeartbeats 5500000 in
set_option maxRecDepth 8192 in
theorem reschedulingKeepsContractFormAndOnlyExemptsTheEnumeratedInformation :
    (restructuringExclusionRule renegotiated (.info .explanation)).supported = true ∧
    (restructuringExclusionRule renegotiated (.form .schedule)).supported = true ∧
    (restructuringExclusionRule renegotiated (.egbgb247SixOne 10)).supported = true ∧
    (restructuringExclusionRule renegotiated (.egbgb247SixOne 11)).supported = true ∧
    (scopeRule renegotiated (.egbgb247SixOne 12)).supported = true ∧
    (restructuringExclusionRule renegotiated (.egbgb247SixOne 13)).supported = true ∧
    (scopeRule renegotiated (.info .basic)).supported = true ∧
    (scopeRule renegotiated (.form .primary)).supported = true ∧
    (scopeRule renegotiated (.form .copy)).supported = true ∧
    (scopeRule renegotiated (.egbgb247Eight false)).supported = true ∧
    (scopeRule renegotiated (.egbgb247aThree)).guard.established false = true ∧
    (scopeRule { ordinary with repaymentAdjustments := .recorded { rescheduling with
      borrowerNoWorseThanOriginal := .no } } (.info .explanation)).supported = true ∧
    isOpen (scopeRule { ordinary with repaymentAdjustments := .recorded { rescheduling with
      lenderEntitledToTerminateBecauseOfThisDefault := .unknown } } (.info .explanation)) = true := by decide

private def demo (id description : String) (f : Facts) (findings : List (Branch String))
    (issues : List String := []) : PackageCase :=
  ⟨"VD-" ++ id, description, findings, f.context.evaluationMark, [], issues⟩

def package : Package := {
  id := "consumer-loan-scope"
  title := "Verbraucherdarlehen und gesetzliche Anwendungsgrenzen (§ 491 BGB)"
  cases := [
    demo "KURZES-ZINSFREIES-ALLGEMEINES-DARLEHEN" "Eine Unternehmerin vergibt privat genutzt und zinsfrei 100 Euro für zehn Tage. Die vier Ausnahmen für Allgemein-Verbraucherdarlehen sind geprüft."
      ordinary [generalRule ordinary, immovableRule ordinary, scopeRule ordinary (.info .basic)],
    demo "VORVERTRAGLICHES-ANGEBOT" "Das konkret vorgesehene Darlehen ist bezeichnet. Die Verbraucherrolle und die geschäftliche Kreditgeberrolle stehen auch in dieser Phase fest."
      proposal [generalRule proposal, scopeRule proposal (.info .basic)],
    let privateLender := { ordinary with context := { context with lenderRole := .given .no } }
    demo "DARLEHENSGEBER-NICHT-UNTERNEHMER" "Für dieses Geschäft ist die Unternehmereigenschaft der Darlehensgeberin ausdrücklich ausgeschlossen."
      privateLender [generalRule privateLender, immovableRule privateLender],
    let disputedLender := { ordinary with context := { context with lenderRole := .given .disputed } }
    demo "UNTERNEHMENSROLLE-WIDERSPRUECHLICH" "Geschäftliche und private Zuordnung der Darlehensgeberseite sind widersprüchlich belegt."
      disputedLender [generalRule disputedLender],
    demo "AUSSCHLIESSLICHE-HAFTUNG-AUS-UEBERGEBENEM-PFAND" "Die benannte Sache wurde tatsächlich als Pfand übergeben und begrenzt die Haftung des Darlehensnehmers vollständig."
      withPledge [pledgeExclusionRule withPledge, generalRule withPledge],
    let notDelivered := { ordinary with pledge := .recorded { pledged with deliveredToLender := .no } }
    demo "SACHE-NUR-VERSPROCHEN" "Die gekennzeichnete Sache ist nachweislich noch nicht zum Pfand übergeben worden."
      notDelivered [pledgeExclusionRule notDelivered, generalRule notDelivered],
    demo "ARBEITGEBERZINS-STRICT-NIEDRIGER" "Die Nebenleistung ist nur eigenen Arbeitnehmern vorbehalten. Der nach § 16 PAngV belegte Effektivzins ist strikt niedriger als der Vergleichszins."
      employerLoan [employmentExclusionRule employerLoan false, generalRule employerLoan],
    demo "ARBEITGEBERZINS-NUR-GLEICH-HOCH" "Die beiden rechtlich vergleichbaren effektiven Jahreszinssätze sind gleich hoch."
      atSameApr [employmentExclusionRule atSameApr false, generalRule atSameApr],
    demo "ARBEITGEBER-MARKTVERGLEICH-OFFEN" "Die vorgelegten Zinssätze gehören keinem für diese Kreditbedingungen brauchbaren Vergleichsmarkt an."
      uncertainApr [employmentExclusionRule uncertainApr false, generalRule uncertainApr],
    demo "OEFFENTLICHE-FOERDERUNG-MIT-GLEICHEM-SOLLZINS" "Die Kreditbedingungen sind im gesetzlichen Förderprogramm für die begrenzte Gruppe günstiger. Der Sollzinssatz liegt genau auf Marktniveau."
      publicLoan [publicGeneralExclusionRule publicLoan, generalRule publicLoan],
    demo "REALLAST-ALS-SICHERHEIT" "Der entgeltliche Kredit ist durch eine tatsächlich zugeordnete Reallast besichert."
      mortgageLoan [immovableRule mortgageLoan, securedImmovableRule mortgageLoan, landGeneralExclusionRule mortgageLoan],
    demo "ERHALTUNG-GRUNDSTUECKSGLEICHEN-RECHTS" "Das entgeltliche Darlehen ist ausdrücklich zur Erhaltung des bezeichneten Erbbaurechts bestimmt und ohne separates Sicherungsrecht."
      propertyPurpose [purposeImmovableRule propertyPurpose, generalRule propertyPurpose],
    let unpaidLand := { propertyPurpose with paid := .no }
    demo "GRUNDSTUECKSBEZUG-AUCH-OHNE-ENTGELT-AUSSCHLUSS" "Der Grundstücksbezug durch den festgestellten Darlehenszweck besteht, die Entgeltlichkeit fehlt ausdrücklich."
      unpaidLand [landGeneralExclusionRule unpaidLand, generalRule unpaidLand, immovableRule unpaidLand],
    let employeeLand := { mortgageLoan with employer := .recorded ancillary }
    demo "ARBEITGEBER-AUCH-BEI-REALLAST-AUSGENOMMEN" "Zum bezeichneten Arbeitsverhältnis liegt ein begünstigtes Arbeitgeberdarlehen mit zugeordneter Reallast vor."
      employeeLand [employmentExclusionRule employeeLand true, immovableRule employeeLand],
    demo "FOERDERDARLEHEN-UMFANG-491A-UND-495" "Belegte öffentliche Förderung und Entgeltlichkeit treffen mit der Reallast zusammen. Geprüft werden beide erhaltenen Vorschriften und zwei Gegenfälle."
      subsidizedMortgage [immovableRule subsidizedMortgage, publicMortgageRule subsidizedMortgage,
        scopeRule subsidizedMortgage (.info .preferential), scopeRule subsidizedMortgage (.withdrawal .preferential),
        scopeRule subsidizedMortgage (.info .basic), scopeRule subsidizedMortgage (.form .primary)],
    demo "IMMOBILIENVERZEHR-ENG-LIMITIERTE-RUECKZAHLUNG" "Periodische Auszahlungen stehen dem begrenzten künftigen Verkaufserlös gegenüber. Eine frühere Rückzahlung kann nur ein zum Kündigen berechtigender Vertragsverstoß auslösen."
      reverseMortgage [equityExclusionRule reverseMortgage, landGeneralExclusionRule reverseMortgage, immovableRule reverseMortgage],
    let earlyRecovery := { mortgageLoan with equity := .recorded { reverse with
      allEarlierRecoveryRequiresBreachWithCancellationRight := .no } }
    demo "VORZEITIGE-RUECKZAHLUNG-AUCH-OHNE-VERSTOSS" "Der Kreditgeber kann aufgrund eines anderen belegten Tatbestands vor dem Tod Rückzahlung fordern."
      earlyRecovery [equityExclusionRule earlyRecovery, immovableRule earlyRecovery],
    demo "GERICHTSPROTOKOLL-EXAKTER-AUSNAHMEUMFANG" "Ein einschlägiges gerichtliches Protokoll enthält Vertrag, Sollzins, Anfangskosten und Anpassungsvoraussetzungen."
      withCourt [generalRule withCourt, judicialExclusionRule withCourt (.linked358 .two),
        judicialExclusionRule withCourt (.info .draft), scopeRule withCourt (.linked358 .remaining), scopeRule withCourt .linked359],
    demo "GERICHTLICHER-VERGLEICHSBESCHLUSS" "Statt eines Protokolls stellt ein gerichtlicher Beschluss den genauen Vergleich dieser Parteien mit allen zusätzlichen Angaben fest."
      withCourtOrder [judicialExclusionRule withCourtOrder (.form .primary), scopeRule withCourtOrder (.form .primary)],
    let missingCourt := { ordinary with court := ⟨some { courtRecord with includesAdjustmentConditions := .unknown }, .yes⟩ }
    demo "ANPASSUNGSVORAUSSETZUNGEN-IN-AKTE-OFFEN" "Das Vorliegen der gesetzlichen Anpassungsangaben genau im gerichtlichen Dokument ist ungeklärt."
      missingCourt [judicialExclusionRule missingCourt (.info .draft), scopeRule missingCourt (.info .draft)],
    demo "UMSCHULDUNG-NUR-EXAKTE-AUSNAHMEN" "Zwei Rückzahlungsvereinbarungen ersetzen den wegen desselben Zahlungsverzugs kündbaren Ursprungskredit. Ein gerichtliches Verfahren wird voraussichtlich vermieden, und der Darlehensnehmer steht nicht schlechter."
      renegotiated [restructuringExclusionRule renegotiated (.info .explanation), restructuringExclusionRule renegotiated (.form .schedule),
        restructuringExclusionRule renegotiated (.egbgb247SixOne 10), restructuringExclusionRule renegotiated (.egbgb247SixOne 11),
        restructuringExclusionRule renegotiated (.egbgb247SixOne 13), scopeRule renegotiated (.egbgb247SixOne 12),
        scopeRule renegotiated (.form .primary), scopeRule renegotiated (.form .copy), scopeRule renegotiated (.info .basic),
        scopeRule renegotiated (.egbgb247Eight false), scopeRule renegotiated .egbgb247aThree],
    let worse := { ordinary with repaymentAdjustments := .recorded { rescheduling with borrowerNoWorseThanOriginal := .no } }
    demo "UMSCHULDUNG-STELLT-VERBRAUCHER-SCHLECHTER" "Die gegenüber dem Ursprungsvertrag eintretende Schlechterstellung ist belegt."
      worse [restructuringExclusionRule worse (.info .explanation), scopeRule worse (.info .explanation)],
    let missingRight := { ordinary with repaymentAdjustments := .recorded { rescheduling with
      lenderEntitledToTerminateBecauseOfThisDefault := .unknown } }
    demo "KUENDIGUNGSRECHT-DES-URSPRUNGSVERTRAGS-OFFEN" "Der Zahlungsverzug ist belegt. Ob derselbe Verzug zur Kündigung des Ursprungsdarlehens berechtigt, fehlt."
      missingRight [restructuringExclusionRule missingRight (.info .explanation), scopeRule missingRight (.info .explanation)],
    demo "ALTVERTRAG-VOR-20-NOVEMBER" "Das einschlägige Darlehensverhältnis bestand bereits vor dem neuen Verbraucherkreditrecht."
      older [previousScopeRule older earlierCredit, generalRule older] ["Der materielle alte Normenbestand und die Sonderkanäle für unbefristete Altverträge werden hier nicht aufgelöst."]]
}

end GermanLegalLean.BGB.ConsumerLoanScope
