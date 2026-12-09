import GermanLegalLean.Statutes.BGB.FindCompletion
import GermanLegalLean.Statutes.BGB.LandRegisterRank
import GermanLegalLean.Statutes.BGB.MovablesTitle

namespace GermanLegalLean.BGB.MortgageEstablishmentAndScope

open AvoidanceGrounds (Moment Observation)
open FindCompletion (Deadline)
open LandRegisterTransactions (AgreementFacts BurdensAssessment)

abbrev mortgageSource := "bgb.1113.1.1.parcel-backed-monetary-claim"
abbrev futureClaimSource := "bgb.1113.2.1.future-or-conditional-claim"
abbrev fractionSource := "bgb.1114.1.burdenable-fraction"
abbrev entryAmountsSource := "bgb.1115.1.1.creditor-principal-interest-and-ancillary-amounts"
abbrev entryReferenceSource := "bgb.1115.1.1.reference-otherwise-describes-claim"
abbrev institutionSource := "bgb.1115.2.1.publicly-announced-institutional-articles"
abbrev issuingSource := "bgb.1116.1.1.issue-mortgage-letter"
abbrev excludeLetterSource := "bgb.1116.2.1.exclude-letter"
abbrev excludeLaterSource := "bgb.1116.2.2.later-exclusion"
abbrev exclusionMethodSource := "bgb.1116.2.3.agreement-and-registration-for-exclusion"
abbrev liftingSource := "bgb.1116.3.1.lift-letter-exclusion"
abbrev liftingMethodSource := "bgb.1116.3.1.same-method-for-lifting"
abbrev acquireLetterSource := "bgb.1117.1.1.creditor-acquisition-requires-handover"
abbrev alternativeDeliverySource := "bgb.1117.1.2.alternative-handover-routes"
abbrev registryDeliverySource := "bgb.1117.2.1.agreement-entitles-delivery-by-register"
abbrev possessionPresumptionSource := "bgb.1117.3.1.possession-presumes-handover"
abbrev interestSource := "bgb.1118.1.statutory-interest"
abbrev noticeCostsSource := "bgb.1118.1.costs-of-notice"
abbrev enforcementCostsSource := "bgb.1118.1.costs-of-realization"
abbrev fivePercentSource := "bgb.1119.1.1.interest-up-to-five-percent"
abbrev timePlaceSource := "bgb.1119.2.1.payment-time-and-place"
abbrev separatePartSource := "bgb.1120.1.separated-products-and-parts"
abbrev accessorySource := "bgb.1120.1.owner-acquired-accessory"
abbrev removalSource := "bgb.1121.1.1.alienated-and-removed-before-seizure"
abbrev mortgageFaithSource := "bgb.1121.2.1.no-reliance-on-mortgage-good-faith"
abbrev seizureFaithSource := "bgb.1121.2.2.acquirers-good-faith-as-to-seizure"
abbrev properPartSource := "bgb.1122.1.1.proper-separation-and-removal"
abbrev temporarySource := "bgb.1122.1.1.temporary-removal-exception"
abbrev properAccessorySource := "bgb.1122.2.1.proper-termination-of-accessory-status"
abbrev rentSource := "bgb.1123.1.1.rent-and-lease-claims-covered"
abbrev rentMaturitySource := "bgb.1123.2.1.one-year-after-maturity"
abbrev prepaidRentSource := "bgb.1123.2.2.prepaid-rent-current-month"
abbrev nextMonthReleaseSource := "bgb.1123.2.2.prepaid-rent-following-month"
abbrev priorRentActSource := "bgb.1124.1.1.collection-or-other-disposition-before-seizure"
abbrev rentAssignedSource := "bgb.1124.1.2.assignment-ends-liability"
abbrev rentThirdRankSource := "bgb.1124.1.2.third-party-claim-right-has-priority"
abbrev futureRentBarSource := "bgb.1124.2.1.later-period-disposition-ineffective"
abbrev futureRentExceptionSource := "bgb.1124.2.1.following-month-after-fifteenth"
abbrev rentRetainedSource := "bgb.1124.3.1.parcel-transferred-without-rent-claim"

private def premise (label : String) (value : Evidence) (refs : List String) : Guard := .fact label value refs
private def gap (label : String) (refs : List String) : Guard := premise label .unknown refs
private def branch (id : String) (refs : List String) (subject outcome : String) (guard : Guard)
    (eventAt : Option Tick := none) : Branch String := ⟨id, refs, subject, outcome, guard, eventAt⟩

private def ordered (earlier later : Observation) (strict : Bool) (refs : List String) : Guard :=
  let label := if strict then "Vorgang geht dem Bezugsvorgang voraus" else "Vorgang liegt spätestens beim Bezugsvorgang vor"
  match earlier, later with
  | .occurred a, .occurred b =>
    if strict && a.noLaterThan b && b.noLaterThan a then gap (label ++ ". Reihenfolge zeitgleich erfasster Ereignisse ist offen") refs
    else .check label (a.noLaterThan b)
  | .disputed, _ | _, .disputed => premise label .disputed refs
  | .absent, _ | _, .absent => premise label .no refs
  | _, _ => gap label refs

private def occurrenceTick (o : Observation) : Option Tick := o.when?.bind Moment.tick?

structure MortgageRef where
  id : String
  land : Possession.Thing
  owner : String
  creditor : String
  securedClaim : String
  normApplicable : Evidence := .unknown
  asOf : Moment
  deriving Repr

def MortgageRef.guard (m : MortgageRef) : Guard := .all [m.land.identified, m.land.isKind .land mortgageSource,
  .check "Hypothek, Grundstück, Eigentümer, Gläubiger und gesicherte Forderung sind konkret bestimmt"
    (!m.id.isEmpty && !m.owner.isEmpty && !m.creditor.isEmpty && !m.securedClaim.isEmpty),
  premise "Rechtsstand und sachlicher Anwendungsbereich des Hypothekenpakets sind belegt" m.normApplicable [mortgageSource]]

structure SpecialBooking where
  singleOwnerOfParticipatingParcels : Evidence := .unknown
  servingRelationUnderGbo3_4 : Evidence := .unknown
  declaredSplitAndAssignmentToRegistry : Evidence := .unknown
  bookingOfShareUnderGbo3_5 : Evidence := .unknown
  deriving Repr

def SpecialBooking.guard (b : SpecialBooking) : Guard := .all [
  premise "Bei der besonderen Buchung gehören die beteiligten Grundstücke noch einem Eigentümer"
    b.singleOwnerOfParticipatingParcels [fractionSource],
  premise "Das dienende Grundstück erfüllt die einschlägigen Voraussetzungen des § 3 Absatz 4 GBO"
    b.servingRelationUnderGbo3_4 [fractionSource],
  premise "Eigentümer erklärt Teilung in ideelle Anteile und Zuordnung zu den herrschenden Grundstücken gegenüber dem Grundbuchamt"
    b.declaredSplitAndAssignmentToRegistry [fractionSource],
  premise "Wirksame Buchung des gerade betroffenen Anteils nach § 3 Absatz 5 und 6 GBO ist erfolgt"
    b.bookingOfShareUnderGbo3_5 [fractionSource]]

inductive ParcelPortion where
  | whole
  | coOwnerShare (share : String) (existsAsCoOwnership : Evidence)
  | speciallyBookedShare (share : String) (booking : SpecialBooking)
  | physicalArea | unknown | disputed
  deriving Repr

def ParcelPortion.guard : ParcelPortion → Guard
  | .whole => .top
  | .coOwnerShare id legal => .all [.check "Der ideelle Anteil ist bestimmt" !id.isEmpty,
      premise "Der Bruchteil ist Anteil eines Miteigentümers" legal [fractionSource]]
  | .speciallyBookedShare id booking => .all [.check "Gebuchter ideeller Anteil am dienenden Grundstück ist bestimmt" !id.isEmpty,
      booking.guard]
  | .physicalArea => .bottom
  | .unknown => gap "Belastungsgegenstand ist ganzes Grundstück oder rechtlich zugelassener Bruchteil" [fractionSource]
  | .disputed => premise "Grundstücksbruchteil und dessen rechtliche Belastbarkeit sind streitig" .disputed [fractionSource]

structure Money where
  units : Nat
  currencyUnit : String
  deriving BEq, Repr

def Money.positive (m : Money) : Bool := 0 < m.units && !m.currencyUnit.isEmpty

/-- Quotient in Prozent. So bezeichnet 5/1 den Satz von fünf Prozent. -/
structure Rate where
  num : Nat
  den : Nat
  deriving Repr

def Rate.valid (r : Rate) : Bool := r.den > 0

def Rate.equal (a b : Rate) : Bool := a.valid && b.valid && a.num * b.den == b.num * a.den

def Rate.below (a b : Rate) : Bool := a.valid && b.valid && a.num * b.den < b.num * a.den

def Rate.atMost (a b : Rate) : Bool := a.valid && b.valid && a.num * b.den ≤ b.num * a.den

inductive Interest where
  | none | interest (rate : Rate) | unknown | disputed
  deriving Repr

def Interest.currentRate : Interest → Option Rate
  | .none => some ⟨0, 1⟩ | .interest rate => some rate | _ => Option.none

inductive ClaimSideCharges where
  | none | payable (charge : String) (knownAmount : Option Money) | unknown | disputed
  deriving Repr

inductive ClaimStage where
  | current | future | conditional | unknown | disputed
  deriving BEq, Repr

structure SecuredClaim where
  id : String
  creditor : String
  debtor : String
  principal : Money
  stageAtConstitution : ClaimStage := .unknown
  specialStageAtConstitutionProved : Evidence := .unknown
  identifiedMonetaryClaimEstablished : Evidence := .unknown
  arisen : Observation := .unknown
  continuesAtAssessment : Evidence := .unknown
  interest : Interest := .unknown
  sideCharges : ClaimSideCharges := .unknown
  deriving Repr

private def SecuredClaim.belongsTo (c : SecuredClaim) (m : MortgageRef) (refs : List String) : Guard := .all [
  .check "Geldforderung gehört gerade dem bezeichneten Gläubiger und betrifft den bezeichneten persönlichen Schuldner"
    (c.id == m.securedClaim && c.creditor == m.creditor && !c.debtor.isEmpty && c.principal.positive),
  premise "Die konkret bezeichnete Geldforderung ist für die Bestellung rechtlich hinreichend bestimmt"
    c.identifiedMonetaryClaimEstablished refs]

private def SecuredClaim.stagePermits (c : SecuredClaim) : Guard :=
  match c.stageAtConstitution with
  | .current => .top
  | .future | .conditional => premise "Künftige oder bedingte Forderung ist als solche rechtlich belegt"
      c.specialStageAtConstitutionProved [futureClaimSource]
  | .unknown => gap "Art der gesicherten Forderung bei Bestellung" [futureClaimSource]
  | .disputed => premise "Forderungsstand bei Bestellung ist streitig" .disputed [futureClaimSource]

inductive Field (α : Type) where
  | stated (value : α) | absent | unknown | disputed
  deriving Repr

def Field.matches (entry : Field α) (test : α → Bool) (label : String) (refs : List String) : Guard :=
  match entry with
  | .stated value => .check label (test value)
  | .absent => premise label .no refs
  | .unknown => gap label refs
  | .disputed => premise label .disputed refs

inductive ClaimDescription where
  | directly (claim : String)
  | authorization (document claim : String) (contentAndReferenceVerified : Evidence)
  | absent | unknown | disputed
  deriving Repr

structure InstitutionalArticles where
  document : String
  debt : String
  particularCharge : String
  loanFromCreditInstitution : Evidence := .unknown
  publiclyAnnouncedByAuthority : Evidence := .unknown
  chargePayableUnderThoseArticles : Evidence := .unknown
  couldIdentifyChargeByRegisterReference : Evidence := .unknown
  deriving Repr

def InstitutionalArticles.guard (a : InstitutionalArticles) (claim charge : String) : Guard := .all [
  .check "Satzungsbezug identifiziert genau dieses Darlehen und diese weitere Nebenleistung"
    (!a.document.isEmpty && a.debt == claim && a.particularCharge == charge),
  premise "Die Forderung stammt aus einem Darlehen einer Kreditanstalt" a.loanFromCreditInstitution [institutionSource],
  premise "Die zuständige Behörde hat genau diese Satzung öffentlich bekannt gemacht"
    a.publiclyAnnouncedByAuthority [institutionSource],
  premise "Genau diese weitere Nebenleistung ist nach der Satzung zu entrichten"
    a.chargePayableUnderThoseArticles [institutionSource],
  premise "Die Grundbucheintragung nimmt zur Bezeichnung wirksam auf diese Satzung Bezug"
    a.couldIdentifyChargeByRegisterReference [institutionSource]]

inductive SideChargeEntry where
  | money (entry : Field Money) | articles (reference : InstitutionalArticles) | unknown | disputed
  deriving Repr

structure RegistrationDetails where
  entryMatter : String
  creditor : Field String := .unknown
  principal : Field Money := .unknown
  interest : Field Rate := .unknown
  sideCharges : SideChargeEntry := .unknown
  description : ClaimDescription := .unknown
  deriving Repr

private def RegistrationDetails.interestMatches (r : RegistrationDetails) (c : SecuredClaim) : Guard :=
  let refs := [entryAmountsSource]
  match c.interest with
  | .none => .top
  | .interest rate => r.interest.matches (·.equal rate) "Grundbuch enthält den passenden Zinssatz" refs
  | .unknown => gap "Ob und mit welchem Satz die Forderung verzinslich ist" refs
  | .disputed => premise "Verzinslichkeit der Forderung ist streitig" .disputed refs

private def RegistrationDetails.otherChargesMatch (r : RegistrationDetails) (c : SecuredClaim) : Guard :=
  let refs := [entryAmountsSource]
  match c.sideCharges with
  | .none => .top
  | .unknown => gap "Andere zu entrichtende Nebenleistungen der gesicherten Forderung sind zu bestimmen" refs
  | .disputed => premise "Andere zu entrichtende Nebenleistungen sind streitig" .disputed refs
  | .payable charge amount => match r.sideCharges with
    | .money entry => match amount with
      | some expected => entry.matches (fun recorded => expected.positive && recorded == expected)
          "Geldbetrag dieser anderen Nebenleistung ist korrekt eingetragen" refs
      | none => gap "Geldbetrag der Nebenleistung ist anhand der Forderung abzugleichen" refs
    | .articles ref => ref.guard c.id charge
    | .unknown => gap "Erforderlicher Betrag oder gesetzlich gleichgestellter Satzungsbezug" refs
    | .disputed => premise "Betrag oder gesetzlich gleichgestellter Satzungsbezug ist streitig" .disputed refs

private def RegistrationDetails.descriptionMatches (r : RegistrationDetails) (c : SecuredClaim) : Guard :=
  let refs := [entryReferenceSource]
  match r.description with
  | .directly claim => .check "Übrige Bezeichnung bestimmt die konkret gesicherte Forderung" (claim == c.id)
  | .authorization document claim checked => .all [
      .check "Bezugnahme betrifft eine identifizierte Eintragungsbewilligung zu dieser Forderung" (!document.isEmpty && claim == c.id),
      premise "Bezugnahme und aus ihr entnommener Forderungsinhalt sind wirksam" checked refs]
  | .absent => .bottom
  | .unknown => gap "Übrige Grundbuchbezeichnung der konkret gesicherten Forderung" refs
  | .disputed => premise "Grundbuchbezeichnung der Forderung ist streitig" .disputed refs

def RegistrationDetails.guard (r : RegistrationDetails) (c : SecuredClaim) (matter : String) : Guard :=
  .all [.check "Betrag, Gläubiger und Ergänzungen gehören zur selben Hypothekeneintragung" (r.entryMatter == matter),
    r.creditor.matches (· == c.creditor) "Grundbuch nennt den tatsächlichen Gläubiger" [entryAmountsSource],
    r.principal.matches (· == c.principal) "Grundbuch nennt den Geldbetrag der konkreten Forderung" [entryAmountsSource],
    r.interestMatches c, r.otherChargesMatch c, r.descriptionMatches c]

inductive AcquisitionForm where
  | letter (lackOfValidExclusion : Evidence)
  | book (exclusionAgreedAndRegistered : Evidence)
  | unknown | disputed
  deriving Repr

private def AcquisitionForm.test (form : AcquisitionForm) (letter : Bool) : Guard :=
  let refs := [issuingSource, exclusionMethodSource]
  match form with
  | .letter valid => if letter then premise "Bei der konkret geprüften Bestellung greift kein wirksamer Briefausschluss" valid refs else .bottom
  | .book valid => if letter then .bottom else premise "Briefausschluss ist für genau diese Hypothek vereinbart und im Grundbuch eingetragen" valid refs
  | .unknown => gap "Brief- oder Buchhypothek ist zu bestimmen" refs
  | .disputed => premise "Der Briefausschluss ist streitig" .disputed refs

structure Formation where
  mortgage : MortgageRef
  portion : ParcelPortion
  claim : SecuredClaim
  transaction : AgreementFacts
  details : RegistrationDetails
  form : AcquisitionForm := .unknown
  deriving Repr

private def Formation.sufficientSubject (f : Formation) : Guard :=
  .all [f.mortgage.guard, f.portion.guard, f.claim.belongsTo f.mortgage [mortgageSource], f.claim.stagePermits]

private def tickAsOf (candidate : Tick) (atTime : Moment) (ref : String) : Guard :=
  match atTime.tick? with
  | some exact => .check "Registerprüfung und Hypothekenprüfung verwenden denselben Bewertungszeitpunkt" (candidate == exact)
  | none => gap "Zuordnung des Kalenderzeitpunkts zur Zeitachse der Registerprüfung" [ref]

def Formation.registeredBasis (f : Formation) : Guard :=
  let m := f.mortgage
  let tx := f.transaction
  let contents := LandRegisterTransactions.concurrenceRule tx
  let chronologicalClaim := match occurrenceTick f.claim.arisen, contents.eventAt with
    | some arose, some registered =>
      if (f.claim.stageAtConstitution == .current && registered < arose) ||
          (f.claim.stageAtConstitution == .future && arose < registered) then
        premise "Forderungsstand bei Bestellung und belegter Entstehungszeitpunkt widersprechen einander" .disputed [futureClaimSource]
      else Guard.top
    | _, _ => .top
  .all [f.sufficientSubject,
    .check "Dingliche Einigung betrifft die Belastung mit genau dieser Hypothek und denselben Parteien"
      (tx.operation == .burdenLand m.id && tx.matter.parcel == m.land.id && tx.matter.holder == m.owner && tx.matter.other == m.creditor),
    tickAsOf tx.matter.asOf m.asOf mortgageSource,
    contents.guard, f.details.guard f.claim tx.matter.id, chronologicalClaim]

private def Formation.baseTick (f : Formation) : Option Tick := (LandRegisterTransactions.concurrenceRule f.transaction).eventAt

private def Formation.liveClaim (f : Formation) : Guard := .all [
  f.claim.arisen.seen f.mortgage.asOf "Die gesicherte Forderung ist tatsächlich entstanden" [mortgageSource, futureClaimSource],
  premise "Die identische Forderung besteht zum Bewertungszeitpunkt in diesem Umfang fort"
    f.claim.continuesAtAssessment [mortgageSource]]

private def Formation.acquisitionTick (f : Formation) (transferTime : Option Tick := some 0) : Option Tick := do
  let basis ← f.baseTick
  let arising ← occurrenceTick f.claim.arisen
  let transfer ← transferTime
  return max basis (max arising transfer)

inductive FormDirection where
  | exclude | lift
  deriving Repr

structure LetterConversion where
  direction : FormDirection
  transaction : AgreementFacts
  burdens : BurdensAssessment := {}
  formBeforeChangeEstablished : Evidence := .unknown
  legalMortgageImmediatelyBeforeChange : Evidence := .unknown
  interveningRestrictionClearedUnder878 : Evidence := .unknown
  deriving Repr

def letterConversionRules (m : MortgageRef) (c : LetterConversion) : List (Branch String) :=
  let tx := c.transaction
  let completed := LandRegisterTransactions.contentChangeWithThirdRightsRule tx c.burdens
  let refs := [exclusionMethodSource, LandRegisterTransactions.directBurdenSource, LandRegisterTransactions.restrictionSource]
  let gate := Guard.all [m.guard, tickAsOf tx.matter.asOf m.asOf exclusionMethodSource,
    .check "Bestandsänderung ist diesem Recht, Grundstück, Gläubiger und Eigentümer zugeordnet"
      (tx.operation == .changeContent m.id && tx.matter.parcel == m.land.id && tx.matter.holder == m.creditor && tx.matter.other == m.owner),
    premise "Diese Hypothek und die für die Änderungsrichtung erforderliche bisherige Briefform bestehen beim Änderungsereignis"
      c.legalMortgageImmediatelyBeforeChange refs,
    premise "Bisherige Register- oder Briefform ist unmittelbar vor der Änderung eigenständig belegt"
      c.formBeforeChangeEstablished refs,
    completed.guard,
    premise "Einschlägige Verfügungsbeschränkung oder Schutz nach § 878 ist im konkreten Ablauf geprüft"
      c.interveningRestrictionClearedUnder878 refs]
  match c.direction with
  | .exclude => [branch "1116-later-exclusion-of-letter" [excludeLetterSource, excludeLaterSource, exclusionMethodSource]
      m.id "Der nachträgliche Ausschluss der Brieferteilung ist für diese Hypothek belegt." gate completed.eventAt]
  | .lift => [branch "1116-lifting-of-letter-exclusion" [liftingSource, liftingMethodSource]
      m.id "Der Briefausschluss ist in entsprechend gleicher Weise wirksam aufgehoben." gate completed.eventAt]

inductive HandoverMethod where
  | byOwner (actualHandover : Evidence)
  | alreadyPossessed (creditorPossessedAtAgreement : Evidence)
  | indirectPossession (ownerPossesses : Evidence) (validRelationship : Evidence)
  | assignmentOfReturn (thirdPossessor : String) (thirdPossession : Evidence) (returnClaimAssigned : Evidence)
  | accessAtRegister (registry : String) (rightOfDeliveryAgreed : Evidence)
  | unknown | disputed
  deriving Repr

structure LetterAct where
  paper : String
  mortgage : String
  land : String
  giver : String
  receiver : String
  event : Observation := .unknown
  authorizedByOwner : Evidence := .unknown
  paperIssuedForThisMortgage : Evidence := .unknown
  method : HandoverMethod := .unknown
  deriving Repr

private def LetterAct.methodFinding (f : Formation) (a : LetterAct) : String × List String × Guard :=
  let altRefs := [alternativeDeliverySource]
  match a.method with
  | .byOwner actual => ("physical", [acquireLetterSource], premise "Der Grundstückseigentümer hat diesen Brief dem Gläubiger tatsächlich übergeben"
      actual [acquireLetterSource])
  | .alreadyPossessed ownerHas => ("existing-possession", [alternativeDeliverySource, MovablesTitle.priorPossessionSource],
      premise "Gläubiger besitzt den Brief bereits bei der wirksamen Einigung über die Übertragung"
        ownerHas altRefs)
  | .indirectPossession ownerHas valid => ("possessory-relationship", [alternativeDeliverySource, MovablesTitle.constitutumSource],
      .all [premise "Der Eigentümer hat selbst Besitz am gerade geprüften Brief" ownerHas altRefs,
        premise "Vereinbartes Besitzmittlungsverhältnis gibt dem Gläubiger mittelbaren Besitz am Brief" valid altRefs])
  | .assignmentOfReturn holder thirdHas assigned => ("assignment-of-return", [alternativeDeliverySource, MovablesTitle.assignmentSource],
      .all [.check "Der Briefbesitzer ist ein konkret bezeichneter Dritter" (!holder.isEmpty && holder != a.giver && holder != a.receiver),
        premise "Dieser Dritte besitzt den geprüften Hypothekenbrief" thirdHas altRefs,
        premise "Der Eigentümer hat den einschlägigen Herausgabeanspruch wirksam an den Gläubiger abgetreten" assigned altRefs])
  | .accessAtRegister office agrees => ("claim-at-register", [registryDeliverySource],
      .all [.check "Aushändigungsbefugnis betrifft das zuständige Grundbuchamt" (office == f.transaction.matter.registry),
        premise "Gläubiger darf aufgrund der wirksamen Abrede diesen Hypothekenbrief vom Grundbuchamt aushändigen lassen"
          agrees [registryDeliverySource]])
  | .unknown => ("unresolved", [acquireLetterSource], gap "Rechtlich einschlägiger Übergabeweg des Briefs" [acquireLetterSource])
  | .disputed => ("unresolved", [acquireLetterSource], premise "Übergabeweg des Briefs ist streitig" .disputed [acquireLetterSource])

private def LetterAct.bindsParties (m : MortgageRef) (a : LetterAct) (refs : List String) : Guard :=
  .all [.check "Derselbe Brief, dieselbe Hypothek, dasselbe Grundstück, Grundstückseigentümer und Gläubiger sind zugeordnet"
      (!a.paper.isEmpty && a.mortgage == m.id && a.land == m.land.id && a.giver == m.owner && a.receiver == m.creditor),
    a.event.seen m.asOf "Wirksame Handlung zur Briefübergabe" refs,
    premise "Handlung ist im maßgeblichen Zeitpunkt vom berechtigten Eigentümer mit der erforderlichen rechtlichen Wirkung vorgenommen"
      a.authorizedByOwner refs,
    match a.method with
    | .accessAtRegister .. => .top
    | _ => premise "Hypothekenbrief ist zu diesem Zeitpunkt für genau diese Hypothek und dieses Grundstück erteilt" a.paperIssuedForThisMortgage refs]

private def LetterAct.registerTiming (a : LetterAct) (f : Formation) (refs : List String) : Guard :=
  match a.method with
  | .accessAtRegister .. => .top
  | _ => match occurrenceTick a.event, f.transaction.registration.selected with
    | some delivered, some entry => .check "Belegter Umgang mit dem erteilten Brief liegt frühestens bei der einschlägigen Eintragung"
        (entry.observation.atTime ≤ delivered)
    | _, _ => gap "Zeitverhältnis zwischen tatsächlichem Briefvorgang und Eintragung" refs

structure LetterPossession where
  paper : String
  mortgage : String
  person : String
  possessed : Observation := .unknown
  possessionAtAssessmentEstablished : Evidence := .unknown
  indeedMortgageLetter : Evidence := .unknown
  rebuttalEstablished : Evidence := .unknown
  deriving Repr

private def LetterPossession.presumesDelivery (p : LetterPossession) (f : Formation) : Guard :=
  let refs := [possessionPresumptionSource]
  let m := f.mortgage
  let chronology := match occurrenceTick p.possessed, f.transaction.registration.selected with
    | some held, some entry =>
      if entry.observation.atTime ≤ held then Guard.top
      else premise "Behaupteter Besitz am bereits erteilten Brief liegt vor der nachgewiesenen einschlägigen Eintragung" .disputed refs
    | _, _ => gap "Zeitverhältnis zwischen tatsächlichem Briefbesitz und Eintragung" refs
  .all [.check "Besitzbefund betrifft den Gläubiger und den Brief genau dieser Hypothek"
      (!p.paper.isEmpty && p.mortgage == m.id && p.person == m.creditor),
    p.possessed.seen m.asOf "Gläubiger besitzt den Hypothekenbrief" refs,
    chronology,
    premise "Besitz am einschlägigen Brief besteht im maßgeblichen Bewertungszeitpunkt"
      p.possessionAtAssessmentEstablished refs,
    premise "Das Schriftstück ist der tatsächlich erteilte, einschlägige Hypothekenbrief" p.indeedMortgageLetter refs]

def formationRules (f : Formation) (acts : List LetterAct) (possession : Option LetterPossession := none) : List (Branch String) :=
  let m := f.mortgage
  let c := f.claim
  let basis := f.registeredBasis
  let letter := f.form.test true
  let book := f.form.test false
  let applicable := Guard.all [basis, f.liveClaim]
  let references := [mortgageSource, LandRegisterTransactions.agreementSource, entryAmountsSource]
  let presumption := match possession with
    | none => []
    | some p =>
      let inferred := Guard.all [basis, letter, p.presumesDelivery f]
      [branch "1117-letter-possession-presumes-delivery" [possessionPresumptionSource] p.paper
        "Gläubigerbesitz am Brief trägt die widerlegliche Vermutung der Übergabe." inferred,
       branch "1117-mortgage-acquisition-by-unrebutted-presumption" [acquireLetterSource, possessionPresumptionSource] m.id
        "Die Voraussetzungen des Gläubigererwerbs sind unter der unwiderlegten Übergabevermutung belegt. Der tatsächliche Übergabezeitpunkt bleibt offen."
        (.all [inferred, f.liveClaim, .deny (premise "Ein rechtlich tragfähiger Gegenbeweis hat die Übergabevermutung erschüttert"
          p.rebuttalEstablished [possessionPresumptionSource])])]
  [branch "1113-monetary-mortgage-available" [mortgageSource] m.id
      "Die bestimmte Geldforderung kann durch Belastung dieses Grundstücks als Hypothek gesichert werden." f.sufficientSubject,
   branch "1113-future-or-conditional-claim-can-be-secured" [futureClaimSource] m.id
      "Auch die hinreichend bestimmte künftige oder bedingte Forderung kann Gegenstand der Bestellung sein."
      (.all [f.sufficientSubject, .check "Forderung ist bei Bestellung als künftig oder bedingt bestimmt"
        (c.stageAtConstitution == .future || c.stageAtConstitution == .conditional)]),
   branch "1114-qualified-fraction-mortgageable" [fractionSource] m.id
      "Der bezeichnete Bruchteil kann unter den belegten gesetzlichen Voraussetzungen belastet werden."
      (.all [m.guard, match f.portion with | .whole => .bottom | _ => f.portion.guard]),
   branch "1115-register-details-sufficient" [entryAmountsSource] m.id
      "Die Eintragung nennt die erforderlichen Betrags-, Zins- und Gläubigerangaben im geprüften Ausschnitt."
      (.all [m.guard, c.belongsTo m [entryAmountsSource], f.details.guard c f.transaction.matter.id]),
   branch "1115-claim-described-by-authorization" [entryReferenceSource] m.id
      "Die Eintragungsbewilligung ergänzt die Bezeichnung dieser konkreten Forderung."
      (.all [basis, match f.details.description with | .authorization .. => .top | _ => .bottom]),
   branch "1115-institution-articles-describe-side-charge" [institutionSource] m.id
      "Die zugelassene Satzungsbezugnahme bestimmt die bezeichnete andere Nebenleistung."
      (.all [basis, match f.details.sideCharges, c.sideCharges with | .articles _, .payable .. => .top | _, _ => .bottom]),
   branch "1113-registered-security-basis" references m.id
      "Die Hypothekenbestellung ist hinsichtlich des Belastungsgegenstands, der Einigung und der Eintragung belegt."
      basis f.baseTick,
   branch "1116-issue-mortgage-letter" [issuingSource] m.id
      "Für diese Hypothek sieht das Gesetz einen Hypothekenbrief vor." (.all [basis, letter]) f.baseTick,
   branch "1116-book-mortgage-no-letter" [excludeLetterSource, exclusionMethodSource] m.id
      "Die Parteien haben die Brieferteilung für diese Hypothek wirksam ausgeschlossen." (.all [basis, book]) f.baseTick,
   branch "1117-book-mortgage-creditor-acquisition" [mortgageSource, excludeLetterSource, acquireLetterSource] m.id
      "Der Gläubiger erwirbt die Hypothek bei bestehender Forderung im belegten Buchweg." (.all [applicable, book]) f.acquisitionTick] ++
  (acts.flatMap fun a =>
    let (id, refs, method) := a.methodFinding f
    let handover := Guard.all [basis, letter, a.bindsParties m refs, a.registerTiming f refs, method]
    [branch ("1117-handover-" ++ id) refs a.paper
       "Die bezeichnete Handlung erfüllt das gesetzliche Übergabeelement auf ihrem spezifischen Weg."
       handover (occurrenceTick a.event),
     branch ("1117-creditor-acquisition-" ++ id) (acquireLetterSource :: refs.filter (· != acquireLetterSource)) m.id
       "Der Gläubiger erwirbt die Hypothek mit Zusammentreffen der belegten Bestellung, Forderung und des erfassten Übergabewegs."
       (.all [handover, f.liveClaim]) (f.acquisitionTick (occurrenceTick a.event))]) ++ presumption

/-- Abgegrenzte Eingangsschnittstelle für den Gläubiger, der aus der Hypothek Rechte herleitet.
    Die Tatsachen der Bestellung, des Forderungsfortbestands und ein späterer Wechsel bleiben eigenständig. -/
structure ActiveSecurity where
  mortgage : MortgageRef
  began : Observation := .unknown
  existsForThisClaim : Evidence := .unknown
  heldByCreditor : Evidence := .unknown
  deriving Repr

def ActiveSecurity.guard (s : ActiveSecurity) : Guard := .all [s.mortgage.guard,
  s.began.seen s.mortgage.asOf "Hypothek besteht seit dem rechtlich festgestellten Zeitpunkt" [mortgageSource],
  premise "Hypothek besteht für die genau bezeichnete Forderung im geprüften Zeitraum" s.existsForThisClaim [mortgageSource],
  premise "Der angegebene Gläubiger hält das Hypothekenrecht im Prüfungsumfang" s.heldByCreditor [mortgageSource]]

inductive SecuredIncidentKind where
  | statutoryInterest | noticeCosts | realizationCosts | other | unknown | disputed
  deriving BEq, Repr

structure SecuredIncident where
  id : String
  land : String
  mortgage : String
  securedClaim : String
  amount : Option Money
  dueOrIncurred : Observation := .unknown
  kind : SecuredIncidentKind := .unknown
  legalOriginConfirmed : Evidence := .unknown
  deriving Repr

def incidentRules (s : ActiveSecurity) (i : SecuredIncident) : List (Branch String) :=
  let m := s.mortgage
  let valid := Guard.all [s.guard,
    .check "Nebenforderung bezieht sich auf genau die bezeichnete Hypothek und ihre gesicherte Forderung"
      (!i.id.isEmpty && i.land == m.land.id && i.mortgage == m.id && i.securedClaim == m.securedClaim),
    i.dueOrIncurred.seen m.asOf "Gesetzlicher Zins oder Kosten der bezeichneten Handlung entstanden" [interestSource],
    premise "Nebenforderung hat den für diese Einordnung gesetzlich erforderlichen Grund" i.legalOriginConfirmed [interestSource],
    match i.amount with
    | some amount => .check "Konkreter Geldansatz ist positiv und seine Einheit ist bestimmt" amount.positive
    | none => gap "Betrag dieser Nebenforderung ist für die bezifferte Prüfung noch unbestimmt" [interestSource]]
  let supportedKind (expected : SecuredIncidentKind) (source : String) := premise "Gesetzlich bestimmte Nebenforderung dieser Art"
    (match i.kind with | .disputed => .disputed | .unknown => .unknown | kind => if kind == expected then .yes else .no) [source]
  [branch "1118-land-liable-for-statutory-interest" [interestSource] i.id
      "Die Grundstückshaftung erstreckt sich auf die gesetzlichen Zinsen der gesicherten Forderung."
      (.all [valid, supportedKind .statutoryInterest interestSource]),
   branch "1118-land-liable-for-notice-costs" [noticeCostsSource] i.id
      "Die Grundstückshaftung umfasst die gesetzlichen Kosten der einschlägigen Kündigung."
      (.all [valid, supportedKind .noticeCosts noticeCostsSource]),
   branch "1118-land-liable-for-realization-costs" [enforcementCostsSource] i.id
      "Die Grundstückshaftung erfasst die Kosten der Rechtsverfolgung zur Befriedigung aus diesem Grundstück."
      (.all [valid, supportedKind .realizationCosts enforcementCostsSource])]

inductive ModificationKind where
  | extendInterest (existing : Interest) (proposed : Rate)
  | dueTime (changeIsPaymentTime : Evidence)
  | paymentPlace (changeIsPaymentPlace : Evidence)
  deriving Repr

structure RankedModification where
  mortgage : String
  securedClaim : String
  affectedRight : String
  holderOfOtherRight : String
  rankAsMortgageVersusOther : Option LandRegisterRank.Relation
  rankLegallyVerified : Evidence := .unknown
  operation : ModificationKind
  deriving Repr

def modificationRules (s : ActiveSecurity) (a : RankedModification) : List (Branch String) :=
  let refs := [fivePercentSource, timePlaceSource]
  let rank := match a.rankAsMortgageVersusOther with
    | some .first | some .equal => .top
    | some .second => .bottom
    | none => gap "Gleich- oder Nachrang des bezeichneten anderen Rechts" refs
  let sameScope := Guard.all [s.guard,
    .check "Änderung betrifft genau dieses Grundpfandrecht und ein davon verschiedenes Recht einer bezeichneten Person"
      (a.mortgage == s.mortgage.id && a.securedClaim == s.mortgage.securedClaim &&
        !a.affectedRight.isEmpty && a.affectedRight != s.mortgage.id && !a.holderOfOtherRight.isEmpty),
    premise "Vergleichbare und konkret einschlägige Rangstellen sind rechtlich festgestellt" a.rankLegallyVerified refs, rank]
  match a.operation with
  | .extendInterest existing proposed =>
    let maxRate : Rate := ⟨5, 1⟩
    let limit := match existing.currentRate, existing with
      | some rate, _ => .check "Alter Zins liegt unter fünf Prozent und wird höchstens auf fünf Prozent erhöht"
          (rate.below maxRate && rate.below proposed && proposed.atMost maxRate)
      | _, .disputed => premise "Bisheriger Zinssatz ist streitig" .disputed [fivePercentSource]
      | _, _ => gap "Verzinslichkeit und bisheriger Zinssatz sind noch zu bestimmen" [fivePercentSource]
    [branch "1119-interest-increase-needs-no-ranked-consent" [fivePercentSource] a.affectedRight
      "Für die gesetzlich begrenzte Erweiterung der Zinshaftung ist die Zustimmung des gleich- oder nachrangig Berechtigten entbehrlich."
      (.all [sameScope, limit])]
  | .dueTime kind => [branch "1119-no-ranked-consent-for-payment-time" [timePlaceSource] a.affectedRight
      "Für die Änderung der Zahlungszeit ist die Zustimmung des gleich- oder nachrangig Berechtigten entbehrlich."
      (.all [sameScope, premise "Die Änderung betrifft gerade den Zahlungszeitpunkt der gesicherten Forderung" kind [timePlaceSource]])]
  | .paymentPlace kind => [branch "1119-no-ranked-consent-for-payment-place" [timePlaceSource] a.affectedRight
      "Für die Änderung des Zahlungsorts ist die Zustimmung des gleich- oder nachrangig Berechtigten entbehrlich."
      (.all [sameScope, premise "Die Änderung betrifft gerade den Zahlungsort der gesicherten Forderung" kind [timePlaceSource]])]

structure SeizureEvent where
  id : String
  mortgage : String
  creditor : String
  subject : String
  atTime : Moment
  effectiveForThisObject : Evidence := .unknown
  earliestRelevant : Evidence := .unknown
  deriving Repr

inductive SeizureHistory where
  | noneThrough (through : Moment) (checkedForThisSubject : Evidence)
  | first (event : SeizureEvent)
  | unknown | disputed
  deriving Repr

def SeizureEvent.guard (e : SeizureEvent) (m : MortgageRef) (subject : String) (refs : List String) : Guard :=
  let right := e.mortgage == m.id && e.creditor == m.creditor && e.subject == subject && !e.id.isEmpty
  .all [(if right then Guard.top else gap "Andere Beschlagnahme belegt den Ablauf gegenüber diesem Hypothekengläubiger nicht" refs),
    (if e.atTime.noLaterThan m.asOf then Guard.top else gap "Beschlagnahme liegt außerhalb des aufklärbaren Zeitraums" refs),
    premise "Wirksame Beschlagnahme erfasst das bezeichnete Objekt zugunsten dieses Hypothekengläubigers"
      (if e.effectiveForThisObject == .no then .unknown else e.effectiveForThisObject) refs,
    premise "Dies ist die früheste einschlägige Beschlagnahme für den geprüften Ausschnitt"
      (if e.earliestRelevant == .no then .unknown else e.earliestRelevant) refs]

def SeizureEvent.withDate (e : SeizureEvent) (m : MortgageRef) (subject : String)
    (refs : List String) (test : Moment → Guard) : Guard :=
  let identified := e.guard m subject refs
  if identified.established then .all [identified, test e.atTime] else identified

def SeizureHistory.beforeSeizure (s : SeizureHistory) (m : MortgageRef) (subject : String)
    (atTime : Observation) (refs : List String) (strict : Bool := true) : Guard :=
  match s with
  | .noneThrough through complete => .all [
      premise "Fehlen einer einschlägigen Beschlagnahme ist bis zum vermerkten Zeitpunkt geprüft"
        (if complete == .no then .unknown else complete) refs,
      match atTime with
      | .occurred actual => if actual.noLaterThan through && through.noLaterThan m.asOf then .top
        else gap "Beschlagnahmehistorie deckt den maßgeblichen Vorgang nicht vollständig ab" refs
      | .absent => .bottom
      | .disputed => premise "Zeit des Vorgangs zu möglicher Beschlagnahme ist streitig" .disputed refs
      | .unknown => gap "Zeit des Vorgangs zu möglicher Beschlagnahme ist offen" refs]
  | .first e => e.withDate m subject refs (fun time => ordered atTime (.occurred time) strict refs)
  | .unknown => gap "Ob eine wirksame Beschlagnahme vor dem maßgeblichen Vorgang erfolgte" refs
  | .disputed => premise "Beschlagnahmehistorie ist streitig" .disputed refs

inductive SeparationRule where
  | ownRight | ownPossession | permission | unauthorizedPermissionInGoodFaith
  deriving Repr

inductive SeparationTitle where
  | parcelOwner | ownerLikePossessor
  | thirdUnder954To957 (thirdPerson : String) (particularRule : SeparationRule) (acquiredAtSeparation : Evidence)
  | noThirdAcquisition | unknown | disputed
  deriving Repr

inductive ChattelOrigin where
  | detached (separation : Observation) (productOrComponent : Evidence) (title : SeparationTitle)
  | accessory (accessoryOfLand : Evidence) (landownerAcquired : Evidence)
  | unknown | disputed
  deriving Repr

structure EncumberedChattel where
  item : Possession.Thing
  land : String
  mortgage : String
  origin : ChattelOrigin
  attachedSince : Observation := .unknown
  factualRelationAtAttachment : Evidence := .unknown
  deriving Repr

private def EncumberedChattel.common (a : EncumberedChattel) (s : ActiveSecurity) (refs : List String) : Guard :=
  let m := s.mortgage
  .all [s.guard, a.item.identified, a.item.isKind .movable separatePartSource,
    .check "Bewegliche Sache, Grundstück und Hypothek sind bestimmt und einander zugeordnet"
      (a.land == m.land.id && a.mortgage == m.id && a.item.id != a.land),
    a.attachedSince.seen m.asOf "Zeitpunkt, in dem dieser Gegenstand die Anknüpfungsmerkmale erfüllt" refs,
    ordered s.began a.attachedSince false refs,
    premise "Tatsächliche Beziehung von Grundstück und Sache ist zum behaupteten Anknüpfungszeitpunkt festgestellt"
      a.factualRelationAtAttachment refs]

private def SeparationTitle.noSpecialThirdOwner (t : SeparationTitle) (m : MortgageRef) : Guard :=
  let refs := [separatePartSource]
  match t with
  | .parcelOwner | .ownerLikePossessor | .noThirdAcquisition => .top
  | .thirdUnder954To957 person _ given =>
    if person.isEmpty || person == m.owner then premise "Bezeichnung einer anderen erwerbenden Person ist widersprüchlich"
      .disputed refs
    else premise s!"Besonderer Eigentumserwerb von {person} mit der Trennung ist ausgeschlossen" (match given with
      | .yes => .no | .no | .unknown => .unknown | .disputed => .disputed) refs
  | .unknown => gap "Eigentumszuordnung des Erzeugnisses oder Bestandteils im Trennungszeitpunkt ist offen" refs
  | .disputed => premise "Eigentumszuordnung im Trennungszeitpunkt ist streitig" .disputed refs

private def EncumberedChattel.detachedScope (a : EncumberedChattel) (s : ActiveSecurity) : Guard :=
  let refs := [separatePartSource]
  match a.origin with
  | .detached separated classified title => .all [a.common s refs,
      separated.seen s.mortgage.asOf "Erzeugnis oder Bestandteil ist von diesem Grundstück getrennt" refs,
      ordered separated a.attachedSince false refs,
      premise "Abgetrennte Sache ist rechtlich Erzeugnis oder sonstiger Bestandteil des Grundstücks" classified refs,
      title.noSpecialThirdOwner s.mortgage]
  | .accessory .. => .bottom
  | .unknown => gap "Ob ein Erzeugnis oder sonstiger Bestandteil vom Grundstück getrennt wurde" refs
  | .disputed => premise "Anknüpfung als getrenntes Erzeugnis oder Bestandteil ist streitig" .disputed refs

private def EncumberedChattel.accessoryScope (a : EncumberedChattel) (s : ActiveSecurity) : Guard :=
  let refs := [accessorySource]
  match a.origin with
  | .accessory qualified acquired => .all [a.common s refs,
      premise "Die konkrete Sache ist Zubehör des belasteten Grundstücks" qualified refs,
      premise "Die Zubehörsache ist in das Eigentum des Grundstückseigentümers gelangt" acquired refs]
  | .detached .. => .bottom
  | .unknown => gap "Zubehöreigenschaft des Gegenstands" refs
  | .disputed => premise "Zubehöreigenschaft des Gegenstands ist streitig" .disputed refs

def chattelScopeRules (s : ActiveSecurity) (a : EncumberedChattel) : List (Branch String) :=
  [branch "1120-detached-product-or-part-covered" [separatePartSource] a.item.id
      "Die Hypothek erstreckt sich im geprüften Ausgangszustand auf das getrennte Erzeugnis oder den Bestandteil."
      (a.detachedScope s) (occurrenceTick a.attachedSince),
   branch "1120-owner-acquired-accessory-covered" [accessorySource] a.item.id
      "Die Hypothek erstreckt sich im geprüften Ausgangszustand auf das in das Eigentum des Grundstückseigentümers gelangte Zubehör."
      (a.accessoryScope s) (occurrenceTick a.attachedSince)]

structure ChattelAlienation where
  item : String
  newOwner : String
  event : Observation := .unknown
  legallyEffectiveOtherwise : Evidence := .unknown
  deriving Repr

structure ChattelRemoval where
  item : String
  land : String
  actor : String
  event : Observation := .unknown
  physicallyRemoved : Evidence := .unknown
  temporary : Evidence := .unknown
  deriving Repr

structure OrdinaryManagement where
  separationProper : Evidence := .unknown
  accessoryEnded : Observation := .unknown
  accessoryEndedByProperManagement : Evidence := .unknown
  deriving Repr

structure ChattelChanges where
  transfer : ChattelAlienation
  removal : ChattelRemoval
  management : OrdinaryManagement := {}
  seizure : SeizureHistory := .unknown
  acquirerGoodFaithAtRemovalRegardingSeizure : Evidence := .unknown
  deriving Repr

private def ChattelAlienation.guard (a : ChattelAlienation) (s : ActiveSecurity) (item : String) (refs : List String) : Guard := .all [
  .check "Veräußerung betrifft diese Sache und einen bezeichneten Erwerber" (a.item == item && !a.newOwner.isEmpty),
  a.event.seen s.mortgage.asOf "Veräußerung ist tatsächlich erfolgt" refs,
  premise "Veräußerung ist abgesehen von der geprüften Hypothekenhaftung rechtlich wirksam" a.legallyEffectiveOtherwise refs]

private def ChattelRemoval.guard (r : ChattelRemoval) (s : ActiveSecurity) (item : String) (refs : List String) : Guard := .all [
  .check "Entfernung betrifft dieselbe Sache und dasselbe Grundstück" (r.item == item && r.land == s.mortgage.land.id && !r.actor.isEmpty),
  r.event.seen s.mortgage.asOf "Konkretes Verbringen ist tatsächlich erfolgt" refs,
  premise "Sache ist vom Grundstück entfernt worden" r.physicallyRemoved refs]

private def maxObserved (a b : Observation) : Observation :=
  match a, b with
  | .occurred first, .occurred second => .occurred (if first.noLaterThan second then second else first)
  | .disputed, _ | _, .disputed => .disputed
  | .absent, _ | _, .absent => .absent
  | _, _ => .unknown

def chattelReleaseRules (s : ActiveSecurity) (a : EncumberedChattel) (c : ChattelChanges) : List (Branch String) :=
  let m := s.mortgage
  let item := a.item.id
  let refs := [removalSource, mortgageFaithSource, seizureFaithSource]
  let earlierScope := Guard.any [a.detachedScope s, a.accessoryScope s]
  let alienated := c.transfer.guard s item refs
  let removed := c.removal.guard s item refs
  let both := maxObserved c.transfer.event c.removal.event
  let prerequisites := Guard.all [earlierScope, alienated, removed, ordered a.attachedSince both false refs]
  let release := Guard.all [prerequisites, c.seizure.beforeSeizure m item both [removalSource]]
  let earlierTransfer := Guard.all [prerequisites, ordered a.attachedSince c.transfer.event false refs,
    ordered c.transfer.event c.removal.event true refs]
  let acquiredRemoved := Guard.all [earlierTransfer,
    .check "Die Sache wird gerade durch den Erwerber entfernt" (c.removal.actor == c.transfer.newOwner),
    match c.seizure with
    | .first e => e.withDate m item [seizureFaithSource]
        (fun time => ordered (.occurred time) c.removal.event true [seizureFaithSource])
    | .noneThrough .. => .bottom
    | .unknown => gap "Eine frühere Beschlagnahme der Sache zugunsten dieses Gläubigers" [seizureFaithSource]
    | .disputed => premise "Frühere Beschlagnahme ist streitig" .disputed [seizureFaithSource]]
  let goodFaith := premise "Erwerber ist bei der Entfernung im Hinblick auf die Beschlagnahme gutgläubig"
    c.acquirerGoodFaithAtRemovalRegardingSeizure [seizureFaithSource]
  let partManagement := Guard.all [a.detachedScope s, removed,
    ordered a.attachedSince c.removal.event false [properPartSource],
    premise "Das Trennen genau dieses Erzeugnisses oder Bestandteils liegt im Rahmen ordnungsmäßiger Wirtschaft"
      c.management.separationProper [properPartSource],
    c.seizure.beforeSeizure m item c.removal.event [properPartSource]]
  let temporary := premise "Entfernung erfolgt zu einem vorübergehenden Zweck" c.removal.temporary [temporarySource]
  let accessoryManagement := Guard.all [a.accessoryScope s,
    c.management.accessoryEnded.seen m.asOf "Zubehöreigenschaft ist rechtlich tatsächlich aufgehoben" [properAccessorySource],
    ordered a.attachedSince c.management.accessoryEnded false [properAccessorySource],
    premise "Aufhebung genau dieser Zubehöreigenschaft erfolgt innerhalb ordnungsmäßiger Wirtschaft"
      c.management.accessoryEndedByProperManagement [properAccessorySource],
    c.seizure.beforeSeizure m item c.management.accessoryEnded [properAccessorySource]]
  [branch "1121-released-by-transfer-and-removal-before-seizure" [removalSource] item
      "Nach wirksamer Veräußerung und Entfernung vor Beschlagnahme ist die Sache vom Haftungsverband frei." release
      (occurrenceTick both),
   branch "1121-no-reliance-on-mortgage-good-faith" [mortgageFaithSource] item
      "Der Erwerber kann bei Veräußerung vor Entfernung aus Gutgläubigkeit über die Hypothek keinen Schutz herleiten."
      earlierTransfer (occurrenceTick c.transfer.event),
   branch "1121-prior-seizure-effective-against-acquirer" [seizureFaithSource] item
      "Die frühere Beschlagnahme wirkt gegenüber dem selbst entfernenden Erwerber, dessen guter Glaube an ihr Ausbleiben verneint ist."
      (.all [acquiredRemoved, .deny goodFaith]) (occurrenceTick c.removal.event),
   branch "1121-prior-seizure-ineffective-against-good-faith-acquirer" [seizureFaithSource] item
      "Die frühere Beschlagnahme wirkt gegenüber diesem im maßgeblichen Zeitpunkt gutgläubig entfernenden Erwerber nicht."
      (.all [acquiredRemoved, goodFaith]) (occurrenceTick c.removal.event),
   branch "1122-properly-separated-and-permanently-removed-part-released" [properPartSource, temporarySource] item
      "Das ordnungsmäßig getrennte Stück ist durch rechtzeitige, nicht nur vorübergehende Entfernung frei geworden."
      (.all [partManagement, .deny temporary]) (occurrenceTick c.removal.event),
   branch "1122-temporary-removal-blocks-this-release" [temporarySource] item
      "Die nur vorübergehende Entfernung reicht für den Befreiungsweg nach § 1122 Absatz 1 nicht aus."
      (.all [partManagement, temporary]) (occurrenceTick c.removal.event),
   branch "1122-accessory-status-properly-ended-before-seizure" [properAccessorySource] item
      "Das Zubehörstück ist durch rechtzeitige, ordnungsmäßige Aufhebung der Zubehöreigenschaft von der Haftung frei."
      accessoryManagement (occurrenceTick c.management.accessoryEnded)]

inductive RentKind where
  | rent | lease | other | unknown | disputed
  deriving Repr

structure CalendarMonth where
  year : Std.Time.Year.Offset
  month : Std.Time.Month.Ordinal
  deriving Repr

def CalendarMonth.including (day : Deadlines.Date) : CalendarMonth := ⟨day.year, day.month⟩

def CalendarMonth.firstDay (month : CalendarMonth) : Deadlines.Date :=
  Std.Time.PlainDate.ofYearMonthDayClip month.year month.month 1

def CalendarMonth.notLater (a b : CalendarMonth) : Bool := (compare a.firstDay b.firstDay).isLE

def followingMonthAllowed (seizureDate : Deadlines.Date) : Bool := 15 < seizureDate.day.val

def permittedRentMonth (seizureDate : Deadlines.Date) : CalendarMonth :=
  CalendarMonth.including (if followingMonthAllowed seizureDate then seizureDate.addMonthsClip 1 else seizureDate)

structure RentTranche where
  id : String
  mortgage : String
  land : String
  contract : String
  lessor : String
  tenant : String
  kind : RentKind
  month : CalendarMonth
  coveredMonthPortionEstablished : Evidence := .unknown
  contractAndClaimEstablished : Evidence := .unknown
  due : Observation := .unknown
  payableInAdvance : Evidence := .unknown
  deriving Repr

def RentTranche.covered (r : RentTranche) (s : ActiveSecurity) : Guard :=
  let m := s.mortgage
  .all [s.guard,
    .check "Miet- oder Pachtanspruch bezeichnet denselben Belastungsgegenstand sowie konkrete Vertragsparteien"
      (!r.id.isEmpty && r.land == m.land.id && r.mortgage == m.id && !r.contract.isEmpty && !r.lessor.isEmpty &&
        !r.tenant.isEmpty && r.lessor != r.tenant),
    premise "Forderung stammt aus der belegten Vermietung oder Verpachtung des konkret belasteten Grundstücks"
      r.contractAndClaimEstablished [rentSource],
    premise "Genau der bezeichnete Teil der Forderung ist dem angegebenen Kalendermonat zugeordnet"
      r.coveredMonthPortionEstablished [rentSource],
    premise "Es handelt sich um Miete oder Pacht im gesetzlichen Sinn" (match r.kind with
      | .rent | .lease => .yes | .other => .no | .unknown => .unknown | .disputed => .disputed) [rentSource]]

def oneYearAfterDue : Observation → Deadline
  | .disputed => .disputed
  | .absent | .unknown => .unknown
  | .occurred time =>
    match (Deadlines.evaluate .statute (.period time.day .event (.years 1) .other) []).firstAfter? with
    | some boundary => .known boundary
    | none => .unknown

private def SeizureHistory.withinRentWindow (h : SeizureHistory) (m : MortgageRef) (r : RentTranche)
    (refs : List String) : Guard :=
  match h with
  | .first e => e.withDate m r.id refs (fun time =>
      .check "Die Miet- oder Pachttranche liegt spätestens im gesetzlich geschützten Kalendermonat"
        (r.month.notLater (permittedRentMonth time.day)))
  | .noneThrough through checked => .all [
      (match checked with
      | .no => gap "Eine frühere Beschlagnahme ist für diese Tranche nicht vollständig geprüft" refs
      | value => premise "Bis zum bezeichneten Datum ist keine Beschlagnahme dieser Tranche belegt" value refs),
      if through.noLaterThan m.asOf && r.month.notLater (permittedRentMonth through.day) then .top
      else gap "Verbleibende Zuordnung einer künftigen Tranche zum Monat einer möglichen Beschlagnahme" refs]
  | .unknown => gap "Maßgeblicher Monat einer Beschlagnahme der Miet- oder Pachtforderung" refs
  | .disputed => premise "Beschlagnahmezeit und gesetzlicher Monatsbereich sind streitig" .disputed refs

private def SeizureHistory.afterFifteenthForNextMonth (h : SeizureHistory) (m : MortgageRef) (r : RentTranche)
    (refs : List String) : Guard :=
  match h with
  | .first e => e.withDate m r.id refs (fun time =>
      .check "Beschlagnahme erfolgt nach dem 15. und die Tranche gehört zum unmittelbar folgenden Kalendermonat"
        (followingMonthAllowed time.day && !(r.month.notLater (CalendarMonth.including time.day)) &&
          r.month.notLater (CalendarMonth.including (time.day.addMonthsClip 1))))
  | .noneThrough .. => .bottom
  | .unknown => gap "Tag der Beschlagnahme und Zugehörigkeit zum folgenden Monat" refs
  | .disputed => premise "Streitige Zuordnung zur Ausnahme für den Folgemonat" .disputed refs

def rentScopeRules (s : ActiveSecurity) (r : RentTranche) (history : SeizureHistory) : List (Branch String) :=
  let m := s.mortgage
  let refs := [rentMaturitySource]
  let endOfYear := oneYearAfterDue r.due
  let threshold := Guard.all [r.covered s,
    r.due.seen m.asOf "Genau diese Miet- oder Pachtforderung ist fällig" refs,
    endOfYear.elapsed m.asOf refs, history.beforeSeizure m r.id endOfYear.observation refs false]
  let prepaid := premise "Die Miete oder Pacht ist für diese Tranche im Voraus zu entrichten" r.payableInAdvance [prepaidRentSource]
  let within := history.withinRentWindow m r [prepaidRentSource, nextMonthReleaseSource]
  [branch "1123-rent-or-lease-claim-covered" [rentSource] r.id
      "Die Hypothek erfasst die bezeichnete Miet- oder Pachtforderung im Ausgangszustand." (r.covered s),
   branch "1123-rent-released-one-year-after-maturity" [rentMaturitySource, prepaidRentSource] r.id
      "Die fällige Tranche wurde nach Ablauf eines Jahres ohne rechtzeitige Beschlagnahme im geprüften Monatsumfang frei."
      (.all [threshold, .any [.deny prepaid, within]]) (occurrenceTick endOfYear.observation),
   branch "1123-prepaid-later-tranche-excluded-from-release" [prepaidRentSource] r.id
      "Die Vorauszahlungs-Tranche für einen späteren Monat fällt außerhalb des Befreiungsumfangs."
      (.all [threshold, prepaid, .deny within]) (occurrenceTick endOfYear.observation),
   branch "1123-prepaid-next-month-eligible-for-release" [nextMonthReleaseSource] r.id
      "Der unmittelbar folgende Monat ist wegen Beschlagnahme nach dem 15. in die Jahresbefreiung einbezogen."
      (.all [threshold, prepaid, history.afterFifteenthForNextMonth m r [nextMonthReleaseSource]])
      (occurrenceTick endOfYear.observation)]

inductive RentDispositionKind where
  | collected
  | assigned (assignee : String)
  | acquiredRight (thirdParty right : String)
  | landSoldWithoutClaim (buyer : String) (effectiveLandTransfer : Evidence) (claimRetained : Evidence)
  | other | unknown | disputed
  deriving Repr

structure RentDisposition where
  id : String
  claim : String
  contract : String
  land : String
  actor : String
  event : Observation := .unknown
  kind : RentDispositionKind
  lawfullyEffectiveApartFromMortgage : Evidence := .unknown
  includesThisTranche : Evidence := .unknown
  deriving Repr

private def RentDisposition.subjectGuard (d : RentDisposition) (r : RentTranche) (refs : List String) : Guard :=
  .all [.check "Einziehung oder Verfügung gehört zu genau dieser Forderung und ihrem Vertrags- und Grundstücksbezug"
      (!d.id.isEmpty && d.claim == r.id && d.contract == r.contract && d.land == r.land && !d.actor.isEmpty),
    premise "Der Umfang dieses Vorgangs umfasst den konkret geprüften Forderungsteil" d.includesThisTranche refs,
    premise "Einziehung oder sonstige Verfügung sind im übrigen Rechtsverhältnis wirksam"
      d.lawfullyEffectiveApartFromMortgage refs]

private def RentDisposition.landSale (d : RentDisposition) (r : RentTranche) : Guard :=
  let refs := [rentRetainedSource]
  match d.kind with
  | .landSoldWithoutClaim buyer changed retaining => .all [
      .check "Der Erwerber des mit dem Miet- oder Pachtanspruch verbundenen Grundstücks ist eine bezeichnete andere Person"
        (!buyer.isEmpty && buyer != r.lessor),
      premise "Eigentum an genau diesem vermieteten oder verpachteten Grundstück ist wirksam übertragen" changed refs,
      premise "Die konkret bezeichnete Forderung wurde vom Grundstückserwerb ausgenommen" retaining refs]
  | .unknown => gap "Ob Grundstück ohne diese Forderung veräußert wurde" refs
  | .disputed => premise "Isolierte Veräußerung des Grundstücks ist streitig" .disputed refs
  | _ => .bottom

private def RentDisposition.qualifies (d : RentDisposition) (r : RentTranche) : Guard :=
  let refs := [priorRentActSource]
  match d.kind with
  | .collected | .other => .top
  | .assigned assignee => .check "Forderungsübertragung betrifft einen bezeichneten Dritten" (!assignee.isEmpty && assignee != r.lessor)
  | .acquiredRight third right => .check "Das vom Dritten erworbene Recht an der Forderung ist bestimmt"
      (!third.isEmpty && third != r.lessor && !right.isEmpty)
  | .landSoldWithoutClaim .. => d.landSale r
  | .unknown => gap "Art der Einziehung oder anderweitigen Verfügung" refs
  | .disputed => premise "Verfügungsart über Miete oder Pacht ist streitig" .disputed refs

private def RentDisposition.beforeSeizure (d : RentDisposition) (s : ActiveSecurity) (r : RentTranche)
    (history : SeizureHistory) : Guard :=
  let refs := [priorRentActSource]
  .all [r.covered s, d.subjectGuard r refs, d.qualifies r,
    d.event.seen s.mortgage.asOf "Rechtlich einschlägige Einziehung oder Verfügung ist tatsächlich erfolgt" refs,
    history.beforeSeizure s.mortgage r.id d.event refs]

def RentDisposition.effectiveAgainstMortgage (d : RentDisposition) (s : ActiveSecurity) (r : RentTranche)
    (history : SeizureHistory) : Guard :=
  .all [d.beforeSeizure s r history, history.withinRentWindow s.mortgage r [futureRentBarSource, futureRentExceptionSource]]

def RentDisposition.blockedByLaterPeriod (d : RentDisposition) (s : ActiveSecurity) (r : RentTranche)
    (history : SeizureHistory) : Guard :=
  .all [d.beforeSeizure s r history, .deny (history.withinRentWindow s.mortgage r [futureRentBarSource, futureRentExceptionSource])]

def RentDisposition.collection (d : RentDisposition) : Guard :=
  match d.kind with
  | .collected => .top
  | .unknown => gap "Die Verfügung war eine Einziehung der Miet- oder Pachtforderung" [priorRentActSource]
  | .disputed => premise "Einziehung ist streitig" .disputed [priorRentActSource]
  | _ => .bottom

def rentDispositionRules (s : ActiveSecurity) (r : RentTranche) (d : RentDisposition) (history : SeizureHistory) : List (Branch String) :=
  let whenAct := occurrenceTick d.event
  let effect := d.effectiveAgainstMortgage s r history
  let assigned := match d.kind with
    | .assigned _ => .top
    | .landSoldWithoutClaim .. => d.landSale r
    | .unknown => gap "Übertragung der Forderung oder gleichgestellte Grundstücksveräußerung" [rentAssignedSource]
    | .disputed => premise "Forderungsübertragung ist streitig" .disputed [rentAssignedSource]
    | _ => .bottom
  let laterRight := match d.kind with
    | .acquiredRight third right => Guard.check "Dritter und betroffenes Recht sind identifiziert" (!third.isEmpty && !right.isEmpty)
    | .unknown => gap "Dritter hat ein Recht an genau dieser Forderung erworben" [rentThirdRankSource]
    | .disputed => premise "Drittrecht an der Forderung ist streitig" .disputed [rentThirdRankSource]
    | _ => .bottom
  [branch "1124-rent-disposition-effective-to-mortgage-creditor" [priorRentActSource] r.id
      "Die zuvor erfolgte Einziehung oder Verfügung wirkt im geprüften Umfang gegenüber dem Hypothekengläubiger."
      effect whenAct,
   branch "1124-assignment-ends-liability" [rentAssignedSource] r.id
      "Die gegenüber dem Hypothekengläubiger wirksame Übertragung oder ihr gleichgestellte Grundstücksveräußerung beendet die Haftung der Tranche."
      (.all [effect, assigned]) whenAct,
   branch "1124-third-party-right-ranks-before-mortgage" [rentThirdRankSource] r.id
      "Das konkrete Recht des Dritten an der Tranche hat im geprüften Umfang Vorrang vor der Hypothek."
      (.all [effect, laterRight]) whenAct,
   branch "1124-future-tranche-disposition-ineffective" [futureRentBarSource] r.id
      "Die Verfügung über die außerhalb der gesetzlichen Monatsgrenze liegende Tranche ist gegenüber dem Hypothekengläubiger unwirksam."
      (d.blockedByLaterPeriod s r history),
   branch "1124-after-fifteenth-protects-next-month" [futureRentExceptionSource] r.id
      "Nach Beschlagnahme nach dem 15. wahrt die frühere Verfügung ihre Wirkung auch für die Tranche des Folgemonats."
      (.all [effect, history.afterFifteenthForNextMonth s.mortgage r [futureRentExceptionSource]]) whenAct,
   branch "1124-land-sale-without-rent-equivalent-to-assignment" [rentRetainedSource] r.id
      "Die wirksame Veräußerung ohne diese Miet- oder Pachtforderung ist als Verfügungsart der Forderungsübertragung gleichgestellt."
      (.all [r.covered s, d.subjectGuard r [rentRetainedSource], d.landSale r,
        d.event.seen s.mortgage.asOf "Veräußerung des Grundstücks ohne diese Forderung ist vollzogen" [rentRetainedSource]]) whenAct]

private def has (rules : List (Branch String)) (id : String) : Bool :=
  rules.any fun b => b.id == id && b.supported

private def refuted (rules : List (Branch String)) (id : String) : Bool :=
  rules.any fun b => b.id == id && b.guard.established false

private def openBy (rules : List (Branch String)) (id : String) : Bool :=
  rules.any fun b => b.id == id && !b.supported && !(b.guard.established false)

private def supportedTime (rules : List (Branch String)) (id : String) : Option Tick :=
  (rules.find? (fun b => b.id == id && b.supported)).bind (·.eventAt)

private def onDay (year : Std.Time.Year.Offset) (month : Std.Time.Month.Ordinal) (date : Std.Time.Day.Ordinal) : Moment :=
  ⟨Std.Time.PlainDate.ofYearMonthDayClip year month date, 0⟩

private def on26 (month : Std.Time.Month.Ordinal) (day : Std.Time.Day.Ordinal) : Observation :=
  .occurred (onDay 2026 month day)

private def on27 (month : Std.Time.Month.Ordinal) (day : Std.Time.Day.Ordinal) : Observation :=
  .occurred (onDay 2027 month day)

private def tick (t : Moment) : Tick := t.tick?.getD 0

private def money (cents : Nat) : Money := ⟨cents, "EUR-Cent"⟩

private def recorded (value : α) : PerformanceBreach.Record α := ⟨some value, .yes⟩

private def plot : MortgageRef := {
  id := "Hypothek H"
  land := ⟨"Grundstück G", .land⟩
  owner := "Helene"
  creditor := "Anton"
  securedClaim := "Zahlungsforderung F"
  normApplicable := .yes
  asOf := onDay 2027 6 30 }

private def claim : SecuredClaim := {
  id := plot.securedClaim
  creditor := plot.creditor
  debtor := "Nina"
  principal := money 10000000
  stageAtConstitution := .current
  identifiedMonetaryClaimEstablished := .yes
  arisen := on26 3 2
  continuesAtAssessment := .yes
  interest := .interest ⟨4, 1⟩
  sideCharges := .none }

private def registeredAct (id : String) (operation : LandRegisterTransactions.Operation)
    (holder other : String) (agreementAt registeredAt : Moment) : AgreementFacts := {
  matter := ⟨id, plot.land.id, holder, other, "Grundbuchamt G", .yes, tick plot.asOf⟩
  operation := operation
  agreement := recorded ⟨⟨"Dingliche Einigung", tick agreementAt, .yes⟩, id, operation, holder, other, .yes, .yes⟩
  registration := recorded ⟨⟨"Grundbuchvermerk", tick registeredAt, .yes⟩, id, "Grundbuchamt G", .entry, .yes⟩
  statuteOtherwiseProvides := .no
  agreementContinuingAtCompletion := .yes }

private def initialAct : AgreementFacts := registeredAct "Bestellung H" (.burdenLand plot.id) plot.owner plot.creditor
  (onDay 2026 3 4) (onDay 2026 3 8)

private def registeredFields : RegistrationDetails :=
  ⟨initialAct.matter.id, .stated claim.creditor, .stated claim.principal, .stated ⟨4, 1⟩, .unknown, .directly claim.id⟩

private def book : Formation := ⟨plot, .whole, claim, initialAct, registeredFields, .book .yes⟩
private def letter : Formation := { book with form := .letter .yes }
private def future : Formation := { letter with claim := { claim with
  stageAtConstitution := .future
  specialStageAtConstitutionProved := .yes
  arisen := .absent
  continuesAtAssessment := .no } }
private def conditionLater : Formation := { letter with claim := { claim with
  stageAtConstitution := .conditional
  specialStageAtConstitutionProved := .yes
  arisen := on26 4 25 } }
private def permittedGbo : SpecialBooking := ⟨.yes, .yes, .yes, .yes⟩
private def gboShare : Formation := { book with portion := .speciallyBookedShare "Dienender Anteil 1/4" permittedGbo }
private def ownerShare : Formation := { book with portion := .coOwnerShare "Miteigentumsanteil 1/4" .yes }
private def authorized : Formation := { book with details := { registeredFields with
  description := .authorization "Bewilligung B" claim.id .yes } }
private def additional : Formation := { book with
  claim := { claim with sideCharges := .payable "Satzungsgebühr" none }
  details := { registeredFields with sideCharges := .articles ⟨"Satzung K", claim.id, "Satzungsgebühr", .yes, .yes, .yes, .yes⟩ } }
private def noInterestEntry : Formation := { authorized with details := { authorized.details with interest := .absent } }
private def incompleteArticles : Formation := { additional with details := { additional.details with
  sideCharges := .articles ⟨"Satzung K", claim.id, "Satzungsgebühr", .yes, .unknown, .yes, .yes⟩ } }
private def noPrincipalEntry : Formation := { authorized with details := { authorized.details with principal := .absent } }

private def convert : LetterConversion := {
  direction := .exclude
  transaction := registeredAct "Formänderung H" (.changeContent plot.id) plot.creditor plot.owner
    (onDay 2026 6 4) (onDay 2026 6 8)
  burdens := ⟨[], .yes⟩
  formBeforeChangeEstablished := .yes
  legalMortgageImmediatelyBeforeChange := .yes
  interveningRestrictionClearedUnder878 := .yes }

private def delivered : LetterAct := ⟨"Hypothekenbrief B", plot.id, plot.land.id, plot.owner, plot.creditor,
  on26 3 20, .yes, .yes, .byOwner .yes⟩
private def alreadyHad : LetterAct := { delivered with method := .alreadyPossessed .yes }
private def leftWithOwner : LetterAct := { delivered with method := .indirectPossession .yes .yes }
private def thirdHad : LetterAct := { delivered with method := .assignmentOfReturn "Depot D" .yes .yes }
private def throughRegistry : LetterAct := { delivered with
  event := on26 3 4
  method := .accessAtRegister initialAct.matter.registry .yes
  paperIssuedForThisMortgage := .no }
private def possession : LetterPossession := ⟨delivered.paper, plot.id, plot.creditor, on26 3 24, .yes, .yes, .no⟩

private def security : ActiveSecurity := ⟨plot, on26 3 8, .yes, .yes⟩
private def interestIncident : SecuredIncident := ⟨"Gesetzlicher Zins Z", plot.land.id, plot.id, claim.id,
  some (money 10000), on26 7 3, .statutoryInterest, .yes⟩
private def noticeIncident : SecuredIncident := { interestIncident with id := "Kündigungskosten K", kind := .noticeCosts }
private def realizationIncident : SecuredIncident := { interestIncident with id := "Verfolgungskosten V", kind := .realizationCosts }
private def increase : RankedModification := ⟨plot.id, claim.id, "Altbelastung Q", "Eva", some .equal, .yes,
  .extendInterest (.interest ⟨4, 1⟩) ⟨5, 1⟩⟩

private def fruits : EncumberedChattel := ⟨⟨"Holz X", .movable⟩, plot.land.id, plot.id,
  .detached (on26 5 5) .yes .parcelOwner, on26 5 5, .yes⟩
private def thirdProduct : EncumberedChattel := { fruits with
  origin := .detached (on26 5 5) .yes (.thirdUnder954To957 "Forstberechtigte B" .ownRight .yes) }
private def accessory : EncumberedChattel := { fruits with
  item := ⟨"Sägeanlage X", .movable⟩
  attachedSince := on26 4 5
  origin := .accessory .yes .yes }
private def sale : ChattelAlienation := ⟨fruits.item.id, "Käuferin U", on26 5 6, .yes⟩
private def removed : ChattelRemoval := ⟨fruits.item.id, plot.land.id, sale.newOwner, on26 5 8, .yes, .no⟩
private def noSale : ChattelAlienation := { sale with event := .absent, legallyEffectiveOtherwise := .no }
private def seized (subject : String) (whenSeized : Moment) : SeizureEvent :=
  ⟨"Beschlag " ++ subject, plot.id, plot.creditor, subject, whenSeized, .yes, .yes⟩
private def beforeAttachment : ChattelChanges := ⟨sale, removed, {}, .first (seized fruits.item.id (onDay 2026 5 10)), .no⟩
private def betweenSaleAndRemoval : ChattelChanges := { beforeAttachment with seizure := .first (seized fruits.item.id (onDay 2026 5 7)) }
private def noSeizure : SeizureHistory := .noneThrough plot.asOf .yes
private def managedPart : ChattelChanges := ⟨noSale, removed, ⟨.yes, .absent, .no⟩, noSeizure, .unknown⟩
private def managedAccessory : ChattelChanges := {
  transfer := { noSale with item := accessory.item.id }
  removal := { removed with item := accessory.item.id, event := .absent, physicallyRemoved := .no }
  management := ⟨.unknown, on26 5 7, .yes⟩
  seizure := noSeizure }
private def unrelatedEarlyAccessorySeizure : ChattelChanges := { managedAccessory with
  seizure := .first (seized "Fremde Anlage" (onDay 2026 5 4)) }

private def rent : RentTranche := {
  id := "Mietforderung Juni: Teil J"
  mortgage := plot.id
  land := plot.land.id
  contract := "Mietvertrag M"
  lessor := plot.owner
  tenant := "Lia"
  kind := .rent
  month := ⟨2027, 6⟩
  coveredMonthPortionEstablished := .yes
  contractAndClaimEstablished := .yes
  due := on27 6 1
  payableInAdvance := .yes }
private def earlyDueRent : RentTranche := { rent with due := on26 4 12 }
private def rentOn15 : SeizureHistory := .first (seized rent.id (onDay 2027 5 15))
private def rentOn16 : SeizureHistory := .first (seized rent.id (onDay 2027 5 16))
private def rentBeforeAnniversary : SeizureHistory := .first (seized rent.id (onDay 2027 4 12))
private def rentAtAnniversaryCutoff : SeizureHistory := .first (seized rent.id (onDay 2027 4 13))
private def unrelatedEarlyRentSeizure : SeizureHistory :=
  .first (seized "Forderung aus anderem Mietverhältnis" (onDay 2027 4 2))
private def collected : RentDisposition := ⟨"Einziehung E", rent.id, rent.contract, rent.land, rent.lessor,
  on27 4 17, .collected, .yes, .yes⟩
private def assigned : RentDisposition := { collected with id := "Abtretung A", kind := .assigned "Dritte T" }
private def thirdRentRight : RentDisposition := { collected with
  id := "Drittrecht D"
  kind := .acquiredRight "Dritte T" "Sicherheit S" }
private def landSoldButRentRetained : RentDisposition := { collected with
  id := "Grundstückserwerb E"
  kind := .landSoldWithoutClaim "Elif" .yes .yes }

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
theorem futureSecurityAndPresentAcquisitionAreDistinct :
    has (formationRules future [delivered]) "1113-future-or-conditional-claim-can-be-secured" = true ∧
    has (formationRules future [delivered]) "1113-registered-security-basis" = true ∧
    refuted (formationRules future [delivered]) "1117-creditor-acquisition-physical" = true ∧
    has (formationRules conditionLater [delivered]) "1117-creditor-acquisition-physical" = true ∧
    (supportedTime (formationRules conditionLater [delivered]) "1117-creditor-acquisition-physical" ==
      occurrenceTick conditionLater.claim.arisen) = true ∧
    has (formationRules book []) "1117-book-mortgage-creditor-acquisition" = true ∧
    refuted (formationRules { book with form := .book .no } []) "1117-book-mortgage-creditor-acquisition" = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem fractionsAndRegisterContentKeepTheirOwnRequirements :
    has (formationRules ownerShare []) "1114-qualified-fraction-mortgageable" = true ∧
    has (formationRules gboShare []) "1114-qualified-fraction-mortgageable" = true ∧
    refuted (formationRules { book with portion := .physicalArea } []) "1114-qualified-fraction-mortgageable" = true ∧
    refuted (formationRules { book with portion := .speciallyBookedShare "Anteil" { permittedGbo with bookingOfShareUnderGbo3_5 := .no } } [])
      "1113-registered-security-basis" = true ∧
    has (formationRules authorized []) "1115-claim-described-by-authorization" = true ∧
    refuted (formationRules noInterestEntry []) "1113-registered-security-basis" = true ∧
    refuted (formationRules noPrincipalEntry []) "1113-registered-security-basis" = true ∧
    has (formationRules additional []) "1115-institution-articles-describe-side-charge" = true ∧
    openBy (formationRules incompleteArticles []) "1115-institution-articles-describe-side-charge" = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem letterFormAndHandoverPathsHaveIndependentEvidence :
    has (formationRules letter []) "1116-issue-mortgage-letter" = true ∧
    has (letterConversionRules plot convert) "1116-later-exclusion-of-letter" = true ∧
    has (letterConversionRules plot { convert with direction := .lift }) "1116-lifting-of-letter-exclusion" = true ∧
    openBy (letterConversionRules plot { convert with burdens := ⟨[], .no⟩ }) "1116-later-exclusion-of-letter" = true ∧
    has (formationRules letter [delivered]) "1117-creditor-acquisition-physical" = true ∧
    has (formationRules letter [alreadyHad]) "1117-creditor-acquisition-existing-possession" = true ∧
    has (formationRules letter [leftWithOwner]) "1117-creditor-acquisition-possessory-relationship" = true ∧
    has (formationRules letter [thirdHad]) "1117-creditor-acquisition-assignment-of-return" = true ∧
    has (formationRules letter [throughRegistry]) "1117-creditor-acquisition-claim-at-register" = true ∧
    refuted (formationRules letter [{ delivered with event := on26 3 6 }]) "1117-creditor-acquisition-physical" = true ∧
    refuted (formationRules letter [{ delivered with receiver := "Unbeteiligte X" }]) "1117-creditor-acquisition-physical" = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem possessionPresumptionSupportsAcquisitionWithoutInventedDate :
    has (formationRules letter [] (some possession)) "1117-letter-possession-presumes-delivery" = true ∧
    has (formationRules letter [] (some possession)) "1117-mortgage-acquisition-by-unrebutted-presumption" = true ∧
    supportedTime (formationRules letter [] (some possession)) "1117-mortgage-acquisition-by-unrebutted-presumption" = none ∧
    openBy (formationRules letter [] (some { possession with possessed := on26 3 6 }))
      "1117-mortgage-acquisition-by-unrebutted-presumption" = true ∧
    refuted (formationRules letter [] (some { possession with rebuttalEstablished := .yes }))
      "1117-mortgage-acquisition-by-unrebutted-presumption" = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem securedIncidentsAndRankedChangesAreLimited :
    has (incidentRules security interestIncident) "1118-land-liable-for-statutory-interest" = true ∧
    has (incidentRules security noticeIncident) "1118-land-liable-for-notice-costs" = true ∧
    has (incidentRules security realizationIncident) "1118-land-liable-for-realization-costs" = true ∧
    refuted (incidentRules security { realizationIncident with securedClaim := "Andere Forderung" })
      "1118-land-liable-for-realization-costs" = true ∧
    has (modificationRules security increase) "1119-interest-increase-needs-no-ranked-consent" = true ∧
    refuted (modificationRules security { increase with operation := .extendInterest (.interest ⟨5, 1⟩) ⟨6, 1⟩ })
      "1119-interest-increase-needs-no-ranked-consent" = true ∧
    refuted (modificationRules security { increase with rankAsMortgageVersusOther := some .second })
      "1119-interest-increase-needs-no-ranked-consent" = true ∧
    has (modificationRules security { increase with operation := .dueTime .yes }) "1119-no-ranked-consent-for-payment-time" = true ∧
    has (modificationRules security { increase with operation := .paymentPlace .yes }) "1119-no-ranked-consent-for-payment-place" = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem chattelCoverageAndTheReleasePathsStaySeparate :
    has (chattelScopeRules security fruits) "1120-detached-product-or-part-covered" = true ∧
    refuted (chattelScopeRules security thirdProduct) "1120-detached-product-or-part-covered" = true ∧
    has (chattelScopeRules security accessory) "1120-owner-acquired-accessory-covered" = true ∧
    refuted (chattelScopeRules security { accessory with origin := .accessory .yes .no }) "1120-owner-acquired-accessory-covered" = true ∧
    has (chattelReleaseRules security fruits beforeAttachment) "1121-released-by-transfer-and-removal-before-seizure" = true ∧
    refuted (chattelReleaseRules security fruits betweenSaleAndRemoval) "1121-released-by-transfer-and-removal-before-seizure" = true ∧
    has (chattelReleaseRules security fruits betweenSaleAndRemoval) "1121-no-reliance-on-mortgage-good-faith" = true ∧
    has (chattelReleaseRules security fruits betweenSaleAndRemoval) "1121-prior-seizure-effective-against-acquirer" = true ∧
    has (chattelReleaseRules security fruits { betweenSaleAndRemoval with acquirerGoodFaithAtRemovalRegardingSeizure := .yes })
      "1121-prior-seizure-ineffective-against-good-faith-acquirer" = true ∧
    has (chattelReleaseRules security fruits managedPart) "1122-properly-separated-and-permanently-removed-part-released" = true ∧
    has (chattelReleaseRules security fruits { managedPart with removal := { removed with temporary := .yes } })
      "1122-temporary-removal-blocks-this-release" = true ∧
    has (chattelReleaseRules security accessory managedAccessory) "1122-accessory-status-properly-ended-before-seizure" = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2200000 in
theorem annualRentReleaseRespectsSeizureAndPrepaymentMonth :
    has (rentScopeRules security earlyDueRent noSeizure) "1123-rent-released-one-year-after-maturity" = true ∧
    refuted (rentScopeRules security earlyDueRent rentBeforeAnniversary) "1123-rent-released-one-year-after-maturity" = true ∧
    has (rentScopeRules security { earlyDueRent with payableInAdvance := .no } rentAtAnniversaryCutoff)
      "1123-rent-released-one-year-after-maturity" = true ∧
    has (rentScopeRules security earlyDueRent rentOn15) "1123-prepaid-later-tranche-excluded-from-release" = true ∧
    has (rentScopeRules security earlyDueRent rentOn16) "1123-prepaid-next-month-eligible-for-release" = true ∧
    refuted (rentScopeRules security rent noSeizure) "1123-rent-released-one-year-after-maturity" = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem rentDispositionsAndTheFifteenthDayBoundaryAreChecked :
    has (rentDispositionRules security rent collected rentOn15) "1124-future-tranche-disposition-ineffective" = true ∧
    has (rentDispositionRules security rent collected rentOn16) "1124-after-fifteenth-protects-next-month" = true ∧
    has (rentDispositionRules security rent assigned rentOn16) "1124-assignment-ends-liability" = true ∧
    has (rentDispositionRules security rent thirdRentRight rentOn16) "1124-third-party-right-ranks-before-mortgage" = true ∧
    has (rentDispositionRules security rent landSoldButRentRetained rentOn16) "1124-assignment-ends-liability" = true ∧
    refuted (rentDispositionRules security rent { assigned with event := on27 5 17 } rentOn16) "1124-assignment-ends-liability" = true ∧
    openBy (rentDispositionRules security rent { assigned with kind := .unknown } rentOn16) "1124-assignment-ends-liability" = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem irrelevantSeizureDatesDoNotDecideReleaseOrRent :
    openBy (chattelReleaseRules security accessory unrelatedEarlyAccessorySeizure)
      "1122-accessory-status-properly-ended-before-seizure" = true ∧
    openBy (rentScopeRules security earlyDueRent unrelatedEarlyRentSeizure)
      "1123-rent-released-one-year-after-maturity" = true ∧
    openBy (rentDispositionRules security rent collected unrelatedEarlyRentSeizure)
      "1124-rent-disposition-effective-to-mortgage-creditor" = true ∧
    openBy (rentDispositionRules security rent collected unrelatedEarlyRentSeizure)
      "1124-future-tranche-disposition-ineffective" = true := by decide

private def demo (id description : String) (findings : List (Branch String)) (issues : List String := []) : PackageCase :=
  { id := "HY-" ++ id, description, findings, asOf := plot.asOf.tick?, issues }

def package : Package where
  id := "mortgage-establishment-and-scope"
  title := "Hypothekenbestellung, Brief und Haftungsverband (§§ 1113–1124 BGB)"
  cases := [
    demo "1113-SEPARATE-DEBTOR" "Helene belastet ihr Grundstück für Antons Geldforderung gegen Nina. Die wirksame Einigung und der Inhalt der Eintragung sind belegt."
      (formationRules book []),
    demo "1113-FUTURE-CLAIM" "Die Hypothek soll eine hinreichend bestimmte künftige Forderung sichern. Diese Forderung ist bis zur Bewertung nicht entstanden."
      (formationRules future [delivered]) ["Die in § 1163 geregelte Eigentümerstellung und ihre späteren Änderungen sind rechtlich gesondert zu prüfen."],
    demo "1113-CONDITIONAL-CLAIM-ARISES-LATER" "Der Brief geht vor Bedingungseintritt an Anton. Die Forderung entsteht erst mit Bedingungseintritt im April."
      (formationRules conditionLater [delivered]),
    demo "1114-CO-OWNER-SHARE" "Bestellung an einem konkret bestimmten ideellen Miteigentumsanteil."
      (formationRules ownerShare []),
    demo "1114-GBO-SINGLE-OWNER" "Helene gehört zunächst auch das dienende Grundstück allein. Sie erklärt die Anteilsteilung und Zuordnung der ideellen Anteile. Die Buchung für den bezeichneten Anteil ist erfolgt."
      (formationRules gboShare []),
    demo "1114-GBO-NOT-BOOKED" "Die Erklärung zur Anteilsteilung ist vorhanden. Eine Buchung des bezeichneten Anteils hat nicht stattgefunden."
      (formationRules { book with portion := .speciallyBookedShare "Dienender Anteil 1/4" { permittedGbo with
        bookingOfShareUnderGbo3_5 := .no } } []),
    demo "1114-UNREGISTERED-PHYSICAL-AREA" "Die Parteien bezeichnen nur eine faktische Ecke des Grundstücks ohne selbstständigen ideellen Anteil."
      (formationRules { book with portion := .physicalArea } []),
    demo "1115-OTHER-DETAILS-FROM-AUTHORIZATION" "Gläubiger, Hauptbetrag und Zinssatz stehen im Grundbuch. Die übrige Bezeichnung dieser Forderung ergibt sich aus der wirksam einbezogenen Bewilligung."
      (formationRules authorized []),
    demo "1115-PRINCIPAL-CANNOT-BE-INCORPORATED" "Die Bewilligung nennt die Forderung. Der im Grundbuch selbst erforderliche Hauptbetrag fehlt."
      (formationRules noPrincipalEntry []),
    demo "1115-INTEREST-RATE-MISSING" "Die Forderung ist mit vier Prozent verzinslich. Der Zinssatz steht trotz wirksamer Bewilligung nicht im Grundbuch."
      (formationRules noInterestEntry []),
    demo "1115-CREDIT-INSTITUTION-ARTICLES" "Ein bezeichneter eigener Darlehensnebenbetrag ergibt sich aus der von der zuständigen Behörde öffentlich bekannt gemachten und im Grundbuch referenzierten Satzung."
      (formationRules additional []),
    demo "1115-PUBLIC-ANNOUNCEMENT-OPEN" "Der Satzungsbezug ist bestimmt. Es ist offen, ob die zuständige Behörde die Satzung öffentlich bekannt gemacht hat."
      (formationRules incompleteArticles []),
    demo "1115-OTHER-CHARGE-STATED" "Das Grundbuch nennt den positiv belegten Geldbetrag einer anderen zu entrichtenden Nebenleistung ausdrücklich."
      (formationRules { book with
        claim := { claim with sideCharges := .payable "Nebenleistung L" (some (money 8000)) }
        details := { registeredFields with sideCharges := .money (.stated (money 8000)) } } []),
    demo "1116-LETTER-ISSUED-BY-LAW" "Die Voraussetzungen der konkret geprüften Bestellung liegen vor. Der Briefausschluss ist ausdrücklich ausgeschlossen. Der Ausgabeanspruch und die spätere Übergabe sind getrennte Fragen."
      (formationRules letter []),
    demo "1116-BOOK-FORM-AGREED-AND-REGISTERED" "Einigung und Grundbucheintragung schließen die Brieferteilung wirksam aus."
      (formationRules book []),
    demo "1116-AGREEMENT-AND-REGISTER-SUBSEQUENT" "Bei bestehender Briefhypothek schließen Gläubiger und Eigentümer den Brief nachträglich aus. Die konkrete Formänderung wird mit ordnungsgemäßer Einigung eingetragen."
      (letterConversionRules plot convert),
    demo "1116-PREVIOUS-EXCLUSION-LIFTED" "Eine bestehende Buchhypothek wird durch Einigung und Eintragung mit geprüften Drittwirkungen auf die Briefform umgestellt."
      (letterConversionRules plot { convert with direction := .lift }),
    demo "1116-THIRD-RIGHTS-EXAMINATION-INCOMPLETE" "Die nachträgliche Formänderung ist eingetragen. Die Erhebung einschlägiger Drittbelastungen ist ausdrücklich unvollständig."
      (letterConversionRules plot { convert with burdens := ⟨[], .no⟩ }),
    demo "1117-PHYSICAL-HANDOVER" "Helene übergibt den zugeordneten und erteilten Hypothekenbrief tatsächlich nach Grundbucheintragung an Anton."
      (formationRules letter [delivered]),
    demo "1117-BRIEF-BEFORE-ENTRY" "Die Akte behauptet eine körperliche Übergabe des erteilten Briefes vor der einschlägigen Grundbucheintragung."
      (formationRules letter [{ delivered with event := on26 3 6 }]),
    demo "1117-HANDOVER-WRONG-RECIPIENT" "Der Hypothekenbrief wurde einer dritten Person übergeben. Ein Übergabeersatz für Anton ist in diesem Vorgang nicht belegt."
      (formationRules letter [{ delivered with receiver := "Unbeteiligte X" }]),
    demo "1117-PREVIOUS-POSSESSION" "Anton hat beim rechtlich wirksamen Übergabegeschäft bereits Besitz am Hypothekenbrief."
      (formationRules letter [alreadyHad]),
    demo "1117-INTERMEDIARY-POSSESSION" "Helene behält den unmittelbaren Besitz am Hypothekenbrief und gibt Anton den mittelbaren Besitz durch eine wirksame Vereinbarung."
      (formationRules letter [leftWithOwner]),
    demo "1117-THIRD-POSSESSOR-RETURN-CLAIM" "Das Depot besitzt den Brief. Helene tritt ihren Herausgabeanspruch für genau diesen Brief wirksam an Anton ab."
      (formationRules letter [thirdHad]),
    demo "1117-REGISTRY-DELIVERY-AGREEMENT" "Die Parteien vereinbaren, dass Anton sich den Brief vom zuständigen Grundbuchamt aushändigen lassen kann. Die Abrede ist vor der Eintragung getroffen."
      (formationRules letter [throughRegistry]),
    demo "1117-REGISTRY-WRONG-OFFICE" "Die Urkunde nennt für einen anderen Bezirk eine Aushändigungsbefugnis. Die geprüft wirkende Eintragung gehört zu diesem Grundstück und diesem zuständigen Amt."
      (formationRules letter [{ throughRegistry with method := .accessAtRegister "Fremdes Amt" .yes }]),
    demo "1117-POSSESSION-PRESUMPTION" "Antons Besitz am erteilten Brief steht fest. Eine rechtlich tragfähige Widerlegung der Vermutung liegt ausdrücklich nicht vor. Das tatsächliche Übergabedatum ist ungeklärt."
      (formationRules letter [] (some possession)),
    demo "1117-PRESUMPTION-REBUTTED" "Anton besitzt den konkreten Brief. Ein rechtlich tragfähiger Gegenbeweis widerlegt die Vermutung seiner Übergabe."
      (formationRules letter [] (some { possession with rebuttalEstablished := .yes })),
    demo "1117-POSSESSION-REPORT-BEFORE-ENTRY" "Antons behaupteter Besitz am erteilten Hypothekenbrief wird vor der nachgewiesenen Eintragung datiert."
      (formationRules letter [] (some { possession with possessed := on26 3 6 })),
    demo "1118-STATUTORY-INTEREST" "Gesetzliche Zinsen für die genau gesicherte Forderung sind dem Grunde und der Höhe nach festgestellt."
      (incidentRules security interestIncident),
    demo "1118-NOTICE-COSTS" "Die rechtlich bestimmten Kosten der einschlägigen Kündigung betreffen die hinreichend bestimmte gesicherte Forderung."
      (incidentRules security noticeIncident),
    demo "1118-REALIZATION-COSTS" "Kosten sind für die Rechtsverfolgung zur Befriedigung aus diesem Grundstück angefallen."
      (incidentRules security realizationIncident),
    demo "1118-COSTS-FROM-ANOTHER-DEBT" "Die belegten Kosten betreffen die Verfolgung einer anderen Forderung."
      (incidentRules security { realizationIncident with securedClaim := "Fremde Forderung" }),
    demo "1119-FOUR-TO-FIVE-PERCENT" "Für eine bereits mit vier Prozent verzinsliche Forderung soll sich die Hypothekenhaftung auf fünf Prozent erhöhen. Das andere Recht ist gleichrangig."
      (modificationRules security increase),
    demo "1119-HIGHER-AND-AHEAD-EXCLUDED" "Die Erhöhung soll von fünf auf sechs Prozent erfolgen. Daneben wird gesondert die Zustimmung einer vorrangig Berechtigten bei einer Erhöhung auf fünf Prozent geprüft."
      (modificationRules security { increase with operation := .extendInterest (.interest ⟨5, 1⟩) ⟨6, 1⟩ } ++
        modificationRules security { increase with rankAsMortgageVersusOther := some .second }),
    demo "1119-PAYMENT-TIME-AND-PLACE" "Der konkrete Zahlungszeitpunkt und der Zahlungsort der gesicherten Forderung werden in getrennten Prüfschritten geändert. Das andere Recht ist nachrangig."
      (modificationRules security { increase with operation := .dueTime .yes, rankAsMortgageVersusOther := some .first } ++
        modificationRules security { increase with operation := .paymentPlace .yes, rankAsMortgageVersusOther := some .first }),
    demo "1120-DETACHED-OWNER-PRODUCT" "Das auf Grundstück G gewonnene Holz gelangt bei der Trennung in das Eigentum der Grundstückseigentümerin."
      (chattelScopeRules security fruits),
    demo "1120-DETACHED-OTHER-TITLE-HOLDER" "Die dinglich Forstberechtigte erwirbt das Erzeugnis nach § 954 mit der Trennung."
      (chattelScopeRules security thirdProduct),
    demo "1120-OWNERLIKE-POSSESSOR" "Für das abgetrennte Erzeugnis ist das Eigentum des Eigenbesitzers des Grundstücks bei der Trennung festgestellt."
      (chattelScopeRules security { fruits with origin := .detached (on26 5 5) .yes .ownerLikePossessor }),
    demo "1120-OWNED-ACCESSORY" "Die Sägeanlage ist Zubehör und gelangt wirksam in das Eigentum der Grundstückseigentümerin."
      (chattelScopeRules security accessory),
    demo "1120-RETAINED-TITLE-ACCESSORY" "Die Anlage wird als Zubehör genutzt. Nach den geprüften Abmachungen bleibt ein Dritter ihr Eigentümer."
      (chattelScopeRules security { accessory with origin := .accessory .yes .no }),
    demo "1121-ALIENATED-AND-REMOVED" "Das Holz wird veräußert und vor der frühesten einschlägigen Beschlagnahme vom Grundstück entfernt."
      (chattelReleaseRules security fruits beforeAttachment),
    demo "1121-SEIZURE-BETWEEN-TRANSFER-AND-REMOVAL" "Nach Veräußerung und vor Entfernung durch die Käuferin wird das Holz beschlagnahmt. Die Käuferin ist bei der Entfernung in Ansehung der Beschlagnahme nicht gutgläubig."
      (chattelReleaseRules security fruits betweenSaleAndRemoval),
    demo "1121-GOOD-FAITH-AT-REMOVAL" "Die Käuferin entfernt das bereits beschlagnahmte Holz. Ihre Gutgläubigkeit über die Beschlagnahme ist ausdrücklich festgestellt."
      (chattelReleaseRules security fruits { betweenSaleAndRemoval with acquirerGoodFaithAtRemovalRegardingSeizure := .yes }),
    demo "1121-OTHER-SEIZURE-DOES-NOT-DECIDE" "Nur eine Beschlagnahme zugunsten einer anderen Person ist bekannt. Ob eine einschlägige Beschlagnahme erfolgt ist, bleibt offen."
      (chattelReleaseRules security fruits { beforeAttachment with seizure := .first {
        (seized fruits.item.id (onDay 2026 5 7)) with creditor := "Fremde Gläubigerin" } }),
    demo "1122-PROPER-PERMANENT-REMOVAL" "Ordnungsgemäß getrenntes Holz wird ohne Veräußerung dauerhaft und vor einer Beschlagnahme entfernt."
      (chattelReleaseRules security fruits managedPart),
    demo "1122-TEMPORARY-REMOVAL" "Das ordnungsgemäß getrennte Holz soll nur vorübergehend vom Grundstück entfernt werden."
      (chattelReleaseRules security fruits { managedPart with removal := { removed with temporary := .yes } }),
    demo "1122-ACCESSORY-ENDED-WITHOUT-REMOVAL" "Die ordnungsgemäße Aufhebung der Zubehöreigenschaft ist als rechtlicher Vorgang belegt. Die Anlage wurde weder veräußert noch entfernt."
      (chattelReleaseRules security accessory managedAccessory),
    demo "1122-EARLIER-SEIZURE-OTHER-EQUIPMENT" "Vor dem Aufhebungsereignis wird eine andere Anlage beschlagnahmt. Die einschlägige Beschlagnahme bleibt ungeklärt."
      (chattelReleaseRules security accessory unrelatedEarlyAccessorySeizure),
    demo "1123-RENT-COVERED" "Die bezeichnete Juniforderung entsteht aus der Vermietung des belasteten Grundstücks. Der Jahresablauf ist bei dieser erst kürzlich fälligen Forderung noch nicht erreicht."
      (rentScopeRules security rent noSeizure),
    demo "1123-YEAR-ELAPSED-WITHOUT-SEIZURE" "Für die im Voraus zahlbare Tranche ist später als ein Jahr nach Fälligkeit keine Beschlagnahme nachgewiesen. Die Prüfung deckt den Bezugsmonat ab."
      (rentScopeRules security earlyDueRent noSeizure),
    demo "1123-SEIZED-BEFORE-YEAR-END" "Der Gläubiger lässt die konkrete Forderung vor der exklusiven Jahresgrenze wirksam beschlagnahmen."
      (rentScopeRules security earlyDueRent rentBeforeAnniversary),
    demo "1123-SEIZURE-ON-EXCLUSIVE-BOUNDARY" "Die Beschlagnahme für eine nicht im Voraus zu entrichtende Tranche wird an der exklusiven Jahresgrenze belegt."
      (rentScopeRules security { earlyDueRent with payableInAdvance := .no } rentAtAnniversaryCutoff),
    demo "1123-PREPAYMENT-ON-FIFTEENTH-EXCLUDES-JUNE" "Die Vorauszahlungs-Tranche betrifft den Juni. Die Beschlagnahme erfolgt im Mai am 15. nach Ablauf der Jahresgrenze."
      (rentScopeRules security earlyDueRent rentOn15),
    demo "1123-PREPAYMENT-AFTER-FIFTEENTH-INCLUDES-JUNE" "Die identische Juniforderung wird am 16. Mai nach Ablauf der Jahresgrenze beschlagnahmt."
      (rentScopeRules security earlyDueRent rentOn16),
    demo "1123-PREPAYMENT-CLASSIFICATION-OPEN" "Die im Mai beschlagnahmte Juniforderung war vor mehr als einem Jahr fällig. Ob die Zahlung im Voraus geschuldet war, ist ungeklärt."
      (rentScopeRules security { earlyDueRent with payableInAdvance := .unknown } rentOn15),
    demo "1123-SEIZURE-OTHER-CLAIM-BEFORE-YEAR-END" "Vor der Jahresgrenze wird eine andere Forderung beschlagnahmt. Eine einschlägige Beschlagnahme der Juniforderung ist ungeklärt."
      (rentScopeRules security earlyDueRent unrelatedEarlyRentSeizure),
    demo "1124-COLLECTED-FUTURE-JUNE-ON-FIFTEENTH" "Die Junimiete wird schon im April eingezogen. Die Beschlagnahme erfolgt am 15. Mai."
      (rentDispositionRules security rent collected rentOn15),
    demo "1124-COLLECTED-JUNE-AFTER-FIFTEENTH" "Die Junimiete wird schon im April eingezogen. Die Beschlagnahme erfolgt am 16. Mai."
      (rentDispositionRules security rent collected rentOn16),
    demo "1124-ASSIGNED-JUNE-RELEASES-LIABILITY" "Die Juniforderung wurde im April wirksam auf einen Dritten übertragen. Die Beschlagnahme erfolgt am 16. Mai."
      (rentDispositionRules security rent assigned rentOn16),
    demo "1124-THIRD-RIGHT-PRIORITY" "Eine Dritte erhält im April ein Pfandrecht an der Juniforderung. Die Beschlagnahme erfolgt am 16. Mai."
      (rentDispositionRules security rent thirdRentRight rentOn16),
    demo "1124-PARCEL-SOLD-WITHOUT-CLAIM" "Das Grundstück wird wirksam ohne die Juniforderung übertragen. Die dieser Übertragung nachfolgende Beschlagnahme erfolgt am 16. Mai."
      (rentDispositionRules security rent landSoldButRentRetained rentOn16),
    demo "1124-ASSIGNMENT-AFTER-SEIZURE" "Die Abtretung der Juniforderung folgt zeitlich auf ihre Beschlagnahme. Der besondere Schutz einer früheren Verfügung ist zu prüfen."
      (rentDispositionRules security rent { assigned with event := on27 5 17 } rentOn16),
    demo "1124-CALENDAR-WINDOW-UNKNOWN" "Die Abtretung der Juniforderung ist belegt. Der Zeitpunkt der Beschlagnahme bleibt ungeklärt."
      (rentDispositionRules security rent assigned .unknown),
    demo "1124-EARLIER-SEIZURE-OTHER-CLAIM" "Vor der Einziehung wird eine andere Forderung beschlagnahmt. Welche Monatsgrenze für die bezeichnete Juniforderung maßgeblich ist, bleibt offen."
      (rentDispositionRules security rent collected unrelatedEarlyRentSeizure)]

end GermanLegalLean.BGB.MortgageEstablishmentAndScope
