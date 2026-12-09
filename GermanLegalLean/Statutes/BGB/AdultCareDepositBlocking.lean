import GermanLegalLean.Statutes.BGB.AdultCareLiquidityAndCustody

namespace GermanLegalLean.BGB.AdultCareDepositBlocking

open AdultCareAppointment (CaseEvent CaseRef)
open AdultCareAssetManagement (AssetMatter)
open AdultCareDutiesAndWishes
open AdultCareLiquidityAndCustody (Funds Securities)
open KinshipAndParentage (Event)

abbrev valuablesId := "bgb.1844.1.court-order-to-deposit-valuables"
abbrev investmentId := "bgb.1845.1.1.restrict-disposal-of-investments"
abbrev reserveId := "bgb.1845.1.2.separate-disposal-reserve-unaffected"
abbrev securitiesId := "bgb.1845.2.1.restrict-securities-and-depot-rights-excluding-returns"
abbrev safeId := "bgb.1845.2.2.restrict-opening-bank-safe"
abbrev releaseId := "bgb.1845.2.2.restrict-release-of-court-deposited-valuables"
abbrev existingId := "bgb.1845.3.1.extend-to-preexisting-unblocked-arrangements"
abbrev notifyId := "bgb.1845.3.2.notify-court-of-blocking-agreement"

private def fact (src label : String) (value : Evidence) : Guard := .fact label value [src]
private def gap (src label : String) : Guard := fact src label .unknown
private def same (src label actual expected : String) : Guard :=
  if actual.isEmpty || expected.isEmpty then gap src label else .check label (actual == expected)

def verifiedAt (e : CaseEvent) : Option Tick :=
  if e.event.occurred == .yes && e.qualified == .yes then e.event.time else none

def verifiedEvent (e : CaseEvent) : CaseEvent :=
  { e with event := { e.event with time := verifiedAt e } }

def atOrAfter (src label : String) (earlier later : Option Tick) : Guard :=
  match earlier, later with
  | some a, some b => .check label (a ≤ b)
  | _, _ => gap src label

private def report (object id : String) (sources : List String) (outcome : String) (guard : Guard)
    (time : Option Tick := none) : Branch String :=
  ⟨"adult-care-deposit-blocking-" ++ id, sources, object, outcome, guard, if guard.established then time else none⟩

inductive VenueKind where
  | depositOffice | otherSuitable | unsuitable | unknown | disputed
  deriving Repr

structure DepositVenue where
  office : String
  locator : String
  kind : VenueKind
  isCreditInstitution : Evidence := .unknown
  deriving Repr

def DepositVenue.eligible (v : DepositVenue) : Guard := .all [
  .check "Die Hinterlegungsstelle und die konkrete Hinterlegung sind bezeichnet" (!v.office.isEmpty && !v.locator.isEmpty),
  fact valuablesId "Die Stelle ist eine Hinterlegungsstelle oder für den konkreten Wertgegenstand geeignet"
    (match v.kind with
    | .depositOffice | .otherSuitable => .yes
    | .unsuitable => .no
    | .unknown => .unknown
    | .disputed => .disputed)]

inductive CourtActKind where
  | depositValuables | approveAlternativeInvestment
  deriving BEq, Repr

structure CourtAct where
  kind : CourtActKind
  question : String
  asset : String
  transaction : String
  issued : CaseEvent := {}
  effective : CaseEvent := {}
  forOrder : String := ""
  legallyEffectiveForThisAct : Evidence := .unknown
  deriving Repr

def CourtAct.matches (c : CourtAct) (subject : AssetMatter) (kind : CourtActKind) (transaction : String) : Bool :=
  c.kind == kind && c.question == subject.matter.question && c.asset == subject.asset && c.transaction == transaction

def CourtAct.inForce (c : CourtAct) (subject : AssetMatter) (kind : CourtActKind) (transaction source : String) : Guard :=
  let m := subject.matter
  let court := m.office.order.court
  if c.matches subject kind transaction then .all [
    (verifiedEvent c.issued).forSubject m.context court m.question source "Gerichtliche Entscheidung über diese Handlung ist erlassen" m.context.asOf,
    (verifiedEvent c.effective).forSubject m.context court m.question source "Rechtlich einschlägiges Wirksamwerden ist festgestellt" m.context.asOf,
    same source "Wirksamkeitsbeleg betrifft den erlassenen Beschluss" c.forOrder c.issued.eventId,
    atOrAfter source "Wirksamwerden liegt beim oder nach Erlass des Beschlusses" (verifiedAt c.issued) (verifiedAt c.effective),
    fact source "Der Beschluss ist für diese Handlung rechtlich wirksam" c.legallyEffectiveForThisAct]
  else gap source "Beschluss ist nach Handlung, Vermögensposition und Geschäft genau zugeordnet"

structure ValuableDeposit where
  subject : AssetMatter
  venue : DepositVenue
  qualifiesAsValuableObject : Evidence := .unknown
  neededToSecureAssets : Evidence := .unknown
  wishAssessment : Option Wishes.Review := none
  courtOrder : Option CourtAct := none
  deposited : CaseEvent := {}
  remainsAtSite : Evidence := .unknown
  deriving Repr

def ValuableDeposit.applies (f : ValuableDeposit) : Guard := .all [f.subject.covered valuablesId,
  fact valuablesId "Das konkret bezeichnete Gut ist als Wertgegenstand nach § 1844 qualifiziert" f.qualifiesAsValuableObject]

def ValuableDeposit.mayOrder (f : ValuableDeposit) : Guard := .all [
  f.applies, f.venue.eligible,
  fact valuablesId "Diese Hinterlegung ist zur Sicherung des Vermögens geboten" f.neededToSecureAssets,
  match f.wishAssessment with
  | some review => f.subject.supportedByWill review valuablesId
  | none => gap valuablesId "Für die konkrete Hinterlegung liegt eine Würdigung nach § 1821 Absätze 2 bis 4 vor"]

def ValuableDeposit.ordered (f : ValuableDeposit) : Guard := .all [f.applies, f.venue.eligible,
  match f.courtOrder with
  | some order => order.inForce f.subject .depositValuables f.venue.locator valuablesId
  | none => gap valuablesId "Wirksame Hinterlegungsanordnung für diese Position und Stelle"]

def ValuableDeposit.complied (f : ValuableDeposit) : Guard :=
  let m := f.subject.matter
  .all [f.ordered,
    (verifiedEvent f.deposited).forSubject m.context m.office.order.holder f.venue.locator valuablesId
      "Der zugeordnete Wertgegenstand wurde auf Grundlage des Beschlusses hinterlegt" m.context.asOf,
    f.deposited.forRecipient f.venue.office valuablesId,
    atOrAfter valuablesId "Die Hinterlegung erfolgt beim oder nach Wirksamwerden der zugeordneten Anordnung"
      (f.courtOrder.bind (verifiedAt ·.effective)) (verifiedAt f.deposited),
    fact valuablesId "Derselbe Wertgegenstand befindet sich weiterhin an dieser Hinterlegungsstelle" f.remainsAtSite]

def ValuableDeposit.findings (f : ValuableDeposit) : List (Branch String) := [
  report f.subject.asset "valuables-order-authorized" [valuablesId]
    "Das Betreuungsgericht kann die konkret benötigte und geeignete Hinterlegung anordnen." f.mayOrder,
  report f.subject.asset "valuables-deposit-ordered" [valuablesId]
    "Die Hinterlegung ist für den Wertgegenstand wirksam angeordnet." f.ordered (f.courtOrder.bind (verifiedAt ·.effective)),
  report f.subject.asset "valuables-deposit-complied" [valuablesId]
    "Der Wertgegenstand ist entsprechend der gerichtlichen Anordnung hinterlegt." f.complied (verifiedAt f.deposited)]

inductive ReleaseReading where
  | creditInstitutionWording | custodianFromExplanatoryMaterials
  deriving Repr

inductive BlockingTarget where
  | cashInvestment (funds : Funds)
  | securitiesDepot (securities : Securities)
  | otherSecurityInSafe (securities : Securities)
  | courtDepositedValuable (deposit : ValuableDeposit) (reading : ReleaseReading)
  deriving Repr

def BlockingTarget.subject : BlockingTarget → AssetMatter
  | .cashInvestment f => f.subject
  | .securitiesDepot f | .otherSecurityInSafe f => f.subject
  | .courtDepositedValuable f _ => f.subject

def BlockingTarget.source : BlockingTarget → String
  | .cashInvestment _ => investmentId
  | .securitiesDepot _ => securitiesId
  | .otherSecurityInSafe _ => safeId
  | .courtDepositedValuable .. => releaseId

def BlockingTarget.relation : BlockingTarget → Option (String × String)
  | .cashInvestment f => match f.placement with | .account a _ => some (a.reference, a.institution) | _ => none
  | .securitiesDepot f => match f.storage with | .depot d => some (d.deposit, d.bank) | _ => none
  | .otherSecurityInSafe f => match f.storage with | .bankSafe d => some (d.compartment, d.bank) | _ => none
  | .courtDepositedValuable f _ => some (f.venue.locator, f.venue.office)

def BlockingTarget.qualifies : BlockingTarget → Guard
  | .cashInvestment f => .all [f.ordinaryInvestment, .deny f.interestReserve]
  | .securitiesDepot f => .all [f.inScope securitiesId, f.instrument.inDepositAct,
      match f.storage with
      | .depot d => d.observedFor f.subject
      | .unknown => gap securitiesId "Depot ist dem Wertpapier zugeordnet"
      | .disputed => fact securitiesId "Depotzuordnung ist streitig" .disputed
      | _ => .bottom]
  | .otherSecurityInSafe f => .all [f.inScope safeId, .deny f.instrument.inDepositAct,
      match f.storage with
      | .bankSafe d => d.observedFor f.subject
      | .unknown => gap safeId "Schließfach für genau dieses Wertpapier ist zugeordnet"
      | .disputed => fact safeId "Schließfachzuordnung ist streitig" .disputed
      | _ => .bottom]
  | .courtDepositedValuable f reading => .all [f.complied,
      match reading with
      | .creditInstitutionWording => .all [
          .assumed "Die vertragliche Sperre wird nach dem Wortlaut für das beteiligte Kreditinstitut geprüft" true [releaseId],
          fact releaseId "Die Stelle ist im konkreten Fall ein Kreditinstitut" f.venue.isCreditInstitution]
      | .custodianFromExplanatoryMaterials =>
          .assumed "Die Herausgabesperre wird nach der Begründung zu § 1845 Absatz 2 Satz 2 beim konkreten Verwahrer geprüft" true [releaseId]]

inductive ReliefSubject where
  | investmentBlock | custodyBlock | alternativeInvestment
  deriving BEq, Repr

inductive ReliefOrigin where
  | statutory1859 | smallEstate1860 | managementNecessity1860 | activeSecuritiesAccount1860
  deriving Repr

def ReliefOrigin.covers : ReliefOrigin → ReliefSubject → Bool
  | .statutory1859, .investmentBlock | .statutory1859, .custodyBlock => true
  | .smallEstate1860, _ => true
  | .managementNecessity1860, .alternativeInvestment => true
  | .activeSecuritiesAccount1860, .custodyBlock | .activeSecuritiesAccount1860, .alternativeInvestment => true
  | _, _ => false

structure ReliefBasis where
  origin : ReliefOrigin
  subject : ReliefSubject
  context : CaseRef
  appointment : String
  asset : String
  arrangement : String
  effectiveForThisMatter : Evidence := .unknown
  deriving Repr

inductive Relief where
  | applicable (basis : ReliefBasis)
  | noneEstablished (completedInquiry : Evidence)
  | unknown | disputed
  deriving Repr

def Relief.applies (f : Relief) (subject : AssetMatter) (kind : ReliefSubject) (arrangement src : String) : Guard :=
  let m := subject.matter
  match f with
  | .applicable b =>
    if b.origin.covers kind && b.subject == kind && b.context == m.context && b.appointment == m.office.order.reference &&
      b.asset == subject.asset && b.arrangement == arrangement && !arrangement.isEmpty then
      fact src "Die geprüfte Befreiung wirkt für genau diese Pflicht und Vermögensposition"
        (if b.effectiveForThisMatter == .no then .unknown else b.effectiveForThisMatter)
    else gap src "Befreiung ist auf die geprüfte Pflicht und Vermögensposition bezogen"
  | .noneEstablished .yes => fact src "Eine Befreiung für diese Pflicht und Vermögensposition ist festgestellt" .no
  | .noneEstablished .disputed | .disputed => fact src "Die einschlägige Befreiung ist streitig" .disputed
  | _ => gap src "Die einschlägige Befreiung nach §§ 1859 und 1860 ist geprüft"

structure AppointmentSnapshot where
  appointment : String
  location : String
  reviewedAt : Option Tick
  existedAtAppointment : Evidence := .unknown
  unblockedAtAppointment : Evidence := .unknown
  deriving Repr

inductive ArrangementOrigin where
  | enteredDuringOffice (event : CaseEvent)
  | existing (beginning : AppointmentSnapshot)
  | unknown | disputed
  deriving Repr

def ArrangementOrigin.enables (origin : ArrangementOrigin) (target : BlockingTarget) : Guard :=
  let m := target.subject.matter
  match target.relation, origin with
  | some (locator, keeper), .enteredDuringOffice e => .all [
      (verifiedEvent e).forSubject m.context m.office.order.holder locator target.source
        "Die Verwahrung oder Anlage wurde durch den Betreuer für genau diese Position eingerichtet" m.context.asOf,
      e.forRecipient keeper target.source,
      atOrAfter target.source "Einrichtung liegt beim oder nach Beginn der maßgeblichen Bestellung"
        m.office.effectTime (verifiedAt e)]
  | some (locator, _), .existing s =>
    if s.appointment == m.office.order.reference && s.location == locator && !locator.isEmpty &&
      s.reviewedAt.isSome && s.reviewedAt == m.office.effectTime then .all [
      .check "Anlagebestand und fehlende Sperre sind genau bei der Bestellung untersucht" true,
      fact existingId "Das konkret bezeichnete Konto, Depot oder die Hinterlegung bestand bereits bei der Bestellung" s.existedAtAppointment,
      fact existingId "Dieser Bestand war bei Bestellung unversperrt" s.unblockedAtAppointment]
    else gap existingId "Anfangsbestand und Bestellung gehören zu genau derselben Anlage oder Hinterlegung"
  | _, .disputed => fact existingId "Ursprung des konkreten Kontos, Depots oder der Hinterlegung ist streitig" .disputed
  | _, _ => gap existingId "Neu eingerichtete Anlage oder bei Bestellung vorhandener Bestand ist belegt"

inductive ControlledAct where
  | investmentDisposal | depotSecurityDisposal | depotContractDisposal | interest | distribution
  | openingOfSafe | releaseOfValuable
  deriving BEq, Repr

def BlockingTarget.covers : BlockingTarget → ControlledAct → Bool
  | .cashInvestment _, .investmentDisposal => true
  | .securitiesDepot _, .depotSecurityDisposal | .securitiesDepot _, .depotContractDisposal => true
  | .otherSecurityInSafe _, .openingOfSafe => true
  | .courtDepositedValuable .., .releaseOfValuable => true
  | _, _ => false

structure BlockingAgreement where
  location : String
  agreed : CaseEvent := {}
  investmentDisposalSubjectToApproval : Evidence := .unknown
  securitiesDisposalSubjectToApproval : Evidence := .unknown
  rightsFromDepotContractSubjectToApproval : Evidence := .unknown
  interestAndDistributionsRemainOutside : Evidence := .unknown
  openingSubjectToApproval : Evidence := .unknown
  releaseSubjectToApproval : Evidence := .unknown
  legallyBinding : Evidence := .unknown
  deriving Repr

def BlockingAgreement.terms (f : BlockingAgreement) (target : BlockingTarget) : Guard :=
  let mk := fact target.source
  match target with
  | .cashInvestment _ => mk "Über dieses Anlageguthaben darf nur nach gerichtlicher Genehmigung verfügt werden" f.investmentDisposalSubjectToApproval
  | .securitiesDepot _ => .all [
      mk "Verfügungen über die Wertpapiere selbst erfordern die gerichtliche Genehmigung" f.securitiesDisposalSubjectToApproval,
      mk "Verfügungen über die Rechte aus dem Depotvertrag erfordern die gerichtliche Genehmigung" f.rightsFromDepotContractSubjectToApproval,
      mk "Zinsen und Ausschüttungen sind von der Sperre ausgenommen" f.interestAndDistributionsRemainOutside]
  | .otherSecurityInSafe _ => mk "Öffnung dieses Schließfachs darf nur mit gerichtlicher Genehmigung verlangt werden" f.openingSubjectToApproval
  | .courtDepositedValuable .. => mk "Herausgabe dieses hinterlegten Wertgegenstands darf nur mit gerichtlicher Genehmigung verlangt werden" f.releaseSubjectToApproval

structure BlockingCase where
  target : BlockingTarget
  origin : ArrangementOrigin := .unknown
  relief : Relief := .unknown
  agreement : Option BlockingAgreement := none
  notice : CaseEvent := {}
  reportedAgreement : String := ""
  deriving Repr

def BlockingCase.owed (f : BlockingCase) : Guard :=
  let src := f.target.source
  .all [f.target.qualifies, f.origin.enables f.target,
    match f.target.relation with
    | some (locator, _) => .deny (f.relief.applies f.target.subject
        (match f.target with | .cashInvestment _ => .investmentBlock | _ => .custodyBlock) locator src)
    | none => gap src "Befreiung für die konkret bezeichnete Sperrpflicht ist geprüft"]

def BlockingCase.requiresClauseFor (f : BlockingCase) (act : ControlledAct) : Guard :=
  .all [f.owed, .check "Diese konkrete Verfügungsart ist in § 1845 von der Sperrvereinbarung erfasst" (f.target.covers act)]

def BlockingCase.agreementSatisfied (f : BlockingCase) : Guard :=
  let m := f.target.subject.matter
  let src := f.target.source
  .all [f.owed,
    match f.target.relation, f.agreement with
    | some (locator, keeper), some a =>
      if a.location == locator && !locator.isEmpty then .all [
        (verifiedEvent a.agreed).forSubject m.context m.office.order.holder locator src
          "Eine Vereinbarung für die identische Verwahrung oder Anlage ist abgeschlossen" m.context.asOf,
        a.agreed.forRecipient keeper src,
        a.terms f.target,
        fact src "Die zugeordnete Sperrvereinbarung ist schuldrechtlich bindend" a.legallyBinding]
      else gap src "Sperrvereinbarung betrifft das konkret bezeichnete Konto, Depot oder die Hinterlegung"
    | _, _ => gap src "Vereinbarung und zugeordneter Vertragspartner sind festgestellt"]

def BlockingCase.noticeOwed (f : BlockingCase) : Guard := f.agreementSatisfied

def BlockingCase.notified (f : BlockingCase) : Guard :=
  let m := f.target.subject.matter
  .all [f.noticeOwed,
    match f.agreement, f.target.relation with
    | some a, some (locator, _) => .all [
        (verifiedEvent f.notice).forSubject m.context m.office.order.holder locator notifyId "Anzeige der konkreten Sperrvereinbarung bei Gericht" m.context.asOf,
        f.notice.forRecipient m.office.order.court notifyId,
        same notifyId "Anzeige betrifft genau diese Sperrvereinbarung" f.reportedAgreement a.agreed.eventId,
        atOrAfter notifyId "Anzeige erfolgt beim oder nach Abschluss der Sperrvereinbarung" (verifiedAt a.agreed) (verifiedAt f.notice)]
    | _, _ => gap notifyId "Anzeige ist einer wirksam zugeordneten Sperrvereinbarung zugewiesen"]

def BlockingCase.findings (f : BlockingCase) : List (Branch String) :=
  let src := f.target.source
  let asset := f.target.subject.asset
  [report asset "restriction-owed" [src] "Eine Sperrvereinbarung für die genau bezeichnete Position ist geboten." f.owed,
   report asset "preexisting-unblocked" [existingId, src] "Auch für den bei Bestellung vorhandenen unversperrten Bestand besteht die entsprechende Pflicht."
    (.all [f.owed, (match f.origin with | .existing _ => .top | _ => .bottom)]),
   report asset "restriction-agreed" [src] "Die zugeordnete gesetzliche Sperrvereinbarung ist wirksam geschlossen."
    f.agreementSatisfied (f.agreement.bind (verifiedAt ·.agreed)),
   report asset "notice-owed" [notifyId] "Diese Sperrvereinbarung ist dem Betreuungsgericht anzuzeigen." f.noticeOwed,
   report asset "notice-observed" [notifyId] "Die Anzeige genau dieser Sperrvereinbarung beim Betreuungsgericht ist belegt."
    f.notified (verifiedAt f.notice)] ++
  (match f.target with
  | .cashInvestment x => [report asset "disposal-reserve-excluded" [reserveId]
      "Die gesonderte Anlage dieses Verfügungsgelds bleibt von § 1845 Absatz 1 unberührt." x.interestReserve]
  | .securitiesDepot _ =>
    [report asset "securities-clause" [securitiesId] "Die Sperrabrede muss Verfügungen über die Wertpapiere und Depotvertragsrechte mit Ausnahme von Zinsen und Ausschüttungen erfassen."
      (.all [f.requiresClauseFor .depotSecurityDisposal, f.requiresClauseFor .depotContractDisposal])]
  | _ => [])

namespace Examples

open AdultCareAppointment (Area)

private def ctx : CaseRef := ⟨"Verfahren W58", "Ada", 92⟩
private def court := "Betreuungsgericht H"
private def carer := "Nino"
private def area : Area := .ordinary "Vermögenssorge W58"
private def event (id actor recipient subject : String) (time : Tick) : CaseEvent :=
  ⟨ctx.docket, ctx.person, id, actor, recipient, subject, Event.known time, .yes⟩
private def asset (property question : String) : AssetMatter :=
  let o : AdultCareAppointment.CourtOrder := {
    context := ctx, court := court, holder := carer, reference := "BESTELLUNG W58",
    issued := event "ERLASS W58" court "Akte" "BESTELLUNG W58" 17, appointsThisHolderInThisCase := .yes,
    notice := .ordinary (event "BEKANNTGABE W58" court carer "BESTELLUNG W58" 22) }
  let office : AdultCareAppointment.Scope.Facts := {
    order := o, assignments := [⟨area, .yes, .no⟩], completeAssignmentList := .yes,
    effectBasis := .ordinary ⟨{ ctx with asOf := 17 }, court, o.reference, o.issued.eventId, some 62, .yes⟩,
    stillOperativeInThisCase := .yes }
  ⟨⟨office, area, question, "", .yes⟩, property, .yes, .yes⟩

private def oilPainting := asset "Gemälde G8" "Hinterlegung G8"
private def depotVenue : DepositVenue := ⟨"Konservatorische Lagerei S", "Lagerfach G8", .otherSuitable, .no⟩
private def order : CourtAct := {
  kind := .depositValuables, question := oilPainting.matter.question, asset := oilPainting.asset,
  transaction := depotVenue.locator, issued := event "BESCHLUSS G8" court carer oilPainting.matter.question 61,
  effective := event "WIRKSAM G8" court carer oilPainting.matter.question 67, forOrder := "BESCHLUSS G8",
  legallyEffectiveForThisAct := .yes }
private def wish (f : AssetMatter) : Wishes.Review :=
  ⟨f.matter, .declared ⟨.supportsQuestion, event "WUNSCH G8" ctx.person carer f.matter.question 29, .yes, .no⟩,
    ⟨.no, .no, .no, .no, .no, .no⟩, none, .no⟩
private def depositedPainting : ValuableDeposit := {
  subject := oilPainting, venue := depotVenue, qualifiesAsValuableObject := .yes, neededToSecureAssets := .yes,
  wishAssessment := some (wish oilPainting), courtOrder := some order,
  deposited := event "HINTERLEGT G8" carer depotVenue.office depotVenue.locator 74, remainsAtSite := .yes }
private def unsuitable : ValuableDeposit := { depositedPainting with venue := { depotVenue with kind := .unsuitable } }
private def noOrder : ValuableDeposit := { depositedPainting with courtOrder := none, deposited := {} }
private def foreignOrder : ValuableDeposit := { depositedPainting with courtOrder := some { order with asset := "Anderes Bild" } }
private def unknownTime : ValuableDeposit := { depositedPainting with courtOrder := some { order with
  effective := { order.effective with event := ⟨.unknown, some 122⟩ } } }
private def bank : AdultCareLiquidityAndCustody.Account := ⟨"Anlagekonto R9", ctx.person, "Bank M", .investment, .yes, .yes⟩
private def invested : Funds := {
  subject := asset "Geldbetrag R9" "Anlage R9", requiredForResidentExpenses := .no, placement := .account bank,
  actualPlacementOfIdentifiedFunds := .yes, accountInvestmentIsLegallyEstablished := .yes }
private def reserve : Funds := { invested with requiredForResidentExpenses := .yes, placement := .account bank .yes }
private def investmentAgreement : BlockingAgreement := {
  location := bank.reference, agreed := event "SPERRABREDE R9" carer bank.institution bank.reference 49,
  investmentDisposalSubjectToApproval := .yes, legallyBinding := .yes }
private def investment : BlockingCase := {
  target := .cashInvestment invested,
  origin := .enteredDuringOffice (event "KONTO ERÖFFNET R9" carer bank.institution bank.reference 45),
  relief := .noneEstablished .yes, agreement := some investmentAgreement,
  notice := event "ANZEIGE R9" carer court bank.reference 51, reportedAgreement := investmentAgreement.agreed.eventId }
private def heldAtStart : AppointmentSnapshot := ⟨"BESTELLUNG W58", bank.reference, some 22, .yes, .yes⟩
private def inherited : BlockingCase := { investment with origin := .existing heldAtStart }
private def alreadyBlocked : BlockingCase := { inherited with origin := .existing { heldAtStart with unblockedAtAppointment := .no } }
private def wrongMoment : BlockingCase := { inherited with origin := .existing { heldAtStart with reviewedAt := some 23 } }
private def exempt : BlockingCase := { investment with
  relief := .applicable ⟨.statutory1859, .investmentBlock, ctx, "BESTELLUNG W58", invested.subject.asset, bank.reference, .yes⟩ }
private def noticeUnknown : BlockingCase := { investment with notice := { investment.notice with event := ⟨.unknown, some 172⟩ } }
private def externalSite : BlockingCase := {
  target := .courtDepositedValuable depositedPainting .custodianFromExplanatoryMaterials,
  origin := .enteredDuringOffice depositedPainting.deposited, relief := .noneEstablished .yes }
private def wording := { externalSite with target := .courtDepositedValuable depositedPainting .creditInstitutionWording }

private def tradingAccount := asset "Aktie W1" "Sperre W1"
private def custody : AdultCareLiquidityAndCustody.DepotStorage := {
  inventoryAsset := tradingAccount.asset, bank := "Bank V",
  deposit := "Depot W1", mode := .collective,
  custodyConfirmed := event "BESTÄTIGUNG W1" "Bank V" ctx.person "Depot W1" 38,
  bankIsCreditInstitution := .yes, inCourseOfBusiness := .yes, entrustedUnsealed := .yes,
  remainsInExactlyThisCustody := .yes }
private def tradable : Securities := ⟨tradingAccount, .share, .yes, .depot custody⟩
private def depotAgreement : BlockingAgreement := {
  location := custody.deposit, agreed := event "SPERRABREDE W1" carer custody.bank custody.deposit 39,
  securitiesDisposalSubjectToApproval := .yes, rightsFromDepotContractSubjectToApproval := .yes,
  interestAndDistributionsRemainOutside := .yes, legallyBinding := .yes }
private def blockDepot : BlockingCase := {
  target := .securitiesDepot tradable,
  origin := .enteredDuringOffice (event "EINLAGE W1" carer custody.bank custody.deposit 34),
  relief := .noneEstablished .yes, agreement := some depotAgreement }
private def depotCoversReturns : BlockingCase := { blockDepot with
  agreement := some { depotAgreement with interestAndDistributionsRemainOutside := .no } }
private def safeEvidence : AdultCareLiquidityAndCustody.SafeStorage := {
  inventoryAsset := tradingAccount.asset, bank := custody.bank, compartment := "Schließfach F1",
  safeCustodyConfirmed := event "SCHLIESSFACH F1" custody.bank ctx.person "Schließfach F1" 37,
  bankIsCreditInstitution := .yes, remainsInBankSafe := .yes }
private def safe : BlockingCase := {
  target := .otherSecurityInSafe { tradable with instrument := .registeredDebtSecurity .no, storage := .bankSafe safeEvidence },
  origin := .enteredDuringOffice (event "EINLAGE F1" carer custody.bank safeEvidence.compartment 35), relief := .noneEstablished .yes }

private def yes (g : Guard) : Prop := g.established = true
private def no (g : Guard) : Prop := g.established false = true
private def openBy (g : Guard) : Prop := g.established = false ∧ g.established false = false
private instance (g : Guard) : Decidable (yes g) := inferInstanceAs (Decidable (g.established = true))
private instance (g : Guard) : Decidable (no g) := inferInstanceAs (Decidable (g.established false = true))
private instance (g : Guard) : Decidable (openBy g) := inferInstanceAs (Decidable (g.established = false ∧ g.established false = false))

theorem order_power_effect_and_actual_delivery_have_distinct_anchors :
    yes noOrder.mayOrder ∧ openBy noOrder.ordered ∧ yes depositedPainting.ordered ∧ yes depositedPainting.complied ∧
    no unsuitable.mayOrder ∧ openBy foreignOrder.ordered ∧ openBy unknownTime.ordered ∧
    no ({ depositedPainting with deposited := event "FRÜHE HINTERLEGUNG" carer depotVenue.office depotVenue.locator 66 }
      : ValuableDeposit).complied := by decide

theorem separate_reserve_and_applicable_relief_block_the_investment_agreement_duty :
    yes investment.owed ∧ yes investment.agreementSatisfied ∧ yes reserve.interestReserve ∧
    no ({ investment with target := .cashInvestment reserve } : BlockingCase).owed ∧ no exempt.owed ∧
    openBy ({ investment with relief := .unknown } : BlockingCase).owed := by decide

theorem depot_rights_and_returns_are_not_the_same_restriction_subject :
    yes (blockDepot.requiresClauseFor .depotSecurityDisposal) ∧ yes (blockDepot.requiresClauseFor .depotContractDisposal) ∧
    no (blockDepot.requiresClauseFor .interest) ∧ no (blockDepot.requiresClauseFor .distribution) ∧
    yes blockDepot.agreementSatisfied ∧ no depotCoversReturns.agreementSatisfied ∧ yes (safe.requiresClauseFor .openingOfSafe) ∧
    no (safe.requiresClauseFor .depotSecurityDisposal) := by decide

theorem both_readings_of_the_valuables_release_bind_the_same_deposit_record :
    yes (externalSite.requiresClauseFor .releaseOfValuable) ∧ no (wording.requiresClauseFor .releaseOfValuable) ∧
    openBy ({ externalSite with target := .courtDepositedValuable foreignOrder .custodianFromExplanatoryMaterials }
      : BlockingCase).owed := by decide

theorem initial_unblocked_state_and_notification_have_separate_triggering_facts :
    yes inherited.owed ∧ no alreadyBlocked.owed ∧ openBy wrongMoment.owed ∧ yes investment.noticeOwed ∧ yes investment.notified ∧
    no ({ investment with reportedAgreement := "SPERRABREDE X6" } : BlockingCase).notified ∧ openBy noticeUnknown.notified := by decide

private def row (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"SPERRABREDE-" ++ id, description, findings, some ctx.asOf, [], []⟩

def cases : List PackageCase := [
  row "ORDER-POSSIBLE" "Geeignete Lagerung eines Gemäldes ist geboten. Eine gerichtliche Entscheidung ist noch ungeklärt." noOrder.findings,
  row "ORDER-AND-DEPOSIT" "Ein Gemälde wird nach wirksamer gerichtlicher Anordnung bei einer geeigneten Lagerei hinterlegt." depositedPainting.findings,
  row "UNSUITABLE-LOCATION" "Die vorgeschlagene Stelle ist für das konkret betrachtete Gemälde ungeeignet." unsuitable.findings,
  row "FOREIGN-ORDER" "Der Eingangsbeleg nennt einen Beschluss über ein anderes Gemälde." foreignOrder.findings,
  row "ORDER-TIME-OPEN" "Der Vermerk zum Wirksamwerden des Beschlusses ist noch ungeklärt." unknownTime.findings,
  row "NEW-INVESTMENT-AGREEMENT" "Für das konkrete Anlagekonto wurde eine Sperrabrede geschlossen und angezeigt." investment.findings,
  row "SEPARATE-DISPOSAL-RESERVE" "Das gesonderte Zinskonto enthält Verfügungsgeld." ({ investment with target := .cashInvestment reserve } : BlockingCase).findings,
  row "RELIEF-COVERS-THIS-INVESTMENT" "Ein Befreiungsbefund betrifft diese angeordnete Vermögensposition und diese Sperrpflicht." exempt.findings,
  row "SECURITIES-AND-RIGHTS" "Die Sperre für ein Depot umfasst Wertpapiere und Vertragsrechte. Zinsen und Ausschüttungen sind ausgenommen." blockDepot.findings,
  row "DEPOT-RETURNS-IMPROPERLY-INCLUDED" "Der Vertrag schließt Zinsen und Ausschüttungen in die geprüfte Sperrabrede ein." depotCoversReturns.findings,
  row "BANK-SAFE-OPENING" "Ein sonstiges Wertpapier liegt nachgewiesen im Schließfach des Kreditinstituts. Die Sperre bezieht sich auf das Öffnungsverlangen." safe.findings,
  row "NON-BANK-CUSTODIAN-MATERIALS" "Die Auslegung anhand der Gesetzesbegründung erfasst die Lagerei als konkret bezeichnete Verwahrerin des Gemäldes." externalSite.findings,
  row "NON-BANK-CUSTODIAN-WORDING" "Die Wortlaut-Auslegung prüft die Vereinbarung mit einem Kreditinstitut. Die Lagerei ist kein Kreditinstitut." wording.findings,
  row "FOUND-UNBLOCKED-AT-APPOINTMENT" "Genau dieses Anlagekonto ist bei der Bestellung des Betreuers unversperrt." inherited.findings,
  row "FOUND-ALREADY-BLOCKED" "Für das bei Bestellung bereits gesperrte Konto gilt die Nachholpflicht nicht." alreadyBlocked.findings,
  row "NOTICE-OCCURRENCE-OPEN" "Die Sperrvereinbarung ist geschlossen; ob sie dem Gericht angezeigt wurde, bleibt offen." noticeUnknown.findings]

end Examples

def package : Package := ⟨"adult-care-deposit-blocking", "Hinterlegungsanordnung und Sperrvereinbarungen nach §§ 1844–1845 BGB", Examples.cases⟩

end GermanLegalLean.BGB.AdultCareDepositBlocking
