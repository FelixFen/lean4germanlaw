import GermanLegalLean.Statutes.BGB.MortgageOwnerAndDebtorProtection

namespace GermanLegalLean.BGB.MortgageDispositionAndExclusion

open AvoidanceGrounds (Moment Observation)
open MortgageEstablishmentAndScope (MortgageRef Money)
open MortgageOwnerAndDebtorProtection (SecuredPortion DebtorPosition DebtorSatisfaction OwnerAllocation HandoverHistory)
open MortgageOwnerSatisfaction (OwnerCase PaymentBasis WantedDocument PaidComponent PartialDocumentation PresentationPurpose SettlementQuarterAnchor)
open MortgageTransferAndLetterReliance (LetterForm)
open FindCompletion (Deadline)

abbrev debtorAcquisitiveDocsSource := "bgb.1167.1.acquisitive-debtor-has-document-rights"
abbrev otherDebtorInterestSource := "bgb.1167.1.other-legal-interest-in-correction"
abbrev debtors1144Source := "bgb.1167.1.sections-1144-and-1145-apply"
abbrev waiverAcquisitionSource := "bgb.1168.1.1.owner-acquires-the-waived-mortgage"
abbrev waiverDeclarationSource := "bgb.1168.2.1.waiver-toward-register-or-owner"
abbrev waiverEntrySource := "bgb.1168.2.1.waiver-requires-registration"
abbrev waiverBindingSource := "bgb.1168.2.2.analogous-pre-entry-binding"
abbrev waiverThirdRightsSource := "bgb.1168.2.2.analogous-third-party-consent"
abbrev waiverProtectionSource := "bgb.1168.2.2.analogous-restriction-protection"
abbrev waiverPartialDocsSource := "bgb.1168.3.1.document-rights-after-partial-waiver"
abbrev permanentDefenseSource := "bgb.1169.1.permanent-defense-gives-waiver-claim"
abbrev creditorUnknownSource := "bgb.1170.1.1.unidentified-creditor-exclusion"
abbrev calendarTermSource := "bgb.1170.1.2.start-at-earliest-after-calendar-payment-day"
abbrev exclusionOwnerSource := "bgb.1170.2.1.owner-acquires-on-finality"
abbrev exclusionLetterSource := "bgb.1170.2.2.letter-loses-force-on-finality"
abbrev depositExclusionSource := "bgb.1171.1.1.exclusion-with-irretrievable-deposit"
abbrev depositInterestSource := "bgb.1171.1.2.only-registered-rate-requires-interest"
abbrev depositCalendarSource := "bgb.1171.1.2.earliest-fourth-calendar-year-before-finality"
abbrev satisfactionFictionSource := "bgb.1171.2.1.deemed-satisfaction-at-finality-unless-already-satisfied"
abbrev depositLetterSource := "bgb.1171.2.2.letter-loses-force-on-finality"
abbrev depositExpirySource := "bgb.1171.3.1.creditors-deposit-right-expires-after-thirty-years"
abbrev withdrawalSource := "bgb.1171.3.1.depositor-may-reclaim-despite-former-waiver"
abbrev jointOwnerSource := "bgb.1172.1.1.owner-joint-mortgage-in-1163-cases"
abbrev jointSharesSource := "bgb.1172.2.1.owner-can-demand-net-value-allotment"
abbrev jointNetValueSource := "bgb.1172.2.2.deduct-prior-charges-from-valuation"

private def premise (label : String) (value : Evidence) (refs : List String) : Guard := .fact label value refs
private def gap (label : String) (refs : List String) : Guard := premise label .unknown refs
private def asTick (o : Observation) : Option Tick := o.when?.bind Moment.tick?
private def sameMoment (a b : Moment) : Bool := a.noLaterThan b && b.noLaterThan a
private def atDate (date : Deadlines.Date) : Moment := ⟨date, 0⟩
private def branch (id : String) (refs : List String) (subject outcome : String) (guard : Guard)
    (event : Observation := .unknown) : Branch String := ⟨id, refs, subject, outcome, guard, asTick event⟩

private def order (earlier later : Observation) (refs : List String) (strict : Bool := false) : Guard :=
  let label := if strict then "Bezeichneter erster Vorgang liegt vor dem zweiten" else "Bezeichneter erster Vorgang liegt spätestens beim zweiten vor"
  match earlier, later with
  | .occurred a, .occurred b =>
    if strict && sameMoment a b then gap (label ++ ". Reihenfolge an gleicher Zeitmarke ist offen") refs
    else .check label (a.noLaterThan b)
  | .disputed, _ | _, .disputed => premise label .disputed refs
  | .absent, _ | _, .absent => premise label .no refs
  | _, _ => gap label refs

private def observedTime (o : Observation) (refs : List String) (label : String) (check : Moment → Guard) : Guard :=
  match o with
  | .occurred atTime => check atTime
  | .absent => .bottom
  | .unknown => gap label refs
  | .disputed => premise label .disputed refs

private def fullyReviewed (label : String) (assessment : Evidence) (refs : List String) : Guard :=
  premise label (match assessment with | .no => .unknown | other => other) refs

structure DebtorDocumentStanding where
  position : DebtorPosition
  matter : String
  hypotheticalAcquisitionOnSatisfaction : Evidence := .unknown
  differentLegalInterestGround : String
  specificCorrectionInterest : Evidence := .unknown
  deriving Repr

private def DebtorDocumentStanding.acquisitionGuard (a : DebtorDocumentStanding) : Guard :=
  premise "Der persönliche Schuldner würde bei eigener Befriedigung des Gläubigers für genau diesen Vorgang die Hypothek erwerben"
    a.hypotheticalAcquisitionOnSatisfaction [debtorAcquisitiveDocsSource]

private def DebtorDocumentStanding.interestGuard (a : DebtorDocumentStanding) : Guard :=
  if a.differentLegalInterestGround.isEmpty then
    match a.specificCorrectionInterest with
    | .no => .bottom
    | .disputed => premise "Gesondertes rechtliches Interesse ist streitig" .disputed [otherDebtorInterestSource]
    | _ => gap "Eigenständiger rechtlicher Grund für die Berichtigung im Befriedigungsfall ist zu bezeichnen" [otherDebtorInterestSource]
  else premise "Die Befriedigung würde dem persönlichen Schuldner aus dem bezeichneten Grund ein rechtliches Interesse an der konkreten Grundbuchberichtigung geben"
      a.specificCorrectionInterest [otherDebtorInterestSource]

def DebtorDocumentStanding.guard (a : DebtorDocumentStanding) : Guard :=
  let refs := [debtorAcquisitiveDocsSource, otherDebtorInterestSource]
  .all [a.position.guard refs,
    .check "Prüfung betrifft eine konkret bezeichnete Urkundenbeziehung des persönlichen Schuldners" !a.matter.isEmpty,
    .any [a.acquisitionGuard, a.interestGuard]]

def debtorStandingRules (a : DebtorDocumentStanding) : List (Branch String) :=
  let p := a.position
  [branch "1167-debtor-eligible-due-to-acquisition-upon-satisfaction" [debtorAcquisitiveDocsSource] a.matter
      "Der persönliche Schuldner hat bei einem hier gestützten Erwerb im Befriedigungsfall die Rechte aus §§ 1144 und 1145."
      (.all [p.guard [debtorAcquisitiveDocsSource], a.acquisitionGuard]) p.atEvent,
   branch "1167-debtor-eligible-due-to-independent-correction-interest" [otherDebtorInterestSource] a.matter
      "Der persönliche Schuldner hat die Rechte aus §§ 1144 und 1145 aufgrund seines eigenständig belegten rechtlichen Berichtigungsinteresses."
      (.all [p.guard [otherDebtorInterestSource], a.interestGuard]) p.atEvent]

private def DebtorDocumentStanding.validPayment (a : DebtorDocumentStanding) (s : DebtorSatisfaction)
    (paymentInThisScope : Evidence) : Guard :=
  let p := a.position
  let m := p.portion.mortgage
  let refs := [debtors1144Source]
  .all [a.guard, s.guard,
    .check "Befriedigung betrifft dieselbe Haftungsposition und den bezeichneten persönlichen Schuldner"
      (s.before.portion.id == p.portion.id && s.mortgage == m.id && s.land == m.land.id &&
        s.claim == m.securedClaim && s.actor == p.debtor && s.before.creditor == p.creditor &&
        s.before.portion.nominal == p.portion.nominal),
    premise "Die bewirkte Befriedigung ist dem geprüften Berichtigungs- oder Erwerbsinteresse konkret zugeordnet" paymentInThisScope refs,
    match s.method with
    | .satisfaction _ => .top
    | .unknown => gap "Für das Urkundenverlangen einschlägige Befriedigung des Gläubigers" refs
    | .disputed => premise "Für das Urkundenverlangen maßgebliche Befriedigung ist streitig" .disputed refs
    | _ => .bottom]

inductive DebtorDocumentExchange where
  | paid (d : DebtorSatisfaction) (belongsToThisInterest : Evidence)
  | concurrentOffer (amount owed : Money) (legallySufficient : Evidence)
  | partialOnly | unknown | disputed
  deriving Repr

structure DebtorDocumentRequest where
  id : String
  matter : String
  claimant : String
  against : String
  mortgage : String
  request : Observation := .unknown
  exchange : DebtorDocumentExchange
  item : WantedDocument
  deriving Repr

def debtorExchangeRules (a : DebtorDocumentStanding) (r : DebtorDocumentRequest) : List (Branch String) :=
  let p := a.position
  let m := p.portion.mortgage
  let refs := [debtors1144Source]
  let matched := Guard.all [a.guard,
    .check "Das Urkundenverlangen ist durch den richtigen persönlichen Schuldner an den richtigen Gläubiger gerichtet"
      (!r.id.isEmpty && r.matter == a.matter && r.claimant == p.debtor && r.against == p.creditor && r.mortgage == m.id),
    r.request.seen m.asOf "Der persönliche Schuldner hat das konkrete Urkundenverlangen erhoben" refs]
  let full := match r.exchange with
    | .paid payment qualifies => Guard.all [a.validPayment payment qualifies,
        order payment.before.atEvent r.request refs,
        .check "Der gesamte Betrag der bezeichneten Hypothekenposition ist tatsächlich befriedigt"
          (payment.amountSatisfied == p.portion.nominal)]
    | .concurrentOffer offered owed sufficient => .all [
        .check "Vollständiges Angebot und feststehender Betrag sind in derselben Höhe und Geldeinheit zugeordnet"
          (offered.positive && offered == owed && owed == p.portion.nominal),
        premise "Das Angebot des persönlichen Schuldners genügt rechtlich für die gleichzeitige Gegenleistung" sufficient refs]
    | .partialOnly => .bottom
    | .unknown => gap "Vollbefriedigung oder rechtlich vollständiges Zug-um-Zug-Angebot ist offen" refs
    | .disputed => premise "Reichweite des Befriedigungsvorgangs für die Urkunden ist streitig" .disputed refs
  let condition (isLetter : Bool) : Guard := match r.item with
    | .mortgageLetter paper issued => if isLetter then Guard.all [
        .check "Hypothekenbrief ist konkret bezeichnet" !paper.isEmpty,
        premise "Brief ist für genau diese Hypothek maßgeblich" issued refs] else .bottom
    | .otherDocument paper required => if isLetter then .bottom else Guard.all [
        .check "Sonstige konkrete Urkunde ist bestimmt" !paper.isEmpty,
        premise "Die Aushändigung der Urkunde ist zur bezeichneten Berichtigung oder Löschung erforderlich" required refs]
    | .unknown => gap "Art und Erforderlichkeit der einschlägigen Urkunde" refs
    | .disputed => premise "Erforderliche Urkunde ist streitig" .disputed refs
  [branch "1167-1144-debtor-can-demand-full-mortgage-letter" (refs ++ [MortgageOwnerSatisfaction.returnLetterSource]) r.id
      "Gegen volle Befriedigung des Gläubigers kann der persönliche Schuldner die Aushändigung des einschlägigen Hypothekenbriefs verlangen."
      (.all [matched, full, condition true]) r.request,
   branch "1167-1144-debtor-can-demand-necessary-register-records" (refs ++ [MortgageOwnerSatisfaction.returnRecordsSource]) r.id
      "Gegen volle Befriedigung des Gläubigers kann der persönliche Schuldner die erforderliche Urkunde zur Berichtigung oder Löschung verlangen."
      (.all [matched, full, condition false]) r.request]

private def partialCutoff (kind : PaidComponent) (payment : Observation) (refs : List String) : Guard :=
  match kind with
  | .principal => .top
  | .costsSecuredBy1118 => .bottom
  | .interestOrOtherAccessory due qualifies => .all [
      premise "Betrachteter Betrag betrifft genau diese gezahlte oder in ihrem Haftungsumfang aufgegebene Nebenleistung" qualifies refs,
      observedTime payment refs "Rechtlich erheblicher Bezugspunkt für das Quartal" fun anchor =>
        observedTime due refs "Rechtlich festgestellter Fälligkeitszeitpunkt der Nebenleistung" fun payable =>
          .check "Einzelforderung ist erst nach dem Folgequartal fällig"
            (MortgageOwnerSatisfaction.afterFollowingQuarter anchor.day payable.day)]
  | .unknown => gap "Betroffener Teil ist Hauptforderung, Nebenleistung oder § 1118-Kosten" refs
  | .disputed => premise "Zuordnung des betroffenen Leistungsteils ist streitig" .disputed refs

private def partialMarkingRules (applyRef idStart : String) (snapshot : Observation) (basis : Guard)
    (d : PartialDocumentation) (quarterAssessment : Observation) : List (Branch String) :=
  let issued := Guard.all [basis, .check "Einschlägiger Brief ist konkret bezeichnet" !d.letter.isEmpty,
    premise "Der Hypothekenbrief ist erteilt und für den Einzelfall maßgeblich" d.letterIssuedAndStillRelevant [applyRef]]
  let component := premise "Geprüfter Teilausschnitt ist dem tatsächlichen Vorgang konkret zugeordnet"
    d.componentMatchesThisSettlement [applyRef]
  let mark := Guard.all [issued, component, partialCutoff d.specificallyExaminedPart quarterAssessment
    [applyRef, MortgageOwnerSatisfaction.quarterSource, MortgageOwnerSatisfaction.pursuitCostsSource]]
  let registry := match d.purpose with
    | .correction office proper | .deletion office proper => Guard.all [.check "Grundbuchamt ist bestimmt" !office.isEmpty,
        premise "Zuständiges Grundbuchamt und Zweck der Berichtigung oder Löschung sind festgestellt" proper [applyRef]]
    | .unknown => gap "Rechtlicher Zweck und Stelle der Vorlage" [applyRef]
    | .disputed => premise "Bezeichneter Zweck oder Grundbuchamt ist streitig" .disputed [applyRef]
    | _ => .bottom
  let partialLetter := match d.purpose with
    | .partialCertificate office proper => Guard.all [.check "Behörde oder Zuständige sind bestimmt" !office.isEmpty,
        premise "Bezeichnete Stelle ist für die Herstellung des Teilhypothekenbriefs rechtlich zuständig" proper [applyRef]]
    | .unknown => gap "Zuständigkeit für den Teilhypothekenbrief der berechtigten Person" [applyRef]
    | .disputed => premise "Zuständigkeit für den Teilhypothekenbrief ist streitig" .disputed [applyRef]
    | _ => .bottom
  [branch (idStart ++ "-no-delivery-of-original-letter") [applyRef, MortgageOwnerSatisfaction.noReturnOnPartSource] d.letter
      "Die Aushändigung des ursprünglichen Briefes kann für den nur teilweise erfassten Betrag nicht verlangt werden." issued snapshot,
   branch (idStart ++ "-partial-effect-must-be-endorsed") [applyRef, MortgageOwnerSatisfaction.endorsementSource] d.letter
      "Der genau zugeordnete Teilvorgang muss durch den Gläubiger auf dem Brief vermerkt werden." mark snapshot,
   branch (idStart ++ "-letter-to-registry-for-correction-or-deletion") [applyRef, MortgageOwnerSatisfaction.registerPresentationSource] d.letter
      "Der Gläubiger muss den Brief dem zuständigen Grundbuchamt für die bezeichnete Berichtigung oder Löschung vorlegen."
      (.all [mark, registry]) snapshot,
   branch (idStart ++ "-letter-for-partial-certificate") [applyRef, MortgageOwnerSatisfaction.partialCertificateSource] d.letter
      "Der Gläubiger muss den Brief der zuständigen Stelle zur Herstellung eines Teilhypothekenbriefs vorlegen."
      (.all [mark, partialLetter]) snapshot,
   branch (idStart ++ "-accessory-only-after-following-quarter") [applyRef, MortgageOwnerSatisfaction.quarterSource] d.letter
      "Die Vermerk- und Vorlageregel erstreckt sich auf den ausnahmsweise entsprechend spät fälligen Teil der Nebenleistung."
      (.all [mark, match d.specificallyExaminedPart with | .interestOrOtherAccessory .. => .top | _ => .bottom]) snapshot,
   branch (idStart ++ "-1118-costs-excepted") [applyRef, MortgageOwnerSatisfaction.pursuitCostsSource] d.letter
      "Die Vermerk- und Vorlageregel gilt für den konkret bezeichneten § 1118-Kostenbetrag nicht."
      (.all [issued, component, match d.specificallyExaminedPart with | .costsSecuredBy1118 => .top | _ => .bottom]) snapshot]

structure PartialDebtorDocuments where
  requestMatter : String
  payment : DebtorSatisfaction
  belongsToThisInterest : Evidence := .unknown
  contents : PartialDocumentation
  legallyRelevantQuarter : Observation := .unknown
  dateDeterminedForThisPayment : Evidence := .unknown
  deriving Repr

def debtorPartialRules (a : DebtorDocumentStanding) (f : PartialDebtorDocuments) : List (Branch String) :=
  let p := a.position
  let m := p.portion.mortgage
  let d := f.contents
  let payment := f.payment.before.atEvent
  let scope := Guard.all [a.validPayment f.payment f.belongsToThisInterest,
    .check "Teilweises Befriedigungsereignis, Hypothek und Urkundenfrage sind identisch"
      (f.requestMatter == a.matter && d.settlement == f.payment.id && d.mortgage == m.id && d.land == m.land.id &&
        f.payment.amountSatisfied.units < p.portion.nominal.units)]
  let quarter := if f.dateDeterminedForThisPayment == .yes then f.legallyRelevantQuarter
    else if f.dateDeterminedForThisPayment == .disputed then .disputed else .unknown
  partialMarkingRules debtors1144Source "1167-1145" payment scope d quarter

inductive WaiverRecipient where
  | registry (office : String)
  | owner (person : String) (ownsAtDeclaration : Evidence)
  | other | unknown | disputed
  deriving Repr

structure WaiverRegistration where
  matter : String
  registry : String
  mortgage : String
  parcel : String
  amount : Money
  actualEntry : Observation := .unknown
  correspondsPreciselyToWaiver : Evidence := .unknown
  deriving Repr

structure WaiverAuthorization where
  matter : String
  registry : String
  mortgage : String
  beneficiary : String
  given : Observation := .unknown
  suitedToEntryUnderGBO : Evidence := .unknown
  deriving Repr

structure WaiverApplication where
  matter : String
  registry : String
  mortgage : String
  filed : Observation := .unknown
  effectiveEntryApplication : Evidence := .unknown
  deriving Repr

inductive WaiverRestriction where
  | noneRelevant
  | intervening (restrictedPerson : String) (event : Observation)
      (legallyRelevantRestriction : Evidence) (revokedBeforeRestriction : Evidence)
  | unknown | disputed
  deriving Repr

inductive DispositionSecurityScope where
  | individualMortgage
  | wholeJointMortgage
  | parcelOfJointMortgage
  | unknown | disputed
  deriving Repr

structure Waiver where
  id : String
  property : SecuredPortion
  creditor : String
  registry : String
  registryCompetent : Evidence := .unknown
  ownerOnDeclaration : String
  ownerAtEntry : String
  ownsAtEntry : Evidence := .unknown
  declared : Observation := .unknown
  recipient : WaiverRecipient := .unknown
  scope : DispositionSecurityScope := .unknown
  amount : Money
  rightAndAuthorityAtDeclaration : Evidence := .unknown
  declarationLegallyEffectiveOtherwise : Evidence := .unknown
  waiverUsesOrdinaryRegistrationRegime : Evidence := .unknown
  declarationContinuesAtEntry : Evidence := .unknown
  entry : WaiverRegistration
  authorization : Option WaiverAuthorization := none
  application : Option WaiverApplication := none
  affectedThirdRights : LandRegisterTransactions.BurdensAssessment := {}
  restriction : WaiverRestriction := .unknown
  deriving Repr

def Waiver.declarationGuard (f : Waiver) : Guard :=
  let m := f.property.mortgage
  let refs := [waiverDeclarationSource]
  let recipient := match f.recipient with
    | .registry office => .all [.check "Der Verzicht ist beim bezeichneten Grundbuchamt erklärt" (office == f.registry),
        premise "Grundbuchamt ist für dieses Grundstück zuständig" f.registryCompetent refs]
    | .owner person owns => .all [
        .check "Der Verzicht ist gegenüber der beim Vorgang bezeichneten Eigentümerperson erklärt"
          (!person.isEmpty && person == f.ownerOnDeclaration),
        premise "Diese Person war bei der Erklärung Eigentümer des Grundstücks" owns refs]
    | .other => .bottom
    | .unknown => gap "Der Verzicht wurde dem Grundbuchamt oder dem damaligen Eigentümer erklärt" refs
    | .disputed => premise "Empfänger des konkret zugeordneten Verzichts ist streitig" .disputed refs
  .all [f.property.guard f.declared refs,
    .check "Verzicht, damaliger Gläubiger, Grundbuchamt und positiver Haftungsausschnitt sind bezeichnet"
      (!f.id.isEmpty && !f.creditor.isEmpty && !f.registry.isEmpty && f.amount.positive &&
        f.amount.currencyUnit == f.property.nominal.currencyUnit && f.amount.units ≤ f.property.nominal.units),
    f.declared.seen m.asOf "Rechtlich erhebliche Verzichtserklärung ist bewirkt" refs,
    premise "Die genau bezeichnete Hypothekenposition gehörte im Verzichtsvorgang dem handelnden Gläubiger"
      f.rightAndAuthorityAtDeclaration refs,
    premise "Die Erklärung ist ihrem rechtlich geprüften Inhalt nach ein wirksamer Verzicht in diesem Umfang"
      f.declarationLegallyEffectiveOtherwise refs,
    premise "Für den aufgegebenen Haftungsausschnitt gilt das allgemeine Verzichtsregime statt des Sonderwegs für Rückstände und Kosten nach § 1178"
      f.waiverUsesOrdinaryRegistrationRegime refs, recipient]

def Waiver.entryGuard (f : Waiver) : Guard :=
  let e := f.entry
  let m := f.property.mortgage
  let refs := [waiverEntrySource]
  .all [.check "Eintragung erfasst genau den Verzicht auf diese Hypothek und denselben Umfang"
      (e.matter == f.id && e.registry == f.registry && e.mortgage == m.id && e.parcel == m.land.id &&
        e.amount == f.amount),
    e.actualEntry.seen m.asOf "Verzicht wurde im Grundbuch eingetragen" refs,
    premise "Es handelt sich um die wirksame Eintragung des bezeichneten Verzichts und nicht um eine anderweitige Grundbuchhandlung"
      e.correspondsPreciselyToWaiver refs,
    premise "Grundbuchamt ist für die Eintragung dieses Verzichts zuständig" f.registryCompetent refs]

def Waiver.boundAt (f : Waiver) (before : Observation) (strict : Bool := false) : Guard :=
  let refs := [waiverBindingSource]
  let m := f.property.mortgage
  let office := match f.recipient with
    | .registry office => .check "Verzicht ist bereits gegenüber dem zuständigen Grundbuchamt erklärt" (office == f.registry)
    | .unknown => gap "Zuständiges Grundbuchamt als Erklärungsempfänger" refs
    | .disputed => premise "Erklärungsempfänger ist streitig" .disputed refs
    | _ => .bottom
  let permission := match f.authorization with
    | none => gap "GBO-gemäße dem Eigentümer überlassene Bewilligung für die Eintragung dieses Verzichts" refs
    | some a => .all [
        .check "Überlassene Eintragungsbewilligung betrifft genau diesen Vorgang für den Eigentümer"
          (a.matter == f.id && a.registry == f.registry && a.mortgage == m.id && !a.beneficiary.isEmpty &&
            a.beneficiary == f.ownerOnDeclaration),
        a.given.seen m.asOf "Bewilligung für den Verzicht ist überlassen" refs,
        order a.given before refs strict,
        premise "Eintragungsbewilligung ist für diesen Vorgang nach der GBO rechtlich geeignet" a.suitedToEntryUnderGBO refs]
  .all [f.declarationGuard, order f.declared before refs strict, .any [office, permission]]

def Waiver.restrictionProtection (f : Waiver) : Guard :=
  let refs := [waiverProtectionSource, LandRegisterTransactions.restrictionSource]
  let m := f.property.mortgage
  match f.restriction with
  | .intervening restricted date applies revoked => .all [
      .check "Beschränkung betrifft den bisherigen Gläubiger für genau diesen Verzicht" (restricted == f.creditor),
      date.seen m.asOf "Die konkrete Verfügungsbeschränkung ist tatsächlich eingetreten" refs,
      premise "Für den Verzicht einschlägige, rechtlich erhebliche Verfügungsbeschränkung" applies refs,
      f.boundAt date true,
      .deny (premise "Der Verzicht war vor Eintritt der Beschränkung erloschen oder widerrufen" revoked refs),
      match f.application with
      | none => gap "Antrag auf Eintragung dieses Verzichts vor Eintritt der Verfügungsbeschränkung" refs
      | some a => .all [
          .check "Eintragungsantrag betrifft diesen Verzicht auf genau die bezeichnete Hypothek und dasselbe Amt"
            (a.matter == f.id && a.registry == f.registry && a.mortgage == m.id),
          a.filed.seen m.asOf "Antrag auf Eintragung des Verzichts ist gestellt" refs,
          order a.filed date refs true,
          premise "Eintragungsantrag ist nach dem einschlägigen Verfahrensrecht wirksam gestellt"
            a.effectiveEntryApplication refs]]
  | .noneRelevant => .bottom
  | .unknown => gap "Besondere Schutzlage bei späterer Verfügungsbeschränkung" refs
  | .disputed => premise "Verfügungsbeschränkung des Gläubigers ist streitig" .disputed refs

private def Waiver.thirdRight (f : Waiver) (d : LandRegisterTransactions.ThirdBurden) (time : Tick) : Guard :=
  let refs := [waiverThirdRightsSource, d.position.source, LandRegisterTransactions.consentRecipientSource]
  let needs := Guard.all [.check "Drittrecht und Inhaber gehören zur bezeichneten belasteten Position"
      (!d.right.isEmpty && !d.holder.isEmpty && d.holder != f.creditor),
    premise "Die Drittbelastung besteht für den geprüften Verzicht" d.burdenExistsForThisDisposition refs,
    match d.position with
    | .directlyOnRight => .top
    | .onDominantParcel parcel => .all [
        .check "Das mit dem Drittrecht belastete begünstigte Grundstück ist davon verschieden"
          (!parcel.isEmpty && parcel != f.property.mortgage.land.id),
        premise "Das vom Verzicht betroffene Recht steht dem jeweiligen Eigentümer dieses anderen Grundstücks zu"
          d.benefitedOwnerOfOtherParcel refs,
        premise "Das dort bestehende Drittrecht wird durch den konkreten Verzicht berührt" d.thirdRightAffected refs]]
  let consent := d.consent.guard "Zustimmung zur bezeichneten Verzichtseintragung" refs fun recorded =>
    let recipient := match recorded.recipient with
      | .registry office => Guard.check "Die Zustimmung ist dem zuständigen Grundbuchamt erklärt" (office == f.registry)
      | .beneficiary person => match d.consentBeneficiary with
        | some expected => .check "Zustimmung ist der im konkreten Vorgang begünstigten Person erklärt"
            (!expected.isEmpty && expected == person)
        | none => gap "Begünstigte Person der Zustimmung ist rechtlich zuzuordnen" refs
      | .other => .bottom
      | .unknown => gap "Rechtlich einschlägiger Zustimmungsempfänger" refs
      | .disputed => premise "Zustimmungsempfänger ist streitig" .disputed refs
    .all [recorded.observation.observed time "Rechtzeitig abgegebene Zustimmung des Dritten" refs,
      .check "Zustimmung stammt vom Inhaber des Drittrechts und betrifft diesen Verzicht"
        (recorded.declarant == d.holder && recorded.thirdRight == d.right && recorded.matter == f.id),
      recipient, premise "Zustimmung ist rechtlich wirksam" recorded.effectiveConsent refs]
  .any [.deny needs, consent]

def Waiver.thirdRightsCleared (f : Waiver) : Guard :=
  let refs := [waiverThirdRightsSource]
  match asTick f.entry.actualEntry with
  | none => gap "Zeitpunkt der Eintragung ist für die Drittzustimmungen zu bestimmen" refs
  | some t => .all (fullyReviewed "Alle von der konkreten Verfügung betroffenen möglichen Drittrechte sind geprüft"
      f.affectedThirdRights.allRelevantIdentified refs ::
    f.affectedThirdRights.identified.map (fun d => f.thirdRight d t))

def Waiver.effective (f : Waiver) : Guard :=
  let refs := [waiverEntrySource, waiverProtectionSource]
  let restrictions := match f.restriction with
    | .noneRelevant => Guard.top
    | .intervening .. => f.restrictionProtection
    | .unknown => gap "Einschlägige nachträgliche Verfügungsbeschränkungen beim Verzicht sind zu prüfen" refs
    | .disputed => premise "Verfügungsbeschränkungen für den Verzicht sind streitig" .disputed refs
  .all [f.declarationGuard, f.entryGuard, order f.declared f.entry.actualEntry refs,
    premise "Der Verzicht besteht im Zeitpunkt des vollständigen Registervollzugs fort" f.declarationContinuesAtEntry refs,
    f.thirdRightsCleared, restrictions]

private def Waiver.noEntryAsOf (f : Waiver) : Guard :=
  let e := f.entry
  let m := f.property.mortgage
  if e.matter == f.id && e.registry == f.registry && e.mortgage == m.id && e.parcel == m.land.id && e.amount == f.amount then
    .deny f.entryGuard
  else gap "Fehlende Eintragung gerade des geprüften Verzichts muss eigenständig belegt sein" [waiverBindingSource]

def waiverRules (f : Waiver) : List (Branch String) :=
  let m := f.property.mortgage
  let ordinary := match f.scope with
    | .individualMortgage => Guard.top
    | .wholeJointMortgage | .parcelOfJointMortgage => .bottom
    | .unknown => gap "Einzelhypothek oder Sondertatbestand für die Gesamthypothek nach § 1175" [waiverAcquisitionSource]
    | .disputed => premise "Umfang der Hypothek und Zuordnung zur Gesamthypothek sind streitig" .disputed [waiverAcquisitionSource]
  [branch "1168-waiver-qualified-declaration" [waiverDeclarationSource] f.id
      "Der bisherige Gläubiger hat eine für genau diese Hypothek zugeordnete Verzichtserklärung gegenüber dem richtigen Empfänger abgegeben."
      f.declarationGuard f.declared,
   branch "1168-waiver-entered-effectively-after-qualified-declaration" [waiverEntrySource, waiverThirdRightsSource, waiverProtectionSource] f.id
      "Der Verzicht ist in dem bezeichneten Umfang mit wirksamer Eintragung vollzogen."
      f.effective f.entry.actualEntry,
   branch "1168-875-advance-binding" [waiverBindingSource] f.id
      "Die Voraussetzungen einer Bindung des Gläubigers an die Verzichtserklärung vor dem Registervollzug sind in dem bezeichneten Umfang belegt."
      (.all [f.boundAt (.occurred m.asOf), f.noEntryAsOf]) f.declared,
   branch "1168-876-third-rights-cleared" [waiverThirdRightsSource] f.id
      "Die bei der Verzichtseintragung rechtlich erforderlichen Drittzustimmungen sind für die zugeordnete Hypothek geprüft und liegen vollständig vor."
      f.thirdRightsCleared f.entry.actualEntry,
   branch "1168-878-waiver-declaration-protected-against-intervening-restriction"
      [waiverProtectionSource, LandRegisterTransactions.restrictionSource] f.id
      "Die wirksam bindende und bereits angemeldete Erklärung ist gegenüber der konkret späteren Verfügungsbeschränkung geschützt."
      f.restrictionProtection (match f.restriction with | .intervening _ date _ _ => date | _ => .unknown),
   branch "1168-owner-acquires-on-effective-single-mortgage-waiver" [waiverAcquisitionSource] f.property.id
      s!"Der Eigentümer {f.ownerAtEntry} erwirbt die bezeichnete Hypothekenposition in Höhe des eingetragenen Verzichts."
      (.all [f.effective, ordinary, .check "Eigentümer beim Registervollzug ist konkret bezeichnet" !f.ownerAtEntry.isEmpty,
        premise "Die beteiligte Person war bei Wirksamwerden des Verzichts Eigentümer des Grundstücks" f.ownsAtEntry [waiverAcquisitionSource]])
      f.entry.actualEntry]

structure PartialWaiverReview where
  claimant : String
  brief : PartialDocumentation
  legallyRelevantQuarter : Observation := .unknown
  dateDeterminedForThisWaiver : Evidence := .unknown
  deriving Repr

def waiverPartialDocumentRules (f : Waiver) (d : PartialWaiverReview) : List (Branch String) :=
  let m := f.property.mortgage
  let refs := [waiverPartialDocsSource]
  let basis := Guard.all [f.effective,
    .check "Verzicht betrifft einen Teil der Forderung und denselben Vorgang wie der bezeichnete Brief"
      (f.amount.units < f.property.nominal.units &&
        d.brief.settlement == f.id && d.brief.mortgage == m.id && d.brief.land == m.land.id),
    .check "Teilbriefrechte werden für den beim konkreten Verzicht berechtigten Eigentümer geprüft"
      (!d.claimant.isEmpty && d.claimant == f.ownerAtEntry),
    premise "Die konkret bezeichnete Person ist bei Wirksamwerden des Verzichts Eigentümer" f.ownsAtEntry refs]
  let dated := if d.dateDeterminedForThisWaiver == .yes then d.legallyRelevantQuarter
    else if d.dateDeterminedForThisWaiver == .disputed then .disputed else .unknown
  partialMarkingRules waiverPartialDocsSource "1168-1145" f.entry.actualEntry basis d.brief dated

inductive MortgageDefenseExtent where
  | permanentlyExcludesClaiming (examinedAndEstablished : Evidence)
  | temporary | insteadConcernsPersonalClaimOnly | unknown | disputed
  deriving Repr

structure WaiverDemand where
  id : String
  property : SecuredPortion
  defense : String
  creditor : String
  owner : String
  reviewedAt : Observation := .unknown
  ownerAndCreditorAtReview : Evidence := .unknown
  againstExactlyThisMortgage : Evidence := .unknown
  defenseActuallyAvailable : Evidence := .unknown
  extent : MortgageDefenseExtent := .unknown
  deriving Repr

def permanentDefenseWaiverRule (f : WaiverDemand) : Branch String :=
  let refs := [permanentDefenseSource]
  let permanent := match f.extent with
    | .permanentlyExcludesClaiming accepted => premise "Die beurteilte Einrede schließt die Geltendmachung dieser Hypothek dauerhaft aus"
        accepted refs
    | .temporary | .insteadConcernsPersonalClaimOnly => .bottom
    | .unknown => gap "Dauerhafte gegenüber nur zeitweiser Sperre der Hypothek ist zu bestimmen" refs
    | .disputed => premise "Dauerhafte rechtliche Wirkung dieser Einrede ist streitig" .disputed refs
  branch "1169-permanent-owner-defense-gives-demand-for-waiver" refs f.defense
    "Der Eigentümer kann aufgrund der dauerhaft durchgreifenden Einrede verlangen, dass der Gläubiger auf die Hypothek verzichtet."
    (.all [f.property.guard f.reviewedAt refs,
      .check "Einrede und Beteiligte des konkret bezeichneten Verzichtsverlangens sind bestimmt"
        (!f.id.isEmpty && !f.defense.isEmpty && !f.owner.isEmpty && !f.creditor.isEmpty && f.owner != f.creditor),
      premise "Das Verzichtsverlangen richtet sich an den maßgeblichen Gläubiger der Hypothek" f.ownerAndCreditorAtReview refs,
      premise "Die Einrede ist gerade der geprüften Hypothekenposition zugeordnet" f.againstExactlyThisMortgage refs,
      premise "Die Einrede steht dem Eigentümer im maßgeblichen Zeitpunkt tatsächlich zu" f.defenseActuallyAvailable refs,
      permanent]) f.reviewedAt

structure UnknownCreditorCase where
  id : String
  property : SecuredPortion
  owner : String
  review : Moment
  actualOwnerAtReview : Evidence := .unknown
  creditorLegallyUnknown : Evidence := .unknown
  deriving Repr

def UnknownCreditorCase.guard (a : UnknownCreditorCase) (refs : List String) : Guard :=
  .all [a.property.guard (.occurred a.review) refs,
    .check "Das Aufgebot betrifft einen einzelnen konkret bezeichneten Vorgang und eine Eigentümerperson"
      (!a.id.isEmpty && !a.owner.isEmpty),
    premise "Diese Person ist im vorliegenden Prüfzeitpunkt tatsächlicher Eigentümer" a.actualOwnerAtReview refs,
    premise "Der Hypothekengläubiger ist im Aufgebotsfall rechtlich als unbekannt festgestellt" a.creditorLegallyUnknown refs]

inductive PaymentCalendar where
  | fixed (paymentDay : Deadlines.Date) (legallyFixedForThisClaim : Evidence)
  | noCalendarTerm (verified : Evidence)
  | unknown | disputed
  deriving Repr

structure LastMortgageEntry where
  id : String
  mortgage : String
  land : String
  firstRelevantRegistration : Observation := .unknown
  entered : Observation := .unknown
  belongsToThisMortgage : Evidence := .unknown
  lastRelevantEntryEstablished : Evidence := .unknown
  deriving Repr

private def LastMortgageEntry.guard (e : LastMortgageEntry) (a : UnknownCreditorCase) : Guard :=
  let m := a.property.mortgage
  let refs := [creditorUnknownSource, calendarTermSource]
  let consistent := match e.firstRelevantRegistration, e.entered with
    | .occurred first, .occurred last =>
      if first.noLaterThan last then Guard.top
      else premise "Angeblich letzte Eintragung liegt vor der belegten erstmaligen Eintragung dieses Rechts" .disputed refs
    | .disputed, _ => premise "Erstmalige Eintragung ist streitig" .disputed refs
    | _, _ => .top
  .all [.check "Eintragung gehört genau zur bezeichneten Hypothek an dem belasteten Grundstück"
      (!e.id.isEmpty && e.mortgage == m.id && e.land == m.land.id),
    e.entered.seen a.review "Letzte sich auf genau diese Hypothek beziehende Grundbucheintragung" refs,
    premise "Zuordnung der maßgeblichen Eintragung zu dieser Hypothek ist festgestellt" e.belongsToThisMortgage refs,
    fullyReviewed "Diese Eintragung ist als letzte für die Hypothek rechtlich festgestellt" e.lastRelevantEntryEstablished refs,
    consistent]

structure ExclusionSpan where
  starts : Moment
  basis : Deadlines.StartBasis
  firstAfter : Deadlines.Date
  deriving Repr

structure RecognizedRight where
  id : String
  mortgage : String
  land : String
  claim : String
  byOwner : String
  didAt : Observation := .unknown
  ownerInThatAct : Evidence := .unknown
  legalAcknowledgmentToCreditor : Evidence := .unknown
  kind : LimitationEffects.AcknowledgementMode
  deriving Repr

structure RecognitionHistory where
  mortgage : String
  entries : List RecognizedRight := []
  reviewedThrough : Observation := .unknown
  allRelevantReviewed : Evidence := .unknown
  deriving Repr

structure LongExclusion where
  matter : UnknownCreditorCase
  recentEntry : LastMortgageEntry
  payment : PaymentCalendar := .unknown
  recognitions : RecognitionHistory
  scope : DispositionSecurityScope := .unknown
  deriving Repr

def LongExclusion.span? (d : LongExclusion) : Option ExclusionSpan := do
  let entry ← d.recentEntry.entered.when?
  let (start, basis) ← match d.payment with
    | .fixed due .yes =>
      if (compare due entry.day).isLT then some (entry, .event)
      else some (atDate (due.addDays 1), .dayStart)
    | .noCalendarTerm .yes => some (entry, .event)
    | _ => none
  let boundary ← (Deadlines.evaluate .statute (.period start.day basis (.years 10) .other)).firstAfter?
  return ⟨start, basis, boundary⟩

private def LongExclusion.establishedClock (d : LongExclusion) : Guard :=
  let refs := [creditorUnknownSource, calendarTermSource]
  let term := match d.payment with
    | .fixed _ e => fullyReviewed "Die Zahlungszeit dieser Forderung ist kalendermäßig rechtlich bestimmt" e refs
    | .noCalendarTerm e => fullyReviewed "Für diese Forderung besteht keine nach dem Kalender bestimmte Zahlungszeit" e refs
    | .unknown => gap "Eine mögliche spätere Fristuntergrenze aus kalendermäßiger Zahlungszeit ist offen" refs
    | .disputed => premise "Die rechtlich maßgebliche Zahlungszeit ist streitig" .disputed refs
  .all [d.recentEntry.guard d.matter, term,
    match d.span? with
    | some _ => .top
    | none => gap "Gesetzliche Zehnjahresgrenze muss aus Eintragung und Zahlungszeit bestimmt werden" refs]

private def RecognizedRight.inSpan (e : RecognizedRight) (d : LongExclusion) (span : ExclusionSpan) : Guard :=
  let a := d.matter
  let m := a.property.mortgage
  let refs := [creditorUnknownSource, LimitationEffects.acknowledgementSource]
  let label := match e.kind with
    | .partialPayment => "Anerkenntnis durch Abschlagszahlung"
    | .interestPayment => "Anerkenntnis durch Zinszahlung"
    | .security => "Anerkenntnis durch Sicherheitsleistung"
    | .otherwise => "Anderes nach § 212 Absatz 1 Nummer 1 geeignetes Anerkenntnis"
  .all [.check "Anerkenntnis betrifft die genau bezeichnete Hypothek und zugeordnete Forderung"
      (!e.id.isEmpty && e.mortgage == m.id && e.land == m.land.id && e.claim == m.securedClaim && !e.byOwner.isEmpty),
    (Deadline.known span.firstAfter).before e.didAt a.review label refs,
    order (.occurred span.starts) e.didAt refs,
    premise "Die anerkennende Person war im Zeitpunkt der Handlung Eigentümer des belasteten Grundstücks"
      e.ownerInThatAct refs,
    premise "Das zugeordnete Anerkenntnis gegenüber dem Gläubiger ist für dieses Recht nach § 212 Absatz 1 Nummer 1 rechtlich geeignet"
      e.legalAcknowledgmentToCreditor refs]

private def LongExclusion.noRecognition (d : LongExclusion) (span : ExclusionSpan) : Guard :=
  let h := d.recognitions
  let a := d.matter
  let refs := [creditorUnknownSource, LimitationEffects.acknowledgementSource]
  let fallback := match h.reviewedThrough.when? with
    | some horizon =>
      if h.mortgage == a.property.mortgage.id && (atDate span.firstAfter).noLaterThan horizon
          && horizon.noLaterThan a.property.mortgage.asOf then
        premise "Ein weiteres rechtlich einschlägiges Anerkenntnis innerhalb der Frist"
          (match h.allRelevantReviewed with | .yes => .no | .disputed => .disputed | _ => .unknown) refs
      else gap "Anerkenntniserhebung deckt diese Hypothek und den maßgeblichen Zeitraum nicht vollständig ab" refs
    | none => match h.reviewedThrough with
      | .disputed => premise "Zeitliche Reichweite der Erhebung von Anerkenntnissen ist streitig" .disputed refs
      | _ => gap "Zeitliche Reichweite der Erhebung von Anerkenntnissen ist offen" refs
  .deny (.any (fallback :: h.entries.map (fun entry => entry.inSpan d span)))

def LongExclusion.eligible (d : LongExclusion) : Guard :=
  let refs := [creditorUnknownSource, calendarTermSource]
  let established := d.establishedClock
  let elapsed := if established.established then
      match d.span? with
      | some span => Guard.all [(Deadline.known span.firstAfter).elapsed d.matter.review refs, d.noRecognition span]
      | none => gap "Die Frist ist vollständig zu bestimmen" refs
    else .top
  .all [d.matter.guard refs, established, elapsed]

inductive ExclusionRoute where
  | tenYears | deposit | other
  deriving BEq, Repr

structure ExclusionResolution where
  id : String
  proceeding : String
  mortgage : String
  land : String
  court : String
  route : ExclusionRoute
  filed : Observation := .unknown
  resolved : Observation := .unknown
  final : Observation := .unknown
  excludesThisCreditorFromThisRight : Evidence := .unknown
  procedureLegallyEffective : Evidence := .unknown
  finalityLegallyEstablished : Evidence := .unknown
  ownerAtFinality : String
  wasOwnerAtFinality : Evidence := .unknown
  letter : LetterForm := .unknown
  deriving Repr

private def ExclusionResolution.effect (r : ExclusionResolution) (a : UnknownCreditorCase) (route : ExclusionRoute)
    (refs : List String) : Guard :=
  let m := a.property.mortgage
  .all [.check "Ausschließungsbeschluss gehört zur konkreten Hypothek und zum einschlägigen Aufgebotsweg"
      (!r.id.isEmpty && !r.court.isEmpty && r.proceeding == a.id && r.mortgage == m.id &&
        r.land == m.land.id && r.route == route),
    r.filed.seen m.asOf "Aufgebotsverfahren ist beantragt" refs,
    r.resolved.seen m.asOf "Die gerichtliche Entscheidung über diese Hypothekenposition ist tatsächlich ergangen" refs,
    order r.filed r.resolved refs, order (.occurred a.review) r.resolved refs,
    premise "Die konkrete Verfahrensentscheidung ist im maßgeblichen Verfahren rechtlich wirksam getroffen" r.procedureLegallyEffective refs,
    premise "Beschluss schließt den unbekannten Gläubiger gerade mit diesem Recht aus" r.excludesThisCreditorFromThisRight refs,
    r.final.seen m.asOf "Die konkrete Ausschließungsentscheidung ist rechtskräftig" refs,
    order r.resolved r.final refs,
    premise "Rechtskraft und ihr Zeitpunkt sind rechtlich festgestellt" r.finalityLegallyEstablished refs]

private def ExclusionResolution.paperGuard (r : ExclusionResolution) (refs : List String) : Guard :=
  match r.letter with
  | .letter id issued correct => .all [.check "Betroffener erteilter Hypothekenbrief ist konkret bezeichnet" !id.isEmpty,
      order issued r.final refs, premise "Genau dieser Brief wurde dem ausgeschlossenen Gläubiger für die bezeichnete Hypothek erteilt" correct refs]
  | .book .yes => .bottom
  | .disputed | .book .disputed => premise "Betroffener erteilter Hypothekenbrief oder dessen Ausschluss ist streitig" .disputed refs
  | _ => gap "Betroffener erteilter Hypothekenbrief oder rechtlich belegter Ausschluss" refs

private def ExclusionResolution.paperId (r : ExclusionResolution) : String :=
  match r.letter with | .letter paper _ _ => paper | _ => r.mortgage

def longExclusionRules (d : LongExclusion) (r : ExclusionResolution) : List (Branch String) :=
  let a := d.matter
  let refs := [creditorUnknownSource, calendarTermSource]
  let eligible := d.eligible
  let exclusion := Guard.all [eligible, r.effect a .tenYears refs]
  let ordinary := match d.scope with
    | .individualMortgage => Guard.top
    | .wholeJointMortgage | .parcelOfJointMortgage => .bottom
    | .unknown => gap "Einzelhypothek oder Sondertatbestand für die Gesamthypothek nach § 1175 Absatz 2" [exclusionOwnerSource]
    | .disputed => premise "Die Einordnung als Einzelhypothek oder Gesamthypothek ist streitig" .disputed [exclusionOwnerSource]
  let term := match d.payment with
    | .fixed due legally => .all [fullyReviewed "Zahlungszeit ist für die Forderung kalendermäßig bestimmt" legally refs,
        match d.span? with
        | some span => .check "Der rechnerische Beginn unterschreitet die Tagesgrenze nach dem Zahlungstag nicht"
            ((atDate (due.addDays 1)).noLaterThan span.starts)
        | none => gap "Bestimmung des rechnerischen Fristbeginns" refs]
    | .noCalendarTerm _ => .bottom
    | .unknown => gap "Kalendermäßig bestimmte Zahlungszeit als Untergrenze" refs
    | .disputed => premise "Kalendermäßig bestimmte Zahlungszeit ist streitig" .disputed refs
  [branch "1170-unidentified-creditor-is-eligible-for-exclusion-by-ten-year-route" [creditorUnknownSource] a.id
      "Der rechtlich unbekannte Gläubiger kann im bezeichneten Aufgebot ausgeschlossen werden. Die Zehnjahresgrenze und das Fehlen eines fristgerechten Anerkenntnisses sind belegt."
      eligible (.occurred a.review),
   branch "1170-calendar-payment-day-is-a-minimum-start-of-period" [calendarTermSource] a.id
      "Bei kalendermäßiger Zahlungszeit beginnt die Frist frühestens nach Ablauf des Zahlungstags. Die Fristachse des Falls berücksichtigt diese Untergrenze."
      (.all [a.guard refs, d.establishedClock, term]) (d.span?.map (fun span => .occurred span.starts) |>.getD .unknown),
   branch "1170-owner-acquires-on-finality-of-the-specific-exclusion" [exclusionOwnerSource] a.property.id
      s!"Mit Rechtskraft des konkret zugeordneten Ausschließungsbeschlusses erwirbt {r.ownerAtFinality} als Eigentümer die Hypothekenposition."
      (.all [exclusion, ordinary, .check "Eigentümer beim Rechtskrafteintritt ist konkret bezeichnet" !r.ownerAtFinality.isEmpty,
        premise "Diese Person war bei Rechtskrafteintritt Eigentümer dieses Grundstücks" r.wasOwnerAtFinality [exclusionOwnerSource]]) r.final,
   branch "1170-brief-loses-force-on-finality-of-the-specific-exclusion" [exclusionLetterSource] r.paperId
      "Der einschlägige, dem Gläubiger ausgestellte Hypothekenbrief wird mit Rechtskraft des Ausschließungsbeschlusses kraftlos."
      (.all [exclusion, r.paperGuard [exclusionLetterSource]]) r.final]

inductive DepositAuthority where
  | canSatisfy (owner : OwnerCase) (basis : PaymentBasis)
  | canTerminate (legallyEntitledToTerminate : Evidence)
  | unknown | disputed
  deriving Repr

inductive RegisteredInterest where
  | noRate (noApplicableRateRecorded : Evidence)
  | rate (value : MortgageEstablishmentAndScope.Rate) (actuallyRecordedForThisClaim : Evidence)
  | unknown | disputed
  deriving Repr

structure DepositInterestPeriod where
  id : String
  deposit : String
  claim : String
  accruedIn : Std.Time.Year.Offset
  requiredAmount : Money
  paidAmount : Money
  assessedInThisAccrualYear : Evidence := .unknown
  alreadyBelongsToThisDemand : Evidence := .unknown
  paidAt : Observation := .unknown
  paidForThisCreditorAndTranche : Evidence := .unknown
  deriving Repr

structure DepositCase where
  matter : UnknownCreditorCase
  id : String
  claim : String
  byOwner : String
  office : String
  authority : DepositAuthority := .unknown
  depositedAt : Observation := .unknown
  ownerActuallyEntitledAtDeposit : Evidence := .unknown
  owedPrincipal : Money
  principalDeposited : Money
  correctlyDepositedForThisUnknownCreditor : Evidence := .unknown
  effectiveWaiverOfRightToWithdraw : Evidence := .unknown
  interest : RegisteredInterest := .unknown
  interestPeriods : List DepositInterestPeriod := []
  interestPositionsFullyAssessed : Evidence := .unknown
  deriving Repr

private def DepositCase.authorized (d : DepositCase) : Guard :=
  let refs := [depositExclusionSource]
  let a := d.matter
  let m := a.property.mortgage
  match d.authority with
  | .canSatisfy owner basis =>
    .all [.check "Befriedigungsrecht betrifft die Hypothek, die gesicherte Forderung und denselben Eigentümer"
        (owner.mortgage.id == m.id && owner.mortgage.securedClaim == m.securedClaim &&
         owner.mortgage.land.id == m.land.id && owner.mortgage.owner == a.owner &&
         sameMoment owner.mortgage.asOf m.asOf),
      observedTime d.depositedAt refs "Zeitbezug zur Befugnis des Eigentümers bei Hinterlegung" (basis.allows owner)]
  | .canTerminate valid => premise "Dieser Eigentümer ist bei der Hinterlegung zur konkreten Kündigung berechtigt" valid refs
  | .unknown => gap "Berechtigung zur Befriedigung oder Kündigung bei dieser Hinterlegung" refs
  | .disputed => premise "Befugnis zur Befriedigung oder Kündigung ist streitig" .disputed refs

def DepositCase.principalGuard (d : DepositCase) : Guard :=
  let a := d.matter
  let m := a.property.mortgage
  let refs := [depositExclusionSource]
  .all [a.guard refs, d.authorized,
    .check "Hinterlegung ist dem Eigentümer, der gesicherten Forderung und der zuständigen Stelle zugeordnet"
      (!d.id.isEmpty && !d.office.isEmpty && d.claim == m.securedClaim && d.byOwner == a.owner),
    d.depositedAt.seen a.review "Der Hauptforderungsbetrag ist für den unbekannten Gläubiger tatsächlich hinterlegt" refs,
    premise "Diese Person ist bei der Hinterlegung berechtigter Grundstückseigentümer" d.ownerActuallyEntitledAtDeposit refs,
    .check "Der volle Hauptforderungsbetrag ist in derselben Geldeinheit hinterlegt"
      (d.owedPrincipal.positive && d.owedPrincipal == d.principalDeposited &&
        d.owedPrincipal.currencyUnit == a.property.nominal.currencyUnit &&
        d.owedPrincipal.units ≤ a.property.nominal.units),
    premise "Hinterlegungsgrund, Betrag und Hinterlegungsstelle sind im geprüften Fall rechtlich zugeordnet"
      d.correctlyDepositedForThisUnknownCreditor refs,
    premise "Der Eigentümer hat für diese konkrete Hinterlegung wirksam auf das Recht zur Rücknahme verzichtet"
      d.effectiveWaiverOfRightToWithdraw refs]

def firstRelevantInterestYear (final : Deadlines.Date) : Std.Time.Year.Offset :=
  Std.Time.Year.Offset.ofInt (final.year.toInt - 4)

private def DepositInterestPeriod.inRelevantYears (p : DepositInterestPeriod) (final : Deadlines.Date) : Bool :=
  (compare (firstRelevantInterestYear final) p.accruedIn).isLE

private def DepositInterestPeriod.guard (p : DepositInterestPeriod) (d : DepositCase)
    (final : Moment) : Guard :=
  let refs := [depositInterestSource, depositCalendarSource]
  let identity := Guard.all [
    .check "Zinszeile betrifft die genaue Einzelforderung und Hinterlegung" (!p.id.isEmpty && p.deposit == d.id && p.claim == d.claim),
    premise "Zinsbetrag ist der bezeichneten Entstehungsperiode im Kalenderjahr und der konkreten Forderung rechtlich zugeordnet"
      p.assessedInThisAccrualYear refs]
  let excused := Guard.any [Guard.check "Entstehungsperiode des Zinses ist älter als das vierte Kalenderjahr vor Rechtskraft"
      (!p.inRelevantYears final.day), .deny (premise "Zinsbestandteil gehört zu der rechtlich belegten Forderung" p.alreadyBelongsToThisDemand refs)]
  let deposited := Guard.all [
    premise "Zinsbestandteil gehört zur rechtlich belegten Forderung" p.alreadyBelongsToThisDemand refs,
    .check "Die konkret erforderlichen Zinsen sind in voller Höhe und derselben Geldeinheit hinterlegt"
      (p.requiredAmount.positive && p.requiredAmount.currencyUnit == d.owedPrincipal.currencyUnit &&
        p.paidAmount.currencyUnit == p.requiredAmount.currencyUnit && p.requiredAmount.units ≤ p.paidAmount.units),
    p.paidAt.seen final "Hinterlegung dieses Zinsausschnitts ist bis zum für das Verfahren rechtlich maßgeblichen Zeitpunkt erfolgt" refs,
    premise "Diese Zinsen sind korrekt für den unbekannten Gläubiger hinterlegt" p.paidForThisCreditorAndTranche refs]
  .all [identity, .any [excused, deposited]]

def DepositCase.interestGuard (d : DepositCase) (reviewFinal : Observation) : Guard :=
  let refs := [depositInterestSource, depositCalendarSource]
  match d.interest with
  | .noRate verified => fullyReviewed "Ein für diese Forderung maßgeblicher Zinssatz war nachweislich nicht im Grundbuch eingetragen" verified refs
  | .rate value entered =>
    .all [.check "Eintrag bezeichnet einen bestimmten Zinssatz" value.valid,
      premise "Dieser Zinssatz war für die geprüfte Forderung im Grundbuch eingetragen" entered refs,
      fullyReviewed "Erforderliche Zinspositionen sind für die zugeordnete Hinterlegung vollständig erhoben" d.interestPositionsFullyAssessed refs,
      .check "Einzelne Zinspositionen sind eindeutig identifiziert"
        ((d.interestPeriods.map (·.id)).eraseDups.length == d.interestPeriods.length),
      reviewFinal.seen d.matter.property.mortgage.asOf "Maßgebliches Rechtskraftdatum für die Zinsgrenze ist aus der Zeitleiste bestimmt" refs,
      observedTime reviewFinal refs "Kalenderjahr der rechtlich maßgeblichen Rechtskraft für die Zinsgrenze" fun final =>
        .all (d.interestPeriods.map (fun p => p.guard d final))]
  | .unknown => gap "Eintragung des Zinssatzes und rechtlich einschlägige Zinspositionen" refs
  | .disputed => premise "Eintragung des Zinssatzes oder benötigte Zinspositionen sind streitig" .disputed refs

inductive OrdinaryDepositDischarge where
  | alreadySatisfied (when : Observation) (legallyExtinguishesByDeposit : Evidence)
  | noEarlierSatisfaction (legallyExcluded : Evidence)
  | unknown | disputed
  deriving Repr

structure DepositedCreditorReport where
  proceeding : String
  deposit : String
  office : String
  claimant : String
  received : Observation := .unknown
  actuallyCreditorOfDeposit : Evidence := .unknown
  legallyRelevantReport : Evidence := .unknown
  deriving Repr

structure ReportHistory where
  proceeding : String
  entries : List DepositedCreditorReport := []
  reviewedThrough : Observation := .unknown
  exhaustivelyChecked : Evidence := .unknown
  deriving Repr

private def DepositCase.noTimelyReport (d : DepositCase) (h : ReportHistory)
    (span : Deadline) : Guard :=
  let refs := [depositExpirySource]
  let m := d.matter.property.mortgage
  let known := match span.observation.when?, h.reviewedThrough.when? with
    | some firstAfter, some untilReview =>
      if h.proceeding == d.matter.id && firstAfter.noLaterThan untilReview && untilReview.noLaterThan m.asOf then
        premise "Weitere rechtlich erhebliche rechtzeitige Meldung bei der Hinterlegungsstelle"
          (match h.exhaustivelyChecked with | .yes => .no | .disputed => .disputed | _ => .unknown) refs
      else gap "Meldeakte deckt das identische Verfahren bis zur maßgeblichen Grenze nicht ab" refs
    | _, _ => gap "Zeitliche Reichweite der Erhebung zur Meldung des Gläubigers" refs
  .deny (.any (known :: h.entries.map fun report => .all [
    .check "Meldung betrifft den konkreten Gläubiger, dieselbe Hinterlegung und zuständige Hinterlegungsstelle"
      (report.proceeding == d.matter.id && report.deposit == d.id && report.office == d.office && !report.claimant.isEmpty),
    span.before report.received m.asOf "Die konkrete Meldung ist vor Ablauf der Frist zugegangen" refs,
    order d.depositedAt report.received refs,
    premise "Die sich meldende Person ist tatsächlich der Gläubiger dieses hinterlegten Betrags"
      report.actuallyCreditorOfDeposit refs,
    premise "Es handelt sich um eine rechtlich erhebliche Meldung gegenüber der Hinterlegungsstelle"
      report.legallyRelevantReport refs]))

def DepositCase.thirtyYears (r : ExclusionResolution) : Deadline :=
  match r.final with
  | .occurred t =>
    match (Deadlines.evaluate .statute (.period t.day .event (.years 30) .other)).firstAfter? with
    | some date => .known date | none => .unknown
  | .disputed => .disputed
  | _ => .unknown

def depositExclusionRules (d : DepositCase) (r : ExclusionResolution) (before : OrdinaryDepositDischarge)
    (reports : ReportHistory) : List (Branch String) :=
  let a := d.matter
  let m := a.property.mortgage
  let refs := [depositExclusionSource, depositInterestSource, depositCalendarSource]
  let calendarFinal := match r.finalityLegallyEstablished with
    | .yes => r.final
    | .disputed => .disputed
    | _ => .unknown
  let eligibility := Guard.all [d.principalGuard, d.interestGuard calendarFinal]
  let actual := Guard.all [eligibility, r.effect a .deposit refs,
    order d.depositedAt r.resolved refs]
  let earlier := match before with
    | .alreadySatisfied atTime accepted =>
      let presumed := Guard.all [atTime.seen m.asOf "Befriedigung nach den allgemeinen Hinterlegungsregeln ist bereits bewirkt" [satisfactionFictionSource],
        order d.depositedAt atTime [satisfactionFictionSource], order atTime r.final [satisfactionFictionSource] true,
        premise "Nach eigenständigem Hinterlegungsrecht hatte die Befriedigung bereits früher eingesetzt" accepted [satisfactionFictionSource]]
      if presumed.established then presumed
      else if accepted == .disputed || presumed.established false then
        premise "Behauptete frühere Befriedigung ist mit dem rechtlich festgestellten Ablauf nicht vereinbar oder streitig"
          .disputed [satisfactionFictionSource]
      else gap "Rechtlich einschlägiger Zeitpunkt einer behaupteten früheren Befriedigung" [satisfactionFictionSource]
    | .noEarlierSatisfaction checked =>
      .deny (fullyReviewed "Eine bereits vor Rechtskraft bewirkte Befriedigung nach allgemeinem Hinterlegungsrecht ist rechtlich ausgeschlossen"
        checked [satisfactionFictionSource])
    | .unknown => gap "Früherer Eintritt einer Befriedigung durch Hinterlegung" [satisfactionFictionSource]
    | .disputed => premise "Frühere Befriedigung durch Hinterlegung ist streitig" .disputed [satisfactionFictionSource]
  let expiry := DepositCase.thirtyYears r
  let ended := Guard.all [actual, expiry.elapsed m.asOf [depositExpirySource], d.noTimelyReport reports expiry]
  let rateOnly := match d.interest with
    | .noRate proof => fullyReviewed "Kein einschlägiger Zinssatz im Grundbuch" proof [depositInterestSource]
    | .rate .. => .bottom
    | .unknown => gap "Eintragung des Zinssatzes für die Hinterlegung" [depositInterestSource]
    | .disputed => premise "Eintragung des Zinssatzes für die Hinterlegung ist streitig" .disputed [depositInterestSource]
  let periodRules := d.interestPeriods.map fun p =>
    let scope := match d.interest with
      | .rate rate entered => Guard.all [.check "Bezeichneter Zinssatz ist bestimmt" rate.valid,
          premise "Zinssatz ist für genau diese Einzelforderung im Grundbuch eingetragen" entered [depositInterestSource]]
      | _ => .bottom
    branch "1171-older-interest-tranche-need-not-be-deposited" [depositCalendarSource] p.id
      "Zinsen dieses vor dem vierten Kalenderjahr vor der Rechtskraft liegenden Zeitraums brauchen nicht hinterlegt zu werden."
      (.all [d.principalGuard, scope, .check "Zinszeile gehört zur zugeordneten Forderung und Hinterlegung" (p.deposit == d.id && p.claim == d.claim),
        premise "Zinsausschnitt liegt tatsächlich im bezeichneten Kalenderjahr" p.assessedInThisAccrualYear [depositCalendarSource],
        observedTime calendarFinal [depositCalendarSource] "Rechtskraftdatum als Jahresbezug" fun time =>
          .check "Aufgelaufene Zinsen stammen aus einem früheren Kalenderjahr" (!p.inRelevantYears time.day)]) r.final
  [branch "1171-unidentified-creditor-is-eligible-for-exclusion-by-deposit" [depositExclusionSource] d.id
      "Der unbekannte Gläubiger kann im bezeichneten Aufgebot bei wirksamer Hinterlegung unter Rücknahmeverzicht ausgeschlossen werden."
      eligibility d.depositedAt,
   branch "1171-deposit-interest-not-required-without-recorded-rate" [depositInterestSource] d.id
      "Mangels eingetragenen Zinssatzes braucht der Eigentümer für diesen Aufgebotsweg keine Zinsen zu hinterlegen."
      (.all [d.principalGuard, rateOnly]) d.depositedAt,
   branch "1171-creditor-deemed-satisfied-at-finality" [satisfactionFictionSource] d.id
      "Der ausgeschlossene Gläubiger gilt mit Rechtskraft als befriedigt. Eine bereits vorher wirkende Befriedigung ist für diesen Fall ausgeschlossen."
      (.all [actual, .deny earlier]) r.final,
   branch "1171-earlier-satisfaction-under-ordinary-deposit-rules" [satisfactionFictionSource] d.id
      "Die Befriedigung des später durch Aufgebot ausgeschlossenen Gläubigers wirkte nach den einschlägigen Hinterlegungsregeln bereits vor Rechtskraft."
      (.all [actual, earlier]) (match before with | .alreadySatisfied t _ => t | _ => .unknown),
   branch "1171-issued-letter-loses-force-at-finality" [depositLetterSource] r.paperId
      "Der für die Hypothek erteilte Brief des ausgeschlossenen Gläubigers wird mit Rechtskraft kraftlos."
      (.all [actual, r.paperGuard [depositLetterSource]]) r.final,
   branch "1171-creditor-loses-deposit-right-after-thirty-years" [depositExpirySource] d.id
      "Das Recht des Gläubigers auf den konkret hinterlegten Betrag erlischt nach dreißig Jahren ohne rechtzeitige Meldung bei der Hinterlegungsstelle."
      ended expiry.observation,
   branch "1171-depositor-can-reclaim-despite-original-waiver" [withdrawalSource] d.id
      s!"Der konkret bezeichnete Hinterleger {d.byOwner} ist nach Erlöschen des Rechts des Gläubigers zur Rücknahme berechtigt."
      ended expiry.observation] ++ periodRules

inductive JointOwnerCause where
  | unarisenClaim (stillUnarisen : Evidence)
  | extinguishedClaim (legallyExtinguished : Evidence) (noCompetingDebtorRecourse : Evidence)
  | pendingDelivery (letter : LetterForm) (pending : HandoverHistory)
  | unknown | disputed
  deriving Repr

structure JointOwnerPortfolio where
  id : String
  singleClaim : String
  nominalSlice : Money
  whenOwnerAllocation : Observation
  members : List OwnerAllocation
  membersCompletelyIdentified : Evidence := .unknown
  belongedToSameJointMortgage : Evidence := .unknown
  cause : JointOwnerCause := .unknown
  deriving Repr

private def JointOwnerPortfolio.memberSupports (f : JointOwnerPortfolio) (p : OwnerAllocation) : Guard :=
  let refs := [jointOwnerSource]
  let m := p.portion.mortgage
  let case := match f.cause with
    | .unarisenClaim status => (MortgageOwnerAndDebtorProtection.unarisenClaimOwnerRule p status).guard
    | .extinguishedClaim proof outside =>
      (MortgageOwnerAndDebtorProtection.ordinaryExtinctionOwnerRule
        ⟨p, f.nominalSlice, proof, outside⟩).guard
    | .pendingDelivery letter history =>
      (MortgageOwnerAndDebtorProtection.beforeDeliveryOwnerRule ⟨p, letter, history⟩).guard
    | .unknown => gap "Eine zueinander passende Fallgruppe des § 1163 ist für die Gesamthypothek zu bestimmen" refs
    | .disputed => premise "Gemeinsame Anspruchslage nach § 1163 ist streitig" .disputed refs
  .all [.check "Dieses Grundstück haftet für die konkret bezeichnete gemeinsame Forderung im passenden nominellen Umfang"
      (m.securedClaim == f.singleClaim && p.portion.nominal.currencyUnit == f.nominalSlice.currencyUnit &&
        f.nominalSlice.units ≤ p.portion.nominal.units),
    order f.whenOwnerAllocation p.assessment refs,
    order p.assessment f.whenOwnerAllocation refs, case]

def JointOwnerPortfolio.guard (f : JointOwnerPortfolio) : Guard :=
  let refs := [jointOwnerSource]
  let parcels := f.members.map (·.portion.mortgage.land.id)
  let supports := f.members.map f.memberSupports
  .all [.check "Die bezeichnete gemeinsame Forderung und Hypothekenposition sind nummerisch abgegrenzt"
      (!f.id.isEmpty && !f.singleClaim.isEmpty && f.nominalSlice.positive),
    fullyReviewed "Alle mit dieser Gesamthypothek belasteten Grundstücke sind vollständig bezeichnet" f.membersCompletelyIdentified refs,
    premise "Für die zugeordneten Grundstücke bestanden die Hypotheken als rechtlich gemeinsam verbundene Hypothek derselben Forderung"
      f.belongedToSameJointMortgage refs,
    premise "Mindestens zwei unterscheidbare Grundstücke der vollständig bezeichneten Gesamthypothek sind erfasst"
      (if f.membersCompletelyIdentified == .yes && (parcels.length < 2 || parcels.eraseDups.length != parcels.length)
       then .disputed else .yes) refs,
    .all supports]

def jointOwnerAcquisitionRule (f : JointOwnerPortfolio) : Branch String :=
  let holders := String.intercalate ", " (f.members.map (·.owner)).eraseDups
  branch "1172-joint-mortgage-belongs-collectively-to-owners-in-section-1163-case" [jointOwnerSource] f.id
    s!"Die bezeichnete Gesamthypothek steht für diesen Rechtsausschnitt den Eigentümern ({holders}) gemeinschaftlich zu."
    f.guard f.whenOwnerAllocation

structure NetParcelValue where
  parcel : String
  mortgage : String
  marketValue : Money
  priorCharges : Money
  bothValuationsLegallyEstablished : Evidence := .unknown
  allRelevantPriorChargesIncluded : Evidence := .unknown
  deriving Repr

def NetParcelValue.netUnits (v : NetParcelValue) : Nat := v.marketValue.units - v.priorCharges.units

private def NetParcelValue.qualifies (v : NetParcelValue) (f : JointOwnerPortfolio) : Guard :=
  let refs := [jointNetValueSource]
  .all [.check "Wertermittlung ist dem belasteten Grundstück und seiner enthaltenen Einzelhypothek zugeordnet"
      (f.members.any fun p => p.portion.mortgage.land.id == v.parcel && p.portion.mortgage.id == v.mortgage),
    .check "Grundstückswerte, vorrangige Belastungen und zu verteilender Betrag werden in derselben Geldeinheit geführt"
      (v.marketValue.currencyUnit == f.nominalSlice.currencyUnit && v.priorCharges.currencyUnit == f.nominalSlice.currencyUnit),
    fullyReviewed "Grundstückswert und Werte der rechtlich vorrangigen Belastungen sind bestimmt" v.bothValuationsLegallyEstablished refs,
    fullyReviewed "Sämtliche relevanten vorrangigen Belastungen sind für dieses Grundstück erfasst" v.allRelevantPriorChargesIncluded refs,
    if v.priorCharges.units ≤ v.marketValue.units then .top
    else gap "Abzug oberhalb des Grundstückswerts liegt außerhalb des hier geprüften nichtnegativen Wertmaßstabs" refs]

structure ExactShare where
  numerator : Nat
  denominator : Nat
  currencyUnit : String
  deriving BEq, DecidableEq, Repr

def totalNetValue (values : List NetParcelValue) : Nat := (values.map (·.netUnits)).sum

def allotmentNumerators (nominal : Nat) (values : List NetParcelValue) : List Nat :=
  values.map (fun v => nominal * v.netUnits)

theorem weightedNumeratorsSumToNominalTimesTotalNetValue (nominal : Nat) (values : List NetParcelValue) :
    (allotmentNumerators nominal values).sum = nominal * totalNetValue values := by
  induction values with
  | nil => simp [allotmentNumerators, totalNetValue]
  | cons head tail ih =>
    simp [allotmentNumerators, totalNetValue, Nat.mul_add] at ih ⊢
    rw [ih]

structure JointDivisionClaim where
  id : String
  owner : String
  parcel : String
  mortgage : String
  noDifferentAgreement : Evidence := .unknown
  values : List NetParcelValue
  valuesUseSameVerifiedValuationDate : Evidence := .unknown
  deriving Repr

def JointDivisionClaim.exactShare? (d : JointDivisionClaim) (f : JointOwnerPortfolio) : Option ExactShare := do
  let v ← d.values.find? (fun v => v.parcel == d.parcel && v.mortgage == d.mortgage)
  let sum := totalNetValue d.values
  if sum == 0 then none
  else some ⟨f.nominalSlice.units * v.netUnits, sum, f.nominalSlice.currencyUnit⟩

private def JointDivisionClaim.valuationGuard (d : JointDivisionClaim) (f : JointOwnerPortfolio) : Guard :=
  let refs := [jointSharesSource, jointNetValueSource]
  let allParcels := f.members.map (·.portion.mortgage.land.id)
  let inValuation := d.values.map (·.parcel)
  .all [.check "Ermittelte Werte betreffen verschiedene Grundstücke desselben Portfolios"
      (inValuation.eraseDups.length == inValuation.length && inValuation.all allParcels.contains),
    if allParcels.all inValuation.contains then .top else gap "Wertermittlungen zu weiteren belasteten Grundstücken fehlen" refs,
    fullyReviewed "Die vergleichbaren rechtlich maßgeblichen Werte beziehen sich auf denselben Bewertungsstichtag"
      d.valuesUseSameVerifiedValuationDate refs,
    .all (d.values.map (fun v => v.qualifies f)),
    if 0 < totalNetValue d.values then .top
    else gap "Gesamtnettowert ist für die Verhältnisrechnung positiv festzustellen" refs]

def JointDivisionClaim.guard (d : JointDivisionClaim) (f : JointOwnerPortfolio) : Guard :=
  let refs := [jointSharesSource, jointNetValueSource]
  .all [f.guard, .check "Verlangen betrifft einen tatsächlichen Eigentümer eines zugeordneten Grundstücks"
      (!d.id.isEmpty && f.members.any (fun p =>
        p.owner == d.owner && p.portion.mortgage.land.id == d.parcel && p.portion.mortgage.id == d.mortgage)),
    premise "Eine vom gesetzlichen Teilungsmaßstab abweichende Vereinbarung ist ausgeschlossen" d.noDifferentAgreement refs,
    d.valuationGuard f]

def jointDivisionDemandRule (d : JointDivisionClaim) (f : JointOwnerPortfolio) : Branch String :=
  let refs := [jointSharesSource, jointNetValueSource]
  let amount := match d.exactShare? f with
    | some share => s!"{share.numerator}/{share.denominator} {share.currencyUnit}"
    | none => "ein noch zu bestimmender Teilbetrag"
  branch "1172-owner-can-demand-limitation-and-allotment-according-to-net-values" refs d.parcel
    s!"Der Eigentümer kann Beschränkung und Zuteilung der Hypothek auf seinem Grundstück im gesetzlichen Nettowertverhältnis verlangen ({amount})."
    (d.guard f) f.whenOwnerAllocation

structure DividedAllocationEntry where
  division : String
  portfolio : String
  parcel : String
  mortgage : String
  allottedTo : String
  appliedShare : ExactShare
  entered : Observation := .unknown
  allottedToIsQualifiedOwnerAtEntry : Evidence := .unknown
  distributionAccordingTo1132Completed : Evidence := .unknown
  deriving Repr

def ExactShare.sameAmount (a b : ExactShare) : Bool :=
  a.currencyUnit == b.currencyUnit && a.denominator > 0 && b.denominator > 0 &&
    a.numerator * b.denominator == b.numerator * a.denominator

def jointDivisionEntryRule (d : JointDivisionClaim) (f : JointOwnerPortfolio) (e : DividedAllocationEntry)
    (assessment : Moment) : Branch String :=
  let refs := [jointSharesSource, MortgageOnMultipleParcels.allocationSource, MortgageOnMultipleParcels.allocationProcedureSource]
  branch "1172-1132-established-allotment-and-limited-mortgage-share" refs d.parcel
    "Die Hypothek auf dem konkret bezeichneten Grundstück ist auf den festgestellten Anteil beschränkt und dem jeweiligen Eigentümer zugeteilt."
    (.all [d.guard f,
      .check "Wirksamkeitsprüfung betrifft denselben Anspruch auf Zuteilung, Empfänger und rechtlich errechneten Anteil"
        (e.division == d.id && e.portfolio == f.id && e.parcel == d.parcel && e.mortgage == d.mortgage &&
          e.allottedTo == d.owner),
      match d.exactShare? f with
      | some amount => .check "Die eingetragene Rechtsänderung verwendet denselben exakten Teilbetrag"
          (e.appliedShare.sameAmount amount)
      | none => gap "Der exakte Teilbetrag zum Vergleich mit dem Grundbuchvollzug ist noch zu bestimmen" refs,
      e.entered.seen assessment "Die tatsächlich wirksame Verteilung und Zuordnung im Grundbuchverfahren ist erfolgt" refs,
      order f.whenOwnerAllocation e.entered refs,
      premise "Empfangende Person ist beim Vollzug zur Zuteilung als Eigentümer berechtigt"
        e.allottedToIsQualifiedOwnerAtEntry refs,
      premise "Die weiteren rechtlichen Voraussetzungen der tatsächlich ausgeführten Verteilung nach § 1132 Absatz 2 sind belegt"
        e.distributionAccordingTo1132Completed refs]) e.entered

private def has (rules : List (Branch String)) (id : String) : Bool :=
  rules.any fun b => b.id == id && b.supported
private def refuted (rules : List (Branch String)) (id : String) : Bool :=
  rules.any fun b => b.id == id && b.guard.established false
private def openBy (rules : List (Branch String)) (id : String) : Bool :=
  rules.any fun b => b.id == id && !b.supported && !(b.guard.established false)
private def eventFor (rules : List (Branch String)) (id : String) : Option Tick :=
  ((rules.find? (·.id == id)).filter Branch.supported).bind (·.eventAt)

private def date (year : Std.Time.Year.Offset) (month : Std.Time.Month.Ordinal) (day : Std.Time.Day.Ordinal) : Moment :=
  atDate (Std.Time.PlainDate.ofYearMonthDayClip year month day)
private def historical (year : Std.Time.Year.Offset) (month : Std.Time.Month.Ordinal) (day : Std.Time.Day.Ordinal) : Observation :=
  .occurred (date year month day)
private def happened (month : Std.Time.Month.Ordinal) (day : Std.Time.Day.Ordinal) : Observation :=
  historical 2026 month day
private def occurrence (label : String) (m : Moment) : PerformanceBreach.Occurrence := ⟨label, m.tick?.getD 0, .yes⟩
private def recorded (a : α) : PerformanceBreach.Record α := ⟨some a, .yes⟩
private def money (cents : Nat) : Money := ⟨cents, "EUR-Cent"⟩

private def m : MortgageRef := ⟨"Hypothek M", ⟨"Grundstück A", .land⟩, "Olga", "Gläubiger Gabriel",
  "Forderung F", .yes, date 2065 11 15⟩
private def portion : SecuredPortion := ⟨"Haftungsumfang H", m, money 10000, historical 2009 1 4, .yes, .yes⟩
private def letter : LetterForm := .letter "Brief B" (historical 2009 1 10) .yes

private def debtorPosition : DebtorPosition := ⟨portion, m.owner, "Dieter", m.creditor, happened 3 10, .yes, .yes, .yes, .yes⟩
private def debtorPay : DebtorSatisfaction := ⟨"Befriedigung Z", m.id, m.land.id, m.securedClaim, debtorPosition.debtor,
  debtorPosition, money 10000, .satisfaction .yes, .yes⟩
private def debtorInterest : DebtorDocumentStanding := ⟨debtorPosition, "Urkundenprüfung U", .yes, "", .no⟩
private def otherDebtorInterest : DebtorDocumentStanding := { debtorInterest with
  hypotheticalAcquisitionOnSatisfaction := .no
  differentLegalInterestGround := "Belegtes rechtliches Interesse an eingetragener Teillöschung"
  specificCorrectionInterest := .yes }
private def wantLetter : DebtorDocumentRequest := ⟨"Verlangen V", debtorInterest.matter, debtorPosition.debtor, m.creditor,
  m.id, happened 3 12, .paid debtorPay .yes, .mortgageLetter "Brief B" .yes⟩
private def wantOtherWithOffer : DebtorDocumentRequest := { wantLetter with
  exchange := .concurrentOffer (money 10000) (money 10000) .yes
  item := .otherDocument "Löschungsbewilligung E" .yes }
private def partialBrief : PartialDocumentation := ⟨debtorPay.id, m.id, m.land.id, "Brief B", .yes, .principal, .yes,
  .correction "Grundbuchamt G" .yes, .unknown⟩
private def debtorPartial : PartialDebtorDocuments := ⟨debtorInterest.matter, { debtorPay with amountSatisfied := money 4000 }, .yes,
  partialBrief, debtorPosition.atEvent, .yes⟩

private def waiverEntry : WaiverRegistration := ⟨"Verzicht V", "Grundbuchamt G", m.id, m.land.id, money 4000, happened 4 12, .yes⟩
private def waiver : Waiver := {
  id := waiverEntry.matter
  property := portion
  creditor := m.creditor
  registry := waiverEntry.registry
  registryCompetent := .yes
  ownerOnDeclaration := m.owner
  ownerAtEntry := m.owner
  ownsAtEntry := .yes
  declared := happened 3 2
  recipient := .registry waiverEntry.registry
  scope := .individualMortgage
  amount := waiverEntry.amount
  rightAndAuthorityAtDeclaration := .yes
  declarationLegallyEffectiveOtherwise := .yes
  waiverUsesOrdinaryRegistrationRegime := .yes
  declarationContinuesAtEntry := .yes
  entry := waiverEntry
  affectedThirdRights := ⟨[], .yes⟩
  restriction := .noneRelevant }
private def waiverNotEntered : Waiver := { waiver with entry := { waiverEntry with actualEntry := .absent } }
private def waiveAfterOwnerChange : Waiver := { waiver with
  recipient := .owner m.owner .yes
  ownerAtEntry := "Neue Eigentümerin Klara" }
private def authorizedAdvance : Waiver := { waiverNotEntered with
  recipient := .owner m.owner .yes
  authorization := some ⟨waiver.id, waiver.registry, m.id, m.owner, happened 3 4, .yes⟩ }
private def waivedPart : PartialWaiverReview := ⟨m.owner,
  { partialBrief with settlement := waiver.id }, waiver.entry.actualEntry, .yes⟩
private def thirdRightNoConsent : LandRegisterTransactions.ThirdBurden := {
  right := "Drittrecht D"
  holder := "Dritte Dora"
  position := .directlyOnRight
  burdenExistsForThisDisposition := .yes
  consent := ⟨none, .yes⟩ }
private def thirdRightWithConsent : LandRegisterTransactions.ThirdBurden := { thirdRightNoConsent with
  consent := recorded ⟨occurrence "Zustimmung" (date 2026 3 28), waiver.id, thirdRightNoConsent.right,
    thirdRightNoConsent.holder, .registry waiver.registry, .yes⟩ }
private def protectedWaiver : Waiver := { waiver with
  application := some ⟨waiver.id, waiver.registry, m.id, happened 3 6, .yes⟩
  restriction := .intervening m.creditor (happened 3 12) .yes .no }
private def lateWaiverApplication : Waiver := { protectedWaiver with
  application := some ⟨waiver.id, waiver.registry, m.id, happened 3 14, .yes⟩ }
private def permanentDefense : WaiverDemand := ⟨"Verlangen D", portion, "Dauerhafte Einrede D", m.creditor, m.owner,
  happened 4 8, .yes, .yes, .yes, .permanentlyExcludesClaiming .yes⟩

private def unknownMortgageCredit : UnknownCreditorCase := ⟨"Aufgebot Q", portion, m.owner, date 2032 4 5, .yes, .yes⟩
private def lastEntry : LastMortgageEntry := ⟨"Letzte Eintragung E", m.id, m.land.id, historical 2009 1 4, historical 2020 1 10, .yes, .yes⟩
private def tenYears : LongExclusion := ⟨unknownMortgageCredit, lastEntry, .fixed (date 2022 2 28).day .yes,
  ⟨m.id, [], historical 2032 4 3, .yes⟩, .individualMortgage⟩
private def recognition : RecognizedRight := ⟨"Zinszahlung Z", m.id, m.land.id, m.securedClaim, "Damals Eigentümerin Else",
  historical 2028 2 10, .yes, .yes, .interestPayment⟩
private def longDecision : ExclusionResolution := ⟨"Beschluss X", unknownMortgageCredit.id, m.id, m.land.id, "Amtsgericht G", .tenYears,
  historical 2032 4 3, historical 2032 5 1, historical 2032 5 20, .yes, .yes, .yes, "Bei Rechtskraft Eigentümerin Petra", .yes, letter⟩

private def unknownBeforeDeposit : UnknownCreditorCase := { unknownMortgageCredit with review := date 2026 6 1 }
private def deposit : DepositCase := ⟨unknownBeforeDeposit, "Hinterlegung H", m.securedClaim, m.owner, "Hinterlegungsstelle H",
  .canTerminate .yes, happened 5 20, .yes, money 10000, money 10000, .yes, .yes, .noRate .yes, [], .yes⟩
private def depositDecision : ExclusionResolution := { longDecision with
  route := .deposit
  filed := happened 6 1
  resolved := happened 7 10
  final := happened 8 10
  ownerAtFinality := m.owner }
private def proofEarlier : OrdinaryDepositDischarge := .alreadySatisfied (happened 6 5) .yes
private def noReport : ReportHistory := ⟨unknownBeforeDeposit.id, [], historical 2060 1 15, .yes⟩
private def contact : DepositedCreditorReport := ⟨unknownBeforeDeposit.id, deposit.id, deposit.office, "Später festgestellter Gläubiger",
  historical 2040 1 10, .yes, .yes⟩
private def earlyInterest : DepositInterestPeriod := ⟨"Zinsen 2021", deposit.id, deposit.claim, 2021, money 300, money 0,
  .yes, .yes, .absent, .no⟩
private def requiredInterest : DepositInterestPeriod := ⟨"Zinsen 2022", deposit.id, deposit.claim, 2022, money 380, money 380,
  .yes, .yes, happened 6 5, .yes⟩
private def withInterest : DepositCase := { deposit with
  interest := .rate ⟨5, 1⟩ .yes
  interestPeriods := [earlyInterest, requiredInterest] }

private def ownerA : OwnerAllocation := ⟨portion, m.owner, happened 3 4, .yes⟩
private def ownerB : OwnerAllocation := ⟨{ portion with
    id := "Haftungsumfang I"
    mortgage := { m with id := "Hypothek M2", owner := "Bruno", land := ⟨"Grundstück B", .land⟩ } },
  "Bruno", happened 3 4, .yes⟩
private def joint : JointOwnerPortfolio := ⟨"Gesamthypothek J", m.securedClaim, money 10000, ownerA.assessment, [ownerA, ownerB],
  .yes, .yes, .unarisenClaim .yes⟩
private def valueA : NetParcelValue := ⟨m.land.id, m.id, money 1000, money 200, .yes, .yes⟩
private def valueB : NetParcelValue := ⟨"Grundstück B", "Hypothek M2", money 2400, money 1200, .yes, .yes⟩
private def division : JointDivisionClaim := ⟨"Zuteilung Z", m.owner, m.land.id, m.id, .yes, [valueA, valueB], .yes⟩
private def allotment : DividedAllocationEntry := ⟨division.id, joint.id, m.land.id, m.id, m.owner,
  ⟨4000, 1, "EUR-Cent"⟩, happened 4 5, .yes, .yes⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2700000 in
theorem debtorUrkundenrechteDistinguishAcquisitionInterestAndPartialSatisfaction :
    has (debtorStandingRules debtorInterest) "1167-debtor-eligible-due-to-acquisition-upon-satisfaction" = true ∧
    has (debtorStandingRules otherDebtorInterest) "1167-debtor-eligible-due-to-independent-correction-interest" = true ∧
    has (debtorExchangeRules debtorInterest wantLetter) "1167-1144-debtor-can-demand-full-mortgage-letter" = true ∧
    has (debtorExchangeRules otherDebtorInterest wantOtherWithOffer) "1167-1144-debtor-can-demand-necessary-register-records" = true ∧
    refuted (debtorExchangeRules debtorInterest { wantLetter with exchange := .partialOnly })
      "1167-1144-debtor-can-demand-full-mortgage-letter" = true ∧
    has (debtorPartialRules debtorInterest debtorPartial) "1167-1145-partial-effect-must-be-endorsed" = true ∧
    has (debtorPartialRules debtorInterest debtorPartial) "1167-1145-no-delivery-of-original-letter" = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem waiverRequiresEntryAndKeepsHistoricalOwnersAndThirdRightsSeparate :
    has (waiverRules waiver) "1168-owner-acquires-on-effective-single-mortgage-waiver" = true ∧
    refuted (waiverRules waiverNotEntered) "1168-owner-acquires-on-effective-single-mortgage-waiver" = true ∧
    has (waiverRules waiveAfterOwnerChange) "1168-owner-acquires-on-effective-single-mortgage-waiver" = true ∧
    has (waiverRules authorizedAdvance) "1168-875-advance-binding" = true ∧
    has (waiverRules { waiver with affectedThirdRights := ⟨[thirdRightWithConsent], .yes⟩ })
      "1168-owner-acquires-on-effective-single-mortgage-waiver" = true ∧
    refuted (waiverRules { waiver with affectedThirdRights := ⟨[thirdRightNoConsent], .yes⟩ })
      "1168-owner-acquires-on-effective-single-mortgage-waiver" = true ∧
    has (waiverRules protectedWaiver) "1168-owner-acquires-on-effective-single-mortgage-waiver" = true ∧
    refuted (waiverRules lateWaiverApplication) "1168-owner-acquires-on-effective-single-mortgage-waiver" = true ∧
    has (waiverPartialDocumentRules waiver waivedPart) "1168-1145-letter-to-registry-for-correction-or-deletion" = true ∧
    (permanentDefenseWaiverRule permanentDefense).supported = true ∧
    (permanentDefenseWaiverRule { permanentDefense with extent := .temporary }).guard.established false = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem tenYearRouteUsesCalendarBarrierAndRecognitionsOnlyInTheWindow :
    ((tenYears.span?).map (·.firstAfter)) = some (date 2032 3 1).day ∧
    has (longExclusionRules tenYears longDecision) "1170-unidentified-creditor-is-eligible-for-exclusion-by-ten-year-route" = true ∧
    eventFor (longExclusionRules tenYears longDecision) "1170-owner-acquires-on-finality-of-the-specific-exclusion" = (date 2032 5 20).tick? ∧
    has (longExclusionRules tenYears longDecision) "1170-brief-loses-force-on-finality-of-the-specific-exclusion" = true ∧
    refuted (longExclusionRules { tenYears with scope := .parcelOfJointMortgage } longDecision)
      "1170-owner-acquires-on-finality-of-the-specific-exclusion" = true ∧
    refuted (longExclusionRules { tenYears with recognitions := { tenYears.recognitions with entries := [recognition] } } longDecision)
      "1170-unidentified-creditor-is-eligible-for-exclusion-by-ten-year-route" = true ∧
    has (longExclusionRules { tenYears with
      recognitions := { tenYears.recognitions with entries := [{ recognition with didAt := historical 2032 3 1 }] } } longDecision)
      "1170-unidentified-creditor-is-eligible-for-exclusion-by-ten-year-route" = true ∧
    openBy (longExclusionRules { tenYears with recentEntry := { lastEntry with firstRelevantRegistration := historical 2023 1 4 } } longDecision)
      "1170-unidentified-creditor-is-eligible-for-exclusion-by-ten-year-route" = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem depositCalendarAndActualEarlierSatisfactionRespectFinality :
    (firstRelevantInterestYear (date 2026 8 10).day).toInt = 2022 ∧
    has (depositExclusionRules withInterest depositDecision (.noEarlierSatisfaction .yes) noReport)
      "1171-unidentified-creditor-is-eligible-for-exclusion-by-deposit" = true ∧
    has (depositExclusionRules withInterest depositDecision (.noEarlierSatisfaction .yes) noReport)
      "1171-older-interest-tranche-need-not-be-deposited" = true ∧
    has (depositExclusionRules deposit depositDecision (.noEarlierSatisfaction .yes) noReport)
      "1171-creditor-deemed-satisfied-at-finality" = true ∧
    refuted (depositExclusionRules deposit depositDecision proofEarlier noReport)
      "1171-creditor-deemed-satisfied-at-finality" = true ∧
    eventFor (depositExclusionRules deposit depositDecision proofEarlier noReport)
      "1171-earlier-satisfaction-under-ordinary-deposit-rules" = (date 2026 6 5).tick? ∧
    has (depositExclusionRules deposit depositDecision .unknown noReport) "1171-issued-letter-loses-force-at-finality" = true ∧
    openBy (depositExclusionRules deposit depositDecision .unknown noReport) "1171-creditor-deemed-satisfied-at-finality" = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem depositClaimExpiresOnlyWithoutTimelyReportAndWithdrawalReturns :
    eventFor (depositExclusionRules deposit depositDecision .unknown noReport)
      "1171-creditor-loses-deposit-right-after-thirty-years" = (date 2056 8 11).tick? ∧
    has (depositExclusionRules deposit depositDecision .unknown noReport)
      "1171-depositor-can-reclaim-despite-original-waiver" = true ∧
    refuted (depositExclusionRules deposit depositDecision .unknown { noReport with entries := [contact] })
      "1171-depositor-can-reclaim-despite-original-waiver" = true ∧
    has (depositExclusionRules deposit depositDecision .unknown
      { noReport with entries := [{ contact with received := historical 2056 8 11 }] })
      "1171-creditor-loses-deposit-right-after-thirty-years" = true ∧
    openBy (depositExclusionRules deposit depositDecision .unknown { noReport with exhaustivelyChecked := .no })
      "1171-creditor-loses-deposit-right-after-thirty-years" = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2700000 in
theorem jointHoldingAndNetValueDivisionStaySeparate :
    (jointOwnerAcquisitionRule joint).supported = true ∧
    (jointDivisionDemandRule division joint).supported = true ∧
    division.exactShare? joint = some ⟨8000000, 2000, "EUR-Cent"⟩ ∧
    (jointDivisionEntryRule division joint allotment m.asOf).supported = true ∧
    (jointDivisionEntryRule division joint { allotment with appliedShare := ⟨5000, 1, "EUR-Cent"⟩ } m.asOf).supported = false ∧
    (jointDivisionDemandRule { division with noDifferentAgreement := .no } joint).guard.established false = true ∧
    openBy [jointDivisionDemandRule { division with values := [valueA] } joint]
      "1172-owner-can-demand-limitation-and-allotment-according-to-net-values" = true := by decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  { id := "HJ-" ++ id, description, findings, asOf := m.asOf.tick? }

/-- Source-addressed examples use assigned synthetic dates and separate observations for legal events. -/
def package : Package :=
  { id := "mortgage-disposition-and-exclusion", title := "Hypothekenurkunden, Verzicht, Aufgebot und gemeinschaftliche Eigentümerhypothek", cases := [
    demo "1167-ACQUISITIVE-STANDING"
      "Der persönliche Schuldner würde bei eigener Befriedigung erwerben. Die Befriedigung ist für das konkret verlangte Briefrecht erfolgt."
      (debtorStandingRules debtorInterest ++ debtorExchangeRules debtorInterest wantLetter),
    demo "1167-OTHER-CORRECTION-INTEREST"
      "Der Schuldner würde nicht erwerben. Ein eigenständig begründetes Berichtigungsinteresse und ein geeignetes gleichzeitiges Befriedigungsangebot sind belegt."
      (debtorStandingRules otherDebtorInterest ++ debtorExchangeRules otherDebtorInterest wantOtherWithOffer),
    demo "1167-PARTIAL-ENDORSEMENT"
      "Der Schuldner mit Erwerbsposition befriedigt nur in Höhe von 4.000 statt 10.000 Cent. Er beansprucht Vermerk und Vorlage zur Berichtigung."
      (debtorPartialRules debtorInterest debtorPartial),
    demo "1167-PARTIAL-LETTER-CERTIFICATE"
      "Für dieselbe Teilbefriedigung ist die Ausstellung eines Teilhypothekenbriefs als legaler Vorlagezweck festgestellt."
      (debtorPartialRules debtorInterest { debtorPartial with contents := { debtorPartial.contents with
        purpose := .partialCertificate "Grundbuchamt G" .yes } }),
    demo "1167-FULL-BRIEF-WITH-ONLY-PARTIAL"
      "Für den verlangten vollständigen Hypothekenbrief ist nur Teilbefriedigung festgestellt."
      (debtorExchangeRules debtorInterest { wantLetter with exchange := .partialOnly }),
    demo "1167-ACQUISITION-AND-INTEREST-OPEN"
      "Erwerb im Befriedigungsfall und eine andere Berichtigungsgrundlage sind ungeklärt."
      (let a := { debtorInterest with
          hypotheticalAcquisitionOnSatisfaction := .unknown
          specificCorrectionInterest := .unknown }
       debtorStandingRules a ++ debtorExchangeRules a wantLetter),
    demo "1168-EFFECTIVE-WAIVER"
      "Der Gläubiger erklärt den Teilverzicht gegenüber dem zuständigen Grundbuchamt. Dasselbe Amt vollzieht ihn."
      (waiverRules waiver),
    demo "1168-DECLARE-WITHOUT-ENTRY"
      "Die Erklärung gegenüber dem zuständigen Grundbuchamt bindet bereits. Die erforderliche Eintragung ist bis zur Prüfung ausgeblieben."
      (waiverRules waiverNotEntered),
    demo "1168-OWNER-CHANGES-BEFORE-ENTRY"
      "Der Gläubiger erklärt gegenüber der damaligen Eigentümerin. Vor dem Registervollzug geht das Grundstück auf Klara über."
      (waiverRules waiveAfterOwnerChange),
    demo "1168-ADVANCE-BINDING-OWNER-AUTHORIZATION"
      "Die dem damaligen Eigentümer überlassene Eintragungsbewilligung betrifft genau diesen erklärten Verzicht."
      (waiverRules authorizedAdvance),
    demo "1168-RELEVANT-THIRD-CONSENT"
      "Eine unmittelbar belastende Drittposition ist festgestellt. Die dafür wirksame Zustimmung liegt vor."
      (waiverRules { waiver with affectedThirdRights := ⟨[thirdRightWithConsent], .yes⟩ }),
    demo "1168-THIRD-CONSENT-MISSING"
      "Wegen derselben Drittposition bedarf der Verzicht einer Zustimmung. Die Beleglage schließt eine Zustimmung aus."
      (waiverRules { waiver with affectedThirdRights := ⟨[thirdRightNoConsent], .yes⟩ }),
    demo "1168-THIRD-RIGHTS-REVIEW-INCOMPLETE"
      "Die bisherige Prüfung hat kein Drittrecht aufgeführt. Die Übersicht der Rechte ist erwiesenermaßen unvollständig."
      (waiverRules { waiver with affectedThirdRights := ⟨[], .no⟩ }),
    demo "1168-PROTECTION-FILING-BEFORE-RESTRICTION"
      "Die bindende Erklärung und ihr Antrag liegen vor einer einschlägigen späteren Verfügungsbeschränkung."
      (waiverRules protectedWaiver),
    demo "1168-PROTECTION-LATE-FILING"
      "Der Antrag ist erst zwei Tage nach Eintritt der Verfügungsbeschränkung gestellt worden."
      (waiverRules lateWaiverApplication),
    demo "1168-SPECIAL-JOINT-WAIVER"
      "Der Verzicht erfasst die Gesamthypothek. Der besondere Zuordnungszweig des § 1175 bleibt gesondert prüfbedürftig."
      (waiverRules { waiver with scope := .wholeJointMortgage }),
    demo "1168-PARTIAL-WAIVER-DOCUMENTS"
      "Die Teilfreigabe um 4.000 Cent ist tatsächlich vollzogen. Die Eigentümerin verlangt die Vermerk- und Vorlagerechte."
      (waiverPartialDocumentRules waiver waivedPart),
    demo "1169-PERMANENT"
      "Die konkrete Einrede steht der Eigentümerin dauerhaft gegen die Geltendmachung genau dieser Hypothek zu."
      [permanentDefenseWaiverRule permanentDefense],
    demo "1169-TEMPORARY"
      "Dasselbe Prüfungsthema betrifft eine lediglich vorübergehende Einrede."
      [permanentDefenseWaiverRule { permanentDefense with extent := .temporary }],
    demo "1169-DURATION-OPEN"
      "Für die festgestellte Einrede ist ihre dauernde Wirkung offen."
      [permanentDefenseWaiverRule { permanentDefense with extent := .unknown }],
    demo "1170-CALENDAR-BARRIER-AND-FINAL-ACQUISITION"
      "Die kalendermäßige Zahlungszeit liegt nach der letzten einschlägigen Eintragung. Zehn Jahre sind abgelaufen. Der genau zugehörige Ausschließungsbeschluss wird rechtskräftig."
      (longExclusionRules tenYears longDecision),
    demo "1170-REGISTRATION-WITHOUT-CALENDAR-TERM"
      "Die letzte auf die Hypothek bezogene Eintragung ist belegt; eine kalendermäßig bestimmte Zahlungszeit ist ausdrücklich ausgeschlossen."
      (longExclusionRules { tenYears with payment := .noCalendarTerm .yes } longDecision),
    demo "1170-RECOGNITION-DURING-WINDOW"
      "Die damalige Eigentümerin leistet innerhalb der Frist eine für genau diese Hypothek relevante Zinszahlung als anerkennendes Ereignis."
      (longExclusionRules { tenYears with recognitions := { tenYears.recognitions with entries := [recognition] } } longDecision),
    demo "1170-RECOGNITION-AT-EXCLUSIVE-BOUNDARY"
      "Ein Anerkenntnis wird nach dem rechtlich abgegrenzten Zehnjahreszeitraum erstmals am 1. März 2032 wirksam."
      (longExclusionRules { tenYears with recognitions := { tenYears.recognitions with
        entries := [{ recognition with didAt := historical 2032 3 1 }] } } longDecision),
    demo "1170-LAST-ENTRY-BEFORE-FIRST"
      "Für dieselbe Hypothek ist eine letzte Eintragung vor der nachgewiesenen ersten Eintragung angegeben."
      (longExclusionRules { tenYears with recentEntry := { lastEntry with firstRelevantRegistration := historical 2023 1 4 } } longDecision),
    demo "1170-ACKNOWLEDGMENTS-OPEN"
      "Die Recherche nach Anerkenntnissen ist ausdrücklich unvollständig."
      (longExclusionRules { tenYears with recognitions := { tenYears.recognitions with allRelevantReviewed := .no } } longDecision),
    demo "1170-JUDGMENT-NOT-FINAL"
      "Die Voraussetzungen der Antragstellung sind belegt. Der gerichtliche Beschluss ist noch nicht rechtskräftig."
      (longExclusionRules tenYears { longDecision with final := .absent }),
    demo "1170-OWNER-AT-FINALITY-OPEN"
      "Die Rechtskraft und der tatsächlich ausgestellte Brief sind belegt. Die Eigentümerstellung der benannten Person bei Rechtskraft bleibt offen."
      (longExclusionRules tenYears { longDecision with wasOwnerAtFinality := .unknown }),
    demo "1170-EXCLUSION-CONCERNS-JOINT-PARCEL"
      "Das Aufgebot betrifft nur ein Grundstück der gemeinsamen Hypothek. Die Erwerbsaussage für die Einzelhypothek greift nicht, und § 1175 Absatz 2 erfordert einen gesonderten Schluss."
      (longExclusionRules { tenYears with scope := .parcelOfJointMortgage } longDecision),
    demo "1171-DEPOSIT-NO-REGISTERED-RATE"
      "Der berechtigte Eigentümer hinterlegt die Forderungssumme wirksam unter Verzicht auf die Rücknahme. Ein Zinssatz ist ausdrücklich nicht eingetragen."
      (depositExclusionRules deposit depositDecision (.noEarlierSatisfaction .yes) noReport),
    demo "1171-PAYMENT-AUTHORITY"
      "Der Eigentümer darf wegen Fälligkeit im Verhältnis zu ihm bei der Hinterlegung bereits befriedigen."
      (let owner : OwnerCase := ⟨m, "Dieter", .ordinary, .yes⟩
       let basis : PaymentBasis := ⟨.dueTowardOwner (happened 5 1) .yes, ⟨"Dieter", m.securedClaim, .no, .absent⟩⟩
       depositExclusionRules { deposit with authority := .canSatisfy owner basis } depositDecision (.noEarlierSatisfaction .yes) noReport),
    demo "1171-REGISTERED-RATE-OLDER-YEAR-EXCUSED"
      "Rechtskraft 2026 bei eingetragenem Zinssatz. Die tranchierten, rechtlich bestimmten Beträge betreffen 2021 und 2022. Die Hinterlegung deckt 2022."
      (depositExclusionRules withInterest depositDecision (.noEarlierSatisfaction .yes) noReport),
    demo "1171-REQUIRED-2022-INTEREST-MISSING"
      "Die ab 2022 erforderlichen Zinsen sind trotz eingetragenen Satzes nicht hinterlegt."
      (depositExclusionRules { withInterest with interestPeriods := [earlyInterest,
        { requiredInterest with paidAmount := money 0, paidAt := .absent, paidForThisCreditorAndTranche := .no }] }
        depositDecision (.noEarlierSatisfaction .yes) noReport),
    demo "1171-WITHDRAWAL-RIGHT-NOT-WAIVED"
      "Die Forderungssumme ist hinterlegt. Ein wirksamer Verzicht auf die Rücknahme ist ausgeschlossen."
      (depositExclusionRules { deposit with effectiveWaiverOfRightToWithdraw := .no }
        depositDecision (.noEarlierSatisfaction .yes) noReport),
    demo "1171-PROVEN-EARLIER-SATISFACTION"
      "Eine rechtlich wirksame frühere Befriedigung für dieselbe Forderung und Hinterlegung ist festgestellt."
      (depositExclusionRules deposit depositDecision proofEarlier noReport),
    demo "1171-EARLIER-SATISFACTION-OPEN"
      "Die frühere Erfüllungswirkung der Hinterlegung ist offen. Der rechtskräftige Beschluss und die Briefzuordnung sind gesondert belegt."
      (depositExclusionRules deposit depositDecision .unknown noReport),
    demo "1171-THIRTY-YEAR-TIMELY-REPORT"
      "Der wirkliche Gläubiger meldet sich wegen desselben Betrags bei der Hinterlegungsstelle innerhalb der Dreißigjahresfrist."
      (depositExclusionRules deposit depositDecision .unknown { noReport with entries := [contact] }),
    demo "1171-THIRTY-YEAR-FIRST-LATE-DAY"
      "Die passende Meldung geht der Hinterlegungsstelle erstmals am 11. August 2056 nach Ablauf der Dreißigjahresfrist zu."
      (depositExclusionRules deposit depositDecision .unknown
        { noReport with entries := [{ contact with received := historical 2056 8 11 }] }),
    demo "1171-REPORT-HISTORY-INCOMPLETE"
      "Die Übersicht über Meldungen des Gläubigers ist unvollständig."
      (depositExclusionRules deposit depositDecision .unknown { noReport with exhaustivelyChecked := .no }),
    demo "1172-JOINT-FROM-UNARISEN-CLAIM"
      "Für beide Grundstücke ist dieselbe Gesamthypothek belegt. Die Forderung, die sie sichern soll, ist nicht entstanden."
      [jointOwnerAcquisitionRule joint],
    demo "1172-JOINT-FROM-EXTINCT-CLAIM"
      "Die gemeinsame Forderung ist in diesem Umfang in einer gewöhnlichen, rechtskräftig geprüften Konstellation erloschen. Ein konkurrierender Rückgriffsübergang ist ausgeschlossen."
      [jointOwnerAcquisitionRule { joint with cause := .extinguishedClaim .yes .yes }],
    demo "1172-JOINT-CAUSE-OPEN"
      "Die beseitigte Forderung und ein etwaiger individueller Rückgriff können in dieser Akte noch nicht zugeordnet werden."
      [jointOwnerAcquisitionRule { joint with cause := .unknown }],
    demo "1172-DIVISION-NET-VALUES"
      "Die Bruttowerte 1.000 und 2.400 sinken auf 800 und 1.200 Cent. Olgas Anteil an 10.000 Cent beträgt 4.000 Cent. Die zugehörige Eintragung ist belegt."
      [jointDivisionDemandRule division joint, jointDivisionEntryRule division joint allotment m.asOf],
    demo "1172-ALLOTMENT-WRONG-AMOUNT"
      "Die berechnete Quote ergibt 4.000 Cent. Eine sonst zugeordnete Eintragung weist 5.000 Cent aus."
      [jointDivisionDemandRule division joint,
       jointDivisionEntryRule division joint { allotment with appliedShare := ⟨5000, 1, "EUR-Cent"⟩ } m.asOf],
    demo "1172-VALUES-INCOMPLETE"
      "Für Grundstück B sind die maßgeblichen Werte offen. Es liegt kein vollständiger Bewertungsbestand für die Teilung vor."
      [jointDivisionDemandRule { division with values := [valueA] } joint],
    demo "1172-DIFFERENT-AGREEMENT"
      "Die beteiligten Eigentümer haben nach Prüfung wirksam eine abweichende Zuteilung vereinbart."
      [jointDivisionDemandRule { division with noDifferentAgreement := .no } joint]
  ] }

end GermanLegalLean.BGB.MortgageDispositionAndExclusion
