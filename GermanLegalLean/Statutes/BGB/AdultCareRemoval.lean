import GermanLegalLean.Statutes.BGB.AdultCareAccounting

namespace GermanLegalLean.BGB.AdultCareRemoval

open AdultCareAppointment (CaseEvent CaseRef)
open AdultCareAccounting (AuditReview)
open AdultCareJudicialOversight (OfficeKey HolderKind HolderReview)
open AdultCareApprovalProcedure (CaseFile before)
open AdultCareDepositBlocking (verifiedAt verifiedEvent)
open AdultCareTransactionApprovals (fact gap report)
open KinshipAndParentage (Event)

abbrev suitabilityId := "bgb.1868.1.1.dismiss-for-lack-of-assured-suitability"
abbrev importantId := "bgb.1868.1.1.dismiss-for-other-important-reason"
abbrev inaccurateId := "bgb.1868.1.2.intentionally-incorrect-required-account"
abbrev contactId := "bgb.1868.1.2.required-personal-contact-not-maintained"
abbrev lostRegistrationId := "bgb.1868.2.1.dismiss-professional-after-registration-revocation-or-withdrawal"
abbrev volunteerId := "bgb.1868.3.1.should-dismiss-when-volunteer-care-possible"
abbrev ownRequestId := "bgb.1868.4.1.dismiss-on-own-request-when-later-circumstances-make-office-unreasonable"
abbrev proposedId := "bgb.1868.5.1.may-dismiss-on-proposal-of-willing-at-least-equally-suitable-person"
abbrev associationRequestId := "bgb.1868.6.1.dismiss-association-employee-on-associations-application"
abbrev privateContinuationId := "bgb.1868.6.2.may-determine-private-continuation-on-wish-and-agreement"
abbrev authorityCorrespondenceId := "bgb.1868.6.3.apply-the-employer-rules-to-the-authority-caretaker"
abbrev institutionalId := "bgb.1868.7.1.dismiss-institution-when-sufficient-natural-person-care-is-possible"
abbrev opposingWishId := "bgb.1868.7.2.exception-opposed-wish-for-appointed-association"

structure ReviewPoint where
  office : OfficeKey
  asOf : Tick
  deriving BEq, Repr

def ReviewPoint.of (office : AdultCareAppointment.Scope.Facts) : ReviewPoint :=
  ⟨OfficeKey.of office,office.order.context.asOf⟩

structure ReviewScope where
  office : AdultCareAppointment.Scope.Facts
  role : HolderReview
  deriving Repr

def ReviewScope.point (r : ReviewScope) : ReviewPoint := .of r.office
def ReviewScope.context (r : ReviewScope) : CaseRef := r.office.order.context
def ReviewScope.active (r : ReviewScope) (src : String) : Guard := r.office.active src

def ReviewScope.inRole (r : ReviewScope) (src : String) (kinds : List HolderKind) : Guard :=
  .any (kinds.map fun kind => r.role.isKind r.office kind src)

def ReviewPoint.bound (p : ReviewPoint) (r : ReviewScope) (src label : String) (findings : Guard) : Guard :=
  if p == r.point then findings else gap src label

structure SuitabilityAssessment where
  evaluated : ReviewPoint
  abilityToCarryOutTheseAffairsAssured : Evidence := .unknown
  deriving Repr

def SuitabilityAssessment.failed (a : SuitabilityAssessment) (r : ReviewScope) : Guard :=
  a.evaluated.bound r suitabilityId "Die Eignungsbeurteilung betrifft die konkrete Bestellung am Prüfzeitpunkt" <|
  .deny (fact suitabilityId "Die Eignung zur Besorgung der zugewiesenen Angelegenheiten ist gewährleistet"
    a.abilityToCarryOutTheseAffairsAssured)

structure OtherCause where
  evaluated : ReviewPoint
  grounds : String
  isImportantForRemoval : Evidence := .unknown
  deriving Repr

def OtherCause.qualifies (a : OtherCause) (r : ReviewScope) : Guard :=
  a.evaluated.bound r importantId "Der wichtige Grund ist für genau dieses Amt im Prüfzeitpunkt beurteilt" <| .all [
  .check "Der weitere konkrete Grund der Entlassungsprüfung ist angegeben" !a.grounds.isEmpty,
  fact importantId "Der weitere Grund rechtfertigt als wichtiger Grund die Entlassung in dieser Betreuung" a.isImportantForRemoval]

inductive AccountRequirement where
  | accountToCareCourt
  | separatelyEstablished (citation recipient : String) (recipientLegallyAuthorizedForThisAccount : Evidence)
  deriving Repr

def AccountRequirement.source : AccountRequirement → String
  | .accountToCareCourt => "§ 1865 Absatz 1 BGB"
  | .separatelyEstablished citation .. => citation

def AccountRequirement.matchesRecipient (req : AccountRequirement) (e : CaseEvent) (r : ReviewScope) : Guard :=
  match req with
  | .accountToCareCourt => e.forRecipient r.point.office.court inaccurateId
  | .separatelyEstablished citation recipient lawful => .all [
    .check "Rechtsgrund und der konkret berechtigte Adressat der Abrechnung sind bezeichnet"
      (!citation.isEmpty && !recipient.isEmpty),
    fact inaccurateId "Die bezeichnete Person oder Stelle ist nach diesem Rechtsgrund zum Empfang genau dieser Abrechnung berechtigt"
      lawful,
    e.forRecipient recipient inaccurateId]

inductive RequiredFiling where
  | yearly (review : AuditReview)
  | other (office : OfficeKey) (ref : String) (requirement : AccountRequirement) (submitted : CaseEvent)
      (requiredByThatBasis actuallyRenderedToRecipient : Evidence)
  deriving Repr

def RequiredFiling.wasSubmitted (f : RequiredFiling) (r : ReviewScope) : Guard :=
  match f with
  | .yearly a =>
    let accounts := a.accounts
    let historical := accounts.scope.matter.office
    if accounts.scope.office != r.point.office then
      gap inaccurateId "Die Jahresrechnung ist derselben Betreuung und demselben Bestellten zugeordnet"
    else
      let consistent := match historical.effectTime,r.office.effectTime with
        | some a,some b => if a != b then fact inaccurateId "Die konkret bezeichnete Bestellung hat widersprüchlich belegte Wirksamkeitszeitpunkte" .disputed else .top
        | _,_ => .top
      .all [consistent,
        .check "Die Prüfung der erteilten Jahresrechnung liegt spätestens am Entlassungsprüfzeitpunkt"
          (accounts.scope.context.asOf ≤ r.context.asOf),
        accounts.yearDefined, accounts.filingRecorded]
  | .other office ref requirement submitted required delivered =>
    if office != r.point.office then gap inaccurateId "Die Abrechnungspflicht betrifft dieselbe konkrete Bestellung"
    else .all [
      .check "Der Gegenstand der erforderlichen Abrechnung ist bezeichnet" !ref.isEmpty,
      (verifiedEvent submitted).forSubject r.context office.holder ref inaccurateId
        "Genau diese gesetzlich erforderliche Abrechnung ist nachweislich erteilt worden" r.context.asOf,
      requirement.matchesRecipient submitted r,
      fact inaccurateId "Die bezeichnete Abrechnung ging dem dafür zuständigen Empfänger tatsächlich zu" delivered,
      before inaccurateId "Die Abrechnung ist nach Wirksamwerden der Bestellung erteilt" r.office.effectTime (verifiedAt submitted),
      fact inaccurateId ("Die konkrete Abrechnung war nach " ++ requirement.source ++ " erforderlich") required]

inductive AccountContentsReview where
  | arithmeticOfSubmittedLedger (sameLedger : Evidence)
  | otherVerifiedAssessment (reference : String) (actuallyIncorrect : Evidence)
  | unknown | disputed
  deriving Repr

def AccountContentsReview.incorrect (v : AccountContentsReview) (f : RequiredFiling) : Guard :=
  match v with
  | .arithmeticOfSubmittedLedger sameLedger =>
    match f with
    | .yearly a => .all [
      fact inaccurateId "Der rechnerisch geprüfte Ausschnitt wurde genau so in der erteilten Abrechnung verwendet" sameLedger,
      a.knownImbalance]
    | .other .. => gap inaccurateId "Die eigenständige rechnerische Prüfung ist mit der konkret erteilten Rechnung verknüpft"
  | .otherVerifiedAssessment ref incorrect => .all [
    .check "Der Befund zur Richtigkeit des eingereichten Inhalts ist bezeichnet" !ref.isEmpty,
    fact inaccurateId "Eine fallbezogene Prüfung ergibt, dass die tatsächlich erteilte Abrechnung falsch war" incorrect]
  | .unknown => gap inaccurateId "Ob die erforderliche und erteilte Abrechnung falsch ist, wurde beurteilt"
  | .disputed => fact inaccurateId "Die Richtigkeit der erteilten Abrechnung ist streitig" .disputed

structure FalseAccountReview where
  filing : RequiredFiling
  contents : AccountContentsReview
  intentInThisSubmittedAccount : Evidence := .unknown
  deriving Repr

def FalseAccountReview.qualifies (a : FalseAccountReview) (r : ReviewScope) : Guard := .all [
  a.filing.wasSubmitted r,a.contents.incorrect a.filing,
  fact inaccurateId "Der Betreuer erteilte gerade diese erforderliche Abrechnung vorsätzlich falsch"
    a.intentInThisSubmittedAccount]

structure PersonalContactReview where
  evaluated : ReviewPoint
  firstIncluded : Option Tick
  lastIncluded : Option Tick
  personalContactWasRequired : Evidence := .unknown
  actuallyMaintainedAsRequired : Evidence := .unknown
  deriving Repr

def PersonalContactReview.omitted (p : PersonalContactReview) (r : ReviewScope) : Guard :=
  p.evaluated.bound r contactId "Die Prüfung des persönlichen Kontakts ist genau dieser Betreuung zugeordnet" <| .all [
  before contactId "Der untersuchte Kontaktzeitraum liegt ab dem Beginn der konkreten Bestellung" r.office.effectTime p.firstIncluded true,
  before contactId "Der untersuchte Zeitraum des persönlichen Kontakts ist geordnet" p.firstIncluded p.lastIncluded true,
  before contactId "Der untersuchte Kontaktzeitraum ist am Prüfzeitpunkt abgeschlossen" p.lastIncluded (some r.context.asOf) true,
  fact contactId "Persönlicher Kontakt nach § 1821 Absatz 5 war in diesem Umfang und Zeitraum erforderlich" p.personalContactWasRequired,
  .deny (fact contactId "Der Betreuer hielt den rechtlich erforderlichen persönlichen Kontakt in diesem Zeitraum"
    p.actuallyMaintainedAsRequired)]

inductive RegistrationChange where
  | revoked | withdrawn | deleted | other | unknown | disputed
  deriving BEq, Repr

def RegistrationChange.fallsUnder27 (k : RegistrationChange) : Evidence :=
  match k with
  | .revoked | .withdrawn => .yes
  | .deleted | .other => .no
  | .unknown => .unknown
  | .disputed => .disputed

structure RegistrationLoss where
  evaluated : ReviewPoint
  registration : String
  registrar : String
  administrativeAct : CaseEvent
  direction : RegistrationChange
  directionEstablished : Evidence := .unknown
  relatesToRegistrationInThisOffice : Evidence := .unknown
  stemAuthorityCompetent : Evidence := .unknown
  actStillEffectiveForThisAssessment : Evidence := .unknown
  legalBasisIsParagraph27OneOrTwo : Evidence := .unknown
  deriving Repr

def RegistrationLoss.qualifies (p : RegistrationLoss) (r : ReviewScope) : Guard :=
  p.evaluated.bound r lostRegistrationId "Der Registrierungsbefund betrifft dieselbe berufliche Bestellung im Prüfzeitpunkt" <| .all [
  .check "Registrierung und zuständige Stammbehörde sind bezeichnet" (!p.registration.isEmpty && !p.registrar.isEmpty),
  (verifiedEvent p.administrativeAct).forSubject r.context p.registrar p.registration lostRegistrationId
    "Ein konkreter Rechtsakt über diese Registrierung ist nachgewiesen" r.context.asOf,
  fact lostRegistrationId "Es ist dieselbe Registrierung der als beruflicher Betreuer bestellten Person" p.relatesToRegistrationInThisOffice,
  fact lostRegistrationId "Die Stammbehörde war für diese Registrierung zuständig" p.stemAuthorityCompetent,
  fact lostRegistrationId "Der nachgewiesene Rechtsakt ist ein Widerruf oder eine Rücknahme nach § 27 Absätze 1 und 2 BtOG"
    (match p.directionEstablished with
    | .yes => p.direction.fallsUnder27
    | .disputed => .disputed
    | .no | .unknown => .unknown),
  fact lostRegistrationId "Der nachgewiesene Rechtsakt beruht auf § 27 Absatz 1 oder 2 BtOG"
    p.legalBasisIsParagraph27OneOrTwo,
  fact lostRegistrationId "Die belegte Aufhebung der Registrierung ist im Prüfzeitpunkt wirksam und besteht fort"
    p.actStillEffectiveForThisAssessment]

structure PotentialCaretaker where
  person : String
  isEligibleNaturalPerson : Evidence := .unknown
  canTakeThisPart : Evidence := .unknown
  willServeAsVolunteer : Evidence := .unknown
  deriving Repr

structure FutureCare where
  evaluated : ReviewPoint
  candidates : List PotentialCaretaker
  entireCareSufficientByThisArrangement : Evidence := .unknown
  deriving Repr

def FutureCare.possible (p : FutureCare) (r : ReviewScope) (volunteersOnly : Bool) (src : String) : Guard :=
  let persons := p.candidates.map (·.person)
  let staffing := if persons.any String.isEmpty || persons.length != persons.eraseDups.length then
      fact src "Die vorgesehenen natürlichen Personen sind nicht eindeutig voneinander abgegrenzt" .disputed
    else if persons.isEmpty then gap src "Die künftig konkret einsetzbaren natürlichen Personen sind bezeichnet"
    else .all (p.candidates.map fun c => .all [
      fact src s!"{c.person} ist nach der fallbezogenen Prüfung eine rechtlich einsetzbare natürliche Person" c.isEligibleNaturalPerson,
      fact src s!"{c.person} steht für die vorgesehene Übernahme zur Verfügung" c.canTakeThisPart,
      if volunteersOnly then fact src s!"{c.person} kann diese Betreuung im vorgesehenen Umfang ehrenamtlich führen" c.willServeAsVolunteer else .top])
  p.evaluated.bound r src "Die künftige Betreuung betrifft den gesamten betroffenen Aufgabenkreis derselben Bestellung" <| .all [
    fact src "Die konkret vorgesehene Betreuung genügt in ihrer Gesamtheit für diese Bestellung"
      p.entireCareSufficientByThisArrangement,
    staffing]

structure OwnReleaseRequest where
  evaluated : ReviewPoint
  application : CaseEvent
  applicationStillLegallyOperative : Evidence := .unknown
  change : String
  occurred : Event := {}
  continuedCareUnreasonableDueToThisChange : Evidence := .unknown
  deriving Repr

def OwnReleaseRequest.qualifies (p : OwnReleaseRequest) (r : ReviewScope) : Guard :=
  p.evaluated.bound r ownRequestId "Verlangen und nachträglicher Umstand sind genau für dieses Amt geprüft" <| .all [
  (verifiedEvent p.application).forSubject r.context r.point.office.holder r.point.office.reference ownRequestId
    "Der bestellte Betreuer hat seine Entlassung im bezeichneten Amt verlangt" r.context.asOf,
  p.application.forRecipient r.point.office.court ownRequestId,
  fact ownRequestId "Genau dieses Verlangen ist für die Entlassungsprüfung weiterhin maßgeblich" p.applicationStillLegallyOperative,
  .check "Der für die Unzumutbarkeit angeführte Umstand ist bezeichnet" !p.change.isEmpty,
  p.occurred.byCutoff ownRequestId "Der Umstand ist bis zur Entlassungsprüfung tatsächlich eingetreten" r.context.asOf,
  before ownRequestId "Der Umstand trat nach der konkreten Bestellung des Betreuers ein"
    r.office.effectTime (if p.occurred.occurred == .yes then p.occurred.time else none),
  fact ownRequestId "Gerade wegen dieses nachträglichen Umstands kann dem Betreuer die weitere Führung nicht zugemutet werden"
    p.continuedCareUnreasonableDueToThisChange]

structure ResidentProposal where
  evaluated : ReviewPoint
  proposed : String
  nomination : CaseEvent
  nominationForThisOffice : Evidence := .unknown
  eligibleForReplacement : Evidence := .unknown
  atLeastEquallySuitable : Evidence := .unknown
  willingToAssumeThisOffice : Evidence := .unknown
  deriving Repr

def ResidentProposal.qualifies (p : ResidentProposal) (r : ReviewScope) : Guard :=
  p.evaluated.bound r proposedId "Der Vorschlag und der Vergleich betreffen die genau bezeichnete Betreuung im Prüfzeitpunkt" <| .all [
  .check "Die vorgeschlagene neue Person ist bezeichnet und von der bisher bestellten Person verschieden"
    (!p.proposed.isEmpty && p.proposed != r.point.office.holder),
  (verifiedEvent p.nomination).forSubject r.context r.context.person p.proposed proposedId
    "Der Betreute hat diese neue Person tatsächlich vorgeschlagen" r.context.asOf,
  fact proposedId "Der konkrete Vorschlag gilt für die hier zu prüfende Betreuung fort" p.nominationForThisOffice,
  fact proposedId "Die Person kann für die vorgesehene Übernahme rechtlich bestellt werden" p.eligibleForReplacement,
  fact proposedId "Die vorgeschlagene Person ist zur Übernahme mindestens ebenso geeignet wie der Bestellte" p.atLeastEquallySuitable,
  fact proposedId "Diese vorgeschlagene Person ist zur Übernahme der bezeichneten Betreuung bereit" p.willingToAssumeThisOffice]

inductive EmploymentRoute where
  | association | authority
  deriving BEq, Repr

def EmploymentRoute.role : EmploymentRoute → HolderKind
  | .association => .associationCaretaker
  | .authority => .authorityCaretaker

def EmploymentRoute.source : EmploymentRoute → String
  | .association => associationRequestId
  | .authority => authorityCorrespondenceId

structure EmployerApplication where
  evaluated : ReviewPoint
  employer : String
  route : EmploymentRoute
  request : CaseEvent
  isDesignatedInstitutionForHolder : Evidence := .unknown
  effectiveApplicationForThisRemoval : Evidence := .unknown
  deriving Repr

def EmployerApplication.qualifies (p : EmployerApplication) (r : ReviewScope) (route : EmploymentRoute) : Guard :=
  let src := route.source
  p.evaluated.bound r src "Der Antrag betrifft genau das Amt dieses Vereins- oder Behördenbetreuers" <| .all [
    .check "Der nachgewiesene Arbeitgeber gehört zum geprüften Antragsweg" (p.route == route),
    (verifiedEvent p.request).forSubject r.context p.employer r.point.office.reference src
      "Der bezeichnete Träger hat die Entlassung gerade seines bestellten Betreuers beantragt" r.context.asOf,
    p.request.forRecipient r.point.office.court src,
    fact src "Dieser Träger ist für die Bestellung seines Mitarbeiters der einschlägige Verein oder die einschlägige Behörde"
      p.isDesignatedInstitutionForHolder,
    fact src "Der Antrag ist für die Entlassung in derselben Bestellung im Prüfzeitpunkt wirksam"
      p.effectiveApplicationForThisRemoval]

structure PrivateContinuation where
  evaluated : ReviewPoint
  wish : CaseEvent
  agreement : CaseEvent
  explicitCurrentWishToKeepThisHolder : Evidence := .unknown
  agreesToContinueInPrivateCapacity : Evidence := .unknown
  deriving Repr

def PrivateContinuation.qualifies (p : PrivateContinuation) (r : ReviewScope) : Guard :=
  p.evaluated.bound r privateContinuationId "Ausdrücklicher Wunsch und Einverständnis betreffen dieselbe Betreuung" <| .all [
  (verifiedEvent p.wish).forSubject r.context r.context.person r.point.office.holder privateContinuationId
    "Der Betreute hat die Fortführung durch genau diese bisher bestellte Person gewünscht" r.context.asOf,
  fact privateContinuationId "Der ausdrückliche Wunsch, die benannte Person beizubehalten, ist im Prüfzeitpunkt maßgeblich"
    p.explicitCurrentWishToKeepThisHolder,
  (verifiedEvent p.agreement).forSubject r.context r.point.office.holder r.point.office.reference privateContinuationId
    "Der bisher bestellte Betreuer hat zur Fortführung in derselben Betreuung eine Erklärung abgegeben" r.context.asOf,
  fact privateContinuationId "Dies ist das rechtlich maßgebliche Einverständnis, die Betreuung zukünftig als Privatperson fortzuführen"
    p.agreesToContinueInPrivateCapacity]

structure PrivateContinuationOrder where
  office : OfficeKey
  application : String
  order : CaseEvent
  becameEffective : Event := {}
  isLegallyEffectiveForPrivateContinuation : Evidence := .unknown
  deriving Repr

def PrivateContinuationOrder.effective (p : PrivateContinuationOrder) (r : ReviewScope)
    (request : EmployerApplication) (observedAt : Tick) : Guard :=
  if p.office != r.point.office || p.application != request.request.eventId then
    gap privateContinuationId "Die Feststellung betrifft denselben Antrag und dieselbe bisherige Bestellung"
  else .all [
    (verifiedEvent p.order).forSubject r.context r.point.office.court r.point.office.reference privateContinuationId
      "Das zuständige Gericht hat die private Weiterführung in dieser Betreuung festgestellt" observedAt,
    before privateContinuationId "Die Feststellung erfolgt auf Grundlage der zeitlich zugeordneten Antrags- und Wunschprüfung"
      (some r.context.asOf) (verifiedAt p.order) true,
    p.becameEffective.byCutoff privateContinuationId "Die Feststellung ist bis zum beobachteten Zeitpunkt wirksam geworden" observedAt,
    before privateContinuationId "Erlass und rechtliches Wirksamwerden der Feststellung liegen in der maßgeblichen Reihenfolge"
      (verifiedAt p.order) (if p.becameEffective.occurred == .yes then p.becameEffective.time else none) true,
    fact privateContinuationId "Die Feststellung ist genau für die private Weiterführung durch dieselbe Person rechtlich wirksam"
      p.isLegallyEffectiveForPrivateContinuation]

structure InstitutionalWish where
  evaluated : ReviewPoint
  wish : CaseEvent
  opposesReplacementOfThisAssociation : Evidence := .unknown
  deriving Repr

def InstitutionalWish.opposes (p : InstitutionalWish) (r : ReviewScope) : Guard :=
  p.evaluated.bound r opposingWishId "Der Wunsch betrifft genau den als Betreuer bestellten Verein" <| .all [
  (verifiedEvent p.wish).forSubject r.context r.context.person r.point.office.holder opposingWishId
    "Der Betreute hat sich zum Verbleib des im Amt stehenden Trägers geäußert" r.context.asOf,
  fact opposingWishId "Der maßgebliche Wunsch steht der Ablösung gerade dieses Betreuungsvereins entgegen"
    p.opposesReplacementOfThisAssociation]

structure RemovalReview where
  scope : ReviewScope
  observedAt : Tick
  suitability : Option SuitabilityAssessment := none
  otherCause : CaseFile OtherCause := .unknown
  account : CaseFile FalseAccountReview := .unknown
  contact : CaseFile PersonalContactReview := .unknown
  registration : CaseFile RegistrationLoss := .unknown
  futureVoluntaryCare : CaseFile FutureCare := .unknown
  lawfulDepartureFromVolunteerPreference : Evidence := .unknown
  ownRequest : CaseFile OwnReleaseRequest := .unknown
  residentProposal : CaseFile ResidentProposal := .unknown
  employerApplication : CaseFile EmployerApplication := .unknown
  privateContinuation : CaseFile PrivateContinuation := .unknown
  privateOrder : CaseFile PrivateContinuationOrder := .unknown
  naturalPersonCare : CaseFile FutureCare := .unknown
  institutionalWish : CaseFile InstitutionalWish := .unknown
  deriving Repr

def RemovalReview.suitabilityGround (r : RemovalReview) : Guard := .all [
  r.scope.active suitabilityId,
  r.suitability.map (·.failed r.scope) |>.getD (gap suitabilityId "Die Eignung des Betreuers für diese Bestellung ist beurteilt")]

def RemovalReview.accountGround (r : RemovalReview) : Guard := .all [
  r.scope.active inaccurateId,
  r.account.check inaccurateId "Vorsätzlich falsche Erteilung einer konkret erforderlichen Rechnung ist belegt" (·.qualifies r.scope)]

def RemovalReview.contactGround (r : RemovalReview) : Guard := .all [
  r.scope.active contactId,
  r.contact.check contactId "Fehlender gesetzlich erforderlicher persönlicher Kontakt ist für den Zeitraum festgestellt" (·.omitted r.scope)]

def RemovalReview.importantGround (r : RemovalReview) : Guard := .all [r.scope.active importantId, .any [
  r.accountGround,
  r.contactGround,
  r.otherCause.check importantId "Ein weiterer wichtiger Grund für diese Entlassung liegt vor" (·.qualifies r.scope)]]

def RemovalReview.requiredOnSuitabilityOrImportantGround (r : RemovalReview) : Guard :=
  .any [r.suitabilityGround,r.importantGround]

def RemovalReview.registrationGround (r : RemovalReview) : Guard := .all [r.scope.active lostRegistrationId,
  r.scope.inRole lostRegistrationId [.otherProfessional,.associationCaretaker],
  r.registration.check lostRegistrationId "Die einschlägige berufliche Registrierung ist wirksam widerrufen oder zurückgenommen"
    (·.qualifies r.scope)]

def RemovalReview.volunteerBasis (r : RemovalReview) : Guard := .all [r.scope.active volunteerId,
  r.scope.inRole volunteerId [.otherProfessional,.associationCaretaker,.authorityCaretaker,.appointedAssociation,.appointedAuthority],
  r.futureVoluntaryCare.check volunteerId "Eine hinreichende künftige Betreuung im Ehrenamt ist in dieser Bestellung möglich"
    (·.possible r.scope true volunteerId)]

def RemovalReview.shouldReleaseForVolunteers (r : RemovalReview) : Guard := .all [r.volunteerBasis,
  .deny (fact volunteerId "Ein konkret begründeter rechtlicher Ausnahmefall erlaubt hier die Abweichung von der Sollregel"
    r.lawfulDepartureFromVolunteerPreference)]

def RemovalReview.requiredOnOwnRequest (r : RemovalReview) : Guard := .all [r.scope.active ownRequestId,
  r.ownRequest.check ownRequestId "Die Entlassung wird wegen nachträglich eingetretener Unzumutbarkeit vom Betreuer verlangt"
    (·.qualifies r.scope)]

def RemovalReview.mayReleaseOnResidentProposal (r : RemovalReview) : Guard := .all [r.scope.active proposedId,
  r.residentProposal.check proposedId "Ein einschlägiger Vorschlag der betreuten Person liegt vor" (·.qualifies r.scope)]

def RemovalReview.employerGround (r : RemovalReview) (route : EmploymentRoute) : Guard :=
  let src := route.source
  .all [r.scope.active src,r.scope.inRole src [route.role],
    r.employerApplication.check src "Wirksamer Antrag des zuständigen Trägers auf Entlassung des konkret bestellten Mitarbeiters"
      (·.qualifies r.scope route)]

def RemovalReview.mayContinuePrivately (r : RemovalReview) (route : EmploymentRoute) : Guard := .all [
  r.employerGround route,
  r.privateContinuation.check privateContinuationId "Der Betreute wünscht die Fortführung und der Betreuer stimmt der privaten Fortführung zu"
    (·.qualifies r.scope)]

def RemovalReview.privateContinuationDetermined (r : RemovalReview) (route : EmploymentRoute) : Guard :=
  let mayOrder := r.mayContinuePrivately route
  let madeOrder := match r.employerApplication.data? with
    | some request => r.privateOrder.check privateContinuationId "Das Gericht hat die private Fortführung rechtswirksam festgestellt"
        (·.effective r.scope request r.observedAt)
    | none => gap privateContinuationId "Der Beschluss ist mit dem konkreten zuständigen Antrag verknüpft"
  .all [
    .check "Der beobachtete Zeitpunkt liegt beim oder nach dem Prüfzeitpunkt der Ausübung der Befugnis" (r.scope.context.asOf ≤ r.observedAt),
    if madeOrder.established && (r.employerGround route).established && mayOrder.established false then
      fact privateContinuationId "Nachgewiesene Feststellung und ermittelte Voraussetzungen der privaten Fortführung widersprechen einander" .disputed
    else .all [mayOrder,madeOrder]]

def RemovalReview.requiredOnEmployerApplication (r : RemovalReview) (route : EmploymentRoute) : Guard := .all [
  r.employerGround route,
  .check "Der beobachtete Zeitpunkt liegt beim oder nach der Prüfung des Trägerantrags" (r.scope.context.asOf ≤ r.observedAt),
  .deny (r.privateContinuationDetermined route)]

def RemovalReview.institutionalBasis (r : RemovalReview) : Guard := .all [r.scope.active institutionalId,
  r.scope.inRole institutionalId [.appointedAssociation,.appointedAuthority],
  r.naturalPersonCare.check institutionalId "Eine oder mehrere natürliche Personen können die Betreuung hinreichend übernehmen"
    (·.possible r.scope false institutionalId)]

def RemovalReview.institutionalWishException (r : RemovalReview) : Guard := .all [r.institutionalBasis,
  r.scope.inRole opposingWishId [.appointedAssociation],
  r.institutionalWish.check opposingWishId "Ein im konkreten Fall entgegenstehender Wunsch zum Verbleib des Vereins liegt vor"
    (·.opposes r.scope)]

def RemovalReview.requiredForInstitution (r : RemovalReview) : Guard := .all [
  r.institutionalBasis,.deny r.institutionalWishException]

def RemovalReview.findings (r : RemovalReview) : List (Branch String) :=
  let emit := report "adult-care-removal" r.scope.point.office.reference
  [emit "unsuitable" [suitabilityId] "Das Betreuungsgericht hat den Betreuer wegen nicht gewährleisteter Eignung zu entlassen." r.suitabilityGround none,
   emit "required-account-intentionally-incorrect" [inaccurateId]
     "Die vorsätzlich falsch erteilte erforderliche Abrechnung ist ein wichtiger Entlassungsgrund." r.accountGround none,
   emit "required-personal-contact-omitted" [contactId]
     "Fehlender erforderlicher persönlicher Kontakt ist ein wichtiger Entlassungsgrund." r.contactGround none,
   emit "important-reason" [importantId,inaccurateId,contactId]
     "Das Betreuungsgericht hat den Betreuer wegen eines wichtigen Grundes zu entlassen." r.importantGround none,
   emit "dismissal-required-on-general-grounds" [suitabilityId,importantId]
     "Mindestens ein zwingender Entlassungsgrund nach Absatz 1 ist festgestellt." r.requiredOnSuitabilityOrImportantGround none,
   emit "registration-lost" [lostRegistrationId]
     "Das Betreuungsgericht hat den Betreuer aus der beruflichen Bestellung zu entlassen." r.registrationGround none,
   emit "volunteers-suffice" [volunteerId]
     "Die Zukunft der konkreten Betreuung kann im Ehrenamt ausreichend gesichert werden und die Bestellung gehört zum erfassten Kreis."
     r.volunteerBasis none,
   emit "should-release-for-volunteer-care" [volunteerId]
     "Das Betreuungsgericht soll nach dem Fallbefund den bisher Bestellten zugunsten der ehrenamtlichen Führung entlassen."
     r.shouldReleaseForVolunteers none,
   emit "required-on-own-request" [ownRequestId]
     "Das Betreuungsgericht hat der Entlassungsbitte wegen des nachträglich eingetretenen Umstands zu entsprechen."
     r.requiredOnOwnRequest none,
   emit "may-release-on-resident-proposal" [proposedId]
     "Das Gericht kann den Betreuer aufgrund des einschlägigen Vorschlags einer mindestens gleich geeigneten Person entlassen."
     r.mayReleaseOnResidentProposal none,
   emit "association-application" [associationRequestId]
     "Der Antrag des Betreuungsvereins trägt den Entlassungsgrund für den Vereinsbetreuer."
     (r.employerGround .association) none,
   emit "authority-application" [authorityCorrespondenceId]
     "Der entsprechende Antrag der Betreuungsbehörde trägt den Entlassungsgrund für den Behördenbetreuer."
     (r.employerGround .authority) none,
   emit "private-continuation-permitted-after-association-application" [associationRequestId,privateContinuationId]
     "Das Gericht kann auf dem Vereinsweg aufgrund des Wunschs und des Einverständnisses die private Fortführung feststellen."
     (r.mayContinuePrivately .association) none,
   emit "private-continuation-permitted-after-authority-application" [authorityCorrespondenceId,privateContinuationId]
     "Das Gericht kann auf dem Behördenweg aufgrund des Wunschs und des Einverständnisses die private Fortführung feststellen."
     (r.mayContinuePrivately .authority) none,
   emit "private-continuation-effective-after-association-application" [associationRequestId,privateContinuationId]
     "Die private Fortführung infolge des Vereinsantrags ist in der festgestellten Reichweite wirksam."
     (r.privateContinuationDetermined .association) (r.privateOrder.data?.bind (·.becameEffective.time)),
   emit "private-continuation-effective-after-authority-application" [authorityCorrespondenceId,privateContinuationId]
     "Die private Fortführung infolge des Behördenantrags ist in der festgestellten Reichweite wirksam."
     (r.privateContinuationDetermined .authority) (r.privateOrder.data?.bind (·.becameEffective.time)),
   emit "required-after-association-application" [associationRequestId,privateContinuationId]
     "Der Vereinsantrag trägt die Entlassungspflicht, solange das Gericht die Fortführung als Privatperson noch nicht wirksam festgestellt hat."
     (r.requiredOnEmployerApplication .association) none,
   emit "required-after-authority-application" [authorityCorrespondenceId,privateContinuationId]
     "Der Behördenantrag trägt die Entlassungspflicht, solange das Gericht die Fortführung als Privatperson noch nicht wirksam festgestellt hat."
     (r.requiredOnEmployerApplication .authority) none,
   emit "sufficient-care-by-natural-persons" [institutionalId]
     "Die Betreuung durch eine oder mehrere natürliche Personen ist für die institutionelle Bestellung hinreichend möglich."
     r.institutionalBasis none,
   emit "resident-wishes-to-keep-appointed-association" [opposingWishId]
     "Der Wunsch des Betreuten begründet die Ausnahme beim zum Betreuer bestellten Verein."
     r.institutionalWishException none,
   emit "institution-must-be-released" [institutionalId,opposingWishId]
     "Die Einrichtung ist als bestellter Betreuer zu entlassen." r.requiredForInstitution none]

namespace Examples

open AdultCareAppointment
open AdultCareAccounting (AccountScope AccountsReview AccountYear CourtRecord Ledger ReportingCalendar)
open AdultCareRelief (ReliefDossier)
open AvoidanceGrounds (Moment)

private def ctx : CaseRef := ⟨"AG Wiese XVII 104","Ruth Klee",100⟩
private def court := "Betreuungsgericht Wiese"
private def keeper := "Pia Haller"
private def association := "Betreuungsverein Blütenstadt"
private def authority := "Betreuungsbehörde Uferland"
private def area : Area := .ordinary "Vermögens- und persönliche Angelegenheiten"
private def appointment := "BESTELLUNG B84"

private def e (id byWhom addressedTo about : String) (t : Tick) : CaseEvent :=
  ⟨ctx.docket,ctx.person,id,byWhom,addressedTo,about,Event.known t,.yes⟩

private def scope (holder : String) (kind : HolderKind) : ReviewScope :=
  let order : CourtOrder := {
    context := ctx
    court
    holder
    reference := appointment
    issued := e "Bestellungsbeschluss B84" court "Betreuungsakte" appointment 10
    appointsThisHolderInThisCase := .yes
    notice := .ordinary (e "Bekanntgabe B84" court holder appointment 18) }
  let active : Scope.Facts := {
    order
    assignments := [⟨area,.yes,.no⟩]
    completeAssignmentList := .yes
    effectBasis := .ordinary ⟨{ctx with asOf := 10},court,appointment,order.issued.eventId,some 61,.yes⟩
    stillOperativeInThisCase := .yes }
  ⟨active,⟨OfficeKey.of active,ctx.asOf,kind,.yes⟩⟩

private def sample (holder : String) (kind : HolderKind) : RemovalReview :=
  let appointed := scope holder kind
  { scope := appointed
    observedAt := 120
    suitability := some ⟨appointed.point,.yes⟩
    otherCause := .absentAfterReview
    account := .absentAfterReview
    contact := .absentAfterReview
    registration := .absentAfterReview
    futureVoluntaryCare := .absentAfterReview
    lawfulDepartureFromVolunteerPreference := .no
    ownRequest := .absentAfterReview
    residentProposal := .absentAfterReview
    employerApplication := .absentAfterReview
    privateContinuation := .absentAfterReview
    privateOrder := .absentAfterReview
    naturalPersonCare := .absentAfterReview
    institutionalWish := .absentAfterReview }

private def professional := sample keeper .otherProfessional
private def unsuitable : RemovalReview := {professional with suitability := some ⟨professional.scope.point,.no⟩}
private def unsuitableElsewhere : RemovalReview := {professional with
  suitability := some ⟨{professional.scope.point with office := {professional.scope.point.office with reference := "Andere Bestellung"}},.no⟩}
private def documentedOtherCause : RemovalReview := {professional with
  otherCause := .documented ⟨professional.scope.point,"Schwerer, konkret festgestellter Vertrauensbruch in derselben Betreuung",.yes⟩ .yes}

private def filing : CaseEvent := e "ABRECHNUNG A71 beim Gericht" keeper court "ABRECHNUNG A71" 83
private def falseContents := AccountContentsReview.otherVerifiedAssessment "Prüfung des eingegangenen Dokuments A71" .yes
private def falseAccount : FalseAccountReview :=
  ⟨.other professional.scope.point.office "ABRECHNUNG A71" .accountToCareCourt filing .yes .yes,
    falseContents,.yes⟩
private def accountingDeliberate : RemovalReview := {professional with account := .documented falseAccount .yes}
private def accountingNegligent : RemovalReview := {professional with
  account := .documented {falseAccount with intentInThisSubmittedAccount := .no} .yes}
private def accountingIntentUnknown : RemovalReview := {professional with
  account := .documented {falseAccount with intentInThisSubmittedAccount := .unknown} .yes}
private def accountingVolunteered : RemovalReview := {professional with account := .documented {falseAccount with
  filing := .other professional.scope.point.office "ABRECHNUNG A71" .accountToCareCourt filing .no .yes} .yes}
private def accountingSentToNeighbor : RemovalReview :=
  let sent := {filing with recipient := "Unbeteiligter Nachbar"}
  {professional with account := .documented {falseAccount with
    filing := .other professional.scope.point.office "ABRECHNUNG A71" .accountToCareCourt sent .yes .yes} .yes}
private def accountingDeliveryOpen : RemovalReview := {professional with account := .documented {falseAccount with
  filing := .other professional.scope.point.office "ABRECHNUNG A71" .accountToCareCourt filing .yes .unknown} .yes}

private def withYearlyArithmetic (ledgerActuallyFiled : Evidence) : RemovalReview :=
  let startDay := Std.Time.PlainDate.ofYearMonthDayClip 2023 10 1
  let closeDay := Std.Time.PlainDate.ofYearMonthDayClip 2024 10 1
  let start := (⟨startDay,0⟩ : Moment).tick?.getD 0
  let close := (⟨closeDay,0⟩ : Moment).tick?.getD 0
  let issued := start - 400
  let evaluation := close + 500
  let atDate := fun id actor recipient about t =>
    {e id actor recipient about 0 with event := Event.known t}
  let later : CaseRef := {ctx with asOf := evaluation}
  let actualOrder : CourtOrder := {professional.scope.office.order with
    context := later
    issued := atDate "Bestellungsbeschluss B84" court "Akte" appointment issued
    notice := .ordinary (atDate "Bekanntgabe B84" court keeper appointment (issued + 30))}
  let actualOffice : Scope.Facts := {professional.scope.office with
    order := actualOrder
    effectBasis := .ordinary ⟨{later with asOf := issued},court,appointment,actualOrder.issued.eventId,some 61,.yes⟩}
  let reviewed : ReviewScope := ⟨actualOffice,⟨OfficeKey.of actualOffice,evaluation,.otherProfessional,.yes⟩⟩
  let a : AccountScope := ⟨⟨actualOffice,area,"Verwaltetes Giro","",.yes⟩,"Girovermögen","RECHNUNG X47","JAHR X47",.yes,.soleCaretaker⟩
  let yearOrder : CourtRecord := ⟨a.office,a.statement,a.year,"Festlegung X47",
    atDate "Erlass der Festlegung" court "Akte" "Festlegung X47" (start - 10),
    atDate "Bekanntgabe der Festlegung" court keeper "Festlegung X47" start,.yes⟩
  let year : AccountYear := ⟨yearOrder,some start,some close,some (close + 200),.yes,.yes,
    some (⟨startDay,closeDay,.fullYear⟩ : ReportingCalendar)⟩
  let ledger : Ledger := ⟨a.office,a.statement,a.year,a.portfolio,
    [⟨"Einnahme E47","Giro",a.portfolio,Event.known (start + 500),.incoming,.found 2500,.yes⟩],
    [],.found 50000,.found 52000,.yes,.yes,.yes⟩
  let noRelief : ReliefDossier := ⟨none,none,[],.yes⟩
  let received := atDate "Rechnung X47 eingegangen" keeper court a.statement (close + 40)
  let accounts : AccountsReview := ⟨a,noRelief,.documented year .yes,some ledger,.documented ⟨received,a.year,.yes⟩ .yes,
    .absentAfterReview,.no⟩
  let audited : AuditReview := {accounts := accounts}
  {professional with
    scope := reviewed
    observedAt := evaluation
    suitability := some ⟨reviewed.point,.yes⟩
    account := .documented ⟨.yearly audited,.arithmeticOfSubmittedLedger ledgerActuallyFiled,.yes⟩ .yes}

private def contactProblem : PersonalContactReview := ⟨professional.scope.point,some 29,some 80,.yes,.no⟩
private def noRequiredContact : RemovalReview := {professional with contact := .documented contactProblem .yes}
private def contactNotRecorded : RemovalReview := {professional with
  contact := .documented {contactProblem with actuallyMaintainedAsRequired := .unknown} .yes}
private def contactBeforeOffice : RemovalReview := {professional with
  contact := .documented {contactProblem with firstIncluded := some 1,lastIncluded := some 17} .yes}

private def registration : RegistrationLoss :=
  ⟨professional.scope.point,"REG R991","Stammbehörde Wiese",
    e "Aufhebungsbescheid" "Stammbehörde Wiese" keeper "REG R991" 63,.revoked,.yes,.yes,.yes,.yes,.yes⟩
private def revoked : RemovalReview := {professional with registration := .documented registration .yes}
private def withdrawn : RemovalReview := {revoked with registration := .documented {registration with direction := .withdrawn} .yes}
private def deleted : RemovalReview := {revoked with registration := .documented {registration with direction := .deleted,legalBasisIsParagraph27OneOrTwo := .no} .yes}
private def uncertainRegistration : RemovalReview := {deleted with
  registration := .documented {registration with direction := .deleted,directionEstablished := .unknown,legalBasisIsParagraph27OneOrTwo := .unknown} .yes}
private def revocationSuspended : RemovalReview := {revoked with
  registration := .documented {registration with actStillEffectiveForThisAssessment := .no} .yes}
private def unrelatedLegalBasis : RemovalReview := {revoked with
  registration := .documented {registration with legalBasisIsParagraph27OneOrTwo := .no} .yes}
private def volunteerRegistration : RemovalReview := {revoked with scope := scope keeper .volunteer}

private def availableAsVolunteer : PotentialCaretaker := ⟨"Elias Mohr",.yes,.yes,.yes⟩
private def future : FutureCare := ⟨professional.scope.point,[availableAsVolunteer],.yes⟩
private def voluntaryCare : RemovalReview := {professional with futureVoluntaryCare := .documented future .yes}
private def justifiedDeparture : RemovalReview := {voluntaryCare with lawfulDepartureFromVolunteerPreference := .yes}
private def paidSubstitute : RemovalReview := {voluntaryCare with futureVoluntaryCare := .documented {future with
  candidates := [{availableAsVolunteer with willServeAsVolunteer := .no}]} .yes}

private def releaseRequest : OwnReleaseRequest := ⟨professional.scope.point,
  e "Eigenentlassungsantrag B84" keeper court appointment 88,.yes,
  "Plötzlich entfallene gesundheitliche Belastbarkeit",Event.known 45,.yes⟩
private def laterChange : RemovalReview := {professional with ownRequest := .documented releaseRequest .yes}
private def priorChange : RemovalReview := {laterChange with
  ownRequest := .documented {releaseRequest with occurred := Event.known 16} .yes}
private def orderOfEventsOpen : RemovalReview := {laterChange with
  ownRequest := .documented {releaseRequest with occurred := Event.known 18} .yes}
private def stillReasonable : RemovalReview := {laterChange with
  ownRequest := .documented {releaseRequest with continuedCareUnreasonableDueToThisChange := .no} .yes}

private def residentProposal : ResidentProposal := ⟨professional.scope.point,"Derya Akman",
  e "Vorschlag N3" ctx.person court "Derya Akman" 79,.yes,.yes,.yes,.yes⟩
private def nominated : RemovalReview := {professional with residentProposal := .documented residentProposal .yes}
private def lessSuitable : RemovalReview := {nominated with
  residentProposal := .documented {residentProposal with atLeastEquallySuitable := .no} .yes}
private def unwilling : RemovalReview := {nominated with
  residentProposal := .documented {residentProposal with willingToAssumeThisOffice := .no} .yes}
private def nomineeWithoutProof : RemovalReview := {nominated with
  residentProposal := .documented {residentProposal with willingToAssumeThisOffice := .unknown} .yes}

private def employment (route : EmploymentRoute) (employer : String) : RemovalReview :=
  let file := sample keeper route.role
  { file with employerApplication := .documented ⟨file.scope.point,employer,route,
    e "Trägerantrag B84" employer court appointment 67,.yes,.yes⟩ .yes }

private def associationRequest := employment .association association
private def authorityRequest := employment .authority authority
private def unauthorizedAssociation : RemovalReview := {associationRequest with
  employerApplication := .documented ⟨associationRequest.scope.point,"Weiterer Verein",.association,
    e "Fremder Antrag B84" "Weiterer Verein" court appointment 67,.no,.yes⟩ .yes}
private def requestForWrongRole : RemovalReview := {associationRequest with scope := scope keeper .otherProfessional}
private def wishAndAgreement : PrivateContinuation := ⟨associationRequest.scope.point,
  e "Wunsch Fortführung" ctx.person court keeper 73,e "Einverständnis P Haller" keeper court appointment 91,.yes,.yes⟩
private def privatePermitted : RemovalReview := {associationRequest with privateContinuation := .documented wishAndAgreement .yes}
private def noAgreement : RemovalReview := {privatePermitted with
  privateContinuation := .documented {wishAndAgreement with agreesToContinueInPrivateCapacity := .no} .yes}

private def privateOrder : PrivateContinuationOrder := ⟨associationRequest.scope.point.office,"Trägerantrag B84",
  e "Fortführungsbeschluss B84" court keeper appointment 105,Event.known 110,.yes⟩
private def privatelyContinued : RemovalReview := {privatePermitted with privateOrder := .documented privateOrder .yes}
private def notYetPrivate : RemovalReview := {privatelyContinued with observedAt := 109}
private def orderForAnotherApplication : RemovalReview := {privatelyContinued with
  privateOrder := .documented {privateOrder with application := "Anderer Trägerantrag"} .yes}
private def contraryOrder : RemovalReview := {privatelyContinued with privateContinuation := noAgreement.privateContinuation}
private def authorityPrivate : RemovalReview := {authorityRequest with
  privateContinuation := .documented wishAndAgreement .yes
  privateOrder := .documented privateOrder .yes}
private def independentReasonSurvives : RemovalReview := {privatelyContinued with
  suitability := some ⟨privatelyContinued.scope.point,.no⟩}

private def replacementFor (r : RemovalReview) : FutureCare := ⟨r.scope.point,
  [⟨"Lale Bertram",.yes,.yes,.no⟩,⟨"Nico Pahl",.yes,.yes,.no⟩],.yes⟩
private def replaceInstitution (holder : String) (kind : HolderKind) : RemovalReview :=
  let r := sample holder kind
  {r with naturalPersonCare := .documented (replacementFor r) .yes}
private def replaceAssociation := replaceInstitution association .appointedAssociation
private def replaceAuthority := replaceInstitution authority .appointedAuthority

private def firmWish (r : RemovalReview) : InstitutionalWish :=
  ⟨r.scope.point,e "Wunsch zum Verbleib des bestellten Trägers" ctx.person court r.scope.point.office.holder 54,.yes⟩
private def keepAssociation : RemovalReview := {replaceAssociation with
  institutionalWish := .documented (firmWish replaceAssociation) .yes}
private def keepAuthority : RemovalReview := {replaceAuthority with
  institutionalWish := .documented (firmWish replaceAuthority) .yes}
private def wishUnknown : RemovalReview := {replaceAssociation with institutionalWish := .unknown}
private def naturalArrangementOpen : RemovalReview := {replaceAssociation with
  naturalPersonCare := .documented {replacementFor replaceAssociation with entireCareSufficientByThisArrangement := .unknown} .yes}

private def yes (g : Guard) : Prop := g.established = true
private def no (g : Guard) : Prop := g.established false = true
private def openBy (g : Guard) : Prop := g.established = false ∧ g.established false = false
private instance (g : Guard) : Decidable (yes g) := inferInstanceAs (Decidable (g.established = true))
private instance (g : Guard) : Decidable (no g) := inferInstanceAs (Decidable (g.established false = true))
private instance (g : Guard) : Decidable (openBy g) := inferInstanceAs (Decidable (g.established = false ∧ g.established false = false))
set_option maxRecDepth 4096
set_option maxHeartbeats 9000000

theorem independent_grounds_and_specific_account_and_contact_consequences :
  yes unsuitable.requiredOnSuitabilityOrImportantGround ∧ no professional.requiredOnSuitabilityOrImportantGround ∧
  openBy unsuitableElsewhere.suitabilityGround ∧ yes documentedOtherCause.importantGround ∧
  yes accountingDeliberate.accountGround ∧ yes accountingDeliberate.importantGround ∧
  no accountingNegligent.accountGround ∧ no accountingVolunteered.accountGround ∧
  no accountingSentToNeighbor.accountGround ∧ openBy accountingDeliveryOpen.accountGround ∧
  openBy accountingIntentUnknown.accountGround ∧ yes noRequiredContact.contactGround ∧
  yes noRequiredContact.importantGround ∧ openBy contactNotRecorded.contactGround ∧ no contactBeforeOffice.contactGround := by decide

theorem the_arithmetic_witness_must_come_from_the_required_account_that_was_filed :
  yes (withYearlyArithmetic .yes).accountGround ∧ yes (withYearlyArithmetic .yes).importantGround ∧
  no (withYearlyArithmetic .no).accountGround ∧ openBy (withYearlyArithmetic .unknown).accountGround := by decide

theorem professional_registration_loss_and_the_volunteer_preference_have_distinct_force :
  yes revoked.registrationGround ∧ yes withdrawn.registrationGround ∧ no deleted.registrationGround ∧
  openBy uncertainRegistration.registrationGround ∧ no revocationSuspended.registrationGround ∧
  no unrelatedLegalBasis.registrationGround ∧ no volunteerRegistration.registrationGround ∧ yes voluntaryCare.volunteerBasis ∧
  yes voluntaryCare.shouldReleaseForVolunteers ∧ yes justifiedDeparture.volunteerBasis ∧
  no justifiedDeparture.shouldReleaseForVolunteers ∧ no paidSubstitute.shouldReleaseForVolunteers := by decide

theorem own_request_requires_later_change_and_nomination_requires_equal_or_better_suitability :
  yes laterChange.requiredOnOwnRequest ∧ no priorChange.requiredOnOwnRequest ∧
  openBy orderOfEventsOpen.requiredOnOwnRequest ∧ no stillReasonable.requiredOnOwnRequest ∧
  yes nominated.mayReleaseOnResidentProposal ∧ no lessSuitable.mayReleaseOnResidentProposal ∧
  no unwilling.mayReleaseOnResidentProposal ∧ openBy nomineeWithoutProof.mayReleaseOnResidentProposal := by decide

theorem employer_application_and_private_continuation_depend_on_actor_wish_assent_and_actual_order :
  yes (associationRequest.requiredOnEmployerApplication .association) ∧
  no (associationRequest.requiredOnEmployerApplication .authority) ∧
  no (unauthorizedAssociation.requiredOnEmployerApplication .association) ∧
  no (requestForWrongRole.requiredOnEmployerApplication .association) ∧
  yes (privatePermitted.mayContinuePrivately .association) ∧
  yes (privatePermitted.requiredOnEmployerApplication .association) ∧
  no (noAgreement.mayContinuePrivately .association) ∧
  yes (privatelyContinued.privateContinuationDetermined .association) ∧
  no (privatelyContinued.requiredOnEmployerApplication .association) ∧
  yes (notYetPrivate.requiredOnEmployerApplication .association) ∧
  openBy (orderForAnotherApplication.privateContinuationDetermined .association) ∧
  openBy (contraryOrder.requiredOnEmployerApplication .association) ∧
  yes (authorityRequest.requiredOnEmployerApplication .authority) ∧
  yes (authorityPrivate.privateContinuationDetermined .authority) ∧
  no (authorityPrivate.requiredOnEmployerApplication .authority) ∧
  yes independentReasonSurvives.requiredOnSuitabilityOrImportantGround := by decide

theorem the_institutional_exception_is_specific_to_the_appointed_association :
  yes replaceAssociation.requiredForInstitution ∧ yes replaceAuthority.requiredForInstitution ∧
  no replaceAuthority.institutionalWishException ∧ yes keepAssociation.institutionalWishException ∧
  no keepAssociation.requiredForInstitution ∧ no keepAuthority.institutionalWishException ∧
  yes keepAuthority.requiredForInstitution ∧ yes wishUnknown.institutionalBasis ∧
  openBy wishUnknown.requiredForInstitution ∧ openBy naturalArrangementOpen.requiredForInstitution := by decide

private def row (included : List String) (id narrative : String) (r : RemovalReview) : PackageCase :=
  let findings := r.findings.filter fun f => f.sources.any included.contains
  ⟨"BETREUERENTLASSUNG-" ++ id,narrative,findings,some r.scope.context.asOf,[],
    ["Die Entlassungsgründe werden am Zeitstand der wirksamen Bestellung geprüft. Soweit eine spätere gerichtliche Feststellung erfasst ist, wird sie bis zur Zeitmarke " ++ toString r.observedAt ++ " geprüft."]⟩

def cases : List PackageCase :=
  let importantGrounds := row [suitabilityId,importantId,inaccurateId,contactId]
  let registrationCases := row [lostRegistrationId]
  let futureVolunteer := row [volunteerId]
  let ownApplication := row [ownRequestId]
  let nomination := row [proposedId]
  let employmentCases := row [associationRequestId,privateContinuationId,authorityCorrespondenceId]
  let combinedGrounds := row [associationRequestId,privateContinuationId,suitabilityId,importantId]
  let institution := row [institutionalId,opposingWishId,authorityCorrespondenceId]
  [
  importantGrounds "SUITABILITY-NOT-ASSURED" "Die Eignung zur Besorgung der Angelegenheiten ist im konkreten Aufgabenkreis nicht mehr gewährleistet." unsuitable,
  importantGrounds "SUITABILITY-OF-ANOTHER-OFFICE" "Die negative Beurteilung betrifft ein anderes Amt derselben Person." unsuitableElsewhere,
  importantGrounds "ANOTHER-IMPORTANT-REASON" "Ein schwerwiegender weiterer Grund ist für genau die bezeichnete Betreuung als wichtiger Grund belegt." documentedOtherCause,
  importantGrounds "DELIBERATE-FALSE-REQUIRED-ACCOUNT" "Der Betreuer reichte die tatsächlich erforderliche Abrechnung mit vorsätzlich falschen Angaben ein." accountingDeliberate,
  importantGrounds "NEGLIGENT-FALSE-ACCOUNT" "Die rechtlich erforderliche Abrechnung war falsch. Der Betreuer handelte erwiesenermaßen fahrlässig." accountingNegligent,
  importantGrounds "FALSE-ACCOUNT-INTENT-UNKNOWN" "Die Abrechnung enthält eine belegte Falschangabe. Ein Befund zum Vorsatz fehlt." accountingIntentUnknown,
  importantGrounds "FALSE-VOLUNTARY-ACCOUNT" "Die eingereichte Abrechnung ist bewusst falsch. Eine Pflicht zur Erteilung der konkreten Abrechnung ist ausdrücklich ausgeschlossen." accountingVolunteered,
  importantGrounds "FALSE-ACCOUNT-SENT-TO-WRONG-PERSON" "Die bewusst falsche Abrechnung wurde nur einem unbeteiligten Nachbarn übermittelt. Für die Pflicht nach § 1865 Absatz 1 ist die Rechnung gegenüber dem Betreuungsgericht zu erteilen." accountingSentToNeighbor,
  importantGrounds "DELIVERY-OF-FALSE-ACCOUNT-OPEN" "Die bewusst falsche Abrechnung war für das Betreuungsgericht bestimmt. Ob sie diesem tatsächlich zuging, bleibt offen." accountingDeliveryOpen,
  importantGrounds "NUMERICALLY-FALSE-FILED-ACCOUNT" "Dieselbe tatsächlich eingereichte Jahresrechnung enthält eine nachgewiesene Rechendifferenz. Der Vorsatz ist als eigener Befund belegt." (withYearlyArithmetic .yes),
  importantGrounds "ARITHMETIC-OF-ANOTHER-LEDGER" "Der rechnerische Befund stammt aus einer anderen Fassung als der tatsächlich erteilten Jahresrechnung." (withYearlyArithmetic .no),
  importantGrounds "REQUIRED-CONTACT-OMITTED" "Im bezeichneten Zeitraum ist der erforderliche persönliche Kontakt nach geklärter Sachlage unterblieben." noRequiredContact,
  importantGrounds "CONTACT-ABSENCE-UNCONFIRMED" "Persönlicher Kontakt war notwendig. Ob er in ausreichendem Umfang stattfand, ist unbekannt." contactNotRecorded,
  importantGrounds "CONTACT-PERIOD-BEFORE-OFFICE" "Der festgestellte fehlende Kontakt betrifft einen Zeitraum vor Wirksamwerden dieses Amts." contactBeforeOffice,
  registrationCases "REGISTRATION-REVOKED" "Die zuständige Stammbehörde hat die zu dieser Bestellung gehörende Registrierung nach BtOG wirksam widerrufen." revoked,
  registrationCases "REGISTRATION-WITHDRAWN" "Die zuständige Stammbehörde hat die zu dieser Bestellung gehörende Registrierung nach BtOG wirksam zurückgenommen." withdrawn,
  registrationCases "REGISTRATION-DELETED" "Die Akte dokumentiert eine Löschung nach § 27 Absatz 3 BtOG." deleted,
  registrationCases "REGISTRATION-CHANGE-NOT-CLASSIFIED" "Das Register enthält eine Änderung, deren Rechtsqualität noch offen ist." uncertainRegistration,
  registrationCases "REGISTRATION-ORDER-NOT-EFFECTIVE" "Der Widerrufsbescheid ist aktenkundig. Seine Wirkung ist am Prüfzeitpunkt nachweislich ausgesetzt." revocationSuspended,
  registrationCases "WITHDRAWAL-OUTSIDE-BTOG-GROUND" "Der belegte Verwaltungsakt beruht auf einer anderen Rechtsgrundlage als § 27 Absatz 1 oder 2 BtOG." unrelatedLegalBasis,
  registrationCases "REGISTRATION-DETERMINATION-FOR-VOLUNTEER-OFFICE" "Die gleiche natürliche Person führt das bezeichnete Amt nachweislich ehrenamtlich." volunteerRegistration,
  futureVolunteer "SUFFICIENT-VOLUNTEER" "Eine ehrenamtliche Person kann künftig die ganze Betreuung des beruflich Bestellten übernehmen." voluntaryCare,
  futureVolunteer "JUSTIFIED-EXCEPTION-TO-PREFERENCE" "Ehrenamtliche Führung wäre möglich. Für diesen Fall ist ein tragfähiger rechtlicher Ausnahmegrund festgestellt." justifiedDeparture,
  futureVolunteer "AVAILABLE-PAID-SUBSTITUTE" "Eine geeignete Person könnte die Betreuung künftig nur beruflich übernehmen." paidSubstitute,
  ownApplication "BETREUER-REQUESTS-RELEASE" "Eine nach der Bestellung eingetretene Veränderung macht weitere Amtsführung unzumutbar. Der Betreuer beantragt die Entlassung." laterChange,
  ownApplication "CIRCUMSTANCE-PREDATES-APPOINTMENT" "Der auftretende Betreuer stützt sein Verlangen auf eine bereits vor seiner Bestellung eingetretene Veränderung." priorChange,
  ownApplication "ORDER-AT-SAME-TIME-UNRESOLVED" "Bestellung und maßgeblicher Wandel liegen an derselben Zeitmarke. Ihre Reihenfolge ist offen." orderOfEventsOpen,
  ownApplication "CONTINUING-OFFICE-REMAINS-REASONABLE" "Die Umstände haben sich nach der Bestellung geändert. Die weitere Amtsführung bleibt zumutbar." stillReasonable,
  nomination "SUITABLE-READY-NOMINEE" "Die betreute Person schlägt eine zulässige mindestens gleich geeignete Person vor. Diese ist zur Übernahme bereit." nominated,
  nomination "LESS-SUITABLE-NOMINEE" "Die vorgeschlagene Person ist willens, aber für die konkrete Betreuung weniger geeignet als die bisherige." lessSuitable,
  nomination "UNWILLING-NOMINEE" "Die vorgeschlagene gleich geeignete Person lehnt die Übernahme ab." unwilling,
  nomination "NOMINEE-WILLINGNESS-OPEN" "Ob die mindestens gleich geeignete vorgeschlagene Person die Betreuung übernehmen will, steht noch offen." nomineeWithoutProof,
  employmentCases "ASSOCIATION-APPLICATION" "Der zuständige Betreuungsverein beantragt die Entlassung seines konkret bestellten Mitarbeiters." associationRequest,
  employmentCases "FOREIGN-ASSOCIATION-APPLICATION" "Der Entlassungsantrag stammt von einem anderen Verein ohne die erforderliche Beziehung zu dieser Bestellung." unauthorizedAssociation,
  employmentCases "SELF-EMPLOYED-NONSTAFF-CARETAKER" "Die Bestellung betrifft einen selbständig Tätigen. Der Verein stellt dennoch einen Antrag als Träger des fraglichen Amts." requestForWrongRole,
  employmentCases "PRIVATE-CONTINUATION-ONLY-PERMITTED" "Der Betreute wünscht die Beibehaltung derselben Person und der Betreuer stimmt privater Fortführung zu. Eine gerichtliche Feststellung liegt noch nicht vor." privatePermitted,
  employmentCases "NO-AGREEMENT-TO-PRIVATE-FORM" "Der Betreute möchte denselben Betreuer behalten. Dieser widerspricht der privaten Fortführung." noAgreement,
  employmentCases "PRIVATE-CONTINUATION-EFFECTIVE" "Das Gericht stellt die private Weiterführung durch dieselbe Person nach Vereinsantrag und beiderseitigen Erklärungen rechtswirksam fest." privatelyContinued,
  employmentCases "PRIVATE-DECISION-STILL-PENDING" "Der Gerichtsbeschluss ist erlassen, erlangt seine Wirkung aber erst nach dem hier beobachteten Zeitpunkt." notYetPrivate,
  employmentCases "PRIVATE-DECISION-IN-OTHER-APPLICATION" "Der vorgelegte Beschluss bezieht sich auf einen anderen Antrag in der Akte." orderForAnotherApplication,
  employmentCases "PRIVATE-DECISION-CONTRARY-TO-ASSENT" "Die Akte belegt eine wirksame Feststellung sowie das ausdrücklich verweigerte Einverständnis zur privaten Fortführung." contraryOrder,
  employmentCases "AUTHORITY-APPLICATION" "Die zuständige Behörde beantragt die Entlassung des in Amtsfunktion konkret bestellten Mitarbeiters." authorityRequest,
  employmentCases "PRIVATE-CONTINUATION-FOR-AUTHORITY-STAFF" "Bei einer Behördenbetreuung durch einen bestellten Mitarbeiter entscheidet das Gericht nach entsprechendem Antrag mit Wunsch und Einverständnis wirksam auf private Fortführung." authorityPrivate,
  combinedGrounds "INDEPENDENT-SUITABILITY-REASON-SURVIVES" "Eine Feststellung zur privaten Fortführung erfasst den Vereinsantrag. Ein davon eigenständiger Eignungsbefund begründet einen weiteren Entlassungsgrund." independentReasonSurvives,
  institution "NATURAL-PERSONS-SUFFICE-FOR-ASSOCIATION" "Zwei natürliche Personen können die bisher vom Verein geführte Betreuung gemeinsam hinreichend übernehmen. Ein entgegenstehender Wunsch ist ausgeschlossen." replaceAssociation,
  institution "RESIDENT-WISHES-TO-KEEP-ASSOCIATION" "Die natürliche Betreuung wäre hinreichend. Die betreute Person möchte ihren bestellten Verein behalten." keepAssociation,
  institution "RESIDENT-WISHES-TO-KEEP-AUTHORITY" "Die bisher bestellte Behörde könnte durch hinreichende Betreuung mit zwei natürlichen Personen abgelöst werden. Die betreute Person möchte die Behörde behalten." keepAuthority,
  institution "WISH-CONCERNING-ASSOCIATION-OPEN" "Die gesetzlich vorgesehene Ablösung des Vereins ist wegen eines noch ungeklärten Wunschs offen." wishUnknown,
  institution "NATURAL-PERSON-ARRANGEMENT-OPEN" "Mehrere geeignete natürliche Personen kämen in Betracht. Die ausreichende Abdeckung aller Aufgaben bleibt offen." naturalArrangementOpen]

end Examples

def package : Package := ⟨"adult-care-removal", "Entlassung des Betreuers nach § 1868 BGB", Examples.cases⟩

end GermanLegalLean.BGB.AdultCareRemoval
