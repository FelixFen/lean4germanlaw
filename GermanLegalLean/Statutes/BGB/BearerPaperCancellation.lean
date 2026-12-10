import GermanLegalLean.Statutes.BGB.BearerPaperReplacement

namespace GermanLegalLean.BGB.BearerPaperCancellation

open BearerDebtInstruments BearerDebtPerformance
open SuretyAgreement (fact gap followedBy)
open PerformanceBreach (Occurrence)
open Obligations (Datum)

abbrev cancellationSource := "bgb.799.1.1.missing-or-destroyed-bearer-paper-may-be-annulled-by-public-notice"
abbrev exceptionsSource := "bgb.799.1.2.coupons-and-interest-free-sight-papers-are-excluded"
abbrev informationSource := "bgb.799.2.1.issuer-owes-former-holder-information-for-notice-or-payment-ban"
abbrev certificateSource := "bgb.799.2.1.issuer-owes-former-holder-necessary-certificates"
abbrev certificateCostSource := "bgb.799.2.2.former-holder-bears-and-advances-cost-of-certificates"
abbrev substitutionSource := "bgb.800.1.successful-applicant-may-demand-replacement-for-annulled-paper"
abbrev continueClaimSource := "bgb.800.1.claim-from-paper-remains-separately-assertable"
abbrev substitutionCostSource := "bgb.800.2.applicant-bears-and-advances-replacement-costs"

inductive PaperKind where
  | bearerDebt (payableOnSight : Evidence) (interestFree : Evidence)
  | interestCoupon | annuityCoupon | profitShareCoupon
  | unknown | disputed
  deriving Repr

def PaperKind.excluded : PaperKind → Guard
  | .bearerDebt sight free => .all [
      fact exceptionsSource "Die konkrete Schuldverschreibung ist rechtlich auf Sicht zahlbar" sight,
      fact exceptionsSource "Die konkrete Schuldverschreibung ist unverzinslich" free]
  | .interestCoupon => fact exceptionsSource "Bei der Urkunde handelt es sich um einen Zinsschein" .yes
  | .annuityCoupon => fact exceptionsSource "Bei der Urkunde handelt es sich um einen Rentenschein" .yes
  | .profitShareCoupon => fact exceptionsSource "Bei der Urkunde handelt es sich um einen Gewinnanteilschein" .yes
  | .unknown => gap exceptionsSource "Art oder Eigenschaften der konkret geprüften Schuldurkunde"
  | .disputed => fact exceptionsSource "Die Art der konkreten Urkunde ist streitig" .disputed

inductive DepartingTerm where
  | noDeviation (recordsComplete : Evidence)
  | excludesProcedure (clause : String) (appliesToThisInstrument : Evidence)
  | unknown | disputed
  deriving Repr

def DepartingTerm.excludes : DepartingTerm → Guard
  | .noDeviation complete =>
    fact cancellationSource "Die Urkunde bestimmt nach vollständiger Prüfung etwas Abweichendes" (absentEvidence complete)
  | .excludesProcedure clause operative =>
    if clause.isEmpty then gap cancellationSource "Genau bezeichnete rechtswirksame Abweichung in der Urkunde"
    else fact cancellationSource "Die abweichende Bestimmung in genau dieser Urkunde schließt das Aufgebot aus" operative
  | .unknown => gap cancellationSource "Gegebenenfalls wirksame abweichende Urkundenbestimmung zum Aufgebot"
  | .disputed => fact cancellationSource "Abweichende Urkundenbestimmung zum Aufgebot ist streitig" .disputed

structure CancellationTerms where
  key : Key
  kind : PaperKind
  terms : DepartingTerm
  deriving Repr

def CancellationTerms.proceduralBar (x : CancellationTerms) (b : Instrument) : Guard :=
  if x.key != b.key then gap exceptionsSource "Ausschlüsse aufgrund der Art oder des Inhalts der konkreten Urkunde"
  else .any [x.kind.excluded,x.terms.excludes]

inductive LossKind where
  | missing | destroyed
  deriving Repr

inductive LaterLocation where
  | missingThrough (cutoff : Tick) (continuousAbsenceProved : Evidence)
  | recovered (key : Key) (returned : Occurrence) (endsLegalAbsence : Evidence)
      (absenceUntilReturnEstablished : Evidence)
  | unknown | disputed
  deriving Repr

structure Loss where
  key : Key
  priorHolder : Holding
  act : Occurrence
  kind : LossKind
  concernsTheOriginalPreviouslyHeld : Evidence := .unknown
  wasTheFormerHolderAtTheLoss : Evidence := .unknown
  lossAfterCirculationIfAtSameTime : Evidence := .unknown
  laterLocation : LaterLocation := .unknown
  deriving Repr

def Loss.verified (l : Loss) (b : Instrument) (c : Circulation) (asOf : Tick) (source : String) : Guard :=
  if l.key != b.key then gap source "Abhandenkommen oder Vernichtung genau der bezeichneten Originalurkunde"
  else .all [
    c.binds b asOf,
    l.act.observed asOf (match l.kind with
      | .missing => "Das konkret bezeichnete Original ist abhandengekommen"
      | .destroyed => "Das konkret bezeichnete Original wurde vernichtet") [source],
    followedBy c.act l.act l.lossAfterCirculationIfAtSameTime source,
    l.priorHolder.actual b l.priorHolder.assessedAt source,
    .check "Beleg über den früheren Besitz liegt bis zum Zeitpunkt des Verlusts" (l.priorHolder.assessedAt ≤ l.act.atTime),
    fact source "Verlust oder Vernichtung erfasst das zuvor von dieser Person gehaltene Original"
      l.concernsTheOriginalPreviouslyHeld,
    fact source "Die bestimmte Person hatte die konkrete Urkunde als bisheriger Inhaber inne"
      l.wasTheFormerHolderAtTheLoss]

def LaterLocation.continues (later : LaterLocation) (document : Key)
    (lossEvent : Occurrence) (kind : LossKind) (asOf : Tick) (source : String) : Guard :=
  match later with
  | .recovered key returned ends priorMissing =>
    if key != document || returned.name == lossEvent.name || returned.atTime < lossEvent.atTime then
      gap source "Das Wiederauffinden muss demselben verlorenen Original und seiner rechtlichen Zeitfolge zugeordnet sein"
    else if returned.atTime > asOf then
      fact source "Das rechtliche Abhandenkommen dauerte bis zum früheren Prüfzeitpunkt an" priorMissing
    else
      let recovery := Guard.all [returned.observed asOf "Belegtes Wiederauffinden der ursprünglichen Urkunde" [source],
        fact source "Das Original ist nach dem konkret geprüften Vorgang rechtlich nicht mehr abhandengekommen" ends]
      match kind with
      | .missing =>
        if recovery.established then .deny recovery
        else if ends == .disputed || returned.established == .disputed then
          fact source "Rechtlich beendendes Wiederauffinden der Urkunde ist streitig" .disputed
        else gap source "Fortdauer des Verlusts, wenn der gewählte Wiederauffindensvorgang nicht feststeht"
      | .destroyed =>
        if recovery.established then fact source "Nachgewiesene Vernichtung und Wiederauffinden desselben Originals widersprechen sich" .disputed
        else gap source "Ursprüngliche Vernichtung und behauptetes Wiederauffinden derselben Urkunde"
  | .missingThrough cutoff complete =>
    if asOf ≤ cutoff then fact source "Das Original fehlt durchgehend bis zum konkreten Prüfzeitpunkt"
      (if complete == .no then .unknown else complete)
    else gap source "Abhandenkommen nach dem letzten nachgewiesenen Zustand"
  | .disputed => fact source "Fortdauer des Abhandenkommens ist streitig" .disputed
  | .unknown => match kind with
    | .missing => gap source "Fortdauer des Abhandenkommens zum rechtlich maßgeblichen Zeitpunkt"
    | .destroyed => .top

def Loss.continues (l : Loss) (asOf : Tick) (source : String) : Guard :=
  l.laterLocation.continues l.key l.act l.kind asOf source

def maySeekAnnulment (b : Instrument) (c : Circulation) (l : Loss) (x : CancellationTerms) (asOf : Tick) : Guard :=
  .all [l.verified b c asOf cancellationSource,l.continues asOf cancellationSource,.deny (x.proceduralBar b)]

structure Application where
  key : Key
  proceeding : String
  applicant : String
  court : String
  submitted : Occurrence
  competentCourtDeterminedUnder466 : Evidence := .unknown
  copyOrFullyIdentifyingDescription : Evidence := .unknown
  lossAndEntitlementCrediblyShown : Evidence := .unknown
  oathOffered : Evidence := .unknown
  reportedLossStillGovernsTheApplication : Evidence := .unknown
  followsLossIfAtSameTime : Evidence := .unknown
  deriving Repr

def Application.regular (a : Application) (b : Instrument) (c : Circulation) (l : Loss)
    (x : CancellationTerms) (asOf : Tick) : Guard :=
  if a.key != b.key || a.applicant != l.priorHolder.holder || a.court.isEmpty || a.proceeding.isEmpty then
    gap cancellationSource "Konkretes Aufgebotsverfahren zum Antrag des bisherigen Inhabers"
  else .all [
    maySeekAnnulment b c l x a.submitted.atTime,
    a.submitted.observed asOf "Tatsächlicher Antrag des bisher Berechtigten auf Kraftloserklärung" [cancellationSource],
    followedBy l.act a.submitted a.followsLossIfAtSameTime cancellationSource,
    fact cancellationSource "Das zuständige Gericht ist für dieses konkrete Verfahren nach § 466 FamFG bestimmt"
      a.competentCourtDeterminedUnder466,
    fact cancellationSource "Eine Abschrift oder die nach § 468 FamFG zur vollständigen Erkennbarkeit nötigen Angaben liegen vor"
      a.copyOrFullyIdentifyingDescription,
    fact cancellationSource "Verlust und bisherige Inhaberstellung sind im konkreten Verfahren glaubhaft gemacht"
      a.lossAndEntitlementCrediblyShown,
    fact cancellationSource "Die Versicherung der Wahrheit der Angaben an Eides statt ist im Antrag angeboten"
      a.oathOffered,
    fact cancellationSource "Der bezeichnete Verlust oder die Vernichtung ist für den Antrag rechtlich weiterhin maßgebend"
      a.reportedLossStillGovernsTheApplication]

structure Annulment where
  key : Key
  proceeding : String
  court : String
  obtainedBy : String
  decision : Occurrence
  actuallyDeclaresThisPaperVoid : Evidence := .unknown
  orderHasOperativeEffectAtAssessment : Evidence := .unknown
  decisionAfterApplicationIfAtSameTime : Evidence := .unknown
  deriving Repr

def Annulment.effectiveForKey (o : Annulment) (a : Application) (key : Key) (asOf : Tick) (source : String) : Guard :=
  if o.key != key || o.key != a.key || o.proceeding != a.proceeding || o.court != a.court ||
     o.obtainedBy != a.applicant || o.proceeding.isEmpty then
    gap source "Ausschließungsbeschluss über dieselbe Urkunde und aus demselben Verfahren"
  else .all [
    a.submitted.observed asOf "Antrag desjenigen, der den Ausschließungsbeschluss erwirkt hat" [source],
    o.decision.observed asOf "Tatsächlich ergangener Ausschließungsbeschluss" [source],
    followedBy a.submitted o.decision o.decisionAfterApplicationIfAtSameTime source,
    fact source "Der Ausschließungsbeschluss erklärt die konkrete Schuldverschreibung nach § 478 FamFG für kraftlos"
      o.actuallyDeclaresThisPaperVoid,
    fact source "Der konkret zugeordnete Ausschließungsbeschluss ist im geprüften Zeitpunkt rechtlich wirksam"
      o.orderHasOperativeEffectAtAssessment]

def Annulment.effective (o : Annulment) (a : Application) (b : Instrument) (asOf : Tick) (source : String) : Guard :=
  o.effectiveForKey a b.key asOf source

inductive BanTiming where
  | duringProceeding (afterOpeningAtSameTime : Evidence)
  | priorToProceeding (independentlyAdmissibleBeforeOpening : Evidence) (beforeOpeningAtSameTime : Evidence)
  deriving Repr

structure PaymentBan where
  key : Key
  proceeding : String
  court : String
  obtainedBy : String
  requested : Occurrence
  issued : Occurrence
  addressee : String
  actualOrderForThisBearerPaper : Evidence := .unknown
  specificallyRequestedByTheNamedApplicant : Evidence := .unknown
  operativeAtAssessment : Evidence := .unknown
  timing : BanTiming
  afterRequestAtSameTime : Evidence := .unknown
  deriving Repr

def PaymentBan.appliesForKey (z : PaymentBan) (a : Application) (key : Key) (asOf : Tick) : Guard :=
  if z.key != key || z.key != a.key || z.proceeding != a.proceeding || z.court != a.court ||
     z.obtainedBy != a.applicant || z.addressee != key.issuer || z.proceeding.isEmpty then
    gap informationSource "Gerichtlich veranlasste Zahlungssperre im konkreten Verfahren gegenüber dem Aussteller"
  else
    let procedure := match z.timing with
      | .duringProceeding order => Guard.all [
        a.submitted.observed asOf "Tatsächlich eingeleitetes Aufgebotsverfahren" [informationSource],
        followedBy a.submitted z.issued order informationSource]
      | .priorToProceeding admissible order => Guard.all [
        fact informationSource "Gerichtliche Voranordnung der Zahlungssperre ist in genau diesem Fall vor Aufgebot gesetzlich zulässig"
          admissible,
        if a.submitted.established == .yes then followedBy z.issued a.submitted order informationSource else .top]
    .all [procedure,
    z.requested.observed asOf "Tatsächlicher gesonderter Antrag auf eine Zahlungssperre" [informationSource],
    z.issued.observed asOf "Tatsächlich erlassenes gerichtliches Zahlungsverbot" [informationSource],
    followedBy z.requested z.issued z.afterRequestAtSameTime informationSource,
    fact informationSource "Der bezeichnete Antragsteller hat die konkrete Zahlungssperre für dieses Papier beantragt"
      z.specificallyRequestedByTheNamedApplicant,
    fact informationSource "Für gerade dieses Papier ist im konkreten Aufgebotsverfahren eine Zahlungssperre nach § 480 FamFG erlassen worden"
      z.actualOrderForThisBearerPaper,
    fact informationSource "Die operative Wirkung genau dieser Zahlungssperre für die bezeichnete Leistung ist festgestellt"
      z.operativeAtAssessment]

def PaymentBan.applies (z : PaymentBan) (a : Application) (b : Instrument) (asOf : Tick) : Guard :=
  z.appliesForKey a b.key asOf

inductive AssistanceKind where
  | information | certificate
  deriving BEq, Repr

def AssistanceKind.source : AssistanceKind → String
  | .information => informationSource
  | .certificate => certificateSource

inductive AdministrativePurpose where
  | publicNotice | paymentBan
  deriving Repr

structure AssistanceRequest where
  key : Key
  byFormerHolder : String
  toIssuer : String
  requested : Occurrence
  kind : AssistanceKind
  purpose : AdministrativePurpose
  necessaryForTheNamedLegalPurpose : Evidence := .unknown
  afterLossIfAtSameTime : Evidence := .unknown
  deriving Repr

def AssistanceRequest.owed (r : AssistanceRequest) (b : Instrument) (c : Circulation) (l : Loss) (asOf : Tick) : Guard :=
  let src := r.kind.source
  if r.key != b.key || r.byFormerHolder != l.priorHolder.holder || r.toIssuer != b.key.issuer then
    gap src "Verlangen des früheren Inhabers wegen der konkret bezeichneten Urkunde an den Aussteller"
  else .all [
    l.verified b c asOf src,
    r.requested.observed asOf "Konkretes Auskunfts- oder Zeugnisverlangen des bisherigen Inhabers" [src],
    followedBy l.act r.requested r.afterLossIfAtSameTime src,
    l.continues r.requested.atTime src,
    fact src (match r.purpose with
      | .publicNotice => "Genau die begehrte Auskunft oder das Zeugnis ist für das konkret verfolgte Aufgebot erforderlich"
      | .paymentBan => "Genau die begehrte Auskunft oder das Zeugnis ist für die konkret verfolgte Zahlungssperre erforderlich")
      r.necessaryForTheNamedLegalPurpose]

def AssistanceRequest.certificateCosts (r : AssistanceRequest) (b : Instrument) (c : Circulation)
    (l : Loss) (asOf : Tick) : Guard :=
  .all [r.owed b c l asOf,.check "Die Kostenregel erfasst das verlangte Zeugnis" (r.kind == .certificate)]

structure SubstitutionRequest where
  key : Key
  requester : String
  issuer : String
  annulmentDecision : String
  request : Occurrence
  legallyRequestsANewBearerPaperForThisOne : Evidence := .unknown
  requestAfterAnnulmentAtSameTime : Evidence := .unknown
  deriving Repr

def SubstitutionRequest.replacement (r : SubstitutionRequest) (b : Instrument) (a : Application)
    (o : Annulment) (asOf : Tick) : Guard :=
  if r.key != b.key || r.requester != o.obtainedBy || r.issuer != b.key.issuer ||
     r.annulmentDecision != o.decision.name then
    gap substitutionSource "Verlangen des erfolgreichen Antragstellers für das im konkreten Beschluss bezeichnete Papier"
  else .all [
    o.effective a b asOf substitutionSource,
    r.request.observed asOf "Belegtes Ersatzverlangen nach dem konkreten Ausschließungsbeschluss" [substitutionSource],
    followedBy o.decision r.request r.requestAfterAnnulmentAtSameTime substitutionSource,
    fact substitutionSource "Das konkrete Verlangen richtet sich auf Ersatz gerade der für kraftlos erklärten Urkunde"
      r.legallyRequestsANewBearerPaperForThisOne]

def Annulment.retainsClaimForSuccessfulApplicant (o : Annulment) (a : Application) (b : Instrument) (asOf : Tick) : Guard :=
  o.effective a b asOf continueClaimSource

def SubstitutionRequest.costs (r : SubstitutionRequest) (b : Instrument) (a : Application)
    (o : Annulment) (asOf : Tick) : Guard :=
  r.replacement b a o asOf

end GermanLegalLean.BGB.BearerPaperCancellation
