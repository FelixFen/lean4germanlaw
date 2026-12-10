import GermanLegalLean.Statutes.BGB.ContinuedCommunityAssets

namespace GermanLegalLean.BGB.ContinuedCommunityCertificate

open FamilySupport ContinuedCommunityAssets
open KinshipAndParentage (Event)

abbrev issuanceSource := "bgb.1507.1.probate-court-certifies-continuation-on-surviving-spouses-application"
abbrev analogousSource := "bgb.1507.2.inheritance-certificate-rules-apply-correspondingly"

inductive CertificateQuestion where
  | continuingAtReview
  | historicallyContinued (provedAppropriateHistoricalCertification : Evidence)
  | unknown | disputed
  deriving Repr

structure CourtApplication where
  continuation : ActiveContinuation
  purpose : CertificateQuestion
  application : String
  applicant : String
  court : String
  probate : String
  atCourt : Event
  reviewedAt : Tick
  ownContinuationLegallyExistedAtHistoricalReview : Evidence := .unknown
  competentProbateCourt : Evidence := .unknown
  filedBySurvivorOrProperRepresentativeForThisRight : Evidence := .unknown
  legallySufficientStatementsAndProofs : Evidence := .unknown
  filedAfterOriginalDeathWithinSameTick : Evidence := .unknown
  deriving Repr

def CourtApplication.recorded (r : CourtApplication) : Guard :=
  let d := r.continuation.review.death
  .all [
    .check "Antragsteller, Gericht und ursprünglicher Nachlass im konkreten Verfahren sind bezeichnet"
      (!r.applicant.isEmpty && r.probate == d.estateId && !r.application.isEmpty && !r.court.isEmpty &&
        r.reviewedAt ≤ d.assessedAt),
    r.atCourt.byCutoff issuanceSource "Der konkret bezeichnete Antrag ist beim Nachlassgericht eingegangen" r.reviewedAt,
    (match d.died.time,r.atCourt.time with
     | some entered,some request =>
       if entered == request then fact issuanceSource "Der Antrag ging innerhalb derselben Marke nach dem ursprünglichen Todesfall ein"
         r.filedAfterOriginalDeathWithinSameTick
       else .check "Der konkrete Zeugnisantrag ist der Zeit nach dem ersten Todesfall zugeordnet" (entered < request)
     | _,_ => gap issuanceSource "Ursprünglicher Todesfall und konkret zugeordneter Antrag sind zeitlich eingeordnet"),
    fact issuanceSource "Das konkret bezeichnete Nachlassgericht ist für diesen Antrag zuständig" r.competentProbateCourt]

def CourtApplication.scope (r : CourtApplication) : Guard :=
  let d := r.continuation.review.death
  .all [r.recorded,r.continuation.opened,
    .check "Die Person, für die das Zeugnis rechtlich beantragt wird, ist der Überlebende genau dieser Fortsetzung"
      (r.applicant == d.survivor),
    fact issuanceSource "Der Überlebende oder seine rechtlich berechtigte Vertretung hat den konkret bezeichneten Antrag gestellt"
      r.filedBySurvivorOrProperRepresentativeForThisRight,
    match r.purpose with
    | .continuingAtReview =>
      if r.reviewedAt == d.assessedAt then r.continuation.active issuanceSource
      else fact issuanceSource "Die konkret bezeichnete Gütergemeinschaft bestand zum früheren Antragsprüfzeitpunkt noch fort"
        r.ownContinuationLegallyExistedAtHistoricalReview
    | .historicallyContinued acceptable => fact issuanceSource "Die konkret beantragte entsprechende Beurkundung der früheren Fortsetzung ist rechtlich zulässig"
        acceptable
    | .unknown => gap issuanceSource "Zeitliche Reichweite und rechtliche Zulässigkeit des beantragten Zeugnisses sind geklärt"
    | .disputed => fact issuanceSource "Zeitliche Reichweite oder rechtliche Zulässigkeit des konkret beantragten Zeugnisses sind streitig" .disputed]

def CourtApplication.duty (r : CourtApplication) : Guard := .all [
  r.scope,
  fact analogousSource "Die für das konkret beantragte Zeugnis rechtlich erforderlichen Angaben und Nachweise sind erbracht"
    r.legallySufficientStatementsAndProofs]

structure IssueDecision where
  application : String
  court : String
  proceeding : String
  order : String
  decidedAt : Event
  relevantFactsDeterminedByProbateCourt : Evidence := .unknown
  againstExpressPartyWish : Evidence := .unknown
  decisionLegallyFinal : Event := {}
  decisionHasStayedUntilFinalityInOpposedCase : Evidence := .unknown
  formulatedAfterApplicationWithinSameTick : Evidence := .unknown
  partyNotification : Event := {}
  properNotificationOfThisDecisionToTheParties : Evidence := .unknown
  notifiedAfterOrderWithinSameTick : Evidence := .unknown
  deriving Repr

def IssueDecision.recorded (j : IssueDecision) (r : CourtApplication) (atTime : Tick) : Guard :=
  let source := analogousSource
  .all [
    r.recorded,
    .check "Beschluss und Antrag beim zuständigen Nachlassgericht betreffen genau dasselbe Zeugnisverfahren"
      (j.application == r.application && j.court == r.court && !j.proceeding.isEmpty && !j.order.isEmpty),
    j.decidedAt.byCutoff source "Das Gericht hat den für die beantragte Erteilung maßgeblichen Beschluss erlassen" atTime,
    (match r.atCourt.time,j.decidedAt.time with
     | some filed,some decided =>
       if filed == decided then fact source "Der Erlass erfolgte innerhalb derselben Marke nach dem konkret maßgeblichen Antrag"
         j.formulatedAfterApplicationWithinSameTick
       else .check "Die gerichtliche Entscheidung folgt auf den konkreten Antrag" (filed < decided)
     | _,_ => gap source "Antrag und Erlass des entsprechenden Erteilungsbeschlusses sind zeitlich zugeordnet")]

def IssueDecision.mustNotify (j : IssueDecision) (r : CourtApplication) (atTime : Tick) : Guard :=
  .all [j.recorded r atTime,fact analogousSource
    "Der konkrete Beschluss widerspricht dem erklärten Willen eines Beteiligten" j.againstExpressPartyWish]

def IssueDecision.notified (j : IssueDecision) (r : CourtApplication) (atTime : Tick) : Guard :=
  let source := analogousSource
  .all [
    j.recorded r atTime,
    j.partyNotification.byCutoff source "Der konkret zugeordnete Beschluss wurde den Beteiligten bekannt gegeben" atTime,
    fact source "Der festgestellte Bekanntgabevorgang erfüllte die für diesen Beschluss geltenden Anforderungen"
      j.properNotificationOfThisDecisionToTheParties,
    (match j.decidedAt.time,j.partyNotification.time with
     | some decided,some sent =>
       if decided == sent then fact source "Die Bekanntgabe folgte dem Erlass innerhalb derselben Marke"
         j.notifiedAfterOrderWithinSameTick
       else .check "Die Bekanntgabe betrifft einen bereits erlassenen Beschluss" (decided < sent)
     | _,_ => gap source "Erlass und Bekanntgabe des konkreten Beschlusses sind zeitlich zugeordnet")]

def IssueDecision.authorizesIssue (j : IssueDecision) (r : CourtApplication) (atTime : Tick) : Guard :=
  let source := analogousSource
  .all [
    j.recorded r atTime,r.duty,
    (match j.decidedAt.time with
     | some date => .check "Der konkret berücksichtigte Antrag war spätestens bei Beschlusserlass geprüft" (r.reviewedAt ≤ date)
     | none => gap source "Antragsprüfung und Beschlusserlass sind zeitlich zugeordnet"),
    fact source "Das zuständige Gericht hat die erforderlichen Tatsachen im Verfahren entsprechend § 352e festgestellt"
      j.relevantFactsDeterminedByProbateCourt,
    match j.againstExpressPartyWish with
    | .no => .top
    | .yes => .all [
      j.decisionLegallyFinal.byCutoff source "Der den erklärten Willen eines Beteiligten betreffende Beschluss ist rechtskräftig"
        atTime,
      (match j.decidedAt.time,j.decisionLegallyFinal.time with
       | some decided,some final => .check "Die rechtliche Rechtskraft folgt auf den konkret zugeordneten Beschlusserlass"
           (decided ≤ final)
       | _,_ => gap source "Erlass und Rechtskraft desselben Beschlusses sind einander zugeordnet"),
      fact source "Die Aussetzung und das Zurückstellen der Zeugniserteilung bis zur Rechtskraft sind für dieses Verfahren belegt"
        j.decisionHasStayedUntilFinalityInOpposedCase]
    | .unknown => gap source "Ein dem Beschluss entgegenstehender erklärter Wille eines Beteiligten ist geprüft"
    | .disputed => fact source "Das Vorliegen eines dem Beschluss entgegenstehenden erklärten Willens ist streitig" .disputed]

structure IssuedCertificate where
  request : CourtApplication
  decision : IssueDecision
  document : String
  itemOfContinuationAttested : String
  namedSurvivor : String
  delivered : Event
  legallyIssuedWithDocumentedContent : Evidence := .unknown
  deriving Repr

def IssuedCertificate.issued (z : IssuedCertificate) : Guard :=
  let source := analogousSource
  let cutoff := z.request.continuation.review.death.assessedAt
  .all [
    .check "Das ausgestellte Dokument, die darin bezeichnete Fortsetzung und die bescheinigte Person sind konkret zugeordnet"
      (!z.document.isEmpty && z.itemOfContinuationAttested == z.request.continuation.continuedPool &&
        !z.namedSurvivor.isEmpty),
    z.delivered.byCutoff source "Die konkret zugeordnete Urkunde ist tatsächlich bis zur Bewertung erteilt worden" cutoff,
    (match z.delivered.time with
     | some issued => z.decision.recorded z.request issued
     | none => gap source "Gerichtlicher Beschluss und tatsächliche Zeugniserteilung sind zeitlich getrennt festgestellt"),
    fact source "Die Urkunde ist tatsächlich in dem konkret dokumentierten Umfang rechtlich erteilt"
      z.legallyIssuedWithDocumentedContent]

def CourtApplication.rules (r : CourtApplication) (z : Option IssuedCertificate) : List (Branch String) :=
  let d := r.continuation.review.death
  let subject := r.continuation.continuedPool ++ " / " ++ r.applicant
  let decided := z.map (·.decision)
  [emit "nachlassgericht-hat-zeugnis-ueber-fortsetzung-zu-erteilen" subject
    "Auf den konkret zugeordneten Antrag hat das zuständige Nachlassgericht das Zeugnis über die rechtlich bestätigte Fortsetzung zu erteilen."
    [issuanceSource,analogousSource] r.duty (some r.reviewedAt),
   emit "gerichtlicher-beschluss-erlaubt-die-konkrete-erteilung" subject
    "Die Voraussetzungen der entsprechenden Erteilungsentscheidung wurden für genau dieses Zeugnis rechtlich festgestellt."
    [analogousSource]
    (match z with
     | some cert => cert.decision.authorizesIssue r ((cert.delivered.time).getD d.assessedAt)
     | none => gap analogousSource "Die entsprechend erforderliche Erteilungsentscheidung ist für genau dieses Zeugnis geprüft")
    (z.bind (·.delivered.time)),
   emit "widersprechender-beschluss-ist-den-beteiligten-bekanntzugeben" subject
    "Der dem erklärten Willen eines Beteiligten widersprechende Beschluss ist den Beteiligten bekannt zu geben."
    [analogousSource]
    (decided.elim (gap analogousSource "Der für die Bekanntgabe maßgebliche Beschluss ist konkret bezeichnet")
      (fun order => order.mustNotify r d.assessedAt)) (decided.bind (·.decidedAt.time)),
   emit "beschluss-den-beteiligten-tatsaechlich-bekanntgegeben" subject
    "Die für den konkret zugeordneten Beschluss ordnungsgemäße Bekanntgabe ist belegt."
    [analogousSource]
    (decided.elim (gap analogousSource "Die konkrete Bekanntgabe der gerichtlichen Entscheidung ist geprüft")
      (fun order => order.notified r d.assessedAt)) (decided.bind (·.partyNotification.time)),
   emit "zeugnis-ueber-diese-fortsetzung-tatsaechlich-erteilt" subject
    "Das konkret zugeordnete Zeugnis wurde vom zuständigen Nachlassgericht tatsächlich in dem belegten zeitlichen und inhaltlichen Umfang erteilt."
    [analogousSource]
    (match z with
     | some cert => .all [cert.issued,
       .check "Die tatsächlich erteilte Urkunde gehört zu genau dem Antrag dieser Person für diese Masse"
         (cert.request.application == r.application && cert.request.applicant == r.applicant &&
          cert.itemOfContinuationAttested == r.continuation.continuedPool)]
     | none => gap analogousSource "Ein tatsächlich erteiltes Zeugnis für die konkret dargestellte Fortsetzung ist belegt")
    (z.bind (·.delivered.time))]

inductive Invalidation where
  | noWithdrawalProvedThrough (through : Tick) (fullLegalStatusVerified : Evidence)
  | withdrawn (whenEffective : Event) (actualCourtWithdrawalForTheCertificate : Evidence)
      (occursAfterIssueWithinSameTick : Evidence := .unknown)
  | publiclyInvalidated (publication : Event) (firstEffectiveAt : Event) (legalMonthlyPeriodActuallyElapsed : Evidence)
      (publishedAfterIssueWithinSameTick : Evidence := .unknown)
  | unknown | disputed
  deriving Repr

structure CertificateStatus where
  document : IssuedCertificate
  invalidation : Invalidation
  deriving Repr

private def IssuedCertificate.invalidationFollowsIssue (z : IssuedCertificate) (event : Event)
    (afterIssueWithinSameTick : Evidence) : Guard :=
  let source := analogousSource
  match z.delivered.time,event.time with
  | some issued,some invalidation =>
    if issued == invalidation then
      if afterIssueWithinSameTick == .no && event.occurred == .yes then
        fact source "Bestätigte Einziehung oder Veröffentlichung vor Erteilung innerhalb derselben Marke widerspricht dem Urkundenbestand" .disputed
      else fact source "Die Einziehung oder Veröffentlichung folgt der Erteilung innerhalb derselben Marke" afterIssueWithinSameTick
    else if issued < invalidation then .top
    else if z.delivered.occurred == .yes && event.occurred == .yes then
      fact source "Bestätigte Einziehung oder Veröffentlichung ist vor der tatsächlichen Erteilung derselben Urkunde datiert" .disputed
    else gap source "Die spätere Einziehung oder Veröffentlichung und die frühere Erteilung betreffen dieselbe Urkunde"
  | _,_ => gap source "Die tatsächlich erteilte Urkunde und das spätere Verfahren sind zeitlich eindeutig zugeordnet"

private def invalidationBy (event : Event) (time : Tick) (sameTickBefore : Evidence) : Guard :=
  let source := analogousSource
  .all [event.byCutoff source "Die wirksame Einziehung oder Kraftlosigkeit liegt spätestens in der Marke des geprüften Vorgangs" time,
    if event.time == some time then
      fact source "Die Einziehung oder Kraftlosigkeit ging dem konkret geprüften Vorgang innerhalb derselben Marke voran"
        sameTickBefore
    else .top]

def CertificateStatus.revokedAt (z : CertificateStatus) (time : Tick)
    (effectiveBeforeQueryWithinSameTick : Evidence := .unknown) : Guard :=
  let source := analogousSource
  match z.invalidation with
  | .noWithdrawalProvedThrough through verified =>
    if time ≤ through && through ≤ z.document.request.continuation.review.death.assessedAt then
      if verified == .yes then .bottom
      else if verified == .disputed then fact source "Der Status dieses Zeugnisses ist im konkret geprüften Zeitraum streitig" .disputed
      else gap source "Der aktuelle Status des konkreten Zeugnisses ist vollständig geprüft"
    else gap source "Negativnachweis über die Kraftlosigkeit umfasst den konkret geprüften Zeitpunkt"
  | .withdrawn date proper followsIssue =>
    match proper with
    | .yes =>
      if date.occurred == .no then
        fact source "Bestätigter Vollzug und ausdrücklich verneinte tatsächliche Einziehung widersprechen einander" .disputed
      else .all [z.document.invalidationFollowsIssue date followsIssue,
        invalidationBy date time effectiveBeforeQueryWithinSameTick]
    | .disputed => fact source "Zuordnung der Einziehung zur konkret erteilten Urkunde ist streitig" .disputed
    | .no | .unknown => gap source "Eine Rechtswirkung der Einziehungsakte gerade für diese Urkunde ist nachgewiesen"
  | .publiclyInvalidated initial effective observed followsIssue => .all [
    z.document.invalidationFollowsIssue initial followsIssue,
    initial.byCutoff source "Der konkret zugeordnete Beschluss über die Kraftlosigkeit wurde im Bundesanzeiger veröffentlicht" time,
    invalidationBy effective time effectiveBeforeQueryWithinSameTick,
    (match initial.time,effective.time with
     | some published,some legal =>
       if published < legal then .top
       else fact source "Das dokumentierte Fristende widerspricht der Reihenfolge von Veröffentlichung und Wirksamkeit" .disputed
     | _,_ => gap source "Veröffentlichung und rechtlich maßgebliches Fristende sind eingeordnet"),
    if effective.occurred == .yes && observed == .no then
      fact source "Behauptete Wirksamkeit widerspricht dem ausdrücklichen Beleg, dass die Monatsfrist nicht abgelaufen ist" .disputed
    else fact source "Ablauf der konkret zugeordneten gesetzlichen Monatsfrist ist belegt" observed]
  | .unknown => gap source "Die Wirksamkeit einer Einziehung oder öffentlichen Kraftloserklärung ist am geprüften Zeitpunkt ermittelt"
  | .disputed => fact source "Die rechtliche Einziehung oder Kraftlosigkeit dieses Zeugnisses ist streitig" .disputed

def CertificateStatus.operativeAt (z : CertificateStatus) (time : Tick) (issuedFirstAtSameTick : Evidence)
    (revokedFirstAtSameTick : Evidence := .unknown) : Guard :=
  .all [
    z.document.issued,
    (match z.document.delivered.time with
     | some issued =>
       if issued == time then
         fact analogousSource "Die tatsächliche Erteilung ging dem konkret beurteilten Vorgang innerhalb derselben Marke voran"
           issuedFirstAtSameTick
       else .check "Die öffentliche Vertrauenswirkung betrifft ein zum Vorgang bereits erteiltes Zeugnis" (issued < time)
     | none => gap analogousSource "Erteilung und geprüfter Vorgang sind zeitlich bestimmt"),
    .deny (z.revokedAt time revokedFirstAtSameTick)]

structure IncorrectCertificate where
  status : CertificateStatus
  certifiedPositionIsActuallyWrong : Evidence := .unknown
  wrongnessConcernsThisDocumentThroughReview : Evidence := .unknown
  currentHolder : String
  trueEntitledPerson : String
  certifiablyEquivalentReturnClaimant : String
  identifiedStatusHolderIsLawfulApplicant : Evidence := .unknown
  coveredEquivalentSuccessorMayRequestReturn : Evidence := .unknown
  deriving Repr

def IncorrectCertificate.incorrect (r : IncorrectCertificate) : Guard := .all [
  r.status.document.issued,
  fact analogousSource "Das konkrete erteilte Zeugnis erweist sich im geprüften Umfang als unrichtig" r.certifiedPositionIsActuallyWrong,
  fact analogousSource "Die konkrete Unrichtigkeit betrifft bei dieser Beurteilung genau die bezeichnete Urkunde" r.wrongnessConcernsThisDocumentThroughReview]

def IncorrectCertificate.rules (r : IncorrectCertificate) (demandedBy : String) : List (Branch String) :=
  let z := r.status.document
  let d := z.request.continuation.review.death
  let subject := z.document ++ " / " ++ r.currentHolder
  let attested := demandedBy == r.trueEntitledPerson && !demandedBy.isEmpty
  let entitled := .any [
    .all [.check "Die gesetzlich berechtigte Person ist der für die ursprüngliche Fortsetzung bestimmte Überlebende" attested,
      fact analogousSource "Die entsprechende materielle Berechtigung dieser Person zur Rückgabe oder Information ist rechtswirksam bestimmt"
        r.identifiedStatusHolderIsLawfulApplicant],
    .all [.check "Der für die Rückgabe eigenständig berechtigte Antragsteller ist derselbe konkret bezeichnete Anspruchsteller"
        (demandedBy == r.certifiablyEquivalentReturnClaimant && !demandedBy.isEmpty),
      fact analogousSource "Für diese Person besteht eine entsprechende gesetzliche Stellung zur Geltendmachung der Rückgabe"
        r.coveredEquivalentSuccessorMayRequestReturn]]
  [emit "unrichtiges-zeugnis-ist-einzuziehen" subject
    "Das zuständige Nachlassgericht hat das konkret als unrichtig erwiesene Zeugnis einzuziehen."
    [analogousSource] r.incorrect (some d.assessedAt),
   emit "wirksam-eingezogenes-zeugnis-ist-kraftlos" subject
    "Die bestätigte wirksame Einziehung oder gesetzlich wirksame Kraftloserklärung beendet die Wirkung des konkret bezeichneten Zeugnisses."
    [analogousSource] (.all [z.issued,r.status.revokedAt d.assessedAt]) (some d.assessedAt),
   emit "berechtigte-person-kann-rueckgabe-an-nachlassgericht-verlangen" subject
    "Die konkret berechtigte Person darf vom bezeichneten Besitzer die Rückgabe des unrichtigen Zeugnisses an das Nachlassgericht verlangen."
    [analogousSource] (.all [r.incorrect,entitled,.check "Der konkrete aktuelle Besitzer ist bezeichnet" !r.currentHolder.isEmpty])
    (some d.assessedAt),
   emit "auskunft-ueber-bestand-und-verbleib-des-gesamtguts" subject
    "Der durch das unrichtige Zeugnis bezeichnete Empfänger hat der entsprechend berechtigten Person die gebotene Auskunft über Bestand und Verbleib zu erteilen."
    [analogousSource]
    (.all [r.incorrect,
      fact analogousSource "Gerade der verlangende rechtlich Berechtigte hat im entsprechend geprüften Umfang Anspruch auf Auskunft gegenüber dem Empfänger"
        r.identifiedStatusHolderIsLawfulApplicant,.check "Die verlangende Person ist konkret festgestellt und wahrhaft berechtigt" attested])
    (some d.assessedAt)]

inductive CertifiedTransactionKind where
  | acquireAllocatedThing
  | acquireRightInThing
  | releasedFromClaimOfThisMass
  | performanceAddressedToNamedHolderOfThisClaim
  | dispositionOfRightOutsideDirectAcquisition
  deriving Repr

structure CertifiedTransaction where
  document : String
  actor : String
  other : String
  object : String
  kind : CertifiedTransactionKind
  operatedAt : Event
  issuedBeforeTransactionWithinSameTick : Evidence := .unknown
  independentlyMeetsOtherRequirements : Evidence := .unknown
  concernsSameCertifiedMatrimonialPosition : Evidence := .unknown
  knewCertificateIncorrectWhenActed : Evidence := .unknown
  knewCourtDemandedReturnWhenActed : Evidence := .unknown
  revokedBeforeTransactionWithinSameTick : Evidence := .unknown
  deriving Repr

def CertifiedTransaction.protected (a : CertifiedTransaction) (z : CertificateStatus) : Guard :=
  let cert := z.document
  let d := cert.request.continuation.review.death
  if a.document != cert.document || a.actor != cert.namedSurvivor then
    gap analogousSource "Das im konkreten Vorgang vorgelegte Zeugnis und die dort bezeichnete Person passen zur Belegakte"
  else .all [
    .check "Bestimmter Gegenstand, konkret Handelnder und der Dritte sind unterschieden"
      (!a.object.isEmpty && !a.other.isEmpty && a.actor != a.other),
    a.operatedAt.byCutoff analogousSource "Der konkret zugeordnete Erwerb, die schuldbefreiende Leistung oder die Verfügung ist erfolgt" d.assessedAt,
    (match a.operatedAt.time with
     | some happened => z.operativeAt happened a.issuedBeforeTransactionWithinSameTick a.revokedBeforeTransactionWithinSameTick
     | none => gap analogousSource "Die zeitliche Wirksamkeit des Zeugnisses beim tatsächlichen Vorgang ist geklärt"),
    fact analogousSource "Der Vorgang liegt im konkret beurteilten sachlichen Umfang der entsprechenden Zeugnisvermutung"
      a.concernsSameCertifiedMatrimonialPosition,
    fact analogousSource "Die sonst einschlägigen Voraussetzungen des konkreten Erwerbs oder Verfügungsvorgangs sind geprüft"
      a.independentlyMeetsOtherRequirements,
    .deny (.any [
      fact analogousSource "Der Dritte kannte beim betreffenden Vorgang die Unrichtigkeit des Zeugnisses" a.knewCertificateIncorrectWhenActed,
      fact analogousSource "Der Dritte wusste beim betreffenden Vorgang, dass das Nachlassgericht die Rückgabe des Zeugnisses verlangt"
        a.knewCourtDemandedReturnWhenActed])]

def CertificateStatus.presumption (z : CertificateStatus) (time : Tick) (issuedBeforeWithinSameTick : Evidence)
    (revokedBeforeWithinSameTick : Evidence := .unknown) : Branch String :=
  emit "vermutung-im-inhaltlich-zugeordneten-zeugnisumfang" z.document.document
    "Der gesetzlich erfasste Inhalt des konkret erteilten Zeugnisses einschließlich der ausgewiesenen Beschränkungen wird im geprüften Umfang als zutreffend vermutet."
    [analogousSource] (z.operativeAt time issuedBeforeWithinSameTick revokedBeforeWithinSameTick) (some time)

def CertifiedTransaction.rule (a : CertifiedTransaction) (z : CertificateStatus) : Branch String :=
  let explanation := match a.kind with
    | .acquireAllocatedThing => "Der gesetzlich erfasste Schutz betrifft den konkret bezeichneten Gegenstandserwerb."
    | .acquireRightInThing => "Der gesetzlich erfasste Schutz betrifft den Erwerb eines konkret bezeichneten Rechts an diesem Gegenstand."
    | .releasedFromClaimOfThisMass => "Der gesetzlich erfasste Schutz betrifft die konkret bezeichnete Befreiung von einem Recht der Masse."
    | .performanceAddressedToNamedHolderOfThisClaim => "Der gesetzlich erfasste Schutz betrifft die konkrete Leistung auf das Recht der Masse."
    | .dispositionOfRightOutsideDirectAcquisition => "Der gesetzlich erfasste Schutz betrifft die konkret bezeichnete Verfügung über das Recht der Masse."
  emit "schutz-des-konkreten-vorgangs-im-zeugnisumfang" (a.object ++ " / " ++ a.other)
    explanation [analogousSource] (a.protected z) a.operatedAt.time

end GermanLegalLean.BGB.ContinuedCommunityCertificate
