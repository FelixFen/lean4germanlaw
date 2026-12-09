import GermanLegalLean.Statutes.BGB.Capacity

namespace GermanLegalLean.BGB

def statementRecipient (message : Communication) : Guard :=
  .check (message.id ++ ": Erklärung gegenüber einem Teil")
    (message.toRole == .actor || message.toRole == .counterparty)

structure RejectionFacts where
  writtenShown : Evidence := .unknown
  notice : Option Communication := none
  noticeClosed : Evidence := .unknown
  notificationRole : Role := .representative
  rejection : Option Communication := none
  rejectionClosed : Evidence := .unknown
  withoutCulpableDelay : Evidence := .unknown
  becauseOfMissingProof : Evidence := .unknown
  deriving Repr

def RejectionFacts.none : RejectionFacts := { noticeClosed := .yes, rejectionClosed := .yes }

namespace RejectionFacts

def noticeGuard (f : RejectionFacts) (basis : String) (start : Tick) : Guard :=
  match f.notice with
  | .none => .fact (basis ++ ": vorherige Kenntnissetzung") (absentEvidence f.noticeClosed)
      ["bgb.111.3.notification"]
  | some notice =>
    .all [
      notice.guard (basis ++ " Kenntnissetzung") start,
      .check (basis ++ ": Kenntnissetzung durch zustimmende Person gegenüber dem anderen Teil")
        (notice.fromRole == f.notificationRole && notice.toRole == .counterparty)]

def rejectionGuard (f : RejectionFacts) (basis : String) (start asOf : Tick) : Guard :=
  let source := ["bgb.111.2.written-proof-and-rejection"]
  let absentProof := Guard.deny (.fact (basis ++ ": schriftliche Einwilligung vorgelegt")
    f.writtenShown source)
  let attempted := match f.rejection with
    | .none => Guard.fact (basis ++ ": Zurückweisung") (absentEvidence f.rejectionClosed) source
    | some rejection => Guard.all [
      rejection.guard (basis ++ " Zurückweisung") asOf,
      .check (basis ++ ": anderer Teil weist gegenüber Minderjährigem oder Vertreter zurück")
        (rejection.fromRole == .counterparty &&
          (rejection.toRole == .actor || rejection.toRole == .representative)),
      .check (basis ++ ": Zurückweisung nach Vornahme") (start < rejection.stamp.time),
      .fact (basis ++ ": Zurückweisung gerade wegen fehlender Vorlage") f.becauseOfMissingProof source,
      .fact (basis ++ ": Zurückweisung unverzüglich") f.withoutCulpableDelay
        ("bgb.121.1.1.unverzueglich" :: source)]
  .all [absentProof, attempted]

def noticeBeforeRejection (f : RejectionFacts) (basis : String) (asOf : Tick) : Guard :=
  .all [
    f.noticeGuard basis (f.rejection.map (·.stamp.time) |>.getD asOf),
    .check (basis ++ ": Kenntnissetzung liegt vor der Zurückweisung")
      (f.rejection.all fun rejection => f.notice.all fun notice =>
        notice.stamp.time < rejection.stamp.time)]

def defeats (f : RejectionFacts) (basis : String) (start asOf : Tick) : Guard :=
  .all [f.rejectionGuard basis start asOf, .deny (f.noticeBeforeRejection basis asOf)]

end RejectionFacts

structure ConsentHistory where
  issuerRole : Role := .representative
  grant : Option Communication := none
  grantClosed : Evidence := .unknown
  revocation : Option Communication := none
  revocationClosed : Evidence := .unknown
  irrevocableFromRelationship : Evidence := .unknown
  /-- Die §-182-III-Schnittstelle betrifft die ausgewählte Zustimmung,
      soweit ein einseitiges Rechtsgeschäft von ihr abhängt. -/
  dependentUnilateral : Evidence := .unknown
  proofReview : RejectionFacts := {}
  deriving Repr

def ConsentHistory.none : ConsentHistory := {
  grantClosed := .yes, revocationClosed := .yes, dependentUnilateral := .no, proofReview := .none }

namespace ConsentHistory

def grantGuard (f : ConsentHistory) (time : Tick) : Guard :=
  let sources := ["bgb.182.1.1.consent-recipients", "bgb.183.1.prior-consent-and-revocation"]
  match f.grant with
  | .none => .fact "Vorherige Einwilligung" (absentEvidence f.grantClosed) sources
  | some grant => .all [
    grant.guard "Einwilligung" time,
    .check "Einwilligung von der für diesen Zustimmungsgrund benannten Person"
      (grant.fromRole == f.issuerRole),
    statementRecipient grant,
    .check "Rechtlich wirksame Einwilligung vor Vornahme" (grant.stamp.time < time)]

def revocationGuard (f : ConsentHistory) (time : Tick) : Guard :=
  let sources := ["bgb.183.1.prior-consent-and-revocation", "bgb.183.2.revocation-recipients"]
  match f.revocation with
  | .none => .fact "Widerruf der Einwilligung vor Vornahme" (absentEvidence f.revocationClosed) sources
  | some r => .all [
    r.guard "Widerruf der Einwilligung" time,
    .check "Widerruf durch die zustimmungsberechtigte Person, bis zur Vornahme"
      (r.fromRole == f.issuerRole && r.stamp.time < time),
    statementRecipient r,
    .check "Widerruf nach Einwilligung" (f.grant.any fun g => g.stamp.time < r.stamp.time),
    .deny (.fact "Zugrunde liegendes Rechtsverhältnis schließt Widerruf aus"
      f.irrevocableFromRelationship sources)]

def appliesByCrossReference (f : ConsentHistory) : Guard :=
  .fact "§ 182 Abs. 3: Einseitiges Rechtsgeschäft von dieser Zustimmung abhängig"
    f.dependentUnilateral ["bgb.182.3.1.rejection-cross-reference"]

def covers (f : ConsentHistory) (executedAt : Tick) : Guard :=
  .all [f.grantGuard executedAt, .deny (f.revocationGuard executedAt)]

def rules (f : ConsentHistory) (s : Situation) : List Rule :=
  let grant := f.grantGuard s.declarationAt
  let revoked := f.revocationGuard s.declarationAt
  let subject := Subject.consent (f.grant.map Communication.id |>.getD "Einwilligung")
  let grantedAt := f.grant.map (·.stamp.time)
  let revokedAt := f.revocation.map (·.stamp.time)
  [
    mkRule "prior-consent" ["bgb.182.1.1.consent-recipients", "bgb.183.1.prior-consent-and-revocation"]
      subject .priorConsentGiven grant grantedAt grantedAt,
    mkRule "consent-form" ["bgb.182.2.1.no-same-form"] subject .consentFormIndependent
      grant grantedAt grantedAt,
    mkRule "consent-revoked" ["bgb.183.1.prior-consent-and-revocation", "bgb.183.2.revocation-recipients"]
      subject .priorConsentRevoked (.all [grant, revoked]) revokedAt revokedAt
  ]

end ConsentHistory

end GermanLegalLean.BGB
