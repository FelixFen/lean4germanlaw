import GermanLegalLean.Statutes.HGB.PartnershipChallengeDeadline

namespace GermanLegalLean.HGB.PartnershipChallengeProcedure

open BGB.AvoidanceGrounds (Moment Observation)

abbrev venueSource := "hgb.113.1.1.exclusive-regional-court-at-seat"
abbrev defendantSource := "hgb.113.2.1.suit-against-partnership"
abbrev representationSource := "hgb.113.2.2.other-partners-represent-jointly"
abbrev informPartnersSource := "hgb.113.3.1.prompt-notice-to-partners"
abbrev reportToCourtSource := "hgb.113.3.2.inform-court-of-partner-notification"
abbrev courtOversightSource := "hgb.113.3.3.court-promotes-prompt-notice"
abbrev hearingSource := "hgb.113.4.1.hearing-usually-after-deadline"
abbrev joinderSource := "hgb.113.4.2.join-related-challenge-proceedings"
abbrev valueSource := "hgb.113.5.1.court-equitably-assesses-value"
abbrev effectSource := "hgb.113.6.1.final-annulment-binds-all-partners"

inductive CourtLevel where
  | regional | local | other | unresolved
  deriving Repr

structure Court where
  id : String
  level : CourtLevel
  district : String
  deriving Repr

structure Partner where
  id : String
  ordinaryRepresentation : Evidence
  deriving Repr

def ordered (first later : Observation) (source : String) : Guard :=
  match first.when?, later.when? with
  | some a, some b => .check "Die erforderliche Reihenfolge der Verfahrensereignisse ist gewahrt" (a.noLaterThan b)
  | _, _ => .fact "Die Reihenfolge der Verfahrensereignisse ist ungeklärt" .unknown [source]

structure Proceeding where
  resolution : PartnershipResolutionDefects.Resolution
  docket : String
  claimant : String
  defendantId : String
  companySeatDistrict : String
  court : Court
  instituted : Observation
  companyServed : Observation
  participants : List Partner
  partnerListComplete : Evidence
  actualRepresentatives : List String
  deriving Repr

def Proceeding.companyId (p : Proceeding) : String := p.resolution.company.business.business.id

def Proceeding.asOf (p : Proceeding) : Moment := p.resolution.company.business.atTime

def Proceeding.scope (p : Proceeding) (source : String) : Guard := .all [
  p.resolution.inStatutoryRegime source,
  .check "Verfahren und klagende Person sind bezeichnet" (!p.docket.isEmpty && !p.claimant.isEmpty),
  p.instituted.seen p.asOf "Die Anfechtungsklage wurde erhoben" [source],
  ordered p.resolution.adopted p.instituted source]

def Proceeding.competentCourt (p : Proceeding) : Guard := .all [
  p.scope venueSource,
  .check "Das Gericht liegt im Bezirk des maßgeblichen Gesellschaftssitzes"
    (!p.court.id.isEmpty && !p.companySeatDistrict.isEmpty && p.court.district == p.companySeatDistrict),
  match p.court.level with
  | .regional => .top
  | .local | .other => .bottom
  | .unresolved => .fact "Gerichtsebene und ausschließliche Zuständigkeit sind ungeklärt" .unknown [venueSource]]

def Proceeding.correctDefendant (p : Proceeding) : Guard := .all [
  p.scope defendantSource,
  .check "Die Gesellschaft selbst ist als Beklagte bezeichnet" (p.defendantId == p.companyId)]

def Proceeding.otherPartners (p : Proceeding) : List Partner :=
  p.participants.filter (·.id != p.claimant)

def Proceeding.partnersDetermined (p : Proceeding) (source : String) : Guard := .all [
  .fact "Der für das Verfahren maßgebliche Gesellschafterbestand ist vollständig ermittelt" p.partnerListComplete [source],
  let ids := p.participants.map Partner.id
  .check "Die ermittelten Gesellschafter sind bestimmt und eindeutig bezeichnet"
    (ids.all (!·.isEmpty) && ids.eraseDups.length == ids.length)]

def Proceeding.jointRepresentationRequired (p : Proceeding) : Guard := .all [
  p.correctDefendant,
  p.partnersDetermined representationSource,
  .all (p.otherPartners.map fun partner =>
    .deny (.fact "Ein anderer Gesellschafter ist nach der allgemeinen Regel vertretungsbefugt"
      partner.ordinaryRepresentation [representationSource]))]

def Proceeding.representedByOtherPartners (p : Proceeding) : Guard := .all [
  p.jointRepresentationRequired,
  let others := p.otherPartners.map Partner.id
  .check "Sämtliche übrigen Gesellschafter vertreten die Gesellschaft gemeinsam"
    (!others.isEmpty && p.actualRepresentatives.eraseDups.length == others.length &&
      others.all p.actualRepresentatives.contains)]

structure PartnerNotice where
  docket : String
  onCompanyBehalf : Evidence
  recipient : String
  sent : Observation
  explainsSuitAndStatus : Evidence
  withoutCulpableDelay : Evidence
  deriving Repr

def Proceeding.noticeOwed (p : Proceeding) : Guard := .all [
  p.correctDefendant,
  p.companyServed.seen p.asOf "Der Gesellschaft wurde die Klage zugestellt" [informPartnersSource],
  ordered p.instituted p.companyServed informPartnersSource]

def PartnerNotice.effectivelyInforms (n : PartnerNotice) (p : Proceeding) : Guard := .all [
  .check "Die Unterrichtung betrifft das anhängige Anfechtungsverfahren"
    (n.docket == p.docket),
  n.sent.seen p.asOf "Der bezeichnete Gesellschafter ist bis zum Prüfzeitpunkt unterrichtet" [informPartnersSource],
  ordered p.companyServed n.sent informPartnersSource,
  .fact "Die Unterrichtung informiert über Klageerhebung und Lage des Rechtsstreits"
    n.explainsSuitAndStatus [informPartnersSource],
  .fact "Die Unterrichtung erfolgt durch die Gesellschaft" n.onCompanyBehalf [informPartnersSource]]

def PartnerNotice.complies (n : PartnerNotice) (p : Proceeding) : Guard := .all [
  n.effectivelyInforms p,
  .fact "Die Unterrichtung erfolgt unverzüglich" n.withoutCulpableDelay [informPartnersSource]]

def Proceeding.allOtherPartnersInformed (p : Proceeding) (notices : List PartnerNotice) : Guard := .all [
  p.noticeOwed,
  p.partnersDetermined informPartnersSource,
  .all (p.otherPartners.map fun partner =>
    .any ((notices.filter (·.recipient == partner.id)).map (·.complies p)))]

structure CourtInformation where
  docket : String
  courtId : String
  reported : Observation
  confirmsActualNotification : Evidence
  deriving Repr

def CourtInformation.complies (n : CourtInformation) (p : Proceeding) (notices : List PartnerNotice) : Guard := .all [
  p.noticeOwed,
  p.partnersDetermined reportToCourtSource,
  .check "Die Nachricht betrifft dasselbe Verfahren und das befasste Gericht"
    (n.docket == p.docket && n.courtId == p.court.id),
  n.reported.seen p.asOf "Die Gesellschaft hat das Gericht in Kenntnis gesetzt" [reportToCourtSource],
  .fact "Die Gesellschaft teilt die erfolgte Unterrichtung zutreffend mit" n.confirmsActualNotification [reportToCourtSource],
  .all (p.otherPartners.map fun partner =>
    .any ((notices.filter (·.recipient == partner.id)).map fun notice =>
      .all [notice.effectivelyInforms p, ordered notice.sent n.reported reportToCourtSource]))]

structure CourtOversight where
  docket : String
  courtId : String
  action : Observation
  appropriatelyEnsuresPromptNotice : Evidence
  deriving Repr

def CourtOversight.complies (o : CourtOversight) (p : Proceeding) : Guard := .all [
  p.scope courtOversightSource,
  .check "Die Maßnahme betrifft dasselbe Gericht und Verfahren" (o.docket == p.docket && o.courtId == p.court.id),
  o.action.seen p.asOf "Das Gericht hat auf die unverzügliche Unterrichtung hingewirkt" [courtOversightSource],
  ordered p.instituted o.action courtOversightSource,
  .fact "Die gerichtliche Maßnahme dient im Einzelfall der unverzüglichen Unterrichtung"
    o.appropriatelyEnsuresPromptNotice [courtOversightSource]]

structure Hearing where
  docket : String
  scheduled : Observation
  firstDayAfterApplicableDeadline : BGB.LimitationSuspension.DayFact
  groundsForEarlierHearing : Evidence
  deriving Repr

def Hearing.complies (h : Hearing) (p : Proceeding) : Guard := .all [
  p.scope hearingSource,
  .check "Die mündliche Verhandlung ist für dieses Verfahren angesetzt" (h.docket == p.docket),
  h.scheduled.seen p.asOf "Der Termin liegt bis zum Prüfzeitpunkt" [hearingSource],
  ordered p.instituted h.scheduled hearingSource,
  .any [
    match h.scheduled.when?, h.firstDayAfterApplicableDeadline with
    | some hearing, .known after => .check "Die mündliche Verhandlung findet nach Ablauf der Klagefrist statt"
        (compare hearing.day after != .lt)
    | _, _ => .fact "Der Ablauf der maßgeblichen Klagefrist ist ungeklärt" .unknown [hearingSource],
    .fact "Ein anerkannter Ausnahmegrund erlaubt den früheren Termin"
      h.groundsForEarlierHearing [hearingSource]]]

structure Joinder where
  otherDocket : String
  relatedChallengePending : Evidence
  sameDisputedResolution : Evidence
  joinedForHearingAndDecision : Evidence
  deriving Repr

def Joinder.required (j : Joinder) (p : Proceeding) : Guard := .all [
  p.scope joinderSource,
  .check "Ein weiteres eigenes Anfechtungsverfahren ist bezeichnet" (!j.otherDocket.isEmpty && j.otherDocket != p.docket),
  .fact "Der weitere Anfechtungsprozess ist anhängig" j.relatedChallengePending [joinderSource],
  .fact "Die anderen Anfechtungsprozesse betreffen denselben maßgeblichen Beschlussstreit"
    j.sameDisputedResolution [joinderSource]]

def Joinder.complies (j : Joinder) (p : Proceeding) : Guard := .all [
  j.required p,
  .fact "Die Verfahren werden gleichzeitig verhandelt und entschieden" j.joinedForHearingAndDecision [joinderSource]]

structure AssessmentOfValue where
  docket : String
  courtId : String
  valueCents : Nat
  considersCircumstances : Evidence
  considersBothParties : Evidence
  exercisesEquitableDiscretion : Evidence
  deriving Repr

def AssessmentOfValue.complies (v : AssessmentOfValue) (p : Proceeding) : Guard := .all [
  p.scope valueSource,
  .check "Das befasste Gericht hat für dieses Verfahren einen Streitwert festgesetzt"
    (v.docket == p.docket && v.courtId == p.court.id && v.valueCents > 0),
  .fact "Das Gericht berücksichtigt alle Umstände des Einzelfalls" v.considersCircumstances [valueSource],
  .fact "Das Gericht berücksichtigt die Bedeutung der Sache für beide Parteien" v.considersBothParties [valueSource],
  .fact "Das Gericht übt billiges Ermessen aus" v.exercisesEquitableDiscretion [valueSource]]

structure JudgmentEffect where
  docket : String
  judgment : PartnershipResolutionDefects.Judgment
  subjectPartner : String
  subjectBelongsToPartnership : Evidence
  deriving Repr

def JudgmentEffect.bindsPartner (j : JudgmentEffect) (p : Proceeding) : Guard := .all [
  p.scope effectSource,
  .check "Das Urteil entstammt genau diesem Anfechtungsprozess" (j.docket == p.docket),
  j.judgment.annuls p.resolution,
  ordered p.instituted j.judgment.becameFinal effectSource,
  .check "Der Gesellschafter, dem gegenüber die Wirkung geprüft wird, ist bezeichnet" (!j.subjectPartner.isEmpty),
  .fact "Die Person gehört zum Kreis der von der Rechtskraft erfassten Gesellschafter"
    j.subjectBelongsToPartnership [effectSource]]

end GermanLegalLean.HGB.PartnershipChallengeProcedure
