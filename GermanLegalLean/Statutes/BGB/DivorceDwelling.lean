import GermanLegalLean.Statutes.BGB.DivorceRequirements
import GermanLegalLean.Statutes.BGB.ResidentialFixedTerm
import GermanLegalLean.Statutes.BGB.ResidentialLeaseSuccession

namespace GermanLegalLean.BGB.DivorceDwelling

open FamilySupport
open MarriageImpediments (Key)
open KinshipAndParentage (Event)
open LeaseObligationsAndRentReduction (LeaseRef)

abbrev allotmentSource := "bgb.1568a.1.1.transfer-of-use-for-greater-need-or-equity"
abbrev titleSource := "bgb.1568a.2.1.special-real-right-of-other-spouse-requires-avoidance-of-inequitable-hardship"
abbrev apartmentTitleSource := "bgb.1568a.2.2.corresponding-protection-for-condominium-or-permanent-residence-right"
abbrev changeSource := "bgb.1568a.3.1.replace-previous-tenant-or-continue-joint-lease-alone"
abbrev noticeSource := "bgb.1568a.3.1.1.joint-notice-received-by-landlord"
abbrev finalSource := "bgb.1568a.3.1.2.final-substantive-housing-allocation-decision"
abbrev landlordExitSource := "bgb.1568a.3.2.corresponding-extraordinary-termination-under-563-4"
abbrev serviceSource := "bgb.1568a.4.1.employment-provided-dwelling-requires-third-party-consent-or-serious-hardship"
abbrev formationSource := "bgb.1568a.5.1.spouse-and-lessor-may-require-new-lease-at-usual-local-terms"
abbrev fixedSource := "bgb.1568a.5.2.lessor-may-demand-appropriate-fixed-term-under-575-1-or-on-equity"
abbrev rentSource := "bgb.1568a.5.3.lessor-may-demand-reasonable-rent-if-not-agreed"
abbrev marketSource := "bgb.1568a.5.3.local-comparable-rent-if-in-doubt"
abbrev expiresSource := "bgb.1568a.6.1.one-year-after-final-divorce-absent-prior-pendency-of-same-claim"

/-- Shared by the dwelling and household-goods modules. The judicial divorce
    case is distinguished from any proceeding about the specific asset. -/
structure RequestKey where
  marriage : Key
  divorceProceeding : String
  object : String
  asks : String
  other : String
  deriving BEq, Repr

structure Request where
  divorce : DivorceRequirements.Case
  key : RequestKey
  relatesLegallyToTheConcreteDivorce : Evidence := .unknown
  deriving Repr

def Request.bound (r : Request) (source : String) : Guard := .all [
  r.divorce.bound source,
  .check "Der konkrete Gegenstand, die Scheidungssache und die unterschiedlichen Ehegatten sind zugeordnet"
    (r.key.marriage == r.divorce.marriage && r.key.divorceProceeding == r.divorce.proceeding &&
      !r.key.object.isEmpty && r.key.marriage.contains r.key.asks && r.key.marriage.contains r.key.other &&
      r.key.asks != r.key.other),
  fact source "Die Frage betrifft die Rechtslage anlässlich gerade dieser Scheidung, gegebenenfalls als rechtlich entsprechende Folgesache"
    r.relatesLegallyToTheConcreteDivorce]

def Request.atTime (r : Request) (t : Tick) (source : String) : Guard := .all [r.bound source,
  .check "Der konkrete Vorgang gehört zeitlich zu dieser Ehe und zum bereits betrachteten Zeitraum"
    (r.divorce.marriageBegan ≤ t && t ≤ r.divorce.examinedAt)]

structure Balance where
  subject : RequestKey
  examinedAt : Tick
  childWelfareAndCircumstancesConsidered : Evidence := .unknown
  asksHasGreaterNeedForUse : Evidence := .unknown
  otherReasonsOfEquity : Evidence := .unknown
  deriving Repr

def Balance.justifies (v : Balance) (r : Request) (source : String) : Guard :=
  if v.subject != r.key || v.examinedAt != r.divorce.examinedAt then
    gap source "Bedarf und Billigkeit sind für denselben Gegenstand, dieselben Ehegatten und die maßgebliche Zeit geprüft"
  else .any [
    .all [fact source "Wohl etwaiger im Haushalt lebender Kinder und Lebensverhältnisse der Ehegatten sind berücksichtigt"
      v.childWelfareAndCircumstancesConsidered,
      fact source "Die antragstellende Eheperson ist danach stärker auf die Nutzung angewiesen als die andere"
        v.asksHasGreaterNeedForUse],
    fact source "Andere hierfür geprüfte Billigkeitsgründe tragen die beanspruchte Überlassung" v.otherReasonsOfEquity]

inductive RealTitle where
  | landOwnership | usufruct | heritableBuildingRight | rightOfResidence | condominium | permanentRightOfResidence
  deriving BEq, Repr

def RealTitle.source : RealTitle → String
  | .condominium | .permanentRightOfResidence => apartmentTitleSource
  | _ => titleSource

inductive Holding where
  | sole
  | withThirdParty (person : String)
  | togetherWithTheAskingSpouse
  | unknown | disputed
  deriving Repr

structure OpposingTitle where
  subject : RequestKey
  examinedAt : Tick
  holder : String
  property : String
  classification : RealTitle
  holding : Holding
  firmlyEstablishedForTheSameDwelling : Evidence := .unknown
  deriving Repr

def OpposingTitle.protected (o : OpposingTitle) (r : Request) : Guard :=
  let source := o.classification.source
  if o.subject != r.key || o.examinedAt != r.divorce.examinedAt then
    gap source "Die dingliche Rechtsposition ist gerade für diese Wohnung und den maßgeblichen Zeitraum geprüft"
  else .all [
    .check "Der besonders geschützte Inhaber ist der andere Ehegatte und die dingliche Rechtsposition ist konkret bezeichnet"
      (o.holder == r.key.other && !o.property.isEmpty),
    fact source "Das bezeichnete Recht ist dinglich nachgewiesen und bezieht sich auf das Grundstück beziehungsweise die Wohnung"
      o.firmlyEstablishedForTheSameDwelling,
    match o.holding with
    | .sole => .top
    | .withThirdParty p => .check "Der gemeinsam Berechtigte ist eine von beiden Ehegatten verschiedene Person"
        (!p.isEmpty && !r.key.marriage.contains p)
    | .togetherWithTheAskingSpouse => .bottom
    | .unknown => gap source "Recht besteht allein oder mit einer dritten Person"
    | .disputed => fact source "Berechtigung allein oder mit Drittem ist streitig" .disputed]

def OpposingTitle.sameRight (a b : OpposingTitle) : Bool :=
  a.subject == b.subject && a.examinedAt == b.examinedAt && a.holder == b.holder &&
    a.property == b.property && a.classification == b.classification

structure UsageReview where
  request : Request
  sameDwellingActuallyServedAsTheirMaritalHome : Evidence := .unknown
  interests : Balance
  possibleOpposingTitles : List OpposingTitle := []
  opposingRealRightsAreCompletelyExamined : Evidence := .unknown
  necessaryToAvoidInequitableHardship : Evidence := .unknown
  deriving Repr

def UsageReview.scope (u : UsageReview) (source : String) : Guard := .all [u.request.bound source,
  fact source "Genau diese Wohnung ist für die geprüfte Frage die bisherige Ehewohnung"
    u.sameDwellingActuallyServedAsTheirMaritalHome]

def UsageReview.assessTitle (u : UsageReview) (item : OpposingTitle) : Guard :=
  let records := (u.possibleOpposingTitles.filter (·.sameRight item)).map (·.protected u.request)
  if records.any (·.established) && records.any (·.established false) then
    fact item.classification.source "Gegenläufige Befunde betreffen genau dieselbe dingliche Rechtsposition" .disputed
  else item.protected u.request

def UsageReview.protection (u : UsageReview) : Guard :=
  .any ((u.possibleOpposingTitles.map u.assessTitle) ++ [
    fact titleSource "Eine weitere für diesen Anspruch einschlägige dingliche Rechtsposition bleibt möglich"
      (absentEvidence u.opposingRealRightsAreCompletelyExamined)])

def UsageReview.general (u : UsageReview) : Guard := .all [
  u.scope allotmentSource,u.interests.justifies u.request allotmentSource]

def UsageReview.qualified (u : UsageReview) : Guard := .all [u.general,
  .any [.deny u.protection,
    fact titleSource "Die beanspruchte Überlassung ist notwendig, um die konkret geprüfte unbillige Härte zu vermeiden"
      u.necessaryToAvoidInequitableHardship]]

def UsageReview.rules (u : UsageReview) : List (Branch String) :=
  let name := u.request.key.object
  let t := some u.request.divorce.examinedAt
  [emit "divorce-dwelling-general-usage-ground" name
      "Höherer Bedarf oder andere Billigkeitsgründe begründen die allgemeinen Voraussetzungen der Wohnungsüberlassung."
      [allotmentSource] u.general t,
   emit "divorce-dwelling-protected-real-title" name
      "Eine konkret zugeordnete dingliche Rechtsposition des anderen Ehegatten verlangt für die Überlassung zusätzlich die Abwendung unbilliger Härte."
      [titleSource,apartmentTitleSource] (.all [u.scope titleSource,u.protection]) t,
   emit "divorce-dwelling-claim-for-use" name
      "Der Ehegatte kann von der anderen Eheperson anlässlich der Scheidung die Überlassung der konkreten Ehewohnung verlangen."
      [allotmentSource,titleSource,apartmentTitleSource] u.qualified t]

inductive LeaseClaim where
  | enter (existingLease : String)
  | establish (lessor : String)
  deriving BEq, Repr

structure ClaimKey where
  request : RequestKey
  kind : LeaseClaim
  deriving BEq, Repr

structure DivorceFinality where
  petition : DivorceRequirements.Petition
  judgment : DivorceRequirements.Decision
  deriving Repr

def DivorceFinality.forRequest (f : DivorceFinality) (r : Request) : Guard :=
  f.judgment.dissolves r.divorce f.petition

structure YearLimit where
  claim : ClaimKey
  divorceJudgment : String
  finalDivorceAt : Tick
  expiredFrom : Tick
  lastDayCalculatedUnderApplicableLaw : Evidence := .unknown
  deriving Repr

inductive PendingClaim where
  | entered (claim : ClaimKey) (proceeding : String) (whenPending : Event)
    (thisSpecificClaimWasLegallyPending : Evidence) (becamePendingBeforeExpiryAtSameTick : Evidence)
  | explicitlyNoTimelyProceeding (confirmed : Evidence)
  | unknown | disputed
  deriving Repr

def PendingClaim.protects (p : PendingClaim) (k : ClaimKey) (limit : YearLimit) (r : Request) : Guard :=
  match p with
  | .entered bound process when qualified sameTick =>
    if bound != k then gap expiresSource "Rechtshängigkeit ist zu genau diesem Eintritts- oder Begründungsanspruch geklärt"
    else .all [.check "Die konkrete Rechtshängigkeit ist einem Verfahren zugeordnet" !process.isEmpty,
      when.byCutoff expiresSource "Gerade dieser Anspruch ist im betreffenden Verfahren tatsächlich rechtshängig geworden"
        r.divorce.examinedAt,
      fact expiresSource "Der maßgebliche prozessrechtliche Eintritt der Rechtshängigkeit ist festgestellt" qualified,
      match when.time with
      | some date =>
        if date == limit.expiredFrom then
          fact expiresSource "Die Rechtshängigkeit ging dem gesetzlichen Fristablauf innerhalb derselben Zeitmarke voraus" sameTick
        else .check "Die Rechtshängigkeit des konkreten Anspruchs ist vor dem gesetzlichen Fristende eingetreten"
          (date < limit.expiredFrom)
      | none => gap expiresSource "Zeitpunkt der maßgeblichen Rechtshängigkeit und zeitliches Verhältnis zum Fristablauf"]
  | .explicitlyNoTimelyProceeding confirmed =>
    fact expiresSource "Rechtzeitige Rechtshängigkeit dieses konkreten Anspruchs ist nach vollständiger Prüfung ausgeschlossen"
      (absentEvidence confirmed)
  | .unknown => gap expiresSource "Rechtzeitige Rechtshängigkeit gerade des geprüften Anspruchs"
  | .disputed => fact expiresSource "Rechtzeitige Rechtshängigkeit desselben Anspruchs ist streitig" .disputed

structure TimeBar where
  finalDivorce : DivorceFinality
  year : YearLimit
  pendency : PendingClaim
  deriving Repr

def TimeBar.deadlineReached (l : TimeBar) (r : Request) (claim : ClaimKey) (t : Tick) : Guard :=
  if l.year.claim != claim || l.year.divorceJudgment != l.finalDivorce.judgment.judgment ||
      l.finalDivorce.judgment.legallyEffectiveFinality.time != some l.year.finalDivorceAt then
    gap expiresSource "Die Jahresfrist gehört zu genau diesem Anspruch und zur Rechtskraft der Endentscheidung der Scheidungssache"
  else
    let finalGuard := l.finalDivorce.forRequest r
    if !finalGuard.established then
      gap expiresSource "Der Rechtskraftbeleg muss gerade die betreffende Endentscheidung in der Scheidungssache betreffen"
    else if t < l.year.finalDivorceAt then
      .check "Die Scheidungsentscheidung war beim geprüften Ereignis bereits rechtskräftig" false
    else if l.year.expiredFrom ≤ l.year.finalDivorceAt then
      fact expiresSource "Das eingegebene Fristende liegt entgegen dem Rechtskraftbeleg vor oder bei Rechtskraft" .disputed
    else .all [r.atTime t expiresSource,finalGuard,
      if l.year.lastDayCalculatedUnderApplicableLaw == .yes then .all [
        fact expiresSource "Das Ende der gesetzlichen Jahresfrist ist nach dem maßgeblichen Zeit- und Verfahrensrecht berechnet" .yes,
        .check "Das geprüfte Ereignis liegt bei oder nach dem rechtlich bestimmten Ende der Jahresfrist" (l.year.expiredFrom ≤ t)]
      else fact expiresSource "Das rechtlich maßgebliche Fristende ist nachprüfbar bestimmt"
        (if l.year.lastDayCalculatedUnderApplicableLaw == .disputed then .disputed else .unknown)]

def TimeBar.lapsesAt (l : TimeBar) (r : Request) (claim : ClaimKey) (t : Tick) : Guard :=
  .all [l.deadlineReached r claim t,.deny (l.pendency.protects claim l.year r)]

structure DivorceNotFinalThrough where
  marriage : Key
  proceeding : String
  reviewedUpTo : Tick
  noFinalDivorceDecisionForThisCaseThroughReview : Evidence := .unknown
  deriving Repr

inductive DeadlineFile where
  | computed (timeBar : TimeBar)
  | beforeFinality (record : DivorceNotFinalThrough)
  | unknown
  deriving Repr

def DeadlineFile.lapses (limits : DeadlineFile) (r : Request) (claim : ClaimKey) (t : Tick) : Guard :=
  match limits with
  | .computed l => l.lapsesAt r claim t
  | .beforeFinality record =>
    if record.marriage != r.key.marriage || record.proceeding != r.key.divorceProceeding ||
        record.reviewedUpTo < t || r.divorce.examinedAt < record.reviewedUpTo then
      gap expiresSource "Fehlende Scheidungsrechtskraft ist für dieselbe Sache zum maßgeblichen Zeitpunkt untersucht"
    else .deny (fact expiresSource "Für diese Scheidung steht der Eintritt der Rechtskraft bis zum geprüften Zeitpunkt nachweislich aus"
      (if record.noFinalDivorceDecisionForThisCaseThroughReview == .no then .unknown
        else record.noFinalDivorceDecisionForThisCaseThroughReview))
  | .unknown => gap expiresSource "Scheidungsrechtskraft, konkreter Fristablauf und gegebenenfalls rechtzeitige Rechtshängigkeit sind geprüft"

def DeadlineFile.expiryTime : DeadlineFile → Option Tick
  | .computed l => some l.year.expiredFrom
  | _ => none

inductive InitialTenants where
  | solelyByOtherSpouse
  | byBothSpouses
  | otherwise
  | unknown | disputed
  deriving Repr

def InitialTenants.covered : InitialTenants → Guard
  | .solelyByOtherSpouse | .byBothSpouses => .top
  | .otherwise => .bottom
  | .unknown => gap changeSource "Vor dem Wechsel war die zur Überlassung verpflichtete Eheperson allein oder waren beide ursprünglich Mietpartei"
  | .disputed => fact changeSource "Die ursprünglichen Vertragsparteien auf Mieterseite sind streitig" .disputed

structure ExistingLease where
  contract : String
  thing : String
  landlord : String
  recordedBeforeChange : InitialTenants
  appliesToThisDwelling : Evidence := .unknown
  existenceImmediatelyBefore : List (Tick × Evidence) := []
  deriving Repr

def ExistingLease.qualified (l : ExistingLease) (r : Request) : Guard := .all [
  .check "Der konkrete bestehende Mietvertrag, sein Vermieter und dieselbe Ehewohnung sind zugeordnet"
    (l.thing == r.key.object && !l.contract.isEmpty && !l.landlord.isEmpty),
  fact changeSource "Das konkret bezeichnete Mietverhältnis betrifft die bisherige Ehewohnung" l.appliesToThisDwelling]

def ExistingLease.continuesBefore (l : ExistingLease) (t : Tick) : Guard :=
  let records := (l.existenceImmediatelyBefore.filter (·.1 == t)).map (·.2)
  let value := if records.contains .disputed || (records.contains .yes && records.contains .no) then .disputed
    else if records.contains .yes then .yes else if records.contains .no then .no else .unknown
  fact changeSource s!"Genau dieses Mietverhältnis bestand unmittelbar vor der maßgeblichen Zeitmarke {t}" value

structure JointNotice where
  subject : RequestKey
  lease : String
  landlord : String
  notice : String
  given : Event
  received : Event
  bothSpousesNotifiedLandlordOfExactAllocation : Evidence := .unknown
  thisReceiptIsLegallyEffective : Evidence := .unknown
  issuanceBeforeReceiptWithinSameTick : Evidence := .unknown
  deriving Repr

private def ordered (a b : Tick) (source phrase : String) (sameTick : Evidence) : Guard :=
  if a == b then fact source (phrase ++ " innerhalb derselben Zeitmarke") sameTick
  else .check phrase (a < b)

def JointNotice.triggers (a : JointNotice) (r : Request) (l : ExistingLease) : Guard :=
  if a.subject != r.key || a.lease != l.contract || a.landlord != l.landlord then
    gap noticeSource "Die Mitteilung, ihr Empfänger und ihr Zugang gehören zur konkreten Überlassung und zu diesem bisherigen Mietvertrag"
  else .all [.check "Die konkrete zweipersonale Mitteilung ist bezeichnet" !a.notice.isEmpty,
    a.given.byCutoff noticeSource "Die Mitteilung der beiden Ehegatten ist tatsächlich abgegeben" r.divorce.examinedAt,
    a.received.byCutoff noticeSource "Dieselbe Mitteilung ist dem bezeichneten Vermieter tatsächlich zugegangen" r.divorce.examinedAt,
    fact noticeSource "Die Mitteilung stammt rechtlich von den beiden Ehegatten und bezeichnet die Überlassung dieser Wohnung"
      a.bothSpousesNotifiedLandlordOfExactAllocation,
    fact noticeSource "Dieser Zugang beim vorgesehenen Vermieter ist rechtlich wirksam eingeordnet" a.thisReceiptIsLegallyEffective,
    match a.given.time,a.received.time with
    | some issued,some receipt => .all [r.atTime issued noticeSource,
      ordered issued receipt noticeSource "Der Zugang folgt auf die zugeordnete Abgabe" a.issuanceBeforeReceiptWithinSameTick]
    | _,_ => gap noticeSource "Abgabezeit und Zugangszeit der zugeordneten Mitteilung"]

inductive ConnectionToDivorce where
  | independent (legallyConfirmed : Evidence)
  | linkedUnderFamFG (divorce : DivorceFinality) (divorceFinalityPrecedesEffectWithinSameTick : Evidence)
  | unknown | disputed
  deriving Repr

structure HousingJudgment where
  subject : RequestKey
  lease : String
  proceeding : String
  decision : String
  pronounced : Event
  finality : Event
  allocatesThisDwellingAsEndDecision : Evidence := .unknown
  finalityFollowsPronouncementWithinSameTick : Evidence := .unknown
  connection : ConnectionToDivorce := .unknown
  deriving Repr

def HousingJudgment.operativeTime (a : HousingJudgment) : Option Tick :=
  match a.connection,a.finality.time with
  | .linkedUnderFamFG f _,some housing =>
    f.judgment.legallyEffectiveFinality.time.map (max housing)
  | .independent _,t => t
  | _,_ => none

def HousingJudgment.triggers (a : HousingJudgment) (r : Request) (l : ExistingLease) : Guard :=
  if a.subject != r.key || a.lease != l.contract then
    gap finalSource "Die Endentscheidung gehört zu genau der Wohnungszuweisung und demselben Mietverhältnis"
  else .all [
    .check "Das Verfahren betrifft die Wohnungszuweisung als eigene Sache mit eigener Entscheidung"
      (!a.proceeding.isEmpty && !a.decision.isEmpty),
    a.pronounced.byCutoff finalSource "Die konkrete Endentscheidung über die Wohnungszuweisung ist erlassen" r.divorce.examinedAt,
    a.finality.byCutoff finalSource "Die Endentscheidung des Wohnungszuweisungsverfahrens ist tatsächlich rechtskräftig"
      r.divorce.examinedAt,
    fact finalSource "Die Endentscheidung ordnet die Überlassung dieser Wohnung an die konkret bezeichnete Eheperson an"
      a.allocatesThisDwellingAsEndDecision,
    (match a.pronounced.time,a.finality.time with
     | some order,some final => .all [r.atTime order finalSource,
        ordered order final finalSource "Die Rechtskraft der Wohnungszuweisung folgt auf ihre Endentscheidung"
          a.finalityFollowsPronouncementWithinSameTick]
     | _,_ => gap finalSource "Erlass und Rechtskraft der Wohnungszuweisung sind zueinander zeitlich eingeordnet"),
    match a.connection,a.finality.time with
    | .independent checked,_ => fact finalSource "Für diese Wohnungszuweisung ist die Wirksamkeit rechtlich unabhängig vom Scheidungsverbund geprüft" checked
    | .linkedUnderFamFG f sameTick,some housing => .all [
      f.forRequest r,
      match f.judgment.legallyEffectiveFinality.time with
      | some divorce =>
        if divorce == housing then
          fact finalSource "Die Scheidungsrechtskraft steht der Wirkung der Zuweisung an derselben Zeitmarke nach § 148 FamFG nicht entgegen" sameTick
        else .top
      | none => gap finalSource "Die Rechtskraft der Scheidung begrenzt nach § 148 FamFG den Wirkungsbeginn der zugewiesenen Folgesache"]
    | .disputed,_ => fact finalSource "Die rechtliche Einordnung derselben Zuweisung im Scheidungsverbund ist streitig" .disputed
    | _,_ => gap finalSource "Die zusätzliche zeitliche Wirkung des Scheidungsverbunds ist bei dieser konkreten Entscheidung geprüft"]

structure ChangeReview where
  usage : UsageReview
  lease : ExistingLease
  housingAllocatedToRequestingSpouseInThisCase : Evidence := .unknown
  notice : Option JointNotice := none
  judgment : Option HousingJudgment := none
  examinedSourcesOfAllAlternativeTriggers : Evidence := .unknown
  timeBar : DeadlineFile := .unknown
  deriving Repr

def ChangeReview.claim (c : ChangeReview) : ClaimKey := ⟨c.usage.request.key,.enter c.lease.contract⟩

def ChangeReview.fromNotice (c : ChangeReview) : Guard :=
  let r := c.usage.request
  match c.notice with
  | some a => .all [a.triggers r c.lease,
    match a.received.time with
    | some date => .all [c.lease.continuesBefore date,.deny (c.timeBar.lapses r c.claim date)]
    | none => gap noticeSource "Zeitpunkt des Zugangs zum Abgleich mit dem gesetzlichen Erlöschen"]
  | none => fact noticeSource "Es kann eine weitere wirksame Mitteilung der Ehegatten geben"
      (absentEvidence c.examinedSourcesOfAllAlternativeTriggers)

def ChangeReview.fromJudgment (c : ChangeReview) : Guard :=
  let r := c.usage.request
  match c.judgment with
  | some a => .all [a.triggers r c.lease,
    match a.operativeTime with
    | some date => .all [c.lease.continuesBefore date,.deny (c.timeBar.lapses r c.claim date)]
    | none => gap finalSource "Wirkungsdatum der Endentscheidung zum Abgleich mit dem gesetzlichen Erlöschen"]
  | none => fact finalSource "Es kann eine weitere wirksame Endentscheidung über die Zuweisung geben"
      (absentEvidence c.examinedSourcesOfAllAlternativeTriggers)

def ChangeReview.scope (c : ChangeReview) : Guard := .all [
  c.usage.scope changeSource,c.lease.qualified c.usage.request,c.lease.recordedBeforeChange.covered]

def ChangeReview.triggers (c : ChangeReview) : Guard := .all [c.scope,
  fact changeSource "Die Überlassung an die konkret bezeichnete andere Eheperson ist rechtlich verbindlich zugeordnet"
    c.housingAllocatedToRequestingSpouseInThisCase,
  .any [c.fromNotice,c.fromJudgment]]

def ChangeReview.earliestProved (c : ChangeReview) : Option Tick :=
  if !c.triggers.established then none
  else
    let notice := if c.fromNotice.established then c.notice.bind (·.received.time) else none
    let judgment := if c.fromJudgment.established then c.judgment.bind HousingJudgment.operativeTime else none
    match notice,judgment with
    | some a,some b => some (min a b)
    | some a,none => if c.fromJudgment.established false then some a else none
    | none,some b => if c.fromNotice.established false then some b else none
    | _,_ => none

def ChangeReview.change (c : ChangeReview) (joint : Bool) : Guard := .all [c.triggers,
  match c.lease.recordedBeforeChange with
  | .solelyByOtherSpouse => .check "Zuvor war allein der zur Überlassung verpflichtete Ehegatte Vertragspartei auf Mieterseite" (!joint)
  | .byBothSpouses => .check "Zuvor waren beide Ehegatten Vertragsparteien auf Mieterseite" joint
  | .otherwise => .bottom
  | .unknown => gap changeSource "Vor dem Wechsel waren der zur Überlassung verpflichtete Ehegatte allein oder beide Vertragspartei"
  | .disputed => fact changeSource "Die ursprünglichen Vertragsparteien auf Mieterseite sind streitig" .disputed]

def ChangeReview.lapses (c : ChangeReview) : Guard :=
  .all [c.scope,.deny c.triggers,
    c.timeBar.lapses c.usage.request c.claim c.usage.request.divorce.examinedAt,
    match c.timeBar.expiryTime with
    | some date => c.lease.continuesBefore date
    | none => gap expiresSource "Der bisherige Vertrag und die denkbare Erlöschensmarke sind einander zugeordnet"]

def ChangeReview.rules (c : ChangeReview) : List (Branch String) :=
  let name := c.lease.contract
  let reference := [changeSource,noticeSource,finalSource,expiresSource]
  [emit "divorce-lease-change-through-joint-notice" name
      "Die zugegangene gemeinsame Mitteilung erfüllt einen gesetzlichen Anknüpfungstatbestand für den einmaligen Wechsel."
      [changeSource,noticeSource,expiresSource] (.all [c.triggers,c.fromNotice]) (c.notice.bind (·.received.time)),
   emit "divorce-lease-change-through-final-housing-allocation" name
      "Die wirksame rechtskräftige Wohnungszuweisung erfüllt einen gesetzlichen Anknüpfungstatbestand für den einmaligen Wechsel."
      [changeSource,finalSource,expiresSource] (.all [c.triggers,c.fromJudgment]) (c.judgment.bind HousingJudgment.operativeTime),
   emit "divorce-sole-tenant-replaced-by-spouse-with-assigned-dwelling" name
      "Die übernehmende Eheperson tritt im konkreten bisherigen Mietvertrag an Stelle des zur Überlassung verpflichteten Ehegatten ein."
      reference (c.change false) c.earliestProved,
   emit "divorce-joint-tenancy-continued-by-one-spouse" name
      "Die übernehmende Eheperson führt das konkrete, bisher von beiden eingegangene Mietverhältnis allein fort."
      reference (c.change true) c.earliestProved,
   emit "divorce-lease-entry-claim-expires-without-pendency" name
      "Der noch offene Eintrittsanspruch ist nach Rechtskraft der Scheidung und Ablauf der Jahresfrist mangels rechtzeitiger Rechtshängigkeit erloschen."
      [expiresSource] c.lapses c.timeBar.expiryTime]

structure TerminationWindow where
  lease : String
  dwelling : String
  newTenant : String
  informedLandlord : String
  learned : Event
  monthEndsFrom : Tick
  legallyKnewOfFinalChange : Evidence := .unknown
  knowledgeAfterChangeWithinSameTick : Evidence := .unknown
  monthCalculatedUnderApplicableLaw : Evidence := .unknown
  importantPersonalReasonEstablished : Evidence := .unknown
  correspondingRuleAppliesToThisEntryOrContinuation : Evidence := .unknown
  deriving Repr

def TerminationWindow.availableAt (w : TerminationWindow) (c : ChangeReview) (t : Tick) : Guard :=
  let r := c.usage.request
  let source := landlordExitSource
  if w.lease != c.lease.contract || w.dwelling != r.key.object || w.newTenant != r.key.asks ||
      w.informedLandlord != c.lease.landlord then
    gap source "Kenntnis, Kündigungsgrund und Frist gehören zum konkreten Vermieter, Mietverhältnis und eintretenden Ehegatten"
  else .all [r.atTime t source,
    .any [c.change false,c.change true],
    w.learned.byCutoff source "Der Vermieter hat vom endgültigen Wechsel in diesem Mietverhältnis Kenntnis erlangt" t,
    fact source "Die konkrete Kenntnis betrifft den endgültigen Eintritt und nicht nur einen erwarteten Wechsel"
      w.legallyKnewOfFinalChange,
    (match c.earliestProved,w.learned.time with
     | some change,some known => .all [
       ordered change known source "Die Kenntnis folgte dem belegten endgültigen Übergang" w.knowledgeAfterChangeWithinSameTick,
       .check "Der berechnete Monat endet nach der maßgeblichen Kenntnis" (known < w.monthEndsFrom)]
     | _,_ => gap source "Endgültiger Eintritt und der Beginn der Monatsfrist sind rechtlich zugeordnet"),
    (if w.monthCalculatedUnderApplicableLaw == .yes then .all [
      fact source "Die Monatsfrist wurde nach den einschlägigen gesetzlichen Regeln berechnet" .yes,
      .check "Der Prüfzeitpunkt liegt vor Ablauf der rechtlich bestimmten Monatsfrist" (t < w.monthEndsFrom)]
     else fact source "Die rechtlich maßgebliche Monatsfrist ist nachprüfbar ermittelt"
       (if w.monthCalculatedUnderApplicableLaw == .disputed then .disputed else .unknown)),
    fact source "Ein wichtiger Grund in der Person des Eintretenden liegt beim betroffenen Mietverhältnis vor"
      w.importantPersonalReasonEstablished,
    fact source "Die entsprechende Anwendung des § 563 Absatz 4 erfasst den konkret eingetretenen Wechsel"
      w.correspondingRuleAppliesToThisEntryOrContinuation]

structure TerminationAct where
  lease : String
  landlord : String
  recipient : String
  declaration : String
  delivered : Event
  legallyEffectiveAccessAndRequiredForm : Evidence := .unknown
  observesStatutoryTerminationPeriod : Evidence := .unknown
  deriving Repr

def TerminationAct.effective (a : TerminationAct) (w : TerminationWindow) (c : ChangeReview) : Guard :=
  if a.lease != c.lease.contract || a.landlord != c.lease.landlord || a.recipient != c.usage.request.key.asks then
    gap landlordExitSource "Die Kündigung ist dem Vermieter, dem übernehmenden Ehegatten und demselben Mietverhältnis zugeordnet"
  else .all [
    .check "Die konkret beurteilte Kündigungserklärung ist bezeichnet" !a.declaration.isEmpty,
    a.delivered.byCutoff landlordExitSource "Die konkrete Kündigung ist beim gesetzlich maßgeblichen Empfänger zugegangen"
      c.usage.request.divorce.examinedAt,
    fact landlordExitSource "Zugang, Adressierung und Form sind bei dieser Kündigung rechtlich geprüft"
      a.legallyEffectiveAccessAndRequiredForm,
    fact landlordExitSource "Die Kündigung wahrt die gesetzliche Kündigungsfrist" a.observesStatutoryTerminationPeriod,
    match a.delivered.time with
    | some date => w.availableAt c date
    | none => gap landlordExitSource "Zeitpunkt des Kündigungszugangs innerhalb der Monatsfrist"]

def TerminationWindow.rules (w : TerminationWindow) (c : ChangeReview) (act : Option TerminationAct := none) : List (Branch String) :=
  let sources := [landlordExitSource,ResidentialLeaseSuccession.evictionSource,changeSource,noticeSource,finalSource,expiresSource]
  let reviewAt := c.usage.request.divorce.examinedAt
  [emit "divorce-lease-lessor-extraordinary-termination-right" c.lease.contract
      "Der Vermieter kann innerhalb der Kenntnisfrist aus wichtigem Grund in der Person des Eintretenden außerordentlich mit gesetzlicher Frist kündigen."
      sources (w.availableAt c reviewAt) (some reviewAt),
   emit "divorce-lease-lessor-exercised-extraordinary-termination" c.lease.contract
      "Der Vermieter hat diese besondere Kündigungsbefugnis beim konkret übernommenen Mietverhältnis rechtlich wirksam ausgeübt."
      sources (match act with
      | some a => a.effective w c
      | none => gap landlordExitSource "Tatsächliche rechtzeitige Abgabe und Zugang einer wirksamen Kündigung") (act.bind (·.delivered.time))]

inductive EmploymentHousing where
  | noLink (exclusionEstablished : Evidence)
  | linked (employee : String) (thirdParty : String) (employment : String)
    (occupationBasedOnThisEmployment : Evidence) (thirdPartyConsent : Evidence) (severeHardship : Evidence)
  | unknown | disputed
  deriving Repr

def EmploymentHousing.allows (h : EmploymentHousing) (u : UsageReview) : Guard :=
  let r := u.request.key
  match h with
  | .noLink established => fact serviceSource "Ein in § 1568a Absatz 4 erfasstes Dienst- oder Arbeitsverhältnis ist ausdrücklich ausgeschlossen"
      established
  | .linked employee third job occupies consent necessity => .all [
    .check "Die Beschäftigung verbindet einen der Ehegatten mit einer von beiden verschiedenen Drittperson"
      (r.marriage.contains employee && !third.isEmpty && !r.marriage.contains third && !job.isEmpty),
    fact serviceSource "Die Ehegatten haben die konkrete Wohnung aufgrund genau dieses Dienst- oder Arbeitsverhältnisses inne"
      occupies,
    .any [fact serviceSource "Der Dritte ist mit der Begründung des konkret begehrten Mietverhältnisses einverstanden" consent,
      fact serviceSource "Die Mietvertragsbegründung ist notwendig, um eine rechtlich beurteilte schwere Härte zu vermeiden" necessity]]
  | .unknown => gap serviceSource "Dienst- oder Arbeitsverhältnis als Grundlage der Nutzung und seine rechtliche Wirkung"
  | .disputed => fact serviceSource "Beschäftigungsgrundlage der Wohnungsnutzung oder ihre Wirkung ist streitig" .disputed

structure NewLease where
  usage : UsageReview
  prospectiveLease : LeaseRef
  noCurrentLeaseForThisDwelling : Evidence := .unknown
  lessorEntitledToRentOut : Evidence := .unknown
  employment : EmploymentHousing
  timeBar : DeadlineFile := .unknown
  deriving Repr

def NewLease.claim (n : NewLease) : ClaimKey := ⟨n.usage.request.key,.establish n.prospectiveLease.landlord⟩

def NewLease.scope (n : NewLease) : Guard :=
  let a := n.usage.request
  .all [n.usage.qualified,
    .check "Das genau bezeichnete beabsichtigte Mietverhältnis betrifft dieselbe Ehewohnung und denselben übernehmenden Ehegatten"
      (n.prospectiveLease.thing == a.key.object && n.prospectiveLease.tenant == a.key.asks &&
        !n.prospectiveLease.landlord.isEmpty && !n.prospectiveLease.contract.isEmpty),
    fact formationSource "Ein Mietverhältnis über die bisherige Ehewohnung besteht zum maßgeblichen Zeitpunkt ausdrücklich nicht"
      n.noCurrentLeaseForThisDwelling,
    fact formationSource "Die bezeichnete Person ist für die konkrete Ehewohnung zur Vermietung berechtigt"
      n.lessorEntitledToRentOut]

def NewLease.formation (n : NewLease) (bySpouse : Bool) : Guard :=
  let r := n.usage.request
  .all [n.scope,.deny (n.timeBar.lapses r n.claim r.divorce.examinedAt),
    if bySpouse then n.employment.allows n.usage else .top]

def NewLease.lapses (n : NewLease) : Guard :=
  .all [n.scope,n.timeBar.lapses n.usage.request n.claim n.usage.request.divorce.examinedAt]

def NewLease.rules (n : NewLease) : List (Branch String) :=
  let name := n.prospectiveLease.contract
  let time := some n.usage.request.divorce.examinedAt
  [emit "divorce-employment-dwelling-new-lease-permitted-for-spouse" name
      "Eine Hürde aus einem Dienst- oder Arbeitsverhältnis für das Begründungsverlangen der Eheperson ist ausgeschlossen oder im konkreten Fall überwunden."
      [serviceSource] (.all [n.usage.scope serviceSource,n.employment.allows n.usage]) time,
   emit "divorce-spouse-may-demand-formation-of-new-local-tenancy" name
      "Die überlassungsberechtigte Eheperson kann Begründung eines Mietverhältnisses zu ortsüblichen Bedingungen verlangen."
      [formationSource,serviceSource,allotmentSource,titleSource,apartmentTitleSource,expiresSource] (n.formation true) time,
   emit "divorce-lessor-may-demand-formation-of-new-local-tenancy" name
      "Die zur Vermietung berechtigte Person kann Begründung eines Mietverhältnisses zu ortsüblichen Bedingungen verlangen."
      [formationSource,allotmentSource,titleSource,apartmentTitleSource,expiresSource] (n.formation false) time,
   emit "divorce-lease-formation-claim-expires-without-pendency" name
      "Der noch geltend gemachte Anspruch auf Begründung eines Mietverhältnisses ist aufgrund der konkret geprüften Jahresfrist erloschen."
      [expiresSource] n.lapses n.timeBar.expiryTime]

structure RequestedFixedPeriod where
  lease : LeaseRef
  proposedEnd : Tick
  appropriateLengthForTheSpecificCircumstances : Evidence := .unknown
  purpose : Option ResidentialFixedTerm.Purpose := none
  specificReasonWillBeDisclosedInWritingOnFormation : Evidence := .unknown
  indefiniteLeaseIsInequitableAfterLandlordsJustifiedInterestsConsidered : Evidence := .unknown
  deriving Repr

def RequestedFixedPeriod.under575 (f : RequestedFixedPeriod) (n : NewLease) : Guard :=
  match f.purpose with
  | some p => .all [p.eligible n.prospectiveLease,
    fact ResidentialFixedTerm.formationSource "Die konkrete schriftliche Mitteilung des gesetzlich anerkannten Grundes bei Vertragsschluss ist gewährleistet"
      f.specificReasonWillBeDisclosedInWritingOnFormation]
  | none => gap ResidentialFixedTerm.formationSource "Konkreter Befristungsgrund nach § 575 Absatz 1 und vorgesehene schriftliche Mitteilung"

def RequestedFixedPeriod.allowed (f : RequestedFixedPeriod) (n : NewLease) : Guard :=
  if f.lease != n.prospectiveLease then gap fixedSource "Befristungsverlangen und Grund beziehen sich auf denselben beabsichtigten Mietvertrag"
  else .all [n.formation false,
    .check "Der geprüfte Befristungstermin liegt nach dem Bewertungszeitpunkt" (n.usage.request.divorce.examinedAt < f.proposedEnd),
    fact fixedSource "Die begehrte Dauer der Befristung ist für den konkreten Fall angemessen"
      f.appropriateLengthForTheSpecificCircumstances,
    .any [f.under575 n,
      fact fixedSource "Die Begründung eines unbefristeten Mietverhältnisses wäre nach Würdigung der berechtigten Vermieterinteressen unbillig"
        f.indefiniteLeaseIsInequitableAfterLandlordsJustifiedInterestsConsidered]]

def RequestedFixedPeriod.rule (f : RequestedFixedPeriod) (n : NewLease) : Branch String :=
  emit "divorce-lessor-may-demand-appropriate-fixed-period" f.lease.contract
    s!"Der Vermieter darf eine angemessene Befristung bis zur bestimmten Marke {f.proposedEnd} verlangen."
    ([fixedSource,ResidentialFixedTerm.formationSource,formationSource] ++
      (f.purpose.map (·.category)).toList) (f.allowed n) (some n.usage.request.divorce.examinedAt)

inductive RentAssessment where
  | reasonable (amountCents : Nat) (legallyAppropriateHere : Evidence)
  | inDoubt (comparableAmountCents : Nat) (doubtLegallyEstablished : Evidence)
    (localReferenceRentProvedForThisDwellingAndTime : Evidence)
  | amountUnknown | disputed
  deriving Repr

structure UnsettledRent where
  lease : LeaseRef
  assessedAt : Tick
  noAgreementOnAmount : Evidence := .unknown
  amount : RentAssessment := .amountUnknown
  deriving Repr

def UnsettledRent.demand (p : UnsettledRent) (n : NewLease) : Guard :=
  if p.lease != n.prospectiveLease || p.assessedAt != n.usage.request.divorce.examinedAt then
    gap rentSource "Der Mietstreit betrifft dieselbe neu zu begründende Miete für Wohnung, Vertragsparteien und Bewertungszeit"
  else .all [n.formation false,
    fact rentSource "Vermieter und betroffener Ehegatte haben sich über die Höhe der Miete ausdrücklich nicht geeinigt"
      p.noAgreementOnAmount]

def UnsettledRent.quantified (p : UnsettledRent) (n : NewLease) : Guard := .all [p.demand n,
  match p.amount with
  | .reasonable _ approved => fact rentSource "Der konkrete Mietbetrag ist für diese Wohnung rechtlich als angemessen beurteilt" approved
  | .inDoubt _ doubts comparable => .all [
    fact marketSource "Der rechtlich maßgebliche Zweifel an einer anderen angemessenen Höhe liegt konkret vor" doubts,
    fact marketSource "Die zugrunde gelegte ortsübliche Vergleichsmiete ist an Wohnung und Bewertungszeit gebunden" comparable]
  | .amountUnknown => gap rentSource "Rechtlich angemessene Höhe der Miete ist für diese Wohnung beziffert"
  | .disputed => fact rentSource "Die rechtlich angemessene Miethöhe ist streitig" .disputed]

def UnsettledRent.rules (p : UnsettledRent) (n : NewLease) : List (Branch String) :=
  let name := p.lease.contract
  let time := some p.assessedAt
  let amount := match p.amount with
    | .reasonable value _ => s!"Die konkret geprüfte angemessene Miete beträgt {value} Cent."
    | .inDoubt value _ _ => s!"Im konkreten Zweifel gilt die ortsübliche Vergleichsmiete von {value} Cent."
    | _ => "Die angemessene Miethöhe ist für die konkrete Wohnung beziffert."
  [emit "divorce-lessor-reasonable-rent-without-agreement" name
      "Mangels Mieteinigung kann der Vermieter eine angemessene Miete verlangen."
      [rentSource,formationSource] (p.demand n) time,
   emit "divorce-lessor-reasonable-rent-amount" name amount [rentSource,marketSource,formationSource] (p.quantified n) time]

end GermanLegalLean.BGB.DivorceDwelling
