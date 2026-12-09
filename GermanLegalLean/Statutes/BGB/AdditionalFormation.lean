import GermanLegalLean.Statutes.BGB.Package
import GermanLegalLean.Statutes.BGB.Form

namespace GermanLegalLean.BGB.AdditionalFormation

private def bailiffId := "bgb.132.1.1.bailiff-service"
private def civilProcedureId := "bgb.132.1.2.service-procedure"
private def publicServiceId := "bgb.132.2.1.public-service"
private def publicVenueId := "bgb.132.2.2.public-venue"
private def actualWillId := "bgb.133.1.actual-intention"
private def waiverId := "bgb.151.1.acceptance-without-notice"
private def expiryId := "bgb.151.2.offer-expiry-by-intent"
private def sequentialFormId := "bgb.128.1.sequential-notarial-records"
private def separateNotarialId := "bgb.152.1.separate-notarial-contract"
private def notarialExpiryId := "bgb.152.2.offer-expiry-reference"
private def proposerChangeId := "bgb.153.1.proposer-death-or-incapacity"
private def unresolvedAgreementId := "bgb.154.1.1.open-dissent"
private def partialAgreementId := "bgb.154.1.2.partial-agreement"
private def promisedRecordingId := "bgb.154.2.1.promised-recording"
private def hiddenGapId := "bgb.155.1.hidden-dissent"
private def awardId := "bgb.156.1.award"
private def bidExpiryId := "bgb.156.2.bid-expiry"
private def contractReadingId := "bgb.157.1.good-faith-and-usage"

structure Context where
  id : String
  description : String
  subject : String
  asOf : Tick
  applicableText : Evidence := .unknown
  deriving Repr

def Context.guard (c : Context) : Guard := .all [
  .fact "Ausgewertete BGB-Fassung ist auf diesen Sachverhalt anwendbar" c.applicableText,
  .check "Erklärungs-, Vertrags- oder Gebotsgegenstand ist bezeichnet" (!c.subject.isEmpty)]

def Context.branch (c : Context) (id : String) (refs : List String) (outcome : String)
    (guard : Guard) (eventAt : Option Tick := none) : Branch String :=
  ⟨id, refs, c.subject, outcome, .all [c.guard, guard], eventAt⟩

def Context.toPackageCase (c : Context) (findings : List (Branch String))
    (issues : List String := []) : PackageCase :=
  let premises := (findings.flatMap fun b => b.guard.premises).eraseDups
  let issues := issues ++ if premises.any (fun p => p.evidence == .disputed) then
    ["Mindestens ein Merkmal ist widersprüchlich belegt."] else []
  ⟨c.id, c.description, findings, some c.asOf, premises, issues⟩

private def atBy (label : String) (time : Option Tick) (asOf : Tick) (refs : List String) : Guard :=
  match time with
  | none => .fact (label ++ " zeitlich festgestellt") .unknown refs
  | some t => .check s!"{label} bei t={t} bis zum Bezugspunkt t={asOf}" (t ≤ asOf)

private def openIfIncomplete (label : String) (closed : Evidence) (refs : List String) : Guard :=
  .all [.deny (.fact (label ++ " vollständig erfasst") closed refs), .fact label .unknown refs]

namespace Service

inductive PublicGround where
  | unknownIdentity | unknownWhereabouts
  deriving BEq, DecidableEq, Repr

def PublicGround.key : PublicGround → String
  | .unknownIdentity => "identity"
  | .unknownWhereabouts => "whereabouts"

def PublicGround.label : PublicGround → String
  | .unknownIdentity => "unbekannte Person des Erklärungsempfängers"
  | .unknownWhereabouts => "unbekannter Aufenthalt des Erklärungsempfängers"

inductive LocationBasis where
  | domicile | stay
  deriving BEq, DecidableEq, Repr

def LocationBasis.key : LocationBasis → String
  | .domicile => "domicile"
  | .stay => "stay"

structure Locations where
  domesticDomicile : Evidence := .unknown
  domicileDistrict : Option String := none
  stayDistrict : Option String := none
  deriving Repr

structure Court where
  id : String
  district : Option String := none
  isAmtsgericht : Evidence := .unknown
  deriving Repr

structure Bailiff where
  mediatedByBailiff : Evidence := .unknown
  doneUnderZPO : Evidence := .unknown
  serviceTime : Option Tick := none
  deriving Repr

structure PublicProcedure where
  court : Option Court := none
  chosenGroundLegallySettled : Evidence := .unknown
  approvalGranted : Evidence := .unknown
  approvalTime : Option Tick := none
  doneUnderZPO : Evidence := .unknown
  serviceTime : Option Tick := none
  deriving Repr

structure Facts where
  context : Context
  forExaminedDeclaration : Evidence := .unknown
  recipientIdentityUnknown : Evidence := .unknown
  identityIgnoranceNegligent : Evidence := .unknown
  recipientWhereaboutsUnknown : Evidence := .unknown
  declarantPlaces : Locations := {}
  lastRecipientPlaces : Locations := {}
  bailiff : Bailiff := {}
  publicProcedure : PublicProcedure := {}
  deriving Repr

def Facts.declaration (f : Facts) : Guard :=
  .fact "Zustellungsversuch ist der bezeichneten, gegenüber einem anderen abzugebenden Erklärung zugeordnet"
    f.forExaminedDeclaration [bailiffId, publicServiceId]

def Facts.ground (f : Facts) : PublicGround → Guard
  | .unknownIdentity => .all [
    .fact "Person des vorgesehenen Erklärungsempfängers unbekannt" f.recipientIdentityUnknown [publicServiceId],
    .deny (.fact "Unkenntnis der Person beruht auf Fahrlässigkeit" f.identityIgnoranceNegligent [publicServiceId])]
  | .unknownWhereabouts =>
    .fact "Aufenthalt des Erklärungsempfängers unbekannt" f.recipientWhereaboutsUnknown [publicServiceId]

def Facts.locations (f : Facts) : PublicGround → Locations
  | .unknownIdentity => f.declarantPlaces
  | .unknownWhereabouts => f.lastRecipientPlaces

def Facts.venueDistrict (f : Facts) (reason : PublicGround) (basis : LocationBasis) : Option String :=
  match basis with
  | .domicile => (f.locations reason).domicileDistrict
  | .stay => (f.locations reason).stayDistrict

def Facts.venueCondition (f : Facts) (reason : PublicGround) (basis : LocationBasis) : Guard :=
  let subject := match reason with
    | .unknownIdentity => "Erklärender"
    | .unknownWhereabouts => "Empfänger zum letzten maßgeblichen Ort"
  let domicile := Guard.fact s!"{subject}: inländischer Wohnsitz belegt"
    (f.locations reason).domesticDomicile [publicVenueId]
  .all [f.declaration, f.ground reason,
    (if basis == .domicile then domicile else .deny domicile),
    match f.venueDistrict reason basis with
    | some district => .check s!"{subject}: Amtsgerichtsbezirk {district} bestimmt" (!district.isEmpty)
    | none => .fact s!"{subject}: Amtsgerichtsbezirk bestimmt" .unknown [publicVenueId]]

def Facts.bailiffRules (f : Facts) : List (Branch String) :=
  let p := f.bailiff
  let mediated := Guard.fact "Vermittlung durch Gerichtsvollzieher" p.mediatedByBailiff [bailiffId]
  [f.context.branch "bailiff-procedure" [civilProcedureId]
    "Die gerichtsvollzieherliche Zustellung richtet sich nach der Zivilprozessordnung."
    (.all [f.declaration, mediated]),
   f.context.branch "bailiff-deemed-receipt" [bailiffId, civilProcedureId]
    "Die gerichtsvollzieherlich zugestellte Erklärung gilt ab Zustellzeitpunkt als zugegangen."
    (.all [f.declaration, mediated, .fact "Zustellung nach ZPO wirksam bewirkt" p.doneUnderZPO [civilProcedureId],
      atBy "Rechtlich bewirkte Gerichtsvollzieherzustellung" p.serviceTime f.context.asOf [civilProcedureId]])
    p.serviceTime]

def Facts.publicEligibility (f : Facts) (reason : PublicGround) : Branch String :=
  f.context.branch s!"public-allowed-{reason.key}" [publicServiceId]
    s!"Öffentliche Zustellung nach ZPO kommt wegen {reason.label} in Betracht."
    (.all [f.declaration, f.ground reason])

def Facts.publicCourt (f : Facts) (reason : PublicGround) (basis : LocationBasis) : Branch String :=
  let district := (f.venueDistrict reason basis).getD "offen"
  f.context.branch s!"public-venue-{reason.key}-{basis.key}" [publicServiceId, publicVenueId]
    s!"Amtsgericht des Bezirks {district} als Zuständigkeitskandidat wegen {reason.label}."
    (f.venueCondition reason basis)

def Facts.courtMatches (f : Facts) (district : Option String) : Guard :=
  match f.publicProcedure.court with
  | none => .fact "Bewilligendes Gericht bezeichnet" .unknown [publicVenueId]
  | some court => .all [
    .fact s!"Gericht {court.id} ist Amtsgericht" court.isAmtsgericht [publicVenueId],
    match court.district, district with
    | some actual, some expected =>
      .check s!"Bezirk des Amtsgerichts {court.id}: {actual}, maßgeblicher Bezirk: {expected}"
        (!court.id.isEmpty && actual == expected)
    | _, _ => .fact s!"Bezirk des Amtsgerichts {court.id} und maßgeblicher Bezirk stimmen überein"
        .unknown [publicVenueId]]

def Facts.publicAccess (f : Facts) (reason : PublicGround) (basis : LocationBasis) : Branch String :=
  let p := f.publicProcedure
  let refs := [publicServiceId, publicVenueId]
  let sequence := match p.approvalTime, p.serviceTime with
    | some approved, some served => .check s!"Bewilligung t={approved} vor oder bei Zustellwirkung t={served}"
        (approved ≤ served)
    | _, _ => .fact "Bewilligung vor oder bei Zustellwirkung zeitlich belegt" .unknown refs
  f.context.branch s!"public-deemed-receipt-{reason.key}-{basis.key}" refs
    "Die öffentliche Zustellung trägt die Zugangsfiktion zum rechtlich bestimmten Zustellzeitpunkt."
    (.all [f.venueCondition reason basis, f.courtMatches (f.venueDistrict reason basis),
      .fact "Maßgeblicher Zuständigkeitsgrund dieser Bewilligung rechtlich geklärt" p.chosenGroundLegallySettled refs,
      .fact "Öffentliche Zustellung für die bezeichnete Erklärung bewilligt" p.approvalGranted refs,
      sequence, .fact "Öffentliche Zustellung nach ZPO wirksam bewirkt" p.doneUnderZPO refs,
      atBy "Rechtlich bewirkte öffentliche Zustellung" p.serviceTime f.context.asOf refs]) p.serviceTime

def Facts.publicCourts (f : Facts) : List (Branch String) :=
  [.unknownIdentity, .unknownWhereabouts].flatMap fun reason =>
    [.domicile, .stay].map (f.publicCourt reason)

def Facts.findings (f : Facts) : List (Branch String) :=
  f.bailiffRules ++ [.unknownIdentity, .unknownWhereabouts].map f.publicEligibility ++ f.publicCourts ++
  [.unknownIdentity, .unknownWhereabouts].flatMap fun reason => [.domicile, .stay].map (f.publicAccess reason)

def Facts.toPackageCase (f : Facts) : PackageCase :=
  let candidates := (f.publicCourts.filter Branch.supported).length
  f.context.toPackageCase f.findings (if 1 < candidates then
    ["Mehrere Zuständigkeitsgründe sind gestützt. Der maßgebliche Grund der konkreten Bewilligung ist gesondert festzustellen."]
    else [])

end Service

namespace Interpretation

inductive Target where
  | declaration | contract
  deriving BEq, DecidableEq, Repr

/-- Die juristische und tatsächliche Würdigung ist pro Bedeutungsalternative
    eine eigenständige Prämisse. Keine Textanalyse wertet Wörter automatisch. -/
structure Reading where
  id : String
  meaning : String
  literalTextSupports : Evidence := .unknown
  contextSupportsActualWill : Evidence := .unknown
  alignsWithGoodFaith : Evidence := .unknown
  relevantUsageConsidered : Evidence := .unknown
  explanation : String
  deriving Repr

structure Facts where
  context : Context
  target : Target
  readings : List Reading
  deriving Repr

def Facts.standard (f : Facts) : Branch String :=
  match f.target with
  | .declaration => f.context.branch "actual-will-standard" [actualWillId]
    "Bei Auslegung der Willenserklärung ist der wirkliche Wille zu erforschen. Der buchstäbliche Sinn allein trägt die Auslegung nicht."
    .top
  | .contract => f.context.branch "contract-standard" [contractReadingId]
    "Vertragsauslegung folgt Treu und Glauben unter Berücksichtigung der Verkehrssitte."
    .top

def Facts.candidate (f : Facts) (reading : Reading) : Branch String :=
  let identified := Guard.check "Deutung und Grundlage der Würdigung bezeichnet"
    (!reading.id.isEmpty && !reading.meaning.isEmpty && !reading.explanation.isEmpty)
  match f.target with
  | .declaration => f.context.branch ("reading-" ++ reading.id) [actualWillId]
      s!"Gestützte Würdigung des wirklichen Willens: {reading.meaning}"
      (.all [identified, .fact s!"Umstände belegen diese Deutung des wirklichen Willens ({reading.explanation})"
        reading.contextSupportsActualWill [actualWillId]])
  | .contract => f.context.branch ("reading-" ++ reading.id) [contractReadingId]
      s!"Unter den angegebenen Auslegungsprämissen gestützte Vertragsdeutung: {reading.meaning}"
      (.all [identified, .fact s!"Festgestellte Verkehrssitte oder ihr Fehlen berücksichtigt ({reading.explanation})"
        reading.relevantUsageConsidered [contractReadingId],
        .fact s!"Deutung nach Treu und Glauben unter Berücksichtigung dieser Verkehrssitte tragfähig ({reading.explanation})"
          reading.alignsWithGoodFaith [contractReadingId]])

def Facts.toPackageCase (f : Facts) : PackageCase :=
  let candidates := f.readings.map f.candidate
  let result := f.context.toPackageCase (f.standard :: candidates) (if 1 < (candidates.filter Branch.supported).length then
    ["Mehrere Deutungen sind unter den Fallprämissen gestützt. Die Auswahl bleibt offen."] else [])
  { result with premises := result.premises ++ f.readings.map (fun r =>
      ⟨s!"Buchstäblicher Ausdruck stützt Deutung {r.id}", r.literalTextSupports, .casePremise, []⟩) }

end Interpretation

namespace Offer

inductive Mode where
  | withoutNotice | separateNotarial | regular
  deriving BEq, DecidableEq, Repr

structure Acceptance where
  time : Tick
  expressedByAction : Evidence := .unknown
  relatesToOffer : Evidence := .unknown
  otherwiseOperative : Evidence := .unknown
  deriving Repr

/-- Erste Marke, an der der Antrag nach dem rechtlich ermittelten Willen
    bei bis dahin ausbleibender Annahme nicht mehr besteht. -/
structure Expiry where
  firstExpired : Option Tick := none
  inferredFromOffer : Evidence := .unknown
  inferredFromCircumstances : Evidence := .unknown
  deriving Repr

structure NotarialSteps where
  bothPartiesPresent : Evidence := .unknown
  proposalRecorded : Evidence := .unknown
  proposalRecordedAt : Option Tick := none
  acceptanceRecorded : Evidence := .unknown
  acceptanceRecordedAt : Option Tick := none
  differentTimingSpecified : Evidence := .unknown
  deriving Repr

inductive ChangeKind where
  | death | incapacity
  deriving Repr

structure ProposerChange where
  time : Tick
  kind : ChangeKind
  occurred : Evidence := .unknown
  deriving Repr

structure Facts where
  context : Context
  mode : Mode
  offerId : String
  offerMadeAt : Tick
  operativeOfferAt : Tick
  operativeOffer : Evidence := .unknown
  otherObstaclesAbsent : Evidence := .unknown
  acceptance : Option Acceptance := none
  acceptanceHistoryClosed : Evidence := .unknown
  acceptanceNoticeWaived : Evidence := .unknown
  acceptanceNoticeNotExpected : Evidence := .unknown
  offerExpiry : Expiry := {}
  notarial : NotarialSteps := {}
  proposerChanges : List ProposerChange := []
  changeHistoryClosed : Evidence := .unknown
  contraryWillAtChange : Evidence := .unknown
  deriving Repr

def Facts.activeOffer (f : Facts) : Guard := .all [
  .check "Antrag konkret bezeichnet" (!f.offerId.isEmpty),
  .fact s!"Wirksamer Antrag {f.offerId} auf diesen Vertrag" f.operativeOffer,
  .check s!"Abgabe des Antrags bei t={f.offerMadeAt} vor oder bei Wirksamwerden t={f.operativeOfferAt}"
    (f.offerMadeAt ≤ f.operativeOfferAt),
  .check s!"Antrag bei t={f.operativeOfferAt} bis Bezugspunkt" (f.operativeOfferAt ≤ f.context.asOf)]

def Facts.waiver (f : Facts) : Guard :=
  .fact "Antragender verzichtet auf eine an ihn gerichtete Annahmeerklärung"
    f.acceptanceNoticeWaived [waiverId]

def Facts.usage (f : Facts) : Guard :=
  .fact "Gegenüber dem Antragenden erklärte Annahme ist nach der Verkehrssitte nicht zu erwarten"
    f.acceptanceNoticeNotExpected [waiverId]

def Facts.notarialSetting (f : Facts) : Guard := .all [
  .deny (.fact "Beide Teile sind bei der Beurkundung gleichzeitig anwesend"
    f.notarial.bothPartiesPresent [separateNotarialId]),
  .fact "Antrag für den getrennt beurkundeten Vertrag ist notariell beurkundet"
    f.notarial.proposalRecorded [separateNotarialId, sequentialFormId],
  atBy "Antragsbeurkundung" f.notarial.proposalRecordedAt f.operativeOfferAt [sequentialFormId]]

def Facts.expiryRefs (f : Facts) : List String :=
  if f.mode == .separateNotarial then [expiryId, notarialExpiryId] else [expiryId]

def Facts.expiryScope (f : Facts) : Guard := match f.mode with
  | .withoutNotice => .any [f.waiver, f.usage]
  | .separateNotarial => f.notarialSetting
  | .regular => .bottom

def Facts.expiryTest (f : Facts) (question : String) (test : Tick → Bool) : Guard :=
  let refs := f.expiryRefs
  .all [f.expiryScope,
    .any [.fact "Erlöschenszeit nach dem Willen aus dem Antrag ermittelt"
        f.offerExpiry.inferredFromOffer refs,
      .fact "Erlöschenszeit nach dem Willen aus den Umständen ermittelt"
        f.offerExpiry.inferredFromCircumstances refs],
    match f.offerExpiry.firstExpired with
    | none => .fact ("Erlöschenszeit bestimmt. " ++ question) .unknown refs
    | some expires => .check s!"Erlöschenszeit t={expires}. {question}"
        (f.operativeOfferAt ≤ expires && test expires)]

def Facts.acceptanceGuard (f : Facts) (a : Acceptance) : Guard := .all [
  .check s!"Annahmehandlung bei t={a.time} nach oder bei wirksamem Antrag und bis zum Bezugspunkt"
    (f.operativeOfferAt ≤ a.time ∧ a.time ≤ f.context.asOf),
  .fact "Annahme des bezeichneten Antrags in der erforderlichen Weise betätigt"
    a.expressedByAction [waiverId, separateNotarialId, proposerChangeId],
  .fact "Annahme stimmt mit dem bezeichneten Antrag überein"
    a.relatesToOffer [waiverId, separateNotarialId],
  .fact "Annahme erfüllt die sonstigen Voraussetzungen"
    a.otherwiseOperative]

def Facts.priorProposerChange (f : Facts) (time : Tick) : Guard :=
  .any (openIfIncomplete "Weitere Ereignisse beim Antragenden bis zur Annahme"
    f.changeHistoryClosed [proposerChangeId] :: f.proposerChanges.map fun change => .all [
      .check s!"Zustandswechsel bei t={change.time} vor der Annahme t={time}"
        (f.offerMadeAt < change.time ∧ change.time < time),
      .fact s!"Zustandswechsel des Antragenden bei t={change.time}: {reprStr change.kind}"
        change.occurred [proposerChangeId]])

def Facts.contraryWill (f : Facts) : Guard :=
  .fact "Anderer Wille des Antragenden für Tod oder Geschäftsunfähigkeit vor Annahme anzunehmen"
    f.contraryWillAtChange [proposerChangeId]

def Facts.changeObstacle (f : Facts) (time : Tick) : Guard :=
  .all [f.priorProposerChange time, f.contraryWill]

def Facts.notarialSequence (f : Facts) (acceptance : Acceptance) : Guard := .all [
  Form.sequentialNotarization {
    declarations := .bilateral {} {}
    recordedOffer := f.notarial.proposalRecorded
    offerRecordedAt := f.notarial.proposalRecordedAt
    recordedAcceptance := f.notarial.acceptanceRecorded
    acceptanceRecordedAt := f.notarial.acceptanceRecordedAt },
  match f.notarial.acceptanceRecordedAt with
  | some time => .check s!"Beurkundete Annahme ist die geprüfte Annahmehandlung bei t={time}"
      (acceptance.time == time)
  | none => .fact "Zeit der Beurkundung der geprüften Annahme bestimmt" .unknown [separateNotarialId]]

def Facts.differentNotarialTiming (f : Facts) : Guard :=
  .fact "Für die getrennte Beurkundung ist eine abweichende Entstehungsregel bestimmt"
    f.notarial.differentTimingSpecified [separateNotarialId]

def Facts.timelyAcceptance (f : Facts) (a : Acceptance) : Guard := .all [
  f.activeOffer, f.acceptanceGuard a,
  f.expiryTest s!"Annahme t={a.time} vor Erlöschen" (a.time < ·),
  .fact "Keine weiteren Hindernisse für die Annahme des ausgewählten Antrags feststellbar"
    f.otherObstaclesAbsent,
  .deny (f.changeObstacle a.time),
  match f.mode with
  | .withoutNotice => .top
  | .separateNotarial => .all [f.notarialSequence a, .deny f.differentNotarialTiming]
  | .regular => .bottom]

def Facts.formationRules (f : Facts) : List (Branch String) :=
  let time := f.acceptance.map (·.time)
  let timely := f.acceptance.elim
    (.fact "Einzelne einschlägige Annahmehandlung erfasst" .unknown [waiverId, separateNotarialId])
    f.timelyAcceptance
  match f.mode with
  | .withoutNotice => [
    f.context.branch "acceptance-with-waiver" [waiverId, expiryId, proposerChangeId]
      "Vertragsschluss durch die Annahmehandlung im geprüften Ausschnitt. Die Erklärung an den Antragenden ist wegen Verzichts entbehrlich."
      (.all [timely, f.waiver]) time,
    f.context.branch "acceptance-with-usage" [waiverId, expiryId, proposerChangeId]
      "Vertragsschluss durch die Annahmehandlung im geprüften Ausschnitt. Nach Verkehrssitte ist eine Erklärung an den Antragenden nicht zu erwarten."
      (.all [timely, f.usage]) time,
    f.context.branch "no-exemption-from-notice" [waiverId]
      "Die Voraussetzungen der Ausnahme von der gerichteten Annahmeerklärung nach § 151 Satz 1 fehlen."
      (.all [f.activeOffer, .deny f.waiver, .deny f.usage])]
  | .separateNotarial => [
    f.context.branch "formation-on-notarial-acceptance"
      [separateNotarialId, sequentialFormId, notarialExpiryId, expiryId, proposerChangeId]
      "Vertragsschluss durch getrennte notarielle Beurkundung zum Zeitpunkt der Beurkundung der Annahme im geprüften Ausschnitt."
      timely time,
    f.context.branch "notarial-different-timing" [separateNotarialId]
      "Die abweichende Bestimmung verdrängt die gesetzliche Vorschrift zum Zeitpunkt des Vertragsschlusses."
      (.all [f.activeOffer, f.notarialSetting,
        f.acceptance.elim (.fact "Beurkundete Annahme liegt vor" .unknown [separateNotarialId]) f.notarialSequence,
        f.differentNotarialTiming]) time]
  | .regular => []

def Facts.expiryRules (f : Facts) : List (Branch String) :=
  let refs := f.expiryRefs
  let time := f.offerExpiry.firstExpired
  let timely := f.acceptance.elim .bottom fun a =>
    if f.mode == .separateNotarial then .any [f.timelyAcceptance a, .all [f.differentNotarialTiming,
      .fact "Rechtzeitige Annahme gemäß der abweichenden Entstehungsregel" .unknown refs]]
    else f.timelyAcceptance a
  let remaining := Guard.deny (.any [timely, openIfIncomplete "Weitere rechtzeitige Annahmehandlungen"
    f.acceptanceHistoryClosed refs])
  [f.context.branch "expiry-if-no-acceptance" refs
    "Diese Marke bestimmt das Erlöschen des Antrags, wenn er bis dahin unangenommen bleibt."
    (.all [f.activeOffer, f.expiryTest "Auslegung des Zeitpunkts des Erlöschens" (fun _ => true)]) time,
   f.context.branch "offer-expired-by-intent" refs
    "Antrag zu der aus dem Willen ermittelten Zeit erloschen, weil keine rechtzeitige Annahme vorliegt."
    (.all [f.activeOffer, f.expiryTest "Erlöschenszeit bis zum Bezugspunkt" (· ≤ f.context.asOf), remaining]) time]

def Facts.changeRules (f : Facts) : List (Branch String) :=
  let time := f.acceptance.map (·.time)
  let prior := f.acceptance.elim
    (.fact "Vergleichbare Annahmehandlung zeitlich festgestellt" .unknown [proposerChangeId])
    (fun a => .all [f.acceptanceGuard a, f.priorProposerChange a.time])
  [f.context.branch "proposer-change-immaterial" [proposerChangeId]
    "Der vor der Annahme eingetretene Tod oder die Geschäftsunfähigkeit des Antragenden hindert den Vertragsschluss für sich nicht."
    (.all [f.activeOffer, prior, .deny f.contraryWill]) time,
   f.context.branch "contrary-intent-blocks-after-change" [proposerChangeId]
    "Der festgestellte andere Wille hindert nach dem Zustand des Antragenden den Vertragsschluss auf dieser Antragsspur."
    (.all [f.activeOffer, prior, f.contraryWill]) time]

def Facts.findings (f : Facts) : List (Branch String) :=
  f.formationRules ++ f.expiryRules ++ f.changeRules

def Facts.toPackageCase (f : Facts) : PackageCase := f.context.toPackageCase f.findings

end Offer

namespace Negotiation

structure Point where
  id : String
  agreementIntended : Evidence := .unknown
  actuallyAgreed : Evidence := .unknown
  gapRecognized : Evidence := .unknown
  wouldConcludeWithout : Evidence := .unknown
  deriving Repr

structure PartialAgreement where
  id : String := ""
  actuallyAgreed : Evidence := .unknown
  recorded : Evidence := .unknown
  independentBindingIntended : Evidence := .unknown
  deriving Repr

structure Recording where
  agreedForContract : Evidence := .unknown
  performed : Evidence := .unknown
  performedAt : Option Tick := none
  bindingBeforeIntended : Evidence := .unknown
  deriving Repr

structure Facts where
  context : Context
  point : Point
  partAgreement : PartialAgreement := {}
  recording : Recording := {}
  partiesRegardAsConcluded : Evidence := .unknown
  bindingDespiteGapIntended : Evidence := .unknown
  remainingTermsAgreed : Evidence := .unknown
  deriving Repr

def Facts.gap (f : Facts) : Guard := .all [
  .check "Untersuchter Einigungspunkt bezeichnet" (!f.point.id.isEmpty),
  .fact s!"Nach Erklärung mindestens einer Partei sollte über {f.point.id} eine Vereinbarung getroffen werden"
    f.point.agreementIntended [unresolvedAgreementId, hiddenGapId],
  .deny (.fact s!"Einigung über {f.point.id} erzielt" f.point.actuallyAgreed [unresolvedAgreementId, hiddenGapId])]

def Facts.openRecognized (f : Facts) : Guard :=
  .fact s!"Die fehlende Einigung über {f.point.id} ist im Verhandlungsstand erkennbar"
    f.point.gapRecognized [unresolvedAgreementId, hiddenGapId]

def Facts.openDissent (f : Facts) : Guard := .all [f.gap, f.openRecognized,
  .deny (.fact "Bindung trotz offenen Punkts gewollt" f.bindingDespiteGapIntended [unresolvedAgreementId])]

def Facts.openDissentRules (f : Facts) : List (Branch String) :=
  let part := f.partAgreement
  let noIndependentPart := Guard.all [f.openDissent,
    .check "Teilverständigung betrifft bezeichneten anderen Punkt"
      (!part.id.isEmpty && part.id != f.point.id),
    .fact s!"Verständigung über einzelnen Punkt {part.id}" part.actuallyAgreed [partialAgreementId],
    .deny (.fact "Eine selbständig bindende Teilvereinbarung ist gewollt"
      part.independentBindingIntended [partialAgreementId])]
  [f.context.branch "open-dissent-presumed-unconcluded" [unresolvedAgreementId]
    "Wegen des offenen Einigungspunkts gilt der Vertrag im Zweifel als noch nicht geschlossen."
    f.openDissent,
   f.context.branch "partial-understanding-unbound" [unresolvedAgreementId, partialAgreementId]
    s!"Die Teilverständigung über {part.id} bindet im Modell des offenen Dissenses für sich nicht."
    noIndependentPart,
   f.context.branch "written-partial-understanding-unbound" [unresolvedAgreementId, partialAgreementId]
    s!"Die Teilverständigung über {part.id} bindet auch bei der festgestellten Aufzeichnung für sich nicht."
    (.all [noIndependentPart,
      .fact "Teilverständigung aufgezeichnet" part.recorded [partialAgreementId]])]

def Facts.recordingRules (f : Facts) : List (Branch String) :=
  let record := f.recording
  let agreed := Guard.fact "Beurkundung des beabsichtigten Vertrags verabredet"
    record.agreedForContract [promisedRecordingId]
  let completed := Guard.all [.fact "Verabredete Beurkundung erfolgt" record.performed [promisedRecordingId],
    atBy "Verabredete Beurkundung" record.performedAt f.context.asOf [promisedRecordingId]]
  [f.context.branch "promised-recording-outstanding" [promisedRecordingId]
    "Vor der verabredeten Beurkundung ist der Vertrag im Zweifel noch nicht geschlossen."
    (.all [agreed, .deny completed,
      .deny (.fact "Bindung bereits vor verabredeter Beurkundung gewollt"
        record.bindingBeforeIntended [promisedRecordingId])]) (some f.context.asOf),
   f.context.branch "promised-recording-completed" [promisedRecordingId]
    "Die verabredete Beurkundung ist erfolgt. Die zeitweilige Vermutung nach § 154 Abs. 2 greift insoweit nicht mehr."
    (.all [agreed, completed]) record.performedAt]

def Facts.hiddenDissent (f : Facts) : Guard := .all [f.gap, .deny f.openRecognized,
  .fact "Beide Parteien sehen den Vertrag als geschlossen an" f.partiesRegardAsConcluded [hiddenGapId],
  .fact "Weitere tatsächlich vereinbarte Bestimmungen liegen vor" f.remainingTermsAgreed [hiddenGapId]]

def Facts.hiddenDissentRules (f : Facts) : List (Branch String) :=
  let counterfactual := Guard.fact s!"Anzunehmen, dass der Vertrag auch ohne Bestimmung über {f.point.id} geschlossen worden wäre"
    f.point.wouldConcludeWithout [hiddenGapId]
  [f.context.branch "hidden-dissent-agreed-terms-apply" [hiddenGapId]
    "Beim untersuchten verdeckten Dissens gilt das im Übrigen Vereinbarte."
    (.all [f.hiddenDissent, counterfactual]),
   f.context.branch "hidden-dissent-no-retention" [hiddenGapId]
    "Der festgestellte Gegenbefund zur hypothetischen Einigung schließt die Erhaltung nach § 155 aus."
    (.all [f.hiddenDissent, .deny counterfactual])]

def Facts.findings (f : Facts) : List (Branch String) :=
  f.openDissentRules ++ f.recordingRules ++ f.hiddenDissentRules

def Facts.toPackageCase (f : Facts) : PackageCase := f.context.toPackageCase f.findings

end Negotiation

namespace Auction

inductive EventKind where
  | award | higherBid | closedWithoutAward
  deriving BEq, DecidableEq, Repr

def EventKind.label : EventKind → String
  | .award => "Zuschlag zu diesem Gebot"
  | .higherBid => "rechtlich maßgebliches Übergebot"
  | .closedWithoutAward => "Schließen der Versteigerung ohne Zuschlag"

structure Event where
  time : Tick
  legallyOperative : Evidence := .unknown
  deriving Repr

structure Facts where
  context : Context
  auctionId : String
  auctionInScope : Evidence := .unknown
  operativeBid : Evidence := .unknown
  bidAt : Tick
  award : Option Event := none
  higherBid : Option Event := none
  closing : Option Event := none
  historyClosed : Evidence := .unknown
  deriving Repr

def Facts.event (f : Facts) : EventKind → Option Event
  | .award => f.award
  | .higherBid => f.higherBid
  | .closedWithoutAward => f.closing

def Facts.applicableAuction (f : Facts) : Guard := .all [
  .check "Versteigerung konkret bezeichnet" (!f.auctionId.isEmpty),
  .fact "Vorgang ist als Versteigerung im Sinne von § 156 eingeordnet" f.auctionInScope [awardId, bidExpiryId]]

def Facts.currentBid (f : Facts) : Guard := .all [f.applicableAuction,
  .check s!"Untersuchtes Gebot bei t={f.bidAt} bis zum Bezugspunkt" (f.bidAt ≤ f.context.asOf),
  .fact s!"Gebot ist dieser Versteigerung {f.auctionId} zugeordnet und im Übrigen wirksam"
    f.operativeBid [awardId, bidExpiryId]]

def Facts.eventBy (f : Facts) (kind : EventKind) (limit : Tick) : Guard :=
  let refs := match kind with
    | .award => [awardId]
    | _ => [bidExpiryId]
  match f.event kind with
  | none => openIfIncomplete kind.label f.historyClosed refs
  | some e => .all [
    .check s!"{kind.label} bei t={e.time} ab Gebot und bis Auswertungshorizont t={limit}"
      (f.bidAt ≤ e.time ∧ e.time ≤ limit ∧ e.time ≤ f.context.asOf),
    .fact s!"{kind.label} für diese Versteigerung und dieses Gebot festgelegt"
      e.legallyOperative refs]

def Facts.excluding (f : Facts) (kind : EventKind) (time : Tick) : Guard :=
  let others := [.award, .higherBid, .closedWithoutAward].filter (· != kind)
  .all (others.map fun other =>
    let beforeOrAt := f.eventBy other time
    let earlier := match f.event other with
      | some e =>
        if e.time == time then .all [beforeOrAt,
          .fact "Reihenfolge der konkurrierenden Auktionsereignisse bei gleicher Zeitmarke" .unknown [awardId, bidExpiryId]]
        else beforeOrAt
      | none => beforeOrAt
    .deny earlier)

def Facts.eventRule (f : Facts) (kind : EventKind) : Branch String :=
  let (id, refs, effect) := match kind with
    | .award => ("auction-contract-on-award", [awardId, bidExpiryId],
      "Der Vertrag kommt durch den Zuschlag für dieses bis dahin fortbestehende Gebot zustande.")
    | .higherBid => ("bid-expired-on-overbid", [bidExpiryId, awardId], "Das Gebot erlischt durch das Übergebot.")
    | .closedWithoutAward => ("bid-expired-on-closing", [bidExpiryId, awardId],
      "Das Gebot erlischt durch Schließen der Versteigerung ohne Zuschlag.")
  let conditions := match f.event kind with
    | none => f.eventBy kind f.context.asOf
    | some event => .all [f.eventBy kind f.context.asOf, f.excluding kind event.time]
  f.context.branch id refs effect (.all [f.currentBid, conditions]) ((f.event kind).map (·.time))

def Facts.findings (f : Facts) : List (Branch String) :=
  let award := f.eventRule .award
  [f.context.branch "award-required" [awardId]
      "Bei dieser Versteigerung setzt der Vertragsschluss den Zuschlag voraus." f.applicableAuction,
   award, f.eventRule .higherBid, f.eventRule .closedWithoutAward]

def Facts.toPackageCase (f : Facts) : PackageCase :=
  let events := [f.award, f.higherBid, f.closing].filterMap id
  let equalTimes := (events.map (·.time)).eraseDups.length < events.length
  f.context.toPackageCase f.findings (if equalTimes then
    ["Bei gleichzeitigen konkurrierenden Auktionsereignissen bleibt der maßgebliche Ablauf offen."] else [])

end Auction

namespace Examples

private def ctx (id description subject : String) : Context := ⟨id, description, subject, 10, .yes⟩

private def serviceContext (id description : String) : Context := ctx id description "Erklärung E"

private def serviceBase : Service.Facts := {
  context := serviceContext "X132-bailiff" "Der Gerichtsvollzieher vermittelt die nach ZPO wirksam bewirkte Zustellung bei t=4."
  forExaminedDeclaration := .yes
  recipientIdentityUnknown := .no
  identityIgnoranceNegligent := .no
  recipientWhereaboutsUnknown := .no
  bailiff := ⟨.yes, .yes, some 4⟩ }

private def bailiffFailure : Service.Facts := { serviceBase with
  context := serviceContext "X132-bailiff-failed" "Bei eingeschaltetem Gerichtsvollzieher ist die ZPO-Zustellung ausdrücklich nicht bewirkt."
  bailiff := ⟨.yes, .no, none⟩ }

private def bailiffOpen : Service.Facts := { serviceBase with
  context := serviceContext "X132-bailiff-open" "Der Gerichtsvollzieher ist eingeschaltet. Rechtswirksame Zustellung und Zeitpunkt sind offen."
  bailiff := ⟨.yes, .unknown, none⟩ }

private def serviceByCourt (district : String) : Service.PublicProcedure := {
  court := some ⟨"AG " ++ district, some district, .yes⟩
  chosenGroundLegallySettled := .yes
  approvalGranted := .yes
  approvalTime := some 3
  doneUnderZPO := .yes
  serviceTime := some 7 }

private def publicIdentity : Service.Facts := { serviceBase with
  context := serviceContext "X132-identity-domicile" "Nicht fahrlässige Unkenntnis der Empfängerperson. Der Erklärende wohnt im Bezirk M."
  recipientIdentityUnknown := .yes
  declarantPlaces := ⟨.yes, some "M", some "N"⟩
  publicProcedure := serviceByCourt "M"
  bailiff := ⟨.no, .no, none⟩ }

private def publicIdentityStay : Service.Facts := { publicIdentity with
  context := serviceContext "X132-identity-stay" "Der Erklärende ohne inländischen Wohnsitz hält sich im Bezirk N auf."
  declarantPlaces := ⟨.no, none, some "N"⟩
  publicProcedure := serviceByCourt "N" }

private def publicWhereabouts : Service.Facts := { publicIdentity with
  context := serviceContext "X132-location-domicile" "Aufenthalt des bekannten Empfängers unbekannt, letzter inländischer Wohnsitz im Bezirk R."
  recipientIdentityUnknown := .no
  recipientWhereaboutsUnknown := .yes
  lastRecipientPlaces := ⟨.yes, some "R", some "S"⟩
  publicProcedure := serviceByCourt "R" }

private def publicWhereaboutsStay : Service.Facts := { publicWhereabouts with
  context := serviceContext "X132-location-stay" "Kein maßgeblicher inländischer Wohnsitz des Empfängers. Letzter Aufenthalt im Bezirk S."
  lastRecipientPlaces := ⟨.no, none, some "S"⟩
  publicProcedure := serviceByCourt "S" }

private def publicNegligent : Service.Facts := { publicIdentity with
  context := serviceContext "X132-negligence" "Empfängerperson ist dem Erklärenden nur aus Fahrlässigkeit unbekannt."
  identityIgnoranceNegligent := .yes }

private def publicDomicileOpen : Service.Facts := { publicIdentityStay with
  context := serviceContext "X132-domicile-open" "Ein Aufenthalt im Bezirk N ist festgestellt. Ein inländischer Wohnsitz ist weder belegt noch ausgeschlossen."
  declarantPlaces := ⟨.unknown, none, some "N"⟩ }

private def publicCourtMismatch : Service.Facts := { publicIdentity with
  context := serviceContext "X132-wrong-court" "Der Erklärende hat seinen inländischen Wohnsitz im Bezirk M. Bewilligt wurde im Bezirk N."
  publicProcedure := serviceByCourt "N" }

private def publicPendingApproval : Service.Facts := { publicIdentity with
  context := serviceContext "X132-pending-approval" "Zuständigkeitsgrund und Gericht stehen fest. Die Bewilligung ist offen."
  publicProcedure := { publicIdentity.publicProcedure with approvalGranted := .unknown } }

private def competingPublicCourts : Service.Facts := { publicIdentity with
  context := serviceContext "X132-two-grounds" "Beide Zustellgründe werden gesondert gestützt. Bezirke M und R und die maßgebliche Bewilligung sind getrennt zu prüfen."
  recipientWhereaboutsUnknown := .yes
  lastRecipientPlaces := ⟨.yes, some "R", none⟩
  publicProcedure := { (serviceByCourt "M") with chosenGroundLegallySettled := .unknown } }

private def serviceCases : List Service.Facts := [serviceBase, bailiffFailure, bailiffOpen, publicIdentity,
  publicIdentityStay, publicWhereabouts, publicWhereaboutsStay, publicNegligent, publicDomicileOpen,
  publicCourtMismatch, publicPendingApproval, competingPublicCourts]

private def intendedLimit : Interpretation.Reading := {
  id := "twenty"
  meaning := "20 Stück"
  literalTextSupports := .no
  contextSupportsActualWill := .yes
  explanation := "Erklärender wollte nach festgestellten vorausgegangenen Äußerungen nur den Umfang von 20 Stück erklären" }

private def literalLimit : Interpretation.Reading := {
  id := "two-hundred"
  meaning := "200 Stück"
  literalTextSupports := .yes
  contextSupportsActualWill := .no
  explanation := "Dieser Betrag steht im Text. Die festgestellten Kontextbelege widersprechen einem entsprechenden Willen" }

private def actualWill : Interpretation.Facts := {
  context := ctx "X133-actual" "Der Wortlaut nennt 200 Stück. Festgestellte Umstände belegen einen wirklichen Willen, 20 Stück zu erklären." "Erklärung E"
  target := .declaration
  readings := [intendedLimit, literalLimit] }

private def actualWillOpen : Interpretation.Facts := { actualWill with
  context := ctx "X133-open" "Der Text ist bekannt. Die tatsächliche Bedeutung der Umstände für den wirklichen Willen ist offen." "Erklärung E"
  readings := [{ intendedLimit with contextSupportsActualWill := .unknown },
    { literalLimit with contextSupportsActualWill := .unknown }] }

private def tradeReading : Interpretation.Reading := {
  id := "market-usage"
  meaning := "Übergabe am letzten Geschäftstag des Monats"
  literalTextSupports := .unknown
  alignsWithGoodFaith := .yes
  relevantUsageConsidered := .yes
  explanation := "Eine festgestellte Handelsübung und die Interessen der Beteiligten wurden gewürdigt" }

private def oppositeTradeReading : Interpretation.Reading := {
  id := "calendar"
  meaning := "Übergabe am kalendarisch letzten Tag des Monats"
  literalTextSupports := .yes
  alignsWithGoodFaith := .no
  relevantUsageConsidered := .yes
  explanation := "Die festgestellte Handelsübung und die Interessen sprechen nach der Fallwürdigung gegen dieses Verständnis" }

private def contractReading : Interpretation.Facts := {
  context := ctx "X157-usage" "Die Vertragspartner verwenden das mehrdeutige Wort Monatsende. Eine Handelsübung ist bei der Würdigung belegt und berücksichtigt." "Vertrag G"
  target := .contract
  readings := [tradeReading, oppositeTradeReading] }

private def contractReadingOpen : Interpretation.Facts := { contractReading with
  context := ctx "X157-open" "Der Befund zur maßgeblichen Verkehrssitte fehlt. Eine gestützte gesetzliche Auslegungsmethode bleibt sichtbar." "Vertrag G"
  readings := [{ tradeReading with relevantUsageConsidered := .unknown }] }

private def contractReadingAmbiguous : Interpretation.Facts := { contractReading with
  context := ctx "X157-two-readings" "In der synthetischen Fallwürdigung sprechen unterschiedliche berücksichtigte Umstände für beide konkret bezeichneten Deutungen." "Vertrag G"
  readings := [tradeReading,
    { oppositeTradeReading with
      alignsWithGoodFaith := .yes
      explanation := "Im Variantenfall wird zusätzlich eine abweichende Ortsübung berücksichtigungsfähig festgestellt" }] }

private def interpretationCases : List Interpretation.Facts := [actualWill, actualWillOpen,
  contractReading, contractReadingOpen, contractReadingAmbiguous]

private def offerContext (id description : String) : Context := ctx id description "Vertrag S"

private def act (time : Tick) : Offer.Acceptance := ⟨time, .yes, .yes, .yes⟩

private def waiverOffer : Offer.Facts := {
  context := offerContext "X151-waiver" "Der Antragende verzichtet auf eine an ihn gerichtete Annahmeerklärung. Der Empfänger betätigt die Annahme bei t=4."
  mode := .withoutNotice
  offerId := "Antrag S"
  offerMadeAt := 1
  operativeOfferAt := 2
  operativeOffer := .yes
  otherObstaclesAbsent := .yes
  acceptance := some (act 4)
  acceptanceHistoryClosed := .yes
  acceptanceNoticeWaived := .yes
  acceptanceNoticeNotExpected := .no
  offerExpiry := ⟨some 6, .yes, .no⟩
  changeHistoryClosed := .yes
  contraryWillAtChange := .no }

private def tradeOffer : Offer.Facts := { waiverOffer with
  context := offerContext "X151-usage" "Nach festgestellter Verkehrssitte ist eine gerichtete Erklärung nicht zu erwarten. Die tatsächliche Betätigung ist belegt."
  acceptanceNoticeWaived := .no
  acceptanceNoticeNotExpected := .yes }

private def noWaiverOffer : Offer.Facts := { waiverOffer with
  context := offerContext "X151-no-exemption" "Der Antragende hat nicht verzichtet. Eine Erklärung an ihn ist nach der Verkehrssitte zu erwarten."
  acceptanceNoticeWaived := .no }

private def openWaiverOffer : Offer.Facts := { noWaiverOffer with
  context := offerContext "X151-waiver-open" "Kein Beleg für einen Verzicht des Antragenden. Die Verkehrssitte begründet hier keine Ausnahme."
  acceptanceNoticeWaived := .unknown }

private def silenceOffer : Offer.Facts := { waiverOffer with
  context := offerContext "X151-silence" "Verzicht ist belegt. Eine Betätigung der Annahme hat ausdrücklich nicht stattgefunden."
  acceptance := some { (act 4) with expressedByAction := .no } }

private def circumstancesExpiry : Offer.Facts := { waiverOffer with
  context := offerContext "X151-circumstances-expiry" "Der Erlöschenszeitpunkt t=7 ist aus den Umständen entnommen. Der vollständige Verlauf enthält keine Annahme."
  acceptance := none
  offerExpiry := ⟨some 7, .no, .yes⟩ }

private def offerExpiryOpen : Offer.Facts := { waiverOffer with
  context := offerContext "X151-expiry-open" "Eine Annahmehandlung bei t=4 ist belegt. Der Wille zur zeitlichen Begrenzung ist noch nicht ermittelt."
  offerExpiry := {} }

private def acceptanceAtExpiry : Offer.Facts := { waiverOffer with
  context := offerContext "X151-acceptance-at-expiry" "Die Annahmehandlung fällt auf die erste Marke, an der der Antrag nach dem ermittelten Willen erloschen ist."
  acceptance := some (act 6) }

private def notarialOffer : Offer.Facts := { waiverOffer with
  context := offerContext "X152-sequential" "Die getrennt anwesenden Vertragsparteien lassen den Antrag bei t=1 und die Annahme bei t=4 beurkunden."
  mode := .separateNotarial
  acceptanceNoticeWaived := .no
  notarial := ⟨.no, .yes, some 1, .yes, some 4, .no⟩ }

private def notarialDifferent : Offer.Facts := { notarialOffer with
  context := offerContext "X152-different" "Die Parteien bestimmen einen abweichenden Entstehungszeitpunkt. Der weitere Verlauf dazu ist offen."
  notarial := { notarialOffer.notarial with differentTimingSpecified := .yes } }

private def notarialLate : Offer.Facts := { notarialOffer with
  context := offerContext "X152-expired" "Der nach dem Antragswillen bei t=6 erloschene Antrag soll erst bei t=7 notariell angenommen werden."
  acceptance := some (act 7)
  notarial := { notarialOffer.notarial with acceptanceRecordedAt := some 7 } }

private def notarialWrongSequence : Offer.Facts := { notarialOffer with
  context := offerContext "X152-sequence-failed" "Die bezeichnete Antragsurkunde folgt zeitlich auf die behauptete Annahmeurkunde."
  acceptance := some (act 1)
  notarial := { notarialOffer.notarial with proposalRecordedAt := some 2, acceptanceRecordedAt := some 1 } }

private def notarialOpen : Offer.Facts := { notarialOffer with
  context := offerContext "X152-notarial-open" "Reihenfolge der Urkunden ist erfasst. Ob die Annahme rechtlich beurkundet ist, bleibt offen."
  notarial := { notarialOffer.notarial with acceptanceRecorded := .unknown } }

private def proposerDeath : Offer.Facts := { waiverOffer with
  context := offerContext "X153-death" "Der Antragende stirbt bei t=3 vor Annahme. Ein entgegenstehender Wille ist ausdrücklich ausgeschlossen."
  proposerChanges := [⟨3, .death, .yes⟩] }

private def proposerIncapacity : Offer.Facts := { proposerDeath with
  context := offerContext "X153-incapacity" "Bei t=3 wird der Antragende vor Annahme geschäftsunfähig. Die Fallbelege schließen einen entgegenstehenden Willen aus."
  proposerChanges := [⟨3, .incapacity, .yes⟩] }

private def proposerDiedBeforeReceipt : Offer.Facts := { proposerDeath with
  context := offerContext "X153-death-before-receipt" "Tod nach Abgabe bei t=2. Der Zugang des wirksamen Antrags wird bei t=3 und die Annahme bei t=4 festgestellt."
  operativeOfferAt := 3
  proposerChanges := [⟨2, .death, .yes⟩] }

private def opposingProposer : Offer.Facts := { proposerDeath with
  context := offerContext "X153-contrary" "Der festgestellte Wille des Erklärenden steht dem Vertragsschluss für den Fall seines Todes vor Annahme entgegen."
  contraryWillAtChange := .yes }

private def proposerWillOpen : Offer.Facts := { proposerDeath with
  context := offerContext "X153-will-open" "Tod vor Annahme ist belegt. Der Wille des Antragenden für diesen Fall bleibt offen."
  contraryWillAtChange := .unknown }

private def proposerDiesAfterAcceptance : Offer.Facts := { opposingProposer with
  context := offerContext "X153-death-later" "Der Tod des Antragenden liegt bei t=5 nach der bei t=4 betätigten Annahme."
  proposerChanges := [⟨5, .death, .yes⟩] }

private def offerCases : List Offer.Facts := [waiverOffer, tradeOffer, noWaiverOffer, openWaiverOffer,
  silenceOffer, circumstancesExpiry, offerExpiryOpen, acceptanceAtExpiry, notarialOffer, notarialDifferent,
  notarialLate, notarialWrongSequence, notarialOpen, proposerDeath, proposerIncapacity, proposerDiedBeforeReceipt,
  opposingProposer, proposerWillOpen, proposerDiesAfterAcceptance]

private def negotiationContext (id description : String) : Context := ctx id description "Vertrag D"

private def openDissent : Negotiation.Facts := {
  context := negotiationContext "X154-open-dissent" "Mindestens eine Partei will den Übergabeort noch festlegen. Der festgehaltene Kaufpreis ist eine Teilverständigung im laufenden Gesamtverfahren."
  point := ⟨"Übergabeort", .yes, .no, .yes, .unknown⟩
  partAgreement := ⟨"Kaufpreis", .yes, .yes, .no⟩
  partiesRegardAsConcluded := .no
  bindingDespiteGapIntended := .no }

private def dissentBinding : Negotiation.Facts := { openDissent with
  context := negotiationContext "X154-binding-despite-gap" "Die Parteien wollen sich in der geprüften Falllage trotz des bekannten offenen Punkts bereits binden."
  bindingDespiteGapIntended := .yes }

private def dissentOpen : Negotiation.Facts := { openDissent with
  context := negotiationContext "X154-intent-open" "Die Parteien erkennen den offenen Übergabeort. Ein Bindungswille trotz dieser Lücke ist ungeklärt."
  bindingDespiteGapIntended := .unknown }

private def independentlyAgreedPart : Negotiation.Facts := { openDissent with
  context := negotiationContext "X154-independent-part" "Der gesondert bezeichnete Teil ist als eigenständig bindend gemeint. Der Gesamtvertrag bleibt in der geprüften Zweifelslage offen."
  partAgreement := { openDissent.partAgreement with independentBindingIntended := .yes } }

private def promisedRecording : Negotiation.Facts := { openDissent with
  context := negotiationContext "X154-recording-pending" "Die sachlichen Punkte sind vereinbart. Die verabredete Beurkundung ist noch nicht erfolgt."
  point := ⟨"Übergabeort", .yes, .yes, .no, .unknown⟩
  recording := ⟨.yes, .no, none, .no⟩ }

private def completedRecording : Negotiation.Facts := { promisedRecording with
  context := negotiationContext "X154-recording-done" "Die verabredete Beurkundung liegt beim Bewertungszeitpunkt bereits vor."
  recording := ⟨.yes, .yes, some 7, .no⟩ }

private def recordingOpen : Negotiation.Facts := { promisedRecording with
  context := negotiationContext "X154-recording-open" "Die Beurkundung ist verabredet. Ob sie erfolgt ist, lässt sich mangels Nachweis noch nicht beurteilen."
  recording := ⟨.yes, .unknown, none, .no⟩ }

private def bindingBeforeRecording : Negotiation.Facts := { promisedRecording with
  context := negotiationContext "X154-recording-binding" "Die Parteien wollen trotz ausstehender verabredeter Beurkundung bereits gebunden sein."
  recording := ⟨.yes, .no, none, .yes⟩ }

private def hiddenDissent : Negotiation.Facts := { openDissent with
  context := negotiationContext "X155-retention" "Beide halten den Vertrag für geschlossen und erkennen den Dissens über den Übergabeort nicht. Nach Fallwürdigung hätten sie ohne diesen Punkt abgeschlossen."
  point := ⟨"Übergabeort", .yes, .no, .no, .yes⟩
  partiesRegardAsConcluded := .yes
  remainingTermsAgreed := .yes }

private def hiddenDissentNoRest : Negotiation.Facts := { hiddenDissent with
  context := negotiationContext "X155-no-rest" "Verdeckter Dissens über den Übergabeort. Nach Fallwürdigung hätten die Parteien ohne Bestimmung dieses Punkts nicht abgeschlossen."
  point := { hiddenDissent.point with wouldConcludeWithout := .no } }

private def hiddenDissentOpen : Negotiation.Facts := { hiddenDissent with
  context := negotiationContext "X155-hypothesis-open" "Beide sehen den Vertrag als geschlossen an. Der hypothetische Abschlusswille ohne den streitigen Punkt ist unklar."
  point := { hiddenDissent.point with wouldConcludeWithout := .unknown } }

private def negotiationCases : List Negotiation.Facts := [openDissent, dissentBinding, dissentOpen,
  independentlyAgreedPart, promisedRecording, completedRecording, recordingOpen, bindingBeforeRecording,
  hiddenDissent, hiddenDissentNoRest, hiddenDissentOpen]

private def auctionContext (id description : String) : Context := ctx id description "Gebot B"

private def auctionAwarded : Auction.Facts := {
  context := auctionContext "X156-award" "Das ausgesuchte Gebot wird bei t=2 abgegeben. Rechtlich festgestellter Zuschlag bei t=4."
  auctionId := "Versteigerung V"
  auctionInScope := .yes
  operativeBid := .yes
  bidAt := 2
  award := some ⟨4, .yes⟩
  historyClosed := .yes }

private def bidSuperseded : Auction.Facts := { auctionAwarded with
  context := auctionContext "X156-overbid" "Belegtes Übergebot bei t=3. Der später für das ursprüngliche Gebot behauptete Zuschlag kommt bei t=4."
  higherBid := some ⟨3, .yes⟩ }

private def auctionClosedNoAward : Auction.Facts := { auctionAwarded with
  context := auctionContext "X156-closed-no-award" "Die Versteigerung wird bei t=4 ohne Zuschlag geschlossen."
  award := none
  closing := some ⟨4, .yes⟩ }

private def auctionPaused : Auction.Facts := { auctionAwarded with
  context := { (auctionContext "X156-before-award" "Der Zuschlag liegt in der erfassten Chronologie erst nach dem Bewertungszeitpunkt.") with asOf := 3 } }

private def auctionOpenEarlier : Auction.Facts := { bidSuperseded with
  context := auctionContext "X156-overbid-open" "Der spätere Zuschlag ist erfasst. Ob zuvor ein rechtlich maßgebliches Übergebot abgegeben wurde, bleibt offen."
  higherBid := some ⟨3, .unknown⟩ }

private def auctionSameTime : Auction.Facts := { auctionAwarded with
  context := auctionContext "X156-order-open" "Zuschlag und Übergebot sind auf dieselbe Zeitmarke datiert. Ihre entscheidende Reihenfolge ist offen."
  higherBid := some ⟨4, .yes⟩ }

private def auctionScopeOpen : Auction.Facts := { auctionAwarded with
  context := auctionContext "X156-scope-open" "Ob die konkrete Verkaufsplattform eine Versteigerung im Sinne des § 156 veranstaltet, ist offen."
  auctionInScope := .unknown }

private def auctionCases : List Auction.Facts := [auctionAwarded, bidSuperseded, auctionClosedNoAward,
  auctionPaused, auctionOpenEarlier, auctionSameTime, auctionScopeOpen]

def cases : List PackageCase := serviceCases.map Service.Facts.toPackageCase ++
  interpretationCases.map Interpretation.Facts.toPackageCase ++ offerCases.map Offer.Facts.toPackageCase ++
  negotiationCases.map Negotiation.Facts.toPackageCase ++ auctionCases.map Auction.Facts.toPackageCase

end Examples

private def supported (findings : List (Branch String)) (id : String) : Bool :=
  findings.any (fun b => b.id == id && b.guard.established)

private def refuted (findings : List (Branch String)) (id : String) : Bool :=
  findings.any (fun b => b.id == id && b.guard.established false)

private def unresolved (findings : List (Branch String)) (id : String) : Bool :=
  findings.any (fun b => b.id == id && !b.guard.established && !b.guard.established false)

open Examples in
theorem bailiffCasesChecked :
    supported serviceBase.findings "bailiff-deemed-receipt" = true ∧
    supported bailiffFailure.findings "bailiff-procedure" = true ∧
    refuted bailiffFailure.findings "bailiff-deemed-receipt" = true ∧
    unresolved bailiffOpen.findings "bailiff-deemed-receipt" = true := by decide

open Examples in
theorem publicServiceCasesChecked :
    supported publicIdentity.findings "public-deemed-receipt-identity-domicile" = true ∧
    supported publicIdentityStay.findings "public-deemed-receipt-identity-stay" = true ∧
    supported publicWhereabouts.findings "public-deemed-receipt-whereabouts-domicile" = true ∧
    supported publicWhereaboutsStay.findings "public-deemed-receipt-whereabouts-stay" = true ∧
    refuted publicNegligent.findings "public-allowed-identity" = true ∧
    unresolved publicDomicileOpen.findings "public-venue-identity-stay" = true ∧
    supported publicCourtMismatch.findings "public-venue-identity-domicile" = true ∧
    refuted publicCourtMismatch.findings "public-deemed-receipt-identity-domicile" = true ∧
    unresolved publicPendingApproval.findings "public-deemed-receipt-identity-domicile" = true ∧
    supported competingPublicCourts.findings "public-venue-identity-domicile" = true ∧
    supported competingPublicCourts.findings "public-venue-whereabouts-domicile" = true ∧
    unresolved competingPublicCourts.findings "public-deemed-receipt-identity-domicile" = true := by decide

open Examples in
theorem actualWillCasesChecked :
    supported actualWill.toPackageCase.findings "reading-twenty" = true ∧
    refuted actualWill.toPackageCase.findings "reading-two-hundred" = true ∧
    supported actualWillOpen.toPackageCase.findings "actual-will-standard" = true ∧
    unresolved actualWillOpen.toPackageCase.findings "reading-twenty" = true := by decide

open Examples in
theorem contractReadingCasesChecked :
    supported contractReading.toPackageCase.findings "reading-market-usage" = true ∧
    refuted contractReading.toPackageCase.findings "reading-calendar" = true ∧
    supported contractReadingOpen.toPackageCase.findings "contract-standard" = true ∧
    unresolved contractReadingOpen.toPackageCase.findings "reading-market-usage" = true ∧
    supported contractReadingAmbiguous.toPackageCase.findings "reading-market-usage" = true ∧
    supported contractReadingAmbiguous.toPackageCase.findings "reading-calendar" = true := by decide

open Examples in
theorem waiverCasesChecked :
    supported waiverOffer.findings "acceptance-with-waiver" = true ∧
    supported tradeOffer.findings "acceptance-with-usage" = true ∧
    supported noWaiverOffer.findings "no-exemption-from-notice" = true ∧
    unresolved openWaiverOffer.findings "acceptance-with-waiver" = true ∧
    refuted silenceOffer.findings "acceptance-with-waiver" = true ∧
    supported circumstancesExpiry.findings "offer-expired-by-intent" = true ∧
    unresolved offerExpiryOpen.findings "acceptance-with-waiver" = true ∧
    supported acceptanceAtExpiry.findings "offer-expired-by-intent" = true ∧
    refuted acceptanceAtExpiry.findings "acceptance-with-waiver" = true := by decide

open Examples in
theorem separateNotarialCasesChecked :
    supported notarialOffer.findings "formation-on-notarial-acceptance" = true ∧
    supported notarialDifferent.findings "notarial-different-timing" = true ∧
    supported notarialDifferent.findings "expiry-if-no-acceptance" = true ∧
    unresolved notarialDifferent.findings "offer-expired-by-intent" = true ∧
    supported notarialLate.findings "offer-expired-by-intent" = true ∧
    refuted notarialLate.findings "formation-on-notarial-acceptance" = true ∧
    refuted notarialWrongSequence.findings "formation-on-notarial-acceptance" = true ∧
    unresolved notarialOpen.findings "formation-on-notarial-acceptance" = true := by decide

open Examples in
theorem proposerChangeCasesChecked :
    supported proposerDeath.findings "proposer-change-immaterial" = true ∧
    supported proposerIncapacity.findings "proposer-change-immaterial" = true ∧
    supported proposerDiedBeforeReceipt.findings "proposer-change-immaterial" = true ∧
    supported opposingProposer.findings "contrary-intent-blocks-after-change" = true ∧
    refuted opposingProposer.findings "acceptance-with-waiver" = true ∧
    unresolved proposerWillOpen.findings "acceptance-with-waiver" = true ∧
    supported proposerDiesAfterAcceptance.findings "acceptance-with-waiver" = true := by decide

open Examples in
theorem openDissentCasesChecked :
    supported openDissent.findings "open-dissent-presumed-unconcluded" = true ∧
    supported openDissent.findings "written-partial-understanding-unbound" = true ∧
    refuted dissentBinding.findings "open-dissent-presumed-unconcluded" = true ∧
    unresolved dissentOpen.findings "open-dissent-presumed-unconcluded" = true ∧
    refuted independentlyAgreedPart.findings "partial-understanding-unbound" = true := by decide

open Examples in
theorem recordingCasesChecked :
    supported promisedRecording.findings "promised-recording-outstanding" = true ∧
    supported completedRecording.findings "promised-recording-completed" = true ∧
    refuted completedRecording.findings "promised-recording-outstanding" = true ∧
    unresolved recordingOpen.findings "promised-recording-outstanding" = true ∧
    refuted bindingBeforeRecording.findings "promised-recording-outstanding" = true := by decide

open Examples in
theorem hiddenDissentCasesChecked :
    supported hiddenDissent.findings "hidden-dissent-agreed-terms-apply" = true ∧
    refuted hiddenDissent.findings "open-dissent-presumed-unconcluded" = true ∧
    refuted openDissent.findings "hidden-dissent-agreed-terms-apply" = true ∧
    supported hiddenDissentNoRest.findings "hidden-dissent-no-retention" = true ∧
    unresolved hiddenDissentOpen.findings "hidden-dissent-agreed-terms-apply" = true := by decide

open Examples in
theorem auctionCasesChecked :
    supported auctionAwarded.findings "auction-contract-on-award" = true ∧
    supported bidSuperseded.findings "bid-expired-on-overbid" = true ∧
    refuted bidSuperseded.findings "auction-contract-on-award" = true ∧
    supported auctionClosedNoAward.findings "bid-expired-on-closing" = true ∧
    refuted auctionPaused.findings "auction-contract-on-award" = true ∧
    unresolved auctionOpenEarlier.findings "auction-contract-on-award" = true ∧
    unresolved auctionSameTime.findings "auction-contract-on-award" = true ∧
    unresolved auctionSameTime.findings "bid-expired-on-overbid" = true ∧
    unresolved auctionScopeOpen.findings "award-required" = true := by decide

theorem Service.Facts.stayVenueRequiresAbsenceOfDomesticDomicile
    (f : Service.Facts) (reason : Service.PublicGround)
    (h : (f.venueCondition reason .stay).Holds true) :
    (f.locations reason).domesticDomicile = .no := by
  exact h.2.2.1

theorem Offer.Facts.acceptanceAtOrAfterExpiryRefuted (f : Offer.Facts) (a : Offer.Acceptance) (endTime : Tick)
    (deadline : f.offerExpiry.firstExpired = some endTime) (elapsed : endTime ≤ a.time) :
    (f.timelyAcceptance a).Holds false := by
  have deadlineGuard : (f.expiryTest s!"Annahme t={a.time} vor Erlöschen" (a.time < ·)).Holds false := by
    simp [Facts.expiryTest, deadline, Guard.all, Guard.check, Guard.Holds, Nat.not_lt_of_ge elapsed]
  exact Or.inr (Or.inr (Or.inl deadlineGuard))

def package : Package := ⟨"additional-formation", "Zustellung, Auslegung und besondere Vertragsschlussregeln",
  Examples.cases⟩

end GermanLegalLean.BGB.AdditionalFormation
