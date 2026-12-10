import GermanLegalLean.Statutes.BGB.ServiceTerminationConsequences

namespace GermanLegalLean.BGB.ExtraordinaryServiceTerminationCases

open AvoidanceGrounds (Moment)
open ServiceContracts (ServiceRef)
open ServiceContractDuration (Review Notice)
open ExtraordinaryServiceTermination ServiceTerminationConsequences
open Std.Time

private def row (id result : String) (r : Review) (source : String) (guard : Guard) : Branch String :=
  ⟨"extraordinary-service-termination-" ++ id,[source],r.agreement.ref.subject,result,guard,none⟩

private def causeFindings (x : ForCause) : List (Branch String) :=
  let r := x.review.relationship
  [row "important-cause-after-balancing" "Die zugeordneten Tatsachen und die fallbezogene Interessenabwägung tragen einen wichtigen Grund."
      r importantSource (x.cause.supported x.review),
   row "served-within-two-weeks" "Die Kündigung ist innerhalb der rechtlich ermittelten Zweiwochenfrist zugegangen."
      r deadlineSource (x.timeLimit.within x.cause x.review),
   row "operative-knowledge-starts-clock" "Die früheste rechtlich erhebliche Kenntnis von den maßgebenden Tatsachen ist bestimmt."
      r knowledgeSource (x.timeLimit.anchors x.cause x.review),
   row "termination-for-cause-supported" "Die geprüfte außerordentliche Kündigung ist nach den benannten Voraussetzungen wirksam."
      r importantSource x.effect]

private def reasonFindings (x : ForCause) (d : ReasonDemand) (p : ReasonResponse) : List (Branch String) :=
  let r := x.review.relationship
  [row "requested-reasons-owed-in-writing" "Der bezeichnete Kündigungsgrund ist auf das Verlangen unverzüglich schriftlich mitzuteilen."
      r reasonsSource (d.requiresResponse x),
   row "written-reasons-provided-promptly" "Die verlangte Begründung ist nach dem zugeordneten Inhalt, Zugang und Formbefund rechtzeitig mitgeteilt."
      r reasonsSource (p.complies d x)]

private def trustFindings (x : HighTrustService) (d : ReplacementAccess) (loss : IllTimedLoss) : List (Branch String) :=
  let r := x.review.relationship
  [row "high-trust-termination" "Das besonders vertrauensgeprägte Dienstverhältnis erfüllt die geprüften Voraussetzungen der Kündigung nach § 627."
     r trustSource x.exercised,
   row "other-services-obtainable" "Zeit und Umstände lassen die anderweitige Beschaffung gerade der benötigten Dienste zu."
     r substituteSource (.all [d.scope x substituteSource,d.canSecure]),
   row "urgent-cause-excuses-ill-time" "Bei fehlender Beschaffungsmöglichkeit rechtfertigt ein wichtiger Grund gerade diese Kündigung zur Unzeit."
     r untimelyCauseSource (.all [d.scope x untimelyCauseSource,.deny d.canSecure,d.excuses]),
   row "ill-timed-termination-loss" "Die unzeitige Kündigung ohne wichtigen Grund verursacht diesen zu ersetzenden Schaden."
     r illTimedLossSource (loss.mustCompensate x d)]

private def paymentFindings (e : EndingFacts) (p : TerminationProvocation) (f : PartFee) (l : InterestLoss)
    (advance : AdvanceFee) (damage : EndingDamage) : List (Branch String) :=
  let r := e.route.review.relationship
  let total := f.remaining l p e
  [row "fee-allocated-to-services-already-performed" "Der Umfang der tatsächlich schon erbrachten Dienste bestimmt den Ausgangsbetrag."
      r partialSource (f.calculatedBasis e),
   row "deduction-for-lost-interest" "Der ermittelte Vergütungsanspruch entfällt im Umfang des durch diese Kündigung verursachten Interessenwegfalls."
      r lossOfInterestSource (l.reduces p e f.period),
   row "remaining-fee"
      (total.elim "Die Höhe der verbleibenden Vergütung ist offen." (fun n => s!"Die verbleibende Vergütung beträgt {n} Cent."))
      r partialSource (.all [f.calculatedBasis e,if total.isSome then .top else ServiceContractDuration.gap partialSource
        "Betrag der bisherigen Leistungen und Umfang des vergütungsmindernden Interessenwegfalls"]),
   row "advance-restitution-under-346" "Der für die spätere Dienstzeit zugeordnete Vorschuss ist nach Maßgabe des § 346 zurückzugewähren."
      r restitutionSource (advance.bySection346 e f.period),
   row "advance-restitution-under-enrichment" "Für die Rückgewähr des Vorschusses gelten die Vorschriften zur ungerechtfertigten Bereicherung."
      r enrichmentSource (advance.byEnrichment e f.period),
   row "damages-from-provoked-termination" "Der für die Kündigung veranlassende Vertragsteil schuldet Ersatz des konkreten Aufhebungsschadens."
      r damagesSource (damage.recoverable p e)]

private def certificateFindings (x : CertificateReview) (d : CertificateDemand) (c : CertificateIssued) : List (Branch String) :=
  [row "civil-service-basic-certificate" "Die dienstverpflichtete Person kann ein Zeugnis über das Dienstverhältnis und dessen Dauer verlangen."
    x.context basicCertificateSource (d.basicOwed x),
   row "qualified-service-certificate-on-request" "Das Zeugnis ist nach dem belegten Verlangen auf Leistung und Führung zu erstrecken."
    x.context qualifiedCertificateSource (d.qualifiedOwed x),
   row "electronic-issue-with-consent" "Die elektronische Erteilung ist bei der zugeordneten Einwilligung zulässig."
    x.context electronicCertificateSource (d.electronicAllowed x),
   row "certificate-form-and-content" "Erteilung, Inhalt und die maßgebliche Form des konkreten Zeugnisses sind belegt."
    x.context basicCertificateSource (c.complies d x),
   row "employee-certificate-special-law" "Beim beendeten Arbeitsverhältnis gilt § 109 der Gewerbeordnung."
    x.context tradeActSource x.employeeRegime]

namespace Examples

private def date (m : Month.Ordinal) (d : Day.Ordinal) (sec : Fin 86400 := 0) : Moment :=
  ⟨PlainDate.ofYearMonthDayClip 2028 m d,sec⟩
private def ref : ServiceRef := ⟨"Dienstvertrag K77","Marta","Atelier Greif","Beratung zu Ausstellungen"⟩
private def job : Review := ⟨⟨ref,date 6 30,.occurred (date 1 3),.yes,.yes,.yes⟩,.employment .yes⟩
private def service : Review := {job with kind := .otherService .yes}
private def paper : Form.Facts := {declarations := .single {actualDocument := .yes,handwrittenNameSignature := .yes}}
private def electronic : Form.Facts := {declarations := .single {
  actualElectronicDocument := .yes,addedName := .yes,ownQualifiedSignature := .yes}}
private def make (r : Review) (received : Moment) (fromEmployer : Bool) : TerminationReview :=
  let sender := if fromEmployer then ref.recipient else ref.provider
  let receiver := if fromEmployer then ref.provider else ref.recipient
  let notice : Notice := ⟨ref,"Kündigung K77-A",sender,receiver,.occurred received,
    some (.assessed ⟨"Kündigung K77-A",receiver,Stamp.known (received.tick?.getD 0),.yes⟩),
    .termination,paper,.yes⟩
  ⟨r,notice,received,.yes,.yes⟩
private def received := date 4 18 72000
private def fixCause (r : TerminationReview) : ForCause :=
  let matter := "Beurteilte Pflichtverletzung K77-U"
  ⟨r,⟨r.key,matter,.occurred (date 3 30),.yes,.yes,.yes,.yes,.ordinaryNoticeEnds (date 6 1) .yes⟩,
    ⟨r.key,matter,r.notice.sender,.occurred (date 4 1 31200),.yes,.yes,
      "Erklärungsort F",.yes,
      [⟨(date 4 17).day,"Erklärungsort F",.yes⟩,⟨(date 4 18).day,"Erklärungsort F",.no⟩]⟩⟩
private def good := fixCause (make job received false)
private def late := fixCause (make job (date 4 19) false)
private def earlyWithoutCalendar : ForCause :=
  let early := fixCause (make job (date 4 10) false)
  {early with timeLimit := {early.timeLimit with place := "",correctPlaceForDeadline := .unknown,calendar := []}}
private def request : ReasonDemand := ⟨good.review.key,"Nachfrage A77",ref.recipient,ref.provider,
  .occurred (date 4 19 36000),.yes⟩
private def response : ReasonResponse := ⟨good.review.key,request.id,ref.provider,ref.recipient,
  .occurred (date 4 20),.yes,.yes,paper⟩
private def forTrust : TerminationReview := make service received false
private def trusted : HighTrustService := ⟨forTrust.key,forTrust,.yes,.yes,.no,.yes⟩
private def illTimed : ReplacementAccess := ⟨forTrust.key,.no,.no⟩
private def reasonAtIllTime : ReplacementAccess := ⟨forTrust.key,.no,.yes⟩
private def illTimingDamage : IllTimedLoss := ⟨forTrust.key,ref.recipient,.occurred (date 4 19),.yes⟩
private def ended : EndingFacts := ⟨.important good,.occurred received,.yes⟩
private def started : PerformancePeriod := ⟨good.review.key,.occurred (date 1 5),.yes⟩
private def fee : PartFee := ⟨started,.found 55000,.yes⟩
private def lost : InterestLoss := ⟨good.review.key,.yes,.found 14000,.yes⟩
private def noFaultyProvocation : TerminationProvocation := ⟨good.review.key,.no,"Kein Fehlverhalten zur Kündigungszeit",.no⟩
private def provoked : TerminationProvocation := ⟨good.review.key,.yes,"Vertragswidrige Störung des Vertrauensverhältnisses",.yes⟩
private def advance : AdvanceFee := ⟨good.review.key,.occurred (date 4 4),ref.recipient,ref.provider,.yes,.yes,.yes⟩
private def endingDamage : EndingDamage := ⟨good.review.key,ref.recipient,ref.provider,.occurred (date 4 22),.yes⟩
private def ordinaryNotice := make job (date 3 20) true
private def ordinaryEnd : SearchLimit := .otherEffectiveNotice ordinaryNotice.key (.found (date 5 1)) .yes
private def jobSearch : SearchRequest := ⟨ordinaryNotice.key,"Erbitten von Stellensuchzeit Z77",ref.provider,ref.recipient,
  .occurred (date 4 20),date 4 22 36000,date 4 22 43200,.yes,.yes,.yes⟩
private def certificate : CertificateReview := ⟨ref,service,.occurred (date 4 20),.yes,.yes⟩
private def demand : CertificateDemand := ⟨ref,"Zeugnisnachfrage R77",ref.provider,ref.recipient,.occurred (date 4 22),.yes,.yes,.yes⟩
private def issued : CertificateIssued := ⟨ref,demand.id,"Zeugnis F77",ref.recipient,ref.provider,
  .occurred (date 4 24),.yes,.yes,true,electronic⟩
private def openBy (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

theorem timely_two_week_exercise_is_bound_to_earliest_knowledge_and_calendar :
    good.effect.established = true ∧
    (good.timeLimit.firstAfter good.cause good.review).bind Moment.tick? = (date 4 19).tick? ∧
    late.effect.established false = true ∧
    openBy ({good with timeLimit := {good.timeLimit with calendar := []}}.effect) = true ∧
    (earlyWithoutCalendar.timeLimit.firstAfter earlyWithoutCalendar.cause earlyWithoutCalendar.review).isNone = true ∧
    earlyWithoutCalendar.effect.established = true ∧
    ({good with cause := {good.cause with continuationNotReasonablyPossible := .no}}.effect).established false = true := by decide

theorem demanded_reasons_are_independent_of_legal_effect :
    (request.requiresResponse good).established = true ∧
    (response.complies request good).established = true ∧
    ({response with promptlyGivenAfterDemand := .no}.complies request good).established false = true ∧
    good.effect.established = true := by decide

theorem trust_route_and_ill_timing_have_separate_conditions :
    trusted.exercised.established = true ∧
    (illTimingDamage.mustCompensate trusted illTimed).established = true ∧
    (illTimingDamage.mustCompensate trusted reasonAtIllTime).established false = true ∧
    (reasonAtIllTime.permitted trusted).established = true ∧
    ({trusted with permanent := .yes}.exercised).established false = true ∧
    ({trusted with permanent := .yes,fixedPayments := .no}.exercised).established = true ∧
    openBy ({trusted with permanent := .yes,fixedPayments := .unknown}.exercised) = true := by decide

theorem proportional_fee_restitution_and_termination_damage_are_separated :
    fee.remaining lost noFaultyProvocation ended = some 41000 ∧
    fee.remaining lost provoked ended = some 55000 ∧
    fee.remaining {lost with amountCents := .found 55001} noFaultyProvocation ended = none ∧
    (advance.bySection346 ended started).established = true ∧
    (advance.byEnrichment ended started).established false = true ∧
    ({advance with providerResponsibleForTheTerminationCause := .no}.byEnrichment ended started).established = true ∧
    (endingDamage.recoverable provoked ended).established = true ∧
    (endingDamage.recoverable noFaultyProvocation ended).established false = true := by decide

theorem request_and_long_term_service_trigger_search_and_certificate_separately :
    (jobSearch.timeOwed ordinaryNotice ordinaryEnd).established = true ∧
    ({jobSearch with amountOfTimeIsReasonableInThisCase := .no}.timeOwed ordinaryNotice ordinaryEnd).established false = true ∧
    ({jobSearch with key := good.review.key}.timeOwed good.review (.extraordinary ended)).established false = true ∧
    openBy (jobSearch.timeOwed ordinaryNotice (.otherEffectiveNotice ordinaryNotice.key .unknown .yes)) = true ∧
    (demand.basicOwed certificate).established = true ∧ (demand.qualifiedOwed certificate).established = true ∧
    (issued.complies demand certificate).established = true ∧
    ({demand with consentToElectronicIssue := .no}.electronicAllowed certificate).established false = true ∧
    openBy ({demand with consentToElectronicIssue := .unknown}.electronicAllowed certificate) = true ∧
    ({certificate with context := job,wasLongTerm := .no}.employeeRegime).established = true := by decide

private def demo (id description : String) (r : Review) (findings : List (Branch String)) : PackageCase :=
  ⟨"extraordinary-service-termination-" ++ id,description,findings,r.agreement.asOf.tick?,[],[]⟩

def cases : List PackageCase := [
  demo "knowledge-weekend-and-local-holiday" "Kenntnis am 1. April. Die zwei Wochen enden am Samstag, der Montag ist nach der für den Erklärungsort geführten Akte Feiertag. Der Zugang am Dienstagabend ist rechtzeitig."
    job (causeFindings good),
  demo "one-day-after-calendar-limit" "Der Zugang liegt nach Ablauf des auf den Dienstag verschobenen Fristendes." job (causeFindings late),
  demo "unresolved-start-of-knowledge" "Unklar bleibt, wann der Kündigungsberechtigte erstmals über hinreichende Kenntnis verfügte."
    job (causeFindings {good with timeLimit := {good.timeLimit with firstRelevantKnowledgeEstablished := .unknown}}),
  demo "access-before-unshifted-deadline" "Der Zugang liegt sicher vor dem unverschobenen Fristende. Der örtliche Feiertagskalender bleibt offen."
    job (causeFindings earlyWithoutCalendar),
  demo "continuation-still-reasonable" "Die maßgebenden Tatsachen sind belegt, die Fortsetzung ist aber nach Abwägung zumutbar."
    job (causeFindings {good with cause := {good.cause with continuationNotReasonablyPossible := .no}}),
  demo "reasons-request-and-prompt-reply" "Der andere Vertragsteil verlangt die Gründe. Die kündigende Partei antwortet mit zugeordneter schriftlicher Mitteilung."
    job (reasonFindings good request response),
  demo "late-reasons-separate-from-termination" "Die schriftliche Antwort auf das wirksame Verlangen ist verspätet. Die Kündigungsprüfung bleibt eigenständig."
    job (causeFindings good ++ reasonFindings good request {response with promptlyGivenAfterDemand := .no}),
  demo "high-trust-with-available-replacement" "Die anspruchsvollen Vertrauensdienste können rechtzeitig anderweitig beschafft werden."
    service (trustFindings trusted {illTimed with recipientCanActuallySecureOtherServices := .yes} illTimingDamage),
  demo "high-trust-fixed-permanent-pay" "Die rechtliche Einordnung als dauerndes Dienstverhältnis mit festen Bezügen ist belegt."
    service (trustFindings {trusted with permanent := .yes} illTimed illTimingDamage),
  demo "high-trust-permanent-without-fixed-pay" "Der Vertrauensdienst ist von Dauer. Feste Bezüge sind für das konkrete Verhältnis verneint."
    service (trustFindings {trusted with permanent := .yes,fixedPayments := .no} illTimed illTimingDamage),
  demo "unjustified-ill-time-causes-loss" "Anderweitige Beschaffung ist unmöglich und ein wichtiger Grund für die Kündigung zur Unzeit fehlt. Ein Schaden entsteht."
    service (trustFindings trusted illTimed illTimingDamage),
  demo "important-cause-for-ill-time" "Anderweitige Beschaffung ist unmöglich. Ein wichtiger Grund rechtfertigt gerade die Kündigung zur Unzeit."
    service (trustFindings trusted reasonAtIllTime illTimingDamage),
  demo "prior-performance-with-partial-loss-of-interest" "Ein Wert von 550 Euro gehört zu den früheren Leistungen. Nach der Kündigung fällt ihr rechtliches Interesse im Umfang von 140 Euro weg."
    job (paymentFindings ended noFaultyProvocation fee lost advance endingDamage),
  demo "breach-by-other-party-causes-termination" "Die andere Partei verursacht durch einen konkret belegten Vertragsverstoß die Kündigung und den damit verbundenen Schaden."
    job (paymentFindings ended provoked fee lost advance endingDamage),
  demo "advance-and-no-provider-responsibility" "Für den Kündigungsgrund fehlt ein Vertretenmüssen der dienstverpflichteten Person ausdrücklich."
    job (paymentFindings ended noFaultyProvocation fee lost
      {advance with providerResponsibleForTheTerminationCause := .no} endingDamage),
  demo "reasonable-job-search-on-request" "Nach Kündigung wird innerhalb der noch ausstehenden Dienstzeit angemessene Zeit für die Stellensuche verlangt."
    job [row "reasonable-job-search-time" "Die zeitlich zugeordnete angemessene Zeit für die Suche nach anderen Diensten ist zu gewähren."
      job jobSearchSource (jobSearch.timeOwed ordinaryNotice ordinaryEnd)],
  demo "job-search-time-unreasonable" "Die konkret verlangte Dauer ist nach dem fallbezogenen Befund unangemessen."
    job [row "reasonable-job-search-time" "Zu prüfen ist die Pflicht zur Freistellung in genau dem geltend gemachten Umfang."
      job jobSearchSource ({jobSearch with amountOfTimeIsReasonableInThisCase := .no}.timeOwed ordinaryNotice ordinaryEnd)],
  demo "job-search-after-effective-end" "Die Dienstzeit ist durch die sofortige Beendigung schon abgelaufen. Das Verlangen betrifft einen späteren Zeitraum."
    job [row "reasonable-job-search-time" "Zu prüfen ist die Pflicht zur Freistellung in genau dem geltend gemachten Umfang."
      job jobSearchSource ({jobSearch with key := good.review.key}.timeOwed good.review (.extraordinary ended))],
  demo "qualified-electronic-certificate-with-consent" "Ein Dauerdienst endet. Leistung und Führung sind verlangt, elektronische Erteilung ist ausdrücklich erlaubt."
    service (certificateFindings certificate demand issued),
  demo "no-certificate-electronic-consent" "Die Zustimmung zur elektronischen Erteilung ist ausdrücklich verneint."
    service (certificateFindings certificate {demand with consentToElectronicIssue := .no} issued),
  demo "only-basic-certificate-requested" "Die dienstverpflichtete Person verlangt ein einfaches Zeugnis. Leistung und Führung wurden nicht ausdrücklich verlangt."
    service (certificateFindings certificate {demand with requestsCoverageOfPerformanceAndConduct := .no} issued),
  demo "employment-certificate-special-law" "Ein beendetes Arbeitsverhältnis unterliegt der besonderen Zeugnisvorschrift der Gewerbeordnung."
    job (certificateFindings {certificate with context := job} demand issued)]

end Examples

def package : Package :=
  ⟨"extraordinary-service-termination","Außerordentliche Kündigung, Teilvergütung, Stellensuche und Zeugnis (§§ 626–630 BGB)",Examples.cases⟩

end GermanLegalLean.BGB.ExtraordinaryServiceTerminationCases
