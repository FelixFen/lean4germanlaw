import GermanLegalLean.Statutes.BGB.LandPachtTerms

namespace GermanLegalLean.BGB.LandPachtSpecialNotice

open AvoidanceGrounds (Moment Observation)
open PachtContracts (branch fact gap relate sameMoment)
open LandPachtUseChanges (LandMatter MatterRef RelatedAct before)
open LandPachtTerms (Declaration PachtNotice LeadTime)

abbrev deathNoticeSource := "bgb.594d.1.1.heirs-or-lessor-one-month-from-knowledge-six-months-quarter-end"
abbrev objectionSource := "bgb.594d.2.1.heirs-continuation-if-proper-farming-assured"
abbrev lateObjectionSource := "bgb.594d.2.2.lessor-may-refuse-if-objection-and-reasons-late"
abbrev objectionFormSource := "bgb.594d.2.3.objection-and-reasons-in-text-form"
abbrev courtSource := "bgb.594d.2.4.agricultural-court-decides-on-application"
abbrev regularContinuationExcludedSource := "bgb.594d.3.1.no-general-continuation-against-lessor-death-notice"
abbrev immediateSource := "bgb.594e.1.1.corresponding-543-and-569-one-and-two"
abbrev arrearsSource := "bgb.594e.2.1.substantial-arrears-more-than-three-months"
abbrev shortPeriodSource := "bgb.594e.2.2.short-pacht-periods-two-successive-due-dates"

def afterEvent (t : Moment) (span : Deadlines.Span) (purpose : Deadlines.Purpose)
    (holidays : Deadlines.Holidays := []) : Option Moment :=
  ((Deadlines.evaluate .statute (.period t.day .event span purpose) holidays).firstAfter?).map (⟨·,0⟩)

inductive DeathNoticeParty where
  | heirs | lessor
  deriving BEq, Repr

structure DeathNotice where
  notice : PachtNotice
  deceased : String
  heirs : String
  heirsRepresentedInThisNotice : Evidence := .unknown
  tenantDied : Observation
  party : DeathNoticeParty
  knowledgeHolder : String
  acquiredCertainKnowledge : Observation
  legalKnowledgeOfThisDeathByThisParty : Evidence := .unknown
  place : Option String := none
  holidays : Deadlines.Holidays := []
  deriving Repr

def DeathNotice.actor (d : DeathNotice) : String :=
  if d.party == .heirs then d.heirs else d.notice.link.lease.ref.landlord

def DeathNotice.target (d : DeathNotice) : String :=
  if d.party == .heirs then d.notice.link.lease.ref.landlord else d.heirs

def DeathNotice.eligible (d : DeathNotice) : Guard :=
  let r := d.notice.link.lease
  let received := d.notice.notice.act.event
  .all [d.notice.written d.actor d.target,d.notice.during deathNoticeSource,
    .check "Verstorbener ist Pächter. Erben sind auf der anderen Vertragsseite identifiziert"
      (d.deceased == r.ref.tenant && !d.heirs.isEmpty && d.heirs != d.deceased && d.heirs != r.ref.landlord),
    fact deathNoticeSource "Die Erben sind für diese Kündigung als Erklärungsempfänger oder Erklärende rechtlich richtig erfasst"
      d.heirsRepresentedInThisNotice,
    d.tenantDied.seen r.asOf "Tod des konkret bezeichneten Pächters" [deathNoticeSource],
    (match d.tenantDied.when? with
     | some t => r.interval.includes t deathNoticeSource
     | none => gap deathNoticeSource "Tod tritt im Pachtverhältnis ein"),
    if d.actor == d.knowledgeHolder then .top
    else gap deathNoticeSource "Kenntnis wird für genau die kündigende Partei nachgewiesen",
    fact deathNoticeSource "Die festgestellte Kenntnis dieser kündigenden Partei betrifft den Tod dieses Pächters"
      d.legalKnowledgeOfThisDeathByThisParty,
    d.acquiredCertainKnowledge.seen r.asOf "Nachgewiesener Zeitpunkt der Kenntniserlangung der kündigenden Partei" [deathNoticeSource],
    relate d.tenantDied d.acquiredCertainKnowledge Moment.noLaterThan deathNoticeSource "Kenntniszeitpunkt liegt am Todestag oder später",
    relate d.acquiredCertainKnowledge received Moment.noLaterThan deathNoticeSource "Kündigende Partei kennt den Tod beim Zugang der Kündigung",
    (match d.acquiredCertainKnowledge.when?,received.when? with
     | some known,some declared =>
       match afterEvent known (.months 1) (.declaration d.place) d.holidays with
       | some endAt => .check "Kündigung geht bis zum Ablauf eines Monats seit eigener Kenntnis zu" (!endAt.noLaterThan declared)
       | none => gap deathNoticeSource "Einmonatsfrist mit den rechtlich maßgeblichen Orts- und Feiertagsangaben"
     | _,_ => gap deathNoticeSource "Zugang der Kündigung und Kenntnisdatum derselben Partei"),
    (match received.when? with
     | some declared =>
       match afterEvent declared (.months 6) .other with
       | some endAt => .check "Das angegebene Beendigungsdatum lässt die sechsmonatige Kündigungsfrist verstreichen"
           (endAt.noLaterThan d.notice.effectiveEnd)
       | none => gap deathNoticeSource "Ende der sechsmonatigen Kündigungsfrist"
     | none => gap deathNoticeSource "Konkret nachgewiesener Kündigungszugang für die Sechsmonatsfrist"),
    let last := d.notice.effectiveEnd
    .check "Beendigungszeitpunkt ist der Schluss eines Kalendervierteljahrs"
      (last.second == 0 && last.day.day.val == 1 && [1,4,7,10].contains last.day.month.val)]

def DeathNotice.barsGeneralContinuation (d : DeathNotice) : Guard := .all [
  d.eligible,.check "Kündigung wegen des Pächtertodes wurde vom Verpächter erklärt" (d.party == .lessor)]

inductive HeirsManagement where
  | heirs (properFarmingAppearsAssured : Evidence)
  | coheir (name : String) (commissionedByHeirs : Evidence) (properFarmingAppearsAssured : Evidence)
  | thirdParty (name : String) (commissionedByHeirs : Evidence) (properFarmingAppearsAssured : Evidence)
  | unknown | disputed
  deriving Repr

def HeirsManagement.assured : HeirsManagement → Guard
  | .heirs sufficient => fact objectionSource "Die Erben gewährleisten voraussichtlich selbst die ordnungsmäßige Bewirtschaftung" sufficient
  | .coheir name commissioned sufficient | .thirdParty name commissioned sufficient => .all [
      .check "Beauftragter Miterbe oder Dritter ist bezeichnet" !name.isEmpty,
      fact objectionSource "Die Erben haben diese Person tatsächlich beauftragt" commissioned,
      fact objectionSource "Die ordnungsmäßige Bewirtschaftung durch diese Person erscheint gewährleistet" sufficient]
  | .unknown => gap objectionSource "Ordnungsmäßige Bewirtschaftung durch Erben oder von ihnen beauftragte Person"
  | .disputed => fact objectionSource "Gewährleistung ordnungsmäßiger Bewirtschaftung ist streitig" .disputed

structure HeirsResponse where
  notice : DeathNotice
  manager : HeirsManagement
  objection : Declaration
  reasons : Declaration
  deadline : LeadTime
  noAgreementOnContinuation : Evidence := .unknown
  court : String := ""
  application : Observation := .unknown
  applicant : String := ""
  applicationConcernsThisDispute : Evidence := .unknown
  deriving Repr

def HeirsResponse.mayObject (h : HeirsResponse) : Guard := .all [
  h.notice.barsGeneralContinuation,h.manager.assured]

def HeirsResponse.declaration (h : HeirsResponse) (d : Declaration) (src label : String) : Guard := .all [
  d.received h.notice.notice.link h.notice.heirs h.notice.notice.link.lease.ref.landlord src label,
  relate h.notice.notice.notice.act.event d.act.event Moment.noLaterThan src "Erklärung betrifft die bereits zugegangene Kündigung des Verpächters",
  d.formMet objectionFormSource "Textform"]

def HeirsResponse.textFormComplied (h : HeirsResponse) : Guard := .all [
  h.declaration h.objection objectionSource "Widerspruch und Fortsetzungsverlangen der Erben",
  h.declaration h.reasons lateObjectionSource "Mitteilung der Umstände zur ordnungsmäßigen Bewirtschaftung"]

def HeirsResponse.timely (h : HeirsResponse) : Guard :=
  let f := h.notice.notice.link
  let ending := h.notice.notice.effectiveEnd
  .all [h.textFormComplied,
    h.deadline.met f ending h.objection.act.event lateObjectionSource "Geprüfter letzter Zugangstag mindestens drei Monate vor Ablauf",
    h.deadline.met f ending h.reasons.act.event lateObjectionSource "Geprüfter letzter Zugangstag auch für Mitteilung der Umstände"]

def HeirsResponse.lessorMayRefuse (h : HeirsResponse) : Guard := .all [
  h.mayObject,.deny h.timely]

def HeirsResponse.courtDecides (h : HeirsResponse) : Guard :=
  let f := h.notice.notice.link
  .all [h.mayObject,h.textFormComplied,
    fact courtSource "Erben und Verpächter haben sich über Fortsetzung dieses Vertrags nicht geeinigt" h.noAgreementOnContinuation,
    .check "Zuständiges Landwirtschaftsgericht und antragstellende Partei sind bezeichnet"
      (!h.court.isEmpty && (h.applicant == h.notice.heirs || h.applicant == f.lease.ref.landlord)),
    h.application.seen f.lease.asOf "Antrag beim benannten Landwirtschaftsgericht" [courtSource],
    relate h.objection.act.event h.application Moment.noLaterThan courtSource "Antrag betrifft den bereits erhobenen Widerspruch",
    fact courtSource "Antrag richtet sich auf die Entscheidung über genau diese streitige Fortsetzung" h.applicationConcernsThisDispute]

structure InstallmentArrears where
  key : MatterRef
  installment : String
  positionInSchedule : Nat
  due : Observation
  inDefaultSince : Observation
  agreedCents : Nat
  outstandingCentsAtNotice : Nat
  stillInDefaultForThisBalance : Evidence := .unknown
  significantUnpaidPart : Evidence := .unknown
  deriving Repr

def InstallmentArrears.overdue (a : InstallmentArrears) (n : PachtNotice) (src : String) : Guard :=
  if a.key != n.link.matter then gap src "Pachtrückstand betrifft denselben Landpachtvertrag"
  else .all [.check "Fälliger Pachtposten und positiver offener Betrag sind bezeichnet"
      (!a.installment.isEmpty && a.outstandingCentsAtNotice > 0 && a.outstandingCentsAtNotice ≤ a.agreedCents),
    a.due.seen n.link.lease.asOf "Konkreter Fälligkeitstermin des Pachtpostens" [src],
    a.inDefaultSince.seen n.link.lease.asOf "Rechtlich festgestellter Eintritt des Verzugs mit diesem Betrag" [src],
    relate a.due a.inDefaultSince Moment.noLaterThan src "Verzug tritt seit Fälligkeit ein",
    relate a.inDefaultSince n.notice.act.event Moment.noLaterThan src "Verzug lag vor Zugang der fristlosen Kündigung vor",
    fact src "Genau dieser Betrag ist bei Kündigungszugang weiterhin im Verzug" a.stillInDefaultForThisBalance]

def InstallmentArrears.qualifies (a : InstallmentArrears) (n : PachtNotice) (src : String) : Guard := .all [
  a.overdue n src,
  if a.outstandingCentsAtNotice == a.agreedCents then .top
  else fact src "Der rückständige Teil der Pacht ist rechtlich nicht unerheblich" a.significantUnpaidPart]

inductive ArrearsFile where
  | annualOrLonger (arrears : InstallmentArrears) (periodLegallyClassified : Evidence)
  | shorterThanYear (first second : InstallmentArrears) (linkedToConfirmedSchedule : Evidence)
      (combinedPartNotInsignificant : Evidence)
  | unknown | disputed
  deriving Repr

def ArrearsFile.qualifies (f : ArrearsFile) (n : PachtNotice) : Guard :=
  match f with
  | .annualOrLonger a confirmed => .all [
      fact arrearsSource "Die Pacht ist nicht nach Zeitabschnitten von weniger als einem Jahr bemessen" confirmed,
      a.qualifies n arrearsSource,
      match a.inDefaultSince.when?,n.notice.act.event.when? with
      | some starts,some noticeAt =>
        match afterEvent starts (.months 3) .other with
        | some cutoff => .check "Der bestätigte einheitliche Verzug dauert länger als drei Monate" (cutoff.noLaterThan noticeAt)
        | none => gap arrearsSource "Fristgrenze von drei Monaten für den konkret bezeichneten Rückstand"
      | _,_ => gap arrearsSource "Eintritt des Verzugs und Zugang der Kündigung"]
  | .shorterThanYear a b confirmed totalSignificant => .all [
      fact shortPeriodSource "Pacht ist nach Zeitabschnitten unter einem Jahr bemessen und die Positionen gehören zu diesem Fälligkeitsplan" confirmed,
      a.overdue n shortPeriodSource,b.overdue n shortPeriodSource,
      .check "Rückstände betreffen zwei verschiedene unmittelbar aufeinanderfolgende Fälligkeitspositionen"
        (a.installment != b.installment && b.positionInSchedule == a.positionInSchedule + 1),
      before a.due b.due shortPeriodSource "Belegter erster Fälligkeitstermin liegt vor dem zweiten",
      .any [.check "Beide Zahlungen sind in voller Höhe rückständig"
          (a.outstandingCentsAtNotice == a.agreedCents && b.outstandingCentsAtNotice == b.agreedCents),
        fact shortPeriodSource
          s!"Der Gesamtrückstand von {a.outstandingCentsAtNotice + b.outstandingCentsAtNotice} Cent aus beiden Zahlungsterminen ist rechtlich nicht unerheblich"
          totalSignificant]]
  | .unknown => gap arrearsSource "Rechtliche Pachtbemessung und Rückstand sind einzuordnen"
  | .disputed => fact arrearsSource "Anwendbare Zahlungsverzugsregel ist streitig" .disputed

inductive ImmediateGround where
  | general543 (sameGroundAndPartyQualified : Evidence)
  | lossOfUse543 (adaptedGroundAndDefectDefencesChecked : Evidence)
  | seriousInjury543 (sameGroundAndPartyQualified : Evidence)
  | seriousHealthRisk569 (sameGroundAndPartyQualified : Evidence)
  | sustainedInterference569 (sameGroundAndPartyQualified : Evidence)
  | arrears (file : ArrearsFile) (notSatisfiedBeforeNotice : Evidence)
  | otherResidentialRule | unknown | disputed
  deriving Repr

def ImmediateGround.qualifies (g : ImmediateGround) (n : PachtNotice) (nonPaymentCureRequirementSatisfied : Evidence) : Guard :=
  match g with
  | .arrears a notSatisfied => .all [
      .check "Kündigung wegen Pachtrückstands kommt vom Verpächter" (n.notice.act.actor == n.link.lease.ref.landlord),
      a.qualifies n,
      fact immediateSource "Verpächter war vor Zugang der Kündigung wegen genau dieses Rückstands nicht vollständig befriedigt" notSatisfied]
  | .general543 qualified | .lossOfUse543 qualified | .seriousInjury543 qualified |
    .seriousHealthRisk569 qualified | .sustainedInterference569 qualified => .all [
      fact immediateSource "Einschlägiger wichtiger Grund nach § 543 oder § 569 Absatz 1 oder 2 wurde für beide Parteien und den konkreten Zeitpunkt entsprechend geprüft" qualified,
      fact immediateSource "Abhilfefrist, Abmahnung oder gesetzliche Ausnahme nach § 543 Abs. 3 wurde soweit einschlägig geprüft"
        nonPaymentCureRequirementSatisfied,
      match g with
      | .lossOfUse543 _ | .seriousHealthRisk569 _ =>
        .check "Das auf Gebrauchsbeeinträchtigung oder erhebliche Gesundheitsgefahr gestützte Recht wird vom Pächter geltend gemacht"
          (n.notice.act.actor == n.link.lease.ref.tenant)
      | .seriousInjury543 _ =>
        .check "Die auf erhebliche Beeinträchtigung von Verpächterrechten gestützte Kündigung erklärt der Verpächter"
          (n.notice.act.actor == n.link.lease.ref.landlord)
      | _ => .top]
  | .otherResidentialRule =>
    fact immediateSource "Die allein angeführte Wohnraumnorm außerhalb von § 569 Abs. 1 und 2 fällt unter den Verweis" .no
  | .unknown => gap immediateSource "Kündigungsgrund aus entsprechendem Mietrecht oder landpachtrechtlicher Verzugsregel"
  | .disputed => fact immediateSource "Kündigungsgrund ist streitig" .disputed

structure ImmediateNoticeReview where
  notice : PachtNotice
  ground : ImmediateGround
  cureAccountedFor : Evidence := .unknown
  promptSetoffEliminatedSameDebt : Evidence := .unknown
  deriving Repr

def ImmediateNoticeReview.groundExists (f : ImmediateNoticeReview) : Guard := .all [
  f.notice.link.scope immediateSource,f.notice.during immediateSource,f.ground.qualifies f.notice f.cureAccountedFor]

def ImmediateNoticeReview.initiallyEffective (f : ImmediateNoticeReview) : Guard := .all [
  f.notice.partyWriting,f.groundExists,
  relate f.notice.notice.act.event (.occurred f.notice.effectiveEnd) sameMoment immediateSource
    "Fristlose Kündigung soll mit rechtlich erheblichem Zugang wirksam werden"]

def ImmediateNoticeReview.stillEffective (f : ImmediateNoticeReview) : Guard := .all [
  f.initiallyEffective,
  match f.ground with
  | .arrears _ _ => .deny (fact immediateSource "Eine mögliche und unverzüglich erklärte Aufrechnung beseitigt die kündigungsrelevante Schuld"
      f.promptSetoffEliminatedSameDebt)
  | _ => .top]

def deathFindings (h : HeirsResponse) : List (Branch String) :=
  let r := h.notice.notice.link.lease
  let emit := fun id label src g => branch "land-pacht-special-notice" id label r [src] g
  [emit "death-notice" "Die nach dem Tod des Pächters erklärte Kündigung hält Berechtigung und gesetzliche Fristen ein."
      deathNoticeSource h.notice.eligible,
   emit "heirs-objection-right" "Die Erben können der Kündigung des Verpächters widersprechen und Fortsetzung verlangen."
      objectionSource h.mayObject,
   emit "objection-text" "Widerspruch und Mitteilung der Bewirtschaftungsumstände sind in Textform zugegangen."
      objectionFormSource h.textFormComplied,
   emit "lessor-may-refuse-heirs" "Der Verpächter kann wegen der fehlenden wirksamen fristgerechten Erklärungen die Fortsetzung ablehnen."
      lateObjectionSource h.lessorMayRefuse,
   emit "death-continuation-court" "Wegen des Streits über die Fortsetzung entscheidet das Landwirtschaftsgericht auf Antrag."
      courtSource h.courtDecides,
   emit "general-continuation-excluded" "Gegenüber dieser Kündigung des Verpächters ist die Erbenfortsetzung nach § 595 ausgeschlossen."
      regularContinuationExcludedSource h.notice.barsGeneralContinuation]

def immediateFindings (f : ImmediateNoticeReview) : List (Branch String) :=
  let r := f.notice.link.lease
  let sources := match f.ground with
    | .arrears (.shorterThanYear ..) _ => [immediateSource,shortPeriodSource]
    | .arrears _ _ => [immediateSource,arrearsSource]
    | _ => [immediateSource]
  [branch "land-pacht-special-notice" "important-ground" "Ein für diese Landpacht einschlägiger wichtiger Grund zur fristlosen Kündigung besteht."
      r sources f.groundExists,
   branch "land-pacht-special-notice" "immediate-notice" "Die konkret geprüfte außerordentliche fristlose Kündigung ist wirksam."
      r sources f.stillEffective]

namespace Examples

open PachtContracts.Examples (review parcel)
open LandPachtUseChanges.Examples (link openBy)
open PachtEnding.Examples (civil)

private def r := {review with asOf := civil 2027 11 9,conclusion := .occurred (civil 2022 12 1),interval :=
  {review.interval with begins := .occurred (civil 2023 1 1),statusThrough := civil 2028 2 1}}
private def m := link "Sonderkündigung der Landpacht" r
private def dec (id actor recipient : String) (time : Moment) : Declaration :=
  ⟨id,⟨m.matter,actor,recipient,.occurred time,.yes⟩,.yes⟩
private def heirs := "Erbin Dagmar"
private def lessorNotice : PachtNotice := ⟨m,dec "K-594d" parcel.landlord heirs (civil 2027 6 15),civil 2028 1 1⟩
private def death : DeathNotice := {
  notice := lessorNotice, deceased := parcel.tenant, heirs, heirsRepresentedInThisNotice := .yes,
  tenantDied := .occurred (civil 2027 5 1),party := .lessor,knowledgeHolder := parcel.landlord,
  acquiredCertainKnowledge := .occurred (civil 2027 5 15),legalKnowledgeOfThisDeathByThisParty := .yes,
  place := some "Potsdam",holidays := [⟨(civil 2027 6 15).day,"Potsdam",.no⟩]}
private def heirsNotice : DeathNotice := {death with
  notice := {lessorNotice with notice := dec "K-ERBEN" heirs parcel.landlord (civil 2027 6 15)}
  party := .heirs
  knowledgeHolder := heirs}
private def response : HeirsResponse := ⟨death,.coheir "Bora" .yes .yes,
  dec "W-ERBEN" heirs parcel.landlord (civil 2027 9 30),dec "B-ERBEN" heirs parcel.landlord (civil 2027 9 30),
  ⟨m.matter,lessorNotice.effectiveEnd,(civil 2027 9 30).day,.yes⟩,.yes,"Landwirtschaftsgericht Potsdam",
  .occurred (civil 2027 10 12),heirs,.yes⟩
private def late := {response with reasons := dec "B-ERBEN" heirs parcel.landlord (civil 2027 10 1)}
private def withoutText := {response with objection := {response.objection with form := .no}}

private def n : PachtNotice := ⟨m,dec "K-594e" parcel.landlord parcel.tenant (civil 2027 11 8),civil 2027 11 8⟩
private def a : InstallmentArrears := ⟨m.matter,"Rate-4",4,.occurred (civil 2027 8 6),.occurred (civil 2027 8 7),
  1000,1000,.yes,.unknown⟩
private def b : InstallmentArrears := ⟨m.matter,"Rate-5",5,.occurred (civil 2027 9 6),.occurred (civil 2027 9 7),
  1200,800,.yes,.yes⟩
private def annual : ImmediateNoticeReview := ⟨n,.arrears (.annualOrLonger a .yes) .yes,.unknown,.no⟩
private def monthly : ImmediateNoticeReview := {annual with ground := .arrears (.shorterThanYear a b .yes .yes) .yes}
private def skipped : ImmediateNoticeReview := {annual with ground := .arrears (.shorterThanYear a {b with positionInSchedule := 6} .yes .yes) .yes}
private def partialPair (combined : Evidence) : ImmediateNoticeReview :=
  let earlier := {a with outstandingCentsAtNotice := 450,significantUnpaidPart := .no}
  let later := {b with outstandingCentsAtNotice := 500,significantUnpaidPart := .no}
  {annual with ground := .arrears (.shorterThanYear earlier later .yes combined) .yes}
private def exactThree : ImmediateNoticeReview := {annual with notice :=
  ⟨m,dec "K-594e-GRENZE" parcel.landlord parcel.tenant (civil 2027 11 7),civil 2027 11 7⟩}
private def health : ImmediateNoticeReview := ⟨
  ⟨m,dec "K-GESUNDHEIT" parcel.tenant parcel.landlord (civil 2027 11 8),civil 2027 11 8⟩,
  .seriousHealthRisk569 .yes,.yes,.unknown⟩

set_option maxHeartbeats 8500000
set_option maxRecDepth 8192

theorem deathNoticeUsesOwnKnowledgeAndQuarterEnd :
    death.eligible.established = true ∧ heirsNotice.eligible.established = true ∧
    death.barsGeneralContinuation.established = true ∧ heirsNotice.barsGeneralContinuation.established false = true ∧
    openBy {death with knowledgeHolder := heirs}.eligible = true ∧
    {death with notice := {lessorNotice with effectiveEnd := civil 2027 12 31}}.eligible.established false = true ∧
    ({death with
      acquiredCertainKnowledge := .occurred (civil 2027 5 14)
      holidays := [⟨(civil 2027 6 14).day,"Potsdam",.no⟩]}.eligible).established false = true ∧
    {death with notice := {lessorNotice with effectiveEnd := civil 2027 10 1}}.eligible.established false = true := by decide

theorem heirsObjectionNeedsProperManagementAndSeparateTimelyTextDeclarations :
    response.mayObject.established = true ∧ response.timely.established = true ∧ response.courtDecides.established = true ∧
    response.lessorMayRefuse.established false = true ∧ late.lessorMayRefuse.established = true ∧
    withoutText.textFormComplied.established false = true ∧ withoutText.lessorMayRefuse.established = true ∧
    {response with manager := .thirdParty "Nie beauftragt" .no .yes}.mayObject.established false = true ∧
    {response with noAgreementOnContinuation := .no}.courtDecides.established false = true := by decide

theorem arrearsRulesSeparateLongDurationFromSuccessiveDueDates :
    annual.stillEffective.established = true ∧ exactThree.stillEffective.established false = true ∧
    monthly.stillEffective.established = true ∧ skipped.stillEffective.established false = true ∧
    {annual with ground := .arrears (.annualOrLonger a .yes) .no}.initiallyEffective.established false = true ∧
    (partialPair .yes).stillEffective.established = true ∧ (partialPair .no).stillEffective.established false = true ∧
    openBy {monthly with ground := .arrears (.shorterThanYear a b .yes .unknown) .yes}.stillEffective = true ∧
    {monthly with promptSetoffEliminatedSameDebt := .yes}.initiallyEffective.established = true ∧
    {monthly with promptSetoffEliminatedSameDebt := .yes}.stillEffective.established false = true := by decide

theorem onlySelectedResidentialGroundsCorrespondAndOnlyForTheEntitledParty :
    health.stillEffective.established = true ∧ {health with ground := .otherResidentialRule}.groundExists.established false = true ∧
    {annual with ground := .seriousHealthRisk569 .yes,cureAccountedFor := .yes}.groundExists.established false = true ∧
    openBy {health with cureAccountedFor := .unknown}.stillEffective = true := by decide

private def row (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"LPSN-" ++ id,description,findings,r.asOf.tick?,[],[]⟩

def cases : List PackageCase := [
  row "TOD-KUENDIGUNG-VERPAECHTER" "Der Verpächter kündigt im Monat ab eigener Kenntnis und mit sechs Monaten Frist zum Quartalsende. Die Erben erheben fristgerecht einen in Textform begründeten Widerspruch." (deathFindings response),
  row "TOD-KUENDIGUNG-ERBEN" "Die Erbin kündigt schriftlich am letzten Tag ab ihrer eigenen Kenntnis zum folgenden zulässigen Quartalsende." (deathFindings {response with notice := heirsNotice}),
  row "TOD-KENNTNIS-FREMD" "In der Akte ist nur die Kenntnis der anderen Partei belegt."
    (deathFindings {response with notice := {death with knowledgeHolder := heirs}}),
  row "TOD-FRIST-ZU-KURZ" "Die Kündigung erfolgt zum Quartalsende, zwischen Zugang und Pachtende liegen aber weniger als sechs Monate."
    (deathFindings {response with notice := {death with notice := {lessorNotice with effectiveEnd := civil 2027 10 1}}}),
  row "UMSTAENDE-ZU-SPAET" "Der Widerspruch ist pünktlich. Die Mitteilung der Bewirtschaftungsumstände kommt einen Tag zu spät." (deathFindings late),
  row "WIDERSPRUCH-OHNE-TEXTFORM" "Die Erbin widerspricht nur mündlich und teilt die Bewirtschaftungsumstände in Textform mit." (deathFindings withoutText),
  row "KEIN-BEAUFTRAGTER" "Die genannte geeignete Person ist von den Erben nicht mit der Bewirtschaftung beauftragt."
    (deathFindings {response with manager := .thirdParty "Nicht beauftragt" .no .yes}),
  row "KEIN-STREIT" "Die Parteien haben sich über die Fortsetzung der Pacht geeinigt." (deathFindings {response with noAgreementOnContinuation := .no}),
  row "JAHRESPACHT-DREI-MONATE-UEBERSCHRITTEN" "Der rechtlich festgestellte Rückstand mit der Jahrespacht besteht länger als drei Monate." (immediateFindings annual),
  row "JAHRESPACHT-GENAU-DREI-MONATE" "Die Kündigung geht am letzten Tag des gesetzlich berechneten Dreimonatszeitraums zu." (immediateFindings exactThree),
  row "ZWEI-AUFEINANDERFOLGENDE-RATEN" "Für die kürzeren Zahlungsabschnitte ist an zwei aufeinanderfolgenden Terminen Verzug belegt. Der Gesamtrückstand ist rechtlich nicht unerheblich." (immediateFindings monthly),
  row "TEILRUECKSTAENDE-ZUSAMMEN-ERHEBLICH" "Zwei Rückstände an aufeinanderfolgenden Zahlungsterminen sind jeweils für sich unerheblich. Beide Beträge sind zusammen rechtlich nicht unerheblich."
    (immediateFindings (partialPair .yes)),
  row "TEILRUECKSTAENDE-ZUSAMMEN-UNERHEBLICH" "Die beiden aufeinanderfolgenden Rückstände sind auch zusammen rechtlich unerheblich."
    (immediateFindings (partialPair .no)),
  row "UEBERSPRUNGENER-TERMIN" "Zwischen den beiden rückständigen Positionen liegt ein weiterer Fälligkeitstermin." (immediateFindings skipped),
  row "AUFRECHNUNG" "Eine unverzüglich erklärte mögliche Aufrechnung befreit den Pächter von derselben kündigungserheblichen Schuld."
    (immediateFindings {monthly with promptSetoffEliminatedSameDebt := .yes}),
  row "GESUNDHEITSGEFAHR" "Eine erhebliche Gesundheitsgefahr bei Nutzung des Pachtgegenstands trägt nach entsprechender Prüfung die schriftliche Kündigung des Pächters." (immediateFindings health),
  row "NICHT-VERWIESENE-WOHNRAUMNORM" "Als ausschließlicher Grund wird der Rückstand mit einer Wohnraumsicherheit nach § 569 Absatz 2a angegeben."
    (immediateFindings {health with ground := .otherResidentialRule})]

end Examples

def package : Package := ⟨"land-pacht-special-notice","Kündigung bei Pächtertod und aus wichtigem Grund nach §§ 594d–594e BGB",Examples.cases⟩

end GermanLegalLean.BGB.LandPachtSpecialNotice
