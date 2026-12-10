import GermanLegalLean.Statutes.BGB.Form
import GermanLegalLean.Statutes.BGB.LeaseTermEndAndRenewal

namespace GermanLegalLean.BGB.LeaseContractForm

open LeaseObligationsAndRentReduction (LeaseRef LeaseContext Handover)
open LeaseTermEndAndRenewal (CivilOccurrence computedCutoff)
open PerformanceBreach (Occurrence)
open Obligations (Datum)
open AvoidanceGrounds (Moment)
open Deadlines (Date)

abbrev indefiniteSource := "bgb.550.1.long-lease-with-form-defect-deemed-indefinite"
abbrev earliestEndSource := "bgb.550.2.termination-no-earlier-than-year-after-handover"

private def fact (src label : String) (value : Evidence) : Guard := .fact label value [src]
private def gap (src label : String) : Guard := fact src label .unknown
private def emit (id : String) (refs : List String) (subject outcome : String) (g : Guard)
    (time : Option Tick := none) : Branch String :=
  ⟨"550-" ++ id, refs, subject, outcome, g, if g.established then time else none⟩

private def observed (event : Occurrence) (atTime : Tick) (src label : String) : Guard :=
  match event.established with
  | .yes => if event.name.isEmpty then gap src (label ++ " · Ereignisbezeichnung")
    else event.observed atTime label [src]
  | e => fact src label e

private def midnight (year : Std.Time.Year.Offset) (month : Std.Time.Month.Ordinal)
    (day : Std.Time.Day.Ordinal) : Tick :=
  (LeaseTermEndAndRenewal.startOfDayTick (Std.Time.PlainDate.ofYearMonthDayClip year month day)).getD 0

def reformStart : Tick := midnight 2025 1 1
def firstDayAfterTransition : Tick := midnight 2026 1 2

inductive Linkage where
  | residential
  | parcel (underSection578One : Evidence)
  | nonResidentialRooms (underSection578Two : Evidence)
  | providerRooms (underSection578Three : Evidence)
  | unresolved | disputed
  deriving Repr

def Linkage.corresponding (route : Linkage) (l : LeaseContext) : Guard :=
  let src := indefiniteSource
  let propertyKind (wanted : LeaseObligationsAndRentReduction.LeaseKind) :=
    if l.kind == wanted then fact src "Entsprechende Mietobjektklasse ist rechtlich belegt" l.identifiedKind
    else match l.kind with
      | .unresolved => gap src "Rechtlich einschlägige Mietobjektklasse"
      | .disputed => fact src "Mietobjektklasse ist streitig" .disputed
      | _ => fact src "Entsprechende Mietobjektklasse" (absentEvidence l.identifiedKind)
  match route with
  | .parcel proof => .all [propertyKind .otherProperty, fact src "Mietgrundstück fällt konkret unter § 578 Abs. 1 Satz 2" proof]
  | .nonResidentialRooms proof => .all [propertyKind .nonResidentialRooms, fact src "Mietverhältnis über andere Räume fällt konkret unter § 578 Abs. 2 Satz 1" proof]
  | .providerRooms proof => .all [.deny (l.residential src),
    fact src "Die konkret vermieteten Räume und der Trägervertrag fallen unter § 578 Abs. 3 Satz 1" proof]
  | .residential => .bottom
  | .unresolved => gap src "Anknüpfung an § 578 und konkrete Objektklasse"
  | .disputed => fact src "Anknüpfung an § 578 ist streitig" .disputed

structure LeaseOriginReview where
  lease : LeaseRef
  arose : Occurrence
  legalOriginOfThisTenancy : Evidence := .unknown
  deriving Repr

def LeaseOriginReview.beforeReform (r : LeaseOriginReview) (l : LeaseContext) (t : Tick) : Guard :=
  if r.lease != l.key then gap indefiniteSource "Rechtliches Entstehen gerade dieses Mietverhältnisses"
  else match r.arose.established, r.legalOriginOfThisTenancy with
  | .yes,.yes =>
    if r.arose.name.isEmpty then gap indefiniteSource "Bezeichnetes Ereignis der rechtlichen Entstehung"
    else if t < r.arose.atTime then fact indefiniteSource "Rechtliche Entstehung liegt nach dem Prüfzeitpunkt des bestehenden Mietverhältnisses" .disputed
    else .all [observed r.arose t indefiniteSource "Tatsächlicher Eintritt des rechtlich zugeordneten Mietverhältnisses",
      .check "Rechtlich maßgebliche Entstehung fällt vor den 1. Januar 2025" (r.arose.atTime < reformStart)]
  | .disputed,_ | _,.disputed => fact indefiniteSource "Rechtlich maßgebliche Entstehung ist streitig" .disputed
  | _,_ => gap indefiniteSource "Zeitpunkt, in dem dieses Mietverhältnis rechtlich entstanden ist"

structure LeaseChange where
  lease : LeaseRef
  agreed : Occurrence
  legallyAChangeOfThisLease : Evidence := .unknown
  deriving Repr

def LeaseChange.triggers (c : LeaseChange) (l : LeaseContext) (t : Tick) : Guard :=
  if c.lease != l.key then gap indefiniteSource "Änderungsvereinbarung für dieses Mietverhältnis"
  else if c.agreed.established == .yes && l.formation.established == .yes &&
      c.agreed.atTime ≤ t && l.formation.atTime ≤ t &&
      !c.agreed.name.isEmpty && c.agreed.name == l.formation.name then
    fact indefiniteSource "Vertragsschluss und spätere Änderung sind unter derselben Ereigniskennung erfasst" .disputed
  else .all [observed c.agreed t indefiniteSource "Konkret vereinbarte Änderung dieses Vertrags",
    fact indefiniteSource "Die Parteien trafen rechtlich eine maßgebliche Änderung desselben Mietverhältnisses"
      c.legallyAChangeOfThisLease,
    if c.agreed.established == .yes then
      .check "Vereinbarung der Änderung ab dem 1. Januar 2025" (reformStart ≤ c.agreed.atTime)
    else gap indefiniteSource "Zeitpunkt der konkret festgestellten Änderungsvereinbarung"]

structure ChangeDossier where
  lease : LeaseRef
  auditedThrough : Tick
  changes : List LeaseChange := []
  comprehensive : Evidence := .unknown
  deriving Repr

def ChangeDossier.laterChange (d : ChangeDossier) (l : LeaseContext) (t : Tick) : Guard :=
  if d.lease != l.key then gap indefiniteSource "Änderungsakte für dieses Mietverhältnis"
  else .any (d.changes.map (·.triggers l t) ++ [fact indefiniteSource "Weitere einschlägige Änderungsvereinbarung möglich"
    (if t ≤ d.auditedThrough && d.auditedThrough ≤ l.asOf then absentEvidence d.comprehensive else .unknown)])

structure FormRegimeReview where
  lease : LeaseContext
  legallyRelevantAt : Tick
  applicableTimeConfirmed : Evidence := .unknown
  linkage : Linkage
  origin : Option LeaseOriginReview := none
  changes : Option ChangeDossier := none
  deriving Repr

def FormRegimeReview.applicable (r : FormRegimeReview) : Guard := .all [
  (match r.lease.formation.established with
  | .yes => r.lease.contract r.legallyRelevantAt indefiniteSource
  | .no => .bottom
  | e => fact indefiniteSource "Rechtlicher Abschluss dieses Mietvertrags" e),
  fact indefiniteSource "Zeitpunkt ist für gerade diese Formfrage rechtlich maßgeblich" r.applicableTimeConfirmed,
  if reformStart ≤ r.legallyRelevantAt then .top
  else gap indefiniteSource "Formvorschriften für einen Zeitpunkt vor dem geprüften Übergangszeitraum"]

def FormRegimeReview.textFormNow (r : FormRegimeReview) : Guard :=
  let atTime := r.legallyRelevantAt
  if firstDayAfterTransition ≤ atTime then .top
  else .any [
    (match r.origin with
    | some origin => .deny (origin.beforeReform r.lease atTime)
    | none => gap indefiniteSource "Zeitliche Einordnung des Entstehens nach Art. 229 § 70 Abs. 1 EGBGB"),
    (match r.changes with
    | some change => change.laterChange r.lease atTime
    | none => gap indefiniteSource "Bis zur Formprüfung vereinbarte einschlägige Änderung nach Art. 229 § 70 Abs. 1 Satz 2 EGBGB")]

def FormRegimeReview.requiredWriting (r : FormRegimeReview) : Guard := .all [r.applicable,
  match r.linkage with
  | .residential => r.lease.residential indefiniteSource
  | .unresolved => gap indefiniteSource "Grenze zwischen unmittelbarer Schriftform und entsprechender Textform"
  | .disputed => fact indefiniteSource "Einschlägige Formgrundlage ist streitig" .disputed
  | route => .all [route.corresponding r.lease,.deny r.textFormNow]]

def FormRegimeReview.requiredText (r : FormRegimeReview) : Guard :=
  .all [r.applicable,r.linkage.corresponding r.lease,r.textFormNow]

structure TermDays where
  startsOn : Date
  firstDayOutsideTerm : Date
  deriving Repr

structure TermReview where
  lease : LeaseRef
  assessedAt : Tick
  term : Datum TermDays := .unknown
  partiesLegallyFixedThisPeriod : Evidence := .unknown
  deriving Repr

def TermReview.exceedsOneYear (p : TermReview) (r : FormRegimeReview) : Guard :=
  if p.lease != r.lease.key || p.assessedAt != r.legallyRelevantAt then
    gap indefiniteSource "Rechtlich bindende Dauer gerade dieses Mietvertrags zu diesem Zeitpunkt"
  else .all [fact indefiniteSource "Geprüfte kalendarische Mietdauer ist für genau diese Abrede rechtlich verbindlich"
     p.partiesLegallyFixedThisPeriod,
    p.term.checked "Belegter Beginn und Ende der vereinbarten Dauer mit Tagesgrenzen" [indefiniteSource] fun span =>
      match (Deadlines.evaluate .statute (.period span.startsOn .dayStart (.years 1) .other)).firstAfter? with
      | none => gap indefiniteSource "Berechenbare Jahresgrenze der kalendarisch vereinbarten Mietzeit"
      | some afterYear => .all [.check "Der fest vereinbarte Zeitraum hat Anfang und folgendes Ende"
            ((compare span.startsOn span.firstDayOutsideTerm).isLT),
          .check "Verbindliche Mietdauer übersteigt ein Kalenderjahr" ((compare afterYear span.firstDayOutsideTerm).isLT)]]

inductive FormDossier where
  | checkedContract (lease : LeaseRef) (time : Tick) (record : Form.Facts) (essentialTermsAndAddendaCovered : Evidence)
  | noCompliantDocumentation (lease : LeaseRef) (time : Tick) (writingMissing : Evidence) (textMissing : Evidence)
  | unresolved | disputed
  deriving Repr

def FormDossier.holdsAs (d : FormDossier) (r : FormRegimeReview) (kind : Form.FormKind) : Guard :=
  match d with
  | .checkedContract key t record contents =>
      if key != r.lease.key || t != r.legallyRelevantAt then
        gap indefiniteSource "Formbeleg genau zu diesem Vertrag und maßgeblichen Prüfzeitpunkt"
      else if !record.declarations.isContract then gap indefiniteSource "Beleg zu beiden Erklärungen des Mietvertrags"
      else .all [fact indefiniteSource "Alle für die Formfrage rechtlich einschlägigen Vertragsinhalte und Nachträge werden abgedeckt" contents,
        Form.normForm {subject := r.lease.key.subject, kind, origin := .statutory, facts := record}]
  | .noCompliantDocumentation key t writingMissing textMissing =>
      if key != r.lease.key || t != r.legallyRelevantAt then gap indefiniteSource "Formprüfung genau dieses Mietvertrags"
      else fact indefiniteSource "Einhaltung der gesetzlich zugeordneten Form nach vollständig geprüftem Aktenstand"
        (absentEvidence (if kind == .written then writingMissing else textMissing))
  | .unresolved => gap indefiniteSource "Form des konkret vereinbarten Mietvertrags"
  | .disputed => fact indefiniteSource "Form des konkret vereinbarten Mietvertrags ist streitig" .disputed

structure LeaseFormReview where
  regime : FormRegimeReview
  duration : TermReview
  file : FormDossier
  deriving Repr

def LeaseFormReview.formDefect (f : LeaseFormReview) : Guard := .any [
  .all [f.regime.requiredWriting, .deny (f.file.holdsAs f.regime .written)],
  .all [f.regime.requiredText, .deny (f.file.holdsAs f.regime .text)]]

def LeaseFormReview.deemedIndefinite (f : LeaseFormReview) : Guard :=
  .all [f.duration.exceedsOneYear f.regime, f.formDefect]

structure AssessedEnd where
  lease : LeaseRef
  termination : String
  effectiveAt : Datum Tick := .unknown
  legallyMeaningfulEndDateForThisTermination : Evidence := .unknown
  deriving Repr

structure MinimumEndReview where
  handover : Handover
  datedHandover : CivilOccurrence
  proposedEnd : Option AssessedEnd := none
  deriving Repr

def MinimumEndReview.handoverMatches (m : MinimumEndReview) (f : LeaseFormReview) : Guard :=
  if m.handover.lease != f.regime.lease.key || m.handover.item != f.regime.lease.key.thing then
    gap earliestEndSource "Überlassung dieser Mietsache im konkret bezeichneten Mietverhältnis"
  else match m.handover.event.established, m.datedHandover.event.established with
  | .yes,.yes => .all [m.handover.qualified f.regime.lease f.regime.legallyRelevantAt earliestEndSource,
     .check "Akte und Fristenkalender verwenden dasselbe Überlassungsereignis"
       (m.handover.event.atTime == m.datedHandover.event.atTime && m.handover.event.name == m.datedHandover.event.name),
     m.datedHandover.verifiedThrough f.regime.legallyRelevantAt earliestEndSource "Tatsächliche Überlassung dieser Mietsache"]
  | .disputed,_ | _,.disputed => fact earliestEndSource "Maßgebliches Überlassungsereignis ist streitig" .disputed
  | .no,_ | _,.no => .bottom
  | _,_ => gap earliestEndSource "Rechtlich maßgebliches tatsächliches Überlassungsereignis"

def MinimumEndReview.earliestEnd (m : MinimumEndReview) (f : LeaseFormReview) : Option Tick := do
  if f.deemedIndefinite.established && (m.handoverMatches f).established then
    computedCutoff m.datedHandover.civil.day (.years 1) .other
  else none

def MinimumEndReview.earlyEnd (m : MinimumEndReview) (f : LeaseFormReview) : Guard := .all [
  f.deemedIndefinite,m.handoverMatches f,
  match m.proposedEnd,m.earliestEnd f with
  | some p,some anniversary =>
    if p.lease != f.regime.lease.key || p.termination.isEmpty then
      gap earliestEndSource "Kündigungsbeleg genau zu diesem Mietverhältnis"
    else .all [fact earliestEndSource "Belegter Beendigungstermin ist für genau diesen Kündigungsversuch rechtlich maßgeblich"
        p.legallyMeaningfulEndDateForThisTermination,
      p.effectiveAt.checked "Genauer beabsichtigter Beendigungszeitpunkt" [earliestEndSource]
        fun proposed => .check "Beabsichtigtes Vertragsende liegt vor dem Ablauf des Überlassungsjahres" (proposed < anniversary)]
  | _,none => gap earliestEndSource "Ablauf eines Jahres nach der tatsächlichen Überlassung"
  | none,_ => gap earliestEndSource "Beabsichtigter Kündigungstermin für dieses Mietverhältnis"]

def LeaseFormReview.findings (f : LeaseFormReview) (ending : Option MinimumEndReview := none) : List (Branch String) :=
  let l := f.regime.lease.key.subject
  let t := f.regime.legallyRelevantAt
  [emit "written-form-regime" [indefiniteSource] l "Für den auf längere Zeit geschlossenen Mietvertrag ist hier gesetzliche Schriftform maßgeblich."
    (.all [f.duration.exceedsOneYear f.regime,f.regime.requiredWriting]) (some t),
   emit "text-form-regime-via-section-578" [indefiniteSource] l "Bei der geprüften entsprechenden Anwendung nach § 578 ist die maßgebliche Form Textform."
    (.all [f.duration.exceedsOneYear f.regime,f.regime.requiredText]) (some t),
   emit "term-deemed-indefinite" [indefiniteSource] l
    "Der über ein Jahr vereinbarte Mietvertrag gilt wegen des festgestellten Formmangels für unbestimmte Zeit."
    f.deemedIndefinite (some t)] ++
  match ending with
  | none => []
  | some m =>
    [emit "year-after-delivery-earliest-effective-end" [earliestEndSource,Deadlines.eventSource,Deadlines.monthsSource] l
      "Die Kündigung ist aufgrund dieser Vorschrift frühestens zum Ablauf eines Jahres nach der Überlassung zulässig."
      (.all [f.deemedIndefinite,m.handoverMatches f,
        match m.earliestEnd f with | some _ => .top | none => gap earliestEndSource "Kalendarischer Ablauf der Wartezeit"])
      (m.earliestEnd f),
     emit "early-termination-end-precluded" [earliestEndSource] l
      "Die Kündigung ist zum konkret vorgeschlagenen früheren Termin nach dieser Wartezeitregel nicht zulässig."
      (m.earlyEnd f) (m.proposedEnd >>= (·.effectiveAt.value?))]

namespace Examples

private def date (y : Std.Time.Year.Offset) (m : Std.Time.Month.Ordinal) (d : Std.Time.Day.Ordinal) : Date :=
  Std.Time.PlainDate.ofYearMonthDayClip y m d

private def atDate (label : String) (y : Std.Time.Year.Offset) (m : Std.Time.Month.Ordinal) (d : Std.Time.Day.Ordinal) : CivilOccurrence :=
  let civil : Moment := ⟨date y m d,0⟩
  ⟨⟨label,civil.tick?.getD 0,.yes⟩,civil⟩

private def ref : LeaseRef := ⟨"Vertrag T61", "Räume E", "Sabine", "Aylin"⟩
private def home : LeaseContext := ⟨ref,(atDate "Vertragsabschluss" 2024 12 22).event,
  ⟨midnight 2025 2 1,none,midnight 2027 2 1,.yes⟩,midnight 2027 2 1,.residential,.yes,.yes,.yes⟩
private def otherRooms : LeaseContext := {home with kind := .nonResidentialRooms}
private def parcel : LeaseContext := {home with kind := .otherProperty}
private def late : Tick := midnight 2026 1 2
private def lastTransition : Tick := midnight 2026 1 1
private def homeRegime : FormRegimeReview := ⟨home,late,.yes,.residential,none,none⟩
private def oldOrigin : LeaseOriginReview := ⟨ref,(atDate "Mietverhältnis entstanden" 2024 12 22).event,.yes⟩
private def absentChanges (t : Tick) : ChangeDossier := ⟨ref,t,[],.yes⟩
private def oldOffice (t : Tick) : FormRegimeReview := ⟨otherRooms,t,.yes,.nonResidentialRooms .yes,
  some oldOrigin,some (absentChanges t)⟩
private def textDeclaration : Form.DeclarationFacts := {
  actualDocument := .no, actualElectronicDocument := .no, readable := .yes, declarantNamed := .yes,
  declarationOnMedium := .yes, personallyAddressed := .yes, sufficientlyAccessibleRetention := .yes,
  unchangedReproduction := .yes }
private def signed : Form.DeclarationFacts := {textDeclaration with actualDocument := .yes, handwrittenNameSignature := .yes}
private def plainText : Form.Facts := {
  declarations := .bilateral textDeclaration textDeclaration,
  jointNotarialRecording := .no, recordedOffer := .no, judicialSettlement := .no }
private def inWriting : Form.Facts := {plainText with declarations := .bilateral signed signed, samePaperDocument := .yes}
private def duration (t : Tick) : TermReview := ⟨ref,t,.found ⟨date 2025 2 1,date 2027 2 1⟩,.yes⟩
private def withForm (r : FormRegimeReview) (form : Form.Facts := plainText) : LeaseFormReview := ⟨r,duration r.legallyRelevantAt,
  .checkedContract ref r.legallyRelevantAt form .yes⟩
private def noForm (r : FormRegimeReview) : LeaseFormReview := ⟨r,duration r.legallyRelevantAt,
  .noCompliantDocumentation ref r.legallyRelevantAt .yes .yes⟩
private def delivery := atDate "Räume tatsächlich überlassen" 2025 10 10
private def early : MinimumEndReview := ⟨⟨ref,ref.thing,delivery.event,.yes⟩,delivery,
  some ⟨ref,"Kündigung N",.found (midnight 2026 10 10),.yes⟩⟩
private def firstPermitted : MinimumEndReview := {early with proposedEnd := some ⟨ref,"Kündigung N",.found (midnight 2026 10 11),.yes⟩}
private def change : LeaseChange := ⟨ref,(atDate "Änderung im Übergangszeitraum vereinbart" 2025 5 1).event,.yes⟩
private def changedOffice (t : Tick) : FormRegimeReview := {oldOffice t with changes := some ⟨ref,t,[change],.yes⟩}
private def unknownOrigin : LeaseOriginReview := ⟨ref,(atDate "Nur vorgemerkter Zeitpunkt" 2025 5 1).event,.unknown⟩
private def newOffice : FormRegimeReview := {oldOffice (midnight 2025 9 1) with origin := some ⟨ref,(atDate "Neues Mietverhältnis" 2025 2 1).event,.yes⟩}
private def exactlyYear (t : Tick) : TermReview := ⟨ref,t,.found ⟨date 2025 2 1,date 2026 2 1⟩,.yes⟩
private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def afterReview : LeaseOriginReview := ⟨ref,(atDate "Spätere rechtliche Entstehung" 2026 1 3).event,.yes⟩
private def foreignLease : LeaseRef := {ref with contract := "Fremder Vertrag"}
private def foreignChanges : ChangeDossier := ⟨ref,lastTransition,[{change with lease := foreignLease}],.yes⟩
private def collidingChanges : ChangeDossier := ⟨ref,lastTransition,[{change with agreed.name := home.formation.name}],.yes⟩
private def openDelivery : MinimumEndReview := {early with handover :=
  {early.handover with event := ⟨"Zeitmarke ohne Handlung",midnight 2026 6 1,.unknown⟩}}
private def foreignEnd : MinimumEndReview :=
  {early with proposedEnd := some ⟨foreignLease,"Kündigung N",.found (midnight 2026 10 10),.yes⟩}

theorem textAloneDiffersFromWrittenFormAndExactOneYearDoesNotTriggerFiction :
    (withForm homeRegime).deemedIndefinite.established = true ∧
    (withForm homeRegime inWriting).deemedIndefinite.established false = true ∧
    ({withForm homeRegime with duration := exactlyYear late} : LeaseFormReview).deemedIndefinite.established false = true ∧
    (withForm (oldOffice late)).deemedIndefinite.established false = true ∧
    (noForm {oldOffice late with lease := parcel, linkage := .parcel .yes}).deemedIndefinite.established = true := by decide

theorem transitionUsesInclusiveLastDayAndActuallyAgreedChange :
    (oldOffice lastTransition).requiredWriting.established = true ∧
    (withForm (oldOffice lastTransition)).deemedIndefinite.established = true ∧
    (oldOffice (midnight 2026 1 2)).requiredText.established = true ∧
    (changedOffice (midnight 2025 4 30)).requiredWriting.established = true ∧
    (changedOffice (midnight 2025 5 1)).requiredText.established = true ∧
    newOffice.requiredText.established = true := by decide

theorem uncertainOriginAndForeignChangeDoNotSwitchTheRequiredForm :
    openGuard (({oldOffice lastTransition with origin := some unknownOrigin} : FormRegimeReview).requiredText) = true ∧
    openGuard (({oldOffice lastTransition with origin := some afterReview} : FormRegimeReview).requiredText) = true ∧
    openGuard (({changedOffice lastTransition with changes := some foreignChanges} : FormRegimeReview).requiredText) = true ∧
    openGuard (({changedOffice lastTransition with changes := some collidingChanges} : FormRegimeReview).requiredText) = true ∧
    openGuard (({withForm homeRegime with file := .unresolved} : LeaseFormReview).deemedIndefinite) = true := by decide

theorem terminationDelayStartsAtActualDeliveryAndBindsTheSpecifiedEnd :
    early.earliestEnd (withForm homeRegime) = some (midnight 2026 10 11) ∧
    (early.earlyEnd (withForm homeRegime)).established = true ∧
    (firstPermitted.earlyEnd (withForm homeRegime)).established false = true ∧
    early.earliestEnd (withForm homeRegime inWriting) = none ∧
    openGuard (openDelivery.earlyEnd (withForm homeRegime)) = true ∧
    openGuard (foreignEnd.earlyEnd (withForm homeRegime)) = true := by decide

private def demo (id description : String) (f : LeaseFormReview) (ending : Option MinimumEndReview := none) : PackageCase :=
  ⟨"LF-" ++ id,description,f.findings ending,some f.regime.legallyRelevantAt,[],[]⟩

def cases : List PackageCase := [
  demo "WOHNRAUM-NUR-TEXTFORM" "Zwei Jahre Wohnraummiete stehen in lesbaren, dauerhaft speicherbaren Erklärungen ohne Schriftform."
    (withForm homeRegime),
  demo "WOHNRAUM-SCHRIFTFORM-EINGEHALTEN" "Beide Parteien haben die inhaltlich vollständige Urkunde eigenhändig unterschrieben."
    (withForm homeRegime inWriting),
  demo "GENAU-EIN-MIETJAHR" "Die rechtlich abgrenzbare Tagesdauer entspricht genau einem Jahr."
    {withForm homeRegime with duration := exactlyYear late},
  demo "WOHNRAUM-FORMBELEG-OFFEN" "Der für diesen längerfristigen Wohnraumvertrag einschlägige Formbeleg bleibt offen."
    {withForm homeRegime with file := .unresolved},
  demo "ALTVERTRAG-AM-LETZTEN-UEBERGANGSTAG" "Das gewerbliche Altverhältnis wurde rechtlich vor 2025 begründet und bis zum letzten Übergangstag nicht geändert."
    (withForm (oldOffice lastTransition)),
  demo "ALTVERTRAG-NACH-UEBERGANG" "Am ersten Tag nach dem Übergang ist derselbe Textbeleg durchgeprüft."
    (withForm (oldOffice late)),
  demo "ALTVERTRAG-WIRKSAME-AENDERUNG" "Die Parteien trafen im Mai 2025 eine rechtlich maßgebliche Vertragsänderung."
    (withForm (changedOffice (midnight 2025 5 1))),
  demo "NEUVERTRAG-ALS-GEWERBERAUM" "Das die Räume betreffende Mietverhältnis entstand erst nach dem Reformtag."
    (withForm newOffice),
  demo "GRUNDSTUECK-OHNE-TEXTFORM" "Die Mietdauer für ein Grundstück ist auf mehr als ein Jahr festgelegt. Die verfügbare Dokumentation wahrt die Textform nachweislich nicht."
    (noForm {oldOffice late with lease := parcel, linkage := .parcel .yes}),
  demo "ALTVERTRAG-ENTSTEHEN-OFFEN" "Der zur Formfrage maßgebliche rechtliche Ursprung des gewerblichen Mietverhältnisses bleibt während der Übergangszeit ungeklärt."
    (withForm {oldOffice lastTransition with origin := some unknownOrigin}),
  demo "WARTESCHUTZ-VOR-UEBERLASSUNGSJAHRESENDE" "Wegen verspäteter tatsächlicher Überlassung fällt das vorgeschlagene Kündigungsende vor den gesetzlichen Ablauf eines Jahres."
    (withForm homeRegime) (some early),
  demo "WARTESCHUTZ-JAHRESABLAUF" "Der vorgeschlagene Endtermin liegt genau am ersten Zeitpunkt nach dem Überlassungsjahr. Sonstige Voraussetzungen bleiben unabhängig."
    (withForm homeRegime) (some firstPermitted),
  demo "WARTESCHUTZ-TATSAECHLICHE-UEBERLASSUNG-OFFEN" "Die rechtlich eindeutige Überlassung der beurteilten Mietsache fehlt."
    (withForm homeRegime) (some {early with handover := {early.handover with deliveredByLandlordToThisTenant := .unknown}})]

end Examples

def package : Package := ⟨"lease-contract-form", "Mietvertragsform und Kündigungssperre nach § 550 BGB", Examples.cases⟩

end GermanLegalLean.BGB.LeaseContractForm
