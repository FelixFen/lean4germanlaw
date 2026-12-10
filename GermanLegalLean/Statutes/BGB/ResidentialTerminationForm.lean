import GermanLegalLean.Statutes.BGB.ResidentialLeaseScope
import GermanLegalLean.Statutes.BGB.LeaseNoticeEvidence
import GermanLegalLean.Statutes.BGB.Form

namespace GermanLegalLean.BGB.ResidentialTerminationForm

open LeaseObligationsAndRentReduction (LeaseRef LeaseContext)
open PerformanceBreach (Occurrence)
open LeaseNoticeEvidence (Access)

abbrev writtenSource := "bgb.568.1.1.residential-termination-requires-written-form"
abbrev warningSource := "bgb.568.2.1.landlord-should-give-timely-objection-information"

def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]
def gap (source label : String) : Guard := fact source label .unknown

def emit (id : String) (sources : List String) (subject result : String) (test : Guard)
    (when : Option Tick := none) : Branch String :=
  ⟨id,sources,subject,result,test,if test.established then when else none⟩

structure Notice where
  lease : LeaseRef
  formationAt : Tick
  made : Occurrence
  partyGivingNotice : String
  otherParty : String
  lawfullyAttributedToTerminatingParty : Evidence := .unknown
  terminatesThisLease : Evidence := .unknown
  form : Form.Facts := {}
  deriving Repr

def Notice.bound (n : Notice) (l : LeaseContext) (asOf : Tick) (src : String) : Guard := .all [
  l.contract n.made.atTime src,
  l.residential src,
  .check "Die einseitige Kündigung ist genau dem Wohnraummietvertrag und den beteiligten Vertragsparteien zugeordnet"
    (n.lease == l.key && n.formationAt == l.formation.atTime && !n.made.name.isEmpty &&
      ((n.partyGivingNotice == l.key.landlord && n.otherParty == l.key.tenant) ||
       (n.partyGivingNotice == l.key.tenant && n.otherParty == l.key.landlord))),
  n.made.observed asOf "Diese konkrete Kündigung wurde abgegeben" [src],
  fact src "Die Erklärung stammt rechtlich von der kündigenden Partei oder ihrer Vertretung" n.lawfullyAttributedToTerminatingParty,
  fact src "Die Erklärung ist auf die Beendigung dieses Mietverhältnisses gerichtet" n.terminatesThisLease]

def Notice.meetsWrittenForm (n : Notice) (l : LeaseContext) (asOf : Tick) : Guard := .all [
  n.bound l asOf writtenSource,
  .check "Die Formerklärung ist als einseitige Kündigung erfasst" !n.form.declarations.isContract,
  Form.writtenForm n.form]

def Notice.finding (n : Notice) (l : LeaseContext) (asOf : Tick) : Branch String :=
  emit "568-written-termination" [writtenSource] (l.key.subject ++ " · " ++ n.made.name)
    "Die Kündigung dieses Wohnraummietverhältnisses wahrt die gesetzliche Schriftform."
    (n.meetsWrittenForm l asOf) (some n.made.atTime)

structure ObjectionWarning where
  lease : LeaseRef
  formationAt : Tick
  notice : String
  declaration : Occurrence
  access : Option Access := none
  issuedForLandlord : Evidence := .unknown
  explainsPossibility : Evidence := .unknown
  explainsApplicableForm : Evidence := .unknown
  explainsApplicableDeadline : Evidence := .unknown
  lastTimelyReceiptAt : Option Tick := none
  timelinessStandardForThisNoticeVerified : Evidence := .unknown
  deriving Repr

def Notice.objectionWarningDue (n : Notice) (s : ResidentialLeaseScope.Review) (asOf : Tick)
    (tenantMayExerciseRightInThisCase : Evidence) : Guard := .all [
  n.bound s.lease asOf warningSource,
  .check "Anwendungsbereich des Hinweises wird auf den konkreten Zeitpunkt der Vermieterkündigung bezogen"
    (n.partyGivingNotice == s.lease.key.landlord && s.atTime == n.made.atTime),
  s.withinForProvision .objectionNotice,
  fact warningSource "Der gesetzliche Härtewiderspruch ist bei dieser konkreten Kündigung eröffnet"
    tenantMayExerciseRightInThisCase]

def ObjectionWarning.assigned (w : ObjectionWarning) (n : Notice) (l : LeaseContext)
    (asOf : Tick) : Guard := .all [
  .check "Hinweis, Kündigung und Wohnraummietvertrag sind genau einander zugeordnet"
    (w.lease == l.key && w.formationAt == l.formation.atTime && w.notice == n.made.name &&
      !w.declaration.name.isEmpty && l.formation.atTime ≤ w.declaration.atTime),
  w.declaration.observed asOf "Der hierzu konkret bezeichnete Hinweis wurde erteilt" [warningSource],
  fact warningSource "Der Hinweis stammt rechtlich vom Vermieter" w.issuedForLandlord]

def ObjectionWarning.timelyAndComplete (w : ObjectionWarning) (n : Notice) (s : ResidentialLeaseScope.Review)
    (asOf : Tick) (tenantMayExerciseRightInThisCase : Evidence) : Guard :=
  let (received,atTime) := Access.recorded w.access w.declaration.name s.lease.key.tenant asOf warningSource
  let issuedAt := w.access.map fun
    | .assessed verification => verification.stamp.madeAt
    | .fromReceipt original => original.madeAt
  .all [n.objectionWarningDue s asOf tenantMayExerciseRightInThisCase,
    w.assigned n s.lease asOf,received,
    fact warningSource "Der Hinweis erklärt die Möglichkeit des Härtewiderspruchs" w.explainsPossibility,
    fact warningSource "Der Hinweis erklärt die gesetzlich maßgebliche Form des Widerspruchs" w.explainsApplicableForm,
    fact warningSource "Der Hinweis erklärt die für diese Kündigung geltende Widerspruchsfrist" w.explainsApplicableDeadline,
    fact warningSource "Der letzte rechtzeitige Zugang dieses Hinweises ist fallbezogen bestimmt" w.timelinessStandardForThisNoticeVerified,
    match atTime,w.lastTimelyReceiptAt with
    | some performed,some last =>
      if issuedAt == some w.declaration.atTime then
        .check "Der konkret zugeordnete Hinweis ging rechtzeitig zu"
          (w.declaration.atTime ≤ performed && performed ≤ last)
      else fact warningSource "Die Abgabe des Hinweises und der Zugangsbeleg nennen unterschiedliche Zeitpunkte" .disputed
    | _,_ => gap warningSource "Zugang und maßgebliche Zeitgrenze für den vollständigen Hinweis"]

def Notice.warningFindings (n : Notice) (s : ResidentialLeaseScope.Review) (asOf : Tick)
    (tenantMayExerciseRightInThisCase : Evidence) (w : Option ObjectionWarning := none) : List (Branch String) :=
  let subject := s.lease.key.subject ++ " · " ++ n.made.name
  [emit "568-landlord-should-inform" [warningSource] subject
    "Der Vermieter soll rechtzeitig auf Möglichkeit, Form und Frist des Härtewiderspruchs hinweisen."
    (n.objectionWarningDue s asOf tenantMayExerciseRightInThisCase) (some n.made.atTime)] ++
  w.toList.map (fun hint => emit "568-timely-complete-warning" [warningSource] subject
    "Der Mietpartei ging ein rechtzeitiger und vollständiger Hinweis zum Härtewiderspruch zu."
    (hint.timelyAndComplete n s asOf tenantMayExerciseRightInThisCase))

namespace Examples

private def lease : LeaseContext := ⟨⟨"W199","Wohnung 3, Parkgasse 16","Edna Keller","Till Korn"⟩,
  ⟨"Vertrag W199",100,.yes⟩,⟨110,none,800,.yes⟩,800,.residential,.yes,.yes,.yes⟩
private def signed : Form.Facts := {declarations := .single {actualDocument := .yes,handwrittenNameSignature := .yes}}
private def textOnly : Form.Facts := {
  declarations := .single {
    actualDocument := .yes
    handwrittenNameSignature := .no
    certifiedPaperSignature := .no
    certifiedPaperMark := .no
    actualElectronicDocument := .no
    readable := .yes
    declarantNamed := .yes
    declarationOnMedium := .yes
    personallyAddressed := .yes
    sufficientlyAccessibleRetention := .yes
    unchangedReproduction := .yes}
  electronicReplacementExcluded := .no
  jointNotarialRecording := .no
  judicialSettlement := .no}
private def n : Notice := ⟨lease.key,100,⟨"Kündigung Q27",400,.yes⟩,lease.key.landlord,lease.key.tenant,.yes,.yes,signed⟩
private def scope : ResidentialLeaseScope.Review := ⟨lease,400,⟨none,.yes⟩,⟨none,.yes⟩,⟨none,.yes⟩,⟨none,.yes⟩⟩
private def shortUse : ResidentialLeaseScope.Review := {scope with temporary := ⟨some ⟨⟨lease.key,400⟩,.yes⟩,.yes⟩}
private def receipt (t : Tick) : Access := .assessed ⟨"Hinweis R7",lease.key.tenant,⟨400,t,.yes,.yes⟩,.yes⟩
private def warning : ObjectionWarning := ⟨lease.key,100,n.made.name,⟨"Hinweis R7",400,.yes⟩,
  some (receipt 401),.yes,.yes,.yes,.yes,some 430,.yes⟩

set_option maxHeartbeats 5000000

theorem written_form_and_the_objection_hint_answer_distinct_questions :
    let conflicting := {warning with declaration := {warning.declaration with atTime := 399}}
    let timing := conflicting.timelyAndComplete n scope 800 .yes
    (n.meetsWrittenForm lease 800).established = true ∧
    ({n with form := textOnly}.meetsWrittenForm lease 800).established false = true ∧
    (warning.timelyAndComplete n scope 800 .yes).established = true ∧
    ({warning with access := some (receipt 431)}.timelyAndComplete n scope 800 .yes).established false = true ∧
    ({warning with explainsApplicableForm := .no}.timelyAndComplete n scope 800 .yes).established false = true ∧
    (!timing.established && !timing.established false) = true ∧
    (n.objectionWarningDue shortUse 800 .yes).established false = true ∧
    (n.objectionWarningDue scope 800 .no).established false = true := by decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"RTF-" ++ id,description,findings,some 800,[],[]⟩

def cases : List PackageCase := [
  demo "SCHRIFTFORM" "Der Wohnraummietvertrag wird mit einem eigenhändig unterschriebenen Schriftstück gekündigt."
    [n.finding lease 800],
  demo "NUR-TEXTFORM" "Die Erklärung wurde nur in Textform und ohne gesetzlich zugelassenen Ersatz der Schriftform abgegeben."
    [{n with form := textOnly}.finding lease 800],
  demo "RECHTZEITIGER-HINWEIS" "Im Anwendungsbereich des Härtewiderspruchs wurde der vollständige Hinweis zur konkreten Vermieterkündigung rechtzeitig zugestellt."
    (n.warningFindings scope 800 .yes (some warning)),
  demo "HINWEIS-VERSPAETET" "Der vollständige Hinweis wurde erst nach dem rechtlich maßgeblichen Zeitpunkt zugestellt."
    (n.warningFindings scope 800 .yes (some {warning with access := some (receipt 431)})),
  demo "NUR-VORUEBERGEHENDER-GEBRAUCH" "Die Wohnung wurde ausschließlich zum vorübergehenden Gebrauch vermietet."
    (n.warningFindings shortUse 800 .yes)
]

end Examples

def package : Package := ⟨"residential-termination-form","Form der Wohnraummietkündigung und Widerspruchshinweis (§ 568 BGB)",Examples.cases⟩

end GermanLegalLean.BGB.ResidentialTerminationForm
