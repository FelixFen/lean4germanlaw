import GermanLegalLean.Statutes.BGB.OtherCuratorshipOffice
import GermanLegalLean.Statutes.BGB.OtherCuratorshipGroundsCases

namespace GermanLegalLean.BGB.OtherCuratorshipOfficeCases

open OtherCuratorshipGrounds (GroundEvidence)
open OtherCuratorshipGroundsCases (absenceContext absence context review need)
open EstateInterimAdministration
open OtherCuratorshipOffice
open PerformanceBreach (Occurrence)

def event (id : String) (time : Tick) : Occurrence := ⟨id,time,.yes⟩

def caseAtOrder : OtherCuratorshipOffice.Subject := {absenceContext with assessedAt := 300}
def absentAtOrder : OtherCuratorshipGrounds.AbsentPerson := {absence with need := need caseAtOrder}

def absenceKey : OfficeKey := ⟨absenceContext.key,absenceContext.scope,"Bestellung A23/44","M. Brehm","AG Leipzig"⟩
def appointment : OtherCuratorshipOffice.Decision := ⟨absenceKey,.absence "Jana Kern",event "Pflegschaft A23/44 bestellt" 300,
  event "Bestellung A23/44 rechtlich bekannt und wirksam" 310,.yes,.yes,some "Abwesenheit nach § 1884 Abs. 1"⟩
def appointedCourt : Venue := ⟨review caseAtOrder,"AG Leipzig",.supervisory,.yes⟩

def candidate : Selection := ⟨absenceKey,event "Dokumentierte Auswahl Brehm" 280,.yes⟩
def willing : Readiness := ⟨absenceKey,event "Bereitschaftserklärung von Brehm zu A23" 290,.yes,.unknown⟩
def appointmentReview : AppointmentReview :=
  ⟨absenceContext,.ordinary (.absent absentAtOrder .unknownWhereabouts),appointedCourt,appointment,some candidate,some willing⟩

def probateCtx : OtherCuratorshipOffice.Subject := context "Nachlassverfahren 33" "Nachlass Nadine Metz"
  (.individualAffair "Verzeichnis und vorläufige Sicherung des Nachlasses")
def probateAtOrder : OtherCuratorshipOffice.Subject := {probateCtx with assessedAt := 300}
def probateKey : OfficeKey := ⟨probateCtx.key,probateCtx.scope,"Bestellung 33 A-1","K. Wolter","AG Köln"⟩
def probateFacts : Security.Facts :=
  { context := ⟨"Nachlassverfahren 33","Akte zum Nachlass Nadine Metz","Nadine Metz","Nachlass Nadine Metz",240,300,.yes,.yes⟩
    court := ⟨"AG Köln",.yes⟩
    phase := { acceptance := .noneThrough 300 .yes }
    needForSecurity := .yes
    chosenMeasure := .appointCurator
    proportionateChoice := .yes }
def probateReview : AppointmentReview :=
  ⟨probateCtx,.protectiveEstate probateFacts,⟨review probateAtOrder,"AG Köln",.probate,.yes⟩,
    ⟨probateKey,.estate "Nachlass Nadine Metz",event "Wolter als Nachlasspfleger bestellt" 300,
      event "Rechtlich wirksame Bekanntgabe 33 A-1" 311,.yes,.yes,some "Sicherung vor Erbschaftsannahme"⟩,
    some ⟨probateKey,event "Auswahl Wolter nach Eignungsprüfung" 270,.yes⟩,
    some ⟨probateKey,event "Wolter erklärt Übernahme des Amts 33 A-1" 295,.yes,.unknown⟩⟩

def management : AtTrigger := ⟨absenceKey,event "Jana Kern besorgt die Vermögenssache wieder" 380,.yes,.unknown⟩
def regained : LiftingGround := .regainedManagement "Jana Kern" .yes
def provedDeath : AtTrigger := ⟨absenceKey,event "Lebensereignis Tod der Abwesenden" 382,.yes,.unknown⟩
def physicalDeath : LiftingGround := .actualDeath "Jana Kern" .yes
def loss : LiftingGround := .lostCause "Sicherung vor Erbschaftsannahme" .yes
def noLongerProbate : AtTrigger := ⟨probateKey,event "Sicherungsbedarf endgültig weggefallen" 391,.yes,.unknown⟩

def actualLifting : LiftingOrder :=
  ⟨⟨absenceKey,event "Aufhebung von A23/44 wirksam" 413,.yes,.unknown⟩,
    event "Gerichtlicher Beschluss über Aufhebung A23/44" 404,"AG Leipzig","Aufhebung 44/A",.yes,.unknown⟩

def formalDeath : DeathDecision :=
  ⟨⟨absenceKey,event "Rechtskraft der Todesentscheidung 91" 415,.yes,.unknown⟩,
    "Jana Kern","AG Leipzig","Verschollenheitsakte Z65","Beschluss 91",.declarationOfDeath,280,
    event "Erlass der Todesentscheidung 91" 392,.yes,.yes,.unknown⟩

def completed : Completion :=
  ⟨⟨probateKey,event "Rechtlich vollständige Sicherung und Verzeichnung" 433,.yes,.unknown⟩,
    .singleAffair "Verzeichnis und vorläufige Sicherung des Nachlasses" .yes,
    "Verzeichnis und vorläufige Sicherung des Nachlasses",.yes⟩

def laterSingleAbsence : Completion :=
  ⟨⟨absenceKey,event "Die Vermietungsangelegenheit wurde vollständig erledigt" 440,.yes,.unknown⟩,
    .singleAffair "Fällige Vermietungsangelegenheit S4" .yes,"Fällige Vermietungsangelegenheit S4",.yes⟩

def competingEffects : EndReview := ⟨absenceContext,appointment,none,none,some formalDeath,some laterSingleAbsence⟩

private def firstEffectGuard (r : EndReview) : Guard :=
  r.effects[0]?.map (·.2.2.1) |>.getD .bottom

private def secondEffectGuard (r : EndReview) : Guard :=
  r.effects[1]?.map (·.2.2.1) |>.getD .bottom


private def branch (id description : String) (context : OtherCuratorshipOffice.Subject) (source : String)
    (guard : Guard) (time : Option Tick := none) : Branch String :=
  ⟨id,[source],s!"{context.key.docket} · {context.key.interest} · {context.scope.subject}",description,guard,
    if guard.established then time else none⟩

private def appointCase (id description : String) (a : AppointmentReview) : PackageCase :=
  ⟨id,description,[
    branch "1885-court-role-for-this-matter" "Das Gericht ist für diese Art der Pflegschaft und diesen Fall zuständig."
      a.subject appointmentSource (a.venue.authorizes {a.subject with assessedAt := a.decision.appointment.atTime} a.basis.kind),
    branch "1885-specific-appointment-has-legal-effect" "Das Gericht hat dieses konkrete Amt wirksam bestellt."
      a.subject appointmentSource (a.decision.operates a.subject appointmentSource) (some a.decision.effective.atTime),
    branch "1885-court-order-including-suitable-selection-and-prior-readiness"
      "Anordnungsgrund, gerichtliche Eignungsauswahl und zeitlich vorherige Bereitschaft für diese Bestellung sind belegt."
      a.subject appointmentSource a.satisfies (some a.decision.appointment.atTime)],
    some a.subject.assessedAt,[],["Örtliche Zuständigkeit, Bereitschaft und rechtliche Wirksamkeit gibt die konkret bezeichnete Verfahrensakte vor."]⟩

private def endCase (id description : String) (r : EndReview) : PackageCase :=
  let effects := r.effects.zipIdx |>.map fun ((source,label,g,atTime),index) =>
    branch (s!"curatorship-effect-{index + 1}") label r.subject source g (some atTime)
  ⟨id,description,effects,some r.subject.assessedAt,[],[
    "Aufhebungspflicht, wirksamer Aufhebungsbeschluss und gesetzliches Ende haben jeweils einen eigenen Beleg im bezeichneten Amt."]⟩

set_option maxHeartbeats 1650000
set_option maxRecDepth 22000

theorem readiness_suitability_and_the_courts_operative_act_have_distinct_proofs :
    appointmentReview.satisfies.established = true ∧
    ({appointmentReview with readiness := none}.satisfies).established false = false ∧
    ({appointmentReview with selection := some {candidate with appearedSuitableForTheSpecificTask := .no}}.satisfies).established false = true ∧
    ({appointmentReview with readiness := some {willing with expressed := event "Verspätete Bereitschaft" 302}}.satisfies).established false = true ∧
    (appointment.operates absenceContext appointmentSource).established = true := by decide +kernel

theorem probate_parties_and_authority_are_connected_to_the_actual_estate :
    probateReview.satisfies.established = true ∧
    ({probateReview with venue.role := .supervisory}.satisfies).established false = true ∧
    ({probateReview with basis := .protectiveEstate {probateFacts with context.estate := "Ein anderer Nachlass"}}.satisfies).established false = true ∧
    ({appointmentReview with venue.role := .probate}.satisfies).established false = true := by decide +kernel

theorem restored_management_and_actual_death_require_lifting_without_automatic_end :
    (regained.requiresLifting management appointment absenceContext).established = true ∧
    (physicalDeath.requiresLifting provedDeath appointment absenceContext).established = true ∧
    ((EndReview.effects ⟨absenceContext,appointment,some (physicalDeath,provedDeath),none,none,none⟩).length = 1) ∧
    (actualLifting.endsOffice appointment absenceContext regained).established = true ∧
    ((LiftingGround.actualDeath "Andere Person" .yes).requiresLifting provedDeath appointment absenceContext).established false = true := by decide +kernel

theorem loss_of_the_actual_ground_is_specific_to_the_existing_appointment :
    (loss.requiresLifting noLongerProbate probateReview.decision probateCtx).established = true ∧
    ((LiftingGround.lostCause "Entfall einer anderen Maßnahme" .yes).requiresLifting
      noLongerProbate probateReview.decision probateCtx).established false = true ∧
    (loss.requiresLifting {noLongerProbate with legallyStillInOfficeImmediatelyBeforeThisEvent := .unknown}
      probateReview.decision probateCtx).established false = false := by decide +kernel

theorem finality_and_neither_issue_nor_historical_presumed_death_sets_the_end :
    (formalDeath.endsOffice appointment absenceContext).established = true ∧
    ({formalDeath with kind := .judicialFindingOfTimeOfDeath}.endsOffice appointment absenceContext).established = true ∧
    ({formalDeath with thisExactDecisionIsFormallyFinalAtTheTrigger := .no}.endsOffice appointment absenceContext).established false = true ∧
    (formalDeath.endsOffice appointment {absenceContext with assessedAt := 400}).established false = true ∧
    (formalDeath.endsOffice appointment {absenceContext with assessedAt := 415}).established = true := by decide +kernel

theorem completed_single_affair_and_completed_part_of_broader_role_differ :
    (completed.endsOffice probateReview.decision probateCtx).established = true ∧
    ({completed with extent := .broader .yes}.endsOffice probateReview.decision probateCtx).established false = true ∧
    ({completed with legallyCompletelySettledThisMatter := .unknown}.endsOffice probateReview.decision probateCtx).established false = false ∧
    ({completed with completedMatter := "Teilschritt zur Wohnungsbesichtigung"}.endsOffice probateReview.decision probateCtx).established false = true := by decide +kernel

theorem disproving_multiple_issues_neither_identifies_one_nor_completes_it :
    let unsupported := {completed with
      extent := .broader .no
      completedMatter := "Anderer Teilbereich"
      legallyCompletelySettledThisMatter := .no}
    (unsupported.endsOffice probateReview.decision probateCtx).established = false ∧
    (unsupported.endsOffice probateReview.decision probateCtx).established false = false := by decide +kernel

theorem known_earlier_end_disagrees_with_affirmed_later_office_but_unknown_end_does_not :
    (firstEffectGuard competingEffects).established = true ∧
    (secondEffectGuard competingEffects).established = false ∧
    ((secondEffectGuard competingEffects).gaps.any (fun p => p.evidence == .disputed)) = true ∧
    (secondEffectGuard {competingEffects with
      finalDeathDecision := some {formalDeath with thisExactDecisionIsFormallyFinalAtTheTrigger := .unknown}}).established = true := by decide +kernel


def package : Package := ⟨"other-curatorship-office","Bestellung, Aufhebung und Ende sonstiger Pflegschaften",[
  appointCase "V1885-betreuungsgericht-wirksam" "Zuständiges Betreuungsgericht ordnet die gebotene Pflegschaft an und bestellt Brehm nach Erklärung ihrer Bereitschaft." appointmentReview,
  appointCase "V1885-nachlassgericht-1960" "Nachlassgericht bestellt zur geprüften Nachlasssicherung und verfügt konkret die vorläufige Sicherung." probateReview,
  appointCase "V1885-nachlassgericht-falsche-rolle" "Als Betreuungsgericht bezeichnete Verfahrensrolle entspricht der bestätigten Nachlasspflegschaft nicht." {probateReview with venue.role := .supervisory},
  appointCase "V1885-bereitschaftsakte-fehlt" "Wirksame Bestellung ist durch den bereits ausgefertigten Rechtstitel belegt. Originalakte zur Bereitschaft liegt noch nicht vor." {appointmentReview with readiness := none},
  appointCase "V1885-bereitschaft-zu-spaet" "Benannte Erklärung zur Amtsübernahme kam nach der konkret geprüften Bestellung." {appointmentReview with readiness := some {willing with expressed := event "Verspätete Bereitschaft" 302}},
  appointCase "V1885-eignung-verneint" "Für diese Tätigkeit ist die Eignung des konkret ausgewählten Pflegers in den vorgelegten Unterlagen verneint." {appointmentReview with selection := some {candidate with appearedSuitableForTheSpecificTask := .no}},
  appointCase "V1885-zeitgleich-aber-reihenfolge-offen" "Zwei verschiedene Handlungen haben dieselbe Zeitmarke. Ein Nachweis ihrer rechtlichen Reihenfolge fehlt." {appointmentReview with readiness := some {willing with expressed := event "Bereitschaft bei derselben gerundeten Zeit" 300}},
  endCase "V1886-selbstbesorgung-wieder-moeglich" "Die Abwesende kann dieselbe Vermögenssache wieder besorgen. Die Akte weist anschließend einen wirksamen Aufhebungsbeschluss aus."
    ⟨absenceContext,appointment,some (regained,management),some actualLifting,none,none⟩,
  endCase "V1886-selbstbesorgung-offen" "Ein Empfang wurde dokumentiert. Die Fähigkeit zur eigenständigen Besorgung derselben Vermögenssache ist noch offen."
    ⟨absenceContext,appointment,some (.regainedManagement "Jana Kern" .unknown,management),none,none,none⟩,
  endCase "V1886-wirklicher-tod" "Der tatsächliche Tod der konkret Abwesenden ist vor der Bewertung belegt. Die gerichtliche Aufhebung ist geboten."
    ⟨absenceContext,appointment,some (physicalDeath,provedDeath),none,none,none⟩,
  endCase "V1886-tod-andere-person" "Der dokumentierte Todesfall betrifft eine andere Person."
    ⟨absenceContext,appointment,some (.actualDeath "Andere Person" .yes,provedDeath),none,none,none⟩,
  endCase "V1886-identischer-anordnungsgrund-entfallen" "Die Sicherungsvoraussetzung der Nachlasspflegschaft ist endgültig weggefallen. Eine andere Grundlage derselben Anordnung wurde ausgeschlossen."
    ⟨probateCtx,probateReview.decision,some (loss,noLongerProbate),none,none,none⟩,
  endCase "V1886-anderer-grund-entfallen" "Die benannte entfallene Grundlage ist eine andere als die der geprüften Maßnahme."
    ⟨probateCtx,probateReview.decision,some (.lostCause "Andere Maßnahme" .yes,noLongerProbate),none,none,none⟩,
  endCase "V1887-todeserklaerung-rechtskraeftig" "Todeserklärung ist nach Erlass am bezeichneten Tag rechtskräftig. Die frühere vermutete Todeszeit bleibt ein anderer Zeitpunkt."
    ⟨absenceContext,appointment,none,none,some formalDeath,none⟩,
  endCase "V1887-todeszeit-rechtskraeftig" "Rechtskraft einer Entscheidung zur gerichtlichen Feststellung der Todeszeit beendet die Abwesenheitspflegschaft."
    ⟨absenceContext,appointment,none,none,some {formalDeath with kind := .judicialFindingOfTimeOfDeath},none⟩,
  endCase "V1887-entscheidung-noch-nicht-rechtskraeftig" "Erlass liegt vor. Rechtskraft war zum untersuchten Stichtag noch nicht eingetreten."
    ⟨{absenceContext with assessedAt := 400},appointment,none,none,some formalDeath,none⟩,
  endCase "V1887-einzelangelegenheit-erledigt" "Die genaue, einzige Aufgabe der konkreten Pflegschaft ist vollständig erledigt."
    ⟨probateCtx,probateReview.decision,none,none,none,some completed⟩,
  endCase "V1887-nur-teilhandlung-erledigt" "Die Pflegschaft gilt für mehrere Rechtsangelegenheiten. Der isolierte Teilschritt ist abgeschlossen."
    ⟨probateCtx,probateReview.decision,none,none,none,some {completed with extent := .broader .yes}⟩,
  endCase "V1887-vollstaendiger-abschluss-offen" "Die Angelegenheit ist eindeutig bestimmt. Vollständige rechtliche Erledigung ist noch offen."
    ⟨probateCtx,probateReview.decision,none,none,none,some {completed with legallyCompletelySettledThisMatter := .unknown}⟩,
  endCase "V1887-zahl-allein-beweist-keine-erledigung" "Die Behauptung mehrerer Aufgaben ist widerlegt. Die Unterlagen belegen keine Erledigung der einzigen der Pflegschaft zugeordneten Angelegenheit."
    ⟨probateCtx,probateReview.decision,none,none,none,some {laterSingleAbsence with
      atCompletion := completed.atCompletion
      extent := .broader .no
      completedMatter := "Anderer Teilbereich"
      legallyCompletelySettledThisMatter := .no}⟩,
  endCase "V1887-frueheres-ende-und-spaetere-amtsbehauptung" "Für dasselbe Amt stehen sichere Rechtskraft und ein angeblicher späterer Fortbestand bis zur behaupteten Einzelerledigung nebeneinander."
    competingEffects
]⟩

end GermanLegalLean.BGB.OtherCuratorshipOfficeCases
