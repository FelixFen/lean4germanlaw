import GermanLegalLean.Statutes.BGB.PartnershipHeirOption
import GermanLegalLean.Statutes.BGB.PartnershipMemberExitCases

namespace GermanLegalLean.BGB.PartnershipHeirOptionCases

open PartnershipHeirOption
open PartnershipMemberExitCases (legalReview)
open PartnershipMembershipTerminationCases (row)
open PartnershipMembershipTerminationCases.Fixtures
open PartnershipPartnerLiability (Debt ClaimKey)
open PartnershipSharesAndRights (DeathShare)
open PerformanceBreach (Occurrence)

def successionTime : Occurrence := event "Feststehender Tod von Ada und Erbanfall" 165

def inherited : DeathShare :=
  ⟨ref,ada,"Rechtlich übergegangener Werkstattanteil I77",successionTime,⟨ref,165,[ada,bilal],.yes⟩,
    .yes,.yes,.found (1/2),⟨ref,event "Fortsetzungsklausel im V15 oder Nachtrag" 110,.yes,.yes,.unknown,.unknown,.unknown⟩,
    [⟨chen,.yes,.found 1⟩],.yes⟩

def heirCase : HeirCase :=
  ⟨⟨membership chen,ada,inherited.interest,successionTime.name⟩,inherited,.yes,.yes⟩

def originalWindow : Window :=
  ⟨heirCase.key,⟨heirCase.key,event "Chen erfährt vom Erbanfall" 188,.yes,.unknown⟩,
    300,.yes,.cleared .yes,.closed .yes,300⟩

def adjustedWindow : Window :=
  { originalWindow with
    representation := .adjusted 335 .yes
    disclaimer := .stillOpen 385 .yes
    disclaimerReviewedAt := 335 }

def request : Application :=
  let k : ApplicationKey := ⟨heirCase.key,"Eigenes Wahlbegehren E77"⟩
  ⟨k,event "Abgabe des Wahlbegehrens E77" 215,⟨ref,215,[bilal,chen],.yes⟩,
    [⟨k,bilal,event "Bilal erhält den konkreten Antrag E77" 240,.yes,.unknown,member bilal 240⟩],
    ⟨heirCase.key,240,.nonCommercialTrade "Kleingewerbliche individuelle Reparaturwerkstatt" .yes⟩,1/2,.yes⟩

def lateRequest : Application :=
  { request with
    deliveries := [⟨request.key,bilal,event "Späterer Zugang des Wahlbegehrens E77" 359,.yes,.unknown,member bilal 359⟩]
    eligibility.testedAt := 359 }

def refusal : SuccessorNotice :=
  ⟨notice chen chen "Fristlose Erbenkündigung nach Ablehnung E77" 267 285,member chen 285,
    .applicationNotAccepted request request.key (event "Feststehende Nichtannahme von E77" 260) .yes⟩

def impossible : SuccessorNotice :=
  {refusal with ground := .continuationImpossible heirCase.key 285 "Maßgebliches Berufsrecht untersagt die KG" .yes}

def aliasAtRefusalNotice : SuccessorNotice :=
  {refusal with exitNotice.received.name := request.issued.name}

def debtAt (when : Tick) : Debt :=
  let k : ClaimKey := ⟨ref,"Werkstattschuld H77",creditor,"Bezeichnete Gesellschaftshauptforderung"⟩
  ⟨k,⟨ref,k.obligation,event "Wirksam begründete Geschäftsschuld der Werkstatt" when,
    .debtAgainstCompany creditor .yes,.yes,.yes,.yes,.yes⟩,.stillExists ref when .yes⟩

def timelyRole : ChangeOutcome :=
  .limitedPartner (.independentlyEstablished heirCase.key (event "Tatsächliche Einräumung der Kommanditistenstellung" 294)
    "Festgestellter rechtlich wirksamer Vertrags-/Statusakt E77" .yes)

def lateRole : ChangeOutcome :=
  .limitedPartner (.independentlyEstablished heirCase.key (event "Erst später wirksame Einräumung der Stellung" 395)
    "Festgestellter und rechtlich wirksamer Umwandlungsvorgang" .yes)

def dissolved : ChangeOutcome :=
  .dissolution heirCase.key (event "Tatsächliche andere rechtswirksame Auflösung" 290)
    "Konkret geprüfter Auflösungsbeschluss" .yes

def exitOutcome : ChangeOutcome :=
  match refusal.forExit heirCase originalWindow matter with
  | some n => .actuallyDeparted (legalReview (.byMember (.special n)) 285)
  | none => .unknown

def oldDebt : LiabilityReview := ⟨timelyRole,debtAt 140,.unknown⟩
def newDebt : LiabilityReview := ⟨timelyRole,debtAt 312,.unknown⟩

def aliasDebtAndDeath : LiabilityReview :=
  {oldDebt with debt.createdPosition.recognized.name := successionTime.name}

theorem proven_inherited_share_and_actual_request_to_the_other_member :
    (request.qualified heirCase originalWindow matter).established = true ∧
      ({ request with claimedContribution := 1/3 }.qualified heirCase originalWindow matter).established false = true ∧
      (request.qualified {heirCase with passed.heirs := []} originalWindow matter).established false = true ∧
      ({ request with eligibility.kind := .sharedProfession "Rechtlich gesicherter gemeinsam ausgeübter Freier Beruf" .yes .no }.qualified
        heirCase originalWindow matter).established false = true ∧
      openGuard ({ request with eligibility.kind := .unknown }.qualified heirCase originalWindow matter) = true := by decide +kernel

theorem refusal_and_unsuitable_legal_form_are_separate_paths_to_a_real_termination :
    (refusal.authorized heirCase originalWindow matter).established = true ∧
      (impossible.authorized heirCase originalWindow matter).established = true ∧
      openGuard ({ refusal with ground := .unknown }.authorized heirCase originalWindow matter) = true ∧
      (aliasAtRefusalNotice.authorized heirCase originalWindow matter).gaps.any (·.evidence == Evidence.disputed) = true ∧
      (refusal.forExit heirCase originalWindow matter).isSome = true ∧
      ({ oldDebt with outcome := exitOutcome }.limited heirCase originalWindow matter).established = true := by decide +kernel

theorem both_calendar_extensions_are_considered_and_early_cases_are_independent :
    (lateRequest.qualified heirCase adjustedWindow matter).established = true ∧
      (lateRequest.qualified heirCase originalWindow matter).established false = true ∧
      (request.qualified heirCase {originalWindow with representation := .unknown} matter).established = true ∧
      openGuard (lateRequest.qualified heirCase {adjustedWindow with disclaimer := .unknown} matter) = true ∧
      (request.qualified heirCase {originalWindow with representation := .adjusted 280 .yes} matter).gaps.any (·.evidence == .disputed) = true := by decide +kernel

theorem a_timely_request_does_not_replace_the_actual_change_or_its_debt_cutoff :
    (request.qualified heirCase originalWindow matter).established = true ∧
      (oldDebt.limited heirCase originalWindow matter).established = true ∧
      (aliasDebtAndDeath.limited heirCase originalWindow matter).gaps.any (·.evidence == Evidence.disputed) = true ∧
      (newDebt.limited heirCase originalWindow matter).established false = true ∧
      ({ oldDebt with outcome := dissolved }.limited heirCase originalWindow matter).established = true ∧
      ({ oldDebt with outcome := lateRole }.limited heirCase adjustedWindow matter).established false = true ∧
      openGuard ({ oldDebt with outcome := .unknown }.limited heirCase originalWindow matter) = true := by decide +kernel

def cases : List PackageCase := [
  row "HEIR-REQUEST-FOR-EXACT-INHERITED-SHARE" "Chen erbt den halben gesellschaftsrechtlichen Anteil von Ada. Bilal erhält den Antrag auf Einräumung der Stellung als Kommanditist mit gerade diesem Anteil als Einlage."
    (request.finding heirCase originalWindow matter :: originalWindow.findings heirCase matter),
  row "HEIR-REQUEST-FOR-OTHER-FRACTION" "Der tatsächlich bestätigte hälftige Anteil wird im Antrag durch ein Drittel ersetzt."
    [{request with claimedContribution := 1/3}.finding heirCase originalWindow matter],
  row "HEIR-PROFESSIONAL-REGISTRATION-EXCLUDED" "Die persönlich und zeitlich passende Prüfung des Berufsrechts schließt die Handelsregisterfähigkeit des konkret ausgeübten Freien Berufs aus."
    [{request with eligibility.kind := .sharedProfession "Gemeinsam ausgeübter Freier Beruf" .yes .no}.finding heirCase originalWindow matter],
  row "HEIR-APPLICATION-REFUSED" "Die anderen Gesellschafter nehmen den tatsächlich empfangenen Antrag nicht an. Die anschließende konkrete Kündigung ist zugegangen."
    [refusal.finding heirCase originalWindow matter,
      {oldDebt with outcome := exitOutcome}.finding heirCase originalWindow matter],
  row "HEIR-KG-IMPOSSIBLE" "Die rechtlich konkret geprüfte Fortsetzung als Kommanditgesellschaft ist wegen Berufsrechts ausgeschlossen."
    [impossible.finding heirCase originalWindow matter],
  row "HEIR-REFUSAL-OR-IMPOSSIBILITY-UNKNOWN" "Bei bestätigtem Erbanfall sind Nichtannahme und Unmöglichkeit in der betrachteten Akte noch ungeklärt."
    [{refusal with ground := .unknown}.finding heirCase originalWindow matter],
  row "HEIR-APPLICATION-AND-LATER-NOTICE-ALIAS" "Die Abgabe des Antrags und der spätere Zugang einer Kündigung teilen trotz unterschiedlicher Zeiten dieselbe Ereigniskennung."
    [aliasAtRefusalNotice.finding heirCase originalWindow matter],
  row "HEIR-REPRESENTATION-AND-DISCLAIMER-EXTEND-WINDOW" "§ 210 verschiebt die bestätigte gewöhnliche Grenze. An der einschlägigen späteren Grenze ist der Erbe noch zur Ausschlagung berechtigt. Der konkrete Antrag geht innerhalb dieser Verlängerung zu."
    (lateRequest.finding heirCase adjustedWindow matter :: adjustedWindow.findings heirCase matter),
  row "HEIR-DISCLAIMER-WINDOW-UNKNOWN" "Der erst später gestellte Antrag liegt außerhalb der gewöhnlichen Zeit. Eine etwaige rechtliche Verlängerung wegen offenen Ausschlagungsrechts ist noch nicht geklärt."
    [lateRequest.finding heirCase {adjustedWindow with disclaimer := .unknown} matter],
  row "HEIR-ACTUAL-TIMELY-LIMITED-ROLE-AND-OLD-DEBT" "Die Kommanditistenstellung ist fristgerecht wirksam entstanden. Neben der schon vorher begründeten Schuld wird eine erst danach entstandene Gesellschaftsschuld verglichen."
    [oldDebt.finding heirCase originalWindow matter,newDebt.finding heirCase originalWindow matter],
  row "HEIR-DEBT-CREATION-AND-DEATH-ALIAS" "Nachgewiesener Tod und frühere tatsächliche Begründung der Gesellschaftsschuld tragen dieselbe Kennung für verschiedene Vorgänge."
    [aliasDebtAndDeath.finding heirCase originalWindow matter],
  row "HEIR-TIMELY-APPLICATION-LATE-KG-ROLE" "Der Antrag ist rechtzeitig tatsächlich eingegangen. Die Gesellschaft räumt die Stellung rechtlich erst nach der maßgeblichen Grenze ein."
    [request.finding heirCase adjustedWindow matter,
      {oldDebt with outcome := lateRole}.finding heirCase adjustedWindow matter],
  row "HEIR-ACTUAL-DISSOLUTION" "Die Gesellschaft wird im maßgeblichen Zeitraum tatsächlich aufgelöst; die bestätigte Schuld entstand schon zuvor."
    [{oldDebt with outcome := dissolved}.finding heirCase originalWindow matter]]

def package : Package := ⟨"partnership-heir-option",
  "Ererbte Mitgliedschaft, Wahlrecht und fristbezogene Begrenzung der Erbenhaftung",cases⟩

end GermanLegalLean.BGB.PartnershipHeirOptionCases
