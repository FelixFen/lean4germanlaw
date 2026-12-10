import GermanLegalLean.Statutes.BGB.PackageTravelAssistance
import GermanLegalLean.Statutes.BGB.PackageTravelLodgingCases

namespace GermanLegalLean.BGB.PackageTravelAssistanceCases

open PackageTravelContracts (caseFor finding)
open PackageTravelContractCases (event rider openIssue)
open PackageTravelUnilateralChangesCases (day expedition booking)
open PackageTravelLodgingCases (obstacle)
open PackageTravelAssistance

private def legalObstacle : PackageTravelAssistance.Situation := ⟨rider.id,expedition.traveller,"Hilfevorgang nach Rückkehrhindernis",.impededReturn obstacle,.yes⟩
private def difficulty : PackageTravelAssistance.Situation :=
  ⟨rider.id,expedition.traveller,"Hilfebedarf am ersten Abend",.other (event "Konkreter Hilfeanlass" (36 * day)) .yes,.yes⟩
private def recommendsInformation : Measure := ⟨difficulty.id,"Mögliche Kontakte und Gesundheitsdienste",.information .yes .yes .yes,.yes⟩
private def helpsContact : Measure := ⟨difficulty.id,"Organisierte Fernkommunikation",.remoteCommunication "Verbindung zur Anlaufstelle",.yes⟩
private def newTransport : Measure := ⟨legalObstacle.id,"Kontakt zu alternativen Transporten",.alternateTravelSearch "Verbindung nach Sperre",.yes⟩
private def otherHelp : Measure := ⟨difficulty.id,"Andere konkrete Hilfe",.other "Zugang zu Übersetzungsdienst",.yes⟩
private def help (m : Measure) (s : PackageTravelAssistance.Situation) (secs : Nat) : ProvidedAssistance := ⟨rider.id,s.id,m.id,rider.organiser,
  expedition.traveller,event "Beistand tatsächlich erbracht" secs,.yes,.unknown,.yes⟩
private def contactProvided := help helpsContact difficulty (36 * day + 360)
private def cost : Expenses := ⟨rider.id,difficulty.id,helpsContact.id,rider.organiser,
  event "Konkreter Aufwand des Veranstalters entstanden" (36 * day + 120),.yes,.yes,.unknown,.found 5500,.found 3300,.yes⟩

set_option maxRecDepth 5000
set_option maxHeartbeats 36000000

theorem assistance_is_owed_for_qualified_return_obstruction_and_other_difficulty :
    (legalObstacle.assistanceOwed booking expedition).established ∧
    (difficulty.assistanceOwed booking expedition).established ∧
    ({difficulty with difficulty := .none .yes}.assistanceOwed booking expedition).established false ∧
    openIssue ({difficulty with difficulty := .unknown}.assistanceOwed booking expedition) ∧
    (newTransport.leavesReplacementDutySeparate legalObstacle booking expedition).established := by decide

theorem concrete_measures_can_be_timely_without_proving_separate_replacement_service_duty :
    (recommendsInformation.appropriate difficulty booking expedition).established ∧
    (helpsContact.appropriate difficulty booking expedition).established ∧
    (otherHelp.appropriate difficulty booking expedition).established ∧
    (contactProvided.prompt helpsContact difficulty booking expedition).established ∧
    openIssue ({contactProvided with legallyPromptForExactlyThisCircumstance := .unknown}.prompt helpsContact difficulty booking expedition) ∧
    ({contactProvided with beneficiary := "Nicht am Paket beteiligte Person"}.prompt helpsContact difficulty booking expedition).established false := by decide

theorem actual_appropriate_expenses_can_be_recovered_only_with_culpable_self_causation :
    cost.amount helpsContact difficulty booking expedition = some 3300 ∧
    ({cost with travellerCulpablyCausedExactCircumstances := .no}.reimbursable helpsContact difficulty booking expedition).established false ∧
    openIssue ({cost with travellerCulpablyCausedExactCircumstances := .unknown}.reimbursable helpsContact difficulty booking expedition) ∧
    ({cost with expenseActuallyIncurredForThisMeasure := .no}.amount helpsContact difficulty booking expedition) = none ∧
    ({cost with reasonablePortionCents := .found 5600}.reimbursable helpsContact difficulty booking expedition).gaps.any
      (fun issue => issue.evidence == Evidence.disputed) := by decide

private def caseWith (id description : String) (s : PackageTravelAssistance.Situation) (m : Measure) (a : ProvidedAssistance)
    (e : Expenses := cost) : PackageCase := caseFor expedition id description [
  finding expedition "appropriate-assistance-required-in-difficulty" [dutySource]
    "Der Veranstalter hat dem Reisenden in der festgestellten Schwierigkeit unverzüglich angemessenen Beistand zu gewähren."
    (s.assistanceOwed booking expedition),
  finding expedition "examined-measure-is-appropriate-assistance" [m.kind.source]
    "Die konkret bezeichnete Maßnahme ist für diese Reisenden angemessener Beistand."
    (m.appropriate s booking expedition),
  finding expedition "assistance-was-actually-prompt" [dutySource,m.kind.source]
    "Die konkrete Maßnahme ist tatsächlich und ohne schuldhaftes Zögern erfolgt." (a.prompt m s booking expedition),
  finding expedition "replacement-duty-remains-separately-applicable" [replacementUnaffectedSource]
    "Die eigenständige Verpflichtung zur Ersatzleistung bleibt durch die Beistandspflicht unberührt."
    (m.leavesReplacementDutySeparate s booking expedition),
  finding expedition "recover-actual-reasonable-expense" [expenseSource]
    ((e.amount m s booking expedition).elim "Tatsächlicher angemessener Aufwand kann bei schuldhafter Selbstverursachung ersetzt verlangt werden."
      (fun cents => s!"Ersatz des tatsächlichen angemessenen Aufwands über {cents} Cent ist begründet."))
    (e.reimbursable m s booking expedition)]

def cases : List PackageCase := [
  caseWith "651q-HINDERNIS-RUECKBEFOERDERUNG" "Wegen qualifiziertem Rückbeförderungshindernis wird unverzüglich bei anderen Reisemöglichkeiten geholfen."
    legalObstacle newTransport (help newTransport legalObstacle (40 * day + 120)),
  caseWith "651q-INFORMATIONEN" "In einer anderen belegten Schwierigkeit werden Informationen über Gesundheitsdienste, Behörden und konsularische Unterstützung bereitgestellt."
    difficulty recommendsInformation (help recommendsInformation difficulty (36 * day + 130)),
  caseWith "651q-FERNKOMMUNIKATION-AUFWAND" "Die schuldhaft selbst herbeigeführte Schwierigkeit verlangt Fernkommunikation. Von 55 Euro tatsächlichem Aufwand sind 33 Euro angemessen."
    difficulty helpsContact contactProvided,
  caseWith "651q-WEITERE-ANGEMESSENE-HILFE" "Die konkrete Schwierigkeit erfordert einen belegten Übersetzungsdienst. Die gesetzlichen Beispiele sind offen."
    difficulty otherHelp (help otherHelp difficulty (36 * day + 150)),
  caseWith "651q-OHNE-SELBSTVERSCHULDEN" "Der notwendige Beistand wird geleistet. Reisende haben die Umstände ausdrücklich nicht schuldhaft selbst herbeigeführt."
    difficulty helpsContact contactProvided {cost with travellerCulpablyCausedExactCircumstances := .no},
  caseWith "651q-RECHTZEITIGKEIT-UND-VERSCHULDEN-OFFEN" "Beistand ist geschuldet. Rechtzeitigkeit und Verschulden bleiben ungeklärt."
    difficulty helpsContact {contactProvided with legallyPromptForExactlyThisCircumstance := .unknown}
    {cost with travellerCulpablyCausedExactCircumstances := .unknown},
  caseWith "651q-KEINE-SCHWIERIGKEIT" "Für diesen Reisenden ist keine einschlägige Schwierigkeit eingetreten."
    {difficulty with difficulty := .none .yes} helpsContact contactProvided]

def package : Package := ⟨"package-travel-assistance","Beistandspflicht bei Pauschalreisen nach § 651q BGB",cases⟩

end GermanLegalLean.BGB.PackageTravelAssistanceCases
