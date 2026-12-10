import GermanLegalLean.Statutes.BGB.PaymentChapterExclusions
import GermanLegalLean.Statutes.BGB.PaymentServiceAgreementsCases

namespace GermanLegalLean.BGB.PaymentChapterExclusionsCases

open PaymentChapterExclusions
open PaymentServiceAgreementsCases (asOf date dateEvent framework scope unsettled)

def base : Claim := ⟨"Erstattungsposition A-350",.payment675 'y',"Abs. 1 S. 1",framework,"Vorgang D-17",scope.serviceProvider,
  scope.serviceProvider,dateEvent "Genau die betroffene Zahlung kann nicht ausgeführt werden" (date 2026 10 12 46500),.yes,.yes,.unknown⟩
def irregular : ForceEvent := ⟨base.id,base.invokingParty,
  dateEvent "Unerwarteter und extern verursachter Ausfall der konkret benötigten Infrastruktur" (date 2026 10 12 38000),
  .yes,.yes,.yes,.yes,.yes,.unknown⟩
def mandatory : CompelledConduct := ⟨base.id,base.liableProvider,
  dateEvent "Anbieter setzt für die konkret gemeldete Zahlung rechtlich gebotenen Stopp um" (date 2026 10 12 38300),
  .requiredBy "§ 46 Abs. 1 GwG, besondere Verhältnisse für diese konkrete Zahlung gesondert geprüft" .yes,.yes,.yes,.unknown⟩
def allowedOnly := {mandatory with basis := .onlyPermittedBy "§ 46 Abs. 2 GwG, gesondert überprüfter Ausnahmefall"}
def wrongClock := {mandatory with actualConduct := dateEvent irregular.cause.event.name (date 2026 10 12 57000)}
def recourse := {base with
  statutoryBasis := .payment676 (some 'a'),positionInThatRule := "Abs. 1",
  liableProvider := "Tatsächlich beteiligter verantwortlicher Auslösedienst ohne Vertrag mit der Kontobank",
  invokingParty := "Tatsächlich beteiligter verantwortlicher Auslösedienst ohne Vertrag mit der Kontobank",
  recoursePartyLiableForThisPayment := .yes}
def belowChapter := {base with statutoryBasis := .payment675 'i'}
def instrumenting := {base with statutoryBasis := .payment675 'k',positionInThatRule := "Eigene konkrete Position im Kapitel"}

set_option maxRecDepth 20000
set_option maxHeartbeats 64000000

theorem the_chapter_includes_instrument_rules_and_independent_provider_recourse :
    (base.withinChapter).established ∧ (instrumenting.withinChapter).established ∧ (recourse.withinChapter).established ∧
    (belowChapter.withinChapter).established false ∧
    unsettled ({recourse with recoursePartyLiableForThisPayment := .unknown}.withinChapter) := by decide +kernel

theorem both_causally_specific_exclusion_paths_work_and_hazard_elements_are_independent :
    (excluded base (.event irregular) .unknown).established ∧
    (excluded base .unknown (.actual mandatory)).established ∧
    (excluded base (.event {irregular with unforeseeable := .no}) (.noCompelledConduct .yes)).established false ∧
    (excluded base (.event {irregular with consequencesNotAvoidableEvenByRequiredDiligence := .no})
      (.noCompelledConduct .yes)).established false ∧
    (excluded base (.noQualifyingEvent .yes) (.actual allowedOnly)).established false ∧
    (excluded base (.noQualifyingEvent .yes)
      (.actual {mandatory with causedSpecificallyThisClaimCircumstance := .no})).established false ∧
    unsettled (excluded base (.event irregular) (.actual wrongClock)) ∧
    unsettled (excluded base .unknown .unknown) := by decide +kernel

private def result (id label : String) (sources : List String) (g : Guard) : Branch String := ⟨id,sources,base.id,label,g,none⟩
private def demo (id desc : String) (findings : List (Branch String)) : PackageCase := ⟨id,desc,findings,asOf.tick?,[],[]⟩

def cases : List PackageCase := [
  demo "676c-WELCHE-FORDERUNGEN" "Der Anwendungsbereich des dritten Kapitels wird für eine konkrete Erstattungsposition und einen Anspruch zwischen zwei Zahlungsdienstleistern geprüft." [
    result "kapitel-drei" "Die konkrete §-675y-Forderung fällt in den Bereich des gesetzlichen Ausschlusses" [exclusionSource] base.withinChapter,
    result "rückgriff" "Auch Innenausgleich nach § 676a fällt bei eigenständig belegter Schuldnerrolle in Kapitel 3" [exclusionSource] recourse.withinChapter,
    result "kapitel-zwei" "Eine Position allein aus § 675i liegt außerhalb dieses Kapitels" [exclusionSource] belowChapter.withinChapter],
  demo "676c-KONKRETE-AUSSCHLUSSGRÜNDE" "Ein externer Ausfall oder eine gesetzlich gebotene Transaktionssperre betrifft nach eigener Prüfung die konkrete Zahlung. Die Pflicht und die kausale Beeinträchtigung werden getrennt beurteilt." [
    result "unabwendbar" "Ein externes, unvorhersehbares und auch bei gebotener Sorgfalt nicht vermeidbares Ereignis trägt den Ausschluss" [unavoidableSource]
      (excluded base (.event irregular) .unknown),
    result "pflicht" "Gesetzliche Verpflichtung hat kausal die geltend gemachte Zahlungsstörung herbeigeführt" [legallyRequiredSource]
      (excluded base .unknown (.actual mandatory)),
    result "erlaubnis" "Bloße Erlaubnis zur konkreten Handlung trägt den Ausschluss nicht" [legallyRequiredSource]
      (excluded base (.noQualifyingEvent .yes) (.actual allowedOnly)),
    result "zeitkonflikt" "Die zwei Ursachenakten benutzen dieselbe Veranstaltungskennung mit widersprüchlichen Zeiten" [exclusionSource,unavoidableSource,legallyRequiredSource]
      (excluded base (.event irregular) (.actual wrongClock))]]

def package : Package := ⟨"payment-chapter-exclusions","Haftungsausschluss wegen außergewöhnlicher Ereignisse und gesetzlicher Pflichten nach § 676c BGB",cases⟩

end GermanLegalLean.BGB.PaymentChapterExclusionsCases
