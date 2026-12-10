import GermanLegalLean.Statutes.HGB.CommercialRegisterPublicity
import GermanLegalLean.Statutes.HGB.CommercialRegisterPublicationCases

namespace GermanLegalLean.HGB.CommercialRegisterPublicity.Examples

open BGB (Branch PackageCase)
open BGB.AvoidanceGrounds (Moment)
open CompanyRegister (Assessment)

def review : Assessment :=
  { CommercialRegisterPublication.Examples.review with subject := "Handelsregister · Registerpublizität" }
def court := CommercialRegisterPublication.Examples.channel.register.collection.keeper
def branchCourt := "Registergericht der Zweigniederlassung"
def entryTime := CommercialRegisterEntry.Examples.readyAt
def entryId := CommercialRegisterPublication.Examples.entry.entry
def dateOfSale : Moment := ⟨date("2026-10-25"), 3600⟩
def beforeDayEnd := CommercialRegisterPublication.Examples.earlierAccess
def graceLastDay : Moment := ⟨date("2026-10-28"), 86399⟩
def nextDay : Moment := ⟨date("2026-10-29"), 0⟩
def lateDate : Moment := ⟨date("2026-11-03"), 0⟩

def caseFacts : PublicityCase :=
  ⟨review, "Unternehmen A", "Vertragspartner B", "Befugnis des Geschäftsführers", dateOfSale,
    .legalActInBusiness, .ordinary court, .yes, .yes, .yes,none⟩

def register : RegisterEvidence :=
  ⟨caseFacts, entryId, caseFacts.factId, court, .occurred entryTime,
    .established CommercialRegisterPublication.Examples.ordinary, .yes, .yes⟩
def noEntry : RegisterEvidence := { register with entered := .absent, published := .absent }
def noPublication : RegisterEvidence := { register with published := .absent }
def publicationOpen : RegisterEvidence := { register with published := .disputed }
def beforePresumption : RegisterEvidence :=
  { register with facts := { caseFacts with transactionTime := beforeDayEnd } }
def earlierProof : RegisterEvidence :=
  { beforePresumption with published := .established CommercialRegisterPublication.Examples.earlierProof }

def omitted : NegativePublicity := ⟨noEntry, .no⟩
def unpublished : NegativePublicity := ⟨noPublication, .no⟩
def unresolvedPublication : NegativePublicity := ⟨publicationOpen, .no⟩
def knownOmission : NegativePublicity := { omitted with knowsTrueFact := .yes }
def unknownKnowledge : NegativePublicity := { omitted with knowsTrueFact := .unknown }
def correctDisclosure : NegativePublicity := ⟨register, .no⟩
def stillBefore : NegativePublicity := ⟨beforePresumption, .no⟩
def noLongerBefore : NegativePublicity := ⟨earlierProof, .no⟩
def taxAssessment : NegativePublicity :=
  { omitted with register := { noEntry with facts := { caseFacts with context := .exclusivelyAdministrative } } }
def voluntaryFact : NegativePublicity :=
  { omitted with register := { noEntry with facts := { caseFacts with factIsRegistrableAsDuty := .no } } }

def protectedRepresentative : RepresentativeReliance := ⟨omitted, .yes, .no, .no, .no⟩
def evidentAbuse : RepresentativeReliance := { protectedRepresentative with abuseObjectivelyEvident := .yes }
def bribedCounterparty : RepresentativeReliance := { protectedRepresentative with collusion := .yes }
def abuseKnown : RepresentativeReliance := { protectedRepresentative with knowsAbuse := .yes }
def abuseOpen : RepresentativeReliance := { protectedRepresentative with abuseObjectivelyEvident := .unknown }

def withinGrace : CorrectPublicity := ⟨register, .yes, .yes⟩
def lastOfGrace : CorrectPublicity :=
  { withinGrace with register := { register with facts := { caseFacts with transactionTime := graceLastDay } } }
def firstAfterGrace : CorrectPublicity :=
  { withinGrace with register := { register with facts := { caseFacts with transactionTime := nextDay } } }
def becameAvailableLater : CorrectPublicity :=
  { firstAfterGrace with register := { firstAfterGrace.register with
      published := .established CommercialRegisterPublication.Examples.laterProof } }
def wellAfter : CorrectPublicity :=
  { withinGrace with register := { register with facts := { caseFacts with transactionTime := lateDate } } }
def unprovenIgnorance : CorrectPublicity := { withinGrace with provedNoKnowledge := .no }
def shouldHaveKnown : CorrectPublicity := { withinGrace with provedCouldNotBeExpectedToKnow := .no }
def negligenceOpen : CorrectPublicity := { withinGrace with provedCouldNotBeExpectedToKnow := .unknown }
def noAct : CorrectPublicity :=
  { withinGrace with register := { register with facts := { caseFacts with context := .otherBusinessMatter } } }
def unpublishedTruth : CorrectPublicity := { withinGrace with register := noPublication }

def falseRegister : RegisterEvidence := { register with entryTrue := .no }
def incorrect : IncorrectPublicity := ⟨falseRegister, .no, .statutory⟩
def knownInaccuracy : IncorrectPublicity := { incorrect with knewError := .yes }
def incorrectButNotPublished : IncorrectPublicity :=
  { incorrect with register := { falseRegister with published := .absent } }
def trueEntry : IncorrectPublicity := { incorrect with register := register }
def unknownInaccuracy : IncorrectPublicity := { incorrect with knewError := .unknown }
def attributedError : IncorrectPublicity := { incorrect with attribution := .qualified .yes }
def fabricatedApplication : IncorrectPublicity := { incorrect with attribution := .qualified .no }
def disputedTest : IncorrectPublicity := { incorrect with attribution := .unresolved }

def domesticBranch := { caseFacts with registry := .domesticBranchOfForeignEnterprise "Zweigstelle A" branchCourt .yes .yes }
def domesticBranchUnregistered :=
  { domesticBranch with registry := .domesticBranchOfForeignEnterprise "Zweigstelle A" branchCourt .no .yes }
def domesticHeadOffice :=
  { domesticBranch with registry := .domesticBranchOfForeignEnterprise "Zweigstelle A" branchCourt .yes .no }

def branchRegister : CommercialRegister.Assessment := {
  CommercialRegister.Examples.official with
  collection := { CommercialRegister.Examples.official.collection with keeper := branchCourt }
}
def branchEffectiveEntry : CommercialRegisterEntry.EntryAssessment :=
  { CommercialRegisterPublication.Examples.entry with register := branchRegister }
def branchPublication : CommercialRegisterPublication.Publication := {
  CommercialRegisterPublication.Examples.ordinary with
  channel := { CommercialRegisterPublication.Examples.channel with register := branchRegister }
  item := .entry branchEffectiveEntry
}
def branchVenueEntry : RegisterEvidence := {
  register with
  facts := domesticBranch
  court := branchCourt
  published := .established branchPublication
}
def wrongVenueEntry : RegisterEvidence := { branchVenueEntry with court := court }
def wrongVenuePublication : RegisterEvidence :=
  { branchVenueEntry with published := .established CommercialRegisterPublication.Examples.ordinary }

def foreignInfo :=
  { caseFacts with registry := .foreignBranchInformationOnCompanySheet court .yes .yes .yes }
def ordinaryCompanyRecord :=
  { caseFacts with registry := .foreignBranchInformationOnCompanySheet court .yes .no .yes }
def unclearBranchSheet :=
  { caseFacts with registry := .foreignBranchInformationOnCompanySheet court .yes .yes .unknown }
def omittedButExcluded : NegativePublicity :=
  { omitted with register := { noEntry with facts := foreignInfo } }
def correctButExcluded : CorrectPublicity :=
  { wellAfter with register := { wellAfter.register with facts := { foreignInfo with transactionTime := lateDate } } }
def incorrectButExcluded : IncorrectPublicity :=
  { incorrect with register := { falseRegister with facts := foreignInfo } }

set_option maxRecDepth 8192
set_option maxHeartbeats 650000

theorem unpublished_fact_is_inopposable_unless_the_third_party_actually_knows_it :
    omitted.notOpposable.established ∧ unpublished.notOpposable.established ∧
    correctDisclosure.notOpposable.established false ∧ stillBefore.notOpposable.established ∧
    noLongerBefore.notOpposable.established false ∧
    knownOmission.knowledgeException.established ∧ knownOmission.notOpposable.established false ∧
    omitted.knowledgeException.established false ∧
    !(unresolvedPublication.notOpposable.established || unresolvedPublication.notOpposable.established false) ∧
    !(unknownKnowledge.knowledgeException.established || unknownKnowledge.knowledgeException.established false) ∧
    taxAssessment.notOpposable.established false ∧ voluntaryFact.notOpposable.established false := by decide

theorem evident_abuse_and_collusion_limit_reliance_on_apparent_authority :
    protectedRepresentative.protected.established ∧ protectedRepresentative.abuseBarsReliance.established false ∧
    evidentAbuse.abuseBarsReliance.established ∧ evidentAbuse.protected.established false ∧
    bribedCounterparty.abuseBarsReliance.established ∧ abuseKnown.abuseBarsReliance.established ∧
    !(abuseOpen.protected.established || abuseOpen.protected.established false) := by decide

theorem grace_period_uses_publication_date_and_both_elements_of_proven_ignorance :
    withinGrace.graceApplies.established ∧ withinGrace.opposable.established false ∧
    lastOfGrace.graceApplies.established ∧ firstAfterGrace.graceApplies.established false ∧
    becameAvailableLater.graceApplies.established ∧
    wellAfter.opposable.established ∧ unprovenIgnorance.opposable.established ∧
    shouldHaveKnown.graceApplies.established false ∧
    !(negligenceOpen.opposable.established || negligenceOpen.opposable.established false) ∧
    noAct.graceApplies.established false ∧ unpublishedTruth.opposable.established false := by decide

theorem incorrect_entries_require_matching_publication_and_the_selected_attribution_rule :
    incorrect.mayInvoke.established ∧ knownInaccuracy.mayInvoke.established false ∧
    knownInaccuracy.knowledgeException.established ∧ incorrect.knowledgeException.established false ∧
    incorrectButNotPublished.mayInvoke.established false ∧ trueEntry.mayInvoke.established false ∧
    attributedError.mayInvoke.established ∧ fabricatedApplication.mayInvoke.established false ∧
    !(unknownInaccuracy.mayInvoke.established || unknownInaccuracy.mayInvoke.established false) ∧
    !(disputedTest.mayInvoke.established || disputedTest.mayInvoke.established false) := by decide

theorem branch_publicity_depends_on_the_correct_court_and_the_kind_of_information :
    domesticBranch.domesticBranchCourtControls.established ∧ domesticBranchUnregistered.domesticBranchCourtControls.established false ∧
    domesticHeadOffice.domesticBranchCourtControls.established false ∧
    (branchVenueEntry.publishedInTime foreignOwnerSource).established ∧
    (wrongVenueEntry.publishedInTime foreignOwnerSource).established false ∧
    (wrongVenuePublication.publishedInTime foreignOwnerSource).established false ∧
    foreignInfo.excludedBranchSheet.established ∧ ordinaryCompanyRecord.excludedBranchSheet.established false ∧
    !(unclearBranchSheet.excludedBranchSheet.established || unclearBranchSheet.excludedBranchSheet.established false) ∧
    omittedButExcluded.notOpposable.established false ∧ correctButExcluded.opposable.established false ∧
    incorrectButExcluded.mayInvoke.established false := by decide

private def row (id details : String) (answers : List (Branch String)) : PackageCase :=
  ⟨"hgb-publicity-" ++ id, details, answers, review.asOf.tick?, [], []⟩

private def outcome (source text : String) (guard : Guard) : Branch String :=
  review.finding source [source] text guard

private def negative (id text : String) (value : NegativePublicity) : PackageCase := row id text [
  outcome omissionSource "Die nicht vollständig offengelegte Tatsache kann dem Dritten nicht entgegengehalten werden" value.notOpposable,
  outcome knowledgeSource "Durch positive Kenntnis entfällt der Schutz wegen fehlender Offenlegung" value.knowledgeException]

private def normal (id text : String) (value : CorrectPublicity) : PackageCase := row id text [
  outcome publishedSource "Die richtig eingetragene und bekannt gemachte Tatsache ist dem Dritten entgegenzuhalten" value.opposable,
  outcome graceSource "Rechtshandlung in der Schutzfrist und belegte Unkenntnis begründen die Ausnahme" value.graceApplies]

private def inaccurate (id text : String) (value : IncorrectPublicity) : PackageCase := row id text [
  outcome errorSource "Der Dritte darf sich auf die bekannt gemachte unrichtige Eintragung berufen" value.mayInvoke,
  outcome knewErrorSource "Der Dritte kannte die Unrichtigkeit positiv und verliert den Schutz" value.knowledgeException]

private def abuse (id text : String) (value : RepresentativeReliance) : PackageCase := row id text [
  review.finding "abuse-bars-apparent-authority" [abuseSource] "Missbrauch begrenzt den Rechtsschein aus der fehlenden Offenlegung" value.abuseBarsReliance,
  review.finding "apparent-authority-protects" [abuseSource] "Berufung auf den Rechtsschein der Vertretungsmacht greift" value.protected]

private def branchCourtCase (id text : String) (value : RegisterEvidence) : PackageCase := row id text [
  outcome foreignOwnerSource "Eintragung und Bekanntmachung stammen vom Gericht der betroffenen Zweigniederlassung"
    (value.publishedInTime foreignOwnerSource)]

def cases : List PackageCase := [
  negative "no-entry" "Die Abberufung des Geschäftsführers wurde weder eingetragen noch bekannt gemacht." omitted,
  negative "unpublished-entry" "Die Abberufung steht im Register; die Eintragung war beim Vertragsschluss noch nicht bekannt gemacht." unpublished,
  negative "published-true" "Die richtig eingetragene Abberufung war bereits bekannt gemacht." correctDisclosure,
  negative "positive-knowledge" "Der Vertragspartner kennt den wirksamen Abberufungsbeschluss bereits." knownOmission,
  negative "knowledge-open" "Positive Kenntnis des Geschäftspartners ist offen." unknownKnowledge,
  negative "publication-open" "Die Bekanntmachung der eingetragenen Tatsache ist streitig." unresolvedPublication,
  negative "before-day-end" "Der Vertrag kommt vor Ablauf des Eintragungstags ohne zeitlich abweichenden Nachweis zustande." stillBefore,
  negative "earlier-access-proved" "Der Vertrag kommt nach bereits nachgewiesener Abrufbarkeit am Eintragungstag zustande." noLongerBefore,
  negative "tax-assessment" "Die Registerlage wird allein in einem hoheitlichen Festsetzungsverfahren herangezogen." taxAssessment,
  negative "voluntary-fact" "Die mitgeteilte Angabe unterliegt keiner gesetzlichen Eintragungspflicht." voluntaryFact,
  abuse "ordinary-representation" "Die nicht offengelegte Abberufung begegnet einem redlichen Geschäftspartner ohne Verdachtsmomente." protectedRepresentative,
  abuse "evident-abuse" "Massive Verdachtsmomente legen dem Geschäftspartner eine Rückfrage beim Vertretenen auf." evidentAbuse,
  abuse "collusion" "Geschäftsgegner und Handelnder wirken bewusst zum Nachteil des Vertretenen zusammen." bribedCounterparty,
  abuse "known-abuse" "Der Geschäftspartner kennt den Missbrauch, während die Abberufung noch nicht offengelegt ist." abuseKnown,
  abuse "abuse-open" "Die objektive Evidenz des behaupteten Missbrauchs ist noch ungeklärt." abuseOpen,
  normal "within-grace" "Für die Rechtshandlung in der Schutzfrist weist der Dritte fehlende Kenntnis und fehlendes Kennenmüssen nach." withinGrace,
  normal "last-grace-day" "Die Rechtshandlung fällt in den fünfzehnten vollen Tag nach dem vermuteten Bekanntmachungszeitpunkt." lastOfGrace,
  normal "after-grace" "Die Rechtshandlung wird nach Ablauf der Schutzfrist vorgenommen." firstAfterGrace,
  normal "later-retrieval" "Die abweichend belegte tatsächliche spätere Abrufbarkeit verschiebt das Fristende." becameAvailableLater,
  normal "well-after" "Die richtig eingetragene Tatsache ist nach Ablauf der Schutzfrist bekannt gemacht." wellAfter,
  normal "ignorance-not-proven" "Der Dritte kann die behauptete Unkenntnis nicht beweisen." unprovenIgnorance,
  normal "should-have-known" "Der Dritte konnte fehlendes Kennenmüssen nicht nachweisen." shouldHaveKnown,
  normal "factual-ignorance-open" "Der Nachweis zum Kennenmüssen ist offen." negligenceOpen,
  normal "other-business-matter" "Der Vorgang ist eine Angelegenheit des Geschäftsverkehrs ohne die durch Absatz 2 Satz 2 geschützte Rechtshandlung." noAct,
  normal "never-published" "Eine Eintragung ist erwiesen, eine Bekanntmachung ist ausgeblieben." unpublishedTruth,
  inaccurate "wrong-published" "Der erstmals abrufbare Eintrag gibt die Vertretungsbefugnis materiell falsch wieder." incorrect,
  inaccurate "actual-knowledge-of-error" "Der Dritte kennt die Unrichtigkeit der veröffentlichten Eintragung." knownInaccuracy,
  inaccurate "wrong-unpublished" "Die inhaltlich fehlerhafte Eintragung wurde noch nicht bekannt gemacht." incorrectButNotPublished,
  inaccurate "correct-record" "Die eingetragene Vertretungsbefugnis entspricht der materiellen Rechtslage." trueEntry,
  inaccurate "error-knowledge-open" "Die Kenntnis des Dritten von der Unrichtigkeit ist offen." unknownInaccuracy,
  inaccurate "attributed" "Nach dem modifizierten Veranlasserprinzip ist die unrichtige Eintragung der Gesellschaft zuzurechnen." attributedError,
  inaccurate "forged-without-attribution" "Die Fälschung der Anmeldung ist der Gesellschaft nicht zuzurechnen; die Prüfung folgt dem modifizierten Veranlasserprinzip." fabricatedApplication,
  inaccurate "choice-of-attribution-open" "Welcher Maßstab für die Zurechnung der Fehleintragung anzuwenden ist, bleibt offen." disputedTest,
  branchCourtCase "local-branch-court" "Der einschlägige Eintrag befindet sich beim Gericht der eingetragenen inländischen Zweigniederlassung." branchVenueEntry,
  branchCourtCase "head-office-register" "Der Beleg stammt vom Gericht des Sitzes statt vom Gericht der Zweigniederlassung." wrongVenueEntry,
  branchCourtCase "head-office-publication" "Der Eintrag gehört zur Zweigniederlassung; die belegte Bekanntmachung stammt aber vom Gericht des Sitzes." wrongVenuePublication,
  branchCourtCase "unregistered-branch" "Eine inländische Zweigniederlassung ist noch nicht im Handelsregister eingetragen." { branchVenueEntry with facts := domesticBranchUnregistered },
  branchCourtCase "head-office-domestic" "Die Hauptniederlassung liegt im Inland." { branchVenueEntry with facts := domesticHeadOffice },
  row "foreign-branch-company-sheet" "Auf dem Blatt der Kapitalgesellschaft stehen gezielt die Daten ihrer ausländischen Zweigniederlassung."
    [outcome foreignBranchInformationSource "Die Publizitätswirkungen der Absätze 1 bis 3 sind für diese ausländische Zweigniederlassungsangabe ausgeschlossen" foreignInfo.excludedBranchSheet],
  row "ordinary-company-data" "Die Angabe auf dem Blatt der Kapitalgesellschaft betrifft die Gesellschaft selbst."
    [outcome foreignBranchInformationSource "Die Publizitätswirkungen der Absätze 1 bis 3 sind für diese ausländische Zweigniederlassungsangabe ausgeschlossen" ordinaryCompanyRecord.excludedBranchSheet],
  row "branch-sheet-relation-open" "Die Zuordnung der Angabe zur ausländischen Zweigniederlassung ist noch ungeklärt."
    [outcome foreignBranchInformationSource "Die Publizitätswirkungen der Absätze 1 bis 3 sind für diese ausländische Zweigniederlassungsangabe ausgeschlossen" unclearBranchSheet.excludedBranchSheet]
]

end GermanLegalLean.HGB.CommercialRegisterPublicity.Examples

namespace GermanLegalLean.HGB.CommercialRegisterPublicity

def package : BGB.Package :=
  ⟨"commercial-register-publicity", "Publizität des Handelsregisters nach § 15 HGB", Examples.cases⟩

end GermanLegalLean.HGB.CommercialRegisterPublicity
