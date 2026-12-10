import GermanLegalLean.Statutes.HGB.CommercialRegisterTranslation
import GermanLegalLean.Statutes.HGB.CommercialRegisterAccessCases

namespace GermanLegalLean.HGB.CommercialRegisterTranslation.Examples

open BGB (Branch PackageCase)
open BGB.AvoidanceGrounds (Moment Observation)
open CompanyRegister (Assessment)
open CommercialRegisterAccess (Material CourtRequest Certification)

def review : Assessment :=
  { CommercialRegisterAccess.Examples.review with subject := "Handelsregister · Übersetzung" }

def original := CommercialRegisterAccess.Examples.entry

def filedAt : Moment := ⟨date("2026-03-15"),3600⟩

def relevantTime : Moment := ⟨date("2026-03-16"),7200⟩

def english : Translation := ⟨review,original,"Englische Fassung", "en",.occurred filedAt,.yes,.yes⟩
def irish : Translation := { english with language := "ga" }
def nonEU : Translation := { english with language := "ja" }
def primaryOnly : Translation := { english with supplemental := .no }
def fromDocument : Translation := { english with original := CommercialRegisterAccess.Examples.document, language := "fr" }
def mismatch : Translation := { english with sameSubject := .no }
def unfiled : Translation := { english with submitted := .absent }

def correctNotice : TranslationNotice := ⟨english,.yes,.yes,.no,.no⟩
def missingNotice : TranslationNotice := { correctNotice with suitableReference := .no }
def stale : TranslationNotice := { correctNotice with originalSuperseded := .yes }
def indicatedStale : TranslationNotice := { stale with outdatedIndicated := .yes }
def obsoleteMarker : TranslationNotice := { correctNotice with outdatedIndicated := .yes }

def ageOpen : TranslationNotice := { correctNotice with originalSuperseded := .unknown }
def unfiledNotice : TranslationNotice := { correctNotice with translation := unfiled }

def translationMaterial : Material :=
  { original with id := english.id, content := .filedDocument .availableElectronically (.occurred filedAt) .yes }

def singleRetrieval : AccessRequest := .inspect translationMaterial CommercialRegisterAccess.Examples.ordinaryRetrieval

def wrongMaterial : AccessRequest := .inspect original CommercialRegisterAccess.Examples.ordinaryRetrieval

def bulkRetrieval : AccessRequest := .inspect translationMaterial ⟨.yes,.recorded [original.registerSheet,"HRA 10"]⟩

def copyRequest : CourtRequest := ⟨translationMaterial,.occurred relevantTime,.no⟩

def assuredCopy : Certification := ⟨copyRequest,original.register.collection.keeper,.yes,.yes,.yes⟩

def unverifiedCopy : Certification := { assuredCopy with eidasTrustService := .unknown }

def nonOpposable : Conflict := ⟨english,"Firma A","Person B",relevantTime,.yes,.yes,.yes,.noProof⟩

def known : KnowledgeEvidence := ⟨original.id,nonOpposable.thirdParty,.occurred filedAt,.yes,.yes⟩

def withKnowledge : Conflict := { nonOpposable with knowledge := .proof known }

def awarenessOnly : Conflict := { withKnowledge with knowledge := .proof { known with substantiveKnowledge := .no } }

def staleProof : Conflict := { withKnowledge with knowledge := .proof { known with originalId := "Frühere Eintragung" } }

def lateProof : Conflict := { withKnowledge with knowledge := .proof { known with learned := .occurred review.asOf } }

def withoutDifference : Conflict := { withKnowledge with differsFromOriginal := .no }

def openKnowledge : Conflict := { nonOpposable with knowledge := .unresolved }

def contestedDifference : Conflict := { nonOpposable with differsFromOriginal := .disputed }

def incompleteFiling : Conflict := { nonOpposable with translation := unfiled }

set_option maxRecDepth 8192

theorem filing_is_supplemental_and_uses_an_official_language :
    english.filingPermitted.established ∧ irish.filingPermitted.established ∧
    fromDocument.filingPermitted.established ∧ nonEU.filingPermitted.established false ∧
    primaryOnly.filingPermitted.established false ∧ mismatch.filingPermitted.established false := by decide

theorem notice_identifies_and_marks_an_outdated_translation :
    correctNotice.complies.established ∧ missingNotice.required.established ∧ missingNotice.complies.established false ∧
    stale.complies.established false ∧ indicatedStale.complies.established ∧ obsoleteMarker.complies.established false ∧
    !(ageOpen.complies.established || ageOpen.complies.established false) ∧
    unfiledNotice.required.established false := by decide

theorem register_access_requires_the_specific_translation_and_the_matching_section_nine_procedure :
    (english.correspondingAccess singleRetrieval).established ∧
    (english.correspondingAccess (.print copyRequest)).established ∧
    (english.correspondingAccess (.certify assuredCopy)).established ∧
    (english.correspondingAccess bulkRetrieval).established false ∧
    (english.correspondingAccess wrongMaterial).established false ∧
    !(english.correspondingAccess (.certify unverifiedCopy)).established := by decide

theorem conflict_protection_is_asymmetric_and_knowledge_requires_a_specific_timely_proof :
    nonOpposable.translationNotOpposable.established ∧ nonOpposable.mayRely.established ∧
    withKnowledge.translationNotOpposable.established ∧ withKnowledge.mayRely.established false ∧
    withKnowledge.relianceExcluded.established ∧ awarenessOnly.mayRely.established ∧ staleProof.mayRely.established ∧
    lateProof.mayRely.established ∧ withoutDifference.translationNotOpposable.established false ∧
    incompleteFiling.mayRely.established false ∧ !(openKnowledge.mayRely.established || openKnowledge.mayRely.established false) := by decide

private def caseRow (id details : String) (answers : List (Branch String)) : PackageCase :=
  ⟨"hgb-translation-" ++ id,details,answers,review.asOf.tick?,[],[]⟩

private def filingCase (id text : String) (t : Translation) : PackageCase :=
  caseRow id text [review.finding "may-submit-translation" [voluntarySource]
    "Die ergänzende Übersetzung für denselben Registergegenstand darf eingereicht werden" t.filingPermitted]

private def noticeCase (id text : String) (n : TranslationNotice) : PackageCase :=
  caseRow id text [
    review.finding "notice-required" [noticeSource] "Die eingereichte Übersetzung ist in geeigneter Weise kenntlich zu machen" n.required,
    review.finding "notice-compliant" [noticeSource] "Der Hinweis ist dieser Übersetzung zugeordnet und weist gegebenenfalls ihren früheren Stand aus" n.complies]

private def accessCase (id text : String) (r : AccessRequest) : PackageCase :=
  caseRow id text [review.finding "corresponding-section-nine-access" [accessSource]
    "Die beantragte Registerleistung für diese Übersetzung ist in entsprechender Anwendung des § 9 eröffnet" (english.correspondingAccess r)]

private def conflictCase (id text : String) (c : Conflict) : PackageCase :=
  caseRow id text [
    review.finding "cannot-oppose-translation" [adverseSource] "Die abweichende Übersetzung kann dem Dritten nicht entgegengehalten werden" c.translationNotOpposable,
    review.finding "third-party-may-rely" [relianceSource] "Der Dritte kann sich auf die abweichende Übersetzung berufen" c.mayRely,
    review.finding "proof-of-knowledge-bars-reliance" [knowledgeSource] "Nachgewiesene Kenntnis der Originalfassung schließt die Berufung auf die Übersetzung aus" c.relianceExcluded]

def cases : List PackageCase := [
  filingCase "english" "Eine ergänzende englische Übersetzung des Inhalts der Registereintragung wird eingereicht." english,
  filingCase "irish" "Eine irische Übersetzung derselben Eintragung wird ergänzend eingereicht." irish,
  filingCase "document" "Eine französische Fassung ergänzt ein zum Register einzureichendes Dokument." fromDocument,
  filingCase "unlisted-language" "Eine japanische Fassung wird als zusätzliche Registerübersetzung angeboten." nonEU,
  filingCase "substitute-original" "Der Einreichende will die Originalfassung durch eine Übersetzung ersetzen." primaryOnly,
  filingCase "different-original" "Der übersetzte Text gehört zu einem anderen Dokument." mismatch,
  noticeCase "linked-notice" "Der Hinweis verknüpft die Übersetzung mit der aktuellen Originalfassung." correctNotice,
  noticeCase "no-notice" "Die eingereichte Übersetzung bleibt ohne geeigneten Hinweis." missingNotice,
  noticeCase "stale-without-mark" "Die Übersetzung ist veraltet und trägt keinen Hinweis auf ihren Stand." stale,
  noticeCase "stale-marked" "Der Registerhinweis kennzeichnet den älteren Stand der Übersetzung." indicatedStale,
  noticeCase "outdated-warning-retained" "Eine aktualisierte Übersetzung ist eingereicht. Der Hinweis auf die veraltete Fassung bleibt stehen." obsoleteMarker,
  noticeCase "currency-open" "Der aktuelle Stand der Übersetzung ist ungeklärt." ageOpen,
  noticeCase "not-filed" "Die Übersetzung ist erstellt, aber nicht eingereicht." unfiledNotice,
  accessCase "direct-inspection" "Ein einzelner Abruf betrifft die eingereichte Übersetzung." singleRetrieval,
  accessCase "official-print" "Beantragt ist ein Ausdruck desselben elektronischen Dokuments." (.officialForm copyRequest false .no),
  accessCase "wrong-record" "Der Antrag ist auf die Originalfassung statt auf die bezeichnete Übersetzung gerichtet." wrongMaterial,
  accessCase "multiple-sheets" "Ein Abruf bündelt Übersetzungen aus unterschiedlichen Registerblättern." bulkRetrieval,
  accessCase "court-authentication" "Der beantragte gerichtliche Abgleich und die Authentifizierung über einen Vertrauensdienst sind belegt." (.certify assuredCopy),
  accessCase "authentication-open" "Der Vertrauensdienst ist ungeklärt." (.certify unverifiedCopy),
  conflictCase "no-proof" "Abweichung ist belegt. Der Eingetragene hat keine Kenntnis des Dritten nachgewiesen." nonOpposable,
  conflictCase "proven-knowledge" "Der Eingetragene belegt die rechtzeitige Kenntnis des Inhalts der maßgeblichen Originalfassung." withKnowledge,
  conflictCase "awareness-only" "Der Dritte wusste, dass eine Originalfassung existiert. Ihren Inhalt kannte er nicht." awarenessOnly,
  conflictCase "previous-version" "Der Nachweis bezieht sich auf eine ältere Originalfassung." staleProof,
  conflictCase "knowledge-too-late" "Der Dritte erlangt Kenntnis des Originalinhalts erst nach dem maßgeblichen Zeitpunkt." lateProof,
  conflictCase "matching-texts" "Original und Übersetzung stimmen im geprüften Punkt überein." withoutDifference,
  conflictCase "knowledge-open" "Die Prüfung der nachgewiesenen Kenntnisse des Dritten steht aus." openKnowledge,
  conflictCase "difference-disputed" "Der maßgebliche zweisprachige Inhalt ist streitig." contestedDifference,
  conflictCase "private-translation" "Ein privat übersetzter Text wurde dem Handelsregister nicht eingereicht." incompleteFiling
]

end GermanLegalLean.HGB.CommercialRegisterTranslation.Examples

namespace GermanLegalLean.HGB.CommercialRegisterTranslation

def package : BGB.Package :=
  ⟨"commercial-register-translation","Übersetzungen und Drittschutz nach § 11 HGB",Examples.cases⟩

end GermanLegalLean.HGB.CommercialRegisterTranslation
