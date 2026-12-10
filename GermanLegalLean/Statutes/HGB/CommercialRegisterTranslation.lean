import GermanLegalLean.Statutes.HGB.CommercialRegisterAccess

namespace GermanLegalLean.HGB.CommercialRegisterTranslation

open BGB.AvoidanceGrounds (Moment Observation)
open CompanyRegister (Assessment)
open CommercialRegisterAccess (Material Retrieval CourtRequest Certification)

abbrev voluntarySource := "hgb.11.1.1.supplementary-official-language-filing"
abbrev noticeSource := "hgb.11.1.2.suitable-translation-notice"
abbrev accessSource := "hgb.11.1.3.corresponding-register-access"
abbrev adverseSource := "hgb.11.2.1.translation-not-opposable-to-third-party"
abbrev relianceSource := "hgb.11.2.1.third-party-may-rely-on-translation"
abbrev knowledgeSource := "hgb.11.2.1.exception-for-proved-knowledge"

def ehugStart : Moment := ⟨date("2007-01-01"),0⟩

def officialEULanguage (code : String) (whenFiled : Moment) : Bool :=
  if code == "hr" then (⟨date("2013-07-01"),0⟩ : Moment).noLaterThan whenFiled
  else ["bg","cs","da","de","el","en","es","et","fi","fr","ga","hu","it","lt","lv","mt","nl","pl","pt",
    "ro","sk","sl","sv"].contains code

structure Translation where
  assessment : Assessment
  original : Material
  id : String
  language : String
  submitted : Observation
  supplemental : Evidence := .unknown
  sameSubject : Evidence := .unknown
  deriving Repr

def Translation.filingPermitted (t : Translation) : Guard := .all [
  t.assessment.scope voluntarySource,
  .check "Die elektronische Offenlegung nach § 11 HGB ist auf den Zeitpunkt anwendbar"
    (ehugStart.noLaterThan t.assessment.asOf),
  t.original.belongsToRegister t.assessment.asOf voluntarySource,
  .check "Original und Übersetzung sind einzeln bezeichnet" (!t.id.isEmpty && t.id != t.original.id),
  .fact "Die Übersetzung ergänzt die rechtlich maßgebliche Fassung" t.supplemental [voluntarySource],
  .fact "Die Übersetzung bezieht sich auf dasselbe Dokument oder den Inhalt derselben Eintragung"
    t.sameSubject [voluntarySource],
  .check "Für die Übersetzung ist eine im maßgeblichen Zeitpunkt zugelassene Amtssprache gewählt"
    (officialEULanguage t.language (t.submitted.when?.getD t.assessment.asOf))]

def Translation.filed (t : Translation) (asOf : Moment) (source : String) : Guard := .all [
  t.filingPermitted,
  t.submitted.seen asOf "Genau diese Übersetzung wurde zum Handelsregister eingereicht" [source],
  match t.submitted.when? with
  | some day => .check "Die Einreichung liegt im Geltungszeitraum der Norm" (ehugStart.noLaterThan day)
  | none => .fact "Zeit der Einreichung der Übersetzung" .unknown [source]]

structure TranslationNotice where
  translation : Translation
  suitableReference : Evidence := .unknown
  registerLinked : Evidence := .unknown
  originalSuperseded : Evidence := .unknown
  outdatedIndicated : Evidence := .unknown
  deriving Repr

def TranslationNotice.required (n : TranslationNotice) : Guard :=
  n.translation.filed n.translation.assessment.asOf noticeSource

def TranslationNotice.complies (n : TranslationNotice) : Guard := .all [
  n.required,
  .fact "Auf die konkrete Übersetzung wird in geeigneter Weise hingewiesen" n.suitableReference [noticeSource],
  .fact "Die Übersetzung ist ihrem Ursprungsdokument oder derselben Eintragung und dem Registerblatt zugeordnet"
    n.registerLinked [noticeSource],
  match n.originalSuperseded with
  | .yes => .fact "Der Hinweis weist auf den abweichenden Stand dieser Übersetzung hin"
      n.outdatedIndicated [noticeSource]
  | .no => .deny (.fact "Ein überholter Hinweis ist nach Einreichung der aktualisierten Übersetzung noch vorhanden"
      n.outdatedIndicated [noticeSource])
  | state => .fact "Stand der Übersetzung gegenüber der Originalfassung" state [noticeSource]]

inductive AccessRequest where
  | inspect (material : Material) (retrieval : Retrieval)
  | paperTransmission (request : CourtRequest)
  | certify (certification : Certification)
  | print (request : CourtRequest)
  | transcript (request : CourtRequest)
  | officialForm (request : CourtRequest) (transcript : Bool) (waived : Evidence)
  deriving Repr

def AccessRequest.material : AccessRequest → Material
  | .inspect material _ => material
  | .paperTransmission request | .print request | .transcript request | .officialForm request .. => request.material
  | .certify certification => certification.request.material

def AccessRequest.underSection9 : AccessRequest → Guard
  | .inspect material retrieval => material.publicInspection retrieval
  | .paperTransmission request => request.paperTransmission
  | .certify certification => certification.authenticated
  | .print request => request.print
  | .transcript request => request.transcript
  | .officialForm request forTranscript waived => request.officialForm forTranscript waived

def Translation.correspondingAccess (t : Translation) (r : AccessRequest) : Guard := .all [
  t.filed t.assessment.asOf accessSource,
  .check "Der Antrag betrifft genau diese Übersetzung auf demselben Registerblatt"
    (r.material.id == t.id && r.material.register.collection.id == t.original.register.collection.id &&
      r.material.registerSheet == t.original.registerSheet),
  r.underSection9]

structure KnowledgeEvidence where
  originalId : String
  personId : String
  learned : Observation
  substantiveKnowledge : Evidence := .unknown
  provedByRegistrant : Evidence := .unknown
  deriving Repr

inductive KnowledgeRecord where
  | noProof | proof (evidence : KnowledgeEvidence) | unresolved
  deriving Repr

structure Conflict where
  translation : Translation
  registrant : String
  thirdParty : String
  relevantTime : Moment
  qualifiesAsThirdParty : Evidence := .unknown
  registrantMatchesOriginal : Evidence := .unknown
  differsFromOriginal : Evidence := .unknown
  knowledge : KnowledgeRecord := .unresolved
  deriving Repr

def Conflict.scope (c : Conflict) (source : String) : Guard := .all [
  c.translation.filed c.relevantTime source,
  .check "Eingetragener und Dritter sind verschiedene Personen und der maßgebliche Zeitpunkt liegt nicht nach dem Prüfzeitpunkt"
    (!c.registrant.isEmpty && !c.thirdParty.isEmpty && c.registrant != c.thirdParty &&
      c.relevantTime.noLaterThan c.translation.assessment.asOf),
  .fact "Der Eingetragene ist dem Gegenstand der Originalfassung zugeordnet" c.registrantMatchesOriginal [source],
  .fact "Der Betroffene ist im konkreten Rechtsverhältnis Dritter" c.qualifiesAsThirdParty [source],
  .fact "Die eingereichte Übersetzung weicht im fraglichen Inhalt von der Originalfassung ab" c.differsFromOriginal [source]]

def Conflict.provedKnowledge (c : Conflict) : Guard :=
  match c.knowledge with
  | .noProof => .bottom
  | .unresolved => .fact "Der Nachweis der Kenntnis der tatsächlich maßgeblichen Originalfassung ist ungeklärt"
      .unknown [knowledgeSource]
  | .proof e => .all [
    .check "Der Nachweis gehört zur maßgeblichen Originalfassung und zu diesem Dritten"
      (e.originalId == c.translation.original.id && e.personId == c.thirdParty),
    e.learned.seen c.relevantTime "Kenntnis im maßgeblichen Zeitpunkt" [knowledgeSource],
    .fact "Der Dritte kannte den Inhalt der Originalfassung" e.substantiveKnowledge [knowledgeSource],
    .fact "Der Eingetragene hat diese Kenntnis nachgewiesen" e.provedByRegistrant [knowledgeSource]]

def Conflict.translationNotOpposable (c : Conflict) : Guard := c.scope adverseSource

def Conflict.mayRely (c : Conflict) : Guard := .all [c.scope relianceSource, .deny c.provedKnowledge]

def Conflict.relianceExcluded (c : Conflict) : Guard := .all [c.scope knowledgeSource, c.provedKnowledge]

end GermanLegalLean.HGB.CommercialRegisterTranslation
