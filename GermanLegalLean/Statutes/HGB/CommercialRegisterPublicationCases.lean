import GermanLegalLean.Statutes.HGB.CommercialRegisterPublication
import GermanLegalLean.Statutes.HGB.CommercialRegisterAccessCases

namespace GermanLegalLean.HGB.CommercialRegisterPublication.Examples

open BGB (Package PackageCase)
open BGB.AvoidanceGrounds (Moment Observation)
open CompanyRegister (Assessment)

def review : Assessment :=
  { CommercialRegisterAccess.Examples.review with subject := "Handelsregister · Bekanntmachung H10" }
def channel : Channel := ⟨review,CommercialRegister.Examples.official,"Bestimmtes Registerportal",.yes⟩
def entry : CommercialRegisterEntry.EntryAssessment := CommercialRegisterEntry.Examples.entry
def courtNotice : Notice :=
  ⟨channel,"Bekanntmachung H10",channel.register.collection.keeper,
    .occurred CommercialRegisterEntry.Examples.readyAt,.yes,.yes⟩
def unauthorisedNotice : Notice := { courtNotice with legalGroundPrescribed := .no }
def unknownNoticeGround : Notice := { courtNotice with legalGroundPrescribed := .unknown }

def dayEnd : Moment := ⟨date("2026-10-14"),0⟩
def earlierAccess : Moment := ⟨date("2026-10-13"),3600⟩
def laterAccess : Moment := ⟨date("2026-10-14"),3600⟩

def certificate (id : String) (time : Moment) (provesFirst : Evidence) : RetrievalObservation :=
  ⟨channel.register.collection.id,id,channel.system,.occurred time,.yes,provesFirst⟩

def ordinary : Publication := ⟨channel,.entry entry,.noContraryEvidence⟩
def beforeDayEnd : Publication := { ordinary with channel := { channel with assessment := { review with asOf := earlierAccess } } }
def noticed : Publication := ⟨channel,.notice courtNotice,.noContraryEvidence⟩
def earlierProof : Publication := { ordinary with proof := .recorded (certificate entry.entry earlierAccess .no) }
def laterProof : Publication := { ordinary with proof := .recorded (certificate entry.entry laterAccess .yes) }
def laterAccessOnly : Publication := { ordinary with proof := .recorded (certificate entry.entry laterAccess .no) }
def laterOpen : Publication := { ordinary with proof := .recorded (certificate entry.entry laterAccess .disputed) }
def wrongEntryProof : Publication := { ordinary with proof := .recorded (certificate "Andere Eintragung" earlierAccess .yes) }
def exactlyAtCutoff : Publication := { ordinary with proof := .recorded (certificate entry.entry dayEnd .yes) }
def earlyNotice : Publication := { noticed with proof := .recorded (certificate courtNotice.id earlierAccess .yes) }
def noticeWithoutGround : Publication := { earlyNotice with item := .notice unauthorisedNotice }

def entryProvision : Provision :=
  ⟨channel,entry,entry.entry,.registerEntry,.yes,.occurred earlierAccess,.yes⟩
def documentProvision : Provision := {
  entryProvision with subjectId := "Eingereichte Satzung", material := .filedDocument (.occurred earlierAccess) .yes
}
def restrictedDocument : Provision :=
  { documentProvision with material := .filedDocument (.occurred earlierAccess) .no }
def accessOpen : Provision :=
  { documentProvision with material := .filedDocument (.occurred earlierAccess) .unknown }
def delayedProvision : Provision := { documentProvision with provided := .occurred laterAccess, withoutCulpableDelay := .no }

def joint : JointArrangement := .system CommercialRegisterAccess.Examples.jointSystem
def processing : JointArrangement := .processing CommercialRegisterAccess.Examples.operatorAgreement

def isAt (event : Option Moment) (expected : Moment) : Bool :=
  event.any (fun actual => actual.noLaterThan expected && expected.noLaterThan actual)

set_option maxRecDepth 8192

theorem actual_first_retrievability_requires_the_same_document_and_designated_system :
    earlyNotice.firstAvailability.established ∧ laterProof.firstAvailability.established ∧
    earlierProof.firstAvailability.established false ∧ wrongEntryProof.firstAvailability.established false ∧
    (joint.corresponds .yes).established ∧ (processing.corresponds .yes).established ∧
    (processing.corresponds .no).established false := by decide

theorem rebuttable_presumption_uses_day_end_unless_the_required_proof_displaces_it :
    ordinary.presumedAtEnd.established ∧ isAt ordinary.legallyEstablishedAt dayEnd ∧
    beforeDayEnd.presumedAtEnd.established false ∧ isAt noticed.legallyEstablishedAt dayEnd ∧
    earlierProof.earlier.established ∧ isAt earlierProof.legallyEstablishedAt earlierAccess ∧
    laterProof.later.established ∧ isAt laterProof.legallyEstablishedAt laterAccess ∧
    laterAccessOnly.later.established false ∧ laterAccessOnly.presumedAtEnd.established ∧
    isAt exactlyAtCutoff.legallyEstablishedAt dayEnd ∧
    !laterOpen.presumedAtEnd.established ∧ !laterOpen.later.established ∧
    isAt wrongEntryProof.legallyEstablishedAt dayEnd := by decide

theorem other_facts_and_document_availability_have_different_conditions :
    courtNotice.authorised.established ∧ unauthorisedNotice.authorised.established false ∧
    !unknownNoticeGround.authorised.established ∧ noticeWithoutGround.firstAvailability.established false ∧
    entryProvision.timely.established ∧ documentProvision.timely.established ∧
    restrictedDocument.required.established false ∧
    !(accessOpen.required.established || accessOpen.required.established false) ∧
    delayedProvision.required.established ∧ delayedProvision.timely.established false := by decide

private def row (id description : String) (a : Assessment) (answers : List (BGB.Branch String)) : PackageCase :=
  ⟨"hgb-publication-" ++ id,description,answers,a.asOf.tick?,[],[]⟩

private def publicationCase (id description : String) (p : Publication) : PackageCase :=
  let a := p.channel.assessment
  let observed := match p.proof with
    | .recorded event => event.retrieved.when?
    | _ => none
  let finding (findingId source outcome : String) (guard : Guard) (time : Option Moment) : BGB.Branch String :=
    ⟨findingId,[source],a.subject,outcome,guard,if guard.established then time >>= Moment.tick? else none⟩
  row id description a [
    finding "actual-first-availability" publicEffectSource
      "Erstmalige Abrufbarkeit im bestimmten Registersystem ist nachgewiesen" p.firstAvailability observed,
    finding "day-end-publication" presumptionSource
      "Die Bekanntmachung gilt mit Ablauf des Registertages als erfolgt" p.presumedAtEnd p.nominalDayEnd,
    finding "earlier-publication" earlierSource
      "Eine vor Tagesablauf bereits bestehende Abrufmöglichkeit ist nachgewiesen" p.earlier observed,
    finding "later-publication" laterSource
      "Ein späterer Zeitpunkt ist als erstmalige Abrufbarkeit nachgewiesen" p.later observed
  ]

private def arrangementCase (id description : String) (r : JointArrangement) (covers : Evidence) : PackageCase :=
  row id description review [
    review.finding "corresponding-joint-system-or-agreement" [commonSystemSource]
      "Gemeinschaftssystem oder Abwicklungsvereinbarung gilt entsprechend für diese Registerbekanntmachung" (r.corresponds covers)]

private def noticeCase (id description : String) (n : Notice) : PackageCase :=
  let a := n.channel.assessment
  row id description a [
    a.finding "other-register-notice" [noticeSource] "Registergericht kann diese sonstige oder zusätzliche Tatsache bekannt machen" n.authorised]

private def provisionCase (id description : String) (p : Provision) : PackageCase :=
  let a := p.channel.assessment
  row id description a [
    a.finding "prompt-provision-required" [promptProvisionSource] "Das Register muss Eintragung oder Unterlage unverzüglich zum Abruf bereitstellen"
      p.required,
    a.finding "prompt-provision-complied" [promptProvisionSource] "Die konkrete Bereitstellung im Registersystem erfolgte unverzüglich"
      p.timely]

def cases : List PackageCase := [
  publicationCase "entry-day-end" "Tagesablauf ist erreicht. Ein Gegenbeweis für die Eintragung liegt nicht vor." ordinary,
  publicationCase "before-day-end" "Die Eintragung ist wirksam. Ihr Tag ist noch nicht abgelaufen." beforeDayEnd,
  publicationCase "notice-day-end" "Tagesablauf ist erreicht. Ein Gegenbeweis für die Registerbekanntmachung liegt nicht vor." noticed,
  publicationCase "earlier-retrieval" "Ein Registerausdruck belegt die Abrufbarkeit vor Tagesablauf, ohne den genauen Erstzeitpunkt zu belegen."
    earlierProof,
  publicationCase "later-first-retrieval" "Eine spätere Abrufbarkeit und das Fehlen jeder vorherigen Abrufbarkeit sind belegt." laterProof,
  publicationCase "later-retrieval-only" "Ein späterer Abruf ist belegt. Ob er der erste war, lässt sich daraus nicht ableiten." laterAccessOnly,
  publicationCase "earlier-retrieval-disputed" "Vorherige Abrufbarkeit für den vorgesehenen späteren Erstzeitpunkt ist streitig." laterOpen,
  publicationCase "unrelated-printout" "Der vorgelegte Registerausdruck betrifft eine andere Eintragung." wrongEntryProof,
  publicationCase "exact-cutoff" "Erstmalige Abrufbarkeit ist genau zum Tagesablauf belegt." exactlyAtCutoff,
  publicationCase "notice-first-retrieval" "Die erste Abrufbarkeit einer zulässigen zusätzlichen Bekanntmachung ist belegt." earlyNotice,
  publicationCase "notice-without-legal-ground" "Abruf belegt eine Veröffentlichung ohne gesetzliche Bekanntmachungsgrundlage."
    noticeWithoutGround,
  arrangementCase "joint-system" "Das gemeinsame Registerportal umfasst Bekanntmachungen der beteiligten Länder." joint .yes,
  arrangementCase "transfer-processing" "Länder übertragen die Abwicklung der Bekanntmachungen durch passende Vereinbarung." processing .yes,
  arrangementCase "agreement-outside-scope" "Die Abwicklungsvereinbarung erfasst keine Bekanntmachungen." processing .no,
  noticeCase "authorised-notice" "Das zuständige Registergericht verfügt eine gesetzlich vorgesehene zusätzliche Bekanntmachung." courtNotice,
  noticeCase "no-statutory-basis" "Für diese zusätzliche Tatsache fehlt ein gesetzlich bestimmter Bekanntmachungsfall." unauthorisedNotice,
  noticeCase "notice-basis-open" "Die gesetzliche Grundlage des konkreten Bekanntmachungsfalls bleibt offen." unknownNoticeGround,
  provisionCase "entry-provided" "Die Eintragung wird im bestimmten System unverzüglich bereitgestellt." entryProvision,
  provisionCase "public-document-provided" "Ein zur unbeschränkten Einsicht bestimmtes Dokument wird unverzüglich bereitgestellt."
    documentProvision,
  provisionCase "restricted-document" "Das Dokument unterliegt nicht der unbeschränkten Einsicht." restrictedDocument,
  provisionCase "inspection-open" "Umfang der unbeschränkten Einsicht nach § 9 ist ungeklärt." accessOpen,
  provisionCase "culpable-delay" "Die erforderliche Abrufbereitstellung verzögert sich schuldhaft." delayedProvision
]

end GermanLegalLean.HGB.CommercialRegisterPublication.Examples

namespace GermanLegalLean.HGB.CommercialRegisterPublication

def package : BGB.Package :=
  ⟨"commercial-register-publication","Abrufbereitstellung und Bekanntmachungszeitpunkt nach § 10 HGB",Examples.cases⟩

end GermanLegalLean.HGB.CommercialRegisterPublication
