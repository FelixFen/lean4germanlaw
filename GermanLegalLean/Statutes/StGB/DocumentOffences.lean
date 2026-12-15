import GermanLegalLean.Statutes.StGB.Package

namespace GermanLegalLean.StGB.DocumentOffences

open GermanLegalLean.BGB

/-- Aussagenkennungen der Quellenakte `stgb-document-offences`. -/
def forgerySource := "stgb.267.1.1.forging-by-making-altering-using"
def forgeryAttemptSource := "stgb.267.2.1.attempt-punishable-document-offences"
def particularlySeriousSource := "stgb.267.3.1.particularly-serious-penalty"
def particularlySeriousCommercialSource := "stgb.267.3.2.1.commercial-or-gang-binding"
def particularlySeriousLossSource := "stgb.267.3.2.2.large-pecuniary-loss"
def particularlySeriousManyDocumentsSource := "stgb.267.3.2.3.many-documents-endangering-traffic"
def particularlySeriousOfficeAbuseSource := "stgb.267.3.2.4.abuse-of-office"
def gangCommercialSource := "stgb.267.4.1.gang-commercial-forgery"
def indirectFalseCertificationSource := "stgb.271.1.1.indirect-false-certification"
def useFalseCertificationSource := "stgb.271.2.1.using-false-certification"
def qualifiedIndirectSource := "stgb.271.3.1.qualified-indirect-false-certification"
def indirectAttemptSource := "stgb.271.4.1.attempt-punishable"
def officialIdAlterationSource := "stgb.273.1.1.1.altering-official-id"
def officialIdUseSource := "stgb.273.1.1.2.using-altered-official-id"
def officialIdSubsidiaritySource := "stgb.273.1.1.subsidiary-to-sections-267-and-274"
def officialIdAttemptSource := "stgb.273.2.1.attempt-punishable"
def suppressDocumentSource := "stgb.274.1.1.1.suppressing-document-or-technical-recording"
def suppressDataSource := "stgb.274.1.1.2.deleting-evidence-relevant-data"
def boundaryMarkSource := "stgb.274.1.1.3.removing-boundary-mark"
def suppressionAttemptSource := "stgb.274.2.1.attempt-punishable"

structure Facts where
  actSubject : String := "Tat T"
  actAt : Tick := 10
  asOf : Tick := 20
  /-- Urkunde: verkörperte Willenserklärung oder verkörperter Gedanke (Feststellung). -/
  embodiedDeclarationOrThought : Evidence := .unknown
  /-- Urkunde: der Aussteller ist aus der Urkunde erkennbar (Feststellung). -/
  issuerRecognizable : Evidence := .unknown
  /-- Urkunde: zur Beweissicherung geeignet (Feststellung). -/
  suitableForProof : Evidence := .unknown
  /-- Urkunde: zur Beweissicherung bestimmt (Feststellung). -/
  intendedForProof : Evidence := .unknown
  purposeDeceptionInLegalTraffic : Evidence := .unknown
  makesFakeDocument : Evidence := .unknown
  altersRealDocument : Evidence := .unknown
  usesFakeOrAlteredDocument : Evidence := .unknown
  attemptedDocumentForgery : Evidence := .unknown
  particularlySerious267 : Evidence := .unknown
  gangCommercial267 : Evidence := .unknown
  lesserSerious267Abs4 : Evidence := .unknown
  causesPublicRecording271 : Evidence := .unknown
  legallyRelevantContent271 : Evidence := .unknown
  publicRecordMedium271 : Evidence := .unknown
  recordingNotAtAll271 : Evidence := .unknown
  recordingOtherwise271 : Evidence := .unknown
  recordingWrongCapacity271 : Evidence := .unknown
  recordingByAnotherPerson271 : Evidence := .unknown
  usesFalseCertification271 : Evidence := .unknown
  qualified271 : Evidence := .unknown
  attempted271 : Evidence := .unknown
  officialIdentityCard273 : Evidence := .unknown
  altersOfficialIdEntryOrPage273 : Evidence := .unknown
  usesAlteredOfficialId273 : Evidence := .unknown
  threatenedUnder267Or274 : Evidence := .unknown
  attempted273 : Evidence := .unknown
  technicalRecording274 : Evidence := .unknown
  documentOrRecordingNotOwned274 : Evidence := .unknown
  intentToDisadvantage274 : Evidence := .unknown
  destroyDamagedSuppress274 : Evidence := .unknown
  evidenceRelevantData274 : Evidence := .unknown
  noExclusiveDisposalRight274 : Evidence := .unknown
  deleteSuppressDisableAlterData274 : Evidence := .unknown
  boundaryMark274 : Evidence := .unknown
  boundaryMarkAct274 : Evidence := .unknown
  attempted274 : Evidence := .unknown
  deriving Repr

inductive Outcome where
  | documentForgeryByMaking
  | documentForgeryByAltering
  | documentForgeryByUsing
  | attemptedDocumentForgery
  | particularlySeriousDocumentForgery
  | gangCommercialDocumentForgery
  | gangCommercialDocumentForgeryLesserCase
  | indirectFalseCertification
  | usingFalseCertification
  | qualifiedIndirectFalseCertification
  | attemptedIndirectFalseCertification
  | alteringOfficialId
  | usingAlteredOfficialId
  | attemptedOfficialIdAlteration
  | suppressingDocumentOrTechnicalRecording
  | deletingEvidenceRelevantData
  | removingBoundaryMark
  | attemptedDocumentSuppression
  deriving Repr

def Outcome.text : Outcome → String
  | .documentForgeryByMaking =>
      "Urkundenfälschung durch Herstellen einer unechten Urkunde zur Täuschung im Rechtsverkehr (§ 267 Abs. 1)."
  | .documentForgeryByAltering =>
      "Urkundenfälschung durch Verfälschen einer echten Urkunde zur Täuschung im Rechtsverkehr (§ 267 Abs. 1)."
  | .documentForgeryByUsing =>
      "Urkundenfälschung durch Gebrauchen einer unechten oder verfälschten Urkunde zur Täuschung im Rechtsverkehr (§ 267 Abs. 1)."
  | .attemptedDocumentForgery =>
      "Der Versuch der Urkundenfälschung ist strafbar (§ 267 Abs. 2)."
  | .particularlySeriousDocumentForgery =>
      "Besonders schwerer Fall der Urkundenfälschung: Freiheitsstrafe von sechs Monaten bis zu zehn Jahren (§ 267 Abs. 3)."
  | .gangCommercialDocumentForgery =>
      "Gewerbsmäßige Urkundenfälschung als Mitglied einer Bande: Freiheitsstrafe von einem Jahr bis zu zehn Jahren (§ 267 Abs. 4)."
  | .gangCommercialDocumentForgeryLesserCase =>
      "Minder schwerer Fall der gewerbsmäßigen Banden-Urkundenfälschung: Freiheitsstrafe von sechs Monaten bis zu fünf Jahren (§ 267 Abs. 4)."
  | .indirectFalseCertification =>
      "Mittelbare Falschbeurkundung: Bewirken einer Beurkundung oder Speicherung in öffentlichen Urkunden, Büchern, Dateien oder Registern, die so nicht abgegeben oder geschehen ist (§ 271 Abs. 1)."
  | .usingFalseCertification =>
      "Gebrauchen einer falschen Beurkundung oder Datenspeicherung zur Täuschung im Rechtsverkehr (§ 271 Abs. 2)."
  | .qualifiedIndirectFalseCertification =>
      "Qualifizierte mittelbare Falschbeurkundung gegen Entgelt oder in Bereicherungs- oder Schädigungsabsicht: Freiheitsstrafe von drei Monaten bis zu fünf Jahren (§ 271 Abs. 3)."
  | .attemptedIndirectFalseCertification =>
      "Der Versuch der mittelbaren Falschbeurkundung ist strafbar (§ 271 Abs. 4)."
  | .alteringOfficialId =>
      "Verändern eines amtlichen Ausweises durch Entfernen, Unkenntlichmachen, Überdecken oder Unterdrücken einer Eintragung oder Entfernen einer einzelnen Seite zur Täuschung im Rechtsverkehr (§ 273 Abs. 1 Nr. 1)."
  | .usingAlteredOfficialId =>
      "Gebrauchen eines derart veränderten amtlichen Ausweises zur Täuschung im Rechtsverkehr (§ 273 Abs. 1 Nr. 2)."
  | .attemptedOfficialIdAlteration =>
      "Der Versuch des Veränderns amtlicher Ausweise ist strafbar (§ 273 Abs. 2)."
  | .suppressingDocumentOrTechnicalRecording =>
      "Urkundenunterdrückung: Vernichten, Beschädigen oder Unterdrücken einer fremden Urkunde oder technischen Aufzeichnung in der Absicht, einem anderen Nachteil zuzufügen (§ 274 Abs. 1 Nr. 1)."
  | .deletingEvidenceRelevantData =>
      "Unterdrückung beweiserheblicher Daten durch Löschen, Unterdrücken, Unbrauchbarmachen oder Verändern in der Absicht, einem anderen Nachteil zuzufügen (§ 274 Abs. 1 Nr. 2)."
  | .removingBoundaryMark =>
      "Veränderung einer Grenzbezeichnung in der Absicht, einem anderen Nachteil zuzufügen (§ 274 Abs. 1 Nr. 3)."
  | .attemptedDocumentSuppression =>
      "Der Versuch einer Tat nach § 274 Abs. 1 ist strafbar (§ 274 Abs. 2)."

/-- Urkundenfeststellung als getrennte Prämissen; der Begriff ist im Gesetzestext
    der §§ 267, 271, 273, 274 nicht definiert. -/
def documentGuard (facts : Facts) (source : String) : Guard :=
  .all [.fact "Die Urkunde verkörpert eine Willenserklärung oder einen Gedanken"
          facts.embodiedDeclarationOrThought [source],
        .fact "Der Aussteller der Urkunde ist erkennbar"
          facts.issuerRecognizable [source],
        .fact "Die Urkunde ist zur Beweissicherung geeignet"
          facts.suitableForProof [source],
        .fact "Die Urkunde ist zur Beweissicherung bestimmt"
          facts.intendedForProof [source]]

def purposeGuard (facts : Facts) (source : String) : Guard :=
  .fact "Der Täter handelt zur Täuschung im Rechtsverkehr"
    facts.purposeDeceptionInLegalTraffic [source]

def anyForgeryActGuard (facts : Facts) : Guard :=
  .any [.fact "Der Täter stellt eine unechte Urkunde her"
          facts.makesFakeDocument [forgerySource],
        .fact "Der Täter verfälscht eine echte Urkunde"
          facts.altersRealDocument [forgerySource],
        .fact "Der Täter gebraucht eine unechte oder verfälschte Urkunde"
          facts.usesFakeOrAlteredDocument [forgerySource]]

def discrepancyGuard271 (facts : Facts) : Guard :=
  .any [.fact "Die Erklärungen, Verhandlungen oder Tatsachen wurden überhaupt nicht so abgegeben oder sind überhaupt nicht geschehen"
          facts.recordingNotAtAll271 [indirectFalseCertificationSource],
        .fact "Sie wurden in anderer Weise abgegeben oder geschahen in anderer Weise"
          facts.recordingOtherwise271 [indirectFalseCertificationSource],
        .fact "Sie wurden von einer Person in einer ihr nicht zustehenden Eigenschaft abgegeben"
          facts.recordingWrongCapacity271 [indirectFalseCertificationSource],
        .fact "Sie wurden von einer anderen Person abgegeben"
          facts.recordingByAnotherPerson271 [indirectFalseCertificationSource]]

def makeFakeDocumentRule (facts : Facts) : Branch Outcome :=
  ⟨"do-267-make-fake-document", [forgerySource], facts.actSubject,
    .documentForgeryByMaking,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf,
      documentGuard facts forgerySource, purposeGuard facts forgerySource,
      .fact "Der Täter stellt eine unechte Urkunde her"
        facts.makesFakeDocument [forgerySource]], some facts.actAt⟩

def alterRealDocumentRule (facts : Facts) : Branch Outcome :=
  ⟨"do-267-alter-real-document", [forgerySource], facts.actSubject,
    .documentForgeryByAltering,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf,
      documentGuard facts forgerySource, purposeGuard facts forgerySource,
      .fact "Der Täter verfälscht eine echte Urkunde"
        facts.altersRealDocument [forgerySource]], some facts.actAt⟩

def useFakeOrAlteredDocumentRule (facts : Facts) : Branch Outcome :=
  ⟨"do-267-use-fake-or-altered-document", [forgerySource], facts.actSubject,
    .documentForgeryByUsing,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf,
      documentGuard facts forgerySource, purposeGuard facts forgerySource,
      .fact "Der Täter gebraucht eine unechte oder verfälschte Urkunde"
        facts.usesFakeOrAlteredDocument [forgerySource]], some facts.actAt⟩

def attempt267Rule (facts : Facts) : Branch Outcome :=
  ⟨"do-267-attempt", [forgeryAttemptSource], facts.actSubject,
    .attemptedDocumentForgery,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf,
      .fact "Der Täter hat zur Täuschung im Rechtsverkehr unmittelbar zu einer Urkundenfälschung angesetzt (Versuchshandlung festgestellt)"
        facts.attemptedDocumentForgery [forgeryAttemptSource]], some facts.actAt⟩

def particularlySerious267Rule (facts : Facts) : Branch Outcome :=
  ⟨"do-267-particularly-serious", [forgerySource, particularlySeriousSource,
      particularlySeriousCommercialSource, particularlySeriousLossSource,
      particularlySeriousManyDocumentsSource, particularlySeriousOfficeAbuseSource],
    facts.actSubject, .particularlySeriousDocumentForgery,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf,
      documentGuard facts forgerySource, purposeGuard facts forgerySource,
      anyForgeryActGuard facts,
      .fact "Ein besonders schwerer Fall liegt vor (Regelbeispiel des § 267 Abs. 3 Satz 2 Nr. 1 bis 4 festgestellt)"
        facts.particularlySerious267 [particularlySeriousSource,
          particularlySeriousCommercialSource, particularlySeriousLossSource,
          particularlySeriousManyDocumentsSource, particularlySeriousOfficeAbuseSource]],
    some facts.actAt⟩

def gangCommercial267Rule (facts : Facts) : Branch Outcome :=
  ⟨"do-267-gang-commercial", [forgerySource, gangCommercialSource], facts.actSubject,
    .gangCommercialDocumentForgery,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf,
      documentGuard facts forgerySource, purposeGuard facts forgerySource,
      anyForgeryActGuard facts,
      .fact "Der Täter begeht die Urkundenfälschung als Mitglied einer Bande (§§ 263 bis 264 oder 267 bis 269) gewerbsmäßig"
        facts.gangCommercial267 [gangCommercialSource],
      .deny (.fact "Ein minder schwerer Fall nach § 267 Abs. 4 liegt vor"
        facts.lesserSerious267Abs4 [gangCommercialSource])], some facts.actAt⟩

def gangCommercialLesser267Rule (facts : Facts) : Branch Outcome :=
  ⟨"do-267-gang-commercial-lesser", [forgerySource, gangCommercialSource], facts.actSubject,
    .gangCommercialDocumentForgeryLesserCase,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf,
      documentGuard facts forgerySource, purposeGuard facts forgerySource,
      anyForgeryActGuard facts,
      .fact "Der Täter begeht die Urkundenfälschung als Mitglied einer Bande (§§ 263 bis 264 oder 267 bis 269) gewerbsmäßig"
        facts.gangCommercial267 [gangCommercialSource],
      .fact "Ein minder schwerer Fall nach § 267 Abs. 4 liegt vor"
        facts.lesserSerious267Abs4 [gangCommercialSource]], some facts.actAt⟩

def indirectFalseCertificationRule (facts : Facts) : Branch Outcome :=
  ⟨"do-271-indirect-false-certification", [indirectFalseCertificationSource], facts.actSubject,
    .indirectFalseCertification,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf,
      .fact "Der Täter bewirkt, dass Erklärungen, Verhandlungen oder Tatsachen in öffentlichen Urkunden, Büchern, Dateien oder Registern als abgegeben oder geschehen beurkundet oder gespeichert werden"
        facts.causesPublicRecording271 [indirectFalseCertificationSource],
      .fact "Die Erklärungen, Verhandlungen oder Tatsachen sind für Rechte oder Rechtsverhältnisse von Erheblichkeit"
        facts.legallyRelevantContent271 [indirectFalseCertificationSource],
      .fact "Die Beurkundung oder Speicherung erfolgt in öffentlichen Urkunden, Büchern, Dateien oder Registern"
        facts.publicRecordMedium271 [indirectFalseCertificationSource],
      discrepancyGuard271 facts], some facts.actAt⟩

def useFalseCertificationRule (facts : Facts) : Branch Outcome :=
  ⟨"do-271-use-false-certification", [useFalseCertificationSource, indirectFalseCertificationSource],
    facts.actSubject, .usingFalseCertification,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf,
      .fact "Der Täter gebraucht eine falsche Beurkundung oder Datenspeicherung der in § 271 Abs. 1 bezeichneten Art"
        facts.usesFalseCertification271 [useFalseCertificationSource],
      purposeGuard facts useFalseCertificationSource,
      .fact "Die falsche Beurkundung oder Datenspeicherung betrifft für Rechte oder Rechtsverhältnisse erhebliche Erklärungen, Verhandlungen oder Tatsachen"
        facts.legallyRelevantContent271 [indirectFalseCertificationSource],
      .fact "Sie erfolgt in öffentlichen Urkunden, Büchern, Dateien oder Registern"
        facts.publicRecordMedium271 [indirectFalseCertificationSource],
      discrepancyGuard271 facts], some facts.actAt⟩

def qualified271Rule (facts : Facts) : Branch Outcome :=
  ⟨"do-271-qualified", [indirectFalseCertificationSource, qualifiedIndirectSource], facts.actSubject,
    .qualifiedIndirectFalseCertification,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf,
      .fact "Der Täter bewirkt, dass Erklärungen, Verhandlungen oder Tatsachen in öffentlichen Urkunden, Büchern, Dateien oder Registern als abgegeben oder geschehen beurkundet oder gespeichert werden"
        facts.causesPublicRecording271 [indirectFalseCertificationSource],
      .fact "Die Erklärungen, Verhandlungen oder Tatsachen sind für Rechte oder Rechtsverhältnisse von Erheblichkeit"
        facts.legallyRelevantContent271 [indirectFalseCertificationSource],
      .fact "Die Beurkundung oder Speicherung erfolgt in öffentlichen Urkunden, Büchern, Dateien oder Registern"
        facts.publicRecordMedium271 [indirectFalseCertificationSource],
      discrepancyGuard271 facts,
      .fact "Der Täter handelt gegen Entgelt oder in der Absicht, sich oder einen Dritten zu bereichern oder eine andere Person zu schädigen"
        facts.qualified271 [qualifiedIndirectSource]], some facts.actAt⟩

def attempt271Rule (facts : Facts) : Branch Outcome :=
  ⟨"do-271-attempt", [indirectAttemptSource], facts.actSubject,
    .attemptedIndirectFalseCertification,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf,
      .fact "Der Täter hat unmittelbar zu einer mittelbaren Falschbeurkundung angesetzt (Versuchshandlung festgestellt)"
        facts.attempted271 [indirectAttemptSource]], some facts.actAt⟩

def officialIdAlterationRule (facts : Facts) : Branch Outcome :=
  ⟨"do-273-alter-official-id", [officialIdAlterationSource, officialIdUseSource, officialIdSubsidiaritySource],
    facts.actSubject, .alteringOfficialId,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf,
      purposeGuard facts officialIdAlterationSource,
      .fact "Es liegt ein amtlicher Ausweis vor"
        facts.officialIdentityCard273 [officialIdAlterationSource],
      .fact "Der Täter entfernt, macht unkenntlich, überdeckt oder unterdrückt eine Eintragung in dem amtlichen Ausweis oder entfernt eine einzelne Seite aus einem amtlichen Ausweis"
        facts.altersOfficialIdEntryOrPage273 [officialIdAlterationSource],
      .deny (.fact "Die Tat ist in § 267 oder § 274 mit Strafe bedroht"
        facts.threatenedUnder267Or274 [officialIdSubsidiaritySource])], some facts.actAt⟩

def officialIdUseRule (facts : Facts) : Branch Outcome :=
  ⟨"do-273-use-altered-official-id", [officialIdAlterationSource, officialIdUseSource, officialIdSubsidiaritySource],
    facts.actSubject, .usingAlteredOfficialId,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf,
      purposeGuard facts officialIdUseSource,
      .fact "Es liegt ein amtlicher Ausweis vor"
        facts.officialIdentityCard273 [officialIdUseSource],
      .fact "Der Täter gebraucht einen derart veränderten amtlichen Ausweis"
        facts.usesAlteredOfficialId273 [officialIdUseSource],
      .deny (.fact "Die Tat ist in § 267 oder § 274 mit Strafe bedroht"
        facts.threatenedUnder267Or274 [officialIdSubsidiaritySource])], some facts.actAt⟩

def attempt273Rule (facts : Facts) : Branch Outcome :=
  ⟨"do-273-attempt", [officialIdAttemptSource], facts.actSubject,
    .attemptedOfficialIdAlteration,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf,
      .fact "Der Täter hat zur Täuschung im Rechtsverkehr unmittelbar zu einer Veränderung eines amtlichen Ausweises angesetzt (Versuchshandlung festgestellt)"
        facts.attempted273 [officialIdAttemptSource]], some facts.actAt⟩

def suppressDocumentRule (facts : Facts) : Branch Outcome :=
  ⟨"do-274-suppress-document-or-recording", [suppressDocumentSource], facts.actSubject,
    .suppressingDocumentOrTechnicalRecording,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf,
      .any [documentGuard facts suppressDocumentSource,
        .fact "Es liegt eine technische Aufzeichnung vor"
          facts.technicalRecording274 [suppressDocumentSource]],
      .fact "Die Urkunde oder technische Aufzeichnung gehört dem Täter überhaupt nicht oder nicht ausschließlich"
        facts.documentOrRecordingNotOwned274 [suppressDocumentSource],
      .fact "Der Täter handelt in der Absicht, einem anderen Nachteil zuzufügen"
        facts.intentToDisadvantage274 [suppressDocumentSource],
      .fact "Der Täter vernichtet, beschädigt oder unterdrückt die Urkunde oder technische Aufzeichnung"
        facts.destroyDamagedSuppress274 [suppressDocumentSource]], some facts.actAt⟩

def suppressDataRule (facts : Facts) : Branch Outcome :=
  ⟨"do-274-delete-evidence-relevant-data", [suppressDataSource], facts.actSubject,
    .deletingEvidenceRelevantData,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf,
      .fact "Es liegen beweiserhebliche Daten (§ 202a Abs. 2) vor"
        facts.evidenceRelevantData274 [suppressDataSource],
      .fact "Der Täter darf über die Daten nicht oder nicht ausschließlich verfügen"
        facts.noExclusiveDisposalRight274 [suppressDataSource],
      .fact "Der Täter handelt in der Absicht, einem anderen Nachteil zuzufügen"
        facts.intentToDisadvantage274 [suppressDataSource],
      .fact "Der Täter löscht, unterdrückt, macht unbrauchbar oder verändert die Daten"
        facts.deleteSuppressDisableAlterData274 [suppressDataSource]], some facts.actAt⟩

def boundaryMarkRule (facts : Facts) : Branch Outcome :=
  ⟨"do-274-boundary-mark", [boundaryMarkSource], facts.actSubject,
    .removingBoundaryMark,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf,
      .fact "Es liegt ein Grenzstein oder ein anderes zur Bezeichnung einer Grenze oder eines Wasserstandes bestimmtes Merkmal vor"
        facts.boundaryMark274 [boundaryMarkSource],
      .fact "Der Täter handelt in der Absicht, einem anderen Nachteil zuzufügen"
        facts.intentToDisadvantage274 [boundaryMarkSource],
      .fact "Der Täter nimmt das Merkmal weg, vernichtet, macht es unkenntlich, verrückt oder setzt es fälschlich"
        facts.boundaryMarkAct274 [boundaryMarkSource]], some facts.actAt⟩

def attempt274Rule (facts : Facts) : Branch Outcome :=
  ⟨"do-274-attempt", [suppressionAttemptSource], facts.actSubject,
    .attemptedDocumentSuppression,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf,
      .fact "Der Täter hat in der Absicht, einem anderen Nachteil zuzufügen, unmittelbar zu einer Tat nach § 274 Abs. 1 angesetzt (Versuchshandlung festgestellt)"
        facts.attempted274 [suppressionAttemptSource]], some facts.actAt⟩

def branches (facts : Facts) : List (Branch Outcome) := [
  makeFakeDocumentRule facts, alterRealDocumentRule facts, useFakeOrAlteredDocumentRule facts,
  attempt267Rule facts, particularlySerious267Rule facts, gangCommercial267Rule facts,
  gangCommercialLesser267Rule facts, indirectFalseCertificationRule facts, useFalseCertificationRule facts,
  qualified271Rule facts, attempt271Rule facts, officialIdAlterationRule facts, officialIdUseRule facts,
  attempt273Rule facts, suppressDocumentRule facts, suppressDataRule facts, boundaryMarkRule facts,
  attempt274Rule facts ]

theorem threatenedUnder267Or274_blocksOfficialIdAlteration (facts : Facts)
    (threatened : facts.threatenedUnder267Or274 = .yes) :
    (officialIdAlterationRule facts).supported = false := by
  simp [officialIdAlterationRule, Branch.supported, Guard.all, Guard.deny, Guard.fact, Guard.established, threatened]

private def base : Facts := {
  embodiedDeclarationOrThought := .yes
  issuerRecognizable := .yes
  suitableForProof := .yes
  intendedForProof := .yes
  purposeDeceptionInLegalTraffic := .no
  makesFakeDocument := .no
  altersRealDocument := .no
  usesFakeOrAlteredDocument := .no
  attemptedDocumentForgery := .no
  particularlySerious267 := .no
  gangCommercial267 := .no
  lesserSerious267Abs4 := .no
  causesPublicRecording271 := .no
  legallyRelevantContent271 := .no
  publicRecordMedium271 := .no
  recordingNotAtAll271 := .no
  recordingOtherwise271 := .no
  recordingWrongCapacity271 := .no
  recordingByAnotherPerson271 := .no
  usesFalseCertification271 := .no
  qualified271 := .no
  attempted271 := .no
  officialIdentityCard273 := .no
  altersOfficialIdEntryOrPage273 := .no
  usesAlteredOfficialId273 := .no
  threatenedUnder267Or274 := .no
  attempted273 := .no
  technicalRecording274 := .no
  documentOrRecordingNotOwned274 := .no
  intentToDisadvantage274 := .no
  destroyDamagedSuppress274 := .no
  evidenceRelevantData274 := .no
  noExclusiveDisposalRight274 := .no
  deleteSuppressDisableAlterData274 := .no
  boundaryMark274 := .no
  boundaryMarkAct274 := .no
  attempted274 := .no }

private def openBranch (branch : Branch Outcome) : Bool :=
  !branch.supported && !branch.guard.established false

theorem documentForgeryCases :
    (makeFakeDocumentRule { base with makesFakeDocument := .yes, purposeDeceptionInLegalTraffic := .yes }).supported = true ∧
    (alterRealDocumentRule { base with altersRealDocument := .yes, purposeDeceptionInLegalTraffic := .yes }).supported = true ∧
    (useFakeOrAlteredDocumentRule { base with usesFakeOrAlteredDocument := .yes, purposeDeceptionInLegalTraffic := .yes }).supported = true ∧
    (makeFakeDocumentRule { base with makesFakeDocument := .yes }).supported = false ∧
    openBranch (makeFakeDocumentRule { base with makesFakeDocument := .yes, purposeDeceptionInLegalTraffic := .yes, suitableForProof := .unknown }) = true ∧
    (attempt267Rule { base with attemptedDocumentForgery := .yes }).supported = true ∧
    (particularlySerious267Rule { base with makesFakeDocument := .yes, purposeDeceptionInLegalTraffic := .yes, particularlySerious267 := .yes }).supported = true ∧
    (gangCommercial267Rule { base with makesFakeDocument := .yes, purposeDeceptionInLegalTraffic := .yes, gangCommercial267 := .yes }).supported = true ∧
    (gangCommercial267Rule { base with makesFakeDocument := .yes, purposeDeceptionInLegalTraffic := .yes, gangCommercial267 := .yes, lesserSerious267Abs4 := .yes }).supported = false ∧
    (gangCommercialLesser267Rule { base with makesFakeDocument := .yes, purposeDeceptionInLegalTraffic := .yes, gangCommercial267 := .yes, lesserSerious267Abs4 := .yes }).supported = true := by
  decide

theorem indirectFalseCertificationCases :
    (indirectFalseCertificationRule { base with causesPublicRecording271 := .yes, legallyRelevantContent271 := .yes, publicRecordMedium271 := .yes, recordingByAnotherPerson271 := .yes }).supported = true ∧
    (indirectFalseCertificationRule { base with causesPublicRecording271 := .yes, legallyRelevantContent271 := .yes, publicRecordMedium271 := .yes }).supported = false ∧
    openBranch (indirectFalseCertificationRule { base with causesPublicRecording271 := .yes, legallyRelevantContent271 := .yes, publicRecordMedium271 := .yes, recordingNotAtAll271 := .unknown }) = true ∧
    (useFalseCertificationRule { base with usesFalseCertification271 := .yes, purposeDeceptionInLegalTraffic := .yes, legallyRelevantContent271 := .yes, publicRecordMedium271 := .yes, recordingNotAtAll271 := .yes }).supported = true ∧
    (qualified271Rule { base with causesPublicRecording271 := .yes, legallyRelevantContent271 := .yes, publicRecordMedium271 := .yes, recordingWrongCapacity271 := .yes, qualified271 := .yes }).supported = true ∧
    (attempt271Rule { base with attempted271 := .yes }).supported = true := by
  decide

theorem officialIdAndSuppressionCases :
    (officialIdAlterationRule { base with officialIdentityCard273 := .yes, altersOfficialIdEntryOrPage273 := .yes, purposeDeceptionInLegalTraffic := .yes }).supported = true ∧
    (officialIdUseRule { base with officialIdentityCard273 := .yes, usesAlteredOfficialId273 := .yes, purposeDeceptionInLegalTraffic := .yes }).supported = true ∧
    (officialIdAlterationRule { base with officialIdentityCard273 := .yes, altersOfficialIdEntryOrPage273 := .yes, purposeDeceptionInLegalTraffic := .yes, threatenedUnder267Or274 := .yes }).supported = false ∧
    (suppressDocumentRule { base with documentOrRecordingNotOwned274 := .yes, intentToDisadvantage274 := .yes, destroyDamagedSuppress274 := .yes }).supported = true ∧
    (suppressDocumentRule { base with technicalRecording274 := .yes, documentOrRecordingNotOwned274 := .yes, intentToDisadvantage274 := .yes, destroyDamagedSuppress274 := .yes, intendedForProof := .no }).supported = true ∧
    (suppressDocumentRule { base with intentToDisadvantage274 := .yes, destroyDamagedSuppress274 := .yes }).supported = false ∧
    (suppressDataRule { base with evidenceRelevantData274 := .yes, noExclusiveDisposalRight274 := .yes, intentToDisadvantage274 := .yes, deleteSuppressDisableAlterData274 := .yes }).supported = true ∧
    (boundaryMarkRule { base with boundaryMark274 := .yes, intentToDisadvantage274 := .yes, boundaryMarkAct274 := .yes }).supported = true ∧
    (attempt273Rule { base with attempted273 := .yes }).supported = true ∧
    (attempt274Rule { base with attempted274 := .yes }).supported = true := by
  decide

private def exampleCase (id description : String) (facts : Facts) : PackageCase :=
  { id, description, findings := (branches facts).map (Branch.map Outcome.text), asOf := some facts.asOf }

def package : Package := {
  id := "document-offences"
  title := "Urkundenfälschung, mittelbare Falschbeurkundung, amtliche Ausweise und Urkundenunterdrückung (§§ 267, 271, 273, 274 StGB)"
  cases := [
    exampleCase "do-make-fake-document"
      "Eine Urkunde wird zur Täuschung im Rechtsverkehr als unechte Urkunde hergestellt."
      { base with makesFakeDocument := .yes, purposeDeceptionInLegalTraffic := .yes },
    exampleCase "do-alter-real-document"
      "Eine echte Urkunde wird zur Täuschung im Rechtsverkehr verfälscht."
      { base with altersRealDocument := .yes, purposeDeceptionInLegalTraffic := .yes },
    exampleCase "do-use-fake-or-altered-document"
      "Eine unechte oder verfälschte Urkunde wird zur Täuschung im Rechtsverkehr gebraucht."
      { base with usesFakeOrAlteredDocument := .yes, purposeDeceptionInLegalTraffic := .yes },
    exampleCase "do-forgery-without-deception-purpose"
      "Eine unechte Urkunde wird hergestellt, aber eine Täuschungsabsicht im Rechtsverkehr ist ausdrücklich nicht belegt."
      { base with makesFakeDocument := .yes },
    exampleCase "do-document-character-open"
      "Herstellen und Täuschungszweck sind belegt; ob die Urkunde zur Beweissicherung geeignet ist, ist ungeklärt."
      { base with makesFakeDocument := .yes, purposeDeceptionInLegalTraffic := .yes, suitableForProof := .unknown },
    exampleCase "do-attempted-document-forgery"
      "Zur Täuschung im Rechtsverkehr wurde unmittelbar zu einer Urkundenfälschung angesetzt; die Vollendung ist nicht belegt."
      { base with attemptedDocumentForgery := .yes },
    exampleCase "do-particularly-serious-forgery"
      "Eine unechte Urkunde wird zur Täuschung im Rechtsverkehr hergestellt; ein besonders schwerer Fall ist festgestellt."
      { base with makesFakeDocument := .yes, purposeDeceptionInLegalTraffic := .yes, particularlySerious267 := .yes },
    exampleCase "do-gang-commercial-forgery"
      "Eine unechte Urkunde wird zur Täuschung im Rechtsverkehr hergestellt; gewerbsmäßige Bandentat ohne minder schweren Fall ist festgestellt."
      { base with makesFakeDocument := .yes, purposeDeceptionInLegalTraffic := .yes, gangCommercial267 := .yes },
    exampleCase "do-gang-commercial-lesser-case"
      "Eine unechte Urkunde wird zur Täuschung im Rechtsverkehr hergestellt; gewerbsmäßige Bandentat in einem minder schweren Fall ist festgestellt."
      { base with makesFakeDocument := .yes, purposeDeceptionInLegalTraffic := .yes, gangCommercial267 := .yes, lesserSerious267Abs4 := .yes },
    exampleCase "do-indirect-false-certification"
      "Der Täter bewirkt eine öffentliche Beurkundung erheblicher Tatsachen, die von einer anderen Person abgegeben wurden."
      { base with causesPublicRecording271 := .yes, legallyRelevantContent271 := .yes, publicRecordMedium271 := .yes, recordingByAnotherPerson271 := .yes },
    exampleCase "do-271-discrepancy-open"
      "Bewirken, Erheblichkeit und öffentliches Medium sind belegt; welche Abweichung der beurkundeten Angaben vorliegt, ist ungeklärt."
      { base with causesPublicRecording271 := .yes, legallyRelevantContent271 := .yes, publicRecordMedium271 := .yes, recordingNotAtAll271 := .unknown },
    exampleCase "do-use-false-certification"
      "Eine falsche öffentliche Beurkundung erheblicher, überhaupt nicht abgegebener Erklärungen wird zur Täuschung im Rechtsverkehr gebraucht."
      { base with usesFalseCertification271 := .yes, purposeDeceptionInLegalTraffic := .yes, legallyRelevantContent271 := .yes, publicRecordMedium271 := .yes, recordingNotAtAll271 := .yes },
    exampleCase "do-qualified-indirect-false-certification"
      "Der Täter bewirkt eine öffentliche Beurkundung erheblicher Tatsachen in nicht zustehender Eigenschaft und handelt gegen Entgelt."
      { base with causesPublicRecording271 := .yes, legallyRelevantContent271 := .yes, publicRecordMedium271 := .yes, recordingWrongCapacity271 := .yes, qualified271 := .yes },
    exampleCase "do-attempted-indirect-false-certification"
      "Unmittelbares Ansetzen zu einer mittelbaren Falschbeurkundung ist festgestellt; die Vollendung ist nicht belegt."
      { base with attempted271 := .yes },
    exampleCase "do-remove-entry-from-official-id"
      "Zur Täuschung im Rechtsverkehr wird eine Eintragung in einem amtlichen Ausweis entfernt; eine Strafdrohung nach § 267 oder § 274 ist nicht belegt."
      { base with officialIdentityCard273 := .yes, altersOfficialIdEntryOrPage273 := .yes, purposeDeceptionInLegalTraffic := .yes },
    exampleCase "do-use-altered-official-id"
      "Ein derart veränderter amtlicher Ausweis wird zur Täuschung im Rechtsverkehr gebraucht; eine Strafdrohung nach § 267 oder § 274 ist nicht belegt."
      { base with officialIdentityCard273 := .yes, usesAlteredOfficialId273 := .yes, purposeDeceptionInLegalTraffic := .yes },
    exampleCase "do-official-id-act-threatened-under-267"
      "Eine Eintragung in einem amtlichen Ausweis wird zur Täuschung im Rechtsverkehr entfernt; die Tat ist in § 267 oder § 274 mit Strafe bedroht."
      { base with officialIdentityCard273 := .yes, altersOfficialIdEntryOrPage273 := .yes, purposeDeceptionInLegalTraffic := .yes, threatenedUnder267Or274 := .yes },
    exampleCase "do-attempted-official-id-alteration"
      "Unmittelbares Ansetzen zur Veränderung eines amtlichen Ausweises zur Täuschung im Rechtsverkehr ist festgestellt; die Vollendung ist nicht belegt."
      { base with attempted273 := .yes },
    exampleCase "do-suppress-document"
      "Eine fremde Urkunde wird in der Absicht, einem anderen Nachteil zuzufügen, vernichtet."
      { base with documentOrRecordingNotOwned274 := .yes, intentToDisadvantage274 := .yes, destroyDamagedSuppress274 := .yes },
    exampleCase "do-suppress-technical-recording"
      "Eine dem Täter nicht ausschließlich gehörende technische Aufzeichnung wird in Nachteilszufügungsabsicht unterdrückt; die Urkundeneigenschaft des Bezugsmaterials ist nicht belegt."
      { base with technicalRecording274 := .yes, documentOrRecordingNotOwned274 := .yes, intentToDisadvantage274 := .yes, destroyDamagedSuppress274 := .yes, intendedForProof := .no },
    exampleCase "do-destroy-own-document-only"
      "Eine nur dem Täter gehörende Urkunde wird in Nachteilszufügungsabsicht vernichtet; ein Fremdbezug der Urkunde ist ausdrücklich nicht belegt."
      { base with intentToDisadvantage274 := .yes, destroyDamagedSuppress274 := .yes },
    exampleCase "do-delete-evidence-relevant-data"
      "Beweiserhebliche Daten, über die der Täter nicht ausschließlich verfügen darf, werden in Nachteilszufügungsabsicht gelöscht."
      { base with evidenceRelevantData274 := .yes, noExclusiveDisposalRight274 := .yes, intentToDisadvantage274 := .yes, deleteSuppressDisableAlterData274 := .yes },
    exampleCase "do-boundary-mark"
      "Ein Grenzstein wird in der Absicht, einem anderen Nachteil zuzufügen, verrückt."
      { base with boundaryMark274 := .yes, intentToDisadvantage274 := .yes, boundaryMarkAct274 := .yes },
    exampleCase "do-attempted-document-suppression"
      "Unmittelbares Ansetzen zu einer Urkundenunterdrückung in Nachteilszufügungsabsicht ist festgestellt; die Vollendung ist nicht belegt."
      { base with attempted274 := .yes }] }

end GermanLegalLean.StGB.DocumentOffences
