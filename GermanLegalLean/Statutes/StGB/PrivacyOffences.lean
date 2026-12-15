import GermanLegalLean.Statutes.StGB.Mitigation

namespace GermanLegalLean.StGB.PrivacyOffences

open BGB (Branch Package PackageCase)
open Mitigation (Range)

abbrev recordSource := "stgb.201.1.1.1.record-spoken-word"
abbrev useSource := "stgb.201.1.1.2.use-recording"
abbrev eavesdropSource := "stgb.201.2.1.1.eavesdrop"
abbrev publishSource := "stgb.201.2.1.2.publish-content"
abbrev impairSource := "stgb.201.2.2.impairs-interests"
abbrev overridingSource := "stgb.201.2.3.overriding-public-interest"
abbrev officialSource := "stgb.201.3.1.official-offender"
abbrev attemptSource := "stgb.201.4.1.attempt"
abbrev openSource := "stgb.202.1.1.1.open-sealed-letter"
abbrev techSource := "stgb.202.1.1.2.technical-means"
abbrev containerSource := "stgb.202.2.1.secured-container"
abbrev depictionSource := "stgb.202.3.1.depiction-equals-document"
abbrev bearerSource := "stgb.203.1.1.disclose-secret"
abbrev healthSource := "stgb.203.1.1.1.healthcare"
abbrev legalSource := "stgb.203.1.1.3.legal-tax"
abbrev officeSource := "stgb.203.2.1.disclose-secret-official"
abbrev officeNr1Source := "stgb.203.2.1.1.public-official"
abbrev assistantSource := "stgb.203.3.1.assistants-no-disclosure"
abbrev contributorSource := "stgb.203.3.2.contributors-necessary"
abbrev contributorOffenceSource := "stgb.203.4.1.contributor-discloses"
abbrev afterDeathSource := "stgb.203.5.1.after-death-of-subject"
abbrev qualifiedSource := "stgb.203.6.1.for-pay-or-intent"

/-- § 201 Abs. 1 und 2, § 202 Abs. 1, § 203 Abs. 1: Freiheitsstrafe bis zu drei Jahren (§ 201) oder einem Jahr (§§ 202, 203) oder Geldstrafe. -/
def recRange : Range := { maxMonths := 36, fineMaxRates := some 360 }
/-- § 201 Abs. 3: Freiheitsstrafe bis zu fünf Jahren oder Geldstrafe. -/
def officialRange : Range := { maxMonths := 60, fineMaxRates := some 360 }
def letterRange : Range := { maxMonths := 12, fineMaxRates := some 360 }
def secretRange : Range := { maxMonths := 12, fineMaxRates := some 360 }
/-- § 203 Abs. 6: Freiheitsstrafe bis zu zwei Jahren oder Geldstrafe. -/
def qualifiedRange : Range := { maxMonths := 24, fineMaxRates := some 360 }

/-! ### § 201 -/

structure Recording where
  actor : String
  intent : Evidence := .yes
  /-- Einwilligung oder sonstige Befugnis (Gegenteil von „unbefugt“). -/
  authorized : Evidence := .no
  nonPublicWord : Evidence := .yes
  ofAnother : Evidence := .yes
  recorded : Evidence := .no
  usedRecording : Evidence := .no
  eavesdropped : Evidence := .no
  notMeantForHim : Evidence := .yes
  publicDisclosure : Evidence := .no
  impairsInterests : Evidence := .no
  overridingPublicInterest : Evidence := .no
  official : Evidence := .no
  attemptStarted : Evidence := .no
  deriving Repr

def Recording.word (r : Recording) (src : String) : Guard := .all [
  .fact "Vorsatz" r.intent [src],
  .deny (.fact "Der Täter ist befugt (Einwilligung oder Rechtfertigung)" r.authorized [src]),
  .fact "Das Wort ist nichtöffentlich gesprochen" r.nonPublicWord [src],
  .fact "Das Wort stammt von einem anderen" r.ofAnother [src]]

def Recording.record (r : Recording) : Guard := .all [
  r.word recordSource,
  .fact "Das Wort wird auf einen Tonträger aufgenommen" r.recorded [recordSource]]

def Recording.use (r : Recording) : Guard := .all [
  r.word useSource,
  .fact "Eine nach Abs. 1 Nr. 1 hergestellte Aufnahme wird gebraucht oder einem Dritten zugänglich gemacht" r.usedRecording [useSource]]

def Recording.eavesdrop (r : Recording) : Guard := .all [
  r.word eavesdropSource,
  .fact "Das Wort ist nicht zur Kenntnis des Täters bestimmt" r.notMeantForHim [eavesdropSource],
  .fact "Das Wort wird mit einem Abhörgerät abgehört" r.eavesdropped [eavesdropSource]]

def Recording.publish (r : Recording) : Guard := .all [
  r.word publishSource,
  .fact "Aufgenommenes oder abgehörtes Wort wird öffentlich mitgeteilt" r.publicDisclosure [publishSource],
  .fact "Die öffentliche Mitteilung ist geeignet, berechtigte Interessen eines anderen zu beeinträchtigen" r.impairsInterests [impairSource],
  .deny (.fact "Die Mitteilung dient überragenden öffentlichen Interessen" r.overridingPublicInterest [overridingSource])]

/-- Abs. 2 Satz 2: Eignung zur Beeinträchtigung berechtigter Interessen. -/
def Recording.impairment (r : Recording) : Guard := .all [
  .fact "Wort wird öffentlich mitgeteilt" r.publicDisclosure [impairSource],
  .fact "Die Mitteilung ist geeignet, berechtigte Interessen zu beeinträchtigen" r.impairsInterests [impairSource]]

/-- Abs. 2 Satz 3: Rechtfertigung durch überragende öffentliche Interessen. -/
def Recording.justified (r : Recording) : Guard := .all [
  .fact "Wort wird öffentlich mitgeteilt" r.publicDisclosure [overridingSource],
  .fact "Die Mitteilung wird zur Wahrnehmung überragender öffentlicher Interessen gemacht" r.overridingPublicInterest [overridingSource]]

def Recording.completed (r : Recording) : Guard := .any [r.record, r.use, r.eavesdrop, r.publish]

def Recording.officialOffence (r : Recording) : Guard := .all [
  r.completed,
  .fact "Der Täter ist Amtsträger oder für den öffentlichen Dienst besonders Verpflichteter" r.official [officialSource]]

def Recording.attempt (r : Recording) : Guard := .all [
  .fact "Vorsatz" r.intent [attemptSource],
  .fact "Der Täter setzt zur Tat an" r.attemptStarted [attemptSource],
  .deny r.completed]

def Recording.findings (r : Recording) : List (Branch String) :=
  [⟨"stgb-201-1-record", [recordSource], r.actor,
     s!"Aufnahme des nichtöffentlich gesprochenen Wortes: {recRange.text}", r.record, none⟩,
   ⟨"stgb-201-1-use", [useSource], r.actor,
     s!"Gebrauch oder Zugänglichmachen der Aufnahme: {recRange.text}", r.use, none⟩,
   ⟨"stgb-201-2-eavesdrop", [eavesdropSource], r.actor,
     s!"Abhören mit einem Abhörgerät: {recRange.text}", r.eavesdrop, none⟩,
   ⟨"stgb-201-2-publish", [publishSource], r.actor,
     s!"Öffentliche Mitteilung: {recRange.text}", r.publish, none⟩,
   ⟨"stgb-201-2-impairment", [impairSource], r.actor,
     "Die öffentliche Mitteilung beeinträchtigt berechtigte Interessen", r.impairment, none⟩,
   ⟨"stgb-201-2-justified", [overridingSource], r.actor,
     "Die öffentliche Mitteilung ist wegen überragender öffentlicher Interessen nicht rechtswidrig", r.justified, none⟩,
   ⟨"stgb-201-3-official", [officialSource], r.actor,
     s!"Verletzung der Vertraulichkeit des Wortes durch Amtsträger: {officialRange.text}", r.officialOffence, none⟩,
   ⟨"stgb-201-4-attempt", [attemptSource], r.actor,
     "Der Versuch ist strafbar", r.attempt, none⟩]

/-! ### § 202 -/

structure Letter where
  actor : String
  intent : Evidence := .yes
  authorized : Evidence := .no
  isDocument : Evidence := .yes
  /-- Abs. 3: Abbildung statt Schriftstück. -/
  isDepiction : Evidence := .no
  sealed : Evidence := .yes
  notMeantForHim : Evidence := .yes
  opened : Evidence := .no
  technicalMeans : Evidence := .no
  /-- Die Tat ist nach § 206 mit Strafe bedroht. -/
  section206 : Evidence := .no
  securedContainer : Evidence := .no
  containerOpened : Evidence := .no
  learnedContent : Evidence := .no
  deriving Repr

def Letter.item (l : Letter) (src : String) : Guard := .all [
  .fact "Vorsatz" l.intent [src],
  .deny (.fact "Der Täter ist befugt" l.authorized [src]),
  .any [.fact "Gegenstand ist ein Schriftstück" l.isDocument [src],
        .fact "Gegenstand ist eine Abbildung (Abs. 3)" l.isDepiction [depictionSource]],
  .fact "Der Inhalt ist nicht zur Kenntnis des Täters bestimmt" l.notMeantForHim [src]]

def Letter.opening (l : Letter) : Guard := .all [
  l.item openSource,
  .fact "Brief oder Schriftstück ist verschlossen" l.sealed [openSource],
  .fact "Der Täter öffnet es" l.opened [openSource],
  .deny (.fact "Die Tat ist in § 206 mit Strafe bedroht" l.section206 [openSource])]

def Letter.technical (l : Letter) : Guard := .all [
  l.item techSource,
  .fact "Brief oder Schriftstück ist verschlossen" l.sealed [techSource],
  .fact "Der Täter verschafft sich mit technischen Mitteln ohne Öffnung Kenntnis vom Inhalt" l.technicalMeans [techSource],
  .deny (.fact "Die Tat ist in § 206 mit Strafe bedroht" l.section206 [techSource])]

def Letter.container (l : Letter) : Guard := .all [
  l.item containerSource,
  .fact "Das Schriftstück ist durch ein verschlossenes Behältnis besonders gesichert" l.securedContainer [containerSource],
  .fact "Der Täter öffnet das Behältnis" l.containerOpened [containerSource],
  .fact "Der Täter verschafft sich Kenntnis vom Inhalt" l.learnedContent [containerSource]]

def Letter.depiction (l : Letter) : Guard := .all [
  .fact "Gegenstand ist eine Abbildung" l.isDepiction [depictionSource],
  .deny (.fact "Gegenstand ist ein Schriftstück" l.isDocument [depictionSource]),
  .any [l.opening, l.technical, l.container]]

def Letter.findings (l : Letter) : List (Branch String) :=
  [⟨"stgb-202-1-open", [openSource], l.actor,
     s!"Öffnen eines verschlossenen Briefes: {letterRange.text}", l.opening, none⟩,
   ⟨"stgb-202-1-technical", [techSource], l.actor,
     s!"Kenntnisnahme mit technischen Mitteln: {letterRange.text}", l.technical, none⟩,
   ⟨"stgb-202-2-container", [containerSource], l.actor,
     s!"Kenntnisnahme aus gesichertem Behältnis: {letterRange.text}", l.container, none⟩,
   ⟨"stgb-202-3-depiction", [depictionSource], l.actor,
     "Eine Abbildung steht dem Schriftstück gleich", l.depiction, none⟩]

/-! ### § 203 -/

structure Secret where
  actor : String
  intent : Evidence := .yes
  /-- Einwilligung oder Schweigepflichtentbindung. -/
  authorized : Evidence := .no
  foreignSecret : Evidence := .yes
  /-- Anvertraut oder sonst bekanntgeworden. -/
  learnedInRole : Evidence := .yes
  revealed : Evidence := .no
  /-- Abs. 1 Nr. 1 bis 7 als Code 1 bis 7; 8 = Nr. 3a; 0 = keine. -/
  profession : Nat := 0
  /-- Abs. 2 Nr. 1 bis 6 als Code; 0 = keine. -/
  office : Nat := 0
  assistantAccess : Evidence := .no
  contributorDisclosed : Evidence := .no
  necessaryForService : Evidence := .no
  isContributor : Evidence := .no
  afterDeath : Evidence := .no
  forPay : Evidence := .no
  enrichmentIntent : Evidence := .no
  harmIntent : Evidence := .no
  deriving Repr

def Secret.bearer1 (s : Secret) : Bool := 1 ≤ s.profession && s.profession ≤ 8
def Secret.officeBearer (s : Secret) : Bool := 1 ≤ s.office && s.office ≤ 6

/-- Abs. 3: Zugänglichmachen für Gehilfen oder erforderliche Weitergabe an mitwirkende Personen ist kein Offenbaren. -/
def Secret.noDisclosure (s : Secret) : Guard := .any [
  .fact "Das Geheimnis wird berufsmäßig tätigen Gehilfen zugänglich gemacht" s.assistantAccess [assistantSource],
  .all [.fact "Das Geheimnis wird einer mitwirkenden Person offenbart" s.contributorDisclosed [contributorSource],
        .fact "Die Weitergabe ist für die Inanspruchnahme der Tätigkeit erforderlich" s.necessaryForService [contributorSource]]]

def Secret.core (s : Secret) (src : String) : Guard := .all [
  .fact "Vorsatz" s.intent [src],
  .deny (.fact "Der Täter ist befugt (Einwilligung, Schweigepflichtentbindung)" s.authorized [src]),
  .fact "Das Geheimnis ist fremd" s.foreignSecret [src],
  .fact "Das Geheimnis ist anvertraut oder sonst bekanntgeworden" s.learnedInRole [src],
  .fact "Das Geheimnis wird offenbart" s.revealed [src],
  .deny s.noDisclosure]

def Secret.abs1 (s : Secret) : Guard := .all [
  s.core bearerSource,
  .check "Der Täter gehört zu den Berufsgeheimnisträgern nach Abs. 1 Nr. 1 bis 7" s.bearer1]

def Secret.health (s : Secret) : Guard := .all [
  s.core healthSource,
  .check "Der Täter ist Arzt oder Angehöriger eines Heilberufs (Nr. 1)" (s.profession == 1)]

def Secret.legal (s : Secret) : Guard := .all [
  s.core legalSource,
  .check "Der Täter ist Rechtsanwalt, Notar, Steuerberater oder Organ einer solchen Gesellschaft (Nr. 3, 3a)" (s.profession == 3 || s.profession == 8)]

def Secret.abs2 (s : Secret) : Guard := .all [
  s.core officeSource,
  .check "Der Täter ist Amtsträger oder gleichgestellt (Abs. 2 Nr. 1 bis 6)" s.officeBearer]

def Secret.official (s : Secret) : Guard := .all [
  s.core officeNr1Source,
  .check "Der Täter ist Amtsträger oder Europäischer Amtsträger (Abs. 2 Nr. 1)" (s.office == 1)]

def Secret.assistants (s : Secret) : Guard := .all [
  .any [.check "Täter ist Geheimnisträger nach Abs. 1" s.bearer1,
        .check "Täter ist Geheimnisträger nach Abs. 2" s.officeBearer],
  .fact "Das Geheimnis wird berufsmäßig tätigen Gehilfen zugänglich gemacht" s.assistantAccess [assistantSource]]

def Secret.contributors (s : Secret) : Guard := .all [
  .any [.check "Täter ist Geheimnisträger nach Abs. 1" s.bearer1,
        .check "Täter ist Geheimnisträger nach Abs. 2" s.officeBearer],
  .fact "Das Geheimnis wird einer an der Tätigkeit mitwirkenden Person offenbart" s.contributorDisclosed [contributorSource],
  .fact "Die Weitergabe ist erforderlich" s.necessaryForService [contributorSource]]

def Secret.contributorOffence (s : Secret) : Guard := .all [
  .fact "Vorsatz" s.intent [contributorOffenceSource],
  .deny (.fact "Der Täter ist befugt" s.authorized [contributorOffenceSource]),
  .fact "Das Geheimnis ist fremd" s.foreignSecret [contributorOffenceSource],
  .fact "Der Täter ist mitwirkende Person" s.isContributor [contributorOffenceSource],
  .fact "Das Geheimnis ist ihm bei der Tätigkeit bekannt geworden" s.learnedInRole [contributorOffenceSource],
  .fact "Das Geheimnis wird offenbart" s.revealed [contributorOffenceSource]]

def Secret.offence (s : Secret) : Guard := .any [s.abs1, s.abs2, s.contributorOffence]

def Secret.afterDeathRule (s : Secret) : Guard := .all [
  .fact "Das Geheimnis wird nach dem Tod des Betroffenen offenbart" s.afterDeath [afterDeathSource],
  s.offence]

def Secret.qualified (s : Secret) : Guard := .all [
  s.offence,
  .any [.fact "Der Täter handelt gegen Entgelt" s.forPay [qualifiedSource],
        .fact "Bereicherungsabsicht" s.enrichmentIntent [qualifiedSource],
        .fact "Schädigungsabsicht" s.harmIntent [qualifiedSource]]]

def Secret.findings (s : Secret) : List (Branch String) :=
  [⟨"stgb-203-1-bearer", [bearerSource], s.actor,
     s!"Offenbaren eines Geheimnisses durch Berufsgeheimnisträger: {secretRange.text}", s.abs1, none⟩,
   ⟨"stgb-203-1-health", [healthSource], s.actor,
     "Täter ist Arzt oder Angehöriger eines Heilberufs", s.health, none⟩,
   ⟨"stgb-203-1-legal", [legalSource], s.actor,
     "Täter ist Rechtsanwalt, Notar oder Steuerberater", s.legal, none⟩,
   ⟨"stgb-203-2-office", [officeSource], s.actor,
     s!"Offenbaren eines Geheimnisses durch Amtsträger oder Gleichgestellte: {secretRange.text}", s.abs2, none⟩,
   ⟨"stgb-203-2-official", [officeNr1Source], s.actor,
     "Täter ist Amtsträger", s.official, none⟩,
   ⟨"stgb-203-3-assistants", [assistantSource], s.actor,
     "Kein Offenbaren gegenüber berufsmäßig tätigen Gehilfen", s.assistants, none⟩,
   ⟨"stgb-203-3-contributors", [contributorSource], s.actor,
     "Erforderliche Offenbarung an mitwirkende Personen ist zulässig", s.contributors, none⟩,
   ⟨"stgb-203-4-contributor", [contributorOffenceSource], s.actor,
     s!"Offenbaren durch mitwirkende Person: {secretRange.text}", s.contributorOffence, none⟩,
   ⟨"stgb-203-5-after-death", [afterDeathSource], s.actor,
     "Die Absätze 1 bis 4 gelten auch nach dem Tod des Betroffenen", s.afterDeathRule, none⟩,
   ⟨"stgb-203-6-qualified", [qualifiedSource], s.actor,
     s!"Handeln gegen Entgelt oder mit Bereicherungs- oder Schädigungsabsicht: {qualifiedRange.text}", s.qualified, none⟩]

namespace Examples

def speaker : Recording := { actor := "Tom Berger" }
def sender : Letter := { actor := "Mia Koch" }
def doc : Secret := { actor := "Dr. Lena Aust", profession := 1, revealed := .yes }

theorem recording_needs_private_word_and_no_authorization :
    ({ speaker with recorded := .yes } : Recording).record.established ∧
    ({ speaker with recorded := .yes, nonPublicWord := .no } : Recording).record.established false ∧
    ({ speaker with recorded := .yes, authorized := .yes } : Recording).record.established false ∧
    ({ speaker with usedRecording := .yes } : Recording).use.established ∧
    ({ speaker with eavesdropped := .yes } : Recording).eavesdrop.established ∧
    ({ speaker with eavesdropped := .yes, notMeantForHim := .no } : Recording).eavesdrop.established false ∧
    recRange.maxMonths = 36 := by decide

theorem publication_needs_impairment_and_yields_to_overriding_interest :
    ({ speaker with publicDisclosure := .yes, impairsInterests := .yes } : Recording).publish.established ∧
    ({ speaker with publicDisclosure := .yes } : Recording).publish.established false ∧
    ({ speaker with publicDisclosure := .yes, impairsInterests := .yes, overridingPublicInterest := .yes } : Recording).publish.established false ∧
    ({ speaker with publicDisclosure := .yes, overridingPublicInterest := .yes } : Recording).justified.established ∧
    ({ speaker with publicDisclosure := .yes, impairsInterests := .yes } : Recording).impairment.established ∧
    ({ speaker with impairsInterests := .yes } : Recording).impairment.established false := by decide

theorem officials_face_higher_range_and_attempts_are_punishable :
    ({ speaker with recorded := .yes, official := .yes } : Recording).officialOffence.established ∧
    ({ speaker with recorded := .yes } : Recording).officialOffence.established false ∧
    ({ speaker with attemptStarted := .yes } : Recording).attempt.established ∧
    ({ speaker with attemptStarted := .yes, recorded := .yes } : Recording).attempt.established false ∧
    officialRange.maxMonths = 60 := by decide

theorem sealed_letters_are_protected_unless_section_206_applies :
    ({ sender with opened := .yes } : Letter).opening.established ∧
    ({ sender with opened := .yes, sealed := .no } : Letter).opening.established false ∧
    ({ sender with opened := .yes, section206 := .yes } : Letter).opening.established false ∧
    ({ sender with technicalMeans := .yes } : Letter).technical.established ∧
    ({ sender with opened := .yes, authorized := .yes } : Letter).opening.established false ∧
    letterRange.maxMonths = 12 := by decide

theorem secured_containers_and_depictions :
    ({ sender with securedContainer := .yes, containerOpened := .yes, learnedContent := .yes } : Letter).container.established ∧
    ({ sender with securedContainer := .yes, learnedContent := .yes } : Letter).container.established false ∧
    ({ sender with isDocument := .no, isDepiction := .yes, opened := .yes } : Letter).depiction.established ∧
    ({ sender with opened := .yes } : Letter).depiction.established false ∧
    ({ sender with isDocument := .no, isDepiction := .no, opened := .yes } : Letter).opening.established false := by decide

theorem only_bearers_who_disclose_without_authorization_are_liable :
    doc.abs1.established ∧ doc.health.established ∧ doc.legal.established false ∧
    ({ doc with profession := 3 } : Secret).legal.established ∧
    ({ doc with profession := 0 } : Secret).abs1.established false ∧
    ({ doc with authorized := .yes } : Secret).abs1.established false ∧
    ({ doc with revealed := .no } : Secret).abs1.established false ∧
    ({ doc with profession := 0, office := 1 } : Secret).abs2.established ∧
    ({ doc with profession := 0, office := 1 } : Secret).official.established ∧
    ({ doc with profession := 0, office := 7 } : Secret).abs2.established false := by decide

theorem assistants_and_necessary_contributors_are_no_disclosure :
    ({ doc with assistantAccess := .yes } : Secret).abs1.established false ∧
    ({ doc with assistantAccess := .yes } : Secret).assistants.established ∧
    ({ doc with contributorDisclosed := .yes, necessaryForService := .yes } : Secret).abs1.established false ∧
    ({ doc with contributorDisclosed := .yes, necessaryForService := .yes } : Secret).contributors.established ∧
    ({ doc with contributorDisclosed := .yes } : Secret).abs1.established ∧
    ({ doc with contributorDisclosed := .yes } : Secret).contributors.established false := by decide

theorem contributors_death_and_payment :
    ({ doc with profession := 0, isContributor := .yes } : Secret).contributorOffence.established ∧
    ({ doc with profession := 0 } : Secret).contributorOffence.established false ∧
    ({ doc with afterDeath := .yes } : Secret).afterDeathRule.established ∧
    ({ doc with afterDeath := .yes, authorized := .yes } : Secret).afterDeathRule.established false ∧
    ({ doc with forPay := .yes } : Secret).qualified.established ∧
    ({ doc with harmIntent := .yes } : Secret).qualified.established ∧
    doc.qualified.established false ∧
    qualifiedRange.maxMonths = 24 := by decide

private def rec (id description : String) (r : Recording) : PackageCase :=
  ⟨"stgb-" ++ id, description, r.findings, none, [],
    ["Nichtöffentlichkeit des Wortes, Befugnis, Aufnahme, Abhören, öffentliche Mitteilung, Beeinträchtigung und überragende öffentliche Interessen sind festgestellt."]⟩

private def let_ (id description : String) (l : Letter) : PackageCase :=
  ⟨"stgb-" ++ id, description, l.findings, none, [],
    ["Verschluss, Bestimmung des Inhalts, Öffnen, technische Mittel und Befugnis sind festgestellt."]⟩

private def sec (id description : String) (s : Secret) : PackageCase :=
  ⟨"stgb-" ++ id, description, s.findings, none, [],
    ["Berufsgruppe, Fremdheit des Geheimnisses, Offenbaren, Befugnis, Gehilfen- und Mitwirkendenstellung sowie Entgelt oder Absicht sind festgestellt."]⟩

def cases : List PackageCase := [
  rec "201-secret-recording" "Tom nimmt ein vertrauliches Gespräch ohne Wissen der Sprecherin heimlich auf Band auf." { speaker with recorded := .yes },
  rec "201-public-speech" "Tom nimmt eine öffentliche Rede im Stadtpark auf; das Wort ist nicht nichtöffentlich gesprochen."
    { speaker with recorded := .yes, nonPublicWord := .no },
  rec "201-consent" "Tom nimmt das Gespräch mit Einwilligung aller Beteiligten auf." { speaker with recorded := .yes, authorized := .yes },
  rec "201-use" "Tom spielt eine heimlich hergestellte Aufnahme Dritten vor." { speaker with usedRecording := .yes },
  rec "201-eavesdrop" "Tom hört mit einem Abhörgerät ein Gespräch im Nebenzimmer ab." { speaker with eavesdropped := .yes },
  rec "201-publish" "Tom veröffentlicht die Aufnahme auf einer Webseite; das schadet der Sprecherin."
    { speaker with publicDisclosure := .yes, impairsInterests := .yes },
  rec "201-publish-harmless" "Tom teilt öffentlich einen Inhalt mit, der berechtigte Interessen nicht beeinträchtigt."
    { speaker with publicDisclosure := .yes },
  rec "201-publish-public-interest" "Eine Journalistin veröffentlicht die Aufnahme zur Aufdeckung schwerer Missstände; überragendes öffentliches Interesse."
    { speaker with publicDisclosure := .yes, impairsInterests := .yes, overridingPublicInterest := .yes },
  rec "201-official" "Ein Polizist nimmt unbefugt ein Gespräch auf; höhere Strafandrohung." { speaker with recorded := .yes, official := .yes },
  rec "201-attempt" "Tom schaltet das Aufnahmegerät ein, die Aufnahme misslingt; es bleibt beim Versuch." { speaker with attemptStarted := .yes },
  let_ "202-letter-opened" "Mia öffnet den verschlossenen Brief ihrer Nachbarin." { sender with opened := .yes },
  let_ "202-open-envelope" "Mia liest eine offene Postkarte; der Brief ist nicht verschlossen." { sender with opened := .yes, sealed := .no },
  let_ "202-letter-xray" "Mia liest den Brief mit einem Durchleuchtungsgerät, ohne ihn zu öffnen." { sender with technicalMeans := .yes },
  let_ "202-section-206" "Eine Postmitarbeiterin öffnet einen Brief; die Tat ist nach § 206 strafbar." { sender with opened := .yes, section206 := .yes },
  let_ "202-safe" "Mia öffnet einen verschlossenen Tresor und liest ein Dokument darin."
    { sender with securedContainer := .yes, containerOpened := .yes, learnedContent := .yes },
  let_ "202-photo" "Mia öffnet einen verschlossenen Umschlag mit einem Foto; die Abbildung steht dem Schriftstück gleich."
    { sender with isDocument := .no, isDepiction := .yes, opened := .yes },
  sec "203-doctor-discloses" "Eine Ärztin erzählt einem Journalisten von der Diagnose einer Patientin." doc,
  sec "203-doctor-released" "Die Ärztin gibt die Diagnose preis, nachdem die Patientin sie von der Schweigepflicht entbunden hat."
    { doc with authorized := .yes },
  sec "203-lawyer-discloses" "Ein Rechtsanwalt verrät das Geschäftsgeheimnis seines Mandanten." { doc with actor := "RA Jonas Pohl", profession := 3 },
  sec "203-official-discloses" "Eine Amtsträgerin gibt ein dienstlich bekanntes Geheimnis weiter." { doc with actor := "Amtfrau Ida Roth", profession := 0, office := 1 },
  sec "203-doctor-assistant" "Die Ärztin gibt Patientendaten an ihre angestellte Sprechstundenhilfe." { doc with assistantAccess := .yes },
  sec "203-doctor-it-service" "Die Ärztin gibt Patientendaten an den IT-Dienstleister, soweit für die Wartung erforderlich."
    { doc with contributorDisclosed := .yes, necessaryForService := .yes },
  sec "203-doctor-it-unnecessary" "Die Ärztin gibt dem IT-Dienstleister mehr Patientendaten, als die Wartung erfordert."
    { doc with contributorDisclosed := .yes },
  sec "203-contributor-leaks" "Ein IT-Dienstleister der Praxis verrät Patientendaten." { doc with actor := "Ben Wolf", profession := 0, isContributor := .yes },
  sec "203-after-death" "Die Ärztin offenbart das Geheimnis nach dem Tod der Patientin." { doc with afterDeath := .yes },
  sec "203-doctor-for-pay" "Die Ärztin verkauft Patientendaten gegen Entgelt." { doc with forPay := .yes }
]

end Examples

def package : Package := ⟨"privacy-offences","Verletzung der Vertraulichkeit des Wortes, des Briefgeheimnisses und von Privatgeheimnissen nach §§ 201 bis 203 StGB",Examples.cases⟩

end GermanLegalLean.StGB.PrivacyOffences
