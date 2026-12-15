import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.BDSG.ScopePublicVideo

open BGB (Branch Package PackageCase)

abbrev publicScopeSource := "bdsg.1.1.1.public-bodies-bund-and-laender-scope"
abbrev nonPublicTerritorialSource := "bdsg.1.4.2.non-public-territorial-scope"
abbrev federalCompetitionSource := "bdsg.2.5.1.federal-competition-treated-as-non-public"
abbrev landCompetitionSource := "bdsg.2.5.2.land-competition-treated-as-non-public"
abbrev publicProcessingSource := "bdsg.3.1.1.public-body-processing-task-or-authority-necessary"
abbrev videoAdmissibleSource := "bdsg.4.1.1.video-admissible-purposes"
abbrev storageSource := "bdsg.4.3.1.storage-and-further-use-necessary"
abbrev deletionSource := "bdsg.4.5.1.delete-when-no-longer-necessary"

/-- Art der Stelle vor der Wettbewerbsregel des § 2 Abs. 5. -/
inductive StelleArt where
  | bund
  | land
  | privat
  deriving Repr

structure VideoProcessing where
  controller : String
  kind : StelleArt := .privat
  competesAsPublicEnterprise : Bool := false
  executesFederalLaw : Bool := false
  actsAsJudiciaryNonAdmin : Bool := false
  dataProtectionRegulatedByStateLaw : Bool := false
  automatedOrFileSystem : Bool := false
  exclusivelyPersonalFamily : Bool := false
  inlandProcessing : Bool := false
  inlandEstablishment : Bool := false
  hasEuEeaEstablishment : Bool := false
  fallsUnderGdprScope : Bool := false
  taskOrAuthorityNecessity : Evidence := .unknown
  servesPublicTask : Bool := false
  servesHouseRight : Bool := false
  servesLegitimateInterestDefinedPurpose : Bool := false
  overridingInterestsVideo : Evidence := .unknown
  observationNoticeRecognizable : Bool := false
  responsibleNamedWithContact : Bool := false
  storageNecessaryForPurpose : Evidence := .unknown
  overridingInterestsStorage : Evidence := .unknown
  furtherProcessingForSecurityOrProsecution : Evidence := .unknown
  stillNecessaryForPurpose : Bool := false
  storageOpposingInterests : Evidence := .unknown
  deriving Repr

/-- § 2 Abs. 5: Wettbewerbsteilnahme als öffentlich-rechtliches Unternehmen;
    bei Ländern nur mit Bundesrechtsausführung und ohne Landesgesetzregelung. -/
def VideoProcessing.treatedAsNonPublic (p : VideoProcessing) : Bool :=
  match p.kind with
  | .bund => p.competesAsPublicEnterprise
  | .land => p.competesAsPublicEnterprise && p.executesFederalLaw &&
      !p.dataProtectionRegulatedByStateLaw
  | .privat => true

def VideoProcessing.effectivePublic (p : VideoProcessing) : Bool :=
  !p.treatedAsNonPublic

/-- § 1 Abs. 1 Nr. 1 und 2 für wirksam öffentliche Stellen. -/
def VideoProcessing.publicScopeApplies (p : VideoProcessing) : Bool :=
  match p.kind with
  | .bund => !p.treatedAsNonPublic
  | .land => !p.treatedAsNonPublic && !p.dataProtectionRegulatedByStateLaw &&
      (p.executesFederalLaw || p.actsAsJudiciaryNonAdmin)
  | .privat => false

/-- § 1 Abs. 1 Satz 2 (Automatisierung/Dateisystem, keine ausschließlich
    persönliche oder familiäre Tätigkeit) und Abs. 4 Satz 2 (Inlands-,
    Niederlassungs- oder DSGVO-Anknüpfung) für nichtöffentliche Stellen. -/
def VideoProcessing.nonPublicScopeApplies (p : VideoProcessing) : Bool :=
  p.treatedAsNonPublic && p.automatedOrFileSystem && !p.exclusivelyPersonalFamily &&
    (p.inlandProcessing || p.inlandEstablishment ||
      (!p.hasEuEeaEstablishment && p.fallsUnderGdprScope))

def VideoProcessing.videoPurpose (p : VideoProcessing) : Bool :=
  p.servesPublicTask || p.servesHouseRight || p.servesLegitimateInterestDefinedPurpose

def VideoProcessing.publicScope (p : VideoProcessing) : Guard := .all [
  .check "Öffentliche Stelle des Bundes oder der Länder im Anwendungsbereich des § 1 Abs. 1"
    p.publicScopeApplies]

def VideoProcessing.nonPublicScope (p : VideoProcessing) : Guard := .all [
  .check "Nichtöffentliche Stelle im Anwendungsbereich (§ 1 Abs. 1 Satz 2, Abs. 4 Satz 2)"
    p.nonPublicScopeApplies]

def VideoProcessing.nonPublicTreatment (p : VideoProcessing) : Guard := .all [
  .check "Stelle gilt als nichtöffentliche Stelle (§ 2 Abs. 5)" p.treatedAsNonPublic]

def VideoProcessing.publicProcessing (p : VideoProcessing) : Guard := .all [
  .check "Die Stelle ist wirksam eine öffentliche Stelle" p.effectivePublic,
  .fact "Die Verarbeitung ist zur Erfüllung der in der Zuständigkeit des Verantwortlichen liegenden Aufgabe oder in Ausübung übertragener öffentlicher Gewalt erforderlich"
    p.taskOrAuthorityNecessity [publicProcessingSource]]

def VideoProcessing.videoAdmissible (p : VideoProcessing) : Guard := .all [
  .check "Die Beobachtung ist zu einem Zweck des § 4 Abs. 1 Nr. 1 bis 3 erforderlich"
    p.videoPurpose,
  .neg (.fact "Anhaltspunkte bestehen, dass schutzwürdige Interessen der betroffenen Personen überwiegen"
    p.overridingInterestsVideo [videoAdmissibleSource]),
  .check "Der Umstand der Beobachtung ist zum frühestmöglichen Zeitpunkt erkennbar gemacht (§ 4 Abs. 2)"
    p.observationNoticeRecognizable,
  .check "Name und Kontaktdaten des Verantwortlichen sind erkennbar gemacht (§ 4 Abs. 2)"
    p.responsibleNamedWithContact]

def VideoProcessing.storageAdmissible (p : VideoProcessing) : Guard := .all [
  .fact "Die Speicherung oder Verwendung ist zum Erreichen des verfolgten Zwecks erforderlich"
    p.storageNecessaryForPurpose [storageSource],
  .neg (.fact "Anhaltspunkte bestehen, dass schutzwürdige Interessen der betroffenen Personen überwiegen"
    p.overridingInterestsStorage [storageSource])]

def VideoProcessing.furtherProcessing (p : VideoProcessing) : Guard := .all [
  .fact "Die Weiterverarbeitung ist zur Abwehr von Gefahren für die staatliche und öffentliche Sicherheit oder zur Verfolgung von Straftaten erforderlich"
    p.furtherProcessingForSecurityOrProsecution [storageSource]]

def VideoProcessing.deletionRequired (p : VideoProcessing) : Guard := .any [
  .check "Die Daten sind zur Erreichung des Zwecks nicht mehr erforderlich"
    !p.stillNecessaryForPurpose,
  .fact "Schutzwürdige Interessen stehen einer weiteren Speicherung entgegen"
    p.storageOpposingInterests [deletionSource]]

def VideoProcessing.findings (p : VideoProcessing) : List (Branch String) :=
  [⟨"bdsg-scope-public", [publicScopeSource], p.controller,
     "Das BDSG gilt für die öffentliche Stelle", p.publicScope, none⟩,
   ⟨"bdsg-scope-non-public", [nonPublicTerritorialSource], p.controller,
     "Das BDSG gilt für die nichtöffentliche Stelle", p.nonPublicScope, none⟩,
   ⟨"bdsg-treated-non-public", [federalCompetitionSource, landCompetitionSource], p.controller,
     "Die Stelle gilt als nichtöffentliche Stelle", p.nonPublicTreatment, none⟩,
   ⟨"bdsg-public-processing", [publicProcessingSource], p.controller,
     "Die Verarbeitung durch die öffentliche Stelle ist zulässig", p.publicProcessing, none⟩,
   ⟨"bdsg-video-admissible", [videoAdmissibleSource], p.controller,
     "Die Videoüberwachung ist zulässig und erkennbar gemacht", p.videoAdmissible, none⟩,
   ⟨"bdsg-storage", [storageSource], p.controller,
     "Speicherung oder Verwendung der Videodaten ist zulässig", p.storageAdmissible, none⟩,
   ⟨"bdsg-further-use", [storageSource], p.controller,
     "Die Weiterverarbeitung zur Gefahrenabwehr oder Strafverfolgung ist zulässig",
     p.furtherProcessing, none⟩,
   ⟨"bdsg-deletion", [deletionSource], p.controller,
     "Die Videodaten sind unverzüglich zu löschen", p.deletionRequired, none⟩]

namespace Examples

def federalOffice : VideoProcessing := {
  controller := "Bundesbehörde (Beispiel)"
  kind := .bund
  automatedOrFileSystem := true
  taskOrAuthorityNecessity := .yes
  servesPublicTask := true
  overridingInterestsVideo := .no
  observationNoticeRecognizable := true
  responsibleNamedWithContact := true
  storageNecessaryForPurpose := .yes
  overridingInterestsStorage := .no
  stillNecessaryForPurpose := true
  storageOpposingInterests := .no
}

def privateOperator : VideoProcessing := {
  controller := "Parkhausbetreiber (Beispiel)"
  kind := .privat
  automatedOrFileSystem := true
  inlandProcessing := true
  servesHouseRight := true
  overridingInterestsVideo := .no
  observationNoticeRecognizable := true
  responsibleNamedWithContact := true
  storageNecessaryForPurpose := .yes
  overridingInterestsStorage := .no
  stillNecessaryForPurpose := true
  storageOpposingInterests := .no
}

theorem federal_body_in_public_scope_unless_competing :
    federalOffice.publicScope.established ∧
    federalOffice.publicProcessing.established ∧
    federalOffice.treatedAsNonPublic = false ∧
    ({ federalOffice with competesAsPublicEnterprise := true, inlandProcessing := true } :
      VideoProcessing).treatedAsNonPublic ∧
    ({ federalOffice with competesAsPublicEnterprise := true, inlandProcessing := true } :
      VideoProcessing).nonPublicScope.established ∧
    ({ federalOffice with competesAsPublicEnterprise := true, inlandProcessing := true } :
      VideoProcessing).publicScope.established false := by decide

theorem land_competition_treatment_needs_federal_execution :
    let landCompeting : VideoProcessing := { federalOffice with controller := "Landesunternehmen (Beispiel)", kind := .land, competesAsPublicEnterprise := true, executesFederalLaw := true, dataProtectionRegulatedByStateLaw := false, inlandEstablishment := true }
    landCompeting.treatedAsNonPublic ∧
    landCompeting.nonPublicScope.established ∧
    ({ landCompeting with executesFederalLaw := false } : VideoProcessing).treatedAsNonPublic = false ∧
    ({ landCompeting with dataProtectionRegulatedByStateLaw := true } : VideoProcessing).treatedAsNonPublic = false ∧
    ({ federalOffice with kind := .land, executesFederalLaw := true, dataProtectionRegulatedByStateLaw := true } : VideoProcessing).publicScope.established false := by decide

theorem non_public_scope_needs_link_and_no_family_exception :
    privateOperator.nonPublicScope.established ∧
    privateOperator.publicScope.established false ∧
    ({ privateOperator with exclusivelyPersonalFamily := true } : VideoProcessing).nonPublicScope.established false ∧
    ({ privateOperator with inlandProcessing := false, inlandEstablishment := false, hasEuEeaEstablishment := true, fallsUnderGdprScope := false } : VideoProcessing).nonPublicScope.established false ∧
    ({ privateOperator with inlandProcessing := false, inlandEstablishment := false, hasEuEeaEstablishment := false, fallsUnderGdprScope := true } : VideoProcessing).nonPublicScope.established := by decide

theorem video_and_storage_need_purpose_without_overriding_interests :
    privateOperator.videoAdmissible.established ∧
    privateOperator.storageAdmissible.established ∧
    ({ privateOperator with overridingInterestsVideo := .yes } :
      VideoProcessing).videoAdmissible.established false ∧
    ({ privateOperator with servesHouseRight := false } :
      VideoProcessing).videoAdmissible.established false ∧
    ({ privateOperator with observationNoticeRecognizable := false } :
      VideoProcessing).videoAdmissible.established false ∧
    ({ privateOperator with overridingInterestsStorage := .yes } :
      VideoProcessing).storageAdmissible.established false := by decide

theorem deletion_and_further_use_boundaries :
    ({ privateOperator with stillNecessaryForPurpose := false } :
      VideoProcessing).deletionRequired.established ∧
    ({ privateOperator with storageOpposingInterests := .yes } :
      VideoProcessing).deletionRequired.established ∧
    privateOperator.deletionRequired.established false ∧
    ({ privateOperator with furtherProcessingForSecurityOrProsecution := .yes } :
      VideoProcessing).furtherProcessing.established ∧
    privateOperator.furtherProcessing.established = false := by decide

private def demo (id description : String) (p : VideoProcessing) : PackageCase :=
  ⟨"bdsg-scope-" ++ id, description, p.findings, none, [],
    ["Stellentyp, Verarbeitungsort, Zwecke, Erforderlichkeit und überwiegende Interessen sind festgestellt."]⟩

def cases : List PackageCase := [
  demo "1-federal-public" "Bundesbehörde mit Videoüberwachung zur Aufgabenerfüllung." federalOffice,
  demo "1-land-regulated" "Landesstelle, deren Datenschutz durch Landesgesetz geregelt ist." { federalOffice with controller := "Landesbehörde (Beispiel)", kind := .land, executesFederalLaw := true, dataProtectionRegulatedByStateLaw := true },
  demo "2-federal-competition" "Öffentlich-rechtliches Unternehmen des Bundes im Wettbewerb, Inlandverarbeitung." { federalOffice with controller := "Bundesunternehmen im Wettbewerb (Beispiel)", competesAsPublicEnterprise := true, servesPublicTask := false, servesHouseRight := true, inlandProcessing := true },
  demo "2-land-competition" "Öffentlich-rechtliches Unternehmen eines Landes im Wettbewerb, Bundesrecht ausführend, inländische Niederlassung." { federalOffice with controller := "Landesunternehmen im Wettbewerb (Beispiel)", kind := .land, competesAsPublicEnterprise := true, executesFederalLaw := true, dataProtectionRegulatedByStateLaw := false, inlandEstablishment := true, servesPublicTask := false, servesHouseRight := true },
  demo "2-land-competition-not-federal" "Landesunternehmen im Wettbewerb ohne Ausführung von Bundesrecht." { federalOffice with controller := "Landesunternehmen im Wettbewerb (Beispiel)", kind := .land, competesAsPublicEnterprise := true, executesFederalLaw := false, inlandEstablishment := true },
  demo "2-privat-inland-video" "Privater Parkhausbetreiber verarbeitet im Inland und übt das Hausrecht aus." privateOperator,
  demo "2-personal-family-exception" "Verarbeitung ausschließlich zur persönlichen oder familiären Tätigkeit." { privateOperator with exclusivelyPersonalFamily := true },
  demo "4-video-overriding-interests" "Anhaltspunkte, dass schutzwürdige Interessen der Betroffenen überwiegen." { privateOperator with overridingInterestsVideo := .yes, overridingInterestsStorage := .yes },
  demo "4-storage-further-use-deletion" "Speicherung erforderlich, Weiterverarbeitung zur Strafverfolgung erforderlich, Daten nicht mehr erforderlich." { privateOperator with furtherProcessingForSecurityOrProsecution := .yes, stillNecessaryForPurpose := false }
]

end Examples

def package : Package := ⟨"scope-public-video",
  "Anwendungsbereich, Begriffsbestimmungen, Verarbeitung durch öffentliche Stellen und Videoüberwachung öffentlich zugänglicher Räume nach §§ 1 bis 4 BDSG",
  Examples.cases⟩

end GermanLegalLean.BDSG.ScopePublicVideo
